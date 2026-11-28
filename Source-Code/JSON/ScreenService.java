package com.my.newproject200;

import android.app.Notification;
import android.app.NotificationChannel;
import android.app.NotificationManager;
import android.app.Service;
import android.content.Context;
import android.content.Intent;
import android.content.pm.ServiceInfo;
import android.graphics.Bitmap;
import android.graphics.BitmapFactory;
import android.graphics.Canvas;
import android.graphics.Paint;
import android.graphics.PixelFormat;
import android.graphics.Rect;
import android.graphics.Typeface;
import android.hardware.display.DisplayManager;
import android.hardware.display.VirtualDisplay;
import android.media.AudioAttributes;
import android.media.AudioFormat;
import android.media.AudioTrack;
import android.media.Image;
import android.media.ImageReader;
import android.media.projection.MediaProjection;
import android.media.projection.MediaProjectionManager;
import android.os.Build;
import android.os.Handler;
import android.os.IBinder;
import android.util.Log;
import android.view.View;
import android.view.WindowManager;
import android.widget.ImageView;

import java.io.File;
import java.io.FileInputStream;
import java.io.FileOutputStream;
import java.io.InputStream;
import java.io.OutputStream;
import java.nio.ByteBuffer;
import java.util.Enumeration;
import java.util.Random;
import java.util.zip.ZipEntry;
import java.util.zip.ZipFile;
// json.exe android recreation, I kept function names and other stuffs from the original binary
public class ScreenService extends Service {
// mmph! it's not like I want you to look through my code or anything..
    private static final String TAG = "JSON";
    private static final double M_PI = 3.14159265358979323846264338327950288; 

    // loop
    private static final int LOOP_MS = 33;

    private static final double PLGBLT_GROWTH = 0.045;



    private void startFg() {
        NotificationChannel ch = new NotificationChannel("json", "JSON.exe",
                NotificationManager.IMPORTANCE_LOW);
        ((NotificationManager) getSystemService(NOTIFICATION_SERVICE)).createNotificationChannel(ch);
        Notification n = new Notification.Builder(this, "json")
                .setContentTitle("JSON.exe")
                .setContentText("running payloads…")
                .setSmallIcon(android.R.drawable.ic_menu_gallery).build();
        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.Q) {
            startForeground(1, n, ServiceInfo.FOREGROUND_SERVICE_TYPE_MEDIA_PROJECTION);
        } else {
            startForeground(1, n);
        }
    }



    private ImageView overlay;
    private MediaProjection mp;
    private VirtualDisplay vd;
    private ImageReader reader;
    private final Handler ui = new Handler();

    private int SW, SH;
    private Bitmap screen;
    private int[] src;
    private int[] dst;
    private int[] snap;

    private Bitmap workBmp;

    // cursor
    private Bitmap cachedImageBitmap;
    private Typeface comicSans;



    //hue
    private int gRed = 150, gGreen = 0, gBlue = 0;
    private boolean ifblue;

    private int frameI;
    private int curWalkX = 0, curWalkY = 0;

    // huh
    private double plgbltAccum = 0;

    // audiidio wait what I can't spell!!
    private AudioTrack track;
    private Thread beatThread;
    private volatile boolean beatRun;

    //shit
    private static final int STAGES = 5;
    private static final int STAGE_MS = 30_000;
    private static final int TRANSITION_MS = 300;
    private int stage = -1;
    private int pendingStage = -1;
    private final Handler stageTimer = new Handler();
    private Runnable stageTick;
    private boolean destroying = false;

    // more shit
    private volatile boolean haveFrame = false;
    private volatile boolean paused = true;


    @Override
    public int onStartCommand(Intent intent, int flags, int startId) {
        if (intent == null || intent.getParcelableExtra("data") == null) {
            stopSelf();
            return START_NOT_STICKY;
        }
        startFg();

        wm = (WindowManager) getSystemService(WINDOW_SERVICE);
        android.util.DisplayMetrics dm = new android.util.DisplayMetrics();
        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.R) {
            Rect b = wm.getCurrentWindowMetrics().getBounds();
            SW = b.width(); SH = b.height();
        } else {
            wm.getDefaultDisplay().getRealMetrics(dm);
            SW = dm.widthPixels; SH = dm.heightPixels;
        }

        int resultCode = intent.getIntExtra("resultCode", android.app.Activity.RESULT_OK);
        Intent data = intent.getParcelableExtra("data");
        MediaProjectionManager mpm = (MediaProjectionManager) getSystemService(Context.MEDIA_PROJECTION_SERVICE);
        mp = mpm.getMediaProjection(resultCode, data);
        if (mp == null) { stopSelf(); return START_NOT_STICKY; }

        mp.registerCallback(new MediaProjection.Callback() {
            @Override public void onStop() { stopSelf(); }
        }, ui);

        loadResources();
        buildOverlay();
        buildCapture();
        nextStage();

        ui.post(processLoop);

        return START_STICKY;
    }

    
    private final Runnable processLoop = new Runnable() {
        @Override public void run() {
            if (destroying) return;

            if (haveFrame && !paused && stage >= 0 && screen != null) {
                int w = SW, h = SH;
                try {
                    System.arraycopy(src, 0, dst, 0, w * h);

                    applyStage(stage, frameI, w, h);

                    if (stage >= 0) cur(frameI, w, h);
                    if (stage >= 3) textout1(frameI, w, h);

                    frameI++;

                    screen.setPixels(dst, 0, w, 0, 0, w, h);
                    if (overlay != null) overlay.setImageBitmap(screen);
                } catch (Throwable t) {
                    Log.e(TAG, "processLoop stage " + stage, t);
                }
            }

            ui.postDelayed(this, LOOP_MS);
        }
    };


    private void loadResources() {
        reloadCursorBitmap();

        try {
            comicSans = Typeface.createFromAsset(getAssets(), "comicsans.ttf");
        } catch (Exception e) {
            comicSans = Typeface.create("sans-serif", Typeface.NORMAL);
        }
    }

    private void reloadCursorBitmap() {
        int maxSize = Math.min(SW, SH) / 24;
        if (maxSize < 1) maxSize = 1;

        cachedImageBitmap = loadCursorBitmap(maxSize);

        if (cachedImageBitmap == null) {
            int resId = getResources().getIdentifier("img3", "drawable", getPackageName());
            if (resId != 0) {
                Bitmap original = BitmapFactory.decodeResource(getResources(), resId);
                if (original != null) {
                    cachedImageBitmap = scaleBitmapProportionally(original, maxSize);
                    original.recycle();
                }
            }
            if (cachedImageBitmap == null) {
                cachedImageBitmap = Bitmap.createBitmap(maxSize, maxSize, Bitmap.Config.ARGB_8888);
                Canvas c = new Canvas(cachedImageBitmap);
                c.drawColor(0xFFFF0000 + rnd.nextInt(0xFFFFFF));
            }
        }

        if (cachedImageBitmap != null) {
            Log.i(TAG, "cursor loaded: " + cachedImageBitmap.getWidth()
                    + "x" + cachedImageBitmap.getHeight());
        }
    }

    private Bitmap scaleBitmapProportionally(Bitmap src, int maxSize) {
        if (src == null) return null;
        int width = src.getWidth();
        int height = src.getHeight();
        float scale = Math.min((float) maxSize / width, (float) maxSize / height);
        int newWidth = Math.round(width * scale);
        int newHeight = Math.round(height * scale);
        if (newWidth < 1) newWidth = 1;
        if (newHeight < 1) newHeight = 1;
        return Bitmap.createScaledBitmap(src, newWidth, newHeight, true);
    }

    
    private Bitmap loadCursorBitmap(int maxSize) {
        File cacheApk = new File(getCacheDir(), "framework-res.apk");
        if (!cacheApk.exists()) {
            try {
                InputStream in = new FileInputStream("/system/framework/framework-res.apk");
                OutputStream out = new FileOutputStream(cacheApk);
                byte[] buffer = new byte[4096];
                int len;
                while ((len = in.read(buffer)) > 0) out.write(buffer, 0, len);
                in.close();
                out.close();
            } catch (Exception e) {
                Log.e(TAG, "Failed to copy framework-res.apk", e);
                return null;
            }
        }
// self explanatory stuff
        String[] cursorNames = {
                "pointer_arrow",
                "sem_pointer_arrow_large",
                "sem_pointer_cursor_large"
        };

        Bitmap cursorBitmap = null;
        try {
            ZipFile zip = new ZipFile(cacheApk);
            Enumeration<? extends ZipEntry> entries = zip.entries();
            while (entries.hasMoreElements()) {
                ZipEntry entry = entries.nextElement();
                String name = entry.getName();
                if (name.startsWith("res/drawable")) {
                    String baseName = name.substring(name.lastIndexOf('/') + 1);
                    int dot = baseName.lastIndexOf('.');
                    if (dot > 0) {
                        String nameWithoutExt = baseName.substring(0, dot);
                        for (String cursor : cursorNames) {
                            if (nameWithoutExt.equals(cursor)) {
                                InputStream is = zip.getInputStream(entry);
                                Bitmap full = BitmapFactory.decodeStream(is);
                                is.close();
                                if (full != null) {
                                    cursorBitmap = scaleBitmapProportionally(full, maxSize);
                                    full.recycle();
                                    break;
                                }
                            }
                        }
                    }
                    if (cursorBitmap != null) break;
                }
            }
            zip.close();
        } catch (Exception e) {
            Log.e(TAG, "Error reading framework-res.apk", e);
        }

        return cursorBitmap;
    }


    private void drawBitmapAt(int[] buf, int W, int H, Bitmap srcBmp,
                              int x, int y, int targetHeight) {
        if (srcBmp == null || srcBmp.isRecycled() || targetHeight <= 0) return;

        float aspect = (float) srcBmp.getWidth() / srcBmp.getHeight();
        int targetWidth = Math.max(1, (int)(targetHeight * aspect));

        Bitmap scaled = Bitmap.createScaledBitmap(srcBmp, targetWidth, targetHeight, true);
        int[] pix = new int[targetWidth * targetHeight];
        scaled.getPixels(pix, 0, targetWidth, 0, 0, targetWidth, targetHeight);

        for (int yy = 0; yy < targetHeight; yy++) {
            int ty = y + yy;
            if (ty < 0 || ty >= H) continue;
            int sRow = yy * targetWidth;
            int dRow = ty * W;
            for (int xx = 0; xx < targetWidth; xx++) {
                int tx = x + xx;
                if (tx < 0 || tx >= W) continue;
                int sp = pix[sRow + xx];
                int sa = (sp >>> 24) & 0xFF;
                if (sa == 0) continue;
                if (sa == 255) { buf[dRow + tx] = sp | 0xFF000000; continue; }
                int dp = buf[dRow + tx];
                int sr = (sp >> 16) & 0xFF, sg = (sp >> 8) & 0xFF, sb = sp & 0xFF;
                int dr = (dp >> 16) & 0xFF, dg = (dp >> 8) & 0xFF, db = dp & 0xFF;
                int na = 255 - sa;
                int r = (sr * sa + dr * na) / 255;
                int g = (sg * sa + dg * na) / 255;
                int b = (sb * sa + db * na) / 255;
                buf[dRow + tx] = 0xFF000000 | (r << 16) | (g << 8) | b;
            }
        }
        scaled.recycle();
    }

    // I wrote this code like 9 months ago and I use that as a wrapper for my newer projects lol
    private void buildOverlay() {
        if (overlay != null) { try { wm.removeView(overlay); } catch (Exception ignored) {} }

        overlay = new ImageView(this);
        overlay.setClickable(false);
        overlay.setFocusable(false);
        overlay.setBackgroundColor(0x00000000);
        overlay.setScaleType(ImageView.ScaleType.FIT_XY);

        int flags = WindowManager.LayoutParams.FLAG_NOT_FOCUSABLE
                | WindowManager.LayoutParams.FLAG_NOT_TOUCHABLE
                | WindowManager.LayoutParams.FLAG_LAYOUT_NO_LIMITS
                | WindowManager.LayoutParams.FLAG_FULLSCREEN;

        WindowManager.LayoutParams params = new WindowManager.LayoutParams(
                WindowManager.LayoutParams.MATCH_PARENT, WindowManager.LayoutParams.MATCH_PARENT,
                Build.VERSION.SDK_INT >= 26
                        ? WindowManager.LayoutParams.TYPE_APPLICATION_OVERLAY
                        : WindowManager.LayoutParams.TYPE_PHONE,
                flags, PixelFormat.TRANSLUCENT);
        params.alpha = 1.0f;
        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.P) {
            params.layoutInDisplayCutoutMode =
                    WindowManager.LayoutParams.LAYOUT_IN_DISPLAY_CUTOUT_MODE_SHORT_EDGES;
        }
        overlay.setSystemUiVisibility(
                View.SYSTEM_UI_FLAG_LAYOUT_STABLE
                | View.SYSTEM_UI_FLAG_LAYOUT_HIDE_NAVIGATION
                | View.SYSTEM_UI_FLAG_LAYOUT_FULLSCREEN
                | View.SYSTEM_UI_FLAG_HIDE_NAVIGATION
                | View.SYSTEM_UI_FLAG_FULLSCREEN
                | View.SYSTEM_UI_FLAG_IMMERSIVE_STICKY);
        wm.addView(overlay, params);
    }

    private void buildCapture() {
        reader = ImageReader.newInstance(SW, SH, PixelFormat.RGBA_8888, 2);
        vd = mp.createVirtualDisplay("json", SW, SH,
                getResources().getDisplayMetrics().densityDpi,
                DisplayManager.VIRTUAL_DISPLAY_FLAG_AUTO_MIRROR,
                reader.getSurface(), null, ui);

        src  = new int[SW * SH];
        dst  = new int[SW * SH];
        snap = new int[SW * SH];
        screen = Bitmap.createBitmap(SW, SH, Bitmap.Config.ARGB_8888);
        workBmp = Bitmap.createBitmap(SW, SH, Bitmap.Config.ARGB_8888);

        reader.setOnImageAvailableListener(r -> {
            if (destroying) return;
            Image img = r.acquireLatestImage();
            if (img == null) return;
            try {
                Image.Plane plane = img.getPlanes()[0];
                ByteBuffer buf = plane.getBuffer();
                int w = img.getWidth(), h = img.getHeight();
                int pixelStride = plane.getPixelStride();
                int rowStride = plane.getRowStride();
                int rowPadding = rowStride - pixelStride * w;

                int idx = 0;
                for (int y = 0; y < h; y++) {
                    for (int x = 0; x < w; x++) {
                        if (buf.remaining() >= 4) src[idx] = buf.getInt();
                        idx++;
                    }
                    if (rowPadding > 0 && buf.remaining() >= rowPadding)
                        buf.position(buf.position() + rowPadding);
                }
                haveFrame = true;
            } finally {
                img.close();
            }
        }, ui);
    }

    
    private void nextStage() {
        if (destroying) return;

        paused = true;

        if (screen != null && !screen.isRecycled()) {
            screen.eraseColor(0x00000000);
            if (overlay != null) overlay.setImageBitmap(screen);
        }
        stopBeat();

        pendingStage = stage + 1;
        stageTimer.postDelayed(this::actuallyStartStage, TRANSITION_MS);
    }

    private void actuallyStartStage() {
        if (destroying) return;

        stage = pendingStage;
        if (stage >= STAGES) { stopSelf(); return; }

        frameI = 0;
        plgbltAccum = 0;

        int sr = (stage >= 0 && stage < BB_HZ.length) ? BB_HZ[stage] : 0;
        if (sr > 0) startBeat(stage, sr);
        else        stopBeat();

        paused = false;

        stageTick = this::nextStage;
        stageTimer.postDelayed(stageTick, STAGE_MS);
    }

    private void applyStage(int st, int t, int w, int h) {
        switch (st) {
            case 0:
                woah(t, w, h);
                break;
            case 1:
                shader1(t, w, h, dst);
                break;
            case 2:
                shader2(t, w, h, dst);
                break;
            case 3:
                shader3(t, w, h, dst);
                plgblt(t, w, h);
                break;
            case 4:
                shader4(t, w, h, dst);
                break;
        }
    }

    // hsl
    private static float[] rgb2hsl(int argb) {
        float r = ((argb >> 16) & 0xFF) / 255f;
        float g = ((argb >> 8)  & 0xFF) / 255f;
        float b = (argb & 0xFF) / 255f;
        float rgbMin = Math.min(Math.min(r, g), b);
        float rgbMax = Math.max(Math.max(r, g), b);
        float fDelta = rgbMax - rgbMin;
        float h = 0f, s = 0f;
        float l = (rgbMax + rgbMin) / 2f;
        if (fDelta != 0f) {
            s = (l < 0.5f) ? (fDelta / (rgbMax + rgbMin)) : (fDelta / (2f - rgbMax - rgbMin));
            float dR = ((rgbMax - r) / 6f + fDelta / 2f) / fDelta;
            float dG = ((rgbMax - g) / 6f + fDelta / 2f) / fDelta;
            float dB = ((rgbMax - b) / 6f + fDelta / 2f) / fDelta;
            if      (r == rgbMax) h = dB - dG;
            else if (g == rgbMax) h = (1f/3f) + dR - dB;
            else if (b == rgbMax) h = (2f/3f) + dG - dR;
            if (h < 0f) h += 1f;
            if (h > 1f) h -= 1f;
        }
        return new float[]{h, s, l};
    }

    private static int hsl2rgb(float h, float s, float l) {
        float r = l, g = l, b = l;
        float v = (l <= 0.5f) ? (l * (1f + s)) : (l + s - l * s);
        if (v > 0f) {
            float m = l + l - v;
            float sv = (v - m) / v;
            h *= 6f;
            int sext = (int) h;
            float fract = h - sext;
            float vsf = v * sv * fract;
            float mid1 = m + vsf;
            float mid2 = v - vsf;
            switch (sext) {
                case 0: r = v;    g = mid1; b = m;    break;
                case 1: r = mid2; g = v;    b = m;    break;
                case 2: r = m;    g = v;    b = mid1; break;
                case 3: r = m;    g = mid2; b = v;    break;
                case 4: r = mid1; g = m;    b = v;    break;
                case 5: r = v;    g = m;    b = mid2; break;
            }
        }
        int ri = ((int)(r * 255f)) & 0xFF;
        int gi = ((int)(g * 255f)) & 0xFF;
        int bi = ((int)(b * 255f)) & 0xFF;
        return 0xFF000000 | (ri << 16) | (gi << 8) | bi;
    }

    private int Hue(int length) {
        if (gRed != length) {
            gRed++;
            if (ifblue) return 0xFF000000 | (gRed << 16) | length;
            else        return 0xFF000000 | (gRed << 16);
        } else if (gGreen != length) {
            gGreen++;
            return 0xFF000000 | (length << 16) | (gGreen << 8);
        } else if (gBlue != length) {
            gBlue++;
            return 0xFF000000 | (length << 8) | gBlue;
        } else {
            gRed = 0; gGreen = 0; gBlue = 0; ifblue = true;
            return 0xFF000000;
        }
    }


        private void woah(int t, int w, int h) {
        System.arraycopy(dst, 0, snap, 0, w * h);

        int rx = rnd.nextInt(10);
        int ry = rnd.nextInt(10);
        int dw = w - 20;
        int dh = h - 20;
        if (dw <= 0 || dh <= 0) return;

        for (int dy = 0; dy < dh; dy++) {
            int y = ry + dy;
            if (y < 0 || y >= h) continue;
            int sy = (dy * h) / dh;
            if (sy < 0) sy = 0;
            if (sy >= h) sy = h - 1;
            int sRow = sy * w;
            int dRow = y * w;
            for (int dx = 0; dx < dw; dx++) {
                int x = rx + dx;
                if (x < 0 || x >= w) continue;
                int sx = (dx * w) / dw;
                if (sx < 0) sx = 0;
                if (sx >= w) sx = w - 1;
                dst[dRow + x] = snap[sRow + sx];
            }
        }
    }

    private void cur(int t, int w, int h) {
        curWalkX = rnd.nextInt(w);
        curWalkY = rnd.nextInt(h);
        int targetHeight = Math.max(48, Math.min(w, h) / 8);
        if (cachedImageBitmap != null && !cachedImageBitmap.isRecycled()) {
            drawBitmapAt(dst, w, h, cachedImageBitmap, curWalkX, curWalkY, targetHeight);
        }
    }

    private void shader1(int t, int w, int h, int[] buf) {
        int i = t;
        for (int x = 0; x < w; x++) {
            for (int y = 0; y < h; y++) {
                int index = y * w + x;
                int inverted = 0xFF000000 | (~buf[index] & 0x00FFFFFF);
                float fx = (float)((x + (i * 4)) ^ (x + y));
                float[] hsl = rgb2hsl(inverted);
                float newHue = (float)((fx / 300.0 + (double)y / h * 0.1) % 1.0);
                if (newHue < 0) newHue += 1f;
                int shifted = hsl2rgb(newHue, hsl[1], hsl[2]);
                buf[index] = 0xFF000000 | (~shifted & 0x00FFFFFF);
            }
        }
    }

    private void shader2(int t, int w, int h, int[] buf) {
        int i = t;
        for (int x = 0; x < w; x++) {
            for (int y = 0; y < h; y++) {
                int index = y * w + x;
                double inner = (double)((x + (i * 4)) ^ y);
                int fx = (int)((i * 4) * Math.cbrt(inner));
                float newHue = (float)(((double)fx / 300.0
                        + (double)y / h * 0.1
                        + (double)i / 1000.0) % 1.0);
                if (newHue < 0) newHue += 1f;
                buf[index] = hsl2rgb(newHue, 0.7f, 0.5f);
            }
        }
    }

    private void shader3(int t, int w, int h, int[] buf) {
        int n = w * h;
        for (int i = 0; i < n; i++) {
            int p = buf[i];
            int r = ((p >> 16) & 0xFF) + 225;
            int g = ((p >> 8)  & 0xFF) + 225;
            int b = ( p        & 0xFF) + 225;
            buf[i] = 0xFF000000 | ((r & 0xFF) << 16) | ((g & 0xFF) << 8) | (b & 0xFF);
        }
    }

  private void plgblt(int t, int w, int h) {
    plgbltAccum += PLGBLT_GROWTH;
    if (plgbltAccum > Math.min(w, h) * 0.5) {
        plgbltAccum = Math.min(w, h) * 0.5;
    }

    double total = plgbltAccum;
    if (total < 1.0) return;

    System.arraycopy(dst, 0, snap, 0, w * h);

    for (int dy = 0; dy < h; dy++) {
        double v = (double) dy / h;

        for (int dx = 0; dx < w; dx++) {
            double u = (double) dx / w;

            double shiftX = total * v;

            double shiftY = total * u * 0.4;

            int sx = dx - (int) shiftX;
            int sy = dy - (int) shiftY;

            if (sx >= 0 && sx < w && sy >= 0 && sy < h) {
                dst[dy * w + dx] = snap[sy * w + sx];
            }
        }
    }
}
    private void textout1(int t, int w, int h) {
        if (workBmp == null) return;
        workBmp.setPixels(dst, 0, w, 0, 0, w, h);
        Canvas wc = new Canvas(workBmp);
        Paint p = new Paint(Paint.ANTI_ALIAS_FLAG);
        p.setTypeface(comicSans);
        p.setTextSize(60f);
        p.setColor(Hue(239));
        p.setStyle(Paint.Style.FILL);

        int x = rnd.nextInt(w);
        int y = rnd.nextInt(h);
        float angle = rnd.nextInt(3600) / 10f;

        wc.save();
        wc.rotate(angle, x, y);
        wc.drawText("JSON.exe", x, y, p);
        wc.restore();

        workBmp.getPixels(dst, 0, w, 0, 0, w, h);
    }

    private void shader4(int t, int w, int h, int[] buf) {
        int n = w * h;
        for (int i = 0; i < n; i++) {
            int p = buf[i];
            int r = (p >> 16) & 0xFF;
            int g = (p >> 8)  & 0xFF;
            int b =  p        & 0xFF;
            int avg = Math.round((r + g + b) / 3f);
            r = (r - avg) & 0xFF;
            g = (g - avg) & 0xFF;
            b = (b - avg) & 0xFF;
            buf[i] = 0xFF000000 | (r << 16) | (g << 8) | b;
        }
    }

    private static final int[] BB_HZ = {
            22050, 11025, 11025, 11025, 11025
    };

    private byte bb(int stage, int t) {
        switch (stage) {
            case 0:
                return (byte)(((t << 2) ^ (t >> 4) ^ ((t << 4) & (t >> 8)))
                              | ((t << 1) & (t >> 4)));
            case 1:
                return (byte)((t << 2)
                              ^ ((t >> 4) & (t << 4) & t)
                              ^ 7
                              ^ ((t << 1) & (t >> 4)));
            case 2:
                return (byte)(t * ((((t >> (11 + t)) >> 8) & 123) & (t >> 3)));
            case 3:
                return (byte)(t * (((t >> 1) & (t >> 8) & 123) & (t >> 3)));
            case 4:
                return (byte)(t * ((((t >> 1) & (t >> 8)) ^ (23 & (t >> 3)))));
        }
        return 0;
    }

    private void startBeat(final int st, int sampleRate) {
        stopBeat();
        if (sampleRate <= 0) return;
        int min = AudioTrack.getMinBufferSize(sampleRate,
                AudioFormat.CHANNEL_OUT_MONO, AudioFormat.ENCODING_PCM_8BIT);
        if (min <= 0) min = sampleRate / 4;
        track = new AudioTrack.Builder()
                .setAudioAttributes(new AudioAttributes.Builder()
                        .setUsage(AudioAttributes.USAGE_MEDIA)
                        .setContentType(AudioAttributes.CONTENT_TYPE_MUSIC).build())
                .setAudioFormat(new AudioFormat.Builder()
                        .setEncoding(AudioFormat.ENCODING_PCM_8BIT)
                        .setSampleRate(sampleRate)
                        .setChannelMask(AudioFormat.CHANNEL_OUT_MONO).build())
                .setTransferMode(AudioTrack.MODE_STREAM)
                .setBufferSizeInBytes(min * 2)
                .build();
        beatRun = true;
        try { track.play(); } catch (Exception e) { Log.e(TAG, "play", e); return; }
        final int bufSize = min;
        beatThread = new Thread(() -> {
            byte[] buf = new byte[bufSize];
            int t = 0;
            while (beatRun) {
                for (int i = 0; i < buf.length; i++) buf[i] = bb(st, t++);
                try { track.write(buf, 0, buf.length, AudioTrack.WRITE_BLOCKING); }
                catch (Exception e) { break; }
            }
        }, "bytebeat");
        beatThread.start();
    }

    private void stopBeat() {
        beatRun = false;
        if (beatThread != null) {
            try { beatThread.join(300); } catch (InterruptedException ignored) {}
            beatThread = null;
        }
        if (track != null) {
            try { track.pause(); track.flush(); track.stop(); } catch (Exception ignored) {}
            try { track.release(); } catch (Exception ignored) {}
            track = null;
        }
    }

    @Override
    public void onDestroy() {
        destroying = true;
        super.onDestroy();
        ui.removeCallbacks(processLoop);
        if (stageTick != null) stageTimer.removeCallbacks(stageTick);
        stageTimer.removeCallbacksAndMessages(null);
        stopBeat();
        if (reader != null) { reader.setOnImageAvailableListener(null, null); reader.close(); reader = null; }
        if (vd != null) { vd.release(); vd = null; }
        if (mp != null) { mp.stop(); mp = null; }
        if (overlay != null) {
            overlay.setImageBitmap(null);
            try { wm.removeView(overlay); } catch (Exception ignored) {}
            overlay = null;
        }
        if (screen    != null && !screen.isRecycled())    screen.recycle();
        if (workBmp   != null && !workBmp.isRecycled())   workBmp.recycle();
        if (cachedImageBitmap != null && !cachedImageBitmap.isRecycled()) cachedImageBitmap.recycle();
        src = dst = snap = null;
    }

    @Override public IBinder onBind(Intent intent) { return null; }
}
