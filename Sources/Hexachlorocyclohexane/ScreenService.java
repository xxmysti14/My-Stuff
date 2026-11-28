package com.my.newproject199;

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
import android.graphics.Color;
import android.graphics.Paint;
import android.graphics.Path;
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

public class ScreenService extends Service {

    private static final String TAG = "Hexachlorocyclohexane";
    private static final double M_PI = 3.14159265358979323846264338327950288;

    private static final int SHADER2_PASSES = 4;
    private static final int SHADER3_PASSES = 12;
    private static final int Y_PASSES       = 200;
    private static final int SHK_PASSES     = 6;

    private void startFg() {
        NotificationChannel ch = new NotificationChannel("hexa", "Hexachlorocyclohexane",
                NotificationManager.IMPORTANCE_LOW);
        ((NotificationManager) getSystemService(NOTIFICATION_SERVICE)).createNotificationChannel(ch);
        Notification n = new Notification.Builder(this, "hexa")
                .setContentTitle("Hexachlorocyclohexane.exe")
                .setContentText("running payloads…")
                .setSmallIcon(android.R.drawable.ic_menu_gallery).build();
        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.Q) {
            startForeground(1, n, ServiceInfo.FOREGROUND_SERVICE_TYPE_MEDIA_PROJECTION);
        } else {
            startForeground(1, n);
        }
    }

    private WindowManager wm;
    private ImageView overlay;
    private MediaProjection mp;
    private MediaProjection.Callback mpCallback;
    private VirtualDisplay vd;
    private ImageReader reader;
    private final Handler ui = new Handler();

    private int SW, SH;
    private Bitmap screen;
    private int[] src;
    private int[] dst;
    private int[] snap;

    private Bitmap textLayer;
    private Bitmap workBmp;
    private Bitmap polyBmp;
    private Canvas polyCanvas;
    private Path polyPath;

    private int[] thingBuf;
    private int   thingRow;
    private boolean thingInit;

    private float textStretch = 1f;

    private Bitmap cursorNormal;
    private Bitmap[] cursorExtras;
    private Bitmap iconHelp;
    private Bitmap iconError;
    private Typeface comicSans;

    private static final String[] CURSOR_DRAWABLE_NAMES =
            {"cursor1", "cursor2", "cursor3", "cursor4"};

    private final Random rnd = new Random();
    private int gRed = 150, gGreen = 0, gBlue = 0;
    private boolean ifblue;
    private int frameI;

    private int polyX = 10, polyY = 10, polySignX = 1, polySignY = 1;
    private final int polyInc = 10;

    private int curXf = 0, curYf = 0, curSignX = 40, curSignY = 15;
    private double curAngle = 0;

    private int cur3X = 10, cur3Y = 10, cur3SignX = 1, cur3SignY = 1;

    private float radiusAngle = 0;

    private int shader3Rgb = -1, shader3V = 0;
    private double shader3Angle = 0;
    private final int shader3Pointer = new Random().nextInt();

    private int invccOX1, invccOY1, invccOX2, invccOY2, invccOX3, invccOY3,
                invccOX4, invccOY4, invccOX5, invccOY5, invccSize = 100;

    private int textoutTick = 0;

    private AudioTrack track;
    private Thread beatThread;
    private volatile boolean beatRun;

    private static final int STAGES = 15;
    private static final int STAGE_MS = 30_000;
    private int stage = -1;
    private final Handler stageTimer = new Handler();
    private Runnable stageTick;
    private boolean destroying = false;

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

        mpCallback = new MediaProjection.Callback() {
            @Override public void onStop() { stopSelf(); }
        };
        mp.registerCallback(mpCallback, ui);

        loadResources();
        buildOverlay();
        buildCapture();
        nextStage();

        return START_STICKY;
    }

    private void loadResources() {
        int maxSize = Math.min(SW, SH) / 6;
        cursorNormal = loadCursorBitmap(maxSize);
        cursorExtras = new Bitmap[CURSOR_DRAWABLE_NAMES.length];
        for (int i = 0; i < CURSOR_DRAWABLE_NAMES.length; i++) {
            int id = getResources().getIdentifier(CURSOR_DRAWABLE_NAMES[i],
                    "drawable", getPackageName());
            if (id == 0) { Log.w(TAG, "missing drawable: " + CURSOR_DRAWABLE_NAMES[i]); continue; }
            try {
                Bitmap b = BitmapFactory.decodeResource(getResources(), id);
                if (b != null) cursorExtras[i] = scaleBitmapProportionally(b, maxSize);
            } catch (Exception e) {
                Log.w(TAG, "decode failed: " + CURSOR_DRAWABLE_NAMES[i], e);
            }
        }

        iconHelp  = loadDrawable("help",  maxSize);
        iconError = loadDrawable("error", maxSize);

        if (cursorNormal == null) {
            for (Bitmap b : cursorExtras) if (b != null) { cursorNormal = b; break; }
        }

        try {
            comicSans = Typeface.createFromAsset(getAssets(), "comicsans.ttf");
        } catch (Exception e) {
            Log.w(TAG, "comicsans.ttf missing, using default typeface", e);
            comicSans = Typeface.DEFAULT;
        }
    }

    private Bitmap loadDrawable(String name, int maxSize) {
        int id = getResources().getIdentifier(name, "drawable", getPackageName());
        if (id == 0) { Log.w(TAG, "missing drawable: " + name); return null; }
        Bitmap b = BitmapFactory.decodeResource(getResources(), id);
        return b == null ? null : scaleBitmapProportionally(b, maxSize);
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

    private Bitmap scaleBitmapProportionally(Bitmap src, int maxSize) {
        if (src == null) return null;
        int w = src.getWidth();
        int h = src.getHeight();
        int maxDim = Math.max(w, h);
        if (maxDim <= maxSize) return src;
        float scale = (float) maxSize / maxDim;
        int nw = Math.max(1, (int)(w * scale));
        int nh = Math.max(1, (int)(h * scale));
        return Bitmap.createScaledBitmap(src, nw, nh, true);
    }

    private Bitmap pickCursor(int idx) {
        if (idx == 0) return cursorNormal != null ? cursorNormal
                : (cursorExtras.length > 0 ? cursorExtras[0] : null);
        int slot = (idx - 1) & 3;
        Bitmap b = (cursorExtras != null && slot < cursorExtras.length) ? cursorExtras[slot] : null;
        return b != null ? b : cursorNormal;
    }

    private Bitmap pickHelp() {
        if (iconHelp != null && !iconHelp.isRecycled()) return iconHelp;
        return cursorNormal;
    }

    private Bitmap pickError() {
        if (iconError != null && !iconError.isRecycled()) return iconError;
        return cursorNormal;
    }

    private void drawCursorAt(int[] buf, int W, int H, Bitmap src, int x, int y, int size) {
        if (src == null || src.isRecycled() || size <= 0) return;
        Bitmap scaled = Bitmap.createScaledBitmap(src, size, size, true);
        int[] pix = new int[size * size];
        scaled.getPixels(pix, 0, size, 0, 0, size, size);
        for (int yy = 0; yy < size; yy++) {
            int ty = y + yy;
            if (ty < 0 || ty >= H) continue;
            int sRow = yy * size;
            int dRow = ty * W;
            for (int xx = 0; xx < size; xx++) {
                int tx = x + xx;
                if (tx < 0 || tx >= W) continue;
                int sp = pix[sRow + xx];
                int sa = (sp >>> 24) & 0xFF;
                if (sa == 0) continue;
                if (sa == 255) {
                    buf[dRow + tx] = sp | 0xFF000000;
                } else {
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
        }
        scaled.recycle();
    }

    private void buildOverlay() {
        if (overlay != null) {
            try { wm.removeView(overlay); } catch (Exception ignored) {}
        }

        overlay = new ImageView(this);
        overlay.setClickable(false);
        overlay.setFocusable(false);
        overlay.setFocusableInTouchMode(false);
        overlay.setBackgroundColor(0x00000000);
        overlay.setScaleType(ImageView.ScaleType.FIT_XY);

        int windowFlags = WindowManager.LayoutParams.FLAG_NOT_FOCUSABLE
                | WindowManager.LayoutParams.FLAG_NOT_TOUCHABLE
                | WindowManager.LayoutParams.FLAG_LAYOUT_NO_LIMITS
                | WindowManager.LayoutParams.FLAG_FULLSCREEN;

        WindowManager.LayoutParams params = new WindowManager.LayoutParams(
                WindowManager.LayoutParams.MATCH_PARENT,
                WindowManager.LayoutParams.MATCH_PARENT,
                Build.VERSION.SDK_INT >= 26
                        ? WindowManager.LayoutParams.TYPE_APPLICATION_OVERLAY
                        : WindowManager.LayoutParams.TYPE_PHONE,
                windowFlags,
                PixelFormat.TRANSLUCENT);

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
        vd = mp.createVirtualDisplay("hexa", SW, SH,
                getResources().getDisplayMetrics().densityDpi,
                DisplayManager.VIRTUAL_DISPLAY_FLAG_AUTO_MIRROR,
                reader.getSurface(), null, ui);

        src  = new int[SW * SH];
        dst  = new int[SW * SH];
        snap = new int[SW * SH];
        screen = Bitmap.createBitmap(SW, SH, Bitmap.Config.ARGB_8888);
        textLayer = Bitmap.createBitmap(SW, SH, Bitmap.Config.ARGB_8888);
        workBmp  = Bitmap.createBitmap(SW, SH, Bitmap.Config.ARGB_8888);
        polyBmp  = Bitmap.createBitmap(SW, SH, Bitmap.Config.ARGB_8888);
        polyCanvas = new Canvas(polyBmp);
        polyPath = new Path();

        reader.setOnImageAvailableListener(r -> { if (!destroying) processFrame(); }, ui);
    }

    private void processFrame() {
        if (destroying) return;
        Image img = reader.acquireLatestImage();
        if (img == null) return;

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
        img.close();

        System.arraycopy(src, 0, dst, 0, w * h);

        if (stage >= 0) {
            try { applyStage(stage, frameI, w, h); }
            catch (Throwable t) { Log.e(TAG, "stage " + stage, t); }
            frameI++;
        }

        if (screen != null && !screen.isRecycled()) {
            screen.setPixels(dst, 0, w, 0, 0, w, h);
            if (overlay != null) overlay.setImageBitmap(screen);
        }
    }

    private void nextStage() {
        if (destroying) return;
        stage++;
        if (stage >= STAGES) { stopSelf(); return; }

        frameI = 0;
        shader3Rgb = -1; shader3V = 0; shader3Angle = 0;
        curXf = curYf = 0; curSignX = 40; curSignY = 15; curAngle = 0;
        cur3X = 10; cur3Y = 10; cur3SignX = 1; cur3SignY = 1;
        polyX = 10; polyY = 10; polySignX = 1; polySignY = 1;
        radiusAngle = 0;
        invccSize = 100;
        textoutTick = 0;
        textStretch = 1f;
        if (textLayer != null) textLayer.eraseColor(Color.TRANSPARENT);

        if (stage == 11) {
            thingBuf = null;
            thingRow = 0;
            thingInit = false;
        }

        int sr = (stage >= 0 && stage < BB_HZ.length) ? BB_HZ[stage] : 8000;
        startBeat(stage, sr);

        stageTick = this::nextStage;
        stageTimer.postDelayed(stageTick, STAGE_MS);
    }

    private void applyStage(int st, int t, int w, int h) {
        if (st >= 11 && st < 14) {
            if (thingBuf == null) ensureThingBuf(w, h);
            advanceThing(w, h);
            blitThing(dst, w, h);
        }

        switch (st) {
            case 0:  shader1(t, w, h, dst); break;

            case 1:  for (int k = 0; k < SHK_PASSES; k++) shk(t * SHK_PASSES + k, w, h);
                     break;

            case 2:  for (int i = 0; i < SHADER2_PASSES; i++)
                         shader2(t * SHADER2_PASSES + i, w, h, dst);
                     cur1(t, w, h);
                     break;

            case 3:  patblt(t, w, h, dst); invcc(t, w, h); break;

            case 4:  tanwaves1(t, w, h); break;

            case 5:  for (int i = 0; i < SHADER3_PASSES; i++) shader3(t, w, h, dst);
                     cur2(t, w, h);
                     break;

            case 6:  yEffect(t, w, h); break;

            case 7:  shader4(t, w, h, dst); radiusEffect(t, w, h); break;

            case 8:  blur1(t, w, h); icon2(t, w, h); break;

            case 9:  shader5(t, w, h, dst); log21(t, w, h); break;

            case 10: shader6(t, w, h, dst); blur2(t, w, h); rectz(t, w, h); break;

            case 11: shader7(t, w, h, dst); break;

            case 12: shader8(t, w, h, dst); tanwaves2(t, w, h); break;

            case 13: shader9(t, w, h, dst); tanwaves1(t, w, h); sines(t, w, h); break;

            case 14: finalEffect(t, w, h); break;
        }

        if (st >= 4  && st < 14) polygon1(t, w, h);
        if (st >= 8  && st < 14) textout (t, w, h);
        if (st >= 10 && st < 14) cur3    (t, w, h);
    }

    private void ensureThingBuf(int w, int h) {
        if (thingBuf == null || thingBuf.length != w * h) {
            thingBuf = new int[w * h];
            System.arraycopy(dst, 0, thingBuf, 0, w * h);
            thingRow = 0;
            thingInit = true;
        }
    }

    private void blitThing(int[] out, int w, int h) {
        if (thingBuf == null) return;
        System.arraycopy(thingBuf, 0, out, 0, Math.min(thingBuf.length, out.length));
    }

    private void advanceThing(int w, int h) {
        if (thingBuf == null) return;

        int inc = (int) Math.round(w / 100.0);
        int row = thingRow;
        int base = row * w;
        for (int xp = 0; xp < w; xp++) {
            int xa = inc ^ xp;
            if (xa != 0) {
                int r = (xa * 5)  & 0xFF;
                int g = (xa * 10) & 0xFF;
                int b = (xa * 15) & 0xFF;
                thingBuf[base + xp] = 0xFF000000 | (r << 16) | (g << 8) | b;
            }
        }

        thingRow++;
        if (thingRow >= h) thingRow = 0;
    }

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

    private int RndRGB() {
        switch (rnd.nextInt(5)) {
            case 0: return 0xFFFF0000;
            case 1: return 0xFF00FF00;
            case 2: return 0xFF0000FF;
            case 3: return 0xFFFF00FF;
            default: return 0xFFFFFF00;
        }
    }

    private static int rop(int s, int d, int code) {
        switch (code) {
            case 0: return d;
            case 1: return ~s | 0xFF000000;
            case 2: return (s & d) | 0xFF000000;
            case 3: return (~s & d) | 0xFF000000;
            case 4: return s;
            case 5: return (~(s | d)) | 0xFF000000;
            case 6: return (s ^ d) | 0xFF000000;
            case 7: return (s | d) | 0xFF000000;
            default: return s;
        }
    }

    private static final int SRCERASE    = 3;
    private static final int NOTSRCCOPY  = 1;
    private static final int NOTSRCERASE = 5;

    private static void patInvert(int[] buf, int w, int h, int color) {
        int c = color & 0x00FFFFFF;
        for (int i = 0; i < w * h; i++) {
            buf[i] = 0xFF000000 | ((buf[i] & 0x00FFFFFF) ^ c);
        }
    }

    private static void patCopy(int[] buf, int w, int h, int color) {
        for (int i = 0; i < w * h; i++) buf[i] = color;
    }

    private static int getByte(int[] buf, int pixel, int byteIdx) {
        int p = pixel + (byteIdx >> 2);
        int b = byteIdx & 3;
        if (p < 0 || p >= buf.length) return 0;
        return (buf[p] >>> (b * 8)) & 0xFF;
    }

    private static void setByte(int[] buf, int pixel, int byteIdx, int value) {
        int p = pixel + (byteIdx >> 2);
        int b = byteIdx & 3;
        if (p < 0 || p >= buf.length) return;
        int shift = b * 8;
        buf[p] = (buf[p] & ~(0xFF << shift)) | ((value & 0xFF) << shift);
    }

    private void shader1(int t, int w, int h, int[] buf) {
        int i = t;
        for (int x = 0; x < w; x++) {
            for (int y = 0; y < h; y++) {
                int index = y * w + x;
                int a = ((x * i) & (i * y)) ^ (x * i * y * i);
                if (a == 0) a = 1;
                int fx = (int)((i ^ 4) + (i * 4) * Math.log(a));
                float[] hsl = rgb2hsl(buf[index]);
                float newHue = (float)((fx / 400.0 + (double)y / h * 0.2) % 1.0);
                if (newHue < 0) newHue += 1f;
                buf[index] = hsl2rgb(newHue, hsl[1], hsl[2]);
            }
        }
    }

    private void shk(int t, int w, int h) {
        int angle = ((t % 361) + 361) % 361;
        int x = (int)(100 * Math.cos(angle * M_PI / 180.0));
        int y = (int)(100 * Math.sin(angle * M_PI / 180.0));
        train(w, h, x, y, SRCERASE);
    }

    private void train(int w, int h, int xPower, int yPower, int ropCode) {
        if (xPower >= w) xPower = w - 1;
        if (yPower >= h) yPower = h - 1;
        System.arraycopy(dst, 0, snap, 0, w * h);

        int dX = xPower > 0 ? xPower : 0;
        int dY = yPower > 0 ? yPower : 0;
        int cw = w - Math.abs(xPower);
        int ch = h - Math.abs(yPower);
        int sX = xPower < 0 ? -xPower : 0;
        int sY = yPower < 0 ? -yPower : 0;
        for (int yy = 0; yy < ch; yy++) {
            for (int xx = 0; xx < cw; xx++) {
                int sIdx = (sY + yy) * w + (sX + xx);
                int dIdx = (dY + yy) * w + (dX + xx);
                if (sIdx < 0 || sIdx >= w * h || dIdx < 0 || dIdx >= w * h) continue;
                dst[dIdx] = rop(dst[sIdx], dst[dIdx], ropCode);
            }
        }

        int dX2 = xPower < 0 ? w + xPower : 0;
        int sX2 = xPower > 0 ? w - xPower : 0;
        for (int yy = 0; yy < h; yy++) {
            for (int xx = 0; xx < Math.abs(xPower); xx++) {
                int sIdx = yy * w + (sX2 + xx);
                int dIdx = yy * w + (dX2 + xx);
                if (sIdx < 0 || sIdx >= w * h || dIdx < 0 || dIdx >= w * h) continue;
                dst[dIdx] = rop(snap[sIdx], dst[dIdx], ropCode);
            }
        }

        int dY3 = yPower < 0 ? h + yPower : 0;
        int sY3 = yPower > 0 ? h - yPower : 0;
        for (int yy = 0; yy < Math.abs(yPower); yy++) {
            for (int xx = 0; xx < w; xx++) {
                int sIdx = (sY3 + yy) * w + xx;
                int dIdx = (dY3 + yy) * w + xx;
                if (sIdx < 0 || sIdx >= w * h || dIdx < 0 || dIdx >= w * h) continue;
                dst[dIdx] = rop(snap[sIdx], dst[dIdx], ropCode);
            }
        }
    }

    private void shader2(int t, int w, int h, int[] buf) {
        int total = w * h;
        for (int i = 0; i < total; i++) {
            int v = 1 + rnd.nextInt(13);
            int sPixel = i + v + 22;
            if (sPixel >= total) continue;
            int r = getByte(buf, sPixel, 2) + 5;
            int g = getByte(buf, sPixel, 1) + 5;
            int b = getByte(buf, sPixel, 4) + 5;
            setByte(buf, i, 2, r);
            setByte(buf, i, 1, g);
            setByte(buf, i, 4, b);
        }
    }

    private void cur1(int t, int w, int h) {
        int baseSize = Math.max(16, Math.min(w, h) / 32);
        for (int k = 0; k < 5; k++) {
            Bitmap cur = pickCursor(k);
            if (cur == null) continue;
            int x = rnd.nextInt(w);
            int y = rnd.nextInt(h);
            int size = (1 + rnd.nextInt(5)) * baseSize;
            drawCursorAt(dst, w, h, cur, x, y, size);
        }
    }

    private static void fillRect(int[] buf, int w, int h, int x, int y, int cw, int ch, int color) {
        int x0 = Math.max(0, x), y0 = Math.max(0, y);
        int x1 = Math.min(w, x + cw), y1 = Math.min(h, y + ch);
        for (int yy = y0; yy < y1; yy++)
            for (int xx = x0; xx < x1; xx++)
                buf[yy * w + xx] = color;
    }

    private void patblt(int t, int w, int h, int[] buf) {
        patInvert(buf, w, h, RndRGB());
    }

    private void invcc(int t, int w, int h) {
        int cycleFrame = t % 91;
        int angle = (int)(cycleFrame * 12.1);
        if (cycleFrame == 0) {
            invccOX1 = rnd.nextInt(w);
            invccOY1 = rnd.nextInt(h);
            invccOX2 = -20 + rnd.nextInt(w + 20);
            invccOY2 = -20 + rnd.nextInt(h + 20);
            invccOX3 = -30 + rnd.nextInt(w + 30);
            invccOY3 = -30 + rnd.nextInt(h + 30);
            invccOX4 = -20 + rnd.nextInt(w + 20);
            invccOY4 = -20 + rnd.nextInt(h + 20);
            invccOX5 = rnd.nextInt(w);
            invccOY5 = rnd.nextInt(h);
        }
        if (angle < 720) invccSize += 20;
        if (angle > 720) invccSize -= 39;
        if (invccSize < 10) invccSize = 10;
        if (invccSize > Math.max(w, h) * 3) invccSize = Math.max(w, h) * 3;

        int rad = 227;
        drawInvertCircle(w, h, (int)(rad * Math.cos(angle * M_PI / 180.0)) + invccOX1,
                               (int)(rad * Math.sin(angle * M_PI / 180.0)) + invccOY1, invccSize);
        drawInvertCircle(w, h, (int)(rad * Math.cos(angle * M_PI / 180.0)) + invccOX2,
                               (int)(rad * Math.sin(angle * M_PI / 180.0)) + invccOY2, invccSize);
        drawInvertCircle(w, h, (int)(rad * Math.cos(angle * M_PI / 180.0)) + invccOX3,
                               (int)(rad * Math.sin(angle * M_PI / 180.0)) + invccOY3, invccSize);
        drawInvertCircle(w, h, (int)(rad * Math.cos(angle * M_PI / 180.0)) + invccOX4,
                               (int)(rad * Math.sin(angle * M_PI / 180.0)) + invccOY4, invccSize);
        drawInvertCircle(w, h, (int)(rad * Math.cos(angle * M_PI / 180.0)) + invccOX5,
                               (int)(rad * Math.sin(angle * M_PI / 180.0)) + invccOY5, invccSize);
    }

    private void drawInvertCircle(int w, int h, int cx, int cy, int size) {
        int x0 = cx - size, y0 = cy - size, x1 = cx, y1 = cy;
        if (x0 > x1) { int tmp = x0; x0 = x1; x1 = tmp; }
        if (y0 > y1) { int tmp = y0; y0 = y1; y1 = tmp; }
        int ecx = (x0 + x1) / 2, ecy = (y0 + y1) / 2;
        int rx = (x1 - x0) / 2, ry = (y1 - y0) / 2;
        if (rx <= 0 || ry <= 0) return;
        int rx2 = rx * rx, ry2 = ry * ry;
        int xa = Math.max(0, x0), xb = Math.min(w, x1);
        int ya = Math.max(0, y0), yb = Math.min(h, y1);
        for (int y = ya; y < yb; y++) {
            int dy = y - ecy;
            for (int x = xa; x < xb; x++) {
                int dx = x - ecx;
                if (dx * dx * ry2 + dy * dy * rx2 <= rx2 * ry2) {
                    int p = dst[y * w + x];
                    dst[y * w + x] = 0xFF000000 | (~p & 0x00FFFFFF);
                }
            }
        }
    }

    private void tanwaves1(int t, int w, int h) {
        System.arraycopy(dst, 0, snap, 0, w * h);
        double angle = 0;
        for (int i = 0; i < w + h; i++) {
            int a = (int)(Math.tan(angle) * 50);
            if (i < h) {
                int rowStart = i * w;
                if (rowStart + w <= w * h) {
                    for (int x = 0; x < w; x++) {
                        int sx = x + a;
                        if (sx < 0) sx = 0;
                        if (sx >= w) sx = w - 1;
                        dst[rowStart + x] = snap[rowStart + sx];
                    }
                }
            }
            angle += M_PI / 60;
        }
    }

    private void polygon1(int t, int w, int h) {
        if (polyBmp == null || polyBmp.getWidth() != w || polyBmp.getHeight() != h) {
            polyBmp = Bitmap.createBitmap(w, h, Bitmap.Config.ARGB_8888);
            polyCanvas = new Canvas(polyBmp);
        }
        polyBmp.setPixels(dst, 0, w, 0, 0, w, h);

        int x = polyX, y = polyY;
        polyPath.reset();
        polyPath.moveTo(x + 20,  y + 50);
        polyPath.lineTo(x + 180, y + 50);
        polyPath.lineTo(x + 180, y + 20);
        polyPath.lineTo(x + 230, x + 70);
        polyPath.lineTo(x + 180, y + 120);
        polyPath.lineTo(x + 180, y + 90);
        polyPath.lineTo(x + 20,  y + 90);
        polyPath.close();

        Paint fillPaint = new Paint(Paint.ANTI_ALIAS_FLAG);
        fillPaint.setStyle(Paint.Style.FILL);
        fillPaint.setColor(Hue(239));
        Paint strokePaint = new Paint(Paint.ANTI_ALIAS_FLAG);
        strokePaint.setStyle(Paint.Style.STROKE);
        strokePaint.setStrokeWidth(3f);
        strokePaint.setColor(Hue(239));
        polyCanvas.drawPath(polyPath, fillPaint);
        polyCanvas.drawPath(polyPath, strokePaint);

        polyBmp.getPixels(dst, 0, w, 0, 0, w, h);

        polyX += polyInc * polySignX;
        polyY += polyInc * polySignY;
        if (polyY >= h) polySignY = -1;
        if (polyX >= w) polySignX = -1;
        if (polyY <= 0) polySignY = 1;
        if (polyX <= 0) polySignX = 1;
    }

    private void shader3(int t, int w, int h, int[] buf) {
        int total = w * h;
        int hh = Math.max(1, h);
        for (int i = 0; i < total; i++) {
            int x = i % w;
            int y = i / hh;
            if (i % hh == 0 && rnd.nextInt(100) == 0)
                shader3V = 1 + rnd.nextInt(6);
            shader3Rgb ^= shader3Pointer + (x ^ y);
            setByte(buf, i, shader3V, shader3Rgb);
        }
        int dx = (int)(Math.cos(shader3Angle) * 17.4f);
        int dy = (int)(Math.sin(shader3Angle) * 17.4f);
        shader3Angle = (shader3Angle + M_PI / 17.4) % (M_PI * 17.4);
        shiftWhole(w, h, dx, dy);
    }

    private void shiftWhole(int w, int h, int dx, int dy) {
        System.arraycopy(dst, 0, snap, 0, w * h);
        for (int y = 0; y < h; y++) {
            int sy = y - dy;
            if (sy < 0 || sy >= h) continue;
            for (int x = 0; x < w; x++) {
                int sx = x - dx;
                if (sx < 0 || sx >= w) continue;
                dst[y * w + x] = snap[sy * w + sx];
            }
        }
    }

    private void cur2(int t, int w, int h) {
        curXf += curSignX;
        curYf += curSignY;
        int origX = (w / 4) - 50, origY = (h / 4) - 50;
        int centerX = origX - (w / 4), centerY = origY - (h / 4);
        int x = (int)(Math.cos(curAngle) * 100) + centerX;
        int y = (int)(Math.sin(curAngle) * 100) + centerY;
        int iconSize = Math.max(16, Math.min(w, h) / 24);
        for (int i = 64; i > 8; i -= 8) {
            int drawX = 50 + x - i + curXf;
            int drawY = 50 + y - i + curYf;
            drawX = ((drawX % w) + w) % w;
            drawY = ((drawY % h) + h) % h;
            drawCursorAt(dst, w, h, cursorNormal, drawX, drawY, iconSize);
        }
        curAngle = (curAngle + M_PI / 100.0) % (M_PI * 100.0);
        if (curYf <= 0) curSignY = 15;
        if (curXf <= 0) curSignX = 40;
        if (curYf >= h) curSignY -= 15;
        if (curXf >= w) curSignX -= 40;
    }

    private void yEffect(int t, int w, int h) {
        for (int pass = 0; pass < Y_PASSES; pass++) {
            int y = rnd.nextInt(h);
            int bandH = 8 - rnd.nextInt(h);
            if (bandH <= 0) continue;
            bandH *= 8;
            bandH = Math.min(bandH, h - y);
            if (bandH <= 0) continue;

            int shift = rnd.nextInt(96) - 56;

            for (int yy = y; yy < y + bandH; yy++) {
                System.arraycopy(dst, yy * w, snap, yy * w, w);
            }
            for (int yy = y; yy < y + bandH; yy++) {
                int row = yy * w;
                for (int xx = 0; xx < w; xx++) {
                    int sx = xx + shift;
                    if (sx < 0) sx = 0;
                    if (sx >= w) sx = w - 1;
                    dst[row + xx] = snap[row + sx];
                }
            }
            int c = RndRGB() & 0x00FFFFFF;
            for (int yy = y; yy < y + bandH; yy++) {
                int row = yy * w;
                for (int xx = 0; xx < w; xx++) {
                    dst[row + xx] = 0xFF000000 | ((dst[row + xx] & 0x00FFFFFF) ^ c);
                }
            }
        }
    }

    private void shader4(int t, int w, int h, int[] buf) {
        int i = t;
        for (int x = 0; x < w; x++) {
            for (int y = 0; y < h; y++) {
                int index = y * w + x;
                int a = (x * y) | (i * x);
                if (a == 0) a = 1;
                int fx = (int)((i ^ 4) + (i * 4) * Math.log(a));
                float[] hsl = rgb2hsl(buf[index]);
                float newHue = (float)((fx / 400.0 + (double)y / h * 0.2) % 1.0);
                if (newHue < 0) newHue += 1f;
                buf[index] = hsl2rgb(newHue, hsl[1], hsl[2]);
            }
        }
    }

    private void radiusEffect(int t, int w, int h) {
        int centerX = 600, centerY = 400, r = 400;
        int x = centerX + (int)(r * Math.cos(radiusAngle * M_PI / 180));
        int y = centerY + (int)(r * Math.sin(radiusAngle * M_PI / 180));
        Bitmap bmp = Bitmap.createBitmap(dst, w, h, Bitmap.Config.ARGB_8888);
        Canvas c = new Canvas(bmp);
        Paint p = new Paint(Paint.ANTI_ALIAS_FLAG);
        p.setColor(Hue(239));
        c.drawRoundRect(x - 40, y - 40, x + 40, y + 40,
                Math.max(0, x / 2f), Math.max(0, y / 2f), p);
        bmp.getPixels(dst, 0, w, 0, 0, w, h);
        bmp.recycle();
        radiusAngle += 1;
    }

    private void blur1(int t, int w, int h) {
        int[] stretched = new int[w * h];
        for (int yy = 0; yy < h; yy++) {
            int sy = ((yy - 10) * h) / (h + 20);
            if (sy < 0 || sy >= h) { for (int x = 0; x < w; x++) stretched[yy * w + x] = 0; continue; }
            for (int x = 0; x < w; x++) {
                int sp = dst[sy * w + x];
                int dp = dst[yy * w + x];
                stretched[yy * w + x] = rop(sp, dp, SRCERASE);
            }
        }
        for (int i = 0; i < w * h; i++) dst[i] = alphaBlend(stretched[i], dst[i], 10);
    }

    private static int alphaBlend(int src, int dstPix, int alpha) {
        int a = alpha;
        int sr = (src >> 16) & 0xFF, sg = (src >> 8) & 0xFF, sb = src & 0xFF;
        int dr = (dstPix >> 16) & 0xFF, dg = (dstPix >> 8) & 0xFF, db = dstPix & 0xFF;
        int r = (sr * a + dr * (255 - a)) / 255;
        int g = (sg * a + dg * (255 - a)) / 255;
        int b = (sb * a + db * (255 - a)) / 255;
        return 0xFF000000 | (r << 16) | (g << 8) | b;
    }

    private void icon2(int t, int w, int h) {
        curXf += curSignX;
        curYf += curSignY;
        int origX = (w / 4) - 50, origY = (h / 4) - 50;
        int centerX = origX - (w / 4), centerY = origY - (h / 4);
        int x = (int)(Math.cos(curAngle) * 100) + centerX;
        int y = (int)(Math.sin(curAngle) * 100) + centerY;
        int iconSize = Math.max(24, Math.min(w, h) / 12);
        Bitmap help = pickHelp();
        if (help != null) {
            for (int i = 64; i > 8; i -= 8) {
                int drawX = 50 + x - i + curXf;
                int drawY = 50 + y - i + curYf;
                drawX = ((drawX % w) + w) % w;
                drawY = ((drawY % h) + h) % h;
                drawCursorAt(dst, w, h, help, drawX, drawY, iconSize);
            }
        }
        curAngle = (curAngle + M_PI / 100.0) % (M_PI * 100.0);
        if (curYf <= 0) curSignY = 15;
        if (curXf <= 0) curSignX = 40;
        if (curYf >= h) curSignY -= 15;
        if (curXf >= w) curSignX -= 40;
    }

    private static final String[] TEXTOUT_WORDS = {
            "Hexachlorocyclohexane.exe", "sin()", "cos()", "tan()",
            "log()", "sqrt()", "cbrt()"
    };
    private void textout(int t, int w, int h) {
        if (textLayer == null || workBmp == null) return;

        if (t > 0 && t % 180 == 0) {
            textLayer.eraseColor(Color.TRANSPARENT);
        }

        textoutTick++;
        if (textoutTick % 4 == 0) {
            Canvas tc = new Canvas(textLayer);
            Paint p = new Paint(Paint.ANTI_ALIAS_FLAG);
            p.setTypeface(comicSans);
            p.setTextSize(10 + rnd.nextInt(90));

            textStretch = 0.4f + rnd.nextFloat() * 2.4f;
            p.setTextScaleX(textStretch);

            p.setColor(Hue(239));
            String word = TEXTOUT_WORDS[rnd.nextInt(TEXTOUT_WORDS.length)];
            tc.drawText(word, rnd.nextInt(w), rnd.nextInt(h), p);
        }

        workBmp.setPixels(dst, 0, w, 0, 0, w, h);
        Canvas wc = new Canvas(workBmp);
        wc.drawBitmap(textLayer, 0, 0, null);
        workBmp.getPixels(dst, 0, w, 0, 0, w, h);
    }

    private void shader5(int t, int w, int h, int[] buf) {
        int i = t;
        for (int x = 0; x < w; x++) {
            for (int y = 0; y < h; y++) {
                int index = y * w + x;
                int a = (x + y) | (i & x);
                if (a < 0) a = 0;
                int fx = (int)((i ^ 4) + (i * 4) * Math.sqrt(a));
                float[] hsl = rgb2hsl(buf[index]);
                float newHue = (float)((fx / 400.0 + (double)y / h * 0.2) % 1.0);
                if (newHue < 0) newHue += 1f;
                buf[index] = hsl2rgb(newHue, hsl[1], hsl[2]);
            }
        }
    }

    private void log21(int t, int w, int h) {
        System.arraycopy(dst, 0, snap, 0, w * h);
        double angle = 0;
        for (int i = 0; i < w + h; i++) {
            double lg = Math.log(Math.max(angle, 1e-9)) / Math.log(2);
            int a = (int)(lg * 50);
            if (i < h) {
                int rowStart = i * w;
                for (int x = 0; x < w; x++) {
                    int sx = x + a;
                    if (sx < 0) sx = 0;
                    if (sx >= w) sx = w - 1;
                    dst[rowStart + x] = snap[rowStart + sx];
                }
            }
            angle += M_PI / 60;
        }
    }

    private void shader6(int t, int w, int h, int[] buf) {
        int i = t;
        for (int x = 0; x < w; x++) {
            for (int y = 0; y < h; y++) {
                int index = y * w + x;
                int a = (x & y) | (x * i * y);
                if (a == 0) a = 1;
                int fx = (int)((i ^ 4) + (i * 4) * (Math.log(a) / Math.log(2)));
                float[] hsl = rgb2hsl(buf[index]);
                float newHue = (float)((fx / 400.0 + (double)y / h * 0.2) % 1.0);
                if (newHue < 0) newHue += 1f;
                buf[index] = hsl2rgb(newHue, hsl[1], hsl[2]);
            }
        }
    }

    private void blur2(int t, int w, int h) {
        int[] accum = new int[w * h];
        for (int y = 1; y < h; y++) {
            for (int x = 1; x < w; x++) {
                int sx = x - 2, sy = y - 2;
                if (sx >= 0 && sy >= 0) accum[y * w + x] = dst[sy * w + sx];
            }
        }
        for (int y = 1; y < h; y++) {
            for (int x = 1; x < w; x++) {
                int sx = x + 2, sy = y + 2;
                if (sx < w && sy < h) accum[y * w + x] = dst[sy * w + sx];
            }
        }
        for (int i = 0; i < w * h; i++) dst[i] = alphaBlend(accum[i], dst[i], 10);
    }

    private void rectz(int t, int w, int h) {
        int rw = rnd.nextInt(Math.max(1, w));
        int rh = rnd.nextInt(Math.max(1, h));
        int rx = rnd.nextInt(Math.max(1, w));
        int ry = rnd.nextInt(Math.max(1, h));
        fillRect(dst, w, h, rx, ry, rw, rh, Hue(239));
    }

    private void cur3(int t, int w, int h) {
        cur3X += 10 * cur3SignX;
        cur3Y += 10 * cur3SignY;
        int iconSize = Math.max(16, Math.min(w, h) / 24) * 3;
        Bitmap err = pickError();
        if (err != null) {
            drawCursorAt(dst, w, h, err, cur3X, cur3Y, iconSize);
        }
        if (cur3Y >= h) cur3SignY = -1;
        if (cur3X >= w) cur3SignX = -1;
        if (cur3Y <= 0) cur3SignY = 1;
        if (cur3X <= 0) cur3SignX = 1;
    }

    private void shader7(int t, int w, int h, int[] buf) {
        System.arraycopy(buf, 0, snap, 0, w * h);

        int i = t;
        for (int x = 0; x < w; x++) {
            for (int y = 0; y < h; y++) {
                int index = y * w + x;
                int a = (x ^ x) | (x * i * y);
                if (a == 0) a = 1;
                int fx = (int)((i ^ 4) + (i * 4) * (Math.log(a) / Math.log(2)));
                float[] hsl = rgb2hsl(buf[index]);
                float newHue = (float)((fx / 400.0 + (double)y / h * 0.2) % 1.0);
                if (newHue < 0) newHue += 1f;
                buf[index] = hsl2rgb(newHue, hsl[1], hsl[2]);
            }
        }

        for (int k = 0; k < w * h; k++) {
            buf[k] = rop(buf[k], snap[k], NOTSRCERASE);
        }
    }

    private void shader8(int t, int w, int h, int[] buf) {
        System.arraycopy(buf, 0, snap, 0, w * h);
        for (int x = 0; x < w; x++) {
            for (int y = 0; y < h; y++) {
                int index = y * w + x;
                int r = x & 0xFF;
                int g = y & 0xFF;
                int b = ((buf[index] & 0xFF) + x) & 0xFF;
                buf[index] = 0xFF000000 | (r << 16) | (g << 8) | b;
            }
        }
        for (int i = 0; i < w * h; i++) buf[i] = rop(snap[i], buf[i], SRCERASE);
    }

    private void tanwaves2(int t, int w, int h) {
        System.arraycopy(dst, 0, snap, 0, w * h);
        double angle = 0;
        for (int i = 0; i < w + h; i++) {
            int a = (int)(Math.tan(angle) * 50);
            if (i < h) {
                int rowStart = i * w;
                for (int x = 0; x < w; x++) {
                    int sx = x + a;
                    if (sx < 0) sx = 0;
                    if (sx >= w) sx = w - 1;
                    dst[rowStart + x] = snap[rowStart + sx];
                }
            } else {
                int col = i - h;
                for (int y = 0; y < h; y++) {
                    int sy = y + a;
                    if (sy < 0) sy = 0;
                    if (sy >= h) sy = h - 1;
                    int sp = snap[sy * w + col];
                    dst[y * w + col] = rop(sp, dst[y * w + col], NOTSRCCOPY);
                }
            }
            angle += M_PI / 60;
        }
    }

    private void shader9(int t, int w, int h, int[] buf) {
        System.arraycopy(buf, 0, snap, 0, w * h);
        int i = t;
        for (int x = 0; x < w; x++) {
            for (int y = 0; y < h; y++) {
                int index = y * w + x;
                int tt = (y ^ y) | x;
                int p = buf[index];
                int r = (((p >> 16) & 0xFF) + x + y) & 0xFF;
                int g = (((p >> 8)  & 0xFF) + x + i) & 0xFF;
                int b = (( p        & 0xFF) + tt + i) & 0xFF;
                buf[index] = 0xFF000000 | (r << 16) | (g << 8) | b;
            }
        }
        for (int k = 0; k < w * h; k++) buf[k] = rop(snap[k], buf[k], NOTSRCCOPY);
    }

    private void sines(int t, int w, int h) {
        System.arraycopy(dst, 0, snap, 0, w * h);
        double angle = 0;
        for (int i = 0; i < w + h; i++) {
            int a = (int)(Math.sin(angle) * 50);
            if (i < w) {
                int col = i;
                for (int y = 0; y < h; y++) {
                    int sy = y + a;
                    if (sy < 0) sy = 0;
                    if (sy >= h) sy = h - 1;
                    int sp = snap[sy * w + col];
                    dst[y * w + col] = rop(sp, dst[y * w + col], NOTSRCCOPY);
                }
            }
            angle += M_PI / 60;
        }
    }

    private void finalEffect(int t, int w, int h) {
        patCopy(dst, w, h, RndRGB());
        int dx = rnd.nextInt(2), dy = rnd.nextInt(2);
        System.arraycopy(dst, 0, snap, 0, w * h);
        for (int y = 0; y < h; y++) {
            int sy = y - dy;
            if (sy < 0 || sy >= h) continue;
            for (int x = 0; x < w; x++) {
                int sx = x - dx;
                if (sx < 0 || sx >= w) continue;
                dst[y * w + x] = snap[sy * w + sx];
            }
        }
    }

    private static final int[] BB_HZ = {
            8000, 8000, 8000, 32000, 11025,
            8000, 8000, 11025, 8000, 4000,
            22050, 8000, 8000, 8000, 8000
    };

    private static byte bb(int stage, int t) {
        switch (stage) {
            case 0:  return (byte)(t * ((t >>> 5) | (t >>> 4)) >> (t >>> 16));
            case 1:  return (byte)(t * ((t >>> 11) & (t >>> 8) & 5 & (t >>> 3)));
            case 2:  return (byte)(t * (t & (t >>> 5)));
            case 3: {
                int v = (t & (t >>> 6)) + (t | (t >>> 8)) + (t | (t >>> 7)) + (t | (t >>> 9));
                return (byte)(v & (t >>> 6));
            }
            case 4: {
                if (t == 0) return 0;
                int a = ((t + 16777216) & (t >>> 7)) + (t / 32768) / (-t);
                int b = (t * t) << 8;
                int c = (t / t) * t;
                return (byte)(a | b | c);
            }
            case 5:  return (byte)(t * 3 + (t ^ (t * ((t >>> 4) | (t >>> 8)))));
            case 6:  return (byte)(t * 36 ^ (t + (t * ((t >>> 15) | (t >>> 8)))));
            case 7:  return (byte)(t * (442 & (t >>> 7)));
            case 8: {
                int sh1 = (45 * t) & 31;
                int a = (9 * t) & (t >>> sh1) & (t >>> 7);
                int b = (3 * t) & (t >>> 10);
                return (byte)(a | b);
            }
            case 9: {
                int first = (t >>> 7) | t | (t >>> 6);
                int second = (t & (t >>> 13)) | (t >>> 6);
                return (byte)(((byte)first) * 104 * second);
            }
            case 10: {
                int sh1 = (45 * t) & 31;
                int a = (9 * t) & (t >>> sh1) & (t >>> 7);
                int b = ((3 * t) & (t >>> 10)) - 1;
                return (byte)(a ^ b);
            }
            case 11: {
                int sh = (t >>> 9) * t * (((t >>> 14) & 3) + 4);
                return (byte)((t + 8) >>> (sh & 31));
            }
            case 12: {
                int d = ((t >>> 14) & 3) + 4;
                int sh = t / d;
                return (byte)((t ^ (4 & 244)) >>> (sh & 31));
            }
            case 13: return (byte)((((2 * t) & 2587) * ((t >>> 6) & 275)) >> 8);
            case 14: return (byte)((((2 * t) & 2587) * ((t >>> 6) & 275)) >> 8);
        }
        return 0;
    }

    private void startBeat(final int st, int sampleRate) {
        stopBeat();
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
        if (stageTick != null) stageTimer.removeCallbacks(stageTick);
        stopBeat();
        if (vd != null) { vd.release(); vd = null; }
        if (reader != null) { reader.setOnImageAvailableListener(null, null); reader.close(); reader = null; }
        if (mp != null) {
            try {
                if (mpCallback != null) mp.unregisterCallback(mpCallback);
            } catch (Exception ignored) {}
            mp.stop();
            mp = null;
        }
        if (overlay != null) {
            overlay.setImageBitmap(null);
            try { wm.removeView(overlay); } catch (Exception ignored) {}
            overlay = null;
        }
        if (screen != null && !screen.isRecycled()) { screen.recycle(); screen = null; }
        if (textLayer != null && !textLayer.isRecycled()) { textLayer.recycle(); textLayer = null; }
        if (workBmp != null && !workBmp.isRecycled()) { workBmp.recycle(); workBmp = null; }
        if (polyBmp != null && !polyBmp.isRecycled()) { polyBmp.recycle(); polyBmp = null; }
        if (cursorNormal != null && !cursorNormal.isRecycled()) { cursorNormal.recycle(); cursorNormal = null; }
        if (cursorExtras != null) {
            for (int i = 0; i < cursorExtras.length; i++) {
                if (cursorExtras[i] != null && !cursorExtras[i].isRecycled()) {
                    cursorExtras[i].recycle();
                    cursorExtras[i] = null;
                }
            }
        }
        if (iconHelp != null && !iconHelp.isRecycled()) { iconHelp.recycle(); iconHelp = null; }
        if (iconError != null && !iconError.isRecycled()) { iconError.recycle(); iconError = null; }
        thingBuf = null;
        src = dst = snap = null;
    }

    @Override public IBinder onBind(Intent intent) { return null; }
}
