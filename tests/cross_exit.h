/* tests/cross.sh compiles this into the programs for Windows. It holds open
   the time between the thread library's cleanup in exit and the end of the
   process, for a second. A thread that still runs then may abort the program
   (internal/cgen/windows.go, winExit); programs must end before it. */
__declspec(dllimport) void __stdcall Sleep(unsigned long ms);
int atexit(void (*f)(void));
static void cross_hold(void) { Sleep(1000); }
static void cross_first(void) { atexit(cross_hold); }
/* Runs before the library's constructor, so cross_hold runs after its cleanup. */
__attribute__((section(".CRT$XCB"), used)) static void (*cross_init)(void) = cross_first;
