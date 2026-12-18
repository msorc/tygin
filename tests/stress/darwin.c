/* What the stress programs take from Linux, for macOS (run.sh links it
   there). main_thread.tgn asks whether gettid() == getpid(): on the
   process's first thread. */
#include <pthread.h>
#include <unistd.h>

int gettid(void) { return pthread_main_np() ? getpid() : -1; }
