// Compile with -Istream or -Istream12. Inspect the actual integer checker.
#define main verifier_main
#include "check.cpp"
#undef main

static void print_row(const Form &r) {
    for (int x:r.z) cout<<x<<' ';
    cout<<'\n';
}

int main() {
    make_words();
    start();
    const int base = nr;
    cout<<n<<' '<<N<<' '<<base<<' '<<maxrows<<'\n';
    for (int i=0;i<base;++i) print_row(rows[i]);
    const auto before = rows;
    for (int w=0;w<N;++w) {
        cout<<w<<' '<<paths[w].size();
        for (const auto &entry:paths[w]) cout<<' '<<entry.cut;
        cout<<'\n';
        for (int pick=0;pick<int(paths[w].size());++pick) {
            action(w,pick);
            check(nr-base==int(paths[w].size()),"count of appended rows");
            for (int i=0;i<base;++i) check(before[i].z==rows[i].z,"root changed");
            for (int i=base;i<nr;++i) print_row(rows[i]);
            nr=base;
        }
    }
    cout.flush();
    return cout.good() ? 0 : 1;
}
