// Independent bit-parallel LCS length against the reversed word.
#include <cstdint>
#include <iostream>
#include <string>
#include <algorithm>
#include <cstdlib>
using namespace std;
using U = uint64_t;
struct Run {
    int k, cap;
    string s;
    U pos[6]{}, counts[49]{};
    string last;
    void visit(int seen, int lps) {
        size_t n=s.size();
        if (n > size_t((k-1)*lps+1)) {
            cerr<<"violation: "<<s<<endl;
            exit(1);
        }
        if (!counts[n]++ && n>last.size()) last=s;
        for(int x=0;x<min(k,seen+1);++x){
            if (n && s.back()=='0'+x) continue;
            s.push_back('0'+x);
            pos[x] |= U(1)<<n;
            U row=0;
            for(auto it=s.rbegin();it!=s.rend();++it){
                U u=pos[*it-'0']|row;
                row=u & ~(u-((row<<1)|1));
            }
            int v=__builtin_popcountll(row);
            if(v<=cap) visit(max(seen,x+1),v);
            pos[x] ^= U(1)<<n;
            s.pop_back();
        }
    }
    void report(){
        visit(0,0);
        cout<<k<<','<<cap<<','<<last.size()<<','<<counts[last.size()]<<','<<last<<'\n';
    }
};
int main(){
    cout<<"letters,cap,max_length,classes,example\n";
    for(int k: {4,5}) for(int m=1;m<=(k==4?12:8);++m) Run{k,m}.report();
}
