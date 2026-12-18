#include <algorithm>
#include <cstdint>
#include <iostream>
#include <string>
using namespace std;
using Mask = uint64_t;

// Generate compositions of n into run lengths 1 and 2, starting with 0.
// Complementation accounts for all words starting with 1.
struct Stats {
    int best=99;
    long long total=0, opt=0, bad=0;
    Mask witness=0;
};
void runs(int n,int left,bool bit,Mask word,Stats& s) {
    if (left) {
        runs(n,left-1,!bit,word*2+bit,s);
        if (left>=2) runs(n,left-2,!bit,word*4+3*bit,s);
        return;
    }
    const Mask masks[2]={((Mask(1)<<n)-1)^word,word};
    Mask row=0;
    for (Mask i=Mask(1)<<(n-1); i; i>>=1) {
        Mask x=row | masks[bool(word&i)];
        row=x & ~(x-((row<<1)|1));
    }
    int v=__builtin_popcountll(row);
    s.total+=2;
    if (4*v<3*(n-2)) s.bad+=2;
    if (v<s.best) {s.best=v;s.opt=0;s.witness=word;}
    if (v==s.best) {s.opt+=2;s.witness=min(s.witness,word);}
}
int main() {
    cout<<"n,words,min_lps,minimizers,violations,first_minimizer\n";
    for (int n=1;n<=36;n++) {
        Stats s;
        runs(n,n,false,0,s);
        cout<<n<<','<<s.total<<','<<s.best<<','<<s.opt<<','<<s.bad<<',';
        for(int i=n-1;i>=0;i--) cout<<((s.witness>>i)&1);
        cout<<'\n';
    }
}
