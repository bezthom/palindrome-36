#include <algorithm>
#include <iterator>
#include <iostream>
#include <string>
using namespace std;

constexpr int limit = 36;
int dp[limit+1][limit+1], best[limit+1];
long long total[limit+1], bad[limit+1], opt[limit+1];
string witness[limit+1], word;

void visit(int n) {
    if (n==limit) return;
    for (char c : {'0','1'}) {
        if (n>=2 && word[n-1]==c && word[n-2]==c) continue;
        word += c;
        int k = n+1;
        dp[n][k]=1;
        for(int i=n-1;i>=0;--i) {
            dp[i][k]=max(dp[i+1][k],dp[i][n]);
            if (word[i]==c) dp[i][k]=max(dp[i][k],2+dp[i+1][n]);
        }
        int v=dp[0][k];
        ++total[k];
        if(4*v<3*(k-2)) ++bad[k];
        if(v<best[k]) {best[k]=v; opt[k]=0; witness[k]=word;}
        if(v==best[k]) ++opt[k];
        visit(k);
        word.pop_back();
    }
}

int main() {
    fill_n(best,limit+1,limit+1);
    visit(0);
    cout<<"n,words,min_lps,minimizers,violations,first_minimizer\n";
    for(int i=1;i<=limit;i++)
        cout<<i<<','<<total[i]<<','<<best[i]<<','<<opt[i]<<','<<bad[i]<<','<<witness[i]<<'\n';
}
