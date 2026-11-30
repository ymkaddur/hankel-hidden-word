/* Complete causal continuation transformer and Pareto composition. */
function policyInterfaces(){
"use strict";
const A=(x,m)=>{if(!x)throw Error(m)},NEG=-1000000,add=(a,b)=>a===NEG||b===NEG?NEG:a+b;
let seed=0x9fe5a12b;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
const key=a=>a.join(","),order=(a,b)=>{for(let i=0;i<a.length;i++)if(a[i]!==b[i])return a[i]-b[i];return 0};
function ND(P){let L=[...new Map(P.map(p=>[key(p),p])).values()];return L.filter((p,i)=>!L.some((q,j)=>i!==j&&q.every((x,k)=>x<=p[k]))).sort(order)}
function profile(actions,n){return actions.map(a=>{let v=Array(n).fill(NEG);for(let {to,c} of a)v[to]=Math.max(v[to],c);return v})}
function compose(U,V,n,stats,prune=true){
 let out=[];
 for(let u of U){
  let x=Array(n).fill(NEG);
  function go(i,p){if(i===u.length){out.push(p);stats.generated++;return}if(u[i]===NEG)return go(i+1,p);
   for(let v of V[i])go(i+1,p.map((c,j)=>Math.max(c,add(u[i],v[j]))))
  }go(0,x)
 }
 return prune?ND(out):out
}
function evalP(U,v){return Math.min(...U.map(u=>Math.max(...u.map((c,j)=>add(c,v[j])))))}
function bell(A,v){return A.map(S=>Math.min(...S.map(a=>Math.max(...a.map(e=>e.c+v[e.to])))))}
function make(n){return Array.from({length:n},()=>Array.from({length:1+rnd(2)},()=>Array.from({length:1+rnd(2)},()=>({to:rnd(n),c:rnd(7)}))))}
let cases=0,comparisons=0,assoc=0,generated=0,fullGenerated=0,maxFront=0,strictReduction=0,thresholdChecks=0;
for(let t=0;t<220;t++){
 let n=2+rnd(2),X=make(n),Y=make(n),Z=make(n),P=X.map(a=>ND(profile(a,n))),Q=Y.map(a=>ND(profile(a,n))),R=Z.map(a=>ND(profile(a,n))),s={generated:0},f={generated:0};
 let U=P.map(u=>compose(u,Q,n,s)),V=Q.map(q=>compose(q,R,n,s)),L=U.map(u=>compose(u,R,n,s)),RR=P.map(p=>compose(p,V,n,s));
 let full=X.map(x=>compose(profile(x,n),Y.map(y=>profile(y,n)),n,f,false)).map(u=>compose(u,Z.map(z=>profile(z,n)),n,f,false));
 for(let i=0;i<n;i++){A(JSON.stringify(L[i])===JSON.stringify(RR[i])&&JSON.stringify(L[i])===JSON.stringify(ND(full[i])),"assoc and exhaustive profiles");assoc++;maxFront=Math.max(maxFront,L[i].length);strictReduction+=+(L[i].length<full[i].length)}
 for(let j=0;j<20;j++){
  let v=Array.from({length:n},()=>rnd(15)),e=bell(X,bell(Y,bell(Z,v)));for(let i=0;i<n;i++){A(evalP(L[i],v)===e[i],"Bellman interface");comparisons++}
 }
 // Membership of upward closure is exactly a contextual threshold.
 // Use nonnegative suffix cost and nonnegative B; sentinel -infty
 // is simulated by a bound below every finite profile coordinate.
 for(let i=0;i<n;i++)for(let j=0;j<12;j++){
  let z=Array.from({length:n},()=>rnd(15)-1),B=Math.max(0,...z),v=z.map(x=>B-x),exists=L[i].some(p=>p.every((x,k)=>x<=z[k]));
  A((evalP(L[i],v)<=B)===exists,"contextual threshold");thresholdChecks++
 }
 generated+=s.generated;fullGenerated+=f.generated;cases++
}
// Antichain exponential in number of pairs of exits. Each feasible
// policy chooses one of (0,1)/(1,0) per pair before adversary picks exit.
let antichains=[];
for(let k=1;k<=8;k++){let P=Array.from({length:2**k},(_,x)=>Array.from({length:2*k},(_,j)=>(x>>(j>>1)&1)^(j&1))),F=ND(P);A(F.length===P.length,"antichain");antichains.push({pairs:k,exits:2*k,profiles:F.length})}
// Local/causal falsifiers.
const A0=[[{to:0,c:1}],[{to:1,c:3}]],future=[9,1],local=1+future[0],joint=evalP(profile(A0,2),future);A(local===10&&joint===4,"local");
const game=[[{to:0,c:0},{to:1,c:100}],[{to:2,c:3}]],robust=evalP(profile(game,3),[0,0,0]);A(robust===3,"causal");
return {scope:"Exact finite causal minimax interfaces as nondominated worst-cost vectors indexed by public sufficient exits; associative max-plus composition with independent suffix policy per exit; independent full policy-profile enumeration and Bellman. No hidden exits, stochastic expectation or physical speed claim.",cases,comparisons,assoc,generated,fullGenerated,maxFront,strictReduction,thresholdChecks,antichains,witness:{local,joint,optimistic:0,robust}};
}
console.log(JSON.stringify(policyInterfaces(),null,2));
