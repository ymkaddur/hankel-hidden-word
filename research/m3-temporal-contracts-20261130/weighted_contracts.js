/* Bounded tropical verification and synchronized interface composition. */
function weightedContracts(){
"use strict";
const A=(x,m)=>{if(!x)throw Error(m)},B=BigInt,abs=x=>x<0n?-x:x;
function gcd(a,b){a=abs(a);b=abs(b);while(b){let r=a%b;a=b;b=r}return a}
function prim(v){let g=v.reduce(gcd,0n);if(g>1n)v=v.map(x=>x/g);let p=v.find(x=>x);return p<0n?v.map(x=>-x):v}
let seed=0x5ca78b13;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
function make(n){
 let e=Array.from({length:2},()=>Array.from({length:n},()=>[]));
 for(let a=0;a<2;a++)for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(rnd(3)===0)e[a][i].push({j,w:rnd(4)});
 return {n,e,init:[0],end:Array.from({length:n},(_,i)=>i).filter(()=>rnd(2))}
}
function clone(M,duplicate=false){return {n:M.n,e:M.e.map(a=>a.map(e=>duplicate?e.flatMap(z=>[z,{...z}]):e.map(z=>({...z})))),init:M.init.slice(),end:M.end.slice()}}
function tropical(M,N,K){
 const inf=K+1,init=M=>Array.from({length:M.n},(_,i)=>M.init.includes(i)?0:inf),value=(M,v)=>Math.min(inf,...M.end.map(i=>v[i]));
 function step(M,v,a){let z=Array(M.n).fill(inf);for(let i=0;i<M.n;i++)for(let {j,w} of M.e[a][i])z[j]=Math.min(z[j],v[i]+w);return z}
 let Q=[{x:init(M),y:init(N),w:""}],seen=new Set(),at=0;
 while(at<Q.length){let z=Q[at++],key=z.x.join(",")+"|"+z.y.join(",");if(seen.has(key))continue;seen.add(key);
  if(value(M,z.x)!==value(N,z.y))return {equal:false,witness:z.w,states:seen.size};
  for(let a=0;a<2;a++)Q.push({x:step(M,z.x,a),y:step(N,z.y,a),w:z.w+a})
 }
 return {equal:true,witness:null,states:seen.size}
}
function countLift(M,N,K){
 let m=M.n*(K+1),n=N.n*(K+1),D=m+n,Q=[],front=[],at=0,steps=0;
 const index=(i,k)=>i*(K+1)+k;
 let v=Array(D).fill(0n);for(let i of M.init)v[index(i,0)]+=1n;for(let i of N.init)v[m+index(i,0)]-=1n;
 function output(v){let a=Array(K+1).fill(0n);for(let k=0;k<=K;k++){for(let i of M.end)a[k]+=v[index(i,k)];for(let i of N.end)a[k]+=v[m+index(i,k)]}return a}
 function step(v,a){
  let z=Array(D).fill(0n);for(let [U,off] of [[M,0],[N,m]])for(let i=0;i<U.n;i++)for(let k=0;k<=K;k++)if(v[off+index(i,k)])for(let e of U.e[a][i])if(k+e.w<=K)z[off+index(e.j,k+e.w)]+=v[off+index(i,k)];return z
 }
 function add(v,w){
  let r=v.slice();for(let {p,b} of Q)if(r[p]){let u=r[p],z=b[p];r=prim(r.map((x,j)=>z*x-u*b[j]))}
  let p=r.findIndex(x=>x!==0n);if(p<0)return null;
  let b=prim(r);Q.push({p,b});Q.sort((a,b)=>a.p-b.p);front.push({v,w});return output(v).some(x=>x!==0n)?w:null
 }
 let bad=add(v,"");if(bad!==null)return {equal:false,witness:bad,rank:Q.length,dimension:D,steps};
 while(at<front.length){let z=front[at++];for(let a=0;a<2;a++){steps++;let bad=add(step(z.v,a),z.w+a);if(bad!==null)return {equal:false,witness:bad,rank:Q.length,dimension:D,steps}}}
 return {equal:true,witness:null,rank:Q.length,dimension:D,steps}
}
function brute(M,w,K){
 let paths=M.init.map(x=>[x,0]);
 for(let a of w){let N=[];for(let [i,c] of paths)for(let {j,w} of M.e[Number(a)][i])if(c+w<=K)N.push([j,c+w]);paths=N}
 let count=Array(K+1).fill(0);for(let [i,c] of paths)if(M.end.includes(i))count[c]++;
 let v=count.findIndex(x=>x>0);return {count,v:v<0?K+1:v}
}
let cases=0,tropEqual=0,countEqual=0,strict=0,states=0,ranks=0,wordChecks=0,witness=null;
for(let t=0;t<140;t++){
 let M=make(2+rnd(2)),N=t%3===0?clone(M,true):t%3===1?clone(M):make(2+rnd(2)),K=1+rnd(3),x=tropical(M,N,K),y=countLift(M,N,K);
 A(!y.equal||x.equal,"count equality implies tropical");
 if(!x.equal)A(brute(M,x.witness,K).v!==brute(N,x.witness,K).v,"min witness");
 if(!y.equal)A(brute(M,y.witness,K).count.join()!==brute(N,y.witness,K).count.join()&&y.witness.length<y.dimension,"count witness");
 if(x.equal&&!y.equal){strict++;if(!witness)witness={M,N,K,min:x,count:y}}
 for(let l=0;l<=5;l++)for(let v=0;v<2**l;v++){
  let w=l?v.toString(2).padStart(l,"0"):"",a=brute(M,w,K),b=brute(N,w,K);
  if(x.equal)A(a.v===b.v,"finite min");if(y.equal)A(a.count.join()===b.count.join(),"finite count");wordChecks++
 }
 cases++;tropEqual+=+x.equal;countEqual+=+y.equal;states+=x.states;ranks+=y.rank
}
// Exact shared-boundary composition for two independent additive fault
// counters: Pareto frontier of vector cost, not scalar marginals.
function ND(L){let a=[...new Map(L.map(x=>[x.join(","),x])).values()];return a.filter((v,i)=>!a.some((w,j)=>i!==j&&w[0]<=v[0]&&w[1]<=v[1])).sort((a,b)=>a[0]-b[0]||a[1]-b[1])}
let matrices=0,joins=0,wrongIndependent=0,wrongMarginal=0,joinWitness=null;
for(let t=0;t<500;t++){
 let n=2+rnd(3),mk=()=>Array.from({length:n},()=>Array.from({length:n},()=>Array.from({length:rnd(4)},()=>[rnd(5),rnd(5)]))),L=mk(),R=mk(),l=L.map(a=>a.map(ND)),r=R.map(a=>a.map(ND));
 for(let i=0;i<n;i++)for(let k=0;k<n;k++){
  let exact=[],comp=[];for(let j=0;j<n;j++){for(let a of L[i][j])for(let b of R[j][k])exact.push([a[0]+b[0],a[1]+b[1]]);for(let a of l[i][j])for(let b of r[j][k])comp.push([a[0]+b[0],a[1]+b[1]])}
  A(JSON.stringify(ND(exact))===JSON.stringify(ND(comp)),"boundary product");joins++;
  let cap=[rnd(7),rnd(7)],good=exact.some(a=>a.every((v,j)=>v<=cap[j])),ind=L[i].flat().some(a=>R.flatMap(x=>x[k]).some(b=>a.every((v,j)=>v+b[j]<=cap[j])));
  let marg=exact.length>0&&[0,1].every(j=>Math.min(...exact.map(a=>a[j]))<=cap[j]);wrongIndependent+=+(ind&&!good);wrongMarginal+=+(marg&&!good);
  if(!joinWitness&&ind&&!good)joinWitness={L,R,i,k,cap,exact:ND(exact)}
 }matrices++
}
// Rounded-down fault weights preserve safety and sandwich the admissible
// language between original budgets B and B+H*(delta-1), integer weights.
let rounding=0;for(let t=0;t<1500;t++){
 let H=1+rnd(10),d=1+rnd(5),cap=rnd(30),w=Array.from({length:H},()=>rnd(9)),e=w.reduce((s,x)=>s+x,0),r=w.reduce((s,x)=>s+d*Math.floor(x/d),0);
 A(r<=e&&e<=r+H*(d-1),"rounding sandwich");A(e>cap||r<=cap,"lower inclusion");A(r>cap||e<=cap+H*(d-1),"upper inclusion");rounding++;
}
return {scope:"Exact finite clipped tropical equivalence vs rational graded path-count lift, two-budget Pareto boundary composition, independent run enumeration and adversarial marginal/synchronization falsators. No unbounded tropical equivalence claim.",cases,tropEqual,countEqual,strict,states,ranks,wordChecks,witness,matrices,joins,wrongIndependent,wrongMarginal,joinWitness,rounding};
}
console.log(JSON.stringify(weightedContracts(),null,2));
