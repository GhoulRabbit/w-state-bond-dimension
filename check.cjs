'use strict';
// Supplement to "The translation-invariant bond dimension of the W state".
// Run with node check.cjs. No dependencies. Every pair [x,y] denotes x+y*sqrt(3).
// We scale an entire letter family by the indicated positive integer to avoid
// denominators. Direct trace enumeration tests the upper bounds only.
const assert = require('node:assert/strict');
const pair = (x,y=0) => {
  assert(Number.isSafeInteger(x) && Number.isSafeInteger(y));
  return [x,y];
};
const add = ([x,y],[z,w]) => pair(x+z,y+w);
const mul = ([x,y],[z,w]) => {
  assert([x*z,3*y*w,x*w,y*z].every(Number.isSafeInteger));
  return pair(x*z+3*y*w,x*w+y*z);
};
const scalar = (x,z) => mul(pair(x),z);
const matrix = (d,f=()=>pair(0)) => Array.from({length:d},(_,i)=>Array.from({length:d},(_,j)=>f(i,j)));
const eye = d=>matrix(d,(i,j)=>pair(+(i===j)));
const unit = (d,i,j,a=pair(1))=>matrix(d,(r,c)=>r===i&&c===j?a:pair(0));
const nz = ([a,b])=>a!==0||b!==0;
const times = (A,B) => matrix(A.length,(i,j)=>{
  let acc=pair(0);
  for (let k=0;k<A.length;k++) if(nz(A[i][k]) && nz(B[k][j])) acc=add(acc,mul(A[i][k],B[k][j]));
  return acc;
});
const tr = X=>X.reduce((sum,row,i)=>add(sum,row[i]),pair(0));
function exhaustive(n,letters,factor,goal=1) {
  const D=letters[0].length;
  let count=0;
  function extend(X,len,weight) {
    if (len===n) {
      assert.deepEqual(tr(X),pair(weight===goal ? factor**n : 0));
      count++;
      return;
    }
    letters.forEach((T,i)=>extend(times(X,T),len+1,weight+i));
  }
  extend(eye(D),0,0);
  assert.equal(count,letters.length**n);
  console.log({n,localDimension:letters.length,weight:goal,D,words:count});
}
function cycle(p,a) {
  const d=p+a;
  const A=matrix(d,(i,j)=>pair(+(j===i+1 || (i===p-1 && j===0))));
  return [A,unit(d,d-1,0)];
}
function companion(last,factor) {
  const d=last.length;
  return matrix(d,(i,j)=> j===d-1 ? last[i] : pair(i===j+1 ? factor : 0));
}
for(let n=2;n<=6;n++) {
  const d=Math.floor(n/2)+1;
  const last=Array.from({length:d},()=>pair(0));
  last[0]=pair(-1);
  last[d-1]=pair(n);
  exhaustive(n,[companion(last,n),unit(d,0,d-1,pair(n))],n);
}
exhaustive(7,cycle(2,1),1);
exhaustive(8,[companion([pair(-2,1),pair(0),pair(0),pair(2)],2),unit(4,0,2,pair(-8,-4))],2);
exhaustive(9,[companion([pair(-4),pair(6),pair(6),pair(0)],6),unit(4,0,3,pair(3))],6);
exhaustive(13,cycle(3,1),1);
function weights([A,B],k,q) {
  const d=A.length;
  return Array.from({length:q+1},(_,j)=>matrix(d*k,(r,c)=>{
    const x=Math.floor(r/k), y=Math.floor(c/k);
    const h=r%k, t=c%k;
    const ordinary=(h+j===t) ? scalar(k,A[x][y]) : pair(0);
    const select=(h===k-1&&t===j-1) ? scalar(j,B[x][y]) : pair(0);
    return add(ordinary,select);
  }));
}
for(const [k,q] of [[2,1],[3,2],[2,3]]) exhaustive(7,weights(cycle(2,1),k,q),k,k);
function gcd(a,b){while(b!==0)[a,b]=[b,a%b];return a;}
for(let n=1000;n<=200000;n++){
  const b=Math.ceil(2*Math.sqrt(n));
  let p=Math.floor(b/2+Math.sqrt(b*b/4-n))+1;
  while(gcd(n,p)!==1) p++;
  const q=b-p, a=n-p*q, D=p+a;
  assert(p*p>n&&q>=1&&a>=1&&D<=n&&n<(p+1)*D);
  assert.equal((n-a)%p,0);
}
console.log('Period conditions checked at every integer from 1000 to 200000.');
