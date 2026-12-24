// Run from the repo root with Node.js 18+. No browser or dependencies needed.
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {runInNewContext} from 'node:vm';

const html = readFileSync('docs/index.html','utf8');
const src = html.split('<script>')[1].split('const descriptions=')[0];
const {cuts,points,measure,special} = runInNewContext(src+';({cuts,points,measure,special})');
const paper = readFileSync('papers/square/UnitSquareDistances.tex','utf8');
const panels = paper.split('\\begin{scope}').slice(1).map(block=>block.split('\\end{scope}')[0]);
assert.equal(panels.length,25);
const count = [0,0,1,2,1,2,8,6,2,3];
const jumps = {'6:1':.083448759,'6:4':.036411699,'7:1':.116955762};
const ties = ['6:3','6:6','7:3'];
// Compare as sets, allowing the eight square symmetries and reordering.
function equivalent(P,Q,tol){
  const close=([x,y])=>Q.some(([u,v])=>Math.hypot(u-x,v-y)<tol);
  for(let k=0;k<4;k++){
    if(P.every(close)||P.every(([x,y])=>close([y,x])))return true;
    P=P.map(([x,y])=>[1-y,x]);
  }
  return false;
}
let checked=0;
for(let n=2;n<=9;n++){
  assert.equal(cuts[n].length,count[n]);
  let prev=Infinity;
  for(const [i,end] of cuts[n].entries()){
    const begin=i?cuts[n][i-1]:0;
    const panel=panels.shift();
    const sample=Number(panel.match(/\$t=([\d.]+)\$/)[1]);
    const coords=Array.from(panel.matchAll(/\(([\d.]+),([\d.]+)\) circle/g),m=>[+m[1],+m[2]]);
    const id=n+':'+(i+1);
    assert.ok(begin<sample&&sample<end,id);
    assert.equal(coords.length,n,id);
    const P=points(n,i,sample);
    assert.ok(equivalent(P,coords,1e-7),'atlas coordinates '+id);
    assert.equal(measure(P,sample).contacts,(panel.match(/draw\[accent/g)||[]).length,id);
    if(i){
      const key=n+':'+(i-1),A=points(n,i-1,begin),B=points(n,i,begin);
      const diff=measure(A,begin).score-measure(B,begin).score;
      assert.ok(Math.abs(diff-(jumps[key]||0))<6e-10,'endpoint '+id);
      assert.equal(special[key],jumps[key]?'跳跃':ties.includes(key)?'并列':undefined);
      assert.equal(equivalent(A,B,1e-8),!special[key],'symmetry '+id);
    }
    for(let k=0;k<=1000;k++){
      const t=k===1000?end:begin+(end-begin)*(k/1000);
      const p=points(n,i,t),{score,delta}=measure(p,t);
      assert.equal(p.length,n);
      assert.ok(p.flat().every(x=>x>=-1e-11&&x<=1+1e-11),id);
      assert.ok(delta>=t-1e-10&&score<=prev+1e-10,id);
      if(n>=5||n===3&&t>=1)assert.ok(Math.abs(delta-t)<1e-10,id);
      prev=score;checked++;
    }
  }
}
console.log('OK: 25 panels, 17 transitions, '+checked+' branch samples including endpoint extensions.');
