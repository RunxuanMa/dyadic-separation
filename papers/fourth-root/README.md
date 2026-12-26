# 单位正方形内的四次根奇异性 · Lean 4.24.0

[English report](SquareFourthLean-en.pdf) · [English TeX](tex/SquareFourthLean-en.tex) · [十页中文报告](SquareFourthLean.pdf) · [中文 TeX](tex/SquareFourthLean.tex) · [关键定理](AuditFourth.lean) · [内核回放](logs/kernel.log) · [公理审计](logs/allaxioms.log)

目标函数是所有无序点对的欧氏距离和。全局问题问是否存在点数和内部间距，使最优距离和相对于右极限的损失以正系数乘以间距增量的四次根为首项。**全局存在性未决。** 已经严格证明两个具体构型的局部最优值出现四次根，并且两个构型均被全局竞争者严格超过。

## 已验证的定理

以下模块均位于 Separation 目录。根文件 Separation.lean 汇总全部新增模块。AuditFourth.lean 给出 20 个可直接定位的声明。普通间距以 s 表示，论文 II 中的底层接触算法在平方参数 s² 上运行。真正的普通间距增量 h 对应平方增量 2sh+h²。

- FourthLocal 证明局部极限和展开系数，不要求右极限全局获胜。用严格下降推出小闭球内统一的一阶损失下界，再用接触展开的提取与恢复得到最小值及其可达性。
- Fourth16Jet 和 Fourth16Projection 证明十六点例子的精确局部极限、最小系数与完整首向量集合。间距为 √8/(6+2√3)，普通参数的局部系数约为 1.1441725686。Fourth19Coeff 证明十九点例子的精确局部极限以及展开的取等解，间距为 2−√3，系数约为 6.848535750175。精确结论由实数表达式给出，显示的小数不作为证明输入。
- Fourth10 和 Fourth10Exclusion 证明十点例子的几何深度等于二，存在双向可行速度，故该构型不可能是右极限获胜者。FourthCompare 和 FourthExclusion 核对十六点和十九点所用对手的每个距离界、墙及间距。两个原构型均不属于右极限获胜集。
- FourthSquare 专门处理单位正方形和每对计一次的目标函数。right_limit 证明右极限等于严格可行集闭包上的最大值。criterion 给出全局四次根充要条件，所有右极限获胜者第一轮后仍有应力，且至少有一个在第二轮后不再有应力。
- FourthGlobal、FourthRank 和 FourthCount 证明每轮都删除一条强制接触，应力向量张成空间的维数严格下降，且每个获胜者的无向接触数加贴墙次数至少为 2n 加删除深度。墙反力不进入应力秩，同一接触的两个方向合并，角点的两个墙约束各计一次。
- FourthTree 证明跨边路径计数所需的最后一段不等式。它以 estimate 为假设。把单位正方形中的树与邻点分配化为这个假设的证明在报告第 8 页。这一几何环节属于书面证明。

## 从仓库根目录验证

下列命令在临时目录内校验扩展包与上游依赖的 SHA-256，运行三组实例核验与方向枚举。第二条还会从源码编译整个扩展并独立回放。命令结束后工作树保持不变。

```bash
bash scripts/fourth.sh
bash scripts/fourth.sh --kernel
```

## 在单独的扩展目录中复现 Lean

这是独立的扩展包。为保证源码版本一致，prepare.py 按 base.json 校验并补齐原工程 53 个导入模块和 3 个基础文件。上游为 RunxuanMa/dyadic-separation 的 a214cf7b9140e34944e96c37f2e63acd97121a20。若脱离仓库单独运行，请先将本目录复制到独立工作目录。需要 Python 3.10 以上版本、Git、Bash、可使用 Lean 4.24.0 的 elan 与 Lake。需要联网取得上游源码和 mathlib。已备好上游源码时可传 --base /path/to/dyadic-separation。

```sh
bash run.sh
```

mathlib 固定在 f897ebcf72cd16f89ab4577d0c826cd14afaafc7。此处实际编译使用相同版本的 Lean 和固定依赖的预编译 mathlib 缓存，显式设置 LEAN_PATH 后逐个编译 87 个模块和汇总根文件。run.sh 提供标准 Lake 环境中的复现方式。每一份 Lean 源码都用 -DwarningAsError=true 编译。原始工程的旧汇总根文件、无关模块和已有构建产物不参与此扩展包的回放。

scripts/FourthReplay.lean 从各模块的对象文件读取逻辑声明，在只加载外部依赖的环境里重放。它对重复生成的辅助定理先核对类型和宇宙参数，再用独立名称重放每份证明。Lean 合并环境会去掉私有名的模块前缀。为避免不同模块的自动模式匹配辅助声明冲突，脚本在回放时为它们的完整原名加上新前缀，并一致改写引用。源码和独立公理检查使用原名。三项被排除的可执行递归辅助函数分别来自 iterate、weigh 和 accum，逻辑定义全部保留。脚本拒绝其他不安全声明、占位证明以及三个标准公理之外的依赖。logs 目录给出实际构建次序、公理审计和内核回放结果。

## 独立整数证书与书面证明

在 certificates 目录中运行以下命令，不需要第三方 Python 库。

```sh
python3 -B geometric10.py
python3 -I local16.py
python3 -I Square19.py
python3 -I NextAngles.py
```

NextAngles.py 对边与坐标轴夹角均为 30° 整数倍的相应应力分量，覆盖 s>2/(4+3√3) 的所有间距。程序重新枚举 2,121 个候选点集，其中 560 个秩排除、764 个刚性排除、703 个速度排除、94 个分数排除。NextAngles.json 存储八组有理竞争构型和逐例证书。几何化简见中文报告，枚举和核验是独立 Python 整数证明，不属于 Lean 内核回放。

notes 中有两组系数的原推导、轴向与 45° 排除、双方向排除、投影秩和环路判据等书面补充。TreeRefinement 是路径计数更尖锐的书面推导，未纳入 Lean 定理。Relocation 是第 10 页单点移动论证的英文版本。tex 目录包含中英文报告的 XeLaTeX 源码。需要 Noto Serif CJK SC、Noto Sans CJK SC 和 DejaVu Sans Mono 字体。
