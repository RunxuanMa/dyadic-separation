# 有限核验

在仓库根目录运行 `python3 papers/bulk-jumps/certificates/table.py`。只需 Python 标准库。程序逐格验证高度范围、相邻排锥序、每排平方能量和宽高比，用整数或有理数计算。它检验的是 [TableThreshold 命题 2](../proofs/TableThreshold.md) 的严格下界。

[Valley.lean](../lean/Valley.lean) 是同一构造的有限整数核验。[Slit.lean](../lean/Slit.lean) 给出单边估计、同一截口的合计不等式和递推。在独立的 Lean 4.24.0 测试环境中，这两个文件已分别通过检查。它们不包含几何前提的推导、极限交换或全局最优值的完整论证。当前未改变仓库顶层构建目标。


在仓库根目录运行 `python3 papers/bulk-jumps/certificates/opening.py`，可用精确有理数检查 [UniformOpening (11)](../proofs/UniformOpening.md) 的数值余量。程序对所选链直接保留系数 $1/a$ 配方，使用一套偏保守的 $D$ 和振幅间隔。程序给出的 $\tau$ 与误差上限仅用于检查最终的标量不等式，缺少从 $m$ 到这些条件的有效阈值。另穷举两种奇偶性下的四排小算例共 8192 组，检查绕禁边后截线对向上斜步的单调性。几何紧性、平衡估计和全局构造仍需解析证明。
