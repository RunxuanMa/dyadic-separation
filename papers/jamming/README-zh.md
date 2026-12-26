# 正方形内等圆卡塞堆积的数量与密度谱

Runxuan Ma · paperIII · [中文 PDF](paperIII-zh.pdf) · [English PDF](paperIII.pdf) · [中文源码](paperIII-zh.tex) · [英文源码](paperIII.tex) · [首版存档](https://github.com/RunxuanMa/dyadic-separation/tree/f175dffaf162cacb98ca041145f76b69e67605af/papers/jamming)

本文可独立阅读。正方形边长为一，四壁固定。半径 $r$ 给定后，若全部圆心组成的有序点组在可行集中孤立，就称该构型完全卡塞。计数时再去掉圆盘标号并按正方形的八个对称取商。正文同时处理允许自由圆的弱局部极大，后者只计半径值。本文不检验容器形变。

## 两个问题

[Hinow 文末](https://arxiv.org/pdf/1209.4053#page=7)询问局部极大值有多少，以及可实现的极限填充率是否包含开区间。本研究处理固定方盒内的等球问题。设 $L=\sqrt2(2+\sqrt3)$，并记

$$
\phi_-=\frac{39\pi}{8L^2},\qquad
\phi_+=\frac{30\pi}{4L^2},\qquad
\phi_{\rm hex}=\frac{\pi}{2\sqrt3}.
$$

| 范围 | 点数量词 | 结论 |
|---|---|---|
| $(\phi_-,\phi_+)$ 内任意非退化紧区间 | 每个充分大的整数 $n$ | 至少 $cn$ 个不同的内部完全卡塞半径，填充率在区间内，以 $C/n$ 误差覆盖它，每个半径都有指数多个不等价构型 |
| $[\phi_-,\phi_+]$ 中任意非退化闭区间 | 每个充分大的整数 $n$ | 包括端点时可保证 $c\sqrt n$ 个不同半径和 $C/\sqrt n$ 覆盖误差，每个半径仍有指数多个构型 |
| $[\phi_-,\phi_{\rm hex}]$ | 随目标填充率选择点数严格递增的子序列 | 每个值均是完全卡塞堆积填充率的极限 |

这里“内部”指半径严格为正且严格小于相同点数的全局最优半径。两端带壁余量均计入实际半径。凡以单位直径计量的圆心正方形边长为 $W$，实际半径就是 $1/[2(W+1)]$。

## 哪些结果通过了哪种检查

* [主计数定理](lean/Jammed/Totals.lean)把全部半径下的不等价构型总数 $B(n)$ 与完全卡塞半径数、弱局部极大值数分开定义。结合[线性网格](lean/Jammed/Linear.lean)、[统一增长率](lean/Jammed/Uniform.lean)和[固定维数上界](lean/Jammed/GeneralCounting.lean)，形式化给出充分大 $n$ 时 $cn(1.35199237)^n\le B(n)\le C_2^n$。另有[可动圆盘定理](lean/Jammed/MovableBand.lean)和[高维结论](check/Vacancy.md)。
* 正文的平面地图论证给出更小的上界。保留全部未扩张边框的构造族有固定密度的熵极限，利用外围环与逐行装轮的方案还可把每个选定半径下的构型数提高到超过 $1.35381830^n$。这些加强依赖文字证明。一般的 $n^{-1}\log B(n)$ 是否收敛仍待解决。
* [精确有限核验](check/verify.py)检查代数坐标、接触、秩、单元运动、填孔字母表和增长常数。[扩张阵列核验](check/extended.py)对九个实例独立检查平衡和满秩。任意规模的证明不依赖从这些样例外推。
* [逐项核验索引](VERIFICATION.md)列明证明入口、核重放及公理范围。[贡献对照表](refs/Contributions.md)区分已有工作、由已有方法推出的结论和本文的贡献。原有二十七点单元和七点填法出自[前期研究札记](../square/CentralRoom.md)，交错阵列引用了 Gensane 的平面构造及本项目已有的刚性证明。

复现请按[英文说明](README.md#reproduction)运行。两个版本共享几何图和参考文献，正文末尾列有作者声明和人工智能辅助范围。
