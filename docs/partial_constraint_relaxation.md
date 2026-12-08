# 选择性约束松弛与约束剪枝下的分类器公平性：广义 Figure 1 完整分类与 Rocq 9.0 形式化证明

> **背景论文**：Martin C. Cooper, Imane Bousdira, *Fairness of Classifiers in the Presence of Constraints Between Features* (CP 2026, LIPIcs, pp. 15:1–15:18)，Section 4 / Figure 1。
> **形式化验证**：[`rocq_proofs/verify_partial_relaxation.v`](../rocq_proofs/verify_partial_relaxation.v)（Rocq 9.0.1 编译通过，**0 `Admitted`**，全部定理与反例均为 **0 公理 / `Closed under the global context`**）。

---

## 1. 研究动机与问题形式化

在 Cooper & Bousdira (CP 2026) 的 Section 4（Figure 1）中，作者考察的是**“全有 vs 全无”**的约束忽略问题：当完整特征约束集 $\mathcal{C}$ 满足某种全局特殊结构（全在敏感特征 $\mathcal{P}$ 内部、全在非敏感特征 $\mathcal{N}$ 内部、或任意约束）时，**将所有约束全部忽略**（比较 $\mathbb{F}[\mathcal{C}]$ 与 $\mathbb{F}[\emptyset]$），单个决策处是否存在公平/不公平 PI-explanation 会如何变化。

在真实世界的数据与审计场景中，更常见也更实际的问题是**选择性约束松弛（Partial / Selective Constraint Relaxation）**或**约束剪枝（Constraint Pruning）**：
- 设完整约束为 $\mathcal{C} = \mathcal{C}_1 \land \mathcal{C}_2$，其中 $\mathbb{F}[\mathcal{C}_1 \land \mathcal{C}_2] \subseteq \mathbb{F}[\mathcal{C}_1]$ 且假设 $\mathbb{F}[\mathcal{C}_1 \land \mathcal{C}_2] \neq \emptyset$。
- 我们**保留**核心约束 $\mathcal{C}_1$，**选择性删去**一部分不跨界约束（或某独立分量）$\mathcal{C}_2$，考察在松弛空间 $\mathbb{F}[\mathcal{C}_1]$ 与原空间 $\mathbb{F}[\mathcal{C}_1 \land \mathcal{C}_2]$ 之间公平性的变化。
- 原论文的 Section 4 / Figure 1 恰好对应 $\mathcal{C}_1 = \emptyset$ 的特例。

### 记号与箭头定义

对有限布尔特征集 $\mathcal{F} = \mathcal{P} \sqcup \mathcal{N}$（$|\mathcal{F}| = n$），沿用论文 Definitions 3–5 与 14–15 的定义（Weak AXp、AXp、PI-explanation、Constrained FTU、Existential Fairness、Universal Fairness）。记两类单向蕴含箭头：
- **决策级（对任意合法点 $x \in \mathbb{F}[\mathcal{C}_1 \land \mathcal{C}_2]$）**：
  - `Fair↓`：$x$ 在 $\mathbb{F}[\mathcal{C}_1]$ 存在公平 PI $\implies$ $x$ 在 $\mathbb{F}[\mathcal{C}_1 \land \mathcal{C}_2]$ 存在公平 PI；
  - `Fair↑`：$x$ 在 $\mathbb{F}[\mathcal{C}_1 \land \mathcal{C}_2]$ 存在公平 PI $\implies$ $x$ 在 $\mathbb{F}[\mathcal{C}_1]$ 存在公平 PI；
  - `Unfair↓`：$x$ 在 $\mathbb{F}[\mathcal{C}_1]$ 存在不公平 PI $\implies$ $x$ 在 $\mathbb{F}[\mathcal{C}_1 \land \mathcal{C}_2]$ 存在不公平 PI；
  - `Unfair↑`：$x$ 在 $\mathbb{F}[\mathcal{C}_1 \land \mathcal{C}_2]$ 存在不公平 PI $\implies$ $x$ 在 $\mathbb{F}[\mathcal{C}_1]$ 存在不公平 PI（逆否命题：局部全称公平向下保持）。
- **分类器级（全局）**：
  - `Exist↓` / `Exist↑`：$\kappa$ 在 $\mathbb{F}[\mathcal{C}_1]$ 存在公平 $\Rightarrow / \Leftarrow$ $\kappa$ 在 $\mathbb{F}[\mathcal{C}_1 \land \mathcal{C}_2]$ 存在公平；
  - `Univ↓` / `Univ↑`：$\kappa$ 在 $\mathbb{F}[\mathcal{C}_1]$ 全称公平 $\Rightarrow / \Leftarrow$ $\kappa$ 在 $\mathbb{F}[\mathcal{C}_1 \land \mathcal{C}_2]$ 全称公平。
  - 注：`FTU↓` 在所有情形下由 $\mathbb{F}[\mathcal{C}_1 \land \mathcal{C}_2] \subseteq \mathbb{F}[\mathcal{C}_1]$ 平凡成立；`FTU↑` 在所有非平凡松弛下均不成立（$\kappa$ 可在被删区域违规）。

---

## 2. 广义 Figure 1 完整分类总表

按“保留核心 $\mathcal{C}_1$ 是否含交叉约束”与“被删约束 $\mathcal{C}_2$ 的变量位置”，完整分类如下：

| 结构情形（保留 $\mathcal{C}_1$，忽略 $\mathcal{C}_2$） | `Fair↓` | `Fair↑` | `Unfair↓` | `Unfair↑` | `Exist↓` | `Univ↓` | `Exist↑ / Univ↑` | Rocq 定理 / 反例名 |
|---|:---:|:---:|:---:|:---:|:---:|:---:|:---:|---|
| **A1. $\mathcal{C}_1$ 无交叉，忽略纯 $\mathcal{P}$ 约束 $\mathcal{C}_2$** | **✓** | ✗ | ✗ | **✓** | **✓** | **✓** | ✗ | `a1_fair_down`, `a1_unfair_up`, `a1_exist_down`, `a1_univ_down` |
| **A2. $\mathcal{C}_1$ 无交叉，忽略纯 $\mathcal{N}$ 约束 $\mathcal{C}_2$** | **✓** | **✓** | ✗ | ✗ | **✓** | **✓** | ✗ | `a2_fair_down`, `a2_fair_up`, `a2_exist_down`, `a2_univ_down` |
| **B1. $\mathcal{C}_1$ 含交叉，忽略纯 $\mathcal{P}$ 约束 $\mathcal{C}_2$（变量重叠）** | ✗ | ✗ | ✗ | ✗ | ✗ | ✗ | ✗ | `ce_b1_exist_down_fails`, `ce_b1_univ_down_fails` |
| **B2. $\mathcal{C}_1$ 含交叉，忽略纯 $\mathcal{N}$ 约束 $\mathcal{C}_2$（变量重叠）** | ✗ | ✗ | ✗ | ✗ | ✗ | ✗ | ✗ | `ce_b2_exist_down_fails`, `ce_b2_univ_down_fails` |
| **C1. $\mathcal{C}_1$ 含交叉，忽略纯 $\mathcal{P}$ 约束 $\mathcal{C}_2$（变量不相交）** | ✗ *(FTU下✓)* | ✗ *(FTU下✓)* | ✗ *(FTU下✓)* | **✓** | **✓** | **✓** | ✗ *(FTU下✓)* | `c1_unfair_up`, `c1_ftu_*_invariance`, `c1_exist_down`, `c1_univ_down` |
| **C2. $\mathcal{C}_1$ 含交叉，忽略纯 $\mathcal{N}$ 约束 $\mathcal{C}_2$（变量不相交，一般）** | ✗ | ✗\* | ✗ | ✗\* | ✗ | ✗\* | ✗ | `ce_c2_exist_down_fails`, `ce_c2_univ_down_fails` |
| **C2′. C2 特例：$\mathcal{C}_2(N_2)$ 为单点冻结（$|\mathbb{F}_2|=1$，如 $|N_2|=1$）** | ✗ | **✓** | ✗ | **✓** | ✗ | **✓** | ✗ | `c2_singleton_fair_up`, `c2_singleton_unfair_up`, `c2_singleton_univ_down` |
| **D. 忽略与 $V(\kappa)$ 不连通的任意可满足约束分量 $K$** | **✓** | **✓** | **✓** | **✓** | **✓** | **✓** | **✓** | `d_component_exact_pi_invariance`, `d_component_*_invariance` |

---

## 3. 核心定理与严格数学证明

### 预备引理：无交叉积空间的三层等价性（`nocross_ftu_iff_exist`, `nocross_ftu_iff_univ`）

设可行空间可分解为笛卡尔积 $\mathbb{F} = \mathbb{P} \times \mathbb{N}$（即无跨 $\mathcal{P}$-$\mathcal{N}$ 约束）。
1. **覆盖引理（`nocross_fair_cov_implies_fair_axp`）**：若 $A \subseteq \mathcal{N}$，$T$ 为 $x \in \mathbb{F}$ 处的 AXp，且 $\mathrm{cov}_{\mathbb{F}}(A) \subseteq \mathrm{cov}_{\mathbb{F}}(T)$，则必有 $T \subseteq \mathcal{N}$。
   *证明*：对任意 $y \in \mathbb{F}$，若 $y$ 在 $T \cap \mathcal{N}$ 上与 $x$ 一致，对任意 $j \in T \cap \mathcal{P}$，取拼合点 $z = (y_{\mathcal{P}}, x_{\mathcal{N}}) \in \mathbb{P} \times \mathbb{N}$。因 $A \subseteq \mathcal{N}$，$z$ 与 $x$ 在 $A$ 上一致，故由 $\mathrm{cov}_{\mathbb{F}}(A) \subseteq \mathrm{cov}_{\mathbb{F}}(T)$ 得 $z_j = x_j$，即 $y_j = x_j$。从而 $\mathrm{cov}_{\mathbb{F}}(T \cap \mathcal{N}) = \mathrm{cov}_{\mathbb{F}}(T)$，由 $T$ 的 AXp 极小性得 $T \cap \mathcal{P} = \emptyset$。$\blacksquare$
2. **等价性**：在 $\mathbb{F} = \mathbb{P} \times \mathbb{N}$ 上，$\text{Constrained FTU} \iff \text{ExistFair} \iff \text{UnivFair}$。
   *证明*：$\text{ExistFair}, \text{UnivFair} \implies \text{FTU}$ 为定义所含。反之若 FTU 成立：对任意含敏感特征的弱 AXp $T$ 与任意 $y \in \mathrm{cov}_{\mathbb{F}}(T \cap \mathcal{N})$，拼合点 $z = (x_{\mathcal{P}}, y_{\mathcal{N}}) \in \mathrm{cov}_{\mathbb{F}}(T)$ 且与 $y$ 在 $\mathcal{N}$ 上相同，由 FTU 得 $\kappa(y) = \kappa(z) = \kappa(x)$，故 $T \cap \mathcal{N}$ 已是弱 AXp，无任何不公平 AXp/PI 存在（`UnivFair`）；同时 $\mathcal{N}$ 本身是弱 AXp，覆盖它的 PI 由覆盖引理必公平（`ExistFair`）。$\blacksquare$

---

### 定理 1（情形 A1：无交叉背景 + 纯 $\mathcal{P}$ 约束松弛——广义 Prop 10 & Prop 13）

设 $\mathbb{F}[\mathcal{C}_1] = \mathbb{P}_1 \times \mathbb{N}_1$，$\mathcal{C}_2$ 仅依赖 $\mathcal{P}$，故 $\mathbb{F}[\mathcal{C}_1 \land \mathcal{C}_2] = \mathbb{P}_{12} \times \mathbb{N}_1$（$\emptyset \neq \mathbb{P}_{12} \subseteq \mathbb{P}_1$）。则对任意 $x \in \mathbb{F}[\mathcal{C}_1 \land \mathcal{C}_2]$：
1. **（`a1_fair_down`）** 若 $x$ 在 $\mathbb{F}[\mathcal{C}_1]$ 存在公平 PI，则在 $\mathbb{F}[\mathcal{C}_1 \land \mathcal{C}_2]$ 存在公平 PI；
2. **（`a1_unfair_up`）** 若 $x$ 在 $\mathbb{F}[\mathcal{C}_1 \land \mathcal{C}_2]$ 存在不公平 PI，则在 $\mathbb{F}[\mathcal{C}_1]$ 存在不公平 PI；
3. **（`a1_exist_down`, `a1_univ_down`）** 全局 `Exist↓` 与 `Univ↓` 均成立。

*证明*：
1. 设 $S \subseteq \mathcal{N}$ 为 $\mathbb{F}[\mathcal{C}_1]$ 中公平 PI，则 $S$ 在子空间 $\mathbb{F}[\mathcal{C}_1 \land \mathcal{C}_2]$ 中仍是弱 AXp。取覆盖 $S$ 的 PI $T$，由预备引理 1（应用于积空间 $\mathbb{P}_{12} \times \mathbb{N}_1$）立得 $T \subseteq \mathcal{N}$。
2. 设 $T$ 为 $\mathbb{F}[\mathcal{C}_1 \land \mathcal{C}_2]$ 中不公平 PI（$T \cap \mathcal{P} \neq \emptyset$）。令 $T' = T \cup \mathcal{P}$，则 $\mathrm{cov}_{\mathcal{C}_1}(T') = \{x_{\mathcal{P}}\} \times \mathrm{cov}_{\mathbb{N}_1}(T \cap \mathcal{N}) \subseteq \mathrm{cov}_{\mathcal{C}_1 \land \mathcal{C}_2}(T)$，故 $T'$ 是 $\mathbb{F}[\mathcal{C}_1]$ 中弱 AXp。取覆盖 $T'$ 的 PI $S$。若 $S$ 不公平则证毕；若 $S \subseteq \mathcal{N}$ 公平，则由 $\mathrm{cov}_{\mathcal{C}_1}(T') \subseteq \mathrm{cov}_{\mathcal{C}_1}(S) = \mathbb{P}_1 \times \mathrm{cov}_{\mathbb{N}_1}(S)$ 投影得 $\mathrm{cov}_{\mathbb{N}_1}(T \cap \mathcal{N}) \subseteq \mathrm{cov}_{\mathbb{N}_1}(S)$，从而在 $\mathbb{F}[\mathcal{C}_1 \land \mathcal{C}_2]$ 中 $S$ 为弱 AXp 且 $\mathrm{cov}_{12}(T) \subseteq \mathrm{cov}_{12}(S)$。由 $T$ 为 PI 的最大覆盖性必有 $\mathrm{cov}_{12}(T) = \mathrm{cov}_{12}(S)$，再由预备引理 1 迫出 $T \subseteq \mathcal{N}$，矛盾。
3. 直接由 (1)、(2) 与 `FTU↓` 推出。$\blacksquare$

---

### 定理 2（情形 A2：无交叉背景 + 纯 $\mathcal{N}$ 约束松弛——广义 Prop 11）

设 $\mathbb{F}[\mathcal{C}_1] = \mathbb{P}_1 \times \mathbb{N}_1$，$\mathcal{C}_2$ 仅依赖 $\mathcal{N}$，故 $\mathbb{F}[\mathcal{C}_1 \land \mathcal{C}_2] = \mathbb{P}_1 \times \mathbb{N}_{12}$（$\emptyset \neq \mathbb{N}_{12} \subseteq \mathbb{N}_1$）。则：
1. **（`a2_fair_down` & `a2_fair_up`）** 对任意 $x \in \mathbb{F}[\mathcal{C}_1 \land \mathcal{C}_2]$，$x$ 在 $\mathbb{F}[\mathcal{C}_1]$ 存在公平 PI **当且仅当** $x$ 在 $\mathbb{F}[\mathcal{C}_1 \land \mathcal{C}_2]$ 存在公平 PI；
2. **（`a2_exist_down`, `a2_univ_down`）** 全局 `Exist↓` 与 `Univ↓` 均成立。

*证明*：
- `Fair↓` 与定理 1(1) 完全相同。
- `Fair↑`：若 $S \subseteq \mathcal{N}$ 为 $\mathbb{F}[\mathcal{C}_1 \land \mathcal{C}_2]$ 中公平 PI，则 $\mathbb{P}_1 \times \{x_{\mathcal{N}}\} \subseteq \mathbb{P}_1 \times \mathrm{cov}_{\mathbb{N}_{12}}(S) = \mathrm{cov}_{12}(S)$，故 $\kappa$ 在 $\mathrm{cov}_{\mathcal{C}_1}(\mathcal{N}) = \mathbb{P}_1 \times \{x_{\mathcal{N}}\}$ 上取常值，即 $\mathcal{N}$ 是 $\mathbb{F}[\mathcal{C}_1]$ 中弱 AXp；取覆盖 $\mathcal{N}$ 的 PI $T$，由预备引理 1 得 $T \subseteq \mathcal{N}$。
- 全局 `Exist↓`、`Univ↓` 由无交叉积空间等价性（预备引理 2）与 `FTU↓` 立即得出。$\blacksquare$

---

### 定理 3（情形 D：安全分量剪枝定理——精确双向不变性）

设特征子集 $K \subseteq \mathcal{F}$ 在 $\mathbb{F}[\mathcal{C}_1]$ 上满足乘积分解（$\mathbb{F}[\mathcal{C}_1] = \mathbb{F}_{-K} \times \mathbb{F}_K^{(1)}$），$\mathcal{C}_2$ 仅依赖 $K$ 且 $\mathbb{F}[\mathcal{C}_1 \land \mathcal{C}_2] = \mathbb{F}_{-K} \times \mathbb{F}_K^{(12)} \neq \emptyset$，且 $\kappa$ 在 $\mathbb{F}[\mathcal{C}_1]$ 上不依赖 $K$（对任意 $x, y \in \mathbb{F}[\mathcal{C}_1]$，$x_{-K} = y_{-K} \implies \kappa(x) = \kappa(y)$）。则：
1. **（`d_component_exact_pi_invariance`）** 对任意 $x \in \mathbb{F}[\mathcal{C}_1], x' \in \mathbb{F}[\mathcal{C}_1 \land \mathcal{C}_2]$，只要 $x_{-K} = x'_{-K}$，就有：
   $$S \text{ 是 } (x, \mathbb{F}[\mathcal{C}_1]) \text{ 的 PI} \iff S \text{ 是 } (x', \mathbb{F}[\mathcal{C}_1 \land \mathcal{C}_2]) \text{ 的 PI}.$$
2. **（`d_component_ftu/exist/univ_invariance`）** Constrained FTU、Existential Fairness、Universal Fairness 在 $\mathbb{F}[\mathcal{C}_1]$ 与 $\mathbb{F}[\mathcal{C}_1 \land \mathcal{C}_2]$ 之间**完全双向等价**。

*证明*：因 $\kappa$ 不依赖 $K$，任一含 $K$ 变量的弱 AXp $S$ 去掉 $K$ 后仍是弱 AXp，故两空间中所有 AXp 均与 $K$ 不交。对任意 $S \subseteq \mathcal{F} \setminus K$，由于 $\mathbb{F}_K^{(12)} \neq \emptyset$，弱 AXp 性质与覆盖包含偏序完全由 $\mathbb{F}_{-K}$ 投影决定，且 $\mathbb{F}[\mathcal{C}_1]$ 中每一点 $x$ 都可在 $K$ 坐标换入 $\mathbb{F}_K^{(12)}$ 的代表点 $z_0$ 得到 $x' \in \mathbb{F}[\mathcal{C}_1 \land \mathcal{C}_2]$，从而逐点 PI 集合与三层全局公平性均精确不变。$\blacksquare$

---

### 定理 4（情形 C1：任意交叉背景 + 不相交纯 $\mathcal{P}$ 约束——广义 Prop 13 与 FTU 解耦）

设 $\mathcal{C}_1$ 可含**任意交叉约束**，$P_2 \subseteq \mathcal{P}$ 与 $\mathrm{vars}(\mathcal{C}_1)$ 不相交（即 $\mathbb{F}[\mathcal{C}_1] = \mathbb{F}_1 \times \{0,1\}^{P_2}$），$\mathcal{C}_2$ 仅依赖 $P_2$ 且 $\mathbb{F}[\mathcal{C}_1 \land \mathcal{C}_2] = \mathbb{F}_1 \times \mathbb{P}_2 \neq \emptyset$。则：
1. **（`c1_unfair_up`，对任意 $\kappa$ 无条件成立）** 对任意 $x \in \mathbb{F}[\mathcal{C}_1 \land \mathcal{C}_2]$，若 $x$ 在 $\mathbb{F}[\mathcal{C}_1 \land \mathcal{C}_2]$ 存在不公平 PI，则 $x$ 在 $\mathbb{F}[\mathcal{C}_1]$ 存在不公平 PI。
2. **（`c1_ftu_decouples_P2` & `c1_ftu_*_invariance`）** 若 $\kappa$ 在 $\mathbb{F}[\mathcal{C}_1]$ 上满足 Constrained FTU，则 $\kappa$ 在 $\mathbb{F}[\mathcal{C}_1]$ 上自动完全不依赖 $P_2$，从而由定理 3 得**所有 AXp、PI 与 Exist/Univ 公平性 100% 双向精确不变**。
3. **（`c1_exist_down`, `c1_univ_down`，无条件成立）** 对任意 $\kappa$，全局 `Exist↓` 与 `Univ↓` 均成立。

*证明（1）*：设 $T$ 为 $\mathbb{F}_1 \times \mathbb{P}_2$ 中不公平 PI，令 $T' = T \cup P_2$，则 $T'$ 为 $\mathbb{F}[\mathcal{C}_1]$ 中弱 AXp。取覆盖 $T'$ 的 PI $S$。若 $S$ 不公平则证毕；若 $S \subseteq \mathcal{N}$ 公平，则 $S \cap P_2 = \emptyset$。由 $\mathrm{cov}_{\mathcal{C}_1}(T') \subseteq \mathrm{cov}_{\mathcal{C}_1}(S)$ 投影到 $\mathbb{F}_1$ 得 $\mathrm{cov}_{\mathbb{F}_1}(T \setminus P_2) \subseteq \mathrm{cov}_{\mathbb{F}_1}(S)$，从而在 $\mathbb{F}_1 \times \mathbb{P}_2$ 中 $\mathrm{cov}_{12}(T) \subseteq \mathrm{cov}_{12}(S)$。由 $T$ 的 PI 最大性必有 $\mathrm{cov}_{12}(T) = \mathrm{cov}_{12}(S)$。
- 若 $T \cap P_2 \neq \emptyset$，则去掉 $P_2$ 后的 $T \setminus P_2$ 在 $\mathbb{F}_1 \times \mathbb{P}_2$ 中与 $S$ 有包含关系（任一 $y \in \mathrm{cov}_{12}(T \setminus P_2)$ 在 $P_2$ 换成 $x_{P_2}$ 后落入 $\mathrm{cov}_{12}(T) = \mathrm{cov}_{12}(S)$，因 $S \cap P_2 = \emptyset$ 故 $y \in \mathrm{cov}_{12}(S)$），故 $T \setminus P_2$ 已是弱 AXp，与 $T$ 的 AXp 极小性矛盾！因此 $T \cap P_2 = \emptyset$。
- 由此回到 $\mathbb{F}[\mathcal{C}_1] = \mathbb{F}_1 \times \{0,1\}^{P_2}$ 中，$\mathrm{cov}_1(T) = \mathrm{cov}_1(S)$。因 $T$ 在子空间 $\mathbb{F}_{12}$ 中已极小，故 $T$ 在 $\mathbb{F}[\mathcal{C}_1]$ 中仍是 AXp，且覆盖集等于 PI $S$ 的最大覆盖集，因此 **$T$ 本身就是 $\mathbb{F}[\mathcal{C}_1]$ 中的不公平 PI**！$\blacksquare$

*证明（2、3）*：对任意在 $\mathcal{F} \setminus P_2$ 上一致的 $x, y \in \mathbb{F}[\mathcal{C}_1]$，因 $P_2 \subseteq \mathcal{P}$，$x, y$ 在全部非敏感特征 $\mathcal{N}$ 上一致，故 FTU 迫使 $\kappa(x) = \kappa(y)$，直接套用定理 3 即得 (2)；而 `ExistFair`/`UnivFair` 蕴含 FTU，立得 (3)。$\blacksquare$

---

### 定理 5（情形 C2′：不相交纯 $\mathcal{N}$ 单点冻结的精确相变边界）

设 $N_2 \subseteq \mathcal{N}$ 与 $\mathrm{vars}(\mathcal{C}_1)$ 不相交，且 $\mathcal{C}_2(N_2)$ 将 $N_2$ 冻结为**唯一合法取值**（$|\mathbb{F}_2| = 1$，特别是 $|N_2| = 1$ 的一切非平凡约束）。则 `Fair↑`（`c2_singleton_fair_up`）、`Unfair↑`（`c2_singleton_unfair_up`）以及全局 `Univ↓`（`c2_singleton_univ_down`）均无条件成立；但 `Exist↓` 仍可在 $n=4$ 时失效（反例 5）。

*证明概要*：设 $T$ 为 $\mathbb{F}_1 \times \{x_2^*\}$ 中不公平 PI（$T \cap N_2 = \emptyset$），令 $T' = T \cup N_2$，取 $\mathbb{F}[\mathcal{C}_1]$ 中覆盖 $T'$ 的 PI $S$。若 $S$ 公平，令 $S_1 = S \setminus N_2, S_2 = S \cap N_2$。在单切片 $x_2^*$ 上 $\mathrm{cov}_{12}(T) \subseteq \mathrm{cov}_{12}(S_1)$，由 $T$ 的 PI 最大性得 $\mathrm{cov}_{12}(T) = \mathrm{cov}_{12}(S_1)$。于是令 $T'' = T \cup S_2$，在 $\mathbb{F}[\mathcal{C}_1]$ 中有 $\mathrm{cov}_1(T'') = \mathrm{cov}_1(S)$！取 $T''$ 内部 AXp $A \subseteq T''$，则 $A \setminus N_2 \subseteq T$ 在切片上仍是弱 AXp，由 $T$ 极小性迫出 $A \setminus N_2 = T$，故 $A$ 仍含敏感特征且覆盖集等于 PI $S$，即 $A$ 为 $\mathbb{F}[\mathcal{C}_1]$ 中不公平 PI。`Fair↑` 对偶构造 $S'' = S \cup (T \cap N_2)$ 同理。$\blacksquare$

---

## 4. 六个极简锐利反例（全部在 Rocq 与 Python 中机械验证）

| 编号 | 破坏的箭头 | 情形 | 变量数 | $\mathcal{P}$ | $\mathcal{C}_1$（保留核心） | $\mathcal{C}_2$（被忽略部分） | 分类器 $\kappa$（均满足全局 FTU） | 公平性变化 |
|:---:|---|---|:---:|:---:|---|---|---|---|
| **CE-1** | `Exist↓` | **B1**（重叠纯 $\mathcal{P}$） | 4 | $\{p,q\}$ | $(p \to a) \land (q \to b) \land ((a \land b) \to (p \lor q))$ | $p \leftrightarrow q$ | $a \land b$ | `Exist: True -> False` ($8 \to 4$ 点) |
| **CE-2** | `Univ↓` | **B1**（重叠纯 $\mathcal{P}$） | 4 | $\{p,q\}$ | $(p \to (\neg a \land (q \leftrightarrow b))) \land (\neg p \to \neg(\neg q \land \neg a \land b))$ | $p \leftrightarrow q$ | $\neg(a \land b)$ | `Univ: True -> False` ($9 \to 4$ 点) |
| **CE-3** | `Exist↓` | **B2**（重叠纯 $\mathcal{N}$） | 3 | $\{p\}$ | $p \leftrightarrow (a \lor b)$ | $\neg(a \land b)$ | $a \oplus b$ | `Exist: True -> False` ($4 \to 3$ 点) |
| **CE-4** | `Univ↓` | **B2**（重叠纯 $\mathcal{N}$） | 3 | $\{p\}$ | $(p \to (a \lor b)) \land (\neg p \to (a \leftrightarrow b))$ | $\neg(a \land \neg b)$ | $\neg b$ | `Univ: True -> False` ($5 \to 4$ 点) |
| **CE-5** | `Exist↓` | **C2**（不相交纯 $\mathcal{N}$, $|N_2|=1$） | 4 | $\{p\}$ | $(p \to b) \land (\neg p \to (a \leftrightarrow b))$ | $c = 1$ | $b \land (a \oplus c)$ | `Exist: True -> False` ($8 \to 4$ 点) |
| **CE-6** | `Univ↓` | **C2**（不相交纯 $\mathcal{N}$, $|N_2|=2$） | 5 | $\{p\}$ | $p \leftrightarrow (a \land b)$ | $c \leftrightarrow d$ | $(\neg c \land \neg d \land a) \lor (c \land d \land b)$ | `Univ: True -> False` ($16 \to 8$ 点) |

> **CE-6 的直觉机制**：在 $\mathbb{F}[\mathcal{C}_1]$ 上，切片 $(c,d)=(0,0)$ 中 $\{a,c,d\}$ 严格吞并 $\{p,c,d\}$，切片 $(1,1)$ 中 $\{b,c,d\}$ 严格吞并 $\{p,c,d\}$，而 $\{p\}$ 单独被 $(0,1),(1,0)$ 上 $\kappa=0$ 阻断，故全部 16 个点无一不公平（全局全称公平）。加入与 $\mathcal{C}_1$ 变量完全不相交的纯非敏感约束 $c \leftrightarrow d$ 删去 $(0,1),(1,0)$ 后，$\{p\}$ 在 $(1,1,1,0,0)$ 与 $(1,1,1,1,1)$ 处成为跨切片的弱 AXp，任何单切片公平解释 $\{a,c\},\{b,c\}$ 均无法吞并它，导致 $\{p\}$ 沦为不公平 PI！

---

## 5. 实践意义与复杂度评注

1. **线性时间安全剪枝预处理**：在任意含复杂交叉约束的现实模型中，构造约束原始图 $G(\mathcal{C})$ 并计算与 $\kappa$ 依赖变量集 $V(\kappa)$ 不连通的约束分量（以及在 FTU 验证通过后所有与交叉约束不相交的纯 $\mathcal{P}$ 分量），可在 $O(|V| + |\mathcal{C}| + |\kappa|)$ 时间内安全剪除，**不改变任何 AXp、PI 与三层公平性判定结果**。
2. **一般语义安全剪枝的复杂度下界**：若允许 $\mathcal{C}_2$ 与交叉核心或 $V(\kappa)$ 重叠，判定“删去 $\mathcal{C}_2$ 是否不改变公平性”只需令 $\mathcal{C}_1 = \emptyset$ 并取无约束公平分类器 $\kappa$，即直接归约回原论文受约束公平性验证本身（因此对存在/全称公平性至少达到与主问题同阶的高复杂度下界）。
