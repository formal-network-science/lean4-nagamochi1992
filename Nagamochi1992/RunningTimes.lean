module

public import Nagamochi1992.Programs.Fast
public import Nagamochi1992.Programs.ParallelClasses

/-! # The running times

A bound `O(f)` on the running time of a computation is stated as follows: there are one program `P`
and one constant `C` such that, for every input, `P` halts within `C · f` steps with the right
output. The input is a multigraph on the nodes `0, …, |V| - 1` with the edges `0, …, |E| - 1`, given
by the two arrays of the ends of the edges; the rest of the memory is arbitrary, so that a program
has to initialize what it uses.

Where a bound of the paper is `0` for a graph without edges, `f + 1` stands for `f`: a program takes
at least one step. -/

@[expose] public section

namespace Nagamochi1992

open Graph Programs
open AlgorithmAnalysis RAM NagamochiIbaraki

/-- **Lemma 3.2** (`lem:3.2.time`), the time: FOREST runs in `O(|V| + |E|)` time. The program
returns the partition as the array `q`: the edge `e` is in `E_{q(e)}`. -/
theorem lemma3_2_time : ∃ (P : Program) (C : ℕ), ∀ G : Graph ℕ ℕ, IsMultigraph G →
    ∀ s : Memory, s.HoldsGraph G → ∃ t s', Runs P s t s' ∧ t ≤ C * (V(G).ncard + E(G).ncard) ∧
      ∃ l, Forest G l fun i => {e ∈ E(G) | s'.natArray "q" e = i} := by
  obtain ⟨C, h⟩ := loadGraph_forest_spec
  refine ⟨.ofRAM (loadGraph ;; forest), C, fun G hG s hs => ?_⟩
  obtain ⟨t, s', hr, ht, -, hl, -⟩ := exists_runs (by decide) (h s.toRAM G hG hs.toRAM)
  exact ⟨t, s', hr, ht, hl⟩

/-- **Section 3** (`sec3:prepare`). The "sets `E_uv` for all `u, v ∈ V` can be prepared in linear
time at the beginning of the algorithm", so that lines 6 and 7 of FOREST and of CAPFOREST can go
through the unscanned edges of a node `x` neighbour by neighbour.

The memory holds, for each node `x`, a list `nb x` with an entry `i` for each node `y` adjacent to
`x`, and for each such entry a list `ed i` with an entry `h` for each edge of `E_xy`. In a linked
list, the pointer `i + 1` leads to the entry `i`, and `0` is the end: the list `nb x` starts at
`nhead[x]` and goes on by `nnext`, and `nto[i]` is `y`; the list `ed i` starts at `ehead[i]` and
goes on by `enext`, and `hedge[h]` is the edge. `IsScanOrder G ∅ x` says that these are the nodes
adjacent to `x`, each once, each with the edges of `E_xy`, each once. -/
theorem prepare_time : ∃ (P : Program) (C : ℕ), ∀ G : Graph ℕ ℕ, IsMultigraph G →
    ∀ s : Memory, s.HoldsGraph G → ∃ t s', Runs P s t s' ∧ t ≤ C * (V(G).ncard + E(G).ncard) ∧
      ∃ nb ed : ℕ → List ℕ, ∀ x ∈ V(G),
        Chain (s'.natArray "nnext") (s'.natArray "nhead" x) (nb x) ∧
          (∀ i ∈ nb x, Chain (s'.natArray "enext") (s'.natArray "ehead" i) (ed i)) ∧
            IsScanOrder G ∅ x ((nb x).map fun i =>
              (s'.natArray "nto" i, (ed i).map (s'.natArray "hedge"))) := by
  obtain ⟨C, h⟩ := prepareClasses_spec
  exact ⟨.ofRAM prepareClasses, C, fun G hG s hs =>
    exists_runs (by decide) (h s.toRAM G hG hs.toRAM)⟩

/-- **Section 1** (`sec1:sparse.time`), [8]. A `k`-edge-connected spanning subgraph `(V, E')` with
`|E'| ≤ k|V|` of a `k`-edge-connected multigraph can be found in `O(|E|)` time, for `k ≥ 1`. -/
theorem sparse_time : ∃ (P : Program) (C : ℕ), ∀ (G : Graph ℕ ℕ) (k : ℕ), IsMultigraph G →
    1 ≤ k → IsEdgeConnected G k → ∀ s : Memory, s.HoldsGraph G → s.nat "k" = k →
      ∃ t s', Runs P s t s' ∧ t ≤ C * E(G).ncard ∧
        IsEdgeConnected (G.restrict (s'.markedEdges G)) k ∧
          (s'.markedEdges G).ncard ≤ k * V(G).ncard := by
  obtain ⟨C, h⟩ := sparseSubgraph_spec
  refine ⟨.ofRAM sparseSubgraph, 3 * C, fun G k hG hk hc s hs hks => ?_⟩
  obtain ⟨t, s', hr, ht, l, E, hE, hF⟩ := exists_runs (by decide) (h s.toRAM G hG hs.toRAM)
  obtain ⟨hc', -, hcard⟩ := isEdgeConnected_prefixGraph hG hE hc
  replace hF : s'.markedEdges G = ⋃ i ∈ Set.Icc 1 k, E i := hks ▸ hF
  refine ⟨t, s', hr, ht.trans ?_, by rwa [hF], ?_⟩
  · have hV := ncard_vertexSet_le hG (hk.trans ((isEdgeConnected_iff_le hG).1 hc))
    rw [mul_comm 3 C, mul_assoc]
    exact Nat.mul_le_mul_left C (by omega)
  · refine (Set.ncard_le_ncard ?_ (hG.prefixGraph E k).finite_edgeSet).trans hcard
    exact fun e he => ⟨he.1, hF ▸ he⟩

/-- **Theorem 4.1** (`thm:4.1`). `λ(G)` and a minimum cut `F ⊆ E` of a multigraph `G = (V, E)` can
be found by TESTEC in `O(|E||V|)` time. On a connected graph, what the program returns is a
conclusion of TESTEC; on a disconnected graph, where TESTEC can stop without a conclusion, the
program returns `λ(G) = 0` and `F = ∅`. -/
theorem theorem4_1 : ∃ (P : Program) (C : ℕ), ∀ G : Graph ℕ ℕ, IsMultigraph G →
    ∀ s : Memory, s.HoldsGraph G → ∃ t s', Runs P s t s' ∧
      t ≤ C * (E(G).ncard * V(G).ncard + 1) ∧ s'.nat "k" = edgeConnectivity G ∧
        IsMinimumCut G (s'.markedEdges G) ∧
          (Connected G → ∃ i, Testec G i (s'.nat "k") (s'.markedEdges G)) := by
  obtain ⟨C, h⟩ := computeConnectivity_spec
  exact ⟨.ofRAM computeConnectivity, C, fun G hG s hs =>
    exists_runs (by decide) (h s.toRAM G hG hs.toRAM)⟩

/-- **Corollary 4.1 (1)** (`cor:4.1.1`). Given `k > 0`, checking `λ(G) ≥ k` can be computed in
`O(|E| + k|V|²)` time; if `λ(G) ≤ k`, then a minimum cut can be constructed in the same time. -/
theorem corollary4_1_1 : ∃ (P : Program) (C : ℕ), ∀ (G : Graph ℕ ℕ) (k : ℕ), IsMultigraph G →
    0 < k → ∀ s : Memory, s.HoldsGraph G → s.nat "k" = k → ∃ t s', Runs P s t s' ∧
      t ≤ C * (E(G).ncard + k * V(G).ncard ^ 2) ∧
        (s'.nat "answer" = 1 ↔ k ≤ edgeConnectivity G) ∧
          (edgeConnectivity G ≤ k → IsMinimumCut G (s'.markedEdges G)) := by
  obtain ⟨C, h⟩ := checkConnectivity_spec
  exact ⟨.ofRAM checkConnectivity, C, fun G k hG hk s hs hks =>
    exists_runs (by decide) (h s.toRAM G k hG hk hs.toRAM hks)⟩

/-- **Corollary 4.1 (2)** (`cor:4.1.2`). `λ(G)` and a minimum cut `F ⊆ E` of `G` can be computed in
`O(|E| + λ(G)|V|²)` time. -/
theorem corollary4_1_2 : ∃ (P : Program) (C : ℕ), ∀ G : Graph ℕ ℕ, IsMultigraph G →
    ∀ s : Memory, s.HoldsGraph G → ∃ t s', Runs P s t s' ∧
      t ≤ C * (E(G).ncard + edgeConnectivity G * V(G).ncard ^ 2 + 1) ∧
        s'.nat "k" = edgeConnectivity G ∧ IsMinimumCut G (s'.markedEdges G) := by
  obtain ⟨C, h⟩ := computeConnectivityDoubling_spec
  exact ⟨.ofRAM computeConnectivityDoubling, C, fun G hG s hs =>
    exists_runs (by decide) (h s.toRAM G hG hs.toRAM)⟩

/-- **Section 5** (`sec5:capforest.time`). CAPFOREST can be executed in `O(|E| + |V| log |V|)`
time. -/
theorem capforest_time : ∃ (P : Program) (C : ℕ), ∀ (G : Graph ℕ ℕ) (c : ℕ → ℝ), IsNetwork G c →
    ∀ s : Memory, s.HoldsNetwork G c → ∃ t s', Runs P s t s' ∧
      t ≤ C * (E(G).ncard + V(G).ncard * Nat.log 2 V(G).ncard) ∧
        ∃ l q, Capforest G c l q ∧ ∀ e ∈ E(G), s'.realArray "q" e = q e := by
  obtain ⟨C, h⟩ := runCapforest_spec
  refine ⟨.ofRAM runCapforest, C, fun G c hN s hs => ?_⟩
  obtain ⟨t, s', hr, ht, l, hl⟩ := exists_runs (by decide) (h s.toRAM G c hN hs.toRAM)
  classical
  refine ⟨t, s', hr, ht, l, fun e => if e ∈ E(G) then s'.realArray "q" e else 0,
    (capforest_iff_isScan hN.toIsMultigraph c l _).2 ⟨hl.congr (fun _ _ => rfl) fun e he => ?_,
      fun e he => by simp [he]⟩, fun e he => ?_⟩ <;> simp [he]

/-- **Theorem 5.1** (`thm:5.1`). A minimum cut `F` of a network `N = (G, c)` and its value `c(N)`
can be computed by MINCUT in `O(|E| + p|V| + |V|² log |V|)` time, where `p` is the number of pairs
of nodes between which `G` has an edge. The time is also `O(|E||V| + |V|² log |V|)`: the theorem
says so for a simple graph, where `p = |E|`, and the abstract for every network, since `p ≤ |E|`. On
a connected graph, what the program returns is a conclusion of MINCUT applied to the network whose
parallel edges are merged. -/
theorem theorem5_1 : ∃ (P : Program) (C : ℕ), ∀ (G : Graph ℕ ℕ) (c : ℕ → ℝ), IsNetwork G c →
    ∀ s : Memory, s.HoldsNetwork G c → ∃ t s', Runs P s t s' ∧
      t ≤ C * (E(G).ncard + adjacentPairs G * V(G).ncard +
        V(G).ncard ^ 2 * Nat.log 2 V(G).ncard) ∧
      t ≤ C * (E(G).ncard * V(G).ncard + V(G).ncard ^ 2 * Nat.log 2 V(G).ncard) ∧
        s'.real "k" = minCut G c ∧ IsMinimumCapacityCut G c (s'.markedEdges G) ∧
          (Connected G → ∃ R c', IsMerging G c R c' ∧
            ∃ i F, Mincut (G.restrict R) c' i (s'.real "k") F ∧ s'.markedEdges G =
              {e | ∃ e' ∈ F, ∃ x y, G.IsLink e x y ∧ G.IsLink e' x y}) := by
  obtain ⟨C, h⟩ := computeMinCut_spec
  refine ⟨.ofRAM computeMinCut, 2 * C, fun G c hN s hs => ?_⟩
  obtain ⟨t, s', hr, ht, hk, hcut, -, hmincut⟩ :=
    exists_runs (by decide) (h s.toRAM G c hN hs.toRAM)
  have hE : E(G).ncard ≤ E(G).ncard * V(G).ncard :=
    Nat.le_mul_of_pos_right _ (by have := hN.two_le_ncard; omega)
  have hp := Nat.mul_le_mul_right V(G).ncard (adjacentPairs_le hN.toIsMultigraph)
  refine ⟨t, s', hr, ht.trans (Nat.mul_le_mul_right _ (by omega)), ht.trans ?_, hk, hcut,
    hmincut⟩
  rw [mul_comm 2 C, mul_assoc]
  exact Nat.mul_le_mul_left C (by omega)

/-- **Section 5** (`sec5:merge.time`). The merging of the parallel edges of a network "requires
`O(|E|)` time". The term `+ 1` is for a graph without edges. The array `F` marks the edges that
remain, and `w` holds their capacities. -/
theorem merge_time : ∃ (P : Program) (C : ℕ), ∀ (G : Graph ℕ ℕ) (c : ℕ → ℝ), IsNetwork G c →
    ∀ s : Memory, s.HoldsNetwork G c → ∃ t s', Runs P s t s' ∧
      t ≤ C * (E(G).ncard + 1) ∧
        IsMerging G c (s'.markedEdges G) (s'.realArray "w") := by
  obtain ⟨C, h⟩ := mergeParallel_markCurrent_spec
  exact ⟨.ofRAM (mergeParallel ;; markCurrent), C, fun G c hN s hs =>
    exists_runs (by decide) (h s.toRAM G c hN hs.toRAM)⟩

/-- **Section 5** (`sec5:integer.time`). For a network `N` with integer capacities, the program of
Theorem 4.1 for TESTEC, applied to the multigraph `G(N)`, finds `c(N)` in `O((∑ c(e))|V|)` time. The
input is a copy `G'` of `G(N)`, whose edges are numbered by `ι`. -/
theorem integer_time : ∃ (P : Program) (C : ℕ), ∀ (G : Graph ℕ ℕ) (c : ℕ → ℕ), IsMultigraph G →
    (∀ e ∈ E(G), 0 < c e) → ∀ (G' : Graph ℕ ℕ) (ι : ℕ → ℕ × ℕ), V(G') = V(G) →
      Set.BijOn ι E(G') E(expand G c) →
        (∀ i ∈ E(G'), ∀ x y, G'.IsLink i x y ↔ (expand G c).IsLink (ι i) x y) →
          ∀ s : Memory, s.HoldsGraph G' → ∃ t s', Runs P s t s' ∧
            t ≤ C * ((∑ᶠ e ∈ E(G), c e) * V(G).ncard + 1) ∧
              (s'.nat "k" : ℝ) = minCut G (fun e => c e) := by
  obtain ⟨C, h⟩ := computeConnectivity_spec
  refine ⟨.ofRAM computeConnectivity, C, fun G c hG hc G' ι hV hι hlink s hs => ?_⟩
  obtain ⟨hE, hcard, hmin⟩ := minCut_eq_edgeConnectivity_expand hG hc
  obtain ⟨hG', hcard', hlam⟩ := edgeConnectivity_eq_of_bijOn hE hV hι hlink
  obtain ⟨t, s', hr, ht, hk, -⟩ := exists_runs (by decide) (h s.toRAM G' hG' hs.toRAM)
  rw [hcard', hcard, hV] at ht
  exact ⟨t, s', hr, ht, (congrArg Nat.cast (hk.trans hlam)).trans hmin.symm⟩

/-- **Corollary 5.1** (`cor:5.1`). The `λ(G)` of a multigraph `G = (V, E)` can be determined in
`O(|E| + min {λ(G)|V|², p|V| + |V|² log |V|})` time. The program also returns a minimum cut. -/
theorem corollary5_1 : ∃ (P : Program) (C : ℕ), ∀ G : Graph ℕ ℕ, IsMultigraph G →
    ∀ s : Memory, s.HoldsGraph G → ∃ t s', Runs P s t s' ∧
      t ≤ C * (E(G).ncard + min (edgeConnectivity G * V(G).ncard ^ 2)
        (adjacentPairs G * V(G).ncard + V(G).ncard ^ 2 * Nat.log 2 V(G).ncard) + 1) ∧
        s'.nat "k" = edgeConnectivity G ∧ IsMinimumCut G (s'.markedEdges G) := by
  obtain ⟨C, h⟩ := computeConnectivityFast_spec
  exact ⟨.ofRAM computeConnectivityFast, C, fun G hG s hs =>
    exists_runs (by decide) (h s.toRAM G hG hs.toRAM)⟩

/-- **Section 1** (`sec1:test`). Whether a multigraph `G = (V, E)` is `k`-edge-connected can be
tested in `O(|E| + min {k|V|², p|V| + |V|² log |V|})` time, for `k ≥ 1`. -/
theorem test_time : ∃ (P : Program) (C : ℕ), ∀ (G : Graph ℕ ℕ) (k : ℕ), IsMultigraph G →
    0 < k → ∀ s : Memory, s.HoldsGraph G → s.nat "k" = k → ∃ t s', Runs P s t s' ∧
      t ≤ C * (E(G).ncard + min (k * V(G).ncard ^ 2)
        (adjacentPairs G * V(G).ncard + V(G).ncard ^ 2 * Nat.log 2 V(G).ncard)) ∧
        (s'.nat "answer" = 1 ↔ IsEdgeConnected G k) := by
  obtain ⟨C, h⟩ := testConnectivity_spec
  refine ⟨.ofRAM testConnectivity, C, fun G k hG hk s hs hks => ?_⟩
  obtain ⟨t, s', hr, ht, hans⟩ := exists_runs (by decide) (h s.toRAM G k hG hk hs.toRAM hks)
  exact ⟨t, s', hr, ht, hans.trans (isEdgeConnected_iff_le hG).symm⟩

end Nagamochi1992
