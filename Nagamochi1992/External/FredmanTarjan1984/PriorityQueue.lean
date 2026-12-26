module

public import AlgorithmAnalysis.RAM.HollowHeap

/-! # A priority queue with constant amortized time for the increase of a key

M. L. Fredman and R. E. Tarjan, *Fibonacci heaps and their uses in improved network optimization
algorithms*, J. ACM 34 (1987) 596–615 (FOCS 1984), Theorem 1: a heap can be maintained so that the
insertion of an item, the search for a best item and the improvement of a key take `O(1)` amortized
time, and the deletion of a best item takes `O(log n)` amortized time.

The programs `heapInit`, `heapInsert`, `heapIncrease` and `heapDeleteMax` implement another
structure, the hollow heaps of T. D. Hansen, H. Kaplan, R. E. Tarjan and U. Zwick, *Hollow heaps*,
ACM Trans. Algorithms 13 (2017), 42:1–42:27, in the version with several roots. As in that version,
the logarithm in the time of a deletion is that of the number of nodes created, which counts the
increases of keys besides the insertions; for the bound of CAPFOREST this makes no difference. The
search for a best item is part of the deletion: no pointer to it is kept between the operations.

The amortized analysis is a variant of theirs. The potential counts the roots, the hollow nodes and
the children of the hollow nodes. An increase of a key makes one hollow node, which keeps at most
two children. A deletion destroys the hollow roots and links the others until their ranks are
distinct. The ranks are at most logarithmic by a counting argument: every node of rank `r + 1` or
`r + 2` has a child of rank `r`, so that at least twice as many nodes have the rank `r` as have the
rank `r + 2`. -/

@[expose] public section

namespace Nagamochi1992.External.FredmanTarjan1984

open AlgorithmAnalysis RAM RAM.HollowHeap

/-- A heap without items is made in time `O(B)`, for `B = N + M`. -/
theorem heapInit_spec : ∃ C : ℕ, ∀ (s : RAM.Memory) (κ : ℕ → ℝ),
    Within heapInit s (C * (s.nat "N" + s.nat "M" + 1)) fun s' =>
      IsHeap (s.nat "N" + s.nat "M") s' ∅ κ 0 ∧ s'.nat "size" = 0 :=
  ⟨_, HollowHeap.heapInit_spec⟩

/-- **[3, Theorem 1]** (`heap:insert`). INSERT takes constant amortized time. -/
theorem heapInsert_spec : ∃ C : ℕ, ∀ {B Φ : ℕ} {s : RAM.Memory} {X : Set ℕ} {κ : ℕ → ℝ},
    IsHeap B s X κ Φ → s.nat "y" ∉ X → s.nat "size" < B →
      Within heapInsert s C fun s' => IsHeap B s' (insert (s.nat "y") X)
        (Function.update κ (s.nat "y") (s.realArray "r" (s.nat "y"))) (Φ + C) ∧
          s'.nat "size" = s.nat "size" + 1 :=
  ⟨_, HollowHeap.heapInsert_spec⟩

/-- **[3, Theorem 1]** (`heap:increase`). INCREASE takes constant amortized time. -/
theorem heapIncrease_spec : ∃ C : ℕ, ∀ {B Φ : ℕ} {s : RAM.Memory} {X : Set ℕ} {κ : ℕ → ℝ},
    IsHeap B s X κ Φ → s.nat "y" ∈ X → κ (s.nat "y") ≤ s.realArray "r" (s.nat "y") →
      s.nat "size" < B →
      Within heapIncrease s C fun s' => IsHeap B s' X
        (Function.update κ (s.nat "y") (s.realArray "r" (s.nat "y"))) (Φ + C) ∧
          s'.nat "size" = s.nat "size" + 1 :=
  ⟨_, HollowHeap.heapIncrease_spec⟩

/-- **[3, Theorem 1]** (`heap:delete-max`). FINDMAX followed by DELETEMAX takes logarithmic
amortized time. -/
theorem heapDeleteMax_spec : ∃ C : ℕ, ∀ {B Φ k : ℕ} {s : RAM.Memory} {X : Set ℕ} {κ : ℕ → ℝ},
    IsHeap B s X κ Φ → X.Nonempty → Φ + C * (Nat.log 2 B + 1) ≤ k →
      wp heapDeleteMax (fun s' k' => ∃ Φ', IsHeap B s' (X \ {s'.nat "x"}) κ Φ' ∧
        s'.nat "x" ∈ X ∧ (∀ y ∈ X, κ y ≤ κ (s'.nat "x")) ∧ s'.nat "size" = s.nat "size" ∧
          k + Φ' ≤ k' + Φ + C * (Nat.log 2 B + 1)) s k :=
  ⟨_, HollowHeap.heapDeleteMax_spec⟩

end Nagamochi1992.External.FredmanTarjan1984
