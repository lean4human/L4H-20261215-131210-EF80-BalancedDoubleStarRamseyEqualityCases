-- trureturing-ref: f756fd7a6fd9869b09ad875b9114a42b6a8d663d
import Target
import D5.S3.Combinatorics.Graph.BalancedDoubleStars.Problem91
import D5.S3.Combinatorics.Graph.BalancedDoubleStars.RamseyLimit


open SimpleGraph
open D5.S3.Combinatorics.Graph.BalancedDoubleStars

private theorem ef80_copy_iff (a : ℕ) {n : ℕ}
    (χ : TopEdgeLabeling (Fin n) (Fin 3)) :
    KhamsehSafareh91EqualityHasCopy a χ ↔ HasCopy a χ := by
  have hgraph : khamsehSafareh91EqualityDoubleStar a = doubleStar a := by
    ext u v
    rcases u with (u | (u | u)) <;> rcases v with (v | (v | v)) <;> rfl
  simp only [KhamsehSafareh91EqualityHasCopy, HasCopy, hgraph]

private theorem ef80_ramsey_eq (a : ℕ) :
    khamsehSafareh91EqualityRamsey a = ramsey a := by
  let orders : Set ℕ :=
    {n | ∀ χ : TopEdgeLabeling (Fin n) (Fin 3), KhamsehSafareh91EqualityHasCopy a χ}
  change sInf orders = ramsey a
  have hforces (n : ℕ) : ramsey a ≤ n ↔ n ∈ orders := by
    change ramsey a ≤ n ↔
      ∀ χ : TopEdgeLabeling (Fin n) (Fin 3), KhamsehSafareh91EqualityHasCopy a χ
    have h := ramsey_le_iff_forces (a := a) (n := n)
    exact ⟨fun hle χ => (ef80_copy_iff a χ).2 (h.1 hle χ),
      fun hall => h.2 (fun χ => (ef80_copy_iff a χ).1 (hall χ))⟩
  have hmem : ramsey a ∈ orders := (hforces (ramsey a)).1 le_rfl
  have hbounded : BddBelow orders := ⟨0, fun n _ => Nat.zero_le n⟩
  exact le_antisymm (csInf_le hbounded hmem)
    (le_csInf ⟨ramsey a, hmem⟩ (fun n hn => (hforces n).2 hn))

private theorem ef80_copy_iff_spanning {a : ℕ} (χ : Coloring a) :
    HasCopy a χ ↔ HasSpanningCopy χ := by
  constructor
  · rintro ⟨c, f, hf⟩
    have hcard : Fintype.card (DoubleStarVertices a) = Fintype.card (Fin (2 * a + 2)) := by
      simp [DoubleStarVertices, two_mul, Nat.add_comm]
    have hbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card (f : DoubleStarVertices a → _)).2
        ⟨f.injective, hcard⟩
    let e := Equiv.ofBijective f hbij
    refine ⟨c, e, ?_⟩
    change (doubleStar a).map f ≤ (χ.labelGraph c)ᶜ
    exact hf
  · rintro ⟨c, e, he⟩
    exact ⟨c, e.toEmbedding, he⟩

/-- Lean4Human EF80. Khamseh–Safareh, Problem 9.1, second sentence. -/
theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro a ha
  have hmin : 2 ≤ a := by
    rcases ha with h | h <;> omega
  have hforces := ramsey_le_iff_forces (a := a) (n := 2 * a + 2)
  have hspanning : ramsey a = 2 * a + 2 ↔ ∀ χ : Coloring a, HasSpanningCopy χ := by
    constructor
    · intro heq χ
      exact (ef80_copy_iff_spanning χ).1 (hforces.1 heq.le χ)
    · intro hall
      exact le_antisymm
        (hforces.2 (fun χ => (ef80_copy_iff_spanning χ).2 (hall χ)))
        (spanning_order_le_ramsey a)
  rw [ef80_ramsey_eq, hspanning]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hall
    have hsmall : a < 6 := by
      apply Nat.lt_of_not_ge
      intro hlarge
      obtain ⟨χ, hχ⟩ := exists_no_spanning_copy a hlarge
      exact hχ (hall χ)
    omega
  · intro h χ
    by_contra hχ
    have havoid : a ∈ Problem91.avoidingLeafCounts := ⟨by omega, χ, hχ⟩
    have hlarge : 6 ≤ a := Problem91.result.2 havoid
    omega

