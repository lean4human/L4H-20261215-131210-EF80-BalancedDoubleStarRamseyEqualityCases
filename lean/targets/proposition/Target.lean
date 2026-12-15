import Mathlib

open SimpleGraph

abbrev KhamsehSafareh91EqualityVertices (a : ℕ) := Bool ⊕ (Fin a ⊕ Fin a)

/-- The centre edge and the pendant edges at each of its endpoints. -/
def khamsehSafareh91EqualityDoubleStar (a : ℕ) :
    SimpleGraph (KhamsehSafareh91EqualityVertices a) where
  Adj u v :=
    match u, v with
    | .inl b, .inl d => b ≠ d
    | .inl b, .inr (.inl _) | .inr (.inl _), .inl b => b = false
    | .inl b, .inr (.inr _) | .inr (.inr _), .inl b => b = true
    | .inr _, .inr _ => False
  symm := ⟨by
    intro u v
    rcases u with (u | (u | u)) <;> rcases v with (v | (v | v))
    all_goals first | exact Ne.symm | exact id⟩
  loopless := ⟨by rintro (b | (i | i)) <;> simp⟩

/-- An ordinary subgraph copy whose tree edges omit a colour. -/
def KhamsehSafareh91EqualityHasCopy (a : ℕ) {n : ℕ}
    (χ : TopEdgeLabeling (Fin n) (Fin 3)) : Prop :=
  ∃ (c : Fin 3) (f : KhamsehSafareh91EqualityVertices a ↪ Fin n),
    (khamsehSafareh91EqualityDoubleStar a).map f ≤ (χ.labelGraph c)ᶜ

/-- The least host order at which every three-edge-colouring forces a copy. -/
noncomputable def khamsehSafareh91EqualityRamsey (a : ℕ) : ℕ :=
  sInf {n : ℕ | ∀ χ : TopEdgeLabeling (Fin n) (Fin 3), KhamsehSafareh91EqualityHasCopy a χ}

/-- Khamseh–Safareh, Problem 9.1, second sentence. -/
def wishpool_target_prop : Prop :=
  ∀ a : ℕ, ((2 ≤ a ∧ a ≤ 9) ∨ (11 ≤ a ∧ a ≤ 27 ∧ a ≠ 15)) →
    (khamsehSafareh91EqualityRamsey a = 2 * a + 2 ↔
      a ∈ ({2, 3, 4, 5} : Finset ℕ))
