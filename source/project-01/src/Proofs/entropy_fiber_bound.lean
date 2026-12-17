module

public import Proofs.energy_constrained_setoid

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.embedding_scheme_construction
variable {ρ κ Ω Ω' : Type} {E : Finset ℝ}

def two_element_finset (E : Finset ℝ) : Finset (bool_or_finset_sum E) := {.inl false, .inl true}

def lift_to_extended_index (E : Finset ℝ) : Finset (bool_or_finset_sum E) := univ.erase (.inl true)

theorem false_in_two_element_finset : .inl false ∈ two_element_finset E := mem_insert_self ..

theorem false_in_complement_finset : .inl false ∈ lift_to_extended_index E := by simp [lift_to_extended_index]

theorem option_none_in_two_element_finset {q : Option (κ × E)} : extract_energy_or_flag q ∈ two_element_finset E ↔ q = none := by cases q <;> simp [extract_energy_or_flag, two_element_finset]

theorem option_nonnone_in_complement_finset {q : Option (κ × E)} : extract_energy_or_flag q ∈ lift_to_extended_index E ↔ q ≠ none := by cases q <;> simp [extract_energy_or_flag, lift_to_extended_index]

private theorem setoid_eq_implies_rel (Y : Setoid Ω) {a b : Ω} (h : a = b) : Y a b := h ▸ Y.refl' a

namespace growth_data_sorting_network_permutation_bounds
variable (C : growth_data_sorting_network_permutation_bounds ρ κ E) [Fintype ρ] [Fintype κ] [Fintype Ω] [Fintype Ω'] [Nonempty Ω] [Nonempty Ω']
  {R : setoid_family_abbrev κ E Ω} {R' : setoid_family_abbrev κ E Ω'} {m : ℕ} (τ : Fin m → Ω → Ω')
  (hτ : ∀ c q a b, R' q (τ c a) (τ c b) ↔ R q a b) (ht : ∀ a b, R none a b → a = b)
  (ht' : ∀ a b, R' none a b → a = b)

include hτ ht' in
open Classical in
theorem entropy_bound_lower_card {lo : ℕ} (h0 : 0 < lo) (hlo : ∀ x, lo ≤ #{c | ∃ ω, τ c ω = x}) (β : κ → ℝ) :
    (C.evaluated_function R' fun i => β i + C.φ.g (two_element_finset E) * Real.log lo) ≤ C.evaluated_function R fun i => β i + C.φ.g univ * Real.log m := by
  have hnum (x : Ω') : Nonempty (Fin lo ↪ {c // ∃ ω, τ c ω = x}) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, Fintype.card_subtype]; exact hlo x)
  let num (x : Ω') := (hnum x).some
  choose pre hpre using fun x h => (num x h).2
  have : Nonempty (Fin lo) := ⟨⟨0, h0⟩⟩
  have : Nonempty (Fin m) := ⟨num (Classical.arbitrary _) ⟨0, h0⟩⟩
  have key (q : Option (κ × E)) (a b : Ω' × Fin lo) (hc : (num a.1 a.2).1 = (num b.1 b.2).1)
      (h : R q (pre a.1 a.2) (pre b.1 b.2)) : product_setoid_with_energy_constraint R' (two_element_finset E) (Fin lo) q a b := by
    have h1 : R' q a.1 b.1 := by
      rw [← hpre a.1 a.2, ← hpre b.1 b.2, ← hc]
      exact (hτ ..).2 h
    refine ⟨h1, fun hq => ?_⟩
    obtain rfl := option_none_in_two_element_finset.1 hq
    obtain ⟨x, h⟩ := a
    obtain ⟨x', h'⟩ := b
    obtain rfl : x = x' := ht' _ _ h1
    exact (num x).injective (Subtype.ext hc)
  have h := C.relation_val_monotone_embedding (R' := product_setoid_with_energy_constraint R' (two_element_finset E) (Fin lo)) (R := product_setoid_with_energy_constraint R univ (Fin m))
    (fun a => (pre a.1 a.2, (num a.1 a.2).1)) (fun a b hab => ?_) (fun q a b h => key q a b (h.2 (mem_univ _)) h.1) β
  · simpa only [C.relation_val_finite_modification _ false_in_two_element_finset, C.relation_val_finite_modification _ (mem_univ _), Fintype.card_fin] using h
  · have h := key none a b (Prod.ext_iff.1 hab).2 (setoid_eq_implies_rel _ (Prod.ext_iff.1 hab).1)
    exact Prod.ext (ht' _ _ h.1) (h.2 (option_none_in_two_element_finset.2 rfl))

include hτ ht ht' in
open Classical in
theorem entropy_bound_upper_card [Nonempty (Fin m)] {hi : ℕ} (hhi : ∀ x, #{c | ∃ ω, τ c ω = x} ≤ hi) (β : κ → ℝ) :
    (C.evaluated_function R fun i => β i + C.φ.g (two_element_finset E) * Real.log m) ≤
      C.evaluated_function R' fun i => β i + C.φ.g (lift_to_extended_index E) * Real.log m + C.φ.g (two_element_finset E) * Real.log hi := by
  have hnum (x : Ω') : Nonempty ({c // ∃ ω, τ c ω = x} ↪ Fin hi) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, Fintype.card_subtype]; exact hhi x)
  let num (x : Ω') := (hnum x).some
  have hinj {x x' : Ω'} (h : x = x') {c c'} (hc : num x c = num x' c') : c.1 = c'.1 := by
    subst h
    exact congrArg Subtype.val ((num x).injective hc)
  have : Nonempty (Fin hi) := ⟨num _ ⟨Classical.arbitrary _, Classical.arbitrary _, rfl⟩⟩
  have h := C.relation_val_monotone_embedding (R' := product_setoid_with_energy_constraint R (two_element_finset E) (Fin m)) (R := product_setoid_with_energy_constraint (product_setoid_with_energy_constraint R' (two_element_finset E) (Fin hi)) (lift_to_extended_index E) (Fin m))
    (fun a => ((τ a.2 a.1, num _ ⟨a.2, a.1, rfl⟩), a.2)) (fun a b hab => ?_) (fun q a b h => ?_) β
  · simpa only [C.relation_val_finite_modification _ false_in_two_element_finset, C.relation_val_finite_modification _ false_in_complement_finset, Fintype.card_fin] using h
  · have hc : a.2 = b.2 := (Prod.ext_iff.1 hab).2
    have hx : τ a.2 a.1 = τ a.2 b.1 := (congrArg (fun p => p.1.1) hab).trans (by rw [hc])
    exact Prod.ext (ht _ _ ((hτ ..).1 (setoid_eq_implies_rel _ hx))) hc
  · obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have hc : a.2 = b.2 := by
      by_cases hq : q = none
      · subst hq
        exact hinj (ht' _ _ h1) (h2 (option_none_in_two_element_finset.2 rfl))
      · exact h3 (option_nonnone_in_complement_finset.2 hq)
    exact ⟨(hτ a.2 ..).1 (by simpa only [← hc] using h1), fun _ => hc⟩

end growth_data_sorting_network_permutation_bounds
end entropy_decomposition_determinant.indexed_norm_entropy_fiber.embedding_scheme_construction
