module

public import Proofs.energy_setoid_product

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.embedding_scheme_construction
variable {ρ κ Ω Ω' : Type} {E : Finset ℝ}

def two_element_finset (E : Finset ℝ) : Finset (bool_or_finset_sum E) := {.inl false, .inl true}

def lift_to_extended_index (E : Finset ℝ) : Finset (bool_or_finset_sum E) := univ.erase (.inl true)

theorem inl_false_in_step_eventually_const : .inl false ∈ two_element_finset E := by simp [two_element_finset]

theorem false_in_complement_finset : .inl false ∈ lift_to_extended_index E := by simp [lift_to_extended_index]

theorem pred_iff_eq_none {q : Option (κ × E)} : extract_energy_or_flag q ∈ two_element_finset E ↔ q = none := by
  cases q <;> simp [two_element_finset, extract_energy_or_flag]

theorem pred_iff_neq_none {q : Option (κ × E)} : extract_energy_or_flag q ∈ lift_to_extended_index E ↔ q ≠ none := by
  cases q <;> simp [lift_to_extended_index, extract_energy_or_flag]

namespace growth_data_sorting_network_permutation_bounds
variable (C : growth_data_sorting_network_permutation_bounds ρ κ E) [Fintype ρ] [Fintype κ] [Fintype Ω] [Fintype Ω'] [Nonempty Ω] [Nonempty Ω']
  {R : setoid_family_abbrev κ E Ω} {R' : setoid_family_abbrev κ E Ω'} {m : ℕ} (τ : Fin m → Ω → Ω')
  (hτ : ∀ c q a b, R' q (τ c a) (τ c b) ↔ R q a b) (ht : ∀ a b, R none a b → a = b)
  (ht' : ∀ a b, R' none a b → a = b)

include hτ ht' in
open Classical in
theorem entropy_lower_bound_relation_covering_entropy {lo : ℕ} (h0 : 0 < lo) (hlo : ∀ x, lo ≤ #{c | ∃ ω, τ c ω = x}) (β : κ → ℝ) :
    (C.evaluated_function R' fun i => β i + C.φ.g (two_element_finset E) * Real.log lo) ≤
      C.evaluated_function R fun i => β i + C.φ.g univ * Real.log m := by
  obtain ⟨c₀, -⟩ := card_pos.1 (h0.trans_le (hlo (Classical.arbitrary Ω')))
  have : Nonempty (Fin m) := ⟨c₀⟩
  have : Nonempty (Fin lo) := ⟨⟨0, h0⟩⟩
  have num x : Fin lo ↪ {c // ∃ ω, τ c ω = x} :=
    (Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_subtype] using hlo x)).some
  choose f hf using fun x k => (num x k).2
  let e (a : Ω' × Fin lo) : Ω × Fin m := (f a.1 a.2, num a.1 a.2)
  have key q a b (h : product_setoid_with_energy_constraint R univ (Fin m) q (e a) (e b)) : product_setoid_with_energy_constraint R' (two_element_finset E) (Fin lo) q a b := by
    obtain ⟨x, k⟩ := a
    obtain ⟨y, l⟩ := b
    obtain ⟨hR, hc'⟩ := product_setoid_iff.1 h
    have hc : ((num x k : _) : Fin m) = num y l := hc' (mem_univ _)
    have h1 := (hτ (num x k) q (f x k) (f y l)).2 hR
    rw [hf, hc, hf] at h1
    refine ⟨h1, fun hq => ?_⟩
    obtain rfl := pred_iff_eq_none.1 hq
    obtain rfl := ht' _ _ h1
    exact (num x).injective (Subtype.ext hc)
  have inj : Function.Injective e := fun a b h => by
    obtain ⟨h1, h2⟩ := key none a b (by rw [h])
    exact Prod.ext (ht' _ _ h1) (h2 (pred_iff_eq_none.2 rfl))
  have h := C.potential_decreases_under_injection e inj key β
  rwa [C.potential_product_formula _ inl_false_in_step_eventually_const, C.potential_product_formula _ (mem_univ _), Fintype.card_fin, Fintype.card_fin] at h

include hτ ht ht' in
open Classical in
theorem entropy_upper_bound_relation_covering_entropy [Nonempty (Fin m)] {hi : ℕ} (hhi : ∀ x, #{c | ∃ ω, τ c ω = x} ≤ hi) (β : κ → ℝ) :
    (C.evaluated_function R fun i => β i + C.φ.g (two_element_finset E) * Real.log m) ≤
      C.evaluated_function R' fun i => β i + C.φ.g (lift_to_extended_index E) * Real.log m + C.φ.g (two_element_finset E) * Real.log hi := by
  obtain ⟨c₀⟩ := ‹Nonempty (Fin m)›
  obtain ⟨omega_singleton⟩ := ‹Nonempty Ω›
  have : Nonempty (Fin hi) :=
    ⟨⟨0, (card_pos.2 ⟨c₀, mem_filter.2 ⟨mem_univ _, omega_singleton, rfl⟩⟩).trans_le (hhi _)⟩⟩
  have num x : {c // ∃ ω, τ c ω = x} ↪ Fin hi :=
    (Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_subtype] using hhi x)).some
  have hnum x y (s : {c // ∃ ω, τ c ω = x}) (t : {c // ∃ ω, τ c ω = y}) (hxy : x = y)
      (h : num x s = num y t) : s.1 = t.1 := by
    subst hxy
    rw [(num x).injective h]
  let e (a : Ω × Fin m) : (Ω' × Fin hi) × Fin m := ((τ a.2 a.1, num _ ⟨a.2, a.1, rfl⟩), a.2)
  have key q a b (h : product_setoid_with_energy_constraint (product_setoid_with_energy_constraint R' (two_element_finset E) (Fin hi)) (lift_to_extended_index E) (Fin m) q (e a) (e b)) :
      product_setoid_with_energy_constraint R (two_element_finset E) (Fin m) q a b := by
    obtain ⟨ω, c⟩ := a
    obtain ⟨ω', c'⟩ := b
    obtain ⟨h12, h3⟩ := product_setoid_iff.1 h
    obtain ⟨h1, h2⟩ := product_setoid_iff.1 h12
    obtain rfl : c = c' := by
      by_cases hq : q = none
      · subst hq
        exact hnum _ _ ⟨c, ω, rfl⟩ ⟨c', ω', rfl⟩ (ht' _ _ h1) (h2 (pred_iff_eq_none.2 rfl))
      · exact h3 (pred_iff_neq_none.2 hq)
    exact ⟨(hτ c q ω ω').1 h1, fun _ => rfl⟩
  have inj : Function.Injective e := fun a b h => by
    obtain ⟨h1, h2⟩ := key none a b (by rw [h])
    exact Prod.ext (ht _ _ h1) (h2 (pred_iff_eq_none.2 rfl))
  have h := C.potential_decreases_under_injection e inj key β
  rwa [C.potential_product_formula _ inl_false_in_step_eventually_const, C.potential_product_formula _ false_in_complement_finset, C.potential_product_formula _ inl_false_in_step_eventually_const, Fintype.card_fin,
    Fintype.card_fin] at h

end growth_data_sorting_network_permutation_bounds
end entropy_decomposition_determinant.indexed_norm_entropy_fiber.embedding_scheme_construction
