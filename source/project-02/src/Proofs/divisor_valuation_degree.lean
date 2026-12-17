import Proofs.divisor_valuation_degree_2

noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding.divisor_valuation_degree
open reduced_basis_valuation
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [alg_closed_char_zero_with_transcendental_ext k K] (L : conjecture_bundle_reduced_basis_valuation)
include L

theorem degree_of_algebra_map_eq_zero (c : k) : element_degree_as_nat k (algebraMap k K c) = 0 := by
  by_cases hc : c = 0
  · rw [hc, map_zero, integer_valuation_zero_divisor_valuation_degree]
  · have hf : algebraMap k K c ≠ 0 := (map_ne_zero _).mpr hc
    have h := integer_val_as_sum_neg_valuations L hf ∅ (fun P hP => absurd (L.trivial_on_base k K P c hc) hP)
    rw [Finset.sum_empty] at h
    exact_mod_cast h

theorem degree_add_le_divisor_valuation_degree (f g : K) : element_degree_as_nat k (f + g) ≤ element_degree_as_nat k f + element_degree_as_nat k g := by
  by_cases hf : f = 0
  · simp [hf, integer_valuation_zero_divisor_valuation_degree]
  by_cases hg : g = 0
  · simp [hg, integer_valuation_zero_divisor_valuation_degree]
  by_cases hfg : f + g = 0
  · rw [hfg, integer_valuation_zero_divisor_valuation_degree]; exact Nat.zero_le _
  let s := (reduced_basis_valuation.property_closed_under_division k f).support ∪ (reduced_basis_valuation.property_closed_under_division k g).support ∪
    (reduced_basis_valuation.property_closed_under_division k (f + g)).support
  have hs1 : ∀ P : valuation_subring_data_reduced_basis_valuation k K, P.to_fin_conversion f ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (mem_prime_factors_iff L hf h))
  have pfaffian_as_determinant_of_submatrix : ∀ P : valuation_subring_data_reduced_basis_valuation k K, P.to_fin_conversion g ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (mem_prime_factors_iff L hg h))
  have h_unit_valuation_2 : ∀ P : valuation_subring_data_reduced_basis_valuation k K, P.to_fin_conversion (f + g) ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_right _ (mem_prime_factors_iff L hfg h)
  zify
  rw [integer_val_as_sum_neg_valuations L hfg s h_unit_valuation_2, integer_val_as_sum_neg_valuations L hf s hs1, integer_val_as_sum_neg_valuations L hg s pfaffian_as_determinant_of_submatrix, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun P _ => ?_
  have h := L.multiplicative_to_additive_valuation k K P (min (P.to_fin_conversion f) (P.to_fin_conversion g)) f g (Or.inr (min_le_left _ _))
    (Or.inr (min_le_right _ _))
  rcases h with h | h
  · exact absurd h hfg
  simp only [max_def, min_def] at h ⊢; split_ifs at h ⊢ <;> omega

theorem degree_mul_le_divisor_valuation_degree (f g : K) : element_degree_as_nat k (f * g) ≤ element_degree_as_nat k f + element_degree_as_nat k g := by
  by_cases hf : f = 0
  · simp [hf, integer_valuation_zero_divisor_valuation_degree]
  by_cases hg : g = 0
  · simp [hg, integer_valuation_zero_divisor_valuation_degree]
  have hfg : f * g ≠ 0 := mul_ne_zero hf hg
  let s := (reduced_basis_valuation.property_closed_under_division k f).support ∪ (reduced_basis_valuation.property_closed_under_division k g).support ∪
    (reduced_basis_valuation.property_closed_under_division k (f * g)).support
  have hs1 : ∀ P : valuation_subring_data_reduced_basis_valuation k K, P.to_fin_conversion f ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (mem_prime_factors_iff L hf h))
  have pfaffian_as_determinant_of_submatrix : ∀ P : valuation_subring_data_reduced_basis_valuation k K, P.to_fin_conversion g ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (mem_prime_factors_iff L hg h))
  have h_unit_valuation_2 : ∀ P : valuation_subring_data_reduced_basis_valuation k K, P.to_fin_conversion (f * g) ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_right _ (mem_prime_factors_iff L hfg h)
  zify
  rw [integer_val_as_sum_neg_valuations L hfg s h_unit_valuation_2, integer_val_as_sum_neg_valuations L hf s hs1, integer_val_as_sum_neg_valuations L hg s pfaffian_as_determinant_of_submatrix, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun P _ => ?_
  rw [L.valuation_log_index_multiplicative_height_valuation_decompositio k K P f g hf hg]
  simp only [max_def]; split_ifs <;> omega

theorem degree_inv_eq (f : K) : element_degree_as_nat k f⁻¹ = element_degree_as_nat k f := by
  by_cases hf : f = 0
  · rw [hf, inv_zero]
  let s := (reduced_basis_valuation.property_closed_under_division k f).support
  have hs : ∀ P : valuation_subring_data_reduced_basis_valuation k K, P.to_fin_conversion f ≠ 0 → P ∈ s := fun P h => mem_prime_factors_iff L hf h
  have hs' : ∀ P : valuation_subring_data_reduced_basis_valuation k K, P.to_fin_conversion f⁻¹ ≠ 0 → P ∈ s := fun P h =>
    hs P (by rw [valuation_inv_negates L hf] at h; omega)
  zify
  rw [integer_val_as_sum_neg_valuations L (inv_ne_zero hf) s hs', integer_val_as_sum_neg_valuations L hf s hs, ← sum_max_pos_eq_sum_max_neg L hf s hs]
  exact Finset.sum_congr rfl fun P _ => by rw [valuation_inv_negates L hf, neg_neg]

theorem degree_eq_finrank_for_transcendental (f : K) (hc : ∀ c, f ≠ algebraMap k K c) :
    element_degree_as_nat k f = Module.finrank (IntermediateField.adjoin k {f}) K ∧ 0 < element_degree_as_nat k f := by
  obtain ⟨hfin, h⟩ := L.derivation_negativity_degree k K f hc
  have he : element_degree_as_nat k f = Module.finrank (IntermediateField.adjoin k {f}) K := by
    unfold element_degree_as_nat; rw [h]; simp
  refine ⟨he, ?_⟩
  rw [he]
  exact Module.finrank_pos

theorem bounded_polynomial_count (f : K) (hf : f ≠ 0) : {P : valuation_subring_data_reduced_basis_valuation k K | P.upper_tail_sup 1 f}.Finite ∧
    {P : valuation_subring_data_reduced_basis_valuation k K | P.upper_tail_sup 1 f}.ncard ≤ element_degree_as_nat k f ∧ {P : valuation_subring_data_reduced_basis_valuation k K | ¬P.upper_tail_sup 0 f}.Finite ∧
    {P : valuation_subring_data_reduced_basis_valuation k K | ¬P.upper_tail_sup 0 f}.ncard ≤ element_degree_as_nat k f := by
  let s := (reduced_basis_valuation.property_closed_under_division k f).support
  have hs : ∀ P : valuation_subring_data_reduced_basis_valuation k K, P.to_fin_conversion f ≠ 0 → P ∈ s := fun P h => mem_prime_factors_iff L hf h
  have e1 : {P : valuation_subring_data_reduced_basis_valuation k K | P.upper_tail_sup 1 f} = ↑(s.filter fun P => 1 ≤ P.to_fin_conversion f) := by
    ext P
    simp only [Set.mem_setOf_eq, Finset.coe_filter, valuation_subring_data_reduced_basis_valuation.upper_tail_sup]
    constructor
    · rintro (h | h)
      · exact absurd h hf
      exact ⟨hs P (by omega), h⟩
    · rintro ⟨_, h⟩; exact Or.inr h
  have e2 : {P : valuation_subring_data_reduced_basis_valuation k K | ¬P.upper_tail_sup 0 f} = ↑(s.filter fun P => P.to_fin_conversion f < 0) := by
    ext P
    simp only [Set.mem_setOf_eq, Finset.coe_filter, valuation_subring_data_reduced_basis_valuation.upper_tail_sup, not_or, not_le]
    constructor
    · rintro ⟨_, h⟩; exact ⟨hs P (by omega), h⟩
    · rintro ⟨_, h⟩; exact ⟨hf, h⟩
  have c1 : (((s.filter fun P => 1 ≤ P.to_fin_conversion f).card : ℕ) : ℤ) ≤ element_degree_as_nat k f := by
    rw [integer_val_as_sum_neg_valuations L hf s hs, ← sum_max_pos_eq_sum_max_neg L hf s hs]
    calc (((s.filter fun P => 1 ≤ P.to_fin_conversion f).card : ℕ) : ℤ)
        = ∑ P ∈ s.filter (fun P => 1 ≤ P.to_fin_conversion f), (1 : ℤ) := by simp
      _ ≤ ∑ P ∈ s.filter (fun P => 1 ≤ P.to_fin_conversion f), max 0 (P.to_fin_conversion f) :=
          Finset.sum_le_sum fun P hP => le_max_of_le_right (Finset.mem_filter.mp hP).2
      _ ≤ ∑ P ∈ s, max 0 (P.to_fin_conversion f) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => le_max_left _ _
  have c2 : (((s.filter fun P => P.to_fin_conversion f < 0).card : ℕ) : ℤ) ≤ element_degree_as_nat k f := by
    rw [integer_val_as_sum_neg_valuations L hf s hs]
    calc (((s.filter fun P => P.to_fin_conversion f < 0).card : ℕ) : ℤ)
        = ∑ P ∈ s.filter (fun P => P.to_fin_conversion f < 0), (1 : ℤ) := by simp
      _ ≤ ∑ P ∈ s.filter (fun P => P.to_fin_conversion f < 0), max 0 (-P.to_fin_conversion f) :=
          Finset.sum_le_sum fun P hP => le_max_of_le_right (by
            have := (Finset.mem_filter.mp hP).2; omega)
      _ ≤ ∑ P ∈ s, max 0 (-P.to_fin_conversion f) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => le_max_left _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1]; exact Finset.finite_toSet _
  · rw [e1, Set.ncard_coe_finset]; exact_mod_cast c1
  · rw [e2]; exact Finset.finite_toSet _
  · rw [e2, Set.ncard_coe_finset]; exact_mod_cast c2

theorem numerator_bound_by_degree (f : K) (P : valuation_subring_data_reduced_basis_valuation k K) : (P.to_fin_conversion f).natAbs ≤ element_degree_as_nat k f := by
  by_cases hf : f = 0
  · rw [hf, valuation_alt_zero_maps_to_zero]; simp
  let s := (reduced_basis_valuation.property_closed_under_division k f).support
  have hs : ∀ P : valuation_subring_data_reduced_basis_valuation k K, P.to_fin_conversion f ≠ 0 → P ∈ s := fun P h => mem_prime_factors_iff L hf h
  by_cases h0 : P.to_fin_conversion f = 0
  · rw [h0]; simp
  have hP := hs P h0
  have a1 : max 0 (P.to_fin_conversion f) ≤ (element_degree_as_nat k f : ℤ) := by
    rw [integer_val_as_sum_neg_valuations L hf s hs, ← sum_max_pos_eq_sum_max_neg L hf s hs]
    exact Finset.single_le_sum (f := fun P : valuation_subring_data_reduced_basis_valuation k K => max 0 (P.to_fin_conversion f))
      (fun _ _ => le_max_left _ _) hP
  have a2 : max 0 (-P.to_fin_conversion f) ≤ (element_degree_as_nat k f : ℤ) := by
    rw [integer_val_as_sum_neg_valuations L hf s hs]
    exact Finset.single_le_sum (f := fun P : valuation_subring_data_reduced_basis_valuation k K => max 0 (-P.to_fin_conversion f))
      (fun _ _ => le_max_left _ _) hP
  have a3 := le_max_right 0 (P.to_fin_conversion f)
  have a_le_t_minus_invR_times_J_with_Q := le_max_right 0 (-P.to_fin_conversion f)
  omega

theorem degree_le_iff_integral_bound (f : K) (e : ℕ) :
    element_degree_as_nat k f ≤ e ↔ ∃ E : divisor_data k K, 0 ≤ E ∧ E.degree_2 ≤ e ∧ f ∈ bounded_element_submodule k E := by
  by_cases hf : f = 0
  · subst hf
    refine ⟨fun _ => ⟨0, le_rfl, ?_, Submodule.zero_mem _⟩, fun _ => by
      rw [integer_valuation_zero_divisor_valuation_degree]; exact Nat.zero_le _⟩
    simp [divisor_data.degree_2]
  constructor
  · intro h
    refine ⟨(reduced_basis_valuation.property_closed_under_division k f).mapRange (fun n => max 0 (-n)) (by simp), ?_, ?_, ?_⟩
    · rw [Finsupp.le_def]; intro P; simp
    · have : divisor_data.degree_2 ((reduced_basis_valuation.property_closed_under_division k f).mapRange (fun n => max 0 (-n)) (by simp)) =
          (reduced_basis_valuation.property_closed_under_division k f).derivation_negativity_degree := by
        unfold divisor_data.degree_2 divisor_data.derivation_negativity_degree
        rw [Finsupp.sum_mapRange_index (fun _ => rfl)]
      rw [this, ← integer_valuation_eq_defect]; exact_mod_cast h
    · rw [L.valuation_ring_membership k K]; intro P
      right
      rw [Finsupp.mapRange_apply, valuation_agrees_with L hf]
      simp only [max_def]; split_ifs <;> omega
  · rintro ⟨E, hE, hd, hm⟩
    rw [L.valuation_ring_membership k K] at hm
    have h_k_exists : ∀ P, 0 ≤ E P := fun P => by simpa using Finsupp.le_def.mp hE P
    let s := (reduced_basis_valuation.property_closed_under_division k f).support ∪ E.support
    have hs : ∀ P : valuation_subring_data_reduced_basis_valuation k K, P.to_fin_conversion f ≠ 0 → P ∈ s := fun P h =>
      Finset.mem_union_left _ (mem_prime_factors_iff L hf h)
    have h1 : (element_degree_as_nat k f : ℤ) ≤ E.degree_2 := by
      rw [integer_val_as_sum_neg_valuations L hf s hs, frame_sum_formula E s Finset.subset_union_right]
      refine Finset.sum_le_sum fun P _ => ?_
      rcases hm P with h | h
      · exact absurd h hf
      have := h_k_exists P
      simp only [max_def]; split_ifs <;> omega
    exact_mod_cast h1.trans hd

end bounded_height_framework.algebraic_independence_bounding.divisor_valuation_degree
