import Proofs.valuation_finiteness

noncomputable section

namespace bounded_height_framework.valuation_dichotomy_main.Field

open NumberField IsDedekindDomain valuation_derivation_core
open Classical Height Module

namespace valuation_power_bounds

theorem power_bound_in_value_group (u : WithZero (Multiplicative ℤ)) (hu0 : u ≠ 0) (hu1 : u ≤ 1) (n : ℕ) (hn : 7 ≤ n) :
    (u ^ n = 1 ∨ u ^ n ≤ WithZero.exp (-7 : ℤ)) ∧ (u ^ n = WithZero.exp (-8 : ℤ) → n = 8) := by
  obtain ⟨a, rfl⟩ : ∃ a : ℤ, u = WithZero.exp a := ⟨WithZero.log u, (WithZero.exp_log hu0).symm⟩
  have ha : a ≤ 0 := by
    rw [← WithZero.exp_zero] at hu1
    exact WithZero.exp_le_exp.mp hu1
  have hn' : (7 : ℤ) ≤ n := by exact_mod_cast hn
  rw [← WithZero.exp_nsmul]
  refine ⟨?_, fun h => ?_⟩
  · rcases eq_or_lt_of_le ha with h0 | h0
    · left
      simp [h0]
    · right
      rw [WithZero.exp_le_exp, nsmul_eq_mul]
      nlinarith
  · rw [WithZero.exp_inj, nsmul_eq_mul] at h
    have h1 : -1 ≤ a := by nlinarith
    have h2 : a ≠ 0 := by
      rintro rfl
      simp at h
    have h3 : a = -1 := by omega
    subst h3
    omega

theorem count_scaled {F : Type} [Field F] [NumberField F] (P : HeightOneSpectrum (𝓞 F) → Prop)
    (T : Set (HeightOneSpectrum (𝓞 F))) (hT : T.Finite) (h : ∀ v, P v → v ∈ T) :
    fiber_card P ≤ ∑ v ∈ hT.toFinset, Real.log (Ideal.absNorm v.asIdeal) := by
  have hsub : {v | P v} ⊆ T := h
  calc fiber_card P = ∑ᶠ (v) (_ : v ∈ {v | P v}), Real.log (Ideal.absNorm v.asIdeal) := rfl
    _ = ∑ v ∈ (hT.subset hsub).toFinset, Real.log (Ideal.absNorm v.asIdeal) :=
        finsum_mem_eq_finite_toFinset_sum _ _
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (Set.Finite.toFinset_subset_toFinset.mpr hsub) fun _ _ _ => Real.log_natCast_nonneg _

theorem valuation_eq_one_if_unit {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (c : F)
    (hc : c ≠ 0) (h1 : ¬ 1 < v.valuation F c) (h2 : ¬ 1 < v.valuation F c⁻¹) :
    v.valuation F c = 1 := by
  have hc' : v.valuation F c ≠ 0 := (Valuation.ne_zero_iff _).mpr hc
  rw [map_inv₀, not_lt, inv_le_one₀ (zero_lt_iff.mpr hc')] at h2
  exact le_antisymm (not_lt.mp h1) h2

theorem valuation_ratio_simplification {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (c x : Fin 4 → F) (n : Fin 4 → ℕ) (hc : ∀ i, v.valuation F (c i) = 1) (i : Fin 4) :
    v.valuation F (c i * x i ^ n i / (c 0 * x 0 ^ n 0)) =
      v.valuation F (x i) ^ n i * (v.valuation F (x 0) ^ n 0)⁻¹ := by
  rw [map_div₀, map_mul, map_mul, map_pow, map_pow, hc, hc, one_mul, one_mul, div_eq_mul_inv]

end valuation_power_bounds

theorem valuation_power_bounds : implies_main_finiteness_field_height_bounds_2 := by
  intro e C G G' A hW hO F _ _ S c hS
  classical
  set T : Set (HeightOneSpectrum (𝓞 F)) := S ∪ ⋃ i, (HeightOneSpectrum.Support (𝓞 F) (c i) ∪
    HeightOneSpectrum.Support (𝓞 F) (c i)⁻¹) with hT
  have h_support_finite_2 : T.Finite := hS.union (Set.finite_iUnion fun i =>
    (HeightOneSpectrum.Support.finite _ _).union (HeightOneSpectrum.Support.finite _ _))
  set inclusion_maps_integral_closure_into_val_ideal : ℝ := ∑ v ∈ h_support_finite_2.toFinset, Real.log (Ideal.absNorm v.asIdeal) with bdd_above_witness
  set B : ℝ := ((2 * bounded_height_framework.valuation_dichotomy_main.equal_sums_powers_main.quadratic_growth_bound_diophantine_approximation_framework_3 ((e 3 + 3) ^ 3) : ℕ) : ℝ) * inclusion_maps_integral_closure_into_val_ideal +
    (bound (C 3 (finrank ℚ F)) ((e 3 + 3) ^ 3) (finrank ℚ F) G G' A : ℝ) *
      (1 + Real.log |(discr F : ℝ)|) with hB
  refine Set.Finite.subset ((Set.finite_iUnion fun i => hO F T i h_support_finite_2).union
    (Set.Finite.pi (t := fun _ : Fin 4 => {y : F | logHeight₁ y ≤ B})
      fun _ => NumberField.finite_setOfPred_logHeight₁_le F B)) ?_
  rintro s ⟨log_height_div, x, n, ⟨choice_triple_product_bound_choice_cardinality_bounds_2, h_card⟩, hsx, hprim⟩
  have hd : c 0 * x 0 ^ n 0 ≠ 0 := by
    intro h
    apply log_height_div.2.1 0
    rw [(hsx 0).2, h, div_zero]
  have hs0 : s 0 = 1 := by rw [(hsx 0).2, div_self hd]
  have hcx : ∀ i, c i ≠ 0 ∧ x i ≠ 0 := by
    intro i
    have hni : n i ≠ 0 := by have := (hsx i).1; omega
    constructor
    · intro h
      apply log_height_div.2.1 i
      rw [(hsx i).2, h, zero_mul, zero_div]
    · intro h
      apply log_height_div.2.1 i
      rw [(hsx i).2, h, zero_pow hni, mul_zero, zero_div]
  have hloc : ∀ v ∉ T, (∀ i, v.valuation F (s i) =
      v.valuation F (x i) ^ n i * (v.valuation F (x 0) ^ n 0)⁻¹) ∧
      (∀ i, v.valuation F (x i) ≠ 0 ∧ v.valuation F (x i) ≤ 1) ∧
      (∃ k, v.valuation F (x k) ^ n k = 1) ∧ v.valuation F (x 0) ^ n 0 ≠ 0 := by
    intro v boolean_component_weight
    have h_mem_set : v ∉ S := fun h => boolean_component_weight (Or.inl h)
    have hc1 : ∀ i, v.valuation F (c i) = 1 := by
      intro i
      refine valuation_power_bounds.valuation_eq_one_if_unit v (c i) (hcx i).1 (fun h => boolean_component_weight ?_) (fun h => boolean_component_weight ?_)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨i, Or.inl h⟩)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨i, Or.inr h⟩)
    have hsup := hprim v h_mem_set
    have hx1 : ∀ i, v.valuation F (x i) ≤ 1 := by
      intro i
      rw [← hsup]
      exact Finset.le_sup (f := fun i => v.valuation F (x i)) (Finset.mem_univ i)
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => v.valuation F (x i))
    refine ⟨fun i => by rw [(hsx i).2]; exact valuation_power_bounds.valuation_ratio_simplification v c x n hc1 i,
      fun i => ⟨(Valuation.ne_zero_iff _).mpr (hcx i).2, hx1 i⟩, ⟨k, ?_⟩,
      pow_ne_zero _ ((Valuation.ne_zero_iff _).mpr (hcx 0).2)⟩
    have from_membership : v.valuation F (x k) = 1 := hk.symm.trans hsup
    rw [from_membership, one_pow]
  have h_weighted_integral_zero : four_point_valuation_sum s ≤ inclusion_maps_integral_closure_into_val_ideal := by
    unfold four_point_valuation_sum
    apply valuation_power_bounds.count_scaled _ T h_support_finite_2
    intro v boolean_component_weight
    by_contra h_intro_28
    obtain ⟨complex_sign_to_zmod2, hu, ⟨k, hk⟩, hD⟩ := hloc v h_intro_28
    obtain ⟨i, j, hmax, hlt, hgt⟩ := boolean_component_weight
    have d_is_integral : (v.valuation F (x 0) ^ n 0)⁻¹ ≠ 0 := inv_ne_zero hD
    have uj_nonzero : v.valuation F (x j) ^ n j = 1 := by
      refine le_antisymm (pow_le_one₀ zero_le (hu j).2) ?_
      have := mul_le_mul_left (hmax k) (v.valuation F (x 0) ^ n 0)
      rw [complex_sign_to_zmod2 k, complex_sign_to_zmod2 j, inv_mul_cancel_right₀ hD, inv_mul_cancel_right₀ hD, hk] at this
      exact this
    have hq : v.valuation F (s i / s j) = v.valuation F (x i) ^ n i := by
      rw [map_div₀, complex_sign_to_zmod2 i, complex_sign_to_zmod2 j, uj_nonzero, one_mul, mul_div_assoc, div_self d_is_integral, mul_one]
    rw [hq] at hlt hgt
    rcases (valuation_power_bounds.power_bound_in_value_group _ (hu i).1 (hu i).2 (n i) (hsx i).1).1 with h | h
    · exact absurd h (ne_of_lt hlt)
    · exact absurd h (not_le.mpr hgt)
  have h_result_4 : ∀ v ∉ T, v.valuation F (s choice_triple_product_bound_choice_cardinality_bounds_2) ≠
      WithZero.exp (-8 : ℤ) * Finset.univ.sup fun j => v.valuation F (s j) := by
    intro v boolean_component_weight
    obtain ⟨complex_sign_to_zmod2, hx, ⟨k, hk⟩, hD⟩ := hloc v boolean_component_weight
    have hsup : (Finset.univ.sup fun j => v.valuation F (s j)) =
        (v.valuation F (x 0) ^ n 0)⁻¹ := by
      refine le_antisymm (Finset.sup_le fun j _ => ?_) ?_
      · rw [complex_sign_to_zmod2 j]
        calc _ ≤ 1 * (v.valuation F (x 0) ^ n 0)⁻¹ :=
              mul_le_mul_left (pow_le_one₀ zero_le (hx j).2) _
          _ = _ := one_mul _
      · calc (v.valuation F (x 0) ^ n 0)⁻¹ = v.valuation F (s k) := by rw [complex_sign_to_zmod2 k, hk, one_mul]
          _ ≤ _ := Finset.le_sup (f := fun j => v.valuation F (s j)) (Finset.mem_univ k)
    rw [hsup, complex_sign_to_zmod2 choice_triple_product_bound_choice_cardinality_bounds_2]
    intro h
    exact h_card ((valuation_power_bounds.power_bound_in_value_group _ (hx choice_triple_product_bound_choice_cardinality_bounds_2).1 (hx choice_triple_product_bound_choice_cardinality_bounds_2).2 _ (hsx choice_triple_product_bound_choice_cardinality_bounds_2).1).2
      (mul_right_cancel₀ (inv_ne_zero hD) h))
  rcases hW F s log_height_div with hY | hY
  · exact Or.inl (Set.mem_iUnion.mpr ⟨choice_triple_product_bound_choice_cardinality_bounds_2, hs0, log_height_div, hY, h_result_4⟩)
  · have hlh : logHeight s ≤ B := hY.trans (by rw [hB]; gcongr)
    refine Or.inr (Set.mem_univ_pi.mpr fun j => ?_)
    show logHeight₁ (s j) ≤ B
    refine le_trans ?_ hlh
    have discrete_gaussian_lattice : ![s j, 1] = s ∘ ![j, 0] := by
      funext k
      fin_cases k <;> simp [hs0]
    rw [logHeight₁_eq_logHeight, discrete_gaussian_lattice]
    exact logHeight_comp_le _ _

end bounded_height_framework.valuation_dichotomy_main.Field
