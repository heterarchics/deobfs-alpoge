import Proofs.irreducibility_framework
import Proofs.height_reduction_main

set_option autoImplicit false
noncomputable section
namespace ideal_saturation_main_theorems
open MvPolynomial NumberField Module
open derivation_frame_existence (bounded_growth_embeddings size_bound_class)
open derivation_frame_existence.approximation_valuation_bounds (polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds)

theorem opaque_four_hypothesis_chain_to_conclusion : auxiliary_data_spectral_sl2_analytic → denominator_clearing_with_matrix → matrix_reduction_with_bounded_multiplier → height_bound_after_matrix_transformation → galois_character_descend := by
  intro o rel_iff_char_equiv log2_color_count ms s N n d a b r ha hb
  have lower_half_digit := o.matrix_substitution_polynomial
  obtain ⟨c₁, h1⟩ := log2_color_count N r
  refine ⟨c₁, fun c₀ => ?_⟩
  obtain ⟨c₂, h2⟩ := ms s N n d a b c₀ ha
  obtain ⟨c₃, h3⟩ := rel_iff_char_equiv s N n d a b r hb
  obtain ⟨c₄, h4⟩ := o.growth_implies_bound.2 s N d
  have indexed_family_pullback_along_sigma : polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds fun X => X + (c₂ : ℝ) * X ^ c₂ := polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds.identity_is_polynomial_growth.add ((polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds.const c₂).mul (polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds.identity_is_polynomial_growth.pow c₂))
  have value_function_pullback_along_sigma := (polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds.const c₃).mul (indexed_family_pullback_along_sigma.pow c₃)
  obtain ⟨c, hc⟩ := ((polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds.const c₄).mul ((indexed_family_pullback_along_sigma.add ((polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds.const c₁).mul ((value_function_pullback_along_sigma.mul polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds.identity_is_polynomial_growth).pow c₁))).pow c₄)).add (value_function_pullback_along_sigma.pow ((s + 1) * d))
  refine ⟨c, ?_⟩
  intro K _ _ hr M F H hM H1 hF hG ge
  have a1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have a2 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have hX := one_le_mul_of_one_le_of_one_le a1 a2
  have hH := one_le_mul_of_one_le_of_one_le hX H1
  have sum_type_cardinality_bound : |(discr K : ℝ)| ≤ (M : ℝ) * |(discr K : ℝ)| * H :=
    (le_mul_of_one_le_left (abs_nonneg _) a1).trans (le_mul_of_one_le_right (zero_le_one.trans hX) H1)
  obtain ⟨g, hg⟩ := h2 K M F H hM H1 hF hG ge
  have k := (hc _ hH).2
  generalize (M : ℝ) * |(discr K : ℝ)| * H = X at sum_type_cardinality_bound hH hg k ⊢
  have zero_not_in_domain_I := zero_le_one.trans hH
  have eigenvalue_condition_pullback : 1 ≤ X + (c₂ : ℝ) * X ^ c₂ := hH.trans (le_add_of_nonneg_right (by positivity))
  have hg' := fun α => height_bounds_reduction.mono (hg α) (le_add_of_nonneg_left zero_not_in_domain_I)
  beta_reduce at k
  generalize X + (c₂ : ℝ) * X ^ c₂ = Y at eigenvalue_condition_pullback hg' k
  have covering_property_fast_growing_bounds_algebraic := zero_le_one.trans eigenvalue_condition_pullback
  obtain ⟨D, norm_quotient_bound, analytic_box_measure_dynamics, io⟩ := h3 K M F g Y hr.le eigenvalue_condition_pullback hF hG hg'
  obtain ⟨γ, t, t0, t1, h_gamma_bound_2, hγ⟩ := h1 K hr M D g norm_quotient_bound io
  refine ⟨g * γ, t, t0, t1, h_gamma_bound_2, fun α => ?_⟩
  have mu := ((lower_half_digit s N K F).2.2.2.1 d hF.additive_map_vanishes_on_closure).1 g.val
  have q := (h4 K _ (Y + c₁ * (c₃ * Y ^ c₃ * X) ^ c₁) mu (eigenvalue_condition_pullback.trans (le_add_of_nonneg_right (by positivity)))).1 ((D : K) • γ.val)
    (fun α => height_bounds_reduction.mono (hg' α) (le_add_of_nonneg_right (by positivity))) (fun i j => height_bounds_reduction.mono (hγ i j) (le_add_of_nonneg_of_le covering_property_fast_growing_bounds_algebraic
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (mul_le_mul analytic_box_measure_dynamics sum_type_cardinality_bound (abs_nonneg _) (by positivity)) _) c₁.cast_nonneg))) α
  rw [((lower_half_digit s N K _).2.2.2.1 d mu).2.1, (lower_half_digit s N K F).2.1, coeff_C_mul, ← Nat.cast_pow, ← Units.val_mul] at q
  refine ⟨⟨_, pow_pos norm_quotient_bound _, le_trans ?_ k, q.1⟩, fun ι => le_trans ?_ (((q.2 ι).trans (le_add_of_nonneg_right (by positivity))).trans k)⟩
  · rw [Nat.cast_pow]
    exact le_add_of_nonneg_of_le (by positivity) (pow_le_pow_left₀ D.cast_nonneg analytic_box_measure_dynamics _)
  · rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast]
    exact le_mul_of_one_le_left (norm_nonneg _) (Nat.one_le_cast.2 (pow_pos norm_quotient_bound _))

end ideal_saturation_main_theorems
