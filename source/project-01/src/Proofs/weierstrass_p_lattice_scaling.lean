import Mathlib
import Proofs.weierstrass_p_sigma_lattice

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.period_pair_lattice_structure

open Polynomial WeierstrassCurve.Affine elliptic_torsion_conjecture.weierstrass_period_bounds.U elliptic_torsion_conjecture.V.ratfunc_eval_subgroup

noncomputable section

section ultrafilter_limit_structure_reduction_valuation_roth

variable (L : PeriodPair) (β : ℂ) (hβ : β ≠ 0)

def scaled_period_pair_period_pair_lattice_structure : PeriodPair where
  ω₁ := β⁻¹ * L.ω₁
  ω₂ := β⁻¹ * L.ω₂
  indep := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    have h' : s • L.ω₁ + t • L.ω₂ = 0 := by
      have := congrArg (fun x => β * x) h
      simp only [Complex.real_smul, mul_zero] at this ⊢
      rw [← this]; field_simp
    exact LinearIndependent.pair_iff.mp L.indep s t h'

theorem scaled_lattice_membership_period_pair_lattice_structure_3 (z : ℂ) : z ∈ (scaled_period_pair_period_pair_lattice_structure L β hβ).lattice ↔ β * z ∈ L.lattice := by
  simp only [PeriodPair.mem_lattice, scaled_period_pair_period_pair_lattice_structure]
  constructor
  · rintro ⟨m, n, h⟩; exact ⟨m, n, by rw [← h]; field_simp⟩
  · rintro ⟨m, n, h⟩; exact ⟨m, n, by
      have : z = β⁻¹ * (β * z) := by field_simp
      rw [this, ← h]; ring⟩

def lattice_scaling_equiv_period_pair_lattice_structure : L.lattice ≃ (scaled_period_pair_period_pair_lattice_structure L β hβ).lattice where
  toFun u := ⟨β⁻¹ * u, (scaled_lattice_membership_period_pair_lattice_structure_3 L β hβ _).mpr (by rw [← mul_assoc, mul_inv_cancel₀ hβ, one_mul]; exact u.2)⟩
  invFun w := ⟨β * w, (scaled_lattice_membership_period_pair_lattice_structure_3 L β hβ _).mp w.2⟩
  left_inv u := by ext; simp only; field_simp
  right_inv w := by ext; simp only; field_simp

theorem weierstrass_p_scaling_period_pair_lattice_structure (z : ℂ) :
    PeriodPair.weierstrassP L (β * z) = β⁻¹ ^ 2 * PeriodPair.weierstrassP (scaled_period_pair_period_pair_lattice_structure L β hβ) z := by
  unfold PeriodPair.weierstrassP
  rw [← tsum_mul_left, ← (lattice_scaling_equiv_period_pair_lattice_structure L β hβ).tsum_eq]
  congr 1
  funext u
  simp only [lattice_scaling_equiv_period_pair_lattice_structure, Equiv.coe_fn_mk]
  have e : β * z - u = β * (z - β⁻¹ * u) := by field_simp
  rw [e]
  generalize z - β⁻¹ * ↑u = w
  simp only [one_div, mul_pow, mul_inv, inv_pow, inv_inv]
  have hb : β ^ 2 * (β ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hβ)
  linear_combination ((↑u : ℂ) ^ 2)⁻¹ * hb

theorem deriv_weierstrass_p_scaling (z : ℂ) :
    PeriodPair.derivWeierstrassP L (β * z) =
      β⁻¹ ^ 3 * PeriodPair.derivWeierstrassP (scaled_period_pair_period_pair_lattice_structure L β hβ) z := by
  unfold PeriodPair.derivWeierstrassP
  rw [mul_neg, ← tsum_mul_left, ← (lattice_scaling_equiv_period_pair_lattice_structure L β hβ).tsum_eq]
  congr 2
  funext u
  simp only [lattice_scaling_equiv_period_pair_lattice_structure, Equiv.coe_fn_mk]
  have e : β * z - u = β * (z - β⁻¹ * u) := by field_simp
  rw [e]
  generalize z - β⁻¹ * ↑u = w
  ring

theorem lattice_submodule_inclusion (h : ∀ z ∈ L.lattice, β * z ∈ L.lattice) : L.lattice ≤ (scaled_period_pair_period_pair_lattice_structure L β hβ).lattice :=
  fun z hz => (scaled_lattice_membership_period_pair_lattice_structure_3 L β hβ z).mpr (h z hz)

end ultrafilter_limit_structure_reduction_valuation_roth

end

end elliptic_torsion_conjecture.weierstrass_period_bounds.period_pair_lattice_structure

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.period_pair_lattice_structure

open Polynomial WeierstrassCurve.Affine elliptic_torsion_conjecture.weierstrass_period_bounds.U elliptic_torsion_conjecture.V.ratfunc_eval_subgroup

noncomputable section

section trivial_ad_span_condition

variable (l : ℂ) (L : PeriodPair) (hf : shifted_weierstrass_polynomial L (a_le_t_minus_invR_times_J_t_eq_one l) = f l) (β : ℂ)

def elliptic_curve_beta_action (P : (augmented_label l).toAffine.Point) : (augmented_label l).toAffine.Point :=
  weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) (β * ((weierstrass_sigma_additive_surjective l L hf).2.2 P).choose)

theorem beta_action_commutes_with_projection (h_lattice_closed_2 : ∀ z ∈ L.lattice, β * z ∈ L.lattice) (z : ℂ) :
    elliptic_curve_beta_action l L hf β (weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) z) = weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) (β * z) := by
  obtain ⟨height_sum_bound_root_of_unity_height, existence_of_differentiable_determinant_function, hsurj⟩ := weierstrass_sigma_additive_surjective l L hf
  have hc := (hsurj (weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) z)).choose_spec
  unfold elliptic_curve_beta_action
  rw [wp_eq_iff_diff_in_lattice l L height_sum_bound_root_of_unity_height existence_of_differentiable_determinant_function] at hc ⊢
  rw [← mul_sub]
  exact h_lattice_closed_2 _ hc

def frobenius_endomorphism_exists (h_lattice_closed_2 : ∀ z ∈ L.lattice, β * z ∈ L.lattice) :
    (augmented_label l).toAffine.Point →+ (augmented_label l).toAffine.Point :=
  AddMonoidHom.mk' (elliptic_curve_beta_action l L hf β) (by
    intro P Q
    obtain ⟨height_sum_bound_root_of_unity_height, existence_of_differentiable_determinant_function, hsurj⟩ := weierstrass_sigma_additive_surjective l L hf
    obtain ⟨p, rfl⟩ := hsurj P
    obtain ⟨q, rfl⟩ := hsurj Q
    rw [← height_sum_bound_root_of_unity_height, beta_action_commutes_with_projection l L hf β h_lattice_closed_2, beta_action_commutes_with_projection l L hf β h_lattice_closed_2, beta_action_commutes_with_projection l L hf β h_lattice_closed_2, mul_add,
      height_sum_bound_root_of_unity_height])

theorem beta_add_hom_commutes_with_projection (h_lattice_closed_2 : ∀ z ∈ L.lattice, β * z ∈ L.lattice) (z : ℂ) :
    frobenius_endomorphism_exists l L hf β h_lattice_closed_2 (weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) z) = weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) (β * z) :=
  beta_action_commutes_with_projection l L hf β h_lattice_closed_2 z

end trivial_ad_span_condition

end

end elliptic_torsion_conjecture.weierstrass_period_bounds.period_pair_lattice_structure

namespace elliptic_torsion_conjecture.weierstrass_period_bounds

open Polynomial WeierstrassCurve.Affine elliptic_torsion_conjecture.weierstrass_period_bounds.U elliptic_torsion_conjecture.weierstrass_period_bounds.period_pair_lattice_structure elliptic_torsion_conjecture.V.ratfunc_eval_subgroup

theorem main_result_U_weierstrass_period_bounds : elliptic_torsion_conjecture.weierstrass_period_bounds.U.endomorphism_is_rational_map := by
  intro l L hf β hβ h_lattice_closed_2
  obtain ⟨height_sum_bound_root_of_unity_height, existence_of_differentiable_determinant_function, hsurj⟩ := weierstrass_sigma_additive_surjective l L hf
  obtain ⟨h_last_bound_2, l_ne_one⟩ := l_ne_zero_one l L height_sum_bound_root_of_unity_height existence_of_differentiable_determinant_function
  set L' := scaled_period_pair_period_pair_lattice_structure L β hβ with hL'
  have h_reg_cond := lattice_submodule_inclusion L β hβ h_lattice_closed_2
  have hfin := quotient_finite_when_sublattice l L L' height_sum_bound_root_of_unity_height existence_of_differentiable_determinant_function h_reg_cond
  set analytic_group_data := point_subgroup_from_lattice L L' (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) with strong_kernel_prop
  refine ⟨frobenius_endomorphism_exists l L hf β h_lattice_closed_2, beta_add_hom_commutes_with_projection l L hf β h_lattice_closed_2, ?_⟩
  set R : RatFunc ℂ := algebraMap ℂ (RatFunc ℂ) (β⁻¹ ^ 2) *
      (elliptic_torsion_conjecture.V.division_polynomial_partial_fractions l analytic_group_data + algebraMap ℂ (RatFunc ℂ) (a_le_t_minus_invR_times_J_t_eq_one l / 3)) - algebraMap ℂ (RatFunc ℂ) (a_le_t_minus_invR_times_J_t_eq_one l / 3) with hR
  set D : ℂ[X] := ∏ T ∈ (nonzero_points_finite l analytic_group_data).toFinset, (X - C (witt_index_inr_inr_inr_inl T)) with hD
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun T _ => X_sub_C_ne_zero _)
  refine ⟨R.num * D, R.denom * D, mul_ne_zero (RatFunc.denom_ne_zero R) hD0, ?_⟩
  intro x y h hb
  rw [eval_mul] at hb
  obtain ⟨hdx, rep_zero_witness⟩ := mul_ne_zero_iff.mp hb
  obtain ⟨z, hz⟩ := hsurj (.some x y h)
  have z_not_in_lattice : z ∉ L.lattice := by
    intro hm
    rw [(existence_of_differentiable_determinant_function z).mpr hm] at hz
    cases hz
  obtain ⟨h1, e1⟩ := addition_formula_some_case l L existence_of_differentiable_determinant_function z z_not_in_lattice
  rw [e1] at hz
  simp only [Point.some.injEq] at hz
  obtain ⟨rfl, rfl⟩ := hz
  have h_lattice_mem_3 : z ∉ L'.lattice := by
    intro hm
    apply rep_zero_witness
    rw [hD, eval_prod]
    apply Finset.prod_eq_zero (i := weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) z)
    · rw [mem_nonzero_finset_iff]
      refine ⟨(mem_image_iff_lattice_preimage l L L' height_sum_bound_root_of_unity_height _).mpr ⟨z, hm, rfl⟩, ?_⟩
      intro h0; exact z_not_in_lattice ((existence_of_differentiable_determinant_function z).mp h0)
    · rw [e1]; simp only [eval_sub, eval_X, eval_C]; exact sub_self _
  have h_witness_52 : β * z ∉ L.lattice := fun hm => h_lattice_mem_3 ((scaled_lattice_membership_period_pair_lattice_structure_3 L β hβ z).mpr hm)
  obtain ⟨h2, e2⟩ := addition_formula_some_case l L existence_of_differentiable_determinant_function (β * z) h_witness_52
  have hSC : ∀ T ∈ analytic_group_data, weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) z ≠ elliptic_torsion_conjecture.V.span_2 l ℂ T := by
    intro T hT he
    rw [affine_point_invariance_under_operation] at he
    obtain ⟨w, hw, rfl⟩ := (mem_image_iff_lattice_preimage l L L' height_sum_bound_root_of_unity_height T).mp hT
    have := (wp_eq_iff_diff_in_lattice l L height_sum_bound_root_of_unity_height existence_of_differentiable_determinant_function z w).mp he
    exact h_lattice_mem_3 (by have h3 := L'.lattice.add_mem (h_reg_cond this) hw; rwa [sub_add_cancel] at h3)
  obtain ⟨-, v_le_bound_expr⟩ := point_sum_identities l analytic_group_data (weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) z) hSC
  have hrep := partial_fraction_expansion l analytic_group_data (witt_index_inr_inr_inr_inl (weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) z)) (fun T hT => (v_le_bound_expr T hT).1)
  simp only [Algebra.algebraMap_self] at hrep
  have aeval_homogeneous_scaling_independence_valuation := hrep.eval_homogeneous.1
  obtain ⟨p, q, hq, maps_to_approx, ratio_le_sum_cross, -⟩ := hrep
  rw [e1] at hq ratio_le_sum_cross aeval_homogeneous_scaling_independence_valuation
  simp only [witt_index_inr_inr_inr_inl] at hq ratio_le_sum_cross aeval_homogeneous_scaling_independence_valuation
  have zero_character_bounded_denominator : q ≠ 0 := by rintro rfl; simp at hq
  have period_pair_lattice_2 : R = algebraMap ℂ[X] (RatFunc ℂ)
      (C (β⁻¹ ^ 2) * (p + C (a_le_t_minus_invR_times_J_t_eq_one l / 3) * q) - C (a_le_t_minus_invR_times_J_t_eq_one l / 3) * q) / algebraMap ℂ[X] (RatFunc ℂ) q := by
    rw [hR, maps_to_approx]
    have := algebra_map_polys_to_ratfunc_nonzero zero_character_bounded_denominator
    simp only [map_sub, map_mul, map_add, RatFunc.algebraMap_C]
    field_simp
    simp only [RatFunc.algebraMap_eq_C]
    try ring
  have ratfunc_eval_quot := ratfunc_eval_quotient (RingHom.id ℂ) (shifted_weierstrass_p_weierstrass_curve_parametrization L (a_le_t_minus_invR_times_J_t_eq_one l) z)
    (C (β⁻¹ ^ 2) * (p + C (a_le_t_minus_invR_times_J_t_eq_one l / 3) * q) - C (a_le_t_minus_invR_times_J_t_eq_one l / 3) * q) q hq
  rw [← period_pair_lattice_2] at ratfunc_eval_quot
  have ha := (utility_lemma_3 l L L' hf h_reg_cond).2 z h_lattice_mem_3
  have linear_map_preserves_nonvanishing_eval : shifted_weierstrass_p_weierstrass_curve_parametrization L (a_le_t_minus_invR_times_J_t_eq_one l) (β * z) =
      (R.num * D).eval (shifted_weierstrass_p_weierstrass_curve_parametrization L (a_le_t_minus_invR_times_J_t_eq_one l) z) / (R.denom * D).eval (shifted_weierstrass_p_weierstrass_curve_parametrization L (a_le_t_minus_invR_times_J_t_eq_one l) z) := by
    rw [eval_mul, eval_mul, mul_div_mul_right _ _ rep_zero_witness]
    have phi_preserves_sum_condition : RatFunc.eval (RingHom.id ℂ) (shifted_weierstrass_p_weierstrass_curve_parametrization L (a_le_t_minus_invR_times_J_t_eq_one l) z) R =
        R.num.eval (shifted_weierstrass_p_weierstrass_curve_parametrization L (a_le_t_minus_invR_times_J_t_eq_one l) z) / R.denom.eval (shifted_weierstrass_p_weierstrass_curve_parametrization L (a_le_t_minus_invR_times_J_t_eq_one l) z) := rfl
    rw [← phi_preserves_sum_condition, ratfunc_eval_quot]
    rw [← strong_kernel_prop, aeval_homogeneous_scaling_independence_valuation, ratio_le_sum_cross] at ha
    simp only [Polynomial.eval₂_id, eval_sub, eval_mul, eval_add, eval_C] at ha hq ⊢
    rw [show shifted_weierstrass_p_weierstrass_curve_parametrization L (a_le_t_minus_invR_times_J_t_eq_one l) (β * z) = PeriodPair.weierstrassP L (β * z) - a_le_t_minus_invR_times_J_t_eq_one l / 3 from rfl,
      weierstrass_p_scaling_period_pair_lattice_structure L β hβ z, ← hL']
    generalize eval (shifted_weierstrass_p_weierstrass_curve_parametrization L (a_le_t_minus_invR_times_J_t_eq_one l) z) p = P0 at *
    generalize eval (shifted_weierstrass_p_weierstrass_curve_parametrization L (a_le_t_minus_invR_times_J_t_eq_one l) z) q = elliptic_curve_axioms at *
    generalize PeriodPair.weierstrassP L' z = W at *
    have hW : W = P0 / elliptic_curve_axioms + a_le_t_minus_invR_times_J_t_eq_one l / 3 := by rw [← ha]; ring
    rw [hW]
    field_simp
  refine ⟨half_deriv_weierstrass_p_weierstrass_curve_parametrization L (β * z), linear_map_preserves_nonvanishing_eval ▸ h2, ?_⟩
  have h_finrank_sum_eq : weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) z = Point.some _ _ h := e1
  rw [← h_finrank_sum_eq, beta_add_hom_commutes_with_projection l L hf β h_lattice_closed_2, e2]
  simp only [Point.some.injEq, and_true]
  exact linear_map_preserves_nonvanishing_eval

end elliptic_torsion_conjecture.weierstrass_period_bounds
