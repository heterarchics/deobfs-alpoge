module

public import Proofs.truncation_span_galois
public import Proofs.coefficient_vanishing_identities
public import Proofs.star_frobenius_lift
import Proofs.step_indicator_integral_2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.galois_descent_heights
open normed_smul_metric_space katet_metric_space full_equivalence_data

theorem pairing_step_vanishing {L : Type*} [valued_complete_lattice L] {x y : step_function_structure_entropy_decomposition_determinant L} (h : ∀ t, inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (x.step t)) y = 0)
    (hy : y.step_mean = 0) : inner_product_form x y = 0 := by
  simp [step_function_structure_entropy_decomposition_determinant.bilinear_form_integral_formula x y, h, hy]

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {b : group_action_on_matroid (eventually_basis_fixing_subgroup p) N} {Y : full_equivalence_data a} (Φ : approximation_structure_probabilistic_independence_bounds Y 0)
def hat : M.F := Φ.H₀ ⊞₂ ((p : ℝ≥0) / (p + 1)) • Y.h 0
theorem hat_witness_property : sieve_parameter_conditions (Y.f 0) (Y.h 0) Φ.H₀ := by
  have h₁ := Φ.eval_with_bound 0 (by norm_num)
  have h₂ := Y.H_dominates_image.mirror_inner_product_nonpos Φ.H₀
  rw [negative_inner_sum] at h₁
  exact le_antisymm h₂ (by linarith)
theorem hat_norm_expansion : ((p : ℝ) + 1) ^ 2 * norm_from_origin (hat Φ) ^ 2 = (p + 1) ^ 2 * Y.root_element -
    2 * p * (p + 1) * ((p + 1) * norm_from_origin (Y.f 0) ^ 2 / 2 + Φ.g) + p ^ 2 * norm_from_origin (Y.f 0) ^ 2 := by
  have h : inner_product_form Φ.H₀ (Y.h 0) = -inner_product_form Φ.H₀ (Y.f 0) := eq_neg_of_add_eq_zero_right (hat_witness_property Φ)
  rw [hat, norm_add_sq_x, Φ.h0_squared_identity, norm_smul_normed_cone_structure, bregman_smul_right, h, Y.h_phi_norm_eq_f_zero (dual_basis_finite_support 0), approximation_structure_probabilistic_independence_bounds.g]
  push_cast
  field_simp
  ring
theorem hat_evaluation_at_point (s : OnePoint (ZMod p)) :
    a.to_module_map (reindex_hom_x p nat_succ_embedding (choose_morphism_galois_descent_heights s)) (hat Φ) = Φ.H (one_point_to_finsupp s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • Y.h 0 := by
  have h₁ := Φ.module_map_eq (choose_morphism_galois_descent_heights s) _ (basis_ne_zero_x 0)
  have h₂ := Y.module_map_eq (reindex_hom_x p nat_succ_embedding (choose_morphism_galois_descent_heights s)) _ (dual_basis_finite_support 0)
  rw [chosen_morphism_first_comp_at_e0] at h₁
  rw [show _ ∘ₗ _ = _ from reindex_hom_fixes_shift_outside_range nat_succ_embedding (choose_morphism_galois_descent_heights s) (n := 0) (by simp)] at h₂
  rw [← h₁]
  conv_rhs => rw [h, ← h₂]
  rw [hat, group_action_on_matroid.to_module_map, isometry_preserves_addition_matroid_filtration_valuation, isometry_preserves_smul_matroid_filtration_valuation]
  rfl

variable {d : equivariant_matroid_morphism a b} {Y' : full_equivalence_data b} (hY : d.perm_preserves_agreement_sets Y Y')
include hY
theorem hat_pairing_agrees_on_orthogonal {u : N.F} (hu : step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element (Y'.f 0) (Y'.h 0) u) (h0 : inner_product_form u (Y'.h 0) = 0) :
    inner_product_form (d.to_module_map (hat Φ)) u = inner_product_form (d.to_module_map Φ.H₀) u := by
  have h₁ := triple_relation_preservation d.tosubmodule_morphism hY.step_bound_transfer ((Y.H_dominates_image.step_decomposition_iff _).2 (hat_witness_property Φ))
  have h₂ : d.to_module_map (hat Φ) = d.to_module_map Φ.H₀ ⊞₂ ((p : ℝ≥0) / (p + 1)) • Y'.h 0 := by
    rw [hY.2, hat, equivariant_matroid_morphism.to_module_map, d_map_add, d_map_smul]
    · rfl
    · rw [d_map_smul, bregman_smul_right, bregman_smul_right, h₁.2.2]
  have h₃ : step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element (Y'.f 0) (Y'.h 0) (d.to_module_map Φ.H₀) := by rw [hY.1, hY.2]; exact h₁.1
  have H_dominates_image : Y'.h 0 ⊞₂ Y'.f 0 = 0 := (add2_comm _ _).trans Y'.H_dominates_image
  rw [dist_symm_normed_cone_structure, h₂, sieve_parameter_conditions.inner_add_le_right (dist_zero_scalar_mul H_dominates_image _) ((sieve_parameter_conditions.symm ((Y'.H_dominates_image.step_decomposition_iff _).1 h₃)).B_smul_left _)
    ((sieve_parameter_conditions.symm ((Y'.H_dominates_image.step_decomposition_iff _).1 hu)).B_smul_left _), bregman_smul_right, h0, mul_zero, add_zero, dist_symm_normed_cone_structure]
theorem hat_pairing_agrees_on_basis {W : full_equivalence_data b} (hW : all_four_evals_vanish W Y') (i : ℕ) :
    inner_product_form (d.to_module_map (hat Φ)) (W.f (i + 1)) = inner_product_form (d.to_module_map Φ.H₀) (W.f (i + 1)) :=
  hat_pairing_agrees_on_orthogonal Φ hY (hW.equiv_f_v_orthogonality (dual_basis_finite_support 0) (by simp) (basis_ne_zero_x _) (.inl (by simp)))
    ((hW.f_h_cross_invariant (dual_basis_finite_support 0) (basis_ne_zero_x _)).trans (by simp))
theorem hat_phi_h0_eval_coincidence {W : full_equivalence_data b} (hW : all_four_evals_vanish W Y') (i : ℕ) :
    inner_product_form (d.to_module_map (hat Φ)) (W.h (i + 1)) = inner_product_form (d.to_module_map Φ.H₀) (W.h (i + 1)) := by
  refine hat_pairing_agrees_on_orthogonal Φ hY (hW.equiv_h_psi_orthogonality (dual_basis_finite_support 0) (by simp) (dual_basis_finite_support _) (.inl (by simp)))
    (hW.h_h_vanishes_independent (dual_basis_finite_support _) (dual_basis_finite_support 0) (LinearIndependent.pair_iff.2 fun s t h => ⟨?_, ?_⟩))
  · simpa using LinearMap.congr_fun h (e p (i + 1))
  · simpa using LinearMap.congr_fun h (e p 0)
theorem lower_bound_hat_phi_eval : (p + 1) * norm_from_origin (Y.f 0) ^ 2 / 2 - Φ.g ≤ inner_product_form (d.to_module_map (hat Φ)) (Y'.f 1) := by
  rw [hat_pairing_agrees_on_basis Φ hY Y'.equiv_relation_reflexive 0, ← Φ.inner_product_H0_f1, show Y'.f (0 + 1) = _ from hY.F (basis_ne_zero_x 1)]
  exact distance_increases_under_map_probabilistic_independence_bounds _ _ _

omit hY
variable [IsAlgClosed K] (hM : M.top_val = 1) (hN : N.top_val = 1)
include hM in
theorem size_bound_iterated_map : (p ^ 2 + p + 1) * (Y.root_element - p * norm_from_origin (Y.f 0) ^ 2) ≤
    norm_at_infty (small_truncation_span (b.comp (reindex_hom_x p nat_succ_embedding)) (d.to_module_map (hat Φ))) ^ 2 := by
  have h₁ := monotone_under_map_probabilistic_independence_bounds hM d.tosubmodule_morphism fun s => Φ.H (one_point_to_finsupp s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • Y.h 0
  have h₂ : small_truncation_span (b.comp (reindex_hom_x p nat_succ_embedding)) (d.to_module_map (hat Φ)) =
      fun s => d.tosubmodule_morphism.to_module_map (Φ.H (one_point_to_finsupp s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • Y.h 0) := funext fun s => by
    rw [small_truncation_span, group_action_on_matroid.comp_coe_2, ← d.iso_map_commutes_with_equiv, hat_evaluation_at_point, equivariant_matroid_morphism.to_module_map]
  rw [h₂]
  exact (Φ.half_module.trans_eq (add_zero _)).trans (pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_2 _) h₁ 2)

variable {X : full_equivalence_data a} {X' : full_equivalence_data b} (hX : d.perm_preserves_agreement_sets X X') (B : measure_supported_on_interval_with_add_smul_inner_product_axioms X')
  (hK : negative_inner_sum (X.f 2) (X.h 2) Φ.H₀ ≤ 0)
include hX hK in
theorem phi_H0_vanishes_on_B_construction (δ) : inner_product_form (d.to_module_map Φ.H₀) (((B.residue_map_abbrev hN nat_succ_embedding).invariant_extends_to_all_levels δ).f 1) = 0 ∧
    inner_product_form (d.to_module_map Φ.H₀) (((B.residue_map_abbrev hN nat_succ_embedding).invariant_extends_to_all_levels δ).h 1) = 0 := by
  have tail_span := fun t => (B.residue_map_abbrev hN nat_succ_embedding).vanishing_under_finite_conditions hN 1 ((d.to_module_map Φ.H₀).step t) (fun v φ hφ h0 frame_derivative_formula => by
    have hv' : lmap_domain_finsupp nat_succ_embedding v ≠ 0 := fun h => frame_derivative_formula (by rw [← restrict_embed_inverse nat_succ_embedding, h, map_zero])
    have H_dominates_image := X'.f_h_orthogonality_nonzero_coeff (hφ.comap_domain_linear nat_succ_embedding) (d := lmap_domain_finsupp nat_succ_embedding v) (by rwa [restrict_embed_inverse])
    change step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (X'.F (lmap_domain_finsupp nat_succ_embedding v)) (X'.H (comap_domain_linear nat_succ_embedding φ)) _
    rw [hX.F hv', hX.H (hφ.comap_domain_linear nat_succ_embedding)] at H_dominates_image ⊢
    exact (triple_relation_preservation d.tosubmodule_morphism H_dominates_image (Φ.vanishing_at_h0_from_inequality hK hφ (h0 0 one_pos) frame_derivative_formula).1).1 t) δ (e p 1) (dual_eval_map p 1)
    (dual_basis_finite_support 1) (fun i hi => by simp [hi.ne']) (by simp)
  exact ⟨pairing_step_vanishing (fun t => (tail_span t).1) (f_d_valuation_zero _ (basis_ne_zero_x 1)),
    pairing_step_vanishing (fun t => (tail_span t).2) (eval_H_decompose _ (dual_basis_finite_support 1))⟩

include hM in
theorem bound_on_B1_evaluation (d : equivariant_matroid_morphism a b) (B₁ : measure_supported_on_interval_with_add_smul_inner_product_axioms (X'.residue_map_abbrev nat_succ_embedding)) (c) :
    idx_2 B₁ (small_truncation_span (b.comp (reindex_hom_x p nat_succ_embedding)) (d.to_module_map (hat Φ))) c ≤ p * ((p + 1) ^ 2 * norm_from_origin (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 -
      (p + 1) * Φ.g - norm_from_origin ((B₁.invariant_extends_to_all_levels c).f 0) ^ 2) := by
  have h₁ := size_bound_iterated_map Φ (d := d) hM
  rw [linear_indep_transfer_formula, show norm_from_origin (d.to_module_map (hat Φ)) = _ from map_preserves_norm_probabilistic_independence_bounds_3 _ _, hat_norm_expansion]
  rw [S_squared_formula hM] at h₁ ⊢
  linarith

variable {γ : bounded_measurable_function (p := p)} (hγ : d.perm_preserves_agreement_sets Y (B.invariant_extends_to_all_levels γ))
include hX hK hγ in
theorem B_satisfies_property : rat_lift_offset_structure (B.residue_map_abbrev hN nat_succ_embedding) (d.to_module_map (hat Φ)) := fun δ => by
  have h := phi_H0_vanishes_on_B_construction Φ hN hX B hK δ
  rw [B.embedding_map_fiber_eq, reindex_f_eq, reindex_h_eq] at h ⊢
  exact ⟨(hat_pairing_agrees_on_basis Φ hγ (B.Le_implies_mem δ γ) 1).trans h.1, (hat_phi_h0_eval_coincidence Φ hγ (B.Le_implies_mem δ γ) 1).trans h.2⟩
theorem B_f0_equals_B_f1 (δ) : ((B.residue_map_abbrev hN nat_succ_embedding).invariant_extends_to_all_levels δ).f 0 = (B.invariant_extends_to_all_levels δ).f 1 := by rw [B.embedding_map_fiber_eq, reindex_f_eq]; rfl
include hγ in
theorem gamma_Bm_expansion : γ.main_integral B.m = (p + 1) ^ 2 * norm_from_origin (Y.f 0) ^ 2 / 2 -
    2 * (p + 1) * f_zero_distance ((B.residue_map_abbrev hN nat_succ_embedding).invariant_extends_to_all_levels γ) ((B.residue_map_abbrev hN nat_succ_embedding).invariant_extends_to_all_levels γ.ceil_power_op) +
      2 * norm_from_origin (((B.residue_map_abbrev hN nat_succ_embedding).invariant_extends_to_all_levels γ.ceil_power_op).f 0) ^ 2 := by
  have h : norm_from_origin (((B.residue_map_abbrev hN nat_succ_embedding).invariant_extends_to_all_levels γ).f 0) = norm_from_origin (Y.f 0) := by
    rw [B_f0_equals_B_f1, f, hγ.F (basis_ne_zero_x 1), ← Y.square_of_F_d (basis_ne_zero_x 1)]
    exact map_preserves_norm_probabilistic_independence_bounds_3 _ _
  rw [← B.embedding_map_base_eq hN nat_succ_embedding, ← (B.residue_map_abbrev hN nat_succ_embedding).S_squared_eq_gamma hN, ((B.residue_map_abbrev hN nat_succ_embedding).boundary_distance_is_polynomial_function hN γ).eq,
    distance_squared_formula_bounded_linear_combination_extremality_2 ((B.residue_map_abbrev hN nat_succ_embedding).Le_implies_mem _ _), h]
  ring

include hM hN hX hK hγ
theorem compatibility_quadratic_identity_galois_descent_heights : Y.S ^ 2 = γ.main_integral B.m := by
  refine le_antisymm ?_ ?_
  · rw [← B.S_squared_eq_gamma hN]
    exact pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_2 _) (domination_increases_S hM hγ) 2
  · have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have h₁ := le_of_mul_le_mul_left
      (((B_satisfies_property Φ hN hX B hK hγ).linear_indep_transfer_lower_bound hN γ).trans (bound_on_B1_evaluation Φ hM d (B.residue_map_abbrev hN nat_succ_embedding) γ.ceil_power_op)) hp
    have h₂ := mul_le_mul_of_nonneg_left (lower_bound_hat_phi_eval Φ hγ) (show (0 : ℝ) ≤ p + 1 by positivity)
    rw [← B_f0_equals_B_f1 hN] at h₂
    rw [gamma_Bm_expansion hN B hγ]
    linarith

omit hγ in
theorem existence_of_polynomial {l : ℝ≥0} (hl : nonneg_measure_condition p B.m l) (hγ : d.perm_preserves_agreement_sets Y (B.invariant_extends_to_all_levels (.const l))) :
    norm_from_origin ((B.invariant_extends_to_all_levels (bounded_measurable_function.const l).ceil_power_op).f 1) ^ 2 ≤ inner_product_form (d.to_module_map Φ.H₀) ((B.invariant_extends_to_all_levels (bounded_measurable_function.const l).ceil_power_op).f 1) ∧
      norm_from_origin ((B.invariant_extends_to_all_levels (bounded_measurable_function.const l).ceil_power_op).f 1) ^ 2 =
        (p + 1) ^ 2 * norm_from_origin (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 - (p + 1) * Φ.g := by
  have hx := (compatibility_quadratic_identity_galois_descent_heights Φ hM hN hX B hK hγ).trans (gamma_Bm_expansion hN B hγ)
  have h := (B_satisfies_property Φ hN hX B hK hγ).squared_bound_and_E_zero_at_zeroth_coord hN (l := l) (by rwa [B.embedding_map_base_eq])
    (E := (p + 1) * norm_from_origin (Y.f 0) ^ 2 / 2 - Φ.g -
      f_zero_distance ((B.residue_map_abbrev hN nat_succ_embedding).invariant_extends_to_all_levels (.const l)) ((B.residue_map_abbrev hN nat_succ_embedding).invariant_extends_to_all_levels (bounded_measurable_function.const l).ceil_power_op))
    (by rw [B_f0_equals_B_f1 hN B (.const l)]; linarith [lower_bound_hat_phi_eval Φ hγ])
    ((bound_on_B1_evaluation Φ hM d _ _).trans_eq (by rw [hx]; ring))
  rw [B_f0_equals_B_f1, hat_pairing_agrees_on_basis Φ hγ (B.Le_implies_mem _ _) 0] at h
  rw [B_f0_equals_B_f1] at hx
  exact ⟨h.1, by linear_combination -hx / 2 - (p + 1) * h.2⟩

end entropy_decomposition_determinant.probabilistic_independence_bounds.galois_descent_heights
