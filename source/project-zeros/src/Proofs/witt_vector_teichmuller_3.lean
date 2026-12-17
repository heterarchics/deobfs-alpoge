module
public import Proofs.witt_vector_modular_forms
public import Proofs.abel_summation_truncation
public import Proofs.det_truncation_invariance
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import Proofs.zmod_coeff_map_surjective
import Proofs.teichmuller_rep_linear_map

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.witt_vector_modular_form_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix spectral_character_approximation.witt_vector_p_adic_framework spectral_character_approximation.cone_evaluation_bounds

namespace witt_vector_teichmuller_eval_alt

variable {p : ℕ} [Fact p.Prime] [NeZero p] {m r : ℕ} (ι : ℕ ↪ ℕ)

theorem witt_vector_coefficient_identity_witt_vector_teichmuller_eval : uniform_random_variable fun ω (α : Fin (r + 1)) => lift_to_zmod_power (p := p) (m := m) ι r α ω := by
  have h := measurable_split_coordinates (ι := ι) (1 : transfer_structure_congruence p m) (r + 1)
  have e : (fun ω (l : Fin (r + 1)) => teichmuller_rep_eval ι (probabilistic_independence_bounds.no_bad_pair_up_to_r (1 : transfer_structure_congruence p m) l) ω) =
      fun ω α => lift_to_zmod_power (p := p) (m := m) ι r α ω := by
    funext ω l
    simp only [lift_to_zmod_power]
    rw [scaled_grid_lattice.identity_coeff_at_index]
  rwa [e] at h

omit [NeZero p] in
theorem witt_vector_int_to_zmod_property (x : witt_vector_over_Zp p) : matrix_linear_independent (binomial_lower_triangular_matrix r x) := by
  have unit : IsUnit (WittVector.constantCoeff.mapMatrix (binomial_lower_triangular_matrix r x)) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det, elementary_matrix_det_eq_one, map_one]
    exact isUnit_one
  exact Matrix.linearIndependent_rows_of_isUnit unit

omit [NeZero p] in
theorem witt_vector_int_cast_map_compat (v : ℤ) : (binomial_lower_triangular_matrix r v).map (Int.cast : ℤ → witt_vector_over_Zp p) = binomial_lower_triangular_matrix r (v : witt_vector_over_Zp p) := by
  ext i l
  simp [binomial_lower_triangular_matrix, Matrix.map_apply]

omit [Fact p.Prime] [NeZero p] in
theorem witt_vector_zmod_eval_as_sum {n : ℕ} (v : ℤ) (Z : Fin (r + 1) → ZMod (p ^ n)) (α : Fin (r + 1)) :
    binomial_power_matrix (v : ZMod (p ^ n)) Z α = ∑ β, ((binomial_lower_triangular_matrix r v α β : ℤ) : ZMod (p ^ n)) * Z β := by
  simp [binomial_power_matrix, Matrix.mulVec, dotProduct, binomial_lower_triangular_matrix]

omit [NeZero p] in
theorem teichmuller_plus_int_coeff_zero (s : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) (v : ℤ) :
    (WittVector.teichmuller p s + ((v : ℤ) : witt_vector_over_Zp p)).coeff 0 =
      (WittVector.teichmuller p (s + (v : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))).coeff 0 := by
  rw [WittVector.add_coeff_zero, WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero]
  congr 1
  exact map_intCast (WittVector.constantCoeff (p := p) (R := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) v

omit [NeZero p] in
theorem one_point_scalar_add_action [DecidableEq (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)] (v s : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) :
    unipotent_matrix v • (s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) = ((s + v : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) := by
  rw [OnePoint.smul_some_eq_ite]
  simp [unipotent_matrix, Matrix.GeneralLinearGroup.mkOfDetNeZero]

end witt_vector_teichmuller_eval_alt

open witt_vector_teichmuller_eval_alt

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {X : equivariant_zeta_structure m Ω (inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U))}
  {φ : Ω.tomatroid_structure_entropy_decomposition_determinant_4.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_4} (hφ : finite_strict_complete_distance.preserves_length φ) {ξ : encoding_function_type W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

open Classical in
theorem group_action_coefficient_identity (hic : nondecreasing_with_shifted_j p (scalar_multiple_of_set_sequence c U)) (hU : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (ok : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam) (hξ : full_level_property S U lam m ξ)
    (hX : ∀ N, fg_or_eventually N → finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (X.ζ N) = S.modular_filter_def (combined_subspace U) lam ι N) (hc : antitone_finitely_supported (m + 1) c)
    {η : linear_recurrence_and_polynomial_bounds p W.M} (hη : mf_interpolation_conditions S ι hφ (X := X) (U := U) ξ c η) {g : equiv_relabeling_as_monodromy_matrix} {v : ℤ}
    (hg : loc_action g (fun ω α => lift_to_zmod_power (m := m) ι r α ω) = fun ω => binomial_power_matrix (v : ZMod (p ^ (m + 1))) ((fun ω α => lift_to_zmod_power (m := m) ι r α ω) ω)) :
    martingale_type_via_monotone_linear_growth.hom (W.act.hom g) (W.log_bound_invariant g Unit) η = martingale_type_via_monotone_linear_growth.gamma_order_equiv (unipotent_matrix (v : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) η := by
  have hunif := witt_vector_coefficient_identity_witt_vector_teichmuller_eval (p := p) (m := m) (r := r) ι
  have e : (fun ω α => ∑ β, ((binomial_lower_triangular_matrix r v α β : ℤ) : ZMod (p ^ (m + 1))) * lift_to_zmod_power (m := m) ι r β ω) =
      fun ω => binomial_power_matrix (v : ZMod (p ^ (m + 1))) (fun α => lift_to_zmod_power (m := m) ι r α ω) := by
    funext ω α
    rw [witt_vector_zmod_eval_as_sum]
  have threshold_bound_indexing_construction : uniform_random_variable fun ω α => ∑ β, ((binomial_lower_triangular_matrix r v α β : ℤ) : ZMod (p ^ (m + 1))) * lift_to_zmod_power (m := m) ι r β ω := by
    rw [e]
    exact finsupp_weight_graded_submodule.elementary_map_preserves_property hunif _
  have hL : (fun α => loc_action g (lift_to_zmod_power (m := m) ι r α)) =
      fun α ω => ∑ β, ((binomial_lower_triangular_matrix r v α β : ℤ) : ZMod (p ^ (m + 1))) * lift_to_zmod_power (m := m) ι r β ω := by
    funext α ω
    have h1 := congrFun (congrFun hg ω) α
    exact h1.trans (congrFun (congrFun e ω) α).symm
  have key : ∀ s : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p, s ≠ 0 → s ≠ 1 → s + (v : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) ≠ 0 → s + (v : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) ≠ 1 →
      (martingale_type_via_monotone_linear_growth.hom (W.act.hom g) (W.log_bound_invariant g Unit) η).support_pair (s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) =
        (martingale_type_via_monotone_linear_growth.gamma_order_equiv (unipotent_matrix (v : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) η).support_pair (s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) := by
    intro s h0 h1 k_nonneg h_coeff_eq_5
    rw [martingale_type_via_monotone_linear_growth.hom_app_unit, martingale_type_via_monotone_linear_growth.gl_action_on, one_point_scalar_add_action]
    have e1 := hη.fib (Units.mk0 s h0) h1
    have e2 := hη.fib (Units.mk0 (s + (v : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) k_nonneg) h_coeff_eq_5
    simp only [Units.val_mk0] at e1 e2
    rw [e1, e2]
    change g • ξ (lift_to_zmod_power ι r) (binomial_lower_triangular_matrix r (WittVector.teichmuller p s)) (core_morphism_map (m + 1) c) = _
    rw [hξ.2.r_equivariance_under_sl2z _ _ _ _ hunif (witt_vector_int_to_zmod_property _), hL,
      hξ.2.pull (lift_to_zmod_power ι r) (binomial_lower_triangular_matrix r v) (binomial_lower_triangular_matrix r (WittVector.teichmuller p s)) _ hunif threshold_bound_indexing_construction (witt_vector_int_to_zmod_property _),
      witt_vector_int_cast_map_compat, multiplicative_cone_evaluation_bounds_3]
    exact xi_well_defined_mod_coeff0 S hU hUI ok hξ hc hic hunif (teichmuller_plus_int_coeff_zero s v)
  haveI : Infinite (OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) := Infinite.of_injective _ OnePoint.coe_injective
  set sub_poly_eval := martingale_type_via_monotone_linear_growth.hom (W.act.hom g) (W.log_bound_invariant g Unit) η with h_val_bound_5
  set coeff_sequence := martingale_type_via_monotone_linear_growth.gamma_order_equiv (unipotent_matrix (v : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) η with h_adic_bound
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ s in Filter.cofinite, sub_poly_eval.support_pair s = coeff_sequence.support_pair s := by
    rw [Filter.eventually_cofinite]
    refine (Set.toFinite ({OnePoint.infty, ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)), ((1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)),
      ((-(v : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)), ((1 - (v : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))} :
        Set (OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)))).subset ?_
    intro s hs
    induction s using OnePoint.rec with
    | infty => simp
    | coe t =>
      by_contra hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hmem
      obtain ⟨-, n0, n1, composite_ceil, degree_triple⟩ := hmem
      refine hs (key t (fun h => n0 (by rw [h])) (fun h => n1 (by rw [h])) (fun h => composite_ceil ?_) (fun h => degree_triple ?_))
      · rw [eq_neg_of_add_eq_zero_left h]
      · rw [eq_sub_of_add_eq h]
  have hd_one_one : inner_product_form sub_poly_eval coeff_sequence = inner_product_form sub_poly_eval sub_poly_eval :=
    tendsto_nhds_unique (martingale_type_via_monotone_linear_growth.projection_tendsto (ξ := sub_poly_eval) (η := coeff_sequence))
      ((martingale_type_via_monotone_linear_growth.projection_tendsto (ξ := sub_poly_eval) (η := sub_poly_eval)).congr' (homogeneous_form_eval_diophantine_approximation_main_2.mono fun s hs => by
        show inner_product_form (sub_poly_eval.support_pair s) (sub_poly_eval.support_pair s) = inner_product_form (sub_poly_eval.support_pair s) (coeff_sequence.support_pair s)
        rw [hs]))
  have blocks_eq : inner_product_form sub_poly_eval coeff_sequence = inner_product_form coeff_sequence coeff_sequence :=
    tendsto_nhds_unique (martingale_type_via_monotone_linear_growth.projection_tendsto (ξ := sub_poly_eval) (η := coeff_sequence))
      ((martingale_type_via_monotone_linear_growth.projection_tendsto (ξ := coeff_sequence) (η := coeff_sequence)).congr' (homogeneous_form_eval_diophantine_approximation_main_2.mono fun s hs => by
        show inner_product_form (coeff_sequence.support_pair s) (coeff_sequence.support_pair s) = inner_product_form (sub_poly_eval.support_pair s) (coeff_sequence.support_pair s)
        rw [hs]))
  have hd : dist sub_poly_eval coeff_sequence ^ 2 = 0 := by
    rw [dist_sq_expansion_normed_cone_structure, ← norm_sq_eq_sq_norm, ← norm_sq_eq_sq_norm]
    linarith
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hd)

end spectral_character_approximation.cone_evaluation_bounds.witt_vector_modular_form_construction
