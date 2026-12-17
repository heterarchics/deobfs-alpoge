import Proofs.galois_span_weight_bounds

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.H
open Matrix Complex Filter Topology
open W (p_adic_norm_formula over_morphism_component_properties integrality_conditions_main denominators_bounded_by section_data symplectic_structure)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (inner_product_of_Z_up proj_second_component integer_cast_bound_at_level image_density_property uniformly_expressible_family shift_le_out auxiliary_structure_parametric_polynomial_construction_3)
open N (is_good_transform is_fixed_point_condition)
open N.matrix_regularity_and_sqrt (matrix_entrywise_polynomial_growth_bound is_polynomial_function_analytic_geometry_and_lie_algebra analytic_at_subalgebra_matrix_regularity_and_sqrt analytic_at_iff_subalgebra_membership)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.Y (inverse_branch_def inverse_branch_satisfies_equation co_exp_ad_eq_xi trace_via_single_entries hom_composition_action e2_is_unit norm_identity_upper_half_plane e2_at_zero_is_one family_in_subalgebra real_inverse_unique analytic_composition_real_to_complex indicator_nnreal_module_map_teichmuller)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (vector_x gamma_decomposition_galois_analytic_approximation zero_mem_V)
open U
open scoped N.special_point_condition
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (prod_X_sub_C digit_weighted_with_piecewise_gamma E E_relates_diag_y0_diag_y e2_continuity eq_real_to_complex eigenvector_pm_and)
variable {D : data_bundle_almost_complex_lattice_automorphic} {y : vec_2 D.n ℝ}

theorem single_entry_nonneg {m : ℕ} (j i : Fin m) : 0 ≤ (Pi.single j 1 : vec_2 m ℝ) i := by by_cases e : i = j <;> simp [e]
def bounded_rational_scaling (y : vec_2 D.n ℝ) (v : vec_2 D.n ℂ) : ℝ := 𝐐[D, y] (re ∘ v) (re ∘ v) + 𝐐[D, y] (im ∘ v) (im ∘ v)
variable (hy : y ∈ D.X)
include hy
theorem complex_matrix_quadratic_bound {A B : sq_matrix D.n ℝ} {r : ℝ} (a : ∀ u, 𝐐[D, y] (A *ᵥ u) (A *ᵥ u) ≤ r * 𝐐[D, y] u u)
    (b : ∀ u, 𝐐[D, y] (B *ᵥ u) (B *ᵥ u) ≤ r * 𝐐[D, y] u u) (v : vec_2 D.n ℂ) :
    bounded_rational_scaling y ((A.map ofReal + I • B.map ofReal) *ᵥ v) ≤ 4 * r * bounded_rational_scaling y v := by
  have e1 : re ∘ ((A.map ofReal + I • B.map ofReal) *ᵥ v) = A *ᵥ (re ∘ v) - B *ᵥ (im ∘ v) := funext fun i => by
    simp [mulVec, dotProduct, Finset.sum_sub_distrib]
  have e2 : im ∘ ((A.map ofReal + I • B.map ofReal) *ᵥ v) = A *ᵥ (im ∘ v) + B *ᵥ (re ∘ v) := funext fun i => by
    simp [mulVec, dotProduct, Finset.sum_add_distrib]
  rw [bounded_rational_scaling, e1, e2, bounded_rational_scaling]
  linarith [(matrix_entry_bound_conjTranspose hy).f_subadditivity_property (A *ᵥ (re ∘ v)) (B *ᵥ (im ∘ v)), (matrix_entry_bound_conjTranspose hy).integral_add_strict (A *ᵥ (im ∘ v)) (B *ᵥ (re ∘ v)), a (re ∘ v), a (im ∘ v),
    b (re ∘ v), b (im ∘ v)]
theorem sigma_matrix_quadratic_bound (Z : vec_2 D.n ℝ) {r σ : ℝ} (s : σ ^ 2 = 1) (a : 𝐐[D, y] Z Z ≤ r) (b : 𝐐[D, y] Z Z ^ 2 ≤ r) (v : vec_2 D.n ℂ) :
    bounded_rational_scaling y (((σ : ℂ) • D.embed_right_real Z ^ 2 + I • D.embed_right_real Z) *ᵥ v) ≤ 4 * r * bounded_rational_scaling y v := by
  have := complex_matrix_quadratic_bound hy (A := σ • (ad D.L ℝ Z * ad D.L ℝ Z)) (B := ad D.L ℝ Z) (r := r) (fun u => by
    rw [smul_mulVec, N.A.quadratic_form_scalar_homogeneity_filtration_weight_decomposition, s, one_mul, ← mulVec_mulVec]
    exact ((matrix_entry_bound_conjTranspose hy).has_transition Z _).trans ((mul_le_mul_of_nonneg_left ((matrix_entry_bound_conjTranspose hy).has_transition Z u) ((matrix_entry_bound_conjTranspose hy).twisted_form_nonneg Z)).trans (by
      rw [← mul_assoc, ← sq]; exact mul_le_mul_of_nonneg_right b ((matrix_entry_bound_conjTranspose hy).twisted_form_nonneg u))))
    (fun u => ((matrix_entry_bound_conjTranspose hy).has_transition Z u).trans (mul_le_mul_of_nonneg_right a ((matrix_entry_bound_conjTranspose hy).twisted_form_nonneg u))) v
  rwa [show (σ • (ad D.L ℝ Z * ad D.L ℝ Z)).map ofReal = (σ : ℂ) • D.embed_right_real Z ^ 2 by
    rw [sq, N.matrix_regularity_and_sqrt.ad_map_eq, ← factorial_power_bound_inductive_growth_and_conjugacy_bounds]; ext; simp, ← N.matrix_regularity_and_sqrt.ad_map_eq] at this
theorem determinant_nonvanishing_phragmen_lindelof_decay {Z : vec_2 D.n ℝ} {ν : ℝ} (n : D.n + 1 ≤ ν) (h : 16 * ν ^ 2 * 𝐐[D, y] Z Z < 1) :
    (prod_X_sub_C (D.filter_add_step y) (D.e2 ((2 * I) • unit_conjugate Z))).det ≠ 0 := fun d => by
  obtain ⟨v, v0, e⟩ := exists_mulVec_eq_zero_iff.2 d
  have pp : ∀ u, D.filter_add_step y *ᵥ D.filter_add_step y *ᵥ u = D.filter_add_step y *ᵥ u := fun u => by rw [mulVec_mulVec, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.p_composition_eq_inter hy]
  rw [prod_X_sub_C, add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, ← mulVec_mulVec] at e
  have e1 := congrArg (D.filter_add_step y *ᵥ ·) e
  simp only [mulVec_add, mulVec_sub, pp, sub_self, add_zero, mulVec_zero] at e1
  rw [e1, zero_add, sub_eq_zero] at e
  rw [← e, show D.e2 ((2 * I) • unit_conjugate Z) = 1 + (2 : ℂ) • (((-1 : ℝ) : ℂ) • D.embed_right_real Z ^ 2 + I • D.embed_right_real Z) by
    rw [data_bundle_almost_complex_lattice_automorphic.e2, L.ad_smul_linear_bilinear_symplectic_bounds, smul_pow, mul_pow, I_sq, ← data_bundle_almost_complex_lattice_automorphic.embed_right_real]; push_cast; module, add_mulVec, one_mulVec, mulVec_add, ← e,
    smul_mulVec, mulVec_smul] at e1
  have n0 : (0 : ℝ) ≤ D.n := D.n.cast_nonneg
  have z := (matrix_entry_bound_conjTranspose hy).twisted_form_nonneg Z
  have q := quadratic_form_bound_on_lattice (L.X_mem_domain_of_L hy)
  have integer_matrix_one : 𝐐[D, y] Z Z ≤ 1 := by nlinarith [mul_nonneg z (show 0 ≤ ν ^ 2 - 1 by nlinarith)]
  have matrix_right_inverse := sigma_matrix_quadratic_bound hy Z (σ := -1) (by norm_num) le_rfl (by nlinarith) v
  generalize (((-1 : ℝ) : ℂ) • D.embed_right_real Z ^ 2 + I • D.embed_right_real Z) *ᵥ v = u at e1 matrix_right_inverse
  have matrix_left_inverse := sigma_matrix_quadratic_bound hy y (σ := 1) (r := ν ^ 2) (by norm_num) (by nlinarith)
    (pow_le_pow_left₀ ((matrix_entry_bound_conjTranspose hy).twisted_form_nonneg y) (by linarith) 2) u
  rw [show (((1 : ℝ) : ℂ) • D.embed_right_real y ^ 2 + I • D.embed_right_real y) *ᵥ u = v by
    rw [show ((1 : ℝ) : ℂ) • D.embed_right_real y ^ 2 + I • D.embed_right_real y = (-2 : ℂ) • D.filter_add_step y by rw [data_bundle_almost_complex_lattice_automorphic.filter_add_step]; push_cast; module, smul_mulVec]
    linear_combination (norm := module) (-1 : ℂ) • e1] at matrix_left_inverse
  have a := (matrix_entry_bound_conjTranspose hy).twisted_form_nonneg (re ∘ v)
  have b := (matrix_entry_bound_conjTranspose hy).twisted_form_nonneg (im ∘ v)
  have unit_shift_lemma : bounded_rational_scaling y v ≤ 0 := by
    have := matrix_left_inverse.trans (mul_le_mul_of_nonneg_left matrix_right_inverse (by positivity))
    nlinarith [add_nonneg a b, show bounded_rational_scaling y v = _ from rfl]
  rw [bounded_rational_scaling] at unit_shift_lemma
  exact v0 (funext fun i => Complex.ext (congrFun ((matrix_entry_bound_conjTranspose hy).q_vanishes_beyond_n (by linarith : 𝐐[D, y] (re ∘ v) (re ∘ v) = 0)) i)
    (congrFun ((matrix_entry_bound_conjTranspose hy).q_vanishes_beyond_n (by linarith : 𝐐[D, y] (im ∘ v) (im ∘ v) = 0)) i))
variable {a : D.cone_data_approximation_admissibility} {c : vec_2 a.m ℝ}
theorem norm_factorization_phragmen_lindelof_decay (ζ : ℂ) : ‖valuation_subring_compatibility_p_adic_valuation_galois_3 a c y ζ‖ = inner_product_of_Z_up D y * ‖(prod_X_sub_C (D.filter_add_step y) (G a c ζ)).det‖ := by
  rw [valuation_subring_compatibility_p_adic_valuation_galois_3, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.shift_identity_analytic_inverse_branch, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.iterated_sum_expansion, ← norm_mul, ← (E_relates_diag_y0_diag_y prod_pow_units property_N hy).det (E_relates_diag_y0_diag_y prod_pow_units property_N hy).digit_weighted_with_piecewise_gamma, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.conj_e2_equals_e2_neg_star, proj_second_component]
theorem preconnected_nonvanishing_implies_solution {S : Set ℂ} (p : IsPreconnected S) (z : 0 ∈ S) (h : ∀ ζ ∈ S, valuation_subring_compatibility_p_adic_valuation_galois_3 a c y (I * (2 * ζ.im : ℝ)) ≠ 0) :
    ∀ ζ ∈ S, ∃ x, is_fixed_point_condition D (G a c ζ) y x := by
  obtain ⟨C, _, b, -⟩ := (small_nats_distinct_mod_p_private D).2.2.2.2
  have cG : Continuous (G a c) := e2_continuity.comp (f := fun ζ : ℂ => a.cone_vector (ζ • unit_conjugate c)) (by simp only [exponential_linearity]; fun_prop)
  have matrix_conjugate : ∀ g, Continuous fun q => D.twisted_determinant (g * G a c q) y := fun g => continuous_iff_continuousAt.2 fun q => (analyticity_of_composed_evaluation a c g y q).continuousAt
  have w : Continuous fun q : ℂ × vec_2 D.n ℝ => unit_conjugate q.2 - G a c q.1 *ᵥ unit_conjugate y :=
    (eq_real_to_complex.comp continuous_snd).sub ((cG.comp continuous_fst).matrix_mulVec continuous_const)
  have cl : IsClosed {q : ℂ × vec_2 D.n ℝ | is_fixed_point_condition D (G a c q.1) y q.2} := ((L.lie_algebra_property_instance _ D.L _ D.mem).2.2.2.1.preimage
    continuous_snd).inter (isClosed_eq ((eigenvector_pm_and.comp continuous_snd).matrix_mulVec w) w)
  refine p.subset_of_closure_inter_subset (u := {ζ | ∃ x, is_fixed_point_condition D (G a c ζ) y x}) (isOpen_iff_mem_nhds.2 fun ζ ⟨x, t⟩ =>
    (co_exp_ad_eq_xi property_N galois_span hy (G_analytic_at a c ζ) (G_is_in_domain a c) t).1.mono fun q h => ⟨_, h⟩) ⟨0, z, y, (G_at_zero_is_one a c).symm ▸ N.matrix_regularity_and_sqrt.unit_one_diagonal hy⟩
    fun ζ ⟨m, s⟩ => ?_
  obtain ⟨u, u1, double_submodule_via_product⟩ := mem_closure_iff_seq_limit.1 m
  choose x t using u1
  have l1 : Tendsto (fun i => ‖valuation_subring_compatibility_p_adic_valuation_galois_3 a c y (I * (2 * (u i).im : ℝ))‖) atTop (𝓝 ‖valuation_subring_compatibility_p_adic_valuation_galois_3 a c y (I * (2 * ζ.im : ℝ))‖) :=
    ((((matrix_conjugate (proj_second_component D y)).comp (f := fun q : ℂ => I * (2 * q.im : ℝ)) (by fun_prop)).tendsto ζ).comp double_submodule_via_product).norm
  have p0 := norm_pos_iff.2 (h ζ s)
  have choice_q_H_pi_bound := ((((((matrix_conjugate 1).tendsto ζ).comp double_submodule_via_product).norm.pow 2).const_mul C).div l1 p0.ne').eventually_le_const (lt_add_one _)
  obtain ⟨x', -, φ, eval_alg_hom, alg_hom_def⟩ := tendsto_subseq_of_frequently_bounded (x := x) (Metric.isBounded_closedBall (x := 0))
    ((choice_q_H_pi_bound.and (l1.eventually_const_lt p0)).mono fun i k => mem_closedBall_zero_iff.2 (le_trans ((le_div_iff₀ k.2).2 (by
      rw [← abs_le_one_cases hy (t i), ← mul_assoc]
      simp only [Function.comp, one_mul]
      exact mul_le_mul_of_nonneg_right (b _ (t i).1).2.2.1 (sq_nonneg _))) k.1)).frequently
  exact ⟨x', cl.mem_of_tendsto ((double_submodule_via_product.comp eval_alg_hom.tendsto_atTop).prodMk_nhds alg_hom_def) (.of_forall fun i => t (φ i))⟩
theorem option_elim_position_map (c0 : ∀ j, 0 ≤ c j) (ζ : ℂ) (h : 0 ≤ ζ.im) : ∃ x, is_fixed_point_condition D (G a c ζ) y x :=
  a.pos (ζ • unit_conjugate c) (fun j => by simpa [unit_conjugate] using mul_nonneg h (c0 j)) y hy
omit hy

theorem zero_t : real_ranking_asymptotic := fun n => ⟨2048 * (n + 1) ^ 4, by positivity, fun D l a j s y hy s0 h => by
  have n0 : (0 : ℝ) ≤ D.n := D.n.cast_nonneg
  have n1 : (D.n : ℝ) + 1 ≤ n + 1 := by exact_mod_cast Nat.succ_le_succ l
  push_cast at h
  rw [quadratic_form_equals_bilinear] at h
  generalize (n : ℝ) + 1 = ν at h n1
  have weight_bound_mul : 0 < ν := by linarith
  have R : 2 * s ≤ 8 * ν * s := by nlinarith
  have T := preconnected_nonvanishing_implies_solution hy (a := a) (c := Pi.single j 1) (convex_halfSpace_im_gt (-(8 * ν * s))).isPreconnected
    (show -(8 * ν * s) < 0 by linarith) fun ζ (m : -(8 * ν * s) < ζ.im) => (le_total 0 ζ.im).elim
      (fun k => (option_elim_position_map hy (single_entry_nonneg j) _ (by simpa using k)).elim fun _ t => nonzero_phragmen_lindelof_decay hy t) fun k => by
        rw [← norm_ne_zero_iff, norm_factorization_phragmen_lindelof_decay hy, G, exponential_linearity, linear_combination_single_basis_phragmen_lindelof_decay, show (I * (2 * ζ.im : ℝ)) • unit_conjugate (int_to_real_matrix_map (a.N j)) =
          (2 * I) • unit_conjugate (ζ.im • int_to_real_matrix_map (a.N j)) from funext fun i => by simp only [unit_conjugate, Pi.smul_apply, smul_eq_mul]; push_cast; ring]
        refine mul_ne_zero (weight_positive_phragmen_lindelof_decay hy).ne' (norm_ne_zero_iff.2 (determinant_nonvanishing_phragmen_lindelof_decay hy n1 ?_))
        have := mul_le_mul_of_nonneg_right (show ζ.im ^ 2 ≤ (8 * ν * s) ^ 2 by nlinarith)
          (mul_nonneg (sq_nonneg ν) ((matrix_entry_bound_conjTranspose hy).twisted_form_nonneg (int_to_real_matrix_map (a.N j))))
        rw [N.A.quadratic_form_scalar_homogeneity_filtration_weight_decomposition]
        linarith
  have T' : ∀ z : ℂ, -2 * s < z.im → _ := fun z m => inverse_branch_satisfies_equation (T z (show -(8 * ν * s) < z.im by linarith))
  refine ⟨fun z => inverse_branch_def y (G a (Pi.single j 1) z), fun t => ‖valuation_subring_compatibility_p_adic_valuation_galois_3 a (Pi.single j 1) y (I * (2 * t : ℝ))‖ / inner_product_of_Z_up D y,
    (cone_constant_one_identity hy j).atTop_div_const (weight_positive_phragmen_lindelof_decay hy), ?_, fun f hf z m => (analyticity_of_composed_function hy (T' z m) hf).differentiableAt.differentiableWithinAt,
    fun z m => ⟨(G_single_coefficient a j z).subst (motive := fun g => is_fixed_point_condition D g y _) (T' z m), by
      rw [← G_single_coefficient, abs_le_one_cases hy (T' z m), div_mul_cancel₀ _ (weight_positive_phragmen_lindelof_decay hy).ne']⟩⟩
  obtain ⟨δ, δ0, e⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * ν = 1 / 4 := ⟨1 / (4 * ν), by positivity, by field_simp⟩
  have intermediate_field_witness : δ ≤ 1 := by nlinarith
  have k := norm_inequality_via_pointwise_bound hy T (u := 0) (v := I * (2 * -s : ℝ)) (t := 1 + -δ) (by linarith) (by linarith) fun r m => by
    have m : r.im ≤ -(8 * ν * s) := not_lt.1 m
    have matrix_right_inverse := norm_sub_norm_le r (I * (2 * -s : ℝ))
    have matrix_left_inverse := mul_le_mul_of_nonneg_left (((le_neg.1 m).trans (neg_le_abs _)).trans (abs_im_le_norm r)) δ0.le
    rw [norm_mul, norm_I, norm_real, Real.norm_of_nonpos (by linarith), norm_sub_rev] at matrix_right_inverse
    rw [zero_sub, norm_neg]
    linarith [congrArg (· * s) e]
  rw [norm_at_zero_equals] at k
  refine (le_div_iff₀ (weight_positive_phragmen_lindelof_decay hy)).2 (le_trans (mul_le_mul_of_nonneg_right (le_trans ?_ (one_add_mul_le_pow (by linarith) _))
    (weight_positive_phragmen_lindelof_decay hy).le) k)
  push_cast
  nlinarith⟩
theorem main_implication_two_phragmen_lindelof_decay : main_implication_analytic := fun _ _ _ => zero_t

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.H
