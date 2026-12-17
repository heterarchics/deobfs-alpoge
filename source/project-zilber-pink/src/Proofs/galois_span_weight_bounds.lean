import Proofs.quadratic_form_pow_bounds
import Proofs.graded_zmod_vanishing
import Proofs.bounded_function_subalgebra
import Proofs.continuity_lie_algebra_maps
import Proofs.conjugate_transpose_identities
import Proofs.arc_relation_property
import Proofs.lie_algebra_ad_stability
import Proofs.lie_commutator_heights
import Proofs.pp_radical_adjoint_eigenvalues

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

theorem property_N : N.structural_axioms := L.eventual_algebraicity_holds
theorem prod_pow_units : N.arc_relation_property := L.arc_relation_property_instance
theorem galois_span : N.spectral_data_statement := almost_complex_lattice_automorphic.N.conjugate_transpose_eigenvalue.jet_universe_contains_special_set prod_pow_units property_N
theorem small_nats_distinct_mod_p_private : image_density_property := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.exists_cone_decomposition prod_pow_units property_N L.lie_algebra_property_instance L.lie_instance L.homogeneous_polynomial_extension_holds L.lie_tower_existence_property

theorem polynomial_norm_inequality (p : Polynomial ℂ) {a b : ℂ} {t : ℝ} {m : ℕ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (d : p.natDegree ≤ m)
    (h : ∀ r, p.eval r = 0 → t * ‖a - r‖ ≤ ‖b - r‖) : t ^ m * ‖p.eval a‖ ≤ ‖p.eval b‖ := by
  have k : ∀ s : Multiset ℂ, (∀ r ∈ s, t * ‖a - r‖ ≤ ‖b - r‖) →
      t ^ s.card * ‖(s.map (a - ·)).prod‖ ≤ ‖(s.map (b - ·)).prod‖ := fun s => by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons r s ih =>
      intro h
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, norm_mul, norm_mul, Multiset.card_cons,
        pow_succ', mul_mul_mul_comm]
      exact mul_le_mul (h r (Multiset.mem_cons_self _ _)) (ih fun a m => h a (Multiset.mem_cons_of_mem m)) (by positivity)
        (norm_nonneg _)
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots, (IsAlgClosed.splits p).eval_eq_prod_roots, norm_mul, norm_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one t0 t1 (p.card_roots'.trans d))
    (norm_nonneg _)).trans (k _ fun r m => h r (Polynomial.isRoot_of_mem_roots m))) (norm_nonneg _)
open Polynomial in
theorem det_is_polynomial {n : ℕ} (A B E : sq_matrix n ℂ) : ∃ p : ℂ[X], p.natDegree ≤ n * 2 ∧ ∀ ζ, p.eval ζ = (A + ζ • B + ζ ^ 2 • E).det := by
  refine ⟨(of fun i j => C (E i j) * X ^ 2 + C (B i j) * X + C (A i j)).det, ?_, fun ζ => ?_⟩
  · rw [det_apply']
    refine natDegree_sum_le_of_forall_le _ _ fun σ _ => natDegree_mul_le.trans ?_
    rw [natDegree_intCast, zero_add]
    exact (natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 2 fun i _ => natDegree_quadratic_le).trans (by simp))
  · refine (RingHom.map_det (evalRingHom ζ) _).trans (congrArg det (Matrix.ext fun i j => ?_))
    simp
    ring

variable {D : data_bundle_almost_complex_lattice_automorphic} {x y : vec_2 D.n ℝ} {f : vec_2 D.n ℝ → ℂ} {k : ℕ} {ζ : ℂ} {γ : gl_int D.n}
theorem weight_positive_phragmen_lindelof_decay (h : x ∈ D.X) : 0 < inner_product_of_Z_up D x := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.positive_galois_analytic_approximation prod_pow_units property_N h
theorem weight_at_most_one (h : x ∈ D.X) : inner_product_of_Z_up D x ≤ 1 := let ⟨_, _, c, _⟩ := (small_nats_distinct_mod_p_private D).2.2.2.2; (c x h).2.1
theorem tensor_nonzero (hx : x ∈ D.X) (hy : y ∈ D.X) : D.twisted_determinant (proj_second_component D x) y ≠ 0 := fun c => (mul_pos (weight_positive_phragmen_lindelof_decay hx) (weight_positive_phragmen_lindelof_decay hy)).ne' (by
  rw [← matrix_entrywise_analytic_complex_structure_analytic_matrices.P.equiv_extension_pointwise_iff prod_pow_units property_N hx hy, c, norm_zero, zero_pow two_ne_zero, mul_zero])
theorem membership_implies_condition {M : ℕ} (h : γ ∈ D.tag_of M) : preserves_structure D.L D.y₀ γ := (((L.field_property_instance D M).1 γ).1 h).1
theorem weight_function_nonneg_phragmen_lindelof_decay : 0 ≤ p_adic_norm_formula D k f y := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
theorem norm_sq_of_G_eq_j_times_v : p_adic_norm_formula D k f y ^ 2 = ‖f y‖ ^ 2 * inner_product_of_Z_up D y ^ k := by
  rw [p_adic_norm_formula, mul_pow, Real.sq_sqrt (x := inner_product_of_Z_up D y ^ k) (pow_nonneg (norm_nonneg _) _)]
theorem ball_bounds (h : y ∈ D.X) : p_adic_norm_formula D k f y ≤ ‖f y‖ :=
  mul_le_of_le_one_right (norm_nonneg _) (Real.sqrt_le_one.2 (pow_le_one₀ (weight_positive_phragmen_lindelof_decay h).le (weight_at_most_one h)))
theorem equivariant_value_invariance (h : preserves_structure D.L D.y₀ γ) (hy : y ∈ D.X) (e : ‖f (multiplicative_action_instance γ y)‖ = ‖D.twisted_determinant (integer_cast_bound_at_level D γ) y‖ ^ k * ‖f y‖) :
    p_adic_norm_formula D k f (multiplicative_action_instance γ y) = p_adic_norm_formula D k f y := (sq_eq_sq₀ weight_function_nonneg_phragmen_lindelof_decay weight_function_nonneg_phragmen_lindelof_decay).1 (by
  rw [norm_sq_of_G_eq_j_times_v, norm_sq_of_G_eq_j_times_v, e, ← (vector_x small_nats_distinct_mod_p_private h hy).2.2]; ring)
theorem factorial_power_bound_inductive_growth_and_conjugacy_bounds {n : ℕ} (A B : sq_matrix n ℝ) : (A * B).map ofReal = A.map ofReal * B.map ofReal := Matrix.map_mul (f := ofRealHom)
theorem map_ofReal_preserves {g : sq_matrix D.n ℝ} (h : is_good_transform D g) : is_good_transform D (g.map ofReal) := ⟨(ofRealHom.map_det g).subst (h.1.map ofRealHom), fun x => by
  obtain ⟨u, v, rfl⟩ : ∃ u v, x = unit_conjugate u + I • unit_conjugate v := ⟨re ∘ x, im ∘ x, funext fun i => by simp [unit_conjugate, mul_comm I]⟩
  simp only [L.ad_additive_adjoint_structure_constants, L.ad_smul_linear_bilinear_symplectic_bounds, mulVec_add, mulVec_smul, ← L.mat_vec_mul_commutes_real_embedding, L.ad_complex_lifts_real, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
    ← factorial_power_bound_inductive_growth_and_conjugacy_bounds, h.2]⟩
theorem integer_vector_coeq_real {n : ℕ} (v : vec_2 n ℤ) : int_to_real_matrix_map v = fun i => (v i : ℝ) := funext fun _ => Rat.cast_intCast _
def exp_quadratic_approx (Z : vec_2 D.n ℝ) : sq_matrix D.n ℝ := 1 + ad D.L ℝ Z + (2⁻¹ : ℝ) • ad D.L ℝ Z ^ 2
theorem e2_of_vmap_eq_exp_approx (Z : vec_2 D.n ℝ) : D.e2 (unit_conjugate Z) = (exp_quadratic_approx Z).map ofReal := by
  change _ = ofRealHom.mapMatrix _
  rw [exp_quadratic_approx, map_add, map_add, map_one, data_bundle_almost_complex_lattice_automorphic.e2, show ad D.L ℂ (unit_conjugate Z) = ofRealHom.mapMatrix (ad D.L ℝ Z) from L.ad_complex_lifts_real Z, ← map_pow]
  congr 1
  ext
  simp
theorem exp_approx_action_on_vector (Z v : vec_2 D.n ℝ) : exp_quadratic_approx Z *ᵥ v = v + ⁅Z, v⁆ + (2⁻¹ : ℝ) • ⁅Z, ⁅Z, v⁆⁆ := by
  rw [exp_quadratic_approx, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec]; rfl

variable (a : D.cone_data_approximation_admissibility) (c : vec_2 a.m ℝ)
def local_index_type : vec_2 D.n ℝ := ∑ j, c j • int_to_real_matrix_map (a.N j)
def G (ζ : ℂ) : sq_matrix D.n ℂ := D.e2 (a.cone_vector (ζ • unit_conjugate c))
def valuation_subring_compatibility_p_adic_valuation_galois_3 (x : vec_2 D.n ℝ) (ζ : ℂ) : ℂ := D.twisted_determinant (proj_second_component D x * G a c ζ) x
def normalized_ratio_power (k : ℕ) (f : vec_2 D.n ℝ → ℂ) (x : vec_2 D.n ℝ) (ζ : ℂ) : ℂ := f (inverse_branch_def x (G a c ζ)) / D.twisted_determinant (G a c ζ) x ^ k
theorem exponential_linearity (ζ : ℂ) : a.cone_vector (ζ • unit_conjugate c) = ζ • unit_conjugate (local_index_type a c) := by
  ext i; simp [data_bundle_almost_complex_lattice_automorphic.cone_data_approximation_admissibility.cone_vector, local_index_type, unit_conjugate, integer_vector_coeq_real, Finset.mul_sum, mul_assoc]
theorem linear_combination_single_basis_phragmen_lindelof_decay (j : Fin a.m) : local_index_type a (Pi.single j 1) = int_to_real_matrix_map (a.N j) := by simp [local_index_type, Pi.single_apply]
theorem G_single_coefficient (j : Fin a.m) (ζ : ℂ) : G a (Pi.single j 1) ζ = D.e2 (a.cone_vector (Pi.single j ζ)) :=
  congrArg (fun z => D.e2 (a.cone_vector z)) (funext fun i => by by_cases e : i = j <;> simp [unit_conjugate, e])
theorem G_is_in_domain (ζ : ℂ) : is_good_transform D (G a c ζ) := e2_is_unit property_N a _
theorem g_additive_in_gamma (ζ ζ' : ℂ) : G a c (ζ + ζ') = G a c ζ * G a c ζ' := by rw [G, add_smul, (property_N D).2.1]; rfl
theorem G_at_zero_is_one : G a c 0 = 1 := by rw [G, exponential_linearity, zero_smul, e2_at_zero_is_one]
theorem G_quadratic_expansion (ζ : ℂ) : G a c ζ = 1 + ζ • D.embed_right_real (local_index_type a c) + ζ ^ 2 • (2 : ℂ)⁻¹ • D.embed_right_real (local_index_type a c) ^ 2 := by
  rw [G, exponential_linearity, data_bundle_almost_complex_lattice_automorphic.e2, L.ad_smul_linear_bilinear_symplectic_bounds, smul_pow, smul_comm]; rfl
theorem G_analytic_at (p : ℂ) : matrix_entrywise_polynomial_growth_bound (analytic_at_subalgebra_matrix_regularity_and_sqrt p) (G a c) :=
  is_polynomial_function_analytic_geometry_and_lie_algebra.e2 (D := D) (is_polynomial_function_analytic_geometry_and_lie_algebra.cluster_set_def (c := fun ζ : ℂ => ζ • unit_conjugate c) (analytic_at_iff_subalgebra_membership.2 (analyticAt_id.smul analyticAt_const)) _)
theorem G_real_coe_incidence (s : ℝ) : G a c s = (exp_quadratic_approx (s • local_index_type a c)).map ofReal := by
  rw [G, exponential_linearity, ← e2_of_vmap_eq_exp_approx]; congr 1; ext; simp [unit_conjugate]
theorem power_product_le_lambda_scaled_exponent (j : Fin a.m) : ∃ γ ∈ D.tag_of 3, ∀ i : ℕ, integer_cast_bound_at_level D (γ ^ i) = G a (Pi.single j 1) ((6 * i : ℝ) : ℂ) := by
  obtain ⟨γ, g1, -, eta2_over_eta3_cubed⟩ := indicator_nnreal_module_map_teichmuller property_N a 3 (Pi.single j 1)
  refine ⟨γ, g1, fun i => ?_⟩
  induction i with
  | zero => rw [pow_zero, Nat.cast_zero, mul_zero, ofReal_zero, G_at_zero_is_one]; exact L.gl_int_to_matrix_R_one
  | succ i ih =>
    rw [pow_succ, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.int_matrix_mul_compat_complex, ih, Nat.cast_succ, mul_add, ofReal_add, g_additive_in_gamma, G_single_coefficient a j (6 * 1 : ℝ), eta2_over_eta3_cubed]
    refine congrArg (fun z => _ * D.e2 (a.cone_vector z)) (funext fun i => ?_)
    by_cases e : i = j
    · simp [e]; norm_num
    · simp [e]
theorem analyticity_of_composed_evaluation (g : sq_matrix D.n ℂ) (x : vec_2 D.n ℝ) (p : ℂ) : AnalyticAt ℂ (fun q => D.twisted_determinant (g * G a c q) x) p :=
  family_in_subalgebra ((matrix_entrywise_polynomial_growth_bound.const g).mul (G_analytic_at a c p)) x
theorem polynomial_interpolation_bound (x : vec_2 D.n ℝ) : ∃ p : Polynomial ℂ, p.natDegree ≤ D.n * 2 ∧ ∀ ζ, p.eval ζ = valuation_subring_compatibility_p_adic_valuation_galois_3 a c x ζ := by
  refine (det_is_polynomial (D.filter_add_step D.y₀ * proj_second_component D x * D.e2 (D.co D.y₀ x) * D.filter_add_step D.y₀ + (1 - D.filter_add_step D.y₀))
    (D.filter_add_step D.y₀ * proj_second_component D x * D.embed_right_real (local_index_type a c) * D.e2 (D.co D.y₀ x) * D.filter_add_step D.y₀)
    (D.filter_add_step D.y₀ * proj_second_component D x * ((2 : ℂ)⁻¹ • D.embed_right_real (local_index_type a c) ^ 2) * D.e2 (D.co D.y₀ x) * D.filter_add_step D.y₀)).imp fun p h => ⟨h.1, fun ζ => ?_⟩
  rw [h.2, valuation_subring_compatibility_p_adic_valuation_galois_3, data_bundle_almost_complex_lattice_automorphic.twisted_determinant, G_quadratic_expansion]
  simp only [mul_add, add_mul, mul_one, mul_smul_comm, smul_mul_assoc, mul_assoc]
  congr 1
  abel
theorem norm_at_zero_equals : ‖valuation_subring_compatibility_p_adic_valuation_galois_3 a c x 0‖ = inner_product_of_Z_up D x := by rw [valuation_subring_compatibility_p_adic_valuation_galois_3, G_at_zero_is_one, mul_one, matrix_entrywise_analytic_complex_structure_analytic_matrices.inner_product_of_Z_up]
variable (hx : x ∈ D.X)
include hx
theorem eigenvector_property_of_scaled_map (s : ℝ) : is_fixed_point_condition D (G a c s) x (exp_quadratic_approx (s • local_index_type a c) *ᵥ x) := by
  obtain ⟨y, t⟩ := a.pos ((s : ℂ) • unit_conjugate c) (fun j => by simp [unit_conjugate]) x hx
  have t' : is_fixed_point_condition D (G a c s) x y := t
  have e := real_inverse_unique (G_real_coe_incidence a c s ▸ t')
  rwa [← e]
theorem nonvanishing_commutator (j : Fin a.m) : ⁅int_to_real_matrix_map (a.N j), x⁆ ≠ 0 := fun h => by
  have h3 : ad D.L ℝ x *ᵥ int_to_real_matrix_map (a.N j) = 0 := by rw [L.ad_antisymmetric_simultaneous_diagonalization_lie, neg_eq_zero]; exact h
  have h4 := (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.scaled_y0 hx).2.dotProduct_mulVec_pos (x := int_to_real_matrix_map (a.N j)) fun e => a.ind.ne_zero j (funext fun i =>
    Int.cast_eq_zero.1 (congrFun ((integer_vector_coeq_real _).symm.trans e) i))
  rw [star_trivial, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, h3,
    mulVec_zero, smul_zero, add_zero, dotProduct_neg, L.ad_trace_bilinear_form, (isNilpotent_trace_of_isNilpotent ⟨2, by
      rw [sq, ← mul_assoc, integer_vector_coeq_real, matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.ad_int_cast_ring_hom_map, ← map_mul, ← map_mul, (a.mapped_G_satisfies_condition j j j).2, map_zero, zero_mul]⟩).eq_zero,
    neg_zero] at h4
  exact lt_irrefl _ h4
theorem at_zero_equals_f : normalized_ratio_power a c k f x 0 = f x := by
  rw [normalized_ratio_power, G_at_zero_is_one, trace_via_single_entries property_N hx N.matrix_regularity_and_sqrt.one_is_in_domain (N.matrix_regularity_and_sqrt.unit_one_diagonal hx), matrix_entrywise_analytic_complex_structure_analytic_matrices.P.unit_element_one small_nats_distinct_mod_p_private hx, one_pow, div_one]
variable {a c}
theorem analytic_continuation_imaginary_axis (h : ∃ y, is_fixed_point_condition D (G a c (I * ζ.im)) x y) : ∃ y, is_fixed_point_condition D (G a c ζ) x y := h.elim fun y t => ⟨_, by
  have := (hom_composition_action property_N hx (G_is_in_domain a c _) t (G_is_in_domain a c ζ.re)).1 (eigenvector_property_of_scaled_map a c t.1 _)
  rwa [← g_additive_in_gamma, mul_comm I, re_add_im] at this⟩
section
variable (t : is_fixed_point_condition D (G a c ζ) x y)
include t
theorem abs_le_one_cases : inner_product_of_Z_up D y * ‖D.twisted_determinant (G a c ζ) x‖ ^ 2 = ‖valuation_subring_compatibility_p_adic_valuation_galois_3 a c x (I * (2 * ζ.im : ℝ))‖ := (norm_identity_upper_half_plane property_N a small_nats_distinct_mod_p_private (z := ζ • unit_conjugate c) hx t).trans (by
  rw [valuation_subring_compatibility_p_adic_valuation_galois_3, G, show -star (ζ • unit_conjugate c) + ζ • unit_conjugate c = (I * (2 * ζ.im : ℝ)) • unit_conjugate c by
    ext j; apply Complex.ext <;> simp [unit_conjugate, two_mul, add_mul]])
theorem jacobian_nonzero_on_domain : D.twisted_determinant (G a c ζ) x ≠ 0 := ((small_nats_distinct_mod_p_private D).1 _ (G_is_in_domain a c ζ) x hx y t).1
theorem j_cocycle_multiplicative (g : sq_matrix D.n ℂ) : D.twisted_determinant (g * G a c ζ) x = D.twisted_determinant g y * D.twisted_determinant (G a c ζ) x := ((small_nats_distinct_mod_p_private D).1 _ (G_is_in_domain a c ζ) x hx y t).2.1 g
theorem nonzero_phragmen_lindelof_decay : valuation_subring_compatibility_p_adic_valuation_galois_3 a c x ζ ≠ 0 := (j_cocycle_multiplicative hx t _).trans_ne (mul_ne_zero (tensor_nonzero hx t.1) (jacobian_nonzero_on_domain hx t))
theorem analyticity_of_composed_function (h : D.smooth_decay_condition f) : AnalyticAt ℂ (fun q => f (inverse_branch_def x (G a c q))) ζ :=
  let ⟨e, _, b⟩ := co_exp_ad_eq_xi property_N galois_span hx (G_analytic_at a c ζ) (G_is_in_domain a c) t; analytic_composition_real_to_complex h (e.mono fun _ h => h.1) b
theorem analyticity_of (h : D.smooth_decay_condition f) : AnalyticAt ℂ (normalized_ratio_power a c k f x) ζ := (analyticity_of_composed_function hx t h).div
  (AnalyticAt.pow (f := fun q => D.twisted_determinant (G a c q) x) (family_in_subalgebra (G_analytic_at a c ζ) x) k) (pow_ne_zero _ (jacobian_nonzero_on_domain hx t))
theorem norm_power_identity_phragmen_lindelof_decay : ‖normalized_ratio_power a c k f x ζ‖ ^ 2 * ‖valuation_subring_compatibility_p_adic_valuation_galois_3 a c x (I * (2 * ζ.im : ℝ))‖ ^ k = p_adic_norm_formula D k f y ^ 2 := by
  have := norm_ne_zero_iff.2 (jacobian_nonzero_on_domain hx t)
  rw [← abs_le_one_cases hx t, normalized_ratio_power, trace_via_single_entries property_N hx (G_is_in_domain a c ζ) t, norm_sq_of_G_eq_j_times_v, norm_div, norm_pow, mul_pow, div_pow, pow_right_comm _ 2 k]
  field_simp
theorem periodicity_of_phragmen_lindelof_decay (h : preserves_structure D.L D.y₀ γ) {p : ℂ} (e : integer_cast_bound_at_level D γ = G a c p) (l : f (multiplicative_action_instance γ y) = D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ k * f y) :
    normalized_ratio_power a c k f x (ζ + p) = normalized_ratio_power a c k f x ζ := by
  have := (hom_composition_action property_N hx (G_is_in_domain a c ζ) t (gamma_decomposition_galois_analytic_approximation h).1).1 ((gamma_decomposition_galois_analytic_approximation h).2.2 y t.1)
  rw [normalized_ratio_power, normalized_ratio_power, add_comm, g_additive_in_gamma, ← e, trace_via_single_entries property_N hx (N.matrix_regularity_and_sqrt.unit_product (gamma_decomposition_galois_analytic_approximation h).1 (G_is_in_domain a c ζ)) this, trace_via_single_entries property_N hx (G_is_in_domain a c ζ) t,
    j_cocycle_multiplicative hx t, l, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ (vector_x small_nats_distinct_mod_p_private h t.1).1)]
theorem reduce_mod_n_eq_map : t_pow_r_eq D y x * ‖valuation_subring_compatibility_p_adic_valuation_galois_3 a c x ζ‖ ^ 2 = inner_product_of_Z_up D x * ‖valuation_subring_compatibility_p_adic_valuation_galois_3 a c x (I * (2 * ζ.im : ℝ))‖ := by
  have := norm_ne_zero_iff.2 (tensor_nonzero hx t.1)
  rw [← abs_le_one_cases hx t, valuation_subring_compatibility_p_adic_valuation_galois_3, j_cocycle_multiplicative hx t, t_pow_r_eq, norm_mul]
  field_simp
end
theorem norm_inequality_via_pointwise_bound {S : Set ℂ} (T : ∀ ζ ∈ S, ∃ y, is_fixed_point_condition D (G a c ζ) x y) {u v : ℂ} {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (h : ∀ r ∉ S, t * ‖u - r‖ ≤ ‖v - r‖) : t ^ (D.n * 2) * ‖valuation_subring_compatibility_p_adic_valuation_galois_3 a c x u‖ ≤ ‖valuation_subring_compatibility_p_adic_valuation_galois_3 a c x v‖ := by
  obtain ⟨p, d, e⟩ := polynomial_interpolation_bound a c x
  rw [← e, ← e]
  exact polynomial_norm_inequality p t0 t1 d fun r z => h r fun m => (T r m).elim fun _ t => nonzero_phragmen_lindelof_decay hx t ((e r).symm.trans z)
theorem norm_monotone_on_imaginary_axis (T : ∀ ζ : ℂ, 0 ≤ ζ.im → ∃ y, is_fixed_point_condition D (G a c ζ) x y) {s t : ℝ} (s0 : 0 ≤ s) (l : s ≤ t) :
    ‖valuation_subring_compatibility_p_adic_valuation_galois_3 a c x (I * s)‖ ≤ ‖valuation_subring_compatibility_p_adic_valuation_galois_3 a c x (I * t)‖ := by
  have := norm_inequality_via_pointwise_bound hx (S := {ζ | 0 ≤ ζ.im}) T (u := I * s) (v := I * t) zero_le_one le_rfl fun r m => by
    have m : r.im < 0 := not_le.1 m
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, I_mul_re, I_mul_im, ofReal_re, ofReal_im]
    nlinarith
  rwa [one_pow, one_mul] at this
theorem cone_constant_one_identity (j : Fin a.m) : Tendsto (fun t : ℝ => ‖valuation_subring_compatibility_p_adic_valuation_galois_3 a (Pi.single j 1) x (I * (2 * t : ℝ))‖) atTop atTop := by
  obtain ⟨p, -, hp⟩ := polynomial_interpolation_bound a (Pi.single j 1) x
  have d : 0 < p.degree := not_le.1 fun h => nonvanishing_commutator a hx j (by
    have fix : ∀ s : ℝ, x = exp_quadratic_approx (s • int_to_real_matrix_map (a.N j)) *ᵥ x := fun s => by_contra fun c => by
      have t := eigenvector_property_of_scaled_map a (Pi.single j 1) hx s
      have e := reduce_mod_n_eq_map hx t
      have e2 : ∀ ζ, ‖valuation_subring_compatibility_p_adic_valuation_galois_3 a (Pi.single j 1) x ζ‖ = inner_product_of_Z_up D x := fun ζ => by
        rw [← norm_at_zero_equals a (Pi.single j 1), ← hp, ← hp, Polynomial.eq_C_of_degree_le_zero h]; simp
      rw [linear_combination_single_basis_phragmen_lindelof_decay] at t e
      rw [e2, e2, ← sq, mul_eq_right₀ (pow_pos (weight_positive_phragmen_lindelof_decay hx) 2).ne', t_pow_r_eq, div_eq_one_iff_eq
        (pow_ne_zero _ (norm_ne_zero_iff.2 (tensor_nonzero hx t.1))), mul_comm] at e
      exact ((small_nats_distinct_mod_p_private D).2.2.2.1 x hx _ t.1 c).ne e
    have h1 := fix 1
    have h2 := fix (-1)
    simp only [exp_approx_action_on_vector, smul_lie, lie_smul] at h1 h2
    linear_combination (norm := module) (2⁻¹ : ℝ) • h2 - (2⁻¹ : ℝ) • h1)
  simp only [← hp]
  exact p.tendsto_norm_atTop d (by
    simp only [norm_mul, norm_I, norm_real, one_mul]
    exact tendsto_norm_atTop_atTop.const_mul_atTop (by simp))

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.H
