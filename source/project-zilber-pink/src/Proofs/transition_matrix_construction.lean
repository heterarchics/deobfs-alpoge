import Proofs.analytic_growth_bounds_2
import Proofs.idempotent_annihilation
import Proofs.jacobian_inverse_subalgebra

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.analytic_diophantine_approximation.symplectic_change_of_basis
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L Matrix Complex Filter Topology
open almost_complex_lattice_automorphic.group_action_analytic_solution (twisted_discriminant fderiv_x_eq_matrix_vec_mul)
open almost_complex_lattice_automorphic.galois_descent_framework.matrix_flow_and_coordinate_transform (pm_y0_B_v_eq_B_v multiplicative_map_preserves_nilpotent)
variable {D : data_bundle_almost_complex_lattice_automorphic} (K : galois_descent_framework.matrix_inverse_data D) (t : Fin K.N → (Fin K.N → ℂ) → ℂ) (e Ψ : sq_matrix D.n ℂ) (v : Fin K.N → ℂ)

def matrix_map_subtype : Fin K.N → ℂ := ∑ i, matrix_fderiv (twisted_discriminant t) v ((twisted_discriminant t v)⁻¹ᵀ i) i
def etale_and_subring : vec_2 D.n ℂ := term_soudpy K *ᵥ (2 : ℂ) • matrix_map_subtype K t v
def e2_product_positive : sq_matrix D.n ℂ := D.e2 (K.B *ᵥ v) * D.e2 (etale_and_subring K t v)
def e2_product_negative : sq_matrix D.n ℂ := D.e2 (-etale_and_subring K t v) * D.e2 (-(K.B *ᵥ v))
def e2_matrix_product : decision_tree_structure D (Fin K.N) := D.e2 (K.B *ᵥ v) * (term_soudpy K * (twisted_discriminant t v)ᵀ)
def dominates_via := exists_renaming_subgroup K e (e2_product_positive K t v) (twisted_discriminant t v) (twisted_discriminant t v)⁻¹
def extended_transition_def := dual_block_matrix_construction K e Ψ (e2_product_positive K t v) (e2_product_negative K t v) (twisted_discriminant t v) (twisted_discriminant t v)⁻¹
def saturation_set (r : Fin K.N) := extended_transition_def K t e Ψ v * matrix_fderiv (dominates_via K t e) v ((twisted_discriminant t v)⁻¹ᵀ r)
variable {t e Ψ v} {d : Fin K.N → ℂ}
omit K in
theorem e2_product_one {x : vec_2 D.n ℂ} (h : ad D.L ℂ x ^ 3 = 0) : D.e2 x * D.e2 (-x) = 1 := by
  rw [pow_three] at h
  simp only [data_bundle_almost_complex_lattice_automorphic.e2, ad_negation_simultaneous_diagonalization_lie, pow_two, add_mul, mul_add, neg_mul, mul_neg, neg_neg, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
    mul_assoc, h, mul_zero]
  module
theorem ad_action_nilpotent_on_join (u : Fin K.N → ℂ) : ad D.L ℂ (term_soudpy K *ᵥ u) ^ 3 = 0 := matrix_bilinear_form_injective fun a b => by
  rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec, zero_mulVec]
  exact congrArg _ (group_action_analytic_solution.polynomial_data_structure.W_cubed_zero (E := (D.embed_right_real D.y₀).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) I_mul_I (group_action_analytic_solution.polynomial_data_structure.uniform_ball D.mem)
    (group_action_analytic_solution.polynomial_data_structure.shift (mulvec_eq_I_smul K u)) b)
theorem ad_orthogonality_2 (u : Fin K.N → ℂ) : ad D.L ℂ (term_soudpy K *ᵥ u) * term_soudpy K = 0 ∧ K.A * ad D.L ℂ (term_soudpy K *ᵥ u) = 0 := by
  have a : ad D.L ℂ (term_soudpy K *ᵥ u) * term_soudpy K = 0 := by
    have := matrix_mul_right_cancel (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.ad_orthogonality matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V (mulvec_eq_I_smul K u)) (term_soudpy K)
    rwa [proj_y0_mul_eq, Matrix.zero_mul] at this
  refine ⟨a, ?_⟩
  rw [← transpose_L_eq_A, Matrix.mul_assoc, ← neg_neg (transpose_relation D.L ℂ * _), ← ad_transpose_anti_commute, Matrix.mul_neg, ← Matrix.mul_assoc, ← transpose_mul, a]
  simp
theorem transition_factorization : e2_product_positive K t v * term_soudpy K = D.e2 (K.B *ᵥ v) * term_soudpy K ∧ K.A * e2_product_negative K t v = K.A * D.e2 (-(K.B *ᵥ v)) := by
  obtain ⟨a, b⟩ := ad_orthogonality_2 K ((2 : ℂ) • matrix_map_subtype K t v)
  refine ⟨?_, ?_⟩
  · rw [e2_product_positive, Matrix.mul_assoc]; congr 1
    simp only [data_bundle_almost_complex_lattice_automorphic.e2, etale_and_subring, sq, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc, a, Matrix.mul_zero, smul_zero, add_zero]
  · rw [e2_product_negative, ← Matrix.mul_assoc]; congr 1
    simp only [data_bundle_almost_complex_lattice_automorphic.e2, etale_and_subring, sq, ad_negation_simultaneous_diagonalization_lie, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, neg_mul_neg, Matrix.mul_neg, matrix_mul_right_cancel b, b,
      Matrix.zero_mul, smul_zero, add_zero, neg_zero]
theorem derivative_e2_linear : matrix_entrywise_differentiable_analytic_growth_bounds_2 (fun w => ad D.L ℂ (K.B *ᵥ w)) v ∧ matrix_fderiv (fun w => ad D.L ℂ (K.B *ᵥ w)) v d = ad D.L ℂ (K.B *ᵥ d) := by
  have h := fun i j => (LinearMap.toContinuousLinearMap ((entryLinearMap ℂ ℂ i j).comp ((ad_linear_map_simultaneous_diagonalization_lie D.L ℂ).comp K.B.mulVecLin))).hasFDerivAt
    (x := v)
  exact ⟨fun i j => (h i j).differentiableAt, Matrix.ext fun i j => congrArg (· d) (h i j).fderiv⟩
theorem evaluate_group_homomorphism_at_point {f : (Fin K.N → ℂ) → Fin K.N → ℂ} (relation_monotone_zero_level : DifferentiableAt ℂ f v) (dt : ∀ b, DifferentiableAt ℂ (t b) (f v))
    (i : ∀ᶠ w in 𝓝 v, ∀ b, t b (f w) = t b w) (n : (twisted_discriminant t v).det ≠ 0) (n' : (twisted_discriminant t (f v)).det ≠ 0) {ι : Type} {z : sq_matrix D.n ℂ}
    {A : (Fin K.N → ℂ) → decision_tree_structure D ι} (a : matrix_entrywise_differentiable_analytic_growth_bounds_2 A v) (a' : matrix_entrywise_differentiable_analytic_growth_bounds_2 A (f v)) (h : ∀ᶠ w in 𝓝 v, A (f w) = z * A w) (r : Fin K.N) :
    matrix_fderiv A (f v) ((twisted_discriminant t (f v))⁻¹ᵀ r) = z * matrix_fderiv A v ((twisted_discriminant t v)⁻¹ᵀ r) := by
  have c : twisted_discriminant t (f v) *ᵥ fderiv ℂ f v ((twisted_discriminant t v)⁻¹ᵀ r) = twisted_discriminant t v *ᵥ (twisted_discriminant t v)⁻¹ᵀ r := funext fun b => by
    rw [← fderiv_x_eq_matrix_vec_mul, ← fderiv_x_eq_matrix_vec_mul, ← EventuallyEq.fderiv_eq (f₁ := fun w => t b (f w)) (i.mono fun w k => k b), fderiv_fun_comp v (dt b) relation_monotone_zero_level]
    rfl
  have c' := congrArg ((twisted_discriminant t (f v))⁻¹ *ᵥ ·) c
  simp only [← vec_single_of_vanishing, mul_nonsing_inv _ n.isUnit, mul_one] at c'
  rw [mulVec_mulVec, nonsing_inv_mul _ n'.isUnit, one_mulVec] at c'
  rw [← c', ← matrix_chain_rule a' relation_monotone_zero_level, fderiv_congr_eventuallyEq h, ((matrix_entrywise_differentiable_analytic_growth_bounds_2.const z).mul a).2, fderiv_const_x, Matrix.zero_mul, zero_add]
variable (property_N : N.structural_axioms)
include property_N
theorem e2_bv_invertibility : parabolic_automorphism_structure D.L (D.e2 (K.B *ᵥ v)) ∧ D.e2 (K.B *ᵥ v) * D.e2 (-(K.B *ᵥ v)) = 1 :=
  ⟨((property_N D).1 _ (multiplicative_map_preserves_nilpotent property_N (pm_y0_B_v_eq_B_v K v))).2, e2_product_one (multiplicative_map_preserves_nilpotent property_N (pm_y0_B_v_eq_B_v K v))⟩
theorem scaled_y0 (m : approx_condition_D e Ψ) (n : (twisted_discriminant t v).det ≠ 0) : triplet_structure e (e2_product_positive K t v) (e2_product_negative K t v) (twisted_discriminant t v) (twisted_discriminant t v)⁻¹ := by
  have a := m.e2 (x := K.B *ᵥ v) (by rw [mulVec_mulVec, (m.term_soudpy K).2.1, zero_mulVec])
  have b := m.e2 (x := etale_and_subring K t v) (by rw [etale_and_subring, mulVec_mulVec, (m.term_soudpy K).1, zero_mulVec])
  exact ⟨(e2_bv_invertibility K property_N).1.mul ((property_N D).1 _ (ad_action_nilpotent_on_join K _)).2, by
    rw [e2_product_positive, e2_product_negative, mul_assoc, matrix_mul_right_cancel (e2_product_one (x := etale_and_subring K t v) (ad_action_nilpotent_on_join K _)), one_mul, (e2_bv_invertibility K property_N).2], nonsing_inv_mul _ n.isUnit,
    by rw [e2_product_positive, matrix_mul_right_cancel a.1, b.1], by rw [e2_product_positive, mul_assoc, b.2, a.2]⟩
theorem lifted_point_value : matrix_entrywise_differentiable_analytic_growth_bounds_2 (fun w => D.e2 (K.B *ᵥ w)) v ∧ matrix_fderiv (fun w => D.e2 (K.B *ᵥ w)) v d = D.e2 (K.B *ᵥ v) * ad D.L ℂ (K.B *ᵥ d) := by
  have c : ad D.L ℂ (K.B *ᵥ d) * ad D.L ℂ (K.B *ᵥ v) = ad D.L ℂ (K.B *ᵥ v) * ad D.L ℂ (K.B *ᵥ d) := by
    rw [← sub_eq_zero, ← ad_antisymmetry_lie_algebra_adjoint_properties, galois_descent_framework.matrix_flow_and_coordinate_transform.ad_L_eigenvectors_orthogonal (pm_y0_B_v_eq_B_v K _) (pm_y0_B_v_eq_B_v K _), ad_zero_simultaneous_diagonalization_lie]
  have z := galois_descent_framework.matrix_flow_and_coordinate_transform.three_way_shifted_sum c (multiplicative_map_preserves_nilpotent property_N (pm_y0_B_v_eq_B_v K _)) (by rw [← ad_additive_adjoint_structure_constants, ← mulVec_add, multiplicative_map_preserves_nilpotent property_N (pm_y0_B_v_eq_B_v K _)])
    (by rw [← ad_subtractive_simultaneous_diagonalization_lie, ← mulVec_sub, multiplicative_map_preserves_nilpotent property_N (pm_y0_B_v_eq_B_v K _)])
  obtain ⟨a, a'⟩ := derivative_e2_linear K (v := v) (d := d)
  obtain ⟨b, b'⟩ := a.mul a (d := d)
  have h := fun i j => (((a i j).hasFDerivAt.const_add ((1 : sq_matrix D.n ℂ) i j)).fun_add ((b i j).hasFDerivAt.const_mul (2 : ℂ)⁻¹))
  simp only [data_bundle_almost_complex_lattice_automorphic.e2, sq]
  refine ⟨fun i j => (h i j).differentiableAt, Eq.trans (b := matrix_fderiv (fun w => ad D.L ℂ (K.B *ᵥ w)) v d + (2 : ℂ)⁻¹ •
    matrix_fderiv (fun w => ad D.L ℂ (K.B *ᵥ w) * ad D.L ℂ (K.B *ᵥ w)) v d) (Matrix.ext fun i j => congrArg (· d) (h i j).fderiv) ?_⟩
  rw [b', a', c, add_mul, add_mul, one_mul, smul_mul_assoc, mul_assoc, z]
  module
theorem combine_tori (a : matrix_entrywise_differentiable_analytic_growth_bounds_2 (twisted_discriminant t) v) : matrix_entrywise_differentiable_analytic_growth_bounds_2 (e2_matrix_product K t) v ∧ matrix_fderiv (e2_matrix_product K t) v d =
    D.e2 (K.B *ᵥ v) * (ad D.L ℂ (K.B *ᵥ d) * (term_soudpy K * (twisted_discriminant t v)ᵀ) + term_soudpy K * (matrix_fderiv (twisted_discriminant t) v d)ᵀ) := by
  obtain ⟨b, b'⟩ := (matrix_entrywise_differentiable_analytic_growth_bounds_2.const (term_soudpy K)).mul (B := fun w => (twisted_discriminant t w)ᵀ) (d := d) fun i j => a j i
  obtain ⟨c, c'⟩ := (lifted_point_value K property_N (d := d)).1.mul b (d := d)
  refine ⟨c, c'.trans ?_⟩
  rw [b', (lifted_point_value K property_N).2, fderiv_const_x, Matrix.zero_mul, zero_add, Matrix.mul_add, Matrix.mul_assoc]; rfl
theorem u_expansion (a : matrix_entrywise_differentiable_analytic_growth_bounds_2 (twisted_discriminant t) v) (n : (twisted_discriminant t v).det ≠ 0) :
    e2_product_positive K t v *ᵥ unit_conjugate D.y₀ = (-2 * I) • ∑ i, (matrix_fderiv (e2_matrix_product K t) v ((twisted_discriminant t v)⁻¹ᵀ i))ᵀ i := by
  have b : ∑ i, (matrix_fderiv (e2_matrix_product K t) v ((twisted_discriminant t v)⁻¹ᵀ i))ᵀ i = D.e2 (K.B *ᵥ v) *ᵥ ((I / 2) • unit_conjugate D.y₀ + term_soudpy K *ᵥ matrix_map_subtype K t v) := by
    rw [← trace_eq_I_half_y0 K (nonsing_inv_mul _ n.isUnit), matrix_map_subtype, mulVec_sum, ← Finset.sum_add_distrib, mulVec_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [(combine_tori K property_N a).2]; rfl
  have c : ad D.L ℂ (etale_and_subring K t v) *ᵥ unit_conjugate D.y₀ = -I • etale_and_subring K t v := by rw [ad_antisymmetric_simultaneous_diagonalization_lie, neg_smul]; exact congrArg _ (mulvec_eq_I_smul K _)
  rw [b, e2_product_positive, ← mulVec_mulVec, ← mulVec_smul]
  congr 1
  rw [data_bundle_almost_complex_lattice_automorphic.e2, sq, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec, c, mulVec_smul, ad_self_zero, etale_and_subring, mulVec_smul]
  match_scalars
  · linear_combination I_mul_I
  · ring
theorem transpose_identity : (e2_matrix_product K t v)ᵀ * transpose_relation D.L ℂ = twisted_discriminant t v * (K.A * D.e2 (-(K.B *ᵥ v))) := by
  have := congrArg (· * D.e2 (-(K.B *ᵥ v))) ((e2_bv_invertibility K property_N (v := v)).1.transpose_relation (e2_bv_invertibility K property_N).2)
  simp only [mul_assoc, (e2_bv_invertibility K property_N).2, mul_one] at this
  simp only [e2_matrix_product, transpose_mul, transpose_transpose, Matrix.mul_assoc, this, matrix_mul_right_cancel (transpose_L_eq_A K)]
variable (ch : N.arc_relation_property)
include ch
theorem to_module_map {y : vec_2 D.n ℝ} (hy : y ∈ D.X) (x : vec_2 D.n ℂ) : (D.filter_add_step y *ᵥ x = x ↔ ∃ u, e2_product_positive K t (K.cd y) *ᵥ term_soudpy K *ᵥ u = x) ∧
    (D.pm y *ᵥ x = 0 ↔ K.A *ᵥ e2_product_negative K t (K.cd y) *ᵥ x = 0) := by
  have i := (e2_bv_invertibility K property_N (v := K.cd y)).2
  have m := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.E_relates_diag_y0_diag_y ch property_N hy
  have c := (galois_descent_framework.matrix_flow_and_coordinate_transform.index_type_constructor (RingHom.id ℂ) matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.p_adic_lift_bound ch property_N hy).1 m (D.e2 (-D.co D.y₀ y) *ᵥ x)).1
  simp only [mulVec_mulVec _ (e2_product_positive K t _), mulVec_mulVec _ K.A, transition_factorization K]
  rw [(K.bij.2 y hy).2.2] at i ⊢
  refine ⟨⟨fun h => ⟨(K.Bᵀ * transpose_relation D.L ℂ) *ᵥ ((matrix_entrywise_analytic_complex_structure_analytic_matrices.P.E D y)⁻¹ * D.filter_add_step y) *ᵥ x, ?_⟩, fun ⟨u, h⟩ => ?_⟩, ?_⟩
  · rw [mulVec_mulVec, Matrix.mul_assoc, B_transpose_L_eq, mulVec_mulVec, mul_assoc, m.b, matrix_mul_right_cancel (mul_nonsing_inv _ m.u), one_mul, h]
  · rw [← h, ← proj_y0_mul_eq, ← Matrix.mul_assoc, mulVec_mulVec, matrix_mul_right_cancel m.a]
  · rw [RingHom.coe_id, Function.id_comp, mulVec_mulVec x (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.E D y), i, one_mulVec] at c
    rw [← c, ← mulVec_mulVec]
    exact ⟨fun h => by rw [← A_times_pm_y0_eq_A, ← mulVec_mulVec, h, mulVec_zero], fun h => by rw [← K.ad_orthogonality.2, ← mulVec_mulVec, h, mulVec_zero]⟩
omit ch in
theorem analytic_continuity_derivative_scaling (cast_to_complex : galois_descent_framework.trivial_spectrum) {τ : Fin K.N → vec_2 D.n ℝ → ℂ} {γ : gl_int D.n} (g : preserves_structure D.L D.y₀ γ) (i : ∀ b, ∀ x ∈ D.X, τ b (multiplicative_action_instance γ x) = τ b x)
    (boolean_component_weight : v ∈ K.Ω) (a : ∀ b, AnalyticAt ℂ (fun w => τ b (K.pt w)) v)
    (a' : ∀ b, AnalyticAt ℂ (fun w => τ b (K.pt w)) (K.cd (multiplicative_action_instance γ (K.pt v)))) :
    e2_matrix_product K (fun b w => τ b (K.pt w)) (K.cd (multiplicative_action_instance γ (K.pt v))) = matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D γ * e2_matrix_product K (fun b w => τ b (K.pt w)) v := by
  obtain ⟨integer_matrix_one, -, power_p_minus_one_in_closure⟩ := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.gamma_decomposition_galois_analytic_approximation g
  obtain ⟨hy, ev⟩ := K.bij.1 v boolean_component_weight
  have hy' := (power_p_minus_one_in_closure _ hy).1
  have u := mul_nonsing_inv _ integer_matrix_one.1
  have k : (e2_matrix_product K (fun b w => τ b (K.pt w)) (K.cd (multiplicative_action_instance γ (K.pt v))))ᵀ * transpose_relation D.L ℂ * matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D γ =
      (e2_matrix_product K (fun b w => τ b (K.pt w)) v)ᵀ * transpose_relation D.L ℂ := by
    rw [transpose_identity K property_N, transpose_identity K property_N]
    refine Matrix.ext_iff_mulVec.2 fun x => funext fun b => ?_
    have c := ((cast_to_complex D K _ integer_matrix_one _ hy _ (power_p_minus_one_in_closure _ hy)).2.2.2 0 (τ b) ((galois_descent_framework.matrix_flow_and_coordinate_transform.analyticity_equiv K hy').2 (a' b))).2 x
    have q : (fun w => galois_descent_framework.rescaled_function D (matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D γ) 0 (τ b) (K.pt w)) =ᶠ[𝓝 v] fun w => τ b (K.pt w) := by
      filter_upwards [K.op.1.mem_nhds boolean_component_weight] with w hw
      have hx := (K.bij.1 w hw).1
      rw [galois_descent_framework.rescaled_function, (cast_to_complex D K _ integer_matrix_one _ hx _ (power_p_minus_one_in_closure _ hx)).1, i b _ hx, pow_zero, div_one]
    rw [galois_descent_framework.matrix_flow_and_coordinate_transform.fderiv_equals_directional K hy (by rw [ev]; exact ((a b).congr q.symm).differentiableAt), ev, q.fderiv_eq, Nat.cast_zero, zero_mul, zero_mul, sub_zero, galois_descent_framework.rescaled_function,
      (cast_to_complex D K _ integer_matrix_one _ hy _ (power_p_minus_one_in_closure _ hy)).1, galois_descent_framework.matrix_flow_and_coordinate_transform.fderiv_equals_directional K hy' (a' b).differentiableAt] at c
    simp only [← mulVec_mulVec, ← fderiv_x_eq_matrix_vec_mul]
    simp only [Nat.cast_zero, zero_mul, sub_zero, pow_zero, div_one] at c
    exact c.symm
  replace k := k.trans (congrArg (_ * ·) (parabolic_automorphism_structure.transpose_relation integer_matrix_one.2 u).symm)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul] at k
  have := congrArg (fun X : Matrix (Fin K.N) (Fin D.n) ℂ => X * ((matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D γ)⁻¹ * (transpose_relation D.L ℂ)⁻¹)) k
  simp only [Matrix.mul_assoc, matrix_mul_right_cancel u, one_mul, matrix_right_inverse, Matrix.mul_one] at this
  exact transpose_injective this

end fast_growing_bounds_algebraic.analytic_diophantine_approximation.symplectic_change_of_basis
