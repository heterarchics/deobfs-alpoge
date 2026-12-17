import Proofs.diophantine_approximation_3
import Proofs.analytic_jacobian_determinant
import Proofs.bounded_function_subalgebra
import Proofs.equivariant_homomorphism
import Proofs.matrix_exp_frechet_derivative

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.A
open Matrix Complex almost_complex_lattice_automorphic.L
open W (isomorphism_intertwining height_growth_structure)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (uniformly_expressible_family inner_product_of_Z_up proj_second_component image_density_property)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (digit_weighted_with_piecewise_gamma prod_X_sub_C E zero_mem_V bool_flag_fin4 localized_domain_carrier_is_X)
open Z.ultraproduct_germs_and_hyperfilter (map_ofReal_mul_local_invertibility_and_analytic_estimates map_ofReal_inverse map_ofReal_preserves map_ofReal_preserves_action positive_component_mul exists_inverse_pair_acting_on_y0)

section
variable {n : ℕ} {L L' : structure_alt_jac n} {g g' : sq_matrix n ℝ} {a a' x : vec_2 n ℝ} {m : a ∈ special_mu_set L} {m' : a' ∈ special_mu_set L'}
structure Is (L L' : structure_alt_jac n) (g g' : sq_matrix n ℝ) : Prop where
  e : g * g' = 1
  h : ∀ x, g * ad L ℝ x = ad L' ℝ (g *ᵥ x) * g
variable (i : Is L L' g g')
include i
lemma Is.e' : g' * g = 1 := mul_eq_one_comm.1 i.e
lemma Is.b_matrix_equality_from_gamma (x : vec_2 n ℝ) : g' *ᵥ g *ᵥ x = x := by rw [mulVec_mulVec, i.e', one_mulVec]
lemma Is.ad (x : vec_2 n ℝ) : ad L' ℝ (g *ᵥ x) = g * ad L ℝ x * g' := by rw [i.h, mul_assoc, i.e, mul_one]
lemma Is.symm : Is L' L g' g := ⟨i.e', fun x => by
  have := i.ad (g' *ᵥ x)
  rw [mulVec_mulVec, i.e, one_mulVec] at this
  rw [this, ← mul_assoc, ← mul_assoc, i.e', one_mul]⟩
lemma Is.mul {L'' : structure_alt_jac n} {k k' : sq_matrix n ℝ} (j : Is L' L'' k k') : Is L L'' (k * g) (g' * k') :=
  ⟨by rw [mul_assoc, ← mul_assoc g, i.e, one_mul, j.e], fun x => by
    rw [mul_assoc, i.h, ← mul_assoc, j.h, mulVec_mulVec, mul_assoc]⟩
lemma Is.affine_set (h : g *ᵥ a ∈ affine_set L' a') (m : a ∈ special_mu_set L) (k : x ∈ affine_set L a) : g *ᵥ x ∈ affine_set L' a' := by
  rw [almost_complex_lattice_automorphic.affine_set, connectedComponentIn_eq h]
  exact (isPreconnected_connectedComponentIn.image (g *ᵥ ·) (continuous_const.matrix_mulVec
    continuous_id).continuousOn).subset_connectedComponentIn ⟨a, mem_connectedComponentIn m, rfl⟩ (by
      rintro _ ⟨z, b, rfl⟩
      exact kernel_membership_via_equivariant_map i.e' i.symm.h ((i.b_matrix_equality_from_gamma z).symm ▸ connectedComponentIn_subset _ _ b :)) ⟨x, k, rfl⟩
lemma Is.conjugate_sandwich_eq_id (h : g *ᵥ a ∈ almost_complex_lattice_automorphic.affine_set L' a') (m : a ∈ special_mu_set L) (m' : a' ∈ special_mu_set L') : g' *ᵥ a' ∈ almost_complex_lattice_automorphic.affine_set L a :=
  i.symm.affine_set (a := g *ᵥ a) (by rw [i.b_matrix_equality_from_gamma]; exact mem_connectedComponentIn m) (connectedComponentIn_subset _ _ h)
    ((connectedComponentIn_eq h).subset (mem_connectedComponentIn m'))
lemma Is.transpose_relation : gᵀ * transpose_relation L' ℝ * g = transpose_relation L ℝ := matrix_bilinear_form_injective fun u v => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, ad_trace_bilinear_form, ad_trace_bilinear_form, ← mul_one (_ * _), ← i.e,
    ← mul_assoc, trace_mul_comm, mul_assoc, ← i.h, ← mul_assoc _ g, ← i.h, mul_assoc g, ← mul_assoc g', i.e', one_mul]
lemma Is.evaluation_norm_bound (y v : vec_2 n ℝ) : evaluation_norm_bound ⟨n, L', a', m'⟩ (g *ᵥ y) (g *ᵥ v) = evaluation_norm_bound ⟨n, L, a, m⟩ y v := by
  have p := (SemiconjBy.pow_right (i.h y) 2).eq
  unfold matrix_determinant_diophantine_approximation.evaluation_norm_bound data_bundle_almost_complex_lattice_automorphic.real_quadratic_operator
  dsimp only
  rw [mulVec_mulVec, ← vecMul_transpose g v, ← dotProduct_mulVec, mulVec_mulVec, ← i.transpose_relation]
  simp only [mul_neg, neg_mul, mul_assoc, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, p, mul_one, one_mul]
lemma Is.e_map_i_idempotent : g.map ofReal * g'.map ofReal = 1 :=
  (Matrix.map_mul (f := ofRealHom)).symm.trans (by rw [i.e, Matrix.map_one _ (map_zero _) (map_one _)])
def Is.matrix_conjugate : sq_matrix n ℂ →ₐ[ℂ] sq_matrix n ℂ where
  toFun M := g.map ofReal * M * g'.map ofReal
  map_one' := by rw [mul_one, i.e_map_i_idempotent]
  map_mul' M N := by simp only [mul_assoc, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.matrix_mul_right_cancel i.symm.e_map_i_idempotent, one_mul]
  map_zero' := by simp
  map_add' M N := by rw [mul_add, add_mul]
  commutes' c := by rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, i.e_map_i_idempotent]
lemma Is.conjugation_map_apply (M : sq_matrix n ℂ) : i.matrix_conjugate M = g.map ofReal * M * g'.map ofReal := rfl
lemma Is.conjugation_mul_vec_commute (M : sq_matrix n ℂ) (v : vec_2 n ℂ) : i.matrix_conjugate M *ᵥ g.map ofReal *ᵥ v = g.map ofReal *ᵥ M *ᵥ v := by
  rw [mulVec_mulVec, mulVec_mulVec, i.conjugation_map_apply, mul_assoc, i.symm.e_map_i_idempotent, mul_one]
lemma Is.conjugation_det_preserved (M : sq_matrix n ℂ) : (i.matrix_conjugate M).det = M.det := by
  rw [i.conjugation_map_apply, det_mul_comm, ← mul_assoc, i.symm.e_map_i_idempotent, one_mul]
lemma Is.ad_action_inverse (M : sq_matrix n ℂ) : (i.matrix_conjugate M)⁻¹ = i.matrix_conjugate M⁻¹ := by
  rw [i.conjugation_map_apply, Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_right_inv i.e_map_i_idempotent, inv_eq_left_inv i.e_map_i_idempotent, i.conjugation_map_apply, mul_assoc]
lemma Is.real_matrix_conjugation_identity (h : sq_matrix n ℝ) : (g * h * g').map ofReal = i.matrix_conjugate (h.map ofReal) := by
  rw [i.conjugation_map_apply]
  exact (Matrix.map_mul (f := ofRealHom)).trans (congrArg (· * _) (Matrix.map_mul (f := ofRealHom)))
lemma Is.ad_equivariance (Z : vec_2 n ℂ) : almost_complex_lattice_automorphic.ad L' ℂ (g.map ofReal *ᵥ Z) = i.matrix_conjugate (almost_complex_lattice_automorphic.ad L ℂ Z) := by
  have r : ∀ x, almost_complex_lattice_automorphic.ad L' ℂ (g.map ofReal *ᵥ unit_conjugate x) = i.matrix_conjugate (almost_complex_lattice_automorphic.ad L ℂ (unit_conjugate x)) := fun x => by
    rw [← mat_vec_mul_commutes_real_embedding, ad_complex_lifts_real, ad_complex_lifts_real, i.ad, i.real_matrix_conjugation_identity]
  rw [show Z = unit_conjugate (fun j => (Z j).re) + I • unit_conjugate fun j => (Z j).im from funext fun j =>
    (re_add_im (Z j)).symm.trans (congrArg _ (mul_comm _ _)), mulVec_add, mulVec_smul, ad_additive_adjoint_structure_constants, ad_additive_adjoint_structure_constants, ad_smul_linear_bilinear_symplectic_bounds, ad_smul_linear_bilinear_symplectic_bounds, r, r,
    map_add, map_smul]
lemma Is.pm (y : vec_2 n ℝ) : data_bundle_almost_complex_lattice_automorphic.pm ⟨n, L', a', m'⟩ (g *ᵥ y) = i.matrix_conjugate (data_bundle_almost_complex_lattice_automorphic.pm ⟨n, L, a, m⟩ y) := by
  simp only [data_bundle_almost_complex_lattice_automorphic.pm, data_bundle_almost_complex_lattice_automorphic.embed_right_real, mat_vec_mul_commutes_real_embedding, i.ad_equivariance, map_smul, map_sub, map_pow]
lemma Is.filter_add_step (y : vec_2 n ℝ) : data_bundle_almost_complex_lattice_automorphic.filter_add_step ⟨n, L', a', m'⟩ (g *ᵥ y) = i.matrix_conjugate (data_bundle_almost_complex_lattice_automorphic.filter_add_step ⟨n, L, a, m⟩ y) := by
  simp only [data_bundle_almost_complex_lattice_automorphic.filter_add_step, data_bundle_almost_complex_lattice_automorphic.embed_right_real, mat_vec_mul_commutes_real_embedding, i.ad_equivariance, map_smul, map_add, map_pow, map_neg]
lemma Is.e2 (Z : vec_2 n ℂ) : data_bundle_almost_complex_lattice_automorphic.e2 ⟨n, L', a', m'⟩ (g.map ofReal *ᵥ Z) = i.matrix_conjugate (data_bundle_almost_complex_lattice_automorphic.e2 ⟨n, L, a, m⟩ Z) := by
  simp only [data_bundle_almost_complex_lattice_automorphic.e2, i.ad_equivariance, map_smul, map_add, map_pow, map_one]
lemma Is.co (y x : vec_2 n ℝ) : data_bundle_almost_complex_lattice_automorphic.co ⟨n, L', a', m'⟩ (g *ᵥ y) (g *ᵥ x) = g.map ofReal *ᵥ data_bundle_almost_complex_lattice_automorphic.co ⟨n, L, a, m⟩ y x := by
  unfold data_bundle_almost_complex_lattice_automorphic.co
  rw [i.pm (m := m), i.pm (m := m), mat_vec_mul_commutes_real_embedding, i.conjugation_mul_vec_commute, ← map_one i.matrix_conjugate, ← map_sub, ← map_sub, ← map_mul, ← map_mul, ← map_add,
    i.ad_action_inverse, i.conjugation_mul_vec_commute, mulVec_smul, map_one]
variable (b : a' = g *ᵥ a)
include b
lemma Is.twisted_determinant (M : sq_matrix n ℂ) (x : vec_2 n ℝ) : data_bundle_almost_complex_lattice_automorphic.twisted_determinant ⟨n, L', a', m'⟩ (i.matrix_conjugate M) (g *ᵥ x) = data_bundle_almost_complex_lattice_automorphic.twisted_determinant ⟨n, L, a, m⟩ M x := by
  subst b
  unfold data_bundle_almost_complex_lattice_automorphic.twisted_determinant
  rw [i.co (m := m), i.e2 (m := m), i.filter_add_step (m := m), ← map_one i.matrix_conjugate, ← map_sub, ← map_mul, ← map_mul, ← map_mul, ← map_add, i.conjugation_det_preserved,
    map_one]
lemma Is.proj_second_component (y : vec_2 n ℝ) : proj_second_component ⟨n, L', a', m'⟩ (g *ᵥ y) = i.matrix_conjugate (proj_second_component ⟨n, L, a, m⟩ y) := by
  subst b
  unfold matrix_entrywise_analytic_complex_structure_analytic_matrices.proj_second_component
  rw [i.co (m := m), ← i.e2 (m' := m'), mulVec_neg]
  refine congrArg (fun v => data_bundle_almost_complex_lattice_automorphic.e2 _ (-v)) (funext fun j => ?_)
  simp [mulVec, dotProduct]
lemma Is.jet_implies {f : vec_2 n ℝ → ℂ} (h : data_bundle_almost_complex_lattice_automorphic.smooth_decay_condition ⟨n, L', a', m'⟩ f) : data_bundle_almost_complex_lattice_automorphic.smooth_decay_condition ⟨n, L, a, m⟩ fun x => f (g *ᵥ x) := by
  subst b
  obtain ⟨φ, p, q⟩ := h
  have k := fun x => i.affine_set (x := x) (mem_connectedComponentIn m') m
  exact ⟨fun ξ => φ (g.map ofReal *ᵥ ξ), p.comp (LinearMap.toContinuousLinearMap (g.map ofReal).mulVecLin).differentiableOn
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨_, k x hx, i.co a x⟩), fun x hx => (q _ (k x hx)).trans (congrArg φ (i.co a x))⟩
end

variable {D : data_bundle_almost_complex_lattice_automorphic} {g g' : sq_matrix D.n ℝ} {x y : vec_2 D.n ℝ} {f : vec_2 D.n ℝ → ℂ}
lemma is_conj_transpose_inverse (a : uniformly_expressible_family D g) : Is D.L D.L g g⁻¹ := ⟨mul_nonsing_inv g a.1.1, a.1.2⟩
lemma fixed_under_composed_action (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) (a : uniformly_expressible_family D g) (h : D.smooth_decay_condition f) : D.smooth_decay_condition fun x => f (g *ᵥ x) := by
  obtain ⟨c, -⟩ := matrix_entry_bound_conjTranspose D
  rw [matrix_entrywise_analytic_complex_structure_analytic_matrices.P.analytic_on_chart_iff c] at h ⊢
  have k := fun v boolean_component_weight => c.bij.2 _ (a.2 _ (c.bij.1 v boolean_component_weight).1)
  exact (h.comp (fun v boolean_component_weight => (Z.ultraproduct_germs_and_hyperfilter.analytic_at_composed_map_local_invertibility_and_analytic_estimates c a boolean_component_weight).differentiableAt.differentiableWithinAt) fun v boolean_component_weight => (k v boolean_component_weight).1).congr
    fun v boolean_component_weight => congrArg f (k v boolean_component_weight).2.1.symm
lemma valuation_involutive (M : sq_matrix D.n ℂ) : digit_weighted_with_piecewise_gamma D (digit_weighted_with_piecewise_gamma D M) = M := by
  have k : (transpose_relation D.L ℂ)ᴴ = transpose_relation D.L ℂ := Matrix.ext fun i j => (star_intCast _).trans (congrFun (congrFun ad_trace_form_symmetric i) j)
  simp only [digit_weighted_with_piecewise_gamma, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_nonsing_inv, k, mul_assoc,
    nonsing_inv_mul _ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.metric_det_is_unit, mul_one, nonsing_inv_mul_cancel_left _ _ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.metric_det_is_unit]
lemma adjoint_conjugation_identity (M : sq_matrix D.n ℂ) (x y : vec_2 D.n ℝ) : D.twisted_determinant (digit_weighted_with_piecewise_gamma D (E D y) * digit_weighted_with_piecewise_gamma D M) x = star (D.twisted_determinant (digit_weighted_with_piecewise_gamma D (E D x) * M) y) := by
  have d : ∀ M, (digit_weighted_with_piecewise_gamma D M).det = star M.det := fun M => by
    rw [digit_weighted_with_piecewise_gamma, det_mul, det_mul, mul_left_comm, det_nonsing_inv_mul_det _ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.metric_det_is_unit, mul_one, det_conjTranspose]
  rw [matrix_entrywise_analytic_complex_structure_analytic_matrices.P.shift_identity_analytic_inverse_branch, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.shift_identity_analytic_inverse_branch, ← d]
  simp only [prod_X_sub_C, sub_eq_add_neg, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.additive_zmod_telemetry_and_teichmuller_units, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.mul_reverses_order, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.neg_galois_analytic_approximation, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.conj_one_eq_one, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.conj_diag_real_eq_self, mul_assoc, valuation_involutive]
lemma eq_conjugation (y : vec_2 D.n ℝ) : proj_second_component D y = digit_weighted_with_piecewise_gamma D (E D y) := (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.conj_e2_equals_e2_neg_star _).symm
lemma star_symmetry (x y : vec_2 D.n ℝ) : D.twisted_determinant (proj_second_component D y) x = star (D.twisted_determinant (proj_second_component D x) y) := by
  simpa only [matrix_entrywise_analytic_complex_structure_analytic_matrices.P.conj_one_eq_one, mul_one, eq_conjugation] using adjoint_conjugation_identity 1 x y
lemma bilinear_form_group_action_transform (a : uniformly_expressible_family D g) (hx : x ∈ D.X) (M : sq_matrix D.n ℂ) : D.twisted_determinant (M * g.map ofReal) x = D.twisted_determinant M (g *ᵥ x) * real_part_of_2i_mu D g x :=
  matrix_entrywise_analytic_complex_structure_analytic_matrices.P.cocycle_multiplicativity arc_relation_property_instance eventual_algebraicity_holds hx (map_ofReal_preserves a.1) (map_ofReal_preserves_action a hx) M
lemma jacobian_cocycle_identity (a : uniformly_expressible_family D g) (hx : x ∈ D.X) (hy : y ∈ D.X) :
    D.twisted_determinant (proj_second_component D (g *ᵥ y)) (g *ᵥ x) * real_part_of_2i_mu D g x * star (real_part_of_2i_mu D g y) = D.twisted_determinant (proj_second_component D y) x := by
  have e : digit_weighted_with_piecewise_gamma D (g.map ofReal) * g.map ofReal = 1 := by
    rw [digit_weighted_with_piecewise_gamma, show (g.map ofReal)ᴴ = (g.map ofReal)ᵀ from Matrix.ext fun _ _ => conj_ofReal _, mul_assoc,
      N.matrix_regularity_and_sqrt.unit_conjugates_form (map_ofReal_preserves a.1), nonsing_inv_mul _ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.metric_det_is_unit]
  rw [← mul_one (proj_second_component D y), ← e, ← mul_assoc, bilinear_form_group_action_transform a hx, eq_conjugation y, adjoint_conjugation_identity, bilinear_form_group_action_transform a hy, ← eq_conjugation, star_mul', ← star_symmetry, mul_right_comm]
lemma bilinear_form_basepoint_one (cn : image_density_property) (hx : x ∈ D.X) : D.twisted_determinant (proj_second_component D D.y₀) x = 1 := by
  rw [proj_second_component, matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.determinant_of_identity_is_zero, star_zero, neg_zero, matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.e2_at_zero_is_one, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.unit_element_one cn hx]
lemma jacobian_norm_measure_invariance (a : uniformly_expressible_family D g) (hx : x ∈ D.X) : ‖real_part_of_2i_mu D g x‖ ^ 2 * inner_product_of_Z_up D (g *ᵥ x) = inner_product_of_Z_up D x := by
  rw [matrix_entrywise_analytic_complex_structure_analytic_matrices.inner_product_of_Z_up, matrix_entrywise_analytic_complex_structure_analytic_matrices.inner_product_of_Z_up, ← jacobian_cocycle_identity a hx hx, norm_mul, norm_mul, norm_star]; ring
open scoped Matrix.Norms.Operator in
lemma exp_eigenvector_central_idempotent_decomposition {n : ℕ} {M : sq_matrix n ℂ} {v : vec_2 n ℂ} {a : ℂ} (h : M *ᵥ v = a • v) : NormedSpace.exp M *ᵥ v = exp a • v := by
  have p : ∀ s : ℕ, M ^ s *ᵥ v = a ^ s • v := fun s => by
    induction s with
    | zero => simp
    | succ s k => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, k, smul_smul, pow_succ']
  have b := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) M).map (mulVec.addMonoidHomLeft v)
    (continuous_id.matrix_mulVec continuous_const)
  rw [Complex.exp_eq_exp_ℂ]
  refine b.unique ?_
  convert (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) a).smul_const v using 2 with s
  show (_ • M ^ s) *ᵥ v = _
  rw [smul_mulVec, p, smul_assoc]

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.A
