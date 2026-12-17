import Proofs.lie_adjoint_eigenspace
import Proofs.height_growth_bounded
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.G
open Matrix Complex Filter Topology Metric
open almost_complex_lattice_automorphic.L
section
variable {m : Type} [Fintype m] [DecidableEq m] {a U Z W : Matrix m m ℂ} {c : ℂ}
theorem cubic_root_right_eigenvector_zero (h : a ^ 3 = -a) (e : a * W = c • W) (hc : c ^ 3 + c ≠ 0) : W = 0 := by
  have := congrArg (· * W) h
  simp only [pow_three, mul_assoc, e, mul_smul_comm, neg_mul] at this
  exact (smul_eq_zero.1 (show (c ^ 3 + c) • W = 0 by linear_combination (norm := module) this)).resolve_left hc
theorem cubic_root_left_eigenvector_zero (h : a ^ 3 = -a) (e : W * a = c • W) (hc : c ^ 3 + c ≠ 0) : W = 0 := by
  have := congrArg (W * ·) h
  simp only [pow_three, ← mul_assoc, e, smul_mul_assoc, mul_neg] at this
  exact (smul_eq_zero.1 (show (c ^ 3 + c) • W = 0 by linear_combination (norm := module) this)).resolve_left hc
def linear_map_lift (s : ℂ) (a : Matrix m m ℂ) : Matrix m m ℂ := -((2 : ℂ)⁻¹ • (s • a + a ^ 2))
theorem cubic_inverse_candidate_two_sided (h : a ^ 3 = -a) {s : ℂ} (hs : s ^ 2 = -1) : linear_map_lift s a * a = s • linear_map_lift s a ∧ a * linear_map_lift s a = s • linear_map_lift s a := by
  have h1 : a * (a * a) = -a := (pow_three a).symm.trans h
  simp only [linear_map_lift, sq a, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, mul_assoc, h1, and_self]
  linear_combination (norm := module) ((2 : ℂ)⁻¹ * hs) • a
theorem eigenvector_action_on_W {s : ℂ} (hs : s ^ 2 = -1) (e : a * W = s • W) : linear_map_lift s a * W = W := by
  simp only [linear_map_lift, sq a, neg_mul, smul_mul_assoc, mul_smul_comm, add_mul, mul_assoc, e]
  linear_combination (norm := module) (-hs) • W
theorem two_s_cubed_plus_two_s_nonzero {s : ℂ} (hs : s ^ 2 = -1) : (2 * s) ^ 3 + 2 * s ≠ 0 := fun h => by
  have : s = 0 := by linear_combination (-1 / 6 : ℂ) * h + (4 / 3 : ℂ) * s * hs
  simp [this] at hs
theorem commutator_element_annihilates_U (h : a ^ 3 = -a) {s : ℂ} (hs : s ^ 2 = -1) (e : a * U - U * a = s • U) : U * linear_map_lift s a = 0 ∧ linear_map_lift (-s) a * U = 0 := by
  have hs' : (-s) ^ 2 = -1 := by rw [neg_sq, hs]
  refine ⟨cubic_root_right_eigenvector_zero h ?_ (two_s_cubed_plus_two_s_nonzero hs), cubic_root_left_eigenvector_zero h ?_ (two_s_cubed_plus_two_s_nonzero hs')⟩
  · rw [← mul_assoc, sub_eq_iff_eq_add.1 e, add_mul, mul_assoc, (cubic_inverse_candidate_two_sided h hs).2, smul_mul_assoc, mul_smul_comm]
    module
  · rw [mul_assoc, show U * a = a * U - s • U by rw [← e, sub_sub_cancel], mul_sub, ← mul_assoc, (cubic_inverse_candidate_two_sided h hs').1,
      smul_mul_assoc, mul_smul_comm]
    module
theorem idempotent_like_property_of (h : a ^ 3 = -a) (e : a * U - U * a = -I • U) (g1 : a ^ 2 * Z * a = a * Z * a ^ 2)
    (g2 : a ^ 2 * Z * a ^ 2 = -(a * Z * a)) : linear_map_lift I a * (U * Z - Z * U) = linear_map_lift I a * (U * Z - Z * U) * linear_map_lift I a := by
  have hs : (-I) ^ 2 = -1 := by rw [neg_sq, I_sq]
  obtain ⟨h1, h2⟩ := commutator_element_annihilates_U h hs e
  rw [neg_neg] at h2
  have h3 : a * (1 - linear_map_lift I a) = -I • linear_map_lift (-I) a := by
    rw [mul_sub, mul_one, (cubic_inverse_candidate_two_sided h I_sq).2, linear_map_lift, linear_map_lift]
    linear_combination (norm := module) I_sq • a
  have h4 := eigenvector_action_on_W (W := U * (1 - linear_map_lift I a)) hs (by
    rw [← mul_assoc, sub_eq_iff_eq_add.1 e, add_mul, mul_assoc U a, h3, mul_smul_comm, h1, smul_zero, add_zero,
      smul_mul_assoc])
  have h5 : linear_map_lift I a * Z * linear_map_lift (-I) a = 0 := by
    simp only [linear_map_lift, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, g1, g2]
    linear_combination (norm := module) ((-4⁻¹ : ℂ) * I_sq) • (a * Z * a)
  rw [← sub_eq_zero, ← mul_one_sub, mul_sub (linear_map_lift I a), ← mul_assoc, h2, zero_mul, zero_sub, neg_mul, ← mul_assoc, mul_assoc _ U,
    ← h4, ← mul_assoc, h5, zero_mul, neg_zero]
end
variable {n : ℕ} {L : structure_alt_jac n} {κ : Type} [Fintype κ] [DecidableEq κ]
theorem trace_identity_for_adjoint {x : Fin n → ℝ} (hx : x ∈ special_mu_set L) {T u : Fin n → ℂ} (e : ad L ℂ T *ᵥ u = -I • u) (z : Fin n → ℂ) :
    2 * (linear_map_lift I (ad L ℂ T) * ad L ℂ (ad L ℂ u *ᵥ z)).trace + u ⬝ᵥ transpose_relation L ℂ *ᵥ z = 0 := by
  have h1 := ad_skew_orthogonality (L := L) u T z
  rw [ad_antisymmetric_simultaneous_diagonalization_lie u T, e, ad_trace_bilinear_form T] at h1
  generalize ad L ℂ u *ᵥ z = y at h1 ⊢
  have h2 : (ad L ℂ T ^ 2 * ad L ℂ y)ᵀ * transpose_relation L ℂ = -(transpose_relation L ℂ * (ad L ℂ y * ad L ℂ T ^ 2)) := by
    simp only [sq, transpose_mul, mul_assoc, ad_transpose_anti_commute, mul_neg]
    simp only [← mul_assoc, ad_transpose_anti_commute, neg_mul, mul_neg, neg_neg]
  have hk : IsUnit (transpose_relation L ℂ).det := (M_nonsingular hx).isUnit
  have h3 := congrArg (fun M => (M * (transpose_relation L ℂ)⁻¹).trace) h2
  simp only [mul_nonsing_inv_cancel_right _ _ hk, trace_transpose, neg_mul, trace_neg] at h3
  rw [trace_mul_cycle, nonsing_inv_mul _ hk, one_mul, trace_mul_comm (ad L ℂ y)] at h3
  simp only [linear_map_lift, neg_mul, smul_mul_assoc, add_mul, trace_neg, trace_smul, trace_add, smul_eq_mul, neg_smul, neg_neg,
    smul_dotProduct] at h1 ⊢
  linear_combination (-I) * h1 - 2⁻¹ * h3 + (u ⬝ᵥ transpose_relation L ℂ *ᵥ z) * I_sq
variable (L κ) in
def approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition (R : Type) [CommRing R] : (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] Matrix (κ → Fin n) (κ → Fin n) R :=
  LinearMap.mk₂ R (fun u z => (2 : R) • kronecker_derivative_map κ (ad L R (ad L R u *ᵥ z)) + (u ⬝ᵥ transpose_relation L R *ᵥ z) • 1)
    (fun _ _ _ => by simp only [ad_additive_adjoint_structure_constants, add_mulVec, map_add, add_dotProduct]; module)
    (fun _ _ _ => by simp only [ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, map_smul, smul_dotProduct, smul_eq_mul]; module)
    (fun _ _ _ => by simp only [ad_additive_adjoint_structure_constants, mulVec_add, map_add, dotProduct_add]; module)
    (fun _ _ _ => by simp only [ad_smul_linear_bilinear_symplectic_bounds, mulVec_smul, map_smul, dotProduct_smul, smul_eq_mul]; module)
theorem map_ad_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (u : Fin n → R) :
    (ad L R u).map f = ad L S (f ∘ u) := by
  ext i j
  simp [ad, Matrix.sum_apply]
theorem poly_product_map_compat {S : Type} [CommRing S] (f : ℤ →+* S) (u z : Fin n → ℤ) :
    (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition L κ ℤ u z).map f = approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition L κ S (f ∘ u) (f ∘ z) := by
  have h1 : f ∘ (ad L ℤ u *ᵥ z) = ad L S (f ∘ u) *ᵥ (f ∘ z) := funext fun i => by
    rw [← map_ad_map]; exact RingHom.map_mulVec f _ _ i
  have h2 : f (u ⬝ᵥ transpose_relation L ℤ *ᵥ z) = (f ∘ u) ⬝ᵥ transpose_relation L S *ᵥ (f ∘ z) := by simp [dotProduct, mulVec, transpose_relation]
  rw [approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition, approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition, LinearMap.mk₂_apply, LinearMap.mk₂_apply, ← h1, ← h2, ← map_ad_map, ← kronecker_derivative_map_commutes_with_map]
  ext I J
  simp only [map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul, map_ofNat, one_apply,
    apply_ite f, map_one, map_zero]
theorem group_action_equivariance_lie_algebra_matrix_bounds {R : Type} [CommRing R] {g g' : Matrix (Fin n) (Fin n) R} (h : parabolic_automorphism_structure L g) (e : g * g' = 1) (u z : Fin n → R) :
    t_pow_r_eq κ g * approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition L κ R u z = approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition L κ R (g *ᵥ u) (g *ᵥ z) * t_pow_r_eq κ g := by
  have h1 : (g *ᵥ u) ⬝ᵥ transpose_relation L R *ᵥ g *ᵥ z = u ⬝ᵥ transpose_relation L R *ᵥ z := by
    rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h.transpose_relation e]
  simp only [approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition, LinearMap.mk₂_apply, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, h1, ← h.commutator_x,
    kronecker_derivative_intertwining (h _)]
theorem bilinear_form_vanishing_extension_lie_algebra_matrix_bounds {R p : Type} [CommRing R] {W : Matrix p (κ → Fin n) R} {u : Fin n → R}
    (h : ∀ i, W * approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition L κ R u (Pi.single i 1) = 0) (z : Fin n → R) : W * approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition L κ R u z = 0 := by
  rw [pi_eq_sum_univ' z, map_sum, Matrix.mul_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [map_smul, Matrix.mul_smul, h, smul_zero]

theorem e2_product_one (D : data_bundle_almost_complex_lattice_automorphic) {Z : vec_2 D.n ℂ} (h : ad D.L ℂ Z ^ 3 = 0) : D.e2 Z * D.e2 (-Z) = 1 := by
  have h1 : ad D.L ℂ Z * (ad D.L ℂ Z * ad D.L ℂ Z) = 0 := (pow_three _).symm.trans h
  simp only [data_bundle_almost_complex_lattice_automorphic.e2, ad_negation_simultaneous_diagonalization_lie, sq, neg_mul, mul_neg, neg_neg, add_mul, mul_add, mul_one, one_mul, smul_mul_assoc,
    mul_smul_comm, mul_assoc, h1, mul_zero, smul_zero]
  module
theorem complexification_additive (u v : Fin n → ℝ) : unit_conjugate (u + v) = unit_conjugate u + unit_conjugate v := funext fun _ => ofReal_add _ _
theorem adjoint_action_complex_compat (u v : Fin n → ℝ) : ad L ℂ (unit_conjugate u) *ᵥ unit_conjugate v = unit_conjugate (ad L ℝ u *ᵥ v) := by rw [ad_complex_lifts_real, mat_vec_mul_commutes_real_embedding]
theorem of_real_implies_complex {g : Matrix (Fin n) (Fin n) ℝ} (h : parabolic_automorphism_structure L g) : parabolic_automorphism_structure L (g.map ofRealHom) := fun x => by
  have h1 : ∀ v, g.map ofRealHom * ad L ℂ (unit_conjugate v) = ad L ℂ (g.map ofRealHom *ᵥ unit_conjugate v) * g.map ofRealHom := fun v => by
    have := congrArg (·.map ofRealHom) (h v)
    simp only [Matrix.map_mul] at this
    rw [show g.map ofRealHom *ᵥ unit_conjugate v = _ from (mat_vec_mul_commutes_real_embedding g v).symm, ad_complex_lifts_real, ad_complex_lifts_real]
    exact this
  rw [show x = unit_conjugate (fun i => (x i).re) + I • unit_conjugate fun i => (x i).im from funext fun i => by simp [unit_conjugate, mul_comm I]]
  simp only [ad_additive_adjoint_structure_constants, ad_smul_linear_bilinear_symplectic_bounds, mulVec_add, mulVec_smul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, h1]

theorem uniform_bound_product_norm (aut : N.structural_axioms) (D : data_bundle_almost_complex_lattice_automorphic) {x h : vec_2 D.n ℝ} (t : principal_element_conditions D.L x h) : ∃ η : vec_2 D.n ℂ, ad D.L ℂ η ^ 3 = 0 ∧
    D.e2 (-η) * D.filter_add_step x = D.filter_add_step x ∧ η = unit_conjugate h + I • unit_conjugate (ad D.L ℝ h *ᵥ x) ∧
    ∀ u ∈ p_adic_condition D.L h 1, ad D.L ℂ (D.e2 η *ᵥ unit_conjugate x) *ᵥ unit_conjugate u = -I • unit_conjugate u := by
  obtain ⟨η, hη⟩ : ∃ η, η = unit_conjugate h + I • unit_conjugate (ad D.L ℝ h *ᵥ x) := ⟨_, rfl⟩
  have cn : ∀ v : vec_2 D.n ℝ, unit_conjugate (-v) = -unit_conjugate v := fun v => funext fun _ => ofReal_neg _
  have h1 : ad D.L ℂ (unit_conjugate x) *ᵥ η = I • η := by
    rw [hη, mulVec_add, mulVec_smul, adjoint_action_complex_compat, adjoint_action_complex_compat, t.e_is_idempotent, ad_antisymmetric_simultaneous_diagonalization_lie x h, cn]
    linear_combination (norm := module) (-I_sq) • unit_conjugate (ad D.L ℝ h *ᵥ x)
  have hm : -x ∈ special_mu_set D.L := ⟨by rw [ad_negation_simultaneous_diagonalization_lie, Odd.neg_pow (n := 3) ⟨1, rfl⟩, t.mem.1], by rw [ad_negation_simultaneous_diagonalization_lie, neg_sq]; exact t.mem.2⟩
  have h2 : ad D.L ℂ η ^ 3 = 0 := ((aut ⟨D.n, D.L, -x, hm⟩).2.2 _ (mem_connectedComponentIn hm)).2.1 η (by
    simp only [data_bundle_almost_complex_lattice_automorphic.pm, data_bundle_almost_complex_lattice_automorphic.embed_right_real, cn, ad_negation_simultaneous_diagonalization_lie, sq, smul_mulVec, sub_mulVec, ← mulVec_mulVec, neg_mulVec, h1, mulVec_neg,
      mulVec_smul]
    linear_combination (norm := module) (-I_sq) • η)
  have h3 := (commutator_element_annihilates_U (ad_left_cubed_is_neg_self t.mem) I_sq (U := ad D.L ℂ η) (by rw [← ad_antisymmetry_lie_algebra_adjoint_properties, h1, ad_smul_linear_bilinear_symplectic_bounds])).1
  refine ⟨η, h2, ?_, hη, ?_⟩
  · show _ * linear_map_lift I _ = linear_map_lift I _
    simp only [data_bundle_almost_complex_lattice_automorphic.e2, data_bundle_almost_complex_lattice_automorphic.embed_right_real, ad_negation_simultaneous_diagonalization_lie, sq, add_mul, one_mul, neg_mul, smul_mul_assoc, mul_assoc, h3, neg_zero, mul_zero,
      smul_zero, add_zero]
  have h4 : D.e2 η *ᵥ unit_conjugate x = unit_conjugate (x + ad D.L ℝ h *ᵥ x) - I • unit_conjugate h := by
    rw [data_bundle_almost_complex_lattice_automorphic.e2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie η, h1, mulVec_neg,
      mulVec_smul, ad_self_zero, complexification_additive, hη]
    linear_combination (norm := module) (-I_sq) • unit_conjugate (ad D.L ℝ h *ᵥ x)
  have e := e2_product_one D h2
  have h5 : ad D.L ℂ (D.e2 η *ᵥ unit_conjugate x) ^ 3 = -ad D.L ℂ (D.e2 η *ᵥ unit_conjugate x) := by
    rw [parabolic_automorphism_structure.ad_linear_expansion ((aut D).1 η h2).2 e, ← neg_mul, ← mul_neg, ← ad_left_cubed_is_neg_self t.mem]
    simp only [pow_three, mul_assoc, ← mul_assoc (D.e2 (-η)) (D.e2 η), mul_eq_one_comm.1 e, one_mul]
  rw [h4] at h5 ⊢
  obtain ⟨p, hp, q, hq, e1, -⟩ := t.threshold_count
  have reduction_coordinate_height_dichotomy : ∀ u ∈ p_adic_condition D.L h 1, ad D.L ℝ (x + ad D.L ℝ h *ᵥ x) *ᵥ u ∈ p_adic_condition D.L h 1 ∧
      ad D.L ℂ (unit_conjugate (x + ad D.L ℝ h *ᵥ x) - I • unit_conjugate h) *ᵥ unit_conjugate u = unit_conjugate (ad D.L ℝ (x + ad D.L ℝ h *ᵥ x) *ᵥ u) - I • unit_conjugate u :=
    fun u hu => ⟨by
      rw [mem_wt_iff_eigenvalue, twisted_discriminant, mem_wt_iff_eigenvalue.1 hu, mulVec_smul, mulVec_add (ad D.L ℝ h), add_eq_right, e1, mulVec_add, mem_wt_iff_eigenvalue.1 hp,
        mem_wt_iff_eigenvalue.1 hq, show p + q + ((1 : ℝ) • p + (-1 : ℝ) • q) = (2 : ℝ) • p by module, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec,
        t.tower_one_lower_bound (ad_eigenspace_add hp hu) (by norm_num), smul_zero], by
      rw [ad_subtractive_simultaneous_diagonalization_lie, ad_smul_linear_bilinear_symplectic_bounds, sub_mulVec, smul_mulVec, adjoint_action_complex_compat, adjoint_action_complex_compat, mem_wt_iff_eigenvalue.1 hu, one_smul]⟩
  intro u hu
  have h7 := congrArg (· *ᵥ unit_conjugate u) h5
  obtain ⟨a1, bound_iterated⟩ := reduction_coordinate_height_dichotomy u hu
  obtain ⟨a2, k_leq_R_bound⟩ := reduction_coordinate_height_dichotomy _ a1
  simp only [pow_three, ← mulVec_mulVec, neg_mulVec, mulVec_sub, mulVec_smul, bound_iterated, k_leq_R_bound, (reduction_coordinate_height_dichotomy _ a2).2] at h7
  generalize ad D.L ℝ (x + ad D.L ℝ h *ᵥ x) = S at *
  have z_sub_x_ne_zero : S *ᵥ S *ᵥ u = 0 := funext fun i => by
    have := congrArg im (congrFun h7 i)
    simp only [unit_conjugate, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, sub_im, mul_im, neg_im, sub_re, mul_re, I_re,
      I_im, ofReal_re, ofReal_im] at this
    show _ = (0 : ℝ)
    linarith
  have h_sub_ne_zero : S *ᵥ u = 0 := funext fun i => by
    have := congrArg re (congrFun h7 i)
    simp only [z_sub_x_ne_zero, mulVec_zero, Pi.zero_apply, unit_conjugate, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, sub_im, mul_im,
      neg_re, sub_re, mul_re, I_re, I_im, ofReal_re, ofReal_im] at this
    show _ = (0 : ℝ)
    linarith
  rw [bound_iterated, h_sub_ne_zero, show unit_conjugate (0 : vec_2 D.n ℝ) = 0 from funext fun _ => ofReal_zero, zero_sub, neg_smul]

end almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.G
