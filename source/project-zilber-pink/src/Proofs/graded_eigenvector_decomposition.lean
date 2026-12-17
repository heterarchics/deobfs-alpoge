import Proofs.graded_eigenspace_norm
import Proofs.complex_lift_transform_identities

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace automorphic_transfer_framework.analytic_path_structure
open Matrix Complex almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L automorphic_transfer_framework.S Set Filter Topology
open theta_series_lie_algebra (exp_decay_factor real_cast_bound_at_level)
variable {n : ℕ} {D : theta_structure_torus_fourier_theta_series n} {J χ : vec_2 n ℝ} {x y z s : vec_2 n ℂ} {a b : sq_matrix n ℝ} {k : ℕ}

def complex_vector_construction (D : theta_structure_torus_fourier_theta_series n) (J : vec_2 n ℝ) : vec_2 n ℂ := -I • unit_conjugate J - (2 : ℂ)⁻¹ • bounded_of_le ℂ D.w
def special_element_data (D : theta_structure_torus_fourier_theta_series n) (J : vec_2 n ℝ) (x : vec_2 n ℂ) : Prop := x ∈ G D ℂ 1 ∧ ad D.L ℂ (complex_vector_construction D J) *ᵥ x = -x
def kernel_vector_condition (D : theta_structure_torus_fourier_theta_series n) (J : vec_2 n ℝ) (x : vec_2 n ℂ) : Prop := x ∈ G D ℂ 1 ∧ ad D.L ℂ (complex_vector_construction D J) *ᵥ x = 0
def imaginary_part_pairing (D : theta_structure_torus_fourier_theta_series n) (χ : vec_2 n ℝ) (x : vec_2 n ℂ) : ℝ := (unit_conjugate χ ⬝ᵥ ad D.L ℂ x *ᵥ star x).im
structure fixed_weight_structure (D : theta_structure_torus_fourier_theta_series n) (a : sq_matrix n ℝ) : Prop where
  hm : parabolic_automorphism_structure D.L a
  fix : ∀ s ∈ G D ℂ 2, real_cast_bound_at_level a *ᵥ s = s
  w : poly_p D ℂ *ᵥ real_cast_bound_at_level a *ᵥ bounded_of_le ℂ D.w = bounded_of_le ℂ D.w
theorem ad_mul_v_mem_graded {R : Type} [Field R] [CharZero R] {x y : vec_2 n R} (h : x ∈ G D R 0) (h' : y ∈ G D R k) : ad D.L R x *ᵥ y ∈ G D R k := by
  simpa using ad_preserves_grading h h'
theorem ad_mul_v_mem_graded_complex_1_2 (h : x ∈ G D ℂ 1) (h' : y ∈ G D ℂ 1) : ad D.L ℂ x *ᵥ y ∈ G D ℂ 2 := ad_preserves_grading (j := 1) (k := 1) h h'
theorem star_commutes_real_matrix_mul {m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : vec_2 n ℂ) : star (real_cast_bound_at_level A *ᵥ x) = real_cast_bound_at_level A *ᵥ star x :=
  funext fun i => by simp [real_cast_bound_at_level, mulVec, dotProduct]
theorem star_ad_mul_v (x y : vec_2 n ℂ) : star (ad D.L ℂ x *ᵥ y) = ad D.L ℂ (star x) *ᵥ star y :=
  funext fun i => by simp [ad, mulVec, dotProduct, Matrix.sum_apply]
theorem star_coe_real_eq_self (v : vec_2 n ℝ) : star (unit_conjugate v) = unit_conjugate v := funext fun _ => conj_ofReal _
theorem star_mem_graded (h : x ∈ G D ℂ k) : star x ∈ G D ℂ k := G_map_ring_hom (starRingEnd ℂ) h
theorem coe_real_complex_maps_agree : real_cast_bound_at_level (poly_p D ℝ) = poly_p D ℂ ∧ real_cast_bound_at_level (poly_q D ℝ) = poly_q D ℂ ∧ real_cast_bound_at_level (lie_adjoint_and_bilinear_forms D ℝ) = lie_adjoint_and_bilinear_forms D ℂ := ⟨map_idempotent_special_eigenspace_transform_2 ofRealHom, map_idempotent_special_eigenspace_transform_3 ofRealHom, map_idempotent_special_eigenspace_transform_4 ofRealHom⟩
theorem real_complex_coe_ring_hom_agrees : unit_conjugate (bounded_of_le ℝ D.w) = bounded_of_le ℂ D.w := vec_map_rat_cast_compat_ring_hom ofRealHom _
theorem ad_mul_v_coe_real_compat (u v : vec_2 n ℝ) : ad D.L ℂ (unit_conjugate u) *ᵥ unit_conjugate v = unit_conjugate (ad D.L ℝ u *ᵥ v) := by rw [ad_complex_lifts_real, mat_vec_mul_commutes_real_embedding]
theorem real_imag_parts_preserve_G (h : x ∈ G D ℂ k) : ∃ p ∈ G D ℝ k, ∃ q ∈ G D ℝ k, x = unit_conjugate p + I • unit_conjugate q := by
  have := group_G_membership.1 h
  rw [← map_matrix_W_compat ofRealHom] at this
  exact ⟨_, funext fun i => by simpa [W, mulVec, dotProduct, -map_ad_map] using congrArg re (congrFun this i), _,
    funext fun i => by simpa [W, mulVec, dotProduct, -map_ad_map] using congrArg im (congrFun this i), complex_decomposition_graded_complex_eigenspace x⟩
theorem ad_J_action_formula (u : x ∈ G D ℂ k) : ad D.L ℂ (complex_vector_construction D J) *ᵥ x = -I • ad D.L ℂ (unit_conjugate J) *ᵥ x - ((2 : ℂ)⁻¹ * k) • x := by
  rw [complex_vector_construction, ad_subtractive_simultaneous_diagonalization_lie, ad_smul_linear_bilinear_symplectic_bounds, ad_smul_linear_bilinear_symplectic_bounds, sub_mulVec, smul_mulVec, smul_mulVec, ← W, group_G_membership.1 u, smul_smul]
theorem star_J : star (complex_vector_construction D J) = -bounded_of_le ℂ D.w - complex_vector_construction D J := funext fun i => by simp [complex_vector_construction, unit_conjugate, bounded_of_le]; ring
theorem special_element_data.approx_star (u : special_element_data D J x) : kernel_vector_condition D J (star x) := ⟨star_mem_graded u.1, by
  have := congrArg star u.2
  rw [star_ad_mul_v, star_J, ad_subtractive_simultaneous_diagonalization_lie, ad_negation_simultaneous_diagonalization_lie, sub_mulVec, neg_mulVec, ← W, group_G_membership.1 (star_mem_graded u.1), star_neg] at this
  simpa using this⟩
theorem kernel_vector_condition.approx_star (u : kernel_vector_condition D J x) : special_element_data D J (star x) := ⟨star_mem_graded u.1, by
  have := congrArg star u.2
  rw [star_ad_mul_v, star_J, ad_subtractive_simultaneous_diagonalization_lie, ad_negation_simultaneous_diagonalization_lie, sub_mulVec, neg_mulVec, ← W, group_G_membership.1 (star_mem_graded u.1), star_zero, sub_eq_zero] at this
  simpa using this.symm⟩
theorem lift_map_ring_equiv_compat {c : ℂ} (h : ∀ s ∈ G D ℂ 2, ad D.L ℂ y *ᵥ s = -s) (u : x ∈ G D ℂ 1) (v : z ∈ G D ℂ 1) (e : ad D.L ℂ y *ᵥ x = c • x)
    (e' : ad D.L ℂ y *ᵥ z = c • z) (c0 : 2 * c + 1 ≠ 0) : ad D.L ℂ x *ᵥ z = 0 := by
  have := twisted_discriminant (L := D.L) y x z
  rw [h _ (ad_mul_v_mem_graded_complex_1_2 u v), e, e', ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, mulVec_smul] at this
  exact (smul_eq_zero_iff_right c0).1 (by linear_combination (norm := module) -this)
theorem chi_eval_formula (p q : vec_2 n ℝ) : imaginary_part_pairing D χ (unit_conjugate p + I • unit_conjugate q) = -2 * χ ⬝ᵥ ad D.L ℝ p *ᵥ q := by
  have : ad D.L ℂ (unit_conjugate p + I • unit_conjugate q) *ᵥ star (unit_conjugate p + I • unit_conjugate q) = (-2 * I) • unit_conjugate (ad D.L ℝ p *ᵥ q) := by
    rw [star_add, star_smul, star_coe_real_eq_self, star_coe_real_eq_self, star_def, conj_I, ad_additive_adjoint_structure_constants, ad_smul_linear_bilinear_symplectic_bounds, add_mulVec, smul_mulVec, mulVec_add, mulVec_add, mulVec_smul,
      mulVec_smul, ad_self_zero, ad_self_zero, ad_antisymmetric_simultaneous_diagonalization_lie (unit_conjugate q), ad_mul_v_coe_real_compat]
    module
  rw [imaginary_part_pairing, this]; simp [unit_conjugate, dotProduct, Finset.mul_sum, mul_left_comm]
theorem form_conj_negation (x : vec_2 n ℂ) : imaginary_part_pairing D χ (star x) = -imaginary_part_pairing D χ x := by rw [imaginary_part_pairing, star_star, ad_antisymmetric_simultaneous_diagonalization_lie, dotProduct_neg, neg_im, imaginary_part_pairing]
theorem form_scalar_mult (c : ℂ) (x : vec_2 n ℂ) : imaginary_part_pairing D χ (c • x) = ‖c‖ ^ 2 * imaginary_part_pairing D χ x := by
  rw [imaginary_part_pairing, star_smul, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, mulVec_smul, smul_smul, dotProduct_smul, star_def, mul_conj, normSq_eq_norm_sq, smul_eq_mul,
    im_ofReal_mul, imaginary_part_pairing]
theorem special_element_data.neg_2 (P : hermitian_complex_structure D J χ) (u : special_element_data D J x) (v : 0 ≤ imaginary_part_pairing D χ x) : x = 0 := by
  obtain ⟨p, p1, q, -, rfl⟩ := real_imag_parts_preserve_G u.1
  have e := u.2
  rw [ad_J_action_formula u.1, mulVec_add, mulVec_smul, ad_mul_v_coe_real_compat, ad_mul_v_coe_real_compat] at e
  obtain rfl : q = (2 : ℝ) • ad D.L ℝ J *ᵥ p := funext fun i => by
    have := congrArg im (congrFun e i)
    simp [unit_conjugate] at this ⊢
    linarith
  rw [chi_eval_formula, mulVec_smul, dotProduct_smul, smul_eq_mul] at v
  rw [show p = 0 from by_contra fun c => by linarith [P p p1 c]]
  exact funext fun i => by simp [unit_conjugate]
theorem special_element_data.le (P : hermitian_complex_structure D J χ) (u : special_element_data D J x) : imaginary_part_pairing D χ x ≤ 0 := (le_total _ _).elim id fun v => by simp [u.neg_2 P v, imaginary_part_pairing]
theorem kernel_vector_condition.upper_tail_sup (P : hermitian_complex_structure D J χ) (u : kernel_vector_condition D J x) : 0 ≤ imaginary_part_pairing D χ x := by simpa [form_conj_negation] using u.approx_star.le P
theorem fixed_weight_structure.commutator_x (A : fixed_weight_structure D a) (x y : vec_2 n ℂ) : real_cast_bound_at_level a *ᵥ ad D.L ℂ x *ᵥ y = ad D.L ℂ (real_cast_bound_at_level a *ᵥ x) *ᵥ real_cast_bound_at_level a *ᵥ y := (of_real_implies_complex A.hm).commutator_x x y
theorem fixed_weight_structure.zeta_eval_pair (A : fixed_weight_structure D a) (u : x ∈ G D ℂ 1) : poly_p D ℂ *ᵥ real_cast_bound_at_level a *ᵥ x = 0 := by
  have := congrArg (poly_p D ℂ *ᵥ ·) (A.commutator_x (bounded_of_le ℂ D.w) x)
  simpa only [(commutator_span _ _).1, A.w, ← W.eq_1, group_G_membership.1 u, group_G_membership.1 (zero_ring_subsingleton _), Nat.cast_one, Nat.cast_zero, one_smul, zero_smul] using this
theorem fixed_weight_structure.poly_q_is (A : fixed_weight_structure D a) (y) (u : x ∈ G D ℂ 1) :
    poly_q D ℂ *ᵥ real_cast_bound_at_level a *ᵥ ad D.L ℂ y *ᵥ x = ad D.L ℂ (poly_p D ℂ *ᵥ real_cast_bound_at_level a *ᵥ y) *ᵥ poly_q D ℂ *ᵥ real_cast_bound_at_level a *ᵥ x := by
  rw [A.commutator_x, (commutator_span _ _).2.1, A.zeta_eval_pair u, mulVec_zero, add_zero]
theorem fixed_weight_structure.unit_factor_of_two (A : fixed_weight_structure D a) (u : x ∈ G D ℂ 1) : imaginary_part_pairing D χ (poly_q D ℂ *ᵥ real_cast_bound_at_level a *ᵥ x) = imaginary_part_pairing D χ x := by
  have := congrArg (lie_adjoint_and_bilinear_forms D ℂ *ᵥ ·) (A.commutator_x x (star x))
  simp only [A.fix _ (ad_mul_v_mem_graded_complex_1_2 u (star_mem_graded u)), (e_operators_on_grade_two (ad_mul_v_mem_graded_complex_1_2 u (star_mem_graded u))).2.2, (commutator_span (real_cast_bound_at_level a *ᵥ x) _).2.2, A.zeta_eval_pair u, A.zeta_eval_pair (star_mem_graded u), ad_zero_simultaneous_diagonalization_lie, zero_mulVec,
    mulVec_zero, add_zero, zero_add] at this
  rw [imaginary_part_pairing, imaginary_part_pairing, this, ← coe_real_complex_maps_agree.2.1, star_commutes_real_matrix_mul, star_commutes_real_matrix_mul]
theorem fixed_weight_structure.weight_inverse_exists (A : fixed_weight_structure D a) (P : hermitian_complex_structure D J χ) (u : kernel_vector_condition D J x) (v : special_element_data D J (poly_q D ℂ *ᵥ real_cast_bound_at_level a *ᵥ x)) : x = 0 :=
  star_eq_zero.1 (u.approx_star.neg_2 P (by rw [form_conj_negation, ← A.unit_factor_of_two u.1]; exact neg_nonneg.2 (v.le P)))
theorem fixed_weight_structure.is_idempotent (A : fixed_weight_structure D a) (x) : poly_p D ℂ *ᵥ real_cast_bound_at_level a *ᵥ poly_p D ℂ *ᵥ x = poly_p D ℂ *ᵥ real_cast_bound_at_level a *ᵥ x := by
  conv_rhs => rw [← c_vertex_element (D := D) x, mulVec_add, mulVec_add, mulVec_add, mulVec_add, A.zeta_eval_pair (identity_map_ofReal x), A.fix _ (double_poly_map x), (e_operators_on_grade_two (double_poly_map x)).1, add_zero,
    add_zero]
variable (h : is_admissible_sub D J)
include h
theorem element_in_zero_eigenspace : complex_vector_construction D J ∈ G D ℂ 0 := sub_mem (Submodule.smul_mem _ _ (real_to_complex_G_embedding h.1)) (Submodule.smul_mem _ _ w_is_grade_zero)
theorem ad_action_negates_eigenspace_two (u : s ∈ G D ℂ 2) : ad D.L ℂ (complex_vector_construction D J) *ᵥ s = -s := by
  rw [ad_J_action_formula u, ad_x_mul_vec_G2_eigenvalue (perturbation_weight h) _ u, complex_lift_vanishes h]; simp
theorem ad_action_maps_eigenspace_one (u : x ∈ G D ℂ 1) : special_element_data D J (ad D.L ℂ (complex_vector_construction D J) *ᵥ x) ∧ kernel_vector_condition D J (x + ad D.L ℂ (complex_vector_construction D J) *ᵥ x) := by
  have e : ∀ v ∈ G D ℝ 1, ad D.L ℂ (unit_conjugate J) *ᵥ ad D.L ℂ (unit_conjugate J) *ᵥ unit_conjugate v = -(4 : ℂ)⁻¹ • unit_conjugate v := fun v m => by
    have := (h.2.2.1.choose_spec v m).1
    rw [smul_mulVec, pow_two, ← mulVec_mulVec] at this
    rw [ad_mul_v_coe_real_compat, ad_mul_v_coe_real_compat, show ad D.L ℝ J *ᵥ _ = -(4 : ℝ)⁻¹ • v by linear_combination (norm := module) (4 : ℝ)⁻¹ • this]
    exact funext fun i => by simp [unit_conjugate]
  have e' : ad D.L ℂ (unit_conjugate J) *ᵥ ad D.L ℂ (unit_conjugate J) *ᵥ x = -(4 : ℂ)⁻¹ • x := by
    obtain ⟨p, p1, q, q_bracket_bound, rfl⟩ := real_imag_parts_preserve_G u
    simp only [mulVec_add, mulVec_smul, e p p1, e q q_bracket_bound]; module
  have : ad D.L ℂ (complex_vector_construction D J) *ᵥ ad D.L ℂ (complex_vector_construction D J) *ᵥ x = -(ad D.L ℂ (complex_vector_construction D J) *ᵥ x) := by
    rw [ad_J_action_formula (ad_mul_v_mem_graded (element_in_zero_eigenspace h) u), ad_J_action_formula u, mulVec_sub, mulVec_smul, mulVec_smul, e']
    linear_combination (norm := module) I_mul_I • (-(4 : ℂ)⁻¹ • x)
  exact ⟨⟨ad_mul_v_mem_graded (element_in_zero_eigenspace h) u, this⟩, add_mem u (ad_mul_v_mem_graded (element_in_zero_eigenspace h) u), by rw [mulVec_add, this, add_neg_cancel]⟩
theorem ad_action_cubed_on_eigenspace_zero (u : x ∈ G D ℂ 0) : ad D.L ℂ (complex_vector_construction D J) *ᵥ ad D.L ℂ (complex_vector_construction D J) *ᵥ ad D.L ℂ (complex_vector_construction D J) *ᵥ x = ad D.L ℂ (complex_vector_construction D J) *ᵥ x := by
  have e : ∀ v ∈ G D ℝ 0, ad D.L ℂ (unit_conjugate J) *ᵥ ad D.L ℂ (unit_conjugate J) *ᵥ ad D.L ℂ (unit_conjugate J) *ᵥ unit_conjugate v = -(ad D.L ℂ (unit_conjugate J) *ᵥ unit_conjugate v) := fun v m => by
    have := (h.2.1 v m).1
    rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec] at this
    rw [ad_mul_v_coe_real_compat, ad_mul_v_coe_real_compat, ad_mul_v_coe_real_compat, this]
    exact funext fun i => ofReal_neg _
  have e' : ad D.L ℂ (unit_conjugate J) *ᵥ ad D.L ℂ (unit_conjugate J) *ᵥ ad D.L ℂ (unit_conjugate J) *ᵥ x = -(ad D.L ℂ (unit_conjugate J) *ᵥ x) := by
    obtain ⟨p, p1, q, q_bracket_bound, rfl⟩ := real_imag_parts_preserve_G u
    simp only [mulVec_add, mulVec_smul, e p p1, e q q_bracket_bound]; module
  rw [ad_J_action_formula (ad_mul_v_mem_graded (element_in_zero_eigenspace h) (ad_mul_v_mem_graded (element_in_zero_eigenspace h) u)), ad_J_action_formula (ad_mul_v_mem_graded (element_in_zero_eigenspace h) u), ad_J_action_formula u]
  simp only [Nat.cast_zero, mul_zero, zero_smul, sub_zero, mulVec_smul, e']
  linear_combination (norm := module) I_mul_I • (I • ad D.L ℂ (unit_conjugate J) *ᵥ x)
theorem action_end (x : vec_2 n ℂ) : poly_p D ℂ *ᵥ ad D.L ℂ (complex_vector_construction D J) *ᵥ x = ad D.L ℂ (complex_vector_construction D J) *ᵥ poly_p D ℂ *ᵥ x ∧
    poly_q D ℂ *ᵥ ad D.L ℂ (complex_vector_construction D J) *ᵥ x = ad D.L ℂ (complex_vector_construction D J) *ᵥ poly_q D ℂ *ᵥ x ∧
    lie_adjoint_and_bilinear_forms D ℂ *ᵥ ad D.L ℂ (complex_vector_construction D J) *ᵥ x = ad D.L ℂ (complex_vector_construction D J) *ᵥ lie_adjoint_and_bilinear_forms D ℂ *ᵥ x := by
  simpa only [e_operators_on_grade_zero (element_in_zero_eigenspace h), ad_zero_simultaneous_diagonalization_lie, zero_mulVec, add_zero] using commutator_span (D := D) (complex_vector_construction D J) x
theorem ad_eigenvector_annihilates_s (u : ad D.L ℂ (complex_vector_construction D J) *ᵥ x = -x) (v : s ∈ G D ℂ 2) : ad D.L ℂ x *ᵥ s = 0 := by
  rw [← neg_neg x, ← u, ad_negation_simultaneous_diagonalization_lie, neg_mulVec, ad_x_mul_vec_G2_eigenvalue (perturbation_weight h) _ v, ad_mul_vec_is_zero, mul_zero, zero_smul, neg_zero]
theorem exists_valuation (A : fixed_weight_structure D a) (B : fixed_weight_structure D b) (e : a * b = 1) {η : vec_2 n ℂ} (t : ad D.L ℂ (complex_vector_construction D J) *ᵥ η = -η)
    (f : ad D.L ℂ (complex_vector_construction D J) *ᵥ ad D.L ℂ (complex_vector_construction D J) *ᵥ real_cast_bound_at_level b *ᵥ (complex_vector_construction D J + η) = ad D.L ℂ (complex_vector_construction D J) *ᵥ real_cast_bound_at_level b *ᵥ (complex_vector_construction D J + η)) :
    special_element_data D J (poly_q D ℂ *ᵥ η) ∧ (∀ χ, hermitian_complex_structure D J χ → -imaginary_part_pairing D χ (poly_q D ℂ *ᵥ η) ≤ 4 * (unit_conjugate χ ⬝ᵥ lie_adjoint_and_bilinear_forms D ℂ *ᵥ η).im) ∧
      ad D.L ℂ (poly_p D ℂ *ᵥ real_cast_bound_at_level a *ᵥ complex_vector_construction D J) *ᵥ (poly_q D ℂ *ᵥ real_cast_bound_at_level a *ᵥ bounded_of_le ℂ D.w + poly_q D ℂ *ᵥ η) = 0 := by
  have P : hermitian_complex_structure D J h.2.2.1.choose := fun v m => (h.2.2.1.choose_spec v m).2
  have ad_orthogonality : ∀ x, real_cast_bound_at_level a *ᵥ real_cast_bound_at_level b *ᵥ x = x := fun x => by rw [mulVec_mulVec, ← conj_mul_multiplicative, e, one_is_one, one_mulVec]
  have t0 : ad D.L ℂ (complex_vector_construction D J) *ᵥ poly_p D ℂ *ᵥ η = -(poly_p D ℂ *ᵥ η) := by rw [← (action_end h η).1, t, mulVec_neg]
  have t1 : special_element_data D J (poly_q D ℂ *ᵥ η) := ⟨identity_map_ofReal η, by rw [← (action_end h η).2.1, t, mulVec_neg]⟩
  obtain ⟨c0, c1, c2⟩ : poly_p D ℂ *ᵥ (complex_vector_construction D J + η) = complex_vector_construction D J + poly_p D ℂ *ᵥ η ∧ poly_q D ℂ *ᵥ (complex_vector_construction D J + η) = poly_q D ℂ *ᵥ η ∧
    lie_adjoint_and_bilinear_forms D ℂ *ᵥ (complex_vector_construction D J + η) = lie_adjoint_and_bilinear_forms D ℂ *ᵥ η := by simp only [mulVec_add, e_operators_on_grade_zero (element_in_zero_eigenspace h), zero_add, and_self]
  have y2 : ∀ s ∈ G D ℂ 2, ad D.L ℂ (complex_vector_construction D J + η) *ᵥ s = -s ∧ ad D.L ℂ (poly_p D ℂ *ᵥ (complex_vector_construction D J + η)) *ᵥ s = -s := fun s u => by
    rw [c0, ad_additive_adjoint_structure_constants, ad_additive_adjoint_structure_constants, add_mulVec, add_mulVec, ad_action_negates_eigenspace_two h u, ad_eigenvector_annihilates_s h t u, ad_eigenvector_annihilates_s h t0 u, add_zero, and_self]
  have one_le_y_x : ∀ x ∈ G D ℂ 1, special_element_data D J (ad D.L ℂ (poly_p D ℂ *ᵥ (complex_vector_construction D J + η)) *ᵥ x) := fun x u => ⟨ad_mul_v_mem_graded (zero_ring_subsingleton _) u, by
    have j : ∀ x, ad D.L ℂ (complex_vector_construction D J) *ᵥ ad D.L ℂ (poly_p D ℂ *ᵥ η) *ᵥ x = -(ad D.L ℂ (poly_p D ℂ *ᵥ η) *ᵥ x) +
      ad D.L ℂ (poly_p D ℂ *ᵥ η) *ᵥ ad D.L ℂ (complex_vector_construction D J) *ᵥ x := fun x => by rw [twisted_discriminant, t0, ad_negation_simultaneous_diagonalization_lie, neg_mulVec]
    have r := (ad_action_maps_eigenspace_one h (ad_mul_v_mem_graded (zero_ring_subsingleton η) u)).1.2
    rw [j, mulVec_add, mulVec_neg, j, j, (ad_action_maps_eigenspace_one h u).1.2, mulVec_neg] at r
    rw [c0, ad_additive_adjoint_structure_constants, add_mulVec, mulVec_add, j, (ad_action_maps_eigenspace_one h u).1.2]
    linear_combination (norm := module) -(2 : ℂ)⁻¹ • r⟩
  generalize complex_vector_construction D J + η = y at f c0 c1 c2 y2 one_le_y_x
  have total_scale : lie_adjoint_and_bilinear_forms D ℂ *ᵥ real_cast_bound_at_level b *ᵥ y = 0 := by
    have := congrArg (lie_adjoint_and_bilinear_forms D ℂ *ᵥ ·) f
    simp only [(action_end h _).2.2, ad_action_negates_eigenspace_two h (double_poly_map _), mulVec_neg, neg_neg] at this
    linear_combination (norm := module) (2 : ℂ)⁻¹ • this
  have integer_matrix_one : kernel_vector_condition D J (poly_q D ℂ *ᵥ real_cast_bound_at_level b *ᵥ y) := ⟨identity_map_ofReal _, by
    have := congrArg (poly_q D ℂ *ᵥ ·) f
    simp only [(action_end h _).2.1, (ad_action_maps_eigenspace_one h (identity_map_ofReal _)).1.2] at this
    linear_combination (norm := module) -(2 : ℂ)⁻¹ • this⟩
  have k := A.commutator_x (bounded_of_le ℂ D.w) (real_cast_bound_at_level b *ᵥ y)
  rw [ad_orthogonality, ← c_vertex_element (D := D) (real_cast_bound_at_level b *ᵥ y), total_scale, add_zero, ← W, mulVec_add, group_G_membership.1 (zero_ring_subsingleton _), group_G_membership.1 (identity_map_ofReal _), Nat.cast_zero, zero_smul, zero_add,
    Nat.cast_one, one_smul] at k
  have matrix_right_inverse := congrArg (poly_q D ℂ *ᵥ ·) k
  have matrix_left_inverse := congrArg (lie_adjoint_and_bilinear_forms D ℂ *ᵥ ·) k
  simp only [(commutator_span (real_cast_bound_at_level a *ᵥ _) y).2, A.w, ← W.eq_1, c1, c2, group_G_membership.1 (identity_map_ofReal _), group_G_membership.1 (double_poly_map _), Nat.cast_one, one_smul,
    ad_antisymmetric_simultaneous_diagonalization_lie _ (poly_p D ℂ *ᵥ y), (y2 _ (double_poly_map _)).2, neg_neg] at matrix_right_inverse matrix_left_inverse
  have exists_z_prime := A.weight_inverse_exists P integer_matrix_one (matrix_right_inverse ▸ ⟨add_mem (identity_map_ofReal _) (neg_mem (one_le_y_x _ (identity_map_ofReal _)).1), by
    rw [mulVec_add, mulVec_neg, t1.2, (one_le_y_x _ (identity_map_ofReal _)).2, neg_add]⟩)
  have z0 : poly_p D ℂ *ᵥ real_cast_bound_at_level b *ᵥ y = real_cast_bound_at_level b *ᵥ y := by simpa only [total_scale, exists_z_prime, add_zero] using c_vertex_element (D := D) (real_cast_bound_at_level b *ᵥ y)
  rw [exists_z_prime, mulVec_zero, mulVec_zero] at matrix_right_inverse matrix_left_inverse
  have tt : ad D.L ℂ (poly_p D ℂ *ᵥ η) *ᵥ poly_q D ℂ *ᵥ η = 0 := by
    have r := (one_le_y_x _ t1.1).2
    rw [c0, ad_additive_adjoint_structure_constants, add_mulVec, t1.2, mulVec_add, mulVec_neg, t1.2, twisted_discriminant, t0, t1.2, ad_negation_simultaneous_diagonalization_lie, neg_mulVec, mulVec_neg] at r
    linear_combination (norm := module) -r
  have U := add_mem (identity_map_ofReal (D := D) (real_cast_bound_at_level a *ᵥ bounded_of_le ℂ D.w)) (identity_map_ofReal η)
  have u0 : ad D.L ℂ (poly_p D ℂ *ᵥ y) *ᵥ (poly_q D ℂ *ᵥ real_cast_bound_at_level a *ᵥ bounded_of_le ℂ D.w + poly_q D ℂ *ᵥ η) = 0 := by
    rw [mulVec_add, ← add_neg_eq_zero.1 matrix_right_inverse.symm, c0, ad_additive_adjoint_structure_constants, add_mulVec, t1.2, tt, add_zero, add_neg_cancel]
  have boolean_component_weight : ∀ χ, imaginary_part_pairing D χ (poly_q D ℂ *ᵥ real_cast_bound_at_level a *ᵥ bounded_of_le ℂ D.w + poly_q D ℂ *ᵥ η) - imaginary_part_pairing D χ (poly_q D ℂ *ᵥ η) = 4 * (unit_conjugate χ ⬝ᵥ lie_adjoint_and_bilinear_forms D ℂ *ᵥ η).im := fun χ => by
    have r : ∀ M : sq_matrix n ℝ, real_cast_bound_at_level M *ᵥ real_cast_bound_at_level a *ᵥ bounded_of_le ℂ D.w = unit_conjugate (M *ᵥ a *ᵥ bounded_of_le ℝ D.w) := fun M => by rw [mat_vec_mul_commutes_real_embedding, mat_vec_mul_commutes_real_embedding, real_complex_coe_ring_hom_agrees]; rfl
    obtain ⟨p, -, q, -, o⟩ := real_imag_parts_preserve_G (identity_map_ofReal (D := D) η)
    have unit_shift_lemma := congrArg (fun v => (unit_conjugate χ ⬝ᵥ v).im) matrix_left_inverse
    generalize lie_adjoint_and_bilinear_forms D ℂ *ᵥ η = ζ at unit_shift_lemma ⊢
    rw [o, ← coe_real_complex_maps_agree.2.1, r] at unit_shift_lemma ⊢
    rw [← add_assoc, show unit_conjugate _ + unit_conjugate _ = unit_conjugate (_ + _) from funext fun _ => (ofReal_add _ _).symm, chi_eval_formula, chi_eval_formula, ad_additive_adjoint_structure_constants, add_mulVec, dotProduct_add]
    simp only [← coe_real_complex_maps_agree.2.2, r, mulVec_add, mulVec_smul, ad_mul_v_coe_real_compat, dotProduct_add, dotProduct_smul, smul_eq_mul,
      show ∀ v, unit_conjugate χ ⬝ᵥ unit_conjugate v = ((χ ⬝ᵥ v : ℝ) : ℂ) from fun v => by simp [unit_conjugate, dotProduct]] at unit_shift_lemma
    simp [-mulVec_mulVec] at unit_shift_lemma
    linarith
  generalize poly_q D ℂ *ᵥ real_cast_bound_at_level a *ᵥ bounded_of_le ℂ D.w + poly_q D ℂ *ᵥ η = u at U u0 boolean_component_weight
  have g_at_base : real_cast_bound_at_level b *ᵥ y ∈ G D ℂ 0 := z0 ▸ zero_ring_subsingleton _
  have iterate_f_bound : ∀ x, kernel_vector_condition D J x → ad D.L ℂ (real_cast_bound_at_level b *ᵥ y) *ᵥ x = 0 := fun x v => A.weight_inverse_exists P ⟨ad_mul_v_mem_graded g_at_base v.1, by
    have r := (ad_action_maps_eigenspace_one h (ad_mul_v_mem_graded g_at_base v.1)).1.2
    rw [twisted_discriminant _ _ x, v.2, mulVec_zero, add_zero] at r ⊢
    rw [twisted_discriminant, f, v.2, mulVec_zero, add_zero] at r
    linear_combination (norm := module) (2 : ℂ)⁻¹ • r⟩ (by rw [A.poly_q_is _ v.1, ad_orthogonality]; exact one_le_y_x _ (identity_map_ofReal _))
  have metric_det_is_unit : ad D.L ℂ (real_cast_bound_at_level b *ᵥ y) *ᵥ poly_q D ℂ *ᵥ real_cast_bound_at_level b *ᵥ u = 0 := by rw [← z0, ← B.is_idempotent, ← B.poly_q_is _ U, u0, mulVec_zero, mulVec_zero]
  obtain ⟨q_bracket_bound, pm_identity⟩ := ad_action_maps_eigenspace_one h (identity_map_ofReal (D := D) (real_cast_bound_at_level b *ᵥ u))
  have up : kernel_vector_condition D J (poly_q D ℂ *ᵥ real_cast_bound_at_level b *ᵥ u) := ⟨identity_map_ofReal _, q_bracket_bound.neg_2 P (by
    have := iterate_f_bound _ pm_identity
    rw [mulVec_add, metric_det_is_unit, zero_add] at this
    rw [imaginary_part_pairing, lift_map_ring_equiv_compat (y := real_cast_bound_at_level b *ᵥ y) (c := 0) (fun s v => by rw [← B.fix s v, ← B.commutator_x, (y2 s v).1, mulVec_neg]) q_bracket_bound.1 q_bracket_bound.approx_star.1
      (by rw [this, zero_smul]) (by rw [iterate_f_bound _ q_bracket_bound.approx_star, zero_smul]) (by simp)]
    simp)⟩
  refine ⟨t1, fun χ v => by linarith [boolean_component_weight χ, up.upper_tail_sup v, B.unit_factor_of_two (χ := χ) U], ?_⟩
  have := A.poly_q_is (complex_vector_construction D J) up.1
  rw [up.2, mulVec_zero, mulVec_zero, eq_sub_of_add_eq (show poly_q D ℂ *ᵥ real_cast_bound_at_level b *ᵥ u + _ = _ by
    simpa only [B.zeta_eval_pair U, zero_add] using c_vertex_element (D := D) (real_cast_bound_at_level b *ᵥ u)), mulVec_sub, ad_orthogonality, A.fix _ (double_poly_map _), mulVec_sub, (e_operators_on_grade_one U).2.1,
    (e_operators_on_grade_two (double_poly_map _)).2.1, sub_zero] at this
  exact this.symm
omit h in
theorem imag_det_lower_bound {X : sq_matrix n ℂ} (h : ∀ (c : ℂ) x, x ≠ 0 → X *ᵥ x = c • x → 1 ≤ ‖c‖) : 1 ≤ ‖X.det‖ := by
  rw [det_eq_prod_roots_charpoly]
  refine Multiset.prod_induction (fun z : ℂ => 1 ≤ ‖z‖) _ (fun a b u v => norm_mul a b ▸ one_le_mul_of_one_le_of_one_le u v) norm_one.ge
    fun c u => ?_
  obtain ⟨x, x0, e⟩ := exists_mulVec_eq_zero_iff.2 ((eval_charpoly X c).symm.trans (Polynomial.isRoot_of_mem_roots u))
  exact h c x x0 ((sub_eq_zero.1 (sub_mulVec _ _ x ▸ e)).symm.trans (funext fun i => by simp [scalar_apply, mulVec_diagonal]))
def projection_matrix (D : theta_structure_torus_fourier_theta_series n) (J : vec_2 n ℝ) : sq_matrix n ℂ := (2 : ℂ)⁻¹ • (ad D.L ℂ (complex_vector_construction D J) - 1) * ad D.L ℂ (complex_vector_construction D J) * poly_p D ℂ
def q_bracket_bound (D : theta_structure_torus_fourier_theta_series n) (J : vec_2 n ℝ) : sq_matrix n ℂ := -(ad D.L ℂ (complex_vector_construction D J) * poly_q D ℂ)
theorem det_is_involution (B : fixed_weight_structure D b) : 1 ≤ ‖(1 + q_bracket_bound D J * (real_cast_bound_at_level b - 1)).det‖ := imag_det_lower_bound fun c x x0 e => by
  have P : hermitian_complex_structure D J h.2.2.1.choose := fun v m => (h.2.2.1.choose_spec v m).2
  by_cases c1 : c = 1
  · rw [c1, norm_one]
  have submatrix_2 : ∀ (c : ℂ) x, special_element_data D J x → special_element_data D J (c • x) := fun c x u => ⟨Submodule.smul_mem _ _ u.1, by rw [mulVec_smul, u.2, smul_neg]⟩
  rw [add_mulVec, one_mulVec, q_bracket_bound, ← mulVec_mulVec, neg_mulVec, ← mulVec_mulVec] at e
  have u : special_element_data D J x := by
    have := submatrix_2 (1 - c)⁻¹ _ (ad_action_maps_eigenspace_one h (identity_map_ofReal ((real_cast_bound_at_level b - 1) *ᵥ x))).1
    rwa [show _ *ᵥ _ *ᵥ _ = (1 - c) • x by linear_combination (norm := module) -e, inv_smul_smul₀ (sub_ne_zero.2 (Ne.symm c1))] at this
  rw [sub_mulVec, one_mulVec, mulVec_sub, (e_operators_on_grade_one u.1).2.1, mulVec_sub, u.2] at e
  have v := (ad_action_maps_eigenspace_one h (identity_map_ofReal (real_cast_bound_at_level b *ᵥ x))).2
  have k := B.unit_factor_of_two (χ := h.2.2.1.choose) u.1
  rw [show poly_q D ℂ *ᵥ real_cast_bound_at_level b *ᵥ x = (poly_q D ℂ *ᵥ real_cast_bound_at_level b *ᵥ x + ad D.L ℂ (complex_vector_construction D J) *ᵥ poly_q D ℂ *ᵥ real_cast_bound_at_level b *ᵥ x) + c • x by
    linear_combination (norm := module) e] at k
  have u' := submatrix_2 c x u
  generalize _ + ad D.L ℂ (complex_vector_construction D J) *ᵥ _ = z at v k
  rw [imaginary_part_pairing, star_add, ad_additive_adjoint_structure_constants, add_mulVec, mulVec_add, mulVec_add, lift_map_ring_equiv_compat (c := 0) (fun _ => ad_action_negates_eigenspace_two h) v.1 u'.approx_star.1 (by rw [v.2, zero_smul])
    (by rw [u'.approx_star.2, zero_smul]) (by simp), lift_map_ring_equiv_compat (c := -1) (fun _ => ad_action_negates_eigenspace_two h) u'.1 v.approx_star.1 (by rw [u'.2, neg_one_smul])
    (by rw [v.approx_star.2, neg_one_smul]) (by norm_num), add_zero, zero_add, dotProduct_add, add_im, ← imaginary_part_pairing, ← imaginary_part_pairing, form_scalar_mult] at k
  have := v.upper_tail_sup P
  have := lt_of_not_ge (mt (u.neg_2 P) x0)
  exact (one_le_sq_iff_one_le_abs _).1 (by nlinarith) |>.trans (abs_norm c).le
theorem bounded_det (B : fixed_weight_structure D b) : (1 + (projection_matrix D J + q_bracket_bound D J + lie_adjoint_and_bilinear_forms D ℂ) * (real_cast_bound_at_level b - 1)).det = (1 + projection_matrix D J * (real_cast_bound_at_level b - 1)).det * (1 + q_bracket_bound D J * (real_cast_bound_at_level b - 1)).det := by
  have integer_matrix_one : projection_matrix D J * (real_cast_bound_at_level b - 1) * q_bracket_bound D J = 0 := eigenvector_separation fun v => by
    have u := neg_mem (ad_mul_v_mem_graded (element_in_zero_eigenspace h) (identity_map_ofReal v))
    simp only [projection_matrix, q_bracket_bound, ← mulVec_mulVec, neg_mulVec, sub_mulVec (real_cast_bound_at_level b), one_mulVec, mulVec_sub (poly_p D ℂ), B.zeta_eval_pair u, (e_operators_on_grade_one u).1, sub_zero,
      mulVec_zero, zero_mulVec]
  have total_scale : (real_cast_bound_at_level b - 1) * lie_adjoint_and_bilinear_forms D ℂ = 0 := eigenvector_separation fun v => by rw [← mulVec_mulVec, sub_mulVec, B.fix _ (double_poly_map v), one_mulVec, sub_self, zero_mulVec]
  generalize real_cast_bound_at_level b - 1 = c at integer_matrix_one total_scale
  rw [show 1 + (projection_matrix D J + q_bracket_bound D J + lie_adjoint_and_bilinear_forms D ℂ) * c = (1 + projection_matrix D J * c) * (1 + q_bracket_bound D J * c) * (1 + lie_adjoint_and_bilinear_forms D ℂ * c) by
    linear_combination (norm := noncomm_ring) -(integer_matrix_one * c * (1 + lie_adjoint_and_bilinear_forms D ℂ * c)) - (projection_matrix D J + q_bracket_bound D J) * total_scale * c, det_mul, det_mul,
    det_one_add_mul_comm (lie_adjoint_and_bilinear_forms D ℂ), total_scale, add_zero, det_one, mul_one]
theorem uniform_bound_on_J_prime (cone : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) : ∃ C : ℝ, ∀ a b J', fixed_weight_structure D a → fixed_weight_structure D b → a * b = 1 → J' ∈ has_relatively_compact_range D J → poly_p D ℂ *ᵥ real_cast_bound_at_level a *ᵥ complex_vector_construction D J = complex_vector_construction D J' →
    1 ≤ ‖(1 + projection_matrix D J * (real_cast_bound_at_level b - 1)).det‖ ∧ ‖J'‖ ≤ C * ‖(1 + projection_matrix D J * (real_cast_bound_at_level b - 1)).det‖ ^ 2 := by
  obtain ⟨m, L', α, β, A⟩ := val_adjugate D
  obtain ⟨c1, -, -, -, C, _, c2, -⟩ := cone ⟨m, L', _, A.special_mu_set h⟩
  obtain ⟨K, -, k⟩ := ((map_int_poly_to_rat ℝ α).mulVecLin.domRestrict (G D ℝ 0 ⊓ ⨅ z ∈ {z ∈ G D ℝ 0 | map_int_poly_to_rat ℝ α *ᵥ z = 0},
    LinearMap.ker (dotProductBilin ℝ ℝ z ∘ₗ (transpose_relation D.L ℝ).mulVecLin))).exists_antilipschitzWith (LinearMap.ker_eq_bot'.2 fun ⟨d, d0, d1⟩ q => by
      simp only [SetLike.mem_coe, Submodule.mem_iInf] at d1
      exact Subtype.ext (A.cast_vec_int_to_rat h d0 q (d1 _ ⟨w_is_grade_zero, A.alpha_mul_w_zero⟩) (d1 _ ⟨d0, q⟩)))
  refine ⟨‖J‖ + K * (C + ‖map_int_poly_to_rat ℝ α *ᵥ J‖), fun a b J' holds_for_all_large_primes_def Ab e p f => ?_⟩
  have ad_orthogonality : map_int_poly_to_rat ℂ α * map_int_poly_to_rat ℂ β = 1 := by rw [← matrix_map_rat_cast_mul, A.inv, matrix_map_rat_cast_one]
  have kappa_injective : ∀ v, poly_p D ℂ * ad D.L ℂ (map_int_poly_to_rat ℂ β *ᵥ map_int_poly_to_rat ℂ α *ᵥ v - v) = 0 := fun v => A.alpha_mul_x_zero_iff.1 (by rw [mulVec_sub, A.alpha_beta_projection_identity, sub_self])
  have t : ∀ a b, fixed_weight_structure D a → a * b = 1 → map_int_poly_to_rat ℂ α * real_cast_bound_at_level a * map_int_poly_to_rat ℂ β * map_int_poly_to_rat ℂ α = map_int_poly_to_rat ℂ α * real_cast_bound_at_level a := fun a b u e => eigenvector_separation fun v => by
    simp only [← mulVec_mulVec]
    rw [← sub_eq_zero, ← mulVec_sub, ← mulVec_sub, A.alpha_mul_x_zero_iff, (of_real_implies_complex u.hm).ad_linear_expansion (g' := real_cast_bound_at_level b) (by rw [← conj_mul_multiplicative, e, one_is_one])]
    refine eigenvector_separation fun z => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← u.is_idempotent, mulVec_mulVec _ (poly_p D ℂ) (ad D.L ℂ _), kappa_injective, zero_mulVec, mulVec_zero,
      mulVec_zero, zero_mulVec]
  have t1 := t a b holds_for_all_large_primes_def e
  have st : (map_int_poly_to_rat ℂ α * real_cast_bound_at_level a * map_int_poly_to_rat ℂ β).map star = map_int_poly_to_rat ℂ α * real_cast_bound_at_level a * map_int_poly_to_rat ℂ β := by ext; simp [mul_apply, map_int_poly_to_rat, real_cast_bound_at_level]
  have inv_apply_2 : map_int_poly_to_rat ℂ α * real_cast_bound_at_level a * map_int_poly_to_rat ℂ β * (map_int_poly_to_rat ℂ α * real_cast_bound_at_level b * map_int_poly_to_rat ℂ β) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, t1, Matrix.mul_assoc _ (real_cast_bound_at_level a), ← conj_mul_multiplicative, e, one_is_one, Matrix.mul_one, ad_orthogonality]
  have am : ∀ J, map_int_poly_to_rat ℂ α *ᵥ complex_vector_construction D J = -I • unit_conjugate (map_int_poly_to_rat ℝ α *ᵥ J) := fun J => by
    rw [complex_vector_construction, mulVec_sub, mulVec_smul, mulVec_smul, A.alpha_mul_w_zero, smul_zero, sub_zero, mat_vec_mul_commutes_real_embedding, ← rational_matrix_map_compat ofRealHom]; rfl
  have d1 : (1 + projection_matrix D J * (real_cast_bound_at_level b - 1)).det = (1 + (map_int_poly_to_rat ℂ α * real_cast_bound_at_level b * map_int_poly_to_rat ℂ β - 1) * data_bundle_almost_complex_lattice_automorphic.pm ⟨m, L', _, A.special_mu_set h⟩ (map_int_poly_to_rat ℝ α *ᵥ J)).det := by
    have e1 : projection_matrix D J = projection_matrix D J * map_int_poly_to_rat ℂ β * map_int_poly_to_rat ℂ α := eigenvector_separation fun v => by
      have := congrArg (· *ᵥ complex_vector_construction D J) (kappa_injective v)
      simp only [← mulVec_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie _ (complex_vector_construction D J), mulVec_neg, (action_end h _).1, zero_mulVec, neg_eq_zero, mulVec_sub, sub_eq_zero] at this
      simp only [projection_matrix, ← mulVec_mulVec, this]
    have e2 : map_int_poly_to_rat ℂ α * projection_matrix D J = data_bundle_almost_complex_lattice_automorphic.pm ⟨m, L', _, A.special_mu_set h⟩ (map_int_poly_to_rat ℝ α *ᵥ J) * map_int_poly_to_rat ℂ α := eigenvector_separation fun v => by
      simp only [projection_matrix, data_bundle_almost_complex_lattice_automorphic.pm, data_bundle_almost_complex_lattice_automorphic.embed_right_real, pow_two, ← mulVec_mulVec, smul_mulVec, sub_mulVec, one_mulVec, mulVec_smul, mulVec_sub, A.alpha_adjoint_bilinear, am, ad_smul_linear_bilinear_symplectic_bounds]
      rw [mulVec_mulVec v, A.alpha_mul_projection_eq_alpha]
      linear_combination (norm := module) I_mul_I • ((2 : ℂ)⁻¹ • ad L' ℂ (unit_conjugate (map_int_poly_to_rat ℝ α *ᵥ J)) *ᵥ ad L' ℂ (unit_conjugate (map_int_poly_to_rat ℝ α *ᵥ J)) *ᵥ map_int_poly_to_rat ℂ α *ᵥ v)
    have t2 := t b a Ab (mul_eq_one_comm.1 e)
    generalize map_int_poly_to_rat ℂ α * real_cast_bound_at_level b * map_int_poly_to_rat ℂ β = b' at t2
    rw [e1, Matrix.mul_assoc, det_one_add_mul_comm, Matrix.mul_sub, ← t2, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_assoc b',
      ← Matrix.mul_assoc (map_int_poly_to_rat ℂ α), e2, Matrix.mul_assoc _ (map_int_poly_to_rat ℂ α), ad_orthogonality, Matrix.mul_one, sub_mul, one_mul]
  have ay : (map_int_poly_to_rat ℂ α * real_cast_bound_at_level a * map_int_poly_to_rat ℂ β) *ᵥ unit_conjugate (map_int_poly_to_rat ℝ α *ᵥ J) = unit_conjugate (map_int_poly_to_rat ℝ α *ᵥ J') := smul_right_injective _ (neg_ne_zero.2 I_ne_zero) (by
    show -I • _ = -I • _
    rw [← mulVec_smul, ← am, ← am, mulVec_mulVec, t1, ← f, mulVec_mulVec _ _ (poly_p D ℂ), A.alpha_mul_projection_eq_alpha, mulVec_mulVec])
  have hm : parabolic_automorphism_structure L' (map_int_poly_to_rat ℂ α * real_cast_bound_at_level a * map_int_poly_to_rat ℂ β) := fun u => eigenvector_separation fun v => by
    rw [← mulVec_mulVec, ← A.alpha_beta_projection_identity u, ← A.alpha_beta_projection_identity v, ← A.alpha_adjoint_bilinear, ← mulVec_mulVec _ (ad L' ℂ _)]
    simp only [mulVec_mulVec _ (map_int_poly_to_rat ℂ α * real_cast_bound_at_level a * map_int_poly_to_rat ℂ β) (map_int_poly_to_rat ℂ α), t1]
    simp only [← mulVec_mulVec, holds_for_all_large_primes_def.commutator_x, A.alpha_adjoint_bilinear]
  generalize map_int_poly_to_rat ℂ α * real_cast_bound_at_level a * map_int_poly_to_rat ℂ β = a' at st inv_apply_2 ay hm
  generalize map_int_poly_to_rat ℂ α * real_cast_bound_at_level b * map_int_poly_to_rat ℂ β = b' at inv_apply_2 d1
  have y0_in_domain_X := A.mulvec_maps_to_image h (mem_connectedComponentIn h)
  have one_le_y_x := A.mulvec_maps_to_image h p
  have u := isUnit_det_of_right_inverse inv_apply_2
  have g := (c1 a' ⟨u, hm⟩ _ y0_in_domain_X _ ⟨one_le_y_x, by rw [ay, sub_self, mulVec_zero]⟩).2.2
  obtain ⟨g1, g2, eta2_over_eta3_cubed, -⟩ := c2 _ one_le_y_x
  have nm := ZeroHomClass.bound_of_antilipschitz _ k ⟨J' - J, sub_mem (S := Submodule ℝ _) (has_relatively_compact_range.nondegenerate_implies_pure p).1 h.1, by
    simp only [SetLike.mem_coe, Submodule.mem_iInf]; exact fun z v => (A.span_of_algebra_map_image h p).2 z v.1 v.2⟩
  replace nm : ‖J' - J‖ ≤ K * ‖map_int_poly_to_rat ℝ α *ᵥ J' - map_int_poly_to_rat ℝ α *ᵥ J‖ := nm.trans_eq (congrArg (K * ‖·‖) (mulVec_sub (map_int_poly_to_rat ℝ α) J' J))
  have wronskian_growth_bound : ad L' ℂ (unit_conjugate (map_int_poly_to_rat ℝ α *ᵥ J)) * (ad L' ℂ (unit_conjugate (map_int_poly_to_rat ℝ α *ᵥ J)) * ad L' ℂ (unit_conjugate (map_int_poly_to_rat ℝ α *ᵥ J))) = -ad L' ℂ (unit_conjugate (map_int_poly_to_rat ℝ α *ᵥ J)) := by
    have := congrArg ofRealHom.mapMatrix (A.special_mu_set h).1
    rw [map_pow, map_neg, pow_three] at this
    rw [ad_complex_lifts_real]; exact this
  clear c1 c2 k
  have determinant_nat_abs := M_nonsingular (R := ℂ) (A.special_mu_set h)
  have preserves_mem := ad_transpose_anti_commute (L := L') (unit_conjugate (map_int_poly_to_rat ℝ α *ᵥ J))
  have bound_composed : transpose_relation L' ℂ * b' = a'ᵀ * transpose_relation L' ℂ := by rw [← mul_one (a'ᵀ * _), ← inv_apply_2, ← mul_assoc, hm.transpose_relation inv_apply_2]
  rw [st, nonsing_inv_mul_cancel_right _ _ u] at g
  simp only [matrix_entrywise_analytic_complex_structure_analytic_matrices.proj_second_component, data_bundle_almost_complex_lattice_automorphic.twisted_determinant, data_bundle_almost_complex_lattice_automorphic.co, data_bundle_almost_complex_lattice_automorphic.e2, data_bundle_almost_complex_lattice_automorphic.pm, data_bundle_almost_complex_lattice_automorphic.filter_add_step, data_bundle_almost_complex_lattice_automorphic.embed_right_real, pow_two, smul_mulVec, sub_mulVec, ← mulVec_mulVec, ad_self_zero, mulVec_zero, smul_zero,
    sub_zero, star_zero, neg_zero, ad_zero_simultaneous_diagonalization_lie, mul_zero, add_zero, mul_one] at g d1
  generalize ad L' ℂ (unit_conjugate (map_int_poly_to_rat ℝ α *ᵥ J)) = Y at g d1 wronskian_growth_bound preserves_mem
  have pp : -((2 : ℂ)⁻¹ • (I • Y + Y * Y)) * -((2 : ℂ)⁻¹ • (I • Y + Y * Y)) = -((2 : ℂ)⁻¹ • (I • Y + Y * Y)) := by
    simp only [neg_mul, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, mul_assoc, wronskian_growth_bound, mul_neg]
    linear_combination (norm := module) I_mul_I • ((4 : ℂ)⁻¹ • (Y * Y))
  have iterate_f_bound : transpose_relation L' ℂ * (2 : ℂ)⁻¹ • (I • Y - Y * Y) = (-((2 : ℂ)⁻¹ • (I • Y + Y * Y)))ᵀ * transpose_relation L' ℂ := by
    simp only [transpose_neg, transpose_smul, transpose_add, transpose_mul, neg_mul, smul_mul_assoc, mul_smul_comm, add_mul, mul_sub,
      mul_assoc, preserves_mem, mul_neg, ← mul_assoc Yᵀ (transpose_relation L' ℂ), neg_neg]
    module
  generalize -((2 : ℂ)⁻¹ • (I • Y + Y * Y)) = pl at g pp iterate_f_bound
  generalize (2 : ℂ)⁻¹ • (I • Y - Y * Y) = pm at d1 iterate_f_bound
  have d2 : (1 + (b' - 1) * pm).det = (pl * a' * pl + (1 - pl)).det := mul_left_cancel₀ determinant_nat_abs (by
    rw [show pl * a' * pl + (1 - pl) = 1 + pl * (a' - 1) * pl by linear_combination (norm := noncomm_ring) pp, det_one_add_mul_comm _ pl,
      ← mul_assoc pl, pp, ← det_mul, ← det_transpose (1 + pl * _), mul_comm (det _), ← det_mul]
    simp only [transpose_add, transpose_mul, transpose_sub, transpose_one]
    exact congrArg det (by linear_combination (norm := noncomm_ring) bound_composed * pm + (a'ᵀ - 1) * iterate_f_bound))
  rw [pp, add_sub_cancel, det_one, norm_one, ← d2, ← d1, ← pow_two] at g
  have δ0 := norm_nonneg (1 + projection_matrix D J * (real_cast_bound_at_level b - 1)).det
  generalize ‖(1 + projection_matrix D J * (real_cast_bound_at_level b - 1)).det‖ = δ at g δ0
  have intermediate_field_witness : 1 ≤ δ ^ 2 := by nlinarith
  have a1 : ‖map_int_poly_to_rat ℝ α *ᵥ J'‖ ≤ C * δ ^ 2 := by
    have := mul_le_mul_of_nonneg_right eta2_over_eta3_cubed (sq_nonneg δ)
    rwa [mul_assoc, g, mul_one] at this
  have a2 := mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add a1 (le_mul_of_one_le_right (norm_nonneg (map_int_poly_to_rat ℝ α *ᵥ J)) intermediate_field_witness))) K.2
  exact ⟨by nlinarith, by
    linarith [norm_le_insert' J' J, le_mul_of_one_le_right (norm_nonneg J) intermediate_field_witness, show (K : ℝ) * _ ≤ K * _ from a2]⟩
end automorphic_transfer_framework.analytic_path_structure
