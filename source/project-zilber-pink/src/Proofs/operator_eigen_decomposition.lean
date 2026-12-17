import Proofs.cayley_transform_lie_algebra_2
import Proofs.commutator_complex_structure
import Proofs.gl_rep_so3_stabilizer

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.group_action_analytic_solution.polynomial_data_structure
open Matrix Complex automorphic_forms_lie_algebra.B

section
variable {V : Type} [AddCommGroup V] [Module ℂ V] {E W : V →ₗ[ℂ] V} {s : ℂ} (hs : s * s = -1)
  (h3 : ∀ x, E (E (E x)) = -E x) (hw : ∀ x, E (W x) = W (E x) + s • W x)
include hs h3 hw

lemma w_of_EE_identity (x : V) : W (E (E x)) = -(s • W (E x)) := by
  have := h3 (W x)
  simp only [hw, map_add, map_smul] at this
  rw [h3 x, map_neg] at this
  linear_combination (norm := module) (-s / 3) • this + hs • (W (E (E x)) + s • W (E x) + (s * s / 3) • W x)
lemma w_of_WEx_identity (x : V) : W (W (E x)) = -(s • W (W x)) := by
  have a := w_of_EE_identity hs h3 hw (W x)
  have b := congrArg W (w_of_EE_identity hs h3 hw x)
  simp only [hw, map_add, map_smul, map_neg] at a b
  linear_combination (norm := module) (-s / 2) • (a - b) + hs • (W (W (E x)) + s • W (W x))
lemma W_cubed_zero (x : V) : W (W (W x)) = 0 := by
  have a := w_of_WEx_identity hs h3 hw (W x)
  have b := congrArg W (w_of_WEx_identity hs h3 hw x)
  simp only [hw, map_add, map_smul, map_neg] at a b
  linear_combination (norm := module) (-s) • (a - b) + hs • W (W (W x))
lemma W_Ex_zero_if_EE_eigen {x : V} (h : E (E x) = s • E x) : W (E x) = 0 := by
  have a := w_of_EE_identity hs h3 hw x
  rw [h, map_smul] at a
  linear_combination (norm := module) (-s / 2) • a + hs • W (E x)
lemma w_is_grade_zero {x : V} (h : E x = s • x) : W x = 0 := by
  have a := W_Ex_zero_if_EE_eigen hs h3 hw (x := x) (by conv_lhs => rw [h, map_smul])
  rw [h, map_smul] at a
  linear_combination (norm := module) (-s) • a + hs • W x
lemma matrix_right_inverse {x : V} (h : E x - s • x = W x) : E x = s • x := by
  have a : E (E (W x)) = s • E (W x) := by
    simp only [hw, map_add, map_smul, w_of_EE_identity hs h3 hw x]
    module
  simp only [← h, map_sub, map_smul, h3] at a
  have b : E (E x) = s • E x := by
    linear_combination (norm := module) (s / 2) • a + hs • (E (E x) - (s / 2) • E x)
  have d := hw x
  rw [W_Ex_zero_if_EE_eigen hs h3 hw b, ← h, map_sub, map_smul, b] at d
  linear_combination (norm := module) s • d + hs • (E x - s • x)
lemma matrix_left_inverse {x : V} (h : E x + s • x = W x) (b : E (E x) = s • E x) : x = 0 := by
  have d := hw x
  rw [W_Ex_zero_if_EE_eigen hs h3 hw b, ← h, map_add, map_smul, b] at d
  have e : E x = s • x := by linear_combination (norm := module) (-s) • d + hs • (E x - s • x)
  rw [w_is_grade_zero hs h3 hw e, e] at h
  linear_combination (norm := module) (-s / 2) • h + hs • x
end

lemma mono_order {κ : Type} [Fintype κ] [DecidableEq κ] {E A : Matrix κ κ ℝ} (h3 : E ^ 3 = -E)
    (h : E * (E * A - A * E) - (E * A - A * E) * E = -A) : (1 + (2 : ℝ) • E ^ 2) * A = -(A * (1 + (2 : ℝ) • E ^ 2)) := by
  have e1 : E * A * E + (E * (E * A * E) * E + E * (E * A * E) * E) = 0 :=
    calc _ = E ^ 3 * A * E + E * A * E ^ 3 + E * A * E - E * (E * (E * A - A * E) - (E * A - A * E) * E) * E := by
          noncomm_ring
      _ = 0 := by rw [h, h3]; noncomm_ring
  have e2 : E * (E * A * E) * E + (E * A * E + E * A * E) = 0 :=
    calc _ = E * (E * A * E) * E + (E ^ 3 * A * E ^ 3 + E ^ 3 * A * E ^ 3) := by rw [h3]; noncomm_ring
      _ = E * (E * A * E + (E * (E * A * E) * E + E * (E * A * E) * E)) * E := by noncomm_ring
      _ = 0 := by rw [e1, mul_zero, zero_mul]
  have g_inverse_lipschitz : E * A * E = 0 := by linear_combination (norm := module) (2 / 3 : ℝ) • e2 - (1 / 3 : ℝ) • e1
  simp only [mul_sub, sub_mul, ← mul_assoc, g_inverse_lipschitz] at h
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, pow_two, ← mul_assoc]
  linear_combination (norm := module) (2 : ℝ) • h

section
variable {n : ℕ} {L : structure_alt_jac n}
def re_part_linear_map (n : ℕ) : vec_2 n ℂ →ₗ[ℝ] vec_2 n ℝ := reLm.compLeft (Fin n)
def image_sublattice (n : ℕ) : vec_2 n ℂ →ₗ[ℝ] vec_2 n ℝ := imLm.compLeft (Fin n)
def real_to_complex_linear_map_simultaneous_diagonalization_lie (n : ℕ) : vec_2 n ℝ →ₗ[ℝ] vec_2 n ℂ := ofRealAm.toLinearMap.compLeft (Fin n)
lemma embed_real_eq_complex_map (x : vec_2 n ℝ) : unit_conjugate x = real_to_complex_linear_map_simultaneous_diagonalization_lie n x := rfl
lemma complex_decomposition_real_imag (ξ : vec_2 n ℂ) : ξ = unit_conjugate (re_part_linear_map n ξ) + I • unit_conjugate (image_sublattice n ξ) := funext fun i =>
  (re_add_im (ξ i)).symm.trans (congrArg _ (mul_comm _ _))
lemma re_part_of_embedded (a b : vec_2 n ℝ) : re_part_linear_map n (unit_conjugate a + I • unit_conjugate b) = a := funext fun i => by
  change ((a i : ℂ) + I * b i).re = _; simp
lemma im_part_of_embedded (a b : vec_2 n ℝ) : image_sublattice n (unit_conjugate a + I • unit_conjugate b) = b := funext fun i => by
  change ((a i : ℂ) + I * b i).im = _; simp
lemma ad_map_eq (y : vec_2 n ℝ) : ad L ℂ (unit_conjugate y) = ofRealHom.mapMatrix (ad L ℝ y) := by
  ext p q; simp [ad, unit_conjugate, Matrix.sum_apply]
lemma ad_complex_action_on_embedded (y x : vec_2 n ℝ) : ad L ℂ (unit_conjugate y) *ᵥ unit_conjugate x = unit_conjugate (ad L ℝ y *ᵥ x) := by
  rw [ad_map_eq]; exact funext fun i => (RingHom.map_mulVec ofRealHom _ x i).symm
lemma uniform_ball {y : vec_2 n ℝ} (h : y ∈ special_mu_set L) (x : vec_2 n ℂ) :
    ad L ℂ (unit_conjugate y) *ᵥ ad L ℂ (unit_conjugate y) *ᵥ ad L ℂ (unit_conjugate y) *ᵥ x = -(ad L ℂ (unit_conjugate y) *ᵥ x) := by
  rw [mulVec_mulVec, mulVec_mulVec, ← pow_three', ad_map_eq, ← map_pow, h.1, map_neg, neg_mulVec]
lemma shift {a ξ : vec_2 n ℂ} {s : ℂ} (h : ad L ℂ a *ᵥ ξ = s • ξ) (x : vec_2 n ℂ) :
    ad L ℂ a *ᵥ ad L ℂ ξ *ᵥ x = ad L ℂ ξ *ᵥ ad L ℂ a *ᵥ x + s • ad L ℂ ξ *ᵥ x := by
  have := congrArg (· *ᵥ x) (ad_antisymmetry_lie_algebra_adjoint_properties (L := L) a ξ)
  simp only [h, sub_mulVec, ← mulVec_mulVec] at this
  rw [ad_eq_linear_map, map_smul, smul_mulVec, ← ad_eq_linear_map] at this
  rw [this, add_sub_cancel]
lemma pp_characterization {J b : vec_2 n ℝ} : b ∈ Lie.pp L J ↔ ad L ℝ J *ᵥ ad L ℝ J *ᵥ b = -b := by
  rw [Lie.pp, LinearMap.mem_ker, mulVecLin_apply, add_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, add_comm,
    add_eq_zero_iff_eq_neg]
lemma pp_complex_eigenvalue {J b : vec_2 n ℝ} (h : b ∈ Lie.pp L J) : ad L ℂ (unit_conjugate J) *ᵥ Lie.evaluated_family_in_kernel L J b = -I • Lie.evaluated_family_in_kernel L J b := by
  rw [Lie.evaluated_family_in_kernel, Lie.commutator_x, mulVec_add, mulVec_smul, ad_complex_action_on_embedded, ad_complex_action_on_embedded, pp_characterization.1 h, embed_real_eq_complex_map (-b), map_neg, ← embed_real_eq_complex_map]
  linear_combination (norm := module) I_mul_I • unit_conjugate (ad L ℝ J *ᵥ b)
lemma pp_from_eigenvalue {J : vec_2 n ℝ} {ξ : vec_2 n ℂ} (h : ad L ℂ (unit_conjugate J) *ᵥ ξ = -I • ξ) :
    re_part_linear_map n ξ ∈ Lie.pp L J ∧ Lie.evaluated_family_in_kernel L J (re_part_linear_map n ξ) = ξ := by
  have e : unit_conjugate (ad L ℝ J *ᵥ re_part_linear_map n ξ) + I • unit_conjugate (ad L ℝ J *ᵥ image_sublattice n ξ) = unit_conjugate (image_sublattice n ξ) + I • unit_conjugate (-re_part_linear_map n ξ) := by
    rw [← ad_complex_action_on_embedded, ← ad_complex_action_on_embedded, ← mulVec_smul, ← mulVec_add, ← complex_decomposition_real_imag, h, embed_real_eq_complex_map (-_), map_neg, ← embed_real_eq_complex_map]
    conv_lhs => rw [complex_decomposition_real_imag ξ]
    linear_combination (norm := module) -(I_mul_I • unit_conjugate (image_sublattice n ξ))
  have a := congrArg (re_part_linear_map n) e
  have b := congrArg (image_sublattice n) e
  rw [re_part_of_embedded, re_part_of_embedded] at a
  rw [im_part_of_embedded, im_part_of_embedded] at b
  exact ⟨pp_characterization.2 (by rw [a, b]), by rw [Lie.evaluated_family_in_kernel, Lie.commutator_x, a, ← complex_decomposition_real_imag]⟩
lemma anticommutation_relation_anticommutation_and_eigenvalue_decomposition {J b : vec_2 n ℝ} (left_kernel_of_one_minus_eps : J ∈ special_mu_set L) (h : b ∈ Lie.pp L J) :
    (1 + (2 : ℝ) • ad L ℝ J ^ 2) * ad L ℝ b = -(ad L ℝ b * (1 + (2 : ℝ) • ad L ℝ J ^ 2)) :=
  mono_order left_kernel_of_one_minus_eps.1 (by rw [← ad_antisymmetry_lie_algebra_adjoint_properties, ← ad_antisymmetry_lie_algebra_adjoint_properties, pp_characterization.1 h, ad_eq_linear_map, map_neg, ← ad_eq_linear_map])
lemma sym {J b : vec_2 n ℝ} (left_kernel_of_one_minus_eps : J ∈ special_mu_set L) (h : b ∈ Lie.pp L J) : (ad L ℝ b)ᵀ * Lie.neg_j_times_tau L J = Lie.neg_j_times_tau L J * ad L ℝ b := by
  rw [Lie.neg_j_times_tau, mul_neg, neg_mul, mul_assoc, anticommutation_relation_anticommutation_and_eigenvalue_decomposition left_kernel_of_one_minus_eps h, ← mul_assoc, eq_neg_of_add_eq_zero_left (ad_antisymmetry_simultaneous_diagonalization_lie b), neg_mul, mul_neg,
    mul_assoc]
lemma lift_mul_invariance {J b : vec_2 n ℝ} (h : b ∈ Lie.ramsey_countable_set_all L J) : (1 - ad L ℝ b).det ≠ 0 := by
  have := h.2.det_pos.ne'
  rw [show 1 - ad L ℝ b ^ 2 = (1 + ad L ℝ b) * (1 - ad L ℝ b) by noncomm_ring, det_mul, det_mul] at this
  exact right_ne_zero_of_mul (right_ne_zero_of_mul this)
end

variable {D : data_bundle_almost_complex_lattice_automorphic}
lemma X_subset_of_L {y : vec_2 D.n ℝ} (h : y ∈ D.X) : y ∈ special_mu_set D.L := connectedComponentIn_subset _ _ h
lemma y0_in_X_adjoint_action_invariant_subspace : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
lemma membership_implies_condition {M : ℕ} {γ : gl_int D.n} (h : γ ∈ D.tag_of M) : preserves_structure D.L D.y₀ γ :=
  (Subgroup.closure_le (automorphic_forms_lie_algebra.root_system_parameters.int_valuation D.L D.y₀)).2 (fun _ h => h.1) h
lemma group_action_preserves_subset {γ : gl_int D.n} (h : preserves_structure D.L D.y₀ γ) {y : vec_2 D.n ℝ} (hy : y ∈ D.X) : multiplicative_action_instance γ y ∈ D.X := h.2.le ⟨y, hy, rfl⟩
lemma pm_commutes_with_group_action (y : vec_2 D.n ℝ) (x : vec_2 D.n ℂ) : D.pm y *ᵥ x = (2 : ℂ)⁻¹ • (I • D.embed_right_real y *ᵥ x - D.embed_right_real y *ᵥ D.embed_right_real y *ᵥ x) := by
  rw [data_bundle_almost_complex_lattice_automorphic.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, mulVec_mulVec]
lemma decomposition_anticommutation_and_eigenvalue_decomposition (y : vec_2 D.n ℝ) (x : vec_2 D.n ℂ) : D.filter_add_step y *ᵥ x = -((2 : ℂ)⁻¹ • (I • D.embed_right_real y *ᵥ x + D.embed_right_real y *ᵥ D.embed_right_real y *ᵥ x)) := by
  rw [data_bundle_almost_complex_lattice_automorphic.filter_add_step, neg_mulVec, smul_mulVec, add_mulVec, smul_mulVec, pow_two, mulVec_mulVec]
variable {y y₁ : vec_2 D.n ℝ}
lemma J_pm_eigenvalue (h : y ∈ special_mu_set D.L) (x : vec_2 D.n ℂ) : D.embed_right_real y *ᵥ D.pm y *ᵥ x = -I • D.pm y *ᵥ x := by
  rw [pm_commutes_with_group_action, mulVec_smul, mulVec_sub, mulVec_smul, show D.embed_right_real y *ᵥ D.embed_right_real y *ᵥ D.embed_right_real y *ᵥ x = -(D.embed_right_real y *ᵥ x) from uniform_ball h x]
  linear_combination (norm := module) I_mul_I • (2 : ℂ)⁻¹ • D.embed_right_real y *ᵥ x
lemma J_eigenvalue (h : y ∈ special_mu_set D.L) (x : vec_2 D.n ℂ) : D.embed_right_real y *ᵥ D.filter_add_step y *ᵥ x = I • D.filter_add_step y *ᵥ x := by
  rw [decomposition_anticommutation_and_eigenvalue_decomposition, mulVec_neg, mulVec_smul, mulVec_add, mulVec_smul,
    show D.embed_right_real y *ᵥ D.embed_right_real y *ᵥ D.embed_right_real y *ᵥ x = -(D.embed_right_real y *ᵥ x) from uniform_ball h x]
  linear_combination (norm := module) I_mul_I • (2 : ℂ)⁻¹ • D.embed_right_real y *ᵥ x
lemma pm_fixes_neg_I_eigenvector {x : vec_2 D.n ℂ} (e : D.embed_right_real y *ᵥ x = -I • x) : D.pm y *ᵥ x = x := by
  rw [pm_commutes_with_group_action, e, mulVec_smul, e]
  linear_combination (norm := module) -(I_mul_I • x)
lemma fixes_I_eigenvector {x : vec_2 D.n ℂ} (e : D.embed_right_real y *ᵥ x = I • x) : D.filter_add_step y *ᵥ x = x := by
  rw [decomposition_anticommutation_and_eigenvalue_decomposition, e, mulVec_smul, e]
  linear_combination (norm := module) -(I_mul_I • x)
lemma idempotent_padic_matrix_lie_algebra (h : y ∈ special_mu_set D.L) : D.filter_add_step y * D.filter_add_step y = D.filter_add_step y := matrix_bilinear_form_injective fun u v => by rw [← mulVec_mulVec, fixes_I_eigenvector (J_eigenvalue h v)]
lemma neg_I_squared : -I * -I = -1 := by simp
lemma e2_product_one (h : y ∈ special_mu_set D.L) {ξ : vec_2 D.n ℂ} (e : D.embed_right_real y *ᵥ ξ = -I • ξ) : D.e2 (-ξ) * D.e2 ξ = 1 := by
  have z : ad D.L ℂ ξ * (ad D.L ℂ ξ * ad D.L ℂ ξ) = 0 := matrix_bilinear_form_injective fun u v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, zero_mulVec]
    exact congrArg _ (W_cubed_zero (E := (D.embed_right_real y).mulVecLin) (W := (ad D.L ℂ ξ).mulVecLin) neg_I_squared (uniform_ball h) (shift e) v)
  rw [data_bundle_almost_complex_lattice_automorphic.e2, data_bundle_almost_complex_lattice_automorphic.e2, ad_eq_linear_map (-ξ), map_neg, ← ad_eq_linear_map]
  simp only [pow_two, add_mul, mul_add, neg_mul, mul_neg, neg_neg, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
    mul_assoc, z, mul_zero]
  module

section
variable (hc : Lie.main_structural_properties) (ce : Lie.coefficient_integral_formula)
include hc ce
lemma theta_proportionality (h₁ : y₁ ∈ D.X) (h : y ∈ D.X) : ∃ b ∈ Lie.ramsey_countable_set_all D.L y₁, y = Lie.epsilon_lift D.L y₁ b ∧ D.co y₁ y = Lie.evaluated_family_in_kernel D.L y₁ b := by
  obtain ⟨b, hb, rfl⟩ := (hc _ D.L y₁ (X_subset_of_L h₁)).1.surjOn ((ce D y₁ h₁).1.ge h)
  exact ⟨b, hb, rfl, ((ce D y₁ h₁).2.2 b hb).1⟩
lemma rel (h₁ : y₁ ∈ D.X) (h : y ∈ D.X) : D.embed_right_real y₁ *ᵥ D.co y₁ y = -I • D.co y₁ y ∧
    D.embed_right_real y *ᵥ (unit_conjugate y - (unit_conjugate y₁ + I • D.co y₁ y)) = I • (unit_conjugate y - (unit_conjugate y₁ + I • D.co y₁ y)) := by
  obtain ⟨b, hb, rfl, e⟩ := theta_proportionality hc ce h₁ h
  have a : D.embed_right_real y₁ *ᵥ Lie.evaluated_family_in_kernel D.L y₁ b = -I • Lie.evaluated_family_in_kernel D.L y₁ b := pp_complex_eigenvalue hb.1
  have t := ((ce D y₁ h₁).2.2 b hb).2.2
  have u : ad D.L ℂ (Lie.evaluated_family_in_kernel D.L y₁ b) *ᵥ unit_conjugate y₁ = I • Lie.evaluated_family_in_kernel D.L y₁ b := by
    rw [ad_antisymmetric_simultaneous_diagonalization_lie, pp_complex_eigenvalue hb.1, neg_smul, neg_neg]
  have z : ad D.L ℂ (Lie.evaluated_family_in_kernel D.L y₁ b) *ᵥ Lie.evaluated_family_in_kernel D.L y₁ b = 0 :=
    w_is_grade_zero (E := (D.embed_right_real y₁).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) neg_I_squared (uniform_ball (X_subset_of_L h₁)) (shift a) a
  rw [data_bundle_almost_complex_lattice_automorphic.e2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, u, mulVec_smul, z, smul_zero,
    smul_zero, add_zero] at t
  rw [e]
  exact ⟨a, by rw [← t]; exact J_eigenvalue (X_subset_of_L h) _⟩
lemma trans (h₁ : y₁ ∈ D.X) (h : y ∈ D.X) {η : vec_2 D.n ℂ} (a : D.embed_right_real y₁ *ᵥ η = -I • η) (b : D.pm y *ᵥ η = 0) : η = 0 := by
  obtain ⟨r1, r2⟩ := rel hc ce h₁ h
  have z : ad D.L ℂ (D.co y₁ y) *ᵥ η = 0 :=
    w_is_grade_zero (E := (D.embed_right_real y₁).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) neg_I_squared (uniform_ball (X_subset_of_L h₁)) (shift r1) a
  rw [pm_commutes_with_group_action] at b
  refine matrix_left_inverse (E := (D.embed_right_real y).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) I_mul_I (uniform_ball (X_subset_of_L h)) (shift r2) ?_
    (sub_eq_zero.1 ((smul_eq_zero.1 b).resolve_left (inv_ne_zero two_ne_zero))).symm
  rw [mulVecLin_apply, mulVecLin_apply, ad_eq_linear_map, map_sub, map_add, map_smul, sub_mulVec, add_mulVec, smul_mulVec, ← ad_eq_linear_map,
    ← ad_eq_linear_map, ← ad_eq_linear_map, z, show ad D.L ℂ (unit_conjugate y₁) *ᵥ η = _ from a, smul_zero, add_zero, neg_smul, sub_neg_eq_add]
  rfl
theorem det_nonzero_one_point (h₁ : y₁ ∈ D.X) (h : y ∈ D.X) : (D.pm y * D.pm y₁ + (1 - D.pm y) * (1 - D.pm y₁)).det ≠ 0 := fun d => by
  obtain ⟨x, x0, e⟩ := exists_mulVec_eq_zero_iff.2 d
  rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec] at e
  have e' := congrArg (D.pm y *ᵥ ·) e
  simp only [mulVec_add, mulVec_sub, pm_fixes_neg_I_eigenvector (J_pm_eigenvalue (X_subset_of_L h) _), sub_self, add_zero, mulVec_zero] at e'
  have a := trans hc ce h₁ h (J_pm_eigenvalue (X_subset_of_L h₁) x) e'
  rw [sub_mulVec, one_mulVec, a, mulVec_zero, zero_add, sub_zero, sub_eq_zero] at e
  exact x0 (trans hc ce h h₁ (by rw [e]; exact J_pm_eigenvalue (X_subset_of_L h) x) a)
end

end almost_complex_lattice_automorphic.group_action_analytic_solution.polynomial_data_structure
