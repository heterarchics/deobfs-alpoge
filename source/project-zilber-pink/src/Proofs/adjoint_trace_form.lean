import Proofs.almost_complex_lattice_data

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.L
open Matrix Complex Finset
variable {n : ℕ} {L : structure_alt_jac n} {J₀ : Fin n → ℝ}

section
variable {R : Type} [CommRing R]

theorem matrix_bilinear_form_injective {κ : Type} [Fintype κ] [DecidableEq κ] {A B : Matrix κ κ R} (h : ∀ u v, u ⬝ᵥ A *ᵥ v = u ⬝ᵥ B *ᵥ v) : A = B := by
  ext i j
  simpa using h (Pi.single i 1) (Pi.single j 1)

theorem ad_commutator_expansion {κ : Type} [Fintype κ] [DecidableEq κ] (M : Fin n → Matrix κ κ R)
    (h : ∀ i j, M i * M j - M j * M i = ∑ k, (L.c i k j : R) • M k) (x y : Fin n → R) :
    ∑ k, (ad L R x *ᵥ y) k • M k = (∑ i, x i • M i) * (∑ j, y j • M j) - (∑ j, y j • M j) * ∑ i, x i • M i := by
  have e : (∑ i, x i • M i) * (∑ j, y j • M j) - (∑ j, y j • M j) * ∑ i, x i • M i =
      ∑ i, ∑ j, (x i * y j) • (M i * M j - M j * M i) := by
    simp only [sum_mul_sum, smul_sub, sum_sub_distrib, smul_mul_smul_comm]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_comm (y j)]
  rw [e]
  simp only [h, smul_sum, smul_smul, mulVec, dotProduct, ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul,
    sum_mul, sum_smul]
  refine ((sum_comm.trans (sum_congr rfl fun _ _ => sum_comm)).trans sum_comm).trans ?_
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => by rw [mul_right_comm]

variable (L R) in
def ad_linear_map_simultaneous_diagonalization_lie : (Fin n → R) →ₗ[R] Matrix (Fin n) (Fin n) R := Fintype.linearCombination R fun i => (L.c i).map (Int.cast : ℤ → R)
theorem ad_eq_linear_map (x : Fin n → R) : ad L R x = ad_linear_map_simultaneous_diagonalization_lie L R x := rfl

theorem ad_antisymmetry_lie_algebra_adjoint_properties (x y : Fin n → R) : ad L R (ad L R x *ᵥ y) = ad L R x * ad L R y - ad L R y * ad L R x :=
  ad_commutator_expansion _ (fun i j => by
    have := congrArg (Int.castRingHom R).mapMatrix (L.jac i j)
    rw [map_sub, map_mul, map_mul, map_sum] at this
    exact this.trans (sum_congr rfl fun k _ => (map_zsmul _ _ _).trans (Int.cast_smul_eq_zsmul R _ _).symm)) x y

theorem ad_antisymmetric_simultaneous_diagonalization_lie (x y : Fin n → R) : ad L R x *ᵥ y = -(ad L R y *ᵥ x) := funext fun k => by
  simp only [mulVec, dotProduct, ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, sum_mul, Pi.neg_apply,
    ← sum_neg_distrib]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [L.alt i j k]; push_cast; ring

theorem ad_trace_bilinear_form (x y : Fin n → R) : x ⬝ᵥ transpose_relation L R *ᵥ y = (ad L R x * ad L R y).trace := by
  have e : ∀ i j, transpose_relation L R i j = ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R)).trace := fun i j => by
    simp [transpose_relation, trace, mul_apply]
  rw [ad, ad, sum_mul_sum]
  simp only [smul_mul_smul_comm, trace_sum, trace_smul]
  simp only [mulVec, dotProduct, mul_sum, e, smul_eq_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem ad_trace_form_symmetric : (transpose_relation L R)ᵀ = transpose_relation L R := Matrix.ext fun i j => congrArg Int.cast (trace_mul_comm _ _)

theorem ad_antisymmetry_simultaneous_diagonalization_lie (x : Fin n → R) : (ad L R x)ᵀ * transpose_relation L R + transpose_relation L R * ad L R x = 0 := matrix_bilinear_form_injective fun u v => by
  rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, ad_trace_bilinear_form, ad_trace_bilinear_form,
    ad_antisymmetry_lie_algebra_adjoint_properties, ad_antisymmetry_lie_algebra_adjoint_properties, zero_mulVec, dotProduct_zero, sub_mul, mul_sub, trace_sub, trace_sub, mul_assoc, trace_mul_comm (ad L R x),
    mul_assoc, mul_assoc]
  ring

variable (R) in
abbrev gl_int_to_matrix_R (γ : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) R := γ.1.map (Int.cast : ℤ → R)
theorem gl_int_to_matrix_R_mul (γ δ : GL (Fin n) ℤ) : gl_int_to_matrix_R R (γ * δ) = gl_int_to_matrix_R R γ * gl_int_to_matrix_R R δ := Matrix.map_mul (f := Int.castRingHom R)
theorem gl_int_to_matrix_R_one : gl_int_to_matrix_R R (1 : GL (Fin n) ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem gl_int_to_matrix_R_inv (γ : GL (Fin n) ℤ) : gl_int_to_matrix_R R γ * gl_int_to_matrix_R R γ⁻¹ = 1 ∧ gl_int_to_matrix_R R γ⁻¹ * gl_int_to_matrix_R R γ = 1 :=
  ⟨by rw [← gl_int_to_matrix_R_mul, mul_inv_cancel, gl_int_to_matrix_R_one], by rw [← gl_int_to_matrix_R_mul, inv_mul_cancel, gl_int_to_matrix_R_one]⟩

theorem ad_int_equivariance {γ : GL (Fin n) ℤ} (h : preserves_structure L J₀ γ) (x : Fin n → R) :
    gl_int_to_matrix_R R γ * ad L R x = ad L R (gl_int_to_matrix_R R γ *ᵥ x) * gl_int_to_matrix_R R γ := by
  have mp : ∀ y : Fin n → ℤ, (ad L ℤ y).map (Int.cast : ℤ → R) = ad L R fun i => y i := fun y => by
    ext p q
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_id]
  have e : ∀ i, gl_int_to_matrix_R R γ * ad_linear_map_simultaneous_diagonalization_lie L R (Pi.single i 1) = ad_linear_map_simultaneous_diagonalization_lie L R (gl_int_to_matrix_R R γ *ᵥ Pi.single i 1) * gl_int_to_matrix_R R γ := fun i => by
    have := congrArg (Int.castRingHom R).mapMatrix (h.1 (Pi.single i 1))
    rw [map_mul, map_mul] at this
    refine (congrArg _ ((congrArg _ (funext fun k => ?_)).trans (mp _).symm)).trans
      (this.trans (congrArg (· * gl_int_to_matrix_R R γ) ((mp _).trans (congrArg _ (funext fun k => ?_)))))
    · simp [Pi.single_apply]
    · simp
  rw [ad_eq_linear_map, ad_eq_linear_map, pi_eq_sum_univ' x]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]

theorem ad_conjugation_by_int {γ : GL (Fin n) ℤ} (h : preserves_structure L J₀ γ) (x : Fin n → R) :
    ad L R (gl_int_to_matrix_R R γ *ᵥ x) = gl_int_to_matrix_R R γ * ad L R x * gl_int_to_matrix_R R γ⁻¹ := by rw [ad_int_equivariance h, mul_assoc, (gl_int_to_matrix_R_inv γ).1, mul_one]

theorem M_invariant_under_int_symplectic {γ : GL (Fin n) ℤ} (h : preserves_structure L J₀ γ) : (gl_int_to_matrix_R R γ)ᵀ * transpose_relation L R * gl_int_to_matrix_R R γ = transpose_relation L R := matrix_bilinear_form_injective fun u v => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, ad_trace_bilinear_form, ad_trace_bilinear_form, ad_conjugation_by_int h u, mul_assoc,
    ad_conjugation_by_int h v, ← mul_assoc (gl_int_to_matrix_R R γ⁻¹), ← mul_assoc (gl_int_to_matrix_R R γ⁻¹), (gl_int_to_matrix_R_inv γ).2, one_mul, ← mul_assoc, trace_mul_comm,
    ← mul_assoc, ← mul_assoc, (gl_int_to_matrix_R_inv γ).2, one_mul]
end

variable {R : Type} [Field R] [CharZero R]

theorem M_nonsingular (h : J₀ ∈ special_mu_set L) : (transpose_relation L R).det ≠ 0 := by
  have e : ∀ (S : Type) [CommRing S], (transpose_relation L S).det = ((transpose_relation L ℤ).det : ℤ) := fun S _ => (Int.cast_det (transpose_relation L ℤ)).symm
  have := h.2.det_pos.ne'
  rw [det_neg, det_mul, e] at this
  rw [e]
  exact Int.cast_ne_zero.2 (Int.cast_ne_zero.1 (left_ne_zero_of_mul (right_ne_zero_of_mul this)))

theorem ad_trivial_kernel (h : J₀ ∈ special_mu_set L) {x : Fin n → R} (e : ad L R x = 0) : x = 0 :=
  eq_zero_of_mulVec_eq_zero (M_nonsingular h) (funext fun i => by
    have := ad_trace_bilinear_form (L := L) (Pi.single i 1) x
    rwa [e, mul_zero, trace_zero, single_dotProduct, one_mul] at this)

theorem ad_L_injective_char_zero (h : J₀ ∈ special_mu_set L) : Function.Injective (ad L R) := (injective_iff_map_eq_zero (ad_linear_map_simultaneous_diagonalization_lie L R)).2 fun _ => ad_trivial_kernel h
theorem derivation_is_inner_simultaneous_diagonalization_lie (h : J₀ ∈ special_mu_set L) {δ : Matrix (Fin n) (Fin n) R} (d : ∀ x, ad L R (δ *ᵥ x) = δ * ad L R x - ad L R x * δ) :
    ∃ y, δ = ad L R y := by
  have u := (M_nonsingular (R := R) h).isUnit
  let φ : (Fin n → R) →ₗ[R] R := traceLinearMap _ R R ∘ₗ LinearMap.mulRight R δ ∘ₗ ad_linear_map_simultaneous_diagonalization_lie L R
  obtain ⟨y, e⟩ : ∃ y, ∀ x, x ⬝ᵥ transpose_relation L R *ᵥ y = (ad L R x * δ).trace := ⟨(transpose_relation L R)⁻¹ *ᵥ fun i => φ (Pi.single i 1), fun x => by
    rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]
    exact ((congrArg φ (pi_eq_sum_univ' x)).trans (by simp only [map_sum, map_smul]; rfl)).symm⟩
  refine ⟨y, ((isUnit_iff_isUnit_det _).2 u).mul_left_cancel (matrix_bilinear_form_injective fun a b => ?_)⟩
  have := e (ad L R b *ᵥ a)
  rw [ad_trace_bilinear_form, ad_antisymmetry_lie_algebra_adjoint_properties] at this
  rw [← mulVec_mulVec, ← mulVec_mulVec, ad_trace_bilinear_form, ad_trace_bilinear_form, d, ad_antisymmetry_lie_algebra_adjoint_properties]
  simp only [mul_sub, sub_mul, trace_sub, ← mul_assoc, trace_mul_cycle (ad L R a) _ (ad L R b)] at this ⊢
  exact this.symm

section
variable {R : Type} [CommRing R]
theorem ad_additive_adjoint_structure_constants (x y : Fin n → R) : ad L R (x + y) = ad L R x + ad L R y := (ad_linear_map_simultaneous_diagonalization_lie L R).map_add x y
theorem ad_subtractive_simultaneous_diagonalization_lie (x y : Fin n → R) : ad L R (x - y) = ad L R x - ad L R y := (ad_linear_map_simultaneous_diagonalization_lie L R).map_sub x y
theorem ad_negation_simultaneous_diagonalization_lie (x : Fin n → R) : ad L R (-x) = -ad L R x := (ad_linear_map_simultaneous_diagonalization_lie L R).map_neg x
theorem ad_smul_linear_bilinear_symplectic_bounds (c : R) (x : Fin n → R) : ad L R (c • x) = c • ad L R x := (ad_linear_map_simultaneous_diagonalization_lie L R).map_smul c x
theorem ad_zero_simultaneous_diagonalization_lie : ad L R 0 = 0 := (ad_linear_map_simultaneous_diagonalization_lie L R).map_zero
theorem ad_finset_sum {ι : Type} (s : Finset ι) (x : ι → Fin n → R) : ad L R (∑ i ∈ s, x i) = ∑ i ∈ s, ad L R (x i) := map_sum (ad_linear_map_simultaneous_diagonalization_lie L R) x s
theorem twisted_discriminant (x y z : Fin n → R) :
    ad L R x *ᵥ ad L R y *ᵥ z = ad L R (ad L R x *ᵥ y) *ᵥ z + ad L R y *ᵥ ad L R x *ᵥ z := by
  rw [ad_antisymmetry_lie_algebra_adjoint_properties, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_add_cancel]
theorem dot_product_symmetry (x y : Fin n → R) : x ⬝ᵥ transpose_relation L R *ᵥ y = y ⬝ᵥ transpose_relation L R *ᵥ x := by rw [ad_trace_bilinear_form, ad_trace_bilinear_form, trace_mul_comm]
theorem ad_transpose_anti_commute (x : Fin n → R) : (ad L R x)ᵀ * transpose_relation L R = -(transpose_relation L R * ad L R x) := eq_neg_of_add_eq_zero_left (ad_antisymmetry_simultaneous_diagonalization_lie x)
theorem ad_skew_orthogonality (x u v : Fin n → R) : (ad L R x *ᵥ u) ⬝ᵥ transpose_relation L R *ᵥ v = -(u ⬝ᵥ transpose_relation L R *ᵥ ad L R x *ᵥ v) := by
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, ad_transpose_anti_commute, neg_mulVec, dotProduct_neg, mulVec_mulVec]
variable (L) in
def parabolic_automorphism_structure (g : Matrix (Fin n) (Fin n) R) : Prop := ∀ x, g * ad L R x = ad L R (g *ᵥ x) * g
variable {g g' : Matrix (Fin n) (Fin n) R}
theorem parabolic_automorphism_structure.commutator_x (h : parabolic_automorphism_structure L g) (x y : Fin n → R) : g *ᵥ ad L R x *ᵥ y = ad L R (g *ᵥ x) *ᵥ g *ᵥ y := by
  rw [mulVec_mulVec, h, mulVec_mulVec]
theorem parabolic_automorphism_structure.mul (h : parabolic_automorphism_structure L g) (h' : parabolic_automorphism_structure L g') : parabolic_automorphism_structure L (g * g') := fun x => by
  rw [mul_assoc, h', ← mul_assoc, h, mulVec_mulVec, mul_assoc]
theorem parabolic_automorphism_structure.ad_linear_expansion (h : parabolic_automorphism_structure L g) (e : g * g' = 1) (x : Fin n → R) : ad L R (g *ᵥ x) = g * ad L R x * g' := by
  rw [h, mul_assoc, e, mul_one]
theorem parabolic_automorphism_structure.action_preserves_membership (h : parabolic_automorphism_structure L g) (e : g * g' = 1) : parabolic_automorphism_structure L g' := fun x => by
  have := h.ad_linear_expansion e (g' *ᵥ x)
  rw [mulVec_mulVec, e, one_mulVec] at this
  rw [this, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 e, one_mul]
theorem parabolic_automorphism_structure.transpose_relation (h : parabolic_automorphism_structure L g) (e : g * g' = 1) : gᵀ * transpose_relation L R * g = transpose_relation L R := matrix_bilinear_form_injective fun u v => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, ad_trace_bilinear_form, ad_trace_bilinear_form, h.ad_linear_expansion e v, ← mul_assoc,
    ← mul_assoc, ← h, trace_mul_comm, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 e, one_mul]
end
theorem ad_self_zero (x : Fin n → R) : ad L R x *ᵥ x = 0 := by
  have := ad_antisymmetric_simultaneous_diagonalization_lie (L := L) x x
  rw [eq_neg_iff_add_eq_zero, ← two_smul R] at this
  exact (smul_eq_zero.1 this).resolve_left two_ne_zero
theorem ad_cubic_commute {y : Fin n → R} (h : ad L R y ^ 3 = -ad L R y) (x : Fin n → R) :
    ad L R y ^ 2 * ad L R x * ad L R y = ad L R y * ad L R x * ad L R y ^ 2 := by
  have a := congrArg (fun M => ad L R (M *ᵥ x)) h
  simp only [pow_three, ← mulVec_mulVec, neg_mulVec, ad_negation_simultaneous_diagonalization_lie, ad_antisymmetry_lie_algebra_adjoint_properties] at a
  refine smul_right_injective _ (three_ne_zero : (3 : R) ≠ 0) ?_
  simp only [show (3 : R) = 1 + 1 + 1 by norm_num, add_smul, one_smul]
  linear_combination (norm := noncomm_ring) h * ad L R x - ad L R x * h - a
theorem ad_cubic_quadratic_identity {y : Fin n → R} (h : ad L R y ^ 3 = -ad L R y) (x : Fin n → R) :
    ad L R y ^ 2 * ad L R x * ad L R y ^ 2 = -(ad L R y * ad L R x * ad L R y) := by
  linear_combination (norm := noncomm_ring) h * ad L R x * ad L R y - ad L R y * ad_cubic_commute h x
variable (L) in
def left_mult_conjugation (y : Fin n → R) : Matrix (Fin n) (Fin n) R := 1 + (2 : R) • ad L R y ^ 2
section
variable {y : Fin n → R} (h : ad L R y ^ 3 = -ad L R y)
theorem left_inverse_on_vector : left_mult_conjugation L y *ᵥ y = y := by
  rw [left_mult_conjugation, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, ad_self_zero, mulVec_zero, smul_zero, add_zero, one_mulVec]
theorem parabolic_automorphism_structure.left_mult_conjugation {g g' : Matrix (Fin n) (Fin n) R} (a : parabolic_automorphism_structure L g) (e : g * g' = 1) : left_mult_conjugation L (g *ᵥ y) = g * left_mult_conjugation L y * g' := by
  have := mul_eq_one_comm.1 e
  simp only [almost_complex_lattice_automorphic.L.left_mult_conjugation, a.ad_linear_expansion e, two_smul]
  linear_combination (norm := noncomm_ring) 2 * (g * ad L R y * this * ad L R y * g') - e
include h
theorem left_mult_involution : left_mult_conjugation L y * left_mult_conjugation L y = 1 := by
  simp only [left_mult_conjugation, two_smul]
  linear_combination (norm := noncomm_ring) 4 * (ad L R y * h)
theorem left_mult_anticommutes_ad_left : left_mult_conjugation L y * ad L R y = -ad L R y := by
  simp only [left_mult_conjugation, two_smul]
  linear_combination (norm := noncomm_ring) 2 * h
theorem ad_left_anticommutes_left_mult : ad L R y * left_mult_conjugation L y = -ad L R y := by
  simp only [left_mult_conjugation, two_smul]
  linear_combination (norm := noncomm_ring) 2 * h
theorem left_mult_matrix_is_invertible : parabolic_automorphism_structure L (left_mult_conjugation L y) := fun x => by
  have : ad L R (left_mult_conjugation L y *ᵥ x) = left_mult_conjugation L y * ad L R x * left_mult_conjugation L y := by
    simp only [left_mult_conjugation, add_mulVec, one_mulVec, two_smul, pow_two, ← mulVec_mulVec, ad_additive_adjoint_structure_constants, ad_antisymmetry_lie_algebra_adjoint_properties]
    linear_combination (norm := noncomm_ring) -4 * ad_cubic_quadratic_identity h x
  rw [this, mul_assoc, left_mult_involution h, mul_one]
end
theorem ad_complex_lifts_real (x : Fin n → ℝ) : ad L ℂ (unit_conjugate x) = (ad L ℝ x).map ofReal := by
  ext p q; simp [ad, unit_conjugate, Matrix.sum_apply]
theorem mat_vec_mul_commutes_real_embedding {m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) : unit_conjugate (A *ᵥ x) = A.map ofReal *ᵥ unit_conjugate x := by
  ext i; simp [unit_conjugate, mulVec, dotProduct]
theorem complex_set_is_real_embedding : transpose_relation L ℂ = (transpose_relation L ℝ).map ofReal := by ext i j; simp [transpose_relation]
theorem ad_left_cubed_is_neg_self {y : Fin n → ℝ} (h : y ∈ special_mu_set L) : ad L ℂ (unit_conjugate y) ^ 3 = -ad L ℂ (unit_conjugate y) := by
  have := congrArg ofRealHom.mapMatrix h.1
  rw [map_pow, map_neg] at this
  rw [ad_complex_lifts_real]; exact this
theorem parabolic_automorphism_structure.special_mu_set {g g' : Matrix (Fin n) (Fin n) ℝ} (a : parabolic_automorphism_structure L g) (e : g * g' = 1) {y : Fin n → ℝ} (h : y ∈ special_mu_set L) : g *ᵥ y ∈ special_mu_set L := by
  have e' := mul_eq_one_comm.1 e
  refine ⟨?_, ?_⟩
  · rw [a.ad_linear_expansion e]
    linear_combination (norm := noncomm_ring) g * h.1 * g' + g * ad L ℝ y * e' * ad L ℝ y * g' * g * ad L ℝ y * g' +
      g * ad L ℝ y * ad L ℝ y * e' * ad L ℝ y * g'
  · have := h.2.conjTranspose_mul_mul_same (B := g') (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ e'))
    change (g'ᵀ * -(almost_complex_lattice_automorphic.transpose_relation L ℝ * almost_complex_lattice_automorphic.L.left_mult_conjugation L y) * g').PosDef at this
    change (-(almost_complex_lattice_automorphic.transpose_relation L ℝ * almost_complex_lattice_automorphic.L.left_mult_conjugation L (g *ᵥ y))).PosDef
    convert this using 1
    rw [a.left_mult_conjugation e]
    linear_combination (norm := noncomm_ring) (a.action_preserves_membership e).transpose_relation e' * g * almost_complex_lattice_automorphic.L.left_mult_conjugation L y * g' - g'ᵀ * almost_complex_lattice_automorphic.transpose_relation L ℝ * e' * almost_complex_lattice_automorphic.L.left_mult_conjugation L y * g'

end almost_complex_lattice_automorphic.L
