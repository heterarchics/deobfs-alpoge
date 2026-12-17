import Proofs.nilpotent_trace_duality

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.analytic_diophantine_approximation.symplectic_change_of_basis
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L Matrix Complex
open almost_complex_lattice_automorphic.group_action_analytic_solution.polynomial_data_structure (pm_commutes_with_group_action decomposition_anticommutation_and_eigenvalue_decomposition J_pm_eigenvalue J_eigenvalue pm_fixes_neg_I_eigenvector fixes_I_eigenvector)
variable {D : data_bundle_almost_complex_lattice_automorphic} {N : ℕ}

abbrev decision_tree_structure (D : data_bundle_almost_complex_lattice_automorphic) (ι : Type) := Matrix (Fin D.n) ι ℂ
abbrev algebraic_element (N : ℕ) := (Fin N ⊕ Fin N) ⊕ Fin N × Fin N
theorem matrix_right_inverse : transpose_relation D.L ℂ * (transpose_relation D.L ℂ)⁻¹ = 1 := mul_nonsing_inv _ (M_nonsingular D.mem).isUnit
theorem matrix_left_inverse : (transpose_relation D.L ℂ)⁻¹ * transpose_relation D.L ℂ = 1 := nonsing_inv_mul _ (M_nonsingular D.mem).isUnit
theorem matrix_mul_right_cancel {a b c d : Type} [Fintype b] [Fintype c] {X : Matrix a b ℂ} {Y : Matrix b c ℂ} {Z : Matrix a c ℂ} (h : X * Y = Z)
    (W : Matrix c d ℂ) : X * (Y * W) = Z * W := by rw [← Matrix.mul_assoc, h]
theorem vec_single_of_vanishing {a b c : Type} [Fintype b] (X : Matrix a b ℂ) (Y : Matrix b c ℂ) (j : c) : (X * Y)ᵀ j = X *ᵥ Yᵀ j := rfl
theorem to_nat_primrec {M : sq_matrix N ℝ} (h : M.PosDef) {x : vec_2 N ℂ} (e : star x ⬝ᵥ M.map ofReal *ᵥ x = 0) : x = 0 := by
  have r : (star x ⬝ᵥ M.map ofReal *ᵥ x).re = star (fun i => (x i).re) ⬝ᵥ M *ᵥ (fun i => (x i).re) +
      star (fun i => (x i).im) ⬝ᵥ M *ᵥ fun i => (x i).im := by
    simp [dotProduct, mulVec, Finset.sum_add_distrib]
  rw [e, zero_re] at r
  have a := h.posSemidef.dotProduct_mulVec_nonneg fun i => (x i).re
  have b := h.posSemidef.dotProduct_mulVec_nonneg fun i => (x i).im
  have a' : (fun i => (x i).re) = 0 := by_contra fun n => by linarith [h.dotProduct_mulVec_pos n]
  have b' : (fun i => (x i).im) = 0 := by_contra fun n => by linarith [h.dotProduct_mulVec_pos n]
  exact funext fun i => Complex.ext (congrFun a' i) (congrFun b' i)
section
variable (s τ : decision_tree_structure D (Fin N))
def filter_mul_step : decision_tree_structure D (Fin N × Fin N) := (of fun p => ad D.L ℂ (τᵀ p.1) *ᵥ sᵀ p.2)ᵀ
def R : decision_tree_structure D (algebraic_element N) := fromCols (fromCols s τ) (filter_mul_step s τ)
def R' : decision_tree_structure D (algebraic_element N) := fromCols (fromCols ((-2⁻¹ : ℂ) • τ) ((-2⁻¹ : ℂ) • s)) ((filter_mul_step s τ).submatrix id Prod.swap)
def S' : sq_matrix D.n ℂ := R s τ * ((R' s τ)ᵀ * transpose_relation D.L ℂ)
variable {s τ} {z z' e : sq_matrix D.n ℂ}
theorem scalar_mul_submatrix_swap_commute (M : decision_tree_structure D (Fin N × Fin N)) : z * M.submatrix id Prod.swap = (z * M).submatrix id Prod.swap := rfl
theorem homogeneous_analytic_growth_bounds_2 (h : parabolic_automorphism_structure D.L z) : filter_mul_step (z * s) (z * τ) = z * filter_mul_step s τ :=
  Matrix.ext fun i p => (congrFun (h.commutator_x (τᵀ p.1) (sᵀ p.2)) i).symm
theorem R_and_R_prime_homogeneous (h : parabolic_automorphism_structure D.L z) : R (z * s) (z * τ) = z * R s τ ∧ R' (z * s) (z * τ) = z * R' s τ := by
  simp only [R, R', mul_fromCols, homogeneous_analytic_growth_bounds_2 h, scalar_mul_submatrix_swap_commute, Matrix.mul_smul, and_self]
theorem S_prime_transform_law (h : parabolic_automorphism_structure D.L z) (u : z * z' = 1) : S' (z * s) (z * τ) * z = z * S' s τ := by
  have := h.transpose_relation u
  simp only [S', R_and_R_prime_homogeneous h, transpose_mul, Matrix.mul_assoc] at this ⊢
  rw [this]
variable (c : ∀ x, e * ad D.L ℂ x = ad D.L ℂ x * e)
include c
theorem e_transpose_L_commute : eᵀ * transpose_relation D.L ℂ = transpose_relation D.L ℂ * e := matrix_bilinear_form_injective fun u v => by
  have a : ∀ x, ad D.L ℂ (e *ᵥ x) = e * ad D.L ℂ x := fun x => matrix_bilinear_form_injective fun p q => by
    rw [ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_mulVec, ← c, ← mulVec_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_neg, neg_neg, mulVec_mulVec]
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec, ad_trace_bilinear_form, ad_trace_bilinear_form, a, a, c, mul_assoc]
theorem e_annihilates_R_when_kernel (h1 : e * s = 0) (h2 : e * τ = 0) : e * R s τ = 0 ∧ (R' s τ)ᵀ * transpose_relation D.L ℂ * e = 0 := by
  have m : e * filter_mul_step s τ = 0 := Matrix.ext fun i p => congrFun (show e *ᵥ ad D.L ℂ (τᵀ p.1) *ᵥ sᵀ p.2 = 0 by
    rw [mulVec_mulVec, c, ← mulVec_mulVec, ← vec_single_of_vanishing, h1]; exact mulVec_zero _) i
  refine ⟨by simp only [R, mul_fromCols, h1, h2, m, fromCols_zero], ?_⟩
  rw [Matrix.mul_assoc, ← e_transpose_L_commute c, ← Matrix.mul_assoc, ← transpose_mul]
  simp only [R', mul_fromCols, Matrix.mul_smul, scalar_mul_submatrix_swap_commute, h1, h2, m, smul_zero, submatrix_zero, Pi.zero_apply, fromCols_zero,
    transpose_zero, Matrix.zero_mul]
theorem z_e_equals_e_under_conditions (y0_in_domain_X : e * D.embed_right_real D.y₀ = 0) {r : sq_matrix D.n ℝ} (hz : z = r.map ofReal) (k : zᵀ * transpose_relation D.L ℂ * z = transpose_relation D.L ℂ)
    (int_weight_to_lie : e * z = z * e) (u : (z - 1) ^ 3 = 0) : z * e = e := by
  have st : ∀ M : sq_matrix D.n ℂ, D.embed_right_real D.y₀ * ((z - 1) * M) = 0 → (z - 1) * ((z - 1) * M) = 0 → (z - 1) * M = 0 := fun M h1 h2 => by
    obtain ⟨P, hP⟩ : ∃ P, P = (z - 1) * M := ⟨_, rfl⟩
    rw [← hP] at h1 h2 ⊢
    have shifted_embedding_plus : z * P = P := by rwa [sub_mul, one_mul, sub_eq_zero] at h2
    have span_inclusion : zᴴ = zᵀ := by rw [hz]; ext i j; simp
    have q : Pᴴ * transpose_relation D.L ℂ * P = 0 := by
      have : Pᴴ * transpose_relation D.L ℂ * z = Pᴴ * transpose_relation D.L ℂ := by
        conv_lhs => rw [← shifted_embedding_plus, conjTranspose_mul, span_inclusion, mul_assoc Pᴴ, mul_assoc Pᴴ, k]
      conv_lhs => rw [hP, ← mul_assoc, ← hP, mul_sub, this, mul_one, sub_self, zero_mul]
    have m : (D.real_quadratic_operator D.y₀).map ofReal = -(transpose_relation D.L ℂ * (1 + (2 : ℂ) • D.embed_right_real D.y₀ ^ 2)) := by
      rw [data_bundle_almost_complex_lattice_automorphic.embed_right_real, ad_complex_lifts_real, complex_set_is_real_embedding, two_smul, data_bundle_almost_complex_lattice_automorphic.real_quadratic_operator, two_smul]
      show ofRealHom.mapMatrix _ = -(ofRealHom.mapMatrix _ * (1 + (ofRealHom.mapMatrix _ ^ 2 + ofRealHom.mapMatrix _ ^ 2)))
      simp only [map_neg, map_mul, map_add, map_one, map_pow]
    have pm_identity : Pᴴ * ((D.real_quadratic_operator D.y₀).map ofReal * P) = 0 := by
      rw [m, neg_mul, mul_assoc, add_mul, one_mul, smul_mul_assoc, sq, mul_assoc, h1, mul_zero, smul_zero, add_zero, mul_neg,
        ← mul_assoc, q, neg_zero]
    ext i j
    exact congrFun (to_nat_primrec (x := Pᵀ j) D.mem.2 (congrFun (congrFun pm_identity j) j)) i
  have cm : (z - 1) * e = e * (z - 1) := by rw [sub_mul, mul_sub, int_weight_to_lie, one_mul, mul_one]
  have a0 : D.embed_right_real D.y₀ * e = 0 := (c _).symm.trans y0_in_domain_X
  have := st e (by rw [cm, matrix_mul_right_cancel a0, zero_mul]) (st _ (by rw [cm, matrix_mul_right_cancel cm, mul_assoc, matrix_mul_right_cancel a0, zero_mul])
    (by rw [← mul_assoc, ← mul_assoc, ← pow_three', u, zero_mul]))
  rwa [sub_mul, one_mul, sub_eq_zero] at this
end

variable (K : galois_descent_framework.matrix_inverse_data D) {J J' : sq_matrix K.N ℂ}
def term_soudpy : decision_tree_structure D (Fin K.N) := (transpose_relation D.L ℂ)⁻¹ * K.Aᵀ
theorem transpose_L_eq_A : (term_soudpy K)ᵀ * transpose_relation D.L ℂ = K.A := by
  rw [term_soudpy, transpose_mul, transpose_nonsing_inv, ad_trace_form_symmetric, Matrix.mul_assoc, matrix_left_inverse, Matrix.mul_one, transpose_transpose]
theorem A_times_pm_y0_eq_A : K.A * D.pm D.y₀ = K.A := by rw [← K.ad_orthogonality.2, matrix_mul_right_cancel K.ad_orthogonality.1, Matrix.one_mul]
theorem pm_transpose_L_eq_L : (D.pm D.y₀)ᵀ * transpose_relation D.L ℂ = transpose_relation D.L ℂ * D.filter_add_step D.y₀ := by
  have := congrArg transpose (galois_descent_framework.matrix_flow_and_coordinate_transform.duality_commutation (D := D) D.y₀)
  rw [transpose_mul, transpose_mul, ad_trace_form_symmetric, transpose_transpose] at this; exact this.symm
theorem B_transpose_L_eq : term_soudpy K * (K.Bᵀ * transpose_relation D.L ℂ) = D.filter_add_step D.y₀ := by
  rw [term_soudpy, Matrix.mul_assoc, ← Matrix.mul_assoc K.Aᵀ, ← transpose_mul, K.ad_orthogonality.2, pm_transpose_L_eq_L, matrix_mul_right_cancel matrix_left_inverse, Matrix.one_mul]
theorem B_transpose_L_eq_one : K.Bᵀ * transpose_relation D.L ℂ * term_soudpy K = 1 := by
  rw [term_soudpy, Matrix.mul_assoc, matrix_mul_right_cancel matrix_right_inverse, Matrix.one_mul, ← transpose_mul, K.ad_orthogonality.1, transpose_one]
theorem proj_y0_mul_eq : D.filter_add_step D.y₀ * term_soudpy K = term_soudpy K := by rw [← B_transpose_L_eq K, Matrix.mul_assoc, B_transpose_L_eq_one, Matrix.mul_one]
theorem mulvec_eq_I_smul (u : Fin K.N → ℂ) : D.embed_right_real D.y₀ *ᵥ term_soudpy K *ᵥ u = I • term_soudpy K *ᵥ u := by
  rw [← proj_y0_mul_eq, ← mulVec_mulVec]; exact J_eigenvalue D.mem _
theorem mulvec_KB_eq_neg_I_smul (u : Fin K.N → ℂ) : D.embed_right_real D.y₀ *ᵥ K.B *ᵥ u = -I • K.B *ᵥ u := by
  rw [← K.op.2.2.2.2, ← mulVec_mulVec]; exact J_pm_eigenvalue D.mem _
theorem eigenvector_implies_KA_annihilates {x : vec_2 D.n ℂ} (h : D.embed_right_real D.y₀ *ᵥ D.embed_right_real D.y₀ *ᵥ x = I • D.embed_right_real D.y₀ *ᵥ x) : K.A *ᵥ x = 0 := by
  rw [← A_times_pm_y0_eq_A, ← mulVec_mulVec, pm_commutes_with_group_action, h, sub_self, smul_zero, mulVec_zero]
theorem KA_times_R_KB : K.A * R (term_soudpy K * Jᵀ) (K.B * J') = fromCols (fromCols 0 J') 0 := by
  have a : K.A * (term_soudpy K * Jᵀ) = 0 := Matrix.ext fun i j => congrFun (eigenvector_implies_KA_annihilates K (x := term_soudpy K *ᵥ J j) (by
    rw [mulvec_eq_I_smul, mulVec_smul, mulvec_eq_I_smul])) i
  have m : K.A * filter_mul_step (term_soudpy K * Jᵀ) (K.B * J') = 0 := Matrix.ext fun i p => congrFun (eigenvector_implies_KA_annihilates K
    (x := ad D.L ℂ (K.B *ᵥ J'ᵀ p.1) *ᵥ term_soudpy K *ᵥ J p.2) (by
      have := congrArg (· *ᵥ term_soudpy K *ᵥ J p.2) (ad_antisymmetry_lie_algebra_adjoint_properties (L := D.L) (unit_conjugate D.y₀) (K.B *ᵥ J'ᵀ p.1))
      simp only [← data_bundle_almost_complex_lattice_automorphic.embed_right_real.eq_1, mulvec_KB_eq_neg_I_smul, ad_smul_linear_bilinear_symplectic_bounds, sub_mulVec, ← mulVec_mulVec, mulvec_eq_I_smul, mulVec_smul, smul_mulVec, neg_smul, ad_negation_simultaneous_diagonalization_lie,
        neg_mulVec, eq_sub_iff_add_eq, neg_add_cancel] at this
      rw [← this, mulVec_zero, smul_zero])) i
  rw [R, mul_fromCols, mul_fromCols, a, m, matrix_mul_right_cancel K.ad_orthogonality.1, Matrix.one_mul]
theorem bilinear_form_entry_identity (x : vec_2 D.n ℂ) (i b : Fin K.N) : x ⬝ᵥ transpose_relation D.L ℂ *ᵥ (filter_mul_step (term_soudpy K * Jᵀ) (K.B * J'))ᵀ (i, b) =
    (J * (K.A * ad D.L ℂ x * K.B) * J') b i := by
  show x ⬝ᵥ transpose_relation D.L ℂ *ᵥ ad D.L ℂ (K.B *ᵥ J'ᵀ i) *ᵥ term_soudpy K *ᵥ J b = (J b ᵥ* (K.A * ad D.L ℂ x * K.B)) ⬝ᵥ J'ᵀ i
  rw [← neg_neg (x ⬝ᵥ _), ← ad_skew_orthogonality, ad_antisymmetric_simultaneous_diagonalization_lie, neg_dotProduct, neg_neg, dot_product_symmetry, ← dotProduct_mulVec, ← mulVec_mulVec,
    ← mulVec_mulVec, ← transpose_L_eq_A, ← mulVec_mulVec, dotProduct_mulVec (J b), vecMul_transpose]
variable (j : J' * J = 1)
include j
theorem trace_eq_I_half_y0 : ∑ i, (filter_mul_step (term_soudpy K * Jᵀ) (K.B * J'))ᵀ (i, i) = (I / 2) • unit_conjugate D.y₀ := by
  rw [← one_mulVec (∑ _, _), ← one_mulVec (_ • _), ← matrix_left_inverse, ← mulVec_mulVec, ← mulVec_mulVec]
  refine congrArg _ (dotProduct_eq _ _ fun x => ?_)
  have t : (D.embed_right_real D.y₀ * D.embed_right_real D.y₀ * ad D.L ℂ x).trace = 0 := by
    have a : ∀ u, (ad D.L ℂ u)ᵀ = -(transpose_relation D.L ℂ * (ad D.L ℂ u * (transpose_relation D.L ℂ)⁻¹)) := fun u => by
      rw [← mul_assoc, ← neg_mul, ← ad_transpose_anti_commute, mul_assoc, matrix_right_inverse, mul_one]
    have := trace_transpose (D.embed_right_real D.y₀ * D.embed_right_real D.y₀ * ad D.L ℂ x)
    simp only [transpose_mul, data_bundle_almost_complex_lattice_automorphic.embed_right_real, a, neg_mul, mul_neg, neg_neg, mul_assoc, matrix_mul_right_cancel matrix_left_inverse, one_mul, trace_neg] at this
    rw [trace_mul_comm] at this
    simp only [mul_assoc, matrix_left_inverse, mul_one] at this
    rw [trace_mul_comm, mul_assoc] at this
    rw [mul_assoc]; exact self_eq_neg.1 this.symm
  rw [dotProduct_comm, dotProduct_comm _ x, mulVec_sum, dotProduct_sum, mulVec_smul, dotProduct_smul, dot_product_symmetry, ad_trace_bilinear_form]
  simp only [bilinear_form_entry_identity]
  show (J * (K.A * ad D.L ℂ x * K.B) * J').trace = _
  rw [trace_mul_comm, matrix_mul_right_cancel j, one_mul, trace_mul_comm, ← Matrix.mul_assoc, K.ad_orthogonality.2, data_bundle_almost_complex_lattice_automorphic.pm, smul_mul_assoc, sub_mul, sq, trace_smul,
    trace_sub, t, smul_mul_assoc, trace_smul, data_bundle_almost_complex_lattice_automorphic.embed_right_real]
  simp only [smul_eq_mul]; ring
theorem S_prime_formula : S' (term_soudpy K * Jᵀ) (K.B * J') = (transpose_relation D.L ℂ)⁻¹ * (of fun i j => (D.pm D.y₀ * ad D.L ℂ (Pi.single i 1) * D.pm D.y₀ *
    ad D.L ℂ (Pi.single j 1)).trace) - (2 : ℂ)⁻¹ • (D.pm D.y₀ + D.filter_add_step D.y₀) := by
  have m : transpose_relation D.L ℂ * (filter_mul_step (term_soudpy K * Jᵀ) (K.B * J') * (((filter_mul_step (term_soudpy K * Jᵀ) (K.B * J')).submatrix id Prod.swap)ᵀ * transpose_relation D.L ℂ)) =
      of fun i j => (D.pm D.y₀ * ad D.L ℂ (Pi.single i 1) * D.pm D.y₀ * ad D.L ℂ (Pi.single j 1)).trace := by
    have c : ∀ a p, (transpose_relation D.L ℂ * filter_mul_step (term_soudpy K * Jᵀ) (K.B * J') : decision_tree_structure D _) a p =
        (J * (K.A * ad D.L ℂ (Pi.single a 1) * K.B) * J') p.2 p.1 := fun a p => by
      rw [← bilinear_form_entry_identity, single_one_dotProduct]; rfl
    conv_lhs => rw [← Matrix.mul_assoc]; rhs; rw [← ad_trace_form_symmetric, ← transpose_mul, scalar_mul_submatrix_swap_commute]
    ext a a'
    rw [Matrix.mul_apply, Fintype.sum_prod_type_right]
    simp only [transpose_apply, submatrix_apply, id, c, Prod.swap]
    show ((J * (K.A * ad D.L ℂ (Pi.single a 1) * K.B) * J') * (J * (K.A * ad D.L ℂ (Pi.single a' 1) * K.B) * J')).trace = _
    rw [← mul_assoc, trace_mul_comm, of_apply, ← K.ad_orthogonality.2]
    simp only [Matrix.mul_assoc, matrix_mul_right_cancel j, Matrix.one_mul]
    rw [trace_mul_comm K.B]
    simp only [Matrix.mul_assoc]
  have t : Jᵀ * J'ᵀ = 1 := by rw [← transpose_mul, j, transpose_one]
  rw [← m, matrix_mul_right_cancel matrix_left_inverse, one_mul, S', R, R', transpose_fromCols, transpose_fromCols, fromRows_mul, fromRows_mul, fromCols_mul_fromRows,
    fromCols_mul_fromRows]
  simp only [transpose_smul, transpose_mul, transpose_transpose, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, matrix_mul_right_cancel t, matrix_mul_right_cancel j,
    Matrix.one_mul, B_transpose_L_eq, transpose_L_eq_A, K.ad_orthogonality.2]
  module
omit j

structure approx_condition_D (e Ψ : sq_matrix D.n ℂ) : Prop where
  exp_decay_factor : e * e = e
  c : ∀ x, e * ad D.L ℂ x = ad D.L ℂ x * e
  y0_in_domain_X : e * D.embed_right_real D.y₀ = 0
  embed_to_r_vector : Ψ * ((transpose_relation D.L ℂ)⁻¹ * (of fun i j => (D.pm D.y₀ * ad D.L ℂ (Pi.single i 1) * D.pm D.y₀ * ad D.L ℂ (Pi.single j 1)).trace) +
    e - (2 : ℂ)⁻¹ • (D.pm D.y₀ + D.filter_add_step D.y₀)) = 1
structure triplet_structure (e g g' : sq_matrix D.n ℂ) (J J' : sq_matrix N ℂ) : Prop where
  hm : parabolic_automorphism_structure D.L g
  gg : g * g' = 1
  pair_element : J' * J = 1
  eg : e * g = e ∧ g * e = e
def exists_renaming_subgroup (e g : sq_matrix D.n ℂ) (J J' : sq_matrix K.N ℂ) : decision_tree_structure D (algebraic_element K.N ⊕ Fin D.n) := fromCols (R (g * (term_soudpy K * Jᵀ)) (g * (K.B * J'))) e
def dual_block_matrix_construction (e Ψ g g' : sq_matrix D.n ℂ) (J J' : sq_matrix K.N ℂ) : Matrix (algebraic_element K.N ⊕ Fin D.n) (Fin D.n) ℂ :=
  fromRows ((R' (g * (term_soudpy K * Jᵀ)) (g * (K.B * J')))ᵀ * transpose_relation D.L ℂ * (g * Ψ * g')) e
def root_set_union : Matrix (algebraic_element K.N ⊕ Fin D.n) (algebraic_element K.N ⊕ Fin D.n) ℂ := diagonal (Sum.elim (Sum.elim (Sum.elim 1 0) 1) 1)
def zero_block_matrix : Matrix (algebraic_element K.N ⊕ Fin D.n) (Fin D.n) ℂ := fromRows (fromRows (fromRows (K.Bᵀ * transpose_relation D.L ℂ) 0) 0) 0
theorem mul_eq_2 : zero_block_matrix K * D.filter_add_step D.y₀ = zero_block_matrix K := by
  simp only [zero_block_matrix, fromRows_mul, Matrix.zero_mul, ← B_transpose_L_eq K, matrix_mul_right_cancel (B_transpose_L_eq_one K), Matrix.one_mul]

end fast_growing_bounds_algebraic.analytic_diophantine_approximation.symplectic_change_of_basis
