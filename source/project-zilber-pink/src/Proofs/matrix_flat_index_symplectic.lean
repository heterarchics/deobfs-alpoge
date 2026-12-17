import Proofs.kronecker_submatrix_hom
import Proofs.integer_matrix_props

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integer_matrix_properties
open Matrix Complex matrix_quadratic_form_bounds matrix_quadratic_form_bounds.torus_fourier_theta_series
open scoped Kronecker
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def orbit_embedding {R : Type} (Y : Matrix ι ι R) : Matrix (ι × ι) Unit R := Matrix.of fun p _ => Y p.1 p.2
theorem kronecker_mul_flat_index {R : Type} [CommRing R] (X Y : Matrix ι ι R) : (X ⊗ₖ (1 : Matrix ι ι R)) * orbit_embedding Y = orbit_embedding (X * Y) := by
  ext ⟨i, j⟩ u; simp [orbit_embedding, mul_apply, Fintype.sum_prod_type, one_apply]
omit [DecidableEq ι] in
theorem trace_flat_index_product (X Y : Matrix ι ι ℚ) : ((orbit_embedding Xᵀ)ᵀ * orbit_embedding Y).trace = (X * Y).trace := by
  simp only [trace, diag, orbit_embedding, mul_apply, Fintype.sum_prod_type_right, transpose_apply, of_apply, Fintype.sum_unique]
theorem conditional_select (O : Subring (Matrix ι ι ℤ)) {N : ℕ} (hN : 0 < N) (h : ∀ x, N • x ∈ O) :
    ∃ (n : ℕ) (B : Matrix (ι × ι) (Fin n) ℚ) (B' : Matrix (Fin n) (ι × ι) ℚ), is_integer_matrix_integer_matrix_properties B ∧ B * B' = 1 ∧ B' * B = 1 ∧
      (∀ w ∈ O, is_integer_matrix_integer_matrix_properties (B' * (matrix_int_cast w ⊗ₖ (1 : Matrix ι ι ℚ)) * B)) ∧
      (∀ z : Matrix (Fin n) Unit ℚ, is_integer_matrix_integer_matrix_properties z → ∃ w ∈ O, B * z = orbit_embedding (matrix_int_cast w)) ∧ is_integer_matrix_integer_matrix_properties (B' * orbit_embedding 1) := by
  let cur : (ι × ι → ℤ) →ₗ[ℤ] Matrix ι ι ℤ :=
    { toFun x := Matrix.of fun i j => x (i, j), map_add' _ _ := rfl, map_smul' _ _ := rfl }
  obtain ⟨n, B, C, a, b, m⟩ := energy_vector ((AddSubgroup.toIntSubmodule O.toAddSubgroup).comap cur) N fun x => h (cur x)
  replace m : ∀ x, cur x ∈ O ↔ ∃ y, B *ᵥ y = x := m
  have triangular_action_conditions : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  have b' : ((N : ℚ)⁻¹ • matrix_int_cast C) * matrix_int_cast B = 1 := by
    rw [Matrix.smul_mul, ← rank_mul, b, rank_smul_nat, rank_one_integer_matrix_properties, inv_smul_smul₀ triangular_action_conditions]
  have key : ∀ (μ : Type) (X : Matrix (ι × ι) μ ℤ), (∀ j, cur (fun p => X p j) ∈ O) → is_integer_matrix_integer_matrix_properties (((N : ℚ)⁻¹ • matrix_int_cast C) * matrix_int_cast X) :=
    fun μ X hX => by
      choose y hy using fun j => (m _).1 (hX j)
      have : X = B * (Matrix.of y)ᵀ := by ext p j; exact (congrFun (hy j) p).symm
      rw [this, rank_mul, ← Matrix.mul_assoc, b', Matrix.one_mul]; exact int_matrix_to_rat_is_integer _
  refine ⟨n, matrix_int_cast B, (N : ℚ)⁻¹ • matrix_int_cast C, int_matrix_to_rat_is_integer _, ?_, b', fun w hw => ?_, fun z hz => ?_, ?_⟩
  · rw [Matrix.mul_smul, ← rank_mul, a, rank_smul_nat, rank_one_integer_matrix_properties, inv_smul_smul₀ triangular_action_conditions]
  · have : matrix_int_cast w ⊗ₖ (1 : Matrix ι ι ℚ) = matrix_int_cast (w ⊗ₖ (1 : Matrix ι ι ℤ)) := by ext p q; simp [matrix_int_cast, one_apply]
    rw [this, Matrix.mul_assoc, ← rank_mul]
    refine key _ _ fun j => ?_
    have e : cur (fun p => ((w ⊗ₖ (1 : Matrix ι ι ℤ)) * B) p j) = w * cur fun         p => B p j := by
      ext r s; exact congrFun (congrFun (kronecker_mul_flat_index w (cur fun p => B p j)) (r, s))      ()
    rw [e]
    exact O.mul_mem hw ((m _).2 ⟨Pi.single j 1, by ext p; simp⟩)
  · obtain ⟨z, rfl⟩ := hz.ex
    exact ⟨_, (m _).2 ⟨fun i => z i (), rfl⟩, by rw [← rank_mul]; rfl⟩
  · rw [← rank_one_integer_matrix_properties]; exact key Unit (orbit_embedding 1) fun _ => O.one_mem

theorem symplectic_conjugation_submatrix {G : ℕ} (f : fin_g_coproduct G ≃ ι) {Q : Matrix ι (fin_g_coproduct G) ℚ} {Q' : Matrix (fin_g_coproduct G) ι ℚ} (h2 : Q' * Q = 1) {Ω : Matrix ι ι ℚ}
    (sym_implies : Ω.submatrix f f = J (Fin G) ℚ) (h : Qᵀ * Ω * Q = J (Fin G) ℚ) :
    ∃ α ∈ symplecticGroup (Fin G) ℚ, ∀ X : Matrix ι ι ℚ, α * X.submatrix f f * α⁻¹ = Q' * X * Q := by
  have a : Q'.submatrix id f * Q.submatrix f id = 1 := by rw [submatrix_mul_equiv, h2]; rfl
  have b : (Q.submatrix f id)ᵀ * J (Fin G) ℚ * Q.submatrix f id = J (Fin G) ℚ := by
    nth_rw 1 [← sym_implies]
    rw [transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, h]; rfl
  refine ⟨Q'.submatrix id f, SymplecticGroup.mem_iff'.2 ?_, fun X => ?_⟩
  · nth_rw 1 [← b]
    rw [← mul_assoc, ← mul_assoc, ← transpose_mul, mul_assoc, mul_eq_one_comm.1 a, transpose_one, one_mul, mul_one]
  · rw [inv_eq_right_inv a, submatrix_mul_equiv, submatrix_mul_equiv]; rfl
end
variable {g : ℕ}
abbrev peirce_condition (g : ℕ) := fin_g_coproduct g × eight_dim_index
abbrev height_growth_structure (g : ℕ) := Fintype.card (Fin g × peirce_condition g)
def term_soudpy (g : ℕ) : Fin (height_growth_structure g) ≃ Fin g × peirce_condition g := (Fintype.equivFin _).symm

theorem symplectic_subring_embedding (O : Subring (matrix_over g ℤ)) {N : ℕ} (hN : 0 < N) (h : ∀ x, N • x ∈ O) :
    ∃ α ∈ symplecticGroup (Fin (height_growth_structure g)) ℚ,
      (∀ w ∈ O, J (Fin g) ℤ * wᵀ * -J (Fin g) ℤ ∈ O → is_integer_matrix_integer_matrix_properties (α * evaluate_group_homomorphism_at_point (exp_decay_factor (term_soudpy g)) ℚ (omega_is_good w) * α⁻¹)) ∧
      (∀ Y, is_integer_matrix_integer_matrix_properties (α * evaluate_group_homomorphism_at_point (exp_decay_factor (term_soudpy g)) ℚ Y * α⁻¹) → ∃ w ∈ O, omega_is_good w = Y) ∧
      ∀ A : matrix_over g ℤ, ∃ A' : matrix_over (height_growth_structure g) ℤ, ∀ Y, (omega_is_good A' * (α * evaluate_group_homomorphism_at_point (exp_decay_factor (term_soudpy g)) ℚ Y * α⁻¹)).trace = (omega_is_good A * Y).trace := by
  obtain ⟨n, B, B', z, bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, le_two_pow_T⟩ := conditional_select O hN h
  have poly_struct_invariance : ∀ {μ : Type} (X : Matrix (fin_g_coproduct g × fin_g_coproduct g) μ ℚ), B * (B' * X) = X := fun X => by
    rw [← Matrix.mul_assoc, bound_iterated, Matrix.one_mul]
  obtain ⟨y₀, le_two_pow_T, h_bound_le_threshold⟩ : ∃ y₀ : Matrix (Fin n) Unit ℚ, is_integer_matrix_integer_matrix_properties y₀ ∧ B * y₀ = orbit_embedding (1 : matrix_over g ℚ) := ⟨_, le_two_pow_T, poly_struct_invariance _⟩
  have p_adic_quotient_comp : ∀ {μ : Type} (X : Matrix (fin_g_coproduct g × fin_g_coproduct g) μ ℚ), B'ᵀ * (Bᵀ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, ← transpose_mul, bound_iterated, transpose_one, Matrix.one_mul]
  have km : ∀ {μ : Type} (X Y : matrix_over g ℚ) (Z : Matrix (fin_g_coproduct g × fin_g_coproduct g) μ ℚ), (X ⊗ₖ (1 : matrix_over g ℚ)) * ((Y ⊗ₖ (1 : matrix_over g ℚ)) * Z) =
      ((X * Y) ⊗ₖ (1 : matrix_over g ℚ)) * Z := fun X Y Z => by rw [← Matrix.mul_assoc, ← mul_kronecker_mul, mul_one]
  obtain ⟨G, Q, Q', q_bracket_bound, pm_identity, ev_negation_identity, four_arg_typed_product, p, i, zp, gamma_in_level3_implies, field_extension_rational_function_closure, -⟩ := mvpoly_vanishes_on_torus (Bᵀ * (J (Fin g) ℚ ⊗ₖ (1 : matrix_over g ℚ)) * B)
    (B' * ((-J (Fin g) ℚ) ⊗ₖ (1 : matrix_over g ℚ)) * B'ᵀ) ((z.transpose_2.mul ((show is_integer_matrix_integer_matrix_properties (J (Fin g) ℚ) by rw [← rank_ones_matrix]; exact int_matrix_to_rat_is_integer _).proj_second_component one_3)).mul z)
    (by
      have : (-J (Fin g) ℚ) ⊗ₖ (1 : matrix_over g ℚ) = -(J (Fin g) ℚ ⊗ₖ (1 : matrix_over g ℚ)) := by ext i j; simp
      rw [transpose_mul, transpose_mul, transpose_transpose, khatri_rao_transpose, J_transpose, transpose_one, this, Matrix.neg_mul,
        Matrix.mul_neg, Matrix.mul_assoc])
    (by simp only [Matrix.mul_assoc, p_adic_quotient_comp, km, neg_mul, J_squared, neg_neg, one_kronecker_one, Matrix.one_mul, k_leq_R_bound])
  have r : ∀ (C : Matrix (Fin n) (fin_g_coproduct g × fin_g_coproduct g) ℚ) (R : Matrix (fin_g_coproduct G) (Fin n × eight_dim_index) ℚ)
      (X : Matrix (fin_g_coproduct g × fin_g_coproduct g) (fin_g_coproduct g × fin_g_coproduct g) ℚ),
      R * (C ⊗ₖ (1 : Matrix eight_dim_index eight_dim_index ℚ)) * (X ⊗ₖ (1 : Matrix eight_dim_index eight_dim_index ℚ)) * ((B ⊗ₖ (1 : Matrix eight_dim_index eight_dim_index ℚ)) * Q) =
        R * ((C * X * B) ⊗ₖ (1 : Matrix eight_dim_index eight_dim_index ℚ)) * Q := fun C R X => by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc R, Matrix.mul_assoc R, ← mul_kronecker_mul, ← mul_kronecker_mul, mul_one, mul_one]
  obtain rfl : G = height_growth_structure g := by
    have t1 := trace_mul_comm Q Q'
    have t2 := trace_mul_comm B B'
    rw [q_bracket_bound, pm_identity, trace_one, trace_one, Nat.cast_inj] at t1
    rw [bound_iterated, k_leq_R_bound, trace_one, trace_one, Nat.cast_inj] at t2
    simp only [height_growth_structure, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] at t1 t2 ⊢
    rw [← t2] at t1; nlinarith
  have d : ∀ Y : matrix_over g ℚ, ((Y ⊗ₖ (1 : matrix_over g ℚ)) ⊗ₖ (1 : Matrix eight_dim_index eight_dim_index ℚ)).submatrix
      ((exp_decay_factor (term_soudpy g)).trans (Equiv.prodAssoc _ _ _).symm) ((exp_decay_factor (term_soudpy g)).trans (Equiv.prodAssoc _ _ _).symm) =
        evaluate_group_homomorphism_at_point (exp_decay_factor (term_soudpy g)) ℚ Y := fun Y => by
    rw [det_D_as_real_eq_real_det, ← one_kronecker_one (m := fin_g_coproduct g) (n := eight_dim_index)]; ext a b; exact mul_assoc _ _ _
  obtain ⟨α, a1, a2⟩ := symplectic_conjugation_submatrix ((exp_decay_factor (term_soudpy g)).trans (Equiv.prodAssoc _ _ _).symm) (Q := (B ⊗ₖ (1 : Matrix eight_dim_index eight_dim_index ℚ)) * Q)
    (Q' := Q' * (B' ⊗ₖ (1 : Matrix eight_dim_index eight_dim_index ℚ))) (by
      have := r B' Q' 1
      rwa [one_kronecker_one, Matrix.mul_one, Matrix.mul_one, k_leq_R_bound, one_kronecker_one, Matrix.mul_one, pm_identity] at this)
    ((d _).trans (J_matrix_commutes_with_map _ _)) (by rw [transpose_mul, khatri_rao_transpose, transpose_one, r, ev_negation_identity])
  have a3 : ∀ Y, α * evaluate_group_homomorphism_at_point (exp_decay_factor (term_soudpy g)) ℚ Y * α⁻¹ = Q' * ((B' * (Y ⊗ₖ (1 : matrix_over g ℚ)) * B) ⊗ₖ (1 : Matrix eight_dim_index eight_dim_index ℚ)) * Q :=
    fun Y => by rw [← d, a2, r]
  have a_le_t_minus_invR_times_J_with_Q : ∀ Y : matrix_over g ℚ, B * (p * (α * evaluate_group_homomorphism_at_point (exp_decay_factor (term_soudpy g)) ℚ Y * α⁻¹) * i * y₀) = orbit_embedding Y := fun Y => by
    rw [a3, field_extension_rational_function_closure]; simp only [Matrix.mul_assoc, poly_struct_invariance, h_bound_le_threshold, kronecker_mul_flat_index, mul_one]
  refine ⟨α, a1, fun w w_of_EE_identity w_of_WEx_identity => ?_, fun Y y => ?_, fun A => ?_⟩
  · rw [a3]
    refine four_arg_typed_product _ (card_le_two_pow_T w w_of_EE_identity) ?_
    have := (card_le_two_pow_T _ w_of_WEx_identity).transpose_2
    rw [rank_mul, rank_mul, rank_neg, rank_ones_matrix, show matrix_int_cast wᵀ = (omega_is_good w)ᵀ from rfl] at this
    simpa only [transpose_mul, khatri_rao_transpose, transpose_one, transpose_neg, J_transpose, neg_neg, transpose_transpose,
      Matrix.mul_assoc, poly_struct_invariance, km] using this
  · obtain ⟨w, w_of_EE_identity, w_of_WEx_identity⟩ := block_matrix_assembly _ (((zp.mul y).mul gamma_in_level3_implies).mul le_two_pow_T)
    rw [a_le_t_minus_invR_times_J_with_Q] at w_of_WEx_identity
    exact ⟨w, w_of_EE_identity, by ext a b; exact (congrFun (congrFun w_of_WEx_identity (a, b)) ()).symm⟩
  · have one_point_measure_def : is_integer_matrix_integer_matrix_properties (orbit_embedding (omega_is_good A)ᵀ)ᵀ := fun _ _ => int_matrix_to_rat_is_integer A _ _
    obtain ⟨A', e⟩ := ((gamma_in_level3_implies.mul le_two_pow_T).mul (one_point_measure_def.mul (z.mul zp))).ex
    refine ⟨A', fun Y => ?_⟩
    rw [← trace_flat_index_product (omega_is_good A), ← a_le_t_minus_invR_times_J_with_Q Y, show omega_is_good A' = _ from e, Matrix.mul_assoc (i * _), trace_mul_comm]
    simp only [Matrix.mul_assoc]

end almost_complex_lattice_automorphic.integer_matrix_properties
