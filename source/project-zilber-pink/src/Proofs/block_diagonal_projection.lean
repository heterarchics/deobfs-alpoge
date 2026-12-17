import Proofs.symplectic_theta_series
set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.torus_fourier_theta_series
open Matrix Complex
variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] {Ω : Matrix ι ι ℤ} {σ : ℂ ≃+* ℂ}
  {χ χ' : (ι → ℤ) → ℂ} {J J' : Matrix ι ι ℝ} {Θ tiling_type : (ι → ℂ) → ℂ} {u : ℕ → Matrix ι ι ℤ} {κ : ℂ}
  {v v' : Matrix ι ρ ℂ} {s s' : Matrix ρ ρ ℂ} {B : ℕ → Matrix ι ρ ℤ} {C : ℕ → Matrix ρ ρ ℤ}

theorem map_r_matrix_injective {X Y : Matrix ι ι ℝ} (h : real_cast_bound_at_level X = real_cast_bound_at_level Y) : X = Y := by
  ext i j; exact ofReal_injective (congrFun (congrFun h i) j)
theorem spanning_one {X : ℕ → Matrix ι ι ℤ} (h : ∀ K, 0 < K → t_pow_r_eq K (X K) = 1) : theta_function_properties_trace_identities_and_valuation_bounds fun K => map_ofReal_formula (X K) - 1 :=
  (int_matrix_diff_converges (B := fun _ => 1) fun K hK => zmod_matrix_equiv_iff.2 ((h K hK).trans (map_one _).symm)).congr fun _ _ => by
    rw [← map_one map_ofReal_formula]; rfl
theorem theta_function_properties_trace_identities_and_valuation_bounds.transpose_2 {X : ℕ → Matrix ρ ρ ℂ} (h : theta_function_properties_trace_identities_and_valuation_bounds X) : theta_function_properties_trace_identities_and_valuation_bounds fun K => trace_as_unit_matrix (X K) := fun N hN =>
  let ⟨K₀, h0, h⟩ := h N hN
  ⟨K₀, h0, fun K p q => let ⟨Z, e⟩ := h K p q; ⟨trace_as_unit_matrix Z, by ext; simp [e, trace_as_unit_matrix, lifting_with_ring_hom, trace, Finset.mul_sum]⟩⟩
theorem projection_decomposition_with_integral_matrices (D : theta_structure_torus_fourier_theta_series Ω χ J Θ) (D' : theta_structure_torus_fourier_theta_series Ω χ' J' tiling_type) (h : spectral_data_structure_torus_fourier_theta_series Ω σ Θ tiling_type u) {π : Matrix ι ι ℂ}
    (h_wronskian_pair : shift_le_out fun _ => π) (h1 : π * π = π) (h2 : πᵀ * map_ofReal_formula Ω = map_ofReal_formula Ω * π) (h3 : π * real_cast_bound_at_level J = real_cast_bound_at_level J * π) :
    ∃ (π' : Matrix ι ι ℂ) (A A' : Matrix ι ι ℤ) (d : ℕ), 0 < d ∧ Aᵀ * Ω * A = ((d : ℤ) ^ 2) • Ω ∧ over_morphism_component_properties A * J = J * over_morphism_component_properties A ∧
      A'ᵀ * Ω * A' = ((d : ℤ) ^ 2) • Ω ∧ (∀ N, 0 < N → congruent_mod_n N (u N * A) (A' * u N)) ∧
      π + π - 1 = (d : ℂ)⁻¹ • map_ofReal_formula A ∧ π' + π' - 1 = (d : ℂ)⁻¹ • map_ofReal_formula A' ∧ (shift_le_out fun _ => π') ∧ π' * π' = π' ∧
      π'ᵀ * map_ofReal_formula Ω = map_ofReal_formula Ω * π' ∧ π' * real_cast_bound_at_level J' = real_cast_bound_at_level J' * π' ∧ (theta_function_properties_trace_identities_and_valuation_bounds fun K => map_ofReal_formula (u K) * π - π' * map_ofReal_formula (u K)) ∧
      π'.trace = π.trace ∧ ∀ X : Matrix ι ι ℂ, (shift_le_out fun _ => X) → (theta_function_properties_trace_identities_and_valuation_bounds fun K => X * map_ofReal_formula (u K)) → X = 0 := by
  have bound_iterated : shift_le_out fun _ : ℕ => (1 : Matrix ι ι ℂ) := by simpa using inverse_integer_matrix_bounded fun _ => (1 : Matrix ι ι ℤ)
  obtain ⟨d, hd, hA⟩ := (h_wronskian_pair.add h_wronskian_pair).sub_2 bound_iterated
  obtain ⟨A, hA⟩ := hA 0
  replace hA : map_ofReal_formula A = (d : ℂ) • (π + π - 1) := hA.symm
  have h0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have a1 : Aᵀ * Ω * A = ((d : ℤ) ^ 2) • Ω := mapMatrix_injective (by
    rw [map_mul, map_mul, int_to_complex_matrix_transpose, hA, numerator_map_smul]
    simp only [transpose_smul, transpose_sub, transpose_add, transpose_one, smul_mul_assoc, mul_smul_comm, sub_mul, add_mul,
      h2, one_mul]
    simp only [mul_sub, mul_add, mul_assoc, h1, mul_one]
    push_cast; module)
  have a2 : over_morphism_component_properties A * J = J * over_morphism_component_properties A := map_r_matrix_injective (by
    simp only [map_mul, ofReal_conj_compatibility, hA, smul_mul_assoc, mul_smul_comm, sub_mul, add_mul, mul_sub, mul_add, h3, one_mul, mul_one])
  obtain ⟨A', a3, link, a_le_t_minus_invR_times_J_with_Q⟩ := mem_open_map_mul D D D' D' h h hd a1 a2
  obtain ⟨w, -, hw⟩ := h.action_preserves_membership D'
  have adjusted_weight : theta_function_properties_trace_identities_and_valuation_bounds fun K => map_ofReal_formula (u K) * map_ofReal_formula (w K) - 1 :=
    (spanning_one fun K hK => (map_mul _ _ _).trans (hw K hK).2).congr fun _ _ => by rw [map_mul]
  have unit_of_not_dvd : theta_function_properties_trace_identities_and_valuation_bounds fun K => map_ofReal_formula (w K) * map_ofReal_formula (u K) - 1 :=
    (spanning_one fun K hK => (map_mul _ _ _).trans (hw K hK).1).congr fun _ _ => by rw [map_mul]
  have can : ∀ X : Matrix ι ι ℂ, (shift_le_out fun _ => X) → (theta_function_properties_trace_identities_and_valuation_bounds fun K => X * map_ofReal_formula (u K)) → X = 0 := fun X a b =>
    (((b.mul (inverse_integer_matrix_bounded w)).sub_2 (a.pred_mul_right adjusted_weight)).congr fun _ _ => by noncomm_ring).integrable_zero_2
  have sβ := scaled_matrix_preserves_complex_bilinear_form hd a3
  have cβ : (d : ℂ)⁻¹ • map_ofReal_formula A' * real_cast_bound_at_level J' = real_cast_bound_at_level J' * (d : ℂ)⁻¹ • map_ofReal_formula A' := by
    rw [smul_mul_assoc, mul_smul_comm, ← ofReal_conj_compatibility, ← map_mul, ← map_mul, a_le_t_minus_invR_times_J_with_Q]
  have h_log_level := (inverse_integer_matrix_bounded fun _ => A').bounded_div_instance hd
  have e₁ : theta_function_properties_trace_identities_and_valuation_bounds fun K => map_ofReal_formula (u K) * (π + π - 1) - (d : ℂ)⁻¹ • map_ofReal_formula A' * map_ofReal_formula (u K) :=
    ((int_matrix_diff_converges link).bounded_div_instance hd).congr fun K _ => by
      rw [← inv_smul_smul₀ h0 (π + π - 1), ← hA, map_mul_int_to_complex, map_mul_int_to_complex, smul_sub, mul_smul_comm, smul_mul_assoc]; rfl
  refine ⟨((2 : ℕ) : ℂ)⁻¹ • (1 + (d : ℂ)⁻¹ • map_ofReal_formula A'), A, A', d, hd, a1, a2, a3, link, by rw [hA, inv_smul_smul₀ h0], ?_⟩
  generalize (d : ℂ)⁻¹ • map_ofReal_formula A' = β at *
  have beta_sq_eq_one : β * β = 1 := sub_eq_zero.1 (can _ ((h_log_level.mul h_log_level).sub_2 bound_iterated)
    (((h_log_level.pred_mul_right e₁).add (e₁.mul ((h_wronskian_pair.add h_wronskian_pair).sub_2 bound_iterated))).neg_2.congr fun K _ => by
      simp only [mul_sub, sub_mul, mul_add, add_mul, mul_assoc, h1, mul_one, one_mul]; abel))
  have analytic_at_ball : βᵀ * map_ofReal_formula Ω = map_ofReal_formula Ω * β := by rw [← mul_one (βᵀ * _), ← beta_sq_eq_one, ← mul_assoc, sβ]
  have h_log_level_div := (bound_iterated.add h_log_level).bounded_div_instance two_pos
  have e : theta_function_properties_trace_identities_and_valuation_bounds fun K => map_ofReal_formula (u K) * π - ((2 : ℕ) : ℂ)⁻¹ • (1 + β) * map_ofReal_formula (u K) := (e₁.bounded_div_instance two_pos).congr fun K _ => by
    simp only [smul_mul_assoc, mul_sub, mul_add, add_mul, mul_one, one_mul, Nat.cast_ofNat]; module
  refine ⟨by simp only [Nat.cast_ofNat]; module, h_log_level_div, ?_, ?_, ?_, e, ?_, can⟩
  · simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_one, one_mul, beta_sq_eq_one, Nat.cast_ofNat]; module
  · simp only [transpose_smul, transpose_add, transpose_one, smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_one,
      one_mul, analytic_at_ball]
  · simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_one, one_mul, cβ]
  · generalize ((2 : ℕ) : ℂ)⁻¹ • (1 + β) = π' at *
    have := ((((h_wronskian_pair.pred_mul_right unit_of_not_dvd).sub_2 (e.mul (inverse_integer_matrix_bounded w))).sub_2 (h_log_level_div.pred_mul_right adjusted_weight)).transpose_2.congr (X' := fun _ => trace_as_unit_matrix (π' - π))
      fun K _ => by
        ext
        simp only [trace_as_unit_matrix, of_apply, mul_sub, sub_mul, trace_sub, mul_one, mul_assoc, trace_mul_comm (map_ofReal_formula (u K))]
        ring).integrable_zero_2
    exact sub_eq_zero.1 ((trace_sub _ _).symm.trans (congrFun (congrFun this ()) ()))
theorem ring_identity_idempotent {R : Type} [Ring R] {p r : R} (h1 : p * p = p) (h2 : p * r * p = 0) :
    (1 - r - (1 + r) * (p + p - 1)) * ((p + p - 1) * (1 + r)) + (4 : ℕ) • ((1 - p) * r) =
      (1 - p) * ((2 : ℕ) • ((1 - r * p) * ((p + p - 1) * (1 + r))) + (4 : ℕ) • r) * (1 - p) := by
  have a1 : ∀ z, p * (p * z) = p * z := fun z => by rw [← mul_assoc, h1]
  have a2 : ∀ z, p * (r * (p * z)) = 0 := fun z => by rw [← mul_assoc, ← mul_assoc, h2, zero_mul]
  have a3 : p * (r * p) = 0 := by rw [← mul_assoc, h2]
  simp only [smul_mul_assoc, mul_smul_comm, zero_mul, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, one_mul, mul_one, h1, a1, a2, a3, mul_zero]
  abel
def basis_diagonalization {R : Type} [CommRing R] (ι : Type) [DecidableEq ι] (μ : Matrix ρ ρ R) : Matrix (ι × ρ) (ι × ρ) R :=
  Matrix.of fun p q => if p.1 = q.1 then μ q.2 p.2 else 0
omit [DecidableEq ρ] in
theorem block_diag_mul_compat {R : Type} [CommRing R] (X : Matrix ι ρ R) (μ : Matrix ρ ρ R) : orbit_embedding (X * μ) = basis_diagonalization ι μ * orbit_embedding X := by
  ext ⟨i, j⟩ k; simp [orbit_embedding, basis_diagonalization, mul_apply, Fintype.sum_prod_type, mul_comm]
theorem block_diag_commutes_with_kronecker {R : Type} [CommRing R] (X : Matrix ι ι R) (μ : Matrix ρ ρ R) : basis_diagonalization ι μ * extract_witness_from_existential_bounded_field_degree_framework ρ X = extract_witness_from_existential_bounded_field_degree_framework ρ X * basis_diagonalization ι μ := by
  ext ⟨i, j⟩ ⟨k, l⟩; simp [extract_witness_from_existential_bounded_field_degree_framework, basis_diagonalization, mul_apply, Fintype.sum_prod_type, blockDiagonal_apply, mul_comm]
omit [DecidableEq ι] in
theorem kronecker_mul_compat {R : Type} [CommRing R] (X : Matrix ι ι R) (Y : Matrix ι ρ R) : extract_witness_from_existential_bounded_field_degree_framework ρ X * orbit_embedding Y = orbit_embedding (X * Y) := by
  ext ⟨i, j⟩ k; simp [extract_witness_from_existential_bounded_field_degree_framework, orbit_embedding, mul_apply, Fintype.sum_prod_type, blockDiagonal_apply]
omit [DecidableEq ι] [DecidableEq ρ] in
theorem transpose_kronecker_product {R : Type} [CommRing R] (X Y : Matrix ι ρ R) : (orbit_embedding X)ᵀ * orbit_embedding Y = trace_as_unit_matrix (Xᵀ * Y) := by
  ext; simp [orbit_embedding, trace_as_unit_matrix, mul_apply, trace, Fintype.sum_prod_type_right]
theorem extended_projection_lattice_theorem (D : theta_structure_torus_fourier_theta_series Ω χ J Θ) (D' : theta_structure_torus_fourier_theta_series Ω χ' J' tiling_type) (S : lifting_data_structure_torus_fourier_theta_series Ω σ Θ tiling_type u κ) (l : approximation_condition_torus_fourier_theta_series Ω σ Θ tiling_type u κ v v' s s' B C)
    (int_to_real_add_hom : matrix_is_real v) (h_lower_bound_5 : matrix_is_real v') {π : Matrix (ι × ρ) (ι × ρ) ℂ} (h_wronskian_pair : shift_le_out fun _ => π) (h1 : π * π = π)
    (h2 : πᵀ * extract_witness_from_existential_bounded_field_degree_framework ρ (map_ofReal_formula Ω) = extract_witness_from_existential_bounded_field_degree_framework ρ (map_ofReal_formula Ω) * π) (h3 : π * extract_witness_from_existential_bounded_field_degree_framework ρ (real_cast_bound_at_level J) = extract_witness_from_existential_bounded_field_degree_framework ρ (real_cast_bound_at_level J) * π) (h4 : π * orbit_embedding v = orbit_embedding v) :
    ∃ (π' : Matrix (ι × ρ) (ι × ρ) ℂ) (b₀ : Matrix ι ρ ℂ), (shift_le_out fun _ => π') ∧ (shift_le_out fun _ => b₀) ∧ π' * π' = π' ∧
      π'ᵀ * extract_witness_from_existential_bounded_field_degree_framework ρ (map_ofReal_formula Ω) = extract_witness_from_existential_bounded_field_degree_framework ρ (map_ofReal_formula Ω) * π' ∧ π' * extract_witness_from_existential_bounded_field_degree_framework ρ (real_cast_bound_at_level J') = extract_witness_from_existential_bounded_field_degree_framework ρ (real_cast_bound_at_level J') * π' ∧
      (theta_function_properties_trace_identities_and_valuation_bounds fun K => extract_witness_from_existential_bounded_field_degree_framework ρ (map_ofReal_formula (u K)) * π - π' * extract_witness_from_existential_bounded_field_degree_framework ρ (map_ofReal_formula (u K))) ∧ π'.trace = π.trace ∧ orbit_embedding b₀ = (1 - π') * orbit_embedding v' ∧
      (theta_function_properties_trace_identities_and_valuation_bounds fun K => orbit_embedding b₀ - (1 - π') * orbit_embedding (lifting_with_ring_hom (B K))) ∧ ∀ μ : Matrix ρ ρ ℤ, μ.IsSymm → π * basis_diagonalization ι (lifting_with_ring_hom μ) * π = 0 →
        (s * lifting_with_ring_hom μ).trace = 0 → π' * basis_diagonalization ι (lifting_with_ring_hom μ) * π' = 0 ∧
          theta_function_properties_trace_identities_and_valuation_bounds fun K => trace_as_unit_matrix ((s' - lifting_with_ring_hom (C K) + b₀ᵀ * map_ofReal_formula Ω * (v' - lifting_with_ring_hom (B K))) * lifting_with_ring_hom μ) := by
  obtain ⟨π', A, A', d, hd, a1, a2, a3, link, hγ, hβ, h_log_level_div, p1, p2, two_pow_le_ack_three, e, pow_four_le_two_pow, can⟩ :=
    projection_decomposition_with_integral_matrices D.pow D'.pow S.h.pow h_wronskian_pair h1 (by rwa [block_diag_commutes_with_adj]) (by rwa [block_diag_commutes_with_transpose])
  simp only [block_diag_commutes_with_adj, block_diag_commutes_with_transpose] at p2 two_pow_le_ack_three e can
  choose! k hk using fun K (hK : 0 < K) => ring_aut_maps_rational_exponent σ hK
  have index_three : ∀ {a b : Type}, shift_le_out fun _ : ℕ => (0 : Matrix a b ℂ) := ⟨1, one_pos, fun _ => ⟨0, by ext; simp [lifting_with_ring_hom]⟩⟩
  have bound_iterated : shift_le_out fun _ : ℕ => (1 : Matrix (ι × ρ) (ι × ρ) ℂ) := by simpa using inverse_integer_matrix_bounded fun _ => (1 : Matrix (ι × ρ) _ ℤ)
  have m1 : lifting_with_ring_hom (1 : Matrix ρ ρ ℤ) = 1 := map_one map_ofReal_formula
  have vp : ∀ (X : Matrix ι ρ ℂ) (μ : Matrix ρ ρ ℤ), orbit_embedding (X * lifting_with_ring_hom (1 + μ)) = (1 + basis_diagonalization ι (lifting_with_ring_hom μ)) * orbit_embedding X := fun X μ => by
    rw [cast_matrix_add, m1, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, ← block_diag_mul_compat]; rfl
  have vec_mul_matrix_col_expansion : ∀ (X : Matrix ι ρ ℂ) (μ : Matrix ρ ρ ℤ), orbit_embedding (X * lifting_with_ring_hom (1 - μ)) = (1 - basis_diagonalization ι (lifting_with_ring_hom μ)) * orbit_embedding X := fun X μ => by
    rw [cast_matrix_sub, m1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, ← block_diag_mul_compat]; rfl
  have tr : ∀ (X : Matrix ρ ρ ℂ) (μ : Matrix ρ ρ ℤ), μ.IsSymm → trace_as_unit_matrix ((lifting_with_ring_hom (1 + μ))ᵀ * X * lifting_with_ring_hom (1 + μ)) =
      trace_as_unit_matrix ((lifting_with_ring_hom (1 - μ))ᵀ * X * lifting_with_ring_hom (1 - μ)) + (4 : ℂ) • trace_as_unit_matrix (X * lifting_with_ring_hom μ) := fun X μ h => by
    ext
    simp only [← map_transpose_int_to_complex, transpose_add, transpose_sub, transpose_one, h.eq, cast_matrix_add, cast_matrix_sub, m1, trace_as_unit_matrix, of_apply, add_mul,
      mul_add, sub_mul, mul_sub, one_mul, mul_one, trace_add, trace_sub, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      trace_mul_comm (lifting_with_ring_hom μ) X]
    ring
  have multiplicative_theta_operator_algebra : ∀ {X : Matrix ι ρ ℂ} (μ : Matrix ρ ρ ℤ), matrix_is_real X → matrix_is_real (orbit_embedding (X * lifting_with_ring_hom μ)) := fun μ h p _ => by
    simp [orbit_embedding, mul_apply, lifting_with_ring_hom, h _]
  have main := fun (μ : Matrix ρ ρ ℤ) (hμ : μ.IsSymm) (h5 : π * basis_diagonalization ι (lifting_with_ring_hom μ) * π = 0) (reduction_coordinate_height_dichotomy : (s * lifting_with_ring_hom μ).trace = 0) =>
    main_convergence_result_torus_fourier_theta_series D.pow D.pow D'.pow D'.pow S.h.pow S.h.pow S.v.pow S.v.pow S.sieve_structure_pow hd a1 a2 a3 link hγ hβ (multiplicative_theta_operator_algebra _ h_lower_bound_5) (multiplicative_theta_operator_algebra _ int_to_real_add_hom)
      (multiplicative_theta_operator_algebra _ h_lower_bound_5) index_three index_three (by
        rw [vp, vec_mul_matrix_col_expansion, add_zero, ← h4, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
        congr 1
        simp only [mul_add, add_mul, sub_mul, mul_one, one_mul, h1, h5]; abel)
      (fun m => by
        rw [tr s μ hμ, show trace_as_unit_matrix (s * lifting_with_ring_hom μ) = 0 by ext; exact reduction_coordinate_height_dichotomy]; simp) hk (l.pull (1 + μ)).pow (l.pull (1 - μ)).pow
      fun _ => rfl
  have height_zero_real : basis_diagonalization ι (lifting_with_ring_hom (0 : Matrix ρ ρ ℤ)) = 0 := by ext; simp [basis_diagonalization, lifting_with_ring_hom]
  have evaluate_over_D : ∀ (X : Matrix ι ρ ℤ) (μ : Matrix ρ ρ ℤ), lifting_with_ring_hom (orbit_embedding (X * μ)) = orbit_embedding (lifting_with_ring_hom X * lifting_with_ring_hom μ) := fun X μ => by rw [← map_mul_int_to_complex]; rfl
  have ε : theta_function_properties_trace_identities_and_valuation_bounds fun K => (1 - π') * orbit_embedding v' - (1 - π') * orbit_embedding (lifting_with_ring_hom (B K)) :=
    ((main 0 isSymm_zero (by simp [height_zero_real]) (by simp [lifting_with_ring_hom])).1.bounded_div_instance two_pos).congr fun K _ => by
      simp only [m1, Matrix.mul_one, show lifting_with_ring_hom (orbit_embedding (B K)) = orbit_embedding (lifting_with_ring_hom (B K)) from rfl, add_zero, sub_zero, Matrix.one_mul, Matrix.mul_zero, Matrix.sub_mul, Matrix.add_mul,
        Nat.cast_ofNat]
      module
  have sign_form := constant_matrix_bounded ε ((bound_iterated.sub_2 h_log_level_div).mul (pred2_of_int_matrix_seq fun K => orbit_embedding (B K)))
  obtain ⟨b₀, hb⟩ : ∃ b₀, orbit_embedding b₀ = (1 - π') * orbit_embedding v' := ⟨Matrix.of fun i j => ((1 - π') * orbit_embedding v' : Matrix _ Unit ℂ) (i, j) (), rfl⟩
  refine ⟨π', b₀, h_log_level_div, (hb ▸ sign_form).submatrix_2 (fun i j => (i, j)) fun _ _ => (), p1, p2, two_pow_le_ack_three, e, pow_four_le_two_pow, hb, hb ▸ ε,
    fun μ hμ h5 reduction_coordinate_height_dichotomy => ?_⟩
  have h_block_diag_support : shift_le_out fun _ : ℕ => basis_diagonalization ι (lifting_with_ring_hom μ) := ⟨1, one_pos, fun _ => ⟨basis_diagonalization ι μ, by ext; simp [basis_diagonalization, lifting_with_ring_hom]⟩⟩
  have q : π' * basis_diagonalization ι (lifting_with_ring_hom μ) * π' = 0 := can _ ((h_log_level_div.mul h_block_diag_support).mul h_log_level_div)
    ((((e.mul h_block_diag_support).mul h_wronskian_pair).add ((h_log_level_div.mul h_block_diag_support).pred_mul_right e)).neg_2.congr fun K _ => by
      rw [sub_mul, sub_mul, mul_assoc _ π, mul_assoc _ _ π, h5, mul_assoc π' (extract_witness_from_existential_bounded_field_degree_framework _ _), ← block_diag_commutes_with_kronecker]
      noncomm_ring)
  have complexity_ratio : (basis_diagonalization ι (lifting_with_ring_hom μ))ᵀ * extract_witness_from_existential_bounded_field_degree_framework ρ (map_ofReal_formula Ω) = extract_witness_from_existential_bounded_field_degree_framework ρ (map_ofReal_formula Ω) * basis_diagonalization ι (lifting_with_ring_hom μ) := by
    rw [← block_diag_commutes_with_kronecker]; congr 1; ext p q; simp [basis_diagonalization, lifting_with_ring_hom, eq_comm, hμ.apply p.2 q.2]
  have unit_submodule_one : shift_le_out fun _ : ℕ => extract_witness_from_existential_bounded_field_degree_framework ρ (map_ofReal_formula Ω) := by simpa only [block_diag_commutes_with_adj] using inverse_integer_matrix_bounded fun _ => extract_witness_from_existential_bounded_field_degree_framework ρ Ω
  have bN := ((bound_iterated.sub_2 (h_block_diag_support.mul h_log_level_div)).mul (((h_log_level_div.add h_log_level_div).sub_2 bound_iterated).mul (bound_iterated.add h_block_diag_support))).pred2_smul_int fun _ => 2
  have h_deficiency_eq := ((main μ hμ h5 reduction_coordinate_height_dichotomy).2.bounded_div_instance two_pos).congr (X' := fun K => _) fun K _ =>
    (show ∀ X : Matrix Unit Unit ℂ, X = ((2 : ℕ) : ℂ)⁻¹ • (X + Xᵀ) from fun X => by ext; simp; ring) _
  refine ⟨q, (((((sign_form.T.mul unit_submodule_one).mul (bN.add (h_block_diag_support.pred2_smul_int fun _ => 4))).pred_mul_right ε).sub_2 h_deficiency_eq).bounded_div_instance four_pos).congr fun K _ => ?_⟩
  have epsilon_M : ∀ ν : Matrix ρ ρ ℤ, lifting_with_ring_hom (trace_as_unit_matrix (νᵀ * C K * ν)) = trace_as_unit_matrix ((lifting_with_ring_hom ν)ᵀ * lifting_with_ring_hom (C K) * lifting_with_ring_hom ν) := fun ν => by
    rw [← map_transpose_int_to_complex, ← map_mul_int_to_complex, ← map_mul_int_to_complex]; ext; simp [trace_as_unit_matrix, lifting_with_ring_hom, trace]
  have t1 : trace_as_unit_matrix ((s' - lifting_with_ring_hom (C K) + b₀ᵀ * map_ofReal_formula Ω * (v' - lifting_with_ring_hom (B K))) * lifting_with_ring_hom μ) = trace_as_unit_matrix (s' * lifting_with_ring_hom μ) - trace_as_unit_matrix (lifting_with_ring_hom (C K) * lifting_with_ring_hom μ) +
      (orbit_embedding b₀)ᵀ * extract_witness_from_existential_bounded_field_degree_framework ρ (map_ofReal_formula Ω) * basis_diagonalization ι (lifting_with_ring_hom μ) * (orbit_embedding v' - orbit_embedding (lifting_with_ring_hom (B K))) := by
    rw [Matrix.mul_assoc (_ * _) (basis_diagonalization _ _), show orbit_embedding v' - orbit_embedding (lifting_with_ring_hom (B K)) = orbit_embedding (v' - lifting_with_ring_hom (B K)) from rfl, ← block_diag_mul_compat,
      Matrix.mul_assoc (orbit_embedding b₀)ᵀ, kronecker_mul_compat, transpose_kronecker_product]
    ext; simp [trace_as_unit_matrix, add_mul, sub_mul, Matrix.mul_assoc]
  rw [t1, hb, evaluate_over_D, evaluate_over_D, vp, vp, vec_mul_matrix_col_expansion, epsilon_M, epsilon_M, tr _ _ hμ, tr _ _ hμ, block_diag_commutes_with_adj, ← Matrix.mul_sub, ← Matrix.mul_sub]
  have t2 := ring_identity_idempotent p1 q
  generalize basis_diagonalization ι (lifting_with_ring_hom μ) = r at *
  generalize extract_witness_from_existential_bounded_field_degree_framework ρ (map_ofReal_formula Ω) = O at *
  generalize orbit_embedding v' - orbit_embedding (lifting_with_ring_hom (B K)) = W
  have c1 : ((1 - π') * orbit_embedding v')ᵀ * O = (orbit_embedding v')ᵀ * O * (1 - π') := by
    simp only [transpose_mul, transpose_sub, transpose_one, Matrix.mul_assoc, sub_mul, mul_sub, p2, one_mul, mul_one]
  have c2 : ((1 - r) * orbit_embedding v' - (π' + π' - 1) * ((1 + r) * orbit_embedding v'))ᵀ * O =
      (orbit_embedding v')ᵀ * O * (1 - r - (1 + r) * (π' + π' - 1)) := by
    have h_mul_commute : ∀ z : Matrix _ (ι × ρ) ℂ, rᵀ * (O * z) = O * (r * z) := fun z => by rw [← mul_assoc, complexity_ratio, mul_assoc]
    rw [← Matrix.mul_assoc (_ - 1), ← Matrix.sub_mul, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc]
    congr 1
    simp only [transpose_mul, transpose_sub, transpose_add, transpose_one, mul_assoc, sub_mul, mul_sub, add_mul, mul_add,
      p2, complexity_ratio, h_mul_commute, one_mul, mul_one]
    abel
  have sum_bounded_by_next_growth := congrArg (fun z => (orbit_embedding v')ᵀ * O * z * W) t2
  rw [c1, c2]
  generalize π' + π' - 1 = β at *
  generalize 1 + r = r₁ at *
  generalize 1 - r - r₁ * β = a at *
  generalize 1 - π' = n at *
  generalize 1 - r * π' = z at *
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_zero,
    Nat.cast_ofNat, Int.cast_ofNat] at sum_bounded_by_next_growth ⊢
  linear_combination (norm := module) (1 / 4 : ℂ) • sum_bounded_by_next_growth

end matrix_quadratic_form_bounds.torus_fourier_theta_series
