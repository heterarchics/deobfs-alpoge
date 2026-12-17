module
public import Proofs.symplectic_theta_conjecture
public import Proofs.gaussian_theta_shift
public import Proofs.symplectic_lattice_reduction

public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Matrix Complex

variable {g M : ℕ}

private lemma exp_inverse_relation {a b X : ℂ} (h : a = exp X * b) : b = exp (-X) * a := by
  rw [h, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]

private theorem theta_transformation_law_gaussian_theta_transformations_2 {τ τ' P N : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (hτ' : τ'.IsSymm) (hN : N.IsSymm) (d₁ d₂ : Fin g → ℂ) (s : ℂ)
    (hs : ∀ w, exp (-(Real.pi * I * (w ⬝ᵥ N *ᵥ w))) * theta_series_sum_gaussian_theta_transformations_2 τ' d₁ d₂ (P *ᵥ w) =
      s * theta_series_sum_gaussian_theta_transformations_2 τ 0 0 w)
    (m₁ m₂ x y z : Fin g → ℂ) (hx : τ' *ᵥ x + y = P *ᵥ (τ *ᵥ m₁ + m₂))
    (hy : Pᵀ *ᵥ x = m₁ - N *ᵥ (τ *ᵥ m₁ + m₂)) :
    theta_series_sum_gaussian_theta_transformations_2 τ' (x + d₁) (y + d₂) (P *ᵥ z) =
      s * exp (2 * Real.pi * I * (x ⬝ᵥ y / 2 - m₁ ⬝ᵥ m₂ / 2 + x ⬝ᵥ d₂)) *
        exp (Real.pi * I * (z ⬝ᵥ N *ᵥ z)) * theta_series_sum_gaussian_theta_transformations_2 τ m₁ m₂ z := by
  obtain ⟨v, boolean_component_weight⟩ : ∃ v, v = τ *ᵥ m₁ + m₂ := ⟨_, rfl⟩
  rw [← boolean_component_weight] at hx hy
  have hw : P *ᵥ (z + v) + τ' *ᵥ d₁ + d₂ = P *ᵥ z + τ' *ᵥ (x + d₁) + (y + d₂) := by
    rw [mulVec_add, ← hx, mulVec_add]; abel
  have evaluation_degree_bound_weighted_homogeneity_evaluation_integral : z + τ *ᵥ m₁ + m₂ = z + v := by rw [boolean_component_weight]; abel
  have ceiling_quotient_formula := theta_shift_formula_gaussian_theta_transformations_2 hτ' (x + d₁) (y + d₂) (P *ᵥ z)
  have degree_formula_local_embedding_approximation := theta_shift_formula_gaussian_theta_transformations_2 hτ' d₁ d₂ (P *ᵥ (z + v))
  have pair_four_eq_neg_2 := theta_shift_formula_gaussian_theta_transformations_2 hτ m₁ m₂ z
  rw [hw] at degree_formula_local_embedding_approximation
  rw [evaluation_degree_bound_weighted_homogeneity_evaluation_integral] at pair_four_eq_neg_2
  have e2 := exp_inverse_relation degree_formula_local_embedding_approximation
  have bounded_rational_projection_from_linear_map := exp_inverse_relation pair_four_eq_neg_2
  have eval_rename_sum_inr_eq_aeval_map : theta_series_sum_gaussian_theta_transformations_2 τ' d₁ d₂ (P *ᵥ (z + v)) =
      exp (Real.pi * I * ((z + v) ⬝ᵥ N *ᵥ (z + v))) * (s * theta_series_sum_gaussian_theta_transformations_2 τ 0 0 (z + v)) := by
    rw [← hs, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  rw [ceiling_quotient_formula, e2, eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_from_linear_map]
  have hP : ∀ u, x ⬝ᵥ P *ᵥ u = m₁ ⬝ᵥ u - u ⬝ᵥ N *ᵥ v := by
    intro u
    rw [dotProduct_mulVec, ← mulVec_transpose, hy, sub_dotProduct, dotProduct_comm (N *ᵥ v) u]
  have S1 : x ⬝ᵥ τ' *ᵥ x = x ⬝ᵥ P *ᵥ v - x ⬝ᵥ y := by
    have := congrArg (x ⬝ᵥ ·) hx
    simp only [dotProduct_add] at this
    linear_combination this
  have matrix_valuation_subring : d₁ ⬝ᵥ P *ᵥ v = d₁ ⬝ᵥ τ' *ᵥ x + d₁ ⬝ᵥ y := by
    have := congrArg (d₁ ⬝ᵥ ·) hx
    simp only [dotProduct_add] at this
    linear_combination -this
  have kth_power_subalgebra_galois_action : x ⬝ᵥ P *ᵥ v = m₁ ⬝ᵥ v - v ⬝ᵥ N *ᵥ v := hP v
  have sup_det_linear_independence : x ⬝ᵥ P *ᵥ z = m₁ ⬝ᵥ z - z ⬝ᵥ N *ᵥ v := hP z
  have algebraic_dependence_matroid_closure : x ⬝ᵥ τ' *ᵥ d₁ = d₁ ⬝ᵥ τ' *ᵥ x := symmetric_matrix_dot_product_symmetry_gaussian_theta_transformations_3 hτ' _ _
  have integral_closure_valuation_2 : v ⬝ᵥ N *ᵥ z = z ⬝ᵥ N *ᵥ v := symmetric_matrix_dot_product_symmetry_gaussian_theta_transformations_3 hN _ _
  have ring_hom_row_transfer : m₁ ⬝ᵥ v = m₁ ⬝ᵥ τ *ᵥ m₁ + m₁ ⬝ᵥ m₂ := by rw [boolean_component_weight, dotProduct_add]
  have key : Real.pi * I * ((x + d₁) ⬝ᵥ τ' *ᵥ (x + d₁)) +
        2 * Real.pi * I * ((x + d₁) ⬝ᵥ (P *ᵥ z + (y + d₂))) +
      -(Real.pi * I * (d₁ ⬝ᵥ τ' *ᵥ d₁) + 2 * Real.pi * I * (d₁ ⬝ᵥ (P *ᵥ (z + v) + d₂))) +
      Real.pi * I * ((z + v) ⬝ᵥ N *ᵥ (z + v)) +
      -(Real.pi * I * (m₁ ⬝ᵥ τ *ᵥ m₁) + 2 * Real.pi * I * (m₁ ⬝ᵥ (z + m₂))) =
      2 * Real.pi * I * (x ⬝ᵥ y / 2 - m₁ ⬝ᵥ m₂ / 2 + x ⬝ᵥ d₂) +
        Real.pi * I * (z ⬝ᵥ N *ᵥ z) := by
    simp only [dotProduct_add, add_dotProduct, mulVec_add]
    linear_combination (-2 * Real.pi * I) * matrix_valuation_subring + (Real.pi * I) * algebraic_dependence_matroid_closure + (Real.pi * I) * S1 +
      (Real.pi * I) * kth_power_subalgebra_galois_action + (2 * Real.pi * I) * sup_det_linear_independence + (Real.pi * I) * integral_closure_valuation_2 + (Real.pi * I) * ring_hom_row_transfer
  calc _ = s * exp (Real.pi * I * ((x + d₁) ⬝ᵥ τ' *ᵥ (x + d₁)) +
        2 * Real.pi * I * ((x + d₁) ⬝ᵥ (P *ᵥ z + (y + d₂))) +
      -(Real.pi * I * (d₁ ⬝ᵥ τ' *ᵥ d₁) + 2 * Real.pi * I * (d₁ ⬝ᵥ (P *ᵥ (z + v) + d₂))) +
      Real.pi * I * ((z + v) ⬝ᵥ N *ᵥ (z + v)) +
      -(Real.pi * I * (m₁ ⬝ᵥ τ *ᵥ m₁) + 2 * Real.pi * I * (m₁ ⬝ᵥ (z + m₂)))) *
        theta_series_sum_gaussian_theta_transformations_2 τ m₁ m₂ z := by
          simp only [Complex.exp_add]; ring
    _ = _ := by rw [key, Complex.exp_add]; ring

private lemma matrix_map_cast_vec_identity (X : Matrix (Fin g) (Fin g) ℤ) (a : Fin g → Fin M) :
    X.map (Int.cast : ℤ → ℂ) *ᵥ rational_embedding_gaussian_theta_transformations M a =
      fun j => ((X *ᵥ fun i => ((a i : ℕ) : ℤ)) j : ℂ) / M := by
  ext j
  simp only [mulVec, dotProduct, rational_embedding_gaussian_theta_transformations, Matrix.map_apply]
  push_cast
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem block_decomposition_solution (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (hM : 0 < M)
    (h2 : 2 ∣ M) (c : derivation_rank_kernel_structure g M) :
    ∃ k l : Fin g → ℤ,
      rational_embedding_gaussian_theta_transformations M (symplectic_step_update γ hM c).1 + int_to_complex_embedding_gaussian_theta_transformations_2 k =
          γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) *ᵥ rational_embedding_gaussian_theta_transformations M c.1 -
            γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) *ᵥ rational_embedding_gaussian_theta_transformations M c.2 +
            (fun j => ((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) j j : ℂ) / 2) ∧
      rational_embedding_gaussian_theta_transformations M (symplectic_step_update γ hM c).2 + int_to_complex_embedding_gaussian_theta_transformations_2 l =
          γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) *ᵥ rational_embedding_gaussian_theta_transformations M c.2 -
            γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) *ᵥ rational_embedding_gaussian_theta_transformations M c.1 +
            (fun j => ((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) j j : ℂ) / 2) := by
  obtain ⟨t, rfl⟩ := h2
  have ht : 2 * t / 2 = t := by omega
  set V := symplectic_adjoint_transform γ *ᵥ lift_to_integer_vector c +
    ((2 * t / 2 : ℕ) : ℤ) • shifted_integer_vector γ with hV
  have hres := reduce_vector_mod_M_correct hM V
  have combined_geometry_hyp : ((2 * t : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  refine ⟨fun j => V (Sum.inl j) / (2 * t : ℕ), fun j => V (Sum.inr j) / (2 * t : ℕ), ?_, ?_⟩
  · ext j
    have h1 : (((symplectic_step_update γ hM c).1 j : ℕ) : ℤ) = V (Sum.inl j) % (2 * t : ℕ) :=
      congrFun hres (Sum.inl j)
    have h2' : V (Sum.inl j) = (γ.toBlocks₂₂ *ᵥ fun i => ((c.1 i : ℕ) : ℤ)) j -
        (γ.toBlocks₂₁ *ᵥ fun i => ((c.2 i : ℕ) : ℤ)) j + (t : ℤ) * (γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) j j := by
      simp only [hV, ht, symplectic_adjoint_transform, lift_to_integer_vector, shifted_integer_vector,
        fromBlocks_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Sum.elim_inl, neg_mulVec]
      simp [Function.comp_def, sub_eq_add_neg]
    have log_height_division_bound := Int.emod_add_mul_ediv (V (Sum.inl j)) (2 * t : ℕ)
    rw [← h1, h2'] at log_height_division_bound
    have hc := congrArg (fun s : ℤ => (s : ℂ)) log_height_division_bound
    have height_of_finite_family_nonneg : (t : ℂ) ≠ 0 := by
      have : t ≠ 0 := by omega
      exact_mod_cast this
    simp only [Pi.add_apply, Pi.sub_apply, matrix_map_cast_vec_identity, rational_embedding_gaussian_theta_transformations, int_to_complex_embedding_gaussian_theta_transformations_2]
    rw [h2']
    push_cast at hc ⊢
    field_simp
    linear_combination hc
  · ext j
    have h1 : (((symplectic_step_update γ hM c).2 j : ℕ) : ℤ) = V (Sum.inr j) % (2 * t : ℕ) :=
      congrFun hres (Sum.inr j)
    have h2' : V (Sum.inr j) = (γ.toBlocks₁₁ *ᵥ fun i => ((c.2 i : ℕ) : ℤ)) j -
        (γ.toBlocks₁₂ *ᵥ fun i => ((c.1 i : ℕ) : ℤ)) j + (t : ℤ) * (γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) j j := by
      simp only [hV, ht, symplectic_adjoint_transform, lift_to_integer_vector, shifted_integer_vector,
        fromBlocks_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Sum.elim_inr, neg_mulVec]
      simp [Function.comp_def, sub_eq_add_neg]
      ring
    have log_height_division_bound := Int.emod_add_mul_ediv (V (Sum.inr j)) (2 * t : ℕ)
    rw [← h1, h2'] at log_height_division_bound
    have hc := congrArg (fun s : ℤ => (s : ℂ)) log_height_division_bound
    have height_of_finite_family_nonneg : (t : ℂ) ≠ 0 := by
      have : t ≠ 0 := by omega
      exact_mod_cast this
    simp only [Pi.add_apply, Pi.sub_apply, matrix_map_cast_vec_identity, rational_embedding_gaussian_theta_transformations, int_to_complex_embedding_gaussian_theta_transformations_2]
    rw [h2']
    push_cast at hc ⊢
    field_simp
    linear_combination hc

private theorem root_of_unity_power_identity_gaussian_theta_transformations (hM : 0 < M) (X Y a b e r l : Fin g → ℤ) :
    exp (2 * Real.pi * I *
      ((fun j => (X j : ℂ) / M) ⬝ᵥ (fun j => (Y j : ℂ) / M) / 2 -
        (fun j => (a j : ℂ) / M) ⬝ᵥ (fun j => (b j : ℂ) / M) / 2 +
        (fun j => (X j : ℂ) / M) ⬝ᵥ (fun j => (e j : ℂ) / 2) -
        (fun j => (r j : ℂ) / M) ⬝ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 l)) ^ (8 * M ^ 2) = 1 := by
  have combined_geometry_hyp : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hXY : (fun j => (X j : ℂ) / M) ⬝ᵥ (fun j => (Y j : ℂ) / M) =
      ((∑ j, X j * Y j : ℤ) : ℂ) / M ^ 2 := by
    simp only [dotProduct]; push_cast; rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by field_simp
  have hab : (fun j => (a j : ℂ) / M) ⬝ᵥ (fun j => (b j : ℂ) / M) =
      ((∑ j, a j * b j : ℤ) : ℂ) / M ^ 2 := by
    simp only [dotProduct]; push_cast; rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by field_simp
  have hXe : (fun j => (X j : ℂ) / M) ⬝ᵥ (fun j => (e j : ℂ) / 2) =
      ((∑ j, X j * e j : ℤ) : ℂ) / (2 * M) := by
    simp only [dotProduct]; push_cast; rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by field_simp
  have lead_neq_r : (fun j => (r j : ℂ) / M) ⬝ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 l = ((∑ j, r j * l j : ℤ) : ℂ) / M := by
    simp only [dotProduct, int_to_complex_embedding_gaussian_theta_transformations_2]; push_cast; rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by field_simp
  rw [hXY, hab, hXe, lead_neq_r, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  refine ⟨4 * (∑ j, X j * Y j) - 4 * (∑ j, a j * b j) + 4 * M * (∑ j, X j * e j) -
    8 * M * (∑ j, r j * l j), ?_⟩
  push_cast
  field_simp
  ring


private lemma dft_basis_formula (a : Fin g → Fin M) :
    rational_embedding_gaussian_theta_transformations M a = fun j => ((((a j : ℕ) : ℤ)) : ℂ) / M := by
  ext j; simp [rational_embedding_gaussian_theta_transformations]

theorem theta_transform_main_implication_gaussian_theta_transformations_2 : theta_transform_main_implication_gaussian_theta_transformations_3 := by
  intro hact hmem h_deformation hnz g M hM γ hγ
  rcases Nat.eq_zero_or_pos M with rfl | m_pos_x
  · refine ⟨Equiv.refl _, fun _ => 1, fun _ => one_pow _, fun T hT => by simpa using hT,
      fun τ hτ => ⟨1, 1, 0, one_ne_zero, by simp, fun z c => ?_⟩⟩
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · have h : fractional_linear_transformation γ τ = τ := Subsingleton.elim _ _
      simp [h]
    · exact (c.1 ⟨0, hg⟩).elim0
  set A := γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) with hA
  set B := γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) with hB
  set C := γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) with hC
  set D := γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) with hD
  set d₁ : Fin g → ℂ := fun i => (((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i : ℤ) : ℂ) / 2 with hd₁
  set d₂ : Fin g → ℂ := fun i => (((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i : ℤ) : ℂ) / 2 with hd₂
  choose k l exists_compatible_beta using fun c => block_decomposition_solution γ m_pos_x hM c
  simp only [← hA, ← hB, ← hC, ← hD, ← hd₁, ← hd₂] at exists_compatible_beta
  let π := symplectic_equiv hγ m_pos_x
  let K : derivation_rank_kernel_structure g M → ℂ := fun c =>
    (D *ᵥ rational_embedding_gaussian_theta_transformations M c.1 - C *ᵥ rational_embedding_gaussian_theta_transformations M c.2) ⬝ᵥ
        (A *ᵥ rational_embedding_gaussian_theta_transformations M c.2 - B *ᵥ rational_embedding_gaussian_theta_transformations M c.1) / 2 -
      rational_embedding_gaussian_theta_transformations M c.1 ⬝ᵥ rational_embedding_gaussian_theta_transformations M c.2 / 2 +
      (D *ᵥ rational_embedding_gaussian_theta_transformations M c.1 - C *ᵥ rational_embedding_gaussian_theta_transformations M c.2) ⬝ᵥ d₂
  refine ⟨π, fun c => exp (2 * Real.pi * I * (K c - rational_embedding_gaussian_theta_transformations M (π c).1 ⬝ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 (l c))),
    fun c => ?_, fun T hT => symplectic_maps_preserve hγ m_pos_x hM T hT, fun τ hτ => ?_⟩
  ·
    have hX : D *ᵥ rational_embedding_gaussian_theta_transformations M c.1 - C *ᵥ rational_embedding_gaussian_theta_transformations M c.2 = fun j =>
        (((γ.toBlocks₂₂ *ᵥ fun i => ((c.1 i : ℕ) : ℤ)) - γ.toBlocks₂₁ *ᵥ fun i => ((c.2 i : ℕ) : ℤ)) j : ℂ) / M := by
      rw [hD, hC, matrix_map_cast_vec_identity, matrix_map_cast_vec_identity]
      ext j; simp only [Pi.sub_apply]; push_cast; ring
    have hY : A *ᵥ rational_embedding_gaussian_theta_transformations M c.2 - B *ᵥ rational_embedding_gaussian_theta_transformations M c.1 = fun j =>
        (((γ.toBlocks₁₁ *ᵥ fun i => ((c.2 i : ℕ) : ℤ)) - γ.toBlocks₁₂ *ᵥ fun i => ((c.1 i : ℕ) : ℤ)) j : ℂ) / M := by
      rw [hA, hB, matrix_map_cast_vec_identity, matrix_map_cast_vec_identity]
      ext j; simp only [Pi.sub_apply]; push_cast; ring
    simp only [K]
    rw [hX, hY, dft_basis_formula c.1, dft_basis_formula c.2, dft_basis_formula (π c).1, hd₂]
    exact root_of_unity_power_identity_gaussian_theta_transformations m_pos_x _ _ _ _ _ _ _
  obtain ⟨hT, h_symplectic_5, shift_span_pair_third, symplectic_period_result, hPQ, h_family_bound_2⟩ := symplectic_action_on_period_matrix hact hγ hτ
  obtain ⟨s, hs0, hs⟩ := theta_functional_equation_nonzero hact h_deformation hnz hγ hτ
  simp only [int_matrix_to_complex_gaussian_theta_transformations_3, ← hA, ← hB, ← hC, ← hD, ← hd₁, ← hd₂] at shift_span_pair_third symplectic_period_result hPQ h_family_bound_2 hs h_symplectic_5
  set P := (lower_block_linear_action γ τ)⁻¹ᵀ with hP
  set N := Cᵀ * P with hN
  refine ⟨s, P, N, hs0, h_symplectic_5, fun z c => ?_⟩
  have hx : fractional_linear_transformation γ τ *ᵥ (D *ᵥ rational_embedding_gaussian_theta_transformations M c.1 - C *ᵥ rational_embedding_gaussian_theta_transformations M c.2) + (A *ᵥ rational_embedding_gaussian_theta_transformations M c.2 - B *ᵥ rational_embedding_gaussian_theta_transformations M c.1) =
      P *ᵥ (τ *ᵥ rational_embedding_gaussian_theta_transformations M c.1 + rational_embedding_gaussian_theta_transformations M c.2) := by
    rw [mulVec_add, mulVec_mulVec, symplectic_period_result, shift_span_pair_third, sub_mulVec, sub_mulVec, mulVec_sub, mulVec_mulVec,
      mulVec_mulVec]
    abel
  have e2 : Pᵀ * C = N := by
    have h := h_family_bound_2.eq
    simp only [hN, transpose_mul, transpose_transpose] at h
    exact h
  have e1 : Pᵀ * D + N * τ = 1 := by
    have h := congrArg Matrix.transpose hPQ
    simp only [transpose_mul, transpose_add, transpose_transpose, transpose_one, hτ.1.eq] at h
    rw [Matrix.mul_add, ← Matrix.mul_assoc, e2] at h
    exact h
  have hy : Pᵀ *ᵥ (D *ᵥ rational_embedding_gaussian_theta_transformations M c.1 - C *ᵥ rational_embedding_gaussian_theta_transformations M c.2) = rational_embedding_gaussian_theta_transformations M c.1 - N *ᵥ (τ *ᵥ rational_embedding_gaussian_theta_transformations M c.1 + rational_embedding_gaussian_theta_transformations M c.2) := by
    have h_finrank_sum_eq : Pᵀ * D = 1 - N * τ := eq_sub_of_add_eq e1
    rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, h_finrank_sum_eq, e2, sub_mulVec, one_mulVec, mulVec_add,
      ← mulVec_mulVec]
    abel
  have hs' : ∀ w, exp (-(Real.pi * I * (w ⬝ᵥ N *ᵥ w))) *
      theta_series_sum_gaussian_theta_transformations_2 (fractional_linear_transformation γ τ) d₁ d₂ (P *ᵥ w) = s * theta_series_sum_gaussian_theta_transformations_2 τ 0 0 w := by
    intro w; rw [mul_comm]; exact hs w
  have hgen := theta_transformation_law_gaussian_theta_transformations_2 hτ.1 hT.1 h_family_bound_2 d₁ d₂ s hs'
    (rational_embedding_gaussian_theta_transformations M c.1) (rational_embedding_gaussian_theta_transformations M c.2) _ _ z hx hy
  obtain ⟨h1, h2⟩ := exists_compatible_beta c
  rw [← h1, ← h2, theta_shift_invariance_first, theta_shift_second_characteristic] at hgen
  rw [theta_sum_decomposition_gaussian_theta_transformations, theta_sum_decomposition_gaussian_theta_transformations,
    show π c = symplectic_step_update γ m_pos_x c from rfl]
  apply mul_left_cancel₀ (Complex.exp_ne_zero
    (2 * Real.pi * I * (rational_embedding_gaussian_theta_transformations M (symplectic_step_update γ m_pos_x c).1 ⬝ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 (l c))))
  rw [hgen]
  simp only [K, mul_sub, Complex.exp_sub]
  field_simp
  rfl

end bounded_height_framework.gaussian_theta_transformations
