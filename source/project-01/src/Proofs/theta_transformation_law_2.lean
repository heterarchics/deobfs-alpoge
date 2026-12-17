module

public import Proofs.theta_modular_convergence
import Proofs.gaussian_theta_shift
import Proofs.symplectic_block_relations
import Proofs.torus_projection_lift
import Proofs.quadratic_form_bounds_4
import Proofs.gaussian_theta_summability_4
import Proofs.schur_complement_transform

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

private lemma matrix_vec_dot_transpose_swap (Z : Matrix (Fin g) (Fin g) ℤ) (x y : Fin g → ℤ) :
    (Z *ᵥ x) ⬝ᵥ y = x ⬝ᵥ Zᵀ *ᵥ y := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]

private lemma symplectic_block_transpose_relations {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {t : ℤ} (ht : t ≠ 0) {α β κ δ : Matrix (Fin g) (Fin g) ℤ}
    (hA : γ.toBlocks₁₁ = 1 + (2 * t) • α) (hB : γ.toBlocks₁₂ = (2 * t) • β)
    (hC : γ.toBlocks₂₁ = (2 * t) • κ) (hD : γ.toBlocks₂₂ = 1 + (2 * t) • δ) :
    βᵀ = β + (2 : ℤ) • (t • (β * αᵀ - α * βᵀ)) ∧ κᵀ = κ + (2 : ℤ) • (t • (κ * δᵀ - δ * κᵀ)) ∧
      δᵀ = α + (2 : ℤ) • (-α - t • (α * δᵀ - β * κᵀ)) := by
  obtain ⟨-, -, -, hAB, hCD, hAD⟩ :=
    symplectic_block_identities_gaussian_theta_transformations_3 (symplectic_from_blocks hγ)
  rw [hA, hB] at hAB
  rw [hC, hD] at hCD
  rw [hA, hB, hC, hD] at hAD
  simp only [transpose_add, transpose_one, transpose_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul] at hAB hCD hAD
  have h2t : (2 * t : ℤ) ≠ 0 := by positivity
  refine ⟨smul_right_injective _ h2t ?_, smul_right_injective _ h2t ?_,
    smul_right_injective _ h2t ?_⟩
  · linear_combination (norm := module) hAB
  · linear_combination (norm := module) -hCD
  · linear_combination (norm := module) hAD

private def auxiliary_quadratic_form (α β κ δ : Matrix (Fin g) (Fin g) ℤ) (N M : ℤ) (a b : Fin g → ℤ) : ℤ :=
  (N • (δ *ᵥ a - κ *ᵥ b)) ⬝ᵥ b - a ⬝ᵥ (N • (α *ᵥ b - β *ᵥ a)) +
    M * ((N • (δ *ᵥ a - κ *ᵥ b)) ⬝ᵥ (N • (α *ᵥ b - β *ᵥ a)))

private lemma divisibility_of_quadratic_form_shift {α β κ δ X₁ X₂ X₃ : Matrix (Fin g) (Fin g) ℤ}
    (h₁ : βᵀ = β + (2 : ℤ) • X₁) (h₂ : κᵀ = κ + (2 : ℤ) • X₂) (h₃ : δᵀ = α + (2 : ℤ) • X₃) (N t : ℤ)
    (a b u v : Fin g → ℤ) :
    2 * (N * (2 * t)) ∣ auxiliary_quadratic_form α β κ δ N (N * (2 * t)) (a + (2 * t) • u) (b + (2 * t) • v) -
      auxiliary_quadratic_form α β κ δ N (N * (2 * t)) a b := by
  have ideal_dimension_formula : (δ *ᵥ u) ⬝ᵥ b = u ⬝ᵥ α *ᵥ b + 2 * (u ⬝ᵥ X₃ *ᵥ b) := by
    rw [matrix_vec_dot_transpose_swap, h₃, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
  have G2 : (δ *ᵥ a) ⬝ᵥ v = a ⬝ᵥ α *ᵥ v + 2 * (a ⬝ᵥ X₃ *ᵥ v) := by
    rw [matrix_vec_dot_transpose_swap, h₃, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
  have field_torsion_bound : (κ *ᵥ v) ⬝ᵥ b = b ⬝ᵥ κ *ᵥ v := dotProduct_comm _ _
  have form_preservation_diophantine : (κ *ᵥ b) ⬝ᵥ v = b ⬝ᵥ κ *ᵥ v + 2 * (b ⬝ᵥ X₂ *ᵥ v) := by
    rw [matrix_vec_dot_transpose_swap, h₂, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
  have dvr_uniformizer_order : a ⬝ᵥ β *ᵥ u = u ⬝ᵥ β *ᵥ a + 2 * (u ⬝ᵥ X₁ *ᵥ a) := by
    rw [dotProduct_comm, matrix_vec_dot_transpose_swap, h₁, add_mulVec, smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
  refine ⟨(u ⬝ᵥ X₃ *ᵥ b + a ⬝ᵥ X₃ *ᵥ v - b ⬝ᵥ κ *ᵥ v - b ⬝ᵥ X₂ *ᵥ v + u ⬝ᵥ β *ᵥ a +
      u ⬝ᵥ X₁ *ᵥ a) +
    t * ((δ *ᵥ u) ⬝ᵥ v - (κ *ᵥ v) ⬝ᵥ v - u ⬝ᵥ α *ᵥ v + u ⬝ᵥ β *ᵥ u) +
    N * N * t * ((δ *ᵥ u - κ *ᵥ v) ⬝ᵥ (α *ᵥ b - β *ᵥ a) + (δ *ᵥ a - κ *ᵥ b) ⬝ᵥ (α *ᵥ v - β *ᵥ u)) +
    N * N * t * (2 * t) * ((δ *ᵥ u - κ *ᵥ v) ⬝ᵥ (α *ᵥ v - β *ᵥ u)), ?_⟩
  simp only [auxiliary_quadratic_form, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
    dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_sub,
    smul_add]
  linear_combination (N * (2 * t)) * (ideal_dimension_formula + G2 - field_torsion_bound - form_preservation_diophantine + dvr_uniformizer_order)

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
  obtain ⟨v, ratio_le_sum_cross⟩ : ∃ v, v = τ *ᵥ m₁ + m₂ := ⟨_, rfl⟩
  rw [← ratio_le_sum_cross] at hx hy
  have hw : P *ᵥ (z + v) + τ' *ᵥ d₁ + d₂ = P *ᵥ z + τ' *ᵥ (x + d₁) + (y + d₂) := by
    rw [mulVec_add, ← hx, mulVec_add]; abel
  have evaluation_degree_bound_weighted_homogeneity_evaluation_integral : z + τ *ᵥ m₁ + m₂ = z + v := by rw [ratio_le_sum_cross]; abel
  have nat_index_eq := theta_shift_formula_gaussian_theta_transformations_2 hτ' (x + d₁) (y + d₂) (P *ᵥ z)
  have pair_two_eq_add := theta_shift_formula_gaussian_theta_transformations_2 hτ' d₁ d₂ (P *ᵥ (z + v))
  have pair_four_eq_neg := theta_shift_formula_gaussian_theta_transformations_2 hτ m₁ m₂ z
  rw [hw] at pair_two_eq_add
  rw [evaluation_degree_bound_weighted_homogeneity_evaluation_integral] at pair_four_eq_neg
  have e2 := exp_inverse_relation pair_two_eq_add
  have bounded_rational_projection_from_linear_map := exp_inverse_relation pair_four_eq_neg
  have phi_preserves_sum_condition : theta_series_sum_gaussian_theta_transformations_2 τ' d₁ d₂ (P *ᵥ (z + v)) =
      exp (Real.pi * I * ((z + v) ⬝ᵥ N *ᵥ (z + v))) * (s * theta_series_sum_gaussian_theta_transformations_2 τ 0 0 (z + v)) := by
    rw [← hs, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  rw [nat_index_eq, e2, phi_preserves_sum_condition, bounded_rational_projection_from_linear_map]
  have hP : ∀ u, x ⬝ᵥ P *ᵥ u = m₁ ⬝ᵥ u - u ⬝ᵥ N *ᵥ v := by
    intro u
    rw [dotProduct_mulVec, ← mulVec_transpose, hy, sub_dotProduct, dotProduct_comm (N *ᵥ v) u]
  have S1 : x ⬝ᵥ τ' *ᵥ x = x ⬝ᵥ P *ᵥ v - x ⬝ᵥ y := by
    have := congrArg (x ⬝ᵥ ·) hx
    simp only [dotProduct_add] at this
    linear_combination this
  have finite_orbit_finiteness : d₁ ⬝ᵥ P *ᵥ v = d₁ ⬝ᵥ τ' *ᵥ x + d₁ ⬝ᵥ y := by
    have := congrArg (d₁ ⬝ᵥ ·) hx
    simp only [dotProduct_add] at this
    linear_combination -this
  have kth_power_subalgebra_galois_action : x ⬝ᵥ P *ᵥ v = m₁ ⬝ᵥ v - v ⬝ᵥ N *ᵥ v := hP v
  have monotone_and_tensor : x ⬝ᵥ P *ᵥ z = m₁ ⬝ᵥ z - z ⬝ᵥ N *ᵥ v := hP z
  have root_counting_bound : x ⬝ᵥ τ' *ᵥ d₁ = d₁ ⬝ᵥ τ' *ᵥ x := symmetric_matrix_dot_product_symmetry_gaussian_theta_transformations_3 hτ' _ _
  have pair_data_approximation_germ_main : v ⬝ᵥ N *ᵥ z = z ⬝ᵥ N *ᵥ v := symmetric_matrix_dot_product_symmetry_gaussian_theta_transformations_3 hN _ _
  have ring_hom_row_transfer : m₁ ⬝ᵥ v = m₁ ⬝ᵥ τ *ᵥ m₁ + m₁ ⬝ᵥ m₂ := by rw [ratio_le_sum_cross, dotProduct_add]
  have key : Real.pi * I * ((x + d₁) ⬝ᵥ τ' *ᵥ (x + d₁)) +
        2 * Real.pi * I * ((x + d₁) ⬝ᵥ (P *ᵥ z + (y + d₂))) +
      -(Real.pi * I * (d₁ ⬝ᵥ τ' *ᵥ d₁) + 2 * Real.pi * I * (d₁ ⬝ᵥ (P *ᵥ (z + v) + d₂))) +
      Real.pi * I * ((z + v) ⬝ᵥ N *ᵥ (z + v)) +
      -(Real.pi * I * (m₁ ⬝ᵥ τ *ᵥ m₁) + 2 * Real.pi * I * (m₁ ⬝ᵥ (z + m₂))) =
      2 * Real.pi * I * (x ⬝ᵥ y / 2 - m₁ ⬝ᵥ m₂ / 2 + x ⬝ᵥ d₂) +
        Real.pi * I * (z ⬝ᵥ N *ᵥ z) := by
    simp only [dotProduct_add, add_dotProduct, mulVec_add]
    linear_combination (-2 * Real.pi * I) * finite_orbit_finiteness + (Real.pi * I) * root_counting_bound + (Real.pi * I) * S1 +
      (Real.pi * I) * kth_power_subalgebra_galois_action + (2 * Real.pi * I) * monotone_and_tensor + (Real.pi * I) * pair_data_approximation_germ_main + (Real.pi * I) * ring_hom_row_transfer
  calc _ = s * exp (Real.pi * I * ((x + d₁) ⬝ᵥ τ' *ᵥ (x + d₁)) +
        2 * Real.pi * I * ((x + d₁) ⬝ᵥ (P *ᵥ z + (y + d₂))) +
      -(Real.pi * I * (d₁ ⬝ᵥ τ' *ᵥ d₁) + 2 * Real.pi * I * (d₁ ⬝ᵥ (P *ᵥ (z + v) + d₂))) +
      Real.pi * I * ((z + v) ⬝ᵥ N *ᵥ (z + v)) +
      -(Real.pi * I * (m₁ ⬝ᵥ τ *ᵥ m₁) + 2 * Real.pi * I * (m₁ ⬝ᵥ (z + m₂)))) *
        theta_series_sum_gaussian_theta_transformations_2 τ m₁ m₂ z := by
          simp only [Complex.exp_add]; ring
    _ = _ := by rw [key, Complex.exp_add]; ring

private lemma matrix_map_cast_vec_identity {M : ℕ} (X : Matrix (Fin g) (Fin g) ℤ)
    (a : Fin g → Fin M) :
    X.map (Int.cast : ℤ → ℂ) *ᵥ rational_embedding_gaussian_theta_transformations M a =
      fun j => ((X *ᵥ fun i => ((a i : ℕ) : ℤ)) j : ℂ) / M := by
  ext j
  simp only [mulVec, dotProduct, rational_embedding_gaussian_theta_transformations, Matrix.map_apply]
  push_cast
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma map_add_gaussian_theta_transformations (u v : Fin g → ℤ) : int_to_complex_embedding_gaussian_theta_transformations_2 (u + v) = int_to_complex_embedding_gaussian_theta_transformations_2 u + int_to_complex_embedding_gaussian_theta_transformations_2 v := by
  ext j; simp [int_to_complex_embedding_gaussian_theta_transformations_2]

private lemma dot_product_cast_commutes (u v : Fin g → ℤ) :
    ((u ⬝ᵥ v : ℤ) : ℂ) = int_to_complex_embedding_gaussian_theta_transformations_2 u ⬝ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 v := by
  simp [dotProduct, int_to_complex_embedding_gaussian_theta_transformations_2]

private lemma normalized_vector_identity {M : ℕ} (a : Fin g → Fin M) :
    rational_embedding_gaussian_theta_transformations M a = (M : ℂ)⁻¹ • int_to_complex_embedding_gaussian_theta_transformations_2 (fun j => ((a j : ℕ) : ℤ)) := by
  ext j; simp [rational_embedding_gaussian_theta_transformations, int_to_complex_embedding_gaussian_theta_transformations_2, div_eq_inv_mul]

private lemma dot_product_expansion_identity {M : ℕ} (hM : 0 < M) (a b p q e : Fin g → ℤ) :
    ((M : ℂ)⁻¹ • int_to_complex_embedding_gaussian_theta_transformations_2 a + int_to_complex_embedding_gaussian_theta_transformations_2 p) ⬝ᵥ ((M : ℂ)⁻¹ • int_to_complex_embedding_gaussian_theta_transformations_2 b + int_to_complex_embedding_gaussian_theta_transformations_2 q) / 2 -
        ((M : ℂ)⁻¹ • int_to_complex_embedding_gaussian_theta_transformations_2 a) ⬝ᵥ ((M : ℂ)⁻¹ • int_to_complex_embedding_gaussian_theta_transformations_2 b) / 2 +
        ((M : ℂ)⁻¹ • int_to_complex_embedding_gaussian_theta_transformations_2 a + int_to_complex_embedding_gaussian_theta_transformations_2 p) ⬝ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 e =
      ((M : ℂ)⁻¹ • int_to_complex_embedding_gaussian_theta_transformations_2 a) ⬝ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 (q + e) +
        ((p ⬝ᵥ b - a ⬝ᵥ q + (M : ℤ) * (p ⬝ᵥ q) : ℤ) : ℂ) / (2 * M) + ((p ⬝ᵥ e : ℤ) : ℂ) := by
  have combined_geometry_hyp : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  simp only [map_add_gaussian_theta_transformations, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, dot_product_cast_commutes]
  field_simp
  ring

private theorem theta_transformation_existence_gaussian_theta_transformations (g N : ℕ) (hN : 2 ≤ N) :
    ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M → N ∣ M →
      ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
        congruent_identity_mod_n (M * N) γ → ∃ ε : derivation_rank_kernel_structure g M → ℂ, (∀ c, ε c ≠ 0) ∧
          (∀ c c', congruent_mod_M_over_N M N c c' → ε c = ε c') ∧
          ∀ τ, symmetric_positive_definite_complex_matrix τ → ∃ s : ℂ, s ≠ 0 ∧ ∀ z c,
            theta_series_with_shift_gaussian_theta_transformations_3 M (numerator_block γ τ) ((lower_block_linear_action γ τ)⁻¹ᵀ *ᵥ z) c =
              s * exp (Real.pi * I * (z ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ *
                (lower_block_linear_action γ τ)⁻¹ᵀ) *ᵥ z)) * ε c * theta_series_with_shift_gaussian_theta_transformations_3 M τ z c := by
  refine ⟨2 * N, by omega, fun M hM hKM _ γ hγ hcong => ?_⟩
  obtain ⟨t, m_eq_n_mul_two_t⟩ : ∃ t : ℕ, M = N * (2 * t) := by
    obtain ⟨k, hk⟩ := hKM
    exact ⟨k, by rw [hk]; ring⟩
  have ht : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · rw [h] at m_eq_n_mul_two_t; omega
    · exact h
  have h_m_eq_n : (M : ℤ) = N * (2 * t) := by rw [m_eq_n_mul_two_t]; push_cast; ring
  set r : ℤ := N * N * t with hr
  have hr0 : r ≠ 0 := by positivity
  have hT : ((M * N : ℕ) : ℤ) = 2 * r := by push_cast; rw [h_m_eq_n, hr]; ring
  have hc : ∀ i j, ∃ k : ℤ, (γ - 1) i j = 2 * r * k := fun i j => by
    obtain ⟨k, hk⟩ := hcong i j
    exact ⟨k, by rw [hk, hT]⟩
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ,
      ∀ i j, (γ - 1) i j = 2 * r * Γ i j :=
    ⟨fun i j => (hc i j).choose, fun i j => (hc i j).choose_spec⟩
  set α := Γ.toBlocks₁₁ with hα
  set β := Γ.toBlocks₁₂ with hβ
  set κ := Γ.toBlocks₂₁ with hκ
  set δ := Γ.toBlocks₂₂ with hδ
  have hA₁ : γ.toBlocks₁₁ = 1 + (2 * r) • α := by
    ext i j
    have := hΓ (Sum.inl i) (Sum.inl j)
    simp only [Matrix.sub_apply, Matrix.one_apply, Sum.inl.injEq] at this
    simp only [hα, toBlocks₁₁, of_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul]
    linear_combination this
  have hB₁ : γ.toBlocks₁₂ = (2 * r) • β := by
    ext i j
    have := hΓ (Sum.inl i) (Sum.inr j)
    simp only [Matrix.sub_apply, Matrix.one_apply, reduceCtorEq, ↓reduceIte, sub_zero] at this
    simp only [hβ, toBlocks₁₂, of_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination this
  have hC₁ : γ.toBlocks₂₁ = (2 * r) • κ := by
    ext i j
    have := hΓ (Sum.inr i) (Sum.inl j)
    simp only [Matrix.sub_apply, Matrix.one_apply, reduceCtorEq, ↓reduceIte, sub_zero] at this
    simp only [hκ, toBlocks₂₁, of_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination this
  have obtain_extra : γ.toBlocks₂₂ = 1 + (2 * r) • δ := by
    ext i j
    have := hΓ (Sum.inr i) (Sum.inr j)
    simp only [Matrix.sub_apply, Matrix.one_apply, Sum.inr.injEq] at this
    simp only [hδ, toBlocks₂₂, of_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul]
    linear_combination this
  obtain ⟨h₁, h₂, h₃⟩ := symplectic_block_transpose_relations hγ hr0 hA₁ hB₁ hC₁ obtain_extra
  obtain ⟨W, hW⟩ : ∃ W : derivation_rank_kernel_structure g M → ℤ, ∀ c, W c = auxiliary_quadratic_form α β κ δ N M
      (fun j => ((c.1 j : ℕ) : ℤ)) (fun j => ((c.2 j : ℕ) : ℤ)) := ⟨_, fun _ => rfl⟩
  have combined_geometry_hyp : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  refine ⟨fun c => exp (2 * Real.pi * I * ((W c : ℂ) / (2 * M))),
    fun _ => Complex.exp_ne_zero _, fun c c' hcc => ?_,
    fun τ hτ => ?_⟩
  ·
    have hMN : ((M / N : ℕ) : ℤ) = 2 * t := by
      rw [m_eq_n_mul_two_t, Nat.mul_div_cancel_left _ (by omega)]; push_cast; ring
    choose u hu using fun j => (hcc j).1
    choose v ratio_le_sum_cross using fun j => (hcc j).2
    have ha : (fun j => ((c.1 j : ℕ) : ℤ)) = (fun j => ((c'.1 j : ℕ) : ℤ)) + (2 * (t : ℤ)) • u := by
      ext j; have := hu j; rw [hMN] at this
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination this
    have hb : (fun j => ((c.2 j : ℕ) : ℤ)) = (fun j => ((c'.2 j : ℕ) : ℤ)) + (2 * (t : ℤ)) • v := by
      ext j; have := ratio_le_sum_cross j; rw [hMN] at this
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination this
    obtain ⟨k, hk⟩ := divisibility_of_quadratic_form_shift h₁ h₂ h₃ N t (fun j => ((c'.1 j : ℕ) : ℤ))
      (fun j => ((c'.2 j : ℕ) : ℤ)) u v
    have monic_mapped : W c = W c' + 2 * M * k := by
      rw [hW, hW, ha, hb, h_m_eq_n]; linear_combination hk
    have from_membership : exp (2 * Real.pi * I * (k : ℂ)) = 1 := by
      rw [Complex.exp_eq_one_iff]; exact ⟨k, by ring⟩
    have hsplit : 2 * Real.pi * I * (((W c' + 2 * M * k : ℤ) : ℂ) / (2 * M)) =
        2 * Real.pi * I * ((W c' : ℂ) / (2 * M)) + 2 * Real.pi * I * (k : ℂ) := by
      push_cast
      field_simp
    simp only
    rw [monic_mapped, hsplit, Complex.exp_add, from_membership, mul_one]
  have hact := symplectic_action_well_definedness_instance
  set scalar_multiples_set := γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) with h_chart_def
  set centralizer_extension := γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) with hBc
  set integral_valuation_lift := γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) with h_divisibility_4
  set Dc := γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) with hdc_2
  set d₁ : Fin g → ℂ := fun i => (((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i : ℤ) : ℂ) / 2 with hd₁
  set d₂ : Fin g → ℂ := fun i => (((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i : ℤ) : ℂ) / 2 with hd₂
  obtain ⟨hTs, h_symplectic_6, shift_span_pair_third, symplectic_period_result, hPQ, h_family_bound_2⟩ := symplectic_action_on_period_matrix hact hγ hτ
  obtain ⟨s, hs0, hs⟩ := theta_functional_equation_nonzero hact theta_span_submodule_main
    nonvanishing_of_period_matrix_gaussian_theta_transformations_3 hγ hτ
  simp only [int_matrix_to_complex_gaussian_theta_transformations_3, ← h_chart_def, ← hBc, ← h_divisibility_4, ← hdc_2, ← hd₁, ← hd₂] at shift_span_pair_third symplectic_period_result hPQ h_family_bound_2 hs h_symplectic_6
  set P := (lower_block_linear_action γ τ)⁻¹ᵀ with hP
  set dimension_parameters := integral_valuation_liftᵀ * P with mem_adjoin_inverse_eval
  refine ⟨s, hs0, fun z c => ?_⟩
  set a : Fin g → ℤ := fun j => ((c.1 j : ℕ) : ℤ) with ha
  set b : Fin g → ℤ := fun j => ((c.2 j : ℕ) : ℤ) with hb
  set option_elim_selector : Fin g → ℤ := (N : ℤ) • (δ *ᵥ a - κ *ᵥ b) with h_selector_def
  set q_separates_w_and : Fin g → ℤ := (N : ℤ) • (α *ᵥ b - β *ᵥ a) with hqv
  set e₁ : Fin g → ℤ := fun i => r * (κ * γ.toBlocks₂₂ᵀ) i i with he₁
  set e₂ : Fin g → ℤ := fun i => r * (γ.toBlocks₁₁ * βᵀ) i i with he₂
  have d1_eq_embedding : d₁ = int_to_complex_embedding_gaussian_theta_transformations_2 e₁ := by
    ext i
    simp only [hd₁, he₁, int_to_complex_embedding_gaussian_theta_transformations_2]
    rw [hC₁, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  have h_d2_eq_embedding : d₂ = int_to_complex_embedding_gaussian_theta_transformations_2 e₂ := by
    ext i
    simp only [hd₂, he₂, int_to_complex_embedding_gaussian_theta_transformations_2]
    rw [hB₁, transpose_smul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  have theta_diff_eq : Dc *ᵥ rational_embedding_gaussian_theta_transformations M c.1 - integral_valuation_lift *ᵥ rational_embedding_gaussian_theta_transformations M c.2 =
      rational_embedding_gaussian_theta_transformations M c.1 + int_to_complex_embedding_gaussian_theta_transformations_2 option_elim_selector := by
    rw [hdc_2, h_divisibility_4, matrix_map_cast_vec_identity, matrix_map_cast_vec_identity]
    ext j
    have hI : (γ.toBlocks₂₂ *ᵥ a) j - (γ.toBlocks₂₁ *ᵥ b) j = a j + M * option_elim_selector j := by
      rw [obtain_extra, hC₁]
      simp only [add_mulVec, one_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        h_selector_def, Pi.sub_apply]
      rw [h_m_eq_n, hr]
      ring
    have hIc := congrArg (Int.cast : ℤ → ℂ) hI
    push_cast at hIc
    simp only [Pi.sub_apply, Pi.add_apply, rational_embedding_gaussian_theta_transformations, int_to_complex_embedding_gaussian_theta_transformations_2]
    field_simp
    simp only [ha] at hIc
    linear_combination hIc
  have second_component_3 : scalar_multiples_set *ᵥ rational_embedding_gaussian_theta_transformations M c.2 - centralizer_extension *ᵥ rational_embedding_gaussian_theta_transformations M c.1 =
      rational_embedding_gaussian_theta_transformations M c.2 + int_to_complex_embedding_gaussian_theta_transformations_2 q_separates_w_and := by
    rw [h_chart_def, hBc, matrix_map_cast_vec_identity, matrix_map_cast_vec_identity]
    ext j
    have hI : (γ.toBlocks₁₁ *ᵥ b) j - (γ.toBlocks₁₂ *ᵥ a) j = b j + M * q_separates_w_and j := by
      rw [hA₁, hB₁]
      simp only [add_mulVec, one_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hqv, Pi.sub_apply]
      rw [h_m_eq_n, hr]
      ring
    have hIc := congrArg (Int.cast : ℤ → ℂ) hI
    push_cast at hIc
    simp only [Pi.sub_apply, Pi.add_apply, rational_embedding_gaussian_theta_transformations, int_to_complex_embedding_gaussian_theta_transformations_2]
    field_simp
    simp only [hb] at hIc
    linear_combination hIc
  have hx : fractional_linear_transformation γ τ *ᵥ (Dc *ᵥ rational_embedding_gaussian_theta_transformations M c.1 - integral_valuation_lift *ᵥ rational_embedding_gaussian_theta_transformations M c.2) +
      (scalar_multiples_set *ᵥ rational_embedding_gaussian_theta_transformations M c.2 - centralizer_extension *ᵥ rational_embedding_gaussian_theta_transformations M c.1) =
      P *ᵥ (τ *ᵥ rational_embedding_gaussian_theta_transformations M c.1 + rational_embedding_gaussian_theta_transformations M c.2) := by
    rw [mulVec_add, mulVec_mulVec, symplectic_period_result, shift_span_pair_third, sub_mulVec, sub_mulVec, mulVec_sub, mulVec_mulVec,
      mulVec_mulVec]
    abel
  have e2 : Pᵀ * integral_valuation_lift = dimension_parameters := by
    have h := h_family_bound_2.eq
    simp only [mem_adjoin_inverse_eval, transpose_mul, transpose_transpose] at h
    exact h
  have e1 : Pᵀ * Dc + dimension_parameters * τ = 1 := by
    have h := congrArg Matrix.transpose hPQ
    simp only [transpose_mul, transpose_add, transpose_transpose, transpose_one, hτ.1.eq] at h
    rw [Matrix.mul_add, ← Matrix.mul_assoc, e2] at h
    exact h
  have hy : Pᵀ *ᵥ (Dc *ᵥ rational_embedding_gaussian_theta_transformations M c.1 - integral_valuation_lift *ᵥ rational_embedding_gaussian_theta_transformations M c.2) =
      rational_embedding_gaussian_theta_transformations M c.1 - dimension_parameters *ᵥ (τ *ᵥ rational_embedding_gaussian_theta_transformations M c.1 + rational_embedding_gaussian_theta_transformations M c.2) := by
    have h_finrank_sum_eq : Pᵀ * Dc = 1 - dimension_parameters * τ := eq_sub_of_add_eq e1
    rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, h_finrank_sum_eq, e2, sub_mulVec, one_mulVec, mulVec_add,
      ← mulVec_mulVec]
    abel
  rw [theta_diff_eq, second_component_3] at hx
  rw [theta_diff_eq] at hy
  have hs' : ∀ w, exp (-(Real.pi * I * (w ⬝ᵥ dimension_parameters *ᵥ w))) *
      theta_series_sum_gaussian_theta_transformations_2 (fractional_linear_transformation γ τ) d₁ d₂ (P *ᵥ w) = s * theta_series_sum_gaussian_theta_transformations_2 τ 0 0 w := by
    intro w; rw [mul_comm]; exact hs w
  have hgen := theta_transformation_law_gaussian_theta_transformations_2 hτ.1 hTs.1 h_family_bound_2 d₁ d₂ s hs'
    (rational_embedding_gaussian_theta_transformations M c.1) (rational_embedding_gaussian_theta_transformations M c.2) _ _ z hx hy
  have hx1 : rational_embedding_gaussian_theta_transformations M c.1 + int_to_complex_embedding_gaussian_theta_transformations_2 option_elim_selector + int_to_complex_embedding_gaussian_theta_transformations_2 e₁ =
      rational_embedding_gaussian_theta_transformations M c.1 + int_to_complex_embedding_gaussian_theta_transformations_2 (option_elim_selector + e₁) := by rw [map_add_gaussian_theta_transformations, add_assoc]
  have hy1 : rational_embedding_gaussian_theta_transformations M c.2 + int_to_complex_embedding_gaussian_theta_transformations_2 q_separates_w_and + int_to_complex_embedding_gaussian_theta_transformations_2 e₂ =
      rational_embedding_gaussian_theta_transformations M c.2 + int_to_complex_embedding_gaussian_theta_transformations_2 (q_separates_w_and + e₂) := by rw [map_add_gaussian_theta_transformations, add_assoc]
  rw [d1_eq_embedding, h_d2_eq_embedding, hx1, hy1, theta_shift_invariance_first, theta_shift_second_characteristic,
    normalized_vector_identity c.1, normalized_vector_identity c.2, dot_product_expansion_identity hM] at hgen
  rw [show numerator_block γ τ = fractional_linear_transformation γ τ from rfl, theta_sum_decomposition_gaussian_theta_transformations,
    theta_sum_decomposition_gaussian_theta_transformations, normalized_vector_identity c.1, normalized_vector_identity c.2]
  have w_continuous_on : W c = option_elim_selector ⬝ᵥ b - a ⬝ᵥ q_separates_w_and + (M : ℤ) * (option_elim_selector ⬝ᵥ q_separates_w_and) := by rw [hW]; rfl
  have hpe : exp (2 * Real.pi * I * ((option_elim_selector ⬝ᵥ e₂ : ℤ) : ℂ)) = 1 := by
    rw [Complex.exp_eq_one_iff]; exact ⟨option_elim_selector ⬝ᵥ e₂, by ring⟩
  apply mul_left_cancel₀ (Complex.exp_ne_zero (2 * Real.pi * I *
    (((M : ℂ)⁻¹ • int_to_complex_embedding_gaussian_theta_transformations_2 a) ⬝ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 (q_separates_w_and + e₂))))
  rw [hgen]
  simp only [w_continuous_on, ha, hb, mul_add, Complex.exp_add, hpe]
  ring


private lemma symmetric_matrix_decomposition_recovers_tau {τ τ₀ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (h_tau0_nonneg : τ₀.IsSymm) : tau_deformation_by_basis τ₀ (matrix_to_symmetric_form (τ - τ₀)) = τ := by
  change τ₀ + matrix_from_symmetric_function (matrix_to_symmetric_form (τ - τ₀)) = τ
  rw [symmetric_form_involutive (hτ.sub h_tau0_nonneg)]
  abel

private lemma matrix_to_symmetric_form_is_continuous : Continuous (matrix_to_symmetric_form (g := g)) := by
  refine continuous_pi fun p => ?_
  unfold matrix_to_symmetric_form
  split_ifs <;> fun_prop

private theorem theta_function_continuous_on_positive_definite_locus (M : ℕ) (c : derivation_rank_kernel_structure g M) :
    ContinuousOn (fun x : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => theta_series_with_shift_gaussian_theta_transformations_3 M x.1 x.2 c)
      {x | symmetric_positive_definite_complex_matrix x.1} := by
  intro x₀ hx₀
  have hx0_ne_zero : symmetric_positive_definite_complex_matrix x₀.1 := hx₀
  obtain ⟨ε, hε, -, hsmooth⟩ := main_theorem_gaussian_theta_transformations_7 g M x₀.1 hx0_ne_zero
  let φ : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) → (upper_triangle_indices g → ℂ) × (Fin g → ℂ) :=
    fun x => (matrix_to_symmetric_form (x.1 - x₀.1), x.2)
  have hφ : Continuous φ :=
    (matrix_to_symmetric_form_is_continuous.comp (continuous_fst.sub continuous_const)).prodMk continuous_snd
  have h0 : matrix_to_symmetric_form (0 : Matrix (Fin g) (Fin g) ℂ) = 0 := by
    funext p
    simp [matrix_to_symmetric_form]
  have hmem : φ x₀ ∈ Metric.ball (0 : upper_triangle_indices g → ℂ) ε ×ˢ (Set.univ : Set (Fin g → ℂ)) := by
    refine ⟨?_, Set.mem_univ _⟩
    simpa [φ, h0] using hε
  have hG := ((hsmooth c).continuousOn.continuousAt
    ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds hmem)).comp hφ.continuousAt
  refine hG.continuousWithinAt.congr (fun x hx => ?_) ?_
  · have hx' : symmetric_positive_definite_complex_matrix x.1 := hx
    simp only [Function.comp_apply, φ, symmetric_matrix_decomposition_recovers_tau hx'.1 hx0_ne_zero.1]
  · simp only [Function.comp_apply, φ, symmetric_matrix_decomposition_recovers_tau hx0_ne_zero.1 hx0_ne_zero.1]

private lemma inverse_symplectic_jacobian_continuous_at_positive_definite {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ₀ : Matrix (Fin g) (Fin g) ℂ} (h_tau0_nonneg : symmetric_positive_definite_complex_matrix τ₀) :
    ContinuousAt (fun τ => (lower_block_linear_action γ τ)⁻¹) τ₀ := by
  have hu := (symplectic_action_well_definedness_instance g γ hγ τ₀ h_tau0_nonneg).1
  have hd : Continuous (lower_block_linear_action γ) := by
    unfold lower_block_linear_action
    exact (continuous_const.matrix_mul continuous_id).add continuous_const
  refine (continuousAt_matrix_inv _ ?_).comp hd.continuousAt
  simpa using NormedRing.inverse_continuousAt hu.unit

private lemma inverse_transpose_jacobian_continuous_at_symplectic
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ₀ : Matrix (Fin g) (Fin g) ℂ} (h_tau0_nonneg : symmetric_positive_definite_complex_matrix τ₀) :
    ContinuousAt (fun τ => (lower_block_linear_action γ τ)⁻¹ᵀ) τ₀ :=
  continuous_id.matrix_transpose.continuousAt.comp (inverse_symplectic_jacobian_continuous_at_positive_definite hγ h_tau0_nonneg)

private lemma symplectic_action_continuous_at_gaussian_theta_transformations_3 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ₀ : Matrix (Fin g) (Fin g) ℂ} (h_tau0_nonneg : symmetric_positive_definite_complex_matrix τ₀) :
    ContinuousAt (numerator_block γ) τ₀ := by
  have hn : Continuous (upper_block_linear_action γ) := by
    unfold upper_block_linear_action
    exact (continuous_const.matrix_mul continuous_id).add continuous_const
  have hm : Continuous fun p : Matrix (Fin g) (Fin g) ℂ × Matrix (Fin g) (Fin g) ℂ => p.1 * p.2 :=
    continuous_fst.matrix_mul continuous_snd
  exact hm.continuousAt.comp (hn.continuousAt.prodMk (inverse_symplectic_jacobian_continuous_at_positive_definite hγ h_tau0_nonneg))

private theorem theta_multiplier_continuity {M : ℕ} (hM : 0 < M)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {ε : derivation_rank_kernel_structure g M → ℂ} (hε : ∀ c, ε c ≠ 0) {S : Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hS : ∀ τ, symmetric_positive_definite_complex_matrix τ → ∀ z c,
      theta_series_with_shift_gaussian_theta_transformations_3 M (numerator_block γ τ) ((lower_block_linear_action γ τ)⁻¹ᵀ *ᵥ z) c =
        S τ * exp (Real.pi * I * (z ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ *
          (lower_block_linear_action γ τ)⁻¹ᵀ) *ᵥ z)) * ε c * theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) :
    ContinuousOn S {τ | symmetric_positive_definite_complex_matrix τ} := by
  intro τ₀ h_tau0_nonneg
  have h_siegel_height_bound_2 : symmetric_positive_definite_complex_matrix τ₀ := h_tau0_nonneg
  let c₀ : derivation_rank_kernel_structure g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)
  obtain ⟨z₀, hz₀⟩ := nonvanishing_of_period_matrix_gaussian_theta_transformations_3 g M τ₀ h_siegel_height_bound_2 c₀
  have hθ := theta_function_continuous_on_positive_definite_locus M c₀
  have hP := inverse_transpose_jacobian_continuous_at_symplectic hγ h_siegel_height_bound_2
  have hden : ContinuousWithinAt (fun τ => theta_series_with_shift_gaussian_theta_transformations_3 M τ z₀ c₀) {τ | symmetric_positive_definite_complex_matrix τ} τ₀ :=
    ContinuousWithinAt.comp
      (g := fun x : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => theta_series_with_shift_gaussian_theta_transformations_3 M x.1 x.2 c₀)
      (f := fun τ => (τ, z₀)) (hθ (τ₀, z₀) h_siegel_height_bound_2)
      (continuous_id.prodMk continuous_const).continuousWithinAt (fun τ hτ => hτ)
  have alg_hom_result : Continuous fun X : Matrix (Fin g) (Fin g) ℂ => X *ᵥ z₀ :=
    continuous_id.matrix_mulVec continuous_const
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : ContinuousAt (fun τ => (numerator_block γ τ, (lower_block_linear_action γ τ)⁻¹ᵀ *ᵥ z₀))
      τ₀ :=
    (symplectic_action_continuous_at_gaussian_theta_transformations_3 hγ h_siegel_height_bound_2).prodMk (alg_hom_result.continuousAt.comp hP)
  have hnum : ContinuousWithinAt
      (fun τ => theta_series_with_shift_gaussian_theta_transformations_3 M (numerator_block γ τ) ((lower_block_linear_action γ τ)⁻¹ᵀ *ᵥ z₀) c₀)
      {τ | symmetric_positive_definite_complex_matrix τ} τ₀ :=
    ContinuousWithinAt.comp
      (g := fun x : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => theta_series_with_shift_gaussian_theta_transformations_3 M x.1 x.2 c₀)
      (f := fun τ => (numerator_block γ τ, (lower_block_linear_action γ τ)⁻¹ᵀ *ᵥ z₀))
      (hθ _ (symplectic_action_well_definedness_instance g γ hγ τ₀ h_siegel_height_bound_2).2.1) map_commutes_homogeneous_component_linear_forms_and_integrality_conditions.continuousWithinAt
      (fun τ (hτ : symmetric_positive_definite_complex_matrix τ) => (symplectic_action_well_definedness_instance g γ hγ τ hτ).2.1)
  have hq : Continuous fun X : Matrix (Fin g) (Fin g) ℂ => exp (Real.pi * I *
      (z₀ ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ * X) *ᵥ z₀)) :=
    Complex.continuous_exp.comp (continuous_const.mul (continuous_const.dotProduct
      ((continuous_const.matrix_mul continuous_id).matrix_mulVec continuous_const)))
  have exp_nilpotent_intertiner := (hq.continuousAt.comp hP).continuousWithinAt (s := {τ | symmetric_positive_definite_complex_matrix τ})
  have kernel_nonzero : ∀ᶠ τ in nhdsWithin τ₀ {τ | symmetric_positive_definite_complex_matrix τ}, theta_series_with_shift_gaussian_theta_transformations_3 M τ z₀ c₀ ≠ 0 :=
    hden.tendsto.eventually_ne hz₀
  have hR := hnum.div ((exp_nilpotent_intertiner.mul continuousWithinAt_const).mul hden)
    (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (hε c₀)) hz₀)
  refine hR.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [kernel_nonzero, self_mem_nhdsWithin] with τ hτ h_tau_in_s
    simp only [Pi.div_apply, Pi.mul_apply, Function.comp_apply]
    rw [hS τ h_tau_in_s z₀ c₀, eq_div_iff (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (hε c₀)) hτ)]
    ring
  · simp only [Pi.div_apply, Pi.mul_apply, Function.comp_apply]
    rw [hS τ₀ h_siegel_height_bound_2 z₀ c₀,
      eq_div_iff (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (hε c₀)) hz₀)]
    ring

theorem automorphic_form_convergence_main : automorphic_form_convergence_condition := by
  intro g N hN
  obtain ⟨K, hK, hT⟩ := theta_transformation_existence_gaussian_theta_transformations g N hN
  refine ⟨K, hK, fun M hM hKM hNM γ hγ hcong => ?_⟩
  obtain ⟨ε, hε0, hε, hτ⟩ := hT M hM hKM hNM γ hγ hcong
  classical
  let S : Matrix (Fin g) (Fin g) ℂ → ℂ := fun τ => if h : symmetric_positive_definite_complex_matrix τ then (hτ τ h).choose else 0
  have hS : ∀ τ, symmetric_positive_definite_complex_matrix τ → S τ ≠ 0 ∧ ∀ z c,
      theta_series_with_shift_gaussian_theta_transformations_3 M (numerator_block γ τ) ((lower_block_linear_action γ τ)⁻¹ᵀ *ᵥ z) c =
        S τ * exp (Real.pi * I * (z ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ *
          (lower_block_linear_action γ τ)⁻¹ᵀ) *ᵥ z)) * ε c * theta_series_with_shift_gaussian_theta_transformations_3 M τ z c := by
    intro τ h
    simp only [S, h, ↓reduceDIte]
    exact (hτ τ h).choose_spec
  have hSc := theta_multiplier_continuity hM hγ hε0 (fun τ h => (hS τ h).2)
  have hq : Continuous fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) =>
      exp (Real.pi * I * (p.2 ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ * p.1) *ᵥ p.2)) :=
    Complex.continuous_exp.comp (continuous_const.mul (continuous_snd.dotProduct
      ((continuous_const.matrix_mul continuous_fst).matrix_mulVec continuous_snd)))
  refine ⟨ε, fun τ => (lower_block_linear_action γ τ)⁻¹ᵀ,
    fun x => S x.1 * exp (Real.pi * I * (x.2 ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ *
      (lower_block_linear_action γ x.1)⁻¹ᵀ) *ᵥ x.2)),
    hε, fun τ h => (inverse_transpose_jacobian_continuous_at_symplectic hγ h).continuousWithinAt,
    fun x hx => ?_, fun τ hτ' z => ⟨mul_ne_zero (hS τ hτ').1 (Complex.exp_ne_zero _), fun c => ?_⟩⟩
  · have hE := hq.continuousAt.comp
      (((inverse_transpose_jacobian_continuous_at_symplectic hγ hx).comp continuousAt_fst).prodMk
        continuousAt_snd)
    exact ((hSc x.1 hx).comp continuousWithinAt_fst (fun y hy => hy)).mul hE.continuousWithinAt
  · exact (hS τ hτ').2 z c

end bounded_height_framework_2.gaussian_theta_transformations
