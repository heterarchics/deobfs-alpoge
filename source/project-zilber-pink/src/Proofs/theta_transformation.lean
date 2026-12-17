module
public import Proofs.theta_uniform_bounds
import Proofs.gaussian_theta_shift
import Proofs.symplectic_block_relations
import Proofs.torus_projection_lift
import Proofs.gaussian_theta_summability_4

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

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
  have h_main_conjunction : (δ *ᵥ u) ⬝ᵥ b = u ⬝ᵥ α *ᵥ b + 2 * (u ⬝ᵥ X₃ *ᵥ b) := by
    rw [matrix_vec_dot_transpose_swap, h₃, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
  have G2 : (δ *ᵥ a) ⬝ᵥ v = a ⬝ᵥ α *ᵥ v + 2 * (a ⬝ᵥ X₃ *ᵥ v) := by
    rw [matrix_vec_dot_transpose_swap, h₃, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
  have ad_cubed_eq_ad : (κ *ᵥ v) ⬝ᵥ b = b ⬝ᵥ κ *ᵥ v := dotProduct_comm _ _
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
  linear_combination (N * (2 * t)) * (h_main_conjunction + G2 - ad_cubed_eq_ad - form_preservation_diophantine + dvr_uniformizer_order)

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
  have evaluation_degree_bound_weighted_homogeneity_evaluation_integrality : z + τ *ᵥ m₁ + m₂ = z + v := by rw [boolean_component_weight]; abel
  have matrix_right_inverse := theta_shift_formula_gaussian_theta_transformations_2 hτ' (x + d₁) (y + d₂) (P *ᵥ z)
  have matrix_left_inverse := theta_shift_formula_gaussian_theta_transformations_2 hτ' d₁ d₂ (P *ᵥ (z + v))
  have pair_four_eq_neg_2 := theta_shift_formula_gaussian_theta_transformations_2 hτ m₁ m₂ z
  rw [hw] at matrix_left_inverse
  rw [evaluation_degree_bound_weighted_homogeneity_evaluation_integrality] at pair_four_eq_neg_2
  have e2 := exp_inverse_relation matrix_left_inverse
  have eventually_property_c_at_top := exp_inverse_relation pair_four_eq_neg_2
  have g_inverse_lipschitz : theta_series_sum_gaussian_theta_transformations_2 τ' d₁ d₂ (P *ᵥ (z + v)) =
      exp (Real.pi * I * ((z + v) ⬝ᵥ N *ᵥ (z + v))) * (s * theta_series_sum_gaussian_theta_transformations_2 τ 0 0 (z + v)) := by
    rw [← hs, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  rw [matrix_right_inverse, e2, g_inverse_lipschitz, eventually_property_c_at_top]
  have hP : ∀ u, x ⬝ᵥ P *ᵥ u = m₁ ⬝ᵥ u - u ⬝ᵥ N *ᵥ v := by
    intro u
    rw [dotProduct_mulVec, ← mulVec_transpose, hy, sub_dotProduct, dotProduct_comm (N *ᵥ v) u]
  have S1 : x ⬝ᵥ τ' *ᵥ x = x ⬝ᵥ P *ᵥ v - x ⬝ᵥ y := by
    have := congrArg (x ⬝ᵥ ·) hx
    simp only [dotProduct_add] at this
    linear_combination this
  have ackermann_dominating_class : d₁ ⬝ᵥ P *ᵥ v = d₁ ⬝ᵥ τ' *ᵥ x + d₁ ⬝ᵥ y := by
    have := congrArg (d₁ ⬝ᵥ ·) hx
    simp only [dotProduct_add] at this
    linear_combination -this
  have extended_structure_polynomial_ring_hom_triangulation : x ⬝ᵥ P *ᵥ v = m₁ ⬝ᵥ v - v ⬝ᵥ N *ᵥ v := hP v
  have sl2_triple_structure_matrix_determinant_diophantine_approximation : x ⬝ᵥ P *ᵥ z = m₁ ⬝ᵥ z - z ⬝ᵥ N *ᵥ v := hP z
  have group_element_matrix_bound : x ⬝ᵥ τ' *ᵥ d₁ = d₁ ⬝ᵥ τ' *ᵥ x := symmetric_matrix_dot_product_symmetry_gaussian_theta_transformations_3 hτ' _ _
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
    linear_combination (-2 * Real.pi * I) * ackermann_dominating_class + (Real.pi * I) * group_element_matrix_bound + (Real.pi * I) * S1 +
      (Real.pi * I) * extended_structure_polynomial_ring_hom_triangulation + (2 * Real.pi * I) * sl2_triple_structure_matrix_determinant_diophantine_approximation + (Real.pi * I) * integral_closure_valuation_2 + (Real.pi * I) * ring_hom_row_transfer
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

theorem doubling_map_symplectic_property :
    height_discriminant_degree_bounds.is_doubling_map_symplectic_property := by
  intro g N hN
  refine ⟨by dsimp only; omega, fun M hM hKM _ γ hγ hcong => ?_⟩
  simp only at hKM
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
  have obtain_extra_2 : γ.toBlocks₂₂ = 1 + (2 * r) • δ := by
    ext i j
    have := hΓ (Sum.inr i) (Sum.inr j)
    simp only [Matrix.sub_apply, Matrix.one_apply, Sum.inr.injEq] at this
    simp only [hδ, toBlocks₂₂, of_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul]
    linear_combination this
  obtain ⟨h₁, h₂, h₃⟩ := symplectic_block_transpose_relations hγ hr0 hA₁ hB₁ hC₁ obtain_extra_2
  obtain ⟨W, hW⟩ : ∃ W : shift_pair g M → ℤ, ∀ c, W c = auxiliary_quadratic_form α β κ δ N M
      (fun j => ((c.1 j : ℕ) : ℤ)) (fun j => ((c.2 j : ℕ) : ℤ)) := ⟨_, fun _ => rfl⟩
  have combined_geometry_hyp : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  refine ⟨fun c => exp (2 * Real.pi * I * ((W c : ℂ) / (2 * M))), fun c c' hcc => ?_,
    fun τ hτ => ?_⟩
  ·
    have hMN : ((M / N : ℕ) : ℤ) = 2 * t := by
      rw [m_eq_n_mul_two_t, Nat.mul_div_cancel_left _ (by omega)]; push_cast; ring
    choose u hu using fun j => (hcc j).1
    choose v boolean_component_weight using fun j => (hcc j).2
    have ha : (fun j => ((c.1 j : ℕ) : ℤ)) = (fun j => ((c'.1 j : ℕ) : ℤ)) + (2 * (t : ℤ)) • u := by
      ext j; have := hu j; rw [hMN] at this
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination this
    have hb : (fun j => ((c.2 j : ℕ) : ℤ)) = (fun j => ((c'.2 j : ℕ) : ℤ)) + (2 * (t : ℤ)) • v := by
      ext j; have := boolean_component_weight j; rw [hMN] at this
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
  set local_chart_independence_structure := γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) with h_chart_def
  set transfer_data_structure_weight_decomposition_proximity := γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) with hBc
  set centralizing_element := γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) with h_divisibility_3
  set Dc := γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) with hdc_2
  set d₁ : Fin g → ℂ := fun i => (((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i : ℤ) : ℂ) / 2 with hd₁
  set d₂ : Fin g → ℂ := fun i => (((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i : ℤ) : ℂ) / 2 with hd₂
  obtain ⟨hTs, h_symplectic_6, shift_span_pair_third, symplectic_period_result, hPQ, h_family_bound⟩ := symplectic_action_on_period_matrix hact hγ hτ
  obtain ⟨s, hs0, hs⟩ := theta_functional_equation_nonzero hact theta_span_submodule_main
    nonvanishing_of_period_matrix_gaussian_theta_transformations_3 hγ hτ
  simp only [int_matrix_to_complex_gaussian_theta_transformations_3, ← h_chart_def, ← hBc, ← h_divisibility_3, ← hdc_2, ← hd₁, ← hd₂] at shift_span_pair_third symplectic_period_result hPQ h_family_bound hs h_symplectic_6
  set P := (lower_block_linear_action γ τ)⁻¹ᵀ with hP
  set seminorm_structure := centralizing_elementᵀ * P with mem_adjoin_inverse_eval
  refine ⟨P, fun z => s * exp (Real.pi * I * (z ⬝ᵥ seminorm_structure *ᵥ z)),
    fun z => mul_ne_zero hs0 (Complex.exp_ne_zero _), fun z c => ?_⟩
  set a : Fin g → ℤ := fun j => ((c.1 j : ℕ) : ℤ) with ha
  set b : Fin g → ℤ := fun j => ((c.2 j : ℕ) : ℤ) with hb
  set predicate_from_base_condition : Fin g → ℤ := (N : ℤ) • (δ *ᵥ a - κ *ᵥ b) with h_selector_def
  set option_elim_nat : Fin g → ℤ := (N : ℤ) • (α *ᵥ b - β *ᵥ a) with hqv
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
  have theta_diff_eq : Dc *ᵥ rational_embedding_gaussian_theta_transformations M c.1 - centralizing_element *ᵥ rational_embedding_gaussian_theta_transformations M c.2 =
      rational_embedding_gaussian_theta_transformations M c.1 + int_to_complex_embedding_gaussian_theta_transformations_2 predicate_from_base_condition := by
    rw [hdc_2, h_divisibility_3, matrix_map_cast_vec_identity, matrix_map_cast_vec_identity]
    ext j
    have hI : (γ.toBlocks₂₂ *ᵥ a) j - (γ.toBlocks₂₁ *ᵥ b) j = a j + M * predicate_from_base_condition j := by
      rw [obtain_extra_2, hC₁]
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
  have second_component_2 : local_chart_independence_structure *ᵥ rational_embedding_gaussian_theta_transformations M c.2 - transfer_data_structure_weight_decomposition_proximity *ᵥ rational_embedding_gaussian_theta_transformations M c.1 =
      rational_embedding_gaussian_theta_transformations M c.2 + int_to_complex_embedding_gaussian_theta_transformations_2 option_elim_nat := by
    rw [h_chart_def, hBc, matrix_map_cast_vec_identity, matrix_map_cast_vec_identity]
    ext j
    have hI : (γ.toBlocks₁₁ *ᵥ b) j - (γ.toBlocks₁₂ *ᵥ a) j = b j + M * option_elim_nat j := by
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
  have hx : fractional_linear_transformation γ τ *ᵥ (Dc *ᵥ rational_embedding_gaussian_theta_transformations M c.1 - centralizing_element *ᵥ rational_embedding_gaussian_theta_transformations M c.2) +
      (local_chart_independence_structure *ᵥ rational_embedding_gaussian_theta_transformations M c.2 - transfer_data_structure_weight_decomposition_proximity *ᵥ rational_embedding_gaussian_theta_transformations M c.1) =
      P *ᵥ (τ *ᵥ rational_embedding_gaussian_theta_transformations M c.1 + rational_embedding_gaussian_theta_transformations M c.2) := by
    rw [mulVec_add, mulVec_mulVec, symplectic_period_result, shift_span_pair_third, sub_mulVec, sub_mulVec, mulVec_sub, mulVec_mulVec,
      mulVec_mulVec]
    abel
  have e2 : Pᵀ * centralizing_element = seminorm_structure := by
    have h := h_family_bound.eq
    simp only [mem_adjoin_inverse_eval, transpose_mul, transpose_transpose] at h
    exact h
  have e1 : Pᵀ * Dc + seminorm_structure * τ = 1 := by
    have h := congrArg Matrix.transpose hPQ
    simp only [transpose_mul, transpose_add, transpose_transpose, transpose_one, hτ.1.eq] at h
    rw [Matrix.mul_add, ← Matrix.mul_assoc, e2] at h
    exact h
  have hy : Pᵀ *ᵥ (Dc *ᵥ rational_embedding_gaussian_theta_transformations M c.1 - centralizing_element *ᵥ rational_embedding_gaussian_theta_transformations M c.2) =
      rational_embedding_gaussian_theta_transformations M c.1 - seminorm_structure *ᵥ (τ *ᵥ rational_embedding_gaussian_theta_transformations M c.1 + rational_embedding_gaussian_theta_transformations M c.2) := by
    have h_finrank_sum_eq : Pᵀ * Dc = 1 - seminorm_structure * τ := eq_sub_of_add_eq e1
    rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, h_finrank_sum_eq, e2, sub_mulVec, one_mulVec, mulVec_add,
      ← mulVec_mulVec]
    abel
  rw [theta_diff_eq, second_component_2] at hx
  rw [theta_diff_eq] at hy
  have hs' : ∀ w, exp (-(Real.pi * I * (w ⬝ᵥ seminorm_structure *ᵥ w))) *
      theta_series_sum_gaussian_theta_transformations_2 (fractional_linear_transformation γ τ) d₁ d₂ (P *ᵥ w) = s * theta_series_sum_gaussian_theta_transformations_2 τ 0 0 w := by
    intro w; rw [mul_comm]; exact hs w
  have hgen := theta_transformation_law_gaussian_theta_transformations_2 hτ.1 hTs.1 h_family_bound d₁ d₂ s hs'
    (rational_embedding_gaussian_theta_transformations M c.1) (rational_embedding_gaussian_theta_transformations M c.2) _ _ z hx hy
  have hx1 : rational_embedding_gaussian_theta_transformations M c.1 + int_to_complex_embedding_gaussian_theta_transformations_2 predicate_from_base_condition + int_to_complex_embedding_gaussian_theta_transformations_2 e₁ =
      rational_embedding_gaussian_theta_transformations M c.1 + int_to_complex_embedding_gaussian_theta_transformations_2 (predicate_from_base_condition + e₁) := by rw [map_add_gaussian_theta_transformations, add_assoc]
  have hy1 : rational_embedding_gaussian_theta_transformations M c.2 + int_to_complex_embedding_gaussian_theta_transformations_2 option_elim_nat + int_to_complex_embedding_gaussian_theta_transformations_2 e₂ =
      rational_embedding_gaussian_theta_transformations M c.2 + int_to_complex_embedding_gaussian_theta_transformations_2 (option_elim_nat + e₂) := by rw [map_add_gaussian_theta_transformations, add_assoc]
  rw [d1_eq_embedding, h_d2_eq_embedding, hx1, hy1, theta_shift_invariance_first, theta_shift_second_characteristic,
    normalized_vector_identity c.1, normalized_vector_identity c.2, dot_product_expansion_identity hM] at hgen
  rw [show numerator_block γ τ = fractional_linear_transformation γ τ from rfl, theta_sum_decomposition_gaussian_theta_transformations,
    theta_sum_decomposition_gaussian_theta_transformations, normalized_vector_identity c.1, normalized_vector_identity c.2]
  have w_continuous_on : W c = predicate_from_base_condition ⬝ᵥ b - a ⬝ᵥ option_elim_nat + (M : ℤ) * (predicate_from_base_condition ⬝ᵥ option_elim_nat) := by rw [hW]; rfl
  have hpe : exp (2 * Real.pi * I * ((predicate_from_base_condition ⬝ᵥ e₂ : ℤ) : ℂ)) = 1 := by
    rw [Complex.exp_eq_one_iff]; exact ⟨predicate_from_base_condition ⬝ᵥ e₂, by ring⟩
  apply mul_left_cancel₀ (Complex.exp_ne_zero (2 * Real.pi * I *
    (((M : ℂ)⁻¹ • int_to_complex_embedding_gaussian_theta_transformations_2 a) ⬝ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 (option_elim_nat + e₂))))
  rw [hgen]
  simp only [w_continuous_on, ha, hb, mul_add, Complex.exp_add, hpe]
  ring

end bounded_height_framework.gaussian_theta_transformations

