module
public import Proofs.theta_multiplier_properties
public import Proofs.symplectic_theta_multiplier
public import Proofs.theta_series_analyticity_2
public import Proofs.theta_function_summability

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

private lemma theta_function_transformation_under_symplectic {τ τ' P N : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (hτ' : τ'.IsSymm) (s : ℂ)
    (hs : ∀ w, theta_series_sum_gaussian_theta_transformations_2 τ' 0 0 (P *ᵥ w) * exp (-(Real.pi * I * (w ⬝ᵥ N *ᵥ w))) =
      s * theta_series_sum_gaussian_theta_transformations_2 τ 0 0 w)
    (m₁ m₂ x y : Fin g → ℂ) (hx : τ' *ᵥ x + y = P *ᵥ (τ *ᵥ m₁ + m₂))
    (hy : Pᵀ *ᵥ x = m₁ - N *ᵥ (τ *ᵥ m₁ + m₂)) :
    theta_series_sum_gaussian_theta_transformations_2 τ' x y 0 =
      exp (Real.pi * I * (x ⬝ᵥ y - m₁ ⬝ᵥ m₂)) * s * theta_series_sum_gaussian_theta_transformations_2 τ m₁ m₂ 0 := by
  set w := τ *ᵥ m₁ + m₂ with hw
  have nat_index_eq := theta_shift_formula_gaussian_theta_transformations_2 hτ' x y 0
  have pair_two_eq_add := theta_shift_formula_gaussian_theta_transformations_2 hτ m₁ m₂ 0
  simp only [zero_add] at nat_index_eq pair_two_eq_add
  rw [hx] at nat_index_eq
  rw [← hw] at pair_two_eq_add
  have theta_series_eq : theta_series_sum_gaussian_theta_transformations_2 τ' 0 0 (P *ᵥ w) =
      s * theta_series_sum_gaussian_theta_transformations_2 τ 0 0 w * exp (Real.pi * I * (w ⬝ᵥ N *ᵥ w)) := by
    rw [← hs w, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  rw [nat_index_eq, pair_two_eq_add, theta_series_eq]
  have S1 : x ⬝ᵥ τ' *ᵥ x = x ⬝ᵥ P *ᵥ w - x ⬝ᵥ y := by
    rw [show τ' *ᵥ x = P *ᵥ w - y by rw [← hx]; abel, dotProduct_sub]
  have kth_power_subalgebra_galois_action : x ⬝ᵥ P *ᵥ w = m₁ ⬝ᵥ w - w ⬝ᵥ N *ᵥ w := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hy, sub_dotProduct, dotProduct_comm (N *ᵥ w) w]
  have monotone_and_tensor : m₁ ⬝ᵥ w = m₁ ⬝ᵥ τ *ᵥ m₁ + m₁ ⬝ᵥ m₂ := by
    rw [hw, dotProduct_add]
  have E : Real.pi * I * (x ⬝ᵥ τ' *ᵥ x) + 2 * Real.pi * I * (x ⬝ᵥ y) +
      Real.pi * I * (w ⬝ᵥ N *ᵥ w) = Real.pi * I * (x ⬝ᵥ y - m₁ ⬝ᵥ m₂) +
        (Real.pi * I * (m₁ ⬝ᵥ τ *ᵥ m₁) + 2 * Real.pi * I * (m₁ ⬝ᵥ m₂)) := by
    rw [S1, kth_power_subalgebra_galois_action, monotone_and_tensor]; ring
  calc exp (Real.pi * I * (x ⬝ᵥ τ' *ᵥ x) + 2 * Real.pi * I * (x ⬝ᵥ y)) *
        (s * theta_series_sum_gaussian_theta_transformations_2 τ 0 0 w * exp (Real.pi * I * (w ⬝ᵥ N *ᵥ w)))
      = exp (Real.pi * I * (x ⬝ᵥ τ' *ᵥ x) + 2 * Real.pi * I * (x ⬝ᵥ y) +
          Real.pi * I * (w ⬝ᵥ N *ᵥ w)) * s * theta_series_sum_gaussian_theta_transformations_2 τ 0 0 w := by
        simp only [Complex.exp_add]; ring
    _ = _ := by rw [E, Complex.exp_add]; ring

private abbrev binary_to_half (u : Fin g → ℤ) : Fin g → ℂ := fun j => ((u j : ℤ) : ℂ) / 2

private lemma half_of_even_vector_eq_half_integer_map {w : Fin g → ℤ} (hw : ∀ i, 2 ∣ w i) :
    int_to_complex_embedding_gaussian_theta_transformations_2 (fun i => w i / 2) = fun i => ((w i : ℤ) : ℂ) / 2 := by
  ext i
  obtain ⟨k, hk⟩ := hw i
  simp only [int_to_complex_embedding_gaussian_theta_transformations_2, hk, Int.mul_ediv_cancel_left k two_ne_zero]
  push_cast
  ring

private lemma theta_transforms_under_symplectic_group {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (h2 : congruent_identity_mod_n 2 γ) (u v : Fin g → ℤ) :
    ∃ ε : ℂ, ε ≠ 0 ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → ∀ s : ℂ,
      theta_transformation_property_gaussian_theta_transformations_3 γ τ s →
        theta_series_sum_gaussian_theta_transformations_2 (numerator_block γ τ) (binary_to_half u) (binary_to_half v) 0 =
          ε * s * theta_series_sum_gaussian_theta_transformations_2 τ (binary_to_half u) (binary_to_half v) 0 := by
  set scalar_multiples_set := int_matrix_to_complex_gaussian_theta_transformations_3 γ.toBlocks₁₁ with h_chart_def
  set centralizer_extension := int_matrix_to_complex_gaussian_theta_transformations_3 γ.toBlocks₁₂ with hBc
  set integral_valuation_lift := int_matrix_to_complex_gaussian_theta_transformations_3 γ.toBlocks₂₁ with h_divisibility_4
  set Dc := int_matrix_to_complex_gaussian_theta_transformations_3 γ.toBlocks₂₂ with hdc_2
  have hm : ∀ X : Matrix (Fin g) (Fin g) ℤ,
      int_matrix_to_complex_gaussian_theta_transformations_3 (X - 1) = int_matrix_to_complex_gaussian_theta_transformations_3 X - 1 := fun X => by
    ext a b
    by_cases h : a = b <;> simp [int_matrix_to_complex_gaussian_theta_transformations_3, h]
  have aeval_homogeneous_scaling_independence_valuation : ∀ (X : Matrix (Fin g) (Fin g) ℤ), (∀ i j, 2 ∣ X i j) → ∀ (p : Fin g → ℤ) i,
      2 ∣ (X *ᵥ p) i := fun X hX p i => by
    simp only [mulVec, dotProduct]
    exact Finset.dvd_sum fun j _ => (hX i j).mul_right _
  have hD : ∀ i j, 2 ∣ (γ.toBlocks₂₂ - 1) i j := fun i j => by
    have := h2 (Sum.inr i) (Sum.inr j)
    simpa [toBlocks₂₂, Matrix.one_apply, Matrix.sub_apply] using this
  have hA : ∀ i j, 2 ∣ (γ.toBlocks₁₁ - 1) i j := fun i j => by
    have := h2 (Sum.inl i) (Sum.inl j)
    simpa [toBlocks₁₁, Matrix.one_apply, Matrix.sub_apply] using this
  have hC : ∀ i j, 2 ∣ γ.toBlocks₂₁ i j := fun i j => by
    have := h2 (Sum.inr i) (Sum.inl j)
    simpa [toBlocks₂₁] using this
  have hB : ∀ i j, 2 ∣ γ.toBlocks₁₂ i j := fun i j => by
    have := h2 (Sum.inl i) (Sum.inr j)
    simpa [toBlocks₁₂] using this
  set a1_2 : Fin g → ℤ := (γ.toBlocks₂₂ - 1) *ᵥ u - γ.toBlocks₂₁ *ᵥ v with hkv
  set lv : Fin g → ℤ := (γ.toBlocks₁₁ - 1) *ᵥ v - γ.toBlocks₁₂ *ᵥ u with hlv
  have transfer_prop_a : ∀ i, 2 ∣ a1_2 i := fun i => by
    rw [hkv, Pi.sub_apply]; exact dvd_sub (aeval_homogeneous_scaling_independence_valuation _ hD u i) (aeval_homogeneous_scaling_independence_valuation _ hC v i)
  have path_extension_with_constraints : ∀ i, 2 ∣ lv i := fun i => by
    rw [hlv, Pi.sub_apply]; exact dvd_sub (aeval_homogeneous_scaling_independence_valuation _ hA v i) (aeval_homogeneous_scaling_independence_valuation _ hB u i)
  set k : Fin g → ℤ := fun i => a1_2 i / 2
  set l : Fin g → ℤ := fun i => lv i / 2
  set x : Fin g → ℂ := binary_to_half u + int_to_complex_embedding_gaussian_theta_transformations_2 k with h_x_def
  set y : Fin g → ℂ := binary_to_half v + int_to_complex_embedding_gaussian_theta_transformations_2 l with h_y_def_2
  have hcast : ∀ (X : Matrix (Fin g) (Fin g) ℤ) (p : Fin g → ℤ),
      (fun i => (((X *ᵥ p) i : ℤ) : ℂ) / 2) = int_matrix_to_complex_gaussian_theta_transformations_3 X *ᵥ binary_to_half p := by
    intro X p; ext i
    simp only [mulVec, dotProduct, int_matrix_to_complex_gaussian_theta_transformations_3, Matrix.map_apply, binary_to_half]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hxe : x = Dc *ᵥ binary_to_half u - integral_valuation_lift *ᵥ binary_to_half v := by
    rw [h_x_def, half_of_even_vector_eq_half_integer_map transfer_prop_a]
    ext i
    have h1 := congrFun (hcast (γ.toBlocks₂₂ - 1) u) i
    have h2' := congrFun (hcast γ.toBlocks₂₁ v) i
    simp only [hkv, Pi.sub_apply, Int.cast_sub, Pi.add_apply] at h1 h2' ⊢
    rw [sub_div, h1, h2', hm, sub_mulVec, one_mulVec, hdc_2, h_divisibility_4]
    simp only [Pi.sub_apply, binary_to_half]
    ring
  have h_y_decomp : y = scalar_multiples_set *ᵥ binary_to_half v - centralizer_extension *ᵥ binary_to_half u := by
    rw [h_y_def_2, half_of_even_vector_eq_half_integer_map path_extension_with_constraints]
    ext i
    have h1 := congrFun (hcast (γ.toBlocks₁₁ - 1) v) i
    have h2' := congrFun (hcast γ.toBlocks₁₂ u) i
    simp only [hlv, Pi.sub_apply, Int.cast_sub, Pi.add_apply] at h1 h2' ⊢
    rw [sub_div, h1, h2', hm, sub_mulVec, one_mulVec, h_chart_def, hBc]
    simp only [Pi.sub_apply, binary_to_half]
    ring
  refine ⟨exp (-(2 * Real.pi * I * (x ⬝ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 l))) *
    exp (Real.pi * I * (x ⬝ᵥ y - binary_to_half u ⬝ᵥ binary_to_half v)), by
      exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _), fun τ hτ s hs => ?_⟩
  obtain ⟨h_well_defined, -, hP₁, hP₂, hQ, hN⟩ := symplectic_action_on_period_matrix symplectic_action_well_definedness_instance hγ hτ
  have hs' : ∀ w, theta_series_sum_gaussian_theta_transformations_2 (fractional_linear_transformation γ τ) 0 0 ((lower_block_linear_action γ τ)⁻¹ᵀ *ᵥ w) *
      exp (-(Real.pi * I * (w ⬝ᵥ (integral_valuation_liftᵀ * (lower_block_linear_action γ τ)⁻¹ᵀ) *ᵥ w))) =
        s * theta_series_sum_gaussian_theta_transformations_2 τ 0 0 w := fun w => hs w
  change theta_series_sum_gaussian_theta_transformations_2 (fractional_linear_transformation γ τ) (binary_to_half u) (binary_to_half v) 0 = _
  generalize (lower_block_linear_action γ τ)⁻¹ᵀ = P at hs' hP₁ hP₂ hQ hN
  generalize fractional_linear_transformation γ τ = τ' at hs' hP₁ hP₂ h_well_defined ⊢
  have h_transpose_commute : Pᵀ * integral_valuation_lift = integral_valuation_liftᵀ * P := by
    have := hN.eq
    rw [transpose_mul, transpose_transpose] at this
    exact this
  have h_matrix_eq_5 : Pᵀ * Dc + Pᵀ * integral_valuation_lift * τ = 1 := by
    have := congrArg transpose hQ
    simp only [transpose_mul, transpose_add, transpose_transpose, transpose_one, hτ.1.eq,
      Matrix.mul_add, ← Matrix.mul_assoc] at this
    exact this
  have h_product_bound_4 : Pᵀ * Dc = 1 - integral_valuation_liftᵀ * P * τ := by
    rw [← h_matrix_eq_5, ← h_transpose_commute]; abel
  have hx : τ' *ᵥ x + y = P *ᵥ (τ *ᵥ binary_to_half u + binary_to_half v) := by
    rw [hxe, h_y_decomp, mulVec_add, mulVec_mulVec, hP₂, hP₁]
    simp only [mulVec_sub, sub_mulVec, mulVec_mulVec]
    abel
  have hy : Pᵀ *ᵥ x = binary_to_half u - (integral_valuation_liftᵀ * P) *ᵥ (τ *ᵥ binary_to_half u + binary_to_half v) := by
    rw [hxe, mulVec_sub, mulVec_mulVec, mulVec_mulVec, h_product_bound_4, h_transpose_commute]
    simp only [sub_mulVec, one_mulVec, mulVec_add, mulVec_mulVec]
    abel
  have key := theta_function_transformation_under_symplectic hτ.1 h_well_defined.1 s hs' _ _ x y hx hy
  have hshift : theta_series_sum_gaussian_theta_transformations_2 τ' x y 0 =
      exp (2 * Real.pi * I * (x ⬝ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 l)) * theta_series_sum_gaussian_theta_transformations_2 τ' (binary_to_half u) (binary_to_half v) 0 := by
    rw [h_y_def_2, theta_shift_second_characteristic, h_x_def, theta_shift_invariance_first]
  have hfin : theta_series_sum_gaussian_theta_transformations_2 τ' (binary_to_half u) (binary_to_half v) 0 =
      exp (-(2 * Real.pi * I * (x ⬝ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 l))) * theta_series_sum_gaussian_theta_transformations_2 τ' x y 0 := by
    rw [hshift, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  rw [hfin, key]
  ring

private lemma equals_theta_at_half_integers (τ : Matrix (Fin g) (Fin g) ℂ) (c : derivation_rank_kernel_structure g 2) :
    theta_series_zero_linear_term 2 τ c = theta_series_sum_gaussian_theta_transformations_2 τ (binary_to_half fun j => ((c.1 j : ℕ) : ℤ))
      (binary_to_half fun j => ((c.2 j : ℕ) : ℤ)) 0 := by
  unfold theta_series_zero_linear_term
  rw [theta_sum_decomposition_gaussian_theta_transformations]
  congr 1 <;> ext j <;> simp [rational_embedding_gaussian_theta_transformations, binary_to_half]

private lemma hermitian_positive_definite_implies_membership {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ) :
    τ ∈ positive_definite_imaginary_set g := by
  have h : (τ + τᵀ).map Complex.im = τ.map Complex.im + τ.map Complex.im := by
    rw [hτ.1.eq]; ext i j; simp
  show ((τ + τᵀ).map Complex.im).PosDef
  rw [h]
  exact hτ.2.add hτ.2

private lemma convex_set_of_condition : Convex ℝ {τ : Matrix (Fin g) (Fin g) ℂ | symmetric_positive_definite_complex_matrix τ} := by
  intro x hx y hy a b ha hb hab
  refine ⟨(hx.1.smul a).add (hy.1.smul b), ?_⟩
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : (a • x + b • y).map Complex.im = a • x.map Complex.im + b • y.map Complex.im := by
    ext i j; simp
  rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions]
  rcases ha.lt_or_eq with ha' | ha'
  · exact (hx.2.smul ha').add_posSemidef (hy.2.posSemidef.smul hb)
  · subst ha'
    have hb1 : b = 1 := by linarith
    subst hb1
    simpa using hy.2

private lemma continuous_on_symplectic_map {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    ContinuousOn (numerator_block γ) {τ : Matrix (Fin g) (Fin g) ℂ | symmetric_positive_definite_complex_matrix τ} := by
  intro τ hτ
  have det_bound_divisibility : IsUnit (denominator_block γ τ).det := (symplectic_action_well_definedness_instance g γ hγ τ hτ).1
  have hden : Continuous (denominator_block γ) := by
    unfold denominator_block
    exact (continuous_const.matrix_mul continuous_id).add continuous_const
  have hinv : ContinuousAt (fun σ => (denominator_block γ σ)⁻¹) τ := by
    have h1 : ContinuousAt Ring.inverse (denominator_block γ τ).det := by
      have := NormedRing.inverse_continuousAt det_bound_divisibility.unit
      rwa [IsUnit.unit_spec] at this
    exact (continuousAt_matrix_inv _ h1).comp hden.continuousAt
  have hnum : Continuous fun σ : Matrix (Fin g) (Fin g) ℂ =>
      (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * σ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂ :=
    (continuous_const.matrix_mul continuous_id).add continuous_const
  have : ContinuousAt (numerator_block γ) τ := by
    unfold numerator_block
    exact hnum.continuousAt.mul hinv
  exact this.continuousWithinAt

theorem level_two_theta_multiplier_holds : level_two_theta_multiplier := by
  classical
  intro g γ hγ h2
  obtain ⟨σ, ζ, -, infimum_related_value⟩ :=
    theta_transforms_under_symplectic_action_gaussian_theta_transformations_2 symplectic_action_well_definedness_instance g 2 (dvd_refl 2) two_pos γ hγ
  choose ε hε0 hε using fun c : derivation_rank_kernel_structure g 2 => theta_transforms_under_symplectic_group hγ h2
    (fun j => ((c.1 j : ℕ) : ℤ)) (fun j => ((c.2 j : ℕ) : ℤ))
  have hθ : ∀ τ, symmetric_positive_definite_complex_matrix τ → ∀ s, theta_transformation_property_gaussian_theta_transformations_3 γ τ s → ∀ c,
      theta_series_zero_linear_term 2 (numerator_block γ τ) c = ε c * s * theta_series_zero_linear_term 2 τ c := by
    intro τ hτ s hs c
    rw [equals_theta_at_half_integers, equals_theta_at_half_integers]
    exact hε c τ hτ s hs
  have det_bound_divisibility : ∀ τ, symmetric_positive_definite_complex_matrix τ → (denominator_block γ τ).det ≠ 0 := fun τ hτ =>
    (symplectic_action_well_definedness_instance g γ hγ τ hτ).1.ne_zero
  set T : Matrix (derivation_rank_kernel_structure g 2) (derivation_rank_kernel_structure g 2) ℂ :=
    fun c d => if d = σ c then ζ c / ε c else 0 with hT
  set S : Set ℂ := ((T.charpoly.roots.map fun r => r ^ 2).toFinset : Set ℂ) with hS
  have h_finite_6 : S.Finite := Finset.finite_toSet _
  have complex_sign_to_zmod2 : ∀ τ, symmetric_positive_definite_complex_matrix τ → ∀ s, theta_transformation_property_gaussian_theta_transformations_3 γ τ s →
      s ^ 2 / (denominator_block γ τ).det ∈ S := by
    intro τ hτ s hs
    obtain ⟨h, h_infimum, hrel⟩ := infimum_related_value τ hτ
    have hd := det_bound_divisibility τ hτ
    have det_equals_h_sq : h ^ 2 = (denominator_block γ τ).det := h_infimum
    have height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0 := by
      rintro rfl
      exact hd (by rw [← det_equals_h_sq]; ring)
    set V : derivation_rank_kernel_structure g 2 → ℂ := fun c => theta_series_zero_linear_term 2 τ c with hV
    obtain ⟨c₀, hc₀⟩ := theta_function_nonvanishing_gaussian_theta_transformations g 2 (dvd_refl 2) two_pos τ hτ
    have hV0 : V ≠ 0 := fun h0 => hc₀ (congrFun h0 c₀)
    have h_quad_relation : T *ᵥ V = (s / h) • V := by
      ext c
      have e1 := hθ τ hτ s hs c
      have e2 := hrel c
      have e : ε c * s * V c = h * ζ c * V (σ c) := by
        rw [hV]; rw [← e1]; exact e2
      simp only [mulVec, dotProduct, hT, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff (hε0 c) height_bound_with_discriminant_height_and_lattice_definitions]
      linear_combination -e
    have existence_of_differentiable_determinant_function : (Matrix.scalar _ (s / h) - T) *ᵥ V = 0 := by
      have aeval_homogeneous_scalar_mul_polynomial_kernel_quotient : (Matrix.scalar (derivation_rank_kernel_structure g 2) (s / h)) *ᵥ V = (s / h) • V := by
        ext c; simp [Matrix.scalar_apply, mulVec_diagonal]
      rw [sub_mulVec, aeval_homogeneous_scalar_mul_polynomial_kernel_quotient, h_quad_relation, sub_self]
    have h_scalar_det_zero : (Matrix.scalar _ (s / h) - T).det = 0 :=
      (Matrix.exists_mulVec_eq_zero_iff).1 ⟨V, hV0, existence_of_differentiable_determinant_function⟩
    have bounded_integral_power_and_root : s / h ∈ T.charpoly.roots := by
      rw [Polynomial.mem_roots (T.charpoly_monic.ne_zero), Polynomial.IsRoot, eval_charpoly]
      exact h_scalar_det_zero
    have : s ^ 2 / (denominator_block γ τ).det = (s / h) ^ 2 := by
      rw [← det_equals_h_sq]; field_simp
    rw [this, hS]
    simp only [Finset.coe_sort_coe, Multiset.mem_toFinset, Multiset.mem_map, Finset.mem_coe]
    exact ⟨s / h, bounded_integral_power_and_root, rfl⟩
  have huniq : ∀ τ, symmetric_positive_definite_complex_matrix τ → ∀ s s', theta_transformation_property_gaussian_theta_transformations_3 γ τ s → theta_transformation_property_gaussian_theta_transformations_3 γ τ s' →
      s = s' := by
    intro τ hτ s s' hs hs'
    obtain ⟨c₀, hc₀⟩ := theta_function_nonvanishing_gaussian_theta_transformations g 2 (dvd_refl 2) two_pos τ hτ
    have e := (hθ τ hτ s hs c₀).symm.trans (hθ τ hτ s' hs' c₀)
    exact mul_left_cancel₀ (hε0 c₀) (mul_right_cancel₀ hc₀ e)
  set F : Matrix (Fin g) (Fin g) ℂ → ℂ := fun τ => if hτ : symmetric_positive_definite_complex_matrix τ then
    (symplectic_mod2_nonzero_theta_solution hγ h2 hτ).choose ^ 2 / (denominator_block γ τ).det else 0 with h_theta_zero_linear
  have hF : ∀ τ (hτ : symmetric_positive_definite_complex_matrix τ) s, theta_transformation_property_gaussian_theta_transformations_3 γ τ s →
      F τ = s ^ 2 / (denominator_block γ τ).det := by
    intro τ hτ s hs
    rw [h_theta_zero_linear]
    simp only [dif_pos hτ]
    rw [huniq τ hτ _ s (symplectic_mod2_nonzero_theta_solution hγ h2 hτ).choose_spec.2 hs]
  have hdc : Continuous fun τ => (denominator_block γ τ).det := by
    unfold denominator_block
    exact ((continuous_const.matrix_mul continuous_id).add continuous_const).matrix_det
  have hcont : ContinuousOn F {τ | symmetric_positive_definite_complex_matrix τ} := by
    intro τ₀ h_tau0_nonneg
    obtain ⟨c₀, hc₀⟩ := theta_function_nonvanishing_gaussian_theta_transformations g 2 (dvd_refl 2) two_pos τ₀ h_tau0_nonneg
    have h_continuous_theta : ContinuousOn (fun τ => theta_series_zero_linear_term 2 τ c₀) {τ | symmetric_positive_definite_complex_matrix τ} :=
      ((frame_function_analyticity_unconditional g 2).1 c₀).2.mono fun τ hτ => hermitian_positive_definite_implies_membership hτ
    have h_continuous_15 : ContinuousOn (fun τ => theta_series_zero_linear_term 2 (numerator_block γ τ) c₀) {τ | symmetric_positive_definite_complex_matrix τ} :=
      ((frame_function_analyticity_unconditional g 2).1 c₀).2.comp (continuous_on_symplectic_map hγ)
        fun τ hτ => hermitian_positive_definite_implies_membership (symplectic_action_well_definedness_instance g γ hγ τ hτ).2.1
    set G : Matrix (Fin g) (Fin g) ℂ → ℂ := fun τ =>
      (theta_series_zero_linear_term 2 (numerator_block γ τ) c₀ / (ε c₀ * theta_series_zero_linear_term 2 τ c₀)) ^ 2 /
        (denominator_block γ τ).det with h_zero
    have hG : ContinuousWithinAt G {τ | symmetric_positive_definite_complex_matrix τ} τ₀ :=
      (((h_continuous_15 τ₀ h_tau0_nonneg).div (continuousWithinAt_const.mul (h_continuous_theta τ₀ h_tau0_nonneg))
        (mul_ne_zero (hε0 c₀) hc₀)).pow 2).div hdc.continuousWithinAt (det_bound_divisibility τ₀ h_tau0_nonneg)
    have hFG : ∀ τ, symmetric_positive_definite_complex_matrix τ → theta_series_zero_linear_term 2 τ c₀ ≠ 0 → F τ = G τ := by
      intro τ hτ kernel_nonzero
      obtain ⟨s, -, hs⟩ := symplectic_mod2_nonzero_theta_solution hγ h2 hτ
      rw [hF τ hτ s hs, h_zero]
      simp only
      rw [hθ τ hτ s hs c₀]
      have hq : ε c₀ * s * theta_series_zero_linear_term 2 τ c₀ / (ε c₀ * theta_series_zero_linear_term 2 τ c₀) = s := by
        rw [div_eq_iff (mul_ne_zero (hε0 c₀) kernel_nonzero)]; ring
      rw [hq]
    have kernel_nonzero : ∀ᶠ τ in nhdsWithin τ₀ {τ | symmetric_positive_definite_complex_matrix τ}, theta_series_zero_linear_term 2 τ c₀ ≠ 0 :=
      (h_continuous_theta τ₀ h_tau0_nonneg).eventually (isOpen_compl_singleton.mem_nhds hc₀)
    have aeval_homogeneous_scaling_independence_valuation : F =ᶠ[nhdsWithin τ₀ {τ | symmetric_positive_definite_complex_matrix τ}] G := by
      filter_upwards [self_mem_nhdsWithin, kernel_nonzero] with τ hτ w_taylor_bound
      exact hFG τ hτ w_taylor_bound
    exact hG.congr_of_eventuallyEq aeval_homogeneous_scaling_independence_valuation (hFG τ₀ h_tau0_nonneg hc₀)
  have h_height_bound_18 : symmetric_positive_definite_complex_matrix (I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
    refine ⟨Matrix.isSymm_one.smul I, ?_⟩
    have h1 : (I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
      ext i j
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
    rw [h1]
    exact Matrix.PosDef.one
  have hmaps : Set.MapsTo F {τ | symmetric_positive_definite_complex_matrix τ} S := fun τ hτ => by
    obtain ⟨s, -, hs⟩ := symplectic_mod2_nonzero_theta_solution hγ h2 hτ
    rw [hF τ hτ s hs]
    exact complex_sign_to_zmod2 τ hτ s hs
  refine ⟨F (I • 1), fun τ hτ s hs => ?_⟩
  have hc := convex_set_of_condition.isPreconnected.constant_of_mapsTo h_finite_6.isDiscrete hcont hmaps hτ h_height_bound_18
  rw [← hc, hF τ hτ s hs, div_mul_cancel₀ _ (det_bound_divisibility τ hτ)]

end bounded_height_framework_2.gaussian_theta_transformations

