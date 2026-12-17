module
public import Proofs.theta_transformation_psd

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.theta_deformation_limit

open Matrix Complex MvPolynomial Filter Topology

def matrix_add_imaginary_diagonal {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (j : Fin g) (y : ℝ) :
    Matrix (Fin g) (Fin g) ℂ :=
  τ + Matrix.single j j ((y : ℂ) * I)

def restrict_tuple_by_succ_above {g M : ℕ} (j : Fin (g + 1)) (c : derivation_rank_kernel_structure (g + 1) M) :
    derivation_rank_kernel_structure g M :=
  (c.1 ∘ j.succAbove, c.2 ∘ j.succAbove)

def submatrix_deletion {g : ℕ} (j : Fin (g + 1)) (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    Matrix (Fin g) (Fin g) ℂ :=
  τ.submatrix j.succAbove j.succAbove

theorem preserves_property_under_deformation {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ)
    (j : Fin g) {y : ℝ} (hy : 0 ≤ y) : symmetric_positive_definite_complex_matrix (matrix_add_imaginary_diagonal τ j y) := by
  classical
  refine ⟨?_, ?_⟩
  · unfold Matrix.IsSymm matrix_add_imaginary_diagonal
    rw [Matrix.transpose_add, Matrix.transpose_single, hτ.1.eq]
  · have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : (matrix_add_imaginary_diagonal τ j y).map Complex.im = τ.map Complex.im + Matrix.single j j y := by
      ext a b
      simp only [matrix_add_imaginary_diagonal, Matrix.map_apply, Matrix.add_apply, Matrix.single_apply,
        Complex.add_im]
      split_ifs <;> simp
    rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, ← Matrix.diagonal_single]
    refine hτ.2.add_posSemidef (Matrix.PosSemidef.diagonal fun i => ?_)
    by_cases h : i = j
    · subst h; simp [hy]
    · simp [h]

theorem unitary_of_special {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ) :
    τ ∈ positive_definite_imaginary_set g := by
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : (τ + τᵀ).map Complex.im = τ.map Complex.im + τ.map Complex.im := by
    rw [hτ.1.eq]
    ext a b
    simp
  show ((τ + τᵀ).map Complex.im).PosDef
  rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions]
  exact hτ.2.add hτ.2

theorem theta_transform_under_deformation {g : ℕ} (M : ℕ) (P : MvPolynomial (Fin g) ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (c : derivation_rank_kernel_structure g M) (n : Fin g → ℤ) (j : Fin g) (y : ℝ) :
    theta_summand_gaussian_theta_transformations_5 M P (matrix_add_imaginary_diagonal τ j y) c n =
      (Real.exp (-(Real.pi * y * ((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M) ^ 2)) : ℂ) *
        theta_summand_gaussian_theta_transformations_5 M P τ c n := by
  have key : linear_combination_sym c n ⬝ᵥ (matrix_add_imaginary_diagonal τ j y) *ᵥ linear_combination_sym c n =
      linear_combination_sym c n ⬝ᵥ τ *ᵥ linear_combination_sym c n + (y : ℂ) * I * linear_combination_sym c n j ^ 2 := by
    simp only [matrix_add_imaginary_diagonal, Matrix.add_mulVec, dotProduct_add]
    congr 1
    simp [Matrix.single_mulVec, dotProduct, Function.update_apply]
    ring
  have hu : linear_combination_sym c n j = (((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ) := by
    simp [linear_combination_sym]
  unfold theta_summand_gaussian_theta_transformations_5
  rw [key, hu, Complex.ofReal_exp]
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem sum_zero_iff_both_zero {g M : ℕ} (hM : 0 < M) (c : derivation_rank_kernel_structure g M)
    (n : Fin g → ℤ) (j : Fin g) :
    (n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M = 0 ↔ n j = 0 ∧ (c.1 j : ℕ) = 0 := by
  constructor
  · intro h
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    have hlt : ((c.1 j : ℕ) : ℝ) < M := by exact_mod_cast (c.1 j).isLt
    have h0 : (0 : ℝ) ≤ ((c.1 j : ℕ) : ℝ) := by positivity
    have h' : (n j : ℝ) * M + ((c.1 j : ℕ) : ℝ) = 0 := by
      field_simp at h
      linarith
    have hn1 : (n j : ℝ) ≤ 0 := by nlinarith
    have hn2 : (-1 : ℝ) < n j := by nlinarith
    have hn : n j = 0 := by
      have a1 : n j ≤ 0 := by exact_mod_cast hn1
      have a2 : -1 < n j := by exact_mod_cast hn2
      omega
    refine ⟨hn, ?_⟩
    rw [hn] at h'
    simp at h'
    exact_mod_cast h'
  · rintro ⟨h1, h2⟩
    simp [h1, h2]

theorem theta_series_limit_deformation (hS : local_uniform_bound_gaussian_theta_transformations) {g M : ℕ} (hM : 0 < M)
    (P : MvPolynomial (Fin g) ℂ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ)
    (c : derivation_rank_kernel_structure g M) (j : Fin g) :
    Tendsto (fun y : ℝ => generalized_theta_series_gaussian_theta_transformations M P (matrix_add_imaginary_diagonal τ j y) c) atTop
      (𝓝 (∑' n : Fin g → ℤ,
        if n j = 0 ∧ (c.1 j : ℕ) = 0 then theta_summand_gaussian_theta_transformations_5 M P τ c n else 0)) := by
  obtain ⟨U, hU, b, hb, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ := hS g M P τ (unitary_of_special hτ)
  have h_first_2 : τ ∈ U := mem_of_mem_nhds hU
  show Tendsto (fun y : ℝ => ∑' n, theta_summand_gaussian_theta_transformations_5 M P (matrix_add_imaginary_diagonal τ j y) c n) atTop _
  refine tendsto_tsum_of_dominated_convergence hb (fun n => ?_) ?_
  · simp only [theta_transform_under_deformation]
    split_ifs with h
    · have h0 : (n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M = 0 := (sum_zero_iff_both_zero hM c n j).2 h
      simp only [h0]
      simp
    · have h0 : (n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M ≠ 0 := fun h' =>
        h ((sum_zero_iff_both_zero hM c n j).1 h')
      have hpos : 0 < Real.pi * ((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M) ^ 2 := by positivity
      have hlim : Tendsto (fun y : ℝ => Real.exp (-(Real.pi * y *
          ((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M) ^ 2))) atTop (𝓝 0) := by
        have := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hpos)
        refine this.congr (fun y => ?_)
        simp only [Function.comp_apply, id]
        ring_nf
      have := ((Complex.continuous_ofReal.tendsto 0).comp hlim).mul_const
        (theta_summand_gaussian_theta_transformations_5 M P τ c n)
      simpa using this
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy n
    rw [theta_transform_under_deformation, norm_mul]
    refine le_trans ?_ (homogeneous_poly_eval_bound_galois_valuation_analytic_structure τ h_first_2 c n)
    have h1 : ‖((Real.exp (-(Real.pi * y * ((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M) ^ 2)) : ℝ) : ℂ)‖
        ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      rw [Real.exp_le_one_iff]
      have : 0 ≤ Real.pi * y * ((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M) ^ 2 := by positivity
      linarith
    calc _ ≤ 1 * ‖theta_summand_gaussian_theta_transformations_5 M P τ c n‖ := by gcongr
      _ = _ := one_mul _

theorem projection_compatibility_theta_deformation_limit {g M : ℕ} (c : derivation_rank_kernel_structure (g + 1) M) (j : Fin (g + 1))
    (hc : (c.1 j : ℕ) = 0) (n : Fin g → ℤ) :
    linear_combination_sym c (Fin.insertNth j 0 n) = Fin.insertNth j 0 (linear_combination_sym (restrict_tuple_by_succ_above j c) n) := by
  funext i
  induction i using Fin.succAboveCases j with
  | x => simp [linear_combination_sym, hc]
  | p k => simp [linear_combination_sym, restrict_tuple_by_succ_above]

theorem theta_factorization_at_zero_theta_deformation_limit {g M : ℕ} (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ)
    (c : derivation_rank_kernel_structure (g + 1) M) (j : Fin (g + 1)) (hc : (c.1 j : ℕ) = 0) (n : Fin g → ℤ) :
    theta_summand_gaussian_theta_transformations_5 M 1 τ c (Fin.insertNth j 0 n) =
      theta_summand_gaussian_theta_transformations_5 M 1 (submatrix_deletion j τ) (restrict_tuple_by_succ_above j c) n := by
  set u := linear_combination_sym (restrict_tuple_by_succ_above j c) n with hu
  have h1 : (Fin.insertNth j 0 u : Fin (g + 1) → ℂ) ⬝ᵥ τ *ᵥ Fin.insertNth j 0 u =
      u ⬝ᵥ submatrix_deletion j τ *ᵥ u := by
    simp only [dotProduct, mulVec, Fin.sum_univ_succAbove _ j, Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove, zero_mul, mul_zero, zero_add, submatrix_deletion, submatrix_apply]
  have h2 : (Fin.insertNth j 0 u : Fin (g + 1) → ℂ) ⬝ᵥ (fun i => ((c.2 i : ℕ) : ℂ) / M) =
      u ⬝ᵥ fun i => (((restrict_tuple_by_succ_above j c).2 i : ℕ) : ℂ) / M := by
    simp only [dotProduct, Fin.sum_univ_succAbove _ j, Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove, zero_mul, zero_add, restrict_tuple_by_succ_above, Function.comp_apply]
  unfold theta_summand_gaussian_theta_transformations_5
  rw [projection_compatibility_theta_deformation_limit c j hc n, ← hu, h1, h2]
  simp

theorem theta_series_factorization_at_zero {g M : ℕ} (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ)
    (c : derivation_rank_kernel_structure (g + 1) M) (j : Fin (g + 1)) (hc : (c.1 j : ℕ) = 0) :
    (∑' n : Fin (g + 1) → ℤ, if n j = 0 ∧ (c.1 j : ℕ) = 0 then theta_summand_gaussian_theta_transformations_5 M 1 τ c n else 0) =
      generalized_theta_series_gaussian_theta_transformations M 1 (submatrix_deletion j τ) (restrict_tuple_by_succ_above j c) := by
  have hinj : Function.Injective (fun n : Fin g → ℤ => (Fin.insertNth j 0 n : Fin (g + 1) → ℤ)) :=
    fun n m h => by simpa using congrArg (Fin.removeNth j) h
  rw [← hinj.tsum_eq]
  · unfold generalized_theta_series_gaussian_theta_transformations
    congr 1
    funext n
    simp only [Fin.insertNth_apply_same, true_and, hc, ite_true]
    exact theta_factorization_at_zero_theta_deformation_limit τ c j hc n
  · intro n hn
    have h0 : n j = 0 := by
      by_contra h
      exact hn (by simp [h])
    exact ⟨Fin.removeNth j n, by simp [← h0]⟩

theorem limit_of_deformed_theta_sum (hS : local_uniform_bound_gaussian_theta_transformations)
    (hD : theta_series_special_values_gaussian_theta_transformations_3) {g M : ℕ} (hM : 0 < M) {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ}
    (hτ : symmetric_positive_definite_complex_matrix τ) (j : Fin (g + 1)) (c : derivation_rank_kernel_structure (g + 1) M) :
    Tendsto (fun y : ℝ => theta_series_zero_linear_term M (matrix_add_imaginary_diagonal τ j y) c) atTop
      (𝓝 (if (c.1 j : ℕ) = 0 then theta_series_zero_linear_term M (submatrix_deletion j τ) (restrict_tuple_by_succ_above j c) else 0)) := by
  have h := theta_series_limit_deformation hS hM 1 hτ c j
  simp only [← (hD _ _ _ _).1] at h
  by_cases hc : (c.1 j : ℕ) = 0
  · simp only [hc, ↓reduceIte]
    rw [(hD _ _ _ _).1, ← theta_series_factorization_at_zero τ c j hc]
    exact h
  · simp only [hc, ↓reduceIte]
    simpa [hc] using h

theorem frame_function_limit_zero (hS : local_uniform_bound_gaussian_theta_transformations)
    (hD : theta_series_special_values_gaussian_theta_transformations_3) {g M : ℕ} (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : symmetric_positive_definite_complex_matrix τ) (j : Fin g) (f : Frame g M) :
    Tendsto (fun y : ℝ => extended_frame_determinant M (matrix_add_imaginary_diagonal τ j y) f) atTop (𝓝 0) := by
  classical
  set S : MvPolynomial (Fin g) ℂ → derivation_rank_kernel_structure g M → ℂ := fun P c =>
    ∑' n : Fin g → ℤ, if n j = 0 ∧ (c.1 j : ℕ) = 0 then theta_summand_gaussian_theta_transformations_5 M P τ c n else 0
      with h_s_def_3
  set A : Matrix (Option (upper_triangle_indices g)) (Option (upper_triangle_indices g)) ℂ :=
    Matrix.of fun s t => t.elim (S 1 (f s)) fun p => S (X p.1.1 * X p.1.2) (f s) with ha_def_2
  have h_poly_coeff_nonneg : A.det = 0 := by
    apply Matrix.det_eq_zero_of_column_eq_zero (some ⟨(j, j), le_rfl⟩)
    intro s
    simp only [ha_def_2, Matrix.of_apply, Option.elim_some, h_s_def_3]
    refine (tsum_congr fun n => ?_).trans tsum_zero
    split_ifs with h
    · simp [theta_summand_gaussian_theta_transformations_5, linear_combination_sym, h.1, h.2]
    · rfl
  have h_p_divides : ∀ s t, Tendsto (fun y : ℝ => (Matrix.of fun s t : Option (upper_triangle_indices g) =>
      t.elim (theta_series_zero_linear_term M (matrix_add_imaginary_diagonal τ j y) (f s)) fun p =>
        theta_derivative_in_modular_direction M (matrix_add_imaginary_diagonal τ j y) (f s) p) s t) atTop (𝓝 (A s t)) := by
    intro s t
    cases t with
    | none =>
      simp only [ha_def_2, Matrix.of_apply, Option.elim_none]
      refine (theta_series_limit_deformation hS hM 1 hτ (f s) j).congr' ?_
      filter_upwards with y
      exact ((hD g M _ (f s)).1).symm
    | some p =>
      simp only [ha_def_2, Matrix.of_apply, Option.elim_some]
      refine (theta_series_limit_deformation hS hM _ hτ (f s) j).congr' ?_
      filter_upwards [eventually_ge_atTop 0] with y hy
      exact ((hD g M _ (f s)).2 (unitary_of_special (preserves_property_under_deformation hτ j hy)) p).symm
  rw [← h_poly_coeff_nonneg]
  simp only [extended_frame_determinant, Matrix.det_apply]
  refine tendsto_finsetSum _ fun e _ => ?_
  exact (tendsto_finsetProd _ fun i _ => h_p_divides (e i) i).const_smul _

def evaluation_map_reduced {g M : ℕ} (j : Fin (g + 1))
    (σ : derivation_rank_kernel_structure (g + 1) M ≃ derivation_rank_kernel_structure (g + 1) M) (ζ : derivation_rank_kernel_structure (g + 1) M → ℂ)
    (τ' : Matrix (Fin g) (Fin g) ℂ) : derivation_rank_kernel_structure (g + 1) M ⊕ Frame (g + 1) M → ℂ :=
  Sum.elim (fun c => ζ c * if ((σ c).1 j : ℕ) = 0 then
    theta_series_zero_linear_term M τ' (restrict_tuple_by_succ_above j (σ c)) else 0) fun _ => 0

theorem aeval_limit_under_deformation (hS : local_uniform_bound_gaussian_theta_transformations) (hD : theta_series_special_values_gaussian_theta_transformations_3)
    {g M : ℕ} (hM : 0 < M) {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ)
    (j : Fin (g + 1)) (σ : derivation_rank_kernel_structure (g + 1) M ≃ derivation_rank_kernel_structure (g + 1) M)
    (ζ : derivation_rank_kernel_structure (g + 1) M → ℂ)
    (G : MvPolynomial (derivation_rank_kernel_structure (g + 1) M ⊕ Frame (g + 1) M) ℂ) :
    Tendsto (fun y : ℝ => aeval (theta_transformed σ ζ (matrix_add_imaginary_diagonal τ j y)) G) atTop
      (𝓝 (aeval (evaluation_map_reduced j σ ζ (submatrix_deletion j τ)) G)) := by
  have ratio_le_sum_cross : Tendsto (fun y : ℝ => theta_transformed σ ζ (matrix_add_imaginary_diagonal τ j y)) atTop
      (𝓝 (evaluation_map_reduced j σ ζ (submatrix_deletion j τ))) := by
    rw [tendsto_pi_nhds]
    rintro (c | f)
    · simp only [theta_transformed, evaluation_map_reduced, Sum.elim_inl]
      exact (limit_of_deformed_theta_sum hS hD hM hτ j (σ c)).const_mul (ζ c)
    · simp only [theta_transformed, evaluation_map_reduced, Sum.elim_inr]
      simpa using (frame_function_limit_zero hS hD hM hτ j (fun s => σ (f s))).const_mul
        (∏ s, ζ (f s))
  exact ((MvPolynomial.continuous_eval (p := G)).tendsto _).comp ratio_le_sum_cross

theorem submatrix_preserves_property_theta_deformation_limit {g : ℕ} (j : Fin (g + 1))
    {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ) : symmetric_positive_definite_complex_matrix (submatrix_deletion j τ) := by
  refine ⟨hτ.1.submatrix _, ?_⟩
  have : (submatrix_deletion j τ).map Complex.im = (τ.map Complex.im).submatrix j.succAbove j.succAbove := by
    ext a b
    simp [submatrix_deletion]
  rw [this]
  exact hτ.2.submatrix (Fin.succAbove_right_injective)

end bounded_height_framework_2.gaussian_theta_transformations.theta_deformation_limit
