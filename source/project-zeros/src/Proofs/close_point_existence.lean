module
public import Proofs.divisor_existence_bound
public import Proofs.discriminant_quadratic_bound

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {n : ℕ} {T homogeneous_approximation h_lo_nonneg τ tau_val ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {approximation_step_frobenius_approximation_convergence : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → product_finite_type → 𝓞 L}
  {cN : Fin k → ℤ} {D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.W.M k}

open Classical in
theorem existence_of_close_point_with_bound (hI : sieve_data_structure_field_galois_approximation w ω n T homogeneous_approximation h_lo_nonneg τ tau_val ε e₁ R B j approximation_step_frobenius_approximation_convergence b k V cN D)
    (h3 : 3 * τ ≤ tau_val)
    {t : ℝ} (height_eq_one_when_in_ring : 1 ≤ t) (ht : t ≤ homogeneous_approximation) {Θ : Type} [Fintype Θ] (Z : product_finite_type → Θ) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z)
    (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T)) (κ : Θ → 𝓞 L)
    (hκ : probability_x (fun o => κ (Z o) ≠ V (some (.inr j)) o) ≤ tau_val / 3) (A₀ : Finset (σ₀ ⊕ σ₁))
    (h_is_integral_2 : .inr j ∉ A₀) (hA : ∀ γ ∈ A₀, measurable_wrt (V (some γ)) Z) :
    ∃ y : w.W.M.F, is_step_function_matrix_step_filtration_foundations y (ceiling_w_squared_T_squared homogeneous_approximation T) ∧ dist y (t.toNNReal • kernel_quotient_path_construction w.W Z) ≤ 3 ∧
      k * weighted_sum_with_integral n b j approximation_step_frobenius_approximation_convergence A₀ t - 2 * error_bound_expression_additive_combinatorics_sieve homogeneous_approximation T tau_val e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
        D.mk_step_function_data.local_energy_density (matrix_step_filtration_foundations.matrix_from_fin3 (OnePoint.infty : OnePoint L)) y (ceiling_w_squared_T_squared homogeneous_approximation T) := by
  obtain ⟨y, hyI, h_directed, h_y_pow_ne_zero, cl_plus_aj_bound⟩ := divisor_existence_bound.energy_increase_at_new_point hI h3 height_eq_one_when_in_ring ht Z one_point_weighted_sum_probabilistic_independence_bounds hΘ κ hκ A₀ h_is_integral_2 hA
  refine ⟨y, hyI, h_directed, ?_⟩
  have hap : ∀ v, D.g v 0 0 * matrix_step_filtration_foundations.matrix_from_fin3 (OnePoint.infty : OnePoint L) 0 1 ≠
      D.g v 0 1 * matrix_step_filtration_foundations.matrix_from_fin3 (OnePoint.infty : OnePoint L) 0 0 := by
    intro v
    simp [hI.hg v, toF, upper_unipotent_matrix_field_valuation_galois, matrix_step_filtration_foundations.matrix_from_fin3, Matrix.map_apply]
  let h_step_filtration : matrix_step_filtration_foundations.matrix_step_function_data_structure w.W.M (k + 1) :=
    { g := Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) L) D.g (matrix_step_filtration_foundations.matrix_from_fin3 OnePoint.infty)
      det := fun v => by
        induction v using Fin.lastCases with
        | last => simp [matrix_step_filtration_foundations.matrix_from_fin3, Matrix.det_fin_two]
        | cast v => simpa using D.det v
      reduced_matrix_construction := fun v u hvu => by
        induction v using Fin.lastCases with
        | last =>
          induction u using Fin.lastCases with
          | last => exact absurd rfl hvu
          | cast u =>
            simp only [Fin.snoc_last, Fin.snoc_castSucc]
            intro h
            exact hap u (by linear_combination -h)
        | cast v =>
          induction u using Fin.lastCases with
          | last => simpa using hap v
          | cast u =>
            simp only [Fin.snoc_castSucc]
            exact D.reduced_matrix_construction fun h => hvu (by rw [h])
      z := Fin.snoc (α := fun _ => w.W.M.F) D.z y
      R := Fin.snoc (α := fun _ => ℕ) D.R (ceiling_w_squared_T_squared homogeneous_approximation T)
      int := fun v => by
        induction v using Fin.lastCases with
        | last => simpa using hyI
        | cast v => simpa using D.int v }
  have hp : ((0 : L), (1 : L)) ≠ 0 := by simp
  have hci := discriminant_increment_inequality D h_step_filtration (fun v => by simp [h_step_filtration]) (fun v => by simp [h_step_filtration])
    (fun v => by simp [h_step_filtration]) hp
  have hg := cl_plus_aj_bound h_step_filtration (fun v => by simp [h_step_filtration]) (fun v => by simp [h_step_filtration]) (fun v => by simp [h_step_filtration])
    (by simp [h_step_filtration]) (by simp [h_step_filtration]) (by simp [h_step_filtration])
  have hgl : h_step_filtration.g (Fin.last k) = matrix_step_filtration_foundations.matrix_from_fin3 OnePoint.infty := by simp [h_step_filtration]
  have h_eval_vanishes : h_step_filtration.z (Fin.last k) = y := by simp [h_step_filtration]
  have radius_bound : h_step_filtration.R (Fin.last k) = ceiling_w_squared_T_squared homogeneous_approximation T := by simp [h_step_filtration]
  rw [hgl, h_eval_vanishes, radius_bound] at hci
  have hy0 : 0 ≤ norm_from_origin y ^ 2 := sq_nonneg _
  linarith

end additive_combinatorics_sieve.Field.field_galois_approximation
