import Proofs.siegel_lattice_approximation
import Proofs.hypotheses_bundle_proof
import Proofs.homogeneous_poly_hypothesis

open scoped NNReal BigOperators

noncomputable section

namespace multivariate_polynomial_homogeneous.lattice_approximation

open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space

private lemma power_bound_by_log_exp {P : ℕ} (hP : 0 < P) (n : ℕ) {l : ℝ} (h : Real.log P ≤ l) :
    (P : ℝ) ^ n ≤ Real.exp (n * l) := by
  rw [← Real.exp_log (Nat.cast_pos.2 hP), ← Real.exp_nat_mul]
  gcongr

def shifted_evaluation_property : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → integer_field_index) (z : σ → ℝ) (π : ℝ),
    gaussian_tail_bound_condition_multivariate_polynomial_homogeneous Z z π → siegel_lemma_approximation_property S Z (π + ∑ α, 2 * Real.exp (n * S.homog_poly_degree - z α)) 0

theorem shifted_evaluation_property_holds : shifted_evaluation_property := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h_prop, obtain_destructured, -⟩ := main_hypothesis_holds_multivariate_polynomial_homogeneous_3
  intro A d n S σ _ _ Z z π morphism_evaluation_at_points
  refine ⟨∅, by simp, fun P hP _ => ?_⟩
  have hq : ∀ α : σ, 1 ≤ (fun _ => (P : ℕ) ^ n) α := fun _ => Nat.one_le_pow _ _ P.2.pos
  obtain ⟨E, hE⟩ := obtain_destructured _ Z _ morphism_evaluation_at_points.1 (h_prop Z z π morphism_evaluation_at_points _ hq)
  refine ⟨E, hE.1, hE.2.trans ?_⟩
  gcongr with α
  split_ifs
  · positivity
  · rw [Real.exp_sub, ← mul_div_assoc]
    gcongr
    push_cast
    exact power_bound_by_log_exp P.2.pos n (S.prime_factor_log_bound P hP).2

def swap_update_property : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → integer_field_index) (p m : ℝ) (α γ : σ) (β χ : ℤ) (T : ℝ),
    siegel_lemma_approximation_property S Z p m → α ≠ γ → β ≠ 0 → |(β : ℝ)| ≤ Real.exp T →
        siegel_lemma_approximation_property S (linear_combination_update_multivariate_polynomial_homogeneous Z α γ β χ) p (m + 2 * T)

theorem base_case_swap_update : swap_update_property := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_degree_bound_9, -⟩ := main_hypothesis_holds_multivariate_polynomial_homogeneous_3
  obtain ⟨-, -, -, -, -, -, -, h_approx_monotone, hAnd, -, -, -, -, last_hypothesis, -⟩ := hypotheses_bundle_holds
  intro A d n S σ _ _ Z p m α γ β χ T morphism_evaluation_at_points hαγ hβ hT
  refine h_approx_monotone S _ _ _ _ (hAnd S _ _ _ _ morphism_evaluation_at_points (last_hypothesis S β T hβ hT)) le_rfl ?_
  rintro P - ⟨⟨E, hE⟩, -, hu⟩
  exact ⟨_, h_degree_bound_9 _ Z E p α γ β χ hE hαγ hu⟩

def sieve_summation_additivity : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      {τ : Type} [Fintype τ] [DecidableEq τ] (Z : σ → integer_field_index) (p m m' : ℝ) (M : Matrix τ σ ℤ),
    siegel_lemma_approximation_property S Z p m →
        S.def_finite_exception_set m'
        (fun P => Function.Surjective (M.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ n))).mulVec) →
    siegel_lemma_approximation_property S (fun β ω => ∑ α, M β α * Z α ω) p (m + m')

theorem sieve_summation_additivity_holds : sieve_summation_additivity := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_homogeneous_in_ideal, -⟩ := main_hypothesis_holds_multivariate_polynomial_homogeneous_3
  obtain ⟨-, -, -, -, -, -, -, h_approx_monotone, hAnd, -⟩ := hypotheses_bundle_holds
  intro A d n S σ _ _ τ _ _ Z p m m' M morphism_evaluation_at_points hM
  refine h_approx_monotone S _ _ _ _ (hAnd S _ _ _ _ morphism_evaluation_at_points hM) le_rfl ?_
  rintro P - ⟨⟨E, hE⟩, hs⟩
  let Φ := (M.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ n))).mulVecLin.toAddMonoidHom
  refine ⟨_, h_homogeneous_in_ideal _ Z E p _ Φ hE hs fun ω => ?_⟩
  funext β
  simp [Φ, Matrix.mulVec, dotProduct]

private lemma exponential_sum_bound_lattice_approximation {σ : Type} [Fintype σ] {n : ℕ} {J t : ℝ} {z : σ → ℝ}
    (left_kernel_of_one_minus_eps : 20 ≤ J) (nonvanishing_log_representation : Real.log J ≤ t) (ht : 11 * (n : ℝ) + 20 ≤ t) (hz : ∀ α, t ^ 2 ≤ z α)
    (hcard : (Fintype.card σ : ℝ) ≤ J) :
    ∑ α, 2 * Real.exp (n * (11 * t) - z α) ≤ J⁻¹ := by
  have j_squared_eq_neg_one : 0 < J := by linarith
  have h_log_norm_eq : 0 ≤ Real.log J := Real.log_nonneg (by linarith)
  have log_height_bound (α : σ) : 2 * Real.exp (n * (11 * t) - z α) ≤ 2 * (J ^ 3)⁻¹ := by
    rw [← Real.exp_log (pow_pos j_squared_eq_neg_one 3), ← Real.exp_neg]
    gcongr
    rw [Real.log_pow]
    push_cast
    nlinarith [hz α, mul_nonneg (h_log_norm_eq.trans nonvanishing_log_representation) (by linarith : (0 : ℝ) ≤ t - 11 * n - 20)]
  calc ∑ α, 2 * Real.exp (n * (11 * t) - z α)
      ≤ Fintype.card σ * (2 * (J ^ 3)⁻¹) := by
        have h := Finset.sum_le_card_nsmul Finset.univ _ _ fun α _ => log_height_bound α
        rwa [Finset.card_univ, nsmul_eq_mul] at h
    _ ≤ J * (2 * (J ^ 3)⁻¹) := by gcongr
    _ = 2 / J * J⁻¹ := by field_simp
    _ ≤ J⁻¹ := mul_le_of_le_one_left (by positivity) ((div_le_one j_squared_eq_neg_one).2 (by linarith))

def sieve_error_bound_lattice_approximation : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (b C : ℕ) (J t : ℝ) (Z : σ → integer_field_index) (z : σ → ℝ) (π : ℝ),
    structure_main_hypotheses_multivariate_polynomial_homogeneous S b J t → growth_conditions n b C S.degree_bound_formula_smooth_frame_approximation_height_bounds J t → gaussian_tail_bound_condition_multivariate_polynomial_homogeneous Z z π → (∀ α, t
        ^ 2 ≤ z α) → (Fintype.card σ : ℝ) ≤ J →
    siegel_lemma_approximation_property S Z (π + J⁻¹) 0

theorem sieve_error_bound_holds_lattice_approximation : sieve_error_bound_lattice_approximation := by
  intro A d n S σ _ _ b C J t Z z π hS h_growth_conditions morphism_evaluation_at_points hz hcard
  have hsum := exponential_sum_bound_lattice_approximation h_growth_conditions.j_lower_bound_2 h_growth_conditions.log2_le_level h_growth_conditions.growth_bound.2.1 hz hcard
  rw [← hS.homog_poly_degree] at hsum
  obtain ⟨B, hB, hE⟩ := shifted_evaluation_property_holds S Z z π morphism_evaluation_at_points
  refine ⟨B, hB, fun P hP theta_in_nonunits => ?_⟩
  obtain ⟨E, hE⟩ := hE P hP theta_in_nonunits
  exact ⟨E, hE.1, hE.2.trans (by linarith)⟩

end multivariate_polynomial_homogeneous.lattice_approximation
