import Proofs.scheme_ideal_approximation

noncomputable section

namespace bounded_height_framework_2.main_multivariable_approximation.frame_polynomial_evaluation

open bounded_height_framework_2.main_multivariable_approximation

theorem norm_sq_nonneg_frame_polynomial_evaluation {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ squared_norm_vector v :=
  Finset.sum_nonneg fun i _ => by positivity

theorem bilinear_form_expansion_frame_polynomial_evaluation {k N : ℕ} (l : Fin N → (Fin k → Fin N) → ℂ) (y : Fin N → ℂ)
    (B : Fin k → Fin N → ℂ) :
    swap_properties l y B = ∑ p : Fin N × (Fin k → Fin N), l p.1 p.2 * (y p.1 * det_update_col_def B p.2) := by
  simp only [swap_properties, Fintype.sum_prod_type]

theorem norm_product_as_sum {k N : ℕ} (y : Fin N → ℂ) (B : Fin k → Fin N → ℂ) :
    squared_norm_vector y * squared_norm_vector (det_update_col_def B) = ∑ p : Fin N × (Fin k → Fin N), ‖y p.1 * det_update_col_def B p.2‖ ^ 2 := by
  simp only [squared_norm_vector, Fintype.sum_prod_type, Finset.sum_mul_sum, norm_mul, mul_pow]

theorem cauchy_schwarz_bilinear_frame_polynomial_evaluation {k N : ℕ} (l : Fin N → (Fin k → Fin N) → ℂ) (y : Fin N → ℂ)
    (B : Fin k → Fin N → ℂ) :
    ‖swap_properties l y B‖ ^ 2 ≤
      (∑ p : Fin N × (Fin k → Fin N), ‖l p.1 p.2‖ ^ 2) * (squared_norm_vector y * squared_norm_vector (det_update_col_def B)) := by
  rw [bilinear_form_expansion_frame_polynomial_evaluation, norm_product_as_sum]
  calc ‖∑ p : Fin N × (Fin k → Fin N), l p.1 p.2 * (y p.1 * det_update_col_def B p.2)‖ ^ 2
      ≤ (∑ p : Fin N × (Fin k → Fin N), ‖l p.1 p.2‖ * ‖y p.1 * det_update_col_def B p.2‖) ^ 2 := by
        gcongr
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        simp only [norm_mul]
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem linear_independent_from_nonvanishing (hG : weight_bound_properties) {n M : ℕ}
    {c : Fin (M + 1) → (Fin (n + 1) → Fin (M + 1)) → ℂ} {y : complex_vector_main_multivariable_approximation (M + 1)}
    {row_at_label : Fin (n + 1) → complex_vector_main_multivariable_approximation (M + 1)}
    (h : swap_properties c y row_at_label ≠ 0) : LinearIndependent ℂ row_at_label := by
  obtain ⟨hfac, hli, -⟩ := (hG (M + 1) (n + 1)).1 row_at_label
  by_contra hind
  have hg : quadratic_form_entry row_at_label ≤ 0 := not_lt.mp fun h' => hind (hli.mp h')
  have hm : squared_norm_vector (det_update_col_def row_at_label) = 0 := by
    refine le_antisymm ?_ (norm_sq_nonneg_frame_polynomial_evaluation _)
    rw [← hfac]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hg
  have hz : ∀ α, det_update_col_def row_at_label α = 0 := by
    intro α
    unfold squared_norm_vector at hm
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).mp hm α
      (Finset.mem_univ _)
    simpa using this
  exact h (by simp [swap_properties, hz])

theorem bounded_coefficient_product_inequality (hG : weight_bound_properties) {n M : ℕ}
    (c : Fin (n + 1) → Fin (M + 1) → (Fin (n + 1) → Fin (M + 1)) → ℂ)
    (B : Fin (M + 1) → (Fin (n + 1) → Fin (M + 1)) → ℝ) :
    ∃ B' : ℝ, ∀ (y : complex_vector_main_multivariable_approximation (M + 1)) (row_at_label : Fin (n + 1) → complex_vector_main_multivariable_approximation (M + 1)) (v : complex_vector_main_multivariable_approximation (n + 1))
      (z : ℂ),
      v 0 = 1 → (∀ i, swap_properties (c i) y row_at_label = v i * z) →
      (∀ a α, ‖y a * det_update_col_def row_at_label α‖ ^ 2 ≤ B a α * squared_norm_vector fun i => v i * z) →
      squared_norm_vector y * quadratic_form_entry row_at_label ≤ B' * (‖swap_properties (c 0) y row_at_label‖ ^ 2 * squared_norm_vector v) ∧
        ‖swap_properties (c 0) y row_at_label‖ ^ 2 * squared_norm_vector v ≤ B' * (squared_norm_vector y * quadratic_form_entry row_at_label) := by
  refine ⟨max (∑ p : Fin (M + 1) × (Fin (n + 1) → Fin (M + 1)), |B p.1 p.2|)
    ((∑ i, ∑ p : Fin (M + 1) × (Fin (n + 1) → Fin (M + 1)), ‖c i p.1 p.2‖ ^ 2) *
      ((n + 1).factorial : ℝ)), ?_⟩
  intro y row_at_label v z cons_le_sum_pairs hc hB
  obtain ⟨hfac, -, -⟩ := (hG (M + 1) (n + 1)).1 row_at_label
  have hK : (1 : ℝ) ≤ ((n + 1).factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hz : swap_properties (c 0) y row_at_label = z := by rw [hc 0, cons_le_sum_pairs, one_mul]
  have h_val_bound_5 : squared_norm_vector (fun i => v i * z) = ‖z‖ ^ 2 * squared_norm_vector v := by
    simp only [squared_norm_vector, norm_mul, mul_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hS : squared_norm_vector y * squared_norm_vector (det_update_col_def row_at_label) = ((n + 1).factorial : ℝ) * (squared_norm_vector y * quadratic_form_entry row_at_label) := by
    rw [← hfac]; ring
  have hy := norm_sq_nonneg_frame_polynomial_evaluation y
  have gram_det_result : 0 ≤ quadratic_form_entry row_at_label := by
    by_contra hneg
    have := mul_neg_of_pos_of_neg (by positivity : (0 : ℝ) < ((n + 1).factorial : ℝ))
      (not_le.mp hneg)
    rw [hfac] at this
    linarith [norm_sq_nonneg_frame_polynomial_evaluation (det_update_col_def row_at_label)]
  have hX : 0 ≤ ‖z‖ ^ 2 * squared_norm_vector v := mul_nonneg (by positivity) (norm_sq_nonneg_frame_polynomial_evaluation v)
  rw [hz]
  constructor
  · have h1 : squared_norm_vector y * squared_norm_vector (det_update_col_def row_at_label) ≤
        (∑ p : Fin (M + 1) × (Fin (n + 1) → Fin (M + 1)), |B p.1 p.2|) * (‖z‖ ^ 2 * squared_norm_vector v) := by
      rw [norm_product_as_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun p _ => (hB p.1 p.2).trans ?_
      rw [h_val_bound_5]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) hX
    calc squared_norm_vector y * quadratic_form_entry row_at_label ≤ ((n + 1).factorial : ℝ) * (squared_norm_vector y * quadratic_form_entry row_at_label) :=
          le_mul_of_one_le_left (mul_nonneg hy gram_det_result) hK
      _ = squared_norm_vector y * squared_norm_vector (det_update_col_def row_at_label) := hS.symm
      _ ≤ _ := h1
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hX
  · have hsum : squared_norm_vector (fun i => v i * z) = ∑ i, ‖swap_properties (c i) y row_at_label‖ ^ 2 := by simp only [squared_norm_vector, hc]
    have h2 : ‖z‖ ^ 2 * squared_norm_vector v ≤
        (∑ i, ∑ p : Fin (M + 1) × (Fin (n + 1) → Fin (M + 1)), ‖c i p.1 p.2‖ ^ 2)      *
          (squared_norm_vector y * squared_norm_vector (det_update_col_def row_at_label)) := by
      rw [← h_val_bound_5, hsum, Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => cauchy_schwarz_bilinear_frame_polynomial_evaluation (c i) y row_at_label
    calc ‖z‖ ^ 2 * squared_norm_vector v ≤ _ := h2
      _ = ((∑ i, ∑ p : Fin (M + 1) × (Fin (n + 1) → Fin (M + 1)), ‖c i p.1 p.2‖        ^ 2) *
            ((n + 1).factorial : ℝ)) * (squared_norm_vector y * quadratic_form_entry row_at_label) := by
          rw [hS]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hy gram_det_result)

end bounded_height_framework_2.main_multivariable_approximation.frame_polynomial_evaluation
