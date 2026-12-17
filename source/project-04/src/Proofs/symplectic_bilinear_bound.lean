import Proofs.cone_existence_chain

noncomputable section

namespace bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain.frame_polynomial_evaluation

theorem norm_sq_nonneg_norm_sq_properties_and_scaling {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ squared_norm_sum_main_multivariable_approximation v :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem bilinear_form_expansion_frame_polynomial_evaluation {r N Q : ℕ} (l : Fin N → (Fin r → Fin Q) → ℂ) (y : Fin N → ℂ)
    (B : Fin r → Fin Q → ℂ) :
    swap_properties l y B = ∑ p : Fin N × (Fin r → Fin Q), l p.1 p.2 * (y p.1 * reindexed_matrix_det B p.2) := by
  simp only [swap_properties, Fintype.sum_prod_type]

theorem norm_product_as_sum {r N Q : ℕ} (y : Fin N → ℂ) (B : Fin r → Fin Q → ℂ) :
    squared_norm_sum_main_multivariable_approximation y * squared_norm_sum_main_multivariable_approximation (reindexed_matrix_det B) = ∑ p : Fin N × (Fin r → Fin Q), ‖y p.1 * reindexed_matrix_det B p.2‖ ^ 2 := by
  simp only [squared_norm_sum_main_multivariable_approximation, Fintype.sum_prod_type, Finset.sum_mul_sum, norm_mul, mul_pow]

theorem cauchy_schwarz_bilinear_frame_polynomial_evaluation {r N Q : ℕ} (l : Fin N → (Fin r → Fin Q) → ℂ) (y : Fin N → ℂ)
    (B : Fin r → Fin Q → ℂ) :
    ‖swap_properties l y B‖ ^ 2 ≤
      (∑ p : Fin N × (Fin r → Fin Q), ‖l p.1 p.2‖ ^ 2) * (squared_norm_sum_main_multivariable_approximation y * squared_norm_sum_main_multivariable_approximation (reindexed_matrix_det B)) := by
  rw [bilinear_form_expansion_frame_polynomial_evaluation, norm_product_as_sum]
  calc ‖∑ p : Fin N × (Fin r → Fin Q), l p.1 p.2 * (y p.1 * reindexed_matrix_det B p.2)‖ ^ 2
      ≤ (∑ p : Fin N × (Fin r → Fin Q), ‖l p.1 p.2‖ * ‖y p.1 * reindexed_matrix_det B p.2‖) ^ 2 := by
        gcongr
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        simp only [norm_mul]
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem nonzero_column_implies_independence (hG : weight_bound_properties) {r Q : ℕ} {B : Fin r → complex_vector_main_multivariable_approximation Q}
    {α : Fin r → Fin Q} (h : reindexed_matrix_det B α ≠ 0) : LinearIndependent ℂ B := by
  obtain ⟨hfac, hli, -⟩ := (hG Q r).1 B
  refine hli.1 ?_
  have hpos : 0 < squared_norm_sum_main_multivariable_approximation (reindexed_matrix_det B) :=
    lt_of_lt_of_le (pow_pos (norm_pos_iff.2 h) 2)
      (Finset.single_le_sum (f := fun β => ‖reindexed_matrix_det B β‖ ^ 2) (fun _ _ => by positivity)
        (Finset.mem_univ α))
  rw [← hfac] at hpos
  exact pos_of_mul_pos_right hpos (by positivity)

theorem linear_independent_from_nonvanishing (hG : weight_bound_properties) {r N Q : ℕ}
    {c : Fin N → (Fin r → Fin Q) → ℂ} {y : complex_vector_main_multivariable_approximation N} {B : Fin r → complex_vector_main_multivariable_approximation Q}
    (h : swap_properties c y B ≠ 0) : LinearIndependent ℂ B := by
  by_contra hind
  have hz : ∀ α, reindexed_matrix_det B α = 0 := fun α =>
    by_contra fun hα => hind (nonzero_column_implies_independence hG hα)
  exact h (by simp [swap_properties, hz])

theorem bounded_coefficient_product_inequality (hG : weight_bound_properties) {n M Q : ℕ}
    (c : Fin (n + 1) → Fin (M + 1) → (Fin (n + 1) → Fin Q) → ℂ)
    (B : Fin (M + 1) → (Fin (n + 1) → Fin Q) → ℝ) :
    ∃ B' : ℝ, ∀ (y : complex_vector_main_multivariable_approximation (M + 1)) (prodLift_x : Fin (n + 1) → complex_vector_main_multivariable_approximation Q) (v : complex_vector_main_multivariable_approximation (n + 1)) (z : ℂ),
      v 0 = 1 → (∀ i, swap_properties (c i) y prodLift_x = v i * z) →
      (∀ a α, ‖y a * reindexed_matrix_det prodLift_x α‖ ^ 2 ≤ B a α * squared_norm_sum_main_multivariable_approximation fun i => v i * z) →
      squared_norm_sum_main_multivariable_approximation y * gram_matrix_of_function prodLift_x ≤ B' * (‖swap_properties (c 0) y prodLift_x‖ ^ 2 * squared_norm_sum_main_multivariable_approximation v) ∧
        ‖swap_properties (c 0) y prodLift_x‖ ^ 2 * squared_norm_sum_main_multivariable_approximation v ≤ B' * (squared_norm_sum_main_multivariable_approximation y * gram_matrix_of_function prodLift_x) := by
  refine ⟨max (∑ p : Fin (M + 1) × (Fin (n + 1) → Fin Q), |B p.1 p.2|)
    ((∑ i, ∑ p : Fin (M + 1) × (Fin (n + 1) → Fin Q), ‖c i p.1 p.2‖ ^ 2) *
      ((n + 1).factorial : ℝ)), ?_⟩
  intro y prodLift_x v z cons_le_sum_pairs hc hB
  obtain ⟨hfac, -, -⟩ := (hG Q (n + 1)).1 prodLift_x
  have hK : (1 : ℝ) ≤ ((n + 1).factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hz : swap_properties (c 0) y prodLift_x = z := by rw [hc 0, cons_le_sum_pairs, one_mul]
  have h_val_bound_7 : squared_norm_sum_main_multivariable_approximation (fun i => v i * z) = ‖z‖ ^ 2 * squared_norm_sum_main_multivariable_approximation v := by
    simp only [squared_norm_sum_main_multivariable_approximation, norm_mul, mul_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hS : squared_norm_sum_main_multivariable_approximation y * squared_norm_sum_main_multivariable_approximation (reindexed_matrix_det prodLift_x) = ((n + 1).factorial : ℝ) * (squared_norm_sum_main_multivariable_approximation y * gram_matrix_of_function prodLift_x) := by
    rw [← hfac]; ring
  have hy := norm_sq_nonneg_norm_sq_properties_and_scaling y
  have gram_det_result : 0 ≤ gram_matrix_of_function prodLift_x := by
    by_contra hneg
    have := mul_neg_of_pos_of_neg (by positivity : (0 : ℝ) < ((n + 1).factorial : ℝ))
      (not_le.mp hneg)
    rw [hfac] at this
    linarith [norm_sq_nonneg_norm_sq_properties_and_scaling (reindexed_matrix_det prodLift_x)]
  have hX : 0 ≤ ‖z‖ ^ 2 * squared_norm_sum_main_multivariable_approximation v := mul_nonneg (by positivity) (norm_sq_nonneg_norm_sq_properties_and_scaling v)
  rw [hz]
  constructor
  · have h1 : squared_norm_sum_main_multivariable_approximation y * squared_norm_sum_main_multivariable_approximation (reindexed_matrix_det prodLift_x) ≤
        (∑ p : Fin (M + 1) × (Fin (n + 1) → Fin Q), |B p.1 p.2|) * (‖z‖ ^ 2 * squared_norm_sum_main_multivariable_approximation v) := by
      rw [norm_product_as_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun p _ => (hB p.1 p.2).trans ?_
      rw [h_val_bound_7]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) hX
    calc squared_norm_sum_main_multivariable_approximation y * gram_matrix_of_function prodLift_x ≤ ((n + 1).factorial : ℝ) * (squared_norm_sum_main_multivariable_approximation y * gram_matrix_of_function prodLift_x) :=
          le_mul_of_one_le_left (mul_nonneg hy gram_det_result) hK
      _ = squared_norm_sum_main_multivariable_approximation y * squared_norm_sum_main_multivariable_approximation (reindexed_matrix_det prodLift_x) := hS.symm
      _ ≤ _ := h1
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hX
  · have hsum : squared_norm_sum_main_multivariable_approximation (fun i => v i * z) = ∑ i, ‖swap_properties (c i) y prodLift_x‖ ^ 2 := by simp only [squared_norm_sum_main_multivariable_approximation, hc]
    have h2 : ‖z‖ ^ 2 * squared_norm_sum_main_multivariable_approximation v ≤
        (∑ i, ∑ p : Fin (M + 1) × (Fin (n + 1) → Fin Q), ‖c i p.1 p.2‖ ^ 2) *
          (squared_norm_sum_main_multivariable_approximation y * squared_norm_sum_main_multivariable_approximation (reindexed_matrix_det prodLift_x)) := by
      rw [← h_val_bound_7, hsum, Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => cauchy_schwarz_bilinear_frame_polynomial_evaluation (c i) y prodLift_x
    calc ‖z‖ ^ 2 * squared_norm_sum_main_multivariable_approximation v ≤ _ := h2
      _ = ((∑ i, ∑ p : Fin (M + 1) × (Fin (n + 1) → Fin Q), ‖c i p.1 p.2‖ ^ 2) *
            ((n + 1).factorial : ℝ)) * (squared_norm_sum_main_multivariable_approximation y * gram_matrix_of_function prodLift_x) := by
          rw [hS]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hy gram_det_result)

theorem span_membership_via_polynomial {N R : ℕ} (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (y : complex_vector_main_multivariable_approximation N) {ι : Type} (B : ι → complex_vector_main_multivariable_approximation N) (hB : ∀ a, ∃ c, eval_polynomial_family σ y c = B a) {V : complex_vector_main_multivariable_approximation N}
    (hV : V ∈ Submodule.span ℂ (Set.range B)) : ∃ c, eval_polynomial_family σ y c = V := by
  induction hV using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact hB a
  | zero => exact ⟨0, funext fun l => by simp [eval_polynomial_family]⟩
  | add x x' _ _ hx hx' =>
    obtain ⟨c, rfl⟩ := hx
    obtain ⟨c', rfl⟩ := hx'
    exact ⟨c + c', funext fun l => by simp [eval_polynomial_family, add_mul, Finset.sum_add_distrib]⟩
  | smul a x _ hx =>
    obtain ⟨c, rfl⟩ := hx
    exact ⟨a • c, funext fun l => by simp [eval_polynomial_family, Finset.mul_sum, mul_assoc]⟩

end bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain.frame_polynomial_evaluation
