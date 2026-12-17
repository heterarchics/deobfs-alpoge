module
public import Proofs.iterate_average_gap
public import Mathlib

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.CoefficientData

open additive_combinatorics_sieve.iterate_step_gap_bounds

theorem mono_weighted_analytic_order_sum {γ γ' e : ℝ} {om subspace_membership_implies_domain : ℕ → ℝ} (hγ : γ ≤ γ') (hom : om ≤ subspace_membership_implies_domain) :
    scaled_length γ e om ≤ scaled_length γ' e subspace_membership_implies_domain := by
  intro i
  have hp : fin_pred γ om i ≤ fin_pred γ' subspace_membership_implies_domain i := by
    unfold fin_pred
    split_ifs
    · exact add_le_add (hom 0) (max_le_max hγ le_rfl)
    · exact hom _
  have hx : scaled_error_bound_gamma γ e om i ≤ scaled_error_bound_gamma γ' e subspace_membership_implies_domain i := by
    unfold scaled_error_bound_gamma
    exact max_le_max (by linarith [hom i]) le_rfl
  have hy : error_bound_no_gamma e om i ≤ error_bound_no_gamma e subspace_membership_implies_domain i := by
    unfold error_bound_no_gamma
    exact max_le_max (by linarith [hom i, hom (i + 1)]) le_rfl
  show (scaled_error_bound_gamma γ e om i + error_bound_no_gamma e om i) / 2 ≤ (scaled_error_bound_gamma γ' e subspace_membership_implies_domain i + error_bound_no_gamma e subspace_membership_implies_domain i) / 2
  linarith

theorem nonneg_depth_threshold_counting_4 (γ e : ℝ) (om : ℕ → ℝ) : 0 ≤ scaled_length γ e om := by
  intro i
  have h1 : 0 ≤ scaled_error_bound_gamma γ e om i := by unfold scaled_error_bound_gamma; exact le_max_right _ _
  have h2 : 0 ≤ error_bound_no_gamma e om i := by unfold error_bound_no_gamma; exact le_max_right _ _
  show 0 ≤ (scaled_error_bound_gamma γ e om i + error_bound_no_gamma e om i) / 2
  linarith

theorem max_gamma_zero (γ e : ℝ) (om : ℕ → ℝ) : scaled_length (max γ 0) e om = scaled_length γ e om := by
  have h : ∀ i, fin_pred (max γ 0) om i = fin_pred γ om i := by
    intro i
    unfold fin_pred
    rw [max_eq_left (le_max_right γ 0)]
  funext i
  simp only [scaled_length, scaled_error_bound_gamma, h]

theorem smul_character_orthogonality_independence {τ : ℝ} (hτ : 0 < τ) (γ e : ℝ) (om : ℕ → ℝ) :
    scaled_length (τ * γ) (τ * e) (τ • om) = τ • scaled_length γ e om := by
  funext i
  have hm : ∀ x : ℝ, max (τ * x) 0 = τ * max x 0 := fun x => by
    rw [mul_max_of_nonneg _ _ hτ.le, mul_zero]
  have hp : fin_pred (τ * γ) (τ • om) i = τ * fin_pred γ om i := by
    unfold fin_pred
    split_ifs
    · simp only [Pi.smul_apply, smul_eq_mul, hm, mul_add]
    · simp only [Pi.smul_apply, smul_eq_mul]
  have hx : scaled_error_bound_gamma (τ * γ) (τ * e) (τ • om) i = τ * scaled_error_bound_gamma γ e om i := by
    unfold scaled_error_bound_gamma
    rw [hp, ← hm]
    congr 1
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hy : error_bound_no_gamma (τ * e) (τ • om) i = τ * error_bound_no_gamma e om i := by
    unfold error_bound_no_gamma
    rw [← hm]
    congr 1
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  simp only [scaled_length, Pi.smul_apply, smul_eq_mul, hx, hy]
  ring

theorem preserves_bounded_decrement {γ e : ℝ} {om : ℕ → ℝ} (h : ∀ i, 0 ≤ om i - om (i + 1) ∧ om i - om (i + 1) ≤ max γ 0)
    (i : ℕ) : 0 ≤ scaled_length γ e om i - scaled_length γ e om (i + 1) ∧
      scaled_length γ e om i - scaled_length γ e om (i + 1) ≤ max γ 0 := by
  have key : ∀ x y : ℝ, x ≤ y →
      0 ≤ max (y - e) 0 - max (x - e) 0 ∧ max (y - e) 0 - max (x - e) 0 ≤ y - x := by
    intro x y hxy
    constructor
    · have : max (x - e) 0 ≤ max (y - e) 0 := max_le_max (by linarith) le_rfl
      linarith
    · have h3 : max (y - e) 0 ≤ max (x - e) 0 + (y - x) := by
        apply max_le
        · have := le_max_left (x - e) 0
          linarith
        · have := le_max_right (x - e) 0
          linarith
      linarith
  have decay_bounds : ∀ j, fin_pred γ om (j + 1) = om j := by
    intro j
    simp [fin_pred]
  have hY : ∀ j, error_bound_no_gamma e om j = scaled_error_bound_gamma γ e om (j + 1) := by
    intro j
    simp only [error_bound_no_gamma, scaled_error_bound_gamma, decay_bounds]
  have h_log_height_bound_2 : ∀ j, scaled_length γ e om j = (scaled_error_bound_gamma γ e om j + scaled_error_bound_gamma γ e om (j + 1)) / 2 := by
    intro j
    simp only [scaled_length, hY]
  have hs : 0 ≤ (fin_pred γ om i + om i) - (fin_pred γ om (i + 2) + om (i + 2)) ∧
      (fin_pred γ om i + om i) - (fin_pred γ om (i + 2) + om (i + 2)) ≤ 4 * max γ 0 := by
    have p2 : fin_pred γ om (i + 2) = om (i + 1) := decay_bounds (i + 1)
    have a : 0 ≤ om i - om (i + 1) ∧ om i - om (i + 1) ≤ max γ 0 := h i
    have b : 0 ≤ om (i + 1) - om (i + 2) ∧ om (i + 1) - om (i + 2) ≤ max γ 0 := h (i + 1)
    rw [p2]
    cases i with
    | zero =>
      have p0 : fin_pred γ om 0 = om 0 + max γ 0 := by simp [fin_pred]
      rw [p0]
      constructor <;> linarith [a.1, a.2, b.1, b.2]
    | succ k =>
      have p1 : fin_pred γ om (k + 1) = om k := decay_bounds k
      have c : 0 ≤ om k - om (k + 1) ∧ om k - om (k + 1) ≤ max γ 0 := h k
      rw [p1]
      constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]
  obtain ⟨hs1, pfaffian_as_determinant_of_submatrix⟩ := hs
  have ceil_t_pow : 0 ≤ scaled_error_bound_gamma γ e om i - scaled_error_bound_gamma γ e om (i + 2) ∧
      scaled_error_bound_gamma γ e om i - scaled_error_bound_gamma γ e om (i + 2) ≤
        ((fin_pred γ om i + om i) - (fin_pred γ om (i + 2) + om (i + 2))) / 2 := by
    have := key ((fin_pred γ om (i + 2) + om (i + 2)) / 2) ((fin_pred γ om i + om i) / 2) (by linarith)
    simp only [scaled_error_bound_gamma]
    constructor <;> linarith [this.1, this.2]
  have t1 := h_log_height_bound_2 i
  have t2 : scaled_length γ e om (i + 1) = (scaled_error_bound_gamma γ e om (i + 1) + scaled_error_bound_gamma γ e om (i + 2)) / 2 := h_log_height_bound_2 (i + 1)
  rw [t1, t2]
  constructor <;> linarith [ceil_t_pow.1, ceil_t_pow.2]

end additive_combinatorics_sieve.CoefficientData
