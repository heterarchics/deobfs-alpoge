module
public import Auxiliary.witt_vector_approximation
public import Auxiliary.rank_bounded_filtration_witt

@[expose] public section

noncomputable section
namespace valuation_weight_filtration
open MvPolynomial
open scoped Polynomial ENNReal

namespace adjusted_weight_evaluation
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k] [CharP k p] {β : Type*}
  {B' : β → Matrix (Fin n) (Fin n) (WittVector p k)} {m μ₁ μ₂ T : ℕ} {P : MvPolynomial (V n) k}

def adjusted_weight (p : ℕ) {n : ℕ} (e : Fin n → ℕ) (i0 : Fin n) (v : V n) : ℤ :=
  (rotated_exponential p i0 v : ℤ) - ∑ i, (e i : ℤ) * (w_is_grade_zero i v : ℤ)

theorem weight_decomposition_formula_adjusted_weight_evaluation (e : Fin n → ℕ) (i0 : Fin n) (a : V n →₀ ℕ) :
    Finsupp.weight (adjusted_weight p e i0) a =
      (Finsupp.weight (rotated_exponential p i0) a : ℤ) - ∑ i, (e i : ℤ) * (Finsupp.weight (w_is_grade_zero i) a : ℤ) := by
  classical
  simp only [Finsupp.weight_apply, Finsupp.sum, adjusted_weight, smul_sub, Finset.sum_sub_distrib,
    Finset.smul_sum, Nat.cast_sum, Finset.mul_sum, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem eval_at_zero_coordinate (e : Fin n → ℕ) (i0 i : Fin n) : adjusted_weight p e i0 (i, 0) = -(e i : ℤ) := by
  simp [adjusted_weight, rotated_exponential, w_is_grade_zero, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']
theorem eval_at_nonzero_coordinate (e : Fin n → ℕ) (i0 : Fin n) (v : V n) (boolean_component_weight : v.2 ≠ 0) :
    adjusted_weight p e i0 v = (rotated_exponential p i0 v : ℤ) := by
  have h : ∀ i : Fin n, w_is_grade_zero i v = 0 := fun i => if_neg fun h => boolean_component_weight (by rw [h])
  simp [adjusted_weight, h]
theorem mem_open_map_mul {K : Type*} [Field K] [CharP K p] [Algebra k K] {Φ : step_function_structure_entropy_decomposition_determinant K} {τ : K} (hΦ : Loc Φ τ)
    (hk : ∀ c : k, algebraMap k K c ∈ Φ.F 0) (hP : bounded_pole_structure B' m μ₁ μ₂ T P) (b : β)
    {e : Fin n → ℕ} {i0 : Fin n} (he : ¬ p ∣ e i0) {E : ℕ} (hE : ∀ i, e i + m + 1 ≤ E)
    {Z : WittVector p K} {S η : Fin n → WittVector p K}
    (one_point_weighted_sum_probabilistic_independence_bounds : coeff_in_filter_scaled Φ 0 m Z) (h_z_nonneg : Z.coeff 0 = τ) (hS : ∀ i, coeff_in_filter_scaled Φ 0 m (S i))
    (hS0 : ∀ i, Φ.U ((S i).coeff 0)) (hη : ∀ i, coeff_in_filter_scaled Φ (-(E : ℤ)) m (η i))
    (hM : μ₂ + 2 * T * ∑ i, e i ≤ μ₁ * ∑ i, e i) :
    ev k (multiplicative_action_instance (B' b) (fun i => Z ^ e i * S i + η i)) P ∈
      Φ.F (-((μ₁ * ∑ i, e i - (μ₂ + 2 * T * ∑ i, e i) : ℕ) : ℤ)) := by
  classical
  obtain ⟨y, hy0, h_rxj_in_o, specialization_transfer_preservation_polynomial_evaluation_and_n⟩ := local_ring_witt_vector_approximation hΦ he hE one_point_weighted_sum_probabilistic_independence_bounds h_z_nonneg hS hS0 hη
  have hsupp := evaluation_preserves_support (fun i => coeff_supported_in_bounded_set m e i0 i) (B' b) hP.supp
  rw [eval_congr_on_vars hP.supp (fun i => witt_matrix_action_respects_truncation (B' b) specialization_transfer_preservation_polynomial_evaluation_and_n i)]
  have hy : aeval y (ev k (multiplicative_action_instance (B' b) (p_adic_lift_bound p e i0 (X : V n → MvPolynomial (V n) k))) P) =
      ev k (multiplicative_action_instance (B' b) (p_adic_lift_bound p e i0 y)) P := by
    rw [ev_commutes_with_alg_hom_graded_ideal_witt_constructions]
    refine congrArg (fun z => ev k z P) (funext fun i => ?_)
    rw [witt_matrix_action_commutes_with_map]
    refine congrArg (fun z => multiplicative_action_instance (B' b) z i) (funext fun i' => ?_)
    rw [witt_map_commutes_with_frobenius_type]
    simp
  rw [← hy]
  refine step_function_structure_entropy_decomposition_determinant.valuation_filter_aeval_le Φ hΦ.mono hk (adjusted_weight p e i0) y _ _ ?_ ?_
  · intro v boolean_component_weight
    have global_presentation_existence_conjecture_trivial : v.2 ≤ m := (mem_supported.1 hsupp) boolean_component_weight
    rcases v with ⟨i, j⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [eval_at_zero_coordinate]; exact hy0 i
    · rw [eval_at_nonzero_coordinate e i0 (i, j) hj.ne']; exact h_rxj_in_o i j hj global_presentation_existence_conjecture_trivial
  · intro a ha
    have hlo := fun i => hP.lo b e i0 i a ha
    have hpo : (Finsupp.weight (rotated_exponential p i0) a : ℤ) ≤ μ₂ + 2 * T * ∑ i, (e i : ℤ) := by
      exact_mod_cast hP.pole b e i0 a ha
    have hsum : (μ₁ : ℤ) * ∑ i, (e i : ℤ) ≤ ∑ i, (e i : ℤ) * (Finsupp.weight (w_is_grade_zero i) a : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hlo i) (by positivity)
    rw [weight_decomposition_formula_adjusted_weight_evaluation]
    push_cast [Nat.cast_sub hM]
    linarith
end adjusted_weight_evaluation

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k] [CharP k p] {β : Type*}
  {B' : β → Matrix (Fin n) (Fin n) (WittVector p k)} {m μ₁ μ₂ T : ℕ} {P : MvPolynomial (V n) k}

end valuation_weight_filtration
