module
public import Auxiliary.witt_vector_truncation_pow
public import Auxiliary.rank_bounded_filtration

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
  (weight_value_nonzero_at p i0 v : ℤ) - ∑ i, (e i : ℤ) * (kronecker_delta_index i v : ℤ)

theorem adjusted_weight_finsupp_eval (e : Fin n → ℕ) (i0 : Fin n) (a : V n →₀ ℕ) :
    Finsupp.weight (adjusted_weight p e i0) a =
      (Finsupp.weight (weight_value_nonzero_at p i0) a : ℤ) - ∑ i, (e i : ℤ) * (Finsupp.weight (kronecker_delta_index i) a : ℤ) := by
  simp only [Finsupp.weight_apply, Finsupp.sum, adjusted_weight, Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [nsmul_eq_mul, mul_sub, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, Nat.cast_mul]; ring

theorem adjusted_weight_basis_element (e : Fin n → ℕ) (i0 i : Fin n) : adjusted_weight p e i0 (i, 0) = -(e i : ℤ) := by
  simp [adjusted_weight, weight_value_nonzero_at, kronecker_delta_index]

theorem witt_vector_coeff_eq_int_cast (e : Fin n → ℕ) (i0 : Fin n) (v : V n) (boolean_component_weight : v.2 ≠ 0) :
    adjusted_weight p e i0 v = (weight_value_nonzero_at p i0 v : ℤ) := by
  have : ∀ i : Fin n, kronecker_delta_index i v = 0 := fun i => by
    simp only [kronecker_delta_index]; rw [if_neg]; rintro rfl; exact boolean_component_weight rfl
  simp [adjusted_weight, this]

theorem def_reindex_slice {K : Type*} [Field K] [CharP K p] [Algebra k K] {Φ : step_function_structure_entropy_decomposition_determinant K} {τ : K} (hΦ : Loc Φ τ)
    (hk : ∀ c : k, algebraMap k K c ∈ Φ.F 0) (hP : bounded_pole_structure B' m μ₁ μ₂ T P) (b : β)
    {e : Fin n → ℕ} {i0 : Fin n} (he : ¬ p ∣ e i0) {E : ℕ} (hE : ∀ i, e i + m + 1 ≤ E)
    {Z : WittVector p K} {S η : Fin n → WittVector p K}
    (morphism_evaluation_at_points : coeff_in_filter_scaled Φ 0 m Z) (h_z_nonneg : Z.coeff 0 = τ) (hS : ∀ i, coeff_in_filter_scaled Φ 0 m (S i))
    (hS0 : ∀ i, Φ.U ((S i).coeff 0)) (hη : ∀ i, coeff_in_filter_scaled Φ (-(E : ℤ)) m (η i))
    (hM : μ₂ + 2 * T * ∑ i, e i ≤ μ₁ * ∑ i, e i) :
    ev k (base_tag_true (B' b) (fun i => Z ^ e i * S i + η i)) P ∈
      Φ.F (-((μ₁ * ∑ i, e i - (μ₂ + 2 * T * ∑ i, e i) : ℕ) : ℤ)) := by
  classical
  obtain ⟨y, hy0, h_rxj_in_o, pred_trace⟩ := existence_of_solution_approximation hΦ he hE morphism_evaluation_at_points h_z_nonneg hS hS0 hη
  rw [ev_witt_truncation_invariant hP.supp (z' := base_tag_true (B' b) (adjoin_subalgebra p e i0 y))
    (fun i => matrix_apply_truncate_congruence (B' b) (z := fun i => Z ^ e i * S i + η i) pred_trace i)]
  set Q := ev k (base_tag_true (B' b) (adjoin_subalgebra p e i0 (X : V n → MvPolynomial (V n) k))) P with q_zero_eq
  have h1 : ev k (base_tag_true (B' b) (adjoin_subalgebra p e i0 y)) P = aeval y Q := by
    rw [q_zero_eq, ev_map_commute]
    congr 2
    funext i
    rw [matrix_apply_map_commute]
    congr 2
    funext i'
    rw [map_wittPolynomial_commute]
    simp
  rw [h1]
  have hQs : Q ∈ supported k {v : V n | v.2 ≤ m} :=
    evaluation_preserves_support_bound (fun i => divided_power_coefficients_supported m e i0 i) (B' b) hP.supp
  refine step_function_structure_entropy_decomposition_determinant.aeval_in_filtered_ring_bounded_weight Φ hΦ.mono hk (adjusted_weight p e i0) y _ Q ?_ ?_
  · intro v boolean_component_weight
    have hvm : v.2 ≤ m := (mem_supported.1 hQs) boolean_component_weight
    obtain ⟨i, j⟩ := v
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [adjusted_weight_basis_element]; exact hy0 i
    · rw [witt_vector_coeff_eq_int_cast e i0 (i, j) (Nat.pos_iff_ne_zero.1 hj)]
      exact h_rxj_in_o i j hj hvm
  · intro a ha
    rw [adjusted_weight_finsupp_eval]
    have degree_bound_eq_2 := hP.pole b e i0 a ha
    have hlo : μ₁ * ∑ i, e i ≤ ∑ i, e i * Finsupp.weight (kronecker_delta_index i) a := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_comm]
      exact Nat.mul_le_mul_left _ (hP.lo b e i0 i a ha)
    have h_log_ratio : ((μ₁ * ∑ i, e i : ℕ) : ℤ) ≤ ∑ i, (e i : ℤ) * (Finsupp.weight (kronecker_delta_index i) a : ℤ) := by
      exact_mod_cast hlo
    have h_extra_20 : (Finsupp.weight (weight_value_nonzero_at p i0) a : ℤ) ≤ ((μ₂ + 2 * T * ∑ i, e i : ℕ) : ℤ) := by
      exact_mod_cast degree_bound_eq_2
    rw [Nat.cast_sub hM]
    linarith

end adjusted_weight_evaluation

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k] [CharP k p] {β : Type*}
  {B' : β → Matrix (Fin n) (Fin n) (WittVector p k)} {m μ₁ μ₂ T : ℕ} {P : MvPolynomial (V n) k}

end valuation_weight_filtration
