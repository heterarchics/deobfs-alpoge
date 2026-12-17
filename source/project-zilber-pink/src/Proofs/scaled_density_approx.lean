module
public import Proofs.diophantine_approximation_majorant

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
namespace chain_of_boxes
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

def scaled_density (l : ℝ) (e : ℝ → ℝ≥0) : ℝ → ℝ≥0 := fun μ => l.toNNReal * e (μ / l)

theorem scaled_density_commutes_with_approx {l : ℝ} (hl : 0 < l) (k : ℕ) (e : ℝ → ℝ≥0) :
    upper_bound_function_additive_combinatorics_sieve k (scaled_density l e) = scaled_density l (upper_bound_function_additive_combinatorics_sieve k e) := by
  funext μ
  simp only [upper_bound_function_additive_combinatorics_sieve, scaled_density]
  have h1 : Real.toNNReal μ = l.toNNReal * Real.toNNReal (μ / l) := by
    rw [← Real.toNNReal_mul hl.le, mul_div_cancel₀ μ hl.ne']
  rw [h1, mul_div_assoc, ← mul_tsub, mul_div_assoc (l.toNNReal) (e (μ / l)) 2,
    ← mul_max_of_nonneg _ _ (by positivity)]

theorem scaled_density_div_l {l : ℝ} (hl : 0 < l) (e : ℝ → ℝ≥0) (μ : ℝ) : scaled_density l e μ / l.toNNReal = e (μ / l) := by
  unfold scaled_density
  exact mul_div_cancel_left₀ _ (Real.toNNReal_pos.mpr hl).ne'

theorem scaled_density_integral {l : ℝ} (hl : 0 < l) (e : ℝ → ℝ≥0) :
    ∫ μ, (scaled_density l e μ : ℝ) = l * (l * ∫ x, (e x : ℝ)) := by
  have h : ∀ μ, (scaled_density l e μ : ℝ) = l * (e (μ / l) : ℝ) := fun μ => by
    simp [scaled_density, Real.coe_toNNReal l hl.le]
  simp_rw [h]
  rw [integral_const_mul, Measure.integral_comp_div (fun x => (e x : ℝ)) l, abs_of_pos hl, smul_eq_mul]

theorem approx_le_density (k : ℕ) (e : ℝ → ℝ≥0) (x : ℝ) : upper_bound_function_additive_combinatorics_sieve k e x ≤ e x :=
  max_le tsub_le_self (half_le_self (by positivity))

theorem measurable_op_k (k : ℕ) {e : ℝ → ℝ≥0} (he : Measurable e) : Measurable (upper_bound_function_additive_combinatorics_sieve k e) := by
  unfold upper_bound_function_additive_combinatorics_sieve
  exact (he.sub (measurable_real_toNNReal.div_const _)).max (he.div_const _)

theorem monotone_sieve_error_approximation (w : main_construction_data_additive_combinatorics_sieve) {ω : prime_weight_structure} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.compatibility_condition_extension_data_boundedness ω S n a q B e) (hB : B ≤ B') (he : e ≤ e') : w.compatibility_condition_extension_data_boundedness ω S n a q B' e' := by
  intro X hX
  obtain ⟨y, f, hy, rational_in_zmultiples_implies_zero, hsum, hP⟩ := h X hX
  exact ⟨y, f, { hy with ht := hy.ht.trans hB }, rational_in_zmultiples_implies_zero, hsum.trans he, hP⟩


end chain_of_boxes
end additive_combinatorics_sieve
