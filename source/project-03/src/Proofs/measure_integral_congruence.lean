module

public import Proofs.bounded_measurable_valuations
import Proofs.measure_tail_decomposition
import Proofs.difference_quotient_measure
import Proofs.difference_pair_approximation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime]
theorem measure_eq_of_lintegral_agree_on_interval {m m' : Measure ℝ} [IsFiniteMeasure m] [IsFiniteMeasure m']
    (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (h' : m' (Set.Ico 1 (p : ℝ))ᶜ = 0)
    (e : ∀ l : ℝ≥0, 0 < l → (bounded_measurable_function.const (p := p) l).main_integral m = (bounded_measurable_function.const (p := p) l).main_integral m') : m = m' :=
  approximation_error_and_difference_quotients.measure_eq_of_lintegral_agree_on_interval h h' e
theorem countable_bad_exponents (m : Measure ℝ) [IsFiniteMeasure m] : {l : ℝ≥0 | ¬nonneg_measure_condition p m l}.Countable :=
  approximation_error_and_difference_quotients.countable_bad_exponents m
theorem derivative_of_integral_ratio_vanishes (m : Measure ℝ) [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {l : ℝ≥0}
    (hl : nonneg_measure_condition p m l) (γ : bounded_measurable_function (p := p)) :
    Tendsto (fun ε : ℝ≥0 => (((bounded_measurable_function.const l).add (γ.smul ε)).main_integral m + ((bounded_measurable_function.const l).sub_bounded_measurable_valuations (γ.smul ε)).main_integral m -
      2 * (bounded_measurable_function.const (p := p) l).main_integral m) / ε) (𝓝[>] 0) (𝓝 0) :=
  approximation_error_and_difference_quotients.derivative_of_integral_ratio_vanishes m h hl γ
theorem congruence_relation_trivial (m : Measure ℝ) [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
    (R : bounded_measurable_function (p := p) → bounded_measurable_function (p := p) → Prop)
    (congr : ∀ γ γ' δ δ', (∀ μ, γ.1 μ + δ'.1 μ = δ.1 μ + γ'.1 μ) → R γ γ' → R δ δ')
    (add : ∀ γ γ' δ δ', R γ γ' → R δ δ' → R (γ.add δ) (γ'.add δ'))
    (smul : ∀ c γ γ', R γ γ' → R (γ.smul c) (γ'.smul c)) (neg : ∀ γ γ', R γ γ' → R γ' γ)
    (pos : ∀ γ γ', R γ γ' → R (γ.sub_bounded_measurable_valuations γ') (.const 0))
    (lim : ∀ γ γ', (∀ ε > 0, ∃ δ δ', R δ δ' ∧
      ∫ μ, ((γ.1 μ - γ'.1 μ : ℝ) - (δ.1 μ - δ'.1 μ : ℝ)) ^ 2 ∂m < ε) → R γ γ')
    (one : R (.const 1) (.const 0))
    (star : ∀ l, 0 < l → R ((bounded_measurable_function.const l).op_a.add (bounded_measurable_function.const l).op_b) (.const 0)) (γ γ') : R γ γ' :=
  lim γ γ' fun _ hε => approximation_error_and_difference_quotients.ring_like_structure_on_relation.approximation_by_integral_element_gaussian_theta_transformations ⟨add, smul, neg, pos, one, star⟩ h γ γ' hε

end entropy_decomposition_determinant.probabilistic_independence_bounds
