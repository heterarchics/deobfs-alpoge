module
public import Proofs.cone_defect_estimates
public import Proofs.weight_defect_density

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone.cone_defect_term_and_discrepancy
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Cone

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {N : Finset (OnePoint (ZMod p))} {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0}

theorem cone_element_positive {μ : ℝ} (h : μ ∈ support_interval p) : 0 < μ := by
  unfold entropy_decomposition_determinant.module_map_teichmuller.support_interval at h
  exact lt_trans (by norm_num) h.1

theorem min_truncation_lipschitz (x y μ : ℝ) : |(2 * min x μ - x) - (2 * min y μ - y)| ≤ |x - y| := by
  have h1 := le_abs_self (x - y)
  have h2 := neg_abs_le (x - y)
  rw [abs_le]
  rcases le_total x μ with hx | hx <;> rcases le_total y μ with hy | hy <;>
    simp only [min_eq_left, min_eq_right, hx, hy] <;> constructor <;> linarith

theorem difference_bound_cone_defect_term_and_discrepancy (d d' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m m' : ℕ) (μ : ℝ) :
    |(cone_defect_term N d m μ : ℝ) - cone_defect_term N d' m' μ| ≤ ∑ v ∈ N, |(d v m μ : ℝ) - d' v m' μ| := by
  rw [cone_defect_term, cone_defect_term, Real.coe_toNNReal', Real.coe_toNNReal']
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [show (∑ v ∈ N, (2 * min (d v m μ : ℝ) μ - d v m μ) - 2 * μ) -
      (∑ v ∈ N, (2 * min (d' v m' μ : ℝ) μ - d' v m' μ) - 2 * μ) =
      ∑ v ∈ N, ((2 * min (d v m μ : ℝ) μ - d v m μ) - (2 * min (d' v m' μ : ℝ) μ - d' v m' μ)) by
    simp only [Finset.sum_sub_distrib]; ring]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => min_truncation_lipschitz _ _ _)

theorem monotonicity_cone_defect_term_and_discrepancy (ha : ∀ v, decreasing_truncated_sequence_prop n (a v)) (hc : ∀ v, decreasing_truncated_sequence_prop n (c v)) (m : ℕ) (μ : ℝ) :
    (∑ v ∈ N, ((a v (m + 1) μ : ℝ) + c v (m + 1) μ)) +
        |(cone_defect_term N (a - c) (m + 1) μ : ℝ) - cone_defect_term N (a - c) m μ| ≤ ∑ v ∈ N, ((a v m μ : ℝ) + c v m μ) := by
  have hl := difference_bound_cone_defect_term_and_discrepancy (N := N) (a - c) (a - c) (m + 1) m μ
  have boolean_component_weight : ∀ v ∈ N, |((a - c) v (m + 1) μ : ℝ) - (a - c) v m μ| ≤
      ((a v m μ : ℝ) + c v m μ) - ((a v (m + 1) μ : ℝ) + c v (m + 1) μ) := by
    intro v _
    have h1 : (a v (m + 1) μ : ℝ) ≤ a v m μ := by exact_mod_cast (ha v).2.2.1 m μ
    have h2 : (c v (m + 1) μ : ℝ) ≤ c v m μ := by exact_mod_cast (hc v).2.2.1 m μ
    simp only [Pi.sub_apply, NNReal.coe_sub_def]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [abs_le]; constructor <;> linarith
  have hs := Finset.sum_le_sum boolean_component_weight
  rw [Finset.sum_sub_distrib] at hs
  linarith

theorem measurable_sum_difference (ha : ∀ v, decreasing_truncated_sequence_prop n (a v)) (hc : ∀ v, decreasing_truncated_sequence_prop n (c v)) (m : ℕ) :
    Measurable fun μ => cone_defect_term N (a - c) m μ := by
  have hd : ∀ v, Measurable fun μ => ((a - c) v m μ : ℝ) := fun v =>
    (((ha v).1 m).sub ((hc v).1 m)).coe_nnreal_real
  unfold cone_defect_term
  exact ((Finset.measurable_sum N fun v _ => (measurable_const.mul ((hd v).min measurable_id)).sub (hd v)).sub
    (measurable_const.mul measurable_id)).real_toNNReal

theorem vanishes_beyond_n_cone_defect_term_and_discrepancy (ha : ∀ v, decreasing_truncated_sequence_prop n (a v)) (hc : ∀ v, decreasing_truncated_sequence_prop n (c v)) {m : ℕ} (hm : n ≤ m)
    {μ : ℝ} (hμ : μ ∈ support_interval p) : cone_defect_term N (a - c) m μ = 0 ∧ ∀ v, a v m μ = 0 ∧ c v m μ = 0 := by
  have hz : ∀ v, a v m μ = 0 ∧ c v m μ = 0 := fun v =>
    ⟨congrFun ((ha v).2.2.2 m hm) μ, congrFun ((hc v).2.2.2 m hm) μ⟩
  have h0 := cone_element_positive hμ
  refine ⟨?_, hz⟩
  rw [cone_defect_term, Real.toNNReal_eq_zero]
  have : ∀ v ∈ N, (2 * min ((a - c) v m μ : ℝ) μ - (a - c) v m μ) = 0 := by
    intro v _
    simp only [Pi.sub_apply, (hz v).1, (hz v).2, tsub_zero, NNReal.coe_zero, min_eq_left h0.le, mul_zero,
      sub_zero]
  rw [Finset.sum_eq_zero this]
  linarith

theorem cone_discrepancy_explicit_formula {a₀ c₀ : ℕ → ℝ → ℝ≥0} (hk : 3 ≤ N.card) (m : ℕ) {μ : ℝ} (h0 : 0 < μ)
    (hcle : c₀ m μ ≤ a₀ m μ)
    (hd : a₀ m μ = c₀ m μ ∨ (2 * μ / N.card ≤ (a₀ m μ : ℝ) - c₀ m μ ∧ (a₀ m μ : ℝ) - c₀ m μ ≤ μ)) :
    (cone_defect_term N ((fun _ => a₀) - fun _ => c₀) m μ : ℝ) =
        (if a₀ m μ = c₀ m μ then 0 else N.card * ((a₀ m μ : ℝ) - c₀ m μ) - 2 * μ) ∧
      (cone_scaled_sum N ((fun _ => a₀) - fun _ => c₀) m μ : ℝ) =
        (if a₀ m μ = c₀ m μ then 0 else N.card * ((a₀ m μ : ℝ) - c₀ m μ) - 2 * μ) := by
  have transition_matrix_existence : (0 : ℝ) < N.card := by exact_mod_cast (show 0 < N.card by omega)
  have hdc_2 : ((a₀ m μ - c₀ m μ : ℝ≥0) : ℝ) = a₀ m μ - c₀ m μ := NNReal.coe_sub hcle
  have hI : (cone_defect_term N ((fun _ => a₀) - fun _ => c₀) m μ : ℝ) =
      max ((N.card : ℝ) * (2 * min ((a₀ m μ : ℝ) - c₀ m μ) μ - ((a₀ m μ : ℝ) - c₀ m μ)) - 2 * μ) 0 := by
    rw [cone_defect_term, Real.coe_toNNReal']
    simp only [Pi.sub_apply, hdc_2, Finset.sum_const, nsmul_eq_mul]
  have hS : (cone_scaled_sum N ((fun _ => a₀) - fun _ => c₀) m μ : ℝ) =
      μ * (limit_delta_constant_weight N ((a₀ m μ - c₀ m μ) / μ.toNNReal) : ℝ) := by
    rw [cone_scaled_sum, NNReal.coe_mul, Real.coe_toNNReal _ h0.le]
    rfl
  have hω : (((a₀ m μ - c₀ m μ) / μ.toNNReal : ℝ≥0) : ℝ) = ((a₀ m μ : ℝ) - c₀ m μ) / μ := by
    rw [NNReal.coe_div, Real.coe_toNNReal _ h0.le, hdc_2]
  split_ifs with he
  · have hz : a₀ m μ - c₀ m μ = 0 := by rw [he, tsub_self]
    have hz' : ((a₀ m μ : ℝ) - c₀ m μ) = 0 := by rw [he, sub_self]
    refine ⟨?_, ?_⟩
    · rw [hI, hz', min_eq_left h0.le]
      simp only [mul_zero, sub_zero, zero_sub]
      exact max_eq_right (by linarith)
    · rw [hS, hz, zero_div]
      have := density_upper_bound_probabilistic_independence_bounds N (fun _ => (0 :   ℝ≥0))
      simp only [Finset.sum_const_zero, nonpos_iff_eq_zero] at this
      rw [show limit_delta_constant_weight N 0 = limiting_density N (fun _ => (0 : ℝ≥0)) from rfl, this, NNReal.coe_zero, mul_zero]
  · obtain ⟨h1, h2⟩ := hd.resolve_left he
    have factorial_divisibility_preservation : 2 * μ ≤ N.card * ((a₀ m μ : ℝ) - c₀ m μ) := by
      have := (div_le_iff₀ transition_matrix_existence).mp h1; linarith
    refine ⟨?_, ?_⟩
    · have e : (N.card : ℝ) * (2 * ((a₀ m μ : ℝ) - c₀ m μ) - ((a₀ m μ : ℝ) - c₀ m μ)) - 2 * μ =
          N.card * ((a₀ m μ : ℝ) - c₀ m μ) - 2 * μ := by ring
      rw [hI, min_eq_left h2, e]
      exact max_eq_left (by linarith)
    · rw [hS, entropy_decomposition_determinant.probabilistic_independence_bounds.frobenius_polynomial_weights.limit_delta_constant_weight_formula N _ ?_ ?_, hω]
      · field_simp
      · rw [hω, ← mul_div_assoc, le_div_iff₀ h0]; linarith
      · rw [← NNReal.coe_le_coe, hω, NNReal.coe_one, div_le_one h0]; exact h2

theorem cone_discrepancy_max_formula (d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    (cone_defect_term N d m μ : ℝ) = μ * max (additive_combinatorics_sieve.frobenius_energy_measure.weight_defect N fun v => d v m μ / μ.toNNReal) 0 := by
  have hc : ∀ x : ℝ≥0, ((x / μ.toNNReal : ℝ≥0) : ℝ) = x / μ := by
    intro x; rw [NNReal.coe_div, Real.coe_toNNReal _ hμ.le]
  have key : ∀ x : ℝ, μ * (2 * min (x / μ) 1 - x / μ) = 2 * min x μ - x := by
    intro x
    rw [mul_sub, ← mul_assoc, mul_comm μ 2, mul_assoc, mul_min_of_nonneg _ _ hμ.le,
      mul_div_cancel₀ _ hμ.ne', mul_one]
  rw [cone_defect_term, Real.coe_toNNReal', mul_max_of_nonneg _ _ hμ.le, mul_zero, additive_combinatorics_sieve.frobenius_energy_measure.weight_defect, mul_sub,
    Finset.mul_sum]
  simp only [hc, key]
  ring_nf

theorem cone_discrepancy_le_sum (d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) :
    (cone_defect_term N d m μ : ℝ) ≤ ∑ v ∈ N, (d v m μ : ℝ) := by
  rw [cone_defect_term, Real.coe_toNNReal']
  apply max_le
  · have : ∑ v ∈ N, (2 * min (d v m μ : ℝ) μ - d v m μ) ≤ ∑ v ∈ N, (d v m μ : ℝ) :=
      Finset.sum_le_sum fun v _ => by linarith [min_le_left (d v m μ : ℝ) μ]
    linarith
  · exact Finset.sum_nonneg fun v _ => NNReal.coe_nonneg _

theorem cone_discrepancy_a_minus_c_bound (m : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) :
    cone_defect_term N (a - c) m μ ≤ ∑ v ∈ N, (a v m μ + c v m μ) := by
  rw [← NNReal.coe_le_coe, NNReal.coe_sum]
  refine (cone_discrepancy_le_sum _ m hμ).trans (Finset.sum_le_sum fun v _ => ?_)
  have : (a - c) v m μ ≤ a v m μ + c v m μ := by
    simp only [Pi.sub_apply]; exact tsub_le_self.trans le_self_add
  exact_mod_cast this

end additive_combinatorics_sieve.Cone.cone_defect_term_and_discrepancy
