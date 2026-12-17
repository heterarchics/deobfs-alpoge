module

public import Proofs.energy_approximation_convergence
public import Proofs.orthogonality_inner_product

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.inner_product_convergence
open normed_smul_metric_space katet_metric_space full_equivalence_data lp2_nonneg_cone_analysis
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M}

def hensel_derivative_val_one_factorization (p : ℕ) (t x : ℝ) : ℝ := if x ≤ t then p else 1
theorem indicator_measure_bound {n : Measure ℝ} [IsFiniteMeasure n] (t : ℝ) : good_sequence_properties n (hensel_derivative_val_one_factorization p t) := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  refine .bounded_measurable_implies_lp2_nonneg (Measurable.ite measurableSet_Iic measurable_const measurable_const) p (.of_forall fun x => ?_)
  unfold hensel_derivative_val_one_factorization
  split_ifs <;> constructor <;> linarith

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
structure Spec (X : full_equivalence_data a) (lo : ℝ) where
  n : Measure ℝ
  [fin : IsFiniteMeasure n]
  supp : ∀ᵐ x ∂n, x ∈ Icc lo (p * lo)
  J : Integral a n
  base : ∀ {φ}, good_sequence_properties n φ → all_four_evals_vanish (J.I φ) X
  lift_to_non_T_sigma : (J.I fun _ => 1).is_extremal_condition
  lower : ∀ t ≤ p * lo, Le (t.toNNReal • X) (J.I (hensel_derivative_val_one_factorization p t))
  upper : ∀ t, lo ≤ t → Le (J.I (hensel_derivative_val_one_factorization p t)) ((p * t).toNNReal • X)

theorem approximation_data_structure_inner_product_convergence.spec_exists_dense [IsAlgClosed K] (hM : M.top_val = 1) {X P₀ : full_equivalence_data a} {lo : ℝ} {D : Set ℝ}
    (R₀ : approximation_data_structure_inner_product_convergence X P₀ lo D) (hD : Dense D) (hP : P₀.is_extremal_condition) : Nonempty (Spec X lo) := by
  obtain ⟨R, hR⟩ := R₀.continuous_energy_extension hD
  let G : StieltjesFunction ℝ :=
    ⟨fun t => f_zero_distance (R.E t) (R.E t), fun s t h => R.e_energy_monotone trivial trivial h, hR⟩
  have hG : ∀ t, G t = f_zero_distance (R.E t) (R.E t) := fun _ => rfl
  have htop : ∀ t, p * lo ≤ t → G t = f_zero_distance P₀ P₀ := fun t h => inner_product_respects_equivalence (R.top t trivial h) (R.top t trivial h)
  have hb : Tendsto G atBot (𝓝 0) :=
    tendsto_const_nhds.congr' ((eventually_lt_atBot lo).mono fun t h => (R.bot t trivial h).symm)
  have ht : Tendsto G atTop (𝓝 (f_zero_distance P₀ P₀)) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop (p * lo)).mono fun t h => (htop t h).symm)
  have := G.isFiniteMeasure hb ht
  have hsupp : ∀ᵐ x ∂G.measure, x ∈ Icc lo (p * lo) := by
    obtain ⟨u, -, hu, hlim⟩ := exists_seq_strictMono_tendsto lo
    have h₁ : ∀ᵐ x ∂G.measure, ∀ k, x ∉ Iic (u k) := ae_all_iff.2 fun k => measure_eq_zero_iff_ae_notMem.1 (by
      rw [G.measure_Iic hb, hG, R.bot _ trivial (hu k)]; simp)
    have h₂ : ∀ᵐ x ∂G.measure, x ∉ Ioi (p * lo) := measure_eq_zero_iff_ae_notMem.1 (by
      rw [G.measure_Ioi ht, htop _ le_rfl]; simp)
    filter_upwards [h₁, h₂] with x h₁ h₂
    exact ⟨le_of_tendsto' hlim fun k => (not_le.1 (h₁ k)).le, not_lt.1 h₂⟩
  obtain ⟨J, left_kernel_of_one_minus_eps, height_sum_bound_4⟩ := kernel_period_integer_matrix (n := G.measure) R.E (fun s t => R.compat s trivial t trivial)
    (fun s t => R.mono s trivial t trivial) fun s t h => by
      rw [R.greedy_orthogonal_outside s trivial t trivial h, Measure.real, G.measure_Iic hb, sub_zero, hG,
        ENNReal.toReal_ofReal (inner_product_nonnegativity_inner_product_convergence _)]
  have a₁ : good_sequence_properties G.measure fun _ => 1 := .const zero_le_one
  have aI : ∀ t, good_sequence_properties G.measure ((Iic t).indicator 1) := fun t => a₁.admissible_indicator measurableSet_Iic
  have h₁ : Eqv (J.I fun _ => 1) P₀ := by
    refine equiv_trans_inner_product_convergence (J.box_eqv (aI (p * lo)) a₁ ?_) (equiv_trans_inner_product_convergence (left_kernel_of_one_minus_eps _) (R.top _ trivial le_rfl))
    filter_upwards [hsupp] with x hx
    simp [hx.2]
  have hp : (1 : ℝ≥0) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hQ : ∀ t, Eqv (R.Q t) (J.I (hensel_derivative_val_one_factorization p t)) := fun t => by
    have h₂ := J.integral_additive a₁ ((aI t).smul ((p : ℝ≥0) - 1)) (indicator_measure_bound (p := p) t) (.of_forall fun x => by
      by_cases hx : x ≤ t <;> simp [hensel_derivative_val_one_factorization, hx, NNReal.coe_sub hp])
    have h₃ := J.equivalence_preserved_under_scaling ((p : ℝ≥0) - 1) (aI t) ((aI t).smul _) (.of_forall fun _ => rfl)
    exact between_unique_eqv (R.sum t trivial) (between_respects_eqv h₂ h₁ (equiv_trans_inner_product_convergence h₃ (equivalence_preserved_under_scaling (left_kernel_of_one_minus_eps t) _)) (equiv_refl_inner_product_convergence _))
  exact ⟨{ n := G.measure
           supp := hsupp
           J := J
           base := fun hφ => height_sum_bound_4 X (fun t => R.base t trivial) _ hφ
           lift_to_non_T_sigma := hP.congr hM (equiv_symm_inner_product_convergence h₁)
           lower := fun t h => by simpa only [min_eq_left h] using (R.lower t trivial).congr (equiv_refl_inner_product_convergence _) (hQ t)
           upper := fun t h => (R.upper t trivial h).congr (hQ t) (equiv_refl_inner_product_convergence _) }⟩

end entropy_decomposition_determinant.probabilistic_independence_bounds.inner_product_convergence
