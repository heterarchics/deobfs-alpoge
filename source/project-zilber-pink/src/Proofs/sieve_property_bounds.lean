module
public import Proofs.bounded_coefficient_cond
public import Proofs.matrix_sieve_construction
public import Proofs.iterate_step_gap_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.sieve_property_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

theorem bounded_family_from_log_bound {ω : prime_weight_structure} {S : ℝ} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a)
    (haS : ∀ i μ, (a i μ : ℝ) ≤ S) (hS : 1 ≤ S) (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    bounded_coefficient_condition_additive_combinatorics_sieve ω S n (fun _ (_ : Unit) => a) :=
  ⟨fun _ _ => ⟨fun _ => ha, fun _ => haS⟩, by simpa using hS, hn⟩

theorem upper_bound_N4 {γ : ℝ → ℝ} (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he : 0 ≤ e) (N i : ℕ) (μ : ℝ) :
    (fold_list γ e N i μ : ℝ) ≤ N / 4 := by
  simp only [fold_list]
  rw [Real.coe_toNNReal _ (iterate_step_gap_bounds.nonneg_iterate_step_gap_bounds _ _ _ _)]
  exact iterate_step_gap_bounds.upper_bound_N4 (hγ μ) he N i

theorem vanishing_implies_sieve_property {γ : ℝ → ℝ} (h_card_sum_2 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he : 0 ≤ e) {N n : ℕ}
    (hz : ∀ i, n ≤ i → ∀ μ, fold_list γ e N i μ = 0) : decreasing_truncated_sequence_prop n (fold_list γ e N) := by
  refine ⟨fun i => (iterate_step_gap_bounds.measurable_in_gamma h_card_sum_2 e N i).real_toNNReal, ⟨(N : ℝ≥0) / 4, fun i μ => ?_⟩,
    fun i μ => ?_, fun i hi => funext (hz i hi)⟩
  · rw [← NNReal.coe_le_coe]
    push_cast
    exact upper_bound_N4 hγ he N i μ
  · exact Real.toNNReal_le_toNNReal (iterate_step_gap_bounds.antitone_in_i he N (Nat.le_succ i))

theorem sieve_property_implies_log_bound {ω : prime_weight_structure} {S : ℝ} (hS : 1 ≤ S) {n q : ℕ} (hq : parameter_size_constraints_complexity_degree_bounds ω S n (fun _ : Unit => q)) :
    ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S := by
  intro P hP
  obtain ⟨nonvanishing_log_representation, diag_conjugator_low_eigenvalue⟩ := hq ()
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast P.2.one_lt.le
  have h4 : (P : ℝ) ^ n ≤ q := by
    have : (1 : ℝ) ≤ 4 * S ^ 20 := by nlinarith [one_le_pow₀ (n := 20) hS]
    nlinarith [diag_conjugator_low_eigenvalue P hP, pow_pos (lt_of_lt_of_le one_pos hP1) n]
  have hpos : (0 : ℝ) < (P : ℝ) ^ n := pow_pos (lt_of_lt_of_le one_pos hP1) n
  calc (n : ℝ) * Real.log P = Real.log ((P : ℝ) ^ n) := by rw [Real.log_pow]
    _ ≤ Real.log q := Real.log_le_log hpos h4
    _ ≤ S := nonvanishing_log_representation

theorem downward_closure {ω : prime_weight_structure} {S : ℝ} {j n q : ℕ} (hjn : j ≤ n) (hq : parameter_size_constraints_complexity_degree_bounds ω S n (fun _ : Unit => q)) :
    parameter_size_constraints_complexity_degree_bounds ω S j (fun _ : Unit => q) := by
  intro α
  obtain ⟨nonvanishing_log_representation, diag_conjugator_low_eigenvalue⟩ := hq α
  refine ⟨nonvanishing_log_representation, fun P hP => le_trans ?_ (diag_conjugator_low_eigenvalue P hP)⟩
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast P.2.one_lt.le
  have hS : (0 : ℝ) ≤ 4 * S ^ 20 := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hP1 hjn) (by norm_num)) (by positivity)

theorem squeeze_between {ω : prime_weight_structure} {S : ℝ} {n q₀ q q₁ : ℕ} (h₀ : parameter_size_constraints_complexity_degree_bounds ω S n (fun _ : Unit => q₀))
    (h₁ : parameter_size_constraints_complexity_degree_bounds ω S n (fun _ : Unit => q₁)) (hq₀ : q₀ ≤ q) (hq₁ : q ≤ q₁) (hq : 0 < q) :
    parameter_size_constraints_complexity_degree_bounds ω S n (fun _ : Unit => q) := by
  intro α
  refine ⟨le_trans (Real.log_le_log (by exact_mod_cast hq) (by exact_mod_cast hq₁)) (h₁ α).1,
    fun P hP => le_trans ((h₀ α).2 P hP) (by exact_mod_cast hq₀)⟩

theorem sieve_property_monotone_composition {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) {F : ℝ≥0 → ℝ≥0} (hF : Monotone F)
    (hF0 : F 0 = 0) (h_measurable_3 : Measurable F) : decreasing_truncated_sequence_prop n (fun i μ => F (a i μ)) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun i => h_measurable_3.comp (hm i), ⟨F B, fun i μ => hF (hB i μ)⟩, fun i μ => hF (hd i μ), fun i hi => ?_⟩
  funext μ
  simp [hz i hi, hF0]

theorem cone_property_additive {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (hb : decreasing_truncated_sequence_prop n b) :
    decreasing_truncated_sequence_prop n (fun i μ => a i μ + b i μ) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  obtain ⟨hm', ⟨B', hB'⟩, hd', hz'⟩ := hb
  refine ⟨fun i => (hm i).add (hm' i), ⟨B + B', fun i μ => add_le_add (hB i μ) (hB' i μ)⟩,
    fun i μ => add_le_add (hd i μ) (hd' i μ), fun i hi => ?_⟩
  funext μ
  simp [hz i hi, hz' i hi]

theorem interval_indicator_sieve_property (j : ℕ) (lo hi : ℝ) : decreasing_truncated_sequence_prop j (extract_fin_option j (Set.Ioc lo hi)) := by
  refine ⟨fun m => ?_, ⟨1, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold extract_fin_option
    split_ifs
    · exact measurable_const.indicator measurableSet_Ioc
    · exact measurable_const
  · unfold extract_fin_option
    split_ifs
    · by_cases hμ : μ ∈ Set.Ioc lo hi <;> simp [Set.indicator_apply, hμ]
    · simp
  · unfold extract_fin_option
    by_cases h : m + 1 < j
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h]
      exact zero_le
  · funext μ
    unfold extract_fin_option
    rw [if_neg (by omega)]

end additive_combinatorics_sieve.sieve_property_bounds
