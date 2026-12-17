module
public import Proofs.truncated_sequence_regularity
public import Proofs.galois_field_sieve
public import Proofs.truncation_preservation
public import Proofs.field_galois_approximation_transfer
public import Proofs.projection_module_properties
public import Proofs.bounded_coefficient_cond

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

private lemma bounded_by_one_additive_combinatorics_sieve_2 (j : ℕ) (I : Set ℝ) (m : ℕ) (μ : ℝ) : extract_fin_option j I m μ ≤ 1 := by
  unfold extract_fin_option
  split_ifs
  · by_cases h : μ ∈ I <;> simp [h]
  · simp

private lemma empty_set_zero (j : ℕ) : extract_fin_option j (∅ : Set ℝ) = 0 := by
  funext m μ
  unfold extract_fin_option
  split_ifs <;> simp

private lemma measurable_additive_combinatorics_sieve_3 (j : ℕ) {I : Set ℝ} (hI : MeasurableSet I) (m : ℕ) :
    Measurable (extract_fin_option j I m) := by
  unfold extract_fin_option
  split_ifs
  · exact measurable_const.indicator hI
  · exact measurable_const

private lemma antitone_in_m (j : ℕ) (I : Set ℝ) (m : ℕ) (μ : ℝ) : extract_fin_option j I (m + 1) μ ≤ extract_fin_option j I m μ := by
  unfold extract_fin_option
  split_ifs with h1 h2
  · exact le_rfl
  · omega
  · simp
  · exact le_rfl

private lemma sum_in {n : ℕ} (s : Finset ℕ) (j : ℕ → ℕ) (I : ℕ → Set ℝ)
    (hj : ∀ d ∈ s, j d ≤ n) (hI : ∀ d ∈ s, MeasurableSet (I d)) :
    decreasing_truncated_sequence_prop n (∑ d ∈ s, extract_fin_option (j d) (I d)) := by
  refine ⟨fun m => ?_, ⟨s.card, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · simp only [Finset.sum_apply]
    have h := Finset.measurable_sum s (f := fun d μ => extract_fin_option (j d) (I d) m μ)
      (fun d hd => measurable_additive_combinatorics_sieve_3 (j d) (hI d hd) m)
    convert h using 1
    funext μ
    simp [Finset.sum_apply]
  · simp only [Finset.sum_apply]
    calc ∑ d ∈ s, extract_fin_option (j d) (I d) m μ ≤ ∑ _d ∈ s, (1 : ℝ≥0) :=
          Finset.sum_le_sum fun d _ => bounded_by_one_additive_combinatorics_sieve_2 _ _ _ _
      _ = s.card := by simp
  · simp only [Finset.sum_apply]
    exact Finset.sum_le_sum fun d _ => antitone_in_m _ _ _ _
  · funext μ
    simp only [Finset.sum_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun d hd => ?_
    have : ¬ m < j d := by have := hj d hd; omega
    simp [extract_fin_option, this]

private lemma log_bound_from {ω : prime_weight_structure} {S : ℝ} {n q : ℕ} (hS : 1 ≤ S)
    (h_good_regime : parameter_size_constraints_complexity_degree_bounds ω S n (fun _ : Unit => q)) : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S := by
  intro P hP
  obtain ⟨nonvanishing_log_representation, hq⟩ := h_good_regime ()
  have h4 := hq P hP
  have hq_inv : (0 : ℝ) < (P : ℝ) := by exact_mod_cast P.2.pos
  have h_find_spec_3 : (0 : ℝ) < (P : ℝ) ^ n := pow_pos hq_inv n
  have s_pow_20_pos : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS
  have hle : (P : ℝ) ^ n ≤ q := by nlinarith
  calc (n : ℝ) * Real.log P = Real.log ((P : ℝ) ^ n) := by rw [Real.log_pow]
    _ ≤ Real.log q := Real.log_le_log h_find_spec_3 hle
    _ ≤ S := nonvanishing_log_representation

private lemma bound_monotonicity_in_B_e {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {σ : Type} [Fintype σ] [DecidableEq σ]
    {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L}
    {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.compatibility_condition_extension_data_boundedness ω S n a β q B e) (hB : B ≤ B') (he : e ≤ e') : w.compatibility_condition_extension_data_boundedness ω S n a β q B' e' :=
  fun X hX => (h X hX).mono hB he

theorem main_existence_of_constant (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hW : prime_detection_prop L) :
    ∃ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve L) (ω : prime_weight_structure) (β : L ≃ₐ[ℚ] L) (S G T : ℝ) (Y n q : ℕ) [NeZero q] (p : ℕ → ℝ),
    w.ultrafilter_growth_data ω S G → w.supported_by_K_only ≤ T → 100 ≤ T → T ^ c ≤ S → w.field_approximation_condition_field_sieve_construction ω Y (S ^ c)⁻¹ → n * Real.log (2 * Y) ≤ T →
    1 ≤ n → (n : ℝ) ≤ S → 1 ≤ p 0 → (∀ d < n, p d ≤ p (d + 1)) →
    (∀ d < n, (S * p (d + 1) / p d) ^ c ≤ p d) → (p n * S) ^ c ≤ Y → (p n * S) ^ c ≤ ω.Λ →
    (Y : ℝ) ^ n * (p n * S) ^ c ≤ q → (q : ℝ) ≤ Real.exp T → w.parameter_size_constraints_complexity_degree_bounds ω S n (fun _ : Unit => q) →
    ∑ d ∈ Finset.range n, p (d + 1) * T ^ c ≤ G →
    w.compatibility_condition_extension_data_boundedness ω S n (fun (_ : Nat.Primes) (_ : Unit) =>
        ∑ d ∈ Finset.range n, extract_fin_option (d + 1) (Set.Ioc (p d) (p (d + 1))))
      β (fun _ => q) (∑ d ∈ Finset.range n, p (d + 1) * T ^ c + S ^ 30) (n / T + 1 / S) := by
  obtain ⟨c, hc⟩ := hW
  refine ⟨c, ?_⟩
  intro w ω β S G T Y n q zero_character_bounded_denominator p hreg supported_by_k_3 hT hTS volume_real_thin_eq h_sep hn1 hnS hp0 hmono reduce_polynomial_identity_to_S p_minus_y_bound h_reduce norm_q_lower h_q_exists_4 h_good_regime hG
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) ≤ S := by linarith
  have valuation_subring_integral : (0 : ℝ) < T := by linarith
  have key : ∀ k d, d + k ≤ n → p d ≤ p (d + k) := by
    intro k
    induction k with
    | zero => intro d _; simp
    | succ k ih =>
      intro d hd
      calc p d ≤ p (d + k) := ih d (by omega)
        _ ≤ p (d + k + 1) := hmono (d + k) (by omega)
  have h_p_monotone : ∀ d ≤ n, p d ≤ p n := by
    intro d hd
    have := key (n - d) d (by omega)
    rwa [Nat.add_sub_cancel' hd] at this
  have h_prod_ge_one : ∀ d ≤ n, 1 ≤ p d := by
    intro d hd
    have := key d 0 (by omega)
    simp only [zero_add] at this
    linarith
  set s := (Finset.range n).filter (fun d => p d < p (d + 1)) with h_s_def
  have h_coeff_valuation : s ⊆ Finset.range n := Finset.filter_subset _ _
  have card_le_n : s.card ≤ n := (Finset.card_filter_le _ _).trans (by simp)
  set a : ℕ → Nat.Primes → Unit → ℕ → ℝ → ℝ≥0 := fun d _ _ => extract_fin_option (d + 1) (Set.Ioc (p d) (p (d + 1)))
    with a_norm_sq
  have h_continuous_4 : (0 : ℝ) < T ^ c := pow_pos valuation_subring_integral c
  have h_b_nonneg : ∀ d ∈ Finset.range n, 0 ≤ p (d + 1) * T ^ c := by
    intro d hd
    have := h_prod_ge_one (d + 1) (by simp at hd; omega)
    positivity
  have h_log_card_bound_2 := log_bound_from (by linarith) h_good_regime.omega_is_good
  have bounded_coeff_sum : ∀ t ⊆ Finset.range n, bounded_coefficient_condition_additive_combinatorics_sieve ω S n (∑ d ∈ t, a d) := by
    intro t ht
    refine ⟨fun P _ => ⟨fun α => ?_, fun α m μ => ?_⟩, by simp; linarith, h_log_card_bound_2⟩
    · have : (∑ d ∈ t, a d) P α = ∑ d ∈ t, extract_fin_option (d + 1) (Set.Ioc (p d) (p (d + 1))) := by
        simp [a_norm_sq, Finset.sum_apply]
      rw [this]
      exact sum_in t _ _ (fun d hd => by have := ht hd; simp at this; omega)
        (fun d _ => measurableSet_Ioc)
    · have h1 : ((∑ d ∈ t, a d) P α m μ : ℝ) ≤ t.card := by
        have : (∑ d ∈ t, a d) P α m μ ≤ ∑ _d ∈ t, (1 : ℝ≥0) := by
          simp only [Finset.sum_apply, a_norm_sq]
          exact Finset.sum_le_sum fun d _ => bounded_by_one_additive_combinatorics_sieve_2 _ _ _ _
        have h2 : ((∑ _d ∈ t, (1 : ℝ≥0) : ℝ≥0) : ℝ) = t.card := by simp
        exact (NNReal.coe_le_coe.mpr this).trans h2.le
      have : (t.card : ℝ) ≤ n := by exact_mod_cast (Finset.card_le_card ht).trans (by simp)
      linarith
  have house_one_le_one_house_function_and_theta_polynomials : ∀ d ∈ s, bounded_coefficient_condition_additive_combinatorics_sieve ω S n (a d) := by
    intro d hd
    have := bounded_coeff_sum {d} (by simpa using h_coeff_valuation hd)
    simpa using this
  have h_finite_set_3 : ∀ d ∈ s, w.compatibility_condition_extension_data_boundedness ω S n (a d) β (fun _ => q) (p (d + 1) * T ^ c) T⁻¹ := by
    intro d hd
    have hdn : d < n := by simpa using h_coeff_valuation hd
    have hlt : p d < p (d + 1) := (Finset.mem_filter.mp hd).2
    have hhi : p (d + 1) ≤ p n := h_p_monotone (d + 1) (by omega)
    have h_power_ineq_4 : (p (d + 1) * S) ^ c ≤ (p n * S) ^ c :=
      pow_le_pow_left₀ (by have := h_prod_ge_one (d + 1) (by omega); positivity)
        (mul_le_mul_of_nonneg_right hhi hS0) c
    have h_strict_witness : (0 : ℝ) ≤ (Y : ℝ) ^ n := by positivity
    exact hc w ω β S G T (p d) (p (d + 1)) Y n (d + 1) q hreg supported_by_k_3 hT hTS volume_real_thin_eq h_sep (by omega) (by omega)
      (h_prod_ge_one d (by omega)) (reduce_polynomial_identity_to_S d hdn) hlt (h_power_ineq_4.trans p_minus_y_bound) (h_power_ineq_4.trans h_reduce)
      ((mul_le_mul_of_nonneg_left h_power_ineq_4 h_strict_witness).trans norm_q_lower) h_q_exists_4
  have h_sum_mult_log : ∑ d ∈ s, p (d + 1) * T ^ c ≤ ∑ d ∈ Finset.range n, p (d + 1) * T ^ c :=
    Finset.sum_le_sum_of_subset_of_nonneg h_coeff_valuation (fun d hd _ => h_b_nonneg d hd)
  have t_inv_span_singleton : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hsum := additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.height_sum_le_bounded_arithmetic_instances_3 hreg s ((by exact_mod_cast card_le_n : (s.card : ℝ) ≤ n).trans hnS) house_one_le_one_house_function_and_theta_polynomials
    (bounded_coeff_sum s h_coeff_valuation) h_good_regime (B := fun d => p (d + 1) * T ^ c) (e := fun _ => T⁻¹)
    (fun d hd => (Finset.single_le_sum h_b_nonneg (h_coeff_valuation hd)).trans hG) (h_sum_mult_log.trans hG)
    (fun _ _ => t_inv_span_singleton) h_finite_set_3
  have weighted_monomial_function : (fun (_ : Nat.Primes) (_ : Unit) =>
      ∑ d ∈ Finset.range n, extract_fin_option (d + 1) (Set.Ioc (p d) (p (d + 1)))) = ∑ d ∈ s, a d := by
    funext P α
    simp only [Finset.sum_apply, a_norm_sq, h_s_def]
    symm
    refine Finset.sum_filter_of_ne fun d _ kernel_nonzero => ?_
    by_contra hlt
    apply kernel_nonzero
    rw [Set.Ioc_eq_empty hlt, empty_set_zero]
  rw [weighted_monomial_function]
  refine bound_monotonicity_in_B_e hsum (by linarith) ?_
  have : ∑ _d ∈ s, T⁻¹ ≤ (n : ℝ) / T := by
    rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_n) (inv_nonneg.mpr valuation_subring_integral.le)
  linarith

end additive_combinatorics_sieve.Field.field_galois_approximation
