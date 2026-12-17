module

public import Proofs.weighted_sum_remainder
public import Proofs.finsum_cone_properties

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.cone_pairing_decomposition
open normed_smul_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

def truncated_indicator (η l : ℝ) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then interval_indicator_probabilistic_independence_bounds_2 η l else 0
def complementary_weight_function (η : ℝ) (Λ : Finset ℝ) : ℝ → ℝ≥0 := 1 - ∑ l ∈ Λ, interval_indicator_probabilistic_independence_bounds_2 η l

theorem zero_orthogonal_lift_decomposition : measurable_bdd_above_condition p 0 := measurable_bdd_above_condition.const 0
theorem one_is_unit_mod_p : measurable_bdd_above_condition p 1 := measurable_bdd_above_condition.const 1
theorem sum_of_units_is_unit {ι : Type} {s : Finset ι} {γ : ι → ℝ → ℝ≥0} (h : ∀ i ∈ s, measurable_bdd_above_condition p (γ i)) :
    measurable_bdd_above_condition p (∑ i ∈ s, γ i) := Finset.sum_induction γ _ (fun _ _ => measurable_bdd_above_condition.add) zero_orthogonal_lift_decomposition h
theorem low_is_valid_measure (l : ℝ) (j i : ℕ) : measurable_bdd_above_condition p (truncated_indicator η l j i) := by
  unfold truncated_indicator
  split_ifs
  exacts [satisfies_probabilistic_independence_bounds_3 η l, zero_orthogonal_lift_decomposition]
theorem remainder_function_is_unit : measurable_bdd_above_condition p (complementary_weight_function η Λ) :=
  one_is_unit_mod_p.sub_2 (sum_of_units_is_unit (p := p) fun l _ => satisfies_probabilistic_independence_bounds_3 η l).1

theorem indicator_sq_eq_indicator (l μ : ℝ) : interval_indicator_probabilistic_independence_bounds_2 η l μ * interval_indicator_probabilistic_independence_bounds_2 η l μ = interval_indicator_probabilistic_independence_bounds_2 η l μ := by
  by_cases hμ : μ ∈ shift_join η l <;> simp [interval_indicator_probabilistic_independence_bounds_2, hμ]
theorem indicator_vanishes_off_diagonal {l : ℝ} (hl : l ∈ Λ) (μ : ℝ) : interval_indicator_probabilistic_independence_bounds_2 η l μ * complementary_weight_function η Λ μ = 0 := by
  by_cases hμ : μ ∈ shift_join η l
  · have : interval_indicator_probabilistic_independence_bounds_2 η l μ ≤ ∑ l ∈ Λ, interval_indicator_probabilistic_independence_bounds_2 η l μ :=
      Finset.single_le_sum (f := (interval_indicator_probabilistic_independence_bounds_2 η · μ)) (fun _ _ => zero_le) hl
    rw [interval_indicator_probabilistic_independence_bounds_2, Set.indicator_of_mem hμ, Pi.one_apply] at this
    rw [complementary_weight_function, Pi.sub_apply, Finset.sum_apply, Pi.one_apply, tsub_eq_zero_of_le this, mul_zero]
  · rw [interval_indicator_probabilistic_independence_bounds_2, Set.indicator_of_notMem hμ, zero_mul]

section Disjoint
variable (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hi_embedding η l ≤ lo η l')
include hd
theorem indicator_support_separates {l l' μ : ℝ} (hl : l ∈ Λ) (hl' : l' ∈ Λ) (hμ : μ ∈ shift_join η l) (hμ' : μ ∈ shift_join η l') : l = l' := by
  rcases lt_trichotomy l l' with h | h | h
  exacts [absurd ((hμ.2.trans_le (hd l hl l' hl' h)).trans hμ'.1) (lt_irrefl μ), h,
    absurd ((hμ'.2.trans_le (hd l' hl' l hl h)).trans hμ.1) (lt_irrefl μ)]
theorem distinct_indicators_orthogonal {l l' : ℝ} (hl : l ∈ Λ) (hl' : l' ∈ Λ) (e : l ≠ l') (μ : ℝ) : interval_indicator_probabilistic_independence_bounds_2 η l μ * interval_indicator_probabilistic_independence_bounds_2 η l' μ = 0 := by
  by_cases hμ : μ ∈ shift_join η l
  · rw [interval_indicator_probabilistic_independence_bounds_2, interval_indicator_probabilistic_independence_bounds_2, Set.indicator_of_notMem fun hμ' => e (indicator_support_separates hd hl hl' hμ hμ'), mul_zero]
  · rw [interval_indicator_probabilistic_independence_bounds_2, Set.indicator_of_notMem hμ, zero_mul]
theorem partition_of_unity_cone_pairing_decomposition : ∑ l ∈ Λ, interval_indicator_probabilistic_independence_bounds_2 η l + complementary_weight_function η Λ = 1 := by
  funext μ
  rw [complementary_weight_function, Pi.add_apply, Pi.sub_apply, Finset.sum_apply]
  refine add_tsub_cancel_of_le ?_
  by_cases hμ : ∃ l ∈ Λ, μ ∈ shift_join η l
  · obtain ⟨l, hl, hμ⟩ := hμ
    rw [Finset.sum_eq_single_of_mem (f := (interval_indicator_probabilistic_independence_bounds_2 η · μ)) l hl fun l' hl' e =>
      Set.indicator_of_notMem (fun hμ' => e (indicator_support_separates hd hl' hl hμ' hμ)) _]
    exact (Set.indicator_of_mem hμ _).le
  · rw [Finset.sum_eq_zero (f := (interval_indicator_probabilistic_independence_bounds_2 η · μ)) fun l hl =>
      Set.indicator_of_notMem (fun hμ' => hμ ⟨l, hl, hμ'⟩) _]
    exact zero_le
end Disjoint

theorem multivariate_unit_transfer {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → product_finite_type → ZMod (p ^ n)}
    (hE : uniform_random_variable fun ω α => E α ω) : uniform_random_variable fun ω (q : σ × Fin n) => zmod_digit_extraction p q.2 (E q.1 ω) :=
  hE.comp (equiv_preserves_independence_probabilistic_independence_bounds ((Equiv.piCongrRight fun _ => Equiv.ofBijective _ (digit_decomposition_bijective (p := p) n)).trans
    (Equiv.curry σ (Fin n) (ZMod p)).symm))

variable (D) in
def unit_coefficient_set (E : product_finite_type → ZMod (p ^ n)) : Set W.M.F := {y | ∃ γ, (∀ i, measurable_bdd_above_condition p (γ i)) ∧ y = digit_weighted_sum D n γ E}

theorem constant_coefficient_identity : default_weighted_sum D n η Λ = digit_weighted_sum D n fun _ => complementary_weight_function η Λ := rfl
theorem multi_convolution_profile_equality {γ γ' : ℕ → ℝ → ℝ≥0} (h : ∀ i < n, γ i = γ' i) (E : product_finite_type → ZMod (p ^ n)) :
    digit_weighted_sum D n γ E = digit_weighted_sum D n γ' E := finsum_congr_probabilistic_independence_bounds fun i hi => by rw [h i (Finset.mem_range.1 hi)]

variable [W.IsDense] {E : product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable E)
include hE
theorem smul_linear_cone_pairing_decomposition {γ : ℕ → ℝ → ℝ≥0} (h : ∀ i, measurable_bdd_above_condition p (γ i)) (c : ℝ≥0) :
    digit_weighted_sum D n (c • γ) E = c • digit_weighted_sum D n γ E := (weighted_measure_linearity h h c hE).2.1
theorem multi_convolution_zero_profile : digit_weighted_sum D n 0 E = 0 := by
  simpa using smul_linear_cone_pairing_decomposition (D := D) hE (γ := 0) (fun _ => zero_orthogonal_lift_decomposition) 0

theorem unit_coefficient_set_is_dense : convex_hull_like_set (unit_coefficient_set D E) := by
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (E := fun i : Fin n => zmod_digit_extraction p i ∘ E)
    (hE.comp (equiv_preserves_independence_probabilistic_independence_bounds (Equiv.ofBijective _ (digit_decomposition_bijective (p := p) n))))
  refine flat.subset_cone_is_cone ⟨⟨0, fun _ => zero_orthogonal_lift_decomposition, (multi_convolution_zero_profile hE).symm⟩, ?_, ?_⟩ ?_
  · rintro c _ ⟨γ, hγ, rfl⟩
    exact ⟨c • γ, fun i => (hγ i).smul c, (smul_linear_cone_pairing_decomposition hE hγ c).symm⟩
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩
    exact ⟨γ + γ', fun i => (hγ i).add (hγ' i), (weighted_measure_linearity hγ hγ' 1 hE).1.symm⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    exact flat.finsum_mem_cone fun i hi => mem _ ⟨i, Finset.mem_range.1 hi⟩ (hγ i)

theorem additive_map_sum_decomposition {ι : Type} (s : Finset ι) {γ : ι → ℕ → ℝ → ℝ≥0} (h : ∀ q i, measurable_bdd_above_condition p (γ q i)) :
    box_finset_sum s (fun q => digit_weighted_sum D n (γ q) E) = digit_weighted_sum D n (∑ q ∈ s, γ q) E := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [finsum_empty_is_zero, Finset.sum_empty, multi_convolution_zero_profile hE]
  | insert a s ha ih =>
    rw [finset_barycenter_insert (unit_coefficient_set_is_dense hE) ha fun q _ => ⟨γ q, h q, rfl⟩, ih, Finset.sum_insert ha,
      (weighted_measure_linearity (h a) (fun i => Finset.sum_apply i s γ ▸ sum_of_units_is_unit fun q _ => h q i) 1 hE).1]

theorem pairing_shift_mixed {l : ℝ} {j : ℕ} (hj : j ≤ n) {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, measurable_bdd_above_condition p (γ i)) :
    inner_product_form (digit_weighted_sum D n (truncated_indicator η l j) E) (digit_weighted_sum D n γ E) =
      ∑ i ∈ Finset.range j, ∫ μ, ((interval_indicator_probabilistic_independence_bounds_2 η l μ * γ i μ : ℝ≥0) : ℝ) ∂D.m := by
  rw [(weighted_measure_linearity (low_is_valid_measure l j) hγ 1 hE).2.2, ← Finset.sum_subset (Finset.range_mono hj) fun i _ hi => by
    simp [truncated_indicator, Finset.mem_range.not.1 hi]]
  exact Finset.sum_congr rfl fun i hi => by simp [truncated_indicator, Finset.mem_range.1 hi]

omit hE in
theorem first_three_moments {l : ℝ} (h : sieve_parameter_conditions p η l) : ∫ μ, (interval_indicator_probabilistic_independence_bounds_2 η l μ : ℝ) ∂D.m = eval_option_pl_u η := by
  rw [D.D_measure_eq_canonical (le_trans (by norm_num) h.prime_bound), h.first_three_moments.1]

theorem inner_product_truncated_top {l : ℝ} (h : sieve_parameter_conditions p η l) {j : ℕ} (hj : j ≤ n) :
    inner_product_form (digit_weighted_sum D n (truncated_indicator η l j) E) (kernel_quotient_path_construction W E) = j * eval_option_pl_u η := by
  rw [← weighted_measure_ones_equals_plain (D := D) hE, pairing_shift_mixed hE hj fun _ => one_is_unit_mod_p]
  simp [first_three_moments h]
theorem inner_product_two_truncations {l : ℝ} (h : sieve_parameter_conditions p η l) {j j' : ℕ} (hj : j ≤ j') (hj' : j' ≤ n) :
    inner_product_form (digit_weighted_sum D n (truncated_indicator η l j) E) (digit_weighted_sum D n (truncated_indicator η l j') E) = j * eval_option_pl_u η := by
  rw [pairing_shift_mixed hE (hj.trans hj') (low_is_valid_measure l j'), Finset.sum_congr rfl fun i hi => by
    rw [truncated_indicator, ite_eq_left ((Finset.mem_range.1 hi).trans_le hj)]]
  simp only [indicator_sq_eq_indicator, first_three_moments h, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
theorem inner_product_truncated_diagonal_zero {l : ℝ} (hl : l ∈ Λ) {j : ℕ} (hj : j ≤ n) :
    inner_product_form (digit_weighted_sum D n (truncated_indicator η l j) E) (default_weighted_sum D n η Λ E) = 0 := by
  rw [constant_coefficient_identity, pairing_shift_mixed hE hj fun _ => remainder_function_is_unit]
  simp [indicator_vanishes_off_diagonal hl]
theorem pairing_shift_bilinear_expansion (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hi_embedding η l ≤ lo η l') {l l' : ℝ} (hl : l ∈ Λ) (hl' : l' ∈ Λ)
    (e : l ≠ l') {j : ℕ} (hj : j ≤ n) (j' : ℕ) :
    inner_product_form (digit_weighted_sum D n (truncated_indicator η l j) E) (digit_weighted_sum D n (truncated_indicator η l' j') E) = 0 := by
  rw [pairing_shift_mixed hE hj (low_is_valid_measure l' j')]
  refine Finset.sum_eq_zero fun i _ => ?_
  unfold truncated_indicator
  split_ifs <;> simp [distinct_indicators_orthogonal hd hl hl' e]

theorem sum_decomposition_equals_total (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hi_embedding η l ≤ lo η l') :
    box_finset_sum Finset.univ (fun l : Λ => digit_weighted_sum D n (truncated_indicator η l n) E) ⊞₂ default_weighted_sum D n η Λ E = kernel_quotient_path_construction W E := by
  rw [additive_map_sum_decomposition hE _ fun (l : Λ) => low_is_valid_measure l n, constant_coefficient_identity, ← (weighted_measure_linearity (fun i => Finset.sum_apply i _
    (fun l : Λ => truncated_indicator η l n) ▸ sum_of_units_is_unit fun l _ => low_is_valid_measure l n i) (fun _ => remainder_function_is_unit) 1 hE).1,
    ← weighted_measure_ones_equals_plain (D := D) hE]
  refine multi_convolution_profile_equality (fun i hi => ?_) E
  rw [Pi.add_apply, Finset.sum_apply, ← partition_of_unity_cone_pairing_decomposition hd, ← Finset.sum_coe_sort Λ]
  simp only [truncated_indicator, ite_eq_left hi]

end entropy_decomposition_determinant.probabilistic_independence_bounds.cone_pairing_decomposition
