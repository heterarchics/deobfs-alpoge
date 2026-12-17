module
public import Proofs.sequence_parameter_wrapper
public import Proofs.p_adic_cone_construction
public import Proofs.measurable_bounded_algebra

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.measurable_bounded_integrability
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller sequence_construction_and_weighted_identities Cone measurable_bounded_integrals

variable {p : ℕ} [Fact p.Prime] {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}

omit [Fact p.Prime] in
theorem measure_is_positive (hw : prime_interval_and_condition_prop) {μ : ℝ} (hμ : μ ∈ entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p p) : 0 < μ := by
  rw [hw.1 p] at hμ
  exact one_pos.trans hμ.1

omit [Fact p.Prime] in
theorem measure_is_bounded_by_p (hw : prime_interval_and_condition_prop) {μ : ℝ} (hμ : μ ∈ entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p p) : μ < p := by
  rw [hw.1 p] at hμ
  exact hμ.2


def measurable_bounded_measurable_bounded_integrability (γ : ℝ → ℝ≥0) : Prop := Measurable γ ∧ ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B

omit [Fact p.Prime] in
theorem measurable_bounded_measurable_bounded_integrability.measurable_bounded_implies_integrable_measurable_bounded_integrability {γ : ℝ → ℝ≥0} (h : measurable_bounded_measurable_bounded_integrability γ) : measurable_bounded_measurable_bounded_integrals (fun μ => (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p γ μ : ℝ)) :=
  bounded_function_is_measurable_bounded h.1 fun μ _ => h.2.choose_spec μ

theorem measurable_bounded_measurable_bounded_integrability.add {f g : ℝ → ℝ≥0} (hf : measurable_bounded_measurable_bounded_integrability f) (hg : measurable_bounded_measurable_bounded_integrability g) : measurable_bounded_measurable_bounded_integrability (fun μ => f μ + g μ) := by
  obtain ⟨hf, B, hB⟩ := hf
  obtain ⟨hg, C, hC⟩ := hg
  exact ⟨hf.add hg, B + C, fun μ => add_le_add (hB μ) (hC μ)⟩

theorem measurable_bounded_measurable_bounded_integrability.comp_2 {f g : ℝ → ℝ≥0} (hf : measurable_bounded_measurable_bounded_integrability f) (hg : measurable_bounded_measurable_bounded_integrability g) : measurable_bounded_measurable_bounded_integrability (fun μ => f μ - g μ) := by
  obtain ⟨hf, B, hB⟩ := hf
  exact ⟨hf.sub hg.1, B, fun μ => tsub_le_self.trans (hB μ)⟩

theorem measurable_bounded_measurable_bounded_integrability.small_scalar_mul {f : ℝ → ℝ≥0} (hf : measurable_bounded_measurable_bounded_integrability f) (c : ℝ≥0) : measurable_bounded_measurable_bounded_integrability (fun μ => c * f μ) := by
  obtain ⟨hf, B, hB⟩ := hf
  exact ⟨measurable_const.mul hf, c * B, fun μ => by have := hB μ; dsimp only; gcongr⟩

theorem measurable_bounded_measurable_bounded_integrability.iterative_join {m : ℕ} {a : ℕ → ℝ → ℝ≥0} (h : decreasing_truncated_sequence_prop m a) (i : ℕ) : measurable_bounded_measurable_bounded_integrability (a i) :=
  ⟨h.1 i, h.2.1.choose, fun μ => h.2.1.choose_spec i μ⟩

theorem measurable_bounded_measurable_bounded_integrability.density_x (t : ℝ) : measurable_bounded_measurable_bounded_integrability (fun μ => (min μ t).toNNReal) :=
  ⟨(measurable_id.min measurable_const).real_toNNReal, t.toNNReal, fun _ =>
    Real.toNNReal_le_toNNReal (min_le_right _ _)⟩

omit [Fact p.Prime] in
theorem toNNReal_integrable (hw : prime_interval_and_condition_prop) : measurable_bounded_measurable_bounded_integrals (fun μ => (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (fun μ => μ.toNNReal) μ : ℝ)) :=
  bounded_function_is_measurable_bounded measurable_id.real_toNNReal (B := (p : ℝ).toNNReal) fun _ hμ =>
    Real.toNNReal_le_toNNReal (measure_is_bounded_by_p hw hμ).le

theorem inner_product_integral_formula_measurable_bounded_integrability {f g : ℕ → ℝ → ℝ≥0} (hf : ∀ i, measurable_bounded_measurable_bounded_integrals (fun μ => (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (f i) μ : ℝ)))
    (hg : ∀ i, measurable_bounded_measurable_bounded_integrals (fun μ => (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (g i) μ : ℝ))) :
    ∑ i ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (f i)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (g i)) =
      ∫ μ, ∑ i ∈ Finset.range n, (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (f i) μ : ℝ) * additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (g i) μ ∂entropy_decomposition_determinant.probabilistic_independence_bounds.inverse_measure_on_Ico p :=
  integral_finset_sum_measurable_bounded_integrals _ fun i _ => (hf i).mul (hg i)

theorem val_eq_M_val {f : ℕ → ℝ → ℝ≥0} (hf : ∀ i, measurable_bounded_measurable_bounded_integrals (fun μ => (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (f i) μ : ℝ))) :
    top_val p n f = ∫ μ, ∑ i ∈ Finset.range n, (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (f i) μ : ℝ) ∂entropy_decomposition_determinant.probabilistic_independence_bounds.inverse_measure_on_Ico p :=
  integral_finset_sum_measurable_bounded_integrals _ fun i _ => hf i

theorem squared_difference_integral_formula {f g : ℕ → ℝ → ℝ≥0} (hf : ∀ i, measurable_bounded_measurable_bounded_integrals (fun μ => (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (f i) μ : ℝ)))
    (hg : ∀ i, measurable_bounded_measurable_bounded_integrals (fun μ => (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (g i) μ : ℝ))) :
    defect_log p n f g = ∫ μ, ∑ i ∈ Finset.range n, ((additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (f i) μ : ℝ) - additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (g i) μ) ^ 2
      ∂entropy_decomposition_determinant.probabilistic_independence_bounds.inverse_measure_on_Ico p :=
  integral_finset_sum_measurable_bounded_integrals _ fun i _ => by have := (hf i).comp_2 (hg i); simpa only [sq] using this.mul this

theorem index_bound_from_hypothesis (h : hypothesis_bundle_sequence_construction_and_weighted_identities t lam e S k i₀ n om) : i₀ ≤ n := by
  have h1 := h.h_threshold_8
  have h2 : 0 < 1 / (2 * e) := by have := h.chain_edge_lengths_positive; positivity
  exact_mod_cast (by linarith : (i₀ : ℝ) ≤ n)


theorem lam_is_positive (h : hypothesis_bundle_sequence_construction_and_weighted_identities t lam e S k i₀ n om) : 0 < lam := by
  have ht := h.good_regime_t_positive
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast h.k_pos
  rw [h.log_sum_expansion]
  positivity

theorem t_times_truncated_eq_min (h : hypothesis_bundle_sequence_construction_and_weighted_identities t lam e S k i₀ n om) {μ : ℝ} (hμ : 0 < μ) :
    t * sequence_construction_and_weighted_identities.complement_weight t μ = min μ t := by
  have ht := h.good_regime_t_positive
  unfold sequence_construction_and_weighted_identities.complement_weight capped_ratio
  rw [max_eq_left hμ.le]
  rcases le_total μ t with hle | hle
  · rw [min_eq_right ((div_le_one ht).2 hle), min_eq_left hle, mul_div_cancel₀ _ ht.ne']
  · rw [min_eq_left ((one_le_div ht).2 hle), min_eq_right hle, mul_one]

theorem lam_times_scaled_eq_identity (h : hypothesis_bundle_sequence_construction_and_weighted_identities t lam e S k i₀ n om) {μ : ℝ} (hμ : 0 < μ) :
    lam * sequence_construction_and_weighted_identities.build_lattice_element lam μ = μ := by
  unfold sequence_construction_and_weighted_identities.build_lattice_element uncapped_ratio
  rw [max_eq_left hμ.le, mul_div_cancel₀ _ (lam_is_positive h).ne']


omit [Fact p.Prime] in
theorem integrability_of_product_sum {f g : ℕ → ℝ → ℝ≥0} (hf : ∀ i, measurable_bounded_measurable_bounded_integrals (fun μ => (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (f i) μ : ℝ)))
    (hg : ∀ i, measurable_bounded_measurable_bounded_integrals (fun μ => (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (g i) μ : ℝ))) :
    measurable_bounded_measurable_bounded_integrals (fun μ => ∑ i ∈ Finset.range n, (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (f i) μ : ℝ) * additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (g i) μ) :=
  measurable_bounded_measurable_bounded_integrals.marginalize _ fun i _ => (hf i).mul (hg i)

omit [Fact p.Prime] in
theorem integrability_of_sum {f : ℕ → ℝ → ℝ≥0} (hf : ∀ i, measurable_bounded_measurable_bounded_integrals (fun μ => (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (f i) μ : ℝ))) :
    measurable_bounded_measurable_bounded_integrals (fun μ => ∑ i ∈ Finset.range n, (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (f i) μ : ℝ)) :=
  measurable_bounded_measurable_bounded_integrals.marginalize _ fun i _ => hf i

end additive_combinatorics_sieve.measurable_bounded_integrability
