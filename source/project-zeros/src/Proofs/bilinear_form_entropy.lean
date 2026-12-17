module
public import Proofs.height_approximation_data
public import Proofs.spectrum_truncation
public import Proofs.cone_set_integrability
public import Proofs.add_circle_log_map
public import Proofs.modular_pair_constructions_2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.entropy_bilinear_form_identities
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Cone additive_combinatorics_sieve.sequence_construction_and_weighted_identities additive_combinatorics_sieve.measurable_bounded_integrals

variable {p : ℕ} [Fact p.Prime]

theorem smul_commutes_with {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (c : ℝ≥0) : decreasing_truncated_sequence_prop n (c • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul c, ⟨c * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · exact mul_le_mul_of_nonneg_left (hB m μ) (by positivity)
  · exact mul_le_mul_of_nonneg_left (hd m μ) (by positivity)
  · simp [hz m hm']

theorem monotone_step_function {i n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop i a) (h : i ≤ n) : decreasing_truncated_sequence_prop n a :=
  ⟨ha.1, ha.2.1, ha.2.2.1, fun m hm => ha.2.2.2 m (h.trans hm)⟩

theorem entropy_real_part : (inverse_measure_on_Ico p).real Set.univ = Real.log p := by
  have h2 : (Measure.map Real.log (inverse_measure_on_Ico p)) Set.univ = (inverse_measure_on_Ico p) Set.univ := by
    rw [Measure.map_apply Real.measurable_log MeasurableSet.univ, Set.preimage_univ]
  rw [embedding_homomorphism_construction.log_pushforward_of_Ico, Measure.restrict_apply_univ, Real.volume_Ico, zero_add, sub_zero] at h2
  rw [measureReal_def, ← h2,
    ENNReal.toReal_ofReal (Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le))]

theorem bilinear_form_upper_bound_entropy_bilinear_form_identities {f g : ℝ → ℝ≥0} {F G : ℝ} (hf : ∀ μ, (f μ : ℝ) ≤ F) (hg : ∀ μ, (g μ : ℝ) ≤ G)
    (hF : 0 ≤ F) : inner_product_module_map_teichmuller p f g ≤ F * G * Real.log p := by
  have := orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.cone_measure_is_finite (p := p)
  have h := norm_integral_le_of_norm_le_const (μ := inverse_measure_on_Ico p) (f := fun μ => (f μ : ℝ) * g μ) (C := F * G)
    (Filter.Eventually.of_forall fun μ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul (hf μ) (hg μ) (by positivity) hF)
  rw [entropy_real_part, Real.norm_eq_abs] at h
  unfold inner_product_module_map_teichmuller
  exact (le_abs_self _).trans h

theorem summed_bilinear_form_bound {n : ℕ} {f g : ℕ → ℝ → ℝ≥0} {F G : ℝ} (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hf : ∀ m, ∀ μ ∈ open_interval_one_to_p p, (f m μ : ℝ) ≤ F) (hg : ∀ m, ∀ μ ∈ open_interval_one_to_p p, (g m μ : ℝ) ≤ G) :
    ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (f m)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (g m)) ≤ n * (F * G * Real.log p) := by
  have hc : ∀ (u : ℕ → ℝ → ℝ≥0) (U : ℝ), 0 ≤ U → (∀ m, ∀ μ ∈ open_interval_one_to_p p, (u m μ : ℝ) ≤ U) →
      ∀ m μ, (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (u m) μ : ℝ) ≤ U := by
    intro u U hU hu m μ
    by_cases hμ : μ ∈ open_interval_one_to_p p
    · simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ]; exact hu m μ hμ
    · simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_notMem hμ, NNReal.coe_zero]; exact hU
  calc _ ≤ ∑ m ∈ Finset.range n, F * G * Real.log p :=
        Finset.sum_le_sum fun m _ => bilinear_form_upper_bound_entropy_bilinear_form_identities (hc f F hF hf m) (hc g G hG hg m) hF
    _ = n * (F * G * Real.log p) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem entropy_smul_entropy_bilinear_form_identities (c : ℝ≥0) (f g : ℝ → ℝ≥0) :
    inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c • f)) g = c * inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f) g := by
  unfold inner_product_module_map_teichmuller
  rw [← integral_const_mul]
  congr 1; funext μ
  by_cases hμ : μ ∈ open_interval_one_to_p p <;> simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, hμ, mul_assoc]

theorem linear_in_first (n : ℕ) (c : ℝ≥0) (a b C : ℕ → ℝ → ℝ≥0) :
    cross_sum_p_adic p n (c • a + c • b) C = c * cross_sum_p_adic p n (fun i μ => a i μ + b i μ) C := by
  unfold cross_sum_p_adic
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (c • a + c • b) i = c • fun μ => a i μ + b i μ := by funext μ; simp [mul_add]
  rw [this, entropy_smul_entropy_bilinear_form_identities]

theorem entropy_additivity_entropy_bilinear_form_identities {f g h : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B) (hgb : ∃ B : ℝ≥0, ∀ μ, g μ ≤ B) (h_bounded_poly : ∃ B : ℝ≥0, ∀ μ, h μ ≤ B) :
    inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (f + g)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p h) =
      inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p h) + inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p g) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p h) := by
  have := orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.cone_measure_is_finite (p := p)
  obtain ⟨germ_at_zero, h_m_bound⟩ := h_bounded_poly
  have hI : ∀ u : ℝ → ℝ≥0, Measurable u → (∃ B : ℝ≥0, ∀ μ, u μ ≤ B) →
      Integrable (fun μ => (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p u μ : ℝ) * additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p h μ) (inverse_measure_on_Ico p) := by
    rintro u hu ⟨B, hB⟩
    refine Integrable.of_bound (((hu.indicator cone_set_is_measurable).coe_nnreal_real).mul
      ((hh.indicator cone_set_is_measurable).coe_nnreal_real)).aestronglyMeasurable ((B : ℝ) * germ_at_zero)
      (Filter.Eventually.of_forall fun μ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul (NNReal.coe_le_coe.2 ((Set.indicator_le_self _ _ μ).trans (hB μ)))
      (NNReal.coe_le_coe.2 ((Set.indicator_le_self _ _ μ).trans (h_m_bound μ))) (by positivity) (by positivity)
  unfold inner_product_module_map_teichmuller
  rw [← integral_add (hI f hf hfb) (hI g hg hgb)]
  congr 1; funext μ
  by_cases hμ : μ ∈ open_interval_one_to_p p <;> simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, hμ, add_mul]

theorem integral_product_invariance {f f' g : ℝ → ℝ≥0} (h : ∀ μ ∈ open_interval_one_to_p p, f μ * g μ = f' μ * g μ) :
    inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p g) = inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f') (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p g) := by
  unfold inner_product_module_map_teichmuller; congr 1; funext μ
  by_cases hμ : μ ∈ open_interval_one_to_p p
  · simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ]; exact_mod_cast h μ hμ
  · simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, hμ]

theorem integral_difference_measure_identity (hw : prime_interval_and_condition_prop) {f g : ℝ → ℝ≥0} (hfg : ∀ μ ∈ open_interval_one_to_p p, g μ ≤ f μ) :
    inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (fun μ => f μ - g μ)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p toNNReal_2) = ∫ μ in open_interval_one_to_p p, ((f μ : ℝ) - g μ) * μ ∂inverse_measure_on_Ico p := by
  unfold inner_product_module_map_teichmuller
  rw [← integral_indicator cone_set_is_measurable]
  congr 1; funext μ
  by_cases hμ : μ ∈ open_interval_one_to_p p
  · have h1 := (spectrum_member_strict_bounds hw hμ).1
    simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ, toNNReal_2, NNReal.coe_sub (hfg μ hμ),
      Real.coe_toNNReal _ (by linarith : (0 : ℝ) ≤ μ)]
  · simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, hμ]

theorem pair_preserves_property {n : ℕ} {E₁ E₂ L L' : product_finite_type → ZMod (p ^ n)} {v : OnePoint (ZMod p)}
    (hE : uniform_random_variable (shifted_pair E₁ E₂)) (hF : cone_relation E₁ E₂ v L L') : uniform_random_variable (shifted_pair L L') := by
  obtain ⟨g, hg, rfl, rfl, -⟩ := hF
  exact modular_pair_constructions.unit_matrix_preserves_relation hE ((Matrix.isUnit_iff_isUnit_det g).2 hg)

theorem pairwise_fst {n : ℕ} {L L' : product_finite_type → ZMod (p ^ n)} (h : uniform_random_variable (shifted_pair L L')) : uniform_random_variable L := h.fst_2

theorem pairwise_snd {n : ℕ} {L L' : product_finite_type → ZMod (p ^ n)} (h : uniform_random_variable (shifted_pair L L')) : uniform_random_variable L' := h.snd

theorem evaluation_agrees_on_set {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {N : Finset (OnePoint (ZMod p))} {z z' : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) → W.M.F} {ξ : linear_recurrence_and_polynomial_bounds p W.M}
    (h : ∀ v ∈ N, z (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v) = z' (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v)) :
    martingale_type_via_monotone_linear_growth.divisibility_relation (N.map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p)) z ξ = martingale_type_via_monotone_linear_growth.divisibility_relation (N.map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p)) z' ξ := by
  unfold martingale_type_via_monotone_linear_growth.divisibility_relation
  rw [Finset.sum_map, Finset.sum_map, Finset.sum_congr rfl fun v boolean_component_weight => by rw [h v boolean_component_weight]]

end additive_combinatorics_sieve.entropy_bilinear_form_identities
