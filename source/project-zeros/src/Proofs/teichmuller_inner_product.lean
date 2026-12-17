module
public import Proofs.cone_pairing_decomposition
import Proofs.p_adic_grid_measure
import Proofs.power_map_measurable_approx

@[expose] public section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open probabilistic_independence_bounds orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition

def open_interval_one_to_p (p : ℕ) : Set ℝ := Set.Ioo 1 p
def approximation_transfer_3 (p : ℕ) [Fact p.Prime] (γ : ℝ → ℝ≥0) : Prop := measurable_bdd_above_on_Ico p γ ∧ ∀ μ ∉ open_interval_one_to_p p, γ μ = 0
def combined_subspace (U : Set ℝ) : ℝ → ℝ≥0 := U.indicator Real.toNNReal
def indicator_one_on_support (p : ℕ) : ℝ → ℝ≥0 := (open_interval_one_to_p p).indicator 1
def inner_product_module_map_teichmuller (p : ℕ) [Fact p.Prime] (γ γ' : ℝ → ℝ≥0) : ℝ := ∫ μ, (γ μ * γ' μ : ℝ) ∂inverse_measure_on_Ico p
def integral_single (p : ℕ) [Fact p.Prime] (γ : ℝ → ℝ≥0) : ℝ := ∫ μ, (γ μ : ℝ) ∂inverse_measure_on_Ico p
def l2_distance_squared (p : ℕ) [Fact p.Prime] (γ γ' : ℝ → ℝ≥0) : ℝ := ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂inverse_measure_on_Ico p

variable {p : ℕ} [Fact p.Prime] {γ γ' : ℝ → ℝ≥0} {U : Set ℝ} {η l : ℝ}
theorem approximation_transfer_3.zero_2 : approximation_transfer_3 p 0 := ⟨cone_pairing_decomposition.zero_is_valid_weight, fun _ _ => rfl⟩
theorem approximation_transfer_3.add (h : approximation_transfer_3 p γ) (h' : approximation_transfer_3 p γ') : approximation_transfer_3 p (γ + γ') :=
  ⟨h.1.add h'.1, fun μ hμ => by simp [h.2 μ hμ, h'.2 μ hμ]⟩
theorem approximation_transfer_3.smul (h : approximation_transfer_3 p γ) (c : ℝ≥0) : approximation_transfer_3 p (c • γ) :=
  ⟨h.1.smul c, fun μ hμ => by simp [h.2 μ hμ]⟩
theorem approximation_transfer_3.comp_2 (h : approximation_transfer_3 p γ) (h' : Measurable γ') : approximation_transfer_3 p (γ - γ') :=
  ⟨h.1.comp_2 h', fun μ hμ => by simp [h.2 μ hμ]⟩
theorem approximation_transfer_3.marginalize {ι : Type} {s : Finset ι} {f : ι → ℝ → ℝ≥0} (h : ∀ i ∈ s, approximation_transfer_3 p (f i)) :
    approximation_transfer_3 p (∑ i ∈ s, f i) :=
  ⟨cone_pairing_decomposition.cone_sum_closure fun i hi => (h i hi).1, fun μ hμ => by
    rw [Finset.sum_apply]; exact Finset.sum_eq_zero fun i hi => (h i hi).2 μ hμ⟩
private theorem property_indicator (h : measurable_bdd_above_on_Ico p γ) (hU : MeasurableSet U) (hU' : U ⊆ open_interval_one_to_p p) :
    approximation_transfer_3 p (U.indicator γ) :=
  ⟨h.pred_dom_indicator hU, fun _ hμ => Set.indicator_of_notMem (fun h'' => hμ (hU' h'')) _⟩
theorem property_of_base_function : approximation_transfer_3 p (indicator_one_on_support p) :=
  property_indicator (U := open_interval_one_to_p p) cone_pairing_decomposition.one_is_unit_mod_p measurableSet_Ioo le_rfl
theorem property_of_transformed_function (h : shift_join η l ⊆ open_interval_one_to_p p) : approximation_transfer_3 p (interval_indicator_probabilistic_independence_bounds_3 η l) :=
  property_indicator (U := shift_join η l) cone_pairing_decomposition.one_is_unit_mod_p measurableSet_Ioo h
theorem integrable_indicator_set (hU : MeasurableSet U) (h : U ⊆ open_interval_one_to_p p) : approximation_transfer_3 p (combined_subspace U) := property_indicator measurable_bdd_above_on_Ico.pred_dom_toNNReal hU h
theorem distance_identity_module_map_teichmuller (h : measurable_bdd_above_on_Ico p γ) (h' : measurable_bdd_above_on_Ico p γ') :
    l2_distance_squared p γ γ' = inner_product_module_map_teichmuller p γ γ + inner_product_module_map_teichmuller p γ' γ' - 2 * inner_product_module_map_teichmuller p γ γ' :=
  measurable_bdd_above_on_Ico.integral_difference_squared orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.support_in_Ico h h'
theorem p_functional_additive_in_second_arg (h : measurable_bdd_above_on_Ico p γ) (h' : measurable_bdd_above_on_Ico p γ') {δ : ℝ → ℝ≥0} (hδ : measurable_bdd_above_on_Ico p δ) :
    inner_product_module_map_teichmuller p δ (γ + γ') = inner_product_module_map_teichmuller p δ γ + inner_product_module_map_teichmuller p δ γ' := by
  simp only [inner_product_module_map_teichmuller, Pi.add_apply, NNReal.coe_add, mul_add]
  exact integral_add (by simpa using (hδ.mul h).smooth_function_integrable orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.support_in_Ico)
    (by simpa using (hδ.mul h').smooth_function_integrable orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.support_in_Ico)
omit [Fact p.Prime] in
private theorem difference_squared_integrable (h : measurable_bdd_above_on_Ico p γ) (h' : measurable_bdd_above_on_Ico p γ') :
    Integrable (fun μ => ((γ μ : ℝ) - γ' μ) ^ 2) (inverse_measure_on_Ico p) :=
  ((h.mem_lp orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.support_in_Ico).sub (h'.mem_lp orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.support_in_Ico)).integrable_sq
private theorem triangle_inequality_via_intermediate (h : measurable_bdd_above_on_Ico p γ) (h' : measurable_bdd_above_on_Ico p γ') {δ : ℝ → ℝ≥0} (hδ : measurable_bdd_above_on_Ico p δ) :
    l2_distance_squared p γ γ' ≤ 2 * l2_distance_squared p γ δ + 2 * l2_distance_squared p δ γ' := by
  have i_two_ge_one := (difference_squared_integrable h hδ).const_mul 2
  have alpha_plus_three_le_two_pow_i_two := (difference_squared_integrable hδ h').const_mul 2
  rw [l2_distance_squared, l2_distance_squared, l2_distance_squared, ← integral_const_mul, ← integral_const_mul, ← integral_add i_two_ge_one alpha_plus_three_le_two_pow_i_two]
  refine integral_mono (difference_squared_integrable h h') (i_two_ge_one.add alpha_plus_three_le_two_pow_i_two) fun μ => ?_
  dsimp only
  nlinarith [sq_nonneg ((γ μ : ℝ) - 2 * δ μ + γ' μ)]
theorem existence_interval_with_given_bounds (hp : 7 ≤ p) {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ p)
    (short : 5 * b < 6 * a) :
    ∃ η l, probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l ∧ lo η l = a ∧ hi_expand η l = b := by
  have hs : 0 < 2 * a + b := by linarith
  have e1 : lo (4 * (b - a) / (2 * a + b)) ((2 * a + b) / 3) = a := by rw [lo]; field_simp; ring
  have e2 : hi_expand (4 * (b - a) / (2 * a + b)) ((2 * a + b) / 3) = b := by rw [hi_expand]; field_simp; ring
  exact ⟨_, _, construct_grid_approximation_measure hp (div_pos (by linarith) hs) ((div_lt_iff₀ hs).2 (by linarith))
    (by linarith) (by rw [e1, e2]; exact ⟨ha, hb⟩), e1, e2⟩
private theorem approximation_by_continuous_admissible (h : approximation_transfer_3 p γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → ℝ≥0, Continuous g ∧ measurable_bdd_above_on_Ico p g ∧ l2_distance_squared p γ ((open_interval_one_to_p p).indicator g) ≤ ε := by
  have hL := h.1.mem_lp orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.support_in_Ico
  have hL2 : MemLp (fun μ => (γ μ : ℝ)) (ENNReal.ofReal 2) (inverse_measure_on_Ico p) := by simpa using hL
  obtain ⟨f, hf, h_diff_det_2⟩ := hL2.exists_boundedContinuous_integral_rpow_sub_le two_pos hε
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs] at hf
  have hf2 : MemLp f 2 (inverse_measure_on_Ico p) := by simpa using h_diff_det_2
  refine ⟨fun μ => (f μ).toNNReal, continuous_real_toNNReal.comp f.continuous,
    ⟨(continuous_real_toNNReal.comp f.continuous).measurable, ‖f‖.toNNReal, ?_⟩,
    le_trans (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (hL.sub hf2).integrable_sq
      (ae_of_all _ fun μ => ?_)) hf⟩
  · rintro _ ⟨μ, -, rfl⟩
    exact Real.toNNReal_le_toNNReal ((Real.le_norm_self _).trans (f.norm_coe_le_norm μ))
  · have h0 : (0 : ℝ) ≤ γ μ := (γ μ).2
    show ((γ μ : ℝ) - ((open_interval_one_to_p p).indicator (fun μ => (f μ).toNNReal) μ : ℝ≥0)) ^ 2 ≤
      ((γ μ : ℝ) - f μ) ^ 2
    by_cases hμ : μ ∈ open_interval_one_to_p p
    · rw [Set.indicator_of_mem hμ]
      rcases le_total 0 (f μ) with rational_in_zmultiples_implies_zero | rational_in_zmultiples_implies_zero
      · rw [Real.coe_toNNReal _ rational_in_zmultiples_implies_zero]
      · rw [Real.toNNReal_of_nonpos rational_in_zmultiples_implies_zero, NNReal.coe_zero]; nlinarith
    · rw [Set.indicator_of_notMem hμ, h.2 μ hμ, NNReal.coe_zero]; nlinarith [sq_nonneg (f μ)]
theorem finite_partition_approximation (hp : 7 ≤ p) (h : approximation_transfer_3 p γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (η l : Fin k → ℝ) (c : Fin k → ℝ≥0),
      (∀ i, probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p (η i) (l i) ∧ shift_join (η i) (l i) ⊆ open_interval_one_to_p p) ∧
      l2_distance_squared p γ (∑ i, c i • interval_indicator_probabilistic_independence_bounds_3 (η i) (l i)) < ε := by
  obtain ⟨g, alg_elem_in_bot_over_alg_closed, hg, h_n⟩ := approximation_by_continuous_admissible h (ε := ε / 4) (by positivity)
  obtain ⟨η, Λ, -, hW, hsub, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ :=
    exists_step_function_coupling hp isOpen_Ioo subset_rfl alg_elem_in_bot_over_alg_closed hg (ε := ε / 4) (by positivity)
  let e := Λ.equivFin.symm
  refine ⟨Λ.card, fun _ => η, fun i => e i, fun i => g (lo η (e i)),
    fun i => ⟨hW.par _ (e i).2, hsub _ (e i).2⟩, ?_⟩
  have hs : ∑ i, g (lo η (e i)) • interval_indicator_probabilistic_independence_bounds_3 η (e i) = ∑ l ∈ Λ, g (lo η l) • interval_indicator_probabilistic_independence_bounds_3 η l := by
    rw [← Finset.sum_coe_sort Λ]; exact Fintype.sum_equiv e _ _ fun _ => rfl
  have h_psi_prop_2 : l2_distance_squared p ((open_interval_one_to_p p).indicator g) (∑ l ∈ Λ, g (lo η l) • interval_indicator_probabilistic_independence_bounds_3 η l) < ε / 4 := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  have hS := cone_pairing_decomposition.cone_sum_closure fun l (_ : l ∈ Λ) => (indicator_measure_property (p := p) η l).smul (g (lo η l))
  rw [hs]
  linarith [triangle_inequality_via_intermediate (δ := (open_interval_one_to_p p).indicator g) h.1 hS (hg.pred_dom_indicator measurableSet_Ioo)]
theorem open_set_approximation_module_map_teichmuller_3 (hp : 7 ≤ p) (hU : IsOpen U) (h : U ⊆ open_interval_one_to_p p) {ε : ℝ} (hε : 0 < ε) :
    ∃ (η : ℝ) (Λ : Finset ℝ), η < ε ∧ cone_pairing_decomposition.valid_partition_condition_cone_pairing_decomposition p η Λ ∧ (∀ l ∈ Λ, shift_join η l ⊆ U) ∧
      l2_distance_squared p (combined_subspace U) (∑ l ∈ Λ, (lo η l).toNNReal • interval_indicator_probabilistic_independence_bounds_3 η l) < ε :=
  exists_step_function_coupling hp hU h continuous_real_toNNReal measurable_bdd_above_on_Ico.pred_dom_toNNReal hε
omit [Fact p.Prime] in
private theorem partition_of_unity_decomposition_module_map_teichmuller {Λ : Finset ℝ} (h : cone_pairing_decomposition.valid_partition_condition_cone_pairing_decomposition p η Λ) {f : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (on : ∀ l ∈ Λ, ∀ μ ∈ shift_join η l, f μ = F l μ)
    (off : ∀ μ, (∀ l ∈ Λ, μ ∉ shift_join η l) → f μ = 0) (μ : ℝ) :
    f μ = ∑ l ∈ Λ, F l μ * interval_indicator_probabilistic_independence_bounds_3 η l μ := by
  by_cases hμ : ∃ l ∈ Λ, μ ∈ shift_join η l
  · obtain ⟨l, hl, h_mu_property⟩ := hμ
    rw [Finset.sum_eq_single_of_mem l hl fun l' hl' e => by
      simp [interval_indicator_probabilistic_independence_bounds_3, Set.indicator_of_notMem fun h' =>
         e (cone_pairing_decomposition.kernel_support_separation h.disjoint_spans_preserved hl' hl h' h_mu_property)]]
    simp [interval_indicator_probabilistic_independence_bounds_3, h_mu_property, on l hl μ h_mu_property]
  · simp only [not_exists, not_and] at hμ
    rw [off μ hμ]
    exact (Finset.sum_eq_zero fun l hl => by simp [interval_indicator_probabilistic_independence_bounds_3, hμ l hl]).symm
omit [Fact p.Prime] in
private theorem indicator_on_partition_interval {Λ : Finset ℝ} (h : cone_pairing_decomposition.valid_partition_condition_cone_pairing_decomposition p η Λ) (hl : l ∈ Λ) {μ : ℝ}
    (hμ : μ ∈ shift_join η l) :
    (combined_subspace (⋃ l ∈ Λ, shift_join η l) μ : ℝ) = μ := by
  have hP := h.par l hl
  have : 0 < lo η l := mul_pos (by linarith [hP.sum_le_sqrt_bound]) (by linarith [hP.eta_lt_quarter])
  rw [combined_subspace, Set.indicator_of_mem (Set.mem_iUnion₂.2 ⟨l, hl, hμ⟩)]
  exact Real.coe_toNNReal _ (by linarith [hμ.1])
private theorem indicator_outside_set_zero {Λ : Finset ℝ} {μ : ℝ} (hμ : ∀ l ∈ Λ, μ ∉ shift_join η l) :
    combined_subspace (⋃ l ∈ Λ, shift_join η l) μ = 0 := by
  rw [combined_subspace, Set.indicator_of_notMem]; simpa using hμ
omit [Fact p.Prime] in
private theorem polynomial_times_bump_integrable (n : ℕ) :
    Integrable (fun μ => μ ^ n * (interval_indicator_probabilistic_independence_bounds_3 η l μ : ℝ)) (inverse_measure_on_Ico p) := by
  have : (fun μ => μ ^ n * (interval_indicator_probabilistic_independence_bounds_3 η l μ : ℝ)) = (shift_join η l).indicator (fun μ => μ ^ n) := by
    ext μ; by_cases hμ : μ ∈ shift_join η l <;> simp [interval_indicator_probabilistic_independence_bounds_3, hμ]
  rw [this]; exact (integrable_indicator_iff (s := shift_join η l) measurableSet_Ioo).2 <|
    ((continuous_pow n).continuousOn.integrableOn_compact isCompact_Icc).mono_set
       Set.Ioo_subset_Icc_self
theorem partition_integral_and_bound {Λ : Finset ℝ} (h : cone_pairing_decomposition.valid_partition_condition_cone_pairing_decomposition p η Λ) {lam : ℝ} (hl : ∀ l ∈ Λ, hi_expand η l ≤ lam) :
    inner_product_module_map_teichmuller p (combined_subspace (⋃ l ∈ Λ, shift_join η l)) (combined_subspace (⋃ l ∈ Λ, shift_join η l)) =
      ∑ l ∈ Λ, (hi_expand η l ^ 2 - lo η l ^ 2) / 2 ∧
    integral_single p (combined_subspace (⋃ l ∈ Λ, shift_join η l)) = ∑ l ∈ Λ, (hi_expand η l - lo η l) ∧
    l2_distance_squared p (combined_subspace (⋃ l ∈ Λ, shift_join η l)) (∑ l ∈ Λ, (lo η l).toNNReal • interval_indicator_probabilistic_independence_bounds_3 η l) ≤
      (η * lam) ^ 2 * (Λ.card * log_ratio_expr η) := by
  have hA (l : ℝ) := (indicator_measure_property (p := p) η l).smooth_function_integrable orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.support_in_Ico
  have key (n : ℕ) (hn : n ≠ 0) (μ : ℝ) := partition_of_unity_decomposition_module_map_teichmuller (F := fun _ μ => μ ^ n) h
    (f := fun μ => (combined_subspace (⋃ l ∈ Λ, shift_join η l) μ : ℝ) ^ n) (fun l hl μ hμ => by rw [indicator_on_partition_interval h hl hμ])
    (fun μ hμ => by simp [indicator_outside_set_zero hμ, hn]) μ
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.sum_congr rfl fun l hl => (valid_params_probabilistic_independence_bounds.three_integral_identities (h.par l hl)).2.2.symm,
      ← integral_finsetSum _ fun l _ => polynomial_times_bump_integrable 2]
    exact integral_congr_ae (ae_of_all _ fun μ => by simpa [sq] using key 2 two_ne_zero μ)
  · rw [Finset.sum_congr rfl fun l hl => (valid_params_probabilistic_independence_bounds.three_integral_identities (h.par l hl)).2.1.symm,
      ← integral_finsetSum _ fun l _ => by simpa using polynomial_times_bump_integrable (p := p) (η := η) 1]
    exact integral_congr_ae (ae_of_all _ fun μ => by simpa using key 1 one_ne_zero μ)
  rw [l2_distance_squared]
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    (integrable_finsetSum Λ fun l _ => (hA l).const_mul ((η * lam) ^ 2))
      (ae_of_all _ fun μ => ?_)).trans_eq ?_
  · beta_reduce
    by_cases hμ : ∃ l ∈ Λ, μ ∈ shift_join η l
    · obtain ⟨l, hl', hμ⟩ := hμ
      have hP := h.par l hl'
      obtain ⟨h1, h2⟩ := id hμ
      have is_homogeneous := hl l hl'
      simp only [lo, hi_expand] at h1 h2 is_homogeneous
      have h_eta_in_index := mul_pos hP.eta_pos (by linarith [hP.sum_le_sqrt_bound] : (0 : ℝ) < l)
      have hle : l ≤ lam := by nlinarith [hP.eta_pos, hP.sum_le_sqrt_bound]
      have := mul_le_mul_of_nonneg_left hle hP.eta_pos.le
      refine le_trans ?_ (Finset.single_le_sum (fun l _ => by positivity) hl')
      rw [indicator_on_partition_interval h hl' hμ, partition_of_identity_grid_approximation_measure h.disjoint_spans_preserved _ hl' hμ, Real.coe_toNNReal (lo η l)
        (mul_pos (by linarith [hP.sum_le_sqrt_bound]) (by linarith [hP.eta_lt_quarter])).le]
      simp only [interval_indicator_probabilistic_independence_bounds_3, Set.indicator_of_mem hμ, Pi.one_apply, NNReal.coe_one, mul_one]
      exact pow_le_pow_left₀ (by rw [lo]; linarith) (by rw [lo]; nlinarith) 2
    · simp only [not_exists, not_and] at hμ
      rw [indicator_outside_set_zero hμ, sum_eval_zero_outside_support _ hμ, NNReal.coe_zero, sub_zero, sq, mul_zero]
      exact Finset.sum_nonneg fun l _ => by positivity
  rw [integral_finsetSum _ fun l _ => (hA l).const_mul _, Finset.sum_congr rfl fun l hl' => by
    rw [integral_const_mul, (valid_params_probabilistic_independence_bounds.three_integral_identities (h.par l hl')).1], Finset.sum_const, nsmul_eq_mul]
  ring
end entropy_decomposition_determinant.module_map_teichmuller
