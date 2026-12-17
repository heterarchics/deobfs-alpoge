module
public import Proofs.cone_pairing_decomposition
import Proofs.inverse_density_grid_measure
import Proofs.measurable_bounded_power_map_properties

@[expose] public section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open probabilistic_independence_bounds orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition

def support_interval (p : ℕ) : Set ℝ := Set.Ioo 2 (p / 2)
def approximation_transfer_3 (p : ℕ) [Fact p.Prime] (γ : ℝ → ℝ≥0) : Prop := measurable_bdd_above_condition p γ ∧ ∀ μ ∉ support_interval p, γ μ = 0
def indicator_nnreal_module_map_teichmuller (U : Set ℝ) : ℝ → ℝ≥0 := U.indicator Real.toNNReal
def indicator_one_on_support (p : ℕ) : ℝ → ℝ≥0 := (support_interval p).indicator 1
def inner_product_module_map_teichmuller (p : ℕ) [Fact p.Prime] (γ γ' : ℝ → ℝ≥0) : ℝ := ∫ μ, (γ μ * γ' μ : ℝ) ∂inverse_density_measure p
def integral_single (p : ℕ) [Fact p.Prime] (γ : ℝ → ℝ≥0) : ℝ := ∫ μ, (γ μ : ℝ) ∂inverse_density_measure p
def l2_distance_squared (p : ℕ) [Fact p.Prime] (γ γ' : ℝ → ℝ≥0) : ℝ := ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂inverse_density_measure p

variable {p : ℕ} [Fact p.Prime] {γ γ' : ℝ → ℝ≥0} {U : Set ℝ} {η l : ℝ}

theorem approximation_transfer_3.zero_2 : approximation_transfer_3 p 0 := ⟨cone_pairing_decomposition.zero_orthogonal_lift_decomposition, fun _ _ => rfl⟩
theorem approximation_transfer_3.add (h : approximation_transfer_3 p γ) (h' : approximation_transfer_3 p γ') : approximation_transfer_3 p (γ + γ') :=
  ⟨h.1.add h'.1, fun μ hμ => by rw [Pi.add_apply, h.2 μ hμ, h'.2 μ hμ, add_zero]⟩
theorem approximation_transfer_3.smul (h : approximation_transfer_3 p γ) (c : ℝ≥0) : approximation_transfer_3 p (c • γ) :=
  ⟨h.1.smul c, fun μ hμ => by rw [Pi.smul_apply, h.2 μ hμ, smul_zero]⟩
theorem approximation_transfer_3.sub_2 (h : approximation_transfer_3 p γ) (h' : Measurable γ') : approximation_transfer_3 p (γ - γ') :=
  ⟨h.1.sub_2 h', fun μ hμ => by rw [Pi.sub_apply, h.2 μ hμ, zero_tsub]⟩
theorem approximation_transfer_3.eval_finset_sum_valuation_height_bounds_5 {ι : Type} {s : Finset ι} {f : ι → ℝ → ℝ≥0} (h : ∀ i ∈ s, approximation_transfer_3 p (f i)) : approximation_transfer_3 p (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => approximation_transfer_3.add) approximation_transfer_3.zero_2 h
private theorem integrable_indicator_of_integrable (h : measurable_bdd_above_condition p γ) (hU : MeasurableSet U) (hU' : U ⊆ support_interval p) : approximation_transfer_3 p (U.indicator γ) :=
  ⟨h.admissible_indicator hU, fun _ hμ => Set.indicator_of_notMem (fun h => hμ (hU' h)) _⟩
theorem integrable_indicator_one : approximation_transfer_3 p (indicator_one_on_support p) := integrable_indicator_of_integrable cone_pairing_decomposition.one_is_unit_mod_p measurableSet_Ioo le_rfl
theorem integrable_charfunc (h : shift_join η l ⊆ support_interval p) : approximation_transfer_3 p (interval_indicator_probabilistic_independence_bounds_2 η l) := integrable_indicator_of_integrable cone_pairing_decomposition.one_is_unit_mod_p measurableSet_Ioo h
theorem integrable_indicator_set (hU : MeasurableSet U) (h : U ⊆ support_interval p) : approximation_transfer_3 p (indicator_nnreal_module_map_teichmuller U) := integrable_indicator_of_integrable measurable_bdd_above_condition.to_nnreal_instance hU h
theorem l2_distance_expansion (h : measurable_bdd_above_condition p γ) (h' : measurable_bdd_above_condition p γ') : l2_distance_squared p γ γ' = inner_product_module_map_teichmuller p γ γ + inner_product_module_map_teichmuller p γ' γ' - 2 * inner_product_module_map_teichmuller p γ γ' :=
  h.integral_difference_squared complement_zero_grid_approximation_measure h'
theorem inner_product_add_right (h : measurable_bdd_above_condition p γ) (h' : measurable_bdd_above_condition p γ') {δ : ℝ → ℝ≥0} (hδ : measurable_bdd_above_condition p δ) :
    inner_product_module_map_teichmuller p δ (γ + γ') = inner_product_module_map_teichmuller p δ γ + inner_product_module_map_teichmuller p δ γ' := by
  refine .trans ?_ (integral_add ((hδ.mul h).integrable_2 complement_zero_grid_approximation_measure) ((hδ.mul h').integrable_2 complement_zero_grid_approximation_measure))
  simp only [inner_product_module_map_teichmuller, Pi.add_apply, NNReal.coe_add, mul_add]

omit [Fact p.Prime] in
private theorem l2_distance_integrable (h : measurable_bdd_above_condition p γ) (h' : measurable_bdd_above_condition p γ') :
    Integrable (fun μ => ((γ μ : ℝ) - γ' μ) ^ 2) (inverse_density_measure p) :=
  ((h.X_memLp_two complement_zero_grid_approximation_measure).sub (h'.X_memLp_two complement_zero_grid_approximation_measure)).integrable_sq
private theorem triangle_inequality_measure (h : measurable_bdd_above_condition p γ) (h' : measurable_bdd_above_condition p γ') {δ : ℝ → ℝ≥0} (hδ : measurable_bdd_above_condition p δ) :
    l2_distance_squared p γ γ' ≤ 2 * l2_distance_squared p γ δ + 2 * l2_distance_squared p δ γ' := by
  have i₁ := (l2_distance_integrable h hδ).const_mul 2
  have i₂ := (l2_distance_integrable hδ h').const_mul 2
  rw [l2_distance_squared, l2_distance_squared, l2_distance_squared, ← integral_const_mul, ← integral_const_mul, ← integral_add i₁ i₂]
  refine integral_mono (l2_distance_integrable h h') (i₁.add i₂) fun μ => ?_
  simp only
  nlinarith [sq_nonneg ((γ μ : ℝ) - 2 * δ μ + γ' μ)]

set_option linter.unusedSectionVars false in
theorem existence_interval_partition (hp : 7 ≤ p) {a b : ℝ} (ha : 2 ≤ a) (hab : a < b) (hb : b ≤ p / 2) (short : 5 * b < 6 * a) :
    ∃ η l, probabilistic_independence_bounds.sieve_parameter_conditions p η l ∧ lo η l = a ∧ hi_embedding η l = b := by
  have pos : 0 < 2 * a + b := by linarith
  have h_lo_eq_a : lo (4 * (b - a) / (2 * a + b)) ((2 * a + b) / 3) = a := by
    rw [lo]
    field_simp
    ring
  have h_embedding_eq_3 : hi_embedding (4 * (b - a) / (2 * a + b)) ((2 * a + b) / 3) = b := by
    rw [hi_embedding]
    field_simp
    ring
  refine ⟨_, _, holds_under_bounds_grid_approximation_measure hp (div_pos (by linarith) pos) ?_ (by linarith) ⟨h_lo_eq_a.symm ▸ ha, h_embedding_eq_3.symm ▸ hb⟩, h_lo_eq_a, h_embedding_eq_3⟩
  rw [div_lt_iff₀ pos]
  linarith

private theorem approximation_by_indicator (h : approximation_transfer_3 p γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → ℝ≥0, Continuous g ∧ measurable_bdd_above_condition p g ∧ l2_distance_squared p γ ((support_interval p).indicator g) ≤ ε := by
  have two : ENNReal.ofReal 2 = 2 := by simp
  obtain ⟨f, close, mem⟩ := MemLp.exists_boundedContinuous_integral_rpow_sub_le two_pos
    (two.symm ▸ h.1.X_memLp_two (complement_zero_grid_approximation_measure (p := p))) hε
  have cont : Continuous fun μ => (f μ).toNNReal := continuous_real_toNNReal.comp f.continuous
  have invariant_extends_to_all_levels : measurable_bdd_above_condition p fun μ => (f μ).toNNReal := ⟨cont.measurable, ‖f‖.toNNReal, by
    rintro _ ⟨μ, -, rfl⟩
    exact Real.toNNReal_le_toNNReal (f.apply_le_norm μ)⟩
  refine ⟨_, cont, invariant_extends_to_all_levels, le_trans ?_ close⟩
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  refine integral_mono (l2_distance_integrable h.1 (invariant_extends_to_all_levels.admissible_indicator measurableSet_Ioo))
    ((h.1.X_memLp_two complement_zero_grid_approximation_measure).sub (two ▸ mem)).integrable_sq fun μ => ?_
  by_cases hμ : μ ∈ support_interval p
  · simp only [Set.indicator_of_mem hμ, Real.coe_toNNReal']
    rcases le_total (f μ) 0 with neg | pos
    · rw [max_eq_right neg]
      nlinarith [(γ μ).coe_nonneg]
    · rw [max_eq_left pos]
  · simp only [Set.indicator_of_notMem hμ, h.2 μ hμ, sub_self]
    simpa using sq_nonneg (f μ)

theorem finite_sum_approximation_module_map_teichmuller (hp : 7 ≤ p) (h : approximation_transfer_3 p γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (η l : Fin k → ℝ) (c : Fin k → ℝ≥0), (∀ i, probabilistic_independence_bounds.sieve_parameter_conditions p (η i) (l i) ∧ shift_join (η i) (l i) ⊆ support_interval p) ∧
      l2_distance_squared p γ (∑ i, c i • interval_indicator_probabilistic_independence_bounds_2 (η i) (l i)) < ε := by
  obtain ⟨g, cont, invariant_extends_to_all_levels, close⟩ := approximation_by_indicator h (ε := ε / 4) (by linarith)
  obtain ⟨η, Λ, -, union_of_intervals, sub, close'⟩ :=
    pairing_extension (U := support_interval p) hp isOpen_Ioo le_rfl cont invariant_extends_to_all_levels (ε := ε / 4) (by linarith)
  refine ⟨Λ.card, fun _ => η, fun i => Λ.equivFin.symm i, fun i => g (lo η (Λ.equivFin.symm i)),
    fun i => ⟨union_of_intervals.par _ (Λ.equivFin.symm i).2, sub _ (Λ.equivFin.symm i).2⟩, ?_⟩
  rw [Λ.equivFin.symm.sum_comp fun l : Λ => g (lo η l) • interval_indicator_probabilistic_independence_bounds_2 η l,
    Finset.sum_coe_sort Λ fun l => g (lo η l) • interval_indicator_probabilistic_independence_bounds_2 η l]
  have := triangle_inequality_measure h.1 (cone_pairing_decomposition.sum_of_units_is_unit (s := Λ) fun l _ => (satisfies_probabilistic_independence_bounds_3 η l).smul (g (lo η l)))
    (invariant_extends_to_all_levels.admissible_indicator (I := support_interval p) measurableSet_Ioo)
  change l2_distance_squared p _ _ < _ at close'
  linarith

theorem open_set_approximation_module_map_teichmuller_2 (hp : 7 ≤ p) (hU : IsOpen U) (h : U ⊆ support_interval p) {ε : ℝ} (hε : 0 < ε) :
    ∃ (η : ℝ) (Λ : Finset ℝ), η < ε ∧ cone_pairing_decomposition.valid_partition_condition_cone_pairing_decomposition p η Λ ∧ (∀ l ∈ Λ, shift_join η l ⊆ U) ∧
      l2_distance_squared p (indicator_nnreal_module_map_teichmuller U) (∑ l ∈ Λ, (lo η l).toNNReal • interval_indicator_probabilistic_independence_bounds_2 η l) < ε :=
  pairing_extension hp hU h continuous_real_toNNReal measurable_bdd_above_condition.to_nnreal_instance hε

omit [Fact p.Prime] in
private theorem partition_decomposition {Λ : Finset ℝ} (h : cone_pairing_decomposition.valid_partition_condition_cone_pairing_decomposition p η Λ) {f : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (on : ∀ l ∈ Λ, ∀ μ ∈ shift_join η l, f μ = F l μ) (off : ∀ μ, (∀ l ∈ Λ, μ ∉ shift_join η l) → f μ = 0) (μ : ℝ) :
    f μ = ∑ l ∈ Λ, F l μ * interval_indicator_probabilistic_independence_bounds_2 η l μ := by
  by_cases hμ : ∃ l ∈ Λ, μ ∈ shift_join η l
  · obtain ⟨l, hl, hμ⟩ := hμ
    rw [on l hl μ hμ, Finset.sum_eq_single_of_mem l hl fun l' hl' e => by
      simp [interval_indicator_probabilistic_independence_bounds_2, Set.indicator_of_notMem fun hμ' => e (cone_pairing_decomposition.indicator_support_separates h.disjoint_spans_preserved hl' hl hμ' hμ)]]
    simp [interval_indicator_probabilistic_independence_bounds_2, hμ]
  · rw [off μ fun l hl h => hμ ⟨l, hl, h⟩]
    exact (Finset.sum_eq_zero fun l hl => by simp [interval_indicator_probabilistic_independence_bounds_2, Set.indicator_of_notMem fun h => hμ ⟨l, hl, h⟩]).symm
private theorem indicator_on_cell_identity {Λ : Finset ℝ} (h : cone_pairing_decomposition.valid_partition_condition_cone_pairing_decomposition p η Λ) (hl : l ∈ Λ) {μ : ℝ} (hμ : μ ∈ shift_join η l) :
    (indicator_nnreal_module_map_teichmuller (⋃ l ∈ Λ, shift_join η l) μ : ℝ) = μ := by
  rw [indicator_nnreal_module_map_teichmuller, Set.indicator_of_mem (Set.mem_iUnion₂.2 ⟨l, hl, hμ⟩),
    Real.coe_toNNReal _ (zero_le_one.trans ((h.par l hl).support_subset_Ico_one_p hμ).1)]
private theorem indicator_outside_cells_zero {Λ : Finset ℝ} {μ : ℝ} (hμ : ∀ l ∈ Λ, μ ∉ shift_join η l) :
    indicator_nnreal_module_map_teichmuller (⋃ l ∈ Λ, shift_join η l) μ = 0 := Set.indicator_of_notMem (by simpa using hμ) _
omit [Fact p.Prime] in
private theorem monomial_integrability (n : ℕ) : Integrable (fun μ => μ ^ n * (interval_indicator_probabilistic_independence_bounds_2 η l μ : ℝ)) (inverse_density_measure p) := by
  have : (fun μ => μ ^ n * (interval_indicator_probabilistic_independence_bounds_2 η l μ : ℝ)) = (shift_join η l).indicator fun μ => μ ^ n := by
    funext μ
    by_cases hμ : μ ∈ shift_join η l <;> simp [interval_indicator_probabilistic_independence_bounds_2, hμ]
  rw [this, shift_join, integrable_indicator_iff measurableSet_Ioo]
  exact (continuous_pow n).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self

theorem partition_sum_bounds {Λ : Finset ℝ} (h : cone_pairing_decomposition.valid_partition_condition_cone_pairing_decomposition p η Λ) {lam : ℝ} (hl : ∀ l ∈ Λ, hi_embedding η l ≤ lam) :
    inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller (⋃ l ∈ Λ, shift_join η l)) (indicator_nnreal_module_map_teichmuller (⋃ l ∈ Λ, shift_join η l)) = ∑ l ∈ Λ, (hi_embedding η l ^ 2 - lo η l ^ 2) / 2 ∧
    integral_single p (indicator_nnreal_module_map_teichmuller (⋃ l ∈ Λ, shift_join η l)) = ∑ l ∈ Λ, (hi_embedding η l - lo η l) ∧
    l2_distance_squared p (indicator_nnreal_module_map_teichmuller (⋃ l ∈ Λ, shift_join η l)) (∑ l ∈ Λ, (lo η l).toNNReal • interval_indicator_probabilistic_independence_bounds_2 η l) ≤ (η * lam) ^ 2 * (Λ.card * eval_option_pl_u η) := by
  refine ⟨?_, ?_, ?_⟩
  · have parts := partition_decomposition h (f := fun μ => indicator_nnreal_module_map_teichmuller (⋃ l ∈ Λ, shift_join η l) μ * indicator_nnreal_module_map_teichmuller (⋃ l ∈ Λ, shift_join η l) μ)
      (F := fun _ μ => μ ^ 2) (fun l hl μ hμ => by rw [indicator_on_cell_identity h hl hμ, sq]) fun μ hμ => by
        simp [indicator_outside_cells_zero hμ]
    rw [inner_product_module_map_teichmuller, funext parts, integral_finsetSum _ fun l _ => monomial_integrability 2]
    exact Finset.sum_congr rfl fun l hl => (h.par l hl).first_three_moments.2.2
  · have parts := partition_decomposition h (f := fun μ => indicator_nnreal_module_map_teichmuller (⋃ l ∈ Λ, shift_join η l) μ) (F := fun _ μ => μ)
      (fun l hl μ hμ => indicator_on_cell_identity h hl hμ) fun μ hμ => by simp [indicator_outside_cells_zero hμ]
    rw [integral_single, funext parts, integral_finsetSum _ fun l _ => by simpa using monomial_integrability 1]
    exact Finset.sum_congr rfl fun l hl => (h.par l hl).first_three_moments.2.1
  · have int : ∀ l ∈ Λ, Integrable (fun μ => (η * lam) ^ 2 * (interval_indicator_probabilistic_independence_bounds_2 η l μ : ℝ)) (inverse_density_measure p) := fun l _ =>
      ((satisfies_probabilistic_independence_bounds_3 η l).integrable_2 complement_zero_grid_approximation_measure).const_mul _
    have total : ∫ μ, ∑ l ∈ Λ, (η * lam) ^ 2 * (interval_indicator_probabilistic_independence_bounds_2 η l μ : ℝ) ∂inverse_density_measure p = (η * lam) ^ 2 * (Λ.card * eval_option_pl_u η) := by
      rw [integral_finsetSum _ int, Finset.sum_congr rfl fun l hl => by
        rw [integral_const_mul, (h.par l hl).first_three_moments.1], Finset.sum_const, nsmul_eq_mul, mul_left_comm]
    rw [← total]
    refine integral_mono_of_nonneg (.of_forall fun μ => sq_nonneg _) (integrable_finsetSum _ int)
      (.of_forall fun μ => ?_)
    have parts := partition_decomposition h (F := fun l μ => (μ - (lo η l).toNNReal) ^ 2)
      (f := fun μ => (indicator_nnreal_module_map_teichmuller (⋃ l ∈ Λ, shift_join η l) μ - (∑ l ∈ Λ, (lo η l).toNNReal • interval_indicator_probabilistic_independence_bounds_2 η l) μ) ^ 2)
      (fun l hl μ hμ => by rw [indicator_on_cell_identity h hl hμ, sum_eval_at_mu_in_support h.disjoint_spans_preserved (fun l => (lo η l).toNNReal) hl hμ])
      (fun μ hμ => by simp [indicator_outside_cells_zero hμ, sum_eval_zero_outside_support (fun l => (lo η l).toNNReal) hμ]) μ
    refine parts.trans_le (Finset.sum_le_sum fun l mem => ?_)
    by_cases hμ : μ ∈ shift_join η l
    · obtain ⟨-, eta_pos, eta_lt_quarter, q_times_H1_times_exp_le_H1_pi, -⟩ := h.par l mem
      have top := hl l mem
      obtain ⟨low, high⟩ := hμ
      rw [Real.coe_toNNReal (lo η l) (mul_nonneg (by linarith) (by linarith))]
      refine mul_le_mul_of_nonneg_right (sq_le_sq' ?_ ?_) (NNReal.coe_nonneg _)
      all_goals
        rw [hi_embedding] at top high
        rw [lo] at low ⊢
        have : η * l ≤ η * lam := mul_le_mul_of_nonneg_left (by nlinarith) eta_pos.le
        nlinarith
    · simp [interval_indicator_probabilistic_independence_bounds_2, hμ]

end entropy_decomposition_determinant.module_map_teichmuller
