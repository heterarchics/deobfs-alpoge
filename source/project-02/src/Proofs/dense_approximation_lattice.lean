module
public import Proofs.submodule_index_structure
public import Proofs.zeta_function_structure
public import Proofs.product_distribution_properties
import Proofs.independent_pair_maps
import Proofs.zmod_gauss_sum_reduction
import Proofs.equivalence_group_action

@[expose] public section
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W}

def epsilon_index (D : dense_data_structure W) (n : ℕ) : modular_function_space W n := digit_weighted_sum D n fun _ => 1 - indicator_one_on_support p

open entropy_decomposition_determinant.probabilistic_independence_bounds.convex_finset_sum_and_digit_independence in
private theorem constrained_vs_unconstrained_bound [W.IsDense] {n j : ℕ} (hj : j ≤ n) {E : product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable E) {x : W.M.F}
    (hx : stabilizer_of_fixed_point (subgroup_map p j ∘ E) x) : inner_product_form (kernel_quotient_path_construction W E) x = inner_product_form (kernel_quotient_path_construction W (subgroup_map p j ∘ E)) x := by
  obtain ⟨B, hB⟩ := hE.indep_exists_basis
  obtain ⟨B₁, B₂, split, h₁, h₂⟩ := basis_split_by_subset hE hB (Finset.range_subset_range.2 hj)
  obtain ⟨u, u', ind⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 (digit_sum_split_measurable hE (Finset.range_subset_range.2 hj))
  have fix : stabilizer_of_fixed_point (digit_extraction_map p (Finset.range j) E) x :=
    hx.mono (digit_agreement_implies_injective_on fun _ _ e => (truncation_iff_digits_agree hj).2 (by simpa using e))
  rw [← hB.top, split.two_element_finset.1, h₁.top, h₂.top, add2_comm,
    indep_collapse_left ind.symm (loc_implies_of_map u'.1) (satisfies_probabilistic_independence_bounds_2 u'.1) (satisfies_probabilistic_independence_bounds_2 u.1) fix, ← truncated_value_equals_digit_sum_range hj]

namespace zeta_function_structure
variable (S : zeta_function_structure D)

def eval_term (n : ℕ) (E : product_finite_type → ZMod (p ^ n)) : Set W.M.F :=
  {x | (∃ γ j, approximation_transfer_3 p γ ∧ j ≤ n ∧ x = S.G γ n j E) ∨ x = epsilon_index D n E ∨ x = kernel_quotient_path_construction W E}

def co (γ : ℝ → ℝ≥0) (lam : ℝ≥0) (n : ℕ) : modular_function_space W n := fun E =>
  S.Z (lam • indicator_one_on_support p - γ) n E ⊞₂ lam • epsilon_index D n E

variable [W.IsDense] {γ γ' : ℝ → ℝ≥0} {n j j' : ℕ} {E : product_finite_type → ZMod (p ^ n)} {lam : ℝ≥0}

theorem S_G_at_top_equals_S_Z (γ : ℝ → ℝ≥0) (n : ℕ) : S.G γ n n = S.Z γ n :=
  funext fun _ => congrArg (S.Z γ n) (funext fun _ => cast_zmod_refl _)
theorem S_G_up_compatibility (h : j ≤ j') (h' : j' ≤ n) : (S.G γ j' j).up n = S.G γ n j := lift_reduction_interpolation.up_transitivity h h' _
theorem S_G_at_zero_is_zero (hγ : approximation_transfer_3 p γ) (hE : uniform_random_variable E) : S.G γ n 0 E = 0 := S.zero γ _ hγ (lift_reduction_interpolation.exponential_sum_preserved_under_reduction n.zero_le hE)
theorem S_G_is (hγ : approximation_transfer_3 p γ) (hj : j ≤ n) : eqv_and_measurable_structure (S.G γ n j) := lift_reduction_interpolation.up_preserves_property_lift_interpolation_and_zmod_reduction_2 hj (S.Z_equiv γ j hγ)
theorem S_G_in_truncation_image (hγ : approximation_transfer_3 p γ) (hj : j ≤ n) (hE : uniform_random_variable E) : stabilizer_of_fixed_point (subgroup_map p j ∘ E) (S.G γ n j E) :=
  (S.Z_equiv γ j hγ).eqv.holds_operator_norm_indicator_properties (lift_reduction_interpolation.exponential_sum_preserved_under_reduction hj hE)
theorem S_G_unit_scaling_invariant (hγ : approximation_transfer_3 p γ) (hj : j ≤ n) (β : (ZMod (p ^ n))ˣ) (hE : uniform_random_variable E) :
    S.G γ n j (fun ω => β * E ω) = S.G γ n j E := lift_reduction_interpolation.up_preserves_unit_scaling_invariance_lift_interpolation_and_zmod_reduction_2 hj (fun β' E' => S.unit γ j β' E' hγ) β hE
theorem S_G_relation (hγ : approximation_transfer_3 p γ) (hj : j ≤ n) (hE : uniform_random_variable E) :
    witt_congruence_pair (taylor_expand_map W n E) (S.G γ n j E) (digit_weighted_sum D n (fun i => if i < j then γ else 0) E) := by
  have low := lift_reduction_interpolation.exponential_sum_preserved_under_reduction hj hE
  rw [← weighted_measure_up_compatibility hj (fun _ => hγ.1) hE]
  exact approx_preserved_under_up_map hj hE (S.S_G_in_truncation_image hγ hj hE) ((weighted_measure_well_defined fun _ => hγ.1).eqv.holds_operator_norm_indicator_properties low) (S.of_target γ j _ hγ low)
theorem S_G_dense_approximation_value (hγ : approximation_transfer_3 p γ) (hj : j ≤ n) (hE : uniform_random_variable E) : inner_product_form (kernel_quotient_path_construction W E) (S.G γ n j E) = j * integral_single p γ :=
  (constrained_vs_unconstrained_bound hj hE (S.S_G_in_truncation_image hγ hj hE)).trans (S.mass γ j _ hγ (lift_reduction_interpolation.exponential_sum_preserved_under_reduction hj hE))

private def low (γ : ℝ → ℝ≥0) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then γ else 0

omit [W.IsDense] in
private theorem low_is_valid_measure (hγ : approximation_transfer_3 p γ) (j i : ℕ) : measurable_bdd_above_condition p (low γ j i) := by
  unfold low
  split_ifs
  exacts [hγ.1, cone_pairing_decomposition.zero_orthogonal_lift_decomposition]
omit [W.IsDense] in
private theorem complement_is_valid_measure_weighted_sum_generators_2 : measurable_bdd_above_condition p (1 - indicator_one_on_support p) := cone_pairing_decomposition.one_is_unit_mod_p.sub_2 (integrable_indicator_one (p := p)).1.1
omit [W.IsDense] in
private theorem measure_complement_product_zero (hγ : approximation_transfer_3 p γ) (μ : ℝ) : (γ μ * (1 - indicator_one_on_support p : ℝ → ℝ≥0) μ : ℝ) = 0 := by
  by_cases hμ : μ ∈ support_interval p
  · simp [indicator_one_on_support, hμ]
  · simp [hγ.2 μ hμ]
omit [W.IsDense] [Fact p.Prime] in
private theorem measure_plus_complement_eq_one : indicator_one_on_support p + (1 - indicator_one_on_support p) = 1 := funext fun μ => by
  by_cases hμ : μ ∈ support_interval p <;> simp [indicator_one_on_support, hμ]
omit [W.IsDense] in
private theorem index_bounded_by_top (hγ : approximation_transfer_3 p γ) (le : ∀ μ, γ μ ≤ lam) : γ ≤ lam • indicator_one_on_support p := fun μ => by
  by_cases hμ : μ ∈ support_interval p
  · simpa [indicator_one_on_support, hμ] using le μ
  · simp [hγ.2 μ hμ]
omit [W.IsDense] in
private theorem difference_is_valid_measure_weighted_sum_generators_2 (hγ : approximation_transfer_3 p γ) (lam : ℝ≥0) : approximation_transfer_3 p (lam • indicator_one_on_support p - γ) := (integrable_indicator_one.smul lam).sub_2 hγ.1.1

theorem diagonal_is_valid_measure (n : ℕ) : eqv_and_measurable_structure (epsilon_index D n) := weighted_measure_well_defined fun _ => complement_is_valid_measure_weighted_sum_generators_2

include S in
private theorem pairing_shift_mixed (hγ : approximation_transfer_3 p γ) (hj : j ≤ n) (hE : uniform_random_variable E) {δ : ℕ → ℝ → ℝ≥0} (hδ : ∀ i, measurable_bdd_above_condition p (δ i)) :
    inner_product_form (digit_weighted_sum D n (low γ j) E) (digit_weighted_sum D n δ E) = ∑ i ∈ Finset.range j, inner_product_module_map_teichmuller p γ (δ i) := by
  rw [(weighted_measure_linearity (low_is_valid_measure hγ j) hδ 1 hE).2.2, D.D_measure_eq_canonical (by have := S.prime_bound; omega),
    ← Finset.sum_subset (Finset.range_mono hj) fun i _ hi => by simp [low, Finset.mem_range.not.1 hi]]
  exact Finset.sum_congr rfl fun i hi => by rw [low, ite_eq_left (Finset.mem_range.1 hi), inner_product_module_map_teichmuller]
include S in
private theorem pairing_shift_bilinear_expansion (hγ : approximation_transfer_3 p γ) (hγ' : approximation_transfer_3 p γ') (hj : j ≤ n) (hE : uniform_random_variable E) :
    inner_product_form (digit_weighted_sum D n (low γ j) E) (digit_weighted_sum D n (low γ' j') E) = (min j j' : ℕ) * inner_product_module_map_teichmuller p γ γ' := by
  rw [S.pairing_shift_mixed hγ hj hE (low_is_valid_measure hγ' j'), ← Finset.sum_subset (Finset.range_mono (min_le_left j j'))
    fun i hi hi' => by
      have : ¬i < j' := fun h => hi' (Finset.mem_range.2 (lt_min (Finset.mem_range.1 hi) h))
      simp [low, this, inner_product_module_map_teichmuller],
    Finset.sum_congr rfl fun i hi => by rw [low, ite_eq_left ((Finset.mem_range.1 hi).trans_le (min_le_right _ _))]]
  simp
include S in
private theorem inner_product_truncated_diagonal_zero (hγ : approximation_transfer_3 p γ) (hj : j ≤ n) (hE : uniform_random_variable E) :
    inner_product_form (digit_weighted_sum D n (low γ j) E) (epsilon_index D n E) = 0 := by
  rw [epsilon_index, S.pairing_shift_mixed hγ hj hE fun _ => complement_is_valid_measure_weighted_sum_generators_2]
  simp only [inner_product_module_map_teichmuller, measure_complement_product_zero hγ, MeasureTheory.integral_zero, Finset.sum_const_zero]
include S in
private theorem inner_product_truncated_top (hγ : approximation_transfer_3 p γ) (hj : j ≤ n) (hE : uniform_random_variable E) :
    inner_product_form (digit_weighted_sum D n (low γ j) E) (kernel_quotient_path_construction W E) = j * integral_single p γ := by
  rw [← weighted_measure_ones_equals_plain (D := D) hE, S.pairing_shift_mixed hγ hj hE fun _ => cone_pairing_decomposition.one_is_unit_mod_p]
  simp [inner_product_module_map_teichmuller, integral_single]

private inductive good_element_structure_derivation_valuation_approximation (S : zeta_function_structure D) (n : ℕ) (E : product_finite_type → ZMod (p ^ n)) : W.M.F → W.M.F → Prop
  | truncation_submodule {γ : ℝ → ℝ≥0} {j : ℕ} (hγ : approximation_transfer_3 p γ) (hj : j ≤ n) : good_element_structure_derivation_valuation_approximation S n E (S.G γ n j E) (digit_weighted_sum D n (low γ j) E)
  | epsilon_index : good_element_structure_derivation_valuation_approximation S n E (epsilon_index D n E) (epsilon_index D n E)
  | top : good_element_structure_derivation_valuation_approximation S n E (kernel_quotient_path_construction W E) (kernel_quotient_path_construction W E)

omit [W.IsDense] in
private theorem cone_iff_span_weighted_sum_generators_2 {x : W.M.F} : Cone (S.eval_term n E) x ↔ ∃ y, Span (good_element_structure_derivation_valuation_approximation S n E) x y := by
  constructor
  · intro h
    induction h with
    | gen h =>
      obtain ⟨γ, j, hγ, hj, rfl⟩ | rfl | rfl := h
      exacts [⟨_, .gen (.truncation_submodule hγ hj)⟩, ⟨_, .gen .epsilon_index⟩, ⟨_, .gen .top⟩]
    | zero => exact ⟨_, .zero⟩
    | box _ _ ih ih' => exact ⟨_, ih.choose_spec.box ih'.choose_spec⟩
    | smul c _ ih => exact ⟨_, ih.choose_spec.smul c⟩
  · rintro ⟨y, h⟩
    induction h with
    | gen h =>
      cases h with
      | truncation_submodule hγ hj => exact .gen (.inl ⟨_, _, hγ, hj, rfl⟩)
      | epsilon_index => exact .gen (.inr (.inl rfl))
      | top => exact .gen (.inr (.inr rfl))
    | zero => exact .zero
    | smul c _ ih => exact ih.smul c
    | box _ _ ih ih' => exact ih.box ih'

omit [W.IsDense] in
private theorem truncated_monotone (hγ : approximation_transfer_3 p γ) (hj : j ≤ j') (hj' : j' ≤ n) : Le (S.G γ n j) (S.G γ n j') :=
  cone_pairing_decomposition.shifted_le_one_iff_le.1 (by simpa using S.sh γ n j j' 0 hγ (hj.trans hj') hj' hj)

private theorem good_element_structure_derivation_valuation_approximation.holds_operator_norm_indicator_properties {S : zeta_function_structure D} (hE : uniform_random_variable E) {x y : W.M.F} (h : good_element_structure_derivation_valuation_approximation S n E x y) : stabilizer_of_fixed_point E x := by
  cases h with
  | truncation_submodule hγ hj => exact (S.S_G_is hγ hj).eqv.holds_operator_norm_indicator_properties hE
  | epsilon_index => exact (diagonal_is_valid_measure n).eqv.holds_operator_norm_indicator_properties hE
  | top => exact satisfies_probabilistic_independence_bounds_2 hE.1

private theorem pairing_bound_relation (hγ : approximation_transfer_3 p γ) (hj : j ≤ n) (hE : uniform_random_variable E) {x y : W.M.F} (hx : good_element_structure_derivation_valuation_approximation S n E x y) :
    inner_product_form (digit_weighted_sum D n (low γ j) E) y ≤ inner_product_form (S.G γ n j E) x := by
  have fix := hx.holds_operator_norm_indicator_properties hE
  cases hx with
  | truncation_submodule hγ' hj' => exact ((S.pairing_shift_bilinear_expansion hγ hγ' hj hE).trans (S.gram _ _ n _ _ E hγ hγ' hj hj' hE).symm).le
  | epsilon_index =>
    exact (S.inner_product_truncated_diagonal_zero hγ hj hE).trans_le (nonneg_pairing_probabilistic_independence_bounds_2 (S.S_G_is hγ hj) (S.truncated_monotone hγ le_rfl hj) hE (fix.satisfies_loc_implies_periodic hE.1))
  | top => rw [S.inner_product_truncated_top hγ hj hE, dist_symm_normed_cone_structure, S.S_G_dense_approximation_value hγ hj hE]

private theorem g_monotone_in_y (hE : uniform_random_variable E) {x y x' y' : W.M.F} (hx : good_element_structure_derivation_valuation_approximation S n E x y) (hx' : good_element_structure_derivation_valuation_approximation S n E x' y') :
    inner_product_form y y' ≤ inner_product_form x x' := by
  cases hx with
  | truncation_submodule hγ hj => exact S.pairing_bound_relation hγ hj hE hx'
  | epsilon_index =>
    cases hx' with
    | truncation_submodule hγ hj => rw [dist_symm_normed_cone_structure, dist_symm_normed_cone_structure (epsilon_index D n E)]; exact S.pairing_bound_relation hγ hj hE .epsilon_index
    | epsilon_index => exact le_rfl
    | top => exact le_rfl
  | top =>
    cases hx' with
    | truncation_submodule hγ hj => rw [dist_symm_normed_cone_structure, dist_symm_normed_cone_structure (kernel_quotient_path_construction W E)]; exact S.pairing_bound_relation hγ hj hE .top
    | epsilon_index => exact le_rfl
    | top => exact le_rfl

private theorem exists_dual_optimal (hE : uniform_random_variable E) : ∃ h_dense_subspace, span_structure (taylor_expand_map W n E) h_dense_subspace (cone_pairing_decomposition.unit_coefficient_set D E) (good_element_structure_derivation_valuation_approximation S n E) := by
  obtain ⟨B, hB⟩ := hE.indep_exists_basis
  obtain ⟨H_dominates_image, -, -, step_bound_transfer, -⟩ := base_and_box_sum_properties (D := D) hE hB
  refine ⟨box_sum_with_base W n B E, H_dominates_image, cone_pairing_decomposition.unit_coefficient_set_is_dense hE, ?_, fun x y hx => ?_, fun x y hx => ?_,
    fun _ _ _ _ => S.g_monotone_in_y hE⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    exact step_bound_transfer γ hγ
  · cases hx with
    | truncation_submodule hγ hj => exact ⟨_, low_is_valid_measure hγ _, rfl⟩
    | epsilon_index => exact ⟨_, fun _ => complement_is_valid_measure_weighted_sum_generators_2, rfl⟩
    | top => exact ⟨_, fun _ => cone_pairing_decomposition.one_is_unit_mod_p, (weighted_measure_ones_equals_plain hE).symm⟩
  · cases hx with
    | truncation_submodule hγ hj => exact S.S_G_relation hγ hj hE
    | epsilon_index => exact witt_congruence_pair.id_2 _ _
    | top => exact witt_congruence_pair.id_2 _ _

theorem cone_nonempty_and_properties (hE : uniform_random_variable E) : convex_hull_like_set {x | Cone (S.eval_term n E) x} ∧
    ∀ x, Cone (S.eval_term n E) x → is_nonpositive_on_special_set x ∧ stabilizer_of_fixed_point E x := by
  obtain ⟨_, G⟩ := S.exists_dual_optimal hE
  simp only [S.cone_iff_span_weighted_sum_generators_2]
  refine ⟨G.span_zero_in_domain, fun x ⟨y, hx⟩ => ⟨?_, hx.span_source_in_set (config_range_nonempty_closed E).1 fun _ _ h => h.holds_operator_norm_indicator_properties hE⟩⟩
  obtain ⟨γ, hγ, rfl⟩ := G.span_target_in_B hx
  simpa using ((G.span_relation_implies hx).zmod_digit_extraction hE (by have := S.prime_bound; omega) hγ).1 0

theorem g_additive (hγ : approximation_transfer_3 p γ) (hγ' : approximation_transfer_3 p γ') (hj : j ≤ n) (hE : uniform_random_variable E) :
    S.G (γ + γ') n j E = S.G γ n j E ⊞₂ S.G γ' n j E := by
  obtain ⟨_, G⟩ := S.exists_dual_optimal hE
  refine G.span_source_uniqueness (.gen (.truncation_submodule (hγ.add hγ') hj)) ?_
  rw [show low (γ + γ') j = low γ j + low γ' j from funext fun i => by by_cases h : i < j <;> simp [low, h],
    (weighted_measure_linearity (low_is_valid_measure hγ j) (low_is_valid_measure hγ' j) 1 hE).1]
  exact .box (.gen (.truncation_submodule hγ hj)) (.gen (.truncation_submodule hγ' hj))
theorem g_homogeneous (hγ : approximation_transfer_3 p γ) (c : ℝ≥0) (hj : j ≤ n) (hE : uniform_random_variable E) : S.G (c • γ) n j E = c • S.G γ n j E := by
  obtain ⟨_, G⟩ := S.exists_dual_optimal hE
  refine G.span_source_uniqueness (.gen (.truncation_submodule (hγ.smul c) hj)) ?_
  rw [show low (c • γ) j = c • low γ j from funext fun i => by by_cases h : i < j <;> simp [low, h],
    cone_pairing_decomposition.smul_linear_cone_pairing_decomposition hE (low_is_valid_measure hγ j)]
  exact .smul c (.gen (.truncation_submodule hγ hj))
omit [W.IsDense] in
private theorem g_in_cone (hγ : approximation_transfer_3 p γ) (hj : j ≤ n) : Cone (S.eval_term n E) (S.G γ n j E) :=
  .gen (.inl ⟨γ, j, hγ, hj, rfl⟩)
theorem g_finite_sum {ι : Type} {s : Finset ι} {f : ι → ℝ → ℝ≥0} (hf : ∀ i ∈ s, approximation_transfer_3 p (f i)) (hj : j ≤ n) (hE : uniform_random_variable E) :
    S.G (∑ i ∈ s, f i) n j E = box_finset_sum s fun i => S.G (f i) n j E := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using S.g_homogeneous approximation_transfer_3.zero_2 0 hj hE
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, approximation_transfer_3 p (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [finset_barycenter_insert (S.cone_nonempty_and_properties hE).1 ha fun i hi => S.g_in_cone (hf i hi) hj, Finset.sum_insert ha,
      S.g_additive (hf a (Finset.mem_insert_self a s)) (approximation_transfer_3.growth_bound_finset_sum hs) hj hE, ih hs]
theorem g_top_plus_dual_eq_W (hE : uniform_random_variable E) : S.G (indicator_one_on_support p) n n E ⊞₂ epsilon_index D n E = kernel_quotient_path_construction W E := by
  obtain ⟨_, G⟩ := S.exists_dual_optimal hE
  refine G.span_source_uniqueness ?_ (.gen .top)
  have h_qexp_compat : digit_weighted_sum D n (low (indicator_one_on_support p) n) E ⊞₂ epsilon_index D n E = kernel_quotient_path_construction W E := by
    rw [epsilon_index, ← (weighted_measure_linearity (low_is_valid_measure integrable_indicator_one n) (fun _ => complement_is_valid_measure_weighted_sum_generators_2) 1 hE).1, ← weighted_measure_ones_equals_plain (D := D) hE]
    exact cone_pairing_decomposition.multi_convolution_profile_equality (fun i hi => by rw [Pi.add_apply, low, ite_eq_left hi, measure_plus_complement_eq_one]) E
  rw [← h_qexp_compat]
  exact .box (.gen (.truncation_submodule integrable_indicator_one le_rfl)) (.gen .epsilon_index)

private theorem le_add_equivalent {x y y' z : modular_function_space W n} (hx : eqv_and_measurable_structure x) (hy : Eqv y) (hy' : Eqv y') (h : Le x y)
    (hz : ∀ E, uniform_random_variable E → y E ⊞₂ y' E = z E) : Le x z :=
  instance_size_le_iff.2 (approx_iff_eventwise.2 fun E hE => hz E hE ▸ approximate_independence_bound.box hx (hy.holds_operator_norm_indicator_properties hE) (hy'.holds_operator_norm_indicator_properties hE) (approx_iff_eventwise.1 (instance_size_le_iff.1 h) E hE))

theorem g_monotone_in_gamma (hγ : approximation_transfer_3 p γ) (hγ' : approximation_transfer_3 p γ') (le : γ ≤ γ') (hj : j ≤ j') (hj' : j' ≤ n) :
    Le (S.G γ n j) (S.G γ' n j') := by
  have diff := hγ'.sub_2 hγ.1.1
  refine le_add_equivalent (S.S_G_is hγ (hj.trans hj')) (S.S_G_is hγ hj').eqv (S.S_G_is diff hj').eqv (S.truncated_monotone hγ hj hj')
    fun E hE => ?_
  rw [← S.g_additive hγ diff hj' hE, add_tsub_cancel_of_le le]

private theorem g_scaled_top_plus_dual_eq_scaled_W (lam : ℝ≥0) (hE : uniform_random_variable E) :
    S.G (lam • indicator_one_on_support p) n n E ⊞₂ lam • epsilon_index D n E = lam • kernel_quotient_path_construction W E := by
  rw [S.g_homogeneous integrable_indicator_one lam le_rfl hE, ← smul_sup_x, S.g_top_plus_dual_eq_W hE]

theorem g_bounded_by_lambda_W (hγ : approximation_transfer_3 p γ) (le : ∀ μ, γ μ ≤ lam) (hj : j ≤ n) : Le (S.G γ n j) fun E => lam • kernel_quotient_path_construction W E :=
  le_add_equivalent (S.S_G_is hγ hj) (S.S_G_is (integrable_indicator_one.smul lam) le_rfl).eqv ((diagonal_is_valid_measure n).eqv.smul lam)
    (S.g_monotone_in_gamma hγ (integrable_indicator_one.smul lam) (index_bounded_by_top hγ le) hj le_rfl) fun _ => S.g_scaled_top_plus_dual_eq_scaled_W lam

private theorem co_in_cone (hγ : approximation_transfer_3 p γ) (lam : ℝ≥0) : Cone (S.eval_term n E) (S.co γ lam n E) := by
  rw [co, ← S.S_G_at_top_equals_S_Z]
  exact (S.g_in_cone (difference_is_valid_measure_weighted_sum_generators_2 hγ lam) le_rfl).box (.smul lam (.gen (.inr (.inl rfl))))
theorem co_is_valid (hγ : approximation_transfer_3 p γ) (lam : ℝ≥0) (n : ℕ) : eqv_and_measurable_structure (S.co γ lam n) :=
  ⟨(S.Z_equiv _ n (difference_is_valid_measure_weighted_sum_generators_2 hγ lam)).eqv.box ((diagonal_is_valid_measure n).eqv.smul lam),
    fun _ hE => ((S.cone_nonempty_and_properties hE).2 _ (S.co_in_cone hγ lam)).1⟩
theorem g_top_plus_co_eq_scaled_W (hγ : approximation_transfer_3 p γ) (le : ∀ μ, γ μ ≤ lam) (hE : uniform_random_variable E) :
    S.G γ n n E ⊞₂ S.co γ lam n E = lam • kernel_quotient_path_construction W E := by
  rw [co, ← S.S_G_at_top_equals_S_Z, ← (S.cone_nonempty_and_properties hE).1.shift_assoc (S.g_in_cone hγ le_rfl) (S.g_in_cone (difference_is_valid_measure_weighted_sum_generators_2 hγ lam) le_rfl)
    (Cone.smul lam (.gen (.inr (.inl rfl)))), ← S.g_additive hγ (difference_is_valid_measure_weighted_sum_generators_2 hγ lam) le_rfl hE,
    add_tsub_cancel_of_le (index_bounded_by_top hγ le), S.g_scaled_top_plus_dual_eq_scaled_W lam hE]
theorem distance_g_to_co_formula (hγ : approximation_transfer_3 p γ) (le : ∀ μ, γ μ ≤ lam) (hj : j ≤ n) (hE : uniform_random_variable E) :
    inner_product_form (S.G γ n j E) (S.co γ lam n E) = j * (lam * integral_single p γ - inner_product_module_map_teichmuller p γ γ) := by
  have add := (S.cone_nonempty_and_properties hE).1.add _ (S.g_in_cone hγ le_rfl) _ (S.co_in_cone hγ lam) _ (S.g_in_cone hγ hj)
  rw [S.g_top_plus_co_eq_scaled_W hγ le hE, bregman_smul_right, dist_symm_normed_cone_structure, S.S_G_dense_approximation_value hγ hj hE, S.gram γ γ n j n E hγ hγ hj le_rfl hE,
    min_eq_left hj] at add
  linarith

theorem cone_separation_existence {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → product_finite_type → ZMod (p ^ n)}
    (hE : uniform_random_variable fun ω α => E α ω) : ∃ ℒ : Set W.M.F, convex_hull_like_set ℒ ∧ (∀ α x, Cone (S.eval_term n (E α)) x → x ∈ ℒ) ∧
      (∀ x ∈ ℒ, is_nonpositive_on_special_set x ∧ stabilizer_of_fixed_point (fun ω α => E α ω) x) ∧
      ∀ α α' x x', α ≠ α' → Cone (S.eval_term n (E α)) x → Cone (S.eval_term n (E α')) x' → inner_product_form x x' = 0 := by
  obtain ⟨pair_AD_satisfies, ind⟩ := indep_pi_family_iff.1 hE
  have one := fun α => S.cone_nonempty_and_properties (pair_AD_satisfies α)
  obtain ⟨ℒ, flat, sub, hN, -⟩ := product_formula_dense_family ind (fun α => (one α).1) fun α => (one α).2
  exact ⟨ℒ, flat, fun α x hx => sub α hx, hN, fun α α' x x' e hx hx' =>
    inner_prod_independent_families (indep_pair_iff_probabilistic_independence_bounds_2.1 (cone_pairing_decomposition.pair_independent hE e)).2.2 ((one α).2 x hx).1 ((one α).2 x hx).2 ((one α').2 x' hx').2⟩

end zeta_function_structure
end entropy_decomposition_determinant.module_map_teichmuller
