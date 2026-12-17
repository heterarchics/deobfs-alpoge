module
public import Proofs.submodule_index_structure
public import Proofs.zeta_measure_existence
public import Proofs.product_distance_decomposition_2
import Proofs.approximation_independence
import Proofs.zmod_reduction_lift
import Proofs.uniform_random_var_equiv

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W}

def shift_erase (D : dense_data_structure W) (n : ℕ) : modular_function_space W n := digit_weighted_sum D n fun _ => 1 - indicator_one_on_support p

open entropy_decomposition_determinant.probabilistic_independence_bounds.convex_finset_sum_and_digit_independence in
private theorem evaluation_invariance_under_reduction [W.IsDense] {n j : ℕ} (hj : j ≤ n) {E : product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable E)
    {x : W.M.F} (hx : stabilizer_of_coloring (residual_map p j ∘ E) x) : inner_product_form (kernel_quotient_path_construction W E) x = inner_product_form (kernel_quotient_path_construction W (residual_map p j ∘ E)) x := by
  have hs : Finset.range j ⊆ Finset.range n := Finset.range_mono hj
  have hu := partial_sum_measurable hE hs
  have hi : Indep (digit_extraction_family p (Finset.range n \ Finset.range j) E) (digit_extraction_family p (Finset.range j) E) :=
    partial_sums_independent hE Finset.sdiff_subset hs Finset.sdiff_disjoint
  have e : kernel_quotient_path_construction W E =
      kernel_quotient_path_construction W (digit_extraction_family p (Finset.range n \ Finset.range j) E) ⊞₂ kernel_quotient_path_construction W (digit_extraction_family p (Finset.range j) E) := by
    rw [op_commutativity, ← (indep_pair_map_add_and_orthogonal hi.symm).1, full_range_partial_sum_eq_E (j := n)]
    refine W_eq_of_mutual_equiv ((approximation_digit_family_iff).2 fun ω ω' e i hi' => ?_) (digit_family_approximates_sufficient fun ω ω' e =>
      Prod.ext (funext fun i => e i (hs i.2)) (funext fun i => e i (Finset.sdiff_subset i.2)))
    by_cases h : i < j
    · exact congrFun (congrArg Prod.fst e) ⟨i, Finset.mem_range.2 h⟩
    · exact congrFun (congrArg Prod.snd e) ⟨i, Finset.mem_sdiff.2 ⟨hi', by simpa using h⟩⟩
  have hx' : stabilizer_of_coloring (digit_extraction_family p (Finset.range j) E) x :=
    hx.mono (digit_family_approximates_sufficient fun ω ω' e => (truncation_iff_low_digits_agree hj).2 fun l hl => e l (Finset.mem_range.2 hl))
  rw [e, prefix_sum_eq_partial_sum hj]
  exact inner_bary_indep hi (loc_implies_of_construction hu.snd.1) (W_Z_satisfies_predicate hu.snd.1) (W_Z_satisfies_predicate hu.fst_2.1) hx'

namespace zeta_measure_structure
variable (S : zeta_measure_structure D)

def def_dense_subspace_set (n : ℕ) (E : product_finite_type → ZMod (p ^ n)) : Set W.M.F :=
  {x | (∃ γ j, approximation_transfer_3 p γ ∧ j ≤ n ∧ x = S.G γ n j E) ∨ x = shift_erase D n E ∨ x = kernel_quotient_path_construction W E}

def co (γ : ℝ → ℝ≥0) (lam : ℝ≥0) (n : ℕ) : modular_function_space W n := fun E =>
  S.Z (lam • indicator_one_on_support p - γ) n E ⊞₂ lam • shift_erase D n E

variable [W.IsDense] {γ γ' : ℝ → ℝ≥0} {n j j' : ℕ} {E : product_finite_type → ZMod (p ^ n)} {lam : ℝ≥0}

theorem G_diag_equals_Z (γ : ℝ → ℝ≥0) (n : ℕ) : S.G γ n n = S.Z γ n :=
  funext fun _ => congrArg (S.Z γ n) (funext fun _ => reduction_at_n_is_identity _)

theorem G_up_compatibility (h : j ≤ j') (h' : j' ≤ n) : (S.G γ j' j).up n = S.G γ n j :=
  lift_reduction_interpolation.up_composition_lemma h h' _

theorem G_at_zero_vanishes (hγ : approximation_transfer_3 p γ) (hE : uniform_random_variable E) : S.G γ n 0 E = 0 :=
  S.zero γ _ hγ (lift_reduction_interpolation.zmod_reduction_preserves_property (Nat.zero_le n) hE)

theorem G_satisfies_property (hγ : approximation_transfer_3 p γ) (hj : j ≤ n) : eqv_and_measurable_structure (S.G γ n j) :=
  lift_reduction_interpolation.up_preserves_property_lift_interpolation_and_zmod_reduction_3 hj (S.output_satisfies γ j hγ)

theorem g_is_in_cone (hγ : approximation_transfer_3 p γ) (hj : j ≤ n) (hE : uniform_random_variable E) : stabilizer_of_coloring (residual_map p j ∘ E) (S.G γ n j E) :=
  (S.output_satisfies γ j hγ).eqv.span_implies (lift_reduction_interpolation.zmod_reduction_preserves_property hj hE)

theorem g_invariant_under_unit_scaling (hγ : approximation_transfer_3 p γ) (hj : j ≤ n) (β : (ZMod (p ^ n))ˣ) (hE : uniform_random_variable E) :
    S.G γ n j (fun ω => β * E ω) = S.G γ n j E :=
  lift_reduction_interpolation.up_preserves_unit_scaling_invariance_lift_interpolation_and_zmod_reduction_3 hj (fun β E hE => S.unit γ j β E hγ hE) β hE

theorem g_satisfies_truncated_pairing (hγ : approximation_transfer_3 p γ) (hj : j ≤ n) (hE : uniform_random_variable E) :
    corner_distance_structure (weighted_sum_construction_probabilistic_independence_bounds W n E) (S.G γ n j E) (digit_weighted_sum D n (fun i => if i < j then γ else 0) E) := by
  have hr := lift_reduction_interpolation.zmod_reduction_preserves_property hj hE
  have h := approx_pull_preserves hj hE (S.g_is_in_cone hγ hj hE) ((weight_family_is_admissible (D := D) fun _ => hγ.1).eqv.span_implies hr)
    (S.Z_satisfies_relation γ j _ hγ hr)
  convert h using 1
  exact (distribution_up_truncation hj (fun _ => hγ.1) hE).symm

theorem inner_product_top_with_g_formula (hγ : approximation_transfer_3 p γ) (hj : j ≤ n) (hE : uniform_random_variable E) :
    inner_product_form (kernel_quotient_path_construction W E) (S.G γ n j E) = j * integral_single p γ := by
  rw [evaluation_invariance_under_reduction hj hE (S.g_is_in_cone hγ hj hE)]
  exact S.mass γ j _ hγ (lift_reduction_interpolation.zmod_reduction_preserves_property hj hE)

private def low (γ : ℝ → ℝ≥0) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then γ else 0

omit [W.IsDense] in
private theorem low_preserves_property (hγ : approximation_transfer_3 p γ) (j i : ℕ) : measurable_bdd_above_on_Ico p (low γ j i) := by
  unfold low
  split_ifs
  exacts [hγ.1, cone_pairing_decomposition.zero_is_valid_weight]

omit [W.IsDense] in
private theorem complement_is_valid_measure_weighted_sum_generators_3 : measurable_bdd_above_on_Ico p (1 - indicator_one_on_support p) := cone_pairing_decomposition.one_is_unit_mod_p.comp_2 property_of_base_function.1.1

omit [W.IsDense] in
private theorem gamma_times_complement_is_zero (hγ : approximation_transfer_3 p γ) (μ : ℝ) : (γ μ * (1 - indicator_one_on_support p : ℝ → ℝ≥0) μ : ℝ) = 0 := by
  by_cases h : μ ∈ open_interval_one_to_p p
  · simp [indicator_one_on_support, h]
  · simp [hγ.2 μ h]

omit [W.IsDense] [Fact p.Prime] in
private theorem plus_complement_eq_one : indicator_one_on_support p + (1 - indicator_one_on_support p) = 1 := by
  ext μ
  by_cases h : μ ∈ open_interval_one_to_p p <;> simp [indicator_one_on_support, h]

omit [W.IsDense] in
private theorem gamma_bounded_by_scalar (hγ : approximation_transfer_3 p γ) (le : ∀ μ, γ μ ≤ lam) : γ ≤ lam • indicator_one_on_support p := fun μ => by
  by_cases h : μ ∈ open_interval_one_to_p p
  · simpa [indicator_one_on_support, h] using le μ
  · simp [hγ.2 μ h]

omit [W.IsDense] in
private theorem difference_is_valid_measure_weighted_sum_generators_3 (hγ : approximation_transfer_3 p γ) (lam : ℝ≥0) : approximation_transfer_3 p (lam • indicator_one_on_support p - γ) :=
  (property_of_base_function.smul lam).comp_2 hγ.1.1

theorem diagonal_is_valid_measure (n : ℕ) : eqv_and_measurable_structure (shift_erase D n) := weight_family_is_admissible fun _ => complement_is_valid_measure_weighted_sum_generators_3

include S in
private theorem inner_product_shift_one (hγ : approximation_transfer_3 p γ) (hj : j ≤ n) (hE : uniform_random_variable E) {δ : ℕ → ℝ → ℝ≥0}
    (hδ : ∀ i, measurable_bdd_above_on_Ico p (δ i)) :
    inner_product_form (digit_weighted_sum D n (low γ j) E) (digit_weighted_sum D n δ E) = ∑ i ∈ Finset.range j, inner_product_module_map_teichmuller p γ (δ i) := by
  rw [(weight_family_linearity (low_preserves_property hγ j) hδ 1 hE).2.2, D.dense_system_measure_is_canonical (by have := S.prime_bound_2; omega)]
  have e : ∀ i, ∫ μ, (low γ j i μ * δ i μ : ℝ) ∂inverse_measure_on_Ico p = if i < j then inner_product_module_map_teichmuller p γ (δ i) else 0 :=
    fun i => by by_cases h : i < j <;> simp [low, h, inner_product_module_map_teichmuller]
  simp only [e]
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

include S in
private theorem inner_product_shift_two (hγ : approximation_transfer_3 p γ) (hγ' : approximation_transfer_3 p γ') (hj : j ≤ n) (hE : uniform_random_variable E) :
    inner_product_form (digit_weighted_sum D n (low γ j) E) (digit_weighted_sum D n (low γ' j') E) = (min j j' : ℕ) * inner_product_module_map_teichmuller p γ γ' := by
  rw [S.inner_product_shift_one hγ hj hE (low_preserves_property hγ' j')]
  have e : ∀ i, inner_product_module_map_teichmuller p γ (low γ' j' i) = if i < j' then inner_product_module_map_teichmuller p γ γ' else 0 := fun i => by
    by_cases h : i < j' <;> simp [low, h, inner_product_module_map_teichmuller]
  have r : (Finset.range j).filter (· < j') = Finset.range (min j j') := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  simp only [e, ← Finset.sum_filter, r, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

include S in
private theorem inner_product_with_total_is_zero (hγ : approximation_transfer_3 p γ) (hj : j ≤ n) (hE : uniform_random_variable E) :
    inner_product_form (digit_weighted_sum D n (low γ j) E) (shift_erase D n E) = 0 := by
  rw [shift_erase, S.inner_product_shift_one hγ hj hE fun _ => complement_is_valid_measure_weighted_sum_generators_3]
  simp only [inner_product_module_map_teichmuller, gamma_times_complement_is_zero hγ, MeasureTheory.integral_zero, Finset.sum_const_zero]

include S in
private theorem inner_product_truncated_with_top (hγ : approximation_transfer_3 p γ) (hj : j ≤ n) (hE : uniform_random_variable E) :
    inner_product_form (digit_weighted_sum D n (low γ j) E) (kernel_quotient_path_construction W E) = j * integral_single p γ := by
  rw [← unit_weight_recovers_W hE, S.inner_product_shift_one hγ hj hE fun _ => cone_pairing_decomposition.one_is_unit_mod_p]
  simp [inner_product_module_map_teichmuller, integral_single]

private inductive span_relation_cone_pairing_decomposition (S : zeta_measure_structure D) (n : ℕ) (E : product_finite_type → ZMod (p ^ n)) : W.M.F → W.M.F → Prop
  | truncation_submodule {γ : ℝ → ℝ≥0} {j : ℕ} (hγ : approximation_transfer_3 p γ) (hj : j ≤ n) :
      span_relation_cone_pairing_decomposition S n E (S.G γ n j E) (digit_weighted_sum D n (low γ j) E)
  | shift_erase : span_relation_cone_pairing_decomposition S n E (shift_erase D n E) (shift_erase D n E)
  | top : span_relation_cone_pairing_decomposition S n E (kernel_quotient_path_construction W E) (kernel_quotient_path_construction W E)

omit [W.IsDense] in
private theorem cone_iff_span_weighted_sum_generators_3 {x : W.M.F} : Cone (S.def_dense_subspace_set n E) x ↔ ∃ y, Span (span_relation_cone_pairing_decomposition S n E) x y := by
  constructor
  · intro h
    induction h with
    | gen hx =>
      rcases hx with ⟨γ, j, hγ, hj, rfl⟩ | rfl | rfl
      exacts [⟨_, .gen (.truncation_submodule hγ hj)⟩, ⟨_, .gen .shift_erase⟩, ⟨_, .gen .top⟩]
    | zero => exact ⟨0, .zero⟩
    | box _ _ ih ih' => exact ih.elim fun _ hy => ih'.elim fun _ hy' => ⟨_, .box hy hy'⟩
    | smul c _ ih => exact ih.elim fun _ hy => ⟨_, .smul c hy⟩
  · rintro ⟨y, h⟩
    induction h with
    | gen hg =>
      cases hg with
      | truncation_submodule hγ hj => exact .gen (Or.inl ⟨_, _, hγ, hj, rfl⟩)
      | shift_erase => exact .gen (Or.inr (Or.inl rfl))
      | top => exact .gen (Or.inr (Or.inr rfl))
    | zero => exact .zero
    | smul c _ ih => exact .smul c ih
    | box _ _ ih ih' => exact .box ih ih'

omit [W.IsDense] in
private theorem g_monotone_in_j (hγ : approximation_transfer_3 p γ) (hj : j ≤ j') (hj' : j' ≤ n) :
    Le (S.G γ n j) (S.G γ n j') :=
  cone_pairing_decomposition.shifted_le_one_iff_le.1 (by simpa using S.sh γ n j j' 0 hγ (hj.trans hj') hj' (by simpa using hj))

private theorem span_relation_cone_pairing_decomposition.span_implies {S : zeta_measure_structure D} (hE : uniform_random_variable E) {x y : W.M.F} (h : span_relation_cone_pairing_decomposition S n E x y) : stabilizer_of_coloring E x := by
  cases h with
  | truncation_submodule hγ hj => exact (S.g_is_in_cone hγ hj hE).mono (convex_finset_sum_and_digit_independence.loc_composed_measurable _ _)
  | shift_erase => exact (diagonal_is_valid_measure n).eqv.span_implies hE
  | top => exact W_Z_satisfies_predicate hE.1

private theorem relation_distance_inequality (hγ : approximation_transfer_3 p γ) (hj : j ≤ n) (hE : uniform_random_variable E) {x y : W.M.F}
    (hx : span_relation_cone_pairing_decomposition S n E x y) : inner_product_form (digit_weighted_sum D n (low γ j) E) y ≤ inner_product_form (S.G γ n j E) x := by
  cases hx with
  | truncation_submodule hγ' hj' =>
    rw [S.inner_product_shift_two hγ hγ' hj hE, S.gram γ _ n j _ E hγ hγ' hj hj' hE]
  | shift_erase =>
    rw [S.inner_product_with_total_is_zero hγ hj hE]
    exact nonneg_pairing_probabilistic_independence_bounds_3 (S.G_satisfies_property hγ hj) (S.g_monotone_in_j hγ le_rfl hj) hE
      (((diagonal_is_valid_measure n).eqv.span_implies hE).coloring_stabilizer_with_local_implies_exists_coloring_stabilizer hE.1)
  | top => rw [S.inner_product_truncated_with_top hγ hj hE, inner_symm_normed_cone_structure, S.inner_product_top_with_g_formula hγ hj hE]

private theorem g_measure_monotone (hE : uniform_random_variable E) {x y x' y' : W.M.F} (hx : span_relation_cone_pairing_decomposition S n E x y)
    (hx' : span_relation_cone_pairing_decomposition S n E x' y') : inner_product_form y y' ≤ inner_product_form x x' := by
  cases hx with
  | truncation_submodule hγ hj => exact S.relation_distance_inequality hγ hj hE hx'
  | _ =>
    cases hx' with
    | truncation_submodule hγ hj =>
      rw [inner_symm_normed_cone_structure, inner_symm_normed_cone_structure _ (S.G _ _ _ _)]
      exact S.relation_distance_inequality hγ hj hE (by constructor)
    | _ => exact le_rfl

private theorem g_operator_surjectivity (hE : uniform_random_variable E) :
    ∃ h_dense_subspace, span_structure (weighted_sum_construction_probabilistic_independence_bounds W n E) h_dense_subspace (cone_pairing_decomposition.polynomial_span_set D E) (span_relation_cone_pairing_decomposition S n E) := by
  obtain ⟨B, hB⟩ := hE.exists_basis_x
  obtain ⟨top_relation, -, -, transitive_via, -⟩ := main_decomposition_properties (D := D) hE hB
  refine ⟨_, top_relation, cone_pairing_decomposition.span_is_submodule hE, ?_, ?_, ?_, fun x y x' y' => S.g_measure_monotone hE⟩
  · rintro y ⟨δ, hδ, rfl⟩
    exact transitive_via δ hδ
  · intro x y h
    cases h with
    | truncation_submodule hγ hj => exact ⟨_, low_preserves_property hγ _, rfl⟩
    | shift_erase => exact ⟨_, fun _ => complement_is_valid_measure_weighted_sum_generators_3, rfl⟩
    | top => exact ⟨_, fun _ => cone_pairing_decomposition.one_is_unit_mod_p, (unit_weight_recovers_W hE).symm⟩
  · intro x y h
    cases h with
    | truncation_submodule hγ hj => exact S.g_satisfies_truncated_pairing hγ hj hE
    | _ => exact equal_implies_zero_approximation (t := 0) rfl

theorem cone_nonempty_and_members_in_E (hE : uniform_random_variable E) : convex_hull_like_set {x | Cone (S.def_dense_subspace_set n E) x} ∧
    ∀ x, Cone (S.def_dense_subspace_set n E) x → is_nonpositive_on_special_set x ∧ stabilizer_of_coloring E x := by
  obtain ⟨h_dense_subspace, G⟩ := S.g_operator_surjectivity hE
  refine ⟨?_, fun x hx => ?_⟩
  · convert G.span_left_total_subsingleton using 1
    exact Set.ext fun _ => S.cone_iff_span_weighted_sum_generators_3
  obtain ⟨y, h⟩ := S.cone_iff_span_weighted_sum_generators_3.1 hx
  obtain ⟨δ, hδ, rfl⟩ := G.span_second_in_B h
  refine ⟨by simpa using (corner_distance_structure.tensor_decomposition_constrained hE (by have := S.prime_bound_2; omega) hδ (G.span_implies_approximation_span_relation_properties h)).1 0, ?_⟩
  exact h.span_member_in_closed_set (fixed_set_of_cocycle_nonempty_closed E).1 fun _ _ => span_relation_cone_pairing_decomposition.span_implies hE

theorem g_additive_in_gamma (hγ : approximation_transfer_3 p γ) (hγ' : approximation_transfer_3 p γ') (hj : j ≤ n) (hE : uniform_random_variable E) :
    S.G (γ + γ') n j E = S.G γ n j E ⊞₂ S.G γ' n j E := by
  obtain ⟨h_dense_subspace, G⟩ := S.g_operator_surjectivity hE
  refine G.span_left_cancel (.gen (.truncation_submodule (hγ.add hγ') hj)) ?_
  have e : low (γ + γ') j = low γ j + low γ' j := by
    ext i μ
    by_cases h : i < j <;> simp [low, h]
  rw [e, (weight_family_linearity (low_preserves_property hγ j) (low_preserves_property hγ' j) 1 hE).1]
  exact .box (.gen (.truncation_submodule hγ hj)) (.gen (.truncation_submodule hγ' hj))

theorem g_homogeneous_in_gamma (hγ : approximation_transfer_3 p γ) (c : ℝ≥0) (hj : j ≤ n) (hE : uniform_random_variable E) :
    S.G (c • γ) n j E = c • S.G γ n j E := by
  obtain ⟨h_dense_subspace, G⟩ := S.g_operator_surjectivity hE
  refine G.span_left_cancel (.gen (.truncation_submodule (hγ.smul c) hj)) ?_
  have e : low (c • γ) j = c • low γ j := by
    ext i μ
    by_cases h : i < j <;> simp [low, h]
  rw [e, (weight_family_linearity (low_preserves_property hγ j) (low_preserves_property hγ j) c hE).2.1]
  exact .smul c (.gen (.truncation_submodule hγ hj))

omit [W.IsDense] in
private theorem g_output_in_cone (hγ : approximation_transfer_3 p γ) (hj : j ≤ n) : Cone (S.def_dense_subspace_set n E) (S.G γ n j E) :=
  .gen (Or.inl ⟨γ, j, hγ, hj, rfl⟩)

theorem g_finite_additivity {ι : Type} {s : Finset ι} {f : ι → ℝ → ℝ≥0} (hf : ∀ i ∈ s, approximation_transfer_3 p (f i))
    (hj : j ≤ n) (hE : uniform_random_variable E) : S.G (∑ i ∈ s, f i) n j E = span_of_finset_pairwise s fun i => S.G (f i) n j E := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [span_of_finset_pairwise] using S.g_homogeneous_in_gamma approximation_transfer_3.zero_2 0 hj hE
  | insert a s ha ih =>
    have h := fun i (hi : i ∈ s) => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, S.g_additive_in_gamma (hf a (Finset.mem_insert_self a s)) (approximation_transfer_3.marginalize h) hj hE, ih h,
      independent_sum_insert (S.cone_nonempty_and_members_in_E hE).1 ha fun i hi => S.g_output_in_cone (hf i hi) hj]

theorem g_at_n_plus_dual_equals_W (hE : uniform_random_variable E) : S.G (indicator_one_on_support p) n n E ⊞₂ shift_erase D n E = kernel_quotient_path_construction W E := by
  obtain ⟨h_dense_subspace, G⟩ := S.g_operator_surjectivity hE
  refine G.span_left_cancel (.box (.gen (.truncation_submodule property_of_base_function le_rfl)) (.gen .shift_erase)) ?_
  rw [shift_erase, ← (weight_family_linearity (low_preserves_property property_of_base_function n) (fun _ => complement_is_valid_measure_weighted_sum_generators_3) 1 hE).1,
    cone_pairing_decomposition.product_distribution_equal_weights (γ' := fun _ => 1) (fun i hi => by simp [low, hi, plus_complement_eq_one]) E,
    unit_weight_recovers_W hE]
  exact .gen .top

theorem g_monotone_in_gamma_and_level (hγ : approximation_transfer_3 p γ) (hγ' : approximation_transfer_3 p γ') (le : γ ≤ γ') (hj : j ≤ j') (hj' : j' ≤ n) :
    Le (S.G γ n j) (S.G γ' n j') := by
  have hd : approximation_transfer_3 p (γ' - γ) := hγ'.comp_2 hγ.1.1
  refine convex_finset_sum_and_digit_independence.le_congruence_product_splitting_and_reindexing (convex_finset_sum_and_digit_independence.le_add_equiv_sections (S.G_satisfies_property hγ (hj.trans hj'))
    (S.G_satisfies_property hγ hj').eqv (S.G_satisfies_property hd hj').eqv (S.g_monotone_in_j hγ hj hj')) (fun _ _ => rfl)
    fun E hE => ?_
  rw [← S.g_additive_in_gamma hγ hd hj' hE, add_tsub_cancel_of_le le]

private theorem g_scaled_decomposition (lam : ℝ≥0) (hE : uniform_random_variable E) :
    S.G (lam • indicator_one_on_support p) n n E ⊞₂ lam • shift_erase D n E = lam • kernel_quotient_path_construction W E := by
  rw [S.g_homogeneous_in_gamma property_of_base_function lam le_rfl hE, ← normed_smul_metric_space.smul_dist_add, S.g_at_n_plus_dual_equals_W hE]

theorem g_bounded_by_scaled_W (hγ : approximation_transfer_3 p γ) (le : ∀ μ, γ μ ≤ lam) (hj : j ≤ n) :
    Le (S.G γ n j) fun E => lam • kernel_quotient_path_construction W E :=
  convex_finset_sum_and_digit_independence.le_congruence_product_splitting_and_reindexing (convex_finset_sum_and_digit_independence.le_add_equiv_sections (S.G_satisfies_property hγ hj)
    (S.G_satisfies_property (property_of_base_function.smul lam) le_rfl).eqv ((diagonal_is_valid_measure n).eqv.smul lam)
    (S.g_monotone_in_gamma_and_level hγ (property_of_base_function.smul lam) (zeta_measure_structure.gamma_bounded_by_scalar hγ le) hj le_rfl)) (fun _ _ => rfl)
    fun _ hE => S.g_scaled_decomposition lam hE

private theorem co_output_in_cone (hγ : approximation_transfer_3 p γ) (lam : ℝ≥0) : Cone (S.def_dense_subspace_set n E) (S.co γ lam n E) := by
  refine .box ?_ (.smul lam (.gen (Or.inr (Or.inl rfl))))
  rw [← S.G_diag_equals_Z]
  exact S.g_output_in_cone (difference_is_valid_measure_weighted_sum_generators_3 hγ lam) le_rfl

theorem co_is_convolution (hγ : approximation_transfer_3 p γ) (lam : ℝ≥0) (n : ℕ) : eqv_and_measurable_structure (S.co γ lam n) :=
  ⟨(S.output_satisfies _ n (difference_is_valid_measure_weighted_sum_generators_3 hγ lam)).eqv.box ((diagonal_is_valid_measure n).eqv.smul lam), fun _ hE =>
    ((S.cone_nonempty_and_members_in_E hE).2 _ (S.co_output_in_cone hγ lam)).1⟩

theorem g_plus_co_equals_scaled_W (hγ : approximation_transfer_3 p γ) (le : ∀ μ, γ μ ≤ lam) (hE : uniform_random_variable E) :
    S.G γ n n E ⊞₂ S.co γ lam n E = lam • kernel_quotient_path_construction W E := by
  have hK := (S.cone_nonempty_and_members_in_E hE).1
  have hd := difference_is_valid_measure_weighted_sum_generators_3 hγ lam
  simp only [co]
  rw [← S.G_diag_equals_Z, ← hK.associativity_x (S.g_output_in_cone hγ le_rfl) (S.g_output_in_cone hd le_rfl)
    (hK.smul lam _ (.gen (Or.inr (Or.inl rfl)))), ← S.g_additive_in_gamma hγ hd le_rfl hE,
    add_tsub_cancel_of_le (zeta_measure_structure.gamma_bounded_by_scalar hγ le), S.g_scaled_decomposition lam hE]

theorem inner_product_g_with_co_formula (hγ : approximation_transfer_3 p γ) (le : ∀ μ, γ μ ≤ lam) (hj : j ≤ n) (hE : uniform_random_variable E) :
    inner_product_form (S.G γ n j E) (S.co γ lam n E) = j * (lam * integral_single p γ - inner_product_module_map_teichmuller p γ γ) := by
  have h := (S.cone_nonempty_and_members_in_E hE).1.add _ (S.g_output_in_cone hγ le_rfl) _ (S.co_output_in_cone hγ lam) _ (S.g_output_in_cone hγ hj)
  rw [S.g_plus_co_equals_scaled_W hγ le hE, inner_smul_right_normed_cone_structure, inner_symm_normed_cone_structure, S.inner_product_top_with_g_formula hγ hj hE,
    S.gram γ γ n j n E hγ hγ hj le_rfl hE, min_eq_left hj] at h
  linear_combination -h

theorem existence_orthogonal_cone_family {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → product_finite_type → ZMod (p ^ n)}
    (hE : uniform_random_variable fun ω α => E α ω) :
    ∃ ℒ : Set W.M.F, convex_hull_like_set ℒ ∧ (∀ α x, Cone (S.def_dense_subspace_set n (E α)) x → x ∈ ℒ) ∧
      (∀ x ∈ ℒ, is_nonpositive_on_special_set x ∧ stabilizer_of_coloring (fun ω α => E α ω) x) ∧
      ∀ α α' x x', α ≠ α' → Cone (S.def_dense_subspace_set n (E α)) x → Cone (S.def_dense_subspace_set n (E α')) x' →
        inner_product_form x x' = 0 := by
  obtain ⟨hu, hi⟩ := indep_pi_iff.1 hE
  obtain ⟨ℒ, convex_set_exists, sub, hN, -⟩ :=
    dense_subspace_product_distance hi (fun α => (S.cone_nonempty_and_members_in_E (hu α)).1) fun α x hx => (S.cone_nonempty_and_members_in_E (hu α)).2 x hx
  refine ⟨ℒ, convex_set_exists, fun α x hx => sub α hx, hN, fun α α' x x' e hx hx' => ?_⟩
  have h2 : uniform_random_variable (shifted_pair (E α) (E α')) := hE.comp (surjective_add_hom_is_measurable
    ((Pi.evalAddMonoidHom (fun _ => ZMod (p ^ n)) α).prod (Pi.evalAddMonoidHom _ α'))
    fun y => ⟨Pi.single α y.1 + Pi.single α' y.2, by simp [e, e.symm]⟩)
  have h1 := (S.cone_nonempty_and_members_in_E (hu α)).2 x hx
  have h := convex_finset_sum_and_digit_independence.inner_bary_indep h2.indep_2 h1.1 h1.2 (fixed_set_of_cocycle_nonempty_closed _).1.zero
    ((S.cone_nonempty_and_members_in_E (hu α')).2 x' hx').2
  rwa [op_zero_right, zero_cone_shift_subtraction_properties] at h

end zeta_measure_structure
end entropy_decomposition_determinant.module_map_teichmuller
