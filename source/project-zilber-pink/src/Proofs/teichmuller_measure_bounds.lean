module
public import Proofs.trilinear_scalar_construction_2
public import Proofs.gauss_lemma_divisibility_2
public import Proofs.norm_midpoint_interpolation

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.module_map_teichmuller.norm_interpolation_bounds
open _root_.entropy_decomposition_determinant
open normed_smul_metric_space probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime]

section section_name_52
variable {γ γ' : ℝ → ℝ≥0} {η l : ℝ}

theorem pairing_symmetric_measure_interpolation_bounds (γ γ' : ℝ → ℝ≥0) : inner_product_module_map_teichmuller p γ γ' = inner_product_module_map_teichmuller p γ' γ := by
  simp only [inner_product_module_map_teichmuller, mul_comm]

theorem measure_zero_of_zero_argument (γ : ℝ → ℝ≥0) : inner_product_module_map_teichmuller p γ 0 = 0 := by
  simp [inner_product_module_map_teichmuller]

theorem measure_additive_over_finset_sum {ι : Type} {s : Finset ι} {f : ι → ℝ → ℝ≥0} (hγ : polynomial_function_family p γ)
    (hf : ∀ i ∈ s, polynomial_function_family p (f i)) : inner_product_module_map_teichmuller p γ (∑ i ∈ s, f i) = ∑ i ∈ s, inner_product_module_map_teichmuller p γ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [measure_zero_of_zero_argument]
  | insert a s ha ih =>
    rw [Finset.forall_mem_insert] at hf
    rw [Finset.sum_insert ha, Finset.sum_insert ha, p_functional_additive_in_second_arg hf.1.1 (polynomial_function_family.height_sum_le_bounded_arithmetic_instances_3 hf.2).1 hγ.1, ih hf.2]

abbrev scaled_indicator (η l : ℝ) : ℝ → ℝ≥0 := (lo η l).toNNReal • interval_indicator_probabilistic_independence_bounds_3 η l

omit [Fact p.Prime] in
theorem half_lower_bound_lo (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l) : l / 2 ≤ lo η l := by
  unfold lo
  nlinarith [h.height_one_inv_le_two, h.eta_lt_quarter]

theorem discriminant_identity (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l) :
    inner_product_module_map_teichmuller p (scaled_indicator η l) (scaled_indicator η l) = lo η l ^ 2 * log_ratio_expr η := by
  have extend_char_hom_integral : 0 ≤ lo η l := le_trans (by linarith [h.height_one_inv_le_two]) (half_lower_bound_lo h)
  have e : ∀ μ, (scaled_indicator η l μ : ℝ) * scaled_indicator η l μ = lo η l ^ 2 * (interval_indicator_probabilistic_independence_bounds_3 η l μ : ℝ) := fun μ => by
    by_cases hμ : μ ∈ holds_for_small_eta η l <;> simp [interval_indicator_probabilistic_independence_bounds_3, hμ, Real.coe_toNNReal _ extend_char_hom_integral, sq]
  simp only [inner_product_module_map_teichmuller, e, MeasureTheory.integral_const_mul, h.integral_of_weighted_indicator_equals_sqrt_two_pow_j_inv.1]

theorem measure_zero_disjoint_intervals {l' : ℝ} (h : hi_expand η l ≤ lo η l') : inner_product_module_map_teichmuller p (scaled_indicator η l) (scaled_indicator η l') = 0 := by
  have e : ∀ μ, (scaled_indicator η l μ : ℝ) * scaled_indicator η l' μ = 0 := fun μ => by
    by_cases hμ : μ ∈ holds_for_small_eta η l
    · have : μ ∉ holds_for_small_eta η l' := fun h' => lt_irrefl μ ((hμ.2.trans_le h).trans h'.1)
      simp [interval_indicator_probabilistic_independence_bounds_3, this]
    · simp [interval_indicator_probabilistic_independence_bounds_3, hμ]
  unfold inner_product_module_map_teichmuller
  rw [MeasureTheory.integral_congr_ae (.of_forall e), MeasureTheory.integral_zero]

theorem measure_sum_decomposition_measure_interpolation_bounds {Λ : Finset ℝ} (h : cone_pairing_decomposition.valid_partition_condition_cone_pairing_decomposition p η Λ) (hI : ∀ l ∈ Λ, holds_for_small_eta η l ⊆ support_interval p) :
    inner_product_module_map_teichmuller p (∑ l ∈ Λ, scaled_indicator η l) (∑ l ∈ Λ, scaled_indicator η l) =
      ∑ l ∈ Λ, inner_product_module_map_teichmuller p (scaled_indicator η l) (scaled_indicator η l) := by
  have pf : ∀ l ∈ Λ, polynomial_function_family p (scaled_indicator η l) := fun l hl => (property_of_transformed_function (hI l hl)).smul _
  rw [measure_additive_over_finset_sum (polynomial_function_family.height_sum_le_bounded_arithmetic_instances_3 pf) pf]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [pairing_symmetric_measure_interpolation_bounds, measure_additive_over_finset_sum (pf l hl) pf]
  refine Finset.sum_eq_single l (fun l' hl' ne => ?_) (absurd hl)
  rcases lt_or_gt_of_ne ne with lt | lt
  · rw [pairing_symmetric_measure_interpolation_bounds]
    exact measure_zero_disjoint_intervals (h.disjoint_spans_preserved l' hl' l hl lt)
  · exact measure_zero_disjoint_intervals (h.disjoint_spans_preserved l hl l' hl' lt)

theorem interval_le_diameter {U : Set ℝ} (h : holds_for_small_eta η l ⊆ U) : scaled_indicator η l ≤ indicator_nnreal_module_map_teichmuller U := by
  intro μ
  by_cases hμ : μ ∈ holds_for_small_eta η l
  · simp [interval_indicator_probabilistic_independence_bounds_3, indicator_nnreal_module_map_teichmuller, hμ, h hμ]
    exact Real.toNNReal_le_toNNReal hμ.1.le
  · simp [interval_indicator_probabilistic_independence_bounds_3, hμ]

theorem sqrt_measure_lower_bound (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l) {t : ℝ} (ht : 0 < t) (main_hypothesis_bundle_instance : t ≤ 1) (hη : η ≤ t ^ 2) :
    √(2 * (η * l) ^ 2 * log_ratio_expr η) ≤ 4 * t * inner_product_module_map_teichmuller p (scaled_indicator η l) (scaled_indicator η l) ∧
      2 * (η * l) ^ 2 * log_ratio_expr η ≤ 8 * t * inner_product_module_map_teichmuller p (scaled_indicator η l) (scaled_indicator η l) := by
  rw [discriminant_identity h]
  have eta_pos := h.eta_pos
  have eta_lt_quarter := h.eta_lt_quarter
  have choice_q_H_pi_bound := h.height_one_inv_le_two
  have hw : 2 * η / 3 ≤ log_ratio_expr η := by
    have := Real.one_sub_inv_le_log_of_pos
      (div_pos (by linarith) (by linarith) : 0 < (1 + η / 2) / (1 - η / 4))
    have key : (1 - η / 4) / (1 + η / 2) ≤ 1 - 2 * η / 3 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    rw [inv_div] at this
    unfold log_ratio_expr
    linarith
  have hL : 15 / 16 * l ≤ lo η l := by unfold lo; nlinarith
  set L := lo η l
  have hl : l ^ 2 ≤ 2 * L ^ 2 := by nlinarith
  have eta_sq_le_t2_eta : η * η ≤ t ^ 2 * η := mul_le_mul_of_nonneg_right hη eta_pos.le
  have w_is_grade_zero : 0 ≤ log_ratio_expr η := by linarith
  refine ⟨Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩, ?_⟩
  · calc _ = η * η * l ^ 2 * (2 * log_ratio_expr η) := by ring
      _ ≤ t ^ 2 * (3 / 2 * log_ratio_expr η) * (2 * L ^ 2) * (2 * log_ratio_expr η) := by gcongr; nlinarith
      _ ≤ _ := by
        nlinarith [mul_nonneg (by positivity :      0 ≤ t ^ 2 * L ^ 2 * log_ratio_expr η ^ 2)
          (by nlinarith : 0 ≤ 16 * L ^ 2 - 6)]
  · have := mul_le_mul hl (by nlinarith : η * η ≤ t / 4) (by positivity) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right this w_is_grade_zero]
end section_name_52

variable {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W} [W.IsDense] (S : zeta_measure_structure D) {γ γ' : ℝ → ℝ≥0} {n : ℕ}

omit [W.IsDense] in
private theorem box_add_rearrangement {ℒ : Set W.M.F} (h : convex_hull_like_set ℒ) {a b c d : W.M.F} (ha : a ∈ ℒ) (hb : b ∈ ℒ)
    (hc : c ∈ ℒ) (hd : d ∈ ℒ) : (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (a ⊞₂ c) ⊞₂ (b ⊞₂ d) := by
  rw [h.shift_associativity ha hb (h.box _ hc _ hd), ← h.shift_associativity hb hc hd, op_commutativity b c, h.shift_associativity hc hb hd,
    ← h.shift_associativity ha hc (h.box _ hb _ hd)]

theorem exists_valid_set_orthogonality {A B : saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data (pair_height_add A B)) :
    ∃ ℒ : Set W.M.F, convex_hull_like_set ℒ ∧
    (∀ {γ j}, polynomial_function_family p γ → j ≤ n → S.G γ n j A ∈ ℒ ∧ S.G γ n j B ∈ ℒ) ∧
    ∀ {γ γ' j j'}, polynomial_function_family p γ → polynomial_function_family p γ' → j ≤ n → j' ≤ n →
      fin_sum_inclusion (S.G γ n j A) (S.G γ' n j' B) = 0 := by
  have two : proper_analytic_action_data fun ω α => ![A, B] α ω := by
    convert hE.comp (equiv_is_measurable (finTwoArrowEquiv _).symm) using 1
    funext ω α
    fin_cases α <;> rfl
  obtain ⟨ℒ, flat, mem, -, multidim_character_sum⟩ := S.existence_orthogonal_cone_family two
  exact ⟨ℒ, flat, fun hγ hj => ⟨mem 0 _ (.gen (.inl ⟨_, _, hγ, hj, rfl⟩)),
    mem 1 _ (.gen (.inl ⟨_, _, hγ, hj, rfl⟩))⟩, fun hγ hγ' hj hj' =>
    multidim_character_sum 0 1 _ _ (by decide) (.gen (.inl ⟨_, _, hγ, hj, rfl⟩)) (.gen (.inl ⟨_, _, hγ', hj', rfl⟩))⟩

theorem sg_sum_decomposition (hγ : polynomial_function_family p γ) (hγ' : polynomial_function_family p γ') {j j' : ℕ} (hj : j ≤ n) (hj' : j' ≤ n)
    {A B : saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data (pair_height_add A B)) :
    S.G (γ + γ') n j A ⊞₂ S.G (γ + γ') n j' B =
      (S.G γ n j A ⊞₂ S.G γ n j' B) ⊞₂ (S.G γ' n j A ⊞₂ S.G γ' n j' B) := by
  obtain ⟨pi_pow_mem_A, h_prob_indep_16, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hE
  obtain ⟨ℒ, flat, mem, -⟩ := exists_valid_set_orthogonality S hE
  rw [S.g_additive_in_gamma hγ hγ' hj pi_pow_mem_A, S.g_additive_in_gamma hγ hγ' hj' h_prob_indep_16]
  exact box_add_rearrangement flat (mem hγ hj).1 (mem hγ' hj).1 (mem hγ hj').2 (mem hγ' hj').2

theorem nonneg_inner_product_sg (hγ : polynomial_function_family p γ) {j : ℕ} (hj : j ≤ n) {E : saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data E)
    {u : W.M.F} (hu : exists_coloring_stabilizer_probabilistic_independence_bounds_3 u) : 0 ≤ fin_sum_inclusion u (S.G γ n j E) := by
  rw [hermitian_trace_form_symmetric]
  exact nonneg_pairing_probabilistic_independence_bounds_3 (S.G_satisfies_property hγ hj) (S.G_monotone_in_A hγ hγ le_rfl le_rfl hj) hE hu

variable {m : ℕ} {X Y : saturation_set → ZMod (p ^ (m + 1))}

abbrev one_point_measure_def (γ : ℝ → ℝ≥0) (X Y : saturation_set → ZMod (p ^ (m + 1))) : OnePoint (positive_valuation_set p) → W.M.F :=
  def_a (S.G γ (m + 1) (m + 1)) (S.G γ (m + 1) m) X Y
abbrev select_good_mf (γ : ℝ → ℝ≥0) (X Y : saturation_set → ZMod (p ^ (m + 1))) : OnePoint (positive_valuation_set p) → W.M.F :=
  def_b (S.G γ (m + 1) (m + 1)) (S.G γ (m + 1) m) X Y
abbrev fiber_measure_def (γ : ℝ → ℝ≥0) (X Y : saturation_set → ZMod (p ^ (m + 1))) (s : ZMod p) : W.M.F :=
  def_c (S.G γ (m + 1) (m + 1)) (S.G γ (m + 1) m) X Y s

variable (hE : proper_analytic_action_data (pair_height_add X Y))
include hE

omit [W.IsDense] in
private theorem linear_combination_hypothesis (c : ℕ) :
    proper_analytic_action_data (pair_height_add (fun ω => X ω + (c : ZMod (p ^ (m + 1))) * Y ω) Y) := by
  simpa using cone_pairing_decomposition.independence_add_right hE 1 c

omit [W.IsDense] in
theorem pairwise_indep_sum : proper_analytic_action_data (pair_height_add (fun ω => X ω + Y ω) Y) := by
  simpa using linear_combination_hypothesis hE 1

theorem additive_in_gamma_measure_interpolation_bounds_2 (hγ : polynomial_function_family p γ) (hγ' : polynomial_function_family p γ') (v) :
    one_point_measure_def S (γ + γ') X Y v = one_point_measure_def S γ X Y v ⊞₂ one_point_measure_def S γ' X Y v := by
  obtain ⟨prob_indep_bound, h_indep_8, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hE
  simp only [one_point_measure_def, def_a]
  rw [sg_sum_decomposition S hγ hγ' le_rfl m.le_succ (pairwise_indep_sum hE), S.g_additive_in_gamma hγ hγ' le_rfl prob_indep_bound,
    S.g_additive_in_gamma hγ hγ' le_rfl h_indep_8, interpolation_additive]

theorem additive_in_gamma_measure_interpolation_bounds_3 (hγ : polynomial_function_family p γ) (hγ' : polynomial_function_family p γ') (v) :
    select_good_mf S (γ + γ') X Y v = select_good_mf S γ X Y v ⊞₂ select_good_mf S γ' X Y v := by
  obtain ⟨-, h_indep_8, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hE
  simp only [select_good_mf, def_b]
  rw [sg_sum_decomposition S hγ hγ' le_rfl m.le_succ hE,
    S.g_additive_in_gamma hγ hγ' le_rfl (indep_pair_iff_probabilistic_independence_bounds_3.1 (pairwise_indep_sum hE)).1, S.g_additive_in_gamma hγ hγ' le_rfl h_indep_8, interpolation_additive]

omit [W.IsDense] in
theorem predicate_holds_for_both_constructions {P : W.M.F → Prop} (box : ∀ x y, P x → P y → P (x ⊞₂ y))
    (h : ∀ j ≤ m + 1, ∀ E, proper_analytic_action_data E → measurable_wrt E (pair_height_add X Y) → P (S.G γ (m + 1) j E)) (v) :
    P (one_point_measure_def S γ X Y v) ∧ P (select_good_mf S γ X Y v) := by
  obtain ⟨prob_indep_bound, h_indep_8, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hE
  have top := h (m + 1) le_rfl
  have low := h m m.le_succ Y h_indep_8 fun _ _ e => congrArg Prod.snd e
  have tX := top X prob_indep_bound fun _ _ e => congrArg Prod.fst e
  have norm_via_algebra_map := top Y h_indep_8 fun _ _ e => congrArg Prod.snd e
  have tsum_power_series := top _ (indep_pair_iff_probabilistic_independence_bounds_3.1 (pairwise_indep_sum hE)).1 fun _ _ e => by
    simp only [pair_height_add, Prod.mk.injEq] at e
    simp only [e.1, e.2]
  exact ⟨interpolation_preserves_property_measure_interpolation_bounds tX (box _ _ tsum_power_series low) norm_via_algebra_map v, interpolation_preserves_property_measure_interpolation_bounds (box _ _ tX low) tsum_power_series norm_via_algebra_map v⟩

theorem both_constructions_satisfy (hγ : polynomial_function_family p γ) (v) :
    stabilizer_of_coloring (pair_height_add X Y) (one_point_measure_def S γ X Y v) ∧ stabilizer_of_coloring (pair_height_add X Y) (select_good_mf S γ X Y v) :=
  predicate_holds_for_both_constructions S hE (P := fun x => stabilizer_of_coloring (pair_height_add X Y) x) (fun _ _ hx hy => (fixed_set_of_cocycle_nonempty_closed _).1.box _ hx _ hy)
    (fun _ hj _ h_k_exists_3 f => ((S.G_satisfies_property hγ hj).eqv.span_implies h_k_exists_3).mono f) v

theorem both_constructions_nonneg (hγ : polynomial_function_family p γ) {u : W.M.F} (hu : exists_coloring_stabilizer_probabilistic_independence_bounds_3 u) (v) :
    0 ≤ fin_sum_inclusion u (one_point_measure_def S γ X Y v) ∧ 0 ≤ fin_sum_inclusion u (select_good_mf S γ X Y v) :=
  predicate_holds_for_both_constructions S hE (P := fun x => 0 ≤ fin_sum_inclusion u x)
    (fun _ _ hx hy => (halfspace_is_convex_cone_closed u).1.box _ hx _ hy)
    (fun _ hj _ h_k_exists_3 _ => nonneg_inner_product_sg S hγ hj h_k_exists_3 hu) v

theorem squared_bound_across_gamma_ordering (hγ : polynomial_function_family p γ) (hγ' : polynomial_function_family p γ') (le : γ ≤ γ') :
    p_adic_norm_formula (omega_comap p (three_point_finset p) (one_point_measure_def S γ X Y)) ^ 2 ≤
      fin_sum_inclusion (omega_comap p (three_point_finset p) (one_point_measure_def S γ X Y)) (omega_comap p (three_point_finset p) (one_point_measure_def S γ' X Y)) ∧
    p_adic_norm_formula (omega_comap p (three_point_finset p) (select_good_mf S γ X Y)) ^ 2 ≤
      fin_sum_inclusion (omega_comap p (three_point_finset p) (select_good_mf S γ X Y)) (omega_comap p (three_point_finset p) (select_good_mf S γ' X Y)) := by
  have hd := hγ'.sub_2 hγ.1.1
  have sum : γ + (γ' - γ) = γ' := funext fun μ => add_tsub_cancel_of_le (le μ)
  refine ⟨interpolation_cauchy_schwarz p (r := one_point_measure_def S (γ' - γ) X Y) (fun v _ => ?_) fun v _ s => ?_,
    interpolation_cauchy_schwarz p (r := select_good_mf S (γ' - γ) X Y) (fun v _ => ?_) fun v _ s => ?_⟩
  · rw [← additive_in_gamma_measure_interpolation_bounds_2 S hE hγ hd, sum]
  · rw [hermitian_trace_form_symmetric]
    exact (both_constructions_nonneg S hE hd ((interpolation_preserves_vanishing (fun v _ => (both_constructions_satisfy S hE hγ v).1) s).coloring_stabilizer_with_local_implies_exists_coloring_stabilizer hE.1) v).1
  · rw [← additive_in_gamma_measure_interpolation_bounds_3 S hE hγ hd, sum]
  · rw [hermitian_trace_form_symmetric]
    exact (both_constructions_nonneg S hE hd ((interpolation_preserves_vanishing (fun v _ => (both_constructions_satisfy S hE hγ v).2) s).coloring_stabilizer_with_local_implies_exists_coloring_stabilizer hE.1) v).2

private theorem expand_as_triple_sum (hγ : polynomial_function_family p γ) (s : ZMod p) :
    fiber_measure_def S γ X Y s = (S.G γ (m + 1) (m + 1) (fun ω => X ω + (s.val : ZMod (p ^ (m + 1))) * Y ω) ⊞₂
      S.G γ (m + 1) (m + 1) Y) ⊞₂
      (S.G γ (m + 1) (m + 1) (fun ω => X ω + (s.val : ZMod (p ^ (m + 1))) * Y ω) ⊞₂
        S.G γ (m + 1) m Y) := by
  have sh := S.gauss_lemma_divisibility_general (i := 0) hγ le_rfl le_rfl (by omega) (s.val : ZMod (p ^ (m + 1))) X Y hE
  rw [pow_zero, one_mul] at sh
  simp only [fiber_measure_def, def_c]
  rw [← sh]

theorem inner_product_formula_measure_interpolation_bounds (hγ : polynomial_function_family p γ) (hγ' : polynomial_function_family p γ') (s : ZMod p) :
    fin_sum_inclusion (fiber_measure_def S γ X Y s) (fiber_measure_def S γ' X Y s) = (8 * m + 5) * inner_product_module_map_teichmuller p γ γ' := by
  obtain ⟨pi_pow_mem_A, h_indep_8, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (linear_combination_hypothesis hE s.val)
  obtain ⟨ℒ, flat, mem, multidim_character_sum⟩ := exists_valid_set_orthogonality S (linear_combination_hypothesis hE s.val)
  have sc_growth_lower_bound : ∀ {x y z w}, x ∈ ℒ → y ∈ ℒ → z ∈ ℒ → w ∈ ℒ →
      fin_sum_inclusion (x ⊞₂ y) (z ⊞₂ w) = fin_sum_inclusion x z + fin_sum_inclusion x w + fin_sum_inclusion y z + fin_sum_inclusion y w := by
    intro x y z w hx hy hz hw
    rw [flat.add _ hz _ hw _ (flat.box _ hx _ hy), hermitian_trace_form_symmetric _ z, hermitian_trace_form_symmetric _ w,
      flat.add _ hx _ hy _ hz, flat.add _ hx _ hy _ hw, hermitian_trace_form_symmetric z, hermitian_trace_form_symmetric z, hermitian_trace_form_symmetric w, hermitian_trace_form_symmetric w]
    ring
  obtain ⟨admissible_from_relation, graded_alg_hom_iterated⟩ := mem hγ le_rfl
  obtain ⟨-, map_ofReal_formula⟩ := mem hγ m.le_succ
  obtain ⟨ma', mb'⟩ := mem hγ' le_rfl
  obtain ⟨-, mc'⟩ := mem hγ' m.le_succ
  rw [expand_as_triple_sum S hE hγ, expand_as_triple_sum S hE hγ', sc_growth_lower_bound (flat.box _ admissible_from_relation _ graded_alg_hom_iterated) (flat.box _ admissible_from_relation _ map_ofReal_formula)
    (flat.box _ ma' _ mb') (flat.box _ ma' _ mc'), sc_growth_lower_bound admissible_from_relation graded_alg_hom_iterated ma' mb', sc_growth_lower_bound admissible_from_relation graded_alg_hom_iterated ma' mc',
    sc_growth_lower_bound admissible_from_relation map_ofReal_formula ma' mb', sc_growth_lower_bound admissible_from_relation map_ofReal_formula ma' mc', hermitian_trace_form_symmetric (S.G γ _ _ Y), hermitian_trace_form_symmetric (S.G γ _ m Y),
    multidim_character_sum hγ hγ' le_rfl le_rfl, multidim_character_sum hγ hγ' le_rfl m.le_succ, multidim_character_sum hγ' hγ le_rfl le_rfl,
    multidim_character_sum hγ' hγ le_rfl m.le_succ]
  have g := fun {j j' E} hj hj' (h_k_exists_3 : proper_analytic_action_data E) => S.gram γ γ' (m + 1) j j' E hγ hγ' hj hj' h_k_exists_3
  simp only [zeta_measure_structure.G, g le_rfl le_rfl pi_pow_mem_A, g le_rfl le_rfl h_indep_8, g le_rfl m.le_succ h_indep_8,
    g m.le_succ le_rfl h_indep_8, g m.le_succ m.le_succ h_indep_8, min_self, min_eq_right m.le_succ,
    min_eq_left m.le_succ]
  push_cast
  ring

theorem norm_squared_measure_interpolation_bounds (hγ : polynomial_function_family p γ) (s : ZMod p) : p_adic_norm_formula (fiber_measure_def S γ X Y s) ^ 2 = (8 * m + 5) * inner_product_module_map_teichmuller p γ γ := by
  rw [← norm_sq_eq_sq_norm, inner_product_formula_measure_interpolation_bounds S hE hγ hγ s]

theorem distance_squared (hγ : polynomial_function_family p γ) (hγ' : polynomial_function_family p γ') (s : ZMod p) :
    dist (fiber_measure_def S γ X Y s) (fiber_measure_def S γ' X Y s) ^ 2 = (8 * m + 5) * l2_distance_squared p γ γ' := by
  have e := inner_product_formula_measure_interpolation_bounds S hE hγ hγ' s
  have n1 := norm_squared_measure_interpolation_bounds S hE hγ s
  have shift_two := norm_squared_measure_interpolation_bounds S hE hγ' s
  rw [fin_sum_inclusion] at e
  rw [distance_identity_module_map_teichmuller hγ.1 hγ'.1]
  linarith

theorem additive_in_gamma_measure_interpolation_bounds_4 (hγ : polynomial_function_family p γ) (hγ' : polynomial_function_family p γ') (s : ZMod p) :
    fiber_measure_def S (γ + γ') X Y s = fiber_measure_def S γ X Y s ⊞₂ fiber_measure_def S γ' X Y s := by
  obtain ⟨pi_pow_mem_A, h_indep_8, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (linear_combination_hypothesis hE s.val)
  obtain ⟨ℒ, flat, mem, -⟩ := exists_valid_set_orthogonality S (linear_combination_hypothesis hE s.val)
  obtain ⟨admissible_from_relation, graded_alg_hom_iterated⟩ := mem hγ le_rfl
  obtain ⟨-, map_ofReal_formula⟩ := mem hγ m.le_succ
  obtain ⟨ma', mb'⟩ := mem hγ' le_rfl
  obtain ⟨-, mc'⟩ := mem hγ' m.le_succ
  rw [expand_as_triple_sum S hE (hγ.add hγ'), expand_as_triple_sum S hE hγ, expand_as_triple_sum S hE hγ', S.g_additive_in_gamma hγ hγ' le_rfl pi_pow_mem_A,
    S.g_additive_in_gamma hγ hγ' le_rfl h_indep_8, S.g_additive_in_gamma (n := m + 1) hγ hγ' m.le_succ h_indep_8,
    box_add_rearrangement flat admissible_from_relation ma' graded_alg_hom_iterated mb', box_add_rearrangement flat admissible_from_relation ma' map_ofReal_formula mc']
  exact box_add_rearrangement flat (flat.box _ admissible_from_relation _ graded_alg_hom_iterated) (flat.box _ ma' _ mb') (flat.box _ admissible_from_relation _ map_ofReal_formula)
    (flat.box _ ma' _ mc')

theorem subadditivity_of_over {ι : Type} {t : Finset ι} {f : ι → ℝ → ℝ≥0} (hf : ∀ i ∈ t, polynomial_function_family p (f i))
    (s : ZMod p) (u : W.M.F) :
    ∑ i ∈ t, fin_sum_inclusion u (fiber_measure_def S (f i) X Y s) ≤ fin_sum_inclusion u (fiber_measure_def S (∑ i ∈ t, f i) X Y s) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have := norm_squared_measure_interpolation_bounds S hE polynomial_function_family.integrable_zero_2 s
    rw [measure_zero_of_zero_argument, mul_zero, sq_eq_zero_iff, p_adic_norm_formula, dist_eq_zero] at this
    simp [this, fin_sum_inclusion, p_adic_norm_formula]
  | insert a t ha ih =>
    rw [Finset.forall_mem_insert] at hf
    rw [Finset.sum_insert ha, Finset.sum_insert ha, additive_in_gamma_measure_interpolation_bounds_4 S hE hf.1 (polynomial_function_family.height_sum_le_bounded_arithmetic_instances_3 hf.2)]
    linarith [ih hf.2, additive_pairing u (fiber_measure_def S (f a) X Y s) (fiber_measure_def S (∑ i ∈ t, f i) X Y s)]

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.module_map_teichmuller.norm_interpolation_bounds
