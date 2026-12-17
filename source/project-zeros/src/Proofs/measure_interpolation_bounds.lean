module
public import Proofs.trilinear_scalar_construction
public import Proofs.gauss_lemma_divisibility
public import Proofs.norm_midpoint_interpolation

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.norm_interpolation_bounds
open normed_smul_metric_space probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime]

section section_name_13
variable {γ γ' : ℝ → ℝ≥0} {η l : ℝ}

theorem pairing_symmetric_measure_interpolation_bounds (γ γ' : ℝ → ℝ≥0) : inner_product_module_map_teichmuller p γ γ' = inner_product_module_map_teichmuller p γ' γ := by
  simp only [inner_product_module_map_teichmuller, mul_comm]

theorem measure_zero_of_zero_argument (γ : ℝ → ℝ≥0) : inner_product_module_map_teichmuller p γ 0 = 0 := by
  simp [inner_product_module_map_teichmuller]

theorem measure_additive_over_finset_sum {ι : Type} {s : Finset ι} {f : ι → ℝ → ℝ≥0} (hγ : approximation_transfer_3 p γ)
    (hf : ∀ i ∈ s, approximation_transfer_3 p (f i)) : inner_product_module_map_teichmuller p γ (∑ i ∈ s, f i) = ∑ i ∈ s, inner_product_module_map_teichmuller p γ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [measure_zero_of_zero_argument]
  | insert a s ha ih =>
    rw [Finset.forall_mem_insert] at hf
    rw [Finset.sum_insert ha, Finset.sum_insert ha, p_functional_additive_in_second_arg hf.1.1 (approximation_transfer_3.marginalize hf.2).1 hγ.1, ih hf.2]

abbrev pairing_map (η l : ℝ) : ℝ → ℝ≥0 := (lo η l).toNNReal • interval_indicator_probabilistic_independence_bounds_3 η l

omit [Fact p.Prime] in
theorem lower_bound_half_length (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l) : l / 2 ≤ lo η l := by
  unfold lo
  nlinarith [h.sum_le_sqrt_bound, h.eta_lt_quarter]

theorem measure_self_of_interval (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l) :
    inner_product_module_map_teichmuller p (pairing_map η l) (pairing_map η l) = lo η l ^ 2 * log_ratio_expr η := by
  have extend_char_hom_integral : 0 ≤ lo η l := le_trans (by linarith [h.sum_le_sqrt_bound]) (lower_bound_half_length h)
  have e : ∀ μ, (pairing_map η l μ : ℝ) * pairing_map η l μ = lo η l ^ 2 * (interval_indicator_probabilistic_independence_bounds_3 η l μ : ℝ) := fun μ => by
    by_cases hμ : μ ∈ shift_join η l <;> simp [interval_indicator_probabilistic_independence_bounds_3, hμ, Real.coe_toNNReal _ extend_char_hom_integral, sq]
  simp only [inner_product_module_map_teichmuller, e, MeasureTheory.integral_const_mul, h.three_integral_identities.1]

theorem measure_zero_disjoint_intervals {l' : ℝ} (h : hi_expand η l ≤ lo η l') : inner_product_module_map_teichmuller p (pairing_map η l) (pairing_map η l') = 0 := by
  have e : ∀ μ, (pairing_map η l μ : ℝ) * pairing_map η l' μ = 0 := fun μ => by
    by_cases hμ : μ ∈ shift_join η l
    · have : μ ∉ shift_join η l' := fun h' => lt_irrefl μ ((hμ.2.trans_le h).trans h'.1)
      simp [interval_indicator_probabilistic_independence_bounds_3, this]
    · simp [interval_indicator_probabilistic_independence_bounds_3, hμ]
  unfold inner_product_module_map_teichmuller
  rw [MeasureTheory.integral_congr_ae (.of_forall e), MeasureTheory.integral_zero]

theorem measure_sum_decomposition_measure_interpolation_bounds {Λ : Finset ℝ} (h : cone_pairing_decomposition.valid_partition_condition_cone_pairing_decomposition p η Λ) (hI : ∀ l ∈ Λ, shift_join η l ⊆ open_interval_one_to_p p) :
    inner_product_module_map_teichmuller p (∑ l ∈ Λ, pairing_map η l) (∑ l ∈ Λ, pairing_map η l) =
      ∑ l ∈ Λ, inner_product_module_map_teichmuller p (pairing_map η l) (pairing_map η l) := by
  have pf : ∀ l ∈ Λ, approximation_transfer_3 p (pairing_map η l) := fun l hl => (property_of_transformed_function (hI l hl)).smul _
  rw [measure_additive_over_finset_sum (approximation_transfer_3.marginalize pf) pf]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [pairing_symmetric_measure_interpolation_bounds, measure_additive_over_finset_sum (pf l hl) pf]
  refine Finset.sum_eq_single l (fun l' hl' ne => ?_) (absurd hl)
  rcases lt_or_gt_of_ne ne with lt | lt
  · rw [pairing_symmetric_measure_interpolation_bounds]
    exact measure_zero_disjoint_intervals (h.disjoint_spans_preserved l' hl' l hl lt)
  · exact measure_zero_disjoint_intervals (h.disjoint_spans_preserved l hl l' hl' lt)

theorem interval_le_diameter {U : Set ℝ} (h : shift_join η l ⊆ U) : pairing_map η l ≤ combined_subspace U := by
  intro μ
  by_cases hμ : μ ∈ shift_join η l
  · simp [interval_indicator_probabilistic_independence_bounds_3, combined_subspace, hμ, h hμ]
    exact Real.toNNReal_le_toNNReal hμ.1.le
  · simp [interval_indicator_probabilistic_independence_bounds_3, hμ]

theorem sqrt_measure_lower_bound (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l) {t : ℝ} (ht : 0 < t) (height_eq_one_when_in_ring : t ≤ 1) (hη : η ≤ t ^ 2) :
    √(2 * (η * l) ^ 2 * log_ratio_expr η) ≤ 4 * t * inner_product_module_map_teichmuller p (pairing_map η l) (pairing_map η l) ∧
      2 * (η * l) ^ 2 * log_ratio_expr η ≤ 8 * t * inner_product_module_map_teichmuller p (pairing_map η l) (pairing_map η l) := by
  rw [measure_self_of_interval h]
  have eta_pos := h.eta_pos
  have eta_lt_quarter := h.eta_lt_quarter
  have choice_q_H_pi_bound := h.sum_le_sqrt_bound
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
  have kronecker_delta_index : 0 ≤ log_ratio_expr η := by linarith
  refine ⟨Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩, ?_⟩
  · calc _ = η * η * l ^ 2 * (2 * log_ratio_expr η) := by ring
      _ ≤ t ^ 2 * (3 / 2 * log_ratio_expr η) * (2 * L ^ 2) * (2 * log_ratio_expr η) := by gcongr; nlinarith
      _ ≤ _ := by
        nlinarith [mul_nonneg (by positivity :      0 ≤ t ^ 2 * L ^ 2 * log_ratio_expr η ^ 2)
          (by nlinarith : 0 ≤ 16 * L ^ 2 - 6)]
  · have := mul_le_mul hl (by nlinarith : η * η ≤ t / 4) (by positivity) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right this kronecker_delta_index]
end section_name_13

variable {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W} [W.IsDense] (S : zeta_measure_structure D) {γ γ' : ℝ → ℝ≥0} {n : ℕ}

omit [W.IsDense] in
private theorem commutative_pair_swap {ℒ : Set W.M.F} (h : convex_hull_like_set ℒ) {a b c d : W.M.F} (ha : a ∈ ℒ) (hb : b ∈ ℒ)
    (hc : c ∈ ℒ) (hd : d ∈ ℒ) : (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (a ⊞₂ c) ⊞₂ (b ⊞₂ d) := by
  rw [h.associativity_x ha hb (h.box _ hc _ hd), ← h.associativity_x hb hc hd, op_commutativity b c, h.associativity_x hc hb hd,
    ← h.associativity_x ha hc (h.box _ hb _ hd)]

theorem embedding_extension_to_triple {A B : product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable (shifted_pair A B)) :
    ∃ ℒ : Set W.M.F, convex_hull_like_set ℒ ∧
    (∀ {γ j}, approximation_transfer_3 p γ → j ≤ n → S.G γ n j A ∈ ℒ ∧ S.G γ n j B ∈ ℒ) ∧
    ∀ {γ γ' j j'}, approximation_transfer_3 p γ → approximation_transfer_3 p γ' → j ≤ n → j' ≤ n →
      inner_product_form (S.G γ n j A) (S.G γ' n j' B) = 0 := by
  have two : uniform_random_variable fun ω α => ![A, B] α ω := by
    convert hE.comp (equiv_is_valid (finTwoArrowEquiv _).symm) using 1
    funext ω α
    fin_cases α <;> rfl
  obtain ⟨ℒ, flat, mem, -, main_inequality_decay⟩ := S.existence_orthogonal_cone_family two
  exact ⟨ℒ, flat, fun hγ hj => ⟨mem 0 _ (.gen (.inl ⟨_, _, hγ, hj, rfl⟩)),
    mem 1 _ (.gen (.inl ⟨_, _, hγ, hj, rfl⟩))⟩, fun hγ hγ' hj hj' =>
    main_inequality_decay 0 1 _ _ (by decide) (.gen (.inl ⟨_, _, hγ, hj, rfl⟩)) (.gen (.inl ⟨_, _, hγ', hj', rfl⟩))⟩

theorem sg_sum_decomposition (hγ : approximation_transfer_3 p γ) (hγ' : approximation_transfer_3 p γ') {j j' : ℕ} (hj : j ≤ n) (hj' : j' ≤ n)
    {A B : product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable (shifted_pair A B)) :
    S.G (γ + γ') n j A ⊞₂ S.G (γ + γ') n j' B =
      (S.G γ n j A ⊞₂ S.G γ n j' B) ⊞₂ (S.G γ' n j A ⊞₂ S.G γ' n j' B) := by
  obtain ⟨pi_pow_mem_A, h_prob_indep_20, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hE
  obtain ⟨ℒ, flat, mem, -⟩ := embedding_extension_to_triple S hE
  rw [S.g_additive_in_gamma hγ hγ' hj pi_pow_mem_A, S.g_additive_in_gamma hγ hγ' hj' h_prob_indep_20]
  exact commutative_pair_swap flat (mem hγ hj).1 (mem hγ' hj).1 (mem hγ hj').2 (mem hγ' hj').2

theorem nonneg_inner_product_sg (hγ : approximation_transfer_3 p γ) {j : ℕ} (hj : j ≤ n) {E : product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable E)
    {u : W.M.F} (hu : exists_coloring_stabilizer_probabilistic_independence_bounds_3 u) : 0 ≤ inner_product_form u (S.G γ n j E) := by
  rw [inner_symm_normed_cone_structure]
  exact nonneg_pairing_probabilistic_independence_bounds_3 (S.G_satisfies_property hγ hj) (S.g_monotone_in_gamma_and_level hγ hγ le_rfl le_rfl hj) hE hu

variable {m : ℕ} {X Y : product_finite_type → ZMod (p ^ (m + 1))}

abbrev one_point_measure_def (γ : ℝ → ℝ≥0) (X Y : product_finite_type → ZMod (p ^ (m + 1))) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) → W.M.F :=
  def_a (S.G γ (m + 1) (m + 1)) (S.G γ (m + 1) m) X Y
abbrev select_good_mf (γ : ℝ → ℝ≥0) (X Y : product_finite_type → ZMod (p ^ (m + 1))) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) → W.M.F :=
  def_b (S.G γ (m + 1) (m + 1)) (S.G γ (m + 1) m) X Y
abbrev fiber_measure_def (γ : ℝ → ℝ≥0) (X Y : product_finite_type → ZMod (p ^ (m + 1))) (s : ZMod p) : W.M.F :=
  def_c (S.G γ (m + 1) (m + 1)) (S.G γ (m + 1) m) X Y s

variable (hE : uniform_random_variable (shifted_pair X Y))
include hE

omit [W.IsDense] in
private theorem linear_combination_hypothesis (c : ℕ) :
    uniform_random_variable (shifted_pair (fun ω => X ω + (c : ZMod (p ^ (m + 1))) * Y ω) Y) := by
  simpa using cone_pairing_decomposition.independence_add_right hE 1 c

omit [W.IsDense] in
theorem pairwise_indep_sum : uniform_random_variable (shifted_pair (fun ω => X ω + Y ω) Y) := by
  simpa using linear_combination_hypothesis hE 1

theorem additive_in_gamma_measure_interpolation_bounds_2 (hγ : approximation_transfer_3 p γ) (hγ' : approximation_transfer_3 p γ') (v) :
    one_point_measure_def S (γ + γ') X Y v = one_point_measure_def S γ X Y v ⊞₂ one_point_measure_def S γ' X Y v := by
  obtain ⟨prob_indep_bound_2, h_indep_19, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hE
  simp only [one_point_measure_def, def_a]
  rw [sg_sum_decomposition S hγ hγ' le_rfl m.le_succ (pairwise_indep_sum hE), S.g_additive_in_gamma hγ hγ' le_rfl prob_indep_bound_2,
    S.g_additive_in_gamma hγ hγ' le_rfl h_indep_19, interpolation_additive]

theorem additive_in_gamma_measure_interpolation_bounds_3 (hγ : approximation_transfer_3 p γ) (hγ' : approximation_transfer_3 p γ') (v) :
    select_good_mf S (γ + γ') X Y v = select_good_mf S γ X Y v ⊞₂ select_good_mf S γ' X Y v := by
  obtain ⟨-, h_indep_19, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hE
  simp only [select_good_mf, def_b]
  rw [sg_sum_decomposition S hγ hγ' le_rfl m.le_succ hE,
    S.g_additive_in_gamma hγ hγ' le_rfl (indep_pair_iff_probabilistic_independence_bounds_3.1 (pairwise_indep_sum hE)).1, S.g_additive_in_gamma hγ hγ' le_rfl h_indep_19, interpolation_additive]

omit [W.IsDense] in
theorem predicate_holds_for_both_constructions {P : W.M.F → Prop} (box : ∀ x y, P x → P y → P (x ⊞₂ y))
    (h : ∀ j ≤ m + 1, ∀ E, uniform_random_variable E → measurable_wrt E (shifted_pair X Y) → P (S.G γ (m + 1) j E)) (v) :
    P (one_point_measure_def S γ X Y v) ∧ P (select_good_mf S γ X Y v) := by
  obtain ⟨prob_indep_bound_2, h_indep_19, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hE
  have top := h (m + 1) le_rfl
  have low := h m m.le_succ Y h_indep_19 fun _ _ e => congrArg Prod.snd e
  have tX := top X prob_indep_bound_2 fun _ _ e => congrArg Prod.fst e
  have norm_via_algebra_map := top Y h_indep_19 fun _ _ e => congrArg Prod.snd e
  have tsum_power_series := top _ (indep_pair_iff_probabilistic_independence_bounds_3.1 (pairwise_indep_sum hE)).1 fun _ _ e => by
    simp only [shifted_pair, Prod.mk.injEq] at e
    simp only [e.1, e.2]
  exact ⟨interpolation_preserves_property_measure_interpolation_bounds tX (box _ _ tsum_power_series low) norm_via_algebra_map v, interpolation_preserves_property_measure_interpolation_bounds (box _ _ tX low) tsum_power_series norm_via_algebra_map v⟩

theorem both_constructions_satisfy (hγ : approximation_transfer_3 p γ) (v) :
    stabilizer_of_coloring (shifted_pair X Y) (one_point_measure_def S γ X Y v) ∧ stabilizer_of_coloring (shifted_pair X Y) (select_good_mf S γ X Y v) :=
  predicate_holds_for_both_constructions S hE (P := fun x => stabilizer_of_coloring (shifted_pair X Y) x) (fun _ _ hx hy => (fixed_set_of_cocycle_nonempty_closed _).1.box _ hx _ hy)
    (fun _ hj _ h_k_exists_2 f => ((S.G_satisfies_property hγ hj).eqv.span_implies h_k_exists_2).mono f) v

theorem both_constructions_nonneg (hγ : approximation_transfer_3 p γ) {u : W.M.F} (hu : exists_coloring_stabilizer_probabilistic_independence_bounds_3 u) (v) :
    0 ≤ inner_product_form u (one_point_measure_def S γ X Y v) ∧ 0 ≤ inner_product_form u (select_good_mf S γ X Y v) :=
  predicate_holds_for_both_constructions S hE (P := fun x => 0 ≤ inner_product_form u x)
    (fun _ _ hx hy => (halfspace_is_convex_cone_closed u).1.box _ hx _ hy)
    (fun _ hj _ h_k_exists_2 _ => nonneg_inner_product_sg S hγ hj h_k_exists_2 hu) v

theorem squared_bound_across_gamma_ordering (hγ : approximation_transfer_3 p γ) (hγ' : approximation_transfer_3 p γ') (le : γ ≤ γ') :
    norm_from_origin (complex_place_gaussian_factor p (three_point_finset p) (one_point_measure_def S γ X Y)) ^ 2 ≤
      inner_product_form (complex_place_gaussian_factor p (three_point_finset p) (one_point_measure_def S γ X Y)) (complex_place_gaussian_factor p (three_point_finset p) (one_point_measure_def S γ' X Y)) ∧
    norm_from_origin (complex_place_gaussian_factor p (three_point_finset p) (select_good_mf S γ X Y)) ^ 2 ≤
      inner_product_form (complex_place_gaussian_factor p (three_point_finset p) (select_good_mf S γ X Y)) (complex_place_gaussian_factor p (three_point_finset p) (select_good_mf S γ' X Y)) := by
  have hd := hγ'.comp_2 hγ.1.1
  have sum : γ + (γ' - γ) = γ' := funext fun μ => add_tsub_cancel_of_le (le μ)
  refine ⟨interpolation_cauchy_schwarz p (r := one_point_measure_def S (γ' - γ) X Y) (fun v _ => ?_) fun v _ s => ?_,
    interpolation_cauchy_schwarz p (r := select_good_mf S (γ' - γ) X Y) (fun v _ => ?_) fun v _ s => ?_⟩
  · rw [← additive_in_gamma_measure_interpolation_bounds_2 S hE hγ hd, sum]
  · rw [inner_symm_normed_cone_structure]
    exact (both_constructions_nonneg S hE hd ((interpolation_preserves_vanishing (fun v _ => (both_constructions_satisfy S hE hγ v).1) s).coloring_stabilizer_with_local_implies_exists_coloring_stabilizer hE.1) v).1
  · rw [← additive_in_gamma_measure_interpolation_bounds_3 S hE hγ hd, sum]
  · rw [inner_symm_normed_cone_structure]
    exact (both_constructions_nonneg S hE hd ((interpolation_preserves_vanishing (fun v _ => (both_constructions_satisfy S hE hγ v).2) s).coloring_stabilizer_with_local_implies_exists_coloring_stabilizer hE.1) v).2

private theorem expand_as_triple_sum (hγ : approximation_transfer_3 p γ) (s : ZMod p) :
    fiber_measure_def S γ X Y s = (S.G γ (m + 1) (m + 1) (fun ω => X ω + (s.val : ZMod (p ^ (m + 1))) * Y ω) ⊞₂
      S.G γ (m + 1) (m + 1) Y) ⊞₂
      (S.G γ (m + 1) (m + 1) (fun ω => X ω + (s.val : ZMod (p ^ (m + 1))) * Y ω) ⊞₂
        S.G γ (m + 1) m Y) := by
  have sh := S.gauss_lemma_divisibility_general (i := 0) hγ le_rfl le_rfl (by omega) (s.val : ZMod (p ^ (m + 1))) X Y hE
  rw [pow_zero, one_mul] at sh
  simp only [fiber_measure_def, def_c]
  rw [← sh]

theorem inner_product_formula_measure_interpolation_bounds (hγ : approximation_transfer_3 p γ) (hγ' : approximation_transfer_3 p γ') (s : ZMod p) :
    inner_product_form (fiber_measure_def S γ X Y s) (fiber_measure_def S γ' X Y s) = (8 * m + 5) * inner_product_module_map_teichmuller p γ γ' := by
  obtain ⟨pi_pow_mem_A, h_indep_19, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (linear_combination_hypothesis hE s.val)
  obtain ⟨ℒ, flat, mem, main_inequality_decay⟩ := embedding_extension_to_triple S (linear_combination_hypothesis hE s.val)
  have sc_growth_lower_bound : ∀ {x y z w}, x ∈ ℒ → y ∈ ℒ → z ∈ ℒ → w ∈ ℒ →
      inner_product_form (x ⊞₂ y) (z ⊞₂ w) = inner_product_form x z + inner_product_form x w + inner_product_form y z + inner_product_form y w := by
    intro x y z w hx hy hz hw
    rw [flat.add _ hz _ hw _ (flat.box _ hx _ hy), inner_symm_normed_cone_structure _ z, inner_symm_normed_cone_structure _ w,
      flat.add _ hx _ hy _ hz, flat.add _ hx _ hy _ hw, inner_symm_normed_cone_structure z, inner_symm_normed_cone_structure z, inner_symm_normed_cone_structure w, inner_symm_normed_cone_structure w]
    ring
  obtain ⟨upper_half_digit, reduction_maps_element_into_image⟩ := mem hγ le_rfl
  obtain ⟨-, int_matrix_to_complex_matrix⟩ := mem hγ m.le_succ
  obtain ⟨ma', mb'⟩ := mem hγ' le_rfl
  obtain ⟨-, mc'⟩ := mem hγ' m.le_succ
  rw [expand_as_triple_sum S hE hγ, expand_as_triple_sum S hE hγ', sc_growth_lower_bound (flat.box _ upper_half_digit _ reduction_maps_element_into_image) (flat.box _ upper_half_digit _ int_matrix_to_complex_matrix)
    (flat.box _ ma' _ mb') (flat.box _ ma' _ mc'), sc_growth_lower_bound upper_half_digit reduction_maps_element_into_image ma' mb', sc_growth_lower_bound upper_half_digit reduction_maps_element_into_image ma' mc',
    sc_growth_lower_bound upper_half_digit int_matrix_to_complex_matrix ma' mb', sc_growth_lower_bound upper_half_digit int_matrix_to_complex_matrix ma' mc', inner_symm_normed_cone_structure (S.G γ _ _ Y), inner_symm_normed_cone_structure (S.G γ _ m Y),
    main_inequality_decay hγ hγ' le_rfl le_rfl, main_inequality_decay hγ hγ' le_rfl m.le_succ, main_inequality_decay hγ' hγ le_rfl le_rfl,
    main_inequality_decay hγ' hγ le_rfl m.le_succ]
  have g := fun {j j' E} hj hj' (h_k_exists_2 : uniform_random_variable E) => S.gram γ γ' (m + 1) j j' E hγ hγ' hj hj' h_k_exists_2
  simp only [zeta_measure_structure.G, g le_rfl le_rfl pi_pow_mem_A, g le_rfl le_rfl h_indep_19, g le_rfl m.le_succ h_indep_19,
    g m.le_succ le_rfl h_indep_19, g m.le_succ m.le_succ h_indep_19, min_self, min_eq_right m.le_succ,
    min_eq_left m.le_succ]
  push_cast
  ring

theorem norm_squared_measure_interpolation_bounds (hγ : approximation_transfer_3 p γ) (s : ZMod p) : norm_from_origin (fiber_measure_def S γ X Y s) ^ 2 = (8 * m + 5) * inner_product_module_map_teichmuller p γ γ := by
  rw [← norm_sq_eq_sq_norm, inner_product_formula_measure_interpolation_bounds S hE hγ hγ s]

theorem distance_squared (hγ : approximation_transfer_3 p γ) (hγ' : approximation_transfer_3 p γ') (s : ZMod p) :
    dist (fiber_measure_def S γ X Y s) (fiber_measure_def S γ' X Y s) ^ 2 = (8 * m + 5) * l2_distance_squared p γ γ' := by
  have e := inner_product_formula_measure_interpolation_bounds S hE hγ hγ' s
  have n1 := norm_squared_measure_interpolation_bounds S hE hγ s
  have composite_ceil := norm_squared_measure_interpolation_bounds S hE hγ' s
  rw [inner_product_form] at e
  rw [distance_identity_module_map_teichmuller hγ.1 hγ'.1]
  linarith

theorem additive_in_gamma_measure_interpolation_bounds_4 (hγ : approximation_transfer_3 p γ) (hγ' : approximation_transfer_3 p γ') (s : ZMod p) :
    fiber_measure_def S (γ + γ') X Y s = fiber_measure_def S γ X Y s ⊞₂ fiber_measure_def S γ' X Y s := by
  obtain ⟨pi_pow_mem_A, h_indep_19, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (linear_combination_hypothesis hE s.val)
  obtain ⟨ℒ, flat, mem, -⟩ := embedding_extension_to_triple S (linear_combination_hypothesis hE s.val)
  obtain ⟨upper_half_digit, reduction_maps_element_into_image⟩ := mem hγ le_rfl
  obtain ⟨-, int_matrix_to_complex_matrix⟩ := mem hγ m.le_succ
  obtain ⟨ma', mb'⟩ := mem hγ' le_rfl
  obtain ⟨-, mc'⟩ := mem hγ' m.le_succ
  rw [expand_as_triple_sum S hE (hγ.add hγ'), expand_as_triple_sum S hE hγ, expand_as_triple_sum S hE hγ', S.g_additive_in_gamma hγ hγ' le_rfl pi_pow_mem_A,
    S.g_additive_in_gamma hγ hγ' le_rfl h_indep_19, S.g_additive_in_gamma (n := m + 1) hγ hγ' m.le_succ h_indep_19,
    commutative_pair_swap flat upper_half_digit ma' reduction_maps_element_into_image mb', commutative_pair_swap flat upper_half_digit ma' int_matrix_to_complex_matrix mc']
  exact commutative_pair_swap flat (flat.box _ upper_half_digit _ reduction_maps_element_into_image) (flat.box _ ma' _ mb') (flat.box _ upper_half_digit _ int_matrix_to_complex_matrix)
    (flat.box _ ma' _ mc')

theorem subadditivity_of_over {ι : Type} {t : Finset ι} {f : ι → ℝ → ℝ≥0} (hf : ∀ i ∈ t, approximation_transfer_3 p (f i))
    (s : ZMod p) (u : W.M.F) :
    ∑ i ∈ t, inner_product_form u (fiber_measure_def S (f i) X Y s) ≤ inner_product_form u (fiber_measure_def S (∑ i ∈ t, f i) X Y s) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have := norm_squared_measure_interpolation_bounds S hE approximation_transfer_3.zero_2 s
    rw [measure_zero_of_zero_argument, mul_zero, sq_eq_zero_iff, norm_from_origin, dist_eq_zero] at this
    simp [this, inner_product_form, norm_from_origin]
  | insert a t ha ih =>
    rw [Finset.forall_mem_insert] at hf
    rw [Finset.sum_insert ha, Finset.sum_insert ha, additive_in_gamma_measure_interpolation_bounds_4 S hE hf.1 (approximation_transfer_3.marginalize hf.2)]
    linarith [ih hf.2, additive_pairing u (fiber_measure_def S (f a) X Y s) (fiber_measure_def S (∑ i ∈ t, f i) X Y s)]

end entropy_decomposition_determinant.module_map_teichmuller.norm_interpolation_bounds
