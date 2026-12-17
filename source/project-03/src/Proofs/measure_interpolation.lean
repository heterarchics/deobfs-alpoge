module
public import Proofs.module_map_teichmuller
public import Proofs.gauss_lemma_divisibility
public import Proofs.midpoint_norm_estimates

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.norm_interpolation_bounds
open normed_smul_metric_space probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime]

section section_name_19
variable {γ γ' : ℝ → ℝ≥0} {η l : ℝ}

theorem symmetric_measure_interpolation_bounds (γ γ' : ℝ → ℝ≥0) : inner_product_module_map_teichmuller p γ γ' = inner_product_module_map_teichmuller p γ' γ := by simp only [inner_product_module_map_teichmuller, mul_comm]
theorem zero_right_arg (γ : ℝ → ℝ≥0) : inner_product_module_map_teichmuller p γ 0 = 0 := by simp [inner_product_module_map_teichmuller]
theorem measure_summable_additivity {ι : Type} {s : Finset ι} {f : ι → ℝ → ℝ≥0} (hγ : approximation_transfer_3 p γ) (hf : ∀ i ∈ s, approximation_transfer_3 p (f i)) :
    inner_product_module_map_teichmuller p γ (∑ i ∈ s, f i) = ∑ i ∈ s, inner_product_module_map_teichmuller p γ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_right_arg]
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, approximation_transfer_3 p (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, inner_product_add_right (hf a (Finset.mem_insert_self a s)).1 (approximation_transfer_3.finsum_x hs).1 hγ.1,
      ih hs]

abbrev pairing_map (η l : ℝ) : ℝ → ℝ≥0 := (lo η l).toNNReal • interval_indicator_probabilistic_independence_bounds_2 η l

omit [Fact p.Prime] in
theorem lo_lower_bound (h : probabilistic_independence_bounds.sieve_parameter_conditions p η l) : l / 2 ≤ lo η l := by
  rw [lo]
  nlinarith [h.eta_lt_quarter, h.q_times_H1_times_exp_le_H1_pi]
theorem measure_self_product_formula (h : probabilistic_independence_bounds.sieve_parameter_conditions p η l) : inner_product_module_map_teichmuller p (pairing_map η l) (pairing_map η l) = lo η l ^ 2 * eval_option_pl_u η := by
  have extend_char_hom_integral : 0 ≤ lo η l := by linarith [lo_lower_bound h, h.q_times_H1_times_exp_le_H1_pi]
  rw [← h.first_three_moments.1, ← MeasureTheory.integral_const_mul, inner_product_module_map_teichmuller]
  refine congrArg _ (funext fun μ => ?_)
  by_cases hμ : μ ∈ shift_join η l <;> simp [interval_indicator_probabilistic_independence_bounds_2, hμ, extend_char_hom_integral, pow_two]
theorem measure_disjoint_zero {l' : ℝ} (h : hi_embedding η l ≤ lo η l') : inner_product_module_map_teichmuller p (pairing_map η l) (pairing_map η l') = 0 := by
  refine MeasureTheory.integral_eq_zero_of_ae (.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ shift_join η l
  · simp [interval_indicator_probabilistic_independence_bounds_2, show μ ∉ shift_join η l' from fun h' => (h'.1.trans hμ.2).not_ge h]
  · simp [interval_indicator_probabilistic_independence_bounds_2, hμ]
theorem measure_sum_self_product {Λ : Finset ℝ} (h : cone_pairing_decomposition.valid_partition_condition_cone_pairing_decomposition p η Λ) (hI : ∀ l ∈ Λ, shift_join η l ⊆ support_interval p) :
    inner_product_module_map_teichmuller p (∑ l ∈ Λ, pairing_map η l) (∑ l ∈ Λ, pairing_map η l) = ∑ l ∈ Λ, inner_product_module_map_teichmuller p (pairing_map η l) (pairing_map η l) := by
  have pf : ∀ l ∈ Λ, approximation_transfer_3 p (pairing_map η l) := fun l hl => (integrable_charfunc (hI l hl)).smul _
  rw [measure_summable_additivity (approximation_transfer_3.finsum_x pf) pf]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [symmetric_measure_interpolation_bounds, measure_summable_additivity (pf l hl) pf]
  refine Finset.sum_eq_single_of_mem l hl fun l' hl' ne => ?_
  rcases ne.lt_or_gt with lt | lt
  · rw [symmetric_measure_interpolation_bounds, measure_disjoint_zero (h.disjoint_spans_preserved l' hl' l hl lt)]
  · exact measure_disjoint_zero (h.disjoint_spans_preserved l hl l' hl' lt)
theorem scaled_indicator_bound {U : Set ℝ} (h : shift_join η l ⊆ U) : pairing_map η l ≤ indicator_nnreal_module_map_teichmuller U := fun μ => by
  by_cases hμ : μ ∈ shift_join η l
  · simpa [interval_indicator_probabilistic_independence_bounds_2, indicator_nnreal_module_map_teichmuller, hμ, h hμ] using Real.toNNReal_le_toNNReal hμ.1.le
  · simp [interval_indicator_probabilistic_independence_bounds_2, hμ]
theorem measure_lower_bound_with_sqrt (h : probabilistic_independence_bounds.sieve_parameter_conditions p η l) {t : ℝ} (ht : 0 < t) (height_eq_one_when_in_ring : t ≤ 1) (hη : η ≤ t ^ 2) :
    √(2 * (η * l) ^ 2 * eval_option_pl_u η) ≤ 4 * t * inner_product_module_map_teichmuller p (pairing_map η l) (pairing_map η l) ∧
      2 * (η * l) ^ 2 * eval_option_pl_u η ≤ 8 * t * inner_product_module_map_teichmuller p (pairing_map η l) (pairing_map η l) := by
  have eta_pos := h.eta_pos
  have functional_existence_from_conditions : 0 ≤ eval_option_pl_u η := by linarith [h.le_eta.1]
  have pair_of_fin2 := lo_lower_bound h
  have one : 1 ≤ lo η l ^ 2 := one_le_pow₀ (by linarith [h.q_times_H1_times_exp_le_H1_pi])
  have sq : l ^ 2 ≤ 4 * lo η l ^ 2 := by nlinarith [h.q_times_H1_times_exp_le_H1_pi]
  rw [measure_self_product_formula h]
  have low : η / 2 ≤ lo η l ^ 2 * eval_option_pl_u η := h.le_eta.1.trans (le_mul_of_one_le_left functional_existence_from_conditions one)
  have err : 2 * (η * l) ^ 2 * eval_option_pl_u η ≤ 8 * η ^ 2 * (lo η l ^ 2 * eval_option_pl_u η) := by
    nlinarith [mul_le_mul_of_nonneg_left sq (mul_nonneg (sq_nonneg η) functional_existence_from_conditions)]
  generalize lo η l ^ 2 * eval_option_pl_u η = P at low err
  have P0 : 0 ≤ P := by linarith
  have h_eta_le_t : η ≤ t := hη.trans (by nlinarith)
  refine ⟨Real.sqrt_le_iff.2 ⟨by positivity, err.trans ?_⟩, err.trans (mul_le_mul_of_nonneg_right ?_ P0)⟩
  · have : η ^ 2 ≤ t ^ 2 * (2 * P) := by rw [pow_two η]; exact mul_le_mul hη (by linarith) eta_pos.le (sq_nonneg t)
    nlinarith [mul_le_mul_of_nonneg_right this P0]
  · nlinarith [h.eta_lt_quarter]
end section_name_19

variable {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W} [W.IsDense] (S : zeta_function_structure D) {γ γ' : ℝ → ℝ≥0} {n : ℕ}

theorem basis_change_preserves_F {A B : product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable (computable_pair_computable_function_closure_5_2 A B)) : ∃ ℒ : Set W.M.F, convex_hull_like_set ℒ ∧
    (∀ {γ j}, approximation_transfer_3 p γ → j ≤ n → S.G γ n j A ∈ ℒ ∧ S.G γ n j B ∈ ℒ) ∧
    ∀ {γ γ' j j'}, approximation_transfer_3 p γ → approximation_transfer_3 p γ' → j ≤ n → j' ≤ n → inner_product_form (S.G γ n j A) (S.G γ' n j' B) = 0 := by
  have two : uniform_random_variable fun ω α => ![A, B] α ω := by
    convert hE.comp (equiv_preserves_independence_probabilistic_independence_bounds (finTwoArrowEquiv _).symm) using 3 with ω α
    fin_cases α <;> rfl
  obtain ⟨ℒ, flat, mem, -, greedy_orthogonal_outside⟩ := S.cone_separation_existence two
  have gen : ∀ {γ j} (E : product_finite_type → ZMod (p ^ n)), approximation_transfer_3 p γ → j ≤ n → Cone (S.coeff_invert_map n E) (S.G γ n j E) :=
    fun E hγ hj => .gen (.inl ⟨_, _, hγ, hj, rfl⟩)
  exact ⟨ℒ, flat, fun hγ hj => ⟨mem 0 _ (gen A hγ hj), mem 1 _ (gen B hγ hj)⟩,
    fun hγ hγ' hj hj' => greedy_orthogonal_outside 0 1 _ _ Fin.zero_ne_one (gen A hγ hj) (gen B hγ' hj')⟩

theorem sg_additive_decomposition (hγ : approximation_transfer_3 p γ) (hγ' : approximation_transfer_3 p γ') {j j' : ℕ} (hj : j ≤ n) (hj' : j' ≤ n) {A B : product_finite_type → ZMod (p ^ n)}
    (hE : uniform_random_variable (computable_pair_computable_function_closure_5_2 A B)) : S.G (γ + γ') n j A ⊞₂ S.G (γ + γ') n j' B =
      (S.G γ n j A ⊞₂ S.G γ n j' B) ⊞₂ (S.G γ' n j A ⊞₂ S.G γ' n j' B) := by
  obtain ⟨ℒ, flat, mem, -⟩ := basis_change_preserves_F S hE
  obtain ⟨hA, hB, -⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hE
  rw [S.g_additive hγ hγ' hj hA, S.g_additive hγ hγ' hj' hB,
    flat.add_add_comm_cone (mem hγ hj).1 (mem hγ' hj).1 (mem hγ hj').2 (mem hγ' hj').2]

theorem sg_nonnegativity (hγ : approximation_transfer_3 p γ) {j : ℕ} (hj : j ≤ n) {E : product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable E) {u : W.M.F}
    (hu : exists_coloring_stabilizer_probabilistic_independence_bounds_2 u) : 0 ≤ inner_product_form u (S.G γ n j E) :=
  (nonneg_pairing_probabilistic_independence_bounds_2 (S.S_G_is hγ hj) (S.g_monotone_in_gamma hγ hγ le_rfl le_rfl hj) hE hu).trans_eq (dist_symm_normed_cone_structure _ _)

variable {m : ℕ} {X Y : product_finite_type → ZMod (p ^ (m + 1))}

abbrev one_point_measure_def (γ : ℝ → ℝ≥0) (X Y : product_finite_type → ZMod (p ^ (m + 1))) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) → W.M.F :=
  def_a (S.G γ (m + 1) (m + 1)) (S.G γ (m + 1) m) X Y
abbrev choose_good_lift (γ : ℝ → ℝ≥0) (X Y : product_finite_type → ZMod (p ^ (m + 1))) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) → W.M.F :=
  def_b (S.G γ (m + 1) (m + 1)) (S.G γ (m + 1) m) X Y
abbrev fiber_measure_def (γ : ℝ → ℝ≥0) (X Y : product_finite_type → ZMod (p ^ (m + 1))) (s : ZMod p) : W.M.F :=
  def_c (S.G γ (m + 1) (m + 1)) (S.G γ (m + 1) m) X Y s

variable (hE : uniform_random_variable (computable_pair_computable_function_closure_5_2 X Y))
include hE

omit [W.IsDense] in
theorem pointwise_sum_is_sum_free : uniform_random_variable (computable_pair_computable_function_closure_5_2 (fun ω => X ω + Y ω) Y) := by simpa only [one_mul] using cone_pairing_decomposition.independent_add_multiple hE 1

theorem one_point_measure_additivity (hγ : approximation_transfer_3 p γ) (hγ' : approximation_transfer_3 p γ') (v) : one_point_measure_def S (γ + γ') X Y v = one_point_measure_def S γ X Y v ⊞₂ one_point_measure_def S γ' X Y v := by
  obtain ⟨hX, hY, -⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hE
  simp only [one_point_measure_def, def_a]
  rw [← triple_map_additive, sg_additive_decomposition S hγ hγ' le_rfl m.le_succ (pointwise_sum_is_sum_free hE), S.g_additive hγ hγ' le_rfl hX,
    S.g_additive hγ hγ' le_rfl hY]
theorem additive_sum_decomposition (hγ : approximation_transfer_3 p γ) (hγ' : approximation_transfer_3 p γ') (v) : choose_good_lift S (γ + γ') X Y v = choose_good_lift S γ X Y v ⊞₂ choose_good_lift S γ' X Y v := by
  obtain ⟨hS, hY, -⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 (pointwise_sum_is_sum_free hE)
  simp only [choose_good_lift, def_b]
  rw [← triple_map_additive, sg_additive_decomposition S hγ hγ' le_rfl m.le_succ hE, S.g_additive hγ hγ' le_rfl hS, S.g_additive hγ hγ' le_rfl hY]

omit [W.IsDense] in
theorem closure_under_box_sum {P : W.M.F → Prop} (box : ∀ x y, P x → P y → P (x ⊞₂ y))
    (h : ∀ j ≤ m + 1, ∀ E, uniform_random_variable E → measurable_wrt E (computable_pair_computable_function_closure_5_2 X Y) → P (S.G γ (m + 1) j E)) (v) :
    P (one_point_measure_def S γ X Y v) ∧ P (choose_good_lift S γ X Y v) := by
  obtain ⟨hX, hY, -⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hE
  have x := h _ le_rfl X hX fun _ _ e => congrArg Prod.fst e
  have y := fun j hj => h j hj Y hY fun _ _ e => congrArg Prod.snd e
  have s := h _ le_rfl _ (indep_pair_iff_probabilistic_independence_bounds_2.1 (pointwise_sum_is_sum_free hE)).1 fun _ _ e =>
    congrArg (fun a : ZMod (p ^ (m + 1)) × ZMod (p ^ (m + 1)) => a.1 + a.2) e
  exact ⟨triple_map_preserves_property_measure_interpolation_bounds x (box _ _ s (y _ m.le_succ)) (y _ le_rfl) v, triple_map_preserves_property_measure_interpolation_bounds (box _ _ x (y _ m.le_succ)) s (y _ le_rfl) v⟩

theorem membership_preserved_measure_interpolation_bounds (hγ : approximation_transfer_3 p γ) (v) : stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 X Y) (one_point_measure_def S γ X Y v) ∧ stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 X Y) (choose_good_lift S γ X Y v) :=
  closure_under_box_sum S hE (fun x y hx hy => (config_range_nonempty_closed _).1.box x hx y hy)
    (fun _ hj _ h_k_exists_2 fn => ((S.S_G_is hγ hj).eqv.holds_operator_norm_indicator_properties h_k_exists_2).mono fn) v
theorem nonnegativity_of_pairing_measure_interpolation_bounds (hγ : approximation_transfer_3 p γ) {u : W.M.F} (hu : exists_coloring_stabilizer_probabilistic_independence_bounds_2 u) (v) :
    0 ≤ inner_product_form u (one_point_measure_def S γ X Y v) ∧ 0 ≤ inner_product_form u (choose_good_lift S γ X Y v) :=
  closure_under_box_sum S hE (P := fun x => 0 ≤ inner_product_form u x) (fun x y hx hy => (add_nonneg hx hy).trans (inner_add_le_right u x y))
    (fun _ hj _ h_k_exists_2 _ => sg_nonnegativity S hγ hj h_k_exists_2 hu) v

theorem monotone_norm_bound (hγ : approximation_transfer_3 p γ) (hγ' : approximation_transfer_3 p γ') (le : γ ≤ γ') :
    norm_from_origin (limit_under_at_top_construction p (three_point_finset p) (one_point_measure_def S γ X Y)) ^ 2 ≤ inner_product_form (limit_under_at_top_construction p (three_point_finset p) (one_point_measure_def S γ X Y)) (limit_under_at_top_construction p (three_point_finset p) (one_point_measure_def S γ' X Y)) ∧
    norm_from_origin (limit_under_at_top_construction p (three_point_finset p) (choose_good_lift S γ X Y)) ^ 2 ≤ inner_product_form (limit_under_at_top_construction p (three_point_finset p) (choose_good_lift S γ X Y)) (limit_under_at_top_construction p (three_point_finset p) (choose_good_lift S γ' X Y)) := by
  have lower_step_map : approximation_transfer_3 p (γ' - γ) := hγ'.sub_2 hγ.1.1
  have split : γ' = γ + (γ' - γ) := funext fun μ => (add_tsub_cancel_of_le (le μ)).symm
  constructor
  · refine barycenter_perturbation_inequality p (r := one_point_measure_def S (γ' - γ) X Y) (fun v _ => ?_) fun v _ s => ?_
    · rw [← one_point_measure_additivity S hE hγ lower_step_map, ← split]
    · exact ((nonnegativity_of_pairing_measure_interpolation_bounds S hE lower_step_map ((sato_tate_preserves_valuation (fun v _ => (membership_preserved_measure_interpolation_bounds S hE hγ v).1) s).satisfies_loc_implies_periodic hE.1) v).1).trans_eq
        (dist_symm_normed_cone_structure _ _)
  · refine barycenter_perturbation_inequality p (r := choose_good_lift S (γ' - γ) X Y) (fun v _ => ?_) fun v _ s => ?_
    · rw [← additive_sum_decomposition S hE hγ lower_step_map, ← split]
    · exact ((nonnegativity_of_pairing_measure_interpolation_bounds S hE lower_step_map ((sato_tate_preserves_valuation (fun v _ => (membership_preserved_measure_interpolation_bounds S hE hγ v).2) s).satisfies_loc_implies_periodic hE.1) v).2).trans_eq
        (dist_symm_normed_cone_structure _ _)

theorem pairing_formula_measure_interpolation_bounds (hγ : approximation_transfer_3 p γ) (hγ' : approximation_transfer_3 p γ') (s : ZMod p) :
    inner_product_form (fiber_measure_def S γ X Y s) (fiber_measure_def S γ' X Y s) = (8 * m + 5) * inner_product_module_map_teichmuller p γ γ' := by
  have h_k_exists_2 := cone_pairing_decomposition.independent_add_multiple hE (s.val : ZMod (p ^ (m + 1)))
  have frame : ∀ {γ}, approximation_transfer_3 p γ → S.G γ (m + 1) (m + 1) X ⊞₂ S.G γ (m + 1) (m + 1) Y =
      S.G γ (m + 1) (m + 1) (fun ω => X ω + (s.val : ZMod (p ^ (m + 1))) * Y ω) ⊞₂ S.G γ (m + 1) (m + 1) Y :=
    fun hγ => by simpa only [pow_zero, one_mul] using (S.gauss_lemma_power_times_chi (i := 0) hγ le_rfl le_rfl le_rfl s.val X Y hE).symm
  obtain ⟨ℒ, flat, mem, greedy_orthogonal_outside⟩ := basis_change_preserves_F S h_k_exists_2
  obtain ⟨hA, hY, -⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 h_k_exists_2
  simp only [fiber_measure_def, def_c]
  rw [frame hγ, frame hγ']
  generalize (fun ω => X ω + (s.val : ZMod (p ^ (m + 1))) * Y ω) = A at *
  have right : ∀ {z}, z ∈ ℒ → ∀ {γ}, approximation_transfer_3 p γ → inner_product_form z ((S.G γ (m + 1) (m + 1) A ⊞₂ S.G γ (m + 1) (m + 1) Y) ⊞₂
      (S.G γ (m + 1) (m + 1) A ⊞₂ S.G γ (m + 1) m Y)) = 2 * inner_product_form z (S.G γ (m + 1) (m + 1) A) +
        inner_product_form z (S.G γ (m + 1) (m + 1) Y) + inner_product_form z (S.G γ (m + 1) m Y) := fun hz _ hγ => by
    obtain ⟨a, b⟩ := mem hγ le_rfl
    have c := (mem hγ m.le_succ).2
    rw [flat.add _ (flat.box _ a _ b) _ (flat.box _ a _ c) _ hz, flat.add _ a _ b _ hz, flat.add _ a _ c _ hz]
    ring
  obtain ⟨a, b⟩ := mem hγ le_rfl
  have c := (mem hγ m.le_succ).2
  rw [right (flat.box _ (flat.box _ a _ b) _ (flat.box _ a _ c)) hγ', dist_symm_normed_cone_structure _ (S.G γ' _ _ A),
    dist_symm_normed_cone_structure _ (S.G γ' _ (m + 1) Y), dist_symm_normed_cone_structure _ (S.G γ' _ m Y), right (mem hγ' le_rfl).1 hγ, right (mem hγ' le_rfl).2 hγ,
    right (mem hγ' m.le_succ).2 hγ, greedy_orthogonal_outside hγ' hγ le_rfl le_rfl, greedy_orthogonal_outside hγ' hγ le_rfl m.le_succ,
    dist_symm_normed_cone_structure (S.G γ' _ (m + 1) Y) (S.G γ _ _ A), dist_symm_normed_cone_structure (S.G γ' _ m Y) (S.G γ _ _ A), greedy_orthogonal_outside hγ hγ' le_rfl le_rfl,
    greedy_orthogonal_outside hγ hγ' le_rfl m.le_succ, S.gram _ _ _ _ _ _ hγ' hγ le_rfl le_rfl hA,
    S.gram _ _ _ _ _ _ hγ' hγ le_rfl le_rfl hY, S.gram _ _ _ _ _ _ hγ' hγ le_rfl m.le_succ hY,
    S.gram _ _ _ _ _ _ hγ' hγ m.le_succ le_rfl hY, S.gram _ _ _ _ _ _ hγ' hγ m.le_succ m.le_succ hY,
    min_self, min_self, min_eq_right m.le_succ, min_eq_left m.le_succ, symmetric_measure_interpolation_bounds γ' γ]
  push_cast
  ring

theorem self_pairing_formula (hγ : approximation_transfer_3 p γ) (s : ZMod p) : norm_from_origin (fiber_measure_def S γ X Y s) ^ 2 = (8 * m + 5) * inner_product_module_map_teichmuller p γ γ := by
  rw [← dist_self_eq_norm_sq, pairing_formula_measure_interpolation_bounds S hE hγ hγ]
theorem distance_squared_formula_measure_interpolation_bounds (hγ : approximation_transfer_3 p γ) (hγ' : approximation_transfer_3 p γ') (s : ZMod p) :
    dist (fiber_measure_def S γ X Y s) (fiber_measure_def S γ' X Y s) ^ 2 = (8 * m + 5) * l2_distance_squared p γ γ' := by
  rw [dist_sq_formula_geodesic_square_embedding, self_pairing_formula S hE hγ, self_pairing_formula S hE hγ', pairing_formula_measure_interpolation_bounds S hE hγ hγ', l2_distance_expansion hγ.1 hγ'.1]
  ring
theorem additive_measure_interpolation_bounds (hγ : approximation_transfer_3 p γ) (hγ' : approximation_transfer_3 p γ') (s : ZMod p) :
    fiber_measure_def S (γ + γ') X Y s = fiber_measure_def S γ X Y s ⊞₂ fiber_measure_def S γ' X Y s := by
  have sum := hγ.add hγ'
  have norm : norm_from_origin (fiber_measure_def S γ X Y s ⊞₂ fiber_measure_def S γ' X Y s) ^ 2 = (8 * m + 5) * inner_product_module_map_teichmuller p (γ + γ') (γ + γ') := by
    rw [norm_add_sq_x, self_pairing_formula S hE hγ, self_pairing_formula S hE hγ', pairing_formula_measure_interpolation_bounds S hE hγ hγ', inner_product_add_right hγ.1 hγ'.1 sum.1,
      symmetric_measure_interpolation_bounds (γ + γ') γ, symmetric_measure_interpolation_bounds (γ + γ') γ', inner_product_add_right hγ.1 hγ'.1 hγ.1, inner_product_add_right hγ.1 hγ'.1 hγ'.1, symmetric_measure_interpolation_bounds γ' γ]
    ring
  refine midpoint_eq_of_diam_bound ((sq_le_sq₀ (norm_nonneg_normed_cone_structure_2 _) (norm_nonneg_normed_cone_structure_2 _)).1 ?_) ?_
  · rw [norm, self_pairing_formula S hE sum]
  · rw [norm, pairing_formula_measure_interpolation_bounds S hE sum hγ, pairing_formula_measure_interpolation_bounds S hE sum hγ', inner_product_add_right hγ.1 hγ'.1 sum.1, mul_add]
theorem subadditivity_of_pairing {ι : Type} {t : Finset ι} {f : ι → ℝ → ℝ≥0} (hf : ∀ i ∈ t, approximation_transfer_3 p (f i)) (s : ZMod p) (u : W.M.F) :
    ∑ i ∈ t, inner_product_form u (fiber_measure_def S (f i) X Y s) ≤ inner_product_form u (fiber_measure_def S (∑ i ∈ t, f i) X Y s) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have zero := self_pairing_formula S hE approximation_transfer_3.zero_2 s
    rw [zero_right_arg, mul_zero, pow_eq_zero_iff two_ne_zero, norm_eq_zero_iff_normed_cone_structure] at zero
    rw [Finset.sum_empty, Finset.sum_empty, zero, inner_zero_left_normed_cone_structure_2]
  | insert a t ha ih =>
    have ht : ∀ i ∈ t, approximation_transfer_3 p (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, additive_measure_interpolation_bounds S hE (hf a (Finset.mem_insert_self a t)) (approximation_transfer_3.finsum_x ht)]
    exact (add_le_add le_rfl (ih ht)).trans (inner_add_le_right ..)

end entropy_decomposition_determinant.module_map_teichmuller.norm_interpolation_bounds
