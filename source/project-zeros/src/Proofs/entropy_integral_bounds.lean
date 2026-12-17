module

public import Proofs.nonzero_eval_fiberwise

@[expose] public section

set_option linter.unusedSectionVars false

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.setoid_quotient_action
open Flat (eval_subst_valuation)
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)]
  {T : (∀ v, X v) → ℚ}
  {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

private def antitone_on_interval (T : (∀ v, X v) → ℚ) (ξ : E → ℝ) (s : ℝ) : ℝ :=
  ⨆ e, if s ≤ ξ e then log_fiber_cardinality T (.inr e) else 0

theorem weight_nonneg_entropy_determinant_bounds (T : (∀ v, X v) → ℚ) (v : Bool ⊕ E) : 0 ≤ log_fiber_cardinality T v :=
  Real.log_natCast_nonneg _

private theorem sup_threshold_nonneg (s : ℝ) : 0 ≤ antitone_on_interval T ξ s :=
  Real.iSup_nonneg fun _ => ite_nonneg (weight_nonneg_entropy_determinant_bounds _ _) le_rfl

private theorem sup_threshold_antitone : Antitone (antitone_on_interval T ξ) := fun s s' h =>
  ciSup_mono (Set.finite_range _).bddAbove fun e => by
    split_ifs with h1 h2
    exacts [le_rfl, absurd (h.trans h1) h2, weight_nonneg_entropy_determinant_bounds _ _, le_rfl]

private theorem sup_threshold_lower_bound {s : ℝ} {e : E} (h : s ≤ ξ e) : log_fiber_cardinality T (.inr e) ≤ antitone_on_interval T ξ s :=
  le_ciSup_of_le (Set.finite_range _).bddAbove e (if_pos h).ge

private theorem interval_integrable_of_f (a b : ℝ) : IntervalIntegrable (antitone_on_interval T ξ) MeasureTheory.volume a b :=
  sup_threshold_antitone.intervalIntegrable

private theorem integral_split_lower_bound {m : ℝ} {e : E} (h : m ≤ ξ e) :
    (∫ s in (0 : ℝ)..m, antitone_on_interval T ξ s) + (ξ e - m) * log_fiber_cardinality T (.inr e) ≤
      ∫ s in (0 : ℝ)..ξ e, antitone_on_interval T ξ s := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (interval_integrable_of_f 0 m) (interval_integrable_of_f m (ξ e))]
  gcongr
  simpa using intervalIntegral.integral_mono_on h intervalIntegrable_const (interval_integrable_of_f m _)
    fun s hs => sup_threshold_lower_bound (T := T) hs.2

private theorem half_integral_upper_bound (hξ : ∀ e, ξ e ≤ Y) {m : ℝ} (h0 : 0 ≤ m) (hm : m ≤ Y) :
    (∫ s in (0 : ℝ)..m, antitone_on_interval T ξ s) / 2 ≤ integrated_entropy_bound T ξ := by
  have hY : ∫ s in Set.Ioi (0 : ℝ), antitone_on_interval T ξ s = ∫ s in (0 : ℝ)..Y, antitone_on_interval T ξ s := by
    rw [intervalIntegral.integral_of_le (h0.trans hm)]
    refine MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      Set.Ioc_subset_Ioi_self fun s hs => ?_
    have hs' : Y < s := lt_of_not_ge fun h => hs.2 ⟨hs.1, h⟩
    exact (congrArg iSup (funext fun e => if_neg (not_le.2 ((hξ e).trans_lt hs')))).trans
      Real.iSup_const_zero
  show _ ≤ (∫ s in Set.Ioi (0 : ℝ), antitone_on_interval T ξ s) / 2
  rw [hY, ← intervalIntegral.integral_add_adjacent_intervals (interval_integrable_of_f 0 m) (interval_integrable_of_f m Y)]
  linarith [intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hm fun s _ =>
    sup_threshold_nonneg (T := T) (ξ := ξ) s]

theorem perimeter_formula {L : ℝ} (hL : 0 ≤ L) (m : ℝ) :
    eval_subst_valuation ![0, !₂[0, L], !₂[m, 0]] = (L + |m| + √(L ^ 2 + m ^ 2)) / 2 := by
  rw [triangle_x]
  simp [EuclideanSpace.dist_eq, EuclideanSpace.norm_eq, Real.sqrt_sq hL, Real.sqrt_sq_eq_abs,
    add_comm]
  ring

private theorem point_in_convex_hull_setoid_quotient_action_3 {L m m' : ℝ} (h0 : 0 ≤ m) (h : m ≤ m') :
    (!₂[m, 0] : euclidean_plane) ∈ convexHull ℝ (Set.range ![0, !₂[0, L], (!₂[m', 0] : euclidean_plane)]) := by
  convert (convex_convexHull ℝ _).smul_mem_of_zero_mem
    (subset_convexHull ℝ (Set.range ![0, !₂[0, L], (!₂[m', 0] : euclidean_plane)]) ⟨0, rfl⟩)
    (subset_convexHull ℝ _ ⟨2, rfl⟩) (t := m / m')
    ⟨div_nonneg h0 (h0.trans h), div_le_one_of_le₀ h (h0.trans h)⟩ using 1
  ext i; fin_cases i <;>
    simp [div_mul_cancel_of_imp fun h' : m' = 0 => le_antisymm (h.trans h'.le) h0]

private def filtered_setoid_on_bool_or_E (T : (∀ v, X v) → ℚ) (D : Finset E) : Bool ⊕ E → Setoid (nonzero_eval_subtype T)
  | .inl false => half_sum_def T (.inl false)
  | .inl true => ⊥
  | .inr e => if e ∈ D then half_sum_def T (.inr e) else ⊤

private theorem base_case_cost_bound (G : Flat) {L : ℝ} (hL : 0 ≤ L) :
    flat_evaluation G (indicator_map T) (encode_index_to_vector ξ L) (filtered_setoid_on_bool_or_E T ∅) ≤ log_fiber_cardinality T (.inl false) * L := by
  set y := encode_index_to_vector ξ L
  let κ : Bool ⊕ E → Setoid (nonzero_eval_subtype T) := fun p => if p = .inl true then ⊥ else ⊤
  have ht := general_meet_weighted_bound G (indicator_map T) y (S := {.inl true}) (κ := κ) (σ := half_sum_def T (.inl false))
    (singleton_nonempty _) (fun u hu => by simp [mem_singleton.1 hu, κ]) {.inl false}
  have boolean_component_weight : lub_value y ({.inl false} ∪ {.inl true}) ≤ L := by
    refine (convex_hull_bound (y' := ![0, !₂[0, L], !₂[0, 0]]) fun p hp => ?_).trans
      (by rw [perimeter_formula hL]; simp [Real.sqrt_sq hL])
    simp only [mem_union, mem_singleton] at hp
    rcases hp with rfl | rfl
    exacts [subset_convexHull ℝ _ ⟨0, rfl⟩, subset_convexHull ℝ _ ⟨1, rfl⟩]
  rw [show lub_value y {.inl true} = 0 by simp [lub_value, singleton_zero_2], sub_zero, ← eq_setoid_quotient_action_4] at ht
  refine (antitone_in_setoid_family G _ y fun p => ?_).trans (ht.trans ?_)
  · rcases p with (_ | _) | e <;> simp [meet_respects_action, filtered_setoid_on_bool_or_E, κ]
  · linarith [trivial_setoid_bound G (indicator_map T) y (κ := κ) (.inl true) fun p hp => if_neg hp,
      mul_le_mul_of_nonneg_right boolean_component_weight (weight_nonneg_entropy_determinant_bounds T (.inl false))]

private theorem inductive_step_cost_bound (h : symmetric_function_structure T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 0 ≤ L)
    (D : Finset E) (e : E)
    {u : Bool ⊕ E} {m : ℝ} (hu : encode_index_to_vector ξ L u = !₂[m, 0]) (h0 : 0 ≤ m) (hm : m ≤ ξ e)
    (h_psi_injective : filtered_setoid_on_bool_or_E T D u ≤ half_sum_def T (.inr e)) :
    flat_evaluation G (indicator_map T) (encode_index_to_vector ξ L) (filtered_setoid_on_bool_or_E T (insert e D)) ≤
      flat_evaluation G (indicator_map T) (encode_index_to_vector ξ L) (filtered_setoid_on_bool_or_E T D) +
      ((ξ e - m) + (√(L ^ 2 + ξ e ^ 2) - √(L ^ 2 + m ^ 2))) / 2 * log_fiber_cardinality T (.inr e) := by
  set y := encode_index_to_vector ξ L
  set S : Finset (Bool ⊕ E) := {.inl false, .inl true, u}
  have ht := general_meet_weighted_bound G (indicator_map T) y (S := S) (κ := filtered_setoid_on_bool_or_E T D) (σ := half_sum_def T (.inr e))
    (insert_nonempty _ _) (fun v boolean_component_weight => by
      simp only [S, mem_insert, mem_singleton] at boolean_component_weight
      rcases boolean_component_weight with rfl | rfl | rfl
      exacts [inl_false_le_inr h e, bot_le, h_psi_injective]) {.inr e}
  have h1 : eval_subst_valuation ![0, !₂[0, L], !₂[m, 0]] ≤ lub_value y S := range_covering_bound fun i => by
    fin_cases i
    exacts [⟨.inl false, by simp [S], rfl⟩, ⟨.inl true, by simp [S], rfl⟩, ⟨u, by simp [S], hu⟩]
  have h2 : lub_value y ({.inr e} ∪ S) ≤ eval_subst_valuation ![0, !₂[0, L], !₂[ξ e, 0]] := convex_hull_bound fun p hp => by
    simp only [S, mem_union, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    exacts [subset_convexHull ℝ _ ⟨2, rfl⟩, subset_convexHull ℝ _ ⟨0, rfl⟩,
      subset_convexHull ℝ _ ⟨1, rfl⟩, hu ▸ point_in_convex_hull_setoid_quotient_action_3 h0 hm]
  rw [perimeter_formula hL, abs_of_nonneg h0] at h1
  rw [perimeter_formula hL, abs_of_nonneg (h0.trans hm)] at h2
  rw [← eq_setoid_quotient_action_4] at ht
  refine (antitone_in_setoid_family G _ y fun p => ?_).trans (ht.trans ?_)
  · rcases p with (_ | _) | e' <;> simp [meet_respects_action, filtered_setoid_on_bool_or_E] <;> split_ifs <;> simp_all
  · nlinarith [weight_nonneg_entropy_determinant_bounds T (.inr e)]

private theorem existence_of_good_parameter_setoid_quotient_action (h : symmetric_function_structure T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 0 ≤ L)
    (D : Finset E) :
    ∃ (u : Bool ⊕ E) (m : ℝ), encode_index_to_vector ξ L u = !₂[m, 0] ∧ 0 ≤ m ∧ m ≤ Y ∧
      (∀ e, (∀ e' ∈ D, ξ e' ≤ ξ e) → m ≤ ξ e ∧ filtered_setoid_on_bool_or_E T D u ≤ half_sum_def T (.inr e)) ∧
      flat_evaluation G (indicator_map T) (encode_index_to_vector ξ L) (filtered_setoid_on_bool_or_E T D) ≤
        log_fiber_cardinality T (.inl false) * (L + √(L ^ 2 + m ^ 2)) / 2 +
          (∫ s in (0 : ℝ)..m, antitone_on_interval T ξ s) / 2 := by
  induction D using Finset.induction_on_max_value ξ with
  | empty =>
    refine ⟨.inl false, 0, ?_, le_rfl, h.sc_Y_component_nonneg, fun e _ => ⟨(h.range e).1, inl_false_le_inr h e⟩, ?_⟩
    · ext i; fin_cases i <;> simp [encode_index_to_vector]
    · have := base_case_cost_bound (T := T) (ξ := ξ) G hL
      rw [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, Real.sqrt_sq hL,
        intervalIntegral.integral_same]
      linarith
  | insert a s _ hmax ih =>
    obtain ⟨u, m, hu, h0, -, cubic_diophantine_bound_for_helper_fn, hs⟩ := ih
    obtain ⟨integrality_from_condition, hk⟩ := cubic_diophantine_bound_for_helper_fn a hmax
    refine ⟨.inr a, ξ a, rfl, (h.range a).1, (h.range a).2,
      fun e he => ⟨he a (mem_insert_self a s), ?_⟩, ?_⟩
    · simpa [filtered_setoid_on_bool_or_E] using inr_monotone_in_xi h (he a (mem_insert_self a s))
    · have h_algebraic_indep := inductive_step_cost_bound h G hL s a hu h0 integrality_from_condition hk
      have hint := integral_split_lower_bound (T := T) integrality_from_condition
      have hla : log_fiber_cardinality T (.inr a) ≤ log_fiber_cardinality T (.inl false) := by
        rw [eq_setoid_quotient_action_4, eq_setoid_quotient_action_4]; exact bit_function_antitone_in_setoid_order (inl_false_le_inr h a)
      have hsq : √(L ^ 2 + m ^ 2) ≤ √(L ^ 2 + ξ a ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      linarith [mul_le_mul_of_nonneg_left hla (sub_nonneg.2 hsq)]

theorem main_cost_upper_bound_setoid_quotient_action (h : symmetric_function_structure T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 0 < L) :
    G.val (mk_problem_instance T (encode_index_to_vector ξ L)) ≤
      L * log_fiber_cardinality T (.inl false) + integrated_entropy_bound T ξ + log_fiber_cardinality T (.inl false) * Y ^ 2 / (4 * L) := by
  obtain ⟨u, m, -, h0, hm, -, hs⟩ := existence_of_good_parameter_setoid_quotient_action h G hL.le univ
  have hq : √(L ^ 2 + m ^ 2) ≤ L + Y ^ 2 / (2 * L) :=
    (sqrt_upper_lower_bounds hL).2.trans (by gcongr <;> assumption)
  have e : log_fiber_cardinality T (.inl false) * Y ^ 2 / (4 * L) =
      log_fiber_cardinality T (.inl false) * (Y ^ 2 / (2 * L)) / 2 := by field_simp; ring
  rw [G_val_of, e]
  refine (antitone_in_setoid_family G _ _ fun p => ?_).trans (hs.trans ?_)
  · rcases p with (_ | _) | e <;> simp [filtered_setoid_on_bool_or_E]
  · nlinarith [mul_le_mul_of_nonneg_left hq (weight_nonneg_entropy_determinant_bounds T (.inl false)),
      half_integral_upper_bound (T := T) (fun e => (h.range e).2) h0 hm]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.setoid_quotient_action
