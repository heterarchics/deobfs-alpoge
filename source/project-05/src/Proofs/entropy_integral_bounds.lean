module

public import Proofs.fiberwise_evaluation_setoid

@[expose] public section

set_option linter.unusedSectionVars false

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.setoid_quotient_action
open Flat (eval_subst_valuation)
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ}
  {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

private def thresholded_supremum_function (T : (∀ v, X v) → ℚ) (ξ : E → ℝ) (s : ℝ) : ℝ := ⨆ e, if s ≤ ξ e then log_fiber_cardinality T (.inr e) else 0

theorem entropy_nonneg_entropy_determinant_bounds (T : (∀ v, X v) → ℚ) (v : Bool ⊕ E) : 0 ≤ log_fiber_cardinality T v := Real.log_natCast_nonneg _

private theorem thresholded_sup_nonneg (s : ℝ) : 0 ≤ thresholded_supremum_function T ξ s :=
  Real.iSup_nonneg fun e => by split_ifs; exacts [entropy_nonneg_entropy_determinant_bounds T _, le_rfl]

private theorem thresholded_sup_antitone : Antitone (thresholded_supremum_function T ξ) := fun s s' h =>
  ciSup_mono (Finite.bddAbove_range _) fun e => by
    split_ifs with h1 h2
    exacts [le_rfl, absurd (h.trans h1) h2, entropy_nonneg_entropy_determinant_bounds T _, le_rfl]

private theorem thresholded_sup_dominates_term {s : ℝ} {e : E} (h : s ≤ ξ e) : log_fiber_cardinality T (.inr e) ≤ thresholded_supremum_function T ξ s :=
  le_trans (ite_eq_left h).ge (le_ciSup (f := fun e => if s ≤ ξ e then log_fiber_cardinality T (.inr e) else 0)
    (Finite.bddAbove_range _) e)

private theorem integral_inequality_with_tail {m : ℝ} {e : E} (h : m ≤ ξ e) :
    (∫ s in (0 : ℝ)..m, thresholded_supremum_function T ξ s) + (ξ e - m) * log_fiber_cardinality T (.inr e) ≤ ∫ s in (0 : ℝ)..ξ e, thresholded_supremum_function T ξ s := by
  have h1 := intervalIntegral.integral_mono_on h (intervalIntegrable_const (μ := MeasureTheory.volume))
    (thresholded_sup_antitone (T := T) (ξ := ξ)).intervalIntegrable fun s hs => thresholded_sup_dominates_term hs.2
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := m) (c := ξ e) thresholded_sup_antitone.intervalIntegrable
    thresholded_sup_antitone.intervalIntegrable]
  linarith

private theorem half_integral_lower_bound (hξ : ∀ e, ξ e ≤ Y) {m : ℝ} (h0 : 0 ≤ m) (hm : m ≤ Y) :
    (∫ s in (0 : ℝ)..m, thresholded_supremum_function T ξ s) / 2 ≤ integrated_entropy_bound T ξ := by
  have h1 : ∫ s in Set.Ioi (0 : ℝ), thresholded_supremum_function T ξ s = ∫ s in (0 : ℝ)..Y, thresholded_supremum_function T ξ s := by
    rw [intervalIntegral.integral_of_le (h0.trans hm)]
    refine MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Set.Ioc_subset_Ioi_self
      fun s hs => ?_
    have hs' : Y < s := lt_of_not_ge fun h => hs.2 ⟨hs.1, h⟩
    simp [thresholded_supremum_function, fun e => ((hξ e).trans_lt hs').not_ge]
  have h2 : 0 ≤ ∫ s in m..Y, thresholded_supremum_function T ξ s := intervalIntegral.integral_nonneg hm fun s _ => thresholded_sup_nonneg s
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := m) thresholded_sup_antitone.intervalIntegrable
    thresholded_sup_antitone.intervalIntegrable] at h1
  have h3 : integrated_entropy_bound T ξ = (∫ s in Set.Ioi (0 : ℝ), thresholded_supremum_function T ξ s) / 2 := rfl
  linarith

theorem norm_formula_two_point {L : ℝ} (hL : 0 ≤ L) (m : ℝ) :
    eval_subst_valuation ![0, !₂[0, L], !₂[m, 0]] = (L + |m| + √(L ^ 2 + m ^ 2)) / 2 := by
  rw [length_three_points]
  simp [EuclideanSpace.dist_eq, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs, abs_of_nonneg hL, add_comm, add_left_comm,
    add_assoc]

private theorem point_in_convex_hull_setoid_quotient_action_2 {L m m' : ℝ} (h0 : 0 ≤ m) (h : m ≤ m') :
    (!₂[m, 0] : euclidean_plane) ∈ convexHull ℝ (Set.range ![0, !₂[0, L], (!₂[m', 0] : euclidean_plane)]) := by
  have e : (!₂[m, 0] : euclidean_plane) = (m / m') • !₂[m', 0] := by
    have : m / m' * m' = m := div_mul_cancel_of_imp fun h' => le_antisymm (h' ▸ h) h0
    ext i
    fin_cases i <;> simp [this]
  rw [e]
  exact (convex_convexHull ℝ _).smul_mem_of_zero_mem (subset_convexHull ℝ _ (Set.mem_range_self (0 : Fin 3)))
    (subset_convexHull ℝ _ (Set.mem_range_self (2 : Fin 3)))
    ⟨div_nonneg h0 (h0.trans h), div_le_one_of_le₀ h (h0.trans h)⟩

private def filtered_setoid_on_bool_or_E (T : (∀ v, X v) → ℚ) (D : Finset E) : Bool ⊕ E → Setoid (nonzero_eval_subtype T)
  | .inl false => midpoint_def T (.inl false)
  | .inl true => ⊥
  | .inr e => if e ∈ D then midpoint_def T (.inr e) else ⊤

private theorem flat_bound_with_empty_filter (G : Flat) {L : ℝ} (hL : 0 ≤ L) :
    flat_evaluation G (indicator_map T) (encode_index_to_vector ξ L) (filtered_setoid_on_bool_or_E T ∅) ≤ log_fiber_cardinality T (.inl false) * L := by
  let κ : Bool ⊕ E → Setoid (nonzero_eval_subtype T) := fun v => if v = .inl true then ⊥ else ⊤
  have h0 := weight_nonpositive_trivial_setoid G (indicator_map T) (encode_index_to_vector ξ L) (κ := κ) (.inl true) fun p hp => ite_eq_right hp
  have tell := finset_union_bound G (indicator_map T) (encode_index_to_vector ξ L) (κ := κ) (σ := midpoint_def T (.inl false))
    (singleton_nonempty (.inl true)) (by simp [κ]) {.inl false}
  have pole_instance := weight_monotone_in_setoid G (indicator_map T) (encode_index_to_vector ξ L) (κ := setoid_refine_at κ {.inl false} (midpoint_def T (.inl false)))
    (κ' := filtered_setoid_on_bool_or_E T ∅) (by rintro ((_ | _) | e) <;> simp [setoid_refine_at, κ, filtered_setoid_on_bool_or_E])
  have h1 : atom_2 (encode_index_to_vector ξ L) ({.inl false} ∪ {.inl true}) ≤ eval_subst_valuation ![0, !₂[0, L], !₂[0, 0]] :=
    diameter_le_of_in_convex_hull fun p hp => subset_convexHull ℝ _ <| by
      rcases mem_union.1 hp with hp | hp <;> rw [mem_singleton.1 hp]
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  have h2 : 0 ≤ atom_2 (encode_index_to_vector ξ L) {.inl true} := diameter_of_image_eq_subtype _ _ ▸ nonneg_indexed_norm_entropy_fiber_2 _
  rw [norm_formula_two_point hL, abs_zero, zero_pow two_ne_zero, add_zero, add_zero, Real.sqrt_sq hL] at h1
  rw [← eq_setoid_quotient_action_3] at tell
  nlinarith [entropy_nonneg_entropy_determinant_bounds T (.inl false)]

private theorem cost_bound_with_edge_insertion (h : symmetric_function_structure T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 0 ≤ L) (D : Finset E) (e : E)
    {u : Bool ⊕ E} {m : ℝ} (hu : encode_index_to_vector ξ L u = !₂[m, 0]) (h0 : 0 ≤ m) (hm : m ≤ ξ e)
    (h_psi_injective : filtered_setoid_on_bool_or_E T D u ≤ midpoint_def T (.inr e)) :
    flat_evaluation G (indicator_map T) (encode_index_to_vector ξ L) (filtered_setoid_on_bool_or_E T (insert e D)) ≤ flat_evaluation G (indicator_map T) (encode_index_to_vector ξ L) (filtered_setoid_on_bool_or_E T D) +
      ((ξ e - m) + (√(L ^ 2 + ξ e ^ 2) - √(L ^ 2 + m ^ 2))) / 2 * log_fiber_cardinality T (.inr e) := by
  have tell := finset_union_bound G (indicator_map T) (encode_index_to_vector ξ L) (κ := filtered_setoid_on_bool_or_E T D) (σ := midpoint_def T (.inr e))
    (S := {.inl false, .inl true, u}) (insert_nonempty ..) (fun p hp => by
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      exacts [setoid_false_le_inr h e, bot_le, h_psi_injective]) {.inr e}
  have pole_instance := weight_monotone_in_setoid G (indicator_map T) (encode_index_to_vector ξ L) (κ := setoid_refine_at (filtered_setoid_on_bool_or_E T D) {.inr e} (midpoint_def T (.inr e)))
    (κ' := filtered_setoid_on_bool_or_E T (insert e D)) <| by
      rintro ((_ | _) | e')
      · simp [setoid_refine_at, filtered_setoid_on_bool_or_E]
      · simp [setoid_refine_at, filtered_setoid_on_bool_or_E]
      · by_cases he : e' = e <;> simp [setoid_refine_at, filtered_setoid_on_bool_or_E, he]
  have h1 : atom_2 (encode_index_to_vector ξ L) ({.inr e} ∪ {.inl false, .inl true, u}) ≤ eval_subst_valuation ![0, !₂[0, L], !₂[ξ e, 0]] :=
    diameter_le_of_in_convex_hull fun p hp => by
      simp only [mem_union, mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      exacts [subset_convexHull ℝ _ ⟨2, rfl⟩, subset_convexHull ℝ _ ⟨0, rfl⟩, subset_convexHull ℝ _ ⟨1, rfl⟩,
        hu ▸ point_in_convex_hull_setoid_quotient_action_2 h0 hm]
  have h2 : eval_subst_valuation ![0, !₂[0, L], !₂[m, 0]] ≤ atom_2 (encode_index_to_vector ξ L) {.inl false, .inl true, u} :=
    diameter_le_of_range_subset fun i => by
      fin_cases i
      exacts [⟨.inl false, by simp, rfl⟩, ⟨.inl true, by simp, rfl⟩, ⟨u, by simp, hu⟩]
  rw [norm_formula_two_point hL, abs_of_nonneg (h0.trans hm)] at h1
  rw [norm_formula_two_point hL, abs_of_nonneg h0] at h2
  rw [← eq_setoid_quotient_action_3] at tell
  nlinarith [entropy_nonneg_entropy_determinant_bounds T (.inr e)]

theorem edge_weight_le_false_weight (h : symmetric_function_structure T ξ Y Γ ρ) (e : E) : log_fiber_cardinality T (.inr e) ≤ log_fiber_cardinality T (.inl false) := by
  rw [eq_setoid_quotient_action_3, eq_setoid_quotient_action_3]
  exact log_card_quotient_anti_mono (setoid_false_le_inr h e)

private theorem cost_upper_bound_integral (h : symmetric_function_structure T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 0 ≤ L) (D : Finset E) :
    ∃ (u : Bool ⊕ E) (m : ℝ), encode_index_to_vector ξ L u = !₂[m, 0] ∧ 0 ≤ m ∧ m ≤ Y ∧
      (∀ e, (∀ e' ∈ D, ξ e' ≤ ξ e) → m ≤ ξ e ∧ filtered_setoid_on_bool_or_E T D u ≤ midpoint_def T (.inr e)) ∧
      flat_evaluation G (indicator_map T) (encode_index_to_vector ξ L) (filtered_setoid_on_bool_or_E T D) ≤
        log_fiber_cardinality T (.inl false) * (L + √(L ^ 2 + m ^ 2)) / 2 + (∫ s in (0 : ℝ)..m, thresholded_supremum_function T ξ s) / 2 := by
  induction D using Finset.induction_on_max_value ξ with
  | empty =>
    refine ⟨.inl false, 0, by ext i; fin_cases i <;> rfl, le_rfl, h.sc_Y_nonneg_additive_combinatorics_sieve,
      fun e _ => ⟨(h.range e).1, setoid_false_le_inr h e⟩, ?_⟩
    rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hL, intervalIntegral.integral_same]
    linarith [flat_bound_with_empty_filter (T := T) (ξ := ξ) G hL]
  | insert e D _ hmax ih =>
    obtain ⟨u, m, hu, h0, -, hnext, ih⟩ := ih
    obtain ⟨hm, h_psi_injective⟩ := hnext e hmax
    refine ⟨.inr e, ξ e, rfl, (h.range e).1, (h.range e).2, fun e' coroot_commutes_with_other_e => ?_, ?_⟩
    · have hee' := coroot_commutes_with_other_e e (mem_insert_self ..)
      exact ⟨hee', by simpa [filtered_setoid_on_bool_or_E] using setoid_inr_monotone h hee'⟩
    · have hs : √(L ^ 2 + m ^ 2) ≤ √(L ^ 2 + ξ e ^ 2) := by gcongr
      nlinarith [cost_bound_with_edge_insertion h G hL D e hu h0 hm h_psi_injective, integral_inequality_with_tail (T := T) hm,
        mul_le_mul_of_nonneg_left (edge_weight_le_false_weight h e) (sub_nonneg.2 hs)]

theorem flat_val_upper_bound_setoid_quotient_action (h : symmetric_function_structure T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 0 < L) :
    G.val (mk_valuation_data_entropy_decomposition_determinant T (encode_index_to_vector ξ L)) ≤
      L * log_fiber_cardinality T (.inl false) + integrated_entropy_bound T ξ + log_fiber_cardinality T (.inl false) * Y ^ 2 / (4 * L) := by
  obtain ⟨u, m, -, h0, hY, -, hle⟩ := cost_upper_bound_integral h G hL.le univ
  have pole_instance := weight_monotone_in_setoid G (indicator_map T) (encode_index_to_vector ξ L) (κ := filtered_setoid_on_bool_or_E T univ) (κ' := midpoint_def T)
    (by rintro ((_ | _) | e) <;> simp [filtered_setoid_on_bool_or_E])
  have hs : √(L ^ 2 + m ^ 2) ≤ L + Y ^ 2 / (2 * L) := (sqrt_bound_approximation hL).2.trans (by gcongr)
  have hmul := mul_le_mul_of_nonneg_left hs (entropy_nonneg_entropy_determinant_bounds T (.inl false))
  have e : log_fiber_cardinality T (.inl false) * Y ^ 2 / (4 * L) = log_fiber_cardinality T (.inl false) * (Y ^ 2 / (2 * L)) / 2 := by ring
  rw [g_val_eq, e]
  linarith [half_integral_lower_bound (T := T) (fun e => (h.range e).2) h0 hY]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.setoid_quotient_action
