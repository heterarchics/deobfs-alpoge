module

public import Proofs.entropy_integral_bounds
public import Proofs.setoid_measure_refinement

@[expose] public section

set_option linter.unusedSectionVars false

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.setoid_quotient_action
open Flat (eval_subst_valuation)
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ}
  {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}
  {A : Type} [Fintype A] [DecidableEq A] {k : A → euclidean_plane} {q : A} {ϖ L : ℝ}

structure boundary_crossing_structure (k : A → euclidean_plane) (q : A) (ϖ : ℝ) : Prop where
  box : ∀ a, -ϖ ≤ k a 0 ∧ k a 0 ≤ 0 ∧ 0 ≤ k a 1
  left : ∃ a, k a 0 = -ϖ
  right : k q 0 = 0

theorem boundary_crossing_structure.nonneg_s (h : boundary_crossing_structure k q ϖ) : 0 ≤ ϖ := by linarith [(h.box q).1, h.right]

private def hat (k : A → euclidean_plane) (ϖ : ℝ) : A ⊕ Fin 2 → euclidean_plane := Sum.elim k ![!₂[-ϖ, 0], 0]

private theorem hat_measure_difference (h : boundary_crossing_structure k q ϖ) : eval_subst_valuation (hat k ϖ) - eval_subst_valuation k = ϖ / 2 - half_mean_width_lower k := by
  have h1 := length_sum_elim_formula k (a := -ϖ) (a' := 0) (d := 0) (by simpa using h.box) h.left ⟨q, h.right⟩
  have h0 : (!₂[0, 0] : euclidean_plane) = 0 := by ext i; fin_cases i <;> rfl
  rw [neg_zero, h0] at h1
  rw [hat, h1, ← diameter_add_decomposition]
  ring

private def eval_sparse_power_series (ξ : E → ℝ) (L : ℝ) (k : A → euclidean_plane) (ϖ : ℝ) (p : (Bool ⊕ E) × (A ⊕ Fin 2)) : euclidean_plane :=
  encode_index_to_vector ξ L p.1 + hat k ϖ p.2

private def pairing_map (q : A) : Bool ⊕ E → (Bool ⊕ E) × (A ⊕ Fin 2)
  | .inl true => (.inl true, .inl q)
  | v => (v, .inr 1)

private theorem fst_eq_self (v : Bool ⊕ E) : (pairing_map q v).1 = v := by rcases v with (_ | _) | e <;> rfl

private theorem eq_setoid_quotient_action_2 (h : boundary_crossing_structure k q ϖ) (v : Bool ⊕ E) :
    eval_sparse_power_series ξ L k ϖ (pairing_map q v) = encode_index_to_vector ξ (L + k q 1) v := by
  rcases v with (_ | _) | e
  · exact add_zero _
  · ext i
    fin_cases i <;> simp [eval_sparse_power_series, pairing_map, hat, encode_index_to_vector, h.right]
  · exact add_zero _

private theorem valuation_subring_base_case : eval_sparse_power_series ξ L k ϖ (.inl false, .inr 0) = !₂[-ϖ, 0] := zero_add _

private theorem upper_bound_setoid_quotient_action (h : symmetric_function_structure T ξ Y Γ ρ) (G : Flat) (hk : boundary_crossing_structure k q ϖ) :
    flat_evaluation G (indicator_map T) (eval_sparse_power_series ξ L k ϖ) (iterate_next (midpoint_def T) {.inl true}ᶜ (midpoint_def T (.inl false))) ≤
      G.val (mk_valuation_data_entropy_decomposition_determinant (fiber_marginal_sum T A) fun p => encode_index_to_vector ξ L p.1 + k p.2) + (ϖ / 2 - half_mean_width_lower k) * log_fiber_cardinality T (.inl false) := by
  let := mul_action_on_fiber h
  have := nonempty_fiber_type h.ne
  have : Nonempty A := ⟨q⟩
  have chain := setoid_bound_via_top (Γ := Γ) G (indicator_map T) (encode_index_to_vector ξ L) (hat k ϖ) (B := {.inl true}ᶜ) (setoid_vertex_property h)
    (fun v _ => setoid_vertex_property2 h v) (Sum.elim (fun _ => -1) ξ) (u := .inl false) ?_ (by simp)
  · have start : flat_evaluation G (indicator_map T) (eval_sparse_power_series ξ L k ϖ) (iterate_next (midpoint_def T) {.inl true}ᶜ ⊤) ≤
        flat_evaluation G (indicator_map T) (fun p : (Bool ⊕ E) × A => encode_index_to_vector ξ L p.1 + k p.2) fun p => midpoint_def T p.1 := by
      refine flat_evaluation_anti_mono G _ ?_
      rintro ⟨v, a | c⟩
      exacts [.inr ⟨(v, a), rfl, le_rfl⟩, .inl (by simp [iterate_next])]
    rw [g_val_product, ← hat_measure_difference hk, eq_setoid_quotient_action_3]
    exact chain.trans (add_le_add_left start _)
  · rintro ((_ | _) | e) boolean_component_weight ((_ | _) | e') hv' hle
    any_goals exact absurd (mem_singleton_self _) (mem_compl.1 boolean_component_weight)
    any_goals exact absurd (mem_singleton_self _) (mem_compl.1 hv')
    exacts [le_rfl, setoid_false_le_inr h e', absurd ((h.range e).1.trans hle) (by norm_num), setoid_inr_monotone h hle]

private theorem measure_singleton_lower_bound (hξ : ∀ e, 0 ≤ ξ e) (hk : boundary_crossing_structure k q ϖ) (hL : 0 ≤ L) :
    ϖ / 2 ≤ atom_2 (eval_sparse_power_series ξ L k ϖ) ({(.inl false, .inr 0)} ∪ univ.image (pairing_map q)) -
      atom_2 (eval_sparse_power_series ξ L k ϖ) (univ.image (pairing_map q)) := by
  have hH : 0 ≤ L + k q 1 := add_nonneg hL (hk.box q).2.2
  have edge := length_option_elim_difference (encode_index_to_vector ξ (L + k q 1)) (u := .inl false) (v := .inl true) rfl rfl
    (by rintro ((_ | _) | e) <;> simp [encode_index_to_vector, hH, hξ]) !₂[-ϖ, 0] (by simp [hH, hk.nonneg_s])
  have h1 : atom_2 (eval_sparse_power_series ξ L k ϖ) (univ.image (pairing_map q)) ≤ eval_subst_valuation (encode_index_to_vector ξ (L + k q 1)) := diameter_le_of_in_convex_hull fun p hp => by
    obtain ⟨v, -, rfl⟩ := mem_image.1 hp
    exact subset_convexHull ℝ _ ⟨v, (eq_setoid_quotient_action_2 hk v).symm⟩
  have h2 : eval_subst_valuation (fun o : Option (Bool ⊕ E) => o.elim !₂[-ϖ, 0] (encode_index_to_vector ξ (L + k q 1))) ≤
      atom_2 (eval_sparse_power_series ξ L k ϖ) ({(.inl false, .inr 0)} ∪ univ.image (pairing_map q)) := diameter_le_of_range_subset fun o => by
    rcases o with _ | v
    exacts [⟨_, by simp, valuation_subring_base_case⟩, ⟨pairing_map q v, by simp, eq_setoid_quotient_action_2 hk v⟩]
  have h3 : L + k q 1 ≤ √((L + k q 1) ^ 2 + (-ϖ) ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  rw [norm_formula_two_point hH, abs_neg, abs_of_nonneg hk.nonneg_s] at edge
  linarith

private theorem measure_increment_lower_bound_setoid_quotient_action (hξ : ∀ e, 0 ≤ ξ e ∧ ξ e ≤ Y) (hY : 0 ≤ Y) (hk : boundary_crossing_structure k q ϖ) (hL : 0 < L) :
    half_mean_width_upper k - k q 1 - eval_subst_valuation k * (Y / L) ^ 2 - eval_subst_valuation k * (ϖ / L) ≤
      atom_2 (eval_sparse_power_series ξ L k ϖ) ((univ.image fun a => (.inl true, .inl a)) ∪
             ({(.inl false, .inr 0)} ∪ univ.image (pairing_map q))) -
        atom_2 (eval_sparse_power_series ξ L k ϖ) ({(.inl false, .inr 0)} ∪ univ.image (pairing_map q)) := by
  have : Nonempty A := ⟨q⟩
  have l_le_l_plus_kq : L ≤ L + k q 1 := le_add_of_nonneg_right (hk.box q).2.2
  let base : Bool ⊕ E → euclidean_plane := Function.update (encode_index_to_vector ξ (L + k q 1)) (.inl true) !₂[-ϖ, 0]
  have hϖ := hk.nonneg_s
  have neg_varpi_le_xi : ∀ e, -ϖ ≤ ξ e := fun e => (neg_nonpos.2 hϖ).trans (hξ e).1
  have top := length_lower_bound_perturbed base (fun a => k a + -k q) (δ := eval_subst_valuation k) (hL.trans_le l_le_l_plus_kq) hϖ hY
    (by rintro ((_ | _) | e) <;> simp [base, encode_index_to_vector, hϖ, hY, hξ, neg_varpi_le_xi, (neg_nonpos.2 hϖ).trans hY])
    ⟨q, add_neg_cancel _⟩ fun a => ⟨by simpa [hk.right] using (hk.box a).2.1, by
      rw [← sub_eq_add_neg, ← dist_eq_norm, schmidt_bound_equals_mean_width_of_range]
      exact dist_le_diameter_indexed_norm_entropy_fiber_2 (Set.finite_range k).isBounded ⟨a, rfl⟩ ⟨q, rfl⟩⟩
  have h1 : atom_2 (eval_sparse_power_series ξ L k ϖ) ({(.inl false, .inr 0)} ∪ univ.image (pairing_map q)) ≤
      eval_subst_valuation fun o : Option (Bool ⊕ E) => o.elim !₂[0, L + k q 1] base := diameter_le_of_in_convex_hull fun p hp => by
    refine subset_convexHull ℝ _ ?_
    rcases mem_union.1 hp with hp | hp
    · exact ⟨some (.inl true), by rw [mem_singleton.1 hp, valuation_subring_base_case]; simp [base]⟩
    · obtain ⟨v, -, rfl⟩ := mem_image.1 hp
      rw [eq_setoid_quotient_action_2 hk]
      by_cases boolean_component_weight : v = .inl true
      exacts [⟨none, by rw [boolean_component_weight]; rfl⟩, ⟨some v, Function.update_of_ne boolean_component_weight ..⟩]
  have h2 : eval_subst_valuation (Sum.elim base fun a => !₂[0, L + k q 1] + (k a + -k q)) ≤
      atom_2 (eval_sparse_power_series ξ L k ϖ) ((univ.image fun a => (.inl true, .inl a)) ∪
        ({(.inl false, .inr 0)} ∪ univ.image (pairing_map q))) := diameter_le_of_range_subset fun i => by
    rcases i with v | a
    · by_cases boolean_component_weight : v = .inl true
      · exact ⟨(.inl false, .inr 0), by simp, by rw [valuation_subring_base_case, boolean_component_weight]; simp [base]⟩
      · exact ⟨pairing_map q v, by simp, (eq_setoid_quotient_action_2 hk v).trans (Function.update_of_ne boolean_component_weight ..).symm⟩
    · refine ⟨(.inl true, .inl a), by simp, ?_⟩
      ext i
      fin_cases i <;> simp [eval_sparse_power_series, hat, encode_index_to_vector, hk.right]
      ring
  have hV := nonneg_indexed_norm_entropy_fiber_2 k
  have hH := hL.trans_le l_le_l_plus_kq
  have e1 : eval_subst_valuation k * (Y / (L + k q 1)) ^ 2 ≤ eval_subst_valuation k * (Y / L) ^ 2 := by gcongr
  have e2 : eval_subst_valuation k * (ϖ / (L + k q 1)) ≤ eval_subst_valuation k * (ϖ / L) := by gcongr
  rw [translation_indexed_norm_entropy_fiber, PiLp.neg_apply] at top
  linarith

private theorem lower_bound_setoid_quotient_action (h : symmetric_function_structure T ξ Y Γ ρ) (G : Flat) (hk : boundary_crossing_structure k q ϖ) (hL : 0 < L) :
    G.val (mk_valuation_data_entropy_decomposition_determinant T (encode_index_to_vector ξ (L + k q 1))) + ϖ / 2 * log_fiber_cardinality T (.inl false) +
        (half_mean_width_upper k - k q 1 - eval_subst_valuation k * (Y / L) ^ 2 - eval_subst_valuation k * (ϖ / L)) * log_fiber_cardinality T (.inl true) ≤
      flat_evaluation G (indicator_map T) (eval_sparse_power_series ξ L k ϖ) (iterate_next (midpoint_def T) {.inl true}ᶜ (midpoint_def T (.inl false))) := by
  let := mul_action_on_fiber h
  let S : Finset ((Bool ⊕ E) × (A ⊕ Fin 2)) := univ.image (pairing_map q)
  have hS : ∀ v, pairing_map q v ∈ S := fun v => mem_image_of_mem _ (mem_univ v)
  let κ : (Bool ⊕ E) × (A ⊕ Fin 2) → Setoid (nonzero_eval_subtype T) := fun p => if p ∈ S then midpoint_def T p.1 else ⊤
  have hκ : ∀ v, κ (pairing_map q v) = midpoint_def T v := fun v => (ite_eq_left (hS v)).trans (by rw [fst_eq_self])
  have hinv : ∀ p, setoid_group_action_compatible Γ (κ p) := fun p => by
    simp only [κ]
    split_ifs
    exacts [setoid_vertex_property h _, top_setoid_transitive_under_group]
  have hsep : ∀ x x', (∀ p, κ p x x') → x = x' := fun x x' hx => fiberwise_setoid_ext fun v => hκ v ▸ hx (pairing_map q v)
  have start : flat_evaluation G (indicator_map T) (encode_index_to_vector ξ (L + k q 1)) (midpoint_def T) ≤ flat_evaluation G (indicator_map T) (eval_sparse_power_series ξ L k ϖ) κ :=
    flat_evaluation_anti_mono G _ fun v => .inr ⟨pairing_map q v, eq_setoid_quotient_action_2 hk v, (hκ v).le⟩
  have corner := finite_set_refinement_bound G (eval_sparse_power_series ξ L k ϖ) (smul_setoid_compat h) (ne_zero_setoid_quotient_action h.ne) hinv hsep
    (setoid_vertex_property h (.inl false)) (setoid_vertex_property2 h _) (S := S) (fun p hp => ite_eq_right hp) (hS _) (hκ _).le
    {(.inl false, .inr 0)}
  set κ' := setoid_refine_at κ {(.inl false, .inr 0)} (midpoint_def T (.inl false))
  have top := finite_set_refinement_bound G (eval_sparse_power_series ξ L k ϖ) (κ := κ') (smul_setoid_compat h) (ne_zero_setoid_quotient_action h.ne)
    (setoid_group_action_compatible.setoid_refine_at hinv (setoid_vertex_property h _) _) (fun x x' hx => hsep x x' fun p => setoid_refine_at_le κ _ _ p (hx p))
    (setoid_vertex_property h (.inl true)) (setoid_vertex_property2 h _) (S := {(.inl false, .inr 0)} ∪ S)
    (fun p hp => by
      rw [mem_union, not_or] at hp
      exact (setoid_refine_at_not_mem κ _ hp.1).trans (ite_eq_right hp.2))
    (mem_union_right _ (hS _)) ((setoid_refine_at_le ..).trans (hκ _).le) (univ.image fun a => (.inl true, .inl a))
  have drop := weight_monotone_in_setoid G (indicator_map T) (eval_sparse_power_series ξ L k ϖ) (κ := iterate_next (midpoint_def T) {.inl true}ᶜ (midpoint_def T (.inl false)))
    (κ' := setoid_refine_at κ' (univ.image fun a => (.inl true, .inl a)) (midpoint_def T (.inl true))) fun p => by
      refine setoid_refine_at_greatest (setoid_refine_at_greatest ?_ fun hp => ?_) fun hp => ?_
      · by_cases hp : p ∈ S
        · obtain ⟨v, -, rfl⟩ := mem_image.1 hp
          rw [hκ]
          rcases v with (_ | _) | e <;> simp [iterate_next, pairing_map, setoid_false_le_inr h]
        · exact le_top.trans (ite_eq_right hp).ge
      · simp [mem_singleton.1 hp, iterate_next]
      · obtain ⟨a, -, rfl⟩ := mem_image.1 hp
        exact le_rfl
  rw [← eq_setoid_quotient_action_3] at corner top
  rw [g_val_eq]
  linarith [mul_le_mul_of_nonneg_right (measure_singleton_lower_bound (fun e => (h.range e).1) hk hL.le) (entropy_nonneg_entropy_determinant_bounds T (.inl false)),
    mul_le_mul_of_nonneg_right (measure_increment_lower_bound_setoid_quotient_action h.range h.sc_Y_nonneg_additive_combinatorics_sieve hk hL) (entropy_nonneg_entropy_determinant_bounds T (.inl true))]

theorem combined_bound_G_val (h : symmetric_function_structure T ξ Y Γ ρ) (G : Flat) (hk : boundary_crossing_structure k q ϖ) (hL : 0 < L) :
    G.val (mk_valuation_data_entropy_decomposition_determinant T (encode_index_to_vector ξ (L + k q 1))) + half_mean_width_lower k * log_fiber_cardinality T (.inl false) +
        (half_mean_width_upper k - k q 1 - eval_subst_valuation k * (Y / L) ^ 2 - eval_subst_valuation k * (ϖ / L)) * log_fiber_cardinality T (.inl true) ≤
      G.val (mk_valuation_data_entropy_decomposition_determinant (fiber_marginal_sum T A) fun p => encode_index_to_vector ξ L p.1 + k p.2) := by
  linarith [upper_bound_setoid_quotient_action (L := L) h G hk, lower_bound_setoid_quotient_action h G hk hL]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.setoid_quotient_action
