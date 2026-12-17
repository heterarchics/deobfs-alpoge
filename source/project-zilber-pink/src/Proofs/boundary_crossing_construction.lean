module

public import Proofs.entropy_integral_bounds
public import Proofs.setoid_cost_bound

@[expose] public section

set_option linter.unusedSectionVars false

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.setoid_quotient_action
open Flat (eval_subst_valuation)
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)]
  {T : (∀ v, X v) → ℚ} {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}
  {A : Type} [Fintype A] [DecidableEq A] {k : A → grid_pair} {q : A} {ϖ L : ℝ}

structure boundary_crossing_structure (k : A → grid_pair) (q : A) (ϖ : ℝ) : Prop where
  box : ∀ a, -ϖ ≤ k a 0 ∧ k a 0 ≤ 0 ∧ 0 ≤ k a 1
  left : ∃ a, k a 0 = -ϖ
  right : k q 0 = 0

theorem boundary_crossing_structure.s_nonneg (h : boundary_crossing_structure k q ϖ) : 0 ≤ ϖ := by
  obtain ⟨a, -⟩ := h.left
  linarith [(h.box a).1, (h.box a).2.1]

private def hat (k : A → grid_pair) (ϖ : ℝ) : A ⊕ Fin 2 → grid_pair := Sum.elim k ![!₂[-ϖ, 0], 0]

private theorem hat_minus_k_identity (h : boundary_crossing_structure k q ϖ) : eval_subst_valuation (hat k ϖ) - eval_subst_valuation k = ϖ / 2 - half_mean_width_lower k := by
  have hc := perimeter_bounded_below_by_max_and_span k (a := -ϖ) (a' := 0) (d := 0)
    (fun i => by simpa using h.box i) h.left ⟨q, h.right⟩
  have e : (![!₂[-ϖ, -0], !₂[0, -0]] : Fin 2 → grid_pair) = ![!₂[-ϖ, 0], 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [e] at hc
  rw [hat, hc, ← perimeter_plus_area_equals_mean_sup_projection]; ring

private def valuation_subring_from_prime_ideal_valuation_galois_descent (ξ : E → ℝ) (L : ℝ) (k : A → grid_pair) (ϖ : ℝ) (p : (Bool ⊕ E) × (A ⊕ Fin 2)) : grid_pair :=
  encode_index_to_vector ξ L p.1 + hat k ϖ p.2

private def scaled_indicator (q : A) : Bool ⊕ E → (Bool ⊕ E) × (A ⊕ Fin 2)
  | .inl true => (.inl true, .inl q)
  | v => (v, .inr 1)

private theorem fst_is_identity (v : Bool ⊕ E) : (scaled_indicator q v).1 = v := by
  rcases v with ((_ | _) | _) <;> rfl

private theorem eq_shifted (h : boundary_crossing_structure k q ϖ) (v : Bool ⊕ E) :
    valuation_subring_from_prime_ideal_valuation_galois_descent ξ L k ϖ (scaled_indicator q v) = encode_index_to_vector ξ (L + k q 1) v := by
  rcases v with ((_ | _) | e) <;> ext i <;> fin_cases i <;>
    simp [valuation_subring_from_prime_ideal_valuation_galois_descent, scaled_indicator, hat, encode_index_to_vector, h.right, add_comm]

private theorem at_base_point : valuation_subring_from_prime_ideal_valuation_galois_descent ξ L k ϖ (.inl false, .inr 0) = !₂[-ϖ, 0] := by
  simp [valuation_subring_from_prime_ideal_valuation_galois_descent, hat, encode_index_to_vector]

private theorem upper_bound_with_correction (h : symmetric_function_structure T ξ Y Γ ρ) (G : Flat) (hk : boundary_crossing_structure k q ϖ) :
    flat_evaluation G (indicator_map T) (valuation_subring_from_prime_ideal_valuation_galois_descent ξ L k ϖ) (iterate_next (half_sum_def T) {.inl true}ᶜ (half_sum_def T (.inl false))) ≤
      G.val (approx_of_leq_R (fiber_marginal_sum T A) fun p => encode_index_to_vector ξ L p.1 + k p.2) +
        (ϖ / 2 - half_mean_width_lower k) * log_fiber_cardinality T (.inl false) := by
  haveI : Nonempty A := ⟨q⟩
  haveI := nonempty_of_nonzero_T h.ne
  letI := mulAction_on_subtype h
  have hs := cost_bound_by_top_setoid G (indicator_map T) (encode_index_to_vector ξ L) (hat k ϖ) (B := {.inl true}ᶜ)
    (instance_property_setoid_quotient_action h) (fun v _ => instance_property2 h v) (Sum.elim (fun _ => -1) ξ) (by
      rintro (b | e) boolean_component_weight (b' | e') hv' hle
      · obtain rfl : b = false := by simpa using boolean_component_weight
        obtain rfl : b' = false := by simpa using hv'
        exact le_rfl
      · obtain rfl : b = false := by simpa using boolean_component_weight
        exact inl_false_le_inr h e'
      · linarith [(h.range e).1, show ξ e ≤ -1 from hle]
      · exact inr_monotone_in_xi h hle) (u := .inl false) (by simp)
  rw [show hat k ϖ ∘ Sum.inl = k from rfl, hat_minus_k_identity hk, ← eq_setoid_quotient_action_4] at hs
  refine hs.trans (add_le_add ?_ le_rfl)
  rw [G_val_of_product]
  refine monotone_under_setoid_refinement G _ fun ⟨v, i⟩ => ?_
  rcases i with a | i
  · exact Or.inr ⟨(v, a), rfl, le_rfl⟩
  · left; simp [iterate_next]

private theorem varpi_half_le_measure_difference (hξ : ∀ e, 0 ≤ ξ e) (hk : boundary_crossing_structure k q ϖ) (hL : 0 ≤ L) :
    ϖ / 2 ≤ atom_2 (valuation_subring_from_prime_ideal_valuation_galois_descent ξ L k ϖ) ({(.inl false, .inr 0)} ∪ univ.image (scaled_indicator q)) -
      atom_2 (valuation_subring_from_prime_ideal_valuation_galois_descent ξ L k ϖ) (univ.image (scaled_indicator q)) := by
  have hH : 0 ≤ L + k q 1 := by linarith [(hk.box q).2.2]
  have he := perimeter_option_elim_identity (encode_index_to_vector ξ (L + k q 1)) (u := .inl false) (v := .inl true) rfl rfl
    (by rintro ((_ | _) | e) <;> simp [encode_index_to_vector, hξ, hH]) !₂[-ϖ, 0] (by simp [hk.s_nonneg, hH])
  rw [perimeter_formula hH, abs_neg, abs_of_nonneg hk.s_nonneg, neg_sq] at he
  have h3 : L + k q 1 ≤ √((L + k q 1) ^ 2 + ϖ ^ 2) :=
    (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith))
  refine le_trans (by linarith) (sub_le_sub
    (range_covering_bound (y' := fun o : Option (Bool ⊕ E) => o.elim !₂[-ϖ, 0] (encode_index_to_vector ξ (L + k q 1))) fun
      | none => ⟨_, by simp, at_base_point⟩
      | some v => ⟨scaled_indicator q v, by simp, eq_shifted hk v⟩)
    (convex_hull_bound (y' := encode_index_to_vector ξ (L + k q 1)) fun p hp => ?_))
  obtain ⟨v, -, rfl⟩ := mem_image.1 hp
  exact subset_convexHull ℝ _ ⟨v, (eq_shifted hk v).symm⟩

private theorem measure_difference_lower_bound (hξ : ∀ e, 0 ≤ ξ e ∧ ξ e ≤ Y) (hY : 0 ≤ Y) (hk : boundary_crossing_structure k q ϖ) (hL : 0 < L) :
    half_mean_width_upper k - k q 1 - eval_subst_valuation k * (Y / L) ^ 2 - eval_subst_valuation k * (ϖ / L) ≤
      atom_2 (valuation_subring_from_prime_ideal_valuation_galois_descent ξ L k ϖ) ((univ.image fun a => (.inl true, .inl a)) ∪
             ({(.inl false, .inr 0)} ∪ univ.image (scaled_indicator q))) -
        atom_2 (valuation_subring_from_prime_ideal_valuation_galois_descent ξ L k ϖ) ({(.inl false, .inr 0)} ∪ univ.image (scaled_indicator q)) := by
  haveI : Nonempty A := ⟨q⟩
  have hϖ := hk.s_nonneg
  have hV := nonneg_indexed_norm_entropy_fiber_4 k
  have hq := (hk.box q).2.2
  have hH : 0 < L + k q 1 := by linarith
  obtain ⟨base, hbase⟩ : ∃ b : Bool ⊕ E → grid_pair,
      b = Function.update (encode_index_to_vector ξ (L + k q 1)) (.inl true) !₂[-ϖ, 0] := ⟨_, rfl⟩
  have ht := perimeter_perturbation_lower_bound base (fun a => k a + -k q) (δ := eval_subst_valuation k) hH hϖ hY (by
      rintro ((_ | _) | e) <;> simp [hbase, encode_index_to_vector, hϖ, hY]
      · linarith
      · constructor <;> linarith [hξ e]) ⟨q, add_neg_cancel _⟩ fun a =>
    ⟨by simp [(hk.box a).2.1, hk.right], by
      rw [← sub_eq_add_neg, ← dist_eq_norm, eq_range]
      exact dist_le_diameter_indexed_norm_entropy_fiber_3 (Set.finite_range k).isBounded ⟨a, rfl⟩ ⟨q, rfl⟩⟩
  have g1 : eval_subst_valuation k * (Y / (L + k q 1)) ^ 2 ≤ eval_subst_valuation k * (Y / L) ^ 2 := by gcongr; linarith
  have g2 : eval_subst_valuation k * (ϖ / (L + k q 1)) ≤ eval_subst_valuation k * (ϖ / L) := by gcongr; linarith
  rw [max_shift_by_constant k (-k q), PiLp.neg_apply] at ht
  refine le_trans (by linarith) (sub_le_sub
    (range_covering_bound (y' := Sum.elim base fun i => !₂[0, L + k q 1] + (k i + -k q)) fun i => ?_)
    (convex_hull_bound (y' := fun o : Option (Bool ⊕ E) => o.elim !₂[0, L + k q 1] base) fun p hp =>
      subset_convexHull ℝ _ ?_))
  · rcases i with ((_ | _) | e) | a
    · exact ⟨scaled_indicator q (.inl false), by simp, by simp [eq_shifted hk, hbase]⟩
    · exact ⟨(.inl false, .inr 0), by simp, by simp [at_base_point, hbase]⟩
    · exact ⟨scaled_indicator q (.inr e), by simp, by simp [eq_shifted hk, hbase]⟩
    · refine ⟨(.inl true, .inl a), by simp, ?_⟩
      ext i; fin_cases i <;> simp [valuation_subring_from_prime_ideal_valuation_galois_descent, hat, encode_index_to_vector, hk.right] <;> ring
  · rcases mem_union.1 hp with hp | hp
    · rw [mem_singleton.1 hp, at_base_point]; exact ⟨some (.inl true), by simp [hbase]⟩
    · obtain ⟨v, -, rfl⟩ := mem_image.1 hp
      rw [eq_shifted hk]
      rcases v with ((_ | _) | e)
      · exact ⟨some (.inl false), by simp [hbase]⟩
      · exact ⟨none, rfl⟩
      · exact ⟨some (.inr e), by simp [hbase]⟩

private theorem combined_lower_bound_for (h : symmetric_function_structure T ξ Y Γ ρ) (G : Flat) (hk : boundary_crossing_structure k q ϖ)
    (hL : 0 < L) :
    G.val (approx_of_leq_R T (encode_index_to_vector ξ (L + k q 1))) + ϖ / 2 * log_fiber_cardinality T (.inl false) +
        (half_mean_width_upper k - k q 1 - eval_subst_valuation k * (Y / L) ^ 2 - eval_subst_valuation k * (ϖ / L)) * log_fiber_cardinality T (.inl true) ≤
      flat_evaluation G (indicator_map T) (valuation_subring_from_prime_ideal_valuation_galois_descent ξ L k ϖ) (iterate_next (half_sum_def T) {.inl true}ᶜ (half_sum_def T (.inl false))) := by
  haveI := nonempty_of_nonzero_T h.ne
  letI := mulAction_on_subtype h
  obtain ⟨κ, hκ⟩ : ∃ κ : (Bool ⊕ E) × (A ⊕ Fin 2) → Setoid (nonzero_eval_subtype T), κ = fun p =>
      if p ∈ univ.image (scaled_indicator q) then iterate_next (half_sum_def T) {.inl true}ᶜ (half_sum_def T (.inl false)) p else ⊤ :=
    ⟨_, rfl⟩
  have h_kappa_le_s : ∀ v, κ (scaled_indicator q v) = half_sum_def T v := fun v => by
    simp only [hκ]; rw [if_pos (mem_image_of_mem _ (mem_univ v))]
    rcases v with ((_ | _) | e) <;> simp [iterate_next, scaled_indicator, inl_false_le_inr h]
  have h_tower_bound_2 : ∀ p ∉ univ.image (scaled_indicator q), κ p = ⊤ := fun p hp => by simp only [hκ]; exact if_neg hp
  have hinv : ∀ p, setoid_respects_action Γ (κ p) := fun p => by
    by_cases hp : p ∈ univ.image (scaled_indicator q)
    · obtain ⟨v, -, rfl⟩ := mem_image.1 hp; rw [h_kappa_le_s]; exact instance_property_setoid_quotient_action h v
    · rw [h_tower_bound_2 p hp]; exact top_setoid_transitive_under_group
  have hsep : ∀ x x', (∀ p, κ p x x') → x = x' := fun x x' hx => fiberwise_setoid_ext fun v => by
    have := hx (scaled_indicator q v); rwa [h_kappa_le_s] at this
  have s0 : G.val (approx_of_leq_R T (encode_index_to_vector ξ (L + k q 1))) ≤ flat_evaluation G (indicator_map T) (valuation_subring_from_prime_ideal_valuation_galois_descent ξ L k ϖ) κ := by
    rw [G_val_of]
    exact monotone_under_setoid_refinement G _ fun v => Or.inr ⟨scaled_indicator q v, eq_shifted hk v, (h_kappa_le_s v).le⟩
  have s1 := general_meet_lower_bound_full G (valuation_subring_from_prime_ideal_valuation_galois_descent ξ L k ϖ) (smul_preserves_order h) (transformed_T_nonzero h.ne) hinv hsep
    (instance_property_setoid_quotient_action h (.inl false)) (instance_property2 h (.inl false)) h_tower_bound_2 (u := scaled_indicator q (.inl false))
    (mem_image_of_mem _ (mem_univ _)) (h_kappa_le_s _).le {(.inl false, .inr 0)}
  have s2 := general_meet_lower_bound_full G (valuation_subring_from_prime_ideal_valuation_galois_descent ξ L k ϖ) (smul_preserves_order h) (transformed_T_nonzero h.ne)
    (setoid_respects_action.meet_respects_action hinv (instance_property_setoid_quotient_action h (.inl false)) {(.inl false, .inr 0)})
    (fun x x' hx => hsep x x' fun p =>
      meet_refine_le_original κ {(.inl false, .inr 0)} (half_sum_def T (.inl false)) p (hx p))
    (instance_property_setoid_quotient_action h (.inl true)) (instance_property2 h (.inl true))
    (S := {(.inl false, .inr 0)} ∪ univ.image (scaled_indicator q))
    (fun p hp => by
      rw [meet_refine_on_finset_not_mem _ _ fun h' => hp (mem_union_left _ h')]
      exact h_tower_bound_2 p fun h' => hp (mem_union_right _ h'))
    (u := scaled_indicator q (.inl true)) (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))
    (by rw [meet_refine_on_finset_not_mem _ _ (by simp [scaled_indicator])]; exact (h_kappa_le_s _).le)
    (univ.image fun a => (.inl true, .inl a))
  have c1 := varpi_half_le_measure_difference (fun e => (h.range e).1) hk hL.le
  have c2 := measure_difference_lower_bound h.range h.sc_Y_nonneg_additive_combinatorics_sieve hk hL
  rw [← eq_setoid_quotient_action_4] at s1 s2
  have m1 := mul_le_mul_of_nonneg_right c1 (weight_nonneg_entropy_determinant_bounds T (.inl false))
  have double_poly_map := mul_le_mul_of_nonneg_right c2 (weight_nonneg_entropy_determinant_bounds T (.inl true))
  refine le_trans (by linarith)
    (s2.trans (antitone_in_setoid_family G _ _ fun p => le_meet_refine_greatest (le_meet_refine_greatest ?_ fun h' => ?_) fun h' => ?_))
  · simp only [hκ]; split_ifs; exacts [le_rfl, le_top]
  · rw [mem_singleton.1 h']; simp [iterate_next]
  · obtain ⟨a, -, rfl⟩ := mem_image.1 h'; exact le_rfl

theorem version_of_combined_bound (h : symmetric_function_structure T ξ Y Γ ρ) (G : Flat) (hk : boundary_crossing_structure k q ϖ) (hL : 0 < L) :
    G.val (approx_of_leq_R T (encode_index_to_vector ξ (L + k q 1))) + half_mean_width_lower k * log_fiber_cardinality T (.inl false) +
        (half_mean_width_upper k - k q 1 - eval_subst_valuation k * (Y / L) ^ 2 - eval_subst_valuation k * (ϖ / L)) * log_fiber_cardinality T (.inl true) ≤
      G.val (approx_of_leq_R (fiber_marginal_sum T A) fun p => encode_index_to_vector ξ L p.1 + k p.2) := by
  linarith [upper_bound_with_correction h G hk (L := L), combined_lower_bound_for h G hk hL]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.setoid_quotient_action
