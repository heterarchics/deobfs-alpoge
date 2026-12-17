module

public import Proofs.boundary_crossing_width

@[expose] public section

set_option linter.unusedSectionVars false

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.setoid_quotient_action
open Flat (eval_subst_valuation)

theorem flat_val_quadratic_bound {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [Nonempty V] [∀ v, Fintype (X v)]
    {G : Flat} {T : (∀ v, X v) → ℚ} {y : V → euclidean_plane} {c C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (k : A → euclidean_plane),
      G.val (mk_valuation_data_entropy_decomposition_determinant T y) + c * eval_subst_valuation k - C * eval_subst_valuation k ^ 2 ≤ G.val (mk_valuation_data_entropy_decomposition_determinant (fiber_marginal_sum T A) fun p => y p.1 + k p.2)) :
    flat_submodular_inequality G T y c := by
  intro A _ _ _ k
  have start : G.val (mk_valuation_data_entropy_decomposition_determinant (fiber_marginal_sum T A) fun p => y p.1) ≤ G.val (mk_valuation_data_entropy_decomposition_determinant T y) := by
    rw [g_val_product, g_val_eq]
    exact flat_evaluation_anti_mono G _ fun p => .inr ⟨p.1, rfl, le_rfl⟩
  have key : ∀ τ : ℝ, 0 < τ → τ ≤ 1 → G.val (mk_valuation_data_entropy_decomposition_determinant T y) + c * eval_subst_valuation k ≤
      G.val (mk_valuation_data_entropy_decomposition_determinant (fiber_marginal_sum T A) fun p => y p.1 + k p.2) + τ * (C * eval_subst_valuation k ^ 2) := fun τ h0 h1 => by
    have conv := (G.flat_convex_on_from_linear_map (fiber_marginal_sum T A)).2 (Set.mem_univ fun p => y p.1) (Set.mem_univ fun p => y p.1 + k p.2)
      (sub_nonneg.2 h1) h0.le (sub_add_cancel 1 τ)
    have e : ((1 - τ) • fun p : V × A => y p.1) + (τ • fun p : V × A => y p.1 + k p.2) =
        fun p => y p.1 + τ • k p.2 := by
      funext p
      simp only [Pi.add_apply, Pi.smul_apply]
      module
    have small := h A fun a => τ • k a
    rw [length_scaling k h0.le] at small
    simp only [e, smul_eq_mul] at conv
    refine le_of_mul_le_mul_left ?_ h0
    nlinarith [mul_le_mul_of_nonneg_left start (sub_nonneg.2 h1)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hpos : 0 < C * eval_subst_valuation k ^ 2 + 1 := by positivity
  refine (key (min 1 (ε / (C * eval_subst_valuation k ^ 2 + 1))) (lt_min one_pos (div_pos hε hpos)) (min_le_left ..)).trans ?_
  have h1 := (le_div_iff₀ hpos).1 (min_le_right 1 (ε / (C * eval_subst_valuation k ^ 2 + 1)))
  linarith [lt_min one_pos (div_pos hε hpos)]

variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ}
  {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

theorem flat_val_scaled_upper_bound (h : symmetric_function_structure T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 1 ≤ L) :
    G.val (mk_valuation_data_entropy_decomposition_determinant T (encode_index_to_vector ξ L)) ≤ (L - 1) * log_fiber_cardinality T (.inl true) + log_fiber_cardinality T (.inl false) + integrated_entropy_bound T ξ +
      log_fiber_cardinality T (.inl false) * Y ^ 2 / 4 := by
  classical
  have move := G.move T (encode_index_to_vector ξ 1) (.inl true) !₂[0, L] {a | ∃ x, T x ≠ 0 ∧ x (.inl true) = a}
    fun x hx => mem_filter.2 ⟨mem_univ _, x, hx, rfl⟩
  have e : Function.update (encode_index_to_vector ξ 1) (.inl true) !₂[0, L] = encode_index_to_vector ξ L := by
    funext v
    rcases v with (_ | _) | e <;> simp [encode_index_to_vector]
  have hd : dist (encode_index_to_vector ξ 1 (.inl true)) !₂[0, L] = L - 1 := by
    simp [encode_index_to_vector, EuclideanSpace.dist_eq, Real.dist_eq, Real.sqrt_sq_eq_abs, abs_of_nonpos (sub_nonpos.2 hL)]
  rw [e, G.dist_eq_2, hd] at move
  have opaque_X_property_from_group_data := flat_val_upper_bound_setoid_quotient_action h G one_pos
  unfold log_fiber_cardinality at opaque_X_property_from_group_data ⊢
  linarith

private theorem flat_val_convexity_inequality (G : Flat) {L η : ℝ} (hL : 0 < L) (hη : 0 ≤ η) :
    (L / 2 + η) * G.val (mk_valuation_data_entropy_decomposition_determinant T (encode_index_to_vector ξ L)) ≤
      η * G.val (mk_valuation_data_entropy_decomposition_determinant T (encode_index_to_vector ξ (L / 2))) + L / 2 * G.val (mk_valuation_data_entropy_decomposition_determinant T (encode_index_to_vector ξ (L + η))) := by
  have hs : 0 < L / 2 + η := by positivity
  have conv := (G.flat_convex_on_from_linear_map T).2 (Set.mem_univ (encode_index_to_vector ξ (L / 2))) (Set.mem_univ (encode_index_to_vector ξ (L + η)))
    (div_nonneg hη hs.le) (div_nonneg (half_pos hL).le hs.le) (by field_simp; ring)
  have e : (η / (L / 2 + η)) • encode_index_to_vector ξ (L / 2) + (L / 2 / (L / 2 + η)) • encode_index_to_vector ξ (L + η) =
      encode_index_to_vector ξ L := by
    ext ((_ | _) | e) i <;> fin_cases i <;> simp [encode_index_to_vector] <;> field_simp <;> ring
  simp only [e, smul_eq_mul] at conv
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hs] at conv
  linarith

section sum
variable (h : symmetric_function_structure T ξ Y Γ ρ) (G : Flat) {L D δ Q : ℝ} (hL : 2 ≤ L)
  (fiber_card_bound_2 : log_fiber_cardinality T (.inl false) ≤ log_fiber_cardinality T (.inl true) + δ) (hQ : ∀ s, log_fiber_cardinality T (.inl s) * Y ^ 2 ≤ Q)
  (hf : L * log_fiber_cardinality T (.inl true) + integrated_entropy_bound T ξ - D ≤ G.val (mk_valuation_data_entropy_decomposition_determinant T (encode_index_to_vector ξ L)))
include h hL hQ hf

include fiber_card_bound_2 in
private theorem flat_val_monotone_increment {η : ℝ} (hη : 0 ≤ η) :
    G.val (mk_valuation_data_entropy_decomposition_determinant T (encode_index_to_vector ξ L)) + (log_fiber_cardinality T (.inl true) - 2 * ((D + δ + Q / 4) / L)) * η ≤
      G.val (mk_valuation_data_entropy_decomposition_determinant T (encode_index_to_vector ξ (L + η))) := by
  have l_pos : 0 < L := by linarith
  have sup_icIci_family : G.val (mk_valuation_data_entropy_decomposition_determinant T (encode_index_to_vector ξ (L / 2))) ≤
      G.val (mk_valuation_data_entropy_decomposition_determinant T (encode_index_to_vector ξ L)) - L / 2 * log_fiber_cardinality T (.inl true) + L * ((D + δ + Q / 4) / L) := by
    rw [mul_div_cancel₀ _ l_pos.ne']
    linarith [flat_val_scaled_upper_bound h G (L := L / 2) (by linarith), hQ false]
  refine le_of_mul_le_mul_left ?_ (half_pos l_pos)
  linarith [flat_val_convexity_inequality (T := T) (ξ := ξ) G l_pos hη, mul_le_mul_of_nonneg_left sup_icIci_family hη]

private theorem evaluation_difference_bound_setoid_quotient_action (h_log_height_nonneg_2 : 0 ≤ Q) : log_fiber_cardinality T (.inl true) - (D + Q / 8) / L ≤ log_fiber_cardinality T (.inl false) := by
  have l_pos : 0 < L := by linarith
  have h1 : log_fiber_cardinality T (.inl false) * Y ^ 2 / (4 * L) ≤ Q / 8 :=
    div_le_div₀ h_log_height_nonneg_2 (hQ false) (by norm_num) (by linarith)
  rw [sub_le_comm, le_div_iff₀ l_pos]
  linarith [flat_val_upper_bound_setoid_quotient_action h G l_pos]

include fiber_card_bound_2 in
private theorem flat_val_quadratic_estimate (hD : 0 ≤ D) (hδ : 0 ≤ δ) {A : Type} [Fintype A] [DecidableEq A] {k : A → euclidean_plane} {q : A}
    {ϖ : ℝ} (hk : boundary_crossing_structure k q ϖ) (ideal_restriction_norm_bound : ∃ a, k a 1 = 0) :
    G.val (mk_valuation_data_entropy_decomposition_determinant T (encode_index_to_vector ξ L)) + (log_fiber_cardinality T (.inl true) - 4 * (D + δ + Q) / L) * eval_subst_valuation k -
        log_fiber_cardinality T (.inl true) / L * eval_subst_valuation k ^ 2 ≤ G.val (mk_valuation_data_entropy_decomposition_determinant (fiber_marginal_sum T A) fun p => encode_index_to_vector ξ L p.1 + k p.2) := by
  have l_pos : 0 < L := by linarith
  have hout := entropy_nonneg_entropy_determinant_bounds T (.inl true)
  have h_log_height_nonneg_2 : 0 ≤ Q := (mul_nonneg hout (sq_nonneg Y)).trans (hQ true)
  have hη := (hk.box q).2.2
  have hsplit := diameter_add_decomposition k
  have bound_monotone_exponent := max_x_component_bound k q
  have ideal_restriction_norm_bound : 0 ≤ half_mean_width_lower k := by simpa [ideal_restriction_norm_bound.choose_spec] using max_neg_x_component_bound k ideal_restriction_norm_bound.choose
  have hV := nonneg_indexed_norm_entropy_fiber_2 k
  have hϖ : ϖ ≤ eval_subst_valuation k := by
    obtain ⟨a, ha⟩ := hk.left
    have h1 := PiLp.dist_apply_le (k q) (k a) 0
    rw [hk.right, ha, Real.dist_eq, zero_sub, neg_neg, abs_of_nonneg hk.nonneg_s] at h1
    exact h1.trans (schmidt_bound_equals_mean_width_of_range k ▸ dist_le_diameter_indexed_norm_entropy_fiber_2 (Set.finite_range k).isBounded ⟨q, rfl⟩ ⟨a, rfl⟩)
  have e1 : (D + δ + Q / 4) / L * k q 1 ≤ (D + δ + Q / 4) / L * eval_subst_valuation k := by gcongr; linarith
  have e2 : (D + Q / 8) / L * half_mean_width_lower k ≤ (D + Q / 8) / L * eval_subst_valuation k := by gcongr; linarith
  have eval_rename_sum_inr_eq_aeval_map : eval_subst_valuation k * (Y / L) ^ 2 * log_fiber_cardinality T (.inl true) ≤ Q / 2 / L * eval_subst_valuation k := by
    have : log_fiber_cardinality T (.inl true) * Y ^ 2 / L / L ≤ Q / 2 / L := by gcongr; exact hQ true
    calc _ = log_fiber_cardinality T (.inl true) * Y ^ 2 / L / L * eval_subst_valuation k := by ring
      _ ≤ _ := by gcongr
  have bounded_rational_projection_with_lifting_main_implication_chains : eval_subst_valuation k * (ϖ / L) * log_fiber_cardinality T (.inl true) ≤ log_fiber_cardinality T (.inl true) / L * eval_subst_valuation k ^ 2 :=
    calc _ ≤ eval_subst_valuation k * (eval_subst_valuation k / L) * log_fiber_cardinality T (.inl true) := by gcongr
      _ = _ := by ring
  have total : (2 * ((D + δ + Q / 4) / L) + (D + Q / 8) / L + Q / 2 / L) * eval_subst_valuation k ≤ 4 * (D + δ + Q) / L * eval_subst_valuation k := by
    have : 2 * ((D + δ + Q / 4) / L) + (D + Q / 8) / L + Q / 2 / L = (3 * D + 2 * δ + 9 * Q / 8) / L := by ring
    rw [this]
    gcongr
    linarith
  have eval_split_eq : eval_subst_valuation k * log_fiber_cardinality T (.inl true) = (half_mean_width_upper k + half_mean_width_lower k) * log_fiber_cardinality T (.inl true) := by rw [hsplit]
  linarith [combined_bound_G_val h G hk l_pos, flat_val_monotone_increment h G hL fiber_card_bound_2 hQ hf hη,
    mul_le_mul_of_nonneg_left (evaluation_difference_bound_setoid_quotient_action h G hL hQ hf h_log_height_nonneg_2) ideal_restriction_norm_bound]

include fiber_card_bound_2 in
theorem flat_val_quadratic_bound_conclusion (hD : 0 ≤ D) (hδ : 0 ≤ δ) :
    flat_submodular_inequality G T (encode_index_to_vector ξ L) (log_fiber_cardinality T (.inl true) - 4 * (D + δ + Q) / L) := by
  refine flat_val_quadratic_bound (C := log_fiber_cardinality T (.inl true) / L) (div_nonneg (entropy_nonneg_entropy_determinant_bounds ..) (by linarith))
    fun A _ _ _ k => ?_
  obtain ⟨q, hq⟩ := Finite.exists_max fun a => k a 0
  obtain ⟨l, hl⟩ := Finite.exists_min fun a => k a 0
  obtain ⟨b, hb⟩ := Finite.exists_min fun a => k a 1
  let c : euclidean_plane := !₂[-k q 0, -k b 1]
  have hk : boundary_crossing_structure (fun a => k a + c) q (k q 0 - k l 0) :=
    ⟨fun a => by simp [c, hq a, hl a, hb a], ⟨l, by simp [c]; ring⟩, by simp [c]⟩
  have h1 := flat_val_quadratic_estimate h G hL fiber_card_bound_2 hQ hf hD hδ hk ⟨b, by simp [c]⟩
  have h2 := G.flat_val_invariant_under_constant_shift (mk_valuation_data_entropy_decomposition_determinant (fiber_marginal_sum T A) fun p => encode_index_to_vector ξ L p.1 + k p.2) c
  simp only [length_translation_invariant, ← add_assoc] at h1
  exact h1.trans h2.le

end sum

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.setoid_quotient_action
