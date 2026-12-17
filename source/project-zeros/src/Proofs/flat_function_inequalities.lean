module

public import Proofs.boundary_crossing_construction

@[expose] public section

set_option linter.unusedSectionVars false

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.setoid_quotient_action
open Flat (eval_subst_valuation)

theorem flat_criterion {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [∀ v, Fintype (X v)] {G : Flat} {T : (∀ v, X v) → ℚ} {y : V → euclidean_plane} {c C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (k : A → euclidean_plane),
      G.val (mk_problem_instance T y) + c * eval_subst_valuation k - C * eval_subst_valuation k ^ 2 ≤
        G.val (mk_problem_instance (fiber_marginal_sum T A) fun p => y p.1 + k p.2)) :
    flat_submodular_inequality G T y c := by
  intro A _ _ _ k
  have h0 : G.val (mk_problem_instance (fiber_marginal_sum T A) fun p => y p.1) ≤ G.val (mk_problem_instance T y) := by
    rw [G_val_of_product, G_val_of]
    exact monotone_under_setoid_refinement G _ fun p => Or.inr ⟨p.1, rfl, le_rfl⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hD : 0 < C * eval_subst_valuation k ^ 2 + 1 := by positivity
  obtain ⟨τ, g_nonzero_tau, hτ1, h_epsilon⟩ : ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ τ * (C * eval_subst_valuation k ^ 2 + 1) ≤ ε :=
    ⟨_, lt_min one_pos (div_pos hε hD), min_le_left _ _, (le_div_iff₀ hD).1 (min_le_right _ _)⟩
  have h_s_c_ne_zero := (G.flat_convex_on_val (fiber_marginal_sum T A)).2 (Set.mem_univ fun p : V × A => y p.1)
    (Set.mem_univ fun p : V × A => y p.1 + k p.2) (sub_nonneg.2 hτ1) g_nonzero_tau.le (sub_add_cancel 1 τ)
  have hy : ((1 - τ) • fun p : V × A => y p.1) + (τ • fun p : V × A => y p.1 + k p.2) =
      fun p => y p.1 + τ • k p.2 := by
    funext p; simp only [Pi.add_apply, Pi.smul_apply]; module
  simp only [hy, smul_eq_mul] at h_s_c_ne_zero
  have hk := h A fun a => τ • k a
  rw [smul_indexed_norm_entropy_fiber k g_nonzero_tau.le] at hk
  nlinarith [mul_le_mul_of_nonneg_left h0 (sub_nonneg.2 hτ1)]

variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)]
  {T : (∀ v, X v) → ℚ} {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

theorem flat_upper_bound (h : symmetric_function_structure T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 1 ≤ L) :
    G.val (mk_problem_instance T (encode_index_to_vector ξ L)) ≤ (L - 1) * log_fiber_cardinality T (.inl true) + log_fiber_cardinality T (.inl false) +
      integrated_entropy_bound T ξ + log_fiber_cardinality T (.inl false) * Y ^ 2 / 4 := by
  have hy : Function.update (encode_index_to_vector ξ 1) (.inl true) !₂[0, L] = encode_index_to_vector ξ L := by
    funext v; rcases v with (_ | _) | e <;> simp [encode_index_to_vector]
  classical
  have hm := G.move T (encode_index_to_vector ξ 1) (.inl true) !₂[0, L]
    {a : X (.inl true) | ∃ x, T x ≠ 0 ∧ x (.inl true) = a}
    fun x hx => Finset.mem_filter.2 ⟨Finset.mem_univ _, x, hx, rfl⟩
  have hd : dist (encode_index_to_vector ξ 1 (.inl true)) !₂[0, L] = L - 1 := by
    rw [EuclideanSpace.dist_eq]
    simp [encode_index_to_vector, Fin.sum_univ_two]
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
  rw [hy, G.dist_eq_3, hd] at hm
  change _ ≤ _ + log_fiber_cardinality T (.inl true) * (L - 1) at hm
  have opaque_X_property_from_group_data := main_cost_upper_bound_setoid_quotient_action h G one_pos
  norm_num at opaque_X_property_from_group_data
  linarith

private theorem flat_convexity_inequality (G : Flat) {L η : ℝ} (hL : 0 < L) (hη : 0 ≤ η) :
    (L / 2 + η) * G.val (mk_problem_instance T (encode_index_to_vector ξ L)) ≤
      η * G.val (mk_problem_instance T (encode_index_to_vector ξ (L / 2))) + L / 2 * G.val (mk_problem_instance T (encode_index_to_vector ξ (L + η))) := by
  have hs : 0 < L / 2 + η := by linarith
  have h_s_c_ne_zero := (G.flat_convex_on_val T).2 (Set.mem_univ (encode_index_to_vector ξ (L / 2)))
    (Set.mem_univ (encode_index_to_vector ξ (L + η))) (div_nonneg hη hs.le)
    (div_nonneg (by linarith : (0 : ℝ) ≤ L / 2) hs.le) (by field_simp <;> ring)
  have hy : (η / (L / 2 + η)) • encode_index_to_vector ξ (L / 2) +
      (L / 2 / (L / 2 + η)) • encode_index_to_vector ξ (L + η) = encode_index_to_vector ξ L := by
    funext v; ext i
    rcases v with (_ | _) | e <;> fin_cases i <;> simp [encode_index_to_vector] <;> field_simp <;> ring
  simp only [hy, smul_eq_mul, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hs] at h_s_c_ne_zero
  linarith

section sum
variable (h : symmetric_function_structure T ξ Y Γ ρ) (G : Flat) {L D δ Q : ℝ} (hL : 2 ≤ L)
  (fiber_card_bound : log_fiber_cardinality T (.inl false) ≤ log_fiber_cardinality T (.inl true) + δ) (hQ : ∀ s, log_fiber_cardinality T (.inl s) * Y ^ 2 ≤ Q)
  (hf : L * log_fiber_cardinality T (.inl true) + integrated_entropy_bound T ξ - D ≤ G.val (mk_problem_instance T (encode_index_to_vector ξ L)))
include h hL hQ hf

include fiber_card_bound in
private theorem flat_monotonicity_lower_bound {η : ℝ} (hη : 0 ≤ η) :
    G.val (mk_problem_instance T (encode_index_to_vector ξ L)) + (log_fiber_cardinality T (.inl true) - 2 * ((D + δ + Q / 4) / L)) * η ≤
      G.val (mk_problem_instance T (encode_index_to_vector ξ (L + η))) := by
  have hc := flat_convexity_inequality (T := T) (ξ := ξ) (L := L) G (by linarith) hη
  have ho := flat_upper_bound h G (L := L / 2) (by linarith)
  have e : L / 2 * (2 * ((D + δ + Q / 4) / L)) * η = (D + δ + Q / 4) * η := by
    field_simp <;> ring
  refine le_of_mul_le_mul_left ?_ (by linarith : (0 : ℝ) < L / 2)
  nlinarith [hQ false]

private theorem height_inequality_Q (h_log_height_nonneg_2 : 0 ≤ Q) :
    log_fiber_cardinality T (.inl true) - (D + Q / 8) / L ≤ log_fiber_cardinality T (.inl false) := by
  have l_pos : 0 < L := by linarith
  have hi := main_cost_upper_bound_setoid_quotient_action h G l_pos
  have h1 : log_fiber_cardinality T (.inl false) * Y ^ 2 / (4 * L) ≤ Q / 8 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith [hQ false, mul_nonneg (sub_nonneg.2 hL) h_log_height_nonneg_2]
  by_contra hc
  have := mul_lt_mul_of_pos_left (not_le.1 hc) l_pos
  linarith [div_mul_cancel₀ (D + Q / 8) l_pos.ne']

include fiber_card_bound in
private theorem flat_quadratic_lower_bound (hD : 0 ≤ D) (hδ : 0 ≤ δ) {A : Type} [Fintype A] [DecidableEq A]
    {k : A → euclidean_plane} {q : A} {ϖ : ℝ} (hk : boundary_crossing_structure k q ϖ) (ideal_restriction_norm_bound : ∃ a, k a 1 = 0) :
    G.val (mk_problem_instance T (encode_index_to_vector ξ L)) + (log_fiber_cardinality T (.inl true) - 4 * (D + δ + Q) / L) * eval_subst_valuation k -
        log_fiber_cardinality T (.inl true) / L * eval_subst_valuation k ^ 2 ≤
      G.val (mk_problem_instance (fiber_marginal_sum T A) fun p => encode_index_to_vector ξ L p.1 + k p.2) := by
  obtain ⟨a, ha⟩ := ideal_restriction_norm_bound
  obtain ⟨b, hb⟩ := hk.left
  have l_pos : 0 < L := by linarith
  have ho := weight_nonneg_entropy_determinant_bounds T (.inl true)
  have h_log_height_nonneg_2 := (mul_nonneg ho (sq_nonneg Y)).trans (hQ true)
  have hV := nonneg_indexed_norm_entropy_fiber_4 k
  have hd : ∀ i j n, k i n - k j n ≤ eval_subst_valuation k := fun i j n => by
    rw [eq_range]
    exact (le_abs_self _).trans ((PiLp.dist_apply_le _ _ n).trans
      (dist_le_diameter_indexed_norm_entropy_fiber_3 (Set.finite_range k).isBounded ⟨i, rfl⟩ ⟨j, rfl⟩))
  have one_mem_v : k q 1 ≤ eval_subst_valuation k := by linarith [hd q a 1]
  have h_varpi_le_eval : ϖ ≤ eval_subst_valuation k := by linarith [hd q b 0, hk.right]
  have hwV : half_mean_width_lower k ≤ eval_subst_valuation k := by linarith [perimeter_plus_area_equals_mean_sup_projection k, max_component_ge_first_coord k q, (hk.box q).2.2]
  have parameter_bundle_sections : (half_mean_width_upper k + half_mean_width_lower k) * log_fiber_cardinality T (.inl true) = eval_subst_valuation k * log_fiber_cardinality T (.inl true) := by
    rw [perimeter_plus_area_equals_mean_sup_projection]
  have hY : (Y / L) ^ 2 * log_fiber_cardinality T (.inl true) ≤ Q / L / 2 := by
    rw [div_div, div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (pow_pos l_pos 2) (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right (hQ true) (by linarith : (0 : ℝ) ≤ L * 2),
      mul_nonneg (mul_nonneg l_pos.le (sub_nonneg.2 hL)) h_log_height_nonneg_2]
  linarith [version_of_combined_bound h G hk l_pos, flat_monotonicity_lower_bound h G hL fiber_card_bound hQ hf (hk.box q).2.2,
    mul_le_mul_of_nonneg_left (height_inequality_Q h G hL hQ hf h_log_height_nonneg_2) (by linarith [max_neg_component_ge_neg_coord k a] : 0 ≤ half_mean_width_lower k),
    mul_le_mul_of_nonneg_left hwV (div_nonneg (by linarith : 0 ≤ D + Q / 8) l_pos.le),
    mul_le_mul_of_nonneg_left one_mem_v (div_nonneg (by linarith : 0 ≤ D + δ + Q / 4) l_pos.le),
    mul_le_mul_of_nonneg_left hY hV,
    mul_le_mul_of_nonneg_left h_varpi_le_eval (mul_nonneg (div_nonneg ho l_pos.le) hV),
    mul_nonneg (div_nonneg (by linarith : 0 ≤ D + 2 * δ + 23 * Q / 8) l_pos.le) hV,
    show eval_subst_valuation k * (ϖ / L) * log_fiber_cardinality T (.inl true) = log_fiber_cardinality T (.inl true) / L * eval_subst_valuation k * ϖ by ring,
    show 4 * (D + δ + Q) / L * eval_subst_valuation k = 2 * ((D + δ + Q / 4) / L) * eval_subst_valuation k + (D + Q / 8) / L * eval_subst_valuation k +
      eval_subst_valuation k * (Q / L / 2) + (D + 2 * δ + 23 * Q / 8) / L * eval_subst_valuation k by ring]

include fiber_card_bound in
theorem flat_submodular_inequality_with_shifted_parameter (hD : 0 ≤ D) (hδ : 0 ≤ δ) :
    flat_submodular_inequality G T (encode_index_to_vector ξ L) (log_fiber_cardinality T (.inl true) - 4 * (D + δ + Q) / L) := by
  refine flat_criterion (C := log_fiber_cardinality T (.inl true) / L)
    (div_nonneg (weight_nonneg_entropy_determinant_bounds _ _) (by linarith)) fun A _ _ _ k => ?_
  obtain ⟨q, hq⟩ := Finite.exists_max fun a => k a 0
  obtain ⟨b, hb⟩ := Finite.exists_min fun a => k a 0
  obtain ⟨m, hm⟩ := Finite.exists_min fun a => k a 1
  have hs := flat_quadratic_lower_bound h G hL fiber_card_bound hQ hf hD hδ (k := fun a => k a + !₂[-k q 0, -k m 1]) (q := q)
    (ϖ := k q 0 - k b 0) ⟨fun a => ⟨by simp; linarith [hb a], by simp; linarith [hq a],
      by simp; linarith [hm a]⟩, ⟨b, by simp; ring⟩, by simp⟩ ⟨m, by simp⟩
  have ht := G.flat_val_translation_invariant (mk_problem_instance (fiber_marginal_sum T A) fun p => encode_index_to_vector ξ L p.1 + k p.2) !₂[-k q 0, -k m 1]
  change G.val (mk_problem_instance (fiber_marginal_sum T A) fun p => encode_index_to_vector ξ L p.1 + k p.2 + _) = _ at ht
  simp only [add_assoc] at ht
  rwa [translation_invariant_indexed_norm_entropy_fiber, ht] at hs

end sum

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.setoid_quotient_action
