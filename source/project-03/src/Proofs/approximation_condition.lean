module

public import Proofs.step_approximation_integrability

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space valued_lattice
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K] {Λ : chain_threshold_structure K} {M : finite_strict_complete_distance.{0} K}

namespace step_approximation_integrability

structure good_function_structure_probabilistic_independence_bounds (x : type_c Λ M) (f : ℕ) (𝔟 : integral_element_structure M) (ε : ℝ) : Prop where
  fin : 𝔟.bdd_above_condition
  of_target : join_meet_val_diff x (type_c.gen Λ f 𝔟 fin) ≤ ε
  dg : 𝔟.sup_value / Λ.Q f ≤ x.sup_value.toReal + ε

theorem good_function_structure_probabilistic_independence_bounds.mono {x : type_c Λ M} {f : ℕ} {𝔟 : integral_element_structure M} {ε ε' : ℝ} (h : good_function_structure_probabilistic_independence_bounds x f 𝔟 ε) (le : ε ≤ ε') : good_function_structure_probabilistic_independence_bounds x f 𝔟 ε' :=
  ⟨h.fin, h.of_target.trans le, h.dg.trans (add_le_add_right le _)⟩

theorem good_function_structure_probabilistic_independence_bounds.pull {x : type_c Λ M} {f : ℕ} {𝔟 : integral_element_structure M} {ε : ℝ} (h : good_function_structure_probabilistic_independence_bounds x f 𝔟 ε) : good_function_structure_probabilistic_independence_bounds x (f + 1) (𝔟.pull Λ) ε where
  fin := (𝔟.pull_scales Λ).2.1.2 h.fin
  of_target := by rw [type_c.gen_succ_pull_eq_gen_complete_lattice_valuation_rank_2 f h.fin]; exact h.of_target
  dg := by
    have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
    have hQ : (Λ.Q (f + 1) : ℝ) = Λ.q * Λ.Q f := by simp [chain_threshold_structure.Q, pow_succ']
    rw [(𝔟.pull_scales Λ).2.2, hQ, mul_div_mul_left _ _ hq]
    exact h.dg

theorem approximation_exists_eventually_step_approximation_integrability_2 {x : type_c Λ M} (hx : x.sup_value ≠ ∞) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ 𝔟, good_function_structure_probabilistic_independence_bounds x f 𝔟 ε := by
  obtain ⟨f₀, -, 𝔟, of_target, dg⟩ := type_c.approximation_by_integral_element_gaussian_theta_transformations x hx hε 0
  refine eventually_atTop.2 ⟨f₀, Nat.le_induction ⟨𝔟, of_target.1, ?_, dg⟩ fun f _ ⟨𝔠, h⟩ => ⟨_, h.pull⟩⟩
  exact (type_c.dist_le_iff_pointwise x (type_c.gen Λ f₀ 𝔟 of_target.1) ε).2 of_target.2

omit [Infinite K] in
theorem gen_const_sub_evaluates_to_sub (f : ℕ) (S : M.Sub Unit) (h) : (type_c.gen Λ f (integral_element_structure.const S) h).1 = fun _ => S :=
  funext fun _ => integral_element_structure.const_eval_eq S _

theorem approximation_condition_for_constant (f : ℕ) (S : M.Sub Unit) {ε : ℝ} (hε : 0 ≤ ε) : good_function_structure_probabilistic_independence_bounds (type_c.card_le_pow_self Λ S) f (integral_element_structure.const S) ε where
  fin := (integral_element_structure.const_bounded_density_zero S).1
  of_target := by rwa [show type_c.gen Λ f (integral_element_structure.const S) _ = type_c.card_le_pow_self Λ S from Subtype.ext (gen_const_sub_evaluates_to_sub f S _), dist_self_eq_zero_modular_lattice_metric]
  dg := by rw [(integral_element_structure.const_bounded_density_zero S).2, type_c.norm_of_trivial_submodule]; simpa using hε

theorem degree_ratio_lower_bound {x : type_c Λ M} (hx : x.sup_value ≠ ∞) {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, ∀ f 𝔡 (h : 𝔡.bdd_above_condition),
    join_meet_val_diff x (type_c.gen Λ f 𝔡 h) ≤ η → x.sup_value.toReal - ε ≤ 𝔡.sup_value / Λ.Q f := by
  have nonneg : ∀ f (𝔡 : integral_element_structure M), 0 ≤ 𝔡.sup_value / Λ.Q f := fun f 𝔡 => div_nonneg 𝔡.density_nonneg_filtration_winding_number_lattice (Λ.Q f).coe_nonneg
  rcases le_or_gt (x.sup_value.toReal - ε) 0 with h₀ | h₀
  · exact ⟨1, one_pos, fun f 𝔡 _ _ => h₀.trans (nonneg f 𝔡)⟩
  have lt : ENNReal.ofReal (x.sup_value.toReal - ε) < x.sup_value := (ENNReal.ofReal_lt_iff_lt_toReal h₀.le hx).2 (by linarith)
  obtain ⟨η, lt⟩ := lt_iSup_iff.1 lt
  obtain ⟨hη, lt⟩ := lt_iSup_iff.1 lt
  refine ⟨η, hη, fun f 𝔡 h of_target => (ENNReal.ofReal_le_ofReal_iff (nonneg f 𝔡)).1 (lt.le.trans ?_)⟩
  exact iInf₂_le_of_le f 𝔡 (iInf_le _ ⟨h, (type_c.dist_le_iff_pointwise x (type_c.gen Λ f 𝔡 h) η).1 of_target⟩)

theorem base_ring_aut_lifts {x y : type_c Λ M} (le : y ≤ x) (hx : x.sup_value ≠ ∞) (hy : y.sup_value ≠ ∞) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ f in atTop, ∀ 𝔠, good_function_structure_probabilistic_independence_bounds x f 𝔠 δ → ∃ 𝔟 ≤ 𝔠, good_function_structure_probabilistic_independence_bounds y f 𝔟 ε := by
  obtain ⟨η, hη, env⟩ := degree_ratio_lower_bound hx (ε := ε / 3) (by positivity)
  have hδ : 0 < min (ε / 3) (η / 2) := by positivity
  have δ₁ := min_le_left (ε / 3) (η / 2)
  have δ₂ := min_le_right (ε / 3) (η / 2)
  refine ⟨_, hδ, (approximation_exists_eventually_step_approximation_integrability_2 hy hδ).mono fun f ⟨𝔟, h_basis_le⟩ 𝔠 h_span_def => ?_⟩
  have both := val_pair_four_element_ineq y (type_c.gen Λ f 𝔟 h_basis_le.fin) x (type_c.gen Λ f 𝔠 h_span_def.fin)
  rw [sup_eq_right.2 le, inf_eq_left.2 le, ← type_c.gen_inf_distributes, ← type_c.gen_sup_distributes] at both
  have singleton_lift_bound := h_basis_le.of_target
  have lift_of_set_bound := h_span_def.of_target
  refine ⟨𝔟.combine_x 𝔠, fun _ => inf_le_right, h_basis_le.fin.combine_x h_span_def.fin, ?_, ?_⟩
  · linarith [symmetric_rel_nonneg x (type_c.gen Λ f (𝔟.merge_two_families 𝔠) (h_basis_le.fin.merge_two_families h_span_def.fin))]
  · have join := env f _ (h_basis_le.fin.merge_two_families h_span_def.fin)
      (by linarith [symmetric_rel_nonneg y (type_c.gen Λ f (𝔟.combine_x 𝔠) (h_basis_le.fin.combine_x h_span_def.fin))])
    have sub := div_le_div_of_nonneg_right (integral_element_structure.drop h_basis_le.fin h_span_def.fin ∅) (Λ.Q f).coe_nonneg
    rw [Finset.sum_empty, add_zero, add_div, add_div] at sub
    linarith [h_basis_le.dg, h_span_def.dg]

theorem simultaneous_approximation_on_chain (s : Finset (type_c Λ M)) (chain : IsChain (· ≤ ·) (s : Set (type_c Λ M))) (hs : ∀ x ∈ s, x.sup_value ≠ ∞)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ F : type_c Λ M → integral_element_structure M, MonotoneOn F s ∧ ∀ x ∈ s, good_function_structure_probabilistic_independence_bounds x f (F x) ε := by
  classical
  induction s using Finset.induction_on_min_value (val : type_c Λ M → ℝ) generalizing ε with
  | empty => exact .of_forall fun f => ⟨fun _ => integral_element_structure.const ⊤, monotoneOn_const, by simp⟩
  | insert y s hy low ih =>
    have hs' : ∀ x ∈ s, x.sup_value ≠ ∞ := fun x hx => hs x (Finset.mem_insert_of_mem hx)
    have fderiv_eval2_mv_polynomial : IsChain (· ≤ ·) (s : Set (type_c Λ M)) := chain.mono (by simp)
    have cmp : ∀ x ∈ insert y s, ∀ x' ∈ insert y s, val x ≤ val x' → x ≤ x' := fun x hx x' hx' h =>
      (chain.total hx hx').elim id fun h' => (val_antisymm h' h).ge
    obtain ⟨x, hx, le, least⟩ : ∃ x : type_c Λ M, x.sup_value ≠ ∞ ∧ y ≤ x ∧ ∀ f δ (F : type_c Λ M → integral_element_structure M), 0 ≤ δ →
        MonotoneOn F s → (∀ x ∈ s, good_function_structure_probabilistic_independence_bounds x f (F x) δ) → ∃ 𝔠, good_function_structure_probabilistic_independence_bounds x f 𝔠 δ ∧ ∀ x' ∈ s, 𝔠 ≤ F x' := by
      rcases s.eq_empty_or_nonempty with rfl | ne
      · exact ⟨type_c.card_le_pow_self Λ ⊤, by simp [type_c.norm_of_trivial_submodule], le_top.trans type_c.unit_submodule_map_top.ge,
          fun f δ F hδ _ _ => ⟨_, approximation_condition_for_constant f ⊤ hδ, by simp⟩⟩
      · obtain ⟨x, hx, min⟩ := s.exists_min_image val ne
        exact ⟨x, hs' x hx, cmp _ (by simp) _ (by simp [hx]) (low x hx), fun f δ F _ mono good =>
          ⟨F x, good x hx, fun x' hx' => mono hx hx' (cmp _ (by simp [hx]) _ (by simp [hx']) (min x' hx'))⟩⟩
    obtain ⟨δ, hδ, ext⟩ := base_ring_aut_lifts le hx (hs y (by simp)) hε
    filter_upwards [ext, ih fderiv_eval2_mv_polynomial hs' (lt_min hδ hε)] with f ext ⟨F, mono, good⟩
    obtain ⟨𝔠, h_span_def, below⟩ := least f δ F hδ.le mono fun x hx => (good x hx).mono (min_le_left _ _)
    obtain ⟨𝔟, h_ext, h_basis_le⟩ := ext 𝔠 h_span_def
    have sum_map_inl_x : ∀ x ∈ s, Function.update F y 𝔟 x = F x := fun x hx =>
      Function.update_of_ne (ne_of_mem_of_not_mem hx hy) _ _
    refine ⟨Function.update F y 𝔟, fun a ha b hb hab => ?_, fun a ha => ?_⟩
    · rcases Finset.mem_insert.1 ha with rfl | ha' <;> rcases Finset.mem_insert.1 hb with rfl | hb'
      · exact le_rfl
      · rw [sum_map_inl_x b hb', Function.update_self]; exact h_ext.trans (below b hb')
      · rw [hab.antisymm (cmp _ hb _ ha (low a ha'))]
      · rw [sum_map_inl_x a ha', sum_map_inl_x b hb']; exact mono ha' hb' hab
    · rcases Finset.mem_insert.1 ha with rfl | ha'
      · rwa [Function.update_self]
      · rw [sum_map_inl_x a ha']; exact (good a ha').mono (min_le_right _ _)

omit [Infinite K] in
theorem basis_leq_const_top (𝔟 : integral_element_structure M) : 𝔟 ≤ integral_element_structure.const ⊤ := fun e => le_top.trans (integral_element_structure.const_top_eval e).ge
omit [Infinite K] in
theorem const_bot_leq_basis (𝔟 : integral_element_structure M) : integral_element_structure.const ⊥ ≤ 𝔟 := fun e => (integral_element_structure.const_bot_eval e).le.trans bot_le

theorem simultaneous_approximation_chain_with_bounds (s : Finset (type_c Λ M)) (chain : IsChain (· ≤ ·) (s : Set (type_c Λ M)))
    (hs : ∀ x ∈ s, x.sup_value ≠ ∞) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ F : type_c Λ M → integral_element_structure M, MonotoneOn F s ∧
      (∀ x ∈ s, good_function_structure_probabilistic_independence_bounds x f (F x) ε) ∧ F ⊤ = integral_element_structure.const ⊤ ∧ F ⊥ = integral_element_structure.const ⊥ := by
  classical
  filter_upwards [simultaneous_approximation_on_chain s chain hs hε] with f ⟨F, mono, good⟩
  let G : type_c Λ M → integral_element_structure M := fun x => if x = ⊤ ∨ x = ⊥ then integral_element_structure.const (x.1 OnePoint.infty) else F x
  have top : G ⊤ = integral_element_structure.const ⊤ := by simp [G, type_c.top_eval_is_top_complete_lattice_valuation_rank_2]
  have bot : G ⊥ = integral_element_structure.const ⊥ := by simp [G, type_c.bot_eval_is_bot_v2]
  refine ⟨G, fun a ha b hb hab => ?_, fun a ha => ?_, top, bot⟩
  · by_cases hb' : b = ⊤
    · rw [hb', top]; exact basis_leq_const_top _
    by_cases ha' : a = ⊥
    · rw [ha', bot]; exact const_bot_leq_basis _
    have h₁ : ¬(a = ⊤ ∨ a = ⊥) := not_or.2 ⟨fun e => hb' (top_le_iff.1 (e ▸ hab)), ha'⟩
    have h₂ : ¬(b = ⊤ ∨ b = ⊥) := not_or.2 ⟨hb', fun e => ha' (le_bot_iff.1 (e ▸ hab))⟩
    simpa only [G, ite_eq_right h₁, ite_eq_right h₂] using mono ha hb hab
  · by_cases h : a = ⊤ ∨ a = ⊥
    · rcases h with rfl | rfl
      · rw [top, ← type_c.unit_submodule_map_top]; exact approximation_condition_for_constant f ⊤ hε.le
      · rw [bot, ← type_c.unit_submodule_map_bot]; exact approximation_condition_for_constant f ⊥ hε.le
    · simpa only [G, ite_eq_right h] using good a ha

end step_approximation_integrability
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
