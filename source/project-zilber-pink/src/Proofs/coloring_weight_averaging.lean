module

public import Proofs.coloring_weight_symmetry
import Proofs.group_action_covering

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.group_action_coloring_valuation
variable {V X I J P G : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I] [Fintype J]
  [DecidableEq J] [Group G] [MulAction G I]
variable (F : valuation_class_entropy_decomposition_determinant_3 P) (w : J → G) {T : (V → X) → ℚ} (u : V) (c : X → I) (y : V → P) (p : P)

omit [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] in
theorem nonzero_single_level_coloring_weight (h0 : T ≠ 0) : conditional_rational_weight_group_action_coloring_valuation T u c ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  refine Function.ne_iff.2 ⟨fun o => (o.elim (x u) x, c (x u)), ?_⟩
  simpa [conditional_rational_weight_group_action_coloring_valuation] using hx

theorem averaging_bound_over_index_set [Nonempty J] (A : J → Finset I)
    (hinj : ∀ j j' i, i ∈ A j → i ∈ A j' → w j • i = w j' • i → j = j') {s : ℝ}
    (h : ∀ j, conditional_rational_weight_group_action_coloring_valuation (valuation_comap_le (A j) T u c) u c ≠ 0 ∧
      s ≤ F.val (approx_of_leq_R (conditional_rational_weight_group_action_coloring_valuation (valuation_comap_le (A j) T u c) u c) (option_elim_p_y p y))) :
    s + F.g (option_elim_p_y p y) * Real.log (Fintype.card J) ≤ F.val (approx_of_leq_R (twisted_gl_map w T u c) (double_option_elim_q_p_y p p y)) := by
  have chain := F.error_bound_for_injective_evaluation (X := fun _ => X × I) (fun j => conditional_rational_weight_group_action_coloring_valuation (valuation_comap_le (A j) T u c) u c) (option_elim_p_y p y) univ
    univ_nonempty h (Classical.arbitrary J)
  have hg : (F.g fun v : (univ : Finset (Option V)) => option_elim_p_y p y v) = F.g (option_elim_p_y p y) :=
    F.entropy_range_equal (by ext b; simp)
  have hy : double_option_elim_q_p_y p p y = option_elim_p_y p y ∘ Option.join := by
    ext (_ | _ | v) <;> rfl
  rw [hg] at chain
  rw [hy]
  refine chain.trans (F.factor_bound_entropy (X := fun _ => (X × I) × J) Option.join _ _
    (fun o a => o.elim (if a.1.2 ∈ A a.2 then 1 else 0) fun v => if v = u ∧ c a.1.1 ∉ A a.2 then 0 else 1)
    (fun o a => o.elim ((a.1.1, w a.2 • a.1.2), a.2) fun _ => a) (fun z => ?_) _)
  have prod : (∏ v : V, if v = u ∧ c (z (some v)).1.1 ∉ A (z (some v)).2 then (0 : ℚ) else 1) =
      if c (z (some u)).1.1 ∈ A (z (some u)).2 then 1 else 0 := by
    rw [prod_eq_single u (fun v _ boolean_component_weight => by simp [boolean_component_weight]) (by simp)]
    simp
  rw [sum_eq_single (z (some u)).2 (fun j _ hj => ite_eq_right fun hz => hj (hz.1 _ (mem_univ _)).symm) (by simp)]
  simp only [Fintype.prod_option, Option.elim, prod, twisted_gl_map, conditional_rational_weight_group_action_coloring_valuation, valuation_comap_le, Option.join_some, Option.join_none,
    mem_univ, forall_const, Option.forall, not_true_eq_false, IsEmpty.forall_iff, and_true]
  by_cases hi : c (z (some u)).1.1 = (z none).1.2
  · by_cases hj : (z none).2 = (z (some u)).2
    · simp only [hi, hj, true_and, and_true, ite_true]
      split_ifs <;> simp
    · have := hinj (z (some u)).2 (z none).2 (z none).1.2
      simp only [hi, hj, false_and, ite_false, true_and]
      split_ifs with h₁ h₂ h₃ <;> first | exact absurd (this h₂ h₁ h₃.2).symm hj | simp
  · simp [hi]

theorem pretransitive_action_bound [Nonempty I] [MulAction.IsPretransitive G I] (hG : row_op_closed_property G T u c) (h0 : T ≠ 0) {A : Finset I}
    (hA : 2 * #Aᶜ ≤ Fintype.card I) {R : ℕ} (hR : Fintype.card I < 2 ^ R) (y' : Option V → P) :
    conditional_rational_weight_group_action_coloring_valuation (valuation_comap_le A T u c) u c ≠ 0 ∧ F.val (approx_of_leq_R (conditional_rational_weight_group_action_coloring_valuation T u c) y') - F.g y' * Real.log R ≤
      F.val (approx_of_leq_R (conditional_rational_weight_group_action_coloring_valuation (valuation_comap_le A T u c) u c) y') := by
  obtain ⟨g, κ, hκ⟩ := sub_surjective_between_bounds G hA hR
  choose r hT hc using hG
  let part (k : Fin R) := conditional_rational_weight_group_action_coloring_valuation (valuation_comap_le {i | κ i = k} T u c) u c
  have hsum : ∑ k, part k = conditional_rational_weight_group_action_coloring_valuation T u c := by
    ext z
    simp only [part, conditional_rational_weight_group_action_coloring_valuation, valuation_comap_le, Finset.sum_apply, mem_filter, mem_univ, true_and]
    split_ifs <;> simp
  have hres : ∀ k, approximation_data_structure_inner_product_convergence (part k) (conditional_rational_weight_group_action_coloring_valuation (valuation_comap_le A T u c) u c) := by
    intro k
    refine approximation_data_structure_inner_product_convergence.sub_2 (fun o a => o.elim 1 fun v => if v = u ∧ κ (c a.1) ≠ k then 0 else 1)
      (fun o a => o.elim (a.1, g k • a.2) fun v => (r (g k) v a.1, a.2)) fun z => ?_
    have prod : (∏ v : V, if v = u ∧ κ (c (z (some v)).1) ≠ k then (0 : ℚ) else 1) =
        if κ (c (z (some u)).1) = k then 1 else 0 := by
      rw [prod_eq_single u (fun v _ boolean_component_weight => by simp [boolean_component_weight]) (by simp)]
      simp
    simp only [Fintype.prod_option, Option.elim, prod, part, conditional_rational_weight_group_action_coloring_valuation, valuation_comap_le, mem_filter, mem_univ, true_and, hc,
      hT, smul_left_cancel_iff, one_mul]
    by_cases hk : κ (c (z (some u)).1) = k
    · simp [hk, hk ▸ hκ (c (z (some u)).1)]
    · simp [hk]
  have kernel_nonzero : ∑ k, part k ≠ 0 := hsum ▸ nonzero_single_level_coloring_weight u c h0
  obtain ⟨k, -, hk⟩ := exists_ne_zero_of_sum_ne_zero kernel_nonzero
  refine ⟨(hres k).equiv_nonzero_T hk, ?_⟩
  have := F.sum_beta_bound part y' (fun k _ => F.lift_zmod_equidistribution_approximation (hres k) y') kernel_nonzero
  rw [hsum, Fintype.card_fin] at this
  linarith

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.group_action_coloring_valuation
