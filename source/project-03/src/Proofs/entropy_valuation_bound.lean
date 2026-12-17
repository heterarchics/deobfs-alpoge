module

public import Proofs.coloring_weight_defs

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.group_action_coloring_valuation
variable {V X I J P G : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I] [Fintype J]
  [DecidableEq J] [Group G] [MulAction G I]

theorem conditional_sum_reindex {W Y M : Type} [Fintype W] [DecidableEq W] [Fintype Y] [Fintype M] [DecidableEq M]
    (S : (W → Y) → ℚ) (j : (W → Y) → M) (q : W) :
    approximation_data_structure_inner_product_convergence S fun z : W → Y × M => if j (fun v => (z v).1) = (z q).2 then S fun v => (z v).1 else 0 := by
  have h := approximation_data_structure_inner_product_convergence.weighted_sum_eq (X := fun _ : W => Y) q (fun _ _ => 1) fun (t : M) x => if j x = t then S x else 0
  convert h using 2 with z z
  · simp
  · rfl

theorem indicator_constant_on_erase {W M : Type} [Fintype W] [DecidableEq W] [DecidableEq M] {p u : W} (hu : u ≠ p) (z : W → M) :
    constant_on_finset_indicator (univ.erase p) z = if ∀ a, a ≠ p → z a = z u then 1 else 0 := by
  have key : (∀ a ∈ univ.erase p, ∀ b ∈ univ.erase p, z a = z b) ↔ ∀ a, a ≠ p → z a = z u := by
    refine ⟨fun h a ha => h a (by simpa) u (by simpa), fun h a ha b hb => ?_⟩
    rw [h a (ne_of_mem_erase ha), h b (ne_of_mem_erase hb)]
  simp only [constant_on_finset_indicator, key]

variable (F : valuation_class_entropy_decomposition_determinant_2 P) (w : J → G) (T : (V → X) → ℚ) (u : V) (c : X → I) (y : V → P) (q p : P)

theorem val_bound_with_galois_correction (o : Option (Option V)) {b : P}
    (h : (Set.range fun v : (univ.erase o : Finset _) => double_option_elim_q_p_y q p y v) = Set.range (option_elim_p_y b y)) :
    F.val (mk_valuation_data_entropy_decomposition_determinant (add_params (computable_binary_composition_computable_function_closure_5 T u c) (constant_on_finset_indicator (A := J) (univ.erase o))) (double_option_elim_q_p_y q p y)) ≤
      F.val (mk_valuation_data_entropy_decomposition_determinant (computable_binary_composition_computable_function_closure_5 T u c) (double_option_elim_q_p_y q p y)) + F.g (option_elim_p_y b y) * Real.log (Fintype.card J) := by
  refine (F.dual_scalar_mul_le ..).trans (le_of_eq ?_)
  rw [F.val_subset_eq_g_times_log_card, F.g_eq_of_range_eq h]

theorem val_bound_simplified :
    F.val (mk_valuation_data_entropy_decomposition_determinant (scale_lattice_mod_M w T u c) (double_option_elim_q_p_y q p y)) ≤
      F.val (mk_valuation_data_entropy_decomposition_determinant (computable_binary_composition_computable_function_closure_5 T u c) (double_option_elim_q_p_y q p y)) + F.g (option_elim_p_y q y) * Real.log (Fintype.card J) := by
  refine le_trans (F.project_x ((conditional_sum_reindex _ (fun z => (z (some (some u))).2) none).trans ?_) _)
    (val_bound_with_galois_correction F T u c y q p (some none) ?_)
  · refine approximation_data_structure_inner_product_convergence.sub' (fun o a => o.elim ((a.1.1.1, (w a.2)⁻¹ • a.1.1.2), a.2) fun _ => a.1) fun z => ?_
    simp only [add_params, scale_lattice_mod_M, computable_binary_composition_computable_function_closure_5, indicator_constant_on_erase (u := some (some u)) (p := some none) (by simp), Option.elim,
      Option.forall, ne_eq, reduceCtorEq, not_false_eq_true, forall_const, not_true_eq_false, IsEmpty.forall_iff,
      true_and, Option.some.injEq, eq_inv_smul_iff]
    by_cases h : (z (some (some u))).1.2 = (z none).2
    · by_cases hj : ∀ v, (z (some (some v))).1.2 = (z (some (some u))).1.2
      · simp only [← h, hj, implies_true, and_self, ite_true, true_and, mul_one]
      · simp [hj]
    · simp [h, Ne.symm h]
  · ext b
    simp [Option.exists]

theorem entropy_bound_with_log_card_group_action_coloring_valuation (hG : row_op_closed_property G T u c) :
    F.val (mk_valuation_data_entropy_decomposition_determinant (scale_lattice_mod_M w T u c) (double_option_elim_q_p_y q p y)) ≤
      F.val (mk_valuation_data_entropy_decomposition_determinant (computable_binary_composition_computable_function_closure_5 T u c) (double_option_elim_q_p_y q p y)) + F.g (option_elim_p_y p y) * Real.log (Fintype.card J) := by
  choose r hT hc using hG
  refine le_trans (F.project_x ((conditional_sum_reindex _ (fun z => (z (some (some u))).2) (some none)).trans ?_) _)
    (val_bound_with_galois_correction F T u c y q p none ?_)
  · refine approximation_data_structure_inner_product_convergence.sub' (fun o a => o.elim a.1 fun o' => o'.elim ((a.1.1.1, w a.2 • a.1.1.2), a.2)
      fun v => ((r (w a.1.2) v a.1.1.1, a.1.1.2), a.1.2)) fun z => ?_
    simp only [add_params, scale_lattice_mod_M, computable_binary_composition_computable_function_closure_5, indicator_constant_on_erase (u := some (some u)) (p := none) (by simp), Option.elim,
      Option.forall, ne_eq, reduceCtorEq, not_false_eq_true, forall_const, not_true_eq_false, IsEmpty.forall_iff,
      true_and, hc]
    by_cases h : (z (some (some u))).1.2 = (z (some none)).2
    · by_cases hj : ∀ v, (z (some (some v))).1.2 = (z (some (some u))).1.2
      · simp only [← h, hj, hT, smul_left_cancel_iff, implies_true, and_self, ite_true, true_and, mul_one]
      · simp [hj]
    · simp [h, Ne.symm h]
  · ext b
    simp [Option.exists]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.group_action_coloring_valuation
