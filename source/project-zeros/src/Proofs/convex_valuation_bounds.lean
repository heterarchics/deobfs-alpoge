module

public import Proofs.coloring_weight_symmetry

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.group_action_coloring_valuation
variable {V X I P : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I]
variable (T : (V → X) → ℚ) (u : V) (c : X → I)

section section_start_13
variable (F : valuation_class_entropy_decomposition_determinant_3 P) (y : V → P) (q p : P)

theorem val_monotone_substitution :
    F.val (mk_problem_instance T y) ≤ F.val (mk_problem_instance (conditional_rational_weight_group_action_coloring_valuation T u c) (option_elim_p_y (y u) y)) := by
  have e : option_elim_p_y (y u) y = y ∘ fun o => o.getD u := by funext o; cases o <;> rfl
  rw [e]
  exact F.factor_bound_entropy _ T _ (fun _ _ => 1) (fun _ x => (x, c x)) (fun z => by simp [conditional_rational_weight_group_action_coloring_valuation]) y

theorem val_swap_inequality :
    F.val (mk_problem_instance (iterate_reduction T u c) (double_option_elim_q_p_y q p y)) ≤ F.val (mk_problem_instance (iterate_reduction T u c) (double_option_elim_q_p_y p q y)) := by
  have e :
      double_option_elim_q_p_y p q y = double_option_elim_q_p_y q p y ∘ fun o => o.elim (some none) (·.elim none (some ∘ some)) := by
    funext o; rcases o with _ | _ | v <;> rfl
  rw [e]
  exact F.factor_bound_entropy _ _ _ (fun _ _ => 1) (fun _ x => x) (fun z => by
    simp only [iterate_reduction, prod_const_one, one_mul]; exact if_congr and_comm rfl rfl) _

theorem val_substitution_bound :
    F.val (mk_problem_instance (iterate_reduction T u c) (double_option_elim_q_p_y (y u) p y)) ≤ F.val (mk_problem_instance (conditional_rational_weight_group_action_coloring_valuation T u c) (option_elim_p_y p y)) := by
  have e : double_option_elim_q_p_y (y u) p y = option_elim_p_y p y ∘ fun o => o.elim (some u) id := by
    funext o; rcases o with _ | _ | v <;> rfl
  rw [e, ← F.push']
  refine F.factor_bound_entropy id _ _ (fun o w => if o = some u ∧ c (w (some (some u))).1 ≠ (w none).2
    then 0 else 1) (fun o w => w (some o)) (fun w => ?_) _
  rw [Fintype.prod_eq_single (some u) (fun o h => by simp [h])]
  simp only [push, iterate_reduction, conditional_rational_weight_group_action_coloring_valuation, id]
  split_ifs <;> simp_all

theorem val_self_substitution_bound :
    F.val (mk_problem_instance (iterate_reduction T u c) (double_option_elim_q_p_y p p y)) ≤ F.val (mk_problem_instance (conditional_rational_weight_group_action_coloring_valuation T u c) (option_elim_p_y p y)) := by
  have e : double_option_elim_q_p_y p p y = option_elim_p_y p y ∘ fun o => o.elim none id := by
    funext o; rcases o with _ | _ | v <;> rfl
  rw [e, ← F.push']
  refine F.factor_bound_entropy id _ _ (fun o w => if o = none ∧ (w (some none)).2 ≠ (w none).2
    then 0 else 1) (fun o w => w (some o)) (fun w => ?_) _
  rw [Fintype.prod_eq_single none (fun o h => by simp [h])]
  simp only [push, iterate_reduction, conditional_rational_weight_group_action_coloring_valuation, id]
  split_ifs <;> simp_all
end section_start_13

variable (F : Flat)

theorem convex_on_valuation {W : Type} {Y : Option W → Type} [Fintype W] [DecidableEq W]
    [∀ o, Fintype (Y o)] (S : (∀ o, Y o) → ℚ) (y : W → euclidean_plane) :
    ConvexOn ℝ Set.univ fun q => F.val (mk_problem_instance S (option_elim_p_y q y)) := by
  refine ⟨convex_univ, fun a _ b _ s t hs ht hst => ?_⟩
  have e : option_elim_p_y (s • a + t • b) y = s • option_elim_p_y a y + t • option_elim_p_y b y := by
    funext o; cases o <;> simp [Convex.combo_self hst]
  simpa only [e] using (F.flat_convex_on_val S).2 trivial trivial hs ht hst

theorem prime_at_least_two {y : V → euclidean_plane} {a b : euclidean_plane} (ha : a ∈ segment ℝ (y u) b) :
    F.val (mk_problem_instance (iterate_reduction T u c) (double_option_elim_q_p_y a b y)) ≤ F.val (mk_problem_instance (conditional_rational_weight_group_action_coloring_valuation T u c) (option_elim_p_y b y)) :=
  ((convex_on_valuation F (iterate_reduction T u c) (option_elim_p_y b y)).le_on_segment trivial trivial ha).trans
    (max_le (val_substitution_bound T u c F.tovaluation_class_entropy_decomposition_determinant_3 y b) (val_self_substitution_bound T u c F.tovaluation_class_entropy_decomposition_determinant_3 y b))

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.group_action_coloring_valuation
