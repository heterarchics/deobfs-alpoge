module

public import Proofs.coloring_weight_defs

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.group_action_coloring_valuation
variable {V X I P : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I]
variable (T : (V → X) → ℚ) (u : V) (c : X → I)

section section_start_23
variable (F : valuation_class_entropy_decomposition_determinant_2 P) (y : V → P) (q p : P)

theorem valuation_monotonicity_bound : F.val (mk_valuation_data_entropy_decomposition_determinant T y) ≤ F.val (mk_valuation_data_entropy_decomposition_determinant (single_level_coloring_weight T u c) (option_elim_p_y (y u) y)) := by
  have hy : option_elim_p_y (y u) y = y ∘ fun o : Option V => o.getD u := by
    ext (_ | v) <;> rfl
  rw [hy]
  exact F.entropy_factor_bound (X := fun _ => X × I) (fun o : Option V => o.getD u) _ _ (fun _ _ => 1)
    (fun _ a => (a, c a)) (fun z => by simp [single_level_coloring_weight]) y

theorem pair_function_symmetry : F.val (mk_valuation_data_entropy_decomposition_determinant (computable_binary_composition_computable_function_closure_5 T u c) (double_option_elim_q_p_y q p y)) ≤ F.val (mk_valuation_data_entropy_decomposition_determinant (computable_binary_composition_computable_function_closure_5 T u c) (double_option_elim_q_p_y p q y)) := by
  let h : Option (Option V) → Option (Option V) := fun o => o.elim (some none) fun o' => o'.elim none (some ∘ some)
  have hy : double_option_elim_q_p_y p q y = double_option_elim_q_p_y q p y ∘ h := by
    ext (_ | _ | v) <;> rfl
  rw [hy]
  exact F.entropy_factor_bound (X := fun _ => X × I) h _ _ (fun _ _ => 1) (fun _ a => a)
    (fun z => by rw [prod_const_one, one_mul]; exact if_congr and_comm rfl rfl) _

theorem convex_on_bound_with_y_u :
    F.val (mk_valuation_data_entropy_decomposition_determinant (computable_binary_composition_computable_function_closure_5 T u c) (double_option_elim_q_p_y (y u) p y)) ≤ F.val (mk_valuation_data_entropy_decomposition_determinant (single_level_coloring_weight T u c) (option_elim_p_y p y)) := by
  have hy : double_option_elim_q_p_y (y u) p y = option_elim_p_y p y ∘ fun o => o.getD (some u) := by
    ext (_ | _ | v) <;> rfl
  rw [hy, ← F.push']
  refine F.project_x (approximation_data_structure_inner_product_convergence.sub_2 (fun o a => if o = some u ∧ c (a (some (some u))).1 ≠ (a none).2 then 0 else 1)
    (fun o a => a (some o)) fun z => ?_) _
  rw [prod_eq_single (some u) (fun v _ boolean_component_weight => by simp [boolean_component_weight]) (by simp)]
  simp only [push, computable_binary_composition_computable_function_closure_5, single_level_coloring_weight, Option.getD_some, Option.getD_none, true_and, ne_eq, ite_not]
  split_ifs <;> simp_all

theorem convex_on_bound_with_p_p_y :
    F.val (mk_valuation_data_entropy_decomposition_determinant (computable_binary_composition_computable_function_closure_5 T u c) (double_option_elim_q_p_y p p y)) ≤ F.val (mk_valuation_data_entropy_decomposition_determinant (single_level_coloring_weight T u c) (option_elim_p_y p y)) := by
  have hy : double_option_elim_q_p_y p p y = option_elim_p_y p y ∘ fun o => o.getD none := by
    ext (_ | _ | v) <;> rfl
  rw [hy, ← F.push']
  refine F.project_x (approximation_data_structure_inner_product_convergence.sub_2 (fun o a => if o = none ∧ (a (some none)).2 ≠ (a none).2 then 0 else 1)
    (fun o a => a (some o)) fun z => ?_) _
  rw [prod_eq_single none (fun v _ boolean_component_weight => by simp [boolean_component_weight]) (by simp)]
  simp only [push, computable_binary_composition_computable_function_closure_5, single_level_coloring_weight, Option.getD_some, Option.getD_none, true_and, ne_eq, ite_not]
  by_cases h : c (z (some u) (some (some u))).1 = (z none (some none)).2
  · simp [h]
  · simp [h]
end section_start_23

variable (F : Flat)

theorem convex_on_composed_function {W : Type} {Y : Option W → Type} [Fintype W] [DecidableEq W] [∀ o, Fintype (Y o)]
    (S : (∀ o, Y o) → ℚ) (y : W → euclidean_plane) : ConvexOn ℝ Set.univ fun q => F.val (mk_valuation_data_entropy_decomposition_determinant S (option_elim_p_y q y)) := by
  refine ⟨convex_univ, fun q _ q' _ a b ha hb hab => ?_⟩
  have : option_elim_p_y (a • q + b • q') y = a • option_elim_p_y q y + b • option_elim_p_y q' y := by
    funext o
    rcases o with _ | v
    · rfl
    · exact (Convex.combo_self hab (y v)).symm
  simp only [this]
  exact (F.flat_convex_on_from_linear_map S).2 trivial trivial ha hb hab

theorem prime_at_least_two {y : V → euclidean_plane} {a b : euclidean_plane} (ha : a ∈ segment ℝ (y u) b) :
    F.val (mk_valuation_data_entropy_decomposition_determinant (computable_binary_composition_computable_function_closure_5 T u c) (double_option_elim_q_p_y a b y)) ≤ F.val (mk_valuation_data_entropy_decomposition_determinant (single_level_coloring_weight T u c) (option_elim_p_y b y)) :=
  ((convex_on_composed_function F (computable_binary_composition_computable_function_closure_5 T u c) (option_elim_p_y b y)).le_on_segment trivial trivial ha).trans
    (max_le (convex_on_bound_with_y_u T u c F.tovaluation_class_entropy_decomposition_determinant_2 y b) (convex_on_bound_with_p_p_y T u c F.tovaluation_class_entropy_decomposition_determinant_2 y b))

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.group_action_coloring_valuation
