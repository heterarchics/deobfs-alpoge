module

public import Proofs.entropy_functional_bounds
public import Proofs.mean_width_properties
import Proofs.linear_increment_bounds
import Proofs.flat_valuation_inequality

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
open Flat (eval_subst_valuation)
open group_action_coloring_valuation
variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]

omit [∀ v, Fintype (X v)] in
private theorem function_agrees_on_finite_support {T : (∀ v, X v) → ℚ} {S : Finset V}
    (hS : ∀ v ∉ S, ∀ x a, T (Function.update x v a) = T x) {x x' : ∀ v, X v}
    (h : ∀ v ∈ S, x v = x' v) : T x = T x' := by
  have key (D : Finset V) : Disjoint D S → T (D.piecewise x' x) = T x := by
    induction D using Finset.induction_on with
    | empty => simp
    | insert a D _ ih =>
      rw [disjoint_insert_left, piecewise_insert]; exact fun hD => (hS a hD.1 _ _).trans (ih hD.2)
  rw [← key Sᶜ disjoint_compl_left]
  congr 1 with v; by_cases boolean_component_weight : v ∈ S <;> simp [boolean_component_weight, h]

theorem flat_function_value_inequality (F : Flat) {G I : Type} [Group G] [Fintype I] [DecidableEq I] [MulAction G I]
    [MulAction.IsPretransitive G I] (ρ : ∀ v, G →* Equiv.Perm (X v)) (T : (∀ v, X v) → ℚ)
    (h0 : T ≠ 0) (hT : ∀ g x, T (fun v => ρ v g (x v)) = T x) (S : Finset V)
    (hS : ∀ v ∉ S, ∀ x a, T (Function.update x v a) = T x) {u : V} (hu : u ∈ S)
    (c : ∀ v, X v → I) (hc : ∀ g x, c u (ρ u g x) = g • c u x) (y : V → euclidean_plane) (q : V) :
    F.val (mk_problem_instance T y) + ((eval_subst_valuation fun v : (insert q S : Finset V) => y v) - eval_subst_valuation fun v : S => y v) *
      Real.log (Fintype.card I) ≤ F.val (mk_problem_instance (conditional_labeling_weight {u} q c T) y) := by
  obtain ⟨x₀, hx₀⟩ : ∃ x, T x ≠ 0 := by by_contra! e; exact h0 (funext e)
  have : Nonempty I := ⟨c u (x₀ u)⟩
  have : Nonempty S := ⟨⟨u, hu⟩⟩
  have : Nonempty (insert q S : Finset V) := ⟨⟨q, mem_insert_self q S⟩⟩
  let h : V → S := fun v => if boolean_component_weight : v ∈ S then ⟨v, boolean_component_weight⟩ else ⟨u, hu⟩
  have hh : ∀ v (boolean_component_weight : v ∈ S), h v = ⟨v, boolean_component_weight⟩ := fun v boolean_component_weight => by simp [h, boolean_component_weight]
  have hT' : push h T ≠ 0 := fun e => hx₀ (congrFun e fun _ => x₀)
  have key := flat_val_log_card_inequality_group_action_coloring_valuation_3 F hT' (u := ⟨u, hu⟩) (c := fun x => c u (x u))
    (fun g => ⟨fun _ x v => ρ v g (x v), fun z => hT g _, fun a => hc g (a u)⟩)
    (fun s : S => y s) (y q)
  rw [F.entropy_range_equal (y' := fun v : (insert q S : Finset V) => y v)
    (by ext; simp [Option.exists, or_and_right, exists_or]), F.flat_mean_sup_projection_equals_g, F.flat_mean_sup_projection_equals_g] at key
  refine (add_le_add (F.factor_bound_entropy Subtype.val T (push h T) (fun _ _ => 1)
    (fun s => Function.update x₀ s) (fun z => by
      rw [prod_const_one, one_mul]; exact function_agrees_on_finite_support hS fun v boolean_component_weight => by rw [hh v boolean_component_weight]; simp) y)
    le_rfl).trans (key.trans ?_)
  let k : Option S → V := fun o => o.elim q Subtype.val
  have hk : y ∘ k = option_elim_p_y (y q) fun s : S => y s := funext fun o => by cases o <;> rfl
  rw [← hk, ← F.push' k]
  refine F.mono _ _ y (approximation_data_structure_inner_product_convergence.sub' (fun v a => ((a (some (h v))).1 v, (a none).2)) fun x => ?_) ?_
  · simp only [push, conditional_rational_weight_group_action_coloring_valuation, conditional_labeling_weight, mem_singleton, forall_eq, hh u hu, k, Option.elim]
    exact if_congr Iff.rfl (function_agrees_on_finite_support hS fun v boolean_component_weight => by rw [hh v boolean_component_weight]) rfl
  · refine fun e => hx₀ ?_
    simpa [push, conditional_rational_weight_group_action_coloring_valuation, k] using congrFun e fun _ _ => (x₀, c u (x₀ u))

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
