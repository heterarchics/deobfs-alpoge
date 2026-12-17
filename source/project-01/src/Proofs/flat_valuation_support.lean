module

public import Proofs.entropy_functional_bounds
public import Proofs.schmidt_mean_width
import Proofs.telescope_log_growth_bound
import Proofs.flat_valuation_inequality

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
open Flat (eval_subst_valuation)
open group_action_coloring_valuation
variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]

omit [∀ v, Fintype (X v)] in
private theorem finset_support_functional_equality {T : (∀ v, X v) → ℚ} {S : Finset V}
    (hS : ∀ v ∉ S, ∀ x a, T (Function.update x v a) = T x) {x x' : ∀ v, X v} (h : ∀ v ∈ S, x v = x' v) :
    T x = T x' := by
  have key : ∀ D : Finset V, Disjoint D S → T (D.piecewise x' x) = T x := by
    intro D
    induction D using Finset.induction_on with
    | empty => simp
    | insert v D ratio_le_sum_cross ih =>
      intro hD
      rw [disjoint_insert_left] at hD
      rw [piecewise_insert, hS v hD.1, ih hD.2]
  rw [← key Sᶜ disjoint_compl_left]
  congr 1
  funext v
  by_cases ratio_le_sum_cross : v ∈ S
  · rw [piecewise_eq_of_notMem _ _ _ (by simpa using ratio_le_sum_cross), h v ratio_le_sum_cross]
  · rw [piecewise_eq_of_mem _ _ _ (by simpa using ratio_le_sum_cross)]

theorem flat_val_inequality_with_log_card (F : Flat) {G I : Type} [Group G] [Fintype I] [DecidableEq I] [MulAction G I]
    [MulAction.IsPretransitive G I] (ρ : ∀ v, G →* Equiv.Perm (X v)) (T : (∀ v, X v) → ℚ) (h0 : T ≠ 0)
    (hT : ∀ g x, T (fun v => ρ v g (x v)) = T x) (S : Finset V)
    (hS : ∀ v ∉ S, ∀ x a, T (Function.update x v a) = T x) {u : V} (hu : u ∈ S) (c : ∀ v, X v → I)
    (hc : ∀ g x, c u (ρ u g x) = g • c u x) (y : V → grid_pair) (q : V) :
    F.val (approx_of_leq_R T y) + ((eval_subst_valuation fun v : (insert q S : Finset V) => y v) - eval_subst_valuation fun v : S => y v) *
      Real.log (Fintype.card I) ≤ F.val (approx_of_leq_R (conditional_rational_weight_indexed_norm_entropy_fiber {u} q c T) y) := by
  obtain ⟨x₀, -⟩ := Function.ne_iff.1 h0
  have : Nonempty I := ⟨c u (x₀ u)⟩
  have : Nonempty S := ⟨⟨u, hu⟩⟩
  have : Nonempty (insert q S : Finset V) := ⟨⟨q, mem_insert_self ..⟩⟩
  let h : V → S := fun v => if ratio_le_sum_cross : v ∈ S then ⟨v, ratio_le_sum_cross⟩ else ⟨u, hu⟩
  have hh : ∀ v (ratio_le_sum_cross : v ∈ S), h v = ⟨v, ratio_le_sum_cross⟩ := fun v ratio_le_sum_cross => dite_eq_left ratio_le_sum_cross
  let c' : (∀ v, X v) → I := fun x => c u (x u)
  have hG : row_op_closed_property G (push h T) ⟨u, hu⟩ c' :=
    fun g => ⟨fun _ x v => ρ v g (x v), fun z => hT g fun v => z (h v) v, fun x => hc g (x u)⟩
  have core := flat_val_log_card_inequality_group_action_coloring_valuation_2 F (push_nonzero h0 h) hG (fun v => y v) (y q)
  have before : F.val (approx_of_leq_R T y) ≤ F.val (approx_of_leq_R (push h T) fun v : S => y v) := by
    refine F.entropy_factor_bound (X := fun _ : S => ∀ v, X v) Subtype.val T (push h T) (fun _ _ => 1)
      (fun s a => Function.update x₀ s a) (fun z => ?_) y
    rw [prod_const_one, one_mul]
    refine finset_support_functional_equality hS fun v ratio_le_sum_cross => ?_
    rw [hh v ratio_le_sum_cross]
    exact (Function.update_self ..).symm
  have after : F.val (approx_of_leq_R (single_level_coloring_weight (push h T) ⟨u, hu⟩ c') (option_elim_p_y (y q) fun v : S => y v)) ≤
      F.val (approx_of_leq_R (conditional_rational_weight_indexed_norm_entropy_fiber {u} q c T) y) := by
    have hy : (option_elim_p_y (y q) fun v : S => y v) = y ∘ fun o : Option S => o.elim q Subtype.val := by
      ext (_ | v) <;> rfl
    rw [hy, ← F.push']
    refine F.project_x (approximation_data_structure_inner_product_convergence.sub' (fun v a => ((a (some (h v))).1 v, (a none).2)) fun z => ?_) y
    simp only [push, single_level_coloring_weight, conditional_rational_weight_indexed_norm_entropy_fiber, mem_singleton, forall_eq, Option.elim, hh u hu, c']
    exact if_congr Iff.rfl (finset_support_functional_equality hS fun v ratio_le_sum_cross => by rw [hh v ratio_le_sum_cross]) rfl
  have hg : F.g (option_elim_p_y (y q) fun v : S => y v) = F.g fun v : (insert q S : Finset V) => y v :=
    F.g_eq_of_range_eq (by ext b; simp [Option.exists])
  rw [← F.f_g_eq, ← F.f_g_eq, ← hg]
  linarith

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
