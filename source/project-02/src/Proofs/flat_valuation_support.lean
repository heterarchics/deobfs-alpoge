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
    | insert v D frame_derivative_formula ih =>
      intro hD
      rw [disjoint_insert_left] at hD
      rw [piecewise_insert, hS v hD.1, ih hD.2]
  rw [← key Sᶜ disjoint_compl_left]
  congr 1
  funext v
  by_cases frame_derivative_formula : v ∈ S
  · rw [piecewise_eq_of_notMem _ _ _ (by simpa using frame_derivative_formula), h v frame_derivative_formula]
  · rw [piecewise_eq_of_mem _ _ _ (by simpa using frame_derivative_formula)]

theorem flat_val_inequality_with_log_card (F : Flat) {G I : Type} [Group G] [Fintype I] [DecidableEq I] [MulAction G I]
    [MulAction.IsPretransitive G I] (ρ : ∀ v, G →* Equiv.Perm (X v)) (T : (∀ v, X v) → ℚ) (h0 : T ≠ 0)
    (hT : ∀ g x, T (fun v => ρ v g (x v)) = T x) (S : Finset V)
    (hS : ∀ v ∉ S, ∀ x a, T (Function.update x v a) = T x) {u : V} (hu : u ∈ S) (c : ∀ v, X v → I)
    (hc : ∀ g x, c u (ρ u g x) = g • c u x) (y : V → euclidean_plane) (q : V) :
    F.val (mk_valuation_data_entropy_decomposition_determinant T y) + ((eval_subst_valuation fun v : (insert q S : Finset V) => y v) - eval_subst_valuation fun v : S => y v) *
      Real.log (Fintype.card I) ≤ F.val (mk_valuation_data_entropy_decomposition_determinant (conditional_rational_weight_indexed_norm_entropy_fiber {u} q c T) y) := by
  obtain ⟨x₀, -⟩ := Function.ne_iff.1 h0
  have : Nonempty I := ⟨c u (x₀ u)⟩
  have : Nonempty S := ⟨⟨u, hu⟩⟩
  have : Nonempty (insert q S : Finset V) := ⟨⟨q, mem_insert_self ..⟩⟩
  let h : V → S := fun v => if frame_derivative_formula : v ∈ S then ⟨v, frame_derivative_formula⟩ else ⟨u, hu⟩
  have hh : ∀ v (frame_derivative_formula : v ∈ S), h v = ⟨v, frame_derivative_formula⟩ := fun v frame_derivative_formula => dite_eq_left frame_derivative_formula
  let c' : (∀ v, X v) → I := fun x => c u (x u)
  have hG : row_op_closed_property G (push h T) ⟨u, hu⟩ c' :=
    fun g => ⟨fun _ x v => ρ v g (x v), fun z => hT g fun v => z (h v) v, fun x => hc g (x u)⟩
  have core := flat_val_log_card_inequality_group_action_coloring_valuation_2 F (push_nonzero h0 h) hG (fun v => y v) (y q)
  have before : F.val (mk_valuation_data_entropy_decomposition_determinant T y) ≤ F.val (mk_valuation_data_entropy_decomposition_determinant (push h T) fun v : S => y v) := by
    refine F.entropy_factor_bound (X := fun _ : S => ∀ v, X v) Subtype.val T (push h T) (fun _ _ => 1)
      (fun s a => Function.update x₀ s a) (fun z => ?_) y
    rw [prod_const_one, one_mul]
    refine finset_support_functional_equality hS fun v frame_derivative_formula => ?_
    rw [hh v frame_derivative_formula]
    exact (Function.update_self ..).symm
  have after : F.val (mk_valuation_data_entropy_decomposition_determinant (single_level_coloring_weight (push h T) ⟨u, hu⟩ c') (option_elim_p_y (y q) fun v : S => y v)) ≤
      F.val (mk_valuation_data_entropy_decomposition_determinant (conditional_rational_weight_indexed_norm_entropy_fiber {u} q c T) y) := by
    have hy : (option_elim_p_y (y q) fun v : S => y v) = y ∘ fun o : Option S => o.elim q Subtype.val := by
      ext (_ | v) <;> rfl
    rw [hy, ← F.push']
    refine F.residue_map_abbrev (approximation_data_structure_inner_product_convergence.sub' (fun v a => ((a (some (h v))).1 v, (a none).2)) fun z => ?_) y
    simp only [push, single_level_coloring_weight, conditional_rational_weight_indexed_norm_entropy_fiber, mem_singleton, forall_eq, Option.elim, hh u hu, c']
    exact if_congr Iff.rfl (finset_support_functional_equality hS fun v frame_derivative_formula => by rw [hh v frame_derivative_formula]) rfl
  have hg : F.g (option_elim_p_y (y q) fun v : S => y v) = F.g fun v : (insert q S : Finset V) => y v :=
    F.g_eq_of_range_eq (by ext b; simp [Option.exists])
  rw [← F.f_g_eq, ← F.f_g_eq, ← hg]
  linarith

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
