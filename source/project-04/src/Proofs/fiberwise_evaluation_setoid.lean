module

public import Proofs.submodular_entropy_bound
public import Proofs.setoid_quotient_group_action

@[expose] public section

set_option linter.unusedSectionVars false

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.setoid_quotient_action
open Flat (eval_subst_valuation)
variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]

abbrev nonzero_eval_subtype (T : (∀ v, X v) → ℚ) : Type := {x // T x ≠ 0}

def indicator_map (T : (∀ v, X v) → ℚ) (x : nonzero_eval_subtype T) : ℚ := T x.1

def midpoint_def (T : (∀ v, X v) → ℚ) (v : V) : Setoid (nonzero_eval_subtype T) := Setoid.ker fun x => x.1 v

variable {T : (∀ v, X v) → ℚ}

theorem nonempty_fiber_type (hT : T ≠ 0) : Nonempty (nonzero_eval_subtype T) :=
  let ⟨x, hx⟩ := Function.ne_iff.1 hT; ⟨⟨x, hx⟩⟩

theorem ne_zero_setoid_quotient_action (hT : T ≠ 0) : indicator_map T ≠ 0 :=
  let ⟨x, hx⟩ := Function.ne_iff.1 hT; Function.ne_iff.2 ⟨⟨x, hx⟩, hx⟩

theorem fiberwise_setoid_ext {x x' : nonzero_eval_subtype T} (h : ∀ v, midpoint_def T v x x') : x = x' := Subtype.ext (funext h)

private theorem product_measure_commute {P : Type} [Fintype P] (π : P → V) :
    (germ_weighted_count (indicator_map T) fun p x => x.1 (π p)) = germ_weighted_count T fun p x => x (π p) := by
  classical
  funext z
  rw [germ_weighted_count, germ_weighted_count, ← sum_filter_of_ne (s := univ) (p := fun x => T x ≠ 0) fun x _ hx h0 => hx (by simp [h0])]
  rw [sum_subtype (p := fun x => T x ≠ 0) (F := inferInstance) _ fun x => by simp]
  rfl

variable (G : Flat)

theorem g_val_eq [Nonempty V] (y : V → euclidean_plane) : G.val (mk_valuation_data_entropy_decomposition_determinant T y) = flat_evaluation G (indicator_map T) y (midpoint_def T) := by
  have h : (germ_weighted_count T fun v x => x v) = T := funext fun z => by
    rw [germ_weighted_count, sum_eq_single z (fun x _ hx => ite_eq_right fun hz => hx (funext hz).symm) (by simp)]
    simp
  conv_lhs => rw [← h, ← product_measure_commute fun v => v, weight_eq_ker_computation]
  rfl

theorem g_val_product [Nonempty V] {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (y : V × A → euclidean_plane) :
    G.val (mk_valuation_data_entropy_decomposition_determinant (fiber_marginal_sum T A) y) = flat_evaluation G (indicator_map T) y fun p => midpoint_def T p.1 := by
  have h : fiber_marginal_sum T A = germ_weighted_count T fun p x => x p.1 := funext fun z => sum_congr rfl fun x _ => ite_congr_of_iff_setoid_quotient_action Iff.rfl
  rw [h, ← product_measure_commute Prod.fst, weight_eq_ker_computation]
  rfl

section chain
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ}
  {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

theorem eq_setoid_quotient_action_3 (T : (∀ v, X v) → ℚ) (v : Bool ⊕ E) : log_fiber_cardinality T v = function_from_p (midpoint_def T v) := by
  classical
  rw [log_fiber_cardinality, function_from_p, midpoint_def, Nat.card_congr (Setoid.quotientKerEquivRange _), ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card]
  congr 2
  exact Nat.card_congr (Equiv.subtypeEquivRight fun a => by simp)

@[reducible] def mul_action_on_fiber (h : symmetric_function_structure T ξ Y Γ ρ) : MulAction Γ (nonzero_eval_subtype T) where
  smul g x := ⟨fun v => ρ v g (x.1 v), (h.inv g x.1).trans_ne x.2⟩
  one_smul x := Subtype.ext (funext fun v => by change ρ v 1 _ = _; rw [map_one]; rfl)
  mul_smul g g' x := Subtype.ext (funext fun v => by change ρ v (g * g') _ = _; rw [map_mul]; rfl)

theorem setoid_false_le_inr (h : symmetric_function_structure T ξ Y Γ ρ) (e : E) : midpoint_def T (.inl false) ≤ midpoint_def T (.inr e) :=
  fun x x' hx => h.pullback_finite x.1 x'.1 x.2 x'.2 hx e

theorem setoid_inr_monotone (h : symmetric_function_structure T ξ Y Γ ρ) {e e' : E} (he : ξ e ≤ ξ e') : midpoint_def T (.inr e) ≤ midpoint_def T (.inr e') :=
  fun x x' hx => h.chain x.1 x'.1 x.2 x'.2 e e' he hx

theorem smul_setoid_compat (h : symmetric_function_structure T ξ Y Γ ρ) (g : Γ) (x : nonzero_eval_subtype T) :
    letI := mul_action_on_fiber h; indicator_map T (g • x) = indicator_map T x := h.inv g x.1

theorem setoid_vertex_property (h : symmetric_function_structure T ξ Y Γ ρ) (v : Bool ⊕ E) : letI := mul_action_on_fiber h; setoid_group_action_compatible Γ (midpoint_def T v) :=
  fun g _ _ hx => congrArg (ρ v g) hx

theorem setoid_vertex_property2 (h : symmetric_function_structure T ξ Y Γ ρ) (v : Bool ⊕ E) : letI := mul_action_on_fiber h; setoid_transitive_under_group Γ (midpoint_def T v) := by
  let := mul_action_on_fiber h
  have end' : ∀ s, setoid_transitive_under_group Γ (midpoint_def T (.inl s)) := fun s x x' => h.trans s x.1 x'.1 x.2 x'.2
  rcases v with s | e
  exacts [end' s, (end' false).mono (setoid_false_le_inr h e)]

end chain

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.setoid_quotient_action
