module

public import Proofs.submodular_entropy_bound
public import Proofs.setoid_quotient_weighted

@[expose] public section

set_option linter.unusedSectionVars false

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.setoid_quotient_action
open Flat (eval_subst_valuation)
variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]

abbrev nonzero_eval_subtype (T : (∀ v, X v) → ℚ) : Type := {x // T x ≠ 0}

def indicator_map (T : (∀ v, X v) → ℚ) (x : nonzero_eval_subtype T) : ℚ := T x.1

def half_sum_def (T : (∀ v, X v) → ℚ) (v : V) : Setoid (nonzero_eval_subtype T) := Setoid.ker fun x => x.1 v

variable {T : (∀ v, X v) → ℚ}

theorem nonempty_of_nonzero_T (hT : T ≠ 0) : Nonempty (nonzero_eval_subtype T) :=
  let ⟨x, hx⟩ := Function.ne_iff.mp hT; ⟨⟨x, hx⟩⟩

theorem transformed_T_nonzero (hT : T ≠ 0) : indicator_map T ≠ 0 :=
  fun h => (nonempty_of_nonzero_T hT).elim fun x => x.2 (congrFun h x)

theorem fiberwise_setoid_ext {x x' : nonzero_eval_subtype T} (h : ∀ v, half_sum_def T v x x') : x = x' := Subtype.ext (funext h)

private theorem sum_eq_after_reindexing {P : Type} [Fintype P] (π : P → V) :
    (fiber_weight_sum (indicator_map T) fun p x => x.1 (π p)) = fiber_weight_sum T fun p x => x (π p) := by
  funext z
  unfold fiber_weight_sum indicator_map
  rw [← sum_filter_of_ne (p := (T · ≠ 0)) fun x _ => mt fun h => by simp [h],
    ← sum_subtype_eq_sum_filter, subtype_univ]

open Classical in
private theorem sum_eta_identity : fiber_weight_sum T (fun v (x : ∀ v, X v) => x v) = T := by
  funext z
  refine (Fintype.sum_eq_single z fun x hx => ?_).trans (by simp)
  exact if_neg fun h => hx (funext h).symm

variable (G : Flat)

theorem G_val_of [Nonempty V] (y : V → euclidean_plane) : G.val (mk_problem_instance T y) = flat_evaluation G (indicator_map T) y (half_sum_def T) := by
  have h := functional_equals_kernel_setoid G (indicator_map T) (fun v x => x.1 v) y
  rwa [sum_eq_after_reindexing, sum_eta_identity] at h

theorem G_val_of_product [Nonempty V] {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    (y : V × A → euclidean_plane) :
    G.val (mk_problem_instance (fiber_marginal_sum T A) y) = flat_evaluation G (indicator_map T) y fun p => half_sum_def T p.1 := by
  have h : fiber_marginal_sum T A = fiber_weight_sum T fun (p : V × A) x => x p.1 :=
    funext fun z => sum_congr rfl fun x _ => ite_congruence Iff.rfl
  rw [h, ← sum_eq_after_reindexing Prod.fst]
  apply functional_equals_kernel_setoid

section chain
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)]
  {T : (∀ v, X v) → ℚ} {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ]
  {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

theorem eq_setoid_quotient_action_4 (T : (∀ v, X v) → ℚ) (v : Bool ⊕ E) :
    log_fiber_cardinality T v = function_from_p (half_sum_def T v) := by
  unfold log_fiber_cardinality function_from_p
  congr 2
  rw [← Nat.card_eq_finsetCard]
  exact (Nat.card_congr (Equiv.subtypeEquivRight fun a => by simp)).trans
    (Nat.card_congr (Setoid.quotientKerEquivRange fun x : nonzero_eval_subtype T => x.1 v)).symm

@[reducible] def mulAction_on_subtype (h : symmetric_function_structure T ξ Y Γ ρ) : MulAction Γ (nonzero_eval_subtype T) where
  smul g x := ⟨fun v => ρ v g (x.1 v), (h.inv g x.1).trans_ne x.2⟩
  one_smul x := Subtype.ext (funext fun v => by change ρ v 1 _ = _; rw [map_one]; rfl)
  mul_smul g g' x :=
    Subtype.ext (funext fun v => by change ρ v (g * g') _ = _; rw [map_mul]; rfl)

theorem inl_false_le_inr (h : symmetric_function_structure T ξ Y Γ ρ) (e : E) :
    half_sum_def T (.inl false) ≤ half_sum_def T (.inr e) :=
  fun x x' hx => h.map_down x.1 x'.1 x.2 x'.2 hx e

theorem inr_monotone_in_xi (h : symmetric_function_structure T ξ Y Γ ρ) {e e' : E} (he : ξ e ≤ ξ e') :
    half_sum_def T (.inr e) ≤ half_sum_def T (.inr e') :=
  fun x x' hx => h.chain x.1 x'.1 x.2 x'.2 e e' he hx

theorem smul_preserves_order (h : symmetric_function_structure T ξ Y Γ ρ) (g : Γ) (x : nonzero_eval_subtype T) :
    letI := mulAction_on_subtype h; indicator_map T (g • x) = indicator_map T x :=
  h.inv g x.1

theorem instance_property_setoid_quotient_action (h : symmetric_function_structure T ξ Y Γ ρ) (v : Bool ⊕ E) :
    letI := mulAction_on_subtype h; setoid_respects_action Γ (half_sum_def T v) :=
  fun g _ _ hx => congrArg (ρ v g) hx

theorem instance_property2 (h : symmetric_function_structure T ξ Y Γ ρ) (v : Bool ⊕ E) :
    letI := mulAction_on_subtype h; setoid_irreducible Γ (half_sum_def T v) := by
  letI := mulAction_on_subtype h
  have ho (s : Bool) : setoid_irreducible Γ (half_sum_def T (.inl s)) := fun x x' => h.trans s x.1 x'.1 x.2 x'.2
  rcases v with s | e
  exacts [ho s, (ho false).mono (inl_false_le_inr h e)]

end chain

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.setoid_quotient_action
