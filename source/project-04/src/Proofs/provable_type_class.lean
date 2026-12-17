import Mathlib
set_option autoImplicit false

namespace formal_provable_type_class_framework
variable {σ : Type} (sort_to_type : σ → Type)
structure type_class : Type 1 where
  T : σ → Type
  ap : ∀ {a b c : σ}, (sort_to_type a → sort_to_type b → sort_to_type c) → T a → T b → T c
  norm_ratio_bound_special : ∀ {a : σ}, sort_to_type a → T a
  coepp_transfer : ∀ {a b : σ}, (sort_to_type a → sort_to_type b → Prop) → T a → T b → Prop
def trivial_type_class : type_class sort_to_type := ⟨sort_to_type, fun f => f, fun c => c, fun r => r⟩
variable {sort_to_type}
def context_type (M : type_class sort_to_type) : List σ → Type
  | [] => Unit
  | s :: Γ => M.T s × context_type M Γ
inductive bounded_degree_condition_witness_weighted_valuation : (Γ : List σ) → (s : σ) → (∀ M : type_class sort_to_type, context_type M Γ → M.T s) → Prop
  | hd (Γ s) : bounded_degree_condition_witness_weighted_valuation (s :: Γ) s fun _ e => e.1
  | drop_prefix_x {Γ s t} (s') : bounded_degree_condition_witness_weighted_valuation Γ s t → bounded_degree_condition_witness_weighted_valuation (s' :: Γ) s fun M e => t M e.2
  | norm_ratio_bound_special (Γ s) (c : sort_to_type s) : bounded_degree_condition_witness_weighted_valuation Γ s fun M _ => M.norm_ratio_bound_special c
  | ap {Γ a b c t u} (f : sort_to_type a → sort_to_type b → sort_to_type c) : bounded_degree_condition_witness_weighted_valuation Γ a t → bounded_degree_condition_witness_weighted_valuation Γ b u → bounded_degree_condition_witness_weighted_valuation Γ c fun M e => M.ap f (t M e) (u M e)
inductive formula_in_context : (Γ : List σ) → (∀ M : type_class sort_to_type, context_type M Γ → Prop) → Prop
  | eq {Γ s t u} : bounded_degree_condition_witness_weighted_valuation Γ s t → bounded_degree_condition_witness_weighted_valuation Γ s u → formula_in_context Γ fun M e => t M e = u M e
  | coepp_transfer {Γ a b t u} (r : sort_to_type a → sort_to_type b → Prop) : bounded_degree_condition_witness_weighted_valuation Γ a t → bounded_degree_condition_witness_weighted_valuation Γ b u → formula_in_context Γ fun M e => M.coepp_transfer r (t M e) (u M e)
  | not {Γ φ} : formula_in_context Γ φ → formula_in_context Γ fun M e => ¬ φ M e
  | and {Γ φ ψ} : formula_in_context Γ φ → formula_in_context Γ ψ → formula_in_context Γ fun M e => φ M e ∧ ψ M e
  | all {Γ s φ} : formula_in_context (s :: Γ) φ → formula_in_context Γ fun M e => ∀ x : M.T s, φ M (x, e)
def set_indicator_representation (P : type_class sort_to_type → Prop) : Prop := ∃ φ, formula_in_context [] φ ∧ φ (trivial_type_class sort_to_type) () ∧ ∀ M, φ M () → P M
theorem set_indicator_representation.ramsey_and {P Q : type_class sort_to_type → Prop} : set_indicator_representation P → set_indicator_representation Q → set_indicator_representation fun M => P M ∧ Q M
  | ⟨_, a, b, c⟩, ⟨_, a', b', c'⟩ => ⟨_, a.and a', ⟨b, b'⟩, fun M h => ⟨c M h.1, c' M h.2⟩⟩
theorem set_indicator_representation.mono {P Q : type_class sort_to_type → Prop} (h : set_indicator_representation P) (i : ∀ M, P M → Q M) : set_indicator_representation Q :=
  h.imp fun _ h => ⟨h.1, h.2.1, fun M m => i M (h.2.2 M m)⟩
def type_class.le_of_le_default (M : type_class sort_to_type) {n : σ} (z : sort_to_type n) (sc : sort_to_type n → sort_to_type n → sort_to_type n) (k : ℕ) : M.T n := (fun x => M.ap sc x x)^[k] (M.norm_ratio_bound_special z)
def computable_bound_existence_formal_provable_type_class_framework : Prop := ∀ (σ : Type) (sort_to_type : σ → Type) [∀ s, Nonempty (sort_to_type s)] (n : σ) (z : sort_to_type n) (sc : sort_to_type n → sort_to_type n → sort_to_type n)
  (lt bad_place_set : sort_to_type n → sort_to_type n → Prop), (set_indicator_representation fun M : type_class sort_to_type => ∀ k B, (∀ j, M.coepp_transfer lt (M.le_of_le_default z sc j) B) → ¬ M.coepp_transfer bad_place_set (M.le_of_le_default z sc k) B) →
  ∃ G : ℕ → ℕ, Computable G ∧ ∀ k B, (∀ j ≤ G k, lt ((trivial_type_class sort_to_type).le_of_le_default z sc j) B) → ¬ bad_place_set ((trivial_type_class sort_to_type).le_of_le_default z sc k) B

end formal_provable_type_class_framework
