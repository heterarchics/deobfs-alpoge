import Mathlib
set_option autoImplicit false

namespace formal_provable_type_class_framework
variable {σ : Type} (analytic_chart_data_structure : σ → Type)
structure type_class : Type 1 where
  T : σ → Type
  ap : ∀ {a b c : σ}, (analytic_chart_data_structure a → analytic_chart_data_structure b → analytic_chart_data_structure c) → T a → T b → T c
  bound_card_product_function_space : ∀ {a : σ}, analytic_chart_data_structure a → T a
  range_x_subset_elim_x_y : ∀ {a b : σ}, (analytic_chart_data_structure a → analytic_chart_data_structure b → Prop) → T a → T b → Prop
def trivial_type_class : type_class analytic_chart_data_structure := ⟨analytic_chart_data_structure, fun f => f, fun c => c, fun r => r⟩
variable {analytic_chart_data_structure}
def good_structure_bilinear_form_shift_operator (M : type_class analytic_chart_data_structure) : List σ → Type
  | [] => Unit
  | s :: Γ => M.T s × good_structure_bilinear_form_shift_operator M Γ
inductive bounded_degree_condition_witness_weighted_valuation : (Γ : List σ) → (s : σ) → (∀ M : type_class analytic_chart_data_structure, good_structure_bilinear_form_shift_operator M Γ → M.T s) → Prop
  | hd (Γ s) : bounded_degree_condition_witness_weighted_valuation (s :: Γ) s fun _ e => e.1
  | drop_prefix_x {Γ s t} (s') : bounded_degree_condition_witness_weighted_valuation Γ s t → bounded_degree_condition_witness_weighted_valuation (s' :: Γ) s fun M e => t M e.2
  | bound_card_product_function_space (Γ s) (c : analytic_chart_data_structure s) : bounded_degree_condition_witness_weighted_valuation Γ s fun M _ => M.bound_card_product_function_space c
  | ap {Γ a b c t u} (f : analytic_chart_data_structure a → analytic_chart_data_structure b → analytic_chart_data_structure c) : bounded_degree_condition_witness_weighted_valuation Γ a t → bounded_degree_condition_witness_weighted_valuation Γ b u → bounded_degree_condition_witness_weighted_valuation Γ c fun M e => M.ap f (t M e) (u M e)
inductive formula_in_context : (Γ : List σ) → (∀ M : type_class analytic_chart_data_structure, good_structure_bilinear_form_shift_operator M Γ → Prop) → Prop
  | eq {Γ s t u} : bounded_degree_condition_witness_weighted_valuation Γ s t → bounded_degree_condition_witness_weighted_valuation Γ s u → formula_in_context Γ fun M e => t M e = u M e
  | range_x_subset_elim_x_y {Γ a b t u} (r : analytic_chart_data_structure a → analytic_chart_data_structure b → Prop) : bounded_degree_condition_witness_weighted_valuation Γ a t → bounded_degree_condition_witness_weighted_valuation Γ b u → formula_in_context Γ fun M e => M.range_x_subset_elim_x_y r (t M e) (u M e)
  | not {Γ φ} : formula_in_context Γ φ → formula_in_context Γ fun M e => ¬ φ M e
  | and {Γ φ ψ} : formula_in_context Γ φ → formula_in_context Γ ψ → formula_in_context Γ fun M e => φ M e ∧ ψ M e
  | all {Γ s φ} : formula_in_context (s :: Γ) φ → formula_in_context Γ fun M e => ∀ x : M.T s, φ M (x, e)
def set_indicator_representation (P : type_class analytic_chart_data_structure → Prop) : Prop := ∃ φ, formula_in_context [] φ ∧ φ (trivial_type_class analytic_chart_data_structure) () ∧ ∀ M, φ M () → P M
theorem set_indicator_representation.holds_for_and {P Q : type_class analytic_chart_data_structure → Prop} : set_indicator_representation P → set_indicator_representation Q → set_indicator_representation fun M => P M ∧ Q M
  | ⟨_, a, b, c⟩, ⟨_, a', b', c'⟩ => ⟨_, a.and a', ⟨b, b'⟩, fun M h => ⟨c M h.1, c' M h.2⟩⟩
theorem set_indicator_representation.mono {P Q : type_class analytic_chart_data_structure → Prop} (h : set_indicator_representation P) (i : ∀ M, P M → Q M) : set_indicator_representation Q :=
  h.imp fun _ h => ⟨h.1, h.2.1, fun M m => i M (h.2.2 M m)⟩
def type_class.le_of_le_default (M : type_class analytic_chart_data_structure) {n : σ} (z : analytic_chart_data_structure n) (sc : analytic_chart_data_structure n → analytic_chart_data_structure n → analytic_chart_data_structure n) (k : ℕ) : M.T n := (fun x => M.ap sc x x)^[k] (M.bound_card_product_function_space z)
def computable_bound_existence_formal_provable_type_class_framework : Prop := ∀ (σ : Type) (analytic_chart_data_structure : σ → Type) [∀ s, Nonempty (analytic_chart_data_structure s)] (n : σ) (z : analytic_chart_data_structure n) (sc : analytic_chart_data_structure n → analytic_chart_data_structure n → analytic_chart_data_structure n)
  (lt option_condition : analytic_chart_data_structure n → analytic_chart_data_structure n → Prop), (set_indicator_representation fun M : type_class analytic_chart_data_structure => ∀ k B, (∀ j, M.range_x_subset_elim_x_y lt (M.le_of_le_default z sc j) B) → ¬ M.range_x_subset_elim_x_y option_condition (M.le_of_le_default z sc k) B) →
  ∃ G : ℕ → ℕ, Computable G ∧ ∀ k B, (∀ j ≤ G k, lt ((trivial_type_class analytic_chart_data_structure).le_of_le_default z sc j) B) → ¬ option_condition ((trivial_type_class analytic_chart_data_structure).le_of_le_default z sc k) B

end formal_provable_type_class_framework
