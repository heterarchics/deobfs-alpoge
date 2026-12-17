import Proofs.valuation_derivation_bounds
import Proofs.spanning_set_filtration

set_option autoImplicit false
noncomputable section
namespace valuation_derivation_bounds_2
open IntermediateField GT reduction_valuation_roth Submodule Set Filter derivation_approximation_framework Classical Pointwise
open transcendence_bounded_freeness.dual_pair_separation (dual_pair_separation p_basis_structure approximation_transfer_3 residue_field_of_W reduction_mod_W CompatibleResidueMapClass)
open transcendence_bounded_freeness.char_zero_reduction_valuation (good_ring def_bounded_approximation_arrays_2 GoodValuationFamily)
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)
def prime_power_divisibility_condition : Prop := inductive_step_on_valuations fun p _ Ω R _ κ _ _ _ _ _ _ _ _ _ _ _ y D C => ∀ M (x : Fin M → R) θ e N U a j, certification_structure Ω y (D <| .inr ·) x θ e N U → a = Fintype.card κ + 2 →
  p = (e * a + 1) * j + 1 → N ≤ e * a * j + 1 → is_leading_term_filtered_submodule_leading_term_transcendence p y C (multiplicative_submultiplicative Ω (D <| .inr ·) x θ a 1 ^ (e * a * j + 1) * U ^ (a * j)) (multiplicative_submultiplicative Ω (D <| .inr ·) x θ a 1)
def span_product_decomposition_foundations : Prop := inductive_step_on_valuations fun p k Ω R τ _ _ _ _ _ _ _ _ _ _ _ t y _ C => ∀ Θ E : Submodule Ω R, is_leading_term_filtered_submodule_leading_term_transcendence p y C Θ E → ∀ (L I : Type) [Field L] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L]
  [Fintype I] [DecidableEq I] (ι : I → R →ₐ[Ω] L) C', p_basis_structure p (Z t y ι) C' → ∀ G : Submodule k L, ∏ i, Θ.map (ι i).toLinearMap ≤ span Ω G →
    ∏ i, E.map (ι i).toLinearMap ≤ span Ω (C' '' (span k (insert 1 (range (algebraMap Ω L ∘ t))) ^ (Fintype.card τ * (p - 1)) * G :))
def main_implication_chain_valuation_derivation_bounds_2 : Prop := existence_of_bounding_finset → valuation_product_bound_valuation_derivation_bounds_2 → approximation_existence_valuation_derivation_bounds_2 → valuation_growth_bound_valuation_derivation_bounds_2 → prime_power_divisibility_condition → span_product_decomposition_foundations → nonzero_solution_power
def nonvanishing_and_finite_rank_condition : Prop := inductive_step_on_valuations fun p _ Ω R _ κ _ _ _ _ _ _ _ _ _ _ _ y D C => (∀ η ≠ (0 : R), ∃ (c : Ω) (α : κ → Fin p), C (c • (η * ∏ i, y i ^ (α i).1)) ≠ 0) ∧
  ∀ (W V : Submodule Ω R) K n J, V.FG → Module.finrank Ω V < n → n ≤ J → chain_of_boxes (D <| .inl ·) W K n → (∀ i ≤ n, ∀ g ∈ W ^ (J - i) * K i, C g ∈ V) →
    ∃ i ≤ n, ∃ F ≤ V, surjective_pair_condition p y C (W ^ (J - i) * K i) F
def valuation_theoretic_condition : Prop := fintype_indexed_property dual_algebraic_closure_Q fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D => ∀ s w a b V, main_structure_valuation_derivation_bounds_2 Ω y D s w a b V → ∀ W : def_bounded_approximation_arrays_2 dual_algebraic_closure_Q, GoodValuationFamily W → ∃ m > 1, ∃ (b₀ : Finset Ω) (F : ℕ → Set R),
  (∀ p, ∀ g ∈ F p, g ∈ V ∧ g ∈ W R p) ∧ (∀ᶠ p in approximation_transfer_3, p % m = 1 → ∃ h ∈ F p, reduction_mod_W (W R p) h ≠ 0 ∧ ∀ i, ∃ g ∈ F p, reduction_mod_W (W R p) g = reduction_mod_W _ h * reduction_mod_W _ (y i)) ∧
  ∀ (I : Type) [Fintype I] [DecidableEq I], universal_embedding_property dual_algebraic_closure_Q Ω R I fun L _ _ _ _ ι => ∃ M : Submodule dual_algebraic_closure_Q L, M.FG ∧
    (∀ g ∈ M, valuation_bound_with_finsets dual_algebraic_closure_Q t y ι s b₀ w a b g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) ∧ ∀ᶠ p in approximation_transfer_3, p % m = 1 → ∀ [CompatibleResidueMapClass (W Ω p) (W L p)] (T : Submodule (residue_field_of_W (W Ω p)) (residue_field_of_W (W L p))),
      T = span _ {a | ∃ g : I → R, (∀ i, g i ∈ F p) ∧ a = reduction_mod_W _ (∏ i, ι i (g i))} → T ≤ span _ {a | a ∈ T ∧ a ∈ reduction_mod_W (W L p) '' M}
def second_implication_chain_valuation_derivation_bounds_2 : Prop := valuation_product_bound_valuation_derivation_bounds_2 → span_power_containment → derivation_module_filtration → nonvanishing_and_finite_rank_condition → valuation_theoretic_condition
def valuation_to_main_implication : Prop := valuation_theoretic_condition → linear_independent_solution
end valuation_derivation_bounds_2
