import Proofs.valuation_covering_conditions
import Proofs.valuation_divisibility_scheme
import Proofs.effective_nullstellensatz_conjecture
import Proofs.graded_module_annihilation

set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures.V
open IntermediateField GT reduction_valuation_roth Submodule Set Filter Module
open derivation_approximation_framework hiding set_indicator_representation
open transcendence_main_conjectures.W (hensel_lift_main iterated_ack)
open transcendence_bounded_freeness.dual_pair_separation (approximation_transfer_3 residue_field_of_W reduction_mod_W CompatibleResidueMapClass)
open transcendence_bounded_freeness.char_zero_reduction_valuation (def_bounded_approximation_arrays_2 GoodValuationFamily)
open Fintype (card)
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)
def bounded_growth_witness (d : ℕ) (p : ℕ → ℕ → Prop) : Prop := ∃ C : ℕ → ℕ, (∀ s, C s ≤ iterated_ack 6 (100 ^ d) s) ∧ ∀ s, p s (C s)
abbrev over_of_apply {τ α : Type} [Fintype τ] (t : τ → α) : Fin (card τ) → α := t ∘ (Fintype.equivFin τ).symm
section
variable {Ω R τ κ : Type} [Field Ω] [Field R] [Algebra dual_algebraic_closure_Q Ω] [Algebra Ω R] [Algebra dual_algebraic_closure_Q R] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] (W : def_bounded_approximation_arrays_2 dual_algebraic_closure_Q) (t : τ → Ω) (y : κ → R) (D : κ → Derivation Ω R R)
def ValuationDivisibilityCondition (s m : ℕ) (F : ℕ → Set R) : Prop := (∀ p, ∀ g ∈ F p, g ∈ cubic_rational_function_identity D m ∧ g ∈ W R p) ∧ ∀ (I : Type) [Fintype I] [DecidableEq I], universal_embedding_property dual_algebraic_closure_Q Ω R I fun L _ _ _ _ ι => ∃ M : Submodule dual_algebraic_closure_Q L, M.FG ∧
  (∀ g ∈ M, good_function_structure_probabilistic_independence_bounds dual_algebraic_closure_Q t y ι m ((card τ + 1) * m) (over_of_apply t) g ∧ g ∈ ∏ i, (cubic_rational_function_identity D m).map (ι i).toLinearMap) ∧ ∀ᶠ p in approximation_transfer_3, p % s = 1 → valuation_determinant_bounds W ι p (F p) M
end
def divisibility_spanning_property : Prop := uniform_bound_forall fun Ω R _ _ _ _ _ _ y D => ∀ (ι : Type) [Fintype ι] (z : ι → R), ∀ l > 0, ∀ g ≠ (0 : R), transcendence_basis_derivation_property Ω R → (∀ a ∈ insert 1 (range z), g * a ∈ cubic_rational_function_identity D l) → ∃ e, ∀ J, ∃ (M : ℕ) (x : Fin M → R) (θ : R) (N : ℕ),
  noetherian_condition Ω y (D ·) x θ (e + l * J) N ∧ span Ω (insert 1 (range z)) ^ J ≤ span_of_images Ω x
def ideal_family_existence : Prop := derivation_approximation_framework.inductive_property_wrapper dual_algebraic_closure_Q fun Ω R _ κ _ _ _ _ _ _ _ _ _ _ t y D => ∀ W, GoodValuationFamily W → ∀ M (x : Fin M → R) θ e N, noetherian_condition Ω y (D ·) x θ e N → let m := e * (card κ + 2) + 1
  ∃ F, ValuationDivisibilityCondition W t y D m m F ∧ ∀ p, ∀ g ∈ span Ω {θ ^ (card κ + 2)} * span_of_images Ω x, g ∈ W R p → g ∈ F p
def transcendence_basis_family_property_bounded_degree_family_properties : Prop := derivation_approximation_framework.inductive_property_wrapper dual_algebraic_closure_Q fun Ω R _ κ _ _ _ _ _ _ _ _ _ _ t y D => ∀ W, GoodValuationFamily W → ∀ (z : Option κ → R), ∀ l > 0, ∀ g ≠ (0 : R), IsTranscendenceBasis dual_algebraic_closure_Q (Sum.elim (algebraMap Ω R ∘ t) (z ∘ some)) →
  (∀ a ∈ insert 1 (range z), g * a ∈ cubic_rational_function_identity D l) → ∃ s > 1, ∃ F, ValuationDivisibilityCondition W t y D s ((card κ + 2) ^ 2 * (l + 1) + 1) F ∧
    ∀ᶠ p in approximation_transfer_3, p % s = 1 → ∃ h ∈ F p, reduction_mod_W (W R p) h ≠ 0 ∧ ∀ i, ∃ g ∈ F p, reduction_mod_W (W R p) g = reduction_mod_W _ h * reduction_mod_W _ (z i)
def adjoint_nilpotent_bilinear (k : Type) [Field k] (Q : ℕ) : Prop := derivation_approximation_framework.inductive_property_wrapper k fun Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D => ∃ m > 0, m ≤ 2 ^ 2 ^ (card κ + 14) ∧ ∃ (r : ℕ) (ψ : Fin r → R), psi_conditions Ω ψ ∧ (∀ i, ψ i ∈ cubic_rational_function_identity D m) ∧
  ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ], ∃ g ≠ (0 : Ω), universal_embedding_property k Ω R (Λ × Fin r) fun _ _ _ _ _ ι => good_function_structure_probabilistic_independence_bounds k t y ι m ((Q + card τ + 1) * m) (over_of_apply t) (g • single_element ψ ι)
def base_case_bounded_degree : Prop := valuation_axioms_and_properties.algebraic_closure_property_valuation_divisibility_property_scheme → adjoint_nilpotent_bilinear dual_algebraic_closure_Q 0
def bounded_degree_transfer_bounded_degree_family_properties : Prop := adjoint_nilpotent_bilinear dual_algebraic_closure_Q 0 → ∀ (k : Type) [Field k] [Algebra dual_algebraic_closure_Q k] (Q : ℕ), field_extension_finitely_generated dual_algebraic_closure_Q k → Algebra.trdeg dual_algebraic_closure_Q k ≤ Q → adjoint_nilpotent_bilinear k Q
def cardinality_bounded_dependence_with_constant (k : Type) {K σ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] (s : ℕ) (z : σ → K) : Prop := card σ ≤ s ∧ IsTranscendenceBasis k z ∧ finrank (adjoin k (range z)) K ≤ s ∧
  ∃ θ : K, adjoin k (insert θ (range z)) = ⊤ ∧ hensel_lift_main k z s ![θ]
def bounded_rank_division_property : Prop := bounded_growth_witness 1 fun s C => uniform_bound_forall fun k K _ _ _ _ _ _ z D => cardinality_bounded_dependence_with_constant k s z → ∀ m ≤ s, finrank k (cubic_rational_function_identity D m) ≤ C ∧ ∀ g g', full_diophantine_data D m (fun O => ht z O ^ s) g → full_diophantine_data D m (fun O => ht z O ^ s) g' → hensel_lift_main k z C ![g / g']
def polynomial_relation_property_bounded_degree_family_properties : Prop := bounded_growth_witness 1 fun s C => uniform_bound_alg_closed fun k K _ _ _ => ∀ (σ : Type) [Fintype σ] (z u : σ → K), cardinality_bounded_dependence_with_constant k s z → IsTranscendenceBasis k u → hensel_lift_main k z s u → ∃ (p : MvPolynomial σ k) (θ : K) (χ : Polynomial (adjoin k (range u))),
  p ≠ 0 ∧ p.totalDegree ≤ C ∧ adjoin (adjoin k (range u)) {θ} = ⊤ ∧ hensel_lift_main k u C z ∧ ∀ O : ValuationSubring K, Over k O → (∀ i, u i ∈ O) → O.valuation (MvPolynomial.aeval u p) = 1 → etale_coordinate_sections O θ χ
def good_basis_decomposition : Prop := bounded_growth_witness 1 fun s C => char_zero_quantifier fun k _ => derivation_approximation_framework.inductive_property_wrapper k fun Ω R τ _ _ _ _ _ _ _ _ _ _ _ t y _ => cardinality_bounded_dependence_with_constant k s (Sum.elim (algebraMap Ω R ∘ t) y) → cardinality_bounded_dependence_with_constant Ω s y ∧ ∀ (I : Type) [Fintype I] [Nonempty I], card I ≤ s →
  ∀ (A : Set τ) [Fintype ↥Aᶜ], universal_embedding_property (adjoin k (t '' A)) Ω R I fun _ _ _ _ _ ι => cardinality_bounded_dependence_with_constant (adjoin k (t '' A)) C (Z (fun i : ↥Aᶜ => t i) y ι)
def intermediate_field_existence_bounded_degree_family_properties (k : Type) [Field k] (s : ℕ) : Prop := derivation_approximation_framework.inductive_property_wrapper k fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y _ => cardinality_bounded_dependence_with_constant k s (Sum.elim (algebraMap Ω R ∘ t) y) → ∃ n > 0, n ≤ iterated_ack 6 (100 ^ 3 * (s + 1)) s ∧
  universal_embedding_property k Ω R (Fin n) fun L _ _ _ _ _ => ∃ W : IntermediateField k L, transcendence_basis_derivation_property k W ∧ Algebra.IsAlgebraic (adjoin Ω (W : Set L)) L
def emptiness_of_extension : Prop := char_zero_quantifier fun k _ => ∀ s, adjoint_nilpotent_bilinear k s → intermediate_field_existence_bounded_degree_family_properties k s
def main_theorem_hypotheses_bounded_degree_family_properties : Prop := valuation_axioms_and_properties.algebraic_closure_property_valuation_divisibility_property_scheme → base_case_bounded_degree → bounded_degree_transfer_bounded_degree_family_properties → emptiness_of_extension → effective_nullstellensatz_statement_transcendence_main_conjectures
end transcendence_main_conjectures.V
