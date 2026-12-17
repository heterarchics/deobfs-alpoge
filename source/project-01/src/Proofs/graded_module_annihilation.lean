import Proofs.spanning_set_filtration

set_option autoImplicit false
noncomputable section
namespace derivation_approximation_framework
open IntermediateField GT reduction_valuation_roth Submodule Set Filter
open transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent (dual_basis_structure_galois_valuation_descent p_basis_structure approximation_transfer_3 lattice_structure real_span_lie CompatibleResidueMapClass d_minus)
open transcendence_bounded_freeness.char_zero_reduction_valuation (good_ring unit_congruence_pair GoodValuationFamily)
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)
section
variable {Ω R L τ κ I : Type} [Field Ω] [Field R] [Field L] [Algebra dual_algebraic_closure_Q Ω] [Algebra Ω R] [Algebra dual_algebraic_closure_Q R] [Algebra Ω L] [Algebra dual_algebraic_closure_Q L] [Fintype τ] [Fintype κ] [Fintype I]
  [DecidableEq τ] [DecidableEq κ] (W : unit_congruence_pair dual_algebraic_closure_Q)
def set_indicator_representation (t : τ → Ω) (y : κ → R) (m N : ℕ) (P : ∀ p [CompatibleResidueMapClass (W Ω p) (W R p)], (lattice_structure (W R p) →+ lattice_structure (W R p)) → ℕ → Prop) : Prop :=
  ∀ᶠ p in approximation_transfer_3, ∀ [CompatibleResidueMapClass (W Ω p) (W R p)] C j J, p_basis_structure p (real_span_lie (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y) C → p = m * j + 1 → J + N = (m - 1) * j + 1 → P p C J
def submodule_filter_set (V : Submodule Ω R) (p : ℕ) (F : Set (lattice_structure (W R p))) : Set R := {g | g ∈ V ∧ g ∈ W R p ∧ real_span_lie _ g ∈ F}
def bounded_rational_submodule (ι : I → R →ₐ[Ω] L) (p : ℕ) (F : Set R) (M : Set L) : Prop := ∀ [CompatibleResidueMapClass (W Ω p) (W L p)] (T : Submodule (lattice_structure (W Ω p)) (lattice_structure (W L p))),
  T = span _ {a | ∃ g : I → R, (∀ i, g i ∈ F) ∧ a = real_span_lie _ (∏ i, ι i (g i))} → T ≤ span _ {a | a ∈ T ∧ a ∈ real_span_lie (W L p) '' M}
def algebraically_closed_in_subfield (t : τ → Ω) (y : κ → R) (m N ρ : ℕ) (V : Submodule Ω R) (K : ℕ → Submodule Ω R) : Prop :=
  set_indicator_representation W t y m N fun p _ C J => ∀ i ≤ ρ, ∀ g ∈ d_minus (W Ω p) (W R p) V ^ (J - i) * d_minus _ _ (K i), C g ∈ d_minus (W Ω p) (W R p) V
def unique_min_weight_coeff (t : τ → Ω) (y : κ → R) (m N : ℕ) (E K : Submodule Ω R) : Prop :=
  set_indicator_representation W t y m N fun p _ C J => is_leading_term_filtered_submodule_leading_term_transcendence p (real_span_lie _ ∘ y) C (d_minus (W Ω p) (W R p) E ^ J * d_minus _ _ K) (d_minus _ _ E)
end
def main_conclusion_one : Prop := universal_over_base dual_algebraic_closure_Q fun Ω R _ κ _ _ _ _ _ _ _ _ _ _ t y D => ∀ W, GoodValuationFamily W → ∀ M (x : Fin M → R) θ e N l (K : Submodule Ω R), noetherian_condition Ω y (D ·) x θ e N →
  ∀ m, m = e * (Fintype.card κ + 2) + 1 → ∀ d ∈ card_product_bound_T Ω x ^ (m * l), d ≠ 0 → θ ^ (m * l) * d ∈ K → unique_min_weight_coeff W t y m (e * l) (multiplicative_submultiplicative Ω (D ·) x θ (Fintype.card κ + 2) 1) K
def main_conclusion_two : Prop := universal_over_base dual_algebraic_closure_Q fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D => ∀ W, GoodValuationFamily W → ∀ m > 1, ∀ N ρ (V : Submodule Ω R) (K : ℕ → Submodule Ω R), V.FG → (∀ g, g ∈ V ↔ full_data_transcendence_bounded_freeness D m (fun _ => 1) g) →
  (∀ i ≤ ρ, (K i).FG ∧ ∀ g ∈ K i, full_data_transcendence_bounded_freeness D (m * (N + i)) (fun _ => 1) g) → algebraically_closed_in_subfield W t y m N ρ V K
def main_conclusion_three : Prop := universal_over_base dual_algebraic_closure_Q fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y _ => ∀ W, GoodValuationFamily W → ∀ m > 1, ∀ N ρ (E V : Submodule Ω R) K D', tangent_space_structure (k := dual_algebraic_closure_Q) (Sum.elim (algebraMap Ω R ∘ t) y) D' →
  V.FG → Module.finrank Ω V < ρ → E ≤ V → chain_of_boxes (D' <| .inl ·) V K ρ → algebraically_closed_in_subfield W t y m N ρ V K → unique_min_weight_coeff W t y m N E (K 0) →
  set_indicator_representation W t y m N fun p _ C J => ∃ (F : ℕ → Submodule (lattice_structure (W Ω p)) (lattice_structure (W R p))) (n : ℕ → ℕ), F 0 = d_minus _ _ E ∧ ∀ a, n a ≤ ρ ∧ d_minus _ _ E ≤ F a ∧ F a ≤ d_minus _ _ V ∧
    surjective_pair_condition p (real_span_lie _ ∘ y) C (F a ^ (J - n a) * d_minus _ _ (K (n a))) (F (a + 1)) ∧ (ρ ≤ a → F a = F ρ)
def main_conclusion_four : Prop := universal_over_base dual_algebraic_closure_Q fun Ω R τ _ _ _ _ _ _ _ _ _ _ _ t y _ => ∀ W, GoodValuationFamily W → ∀ (I : Type) [Fintype I] [DecidableEq I], universal_embedding_property dual_algebraic_closure_Q Ω R I fun L _ _ _ _ ι =>
  ∀ (V : Submodule Ω R) (M : Submodule dual_algebraic_closure_Q L), V.FG → M.FG → (∀ E ≤ V, span Ω M = ∏ i, E.map (ι i).toLinearMap →
    ∀ᶠ p in approximation_transfer_3, ∀ [CompatibleResidueMapClass (W Ω p) (W R p)], bounded_rational_submodule W ι p (submodule_filter_set W V p (d_minus (W Ω p) (W R p) E)) M) ∧
  ∀ m > 1, ∀ N ρ c l (b : Fin l → Ω) K (𝒦 : ℕ → Submodule dual_algebraic_closure_Q L), range t ⊆ range b → algebraically_closed_in_subfield W t y m N ρ V K →
    (∀ i ≤ ρ, (K i).FG ∧ (𝒦 i).FG ∧ span Ω (𝒦 i) = ∏ j, (K i).map (ι j).toLinearMap ∧ ∃ c', ∀ g ∈ 𝒦 i, good_basis_data dual_algebraic_closure_Q t y ι (m * (N + i)) c' b g) →
    (∀ g ∈ M, good_basis_data dual_algebraic_closure_Q t y ι m c b g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) → ∃ M' : Submodule dual_algebraic_closure_Q L, M'.FG ∧
      (∀ g ∈ M', good_basis_data dual_algebraic_closure_Q t y ι m (max (c - 1) ((Fintype.card τ + 1) * m)) b g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) ∧
      set_indicator_representation W t y m N fun p _ C J => ∀ i ≤ ρ, ∀ F ≤ d_minus (W Ω p) (W R p) V, ∀ F' ≤ d_minus (W Ω p) (W R p) V, surjective_pair_condition p (real_span_lie _ ∘ y) C (F ^ (J - i) * d_minus _ _ (K i)) F' →
        bounded_rational_submodule W ι p (submodule_filter_set W V p F) M → bounded_rational_submodule W ι p (submodule_filter_set W V p F') M'
def main_theorem_statement_derivation_approximation_framework : Prop := dense_implies_nonempty_extension → height_function_diameter_properties_derivation_approximation_framework → steinberg_definition → exists_auxiliary_structure → uniform_approximation_bound_derivation_approximation_framework → factorization_with_degree_bound → exists_torsion_bound → derivation_submodule_filter_derivation_approximation_framework → main_conclusion_one → main_conclusion_two → main_conclusion_three → main_conclusion_four → normal_subgroup_with_representation_property
end derivation_approximation_framework
