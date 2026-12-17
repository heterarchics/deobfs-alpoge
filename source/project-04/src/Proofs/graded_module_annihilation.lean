import Proofs.spanning_set_filtration

set_option autoImplicit false
noncomputable section
namespace derivation_approximation_framework
open IntermediateField GT reduction_valuation_roth Submodule Set Filter
open transcendence_bounded_freeness.dual_pair_separation (dual_pair_separation p_basis_structure approximation_transfer_3 residue_field_of_W reduction_mod_W CompatibleResidueMapClass map_stab)
open transcendence_bounded_freeness.char_zero_reduction_valuation (good_ring def_bounded_approximation_arrays_2 GoodValuationFamily)
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)
section
variable {Ω R L τ κ I : Type} [Field Ω] [Field R] [Field L] [Algebra dual_algebraic_closure_Q Ω] [Algebra Ω R] [Algebra dual_algebraic_closure_Q R] [Algebra Ω L] [Algebra dual_algebraic_closure_Q L] [Fintype τ] [Fintype κ] [Fintype I]
  [DecidableEq τ] [DecidableEq κ] (W : def_bounded_approximation_arrays_2 dual_algebraic_closure_Q)
def set_indicator_representation (t : τ → Ω) (y : κ → R) (m N : ℕ) (P : ∀ p [CompatibleResidueMapClass (W Ω p) (W R p)], (residue_field_of_W (W R p) →+ residue_field_of_W (W R p)) → ℕ → Prop) : Prop :=
  ∀ᶠ p in approximation_transfer_3, ∀ [CompatibleResidueMapClass (W Ω p) (W R p)] C j J, p_basis_structure p (reduction_mod_W (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y) C → p = m * j + 1 → J + N = (m - 1) * j + 1 → P p C J
def submodule_filter_set (V : Submodule Ω R) (p : ℕ) (F : Set (residue_field_of_W (W R p))) : Set R := {g | g ∈ V ∧ g ∈ W R p ∧ reduction_mod_W _ g ∈ F}
def valuation_determinant_bounds (ι : I → R →ₐ[Ω] L) (p : ℕ) (F : Set R) (M : Set L) : Prop := ∀ [CompatibleResidueMapClass (W Ω p) (W L p)] (T : Submodule (residue_field_of_W (W Ω p)) (residue_field_of_W (W L p))),
  T = span _ {a | ∃ g : I → R, (∀ i, g i ∈ F) ∧ a = reduction_mod_W _ (∏ i, ι i (g i))} → T ≤ span _ {a | a ∈ T ∧ a ∈ reduction_mod_W (W L p) '' M}
def graded_module_property (t : τ → Ω) (y : κ → R) (m N ρ : ℕ) (V : Submodule Ω R) (K : ℕ → Submodule Ω R) : Prop :=
  set_indicator_representation W t y m N fun p _ C J => ∀ i ≤ ρ, ∀ g ∈ map_stab (W Ω p) (W R p) V ^ (J - i) * map_stab _ _ (K i), C g ∈ map_stab (W Ω p) (W R p) V
def unique_min_weight_coeff (t : τ → Ω) (y : κ → R) (m N : ℕ) (E K : Submodule Ω R) : Prop :=
  set_indicator_representation W t y m N fun p _ C J => is_leading_term_filtered_submodule_leading_term_transcendence p (reduction_mod_W _ ∘ y) C (map_stab (W Ω p) (W R p) E ^ J * map_stab _ _ K) (map_stab _ _ E)
end
def main_conclusion_one : Prop := inductive_property_wrapper dual_algebraic_closure_Q fun Ω R _ κ _ _ _ _ _ _ _ _ _ _ t y D => ∀ W, GoodValuationFamily W → ∀ M (x : Fin M → R) θ e N l (K : Submodule Ω R), noetherian_condition Ω y (D ·) x θ e N →
  ∀ m, m = e * (Fintype.card κ + 2) + 1 → ∀ d ∈ span_of_images Ω x ^ (m * l), d ≠ 0 → θ ^ (m * l) * d ∈ K → unique_min_weight_coeff W t y m (e * l) (multiplicative_submultiplicative Ω (D ·) x θ (Fintype.card κ + 2) 1) K
def main_conclusion_two : Prop := inductive_property_wrapper dual_algebraic_closure_Q fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D => ∀ W, GoodValuationFamily W → ∀ m > 1, ∀ N ρ (V : Submodule Ω R) (K : ℕ → Submodule Ω R), V.FG → (∀ g, g ∈ V ↔ full_diophantine_data D m (fun _ => 1) g) →
  (∀ i ≤ ρ, (K i).FG ∧ ∀ g ∈ K i, full_diophantine_data D (m * (N + i)) (fun _ => 1) g) → graded_module_property W t y m N ρ V K
def main_conclusion_three : Prop := inductive_property_wrapper dual_algebraic_closure_Q fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y _ => ∀ W, GoodValuationFamily W → ∀ m > 1, ∀ N ρ (E V : Submodule Ω R) K D', tangent_space_structure (k := dual_algebraic_closure_Q) (Sum.elim (algebraMap Ω R ∘ t) y) D' →
  V.FG → Module.finrank Ω V < ρ → E ≤ V → chain_of_boxes (D' <| .inl ·) V K ρ → graded_module_property W t y m N ρ V K → unique_min_weight_coeff W t y m N E (K 0) →
  set_indicator_representation W t y m N fun p _ C J => ∃ (F : ℕ → Submodule (residue_field_of_W (W Ω p)) (residue_field_of_W (W R p))) (n : ℕ → ℕ), F 0 = map_stab _ _ E ∧ ∀ a, n a ≤ ρ ∧ map_stab _ _ E ≤ F a ∧ F a ≤ map_stab _ _ V ∧
    surjective_pair_condition p (reduction_mod_W _ ∘ y) C (F a ^ (J - n a) * map_stab _ _ (K (n a))) (F (a + 1)) ∧ (ρ ≤ a → F a = F ρ)
def main_conclusion_four : Prop := inductive_property_wrapper dual_algebraic_closure_Q fun Ω R τ _ _ _ _ _ _ _ _ _ _ _ t y _ => ∀ W, GoodValuationFamily W → ∀ (I : Type) [Fintype I] [DecidableEq I], universal_embedding_property dual_algebraic_closure_Q Ω R I fun L _ _ _ _ ι =>
  ∀ (V : Submodule Ω R) (M : Submodule dual_algebraic_closure_Q L), V.FG → M.FG → (∀ E ≤ V, span Ω M = ∏ i, E.map (ι i).toLinearMap →
    ∀ᶠ p in approximation_transfer_3, ∀ [CompatibleResidueMapClass (W Ω p) (W R p)], valuation_determinant_bounds W ι p (submodule_filter_set W V p (map_stab (W Ω p) (W R p) E)) M) ∧
  ∀ m > 1, ∀ N ρ c l (b : Fin l → Ω) K (𝒦 : ℕ → Submodule dual_algebraic_closure_Q L), range t ⊆ range b → graded_module_property W t y m N ρ V K →
    (∀ i ≤ ρ, (K i).FG ∧ (𝒦 i).FG ∧ span Ω (𝒦 i) = ∏ j, (K i).map (ι j).toLinearMap ∧ ∃ c', ∀ g ∈ 𝒦 i, good_function_structure_probabilistic_independence_bounds dual_algebraic_closure_Q t y ι (m * (N + i)) c' b g) →
    (∀ g ∈ M, good_function_structure_probabilistic_independence_bounds dual_algebraic_closure_Q t y ι m c b g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) → ∃ M' : Submodule dual_algebraic_closure_Q L, M'.FG ∧
      (∀ g ∈ M', good_function_structure_probabilistic_independence_bounds dual_algebraic_closure_Q t y ι m (max (c - 1) ((Fintype.card τ + 1) * m)) b g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) ∧
      set_indicator_representation W t y m N fun p _ C J => ∀ i ≤ ρ, ∀ F ≤ map_stab (W Ω p) (W R p) V, ∀ F' ≤ map_stab (W Ω p) (W R p) V, surjective_pair_condition p (reduction_mod_W _ ∘ y) C (F ^ (J - i) * map_stab _ _ (K i)) F' →
        valuation_determinant_bounds W ι p (submodule_filter_set W V p F) M → valuation_determinant_bounds W ι p (submodule_filter_set W V p F') M'
def main_theorem_statement_derivation_approximation_framework : Prop := implies_full_data → height_function_diameter_properties_derivation_approximation_framework → steinberg_definition → existence_of_approximation_data_derivation_approximation_framework → uniform_approximation_bound_derivation_approximation_framework → factorization_with_degree_bound → inductive_step_over_Q → frequently_rank_product_bound → main_conclusion_one → main_conclusion_two → main_conclusion_three → main_conclusion_four → main_result_property_derivation_approximation_framework
end derivation_approximation_framework
