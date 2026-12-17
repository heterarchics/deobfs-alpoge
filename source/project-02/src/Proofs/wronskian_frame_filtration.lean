import Proofs.wronskian_frame_morphism

noncomputable section

namespace bounded_height_framework.definable_field_height_frame.schneider_transcendence_height

open reduced_basis_valuation lattice_reduction_core Height derivation_extension_lattice_reduction IntermediateField Module
open scoped Classical

set_option linter.unusedVariables false

def wronskian_axioms : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (D : Derivation k F F) (r : ℕ) (e : Fin r → F),
  (∀ f g : F, bracket_expression (f • D) (fun l => g * e l) = f ^ r.choose 2 * g ^ r * bracket_expression D e) ∧
  (∀ a : Matrix (Fin r) (Fin r) k, bracket_expression D (fun l => ∑ m, a l m • e m) = a.det • bracket_expression D e) ∧
  ∀ (k' F' : Type) [Field k'] [Field F'] [Algebra k' F'] (D' : Derivation k' F' F') (j : F →+* F'),
    (∀ f, D' (j f) = j (D f)) → bracket_expression D' (j ∘ e) = j (bracket_expression D e)

def wronskian_nondegeneracy : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (D : Derivation k F F) (W : Submodule k F)
  (r r' : ℕ) (e : Fin r → F) (e' : Fin r' → F), is_basis_of k e W → is_basis_of k e' W →
    r = r' ∧ ∃ c : k, c ≠ 0 ∧ bracket_expression D e' = c • bracket_expression D e

def frame_valuation_wronskian_property : Prop := valuation_transcendence_main fun k F _ _ _ _ X => ∀ (y : valuation_subring_data_reduced_basis_valuation k F) (z : F), y.to_fin_conversion z = 1 →
  ∀ (r : ℕ) (e : Fin r → F), (∀ l, e l ≠ 0) → (Function.Injective fun l => y.to_fin_conversion (e l)) →
    bracket_expression ((z / X.D z) • X.D) e ≠ 0 ∧ y.to_fin_conversion (bracket_expression ((z / X.D z) • X.D) e) = ∑ l, y.to_fin_conversion (e l)

def frame_wronskian_rank_and_valuation_bound : Prop := valuation_transcendence_main fun k F _ _ _ _ X => 2 ≤ genus_2 k F → ∀ n : ℕ, 2 ≤ n → ∀ (r : ℕ) (e : Fin r → F),
  is_basis_of k e (X.R n 0) → r = (2 * n - 1) * (genus_2 k F - 1) ∧ bracket_expression X.D e ≠ 0 ∧ bracket_expression X.D e ∈ X.R (wt n r) 0 ∧
    ∀ y : valuation_subring_data_reduced_basis_valuation k F, y.to_fin_conversion (bracket_expression X.D e) + wt n r * X.K y ≤ r * genus_2 k F

def frame_unbounded_filtration : Prop := valuation_transcendence_main fun k F _ _ _ _ X => 2 ≤ genus_2 k F → ∀ m : ℕ, ∃ n : ℕ, 2 ≤ n ∧
  (total_count X n).Finite ∧ m ≤ (total_count X n).ncard

def frame_isomorphism_existence : Prop := ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] [Field k'] [Field F']
  [Algebra k' F'] [alg_closed_char_zero_with_transcendental_ext k' F'] (X : Frame k F) (X' : Frame k' F') (i : k →+* k') (j : F →+* F'),
  compatible_field_extension i j → ∃ π u, canonical_submodule_pair X X' i j π u

def frame_filtration_image_preservation : Prop := frame_invariant_predicate fun k F _ _ _ _ _ _ _ _ X X' _ π => 2 ≤ genus_2 k F → ∀ n : ℕ, 2 ≤ n →
  total_count X' n = π '' total_count X n

def frame_invariant_commutes_with_image : Prop := frame_invariant_predicate fun _ _ _ _ _ _ _ _ _ _ X X' i π => ∀ S, row_update_pair X' (π '' S) = i '' row_update_pair X S

def frame_finiteness_preservation : Prop := valuation_transcendence_main fun k F _ _ _ _ X => ∀ S : Set (valuation_subring_data_reduced_basis_valuation k F), S.Finite → (row_update_pair X S).Finite

def frame_valuation_wronskian_bound : Prop := uniform_property_across_extensions fun L Ω F _ _ _ _ _ _ t C => ∀ n : ℕ, 2 ≤ n → ∀ (r : ℕ) (e : Fin r → F),
  (∀ l, e l ∈ C.X.R n 0) → ∀ b, C.ν (wt n r) b (bracket_expression C.X.D e) ≤ atom_2 Ω (C.ν n b) e

def frame_height_wronskian_bound : Prop := uniform_property_across_extensions fun L Ω F _ _ _ _ _ _ t C => ∀ c ≥ (2 : ℤ), ∀ s ∈ C.X.R c 0, s ≠ 0 →
  ∀ y h, height_ratio_existence C y h → divisibility_at_point C.X c y s → (2 * genus_2 Ω F - 2) * norm_of_vector (C.ν c) s + h ≤ c * C.scaled_la_minus_delta

def height_bound_on_level_sets : Prop := uniform_property_across_extensions fun L Ω F _ _ _ _ _ _ t C => ∀ n : ℕ, 2 ≤ n → ∀ y ∈ total_count C.X n,
  ∀ h, height_ratio_existence C y h → h ≤ wt n ((2 * n - 1) * (genus_2 Ω F - 1)) * C.scaled_la_minus_delta

def volume_lower_bound_finite_set : Prop := uniform_property_across_extensions fun L Ω F _ _ _ _ _ _ t C => ∀ (η : ℝ) (T : Finset (valuation_subring_data_reduced_basis_valuation Ω F)),
  (∀ y ∈ T, ∀ h, height_ratio_existence C y h → h ≤ η) → -(3 * T.card * η) ≤ sup_value C 3 (adjoin_element_of_sequence T)

def height_bound_on_span_finite_set : Prop := uniform_property_across_extensions fun L Ω F _ _ _ _ _ _ t C => ∀ (η : ℝ) (S : Set (valuation_subring_data_reduced_basis_valuation Ω F)), S.Finite →
  (∀ y ∈ S, ∀ h, height_ratio_existence C y h → h ≤ η) → ∀ c ∈ row_update_pair C.X S, ht L t id {c} ≤ 6 * (S.ncard + 1) * η

def height_subadditivity_frame_wronskian_filtration : Prop := ∀ (L Ω K : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), transcendental_extension_setup L t →
  ∀ (i : K → Ω) (A : Finset K), ht L t i A ≤ ∑ a ∈ A, ht L t id {i a}

def span_equals_full_module_large_set : Prop := valuation_transcendence_main fun k F _ _ _ _ X => ∀ S : Set (valuation_subring_data_reduced_basis_valuation k F), 6 * genus_2 k F < S.ncard →
  Submodule.span k (pullback_uniqueness X S) = X.R 3 0

def span_structure : Prop := valuation_transcendence_main fun k F _ _ _ _ X => 2 ≤ genus_2 k F → ∀ S : Set (valuation_subring_data_reduced_basis_valuation k F),
  200 * genus_2 k F ^ 2 ≤ S.ncard → ∃ (U : Finset F) (E : divisor_data k F) (Y : Finset (valuation_subring_data_reduced_basis_valuation k F)),
    adjoin k (U : Set F) = ⊤ ∧ 0 ≤ E ∧ E.degree_2 ≤ (6 * genus_2 k F : ℕ) ∧ 4 * (6 * genus_2 k F) ^ 2 < Y.card ∧
      (∀ y ∈ Y, E y = 0) ∧ ∀ u ∈ U, u ∈ bounded_element_submodule k E ∧ ∀ y ∈ Y, y.val u ∈ row_update_pair X S

def monomial_dependence_from_vanishing : Prop := ∀ (k₀ k F : Type) [Field k₀] [Field k] [Field F] [Algebra k₀ k] [Algebra k F] [Algebra k₀ F]
  [IsScalarTower k₀ k F] [alg_closed_char_zero_with_transcendental_ext k F] (E : divisor_data k F) (e : ℕ) (Y : Finset (valuation_subring_data_reduced_basis_valuation k F)) (u v : F), 0 < e → 0 ≤ E →
  E.degree_2 ≤ e → 4 * e ^ 2 < Y.card → u ∈ bounded_element_submodule k E → v ∈ bounded_element_submodule k E →
  (∀ y ∈ Y, E y = 0 ∧ y.val u ∈ Set.range (algebraMap k₀ k) ∧ y.val v ∈ Set.range (algebraMap k₀ k)) →
    ¬LinearIndependent k₀ fun p : ℕ × ℕ => u ^ p.1 * v ^ p.2

def Sub : Prop := ∀ (k₀ k F : Type) [Field k₀] [Field k] [Field F] [Algebra k₀ k] [Algebra k F] [Algebra k₀ F]
  [IsScalarTower k₀ k F] [alg_closed_char_zero_with_transcendental_ext k F] [IsAlgClosed k₀] (U : Finset F), adjoin k (U : Set F) = ⊤ →
  (∀ u ∈ U, ∀ v ∈ U, ¬LinearIndependent k₀ fun p : ℕ × ℕ => u ^ p.1 * v ^ p.2) → galois_correspondence_structure k₀ k F

def kernel_intersection_bound : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] (d : Derivation ℤ k k),
  ∃ k₀ : Subfield k, IsAlgClosed k₀ ∧ (∀ a, d a = 0 → a ∈ k₀) ∧ (galois_correspondence_structure k₀ k F → derivation_extension_lattice_reduction.Flat F d)

def frame_branch_basis_condition : Prop := ∀ (k Ω F : Type) [Field k] [Field Ω] [Field F] [Algebra k Ω] [Algebra Ω F] (χ : Set Ω), χ.Finite →
  (∀ (Ω' F' : Type) [Field Ω'] [Field F'] [Algebra k Ω'] [Algebra Ω' F'] [IsAlgClosed Ω'] (i e : Ω →ₐ[k] Ω')
    (j j' : F →+* F'), compatible_field_extension i.toRingHom j → compatible_field_extension e.toRingHom j' → i '' χ = e '' χ) →
  ∀ c ∈ χ, IsAlgebraic (definable_intermediate_field k Ω F) c

def auxiliary_polynomial_system_height_bound_transcendence : Prop := valuation_transcendence_main fun k F _ _ _ _ X => 2 ≤ genus_2 k F → ∃ n : ℕ, 2 ≤ n ∧ (total_count X n).Finite ∧
  (row_update_pair X (total_count X n)).Finite ∧ ∀ (k₀ : Type) [Field k₀] [Algebra k₀ k] [IsAlgClosed k₀],
    row_update_pair X (total_count X n) ⊆ Set.range (algebraMap k₀ k) → galois_correspondence_structure k₀ k F

def main_conjecture_equivalent_to : Prop := wronskian_axioms
def implies_frame_wronskian_filtration_2 : Prop := wronskian_axioms → wronskian_nondegeneracy
def implies_frame_wronskian_filtration_3 : Prop := master_structure → frame_valuation_wronskian_property
def four_prop_implies : Prop := master_structure → wronskian_axioms → wronskian_nondegeneracy → frame_valuation_wronskian_property → frame_wronskian_rank_and_valuation_bound
def three_prop_implies : Prop := master_structure → wronskian_nondegeneracy → frame_wronskian_rank_and_valuation_bound → frame_unbounded_filtration
def active_vertex_implies_frame_isomorphism_existence : Prop := master_structure → frame_isomorphism_existence
def active_vertex_wronskian_implies_filtration_image_preservation : Prop := master_structure → wronskian_axioms → wronskian_nondegeneracy → frame_wronskian_rank_and_valuation_bound → frame_filtration_image_preservation
def active_vertex_implies_frame_invariant_commutes_with_image : Prop := master_structure → frame_invariant_commutes_with_image
def active_vertex_implies_frame_finiteness_preservation : Prop := master_structure → frame_finiteness_preservation
def active_vertex_wronskian_implies_valuation_wronskian_bound : Prop := master_structure → wronskian_axioms → frame_valuation_wronskian_bound
def active_vertex_implies_frame_height_wronskian_bound : Prop := master_structure → frame_height_wronskian_bound
def active_vertex_implies_multi_hypothesis_chain : Prop := master_structure → frame_wronskian_rank_and_valuation_bound → frame_valuation_wronskian_bound → frame_height_wronskian_bound → height_bound_on_level_sets
def active_vertex_implies_volume_lower_bound : Prop := master_structure → volume_lower_bound_finite_set
def active_vertex_and_volume_bound_implies_height_on_span : Prop := master_structure → volume_lower_bound_finite_set → height_bound_on_span_finite_set
def active_vertex_implies_height_subadditivity : Prop := master_structure → height_subadditivity_frame_wronskian_filtration
def active_vertex_implies_span_equals_full_module : Prop := master_structure → span_equals_full_module_large_set
def active_vertex_and_span_implies_span_structure : Prop := master_structure → span_equals_full_module_large_set → span_structure
def linear_dependence_implication : Prop := master_structure → monomial_dependence_from_vanishing
def active_vertex_implies_extending_reduced_basis : Prop := Sub
def localization_and_integral_closure : Prop := master_structure → kernel_intersection_bound
def good_element_alias : Prop := frame_branch_basis_condition
def field_implication_seven_hypotheses_to : Prop := frame_unbounded_filtration → frame_finiteness_preservation → span_structure → monomial_dependence_from_vanishing → Sub → auxiliary_polynomial_system_height_bound_transcendence
def weight_set_to_generic_point_implication : Prop := master_structure → auxiliary_polynomial_system_height_bound_transcendence → kernel_intersection_bound → frame_isomorphism_existence → frame_filtration_image_preservation → frame_invariant_commutes_with_image → height_bound_on_level_sets → height_bound_on_span_finite_set →
  height_subadditivity_frame_wronskian_filtration → growth_param_conditions
def linear_independence_from_norm_bound_implies_main_conjecture : Prop := master_structure → auxiliary_polynomial_system_height_bound_transcendence → frame_branch_basis_condition → frame_isomorphism_existence → frame_filtration_image_preservation → frame_invariant_commutes_with_image → dual_extension_main_theorem

end bounded_height_framework.definable_field_height_frame.schneider_transcendence_height
