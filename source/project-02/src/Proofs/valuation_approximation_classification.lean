import Proofs.transcendental_valuation_approx

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.counting_bound_axioms

open Module Polynomial IntermediateField
open scoped NNReal Classical

set_option linter.unusedVariables false

def finite_separation_property : Prop := unconditional_valuation_extension_property fun L Ω F _ _ _ _ _ b S V =>
  ∀ f (B : Finset S.dependent_pair_type), solution_completeness b V.v f → (∀ β ∈ B, V.is_wth_power_form f β) →
  ∃ g ∈ V.A Ω f, ∀ β ∈ B, ∀ β' ∈ B, V.ev β g = V.ev β' g → V.affine_line_cover_data Ω f β β'

def prop_separation : Prop := valuation_boundedness_condition → finite_separation_property

def basis_element_not_in_span : Prop := unconditional_valuation_extension_property fun L Ω F _ _ _ _ _ b S V =>
  ∀ f (φ : F → L), solution_completeness b V.v f →
  (∀ a ∈ V.A Ω f, ∀ a' ∈ V.A Ω f, φ (a + a') = φ a + φ a' ∧ φ (a * a') = φ a * φ a') →
  (∀ (c : Ω) (l : L), b (c - algebraMap L Ω l) < 1 → φ (algebraMap Ω F c) = l) →
    ∃ β, V.is_wth_power_form f β ∧ ∀ a ∈ V.A Ω f, V.ev β a = φ a

def ring_homomorphism_extension_prop : Prop := conjecture_bundle_reduced_basis_valuation → gauss_norm_exists → transcendental_rational_approximation → bounded_module_condition_valuation_residue_field_approximation → valuation_boundedness_condition → pullback_context → valuation_root_multiplicity_correspondence → basis_element_not_in_span

def special_inverse_set : Prop := unconditional_valuation_extension_property fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, solution_completeness b V.v f →
  (∀ x : valuation_subring_data_reduced_basis_valuation Ω F, x.upper_tail_sup 0 f → b (x.val f) ≤ 1 → ∃ β, V.height_function_structure_valuation_module_main_theorems b f β x) ∧
  ∀ w : Valuation F ℝ≥0, (∀ c, w (algebraMap Ω F c) = b c) → w f ≤ 1 → (∃ i, V.v i = w) ∨
    ∃ β, V.is_wth_power_form f β ∧ ∀ a ∈ V.A Ω f, w (a - card_le_pow_self Ω (V.ev β a)) < 1

def approximation_classification_chain : Prop := conjecture_bundle_reduced_basis_valuation → transcendental_valuation_characterization → valuation_boundedness_condition → basis_element_not_in_span → special_inverse_set

def partial_fraction_decomposition_valuation_residue_field_approximation_2 : Prop := unconditional_valuation_extension_property fun L Ω F _ _ _ _ _ b S V =>
  ∀ f (l : L), solution_completeness b V.v f → solution_completeness b V.v (f - card_le_pow_self Ω l)⁻¹ ∧
  (∀ β, (V.is_wth_power_form (f - card_le_pow_self Ω l)⁻¹ β ↔ ¬(V.is_wth_power_form f β ∧ V.ev β f = l)) ∧
    (¬V.is_wth_power_form f β ↔ V.is_wth_power_form (f - card_le_pow_self Ω l)⁻¹ β ∧ V.ev β (f - card_le_pow_self Ω l)⁻¹ = 0)) ∧
  ∀ β β', V.affine_line_cover_data Ω f β β' → V.ev β f ≠ l → V.affine_line_cover_data Ω (f - card_le_pow_self Ω l)⁻¹ β β'

def partial_fraction_decomposition_chain : Prop := conjecture_bundle_reduced_basis_valuation → transcendental_valuation_characterization → bounded_module_condition_valuation_residue_field_approximation → valuation_boundedness_condition → partial_fraction_decomposition_valuation_residue_field_approximation_2

def ext_compatibility_structure : Prop := unconditional_valuation_extension_property fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, solution_completeness b V.v f → ∀ g ∈ V.A Ω f, ∃ n : ℕ, ∀ ν : L,
  solution_completeness b V.v (f ^ n + card_le_pow_self Ω ν * g) ∧ (∀ x : valuation_subring_data_reduced_basis_valuation Ω F, x.upper_tail_sup 0 (f ^ n + card_le_pow_self Ω ν * g) ↔ x.upper_tail_sup 0 f) ∧
    ∀ β, V.is_wth_power_form (f ^ n + card_le_pow_self Ω ν * g) β ↔ V.is_wth_power_form f β

def perturbation_property_chain : Prop := conjecture_bundle_reduced_basis_valuation → transcendental_valuation_characterization → bounded_module_condition_valuation_residue_field_approximation → valuation_boundedness_condition → ext_compatibility_structure

def unit_quotient_valuation_residue : Prop := unconditional_valuation_extension_property fun L Ω F _ _ _ _ _ b S V =>
  ∀ f β, solution_completeness b V.v f → V.is_wth_power_form f β → ∀ a ∈ V.A Ω f, (∀ i, V.v i a = 1) →
  ∑ᶠ (x) (_ : V.height_function_structure_valuation_module_main_theorems b f β x), x.to_fin_conversion a = ∑ᶠ (β') (_ : V.affine_line_cover_data Ω f β β'), β'.2.to_fin_conversion (V.red β'.1 a)

def prop_implication_f_extended_scheme_cofinal_bounds : Prop := conjecture_bundle_reduced_basis_valuation → bounded_module_condition_valuation_residue_field_approximation → valuation_boundedness_condition → pullback_context → finite_separation_property → special_inverse_set → ext_compatibility_structure → unit_quotient_valuation_residue

def lipschitz_gradient_closure : Prop := unconditional_valuation_extension_property fun L Ω F _ _ _ _ _ b S V =>
  ∀ f β a, solution_completeness b V.v f → V.is_wth_power_form f β → a ≠ 0 →
  ∑ᶠ (x) (_ : V.height_function_structure_valuation_module_main_theorems b f β x), x.to_fin_conversion a = ∑ᶠ (β') (_ : V.affine_line_cover_data Ω f β β'), V.lift_to_pair_construction Ω β' a

def nonzero_valuation_sum_identity_conditional : Prop := conjecture_bundle_reduced_basis_valuation → gauss_norm_exists → transcendental_rational_approximation → approximation_sequence → bounded_module_condition_valuation_residue_field_approximation → valuation_boundedness_condition → unit_quotient_valuation_residue → lipschitz_gradient_closure

def submodule_rank_bound_valuation_residue_field_approximation : Prop := unconditional_valuation_extension_property fun L Ω F _ _ _ _ _ b S V =>
  ∀ (W : Submodule Ω F) (U : Submodule L (∀ i, S.K i)), has_orthogonal_basis b (sup_valuation_family V.v) W →
  Module.Finite L U → (∀ a ∈ W, (∀ i, V.v i a ≤ 1) → (fun i => V.red i a) ∈ U) → finrank Ω W ≤ finrank L U ∧
    (finrank L U ≤ finrank Ω W → ∀ y ∈ U, ∃ a ∈ W, ∀ i, V.v i a ≤ 1 ∧ V.red i a = y i)

def submodule_rank_bound_conditional_valuation_residue_field_approximation_3 : Prop := bounded_module_condition_valuation_residue_field_approximation → submodule_rank_bound_valuation_residue_field_approximation

def approximation_submodule_existence : Prop :=
  ∀ (L : Type) [Field L] (S : galois_frame_structure L) (y : ∀ i, S.K i) (B : Finset S.dependent_pair_type) (π : S.dependent_pair_type → S.dependent_pair_type),
  (∀ i (l : L), y i ≠ algebraMap L _ l) → (∀ β ∈ B, β.2.upper_tail_sup 0 (y β.1) ∧ (π β).2.upper_tail_sup 0 (y (π β).1) ∧ π β ∉ B) →
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ U : Submodule L (∀ i, S.K i), Module.Finite L U ∧
      (∀ q, q ∈ U ↔ (∀ β : S.dependent_pair_type, β.2.upper_tail_sup (n * min 0 (β.2.to_fin_conversion (y β.1))) (q β.1)) ∧
        ∀ β ∈ B, β.2.val (q β.1) = (π β).2.val (q (π β).1)) ∧
      (finrank L U + B.card + ∑ i, genus_2 L (S.K i) : ℤ) = n * ∑ i, (property_closed_under_division L (y i)).derivation_negativity_degree + S.n

def approximation_submodule_existence_conditional_valuation_residue_field_approximation_2 : Prop := conjecture_bundle_reduced_basis_valuation → approximation_submodule_existence

def valuation_bound_and_surjectivity : Prop := unconditional_valuation_extension_property fun L Ω F _ _ _ _ _ b S V =>
  ∀ f (B : Finset S.dependent_pair_type) (π : S.dependent_pair_type → S.dependent_pair_type), solution_completeness b V.v f →
  (∀ β ∈ B, V.affine_line_cover_data Ω f β (π β) ∧ π β ∉ B) → ∑ i, genus_2 L (S.K i) + B.card + 1 ≤ genus_2 Ω F + S.n ∧
    (genus_2 Ω F + S.n ≤ ∑ i, genus_2 L (S.K i) + B.card + 1 → ∀ q : ∀ i, S.K i,
      (∀ β, V.is_wth_power_form f β → β.2.upper_tail_sup 0 (q β.1)) → (∀ β ∈ B, β.2.val (q β.1) = (π β).2.val (q (π β).1)) →
        ∃ a ∈ V.A Ω f, ∀ i, V.red i a = q i)

def valuation_bound_surjectivity_implication : Prop := conjecture_bundle_reduced_basis_valuation → transcendental_valuation_characterization → finite_dim_submodule_bound → bounded_module_condition_valuation_residue_field_approximation → valuation_boundedness_condition → degree_additivity_under_valuation → submodule_rank_bound_valuation_residue_field_approximation → approximation_submodule_existence → valuation_bound_and_surjectivity

def special_pair_structure : Prop := unconditional_valuation_extension_property fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, V.counting_bound_axioms b f →
  2 * (genus_2 Ω F + S.n) = 2 * ∑ i, genus_2 L (S.K i) + S.count_in_N.card + 2 ∧
  (∀ q : ∀ i, S.K i, (∀ β, V.is_wth_power_form f β → β.2.upper_tail_sup 0 (q β.1)) →
    (∀ β ∈ S.count_in_N, β.2.val (q β.1) = (S.H_dominates_image β).2.val (q (S.H_dominates_image β).1)) → ∃ a ∈ V.A Ω f, ∀ i, V.red i a = q i) ∧
  ∀ β β', V.is_wth_power_form f β → (V.affine_line_cover_data Ω f β β' ↔ β' = β ∨ β' = S.H_dominates_image β)

def special_pair_structure_conditional : Prop := conjecture_bundle_reduced_basis_valuation → bounded_module_condition_valuation_residue_field_approximation → valuation_boundedness_condition → valuation_bound_and_surjectivity → special_pair_structure

def scaling_element_existence : Prop := unconditional_valuation_extension_property fun L Ω F _ _ _ _ _ b S V =>
  ∀ f (β : S.dependent_pair_type) (y : S.K β.1), V.counting_bound_axioms b f → V.is_wth_power_form f β → β.2.upper_tail_sup 0 y →
  ∃ s ∈ V.A Ω f, ∃ a ∈ V.A Ω f, V.ev β s = 1 ∧ (∀ i, i ≠ β.1 → i ≠ (S.H_dominates_image β).1 → V.v i s < 1) ∧
    V.red β.1 a = y * V.red β.1 s ∧ (β ∈ S.count_in_N → V.red (S.H_dominates_image β).1 a = β.2.val y • V.red (S.H_dominates_image β).1 s)

def scaling_element_existence_conditional : Prop := conjecture_bundle_reduced_basis_valuation → bounded_module_condition_valuation_residue_field_approximation → valuation_boundedness_condition → special_pair_structure → scaling_element_existence

def height_one_localization_lift : Prop := unconditional_valuation_extension_property fun L Ω F _ _ _ _ _ b S V =>
  ∀ f β, V.counting_bound_axioms b f → V.is_wth_power_form f β → ∀ a ∈ V.Loc β (V.height_function_structure_valuation_module_main_theorems b f β),
  ∃ s ∈ V.A Ω f, V.ev β s = 1 ∧ s * a ∈ V.A Ω f

def implication_integral_to_extended_scheme_height_properties_4 : Prop := conjecture_bundle_reduced_basis_valuation → bounded_module_condition_valuation_residue_field_approximation → valuation_boundedness_condition → scaling_element_existence → height_one_localization_lift

def germ_factorization_property : Prop := unconditional_valuation_extension_property fun L Ω F _ _ _ _ _ b S V =>
  ∀ f β, V.counting_bound_axioms b f → V.is_wth_power_form f β → V.Germ b β (V.height_function_structure_valuation_module_main_theorems b f β)

def base_implies_germ : Prop := conjecture_bundle_reduced_basis_valuation → bounded_module_condition_valuation_residue_field_approximation → valuation_boundedness_condition → lipschitz_gradient_closure → special_pair_structure → scaling_element_existence → height_one_localization_lift → germ_factorization_property

def monomial_dependence_from_vanishing : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] (C : valuation_subring_data_reduced_basis_valuation k F → Prop) (u : F)
  (n : ℕ) (r : Fin (n + 1) → F), u ≠ 0 → (∀ x, C x → x.upper_tail_sup 0 u ∧ ∀ j, x.upper_tail_sup 0 (r j)) →
  ∑ᶠ (x) (_ : C x), x.to_fin_conversion u = n → ∃ c : Fin (n + 1) → k, c ≠ 0 ∧ ∀ x, C x → x.upper_tail_sup 0 ((∑ j, c j • r j) / u)

def linear_dependence_implication : Prop := conjecture_bundle_reduced_basis_valuation → monomial_dependence_from_vanishing

def germ_decomposition_property : Prop := unconditional_valuation_extension_property fun L Ω F _ _ _ _ _ b S V =>
  ∀ β ∈ S.count_in_N, ∀ C, V.Germ b β C → V.Germ b (S.H_dominates_image β) C →
  ∀ a ∈ V.Loc β C, ∀ a' ∈ V.Loc β C, β.2.to_fin_conversion (V.red β.1 a) = 1 → V.v (S.H_dominates_image β).1 a < 1 →
  (S.H_dominates_image β).2.to_fin_conversion (V.red (S.H_dominates_image β).1 a') = 1 → V.v β.1 a' < 1 → ∀ r ∈ V.Loc β C,
    ∃ e : Ω, b e ≤ 1 ∧ ∃ r₁ ∈ V.Loc β C, ∃ r₂ ∈ V.Loc β C, r = algebraMap Ω F e + a * r₁ + a' * r₂

def germ_decomposition_implication : Prop := conjecture_bundle_reduced_basis_valuation → bounded_module_condition_valuation_residue_field_approximation → monomial_dependence_from_vanishing → germ_decomposition_property

def valuation_bound_property_valuation_residue_field_approximation : Prop := unconditional_valuation_extension_property fun L Ω F _ _ _ _ _ b S V =>
  ∀ β ∈ S.count_in_N, ∀ C t, V.Germ b β C → V.Germ b (S.H_dominates_image β) C →
  V.section_data β (S.H_dominates_image β) C t → ∃ s : ℝ≥0, 0 < s ∧ ∀ a ∈ V.Loc β C, β.2.to_fin_conversion (V.red β.1 a) = 1 → s ≤ V.v (S.H_dominates_image β).1 a

def valuation_bound_implication_valuation_residue_field_approximation : Prop := conjecture_bundle_reduced_basis_valuation → bounded_module_condition_valuation_residue_field_approximation → valuation_bound_property_valuation_residue_field_approximation

def product_valuation_property : Prop := unconditional_valuation_extension_property fun L Ω F _ _ _ _ _ b S V =>
  ∀ β ∈ S.count_in_N, ∀ C t, V.Germ b β C → V.Germ b (S.H_dominates_image β) C →
  V.section_data β (S.H_dominates_image β) C t → ∃ x ∈ V.Loc β C, ∃ y ∈ V.Loc β C, β.2.to_fin_conversion (V.red β.1 x) = 1 ∧
    (S.H_dominates_image β).2.to_fin_conversion (V.red (S.H_dominates_image β).1 y) = 1 ∧ ∃ c, c ≠ 0 ∧ b c < 1 ∧ x * y = algebraMap Ω F c

def product_valuation_implication_valuation_residue_field_approximation_2 : Prop := conjecture_bundle_reduced_basis_valuation → bounded_module_condition_valuation_residue_field_approximation → germ_decomposition_property → valuation_bound_property_valuation_residue_field_approximation → product_valuation_property

def inverse_valuation_property_valuation_residue_field_approximation : Prop := unconditional_valuation_extension_property fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, V.counting_bound_axioms b f → ∃ l : L, V.counting_bound_axioms b (f - card_le_pow_self Ω l)⁻¹

def inverse_valuation_implication : Prop := partial_fraction_decomposition_valuation_residue_field_approximation_2 → inverse_valuation_property_valuation_residue_field_approximation

def valuation_root_bound_property_valuation_residue_field_approximation : Prop := unconditional_valuation_extension_property fun L Ω F _ _ _ _ _ b S V =>
  ∀ f (w : Valuation F ℝ≥0), V.counting_bound_axioms b f → (∀ c, w (algebraMap Ω F c) = b c) →
  w f ≤ 1 → ∃ β, V.is_wth_power_form f β ∧ (w f < 1 → V.ev β f = 0) ∧ ∀ a ∈ V.Loc β (V.height_function_structure_valuation_module_main_theorems b f β), w a ≤ 1

def valuation_root_bound_implication : Prop := transcendental_valuation_characterization → valuation_boundedness_condition → special_inverse_set → height_one_localization_lift → valuation_root_bound_property_valuation_residue_field_approximation

def abelian_data : Prop := unconditional_valuation_extension_property fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, V.counting_bound_axioms b f → ∃ sp : valuation_subring_data_reduced_basis_valuation Ω F → S.dependent_pair_type,
  (∀ β, V.Germ b β fun x => sp x = β ∨ sp x = S.H_dominates_image β) ∧
  (∀ β ∈ S.count_in_N, ∀ x, sp x = β ∨ sp x = S.H_dominates_image β ↔ V.height_function_structure_valuation_module_main_theorems b f β x) ∧
  ∀ w : Valuation F ℝ≥0, (∀ c, w (algebraMap Ω F c) = b c) →
    ∃ β, ∀ a ∈ V.Loc β fun x => sp x = β ∨ sp x = S.H_dominates_image β, w a ≤ 1

def splitting_field_implication : Prop := conjecture_bundle_reduced_basis_valuation → valuation_boundedness_condition → special_inverse_set → partial_fraction_decomposition_valuation_residue_field_approximation_2 → special_pair_structure → germ_factorization_property → inverse_valuation_property_valuation_residue_field_approximation → valuation_root_bound_property_valuation_residue_field_approximation → abelian_data

def sieve_property_bounds : Prop := unconditional_valuation_extension_property fun L Ω F _ _ _ _ _ b S V =>
  ∀ f (X : Frame Ω F), V.counting_bound_axioms b f →
  (∀ β ∈ S.count_in_N, ∃ t, V.section_data β (S.H_dominates_image β) (V.height_function_structure_valuation_module_main_theorems b f β) t) → ∃ sp par, full_reduction_structure_axioms X b ⟨V, sp, par⟩

def valuation_frame_solution_existence_hypotheses : Prop := conjecture_bundle_reduced_basis_valuation → transcendental_valuation_characterization → derivation_full_space_bound → bounded_module_condition_valuation_residue_field_approximation → finite_module_span_condition → special_pair_structure → product_valuation_property → abelian_data → sieve_property_bounds

def finite_set_approximation_property_valuation_residue_field_approximation_2 : Prop :=
  ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (b : Valuation Ω ℝ≥0), rank_one_valuation_extension L b →
  ∀ B : Finset Ω, ∃ p, separating_polynomial_condition b B p

def finite_set_approximation_property_alias : Prop := finite_set_approximation_property_valuation_residue_field_approximation_2

def off_diagonal_sum_valuation_bound : Prop := unconditional_valuation_property_lift fun L Ω F _ _ _ _ _ b =>
  ∀ (x : F) (B : Finset Ω) (p : Ω × Ω → Ω) (w : Valuation F ℝ≥0), separating_polynomial_condition b B p → ∀ π₀ ∈ B.offDiag,
  valuation_subring_condition_Frame b w (affine_ratio_map x π₀.1 π₀.2) → (∀ π ∈ B.offDiag, w (cross_ratio_term x p π) ≤ 1) ∧ valuation_subring_condition_Frame b w (∑ π ∈ B.offDiag, cross_ratio_term x p π)

def off_diagonal_sum_valuation_bound_hypotheses : Prop := gauss_norm_exists → transcendental_valuation_characterization → transcendental_rational_approximation → off_diagonal_sum_valuation_bound

def off_diagonal_nonvanishing_property : Prop := unconditional_valuation_property_lift fun L Ω F _ _ _ _ _ b =>
  ∀ (x : F) (B : Finset Ω) (p : Ω × Ω → Ω) (w : Valuation F ℝ≥0), separating_polynomial_condition b B p →
  (∀ c, x ≠ algebraMap Ω F c) → valuation_subring_condition_Frame b w (∑ π ∈ B.offDiag, cross_ratio_term x p π) →
    ∃ π ∈ B.offDiag, valuation_subring_condition_Frame b w (affine_ratio_map x π.1 π.2)

def off_diagonal_nonvanishing_hypotheses : Prop := transcendental_valuation_characterization → off_diagonal_nonvanishing_property

def off_diagonal_valuation_membership_property : Prop := unconditional_valuation_property_lift fun L Ω F _ _ _ _ _ b =>
  ∀ [alg_closed_char_zero_with_transcendental_ext Ω F] (x : F) (B : Finset Ω) (p : Ω × Ω → Ω) (y : valuation_subring_data_reduced_basis_valuation Ω F), separating_polynomial_condition b B p →
  (∀ c, x ≠ algebraMap Ω F c) → (y.upper_tail_sup 0 (∑ π ∈ B.offDiag, cross_ratio_term x p π) → ∀ π ∈ B.offDiag, y.upper_tail_sup 0 (cross_ratio_term x p π)) ∧
    ((y.upper_tail_sup 0 x → y.val x ∈ B) → y.upper_tail_sup 0 (∑ π ∈ B.offDiag, cross_ratio_term x p π) ∧ b (y.val (∑ π ∈ B.offDiag, cross_ratio_term x p π)) ≤ 1)

def off_diagonal_valuation_membership_hypotheses : Prop := conjecture_bundle_reduced_basis_valuation → off_diagonal_valuation_membership_property

def off_diagonal_valuation_transfer_property : Prop := unconditional_valuation_extension_property fun L Ω F _ _ _ _ _ b S V =>
  ∀ (x : F) (B : Finset Ω) (p : Ω × Ω → Ω) (β : S.dependent_pair_type), separating_polynomial_condition b B p → ∀ π₀ ∈ B.offDiag,
  V.z β.1 = affine_ratio_map x π₀.1 π₀.2 → ¬β.2.upper_tail_sup 0 (S.X β.1).x → ∀ π ∈ B.offDiag, V.is_wth_power_form (cross_ratio_term x p π) β

def off_diagonal_valuation_transfer_hypotheses : Prop := conjecture_bundle_reduced_basis_valuation → bounded_module_condition_valuation_residue_field_approximation → off_diagonal_valuation_transfer_property

def frame_valuation_factorization_property : Prop := unconditional_valuation_property_lift fun L Ω F _ _ _ _ _ b =>
  ∀ [alg_closed_char_zero_with_transcendental_ext Ω F] (X : Frame Ω F) (B : Finset Ω), B.offDiag.Nonempty →
  (∀ y : valuation_subring_data_reduced_basis_valuation Ω F, y.upper_tail_sup 0 X.x → X.K y ≠ 0 → y.val X.x ∈ B) →
    ∃ (S : galois_frame_structure L) (V : valuation_reduction_data_reduced_basis_valuation F S) (f : F), compatible_valuation_axioms b V ∧ V.tree_data_witt_verschiebung_filtration_2 b X B f ∧
      ∀ w, (∃ i, V.v i = w) ↔ ∃ π ∈ B.offDiag, valuation_subring_condition_Frame b w (affine_ratio_map X.x π.1 π.2)

def main_theorem_hypotheses_valuation_residue_field_approximation_2 : Prop := conjecture_bundle_reduced_basis_valuation → transcendental_valuation_characterization → transcendental_rational_approximation → transcendental_valuation_property → short_element_data → bounded_module_condition_valuation_residue_field_approximation → finite_set_approximation_property_valuation_residue_field_approximation_2 →
  off_diagonal_sum_valuation_bound → off_diagonal_nonvanishing_property → off_diagonal_valuation_membership_property → off_diagonal_valuation_transfer_property → frame_valuation_factorization_property

def transcendence_height_bounds : Prop := unconditional_valuation_extension_property fun L Ω F _ _ _ _ _ b S V =>
  ∀ (X : Frame Ω F) B f, V.tree_data_witt_verschiebung_filtration_2 b X B f → ∀ π ∈ B.offDiag, ∀ β,
  (∀ β', V.affine_line_cover_data Ω f β β' → (V.divisibility_at_point β (affine_ratio_map X.x π.1 π.2)⁻¹ → V.divisibility_at_point β' (affine_ratio_map X.x π.1 π.2)⁻¹) ∧
    ∀ e, b (e - π.1) ≤ b (π.2 - π.1) → V.divisibility_at_point β (affine_ratio_map X.x e (e + π.2 - π.1)) → V.divisibility_at_point β' (affine_ratio_map X.x e (e + π.2 - π.1))) ∧
  ∀ y e, V.height_function_structure_valuation_module_main_theorems b f β y → y.upper_tail_sup 0 X.x → y.val X.x = e → e ∈ B → b (e - π.1) ≤ b (π.2 - π.1) →
    V.divisibility_at_point β (affine_ratio_map X.x e (e + π.2 - π.1))

def lift_preserves_property_d_prop : Prop := conjecture_bundle_reduced_basis_valuation → bounded_module_condition_valuation_residue_field_approximation → valuation_boundedness_condition → transcendence_height_bounds

def unique_root_existence : Prop := unconditional_valuation_extension_property fun L Ω F _ _ _ _ _ b S V =>
  ∀ (X : Frame Ω F) B f β, V.tree_data_witt_verschiebung_filtration_2 b X B f → V.is_wth_power_form f β → ∃ a : Ω,
  (∀ β', V.affine_line_cover_data Ω f β β' → V.lift_to_pair_construction Ω β' (X.x - algebraMap Ω F a) ≠ 0) ∧
    ∀ y, V.height_function_structure_valuation_module_main_theorems b f β y → y.upper_tail_sup 0 X.x → y.val X.x ∈ B → y.val X.x = a

def unique_root_existence_conditional : Prop := conjecture_bundle_reduced_basis_valuation → transcendental_valuation_characterization → bounded_module_condition_valuation_residue_field_approximation → valuation_boundedness_condition → transcendence_height_bounds → unique_root_existence

def kappa_formula_for_linear_shift : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] (X : Frame k F) (P : valuation_subring_data_reduced_basis_valuation k F),
  (∀ c : k, X.x ≠ algebraMap k F c) ∧ (P.upper_tail_sup 0 X.x → 0 ≤ X.K P) ∧ ∀ u c : k, u ≠ 0 →
    P.to_fin_conversion (u • X.x + algebraMap k F c) ≠ 0 → X.K P = P.to_fin_conversion (u • X.x + algebraMap k F c) - 1

def kappa_formula_conditional : Prop := conjecture_bundle_reduced_basis_valuation → kappa_formula_for_linear_shift

def up_minus_formula : Prop := unconditional_valuation_extension_property fun L Ω F _ _ _ _ _ b S V =>
  ∀ (X : Frame Ω F) B f β (a : Ω), V.tree_data_witt_verschiebung_filtration_2 b X B f → V.is_wth_power_form f β →
  (∀ β', V.affine_line_cover_data Ω f β β' → V.lift_to_pair_construction Ω β' (X.x - algebraMap Ω F a) ≠ 0) →
  (∀ y, V.height_function_structure_valuation_module_main_theorems b f β y → y.upper_tail_sup 0 X.x → y.val X.x ∈ B → y.val X.x = a) →
    (∀ β', V.affine_line_cover_data Ω f β β' → S.index_degree β' = V.lift_to_pair_construction Ω β' (X.x - algebraMap Ω F a) - 1) ∧
    V.up b X f β - V.val_tendsto_inf Ω f β =
      V.count_in_set Ω f β - {y | V.height_function_structure_valuation_module_main_theorems b f β y ∧ y.to_fin_conversion (X.x - algebraMap Ω F a) ≠ 0}.ncard

def up_minus_formula_conditional : Prop := conjecture_bundle_reduced_basis_valuation → bounded_module_condition_valuation_residue_field_approximation → valuation_boundedness_condition → lipschitz_gradient_closure → kappa_formula_for_linear_shift → up_minus_formula

def up_minus_bounds : Prop := unconditional_valuation_extension_property fun L Ω F _ _ _ _ _ b S V =>
  ∀ (X : Frame Ω F) B f β, V.tree_data_witt_verschiebung_filtration_2 b X B f → V.is_wth_power_form f β →
  V.up b X f β - V.val_tendsto_inf Ω f β ≤ 2 * ((V.count_in_set Ω f β : ℤ) - 1) ∧
    (2 * ((V.count_in_set Ω f β : ℤ) - 1) ≤ V.up b X f β - V.val_tendsto_inf Ω f β → V.admissible_growth b X f β)

def up_minus_bounds_conditional : Prop := conjecture_bundle_reduced_basis_valuation → bounded_module_condition_valuation_residue_field_approximation → valuation_boundedness_condition → lipschitz_gradient_closure → unique_root_existence → kappa_formula_for_linear_shift → up_minus_formula → up_minus_bounds

def finset_sum_bound : Prop := unconditional_valuation_extension_property fun L Ω F _ _ _ _ _ b S V =>
  ∀ (X : Frame Ω F) B f β₀, V.tree_data_witt_verschiebung_filtration_2 b X B f → V.is_wth_power_form f β₀ →
  ∃ R : Finset S.dependent_pair_type, β₀ ∈ R ∧ V.eventually_proj_converges Ω f R ∧ ∑ β ∈ R, V.up b X f β = 2 * (genus_2 Ω F : ℤ) - 2 ∧
    ∑ β ∈ R, V.val_tendsto_inf Ω f β ≤ ∑ i, (2 * (genus_2 L (S.K i) : ℤ) - 2)

def finset_sum_bound_conditional : Prop := conjecture_bundle_reduced_basis_valuation → valuation_boundedness_condition → special_inverse_set → kappa_formula_for_linear_shift → finset_sum_bound

def degree_plus_cardinality_inequality : Prop := unconditional_valuation_extension_property fun L Ω F _ _ _ _ _ b S V =>
  ∀ f (R : Finset S.dependent_pair_type), solution_completeness b V.v f → V.eventually_proj_converges Ω f R →
  ∑ i, (genus_2 L (S.K i) : ℤ) + ∑ β ∈ R, ((V.count_in_set Ω f β : ℤ) - 1) + 1 ≤ genus_2 Ω F + S.n

def degree_cardinality_inequality_conditional : Prop := valuation_boundedness_condition → valuation_bound_and_surjectivity → degree_plus_cardinality_inequality

def reverse_degree_cardinality_inequality : Prop := unconditional_valuation_extension_property fun L Ω F _ _ _ _ _ b S V =>
  ∀ (X : Frame Ω F) B f, V.tree_data_witt_verschiebung_filtration_2 b X B f → (∀ β, V.is_wth_power_form f β → V.admissible_growth b X f β) ∧
  ∃ R : Finset S.dependent_pair_type, V.eventually_proj_converges Ω f R ∧
    (genus_2 Ω F + S.n : ℤ) ≤ ∑ i, (genus_2 L (S.K i) : ℤ) + ∑ β ∈ R, ((V.count_in_set Ω f β : ℤ) - 1) + 1

def hypotheses_for_reverse_degree_cardinality : Prop := valuation_boundedness_condition → up_minus_bounds → finset_sum_bound → degree_plus_cardinality_inequality → reverse_degree_cardinality_inequality

def refined_structure_existence : Prop := unconditional_valuation_extension_property fun L Ω F _ _ _ _ _ b S V =>
  ∀ (X : Frame Ω F) B f, V.tree_data_witt_verschiebung_filtration_2 b X B f →
  ∃ (S' : galois_frame_structure L) (V' : valuation_reduction_data_reduced_basis_valuation F S'), compatible_valuation_axioms b V' ∧ V'.counting_bound_axioms b f ∧ Set.range V'.v = Set.range V.v ∧
    ∀ β ∈ S'.count_in_N, ∃ a : Ω, V'.section_data β (S'.H_dominates_image β) (V'.height_function_structure_valuation_module_main_theorems b f β) (X.x - algebraMap Ω F a)

def hypotheses_for_refined_structure_existence : Prop := valuation_boundedness_condition → reverse_degree_cardinality_inequality → refined_structure_existence

def frame_offdiag_factorization_existence : Prop := unconditional_valuation_property_lift fun L Ω F _ _ _ _ _ b =>
  ∀ [alg_closed_char_zero_with_transcendental_ext Ω F] (X : Frame Ω F) (B : Finset Ω), B.offDiag.Nonempty →
  (∀ y : valuation_subring_data_reduced_basis_valuation Ω F, y.upper_tail_sup 0 X.x → X.K y ≠ 0 → y.val X.x ∈ B) → ∃ (S : galois_frame_structure L) (M : reduction_problem_data Ω F S), full_reduction_structure_axioms X b M ∧
    (∀ w, (∃ i, M.v i = w) ↔ ∃ π ∈ B.offDiag, valuation_subring_condition_Frame b w (affine_ratio_map X.x π.1 π.2)) ∧
    ∀ β ∈ S.count_in_N, ∃ a : Ω, M.v β.1 (X.x - algebraMap Ω F a) ≠ M.v (S.H_dominates_image β).1 (X.x - algebraMap Ω F a)

def frame_factorization_main_statement : Prop := sieve_property_bounds → frame_valuation_factorization_property → refined_structure_existence → frame_offdiag_factorization_existence

def frame_factorization_implies_property_S : Prop := unconditional_valuation_property_lift fun L Ω F _ _ _ _ _ b =>
  ∀ [alg_closed_char_zero_with_transcendental_ext Ω F] (X : Frame Ω F) (S : galois_frame_structure L) (M : reduction_problem_data Ω F S), full_reduction_structure_axioms X b M → S.group_action_transitive

def factorization_property_S_statement : Prop := conjecture_bundle_reduced_basis_valuation → bounded_module_condition_valuation_residue_field_approximation → frame_factorization_implies_property_S

def galois_stable_finset_existence : Prop := unconditional_element_property_lift fun L Ω F _ _ _ _ _ t =>
  ∀ C : derivation_interpolation_data L F t, ∃ B : Finset Ω, B.offDiag.Nonempty ∧
  (∀ y : valuation_subring_data_reduced_basis_valuation Ω F, y.upper_tail_sup 0 C.X.x → C.X.K y ≠ 0 → y.val C.X.x ∈ B) ∧ ∀ γ : Ω ≃ₐ[C.N.1] Ω, ∀ a ∈ B, γ a ∈ B

def galois_stable_finset_statement : Prop := conjecture_bundle_reduced_basis_valuation → kappa_formula_for_linear_shift → galois_stable_finset_existence

def shifted_derivation_valuation : Prop := unconditional_element_property_lift fun L Ω F _ _ _ _ _ t =>
  ∀ (C : derivation_interpolation_data L F t) (b : ring_hom_data L t) (B : Finset Ω) (S : galois_frame_structure L) (M : reduction_problem_data Ω F S),
  (∀ γ : Ω ≃ₐ[C.N.1] Ω, ∀ a ∈ B, γ a ∈ B) →
  (∀ w, (∃ i, M.v i = w) ↔ ∃ π ∈ B.offDiag, valuation_subring_condition_Frame b.1 w (affine_ratio_map C.X.x π.1 π.2)) → C.is_fixed_by_group_element b M

def main_implication_8_extended_scheme_cofinal_bounds : Prop := shifted_derivation_valuation

def valuation_offdiag_equivalence_valuation_residue_field_approximation_3 : Prop := unconditional_element_property_lift fun L Ω F _ _ _ _ _ t =>
  ∀ (x : F) (B : Finset Ω),
  generic_valuation_property fun b : ring_hom_data L t => ∀ π ∈ B.offDiag, ∀ w, valuation_subring_condition_Frame b.1 w (affine_ratio_map x π.1 π.2) ↔ valuation_subring_condition_Frame b.1 w x

def valuation_offdiag_equivalence_statement : Prop := combined_axioms_bundle → transcendental_valuation_characterization → main_valuation_theorem_valuation_residue_field_approximation → valuation_offdiag_equivalence_valuation_residue_field_approximation_3

def non_algebraic_valuation_bound_valuation_residue_field_approximation_2 : Prop := unconditional_element_property_lift fun L Ω F _ _ _ _ _ t =>
  ∀ x a : F, (∀ c, x ≠ algebraMap Ω F c) →
  generic_valuation_property fun b : ring_hom_data L t => ∀ w, valuation_subring_condition_Frame b.1 w x → w a ≤ 1

def non_algebraic_valuation_bound_statement : Prop := conjecture_bundle_reduced_basis_valuation → combined_axioms_bundle → gauss_norm_exists → transcendental_rational_approximation → main_valuation_theorem_valuation_residue_field_approximation → non_algebraic_valuation_bound_valuation_residue_field_approximation_2

def galois_fixed_point_property : Prop :=
  ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), transcendental_extension_setup L t → ∀ N N' : finite_intermediate_fields L t,
  generic_valuation_property fun b : ring_hom_data L t => ∀ γ : Ω ≃ₐ[N.1] Ω, b.row_op_closed_property γ b → ∀ a ∈ N'.1, γ a = a

def galois_fixed_point_statement_valuation_residue_field_approximation_2 : Prop := combined_axioms_bundle → main_valuation_theorem_valuation_residue_field_approximation → galois_fixed_point_property

def galois_action_valuation_contraction : Prop := unconditional_element_property_lift fun L Ω F _ _ _ _ _ t =>
  ∀ C : derivation_interpolation_data L F t, generic_valuation_property fun b : ring_hom_data L t => ∀ γ : Ω ≃ₐ[C.N.1] Ω, b.row_op_closed_property γ b →
  ∀ f, (∀ w, valuation_subring_condition_Frame b.1 w C.X.x → w f ≤ 1) → ∀ w, valuation_subring_condition_Frame b.1 w C.X.x → w (C.ρ γ f - f) < 1

def galois_action_contraction_statement : Prop := conjecture_bundle_reduced_basis_valuation → combined_axioms_bundle → gauss_norm_exists → transcendental_rational_approximation → transcendental_valuation_property → trace_charpoly_valuation_bound → main_valuation_theorem_valuation_residue_field_approximation →
  kappa_formula_for_linear_shift → non_algebraic_valuation_bound_valuation_residue_field_approximation_2 → galois_fixed_point_property → galois_action_valuation_contraction

def bounded_approximation_property_valuation_residue_field_approximation : Prop := unconditional_element_property_lift fun L Ω F _ _ _ _ _ t =>
  ∀ C : derivation_interpolation_data L F t, generic_valuation_property C.good_function_structure_probabilistic_independence_bounds ∧
  generic_valuation_property fun b : ring_hom_data L t => ∃ (S : galois_frame_structure L) (M : reduction_problem_data Ω F S), full_reduction_structure_axioms C.X b.1 M ∧ ∀ i, valuation_subring_condition_Frame b.1 (M.v i) C.X.x

def hypotheses_for_main_valuation_theorem : Prop := combined_axioms_bundle → main_valuation_theorem_valuation_residue_field_approximation → frame_offdiag_factorization_existence → frame_factorization_implies_property_S → galois_stable_finset_existence → valuation_offdiag_equivalence_valuation_residue_field_approximation_3 → galois_action_valuation_contraction →
  bounded_approximation_property_valuation_residue_field_approximation

end bounded_height_framework.reduced_basis_valuation.counting_bound_axioms
