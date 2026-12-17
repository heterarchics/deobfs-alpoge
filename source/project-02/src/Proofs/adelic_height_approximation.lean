import Proofs.valuation_deriv_axioms

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.Height

open Module lattice_reduction_core
open scoped NNReal Classical

set_option linter.unusedVariables false

section hypothesis_bundle_cocycle_weight_difference
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

def height_def {S : galois_frame_structure L} (M : reduction_problem_data Ω F S) (X : Frame Ω F) (b : Valuation Ω ℝ≥0) (x : valuation_subring_data_reduced_basis_valuation Ω F) : ℝ≥0 :=
  b (x.val (M.gen X (M.sp x) * X.D x.frame_K_of_other_place))

structure height_upper_condition (X : Frame Ω F) (b : Valuation Ω ℝ≥0) (x : valuation_subring_data_reduced_basis_valuation Ω F) (μ : ℝ≥0) : Prop where
  upper : ∀ n ≥ (1 : ℤ), ∀ j : ℕ, ∀ q ∈ X.R n 0, x.upper_tail_sup (j - n * X.K x) q →
    b (dual_coefficient_map X n x.frame_K_of_other_place x j q) * μ ^ (n + j) ≤ frame_sup_norm_reduced_basis_valuation X n b q
  unit : ∃ s ∈ X.R 3 0, frame_sup_norm_reduced_basis_valuation X 3 b s ≤ 1 ∧ b (dual_coefficient_map X 3 x.frame_K_of_other_place x 0 s) * μ ^ 3 = 1

def height_ratio_existence {t : Ω} (C : derivation_interpolation_data L F t) (x : valuation_subring_data_reduced_basis_valuation Ω F) (h : ℝ) : Prop :=
  ∃ μ : ring_hom_data L t → ℝ≥0, (∀ b, height_upper_condition C.X b.1 x (μ b)) ∧ finite_dg_structure (fun b => neg_log (μ b)) ∧ h = step_mean fun b => neg_log (μ b)

def sup_value {t : Ω} (C : derivation_interpolation_data L F t) (n : ℤ) (E : divisor_data Ω F) : ℝ := volume_of_submodule (C.ν n) (C.X.R n (-E))

end hypothesis_bundle_cocycle_weight_difference

def witt_mv_polynomial : Prop := frame_valuation_uniform_property fun L Ω F _ _ _ _ _ _ X b S M => ∀ x : valuation_subring_data_reduced_basis_valuation Ω F, ∀ n ≥ (1 : ℤ), ∀ j : ℕ,
  ∀ q ∈ X.R n 0, x.upper_tail_sup (j - n * X.K x) q → b (dual_coefficient_map X n x.frame_K_of_other_place x j q) * height_def M X b x ^ (n + j) ≤ frame_sup_norm_reduced_basis_valuation X n b q

def cubic_nonvanishing_condition : Prop := ∀ (L : Type) [Field L] (S : galois_frame_structure L), S.degree_parity_condition → ∀ β : S.dependent_pair_type,
  ∃ y ∈ S.poly_degree_bound_structure 3 0, y β.1 ≠ 0 ∧ β.2.to_fin_conversion (y β.1 * S.gen β ^ 3) = 0

def cubic_height_equality_condition : Prop := frame_valuation_uniform_property fun L Ω F _ _ _ _ _ _ X b S M => S.degree_parity_condition → ∀ x : valuation_subring_data_reduced_basis_valuation Ω F,
  ∃ s ∈ X.R 3 0, frame_sup_norm_reduced_basis_valuation X 3 b s ≤ 1 ∧ b (dual_coefficient_map X 3 x.frame_K_of_other_place x 0 s) * height_def M X b x ^ 3 = 1

def adelic_height_approximation : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), transcendental_extension_setup L t →
  ∀ (V : Type) [AddCommGroup V] [Module Ω V] (ν : ring_hom_data L t → V → ℝ≥0) (W : Submodule Ω V) (l : V →ₗ[Ω] Ω)
    (φ : ring_hom_data L t → ℝ≥0), admissible_norm ν W → (∃ v ∈ W, l v ≠ 0) → (∀ b, φ b ≠ 0) →
    ((∀ b, (∀ v ∈ W, b.1 (l v) * φ b ≤ ν b v) ∧ ∃ v ∈ W, l v ≠ 0 ∧ ν b v ≤ b.1 (l v) * φ b) →
      finite_dg_structure fun b => neg_log (φ b)) ∧
    (finite_dg_structure (fun b => neg_log (φ b)) →
      ((∀ b, ∀ v ∈ W, b.1 (l v) * φ b ≤ ν b v) →
        volume_of_submodule ν W - volume_of_submodule ν (W ⊓ LinearMap.ker l) ≤ step_mean fun b => neg_log (φ b)) ∧
      ((∀ b, ∃ v ∈ W, l v ≠ 0 ∧ ν b v ≤ b.1 (l v) * φ b) →
        (step_mean fun b => neg_log (φ b)) ≤ volume_of_submodule ν W - volume_of_submodule ν (W ⊓ LinearMap.ker l)))

def height_function_properties_height_implication_chain : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), transcendental_extension_setup L t →
  ∀ (V : Type) [AddCommGroup V] [Module Ω V] (ν : ring_hom_data L t → V → ℝ≥0) (W : Submodule Ω V) (a : ℝ), admissible_norm ν W →
    volume_of_submodule ν (⊥ : Submodule Ω V) = 0 ∧ (∀ a', a ≤ a' → lipschitz_volume_bound ν W a → lipschitz_volume_bound ν W a') ∧
    (∀ W' ≤ W, finrank Ω W = finrank Ω W' + 1 → lipschitz_volume_bound ν W' a → -a ≤ volume_of_submodule ν W - volume_of_submodule ν W' → lipschitz_volume_bound ν W a) ∧
    ∀ v ∈ W, v ≠ 0 → lipschitz_volume_bound ν (Ω ∙ v) (-norm_of_vector ν v)

def height_bound_existence_axiom : Prop := uniform_property_across_extensions fun L Ω F _ _ _ _ _ _ t C => ∀ x, ∃ h, height_ratio_existence C x h

def height_step_bound : Prop := uniform_property_across_extensions fun L Ω F _ _ _ _ _ _ t C => ∀ x h, height_ratio_existence C x h → ∀ n ≥ (2 : ℤ), ∀ j : ℕ,
  C.X.R n (-Finsupp.single x ((j : ℤ) + 1)) ≠ C.X.R n (-Finsupp.single x (j : ℤ)) →
    sup_value C n (Finsupp.single x (j : ℤ)) - sup_value C n (Finsupp.single x ((j : ℤ) + 1)) ≤ (n + j) * h

def tower_growth_bounds : Prop := uniform_property_across_extensions fun L Ω F _ _ _ _ _ _ t C => ∀ x h, height_ratio_existence C x h → ∀ E ≥ (0 : divisor_data Ω F),
  ∃ (c : ℝ) (n₀ : ℤ), ∀ n ≥ n₀, n * h - c ≤ sup_value C n E - sup_value C n (E + Finsupp.single x 1)

def nonpositive_height_upper_bound : Prop := uniform_property_across_extensions fun L Ω F _ _ _ _ _ _ t C => ∀ x h, height_ratio_existence C x h → h ≤ 0 →
  C.scaled_la_minus_delta ≤ 4 * genus_2 Ω F * (genus_2 Ω F - 1) * h

def sieve_equidistribution : Prop := uniform_property_across_extensions fun L Ω F _ _ _ _ _ _ t C => ∀ η : ℝ, (∀ x h, height_ratio_existence C x h → η ≤ h) →
  ∀ E ≥ (0 : divisor_data Ω F), ∃ (c : ℝ) (n₀ : ℤ), ∀ n ≥ n₀, n * E.degree_2 * η - c ≤ sup_value C n 0 - sup_value C n E ∧
    (0 ≤ η → ∀ a ≥ c, lipschitz_volume_bound (C.ν n) (C.X.R n (-E)) a → lipschitz_volume_bound (C.ν n) (C.X.R n 0) a)

def height_shift_lower_bound : Prop := uniform_property_across_extensions fun L Ω F _ _ _ _ _ _ t C => ∀ c ≥ (2 : ℤ), ∀ s ∈ C.X.R c 0, s ≠ 0 →
  ∃ E ≥ (0 : divisor_data Ω F), E.degree_2 = c * (2 * genus_2 Ω F - 2) ∧ ∀ n ≥ (2 : ℤ),
    sup_value C n 0 + (2 * n - 1) * (genus_2 Ω F - 1) * norm_of_vector (C.ν c) s ≤ sup_value C (c + n) E ∧
    ∀ a, lipschitz_volume_bound (C.ν n) (C.X.R n 0) a → lipschitz_volume_bound (C.ν (c + n)) (C.X.R (c + n) (-E)) (a - norm_of_vector (C.ν c) s)

def high_rank_index_type : Prop := uniform_property_across_extensions fun L Ω F _ _ _ _ _ _ t C => ∀ η : ℝ, (∀ x h, height_ratio_existence C x h → η ≤ h) →
  ∀ c ≥ (2 : ℤ), ∀ s ∈ C.X.R c 0, s ≠ 0 → (2 * genus_2 Ω F - 2) * (norm_of_vector (C.ν c) s + c * η) ≤ c * C.scaled_la_minus_delta

def noncontracting_embedding : Prop := uniform_property_across_extensions fun L Ω F _ _ _ _ _ _ t C => ∀ c ≥ (2 : ℤ), ∃ s ∈ C.X.R c 0, s ≠ 0 ∧
  C.la + c * (c - 1) / 2 * C.scaled_la_minus_delta ≤ (2 * c - 1) * (genus_2 Ω F - 1) * (norm_of_vector (C.ν c) s + 1)

def height_nonnegativity_height_implication_chain : Prop := uniform_property_across_extensions fun L Ω F _ _ _ _ _ _ t C => 0 ≤ C.scaled_la_minus_delta ∧ ∀ x h, height_ratio_existence C x h → 0 ≤ h

def height_growth_bound_height_implication_chain : Prop := uniform_property_across_extensions fun L Ω F _ _ _ _ _ _ t C =>
  ∀ ε > (0 : ℝ), ∃ c, ∀ n ≥ (2 : ℤ), lipschitz_volume_bound (C.ν n) (C.X.R n 0) (ε * n + c)

def height_implication_chain_1 : Prop := conjecture_bundle_reduced_basis_valuation → main_structure_reduced_basis_valuation → differential_operator_structure → has_valuation_axioms → has_derivative_axioms → has_compatible_deriv_val_axioms → witt_mv_polynomial
def height_implication_chain_2 : Prop := conjecture_bundle_reduced_basis_valuation → main_structure_reduced_basis_valuation → cubic_nonvanishing_condition
def height_implication_chain_3 : Prop := conjecture_bundle_reduced_basis_valuation → main_structure_reduced_basis_valuation → differential_operator_structure → has_valuation_axioms → rescale_compat_conditions → cubic_nonvanishing_condition → cubic_height_equality_condition
def covering_slice_implies_linear_substitution : Prop := combined_axioms_bundle → adelic_height_approximation
def height_implication_chain_5 : Prop := combined_axioms_bundle → height_function_properties_height_implication_chain
def height_implication_chain_6 : Prop := conjecture_bundle_reduced_basis_valuation → combined_axioms_bundle → frame_existence_property_reduced_basis_valuation → valuation_growth_and_submultiplicativity → has_valuation_axioms → witt_mv_polynomial → cubic_height_equality_condition →
  adelic_height_approximation → height_bound_existence_axiom
def height_implication_chain_7 : Prop := conjecture_bundle_reduced_basis_valuation → combined_axioms_bundle → valuation_growth_and_submultiplicativity → has_valuation_axioms → adelic_height_approximation → height_step_bound
def height_degree_bounds : Prop := conjecture_bundle_reduced_basis_valuation → combined_axioms_bundle → valuation_growth_and_submultiplicativity → has_valuation_axioms → adelic_height_approximation → tower_growth_bounds
def height_implication_chain_9 : Prop := conjecture_bundle_reduced_basis_valuation → valuation_growth_and_submultiplicativity → delta_function_and_lacunary_formula → height_function_properties_height_implication_chain → height_step_bound → nonpositive_height_upper_bound
def height_implication_chain_10 : Prop := conjecture_bundle_reduced_basis_valuation → combined_axioms_bundle → valuation_growth_and_submultiplicativity → height_function_properties_height_implication_chain → height_bound_existence_axiom → tower_growth_bounds → sieve_equidistribution
def height_implication_chain_11 : Prop := conjecture_bundle_reduced_basis_valuation → combined_axioms_bundle → valuation_growth_and_submultiplicativity → height_function_properties_height_implication_chain → height_shift_lower_bound
def prop_chain_to_height_implication_chain : Prop := delta_function_and_lacunary_formula → sieve_equidistribution → height_shift_lower_bound → high_rank_index_type
def local_four_hypothesis_implication : Prop := conjecture_bundle_reduced_basis_valuation → combined_axioms_bundle → valuation_growth_and_submultiplicativity → delta_function_and_lacunary_formula → noncontracting_embedding
def height_implication_chain_14 : Prop := nonpositive_height_upper_bound → high_rank_index_type → noncontracting_embedding → height_nonnegativity_height_implication_chain
def height_implication_chain_15 : Prop := combined_axioms_bundle → valuation_growth_and_submultiplicativity → height_function_properties_height_implication_chain → sieve_equidistribution → height_shift_lower_bound → noncontracting_embedding → height_nonnegativity_height_implication_chain → height_growth_bound_height_implication_chain
def prop_positivity : Prop := combined_axioms_bundle → delta_function_and_lacunary_formula → high_rank_index_type → height_nonnegativity_height_implication_chain → height_growth_bound_height_implication_chain → nonnegativity_and_upper_bound

end bounded_height_framework.reduced_basis_valuation.Height
