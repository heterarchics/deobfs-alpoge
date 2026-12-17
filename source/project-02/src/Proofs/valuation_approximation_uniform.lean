import Proofs.galois_frame_involution
import Proofs.valuation_height_axioms
import Proofs.shimura_variety_field_data

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation

open Module IntermediateField
open scoped NNReal Classical

def uniform_property_across_extensions (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F] (t : Ω),
    derivation_interpolation_data L F t → Prop) : Prop :=
  ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F] (t : Ω),
    transcendental_extension_setup L t → 2 ≤ genus_2 Ω F → ∀ C : derivation_interpolation_data L F t, p L Ω F t C

def frame_valuation_uniform_property (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F]
    (_ : Frame Ω F) (_ : Valuation Ω ℝ≥0) (S : galois_frame_structure L), reduction_problem_data Ω F S → Prop) : Prop :=
  ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F] (t : Ω),
    transcendental_extension_setup L t → 2 ≤ genus_2 Ω F → ∀ (X : Frame Ω F) (b : ring_hom_data L t) (S : galois_frame_structure L) (M : reduction_problem_data Ω F S),
      full_reduction_structure_axioms X b.1 M → p L Ω F X b.1 S M

def combined_coverage_property : Prop := uniform_property_across_extensions fun L Ω F _ _ _ _ _ _ t C =>
  (∀ b, ∃ (S : galois_frame_structure L) (M : reduction_problem_data Ω F S), full_reduction_structure_axioms C.X b.1 M ∧ C.is_fixed_by_group_element b M) ∧ generic_valuation_property C.good_function_structure_probabilistic_independence_bounds ∧
  generic_valuation_property fun b : ring_hom_data L t => ∃ (S : galois_frame_structure L) (M : reduction_problem_data Ω F S), full_reduction_structure_axioms C.X b.1 M ∧ ∀ i, valuation_subring_condition_Frame b.1 (M.v i) C.X.x

def def_derivation_height_main_2 : Prop := frame_valuation_uniform_property fun _ _ _ _ _ _ _ _ _ _ _ S _ => S.group_action_transitive

def valuation_approximation_main_reduced_basis_valuation : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F] (t : Ω),
  transcendental_extension_setup L t → ∀ (b : ring_hom_data L t) (w : Valuation F ℝ≥0) (z : F), valuation_subring_condition_Frame b.1 w z → (∀ f, ∃ c, w f = b.1 c) ∧
    (∀ a : Derivation ℤ F F, (∀ c, w (a (algebraMap Ω F c)) ≤ b.1 c) → w (a z) ≤ 1 → ∀ f, w (a f) ≤ w f) ∧
    (∀ W : Submodule Ω F, Module.Finite Ω W → has_orthogonal_basis b.1 w W) ∧
    ∃ (S : galois_frame_structure L) (V : valuation_reduction_data_reduced_basis_valuation F S), compatible_valuation_axioms b.1 V ∧ ∀ i, V.v i = w ∧ V.z i = z

def frame_existence_property_reduced_basis_valuation : Prop := uniform_property_across_extensions fun L Ω F _ _ _ _ _ _ _ C =>
  ∀ b, ∃ (S : galois_frame_structure L) (M : reduction_problem_data Ω F S), full_reduction_structure_axioms C.X b.1 M ∧ S.degree_parity_condition ∧ C.is_fixed_by_group_element b M

def approximation_refinement_reduced_basis_valuation : Prop := frame_valuation_uniform_property fun _ _ _ _ _ _ _ _ _ X b S M => S.degree_parity_condition → ∀ β ∈ S.two_element_finset, ∀ η > 0,
  ∃ m x y c A, good_module_data X b M β η m x y c A

def differential_operator_structure : Prop := frame_valuation_uniform_property fun L Ω _ _ _ _ _ _ _ X b S M =>
  (∀ i f, M.v i f ≤ 1 → M.scaled_reduction X 1 (X.D f) i = (S.X i).D (M.red i f)) ∧
  (∀ β x, M.Over x β → x.to_fin_conversion (M.gen X β) = X.K x) ∧
  (∀ β, M.minimal_bound_implies_main X (-1) β.1 (M.gen X β) = 1 ∧ M.minimal_bound_implies_main X (-1) (S.H_dominates_image β).1 (M.gen X β) = 1 ∧
    β.2.to_fin_conversion (M.scaled_reduction X (-1) (M.gen X β) β.1 / S.gen β) = 0) ∧
  (∀ n ≥ (1 : ℤ), ∀ q ∈ X.R n 0, frame_sup_norm_reduced_basis_valuation X n b q = Finset.univ.sup fun i => M.minimal_bound_implies_main X n i q) ∧
  (∀ (n : ℤ) (E : divisor_data Ω _), (∀ x, E x ≠ 0 → M.sp x ∉ S.count_in_N) →
    (∀ q ∈ X.R n E, (∀ i, M.minimal_bound_implies_main X n i q ≤ 1) → M.scaled_reduction X n q ∈ S.poly_degree_bound_structure n (M.push E)) ∧
    (finrank L (S.poly_degree_bound_structure n (M.push E)) ≤ finrank Ω (X.R n E) →
      ∀ y ∈ S.poly_degree_bound_structure n (M.push E), ∃ q ∈ X.R n E, (∀ i, M.minimal_bound_implies_main X n i q ≤ 1) ∧ M.scaled_reduction X n q = y))

def finite_rank_formula : Prop := ∀ (L : Type) [Field L] (S : galois_frame_structure L) (n : ℤ) (E : ∀ i, divisor_data L (S.K i)) (T : Set S.ι),
  (∀ β ∈ S.count_in_N, E β.1 β.2 = 0) → (∀ i ∈ T, S.d i = 0 ∧ genus_2 L (S.K i) = 0 ∧ 0 ≤ (E i).degree_2) →
  (∀ β ∈ S.count_in_N, β.1 ∈ T → (S.H_dominates_image β).1 ∉ T) → (∀ i ∉ T, 0 < (n - 1) * S.d i + (E i).degree_2) →
    Module.Finite L (S.poly_degree_bound_structure n E) ∧ 2 * (finrank L (S.poly_degree_bound_structure n E) : ℤ) = ∑ i, ((2 * n - 1) * S.d i + 2 * (E i).degree_2)

def valuation_growth_and_submultiplicativity : Prop := uniform_property_across_extensions fun _ Ω F _ _ _ _ _ _ _ C => ∀ n ≥ (2 : ℤ),
  admissible_norm (C.ν n) (C.X.R n 0) ∧ admissible_norm (C.hat n) (C.X.R n 0) ∧
  (∃ (r : ℕ) (e : Fin r → F), Submodule.span Ω (Set.range e) = C.X.R n 0 ∧ LinearIndependent Ω e ∧
    (∀ γ i, C.ρ γ (e i) = e i) ∧ number_field_p_adic_transfer C.N (C.ν n) e ∧ number_field_p_adic_transfer C.N (C.hat n) e) ∧
  (∀ b, ∀ q ∈ C.X.R n 0, C.ν n b q ≤ C.hat n b q ∧
    ((∀ γ, C.ρ γ q = q) → ∃ c ∈ C.N.1, C.hat n b q = b.1 c)) ∧
  ∀ n' ≥ (2 : ℤ), ∀ b, ∀ q ∈ C.X.R n 0, ∀ q' ∈ C.X.R n' 0,
    C.ν (n + n') b (q * q') ≤ C.ν n b q * C.ν n' b q' ∧ C.hat (n + n') b (q * q') ≤ C.hat n b q * C.hat n' b q'

def derivation_extension_and_trace : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F] (X : Frame Ω F),
  (∀ (d : Derivation ℤ Ω Ω) (f : F), ∃! a : Derivation ℤ F F, good_element_condition_growth_sequence_moments d a ∧ a X.x = f) ∧
  ∃ θ : Derivation ℤ Ω Ω →ₗ[Ω] X.R 2 0 →ₗ[Ω] Ω, (∀ d a, good_element_condition_growth_sequence_moments d a → ∀ q : X.R 2 0, frame_deriv_sum X a q = θ d q) ∧
    (∀ d, θ d = 0 ↔ ∃ a, good_element_condition_growth_sequence_moments d a ∧ ∀ P : valuation_subring_data_reduced_basis_valuation Ω F, P.upper_tail_sup 0 (a P.frame_K_of_other_place)) ∧
    (frame_separates_derivations X → ∀ y : valuation_subring_data_reduced_basis_valuation Ω F, ∃ (d : Derivation ℤ Ω Ω) (a : Derivation ℤ F F), good_element_condition_growth_sequence_moments d a ∧ y.to_fin_conversion (a y.frame_K_of_other_place) = -1 ∧
      ∀ P : valuation_subring_data_reduced_basis_valuation Ω F, P ≠ y → P.upper_tail_sup 0 (a P.frame_K_of_other_place)) ∧
    ∀ (j : F ≃+* F) (σ : Ω ≃+* Ω), (∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c)) → ∀ d d' : Derivation ℤ Ω Ω,
      (∀ c, d' (σ c) = σ (d c)) → ∀ q q' : X.R 2 0, q'.1 = j q.1 * X.D (j X.x) ^ 2 → θ d' q' = σ (θ d q)

def sublevel_set_inclusion : Prop := uniform_property_across_extensions fun L Ω _ _ _ _ _ _ _ _ C => ∀ b (d : Derivation ℤ Ω Ω) a, good_element_condition_growth_sequence_moments d a →
  ((∀ c, b.1 (d c) ≤ b.1 c) ∨
    (C.good_function_structure_probabilistic_independence_bounds b ∧ (∀ c, d (algebraMap L Ω c) = 0) ∧ ∀ c ∈ C.N.1, b.1 c ≤ 1 → b.1 (d c) ≤ 1)) →
    ∀ q ∈ C.X.R 2 0, b.1 (frame_deriv_sum C.X a q) ≤ C.ν 2 b q

def divisibility_condition_artin_hasse_witt_product : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), transcendental_extension_setup L t →
  ∀ (b : ring_hom_data L t) (d : Derivation ℤ Ω Ω) (u : Ω), (∀ c, ∃ c', d (algebraMap L Ω c) = algebraMap L Ω c') →
    u ≠ 0 → b.1 u < 1 → b.1 (d u) ≤ b.1 u → (∀ c, b.1 (d c) ≤ b.1 c) ∧
      ((∀ c, d (algebraMap L Ω c) = 0) → d u = u → ∀ c, c ≠ 0 →
        ∃ ρ : ℚ, neg_log (b.1 c) = ρ * neg_log (b.1 u) ∧ b.1 (d c / c - ρ) < 1)

def delta_function_and_lacunary_formula : Prop := uniform_property_across_extensions fun L Ω F _ _ _ _ _ _ t C =>
  finite_dg_structure (fun b : ring_hom_data L t => delta L C.X b.1) ∧
  (∀ (b : ring_hom_data L t) (S : galois_frame_structure L) (M : reduction_problem_data Ω F S), full_reduction_structure_axioms C.X b.1 M → S.degree_parity_condition → delta L C.X b.1 = M.sum_phi) ∧
  ∀ n ≥ (2 : ℤ), volume_of_submodule (C.ν n) (C.X.R n 0) = C.la + n * (n - 1) / 2 * C.scaled_la_minus_delta

def nonnegativity_and_upper_bound : Prop := uniform_property_across_extensions fun _ Ω F _ _ _ _ _ _ _ C => 0 ≤ C.scaled_la_minus_delta ∧ 0 ≤ C.ultrametric_delta_infimum ∧
  (∀ ε > (0 : ℝ), ∃ c, ∀ n ≥ (2 : ℤ), lipschitz_volume_bound (C.ν n) (C.X.R n 0) (ε * n + c)) ∧
  ∀ n ≥ (2 : ℤ), ∀ q ∈ C.X.R n 0, q ≠ 0 → (2 * genus_2 Ω F - 2) * norm_of_vector (C.ν n) q ≤ n * C.scaled_la_minus_delta

def valuation_threshold_property (L : Type) {Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (X : Frame Ω F)
    (b : Valuation Ω ℝ≥0) (p : ℝ) : Prop := ∃ (S : galois_frame_structure L) (M : reduction_problem_data Ω F S), full_reduction_structure_axioms X b M ∧ S.degree_parity_condition ∧
  ((∃ τ : S.dependent_pair_type → ℝ, (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) ∧ (∀ i, ∑ β ∈ S.two_element_finset with β.1 = i, τ β ≤ S.d i) ∧
    p ≤ ∑ β ∈ S.two_element_finset, (2 * τ β - τ β ^ 2) * M.chain_property β / 2) ∨
  ∃ β ∈ S.two_element_finset, genus_2 L (S.K β.1) = 1 ∧ S.d β.1 = 1 ∧ p ≤ 4 * M.chain_property β)

def power_condition : Prop := uniform_property_across_extensions fun L Ω F _ _ _ _ _ _ t C => 10 ^ 12 ≤ genus_2 Ω F → frame_separates_derivations C.X →
  ∀ p : ring_hom_data L t → ℝ, finite_dg_structure p → (∀ b, valuation_threshold_property L C.X b.1 (p b)) → step_mean p ≤ (1 + 1 / 1000) * C.scaled_la_minus_delta + C.ultrametric_delta_infimum / 1000

structure derivation_system_structure {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω} (C : derivation_interpolation_data L F t)
    {r : ℕ} (d₀ : Derivation ℤ Ω Ω) (d : Fin r → Derivation ℤ Ω Ω) (a₀ : Derivation ℤ F F)
    (a : Fin r → Derivation ℤ F F) : Prop where
  card : r + 4 = 3 * genus_2 Ω F
  edge_point : d₀ t = 1 ∧ ∀ c, d₀ (algebraMap L Ω c) = 0
  smooth_number_large_range_existence : ∀ i, d i t = 0 ∧ ∀ c, ∃ c', d i (algebraMap L Ω c) = algebraMap L Ω c'
  lift : good_element_condition_growth_sequence_moments d₀ a₀ ∧ ∀ i, good_element_condition_growth_sequence_moments (d i) (a i)
  inj : ∀ q ∈ C.X.R 2 0, frame_deriv_sum C.X a₀ q = 0 → (∀ i, frame_deriv_sum C.X (a i) q = 0) → q = 0

def finite_intermediate_fields.defect_value {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (N : finite_intermediate_fields L t) : ℝ :=
  step_mean (fun b : ring_hom_data L t => 1 - b.stdBasis_x N) - 2

def bounded_depth_valuation_condition : Prop := uniform_property_across_extensions fun _ Ω F _ _ _ _ _ _ _ C => 10 ^ 20 ≤ genus_2 Ω F →
  ∀ (r : ℕ) d₀ (d : Fin r → _) a₀ a, derivation_system_structure C d₀ d a₀ a → 0 ≤ C.N.defect_value ∧ C.scaled_la_minus_delta ≤ 20 * C.N.defect_value ∧
    -(10 ^ 18 * C.N.defect_value) ≤ volume_of_submodule (C.hat 2) (.span Ω {q | q ∈ C.X.R 2 0 ∧ frame_deriv_sum C.X a₀ q = 0}) ∧
    ∀ b i, ∀ q ∈ C.X.R 2 0, frame_deriv_sum C.X a₀ q = 0 → b.1 (frame_deriv_sum C.X (a i) q) ≤ C.ν 2 b q

def Core : Prop := uniform_property_across_extensions fun L Ω F _ _ _ _ _ _ t C => 10 ^ 20 ≤ genus_2 Ω F →
  ∀ (r : ℕ) d₀ (d : Fin r → _) a₀ a, derivation_system_structure C d₀ d a₀ a →
  (∀ (σ : Ω ≃ₐ[L⟮t⟯] Ω) (j : F ≃+* F), (∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c)) → ∀ c ∈ C.N.1, σ c = c) →
    genus_2 Ω F ≤ 10 ^ 30 * finrank L⟮t⟯ C.N.1

def height_bounded_by : Prop := ∀ (g : ℕ) (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F], good_hypothesis Ω F g →
  ∀ (L Ω' : Type) [Field L] [Field Ω'] [Algebra ℂ L] [Algebra L Ω'] [Algebra ℂ Ω'] [IsScalarTower ℂ L Ω'] (t : Ω'),
    transcendental_extension_setup L t → ∀ (N : finite_intermediate_fields L t) (φ : finite_set_of_pullbacks Ω F →ₐ[ℂ] Ω'), (∀ x, φ x ∈ N.1) → (∃ x, Transcendental L (φ x)) →
      g ≤ 10 ^ 30 * finrank L⟮t⟯ N.1

end bounded_height_framework.reduced_basis_valuation
