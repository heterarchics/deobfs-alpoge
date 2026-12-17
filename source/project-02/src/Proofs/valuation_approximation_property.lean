import Proofs.incremental_valuation_approximation

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

open Module reduced_basis_valuation IntermediateField main_theorems_and_valuation_conditions
open scoped NNReal Classical Matrix

set_option linter.unusedVariables false

def frame_height_property_holds (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F] (_ : Ω)
    (ρ r : ℕ), Ext Ω F ρ r → (Fin ρ → F) → (Fin r → F →ₗ[Ω] Ω) → Prop) : Prop :=
  ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F] (t : Ω), transcendental_extension_setup L t →
    2 ≤ genus_2 Ω F → ∀ (ρ r : ℕ) (E : Ext Ω F ρ r) η ξ, E.Is L t η ξ → p L Ω F t ρ r E η ξ

def universal_quantification_over_frames_extended_scheme_cofinal_bounds (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F]
    (_ : Frame Ω F) (_ : Valuation Ω ℝ≥0) (S : galois_frame_structure L), reduction_problem_data Ω F S → Finset S.dependent_pair_type → Prop) : Prop :=
  frame_valuation_uniform_property fun L Ω F _ _ _ _ _ _ X b S M => ∀ P, good_model_structure_scheme_height_bounds X b M P → p L Ω F X b S M P

def universal_quantification_with_finset_map (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F] (_ : Ω)
    (ρ r : ℕ) (_ : Ext Ω F ρ r) (_ : Fin r → F →ₗ[Ω] Ω) (_ : Valuation Ω ℝ≥0) (S : galois_frame_structure L), reduction_problem_data Ω F S →
      Finset S.dependent_pair_type → (S.dependent_pair_type → Fin ρ) → Prop) : Prop :=
  frame_height_property_holds fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b : ring_hom_data L t) (S : galois_frame_structure L) (M : reduction_problem_data Ω F S) P w io,
    good_model_structure_scheme_height_bounds E.X b.1 M P → eigenbasis_span_condition E.X b.1 M P η w io → p L Ω F t ρ r E ξ b.1 S M P io

def geometric_data : Prop := universal_quantification_over_frames_extended_scheme_cofinal_bounds fun L Ω F _ _ _ _ _ _ X b S M P => (∀ i, 0 ≤ S.d i) ∧
  (∃ n₀, ∀ n ≥ n₀, ∃ G, growth_param_conditions X M n G) ∧ (S.count_in_N = ∅ → ∀ n ≥ 3, ∃ G, growth_param_conditions X M n G)

def countability_condition : Prop := universal_quantification_over_frames_extended_scheme_cofinal_bounds fun L Ω F _ _ _ _ _ _ X b S M P => ∀ f : F,
  (∀ β, ∃ f', M.v β.1 (f' / M.gen X β) ≤ 1 ∧ M.v (S.H_dominates_image β).1 (f' / M.gen X β) ≤ 1 ∧
    ∀ y, M.Over y β → y.upper_tail_sup 0 ((f - f') / M.gen X β)) → ∀ β : S.dependent_pair_type, M.v β.1 (f / M.gen X β) ≤ 1

def module_action_scalar_compat : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F] (t : Ω),
  transcendental_extension_setup L t → 2 ≤ genus_2 Ω F → ∀ (X : Frame Ω F) l k, derivation_valuation_condition_valuation_derivation_degree L t X l k → ∀ (b : ring_hom_data L t) (S : galois_frame_structure L) (M : reduction_problem_data Ω F S)
    P, good_model_structure_scheme_height_bounds X b.1 M P → ∀ β (V : ValuationSubring F), (∀ a ∈ M.computable_with_exp_bound β, a ∈ V) →
      l.sup V.valuation * V.valuation (M.gen X β) ^ 3 = max 1 (V.valuation (algebraMap Ω F t)) ^ k

def valuation_zero_splitting : Prop := induction_scheme_reduced_basis_valuation fun L Ω F _ _ _ _ _ _ X b S M => ∀ β ∈ S.count_in_N, ∀ c : Ω,
  M.par β * M.par (S.H_dominates_image β) = algebraMap Ω F c → ∃ y y' : valuation_subring_data_reduced_basis_valuation Ω F, y ≠ y' ∧ M.Over y β ∧ M.Over y' β ∧
    (∀ y'', M.Over y'' β → y''.to_fin_conversion (M.par β - M.par (S.H_dominates_image β)) = if y'' = y ∨ y'' = y' then 1 else 0) ∧
    (∀ a ∈ M.computable_with_exp_bound β, (∃ a' ∈ M.computable_with_exp_bound β, ∃ a'' ∈ M.computable_with_exp_bound β, a = M.par β * a' + M.par (S.H_dominates_image β) * a'') ↔
      b (y.val a + y'.val a) ≤ b c) ∧
    ∀ y'' ∈ ({y, y'} : Set _), ∀ a, y''.upper_tail_sup 0 a →
      2 * c * X.residue_map_abbrev y'' (a / (M.gen X β * M.par β * (M.par β - M.par (S.H_dominates_image β)))) = y''.val a

def norm_valuation_module_bounds : Prop := universal_quantification_over_frames_extended_scheme_cofinal_bounds fun L Ω F _ _ _ _ _ _ X b S M P => ∀ (ρ : ℕ) (η : Fin ρ → F),
  Submodule.span Ω (Set.range η) = X.R 2 0 → LinearIndependent Ω η →
    ∃ (m : Matrix (Fin ρ) (Fin ρ) Ω) (w : _) (io : _), m.det ≠ 0 ∧ eigenbasis_span_condition X b M P (fun i => ∑ j, m i j • η j) w io

def injective_nonzero_galois_stable : Prop := frame_valuation_uniform_property fun L Ω F _ _ _ _ _ _ X b S M => ∃ D : Finset (valuation_subring_data_reduced_basis_valuation Ω F),
  (∀ y ∈ D, M.sp y ∉ S.count_in_N) ∧ Set.InjOn M.sp D ∧ ∀ ψ : X.R 2 0 →ₗ[Ω] Ω, (∀ q, b (ψ q) ≤ frame_sup_norm_reduced_basis_valuation X 2 b q.1) →
    ∃ c : valuation_subring_data_reduced_basis_valuation Ω F → Ω, (∀ y, b (c y) ≤ 1) ∧ ∀ q, ψ q = ∑ y ∈ D, c y * y.val (q.1 * M.gen X (M.sp y) ^ 2)

def partial_fraction_valuation : Prop := universal_quantification_with_finset_map fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∃ f lam, regularity_lift_condition E M P io f lam

def shifted_derivation_valuation : Prop := induction_scheme_reduced_basis_valuation fun L Ω F _ _ _ _ _ _ X b S M => ∀ (d : Derivation ℤ Ω Ω) (a : Derivation ℤ F F), good_element_condition_growth_sequence_moments d a →
  (∀ c, b (d c) ≤ b c) → (∃ f, ∀ β, M.v β.1 ((a (M.par β) / X.D (M.par β) - f) / M.gen X β) ≤ 1 ∧
    M.v (S.H_dominates_image β).1 ((a (M.par β) / X.D (M.par β) - f) / M.gen X β) ≤ 1) ∧ ∀ β,
    (∀ y, M.Over y β → y.upper_tail_sup 0 ((a y.frame_K_of_other_place / X.D y.frame_K_of_other_place - a (M.par β) / X.D (M.par β)) / M.gen X β)) ∧
    ∀ o ∈ M.computable_with_exp_bound β, a o - a (M.par β) / X.D (M.par β) * X.D o ∈ M.computable_with_exp_bound β ∧ M.gen X β * X.D o ∈ M.computable_with_exp_bound β

def solution_to_translation : Prop := universal_quantification_with_finset_map fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∀ f lam, regularity_lift_condition E M P io f lam →
  ∃ c : L, scaling_preservation_condition E b M (t - algebraMap L Ω c) lam

def Span : Prop := induction_scheme_reduced_basis_valuation fun L Ω F _ _ _ _ _ _ X b S M => ∀ G, gauss_valuation_nondegeneracy M G → (∀ i, S.d i + 2 < gauss_valuation_exponent M G i) →
  ∃ s : Finset F, (∀ a ∈ s, a ∈ phi_set_membership M G) ∧ ∀ β, ∃ a ∈ s, a ≠ 0 ∧ G β / a ∈ M.computable_with_exp_bound β ∧ (β ∉ S.count_in_N → ∃ a' ∈ s,
    X.D (a' / a) ≠ 0 ∧ M.gen X β * X.D (a' / a) ∈ M.computable_with_exp_bound β ∧ (M.gen X β * X.D (a' / a))⁻¹ ∈ M.computable_with_exp_bound β)

def local_ideal_axiom : Prop := induction_scheme_reduced_basis_valuation fun L Ω F _ _ _ _ _ _ X b S M => ∀ P ⊆ S.count_in_N, ∀ ω : F, ω = 1 ∨ ω = -1 → ∀ q : S.dependent_pair_type → F,
  (∀ β, q β = if β ∈ P ∨ S.H_dominates_image β ∈ P then M.par β + ω * M.par (S.H_dominates_image β) else 1) →
    gauss_valuation_nondegeneracy M q ∧ ∀ i, -(S.val i : ℤ) ≤ gauss_valuation_exponent M q i

def involution_valuation_bounds : Prop := universal_quantification_with_finset_map fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∀ f lam, regularity_lift_condition E M P io f lam →
  ∀ n G, growth_param_conditions E.X M n G → ∀ (σ : F) (a a' : S.dependent_pair_type → F), (∀ β, a β ∈ M.computable_with_exp_bound β ∧ a' β ∈ M.computable_with_exp_bound β ∧
    σ = G β * (a β * (par_or_unit M P β / M.gen E.X β) + a' β * (par_or_unit M P (S.H_dominates_image β) / M.gen E.X (S.H_dominates_image β)))) →
      ∃ w, ∀ β, lift_preservation_proofs E.X M P lam G β (w, σ) (a β) (a' β)

def target_witness_existence : Prop := universal_quantification_with_finset_map fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∀ f lam, regularity_lift_condition E M P io f lam →
  ∀ n G, growth_param_conditions E.X M n G → ∀ τ, ∃ d, valuation_span_compatibility E.X M P τ lam G d

def inductive_scheme_wrapper (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F] (_ : Ω)
    (ρ r : ℕ) (_ : Ext Ω F ρ r) (_ : Fin r → F →ₗ[Ω] Ω) (_ : Valuation Ω ℝ≥0) (S : galois_frame_structure L), reduction_problem_data Ω F S →
      Finset S.dependent_pair_type → ℕ → Finset (ExtData Ω F ρ) → Prop) : Prop :=
  universal_quantification_with_finset_map fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∀ f lam n G (c : L) d, regularity_lift_condition E M P io f lam → growth_param_conditions E.X M n G →
    scaling_preservation_condition E b M (t - algebraMap L Ω c) lam → valuation_span_compatibility E.X M P (t - algebraMap L Ω c) lam G d →
      p L Ω F t ρ r E ξ b S M P n d

def conjugation_fixed_field_valuation : Prop := inductive_scheme_wrapper fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P n d => ext_is_good E n d

def module_action_span_invariance : Prop := inductive_scheme_wrapper fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P n d => ∀ V, adjoin_simple_condition b V → approximation_conditions_one_point_action_gl_transform t E b d V

def scaled_pair_decomposition_2 : Prop := inductive_scheme_wrapper fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P n d => ∀ V, adjoin_simple_condition b V → ext_kappa_in_span E d V

def base_field_approximation : Prop := inductive_scheme_wrapper fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P n d =>
  (∃ c : L, ∀ v ∈ bounded_degree_set b d, b (E.κ ⬝ᵥ v * (t - algebraMap L Ω c)) ≤ 1) ∧
    ∀ y, threshold_power E.X b M P ξ ≤ y → ext_is_approximable E b d (∑ β ∈ P, M.edge_length β) y

def unit_quotient_valuation_residue : Prop := induction_scheme_reduced_basis_valuation fun L Ω F _ _ _ _ _ _ X b S M => ∀ P ⊆ S.count_in_N, ∀ (n : ℤ) (k : ℕ) (q : F) (G : S.dependent_pair_type → F),
  q ∈ X.R n 0 → q ≠ 0 → (∀ β, β ∈ P ∨ S.H_dominates_image β ∈ P → G β ≠ 0 ∧ G (S.H_dominates_image β) / G β ∈ M.computable_with_exp_bound β ∧
    (∀ y, M.Over y β → y.to_fin_conversion (G β) = -(n * X.K y)) ∧
    (valuation_subring_from_beta M β).valuation q = (valuation_subring_from_beta M β).valuation (G β * M.par β ^ k)) →
      weighted_sum_with_shift X (fun y => ∑ β ∈ P with M.Over y β, M.edge_length β / 2) n q ≤ k * ∑ β ∈ P, M.edge_length β

def valuation_span_subring : Prop := inductive_scheme_wrapper fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P n d =>
  ∃ μ 𝒱, bounded_depth_valuation_condition t E n b d μ 𝒱 (∑ β ∈ P, M.edge_length β)

def matrix_is_condition : Prop := frame_height_property_holds fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ m : Matrix (Fin ρ) (Fin ρ) Ω, m.det ≠ 0 →
  (E.matrix_action m).Is L t (fun i => ∑ j, m i j • η j) ξ

def symmetry_data_matrix_quadratic_forms_3 : Prop := frame_height_property_holds fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ m : Matrix (Fin ρ) (Fin ρ) Ω, m.det ≠ 0 →
  ∀ n (b : ring_hom_data L t) d y, good_function_structure_probabilistic_independence_bounds L t (E.matrix_action m) n b.1 d y → good_function_structure_probabilistic_independence_bounds L t E n b.1 (d.image (ExtData.matrix_action m)) y

def rules_have_short_pl : Prop := frame_height_property_holds fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b : ring_hom_data L t) (S : galois_frame_structure L) (M : reduction_problem_data Ω F S) P n G
  y, good_model_structure_scheme_height_bounds E.X b.1 M P → growth_param_conditions E.X M n G → threshold_power E.X b.1 M P ξ ≤ y → ∃ d, good_function_structure_probabilistic_independence_bounds L t E n b.1 d y

def prop_chain_to_ac : Prop := main_prop_structure → hyperelliptic_data_bundle → geometric_data
def cond_a_implies_b_d_e : Prop := main_prop_structure → hyperelliptic_data_bundle → geometric_data → countability_condition
def main_implication_3_extended_scheme_cofinal_bounds : Prop := main_prop_structure → hyperelliptic_data_bundle → module_action_scalar_compat
def local_implication_double_a : Prop := main_prop_structure → hyperelliptic_data_bundle → valuation_zero_splitting
def main_implication_5_extended_scheme_cofinal_bounds_2 : Prop := main_prop_structure → hyperelliptic_data_bundle → valuation_zero_splitting → norm_valuation_module_bounds
def implies_to_main_conjecture_and_valuation_frame_5 : Prop := main_prop_structure → hyperelliptic_data_bundle → injective_nonzero_galois_stable
def main_implication_7_extended_scheme_cofinal_bounds : Prop := main_prop_structure → hyperelliptic_data_bundle → valuation_zero_splitting → injective_nonzero_galois_stable → partial_fraction_valuation
def main_implication_8_extended_scheme_cofinal_bounds : Prop := main_prop_structure → hyperelliptic_data_bundle → shifted_derivation_valuation
def main_implication_9_extended_scheme_cofinal_bounds_2 : Prop := main_prop_structure → hyperelliptic_data_bundle → countability_condition → shifted_derivation_valuation → solution_to_translation
def main_implication_10 : Prop := main_prop_structure → hyperelliptic_data_bundle → shifted_derivation_valuation → Span
def main_implication_11 : Prop := main_prop_structure → hyperelliptic_data_bundle → local_ideal_axiom
def prop_implication_a_extended_scheme_cofinal_bounds_2 : Prop := main_prop_structure → hyperelliptic_data_bundle → involution_valuation_bounds
def prop_implication_a_extended_scheme_cofinal_bounds_3 : Prop := main_prop_structure → hyperelliptic_data_bundle → geometric_data → Span → local_ideal_axiom → involution_valuation_bounds → target_witness_existence
def prop_implication_b_extended_scheme_cofinal_bounds : Prop := main_prop_structure → hyperelliptic_data_bundle → module_action_scalar_compat → conjugation_fixed_field_valuation
def prop_implication_c_extended_scheme_cofinal_bounds : Prop := main_prop_structure → hyperelliptic_data_bundle → module_action_scalar_compat → module_action_span_invariance
def prop_implication_d_extended_scheme_cofinal_bounds : Prop := main_prop_structure → hyperelliptic_data_bundle → scaled_pair_decomposition_2
def prop_implication_e_extended_scheme_cofinal_bounds : Prop := main_prop_structure → base_field_approximation
def prop_implication_f_extended_scheme_cofinal_bounds : Prop := main_prop_structure → hyperelliptic_data_bundle → unit_quotient_valuation_residue
def prop_implication_g_extended_scheme_cofinal_bounds : Prop := main_prop_structure → hyperelliptic_data_bundle → module_action_scalar_compat → unit_quotient_valuation_residue → valuation_span_subring
def prop_implication_h_extended_scheme_cofinal_bounds_2 : Prop := main_prop_structure → matrix_is_condition
def extended_scheme_implies_holomorphic_change : Prop := main_prop_structure → symmetry_data_matrix_quadratic_forms_3

theorem main_conclusion_from_eleven_hypotheses_integral_section_main (h1 : norm_valuation_module_bounds) (h2 : partial_fraction_valuation) (h3 : solution_to_translation) (h4 : target_witness_existence) (h5 : conjugation_fixed_field_valuation)
    (reduction_coordinate_height_dichotomy : module_action_span_invariance) (h7 : scaled_pair_decomposition_2) (z_sub_x_ne_zero : base_field_approximation) (h_sub_ne_zero : valuation_span_subring) (eval_sum_result_2 : matrix_is_condition) (hd_one_one : symmetry_data_matrix_quadratic_forms_3) :
    rules_have_short_pl := by
  intro L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P n G y hP hG hy
  obtain ⟨m, w, io, hm, hA⟩ := h1 L Ω F t hB hg E.X b S M hP.model P hP ρ η hE.span hE.ind
  have h_k_exists := eval_sum_result_2 L Ω F t hB hg ρ r E η ξ hE m hm
  obtain ⟨f, lam, hF⟩ := h2 L Ω F t hB hg ρ r _ _ ξ h_k_exists b S M P w io hP hA
  obtain ⟨c, hc⟩ := h3 L Ω F t hB hg ρ r _ _ ξ h_k_exists b S M P w io hP hA f lam hF
  obtain ⟨d, hd⟩ := h4 L Ω F t hB hg ρ r _ _ ξ h_k_exists b S M P w io hP hA f lam hF n G hG (t - algebraMap L Ω c)
  have k : ∀ {p}, inductive_scheme_wrapper p → p L Ω F t ρ r (E.matrix_action m) ξ b.1 S M P n d :=
    fun h => h L Ω F t hB hg ρ r _ _ ξ h_k_exists b S M P w io hP hA f lam n G c d hF hG hc hd
  obtain ⟨μ, 𝒱, hμ⟩ := k h_sub_ne_zero
  exact ⟨_, hd_one_one L Ω F t hB hg ρ r E η ξ hE m hm n b d y
    ⟨⟨k h5, k reduction_coordinate_height_dichotomy, k h7, (k z_sub_x_ne_zero).1⟩, _, μ, 𝒱, (k z_sub_x_ne_zero).2 y hy, hμ⟩⟩

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds
