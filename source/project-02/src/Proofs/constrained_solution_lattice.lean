import Proofs.valuation_reduction_bounds

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation

open Module
open scoped NNReal Classical

def galois_frame_structure.affine_line_cover_data {L : Type} [Field L] (S : galois_frame_structure L) (ε : L) (E : ∀ i, divisor_data L (S.K i)) (γ : ∀ β : S.dependent_pair_type, S.K β.1) :
    Set (∀ i, S.K i) := {q | (∀ i, q i ∈ bounded_element_submodule L (E i)) ∧ ∀ β ∈ S.count_in_N,
      β.2.val (q β.1 * γ β) = ε * (S.H_dominates_image β).2.val (q (S.H_dominates_image β).1 * γ (S.H_dominates_image β))}

def galois_frame_structure.eventually_proj_converges {L : Type} [Field L] (S : galois_frame_structure L) (T : Set S.ι) : Prop := ∀ β ∈ S.count_in_N, β.1 ∈ T → (S.H_dominates_image β).1 ∉ T

def reduction_problem_data.map_stab {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra Ω F] {S : galois_frame_structure L} (M : reduction_problem_data Ω F S)
    (s : S.ι → Ω) (G : S.dependent_pair_type → F) (β : S.dependent_pair_type) : S.K β.1 := M.red β.1 ((s β.1)⁻¹ • G β)

namespace lattice_reduction_dimension_formula

def graded_trace_bound : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] (E : divisor_data k F)
  (Z : Finset (valuation_subring_data_reduced_basis_valuation k F)) (γ : valuation_subring_data_reduced_basis_valuation k F → F) (c : valuation_subring_data_reduced_basis_valuation k F → k), (∀ P ∈ Z, γ P ≠ 0 ∧ P.to_fin_conversion (γ P) = E P) →
    2 * (genus_2 k F : ℤ) - 2 + Z.card < E.degree_2 → ∃ q ∈ bounded_element_submodule k E, ∀ P ∈ Z, P.val (q * γ P) = c P

def dimension_formula_with_partition : Prop := ∀ (L : Type) [Field L] (S : galois_frame_structure L) (ε : L) (E : ∀ i, divisor_data L (S.K i))
  (γ : ∀ β : S.dependent_pair_type, S.K β.1) (T : Set S.ι), ε * ε = 1 → (∀ β ∈ S.count_in_N, γ β ≠ 0 ∧ β.2.to_fin_conversion (γ β) = E β.1 β.2) →
    S.eventually_proj_converges T → (∀ i ∈ T, 2 * (genus_2 L (S.K i) : ℤ) - 2 < (E i).degree_2) → (∀ i ∉ T, S.d i < (E i).degree_2) →
      2 * (finrank L (Submodule.span L (S.affine_line_cover_data ε E γ)) : ℤ) = ∑ i, (2 * (E i).degree_2 - S.d i)

def galois_action_invariant : Prop := induction_scheme_reduced_basis_valuation fun L Ω F _ _ _ _ _ _ _ _ S M => ∀ (s : S.ι → F) (W : Submodule Ω F)
  (U : Submodule L (∀ i, S.K i)), s ≠ 0 → Module.Finite Ω W → Module.Finite L U →
  (∀ q ∈ W, (∀ i, M.v i (q * s i) ≤ 1) → (fun i => M.red i (q * s i)) ∈ U) → finrank Ω W ≤ finrank L U ∧
    (finrank L U ≤ finrank Ω W → ∀ y ∈ U, ∃ q ∈ W, ∀ i, M.v i (q * s i) ≤ 1 ∧ M.red i (q * s i) = y i)

def approximate_valuation_extension : Prop := induction_scheme_reduced_basis_valuation fun L Ω F _ _ _ _ _ _ _ b S M => ∀ (s : S.ι → Ω) (G : S.dependent_pair_type → F)
  (E : ∀ i, divisor_data L (S.K i)), (∀ i, s i ≠ 0) →
  (∀ β ∈ S.count_in_N, G (S.H_dominates_image β) = G β ∧ M.v β.1 (G β) = b (s β.1) ∧ β.2.to_fin_conversion (M.map_stab s G β) = E β.1 β.2) →
    ∃ D : divisor_data Ω F, D.degree_2 = ∑ i, (E i).degree_2 ∧ (∀ β ∈ S.count_in_N, ∀ x, M.Over x β → D x = x.to_fin_conversion (G β)) ∧
      (∀ x, M.sp x ∉ S.count_in_N → E (M.sp x).1 (M.sp x).2 = 0 → D x = 0) ∧
      ∀ a ∈ bounded_element_submodule Ω D, (∀ i, M.v i (s i • a) ≤ 1) → (fun i => M.red i (s i • a)) ∈ S.affine_line_cover_data 1 E (M.map_stab s G)

def geometric_data : Prop := induction_scheme_reduced_basis_valuation fun L Ω F _ _ _ _ _ _ _ b S M => ∀ (s : S.ι → Ω) (G : S.dependent_pair_type → F) (T : Set S.ι)
  (Z : Finset S.dependent_pair_type) (y : ∀ i, S.K i), (∀ i, s i ≠ 0) → (∀ β ∈ S.count_in_N, G (S.H_dominates_image β) = G β ∧ M.v β.1 (G β) = b (s β.1)) →
  S.eventually_proj_converges T → (∀ i ∈ T, 2 * (genus_2 L (S.K i) : ℤ) - 2 < ∑ β ∈ S.count_in_N with β.1 = i, β.2.to_fin_conversion (M.map_stab s G β)) →
  (∀ β ∈ S.count_in_N, β.2.upper_tail_sup 0 (y β.1 * M.map_stab s G β) ∧
    β.2.val (y β.1 * M.map_stab s G β) = (S.H_dominates_image β).2.val (y (S.H_dominates_image β).1 * M.map_stab s G (S.H_dominates_image β))) →
  (∀ β ∉ S.count_in_N, β.1 ∈ T ∨ β ∈ Z → β.2.upper_tail_sup 0 (y β.1)) →
    ∃ a : F, (∀ i, M.v i (s i • a) ≤ 1 ∧ M.red i (s i • a) = y i) ∧
      (∀ β ∈ S.count_in_N, ∀ x, M.Over x β → x.upper_tail_sup 0 (a * G β)) ∧
      ∀ β ∉ S.count_in_N, β.1 ∈ T ∨ β ∈ Z → ∀ x, M.Over x β → x.upper_tail_sup 0 a

def valuation_sup_formula_lattice_reduction_dimension_formula : Prop := induction_scheme_reduced_basis_valuation fun _ _ _ _ _ _ _ _ _ X b _ M => ∀ n ≥ (0 : ℤ), ∀ q ∈ X.R n 0,
  (∀ w z, valuation_subring_condition_Frame b w z → w (q / X.D z ^ n) ≤ frame_sup_norm_reduced_basis_valuation X n b q) ∧ frame_sup_norm_reduced_basis_valuation X n b q = Finset.univ.sup fun i => M.minimal_bound_implies_main X n i q

def pushforward_membership : Prop := induction_scheme_reduced_basis_valuation fun _ Ω F _ _ _ _ _ _ X _ S M => ∀ (n : ℤ) (E : divisor_data Ω F),
  (∀ x, E x ≠ 0 → M.sp x ∉ S.count_in_N) → ∀ q ∈ X.R n E, (∀ i, M.minimal_bound_implies_main X n i q ≤ 1) → M.scaled_reduction X n q ∈ S.poly_degree_bound_structure n (M.push E)

def generator_valuation_properties : Prop := induction_scheme_reduced_basis_valuation fun _ _ _ _ _ _ _ _ _ X _ S M => ∀ β (n : ℤ) q,
  M.v β.1 (q * M.gen X β ^ n) = M.minimal_bound_implies_main X n β.1 q ∧ M.v (S.H_dominates_image β).1 (q * M.gen X β ^ n) = M.minimal_bound_implies_main X n (S.H_dominates_image β).1 q ∧
  (q ≠ 0 → ∀ x, M.Over x β → x.to_fin_conversion (q * M.gen X β ^ n) = x.to_fin_conversion q + n * X.K x) ∧
  ∃ u, u ≠ 0 ∧ β.2.to_fin_conversion u = 0 ∧ (β ∈ S.count_in_N → β.2.val u = 1) ∧
    (M.minimal_bound_implies_main X n β.1 q ≤ 1 → M.red β.1 (q * M.gen X β ^ n) = M.scaled_reduction X n q β.1 * S.gen β ^ n * u)

def galois_equivariance_of_frame_data : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F] (X : Frame Ω F)
  (j : FieldIsomorphism Ω F F), j.σ X.x = X.x → (∀ f, X.D (j.σ f) = j.σ (X.D f)) ∧ (∀ n, ∀ q ∈ X.R n 0, j.σ q ∈ X.R n 0) ∧
    ∀ n (b b' : Valuation Ω ℝ≥0), (∀ c, b' c = b (j.τ c)) → ∀ q, frame_sup_norm_reduced_basis_valuation X n b' q = frame_sup_norm_reduced_basis_valuation X n b (j.σ q)

def dual_extension_main_theorem : Prop := uniform_property_across_extensions fun _ Ω F _ _ _ _ _ _ _ C => ∀ W : Submodule Ω F, Module.Finite Ω W →
  (∀ γ, ∀ q ∈ W, C.ρ γ q ∈ W) → ∃ (r : ℕ) (e : Fin r → F), Submodule.span Ω (Set.range e) = W ∧
    LinearIndependent Ω e ∧ (∀ γ i, C.ρ γ (e i) = e i) ∧
    ∀ a : Fin r → Ω, (∀ γ, C.ρ γ (∑ i, a i • e i) = ∑ i, a i • e i) ↔ ∀ i, a i ∈ C.N.1

def frame_span_condition : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F] (X : Frame Ω F) (r : ℕ)
  (e : Fin r → F), LinearIndependent Ω e → (Matrix.of fun i j : Fin r => X.D^[i] (e j)).det ≠ 0

def trivial_valuation_on_units : Prop := uniform_property_across_extensions fun L _ F _ _ _ _ _ _ t C => ∀ f : F, f ≠ 0 →
  generic_valuation_property fun b : ring_hom_data L t => ∀ w, valuation_subring_condition_Frame b.1 w C.X.x → w f = 1

def galois_action_on_filtration_is_unipotent : Prop := uniform_property_across_extensions fun _ Ω F _ _ _ _ _ _ _ C => ∀ n ≥ (0 : ℤ), ∀ (r : ℕ) (e : Fin r → F),
  LinearIndependent Ω e → (∀ i, e i ∈ C.X.R n 0) → generic_valuation_property fun b => orthogonal_basis b.1 (C.ν n b) e

def valuation_filtration_multiplicative_lattice_reduction_dimension_formula : Prop := uniform_property_across_extensions fun _ _ _ _ _ _ _ _ _ _ C => ∀ b, ∀ n ≥ (0 : ℤ), has_orthogonal_basis b.1 (C.ν n b) (C.X.R n 0) ∧
  ∀ n' ≥ (0 : ℤ), ∀ q ∈ C.X.R n 0, ∀ q' ∈ C.X.R n' 0, q * q' ∈ C.X.R (n + n') 0 ∧
    C.ν (n + n') b (q * q') ≤ C.ν n b q * C.ν n' b q'

def subadditive_monotone_functional : Prop := ∀ (Ω V : Type) [Field Ω] [AddCommGroup V] [Module Ω V] (b : Valuation Ω ℝ≥0) (A : Set V) (r : ℕ)
  (e : Fin r → V), LinearIndependent Ω e → (∀ i, e i ∈ A) →
    (∀ q ∈ A, ∃ a : Fin r → Ω, (∀ i, b (a i) ≤ 1) ∧ q = ∑ i, a i • e i) → orthogonal_basis b (norm_closure b A) e

def filtration_level_has_galois_fixed_basis : Prop := uniform_property_across_extensions fun _ Ω F _ _ _ _ _ _ _ C => ∀ b, ∀ n ≥ (0 : ℤ), ∃ (r : ℕ) (e : Fin r → F),
  Submodule.span Ω (Set.range e) = C.X.R n 0 ∧ (∀ γ i, C.ρ γ (e i) = e i) ∧ (∀ i, C.ν n b (e i) ≤ 1) ∧
    orthogonal_basis b.1 (C.hat n b) e ∧ ∀ a : Fin r → Ω, (∀ γ, C.ρ γ (∑ i, a i • e i) = ∑ i, a i • e i) → ∀ i, a i ∈ C.N.1

def hat_valuation_properties : Prop := uniform_property_across_extensions fun _ Ω _ _ _ _ _ _ _ _ C => ∀ n ≥ (0 : ℤ), ∀ b, ∀ q ∈ C.X.R n 0,
  C.ν n b q ≤ C.hat n b q ∧ ((∀ γ, C.ρ γ q = q) → ∃ c ∈ C.N.1, C.hat n b q = b.1 c) ∧
  (∀ (γ : Ω ≃ₐ[C.N.1] Ω) b', b.row_op_closed_property γ b' → C.ν n b' q = C.ν n b (C.ρ γ q) ∧ C.hat n b' q = C.hat n b (C.ρ γ q)) ∧
  ∀ n' ≥ (0 : ℤ), ∀ q' ∈ C.X.R n' 0, C.hat (n + n') b (q * q') ≤ C.hat n b q * C.hat n' b q'

def graded_trace_bound_from_lattice_axioms : Prop := conjecture_bundle_reduced_basis_valuation → graded_trace_bound
def implication_prop_a_b_to_c : Prop := conjecture_bundle_reduced_basis_valuation → skeleton_axioms → graded_trace_bound → dimension_formula_with_partition
def implication_prop_a_b_d_to_e : Prop := conjecture_bundle_reduced_basis_valuation → skeleton_axioms → dimension_formula_with_partition → finite_rank_formula
def implication_prop_f_g_to_h : Prop := setup_hypotheses_bundle → skeleton_structure → galois_action_invariant
def implication_prop_f_g_to_i : Prop := setup_hypotheses_bundle → skeleton_structure → approximate_valuation_extension
def prop_chain_to_ac : Prop := setup_hypotheses_bundle → skeleton_structure → dimension_formula_with_partition → galois_action_invariant → approximate_valuation_extension → geometric_data
def implication_prop_f_g_to_j : Prop := setup_hypotheses_bundle → skeleton_structure → generator_valuation_properties
def generator_valuation_from_setup_and_skeleton : Prop := setup_hypotheses_bundle → skeleton_structure → generator_valuation_properties → valuation_sup_formula_lattice_reduction_dimension_formula
def pushforward_membership_from_setup_and_skeleton : Prop := setup_hypotheses_bundle → skeleton_structure → generator_valuation_properties → pushforward_membership
def implication_to_result : Prop := setup_hypotheses_bundle → skeleton_structure → galois_action_invariant → valuation_sup_formula_lattice_reduction_dimension_formula → pushforward_membership → finite_rank_formula → differential_operator_structure ∧ surjective_pair_condition
def bracketing_condition_from_setup_and_skeleton : Prop := setup_hypotheses_bundle → skeleton_structure → generator_valuation_properties → valuation_sup_formula_lattice_reduction_dimension_formula → bracketing_condition
def galois_equivariance_from_lattice_axioms : Prop := conjecture_bundle_reduced_basis_valuation → galois_equivariance_of_frame_data
def linear_independence_from_norm_bound_implies_main_conjecture : Prop := combined_axioms_bundle → dual_extension_main_theorem
def wronskian_decay_from_lattice_axioms : Prop := conjecture_bundle_reduced_basis_valuation → frame_span_condition
def prop_m_implication_chain_h_to_conclusion : Prop := setup_hypotheses_bundle → valuation_polynomial_identity → trivial_valuation_on_units
def prop_i_implication_chain_six_hypotheses : Prop := setup_hypotheses_bundle → skeleton_structure → combined_coverage_property → valuation_sup_formula_lattice_reduction_dimension_formula → frame_span_condition → trivial_valuation_on_units → galois_action_on_filtration_is_unipotent
def prop_j_implication_chain_five_hypotheses : Prop := setup_hypotheses_bundle → skeleton_structure → combined_coverage_property → valuation_sup_formula_lattice_reduction_dimension_formula → valuation_filtration_multiplicative_lattice_reduction_dimension_formula
def order_prop_single : Prop := subadditive_monotone_functional
def prop_k_implication_chain_six_hypotheses : Prop := setup_hypotheses_bundle → galois_equivariance_of_frame_data → dual_extension_main_theorem → valuation_filtration_multiplicative_lattice_reduction_dimension_formula → subadditive_monotone_functional → filtration_level_has_galois_fixed_basis
def prop_l_implication_chain_four_hypotheses : Prop := setup_hypotheses_bundle → galois_equivariance_of_frame_data → valuation_filtration_multiplicative_lattice_reduction_dimension_formula → filtration_level_has_galois_fixed_basis → hat_valuation_properties
def prop_m_implication_chain_eight_hypotheses : Prop := setup_hypotheses_bundle → galois_equivariance_of_frame_data → dual_extension_main_theorem → galois_action_on_filtration_is_unipotent → valuation_filtration_multiplicative_lattice_reduction_dimension_formula → subadditive_monotone_functional → filtration_level_has_galois_fixed_basis → hat_valuation_properties → valuation_growth_and_submultiplicativity

end lattice_reduction_dimension_formula

structure bundled_prop_structure_with_evaluation_and_reduction : Prop where
  triple_from_pair : differential_operator_structure
  finite_rank_formula_2 : finite_rank_formula
  surjective_cover : surjective_pair_condition
  chains : bracketing_condition
  eval : lattice_reduction_dimension_formula.graded_trace_bound
  dimension_formula : lattice_reduction_dimension_formula.dimension_formula_with_partition
  reduce : lattice_reduction_dimension_formula.galois_action_invariant
  twist : lattice_reduction_dimension_formula.geometric_data
  gen_val_props : lattice_reduction_dimension_formula.generator_valuation_properties
  frame_sup_norm_reduced_basis_valuation : lattice_reduction_dimension_formula.valuation_sup_formula_lattice_reduction_dimension_formula
  galois_equivariance_2 : lattice_reduction_dimension_formula.galois_equivariance_of_frame_data

end bounded_height_framework.reduced_basis_valuation
