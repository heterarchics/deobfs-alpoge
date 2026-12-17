import Proofs.valuation_reduction_data

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.valuation_chart_existence

open Module
open scoped NNReal Classical

def finite_separation_property : Prop := induction_scheme_reduced_basis_valuation fun _ _ F _ _ _ _ _ _ _ _ S M => ∀ (β γ : S.dependent_pair_type) (Z : Finset S.dependent_pair_type), γ ≠ β →
  γ ≠ S.H_dominates_image β → ∃ a : F, (∀ i, M.v i a ≤ 1) ∧ (∀ δ, δ ∈ S.count_in_N ∨ δ ∈ Z ∨ δ = β ∨ δ = γ → a ∈ M.computable_with_exp_bound δ) ∧
    β.2.val (M.red β.1 a) = 0 ∧ γ.2.val (M.red γ.1 a) = 1

def isomorphism_extension_property_valuation_chart_existence : Prop := induction_scheme_reduced_basis_valuation fun L Ω F _ _ _ _ _ _ _ b S M => ∀ (S' : galois_frame_structure L) (M' : reduction_problem_data Ω F S'), good_model b M' →
  ∀ π : S.ι ≃ S'.ι, (∀ i, M'.v (π i) = M.v i) → ∃ I : S.matroid_isomorphism S', I.π = π ∧
    (∀ i f, M.v i f ≤ 1 → M'.red (I.π i) f = I.φ i (M.red i f)) ∧ ∃ e : S.dependent_pair_type ≃ S'.dependent_pair_type, ⇑e = I.single_element ∧ M.inverse_approximation_property M' e

def span_intersection_property : Prop := induction_scheme_reduced_basis_valuation fun L Ω F _ _ _ _ _ _ _ b _ M => ∀ (S' : galois_frame_structure L) (M' : reduction_problem_data Ω F S'), good_model b M' →
  ∀ e, M.inverse_approximation_property M' e → ∀ x, ∃ γ, M.Over x γ ∧ M'.Over x (e γ)

def countability_condition : Prop := induction_scheme_reduced_basis_valuation fun L Ω F _ _ _ _ _ _ _ b S M => ∀ (S' : galois_frame_structure L) (M' : reduction_problem_data Ω F S'), good_model b M' →
  ∀ e, M.inverse_approximation_property M' e → ∀ β, (∀ x, M'.Over x (e β) ↔ M.Over x β) ∧ e (S.H_dominates_image β) = S'.H_dominates_image (e β) ∧ M'.edge_length (e β) = M.edge_length β

def main_theorems_and_valuation_conditions : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [alg_closed_char_zero_with_transcendental_ext L K] (T : K),
  IntermediateField.adjoin L {T} = ⊤ → ∃ pt : Option L → valuation_subring_data_reduced_basis_valuation L K, bijective_point_evaluation_structure T pt

def valuation_separation_and_bound_property : Prop := induction_scheme_reduced_basis_valuation fun L Ω F _ _ _ _ _ _ _ b S M => ∀ β c m, c ≠ 0 → M.approx_condition_D b β c → M.par_valuation_condition b β c m →
  (∀ a ∈ M.computable_with_exp_bound β, m (a - algebraMap Ω F (algebraMap L Ω (β.2.val (M.red β.1 a)))) < 1) ∧ (∀ i, m ≠ M.v i) ∧
  (∀ γ c', c' ≠ 0 → M.approx_condition_D b γ c' → M.par_valuation_condition b γ c' m → γ = β ∨ γ = S.H_dominates_image β) ∧
  (β ∈ S.count_in_N → neg_log (m (M.par (S.H_dominates_image β))) = M.edge_length β - neg_log (b c))

def valuation_chart_existence_2 : Prop := induction_scheme_reduced_basis_valuation fun L Ω F _ _ _ _ _ _ _ b S M => ∀ β ∈ S.count_in_N, ∀ c, M.approx_condition_D b β c →
  ∃ C : is_data_bundle L Ω F, is_valid_configuration b M β c C

def valuation_chart_sum_formula : Prop := induction_scheme_reduced_basis_valuation fun L Ω F _ _ _ _ _ _ _ b S M => ∀ β ∈ S.count_in_N, ∀ c (C : is_data_bundle L Ω F),
  is_valid_configuration b M β c C → ∀ l a (e e₁ e₂ : Ω), C.m (e • a) = 1 → M.v β.1 (e₁ • a) = 1 → M.v (S.H_dominates_image β).1 (e₂ • a) = 1 →
    ∑ᶠ (x) (_ : M.Over x β ∧ C.τ x = l), x.to_fin_conversion a = (C.pt l).to_fin_conversion (C.red (e • a)) +
      (if l = none then β.2.to_fin_conversion (M.red β.1 (e₁ • a)) else 0) +
      if l = some 0 then (S.H_dominates_image β).2.to_fin_conversion (M.red (S.H_dominates_image β).1 (e₂ • a)) else 0

def valuation_chart_valuation_bound : Prop := induction_scheme_reduced_basis_valuation fun L Ω F _ _ _ _ _ _ _ b S M => ∀ β ∈ S.count_in_N, ∀ c (C : is_data_bundle L Ω F),
  is_valid_configuration b M β c C → ∀ w : Valuation F ℝ≥0, (∀ e, w (algebraMap Ω F e) = b e) → (∀ a ∈ M.computable_with_exp_bound β, w a ≤ 1) →
    ∃ l, ∀ a, (∀ x, M.Over x β → C.τ x = l → x.upper_tail_sup 0 a) → C.m a ≤ 1 → (l = none → M.v β.1 a ≤ 1) →
      (l = some 0 → M.v (S.H_dominates_image β).1 a ≤ 1) → w a ≤ 1

def valuation_strict_bound_property : Prop := induction_scheme_reduced_basis_valuation fun _ Ω F _ _ _ _ _ _ _ b S M => ∀ β ∈ S.count_in_N, ∀ c m, M.approx_condition_D b β c → M.par_valuation_condition b β c m →
  ∀ w : Valuation F ℝ≥0, (∀ e, w (algebraMap Ω F e) = b e) → (∀ a ∈ M.computable_with_exp_bound β, w a ≤ 1) → b c < w (M.par β) →
    ∀ a, (∀ x, M.Over x β → b c < b (x.val (M.par β)) → x.upper_tail_sup 0 a) → m a ≤ 1 → M.v β.1 a ≤ 1 → w a ≤ 1

def finite_set_chart_nonempty : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra Ω F] (S : galois_frame_structure L)
  (E : Finset S.dependent_pair_type) (C : E → is_data_bundle L Ω F), S.is_independent_set E → Nonempty (S.involution_structure C)

def chart_splitting_property : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (S : galois_frame_structure L)
  (E : Finset S.dependent_pair_type) (C : E → is_data_bundle L Ω F), S.is_independent_set E → ∀ (I : S.involution_structure C) (M : reduction_problem_data Ω F S), ∃ sp p, indexed_family_extension_property M I sp p

def inductive_property_with_splitting (r : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
    (_ : Valuation Ω ℝ≥0) (S : galois_frame_structure L), reduction_problem_data Ω F S → Prop) : Prop :=
  induction_scheme_reduced_basis_valuation fun L Ω F _ _ _ _ _ _ _ b S M => ∀ (E : Finset S.dependent_pair_type) (c : S.dependent_pair_type → Ω) (C : E → is_data_bundle L Ω F) (I : S.involution_structure C) sp p,
    S.is_independent_set E → (∀ e : E, is_valid_configuration b M e.1 (c e.1) (C e)) → indexed_family_extension_property M I sp p → r L Ω F b I.extend_system (M.extend_model_from_indexed_family I sp p)

def tower_and_base_valuation_property : Prop := inductive_property_with_splitting fun _ _ _ _ _ _ _ _ b _ M => compatible_valuation_axioms b M.tovaluation_reduction_data_reduced_basis_valuation ∧ M.special_inverse_set b
def valuation_property_valuation_chart_existence_2 : Prop := inductive_property_with_splitting fun _ _ _ _ _ _ _ _ _ _ M => M.power_condition
def valuation_property_valuation_chart_existence_3 : Prop := inductive_property_with_splitting fun _ _ _ _ _ _ _ _ b _ M => M.sieve_parameter_conditions b

def valuation_extension_with_new_points : Prop := induction_scheme_reduced_basis_valuation fun L Ω F _ _ _ _ _ _ _ b S M => ∀ (E : Finset S.dependent_pair_type) (c : S.dependent_pair_type → Ω), S.is_independent_set E →
  (∀ β ∈ E, M.approx_condition_D b β (c β)) → ∃ (S' : galois_frame_structure L) (M' : reduction_problem_data Ω F S') (e : M.model_morphism_structure M') (new : S.dependent_pair_type → S'.ι),
    good_model b M' ∧ cut_extension_property e E new ∧ ∀ β ∈ E, M.par_valuation_condition b β (c β) (M'.v (new β))

def extension_structure_constraints : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra Ω F] (S S' : galois_frame_structure L)
  (M : reduction_problem_data Ω F S) (M' : reduction_problem_data Ω F S') (e : M.model_morphism_structure M') E new, S.is_independent_set E → cut_extension_property e E new →
    (∀ i, S'.d (e.ι i) = S.d i) ∧ S'.n = S.n + E.card ∧ ∀ β ∈ E, S'.d (new β) = 0 ∧
      ∀ γ ∈ S'.count_in_N, γ.1 = new β ↔ γ = S'.H_dominates_image (e.up β) ∨ γ = S'.H_dominates_image (e.up (S.H_dominates_image β))

def valuation_sum_decomposition_valuation_chart_existence : Prop := induction_scheme_reduced_basis_valuation fun _ Ω _ _ _ _ _ _ _ _ _ S M => ∀ β ∈ S.count_in_N, S.val (S.H_dominates_image β).1 ≤ 2 →
  ∀ a (c c' : Ω), M.v β.1 (c • a) = 1 → M.v (S.tail_span β).1 (c' • a) = 1 →
    ∑ᶠ (x) (_ : M.involution_group (S.H_dominates_image β).1 x), x.to_fin_conversion a = β.2.to_fin_conversion (M.red β.1 (c • a)) +
      if S.tail_span β ≠ β then (S.tail_span β).2.to_fin_conversion (M.red (S.tail_span β).1 (c' • a)) else 0

def valuation_bound_propagation_valuation_chart_existence : Prop := induction_scheme_reduced_basis_valuation fun _ _ _ _ _ _ _ _ _ _ _ S M => ∀ β ∈ S.count_in_N, S.val (S.H_dominates_image β).1 ≤ 2 → ∀ a,
  (∀ x, M.involution_group (S.H_dominates_image β).1 x → x.upper_tail_sup 0 a) → M.v β.1 a ≤ 1 → M.v (S.tail_span β).1 a ≤ 1 →
    ∀ γ : S.dependent_pair_type, γ.1 = (S.H_dominates_image β).1 → a ∈ M.computable_with_exp_bound γ

def existence_and_pairing_condition : Prop := induction_scheme_reduced_basis_valuation fun L Ω F _ _ _ _ _ _ _ b S M => ∀ β ∈ S.count_in_N,
  (genus_2 L (S.K (S.H_dominates_image β).1) = 0 → ∃ p, M.has_rational_expansion β p) ∧
    ∀ s s' : Ω, s ≠ 0 → s' ≠ 0 → ∃ G : F, M.v β.1 G = b s ∧ M.v (S.H_dominates_image β).1 G = b s'

def interpolation_condition_valuation_chart_existence : Prop := induction_scheme_reduced_basis_valuation fun _ Ω F _ _ _ _ _ _ _ b S M => ∀ β ∈ S.count_in_N, S.val (S.H_dominates_image β).1 = 2 →
  (S.tail_span β).1 ≠ β.1 → ∃ (s : S.ι → Ω) (G : S.dependent_pair_type → F), (∀ i, s i ≠ 0) ∧ s β.1 = 1 ∧
    neg_log (b (s (S.tail_span β).1)) = -M.chain_property β ∧ (∀ γ ∈ S.count_in_N, G (S.H_dominates_image γ) = G γ ∧ M.v γ.1 (G γ) = b (s γ.1)) ∧
    (∀ x, (M.Over x β → x.to_fin_conversion (G β) = 0) ∧ (M.Over x (S.tail_span β) → x.to_fin_conversion (G (S.tail_span β)) = 0)) ∧
    β.2.to_fin_conversion (M.map_stab s G β) = -1 ∧ (S.H_dominates_image β).2.to_fin_conversion (M.map_stab s G (S.H_dominates_image β)) = 1 ∧
    (S.H_dominates_image (S.tail_span β)).2.to_fin_conversion (M.map_stab s G (S.H_dominates_image (S.tail_span β))) = -1 ∧ (S.tail_span β).2.to_fin_conversion (M.map_stab s G (S.tail_span β)) = 1

def product_factorization_condition : Prop := induction_scheme_reduced_basis_valuation fun L Ω F _ _ _ _ _ _ _ b S M => ∀ β ∈ S.count_in_N, S.val (S.H_dominates_image β).1 = 2 →
  genus_2 L (S.K (S.H_dominates_image β).1) = 0 → (S.tail_span β).1 ≠ β.1 → ∃ (p p' : F) (c : Ω), M.has_rational_expansion β p ∧ M.has_rational_expansion (S.tail_span β) p' ∧
    c ≠ 0 ∧ neg_log (b c) = M.chain_property β ∧ p * p' = algebraMap Ω F c

def local_factorization_on_subset : Prop := induction_scheme_reduced_basis_valuation fun _ Ω F _ _ _ _ _ _ _ b S M => ∀ T, S.small_set_condition T → ∃ p : S.dependent_pair_type → F,
  ∀ β ∈ S.count_in_N, (S.H_dominates_image β).1 ∈ T → M.has_rational_expansion β (p β) ∧ (S.tail_span β ≠ β → ∃ c, c ≠ 0 ∧ b c < 1 ∧ neg_log (b c) = M.chain_property β ∧
    p β * p (S.tail_span β) = algebraMap Ω F c)

def diagram_existence_statement : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra Ω F] (S : galois_frame_structure L) (T : Set S.ι),
  S.small_set_condition T → ∃ D : S.restricted_involution_structure T, (∀ i ∈ T, ∃ β, (S.H_dominates_image (S.subtype_to_base T β)).1 = i) ∧ ∀ M : reduction_problem_data Ω F S, ∃ sp, ∀ p β x,
    (M.minimal_poly_product D sp p).Over x β ↔
      if (S.H_dominates_image (S.subtype_to_base T β)).1 ∈ T then M.involution_group (S.H_dominates_image (S.subtype_to_base T β)).1 x else M.Over x (S.subtype_to_base T β)

def diagram_implies_properties : Prop := induction_scheme_reduced_basis_valuation fun _ _ _ _ _ _ _ _ _ _ b S M => ∀ T (D : S.restricted_involution_structure T) sp p, S.small_set_condition T →
  (∀ i ∈ T, ∃ β, (S.H_dominates_image (S.subtype_to_base T β)).1 = i) → (∀ β x, (M.minimal_poly_product D sp p).Over x β ↔
    if (S.H_dominates_image (S.subtype_to_base T β)).1 ∈ T then M.involution_group (S.H_dominates_image (S.subtype_to_base T β)).1 x else M.Over x (S.subtype_to_base T β)) →
      (M.minimal_poly_product D sp p).power_condition ∧ (M.minimal_poly_product D sp p).special_inverse_set b

def drop_bound_by_cardinality : Prop := induction_scheme_reduced_basis_valuation fun L Ω F _ _ _ _ _ _ _ b S M => ∀ T, S.small_set_condition T →
  ∃ (S' : galois_frame_structure L) (M' : reduction_problem_data Ω F S') (e : M'.model_morphism_structure M), good_model b M' ∧ (∀ i, i ∉ T ↔ ∃ i', e.ι i' = i) ∧
    S'.n + T.ncard = S.n ∧ (∀ β, e.up (S'.H_dominates_image β) = S.next T (e.up β)) ∧
    ∀ β ∈ S'.count_in_N, M'.edge_length β = if (S.H_dominates_image (e.up β)).1 ∈ T then M.chain_property (e.up β) else M.edge_length (e.up β)

def single_map_equivalence_data : Prop := induction_scheme_reduced_basis_valuation fun _ _ _ _ _ _ _ _ _ _ b S M => ∀ β ∈ S.count_in_N,
  (∃ c, c ≠ 0 ∧ 2 * neg_log (b c) = M.edge_length β) ∧ (∀ c, c ≠ 0 → 2 * neg_log (b c) = M.edge_length β → M.approx_condition_D b β c) ∧
  (∀ m m', M.degree_constraint b β m → M.degree_constraint b β m' → m = m') ∧ ∀ m, M.degree_constraint b β m → M.degree_constraint b (S.H_dominates_image β) m

def invariant_point_nearby : Prop := induction_scheme_reduced_basis_valuation fun L _ _ _ _ _ _ _ _ _ b S M => ∀ j, ext_is_good L b j → M.involution_pairing_property j →
  ∃ (π : Equiv.Perm S.ι) (ρ : Equiv.Perm S.dependent_pair_type), (∀ i, S.d (π i) = S.d i ∧ ∀ f, M.v (π i) (j.σ f) = M.v i f) ∧
    ∀ β, (ρ β).1 = π β.1 ∧ ρ (S.H_dominates_image β) = S.H_dominates_image (ρ β) ∧
      (β ∈ S.count_in_N → ∀ m m', M.degree_constraint b β m → M.degree_constraint b (ρ β) m' → ∀ f, m' (j.σ f) = m f)

def finite_subset_reduction : Prop := induction_scheme_reduced_basis_valuation fun L Ω F _ _ _ _ _ _ _ b S M => ∀ q : ℤ → Prop,
  ∃ (E : Finset S.dependent_pair_type) (S' : galois_frame_structure L) (M' : reduction_problem_data Ω F S') (e : M.model_morphism_structure M') (new : S.dependent_pair_type → S'.ι), S.is_independent_set E ∧
    (∀ β ∈ S.count_in_N, β ∈ E ∨ S.H_dominates_image β ∈ E ↔ q (S.d β.1) ∧ q (S.d (S.H_dominates_image β).1)) ∧ good_model b M' ∧ cut_extension_property e E new ∧
      ∀ j, ext_is_good L b j → M.involution_pairing_property j → M'.involution_pairing_property j

def bounded_depth_valuation_condition : Prop := ∀ (L : Type) [Field L] (S : galois_frame_structure L) (E : Finset S.dependent_pair_type), S.group_action_transitive → S.degree_nonneg_condition → 0 < ∑ i, S.d i →
  S.is_independent_set E → E.Nonempty → (∀ β ∈ E, S.d β.1 = 0 ∧ S.d (S.H_dominates_image β).1 = 0) →
    E.card < {i | ∃ β : S.dependent_pair_type, β.1 = i ∧ (β ∈ E ∨ S.H_dominates_image β ∈ E)}.ncard

def image_validity_condition : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra Ω F] (S S' : galois_frame_structure L)
  (M : reduction_problem_data Ω F S) (M' : reduction_problem_data Ω F S') (e : M.model_morphism_structure M') E new, S.is_independent_set E → cut_extension_property e E new → S.degree_nonneg_condition →
    (∀ β ∈ S.count_in_N, β ∈ E ∨ S.H_dominates_image β ∈ E ↔ S.d β.1 = 0 ∧ S.d (S.H_dominates_image β).1 = 0) →
      S'.small_set_condition (e.ι '' {i | ∃ β : S.dependent_pair_type, β.1 = i ∧ (β ∈ E ∨ S.H_dominates_image β ∈ E)})

def reduction_when_not : Prop := frame_valuation_uniform_property fun L Ω F _ _ _ _ _ _ _ b S M => ¬S.degree_nonneg_condition →
  ∃ (S' : galois_frame_structure L) (M' : reduction_problem_data Ω F S'), good_model b M' ∧ S'.n < S.n ∧ ∀ j, ext_is_good L b j → M.involution_pairing_property j → M'.involution_pairing_property j

def reduction_when_zero_degree_exists : Prop := frame_valuation_uniform_property fun L Ω F _ _ _ _ _ _ _ b S M => S.degree_nonneg_condition →
  (∃ β ∈ S.count_in_N, S.d β.1 = 0 ∧ S.d (S.H_dominates_image β).1 = 0) →
  ∃ (S' : galois_frame_structure L) (M' : reduction_problem_data Ω F S'), good_model b M' ∧ S'.n < S.n ∧ ∀ j, ext_is_good L b j → M.involution_pairing_property j → M'.involution_pairing_property j

def approximation_existence_property_valuation_chart_existence : Prop := induction_scheme_reduced_basis_valuation fun L Ω F _ _ _ _ _ _ _ b S M => S.degree_parity_condition → ∀ β ∈ S.two_element_finset, ∀ η > 0,
  ∃ (S' : galois_frame_structure L) (M' : reduction_problem_data Ω F S'), good_model b M' ∧ ∃ β' ∈ S'.count_in_N, M'.v β'.1 = M.v β.1 ∧
    (∀ a, β'.2.to_fin_conversion (M'.red β'.1 a) = β.2.to_fin_conversion (M.red β.1 a)) ∧ M.chain_property β - η ≤ M'.edge_length β' ∧ M'.edge_length β' ≤ M.chain_property β

def prop_separation : Prop := setup_hypotheses_bundle → skeleton_structure → bundled_prop_structure_with_evaluation_and_reduction → finite_separation_property
def setup_and_skeleton_imply_isomorphism_extension : Prop := setup_hypotheses_bundle → skeleton_structure → isomorphism_extension_property_valuation_chart_existence
def conjecture_implies_main_result : Prop := setup_hypotheses_bundle → skeleton_structure → bundled_prop_structure_with_evaluation_and_reduction → span_intersection_property
def cond_a_implies_b_d_e : Prop := setup_hypotheses_bundle → skeleton_structure → finite_separation_property → span_intersection_property → countability_condition
def setup_skeleton_isomorphism_implies_action_condition : Prop := setup_hypotheses_bundle → skeleton_structure → isomorphism_extension_property_valuation_chart_existence → countability_condition → action_condition_reduced_basis_valuation
def arith_definability_transfer : Prop := conjecture_bundle_reduced_basis_valuation → main_theorems_and_valuation_conditions
def setup_skeleton_separation_implies_valuation_separation_bound : Prop := setup_hypotheses_bundle → skeleton_structure → finite_separation_property → valuation_separation_and_bound_property
def setup_skeleton_adjoin_separation_implies_chart_existence : Prop := setup_hypotheses_bundle → skeleton_structure → main_theorems_and_valuation_conditions → valuation_separation_and_bound_property → valuation_chart_existence_2
def setup_skeleton_separation_implies_chart_sum_formula : Prop := setup_hypotheses_bundle → skeleton_structure → valuation_separation_and_bound_property → valuation_chart_sum_formula
def setup_skeleton_implies_valuation_strict_bound : Prop := setup_hypotheses_bundle → skeleton_structure → valuation_strict_bound_property
def setup_skeleton_strict_bound_implies_chart_valuation_bound : Prop := setup_hypotheses_bundle → skeleton_structure → valuation_strict_bound_property → valuation_chart_valuation_bound
def finite_set_chart_nonempty_prop : Prop := finite_set_chart_nonempty
def chart_splitting_property_prop : Prop := chart_splitting_property
def valuation_chart_bound_implication : Prop := setup_hypotheses_bundle → skeleton_structure → valuation_separation_and_bound_property → valuation_chart_valuation_bound → tower_and_base_valuation_property
def valuation_chart_sum_formula_implication : Prop := setup_hypotheses_bundle → skeleton_structure → valuation_chart_sum_formula → valuation_property_valuation_chart_existence_2
def valuation_fraction_ring_polynomial_implication : Prop := setup_hypotheses_bundle → skeleton_structure → valuation_property_valuation_chart_existence_3
def main_valuation_extension_implication : Prop := valuation_chart_existence_2 → finite_set_chart_nonempty → chart_splitting_property → tower_and_base_valuation_property → valuation_property_valuation_chart_existence_2 → valuation_property_valuation_chart_existence_3 → valuation_extension_with_new_points
def skeleton_axioms_extension_constraints_implication : Prop := skeleton_axioms → extension_structure_constraints
def valuation_sum_decomposition_implication : Prop := setup_hypotheses_bundle → skeleton_structure → valuation_sum_decomposition_valuation_chart_existence
def prop_implication_chain_5 : Prop := setup_hypotheses_bundle → skeleton_structure → valuation_bound_propagation_valuation_chart_existence
def prop_implication_chain_6_valuation_chart_existence : Prop := setup_hypotheses_bundle → skeleton_structure → bundled_prop_structure_with_evaluation_and_reduction → existence_and_pairing_condition
def prop_implication_chain_7_valuation_chart_existence : Prop := setup_hypotheses_bundle → skeleton_structure → existence_and_pairing_condition → interpolation_condition_valuation_chart_existence
def prop_implication_chain_8 : Prop := setup_hypotheses_bundle → skeleton_structure → bundled_prop_structure_with_evaluation_and_reduction → valuation_sum_decomposition_valuation_chart_existence → interpolation_condition_valuation_chart_existence → product_factorization_condition
def prop_implication_chain_9 : Prop := setup_hypotheses_bundle → skeleton_structure → existence_and_pairing_condition → product_factorization_condition → local_factorization_on_subset
def prop_implication_chain_10_valuation_chart_existence : Prop := skeleton_axioms → diagram_existence_statement
def prop_implication_chain_11 : Prop := setup_hypotheses_bundle → skeleton_structure → valuation_sum_decomposition_valuation_chart_existence → valuation_bound_propagation_valuation_chart_existence → diagram_implies_properties
def prop_implication_chain_12_lattice_reduction_main : Prop := setup_hypotheses_bundle → skeleton_structure → local_factorization_on_subset → diagram_existence_statement → diagram_implies_properties → drop_bound_by_cardinality
def setup_to_valuation_half_integer_implication : Prop := setup_hypotheses_bundle → skeleton_structure → single_map_equivalence_data
def full_hypotheses_to_invariant_point_implication : Prop := setup_hypotheses_bundle → skeleton_structure → action_condition_reduced_basis_valuation → valuation_separation_and_bound_property → single_map_equivalence_data → invariant_point_nearby
def extension_to_finite_subset_reduction_implication : Prop := valuation_extension_with_new_points → single_map_equivalence_data → invariant_point_nearby → finite_subset_reduction
def universal_sum_bound : Prop := skeleton_axioms → bounded_depth_valuation_condition
def skeleton_axioms_to_image_validity_implication : Prop := skeleton_axioms → image_validity_condition
def structural_predicate_to_reduction_chain_b : Prop := skeleton_structure → def_derivation_height_main_2 → drop_bound_by_cardinality → invariant_point_nearby → reduction_when_not
def long_implication_chain_c_to_dependent_bounded : Prop := skeleton_structure → def_derivation_height_main_2 → extension_structure_constraints → drop_bound_by_cardinality → invariant_point_nearby → finite_subset_reduction → bounded_depth_valuation_condition → image_validity_condition → reduction_when_zero_degree_exists
def final_lift_implication : Prop := skeleton_structure → combined_coverage_property → extension_structure_constraints → finite_subset_reduction → reduction_when_not → reduction_when_zero_degree_exists → frame_existence_property_reduced_basis_valuation
def valuation_implication_chain_e : Prop := setup_hypotheses_bundle → skeleton_structure → valuation_separation_and_bound_property → valuation_extension_with_new_points → extension_structure_constraints → drop_bound_by_cardinality → approximation_existence_property_valuation_chart_existence
def valuation_implication_chain_f : Prop := setup_hypotheses_bundle → skeleton_structure → bundled_prop_structure_with_evaluation_and_reduction → approximation_existence_property_valuation_chart_existence → approximation_refinement_reduced_basis_valuation

end bounded_height_framework.reduced_basis_valuation.valuation_chart_existence
