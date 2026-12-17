import Proofs.valuation_extension_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Inter

open Module reduced_basis_valuation IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedVariables false

section hypothesis_bundle_cocycle_weight_difference

variable {L Ω F ι κ : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [Fintype ι] [Fintype κ]

def ratio_set_condition (Φ : Finset F) (s : ι → F) : Prop := s ≠ 0 ∧ ∀ i j, s i / s j ∈ Φ

def epsilon_select_normalizing_element {S : galois_frame_structure L} (M : reduction_problem_data Ω F S) (s : ι → F) (β : S.dependent_pair_type) : F :=
  Classical.epsilon fun g => g ≠ 0 ∧ g ∈ Set.range s ∧ ∀ j, s j / g ∈ M.computable_with_exp_bound β

variable (Ω) in
def valuation_sum_construction (s : ι → F) (σ : F) : divisor_data Ω F := property_closed_under_division Ω σ + neg_low_s Ω s

variable (L) in
def good_function_structure_probabilistic_independence_bounds (t : Ω) (Φ : Finset F) (s : ι → F) (σ : F) : Prop := σ ≠ 0 ∧ σ ∈ bounded_element_submodule Ω (neg_low_s Ω s) ∧ ∀ b : ring_hom_data L t,
  ∃ (S : galois_frame_structure L) (M : reduction_problem_data Ω F S) (r : ℝ≥0), good_model b.1 M ∧ tendsto_cubic_bound M Φ ∧
    ∀ i, M.v i σ = r * Finset.univ.sup fun e => M.v i (s e)

variable (L) in
def color_count (t : Ω) (s' : κ → F) (s : ι → F) (σ : F) : ℝ := (valuation_sum_construction Ω s σ).sum (fun P k => k * weighted_sum_sieve_parameters_and_approximation L s' t P) +
  norm_of_vector (fun b : ring_hom_data L t => inf_coefficient_bound s 1 b.1) σ * (neg_low_s Ω s').degree_2

variable (Ω) in
def linear_combination_valuation_implication_chains (s : ι → F) (l : ι → L) : F := ∑ i, card_le_pow_self Ω (l i) * s i

section
variable {S : galois_frame_structure L} (M : reduction_problem_data Ω F S) (b : Valuation Ω ℝ≥0)

def bilinear_valuation_defect (β : S.dependent_pair_type) (f f' : F) : ℝ := (∑ᶠ (x) (_ : M.Over x β), x.to_fin_conversion f * neg_log (b (x.val f'))) -
  neg_log (M.v β.1 f') * M.lift_to_pair_construction Ω β f - if β ∈ S.count_in_N then neg_log (M.v (S.H_dominates_image β).1 f') * M.lift_to_pair_construction Ω (S.H_dominates_image β) f else 0

def row_update_pair (G G' : S.dependent_pair_type → F) (σ σ' : F) : ℝ :=
  (property_closed_under_division Ω σ + gauss_valuation_on_polynomials M G).sum (fun x k => k * neg_log (b (x.val (σ' / G' (M.sp x))))) +
    ∑ i, neg_log (M.v i σ / gauss_valuation_supremum M G i) * gauss_valuation_exponent M G' i

end

structure Sub (Ω : Type) {K : Type} [Field Ω] [Field K] [Algebra Ω K] (x : K) where
  F : Type
  [field : Field F]
  [alg : Algebra Ω F]
  [algebra_onto_field : Algebra F K]
  [sub_fin_succ : IsScalarTower Ω F K]
  [def_X : alg_closed_char_zero_with_transcendental_ext Ω F]
  y : F
  hy : algebraMap F K y = x

attribute [instance] Sub.field Sub.alg Sub.algebra_onto_field Sub.sub_fin_succ Sub.def_X

variable {K : Type} [Field K] [Algebra Ω K]

variable (L) in
def subfield_height_bound (t : Ω) (x : K) (T' T : Finset K) (r : ℝ) : Prop := ∀ (C : Sub Ω x) (ι κ : Type) [Fintype ι] [Fintype κ]
  (s : ι → C.F) (s' : κ → C.F) (Φ : Finset C.F) (σ : C.F), Finset.univ.image (algebraMap C.F K ∘ s) = T →
  Finset.univ.image (algebraMap C.F K ∘ s') = T' → ratio_set_condition Φ s → ratio_set_condition Φ s' → good_function_structure_probabilistic_independence_bounds L t Φ s σ →
    finrank Ω⟮C.y⟯ C.F * r = color_count L t s' s σ

variable (L) in
def period_matrix_structure (t : Ω) (x : K) (B : lattice_integral_closure K →ₗ[ℚ] lattice_integral_closure K →ₗ[ℚ] ℝ) : Prop :=
  ∀ T' T : zeta_function_structure K, subfield_height_bound L t x T'.1 T.1 (B (Finsupp.single T' 1) (Finsupp.single T 1))

end hypothesis_bundle_cocycle_weight_difference

def universal_predicate_quantifier (p : ∀ (L Ω F ι : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [Fintype ι],
    Ω → (ι → F) → Prop) : Prop :=
  unconditional_element_property_lift fun L Ω F _ _ _ _ _ t => ∀ (ι : Type) [Fintype ι] (s : ι → F), s ≠ 0 → p L Ω F ι t s

def good_tuple_structure_truncated_gauge_approximation : Prop := universal_predicate_quantifier fun L Ω F ι _ _ _ _ _ _ t s => (∀ P : valuation_subring_data_reduced_basis_valuation Ω F, neg_low_s Ω s P = -low s P ∧
    (∀ i, P.upper_tail_sup (low s P) (s i)) ∧ (∃ i, s i ≠ 0 ∧ P.to_fin_conversion (s i) = low s P) ∧ (∀ b : ring_hom_data L t, center_subring s P b.1 ≠ 0) ∧
    finite_dg_structure (fun b : ring_hom_data L t => neg_log (center_subring s P b.1)) ∧ 0 ≤ weighted_sum_sieve_parameters_and_approximation L s t P) ∧ 0 ≤ (neg_low_s Ω s).degree_2 ∧
  (∀ l : ι → L, linear_combination_valuation_implication_chains Ω s l ∈ bounded_element_submodule Ω (neg_low_s Ω s)) ∧
  (∀ σ, σ ≠ 0 → (valuation_sum_construction Ω s σ).degree_2 = (neg_low_s Ω s).degree_2 ∧ (σ ∈ bounded_element_submodule Ω (neg_low_s Ω s) ↔ 0 ≤ valuation_sum_construction Ω s σ)) ∧
  ∀ (κ : Type) [Fintype κ] (s' : κ → F), Set.range s' = Set.range s → neg_low_s Ω s' = neg_low_s Ω s ∧
    weighted_sum_sieve_parameters_and_approximation L s' t = weighted_sum_sieve_parameters_and_approximation L s t ∧ (∀ n (b : Valuation Ω ℝ≥0), inf_coefficient_bound s' n b = inf_coefficient_bound s n b) ∧
    ∀ Φ, (ratio_set_condition Φ s → ratio_set_condition Φ s') ∧ ∀ σ, good_function_structure_probabilistic_independence_bounds L t Φ s σ → good_function_structure_probabilistic_independence_bounds L t Φ s' σ

def support_decomposition_property : Prop := induction_scheme_reduced_basis_valuation fun L Ω F _ _ _ _ _ _ X b S M => ∀ (ι : Type) [Fintype ι] (s : ι → F) Φ,
  ratio_set_condition Φ s → tendsto_cubic_bound M Φ → gauss_valuation_nondegeneracy M (epsilon_select_normalizing_element M s) ∧ gauss_valuation_on_polynomials M (epsilon_select_normalizing_element M s) = neg_low_s Ω s ∧
    (∀ β, epsilon_select_normalizing_element M s β ∈ Set.range s ∧ ∀ j, s j / epsilon_select_normalizing_element M s β ∈ M.computable_with_exp_bound β) ∧
    (∀ i, 0 ≤ gauss_valuation_exponent M (epsilon_select_normalizing_element M s) i ∧ gauss_valuation_supremum M (epsilon_select_normalizing_element M s) i = Finset.univ.sup fun e => M.v i (s e)) ∧
    ∀ x, center_subring s x b = b (x.val (epsilon_select_normalizing_element M s (M.sp x) / x.frame_K_of_other_place ^ low s x))

def power_valuation_factorization : Prop := induction_scheme_reduced_basis_valuation fun L Ω F _ _ _ _ _ _ X b S M => ∀ (ι : Type) [Fintype ι] (s : ι → F) Φ,
  ratio_set_condition Φ s → tendsto_cubic_bound M Φ → ∀ n : ℕ, ∀ φ ∈ bounded_element_submodule Ω (n • neg_low_s Ω s), inf_coefficient_bound s n b φ = max_normalized_valuation_ratio M (epsilon_select_normalizing_element M s ^ (n : ℤ)) φ ∧
    (φ ≠ 0 → ∃ c : Ω, c ≠ 0 ∧ b c = inf_coefficient_bound s n b φ ∧ ∀ V, adjoin_simple_condition b V → ∃ i, ∃ a ∈ V, φ = c • (a * s i ^ n))

def bounded_valuation_multiplicativity : Prop := universal_predicate_quantifier fun L Ω F ι _ _ _ _ _ _ t s => ∀ b : ring_hom_data L t,
  (∀ l : ι → L, inf_coefficient_bound s 1 b.1 (linear_combination_valuation_implication_chains Ω s l) ≤ 1) ∧ ∀ n : ℕ, has_orthogonal_basis b.1 (inf_coefficient_bound s n b.1) (bounded_element_submodule Ω (n • neg_low_s Ω s)) ∧
    ∀ φ ∈ bounded_element_submodule Ω (n • neg_low_s Ω s),
    (φ ≠ 0 → ∃ c : Ω, c ≠ 0 ∧ b.1 c = inf_coefficient_bound s n b.1 φ ∧ ∀ V, adjoin_simple_condition b.1 V → ∃ i, ∃ a ∈ V, φ = c • (a * s i ^ n)) ∧
    (∀ x : valuation_subring_data_reduced_basis_valuation Ω F, b.1 (x.val (φ / x.frame_K_of_other_place ^ (n * low s x))) ≤ inf_coefficient_bound s n b.1 φ * center_subring s x b.1 ^ n) ∧
    ∀ Φ σ, ratio_set_condition Φ s → good_function_structure_probabilistic_independence_bounds L t Φ s σ → inf_coefficient_bound s (n + 1) b.1 (σ * φ) = inf_coefficient_bound s 1 b.1 σ * inf_coefficient_bound s n b.1 φ

def witt_vector_poly_eval : Prop := universal_predicate_quantifier fun L Ω F ι _ _ _ _ _ _ t s => ∀ n : ℕ,
  admissible_norm (fun b : ring_hom_data L t => inf_coefficient_bound s n b.1) (bounded_element_submodule Ω (n • neg_low_s Ω s))

def branch_data : Prop := induction_scheme_reduced_basis_valuation fun L Ω F _ _ _ _ _ _ X b S M => ∀ β f f', f ≠ 0 → f' ≠ 0 →
  (∀ x, M.Over x β → x.to_fin_conversion f = 0 ∨ x.to_fin_conversion f' = 0) → bilinear_valuation_defect M b β f f' = bilinear_valuation_defect M b β f' f

def artin_l_frobenius : Prop := induction_scheme_reduced_basis_valuation fun L Ω F _ _ _ _ _ _ X b S M => ∀ G G' σ σ', gauss_valuation_nondegeneracy M G → gauss_valuation_nondegeneracy M G' → σ ≠ 0 → σ' ≠ 0 →
  (∀ x, (property_closed_under_division Ω σ + gauss_valuation_on_polynomials M G) x = 0 ∨ (property_closed_under_division Ω σ' + gauss_valuation_on_polynomials M G') x = 0) → row_update_pair M b G G' σ σ' = row_update_pair M b G' G σ' σ

def generalized_height_bound_property (p : ∀ (L Ω F ι J : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [Fintype ι] [Fintype J]
    (κ : J → Type) [∀ j, Fintype (κ j)] (t : Ω) (s : ι → F) (σ : F) (s' : ∀ j, κ j → F) (m : J → ℤ) (φ : F)
    (E : divisor_data Ω F) (c : ring_hom_data L t → Ω), Prop) : Prop :=
  universal_predicate_quantifier fun L Ω F ι _ _ _ _ _ _ t s => ∀ (J : Type) [Fintype J] (κ : J → Type) [∀ j, Fintype (κ j)]
    (s' : ∀ j, κ j → F) (m : J → ℤ) (φ σ : F) (Φ : Finset F) (E : divisor_data Ω F) (c : ring_hom_data L t → Ω),
    ratio_set_condition Φ s → (∀ j, ratio_set_condition Φ (s' j)) → good_function_structure_probabilistic_independence_bounds L t Φ s σ → φ ≠ 0 → E = property_closed_under_division Ω φ + ∑ j, m j • neg_low_s Ω (s' j) →
    (∀ x, E x = 0 ∨ valuation_sum_construction Ω s σ x = 0) → (∀ b, c b ≠ 0 ∧ ∀ V, adjoin_simple_condition b.1 V → ∀ a : ∀ j, κ j,
      (∀ j, s' j (a j) ≠ 0 ∧ ∀ e, s' j e / s' j (a j) ∈ V) → (c b)⁻¹ • φ / ∏ j, s' j (a j) ^ m j ∈ V) →
      p L Ω F ι J κ t s σ s' m φ E c

def intermediate_energy_bound : Prop := generalized_height_bound_property fun L Ω F ι J _ _ _ _ _ _ _ κ _ t s σ s' m φ E c => 0 ≤ E ∧ ∀ b : ring_hom_data L t,
  E.sum (fun x k => k * (neg_log (b.1 (x.val (σ / x.frame_K_of_other_place ^ x.to_fin_conversion σ))) - neg_log (center_subring s x b.1))) +
      neg_log (b.1 (c b)) * (neg_low_s Ω s).degree_2 ≤
    (valuation_sum_construction Ω s σ).sum (fun x k => k * (neg_log (b.1 (x.val (φ / x.frame_K_of_other_place ^ x.to_fin_conversion φ))) - ∑ j, m j * neg_log (center_subring (s' j) x b.1))) +
      neg_log (inf_coefficient_bound s 1 b.1 σ) * ∑ j, m j * (neg_low_s Ω (s' j)).degree_2

def field_galois_approximation : Prop := generalized_height_bound_property fun L Ω F ι J _ _ _ _ _ _ _ κ _ t s σ s' m φ E c => finite_dg_structure (fun b => neg_log (b.1 (c b))) →
  0 ≤ E ∧ E.sum (fun x k => k * weighted_sum_sieve_parameters_and_approximation L s t x) + step_mean (fun b => neg_log (b.1 (c b))) * (neg_low_s Ω s).degree_2 ≤
    ∑ j, m j * color_count L t (s' j) s σ

def injective_mapping_existence : Prop := ∀ (L ι : Type) [Field L] [Infinite L] [Fintype ι] (Z : Finset (ι → L)), 0 ∉ Z →
  ∃ l : ι → L, ∀ z ∈ Z, l ⬝ᵥ z ≠ 0

def not_algebraically_independent_wrt_bound : Prop := universal_predicate_quantifier fun L Ω F ι _ _ _ _ _ _ t s => ∀ (Φ : Finset F) (Y : Finset (valuation_subring_data_reduced_basis_valuation Ω F)), ratio_set_condition Φ s →
  ∃ Z : Finset (ι → L), 0 ∉ Z ∧ ∀ l, (∀ z ∈ Z, l ⬝ᵥ z ≠ 0) → good_function_structure_probabilistic_independence_bounds L t Φ s (linear_combination_valuation_implication_chains Ω s l) ∧
    ∀ y ∈ Y, valuation_sum_construction Ω s (linear_combination_valuation_implication_chains Ω s l) y = 0

def hermite_reduction_conditions : Prop := universal_predicate_quantifier fun L Ω F ι _ _ _ _ _ _ t s => ∀ Z : Finset (ι → L), 0 ∉ Z →
  ∃ l, (∀ z ∈ Z, l ⬝ᵥ z ≠ 0) ∧ linear_combination_valuation_implication_chains Ω s l ≠ 0 ∧ ∀ y, valuation_sum_construction Ω s (linear_combination_valuation_implication_chains Ω s l) y ≤ 1

def Indep : Prop := universal_predicate_quantifier fun L Ω F ι _ _ _ _ _ _ t s => ∀ (κ : Type) [Fintype κ] (s' : κ → F) Φ Φ' σ σ',
  ratio_set_condition Φ s → ratio_set_condition Φ s' → ratio_set_condition Φ' s → ratio_set_condition Φ' s' → good_function_structure_probabilistic_independence_bounds L t Φ s σ →
    (good_function_structure_probabilistic_independence_bounds L t Φ' s' σ' → color_count L t s' s σ = color_count L t s s' σ') ∧ (good_function_structure_probabilistic_independence_bounds L t Φ' s σ' → color_count L t s' s σ = color_count L t s' s σ')

def intermediate_subadditivity_bound : Prop := universal_predicate_quantifier fun L Ω F ι _ _ _ _ _ _ t s => ∀ (n : ℕ) (Y : Finset (valuation_subring_data_reduced_basis_valuation Ω F)),
  volume_of_submodule (fun b : ring_hom_data L t => inf_coefficient_bound s n b.1) (bounded_element_submodule Ω (n • neg_low_s Ω s)) ≤ n * ∑ y ∈ Y, weighted_sum_sieve_parameters_and_approximation L s t y +
    volume_of_submodule (fun b : ring_hom_data L t => inf_coefficient_bound s n b.1) (bounded_element_submodule Ω (n • neg_low_s Ω s - ∑ y ∈ Y, Finsupp.single y 1))

def valuation_dimension_and_covering_bounds : Prop := universal_predicate_quantifier fun L Ω F ι _ _ _ _ _ _ t s => ∀ Φ σ, ratio_set_condition Φ s → good_function_structure_probabilistic_independence_bounds L t Φ s σ → 0 < (neg_low_s Ω s).degree_2 →
  ∃ c : ℝ, ∀ n : ℕ, volume_of_submodule (fun b : ring_hom_data L t => inf_coefficient_bound s n b.1) (bounded_element_submodule Ω (n • neg_low_s Ω s)) ≤
    n ^ 2 / 2 * color_count L t s s σ + c * (n + 1)

def valuation_subring_extension_valuation_implication_chains : Prop := ∀ (F K : Type) [Field F] [Field K] (j : F →+* K) (V : ValuationSubring F),
  ∃ V' : ValuationSubring K, ∀ a, j a ∈ V' ↔ a ∈ V

def main_implication_framework : Prop := unconditional_element_property_lift fun L Ω F _ _ _ _ _ t => ∀ (F' : Type) [Field F'] [Algebra Ω F'] [alg_closed_char_zero_with_transcendental_ext Ω F']
  (j : F →ₐ[Ω] F') (y : F), Transcendental Ω y → ∃ d : ℕ, 0 < d ∧ finrank Ω⟮j y⟯ F' = d * finrank Ω⟮y⟯ F ∧
    ∀ (ι : Type) [Fintype ι] (s : ι → F), s ≠ 0 → (∀ Q, ∃ P, weighted_sum_sieve_parameters_and_approximation L (j ∘ s) t Q = weighted_sum_sieve_parameters_and_approximation L s t P) ∧
      ∀ (κ : Type) [Fintype κ] (s' : κ → F) σ, s' ≠ 0 → σ ≠ 0 →
        color_count L t (j ∘ s') (j ∘ s) (j σ) = d * color_count L t s' s σ

def prime_sum_bounded_measurable : Prop := ∀ (Ω K : Type) [Field Ω] [Field K] [Algebra Ω K] (x : K), transcendental_extension_setup Ω x → Nonempty (Sub Ω x) ∧
  (∀ C : Sub Ω x, Transcendental Ω C.y ∧ 0 < finrank Ω⟮C.y⟯ C.F) ∧ ∀ (C₁ C₂ : Sub Ω x) (T : Finset K),
    ∃ (C : Sub Ω x) (j₁ : C₁.F →ₐ[Ω] C.F) (j₂ : C₂.F →ₐ[Ω] C.F), (∀ a ∈ T, ∃ a', algebraMap C.F K a' = a) ∧
      (∀ a, algebraMap C.F K (j₁ a) = algebraMap C₁.F K a) ∧ ∀ a, algebraMap C.F K (j₂ a) = algebraMap C₂.F K a

def main_approximation_theorem : Prop := universal_quantifier_wrapper_scheme_height_bounds fun L Ω K _ _ _ _ _ t x => ∀ T' T : zeta_function_structure K, ∃ r, subfield_height_bound L t x T'.1 T.1 r

def intermediate_divisor_valuation_bound : Prop := universal_quantifier_wrapper_scheme_height_bounds fun L Ω K _ _ _ _ _ t x => ∀ D : lattice_integral_closure K, algebraic_independence_bounding L Ω D → ∃ (n : ℕ) (m : zeta_function_structure K → ℤ) (φ : K),
  0 < n ∧ (∀ T, (m T : ℚ) = n * D T) ∧ φ ≠ 0 ∧ ∀ V, Over L Ω V → ∀ a : D.support → K,
    (∀ T, a T ∈ T.1.1 ∧ a T ≠ 0 ∧ ∀ e ∈ T.1.1, e / a T ∈ V) → φ / ∏ T, a T ^ m T ∈ V

def unconditional_property_lift (p : ∀ (L Ω K : Type) [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] (t : Ω) (x : K),
    (lattice_integral_closure K →ₗ[ℚ] lattice_integral_closure K →ₗ[ℚ] ℝ) → Prop) : Prop :=
  universal_quantifier_wrapper_scheme_height_bounds fun L Ω K _ _ _ _ _ t x => ∀ B, period_matrix_structure L t x B → p L Ω K t x B

def bilinear_form_symmetry_valuation_implication_chains : Prop := unconditional_property_lift fun L Ω K _ _ _ _ _ t x B => ∀ D D', B D D' = B D' D

def bilinear_form_degree_formula : Prop := unconditional_property_lift fun L Ω K _ _ _ _ _ t x B => ∀ (C : Sub Ω x) (ι : Type) [Fintype ι] (s : ι → C.F),
  s ≠ 0 → finrank Ω⟮C.y⟯ C.F * B (ef K t) (mk_word (algebraMap C.F K ∘ s)) = (neg_low_s Ω s).degree_2

def inter_lower_bound_condition : Prop := unconditional_property_lift fun L Ω K _ _ _ _ _ t x B => ∀ (C : Sub Ω x) (ι : Type) [Fintype ι] (s : ι → C.F),
  s ≠ 0 → ∀ a : ℝ, (∀ P, a ≤ weighted_sum_sieve_parameters_and_approximation L s t P) → ∀ D, algebraic_independence_bounding L Ω D → a * B (ef K t) D ≤ B (mk_word (algebraMap C.F K ∘ s)) D

def approx_pair_def : Prop := unconditional_property_lift fun L Ω K _ _ _ _ _ t x B => bilinear_form_axioms L t x B

def inter_implication_extended_scheme_good_family : Prop := main_prop_structure → good_tuple_structure_truncated_gauge_approximation
def inter_implication_b : Prop := main_prop_structure → hyperelliptic_data_bundle → good_tuple_structure_truncated_gauge_approximation → support_decomposition_property
def inter_implication_c_valuation_implication_chains_2 : Prop := main_prop_structure → hyperelliptic_data_bundle → support_decomposition_property → power_valuation_factorization
def inter_implication_d : Prop := main_prop_structure → hyperelliptic_data_bundle → good_tuple_structure_truncated_gauge_approximation → support_decomposition_property → power_valuation_factorization → bounded_valuation_multiplicativity
def inter_implication_e : Prop := main_prop_structure → hyperelliptic_data_bundle → support_decomposition_property → power_valuation_factorization → bounded_valuation_multiplicativity → witt_vector_poly_eval
def inter_implication_f : Prop := main_prop_structure → branch_data
def inter_implication_g : Prop := main_prop_structure → hyperelliptic_data_bundle → branch_data → artin_l_frobenius
def inter_implication_h : Prop := main_prop_structure → hyperelliptic_data_bundle → good_tuple_structure_truncated_gauge_approximation → support_decomposition_property → power_valuation_factorization → artin_l_frobenius → intermediate_energy_bound
def inter_implication_i_valuation_implication_chains_2 : Prop := main_prop_structure → good_tuple_structure_truncated_gauge_approximation → witt_vector_poly_eval → intermediate_energy_bound → field_galois_approximation
def loc_prop_9 : Prop := injective_mapping_existence
def inter_implication_j : Prop := main_prop_structure → hyperelliptic_data_bundle → good_tuple_structure_truncated_gauge_approximation → support_decomposition_property → not_algebraically_independent_wrt_bound
def inter_implication_k_valuation_implication_chains_2 : Prop := main_prop_structure → good_tuple_structure_truncated_gauge_approximation → injective_mapping_existence → not_algebraically_independent_wrt_bound → hermite_reduction_conditions
def inter_independence_condition : Prop := main_prop_structure → good_tuple_structure_truncated_gauge_approximation → bounded_valuation_multiplicativity → witt_vector_poly_eval → field_galois_approximation → injective_mapping_existence → not_algebraically_independent_wrt_bound → Indep
def inter_implication_l : Prop := main_prop_structure → good_tuple_structure_truncated_gauge_approximation → bounded_valuation_multiplicativity → witt_vector_poly_eval → intermediate_subadditivity_bound
def intermediate_prop_a : Prop := main_prop_structure → good_tuple_structure_truncated_gauge_approximation → bounded_valuation_multiplicativity → witt_vector_poly_eval → not_algebraically_independent_wrt_bound → hermite_reduction_conditions → Indep → intermediate_subadditivity_bound → valuation_dimension_and_covering_bounds
def intermediate_prop_b : Prop := valuation_subring_extension_valuation_implication_chains
def prop_j_h_k : Prop := main_prop_structure → good_tuple_structure_truncated_gauge_approximation → valuation_subring_extension_valuation_implication_chains → main_implication_framework
def base_and_condition_implies_result : Prop := main_prop_structure → prime_sum_bounded_measurable
def intermediate_prop_e : Prop := good_tuple_structure_truncated_gauge_approximation → injective_mapping_existence → not_algebraically_independent_wrt_bound → Indep → main_implication_framework → prime_sum_bounded_measurable → main_approximation_theorem
def intermediate_prop_f : Prop := intermediate_divisor_valuation_bound
def intermediate_prop_g : Prop := injective_mapping_existence → not_algebraically_independent_wrt_bound → Indep → prime_sum_bounded_measurable → bilinear_form_symmetry_valuation_implication_chains
def intermediate_prop_h : Prop := main_prop_structure → hyperelliptic_data_bundle → good_tuple_structure_truncated_gauge_approximation → injective_mapping_existence → not_algebraically_independent_wrt_bound → bilinear_form_degree_formula
def inter_prop_i : Prop := main_prop_structure → hyperelliptic_data_bundle → good_tuple_structure_truncated_gauge_approximation → field_galois_approximation → injective_mapping_existence → not_algebraically_independent_wrt_bound → valuation_subring_extension_valuation_implication_chains → main_implication_framework → prime_sum_bounded_measurable → intermediate_divisor_valuation_bound → bilinear_form_symmetry_valuation_implication_chains →
  bilinear_form_degree_formula → inter_lower_bound_condition
def inter_prop_j : Prop := main_prop_structure → good_tuple_structure_truncated_gauge_approximation → witt_vector_poly_eval → injective_mapping_existence → not_algebraically_independent_wrt_bound → valuation_dimension_and_covering_bounds → prime_sum_bounded_measurable → bilinear_form_symmetry_valuation_implication_chains → bilinear_form_degree_formula → inter_lower_bound_condition → approx_pair_def

end bounded_height_framework.scheme_height_bounds.Inter
