import Proofs.norm_decomposition_properties

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.integral_element_structure

open Module reduced_basis_valuation IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

def universal_field_extension_lift (p : ∀ (L Ω K F : Type) [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K]
    [Algebra Ω F] [Algebra F K], Ω → Prop) : Prop :=
  universal_quantifier_wrapper_scheme_height_bounds fun L Ω K _ _ _ _ _ t _ => ∀ (F : Type) [Field F] [Algebra Ω F] [Algebra F K] [IsScalarTower Ω F K]
    [alg_closed_char_zero_with_transcendental_ext Ω F], p L Ω K F t

def quotient_etale_pderiv_vanishing : Prop := unconditional_property_lift fun L Ω K _ _ _ _ _ t x B => B (ef K t) (ef K t) = 0 ∧
  (∀ D, ∃ q : ℚ, B (ef K t) D = q) ∧ B (ef K t) (norm_of_finset K ({1, x} : Finset K)) = 1 ∧ algebraic_independence_bounding L Ω (ef K t) ∧
  ∀ D, algebraic_independence_bounding L Ω D → 0 ≤ B (ef K t) D

def valuation_subring_existence_valuation_module_main_theorems : Prop := universal_field_extension_lift fun L Ω K F _ _ _ _ _ _ _ _ t => ∀ (P : valuation_subring_data_reduced_basis_valuation Ω F) (b : ring_hom_data L t),
  ∃ V : ValuationSubring K, valuation_subring_condition_valuation_module_main_theorems b.1 V ∧ ∀ a : F, algebraMap F K a ∈ V ↔ P.upper_tail_sup 0 a ∧ b.1 (P.val a) ≤ 1

def modular_action_structure : Prop := valuation_transcendence_main fun L Ω K F _ _ _ _ _ _ _ _ t y B =>
  ∃ (E : lattice_integral_closure K → divisor_data Ω F) (l : lattice_integral_closure K → valuation_subring_data_reduced_basis_valuation Ω F → ring_hom_data L t → ℝ≥0), Loc y B E l

def set_indicator_representation : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F] (E : divisor_data Ω F)
  (Z : Finset (valuation_subring_data_reduced_basis_valuation Ω F)), ∃ ev : F →ₗ[Ω] Z → Ω, (∀ a ∈ bounded_element_submodule Ω E, ∀ P : Z, ev a P = P.1.val (a * P.1.frame_K_of_other_place ^ E P)) ∧
    bounded_element_submodule Ω E ⊓ LinearMap.ker ev = bounded_element_submodule Ω (E - ∑ P ∈ Z, Finsupp.single P 1) ∧
    (2 * (genus_2 Ω F : ℤ) + Z.card ≤ E.degree_2 → (bounded_element_submodule Ω E).map ev = ⊤) ∧
    (E - ∑ P ∈ Z, Finsupp.single P 1 : divisor_data Ω F).degree_2 = E.degree_2 - Z.card

def height_and_divisor_axioms : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F],
  (∀ S : Finset F, finset_nontrivial S → (∀ s ∈ S, s ∈ bounded_element_submodule Ω (monomial_weight Ω S)) ∧ 0 ≤ (monomial_weight Ω S).degree_2 ∧ ∀ P : valuation_subring_data_reduced_basis_valuation Ω F,
    monomial_weight Ω S P = -low (fun s : S => (s : F)) P ∧ ∃ s ∈ S, s ≠ 0 ∧ P.to_fin_conversion s = -monomial_weight Ω S P) ∧
  (∀ (a : F) (E : divisor_data Ω F), a ≠ 0 → ∀ φ, a * φ ∈ bounded_element_submodule Ω (E - property_closed_under_division Ω a) ↔ φ ∈ bounded_element_submodule Ω E) ∧
  ∀ u : F, list_not_in_image Ω [u] → {c : Ω | ∃ P : valuation_subring_data_reduced_basis_valuation Ω F, 2 ≤ P.to_fin_conversion (u - algebraMap Ω F c)}.Finite ∧
    0 < (monomial_weight Ω {1, u}).degree_2

def good_function_structure_probabilistic_independence_bounds : Prop := universal_field_extension_lift fun L Ω _ F _ _ _ _ _ _ _ _ t => ∀ S : Finset F, finset_nontrivial S → 0 < (monomial_weight Ω S).degree_2 →
  ∀ Q : Finset (S → L), 0 ∉ Q → ∃ (l : S → L) (a : F) (Z : Finset (valuation_subring_data_reduced_basis_valuation Ω F)), (∀ z ∈ Q, l ⬝ᵥ z ≠ 0) ∧
    a = ∑ s : S, card_le_pow_self Ω (l s) * (s : F) ∧ is_data_bundle L S a Z ∧ ∀ b : ring_hom_data L t, ∃ P : valuation_subring_data_reduced_basis_valuation Ω F,
      b.1 (P.val (a * P.frame_K_of_other_place ^ monomial_weight Ω S P)) = center_subring (fun s : S => (s : F)) P b.1

def full_equivalence_data : Prop := valuation_transcendence_main fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ E (l : lattice_integral_closure K → valuation_subring_data_reduced_basis_valuation Ω F → ring_hom_data L t → ℝ≥0),
  Loc y B E l → ∀ S : Finset F, finset_nontrivial S → 0 < (monomial_weight Ω S).degree_2 → ∀ (J : Type) [Fintype J] (R : J → Finset F),
    (∀ j, finset_nontrivial (R j)) → ∃ a Z, is_data_bundle L S a Z ∧ ∀ α : J →₀ ℕ, scaled_finrank_bilinear_form Ω y B (mono (fun j => norm_of_finset K (R j)) α) (norm_of_finset K S) =
      -∑ P ∈ Z, step_mean fun b => neg_log (l (norm_of_finset K (∏ j, R j ^ α j)) P b)

def higher_structure_transfer : Prop := valuation_transcendence_main fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ E (l : lattice_integral_closure K → valuation_subring_data_reduced_basis_valuation Ω F → ring_hom_data L t → ℝ≥0),
  Loc y B E l → ∀ N (u : F), nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 L t y B N → list_not_in_image Ω [u] → {c : L | ¬∃ Z : Finset (valuation_subring_data_reduced_basis_valuation Ω F),
    is_data_bundle L {1, u} (u - card_le_pow_self Ω c) Z ∧ (∀ P ∈ Z, P.to_fin_conversion (u - card_le_pow_self Ω c) = 1 ∧ monomial_weight Ω {1, u} P = 0 ∧
      ∀ b, l (norm_of_finset K {1, u}) P b = 1) ∧ -∑ P ∈ Z, step_mean (fun b => neg_log (l N P b)) ≤ scaled_finrank_bilinear_form Ω y B N (norm_of_finset K {1, u})}.Finite

def bounded_independent_size : Prop := valuation_transcendence_main fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ E (l : lattice_integral_closure K → valuation_subring_data_reduced_basis_valuation Ω F → ring_hom_data L t → ℝ≥0),
  Loc y B E l → ∀ N, nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 L t y B N → (finrank Ω (bounded_element_submodule Ω (E N)) : ℝ) = threshold_count t y B N ∧
    ∀ (ν : ring_hom_data L t → F → ℝ≥0) U, bounded_to_subring (line_chart F N) ν U → U ≤ bounded_element_submodule Ω (E N) ∧
      ∀ b, ∀ a ∈ U, ∀ P : valuation_subring_data_reduced_basis_valuation Ω F, b.1 (P.val (a * P.frame_K_of_other_place ^ E N P)) ≤ l N P b * ν b a

def power_condition : Prop := valuation_transcendence_main fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ N (u : F), nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 L t y B N → list_not_in_image Ω [u] → ∃ C : ℝ,
  ∀ (j : ℕ) (ν : ring_hom_data L t → F → ℝ≥0) U, bounded_to_subring (line_chart F (N + (j : ℚ) • norm_of_finset K {1, u})) ν U →
    (finrank Ω U : ℝ) = threshold_count t y B (N + (j : ℚ) • norm_of_finset K {1, u}) → volume_of_submodule ν U ≤ j * scaled_finrank_bilinear_form Ω y B N (norm_of_finset K {1, u}) + C

def local_height_decrement_bound : Prop := valuation_transcendence_main fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ E (l : lattice_integral_closure K → valuation_subring_data_reduced_basis_valuation Ω F → ring_hom_data L t → ℝ≥0),
  Loc y B E l → ∀ (S₀ S : Finset F) a Z, field_setup Ω S₀ S → is_data_bundle L S a Z → ∃ C : ℝ, ∀ (R : Finset F) N N', finset_nontrivial R →
    nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 L t y B N → equivalent_characters L Ω N' (N + norm_of_finset K S) → equivalent_characters L Ω N' (norm_of_finset K S₀ + norm_of_finset K R) →
    ∀ (ν ν' : ring_hom_data L t → F → ℝ≥0) U U', bounded_to_subring (line_chart F N) ν U → (finrank Ω U : ℝ) = threshold_count t y B N →
      bounded_to_subring (line_chart F N') ν' U' → (∀ φ ∈ U, a * φ ∈ U' ∧ ∀ b, ν' b (a * φ) ≤ ν b φ) →
      adjoin_simple_condition ν' U' (S₀ * R : Finset F) → (finrank Ω U' : ℝ) = threshold_count t y B N' ∧
        volume_of_submodule ν U - ∑ P ∈ Z, step_mean (fun b => neg_log (l (norm_of_finset K R) P b)) - C ≤ volume_of_submodule ν' U'

def witt_vector_valuation_filtration : Prop := valuation_transcendence_main fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ (J : Type) [Fintype J] (S₀ : Finset F) (S : J → Finset F),
  (∀ j, field_setup Ω S₀ (S j)) → ∃ C : ℝ, ∀ j, ∃ (l : S j → L) (a : F), a = ∑ s : S j, card_le_pow_self Ω (l s) * (s : F) ∧
    ∀ α β : J →₀ ℕ, β = α + Finsupp.single j 1 → ∀ (ν ν' : ring_hom_data L t → F → ℝ≥0) U U',
      bounded_to_subring (line_chart F (tag_of K S₀ S α)) ν U → (finrank Ω U : ℝ) = threshold_count t y B (tag_of K S₀ S α) →
      bounded_to_subring (line_chart F (tag_of K S₀ S β)) ν' U' → (∀ φ ∈ U, a * φ ∈ U' ∧ ∀ b, ν' b (a * φ) ≤ ν b φ) →
      adjoin_simple_condition ν' U' (cross_product_finset S₀ S β) → (finrank Ω U' : ℝ) = threshold_count t y B (tag_of K S₀ S β) ∧
        volume_of_submodule ν U - scaled_finrank_bilinear_form Ω y B (tag_of K S₀ S α) (tag_of K S₀ S α) / 2 - C ≤
          volume_of_submodule ν' U' - scaled_finrank_bilinear_form Ω y B (tag_of K S₀ S β) (tag_of K S₀ S β) / 2

def inductive_height_lower_bound : Prop := valuation_transcendence_main fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ (J : Type) [Fintype J] [Nonempty J] (S₀ : Finset F)
  (S : J → Finset F), (∀ j, field_setup Ω S₀ (S j)) → ∃ C : ℝ, ∀ (α : J →₀ ℕ) (ν : ring_hom_data L t → F → ℝ≥0) U,
    bounded_to_subring (line_chart F (tag_of K S₀ S α)) ν U → adjoin_simple_condition ν U (cross_product_finset S₀ S α) → (finrank Ω U : ℝ) = threshold_count t y B (tag_of K S₀ S α) ∧
      scaled_finrank_bilinear_form Ω y B (tag_of K S₀ S α) (tag_of K S₀ S α) / 2 - C * (∑ j, (α j : ℝ) + 1) ≤ volume_of_submodule ν U

def height_decomposition_valuation_module_main_theorems : Prop := valuation_transcendence_main fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ (Y ι : Type) [AddCommGroup Y] [Module Ω Y] [Fintype ι]
  [LinearOrder ι] (Λ : ValuationSubring K → Set Y) (p : ι → Y →ₗ[Ω] F) N (ν : ring_hom_data L t → Y → ℝ≥0) U,
  filtration_data_structure_module_map_teichmuller L Λ p N → bounded_to_subring Λ ν U → ∃ (ν' : ι → ring_hom_data L t → F → ℝ≥0) (U' : ι → Submodule Ω F),
    finrank Ω U = ∑ i, finrank Ω (U' i) ∧ volume_of_submodule ν U = ∑ i, volume_of_submodule (ν' i) (U' i) ∧
    (∀ i, bounded_to_subring (line_chart F (N i)) (ν' i) (U' i) ∧
      ∀ φ ∈ U, (∀ j, i < j → p j φ = 0) → p i φ ∈ U' i ∧ ∀ b, ν' i b (p i φ) ≤ ν b φ) ∧
    ((∀ i, nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 L t y B (N i)) → (finrank Ω U : ℝ) ≤ ∑ i, threshold_count t y B (N i) ∧
      ((finrank Ω U : ℝ) = ∑ i, threshold_count t y B (N i) → ∀ i, (finrank Ω (U' i) : ℝ) = threshold_count t y B (N i)))

def list_length_height_property (q : ℕ → Prop) : Prop := valuation_transcendence_main fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ (Y ι : Type) [AddCommGroup Y]
  [Module Ω Y] [Module F Y] [IsScalarTower Ω F Y] [Fintype ι] (Λ : lattice_integral_closure K → ValuationSubring K → Set Y)
  (N : ι → lattice_integral_closure K), geometric_data L Ω F Λ N → ∀ (l : List F) D (a : ℝ), q l.length → list_not_in_image Ω l →
    (∀ i, nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 L t y B (N i + D)) → compatibility_condition_extension_data_boundedness L t y B (Λ (D + list_norm_sum K l)) (fun i => N i + (D + list_norm_sum K l)) a →
      compatibility_condition_extension_data_boundedness L t y B (Λ D) (fun i => N i + D) (a + l.length)

def base_change_mth_power : Prop := list_length_height_property (· = 1)

def arbitrary_length_height_property : Prop := list_length_height_property fun _ => True

def upper_height_bound_filtration : Prop := valuation_transcendence_main fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ (J : Type) [Fintype J] [Nonempty J] (S₀ : Finset F)
  (S R : J → Finset F), (∀ j, field_setup Ω S₀ (S j) ∧ field_setup Ω S₀ (R j) ∧
    ∃ l : List F, list_not_in_image Ω l ∧ equivalent_characters L Ω (list_norm_sum K l) (norm_of_finset K (S j) + norm_of_finset K (R j))) →
  ∃ C : ℝ, ∀ (α : J →₀ ℕ) (ν : ring_hom_data L t → F → ℝ≥0) U, bounded_to_subring (line_chart F (tag_of K S₀ S α)) ν U →
    (finrank Ω U : ℝ) = threshold_count t y B (tag_of K S₀ S α) →
      volume_of_submodule ν U ≤ scaled_finrank_bilinear_form Ω y B (tag_of K S₀ S α) (tag_of K S₀ S α) / 2 + C * (∑ j, (α j : ℝ) + 1)

def common_base_finset_existence : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F] (J : Type) [Fintype J]
  (S : J → Finset F), (∀ j, finset_nontrivial (S j) ∧ 0 < (monomial_weight Ω (S j)).degree_2) → ∃ S₀, ∀ j, field_setup Ω S₀ (S j)

def monomial_shift_condition : Prop := universal_field_extension_lift fun L Ω K F _ _ _ _ _ _ _ _ _ => predicate_implication_from_base L Ω K fun _ _ _ _ _ o G e M =>
  ∀ m I, geometric_data L Ω F (submodule_map_by_matrix F G e m I) (fun α : I => mono M α) ∧ ∀ D, ring_like_structure_on_relation Ω (submodule_map_by_matrix F G e m I D) ∧ letI := finset_linear_order_lift o I
    filtration_data_structure_module_map_teichmuller L (submodule_map_by_matrix F G e m I D) (fun α : I => (lcoeff F α.1).restrictScalars Ω) fun α => mono M α + D

def cone_valuation_axiom : Prop := universal_field_extension_lift fun L Ω K F _ _ _ _ _ _ _ _ _ => predicate_implication_from_base L Ω K fun _ σ _ _ _ o G e M =>
  ∀ E (H : σ → Finset (σ →₀ F)), height_condition_complex L Ω o G e M E H → ∀ S₀ : Finset F, finset_nontrivial S₀ → ∀ m I, genus_bound_with_ratios o m I → ∀ α ∈ I,
    ∀ s ∈ cross_product_finset S₀ (fun i => (H i).image (· i)) α, ∃ φ : MvPolynomial σ F,
      (∀ V, Over L Ω V → φ ∈ submodule_map_by_matrix F G e m I (norm_of_finset K S₀ + (m : ℚ) • E) V) ∧ (∀ β, α ≺[o] β → φ.coeff β = 0) ∧ φ.coeff α = s

def Top : Prop := valuation_transcendence_main fun L Ω K F _ _ _ _ _ _ _ _ t y B => predicate_implication_from_base L Ω K fun _ σ _ _ _ o G e M => Nonempty σ →
  ∀ E (H : σ → Finset (σ →₀ F)), height_condition_complex L Ω o G e M E H → ∀ S₀, (∀ i, field_setup Ω S₀ ((H i).image (· i))) → ∃ C : ℝ,
    ∀ m I, genus_bound_with_ratios o m I → compatibility_condition_extension_data_boundedness L t y B (submodule_map_by_matrix F G e m I (norm_of_finset K S₀ + (m : ℚ) • E))
      (fun α : I => mono M α + (norm_of_finset K S₀ + (m : ℚ) • E)) (C * (m + 1) * I.card)

def Lift : Prop := unconditional_property_lift fun L Ω K _ _ _ _ _ t _ B => predicate_implication_from_base L Ω K fun _ σ _ _ _ o G e M => ∀ o' M',
  chain_of_boxes L Ω o' G e M' → ∀ X, ∃ (l : List K) (H H' : σ → Finset (σ →₀ K)), list_not_in_image Ω l ∧
    height_condition_complex L Ω o G e M (X + list_norm_sum K l) H ∧ height_condition_complex L Ω o' G e M' (X + list_norm_sum K l) H' ∧
    ∀ i, 0 < B (ef K t) (M i + (X + list_norm_sum K l)) ∧ 0 < B (ef K t) (M' i + (X + list_norm_sum K l))

def lift_over_intermediate_field : Prop := unconditional_property_lift fun L Ω K _ _ _ _ _ _ x _ => predicate_implication_from_base L Ω K fun _ σ _ _ _ o G e M => ∀ o' M',
  chain_of_boxes L Ω o' G e M' → ∀ X, ∃ (F : Type) (_ : Field F) (_ : Algebra Ω F) (_ : Algebra F K) (_ : IsScalarTower Ω F K)
    (_ : alg_closed_char_zero_with_transcendental_ext Ω F) (y : F) (l : List F) (H H' : σ → Finset (σ →₀ F)), algebraMap F K y = x ∧
    list_not_in_image Ω l ∧ height_condition_complex L Ω o G e M (X + list_norm_sum K l) H ∧ height_condition_complex L Ω o' G e M' (X + list_norm_sum K l) H' ∧
    ∀ i, 0 < (monomial_weight Ω ((H i).image (· i))).degree_2 ∧ 0 < (monomial_weight Ω ((H' i).image (· i))).degree_2

def divisor_class_properties : Prop := unconditional_property_lift fun L Ω K _ _ _ _ _ t _ B => predicate_implication_from_base L Ω K fun _ σ _ _ _ o G e M => Nonempty σ →
  ∀ X, ∃ C : ℝ, ∀ m I, genus_bound_with_ratios o m I → (∀ α ∈ I, C ≤ B (ef K t) (mono (fun i => M i + X) α)) →
    C * (m + 1) * I.card < ∑ α ∈ I, B (mono (fun i => M i + X) α) (mono (fun i => M i + X) α) →
      ∃ φ, φ ≠ 0 ∧ ∀ V, Over L Ω V → invariant_point_nearby G e m ((m : ℚ) • X) V φ

def has_disjoint_union_axioms : Prop := unconditional_property_lift fun L Ω K _ _ _ _ _ _ _ B => predicate_implication_from_base L Ω K fun _ σ _ _ _ _ G e M => Nonempty σ →
  ∀ o' M', chain_of_boxes L Ω o' G e M' → ∃ (E D : lattice_integral_closure K) (C : ℝ), ∀ (m : ℕ) (I : Finset (σ →₀ ℕ)),
    (∀ α, α ∈ I ↔ ∑ i, α i = m) → ∑ α ∈ I, B (mono (fun i => M i + E) α + D) (mono (fun i => M i + E) α + D) ≤
      ∑ α ∈ I, B (mono (fun i => M' i + E) α + D) (mono (fun i => M' i + E) α + D) + C * (m + 1) * I.card

def complex_witness_predicate : Prop := unconditional_property_lift fun L Ω K _ _ _ _ _ _ _ B => predicate_implication_from_base L Ω K fun _ _ _ _ _ _ G e M => ∀ o' M',
  chain_of_boxes L Ω o' G e M' → ∑ i, B (M i) (M i) ≤ ∑ i, B (M' i) (M' i)

def phi_property : Prop := Base → abelian_data → height_and_divisor_axioms → quotient_etale_pderiv_vanishing
def conjecture_2_proposition : Prop := Base → valuation_subring_existence_valuation_module_main_theorems
def main_implication_final : Prop := Base → valuation_subring_bounded_property → height_and_divisor_axioms → valuation_subring_existence_valuation_module_main_theorems → modular_action_structure
def base_implies_conjecture_4 : Prop := Base → set_indicator_representation
def prop_chain_to_k : Prop := Base → height_and_divisor_axioms
def base_implies_conjecture_6 : Prop := Base → basis_element_not_in_span → height_and_divisor_axioms → good_function_structure_probabilistic_independence_bounds
def base_implies_conjecture_7 : Prop := Base → height_and_divisor_axioms → valuation_subring_existence_valuation_module_main_theorems → good_function_structure_probabilistic_independence_bounds → full_equivalence_data
def lattice_reduction_implication_chain_b : Prop := Base → height_and_divisor_axioms → higher_structure_transfer
def prop_b_implication : Prop := Base → valuation_subring_bounded_property → bounded_independent_size
def base_implies_global_bound : Prop := Base → unique_delta_existence → set_indicator_representation → height_and_divisor_axioms → modular_action_structure → higher_structure_transfer → bounded_independent_size → power_condition
def base_implies_local_height_decrement : Prop := Base → unique_delta_existence → set_indicator_representation → height_and_divisor_axioms → bounded_independent_size → local_height_decrement_bound
def conjecture_12 : Prop := Base → height_and_divisor_axioms → modular_action_structure → full_equivalence_data → local_height_decrement_bound → witt_vector_valuation_filtration
def conjecture_13 : Prop := Base → subadditive_monotone_functional → height_and_divisor_axioms → modular_action_structure → bounded_independent_size → witt_vector_valuation_filtration → inductive_height_lower_bound
def conjecture_14 : Prop := Base → valuation_subring_bounded_property → flag_decomposition_property → modular_action_structure → bounded_independent_size → height_decomposition_valuation_module_main_theorems
def hypothesis_to_opaque_result_2 : Prop := quotient_etale_pderiv_vanishing → rank_decomposition_property → height_decomposition_valuation_module_main_theorems → power_condition → base_change_mth_power
def hypothesis_to_opaque_result_3 : Prop := quotient_etale_pderiv_vanishing → base_change_mth_power → arbitrary_length_height_property
def prop_implication_chain_c_valuation_module_main_theorems_3 : Prop := Base → prime_sum_bounded_measurable → height_and_divisor_axioms → modular_action_structure → witt_vector_valuation_filtration → arbitrary_length_height_property → power_condition → upper_height_bound_filtration
def prop_implication_chain_d_valuation_module_main_theorems : Prop := Base → height_and_divisor_axioms → common_base_finset_existence
def hypothesis_to_opaque_result_4 : Prop := weight_below_after_subtracting_monomial → monomial_shift_condition
def hypothesis_to_opaque_result_5 : Prop := cone_valuation_axiom
def prop_implication_chain_f_valuation_module_main_theorems : Prop := Base → subadditive_monotone_functional → monomial_shift_condition → cone_valuation_axiom → height_decomposition_valuation_module_main_theorems → inductive_height_lower_bound → Top
def lift_from_setup_hypotheses : Prop := quotient_etale_pderiv_vanishing → field_element_factorization_property → matrix_split_data → Sub → Lift
def prop_implication_chain_h_valuation_module_main_theorems : Prop := Base → abelian_data → Lift → lift_over_intermediate_field
def three_hypotheses_dual_height_result : Prop := Base → existence_of_nonzero_valuation_element → field_element_factorization_property → lift_over_intermediate_field → common_base_finset_existence → monomial_shift_condition → Top → arbitrary_length_height_property → divisor_class_properties
def statement_triple_implies_k : Prop :=
  Base → field_element_factorization_property → height_and_divisor_axioms → modular_action_structure → lift_over_intermediate_field → common_base_finset_existence → monomial_shift_condition → Top → height_decomposition_valuation_module_main_theorems → upper_height_bound_filtration → has_disjoint_union_axioms
def hypothesis_to_opaque_result_6 : Prop := delta_function_structure → multiset_symmetric_sum_identity → has_disjoint_union_axioms → complex_witness_predicate

end bounded_height_framework.scheme_height_bounds.integral_element_structure
