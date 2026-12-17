import Proofs.wronskian_height_bounds
import Proofs.different_ramification_bound

noncomputable section

open NumberField Height Module Polynomial

namespace bounded_height_framework.height_bound_conjectures_2.adelic_structure

def splits_as_linear_factors {R K : Type} [CommRing R] [Field K] [Algebra R K] (f : R[X]) {d : ℕ} (α : Fin d → K) : Prop :=
  f.map (algebraMap R K) = C (algebraMap R K f.leadingCoeff) * ∏ i, (X - C (α i))

def max_pairwise_difference {K : Type} [Field K] {d : ℕ} (w : AbsoluteValue K ℝ) (α : Fin d → K) : ℝ :=
  ⨆ p : Fin d × Fin d, w (α p.1 - α p.2)

def gen_set_at_j {F : Type} (L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (S : Set (FinitePlace F)) : Set (FinitePlace L) :=
  {v | ∃ w ∈ S, v.maximalIdeal.asIdeal.under (𝓞 F) = w.maximalIdeal.asIdeal}

def discriminant_formula_conjecture : Prop := ∀ (R K : Type) [CommRing R] [Field K] [CharZero K] [Algebra R K] [FaithfulSMul R K]
  (f : R[X]) (d : ℕ) (α : Fin d → K), f ≠ 0 → splits_as_linear_factors f α → f.natDegree = d ∧ algebraMap R K f.discr =
    algebraMap R K f.leadingCoeff ^ (2 * d - 2) * ∏ i, ∏ j ∈ Finset.Ioi i, (α i - α j) ^ 2

def log_height_multiplicativity_conjecture_discriminant_height_main_2 : Prop := ∀ (F E ι : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [Finite ι] (x : ι → F), logHeight (algebraMap F E ∘ x) = finrank F E * logHeight x

def conductor_properties_conjecture : Prop :=
  (∀ (F : Type) [Field F] [NumberField F] (S T : Set (FinitePlace F)),
    0 ≤ sum_log_abs_norm_places S ∧ (T.Finite → S ⊆ T → sum_log_abs_norm_places S ≤ sum_log_abs_norm_places T)) ∧
  (∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (y : Fin d → F), Function.Injective y → (minimal_difference_places y).Finite) ∧
  (∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L],
    gen_set_at_j L (Set.univ : Set (FinitePlace F)) = Set.univ ∧ (∀ S : Set (FinitePlace F), S.Finite → (gen_set_at_j L S).Finite) ∧
    ∀ (w : FinitePlace F) (v : FinitePlace L), v ∈ gen_set_at_j L {w} → ∀ x : F,
      (v (algebraMap F L x) ≤ 1 ↔ w x ≤ 1) ∧ (v (algebraMap F L x) = 1 ↔ w x = 1)) ∧
  ∀ m : ℤ, m ≠ 0 → {w : FinitePlace ℚ | w m < 1}.Finite ∧ sum_log_abs_norm_places {w : FinitePlace ℚ | w m < 1} = Real.log (max_distance m)

def discriminant_conductor_inequality : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [IsGalois F L] (S : Set (FinitePlace F)), S.Finite →
  (∀ w ∉ S, Algebra.IsUnramifiedIn (𝓞 L) w.maximalIdeal.asIdeal) →
    Real.log |(NumberField.discr L : ℝ)| + sum_log_abs_norm_places (gen_set_at_j L S) ≤
      finrank F L * (Real.log |(NumberField.discr F : ℝ)| + sum_log_abs_norm_places S) + finrank ℚ L * Real.log (finrank F L)

def discriminant_root_separation_bound : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (d : ℕ)
  (f : F[X]) (α : Fin d → L), f ≠ 0 → splits_as_linear_factors f α → Function.Injective α → {w | ¬ good_reduction_at_v_height_valuation_decomposition f w}.Finite ∧
    ∀ w, good_reduction_at_v_height_valuation_decomposition f w → ∃ a b : F, a ≠ 0 ∧ ∀ v ∈ gen_set_at_j L {w}, ∀ i, v ((α i - algebraMap F L b) / algebraMap F L a) ≤ 1 ∧
      ∀ j, i ≠ j → v ((α i - α j) / algebraMap F L a) = 1

def unramified_from_valuation_condition : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [IsGalois F L] (d : ℕ) (β : Fin d → L) (w : FinitePlace F), IntermediateField.adjoin F (Set.range β) = ⊤ →
  (∀ (σ : L ≃ₐ[F] L) i, σ (β i) ∈ Set.range β) →
  (∀ v ∈ gen_set_at_j L {w}, ∀ i, v (β i) ≤ 1 ∧ ∀ j, i ≠ j → v (β i - β j) = 1) →
    Algebra.IsUnramifiedIn (𝓞 L) w.maximalIdeal.asIdeal

def discriminant_valuation_upper_bound : Prop := ∀ (K : Type) [Field K] [CharZero K] (w : AbsoluteValue K ℝ) (f : ℤ[X]) (d : ℕ) (α : Fin d → K),
  IsNonarchimedean w → 2 ≤ d → f ≠ 0 → splits_as_linear_factors f α →
    w f.discr ≤ max_pairwise_difference w α ^ (d * (d - 1)) ∧ w f.discr ≤ (w f.leadingCoeff * max_pairwise_difference w α) ^ 2 ∧
      ∀ l : ℕ, l.Prime → w l < 1 → w (d * f.leadingCoeff) = 1 → max_pairwise_difference w α < 1 → w f.discr ≤ w l ^ (d - 1)

def root_separation_from_discriminant : Prop := ∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ (f : ℤ[X]) (N : ℕ) (q : ℚ), f.natDegree = d →
  f.discr ≠ 0 → 0 < N → q ≠ 0 → (∀ (K : Type) [Field K] [NumberField K] (α : Fin d → K) (w : FinitePlace K),
    splits_as_linear_factors f α → w (q : K) ≤ max_pairwise_difference w.1 α ^ N) → ∀ α ∈ f.rootSet ℂ, ∀ β ∈ f.rootSet ℂ,
      ‖α - β‖ ≤ B * max_distance (f.leadingCoeff * f.discr) ^ (1 + ε) * |(q : ℝ)| ^ (N : ℝ)⁻¹

def height_and_size_properties : Prop :=
  (∀ m : ℤ, 1 ≤ max_distance m ∧ (m ≠ 0 → max_distance m ≤ |(m : ℝ)|) ∧ ∀ m' : ℤ, max_distance (m * m') ≤ max_distance m * max_distance m') ∧
  ∀ d : ℕ, ∃ c ≥ (1 : ℝ), ∀ f : ℤ[X], f ≠ 0 → f.natDegree = d → 1 ≤ size f ∧ (∀ i, |(f.coeff i : ℝ)| ≤ size f) ∧
    |(f.discr : ℝ)| ≤ c * size f ^ (2 * d - 2) ∧ (∀ α ∈ f.rootSet ℂ, ‖α‖ ≤ c * size f) ∧
    (∀ α : Fin d → ℂ, splits_as_linear_factors f α → |(f.leadingCoeff : ℝ)| * ∏ i, max 1 ‖α i‖ ≤ c * size f) ∧
    ∀ x y : ℤ, |(MvPolynomial.eval ![x, y] (f.homogenize d) : ℝ)| ≤ c * size f * max |(x : ℝ)| |(y : ℝ)| ^ d

def homogenization_coprime_factorization : Prop := ∀ (f : ℤ[X]) (d : ℕ) (x y V : ℤ) (α : Fin d → ℂ), f.natDegree = d → splits_as_linear_factors f α → IsCoprime x y →
  V = MvPolynomial.eval ![x, y] (f.homogenize d) → V ≠ 0 → (V : ℂ) = f.leadingCoeff * ∏ i, (x - α i * y) ∧
    ∃ (g : ℤ[X]) (β : Fin d → ℂ), g.natDegree = d ∧ g.leadingCoeff = V ∧ g.discr = f.discr ∧
      (∀ i, β i ∈ g.rootSet ℂ) ∧ ∀ i j, β i - β j = (α i - α j) / ((x - α i * y) * (x - α j * y))

def pairwise_root_product_bound : Prop := ∀ d : ℕ, 2 ≤ d → ∃ c ≥ (0 : ℝ), ∀ (α : Fin d → ℂ) (x y : ℂ), (∀ i, x - α i * y ≠ 0) → ∃ a b,
  max ‖x‖ ‖y‖ ^ (d - 2) * ∏ i, ∏ j ∈ Finset.Ioi i, ‖α i - α j‖ ≤ c * (∏ i, max 1 ‖α i‖) ^ (d - 2) *
    (∏ i, ‖x - α i * y‖) * ‖(α a - α b) / ((x - α a * y) * (x - α b * y))‖

def valuation_pullback_relations : Prop := ∀ d : ℕ, ∃ c ≥ (1 : ℝ), ∀ (G : MvPolynomial (Fin 2) ℤ) (L : ℝ), G.IsHomogeneous d →
  Squarefree (MvPolynomial.map (Int.castRingHom ℚ) G) → (∀ s, |(G.coeff s : ℝ)| ≤ L) →
    ∃ (f : ℤ[X]) (t : ℕ), t ≤ d ∧ f ≠ 0 ∧ f.natDegree = d ∧ f.discr ≠ 0 ∧ size f ≤ c * L ∧
      ∀ x y : ℤ, MvPolynomial.eval ![x, y - t * x] (f.homogenize d) = MvPolynomial.eval ![x, y] G

def implication_chain_1_discriminant_height_main : Prop := gaussian_theta_transformations.different_not_divisible_by_prime_power_gaussian_theta_transformations → conductor_properties_conjecture → discriminant_conductor_inequality
def implication_chain_2_discriminant_height_main : Prop := discriminant_formula_conjecture → conductor_properties_conjecture → discriminant_root_separation_bound
def implication_chain_3_discriminant_height_main : Prop := log_height_multiplicativity_conjecture_discriminant_height_main_2 → conductor_properties_conjecture → discriminant_conductor_inequality → discriminant_root_separation_bound → unramified_from_valuation_condition → number_field_height →
  root_separation_bound_extension
def implication_chain_4_discriminant_height_main : Prop := conductor_properties_conjecture → number_field_height → birch_swinnerton_dyer_conjecture
def implication_discriminant_bound : Prop := discriminant_formula_conjecture → discriminant_valuation_upper_bound
def implication_root_separation_main : Prop := discriminant_formula_conjecture → conductor_properties_conjecture → root_separation_bound_extension → root_separation_from_discriminant
def implication_height_properties : Prop := discriminant_formula_conjecture → height_and_size_properties
def implication_final_result : Prop := discriminant_formula_conjecture → height_and_size_properties → discriminant_valuation_upper_bound → root_separation_from_discriminant → root_separation_general
def monic_property : Prop := height_and_size_properties → root_separation_general → root_separation_monic
def transform_property : Prop := discriminant_formula_conjecture → homogenization_coprime_factorization
def discriminant_property : Prop := height_and_size_properties → homogenization_coprime_factorization → root_separation_general → diophantine_approximation_bounds_2
def combined_property_discriminant_height_main : Prop := discriminant_formula_conjecture → height_and_size_properties → homogenization_coprime_factorization → pairwise_root_product_bound → root_separation_general → homogenized_bivariate_bound
def elementary_row_addition : Prop := discriminant_formula_conjecture → valuation_pullback_relations
def degree_property : Prop := height_and_size_properties → valuation_pullback_relations → homogenized_bivariate_bound → squarefree_homogeneous_bound

def full_conclusion_discriminant_height_main : Prop := root_separation_bound_extension ∧ birch_swinnerton_dyer_conjecture ∧ root_separation_general ∧ root_separation_monic ∧ diophantine_approximation_bounds_2 ∧ homogenized_bivariate_bound ∧ squarefree_homogeneous_bound

theorem main_result_discriminant_height_main (derivative_of_minimal_polynomial : gaussian_theta_transformations.different_not_divisible_by_prime_power_gaussian_theta_transformations) (discr : discriminant_formula_conjecture) (ext : log_height_multiplicativity_conjecture_discriminant_height_main_2)
    (fiber_sum_bound_chart_section_projection : conductor_properties_conjecture) (invariant_2 : implication_chain_1_discriminant_height_main) (good : implication_chain_2_discriminant_height_main) (valuation_in_adjoin_is_base_field : unramified_from_valuation_condition)
    (divisors : implication_chain_3_discriminant_height_main) (integers : implication_chain_4_discriminant_height_main) (loc : implication_discriminant_bound) (complex : implication_root_separation_main) (size : implication_height_properties)
    (lift_implies_root_sep : implication_final_result) (monic : monic_property) (transform : transform_property) (liouville_approximation_bound_via_liouville_constant_formula : discriminant_property) (root_pair_sep_ineq : pairwise_root_product_bound)
    (lift_preservation_main : combined_property_discriminant_height_main) (upper_unipotent_3x3 : elementary_row_addition) (specific_integral_property_two : degree_property) (points : number_field_height) : full_conclusion_discriminant_height_main :=
  have hd := divisors ext fiber_sum_bound_chart_section_projection (invariant_2 derivative_of_minimal_polynomial fiber_sum_bound_chart_section_projection) (good discr fiber_sum_bound_chart_section_projection) valuation_in_adjoin_is_base_field points
  have hs := size discr
  have hw := lift_implies_root_sep discr hs (loc discr) (complex discr fiber_sum_bound_chart_section_projection hd)
  have ht := lift_preservation_main discr hs (transform discr) root_pair_sep_ineq hw
  ⟨hd, integers fiber_sum_bound_chart_section_projection points, hw, monic hs hw, liouville_approximation_bound_via_liouville_constant_formula hs (transform discr) hw, ht, specific_integral_property_two hs (upper_unipotent_3x3 discr) ht⟩

end bounded_height_framework.height_bound_conjectures_2.adelic_structure
