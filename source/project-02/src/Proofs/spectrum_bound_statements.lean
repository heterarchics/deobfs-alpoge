import Proofs.bounded_coefficient_height
import Proofs.height_bound_field_extension
import Proofs.integral_element_valuation

noncomputable section
namespace bounded_height_framework.smooth_proper_integral_curve
open height_bound_conjectures_2 Module NumberField IsDedekindDomain Polynomial
open scoped LaurentSeries

section
variable {F : Type} [Field F] [NumberField F]

def Pair.good_outside_finset (P : Pair F) (S : Finset (HeightOneSpectrum (𝓞 F))) : Prop :=
  ∀ l ∉ S, P.exists_good_base_change (l.valuation F).valuationSubring

def bound (S : Finset (HeightOneSpectrum (𝓞 F))) (a b B : ℝ) : ℝ :=
  a * ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + b * Real.log |(discr F : ℝ)| + B

end

def main_bound_statement (g r : ℕ) (ε B : ℝ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : smooth_proper_integral_curve F) (x : C.pointed_stalk_hom)
  j S, finrank ℚ F ≤ r → C.genus_2 = g → place_order_condition x j → C.good_outside_finset S →
    dependent_height_comparison_bound g (valuation_adjoin_subalgebra j) (bound S (1 + ε) (1 + ε) B)

def pair_bound_statement (g n r : ℕ) (ε B : ℝ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : Pair F) j I S,
  finrank ℚ F ≤ r → P.C.genus_2 = g → P.frame_degree = n → place_order_condition P.x j → P.ideal_membership_via_integrality j I → P.good_outside_finset S →
    exists_height_bound_with_embeddings g I (bound S (1 + ε) (1 + ε) B)

def extension_character_bound_statement (g n r : ℕ) (ε B : ℝ) : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] (P : Pair F) j (y : Fin n → P.C.pointed_stalk_hom) (χ : Fin n → valuation_adjoin_subalgebra j →ₐ[F] F) S, finrank ℚ F ≤ r →
  P.C.genus_2 = g → place_order_condition P.x j → Function.Injective y → (P.Δ : Set P.C.X) = .range (fun i => (y i).sequence_term) →
  (∀ i, is_homogeneous_value j (y i) (χ i)) → P.good_outside_finset S → ∃ χ' : Fin n → cast_succ_2 (valuation_adjoin_subalgebra j) E →ₐ[E] E, compatible_algebra_homomorphisms χ χ' ∧
    ∀ m : ℕ, 0 < m → height_bound_condition_height_bound_conjectures_3 m χ' (m * finrank F E * bound S (1 + ε) (1 + ε) B)

def root_separation_bound_statement (n r : ℕ) (a b B : ℝ) : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] (P : Pair F) u f (α : Fin n → E) S, finrank ℚ F ≤ r → P.monic_polynomial_divisibility_characterization u f →
  f.map (algebraMap F E) = ∏ i, (Polynomial.X - C (α i)) → P.good_outside_finset S → pairwise_difference_log_height α / finrank F E ≤ bound S a b B

def no_root_separation_bound_field_extension_valuation_2 : Prop := ∀ n : ℕ, 3 ≤ n → ∀ c < (1 : ℝ), ∀ c' B, ¬ root_separation_bound_statement n 1 c c' B ∧ ¬ root_separation_bound_statement n n c' c B

def pair_existence_and_spectrum : Prop := ∀ (F : Type) [Field F] [NumberField F],
  (∀ g : ℕ, 0 < g → ∃ P : Pair F, P.C.genus_2 = g ∧ P.frame_degree = 2) ∧ ∀ P : Pair F, 0 < P.C.genus_2 → ∃ S, P.good_outside_finset S

end bounded_height_framework.smooth_proper_integral_curve
