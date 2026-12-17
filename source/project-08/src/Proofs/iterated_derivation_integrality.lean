module
public import Proofs.integral_lift_descent_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial IntermediateField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds valuation_height_bounds_4.matrix_filtration_data

section Defs
variable {F K : Type} [Field F] [Field K] [Algebra F K]

def integral_pair_set (F : Type) [Field F] [Algebra F K] (t : K) (d : ℕ) : Set K :=
  {f | IsIntegral (Algebra.adjoin F {t}) f ∧ IsIntegral (Algebra.adjoin F {t⁻¹}) (f / t ^ d)}

def modified_derivation_step (D : Derivation F K K) (t : K) (r : F[X]) (e i : ℕ) (f : K) : K :=
  (e : K) * (aeval t r * D f) + (i : K) * (aeval t (derivative r) * f)

def iterated_derivation_composition_heights_valuations_kahler (D : Derivation F K K) (t : K) (r : F[X]) (i : ℕ) : ℕ → K → K
  | 0 => id
  | n + 1 => modified_derivation_step D t r (n + 1) i ∘ iterated_derivation_composition_heights_valuations_kahler D t r i n

def double_iterated_derivation (D : Derivation F K K) (t : K) (r : F[X]) (n : ℕ) : ℕ → K → K
  | 0 => id
  | M + 1 => double_iterated_derivation D t r n M ∘ iterated_derivation_composition_heights_valuations_kahler D t r (M + 1) n

end Defs

variable (G : ℕ → ℕ)

def growth_function_hypothesis : Prop := ∀ G : ℕ → ℕ, good_function_structure_probabilistic_independence_bounds G → ∀ (F K : Type) [Field F] [NumberField F]
  [Field K] [Algebra F K] (P₀ : F[X][X]) (t₀ y₀ : K) (g : ℕ) (H : ℝ), transcendental_extension_with_trivial_residues_heights_valuations_kahler F K →
  entropy_axioms_full P₀ t₀ y₀ → bounded_bivariate_polynomial P₀ g → bounded_level_bound P₀ ≤ H →
    ∃ (t y : K) (P : F[X][X]) (e : ℕ), entropy_axioms_full P t y ∧ P.Monic ∧ bounded_bivariate_polynomial P (G^[3] g) ∧
      bounded_level_bound P ≤ G^[3] g * (1 + H) ∧ e ≤ G^[3] g ∧
      homogeneous_eval_membership_relation F t y (G^[3] g) (G^[3] g * (1 + H)) t₀ ∧ homogeneous_eval_membership_relation F t y (G^[3] g) (G^[3] g * (1 + H)) y₀ ∧
      IsIntegral (Algebra.adjoin F {t⁻¹}) (y / t ^ e) ∧
      ∀ f : K, IsIntegral (Algebra.adjoin F {t⁻¹}) f → ∃ (q : F[X]) (c : ℕ → F[X]), q.eval 0 ≠ 0 ∧
        aeval t⁻¹ q * f = ∑ j ∈ Finset.range P.natDegree, aeval t⁻¹ (c j) * (y / t ^ e) ^ j

def basis_existence_statement_heights_valuations_kahler_3 : Prop := growth_hierarchy_axioms_algebraic_independence_bounding → integral_basis_existence_heights_valuations_kahler_3 → kaehler_trace_equivalence_heights_valuations_kahler → ∀ G : ℕ → ℕ, good_function_structure_probabilistic_independence_bounds G →
  main_theorem_statement_heights_valuations_kahler G → ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (t y : K)
  (P : F[X][X]) (e g : ℕ) (H : ℝ), transcendental_extension_with_trivial_residues_heights_valuations_kahler F K → entropy_axioms_full P t y → P.Monic → bounded_bivariate_polynomial P (G^[3] g) →
  bounded_level_bound P ≤ G^[3] g * (1 + H) → e ≤ G^[3] g → 0 ≤ H →
  IsIntegral (Algebra.adjoin F {t⁻¹}) (y / t ^ e) →
  (∀ f : K, IsIntegral (Algebra.adjoin F {t⁻¹}) f → ∃ (q : F[X]) (c : ℕ → F[X]), q.eval 0 ≠ 0 ∧
    aeval t⁻¹ q * f = ∑ j ∈ Finset.range P.natDegree, aeval t⁻¹ (c j) * (y / t ^ e) ^ j) →
    ∃ 𝓑 : witt_polynomial_data F K, 𝓑.t = t ∧
      (∀ f : K, IsIntegral (Algebra.adjoin F {𝓑.t}) f →
        ∃ c : Fin (𝓑.m + 1) → F[X], f = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l) ∧
      (∀ f : K, IsIntegral (Algebra.adjoin F {𝓑.t⁻¹}) f →
        ∃ c : Fin (𝓑.m + 1) → F[X], f = ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l)) ∧
      Fintype.card 𝓑.witt_polynomial_data_index_type ≤ iterated_99_composition G g ∧ (∀ l, 𝓑.d l ≤ iterated_99_composition G g) ∧
      (∀ l, homogeneous_eval_membership_relation F t y (iterated_99_composition G g) (iterated_99_composition G g * (1 + H)) (𝓑.ω l) ∧
        homogeneous_eval_membership_relation F t y (iterated_99_composition G g) (iterated_99_composition G g * (1 + H)) (𝓑.dual l)) ∧
      ∀ l l' a j, ht ((𝓑.table l l' a).coeff j) ≤ iterated_99_composition G g * (1 + H)

def discriminant_bound_statement : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (P : F[X][X]) (t y : K) (g : ℕ) (H : ℝ), entropy_axioms_full P t y → P.Monic → bounded_bivariate_polynomial P g →
  bounded_level_bound P ≤ H → P.discr ≠ 0 ∧ P.discr.natDegree ≤ 2 * g ^ 2 ∧
    (∀ j, ht (P.discr.coeff j) ≤ G g * (1 + H)) ∧ ∃ r : F[X], Squarefree r ∧ r ∣ P.discr ∧
      P.discr ∣ r ^ P.discr.natDegree ∧ ∀ j, ht (r.coeff j) ≤ G g * (1 + H)

def valuation_ring_derivation_property : Prop := ∀ (F K : Type) [Field F] [CharZero F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y : K) (r : F[X]) (D : Derivation F K K) (k : ℕ) (O : ValuationSubring K),
  transcendental_extension_with_trivial_residues_heights_valuations_kahler F K → entropy_axioms_full P t y → P.Monic → D t = 1 → Squarefree r → P.discr ∣ r ^ k →
  (∀ c : F, algebraMap F K c ∈ O) → t ∈ O →
    (O.valuation (aeval t r) = 1 → ∀ f ∈ O, D f ∈ O) ∧
    (O.valuation (aeval t r) < 1 → ∃ (e : ℕ) (π : K), 0 < e ∧ e ≤ P.natDegree ∧ π ≠ 0 ∧
      O.valuation π < 1 ∧ (∀ f : K, f ≠ 0 → ∃ m : ℤ, O.valuation f = O.valuation π ^ m) ∧
      O.valuation (aeval t r) = O.valuation π ^ e ∧
      ∀ (f : K) (m : ℤ), f ≠ 0 → O.valuation f = O.valuation π ^ m →
        O.valuation (aeval t r * D f - (m : K) / e * (aeval t (derivative r) * f)) <
          O.valuation f)

def iterated_derivation_integrality : Prop := ∀ (F K : Type) [Field F] [CharZero F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y : K) (r : F[X]) (D : Derivation F K K) (k M : ℕ), transcendental_extension_with_trivial_residues_heights_valuations_kahler F K →
  entropy_axioms_full P t y → P.Monic → D t = 1 → Squarefree r → P.discr ∣ r ^ k →
  P.natDegree * P.discr.natDegree ≤ M → ∀ (f : K) (A : F[X][X]),
    aeval t P.discr * f = A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y →
      IsIntegral (Algebra.adjoin F {t}) (double_iterated_derivation D t r P.natDegree M f)

def integral_element_representation_heights_valuations_kahler : Prop := ∀ (F K : Type) [Field F] [CharZero F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y : K) (r : F[X]) (D : Derivation F K K) (k M : ℕ), transcendental_extension_with_trivial_residues_heights_valuations_kahler F K →
  entropy_axioms_full P t y → P.Monic → D t = 1 → Squarefree r → P.discr ∣ r ^ k →
  P.natDegree * P.discr.natDegree ≤ M → ∀ x : K, IsIntegral (Algebra.adjoin F {t}) x →
    ∃ (A : F[X][X]) (c : ℕ → ℕ → F), x = A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y +
      ∑ j ∈ Finset.range P.natDegree, ∑ i ∈ Finset.range (2 * P.discr.natDegree),
        algebraMap F K (c j i) * double_iterated_derivation D t r P.natDegree M (t ^ i * y ^ j / aeval t P.discr)

def height_bound_for_basis_terms_heights_valuations_kahler_3 : Prop := ∀ G : ℕ → ℕ, good_function_structure_probabilistic_independence_bounds G → main_theorem_statement_heights_valuations_kahler G → ∀ (F K : Type) [Field F]
  [NumberField F] [Field K] [Algebra F K] (P : F[X][X]) (t y : K) (r : F[X]) (D : Derivation F K K)
  (g M : ℕ) (H : ℝ), entropy_axioms_full P t y → D t = 1 → bounded_bivariate_polynomial P g → bounded_level_bound P ≤ H → 0 ≤ H →
  P.discr ≠ 0 → P.discr.natDegree ≤ g → r.natDegree ≤ g → M ≤ g →
  (∀ j, ht (P.discr.coeff j) ≤ H) → (∀ j, ht (r.coeff j) ≤ H) →
    ∀ i j, i < 2 * P.discr.natDegree → j < P.natDegree →
      homogeneous_eval_membership_relation F t y (G^[(g + 2) ^ 9] g) (G^[(g + 2) ^ 9] g * (1 + H))
        (double_iterated_derivation D t r P.natDegree M (t ^ i * y ^ j / aeval t P.discr))

def spanning_set_existence_heights_valuations_kahler : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y : K) (e g : ℕ) (H : ℝ) (ι : Type) [Fintype ι] (f : ι → K), transcendental_extension_with_trivial_residues_heights_valuations_kahler F K →
  entropy_axioms_full P t y → P.Monic → bounded_bivariate_polynomial P g → bounded_level_bound P ≤ H → e ≤ g → Fintype.card ι ≤ g →
  IsIntegral (Algebra.adjoin F {t⁻¹}) (y / t ^ e) →
  (∀ x : K, IsIntegral (Algebra.adjoin F {t⁻¹}) x → ∃ (q : F[X]) (c : ℕ → F[X]), q.eval 0 ≠ 0 ∧
    aeval t⁻¹ q * x = ∑ j ∈ Finset.range P.natDegree, aeval t⁻¹ (c j) * (y / t ^ e) ^ j) →
  (∀ i, IsIntegral (Algebra.adjoin F {t}) (f i) ∧ homogeneous_eval_membership_relation F t y g H (f i)) →
  (∀ x : K, IsIntegral (Algebra.adjoin F {t}) x → ∃ (A : F[X][X]) (c : ι → F),
    x = A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y + ∑ i, algebraMap F K (c i) * f i) →
    ∀ d : ℕ, ∃ s : Finset K, s.card ≤ G (g + d) ∧
      (∀ b ∈ s, b ∈ integral_pair_set F t d ∧ homogeneous_eval_membership_relation F t y (G (g + d)) (G (g + d) * (1 + H)) b) ∧
      ∀ x ∈ integral_pair_set F t d, x ∈ Submodule.span F (s : Set K)

def integral_basis_existence_heights_valuations_kahler_2 : Prop := ∀ (F K : Type) [Field F] [CharZero F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y : K) (D : ℕ) (s : ℕ → Finset K), transcendental_extension_with_trivial_residues_heights_valuations_kahler F K → entropy_axioms_full P t y → P.Monic →
  (∀ j < P.natDegree, IsIntegral (Algebra.adjoin F {t⁻¹}) (y ^ j / t ^ D)) →
  (∀ d ≤ D, (∀ b ∈ s d, b ∈ integral_pair_set F t d) ∧
    ∀ x ∈ integral_pair_set F t d, x ∈ Submodule.span F (s d : Set K)) →
    ∃ 𝓑 : witt_polynomial_data F K, 𝓑.t = t ∧
      (∀ f : K, IsIntegral (Algebra.adjoin F {𝓑.t}) f →
        ∃ c : Fin (𝓑.m + 1) → F[X], f = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l) ∧
      (∀ f : K, IsIntegral (Algebra.adjoin F {𝓑.t⁻¹}) f →
        ∃ c : Fin (𝓑.m + 1) → F[X], f = ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l)) ∧
      (∀ l, 𝓑.d l ≤ D) ∧ 𝓑.ω 0 = 1 ∧ ∀ l, l ≠ 0 → ∃ b ∈ s (𝓑.d l),
        𝓑.ω l = b - ((Algebra.trace F⟮t⟯ K b : F⟮t⟯) : K) / (P.natDegree : K)

def dual_basis_height_bound_heights_valuations_kahler : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : witt_polynomial_data F K) (P : F[X][X]) (y : K) (g : ℕ) (H : ℝ), transcendental_extension_with_trivial_residues_heights_valuations_kahler F K → entropy_axioms_full P 𝓑.t y →
  P.Monic → bounded_bivariate_polynomial P g → bounded_level_bound P ≤ H → (∀ l, 𝓑.d l ≤ g) →
    (∀ b, homogeneous_eval_membership_relation F 𝓑.t y g H b → homogeneous_eval_membership_relation F 𝓑.t y (G g) (G g * (1 + H))
      (b - ((Algebra.trace F⟮𝓑.t⟯ K b : F⟮𝓑.t⟯) : K) / (P.natDegree : K))) ∧
    ((∀ l, homogeneous_eval_membership_relation F 𝓑.t y g H (𝓑.ω l)) → (∀ l, homogeneous_eval_membership_relation F 𝓑.t y (G g) (G g * (1 + H)) (𝓑.dual l)) ∧
      ∀ l l' a j, ht ((𝓑.table l l' a).coeff j) ≤ G g * (1 + H))

def lift_preserves_growth_condition_heights_valuations_kahler_2 : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → discriminant_bound_statement G'
def kaehler_trace_implies_valuation_derivation : Prop := kaehler_trace_equivalence_heights_valuations_kahler → valuation_ring_derivation_property
def valuation_derivation_implies_iterated_integrality : Prop := valuation_ring_derivation_property → iterated_derivation_integrality
def implication_b_to_representation : Prop := valuation_ring_derivation_property → integral_element_representation_heights_valuations_kahler
def lift_preserves_spanning : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → spanning_set_existence_heights_valuations_kahler G'
def implication_to_basis_existence : Prop := integral_basis_existence_heights_valuations_kahler_3 → integral_basis_existence_heights_valuations_kahler_2
def lift_preserves_dual_height_heights_valuations_kahler_3 : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → dual_basis_height_bound_heights_valuations_kahler G'

def main_assembly_heights_valuations_kahler : Prop := lift_preserves_growth_condition_heights_valuations_kahler_2 → kaehler_trace_implies_valuation_derivation →
  valuation_derivation_implies_iterated_integrality → implication_b_to_representation → height_bound_for_basis_terms_heights_valuations_kahler_3 → lift_preserves_spanning → implication_to_basis_existence →
  lift_preserves_dual_height_heights_valuations_kahler_3 → basis_existence_statement_heights_valuations_kahler_3

def final_implication_heights_valuations_kahler : Prop := growth_function_hypothesis → basis_existence_statement_heights_valuations_kahler_3 → integral_basis_monotonicity

end valuation_height_bounds_4.heights_valuations_kahler
