module
public import Proofs.number_field_discriminant_count
public import Proofs.ultrafilter_discriminant_bounds
public import Proofs.witt_vector_height

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.number_field_counting_bounds
open NumberField Module diophantine_approximation_height_bounds Filter Polynomial bounded_height_framework.V.adelic_transcendence_setup bounded_height_framework.V.adelic_transcendence_setup.weighted_family

def fiber_sum_zero {n : ℕ} {F : Type} [Field F] (π : Fin n → Fin n) (y : Fin n → F) : Prop :=
  ∀ a, ∑ b ∈ Finset.univ.filter fun b => π b = a, y b = 0

def radical_condition (m : ℕ) (x : ℂ) : Prop := ∀ (R : ℚ[X]) (q k : ℕ), q.Prime → ¬ q ∣ m →
  IsIntegral ℤ (aeval x R ^ (k + 1) / q) → IsIntegral ℤ (aeval x R / q)

structure good_tuple_structure_density_approximation_conditions {n : ℕ} (m : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (z : Fin (n + 1) → ℂ) : Prop where
  integral : IsIntegral ℤ (z 0)
  conjugate : ∀ x : ℂ, aeval x (minpoly ℚ (z 0)) = 0 ↔ ∃ b, z b = x
  fibre : fiber_sum_zero π z
  ne : z 0 ≠ 0
  least : ∀ R : ℚ[X], IsIntegral ℤ (aeval (z 0) R) → (fiber_sum_zero π fun b => aeval (z b) R) →
    ‖fun b => aeval (z b) R‖ < ‖z‖ → aeval (z 0) R = 0
  radical : radical_condition m (z 0)

structure approximation_data_structure_density_approximation_conditions {n k : ℕ} (π : Fin (n + 1) → Fin (n + 1)) (δ c J : ℝ) (m : ℕ)
    (z : Option (Fin k) → Fin (n + 1) → ℂ) : Prop where
  modulus : 0 < m ∧ (m : ℝ) ≤ Real.exp J
  minimal : ∀ j, good_tuple_structure_density_approximation_conditions m π (z j)
  size : ∀ j, ‖z j‖ ≤ Real.exp (c * J)
  close : ∀ j, ‖z (some j) - z none‖ ≤ Real.exp (-δ * J) * ‖z (some j)‖

def algebraic_independence_with_growth_bound {k : ℕ} (ρ : ℕ → ℝ) (e : ℕ) (J : ℝ) (t : Fin k → ℂ) : Prop := ∀ P : MvPolynomial (Fin k) ℤ,
  P.totalDegree ≤ e → (∀ a, |(P.coeff a : ℝ)| ≤ Real.exp (ρ P.totalDegree * J)) → MvPolynomial.aeval t P = 0 → P = 0

def main_density_statement : Prop := ∀ k : ℕ, ∀ δ > (0 : ℝ), ∃ ρ : ℕ → ℝ, (∀ r, 0 < ρ r) ∧ ∀ e : ℕ, ∃ J₀ : ℝ, ∀ J ≥ J₀,
  ∀ T : Finset ℂ, Real.exp (δ * J) ≤ T.card → ∃ t : Fin k → ℂ, (∀ j, t j ∈ T) ∧ algebraic_independence_with_growth_bound ρ e J t

def cell_partition_statement : Prop := ∀ (n r : ℕ) (s : ℝ), 0 < s → ∃ cell : (Fin n → ℂ) → Fin ((4 * r + 1) ^ (2 * n)),
  ∀ y y', ‖y‖ ≤ r * s → ‖y'‖ ≤ r * s → cell y = cell y' → ‖y - y'‖ < s

def derivation_irreducible_statement : Prop := ∀ (K K₁ : Type) [Field K] [CharZero K] [Field K₁] [CharZero K₁] [Algebra K K₁]
  (D : Derivation ℚ K K) (D₁ : Derivation ℚ K₁ K₁) (h : K[X]),
  (∀ f, D₁ (algebraMap K K₁ f) = algebraMap K K₁ (D f)) → Irreducible h →
    ∃ R : K[X], ∀ y : K₁, aeval y h = 0 → D₁ y = aeval y R

def linear_independence_statement : Prop := ∀ (K K₁ : Type) [Field K] [CharZero K] [Field K₁] [CharZero K₁] [Algebra K K₁] (s k : ℕ)
  (𝒯 : tower_data_probabilistic_independence_bounds K K₁ s) (t : Fin k → K₁),
  (∀ P : MvPolynomial (Fin k) K, (∀ a, P.coeff a ∈ 𝒯.κ) → MvPolynomial.aeval t P = 0 → P = 0) →
    LinearIndependent K₁ fun j a => 𝒯.D a (t j)

def val_divisibility_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (τ : F →+* ℂ) (m q : ℕ) (x : F) (R : ℚ[X]),
  radical_condition m (τ x) → q.Prime → ¬ q ∣ m → (∀ w : FinitePlace F, w (q : F) < 1 → w (q * aeval x R) < 1) →
    ∀ w : FinitePlace F, w (q : F) < 1 → w (aeval x R) ≤ 1

def integral_combination_existence : Prop := ∀ (Φ : Type) [Fintype Φ] (k m N : ℕ) (E : Finset Nat.Primes) (Λ : ℝ) (f : Φ → ℚ)
  (μ : Φ → Fin k → ℚ), 0 < m → 0 < N → (∀ φ, f φ ≠ 0) → (∀ q : Nat.Primes, (q : ℕ) ∣ N → q ∈ E) → controlled_padic_approximation E Λ f μ →
    ∃ cl : (Fin k → ℤ) →+ ZMod m, ∀ (F : Type) [Field F] [NumberField F] (τ : F →+* ℂ) (x : F) (R : Fin k → ℚ[X]),
      x ≠ 0 → IsIntegral ℤ x → radical_condition m (τ x) →
      (power_series_converges_to_power_series_convergence N x (fun r => aeval x (R r) / x) (fun φ => (f φ : F)) fun φ r => (μ φ r : F)) →
      (power_series_converges_to_power_series_convergence N (1 + x) (fun r => aeval x (R r) / (1 + x)) (fun φ => (f φ : F)) fun φ r => (μ φ r : F)) →
      ∀ v, cl v = 0 → IsIntegral ℤ (N * ∑ r, v r * aeval x (R r))

def determinant_vanishing_density_approximation_conditions : Prop := ∀ (n k N M : ℕ) (δ : ℝ), 0 < δ → 0 < N → 3 + 3 * (n + 1) * δ ≤ k * δ → ∃ J₀ : ℝ, ∀ J ≥ J₀,
  ∀ (F Φ : Type) [Field F] [NumberField F] [Fintype Φ] (τ : F →+* ℂ) (π : Fin (n + 1) → Fin (n + 1)) (c : ℝ) (m : ℕ)
    (x : Option (Fin k) → Fin (n + 1) → F) (R : Fin k → Option (Fin k) → ℚ[X]) (E : Finset Nat.Primes) (f : Φ → ℚ)
    (μ : Φ → Fin k → ℚ), Fintype.card Φ ≤ M → (approximation_data_structure_density_approximation_conditions π δ c J m fun j b => τ (x j b)) → (∀ φ, f φ ≠ 0) →
    (∀ q : Nat.Primes, (q : ℕ) ∣ N → q ∈ E) → controlled_padic_approximation E (δ * J / 8) f μ →
    (∀ r j, fiber_sum_zero π fun b => aeval (x j b) (R r j)) →
    (∀ j b, (power_series_converges_to_power_series_convergence N (x j b) (fun r => aeval (x j b) (R r j) / x j b) (fun φ => (f φ : F)) fun φ r => (μ φ r : F)) ∧
      (power_series_converges_to_power_series_convergence N (1 + x j b) (fun r => aeval (x j b) (R r j) / (1 + x j b)) (fun φ => (f φ : F))
        fun φ r => (μ φ r : F)) ∧
      ∃ ℓ : Fin k → F, (∀ r, aeval (x j b) (R r j) - aeval (x none b) (R r none) = (x j b - x none b) * ℓ r) ∧
        power_series_converges_to_power_series_convergence N (x j b - x none b) ℓ (fun φ => (f φ : F)) fun φ r => (μ φ r : F)) →
    (Matrix.of fun r j => aeval (x (some j) 0) (R r (some j))).det = 0

structure cluster_data_structure {n : ℕ} (k : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (δ c : ℝ) (ρ : ℕ → ℝ) : Type 1 where
  𝒮 : setup_data
  F : ℕ → Type
  [field : ∀ i, Field (F i)]
  [numberField : ∀ i, NumberField (F i)]
  d : ℕ
  degree : ∀ i, finrank ℚ (F i) = d
  𝔸 : ultrafilter_limit_field_structure 𝒮.U 𝒮.J F
  τ : ∀ i, F i →+* ℂ
  x : Option (Fin k) → Fin (n + 1) → 𝔸.L
  cluster : ∀ᶠ i in 𝒮.U, ∃ m, approximation_data_structure_density_approximation_conditions π δ c (𝒮.J i) m fun j b => τ i (𝔸.val i (x j b))
  alg_indep_growth_bound : ∀ e, ∀ᶠ i in 𝒮.U, algebraic_independence_with_growth_bound ρ e (𝒮.J i) fun j => τ i (𝔸.val i (x (some j) 0))

attribute [instance] cluster_data_structure.field cluster_data_structure.numberField

def ultraproduct_polynomial_nonvanishing : Prop := ∀ (n k : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (δ c : ℝ) (ρ : ℕ → ℝ)
  (Z : cluster_data_structure k π δ c ρ) (j : Z.𝒮.𝔸.L →+* Z.𝔸.L), (∀ r, 0 < ρ r) →
  (∀ y, ∀ᶠ i in Z.𝒮.U, Z.𝔸.val i (j y) = (Z.𝒮.𝔸.val i y : ℚ)) → ∀ P : MvPolynomial (Fin k) Z.𝒮.𝔸.L,
    (∀ a, Z.𝒮.𝔸.height_bound_algebraic_independence (P.coeff a)) → MvPolynomial.eval₂ j (fun r => Z.x (some r) 0) P = 0 → P = 0

def no_cluster_data_exists : Prop := ∀ (n k : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (δ c : ℝ) (ρ : ℕ → ℝ), 0 < δ → (∀ r, 0 < ρ r) →
  3 + 3 * (n + 1) * δ ≤ k * δ → IsEmpty (cluster_data_structure k π δ c ρ)

def no_simultaneous_cluster_and_growth : Prop := ∀ (n k : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (δ c : ℝ) (ρ : ℕ → ℝ), 0 < δ →
  (∀ r, 0 < ρ r) → 3 + 3 * (n + 1) * δ ≤ k * δ → ∃ e : ℕ, ∀ J ≥ (e : ℝ), ∀ (m : ℕ)
    (z : Option (Fin k) → Fin (n + 1) → ℂ), approximation_data_structure_density_approximation_conditions π δ c J m z → ¬ algebraic_independence_with_growth_bound ρ e J fun j => z (some j) 0

def cardinality_subexponential_bound : Prop := ∀ (n : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (c : ℝ), ∀ ε > (0 : ℝ), ∃ J₀ : ℝ, ∀ J ≥ J₀,
  ∀ (m : ℕ) (T : Finset ℂ), 0 < m → (m : ℝ) ≤ Real.exp J →
    (∀ t ∈ T, ∃ z, good_tuple_structure_density_approximation_conditions m π z ∧ ‖z‖ ≤ Real.exp (c * J) ∧ z 0 = t) → (T.card : ℝ) ≤ Real.exp (ε * J)

def divisibility_implies_valuation_condition : Prop := ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (m : ℕ) (x : K),
  (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K → p ∣ m) → radical_condition m (σ x)

def primitive_element_with_bounded_solution : Prop := ∀ n : ℕ, ∃ c : ℝ, ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (m : ℕ),
  finrank ℚ K = n + 1 → (∀ x, radical_condition m (σ x)) → ∃ α : (Fin (n + 1) → Fin (n + 1)) → K,
    IntermediateField.adjoin ℚ (Set.range α) = ⊤ ∧ ∀ π, α π = 0 ∨
      ∃ z, good_tuple_structure_density_approximation_conditions m π z ∧ ‖z‖ ≤ Real.exp (c * (1 + Real.log |(discr K : ℝ)|)) ∧ z 0 = σ (α π)

def implication_chain_1_density_approximation_conditions : Prop := derivation_logarithmic_matrix.existence_dual_derivations → finite_places_bijection.derivation_span_by_transcendence_basis → linear_independence_statement
def implication_chain_2_density_approximation_conditions : Prop := finite_place_evaluation → val_divisibility_bound → integral_combination_existence
def main_statement_from_lemmas : Prop := cell_partition_statement → integral_combination_existence → determinant_vanishing_density_approximation_conditions
def auxiliary_implication_chain_admissible_tangent_vectors : Prop := finite_places_bijection.ultrafilter_limit_field_axioms → ultraproduct_polynomial_nonvanishing
def implication_chain_4_density_approximation_conditions : Prop := finite_places_bijection.ultrafilter_limit_field_axioms → finite_places_bijection.ultrafilter_approximation_by_number_fields → ultrafilter_algebraic_int_extension → auxiliary_transfer_statement → place_bounded_decomposition_existence →
  padic_matrix_existence → derivation_irreducible_statement → linear_independence_statement → ultraproduct_polynomial_nonvanishing → determinant_vanishing_density_approximation_conditions → no_cluster_data_exists
def implication_chain_5_density_approximation_conditions : Prop := adelic_ring_exists → no_cluster_data_exists → no_simultaneous_cluster_and_growth
def implication_chain_6_density_approximation_conditions : Prop := cell_partition_statement → main_density_statement → no_simultaneous_cluster_and_growth → cardinality_subexponential_bound
def theta_implies_target : Prop := integral_basis_existence_bounded_height_framework → primitive_element_with_bounded_solution
def triple_implication_core : Prop := divisibility_implies_valuation_condition → primitive_element_with_bounded_solution → cardinality_subexponential_bound → malle_conjecture_number_field_counting.recursive_exponential_cardinality

theorem number_field_discriminant_bound_density_approximation_conditions (dual : derivation_logarithmic_matrix.existence_dual_derivations) (expansion : finite_places_bijection.derivation_span_by_transcendence_basis) (values : finite_places_bijection.ultrafilter_limit_field_axioms)
    (points : finite_places_bijection.ultrafilter_approximation_by_number_fields) (ambient_affine_space : adelic_ring_exists) (instance_construction_discriminant_height_main : ultrafilter_algebraic_int_extension) (sub_fin_succ : auxiliary_transfer_statement)
    (pairwise_smul_image : place_bounded_decomposition_existence) (pole : padic_matrix_existence) (option_eval_helper : finite_place_evaluation) (theta : integral_basis_existence_bounded_height_framework)
    (choice : main_density_statement) (analytic_approximation_vanishing : cell_partition_statement) (derivative : derivation_irreducible_statement) (radical : val_divisibility_bound)
    (discriminant : divisibility_implies_valuation_condition) (rank : implication_chain_1_density_approximation_conditions) (derivation_sub_linear_combination : implication_chain_2_density_approximation_conditions)
    (h_main_statement : main_statement_from_lemmas) (from_good : auxiliary_implication_chain_admissible_tangent_vectors) (sequence : implication_chain_4_density_approximation_conditions) (relation : implication_chain_5_density_approximation_conditions)
    (count : implication_chain_6_density_approximation_conditions) (generated : theta_implies_target) (core : triple_implication_core) : malle_conjecture_number_field_counting.recursive_exponential_cardinality :=
  core discriminant (generated theta) (count analytic_approximation_vanishing choice (relation ambient_affine_space (sequence values points instance_construction_discriminant_height_main sub_fin_succ
    pairwise_smul_image pole derivative (rank dual expansion) (from_good values) (h_main_statement analytic_approximation_vanishing (derivation_sub_linear_combination option_eval_helper radical)))))

end bounded_height_framework.V.number_field_counting_bounds
