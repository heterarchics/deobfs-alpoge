import Proofs.integral_basis_minkowski

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField Module MvPolynomial

section Defs
variable {F : Type} [Field F] [NumberField F]
def integral_trace_condition_algebraic_number_theory_minkowski_2 {ι : Type} (b : ι → 𝓞 F) (g : F) : Prop := ∀ i, ∃ m : ℤ, Algebra.trace ℚ F (g * (b i : F)) = m
def approximation_by_integral_element_algebraic_number_theory_minkowski_2 {ι : Type} (b : ι → 𝓞 F) (x : F) (ε : ℝ) : Prop := ∃ g, integral_trace_condition_algebraic_number_theory_minkowski_2 b g ∧ house (x - g) ≤ ε
def bounded_dual_basis_condition (b : Fin (finrank ℚ F) → 𝓞 F) (G : ℝ) : Prop := (∀ i, house ((b i : 𝓞 F) : F) ≤ 2 * G) ∧
  ∃ b' : Fin (finrank ℚ F) → F, (∀ i j, Algebra.trace ℚ F (b' i * (b j : F)) = if i = j then 1 else 0) ∧
    ∀ i, house (b' i) * G ≤ 4
def ideal_log_sum_bound (g : F) (R ε D : ℝ) : Prop := ∃ (y : F) (I : Ideal (𝓞 F)), I ≠ ⊥ ∧
  (∀ s : 𝓞 F, s ∈ I ↔ integral_trace_condition_algebraic_number_theory_minkowski_2 (id : 𝓞 F → 𝓞 F) ((s : F) * y)) ∧
  Real.log (Ideal.absNorm I) + ∑ w : InfinitePlace F, w.mult * Real.posLog (R * w (g - y) / ε) ≤ finrank ℚ F * D
def polynomial_evaluation_shift {r : ℕ} (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) : MvPolynomial (Fin r) (𝓞 F) :=
  aeval (fun i => C (s i) + X i) P
def polynomial_truncation_agreement {R : Type} [CommRing R] {r : ℕ} (m : ℕ) (η η' : MvPolynomial (Fin r) R) : Prop := ∀ μ : Fin r →₀ ℕ, μ.degree < m → η.coeff μ = η'.coeff μ
def coefficient_height_bound_algebraic_number_theory_minkowski_2 {r : ℕ} (ℓ : ℝ) (m : ℕ) (η : MvPolynomial (Fin r) (𝓞 F)) (B : ℝ) : Prop :=
  ∀ μ : Fin r →₀ ℕ, μ.degree < m → house ((η.coeff μ : 𝓞 F) : F) * Real.exp (ℓ * μ.degree) ≤ B
def bounded_degree_coeff_condition {r : ℕ} (ℓ : ℝ) (k : ℕ) (P : MvPolynomial (Fin r) ℤ) (B : ℝ) : Prop :=
  (∀ i, P.degreeOf i ≤ k) ∧ ∀ μ : Fin r →₀ ℕ, |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) ≤ B
structure good_frame_structure_algebraic_number_theory_minkowski {r : ℕ} (s : Fin r → 𝓞 F) (ℓ Λ : ℝ) : Prop where
  rho_def : integral_basis_property_algebraic_number_theory_minkowski s Λ
  abs_le_mul_height_one : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ
  size : 0 ≤ ℓ ∧ ℓ * r ≤ Λ ∧ log_three_times_bound_plus_house F + Real.log (house_bound_algebraic_number_theory_minkowski F) + r ≤ Λ
  frame : ∃ (c : Fin (finrank ℚ F) → Finset (Fin r) → ℤ) (G : ℝ), 0 < G ∧ bounded_dual_basis_condition (fun i => tensor_table_evaluate s (c i)) G ∧
    ∀ i, mv_poly_weight_bounded ℓ (c i) (2 * G)
end Defs

def frame_existence_statement_algebraic_number_theory_minkowski : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ), 8 * scaled_convolution_partition_identity F * finrank ℚ F * approximation_constant F ≤ g →
  ∃ (s : Fin (scaled_convolution_partition_identity F + 1) → 𝓞 F) (c : Fin (finrank ℚ F) → Finset (Fin (scaled_convolution_partition_identity F + 1)) → ℤ),
    (∀ i, house ((s i : 𝓞 F) : F) ≤ 2 * g ∧ ∀ w : InfinitePlace F, (g : ℝ) / 2 ≤ w (s i)) ∧
    bounded_dual_basis_condition (fun i => tensor_table_evaluate s (c i)) ((2 * g) ^ scaled_convolution_partition_identity F * g) ∧
    ∀ i, mv_poly_weight_bounded (Real.log (2 * g)) (c i) (2 * ((2 * g) ^ scaled_convolution_partition_identity F * g))
def approximation_to_divisibility : Prop := ∀ (F : Type) [Field F] [NumberField F] (b : Fin (finrank ℚ F) → 𝓞 F) (G D ε : ℝ), 1 ≤ G →
  bounded_dual_basis_condition b G → 2 * Real.log (2 * finrank ℚ F * G) + 2 * log_three_times_bound_plus_house F + 5 ≤ D → 0 < ε → ε ≤ Real.exp (-9 * D) →
  ∃ s : 𝓞 F, house (s : F) ≤ Real.exp (7 * D) ∧
    ∀ g, integral_trace_condition_algebraic_number_theory_minkowski_2 b g → approximation_by_integral_element_algebraic_number_theory_minkowski_2 b ((s : F) * g) ε → ideal_log_sum_bound g (Real.exp (7 * D)) ε D
def ideal_containment_from_sums : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Set F) (D ε : ℝ), 2 * log_three_times_bound_plus_house F + 5 ≤ D →
  0 < ε → ε ≤ 1 → (∀ t : Finset F, (t : Set F) ⊆ S → (t.card : ℝ) ≤ 5 * finrank ℚ F * D + 1 →
    ideal_log_sum_bound (∑ g ∈ t, g) (Real.exp (7 * D)) ε D) →
  ∃ a : 𝓞 F, a ≠ 0 ∧ house (a : F) ≤ Real.exp (4 * D) ∧ ∀ g ∈ S, approximation_by_integral_element_algebraic_number_theory_minkowski_2 (id : 𝓞 F → 𝓞 F) ((a : F) * g) ε
def ideal_decomposition_statement : Prop := ∀ (F : Type) [Field F] [NumberField F] (a : 𝓞 F) (A : ℝ), a ≠ 0 → house (a : F) ≤ Real.exp A →
  ∃ t : Fin (3 * scaled_convolution_partition_identity F) → 𝓞 F, (∀ i, house ((t i : 𝓞 F) : F) ≤ approximation_constant F * Real.exp A) ∧
    ∀ x : 𝓞 F, ∃ c, a ∣ x - tensor_table_evaluate t c ∧ ∀ J, |(c J : ℝ)| ≤ 2 ^ scaled_convolution_partition_identity F * (Real.exp A + 2)
def relative_decomposition_statement : Prop := ∀ (F : Type) [Field F] [NumberField F] (b : Fin (finrank ℚ F) → 𝓞 F) (G : ℝ) (a : 𝓞 F) (A : ℝ),
  1 ≤ G → bounded_dual_basis_condition b G → a ≠ 0 → house (a : F) ≤ Real.exp A → log_three_times_bound_plus_house F + Real.log (2 * G) ≤ A →
  ∃ t : Fin (scaled_convolution_partition_identity F + 1) → 𝓞 F, (∀ i, house ((t i : 𝓞 F) : F) ≤ Real.exp (3 * A)) ∧ ∀ x : 𝓞 F,
    ∃ (c : Fin (finrank ℚ F) → Finset (Fin (scaled_convolution_partition_identity F + 1)) → ℤ) (x₁ : 𝓞 F), a * x = ∑ i, tensor_table_evaluate t (c i) * b i + a * x₁ ∧
      house (x₁ : F) ≤ Real.exp (10 * scaled_convolution_partition_identity F * A) ∧
      ∀ i J, |(c i J : ℝ)| ≤ Real.exp (10 * scaled_convolution_partition_identity F * A) * (1 + house ((a * x : 𝓞 F) : F))
def integer_approximation_from_rational_algebraic_number_theory_minkowski_3 : Prop := ∀ (d N : ℕ) (M : Matrix (Fin d) (Fin N) ℤ) (ε : ℝ), 0 < ε →
  (∀ (ξ : Fin N → ℤ) (y : Fin d → ℝ), (∀ j, |ξ j - ∑ i, y i * M i j| ≤ ε) → ∀ k : Fin N → ℤ, M.mulVec k = 0 → ξ ⬝ᵥ k = 0) →
  ∀ x : Fin N → ℝ, (∀ i, ∑ j, (M i j : ℝ) * x j = 0) → ∃ k : Fin N → ℤ, M.mulVec k = 0 ∧ ∀ j, |x j - k j| ≤ (N : ℝ) ^ 2 / ε
def main_implication_chain_algebraic_number_theory_minkowski_3 : Prop := frame_existence_statement_algebraic_number_theory_minkowski → approximation_to_divisibility → ideal_containment_from_sums → ideal_decomposition_statement → relative_decomposition_statement →
  integer_approximation_from_rational_algebraic_number_theory_minkowski_3 → exists_small_generators_with_height_bound

def kernel_eval_hom {F : Type} [Field F] [NumberField F] {r : ℕ} (s : Fin r → 𝓞 F) : Ideal (MvPolynomial (Fin r) ℤ) :=
  RingHom.ker (aeval s : MvPolynomial (Fin r) ℤ →ₐ[ℤ] 𝓞 F)
def polynomial_evaluation_bounds_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r k k' m : ℕ) (s : Fin r → 𝓞 F) (ℓ B B' : ℝ),
  (∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ) →
  (∀ P, bounded_degree_coeff_condition ℓ k P B → coefficient_height_bound_algebraic_number_theory_minkowski_2 ℓ m (polynomial_evaluation_shift s P) (Real.exp (2 * k * r) * B)) ∧
  (∀ P P', bounded_degree_coeff_condition (r := r) ℓ k P B → bounded_degree_coeff_condition ℓ k' P' B' → bounded_degree_coeff_condition ℓ (k + k') (P * P') (Real.exp (k * r) * (B * B'))) ∧
  ∀ c, mv_poly_weight_bounded ℓ c B → ∃ P, bounded_degree_coeff_condition ℓ 1 P B ∧ aeval s P = tensor_table_evaluate s c
def frame_extension_statement_algebraic_number_theory_minkowski_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r r' : ℕ) (s : Fin r → 𝓞 F) (s' : Fin r' → 𝓞 F)
  (e : Fin r ↪ Fin r') (v : Fin r → ℤ) (Λ ℓ : ℝ), integral_basis_property_algebraic_number_theory_minkowski s Λ → (∀ i, s' (e i) = s i + v i) → 1 ≤ ℓ → ℓ * r' ≤ Λ →
  (∀ i, |(v i : ℝ)| ≤ Real.exp ℓ) → (∀ i, house ((s' i : 𝓞 F) : F) ≤ Real.exp ℓ) → integral_basis_property_algebraic_number_theory_minkowski s' (10 * Λ + 5)
def frame_surjectivity_statement : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F) (ℓ Λ : ℝ), good_frame_structure_algebraic_number_theory_minkowski s ℓ Λ →
  ∀ x : 𝓞 F, ∃ c, tensor_table_evaluate s c = x ∧ mv_poly_weight_bounded ℓ c (8 * finrank ℚ F ^ 2 * house (x : F) + Real.exp (2 * Λ))
def relation_ideal_generation : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F) (ℓ Λ : ℝ),
  good_frame_structure_algebraic_number_theory_minkowski s ℓ Λ → ∃ κ : Fin (4 ^ r) → MvPolynomial (Fin r) ℤ, Ideal.span (Set.range κ) = kernel_eval_hom s ∧
    ∀ j, bounded_degree_coeff_condition ℓ 2 (κ j) (Real.exp (8 * Λ))
def differential_ideal_representation : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F) (ℓ Λ : ℝ) (δ : 𝓞 F),
  good_frame_structure_algebraic_number_theory_minkowski s ℓ Λ → δ ∈ differentIdeal ℤ (𝓞 F) → house (δ : F) ≤ Real.exp Λ →
  ∀ i, ∃ P, polynomial_truncation_agreement 2 (polynomial_evaluation_shift s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))) ∧ bounded_degree_coeff_condition ℓ 4 P (Real.exp (40 * Λ))
def power_of_different_ideal_surjectivity : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F) (δ : 𝓞 F),
  Function.Surjective (tensor_table_evaluate s) → (∀ i, ∃ P, polynomial_truncation_agreement 2 (polynomial_evaluation_shift s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))) →
  ∀ η : MvPolynomial (Fin r) (𝓞 F), ∃ P, polynomial_truncation_agreement m (polynomial_evaluation_shift s P) (C (δ ^ m ^ 3) * η)
def maximal_ideal_finitely_generated_over_Z_algebraic_number_theory_minkowski_3 : Prop := ∀ (r : ℕ) (M : Ideal (MvPolynomial (Fin r) ℤ)) (p : ℕ), M.IsMaximal → p.Prime →
  (p : MvPolynomial (Fin r) ℤ) ∈ M → ∃ g : Fin (r + 1) → MvPolynomial (Fin r) ℤ, Ideal.span (Set.range g) = M
def maximal_ideal_contains_generator_with_annihilator : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F)
  (M : Ideal (MvPolynomial (Fin r) ℤ)), Function.Surjective (tensor_table_evaluate s) → M.IsMaximal → kernel_eval_hom s ≤ M →
  ∃ f : Fin r → MvPolynomial (Fin r) ℤ, (∀ i, f i ∈ kernel_eval_hom s) ∧ ∃ t ∉ M, ∀ P ∈ kernel_eval_hom s, t * P ∈ Ideal.span (Set.range f)
def polynomial_vanishing_implies_ideal_power_membership : Prop := ∀ (F : Type) [Field F] [NumberField F] (r a : ℕ) (s : Fin r → 𝓞 F) (δ : 𝓞 F), δ ≠ 0 →
  Function.Surjective (tensor_table_evaluate s) → (∀ i, ∃ P, polynomial_truncation_agreement 2 (polynomial_evaluation_shift s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))) →
  ∀ P, polynomial_truncation_agreement a (polynomial_evaluation_shift s P) 0 → P ∈ kernel_eval_hom s ^ a
def approximation_step_one_algebraic_number_theory_minkowski : Prop := ∀ (F : Type) [Field F] [NumberField F] (r a : ℕ) (s : Fin r → 𝓞 F) (ℓ Λ B : ℝ), good_frame_structure_algebraic_number_theory_minkowski s ℓ Λ →
  1 ≤ B → ∀ P, polynomial_truncation_agreement a (polynomial_evaluation_shift s P) 0 → coefficient_height_bound_algebraic_number_theory_minkowski_2 ℓ (a + 1) (polynomial_evaluation_shift s P) B →
    ∃ P', polynomial_truncation_agreement (a + 1) (polynomial_evaluation_shift s P') (polynomial_evaluation_shift s P) ∧ bounded_degree_coeff_condition ℓ (4 * a + 1) P' (Real.exp (70 * (a + 1) ^ 2 * Λ) * B)
def approximation_step_two : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F) (ℓ Λ B : ℝ), good_frame_structure_algebraic_number_theory_minkowski s ℓ Λ →
  0 ≤ B → ∀ η, coefficient_height_bound_algebraic_number_theory_minkowski_2 ℓ m η B → ∃ P, coefficient_height_bound_algebraic_number_theory_minkowski_2 ℓ m (η - polynomial_evaluation_shift s P) (Real.exp (10 * m * Λ)) ∧
    bounded_degree_coeff_condition ℓ (3 * m) P (Real.exp (30 * m ^ 3 * (r + scaled_convolution_partition_identity F)) * B + Real.exp (3 * m * Λ))
def approximation_step_three : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F) (ℓ Λ B : ℝ), good_frame_structure_algebraic_number_theory_minkowski s ℓ Λ →
  0 ≤ B → ∀ P, coefficient_height_bound_algebraic_number_theory_minkowski_2 ℓ m (polynomial_evaluation_shift s P) B → ∃ P', polynomial_truncation_agreement m (polynomial_evaluation_shift s P') (polynomial_evaluation_shift s P) ∧
    bounded_degree_coeff_condition ℓ (4 * m) P' (Real.exp (30 * m ^ 3 * (r + scaled_convolution_partition_identity F)) * B + Real.exp (200 * m ^ 3 * Λ))
def auxiliary_element_construction_algebraic_number_theory_minkowski : Prop := ∀ (F : Type) [Field F] [NumberField F] (δ : 𝓞 F), δ ≠ 0 → ∃ θ : 𝓞 F,
  house (θ : F) ≤ approximation_constant F * house (δ : F) ^ 2 ∧ ∀ (r : ℕ) (s : Fin r → 𝓞 F) (i₁ : Fin r) (v : ℤ), s i₁ = θ + v →
    Function.Surjective (tensor_table_evaluate s) → (∀ i, ∃ P, polynomial_truncation_agreement 2 (polynomial_evaluation_shift s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))) →
    ∀ i, ∃ (a : 𝓞 F) (P : MvPolynomial (Fin r) ℤ), polynomial_truncation_agreement 2 (polynomial_evaluation_shift s P) (X i - C a * X i₁)

end bounded_height_framework.algebraic_number_theory_minkowski
