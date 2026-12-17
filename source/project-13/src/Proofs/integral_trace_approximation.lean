import Proofs.bounded_generators_reduction

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField Module MvPolynomial

section Defs
variable {F : Type} [Field F] [NumberField F]
def integral_trace_condition_algebraic_number_theory_minkowski_3 {ι : Type} (b : ι → 𝓞 F) (g : F) : Prop :=
  ∀ i, ∃ m : ℤ, Algebra.trace ℚ F (g * (b i : F)) = m
def approximation_by_integral_element_algebraic_number_theory_minkowski_2 {ι : Type} (b : ι → 𝓞 F) (x : F) (ε : ℝ) : Prop := ∃ g, integral_trace_condition_algebraic_number_theory_minkowski_3 b g ∧ house (x - g) ≤ ε
def bounded_dual_frame (b : Fin (finrank ℚ F) → 𝓞 F) (G : ℝ) : Prop :=
  (∀ i, house ((b i : 𝓞 F) : F) ≤ 2 * G) ∧
  ∃ b' : Fin (finrank ℚ F) → F, (∀ i j, Algebra.trace ℚ F (b' i * (b j : F)) = if i =
      j then 1 else 0) ∧
    ∀ i, house (b' i) * G ≤ 4
def approximation_with_ideal_bound (g : F) (R ε D : ℝ) : Prop := ∃ (y : F) (I : Ideal (𝓞 F)), I ≠ ⊥ ∧
  (∀ s : 𝓞 F, s ∈ I ↔ integral_trace_condition_algebraic_number_theory_minkowski_3 (id : 𝓞 F → 𝓞 F) ((s : F) * y)) ∧
  Real.log (Ideal.absNorm I) + ∑ w : InfinitePlace F, w.mult * Real.posLog (R * w (g - y) / ε) ≤
      finrank ℚ F * D
def polynomial_evaluation_shift {r : ℕ} (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) : MvPolynomial (Fin r) (𝓞 F) :=
  aeval (fun i => C (s i) + X i) P
def mv_poly_agree_up_to_degree {R : Type} [CommRing R] {r : ℕ} (m : ℕ) (η η' : MvPolynomial (Fin r) R) : Prop :=
  ∀ μ : Fin r →₀ ℕ, μ.degree < m → η.coeff μ = η'.coeff μ
def coefficient_height_bound_algebraic_number_theory_minkowski_2 {r : ℕ} (ℓ : ℝ) (m : ℕ) (η : MvPolynomial (Fin r) (𝓞 F)) (B : ℝ) : Prop :=
  ∀ μ : Fin r →₀ ℕ, μ.degree < m → house ((η.coeff μ : 𝓞 F) : F) * Real.exp (ℓ * μ.degree) ≤ B
def bounded_degree_coeff_condition {r : ℕ} (ℓ : ℝ) (k : ℕ) (P : MvPolynomial (Fin r) ℤ) (B : ℝ) : Prop :=
  (∀ i, P.degreeOf i ≤ k) ∧ ∀ μ : Fin r →₀ ℕ, |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) ≤ B
structure frame_structure_algebraic_number_theory_minkowski {r : ℕ} (s : Fin r → 𝓞 F) (ℓ Λ : ℝ) : Prop where
  jacobian_like_matrix : bounded_lift_and_approximation s Λ
  house_bounded_by_infinite_places_place_valuation_product_bounds : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ
  size : 0 ≤ ℓ ∧ ℓ * r ≤ Λ ∧ log_three_times_bound_plus_house F + Real.log (house_bound_algebraic_number_theory_minkowski F) + r ≤ Λ
  frame : ∃ (c : Fin (finrank ℚ F) → Finset (Fin r) → ℤ) (G : ℝ), 0 < G ∧
      bounded_dual_frame (fun i => tensor_table_evaluate s (c i)) G ∧
    ∀ i, mv_poly_weight_bounded ℓ (c i) (2 * G)
end Defs

def existence_of_bounded_frame : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ),
    8 * bit_decode F * finrank ℚ F * approximation_constant F ≤ g →
  ∃ (s : Fin (bit_decode F + 1) → 𝓞 F) (c : Fin (finrank ℚ F) → Finset (Fin (bit_decode F + 1)) → ℤ),
    (∀ i, house ((s i : 𝓞 F) : F) ≤ 2 * g ∧ ∀ w : InfinitePlace F, (g : ℝ) / 2 ≤ w (s i)) ∧
    bounded_dual_frame (fun i => tensor_table_evaluate s (c i)) ((2 * g) ^ bit_decode F * g) ∧
    ∀ i, mv_poly_weight_bounded (Real.log (2 * g)) (c i) (2 * ((2 * g) ^ bit_decode F * g))
def approximation_via_frame : Prop := ∀ (F : Type) [Field F] [NumberField F] (b : Fin (finrank ℚ F) → 𝓞 F)
    (G D ε : ℝ), 1 ≤ G →
  bounded_dual_frame b G → 2 * Real.log (2 * finrank ℚ F * G) + 2 * log_three_times_bound_plus_house F + 5 ≤ D → 0 < ε → ε ≤
      Real.exp (-9 * D) →
  ∃ s : 𝓞 F, house (s : F) ≤ Real.exp (7 * D) ∧
    ∀ g, integral_trace_condition_algebraic_number_theory_minkowski_3 b g → approximation_by_integral_element_algebraic_number_theory_minkowski_2 b ((s : F) * g) ε → approximation_with_ideal_bound g (Real.exp (7 * D)) ε D
def annihilator_existence : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Set F) (D ε : ℝ),
    2 * log_three_times_bound_plus_house F + 5 ≤ D →
  0 < ε → ε ≤ 1 → (∀ t : Finset F, (t : Set F) ⊆ S → (t.card : ℝ) ≤ 5 * finrank ℚ F * D + 1 →
    approximation_with_ideal_bound (∑ g ∈ t, g) (Real.exp (7 * D)) ε D) →
  ∃ a : 𝓞 F, a ≠ 0 ∧ house (a : F) ≤ Real.exp (4 * D) ∧ ∀ g ∈ S,
      approximation_by_integral_element_algebraic_number_theory_minkowski_2 (id : 𝓞 F → 𝓞 F) ((a : F) * g) ε
def lattice_reduction_property_algebraic_number_theory_minkowski : Prop := ∀ (F : Type) [Field F] [NumberField F] (a : 𝓞 F) (A : ℝ), a ≠ 0 →
    house (a : F) ≤ Real.exp A →
  ∃ t : Fin (3 * bit_decode F) → 𝓞 F, (∀ i, house ((t i : 𝓞 F) : F) ≤ approximation_constant F * Real.exp A) ∧
    ∀ x : 𝓞 F, ∃ c, a ∣ x - tensor_table_evaluate t c ∧ ∀ J, |(c J : ℝ)| ≤ 2 ^ bit_decode F * (Real.exp A + 2)
def frame_based_representation : Prop := ∀ (F : Type) [Field F] [NumberField F] (b : Fin (finrank ℚ F) → 𝓞 F)
    (G : ℝ) (a : 𝓞 F) (A : ℝ),
  1 ≤ G → bounded_dual_frame b G → a ≠ 0 → house (a : F) ≤ Real.exp A →
      log_three_times_bound_plus_house F + Real.log (2 * G) ≤ A →
  ∃ t : Fin (bit_decode F + 1) → 𝓞 F, (∀ i, house ((t i : 𝓞 F) : F) ≤ Real.exp (3 * A)) ∧ ∀ x : 𝓞 F,
    ∃ (c : Fin (finrank ℚ F) → Finset (Fin (bit_decode F + 1)) → ℤ) (x₁ : 𝓞 F), a * x = ∑ i,
        tensor_table_evaluate t (c i) * b i + a * x₁ ∧
      house (x₁ : F) ≤ Real.exp (10 * bit_decode F * A) ∧
      ∀ i J, |(c i J : ℝ)| ≤ Real.exp (10 * bit_decode F * A) * (1 + house ((a * x : 𝓞 F) : F))
def integer_approximation_for_kernels : Prop := ∀ (d N : ℕ) (M : Matrix (Fin d) (Fin N) ℤ) (ε : ℝ), 0 < ε →
  (∀ (ξ : Fin N → ℤ) (y : Fin d → ℝ), (∀ j, |ξ j - ∑ i, y i * M i j| ≤ ε) → ∀ k : Fin N → ℤ,
      M.mulVec k = 0 → ξ ⬝ᵥ k = 0) →
  ∀ x : Fin N → ℝ, (∀ i, ∑ j, (M i j : ℝ) * x j = 0) → ∃ k : Fin N → ℤ, M.mulVec k = 0 ∧
      ∀ j, |x j - k j| ≤ (N : ℝ) ^ 2 / ε
def main_implication_chain_algebraic_number_theory_minkowski_7 : Prop := existence_of_bounded_frame → approximation_via_frame → annihilator_existence → lattice_reduction_property_algebraic_number_theory_minkowski →
    frame_based_representation →
  integer_approximation_for_kernels → existence_bounded_generators

def kernel_eval_map {F : Type} [Field F] [NumberField F] {r : ℕ} (s : Fin r → 𝓞 F) :
    Ideal (MvPolynomial (Fin r) ℤ) :=
  RingHom.ker (aeval s : MvPolynomial (Fin r) ℤ →ₐ[ℤ] 𝓞 F)
def height_bound_closure_axiom : Prop := ∀ (F : Type) [Field F] [NumberField F] (r k k' m : ℕ) (s : Fin r → 𝓞 F)
    (ℓ B B' : ℝ),
  (∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ) →
  (∀ P, bounded_degree_coeff_condition ℓ k P B → coefficient_height_bound_algebraic_number_theory_minkowski_2 ℓ m (polynomial_evaluation_shift s P) (Real.exp (2 * k * r) * B)) ∧
  (∀ P P', bounded_degree_coeff_condition (r := r) ℓ k P B → bounded_degree_coeff_condition ℓ k' P' B' →
      bounded_degree_coeff_condition ℓ (k + k') (P * P') (Real.exp (k * r) * (B * B'))) ∧
  ∀ c, mv_poly_weight_bounded ℓ c B → ∃ P, bounded_degree_coeff_condition ℓ 1 P B ∧ aeval s P = tensor_table_evaluate s c
def height_bound_embedding_shift : Prop := ∀ (F : Type) [Field F] [NumberField F] (r r' : ℕ) (s : Fin r → 𝓞 F)
    (s' : Fin r' → 𝓞 F)
  (e : Fin r ↪ Fin r') (v : Fin r → ℤ) (Λ ℓ : ℝ), bounded_lift_and_approximation s Λ → (∀ i, s' (e i) = s i + v i) →
      1 ≤ ℓ → ℓ * r' ≤ Λ →
  (∀ i, |(v i : ℝ)| ≤ Real.exp ℓ) → (∀ i, house ((s' i : 𝓞 F) : F) ≤ Real.exp ℓ) →
      bounded_lift_and_approximation s' (10 * Λ + 5)
def element_preimage_height_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F) (ℓ Λ : ℝ),
    frame_structure_algebraic_number_theory_minkowski s ℓ Λ →
  ∀ x : 𝓞 F, ∃ c, tensor_table_evaluate s c = x ∧ mv_poly_weight_bounded ℓ c
      (8 * finrank ℚ F ^ 2 * house (x : F) + Real.exp (2 * Λ))
def kernel_finitely_generated_bounded : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F)
    (ℓ Λ : ℝ),
  frame_structure_algebraic_number_theory_minkowski s ℓ Λ → ∃ κ : Fin (4 ^ r) → MvPolynomial (Fin r) ℤ, Ideal.span (Set.range κ) =
      kernel_eval_map s ∧
    ∀ j, bounded_degree_coeff_condition ℓ 2 (κ j) (Real.exp (8 * Λ))
def different_ideal_generator_height : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F)
    (ℓ Λ : ℝ) (δ : 𝓞 F),
  frame_structure_algebraic_number_theory_minkowski s ℓ Λ → δ ∈ differentIdeal ℤ (𝓞 F) → house (δ : F) ≤ Real.exp Λ →
  ∀ i, ∃ P, mv_poly_agree_up_to_degree 2 (polynomial_evaluation_shift s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))) ∧
      bounded_degree_coeff_condition ℓ 4 P (Real.exp (40 * Λ))
def surjective_mul_power_cleared : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F)
    (δ : 𝓞 F),
  Function.Surjective (tensor_table_evaluate s) → (∀ i, ∃ P,
      mv_poly_agree_up_to_degree 2 (polynomial_evaluation_shift s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))) →
  ∀ η : MvPolynomial (Fin r) (𝓞 F), ∃ P, mv_poly_agree_up_to_degree m (polynomial_evaluation_shift s P) (C (δ ^ m ^ 3) * η)
def maximal_ideal_finitely_generated_algebraic_number_theory_minkowski : Prop := ∀ (r : ℕ) (M : Ideal (MvPolynomial (Fin r) ℤ)) (p : ℕ),
    M.IsMaximal → p.Prime →
  (p : MvPolynomial (Fin r) ℤ) ∈ M → ∃ g : Fin (r + 1) → MvPolynomial (Fin r) ℤ,
      Ideal.span (Set.range g) = M
def kernel_in_maximal_localization : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F)
  (M : Ideal (MvPolynomial (Fin r) ℤ)), Function.Surjective (tensor_table_evaluate s) → M.IsMaximal →
      kernel_eval_map s ≤ M →
  ∃ f : Fin r → MvPolynomial (Fin r) ℤ, (∀ i, f i ∈ kernel_eval_map s) ∧ ∃ t ∉ M, ∀ P ∈ kernel_eval_map s,
      t * P ∈ Ideal.span (Set.range f)
def vanishing_implies_power_membership : Prop := ∀ (F : Type) [Field F] [NumberField F] (r a : ℕ) (s : Fin r → 𝓞 F)
    (δ : 𝓞 F), δ ≠ 0 →
  Function.Surjective (tensor_table_evaluate s) → (∀ i, ∃ P,
      mv_poly_agree_up_to_degree 2 (polynomial_evaluation_shift s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))) →
  ∀ P, mv_poly_agree_up_to_degree a (polynomial_evaluation_shift s P) 0 → P ∈ kernel_eval_map s ^ a
def vanishing_lift_height_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (r a : ℕ) (s : Fin r → 𝓞 F)
    (ℓ Λ B : ℝ), frame_structure_algebraic_number_theory_minkowski s ℓ Λ →
  1 ≤ B → ∀ P, mv_poly_agree_up_to_degree a (polynomial_evaluation_shift s P) 0 → coefficient_height_bound_algebraic_number_theory_minkowski_2 ℓ (a + 1) (polynomial_evaluation_shift s P) B →
    ∃ P', mv_poly_agree_up_to_degree (a + 1) (polynomial_evaluation_shift s P') (polynomial_evaluation_shift s P) ∧
        bounded_degree_coeff_condition ℓ (4 * a + 1) P' (Real.exp (70 * (a + 1) ^ 2 * Λ) * B)
def approximation_by_kernel_element_algebraic_number_theory_minkowski : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F)
    (ℓ Λ B : ℝ), frame_structure_algebraic_number_theory_minkowski s ℓ Λ →
  0 ≤ B → ∀ η, coefficient_height_bound_algebraic_number_theory_minkowski_2 ℓ m η B → ∃ P, coefficient_height_bound_algebraic_number_theory_minkowski_2 ℓ m (η - polynomial_evaluation_shift s P) (Real.exp (10 * m * Λ)) ∧
    bounded_degree_coeff_condition ℓ (3 * m) P (Real.exp (30 * m ^ 3 * (r + bit_decode F)) * B + Real.exp (3 * m * Λ))
def height_bounded_kernel_preimage_lift : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F)
    (ℓ Λ B : ℝ), frame_structure_algebraic_number_theory_minkowski s ℓ Λ →
  0 ≤ B → ∀ P, coefficient_height_bound_algebraic_number_theory_minkowski_2 ℓ m (polynomial_evaluation_shift s P) B → ∃ P', mv_poly_agree_up_to_degree m (polynomial_evaluation_shift s P') (polynomial_evaluation_shift s P) ∧
    bounded_degree_coeff_condition ℓ (4 * m) P' (Real.exp (30 * m ^ 3 * (r + bit_decode F)) * B + Real.exp (200 * m ^ 3 * Λ))
def auxiliary_element_for_variable_reduction : Prop := ∀ (F : Type) [Field F] [NumberField F] (δ : 𝓞 F), δ ≠ 0 →
    ∃ θ : 𝓞 F,
  house (θ : F) ≤ approximation_constant F * house (δ : F) ^ 2 ∧
      ∀ (r : ℕ) (s : Fin r → 𝓞 F) (i₁ : Fin r) (v : ℤ), s i₁ = θ + v →
    Function.Surjective (tensor_table_evaluate s) → (∀ i, ∃ P,
        mv_poly_agree_up_to_degree 2 (polynomial_evaluation_shift s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))) →
    ∀ i, ∃ (a : 𝓞 F) (P : MvPolynomial (Fin r) ℤ), mv_poly_agree_up_to_degree 2 (polynomial_evaluation_shift s P) (X i - C a * X i₁)

end bounded_height_framework.algebraic_number_theory_minkowski

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField Module MvPolynomial

def finsupp_bounded_degree_finite_set (r m : ℕ) : Finset (Fin r →₀ ℕ) :=
  (Finset.Ico 1 m).biUnion fun k => Finset.finsuppAntidiag Finset.univ k
def low (R : Type) [CommRing R] (r m : ℕ) : Ideal (MvPolynomial (Fin r) R) :=
  Ideal.span (Set.range X) ^ m
def house_degree_weighted_sum {F : Type} [Field F] [NumberField F] {r : ℕ} (ℓ : ℝ) (η : MvPolynomial (Fin r) F) : ℝ :=
  ∑ μ ∈ η.support, house (η.coeff μ) * Real.exp (ℓ * μ.degree)
def lex_order_strict {r : ℕ} (i₁ i₂ : Fin r) (ν μ : Fin r →₀ ℕ) : Prop :=
  μ.degree - μ i₁ < ν.degree - ν i₁ ∨ (ν.degree - ν i₁ = μ.degree - μ i₁ ∧ μ i₂ < ν i₂)
def lex_order_weak {r : ℕ} (i₁ i₂ : Fin r) (ν μ : Fin r →₀ ℕ) : Prop :=
  lex_order_strict i₁ i₂ ν μ ∨ (ν.degree - ν i₁ = μ.degree - μ i₁ ∧ ν i₂ = μ i₂ ∧ ν i₁ < μ i₁)
def coordinate_change_map {R : Type} [CommRing R] {r : ℕ} (i₁ : Fin r) (a : Fin r → R)
    (h : Fin r → MvPolynomial (Fin r) R) (i : Fin r) :
    MvPolynomial (Fin r) R := aeval (fun j => X j - C (a j) * X i₁) (X i + h i)
def inverse_pair_mod_low_degree {R : Type} [CommRing R] {r : ℕ} (m : ℕ)
    (Φ G : Fin r → MvPolynomial (Fin r) R) : Prop :=
  (∀ i, constantCoeff (Φ i) = 0 ∧ constantCoeff (G i) = 0) ∧
    ∀ η : MvPolynomial (Fin r) R, mv_poly_agree_up_to_degree m (aeval Φ (aeval G η)) η ∧ mv_poly_agree_up_to_degree m (aeval G (aeval Φ η)) η

section Data
variable {F : Type} [Field F] [NumberField F] {r : ℕ}
structure auxiliary_data_structure_algebraic_number_theory_minkowski (s : Fin r → 𝓞 F) (m : ℕ) (i₁ i₂ : Fin r) (β A : ℝ) where
  a : Fin r → 𝓞 F
  h : Fin r → MvPolynomial (Fin r) (𝓞 F)
  first : a i₁ = 0 ∧ h i₁ = 0
  a_prime_bound : ∀ i, i ≠ i₂ → house ((a i : 𝓞 F) : F) ≤ Real.exp β
  place_bound_exp_a : ∀ w : InfinitePlace F, Real.exp A ≤ w (a i₂) ∧ w (a i₂) ≤ 3 * Real.exp A
  truncation_degree_bound : ∀ i, mv_poly_agree_up_to_degree 2 (h i) 0 ∧ (h i).totalDegree < m
  h_le : ∀ i μ, house (((h i).coeff μ : 𝓞 F) : F) ≤ Real.exp β
  rel : ∀ i, i ≠ i₁ → ∃ P, mv_poly_agree_up_to_degree m (polynomial_evaluation_shift s P) (coordinate_change_map i₁ a h i)
def auxiliary_data_structure_algebraic_number_theory_minkowski.truncation_submodule {s : Fin r → 𝓞 F} {m : ℕ} {i₁ i₂ : Fin r} {β A : ℝ}
    (N : auxiliary_data_structure_algebraic_number_theory_minkowski s m i₁ i₂ β A) (i : Fin r) :
    MvPolynomial (Fin r) F := map (algebraMap (𝓞 F) F) (coordinate_change_map i₁ N.a N.h i)
def local_constraint_prop {R : Type} [CommRing R] (m : ℕ) (i₁ i₂ : Fin r)
    (G Γ : Fin r → MvPolynomial (Fin r) R) : Prop :=
  Γ i₁ - G i₁ ∈ Ideal.span (G '' {i₁}ᶜ) ⊔ low R r m ∧
      Γ i₂ - G i₂ ∈ Ideal.span (G '' {i₁}ᶜ) ^ 2 ⊔ low R r m ∧
    ∀ i, i ≠ i₁ → Γ i - G i ∈ Ideal.span (G '' {i₁}ᶜ) ^ 2 ⊔ Ideal.span {G i₂} ⊔ low R r m
structure filtration_data_algebraic_number_theory_minkowski (s : Fin r → 𝓞 F) (m k : ℕ) (ℓ H E : ℝ) where
  Φ : Fin r → MvPolynomial (Fin r) (𝓞 F)
  inv : ∃ G, inverse_pair_mod_low_degree m Φ G
  rank : (Fin r →₀ ℕ) → ℕ
  rank_inj : Set.InjOn rank (finsupp_bounded_degree_finite_set r m)
  step : (Fin r →₀ ℕ) → 𝓞 F
  frame_rank_distinctness : ∀ μ, step μ ≠ 0 ∧ house ((step μ : 𝓞 F) : F) ≤ Real.exp H
  wt : (Fin r →₀ ℕ) → ℝ
  wt_le_card_weight_encoding_bounds : ∀ μ ∈ finsupp_bounded_degree_finite_set r m, |wt μ| ≤ H
  shift : ∀ μ ∈ finsupp_bounded_degree_finite_set r m, ∀ N : ℤ, ∃ P, P ∈ kernel_eval_map s ∧ (aeval Φ (polynomial_evaluation_shift s P)).coeff μ =
      N * step μ ∧
    (∀ ν ∈ finsupp_bounded_degree_finite_set r m, rank μ < rank ν → (aeval Φ (polynomial_evaluation_shift s P)).coeff ν = 0) ∧
    bounded_degree_coeff_condition ℓ k P (|(N : ℝ)| * Real.exp (wt μ) + Real.exp H)
  total : ∑ μ ∈ finsupp_bounded_degree_finite_set r m, ((m : ℝ) - μ.degree) * (wt μ - ℓ * μ.degree) ≤ E
end Data

def existence_of_filtration_statement : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F)
    (i₁ i₂ : Fin r) (γ : 𝓞 F)
  (β A : ℝ), 2 ≤ m → i₁ ≠ i₂ → γ ≠ 0 → (∀ η : MvPolynomial (Fin r) (𝓞 F), ∃ P,
      mv_poly_agree_up_to_degree m (polynomial_evaluation_shift s P) (C γ * η)) →
  (∀ i, ∃ (a : 𝓞 F) (P : MvPolynomial (Fin r) ℤ), mv_poly_agree_up_to_degree 2 (polynomial_evaluation_shift s P) (X i - C a * X i₁)) →
  approximation_constant F * house (γ : F) ≤ Real.exp β → β ≤ A → Nonempty (auxiliary_data_structure_algebraic_number_theory_minkowski s m i₁ i₂ β A)
def inverse_pair_existence_statement : Prop := ∀ (R : Type) [CommRing R] (r m : ℕ) (i₁ : Fin r) (a : Fin r → R)
  (h : Fin r → MvPolynomial (Fin r) R), a i₁ = 0 → (∀ i, mv_poly_agree_up_to_degree 2 (h i) 0) → ∃ Φ,
      inverse_pair_mod_low_degree m Φ (coordinate_change_map i₁ a h)
def perturbation_existence_statement : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F)
    (i₁ i₂ : Fin r) (ℓ β A : ℝ)
  (N : auxiliary_data_structure_algebraic_number_theory_minkowski s m i₁ i₂ β A), i₁ ≠ i₂ → 0 ≤ ℓ → 0 ≤ β → ℓ + 3 * β + 3 * m * (r + 3) ≤ A →
  ∃ x : Fin r → MvPolynomial (Fin r) F, (∀ i, house_degree_weighted_sum ℓ (x i) ≤ 2 * Real.exp (ℓ - A) ∧
      constantCoeff (x i) = 0 ∧
      X i - C ((N.a i : 𝓞 F) : F) * X i₁ - x i ∈ Ideal.span (N.truncation_submodule '' {i₁}ᶜ) ⊔ low F r m) ∧
    C ((N.a i₂ : 𝓞 F) : F) * x i₁ + x i₂ = X i₂ ∧
    ∀ i, i ≠ i₁ → x i + aeval x (map (algebraMap (𝓞 F) F) (N.h i)) ∈ low F r m
def triangular_modification_existence_statement : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ)
    (s : Fin r → 𝓞 F) (i₁ i₂ : Fin r)
  (ℓ β A : ℝ) (N : auxiliary_data_structure_algebraic_number_theory_minkowski s m i₁ i₂ β A), i₁ ≠ i₂ → 0 ≤ ℓ → 0 ≤ β →
      ℓ + 3 * β + 3 * m * (r + 3) ≤ A →
  ∃ Γ, local_constraint_prop m i₁ i₂ N.truncation_submodule Γ ∧ house_degree_weighted_sum ℓ (Γ i₁) ≤ 8 * Real.exp (ℓ - A) ∧ house_degree_weighted_sum ℓ (Γ i₂) ≤
      8 * Real.exp (ℓ + A) ∧
    ∀ i, i ≠ i₂ → house_degree_weighted_sum ℓ (Γ i) ≤ 8 * Real.exp ℓ
def duality_coefficient_formula : Prop := ∀ (R : Type) [CommRing R] (r m : ℕ) (i₁ i₂ : Fin r)
    (Φ G Γ : Fin r → MvPolynomial (Fin r) R),
  i₁ ≠ i₂ → inverse_pair_mod_low_degree m Φ G → local_constraint_prop m i₁ i₂ G Γ → ∀ μ ν : Fin r →₀ ℕ, ν.degree < m →
      ¬ lex_order_strict i₁ i₂ ν μ →
    (aeval Φ (∏ i, Γ i ^ μ i)).coeff ν = if ν = μ then 1 else 0
def shift_existence_statement : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F)
    (i₁ i₂ : Fin r) (ℓ β A : ℝ)
  (N : auxiliary_data_structure_algebraic_number_theory_minkowski s m i₁ i₂ β A) (Φ : Fin r → MvPolynomial (Fin r) (𝓞 F)) (γ : 𝓞 F), i₁ ≠ i₂ → 0 ≤
      ℓ → 0 ≤ β →
  ℓ + 3 * β + 3 * m * (r + 3) ≤ A → inverse_pair_mod_low_degree m Φ (coordinate_change_map i₁ N.a N.h) → γ ≠ 0 →
  (∀ η : MvPolynomial (Fin r) (𝓞 F), ∃ P, mv_poly_agree_up_to_degree m (polynomial_evaluation_shift s P) (C γ * η)) →
      approximation_constant F * house (γ : F) ≤ Real.exp β →
  ∀ μ ∈ finsupp_bounded_degree_finite_set r m, ∀ M : ℤ, ∃ P, P ∈ kernel_eval_map s ∧
    (aeval Φ (polynomial_evaluation_shift s P)).coeff μ = M * (if μ.degree = μ i₁ then γ else 1) ∧
    (∀ ν ∈ finsupp_bounded_degree_finite_set r m, ν ≠ μ → ¬ lex_order_weak i₁ i₂ ν μ → (aeval Φ (polynomial_evaluation_shift s P)).coeff ν = 0) ∧
    coefficient_height_bound_algebraic_number_theory_minkowski_2 ℓ m (polynomial_evaluation_shift s P) (|(M : ℝ)| * ((if μ.degree = μ i₁ then house (γ : F) else 1) * 8 ^ m *
      Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A)) + Real.exp (6 * m ^ 2 * A))
def combinatorial_ordering_statement : Prop := ∀ (r m : ℕ) (i₁ i₂ : Fin r),
    (∃ rank : (Fin r →₀ ℕ) → ℕ, Set.InjOn rank (finsupp_bounded_degree_finite_set r m) ∧
    ∀ μ ∈ finsupp_bounded_degree_finite_set r m, ∀ ν ∈ finsupp_bounded_degree_finite_set r m, lex_order_weak i₁ i₂ ν μ → rank ν < rank μ) ∧
  ∑ μ ∈ finsupp_bounded_degree_finite_set r m, ((m : ℝ) - μ.degree) * ((μ i₁ : ℝ) - μ i₂) = 0 ∧ (finsupp_bounded_degree_finite_set r m).card ≤ (r + 1) ^ m ∧
  ((finsupp_bounded_degree_finite_set r m).filter fun μ => μ.degree = μ i₁).card ≤ m
def filtration_construction_statement : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F)
    (i₁ i₂ : Fin r) (ℓ Λ : ℝ)
  (δ : 𝓞 F), frame_structure_algebraic_number_theory_minkowski s ℓ Λ → i₁ ≠ i₂ → δ ≠ 0 → house (δ : F) ≤ Real.exp (log_three_times_bound_plus_house F) →
  (∀ i, ∃ P, mv_poly_agree_up_to_degree 2 (polynomial_evaluation_shift s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))) →
  (∀ i, ∃ (a : 𝓞 F) (P : MvPolynomial (Fin r) ℤ), mv_poly_agree_up_to_degree 2 (polynomial_evaluation_shift s P) (X i - C a * X i₁)) →
  Nonempty (filtration_data_algebraic_number_theory_minkowski s m (4 * m) ℓ (500 * (m + 1) ^ 5 * (Λ + bit_decode F))
    (m ^ 5 * log_three_times_bound_plus_house F + 40 * m ^ 4 * (r + bit_decode F) * (r + 1) ^ m))
def filtration_amplification_statement : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m k k' : ℕ) (s : Fin r → 𝓞 F)
    (ℓ H E : ℝ), m ≤ k → k' ≤ k →
  0 ≤ ℓ → ℓ * m ≤ H → Nonempty (filtration_data_algebraic_number_theory_minkowski s m k' ℓ H E) →
  Nonempty (reduction_data_structure_algebraic_number_theory_minkowski (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) m ℓ H E)
def initial_setup_statement : Prop := ∀ (F : Type) [Field F] [NumberField F] (K : ℕ) (θ : 𝓞 F),
  house (θ : F) ≤ Real.exp (3 * log_three_times_bound_plus_house F) →
      ∃ (r : ℕ) (s : Fin r → 𝓞 F) (i₁ i₂ : Fin r) (v : ℤ) (ℓ : ℝ),
    r ≤ 9 * bit_decode F ∧ i₁ ≠ i₂ ∧ s i₁ = θ + v ∧ (∀ i (u : ℤ), |u| ≤ K → s i ≠ u) ∧
    frame_structure_algebraic_number_theory_minkowski s ℓ (2 * 10 ^ 6 * bit_decode F ^ 2 * (log_three_times_bound_plus_house F + Real.log (K + 1)))

def main_implication_chain_algebraic_number_theory_minkowski_8 : Prop := existence_bounded_generators → existence_of_bounded_frame → height_bound_embedding_shift →
    initial_setup_statement
def secondary_implication_chain_algebraic_number_theory_minkowski_2 : Prop := height_bound_closure_axiom → element_preimage_height_bound → kernel_finitely_generated_bounded
def poly_bounds_and_frame_surj_impl_diff_ideal_rep : Prop := height_bound_closure_axiom → element_preimage_height_bound → different_ideal_generator_height
def max_ideal_finitely_gen_impl_annihilator_exists : Prop := maximal_ideal_finitely_generated_algebraic_number_theory_minkowski → kernel_in_maximal_localization
def annihilator_implies_ideal_power_membership : Prop := kernel_in_maximal_localization → vanishing_implies_power_membership
def prop_chain_1_implication : Prop := height_bound_closure_axiom → element_preimage_height_bound → kernel_finitely_generated_bounded → different_ideal_generator_height →
    vanishing_implies_power_membership → vanishing_lift_height_bound
def prop_implication_e_algebraic_number_theory_minkowski : Prop := height_bound_closure_axiom → approximation_by_kernel_element_algebraic_number_theory_minkowski
def prop_implication_f_algebraic_number_theory_minkowski : Prop := height_bound_closure_axiom → vanishing_lift_height_bound → approximation_by_kernel_element_algebraic_number_theory_minkowski → height_bounded_kernel_preimage_lift
def prop_implication_g_algebraic_number_theory_minkowski : Prop := perturbation_existence_statement → triangular_modification_existence_statement
def prop_implication_h_algebraic_number_theory_minkowski : Prop := triangular_modification_existence_statement → duality_coefficient_formula → shift_existence_statement
def prop_chain_2_implication : Prop := surjective_mul_power_cleared → height_bounded_kernel_preimage_lift → existence_of_filtration_statement → inverse_pair_existence_statement →
    shift_existence_statement → combinatorial_ordering_statement →
  filtration_construction_statement
def prop_chain_3_implication : Prop := initial_setup_statement → element_preimage_height_bound → different_ideal_generator_height →
    auxiliary_element_for_variable_reduction → filtration_construction_statement →
  filtration_amplification_statement → main_existence_statement_algebraic_number_theory_minkowski_2

end bounded_height_framework.algebraic_number_theory_minkowski

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField Module

def house_bound_from_integral_trace_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F),
  integral_trace_condition_algebraic_number_theory_minkowski_3 (id : 𝓞 F → 𝓞 F) x → x ≠ 0 → Real.exp (-normalized_log_discriminant_algebraic_number_theory_minkowski F) ≤ house x

def approximation_by_ideal : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : F) (R ε : ℝ),
  0 ≤ R → 0 ≤ ε → 4 * R * ε < Real.exp (-normalized_log_discriminant_algebraic_number_theory_minkowski F) →
  ∃ (y : F) (I : Ideal (𝓞 F)), I ≠ ⊥ ∧
    (∀ s : 𝓞 F, s ∈ I ↔ integral_trace_condition_algebraic_number_theory_minkowski_3 (id : 𝓞 F → 𝓞 F) ((s : F) * y)) ∧
    ∀ s : 𝓞 F, house (s : F) ≤ R →
      (∃ η, integral_trace_condition_algebraic_number_theory_minkowski_3 (id : 𝓞 F → 𝓞 F) η ∧ house ((s : F) * g - η) ≤ ε) →
      s ∈ I ∧ house ((s : F) * (g - y)) ≤ ε

def house_bound_implies_ideal_approximation_algebraic_number_theory_minkowski_3 : Prop := house_bound_from_integral_trace_condition → approximation_by_ideal

def cardinality_lower_bound_algebraic_number_theory_minkowski : Prop := ∀ (F : Type) [Field F] [NumberField F] (R : ℝ), 0 ≤ R →
  (R / (4 * approximation_constant F)) ^ finrank ℚ F ≤
    (({x : 𝓞 F | house (x : F) ≤ R}.ncard : ℕ) : ℝ)

def finite_net_existence_algebraic_number_theory_minkowski_3 : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (b : Fin (finrank ℚ F) → 𝓞 F) (G : ℝ), bounded_dual_frame b G →
  ∃ T : Finset F, (T.card : ℝ) ≤ (2 * finrank ℚ F * G) ^ finrank ℚ F ∧ (∀ t ∈ T, integral_trace_condition_algebraic_number_theory_minkowski_3 b t) ∧
    ∀ g, integral_trace_condition_algebraic_number_theory_minkowski_3 b g → ∃ t ∈ T, integral_trace_condition_algebraic_number_theory_minkowski_3 (id : 𝓞 F → 𝓞 F) (g - t)

def minkowski_lattice_point_count_bound_algebraic_number_theory_minkowski_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (I : Ideal (𝓞 F))
  (ρ : InfinitePlace F → ℝ), I ≠ ⊥ → (∀ w, 0 ≤ ρ w) →
  (({s : 𝓞 F | s ∈ I ∧ ∀ w : InfinitePlace F, w (s : F) ≤ ρ w}.ncard : ℕ) : ℝ) ≤
    (1 + 4 * ((∏ w, ρ w ^ w.mult) / (Ideal.absNorm I : ℝ)) ^ ((finrank ℚ F : ℝ)⁻¹)) ^
      finrank ℚ F

def house_bound_via_finite_set_cover_algebraic_number_theory_minkowski_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] {ι : Type}
  (b : ι → 𝓞 F) (T : Finset F) (g : F) (R ε : ℝ),
  (∀ l, integral_trace_condition_algebraic_number_theory_minkowski_3 b l → ∃ t ∈ T, integral_trace_condition_algebraic_number_theory_minkowski_3 (id : 𝓞 F → 𝓞 F) (l - t)) →
  (({s : 𝓞 F | house (s : F) ≤ R ∧ approximation_by_integral_element_algebraic_number_theory_minkowski_2 b ((s : F) * g) ε}.ncard : ℕ) : ℝ) ≤
    T.card * (({s : 𝓞 F | house (s : F) ≤ 2 * R ∧
      ∃ η, integral_trace_condition_algebraic_number_theory_minkowski_3 (id : 𝓞 F → 𝓞 F) η ∧ house ((s : F) * g - η) ≤ 2 * ε}.ncard : ℕ) : ℝ)

def minkowski_house_implication : Prop := cardinality_lower_bound_algebraic_number_theory_minkowski → finite_net_existence_algebraic_number_theory_minkowski_3 → minkowski_lattice_point_count_bound_algebraic_number_theory_minkowski_3 →
  house_bound_via_finite_set_cover_algebraic_number_theory_minkowski_3 → approximation_by_ideal → approximation_via_frame

end bounded_height_framework.algebraic_number_theory_minkowski

end

namespace bounded_height_framework.algebraic_number_theory_minkowski

def integer_kernel_basis_exists_algebraic_number_theory_minkowski_3 : Prop := ∀ (d N : ℕ) (M : Matrix (Fin d) (Fin N) ℤ),
  ∃ (n : ℕ) (b : Fin n → Fin N → ℤ),
  LinearIndependent ℝ (fun i j => (b i j : ℝ)) ∧ (∀ i, M.mulVec (b i) = 0) ∧
  (∀ k : Fin N → ℤ, M.mulVec k = 0 → k ∈ Submodule.span ℤ (Set.range b)) ∧
  ∀ x : Fin N → ℝ, (∀ i, ∑ j, (M i j : ℝ) * x j = 0) →
    x ∈ Submodule.span ℝ (Set.range fun i j => (b i j : ℝ))

def rational_functional_integer_representative_algebraic_number_theory_minkowski_3 : Prop := ∀ (d N : ℕ) (M : Matrix (Fin d) (Fin N) ℤ) (y : Fin N → ℝ),
  (∀ k : Fin N → ℤ, M.mulVec k = 0 → ∃ m : ℤ, ∑ j, y j * k j = m) →
  ∃ ξ : Fin N → ℤ, ∀ k : Fin N → ℤ, M.mulVec k = 0 → ∑ j, y j * k j = ∑ j, ((ξ j * k j : ℤ) : ℝ)

def real_row_space_decomposition_algebraic_number_theory_minkowski_3 : Prop := ∀ (d N : ℕ) (M : Matrix (Fin d) (Fin N) ℤ) (z : Fin N → ℝ),
  (∀ x : Fin N → ℝ, (∀ i, ∑ j, (M i j : ℝ) * x j = 0) → ∑ j, z j * x j = 0) →
  ∃ y : Fin d → ℝ, ∀ j, z j = ∑ i, y i * M i j

def combined_kernel_implication : Prop := integer_kernel_basis_exists_algebraic_number_theory_minkowski_3 → rational_functional_integer_representative_algebraic_number_theory_minkowski_3 → real_row_space_decomposition_algebraic_number_theory_minkowski_3 →
  integer_approximation_for_kernels

end bounded_height_framework.algebraic_number_theory_minkowski

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField Module MvPolynomial

def dual_basis_property_algebraic_number_theory_minkowski_3 : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)), good_basis F ω → ∃ ω' : Fin (finrank ℚ F) → F,
    (∀ j k, Algebra.trace ℚ F (ω' k * ((ω j : 𝓞 F) : F)) = if j = k then 1 else 0) ∧
    ∑ j, ((ω j : 𝓞 F) : F) * ω' j = 1 ∧
    (∀ (x : 𝓞 F) k, (x : F) * ω' k = ∑ j, ((ω.repr (x * ω j) k : ℤ) : F) * ω' j) ∧
    (∀ j, house (ω' j) ≤ 2 * house_bound_algebraic_number_theory_minkowski F) ∧
    ∀ δ ∈ differentIdeal ℤ (𝓞 F), ∀ j, ∃ z : 𝓞 F, (z : F) = (δ : F) * ω' j

def polynomial_relation_property_algebraic_number_theory_minkowski : Prop := ∀ (F : Type) [Field F] [NumberField F] (r n : ℕ)
  (s : Fin r → 𝓞 F) (i : Fin r) (t : Fin n → Fin n → ℤ) (ω L : Fin n → MvPolynomial (Fin r) ℤ)
  (δ : 𝓞 F), (∀ j, s i * aeval s (ω j) = ∑ k, (t j k : 𝓞 F) * aeval s (ω k)) →
  (∀ k, s i * aeval s (L k) = ∑ j, (t j k : 𝓞 F) * aeval s (L j)) →
  ∑ j, aeval s (ω j) * aeval s (L j) = δ →
  mv_poly_agree_up_to_degree 2 (polynomial_evaluation_shift s (∑ j, (X i * ω j - ∑ k, C (t j k) * ω k) * L j))
    (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))

def norm_bound_closure_properties : Prop := ∀ (r k k' : ℕ) (ℓ B B' : ℝ),
  bounded_degree_coeff_condition ℓ k (0 : MvPolynomial (Fin r) ℤ) 0 ∧
  (∀ i : Fin r, bounded_degree_coeff_condition ℓ 1 (X i : MvPolynomial (Fin r) ℤ) (Real.exp ℓ)) ∧
  (∀ P Q : MvPolynomial (Fin r) ℤ, bounded_degree_coeff_condition ℓ k P B → bounded_degree_coeff_condition ℓ k Q B' →
    bounded_degree_coeff_condition ℓ k (P + Q) (B + B')) ∧
  (∀ (P : MvPolynomial (Fin r) ℤ) (n : ℤ), bounded_degree_coeff_condition ℓ k P B →
    bounded_degree_coeff_condition ℓ k (C n * P) (|(n : ℝ)| * B)) ∧
  ∀ P : MvPolynomial (Fin r) ℤ, k ≤ k' → B ≤ B' → bounded_degree_coeff_condition ℓ k P B → bounded_degree_coeff_condition ℓ k' P B'

def main_implication_chain_algebraic_number_theory_minkowski_4 : Prop :=
  dual_basis_property_algebraic_number_theory_minkowski_3 → polynomial_relation_property_algebraic_number_theory_minkowski → norm_bound_closure_properties → poly_bounds_and_frame_surj_impl_diff_ideal_rep

end bounded_height_framework.algebraic_number_theory_minkowski

end
