import Proofs.integral_trace_approximation

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField Module MvPolynomial

def finsupp_antidiag_union_upto (r m : ℕ) : Finset (Fin r →₀ ℕ) := (Finset.Ico 1 m).biUnion fun k => Finset.finsuppAntidiag Finset.univ k
def low (R : Type) [CommRing R] (r m : ℕ) : Ideal (MvPolynomial (Fin r) R) := Ideal.span (Set.range X) ^ m
def house_degree_weighted_sum {F : Type} [Field F] [NumberField F] {r : ℕ} (ℓ : ℝ) (η : MvPolynomial (Fin r) F) : ℝ :=
  ∑ μ ∈ η.support, house (η.coeff μ) * Real.exp (ℓ * μ.degree)
def lex_order_strict {r : ℕ} (i₁ i₂ : Fin r) (ν μ : Fin r →₀ ℕ) : Prop :=
  μ.degree - μ i₁ < ν.degree - ν i₁ ∨ (ν.degree - ν i₁ = μ.degree - μ i₁ ∧ μ i₂ < ν i₂)
def lex_order_weak {r : ℕ} (i₁ i₂ : Fin r) (ν μ : Fin r →₀ ℕ) : Prop :=
  lex_order_strict i₁ i₂ ν μ ∨ (ν.degree - ν i₁ = μ.degree - μ i₁ ∧ ν i₂ = μ i₂ ∧ ν i₁ < μ i₁)
def coordinate_shift_substitution {R : Type} [CommRing R] {r : ℕ} (i₁ : Fin r) (a : Fin r → R) (h : Fin r → MvPolynomial (Fin r) R) (i : Fin r) :
    MvPolynomial (Fin r) R := aeval (fun j => X j - C (a j) * X i₁) (X i + h i)
def inverse_pair_mod_m {R : Type} [CommRing R] {r : ℕ} (m : ℕ) (Φ G : Fin r → MvPolynomial (Fin r) R) : Prop :=
  (∀ i, constantCoeff (Φ i) = 0 ∧ constantCoeff (G i) = 0) ∧
    ∀ η : MvPolynomial (Fin r) R, polynomial_truncation_agreement m (aeval Φ (aeval G η)) η ∧ polynomial_truncation_agreement m (aeval G (aeval Φ η)) η

section Data
variable {F : Type} [Field F] [NumberField F] {r : ℕ}
structure auxiliary_data_structure_algebraic_number_theory_minkowski (s : Fin r → 𝓞 F) (m : ℕ) (i₁ i₂ : Fin r) (β A : ℝ) where
  a : Fin r → 𝓞 F
  h : Fin r → MvPolynomial (Fin r) (𝓞 F)
  first : a i₁ = 0 ∧ h i₁ = 0
  a_prime_bound : ∀ i, i ≠ i₂ → house ((a i : 𝓞 F) : F) ≤ Real.exp β
  place_bound_exp_a : ∀ w : InfinitePlace F, Real.exp A ≤ w (a i₂) ∧ w (a i₂) ≤ 3 * Real.exp A
  truncation_degree_bound : ∀ i, polynomial_truncation_agreement 2 (h i) 0 ∧ (h i).totalDegree < m
  h_le : ∀ i μ, house (((h i).coeff μ : 𝓞 F) : F) ≤ Real.exp β
  rel : ∀ i, i ≠ i₁ → ∃ P, polynomial_truncation_agreement m (polynomial_evaluation_shift s P) (coordinate_shift_substitution i₁ a h i)
def auxiliary_data_structure_algebraic_number_theory_minkowski.cons_vector {s : Fin r → 𝓞 F} {m : ℕ} {i₁ i₂ : Fin r} {β A : ℝ} (N : auxiliary_data_structure_algebraic_number_theory_minkowski s m i₁ i₂ β A) (i : Fin r) :
    MvPolynomial (Fin r) F := map (algebraMap (𝓞 F) F) (coordinate_shift_substitution i₁ N.a N.h i)
def residue_pair_def {R : Type} [CommRing R] (m : ℕ) (i₁ i₂ : Fin r) (G Γ : Fin r → MvPolynomial (Fin r) R) : Prop :=
  Γ i₁ - G i₁ ∈ Ideal.span (G '' {i₁}ᶜ) ⊔ low R r m ∧ Γ i₂ - G i₂ ∈ Ideal.span (G '' {i₁}ᶜ) ^ 2 ⊔ low R r m ∧
    ∀ i, i ≠ i₁ → Γ i - G i ∈ Ideal.span (G '' {i₁}ᶜ) ^ 2 ⊔ Ideal.span {G i₂} ⊔ low R r m
structure auxiliary_function_system (s : Fin r → 𝓞 F) (m k : ℕ) (ℓ H E : ℝ) where
  Φ : Fin r → MvPolynomial (Fin r) (𝓞 F)
  inv : ∃ G, inverse_pair_mod_m m Φ G
  rank : (Fin r →₀ ℕ) → ℕ
  rank_inj : Set.InjOn rank (finsupp_antidiag_union_upto r m)
  step : (Fin r →₀ ℕ) → 𝓞 F
  frame_rank_distinctness : ∀ μ, step μ ≠ 0 ∧ house ((step μ : 𝓞 F) : F) ≤ Real.exp H
  wt : (Fin r →₀ ℕ) → ℝ
  power_bounds : ∀ μ ∈ finsupp_antidiag_union_upto r m, |wt μ| ≤ H
  shift : ∀ μ ∈ finsupp_antidiag_union_upto r m, ∀ N : ℤ, ∃ P, P ∈ kernel_eval_hom s ∧ (aeval Φ (polynomial_evaluation_shift s P)).coeff μ = N * step μ ∧
    (∀ ν ∈ finsupp_antidiag_union_upto r m, rank μ < rank ν → (aeval Φ (polynomial_evaluation_shift s P)).coeff ν = 0) ∧
    bounded_degree_coeff_condition ℓ k P (|(N : ℝ)| * Real.exp (wt μ) + Real.exp H)
  total : ∑ μ ∈ finsupp_antidiag_union_upto r m, ((m : ℝ) - μ.degree) * (wt μ - ℓ * μ.degree) ≤ E
end Data

def existence_of_auxiliary_data_algebraic_number_theory_minkowski : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F) (i₁ i₂ : Fin r) (γ : 𝓞 F)
  (β A : ℝ), 2 ≤ m → i₁ ≠ i₂ → γ ≠ 0 → (∀ η : MvPolynomial (Fin r) (𝓞 F), ∃ P, polynomial_truncation_agreement m (polynomial_evaluation_shift s P) (C γ * η)) →
  (∀ i, ∃ (a : 𝓞 F) (P : MvPolynomial (Fin r) ℤ), polynomial_truncation_agreement 2 (polynomial_evaluation_shift s P) (X i - C a * X i₁)) →
  approximation_constant F * house (γ : F) ≤ Real.exp β → β ≤ A → Nonempty (auxiliary_data_structure_algebraic_number_theory_minkowski s m i₁ i₂ β A)
def factorization_existence_algebraic_number_theory_minkowski_2 : Prop := ∀ (R : Type) [CommRing R] (r m : ℕ) (i₁ : Fin r) (a : Fin r → R)
  (h : Fin r → MvPolynomial (Fin r) R), a i₁ = 0 → (∀ i, polynomial_truncation_agreement 2 (h i) 0) → ∃ Φ, inverse_pair_mod_m m Φ (coordinate_shift_substitution i₁ a h)
def approximation_with_ideal_membership : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F) (i₁ i₂ : Fin r) (ℓ β A : ℝ)
  (N : auxiliary_data_structure_algebraic_number_theory_minkowski s m i₁ i₂ β A), i₁ ≠ i₂ → 0 ≤ ℓ → 0 ≤ β → ℓ + 3 * β + 3 * m * (r + 3) ≤ A →
  ∃ x : Fin r → MvPolynomial (Fin r) F, (∀ i, house_degree_weighted_sum ℓ (x i) ≤ 2 * Real.exp (ℓ - A) ∧ constantCoeff (x i) = 0 ∧
      X i - C ((N.a i : 𝓞 F) : F) * X i₁ - x i ∈ Ideal.span (N.cons_vector '' {i₁}ᶜ) ⊔ low F r m) ∧
    C ((N.a i₂ : 𝓞 F) : F) * x i₁ + x i₂ = X i₂ ∧
    ∀ i, i ≠ i₁ → x i + aeval x (map (algebraMap (𝓞 F) F) (N.h i)) ∈ low F r m
def bounded_approximation_system : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F) (i₁ i₂ : Fin r)
  (ℓ β A : ℝ) (N : auxiliary_data_structure_algebraic_number_theory_minkowski s m i₁ i₂ β A), i₁ ≠ i₂ → 0 ≤ ℓ → 0 ≤ β → ℓ + 3 * β + 3 * m * (r + 3) ≤ A →
  ∃ Γ, residue_pair_def m i₁ i₂ N.cons_vector Γ ∧ house_degree_weighted_sum ℓ (Γ i₁) ≤ 8 * Real.exp (ℓ - A) ∧ house_degree_weighted_sum ℓ (Γ i₂) ≤ 8 * Real.exp (ℓ + A) ∧
    ∀ i, i ≠ i₂ → house_degree_weighted_sum ℓ (Γ i) ≤ 8 * Real.exp ℓ
def triangularity_of_evaluation : Prop := ∀ (R : Type) [CommRing R] (r m : ℕ) (i₁ i₂ : Fin r) (Φ G Γ : Fin r → MvPolynomial (Fin r) R),
  i₁ ≠ i₂ → inverse_pair_mod_m m Φ G → residue_pair_def m i₁ i₂ G Γ → ∀ μ ν : Fin r →₀ ℕ, ν.degree < m → ¬ lex_order_strict i₁ i₂ ν μ →
    (aeval Φ (∏ i, Γ i ^ μ i)).coeff ν = if ν = μ then 1 else 0
def coefficient_control_with_gamma : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F) (i₁ i₂ : Fin r) (ℓ β A : ℝ)
  (N : auxiliary_data_structure_algebraic_number_theory_minkowski s m i₁ i₂ β A) (Φ : Fin r → MvPolynomial (Fin r) (𝓞 F)) (γ : 𝓞 F), i₁ ≠ i₂ → 0 ≤ ℓ → 0 ≤ β →
  ℓ + 3 * β + 3 * m * (r + 3) ≤ A → inverse_pair_mod_m m Φ (coordinate_shift_substitution i₁ N.a N.h) → γ ≠ 0 →
  (∀ η : MvPolynomial (Fin r) (𝓞 F), ∃ P, polynomial_truncation_agreement m (polynomial_evaluation_shift s P) (C γ * η)) → approximation_constant F * house (γ : F) ≤ Real.exp β →
  ∀ μ ∈ finsupp_antidiag_union_upto r m, ∀ M : ℤ, ∃ P, P ∈ kernel_eval_hom s ∧
    (aeval Φ (polynomial_evaluation_shift s P)).coeff μ = M * (if μ.degree = μ i₁ then γ else 1) ∧
    (∀ ν ∈ finsupp_antidiag_union_upto r m, ν ≠ μ → ¬ lex_order_weak i₁ i₂ ν μ → (aeval Φ (polynomial_evaluation_shift s P)).coeff ν = 0) ∧
    coefficient_height_bound_algebraic_number_theory_minkowski_2 ℓ m (polynomial_evaluation_shift s P) (|(M : ℝ)| * ((if μ.degree = μ i₁ then house (γ : F) else 1) * 8 ^ m *
      Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A)) + Real.exp (6 * m ^ 2 * A))
def monomial_ordering_and_counting : Prop := ∀ (r m : ℕ) (i₁ i₂ : Fin r), (∃ rank : (Fin r →₀ ℕ) → ℕ, Set.InjOn rank (finsupp_antidiag_union_upto r m) ∧
    ∀ μ ∈ finsupp_antidiag_union_upto r m, ∀ ν ∈ finsupp_antidiag_union_upto r m, lex_order_weak i₁ i₂ ν μ → rank ν < rank μ) ∧
  ∑ μ ∈ finsupp_antidiag_union_upto r m, ((m : ℝ) - μ.degree) * ((μ i₁ : ℝ) - μ i₂) = 0 ∧ (finsupp_antidiag_union_upto r m).card ≤ (r + 1) ^ m ∧
  ((finsupp_antidiag_union_upto r m).filter fun μ => μ.degree = μ i₁).card ≤ m
def existence_of_auxiliary_function_system_v2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F) (i₁ i₂ : Fin r) (ℓ Λ : ℝ)
  (δ : 𝓞 F), good_frame_structure_algebraic_number_theory_minkowski s ℓ Λ → i₁ ≠ i₂ → δ ≠ 0 → house (δ : F) ≤ Real.exp (log_three_times_bound_plus_house F) →
  (∀ i, ∃ P, polynomial_truncation_agreement 2 (polynomial_evaluation_shift s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))) →
  (∀ i, ∃ (a : 𝓞 F) (P : MvPolynomial (Fin r) ℤ), polynomial_truncation_agreement 2 (polynomial_evaluation_shift s P) (X i - C a * X i₁)) →
  Nonempty (auxiliary_function_system s m (4 * m) ℓ (500 * (m + 1) ^ 5 * (Λ + scaled_convolution_partition_identity F))
    (m ^ 5 * log_three_times_bound_plus_house F + 40 * m ^ 4 * (r + scaled_convolution_partition_identity F) * (r + 1) ^ m))
def extension_to_larger_index : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m k k' : ℕ) (s : Fin r → 𝓞 F) (ℓ H E : ℝ), m ≤ k → k' ≤ k →
  0 ≤ ℓ → ℓ * m ≤ H → Nonempty (auxiliary_function_system s m k' ℓ H E) →
  Nonempty (flag_structure_algebraic_number_theory_minkowski_2 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) m ℓ H E)
def construction_of_shifted_system : Prop := ∀ (F : Type) [Field F] [NumberField F] (K : ℕ) (θ : 𝓞 F),
  house (θ : F) ≤ Real.exp (3 * log_three_times_bound_plus_house F) → ∃ (r : ℕ) (s : Fin r → 𝓞 F) (i₁ i₂ : Fin r) (v : ℤ) (ℓ : ℝ),
    r ≤ 9 * scaled_convolution_partition_identity F ∧ i₁ ≠ i₂ ∧ s i₁ = θ + v ∧ (∀ i (u : ℤ), |u| ≤ K → s i ≠ u) ∧
    good_frame_structure_algebraic_number_theory_minkowski s ℓ (2 * 10 ^ 6 * scaled_convolution_partition_identity F ^ 2 * (log_three_times_bound_plus_house F + Real.log (K + 1)))

def main_implication_chain_algebraic_number_theory_minkowski_2 : Prop := exists_small_generators_with_height_bound → frame_existence_statement_algebraic_number_theory_minkowski → frame_extension_statement_algebraic_number_theory_minkowski_2 → construction_of_shifted_system
def secondary_implication_chain_algebraic_number_theory_minkowski_2 : Prop := polynomial_evaluation_bounds_2 → frame_surjectivity_statement → relation_ideal_generation
def poly_bounds_and_frame_surj_impl_diff_ideal_rep : Prop := polynomial_evaluation_bounds_2 → frame_surjectivity_statement → differential_ideal_representation
def max_ideal_finitely_gen_impl_annihilator_exists : Prop := maximal_ideal_finitely_generated_over_Z_algebraic_number_theory_minkowski_3 → maximal_ideal_contains_generator_with_annihilator
def annihilator_implies_ideal_power_membership : Prop := maximal_ideal_contains_generator_with_annihilator → polynomial_vanishing_implies_ideal_power_membership
def prop_implication_d_algebraic_number_theory_minkowski : Prop := polynomial_evaluation_bounds_2 → frame_surjectivity_statement → relation_ideal_generation → differential_ideal_representation → polynomial_vanishing_implies_ideal_power_membership → approximation_step_one_algebraic_number_theory_minkowski
def prop_implication_e_algebraic_number_theory_minkowski : Prop := polynomial_evaluation_bounds_2 → approximation_step_two
def prop_implication_f_algebraic_number_theory_minkowski : Prop := polynomial_evaluation_bounds_2 → approximation_step_one_algebraic_number_theory_minkowski → approximation_step_two → approximation_step_three
def prop_implication_g_algebraic_number_theory_minkowski : Prop := approximation_with_ideal_membership → bounded_approximation_system
def prop_implication_h_algebraic_number_theory_minkowski : Prop := bounded_approximation_system → triangularity_of_evaluation → coefficient_control_with_gamma
def prop_implication_i_algebraic_number_theory_minkowski_3 : Prop := power_of_different_ideal_surjectivity → approximation_step_three → existence_of_auxiliary_data_algebraic_number_theory_minkowski → factorization_existence_algebraic_number_theory_minkowski_2 → coefficient_control_with_gamma → monomial_ordering_and_counting →
  existence_of_auxiliary_function_system_v2
def prop_implication_j_algebraic_number_theory_minkowski : Prop := construction_of_shifted_system → frame_surjectivity_statement → differential_ideal_representation → auxiliary_element_construction_algebraic_number_theory_minkowski → existence_of_auxiliary_function_system_v2 →
  extension_to_larger_index → main_existence_statement_algebraic_number_theory_minkowski_2

end bounded_height_framework.algebraic_number_theory_minkowski
