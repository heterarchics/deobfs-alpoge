module
public import Proofs.weierstrass_sum_derivatives

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain

open diophantine_approximation_height_bounds Real Module Matrix Complex
open scoped Classical

def mod_p_galois_matrix_representation : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure W), 5 ≤ p → full_p_torsion_embedding W p e → ¬ galois_equivariant_torsion_embedding W p →
      ∃ (K : IntermediateField F (AlgebraicClosure F)) (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))),
        FiniteDimensional F K ∧ finrank F K ≤ 60 ∧ is_special_matrix_set A ∧
        ∀ σ ∈ K.fixingSubgroup, ∃ g ∈ A, IsUnit g ∧ ∀ a, galois_action_morphism_group W σ (e a) = e (a ᵥ* g)

def conditional_mod_p_galois_matrix : Prop := galois_group_eigenvalue_or_full → galois_image_classification → mod_p_galois_matrix_representation

def mod_p_torsion_field_construction : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime], W.Δ ≠ 0 →
    cm_by_integer_multiplication W → 5 ≤ p → ¬ galois_equivariant_torsion_embedding W p →
      ∃ (L : IntermediateField ℚ hypothesis_bundle_discriminant_height_main) (_ : NumberField L) (j : L) (Λ : PeriodPair)
        (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))), finrank ℚ L ≤ 4320 * finrank ℚ F ∧
        ht j = ht (j_invariant_variant W) ∧ good_basis_structure_valuation_transcendence_main Λ ∧ no_complex_multiplication Λ ∧ is_special_matrix_set A ∧
        j_invariant_galois_condition L j Λ A

def conditional_mod_p_torsion_field : Prop :=
  existence_of_period_pair_valuation_height_bounds_5_2 → weierstrass_parametrization_surjective → p_torsion_product_number_field_valuation_height_bounds_5_3 → mod_p_galois_matrix_representation → mod_p_torsion_field_construction

def mod_p_no_exceptional_torsion : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), p.Prime → 5 ≤ p →
    supersingular_reduction_condition W p → ¬ galois_equivariant_torsion_embedding W p

def prime_bound_weierstrass_curve : Prop := mod_p_torsion_field_construction → main_conjecture_statement_main_result_and_hypothesis_chain → mod_p_no_exceptional_torsion → combined_conjecture_hypothesis

def nonarchimedean_torsion_coordinate_bound : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K) (m : ℕ) (x y : K) (h),
    IsNonarchimedean v → v W.a₁ ≤ 1 → v W.a₂ ≤ 1 → v W.a₃ ≤ 1 → v W.a₄ ≤ 1 → v W.a₆ ≤ 1 →
    m • (.some x y h : W.toAffine.Point) = 0 → v ((m : K) ^ 2 * x) ≤ 1

def lattice_norm_and_truncation_bounds : Prop :=
  ∀ Λ : PeriodPair, good_basis_structure_valuation_transcendence_main Λ →
    (∀ (z : ℂ) (δ : ℝ), 0 < δ → (∀ ω ∈ Λ.lattice, δ ≤ ‖z - ω‖) →
      ‖Λ.weierstrassP z‖ ≤ δ⁻¹ ^ 2 + 300 * ‖Λ.ω₂ / Λ.ω₁‖ ^ 2 / ‖Λ.ω₁‖ ^ 2) ∧
    ∀ R : ℝ, 1 ≤ R → ∑' v : Fin 2 → ℤ, (if R ≤ ‖v‖ then ‖v 0 * Λ.ω₁ + v 1 * Λ.ω₂‖⁻¹ ^ 4 else 0) ≤
      30 / (R ^ 2 * ‖Λ.ω₁‖ ^ 4)

def weierstrass_p_half_period_nonvanishing_main_result_and_hypothesis_chain_2 : Prop :=
  ∀ Λ : PeriodPair, 6 * Λ.weierstrassP (Λ.ω₂ / 2) ^ 2 - Λ.g₂ / 2 ≠ 0 ∧ (1 ≤ |(Λ.ω₂ / Λ.ω₁).im| →
    ‖6 * Λ.weierstrassP (Λ.ω₂ / 2) ^ 2 - Λ.g₂ / 2‖ ≤
      10 ^ 4 / ‖Λ.ω₁‖ ^ 4 * Real.exp (-π * |(Λ.ω₂ / Λ.ω₁).im|))

def complex_torsion_coordinate_bound : Prop :=
  ∀ (c₄ c₆ x y : ℂ) (m : ℕ) (h), c₄ ^ 3 - c₆ ^ 2 = 1728 → 1 ≤ m →
    m • (.some x y h : (⟨0, 0, 0, -27 * c₄, -54 * c₆⟩ : WeierstrassCurve ℂ).toAffine.Point) = 0 →
      ‖x‖ ≤ 10 ^ 9 * m ^ 2 * max 1 ‖c₄‖

def weierstrass_torsion_coordinate_bound_chain_a : Prop :=
  existence_of_period_pair_valuation_height_bounds_5_2 → weierstrass_parametrization_surjective → lattice_norm_lower_bound_by_height_valuation_height_bounds_5_2 → lattice_norm_and_truncation_bounds → weierstrass_p_half_period_nonvanishing_main_result_and_hypothesis_chain_2 → complex_torsion_coordinate_bound

def period_lower_bound_and_baker_type : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ hypothesis_bundle_discriminant_height_main) [NumberField L] (j : L) (Λ : PeriodPair)
    (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))) (l : ℝ), 3 ≤ p → good_basis_structure_valuation_transcendence_main Λ →
    j_invariant_galois_condition L j Λ A → l = loc_scale (finrank ℚ L) (ht j) p →
      ‖Λ.ω₂ / Λ.ω₁‖ ≤ l ∧ ‖Λ.ω₁‖⁻¹ ≤ Real.exp (l / 100) ∧
      ∀ (ι : Type) (P : MvPolynomial ι ℤ) (val : ι → ℂ) (γ : L), (∀ i, val i = Λ.g₂ / 2 ∨
        ∃ (h : Fin 2 → ZMod 2) (a : Fin 2 → ZMod p), val i = Λ.weierstrassP (sum_of_two_lattice_shifts Λ h a) ∨
          val i = Λ.derivWeierstrassP (sum_of_two_lattice_shifts Λ h a)) →
        ((γ : hypothesis_bundle_discriminant_height_main) : ℂ) = MvPolynomial.aeval val P → γ ≠ 0 →
          -(finrank ℚ L * Real.log (∑ m ∈ P.support, |(P.coeff m : ℝ)|) + l / 10 * P.totalDegree) ≤
            Real.log ‖((γ : hypothesis_bundle_discriminant_height_main) : ℂ)‖

def weierstrass_torsion_coordinate_bound_chain_b : Prop :=
  weierstrass_parametrization_surjective → lattice_norm_lower_bound_by_height_valuation_height_bounds_5_2 → weierstrass_p_half_period_nonvanishing_main_result_and_hypothesis_chain_2 → nonarchimedean_torsion_coordinate_bound → complex_torsion_coordinate_bound →
    period_lower_bound_and_baker_type

def matrix_set_size_bound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ hypothesis_bundle_discriminant_height_main) [NumberField L] (j : L) (Λ : PeriodPair)
    (ν : Fin 2 → ℤ), good_basis_structure_valuation_transcendence_main Λ → (fun i => (ν i : ZMod p)) ≠ 0 →
    j_invariant_galois_condition L j Λ (eigenspace_of_vector fun i => (ν i : ZMod p)) →
    loc_scale (finrank ℚ L) (ht j) p ^ 30 < p → p < max (ν 0).natAbs (ν 1).natAbs ^ 4

def matrix_set_size_bound_chain : Prop := weierstrass_p_half_period_nonvanishing_main_result_and_hypothesis_chain_2 → period_lower_bound_and_baker_type → matrix_set_size_bound

def matrix_column_space : Prop :=
  ∀ (n : Type) [Fintype n] (M : Matrix n n ℂ), ‖M.trace‖ ^ 2 ≤ M.rank * ∑ i, ∑ k, ‖M i k‖ ^ 2

noncomputable def sum_weierstrass_p_squared {p : ℕ} (Λ : PeriodPair) (s : Finset (Fin 2 → ZMod p)) : ℂ :=
  ∑ a ∈ s, (6 * Λ.weierstrassP (combined_index_map Λ a) ^ 2 - Λ.g₂ / 2)

def linear_independence_existence_main_result_and_hypothesis_chain : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))), 10 ^ 8 ≤ p →
    good_basis_structure_valuation_transcendence_main Λ → is_special_matrix_set A → (∀ ν : Fin 2 → ℤ, (fun i => (ν i : ZMod p)) ≠ 0 →
      A = eigenspace_of_vector (fun i => (ν i : ZMod p)) → p < max (ν 0).natAbs (ν 1).natAbs ^ 4) →
      ∃ (N : ℕ) (S : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)),
        p ^ 4 ≤ 10 ^ 4 * N * A.ncard ∧ (∀ i m, 0 ∉ S i m) ∧ (∀ i m, ∀ a ∈ A, S i (m + a) = S i m) ∧
        (∀ i m, ∀ g ∈ A, IsUnit g → S i (m * g) = (S i m).image (· ᵥ* g)) ∧
        LinearIndependent ℂ fun i m => sum_weierstrass_p_squared Λ (S i m)

def linear_independence_existence_chain : Prop := matrix_column_space → lattice_norm_and_truncation_bounds → linear_independence_existence_main_result_and_hypothesis_chain

def weierstrass_differential_operator_2 : Prop :=
  ∀ k : ℕ, ∃ P : MvPolynomial (Fin 3) ℤ, P.totalDegree ≤ k + 1 ∧
    ∑ m ∈ P.support, (P.coeff m).natAbs ≤ 7 ^ k * k.factorial ∧ ∀ (Λ : PeriodPair), ∀ z ∉ Λ.lattice,
      iteratedDeriv k Λ.weierstrassP z =
        MvPolynomial.aeval ![Λ.weierstrassP z, Λ.derivWeierstrassP z, Λ.g₂ / 2] P

def vanishing_or_lower_bound_dichotomy : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ hypothesis_bundle_discriminant_height_main) [NumberField L] (j : L) (Λ : PeriodPair)
    (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))) (N T : ℕ)
    (S : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)) (b : Fin N → ℤ) (a k : ℕ),
    3 ≤ p → good_basis_structure_valuation_transcendence_main Λ → j_invariant_galois_condition L j Λ A → N ≤ p ^ 4 → T ≤ p ^ 2 →
    (∀ i m, ∀ g ∈ A, IsUnit g → S i (m * g) = (S i m).image (· ᵥ* g)) → (∀ i, |b i| ≤ 2 ^ T) → a ≤ T →
    k < T → directional_derivative_of_weierstrass_sum Λ (∑ i, (b i : ℂ) • fun m => sum_weierstrass_p_squared Λ (S i m)) ![1, (a : ℕ)] k = 0 ∨
      Real.exp (-(loc_scale (finrank ℚ L) (ht j) p ^ 2 * T / 10)) ≤
        ‖directional_derivative_of_weierstrass_sum Λ (∑ i, (b i : ℂ) • fun m => sum_weierstrass_p_squared Λ (S i m)) ![1, (a : ℕ)] k‖

def main_hypothesis_chain_e : Prop := weierstrass_differential_operator_2 → period_lower_bound_and_baker_type → vanishing_or_lower_bound_dichotomy

def main_hypothesis_chain_f : Prop :=
  lattice_norm_and_truncation_bounds → lattice_norm_lower_bound_by_height_valuation_height_bounds_5_2 → period_lower_bound_and_baker_type → matrix_set_size_bound → linear_independence_existence_main_result_and_hypothesis_chain → vanishing_or_lower_bound_dichotomy →
    linear_dependence_from_vanishing_derivatives → subgroup_derivative_bound → main_conjecture_statement_main_result_and_hypothesis_chain

def dirichlet_kernel_interpolation : Prop :=
  ∀ (φ : ℂ → ℂ) (Y M ε : ℝ) (n : ℕ), Odd n → 1 ≤ Y → AnalyticOnNhd ℂ φ {t | |t.im| ≤ Y} →
    (∀ t, |t.im| ≤ Y → φ (t + 1) = φ t ∧ ‖φ t‖ ≤ M) → (∀ i < n, ‖φ ((i : ℕ) / n)‖ ≤ ε) →
    ∀ t : ℂ, |t.im| ≤ 1 / n → ‖φ t‖ ≤ 60 * n * ε + 30 * M * Real.exp (-π * n * Y)

def disk_analytic_bound : Prop :=
  ∀ (φ : ℂ → ℂ) (r M ε : ℝ) (n : ℕ), 1 ≤ n → 0 < r → r ≤ 1 / 2 →
    AnalyticOnNhd ℂ φ (Metric.closedBall 0 1) → (∀ s, ‖s‖ ≤ 1 → ‖φ s‖ ≤ M) →
    (∀ i < n, ‖φ (r * cexp (2 * π * I * (i : ℕ) / n))‖ ≤ ε) →
    ∀ s : ℂ, ‖s‖ ≤ r → ‖φ s‖ ≤ 5 * n * ε + 4 * M * r ^ n

def Weierstrass_shifted_analytic_bound : Prop :=
  ∀ (p : ℕ) (Λ : PeriodPair) (l Y : ℝ) (ω : ℂ), Odd p → good_basis_structure_valuation_transcendence_main Λ → 10 ≤ l → l ≤ Y →
    ‖Λ.ω₂ / Λ.ω₁‖ ≤ l → ω = Λ.ω₁ ∨ ω = Λ.ω₂ → ∃ (S : ℂ → ℂ) (G : (Fin 2 → ZMod p) → ℂ → ℂ),
      (∀ t, S (t + 1) = S t) ∧ (∀ t, ‖t‖ ≤ 1 / (8 * l) → (8 * l) ^ (-(12 * l * Y)) ≤ ‖S t‖) ∧ ∀ a,
        AnalyticOnNhd ℂ (G a) {t | |t.im| ≤ Y + 1} ∧ ∀ t : ℂ, |t.im| ≤ Y + 1 →
          ‖G a t‖ ≤ (p / ‖Λ.ω₁‖) ^ 2 * Real.exp (150 * l * Y ^ 2) ∧
          (ω / 2 + t * ω / p + combined_index_map Λ a ∉ Λ.lattice →
            G a t = S t * Λ.weierstrassP (ω / 2 + t * ω / p + combined_index_map Λ a))

def weierstrass_p_norm_exponential_bounds : Prop := lattice_norm_and_truncation_bounds → Weierstrass_shifted_analytic_bound

def scaled_floor_index_approximation : Prop :=
  ∀ (N H : ℕ) (ι : Type) [Fintype ι] (u : ι → Fin N → ℂ) (M ε : ℝ), 0 < ε → ε ≤ M →
    (∀ i, H * ∑ k, ‖u i k‖ ≤ M) → (5 * M / ε) ^ (2 * Fintype.card ι) < (H + 1 : ℝ) ^ N →
      ∃ b : Fin N → ℤ, b ≠ 0 ∧ (∀ k, |b k| ≤ H) ∧ ∀ i, ‖∑ k, (b k : ℂ) * u i k‖ ≤ ε

def exponential_bounds : Prop := dirichlet_kernel_interpolation → disk_analytic_bound → Weierstrass_shifted_analytic_bound → scaled_floor_index_approximation → linear_dependence_from_vanishing_derivatives

end valuation_height_bounds_4.main_result_and_hypothesis_chain
