module
public import Proofs.field_galois_approx
public import Proofs.weighted_prime_exception_bound
public import Proofs.projective_distance_sieve
public import Proofs.zeta_frobenius_convergence
public import Proofs.projection_orth_decomp
public import Proofs.lift_construction_height_bound
public import Proofs.projective_rat_approx

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem rational_approximation_distance_bound (w : main_construction_data_additive_combinatorics_sieve L) (ω : prime_weight_structure) {S δ : ℝ} (hS : 100 ≤ S) (hω : w.tendsto_to_zero_transverse_tendsto ω)
    (hc : w.supported_by_K_only ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {k : ℕ}
    (parameterized_level_map : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (det_bound_divisibility : ∀ v, (parameterized_level_map v).det = 1)
    (hap : Pairwise fun v v' => parameterized_level_map v 0 0 * parameterized_level_map v' 0 1 - parameterized_level_map v 0 1 * parameterized_level_map v' 0 0 ≠ 0) {Hn : ℕ}
    (hH : ∀ v i j, NumberField.house ((parameterized_level_map v i j : 𝓞 L) : L) ≤ Hn) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, parameterized_level_map v 0 0 * (p.1 : 𝓞 L) + parameterized_level_map v 0 1 * (p.2 : 𝓞 L) ≠ 0)
    (term_odirzr : 1 ≤ Hn) (nonvanishing_log_representation : Real.log Hn ≤ S) (h_approx_bound_24 : ht p ≤ Real.log Hn) {y : Fin k → w.W.M.F} {R : ℝ}
    {B : Fin k → ℝ} (hy : ∀ v, w.IsRat (y v) R (B v)) (hρ : (k : ℝ) * (R + 3) ≤ S) (hB : ∑ v, B v ≤ S)
    (hΛ : S ^ 20 ≤ ω.Λ) :
    ∃ x, w.IsRat x (k * (R + 3) + 2 * k)
        (∑ v, B v + 4 * w.supported_by_K_only * (k * (R + 3)) ^ 2 * Real.log (2 * Hn * (k * (R + 3)))) ∧
      ω.weight_exception_sum_bound δ fun P => ∀ hP : P ∈ w.multiplicative_submultiplicative, ∀ nd : Fin k → OnePoint (algebraic_closure_zmod P), Function.Injective nd →
        (∀ v, linear_form_apply_field_galois_approximation (w.ι P hP) (parameterized_level_map v) (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 (nd v)) = 0) → ∀ s : OnePoint (algebraic_closure_zmod P), s ∉ Set.range nd →
        (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 s).1 * (p.2 : algebraic_closure_zmod P) = (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 s).2 * (p.1 : algebraic_closure_zmod P) → ∀ z : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F,
          dist (w.residual_map P x) (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z s) ≤
            ∑ v, dist (w.residual_map P (y v)) (z (nd v)) + 2 * k + δ + |∑ v, (z (nd v)).step_mean| := by
  exact log_polynomial_ratio_bounds.rat_approximation_with_projective_constraints w ω hS hω hc hδ hδ₁ parameterized_level_map det_bound_divisibility hap hH hp hoff term_odirzr nonvanishing_log_representation h_approx_bound_24 hy hρ hB
    hΛ

end additive_combinatorics_sieve.Field.field_galois_approximation
