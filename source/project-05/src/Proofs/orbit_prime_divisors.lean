module
public import Proofs.algebraic_height_bounds_4
public import Proofs.exact_period_orbit
public import Proofs.first_vanishing_index

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.algebraic_height_bounds

open NumberField IsDedekindDomain Module MvPolynomial diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding rigid_pair

section Field

variable {F : Type} [Field F] {d : ℕ}

def bounded_form_condition [NumberField F] (g : ℕ) (f : rigid_pair F d) : Prop :=
  d ≤ g ∧ ∀ e, mv_poly_height_bounded_by g (f.form e)

def irreducible_factor_coprime_condition (f : rigid_pair F d) (β : F) (i : ℕ) (P : Polynomial F) : Prop :=
  P.Monic ∧ P.Separable ∧ P ∣ specialized_aeval (f.difference_polynomial_resultant_iteration β i) ∧
    ∀ s < i, IsCoprime P (specialized_aeval (f.difference_polynomial_resultant_iteration β s))

end Field

def orbit_prime_divisor_existence (F : Type) [Field F] [NumberField F] (g n₀ : ℕ) : Prop :=
  ∀ (d : ℕ) (f : rigid_pair F d) (α : Fin 2 → F) (β : F), 2 ≤ d → bounded_form_condition g f → ht β ≤ g →
    α ≠ 0 → ¬ f.has_degenerate_pair α → f.has_eigenvector_condition β →
      ∀ n ≥ n₀, ∃ v, f.first_good_approximation_step α β n v

def orbit_prime_divisor_with_coprime (F : Type) [Field F] [NumberField F] (g n₀ : ℕ) : Prop :=
  ∀ (d : ℕ) (f : rigid_pair F d) (α : Fin 2 → F) (β : F), 2 ≤ d → bounded_form_condition g f → ht β ≤ g →
    α ≠ 0 → ¬ f.has_degenerate_pair α → f.infinitely_many_simple_roots β →
      ∀ n ≥ n₀, ∃ v, f.first_good_approximation_step α β n v ∧ valuation_dominates_beta_strict v β (f.iterate_apply α n)

def uniform_bound_orbit_prime (F : Type) [Field F] [NumberField F] (B : ℕ → ℕ) : Prop :=
  ∀ g, finrank ℚ F ≤ g → orbit_prime_divisor_existence F g (B g)

def uniform_bound_orbit_prime_coprime (F : Type) [Field F] [NumberField F] (B : ℕ → ℕ) : Prop :=
  ∀ g, finrank ℚ F ≤ g → orbit_prime_divisor_with_coprime F g (B g)

def global_uniform_bound_algebraic_height_bounds_2 (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F], number_field_bounded_by g F →
    orbit_prime_divisor_existence F g (B g) ∧ orbit_prime_divisor_with_coprime F g (B g)

def integer_orbit_new_prime_divisor (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (f : Polynomial ℤ) (α : ℤ), int_poly_bounded_by g f → 2 ≤ f.natDegree →
    (∀ c : ℤ, f ≠ Polynomial.C c * Polynomial.X ^ f.natDegree) →
    (Set.range fun n : ℕ => (fun t => f.eval t)^[n] α).Infinite →
    ∀ n ≥ B g, ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ (fun t => f.eval t)^[n] α ∧
      ∀ m < n, (fun t => f.eval t)^[m] α ≠ 0 → ¬ (p : ℤ) ∣ (fun t => f.eval t)^[m] α

def derived_bound_function_at_nine (A : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ := iterate_power (iterated_99_composition (iterated_99_composition (four_arg_sum_bound A))) 9

def homogeneous_height_bound : Prop :=
  ∀ (g n : ℕ) (F : Type) [Field F] [NumberField F] (P : MvPolynomial (Fin 2) F),
    P.IsHomogeneous n → mv_poly_height_bounded_by g P → poly_height_bounded_by g (specialized_aeval P)

def coefficient_decomposition_property (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (d : ℕ) (f : rigid_pair F d), 1 ≤ d →
    bounded_form_condition g f → ∃ q : Fin 2 × Fin 2 → MvPolynomial (Fin 2) F,
      (∀ a, (q a).IsHomogeneous (d - 1) ∧ mv_poly_height_bounded_by (G g) (q a)) ∧
        ∀ k, ∑ j, q (k, j) * f.form j = X k ^ (d - 1 + d)

def lift_preserves_decomposition : Prop :=
  ∀ G G', Lift G G' → homogeneous_height_bound → height_bounded_bezout_coefficients G → coefficient_decomposition_property G'

def height_lower_bound_algebraic_height_bounds_2 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (d : ℕ) (f : rigid_pair F d), 1 ≤ d →
    bounded_form_condition g f → ∀ x : Fin 2 → F, d * normalized_log_height_resultant_iteration x ≤ normalized_log_height_resultant_iteration (f.apply x) + G g

def lift_preserves_height_bound_algebraic_height_bounds_2_4 : Prop :=
  ∀ G G', Lift G G' → mul_height_bound_log_inequality → coefficient_decomposition_property G → height_lower_bound_algebraic_height_bounds_2 G'

def height_sum_bound_algebraic_height_bounds_2_3 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (d : ℕ) (f : rigid_pair F d) (α : Fin 2 → F),
    finrank ℚ F ≤ g → 2 ≤ d → bounded_form_condition g f → α ≠ 0 → ¬ f.has_degenerate_pair α → ∀ N : ℕ,
      ∑ m ∈ Finset.range N, normalized_log_height_resultant_iteration (f.iterate_apply α m) ≤ normalized_log_height_resultant_iteration (f.iterate_apply α N) + N * G g ∧
        (G g ≤ N → (2 : ℝ) ^ (N - G g) ≤ normalized_log_height_resultant_iteration (f.iterate_apply α N))

def lift_preserves_sum_bound_algebraic_height_bounds_2_2 : Prop := ∀ G G', Lift G G' → height_lower_bound_algebraic_height_bounds_2 G → bounded_log_height_encard G → height_sum_bound_algebraic_height_bounds_2_3 G'

def finite_exceptional_set_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : ℕ → Fin 2 → F) (β : F) (N : ℕ),
    ∃ T : Finset (HeightOneSpectrum (𝓞 F)),
      sum_log_abs_norm_valuation_height_bounds_5 T ≤ ∑ m ∈ Finset.range N, normalized_log_height_resultant_iteration (x m) + N * (ht β + 1) ∧
        ∀ v ∉ T, ∀ m < N, x m 0 ≠ β * x m 1 → ¬ ideal_supported_on_set v β (x m)

def surj_dynamics_finite_fixed_points : Prop :=
  ∀ (P : Type) (Φ : P → P) (β : P), Function.Surjective Φ →
    (∀ y₁ y₂ y₃, exact_period_orbit_growth.phi_injective_at Φ y₁ → exact_period_orbit_growth.phi_injective_at Φ y₂ →
      exact_period_orbit_growth.phi_injective_at Φ y₃ → y₁ ≠ y₂ → y₁ ≠ y₃ → y₂ ≠ y₃ → False) →
    (∃ γ, Φ^[2] γ = β ∧ γ ≠ β) → ∀ D : ℕ, ∃ i ≤ D + 4, ∃ S : Finset P,
      (∀ p ∈ S, exact_period_orbit_growth.exact_period_orbit Φ β i p) ∧ D ≤ S.card

def number_field_polynomial_factor_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : rigid_pair F d) (β : F), 2 ≤ d →
    f.has_eigenvector_condition β → ∃ i ≤ 10, ∃ P : Polynomial F, 5 ≤ P.natDegree ∧ irreducible_factor_coprime_condition f β i P

def main_implication_4 : Prop := surj_dynamics_finite_fixed_points → number_field_polynomial_factor_bound

def algebraic_closure_nonvanishing : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : rigid_pair F d) (β : F), 2 ≤ d →
    f.infinitely_many_simple_roots β → ∀ i : ℕ, ∃ x : Fin 2 → AlgebraicClosure F, x ≠ 0 ∧
      f.simple_root_condition_resultant_iteration β i x ∧ ∀ s < i, aeval x (f.difference_polynomial_resultant_iteration β s) ≠ 0

def large_fiber_in_algebraic_closure : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : rigid_pair F d) (β : F), 2 ≤ d →
    f.infinitely_many_simple_roots β → ∃ i ≤ 8 * d + 12, ∃ s : Finset (AlgebraicClosure F),
      8 ≤ s.card ∧ ∀ a ∈ s, f.simple_root_at_index β i a

def closure_to_large_fiber_implication : Prop := algebraic_closure_nonvanishing → large_fiber_in_algebraic_closure

def coprime_factorization_from_fiber : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : rigid_pair F d) (β : F) (i : ℕ)
    (s : Finset (AlgebraicClosure F)), s.Nonempty → (∀ a ∈ s, f.simple_root_at_index β i a) →
      ∃ P Q : Polynomial F, s.card ≤ P.natDegree ∧ irreducible_factor_coprime_condition f β i P ∧
        specialized_aeval (f.difference_polynomial_resultant_iteration β i) = P * Q ∧ IsCoprime P Q

def resultant_nonvanishing : Prop :=
  ∀ (F : Type) [Field F] (d : ℕ) (f : rigid_pair F d) (β : F) (i : ℕ), 1 ≤ d →
    specialized_aeval (f.difference_polynomial_resultant_iteration β i) ≠ 0

def height_bound_on_resultants (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (d : ℕ) (f : rigid_pair F d) (β : F) (i : ℕ),
    bounded_form_condition g f → ht β ≤ g → i ≤ g →
      poly_height_bounded_by (G g) (specialized_aeval (f.difference_polynomial_resultant_iteration β i)) ∧ poly_height_bounded_by (G g) (specialized_aeval (f.iterated_polynomial_substitution_resultant_iteration i 1))

def lift_preserves_height_bound_algebraic_height_bounds_2_5 : Prop :=
  ∀ G G', level_relation 1 G G' → homogeneous_height_bound → height_bounded_polynomial_substitution G → height_bound_on_resultants G'

def valuation_bound_on_polynomial_eval (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (d : ℕ) (f : rigid_pair F d) (β : F) (i : ℕ)
    (P : Polynomial F), 1 ≤ d → bounded_form_condition g f → ht β ≤ g → i ≤ g → irreducible_factor_coprime_condition f β i P →
      poly_height_bounded_by (G g) P ∧ ∃ S : Finset (HeightOneSpectrum (𝓞 F)), sum_log_abs_norm_valuation_height_bounds_5 S ≤ G g ∧
        ∀ v ∉ S, ∀ a : F, v.valuation F a ≤ 1 → v.valuation F (P.eval a) < 1 →
          ideal_supported_on_set v β (f.apply^[i] ![a, 1]) ∧ ∀ s < i, ¬ ideal_supported_on_set v β (f.apply^[s] ![a, 1])

def lift_preserves_valuation_bound_algebraic_height_bounds_2_2 : Prop :=
  ∀ G G', Lift G G' → finite_exceptional_set_for_heights_algebraic_height_bounds_2_3 → resultant_nonvanishing → height_bound_on_resultants G → height_bounded_factor G →
    height_bounded_coprime_coefficients G → height_bounded_quotient G → valuation_bound_on_polynomial_eval G'

def minimal_valuation_from_coprime_factor (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (d : ℕ) (f : rigid_pair F d) (β : F) (i : ℕ)
    (P Q : Polynomial F), 1 ≤ d → bounded_form_condition g f → ht β ≤ g → i ≤ g → P.Monic →
      specialized_aeval (f.difference_polynomial_resultant_iteration β i) = P * Q → IsCoprime P Q →
      ∃ S : Finset (HeightOneSpectrum (𝓞 F)), sum_log_abs_norm_valuation_height_bounds_5 S ≤ G g ∧
        ∀ v ∉ S, ∀ a : F, v.valuation F a ≤ 1 → v.valuation F (P.eval a) < 1 →
          (∀ y : F, v.valuation F y < 1 → v.valuation F y ≤ v.valuation F (P.eval a)) →
            valuation_dominates_beta_strict v β (f.apply^[i] ![a, 1])

def lift_preserves_minimal_valuation_algebraic_height_bounds_2_3 : Prop :=
  ∀ G G', Lift G G' → finite_exceptional_set_for_heights_algebraic_height_bounds_2_3 → resultant_nonvanishing → height_bound_on_resultants G → height_bounded_factor G →
    height_bounded_coprime_coefficients G → height_bounded_quotient G → minimal_valuation_from_coprime_factor G'

def height_inequality_for_separable_polynomials (F : Type) [Field F] [NumberField F] (G : ℕ → ℕ) (g₀ : ℕ) : Prop :=
  ∀ (g : ℕ) (P : Polynomial F), g₀ ≤ g → poly_height_bounded_by g P → P.Separable → ∀ x : F,
    P.eval x ≠ 0 → ((P.natDegree : ℝ) - 3) * ht x ≤ count_roots_mod_n P x + G g ∧
      ((P.natDegree : ℝ) - 6) * ht x ≤ minimal_valuation_sum P x + G g

def lift_preserves_height_inequality_algebraic_height_bounds_2_3 : Prop :=
  ∀ G G', Lift G G' → height_bound_polynomial_evaluation_algebraic_height_bounds_2_2 → ∀ (F : Type) [Field F] [NumberField F] (g₀ : ℕ),
    univariate_bogomolny_bound F G g₀ → height_inequality_for_separable_polynomials F G' g₀

def lift_implies_algebraic_height_bounds_2_2 : Prop :=
  ∀ G G', Lift G G' → height_bound_from_minimal_polynomial → finite_exceptional_set_bound → number_field_polynomial_factor_bound → height_sum_bound_algebraic_height_bounds_2_3 G →
    valuation_bound_on_polynomial_eval G → ∀ (g : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g →
      height_inequality_for_separable_polynomials F G g → orbit_prime_divisor_existence F g (G' g)

def lift_implies_algebraic_height_bounds_2_3 : Prop :=
  ∀ G G', Lift G G' → height_bound_from_minimal_polynomial → finite_exceptional_set_bound → large_fiber_in_algebraic_closure → coprime_factorization_from_fiber →
    height_sum_bound_algebraic_height_bounds_2_3 G → valuation_bound_on_polynomial_eval G → minimal_valuation_from_coprime_factor G →
      ∀ (g : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g →
        height_inequality_for_separable_polynomials F G g → orbit_prime_divisor_with_coprime F g (G' g)

def implies_algebraic_height_bounds_2 : Prop :=
  ∀ B, height_rational_characterization_algebraic_height_bounds_2_2 → uniform_bound_orbit_prime ℚ B → integer_orbit_new_prime_divisor B

end valuation_height_bounds_4.algebraic_height_bounds
