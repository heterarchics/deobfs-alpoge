import Proofs.diophantine_height_bounds_2

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_3
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField
open bounded_height_framework.E.diophantine_approximation_main_3 (index_type_v1 index_type_v2 zero_label nonzero_label count_bound_formula decay_rate_formula entropy_bound_function scaled_k_pow8 four_times_k node_scale_map main_approximation_holds shifted_ratio conditional_index log_scaled_ceil_bound)

namespace normalized_cone_evaluation

section Hom
variable {ι : Type} {s : ℕ}

theorem aeval_monomial_weighted {R A : Type} [CommSemiring R] [CommSemiring A] [Algebra R A] (x : ι → A) (T : A)
    (w : ι → ℕ) (a : ι →₀ ℕ) (c : R) :
    aeval (fun i => x i * T ^ w i) (monomial a c) = aeval x (monomial a c) * T ^ Finsupp.weight w a := by
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod, Finsupp.weight_apply, Finsupp.sum]
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, smul_eq_mul]
  rw [Finset.prod_pow_eq_pow_sum]
  have hs : ∑ i ∈ a.support, w i * a i = ∑ i ∈ a.support, a i * w i :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hs]
  ring

theorem weighted_split_formula {R : Type} [CommSemiring R] (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι R) :
    alpha_adjoint_commute (s := s) w E U = ∑ a ∈ U.support,
      rename Sum.inl (monomial a (U.coeff a)) * X (zero_label : index_type_v1 ι Unit s) ^ (E - Finsupp.weight w a) := by
  unfold alpha_adjoint_commute
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [rename_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one]

theorem weighted_split_evaluation {R A : Type} [CommSemiring R] [CommSemiring A] [Algebra R A] (w : ι → ℕ) (E : ℕ)
    (U : MvPolynomial ι R) (x : index_type_v1 ι Unit s → A) (y : ι → A) (hx : ∀ i, x (Sum.inl i) = y i * x zero_label ^ w i)
    (hE : ∀ a ∈ U.support, Finsupp.weight w a ≤ E) :
    aeval x (alpha_adjoint_commute (s := s) w E U) = x zero_label ^ E * aeval y U := by
  have hxl : x ∘ Sum.inl = fun i => y i * x zero_label ^ w i := funext hx
  conv_rhs => rw [U.as_sum]
  rw [weighted_split_formula, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [map_mul, map_pow, aeval_X, aeval_rename, hxl, aeval_monomial_weighted, mul_assoc, ← pow_add,
    Nat.add_sub_cancel' (hE a ha), mul_comm]

end Hom

section Field
variable {F : Type} [Field F] [NumberField F] {ι κ : Type} {s : ℕ}

omit [NumberField F] in
theorem aeval_coeval_compatibility (z : ι → 𝓞 F) (U : MvPolynomial ι (𝓞 F)) :
    aeval (fun i => (z i : F)) U = ((eval z U : 𝓞 F) : F) := by
  have h := aeval_algebraMap_apply F z U
  rw [← coe_aeval_eq_eval]
  exact h

def pointwise_algebraic_independence_and_height_bound (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (c : ℕ → 𝓞 F) : index_type_v1 ι Unit s → F :=
  fun l => (algebraic_value_assignment n k q J z u c l : F) / (q : F) ^ degree_bound_assignment n k q J τ z u l

theorem normalized_cone_evaluation_at_distinguished (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (c : ℕ → 𝓞 F) :
    pointwise_algebraic_independence_and_height_bound (s := s) n k q J τ z u c zero_label = 1 / (q : F) ^ log_scaled_ceil_bound n k q J := by
  simp [pointwise_algebraic_independence_and_height_bound, algebraic_value_assignment, degree_bound_assignment, zero_label]

theorem normalized_recurrence_at_inl (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (c : ℕ → 𝓞 F) (l : ι) :
    pointwise_algebraic_independence_and_height_bound (s := s) n k q J τ z u c (Sum.inl l) =
      (z l : F) * pointwise_algebraic_independence_and_height_bound (s := s) n k q J τ z u c zero_label ^ entropy_bound_function n k τ l := by
  rw [normalized_cone_evaluation_at_distinguished, div_pow, one_pow, mul_one_div, ← pow_mul]
  rfl

theorem aeval_rho_polynomial_vanishes {n k q : ℕ} {J : ℝ} {τ : ι → ℝ} {z : ι → 𝓞 F} {u : ℕ → ι} {c : ℕ → 𝓞 F}
    {ρ : κ → MvPolynomial ι (𝓞 F)} (hρ : ∀ i, eval z (ρ i) = 0) (i : κ) :
    aeval (pointwise_algebraic_independence_and_height_bound (s := s) n k q J τ z u c) (alpha_adjoint_commute (s := s) (entropy_bound_function n k τ) (left_weight_function n k τ ρ i) (ρ i)) = 0 := by
  have hE : ∀ a ∈ (ρ i).support, Finsupp.weight (entropy_bound_function n k τ) a ≤ left_weight_function n k τ ρ i := fun a ha =>
    Finset.le_sup (f := fun a => Finsupp.weight (entropy_bound_function n k τ) a) ha
  rw [weighted_split_evaluation (entropy_bound_function n k τ) (left_weight_function n k τ ρ i) (ρ i) _ (fun l => (z l : F)) (normalized_recurrence_at_inl n k q J τ z u c) hE,
    aeval_coeval_compatibility, hρ i]
  simp

theorem aeval_variable_difference_vanishes {n k q : ℕ} {J : ℝ} {τ : ι → ℝ} {z : ι → 𝓞 F} {u : ℕ → ι} {c : ℕ → 𝓞 F}
    (hq : (q : F) ≠ 0) (j : Fin s) :
    aeval (pointwise_algebraic_independence_and_height_bound (s := s) n k q J τ z u c)
      (X (Sum.inl (u j)) - X (nonzero_label j () 0) * X (nonzero_label j () 1) : MvPolynomial (index_type_v1 ι Unit s) (𝓞 F)) = 0 := by
  rw [map_sub, map_mul, aeval_X, aeval_X, aeval_X]
  simp [pointwise_algebraic_independence_and_height_bound, algebraic_value_assignment, degree_bound_assignment, nonzero_label]
  field_simp
  ring

theorem aeval_quadratic_relation_vanishes {n k q : ℕ} {J : ℝ} {τ : ι → ℝ} {z : ι → 𝓞 F} {u : ℕ → ι} {c : ℕ → 𝓞 F}
    (hq : (q : F) ≠ 0) (j : Fin s) :
    aeval (pointwise_algebraic_independence_and_height_bound (s := s) n k q J τ z u c)
      (X (nonzero_label j () 2) * X zero_label + X (nonzero_label j () 3) * X (nonzero_label j () 0) - 1 : MvPolynomial (index_type_v1 ι Unit s) (𝓞 F)) = 0 := by
  rw [map_sub, map_add, map_mul, map_mul, aeval_X, aeval_X, aeval_X, aeval_X, map_one, normalized_cone_evaluation_at_distinguished]
  simp [pointwise_algebraic_independence_and_height_bound, algebraic_value_assignment, degree_bound_assignment, nonzero_label]
  field_simp
  ring

end Field

end normalized_cone_evaluation

open normalized_cone_evaluation in
theorem trivial_proposition_algebraic_vanishing : algebraic_evaluation_vanishing := by
  intro F _ _ ι κ n s k J z ρ u τ q c hq hρ
  have zero_character_bounded_denominator : (q : F) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  refine ⟨fun i => ?_, fun j hj => ?_⟩
  · change aeval (pointwise_algebraic_independence_and_height_bound n k q J τ z u c) (height_product_height_and_lattice_definitions n k τ (left_weight_function n k τ ρ) ρ u i) = 0
    rcases i with i | ⟨⟨j, f⟩, a⟩
    · exact aeval_rho_polynomial_vanishes hρ i
    · cases f
      fin_cases a
      · exact aeval_variable_difference_vanishes zero_character_bounded_denominator j
      · exact aeval_quadratic_relation_vanishes zero_character_bounded_denominator j
  · simp only [index_injection, conditional_index, hj, ↓reduceDIte]
    rfl

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_3
