import Proofs.schmidt_cscheme_reduction
import Proofs.witt_vector_frobenius_4
import Proofs.minkowski_reduced_basis
import Proofs.basis_index_decay_formula

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField
open bounded_height_framework.E.diophantine_approximation_main_5 (index_type_v1 index_type_v2 zero_label nonzero_label count_bound_formula sum_lo_sq_times scaled_k_pow8 four_times_k node_scale_map weight_vector_witt_vector_weight_filtration shifted_ratio variable_index_mapping log_scaled_ceil_bound)

section
variable {ι κ : Type} {s : ℕ}

def mv_poly_variable_map (u : ℕ → ι) : ℕ → Unit → MvPolynomial ι ℤ := fun j _ => X (u j)

def evaluation_with_poly_map (n k : ℕ) (τ : ι → ℝ) (u : ℕ → ι) : index_type_v1 ι Unit s → ℝ := weight_vector_witt_vector_weight_filtration n k τ (mv_poly_variable_map u)

def index_injection (s : ℕ) (j : ℕ) : index_type_v1 ι Unit s := variable_index_mapping s j ()

def weighted_homogenization_diophantine_approximation_main_9 {R : Type} [CommSemiring R] (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι R) :
    MvPolynomial (index_type_v1 ι Unit s) R :=
  ∑ a ∈ U.support, monomial (Finsupp.mapDomain Sum.inl a + Finsupp.single (zero_label : index_type_v1 ι Unit s)
      (E - Finsupp.weight w a))
    (U.coeff a)

def generator_assignment {R : Type} [CommRing R] (n k : ℕ) (τ : ι → ℝ) (E : κ → ℕ) (ρ : κ → MvPolynomial ι R)
    (u : ℕ → ι) :
    index_type_v2 κ Unit s → MvPolynomial (index_type_v1 ι Unit s) R
  | Sum.inl i => weighted_homogenization_diophantine_approximation_main_9 (sum_lo_sq_times n k τ) (E i) (ρ i)
  | Sum.inr ((j, f), a) => (![X (Sum.inl (u j)) - X (nonzero_label j f 0) * X (nonzero_label j f 1),
      X (nonzero_label j f 2) * X zero_label + X (nonzero_label j f 3) * X (nonzero_label j f 0) - 1] : Fin 2 →
          MvPolynomial (index_type_v1 ι Unit s) R) a
end

section Field
variable {F : Type} [Field F] [NumberField F] {ι κ : Type} {s : ℕ}

def degree_bound_polynomial_unit_cancellation (q : ℕ) (x : 𝓞 F) : ℕ := Nat.log q ⌊house (x : F)⌋₊

def product_with_multiplier (s : ℕ) (z : ι → 𝓞 F) (u : ℕ → ι) (M : 𝓞 F) : 𝓞 F := M * ∏ j : Fin s, z (u j)

def algebraic_value_assignment (n k q : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (c : ℕ → 𝓞 F) : index_type_v1 ι Unit s → 𝓞 F
  | Sum.inl l => z l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr ((j, _), a)) => (![z (u j), (q : 𝓞 F) ^ degree_bound_polynomial_unit_cancellation q (z (u j)),
      (q : 𝓞 F) ^ (log_scaled_ceil_bound n k q J + degree_bound_polynomial_unit_cancellation q (z (u j)) + 1) - c j * z (u j), c j] : Fin 4 → 𝓞 F) a

def degree_weight_assignment (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) : index_type_v1 ι Unit s → ℕ
  | Sum.inl l => log_scaled_ceil_bound n k q J * sum_lo_sq_times n k τ l
  | Sum.inr (Sum.inl _) => log_scaled_ceil_bound n k q J
  | Sum.inr (Sum.inr ((j, _), a)) => (![degree_bound_polynomial_unit_cancellation q (z (u j)), log_scaled_ceil_bound n k q J * sum_lo_sq_times n k τ (u j),
                                       degree_bound_polynomial_unit_cancellation q (z (u j)) + 1,
      log_scaled_ceil_bound n k q J + 1] : Fin 4 → ℕ) a

def left_weight_function (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (i : κ) : ℕ :=
  (ρ i).support.sup fun a => Finsupp.weight (sum_lo_sq_times n k τ) a
end Field

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5

end

end

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField
open bounded_height_framework.height_bound_monomial_system (log_house)
open bounded_height_framework.E.diophantine_approximation_main_5 (index_type_v1 index_type_v2 zero_label nonzero_label count_bound_formula sum_lo_sq_times scaled_k_pow8 four_times_k node_scale_map weight_vector_witt_vector_weight_filtration shifted_ratio variable_index_mapping log_scaled_ceil_bound)

def aux_diameter_fn (F : Type) [Field F] [NumberField F] : ℝ :=
  2 * (Module.finrank ℚ F : ℝ) ^ 2 * Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F)

def approximation_existence_statement_diophantine_approximation_main_9 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a u : 𝓞 F), u ≠ 0 →
    ∃ c : 𝓞 F, ∀ w : InfinitePlace F, w ((a - c * u : 𝓞 F) : F) ≤ aux_diameter_fn F * w (u : F)

def valuation_degree_coefficient_bounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι] (n s k : ℕ),
  Fintype.card ι ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), 0 < J →
    (∀ l, log_house (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (normalized_norm (z (u j)) / J)) →
    M ≠ 0 → normalized_norm M ≤ k * J →
  (∀ l, 0 ≤ τ l) ∧ (∀ l, 0 ≤ evaluation_with_poly_map (s := s) n k τ u l ∧ evaluation_with_poly_map (s := s) n k τ u l ≤ 1 / 4) ∧
  (∀ j < s, g j ≤ scaled_k_pow8 k ∧ z (u j) ≠ 0 ∧ z (u j) ∣ product_with_multiplier s z u M ∧ normalized_norm (z (u j)) ≤ four_times_k k * J / 4 ∧
    0 ≤ shifted_ratio k γ j ∧ shifted_ratio k γ j + 1 / (scaled_k_pow8 k : ℝ) ≤ g j * (normalized_norm (z (u j)) / (four_times_k k * J)) ∧ γ j ≤
        (k : ℝ) ^ 2 / 4) ∧
  product_with_multiplier s z u M ≠ 0 ∧ normalized_norm (product_with_multiplier s z u M) ≤ scaled_k_pow8 k * (four_times_k k * J)

def parametrization_helper_property : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ]
    (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (diophantine_condition Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ)
    (c : ℕ → 𝓞 F), 0 < J → Q' + 1 ≤ diophantine_condition → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ i, bounded_polynomial_condition_algebraic_number_theory_minkowski_3 k diophantine_condition J (ρ i) ∧ eval z (ρ i) = 0) → q.Prime →
  (∀ i : index_type_v2 κ Unit s, bounded_polynomial_condition_algebraic_number_theory_minkowski_3 (scaled_k_pow8 k) Q' (four_times_k k * J) (generator_assignment n k τ (left_weight_function n k τ ρ) ρ u i) ∧
    aeval (fun l => (algebraic_value_assignment n k q J z u c l : F) / (q : F) ^ degree_weight_assignment n k q J τ z u l)
        (generator_assignment n k τ (left_weight_function n k τ ρ) ρ u i) = 0) ∧
  ∀ j < s, algebraic_value_assignment n k q J z u c (index_injection (ι := ι) s j) = z (u j)

def ring_homomorphism_compatibility_property : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ]
    (n s k : ℕ)
  (τ : ι → ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (R : Type) [CommRing R] (σ : 𝓞 F →+* R),
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ i, (ρ i).totalDegree ≤ k) →
  (∀ i : index_type_v2 κ Unit s, MvPolynomial.map σ (generator_assignment n k τ (left_weight_function n k τ ρ) ρ u i) =
      generator_assignment n k τ (left_weight_function n k τ ρ) (fun i => MvPolynomial.map σ (ρ i)) u i) ∧
  ∀ i, (MvPolynomial.map σ (ρ i)).totalDegree ≤ k ∧
    (∀ a ∈ (MvPolynomial.map σ (ρ i)).support, Finsupp.weight (sum_lo_sq_times n k τ) a ≤ left_weight_function n k τ ρ i) ∧
    left_weight_function n k τ ρ i ≤ (n + 1) * k ^ 3

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5

end

end

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open bounded_height_framework.E.diophantine_approximation_main_5 (index_type_v1 index_type_v2 zero_label nonzero_label count_bound_formula sum_lo_sq_times scaled_k_pow8 four_times_k node_scale_map weight_vector_witt_vector_weight_filtration shifted_ratio variable_index_mapping log_scaled_ceil_bound)

def transfer_property_mod_p_diophantine_approximation_main_9_2 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (τ : ι → ℝ) (γ : ℕ → ℝ) (u : ℕ → ι) (g : ℕ → ℕ) (p : ℕ) [Fact p.Prime]
      (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p))
    (E : κ → ℕ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
        (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j ≤ (k : ℝ) ^ 2 / 4) →
    (∀ i, (ρ i).totalDegree ≤ k ∧ (∀ a ∈ (ρ i).support, Finsupp.weight (sum_lo_sq_times n k τ) a ≤ E i) ∧
      E i ≤ (n + 1) * k ^ 3) →
  ∀ (m : witt_vector_over_Zp p) (z' : index_type_v1 ι Unit s → witt_vector_over_Zp p), m * z' zero_label = 1 →
    p_adic_vanishing_condition p n s (scaled_k_pow8 k) z' (generator_assignment n k τ E ρ u) (index_injection s) g (evaluation_with_poly_map n k τ u) (shifted_ratio k γ) →
    p_adic_vanishing_condition p n s k (fun l => m ^ sum_lo_sq_times n k τ l * z' (Sum.inl l)) ρ u g τ γ

def coprime_implies_unit_mod_p_diophantine_approximation_main_9_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (q : ℕ), q.Coprime p → IsUnit ((q : ℕ) : witt_vector_over_Zp p)

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5

end

end

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField
open bounded_height_framework.height_bound_monomial_system (log_house)
open bounded_height_framework.E.diophantine_approximation_main_5 (index_type_v1 index_type_v2 zero_label nonzero_label count_bound_formula sum_lo_sq_times scaled_k_pow8 four_times_k node_scale_map weight_vector_witt_vector_weight_filtration shifted_ratio variable_index_mapping log_scaled_ceil_bound)

theorem implies_diophantine_approximation_main_9_2 (h : division_approximation_property_algebraic_number_theory_minkowski) : approximation_existence_statement_diophantine_approximation_main_9 :=
  fun F _ _ a u hu => h F a u hu

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5

end

end
