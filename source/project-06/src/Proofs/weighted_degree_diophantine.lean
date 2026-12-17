import Proofs.witt_vector_reduction
import Proofs.support_weight_truncation

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_4
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField
open bounded_height_framework.E.diophantine_approximation_main_4 (index_type_v1 index_type_v2 zero_label nonzero_label count_bound_formula sum_lo_sq_times scaled_k_pow8 four_times_k node_scale_map weight_vector_witt_vector_weight_filtration shifted_ratio conditional_index log_scaled_ceil_bound)

section
variable {ι κ : Type} {s : ℕ}

def mv_poly_variable_map (u : ℕ → ι) : ℕ → Unit → MvPolynomial ι ℤ := fun j _ => X (u j)

def evaluation_with_poly_map (n k : ℕ) (τ : ι → ℝ) (u : ℕ → ι) : index_type_v1 ι Unit s → ℝ := weight_vector_witt_vector_weight_filtration n k τ (mv_poly_variable_map u)

def index_injection (s : ℕ) (j : ℕ) : index_type_v1 ι Unit s := conditional_index s j ()

def weighted_degree_shift_diophantine_approximation_main_9 {R : Type} [CommSemiring R] (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι R) : MvPolynomial (index_type_v1 ι Unit s) R :=
  ∑ a ∈ U.support, monomial (Finsupp.mapDomain Sum.inl a + Finsupp.single (zero_label : index_type_v1 ι Unit s) (E - Finsupp.weight w a))
    (U.coeff a)

def height_product_height_and_lattice_definitions {R : Type} [CommRing R] (n k : ℕ) (τ : ι → ℝ) (E : κ → ℕ) (ρ : κ → MvPolynomial ι R) (u : ℕ → ι) :
    index_type_v2 κ Unit s → MvPolynomial (index_type_v1 ι Unit s) R
  | Sum.inl i => weighted_degree_shift_diophantine_approximation_main_9 (sum_lo_sq_times n k τ) (E i) (ρ i)
  | Sum.inr ((j, f), a) => (![X (Sum.inl (u j)) - X (nonzero_label j f 0) * X (nonzero_label j f 1),
      X (nonzero_label j f 2) * X zero_label + X (nonzero_label j f 3) * X (nonzero_label j f 0) - 1] : Fin 2 → MvPolynomial (index_type_v1 ι Unit s) R) a
end

section Field
variable {F : Type} [Field F] [NumberField F] {ι κ : Type} {s : ℕ}

def finsupp_from_fin_function (q : ℕ) (x : 𝓞 F) : ℕ := Nat.log q ⌊house (x : F)⌋₊

def product_with_multiplier (s : ℕ) (z : ι → 𝓞 F) (u : ℕ → ι) (M : 𝓞 F) : 𝓞 F := M * ∏ j : Fin s, z (u j)

def algebraic_value_assignment (n k q : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (c : ℕ → 𝓞 F) : index_type_v1 ι Unit s → 𝓞 F
  | Sum.inl l => z l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr ((j, _), a)) => (![z (u j), (q : 𝓞 F) ^ finsupp_from_fin_function q (z (u j)),
      (q : 𝓞 F) ^ (log_scaled_ceil_bound n k q J + finsupp_from_fin_function q (z (u j)) + 1) - c j * z (u j), c j] : Fin 4 → 𝓞 F) a

def degree_bound_assignment (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) : index_type_v1 ι Unit s → ℕ
  | Sum.inl l => log_scaled_ceil_bound n k q J * sum_lo_sq_times n k τ l
  | Sum.inr (Sum.inl _) => log_scaled_ceil_bound n k q J
  | Sum.inr (Sum.inr ((j, _), a)) => (![finsupp_from_fin_function q (z (u j)), log_scaled_ceil_bound n k q J * sum_lo_sq_times n k τ (u j), finsupp_from_fin_function q (z (u j)) + 1,
      log_scaled_ceil_bound n k q J + 1] : Fin 4 → ℕ) a

def left_weight_function (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (i : κ) : ℕ :=
  (ρ i).support.sup fun a => Finsupp.weight (sum_lo_sq_times n k τ) a
end Field

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_4
