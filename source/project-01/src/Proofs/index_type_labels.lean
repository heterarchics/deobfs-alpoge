import Proofs.tower_exp_approximation

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.E.diophantine_approximation_main_2
open entropy_decomposition_determinant MvPolynomial

abbrev index_type_v1 (ι φ : Type) (s : ℕ) : Type := ι ⊕ (Unit ⊕ (Fin s × φ) × Fin 4)
abbrev index_type_v2 (κ φ : Type) (s : ℕ) : Type := κ ⊕ (Fin s × φ) × Fin 2

section
variable {ι κ φ : Type} {s : ℕ}

def zero_label : index_type_v1 ι φ s := Sum.inr (Sum.inl ())
def nonzero_label (j : Fin s) (f : φ) (a : Fin 4) : index_type_v1 ι φ s := Sum.inr (Sum.inr ((j, f), a))

def count_bound_formula (n k : ℕ) : ℕ := 4 * (n + 1) * k ^ 2
def decay_rate_formula (k : ℕ) : ℝ := 1 / (40 * (k : ℝ) ^ 6)
def scaled_k_pow8 (k : ℕ) : ℕ := 1000 * k ^ 8
def four_times_k (k : ℕ) : ℕ := 4 * k
def sum_lo_sq_times (n k : ℕ) (τ : ι → ℝ) (l : ι) : ℕ := ⌈(count_bound_formula n k : ℝ) * τ l⌉₊
def max_poly_weight (w : ι → ℕ) (U : MvPolynomial ι ℤ) : ℕ := U.support.sup fun a => Finsupp.weight w a
def hom (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) : MvPolynomial (index_type_v1 ι φ s) ℤ :=
  ∑ a ∈ U.support, monomial (Finsupp.mapDomain Sum.inl a + Finsupp.single (zero_label : index_type_v1 ι φ s) (E - Finsupp.weight w a))
    (U.coeff a)
def node_scale_map (n k : ℕ) : ℝ := (1 / (count_bound_formula n k : ℝ) + decay_rate_formula k) / four_times_k k
def weight_vector_witt_vector_weight_filtration (n k : ℕ) (τ : ι → ℝ) (u : ℕ → φ → MvPolynomial ι ℤ) : index_type_v1 ι φ s → ℝ
  | Sum.inl l => sum_lo_sq_times n k τ l * node_scale_map n k
  | Sum.inr (Sum.inl _) => node_scale_map n k
  | Sum.inr (Sum.inr ((j, f), a)) => (![1 / (4 * (four_times_k k : ℝ)), max_poly_weight (sum_lo_sq_times n k τ) (u j f) * node_scale_map n k,
      (1 / 4 + decay_rate_formula k) / four_times_k k, (1 / (count_bound_formula n k : ℝ) + 2 * decay_rate_formula k) / four_times_k k] : Fin 4 → ℝ) a
def shifted_ratio (k : ℕ) (γ : ℕ → ℝ) (j : ℕ) : ℝ := (γ j + 1 / (2 * (k : ℝ))) / four_times_k k
def conditional_index (s : ℕ) (j : ℕ) (f : φ) : index_type_v1 ι φ s := if h : j < s then nonzero_label ⟨j, h⟩ f 0 else zero_label
def M' [Fintype φ] (s : ℕ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (M : ℤ) : ℤ := M * ∏ j : Fin s, ∏ f, eval z (u j f)

def log_scaled_ceil_bound (n k q : ℕ) (J : ℝ) : ℕ := ⌈J / ((count_bound_formula n k : ℝ) * Real.log q)⌉₊
def nat_log_eval (q : ℕ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (j : ℕ) (f : φ) : ℕ := Nat.log q (eval z (u j f)).toNat
def y' (n k q : ℕ) (J : ℝ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) : index_type_v1 ι φ s → ℤ
  | Sum.inl l => z l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr ((j, f), a)) =>
    (![eval z (u j f), (q : ℤ) ^ nat_log_eval q z u j f,
      ((q : ℤ) ^ log_scaled_ceil_bound n k q J * (q : ℤ) ^ (nat_log_eval q z u j f + 1)) % eval z (u j f),
      ((q : ℤ) ^ log_scaled_ceil_bound n k q J * (q : ℤ) ^ (nat_log_eval q z u j f + 1) -
        ((q : ℤ) ^ log_scaled_ceil_bound n k q J * (q : ℤ) ^ (nat_log_eval q z u j f + 1)) % eval z (u j f)) / eval z (u j f)] : Fin 4 → ℤ) a
def e' (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) : index_type_v1 ι φ s → ℕ
  | Sum.inl l => log_scaled_ceil_bound n k q J * sum_lo_sq_times n k τ l
  | Sum.inr (Sum.inl _) => log_scaled_ceil_bound n k q J
  | Sum.inr (Sum.inr ((j, f), a)) => (![nat_log_eval q z u j f, log_scaled_ceil_bound n k q J * max_poly_weight (sum_lo_sq_times n k τ) (u j f), nat_log_eval q z u j f + 1,
      log_scaled_ceil_bound n k q J + 1] : Fin 4 → ℕ) a
def system_polynomials_witt_vector_weight_filtration (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    index_type_v2 κ φ s → MvPolynomial (index_type_v1 ι φ s) ℤ
  | Sum.inl i => hom (sum_lo_sq_times n k τ) (max_poly_weight (sum_lo_sq_times n k τ) (ρ i)) (ρ i)
  | Sum.inr ((j, f), a) => (![hom (sum_lo_sq_times n k τ) (max_poly_weight (sum_lo_sq_times n k τ) (u j f)) (u j f) - X (nonzero_label j f 0) * X (nonzero_label j f 1),
      X (nonzero_label j f 2) * X zero_label + X (nonzero_label j f 3) * X (nonzero_label j f 0) - 1] : Fin 2 → MvPolynomial (index_type_v1 ι φ s) ℤ) a
end

end bounded_height_framework_2.E.diophantine_approximation_main_2
