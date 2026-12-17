import Proofs.admissible_approximation_framework

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.diophantine_approximation_main_5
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
  ∑ a ∈ U.support, monomial (Finsupp.mapDomain Sum.inl a + Finsupp.single (zero_label : index_type_v1 ι φ s)
      (E - Finsupp.weight w a))
    (U.coeff a)
def node_scale_map (n k : ℕ) : ℝ := (1 / (count_bound_formula n k : ℝ) + decay_rate_formula k) / four_times_k k
def weight_vector_witt_vector_weight_filtration (n k : ℕ) (τ : ι → ℝ) (u : ℕ → φ → MvPolynomial ι ℤ) : index_type_v1 ι φ s → ℝ
  | Sum.inl l => sum_lo_sq_times n k τ l * node_scale_map n k
  | Sum.inr (Sum.inl _) => node_scale_map n k
  | Sum.inr (Sum.inr ((j, f), a)) => (![1 / (4 * (four_times_k k : ℝ)), max_poly_weight (sum_lo_sq_times n k τ) (u j f) * node_scale_map n k,
      (1 / 4 + decay_rate_formula k) / four_times_k k, (1 / (count_bound_formula n k : ℝ) + 2 * decay_rate_formula k) / four_times_k k] : Fin 4 → ℝ) a
def shifted_ratio (k : ℕ) (γ : ℕ → ℝ) (j : ℕ) : ℝ := (γ j + 1 / (2 * (k : ℝ))) / four_times_k k
def variable_index_mapping (s : ℕ) (j : ℕ) (f : φ) : index_type_v1 ι φ s := if h : j < s then nonzero_label ⟨j, h⟩ f 0 else zero_label

def log_scaled_ceil_bound (n k q : ℕ) (J : ℝ) : ℕ := ⌈J / ((count_bound_formula n k : ℝ) * Real.log q)⌉₊
def generic_polynomial_assignment (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    index_type_v2 κ φ s → MvPolynomial (index_type_v1 ι φ s) ℤ
  | Sum.inl i => hom (sum_lo_sq_times n k τ) (max_poly_weight (sum_lo_sq_times n k τ) (ρ i)) (ρ i)
  | Sum.inr ((j, f), a) => (![hom (sum_lo_sq_times n k τ) (max_poly_weight (sum_lo_sq_times n k τ) (u j f)) (u j f) - X (nonzero_label j f 0) * X
                             (nonzero_label j f 1),
      X (nonzero_label j f 2) * X zero_label + X (nonzero_label j f 3) * X (nonzero_label j f 0) - 1] : Fin 2 → MvPolynomial (index_type_v1 ι φ s) ℤ) a
end

end bounded_height_framework.E.diophantine_approximation_main_5

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.diophantine_approximation_main_5
open entropy_decomposition_determinant MvPolynomial

def bound_existence_proposition : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  Fintype.card (index_type_v1 ι φ s) ≤ scaled_k_pow8 k ∧ Fintype.card (index_type_v2 κ φ s) ≤ scaled_k_pow8 k ∧ Fintype.card φ ≤ scaled_k_pow8 k ∧ n ≤
      scaled_k_pow8 k ∧ s ≤ scaled_k_pow8 k ∧
    k < scaled_k_pow8 k ∧ 1 ≤ k

end bounded_height_framework.E.diophantine_approximation_main_5

end

end

namespace bounded_height_framework.E.diophantine_approximation_main_5

theorem bounding_constant_existence_2 : bound_existence_proposition := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hsk
  have hk : 1 ≤ k := by omega
  have h_is_integral_5 : k ^ 2 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have h12 : k ≤ k ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left k hk
  have hs_mem : s * Fintype.card φ ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul hsk hφ
  simp only [scaled_k_pow8, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hk⟩ <;> nlinarith

end bounded_height_framework.E.diophantine_approximation_main_5

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.diophantine_approximation_main_5
open entropy_decomposition_determinant MvPolynomial

namespace valuation_degree_coefficient_bounds

theorem formula_count_bound_decay_rate (n k : ℕ) : (count_bound_formula n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  simp [count_bound_formula]

theorem weight_bound_n_plus_one_times_k_sq {ι : Type} (n k : ℕ) (τ : ι → ℝ) (l : ι) (h : τ l ≤ 1 / 4) : sum_lo_sq_times n k τ l ≤
    (n + 1) * k ^ 2 := by
  unfold sum_lo_sq_times
  rw [Nat.ceil_le, formula_count_bound_decay_rate]
  push_cast
  have : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith

end valuation_degree_coefficient_bounds

end bounded_height_framework.E.diophantine_approximation_main_5

end

end
