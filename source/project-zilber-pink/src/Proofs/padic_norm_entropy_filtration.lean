module

public import Proofs.entropy_height_complexity

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

def padic_valuation_bound_indexed_norm_entropy_fiber_3 (ℓ : ℕ) (m : ℤ) (T : (∀ v, X v) → ℚ) : Prop :=
  ∀ x, padicNorm ℓ (T x) ≤ (ℓ : ℚ) ^ (-m)

def minimal_log_sum_exp_bound (F : valuation_class_entropy_decomposition_determinant_3 P) (ℓ : ℕ) (G : ℝ) (T : (∀ v, X v) → ℚ) (y : V → P) : ℝ :=
  sInf {r | ∃ (J : ℕ) (t : Fin J → (∀ v, X v) → ℚ) (m : Fin J → ℤ),
    (∀ j, t j ≠ 0 ∧ padic_valuation_bound_indexed_norm_entropy_fiber_3 ℓ (m j) (t j)) ∧
    T = ∑ j, t j ∧ r = G * Real.log (∑ j, Real.exp ((F.val (approx_of_leq_R (t j) y) - m j) / G))}

def definable_x (F : valuation_class_entropy_decomposition_determinant_3 P) (ℓ : ℕ) (G : ℝ) (T : (∀ v, X v) → ℚ) (y : V → P) : ℝ :=
  sInf {r | ∃ n : ℕ, 0 < n ∧ r = minimal_log_sum_exp_bound F ℓ G (nat_poly_bound_growth_bound_predicates n T) y / n}

structure finite_cover_data (V : Type) where
  m : ℕ
  S : Fin m → Finset V
  n : Fin m → ℕ

def finite_cover_data.to_function (z : finite_cover_data V) : (V → ∀ i, Fin (z.n i + 1)) → ℚ :=
  indexed_mul (X := fun i _ => Fin (z.n i + 1)) fun i => of_finset_x (z.S i)

def cover_adjusted_inf_cost (F : valuation_class_entropy_decomposition_determinant_3 P) (ℓ : ℕ) (G : ℝ) (T : (∀ v, X v) → ℚ) (y : V → P) : ℝ :=
  sInf {r | ∃ z : finite_cover_data V, r = definable_x F ℓ G (proj_second_component T z.to_function) y - F.val (approx_of_leq_R z.to_function y)}

def chain_and_tails_property (F : valuation_class_entropy_decomposition_determinant_3 P) (ℓ : ℕ) (G : ℝ) (y : V → P) : Prop :=
  ∀ z : finite_cover_data V, F.val (approx_of_leq_R z.to_function y) ≤ definable_x F ℓ G z.to_function y

theorem finite_cover_data.nonzero_coeff_implies_total_nonzero (z : finite_cover_data V) : z.to_function ≠ 0 :=
  tensor_product_nonzero_entropy_decomposition_determinant fun _ => basis_element_nonzero_entropy_decomposition_determinant _

theorem finite_cover_data.filtration_element_integral (z : finite_cover_data V) : Integral z.to_function :=
  Integral.indexed_mul fun _ => basis_element_integral _

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
