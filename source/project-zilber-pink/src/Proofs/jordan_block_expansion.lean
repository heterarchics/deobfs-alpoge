module
public import Proofs.monotone_frobenius_valuation
public import Proofs.submodule_filtration_basis

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

abbrev spanning_communicator_condition (n : ℕ) : Type := ↥(Finset.piAntidiag (Finset.univ : Finset (Fin 3)) n)
def matrix_to_mv_poly_matrix (g : Matrix (Fin 3) (Fin 3) K) (n : ℕ) : Matrix (spanning_communicator_condition n) (spanning_communicator_condition n) K := fun m m' =>
  (∏ r, (∑ i, MvPolynomial.C (g r i) * MvPolynomial.X i) ^ m'.1 r : MvPolynomial (Fin 3) K).coeff
    (Finsupp.equivFunOnFinite.symm m.1)
def sub_matrix_from_step (g : Matrix (Fin 3) (Fin 3) K) (z : M.F) (R n : ℕ) : M.Sub (spanning_communicator_condition n) :=
  (singletons_iInf fun m : spanning_communicator_condition n => z.step (R - m.1 0)).map (matrix_to_mv_poly_matrix g n)
def linear_function_of_x (x : M.F) (c : ℝ) : ℝ := c * M.lift_sum_formula - x.step_mean
def product_sum_exchange (x : M.F) (c : ℝ) : ℝ := (p_adic_norm_formula x ^ 2 - (2 * c - 1) * x.step_mean + c * (c - 1) * M.lift_sum_formula) / 2

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
def jordan_block_3x3 (j : OnePoint (ZMod p)) (a : ZMod p) : Matrix (Fin 3) (Fin 3) K :=
  j.elim !![algebraMap _ K a, 0, 1; 1, 0, 0; 0, 1, 0] fun s => !![algebraMap _ K a, 1, algebraMap _ K s; 1, 0, 0; 0, 0, 1]
def one_point_embedding_finset (K : Type) [Field K] [Algebra (ZMod p) K] : Finset (OnePoint K) := Finset.univ.map (proportional_entries_from p)
def lift_along_embedding (y : OnePoint (ZMod p) → M.F) : OnePoint K → M.F := fun v => y (Function.invFun (proportional_entries_from p) v)
variable {p}
def lift_fiber_function (z₀ : M.F) (z : OnePoint (ZMod p) → ZMod p → M.F) (j : OnePoint (ZMod p)) : OnePoint K → M.F :=
  lift_along_embedding p fun t => t.elim z₀ (z j)
def lift_linear_fiber_function (z : OnePoint (ZMod p) → ZMod p → M.F) (a b : ZMod p) : OnePoint K → M.F :=
  lift_along_embedding p fun t => t.elim (z OnePoint.infty b) fun s => z s (a + s * b)

variable (p) in
structure integral_data (M : finite_strict_complete_distance.{0} K) where
  c : pair_with_step_bound M
  z : OnePoint (ZMod p) → ZMod p → M.F
  int : ∀ j a, is_step_function_matrix_step_filtration_foundations (z j a) c.R
namespace integral_data
variable (P : integral_data p M)
def E (n : ℕ) : M.Sub (spanning_communicator_condition n) := sub_matrix_from_step 1 P.c.z P.c.R n ⊓ ⨅ j, ⨅ a, sub_matrix_from_step (jordan_block_3x3 p j a) (P.z j a) P.c.R n
variable [Infinite K]
def eval_fiber_at_infinity (j : OnePoint (ZMod p)) : M.F := evaluate_at_onepoint (one_point_embedding_finset p K) (lift_fiber_function P.c.z P.z j) P.c.R OnePoint.infty
def eval_linear_fiber_at_infinity (a b : ZMod p) : M.F := evaluate_at_onepoint (one_point_embedding_finset p K) (lift_linear_fiber_function P.z a b) P.c.R OnePoint.infty
def H (j : OnePoint (ZMod p)) : M.F := (construct_structured_object_probabilistic_independence_bounds (one_point_embedding_finset p K) (lift_fiber_function P.c.z P.z j) P.c.R).prime_power_vanishing.proj_map_x
  (one_point_matrix_matrix_step_filtration_foundations OnePoint.infty) (by rw [one_point_matrix_det_one_matrix_step_filtration_foundations_3]; exact one_ne_zero) P.c
def mf_from_embedding_finsupp : M.F := evaluate_at_onepoint (one_point_embedding_finset p K) (lift_along_embedding p P.H) ((p + 1) * P.c.R) OnePoint.infty ⊞₂ (p : ℝ≥0) • P.c.z'
end integral_data
end entropy_decomposition_determinant.probabilistic_independence_bounds
