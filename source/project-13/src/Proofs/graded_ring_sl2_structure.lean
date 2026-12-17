module

public import Proofs.unit_subobject_action
public import Proofs.sl2_matrix_fundamentals
public import Proofs.local_deficiency_weighted

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations Matrix
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

structure graded_ring_structure_probabilistic_independence_bounds (M : finite_strict_complete_distance.{0} K) extends orthogonal_decomposition_probabilistic_independence_bounds M where
  U : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra
  V : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra
  u : K → M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra
  v : K → M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra
  U_zero : U 0 = 1
  V_at_zero_is_zero_cone_energy_and_norm_expansion : V 0 = 1
  natDegree_le_bound : ∀ i (l : ℕ), π i * U l = U l * π (i + l)
  pi_commute : ∀ i (l : ℕ), π (i + l) * V l = V l * π i
  pi_mul_u_pi : ∀ α i (l : ℕ), π i * u α * π (i + l) = α ^ l • (U l * π (i + l))
  update_preserves_domain : ∀ α i j, j < i → π i * u α * π j = 0
  pi_mul_v_pi_eq : ∀ β i (l : ℕ), π (i + l) * v β * π i = β ^ l • (V l * π i)
  h_cross_term_zero : ∀ β i j, i < j → π i * v β * π j = 0
  unit_val_mul : ∀ α β, u (α + β) = u α * u β
  additive : ∀ α β, v (α + β) = v α * v β
  join : ∀ i, (toorthogonal_decomposition_probabilistic_independence_bounds.upper_tail_sup i).map_algEndo (u 1) = (toorthogonal_decomposition_probabilistic_independence_bounds.lower_tail_sup (-i)).map_algEndo (v 1)
def graded_ring_structure_probabilistic_independence_bounds.filter_structure_shift_lift_convexity (S : graded_ring_structure_probabilistic_independence_bounds M) (T : M.Sub Unit) : Prop := (∀ i, Stab (S.π i) T) ∧ ∀ l, Stab (S.U l) T ∧ Stab (S.V l) T
structure sl2_compatible_structure (M : finite_strict_complete_distance.{0} K) extends graded_ring_structure_probabilistic_independence_bounds M where
  ρ : SpecialLinearGroup (Fin 2) K →* M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebraˣ
  h_rho_lower_tri : ∀ α, (ρ (special_linear_group_lower_triangular α)).1 = u α
  upper_unipotent_action_eq : ∀ β, (ρ (upper_unipotent_probabilistic_independence_bounds β)).1 = v β
  diag_unit_action : ∀ t : Kˣ, (ρ (diagonal_unit t)).1 = toorthogonal_decomposition_probabilistic_independence_bounds.over_of_apply fun i => (t : K) ^ (-2 * i - 1)
def one_point_to_sl2 (s : OnePoint K) : SpecialLinearGroup (Fin 2) K := s.elim ⟨!![0, -1; 1, 0], by simp [det_fin_two]⟩ special_linear_group_lower_triangular
def sl2_compatible_structure.one_point_to_flag (S : sl2_compatible_structure M) (s : OnePoint K) : M.F := unit_action_on_F (S.ρ (one_point_to_sl2 s)) S.toorthogonal_decomposition_probabilistic_independence_bounds.step_filtration_upper
def binomial_coefficient_sequence (K : Type) [Field K] (a b : ℤ) (n : ℕ) : ℤ → K := fun i => ((Ring.choose (a * i + b) n : ℤ) : K)
end entropy_decomposition_determinant.probabilistic_independence_bounds
