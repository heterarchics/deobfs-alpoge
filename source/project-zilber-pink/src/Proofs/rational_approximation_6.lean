module

public import Proofs.perm_group_action_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (equidistribution_bound_probabilistic_independence_bounds step_function_threshold_probabilistic_independence_bounds IsRat weight_exception_sum_bound)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space

variable {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) (n C₀ : ℕ)

def eventually_rational_approximation_probabilistic_independence_bounds (j a c : ℕ) : Prop := ∀ᶠ s : Sc in good_filter,
  ∀ (𝒮 : compatible_family_truncated_gauge_approximation A n C₀ s) (V : saturation_set → ℤ), parameter_size_constraints_complexity_degree_bounds s n C₀ V →
  (∀ ω, |(V ω : ℝ)| ≤ s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n j)) →
  ∃ y, IsRat d y (s.t + 1) (s.lam ^ c) ∧
    reduction_compatibility_descent_data_morphisms_pole_submodules 𝒮 (s.scaled_lambda a) (s.scaled_lambda a) y (fun p => (𝒮 p).T.G j) V
variable {n C₀}
abbrev box_of_consecutive_weights (s : Sc) (n C₀ j : ℕ) := Box (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n j + 1)) (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n j))
structure structure_rational_lift_with_offset {s : Sc} (𝒮 : compatible_family_truncated_gauge_approximation A n C₀ s) {j : ℕ} (B : box_of_consecutive_weights s n C₀ j) (G : A.M.F)
    (ε D : ℝ) : Prop where
  rat : IsRat d G (s.t + 1) D
  lift : reduction_compatibility_descent_data_morphisms_pole_submodules 𝒮 ε ε G (fun p => (𝒮 p).T.G j) (inv_apply_2 B.Y)
  off : ∃ I, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I G ∧ trace_JAJA (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n j + 1)) B.box_dim ∉ I
structure galois_descent_data_galois_descent_heights {s : Sc} (𝒮 : compatible_family_truncated_gauge_approximation A n C₀ s) {j : ℕ} (B : box_of_consecutive_weights s n C₀ j) (y : A.M.F)
    (R D ε : ℝ) : Prop where
  rat : IsRat d y R D
  h_proj_dist_bound : dist y (preserves_truncation B.X y) ≤ s.sc_inv_lam_pow_c 2
  shadow : weight_exception_sum_bound ε fun p => ∃ yo, approx_condition_A (𝒮 p).T j (ε * s.lam) yo ∧ step_function_threshold_probabilistic_independence_bounds (yo B.X) R ∧
    dist (A.field_map p.1 y) ((𝒮 p).core_morphism_map (yo B.X)) ≤ ε * s.lam
def row_op_closed_property {s : Sc} {j : ℕ} (B : box_of_consecutive_weights s n C₀ j) (y G : A.M.F) (ς e : ℝ) : Prop :=
  weight_exception_sum_bound ς fun p : product_dimension_structure C₀ s.J =>
    dist (B.g p.1 • (A.field_map p.1 y ⊞₂ epsilon_bound_v2 s.inv_sq s.lam • A.field_map p.1 G))
      (A.field_map p.1 y ⊞₂ epsilon_bound_v2 s.inv_sq s.lam • A.field_map p.1 G) ≤ e
variable (n C₀)
def paired_relation_structure (j a c : ℕ) : Prop := ∀ᶠ s : Sc in good_filter, ∀ 𝒮 : compatible_family_truncated_gauge_approximation A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 3) (s.lam ^ c) ∧ weight_exception_sum_bound (s.scaled_lambda a) fun p =>
    ∃ yo, approx_condition_A (𝒮 p).T j (s.scaled_lambda a * s.lam) yo ∧
    equivariant_projection (𝒮 p).T s j (s.scaled_lambda a * s.lam) (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n j)) yo ∧
    dist (A.field_map p.1 y) ((𝒮 p).core_morphism_map (yo (submodule_finite_support_basis (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n j + 1)) l))) ≤
      s.scaled_lambda a * s.lam
def level_4_approximation_property (j a c : ℕ) : Prop := ∀ᶠ s : Sc in good_filter, ∀ 𝒮 : compatible_family_truncated_gauge_approximation A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 4) (s.lam ^ c) ∧ weight_exception_sum_bound (s.scaled_lambda a) fun p =>
    ∃ yh, approx_condition_D (𝒮 p).T j (s.scaled_lambda a * s.lam) yh ∧
    ∀ E, zmod_equidistribution_main s E (inv_apply_2 (submodule_finite_support_basis (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n (j + 1) + 1)) l)) →
      dist (A.field_map p.1 y) ((𝒮 p).core_morphism_map (yh E)) ≤ s.scaled_lambda a * s.lam
def four_distinct_indices (j a c : ℕ) : Prop := ∀ᶠ s : Sc in good_filter, ∀ 𝒮 : compatible_family_truncated_gauge_approximation A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 5) (s.lam ^ c) ∧
    reduction_compatibility_descent_data_morphisms_pole_submodules 𝒮 (s.scaled_lambda a) (s.scaled_lambda a * s.lam) y (fun p => (𝒮 p).T.q j)
      (inv_apply_2 (submodule_finite_support_basis (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n (j + 1) + 1)) l))
variable {n C₀}
def rational_shadowing_existence {s : Sc} (𝒮 : compatible_family_truncated_gauge_approximation A n C₀ s)
    (x : ∀ p : product_dimension_structure C₀ s.J, (saturation_set → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F)
    (z ε D : ℝ) : Prop :=
  ∀ L, equidistribution_bound_probabilistic_independence_bounds s.J z L → ∃ y, IsRat d y (s.t + 1) D ∧ reduction_compatibility_descent_data_morphisms_pole_submodules 𝒮 ε ε y x L
def Sc.sc_bound_coefficient (s : Sc) : ℝ := (1 + 3 / √s.t) * lo s.inv_sq s.lam * log_ratio_expr s.inv_sq
variable (n C₀)
def bounded_rational_shadowing (C₁ : ℝ) (j a c : ℕ) : Prop := ∀ᶠ s : Sc in good_filter,
  ∀ (𝒮 : compatible_family_truncated_gauge_approximation A n C₀ s) (z : ℝ), 10 * s.sc_log_nat_ceil_bound n C₀ ≤ z → z ≤ C₁ * s.J →
  rational_shadowing_existence d 𝒮 (fun p => (𝒮 p).T.G j) z (s.scaled_lambda a) (s.sc_bound_coefficient * j * z + s.lam ^ c)

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
