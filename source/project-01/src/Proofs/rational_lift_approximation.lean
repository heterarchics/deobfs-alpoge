module
public import Proofs.probabilistic_independence_bounds_7
public import Proofs.schanuel_growth_parameters
public import Proofs.local_approximation_property
public import Proofs.rational_approximation_shadow

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
variable [bounded_height_framework_2.schanuel_constants_2.growth_parameters]
open normed_smul_metric_space
variable {A : adelic_structure} (d : entropy_structure A) (n C₀ : ℕ)
def _root_.bounded_height_framework_2.schanuel_constants_2.eventually_rational_approximation_property_probabilistic_independence_bounds_2 (j a c : ℕ) : Prop := ∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ (𝒮 : bounded_height_framework_2.schanuel_constants_2.smooth_nonvanishing_theta_structure A n C₀ s) (V : product_finite_type → ℤ), parameter_size_constraints_complexity_degree_bounds s n C₀ V →
  (∀ ω, |(V ω : ℝ)| ≤ s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n j)) →
  ∃ y, IsRat d y ((bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) + 1) (s.lam ^ c) ∧ bounded_height_framework_2.schanuel_constants_2.reduction_compatibility_descent_data_morphisms_pole_submodules 𝒮 ((bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) a) ((bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) a) y (fun p => (𝒮 p).T.G j) V
variable {n C₀}
structure _root_.bounded_height_framework_2.schanuel_constants_2.rat_lift_offset_structure {s : Sc} (𝒮 : bounded_height_framework_2.schanuel_constants_2.smooth_nonvanishing_theta_structure A n C₀ s) {j : ℕ} (B : box_of_consecutive_weights s n C₀ j) (G : A.M.F) (ε D : ℝ) : Prop where
  rat : IsRat d G ((bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) + 1) D
  lift : bounded_height_framework_2.schanuel_constants_2.reduction_compatibility_descent_data_morphisms_pole_submodules 𝒮 ε ε G (fun p => (𝒮 p).T.G j) (term_inv B.Y)
  off : ∃ I, renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I G ∧ valuation_subring_not_mem_iff (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n j + 1)) B.box_dim ∉ I
structure _root_.bounded_height_framework_2.schanuel_constants_2.galois_descent_data_galois_descent_heights {s : Sc} (𝒮 : bounded_height_framework_2.schanuel_constants_2.smooth_nonvanishing_theta_structure A n C₀ s) {j : ℕ} (B : box_of_consecutive_weights s n C₀ j) (y : A.M.F) (R D ε : ℝ) : Prop where
  rat : IsRat d y R D
  h_proj_dist_bound : dist y (proj_onto_config_range B.X y) ≤ s.sc_inv_lam_pow_c 2
  shadow : almost_every_def ε fun p => ∃ yo, approx_condition_A (𝒮 p).T j (ε * s.lam) yo ∧ step_function_bounded_support_probabilistic_independence_bounds (yo B.X) R ∧
    dist (A.fiber_map_x p.1 y) ((𝒮 p).map_2 (yo B.X)) ≤ ε * s.lam
def _root_.bounded_height_framework_2.schanuel_constants_2.row_op_closed_property {s : Sc} {j : ℕ} (B : box_of_consecutive_weights s n C₀ j) (y G : A.M.F) (ς e : ℝ) : Prop :=
  almost_every_def ς fun p : divisibility_constraints_full C₀ s.J => dist (B.g p.1 • (A.fiber_map_x p.1 y ⊞₂ epsilon_bound_v2 (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam • A.fiber_map_x p.1 G))
    (A.fiber_map_x p.1 y ⊞₂ epsilon_bound_v2 (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam • A.fiber_map_x p.1 G) ≤ e
variable (n C₀)
def _root_.bounded_height_framework_2.schanuel_constants_2.paired_orthogonality (j a c : ℕ) : Prop := ∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ 𝒮 : bounded_height_framework_2.schanuel_constants_2.smooth_nonvanishing_theta_structure A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 3) (s.lam ^ c) ∧ almost_every_def ((bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) a) fun p => ∃ yo, approx_condition_A (𝒮 p).T j ((bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) a * s.lam) yo ∧
    equivariant_projection (𝒮 p).T s j ((bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) a * s.lam) (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n j)) yo ∧
    dist (A.fiber_map_x p.1 y) ((𝒮 p).map_2 (yo (coeff_in_W_of_sum_mem (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n j + 1)) l))) ≤ (bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) a * s.lam
def _root_.bounded_height_framework_2.schanuel_constants_2.eventually_rat_approximation_pow4 (j a c : ℕ) : Prop := ∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ 𝒮 : bounded_height_framework_2.schanuel_constants_2.smooth_nonvanishing_theta_structure A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 4) (s.lam ^ c) ∧ almost_every_def ((bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) a) fun p => ∃ yh, approx_condition_D (𝒮 p).T j ((bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) a * s.lam) yh ∧
    ∀ E, zmod_equidistribution_main s E (term_inv (coeff_in_W_of_sum_mem (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n (j + 1) + 1)) l)) →
      dist (A.fiber_map_x p.1 y) ((𝒮 p).map_2 (yh E)) ≤ (bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) a * s.lam
def _root_.bounded_height_framework_2.schanuel_constants_2.four_distinct_indices (j a c : ℕ) : Prop := ∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ 𝒮 : bounded_height_framework_2.schanuel_constants_2.smooth_nonvanishing_theta_structure A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 5) (s.lam ^ c) ∧
    bounded_height_framework_2.schanuel_constants_2.reduction_compatibility_descent_data_morphisms_pole_submodules 𝒮 ((bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) a) ((bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) a * s.lam) y (fun p => (𝒮 p).T.q j) (term_inv (coeff_in_W_of_sum_mem (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n (j + 1) + 1)) l))
variable {n C₀}
def _root_.bounded_height_framework_2.schanuel_constants_2.rat_approx_at_scale {s : Sc} (𝒮 : bounded_height_framework_2.schanuel_constants_2.smooth_nonvanishing_theta_structure A n C₀ s) (x : ∀ p : divisibility_constraints_full C₀ s.J, (product_finite_type → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F)
    (z ε D : ℝ) : Prop :=
  ∀ L, distribution_approximation s.J z L → ∃ y, IsRat d y ((bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) + 1) D ∧ bounded_height_framework_2.schanuel_constants_2.reduction_compatibility_descent_data_morphisms_pole_submodules 𝒮 ε ε y x L
def _root_.bounded_height_framework_2.schanuel_constants_2.ratio_mod_p (s : Sc) : ℝ := (1 + 3 / √(bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s)) * lo (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam * eval_option_pl_u (bounded_height_framework_2.schanuel_constants_2.inv_sq s)
variable (n C₀)
def _root_.bounded_height_framework_2.schanuel_constants_2.eventually_approx_in_range (C₁ : ℝ) (j a c : ℕ) : Prop := ∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ (𝒮 : bounded_height_framework_2.schanuel_constants_2.smooth_nonvanishing_theta_structure A n C₀ s) (z : ℝ), 10 * s.sc_log_nat_ceil_bound n C₀ ≤ z →
  z ≤ C₁ * s.J → bounded_height_framework_2.schanuel_constants_2.rat_approx_at_scale d 𝒮 (fun p => (𝒮 p).T.G j) z ((bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) a) ((bounded_height_framework_2.schanuel_constants_2.ratio_mod_p s) * j * z + s.lam ^ c)
end entropy_decomposition_determinant.probabilistic_independence_bounds
