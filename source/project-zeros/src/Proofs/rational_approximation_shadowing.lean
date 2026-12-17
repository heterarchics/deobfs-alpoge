module

public import Proofs.probabilistic_independence_map

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space

variable {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) (n C₀ : ℕ)

def eventually_rational_approximation_probabilistic_independence_bounds (j a c : ℕ) : Prop := ∀ᶠ s : Sc in filter_at_infinity,
  ∀ (𝒮 : approximation_data_field_sieve_construction A n C₀ s) (V : product_finite_type → ℤ), parameter_size_constraints_complexity_degree_bounds s n C₀ V →
  (∀ ω, |(V ω : ℝ)| ≤ s.S_bound n C₀ (ex n j)) →
  ∃ y, IsRat d y (s.t + 1) (s.lam ^ c) ∧
    sc_approximation_monotonicity 𝒮 (s.sc_inv_t_pow_a a) (s.sc_inv_t_pow_a a) y (fun p => (𝒮 p).T.G j) V
variable {n C₀}
abbrev box_of_consecutive_weights (s : Sc) (n C₀ j : ℕ) := Box (s.S_bound n C₀ (ex n j + 1)) (s.S_bound n C₀ (ex n j))
structure structure_rational_lift_with_offset {s : Sc} (𝒮 : approximation_data_field_sieve_construction A n C₀ s) {j : ℕ} (B : box_of_consecutive_weights s n C₀ j) (G : A.M.F)
    (ε D : ℝ) : Prop where
  rat : IsRat d G (s.t + 1) D
  lift : sc_approximation_monotonicity 𝒮 ε ε G (fun p => (𝒮 p).T.G j) (lift_vec_to_O B.Y)
  off : ∃ I, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I G ∧ index_split (s.S_bound n C₀ (ex n j + 1)) B.box_dim ∉ I
structure galois_descent_data_galois_descent_heights {s : Sc} (𝒮 : approximation_data_field_sieve_construction A n C₀ s) {j : ℕ} (B : box_of_consecutive_weights s n C₀ j) (y : A.M.F)
    (R D ε : ℝ) : Prop where
  rat : IsRat d y R D
  h_proj_dist_bound : dist y (preserves_truncation B.X y) ≤ s.sc_inv_lam_pow_c 2
  shadow : weight_exception_sum_bound ε fun p => ∃ yo, approx_condition_A (𝒮 p).T j (ε * s.lam) yo ∧ step_function_threshold_probabilistic_independence_bounds (yo B.X) R ∧
    dist (A.field_map p.1 y) ((𝒮 p).core_morphism_map (yo B.X)) ≤ ε * s.lam
def row_op_closed_property {s : Sc} {j : ℕ} (B : box_of_consecutive_weights s n C₀ j) (y G : A.M.F) (ς e : ℝ) : Prop :=
  weight_exception_sum_bound ς fun p : divisibility_constraints_full C₀ s.J =>
    dist (B.g p.1 • (A.field_map p.1 y ⊞₂ epsilon_bound_v2 s.sc_v_eq_inv_log_j_sq s.lam • A.field_map p.1 G))
      (A.field_map p.1 y ⊞₂ epsilon_bound_v2 s.sc_v_eq_inv_log_j_sq s.lam • A.field_map p.1 G) ≤ e
variable (n C₀)
def paired_relation_structure (j a c : ℕ) : Prop := ∀ᶠ s : Sc in filter_at_infinity, ∀ 𝒮 : approximation_data_field_sieve_construction A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 3) (s.lam ^ c) ∧ weight_exception_sum_bound (s.sc_inv_t_pow_a a) fun p =>
    ∃ yo, approx_condition_A (𝒮 p).T j (s.sc_inv_t_pow_a a * s.lam) yo ∧
    approximation_property_with_shift (𝒮 p).T s j (s.sc_inv_t_pow_a a * s.lam) (s.S_bound n C₀ (ex n j)) yo ∧
    dist (A.field_map p.1 y) ((𝒮 p).core_morphism_map (yo (crt_push_filter (s.S_bound n C₀ (ex n j + 1)) l))) ≤
      s.sc_inv_t_pow_a a * s.lam
def level_4_approximation_property (j a c : ℕ) : Prop := ∀ᶠ s : Sc in filter_at_infinity, ∀ 𝒮 : approximation_data_field_sieve_construction A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 4) (s.lam ^ c) ∧ weight_exception_sum_bound (s.sc_inv_t_pow_a a) fun p =>
    ∃ yh, approx_condition_D (𝒮 p).T j (s.sc_inv_t_pow_a a * s.lam) yh ∧
    ∀ E, zmod_equidistribution_main s E (lift_vec_to_O (crt_push_filter (s.S_bound n C₀ (ex n (j + 1) + 1)) l)) →
      dist (A.field_map p.1 y) ((𝒮 p).core_morphism_map (yh E)) ≤ s.sc_inv_t_pow_a a * s.lam
def four_distinct_indices (j a c : ℕ) : Prop := ∀ᶠ s : Sc in filter_at_infinity, ∀ 𝒮 : approximation_data_field_sieve_construction A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 5) (s.lam ^ c) ∧
    sc_approximation_monotonicity 𝒮 (s.sc_inv_t_pow_a a) (s.sc_inv_t_pow_a a * s.lam) y (fun p => (𝒮 p).T.q j)
      (lift_vec_to_O (crt_push_filter (s.S_bound n C₀ (ex n (j + 1) + 1)) l))
variable {n C₀}
def rational_shadowing_existence {s : Sc} (𝒮 : approximation_data_field_sieve_construction A n C₀ s)
    (x : ∀ p : divisibility_constraints_full C₀ s.J, (product_finite_type → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F)
    (z ε D : ℝ) : Prop :=
  ∀ L, equidistribution_bound_probabilistic_independence_bounds s.J z L → ∃ y, IsRat d y (s.t + 1) D ∧ sc_approximation_monotonicity 𝒮 ε ε y x L
def Sc.sc_bound_coefficient (s : Sc) : ℝ := (1 + 3 / √s.t) * lo s.sc_v_eq_inv_log_j_sq s.lam * log_ratio_expr s.sc_v_eq_inv_log_j_sq
variable (n C₀)
def bounded_rational_shadowing (C₁ : ℝ) (j a c : ℕ) : Prop := ∀ᶠ s : Sc in filter_at_infinity,
  ∀ (𝒮 : approximation_data_field_sieve_construction A n C₀ s) (z : ℝ), 10 * s.sc_log_nat_ceil_bound n C₀ ≤ z → z ≤ C₁ * s.J →
  rational_shadowing_existence d 𝒮 (fun p => (𝒮 p).T.G j) z (s.sc_inv_t_pow_a a) (s.sc_bound_coefficient * j * z + s.lam ^ c)

end entropy_decomposition_determinant.probabilistic_independence_bounds
