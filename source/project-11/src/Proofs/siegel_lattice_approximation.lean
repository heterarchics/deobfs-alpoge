import Proofs.siegel_lemma_data_setup

open scoped NNReal BigOperators

noncomputable section

namespace multivariate_polynomial_homogeneous.lattice_approximation

open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space

variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

def siegel_lemma_approximation_property (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) (Z : σ → integer_field_index) (p m : ℝ) : Prop :=
  S.def_finite_exception_set m fun P => ∃ E, approximation_by_modular_encoding ((P : ℕ) ^ n) Z E p

abbrev compatible_family_lattice_approximation (A : adelic_structure) (n : ℕ) (σ : Type) :=
  ∀ P : Nat.Primes, (σ → product_finite_type → ZMod ((P : ℕ) ^ n)) → (A.res P).M.F

def galois_action_compat (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) (w : compatible_family_lattice_approximation A n σ) : Prop :=
  ∀ P ∈ S.prime_count_in_range, ∀ E (g : exists_renaming_subgroup), uniform_random_variable (fun ω α => E α ω) → g • w P E = w P fun α => loc_rename g (E α)

def bounded_approximation_property_step_approximation_galois (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) (Z : σ → integer_field_index) (w : compatible_family_lattice_approximation A n σ) (y : A.M.F) (e p m : ℝ) :
    Prop :=
  S.def_finite_exception_set m fun P => ∀ E, approximation_by_modular_encoding ((P : ℕ) ^ n) Z E p → dist (A.res_functorial_map P y) (w P E) ≤ e

def divisibility_pair (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) (Z : σ → integer_field_index) (a : σ × Fin n → ℝ≥0) (y : A.M.F)
    (e p m : ℝ) : Prop :=
  bounded_approximation_property_step_approximation_galois S Z (fun P E => S.construct_jacket_instance P E a) y e p m

def bilinear_form_sum_lattice_approximation (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) (a b : σ × Fin n → ℝ) : ℝ :=
  ∑ x, ∑ y, a x * inner_product_of_up_maps_formula σ n S.κ x y * b y

def sqrt_bilinear_difference_lattice_approximation (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) (a b : σ × Fin n → ℝ≥0) : ℝ :=
  √(bilinear_form_sum_lattice_approximation S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x)

def weighted_sum_with_bound (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ x, (a x : ℝ) * ((1 + S.witness_reciprocal_log) * ((x.2 : ℕ) + 1) * S.κ * z x.1 + S.expr_a_scale_weighted_power_sum) +
    Fintype.card (σ × Fin n) * (2 * S.degree_bound_formula_smooth_frame_approximation_height_bounds * (S.sum_abs_finset : ℝ) ^ 2)

end multivariate_polynomial_homogeneous.lattice_approximation
