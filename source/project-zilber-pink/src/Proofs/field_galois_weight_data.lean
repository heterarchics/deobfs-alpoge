module
public import Proofs.field_sieve_separation
public import Proofs.unipotent_lattice_error
public import Proofs.sieve_height_bound
public import Proofs.step_infimum_distance_metric
public import Proofs.step_function_matrix_poly
public import Proofs.independent_rename_partition

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def field_degree_bound_field_galois_approximation (sc : sieve_parameter_context) (g : Parameters) : ℕ := ceiling_w_squared_T_squared (g.β * sc.T ^ 2) sc.T

namespace structured_data
variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp]
  {N : ℕ} [NeZero N] {algebraic_closure_Q_in_C : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)]
  (signed_divisors : structured_data w sc g c σ₀ σ₁ witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C)

def R₀ : ℕ := ⌈2 * signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function * sc.T ^ 4⌉₊ + 4

def bounded_integer_matrix_independent_structure : ℝ := sum_additive_combinatorics_sieve_2 sc.n signed_divisors.b

def D₁ : ℝ := integrated_difference_real sc.n (signed_divisors.b (none, signed_divisors.τ)) (signed_divisors.b (some (.inr signed_divisors.j), signed_divisors.τ))

def atom_collection (t : ℝ) (A₀ : Finset (σ₀ ⊕ σ₁)) : ℝ :=
  t * ∑ τ', single_weight_integral_sum sc.n (signed_divisors.b (some (.inr signed_divisors.j), τ')) +
    ∑ m ∈ Finset.range sc.n, (∫ μ in Set.Ioi (0 : ℝ),
      ((signed_divisors.b (none, signed_divisors.τ) m μ : ℝ) - signed_divisors.b (some (.inr signed_divisors.j), signed_divisors.τ) m μ) * min t μ / μ) +
    t * ∑ γ ∈ A₀, ∑ τ', single_weight_integral_sum sc.n (signed_divisors.b (some γ, τ'))

end structured_data

structure main_construction_data_field_galois_approximation {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
    [Fintype σ₁] [DecidableEq σ₁] {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp]
    {N : ℕ} [NeZero N] {algebraic_closure_Q_in_C : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)]
    (signed_divisors : structured_data w sc g c σ₀ σ₁ witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C) (F : Finset (𝓞 L)) where
  k : ℕ
  hk : k = ⌈sc.T ^ 60⌉₊
  cN : Fin k → ℤ
  cn_injective : Function.Injective cN
  h_cn_range : ∀ v, -((k : ℤ) + 2) ≤ cN v ∧ cN v ≤ -1
  cn_not_in_f : ∀ v, ((cN v : 𝓞 L)) ∉ F
  D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.W.M k
  hg : ∀ v, D.g v = toF (modified_weights ((cN v : 𝓞 L)))
  hR : ∀ v, D.R v = signed_divisors.R₀
  err : ℝ
  sc9_nonneg : 0 ≤ err
  bound_N_times_T_inv : err ≤ g.β ^ 2 * sc.T ^ 30
  h_norm_bound_11 : ∀ v, (k : ℝ) ^ 2 * p_adic_norm_formula (D.z v) ^ 2 ≤ (k : ℝ) ^ 2 * signed_divisors.bounded_integer_matrix_independent_structure + err
  norm_identity_split_real_complex : (k : ℝ) ^ 2 * signed_divisors.bounded_integer_matrix_independent_structure - 2 * k * signed_divisors.D₁ - err ≤ p_adic_norm_formula (D.prime_power_vanishing.box_sum_over_finite_set (0, 1)) ^ 2
  minpoly_degree_le_dim : D.prime_power_vanishing.digit_weighted_with_piecewise_gamma ≤ k * signed_divisors.D₁ + err
  orbit_stabilizer_counting : 3 * p_adic_norm_formula (D.prime_power_vanishing.box_sum_over_finite_set (0, 1)) ≤ err
  sqrt_bound_4 : Real.sqrt signed_divisors.bounded_integer_matrix_independent_structure ≤ g.β * sc.T ^ 3
  neg : ∀ matrix_block_diagonal_support : partition_block, p_adic_norm_formula (matrix_block_diagonal_support.top w.W) ^ 2 ≤ 3 * sc.T →
    -(k * sum_additive_combinatorics_sieve_3 sc.n signed_divisors.b) - err / (g.β * sc.T ^ 2) ≤ ∑ v, fin_sum_inclusion (D.z v) (matrix_block_diagonal_support.neg_2 w.W)
  house_log_bound_3 : ∀ u : 𝓞 L, (∀ v, signed_divisors.τ • u ≠ (cN v : 𝓞 L)) → Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2 →
    ∀ t : ℝ, 1 ≤ t → t ≤ g.β * sc.T ^ 2 →
    ∀ (Θ : Type) [Fintype Θ] [DecidableEq Θ], (Fintype.card Θ : ℝ) ≤ Real.exp (2 * sc.T) →
    ∀ (Z : saturation_set → Θ), proper_analytic_action_data Z → ∀ κ : Θ → 𝓞 L,
      probability_x (fun o => κ (Z o) ≠ signed_divisors.V none o + u * signed_divisors.V (some (.inr signed_divisors.j)) o) ≤ (sc.T ^ 901)⁻¹ →
    ∀ A₀ : Finset (σ₀ ⊕ σ₁), Sum.inr signed_divisors.j ∉ A₀ → (∀ γ ∈ A₀, measurable_wrt (signed_divisors.U γ) Z) →
      ∃ y : w.W.M.F, is_step_function_matrix_step_filtration_foundations y (field_degree_bound_field_galois_approximation sc g) ∧ dist y (t.toNNReal • gamma_condition w.W Z) ≤ 3 ∧
        k * signed_divisors.atom_collection t A₀ - 2 * err ≤ D.prime_power_vanishing.local_energy_density (toF (modified_weights (signed_divisors.τ • u))) y (field_degree_bound_field_galois_approximation sc g)
  h_approximation_bound_3 : ∀ t : ℝ, 1 ≤ t → t ≤ g.β * sc.T ^ 2 →
    ∀ (Θ : Type) [Fintype Θ] [DecidableEq Θ], (Fintype.card Θ : ℝ) ≤ Real.exp (2 * sc.T) →
    ∀ (Z : saturation_set → Θ), proper_analytic_action_data Z → ∀ κ : Θ → 𝓞 L,
      probability_x (fun o => κ (Z o) ≠ signed_divisors.V (some (.inr signed_divisors.j)) o) ≤ (sc.T ^ 901)⁻¹ →
    ∀ A₀ : Finset (σ₀ ⊕ σ₁), Sum.inr signed_divisors.j ∉ A₀ → (∀ γ ∈ A₀, measurable_wrt (signed_divisors.U γ) Z) →
      ∃ y : w.W.M.F, is_step_function_matrix_step_filtration_foundations y (field_degree_bound_field_galois_approximation sc g) ∧ dist y (t.toNNReal • gamma_condition w.W Z) ≤ 3 ∧
        k * signed_divisors.atom_collection t A₀ - 2 * err ≤ D.prime_power_vanishing.local_energy_density (one_point_matrix_matrix_step_filtration_foundations (OnePoint.infty : OnePoint L)) y (field_degree_bound_field_galois_approximation sc g)
  h_house_bound_9 : ∀ u : 𝓞 L, (∀ v, signed_divisors.τ • u ≠ (cN v : 𝓞 L)) → Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2 →
    ∀ V₀ : saturation_set → 𝓞 L, Loc V₀ → probability_x (fun o => V₀ o ≠ signed_divisors.V none o + u * signed_divisors.V (some (.inr signed_divisors.j)) o) ≤ sc.τ / 4 →
    ∀ x : w.W.M.F, w.good_reduction_element sc signed_divisors.a (fun α => α.elim V₀ fun γ => w.twisted_module_map 1 (signed_divisors.U γ)) x →
      dist (((k : ℝ≥0))⁻¹ • (D.prime_power_vanishing.box_sum_over_finite_set ((((signed_divisors.τ • u : 𝓞 L)) : L), 1)).is_rat_of) (signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • x) ≤
        g.β / sc.T ^ 9
  galois_approx_bound_4 : ∀ x : w.W.M.F,
    w.good_reduction_element sc (signed_divisors.a ∘ @Equiv.swap _ (Classical.decEq _) (none, signed_divisors.τ) (some (.inr signed_divisors.j), signed_divisors.τ)) signed_divisors.V x →
      dist (((k : ℝ≥0))⁻¹ • (D.prime_power_vanishing.box_sum_over_finite_set (1, 0)).is_rat_of) (signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • x) ≤ g.β / sc.T ^ 9
  mean : ∀ q : L × L, q ≠ 0 → |(D.prime_power_vanishing.box_sum_over_finite_set q).step_mean| ≤ k * g.β / sc.T ^ 100

end additive_combinatorics_sieve.Field.field_galois_approximation
