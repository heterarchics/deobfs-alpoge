module
public import Proofs.galois_separation_bounds
public import Proofs.unipotent_lattice_error
public import Proofs.sieve_height_bound
public import Proofs.step_infimum_distance_metric
public import Proofs.step_function_matrix_poly
public import Proofs.independent_rename_partition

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
  {N : ℕ} [NeZero N] {reindexed_Q : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (reindexed_Q γ)]
  (theta_automorphic_forms : structured_data w sc g c σ₀ σ₁ witt_vector_root_data hp_decomp N reindexed_Q)

def R₀ : ℕ := ⌈2 * theta_automorphic_forms.scaled_power_matrix * sc.T ^ 4⌉₊ + 4

def variance_bound_structured_weight_definitions : ℝ := sum_additive_combinatorics_sieve_2 sc.n theta_automorphic_forms.b

def D₁ : ℝ := integrated_difference_real sc.n (theta_automorphic_forms.b (none, theta_automorphic_forms.τ)) (theta_automorphic_forms.b (some (.inr theta_automorphic_forms.j), theta_automorphic_forms.τ))

def step_infimum_submodule (t : ℝ) (A₀ : Finset (σ₀ ⊕ σ₁)) : ℝ :=
  t * ∑ τ', single_weight_integral_sum sc.n (theta_automorphic_forms.b (some (.inr theta_automorphic_forms.j), τ')) +
    ∑ m ∈ Finset.range sc.n, (∫ μ in Set.Ioi (0 : ℝ),
      ((theta_automorphic_forms.b (none, theta_automorphic_forms.τ) m μ : ℝ) - theta_automorphic_forms.b (some (.inr theta_automorphic_forms.j), theta_automorphic_forms.τ) m μ) * min t μ / μ) +
    t * ∑ γ ∈ A₀, ∑ τ', single_weight_integral_sum sc.n (theta_automorphic_forms.b (some γ, τ'))

end structured_data

structure main_construction_data_field_galois_approximation {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
    [Fintype σ₁] [DecidableEq σ₁] {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp]
    {N : ℕ} [NeZero N] {reindexed_Q : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (reindexed_Q γ)]
    (theta_automorphic_forms : structured_data w sc g c σ₀ σ₁ witt_vector_root_data hp_decomp N reindexed_Q) (F : Finset (𝓞 L)) where
  k : ℕ
  hk : k = ⌈sc.T ^ 60⌉₊
  cN : Fin k → ℤ
  cn_injective : Function.Injective cN
  h_cn_range : ∀ v, -((k : ℤ) + 2) ≤ cN v ∧ cN v ≤ -1
  cn_not_in_f : ∀ v, ((cN v : 𝓞 L)) ∉ F
  D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.W.M k
  hg : ∀ v, D.g v = toF (upper_unipotent_matrix_field_valuation_galois ((cN v : 𝓞 L)))
  hR : ∀ v, D.R v = theta_automorphic_forms.R₀
  err : ℝ
  sc9_nonneg : 0 ≤ err
  bound_N_times_T_inv : err ≤ g.β ^ 2 * sc.T ^ 30
  h_norm_bound_14 : ∀ v, (k : ℝ) ^ 2 * norm_from_origin (D.z v) ^ 2 ≤ (k : ℝ) ^ 2 * theta_automorphic_forms.variance_bound_structured_weight_definitions + err
  norm_identity_split_real_complex : (k : ℝ) ^ 2 * theta_automorphic_forms.variance_bound_structured_weight_definitions - 2 * k * theta_automorphic_forms.D₁ - err ≤ norm_from_origin (D.mk_step_function_data.support_pair (0, 1)) ^ 2
  error_bound_ratio : D.mk_step_function_data.sup_value ≤ k * theta_automorphic_forms.D₁ + err
  orbit_stabilizer_counting : 3 * norm_from_origin (D.mk_step_function_data.support_pair (0, 1)) ≤ err
  sqrt_bound_6 : Real.sqrt theta_automorphic_forms.variance_bound_structured_weight_definitions ≤ g.β * sc.T ^ 3
  neg : ∀ matrix_block_diagonal_support : partition_block, norm_from_origin (matrix_block_diagonal_support.top w.W) ^ 2 ≤ 3 * sc.T →
    -(k * sum_additive_combinatorics_sieve_3 sc.n theta_automorphic_forms.b) - err / (g.β * sc.T ^ 2) ≤ ∑ v, inner_product_form (D.z v) (matrix_block_diagonal_support.tag_negate w.W)
  house_log_bound : ∀ u : 𝓞 L, (∀ v, theta_automorphic_forms.τ • u ≠ (cN v : 𝓞 L)) → Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2 →
    ∀ t : ℝ, 1 ≤ t → t ≤ g.β * sc.T ^ 2 →
    ∀ (Θ : Type) [Fintype Θ] [DecidableEq Θ], (Fintype.card Θ : ℝ) ≤ Real.exp (2 * sc.T) →
    ∀ (Z : product_finite_type → Θ), uniform_random_variable Z → ∀ κ : Θ → 𝓞 L,
      probability_x (fun o => κ (Z o) ≠ theta_automorphic_forms.V none o + u * theta_automorphic_forms.V (some (.inr theta_automorphic_forms.j)) o) ≤ (sc.T ^ 901)⁻¹ →
    ∀ A₀ : Finset (σ₀ ⊕ σ₁), Sum.inr theta_automorphic_forms.j ∉ A₀ → (∀ γ ∈ A₀, measurable_wrt (theta_automorphic_forms.U γ) Z) →
      ∃ y : w.W.M.F, is_step_function_matrix_step_filtration_foundations y (field_degree_bound_field_galois_approximation sc g) ∧ dist y (t.toNNReal • kernel_quotient_path_construction w.W Z) ≤ 3 ∧
        k * theta_automorphic_forms.step_infimum_submodule t A₀ - 2 * err ≤ D.mk_step_function_data.local_energy_density (toF (upper_unipotent_matrix_field_valuation_galois (theta_automorphic_forms.τ • u))) y (field_degree_bound_field_galois_approximation sc g)
  h_approximation_bound_3 : ∀ t : ℝ, 1 ≤ t → t ≤ g.β * sc.T ^ 2 →
    ∀ (Θ : Type) [Fintype Θ] [DecidableEq Θ], (Fintype.card Θ : ℝ) ≤ Real.exp (2 * sc.T) →
    ∀ (Z : product_finite_type → Θ), uniform_random_variable Z → ∀ κ : Θ → 𝓞 L,
      probability_x (fun o => κ (Z o) ≠ theta_automorphic_forms.V (some (.inr theta_automorphic_forms.j)) o) ≤ (sc.T ^ 901)⁻¹ →
    ∀ A₀ : Finset (σ₀ ⊕ σ₁), Sum.inr theta_automorphic_forms.j ∉ A₀ → (∀ γ ∈ A₀, measurable_wrt (theta_automorphic_forms.U γ) Z) →
      ∃ y : w.W.M.F, is_step_function_matrix_step_filtration_foundations y (field_degree_bound_field_galois_approximation sc g) ∧ dist y (t.toNNReal • kernel_quotient_path_construction w.W Z) ≤ 3 ∧
        k * theta_automorphic_forms.step_infimum_submodule t A₀ - 2 * err ≤ D.mk_step_function_data.local_energy_density (matrix_from_fin3 (OnePoint.infty : OnePoint L)) y (field_degree_bound_field_galois_approximation sc g)
  h_house_bound_8 : ∀ u : 𝓞 L, (∀ v, theta_automorphic_forms.τ • u ≠ (cN v : 𝓞 L)) → Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2 →
    ∀ V₀ : product_finite_type → 𝓞 L, Loc V₀ → probability_x (fun o => V₀ o ≠ theta_automorphic_forms.V none o + u * theta_automorphic_forms.V (some (.inr theta_automorphic_forms.j)) o) ≤ sc.τ / 4 →
    ∀ x : w.W.M.F, w.good_reduction_element sc theta_automorphic_forms.a (fun α => α.elim V₀ fun γ => w.twisted_module_map 1 (theta_automorphic_forms.U γ)) x →
      dist (((k : ℝ≥0))⁻¹ • (D.mk_step_function_data.support_pair ((((theta_automorphic_forms.τ • u : 𝓞 L)) : L), 1)).is_rat_of) (theta_automorphic_forms.scaled_power_matrix.toNNReal • x) ≤
        g.β / sc.T ^ 9
  galois_approx_bound_4 : ∀ x : w.W.M.F,
    w.good_reduction_element sc (theta_automorphic_forms.a ∘ @Equiv.swap _ (Classical.decEq _) (none, theta_automorphic_forms.τ) (some (.inr theta_automorphic_forms.j), theta_automorphic_forms.τ)) theta_automorphic_forms.V x →
      dist (((k : ℝ≥0))⁻¹ • (D.mk_step_function_data.support_pair (1, 0)).is_rat_of) (theta_automorphic_forms.scaled_power_matrix.toNNReal • x) ≤ g.β / sc.T ^ 9
  mean : ∀ q : L × L, q ≠ 0 → |(D.mk_step_function_data.support_pair q).step_mean| ≤ k * g.β / sc.T ^ 100

end additive_combinatorics_sieve.Field.field_galois_approximation
