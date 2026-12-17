module

public import Proofs.minkowski_frobenius_defs
public import Proofs.empty_module_20

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions
open normed_smul_metric_space

section periodicity_data_structure
variable {A : adelic_structure} (d : entropy_structure A) (R : ultrafilter_growth_data) (lam : ℕ → ℕ)

structure good_sequence_properties (y : ℕ → A.M.F) : Prop where
  fin : ∀ i, A.finite_step_range_condition (y i)
  range : ∃ ρ : ℕ → ℕ, (∀ i, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y i) (ρ i)) ∧
    (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)
  mean : (fun i => (y i).step_mean) =o[(R.U : Filter ℕ)] fun i => (lam i : ℝ)
  height : (fun i => d.D (y i)) =O[(R.U : Filter ℕ)] fun i => (lam i : ℝ) ^ 2 * R.J i
abbrev weighted_l1_ball (A : adelic_structure) := ultraproduct_metric_quotient R.U (fun _ => A.M.F) (fun _ => 0) fun i => 1 / (lam i : ℝ)
def homogeneous_eval_membership_relation (y : ℕ → A.M.F) (x : weighted_l1_ball R lam A) : Prop := good_sequence_properties d R lam y ∧ ∃ h, x = SeparationQuotient.mk ⟨y, h⟩
def specialized_witness_weighted_valuation_3 (a : ℝ≥0) : Set (weighted_l1_ball R lam A) :=
  {x | ∃ y, homogeneous_eval_membership_relation d R lam y x ∧ ∀ᶠ i in (R.U : Filter ℕ), matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y i) ⌈(a : ℝ) * lam i⌉₊}
def recursive_splitting_tree : Set (weighted_l1_ball R lam A) := {x | ∃ y, homogeneous_eval_membership_relation d R lam y x} ∩ closure (⋃ a, specialized_witness_weighted_valuation_3 d R lam a)
noncomputable def scaled_metric (x : weighted_l1_ball R lam A) : ℝ :=
  sInf {r | ∃ y, homogeneous_eval_membership_relation d R lam y x ∧ r = ultrafilter_limit_ennreal R.U fun i => d.D (y i) / ((lam i : ℝ) ^ 2 * R.J i)}
def reduction_data_structure_perturbed_var_map_bounds (x : weighted_l1_ball R lam A) (w : ∀ p : ℕ × Nat.Primes, (A.res p.2).M.F) : Prop :=
  ∃ y, homogeneous_eval_membership_relation d R lam y x ∧ (fun p => dist (A.res_functorial_map p.2 (y p.1)) (w p)) =o[R.density_zero_filter_primes] fun p => (lam p.1 : ℝ)
end periodicity_data_structure

structure mirror_pair_structure (R : ultrafilter_growth_data) where
  A : adelic_structure
  d : entropy_structure A
  c₀ : ℝ
  hA : d.good_curve_structure c₀
  lam : ℕ → ℕ
  lam_tendsto_at_top_asymptotic_bounds_and_scaling : Tendsto lam atTop atTop
  group_order_times_T_power_bound : ∀ᶠ i in atTop, Real.log (R.J i) ≤ lam i
  lam_bound_exp : ∀ᶠ i in atTop, (lam i : ℝ) ≤ R.J i ^ (1 / 20 : ℝ)
  κ : ℝ
  κ₁ : ℝ
  kappa_pos_2 : 0 < κ
  derivation_value_valuation_bound : ℕ → ℝ
  mirror_seq : ℕ → ℝ
  deriv_val_tendsto : Tendsto (fun i => derivation_value_valuation_bound i / (lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 κ)
  ratio_tendsto : Tendsto (fun i => mirror_seq i / lam i) (R.U : Filter ℕ) (𝓝 κ₁)
  ζ : ∀ p : ℕ × Nat.Primes, greedy_basis_inductive (p := p.2) (A.res p.2) R.n
  weighted_sum_is_homomorphism : ∀ᶠ p in R.density_zero_filter_primes, minkowski_functional_axioms (ζ p) (derivation_value_valuation_bound p.1) (mirror_seq p.1) (lam p.1)
  combined_degree_parameter_is : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin R.n → ℝ≥0) (k : ℕ) (ε : ℝ), α ≠ γ →
    interleave_condition (fun j => a (α, j)) (fun j => a (γ, j)) → 0 < ε →
    ∀ᶠ p in R.density_zero_filter_primes, explicit_root_height_bound (ζ p) (derivation_value_valuation_bound p.1) α γ a k (ε * (lam p.1 : ℝ) ^ 2)
  lift : ∀ z, R.sequence_growth_bounds z → ∀ j : Fin R.n, ∃ (L : indexed_integer_family_abbrev) (y : ℕ → A.M.F) (E : _), R.distribution_approximation L z ∧ good_sequence_properties d R lam y ∧
    ultrafilter_limit_ennreal R.U (fun i => d.D (y i) / ((lam i : ℝ) ^ 2 * R.J i)) ≤ (j + 1) * κ * R.S_bound z ∧ R.zmod_equidistribution_main (fun _ : Unit => L) E ∧
    (fun p => dist (A.res_functorial_map p.2 (y p.1)) (ζ p (E p) (Pi.single ((), j) 1))) =o[R.density_zero_filter_primes] fun p => (lam p.1 : ℝ)

end entropy_decomposition_determinant.measure_minkowski_constructions
