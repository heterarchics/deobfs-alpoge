import Proofs.sieve_approximation_defs

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.ultraproduct_transfer_framework
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E.homogeneous_eval_membership_relation

variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ}

def renaming_disjoint_prop (I : Finset pair_index_type_entropy_decomposition_determinant) (g : exists_renaming_subgroup) : Prop := ∃ K : Finset pair_index_type_entropy_decomposition_determinant, Disjoint I K ∧ Renaming g.1 K

def bounded_by_product_decomp (S : chain_threshold_structure d n) (I : Finset pair_index_type_entropy_decomposition_determinant) (y : A.M.F) (e m : ℝ) : Prop :=
  S.almost_every_def m fun P => ∃ (Γ : Type) (E : product_finite_type → Γ) (w : (A.res P).M.F), Indep E (probabilistic_independence_bounds.coordinate_projection_probabilistic_independence_bounds I) ∧
    (∀ h : exists_renaming_subgroup, loc_rename h E = E → h • w = w) ∧ dist (A.res_functorial_map P y) w ≤ e

def uniform_independent_approximation (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ] (F : σ → integer_valued_function) (y : A.M.F) (e p m : ℝ) : Prop :=
  S.almost_every_def m fun P => ∀ E : σ → product_finite_type → ZMod ((P : ℕ) ^ n), good_polynomial_condition_approximation_framework ((P : ℕ) ^ n) F E p →
    ∃ w : (A.res P).M.F, (∀ h : exists_renaming_subgroup, (∀ α, loc_rename h (E α) = E α) → h • w = w) ∧ dist (A.res_functorial_map P y) w ≤ e

def independent_pair_structure (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ] (I : Finset pair_index_type_entropy_decomposition_determinant) (F : σ → integer_valued_function) (g : exists_renaming_subgroup) (p m : ℝ) : Prop :=
  S.almost_every_def m fun P => ∃ E : σ → product_finite_type → ZMod ((P : ℕ) ^ n), good_polynomial_condition_approximation_framework ((P : ℕ) ^ n) F E p ∧
    Indep (fun ω α => loc_rename g⁻¹ (E α) ω) (probabilistic_independence_bounds.coordinate_projection_probabilistic_independence_bounds I)

structure weighted_potential_structure (S : chain_threshold_structure d n) (I : Finset pair_index_type_entropy_decomposition_determinant) (Φ : A.M.F → ℝ) (a a' μ : ℝ) : Prop where
  box : ∀ y z : A.M.F, S.main_arithmetic_geometry_results y → S.main_arithmetic_geometry_results z → Φ y + Φ z - μ ≤ Φ (y ⊞₂ z)
  inv : ∀ (g : exists_renaming_subgroup) (y : A.M.F), renaming_disjoint_prop I g → S.main_arithmetic_geometry_results y → Φ y - a' * norm_from_origin y.shift_by_neg_mean ≤ Φ (g • y)
  le : ∀ y : A.M.F, S.main_arithmetic_geometry_results y → Φ y ≤ a * norm_from_origin y.shift_by_neg_mean

end bounded_height_framework.E.ultraproduct_transfer_framework
