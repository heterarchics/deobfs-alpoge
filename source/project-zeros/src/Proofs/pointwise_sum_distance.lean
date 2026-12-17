module
public import Proofs.sieve_weighted_indicator
public import Proofs.renaming_dependent_functions
public import Proofs.independent_family_props

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.normalization_structure.independent_family_pair_2
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space

theorem pairwise_indep_sum {Γ : Type} [Fintype Γ] [AddCommGroup Γ] {E E' : product_finite_type → Γ} (h : uniform_random_variable (shifted_pair E E')) :
    uniform_random_variable fun ω => E ω + E' ω := by
  let e : Γ × Γ ≃ Γ × Γ :=
    { toFun := fun p => (p.1 + p.2, p.2)
      invFun := fun p => (p.1 - p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h2 : uniform_random_variable (shifted_pair (fun ω => E ω + E' ω) E') := indep_equiv_map h e
  exact indep_fst h2

theorem equivalence_distance_bound {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {Γ : Type} [Fintype Γ] [AddCommGroup Γ]
    {x y : (product_finite_type → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {E₀ w_target : product_finite_type → Γ} (h₀ : uniform_random_variable (shifted_pair E₀ w_target))
    {δ : ℝ} (hd : dist (x (fun ω => E₀ ω + w_target ω) ⊞₂ y w_target) (x E₀ ⊞₂ y w_target) ≤ δ) : approx_pair_shift_probabilistic_independence_bounds_2 δ x y := by
  intro E E' hE
  obtain ⟨g, hg, hg'⟩ := conj_pair_local h₀.1 hE.1 (independent_implies_2 h₀ hE)
  subst hg hg'
  have e1 : x (fun ω => loc_action g E₀ ω + loc_action g w_target ω) = g • x (fun ω => E₀ ω + w_target ω) := by
    rw [hx g _ (pairwise_indep_sum h₀)]
    rfl
  rw [e1, ← hx g E₀ (indep_fst h₀), ← hy g w_target (pair_independent_snd h₀)]
  simp only [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, ← admissible_structure_entropy_decomposition_determinant.action_preserves_addition_admissible_group_action, (W.action_isometry_admissible_group_action g).dist_eq]
  exact hd

end spectral_character_approximation.normalization_structure.independent_family_pair_2
