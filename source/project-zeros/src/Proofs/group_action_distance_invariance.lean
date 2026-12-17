module
public import Proofs.digit_approximation
public import Proofs.additive_comb_sieve
public import Proofs.coordinate_dependence_reindex

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space

theorem exceptional_set_density_prop.loc_action {m : ℕ} [NeZero m] {τ : ℝ} {E : product_finite_type → ZMod m} {V : product_finite_type → ℤ} (h : exceptional_set_density_prop τ E V) (hV : Loc V)
    (g : equiv_relabeling_as_monodromy_matrix) : exceptional_set_density_prop τ (loc_action g E) (loc_action g V) := by
  refine ⟨h.1.loc_action g, ?_⟩
  have hA : Loc fun ω => E ω ≠ slice_by_fixed_q m V ω := by
    obtain ⟨I, hI⟩ := h.1.1
    obtain ⟨J, left_kernel_of_one_minus_eps⟩ := hV
    refine ⟨I ∪ J, fun ω ω' hω => ?_⟩
    have h1 : E ω = E ω' := hI fun i hi => hω i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inl hi)
    have h2 : V ω = V ω' := left_kernel_of_one_minus_eps fun i hi => hω i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inr hi)
    simp only [slice_by_fixed_q, h1, h2]
  have e : (fun ω => entropy_decomposition_determinant.probabilistic_independence_bounds.loc_action g E ω ≠ slice_by_fixed_q m (entropy_decomposition_determinant.probabilistic_independence_bounds.loc_action g V) ω) =
      entropy_decomposition_determinant.probabilistic_independence_bounds.loc_action g (fun ω => E ω ≠ slice_by_fixed_q m V ω) := rfl
  rw [e, prob_action_invariant g hA]
  exact h.2

theorem main_construction_data_additive_combinatorics_sieve.reduction_dist_gal_invariance (w : main_construction_data_additive_combinatorics_sieve) (P : Nat.Primes) (g : equiv_relabeling_as_monodromy_matrix) (y : w.A.M.F) {γ : ℝ → ℝ≥0}
    (hγ : measurable_bdd_above_on_Ico (P : ℕ) (step_indicator_diff_orthogonal_pair_lattice_steps P γ)) {e : product_finite_type → ZMod (P : ℕ)} (he : uniform_random_variable e) :
    dist (w.A.field_map P (g • y)) (w.filter_set_def P γ e) = dist (w.A.field_map P y) (w.filter_set_def P γ (loc_action g⁻¹ e)) := by
  have hb : g⁻¹ • w.filter_set_def P γ e = w.filter_set_def P γ (loc_action g⁻¹ e) := by
    unfold main_construction_data_additive_combinatorics_sieve.filter_set_def
    rw [← Core.map_preserves_group_smul, (w.digits P).eqv _ hγ g⁻¹ e he]
  rw [projection_commutes_with_smul_probabilistic_independence_bounds_3, ← smul_inv_smul g (w.filter_set_def P γ e), hb, _root_.dist_smul]

end additive_combinatorics_sieve
