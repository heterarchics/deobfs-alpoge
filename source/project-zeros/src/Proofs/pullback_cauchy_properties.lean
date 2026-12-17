module
public import Proofs.empty_module_6
public import Proofs.bit_decode_coordinate_bounds
import Proofs.setoid_comap_filtration

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
set_option warn.classDefReducibility false
universe u

namespace path_x
variable {I I' : Finset pair_index_type_entropy_decomposition_determinant} {x x' : path_x pair_index_type_entropy_decomposition_determinant} (k : ℕ)
set_option linter.unusedVariables false in
theorem pull_preserves_properties_admissible_path_inner_product (hx : x.filtration_data_field_galois_approximation) (h : x.is_valid_path I) : (x.pull k).filtration_data_field_galois_approximation ∧ (x.pull k).is_valid_path (pair_index_type_entropy_decomposition_determinant.function_from_p k I) :=
  approximation_probability_convergence.pull_preserves_properties_admissible_path_inner_product k h
theorem disjoint_pull_preserves_disjointness (h : Disjoint I I') (k' : ℕ) : Disjoint (pair_index_type_entropy_decomposition_determinant.function_from_p k I) (pair_index_type_entropy_decomposition_determinant.function_from_p k' I') := by
  refine Finset.disjoint_left.2 fun b hb hb' => ?_
  obtain ⟨n, hn, j, -, rfl⟩ := approximation_probability_convergence.mem_approx_index_set_iff.1 hb
  obtain ⟨n', hn', j', -, e⟩ := approximation_probability_convergence.mem_approx_index_set_iff.1 hb'
  obtain ⟨rfl, -⟩ := approximation_probability_convergence.child_index_injective e
  exact Finset.disjoint_left.1 h hn hn'
theorem pull_is_additive (x x' : path_x pair_index_type_entropy_decomposition_determinant) : (x.add x').pull k = (x.pull k).add (x'.pull k) := by
  funext t
  by_cases ht : t ≤ 0 <;> simp [path_x.pull, path_x.add, ht]
  rfl

private theorem pull_via_setoid_comap {x : path_x pair_index_type_entropy_decomposition_determinant} {t : ℝ} (ht : 0 < t) :
    x.pull k t = Setoid.comap (pair_index_type_entropy_decomposition_determinant.approx k) (x t) := by
  simp only [path_x.pull, not_le.2 ht, ↓reduceIte]

private theorem monotonicity_of_admissible_path_inner_product {J : Finset Nat_index_type} {y z : path_x Nat_index_type} (hy : y.filtration_data_field_galois_approximation) {s : ℝ}
    (hs : s ≤ 0) (hz : z.filtration_data_field_galois_approximation) (hzJ : z.is_valid_path J) (t : ℝ) : y.for_large_Z_power J s ≤ z.for_large_Z_power J t := by
  rw [approximation_probability_convergence.extension_is_bot_for_nonpositive hy hs]
  rcases le_or_gt t 0 with ht | ht
  · rw [approximation_probability_convergence.extension_is_bot_for_nonpositive hz ht]
  · exact (approximation_probability_convergence.restriction_eq_on_I hzJ ht).symm ▸ hzJ.pos t ht

set_option linter.unusedVariables false in
theorem pull_preserves_relation_admissible_path_inner_product_3 (hx : x.filtration_data_field_galois_approximation) (hx' : x'.filtration_data_field_galois_approximation) (h : comparable_admissible_path_inner_product I x x') :
    comparable_admissible_path_inner_product (pair_index_type_entropy_decomposition_determinant.function_from_p k I) (x.pull k) (x'.pull k) := by
  obtain ⟨hI, hI', hc⟩ := h
  obtain ⟨c, left_kernel_of_one_minus_eps⟩ := approximation_probability_convergence.pull_preserves_properties_admissible_path_inner_product k hI
  obtain ⟨c', hJ'⟩ := approximation_probability_convergence.pull_preserves_properties_admissible_path_inner_product k hI'
  refine ⟨left_kernel_of_one_minus_eps, hJ', fun s t => ?_⟩
  rcases le_or_gt s 0 with hs | hs
  · exact Or.inl (monotonicity_of_admissible_path_inner_product c hs c' hJ' t)
  rcases le_or_gt t 0 with ht | ht
  · exact Or.inr (monotonicity_of_admissible_path_inner_product c' ht c left_kernel_of_one_minus_eps s)
  rw [approximation_probability_convergence.restriction_eq_on_I left_kernel_of_one_minus_eps hs, approximation_probability_convergence.restriction_eq_on_I hJ' ht, pull_via_setoid_comap k hs, pull_via_setoid_comap k ht]
  have e := hc s t
  rw [approximation_probability_convergence.restriction_eq_on_I hI hs, approximation_probability_convergence.restriction_eq_on_I hI' ht] at e
  exact e.imp (fun e => approximation_probability_convergence.sub_comap_mono _ e) (fun e => approximation_probability_convergence.sub_comap_mono _ e)
theorem relation_tendsto_limit (hx : x.filtration_data_field_galois_approximation) (hx' : x'.filtration_data_field_galois_approximation) (h : comparable_admissible_path_inner_product I x x') :
    Tendsto (fun k => pairing_formula_via_coefficients (pair_index_type_entropy_decomposition_determinant.function_from_p k I) (x.pull k) (x'.pull k)) atTop (𝓝 (pairing_formula_via_coefficients I x x')) :=
  approximation_probability_convergence.relation_tendsto_limit hx hx' h.1 h.2.1
end path_x

theorem mass_distribution_structure_entropy_decomposition_determinant_3.pull_yields_cauchy_sequence (m : mass_distribution_structure_entropy_decomposition_determinant_3 Nat_index_type) {x : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.filtration_data_field_galois_approximation) :
    CauchySeq fun k => m.F (x.pull k) := by
  obtain ⟨I, hI⟩ := hx.1
  refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hF⟩ := approximation_probability_convergence.move_continuity m hI (half_pos hε)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((∑ n ∈ I, class_with_size_at_least_two.size n : ℝ) / δ) one_lt_two
  refine ⟨k, fun n hn => ?_⟩
  have left_kernel_of_one_minus_eps : pair_index_type_entropy_decomposition_determinant.function_from_p k I ⊆ pair_index_type_entropy_decomposition_determinant.function_from_p n I := approximation_probability_convergence.approx_index_set_mono hn subset_rfl
  rw [div_lt_iff₀ hδ] at hk
  rw [approximation_probability_convergence.pull_equals_approx, approximation_probability_convergence.pull_equals_approx, dist_comm]
  refine lt_of_le_of_lt (hF (pair_index_type_entropy_decomposition_determinant.function_from_p n I) (pair_index_type_entropy_decomposition_determinant.approx k) (pair_index_type_entropy_decomposition_determinant.approx n)
    (approximation_probability_convergence.approx_index_set_covers_measure left_kernel_of_one_minus_eps) (approximation_probability_convergence.approx_index_set_covers_measure subset_rfl)
    ((approximation_probability_convergence.approx_disagreement_sum_bound hn left_kernel_of_one_minus_eps).trans ?_)) (half_lt_self hε)
  rw [div_le_iff₀ (by positivity)]
  linarith
theorem mass_distribution_structure_entropy_decomposition_determinant_3.renaming_compatibility_with_pull (m : mass_distribution_structure_entropy_decomposition_determinant_3 Nat_index_type) {I : Finset pair_index_type_entropy_decomposition_determinant} {g : Equiv.Perm (coordinate_function_space pair_index_type_entropy_decomposition_determinant)}
    (hg : Renaming g I) : ∃ h : ℕ → Equiv.Perm (coordinate_function_space Nat_index_type), (∀ k, is_renaming_perm (h k)) ∧
      ∀ x : path_x pair_index_type_entropy_decomposition_determinant, x.filtration_data_field_galois_approximation → x.is_valid_path I →
        Tendsto (fun k => dist (m.F ((x.move g).pull k)) (m.F ((x.pull k).move (h k)))) atTop (𝓝 0) := by
  obtain ⟨h, hh, hlim⟩ := approximation_probability_convergence.renaming_lifts_with_vanishing_discrepancy hg
  refine ⟨h, fun k => ⟨_, hh k⟩, fun x _ hx => Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hF⟩ := approximation_probability_convergence.move_continuity m hx (half_pos hε)
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hlim δ hδ
  refine ⟨K, fun k hk => ?_⟩
  have e₁ : (x.move g).pull k = approximation_probability_convergence.setoid_comap_def (g.symm ∘ pair_index_type_entropy_decomposition_determinant.approx k) x := rfl
  rw [e₁, approximation_probability_convergence.pull_equals_approx, approximation_probability_convergence.move_perm_composition, Real.dist_0_eq_abs,
    abs_of_nonneg dist_nonneg]
  refine lt_of_le_of_lt (hF (pair_index_type_entropy_decomposition_determinant.function_from_p k I) _ _ (fun ω ω' hω => ?_) (fun ω ω' hω => ?_) ?_)
    (half_lt_self hε)
  · exact (Renaming.renaming_inv hg).2 _ _ (approximation_probability_convergence.approx_index_set_covers_measure subset_rfl hω)
  · exact approximation_probability_convergence.approx_index_set_covers_measure subset_rfl ((Renaming.renaming_inv (hh k)).2 _ _ hω)
  · exact (le_abs_self _).trans (by simpa using (hK k hk).le)

end entropy_decomposition_determinant
