module
public import Proofs.partition_function_invariance
import Proofs.kernel_extension_decomposition

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions

namespace main_structure_measure_minkowski_constructions
variable {R : ultrafilter_growth_data} {a b c : ℕ → ℕ} (W : main_structure_measure_minkowski_constructions R a b c)
theorem inf_sequence_weighted_bound (hn : 0 < R.n) {u : ℕ → ℕ} (h : (transcendental_witness.inf u).base_change_data R) {w w' : ℕ → ℝ}
    (hw : R.sequence_growth_bounds w) (hw' : R.sequence_growth_bounds w')
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ w' i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) :
    W.tocone_framework.matrix_reduction_relation (.inf u) Set.univ w w' := by
  intro σ _ _ Z z α γ a kernel_nonzero one_point_weighted_sum_probabilistic_independence_bounds h_z_pow_eq_2 h_coord_satisfies _ hI
  subst h_z_pow_eq_2 h_coord_satisfies
  change W.ν _ (W.K (Function.update Z α (Z α + (1 : integer_sequences) • Z γ)) a) = _
  rw [one_smul]
  let y : Fin 2 → Fin R.n → ℝ≥0 := ![fun j => a (α, j), fun j => a (γ, j)]
  refine dist_le_zero.1 (cone_framework.distance_bound_via_approximation W.tocone_framework h _ _ 0 (Real.sqrt (∑ b, ∑ j : Fin R.n,
    ∑ j' : Fin R.n, (y b j : ℝ) * y b j' * ((min (j : ℕ) j' + 1) * W.κ))) fun m => ?_)
  obtain ⟨X, -, -, hX⟩ := ultrafilter_growth_data.exists_indep_family_sum_elim (τ := Fin m × Fin 2) one_point_weighted_sum_probabilistic_independence_bounds.1
    (w := fun k => ultrafilter_limit_structure_height_and_prime_bounds.shifted_weight_pair R (z γ) k.2) fun k => ultrafilter_limit_structure_height_and_prime_bounds.preserved_under_transform_admissibility_kernel_invariance hw hw' h2 k.2
  have hV : R.indexed_family_independence (Sum.elim Z X) _ := hX (fun δ _ x => x δ) z one_point_weighted_sum_probabilistic_independence_bounds
  have hV' := ultrafilter_limit_structure_height_and_prime_bounds.feasibility_preserved_under_update hV (Sum.inl_injective.ne kernel_nonzero) (by
    filter_upwards [h2, h.1, ultrafilter_limit_structure_height_and_prime_bounds.log_j_nonneg_admissibility_kernel_invariance_3] with i hi hu left_kernel_of_one_minus_eps
    have : 0 ≤ Real.log (u i) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ (transcendental_witness.inf u).u i))
    change z γ i + _ ≤ z α i
    linarith)
  have hF := cone_framework.compatible_family_truncated_gauge_approximation.locally_orthogonal_of_pointwise hV
  have hF' := cone_framework.compatible_family_truncated_gauge_approximation.locally_orthogonal_of_pointwise hV'
  refine ⟨_, inferInstance, _, _, ultrafilter_limit_structure_height_and_prime_bounds.ext m a, ultrafilter_limit_structure_height_and_prime_bounds.ext m a, ultrafilter_limit_structure_height_and_prime_bounds.support_image σ y,
    ultrafilter_limit_structure_height_and_prime_bounds.support_image σ y, hF', hF, prime_depth_property_univ W hn h (h.2.2 u rfl) _ _ hV' fun _ => Set.mem_univ _,
    prime_depth_property_univ W hn h (h.2.2 u rfl) _ _ hV fun _ => Set.mem_univ _, ?_,
        ultrafilter_limit_structure_height_and_prime_bounds.k_function_extension_decomposition W.tocone_framework hF a,
    fun l => ultrafilter_limit_structure_height_and_prime_bounds.k_invariant_under_update W.tocone_framework hF hF' y l, fun l => ?_, fun l l' hl => ?_, fun l => ?_⟩
  · rw [ultrafilter_limit_structure_height_and_prime_bounds.k_function_extension_decomposition W.tocone_framework hF' a, Function.update_comp_eq_of_injective _ Sum.inl_injective]
    rfl
  · refine (le_abs_self _).trans (Real.abs_le_sqrt (le_of_eq ?_))
    rw [normed_lattice_class.norm_sq_of_G_eq_j_times_v, ultrafilter_limit_structure_height_and_prime_bounds.k_pairing_formula W.tocone_framework hF', ite_eq_left_iff]
    exact fun e => absurd rfl e
  · exact (ultrafilter_limit_structure_height_and_prime_bounds.k_pairing_formula W.tocone_framework hF' y l l').trans (ite_eq_right_iff.2 fun e => absurd e hl)
  · rw [ultrafilter_limit_structure_height_and_prime_bounds.nu_kernel_invariant_under_simple_update W hn h (ultrafilter_limit_structure_height_and_prime_bounds.cross_term_bound_for_distinct_indices kernel_nonzero h1 h2 l) hV
      (by simpa [y, ultrafilter_limit_structure_height_and_prime_bounds.ext, ultrafilter_limit_structure_height_and_prime_bounds.support_image] using hI) (fun j => by simp [y, ultrafilter_limit_structure_height_and_prime_bounds.ext,
          ultrafilter_limit_structure_height_and_prime_bounds.support_image])
      fun j => by simp [y, ultrafilter_limit_structure_height_and_prime_bounds.ext, ultrafilter_limit_structure_height_and_prime_bounds.support_image]]
    exact (dist_self _).le
theorem depth_positive_weighted_bound (hn : 0 < R.n) {𝔭 : transcendental_witness} (h : 𝔭.base_change_data R) (hd : 0 < 𝔭.depth R) {w w' : ℕ →
    ℝ} (hw : R.sequence_growth_bounds w)
    (hw' : R.sequence_growth_bounds w') (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (𝔭.u i) + Real.log (R.J i) ≤ w' i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (𝔭.u i) + 5 * Real.log (R.J i) ≤ w i) :
    W.tocone_framework.matrix_reduction_relation 𝔭 Set.univ w w' := by
  cases 𝔭 with
  | fin u => exact W.tower_existence_from_log_growth_bounds hn h hd hw hw' h1 h2
  | inf u => exact W.inf_sequence_weighted_bound hn h hw hw' h1 h2
end main_structure_measure_minkowski_constructions

end entropy_decomposition_determinant.measure_minkowski_constructions
