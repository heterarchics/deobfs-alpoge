module

public import Proofs.partition_weight_growth
import Proofs.kernel_weight_growth_bounds

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions

namespace main_structure_measure_minkowski_constructions
variable {R : ultrafilter_growth_data} {a b c : ℕ → ℕ} (W : main_structure_measure_minkowski_constructions R a b c)
theorem inf_weighted_log_bound (hn : 0 < R.n) {u : ℕ → ℕ} (h : (place_type_measure_minkowski_constructions.inf u).valid_encoding_structure_conditional_midpoint_protocol R) {w w' : ℕ → ℝ}
    (hw : R.sequence_growth_bounds w) (hw' : R.sequence_growth_bounds w')
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ w' i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) :
    W.tocone_framework.field_lifting_and_implicit_function (.inf u) Set.univ w w' := by
  intro σ _ _ Z z α γ x kernel_nonzero morphism_evaluation_at_points hα hγ _ hx
  subst hα hγ
  let y : Fin 2 → Fin R.n → ℝ≥0 := ![fun j => x (α, j), fun j => x (γ, j)]
  rw [place_type_measure_minkowski_constructions.summand_weight, one_smul]
  refine dist_le_zero.1 (W.tocone_framework.distance_bound_via_approximation_data_indexed_family_kernel h _ _ 0
    √(∑ b, ∑ j : Fin R.n, ∑ j' : Fin R.n, (y b j : ℝ) * y b j' * ((min (j : ℕ) j' + 1) * W.κ)) fun m => ?_)
  obtain ⟨C, -, -, hC⟩ := ultrafilter_growth_data.exists_independent_family_with_extension_property morphism_evaluation_at_points.1 fun k : Fin m × Fin 2 => ultrafilter_limit_structure_height_and_prime_bounds.shifted_weight_preserves_growth_condition hw hw' h2 k.2
  have indexed_family_indep : R.indexed_family_independence (Sum.elim Z C) _ := hC (fun β _ v => v β) z morphism_evaluation_at_points
  have h_merge_vectors := ultrafilter_limit_structure_height_and_prime_bounds.merge_two_admissible_vectors indexed_family_indep (Sum.inl_injective.ne kernel_nonzero) (by
    filter_upwards [h2, ultrafilter_limit_structure_height_and_prime_bounds.log_j_nonneg_admissibility_kernel_invariance_2] with i h₁ h₂
    change z γ i + Real.log (R.J i) ≤ z α i
    linarith [Real.log_natCast_nonneg (u i)])
  have fg_implies_finite_span := cone_framework.good_tuple_structure_truncated_gauge_approximation.is_good_family_intro indexed_family_indep
  have height_fintype_bind_le := cone_framework.good_tuple_structure_truncated_gauge_approximation.is_good_family_intro h_merge_vectors
  have clean := @W.p_adic_property_univ R a b c hn _ h (h.2.2 u rfl)
  refine ⟨_, inferInstance, _, _, ultrafilter_limit_structure_height_and_prime_bounds.ext m x, ultrafilter_limit_structure_height_and_prime_bounds.ext m x, ultrafilter_limit_structure_height_and_prime_bounds.indicator_embed σ y, ultrafilter_limit_structure_height_and_prime_bounds.indicator_embed σ y, height_fintype_bind_le, fg_implies_finite_span,
    clean _ _ h_merge_vectors fun _ => trivial, clean _ _ indexed_family_indep fun _ => trivial, ?_, ultrafilter_limit_structure_height_and_prime_bounds.ext_K_composition _ fg_implies_finite_span x,
    ultrafilter_limit_structure_height_and_prime_bounds.kernel_invariant_under_update_admissibility_kernel_invariance_2 _ fg_implies_finite_span height_fintype_bind_le y, fun l => ?_, fun l l' e => ?_, fun l => dist_le_zero.2 ?_⟩
  · rw [ultrafilter_limit_structure_height_and_prime_bounds.ext_K_composition _ height_fintype_bind_le, Function.update_comp_eq_of_injective _ Sum.inl_injective]
    rfl
  · refine Real.le_sqrt_of_sq_le (le_of_eq ?_)
    rw [normed_lattice_class.rep_norm_squared, ultrafilter_limit_structure_height_and_prime_bounds.kernel_pair_inner_product_formula _ height_fintype_bind_le, ite_eq_left rfl]
  · exact (ultrafilter_limit_structure_height_and_prime_bounds.kernel_pair_inner_product_formula _ height_fintype_bind_le y l l').trans (ite_eq_right e)
  · refine ultrafilter_limit_structure_height_and_prime_bounds.inf_measure_invariance_under_gamma_update W hn h (ultrafilter_limit_structure_height_and_prime_bounds.cross_component_bound kernel_nonzero h1 h2 l) indexed_family_indep ?_ (fun j => ?_) fun j => ?_
    · simpa [ultrafilter_limit_structure_height_and_prime_bounds.ext, ultrafilter_limit_structure_height_and_prime_bounds.indicator_embed, y] using hx
    · simp [ultrafilter_limit_structure_height_and_prime_bounds.ext, ultrafilter_limit_structure_height_and_prime_bounds.indicator_embed, y]
    · simp [ultrafilter_limit_structure_height_and_prime_bounds.ext, ultrafilter_limit_structure_height_and_prime_bounds.indicator_embed, y]
theorem point_weighted_log_bound (hn : 0 < R.n) {𝔭 : place_type_measure_minkowski_constructions} (h : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) (hd : 0 < 𝔭.depth R) {w w' : ℕ → ℝ} (hw : R.sequence_growth_bounds w)
    (hw' : R.sequence_growth_bounds w') (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (𝔭.u i) + Real.log (R.J i) ≤ w' i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (𝔭.u i) + 5 * Real.log (R.J i) ≤ w i) :
    W.tocone_framework.field_lifting_and_implicit_function 𝔭 Set.univ w w' := by
  cases 𝔭 with
  | fin u => exact W.tower_property_from_weight_bounds hn h hd hw hw' h1 h2
  | inf u => exact W.inf_weighted_log_bound hn h hw hw' h1 h2
end main_structure_measure_minkowski_constructions

end entropy_decomposition_determinant.measure_minkowski_constructions
