module

public import Proofs.filter_moment_lower_bound
public import Proofs.orthogonal_cone_family
public import Proofs.cone_set_integrability
public import Proofs.step_function_approximation_2
public import Proofs.convolution_measurable_entropy
public import Proofs.convex_cone_partial_sums
public import Proofs.sum_map_equivariance
public import Proofs.independent_rename_partition
public import Proofs.independent_family_props
public import Proofs.inner_product_boxplus_ops
public import Proofs.inner_product_identities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.filter_sum_approximation

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {r n : ℕ}

private theorem indicator_function_bound {𝒥 : Set ℝ} (jacket_instance : MeasurableSet 𝒥) (hrn : r ≤ n) (t : ℝ≥0) :
    all_satisfy_predicate n (t • decreasing_scalar_cone_sequence r r (𝒥.indicator fun _ => (1 : ℝ≥0))) := fun i => by
  rw [spectral_character_approximation.orthogonal_cone_family.cone_component_formula]
  refine additive_combinatorics_sieve.step_function_approximation.scalar_mul_preserves_bound (additive_combinatorics_sieve.Cone.cone_unit_satisfies (measurable_const.indicator jacket_instance) ⟨1, fun μ => ?_⟩ hrn) _
  by_cases h : μ ∈ 𝒥
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]

theorem filter_bound_with_measure (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hp : 7 ≤ p) (hrp : r < p) (hn : 1 ≤ n) (hrn : r ≤ n)
    {κ : ℕ} {Z : product_finite_type → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) {tag_of : ℝ≥0} (h_pos_zero_two : 1 ≤ tag_of)
    {𝒥 : Set ℝ} (jacket_instance : MeasurableSet 𝒥) (complex_structure_sq : 𝒥 ⊆ open_interval_one_to_p p) :
    stabilizer_of_coloring Z (entropy_decomposition_determinant.probabilistic_independence_bounds.step_indicator_diff_orthogonal_pair_lattice_steps W (tag_of * r) (filter_construction_sieve_constructions_3 S tag_of 𝒥 Z)) ∧
    ∀ t : mono_data r, all_satisfy_predicate n t → (∀ i j μ, t i j μ ≤ 1) → ∀ u : option_int_type,
      inner_product_form (filter_construction_sieve_constructions_3 S tag_of 𝒥 Z) (span_of_finset_pairwise Finset.univ fun k : Fin κ => cone_family_by_option_int S n t (fun ω => Z ω k) u) -
                          tag_of * r * κ * cone_self_pairing_sum p n t ≤
        inner_product_form (entropy_decomposition_determinant.probabilistic_independence_bounds.step_indicator_diff_orthogonal_pair_lattice_steps W (tag_of * r) (filter_construction_sieve_constructions_3 S tag_of 𝒥 Z))
          (span_of_finset_pairwise Finset.univ fun k : Fin κ => cone_family_by_option_int S n t (fun ω => Z ω k) u) := by
  have h_set_eq_2 : ∀ k, uniform_random_variable fun ω => Z ω k := fun k =>
    one_point_weighted_sum_probabilistic_independence_bounds.comp (surjective_add_hom_is_measurable (Pi.evalAddMonoidHom (fun _ : Fin κ => Fin (r + 1) → ZMod (p ^ n)) k)
      fun y => ⟨fun _ => y, rfl⟩)
  have h_sum_elim_eq : ∀ k : Fin κ, measurable_wrt (fun ω => Z ω k) Z := fun k ω ω' h => by simp only [h]
  have stabilizer_fixed_pt_11 : ∀ t : mono_data r, all_satisfy_predicate n t → ∀ u : option_int_type,
      stabilizer_of_coloring Z (span_of_finset_pairwise Finset.univ fun k : Fin κ => cone_family_by_option_int S n t (fun ω => Z ω k) u) := fun t ht u =>
    (fixed_set_of_cocycle_nonempty_closed (X := W.M.F) Z).1.span_of_finset_pairwise fun k _ => (cone_eval_is_nonneg S ht (h_set_eq_2 k) u).mono (h_sum_elim_eq k)
  have h_bdd_support : stabilizer_of_coloring Z (filter_construction_sieve_constructions_3 S tag_of 𝒥 Z) :=
    (fiber_nonempty_probabilistic_independence_bounds (W := W) Z).fib _ _ _ fun x _ => stabilizer_fixed_pt_11 _ (indicator_function_bound jacket_instance hrn _) _
  refine ⟨flow_preserves_measurability one_point_weighted_sum_probabilistic_independence_bounds.1 h_bdd_support _, fun t ht _ u => ?_⟩
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := one_point_weighted_sum_probabilistic_independence_bounds.1
  have divisibility_prop : measurable_wrt Z (coordinate_projection_probabilistic_independence_bounds J) := fun ω ω' h => left_kernel_of_one_minus_eps fun i hi => congrFun h ⟨i, hi⟩
  have hB : (partition_block.identity_basis J).Is (coordinate_projection_probabilistic_independence_bounds J) := independent_family_measure.is_iff_ker_eq_independent_family_measure_3.mpr (ker_indicator_eq_partition J)
  have boolean_component_weight := (stabilizer_fixed_pt_11 t ht u).mono divisibility_prop
  rw [eq_G_minus hB (h_bdd_support.mono divisibility_prop)]
  have h1 := (projection_properties_probabilistic_independence_bounds_3 (fixed_set_of_cocycle_nonempty_closed (X := W.M.F) (coordinate_projection_probabilistic_independence_bounds J)).1 (fixed_set_of_cocycle_nonempty_closed (X := W.M.F) (coordinate_projection_probabilistic_independence_bounds J)).2
    (filter_construction_sieve_constructions_3 S tag_of 𝒥 Z ⊞₂ (tag_of * r : ℝ≥0) • (partition_block.identity_basis J).tag_negate W)).2.2.1 _ boolean_component_weight
  have h2 := inner_product_identities.additive_pairing (span_of_finset_pairwise Finset.univ fun k : Fin κ => cone_family_by_option_int S n t (fun ω => Z ω k) u)
    (filter_construction_sieve_constructions_3 S tag_of 𝒥 Z) ((tag_of * r : ℝ≥0) • (partition_block.identity_basis J).tag_negate W)
  have h3 := pairing_finset_sum ((partition_block.identity_basis J).tag_negate W) Finset.univ fun k : Fin κ => cone_family_by_option_int S n t (fun ω => Z ω k) u
  have h4 : ∀ k ∈ (Finset.univ : Finset (Fin κ)),
      -cone_self_pairing_sum p n t ≤ inner_product_form ((partition_block.identity_basis J).tag_negate W) (cone_family_by_option_int S n t (fun ω => Z ω k) u) := fun k _ => by
    rw [inner_product_identities.inner_symm_normed_cone_structure]; exact cone_eval_pairing_lower_bound S ht (h_set_eq_2 k) u _
  have h5 := Finset.sum_le_sum h4
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h5
  rw [inner_product_identities.inner_smul_right_normed_cone_structure, inner_product_identities.inner_symm_normed_cone_structure _ (filter_construction_sieve_constructions_3 S tag_of 𝒥 Z),
    inner_product_identities.inner_symm_normed_cone_structure _ ((partition_block.identity_basis J).tag_negate W),
    inner_product_identities.inner_symm_normed_cone_structure _ (filter_construction_sieve_constructions_3 S tag_of 𝒥 Z ⊞₂ (tag_of * r : ℝ≥0) • (partition_block.identity_basis J).tag_negate W)] at h2
  have hθ : (0 : ℝ) ≤ ((tag_of * r : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  have reduction_coordinate_height_dichotomy := mul_le_mul_of_nonneg_left (h5.trans h3) hθ
  push_cast at reduction_coordinate_height_dichotomy h2 ⊢
  unfold preserves_truncation
  linarith

end spectral_character_approximation.Filter.filter_sum_approximation
