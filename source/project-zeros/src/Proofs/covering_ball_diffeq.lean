module

public import Proofs.approximate_map_existence
public import Proofs.ultrapower_limits
public import Proofs.compatible_embedding_bound
public import Proofs.scaled_point_transfer
public import Proofs.normed_cone_level_properties
import Proofs.isometry_action_invariance
import Proofs.spectral_embedding_isometry

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open full_equivalence_data
private theorem sum_sq_le_two_norm_sq {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {σ u w : X}
    (hu : norm_from_origin u ^ 2 ≤ inner_product_form σ u) (hw : norm_from_origin w ^ 2 ≤ inner_product_form σ w) (h : inner_product_form u w ≤ 0) :
    norm_from_origin u ^ 2 + norm_from_origin w ^ 2 ≤ norm_from_origin σ ^ 2 := by
  nlinarith [additive_pairing σ u w, norm_sq_expansion u w, (le_abs_self _).trans (inner_le_norm_mul_norm_normed_cone_structure_3 σ (u ⊞₂ w)),
    sq_nonneg (norm_from_origin σ - norm_from_origin (u ⊞₂ w)), norm_nonneg_normed_cone_structure_3 σ, norm_nonneg_normed_cone_structure_3 (u ⊞₂ w)]

open partial_spectral_sum_embedding in
theorem exists_covering_ball_with_small_radius {h_valuation_subring_3 O₁ : equivariant_module K (eventually_basis_fixing_subgroup p)} (j : equivariant_morphism_structure h_valuation_subring_3.a O₁.a) (hc : complementary_pair h_valuation_subring_3.a)
    {ι : Type} [Fintype ι] (𝒢 : ι → full_equivalence_data h_valuation_subring_3.a) (h : ∀ i k, all_four_evals_vanish (𝒢 i) (𝒢 k)) (i₀ : ι) :
    ∃ (O₂ : equivariant_module K (eventually_basis_fixing_subgroup p)) (i : equivariant_morphism_structure O₁.a O₂.a) (Φ : approximation_structure_probabilistic_independence_bounds (((𝒢 i₀).map_isometry_bounded_linear_combination_extremality_2 j).map_isometry_bounded_linear_combination_extremality_2 i) 0),
      (∀ k, Φ.bounded_pairwise_condition (((𝒢 k).map_isometry_bounded_linear_combination_extremality_2 j).map_isometry_bounded_linear_combination_extremality_2 i) 0) ∧
      norm_from_origin Φ.interleaved_element_construction ^ 2 ≤ (((𝒢 i₀).map_isometry_bounded_linear_combination_extremality_2 j).map_isometry_bounded_linear_combination_extremality_2 i).S ^ 2 / 2 := by
  obtain ⟨T, ⟨E⟩⟩ := exists_ultrafilter_extension (hyperfilter ℕ) O₁.germ_dilation
  choose Φ Ψ hst h_frame_cond h_k_g_snd using fun n : ℕ =>
    existence_approximate_map_for_family h_valuation_subring_3.one 𝒢 h i₀ (Nat.one_div_pos_of_nat (n := n))
  have t0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left Nat.hyperfilter_le_atTop
  obtain ⟨Φ', ⟨unit_type_decidable, hu⟩, ⟨s_component, hs⟩, hk, -⟩ :=
    approximation_structure_probabilistic_independence_bounds.phi_limit_full E t0 fun n => (Φ n).map h_valuation_subring_3.one j
  obtain ⟨ker_cod_restrict, ⟨total_variation_distance, boolean_component_weight⟩, ⟨filtered_submodule_sequence, hw⟩, -⟩ :=
    approximation_structure_probabilistic_independence_bounds.phi_limit_full (E.lift_to_power (delta_i p)) t0 fun n => (Ψ n).map h_valuation_subring_3.one (j.lift_to_power (delta_i p))
  refine ⟨T.src, E.i, Φ', fun k => hk _ fun n => (Φ n).map_preserves_relation_quadratic_embedding_construction_3 h_valuation_subring_3.one j (h_frame_cond n k), ?_⟩
  set g := swap_as_eventually_basis_fixing_element p 0 1
  have tg : stewart_theorem_identity (hyperfilter ℕ) fun n => O₁.a.to_module_map g ((Ψ n).map h_valuation_subring_3.one (j.lift_to_power (delta_i p))).interleaved_element_construction :=
    stewart_theorem_identity.ultraconvergent_congr total_variation_distance fun n => finite_strict_complete_distance.map_preserves_matroid_filtration_valuation_4 _ _ _
  have h_map_commutes_lim : T.src.a.to_module_map g ker_cod_restrict.interleaved_element_construction = E.U.lim _ := boolean_component_weight ▸ E.ultra_limit_torsion_action_formula g total_variation_distance
  have pr : ∀ n, inner_product_form ((Φ n).map h_valuation_subring_3.one j).interleaved_element_construction (O₁.a.to_module_map g ((Ψ n).map h_valuation_subring_3.one (j.lift_to_power (delta_i p))).interleaved_element_construction) =
      inner_product_form (Φ n).interleaved_element_construction (h_valuation_subring_3.a.to_module_map g (Ψ n).interleaved_element_construction) := fun n => by
    rw [approximation_structure_probabilistic_independence_bounds.map_preserves_quadratic_embedding_construction, approximation_structure_probabilistic_independence_bounds.map_preserves_quadratic_embedding_construction]
    exact (congrArg _ (j.morphism_equivariance g _).symm).trans (inner_preserved_under_embedding j _ _)
  have hip : inner_product_form Φ'.interleaved_element_construction (T.src.a.to_module_map g ker_cod_restrict.interleaved_element_construction) ≤ 0 := by
    refine le_of_tendsto_of_tendsto' (hu ▸ h_map_commutes_lim ▸ E.U.tendsto_midpoint (fun _ => O₁.one) unit_type_decidable tg)
      (by have := t0.mul (E.U.tendsto_norm_smul_seq (fun _ => O₁.one) total_variation_distance); rwa [zero_mul] at this) fun n => ?_
    rw [pr, approximation_structure_probabilistic_independence_bounds.map_preserves_quadratic_embedding_construction, norm_preserved_under_embedding]
    exact (Φ n).transition_bound_inequality h_valuation_subring_3.one hc (hst n) (Ψ n)
  have theta_series_eq : norm_from_origin (T.src.a.to_module_map g ker_cod_restrict.interleaved_element_construction) ^ 2 ≤ inner_product_form Φ'.sig (T.src.a.to_module_map g ker_cod_restrict.interleaved_element_construction) := by
    rw [shifted_map_pairing_identities.norm_preserving_map_preserves_norm, ← ker_cod_restrict.sig_functional]
    refine le_of_tendsto_of_tendsto'
      (by have := (hw ▸ boolean_component_weight ▸ E.U.tendsto_midpoint (fun _ => O₁.one) filtered_submodule_sequence total_variation_distance).sub t0; rwa [sub_zero] at this)
      (hs ▸ h_map_commutes_lim ▸ E.U.tendsto_midpoint (fun _ => O₁.one) s_component tg) fun n => ?_
    simp only [approximation_structure_probabilistic_independence_bounds.map_preserves_sig, approximation_structure_probabilistic_independence_bounds.map_preserves_quadratic_embedding_construction]
    change inner_product_form (j.to_module_map _) (j.to_module_map _) - _ ≤ inner_product_form (j.to_module_map _) (O₁.a.to_module_map g (j.to_module_map _))
    rw [← j.morphism_equivariance, inner_preserved_under_embedding, inner_preserved_under_embedding]
    exact h_k_g_snd n
  have key := sum_sq_le_two_norm_sq (le_of_eq (Φ'.sig_functional).symm) theta_series_eq hip
  have hΨ := ker_cod_restrict.half_square_le_eval_sq T.src.one
  simp only [Φ'.sig_norm_equals_s_norm T.src.one, shifted_map_pairing_identities.norm_preserving_map_preserves_norm, S_invariant_under_isomorphism O₁.one, S_invariant_under_isomorphism h_valuation_subring_3.one,
    size_of_wrap_eq_size h_valuation_subring_3.one] at hΨ key ⊢
  linarith

theorem sum_coprincipal_collapse (O : equivariant_module K (eventually_basis_fixing_subgroup p)) {ι : Type} [Fintype ι] (𝒢 : ι → full_equivalence_data O.a)
    (h : ∀ i k, all_four_evals_vanish (𝒢 i) (𝒢 k)) (i₀ : ι) :
    ∃ (O' : equivariant_module K (eventually_basis_fixing_subgroup p)) (d : equivariant_matroid_morphism O.a O'.a) (𝒢' : ι → full_equivalence_data O'.a) (P : full_equivalence_data O'.a),
      (∀ i, d.perm_preserves_agreement_sets (𝒢 i) (𝒢' i)) ∧ (∀ i, all_four_evals_vanish (𝒢' i) P) ∧ good_pair_structure_bounded_linear_combination_extremality (𝒢' i₀) P := by
  obtain ⟨O₁, h_valuation_subring_3, d, j, h_full_equiv, hc, hd⟩ := exists_compatible_embedding_probabilistic_independence_bounds O 𝒢 h
  obtain ⟨O₂, i, Φ, hk, hb⟩ := exists_covering_ball_with_small_radius j hc h_full_equiv
    (fun i k => (equiv_iff_alt j).1 ((hd i).sub_right_in (hd k) (h i k)).1) i₀
  obtain ⟨T, ⟨σ⟩⟩ := field_generator_existence nat_succ_embedding O₂.germ_dilation
  obtain ⟨Φ₁, hΦ₁⟩ : ∃ Φ₁, Φ₁ = Φ.map O₂.one σ.E.i := ⟨_, rfl⟩
  obtain ⟨h_transfer_6, c, b', hg, hb'⟩ := orbit_fixed_point_extension (T.src.lift_to_power (reindex_hom_x p nat_succ_embedding)) Φ₁.b Φ₁.action_fixes_b
  obtain ⟨Q, hQ, tail_span, hs, hdist, h_int_approx_bound⟩ :=
    Φ₁.exists_inverse_of_two_mod_p_pow T.src.one
      (by rw [hΦ₁, approximation_structure_probabilistic_independence_bounds.map_preserves_quadratic_embedding_construction, partial_spectral_sum_embedding.norm_preserved_under_embedding, S_invariant_under_isomorphism O₂.one]; exact hb) c hg hb'
  obtain ⟨O', d', P, hP, build_W_prime_M_F_from_E⟩ := single_map_equivalence_data.existence_of_isometric_embedding h_transfer_6 Q tail_span
  have step : ∀ k, ∃ G : full_equivalence_data O'.a,
      ((((d.trans i.map_gen_x).trans σ.E'.i.map_gen_x).trans c).trans d').perm_preserves_agreement_sets (𝒢 k) G ∧ all_four_evals_vanish G P ∧
      G.f 0 = d'.to_module_map (c.to_module_map (((((h_full_equiv k).map_isometry_bounded_linear_combination_extremality_2 j).map_isometry_bounded_linear_combination_extremality_2 i).map_isometry_bounded_linear_combination_extremality_2 σ.E.i).f 1)) ∧
      ((((h_full_equiv k).map_isometry_bounded_linear_combination_extremality_2 j).map_isometry_bounded_linear_combination_extremality_2 i).map_isometry_bounded_linear_combination_extremality_2 σ.E.i).S ≤ G.S := fun k => by
    obtain ⟨G', hc', hQ'⟩ := h_int_approx_bound _ (hΦ₁ ▸ Φ.map_preserves_relation_quadratic_embedding_construction_3 O₂.one σ.E.i (hk k))
    obtain ⟨G, hd', hP'⟩ := build_W_prime_M_F_from_E G' hQ'
    have matrix_divisibility_implies_subspace_preservation := ((((hd k).trans (isometry_map_preserves_relation i _)).trans ((isometry_map_preserves_relation σ.E'.i _).congr ⟨rfl, rfl⟩
      (σ.box_eqv _))).trans hc').trans hd'
    exact ⟨G, matrix_divisibility_implies_subspace_preservation, hP', by rw [hd'.1, hc'.1, reindex_f_eq, nat_succ_embedding_apply],
      ((size_of_shift_eq_size T.src.one _ nat_succ_embedding).symm.le.trans (size_monotone_under_map T.src.one hc')).trans
        (size_monotone_under_map h_transfer_6.one hd')⟩
  choose 𝒢' h_apply hcomp hi₀ using step
  refine ⟨O', _, 𝒢', P, h_apply, hcomp, approximation_property_over_alg_closed O'.one (hcomp i₀)
    (x := ((((h_full_equiv i₀).map_isometry_bounded_linear_combination_extremality_2 j).map_isometry_bounded_linear_combination_extremality_2 i).map_isometry_bounded_linear_combination_extremality_2 σ.E.i).S ^ 2)
    (pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 _) (hi₀ i₀).2 2) ?_ ?_⟩
  · have h_matrix_identity : ∀ s, P.F (one_point_to_finsupp s) = d'.to_module_map (Q.F (one_point_to_finsupp s)) := fun s => hP _ (one_point_embedding_nonzero s)
    have hR := height_monotone_under_map_probabilistic_independence_bounds h_transfer_6.one d'.tochain_transfer_class fun s => Q.F (one_point_to_finsupp s)
    change _ ≤ norm_at_infty (fun s => P.F (one_point_to_finsupp s)) ^ 2
    rw [funext h_matrix_identity, show P.f 0 = d'.to_module_map (Q.F (e p 0)) from hP _ (basis_ne_zero_x 0), equivariant_matroid_morphism.to_module_map,
      inverse_isometry_preserves_norm]
    exact hs.trans (pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 _) hR 2)
  · rw [(hi₀ i₀).1, show P.f 0 = d'.to_module_map (Q.F (e p 0)) from hP _ (basis_ne_zero_x 0), equivariant_matroid_morphism.to_module_map,
      equivariant_matroid_morphism.to_module_map, ← inverse_isometry_preserves_smul, ← hdist]
    exact pow_le_pow_left₀ dist_nonneg (by simpa using (inverse_isometry_lipschitz_one d'.tochain_transfer_class).dist_le_mul _ _) 2

end entropy_decomposition_determinant.probabilistic_independence_bounds
