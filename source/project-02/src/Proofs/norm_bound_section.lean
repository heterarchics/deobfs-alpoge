module

public import Proofs.approximation_transfer
public import Proofs.ultrapower_limit_convergence
public import Proofs.dominant_map_ampleness
public import Proofs.compatible_point_existence
public import Proofs.coefficient_vanishing_identities
import Proofs.spectral_sum_isometry
import Proofs.spectral_sum_isometry_embedding

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open full_equivalence_data
private theorem norm_sum_ineq_nonpos_inner {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {σ u w : X}
    (hu : norm_from_origin u ^ 2 ≤ inner_product_form σ u) (hw : norm_from_origin w ^ 2 ≤ inner_product_form σ w) (h : inner_product_form u w ≤ 0) : norm_from_origin u ^ 2 + norm_from_origin w ^ 2 ≤ norm_from_origin σ ^ 2 := by
  have h₁ := inner_add_le_right σ u w
  have h₂ := (le_abs_self _).trans (inner_le_norm_mul_norm_normed_cone_structure_2 σ (u ⊞₂ w))
  have h₃ := norm_add_sq_x u w
  nlinarith [sq_nonneg (norm_from_origin σ - norm_from_origin (u ⊞₂ w))]
open partial_spectral_sum_embedding in
theorem exists_bounded_section {h_valuation_subring_7 O₁ : equivariant_module K (eventually_basis_fixing_subgroup p)} (j : group_compatible_matroid_morphism h_valuation_subring_7.a O₁.a) (hc : complementary_pair h_valuation_subring_7.a) {ι : Type} [Fintype ι]
    (𝒢 : ι → full_equivalence_data h_valuation_subring_7.a) (h : ∀ i k, all_four_evals_vanish (𝒢 i) (𝒢 k)) (i₀ : ι) :
    ∃ (O₂ : equivariant_module K (eventually_basis_fixing_subgroup p)) (i : group_compatible_matroid_morphism O₁.a O₂.a) (Φ : approximation_structure_probabilistic_independence_bounds (((𝒢 i₀).le_map_bounded_linear_combination_extremality_3 j).le_map_bounded_linear_combination_extremality_3 i) 0),
      (∀ k, Φ.bounded_pairwise_condition (((𝒢 k).le_map_bounded_linear_combination_extremality_3 j).le_map_bounded_linear_combination_extremality_3 i) 0) ∧
      norm_from_origin Φ.interleaved_element_construction ^ 2 ≤ (((𝒢 i₀).le_map_bounded_linear_combination_extremality_3 j).le_map_bounded_linear_combination_extremality_3 i).S ^ 2 / 2 := by
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε : Tendsto ε (hyperfilter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Nat.hyperfilter_le_atTop)
  choose Φ Ψ upper_range_set_is_closed eval_with_bound cut using fun n => approximation_existence_probabilistic_independence_bounds_2 h_valuation_subring_7.one 𝒢 h i₀ (ε := ε n) Nat.one_div_pos_of_nat
  have indep := fun n => approximation_structure_probabilistic_independence_bounds.ampleness_epsilon_bound h_valuation_subring_7.one hc (Φ n) (upper_range_set_is_closed n) (Ψ n)
  obtain ⟨T, ⟨E⟩⟩ := ultrafilter_extension_exists (hyperfilter ℕ) O₁.iterate_state
  have one : ∀ _ : ℕ, O₁.M.top_val = 1 := fun _ => O₁.one
  obtain ⟨Φ', ⟨linear_weight_family, hbl⟩, ⟨h_property_8, h_sig_le_lam⟩, hK, -⟩ := approximation_structure_probabilistic_independence_bounds.full_limit_construction E hε fun n => (Φ n).map h_valuation_subring_7.one j
  obtain ⟨ker_cod_restrict, ⟨h_nested_witness, hbq⟩, ⟨exists_witness_2, h_bound_127⟩, -⟩ :=
    approximation_structure_probabilistic_independence_bounds.full_limit_construction (E.residue_map_abbrev (power_ring_hom p)) hε fun n => (Ψ n).map h_valuation_subring_7.one (j.residue_map_abbrev (power_ring_hom p))
  refine ⟨T.src, E.i, Φ', fun k => hK _ fun n => (Φ n).map_preserves_relation_quadratic_embedding_construction_2 h_valuation_subring_7.one j (eval_with_bound n k), ?_⟩
  simp only [approximation_structure_probabilistic_independence_bounds.map_component, approximation_structure_probabilistic_independence_bounds.map_sig_component, group_compatible_matroid_morphism.group_lattice_iso_reindex_coe] at linear_weight_family hbl h_property_8 h_sig_le_lam h_nested_witness hbq exists_witness_2 h_bound_127
  replace hbq : ker_cod_restrict.interleaved_element_construction = E.U.lim fun n => j.to_module_map (Ψ n).interleaved_element_construction := hbq
  replace h_bound_127 : ker_cod_restrict.sig = E.U.lim fun n => j.to_module_map (Ψ n).sig := h_bound_127
  obtain ⟨w, hw⟩ : ∃ w, w = T.src.a.to_module_map (swap_as_eventually_basis_fixing_element p 0 1) ker_cod_restrict.interleaved_element_construction := ⟨_, rfl⟩
  have h_lim_eq : w = E.U.lim fun n => j.to_module_map (h_valuation_subring_7.a.to_module_map (swap_as_eventually_basis_fixing_element p 0 1) (Ψ n).interleaved_element_construction) := by
    simp only [hw, hbq, E.map_commutes_with_ultrafilter_limit _ h_nested_witness, j.iso_map_commutes_with_equiv]
  have level_weight : stewart_theorem_identity (hyperfilter ℕ) (N := fun _ => O₁.M) fun n => j.to_module_map (h_valuation_subring_7.a.to_module_map (swap_as_eventually_basis_fixing_element p 0 1) (Ψ n).interleaved_element_construction) :=
    h_nested_witness.bounded_respects fun n => by rw [j.iso_map_commutes_with_equiv]; exact finite_strict_complete_distance.map_preserves_first_component _ _ _
  have perturbation_weight : norm_from_origin w = norm_from_origin ker_cod_restrict.interleaved_element_construction := hw ▸ shifted_map_pairing_identities.norm_preserving_map_preserves_norm _ _ _
  have greedy_orthogonal_outside : inner_product_form Φ'.interleaved_element_construction w ≤ 0 := by
    have lim := hε.mul (E.U.tendsto_evaluation_at_limit one h_nested_witness)
    rw [zero_mul] at lim
    rw [hbl, h_lim_eq]
    refine le_of_tendsto_of_tendsto' (E.U.inner_product_tendsto one linear_weight_family level_weight) lim fun n => ?_
    simpa only [inner_preserved_under_embedding, norm_preserved_under_embedding] using indep n
  have col : norm_from_origin w ^ 2 ≤ inner_product_form Φ'.sig w := by
    have lim := (E.U.inner_product_tendsto one exists_witness_2 h_nested_witness).sub hε
    have lim' := E.U.inner_product_tendsto one h_property_8 level_weight
    rw [sub_zero, ← h_bound_127, ← hbq, ker_cod_restrict.inner_product_sig, ← perturbation_weight] at lim
    rw [← h_sig_le_lam, ← h_lim_eq] at lim'
    refine le_of_tendsto_of_tendsto' lim lim' fun n => ?_
    simpa only [inner_preserved_under_embedding] using cut n
  have sum := norm_sum_ineq_nonpos_inner Φ'.inner_product_sig.ge col greedy_orthogonal_outside
  have low := ker_cod_restrict.half_S_squared_le_norm T.src.one
  rw [map_preserves_S_bounded_linear_combination_extremality O₁.one, map_preserves_S_bounded_linear_combination_extremality h_valuation_subring_7.one, preserves_S_bounded_linear_combination_extremality_2 h_valuation_subring_7.one] at low
  rw [Φ'.norm_squared_sig_equals_S_squared T.src.one, perturbation_weight] at sum
  rw [map_preserves_S_bounded_linear_combination_extremality O₁.one, map_preserves_S_bounded_linear_combination_extremality h_valuation_subring_7.one] at sum ⊢
  linarith
theorem weight_preservation_base (O : equivariant_module K (eventually_basis_fixing_subgroup p)) {ι : Type} [Fintype ι] (𝒢 : ι → full_equivalence_data O.a) (h : ∀ i k, all_four_evals_vanish (𝒢 i) (𝒢 k))
    (i₀ : ι) : ∃ (O' : equivariant_module K (eventually_basis_fixing_subgroup p)) (d : equivariant_matroid_morphism O.a O'.a) (𝒢' : ι → full_equivalence_data O'.a) (P : full_equivalence_data O'.a),
      (∀ i, d.perm_preserves_agreement_sets (𝒢 i) (𝒢' i)) ∧ (∀ i, all_four_evals_vanish (𝒢' i) P) ∧ good_pair_structure_bounded_linear_combination_extremality (𝒢' i₀) P := by
  obtain ⟨T, ⟨σ⟩⟩ := existence_shifted_curve nat_succ_embedding O.iterate_state
  obtain ⟨O₁, h_valuation_subring_7, d₁, j, h_full_equiv, hc, h₁⟩ := exists_dominant_map_compatible_family T.src (fun i => (𝒢 i).le_map_bounded_linear_combination_extremality_3 σ.E.i)
    fun i k => (equiv_iff_alt _).2 (h i k)
  have h₀ : ∀ i k, all_four_evals_vanish (h_full_equiv i) (h_full_equiv k) := fun i k =>
    (equiv_iff_alt j).1 ((h₁ i).Le_implies_mem (h₁ k) ((equiv_iff_alt _).2 (h i k))).1
  obtain ⟨O₂, i₂, Φ, hK, hb⟩ := exists_bounded_section j hc h_full_equiv h₀ i₀
  obtain ⟨h_transfer_8, c, b', hgr, hb'⟩ := invariant_vector_transfer (O₂.residue_map_abbrev (reindex_hom_x p nat_succ_embedding)) Φ.b Φ.group_action_fixes_b
  obtain ⟨Q, -, h_integrable_9, h_nonzero_points_sum, hdist, hG⟩ := Φ.exists_modular_inverse_of_two O₂.one hb c hgr hb'
  obtain ⟨compatible_point, h_dvd_trans, P, hP, hG'⟩ := Q.exists_compatible_point_and_map h_transfer_8 h_integrable_9
  choose G₃ g3_exists hQ using fun k => hG _ (hK k)
  choose h_comp_bound_3 chosen_comp hcomp using fun k => hG' _ (hQ k)
  have eval_shift_hom : ∀ k, (σ.E'.i.map_gen_x.trans ((d₁.residue_map_abbrev _).trans ((i₂.map_gen_x.residue_map_abbrev _).trans (c.trans h_dvd_trans)))).perm_preserves_agreement_sets
      (𝒢 k) (h_comp_bound_3 k) := fun k =>
    ((isometry_map_preserves_relation σ.E'.i (𝒢 k)).congr ⟨rfl, rfl⟩ (σ.box_eqv (𝒢 k))).trans
      (((h₁ k).residue_map_abbrev nat_succ_embedding).trans (((isometry_map_preserves_relation i₂ _).residue_map_abbrev nat_succ_embedding).trans ((g3_exists k).trans (chosen_comp k))))
  refine ⟨compatible_point, _, h_comp_bound_3, P, eval_shift_hom, hcomp, alg_closed_embedding_criterion compatible_point.one (hcomp i₀)
    (x := (((h_full_equiv i₀).le_map_bounded_linear_combination_extremality_3 j).le_map_bounded_linear_combination_extremality_3 i₂).S ^ 2) ?_ ?_ ?_⟩
  · have h₂ := domination_increases_S (O₂.residue_map_abbrev (reindex_hom_x p nat_succ_embedding)).one ((g3_exists i₀).trans (chosen_comp i₀))
    rw [preserves_S_bounded_linear_combination_extremality_3 O₂.one] at h₂
    exact pow_le_pow_left₀ dist_nonneg h₂ 2
  · have h₂ := monotone_under_map_probabilistic_independence_bounds h_transfer_8.one h_dvd_trans.tosubmodule_morphism fun s => Q.F (one_point_to_finsupp s)
    have h₃ : P.root_element = norm_at_infty (fun s => h_dvd_trans.tosubmodule_morphism.to_module_map (Q.F (one_point_to_finsupp s))) ^ 2 := by
      simp only [root_element, compose_with_map, norm_at_infty, fun s => hP _ (one_point_map_nonzero_probabilistic_independence_bounds s)]; rfl
    have h₄ : norm_from_origin (P.f 0) = norm_from_origin (Q.F (e p 0)) := by
      rw [f, hP _ (basis_ne_zero_x 0)]; exact map_preserves_norm_probabilistic_independence_bounds_3 _ _
    rw [h₃, h₄]
    exact h_nonzero_points_sum.trans (pow_le_pow_left₀ dist_nonneg h₂ 2)
  · rw [← hdist, f, hP _ (basis_ne_zero_x 0), (chosen_comp i₀).1, (g3_exists i₀).1, reindex_f_eq]
    refine pow_le_pow_left₀ dist_nonneg ?_ 2
    have h₂ := (map_is_lipschitz_one_probabilistic_independence_bounds h_dvd_trans.tosubmodule_morphism).dist_le_mul (Q.F (e p 0))
      ((((p : ℝ≥0) + 1) / 2) • c.to_module_map ((((h_full_equiv i₀).le_map_bounded_linear_combination_extremality_3 j).le_map_bounded_linear_combination_extremality_3 i₂).f 1))
    rw [d_map_smul] at h₂
    simpa [equivariant_matroid_morphism.to_module_map] using h₂

end entropy_decomposition_determinant.probabilistic_independence_bounds
