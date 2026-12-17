module

public import Proofs.weighted_sum_construction
public import Proofs.weighted_sum_cone
public import Proofs.equidistribution_factorization

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.asymptotic_growth_and_weighted_sums.tower_decomposition_with_coloring
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {E : main_structure_spectral_character_approximation L}

def tower_triple_with_color (F : E.filtration_data_diophantine_approximation_main_10) {m : ℕ} (C : product_finite_type → Fin m) (j : ℕ) :=
  fun ω => ((fun i : Fin (j + 1) => F.X.δ i ω), ((fun i : Fin F.S.r => F.X.H i ω), C ω))

def tower_triple_from_filtration (F : E.filtration_data_diophantine_approximation_main_10) (j : ℕ) := fun ω => (F.X.lift_to_power (j + 1) ω, F.X.V ω, F.X.A ω)

theorem tower_triple_color_eq (F : E.filtration_data_diophantine_approximation_main_10) {m : ℕ} (C : product_finite_type → Fin m)
    (hC : measurable_wrt C (fun ω => (F.X.V ω, F.X.A ω)))
    (dvr_unique : measurable_wrt (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)))
    {j : ℕ} (hj : j < F.S.r) : kernel_quotient_path_construction E.w.W (tower_triple_with_color F C j) = kernel_quotient_path_construction E.w.W (tower_triple_from_filtration F j) := by
  have h1 := modular_action_structure.modular_frame_parameters.local_data_modular_frame_parameters.v_to_delta_bijection F.X j hj
  have h2 := modular_action_structure.modular_frame_parameters.local_data_modular_frame_parameters.delta_to_v_bijection F.X j hj
  have hH := modular_action_structure.modular_frame_parameters.local_data_modular_frame_parameters.h_measurable_wrt_va F.X
  apply W_eq_of_mutual_equiv
  · intro ω ω' h
    simp only [tower_triple_from_filtration, Prod.mk.injEq] at h
    have e2 := h2 ω ω' (by simp only [Prod.mk.injEq]; exact h)
    simp only [Prod.mk.injEq] at e2
    have d_n_times_sum_squared_plus_one := hH ω ω' (by simp only [Prod.mk.injEq]; exact ⟨h.2.1, h.2.2⟩)
    have mod_qn_lift := hC ω ω' (by simp only [Prod.mk.injEq]; exact ⟨h.2.1, h.2.2⟩)
    simp only [tower_triple_with_color, Prod.mk.injEq]
    exact ⟨e2.1, d_n_times_sum_squared_plus_one, mod_qn_lift⟩
  · intro ω ω' h
    simp only [tower_triple_with_color, Prod.mk.injEq] at h
    have omega_pair_eq := dvr_unique ω ω' (by simp only [Prod.mk.injEq]; exact h.2)
    simp only [Prod.mk.injEq] at omega_pair_eq
    have e1 := h1 ω ω' (by simp only [Prod.mk.injEq]; exact ⟨h.1, omega_pair_eq⟩)
    simp only [Prod.mk.injEq] at e1
    simp only [tower_triple_from_filtration, Prod.mk.injEq]
    exact e1

theorem tower_decomposition_with_coloring_2 (F : E.filtration_data_diophantine_approximation_main_10) {m : ℕ} (C : product_finite_type → Fin m)
    (hU : uniform_random_variable (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)))
    (hC : measurable_wrt C (fun ω => (F.X.V ω, F.X.A ω)))
    (dvr_unique : measurable_wrt (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω))) :
    ∃ 𝒦 : Set E.w.W.M.F, convex_hull_like_set 𝒦 ∧ (∀ i < F.S.r, kernel_quotient_path_construction E.w.W (F.X.δ i) ∈ 𝒦) ∧
      (∀ i < F.S.r, kernel_quotient_path_construction E.w.W (F.X.H i) ∈ 𝒦) ∧ kernel_quotient_path_construction E.w.W C ∈ 𝒦 ∧
      (∀ j < F.S.r, kernel_quotient_path_construction E.w.W (fun ω => (F.X.δ j ω, F.X.H j ω)) = kernel_quotient_path_construction E.w.W (F.X.δ j) ⊞₂ kernel_quotient_path_construction E.w.W (F.X.H j)) ∧
      ∀ j < F.S.r, kernel_quotient_path_construction E.w.W (tower_triple_with_color F C j) = span_of_finset_pairwise (Finset.range (j + 1)) (fun i => kernel_quotient_path_construction E.w.W (F.X.δ i)) ⊞₂
        (span_of_finset_pairwise (Finset.range F.S.r) (fun i => kernel_quotient_path_construction E.w.W (F.X.H i)) ⊞₂ kernel_quotient_path_construction E.w.W C) :=
  equidistribution_and_measure_decomposition.joint_measure_decomposition F C hU hC dvr_unique

theorem sigma_weighted_tower_decomposition (F : E.filtration_data_diophantine_approximation_main_10) {m : ℕ} (C : product_finite_type → Fin m)
    (hU : uniform_random_variable (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)))
    (hC : measurable_wrt C (fun ω => (F.X.V ω, F.X.A ω)))
    (dvr_unique : measurable_wrt (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω))) :
    weighted_sum_from_structure F ⊞₂ shifted_weighted_sum_with_extra F C =
      span_of_finset_pairwise (Finset.range F.S.r) fun j => (F.σ j - F.σ (j + 1)).toNNReal • kernel_quotient_path_construction E.w.W (tower_triple_with_color F C j) := by
  classical
  obtain ⟨𝒦, h, hδ, hH, index_membership, h_lift_preserves_pair, linear_indep_image⟩ := tower_decomposition_with_coloring_2 F C hU hC dvr_unique
  have h0 : ∀ j, F.S.r ≤ j → F.σ j = 0 := fun j hj => F.flow_inv_invariant j (F.r_eq ▸ hj)
  let d : ℕ → E.w.W.M.F := fun i => if i < F.S.r then kernel_quotient_path_construction E.w.W (F.X.δ i) else 0
  let e : ℕ → E.w.W.M.F := fun i => if i < F.S.r then kernel_quotient_path_construction E.w.W (F.X.H i) else 0
  have hd : ∀ i, d i ∈ 𝒦 := fun i => by
    by_cases hi : i < F.S.r
    · simp only [d, hi, ↓reduceIte]; exact hδ i hi
    · simp only [d, hi, ↓reduceIte]; exact h.zero
  have he : ∀ i, e i ∈ 𝒦 := fun i => by
    by_cases hi : i < F.S.r
    · simp only [e, hi, ↓reduceIte]; exact hH i hi
    · simp only [e, hi, ↓reduceIte]; exact h.zero
  have key := cone_weighted_sum_algebra.abel_cone_identity h hd he index_membership F.σ F.sigma_antitone h0
  have eT : weighted_sum_from_structure F = span_of_finset_pairwise (Finset.range F.S.r) fun j => (F.σ j).toNNReal • (d j ⊞₂ e j) := by
    rw [convex_finset_sum_and_digit_independence.finsum_range_eq_univ_fin h fun i _ => h.smul _ _ (h.box _ (hd i) _ (he i))]
    unfold weighted_sum_from_structure
    refine convex_finset_sum_and_digit_independence.finset_sum_congr_modular_pair_constructions fun j _ => ?_
    simp only [d, e, j.isLt, ↓reduceIte]
    rw [h_lift_preserves_pair j j.isLt]
  have eA : shifted_weighted_sum_with_extra F C = (span_of_finset_pairwise (Finset.range F.S.r) fun j => (F.σ 0 - F.σ j).toNNReal • e j) ⊞₂
      (F.σ 0).toNNReal • kernel_quotient_path_construction E.w.W C := by
    rw [convex_finset_sum_and_digit_independence.finsum_range_eq_univ_fin h fun i _ => h.smul _ _ (he i)]
    unfold shifted_weighted_sum_with_extra
    congr 1
    refine convex_finset_sum_and_digit_independence.finset_sum_congr_modular_pair_constructions fun j _ => ?_
    simp only [e, j.isLt, ↓reduceIte]
  rw [eT, eA, key]
  refine convex_finset_sum_and_digit_independence.finset_sum_congr_modular_pair_constructions fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  rw [linear_indep_image j hj']
  congr 2
  · exact convex_finset_sum_and_digit_independence.finset_sum_congr_modular_pair_constructions fun i hi => by
      simp only [d, lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.1 hi)) hj', ↓reduceIte]
  · congr 1
    exact convex_finset_sum_and_digit_independence.finset_sum_congr_modular_pair_constructions fun i hi => by simp only [e, Finset.mem_range.1 hi, ↓reduceIte]

theorem tower_decomposition_uncolored (F : E.filtration_data_diophantine_approximation_main_10) :
    ∃ 𝒦 : Set E.w.W.M.F, convex_hull_like_set 𝒦 ∧ (∀ j < F.S.r, kernel_quotient_path_construction E.w.W (E.lift_to_power (j + 1) F.X.select_vector) ∈ 𝒦) ∧
      kernel_quotient_path_construction E.w.W F.X.V ∈ 𝒦 ∧ kernel_quotient_path_construction E.w.W F.X.A ∈ 𝒦 ∧
      ∀ j < F.S.r, kernel_quotient_path_construction E.w.W (tower_triple_from_filtration F j) = kernel_quotient_path_construction E.w.W (E.lift_to_power (j + 1) F.X.select_vector) ⊞₂ (kernel_quotient_path_construction E.w.W F.X.V ⊞₂ kernel_quotient_path_construction E.w.W F.X.A) := by
  obtain ⟨𝒦, h, hr, boolean_component_weight, ha⟩ := base_p_digit_decomposition.exists_filter_containing_truncations F
  refine ⟨𝒦, h, fun j hj => ?_, boolean_component_weight, ha, fun j _ => span_decomposition_of_composed_maps.span_decomposition_of_triple_map F j⟩
  rw [span_decomposition_of_composed_maps.span_of_composed_equals_span_of_original]
  exact hr j hj

theorem sigma_weighted_tower_uncolored (F : E.filtration_data_diophantine_approximation_main_10) :
    base_plus_constant_weighted F = span_of_finset_pairwise (Finset.range F.S.r) fun j => (F.σ j - F.σ (j + 1)).toNNReal • kernel_quotient_path_construction E.w.W (tower_triple_from_filtration F j) := by
  obtain ⟨𝒦, h, hg, boolean_component_weight, ha, hsplit⟩ := tower_decomposition_uncolored F
  have h0 : ∀ j, F.S.r ≤ j → F.σ j = 0 := fun j hj => F.flow_inv_invariant j (F.r_eq ▸ hj)
  have hva : kernel_quotient_path_construction E.w.W F.X.V ⊞₂ kernel_quotient_path_construction E.w.W F.X.A ∈ 𝒦 := h.box _ boolean_component_weight _ ha
  have hG : (span_of_finset_pairwise (Finset.range F.S.r) fun j => (F.σ j - F.σ (j + 1)).toNNReal • kernel_quotient_path_construction E.w.W (E.lift_to_power (j + 1) F.X.select_vector))
      ∈ 𝒦 := cone_weighted_sum_algebra.finsum_mem_cone h fun j hj => h.smul _ _ (hg j (Finset.mem_range.1 hj))
  rw [convex_finset_sum_and_digit_independence.finset_sum_congr_modular_pair_constructions (v := fun j => (F.σ j - F.σ (j + 1)).toNNReal • kernel_quotient_path_construction E.w.W (E.lift_to_power (j + 1) F.X.select_vector) ⊞₂
      (F.σ j - F.σ (j + 1)).toNNReal • (kernel_quotient_path_construction E.w.W F.X.V ⊞₂ kernel_quotient_path_construction E.w.W F.X.A)) fun j hj => by
        rw [hsplit j (Finset.mem_range.1 hj), smul_dist_add],
    convex_finset_sum_and_digit_independence.finset_sum_distributes h (fun j hj => h.smul _ _ (hg j (Finset.mem_range.1 hj))) (fun j _ => h.smul _ _ hva),
    cone_weighted_sum_algebra.sum_const_smul h hva, Finset.range_eq_Ico, cone_weighted_sum_algebra.step_rank_sum_pair_formula F.σ F.sigma_antitone h0 (Nat.zero_le _),
    ← Finset.range_eq_Ico]
  unfold base_plus_constant_weighted filtration_data_diophantine_approximation_main_10.sigma_plus_vertex main_structure_spectral_character_approximation.weighted_sum_motive
  rw [← F.r_eq, smul_dist_add]
  exact h.associativity_x hG (h.smul _ _ boolean_component_weight) (h.smul _ _ ha)

end spectral_character_approximation.main_structure_spectral_character_approximation.asymptotic_growth_and_weighted_sums.tower_decomposition_with_coloring

end
