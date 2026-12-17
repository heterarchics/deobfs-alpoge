import Proofs.hypothesis_implication_chain_2

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.zeta_function_structure.hahn_series_order_and_grading
open bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting
open HahnSeries (single)

variable {R R' : Type} [CommRing R] [CommRing R']

private theorem automorphism_preserves_order_jacobian_chart_compatibility_lifting_3 {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : graded_automorphism 1 Φ) {k : ℕ} {y : R⸨X⸩}
    (hy : leading_term_at_k k y) : leading_term_at_k k (Φ y) := by
  obtain ⟨h0, h1⟩ := hΦ (-(k : ℤ)) y hy.2
  refine ⟨?_, h0⟩
  rw [h1, hy.1]
  simp

private theorem single_neg_k_is_order_k (k : ℕ) : leading_term_at_k k (single (-(k : ℤ)) (1 : R)) :=
  ⟨HahnSeries.coeff_single_same _ _, fun _ hn => HahnSeries.coeff_single_of_ne hn.ne⟩

private theorem single_neg_one_pow_k (k : ℕ) : (single (-1 : ℤ) (1 : R)) ^ k = single (-(k : ℤ)) 1 := by
  rw [HahnSeries.single_pow]
  simp

private theorem single_map_ring_hom_jacobian_chart_compatibility_lifting_2 (ρ : R →+* R') (n : ℤ) : (single n (1 : R)).map ρ = single n (1 : R') := by
  ext m
  simp only [HahnSeries.map_coeff, HahnSeries.coeff_single]
  split_ifs <;> simp

private theorem coeff_of_grading_element {g : ℕ} {C : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses) (l : ℕ) {i : ℕ} (hi : 2 * g ≤ i) :
    (C.f l).coeff (-(i : ℤ)) = if i = l then 1 else 0 := by
  have hi' : i ∉ C.cardinality_delta_norm_bounds := fun h => by
    have := (hC.range i h).2
    omega
  by_cases hl : l ∈ C.cardinality_delta_norm_bounds
  · have := (hC.range l hl).2
    rw [hC.zero l hl]
    simp [show i ≠ l by omega]
  · exact hC.valuation_subring_span_decomposition l hl i hi'

private def graded_element_construction {g : ℕ} (C : step_function_structure_matrix_step_filtration_foundations R g) (j : ℕ) (c : ℕ → R) : R⸨X⸩ :=
  C.f j + ∑ l ∈ Finset.range j, c l • C.f l

private theorem graded_element_in_ring {g : ℕ} (C : step_function_structure_matrix_step_filtration_foundations R g) (j : ℕ) (c : ℕ → R) :
    graded_element_construction C j c ∈ C.ring := by
  have hf : ∀ l, C.f l ∈ C.ring := fun l => Algebra.subset_adjoin (Set.mem_range_self l)
  exact add_mem (hf j) (Subalgebra.sum_mem _ fun l _ => subalgebra_closed_under_smul_from_base _ _ (hf l))

private theorem coeff_map_satisfies_property {g : ℕ} {C : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses) {j : ℕ} (hj : 2 * g ≤ j)
    (c : ℕ → R) : leading_term_at_k j (graded_element_construction C j c) := by
  have key : ∀ i : ℕ, j ≤ i → (graded_element_construction C j c).coeff (-(i : ℤ)) = if i = j then 1 else 0 := by
    intro i hi
    simp only [graded_element_construction, HahnSeries.coeff_add, HahnSeries.coeff_sum, HahnSeries.coeff_smul,
      smul_eq_mul]
    rw [coeff_of_grading_element hC j (by omega), Finset.sum_eq_zero, add_zero]
    intro l hl
    have : i ≠ l := by simp at hl; omega
    rw [coeff_of_grading_element hC l (by omega)]
    simp [this]
  refine ⟨by simpa using key j le_rfl, fun n hn => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = -(i : ℤ) := ⟨(-n).toNat, by omega⟩
  rw [key i (by omega)]
  simp only [ite_eq_right_iff]
  omega

private theorem coeff_map_commutes_with_ring_hom_jacobian_chart_compatibility_lifting_3 {g : ℕ} (C : step_function_structure_matrix_step_filtration_foundations R g) (ρ : R →+* R') (j : ℕ) (c : ℕ → R) :
    (graded_element_construction C j c).map ρ = graded_element_construction (C.map ρ) j (fun l => ρ (c l)) := by
  ext n
  simp [graded_element_construction, step_function_structure_matrix_step_filtration_foundations.map, HahnSeries.coeff_sum, map_sum]

theorem local_ring_power_series_factorization (main_hypothesis_bundle_assembled : core_hypotheses_bundle) (embedding_structure_valuation_independence_properties : embedding_structure_sieve_bilinear_intersection_axioms) {O : Type} [CommRing O]
    [IsLocalRing O] {g n : ℕ} {D : extended_curve_data O g n} (hg : 0 < g) (h_j_bound_5 : IsUnit (small g : O)) (hD : D.good_hypotheses)
    (ht_result : (D.map (residue O)).axiomatic_witness_structure) :
    ∃ (Ψ : O⸨X⸩ ≃ₐ[O] O⸨X⸩) (y : ℕ → O⸨X⸩) (L : O⸨X⸩), graded_automorphism 1 Ψ ∧
      good_sequence_definition g (D.ring.map (Ψ : O⸨X⸩ →ₐ[O] O⸨X⸩)) y ∧
      (∀ j ∈ Set.Icc (2 * g) (4 * g + 1), bounded_support_step (maximalIdeal O : Set O) (y j - single (-(j : ℤ)) 1)) ∧
      L ∈ D.ring ∧ Ψ L = y (2 * g) ∧ ∀ i, gen_element_of_index_schanuel_main_existence (D.val i) L ∈ maximalIdeal O := by
  have hS := main_hypothesis_bundle_assembled.cells.height_with_iff
  obtain ⟨T, hT, t_pow_le_truncation⟩ := ht_result
  have mul_ineq : (D.tostep_function_structure_matrix_step_filtration_foundations.map (residue O)).good_hypotheses :=
    ((hS.ring_span_char O g D.tostep_function_structure_matrix_step_filtration_foundations hD.1).2.2.2.2.2.1 (ResidueField O) (residue O)).1
  obtain ⟨Φ₁, ⟨hΦ₁, root_exists_x⟩, -⟩ := hS.root (ResidueField O) 1 T one_pos (by simp) hT
  have phi_one_eq_single : Φ₁ T = single (-1 : ℤ) 1 := by simpa using root_exists_x
  have h_graded_aut : graded_automorphism 1 Φ₁.symm := by
    simpa using (((hS.jacobian_groupoid_props (ResidueField O)).2 1).2 Φ₁ hΦ₁).1
  have h_t_filter_eq : ∀ j : ℕ, T ^ j = Φ₁.symm (single (-(j : ℤ)) 1) := by
    intro j
    rw [← single_neg_one_pow_k, ← phi_one_eq_single, ← map_pow, AlgEquiv.symm_apply_apply]
  have unit_series_support : ∀ j : ℕ, leading_term_at_k j (T ^ j) := fun j => by
    rw [h_t_filter_eq j]
    exact automorphism_preserves_order_jacobian_chart_compatibility_lifting_3 h_graded_aut (single_neg_k_is_order_k j)
  have h_phi1_t_pow : ∀ j : ℕ, Φ₁ (T ^ j) = single (-(j : ℤ)) 1 := fun j => by
    rw [h_t_filter_eq j, AlgEquiv.apply_symm_apply]
  have h_genus_bound : ∀ j, 2 * g ≤ j →
      T ^ j = graded_element_construction (D.tostep_function_structure_matrix_step_filtration_foundations.map (residue O)) j (fun l => (T ^ j).coeff (-(l : ℤ))) := by
    intro j hj
    have exp_nilpotent_intertiner := ((hS.ring_span_char _ g _ mul_ineq).1 (T ^ j)).1 (t_pow_le_truncation j hj).1
    rw [finsum_eq_sum_of_support_subset (s := Finset.range (j + 1))] at exp_nilpotent_intertiner
    · conv_lhs => rw [exp_nilpotent_intertiner]
      rw [Finset.sum_range_succ, (unit_series_support j).1, one_smul, add_comm]
      rfl
    · intro l hl
      simp only [Function.mem_support, Finset.coe_range, Set.mem_Iio] at hl ⊢
      by_contra hlj
      exact hl (by rw [(unit_series_support j).2 _ (by omega), zero_smul])
  let σ := Function.surjInv (residue_surjective (R := O))
  let L : ℕ → O⸨X⸩ := fun j => graded_element_construction D.tostep_function_structure_matrix_step_filtration_foundations j (fun l => σ ((T ^ j).coeff (-(l : ℤ))))
  have h_subtype_map_eq : ∀ j, 2 * g ≤ j → (L j).map (residue O) = T ^ j := by
    intro j hj
    rw [coeff_map_commutes_with_ring_hom_jacobian_chart_compatibility_lifting_3]
    simp only [σ, Function.surjInv_eq]
    exact (h_genus_bound j hj).symm
  have h_unit_series : ∀ j, 2 * g ≤ j → leading_term_at_k j (L j) := fun j hj => coeff_map_satisfies_property hD.1 hj _
  have hunit : IsUnit ((2 * g : ℕ) : O) := by
    refine isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial (by omega) ?_)) h_j_bound_5
    calc 2 * g ≤ 4 * g + 2 := by omega
      _ ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
  obtain ⟨Θ, ⟨hΘ, trans_sigma_image⟩, -⟩ := hS.root O (2 * g) (L (2 * g)) (by omega) hunit (h_unit_series _ le_rfl)
  obtain ⟨tiling_type, coeff_zero_eq_4, obtain_result_8⟩ :=
    (((hS.jacobian_groupoid_props O).2 1).2 Θ hΘ).2.2.1 (ResidueField O) (residue O)
  rw [map_one] at coeff_zero_eq_4
  have eq_phi_one : tiling_type = Φ₁ := by
    have h_is_unit_10 : IsUnit ((2 * g : ℕ) : ResidueField O) := by
      rw [← map_natCast (residue O)]
      exact hunit.map _
    obtain ⟨Φ₀, -, huniq⟩ := hS.root (ResidueField O) (2 * g) (T ^ (2 * g)) (by omega) h_is_unit_10 (unit_series_support _)
    have h1 : tiling_type = Φ₀ := huniq tiling_type ⟨coeff_zero_eq_4, by
      rw [← h_subtype_map_eq _ le_rfl, obtain_result_8, trans_sigma_image, single_map_ring_hom_jacobian_chart_compatibility_lifting_2]⟩
    have h2 : Φ₁ = Φ₀ := huniq Φ₁ ⟨hΦ₁, by rw [h_phi1_t_pow]⟩
    rw [h1, h2]
  have h_main_bound_4 : ∀ j, 2 * g ≤ j → (Θ (L j)).map (residue O) = single (-(j : ℤ)) 1 := by
    intro j hj
    rw [← obtain_result_8, h_subtype_map_eq j hj, eq_phi_one, h_phi1_t_pow]
  refine ⟨Θ, fun j => Θ (L j), L (2 * g), hΘ, ⟨trans_sigma_image, fun j hj => ⟨Subalgebra.mem_map.2 ⟨L j,
    graded_element_in_ring D.tostep_function_structure_matrix_step_filtration_foundations _ _, rfl⟩, automorphism_preserves_order_jacobian_chart_compatibility_lifting_3 hΘ (h_unit_series j hj.1)⟩⟩, fun j hj n => ?_,
    graded_element_in_ring D.tostep_function_structure_matrix_step_filtration_foundations _ _, rfl, fun i => ?_⟩
  · have hn := congrArg (fun y : (ResidueField O)⸨X⸩ => y.coeff n) (h_main_bound_4 j hj.1)
    simp only [HahnSeries.map_coeff] at hn
    show (Θ (L j) - single (-(j : ℤ)) 1).coeff n ∈ maximalIdeal O
    rw [← residue_eq_zero_iff, HahnSeries.coeff_sub, map_sub, hn, ← single_map_ring_hom_jacobian_chart_compatibility_lifting_2 (residue O), HahnSeries.map_coeff,
      sub_self]
  · rw [← residue_eq_zero_iff]
    have frame_derivative_formula := ((embedding_structure_valuation_independence_properties O g D.tostep_function_structure_matrix_step_filtration_foundations hD.1).2 (D.val i) (hD.2 i)).2.2.2.2.1 (ResidueField O) (residue O)
    rw [← frame_derivative_formula.2, h_subtype_map_eq _ le_rfl]
    exact (t_pow_le_truncation (2 * g) le_rfl).2 i

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.zeta_function_structure.hahn_series_order_and_grading
