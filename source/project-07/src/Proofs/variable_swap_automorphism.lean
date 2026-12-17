module
public import Proofs.bivariate_poly_density

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main
open MvPolynomial

namespace variable_swap_degree

def variable_swap_equiv_variable_swap_degree : lie_adjoint_and_bilinear_forms ≃ₐ[ℚ] lie_adjoint_and_bilinear_forms := renameEquiv ℚ (Equiv.swap 0 1)

lemma variable_swap_swaps_pair (z : ℚ × ℚ) : half_module variable_swap_equiv_variable_swap_degree z = (z.2, z.1) := by
  simp [half_module, variable_swap_equiv_variable_swap_degree, ev]

lemma variable_swap_fixes_zero : half_module variable_swap_equiv_variable_swap_degree 0 = 0 := by
  simp [variable_swap_swaps_pair]

lemma variable_swap_involutive (f : lie_adjoint_and_bilinear_forms) : variable_swap_equiv_variable_swap_degree (variable_swap_equiv_variable_swap_degree f) = f := by
  simp only [variable_swap_equiv_variable_swap_degree, renameEquiv_apply, rename_rename]
  convert rename_id_apply f
  ext i
  simp

lemma variable_swap_preserves_total_degree (f : lie_adjoint_and_bilinear_forms) : (variable_swap_equiv_variable_swap_degree f).totalDegree = f.totalDegree := by
  refine le_antisymm (totalDegree_rename_le _ _) ?_
  have h := totalDegree_rename_le (Equiv.swap (0 : Fin 2) 1) (variable_swap_equiv_variable_swap_degree f)
  rwa [show rename (Equiv.swap (0 : Fin 2) 1) (variable_swap_equiv_variable_swap_degree f) = f from variable_swap_involutive f] at h

lemma transformed_degree_of_zero_eq_degree_of_one (f : lie_adjoint_and_bilinear_forms) : (variable_swap_equiv_variable_swap_degree f).degreeOf 0 = f.degreeOf 1 := by
  have h := degreeOf_rename_of_injective (p := f) (Equiv.swap (0 : Fin 2) 1).injective 1
  simpa [variable_swap_equiv_variable_swap_degree] using h

lemma supported_on_finset_sum_eq (m : Fin 2 →₀ ℕ) : (m.sum fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

lemma nonzero_poly_has_total_degree_bound {f : lie_adjoint_and_bilinear_forms} (hf : f ≠ 0) : good_configuration_coupling_entropy_bounds f 1 f.totalDegree := by
  refine ⟨fun m hm => ?_, ?_⟩
  · have h := le_totalDegree hm
    rw [supported_on_finset_sum_eq] at h
    simp only [wt, mul_one]
    exact_mod_cast h
  · have kernel_nonzero : f.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (by rwa [Ne, support_eq_empty])
    obtain ⟨m, hm, h⟩ := Finset.exists_mem_eq_sup f.support kernel_nonzero (fun s => s.sum fun _ e => e)
    refine ⟨m, hm, ?_⟩
    rw [totalDegree, h, supported_on_finset_sum_eq]
    simp [wt]

lemma degree_bound_implies_nonzero {g : lie_adjoint_and_bilinear_forms} {lam μ : ℚ} (h : good_configuration_coupling_entropy_bounds g lam μ) : g ≠ 0 := by
  rintro rfl
  obtain ⟨m, hm, -⟩ := h.2
  simp at hm

lemma mem_cone_region_iff {z : ℚ × ℚ} {κ c : ℝ} :
    z ∈ single_map_equivalence_data 1 κ c ↔ 0 < z.1 ∧ (z.1 : ℝ) ≤ κ * z.2 ∧ c < z.2 := by
  simp [single_map_equivalence_data]

lemma mem_cone_shifted_iff {z : ℚ × ℚ} {a κ c : ℝ} :
    z ∈ approximate_power_region 1 a κ c ↔ |(z.1 : ℝ) - a * z.2| ≤ κ * z.2 ∧ c < z.2 := by
  simp [approximate_power_region]

lemma low_degree_implies_predicate {f : lie_adjoint_and_bilinear_forms} (h : f.degreeOf 1 ≤ 1) : asymptotic_ray_in_set f gowers_sphere_energy_bounds := by
  refine ⟨variable_swap_equiv_variable_swap_degree, 0, variable_swap_fixes_zero, by rw [transformed_degree_of_zero_eq_degree_of_one]; exact h,
    fun c hc => ⟨0, fun t ht => ?_⟩⟩
  rw [variable_swap_swaps_pair]
  exact ⟨hc.le, ht.le⟩

lemma two_sigma_cone_covering {lam : ℚ} {a κ κ' c c' : ℝ} (hκ : κ ≤ κ') (hc : c' ≤ c) (hc0 : 0 ≤ c) :
    approximate_power_region lam a κ c ⊆ approximate_power_region lam a κ' c' := by
  rintro z ⟨h1, h2⟩
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right hκ (Real.rpow_nonneg (by linarith) _)),
    hc.trans_lt h2⟩

lemma union_of_covering_sets (hL : filter_properties_axiom) (f : lie_adjoint_and_bilinear_forms) {ι : Type*} (R : Finset ι) (T : ι → Set (ℚ × ℚ))
    (h : ∀ a ∈ R, bounded_value_set_cardinality f (T a)) : bounded_value_set_cardinality f (⋃ a ∈ R, T a) := by
  classical
  induction R using Finset.induction_on with
  | empty =>
    exact (hL f).1 _ _ (by simp) ((hL f).2.2 0).1
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact (hL f).2.1 _ _ (h a (Finset.mem_insert_self _ _))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

lemma exists_uniform_cone_parameters (hL : filter_properties_axiom) (f : lie_adjoint_and_bilinear_forms) (lam : ℚ) (R : Finset ℝ)
    (h : ∀ a ∈ R, support_function_maximizer_membership (approximate_power_region lam a) (bounded_value_set_cardinality f)) :
    ∃ κ c : ℝ, 0 < κ ∧ 0 < c ∧ ∀ a ∈ R, bounded_value_set_cardinality f (approximate_power_region lam a κ c) := by
  classical
  induction R using Finset.induction_on with
  | empty => exact ⟨1, 1, one_pos, one_pos, by simp⟩
  | insert a s ha ih =>
    obtain ⟨κ, c, hκ, hc, hs⟩ := ih fun b hb => h b (Finset.mem_insert_of_mem hb)
    obtain ⟨h_mem_insert, mv_poly_add_coeff, h_param_6, hca, hA⟩ := h a (Finset.mem_insert_self _ _)
    refine ⟨min κ h_mem_insert, max c mv_poly_add_coeff, lt_min hκ h_param_6, lt_max_of_lt_left hc, fun b hb => ?_⟩
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact (hL f).1 _ _ (two_sigma_cone_covering (min_le_right _ _) (le_max_right _ _)
        (le_max_of_le_right hca.le)) hA
    · exact (hL f).1 _ _ (two_sigma_cone_covering (min_le_left _ _) (le_max_left _ _)
        (le_max_of_le_left hc.le)) (hs b hb)

end variable_swap_degree

open variable_swap_degree in
theorem total_degree_ge3_implication_holds : total_degree_ge3_implication := by
  intro hL hA hM hT hS h_intro_32 f hf
  by_cases homogeneous_submodule_as_span : schneider_transcendence_height f gowers_sphere_energy_bounds
  · exact Or.inr homogeneous_submodule_as_span
  left
  by_cases hd : f.degreeOf 1 ≤ 1
  · exact absurd (Or.inl (low_degree_implies_predicate hd)) homogeneous_submodule_as_span
  have modular_difference_expression_derivative : 2 ≤ f.degreeOf 1 := by omega
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by
    rintro rfl
    simp at hf
  have htop : good_configuration_coupling_entropy_bounds f 1 (f.totalDegree : ℚ) := nonzero_poly_has_total_degree_bound rational_in_zmultiples_implies_zero
  obtain ⟨h_kappa_witness, c1, h_kappa_ge_one, hc1, h1⟩ : support_function_maximizer_membership (single_map_equivalence_data 1) (bounded_value_set_cardinality f) := by
    have hsub : support_function_maximizer_membership (single_map_equivalence_data 1) (· ⊆ gowers_sphere_energy_bounds) := ⟨1, 1, one_pos, one_pos, fun z hz => by
      rw [mem_cone_region_iff] at hz
      have h0 : (0 : ℝ) ≤ z.2 := by linarith [hz.2.2]
      exact ⟨hz.1.le, by exact_mod_cast h0⟩⟩
    rcases h_intro_32 f 1 rational_in_zmultiples_implies_zero one_pos gowers_sphere_energy_bounds hsub (Or.inl ⟨hf, le_rfl⟩) with h | h | h
    · exact h
    · exact absurd h homogeneous_submodule_as_span
    · exact absurd ⟨hf, le_rfl⟩ h.1
  obtain ⟨witness_b, c2, h_softplus_cont_diff, norm_inv_two_complex_le_one, h2⟩ : support_function_maximizer_membership (single_map_equivalence_data 1) (bounded_value_set_cardinality (variable_swap_equiv_variable_swap_degree f)) := by
    have hg0 : variable_swap_equiv_variable_swap_degree f ≠ 0 := by
      intro h
      exact rational_in_zmultiples_implies_zero (by simpa using congrArg variable_swap_equiv_variable_swap_degree.symm h)
    have hgd : 3 ≤ (variable_swap_equiv_variable_swap_degree f).totalDegree := by rwa [variable_swap_preserves_total_degree]
    have hsub : support_function_maximizer_membership (single_map_equivalence_data 1) (· ⊆ half_module variable_swap_equiv_variable_swap_degree ⁻¹' gowers_sphere_energy_bounds) := ⟨1, 1, one_pos, one_pos, fun z hz => by
      rw [mem_cone_region_iff] at hz
      have h0 : (0 : ℝ) ≤ z.2 := by linarith [hz.2.2]
      rw [Set.mem_preimage, variable_swap_swaps_pair]
      exact ⟨by exact_mod_cast h0, hz.1.le⟩⟩
    rcases h_intro_32 _ 1 hg0 one_pos _ hsub (Or.inl ⟨hgd, le_rfl⟩) with h | h | h
    · exact h
    · exact absurd ((hT variable_swap_equiv_variable_swap_degree f gowers_sphere_energy_bounds variable_swap_fixes_zero).2.2.2.2.2.1 h) homogeneous_submodule_as_span
    · exact absurd ⟨hgd, le_rfl⟩ h.1
  have h2' : bounded_value_set_cardinality f (half_module variable_swap_equiv_variable_swap_degree '' single_map_equivalence_data 1 witness_b c2) :=
    (hT variable_swap_equiv_variable_swap_degree f (single_map_equivalence_data 1 witness_b c2) variable_swap_fixes_zero).2.2.2.2.2.2
      (fun z => ⟨(z.2, z.1), by simp [variable_swap_swaps_pair]⟩) h2
  set p := (of_option f 1 (f.totalDegree : ℚ)).map (algebraMap ℚ ℝ)
  set R := p.roots.toFinset.filter (fun a => 0 < a ∧ 0 < summand_weight f 1 (f.totalDegree : ℚ) a) with hR
  have h_aux_result_2 : ∀ a : ℝ, 0 < a → 0 < summand_weight f 1 (f.totalDegree : ℚ) a → a ∈ R := by
    intro a ha hm
    have hm' := hm
    simp only [summand_weight] at hm'
    rw [Polynomial.rootMultiplicity_pos'] at hm'
    rw [hR, Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots']
    exact ⟨hm', ha, hm⟩
  have maximizer_membership : ∀ a ∈ R, support_function_maximizer_membership (approximate_power_region 1 a) (bounded_value_set_cardinality f) := by
    intro a ha
    obtain ⟨-, ha0, hm⟩ := Finset.mem_filter.1 ha
    have hsub : support_function_maximizer_membership (approximate_power_region 1 a) (· ⊆ gowers_sphere_energy_bounds) := ⟨a / 2, 1, by positivity, one_pos, fun z hz => by
      rw [mem_cone_shifted_iff] at hz
      have h' := (abs_le.1 hz.1).1
      have boolean_component_weight : (0 : ℝ) < z.2 := by linarith [hz.2]
      have hav : 0 < a / 2 * (z.2 : ℝ) := by positivity
      have hu : (0 : ℝ) ≤ z.1 := by linarith
      exact ⟨by exact_mod_cast hu, by exact_mod_cast boolean_component_weight.le⟩⟩
    rcases hS f 1 _ a gowers_sphere_energy_bounds htop one_pos ha0 hm hsub hf modular_difference_expression_derivative (Or.inl le_rfl)
      (fun g n ν hg hn _ _ => h_intro_32 g n (degree_bound_implies_nonzero hg) (by exact_mod_cast hn)) with h | h
    · exact h
    · exact absurd h homogeneous_submodule_as_span
  obtain ⟨h_gamma_le_mul, matrix_divisibility_implies_subspace_preservation, h_nu_bound, hc3, h3⟩ := exists_uniform_cone_parameters hL f 1 R maximizer_membership
  have h_g3_fixed : bounded_value_set_cardinality f (⋃ a ∈ R, approximate_power_region 1 a h_gamma_le_mul matrix_divisibility_implies_subspace_preservation) := union_of_covering_sets hL f R _ h3
  set A : ℚ := (⌈1 / witness_b⌉₊ : ℚ) with ha_def_2
  have hA1 : 1 / witness_b ≤ (A : ℝ) := by
    rw [ha_def_2, Rat.cast_natCast]
    exact Nat.le_ceil _
  have h_poly_coeff_nonneg : (0 : ℝ) ≤ A := by
    rw [ha_def_2, Rat.cast_natCast]
    positivity
  have hκ : 0 < min h_kappa_witness h_gamma_le_mul := lt_min h_kappa_ge_one h_nu_bound
  obtain ⟨four_element_fin_vector, h_c_sq_bound, hdom⟩ := hA f 1 _ (min h_kappa_witness h_gamma_le_mul) A htop one_pos hκ
  have h4 : bounded_value_set_cardinality f
      (single_map_equivalence_data 1 A four_element_fin_vector \ (single_map_equivalence_data 1 (min h_kappa_witness h_gamma_le_mul) four_element_fin_vector ∪ critical_set_definition f 1 f.totalDegree (min h_kappa_witness h_gamma_le_mul) four_element_fin_vector)) := by
    refine hM f _ hdom (fun z hz => ?_) hf modular_difference_expression_derivative (Or.inr ⟨A, fun z hz => ?_⟩)
    · have hz' := mem_cone_region_iff.1 hz.1
      have boolean_component_weight : (0 : ℝ) < z.2 := by linarith [hz'.2.2]
      exact ⟨hz'.1, by exact_mod_cast boolean_component_weight⟩
    · have hz' := (mem_cone_region_iff.1 hz.1).2.1
      exact_mod_cast hz'
  set n : ℕ := ⌈max (max c1 c2) (max matrix_divisibility_implies_subspace_preservation four_element_fin_vector)⌉₊
  have hnr : max (max c1 c2) (max matrix_divisibility_implies_subspace_preservation four_element_fin_vector) ≤ (n : ℝ) := Nat.le_ceil _
  have hn1 : c1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hnr
  have hn2 : c2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hnr
  have hn3 : matrix_divisibility_implies_subspace_preservation ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hnr
  have h_n_ge_four : four_element_fin_vector ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hnr
  have hcov : gowers_sphere_energy_bounds ⊆ {z : ℚ × ℚ | |z.1| ≤ n} ∪ {z | |z.2| ≤ n} ∪ single_map_equivalence_data 1 h_kappa_witness c1 ∪
      half_module variable_swap_equiv_variable_swap_degree '' single_map_equivalence_data 1 witness_b c2 ∪
      (single_map_equivalence_data 1 A four_element_fin_vector \ (single_map_equivalence_data 1 (min h_kappa_witness h_gamma_le_mul) four_element_fin_vector ∪ critical_set_definition f 1 f.totalDegree (min h_kappa_witness h_gamma_le_mul) four_element_fin_vector)) ∪
      ⋃ a ∈ R, approximate_power_region 1 a h_gamma_le_mul matrix_divisibility_implies_subspace_preservation := by
    rintro z ⟨hu, boolean_component_weight⟩
    simp only [Set.mem_union]
    by_cases hu' : z.1 ≤ n
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (show |z.1| ≤ n by rwa [abs_of_nonneg hu])))))
    by_cases hv' : z.2 ≤ n
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (show |z.2| ≤ n by rwa [abs_of_nonneg boolean_component_weight])))))
    have nonvanishing_on_closed_ball : (n : ℝ) < z.1 := by exact_mod_cast not_le.1 hu'
    have coord_i_le_k_sq : (n : ℝ) < z.2 := by exact_mod_cast not_le.1 hv'
    have hu0 : (0 : ℝ) < z.1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have cons_le_sum_pairs : (0 : ℝ) < z.2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    by_cases h31 : (z.1 : ℝ) ≤ h_kappa_witness * z.2
    · exact Or.inl (Or.inl (Or.inl (Or.inr
        (mem_cone_region_iff.2 ⟨by exact_mod_cast hu0, h31, by linarith⟩))))
    by_cases h42 : (z.2 : ℝ) ≤ witness_b * z.1
    · refine Or.inl (Or.inl (Or.inr ⟨(z.2, z.1),
        mem_cone_region_iff.2 ⟨by exact_mod_cast cons_le_sum_pairs, h42, by simp; linarith⟩,
        by simp [variable_swap_swaps_pair]⟩))
    by_cases h_pow_le : z ∈ critical_set_definition f 1 f.totalDegree (min h_kappa_witness h_gamma_le_mul) four_element_fin_vector
    · obtain ⟨a, ha, hm, hza⟩ := h_pow_le
      rw [mem_cone_shifted_iff] at hza
      refine Or.inr (Set.mem_iUnion₂.2 ⟨a, h_aux_result_2 a ha hm, mem_cone_shifted_iff.2 ⟨?_, by linarith⟩⟩)
      exact hza.1.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) cons_le_sum_pairs.le)
    · refine Or.inl (Or.inr ⟨mem_cone_region_iff.2 ⟨by exact_mod_cast hu0, ?_, by linarith⟩, ?_⟩)
      · have hk : 1 ≤ (A : ℝ) * witness_b := by rwa [div_le_iff₀ h_softplus_cont_diff] at hA1
        have hlt : witness_b * (z.1 : ℝ) < z.2 := lt_of_not_ge h42
        calc (z.1 : ℝ) ≤ (A * witness_b) * z.1 := le_mul_of_one_le_left hu0.le hk
          _ = A * (witness_b * z.1) := by ring
          _ ≤ A * z.2 := mul_le_mul_of_nonneg_left hlt.le h_poly_coeff_nonneg
      · rintro (hz | hz)
        · have hz' := (mem_cone_region_iff.1 hz).2.1
          have : (min h_kappa_witness h_gamma_le_mul) * (z.2 : ℝ) ≤ h_kappa_witness * z.2 :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) cons_le_sum_pairs.le
          exact h31 (by linarith)
        · exact h_pow_le hz
  refine (hL f).1 _ _ hcov ?_
  exact (hL f).2.1 _ _ ((hL f).2.1 _ _ ((hL f).2.1 _ _ ((hL f).2.1 _ _ ((hL f).2.1 _ _
    ((hL f).2.2 n).1 ((hL f).2.2 n).2) h1) h2') h4) h_g3_fixed

end bounded_height_framework.valid_construction.hilbert_irreducibility_main
