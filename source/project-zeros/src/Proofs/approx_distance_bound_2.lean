module
public import Proofs.extension_data_structure
public import Proofs.reduction_distance_bounds
public import Proofs.product_pairwise_distance
public import Proofs.reduction_map_monotonicity

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.density_estimate_extension
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field spectral_character_approximation.lattice_approximation_and_height_bounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem approximation_distance_bound_density_estimate_extension : ∀ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ (m r : ℕ) (F : ℕ → main_structure_spectral_character_approximation.quotient_valid_sections L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → 1 ≤ r → (r : ℝ) ≤ E.Z ^ 3 →
      E.bounded_increment_path m r F → ∀ (cF : ℕ) (K : extension_data_structure E m r F cF),
      dist (E.S.residual_map (build_moment_sequence_via_range E.ℛ K.G K.C.weighted_step_function))
          (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun i : {k : Fin K.G.n // 1 ≤ k.1} => K.C.weighted_step_function (K.G.n - i.1.1))
            (fun i => K.G.modulus_exponent_shifted i.1.1) fun i => K.G.X i.1.1)) ≤
        Real.sqrt (automorphism_family_distance m (E.mk_word (F r)) (E.mk_word (F r))) + (E.Z ^ k)⁻¹ := by
  intro k
  refine ⟨2 * k + 2, ?_⟩
  intro E hE m r F hm1 witt_map_eq hmn hr1 h_lin_indep_3 hch cF K
  classical
  set G := K.G with h_zero_2
  set n := G.n with h_degree_eq_4
  have hn : n = r := K.n_eq
  have hnpos : 0 < n := by omega
  set composite_factor : ℕ → E.w.W.M.F := fun j => E.ℛ.sieve_map_definition (K.C.weighted_step_function (n - j)) (G.modulus_exponent_shifted j) (G.X j) with h_13
  have last_component_8 : ∀ j, chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m (K.C.weighted_step_function (n - j)) := fun j => K.to_witness _ (Nat.sub_le _ _)
  have witt_vector_exists : uniform_random_variable fun o (j : Fin n) => G.X j o := by
    have h0 := G.unit_interval_measure.comp (surjective_add_hom_is_measurable (AddMonoidHom.fst _ _) Prod.fst_surjective)
    exact h0
  obtain ⟨hu, hI⟩ := (indep_pi_iff (E := fun j : Fin n => G.X j)).1 witt_vector_exists
  have normalized_cross_term : ∀ j : Fin n, is_admissible_packing E.w E.sc m (G.modulus_exponent_shifted j) := fun j => (K.adm j j.2).1
  haveI := E.w.toExt.is_dense_field_ext
  obtain ⟨𝒦, hK, y_hyp, -⟩ := exists_normed_set_containing_family (W := E.w.W) hI (x := fun j : Fin n => composite_factor j)
    (fun j => ⟨E.ℛ.apply_satisfies _ (last_component_8 j) (normalized_cross_term j) (hu j), E.ℛ.fix _ (last_component_8 j) (normalized_cross_term j) (hu j)⟩)
  have factor_in_k : ∀ j < n, composite_factor j ∈ 𝒦 := fun j hj => y_hyp ⟨j, hj⟩
  let emb : {j : Fin n // 1 ≤ j.1} ↪ ℕ := ⟨fun i => i.1.1, fun i i' h => Subtype.ext (Fin.ext h)⟩
  set s : Finset ℕ := (Finset.univ : Finset {j : Fin n // 1 ≤ j.1}).map emb with hs
  have h0s : (0 : ℕ) ∉ s := by
    intro h
    obtain ⟨i, -, hi⟩ := Finset.mem_map.1 h
    have : 1 ≤ i.1.1 := i.2
    have hi' : i.1.1 = 0 := hi
    omega
  have hrange : Finset.range n = insert 0 s := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert]
    constructor
    · intro hj
      by_cases h0 : j = 0
      · exact Or.inl h0
      · refine Or.inr (Finset.mem_map.2 ⟨⟨⟨j, hj⟩, Nat.one_le_iff_ne_zero.2 h0⟩, Finset.mem_univ _, rfl⟩)
    · rintro (h0 | h)
      · omega
      · obtain ⟨i, -, hi⟩ := Finset.mem_map.1 h
        rw [← hi]
        exact i.1.2
  have hsplit : build_moment_sequence_via_range E.ℛ G K.C.weighted_step_function = composite_factor 0 ⊞₂ span_of_finset_pairwise s composite_factor := by
    show span_of_finset_pairwise (Finset.range n) composite_factor = _
    rw [hrange]
    exact entropy_decomposition_determinant.probabilistic_independence_bounds.independent_sum_insert hK h0s fun j hj => factor_in_k j (by
      rw [← hrange] at hj
      exact Finset.mem_range.1 hj)
  have h_prod_bound : E.product_construction_diophantine_approximation_main_10 (fun i : {j : Fin n // 1 ≤ j.1} => K.C.weighted_step_function (n - i.1.1)) (fun i => G.modulus_exponent_shifted i.1.1)
      (fun i => G.X i.1.1) = span_of_finset_pairwise s composite_factor := by
    rw [hs, entropy_decomposition_determinant.probabilistic_independence_bounds.convex_finset_sum_and_digit_independence.sum_embedding_map hK emb (fun i _ => factor_in_k _ i.1.2)]
    rfl
  rw [h_prod_bound, hsplit]
  refine (additive_combinatorics_sieve.Field.reduction_data_field_valuation_galois.dist_nonexpanding_under E.S.res _ _).trans ?_
  have height_product_bound_height_invariance_and_dependence : dist (composite_factor 0 ⊞₂ span_of_finset_pairwise s composite_factor) (span_of_finset_pairwise s composite_factor) ≤ norm_from_origin (composite_factor 0) := by
    have h := op_lipschitz (composite_factor 0) (span_of_finset_pairwise s composite_factor) 0 (span_of_finset_pairwise s composite_factor)
    rw [midpoint_zero_left, dist_self, add_zero] at h
    exact h
  refine height_product_bound_height_invariance_and_dependence.trans ?_
  have norm_inv_two_complex_le_one : 2 ≤ E.nat_matrix_to_real := le_trans (by omega) hE.1
  have hP : K.C.weighted_step_function (n - 0) = E.mk_word (F r) := by
    rw [Nat.sub_zero, K.step_value_eq_word n le_rfl, hn]
  have h1 := spectral_character_approximation.sieve_data_structure_spectral_character_approximation.resultant_difference_bound E.ℛ (by omega) norm_inv_two_complex_le_one (last_component_8 0) (last_component_8 0) (normalized_cross_term ⟨0, hnpos⟩)
    (hu ⟨0, hnpos⟩)
  rw [normed_smul_metric_space.norm_sq_eq_sq_norm] at h1
  have h_coeff_eq_5 := (abs_le.mp h1).2
  change norm_from_origin (composite_factor 0) ≤ _
  have h2 : norm_from_origin (composite_factor 0) ^ 2 - automorphism_family_distance m (E.mk_word (F r)) (E.mk_word (F r)) ≤ E.sc.e * E.sc.T ^ 2 := by
    have h3 : norm_from_origin (composite_factor 0) ^ 2 - automorphism_family_distance m (K.C.weighted_step_function (n - 0)) (K.C.weighted_step_function (n - 0)) ≤ E.sc.e * E.sc.T ^ 2 := h_coeff_eq_5
    rwa [hP] at h3
  have one_point_weighted_sum_probabilistic_independence_bounds : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have analytic_approx : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.sc_T_lower_bound
  have hZT : E.Z ≤ E.sc.T := by
    have h2 : E.Z ^ (2 * k + 2) ≤ E.sc.T := hE.2.1
    have h3 : E.Z ≤ E.Z ^ (2 * k + 2) := le_self_pow₀ one_point_weighted_sum_probabilistic_independence_bounds (by omega)
    linarith
  have h_t_pos_2 : 0 < E.sc.T := lt_of_lt_of_le one_pos analytic_approx
  have h_set_eq_2 : 0 < E.Z ^ k := pow_pos (lt_of_lt_of_le one_pos one_point_weighted_sum_probabilistic_independence_bounds) k
  have h_ramification_tower : E.sc.e * E.sc.T ^ 2 ≤ ((E.Z ^ k)⁻¹) ^ 2 := by
    have he : E.sc.e ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ := E.beta_T_bounds.1.1.1
    have h_continuous_3 : 0 < E.sc.T ^ E.nat_matrix_to_real := pow_pos h_t_pos_2 _
    have h_pow_succ_split : 0 < (E.Z ^ k) ^ 2 := pow_pos h_set_eq_2 2
    have hle : E.sc.T ^ 2 * (E.Z ^ k) ^ 2 ≤ E.sc.T ^ E.nat_matrix_to_real := by
      have a1 : (E.Z ^ k) ^ 2 ≤ (E.sc.T ^ k) ^ 2 :=
        pow_le_pow_left₀ h_set_eq_2.le (pow_le_pow_left₀ (by linarith) hZT k) 2
      have a2 : E.sc.T ^ 2 * (E.sc.T ^ k) ^ 2 = E.sc.T ^ (2 * k + 2) := by ring
      have a3 : E.sc.T ^ (2 * k + 2) ≤ E.sc.T ^ E.nat_matrix_to_real := pow_le_pow_right₀ analytic_approx hE.1
      nlinarith [pow_pos h_t_pos_2 2]
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right he (sq_nonneg _)
      _ = E.sc.T ^ 2 / E.sc.T ^ E.nat_matrix_to_real := by rw [div_eq_mul_inv, mul_comm]
      _ ≤ ((E.Z ^ k) ^ 2)⁻¹ := by
          rw [div_le_iff₀ h_continuous_3, inv_mul_eq_div, le_div_iff₀ h_pow_succ_split]
          exact hle
      _ = ((E.Z ^ k)⁻¹) ^ 2 := (inv_pow _ _).symm
  set g := automorphism_family_distance m (E.mk_word (F r)) (E.mk_word (F r))
  set ε := (E.Z ^ k)⁻¹
  have hε : 0 ≤ ε := inv_nonneg.2 h_set_eq_2.le
  have hsq : norm_from_origin (composite_factor 0) ^ 2 ≤ (Real.sqrt g + ε) ^ 2 := by
    have hg : g ≤ Real.sqrt g ^ 2 := by
      rcases le_or_gt 0 g with h | h
      · rw [Real.sq_sqrt h]
      · nlinarith [sq_nonneg (Real.sqrt g)]
    nlinarith [Real.sqrt_nonneg g, h2, h_ramification_tower]
  exact (pow_le_pow_iff_left₀ (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _) (add_nonneg (Real.sqrt_nonneg g) hε) two_ne_zero).1 hsq

end spectral_character_approximation.density_estimate_extension

end
