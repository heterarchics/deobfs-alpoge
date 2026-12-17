import Proofs.matrix_height_bounds
import Proofs.integral_multiple_height_bounds

noncomputable section

namespace multivariate_polynomial_homogeneous.heights_valuations_kahler

open NumberField Polynomial Module entropy_decomposition_determinant bounded_height_framework bounded_height_framework.D

section
variable {F : Type} [Field F] [NumberField F]

private theorem infinite_place_count_le_degree : Fintype.card (InfinitePlace F) ≤ finrank ℚ F := by
  rw [← Embeddings.card F ℂ]
  exact Fintype.card_le_of_surjective InfinitePlace.mk fun w => ⟨w.embedding, w.mk_embedding⟩

private theorem at_most_one_small_shift (w : InfinitePlace F) (u : F) (s : Finset ℕ) :
    (s.filter fun j : ℕ => w (u + j) < 1 / 2).card ≤ 1 := by
  refine Finset.card_le_one.2 fun j₁ h₁ j₂ h₂ => ?_
  rw [Finset.mem_filter, ← w.norm_embedding_eq] at h₁ h₂
  have h : |(j₁ : ℝ) - j₂| < 1 := by
    have e : (((j₁ : ℝ) - j₂ : ℝ) : ℂ) = w.embedding (u + j₁) - w.embedding (u + j₂) := by
      simp
    rw [← Real.norm_eq_abs, ← Complex.norm_real, e]
    exact (norm_sub_le _ _).trans_lt (by linarith [h₁.2, h₂.2])
  rcases abs_sub_lt_iff.1 h with ⟨h1, h2⟩
  have exponential_size_bound : j₁ < j₂ + 1 := by exact_mod_cast (by linarith : (j₁ : ℝ) < j₂ + 1)
  have product_le_exponential : j₂ < j₁ + 1 := by exact_mod_cast (by linarith : (j₂ : ℝ) < j₁ + 1)
  omega

theorem unit_existence_for_update (u : F) (q : F[X]) (hq : q ≠ 0) :
    ∃ j : ℕ, j ≤ finrank ℚ F + q.natDegree ∧ q.eval (-(j : F)) ≠ 0 ∧
      ∀ w : InfinitePlace F, 1 / 2 ≤ w (u + j) := by
  classical
  set S := Finset.range (finrank ℚ F + q.natDegree + 1)
  set B₁ := Finset.univ.biUnion fun w : InfinitePlace F => S.filter fun j : ℕ => w (u + j) < 1 / 2
  set B₂ := S.filter fun j : ℕ => q.eval (-(j : F)) = 0
  have h₁ : B₁.card ≤ finrank ℚ F :=
    (Finset.card_biUnion_le_card_mul _ _ 1 fun w _ => at_most_one_small_shift w u S).trans <| by
      simpa using infinite_place_count_le_degree (F := F)
  have h₂ : B₂.card ≤ q.natDegree := by
    refine le_trans ?_ ((Multiset.toFinset_card_le q.roots).trans (card_roots' q))
    refine Finset.card_le_card_of_injOn (fun j : ℕ => -(j : F)) (fun j hj => ?_) fun _ _ _ _ h => ?_
    · simpa [B₂, mem_roots hq] using (Finset.mem_filter.1 hj).2
    · simpa using h
  obtain ⟨j, h_mem_filter_5, h_valuation_bound_4⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := B₁ ∪ B₂) (t := S) <| by
    rw [Finset.card_range]
    exact (Finset.card_union_le _ _).trans_lt (by omega)
  rw [Finset.mem_union, not_or] at h_valuation_bound_4
  refine ⟨j, Nat.lt_succ_iff.1 (Finset.mem_range.1 h_mem_filter_5),
    fun h0 => h_valuation_bound_4.2 (Finset.mem_filter.2 ⟨h_mem_filter_5, h0⟩), fun w => not_lt.1 fun hlt => ?_⟩
  exact h_valuation_bound_4.1 (Finset.mem_biUnion.2 ⟨w, Finset.mem_univ _, Finset.mem_filter.2 ⟨h_mem_filter_5, hlt⟩⟩)

theorem height_bound_via_logarithmic_derivative {a N d : ℕ} (hd : finrank ℚ F = d)
    {index_type_b_index_type_construction : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : monic_homogeneous_coeff_structure a N index_type_b_index_type_construction) {L : ℝ} (hL : 0 ≤ L)
    (bound_result_2 : ∀ i e, Real.log (max 1 (house (((index_type_b_index_type_construction.coeff i).coeff e : 𝓞 F) : F))) ≤ L)
    (hDL : ∀ i e, Real.log (max 1 (house ((((derivative index_type_b_index_type_construction).coeff i).coeff e : 𝓞 F) : F))) ≤ L)
    (height_zero_one_bound : MvPolynomial.eval ![0, 1] (project_x (map_poly_to_base_field index_type_b_index_type_construction) (derivative (map_poly_to_base_field index_type_b_index_type_construction))) ≠ 0)
    {t : F} (hz : MvPolynomial.eval ![1, t] (project_x (map_poly_to_base_field index_type_b_index_type_construction) (derivative (map_poly_to_base_field index_type_b_index_type_construction))) =
      0)
    (hw : ∀ w : InfinitePlace F, w t ≤ 2) : diophantine_approximation_height_bounds.ht t ≤ degree_bound_formula_root_height_bound_homogenization_3 a N d * (1 + L) +
      Real.log 2 := by
  have is_unit_preserved_under_ring_map : MvPolynomial.map (algebraMap (𝓞 F) F) (bivariate_norm index_type_b_index_type_construction (derivative index_type_b_index_type_construction)) =
      project_x (map_poly_to_base_field index_type_b_index_type_construction) (derivative (map_poly_to_base_field index_type_b_index_type_construction)) := by
    rw [derivative_map]
    exact multivariate_polynomial_homogeneous.norm_commutes_with_ring_hom_multivariate_polynomial_homogeneous (MvPolynomial.map (algebraMap (𝓞 F) F)) hG.monic (derivative index_type_b_index_type_construction)
  have h_f_prop := resultant_is_homogeneous_root_height_bound_homogenization (monic_condition_via_reduction hG)
  have hh : (bivariate_norm index_type_b_index_type_construction (derivative index_type_b_index_type_construction)).IsHomogeneous (N * (a * (N - 1))) :=
    homogeneous_reflects_injective_map RingOfIntegers.coe_injective (by rw [is_unit_preserved_under_ring_map]; exact h_f_prop)
  set P := MvPolynomial.aeval (![1, X] : Fin 2 → (𝓞 F)[X]) (bivariate_norm index_type_b_index_type_construction (derivative index_type_b_index_type_construction))
  have h_bound_26 : Polynomial.aeval t P = 0 := by rw [aeval_one_X_aeval_eq_mv_eval_map, is_unit_preserved_under_ring_map]; exact hz
  have htop : P.coeff (N * (a * (N - 1))) ≠ 0 := by
    intro h0
    apply height_zero_one_bound
    rw [eval_at_zero_one_equals_leading_coeff h_f_prop, ← is_unit_preserved_under_ring_map, ← univariate_commutes_with_map, coeff_map]
    exact (congrArg (algebraMap (𝓞 F) F) h0).trans (map_zero _)
  have hc0 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 fun h => htop (by rw [h, coeff_zero])
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_leadingCoeff_smul P t h_bound_26)
  rw [Algebra.smul_def] at hy
  have hlc : height_bound_monomial_system.log_house P.leadingCoeff ≤ degree_bound_formula_root_height_bound_homogenization_3 a N d * (1 + L) := by
    obtain h | ⟨e, he⟩ := homogeneous_aeval_one_X_coeff_zero_or_single hh P.natDegree
    · exact absurd h hc0
    · unfold height_bound_monomial_system.log_house
      rw [leadingCoeff, show P.coeff P.natDegree = _ from he]
      exact house_bound_product_polys a N d F hd index_type_b_index_type_construction (derivative index_type_b_index_type_construction) L hL hG
        ((natDegree_derivative_le _).trans (by rw [hG.natDegree_eq]; omega))
        (fun i => (derivative_coeff_is_homogeneous_root_height_bound_homogenization hG i).totalDegree_le.trans
          ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))) bound_result_2 hDL e
  linarith [height_quotient_bound_root_height_bound_homogenization hc0 hy hw]

end

end multivariate_polynomial_homogeneous.heights_valuations_kahler
