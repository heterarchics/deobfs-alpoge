import Proofs.height_house_sum_bounds

noncomputable section
namespace bounded_height_framework_2.D.infinite_place_shift_bounds
open NumberField Polynomial bounded_height_framework_2.D.phase_map_structure_matrix_quadratic_forms_2 bounded_height_framework_2.D.approximation_condition_weighted_triple_approximation

section Shift
variable {F : Type} [Field F] [NumberField F]
open Module

theorem infinite_places_bounded_by_degree : Fintype.card (InfinitePlace F) ≤ finrank ℚ F := by
  rw [← Embeddings.card F ℂ]
  exact Fintype.card_le_of_surjective InfinitePlace.mk fun w => ⟨w.embedding, w.mk_embedding⟩

theorem small_valued_shifts_bound (w : InfinitePlace F) (u : F) (s : Finset ℕ) :
    (s.filter fun j : ℕ => w (u + j) < 1 / 2).card ≤ 1 := by
  refine Finset.card_le_one.2 fun j₁ h₁ j₂ h₂ => ?_
  rw [Finset.mem_filter, ← w.norm_embedding_eq] at h₁ h₂
  have h : ‖((j₁ : ℝ) - j₂ : ℝ)‖ < 1 := by
    have e : (((j₁ : ℝ) - j₂ : ℝ) : ℂ) = w.embedding (u + j₁) - w.embedding (u + j₂) := by
      rw [map_add, map_add, map_natCast, map_natCast]
      push_cast
      ring
    rw [← Complex.norm_real, e]
    exact (norm_sub_le _ _).trans_lt (by linarith [h₁.2, h₂.2])
  rw [Real.norm_eq_abs] at h
  rcases abs_sub_lt_iff.1 h with ⟨h1, h2⟩
  have a1 : (j₁ : ℝ) < j₂ + 1 := by linarith
  have a2 : (j₂ : ℝ) < j₁ + 1 := by linarith
  have box_power : j₁ < j₂ + 1 := by exact_mod_cast a1
  have box_scalar_multiple : j₂ < j₁ + 1 := by exact_mod_cast a2
  omega

theorem unit_existence_for_update (u : F) (q : F[X]) (hq : q ≠ 0) :
    ∃ j : ℕ, j ≤ finrank ℚ F + q.natDegree ∧ q.eval (-(j : F)) ≠ 0 ∧
      ∀ w : InfinitePlace F, 1 / 2 ≤ w (u + j) := by
  classical
  set S := Finset.range (finrank ℚ F + q.natDegree + 1) with hS
  set B₁ := (Finset.univ : Finset (InfinitePlace F)).biUnion fun w => S.filter fun j : ℕ => w (u + j) < 1 / 2
  set B₂ := S.filter fun j : ℕ => q.eval (-(j : F)) = 0
  have h₁ : B₁.card ≤ finrank ℚ F := by
    refine (Finset.card_biUnion_le_card_mul _ _ 1 fun w _ => small_valued_shifts_bound w u S).trans ?_
    rw [mul_one, Finset.card_univ]
    exact infinite_places_bounded_by_degree
  have h₂ : B₂.card ≤ q.natDegree := by
    refine le_trans ?_ ((Multiset.toFinset_card_le q.roots).trans (card_roots' q))
    refine Finset.card_le_card_of_injOn (fun j : ℕ => -(j : F)) (fun j hj => ?_) (fun j₁ _ j₂ _ h => ?_)
    · simp only [B₂, Finset.mem_coe, Finset.mem_filter] at hj
      simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hq, IsRoot.def]
      exact hj.2
    · simpa using h
  obtain ⟨j, h_mem_filter_12, h_valuation_bound_17⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := B₁ ∪ B₂) (t := S) (by
    rw [hS, Finset.card_range]
    calc (B₁ ∪ B₂).card ≤ B₁.card + B₂.card := Finset.card_union_le _ _
      _ < finrank ℚ F + q.natDegree + 1 := by omega)
  rw [Finset.mem_union, not_or] at h_valuation_bound_17
  refine ⟨j, by rw [hS, Finset.mem_range] at h_mem_filter_12; omega, fun h0 => h_valuation_bound_17.2 (Finset.mem_filter.2 ⟨h_mem_filter_12, h0⟩),
    fun w => ?_⟩
  by_contra hlt
  exact h_valuation_bound_17.1 (Finset.mem_biUnion.2 ⟨w, Finset.mem_univ _, Finset.mem_filter.2 ⟨h_mem_filter_12, lt_of_not_ge hlt⟩⟩)

end Shift

section Root
variable {F : Type} [Field F] [NumberField F]
open Module

theorem monic_homogeneous_degree_structure.helper_predicate_transfer {a N : ℕ} {index_type_b_index_type_construction : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : monic_homogeneous_degree_structure a N index_type_b_index_type_construction) :
    complex_structure_matrix a N (lift_to_field index_type_b_index_type_construction) :=
  ⟨hG.monic.map _, by rw [hG.monic.natDegree_map, hG.deg], fun i hi => by
    rw [coeff_map]
    exact (hG.hom i hi).map _⟩

theorem height_upper_bound_infinite_place_shift_bounds {cr : ℕ → ℕ → ℕ → ℕ} (hs : resultant_height_bound_statement cr) {a N d : ℕ} (hd : finrank ℚ F = d)
    {index_type_b_index_type_construction : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : monic_homogeneous_degree_structure a N index_type_b_index_type_construction) {L : ℝ} (hL : 0 ≤ L)
    (bound_result_2 : ∀ i e, Real.log (max 1 (house (((index_type_b_index_type_construction.coeff i).coeff e : 𝓞 F) : F))) ≤ L)
    (hDL : ∀ i e, Real.log (max 1 (house ((((derivative index_type_b_index_type_construction).coeff i).coeff e : 𝓞 F) : F))) ≤ L)
    (height_zero_one_bound : MvPolynomial.eval ![0, 1] (project_x (lift_to_field index_type_b_index_type_construction) (derivative (lift_to_field index_type_b_index_type_construction))) ≠ 0)
    {t : F} (hz : MvPolynomial.eval ![1, t] (project_x (lift_to_field index_type_b_index_type_construction) (derivative (lift_to_field index_type_b_index_type_construction))) = 0)
    (hw : ∀ w : InfinitePlace F, w t ≤ 2) : diophantine_approximation_height_bounds.ht t ≤ cr a N d * (1 + L) + Real.log 2 := by
  have hinj : Function.Injective (algebraMap (𝓞 F) F) := RingOfIntegers.coe_injective
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : MvPolynomial.map (algebraMap (𝓞 F) F) (resultant_norm_root_height_bounds_3 index_type_b_index_type_construction (derivative index_type_b_index_type_construction)) =
      project_x (lift_to_field index_type_b_index_type_construction) (derivative (lift_to_field index_type_b_index_type_construction)) := by
    rw [derivative_map]
    exact norm_commutes_with_ring_hom_root_height_bounds_3 (MvPolynomial.map (algebraMap (𝓞 F) F)) hG.monic (derivative index_type_b_index_type_construction)
  have h_f_prop := derivative_is_homogeneous (monic_homogeneous_degree_structure.helper_predicate_transfer hG)
  have hh : (resultant_norm_root_height_bounds_3 index_type_b_index_type_construction (derivative index_type_b_index_type_construction)).IsHomogeneous (N * (a * (N - 1))) :=
    homogeneous_under_injective_map hinj (by rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions]; exact h_f_prop)
  set P := MvPolynomial.aeval (![1, X] : Fin 2 → (𝓞 F)[X]) (resultant_norm_root_height_bounds_3 index_type_b_index_type_construction (derivative index_type_b_index_type_construction)) with h_p_def_4
  have h_bound_61 : Polynomial.aeval t P = 0 := by rw [h_p_def_4, aeval_eval_algebra_map, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions]; exact hz
  have htop : P.coeff (N * (a * (N - 1))) ≠ 0 := by
    intro h0
    apply height_zero_one_bound
    rw [eval_at_single_one_coeff h_f_prop, ← map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, MvPolynomial.coeff_map, ← aeval_one_X_coeff_degree_n hh, ← h_p_def_4,
      h0, map_zero]
  have hP0 : P ≠ 0 := fun h => htop (by rw [h, coeff_zero])
  have hc0 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hP0
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_leadingCoeff_smul P t h_bound_61)
  rw [Algebra.smul_def] at hy
  have h1 := height_div_bound_height_and_house_sum_bounds hc0 hy hw
  have hlc : bounded_height_framework_2.number_field_data.log_house P.leadingCoeff ≤ cr a N d * (1 + L) := by
    rcases aeval_one_X_coeff_homogeneous hh P.natDegree with h | ⟨e, he⟩
    · exact absurd h hc0
    · have log_height_upper_bound_height_bounds_and_monotonicity := hs a N d F hd index_type_b_index_type_construction (derivative index_type_b_index_type_construction) L hL hG
        ((natDegree_derivative_le _).trans (by rw [hG.deg]; omega))
        (fun i => (derivative_coeff_is_homogeneous_linear_substitution_homogeneous_polynomials hG i).totalDegree_le.trans
          ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))) bound_result_2 hDL e
      have coroot_commutes_with_other_e : P.coeff P.natDegree = (resultant_norm_root_height_bounds_3 index_type_b_index_type_construction (derivative index_type_b_index_type_construction)).coeff e := he
      unfold bounded_height_framework_2.number_field_data.log_house
      rw [leadingCoeff, coroot_commutes_with_other_e]
      exact log_height_upper_bound_height_bounds_and_monotonicity
  linarith

end Root

end bounded_height_framework_2.D.infinite_place_shift_bounds

namespace bounded_height_framework_2.D
open NumberField Polynomial bounded_height_framework_2.D.phase_map_structure_matrix_quadratic_forms_2 bounded_height_framework_2.D.approximation_condition_weighted_triple_approximation bounded_height_framework_2.D.infinite_place_shift_bounds

section partial_rref_form
variable {F : Type} [Field F] [NumberField F]
open Module

def shift_bound_param (a N d : ℕ) : ℕ := d + N * (a * (N - 1))

def degree_bound_param (a N d : ℕ) : ℕ := (a * N + 2) * (shift_bound_param a N d + d + 2)

def composite_bound_param_root_height_bounds_3 (cr : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  cr a N d * (1 + N + degree_bound_param a N d) + 1 + shift_bound_param a N d + degree_bound_param a N d

theorem auxiliary_real_inequality_root_height_bounds_3 {a N d n c j : ℕ} (hn : n ≤ a * N) (hc : 1 + n + c ≤ a * N + 2)
    (hj : j ≤ shift_bound_param a N d) {X : ℝ} (hX : 1 ≤ X) :
    (n : ℝ) + (1 + n + c) * (d * X) + n * j ≤ degree_bound_param a N d * X := by
  have key : n + (1 + n + c) * d + n * shift_bound_param a N d ≤ degree_bound_param a N d := by
    have h1 := Nat.mul_le_mul_right d hc
    have h2 := Nat.mul_le_mul_right (shift_bound_param a N d) hn
    unfold degree_bound_param
    nlinarith
  have F_a_relation : ((n + (1 + n + c) * d + n * shift_bound_param a N d : ℕ) : ℝ) ≤ degree_bound_param a N d := by
    exact_mod_cast key
  push_cast at F_a_relation
  have hj' : (j : ℝ) ≤ shift_bound_param a N d := by exact_mod_cast hj
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have e1 : (n : ℝ) ≤ n * X := le_mul_of_one_le_right quadratic_form_real_part_nonnegativity hX
  have e2 : (n : ℝ) * j ≤ n * shift_bound_param a N d * X :=
    (mul_le_mul_of_nonneg_left hj' quadratic_form_real_part_nonnegativity).trans (le_mul_of_one_le_right (by positivity) hX)
  calc (n : ℝ) + (1 + n + c) * (d * X) + n * j
      ≤ (n + (1 + n + c) * d + n * shift_bound_param a N d) * X := by nlinarith
    _ ≤ degree_bound_param a N d * X := mul_le_mul_of_nonneg_right F_a_relation (by linarith)

theorem height_of_zero_root_height_bounds_3 : diophantine_approximation_height_bounds.ht (0 : F) = 0 := by
  simp [diophantine_approximation_height_bounds.ht]

theorem log_house_le_one {x : F} (h : house x ≤ 1) : Real.log (max 1 (house x)) = 0 := by
  rw [max_eq_left h, Real.log_one]

theorem house_coe_nat_eq_self (n : ℕ) : house (n : F) = n := by
  have := house_intCast (K := F) n
  push_cast at this
  rw [this, abs_of_nonneg (Nat.cast_nonneg _)]


theorem cr_satisfies_property {cr : ℕ → ℕ → ℕ → ℕ} (hs : resultant_height_bound_statement cr) : height_approximation_statement (composite_bound_param_root_height_bounds_3 cr) := by
  intro a N d F _ _ hd G α β lam hD s t hst
  classical
  set complexity_val := complexity_measure_root_height_bounds_3 G α β lam with h_ratio_quantity_eq
  have moller_column_decomposition : 1 ≤ d := hd ▸ Module.finrank_pos
  have ha := hD.a1
  have hN := hD.N2
  have h_p_nonneg : ∀ p : tangent_space_structure F, 0 ≤ height_of_mv_polynomial p := fun p => Finset.sum_nonneg fun _ _ => height_nonneg_height_and_house_sum_bounds _
  have h_height_nonneg_2 : 0 ≤ polynomial_in_X_height G := Finset.sum_nonneg fun _ _ => h_p_nonneg _
  have h_log_disc_nonneg_3 : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F))
  have hα0 := height_nonneg_height_and_house_sum_bounds α
  have beta_ne_zero := height_nonneg_height_and_house_sum_bounds β
  have h_lam_nonneg := h_p_nonneg lam
  have hX1 : 1 ≤ complexity_val := by simp only [h_ratio_quantity_eq, complexity_measure_root_height_bounds_3]; linarith
  have h_log_height_nonneg_4 : 0 ≤ complexity_val := by linarith
  have hsum : polynomial_in_X_height G + height_of_mv_polynomial lam + diophantine_approximation_height_bounds.ht α + diophantine_approximation_height_bounds.ht β ≤ complexity_val := by simp only [h_ratio_quantity_eq, complexity_measure_root_height_bounds_3]; linarith
  have hdR : (finrank ℚ F : ℝ) = d := by rw [hd]
  have moller_character_formula : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  set J := shift_bound_param a N d with def_j_eq
  set K0 := degree_bound_param a N d with adjoin_def
  have homogeneous_component_mul_of_homogeneous : ((composite_bound_param_root_height_bounds_3 cr a N d : ℕ) : ℝ) = cr a N d * (1 + N + K0) + 1 + J + K0 := by
    simp only [composite_bound_param_root_height_bounds_3, def_j_eq, adjoin_def]
    push_cast
    ring
  have h_cast_nonneg_2 : (0 : ℝ) ≤ cr a N d := Nat.cast_nonneg _
  have h_nonneg_15 : (0 : ℝ) ≤ K0 := Nat.cast_nonneg _
  have j_squared_eq_neg_one : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have valuation_bound_submodule : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have nonneg_product_bound : (0 : ℝ) ≤ (composite_bound_param_root_height_bounds_3 cr a N d : ℝ) * complexity_val := by positivity
  have nonneg_product_bound_2 : (0 : ℝ) ≤ cr a N d * (1 + N + K0) := mul_nonneg h_cast_nonneg_2 (by positivity)
  have k0_mul_bound : (K0 : ℝ) * complexity_val ≤ (composite_bound_param_root_height_bounds_3 cr a N d : ℝ) * complexity_val := by
    refine mul_le_mul_of_nonneg_right ?_ h_log_height_nonneg_4
    rw [homogeneous_component_mul_of_homogeneous]
    linarith only [nonneg_product_bound_2, j_squared_eq_neg_one]
  have h_j_times_bound : (J : ℝ) * complexity_val ≤ (composite_bound_param_root_height_bounds_3 cr a N d : ℝ) * complexity_val := by
    refine mul_le_mul_of_nonneg_right ?_ h_log_height_nonneg_4
    rw [homogeneous_component_mul_of_homogeneous]
    linarith only [nonneg_product_bound_2, h_nonneg_15]
  have h_log_two_nonneg : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have h_log_two_gt : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hcz : ∀ e, (0 : tangent_space_structure F).coeff e = 0 := fun e => by simp
  have h_cz : ∀ e, (0 : MvPolynomial (Fin 2) (𝓞 F)).coeff e = 0 := fun e => by simp
  by_cases height_of_finite_family_nonneg : t = 0
  · left
    rw [height_of_finite_family_nonneg, height_of_zero_root_height_bounds_3]
    exact nonneg_product_bound
  have h_is_homogeneous_3 := derivative_is_homogeneous hD.form
  have h_ne_zero_right := resultant_nonzero_linear_substitution_homogeneous_polynomials hD
  obtain ⟨j, h_degree_bound_5, q_pow_ne_zero, w_nonzero⟩ := unit_existence_for_update t⁻¹
    (MvPolynomial.aeval (![Polynomial.X, 1] : Fin 2 → F[X]) (project_x G (derivative G))) (aeval_X_one_nonzero_homogeneous h_is_homogeneous_3 h_ne_zero_right)
  have witness_exists_2 : j ≤ J := h_degree_bound_5.trans (by
    rw [hd, def_j_eq, shift_bound_param]
    exact Nat.add_le_add_left (aeval_homogeneous_natDegree_bound_linear_substitution_homogeneous_polynomials h_is_homogeneous_3) _)
  have h_eval_ne_zero_12 : MvPolynomial.eval ![-(j : F), 1] (project_x G (derivative G)) ≠ 0 := by
    rwa [aeval_eval_commutes_linear_substitution_homogeneous_polynomials] at q_pow_ne_zero
  have h_j_lt_bound : (j : ℝ) ≤ J := by exact_mod_cast witness_exists_2
  have h_log_bound_13 : (j : ℝ) * Real.log 2 ≤ J * complexity_val :=
    calc (j : ℝ) * Real.log 2 ≤ J * 1 := mul_le_mul h_j_lt_bound h_log_two_nonneg h_log_two_gt j_squared_eq_neg_one
      _ ≤ J * complexity_val := mul_le_mul_of_nonneg_left hX1 j_squared_eq_neg_one
  obtain ⟨φ⟩ : Nonempty (F →+* ℂ) :=
    Fintype.card_pos_iff.1 (by rw [Embeddings.card]; exact Module.finrank_pos)
  have hu0 : t⁻¹ + (j : F) ≠ 0 := by
    intro h0
    have h := w_nonzero (InfinitePlace.mk φ)
    rw [h0, ← (InfinitePlace.mk φ).norm_embedding_eq, map_zero, norm_zero] at h
    norm_num at h
  have j_plus_one_le_t : 1 + (j : F) * t ≠ 0 := by
    have e : 1 + (j : F) * t = t * (t⁻¹ + j) := by rw [mul_add, mul_inv_cancel₀ height_of_finite_family_nonneg]; ring
    rw [e]
    exact mul_ne_zero height_of_finite_family_nonneg hu0
  have h_frac_identity : t / (1 + (j : F) * t) = (t⁻¹ + (j : F))⁻¹ := by
    rw [show t⁻¹ + (j : F) = (1 + (j : F) * t) / t by rw [eq_div_iff height_of_finite_family_nonneg, add_mul, inv_mul_cancel₀ height_of_finite_family_nonneg],
      inv_div]
  have hw' : ∀ w : InfinitePlace F, w (t / (1 + (j : F) * t)) ≤ 2 := by
    intro w
    have h := w_nonzero w
    rw [h_frac_identity, ← w.norm_embedding_eq, map_inv₀, norm_inv, w.norm_embedding_eq]
    calc (w (t⁻¹ + (j : F)))⁻¹ ≤ (1 / 2)⁻¹ := inv_anti₀ (by norm_num) h
      _ = 2 := by norm_num
  have height_prop := (bounded_height_framework_2.F.height_basic_properties_hold F (t⁻¹ + (j : F))).2.2.1
  have h_height_basic := (bounded_height_framework_2.F.height_basic_properties_hold F t).2.2.1
  have height_log_bound : diophantine_approximation_height_bounds.ht (t / (1 + (j : F) * t)) ≤ diophantine_approximation_height_bounds.ht t + j * Real.log 2 := by
    rw [h_frac_identity, height_prop]
    have := height_add_nat_le t⁻¹ j
    rwa [h_height_basic] at this
  have height_bound_step : diophantine_approximation_height_bounds.ht t ≤ diophantine_approximation_height_bounds.ht (t / (1 + (j : F) * t)) + j * Real.log 2 := by
    rw [h_frac_identity, height_prop]
    have := height_sub_nat_le (t⁻¹ + (j : F)) j
    rw [add_sub_cancel_right, h_height_basic] at this
    exact this
  obtain ⟨m₁, hm₁, hy₁, hl₁⟩ := exists_common_integral_multiple_finset (G.support.sigma fun i => (G.coeff i).support)
    (fun p => (G.coeff p.1).coeff p.2)
  obtain ⟨m₂, hm₂, hy₂, hl₂⟩ := exists_common_integral_multiple_finset lam.support (fun e => lam.coeff e)
  obtain ⟨m₃, h_common_multiple, common_multiple, hl2⟩ := exists_common_integral_multiple_finset (Finset.univ : Finset (Fin 2)) ![α, β]
  have hm1 : 1 ≤ m₁ * m₂ * m₃ := Nat.mul_pos (Nat.mul_pos hm₁ hm₂) h_common_multiple
  have isderm_implies_homogeneity : ((m₁ * m₂ * m₃ : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  set R := (algebraMap (𝓞 F) F).range with r_def
  have h_nat_cast_mem : ∀ n : ℕ, (n : F) ∈ R := fun n => natCast_mem R n
  have h_mul_mem_ring : ∀ (n : ℕ) (x : F), (∃ y : 𝓞 F, (y : F) = n * x) → (n : F) * x ∈ R :=
    fun n x ⟨y, hy⟩ => RingHom.mem_range.2 ⟨y, hy⟩
  have h_integrable_on_3 : ∀ i e, ((m₁ * m₂ * m₃ : ℕ) : F) * (G.coeff i).coeff e ∈ R := by
    intro i e
    by_cases hmem : (⟨i, e⟩ : (_ : ℕ) × (Fin 2 →₀ ℕ)) ∈ G.support.sigma fun i => (G.coeff i).support
    · have h := h_mul_mem_ring m₁ _ (hy₁ _ hmem)
      rw [show ((m₁ * m₂ * m₃ : ℕ) : F) * (G.coeff i).coeff e =
        ((m₂ * m₃ : ℕ) : F) * ((m₁ : F) * (G.coeff i).coeff e) by push_cast; ring]
      exact R.mul_mem (h_nat_cast_mem _) h
    · have h0 : (G.coeff i).coeff e = 0 := by
        simp only [Finset.mem_sigma, Polynomial.mem_support_iff, MvPolynomial.mem_support_iff, not_and_or,
          not_not] at hmem
        rcases hmem with h | h
        · rw [h, hcz]
        · exact h
      rw [h0, mul_zero]
      exact R.zero_mem
  have coeff_in_ring : ∀ e, ((m₁ * m₂ * m₃ : ℕ) : F) * lam.coeff e ∈ R := by
    intro e
    by_cases hmem : e ∈ lam.support
    · have h := h_mul_mem_ring m₂ _ (hy₂ e hmem)
      rw [show ((m₁ * m₂ * m₃ : ℕ) : F) * lam.coeff e = ((m₁ * m₃ : ℕ) : F) * ((m₂ : F) * lam.coeff e) by
        push_cast; ring]
      exact R.mul_mem (h_nat_cast_mem _) h
    · rw [MvPolynomial.mem_support_iff, not_not] at hmem
      rw [hmem, mul_zero]
      exact R.zero_mem
  have h_all_integral : ((m₁ * m₂ * m₃ : ℕ) : F) * α ∈ R := by
    have h := h_mul_mem_ring m₃ _ (common_multiple 0 (Finset.mem_univ _))
    simp only [Matrix.cons_val_zero] at h
    rw [show ((m₁ * m₂ * m₃ : ℕ) : F) * α = ((m₁ * m₂ : ℕ) : F) * ((m₃ : F) * α) by push_cast; ring]
    exact R.mul_mem (h_nat_cast_mem _) h
  have product_in_ideal_2 : ((m₁ * m₂ * m₃ : ℕ) : F) * β ∈ R := by
    have h := h_mul_mem_ring m₃ _ (common_multiple 1 (Finset.mem_univ _))
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h
    rw [show ((m₁ * m₂ * m₃ : ℕ) : F) * β = ((m₁ * m₂ : ℕ) : F) * ((m₃ : F) * β) by push_cast; ring]
    exact R.mul_mem (h_nat_cast_mem _) h
  have h_log_decomposition : Real.log (m₁ * m₂ * m₃ : ℕ) ≤ d * complexity_val := by
    have e1 : ∑ p ∈ G.support.sigma (fun i => (G.coeff i).support),
        (finrank ℚ F : ℝ) * diophantine_approximation_height_bounds.ht ((G.coeff p.1).coeff p.2) = finrank ℚ F * polynomial_in_X_height G := by
      rw [Finset.sum_sigma, polynomial_in_X_height, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [height_of_mv_polynomial, Finset.mul_sum]
    have e2 : ∑ e ∈ lam.support, (finrank ℚ F : ℝ) * diophantine_approximation_height_bounds.ht (lam.coeff e) = finrank ℚ F * height_of_mv_polynomial lam := by
      rw [height_of_mv_polynomial, Finset.mul_sum]
    have phi_preserves_sum_condition : ∑ i : Fin 2, (finrank ℚ F : ℝ) * diophantine_approximation_height_bounds.ht (![α, β] i) =
        finrank ℚ F * (diophantine_approximation_height_bounds.ht α + diophantine_approximation_height_bounds.ht β) := by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [e1, hdR] at hl₁
    rw [e2, hdR] at hl₂
    rw [phi_preserves_sum_condition, hdR] at hl2
    rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left hsum moller_character_formula
    rw [mul_add, mul_add, mul_add] at this
    rw [mul_add] at hl2
    linarith only [this, hl₁, hl₂, hl2]
  have h_j_bound_4 : ∀ x : F, diophantine_approximation_height_bounds.ht x ≤ complexity_val → Real.log (max 1 (house x)) ≤ d * complexity_val := by
    intro x hx
    obtain ⟨-, -, -, -, h⟩ := exists_integral_multiple_with_log_bound_height_and_house_sum_bounds x
    rw [hdR] at h
    exact h.trans (mul_le_mul_of_nonneg_left hx moller_character_formula)
  have h_continuous_on_5 : ∀ i e, Real.log (max 1 (house ((G.coeff i).coeff e))) ≤ d * complexity_val := by
    intro i e
    refine h_j_bound_4 _ ?_
    by_cases hi : i ∈ G.support
    · by_cases he : e ∈ (G.coeff i).support
      · calc diophantine_approximation_height_bounds.ht ((G.coeff i).coeff e) ≤ height_of_mv_polynomial (G.coeff i) :=
            Finset.single_le_sum (f := fun e => diophantine_approximation_height_bounds.ht ((G.coeff i).coeff e)) (fun _ _ => height_nonneg_height_and_house_sum_bounds _) he
          _ ≤ polynomial_in_X_height G := Finset.single_le_sum (f := fun i => height_of_mv_polynomial (G.coeff i)) (fun _ _ => h_p_nonneg _) hi
          _ ≤ complexity_val := by linarith
      · rw [MvPolynomial.mem_support_iff, not_not] at he
        rw [he, height_of_zero_root_height_bounds_3]
        linarith
    · rw [Polynomial.mem_support_iff, not_not] at hi
      rw [hi, hcz, height_of_zero_root_height_bounds_3]
      linarith
  have h_log_bound_37 : ∀ e, Real.log (max 1 (house (lam.coeff e))) ≤ d * complexity_val := by
    intro e
    refine h_j_bound_4 _ ?_
    by_cases he : e ∈ lam.support
    · calc diophantine_approximation_height_bounds.ht (lam.coeff e) ≤ height_of_mv_polynomial lam :=
          Finset.single_le_sum (f := fun e => diophantine_approximation_height_bounds.ht (lam.coeff e)) (fun _ _ => height_nonneg_height_and_house_sum_bounds _) he
        _ ≤ complexity_val := by linarith
    · rw [MvPolynomial.mem_support_iff, not_not] at he
      rw [he, height_of_zero_root_height_bounds_3]
      linarith
  have h_continuous_at_4 : Real.log (max 1 (house α)) ≤ d * complexity_val := h_j_bound_4 α (by linarith)
  have h_beta_bound_2 : Real.log (max 1 (house β)) ≤ d * complexity_val := h_j_bound_4 β (by linarith)
  generalize m₁ * m₂ * m₃ = m at h_integrable_on_3 coeff_in_ring h_all_integral product_in_ideal_2 h_log_decomposition hm1 isderm_implies_homogeneity
  have h_m_le_exp_l : (m : ℝ) ≤ Real.exp (d * complexity_val) := (Real.log_le_iff_le_exp (by positivity)).1 h_log_decomposition
  have h_log_height_7 : ∀ i, (G.map (linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials (m : F) (j : F) : tangent_space_structure F →+* tangent_space_structure F)).coeff i ∈
      (MvPolynomial.map (algebraMap (𝓞 F) F)).range := by
    intro i
    rw [coeff_map, RingHom.coe_coe]
    rcases lt_trichotomy i N with hi | hi | hi
    · have h := substitution_in_integral_range (G.coeff i) m j 0 (fun e he => by
        have hw := hD.form.hom i hi.le (MvPolynomial.mem_support_iff.1 he)
        rw [finsupp_weight_fin_two] at hw
        have hk : 1 ≤ e 0 + e 1 := by
          rw [hw]
          exact Nat.mul_pos (by omega) (by omega)
        obtain ⟨y, hy⟩ := RingHom.mem_range.1 (R.mul_mem (R.pow_mem (h_nat_cast_mem m) (e 0 + e 1 - 1)) (h_integrable_on_3 i e))
        refine ⟨y, ?_⟩
        rw [show ((y : 𝓞 F) : F) = (algebraMap (𝓞 F) F) y from rfl, hy,
          show e 0 + e 1 + 0 = (e 0 + e 1 - 1) + 1 by omega, pow_succ]
        ring)
      rwa [pow_zero, map_one, one_mul] at h
    · have h1 : G.coeff N = 1 := by
        have := hD.form.monic.coeff_natDegree
        rwa [hD.form.deg] at this
      rw [hi, h1, map_one]
      exact Subring.one_mem _
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [hD.form.deg]; exact hi), map_zero]
      exact Subring.zero_mem _
  obtain ⟨index_type_b_index_type_construction, coeff_zero_ne⟩ := (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun i => RingHom.mem_range.1 (h_log_height_7 i))
  have h_lift_to_field : lift_to_field index_type_b_index_type_construction = G.map (linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials (m : F) (j : F) : tangent_space_structure F →+* tangent_space_structure F) := coeff_zero_ne
  obtain ⟨h_aux_5, h_log_pow_bound⟩ := RingHom.mem_range.1 (substitution_in_integral_range lam m j 2 (fun e _ => by
    obtain ⟨y, hy⟩ := RingHom.mem_range.1 (R.mul_mem (R.pow_mem (h_nat_cast_mem m) (e 0 + e 1 + 1)) (coeff_in_ring e))
    refine ⟨y, ?_⟩
    rw [show ((y : 𝓞 F) : F) = (algebraMap (𝓞 F) F) y from rfl, hy,
      show e 0 + e 1 + 2 = (e 0 + e 1 + 1) + 1 by omega, pow_succ]
    ring))
  obtain ⟨α₁, hα₁⟩ := RingHom.mem_range.1 (show (m : F) * (α + j * β) ∈ R by
    rw [show (m : F) * (α + j * β) = (m : F) * α + (j : F) * ((m : F) * β) by ring]
    exact R.add_mem h_all_integral (R.mul_mem (h_nat_cast_mem j) product_in_ideal_2))
  obtain ⟨β₁, hβ₁⟩ := RingHom.mem_range.1 product_in_ideal_2
  have hα₁' : ((α₁ : 𝓞 F) : F) = (m : F) * (α + j * β) := hα₁
  have h_beta1_eq : ((β₁ : 𝓞 F) : F) = (m : F) * β := hβ₁
  have matrix_step_data : matrix_step_function_data_structure a N (lift_to_field index_type_b_index_type_construction) (α₁ : F) (β₁ : F) (h_aux_5.map (algebraMap (𝓞 F) F)) := by
    rw [h_lift_to_field, h_log_pow_bound, hα₁', h_beta1_eq]
    exact preserved_under_map_linear_substitution_homogeneous_polynomials hD isderm_implies_homogeneity (j : F)
  have h_ring : monic_homogeneous_degree_structure a N index_type_b_index_type_construction := preserved_under_injective_map_linear_substitution_homogeneous_polynomials RingOfIntegers.coe_injective (complex_structure_matrix.implies_linear_substitution_homogeneous_polynomials matrix_step_data.form)
  have delta_ne_zero_3 : project_x (lift_to_field index_type_b_index_type_construction) (derivative (lift_to_field index_type_b_index_type_construction)) =
      linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials (m : F) (j : F) (project_x G (derivative G)) := by
    rw [h_lift_to_field]
    exact discriminant_map_commute hD.form.monic _ _
  have height_zero_one_bound : MvPolynomial.eval ![0, 1] (project_x (lift_to_field index_type_b_index_type_construction) (derivative (lift_to_field index_type_b_index_type_construction))) ≠ 0 := by
    rw [delta_ne_zero_3, eval_of_linear_substitution, show (m : F) * (0 - (j : F) * 1) = (m : F) * -(j : F) by ring,
      eval_homogeneous_scaling_matrix_quadratic_forms_3 h_is_homogeneous_3]
    exact mul_ne_zero (pow_ne_zero _ isderm_implies_homogeneity) h_eval_ne_zero_12
  have ratio_le_sum_cross : ![(m : F) * (1 - (j : F) * (t / (1 + (j : F) * t))), (m : F) * (t / (1 + (j : F) * t))] =
      ![(m : F) / (1 + (j : F) * t) * 1, (m : F) / (1 + (j : F) * t) * t] := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      field_simp
      ring
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp
  have eval_substitution_eq : MvPolynomial.eval ![1, t / (1 + (j : F) * t)] (project_x (lift_to_field index_type_b_index_type_construction) (derivative (lift_to_field index_type_b_index_type_construction))) =
      ((m : F) / (1 + (j : F) * t)) ^ (N * (a * (N - 1))) * MvPolynomial.eval ![1, t] (project_x G (derivative G)) := by
    rw [delta_ne_zero_3, eval_of_linear_substitution, ratio_le_sum_cross, eval_homogeneous_scaling_matrix_quadratic_forms_3 h_is_homogeneous_3]
  have existence_special_eigenvector : (lift_to_field index_type_b_index_type_construction).eval₂ (MvPolynomial.eval ![1, t / (1 + (j : F) * t)])
      (((m : F) / (1 + (j : F) * t)) ^ a * s) = 0 := by
    rw [h_lift_to_field, eval_transformed_polynomial_linear_substitution_homogeneous_polynomials hD.form (m : F) (j : F) s t j_plus_one_le_t, hst, mul_zero]
  have h_coeff_eq_5 : ∀ i e, (((index_type_b_index_type_construction.coeff i).coeff e : 𝓞 F) : F) =
      ((G.map (linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials (m : F) (j : F) : tangent_space_structure F →+* tangent_space_structure F)).coeff i).coeff e := by
    intro i e
    rw [← h_lift_to_field, Polynomial.coeff_map, MvPolynomial.coeff_map]
  have approx_comap_prop : ∀ i e, Real.log (max 1 (house (((index_type_b_index_type_construction.coeff i).coeff e : 𝓞 F) : F))) ≤ K0 * complexity_val := by
    intro i e
    rw [h_coeff_eq_5, coeff_map, RingHom.coe_coe]
    rcases lt_or_ge i N with hi | hi
    · have h := house_coeff_substitution_log_bound (hD.form.hom i hi.le) m j 0 hm1 (by positivity) (h_continuous_on_5 i)
        h_log_decomposition e
      rw [pow_zero, map_one, one_mul] at h
      have hn : a * (N - i) ≤ a * N := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      exact h.trans (auxiliary_real_inequality_root_height_bounds_3 hn (by omega) witness_exists_2 hX1)
    · have hle : house (((linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials (m : F) (j : F)) (G.coeff i)).coeff e) ≤ 1 := by
        rcases hi.lt_or_eq with hi | hi
        · rw [coeff_eq_zero_of_natDegree_lt (by rw [hD.form.deg]; exact hi), map_zero, hcz,
            house_zero_height_and_house_sum_bounds]
          exact zero_le_one
        · have h1 : G.coeff N = 1 := by
            have := hD.form.monic.coeff_natDegree
            rwa [hD.form.deg] at this
          rw [← hi, h1, map_one, MvPolynomial.coeff_one]
          split_ifs
          · rw [house_one_height_and_house_sum_bounds]
          · rw [house_zero_height_and_house_sum_bounds]
            exact zero_le_one
      rw [log_house_le_one hle]
      positivity
  have h_log_house_bound_13 : ∀ e, Real.log (max 1 (house ((h_aux_5.coeff e : 𝓞 F) : F))) ≤ K0 * complexity_val := by
    intro e
    have hce : ((h_aux_5.coeff e : 𝓞 F) : F) =
        (MvPolynomial.C ((m : F) ^ 2) * linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials (m : F) (j : F) lam).coeff e := by
      rw [← h_log_pow_bound, MvPolynomial.coeff_map]
    rw [hce]
    have h := house_coeff_substitution_log_bound hD.is_homogeneous_5 m j 2 hm1 (by positivity) h_log_bound_37 h_log_decomposition e
    have haN : a ≤ a * N := Nat.le_mul_of_pos_right a (by omega)
    exact h.trans (auxiliary_real_inequality_root_height_bounds_3 (by omega) (by omega) witness_exists_2 hX1)
  have house_bound : ∀ x : F, Real.log (max 1 (house x)) ≤ d * complexity_val → house ((m : F) * x) ≤ Real.exp (2 * (d * complexity_val)) := by
    intro x hx
    calc house ((m : F) * x) ≤ house (m : F) * house x := house_mul_le _ _
      _ ≤ Real.exp (d * complexity_val) * Real.exp (d * complexity_val) := by
          rw [house_coe_nat_eq_self]
          exact mul_le_mul h_m_le_exp_l (house_bound_by_exp hx) (house_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (2 * (d * complexity_val)) := by rw [← Real.exp_add]; ring_nf
  have h_one_le_sz := auxiliary_real_inequality_root_height_bounds_3 (a := a) (N := N) (d := d) (n := 1) (c := 0) (j := j)
    (Nat.mul_pos (by omega) (by omega)) (by omega) witness_exists_2 hX1
  push_cast at h_one_le_sz
  have h_log_bound_11 : Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ K0 * complexity_val := by
    have h : house ((α₁ : 𝓞 F) : F) ≤ Real.exp (j + 2 * (d * complexity_val)) := by
      rw [hα₁', show (m : F) * (α + j * β) = (m : F) * α + (j : F) * ((m : F) * β) by ring]
      calc house ((m : F) * α + (j : F) * ((m : F) * β))
          ≤ house ((m : F) * α) + house (j : F) * house ((m : F) * β) :=
            (house_add_le _ _).trans (add_le_add le_rfl (house_mul_le _ _))
        _ ≤ Real.exp (2 * (d * complexity_val)) + j * Real.exp (2 * (d * complexity_val)) := by
            rw [house_coe_nat_eq_self]
            exact add_le_add (house_bound α h_continuous_at_4) (mul_le_mul_of_nonneg_left (house_bound β h_beta_bound_2) (Nat.cast_nonneg _))
        _ = (1 + j) * Real.exp (2 * (d * complexity_val)) := by ring
        _ ≤ Real.exp j * Real.exp (2 * (d * complexity_val)) :=
            mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (j : ℝ)]) (Real.exp_pos _).le
        _ = Real.exp (j + 2 * (d * complexity_val)) := (Real.exp_add _ _).symm
    refine (house_exp_implies_log_bound (by positivity) h).trans ?_
    linarith only [h_one_le_sz]
  have h_bounded_height_5 : Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ K0 * complexity_val := by
    rw [h_beta1_eq]
    refine (house_exp_implies_log_bound (by positivity) (house_bound β h_beta_bound_2)).trans ?_
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    linarith only [h_one_le_sz, this]
  have k0_mul_le : (K0 : ℝ) * complexity_val ≤ (N + K0) * complexity_val := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left valuation_bound_submodule) h_log_height_nonneg_4
  have h_param_power_bound : ∀ i e, Real.log (max 1 (house ((((derivative index_type_b_index_type_construction).coeff i).coeff e : 𝓞 F) : F))) ≤
      (N + K0) * complexity_val := by
    intro i e
    rw [derivative_coeff_formula_root_height_bounds_3, MvPolynomial.coeff_C_mul]
    by_cases hi : i + 1 ≤ N
    · have h1 : house (((((i : 𝓞 F) + 1) * (index_type_b_index_type_construction.coeff (i + 1)).coeff e : 𝓞 F) : F)) ≤
          Real.exp (N + K0 * complexity_val) := by
        have e1 : ((((i : 𝓞 F) + 1) * (index_type_b_index_type_construction.coeff (i + 1)).coeff e : 𝓞 F) : F) =
            ((i + 1 : ℕ) : F) * (((index_type_b_index_type_construction.coeff (i + 1)).coeff e : 𝓞 F) : F) := by
          push_cast
          ring
        rw [e1]
        refine (house_mul_le _ _).trans ?_
        rw [house_coe_nat_eq_self, Real.exp_add]
        refine mul_le_mul ?_ (house_bound_by_exp (approx_comap_prop (i + 1) e)) (house_nonneg _) (Real.exp_pos _).le
        calc ((i + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hi
          _ ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
      refine (house_exp_implies_log_bound (by positivity) h1).trans ?_
      have : (N : ℝ) ≤ N * complexity_val := le_mul_of_one_le_right valuation_bound_submodule hX1
      rw [add_mul]
      linarith only [this]
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [h_ring.deg]; omega), h_cz, mul_zero]
      have h0 : house (((0 : 𝓞 F) : F)) = 0 := by
        rw [show ((0 : 𝓞 F) : F) = 0 by norm_cast, house_zero_height_and_house_sum_bounds]
      rw [h0, max_eq_left zero_le_one, Real.log_one]
      positivity
  by_cases hz : MvPolynomial.eval ![1, t] (project_x G (derivative G)) = 0
  · left
    have hz' : MvPolynomial.eval ![1, t / (1 + (j : F) * t)]
        (project_x (lift_to_field index_type_b_index_type_construction) (derivative (lift_to_field index_type_b_index_type_construction))) = 0 := by
      rw [eval_substitution_eq, hz, mul_zero]
    have bounded_integral_power_and_root := height_upper_bound_infinite_place_shift_bounds hs hd h_ring (L := (N + K0) * complexity_val) (by positivity)
      (fun i e => (approx_comap_prop i e).trans k0_mul_le) h_param_power_bound height_zero_one_bound hz' hw'
    rw [homogeneous_component_mul_of_homogeneous]
    have h3 := mul_le_mul_of_nonneg_left hX1 h_cast_nonneg_2
    rw [mul_one] at h3
    have e1 : (cr a N d : ℝ) * (1 + (N + K0) * complexity_val) = cr a N d + cr a N d * N * complexity_val + cr a N d * K0 * complexity_val := by ring
    have e2 : ((cr a N d : ℝ) * (1 + N + K0) + 1 + J + K0) * complexity_val =
        cr a N d * complexity_val + cr a N d * N * complexity_val + cr a N d * K0 * complexity_val + complexity_val + J * complexity_val + K0 * complexity_val := by ring
    have k0_nonneg : (0 : ℝ) ≤ K0 * complexity_val := mul_nonneg h_nonneg_15 h_log_height_nonneg_4
    rw [e2]
    linarith only [height_bound_step, bounded_integral_power_and_root, h_log_bound_13, h3, h_log_two_nonneg, hX1, e1, k0_nonneg]
  · right
    refine ⟨index_type_b_index_type_construction, α₁, β₁, h_aux_5, ((m : F) / (1 + (j : F) * t)) ^ a * s, t / (1 + (j : F) * t), h_ring, matrix_step_data,
      fun i e => (approx_comap_prop i e).trans k0_mul_bound, h_log_bound_11.trans k0_mul_bound, h_bounded_height_5.trans k0_mul_bound, fun e => (h_log_house_bound_13 e).trans k0_mul_bound, height_zero_one_bound,
      ?_, existence_special_eigenvector, by linarith only [height_bound_step, h_log_bound_13, h_j_times_bound], by linarith only [height_log_bound, h_log_bound_13, h_j_times_bound], hw'⟩
    rw [eval_substitution_eq]
    exact mul_ne_zero (pow_ne_zero _ (div_ne_zero isderm_implies_homogeneity j_plus_one_le_t)) hz

end partial_rref_form

end bounded_height_framework_2.D
