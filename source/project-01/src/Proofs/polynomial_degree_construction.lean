module

public import Proofs.integral_closure_bound
public import Proofs.mv_poly_height_bounds
public import Proofs.poly_height_coefficient_bounds

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.cone_transcendental_construction.integral_closure_bound

open MvPolynomial bounded_height_framework_2.V.primcodable_structure Fintype bounded_height_framework_2.bounded_integral_presentation bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.transcendence_cone_existence

private theorem kernel_eq_span_of_generating_set {K : Type} [Field K] [CharZero K] {ι : Type} (v : ι → K) {g : ℕ}
    (f : Fin g → MvPolynomial ι ℤ) (hf : ∀ j, f j ∈ kernel_eval_hom v)
    (hgen : ∀ F ∈ kernel_eval_hom v, ∃ a : ℕ, g.factorial ^ a • F ∈ Ideal.span (Set.range f)) :
    RingHom.ker (aeval (R := ℚ) v) = Ideal.span (Set.range fun j => map (Int.castRingHom ℚ) (f j)) := by
  apply le_antisymm
  · intro P hP
    obtain ⟨N, hN, Q, hQ⟩ := height_bounds_and_integral_closure.clear_denominators_mv_polynomial_height_bounds_and_integral_closure P
    have not_in_vanishing_ideal_2 : Q ∈ kernel_eval_hom v := by
      rw [kernel_eval_hom, RingHom.mem_ker]
      have h1 : aeval (R := ℚ) v (map (algebraMap ℤ ℚ) Q) = aeval v Q := aeval_map_algebraMap ℚ v Q
      rw [← h1, hQ, map_mul, RingHom.mem_ker.mp hP, mul_zero]
    obtain ⟨a, ha⟩ := hgen Q not_in_vanishing_ideal_2
    have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : map (Int.castRingHom ℚ) (g.factorial ^ a • Q) ∈
        Ideal.span (Set.range fun j => map (Int.castRingHom ℚ) (f j)) := by
      have h2 := Ideal.mem_map_of_mem (map (Int.castRingHom ℚ)) ha
      rw [Ideal.map_span, ← Set.range_comp] at h2
      exact h2
    have heq : map (Int.castRingHom ℚ) (g.factorial ^ a • Q) =
        C ((g.factorial ^ a * N : ℕ) : ℚ) * P := by
      rw [map_nsmul, ← algebraMap_int_eq, hQ, nsmul_eq_mul, ← map_natCast (C : ℚ →+* MvPolynomial ι ℚ),
        ← map_natCast (C : ℚ →+* MvPolynomial ι ℚ) N, ← mul_assoc, ← map_mul]
      push_cast; ring_nf
    have hc : ((g.factorial ^ a * N : ℕ) : ℚ) ≠ 0 := by
      have := Nat.factorial_pos g
      positivity
    have h3 := Ideal.mul_mem_left _ (C ((g.factorial ^ a * N : ℕ) : ℚ)⁻¹) map_commutes_homogeneous_component_linear_forms_and_integrality_conditions
    rwa [heq, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] at h3
  · rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, ← algebraMap_int_eq, aeval_map_algebraMap]
    exact hf j

private theorem alg_indep_nonvanishing_integral_closure_bound {K σ : Type} [Field K] [CharZero K] {t : σ → K}
    (ht : AlgebraicIndependent ℚ t) {D : MvPolynomial σ ℤ} (hD : D ≠ 0) : aeval t D ≠ 0 := by
  intro h
  apply hD
  have h1 : aeval (R := ℚ) t (map (algebraMap ℤ ℚ) D) = 0 := by rw [aeval_map_algebraMap]; exact h
  have h2 : map (algebraMap ℤ ℚ) D = 0 := (injective_iff_map_eq_zero _).mp ht _ h1
  exact map_injective _ (algebraMap ℤ ℚ).injective_int (h2.trans (map_zero _).symm)

private theorem height_bound_constant_mv_poly {σ : Type} {g : ℕ} {a : MvPolynomial σ ℤ} (ha : bounded_height_number_field_conditions g a) :
    bounded_univariate_poly_of_mv g (Polynomial.C a) := by
  refine ⟨by simp, fun k => ?_⟩
  rw [Polynomial.coeff_C]
  split_ifs
  · exact ha
  · exact height_bounds_and_integral_closure.coeff_bound_zero_coefficient_bound_shift g

private theorem mul_X_degree_bound {σ : Type} {g : ℕ} {a : MvPolynomial σ ℤ} (ha : bounded_height_number_field_conditions g a) (hg : 1 ≤ g) :
    bounded_univariate_poly_of_mv g (Polynomial.C a * Polynomial.X) := by
  refine ⟨((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le).trans hg, fun k => ?_⟩
  rw [Polynomial.coeff_C_mul_X]
  split_ifs
  · exact ha
  · exact height_bounds_and_integral_closure.coeff_bound_zero_coefficient_bound_shift g

private theorem degree_bound_mul_constant {σ : Type} {g g' : ℕ} {c : MvPolynomial σ ℤ}
    {P : Polynomial (MvPolynomial σ ℤ)} (hc : bounded_height_number_field_conditions g c) (hP : bounded_univariate_poly_of_mv g' P) :
    bounded_univariate_poly_of_mv (g + g') (Polynomial.C c * P) := by
  refine ⟨(Polynomial.natDegree_C_mul_le _ _).trans (hP.1.trans (Nat.le_add_left _ _)), fun k => ?_⟩
  rw [Polynomial.coeff_C_mul]
  exact isDiv_mul hc (hP.2 k)

private theorem irreducible_linear_mv_poly {σ : Type} (j : σ) :
    bounded_univariate_poly_of_mv 1 (Polynomial.X - Polynomial.C (X j : MvPolynomial σ ℤ)) := by
  refine ⟨(Polynomial.natDegree_X_sub_C_le _), fun k => ?_⟩
  rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
  have hX := height_bounds_and_integral_closure.coeff_bound_variable_coefficient_bound_shift (σ := σ) j
  have h1 : bounded_height_number_field_conditions 1 (1 : MvPolynomial σ ℤ) := by
    simpa using height_bounds_and_integral_closure.height_C_polynomial_l1_norm_height (σ := σ) (g := 1) 1 (by norm_num)
  have hneg : bounded_height_number_field_conditions 1 (-(X j : MvPolynomial σ ℤ)) := (bounded_poly_closure_properties_holds σ σ 1 1 (X j) 0).2.2.2.2.1 hX
  split_ifs with h₁ h₀ h₀ <;> first | omega | simpa using h1 | simpa using hneg | simpa using height_bounds_and_integral_closure.coeff_bound_zero_coefficient_bound_shift 1

theorem cone_diophantine_approximation_holds (h_root_intro : integral_closure_bound_exists) (h_span_ideal : integrally_closed_criterion_integral_closure_bound)
    (h_extra_70 : resultant_homogeneity_and_bound_property) : cone_transcendental_construction.integral_closure_bound := by
  intro _ G hG hT E s ρ n ι α β L _ _ _ _ _ _ w θ u T _ hcard _ C
  classical
  have hT' := hT
  obtain ⟨⟨⟨h_extra_40, -⟩, -⟩, -, ⟨polynomial_evaluation_main_result, -, -, -, -, h_eval_result⟩, -, -, -⟩ := hT
  obtain ⟨log_height_upper_bound_height_bounds_and_monotonicity, h_norm_bound_4, -, -, -⟩ := C.size
  obtain ⟨hwt, hlead, -⟩ := C.ne_zero
  have hn : n + 2 ≤ s := by omega
  have hs1 : 2 * s + 1 ≤ G s := by
    have h1 := hG.2 s
    have h2 : (s + 2) ^ 2 ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have it : ∀ {i j : ℕ}, i ≤ j → G^[i] s ≤ G^[j] s := fun h => hG.lift_iterate_monotone h le_rfl
  let E' : alg_indep_data_algebraic_independence_bounding := alg_indep_data_algebraic_independence_bounding.mk L (Fin (n + 2)) (cone_generator_sequence C) C.indep
  let kronecker_delta_index : Option (Fin (n + 2)) → L := fun o => o.elim C.y (cone_generator_sequence C)
  have pair_weight_measure_pos : C.F.eval₂ (aeval (cone_generator_sequence C)).toRingHom C.y = 0 := (C.minimal C.F).mpr dvd_rfl
  have primitive_recursive_primitive_recursive_approximation_3 : bounded_dependence_with_constant (2 * s + 1) (cone_generator_sequence C) C.y :=
    height_bounds_and_integral_closure.root_height_from_monic_poly _ C.F C.monic h_norm_bound_4 pair_weight_measure_pos
  have hw0 : E'.smooth_nonvanishing_theta_structure (G s) kronecker_delta_index := by
    refine ⟨?_, ?_, ?_⟩
    · show Fintype.card (Fin (n + 2)) ≤ G s
      simp only [Fintype.card_fin]; omega
    · simp only [Fintype.card_option, Fintype.card_fin]; omega
    · rintro (_ | j)
      · exact approx_bound_monotone_degree hs1 primitive_recursive_primitive_recursive_approximation_3
      · exact approx_bound_monotone_degree (by omega) (bounded_dependence_degree_one_base_case (cone_generator_sequence C) j)
  obtain ⟨z, h_factorization_3, hz, h_deformation⟩ := h_eval_result E' (G s) (Option (Fin (n + 2))) kronecker_delta_index hw0
  let exists_bounded_degree_polynomial_satisfying_property : β × α × α → L := fun q => (C.lead : L) * weighted_product_term ρ θ u (cone_target_map T w) q
  choose height_pi_product integral_witness h_height_pi h_bound_3 using C.integral
  have h_adjoin_gen : ∀ x ∈ IntermediateField.adjoin (gen (cone_generator_sequence C)) {C.y}, x ∈ gen kronecker_delta_index := by
    intro x hx
    have hx' : x ∈ IntermediateField.adjoin ℚ (Set.range (cone_generator_sequence C) ∪ {C.y}) := by
      rw [← IntermediateField.adjoin_adjoin_left ℚ (Set.range (cone_generator_sequence C)) {C.y},
        IntermediateField.mem_restrictScalars]
      exact hx
    refine IntermediateField.adjoin_le_iff.mpr ?_ hx'
    rintro _ (⟨j, rfl⟩ | h1)
    · exact IntermediateField.subset_adjoin _ _ ⟨some j, rfl⟩
    · rw [Set.mem_singleton_iff.mp h1]
      exact IntermediateField.subset_adjoin _ _ ⟨none, rfl⟩
  have h_root_in_gen : ∀ q, exists_bounded_degree_polynomial_satisfying_property q ∈ gen kronecker_delta_index := by
    intro q
    apply h_adjoin_gen
    have hl := C.integral_operator.2
    exact mul_mem (natCast_mem _ _) (mul_mem (mul_mem (mul_mem (hl _) (hl _)) (pow_mem (hl _) _)) (hl _))
  have h_cone_gen_in_adjoin : ∀ j, cone_generator_sequence C j ∈ adjoin_range_bounded_integral_presentation kronecker_delta_index := fun j => Algebra.subset_adjoin ⟨some j, rfl⟩
  have hyR : C.y ∈ adjoin_range_bounded_integral_presentation kronecker_delta_index := Algebra.subset_adjoin ⟨none, rfl⟩
  have monic_poly_prop : ∀ (W : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) (x : L), W.Monic →
      W.eval₂ (aeval (cone_generator_sequence C)).toRingHom x = 0 → IsIntegral (adjoin_range_bounded_integral_presentation kronecker_delta_index) x := by
    intro W x h_int_structure hWx
    let φ : MvPolynomial (Fin (n + 2)) ℤ →+* adjoin_range_bounded_integral_presentation kronecker_delta_index :=
      (aeval fun j => (⟨cone_generator_sequence C j, h_cone_gen_in_adjoin j⟩ : adjoin_range_bounded_integral_presentation kronecker_delta_index)).toRingHom
    have hφ : (algebraMap (adjoin_range_bounded_integral_presentation kronecker_delta_index) L).comp φ = (aeval (cone_generator_sequence C)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [φ]
      · intro i; simp [φ]
    refine ⟨W.map φ, h_int_structure.map φ, ?_⟩
    rw [Polynomial.eval₂_map, hφ]
    exact hWx
  let κ := (β × α × α) ⊕ Fin (G (G s))
  let x : κ → L := Sum.elim exists_bounded_degree_polynomial_satisfying_property z
  have hκ : Fintype.card κ ≤ G^[3] s := by
    simp only [κ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have ha : card α ≤ G^[0] s := by simp only [Function.iterate_zero, id]; omega
    have hb : card β ≤ G^[0] s := by simp only [Function.iterate_zero, id]; omega
    have h1 : card β * card α ≤ G^[1] s := hG.valuation_mul_mono hb ha
    have h2 : card β * card α * card α ≤ G^[2] s := hG.valuation_mul_mono h1 (hG.up ha (by norm_num))
    exact hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (by rw [← mul_assoc]; exact h2) le_rfl
  have h13 : G s ≤ G^[3] s := it (i := 1) (by norm_num)
  have h23 : G (G s) ≤ G^[3] s := it (i := 2) (by norm_num)
  have hx : ∀ l, x l ∈ gen (fun o : Option E'.τ => o.elim C.y E'.y) ∧
      IsIntegral (adjoin_range_bounded_integral_presentation fun o : Option E'.τ => o.elim C.y E'.y) (x l) ∧ bounded_dependence_with_constant (G^[3] s) E'.y (x l) := by
    rintro (q | i)
    · exact ⟨h_root_in_gen q, monic_poly_prop _ _ (integral_witness q) (h_bound_3 q), approx_bound_monotone_degree ((by omega : 2 * s + 1 ≤ G s).trans h13)
        (height_bounds_and_integral_closure.root_height_from_monic_poly _ _ (integral_witness q) (h_height_pi q) (h_bound_3 q))⟩
    · exact ⟨(hz i).1, (hz i).2, approx_bound_monotone_degree h23 (h_factorization_3.2.2 i)⟩
  obtain ⟨N, P, W, valuation_bound_submodule, h_factorial_bound, discr_nonzero, h_meromorphic_entries⟩ := h_root_intro G hG hT' E' (G^[3] s) C.F C.y κ x
    (by show Fintype.card (Fin (n + 2)) ≤ _; rw [Fintype.card_fin]; exact hn.trans (hG.iterate_G_ge_b 3 s)) hκ
    C.monic (poly_mv_height_mono (hG.iterate_G_ge_b 3 s) h_norm_bound_4) C.minimal hx
  have iterate_add_2 : G^[40] (G^[3] s) = G^[43] s := (Function.iterate_add_apply G 40 3 s).symm
  rw [iterate_add_2] at h_factorial_bound h_meromorphic_entries
  have hP1 : ∀ l, (P l).eval₂ (aeval (cone_generator_sequence C)).toRingHom C.y = (N : L) *
      aeval (cone_generator_sequence C) (C.F.resultant (Polynomial.derivative C.F) C.F.natDegree (C.F.natDegree - 1)) * x l :=
    fun l => (h_meromorphic_entries l).2.2.2.1
  have implies_sum_bounds : ∀ l, (W l).eval₂ (aeval (cone_generator_sequence C)).toRingHom ((N : L) * x l) = 0 := fun l => (h_meromorphic_entries l).2.2.2.2
  obtain ⟨h_is_unit_diff, hdb⟩ := h_extra_70 (Fin (n + 2)) s C.wt C.F C.monic h_norm_bound_4 C.homogeneous
  set field_sum_sq_bound := C.F.resultant (Polynomial.derivative C.F) C.F.natDegree (C.F.natDegree - 1) with abbrev_poly_def
  let D : MvPolynomial (Fin (n + 2)) ℤ := MvPolynomial.C (N : ℤ) * field_sum_sq_bound
  have hD0 : D ≠ 0 := mul_ne_zero (by rw [Ne, MvPolynomial.C_eq_zero]; exact_mod_cast valuation_bound_submodule.ne') discr_nonzero
  have h_is_homogeneous_2 : D.IsHomogeneous D.totalDegree := by
    have hh : D.IsHomogeneous (0 + C.F.natDegree * (C.F.natDegree - 1) * C.wt) :=
      (isHomogeneous_C _ _).mul h_is_unit_diff
    rw [zero_add] at hh
    rw [hh.totalDegree hD0]
    exact hh
  have moller_character_formula : C.F.natDegree ≠ 0 := by
    intro h0
    rw [Polynomial.eq_one_of_monic_natDegree_zero C.monic h0] at pair_weight_measure_pos
    simp at pair_weight_measure_pos
  have h_c_in_span : Polynomial.C D ∈ Ideal.span {C.F, Polynomial.derivative C.F} := by
    obtain ⟨p, q, -, -, hpq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant C.F (Polynomial.derivative C.F)
      le_rfl (Polynomial.natDegree_derivative_le C.F) (Or.inl moller_character_formula)
    have hmem : Polynomial.C field_sum_sq_bound ∈ Ideal.span {C.F, Polynomial.derivative C.F} := by
      rw [abbrev_poly_def, ← hpq]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
    show Polynomial.C (MvPolynomial.C (N : ℤ) * field_sum_sq_bound) ∈ _
    rw [Polynomial.C_mul]
    exact Ideal.mul_mem_left _ _ hmem
  have h_a_le_d : aeval (cone_generator_sequence C) D = (N : L) * aeval (cone_generator_sequence C) field_sum_sq_bound := by simp [D]
  have h_d_nonempty : aeval (cone_generator_sequence C) D ≠ 0 := alg_indep_nonvanishing_integral_closure_bound C.indep hD0
  let fin_succ_embedding : Fin (n + 2) ⊕ Option κ → Polynomial (MvPolynomial (Fin (n + 2)) ℤ) :=
    Sum.elim (fun j => Polynomial.C (D * X j))
      (fun o => o.elim (Polynomial.C D * Polynomial.X)
        (Sum.elim (fun q => P (Sum.inl q)) (fun i => Polynomial.C (MvPolynomial.C (N : ℤ)) * P (Sum.inr i))))
  let f_def : Fin (n + 2) ⊕ Option κ → Polynomial (MvPolynomial (Fin (n + 2)) ℤ) :=
    Sum.elim (fun j => Polynomial.X - Polynomial.C (X j)) (fun o => o.elim C.F (Sum.elim height_pi_product (fun i => W (Sum.inr i))))
  let f_sum_def : Fin (n + 2) ⊕ Option κ → L :=
    Sum.elim (cone_generator_sequence C) (fun o => o.elim C.y (Sum.elim exists_bounded_degree_polynomial_satisfying_property (fun i => (N : L) * z i)))
  have coeff_eval_eq : ∀ k, ring_hom_from_pq C (fin_succ_embedding k) = aeval (cone_generator_sequence C) D * f_sum_def k := by
    rintro (j | _ | q | i)
    · simp [ring_hom_from_pq, fin_succ_embedding, f_sum_def]
    · simp [ring_hom_from_pq, fin_succ_embedding, f_sum_def]
    · change (P (Sum.inl q)).eval₂ (aeval (cone_generator_sequence C)).toRingHom C.y = aeval (cone_generator_sequence C) D * exists_bounded_degree_polynomial_satisfying_property q
      rw [hP1, h_a_le_d]
      rfl
    · change (Polynomial.C (MvPolynomial.C (N : ℤ)) * P (Sum.inr i)).eval₂ (aeval (cone_generator_sequence C)).toRingHom C.y =
        aeval (cone_generator_sequence C) D * ((N : L) * z i)
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, hP1, h_a_le_d]
      have hc : (aeval (cone_generator_sequence C)).toRingHom (MvPolynomial.C (N : ℤ)) = (N : L) := by simp
      rw [hc]
      change (N : L) * ((N : L) * aeval (cone_generator_sequence C) field_sum_sq_bound * z i) = (N : L) * aeval (cone_generator_sequence C) field_sum_sq_bound * ((N : L) * z i)
      ring
  have hquot : ∀ k, ring_hom_from_pq C (fin_succ_embedding k) / aeval (cone_generator_sequence C) D = f_sum_def k := fun k => by
    rw [coeff_eval_eq, mul_div_cancel_left₀ _ h_d_nonempty]
  have homogeneous_poly_norm_bound_variety_ideal_tools : ∀ {g : ℕ}, g ≤ G^[45] s → g ≤ G^[2000] s := fun h => h.trans (it (by norm_num))
  have h_sc_reaches : bounded_height_number_field_conditions (G^[43] s) (MvPolynomial.C (N : ℤ) : MvPolynomial (Fin (n + 2)) ℤ) :=
    mv_poly_height_constant _ (by rw [Int.natAbs_natCast]; exact h_factorial_bound.trans Nat.lt_two_pow_self.le)
  have z_sub_x_ne_zero : 8 * s ^ 2 ≤ G^[43] s := by
    have h1 : 8 ≤ G^[2] s := le_trans (by norm_num) (hG.thousand_le_double_iterate s)
    have h2 : s ^ 2 ≤ G^[2] s := by
      rw [sq]; exact hG.up (hG.valuation_mul_mono (i := 0) le_rfl le_rfl) (by norm_num)
    exact hG.up (hG.valuation_mul_mono h1 h2) (by norm_num)
  have h_param_power_bound : bounded_height_number_field_conditions (G^[44] s) D :=
    mv_poly_height_mono (hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings le_rfl z_sub_x_ne_zero) (isDiv_mul h_sc_reaches (mv_poly_height_mono le_rfl hdb))
  have h_iterate_ge_one : 1 ≤ G^[44] s := le_trans (by norm_num) (hG.up (hG.thousand_le_double_iterate s) (by norm_num))
  have hgb : ∀ k, bounded_univariate_poly_of_mv (G^[45] s) (fin_succ_embedding k) ∧ bounded_univariate_poly_of_mv (G^[45] s) (f_def k) := by
    have h_derived_series_le : G^[44] s ≤ G^[45] s := it (by norm_num)
    have h_t_pow : G^[43] s ≤ G^[45] s := it (by norm_num)
    rintro (j | _ | q | i)
    · refine ⟨height_bound_constant_mv_poly (mv_poly_height_mono (hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings le_rfl h_iterate_ge_one) (isDiv_mul h_param_power_bound (height_bounds_and_integral_closure.coeff_bound_variable_coefficient_bound_shift j))),
        poly_mv_height_mono (h_iterate_ge_one.trans h_derived_series_le) (irreducible_linear_mv_poly j)⟩
    · exact ⟨poly_mv_height_mono h_derived_series_le (mul_X_degree_bound h_param_power_bound h_iterate_ge_one),
        poly_mv_height_mono ((hG.iterate_G_ge_b 45 s)) h_norm_bound_4⟩
    · exact ⟨poly_mv_height_mono h_t_pow (h_meromorphic_entries _).1, poly_mv_height_mono (hG.iterate_G_ge_b 45 s) (h_height_pi q)⟩
    · exact ⟨poly_mv_height_mono ((hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (i := 43) (b := s) le_rfl le_rfl).trans h_derived_series_le) (degree_bound_mul_constant h_sc_reaches (h_meromorphic_entries _).1),
        poly_mv_height_mono h_t_pow (h_meromorphic_entries _).2.1⟩
  let e := Fintype.equivFin (Fin (n + 2) ⊕ Option κ)
  let v' : Fin (Fintype.card (Fin (n + 2) ⊕ Option κ)) → L := fun k => f_sum_def (e.symm k)
  have h_card_bound_23 : Fintype.card (Fin (n + 2) ⊕ Option κ) ≤ G^[5] s := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_option]
    have h1 : n + 2 ≤ G^[4] s := hn.trans (hG.iterate_G_ge_b 4 s)
    have h2 : Fintype.card κ + 1 ≤ G^[4] s := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings hκ (le_trans (by omega) (hG.iterate_G_ge_b 3 s))
    exact hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings h1 h2
  have h_det_eq : ∀ i, bounded_dependence_with_constant (G^[45] s) E'.y ((N : L) * z i) := by
    intro i
    have bounded_dependence_3 : bounded_dependence_with_constant (G^[43] s) E'.y (z i) := approx_bound_monotone_degree (h23.trans (it (by norm_num))) (h_factorization_3.2.2 i)
    have hc := (h_extra_40 E' (G^[43] s) _ _ bounded_dependence_3 bounded_dependence_3).2.2.2.2.2 (N : ℤ)
      (by rw [Int.natAbs_natCast]; exact h_factorial_bound.trans Nat.lt_two_pow_self.le)
    have h_eval_divisibility := approx_bound_monotone_degree (hG.B_lt_C _).le bounded_dependence_3
    have hm := (h_extra_40 E' (G (G^[43] s)) _ _ hc h_eval_divisibility).2.1
    rw [Int.cast_natCast] at hm
    refine approx_bound_monotone_degree ?_ hm
    rw [← Function.iterate_succ_apply' G 43 s, ← Function.iterate_succ_apply' G 44 s]
  have bounded_submodule_family : E'.smooth_nonvanishing_theta_structure (G^[45] s) v' := by
    refine ⟨?_, ?_, ?_⟩
    · show Fintype.card (Fin (n + 2)) ≤ _
      rw [Fintype.card_fin]; exact hn.trans (hG.iterate_G_ge_b 45 s)
    · rw [Fintype.card_fin]; exact h_card_bound_23.trans (it (by norm_num))
    · intro k
      show bounded_dependence_with_constant _ (cone_generator_sequence C) (f_sum_def (e.symm k))
      generalize e.symm k = m
      have h2s : 2 * s + 1 ≤ G^[45] s := hs1.trans (it (i := 1) (by norm_num))
      rcases m with j | _ | q | i
      · exact approx_bound_monotone_degree (by omega) (bounded_dependence_degree_one_base_case (cone_generator_sequence C) j)
      · exact approx_bound_monotone_degree h2s primitive_recursive_primitive_recursive_approximation_3
      · exact approx_bound_monotone_degree h2s (height_bounds_and_integral_closure.root_height_from_monic_poly _ _ (integral_witness q) (h_height_pi q) (h_bound_3 q))
      · exact h_det_eq i
  obtain ⟨f, hf, hgen⟩ := polynomial_evaluation_main_result E' (G^[45] s) _ v' bounded_submodule_family
  let rel : ℕ → MvPolynomial (Fin (Fintype.card (Fin (n + 2) ⊕ Option κ))) ℤ := fun i =>
    if h : i < G (G^[45] s) then f ⟨i, h⟩ else 0
  have h_iterate_bound_13 : G (G^[45] s) ≤ G^[2000] s := (hG.iterate_bound_apply_g le_rfl).trans (it (by norm_num))
  have h_sum_elim_eq : (fun k => ring_hom_from_pq C (fin_succ_embedding (e.symm k)) / aeval (cone_generator_sequence C) D) = v' := funext fun k => hquot _
  have delta_in_adjoin_range : ∀ l, kronecker_delta_index l ∈ adjoin_range_bounded_integral_presentation v' := by
    rintro (_ | j)
    · exact Algebra.subset_adjoin ⟨e (Sum.inr none), by simp [v', f_sum_def, kronecker_delta_index]⟩
    · exact Algebra.subset_adjoin ⟨e (Sum.inl j), by simp [v', f_sum_def, kronecker_delta_index]⟩
  have h_gen_integral : ∀ k, v' k ∈ gen kronecker_delta_index ∧ IsIntegral (adjoin_range_bounded_integral_presentation kronecker_delta_index) (v' k) := by
    intro k
    show f_sum_def (e.symm k) ∈ gen kronecker_delta_index ∧ IsIntegral (adjoin_range_bounded_integral_presentation kronecker_delta_index) (f_sum_def (e.symm k))
    generalize e.symm k = m
    rcases m with j | _ | q | i
    · exact ⟨IntermediateField.subset_adjoin _ _ ⟨some j, rfl⟩,
        isIntegral_algebraMap (x := (⟨cone_generator_sequence C j, h_cone_gen_in_adjoin j⟩ : adjoin_range_bounded_integral_presentation kronecker_delta_index))⟩
    · exact ⟨IntermediateField.subset_adjoin _ _ ⟨none, rfl⟩, isIntegral_algebraMap (x := (⟨C.y, hyR⟩ : adjoin_range_bounded_integral_presentation kronecker_delta_index))⟩
    · exact ⟨h_root_in_gen q, monic_poly_prop _ _ (integral_witness q) (h_bound_3 q)⟩
    · refine ⟨mul_mem (natCast_mem _ N) (hz i).1, ?_⟩
      have h := (isIntegral_algebraMap (R := adjoin_range_bounded_integral_presentation kronecker_delta_index) (A := L) (x := (N : adjoin_range_bounded_integral_presentation kronecker_delta_index))).mul (hz i).2
      simpa [f_sum_def] using h
  have hclosed : ∀ y ∈ gen kronecker_delta_index, IsIntegral (adjoin_range_bounded_integral_presentation kronecker_delta_index) y → y ∈ adjoin_range_bounded_integral_presentation v' := by
    intro y hy hi
    have hle : adjoin_range_bounded_integral_presentation kronecker_delta_index ≤ adjoin_range_bounded_integral_presentation v' := Algebra.adjoin_le (Set.range_subset_iff.mpr delta_in_adjoin_range)
    have hN' : (N : L) ≠ 0 := by exact_mod_cast valuation_bound_submodule.ne'
    have evaluation_degree_bound_weighted_homogeneity_evaluation_integral : ∀ i, z i ∈ adjoin_range_bounded_integral_presentation v' := by
      intro i
      have h1 : (N : L) * z i ∈ adjoin_range_bounded_integral_presentation v' :=
        Algebra.subset_adjoin ⟨e (Sum.inr (some (Sum.inr i))), by simp [v', f_sum_def]⟩
      have h2 : z i = ((N : ℚ)⁻¹ : ℚ) • ((N : L) * z i) := by
        rw [Rat.smul_def]; push_cast; field_simp
      rw [h2]
      exact Subalgebra.smul_mem _ h1 _
    have hmem := h_deformation y hy hi
    clear hy hi
    induction hmem using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨i, rfl⟩ := ha
      exact evaluation_degree_bound_weighted_homogeneity_evaluation_integral i
    | zero => exact zero_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | smul r a _ ha =>
      rw [Algebra.smul_def]
      exact mul_mem (hle r.2) ha
  refine ⟨D, Fintype.card (Fin (n + 2) ⊕ Option κ), fun k => fin_succ_embedding (e.symm k), fun k => f_def (e.symm k),
    fun j => e (Sum.inl j), fun q => e (Sum.inr (some (Sum.inl q))), rel,
    ⟨mv_poly_height_mono (hG.up le_rfl (by norm_num : 44 ≤ 2000)) h_param_power_bound, homogeneous_poly_norm_bound_variety_ideal_tools (h_card_bound_23.trans (it (by norm_num))),
      fun k => ⟨poly_mv_height_mono (homogeneous_poly_norm_bound_variety_ideal_tools le_rfl) (hgb _).1, poly_mv_height_mono (homogeneous_poly_norm_bound_variety_ideal_tools le_rfl) (hgb _).2⟩,
      fun i => ?_, fun i hi => ?_⟩, hD0, h_is_homogeneous_2, h_c_in_span, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    by_cases h : i < G (G^[45] s)
    · simp only [rel, dif_pos h]
      exact mv_poly_height_mono h_iterate_bound_13 (hf _).2
    · simp only [rel, dif_neg h]
      exact height_bounds_and_integral_closure.coeff_bound_zero_coefficient_bound_shift _
  · simp only [rel, dif_neg (by omega : ¬ i < G (G^[45] s))]
  ·
    intro k
    show (f_def (e.symm k)).Monic
    generalize e.symm k = m
    rcases m with j | _ | q | i
    · exact Polynomial.monic_X_sub_C _
    · exact C.monic
    · exact integral_witness q
    · exact (h_meromorphic_entries _).2.2.1
  · intro j
    simp only [Equiv.symm_apply_apply]
    exact coeff_eval_eq (Sum.inl j)
  · intro q
    simp only [Equiv.symm_apply_apply]
    exact coeff_eval_eq (Sum.inr (some (Sum.inl q)))
  ·
    intro k
    show (f_def (e.symm k)).eval₂ (aeval (cone_generator_sequence C)).toRingHom (ring_hom_from_pq C (fin_succ_embedding (e.symm k)) / aeval (cone_generator_sequence C) D) = 0
    rw [hquot]
    generalize e.symm k = m
    rcases m with j | _ | q | i
    · change (Polynomial.X - Polynomial.C (MvPolynomial.X j) : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)).eval₂ (aeval (cone_generator_sequence C)).toRingHom (cone_generator_sequence C j) = 0
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
      simp
    · exact pair_weight_measure_pos
    · exact h_bound_3 q
    · exact implies_sum_bounds (Sum.inr i)
  · rw [h_sum_elim_eq, kernel_eq_span_of_generating_set v' f (fun j => (hf j).1) hgen]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact Ideal.subset_span ⟨j.1, by simp only [rel, dif_pos j.2]⟩
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      by_cases h : i < G (G^[45] s)
      · simp only [rel, dif_pos h]
        exact Ideal.subset_span ⟨_, rfl⟩
      · simp only [rel, dif_neg h, map_zero]
        exact zero_mem _
  · rw [h_sum_elim_eq]
    exact h_span_ideal L (Option (Fin (n + 2))) _ kronecker_delta_index v' delta_in_adjoin_range h_gen_integral hclosed

end bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.cone_transcendental_construction.integral_closure_bound
