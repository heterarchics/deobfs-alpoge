import Proofs.interp_poly_option_map

namespace matrix_quadratic_forms_2.field_jacobian_criterion_main

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry Matrix galois_stabilizer_spec NumberField Height Module shimura_data_matrix_quadratic_forms height_approximation_main bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main
open scoped Polynomial AlgebraicGeometry

open interp_poly_house_bounds in
theorem generic_point_implies_leading_coefficient_divisibility : generic_point_condition_nash_blowing_up_tower → leading_coefficient_divisibility := by
  intro hC L _ ι _ G δ t H v ht hH ratio_le_sum_cross
  classical
  let w : ι → (Fin δ → Option (Option (Fin G))) → 𝓞 L := fun i m => ⟨v i m, ((ratio_le_sum_cross i).2 m).1⟩
  have hw : ∀ i m, house (algebraMap (𝓞 L) L (w i m)) ≤ Real.exp H := fun i m => ((ratio_le_sum_cross i).2 m).2
  have hinj : Function.Injective (MvPolynomial.map (σ := Fin G) (ring_of_integers_to_number_field_map L)) :=
    MvPolynomial.map_injective _ ring_of_integers_map_injective
  have hrel : ∀ i, constraint_vector (v i) = (eval_2 (w i)).map (MvPolynomial.map (ring_of_integers_to_number_field_map L)) := by
    intro i
    rw [alg_hom_congruence, interp_poly_eq_coe]
    rfl
  set P : ι → (MvPolynomial (Fin G) (𝓞 L))[X] := fun i => eval_2 (w i)
  have h_divides_2 : ∀ i, 1 ≤ (P i).natDegree := by
    intro i
    have := (ratio_le_sum_cross i).1.1
    rwa [hrel i, Polynomial.natDegree_map_eq_of_injective hinj] at this
  have h_deg_le_delta_2 : ∀ i, (P i).natDegree ≤ δ := fun i => eval_poly_result_degree _
  have hP0 : ∀ i, P i ≠ 0 := fun i => Polynomial.ne_zero_of_natDegree_gt (h_divides_2 i)
  set l : ι → MvPolynomial (Fin G) (𝓞 L) := fun i => (P i).leadingCoeff
  set Φ : ι → (MvPolynomial (Fin G) (𝓞 L))[X] := fun i => (P i).integralNormalization
  set r : ι → MvPolynomial (Fin G) (𝓞 L) :=
    fun i => (Φ i).resultant (Polynomial.derivative (Φ i))
  have h_last_bound_2 : ∀ i, l i ≠ 0 := fun i => Polynomial.leadingCoeff_ne_zero.mpr (hP0 i)
  have hr0 : ∀ i, r i ≠ 0 := fun i =>
    resultant_nonzero_for_separable _ (by rw [← hrel i]; exact (ratio_le_sum_cross i).1)
  have h_nat_degree_le : ∀ i, (Φ i).natDegree = (P i).natDegree :=
    fun i => Polynomial.natDegree_integralNormalization
  have deriv_degree_bound : ∀ i, (Polynomial.derivative (Φ i)).natDegree ≤ δ :=
    fun i => (Polynomial.natDegree_derivative_le _).trans (by rw [h_nat_degree_le]; have := h_deg_le_delta_2 i; omega)
  set D : ℕ := Fintype.card ι * (δ + 2 * δ * (δ + δ * δ)) with hD
  set Q := ∏ i, l i * r i with q_zero_eq
  have h_log_height_nonneg_2 : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero (h_last_bound_2 i) (hr0 i)
  have coeff_total_degree_bound : ∀ i k, ((Φ i).coeff k).totalDegree ≤ δ + δ * δ := fun i k =>
    total_degree_integral_normalization_bound _ (fun k => interp_poly_coeff_total_degree_le _ k) (h_deg_le_delta_2 i) k
  have transc_rank_props : Q.totalDegree ≤ D := by
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc ∑ i, (l i * r i).totalDegree ≤ ∑ _i : ι, (δ + 2 * δ * (δ + δ * δ)) := by
          refine Finset.sum_le_sum fun i _ =>
            (MvPolynomial.totalDegree_mul _ _).trans (add_le_add ?_ ?_)
          · exact interp_poly_coeff_total_degree_le _ _
          · refine (resultant_total_degree_bound _ _ _ _ (δ + δ * δ) (coeff_total_degree_bound i)
              (derivative_coeff_total_degree_bound_gaussian_theta_transformations _ _ (coeff_total_degree_bound i))).trans ?_
            have h1 := deriv_degree_bound i
            have h2 : (Φ i).natDegree ≤ δ := by rw [h_nat_degree_le]; exact h_deg_le_delta_2 i
            have : (Φ i).natDegree + (Polynomial.derivative (Φ i)).natDegree ≤ 2 * δ := by omega
            calc _ ≤ 2 * δ * (δ + δ * δ) := Nat.mul_le_mul_right _ this
              _ = _ := rfl
      _ = D := by simp [hD]
  obtain ⟨u₀, h_u0_le_u, q_rewrite⟩ := bounded_point_existence Q h_log_height_nonneg_2 D transc_rank_props
  have card_le_t : Fintype.card ι ≤ t := by omega
  have h_delta_le_t_3 : δ ≤ t := by omega
  have g_le_t : G ≤ t := by omega
  have h_intro_46 : finrank ℚ L ≤ t := by omega
  set M : ℝ := (t : ℝ) + 2 with hM
  have h_mult_jacobian : (D : ℝ) ≤ M ^ 5 := by
    have : D ≤ t * (t + 2 * t * (t + t * t)) := by
      rw [hD]
      exact Nat.mul_le_mul card_le_t (by gcongr)
    calc (D : ℝ) ≤ ((t * (t + 2 * t * (t + t * t)) : ℕ) : ℝ) := by exact_mod_cast this
      _ ≤ M ^ 5 := by
        have : 0 ≤ M ^ 5 - ((t * (t + 2 * t * (t + t * t)) : ℕ) : ℝ) := by
          rw [hM]; push_cast; ring_nf; positivity
        linarith
  have hN1 : (1 : ℝ) ≤ M ^ 5 :=
    one_le_pow₀ (by rw [hM]; linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)])
  have hu : ∀ j, |(u₀ j : ℝ)| ≤ M ^ 5 := by
    intro j
    rw [abs_of_nonneg (by exact_mod_cast (h_u0_le_u j).1)]
    exact (show ((u₀ j : ℤ) : ℝ) ≤ D by exact_mod_cast (h_u0_le_u j).2).trans h_mult_jacobian
  set B₀ : ℝ := ((G : ℝ) + 2) ^ δ * Real.exp H * (M ^ 5) ^ δ
  have h_b_ge_one : 1 ≤ B₀ :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith))
      (Real.one_le_exp hH)) (one_le_pow₀ hN1)
  set E : ℝ := ((δ : ℝ) + 1) * B₀ ^ δ
  have fourier_parity : 1 ≤ E := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ h_b_ge_one)
  set H' : ℝ := M ^ 6 * (1 + H) with h_apply_14
  have hbound : ((2 * δ).factorial : ℝ) * E ^ (2 * δ) ≤ Real.exp H' :=
    exp_sum_inequality t δ G h_delta_le_t_3 g_le_t H (M ^ 5) hH hN1 le_rfl
  have h_degree_bound_18 : ∀ i k, house (eval_mv_poly_at_integer_point L u₀ ((P i).coeff k)) ≤ B₀ := fun i k =>
    house_bound_eval_coeff u₀ (w i) H (M ^ 5) hN1 hu (hw i) k
  have h_house_bound : ∀ i k, house (eval_mv_poly_at_integer_point L u₀ ((Φ i).coeff k)) ≤ B₀ ^ δ := fun i k =>
    house_bound_integral_normalization_coeff u₀ _ B₀ h_b_ge_one (h_degree_bound_18 i) (h_divides_2 i) (h_deg_le_delta_2 i) k
  have hl : ∀ i, house (eval_mv_poly_at_integer_point L u₀ (l i)) ≤ Real.exp H' := by
    intro i
    have hδ1 : 1 ≤ δ := (h_divides_2 i).trans (h_deg_le_delta_2 i)
    calc house (eval_mv_poly_at_integer_point L u₀ (l i)) ≤ B₀ := h_degree_bound_18 i _
      _ ≤ B₀ ^ δ := le_self_pow₀ h_b_ge_one (by omega)
      _ ≤ E := le_mul_of_one_le_left (by positivity) (by linarith)
      _ ≤ E ^ (2 * δ) := le_self_pow₀ fourier_parity (by omega)
      _ ≤ ((2 * δ).factorial : ℝ) * E ^ (2 * δ) :=
        le_mul_of_one_le_left (by positivity)
          (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _))
      _ ≤ _ := hbound
  have hr : ∀ i, house (eval_mv_poly_at_integer_point L u₀ (r i)) ≤ Real.exp H' := by
    intro i
    have h_nat_degree_le_2 : (Φ i).natDegree ≤ δ := by rw [h_nat_degree_le]; exact h_deg_le_delta_2 i
    have e : eval_mv_poly_at_integer_point L u₀ (r i) = ((Φ i).map (eval_mv_poly_at_integer_point L u₀)).resultant
        ((Polynomial.derivative (Φ i)).map (eval_mv_poly_at_integer_point L u₀)) (Φ i).natDegree
        (Polynomial.derivative (Φ i)).natDegree := by
      rw [Polynomial.resultant_map_map]
    rw [e]
    refine (house_resultant_bound _ _ _ _ E (by linarith) (fun k => ?_) (fun k => ?_)).trans ?_
    · rw [Polynomial.coeff_map]
      exact (h_house_bound i k).trans (le_mul_of_one_le_left (by positivity) (by linarith))
    · rw [Polynomial.coeff_map]
      refine (house_bound_derivative_coeff u₀ _ _ (by positivity) (h_house_bound i) h_nat_degree_le_2 k).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · refine le_trans ?_ hbound
      have hs : (Φ i).natDegree + (Polynomial.derivative (Φ i)).natDegree ≤ 2 * δ := by
        have := deriv_degree_bound i; omega
      exact mul_le_mul (by exact_mod_cast Nat.factorial_le hs) (pow_le_pow_right₀ fourier_parity hs)
        (by positivity) (by positivity)
  let y : ι ⊕ ι → L := Sum.elim (fun i => eval_mv_poly_at_integer_point L u₀ (l i)) (fun i => eval_mv_poly_at_integer_point L u₀ (r i))
  have hy : ∀ k, IsIntegral ℤ (y k) ∧ house (y k) ≤ Real.exp H' := by
    rintro (i | i)
    · exact ⟨RingOfIntegers.isIntegral_coe _, hl i⟩
    · exact ⟨RingOfIntegers.isIntegral_coe _, hr i⟩
  have height_pos_x : 0 ≤ H' := by positivity
  obtain ⟨n, quadratic_form_real_part_nonnegativity, log_height_bound_15, term_wsfdtk⟩ := (hC L (ι ⊕ ι) y).2 H' height_pos_x hy
  have kernel_nonzero : ∀ i, eval_mv_poly_at_integer_point L u₀ (l i) ≠ 0 ∧ eval_mv_poly_at_integer_point L u₀ (r i) ≠ 0 := by
    intro i
    have h := Finset.prod_ne_zero_iff.mp (by rwa [q_zero_eq, map_prod] at q_rewrite) i (Finset.mem_univ _)
    rw [map_mul] at h
    have h_injective_12 := IsFractionRing.injective (𝓞 L) L
    exact ⟨(map_ne_zero_iff _ h_injective_12).mpr (left_ne_zero_of_mul h),
      (map_ne_zero_iff _ h_injective_12).mpr (right_ne_zero_of_mul h)⟩
  refine ⟨u₀, n, quadratic_form_real_part_nonnegativity, ?_, fun i => ?_⟩
  · refine log_height_bound_15.trans ?_
    rw [Fintype.card_sum]
    have h1 : ((Fintype.card ι + Fintype.card ι : ℕ) : ℝ) ≤ 2 * t := by
      exact_mod_cast (by omega : Fintype.card ι + Fintype.card ι ≤ 2 * t)
    have h2 : (finrank ℚ L : ℝ) ≤ t := by exact_mod_cast h_intro_46
    have h3 : 2 * (t : ℝ) * t ≤ M ^ 3 := by
      have : 0 ≤ M ^ 3 - 2 * (t : ℝ) * t := by rw [hM]; ring_nf; positivity
      linarith
    calc ((Fintype.card ι + Fintype.card ι : ℕ) : ℝ) * (finrank ℚ L * H')
        ≤ (2 * t) * (t * H') := by gcongr
      _ = (2 * t * t) * M ^ 6 * (1 + H) := by rw [h_apply_14]; ring
      _ ≤ M ^ 3 * M ^ 6 * (1 + H) := by gcongr
      _ = (t + 2) ^ 9 * (1 + H) := by rw [hM]; ring
  · rw [hrel i, Polynomial.leadingCoeff_map_of_injective hinj,
      Polynomial.integralNormalization_map _ _ ((map_ne_zero_iff _ hinj).mpr (h_last_bound_2 i))]
    obtain ⟨p, q, -, -, e⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant (Φ i)
      (Polynomial.derivative (Φ i)) le_rfl le_rfl (Or.inl (by rw [h_nat_degree_le]; have := h_divides_2 i; omega))
    refine ⟨(Polynomial.monic_integralNormalization (hP0 i)).map _, ?_,
      ⟨map_mv_poly_preserves_property _, fun k => by rw [Polynomial.coeff_map]; exact map_mv_poly_preserves_property _⟩, ?_,
      ⟨p.map (MvPolynomial.map (ring_of_integers_to_number_field_map L)), q.map (MvPolynomial.map (ring_of_integers_to_number_field_map L)),
        MvPolynomial.map (ring_of_integers_to_number_field_map L) (r i), fun k => ⟨?_, ?_⟩, ?_, ?_⟩⟩
    · exact Polynomial.natDegree_map_le.trans
        (by rw [Polynomial.natDegree_integralNormalization]; exact h_deg_le_delta_2 i)
    · rw [eval_commutes_with_map_interp_poly_house_bounds]
      exact term_wsfdtk (Sum.inl i) (kernel_nonzero i).1
    · rw [Polynomial.coeff_map]; exact map_mv_poly_preserves_property _
    · rw [Polynomial.coeff_map]; exact map_mv_poly_preserves_property _
    · have := congrArg (Polynomial.map (MvPolynomial.map (ring_of_integers_to_number_field_map L))) e
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C] at this
      rw [Polynomial.derivative_map, ← this]
      ring
    · rw [eval_commutes_with_map_interp_poly_house_bounds]
      exact term_wsfdtk (Sum.inr i) (kernel_nonzero i).2

end matrix_quadratic_forms_2.field_jacobian_criterion_main
