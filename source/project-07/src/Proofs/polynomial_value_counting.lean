module
public import Proofs.bivariate_poly_density

@[expose] public section

noncomputable section

namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main

open scoped Polynomial

namespace cardinality_bounds_polynomial_values

theorem aeval_eval_commutes_cardinality_bounds_polynomial_values (f : lie_adjoint_and_bilinear_forms) (p q : ℚ[X]) (t : ℚ) :
    (MvPolynomial.aeval ![p, q] f).eval t = ev f (p.eval t, q.eval t) := by
  change _ = MvPolynomial.eval ![p.eval t, q.eval t] f
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => fin_cases i <;> simp [hf]

theorem aeval_comp_commutes (f : lie_adjoint_and_bilinear_forms) (p q s : ℚ[X]) :
    MvPolynomial.aeval ![p.comp s, q.comp s] f = (MvPolynomial.aeval ![p, q] f).comp s := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg, Polynomial.add_comp]
  | mul_X f i hf => fin_cases i <;> simp [hf, Polynomial.mul_comp]

theorem val_zero_implies_factor_zero {H : lie_adjoint_and_bilinear_forms} (hH : H ≠ 0) {z : ℤ × ℤ} (h : val H z = 0) :
    ∃ G ∈ UniqueFactorizationMonoid.factors H, val G z = 0 := by
  simp only [val, ev] at h ⊢
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hH
  set φ := MvPolynomial.eval ![((z.1 : ℤ) : ℚ), ((z.2 : ℤ) : ℚ)]
  have hu' : φ (UniqueFactorizationMonoid.factors H).prod * φ (u : lie_adjoint_and_bilinear_forms) = 0 := by
    rw [← map_mul, hu, h]
  have kernel_nonzero : φ (u : lie_adjoint_and_bilinear_forms) ≠ 0 := (u.isUnit.map φ).ne_zero
  have h0 := (mul_eq_zero.mp hu').resolve_right kernel_nonzero
  rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at h0
  exact h0

theorem card_bound_with_exceptional_set (V : Finset ℚ) (P : ℚ → Prop) (C : ℝ)
    (hC : ∀ N : ℝ, 1 ≤ N → ∀ T : Finset ℚ, (∀ r ∈ T, |(r : ℝ)| ≤ N ∧ P r) →
      (T.card : ℝ) ≤ C * N ^ (1 / 2 : ℝ))
    (N : ℝ) (hN : 1 ≤ N) (T : Finset ℚ) (hT : ∀ r ∈ T, |(r : ℝ)| ≤ N ∧ (r ∉ V → P r)) :
    (T.card : ℝ) ≤ (V.card + C) * N ^ (1 / 2 : ℝ) := by
  classical
  have h1 : T ⊆ V ∪ T.filter (fun r => r ∉ V) := by
    intro r hr
    by_cases h : r ∈ V
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr, h⟩)
  have h2 : (T.card : ℝ) ≤ V.card + (T.filter (fun r => r ∉ V)).card := by
    exact_mod_cast (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
  have h3 := hC N hN (T.filter (fun r => r ∉ V)) fun r hr => by
    obtain ⟨two_r_t_eq_rho, h_bound_31⟩ := Finset.mem_filter.mp hr
    exact ⟨(hT r two_r_t_eq_rho).1, (hT r two_r_t_eq_rho).2 h_bound_31⟩
  have h4 : (1 : ℝ) ≤ N ^ (1 / 2 : ℝ) := Real.one_le_rpow hN (by norm_num)
  have h5 : (V.card : ℝ) ≤ V.card * N ^ (1 / 2 : ℝ) := le_mul_of_one_le_right (Nat.cast_nonneg _) h4
  rw [add_mul]
  linarith

theorem card_bound_polynomial_values (SL : integer_root_counting) (g : ℚ[X]) (hg : 2 ≤ g.natDegree) :
    ∃ C : ℝ, ∀ N : ℝ, 1 ≤ N → ∀ T : Finset ℚ,
      (∀ r ∈ T, |(r : ℝ)| ≤ N ∧ ∃ t : ℤ, g.eval (t : ℚ) = r) →
        (T.card : ℝ) ≤ C * N ^ (1 / 2 : ℝ) := by
  classical
  set d := g.natDegree with hd
  set seq_E6_toM : ℝ[X] := g.map (algebraMap ℚ ℝ) with h_g_le_n_3
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at hd
    omega
  have hlc : (g.leadingCoeff : ℝ) ≠ 0 := by exact_mod_cast Polynomial.leadingCoeff_ne_zero.mpr hg0
  set full_reduction_construction : ℝ := |(d.factorial : ℝ) * (g.leadingCoeff : ℝ)| with hLc
  have h_pow_pos_4 : 0 < full_reduction_construction := abs_pos.mpr (mul_ne_zero (by exact_mod_cast d.factorial_ne_zero) hlc)
  have homogeneous_poly_deriv_at_zero : ∀ x : ℝ,
      (Polynomial.derivative^[d] seq_E6_toM).eval x = (d.factorial : ℝ) * (g.leadingCoeff : ℝ) := by
    intro x
    have total_coeff_degree : (Polynomial.derivative^[d] seq_E6_toM).natDegree = 0 := by
      have h1 := Polynomial.natDegree_iterate_derivative seq_E6_toM d
      have h2 : seq_E6_toM.natDegree = d := Polynomial.natDegree_map _
      omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero total_coeff_degree, Polynomial.eval_C,
      Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self, nsmul_eq_mul, h_g_le_n_3,
      Polynomial.coeff_map]
    rw [hd, Polynomial.coeff_natDegree]
    simp
  obtain ⟨C, hC⟩ := SL d (by omega)
  set K : ℝ := 1 + 1 / full_reduction_construction ^ (1 / (d : ℝ)) with hK
  refine ⟨max C 0 * K, fun N hN T hT => ?_⟩
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ N := by linarith
  choose! fin_measurable htf using fun r hr => (hT r hr).2
  have hinj : Set.InjOn fin_measurable T := by
    intro r₁ h₁ r₂ h₂ he
    rw [← htf r₁ h₁, ← htf r₂ h₂, he]
  have hcard : (T.image fin_measurable).card = T.card := Finset.card_image_of_injOn hinj
  set M : ℝ := ∑ n ∈ T.image fin_measurable, |(n : ℝ)| with hM
  have h_cone_admissibility : ∀ n ∈ T.image fin_measurable, (n : ℝ) ∈ Set.Icc (-M) M ∧ |seq_E6_toM.eval (n : ℝ)| ≤ N := by
    intro n hn
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hn
    have hle : |((fin_measurable r : ℤ) : ℝ)| ≤ M :=
      Finset.single_le_sum (f := fun n : ℤ => |(n : ℝ)|) (fun _ _ => abs_nonneg _) hn
    refine ⟨abs_le.mp hle, ?_⟩
    have homogeneous_form_eval_diophantine_approximation_main_2 : seq_E6_toM.eval ((fin_measurable r : ℤ) : ℝ) = ((g.eval ((fin_measurable r : ℤ) : ℚ) : ℚ) : ℝ) := by
      rw [h_g_le_n_3, Polynomial.eval_map]
      simp
    rw [homogeneous_form_eval_diophantine_approximation_main_2, htf r hr]
    exact (hT r hr).1
  have hbound := hC seq_E6_toM (-M) M full_reduction_construction N (T.image fin_measurable) h_pow_pos_4 valuation_bound_submodule_2 (fun x _ => by rw [homogeneous_poly_deriv_at_zero]) h_cone_admissibility
  rw [hcard] at hbound
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hg
  have he : 1 / (d : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hdR
  have hX : (N / full_reduction_construction) ^ (1 / (d : ℝ)) ≤ N ^ (1 / 2 : ℝ) / full_reduction_construction ^ (1 / (d : ℝ)) := by
    rw [Real.div_rpow valuation_bound_submodule_2 h_pow_pos_4.le]
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hN he) (by positivity)
  have h1 : (1 : ℝ) ≤ N ^ (1 / 2 : ℝ) := Real.one_le_rpow hN (by norm_num)
  have h_log_height_nonneg_2 : 0 ≤ (N / full_reduction_construction) ^ (1 / (d : ℝ)) := by positivity
  have hsum : 1 + (N / full_reduction_construction) ^ (1 / (d : ℝ)) ≤ K * N ^ (1 / 2 : ℝ) := by
    have : N ^ (1 / 2 : ℝ) / full_reduction_construction ^ (1 / (d : ℝ)) = 1 / full_reduction_construction ^ (1 / (d : ℝ)) * N ^ (1 / 2 : ℝ) := by
      ring
    rw [hK, add_mul, one_mul]
    linarith
  calc (T.card : ℝ) ≤ C * (1 + (N / full_reduction_construction) ^ (1 / (d : ℝ))) := hbound
    _ ≤ max C 0 * (1 + (N / full_reduction_construction) ^ (1 / (d : ℝ))) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max C 0 * (K * N ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hsum (le_max_right _ _)
    _ = max C 0 * K * N ^ (1 / 2 : ℝ) := by ring

theorem card_bound_irreducible_surface_values (box_bound_combined : subvariety_point_count_bound) (integer_matrix_properties : height_bound_on_irreducible_curve) (f G : lie_adjoint_and_bilinear_forms) (hG : Irreducible G)
    (hno : ¬ ∃ p q : ℚ[X], (0 < p.natDegree ∨ 0 < q.natDegree) ∧ MvPolynomial.aeval ![p, q] G = 0) :
    ∃ C : ℝ, ∀ N : ℝ, 1 ≤ N → ∀ T : Finset ℚ,
      (∀ r ∈ T, |(r : ℝ)| ≤ N ∧ ∃ z : ℤ × ℤ, val G z = 0 ∧ val f z = r) →
        (T.card : ℝ) ≤ C * N ^ (1 / 2 : ℝ) := by
  classical
  obtain ⟨E, C₀, A, hE⟩ := integer_matrix_properties f G hG
  set ε : ℝ := 1 / (2 * ((A : ℝ) + 1)) with hε
  have h_eps_pos : 0 < ε := by positivity
  obtain ⟨C₁, hC₁⟩ := box_bound_combined G ε hG.ne_zero h_eps_pos
  set K : ℝ := max 1 (|C₀| * 2 ^ A) with hK
  have hK1 : 1 ≤ K := le_max_left _ _
  have hAε : (A : ℝ) * ε ≤ 1 / 2 := by
    rw [hε, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have key : ∀ N : ℝ, 1 ≤ N → ∀ T : Finset ℚ,
      (∀ r ∈ T, |(r : ℝ)| ≤ N ∧ ∃ z : ℤ × ℤ, val G z = 0 ∧ val f z = r ∧ r ∉ E) →
        (T.card : ℝ) ≤ max C₁ 0 * K ^ ε * N ^ (1 / 2 : ℝ) := by
    intro N hN T hT
    have valuation_bound_submodule_2 : (0 : ℝ) ≤ N := by linarith
    choose! generator_map_basis_enumeration_generator_decomposition hzf using fun r hr => (hT r hr).2
    have hinj : Set.InjOn generator_map_basis_enumeration_generator_decomposition T := by
      intro r₁ h₁ r₂ h₂ he
      rw [← (hzf r₁ h₁).2.1, ← (hzf r₂ h₂).2.1, he]
    have hcard : (T.image generator_map_basis_enumeration_generator_decomposition).card = T.card := Finset.card_image_of_injOn hinj
    set Y : ℝ := K * N ^ A with hY
    have h_r_bound_le_qy : 1 ≤ Y := one_le_mul_of_one_le_of_one_le hK1 (one_le_pow₀ hN)
    have h_cone_admissibility : ∀ z ∈ T.image generator_map_basis_enumeration_generator_decomposition, S_bound z ≤ Y ∧ val G z = 0 ∧ ¬ ∃ p q : ℚ[X],
        (0 < p.natDegree ∨ 0 < q.natDegree) ∧ p.eval 0 = z.1 ∧ q.eval 0 = z.2 ∧
          MvPolynomial.aeval ![p, q] G = 0 := by
      intro z hz
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨h_min_spec, hfr, h_aeval_map_zero⟩ := hzf r hr
      refine ⟨?_, h_min_spec, ?_⟩
      · have h1 := hE (generator_map_basis_enumeration_generator_decomposition r) h_min_spec (by rw [hfr]; exact h_aeval_map_zero)
        have h2 : |(val f (generator_map_basis_enumeration_generator_decomposition r) : ℝ)| ≤ N := by rw [hfr]; exact (hT r hr).1
        have h3 : (1 + |(val f (generator_map_basis_enumeration_generator_decomposition r) : ℝ)|) ^ A ≤ (2 * N) ^ A :=
          pow_le_pow_left₀ (by positivity) (by linarith) A
        calc S_bound (generator_map_basis_enumeration_generator_decomposition r) ≤ C₀ * (1 + |(val f (generator_map_basis_enumeration_generator_decomposition r) : ℝ)|) ^ A := h1
          _ ≤ |C₀| * (1 + |(val f (generator_map_basis_enumeration_generator_decomposition r) : ℝ)|) ^ A :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
          _ ≤ |C₀| * (2 * N) ^ A := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
          _ = |C₀| * 2 ^ A * N ^ A := by rw [mul_pow]; ring
          _ ≤ K * N ^ A := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      · rintro ⟨p, q, hpq, -, -, h_left_inverse⟩
        exact hno ⟨p, q, hpq, h_left_inverse⟩
    have hbound := hC₁ Y h_r_bound_le_qy (T.image generator_map_basis_enumeration_generator_decomposition) h_cone_admissibility
    rw [hcard] at hbound
    have h_norm_bound_11 : Y ^ ε ≤ K ^ ε * N ^ (1 / 2 : ℝ) := by
      rw [hY, Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_natCast_mul valuation_bound_submodule_2]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN hAε) (by positivity)
    calc (T.card : ℝ) ≤ C₁ * Y ^ ε := hbound
      _ ≤ max C₁ 0 * Y ^ ε := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max C₁ 0 * (K ^ ε * N ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left h_norm_bound_11 (le_max_right _ _)
      _ = max C₁ 0 * K ^ ε * N ^ (1 / 2 : ℝ) := by ring
  refine ⟨E.card + max C₁ 0 * K ^ ε, fun N hN T hT => ?_⟩
  refine card_bound_with_exceptional_set E (fun r => ∃ z : ℤ × ℤ, val G z = 0 ∧ val f z = r ∧ r ∉ E) _ key N hN T
    fun r hr => ⟨(hT r hr).1, fun h_aeval_map_zero => ?_⟩
  obtain ⟨z, hz, hfz⟩ := (hT r hr).2
  exact ⟨z, hz, hfz, h_aeval_map_zero⟩

def height_and_cardinality_bounds (f G : lie_adjoint_and_bilinear_forms) (L : Finset (ℚ[X] × ℚ[X])) (C : ℝ) : Prop :=
  ∀ N : ℝ, 1 ≤ N → ∀ T : Finset ℚ,
    (∀ r ∈ T, |(r : ℝ)| ≤ N ∧ ∃ z : ℤ × ℤ, val G z = 0 ∧ val f z = r ∧
      ∀ l ∈ L, (l.1.eval r, l.2.eval r) ≠ ((z.1 : ℚ), (z.2 : ℚ))) →
    (T.card : ℝ) ≤ C * N ^ (1 / 2 : ℝ)

theorem existence_of_bounded_counting_set (SL : integer_root_counting) (f G : lie_adjoint_and_bilinear_forms) (p₀ q₀ : ℚ[X]) (E : Finset (ℤ × ℤ))
    (hE : ∀ z : ℤ × ℤ, val G z = 0 → z ∉ E →
      ∃ t : ℤ, (p₀.eval (t : ℚ), q₀.eval (t : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ))) :
    ∃ L : Finset (ℚ[X] × ℚ[X]), (∀ l ∈ L, MvPolynomial.aeval ![l.1, l.2] f = Polynomial.X) ∧
      ∃ C : ℝ, height_and_cardinality_bounds f G L C := by
  classical
  set g := MvPolynomial.aeval ![p₀, q₀] f with hg
  set V : Finset ℚ := E.image (val f) with hV
  have hbase : ∀ z : ℤ × ℤ, val G z = 0 → val f z ∉ V → ∃ t : ℤ, val f z = g.eval (t : ℚ) ∧
      (p₀.eval (t : ℚ), q₀.eval (t : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ)) := by
    intro z hz hzV
    have h_z_bounded : z ∉ E := fun h => hzV (Finset.mem_image_of_mem _ h)
    obtain ⟨t, ht⟩ := hE z hz h_z_bounded
    refine ⟨t, ?_, ht⟩
    rw [hg, aeval_eval_commutes_cardinality_bounds_polynomial_values, ht]
    rfl
  by_cases h2 : 2 ≤ g.natDegree
  · obtain ⟨C, hC⟩ := card_bound_polynomial_values SL g h2
    refine ⟨∅, by simp, V.card + C, fun N hN T hT => card_bound_with_exceptional_set V
      (fun r => ∃ t : ℤ, g.eval (t : ℚ) = r) C hC N hN T fun r hr => ⟨(hT r hr).1, fun h_bound_31 => ?_⟩⟩
    obtain ⟨z, hz, hfz, -⟩ := (hT r hr).2
    obtain ⟨t, ht, -⟩ := hbase z hz (by rw [hfz]; exact h_bound_31)
    exact ⟨t, by rw [← ht, hfz]⟩
  by_cases h1 : g.natDegree = 1
  · set a := g.coeff 1 with a_norm_sq
    set b := g.coeff 0 with b_def_2
    have inverse_poly_exists : g = Polynomial.C a * Polynomial.X + Polynomial.C b :=
      Polynomial.eq_X_add_C_of_natDegree_le_one h1.le
    have ha : a ≠ 0 := by
      have hg0 : g ≠ 0 := by
        rintro h
        rw [h] at h1
        simp at h1
      have := Polynomial.leadingCoeff_ne_zero.mpr hg0
      rwa [Polynomial.leadingCoeff, h1] at this
    set s : ℚ[X] := Polynomial.C a⁻¹ * (Polynomial.X - Polynomial.C b) with h_s_def
    refine ⟨{(p₀.comp s, q₀.comp s)}, ?_, V.card + 0, fun N hN T hT => card_bound_with_exceptional_set V
      (fun _ => False) 0 ?_ N hN T fun r hr => ⟨(hT r hr).1, fun h_bound_31 => ?_⟩⟩
    · intro l hl
      rw [Finset.mem_singleton] at hl
      subst hl
      change MvPolynomial.aeval ![p₀.comp s, q₀.comp s] f = Polynomial.X
      rw [aeval_comp_commutes]
      change g.comp s = _
      rw [inverse_poly_exists, h_s_def]
      simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
      rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ ha, Polynomial.C_1, one_mul]
      ring
    · intro N _ T hT
      have valuation_subring_integral_2 : T = ∅ := Finset.eq_empty_of_forall_notMem fun r hr => (hT r hr).2
      simp [valuation_subring_integral_2]
    · obtain ⟨z, hz, hfz, hL⟩ := (hT r hr).2
      obtain ⟨t, ht, existence_special_eigenvector⟩ := hbase z hz (by rw [hfz]; exact h_bound_31)
      apply hL _ (Finset.mem_singleton_self _)
      have hst : s.eval r = t := by
        rw [h_s_def, ← hfz, ht, inverse_poly_exists]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_add]
        field_simp
        ring
      simp only [Polynomial.eval_comp, hst]
      exact existence_special_eigenvector
  · have h0 : g.natDegree = 0 := by omega
    refine ⟨∅, by simp, V.card + 1, fun N hN T hT =>
      card_bound_with_exceptional_set V (fun r => r          = g.coeff 0) 1 ?_ N hN T
        fun r hr => ⟨(hT r hr).1, fun h_bound_31 => ?_⟩⟩
    · intro N hN T hT
      have hle : T.card ≤ 1 := Finset.card_le_one.mpr fun r₁ h₁ r₂ h₂ => by
        rw [(hT r₁ h₁).2, (hT r₂ h₂).2]
      have h4 : (1 : ℝ) ≤ N ^ (1 / 2 : ℝ) := Real.one_le_rpow hN (by norm_num)
      calc (T.card : ℝ) ≤ 1 := by exact_mod_cast hle
        _ ≤ 1 * N ^ (1 / 2 : ℝ) := by linarith
    · obtain ⟨z, hz, hfz, -⟩ := (hT r hr).2
      obtain ⟨t, ht, -⟩ := hbase z hz (by rw [hfz]; exact h_bound_31)
      rw [← hfz, ht]
      nth_rewrite 1 [Polynomial.eq_C_of_natDegree_eq_zero h0]
      exact Polynomial.eval_C

theorem to_multilinear_map (box_bound_combined : subvariety_point_count_bound) (SL : integer_root_counting) (proportional_to_algebraic : bivariate_poly_equivalence) (integer_matrix_properties : height_bound_on_irreducible_curve) (f G : lie_adjoint_and_bilinear_forms)
    (hG : Irreducible G) :
    ∃ L : Finset (ℚ[X] × ℚ[X]), (∀ l ∈ L, MvPolynomial.aeval ![l.1, l.2] f = Polynomial.X) ∧
      ∃ C : ℝ, height_and_cardinality_bounds f G L C := by
  by_cases embed_extended_into_augmented : ∃ p q : ℚ[X], (0 < p.natDegree ∨ 0 < q.natDegree) ∧
      MvPolynomial.aeval ![p, q] G = 0
  · obtain ⟨p, q, hpq, h_left_inverse⟩ := embed_extended_into_augmented
    obtain ⟨p₀, q₀, E, hE⟩ := proportional_to_algebraic G p q hG hpq h_left_inverse
    exact existence_of_bounded_counting_set SL f G p₀ q₀ E hE
  · obtain ⟨C, hC⟩ := card_bound_irreducible_surface_values box_bound_combined integer_matrix_properties f G hG embed_extended_into_augmented
    refine ⟨∅, by simp, C, fun N hN T hT => hC N hN T fun r hr => ?_⟩
    obtain ⟨h1, z, hz, hfz, -⟩ := hT r hr
    exact ⟨h1, z, hz, hfz⟩

end cardinality_bounds_polynomial_values

open cardinality_bounds_polynomial_values in
theorem geometry_implication_main : geometry_implication := by
  intro box_bound_combined SL proportional_to_algebraic integer_matrix_properties f H hH
  classical
  have hc : ∀ G : lie_adjoint_and_bilinear_forms, ∃ L : Finset (ℚ[X] × ℚ[X]), ∃ C : ℝ, Irreducible G →
      (∀ l ∈ L, MvPolynomial.aeval ![l.1, l.2] f = Polynomial.X) ∧ height_and_cardinality_bounds f G L C := by
    intro G
    by_cases hG : Irreducible G
    · obtain ⟨L, hL, C, hC⟩ := to_multilinear_map box_bound_combined SL proportional_to_algebraic integer_matrix_properties f G hG
      exact ⟨L, C, fun _ => ⟨hL, hC⟩⟩
    · exact ⟨∅, 0, fun h => absurd h hG⟩
  choose morphism_data_spectral_diophantine_framework galois_orbit_finiteness_2 h_local_bound_2 using hc
  set F := (UniqueFactorizationMonoid.factors H).toFinset with hF
  have hirr : ∀ G ∈ F, Irreducible G := fun G hG =>
    UniqueFactorizationMonoid.irreducible_of_factor G (Multiset.mem_toFinset.mp hG)
  refine ⟨F.biUnion morphism_data_spectral_diophantine_framework, ∑ G ∈ F, galois_orbit_finiteness_2 G, ?_, fun N hN T hT => ?_⟩
  · intro l hl
    obtain ⟨G, hG, hl⟩ := Finset.mem_biUnion.mp hl
    exact (h_local_bound_2 G (hirr G hG)).1 l hl
  · set power_series_divisibility_instances : lie_adjoint_and_bilinear_forms → Finset ℚ := fun G => T.filter fun r => ∃ z : ℤ × ℤ, val G z = 0 ∧ val f z = r ∧
      ∀ l ∈ morphism_data_spectral_diophantine_framework G, (l.1.eval r, l.2.eval r) ≠ ((z.1 : ℚ), (z.2 : ℚ)) with h_support_finite_4
    have hsub : T ⊆ F.biUnion power_series_divisibility_instances := by
      intro r hr
      obtain ⟨-, z, h_coeff_degree_2, hfz, hL⟩ := hT r hr
      obtain ⟨G, measurable_g, h_last_component⟩ := val_zero_implies_factor_zero hH h_coeff_degree_2
      have h_option_equiv_eq : G ∈ F := Multiset.mem_toFinset.mpr measurable_g
      exact Finset.mem_biUnion.mpr ⟨G, h_option_equiv_eq, Finset.mem_filter.mpr ⟨hr, z, h_last_component, hfz,
        fun l hl => hL l (Finset.mem_biUnion.mpr ⟨G, h_option_equiv_eq, hl⟩)⟩⟩
    have hcard : (T.card : ℝ) ≤ ∑ G ∈ F, ((power_series_divisibility_instances G).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hG : ∀ G ∈ F, ((power_series_divisibility_instances G).card : ℝ) ≤ galois_orbit_finiteness_2 G * N ^ (1 / 2 : ℝ) := fun G hG =>
      (h_local_bound_2 G (hirr G hG)).2 N hN (power_series_divisibility_instances G) fun r hr => by
        obtain ⟨two_r_t_eq_rho, hw⟩ := Finset.mem_filter.mp hr
        exact ⟨(hT r two_r_t_eq_rho).1, hw⟩
    calc (T.card : ℝ) ≤ ∑ G ∈ F, ((power_series_divisibility_instances G).card : ℝ) := hcard
      _ ≤ ∑ G ∈ F, galois_orbit_finiteness_2 G * N ^ (1 / 2 : ℝ) := Finset.sum_le_sum hG
      _ = (∑ G ∈ F, galois_orbit_finiteness_2 G) * N ^ (1 / 2 : ℝ) := (Finset.sum_mul _ _ _).symm

end bounded_height_framework.valid_construction.hilbert_irreducibility_main
