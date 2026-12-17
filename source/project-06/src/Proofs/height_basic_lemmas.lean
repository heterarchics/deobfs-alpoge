import Proofs.root_height_descent

namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField Polynomial Module entropy_decomposition_determinant bounded_height_framework.D height_bound_monomial_system

private lemma height_of_zero_is_zero_height_bound_transcendence {K : Type} [Field K] [NumberField K] : diophantine_approximation_height_bounds.ht (0 : K) = 0 := by
  simp [diophantine_approximation_height_bounds.ht, Height.logHeight₁_zero]

private lemma height_of_neg_one_is_zero {K : Type} [Field K] [NumberField K] : diophantine_approximation_height_bounds.ht (-1 : K) = 0 := by
  simp [diophantine_approximation_height_bounds.ht, Height.logHeight₁_neg, Height.logHeight₁_one]

private lemma height_nonneg_height_reduction_main_theorem {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ diophantine_approximation_height_bounds.ht x := by
  unfold diophantine_approximation_height_bounds.ht
  exact div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma height_nat_le_n_height_bound_transcendence {K : Type} [Field K] [NumberField K] (n : ℕ) : diophantine_approximation_height_bounds.ht (n : K) ≤ n := by
  have hd : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  have hsum := Height.logHeight₁_sum_le (Finset.range n) (fun _ => (1 : K))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Height.logHeight₁_one,
    NumberField.totalWeight_eq_finrank, mul_zero, add_zero] at hsum
  unfold diophantine_approximation_height_bounds.ht
  rw [div_le_iff₀ hd]
  calc Height.logHeight₁ (n : K) ≤ finrank ℚ K * Real.log n := hsum
    _ ≤ finrank ℚ K * n := by gcongr; exact Real.log_le_self (Nat.cast_nonneg n)
    _ = n * finrank ℚ K := mul_comm _ _

private lemma monomial_height_bounded_by_coefficient {K : Type} [Field K] [NumberField K] (l k : ℕ) :
    height_of_mv_polynomial (MvPolynomial.C (l : K) * MvPolynomial.X (0 : Fin 2) ^ k) ≤ l := by
  classical
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one, height_of_mv_polynomial,
    MvPolynomial.support_monomial]
  split_ifs with h
  · simp
  · simpa [MvPolynomial.coeff_monomial] using height_nat_le_n_height_bound_transcendence (K := K) l

private lemma field_lower_bound (K : Type) [Field K] [NumberField K] : 1 ≤ height_bound_constant_def K := by
  have h1 : 0 ≤ Real.log (finrank ℚ K) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
  have h2 : 0 ≤ normalized_log_discriminant_algebraic_number_theory_minkowski K := by
    unfold normalized_log_discriminant_algebraic_number_theory_minkowski
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply Real.log_nonneg
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  unfold height_bound_constant_def
  linarith

private lemma poly_ineq_14x8 (x : ℝ) (hx : 2 ≤ x) : 14 * x ^ 8 + x + 2 ≤ (x + 2) ^ 10 := by
  obtain ⟨u, hu, rfl⟩ : ∃ u : ℝ, 0 ≤ u ∧ x = u + 2 := ⟨x - 2, by linarith, by ring⟩
  have : 0 ≤ (u + 2 + 2) ^ 10 - (14 * (u + 2) ^ 8 + (u + 2) + 2) := by ring_nf; positivity
  linarith

private lemma pow_sum_le_pow_200 (X : ℝ) (hX : 2 ≤ X) {a b n : ℕ} (hab : b ≤ a) (han : a + 1 ≤ n) :
    X ^ a + X ^ b ≤ X ^ n := by
  have hX1 : 1 ≤ X := by linarith
  have h1 : X ^ b ≤ X ^ a := pow_le_pow_right₀ hX1 hab
  have h2 : X ^ (a + 1) ≤ X ^ n := pow_le_pow_right₀ hX1 han
  have h3 : 2 * X ^ a ≤ X * X ^ a := by gcongr
  rw [pow_succ'] at h2
  linarith

private lemma pow_mul_succ_bound (X Y : ℝ) (k : ℕ) (hX : 2 ≤ X) (hY : 1 ≤ Y) :
    X ^ k * Y + 1 ≤ X ^ (k + 1) * Y := by
  have h1 : 1 ≤ X ^ k * Y := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hY
  have h2 : 2 * (X ^ k * Y) ≤ X * (X ^ k * Y) := by gcongr
  have h3 : X * (X ^ k * Y) = X ^ (k + 1) * Y := by ring
  linarith

private lemma hg_hp_le_pow_bound (x Y hg hp : ℝ) (hx : 2 ≤ x) (hY : 1 ≤ Y)
    (hg' : hg ≤ (14 * x ^ 8 + x + 2) ^ 14 *
      ((x + 2) ^ 12 * ((x + 2) ^ 16 * Y + 1) + (x + 2) ^ 16 * Y + 1))
    (hp' : hp ≤ 2 * x ^ 4) : hg + 0 + 0 + hp ≤ (x + 2) ^ 210 * Y := by
  have hm : (14 * x ^ 8 + x + 2) ^ 14 ≤ (x + 2) ^ 140 := by
    calc (14 * x ^ 8 + x + 2) ^ 14 ≤ ((x + 2) ^ 10) ^ 14 :=
          pow_le_pow_left₀ (by positivity) (poly_ineq_14x8 x hx) 14
      _ = (x + 2) ^ 140 := by rw [← pow_mul]
  generalize h_deriv_continuous_2 : x + 2 = X at hm hg' ⊢
  have hX : 4 ≤ X := by linarith
  have h12 : X ^ 12 + 1 ≤ X ^ 13 := by
    have := pow_mul_succ_bound X 1 12 (by linarith) le_rfl
    simpa using this
  have hΛ := pow_mul_succ_bound X Y 16 (by linarith) hY
  have hL : X ^ 12 * (X ^ 16 * Y + 1) + X ^ 16 * Y + 1 ≤ X ^ 13 * (X ^ 17 * Y) := by
    have e : X ^ 12 * (X ^ 16 * Y + 1) + X ^ 16 * Y + 1 = (X ^ 12 + 1) * (X ^ 16 * Y + 1) := by ring
    rw [e]
    exact mul_le_mul h12 hΛ (by positivity) (by positivity)
  have hG : hg ≤ X ^ 170 * Y := by
    have h1 := mul_le_mul hm hL (by positivity) (by positivity)
    have e : X ^ 140 * (X ^ 13 * (X ^ 17 * Y)) = X ^ 170 * Y := by ring
    linarith
  have hP : hp ≤ X ^ 5 * Y := by
    have h1 : x ^ 4 ≤ X ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
    have h2 : 2 * X ^ 4 ≤ X * X ^ 4 := by gcongr; linarith
    have h3 : X ^ 5 ≤ X ^ 5 * Y := le_mul_of_one_le_right (by positivity) hY
    have h4 : X * X ^ 4 = X ^ 5 := by ring
    linarith
  have h1 := pow_sum_le_pow_200 X (by linarith) (a := 170) (b := 5) (n := 210) (by norm_num) (by norm_num)
  have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ Y)
  linarith

private lemma pow6_mul_le_pow200_mul (x H F : ℝ) (hx : 2 ≤ x) (hH : 0 ≤ H) (hF : 1 ≤ F) :
    (x + 2) ^ 6 * (H + 1) ≤ (x + 2) ^ 210 * (H + F) := by
  have hX : 1 ≤ x + 2 := by linarith
  exact mul_le_mul (pow_le_pow_right₀ hX (by norm_num)) (by linarith) (by linarith) (by positivity)

private lemma pow6_with_t_le_pow200 (x H F t : ℝ) (hx : 2 ≤ x) (hH : 0 ≤ H) (hF : 1 ≤ F)
    (ht : t ≤ (x + 2) ^ 16 * (H + F) + 1) :
    (x + 2) ^ 6 * (H + 1 + t) ≤ (x + 2) ^ 210 * (H + F) := by
  generalize h_deriv_continuous_2 : x + 2 = X at ht ⊢
  have hX : 4 ≤ X := by linarith
  have hY : 1 ≤ H + F := by linarith
  have pow_k_eq_16 : 2 ≤ X ^ 16 := by
    calc (2 : ℝ) ≤ X := by linarith
      _ = X ^ 1 := (pow_one X).symm
      _ ≤ X ^ 16 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_mul_bound : 2 * (H + F) ≤ X ^ 16 * (H + F) := mul_le_mul_of_nonneg_right pow_k_eq_16 (by linarith)
  have h2 : 2 * (X ^ 16 * (H + F)) ≤ X * (X ^ 16 * (H + F)) := by gcongr; linarith
  have e : X * (X ^ 16 * (H + F)) = X ^ 17 * (H + F) := by ring
  have hs : H + 1 + t ≤ X ^ 17 * (H + F) := by linarith
  have h1 := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ X ^ 6)
  have e2 : X ^ 6 * (X ^ 17 * (H + F)) = X ^ 23 * (H + F) := by ring
  have h3 : X ^ 23 * (H + F) ≤ X ^ 210 * (H + F) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by norm_num)) (by linarith)
  linarith

theorem schanuel_implies_auxiliary_height : derive_auxiliary_height_from_schanuel := by
  intro h_one_le_max hU h_option_equiv_eq hCF h_aeval_nonzero closed_under_d δ K _ _ i G H total_coeff_degree good_poly_bound hH
  classical
  obtain ⟨M, Ω, _, _, C, y, g, hgen, homogeneous_submodule_as_span, hg2, gen_bound, h_cone_admissibility⟩ := h_one_le_max δ K i G H total_coeff_degree good_poly_bound hH
  obtain ⟨A, hA, h_pred_trace_3⟩ := h_option_equiv_eq K δ _ M i Ω C y hgen
  have valuation_bound_5 : C.good_element_condition_derivation_valuation_bounds_5 (height_bound_transcendence.extend_eval_to_K ((algebraMap height_bound_transcendence.algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp i) C.t y A /
      height_bound_transcendence.extend_eval_to_K ((algebraMap height_bound_transcendence.algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp i) C.t y (.C M.Δ) ^ (2 * δ ^ 5 + 1)) := h_pred_trace_3
  set f : 𝓞 K →+* height_bound_transcendence.algebraic_closure_Q_galois_stabilizer_arithmetic := i.comp (algebraMap (𝓞 K) K) with hf
  have hfinj : Function.Injective f := i.injective.comp RingOfIntegers.coe_injective
  set set_galois_stab : height_bound_transcendence.algebraic_closure_Q_galois_stabilizer_arithmetic[X] := M.Δ.map f with h_poly_def
  have h_map_ne_zero_4 : set_galois_stab ≠ 0 := (Polynomial.map_ne_zero_iff hfinj).mpr M.ne_zero
  set S : Finset height_bound_transcendence.algebraic_closure_Q_galois_stabilizer_arithmetic := set_galois_stab.roots.toFinset with hS
  have s_in_sublattice : ∀ v b e, C.Over v b e → 2 ≤ e → b ∈ S := by
    intro v b e prime_spec_base_iff he
    have h0 := (hU K δ _ M i Ω C y v b e hgen prime_spec_base_iff he).1
    simp only [height_bound_transcendence.extend_eval_to_K, eval₂_C, coe_eval₂RingHom] at h0
    rw [hS, Multiset.mem_toFinset, mem_roots h_map_ne_zero_4, IsRoot.def, h_poly_def, eval_map]
    exact h0
  have h_degree_bound_32 : M.Δ.natDegree ≤ 2 * δ ^ 3 := by
    simpa using (M.sized.2.2.1.2 0).1
  have h_encard_le_card : S.card ≤ 2 * δ ^ 3 :=
    (Multiset.toFinset_card_le _).trans ((card_roots' set_galois_stab).trans ((natDegree_map_le (f := f)).trans h_degree_bound_32))
  obtain ⟨group_prop_last, l, hl, hnorm⟩ := h_aeval_nonzero Ω C g _ S hg2 gen_bound homogeneous_submodule_as_span valuation_bound_5 s_in_sublattice
  have h_power_bound : C.adjoin_finite_rank ≤ δ := hgen.2.2 ▸ M.degree
  have hδ2 : 2 ≤ δ := group_prop_last.trans h_power_bound
  have hl' : l ≤ 2 * δ ^ 4 := by
    calc l ≤ S.card * C.adjoin_finite_rank := hl
      _ ≤ 2 * δ ^ 3 * δ := Nat.mul_le_mul h_encard_le_card h_power_bound
      _ = 2 * δ ^ 4 := by ring
  have hnm : 2 * δ ^ 5 + 1 ≤ 14 * δ ^ 8 := by
    have h1 : δ ^ 5 ≤ δ ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h2 : 1 ≤ δ ^ 8 := Nat.one_le_pow _ _ (by omega)
    omega
  obtain ⟨G', group_convolution_form, h_maps_to_set, bounded_integral_power_and_root, existence_special_eigenvector⟩ :=
    hCF K δ (14 * δ ^ 8) (2 * δ ^ 5 + 1) _ _ M i Ω C y A hgen hA hnm valuation_bound_5.1
  have ha : 2 * δ * (14 * δ ^ 8) = 28 * δ ^ 9 := by ring
  rw [ha] at group_convolution_form
  have imaginary_part_inequality : 1 ≤ 28 * δ ^ 9 := by have := Nat.one_le_pow 9 δ (by omega); omega
  have h_condition_3 := closed_under_d K i Ω C _ (28 * δ ^ 9) l G' imaginary_part_inequality group_prop_last group_convolution_form valuation_bound_5.2.1 bounded_integral_power_and_root hnorm
  have hx2 : (2 : ℝ) ≤ δ := by exact_mod_cast hδ2
  have hF := field_lower_bound K
  have h_alg_indep_apply : 0 ≤ H := (height_nonneg_height_reduction_main_theorem _).trans (hH 0)
  refine ⟨C.adjoin_finite_rank, h_power_bound, G', 0, -1, _, h_condition_3, ?_, ?_⟩
  · unfold problem_complexity_measure
    rw [height_of_zero_is_zero_height_bound_transcendence, height_of_neg_one_is_zero]
    have hp := monomial_height_bounded_by_coefficient (K := K) l (28 * δ ^ 9 - 1)
    have linear_indep : (l : ℝ) ≤ 2 * (δ : ℝ) ^ 4 := by exact_mod_cast hl'
    push_cast at h_maps_to_set
    exact hg_hp_le_pow_bound δ (H + height_bound_constant_def K) _ _ hx2 (by linarith) h_maps_to_set (hp.trans linear_indep)
  · intro P hP j
    rcases h_cone_admissibility P hP j with h1 | ⟨t₀, y₀, hg₀, h2⟩
    · exact Or.inl (h1.trans (pow6_mul_le_pow200_mul _ _ _ hx2 h_alg_indep_apply hF))
    · rcases existence_special_eigenvector t₀ y₀ hg₀ with h3 | ⟨s₀, hs₀⟩
      · exact Or.inl (h2.trans (pow6_with_t_le_pow200 _ _ _ _ hx2 h_alg_indep_apply hF h3))
      · exact Or.inr ⟨s₀, t₀, hs₀, h2⟩

end bounded_height_framework.algebraic_number_theory_minkowski
