import Proofs.transcendental_derivation_data

noncomputable section
namespace multivariate_polynomial_homogeneous.house_gauss_norm_bounds
open bounded_height_framework bounded_height_framework.height_bound_transcendence
open NumberField Polynomial IntermediateField Module WithZero bounded_height_framework.D

private lemma height_zero_height_bound_transcendence {K : Type} [Field K] [NumberField K] : diophantine_approximation_height_bounds.ht (0 : K) = 0 := by
  simp [diophantine_approximation_height_bounds.ht, Height.logHeight₁_zero]

private lemma height_of_neg_one_is_zero {K : Type} [Field K] [NumberField K] : diophantine_approximation_height_bounds.ht (-1 : K) = 0 := by
  simp [diophantine_approximation_height_bounds.ht, Height.logHeight₁_neg, Height.logHeight₁_one]

private lemma normalized_log_height_nonneg_number_field_log_height_bounds {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ diophantine_approximation_height_bounds.ht x := by
  unfold diophantine_approximation_height_bounds.ht
  exact div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma ht_nat_le {K : Type} [Field K] [NumberField K] (n : ℕ) :
    diophantine_approximation_height_bounds.ht (n : K) ≤ n := by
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
  · simpa [MvPolynomial.coeff_monomial] using ht_nat_le (K := K) l

private lemma poly_ineq_14x8 (x : ℝ) (hx : 2 ≤ x) : 14 * x ^ 8 + x + 2 ≤ (x + 2) ^ 10 := by
  obtain ⟨u, hu, rfl⟩ : ∃ u : ℝ, 0 ≤ u ∧ x = u + 2 := ⟨x - 2, by linarith, by ring⟩
  have : 0 ≤ (u + 2 + 2) ^ 10 - (14 * (u + 2) ^ 8 + (u + 2) + 2) := by ring_nf; positivity
  linarith

private lemma linear_lower_bounds (x generator_difference : ℝ) (hx : 2 ≤ x) (hd : 1 ≤ generator_difference) :
    x + 2 ≤ x * generator_difference + 2 ∧ 4 ≤ x * generator_difference + 2 := by
  have : 0 ≤ x * (generator_difference - 1) := mul_nonneg (by linarith) (by linarith)
  constructor <;> nlinarith

private lemma pow_sum_le_pow_200 (X : ℝ) (hX : 2 ≤ X) {a b : ℕ} (hab : b ≤ a) (hac : a + 1 ≤ 200) :
    X ^ a + X ^ b ≤ X ^ 200 := by
  have hX1 : 1 ≤ X := by linarith
  have h1 : X ^ b ≤ X ^ a := pow_le_pow_right₀ hX1 hab
  have h2 : X ^ (a + 1) ≤ X ^ 200 := pow_le_pow_right₀ hX1 hac
  have h3 : 2 * X ^ a ≤ X * X ^ a := by gcongr
  rw [pow_succ'] at h2
  linarith

private lemma pow14_mul_le_pow15_mul (X h : ℝ) (hX : 2 ≤ X) (hh : 0 ≤ h) :
    X ^ 14 * (h + 1) + 1 ≤ X ^ 15 * (h + 1) := by
  have h1 : 1 ≤ X ^ 14 * (h + 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (by linarith)
  have h2 : 2 * (X ^ 14 * (h + 1)) ≤ X * (X ^ 14 * (h + 1)) := by gcongr
  have h3 : X * (X ^ 14 * (h + 1)) = X ^ 15 * (h + 1) := by ring
  linarith

private lemma polynomial_power_bound_14_140 (x X : ℝ) (hx : 2 ≤ x) (x_eq_phi_zero : x + 2 ≤ X) : (14 * x ^ 8 + x + 2) ^ 14 ≤
    X ^ 140 := by
  have h1 : 14 * x ^ 8 + x + 2 ≤ X ^ 10 :=
    (poly_ineq_14x8 x hx).trans (pow_le_pow_left₀ (by linarith) x_eq_phi_zero 10)
  calc (14 * x ^ 8 + x + 2) ^ 14 ≤ (X ^ 10) ^ 14 := pow_le_pow_left₀ (by positivity) h1 14
    _ = X ^ 140 := by rw [← pow_mul]

private lemma polynomial_power_bound_12_13 (x X : ℝ) (hx : 2 ≤ x) (x_eq_phi_zero : x + 2 ≤ X) : (x + 2) ^ 12 + 1 ≤
    X ^ 13 := by
  have h1 : (x + 2) ^ 12 ≤ X ^ 12 := pow_le_pow_left₀ (by linarith) x_eq_phi_zero 12
  have h2 : 2 * X ^ 12 ≤ X * X ^ 12 := by gcongr; linarith
  have h3 : 1 ≤ X ^ 12 := one_le_pow₀ (by linarith)
  have h4 : X * X ^ 12 = X ^ 13 := by ring
  linarith

private lemma combined_real_inequality_bound (x generator_difference h hg hp : ℝ) (hx : 2 ≤ x) (hd : 1 ≤ generator_difference) (hh : 0 ≤ h)
    (hg' : hg ≤ (14 * x ^ 8 + x + 2) ^ 14 *
      ((x + 2) ^ 12 * ((x * generator_difference + 2) ^ 14 * (h + 1) + 1) + (x * generator_difference + 2) ^ 14 * (h + 1) + 1))
    (hp' : hp ≤ 2 * x ^ 4) : hg + 0 + 0 + hp ≤ (x * generator_difference + 2) ^ 200 * (h + 1) := by
  obtain ⟨x_eq_phi_zero, four_a_sq_bound⟩ := linear_lower_bounds x generator_difference hx hd
  generalize x * generator_difference + 2 = X at x_eq_phi_zero four_a_sq_bound hg' ⊢
  have norm_le_one_2 : 1 ≤ h + 1 := by linarith
  have hL : (x + 2) ^ 12 * (X ^ 14 * (h + 1) + 1) + X ^ 14 * (h + 1) + 1 ≤
      X ^ 13 * (X ^ 15 * (h + 1)) := by
    have e : (x + 2) ^ 12 * (X ^ 14 * (h + 1) + 1) + X ^ 14 * (h + 1) + 1
        = ((x + 2) ^ 12 + 1) * (X ^ 14 * (h + 1) + 1) := by ring
    rw [e]
    exact mul_le_mul (polynomial_power_bound_12_13 x X hx x_eq_phi_zero) (pow14_mul_le_pow15_mul X h (by linarith) hh) (by positivity)
      (by positivity)
  have hG : hg ≤ X ^ 168 * (h + 1) := by
    have h1 := mul_le_mul (polynomial_power_bound_14_140 x X hx x_eq_phi_zero) hL (by positivity) (by positivity)
    have e : X ^ 140 * (X ^ 13 * (X ^ 15 * (h + 1))) = X ^ 168 * (h + 1) := by ring
    linarith
  have hP : hp ≤ X ^ 5 * (h + 1) := by
    have h1 : x ^ 4 ≤ X ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
    have h2 : 2 * X ^ 4 ≤ X * X ^ 4 := by gcongr; linarith
    have h3 : X ^ 5 ≤ X ^ 5 * (h + 1) := le_mul_of_one_le_right (by positivity) norm_le_one_2
    have h4 : X * X ^ 4 = X ^ 5 := by ring
    linarith
  have h1 := pow_sum_le_pow_200 X (by linarith) (a := 168) (b := 5) (by norm_num) (by norm_num)
  have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ h + 1)
  linarith

private lemma pow6_mul_le_pow200_mul (x generator_difference h : ℝ) (hx : 2 ≤ x) (hd : 1 ≤ generator_difference) (hh : 0 ≤ h) :
    (x + 2) ^ 6 * (h + 1) ≤ (x * generator_difference + 2) ^ 200 * (h + 1) := by
  obtain ⟨x_eq_phi_zero, four_a_sq_bound⟩ := linear_lower_bounds x generator_difference hx hd
  refine mul_le_mul_of_nonneg_right ?_ (by linarith)
  exact (pow_le_pow_left₀ (by linarith) x_eq_phi_zero 6).trans (pow_le_pow_right₀ (by linarith) (by norm_num))

private lemma weighted_real_inequality_bound (x generator_difference h t : ℝ) (hx : 2 ≤ x) (hd : 1 ≤ generator_difference) (hh : 0 ≤ h) (height_of_finite_family_nonneg : 0 ≤ t)
    (ht : t ≤ (x * generator_difference + 2) ^ 14 * (h + 1) + 1) :
    (x + 2) ^ 6 * (h + 1 + t) ≤ (x * generator_difference + 2) ^ 200 * (h + 1) := by
  obtain ⟨x_eq_phi_zero, four_a_sq_bound⟩ := linear_lower_bounds x generator_difference hx hd
  generalize x * generator_difference + 2 = X at x_eq_phi_zero four_a_sq_bound ht ⊢
  have hΛ := pow14_mul_le_pow15_mul X h (by linarith) hh
  have norm_le_one_2 : h + 1 ≤ X ^ 15 * (h + 1) := le_mul_of_one_le_left (by linarith)
      (one_le_pow₀ (by linarith))
  have pow_k_eq_16 : 2 * (X ^ 15 * (h + 1)) ≤ X * (X ^ 15 * (h + 1)) := by gcongr; linarith
  have e : X * (X ^ 15 * (h + 1)) = X ^ 16 * (h + 1) := by ring
  have hs : h + 1 + t ≤ X ^ 16 * (h + 1) := by linarith
  have pow_le_pow_3 : (x + 2) ^ 6 ≤ X ^ 6 := pow_le_pow_left₀ (by linarith) x_eq_phi_zero 6
  have h1 := mul_le_mul pow_le_pow_3 hs (by positivity) (by positivity)
  have e2 : X ^ 6 * (X ^ 16 * (h + 1)) = X ^ 22 * (h + 1) := by ring
  have h2 : X ^ 22 * (h + 1) ≤ X ^ 200 * (h + 1) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by norm_num)) (by linarith)
  linarith

theorem main_existence_theorem_house_gauss_norm_bounds : final_implication_chain_house_gauss_norm_bounds := by
  intro h_one_le_max hU h_option_equiv_eq hCF h_aeval_nonzero closed_under_d δ K _ _ i G H total_coeff_degree good_poly_bound hH
  classical
  obtain ⟨M, Ω, _, _, C, y, g, hgen, homogeneous_submodule_as_span, hg2, gen_bound, h_cone_admissibility⟩ := h_one_le_max δ K i G H total_coeff_degree good_poly_bound hH
  obtain ⟨A, hA, h_pred_trace⟩ := h_option_equiv_eq K δ _ M i Ω C y hgen
  have valuation_bound_2 : C.good_element_condition_derivation_valuation_bounds_5 (tensor_table_evaluate ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp i) C.t y A /
      tensor_table_evaluate ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp i) C.t y (.C M.Δ) ^ (2 * δ ^ 5 + 1)) := h_pred_trace
  set f : 𝓞 K →+* algebraic_closure_Q_galois_stabilizer_arithmetic := i.comp (algebraMap (𝓞 K) K) with hf
  have hfinj : Function.Injective f := i.injective.comp RingOfIntegers.coe_injective
  set set_galois_stab : algebraic_closure_Q_galois_stabilizer_arithmetic[X] := M.Δ.map f with h_poly_def
  have h_map_ne_zero_2 : set_galois_stab ≠ 0 := (Polynomial.map_ne_zero_iff hfinj).mpr M.ne_zero
  set S : Finset algebraic_closure_Q_galois_stabilizer_arithmetic := set_galois_stab.roots.toFinset with hS
  have s_in_sublattice : ∀ v b e, C.Over v b e → 2 ≤ e → b ∈ S := by
    intro v b e prime_spec_base_iff he
    have h0 := (hU K δ _ M i Ω C y v b e hgen prime_spec_base_iff he).1
    simp only [tensor_table_evaluate, eval₂_C, coe_eval₂RingHom] at h0
    rw [hS, Multiset.mem_toFinset, mem_roots h_map_ne_zero_2, IsRoot.def, h_poly_def, eval_map]
    exact h0
  have h_degree_bound_22 : M.Δ.natDegree ≤ 2 * δ ^ 3 := by
    simpa using (M.sized.2.2.1.2 0).1
  have h_encard_le_card : S.card ≤ 2 * δ ^ 3 :=
    (Multiset.toFinset_card_le _).trans ((card_roots' set_galois_stab).trans
        ((natDegree_map_le (f := f)).trans h_degree_bound_22))
  obtain ⟨group_prop_last, l, hl, hnorm⟩ := h_aeval_nonzero Ω C g _ S hg2 gen_bound homogeneous_submodule_as_span valuation_bound_2 s_in_sublattice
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
    hCF K δ (14 * δ ^ 8) (2 * δ ^ 5 + 1) _ _ M i Ω C y A hgen hA hnm valuation_bound_2.1
  have ha : 2 * δ * (14 * δ ^ 8) = 28 * δ ^ 9 := by ring
  rw [ha] at group_convolution_form
  have imaginary_part_inequality : 1 ≤ 28 * δ ^ 9 := by have := Nat.one_le_pow 9 δ (by omega); omega
  have h_condition := closed_under_d K i Ω C _ (28 * δ ^ 9) l G' imaginary_part_inequality group_prop_last group_convolution_form valuation_bound_2.2.1 bounded_integral_power_and_root hnorm
  have hx2 : (2 : ℝ) ≤ δ := by exact_mod_cast hδ2
  have moller_column_decomposition : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have h_alg_indep_apply : 0 ≤ H := (normalized_log_height_nonneg_number_field_log_height_bounds _).trans (hH 0)
  refine ⟨C.adjoin_finite_rank, h_power_bound, G', 0, -1, _, h_condition, ?_, ?_⟩
  · rw [height_zero_height_bound_transcendence, height_of_neg_one_is_zero]
    have hp := monomial_height_bounded_by_coefficient (K := K) l (28 * δ ^ 9 - 1)
    have linear_indep : (l : ℝ) ≤ 2 * (δ : ℝ) ^ 4 := by exact_mod_cast hl'
    push_cast at h_maps_to_set
    exact combined_real_inequality_bound δ (finrank ℚ K) H _ _ hx2 moller_column_decomposition h_alg_indep_apply h_maps_to_set (hp.trans linear_indep)
  · intro P hP j
    rcases h_cone_admissibility P hP j with h1 | ⟨t₀, y₀, hg₀, h2⟩
    · exact Or.inl (h1.trans (pow6_mul_le_pow200_mul _ _ _ hx2 moller_column_decomposition h_alg_indep_apply))
    · rcases existence_special_eigenvector t₀ y₀ hg₀ with h3 | ⟨s₀, hs₀⟩
      · exact Or.inl (h2.trans (weighted_real_inequality_bound _ _ _ _ hx2 moller_column_decomposition h_alg_indep_apply (normalized_log_height_nonneg_number_field_log_height_bounds t₀) h3))
      · exact Or.inr ⟨s₀, t₀, hs₀, h2⟩

end multivariate_polynomial_homogeneous.house_gauss_norm_bounds
