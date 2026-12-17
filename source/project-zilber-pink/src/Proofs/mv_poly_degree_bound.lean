import Proofs.minkowski_aux_polynomials

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField Module MvPolynomial

section combinatorial_structure_probabilistic_independence_bounds_3
variable {R : Type} [CommRing R] {r : ℕ}

private def mv_poly_degree_le (n : ℕ) (p : MvPolynomial (Fin r) R) : Prop :=
  ∀ μ : Fin r →₀ ℕ, μ.degree < n → p.coeff μ = 0

private lemma mv_poly_degree_le_zero (p : MvPolynomial (Fin r) R) : mv_poly_degree_le 0 p :=
  fun _ h => absurd h (Nat.not_lt_zero _)

private lemma mv_poly_degree_le.mono {a b : ℕ} {p : MvPolynomial (Fin r) R} (h : mv_poly_degree_le a p)
    (hb : b ≤ a) : mv_poly_degree_le b p :=
  fun μ hμ => h μ (lt_of_lt_of_le hμ hb)

private lemma mv_poly_degree_le.mul {a b : ℕ} {p q : MvPolynomial (Fin r) R} (hp : mv_poly_degree_le a p)
    (hq : mv_poly_degree_le b q) : mv_poly_degree_le (a + b) (p * q) := by
  intro μ hμ
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have total_coeff_degree : x.1.degree + x.2.degree = μ.degree := by rw [← map_add, hx]
  by_cases h1 : x.1.degree < a
  · rw [hp _ h1, zero_mul]
  · rw [hq _ (by omega), mul_zero]

private lemma mv_poly_zero_const_coeff_degree_one {p : MvPolynomial (Fin r) R} (h : constantCoeff p = 0) :
    mv_poly_degree_le 1 p := by
  intro μ hμ
  have hμ0 : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
  subst hμ0
  exact h

private lemma mv_poly_degree_le.pow {a : ℕ} {p : MvPolynomial (Fin r) R} (hp : mv_poly_degree_le a p) (k : ℕ) :
    mv_poly_degree_le (a * k) (p ^ k) := by
  induction k with
  | zero => rw [Nat.mul_zero]; exact mv_poly_degree_le_zero _
  | succ k ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul hp

private lemma mv_poly_degree_le_finset_prod {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin r) R)
    (a : ι → ℕ) (h : ∀ i ∈ s, mv_poly_degree_le (a i) (f i)) :
    mv_poly_degree_le (∑ i ∈ s, a i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mv_poly_degree_le_zero (1 : MvPolynomial (Fin r) R)
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    exact (h j (Finset.mem_insert_self j s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma mv_poly_degree_le_finset_sum {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin r) R) {n : ℕ}
    (h : ∀ i ∈ s, mv_poly_degree_le n (f i)) : mv_poly_degree_le n (∑ i ∈ s, f i) := by
  intro μ hμ
  rw [coeff_sum]
  exact Finset.sum_eq_zero fun i hi => h i hi μ hμ

private lemma mv_poly_aeval_degree_le {Φ : Fin r → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) {n : ℕ} {p : MvPolynomial (Fin r) R}
    (hp : mv_poly_degree_le n p) : mv_poly_degree_le n (aeval Φ p) := by
  rw [aeval_def, eval₂_eq']
  refine mv_poly_degree_le_finset_sum _ _ fun d hd => ?_
  have hn : n ≤ d.degree := by
    by_contra hlt
    exact (mem_support_iff.1 hd) (hp d (by omega))
  have H_product_rule : mv_poly_degree_le d.degree (∏ i, Φ i ^ d i) := by
    have := mv_poly_degree_le_finset_prod Finset.univ (fun i => Φ i ^ d i) (fun i => 1 * d i)
      fun i _ => (mv_poly_zero_const_coeff_degree_one (hΦ i)).pow (d i)
    simpa [Finsupp.degree_eq_sum] using this
  simpa using (mv_poly_degree_le_zero (algebraMap R (MvPolynomial (Fin r) R) (p.coeff d))).mul
    (H_product_rule.mono hn)

private lemma congruent_mod_aeval_cong {Φ : Fin r → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) {m : ℕ} {η η' : MvPolynomial (Fin r) R}
    (h : polynomial_truncation_agreement m η η') : polynomial_truncation_agreement m (aeval Φ η) (aeval Φ η') := by
  have hd : mv_poly_degree_le m (η - η') := fun μ hμ => by rw [coeff_sub, h μ hμ, sub_self]
  intro μ hμ
  have := mv_poly_aeval_degree_le hΦ hd μ hμ
  rwa [map_sub, coeff_sub, sub_eq_zero] at this

end combinatorial_structure_probabilistic_independence_bounds_3

section lifting_structure_weighted_triple_approximation
variable {F : Type} [Field F] [NumberField F] {r : ℕ}

omit [NumberField F] in
private lemma constant_coeff_of_lifted_poly (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) :
    constantCoeff (polynomial_evaluation_shift s P) = aeval s P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [polynomial_evaluation_shift]
  | add p q hp hq => simp only [polynomial_evaluation_shift, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp => simp only [polynomial_evaluation_shift, map_mul] at hp ⊢; rw [hp]; simp

private lemma membership_preserved_under_congruence {s : Fin r → 𝓞 F} {m : ℕ} (hm : 1 ≤ m)
    {P P' : MvPolynomial (Fin r) ℤ} (hP : P ∈ kernel_eval_hom s)
    (h : polynomial_truncation_agreement m (polynomial_evaluation_shift s P') (polynomial_evaluation_shift s P)) : P' ∈ kernel_eval_hom s := by
  have h0 := h 0 (by simp; omega)
  change constantCoeff (polynomial_evaluation_shift s P') = constantCoeff (polynomial_evaluation_shift s P) at h0
  rw [constant_coeff_of_lifted_poly, constant_coeff_of_lifted_poly] at h0
  simp only [kernel_eval_hom, RingHom.mem_ker] at hP ⊢
  rw [h0]
  exact hP

private lemma degree_bound_in_finitely_generated_set {m : ℕ} {μ : Fin r →₀ ℕ} (h : μ ∈ finsupp_antidiag_union_upto r m) :
    μ.degree < m := by
  simp only [finsupp_antidiag_union_upto, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_finsuppAntidiag] at h
  obtain ⟨k, ⟨_, hk⟩, hsum, _⟩ := h
  rw [Finsupp.degree_eq_sum, hsum]
  exact hk

private lemma component_le_degree (μ : Fin r →₀ ℕ) (i : Fin r) : μ i ≤ μ.degree := by
  rw [Finsupp.degree_eq_sum]
  exact Finset.single_le_sum (fun j _ => Nat.zero_le (μ j)) (Finset.mem_univ i)

variable (F) in
private lemma house_degree_nonneg : 0 ≤ normalized_log_discriminant_algebraic_number_theory_minkowski F := by
  unfold normalized_log_discriminant_algebraic_number_theory_minkowski
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  have h := Int.one_le_abs (NumberField.discr_ne_zero F)
  rw [← Int.cast_abs]
  exact_mod_cast h

variable (F) in
private lemma house_degree_at_least_two : 2 ≤ approximation_constant F := by
  unfold approximation_constant
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have he : 1 ≤ Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F) := Real.one_le_exp (house_degree_nonneg F)
  have modular_difference_expression_derivative : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
  nlinarith

variable (F) in
private lemma log_le : Real.log (approximation_constant F) ≤ log_three_times_bound_plus_house F := by
  unfold log_three_times_bound_plus_house
  have hc := house_degree_at_least_two F
  have := Real.log_le_log (by linarith) (by linarith : approximation_constant F ≤ 3 * approximation_constant F)
  linarith [house_degree_nonneg F]

variable (F) in
private lemma nonneg_house_function_polynomial_bounds_3 : 0 ≤ log_three_times_bound_plus_house F := by
  have := Real.log_nonneg (by linarith [house_degree_at_least_two F] : (1 : ℝ) ≤ approximation_constant F)
  linarith [log_le F]

variable (F) in
private lemma log_nonneg_2 : 0 ≤ Real.log (house_bound_algebraic_number_theory_minkowski F) := by
  unfold house_bound_algebraic_number_theory_minkowski
  rw [Real.log_exp]
  positivity

variable (F) in
private lemma dual_prop_three_at_least_two : (2 : ℝ) ≤ scaled_convolution_partition_identity F := by
  unfold scaled_convolution_partition_identity
  push_cast
  linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (Nat.clog 2 (finrank ℚ F) : ℝ))]

private lemma eight_pow_m_le_exp_3m (m : ℕ) : (8 : ℝ) ^ m ≤ Real.exp (3 * m) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (8 : ℝ) ^ m = 2 ^ (3 * m) := by rw [pow_mul]; norm_num
    _ ≤ Real.exp 1 ^ (3 * m) := pow_le_pow_left₀ (by norm_num) h2 _
    _ = Real.exp (3 * m) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf

private lemma exp_sum_le_exp_max {a b H : ℝ} (ha : a ≤ H - 1) (hb : b ≤ H - 1) :
    Real.exp a + Real.exp b ≤ Real.exp H := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hH : Real.exp H = Real.exp (H - 1) * Real.exp 1 := by rw [← Real.exp_add]; ring_nf
  have h1 := Real.exp_le_exp.2 ha
  have h3 := Real.exp_le_exp.2 hb
  have h4 := Real.exp_pos (H - 1)
  nlinarith

end lifting_structure_weighted_triple_approximation

theorem prop_implication_i_algebraic_number_theory_minkowski_2 : prop_implication_i_algebraic_number_theory_minkowski_3 := by
  intro h_nilpotent_2 hlift hnormal hinv hshift horder F _ _ r m s i₁ i₂ ℓ Λ δ hs h12 hδ h_comp_witness h_shift_bound_11 term_jwlihk
  obtain ⟨nonneg_l, ell_r_le_ell_r, size_bound_2⟩ := hs.size
  have poly_bounds_2 := nonneg_house_function_polynomial_bounds_3 F
  have hbl := log_nonneg_2 F
  have eigenvalue_equation_for_P_e := dual_prop_three_at_least_two F
  have hr1 : (1 : ℝ) ≤ r := by
    have : 1 ≤ r := Nat.one_le_iff_ne_zero.2 fun h => by subst h; exact i₁.elim0
    exact_mod_cast this
  have r_le_lambda : (r : ℝ) ≤ Λ := by linarith
  have h_log_bound_24 : log_three_times_bound_plus_house F ≤ Λ := by linarith
  have ell_le_lambda : ℓ ≤ Λ := by
    have := mul_le_mul_of_nonneg_left hr1 nonneg_l
    linarith
  have h_norm_nonzero : 0 ≤ Λ := by linarith
  have l_pos : 0 ≤ Λ + scaled_convolution_partition_identity F := by linarith
  have h_alg_indep_apply : 0 ≤ 500 * ((m : ℝ) + 1) ^ 5 * (Λ + scaled_convolution_partition_identity F) := mul_nonneg (by positivity) l_pos
  have h_e_eq_zero : (0 : ℝ) ≤ m ^ 5 * log_three_times_bound_plus_house F + 40 * m ^ 4 * (r + scaled_convolution_partition_identity F) * (r + 1) ^ m :=
    add_nonneg (mul_nonneg (by positivity) poly_bounds_2) (by positivity)
  have house_one_le_one_house_function_and_theta_polynomials : house ((1 : 𝓞 F) : F) = 1 := by simpa using house_intCast (K := F) 1
  by_cases hm : m < 2
  · have h_eps_expansion : finsupp_antidiag_union_upto r m = ∅ := by
      unfold finsupp_antidiag_union_upto
      rw [Finset.Ico_eq_empty_of_le (by omega : m ≤ 1), Finset.biUnion_empty]
    refine ⟨⟨X, ⟨X, fun i => ⟨constantCoeff_X _ i, constantCoeff_X _ i⟩, fun η => ?_⟩,
      fun _ => 0, ?_, fun _ => 1, fun _ => ⟨one_ne_zero, ?_⟩, fun _ => 0, ?_, ?_, ?_⟩⟩
    · simp only [aeval_X_left_apply]
      exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    · rw [h_eps_expansion]
      simp
    · rw [house_one_le_one_house_function_and_theta_polynomials]
      exact Real.one_le_exp h_alg_indep_apply
    · simp [h_eps_expansion]
    · simp [h_eps_expansion]
    · rw [h_eps_expansion, Finset.sum_empty]
      exact h_e_eq_zero
  have exponential_inverse_for_level_two : 2 ≤ m := by omega
  have hM : (2 : ℝ) ≤ m := by exact_mod_cast exponential_inverse_for_level_two
  have hM1 : (1 : ℝ) ≤ m := by linarith
  have hsurj : Function.Surjective (tensor_table_evaluate s) := fun x => by
    obtain ⟨c, hc, _⟩ := hs.rho_def.lift x
    exact ⟨c, hc⟩
  have h_diag_bound_2 : δ ^ m ^ 3 ≠ 0 := pow_ne_zero _ hδ
  have applied_bound := h_nilpotent_2 F r m s δ hsurj h_shift_bound_11
  have h_house_bound_17 : house ((δ ^ m ^ 3 : 𝓞 F) : F) ≤ Real.exp (m ^ 3 * log_three_times_bound_plus_house F) := by
    have hc : ((δ ^ m ^ 3 : 𝓞 F) : F) = (δ : F) ^ m ^ 3 := by push_cast; rfl
    rw [hc, house_pow]
    calc house (δ : F) ^ m ^ 3 ≤ Real.exp (log_three_times_bound_plus_house F) ^ m ^ 3 :=
          pow_le_pow_left₀ (house_nonneg _) h_comp_witness _
      _ = Real.exp (m ^ 3 * log_three_times_bound_plus_house F) := by rw [← Real.exp_nat_mul]; push_cast; rfl
  have house_degree_ge_two := house_degree_at_least_two F
  have h_log_le_2 := log_le F
  have h_log_nonneg_33 : 0 ≤ Real.log (approximation_constant F) := Real.log_nonneg (by linarith)
  obtain ⟨β, h_degree_bound_31⟩ : ∃ β : ℝ, β = Real.log (approximation_constant F) + m ^ 3 * log_three_times_bound_plus_house F := ⟨_, rfl⟩
  obtain ⟨A, ha_def_2⟩ : ∃ A : ℝ, A = ℓ + 3 * β + 3 * m * (r + 3) := ⟨_, rfl⟩
  have cubic_log_bound : 0 ≤ (m : ℝ) ^ 3 * log_three_times_bound_plus_house F := mul_nonneg (by positivity) poly_bounds_2
  have beta_ne_zero : 0 ≤ β := by rw [h_degree_bound_31]; linarith
  have beta_le_a : β ≤ A := by
    rw [ha_def_2]
    have : (0 : ℝ) ≤ 3 * m * (r + 3) := by positivity
    linarith
  have h_poly_coeff_nonneg : 0 ≤ A := by linarith
  have h_house_bound_3 : approximation_constant F * house ((δ ^ m ^ 3 : 𝓞 F) : F) ≤ Real.exp β := by
    rw [h_degree_bound_31, Real.exp_add, Real.exp_log (by linarith)]
    exact mul_le_mul_of_nonneg_left h_house_bound_17 (by linarith)
  obtain ⟨NF⟩ := hnormal F r m s i₁ i₂ (δ ^ m ^ 3) β A exponential_inverse_for_level_two h12 h_diag_bound_2 applied_bound term_jwlihk h_house_bound_3 beta_le_a
  obtain ⟨Φ, hΦ⟩ := hinv (𝓞 F) r m i₁ NF.a NF.h NF.first.1 fun i => (NF.truncation_degree_bound i).1
  have h_approx_cond_3 := hshift F r m s i₁ i₂ ℓ β A NF Φ (δ ^ m ^ 3) h12 nonneg_l beta_ne_zero ha_def_2.ge hΦ h_diag_bound_2 applied_bound h_house_bound_3
  obtain ⟨⟨rank, h_rank_2, hrank⟩, hsum, hcard, hpure⟩ := horder r m i₁ i₂
  have phi_zero : ∀ i, constantCoeff (Φ i) = 0 := fun i => (hΦ.1 i).1
  have hM3 : (m : ℝ) ≤ (m : ℝ) ^ 3 := by
    simpa using pow_le_pow_right₀ hM1 (by norm_num : 1 ≤ 3)
  have hmono : ∀ k ≤ 5, (m : ℝ) ^ k * (Λ + scaled_convolution_partition_identity F) ≤ (m : ℝ) ^ 5 * (Λ + scaled_convolution_partition_identity F) :=
    fun k hk => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM1 hk) l_pos
  have hA : A ≤ 15 * (m : ℝ) ^ 3 * (Λ + scaled_convolution_partition_identity F) := by
    have p1 : (m : ℝ) ^ 3 * log_three_times_bound_plus_house F ≤ (m : ℝ) ^ 3 * Λ :=
      mul_le_mul_of_nonneg_left h_log_bound_24 (by positivity)
    have p2 : (m : ℝ) * r ≤ m * Λ := mul_le_mul_of_nonneg_left r_le_lambda (by positivity)
    have pow_four_le_two_pow : (m : ℝ) * Λ ≤ m ^ 3 * Λ := mul_le_mul_of_nonneg_right hM3 h_norm_nonzero
    have ad_H_is_diagonalizable : Λ ≤ (m : ℝ) ^ 3 * Λ := le_mul_of_one_le_left h_norm_nonzero (one_le_pow₀ hM1)
    have prime_bound_3 : (m : ℝ) ^ 3 * 2 ≤ m ^ 3 * (Λ + scaled_convolution_partition_identity F) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have power_eight_le_two_pow : 0 ≤ (m : ℝ) ^ 3 * scaled_convolution_partition_identity F := by positivity
    rw [ha_def_2, h_degree_bound_31]
    linarith
  have h_height_lower_bound_2 : 500 * (m : ℝ) ^ 5 * (Λ + scaled_convolution_partition_identity F) ≤ 500 * ((m : ℝ) + 1) ^ 5 * (Λ + scaled_convolution_partition_identity F) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) 5) (by norm_num)) l_pos
  have h_bound_46 : (2 : ℝ) ≤ (m : ℝ) ^ 5 * (Λ + scaled_convolution_partition_identity F) := by
    have := hmono 0 (by norm_num)
    simp only [pow_zero, one_mul] at this
    linarith
  have h_r_in_l : (m : ℝ) ^ 3 * (r + scaled_convolution_partition_identity F) ≤ (m : ℝ) ^ 3 * (Λ + scaled_convolution_partition_identity F) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  obtain ⟨wt, hwt⟩ : ∃ wt : (Fin r →₀ ℕ) → ℝ, ∀ μ, wt μ = 30 * (m : ℝ) ^ 3 * (r + scaled_convolution_partition_identity F) +
      (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * log_three_times_bound_plus_house F else 0) + 3 * m + ℓ * μ.degree -
        ((μ i₁ : ℝ) - μ i₂) * A := ⟨_, fun _ => rfl⟩
  refine ⟨⟨Φ, ⟨_, hΦ⟩, rank, h_rank_2, fun μ => if μ.degree = μ i₁ then δ ^ m ^ 3 else 1, ?_, wt,
    ?_, ?_, ?_⟩⟩
  · intro μ
    split_ifs
    · refine ⟨h_diag_bound_2, h_house_bound_17.trans (Real.exp_le_exp.2 ?_)⟩
      have := hmono 3 (by norm_num)
      have : (m : ℝ) ^ 3 * log_three_times_bound_plus_house F ≤ (m : ℝ) ^ 3 * (Λ + scaled_convolution_partition_identity F) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    · exact ⟨one_ne_zero, by rw [house_one_le_one_house_function_and_theta_polynomials]; exact Real.one_le_exp h_alg_indep_apply⟩
  · intro μ hμ
    have hD : (μ.degree : ℝ) ≤ m := by exact_mod_cast (degree_bound_in_finitely_generated_set hμ).le
    have imaginary_part_inequality : (μ i₁ : ℝ) ≤ μ.degree := by exact_mod_cast component_le_degree μ i₁
    have main_implication_one_holds_number_theoretic_transfer : (μ i₂ : ℝ) ≤ μ.degree := by exact_mod_cast component_le_degree μ i₂
    have hp : 0 ≤ (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * log_three_times_bound_plus_house F else 0) ∧
        (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * log_three_times_bound_plus_house F else 0) ≤
          (m : ℝ) ^ 3 * log_three_times_bound_plus_house F := by
      split_ifs
      · exact ⟨cubic_log_bound, le_rfl⟩
      · exact ⟨le_rfl, cubic_log_bound⟩
    have e1 : ℓ * μ.degree ≤ Λ * m := mul_le_mul ell_le_lambda hD (Nat.cast_nonneg _) h_norm_nonzero
    have e2 : 0 ≤ ℓ * μ.degree := mul_nonneg nonneg_l (Nat.cast_nonneg _)
    have g_inverse_lipschitz : (μ i₂ : ℝ) * A ≤ m * A := mul_le_mul_of_nonneg_right (main_implication_one_holds_number_theoretic_transfer.trans hD) h_poly_coeff_nonneg
    have eventually_property_c_at_top : 0 ≤ (μ i₂ : ℝ) * A := mul_nonneg (Nat.cast_nonneg _) h_poly_coeff_nonneg
    have bounded_height_and_index_main_implication : (μ i₁ : ℝ) * A ≤ m * A := mul_le_mul_of_nonneg_right (imaginary_part_inequality.trans hD) h_poly_coeff_nonneg
    have nonzero_weight_existence_main_implication_chains_2 : 0 ≤ (μ i₁ : ℝ) * A := mul_nonneg (Nat.cast_nonneg _) h_poly_coeff_nonneg
    have h_weight_2 : (m : ℝ) * A ≤ m * (15 * (m : ℝ) ^ 3 * (Λ + scaled_convolution_partition_identity F)) :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    have opaque_ten_hypothesis_implication_chain : (m : ℝ) ^ 3 * log_three_times_bound_plus_house F ≤ (m : ℝ) ^ 3 * (Λ + scaled_convolution_partition_identity F) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have bilinear_vanishing_main_implication : (m : ℝ) * 2 ≤ m * (Λ + scaled_convolution_partition_identity F) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant : Λ * m ≤ m * (Λ + scaled_convolution_partition_identity F) := by
      have : 0 ≤ (m : ℝ) * scaled_convolution_partition_identity F := by positivity
      linarith
    have h_block_one : 0 ≤ 30 * (m : ℝ) ^ 3 * (r + scaled_convolution_partition_identity F) := by positivity
    have h1 := hmono 1 (by norm_num)
    have h3 := hmono 3 (by norm_num)
    have h4 := hmono 4 (by norm_num)
    rw [hwt μ, abs_le]
    constructor <;> linarith
  · intro μ hμ n
    have total_coeff_degree := degree_bound_in_finitely_generated_set hμ
    obtain ⟨P, laurent_bound, h_poly_prop, h_realizable, h_subset_span⟩ := h_approx_cond_3 μ hμ n
    have hc0 : 0 ≤ (if μ.degree = μ i₁ then house ((δ ^ m ^ 3 : 𝓞 F) : F) else 1) := by
      split_ifs
      · exact house_nonneg _
      · exact zero_le_one
    have hc : (if μ.degree = μ i₁ then house ((δ ^ m ^ 3 : 𝓞 F) : F) else 1) ≤
        Real.exp (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * log_three_times_bound_plus_house F else 0) := by
      split_ifs
      · exact h_house_bound_17
      · simp
    obtain ⟨P', h_lift_result_5, valuation_bound_3⟩ := hlift F r m s ℓ Λ _ hs
      (add_nonneg (mul_nonneg (abs_nonneg _) (mul_nonneg (mul_nonneg hc0 (by positivity))
        (Real.exp_pos _).le)) (Real.exp_pos _).le) P h_subset_span
    refine ⟨P', membership_preserved_under_congruence (by omega) laurent_bound h_lift_result_5, ?_, ?_, ?_⟩
    · rw [congruent_mod_aeval_cong phi_zero h_lift_result_5 μ total_coeff_degree]
      exact h_poly_prop
    · intro ν hν hlt
      rw [congruent_mod_aeval_cong phi_zero h_lift_result_5 ν (degree_bound_in_finitely_generated_set hν)]
      refine h_realizable ν hν ?_ ?_
      · rintro rfl
        exact lt_irrefl _ hlt
      · intro hE
        exact absurd hlt (not_lt.2 (hrank μ hμ ν hν hE).le)
    · refine ⟨valuation_bound_3.1, fun ν => (valuation_bound_3.2 ν).trans ?_⟩
      have key : Real.exp (30 * m ^ 3 * (r + scaled_convolution_partition_identity F)) *
          ((if μ.degree = μ i₁ then house ((δ ^ m ^ 3 : 𝓞 F) : F) else 1) * 8 ^ m *
            Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A)) ≤ Real.exp (wt μ) := by
        have e : wt μ = 30 * (m : ℝ) ^ 3 * (r + scaled_convolution_partition_identity F) +
            ((if μ.degree = μ i₁ then (m : ℝ) ^ 3 * log_three_times_bound_plus_house F else 0) +
              (3 * m + (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A))) := by rw [hwt μ]; ring
        rw [e, Real.exp_add, Real.exp_add, Real.exp_add, mul_assoc _ (8 ^ m)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hc (mul_le_mul_of_nonneg_right
          (eight_pow_m_le_exp_3m m) (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le)
          (Real.exp_pos _).le
      have first_map_eq : 30 * (m : ℝ) ^ 3 * (r + scaled_convolution_partition_identity F) + 6 * m ^ 2 * A ≤
          500 * ((m : ℝ) + 1) ^ 5 * (Λ + scaled_convolution_partition_identity F) - 1 := by
        have f1 : 6 * (m : ℝ) ^ 2 * A ≤ 6 * m ^ 2 * (15 * (m : ℝ) ^ 3 * (Λ + scaled_convolution_partition_identity F)) :=
          mul_le_mul_of_nonneg_left hA (by positivity)
        have h3 := hmono 3 (by norm_num)
        linarith
      have h_second_in_k0 : 200 * (m : ℝ) ^ 3 * Λ ≤ 500 * ((m : ℝ) + 1) ^ 5 * (Λ + scaled_convolution_partition_identity F) - 1 := by
        have h3 := hmono 3 (by norm_num)
        have : (m : ℝ) ^ 3 * Λ ≤ (m : ℝ) ^ 3 * (Λ + scaled_convolution_partition_identity F) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      calc Real.exp (30 * m ^ 3 * (r + scaled_convolution_partition_identity F)) * (|(n : ℝ)| *
            ((if μ.degree = μ i₁ then house ((δ ^ m ^ 3 : 𝓞 F) : F) else 1) * 8 ^ m *
              Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A)) + Real.exp (6 * m ^ 2 * A)) +
            Real.exp (200 * m ^ 3 * Λ)
          = |(n : ℝ)| * (Real.exp (30 * m ^ 3 * (r + scaled_convolution_partition_identity F)) *
            ((if μ.degree = μ i₁ then house ((δ ^ m ^ 3 : 𝓞 F) : F) else 1) * 8 ^ m *
              Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A))) +
            (Real.exp (30 * m ^ 3 * (r + scaled_convolution_partition_identity F) + 6 * m ^ 2 * A) +
              Real.exp (200 * m ^ 3 * Λ)) := by rw [Real.exp_add]; ring
        _ ≤ |(n : ℝ)| * Real.exp (wt μ) + Real.exp (500 * ((m : ℝ) + 1) ^ 5 * (Λ + scaled_convolution_partition_identity F)) :=
          add_le_add (mul_le_mul_of_nonneg_left key (abs_nonneg _))
            (exp_sum_le_exp_max first_map_eq h_second_in_k0)
  · have log_height_bound_2 : ∀ μ ∈ finsupp_antidiag_union_upto r m, ((m : ℝ) - μ.degree) * (wt μ - ℓ * μ.degree) =
        ((m : ℝ) - μ.degree) * (30 * (m : ℝ) ^ 3 * (r + scaled_convolution_partition_identity F) + 3 * m) +
          ((m : ℝ) - μ.degree) * (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * log_three_times_bound_plus_house F else 0) -
          A * (((m : ℝ) - μ.degree) * ((μ i₁ : ℝ) - μ i₂)) := fun μ _ => by rw [hwt μ]; ring
    rw [Finset.sum_congr rfl log_height_bound_2, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hsum, mul_zero, sub_zero]
    have h1 : ∑ μ ∈ finsupp_antidiag_union_upto r m, ((m : ℝ) - μ.degree) * (30 * (m : ℝ) ^ 3 * (r + scaled_convolution_partition_identity F) + 3 * m) ≤
        ∑ μ ∈ finsupp_antidiag_union_upto r m, (m : ℝ) * (30 * (m : ℝ) ^ 3 * (r + scaled_convolution_partition_identity F) + 3 * m) :=
      Finset.sum_le_sum fun μ _ => mul_le_mul_of_nonneg_right
        (by linarith [(Nat.cast_nonneg μ.degree : (0 : ℝ) ≤ _)]) (by positivity)
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : ∑ μ ∈ finsupp_antidiag_union_upto r m, ((m : ℝ) - μ.degree) *
          (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * log_three_times_bound_plus_house F else 0) ≤
        ∑ μ ∈ (finsupp_antidiag_union_upto r m).filter (fun μ => μ.degree = μ i₁),
          (m : ℝ) * ((m : ℝ) ^ 3 * log_three_times_bound_plus_house F) := by
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun μ _ => ?_
      split_ifs
      · exact mul_le_mul_of_nonneg_right
          (by linarith [(Nat.cast_nonneg μ.degree : (0 : ℝ) ≤ _)]) cubic_log_bound
      · simp
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    have h_card_bound_31 : ((finsupp_antidiag_union_upto r m).card : ℝ) ≤ ((r : ℝ) + 1) ^ m := by exact_mod_cast hcard
    have h_card_le_m : (((finsupp_antidiag_union_upto r m).filter fun μ => μ.degree = μ i₁).card : ℝ) ≤ m := by
      exact_mod_cast hpure
    have hT : (2 : ℝ) ≤ r + scaled_convolution_partition_identity F := by linarith
    have matrix_right_inverse := mul_le_mul_of_nonneg_right h_card_bound_31
      (by positivity : (0 : ℝ) ≤ (m : ℝ) * (30 * (m : ℝ) ^ 3 * (r + scaled_convolution_partition_identity F) + 3 * m))
    have matrix_left_inverse : (m : ℝ) * (30 * (m : ℝ) ^ 3 * (r + scaled_convolution_partition_identity F) + 3 * m) ≤
        40 * m ^ 4 * (r + scaled_convolution_partition_identity F) := by
      have f1 : (m : ℝ) ^ 2 ≤ m ^ 4 := pow_le_pow_right₀ hM1 (by norm_num)
      have f2 : (m : ℝ) ^ 4 * 2 ≤ m ^ 4 * (r + scaled_convolution_partition_identity F) :=
        mul_le_mul_of_nonneg_left hT (by positivity)
      have l_fixes_vector_c : (0 : ℝ) ≤ (m : ℝ) ^ 4 := by positivity
      linarith
    have unit_shift_lemma := mul_le_mul_of_nonneg_left matrix_left_inverse (by positivity : (0 : ℝ) ≤ ((r : ℝ) + 1) ^ m)
    have pair_four_eq_neg_2 := mul_le_mul_of_nonneg_right h_card_le_m
      (mul_nonneg (by positivity) cubic_log_bound : (0 : ℝ) ≤ (m : ℝ) * ((m : ℝ) ^ 3 * log_three_times_bound_plus_house F))
    linarith

end bounded_height_framework.algebraic_number_theory_minkowski
