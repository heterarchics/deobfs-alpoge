import Proofs.conjugate_approximation

noncomputable section

namespace bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property

open bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions Polynomial Filter Topology Finset

theorem cesaro_mean_unit_circle {z : ℂ} (hz : ‖z‖ = 1) :
    Tendsto (fun M : ℕ => (M : ℝ)⁻¹ • ∑ m ∈ range M, z ^ m) atTop
      (𝓝 (if z = 1 then 1 else 0)) := by
  split_ifs with h
  · subst h
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with M hM
    have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
    simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one, Complex.real_smul]
    push_cast
    rw [inv_mul_cancel₀ (by exact_mod_cast hM')]
  · have hb : ∀ M : ℕ, ‖∑ m ∈ range M, z ^ m‖ ≤ 2 / ‖z - 1‖ := by
      intro M
      rw [geom_sum_eq h, norm_div]
      gcongr
      calc ‖z ^ M - 1‖ ≤ ‖z ^ M‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_pow, hz]; norm_num
    refine squeeze_zero_norm (a := fun M : ℕ => (M : ℝ)⁻¹ * (2 / ‖z - 1‖)) (fun M => ?_) ?_
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left (hb M) (by positivity)
    · simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (2 / ‖z - 1‖)

theorem cesaro_mean_finite_sum_unit_powers {ι : Type*} (t : Finset ι) (c z : ι → ℂ)
    (hz : ∀ i ∈ t, ‖z i‖ = 1) :
    Tendsto (fun M : ℕ => (M : ℝ)⁻¹ • ∑ m ∈ range M, ∑ i ∈ t, c i * z i ^ m) atTop
      (𝓝 (∑ i ∈ t, if z i = 1 then c i else 0)) := by
  have h : ∀ M : ℕ, (M : ℝ)⁻¹ • ∑ m ∈ range M, ∑ i ∈ t, c i * z i ^ m =
      ∑ i ∈ t, c i * ((M : ℝ)⁻¹ • ∑ m ∈ range M, z i ^ m) := by
    intro M
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, mul_smul_comm]
  simp_rw [h]
  refine tendsto_finsetSum _ fun i hi => ?_
  have := (cesaro_mean_unit_circle (hz i hi)).const_mul (c i)
  convert this using 2
  split_ifs <;> simp

theorem polynomial_eval_over_power_limit {P : ℂ[X]} {e : ℕ} (h : P.natDegree ≤ e) :
    Tendsto (fun m : ℕ => P.eval (m : ℂ) / (m : ℂ) ^ e) atTop (𝓝 (P.coeff e)) := by
  have hsum : Tendsto (fun m : ℕ => ∑ j ∈ range (e + 1), P.coeff j * ((m : ℂ)⁻¹) ^ (e - j))
      atTop (𝓝 (∑ j ∈ range (e + 1), P.coeff j * (0 : ℂ) ^ (e - j))) :=
    tendsto_finsetSum _ fun j _ => (tendsto_inv_atTop_nhds_zero_nat.pow _).const_mul _
  have complex_sign_to_zmod2 : ∑ j ∈ range (e + 1), P.coeff j * (0 : ℂ) ^ (e - j) = P.coeff e := by
    rw [Finset.sum_eq_single e]
    · simp
    · intro j hj kernel_nonzero
      have : e - j ≠ 0 := by have := Finset.mem_range.mp hj; omega
      simp [zero_pow this]
    · intro he
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self e)) he
  rw [complex_sign_to_zmod2] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with m hm
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le h), Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have poly_subst_rename : j ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsplit : (m : ℂ) ^ e = (m : ℂ) ^ j * (m : ℂ) ^ (e - j) := by
    rw [← pow_add, Nat.add_sub_cancel' poly_subst_rename]
  rw [inv_pow, mul_div_assoc, hsplit, div_mul_eq_div_div, div_self (pow_ne_zero _ hm'), one_div]

theorem polynomial_times_geometric_over_power_limit {P : ℂ[X]} {z : ℂ} (hz : ‖z‖ < 1) (e : ℕ) :
    Tendsto (fun m : ℕ => P.eval (m : ℂ) * z ^ m / (m : ℂ) ^ e) atTop (𝓝 0) := by
  have h1 : Tendsto (fun m : ℕ => P.eval (m : ℂ) * z ^ m) atTop (𝓝 0) := by
    have exp_nilpotent_intertiner : ∀ m : ℕ, P.eval (m : ℂ) * z ^ m =
        ∑ j ∈ range (P.natDegree + 1), P.coeff j * ((m : ℂ) ^ j * z ^ m) := by
      intro m
      rw [eval_eq_sum_range, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [exp_nilpotent_intertiner]
    rw [show (0 : ℂ) = ∑ j ∈ range (P.natDegree + 1), P.coeff j * 0 by simp]
    refine tendsto_finsetSum _ fun j _ => Tendsto.const_mul _ ?_
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have := tendsto_pow_const_mul_const_pow_of_abs_lt_one j
      (r := ‖z‖) (by rwa [abs_of_nonneg (norm_nonneg z)])
    simpa [norm_mul, norm_pow, Complex.norm_natCast] using this
  refine squeeze_zero_norm' ?_ (tendsto_zero_iff_norm_tendsto_zero.mp h1)
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [norm_div]
  apply div_le_self (norm_nonneg _)
  rw [norm_pow, Complex.norm_natCast]
  exact one_le_pow₀ (by exact_mod_cast hm)

theorem exponential_diophantine_degree_bound {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}
    (hinj : Function.Injective β) (hβ : ∀ i, β i ≠ 0) (hQ : ∀ i, Q i ≠ 0)
    (finrank_eq_3 : ∀ m : ℕ, (weighted_polynomial_eval_sum β Q m).im = 0) (hs : 0 < s) (neg_dominant_case : ¬some_negative_dominant β Q) :
    ∃ i, β i = (max_abs_char_root β : ℂ) ∧ (Q i).natDegree = max_polynomial_degree β Q := by
  obtain ⟨ρ, h_rho_def_3⟩ : ∃ ρ, max_abs_char_root β = ρ := ⟨_, rfl⟩
  obtain ⟨e, euler_eval_def⟩ : ∃ e, max_polynomial_degree β Q = e := ⟨_, rfl⟩
  rw [h_rho_def_3, euler_eval_def]
  have hle : ∀ i, ‖β i‖ ≤ ρ := fun i => by
    rw [← h_rho_def_3, max_abs_char_root]
    have := Finset.le_sup (f := fun i => ‖β i‖₊) (Finset.mem_univ i)
    calc ‖β i‖ = ((‖β i‖₊ : NNReal) : ℝ) := (coe_nnnorm _).symm
      _ ≤ _ := NNReal.coe_le_coe.mpr this
  obtain ⟨i0, -, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ := Finset.exists_mem_eq_sup Finset.univ
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hs⟩⟩) fun i => ‖β i‖₊
  have beta_norm_eq_rho : ‖β i0‖ = ρ := by
    rw [← h_rho_def_3, max_abs_char_root, kernel_preservation_bounded_height_polynomials_and_eigenform_exi, coe_nnnorm]
  have hρ : 0 < ρ := beta_norm_eq_rho ▸ norm_pos_iff.mpr (hβ i0)
  have rho_le_bound_2 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have hD : dominant_roots_indices β = Finset.univ.filter fun i => ‖β i‖ = ρ := by
    rw [dominant_roots_indices, h_rho_def_3]
  have hmem : ∀ i, i ∈ dominant_roots_indices β ↔ ‖β i‖ = ρ := fun i => by
    rw [hD, Finset.mem_filter]
    exact and_iff_right (Finset.mem_univ i)
  obtain ⟨ring_int_embedding, h_mem_eq_sup, hj0⟩ := Finset.exists_mem_eq_sup (dominant_roots_indices β)
    ⟨i0, (hmem i0).mpr beta_norm_eq_rho⟩ fun i => (Q i).natDegree
  have he0 : (Q ring_int_embedding).natDegree = e := by
    rw [← hj0, ← euler_eval_def, max_polynomial_degree]
  have total_coeff_degree : ∀ i ∈ dominant_roots_indices β, (Q i).natDegree ≤ e := fun i hi => by
    rw [← euler_eval_def, max_polynomial_degree]
    exact Finset.le_sup (f := fun i => (Q i).natDegree) hi
  obtain ⟨ω, hω⟩ : ∃ ω : Fin s → ℂ, ∀ i, ω i = β i / ρ := ⟨_, fun _ => rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : Fin s → ℂ, ∀ i, c i = (Q i).coeff e := ⟨_, fun _ => rfl⟩
  obtain ⟨S, h_s_def_3⟩ : ∃ S : ℕ → ℂ, ∀ m, S m = ∑ i ∈ dominant_roots_indices β, c i * ω i ^ m :=
    ⟨_, fun _ => rfl⟩
  have norm_omega_eq : ∀ i, ‖ω i‖ = ‖β i‖ / ρ := fun i => by
    rw [hω, norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  have omega_bound : ∀ i ∈ dominant_roots_indices β, ‖ω i‖ = 1 := fun i hi => by
    rw [norm_omega_eq, (hmem i).mp hi, div_self hρ.ne']
  have omega2_eq : ∀ i ∉ dominant_roots_indices β, ‖ω i‖ < 1 := fun i hi => by
    rw [norm_omega_eq, div_lt_one hρ]
    exact lt_of_le_of_ne (hle i) fun h => hi ((hmem i).mpr h)
  have h_beta_power_eq : ∀ i m, β i ^ m = (ρ : ℂ) ^ m * ω i ^ m := fun i m => by
    rw [← mul_pow, hω]
    congr 1
    field_simp
  have hS : ∀ m : ℕ, leading_coeff_dominant_sum β Q m = ρ ^ m * (S m).re := by
    intro m
    have h : ∑ i ∈ dominant_roots_indices β, (Q i).coeff e * β i ^ m = ((ρ ^ m : ℝ) : ℂ) * S m := by
      rw [h_s_def_3, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [h_beta_power_eq, hc]
      push_cast
      ring
    rw [leading_coeff_dominant_sum, euler_eval_def, h, Complex.re_ofReal_mul]
  have hasFDeriv_re_of_hasDerivAt : ∀ m : ℕ, 0 ≤ (S m).re := by
    intro m
    have h0 : 0 ≤ leading_coeff_dominant_sum β Q m := not_lt.mp fun h => neg_dominant_case ⟨m, h⟩
    rw [hS] at h0
    exact (mul_nonneg_iff_of_pos_left (pow_pos hρ m)).mp h0
  have imaginary_zero : ∀ m : ℕ, (∑ i, (Q i).eval (m : ℂ) * ω i ^ m / (m : ℂ) ^ e).im = 0 := by
    intro m
    have h : ∑ i, (Q i).eval (m : ℂ) * ω i ^ m / (m : ℂ) ^ e =
        weighted_polynomial_eval_sum β Q m / (((m : ℝ) ^ e * ρ ^ m : ℝ) : ℂ) := by
      rw [weighted_polynomial_eval_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [h_beta_power_eq, show (Q i).eval (m : ℂ) * ((ρ : ℂ) ^ m * ω i ^ m) =
        (Q i).eval (m : ℂ) * ω i ^ m * (ρ : ℂ) ^ m by ring]
      push_cast
      rw [mul_div_mul_right _ _ (pow_ne_zero m rho_le_bound_2)]
    rw [h, Complex.div_ofReal_im, finrank_eq_3 m, zero_div]
  have hdiff : Tendsto (fun m : ℕ => ∑ i, ((Q i).eval (m : ℂ) * ω i ^ m / (m : ℂ) ^ e -
      if i ∈ dominant_roots_indices β then c i * ω i ^ m else 0)) atTop (𝓝 0) := by
    rw [show (0 : ℂ) = ∑ _i : Fin s, (0 : ℂ) by simp]
    refine tendsto_finsetSum _ fun i _ => ?_
    split_ifs with hi
    · have h1 := (polynomial_eval_over_power_limit (total_coeff_degree i hi)).sub_const (c i)
      rw [← hc, sub_self] at h1
      rw [tendsto_zero_iff_norm_tendsto_zero] at h1 ⊢
      refine h1.congr fun m => ?_
      rw [show (Q i).eval (m : ℂ) * ω i ^ m / (m : ℂ) ^ e - c i * ω i ^ m =
        ((Q i).eval (m : ℂ) / (m : ℂ) ^ e - c i) * ω i ^ m by ring, norm_mul, norm_pow,
        omega_bound i hi, one_pow, mul_one]
    · simpa using polynomial_times_geometric_over_power_limit (P := Q i) (omega2_eq i hi) e
  have hasFDeriv_im_of_hasDerivAt : Tendsto (fun m : ℕ => (S m).im) atTop (𝓝 0) := by
    have h := ((Complex.continuous_im.tendsto 0).comp hdiff).neg
    rw [Complex.zero_im, neg_zero] at h
    refine h.congr fun m => ?_
    rw [Function.comp_apply, Finset.sum_sub_distrib, Complex.sub_im, imaginary_zero m, zero_sub,
      neg_neg, Finset.sum_ite_mem, Finset.univ_inter, h_s_def_3]
  have key : ∃ i, β i = (ρ : ℂ) ∧ c i ≠ 0 := by
    by_contra hno
    have hA : Tendsto (fun M : ℕ => (M : ℝ)⁻¹ • ∑ m ∈ range M, S m) atTop (𝓝 0) := by
      have h := cesaro_mean_finite_sum_unit_powers (dominant_roots_indices β) c ω omega_bound
      have hz : ∑ i ∈ dominant_roots_indices β, (if ω i = 1 then c i else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        split_ifs with h1
        · rw [hω, div_eq_one_iff_eq rho_le_bound_2] at h1
          exact by_contra fun hci => hno ⟨i, h1, hci⟩
        · rfl
      rw [hz] at h
      simp_rw [h_s_def_3]
      exact h
    have hB : Tendsto (fun M : ℕ => (M : ℝ)⁻¹ * ∑ m ∈ range M, (S m).re) atTop (𝓝 0) := by
      have h := (Complex.continuous_re.tendsto 0).comp hA
      rw [Complex.zero_re] at h
      refine h.congr fun M => ?_
      rw [Function.comp_apply, Complex.real_smul, Complex.re_ofReal_mul, Complex.re_sum]
    have hC : Tendsto (fun M : ℕ => (M : ℝ)⁻¹ * ∑ m ∈ range M, |(S m).im|) atTop (𝓝 0) := by
      have h := hasFDeriv_im_of_hasDerivAt.abs.cesaro
      rwa [abs_zero] at h
    have hN : Tendsto (fun M : ℕ => (M : ℝ)⁻¹ * ∑ m ∈ range M, ‖S m‖) atTop (𝓝 0) := by
      refine squeeze_zero (g := fun M : ℕ => (M : ℝ)⁻¹ * ∑ m ∈ range M, (S m).re +
          (M : ℝ)⁻¹ * ∑ m ∈ range M, |(S m).im|)
        (fun M => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _))
        (fun M => ?_) (by simpa only [add_zero] using hB.add hC)
      rw [← mul_add, ← Finset.sum_add_distrib]
      gcongr with m
      calc ‖S m‖ ≤ |(S m).re| + |(S m).im| := Complex.norm_le_abs_re_add_abs_im _
        _ = (S m).re + |(S m).im| := by rw [abs_of_nonneg (hasFDeriv_re_of_hasDerivAt m)]
    have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ j ∈ dominant_roots_indices β, c j = 0 := by
      intro j hj
      have h_omega_ne_zero : ω j ≠ 0 := by
        intro h
        have h1 := omega_bound j hj
        rw [h, norm_zero] at h1
        exact zero_ne_one h1
      have hlim := cesaro_mean_finite_sum_unit_powers (dominant_roots_indices β) c (fun i => ω i * (ω j)⁻¹)
        (fun i hi => by rw [norm_mul, norm_inv, omega_bound i hi, omega_bound j hj, inv_one, mul_one])
      have complex_sign_to_zmod2 : ∑ i ∈ dominant_roots_indices β, (if ω i * (ω j)⁻¹ = 1 then c i else 0) = c j := by
        rw [Finset.sum_eq_single j]
        · simp [mul_inv_cancel₀ h_omega_ne_zero]
        · intro i _ hij
          rw [ite_eq_right_iff]
          intro h
          refine absurd ?_ hij
          apply hinj
          have h2 : ω i = ω j := by rwa [mul_inv_eq_one₀ h_omega_ne_zero] at h
          rwa [hω, hω, div_left_inj' rho_le_bound_2] at h2
        · intro h
          exact absurd hj h
      rw [complex_sign_to_zmod2] at hlim
      have tendsto_hs : Tendsto (fun M : ℕ => (M : ℝ)⁻¹ • ∑ m ∈ range M,
          ∑ i ∈ dominant_roots_indices β, c i * (ω i * (ω j)⁻¹) ^ m) atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun M => ?_) hN
        rw [norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
        gcongr
        refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun m _ => ?_))
        have h : ∑ i ∈ dominant_roots_indices β, c i * (ω i * (ω j)⁻¹) ^ m = S m * ((ω j)⁻¹) ^ m := by
          rw [h_s_def_3, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_pow]
          ring
        rw [h, norm_mul, norm_pow, norm_inv, omega_bound j hj, inv_one, one_pow, mul_one]
      exact tendsto_nhds_unique hlim tendsto_hs
    have h := house_zero_eq_zero_house_function_and_theta_polynomials ring_int_embedding h_mem_eq_sup
    rw [hc, ← he0] at h
    exact hQ ring_int_embedding (Polynomial.leadingCoeff_eq_zero.mp h)
  obtain ⟨i, h_index_prop_2, hci⟩ := key
  refine ⟨i, h_index_prop_2, le_antisymm (total_coeff_degree i ((hmem i).mpr ?_)) ?_⟩
  · rw [h_index_prop_2, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  · rw [hc] at hci
    exact le_natDegree_of_ne_zero hci

theorem existence_of_maximal_degree_index : existence_of_max_degree_index := by
  intro k H a u _ r _ s β Q group_convolution_form hs neg_dominant_case
  obtain ⟨hinj, hβ, hQ, hu⟩ := group_convolution_form
  refine exponential_diophantine_degree_bound hinj hβ hQ (fun m => ?_) hs neg_dominant_case
  rw [← hu m, Complex.intCast_im]

end bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property
