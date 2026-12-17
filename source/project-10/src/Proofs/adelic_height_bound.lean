import Proofs.algebraic_height_house_bound_3

noncomputable section
namespace bounded_height_framework.F
open NumberField Module bounded_height_framework.height_bound_monomial_system

section
variable {F : Type} [Field F] [NumberField F]

lemma field_nonneg : 0 ≤ discr_log_bound_height_bound_monomial_system F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold discr_log_bound_height_bound_monomial_system
  linarith

lemma adelic_bound_from_places (x : 𝓞 F) (s : ℝ) (hs : 0 ≤ s)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp s) : log_house x ≤ s := by
  have h1 : house (x : F) ≤ Real.exp s := by
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos s).le).2 fun φ => ?_
    have e1 : (canonicalEmbedding F (x : F)) φ = φ (x : F) := by simp
    rw [e1]
    have h2 := h (InfinitePlace.mk φ)
    rwa [InfinitePlace.apply] at h2
  unfold log_house
  rw [Real.log_le_iff_le_exp (by positivity)]
  exact max_le (Real.one_le_exp hs) h1

lemma ideal_absnorm_log_nonneg (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    0 ≤ Real.log (Ideal.absNorm I : ℝ) := by
  apply Real.log_nonneg
  have : Ideal.absNorm I ≠ 0 := fun h => hI (Ideal.absNorm_eq_zero_iff.1 h)
  exact_mod_cast Nat.one_le_iff_ne_zero.2 this

end

theorem main_adelic_theorem : prop_chain_a_minkowski_to_diophantine := by
  unfold prop_chain_a_minkowski_to_diophantine diophantine_approximation_existence_algebraic_height_and_house_bound
  intro h_finite_order_id h_intro_17 h_tower_var F _ _ X B hB hX
  have finrank_pos_2 : (0 : ℝ) < (finrank ℚ F : ℝ) := by exact_mod_cast Module.finrank_pos
  have h_det_ne_zero_5 : (finrank ℚ F : ℝ) ≠ 0 := finrank_pos_2.ne'
  obtain ⟨a', c', h_division_eq, log_height_division_bound⟩ := IsFractionRing.div_surjective (A := 𝓞 F) X
  have hc0 : c' ≠ 0 := nonZeroDivisors.ne_zero h_division_eq
  have matrix_entry_decomp : (a' : F) / (c' : F) = X := log_height_division_bound
  have c_ne_zero_x : (c' : F) ≠ 0 := by exact_mod_cast hc0
  have h_analytic_at : (a' : F) = X * c' := by rw [← matrix_entry_decomp]; field_simp
  have hle : Ideal.span {c'} ≤ Ideal.span {a', c'} := Ideal.span_mono (by simp)
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := (Ideal.dvd_iff_le).2 hle
  have h_span_ne_bot_2 : Ideal.span {c'} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have j_nonzero : J ≠ ⊥ := by
    rintro rfl; rw [Ideal.mul_bot] at left_kernel_of_one_minus_eps; exact h_span_ne_bot_2 left_kernel_of_one_minus_eps
  have h_d_nonempty : Ideal.span {a', c'} ≠ ⊥ := by
    intro h; rw [h, Ideal.bot_mul] at left_kernel_of_one_minus_eps; exact h_span_ne_bot_2 left_kernel_of_one_minus_eps
  have eta_bound_3 : ∀ y ∈ J, ∃ z : 𝓞 F, (z : F) = X * y := by
    intro y hy
    have hmem : a' * y ∈ Ideal.span {c'} := by
      rw [left_kernel_of_one_minus_eps]; exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) hy
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hmem
    refine ⟨z, ?_⟩
    have hz' : (z : F) * c' = a' * y := by exact_mod_cast hz
    apply mul_right_cancel₀ c_ne_zero_x
    rw [hz', h_analytic_at]; ring
  have abs_norm_pos_2 : (0 : ℝ) < (Ideal.absNorm J : ℝ) := by
    have : Ideal.absNorm J ≠ 0 := fun h => j_nonzero (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast Nat.pos_of_ne_zero this
  have h_abs_norm_pos : (0 : ℝ) < (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) := by
    have : Ideal.absNorm (Ideal.span {a', c'}) ≠ 0 := fun h => h_d_nonempty (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast Nat.pos_of_ne_zero this
  obtain ⟨L, hL⟩ : ∃ L : ℝ, Real.log (Ideal.absNorm J : ℝ) = L := ⟨_, rfl⟩
  have l_pos : 0 ≤ L := hL ▸ ideal_absnorm_log_nonneg J j_nonzero
  have h_exp_eq_abs_norm : Real.exp L = (Ideal.absNorm J : ℝ) := by rw [← hL, Real.exp_log abs_norm_pos_2]
  have hnorm : log_abs_norm_algebraic_height_and_house_bound c' = Real.log (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) + L := by
    have h1 : (Ideal.absNorm (Ideal.span {c'}) : ℝ) =
        (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) * (Ideal.absNorm J : ℝ) := by
      rw [left_kernel_of_one_minus_eps, map_mul, Nat.cast_mul]
    rw [Ideal.absNorm_span_singleton] at h1
    unfold log_abs_norm_algebraic_height_and_house_bound
    rw [← hL, ← Real.log_mul h_abs_norm_pos.ne' abs_norm_pos_2.ne', ← h1]
    simp [Nat.cast_natAbs, Int.cast_abs]
  obtain ⟨S, hS⟩ : ∃ S : ℝ,
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w X)) = S := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hS ▸ Finset.sum_nonneg fun w _ =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_max_left _ _))
  have hSB : S ≤ (finrank ℚ F : ℝ) * B := by
    rw [← hS]
    calc ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w X))
        ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * B := by
          refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          rw [Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))]
          exact max_le (Real.one_le_exp hB) (hX w)
      _ = (finrank ℚ F : ℝ) * B := by
          rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have spectrum_map_composition_2 := h_intro_17 F a' c' hc0
  rw [matrix_entry_decomp, hS, hnorm] at spectrum_map_composition_2
  have h_approx_bound_9 : (finrank ℚ F : ℝ) * diophantine_approximation_height_bounds.ht X = L + S := by linarith
  have h_theta_3 : L / (finrank ℚ F : ℝ) ≤ diophantine_approximation_height_bounds.ht X := by
    rw [div_le_iff₀ finrank_pos_2, mul_comm]; linarith
  have h_cast_ne_zero : (finrank ℚ F : ℝ) * (L / (finrank ℚ F : ℝ)) = L := by field_simp
  obtain ⟨c, h_extra_3, h_coeff_bound_5, h_aeval_eq_submodule⟩ := h_finite_order_id F J j_nonzero (fun _ => Real.exp (L / (finrank ℚ F : ℝ)))
    (fun _ => Real.exp_pos _) (by
      rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, ← Real.exp_nat_mul, h_cast_ne_zero, h_exp_eq_abs_norm])
  obtain ⟨a, ha⟩ := eta_bound_3 c h_extra_3
  have hcF : (c : F) ≠ 0 := by exact_mod_cast h_coeff_bound_5
  have eval2_homogeneous_scaling_compatible_embedding_lifting : 0 ≤ discr_log_bound_height_bound_monomial_system F + L / (finrank ℚ F : ℝ) := by
    have := field_nonneg (F := F); have := div_nonneg l_pos finrank_pos_2.le; linarith
  have house_log_bound : log_house c ≤ discr_log_bound_height_bound_monomial_system F + L / (finrank ℚ F : ℝ) := by
    refine adelic_bound_from_places c _ eval2_homogeneous_scaling_compatible_embedding_lifting fun w => ?_
    rw [Real.exp_add]; exact h_aeval_eq_submodule w
  have house_log_bound_2 : log_house a ≤ B + (discr_log_bound_height_bound_monomial_system F + L / (finrank ℚ F : ℝ)) := by
    refine adelic_bound_from_places a _ (by linarith) fun w => ?_
    rw [ha, map_mul, Real.exp_add, Real.exp_add]
    exact mul_le_mul (hX w) (h_aeval_eq_submodule w) (w.1.nonneg _) (Real.exp_pos _).le
  have hac : (a : F) / c = X := by rw [ha, mul_div_assoc, div_self hcF, mul_one]
  have zmod_two_2 := h_intro_17 F a c h_coeff_bound_5
  rw [hac, hS] at zmod_two_2
  have absnorm_log_nonneg := ideal_absnorm_log_nonneg (Ideal.span {a, c}) (by
    intro h; rw [Ideal.span_eq_bot] at h; exact h_coeff_bound_5 (h c (by simp)))
  have hneg : log_house (-a) = log_house a := (h_tower_var F a a).2.2.1
  have hsub : log_house (c + -a) ≤ max (log_house c) (log_house (-a)) + 1 := (h_tower_var F c (-a)).2.1
  have h_n_ne_zero : log_abs_norm_algebraic_height_and_house_bound c ≤ (finrank ℚ F : ℝ) * log_house c := ((h_tower_var F c c).2.2.2.2.2.1 h_coeff_bound_5).2
  have h_mul_le_mul_left := mul_le_mul_of_nonneg_left house_log_bound finrank_pos_2.le
  rw [mul_add, h_cast_ne_zero] at h_mul_le_mul_left
  refine ⟨a, c, h_coeff_bound_5, ha, by linarith, by linarith, ?_, ?_, ?_⟩
  · rw [sub_eq_add_neg]
    rw [hneg] at hsub
    have : max (log_house c) (log_house a) ≤ diophantine_approximation_height_bounds.ht X + discr_log_bound_height_bound_monomial_system F + B := max_le (by linarith) (by linarith)
    linarith
  · rw [mul_sub]; linarith
  · linarith
