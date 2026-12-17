import Proofs.minkowski_extension_data

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_approximation_theorem

open Module NumberField special_subvariety_dynamical_conjectures
open scoped Classical

namespace trivial_implication_2

theorem nonarchimedean_absval_integral_le_one {K : Type*} [Field K] (f : AbsoluteValue K ℝ)
    (hf : IsNonarchimedean f) {x : K} (hx : IsIntegral ℤ x) : f x ≤ 1 := by
  obtain ⟨p, hm, hp⟩ := hx
  by_contra h
  push_neg at h
  have homogeneous_form_eval_diophantine_approximation_main_2 : Polynomial.aeval x p = 0 := by rwa [Polynomial.aeval_def]
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_smul] at homogeneous_form_eval_diophantine_approximation_main_2
  have hxm : x ^ p.natDegree = -∑ i ∈ Finset.range p.natDegree, p.coeff i • x ^ i :=
    eq_neg_of_add_eq_zero_right homogeneous_form_eval_diophantine_approximation_main_2
  rcases Nat.eq_zero_or_pos p.natDegree with h0 | hpos
  · rw [h0] at homogeneous_form_eval_diophantine_approximation_main_2
    simp at homogeneous_form_eval_diophantine_approximation_main_2
  obtain ⟨b, hb, hle⟩ := hf.finset_image_add_of_nonempty (g := fun i => p.coeff i • x ^ i)
    (Finset.nonempty_range_iff.mpr hpos.ne')
  have hc : f (p.coeff b : K) ≤ 1 :=
    hf.apply_intCast_le_one (map_zero_le f 1) (map_one f) (map_neg_eq_map f)
  have h1 : f (x ^ p.natDegree) ≤ f x ^ b := by
    rw [hxm, AbsoluteValue.map_neg]
    refine hle.trans ?_
    simp only [zsmul_eq_mul, map_mul, map_pow]
    calc f (p.coeff b : K) * f x ^ b ≤ 1 * f x ^ b :=
          mul_le_mul_of_nonneg_right hc (pow_nonneg (f.nonneg x) _)
      _ = f x ^ b := one_mul _
  have h2 : f x ^ b < f x ^ p.natDegree := pow_lt_pow_right₀ h (Finset.mem_range.mp hb)
  rw [map_pow] at h1
  linarith

variable {F : Type} [Field F] [NumberField F]

def ideal_sheaf_data_infimum (f : AbsoluteValue F ℝ) (hf : IsNonarchimedean f) (hle : ∀ y : 𝓞 F, f y ≤ 1) :
    Ideal (𝓞 F) where
  carrier := {y | f y < 1}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, map_add] at *
    exact lt_of_le_of_lt (hf _ _) (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' c a ha := by
    simp only [Set.mem_setOf_eq, smul_eq_mul, map_mul] at *
    calc f c * f a ≤ 1 * f a := mul_le_mul_of_nonneg_right (hle c) (f.nonneg _)
      _ < 1 := by rw [one_mul]; exact ha

theorem nonarchimedean_unit_ball_ideal_is_prime (f : AbsoluteValue F ℝ) (hf : IsNonarchimedean f)
    (hle : ∀ y : 𝓞 F, f y ≤ 1) : (ideal_sheaf_data_infimum f hf hle).IsPrime where
  ne_top' := by
    rw [Ideal.ne_top_iff_one]
    show ¬ f ((1 : 𝓞 F) : F) < 1
    simp
  mem_or_mem' {a b} hab := by
    show f a < 1 ∨ f b < 1
    have hab' : f a * f b < 1 := by
      have : f ((a * b : 𝓞 F) : F) < 1 := hab
      simpa using this
    by_contra h
    push_neg at h
    have : 1 ≤ f a * f b := by nlinarith
    linarith

theorem ring_hom_lifting (P : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) {π : 𝓞 F}
    (hπ : π ∈ P.asIdeal) (h_sum_eq_17 : π ∉ P.asIdeal ^ 2) {x : 𝓞 F} (hx : x ≠ 0) :
    ∃ (k : ℕ) (s z : 𝓞 F), s ∉ P.asIdeal ∧ z ∉ P.asIdeal ∧ s * x = π ^ k * z := by
  classical
  have hex : ∃ n, x ∉ P.asIdeal ^ n := by
    by_contra h
    push_neg at h
    have hm : x ∈ ⨅ n : ℕ, P.asIdeal ^ n := Submodule.mem_iInf _ |>.mpr h
    rw [Ideal.iInf_pow_eq_bot_of_isDomain P.asIdeal P.isPrime.ne_top] at hm
    exact hx ((Submodule.mem_bot _).mp hm)
  have hN : x ∉ P.asIdeal ^ Nat.find hex := Nat.find_spec hex
  have valuation_bound_submodule_2 : Nat.find hex ≠ 0 := by
    intro h
    apply hN
    rw [h, pow_zero]
    simp
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero valuation_bound_submodule_2
  have hxk : x ∈ P.asIdeal ^ k := by
    by_contra h
    exact Nat.find_min hex (by omega : k < Nat.find hex) h
  rw [hk] at hN
  have hdvd : P.asIdeal ∣ Ideal.span {π} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hπ)
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := hdvd
  have hJP : ¬ J ≤ P.asIdeal := by
    intro h
    apply h_sum_eq_17
    have : Ideal.span {π} ≤ P.asIdeal ^ 2 := by
      rw [left_kernel_of_one_minus_eps, pow_two]
      exact Ideal.mul_mono_right h
    exact this (Ideal.mem_span_singleton_self π)
  have h_left_kernel_8 : ¬ J ^ k ≤ P.asIdeal := fun h => hJP (Ideal.IsPrime.le_of_pow_le h)
  obtain ⟨s, witness_not_subset, hsP⟩ := Set.not_subset.mp h_left_kernel_8
  have hsx : s * x ∈ Ideal.span {π ^ k} := by
    have : J ^ k * P.asIdeal ^ k = Ideal.span {π ^ k} := by
      rw [← mul_pow, mul_comm, ← left_kernel_of_one_minus_eps, Ideal.span_singleton_pow]
    rw [← this]
    exact Ideal.mul_mem_mul witness_not_subset hxk
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp hsx
  refine ⟨k, s, z, hsP, fun element_in_b => ?_, by rw [← hz, mul_comm]⟩
  have hmem : s * x ∈ P.asIdeal ^ (k + 1) := by
    rw [← hz, pow_succ']
    exact Ideal.mul_mem_mul element_in_b (Ideal.pow_mem_pow hπ k)
  rcases Ideal.IsPrime.mul_mem_pow _ hmem with h | h
  · exact hsP h
  · exact hN h

theorem gen_element_of_index_schanuel_main_existence (P : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) (f : AbsoluteValue F ℝ)
    (hle : ∀ y : 𝓞 F, f y ≤ 1) (hlt : ∀ y : 𝓞 F, f y < 1 ↔ y ∈ P.asIdeal)
    {π x s z : 𝓞 F} {k : ℕ} (hs : s ∉ P.asIdeal) (hz : z ∉ P.asIdeal)
    (h : s * x = π ^ k * z) :
    f x = f π ^ k := by
  have h1 : ∀ y : 𝓞 F, y ∉ P.asIdeal → f y = 1 := fun y hy =>
    le_antisymm (hle y) (not_lt.mp fun h' => hy ((hlt y).mp h'))
  have := congrArg (fun y : 𝓞 F => f (y : F)) h
  push_cast at this
  simp only [map_mul, map_pow] at this
  rw [h1 s hs, h1 z hz] at this
  simpa using this

end trivial_implication_2

theorem trivial_implication_2 : nonarchimedean_place_extension_prop := by
  intro F _ _ _ v frame_derivative_formula ⟨n, quadratic_form_real_part_nonnegativity, hn⟩
  let w : AbsoluteValue F ℝ := v.comp (algebraMap F dual_algebraic_closure_Q).injective
  have hw : ∀ a : F, w a = v (up a) := fun a => rfl
  have h_nonarchimedean : IsNonarchimedean w := fun a b => by
    simp only [hw, map_add]
    exact frame_derivative_formula _ _
  have hle : ∀ y : 𝓞 F, w y ≤ 1 := fun y =>
    trivial_implication_2.nonarchimedean_absval_integral_le_one w h_nonarchimedean (RingOfIntegers.isIntegral_coe y)
  have hprime := trivial_implication_2.nonarchimedean_unit_ball_ideal_is_prime w h_nonarchimedean hle
  have kernel_nonzero : trivial_implication_2.ideal_sheaf_data_infimum w h_nonarchimedean hle ≠ ⊥ := by
    intro h
    have hmem : (n : 𝓞 F) ∈ trivial_implication_2.ideal_sheaf_data_infimum w h_nonarchimedean hle := by
      show w ((n : 𝓞 F) : F) < 1
      rw [hw]
      simpa using hn
    rw [h, Submodule.mem_bot] at hmem
    exact quadratic_form_real_part_nonnegativity (by exact_mod_cast hmem)
  let P : IsDedekindDomain.HeightOneSpectrum (𝓞 F) := ⟨_, hprime, kernel_nonzero⟩
  let l : FinitePlace F := FinitePlace.mk P
  have h_log_height_10 : ∀ y : 𝓞 F, w y < 1 ↔ y ∈ P.asIdeal := fun y => Iff.rfl
  have hll : ∀ y : 𝓞 F, l.1 y ≤ 1 := fun y => FinitePlace.norm_le_one F P y
  have hlt : ∀ y : 𝓞 F, l.1 y < 1 ↔ y ∈ P.asIdeal := fun y =>
    FinitePlace.norm_lt_one_iff_mem F P y
  obtain ⟨π, h_level_bound_2, h_sum_eq_17⟩ := Ideal.exists_mem_pow_notMem_pow_succ P.asIdeal P.ne_bot
    P.isPrime.ne_top 1
  rw [pow_one] at h_level_bound_2
  have pi_ne_zero_2 : π ≠ 0 := by
    rintro rfl
    exact h_sum_eq_17 (Submodule.zero_mem _)
  have h_pi_base_change : (π : F) ≠ 0 := by exact_mod_cast pi_ne_zero_2
  have h_w_eq_inv : 0 < w π ∧ w π < 1 := ⟨w.pos h_pi_base_change, (h_log_height_10 π).mpr h_level_bound_2⟩
  have l_pi_bounds : 0 < l.1 π ∧ l.1 π < 1 := ⟨l.1.pos h_pi_base_change, (hlt π).mpr h_level_bound_2⟩
  have key : ∀ a : F, l.1 a < 1 → w a < 1 := by
    intro a ha
    rcases eq_or_ne a 0 with rfl | ha0
    · simp
    obtain ⟨c, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) a
    have moller_character_formula : d ≠ 0 := nonZeroDivisors.ne_zero hd
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp at ha0
    obtain ⟨unit_ball_embedding, sc, zc, eval2_homogeneous_scaling_compatible_embedding_lifting, coeff_complex_height_bound, hc⟩ := trivial_implication_2.ring_hom_lifting P h_level_bound_2 h_sum_eq_17 hc0
    obtain ⟨determinant_nat_abs, sd, level_c_preservation, theorem_aux, h_extra_76, iterated_deriv_eq⟩ := trivial_implication_2.ring_hom_lifting P h_level_bound_2 h_sum_eq_17 moller_character_formula
    have lc := trivial_implication_2.gen_element_of_index_schanuel_main_existence P l.1 hll hlt eval2_homogeneous_scaling_compatible_embedding_lifting coeff_complex_height_bound hc
    have ld := trivial_implication_2.gen_element_of_index_schanuel_main_existence P l.1 hll hlt theorem_aux h_extra_76 iterated_deriv_eq
    have omega_matrix_def := trivial_implication_2.gen_element_of_index_schanuel_main_existence P w hle h_log_height_10 eval2_homogeneous_scaling_compatible_embedding_lifting coeff_complex_height_bound hc
    have wd := trivial_implication_2.gen_element_of_index_schanuel_main_existence P w hle h_log_height_10 theorem_aux h_extra_76 iterated_deriv_eq
    rw [map_div₀, lc, ld, div_lt_one (pow_pos l_pi_bounds.1 _)] at ha
    have hk : determinant_nat_abs < unit_ball_embedding := (pow_lt_pow_iff_right_of_lt_one₀ l_pi_bounds.1 l_pi_bounds.2).mp ha
    rw [map_div₀, omega_matrix_def, wd, div_lt_one (pow_pos h_w_eq_inv.1 _)]
    exact pow_lt_pow_right_of_lt_one₀ h_w_eq_inv.1 h_w_eq_inv.2 hk
  have hnt : l.1.IsNontrivial := ⟨π, h_pi_base_change, l_pi_bounds.2.ne⟩
  have heq := AbsoluteValue.isEquiv_of_lt_one_imp hnt key
  obtain ⟨c, hc, h_sum_elim_eq_2⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp heq
  exact ⟨l, frame_derivative_formula, c, hc, fun a => (congrFun h_sum_elim_eq_2 a).symm⟩

end bounded_height_framework.scheme_height_bounds.main_approximation_theorem
