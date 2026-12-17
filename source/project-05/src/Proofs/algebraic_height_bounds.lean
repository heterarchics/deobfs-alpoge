module
public import Proofs.orbit_prime_divisors

@[expose] public section

namespace valuation_height_bounds_4.algebraic_height_bounds

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding rigid_pair

variable {F : Type} [Field F] [NumberField F] {d : ℕ}

private theorem lift_degree_monotone {g g' : ℕ} {f : rigid_pair F d} (h : bounded_form_condition g f)
    (hg : g ≤ g') : bounded_form_condition g' f :=
  ⟨h.1.trans hg, fun e => (h.2 e).mono hg⟩

private theorem ht_eq (x : Fin 2 → F) : ht (ratio_of_pair x) = normalized_log_height_resultant_iteration x := by
  have hx : ![x 0, x 1] = x := by
    ext i
    fin_cases i <;> rfl
  rw [ht, normalized_log_height_resultant_iteration, ratio_of_pair, Height.logHeight₁_div_eq_logHeight, hx]

private theorem ideal_supported_on_set_smul_invariant {v : HeightOneSpectrum (𝓞 F)} {β c : F} (hc : c ≠ 0)
    (x : Fin 2 → F) : ideal_supported_on_set v β (c • x) ↔ ideal_supported_on_set v β x := by
  simp only [ideal_supported_on_set, Pi.smul_apply, smul_eq_mul]
  rw [show c * x 0 - β * (c * x 1) = c * (x 0 - β * x 1) by ring, map_mul, map_mul]
  exact mul_lt_mul_iff_right₀ ((Valuation.pos_iff _).2 hc)

private theorem smul_invariant_algebraic_height_bounds_2_3 {v : HeightOneSpectrum (𝓞 F)} {β c : F} (hc : c ≠ 0)
    (x : Fin 2 → F) : valuation_dominates_beta_strict v β (c • x) ↔ valuation_dominates_beta_strict v β x := by
  simp only [valuation_dominates_beta_strict, ideal_supported_on_set_smul_invariant hc, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]

private theorem le_of_spectrum_bound {P : Polynomial F} {a : F}
    {U : Finset (HeightOneSpectrum (𝓞 F))}
    (hU : ∀ v : HeightOneSpectrum (𝓞 F), v.valuation F a ≤ 1 → v.valuation F (P.eval a) < 1 →
      (∀ y : F, v.valuation F y < 1 → v.valuation F y ≤ v.valuation F (P.eval a)) → v ∈ U) :
    minimal_valuation_sum P a ≤ sum_log_abs_norm_valuation_height_bounds_5 U := by
  rw [minimal_valuation_sum, sum_log_abs_norm_valuation_height_bounds_5]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  set A : Set (HeightOneSpectrum (𝓞 F)) := {v | v.valuation F a ≤ 1 ∧
    v.valuation F (P.eval a) < 1 ∧
    ∀ y : F, v.valuation F y < 1 → v.valuation F y ≤ v.valuation F (P.eval a)}
  have hA : A ⊆ U := fun v boolean_component_weight => hU v boolean_component_weight.1 boolean_component_weight.2.1 boolean_component_weight.2.2
  have hfin : A.Finite := U.finite_toSet.subset hA
  change ∑ᶠ v ∈ A, Real.log (Ideal.absNorm v.asIdeal) ≤ _
  rw [← finsum_mem_coe_finset, ← Set.union_sdiff_cancel hA,
    finsum_mem_union Set.disjoint_sdiff_right hfin (U.finite_toSet.sdiff)]
  exact le_add_of_nonneg_right (finsum_nonneg fun v => finsum_nonneg fun _ =>
    Real.log_natCast_nonneg _)

private theorem sq_le_pow_two {k : ℕ} (hk : 4 ≤ k) : k ^ 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ 2]
    nlinarith

private theorem E_N_plus_one_lt_two_pow {C E N : ℕ} (hN : 3 * C + 2 * E + 4 ≤ N) :
    E * (N + 1) < 2 ^ (N - C) := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + C := ⟨N - C, by omega⟩
  rw [Nat.add_sub_cancel]
  have hk : 2 * (C + E + 2) ≤ k := by omega
  have := sq_le_pow_two (show 4 ≤ k by omega)
  nlinarith

private theorem lift_growth_lower_bound_algebraic_height_bounds_2_3 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    8 * g + 12 + 3 * G g + 2 * (G (G (8 * g + 12)) + 2 * G (8 * g + 12) + G g + g + 1 +
      (2 * (G (8 * g + 12) + 1) * G (8 * g + 12) + 1)) + 4 ≤ G' g := by
  have hG := hL.1
  have h₂ := hG.thousand_le_double_iterate g
  have h₄ : 8 * g + 12 ≤ G^[4] g :=
    hG.c_plus_8_le_C (hG.entropy_subadditive (le_trans (by norm_num) h₂) (hG.le_iterate_self 2 g))
      (hG.up (le_trans (by norm_num) h₂) (by norm_num))
  have h₅ := hG.iterate_bound_apply_g h₄
  have h₆ := hG.iterate_bound_apply_g h₅
  set M := G^[6] g with hM
  have h_vec_mul_zero_2 : g ≤ M := hG.le_iterate_self 6 g
  have h_span_insert : G g ≤ M := hG.up (hG.iterate_bound_apply_g (i := 0) le_rfl) (by norm_num)
  have h_eight_g_le_m : 8 * g + 12 ≤ M := hG.up h₄ (by norm_num)
  have hg_bound : G (8 * g + 12) ≤ M := hG.up h₅ (by norm_num)
  have h_det_norm_lower_bound : 1000 ≤ M := hG.up h₂ (by norm_num)
  have h₇ : M ^ 3 ≤ G^[7] g := hG.two_pow_q_le_C le_rfl (le_trans (by norm_num) h_det_norm_lower_bound)
  refine hL.le (i := 7) (le_trans ?_ h₇) (by norm_num)
  have H_product_rule := Nat.mul_le_mul (Nat.add_le_add_right hg_bound 1) hg_bound
  nlinarith [Nat.mul_le_mul_right (M * M) h_det_norm_lower_bound, Nat.mul_le_mul_right M h_det_norm_lower_bound]

theorem lift_implies_height_inequality_for_separable_polynomials : lift_implies_algebraic_height_bounds_2_3 := by
  intro G G' hL h_poly_identity h_conjugation h_bound_15 sl_condition ess_finite_type hLP h_intro_var_22 g F _ _ hF h_main_goal_3 d f α β hd hf hβ hα0 hfin g_lt_encard
    n hn
  classical
  obtain ⟨i, hi, s, hs, h_theta_surj_bounded⟩ := h_bound_15 F d f β hd g_lt_encard
  obtain ⟨P, Q, hsP, h_pos_zero_two, hPQ, hcop⟩ := sl_condition F d f β i s (Finset.card_pos.1 (by omega)) h_theta_surj_bounded
  have hd₁ : 1 ≤ d := by omega
  have hig : i ≤ 8 * g + 12 := by have := hf.1; omega
  have hf₁ : bounded_form_condition (8 * g + 12) f := lift_degree_monotone hf (by omega)
  have hβ₁ : ht β ≤ ((8 * g + 12 : ℕ) : ℝ) := hβ.trans (by exact_mod_cast (by omega))
  obtain ⟨hPb, S₁, hS₁, h_snd_eq_zero⟩ := hLP (8 * g + 12) F d f β i P hd₁ hf₁ hβ₁ hig h_pos_zero_two
  obtain ⟨S₂, hS₂, weight_hypothesis⟩ := h_intro_var_22 (8 * g + 12) F d f β i P Q hd₁ hf₁ hβ₁ hig h_pos_zero_two.1 hPQ hcop
  obtain ⟨E, hE⟩ : ∃ E, E = G (G (8 * g + 12)) + 2 * G (8 * g + 12) + G g + g + 1 +
      (2 * (G (8 * g + 12) + 1) * G (8 * g + 12) + 1) := ⟨_, rfl⟩
  have h_height_error_eq := lift_growth_lower_bound_algebraic_height_bounds_2_3 hL g
  rw [← hE] at h_height_error_eq
  obtain ⟨N, rfl⟩ : ∃ N, n = N + i := ⟨n - i, by omega⟩
  have h_n_ne_zero_2 : 3 * G g + 2 * E + 4 ≤ N := by omega
  have hlt : (E : ℝ) * (N + 1) < 2 ^ (N - G g) := by exact_mod_cast E_N_plus_one_lt_two_pow h_n_ne_zero_2
  obtain ⟨hsum, size_bound_2⟩ := ess_finite_type g F d f α hF hd hf hα0 hfin N
  obtain ⟨T, hT, h_moller_condition⟩ := h_conjugation F (f.iterate_apply α) β N
  obtain ⟨x, hx⟩ : ∃ x, f.iterate_apply α N = x := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, ratio_of_pair x = a := ⟨_, rfl⟩
  have hxa : normalized_log_height_resultant_iteration x = ht a := by rw [← ha, ht_eq]
  have hh : (2 : ℝ) ^ (N - G g) ≤ ht a := hxa ▸ hx ▸ size_bound_2 (by omega)
  have h_disjoint_surj_2 : (E : ℝ) = G (G (8 * g + 12)) + 2 * G (8 * g + 12) + G g + g + 1 +
      (2 * (G (8 * g + 12) + 1) * G (8 * g + 12) + 1) := by exact_mod_cast hE
  have hN₀ : (0 : ℝ) ≤ N := N.cast_nonneg
  have span_eps_eq_span_h : (E : ℝ) < ht a := by nlinarith [(Nat.cast_nonneg (α := ℝ) E)]
  have hx₁ : x 1 ≠ 0 := by
    intro h0
    have : ht a = 0 := by simp [← ha, ratio_of_pair, h0, ht]
    have := (Nat.cast_nonneg (α := ℝ) E)
    linarith
  have hPa : P.eval a ≠ 0 := by
    intro h0
    have bounded_integral_power_and_root := h_poly_identity F F P P.natDegree (G (8 * g + 12)) a h_pos_zero_two.1.ne_zero le_rfl hPb.2
      (by rwa [Polynomial.coe_aeval_eq_eval])
    have total_coeff_degree : (P.natDegree : ℝ) ≤ G (8 * g + 12) := by exact_mod_cast hPb.1
    have hG₀ := Nat.cast_nonneg (α := ℝ) (G (8 * g + 12))
    nlinarith [Nat.cast_nonneg (α := ℝ) (G (G (8 * g + 12))), Nat.cast_nonneg (α := ℝ) (G g),
      Nat.cast_nonneg (α := ℝ) g]
  have h_factorization_7 : 2 * ht a - G (G (8 * g + 12)) ≤ minimal_valuation_sum P a := by
    have hg₂ : g ≤ G (8 * g + 12) := le_trans (by omega) (hL.1.lower_tail_sup (8 * g + 12)).le
    have h₁ := (h_main_goal_3 (G (8 * g + 12)) P hg₂ hPb h_pos_zero_two.2.1 a hPa).2
    have total_coeff_degree : (8 : ℝ) ≤ P.natDegree := by exact_mod_cast hs.trans hsP
    nlinarith [height_elem_nonneg a]
  obtain ⟨v, ⟨hva, neg_j_matrix_linear_form, h_spectrum_prop⟩, boolean_component_weight⟩ : ∃ v : HeightOneSpectrum (𝓞 F),
      (v.valuation F a ≤ 1 ∧ v.valuation F (P.eval a) < 1 ∧
        ∀ y : F, v.valuation F y < 1 → v.valuation F y ≤ v.valuation F (P.eval a)) ∧
      v ∉ S₁ ∪ S₂ ∪ T := by
    by_contra! hno
    have hU := le_of_spectrum_bound (U := S₁ ∪ S₂ ∪ T) fun v h₁ h₂ h₃ =>
      hno v ⟨h₁, h₂, h₃⟩
    have hw₁ := union_le_x (S₁ ∪ S₂) T
    have hw₂ := union_le_x S₁ S₂
    have h_cov_fourth : ht β + 1 ≤ g + 1 := by linarith
    have h_norm_not_dvd := mul_le_mul_of_nonneg_left h_cov_fourth hN₀
    have cone_hypothesis : (N : ℝ) * (G g + g + 1) ≤ N * E := by
      refine mul_le_mul_of_nonneg_left ?_ hN₀
      nlinarith [Nat.cast_nonneg (α := ℝ) (G (G (8 * g + 12))),
        Nat.cast_nonneg (α := ℝ) (G (8 * g + 12))]
    rw [hx, hxa] at hsum
    nlinarith [Nat.cast_nonneg (α := ℝ) (G (8 * g + 12))]
  simp only [Finset.mem_union, not_or] at boolean_component_weight
  obtain ⟨⟨hv₁, hv₂⟩, h_intro_63⟩ := boolean_component_weight
  have hxs (s : ℕ) : f.iterate_apply α (N + s) = x 1 ^ d ^ s • f.apply^[s] ![a, 1] := by
    have hsx : x 1 • ![a, 1] = x := by
      ext e
      fin_cases e <;> simp [← ha, ratio_of_pair, mul_div_cancel₀ _ hx₁]
    rw [← iterate_apply_scaling, hsx, ← hx, iterate_apply, iterate_apply, add_comm, Function.iterate_add_apply]
  have hc (s : ℕ) : x 1 ^ d ^ s ≠ 0 := pow_ne_zero _ hx₁
  have third_component_6 : valuation_dominates_beta_strict v β (f.iterate_apply α (N + i)) := by
    rw [hxs, smul_invariant_algebraic_height_bounds_2_3 (hc i)]
    exact weight_hypothesis v hv₂ a hva neg_j_matrix_linear_form h_spectrum_prop
  refine ⟨v, ⟨third_component_6.1, fun m hm kernel_nonzero => ?_⟩, third_component_6⟩
  rcases lt_or_ge m N with hmN | hmN
  · exact h_moller_condition v h_intro_63 m hmN kernel_nonzero
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hmN
    rw [hxs, ideal_supported_on_set_smul_invariant (hc s)]
    exact (h_snd_eq_zero v hv₁ a hva neg_j_matrix_linear_form).2 s (by omega)

end valuation_height_bounds_4.algebraic_height_bounds
