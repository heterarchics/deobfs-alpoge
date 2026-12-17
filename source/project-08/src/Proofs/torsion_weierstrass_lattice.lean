module
public import Proofs.analytic_torsion_convergence
public import Proofs.j_invariant_eta
public import Proofs.period_pair_discriminant
public import Proofs.weierstrass_p_torsion
public import Proofs.quadratic_lattice_roots

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds PowerSeries WeierstrassCurve Filter Topology Complex

private lemma torsion_point_weierstrass_p_representation (hA : weierstrass_parametrization_surjective) (W : WeierstrassCurve ℂ)
    (L : PeriodPair) (hW : period_pair_matches_invariants W L) (p : ℕ) [Fact p.Prime] (P : W.toAffine.Point)
    (hP : addOrderOf P = p) : ∃ a : Fin 2 → ZMod p, a ≠ 0 ∧ ∀ k : ℕ, (k : ZMod p) ≠ 0 →
      (k • P).xRep 0 = L.weierstrassP (sum_of_two_lattice_shifts L p (k • a)) - W.b₂ / 12 := by
  have hp := (Fact.out : p.Prime)
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨φ, hsurj, existence_of_differentiable_determinant_function, hx⟩ := hA W L hW
  obtain ⟨z, rfl⟩ := hsurj P
  have hpz : (p : ℂ) * z ∈ L.lattice := by
    refine (existence_of_differentiable_determinant_function _).1 ?_
    rw [← nsmul_eq_mul, map_nsmul, ← hP]
    exact addOrderOf_nsmul_eq_zero _
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 hpz
  have hz : z = ((m : ℂ) * L.ω₁ + n * L.ω₂) / p := by
    rw [hmn]; field_simp
  set a : Fin 2 → ZMod p := ![(m : ZMod p), (n : ZMod p)] with a_norm_sq
  have hdiff : ∀ k : ℕ, (k : ℂ) * z - sum_of_two_lattice_shifts L p (k • a) ∈ L.lattice := by
    intro k
    refine PeriodPair.mem_lattice.2 ⟨(k * m) / p, (k * n) / p, ?_⟩
    have h0 : (((k • a) 0).val : ℤ) = (k * m) % p := by
      have : (k • a) 0 = (((k * m : ℤ)) : ZMod p) := by
        simp [a_norm_sq, nsmul_eq_mul]
      rw [this, ZMod.val_intCast]
    have h1 : (((k • a) 1).val : ℤ) = (k * n) % p := by
      have : (k • a) 1 = (((k * n : ℤ)) : ZMod p) := by
        simp [a_norm_sq, nsmul_eq_mul]
      rw [this, ZMod.val_intCast]
    have e0 : ((k : ℤ) * m) % (p : ℤ) + p * ((k * m) / p) = k * m := by rw [Int.emod_def]; ring
    have e1 : ((k : ℤ) * n) % (p : ℤ) + p * ((k * n) / p) = k * n := by rw [Int.emod_def]; ring
    have k_nonneg : (((k • a) 0).val : ℂ) = (((k * m) % p : ℤ) : ℂ) := by exact_mod_cast h0
    have h_coeff_eq_4 : (((k • a) 1).val : ℂ) = (((k * n) % p : ℤ) : ℂ) := by exact_mod_cast h1
    have h_nsmul_succ : (((k * m) % p : ℤ) : ℂ) = k * m - p * (((k * m) / p : ℤ) : ℂ) := by
      have := congrArg (fun x : ℤ ↦ (x : ℂ)) e0
      push_cast at this ⊢
      linear_combination this
    have h_finrank_sum_eq : (((k * n) % p : ℤ) : ℂ) = k * n - p * (((k * n) / p : ℤ) : ℂ) := by
      have := congrArg (fun x : ℤ ↦ (x : ℂ)) e1
      push_cast at this ⊢
      linear_combination this
    rw [sum_of_two_lattice_shifts, k_nonneg, h_coeff_eq_4, h_nsmul_succ, h_finrank_sum_eq, hz]
    field_simp
    ring
  have hpa : a ≠ 0 := by
    intro h0
    have hm : (p : ℤ) ∣ m := by
      have : (m : ZMod p) = 0 := by simpa [a_norm_sq] using congrFun h0 0
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd m p).1 this
    have hn : (p : ℤ) ∣ n := by
      have : (n : ZMod p) = 0 := by simpa [a_norm_sq] using congrFun h0 1
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd n p).1 this
    have z_not_in_lattice : z ∈ L.lattice := by
      rw [hz]; exact (lattice_divisibility_by_p L hp.pos m n).2 ⟨hm, hn⟩
    have k_nonneg : φ z = 0 := (existence_of_differentiable_determinant_function z).2 z_not_in_lattice
    rw [k_nonneg, addOrderOf_zero] at hP
    exact hp.one_lt.ne hP
  refine ⟨a, hpa, fun k hk ↦ ?_⟩
  have hka : k • a ≠ 0 := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod p)]
    exact smul_ne_zero hk hpa
  have hdn := torsion_point_not_in_lattice L hka
  have h_k_lt_z : (k : ℂ) * z ∉ L.lattice := by
    intro h
    apply hdn
    have := L.lattice.sub_mem h (hdiff k)
    simpa using this
  rw [← map_nsmul, nsmul_eq_mul, hx _ h_k_lt_z]
  congr 1
  have hper := L.weierstrassP_add_coe (sum_of_two_lattice_shifts L p (k • a)) ⟨_, hdiff k⟩
  simp only at hper
  rw [← hper]
  congr 1
  ring

private lemma negation_invariance_valuation_height_bounds_5 {p : ℕ} [Fact p.Prime] (a : Fin 2 → ZMod p) :
    slope_or_p (-a) = slope_or_p a := by
  unfold slope_or_p
  simp only [Pi.neg_apply, neg_eq_zero, neg_div_neg_eq]

private lemma E4_cubed_neq_E6_squared (z : ℂ) :
    ModularForm.E₄ (UpperHalfPlane.ofComplex z) ^ 3 -
      ModularForm.E₆ (UpperHalfPlane.ofComplex z) ^ 2 ≠ 0 := by
  intro h
  have := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq (UpperHalfPlane.ofComplex z)
  rw [h, zero_div] at this
  exact ModularForm.discriminant_ne_zero _ this

private lemma j_invariant_from_tau {W : WeierstrassCurve ℂ} {τ μ : ℂ}
    (h : is_scaled_eisenstein_pair W.c₄ W.c₆ (UpperHalfPlane.ofComplex τ) μ) : j_invariant_valuation_height_bounds_5 τ = j_invariant_variant W := by
  obtain ⟨hμ, h4, reduction_coordinate_height_dichotomy⟩ := h
  have hD := E4_cubed_neq_E6_squared τ
  have hc := W.c_relation
  rw [h4, reduction_coordinate_height_dichotomy] at hc
  have hΔ : W.Δ = μ ^ 12 * (ModularForm.E₄ (UpperHalfPlane.ofComplex τ) ^ 3 -
      ModularForm.E₆ (UpperHalfPlane.ofComplex τ) ^ 2) / 1728 := by
    linear_combination hc / 1728
  unfold j_invariant_valuation_height_bounds_5 j_invariant_variant
  rw [hΔ, h4]
  field_simp

private lemma factorization_of_prime (p i : ℕ) : indicator_or_prime p i * capped_prime p i = p := by
  unfold indicator_or_prime capped_prime
  split_ifs <;> ring

private lemma prime_factors_positive {p : ℕ} (hp : p.Prime) (i : ℕ) :
    0 < indicator_or_prime p i ∧ 0 < capped_prime p i := by
  have := hp.pos
  unfold indicator_or_prime capped_prime
  split_ifs <;> constructor <;> omega

private lemma lattice_point_positive_imaginary {p : ℕ} (hp : p.Prime) (i : ℕ) {z : ℂ} (hz : 0 < z.im) :
    0 < (moebius_transform (indicator_or_prime p i) (truncated_index p i) 0 (capped_prime p i) z).im := by
  obtain ⟨hA, hD⟩ := prime_factors_positive hp i
  have hA' : (0 : ℝ) < indicator_or_prime p i := by exact_mod_cast hA
  have hD' : (0 : ℝ) < capped_prime p i := by exact_mod_cast hD
  have e : moebius_transform (indicator_or_prime p i) (truncated_index p i) 0 (capped_prime p i) z =
      ((indicator_or_prime p i : ℝ) / capped_prime p i : ℝ) * z +
        ((truncated_index p i : ℝ) / capped_prime p i : ℝ) := by
    unfold moebius_transform
    push_cast
    field_simp
    ring
  rw [e]
  simp only [Complex.add_im, Complex.ofReal_im, add_zero]
  rw [Complex.im_ofReal_mul]
  positivity

private lemma linear_combination_nonzero_valuation_height_bounds_5 {c d : ℤ} (h : c ≠ 0 ∨ d ≠ 0) {w : ℂ} (hw : 0 < w.im) :
    (c : ℂ) * w + d ≠ 0 := by
  intro h0
  have hasFDeriv_im_of_hasDerivAt := congrArg Complex.im h0
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im] at hasFDeriv_im_of_hasDerivAt
  rcases mul_eq_zero.1 hasFDeriv_im_of_hasDerivAt with hc | hw'
  · have hc' : c = 0 := by exact_mod_cast hc
    subst hc'
    simp only [Int.cast_zero, zero_mul, zero_add, Int.cast_eq_zero] at h0
    rcases h with h | h
    · exact h rfl
    · exact h h0
  · linarith

private lemma mobius_composition_valuation_height_bounds_5_4 (a b c d a' b' d' : ℤ) {z : ℂ} (hd : (d' : ℂ) ≠ 0)
    (hz : (c : ℂ) * ((a' * z + b') / d') + d ≠ 0) :
    moebius_transform a b c d (moebius_transform a' b' 0 d' z) =
      moebius_transform (a * a') (a * b' + b * d') (c * a') (c * b' + d * d') z := by
  have hz' : (c : ℂ) * a' * z + (c * b' + d * d') ≠ 0 := by
    intro h0; apply hz; field_simp; linear_combination h0
  unfold moebius_transform
  push_cast
  simp only [zero_mul, zero_add]
  field_simp
  ring

private lemma j_invariant_roundtrip (j₀ : ℤ) (hj : j₀ = 0 ∨ j₀ = 1728) :
    j_invariant_variant (weierstrass_curve_j0_t j₀ (0 : ℂ)) = j₀ := by
  rcases hj with rfl | rfl <;>
    simp [j_invariant_variant, weierstrass_curve_j0_t, WeierstrassCurve.c₄, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈] <;> norm_num

private lemma tau_b2_vanishes (j₀ : ℤ) (t : ℂ) : (weierstrass_curve_j0_t j₀ t).b₂ = 0 := by
  unfold weierstrass_curve_j0_t; split_ifs <;> simp [WeierstrassCurve.b₂]

private lemma zmod_p_nonzero_small {p k : ℕ} (transition_matrix_existence : 0 < k) (hkp : k < p) : (k : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h ↦ absurd (Nat.le_of_dvd transition_matrix_existence h) (by omega)

private lemma zmod_p_l_nonzero {p : ℕ} (hp : p.Prime) {j₀ a b : ℤ} {l : ℕ} {θ : ℂ}
    (hab : reduction_condition_p_j0 p j₀ a b l θ) : (l : ZMod p) ≠ 0 := by
  intro h
  have intertwining_structured_decomposition_partition_3 : (p : ℤ) ∣ (l : ℤ) := by exact_mod_cast (ZMod.natCast_eq_zero_iff l p).1 h
  have h1 : (p : ℤ) ∣ 1 := by
    rcases hab.1 with ⟨-, -, -, h1⟩ | ⟨-, -, -, h1⟩
    · exact (Int.dvd_add_right (dvd_pow intertwining_structured_decomposition_partition_3 two_ne_zero)).1 h1
    · exact (Int.dvd_add_right (dvd_add (dvd_pow intertwining_structured_decomposition_partition_3 two_ne_zero) intertwining_structured_decomposition_partition_3)).1 h1
  exact hp.not_dvd_one (by exact_mod_cast h1)

theorem weierstrass_p_hypothesis_chain_instance : weierstrass_p_hypothesis_chain := by
  intro hA hML factorization_eq h_ideal_restrict_eq j₀ p S f a b l θ hj hp h5 hab hf hS eigenvalue_lower_bound
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨τ, μ, comm_cond, h_valuation_eq_4, g_nonzero_tau, infimum_related_value⟩ := parametrization_at_special_j j₀ hj
  have h_ball_mem : 0 < (τ 0).im := infimum_related_value.self_of_nhds.1
  have hμ0 : μ 0 ≠ 0 := infimum_related_value.self_of_nhds.2.1
  have h_intro_var_5 : ∀ t, ∃ L : PeriodPair, (0 < (τ t).im → μ t ≠ 0 →
      L.ω₁ = 2 * Real.pi / μ t * τ t ∧ L.ω₂ = 2 * Real.pi / μ t) := by
    intro t
    by_cases h : 0 < (τ t).im ∧ μ t ≠ 0
    · obtain ⟨L, h1, h2⟩ := exists_period_pair_with_given_periods h.1 h.2
      exact ⟨L, fun _ _ ↦ ⟨h1, h2⟩⟩
    · obtain ⟨L, -, -⟩ := exists_period_pair_with_given_periods (τ := Complex.I) (μ := 1) (by simp) one_ne_zero
      exact ⟨L, fun h1 h2 ↦ absurd ⟨h1, h2⟩ h⟩
  choose morphism_data_spectral_diophantine_framework spectral_diophantine_witness using h_intro_var_5
  have hL : ∀ᶠ t in 𝓝 (0 : ℂ), (morphism_data_spectral_diophantine_framework t).ω₁ = 2 * Real.pi / μ t * τ t ∧
      (morphism_data_spectral_diophantine_framework t).ω₂ = 2 * Real.pi / μ t := by
    filter_upwards [infimum_related_value] with t ht using spectral_diophantine_witness t ht.1 ht.2.1
  have hPL : ∀ᶠ t in 𝓝 (0 : ℂ), period_pair_matches_invariants (weierstrass_curve_j0_t j₀ t) (morphism_data_spectral_diophantine_framework t) := by
    filter_upwards [infimum_related_value, hL] with t ht hl
    obtain ⟨hμt, h4, reduction_coordinate_height_dichotomy⟩ := ht.2
    have h_embed_fixed : ((UpperHalfPlane.ofComplex (τ t) : UpperHalfPlane) : ℂ) = τ t := by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos ht.1]
    have := hML (UpperHalfPlane.ofComplex (τ t)) (μ t) (morphism_data_spectral_diophantine_framework t) hμt (by rw [hl.1, h_embed_fixed]) hl.2
    exact ⟨by rw [this.1, h4], by rw [this.2, reduction_coordinate_height_dichotomy]⟩
  have log_height_division_bound : ∀ᶠ t in 𝓝 (0 : ℂ), ∃ a : Fin 2 → ZMod p, a ≠ 0 ∧ ∀ k : ℕ, (k : ZMod p) ≠ 0 →
      (k • S t).xRep 0 = (morphism_data_spectral_diophantine_framework t).weierstrassP (sum_of_two_lattice_shifts (morphism_data_spectral_diophantine_framework t) p (k • a)) := by
    filter_upwards [hPL, hS] with t intertwining_structured_decomposition_partition_3 hs
    obtain ⟨a, ha, hx⟩ := torsion_point_weierstrass_p_representation hA _ _ intertwining_structured_decomposition_partition_3 p (S t) hs.1
    exact ⟨a, ha, fun k hk ↦ by rw [hx k hk, tau_b2_vanishes]; ring⟩
  obtain ⟨a₀, ha₀, hx₀⟩ := log_height_division_bound.self_of_nhds
  have h_diag_neq_p : (1 : ℕ) < p := hp.one_lt
  have hf1 : ContinuousAt (f 1) 0 := (hf 1 one_pos h_diag_neq_p).continuousAt
  have hg0 : f 1 0 = (morphism_data_spectral_diophantine_framework 0).weierstrassP (sum_of_two_lattice_shifts (morphism_data_spectral_diophantine_framework 0) p a₀) := by
    rw [← (hS.self_of_nhds).2 1 one_pos h_diag_neq_p]
    simpa using hx₀ 1 (by simp)
  have hconst := weierstrass_p_torsion_local_uniqueness h_ideal_restrict_eq morphism_data_spectral_diophantine_framework comm_cond.continuousAt h_valuation_eq_4.continuousAt h_ball_mem hμ0 hL hf1
    ha₀ hg0
  have h_weierstrass_p_eval : (morphism_data_spectral_diophantine_framework 0).weierstrassP (sum_of_two_lattice_shifts (morphism_data_spectral_diophantine_framework 0) p (l • a₀)) =
      j0_scaled_x j₀ θ ((morphism_data_spectral_diophantine_framework 0).weierstrassP (sum_of_two_lattice_shifts (morphism_data_spectral_diophantine_framework 0) p a₀)) := by
    have e1 := hx₀ l (zmod_p_l_nonzero hp hab)
    have e2 := hx₀ 1 (by simp)
    rw [one_smul, one_smul] at e2
    rw [← e1, ← e2, eigenvalue_lower_bound]
  obtain ⟨a', b', c', d', det_bound_divisibility, hfix⟩ := unimodular_matrix_j_invariant_cm j₀ hj p a b l θ hab (morphism_data_spectral_diophantine_framework 0)
    (by rw [hL.self_of_nhds.1, g_nonzero_tau]) hL.self_of_nhds.2 ha₀ h_weierstrass_p_eval
  set i := slope_or_p a₀ with hi
  set A := indicator_or_prime p i
  set B := truncated_index p i
  set D := capped_prime p i
  have h_d_nonempty : ((D : ℤ) : ℂ) ≠ 0 := by exact_mod_cast (prime_factors_positive hp i).2.ne'
  have hcd : c' ≠ 0 ∨ d' ≠ 0 := by
    by_contra hc
    push Not at hc
    rw [hc.1, hc.2] at det_bound_divisibility
    simp at det_bound_divisibility
  have hden : ∀ z : ℂ, 0 < (moebius_transform A B 0 D z).im →
      (c' : ℂ) * ((A * z + B) / D) + d' ≠ 0 := by
    intro z hz
    have := linear_combination_nonzero_valuation_height_bounds_5 hcd hz
    simpa [moebius_transform] using this
  have hAD := factorization_of_prime p i
  have pos_imaginary : 0 < (moebius_transform A B 0 D (τ 0)).im := lattice_point_positive_imaginary hp i h_ball_mem
  refine ⟨τ, τ 0, a' * A, a' * B + b' * D, c' * A, c' * B + d' * D, h_ball_mem, ?_,
    comm_cond.continuousAt, rfl, ?_, ?_, ?_, ?_⟩
  · rw [g_nonzero_tau, special_j_point]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  · linear_combination (A * D) * det_bound_divisibility + hAD
  · rw [j_invariant_from_tau infimum_related_value.self_of_nhds.2, j_invariant_roundtrip j₀ hj]
  · rw [← mobius_composition_valuation_height_bounds_5_4 _ _ _ _ _ _ _ h_d_nonempty (hden _ pos_imaginary), g_nonzero_tau, hfix]
  · filter_upwards [infimum_related_value, hL, log_height_division_bound, hS, hconst] with t hm hl hd hs hc
    obtain ⟨sum_selected_in_T, hat, hxt⟩ := hd
    have hg : f 1 t = (morphism_data_spectral_diophantine_framework t).weierstrassP (sum_of_two_lattice_shifts (morphism_data_spectral_diophantine_framework t) p sum_selected_in_T) := by
      rw [← hs.2 1 one_pos h_diag_neq_p]
      simpa using hxt 1 (by simp)
    have has_deriv_at_smul_single : slope_or_p sum_selected_in_T = i := by
      rcases hc sum_selected_in_T hat hg with h | h
      · rw [h]
      · rw [h, negation_invariance_valuation_height_bounds_5]
    have hq := height_equals_modular_invariant hML factorization_eq (weierstrass_curve_j0_t j₀ t) p h5 (tau_b2_vanishes j₀ t) hm.1 hm.2
      (morphism_data_spectral_diophantine_framework t) hl.1 hl.2 sum_selected_in_T hat (S t) fun k hk ↦ by
        rw [hxt k (zmod_p_nonzero_small (by have := (Finset.mem_Ico.1 hk).1; omega)
          (Finset.mem_Ico.1 hk).2), tau_b2_vanishes]
        ring
    rw [has_deriv_at_smul_single] at hq
    refine ⟨j_invariant_from_tau hm.2, ?_⟩
    have h_image_subset_3 := lattice_point_positive_imaginary hp i hm.1
    rw [← mobius_composition_valuation_height_bounds_5_4 _ _ _ _ _ _ _ h_d_nonempty (hden _ h_image_subset_3), j_invariant_sl2z_invariance_valuation_height_bounds_5_3 det_bound_divisibility h_image_subset_3,
      hq]

end valuation_height_bounds_4
