import Mathlib
import Proofs.hecke_character_lseries
import Proofs.hecke_frobenius_ideals
import Proofs.congruence_norm_subgroups
import Proofs.congruence_unit_subgroup

namespace invariant_function_structure

namespace artin_l_frobenius

namespace congruence_subgroups_units

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private noncomputable def min_as_double_indicator_sum (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (x : K) : ℤ :=
  FractionalIdeal.count K v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) x)

private theorem count_additive_on_product (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {x y : K} (hx : x ≠ 0)
    (hy : y ≠ 0) : min_as_double_indicator_sum v (x * y) = min_as_double_indicator_sum v x + min_as_double_indicator_sum v y := by
  unfold min_as_double_indicator_sum
  rw [← FractionalIdeal.spanSingleton_mul_spanSingleton,
    FractionalIdeal.count_mul K v (by rwa [Ne, FractionalIdeal.spanSingleton_eq_zero_iff])
      (by rwa [Ne, FractionalIdeal.spanSingleton_eq_zero_iff])]

private theorem valuation_of_ring_element_congruence_subgroups_units (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {r : 𝓞 K}
    (hr : r ≠ 0) : min_as_double_indicator_sum v (algebraMap (𝓞 K) K r) =
      ((Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {r})).factors : ℤ) := by
  unfold min_as_double_indicator_sum
  rw [← FractionalIdeal.coeIdeal_span_singleton,
    FractionalIdeal.count_coe K v (by simpa using hr)]

private theorem valuation_vanishes_outside_prime (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {r : 𝓞 K}
    (hr : r ∉ v.asIdeal) : min_as_double_indicator_sum v (algebraMap (𝓞 K) K r) = 0 := by
  have hr0 : r ≠ 0 := fun h => hr (h ▸ v.asIdeal.zero_mem)
  rw [valuation_of_ring_element_congruence_subgroups_units v hr0, Nat.cast_eq_zero]
  by_contra h
  have hs : Ideal.span {r} ≠ 0 := by simpa using hr0
  have := (Associates.count_ne_zero_iff_dvd hs v.irreducible).1 h
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem] at this
  exact hr this

private theorem valuation_of_relative_norm (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (J : Ideal (𝓞 M))
    (left_kernel_of_one_minus_eps : J ≠ ⊥) : ∃ m : ℕ, FractionalIdeal.count K v
      ((Ideal.relNorm (𝓞 K) J : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) =
      ((v.asIdeal.inertiaDegIn (𝓞 M) : ℕ) : ℤ) * m ∧
      (m ≠ 0 → ∃ Q : Ideal (𝓞 M), Q.IsMaximal ∧ Q.LiesOver v.asIdeal ∧ J ≤ Q) := by
  induction J using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl left_kernel_of_one_minus_eps
  | h₂ x hx =>
    rw [Ideal.isUnit_iff] at hx
    subst hx
    refine ⟨0, ?_, fun h => absurd rfl h⟩
    rw [Ideal.relNorm_top, FractionalIdeal.coeIdeal_top, FractionalIdeal.count_one]
    simp
  | h₃ a p ha hp ih =>
    obtain ⟨m, hm, h_m_ne_zero_2⟩ := ih ha
    have hp0 : p ≠ ⊥ := hp.ne_zero
    have hpr : p.IsPrime := (Ideal.prime_iff_isPrime hp0).1 hp
    have pm_intertwining : p.IsMaximal := hpr.isMaximal hp0
    have : p.LiesOver (p.under (𝓞 K)) := ⟨rfl⟩
    have hu0 : p.under (𝓞 K) ≠ ⊥ := by
      intro h
      have : p.LiesOver (⊥ : Ideal (𝓞 K)) := ⟨h.symm⟩
      exact hp0 (Ideal.eq_bot_of_liesOver_bot (𝓞 K) p)
    let w : IsDedekindDomain.HeightOneSpectrum (𝓞 K) := ⟨p.under (𝓞 K), inferInstance, hu0⟩
    have hrel : Ideal.relNorm (𝓞 K) p = w.asIdeal ^ p.inertiaDeg (𝓞 K) :=
      Ideal.relNorm_eq_pow_of_isMaximal p (p.under (𝓞 K))
    have hne1 : ((Ideal.relNorm (𝓞 K) p : Ideal (𝓞 K)) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 := by
      rw [FractionalIdeal.coeIdeal_ne_zero, Ne, Ideal.relNorm_eq_bot_iff]; exact hp0
    have hne2 : ((Ideal.relNorm (𝓞 K) a : Ideal (𝓞 K)) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 := by
      rw [FractionalIdeal.coeIdeal_ne_zero, Ne, Ideal.relNorm_eq_bot_iff]; exact ha
    rw [map_mul, FractionalIdeal.coeIdeal_mul, FractionalIdeal.count_mul K v hne1 hne2, hm,
      hrel, FractionalIdeal.coeIdeal_pow, FractionalIdeal.count_pow]
    classical
    rw [FractionalIdeal.count_maximal K v w]
    by_cases hw : w = v
    · have : p.LiesOver v.asIdeal := ⟨by rw [← hw]⟩
      have hf : v.asIdeal.inertiaDegIn (𝓞 M) = p.inertiaDeg (𝓞 K) :=
        Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal p Gal(M/K)
      refine ⟨m + 1, ?_, fun _ => ⟨p, pm_intertwining, inferInstance, Ideal.mul_le_left⟩⟩
      simp only [hw, ↓reduceIte]
      rw [hf]
      push_cast
      ring
    · refine ⟨m, ?_, fun h => ?_⟩
      · simp [hw]
      · obtain ⟨Q, hQ, h_q_exists_5, h_log_deriv⟩ := h_m_ne_zero_2 h
        exact ⟨Q, hQ, h_q_exists_5, le_trans Ideal.mul_le_right h_log_deriv⟩

private theorem valuation_of_unit_power (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (x : Kˣ) (n : ℤ) :
    min_as_double_indicator_sum v ((x ^ n : Kˣ) : K) = n * min_as_double_indicator_sum v (x : K) := by
  unfold min_as_double_indicator_sum
  cases n with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val,
      ← FractionalIdeal.spanSingleton_pow, FractionalIdeal.count_pow]
  | negSucc n =>
    rw [zpow_negSucc, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
      ← FractionalIdeal.spanSingleton_inv, ← FractionalIdeal.spanSingleton_pow,
      FractionalIdeal.count_inv, FractionalIdeal.count_pow, Int.negSucc_eq]
    push_cast
    ring

private theorem valuation_of_int_norm (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {r : 𝓞 M}
    (hr : r ≠ 0) : ∃ m : ℕ,
      min_as_double_indicator_sum v (algebraMap (𝓞 K) K (Algebra.intNorm (𝓞 K) (𝓞 M) r)) =
        ((v.asIdeal.inertiaDegIn (𝓞 M) : ℕ) : ℤ) * m ∧
      (m ≠ 0 → ∃ Q : Ideal (𝓞 M), Q.IsMaximal ∧ Q.LiesOver v.asIdeal ∧ r ∈ Q) := by
  unfold min_as_double_indicator_sum
  rw [← FractionalIdeal.coeIdeal_span_singleton, ← Ideal.relNorm_singleton]
  obtain ⟨m, hm, hQ⟩ := valuation_of_relative_norm (M := M) v (Ideal.span {r}) (by simpa using hr)
  refine ⟨m, hm, fun h => ?_⟩
  obtain ⟨Q, h1, h2, h3⟩ := hQ h
  exact ⟨Q, h1, h2, (Ideal.span_singleton_le_iff_mem Q).1 h3⟩

omit [IsGalois K M] in
private theorem norm_compatibility_congruence_subgroups_units (r : 𝓞 M) :
    Algebra.norm K (algebraMap (𝓞 M) M r) =
      algebraMap (𝓞 K) K (Algebra.intNorm (𝓞 K) (𝓞 M) r) :=
  (Algebra.algebraMap_intNorm (L := M) r).symm

private theorem inertia_degree_divides_unit_norm_valuation (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (y : Mˣ) :
    ((v.asIdeal.inertiaDegIn (𝓞 M) : ℕ) : ℤ) ∣ min_as_double_indicator_sum v (Algebra.norm K (y : M)) := by
  obtain ⟨x, z, hz, hxz⟩ := IsFractionRing.div_surjective (𝓞 M) (y : M)
  have norm_nonneg_z : z ≠ 0 := nonZeroDivisors.ne_zero hz
  have house_bound_z : algebraMap (𝓞 M) M z ≠ 0 := by simpa using norm_nonneg_z
  have y_mul_z_eq : (y : M) * algebraMap (𝓞 M) M z = algebraMap (𝓞 M) M x := by
    rw [← hxz]; field_simp
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at y_mul_z_eq
    exact mul_ne_zero y.ne_zero house_bound_z y_mul_z_eq
  have hN := congrArg (Algebra.norm K) y_mul_z_eq
  rw [map_mul, norm_compatibility_congruence_subgroups_units, norm_compatibility_congruence_subgroups_units] at hN
  have hc := count_additive_on_product v (x := Algebra.norm K (y : M))
    (y := algebraMap (𝓞 K) K (Algebra.intNorm (𝓞 K) (𝓞 M) z))
    (Algebra.norm_ne_zero_iff.2 y.ne_zero)
    (by rw [← norm_compatibility_congruence_subgroups_units]; exact Algebra.norm_ne_zero_iff.2 house_bound_z)
  rw [hN] at hc
  obtain ⟨m1, hm1, -⟩ := valuation_of_int_norm (M := M) v hx0
  obtain ⟨double_poly_map, exponential_inverse_for_level_two, -⟩ := valuation_of_int_norm (M := M) v norm_nonneg_z
  rw [hm1, exponential_inverse_for_level_two] at hc
  exact ⟨m1 - double_poly_map, by linarith⟩

private theorem zero_valuation_implies_unit_modulo_prime (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (b : Kˣ)
    (hb : min_as_double_indicator_sum v (b : K) = 0) : b ∈ congruence_unit_subgroup K v.asIdeal 0 := by
  obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (𝓞 K) (b : K)
  have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
  have y_hyp : algebraMap (𝓞 K) K y ≠ 0 := by simpa using hy0
  have b_mul_map_eq : (b : K) * algebraMap (𝓞 K) K y = algebraMap (𝓞 K) K x := by
    rw [← hxy]; field_simp
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at b_mul_map_eq
    exact mul_ne_zero b.ne_zero y_hyp b_mul_map_eq
  have hc := count_additive_on_product v b.ne_zero y_hyp
  rw [b_mul_map_eq, hb, zero_add, valuation_of_ring_element_congruence_subgroups_units v hx0, valuation_of_ring_element_congruence_subgroups_units v hy0, Nat.cast_inj] at hc
  have complex_sign_to_zmod2 : v.valuation K (b : K) = 1 := by
    have h1 := congrArg (v.valuation K) b_mul_map_eq
    rw [map_mul, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_if_neg hx0,
      v.intValuation_if_neg hy0, hc] at h1
    exact (mul_eq_right₀ (by simp)).1 h1
  obtain ⟨n, d, hnd⟩ := v.exists_primeCompl_mul_eq_of_integer (b : K) complex_sign_to_zmod2.le
  have hd : (d : 𝓞 K) ∉ v.asIdeal := d.2
  have hn : n ∉ v.asIdeal := by
    rw [← IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem (K := K), ← hnd, map_mul,
      complex_sign_to_zmod2, one_mul, IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem]
    exact hd
  exact (unit_membership_in_congruence_subgroup v.asIdeal 0 b).2 ⟨n, d, hn, hd, hnd, by simp⟩


theorem membership_criterion_via_valuation (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (a : Kˣ) :
    a ∈ congruence_unit_subgroup K v.asIdeal 0 ⊔ norm_units_subgroup K M ↔
      ((v.asIdeal.inertiaDegIn (𝓞 M) : ℕ) : ℤ) ∣
        FractionalIdeal.count K v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (a : K)) := by
  classical
  have hvm : v.asIdeal.IsMaximal := v.isMaximal
  constructor
  · intro h
    obtain ⟨x, hx, z, hz, rfl⟩ := Subgroup.mem_sup.1 h
    obtain ⟨y, rfl⟩ := hz
    obtain ⟨r, s, hr, hs, hrs, -⟩ := (unit_membership_in_congruence_subgroup v.asIdeal 0 x).1 hx
    have hs0 : s ≠ 0 := fun h0 => hs (h0 ▸ v.asIdeal.zero_mem)
    have hsK : algebraMap (𝓞 K) K s ≠ 0 := by simpa using hs0
    have hx0 : min_as_double_indicator_sum v (x : K) = 0 := by
      have := count_additive_on_product v x.ne_zero hsK
      rw [hrs, valuation_vanishes_outside_prime v hr, valuation_vanishes_outside_prime v hs] at this
      linarith
    have hN : (Units.map (Algebra.norm K : M →* K) y : K) = Algebra.norm K (y : M) := rfl
    change _ ∣ min_as_double_indicator_sum v ((x * Units.map (Algebra.norm K : M →* K) y : Kˣ) : K)
    rw [Units.val_mul, count_additive_on_product v x.ne_zero (Units.ne_zero _), hx0, zero_add, hN]
    exact inertia_degree_divides_unit_norm_valuation v y
  · rintro ⟨j, hj⟩
    change min_as_double_indicator_sum v (a : K) = _ at hj
    obtain ⟨Q, h_witness_exists_2, h_q_exists_5⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) v.asIdeal
    have h_log_height_nonneg_2 : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q
    have h_q_plus_one_bound : Q ≠ ⊤ := h_witness_exists_2.ne_top
    obtain ⟨π, h_level_bound, h_sum_eq_8⟩ := Ideal.exists_mem_pow_notMem_pow_succ Q h_log_height_nonneg_2 h_q_plus_one_bound 1
    rw [pow_one] at h_level_bound
    let S : Finset (Ideal (𝓞 M)) := (v.asIdeal.primesOver (𝓞 M)).toFinset
    have hSp : ∀ P ∈ S, P.IsPrime ∧ P.LiesOver v.asIdeal := fun P hP =>
      (Set.mem_toFinset (s := v.asIdeal.primesOver (𝓞 M))).1 hP
    have h_q_lt_two_pow : Q ∈ S := by
      simp only [S, Set.mem_toFinset]
      exact ⟨h_witness_exists_2.isPrime, h_q_exists_5⟩
    obtain ⟨α, hα⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := S) id
      (fun P => if P = Q then 2 else 1)
      (fun P hP => by
        obtain ⟨h1, h2⟩ := hSp P hP
        exact (Ideal.prime_iff_isPrime (Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P)).2 h1)
      (fun i _ j _ h => h) (fun P => if P.1 = Q then π else 1)
    have h_alpha_minus_pi : α - π ∈ Q ^ 2 := by simpa using hα Q h_q_lt_two_pow
    have h_upper_tail_bound : α ∈ Q := by
      have := Ideal.pow_le_self two_ne_zero h_alpha_minus_pi
      simpa using Q.add_mem this h_level_bound
    have h_alpha_not_in_sq : α ∉ Q ^ 2 := by
      intro h
      apply h_sum_eq_8
      simpa using (Q ^ 2).sub_mem h h_alpha_minus_pi
    have alpha_not_mem : ∀ P ∈ S, P ≠ Q → α ∉ P := by
      intro P hP hPQ h
      have h1 : α - 1 ∈ P := by simpa [hPQ] using hα P hP
      have : (1 : 𝓞 M) ∈ P := by simpa using P.sub_mem h h1
      exact (hSp P hP).1.ne_top ((Ideal.eq_top_iff_one P).2 this)
    have hα0 : α ≠ 0 := by
      rintro rfl
      exact h_alpha_not_in_sq (Q ^ 2).zero_mem
    obtain ⟨J, left_kernel_of_one_minus_eps⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem Q).2 h_upper_tail_bound)
    have j_squared_eq_neg_one : J ≠ ⊥ := by
      rintro rfl
      rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at left_kernel_of_one_minus_eps
      exact hα0 left_kernel_of_one_minus_eps
    obtain ⟨m, hm, h_m_ne_zero_2⟩ := valuation_of_relative_norm (M := M) v J j_squared_eq_neg_one
    have hm0 : m = 0 := by
      by_contra kernel_nonzero_2
      obtain ⟨Q', h_nat_degree_2, h_intro_18, h_ratio_bound_16⟩ := h_m_ne_zero_2 kernel_nonzero_2
      have mem_erase_right : Q' ∈ S := by
        simp only [S, Set.mem_toFinset]
        exact ⟨h_nat_degree_2.isPrime, h_intro_18⟩
      by_cases h_transpose_mul_inv : Q' = Q
      · subst h_transpose_mul_inv
        apply h_alpha_not_in_sq
        have : Ideal.span {α} ≤ Q' ^ 2 := by
          rw [left_kernel_of_one_minus_eps, pow_two]; exact Ideal.mul_mono_right h_ratio_bound_16
        exact (Ideal.span_singleton_le_iff_mem _).1 this
      · apply alpha_not_mem Q' mem_erase_right h_transpose_mul_inv
        have : Ideal.span {α} ≤ Q' := by
          rw [left_kernel_of_one_minus_eps]; exact le_trans Ideal.mul_le_right h_ratio_bound_16
        exact (Ideal.span_singleton_le_iff_mem _).1 this
    have hf : v.asIdeal.inertiaDegIn (𝓞 M) = Q.inertiaDeg (𝓞 K) :=
      Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal Q Gal(M/K)
    have hrel : Ideal.relNorm (𝓞 K) Q = v.asIdeal ^ Q.inertiaDeg (𝓞 K) :=
      Ideal.relNorm_eq_pow_of_isMaximal Q v.asIdeal
    have nonvanishing_persists : min_as_double_indicator_sum v (algebraMap (𝓞 K) K (Algebra.intNorm (𝓞 K) (𝓞 M) α)) =
        ((v.asIdeal.inertiaDegIn (𝓞 M) : ℕ) : ℤ) := by
      unfold min_as_double_indicator_sum
      have hne1 : ((Ideal.relNorm (𝓞 K) Q : Ideal (𝓞 K)) :
          FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 := by
        rw [FractionalIdeal.coeIdeal_ne_zero, Ne, Ideal.relNorm_eq_bot_iff]; exact h_log_height_nonneg_2
      have hne2 : ((Ideal.relNorm (𝓞 K) J : Ideal (𝓞 K)) :
          FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 := by
        rw [FractionalIdeal.coeIdeal_ne_zero, Ne, Ideal.relNorm_eq_bot_iff]; exact j_squared_eq_neg_one
      rw [← FractionalIdeal.coeIdeal_span_singleton, ← Ideal.relNorm_singleton, left_kernel_of_one_minus_eps, map_mul,
        FractionalIdeal.coeIdeal_mul, FractionalIdeal.count_mul K v hne1 hne2, hm, hm0, hrel,
        FractionalIdeal.coeIdeal_pow, FractionalIdeal.count_pow, FractionalIdeal.count_self, hf]
      simp
    have h_dvd : algebraMap (𝓞 M) M α ≠ 0 := by simpa using hα0
    let u : Mˣ := Units.mk0 (algebraMap (𝓞 M) M α) h_dvd
    let nu : Kˣ := Units.map (Algebra.norm K : M →* K) u
    have norm_sq_eq_3 : (nu : K) = algebraMap (𝓞 K) K (Algebra.intNorm (𝓞 K) (𝓞 M) α) :=
      norm_compatibility_congruence_subgroups_units α
    have h_norm_unit_mem : nu ∈ norm_units_subgroup K M := ⟨u, rfl⟩
    let b : Kˣ := a * (nu ^ j)⁻¹
    have hab : a = b * nu ^ j := by simp [b]
    have hb : min_as_double_indicator_sum v (b : K) = 0 := by
      have h1 := count_additive_on_product v b.ne_zero (nu ^ j).ne_zero
      rw [← Units.val_mul, ← hab, hj, valuation_of_unit_power, norm_sq_eq_3, nonvanishing_persists] at h1
      linarith
    rw [hab]
    exact Subgroup.mul_mem_sup (zero_valuation_implies_unit_modulo_prime v b hb) (Subgroup.zpow_mem _ h_norm_unit_mem j)

end congruence_subgroups_units

end artin_l_frobenius

end invariant_function_structure
