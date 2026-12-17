module
public import Proofs.matrix_subobject_actions

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ring_like_structure_on_relation) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem p_adic_approximation_decomposition [IsDedekindDomain O] {P : Nat.Primes} {ε : ℕ → O} (hε : telescoping_sequence P ε)
    (𝔓 : Ideal O) [𝔓.IsPrime] (val : O → ℕ)
    (complex_sign_to_zmod2 : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : O) = 1)
    (epsilon_minus_one_mem : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (h_prime_ideal_2 : Ideal O), h_prime_ideal_2.IsPrime → ((P : ℕ) : O) ∈ h_prime_ideal_2 → h_prime_ideal_2 ≠ 𝔓 → ε N ∈ h_prime_ideal_2 ^ N)
    (a : O) (ha : a ≠ 0) (N : ℕ) :
    (∃ c x : O, a = ((P : ℕ) : O) ^ val a * c + x ∧ x * ε N ∈ Ideal.span {((P : ℕ) : O) ^ N}) ∧
    (∃ c x : O, ((P : ℕ) : O) ^ val a = a * c + x ∧ x * ε N ∈ Ideal.span {((P : ℕ) : O) ^ N}) := by
  classical
  set p : O := ((P : ℕ) : O) with min_fac_def
  rcases Nat.eq_zero_or_pos N with valuation_bound_submodule_2 | h_pos_n
  · subst valuation_bound_submodule_2
    exact ⟨⟨0, a, by simp, by simp⟩, ⟨0, p ^ val a, by simp, by simp⟩⟩
  have hN : N ≠ 0 := h_pos_n.ne'
  by_cases hp0 : p = 0
  · by_cases h_witness_3_3 : 𝔓 = ⊥
    · have boolean_component_weight : val a = 0 := by
        by_contra h
        have h1 := (complex_sign_to_zmod2 a ha 1).2 (Nat.one_le_iff_ne_zero.2 h)
        rw [pow_one, h_witness_3_3] at h1
        exact ha ((Submodule.mem_bot _).1 h1)
      have epsilon_n_eq_one : ε N = 1 := by
        have h1 := epsilon_minus_one_mem N
        rw [h_witness_3_3] at h1
        exact sub_eq_zero.1 ((Submodule.mem_bot _).1 (Ideal.pow_le_self hN h1))
      have hunit : IsUnit a := by
        by_contra hu
        obtain ⟨𝔪, hm, ham⟩ :=
          Ideal.exists_le_maximal (Ideal.span {a}) (by rwa [Ne, Ideal.span_singleton_eq_top])
        have mem_span_singleton_2 : a ∈ 𝔪 := ham (Ideal.mem_span_singleton_self a)
        have kernel_nonzero_2 : 𝔪 ≠ 𝔓 := by
          rw [h_witness_3_3]
          rintro rfl
          exact ha ((Submodule.mem_bot _).1 mem_span_singleton_2)
        have h1 := hε0 N 𝔪 hm.isPrime (by rw [hp0]; exact 𝔪.zero_mem) kernel_nonzero_2
        rw [epsilon_n_eq_one] at h1
        exact hm.ne_top ((Ideal.eq_top_iff_one _).2 (Ideal.pow_le_self hN h1))
      obtain ⟨u, hu⟩ := hunit
      refine ⟨⟨a, 0, by rw [boolean_component_weight]; simp, by simp⟩, ⟨(↑u⁻¹ : O), 0, ?_, by simp⟩⟩
      rw [boolean_component_weight, ← hu]
      simp
    · have epsilon_zero : ε N = 0 := by
        have h1 := hε0 N ⊥ inferInstance (by rw [hp0]; exact Submodule.zero_mem _) (Ne.symm h_witness_3_3)
        exact (Submodule.mem_bot _).1 (Ideal.pow_le_self hN h1)
      exact ⟨⟨0, a, by simp, by simp [epsilon_zero]⟩, ⟨0, p ^ val a, by simp, by simp [epsilon_zero]⟩⟩
  have h_p_in_primes : p ∈ 𝔓 := by
    have h1 := (complex_sign_to_zmod2 p hp0 1).2 (by rw [hP])
    rwa [pow_one] at h1
  have h_pr_ne_bot : 𝔓 ≠ ⊥ := fun h => hp0 (by rw [h] at h_p_in_primes; exact (Submodule.mem_bot _).1 h_p_in_primes)
  have hmax : 𝔓.IsMaximal := Ideal.IsPrime.isMaximal inferInstance h_pr_ne_bot
  have hcop : ∀ S : Ideal O, ¬ S ≤ 𝔓 → 𝔓 ⊔ S = ⊤ := fun S hS => by
    by_contra h
    exact hS (le_sup_right.trans (hmax.eq_of_le h le_sup_left).symm.le)
  have hL : ∀ (S : Ideal O) (k : ℕ), 𝔓 ⊔ S = ⊤ → 𝔓 ^ k ≤ 𝔓 ^ k * S ⊔ 𝔓 ^ N := by
    intro S k hS
    rcases le_total N k with hk | hk
    · exact (Ideal.pow_le_pow_right hk).trans le_sup_right
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      have h1 : S ⊔ 𝔓 ^ m = ⊤ :=
        Ideal.isCoprime_iff_sup_eq.1 ((Ideal.isCoprime_iff_sup_eq.2 hS).pow_left).symm
      calc 𝔓 ^ k = 𝔓 ^ k * (S ⊔ 𝔓 ^ m) := by rw [h1, Ideal.mul_top]
        _ = 𝔓 ^ k * S ⊔ 𝔓 ^ (k + m) := by rw [Ideal.mul_sup, pow_add]
        _ ≤ _ := le_rfl
  have hfac : ∀ y : O, y ≠ 0 → ∃ S : Ideal O, Ideal.span {y} = 𝔓 ^ val y * S ∧ 𝔓 ⊔ S = ⊤ := by
    intro y hy
    have hle : Ideal.span {y} ≤ 𝔓 ^ val y :=
      (Ideal.span_singleton_le_iff_mem _).2 ((complex_sign_to_zmod2 y hy _).2 le_rfl)
    obtain ⟨S, hS⟩ := Ideal.dvd_iff_le.2 hle
    refine ⟨S, hS, hcop S fun h => ?_⟩
    have h2 : y ∈ 𝔓 ^ (val y + 1) := by
      rw [pow_succ]
      have h3 : Ideal.span {y} ≤ 𝔓 ^ val y * 𝔓 := hS.le.trans (Ideal.mul_mono_right h)
      exact h3 (Ideal.mem_span_singleton_self y)
    have h4 := (complex_sign_to_zmod2 y hy _).1 h2
    omega
  have ideal_span_decomposition : ∀ (y z : O), z ∈ Ideal.span {y} ⊔ 𝔓 ^ N → ∃ c x : O, z = y * c + x ∧ x ∈ 𝔓 ^ N := by
    intro y z hz
    obtain ⟨u, hu, v, boolean_component_weight, rfl⟩ := Submodule.mem_sup.1 hz
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hu
    exact ⟨c, v, rfl, boolean_component_weight⟩
  obtain ⟨R, hR, h_transform_set⟩ := hfac p hp0
  rw [hP, pow_one] at hR
  have h_abs_norm_pos : Ideal.span {p ^ N} = 𝔓 ^ N * R ^ N := by
    rw [← Ideal.span_singleton_pow, hR, mul_pow]
  have h_nonneg_ratio_5 : ε N ∈ R ^ N := by
    have co_intertwining : Ideal.span {1 - ε N} ⊔ R = ⊤ := by
      by_contra h
      obtain ⟨𝔪, hm, hle⟩ := Ideal.exists_le_maximal _ h
      have h_le_m : R ≤ 𝔪 := le_sup_right.trans hle
      have h1 : 1 - ε N ∈ 𝔪 := hle (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
      have p_in_m : p ∈ 𝔪 := by
        have h2 : p ∈ Ideal.span {p} := Ideal.mem_span_singleton_self p
        rw [hR] at h2
        exact h_le_m ((Ideal.mul_le_right : 𝔓 * R ≤ R) h2)
      have kernel_nonzero_2 : 𝔪 ≠ 𝔓 := by
        intro h
        apply hm.ne_top
        rw [eq_top_iff, ← h_transform_set]
        exact sup_le h.ge h_le_m
      have eps_in_max_ideal : ε N ∈ 𝔪 := Ideal.pow_le_self hN (hε0 N 𝔪 hm.isPrime p_in_m kernel_nonzero_2)
      exact hm.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using 𝔪.add_mem h1 eps_in_max_ideal))
    have h_validity : Ideal.span {1 - ε N} ⊔ R ^ N = ⊤ :=
      Ideal.isCoprime_iff_sup_eq.1 ((Ideal.isCoprime_iff_sup_eq.2 co_intertwining).pow_right)
    have house_one_le_one_house_function_and_theta_polynomials : (1 : O) ∈ Ideal.span {1 - ε N} ⊔ R ^ N := by rw [h_validity]; exact Submodule.mem_top
    obtain ⟨u, hu, r, hr, nonvanishing_on_closed_ball⟩ := Submodule.mem_sup.1 house_one_le_one_house_function_and_theta_polynomials
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton.1 hu
    have h_sqrt_pos : ε N * ε N - ε N ∈ Ideal.span {p ^ N} := (hε N).1
    have hsq : ε N * ε N - ε N ∈ R ^ N := by
      rw [h_abs_norm_pos] at h_sqrt_pos
      exact (Ideal.mul_le_right : 𝔓 ^ N * R ^ N ≤ R ^ N) h_sqrt_pos
    have he : ε N = -((ε N * ε N - ε N) * d) + ε N * r := by
      calc ε N = ε N * 1 := (mul_one _).symm
        _ = ε N * ((1 - ε N) * d + r) := by rw [nonvanishing_on_closed_ball]
        _ = _ := by ring
    rw [he]
    exact Ideal.add_mem _ ((Ideal.neg_mem_iff _).2 (Ideal.mul_mem_right _ _ hsq))
      (Ideal.mul_mem_left _ _ hr)
  have hK : ∀ x ∈ 𝔓 ^ N, x * ε N ∈ Ideal.span {p ^ N} := by
    intro x hx
    have hc : 𝔓 ^ N ⊔ R ^ N = ⊤ :=
      Ideal.isCoprime_iff_sup_eq.1 (Ideal.isCoprime_iff_sup_eq.2 h_transform_set).pow
    rw [h_abs_norm_pos, Ideal.mul_eq_inf_of_coprime hc]
    exact Ideal.mem_inf.2 ⟨Ideal.mul_mem_right _ _ hx, Ideal.mul_mem_left _ _ h_nonneg_ratio_5⟩
  obtain ⟨spectral_height_and_semilinear_maps, h_pair_9, semilinear_maps⟩ := hfac a ha
  have hpn : Ideal.span {p ^ val a} = 𝔓 ^ val a * R ^ val a := by
    rw [← Ideal.span_singleton_pow, hR, mul_pow]
  have h_integrally_closed : 𝔓 ⊔ R ^ val a = ⊤ :=
    Ideal.isCoprime_iff_sup_eq.1 (Ideal.isCoprime_iff_sup_eq.2 h_transform_set).pow_right
  constructor
  · have hmem : a ∈ Ideal.span {p ^ val a} ⊔ 𝔓 ^ N := by
      rw [hpn]
      exact hL _ _ h_integrally_closed ((complex_sign_to_zmod2 a ha _).2 le_rfl)
    obtain ⟨c, x, h1, h2⟩ := ideal_span_decomposition _ _ hmem
    exact ⟨c, x, h1, hK x h2⟩
  · have hmem : p ^ val a ∈ Ideal.span {a} ⊔ 𝔓 ^ N := by
      rw [h_pair_9]
      exact hL _ _ semilinear_maps (Ideal.pow_mem_pow h_p_in_primes _)
    obtain ⟨c, x, h1, h2⟩ := ideal_span_decomposition _ _ hmem
    exact ⟨c, x, h1, hK x h2⟩

end additive_combinatorics_sieve.Field
