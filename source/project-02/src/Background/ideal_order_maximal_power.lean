import Mathlib

namespace ideal_sheaf_smooth_resolution

open IsLocalRing

variable {R S : Type*} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]

noncomputable def ideal_order (I : Ideal R) : ℕ∞ :=
  sSup ((fun n : ℕ => (n : ℕ∞)) '' {n : ℕ | I ≤ IsLocalRing.maximalIdeal R ^ n})

theorem ideal_order_le_iff_contained (I : Ideal R) (n : ℕ) :
    (n : ℕ∞) ≤ ideal_order I ↔ I ≤ IsLocalRing.maximalIdeal R ^ n := by
  have h_ih_result_5 : ideal_order I
      = sSup ((fun k : ℕ => (k : ℕ∞)) '' {k : ℕ | I ≤ IsLocalRing.maximalIdeal R ^ k}) := rfl
  constructor
  · intro h
    by_contra hI
    rw [h_ih_result_5] at h
    have hn : n ≠ 0 := by
      rintro rfl
      apply hI
      rw [pow_zero, Ideal.one_eq_top]
      exact le_top
    have hsup : sSup ((fun k : ℕ => (k : ℕ∞)) '' {k : ℕ | I ≤ IsLocalRing.maximalIdeal R ^ k})
        ≤ ((n - 1 : ℕ) : ℕ∞) := by
      apply sSup_le
      rintro x ⟨k, hk, rfl⟩
      have hk' : I ≤ IsLocalRing.maximalIdeal R ^ k := hk
      have main_result_q_submodule_and_formal_series : k < n := by
        by_contra main_result_q_submodule_and_formal_series
        push Not at main_result_q_submodule_and_formal_series
        exact hI (le_trans hk' (Ideal.pow_le_pow_right main_result_q_submodule_and_formal_series))
      have transfer_prop_a : k ≤ n - 1 := by omega
      show (k : ℕ∞) ≤ ((n - 1 : ℕ) : ℕ∞)
      exact_mod_cast transfer_prop_a
    have hcon : n ≤ n - 1 := by exact_mod_cast h.trans hsup
    omega
  · intro h
    rw [h_ih_result_5]
    exact le_sSup ⟨n, h, rfl⟩

theorem ideal_order_eq_top_iff (I : Ideal R) :
    ideal_order I = ⊤ ↔ ∀ n : ℕ, I ≤ IsLocalRing.maximalIdeal R ^ n := by
  constructor
  · intro h n
    rw [← ideal_order_le_iff_contained, h]
    exact le_top
  · intro h
    rw [ENat.eq_top_iff_forall_ge]
    intro n
    exact (ideal_order_le_iff_contained I n).mpr (h n)

theorem ideal_order_ge_one_iff (I : Ideal R) :
    1 ≤ ideal_order I ↔ I ≤ IsLocalRing.maximalIdeal R := by
  have h := ideal_order_le_iff_contained I 1
  rw [Nat.cast_one, pow_one] at h
  exact h

theorem ideal_order_ge_one_iff_ne_top (I : Ideal R) :
    1 ≤ ideal_order I ↔ I ≠ ⊤ := by
  rw [ideal_order_ge_one_iff]
  constructor
  · intro h hI
    rw [hI] at h
    exact (maximalIdeal.isMaximal R).ne_top (top_le_iff.mp h)
  · intro h
    exact IsLocalRing.le_maximalIdeal h

theorem ideal_order_eq_zero_iff (I : Ideal R) :
    ideal_order I = 0 ↔ ¬ I ≤ IsLocalRing.maximalIdeal R := by
  rw [← ideal_order_ge_one_iff, not_le, Order.lt_one_iff]

theorem ideal_order_top_is_zero : ideal_order (⊤ : Ideal R) = 0 := by
  by_contra h
  have h1 : (1 : ℕ∞) ≤ ideal_order (⊤ : Ideal R) := by
    rw [Order.one_le_iff_ne_zero]
    exact h
  rw [ideal_order_ge_one_iff_ne_top] at h1
  exact h1 rfl

theorem ideal_order_bot_is_top : ideal_order (⊥ : Ideal R) = ⊤ := by
  rw [ideal_order_eq_top_iff]
  intro n
  exact bot_le

theorem ideal_order_top_iff_bot_noetherian [IsNoetherianRing R] (I : Ideal R) :
    ideal_order I = ⊤ ↔ I = ⊥ := by
  rw [ideal_order_eq_top_iff]
  constructor
  · intro h
    have hle : I ≤ ⨅ n : ℕ, (IsLocalRing.maximalIdeal R) ^ n := le_iInf h
    have hbot : (⨅ n : ℕ, (IsLocalRing.maximalIdeal R) ^ n) = ⊥ :=
      Ideal.iInf_pow_eq_bot_of_isLocalRing _ (IsLocalRing.maximalIdeal.isMaximal R).ne_top
    rw [hbot] at hle
    exact le_bot_iff.mp hle
  · rintro rfl n
    exact bot_le

theorem ideal_order_ne_top_noetherian [IsNoetherianRing R] {I : Ideal R} (hI : I ≠ ⊥) :
    ideal_order I ≠ ⊤ := by
  intro h
  rw [ideal_order_eq_top_iff] at h
  have key : (⨅ n : ℕ, IsLocalRing.maximalIdeal R ^ n) = ⊥ :=
    Ideal.iInf_pow_eq_bot_of_isLocalRing (I := IsLocalRing.maximalIdeal R)
      (IsLocalRing.maximalIdeal.isMaximal R).ne_top
  have hle : I ≤ ⊥ := by
    rw [← key]
    exact le_iInf h
  exact hI (le_bot_iff.mp hle)

theorem ideal_order_finite_nat_noetherian [IsNoetherianRing R] {I : Ideal R} (hI : I ≠ ⊥) :
    ∃ n : ℕ, ideal_order I = (n : ℕ∞) := by
  have hbot : (⨅ n : ℕ, IsLocalRing.maximalIdeal R ^ n) = ⊥ := by
    apply Ideal.iInf_pow_eq_bot_of_isLocalRing
    exact (maximalIdeal.isMaximal R).ne_top
  have kernel_nonzero : ideal_order I ≠ ⊤ := by
    intro htop
    rw [ideal_order_eq_top_iff] at htop
    have hle : I ≤ ⨅ n : ℕ, IsLocalRing.maximalIdeal R ^ n := le_iInf htop
    rw [hbot, le_bot_iff] at hle
    exact hI hle
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp kernel_nonzero
  exact ⟨n, hn.symm⟩

theorem ideal_order_antitone_ideal_sheaf_smooth_resolution_2 {I J : Ideal R} (h : I ≤ J) : ideal_order J ≤ ideal_order I := by
  have hI : ideal_order I
      = sSup ((fun k : ℕ => (k : ℕ∞)) '' {k : ℕ | I ≤ IsLocalRing.maximalIdeal R ^ k}) := rfl
  have left_kernel_of_one_minus_eps : ideal_order J
      = sSup ((fun k : ℕ => (k : ℕ∞)) '' {k : ℕ | J ≤ IsLocalRing.maximalIdeal R ^ k}) := rfl
  rw [hI, left_kernel_of_one_minus_eps]
  apply sSup_le
  rintro x ⟨n, hn, rfl⟩
  have hn' : I ≤ IsLocalRing.maximalIdeal R ^ n := le_trans h hn
  exact le_sSup ⟨n, hn', rfl⟩

theorem ideal_order_antitone_ideal_sheaf_smooth_resolution_3 : Antitone (fun I : Ideal R => ideal_order I) := by
  intro I J h
  exact ideal_order_antitone_ideal_sheaf_smooth_resolution_2 h

theorem ideal_order_sup_min (I J : Ideal R) :
    ideal_order (I ⊔ J) = min (ideal_order I) (ideal_order J) := by
  apply le_antisymm
  · exact le_min (ideal_order_antitone_ideal_sheaf_smooth_resolution_2 (le_sup_left : I ≤ I ⊔ J))
      (ideal_order_antitone_ideal_sheaf_smooth_resolution_2 (le_sup_right : J ≤ I ⊔ J))
  · apply ENat.forall_natCast_le_iff_le.mp
    intro n hn
    rw [le_min_iff] at hn
    rw [ideal_order_le_iff_contained]
    exact sup_le ((ideal_order_le_iff_contained I n).mp hn.1) ((ideal_order_le_iff_contained J n).mp hn.2)

private theorem enat_add_le_of_nat_bounds {a b c : ℕ∞}
    (h : ∀ m n : ℕ, (m : ℕ∞) ≤ a → (n : ℕ∞) ≤ b → ((m + n : ℕ) : ℕ∞) ≤ c) : a + b ≤ c := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · have hc : c = ⊤ := by
      rw [ENat.eq_top_iff_forall_ge]
      intro n
      have hn := h n 0 le_top (by simp)
      simpa using hn
    rw [hc]
    exact le_top
  rcases eq_or_ne b ⊤ with rfl | hb
  · have hc : c = ⊤ := by
      rw [ENat.eq_top_iff_forall_ge]
      intro n
      have hn := h 0 n (by simp) le_top
      simpa using hn
    rw [hc]
    exact le_top
  lift a to ℕ using ha
  lift b to ℕ using hb
  have hab := h a b le_rfl le_rfl
  simpa using hab

theorem ideal_order_mul_subadditive (I J : Ideal R) :
    ideal_order I + ideal_order J ≤ ideal_order (I * J) := by
  refine enat_add_le_of_nat_bounds (fun m n hm hn => ?_)
  rw [ideal_order_le_iff_contained] at hm hn ⊢
  rw [pow_add]
  exact Ideal.mul_mono hm hn

theorem ideal_order_pow_bound (I : Ideal R) (c : ℕ) :
    (c : ℕ∞) * ideal_order I ≤ ideal_order (I ^ c) := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · rw [Nat.cast_zero, zero_mul]
    exact zero_le
  · have hc1 : 1 ≤ c := hc
    rcases eq_or_ne (ideal_order I) ⊤ with hI | hI
    · have h_ideal_power_bound : ∀ n : ℕ, I ≤ IsLocalRing.maximalIdeal R ^ n :=
        (ideal_order_eq_top_iff I).mp hI
      have htop : ideal_order (I ^ c) = ⊤ := by
        rw [ideal_order_eq_top_iff]
        intro n
        have h1 : I ^ c ≤ I ^ 1 := Ideal.pow_le_pow_right hc1
        rw [pow_one] at h1
        exact le_trans h1 (h_ideal_power_bound n)
      rw [htop]
      exact le_top
    · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hI
      have algebraic_indep_on : I ≤ IsLocalRing.maximalIdeal R ^ k := (ideal_order_le_iff_contained I k).mp hk.le
      rw [← hk, ← Nat.cast_mul, ideal_order_le_iff_contained]
      calc I ^ c ≤ (IsLocalRing.maximalIdeal R ^ k) ^ c :=
            Ideal.pow_right_mono algebraic_indep_on c
        _ = IsLocalRing.maximalIdeal R ^ (c * k) := by rw [← pow_mul, mul_comm k c]

private theorem maximal_ideal_pow_map_le (f : R →+* S)
    (hf : (IsLocalRing.maximalIdeal R).map f ≤ IsLocalRing.maximalIdeal S) (n : ℕ) :
    ((IsLocalRing.maximalIdeal R) ^ n).map f ≤ (IsLocalRing.maximalIdeal S) ^ n := by
  induction n with
  | zero =>
      have hS : (IsLocalRing.maximalIdeal S) ^ 0 = (⊤ : Ideal S) := by
        rw [pow_zero, Ideal.one_eq_top]
      rw [hS]
      exact le_top
  | succ n ih =>
      rw [pow_succ, pow_succ, Ideal.map_mul]
      exact Ideal.mul_mono ih hf

theorem ideal_order_map_le (f : R →+* S)
    (hf : (IsLocalRing.maximalIdeal R).map f ≤ IsLocalRing.maximalIdeal S) (I : Ideal R) :
    ideal_order I ≤ ideal_order (I.map f) := by
  refine ENat.forall_natCast_le_iff_le.mp (fun n hn => ?_)
  rw [ideal_order_le_iff_contained] at hn ⊢
  exact le_trans (Ideal.map_mono hn) (maximal_ideal_pow_map_le f hf n)

noncomputable def element_order (x : R) : ℕ∞ :=
  sSup ((fun n : ℕ => (n : ℕ∞)) '' {n : ℕ | x ∈ IsLocalRing.maximalIdeal R ^ n})

theorem element_order_le_iff_mem_pow (x : R) (n : ℕ) :
    (n : ℕ∞) ≤ element_order x ↔ x ∈ IsLocalRing.maximalIdeal R ^ n := by
  have h_ih_result_5 : element_order x
      = sSup ((fun k : ℕ => (k : ℕ∞)) '' {k : ℕ | x ∈ IsLocalRing.maximalIdeal R ^ k}) := rfl
  constructor
  · intro h
    by_contra hx
    rw [h_ih_result_5] at h
    have hn : n ≠ 0 := by
      rintro rfl
      apply hx
      rw [pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    have hsup : sSup ((fun k : ℕ => (k : ℕ∞)) '' {k : ℕ | x ∈ IsLocalRing.maximalIdeal R ^ k})
        ≤ ((n - 1 : ℕ) : ℕ∞) := by
      apply sSup_le
      rintro y ⟨k, hk, rfl⟩
      have hk' : x ∈ IsLocalRing.maximalIdeal R ^ k := hk
      have main_result_q_submodule_and_formal_series : k < n := by
        by_contra main_result_q_submodule_and_formal_series
        push Not at main_result_q_submodule_and_formal_series
        exact hx ((Ideal.pow_le_pow_right main_result_q_submodule_and_formal_series) hk')
      have transfer_prop_a : k ≤ n - 1 := by omega
      show (k : ℕ∞) ≤ ((n - 1 : ℕ) : ℕ∞)
      exact_mod_cast transfer_prop_a
    have hcon : n ≤ n - 1 := by exact_mod_cast h.trans hsup
    omega
  · intro h
    rw [h_ih_result_5]
    exact le_sSup ⟨n, h, rfl⟩

theorem element_order_zero : element_order (0 : R) = ⊤ := by
  have h_ih_result_5 : element_order (0 : R)
      = sSup ((fun n : ℕ => (n : ℕ∞)) ''
        {n : ℕ | (0 : R) ∈ IsLocalRing.maximalIdeal R ^ n}) := rfl
  rw [ENat.eq_top_iff_forall_ge]
  intro n
  have hmem : n ∈ {k : ℕ | (0 : R) ∈ IsLocalRing.maximalIdeal R ^ k} := by
    simp only [Set.mem_ofPred_eq]
    exact Submodule.zero_mem _
  rw [h_ih_result_5]
  exact le_sSup ⟨n, hmem, rfl⟩

theorem element_order_one : element_order (1 : R) = 0 := by
  have h := element_order_le_iff_mem_pow (1 : R) 1
  rw [Nat.cast_one, pow_one] at h
  have hx : (1 : R) ∉ IsLocalRing.maximalIdeal R := by
    intro hmem
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top
      ((Ideal.eq_top_iff_one (IsLocalRing.maximalIdeal R)).mpr hmem)
  have hnot : ¬ ((1 : ℕ∞) ≤ element_order (1 : R)) := fun hle => hx (h.mp hle)
  exact Order.lt_one_iff.mp (not_le.mp hnot)

theorem ideal_order_eq_iInf_element_order (I : Ideal R) :
    ideal_order I = ⨅ x : I, element_order (x : R) := by
  apply le_antisymm
  · refine le_iInf (fun x => ?_)
    refine ENat.forall_natCast_le_iff_le.mp (fun n hn => ?_)
    rw [ideal_order_le_iff_contained] at hn
    rw [element_order_le_iff_mem_pow]
    exact hn x.2
  · refine ENat.forall_natCast_le_iff_le.mp (fun n hn => ?_)
    rw [ideal_order_le_iff_contained]
    intro y hy
    have h : (n : ℕ∞) ≤ element_order ((⟨y, hy⟩ : I) : R) :=
      hn.trans (iInf_le (fun x : I => element_order (x : R)) ⟨y, hy⟩)
    exact (element_order_le_iff_mem_pow y n).mp h

end ideal_sheaf_smooth_resolution
