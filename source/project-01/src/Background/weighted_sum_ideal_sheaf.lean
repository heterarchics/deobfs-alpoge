import Mathlib
import Background.differential_ideal_closure

namespace ideal_sheaf_smooth_resolution

def weighted_sum_ideal_sheaf_smooth_resolution (m : ℕ) (c : ℕ → ℕ) : ℕ := ∑ j ∈ Finset.range m, (m - j) * c j

theorem weighted_sum_unfold (m : ℕ) (c : ℕ → ℕ) :
    weighted_sum_ideal_sheaf_smooth_resolution m c = ∑ j ∈ Finset.range m, (m - j) * c j := rfl

theorem weighted_sum_add_pointwise (m : ℕ) (c d : ℕ → ℕ) :
    weighted_sum_ideal_sheaf_smooth_resolution m (fun j => c j + d j) = weighted_sum_ideal_sheaf_smooth_resolution m c + weighted_sum_ideal_sheaf_smooth_resolution m d := by
  simp [weighted_sum_ideal_sheaf_smooth_resolution, Nat.mul_add, Finset.sum_add_distrib]

theorem weighted_sum_add_pi (m : ℕ) (c d : ℕ → ℕ) :
    weighted_sum_ideal_sheaf_smooth_resolution m (c + d) = weighted_sum_ideal_sheaf_smooth_resolution m c + weighted_sum_ideal_sheaf_smooth_resolution m d :=
  weighted_sum_add_pointwise m c d

theorem weighted_sum_smul_nat (m n : ℕ) (c : ℕ → ℕ) :
    weighted_sum_ideal_sheaf_smooth_resolution m (fun j => n * c j) = n * weighted_sum_ideal_sheaf_smooth_resolution m c := by
  simp [weighted_sum_ideal_sheaf_smooth_resolution, Finset.mul_sum, Nat.mul_left_comm]

theorem weighted_sum_smul_pi (m n : ℕ) (c : ℕ → ℕ) :
    weighted_sum_ideal_sheaf_smooth_resolution m (n • c) = n * weighted_sum_ideal_sheaf_smooth_resolution m c := by
  have : (n • c) = fun j => n * c j := by
    funext j
    simp [Pi.smul_apply, smul_eq_mul]
  rw [this, weighted_sum_smul_nat]

theorem weighted_sum_single_ideal_sheaf_smooth_resolution (m i : ℕ) (hi : i ∈ Finset.range m) :
    weighted_sum_ideal_sheaf_smooth_resolution m (Pi.single i 1) = m - i := by
  rw [weighted_sum_unfold, Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · intro hni
    exact absurd hi hni

theorem list_prod_eq_finset_prod {M : Type*} [CommMonoid M] (f : ℕ → M) (m : ℕ) :
    (List.map f (List.range m)).prod = ∏ j ∈ Finset.range m, f j := by
  induction m with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.prod_append, ih, Finset.prod_range_succ]
      simp

section section_start_32

variable (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]

def ideal_power_product (J : Ideal S) (m : ℕ) (c : ℕ → ℕ) : Ideal S :=
  ∏ j ∈ Finset.range m, jacobic_iterate k j J ^ c j

theorem ideal_power_product_unfold (J : Ideal S) (m : ℕ) (c : ℕ → ℕ) :
    ideal_power_product k J m c = ∏ j ∈ Finset.range m, jacobic_iterate k j J ^ c j := rfl

theorem ideal_power_product_zero_exponent (J : Ideal S) (m : ℕ) :
    ideal_power_product k J m (fun _ => 0) = ⊤ := by
  simp [ideal_power_product_unfold, Ideal.one_eq_top]

theorem ideal_power_product_mul_add (J : Ideal S) (m : ℕ) (c d : ℕ → ℕ) :
    ideal_power_product k J m c * ideal_power_product k J m d = ideal_power_product k J m (fun j => c j + d j) := by
  rw [ideal_power_product_unfold, ideal_power_product_unfold, ideal_power_product_unfold, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => (pow_add _ _ _).symm

theorem ideal_power_product_mul_pi_add (J : Ideal S) (m : ℕ) (c d : ℕ → ℕ) :
    ideal_power_product k J m c * ideal_power_product k J m d = ideal_power_product k J m (c + d) :=
  ideal_power_product_mul_add k J m c d

private theorem ideal_product_pow_distribute (J : Ideal S) (m n : ℕ) (c : ℕ → ℕ) :
    (∏ j ∈ Finset.range m, jacobic_iterate k j J ^ c j) ^ n
      = ∏ j ∈ Finset.range m, jacobic_iterate k j J ^ (n * c j) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.prod_range_succ, mul_pow, ih, Finset.prod_range_succ, ← pow_mul,
        Nat.mul_comm (c m) n]

theorem ideal_power_product_pow (J : Ideal S) (m n : ℕ) (c : ℕ → ℕ) :
    ideal_power_product k J m c ^ n = ideal_power_product k J m (fun j => n * c j) := by
  rw [ideal_power_product_unfold, ideal_power_product_unfold]
  exact ideal_product_pow_distribute k J m n c

theorem ideal_power_product_pow_smul (J : Ideal S) (m n : ℕ) (c : ℕ → ℕ) :
    ideal_power_product k J m c ^ n = ideal_power_product k J m (n • c) := by
  have h : (n • c) = fun j => n * c j := by
    funext j
    simp [Pi.smul_apply, smul_eq_mul]
  rw [h, ideal_power_product_pow]

theorem ideal_power_product_single (J : Ideal S) (m i : ℕ) (hi : i ∈ Finset.range m) :
    ideal_power_product k J m (Pi.single i 1) = jacobic_iterate k i J := by
  rw [ideal_power_product_unfold, Finset.prod_eq_single i]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · intro hni
    exact absurd hi hni

def ideal_sup_weighted_product (J : Ideal S) (m s : ℕ) : Ideal S :=
  ⨆ c : ℕ → ℕ, ⨆ _ : s ≤ weighted_sum_ideal_sheaf_smooth_resolution m c, ideal_power_product k J m c

theorem ordinary_ideal_power_equals_sup (J : Ideal S) (m s : ℕ) :
    ideal_sup_weighted_product k J m s = ⨆ c : ℕ → ℕ, ⨆ _ : s ≤ weighted_sum_ideal_sheaf_smooth_resolution m c, ideal_power_product k J m c := rfl

theorem indexed_ideal_le_ordinary_power (J : Ideal S) (m s : ℕ) (c : ℕ → ℕ)
    (hc : s ≤ weighted_sum_ideal_sheaf_smooth_resolution m c) : ideal_power_product k J m c ≤ ideal_sup_weighted_product k J m s :=
  le_iSup_of_le c (le_iSup_of_le hc le_rfl)

theorem ordinary_power_le_iff (J : Ideal S) (m s : ℕ) (K : Ideal S) :
    ideal_sup_weighted_product k J m s ≤ K ↔ ∀ c : ℕ → ℕ, s ≤ weighted_sum_ideal_sheaf_smooth_resolution m c → ideal_power_product k J m c ≤ K := by
  constructor
  · intro h c hc
    exact le_trans (indexed_ideal_le_ordinary_power k J m s c hc) h
  · intro h
    exact iSup_le fun c => iSup_le fun hc => h c hc

theorem ordinary_power_zero_is_top (J : Ideal S) (m : ℕ) : ideal_sup_weighted_product k J m 0 = ⊤ := by
  refine eq_top_iff.mpr ?_
  rw [← ideal_power_product_zero_exponent k J m]
  exact indexed_ideal_le_ordinary_power k J m 0 (fun _ => 0) (Nat.zero_le _)

theorem ordinary_power_antitone (J : Ideal S) (m : ℕ) {s t : ℕ} (h : s ≤ t) :
    ideal_sup_weighted_product k J m t ≤ ideal_sup_weighted_product k J m s := by
  rw [ordinary_power_le_iff]
  intro c hc
  exact indexed_ideal_le_ordinary_power k J m s c (le_trans h hc)

theorem ordinary_power_product_bound (J : Ideal S) (m s t : ℕ) :
    ideal_sup_weighted_product k J m s * ideal_sup_weighted_product k J m t ≤ ideal_sup_weighted_product k J m (s + t) := by
  rw [ordinary_ideal_power_equals_sup, ordinary_ideal_power_equals_sup, Submodule.iSup_mul]
  refine iSup_le fun c => ?_
  rw [Submodule.iSup_mul]
  refine iSup_le fun hc => ?_
  rw [Submodule.mul_iSup]
  refine iSup_le fun d => ?_
  rw [Submodule.mul_iSup]
  refine iSup_le fun hd => ?_
  rw [ideal_power_product_mul_add]
  refine indexed_ideal_le_ordinary_power k J m _ _ ?_
  rw [weighted_sum_add_pointwise]
  exact Nat.add_le_add hc hd

private theorem ideal_mul_sup_distributes {R : Type*} [CommRing R] (B X Y T : Ideal R)
    (hX : B * X ≤ T) (hY : B * Y ≤ T) : B * (X ⊔ Y) ≤ T := by
  refine Ideal.mul_le.mpr ?_
  intro b hb z hz
  rcases Submodule.mem_sup.mp hz with ⟨x, hx, y, hy, rfl⟩
  rw [mul_add]
  exact Submodule.add_mem T (hX (Ideal.mul_mem_mul hb hx)) (hY (Ideal.mul_mem_mul hb hy))

private theorem integral_closure_of_one_is_one {A : Type*} [CommRing A] {R : Type*} [CommRing R]
    [Algebra A R] : derivation_closure_ideal A (1 : Ideal R) = 1 := by
  rw [Ideal.one_eq_top]
  exact differential_ideal_top A

private theorem weight_increment_at_index (m i : ℕ) (hi : i < m) (c d : ℕ → ℕ)
    (kernel_nonzero : ∀ j, j ≠ i → d j = c j) (hdi : d i + 1 = c i) :
    weighted_sum_ideal_sheaf_smooth_resolution m c = weighted_sum_ideal_sheaf_smooth_resolution m d + (m - i) := by
  have hmem : i ∈ Finset.range m := Finset.mem_range.mpr hi
  have h_sheaf_smooth_resolution : weighted_sum_ideal_sheaf_smooth_resolution m c
      = (m - i) * c i + ∑ j ∈ (Finset.range m).erase i, (m - j) * c j := by
    rw [weighted_sum_unfold]
    exact (Finset.add_sum_erase (Finset.range m) (fun j => (m - j) * c j) hmem).symm
  have weighted_sum_ideal : weighted_sum_ideal_sheaf_smooth_resolution m d
      = (m - i) * d i + ∑ j ∈ (Finset.range m).erase i, (m - j) * d j := by
    rw [weighted_sum_unfold]
    exact (Finset.add_sum_erase (Finset.range m) (fun j => (m - j) * d j) hmem).symm
  have h3 : ∑ j ∈ (Finset.range m).erase i, (m - j) * d j
      = ∑ j ∈ (Finset.range m).erase i, (m - j) * c j :=
    Finset.sum_congr rfl fun j hj => by rw [kernel_nonzero j (Finset.ne_of_mem_erase hj)]
  rw [h_sheaf_smooth_resolution, weighted_sum_ideal, h3, ← hdi]
  ring

private theorem indexed_ideal_increment_at_index {A : Type*} [CommRing A] {R : Type*} [CommRing R]
    [Algebra A R] (J : Ideal R) (m i : ℕ) (hi : i < m) (c d : ℕ → ℕ)
    (kernel_nonzero : ∀ j, j ≠ i → d j = c j) (hdi : d i = c i + 1) :
    ideal_power_product A J m d = jacobic_iterate A i J * ideal_power_product A J m c := by
  have hmem : i ∈ Finset.range m := Finset.mem_range.mpr hi
  have weighted_sum_ideal : ideal_power_product A J m d
      = jacobic_iterate A i J ^ d i *
        ∏ j ∈ (Finset.range m).erase i, jacobic_iterate A j J ^ d j := by
    rw [ideal_power_product_unfold]
    exact (Finset.mul_prod_erase (Finset.range m) (fun j => jacobic_iterate A j J ^ d j) hmem).symm
  have h_sheaf_smooth_resolution : ideal_power_product A J m c
      = jacobic_iterate A i J ^ c i *
        ∏ j ∈ (Finset.range m).erase i, jacobic_iterate A j J ^ c j := by
    rw [ideal_power_product_unfold]
    exact (Finset.mul_prod_erase (Finset.range m) (fun j => jacobic_iterate A j J ^ c j) hmem).symm
  have h3 : ∏ j ∈ (Finset.range m).erase i, jacobic_iterate A j J ^ d j
      = ∏ j ∈ (Finset.range m).erase i, jacobic_iterate A j J ^ c j :=
    Finset.prod_congr rfl fun j hj => by rw [kernel_nonzero j (Finset.ne_of_mem_erase hj)]
  rw [weighted_sum_ideal, h_sheaf_smooth_resolution, h3, hdi, pow_succ]
  simp only [mul_comm, mul_assoc]

private theorem frobenius_times_indexed_le_ordinary {A : Type*} [CommRing A] {R : Type*}
    [CommRing R] [Algebra A R] (J : Ideal R) (m s i : ℕ) (hi : i < m) (c d : ℕ → ℕ)
    (kernel_nonzero : ∀ j, j ≠ i → d j = c j) (hdi : d i + 1 = c i) (hc : s + 1 ≤ weighted_sum_ideal_sheaf_smooth_resolution m c) :
    jacobic_iterate A (i + 1) J * ideal_power_product A J m d ≤ ideal_sup_weighted_product A J m s := by
  have hw : weighted_sum_ideal_sheaf_smooth_resolution m c = weighted_sum_ideal_sheaf_smooth_resolution m d + (m - i) :=
    weight_increment_at_index m i hi c d kernel_nonzero hdi
  rcases Nat.lt_or_ge (i + 1) m with hlt | independent_on_Z
  · have hmono : ideal_power_product A J m (fun j => if j = i + 1 then d j + 1 else d j)
        = jacobic_iterate A (i + 1) J * ideal_power_product A J m d :=
      indexed_ideal_increment_at_index J m (i + 1) hlt d (fun j => if j = i + 1 then d j + 1 else d j)
        (fun j hj => by simp [hj]) (by simp)
    have hw' : weighted_sum_ideal_sheaf_smooth_resolution m (fun j => if j = i + 1 then d j + 1 else d j)
        = weighted_sum_ideal_sheaf_smooth_resolution m d + (m - (i + 1)) :=
      weight_increment_at_index m (i + 1) hlt (fun j => if j = i + 1 then d j + 1 else d j) d
        (fun j hj => by simp [hj]) (by simp)
    refine le_trans (le_of_eq hmono.symm)
      (indexed_ideal_le_ordinary_power A J m s (fun j => if j = i + 1 then d j + 1 else d j) ?_)
    omega
  · have hle : jacobic_iterate A (i + 1) J * ideal_power_product A J m d ≤ ideal_power_product A J m d :=
      Ideal.mul_le.mpr fun r _ t ht => Ideal.mul_mem_left _ r ht
    refine le_trans hle (indexed_ideal_le_ordinary_power A J m s d ?_)
    omega

private theorem integral_closure_product_induction {A : Type*} [CommRing A] {R : Type*} [CommRing R]
    [Algebra A R] (J T : Ideal R) (c : ℕ → ℕ) :
    ∀ (n : ℕ) (B : Ideal R),
      B * (∏ j ∈ Finset.range n, jacobic_iterate A j J ^ c j) ≤ T →
      (∀ i, i < n → ∀ d : ℕ → ℕ, (∀ j, j ≠ i → d j = c j) → d i + 1 = c i →
        B * (jacobic_iterate A (i + 1) J *
          ∏ j ∈ Finset.range n, jacobic_iterate A j J ^ d j) ≤ T) →
      B * derivation_closure_ideal A (∏ j ∈ Finset.range n, jacobic_iterate A j J ^ c j) ≤ T := by
  intro n
  induction n with
  | zero =>
      intro B h1 _
      rw [Finset.range_zero, Finset.prod_empty, integral_closure_of_one_is_one, mul_one]
      rw [Finset.range_zero, Finset.prod_empty, mul_one] at h1
      exact h1
  | succ n ih =>
      intro B h1 h2
      rw [Finset.prod_range_succ] at h1
      rw [Finset.prod_range_succ]
      refine le_trans (Ideal.mul_mono le_rfl (differential_ideal_mul_bound A _ _)) ?_
      refine ideal_mul_sup_distributes B _ _ T ?_ ?_
      · rcases Nat.eq_zero_or_pos (c n) with h0 | hpos
        · rw [h0, pow_zero, mul_one] at h1
          rw [h0, pow_zero, integral_closure_of_one_is_one, mul_one]
          exact h1
        · obtain ⟨e, he⟩ : ∃ e, c n = e + 1 := ⟨c n - 1, by omega⟩
          have integral_valued_implies_bounded_denominator : (∏ j ∈ Finset.range n, jacobic_iterate A j J ^ (if j = n then e else c j))
              = ∏ j ∈ Finset.range n, jacobic_iterate A j J ^ c j :=
            Finset.prod_congr rfl fun j hj => by
              rw [if_neg (Nat.ne_of_lt (Finset.mem_range.mp hj))]
          have norm_inv_two_rat_le_one : jacobic_iterate A n J ^ (if n = n then e else c n)
              = jacobic_iterate A n J ^ e := by simp
          have H_product_rule : (∏ j ∈ Finset.range (n + 1),
                jacobic_iterate A j J ^ (if j = n then e else c j))
              = (∏ j ∈ Finset.range n, jacobic_iterate A j J ^ c j) *
                jacobic_iterate A n J ^ e := by
            rw [Finset.prod_range_succ, integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one]
          have hd : B * (jacobic_iterate A (n + 1) J *
              ((∏ j ∈ Finset.range n, jacobic_iterate A j J ^ c j) *
                jacobic_iterate A n J ^ e)) ≤ T := by
            rw [← H_product_rule]
            exact h2 n (Nat.lt_succ_self n) (fun j => if j = n then e else c j)
              (fun j hj => by simp [hj]) (by simp [he])
          have reduce_polynomial_identity_to_S : derivation_closure_ideal A (jacobic_iterate A n J ^ c n)
              ≤ jacobic_iterate A n J ^ e * jacobic_iterate A (n + 1) J := by
            rw [he, jacobic_iterate_succ]
            exact differential_ideal_power_bound A (jacobic_iterate A n J) e
          refine le_trans (Ideal.mul_mono le_rfl (Ideal.mul_mono le_rfl reduce_polynomial_identity_to_S)) ?_
          refine le_trans (le_of_eq ?_) hd
          simp only [mul_comm, mul_left_comm, mul_assoc]
      · have heq : B * (jacobic_iterate A n J ^ c n *
            derivation_closure_ideal A (∏ j ∈ Finset.range n, jacobic_iterate A j J ^ c j))
            = (B * jacobic_iterate A n J ^ c n) *
              derivation_closure_ideal A (∏ j ∈ Finset.range n, jacobic_iterate A j J ^ c j) :=
          (mul_assoc _ _ _).symm
        rw [heq]
        refine ih (B * jacobic_iterate A n J ^ c n) ?_ ?_
        · refine le_trans (le_of_eq ?_) h1
          simp only [mul_comm, mul_assoc]
        · intro i hi d kernel_nonzero hdi
          have hd := h2 i (Nat.lt_succ_of_lt hi) d kernel_nonzero hdi
          rw [Finset.prod_range_succ, kernel_nonzero n (by omega : n ≠ i)] at hd
          refine le_trans (le_of_eq ?_) hd
          simp only [mul_comm, mul_left_comm, mul_assoc]

theorem integral_closure_ordinary_power_le (J : Ideal S) (m s : ℕ) :
    derivation_closure_ideal k (ideal_sup_weighted_product k J m (s + 1)) ≤ ideal_sup_weighted_product k J m s := by
  rw [ordinary_ideal_power_equals_sup k J m (s + 1)]
  refine (differential_ideal_iSup_le k _).trans (iSup_le ?_)
  intro c
  refine (differential_ideal_iSup_le k _).trans (iSup_le ?_)
  intro hc
  rw [ideal_power_product_unfold]
  refine le_trans (le_of_eq (one_mul _).symm) ?_
  refine integral_closure_product_induction J (ideal_sup_weighted_product k J m s) c m 1 ?_ ?_
  · rw [one_mul]
    exact indexed_ideal_le_ordinary_power k J m s c (by omega)
  · intro i hi d kernel_nonzero hdi
    rw [one_mul]
    exact frobenius_times_indexed_le_ordinary J m s i hi c d kernel_nonzero hdi hc

theorem frobenius_of_ordinary_power_bound (J : Ideal S) (m s j : ℕ) :
    jacobic_iterate k j (ideal_sup_weighted_product k J m s) ≤ ideal_sup_weighted_product k J m (s - j) := by
  induction j with
  | zero =>
      simp only [jacobic_iterate_zero, Nat.sub_zero]
      exact le_rfl
  | succ j ih =>
      rw [jacobic_iterate_succ]
      refine le_trans (differential_ideal_monotone k ih) ?_
      rcases Nat.eq_zero_or_pos (s - j) with h | h
      · have hsj : s - (j + 1) = 0 := by omega
        rw [hsj, ordinary_power_zero_is_top]
        exact le_top
      · obtain ⟨t, ht⟩ : ∃ t, s - j = t + 1 := ⟨s - j - 1, by omega⟩
        have hsj : s - (j + 1) = t := by omega
        rw [ht, hsj]
        exact integral_closure_ordinary_power_le k J m t

theorem frobenius_integral_closure_ordinary_power_bound (J : Ideal S) (m s : ℕ) (hs : 1 ≤ s) :
    jacobic_iterate k (s - 1) (ideal_sup_weighted_product k J m s) * derivation_closure_ideal k (ideal_sup_weighted_product k J m s) ≤
      ideal_sup_weighted_product k J m s := by
  have hss : s - (s - 1) = 1 := by omega
  have hsum : 1 + (s - 1) = s := by omega
  have h1 : jacobic_iterate k (s - 1) (ideal_sup_weighted_product k J m s) ≤ ideal_sup_weighted_product k J m 1 := by
    have h := frobenius_of_ordinary_power_bound k J m s (s - 1)
    rwa [hss] at h
  have h2 : derivation_closure_ideal k (ideal_sup_weighted_product k J m s) ≤ ideal_sup_weighted_product k J m (s - 1) := by
    have h := frobenius_of_ordinary_power_bound k J m s 1
    rwa [jacobic_iterate_one] at h
  refine le_trans (Ideal.mul_mono h1 h2) ?_
  have h3 := ordinary_power_product_bound k J m 1 (s - 1)
  rwa [hsum] at h3

private theorem weight_positive_has_nonzero_entry {m : ℕ} {c : ℕ → ℕ}
    (hc : 1 ≤ weighted_sum_ideal_sheaf_smooth_resolution m c) : ∃ j ∈ Finset.range m, c j ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hz : weighted_sum_ideal_sheaf_smooth_resolution m c = 0 := by
    rw [weighted_sum_unfold]
    exact Finset.sum_eq_zero fun j hj => by rw [hcon j hj, Nat.mul_zero]
  rw [hz] at hc
  exact Nat.not_succ_le_zero 0 hc

theorem w_ideal_le_shifted_ideal (J : Ideal S) (m : ℕ) (_hm : 1 ≤ m) :
    ideal_sup_weighted_product k J m 1 ≤ jacobic_iterate k (m - 1) J := by
  rw [ordinary_power_le_iff]
  intro c hc
  obtain ⟨j, hj, hcj⟩ := weight_positive_has_nonzero_entry hc
  have hjm : j ≤ m - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)
  refine le_trans ?_ (symbolic_power_monotone_in_degree k hjm J)
  have hsplit : jacobic_iterate k j J ^ c j *
      ∏ x ∈ (Finset.range m).erase j, jacobic_iterate k x J ^ c x =
      ∏ x ∈ Finset.range m, jacobic_iterate k x J ^ c x :=
    Finset.mul_prod_erase (Finset.range m) (fun x => jacobic_iterate k x J ^ c x) hj
  rw [ideal_power_product_unfold, ← hsplit]
  exact le_trans Ideal.mul_le_left (Ideal.pow_le_self hcj)

theorem w_ideal_mul_iff_coeff_bound (I J : Ideal S) (m s : ℕ) (K : Ideal S) :
    I * ideal_sup_weighted_product k J m s ≤ K ↔
      ∀ c : ℕ → ℕ, s ≤ weighted_sum_ideal_sheaf_smooth_resolution m c → I * ideal_power_product k J m c ≤ K := by
  constructor
  · intro h c hc
    exact le_trans (Ideal.mul_mono le_rfl (indexed_ideal_le_ordinary_power k J m s c hc)) h
  · intro h
    rw [ordinary_ideal_power_equals_sup, Submodule.mul_iSup]
    refine iSup_le fun c => ?_
    rw [Submodule.mul_iSup]
    exact iSup_le fun hc => h c hc

theorem w_span_pow_mul_ideal_bound (J : Ideal S) (m : ℕ) (hm : 1 ≤ m) {x : S}
    (hx : x ∈ jacobic_iterate k (m - 1) J) (n : ℕ) (c : ℕ → ℕ) :
    Ideal.span {x ^ n} * ideal_power_product k J m c ≤ ideal_sup_weighted_product k J m (weighted_sum_ideal_sheaf_smooth_resolution m c + n) := by
  have hmem : (m - 1) ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  have h_deformation : Ideal.span {x ^ n} ≤ ideal_power_product k J m (n • Pi.single (m - 1) 1) := by
    rw [← ideal_power_product_pow_smul, ideal_power_product_single k J m (m - 1) hmem,
      Ideal.span_singleton_le_iff_mem]
    exact Ideal.pow_mem_pow hx n
  refine le_trans (Ideal.mul_mono h_deformation le_rfl) ?_
  rw [ideal_power_product_mul_pi_add]
  refine indexed_ideal_le_ordinary_power k J m _ _ ?_
  rw [weighted_sum_add_pi, weighted_sum_smul_pi, weighted_sum_single_ideal_sheaf_smooth_resolution m (m - 1) hmem]
  have hmm : m - (m - 1) = 1 := by omega
  rw [hmm]
  omega

theorem w_span_pow_mul_ideal_shift (J : Ideal S) (m : ℕ) (hm : 1 ≤ m) {x : S}
    (hx : x ∈ jacobic_iterate k (m - 1) J) (n t : ℕ) :
    Ideal.span {x ^ n} * ideal_sup_weighted_product k J m t ≤ ideal_sup_weighted_product k J m (t + n) := by
  rw [w_ideal_mul_iff_coeff_bound]
  intro c hc
  refine le_trans (w_span_pow_mul_ideal_bound k J m hm hx n c) ?_
  exact ordinary_power_antitone k J m (Nat.add_le_add_right hc n)

private theorem w_symbolic_power_le_ideal (J : Ideal S) (m i : ℕ) :
    jacobic_iterate k i J ≤ ideal_sup_weighted_product k J m (m - i) := by
  rcases Nat.lt_or_ge i m with h | h
  · have hi : i ∈ Finset.range m := Finset.mem_range.mpr h
    have hle := indexed_ideal_le_ordinary_power k J m (m - i) (Pi.single i 1)
      (weighted_sum_single_ideal_sheaf_smooth_resolution m i hi).ge
    rwa [ideal_power_product_single k J m i hi] at hle
  · have hmi : m - i = 0 := by omega
    rw [hmi, ordinary_power_zero_is_top]
    exact le_top

private theorem w_radical_zero_coeff_bound (J : Ideal S) (m : ℕ) (c : ℕ → ℕ)
    (house_zero_eq_zero_house_function_and_theta_polynomials : ∀ j ∈ Finset.range m, c j = 0) :
    derivation_closure_ideal k (ideal_power_product k J m c) ≤ ideal_sup_weighted_product k J m (weighted_sum_ideal_sheaf_smooth_resolution m c - 1) := by
  have hw : weighted_sum_ideal_sheaf_smooth_resolution m c = 0 := by
    rw [weighted_sum_unfold]
    exact Finset.sum_eq_zero fun j hj => by simp [house_zero_eq_zero_house_function_and_theta_polynomials j hj]
  have height_zero_one_bound : weighted_sum_ideal_sheaf_smooth_resolution m c - 1 = 0 := by omega
  rw [height_zero_one_bound, ordinary_power_zero_is_top]
  exact le_top

private theorem w_ideal_coeff_decompose (J : Ideal S) (m i n : ℕ) (c : ℕ → ℕ)
    (hi : i ∈ Finset.range m) (hn : c i = n + 1) :
    ideal_power_product k J m c
      = jacobic_iterate k i J * ideal_power_product k J m (fun j => if j = i then n else c j) := by
  have h_jacobic_iterate : jacobic_iterate k i J ^ c i
      * ∏ x ∈ (Finset.range m).erase i, jacobic_iterate k x J ^ c x
      = ∏ x ∈ Finset.range m, jacobic_iterate k x J ^ c x :=
    Finset.mul_prod_erase (Finset.range m) (fun x => jacobic_iterate k x J ^ c x) hi
  have h_placeholder : jacobic_iterate k i J ^ (if i = i then n else c i)
      * ∏ x ∈ (Finset.range m).erase i, jacobic_iterate k x J ^ (if x = i then n else c x)
      = ∏ x ∈ Finset.range m, jacobic_iterate k x J ^ (if x = i then n else c x) :=
    Finset.mul_prod_erase (Finset.range m)
      (fun x => jacobic_iterate k x J ^ (if x = i then n else c x)) hi
  have jacobian_eq_2 : ∏ x ∈ (Finset.range m).erase i,
        jacobic_iterate k x J ^ (if x = i then n else c x)
      = ∏ x ∈ (Finset.range m).erase i, jacobic_iterate k x J ^ c x :=
    Finset.prod_congr rfl fun x hx => by simp [Finset.ne_of_mem_erase hx]
  have hif : (if i = i then n else c i) = n := by simp
  rw [ideal_power_product_unfold, ideal_power_product_unfold, ← h_jacobic_iterate, ← h_placeholder, jacobian_eq_2, hif, hn, pow_succ,
    mul_assoc, mul_left_comm]

private theorem w_sum_coeff_decompose (m i n : ℕ) (c : ℕ → ℕ) (hi : i ∈ Finset.range m)
    (hn : c i = n + 1) :
    weighted_sum_ideal_sheaf_smooth_resolution m c = (m - i) + weighted_sum_ideal_sheaf_smooth_resolution m (fun j => if j = i then n else c j) := by
  have h_jacobic_iterate : (m - i) * c i + ∑ x ∈ (Finset.range m).erase i, (m - x) * c x
      = ∑ x ∈ Finset.range m, (m - x) * c x :=
    Finset.add_sum_erase (Finset.range m) (fun x => (m - x) * c x) hi
  have h_placeholder : (m - i) * (if i = i then n else c i)
      + ∑ x ∈ (Finset.range m).erase i, (m - x) * (if x = i then n else c x)
      = ∑ x ∈ Finset.range m, (m - x) * (if x = i then n else c x) :=
    Finset.add_sum_erase (Finset.range m)
      (fun x => (m - x) * (if x = i then n else c x)) hi
  have jacobian_eq_2 : ∑ x ∈ (Finset.range m).erase i, (m - x) * (if x = i then n else c x)
      = ∑ x ∈ (Finset.range m).erase i, (m - x) * c x :=
    Finset.sum_congr rfl fun x hx => by simp [Finset.ne_of_mem_erase hx]
  have hif : (if i = i then n else c i) = n := by simp
  rw [weighted_sum_unfold, weighted_sum_unfold, ← h_jacobic_iterate, ← h_placeholder, jacobian_eq_2, hif, hn]
  generalize m - i = a
  ring

private theorem w_sum_range_decrement (m i n : ℕ) (c : ℕ → ℕ) (hi : i ∈ Finset.range m)
    (hn : c i = n + 1) :
    ∑ j ∈ Finset.range m, c j
      = (∑ j ∈ Finset.range m, (if j = i then n else c j)) + 1 := by
  have h_jacobic_iterate : c i + ∑ x ∈ (Finset.range m).erase i, c x
      = ∑ x ∈ Finset.range m, c x :=
    Finset.add_sum_erase (Finset.range m) (fun x => c x) hi
  have h_placeholder : (if i = i then n else c i)
      + ∑ x ∈ (Finset.range m).erase i, (if x = i then n else c x)
      = ∑ x ∈ Finset.range m, (if x = i then n else c x) :=
    Finset.add_sum_erase (Finset.range m) (fun x => if x = i then n else c x) hi
  have jacobian_eq_2 : ∑ x ∈ (Finset.range m).erase i, (if x = i then n else c x)
      = ∑ x ∈ (Finset.range m).erase i, c x :=
    Finset.sum_congr rfl fun x hx => by simp [Finset.ne_of_mem_erase hx]
  have hif : (if i = i then n else c i) = n := by simp
  rw [← h_jacobic_iterate, ← h_placeholder, jacobian_eq_2, hif, hn]
  exact add_right_comm n 1 _

private theorem w_radical_inductive_step (J : Ideal S) (m i : ℕ) (c d : ℕ → ℕ)
    (hi : i ∈ Finset.range m)
    (hM : ideal_power_product k J m c = jacobic_iterate k i J * ideal_power_product k J m d)
    (hW : weighted_sum_ideal_sheaf_smooth_resolution m c = (m - i) + weighted_sum_ideal_sheaf_smooth_resolution m d)
    (hd : derivation_closure_ideal k (ideal_power_product k J m d) ≤ ideal_sup_weighted_product k J m (weighted_sum_ideal_sheaf_smooth_resolution m d - 1)) :
    derivation_closure_ideal k (ideal_power_product k J m c) ≤ ideal_sup_weighted_product k J m (weighted_sum_ideal_sheaf_smooth_resolution m c - 1) := by
  have hasFDeriv_im_of_hasDerivAt : i < m := Finset.mem_range.mp hi
  rw [hM]
  refine le_trans
    (differential_ideal_mul_bound k (jacobic_iterate k i J) (ideal_power_product k J m d)) ?_
  refine sup_le ?_ ?_
  · refine le_trans (Ideal.mul_mono (w_symbolic_power_le_ideal k J m i) hd) ?_
    refine le_trans (ordinary_power_product_bound k J m (m - i) (weighted_sum_ideal_sheaf_smooth_resolution m d - 1)) ?_
    exact ordinary_power_antitone k J m (by omega)
  · rw [← jacobic_iterate_succ k i J]
    refine le_trans (Ideal.mul_mono
      (indexed_ideal_le_ordinary_power k J m (weighted_sum_ideal_sheaf_smooth_resolution m d) d le_rfl)
      (w_symbolic_power_le_ideal k J m (i + 1))) ?_
    refine le_trans (ordinary_power_product_bound k J m (weighted_sum_ideal_sheaf_smooth_resolution m d) (m - (i + 1))) ?_
    exact ordinary_power_antitone k J m (by omega)

private theorem w_radical_bound_by_sum (J : Ideal S) (m N : ℕ) :
    ∀ c : ℕ → ℕ, (∑ j ∈ Finset.range m, c j) ≤ N →
      derivation_closure_ideal k (ideal_power_product k J m c) ≤ ideal_sup_weighted_product k J m (weighted_sum_ideal_sheaf_smooth_resolution m c - 1) := by
  induction N with
  | zero =>
      intro c hc
      refine w_radical_zero_coeff_bound k J m c fun j hj => ?_
      exact Nat.le_zero.mp
        (le_trans (Finset.single_le_sum (fun x _ => Nat.zero_le (c x)) hj) hc)
  | succ N ih =>
      intro c hc
      by_cases house_zero_eq_zero_house_function_and_theta_polynomials : ∀ j ∈ Finset.range m, c j = 0
      · exact w_radical_zero_coeff_bound k J m c house_zero_eq_zero_house_function_and_theta_polynomials
      · push Not at house_zero_eq_zero_house_function_and_theta_polynomials
        obtain ⟨i, hi, hci⟩ := house_zero_eq_zero_house_function_and_theta_polynomials
        obtain ⟨n, hn⟩ : ∃ n, c i = n + 1 := ⟨c i - 1, by omega⟩
        have hsub : (∑ j ∈ Finset.range m, (if j = i then n else c j)) ≤ N := by
          have hs := w_sum_range_decrement m i n c hi hn
          omega
        exact w_radical_inductive_step k J m i c (fun j => if j = i then n else c j) hi
          (w_ideal_coeff_decompose k J m i n c hi hn)
          (w_sum_coeff_decompose m i n c hi hn)
          (ih (fun j => if j = i then n else c j) hsub)

theorem w_radical_ideal_bound (J : Ideal S) (m : ℕ) (c : ℕ → ℕ) :
    derivation_closure_ideal k (ideal_power_product k J m c) ≤ ideal_sup_weighted_product k J m (weighted_sum_ideal_sheaf_smooth_resolution m c - 1) := by
  exact w_radical_bound_by_sum k J m (∑ j ∈ Finset.range m, c j) c le_rfl

section CharZero

variable [Algebra ℚ S]

private theorem w_unit_multiple_mem_ideal {A : Type*} [CommRing A] [Algebra ℚ A] (n : ℕ)
    (I : Ideal A) (y : A) (h : ((n : A) + 1) * y ∈ I) : y ∈ I := by
  have hpos : (0 : ℚ) < (n : ℚ) + 1 := by positivity
  have hq : ((n : ℚ) + 1) ≠ 0 := hpos.ne'
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : algebraMap ℚ A ((n : ℚ) + 1) = (n : A) + 1 := by
    rw [map_add, map_one, map_natCast]
  have h1 : algebraMap ℚ A ((n : ℚ) + 1)⁻¹ * (((n : A) + 1) * y) ∈ I :=
    Ideal.mul_mem_left I _ h
  rw [← map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hq, map_one, one_mul] at h1
  exact h1

private theorem w_pow_mul_ideal_membership (R : Type*) [CommRing R] {A : Type*} [CommRing A]
    [Algebra R A] (J : Ideal A) (m : ℕ) (hm : 1 ≤ m) {x : A}
    (hx : x ∈ jacobic_iterate R (m - 1) J) (s n p : ℕ) {g : A}
    (hg : g ∈ jacobic_iterate R n (ideal_sup_weighted_product R J m s)) :
    x ^ p * g ∈ ideal_sup_weighted_product R J m ((s - n) + p) := by
  have hg' : g ∈ ideal_sup_weighted_product R J m (s - n) := frobenius_of_ordinary_power_bound R J m s n hg
  exact w_span_pow_mul_ideal_shift R J m hm hx p (s - n)
    (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self (x ^ p)) hg')

private theorem w_deriv_pow_mul_radical (R : Type*) [CommRing R] {A : Type*}
    [CommRing A] [Algebra R A] [Algebra ℚ A] (J : Ideal A) (m : ℕ) (hm : 1 ≤ m) {x : A}
    (hx : x ∈ jacobic_iterate R (m - 1) J) (δ : Derivation R A A) (hδ : δ x = 1) (s : ℕ) :
    ∀ d n : ℕ, s + 1 ≤ n + d → ∀ g : A, g ∈ jacobic_iterate R n (ideal_sup_weighted_product R J m s) →
      x ^ n * g ∈ derivation_closure_ideal R (ideal_sup_weighted_product R J m (s + 1)) := by
  intro d
  induction d with
  | zero =>
      intro n hn g hg
      have h1 : x ^ n * g ∈ ideal_sup_weighted_product R J m ((s - n) + n) :=
        w_pow_mul_ideal_membership R J m hm hx s n n hg
      have h2 : s + 1 ≤ (s - n) + n := by omega
      exact differential_ideal_contains_original R _ (ordinary_power_antitone R J m h2 h1)
  | succ d ih =>
      intro n hn g hg
      have h1 : x ^ (n + 1) * g ∈ ideal_sup_weighted_product R J m ((s - n) + (n + 1)) :=
        w_pow_mul_ideal_membership R J m hm hx s n (n + 1) hg
      have h2 : s + 1 ≤ (s - n) + (n + 1) := by omega
      have h3 : x ^ (n + 1) * g ∈ ideal_sup_weighted_product R J m (s + 1) :=
        ordinary_power_antitone R J m h2 h1
      have h4 : δ (x ^ (n + 1) * g) ∈ derivation_closure_ideal R (ideal_sup_weighted_product R J m (s + 1)) :=
        derivation_maps_into_differential_ideal R (ideal_sup_weighted_product R J m (s + 1)) δ h3
      have h5 : δ g ∈ jacobic_iterate R (n + 1) (ideal_sup_weighted_product R J m s) := by
        rw [jacobic_iterate_succ]
        exact derivation_maps_into_differential_ideal R (jacobic_iterate R n (ideal_sup_weighted_product R J m s)) δ hg
      have reduction_coordinate_height_dichotomy : x ^ (n + 1) * δ g ∈ derivation_closure_ideal R (ideal_sup_weighted_product R J m (s + 1)) :=
        ih (n + 1) (by omega) (δ g) h5
      have moller_column_decomposition : δ (x ^ (n + 1)) = ((n : A) + 1) * x ^ n := by
        have house_pow_le_pow_house := δ.leibniz_pow x (n + 1)
        rw [hδ] at house_pow_le_pow_house
        simpa using house_pow_le_pow_house
      have v_le_bound_expr : ((n : A) + 1) * (x ^ n * g)
          = δ (x ^ (n + 1) * g) - x ^ (n + 1) * δ g := by
        rw [Derivation.leibniz, moller_column_decomposition]
        simp only [smul_eq_mul]
        ring
      refine w_unit_multiple_mem_ideal n (derivation_closure_ideal R (ideal_sup_weighted_product R J m (s + 1)))
        (x ^ n * g) ?_
      rw [v_le_bound_expr]
      exact Submodule.sub_mem _ h4 reduction_coordinate_height_dichotomy

theorem w_ideal_le_radical_shifted (J : Ideal S) (m : ℕ) (hm : 1 ≤ m) {x : S}
    (hx : x ∈ jacobic_iterate k (m - 1) J) (δ : Derivation k S S) (hδ : δ x = 1) (s : ℕ) :
    ideal_sup_weighted_product k J m s ≤ derivation_closure_ideal k (ideal_sup_weighted_product k J m (s + 1)) := by
  intro g hg
  have h := w_deriv_pow_mul_radical k J m hm hx δ hδ s (s + 1) 0 (by omega) g
    (by rw [jacobic_iterate_zero]; exact hg)
  rwa [pow_zero, one_mul] at h

theorem differential_operator_inequality (J : Ideal S) (m : ℕ) (hm : 1 ≤ m) {x : S}
    (hx : x ∈ jacobic_iterate k (m - 1) J) (δ : Derivation k S S) (hδ : δ x = 1) (t j : ℕ) :
    ideal_sup_weighted_product k J m t ≤ jacobic_iterate k j (ideal_sup_weighted_product k J m (t + j)) := by
  induction j with
  | zero =>
      have h : jacobic_iterate k 0 (ideal_sup_weighted_product k J m (t + 0)) = ideal_sup_weighted_product k J m t := by
        rw [Nat.add_zero, jacobic_iterate_zero]
      exact h.ge
  | succ j ih =>
      have h1 : ideal_sup_weighted_product k J m (t + j) ≤ derivation_closure_ideal k (ideal_sup_weighted_product k J m (t + j + 1)) :=
        w_ideal_le_radical_shifted k J m hm hx δ hδ (t + j)
      have ht : t + (j + 1) = t + j + 1 := (Nat.add_assoc t j 1).symm
      rw [ht, jacobic_iterate_add, jacobic_iterate_one]
      exact le_trans ih (jacobic_iterate_monotone k j h1)

theorem symbolic_power_stability (J : Ideal S) (m : ℕ) (hm : 1 ≤ m) {x : S}
    (hx : x ∈ jacobic_iterate k (m - 1) J) (δ : Derivation k S S) (hδ : δ x = 1) (s : ℕ)
    (hs : 1 ≤ s) :
    jacobic_iterate k (s - 1) (ideal_sup_weighted_product k J m s) = jacobic_iterate k (m - 1) J := by
  have hmem : (m - 1) ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  refine le_antisymm ?_ ?_
  · have h := frobenius_of_ordinary_power_bound k J m s (s - 1)
    have hss : s - (s - 1) = 1 := by omega
    rw [hss] at h
    exact le_trans h (w_ideal_le_shifted_ideal k J m hm)
  · have hw : (1 : ℕ) ≤ weighted_sum_ideal_sheaf_smooth_resolution m (Pi.single (m - 1) 1) := by
      rw [weighted_sum_single_ideal_sheaf_smooth_resolution m (m - 1) hmem]
      omega
    have h1 := indexed_ideal_le_ordinary_power k J m 1 (Pi.single (m - 1) 1) hw
    rw [ideal_power_product_single k J m (m - 1) hmem] at h1
    have h2 := differential_operator_inequality k J m hm hx δ hδ 1 (s - 1)
    have h3 : 1 + (s - 1) = s := by omega
    rw [h3] at h2
    exact le_trans h1 h2

end CharZero

end section_start_32

end ideal_sheaf_smooth_resolution
