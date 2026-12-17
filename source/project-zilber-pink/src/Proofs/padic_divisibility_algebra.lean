module

public import Proofs.padic_norm_entropy_filtration

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]
  {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {m k : ℤ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}

set_option linter.unusedSectionVars false

private theorem one_lt_prime : (1 : ℚ) < ℓ := by
  exact_mod_cast hℓ.out.one_lt

private theorem padic_norm_le_pow_val (c : ℚ) : padicNorm ℓ c ≤ (ℓ : ℚ) ^ (-padicValRat ℓ c) := by
  unfold padicNorm; split_ifs
  · positivity
  · rfl

private theorem padic_norm_mul_bound {a b : ℚ} (ha : padicNorm ℓ a ≤ (ℓ : ℚ) ^ (-m))
    (hb : padicNorm ℓ b ≤ (ℓ : ℚ) ^ (-k)) : padicNorm ℓ (a * b) ≤ (ℓ : ℚ) ^ (-(m + k)) := by
  rw [padicNorm.mul, neg_add, zpow_add₀ (zero_lt_one.trans one_lt_prime).ne']
  exact mul_le_mul ha hb (padicNorm.nonneg _) (by positivity)

namespace padic_valuation_bound_indexed_norm_entropy_fiber_3

theorem mono (h : padic_valuation_bound_indexed_norm_entropy_fiber_3 ℓ m S) (hk : k ≤ m) : padic_valuation_bound_indexed_norm_entropy_fiber_3 ℓ k S := fun x =>
  (h x).trans (zpow_le_zpow_right₀ one_lt_prime.le (neg_le_neg hk))

theorem integral_implies_divisibility_zero (h : Integral S) : padic_valuation_bound_indexed_norm_entropy_fiber_3 ℓ 0 S := fun x => by
  obtain ⟨n, hn⟩ := h x
  rw [hn, neg_zero, zpow_zero]
  exact padicNorm.of_int n

theorem height_sum_le_bounded_arithmetic_instances_3 {ι : Type} {s : Finset ι} {t : ι → (∀ v, X v) → ℚ} (h : ∀ j ∈ s, padic_valuation_bound_indexed_norm_entropy_fiber_3 ℓ m (t j)) :
    padic_valuation_bound_indexed_norm_entropy_fiber_3 ℓ m (∑ j ∈ s, t j) := fun x => by
  rw [Finset.sum_apply]
  exact padicNorm.sum_le' (fun j hj => h j hj x) (by positivity)

theorem add {S' : (∀ v, X v) → ℚ} (h : padic_valuation_bound_indexed_norm_entropy_fiber_3 ℓ m S) (h' : padic_valuation_bound_indexed_norm_entropy_fiber_3 ℓ m S') : padic_valuation_bound_indexed_norm_entropy_fiber_3 ℓ m (S + S') :=
  fun x => padicNorm.nonarchimedean.trans (max_le (h x) (h' x))

theorem sub_2 {S' : (∀ v, X v) → ℚ} (h : padic_valuation_bound_indexed_norm_entropy_fiber_3 ℓ m S) (h' : padic_valuation_bound_indexed_norm_entropy_fiber_3 ℓ m S') : padic_valuation_bound_indexed_norm_entropy_fiber_3 ℓ m (S - S') :=
  fun x => padicNorm.sub.trans (max_le (h x) (h' x))

protected theorem proj_second_component (hS : padic_valuation_bound_indexed_norm_entropy_fiber_3 ℓ m S) (hT : padic_valuation_bound_indexed_norm_entropy_fiber_3 ℓ k T) : padic_valuation_bound_indexed_norm_entropy_fiber_3 ℓ (m + k) (proj_second_component S T) := fun z =>
  padic_norm_mul_bound (hS _) (hT _)

theorem integral_smul_padic_bound (h : padic_valuation_bound_indexed_norm_entropy_fiber_3 ℓ m S) {c : ℚ} (hc : padicNorm ℓ c ≤ (ℓ : ℚ) ^ (-k)) :
    padic_valuation_bound_indexed_norm_entropy_fiber_3 ℓ (m + k) (c • S) := fun x =>
  (padic_norm_mul_bound hc (h x)).trans_eq (by rw [add_comm])

theorem smul (h : padic_valuation_bound_indexed_norm_entropy_fiber_3 ℓ m S) (c : ℚ) : padic_valuation_bound_indexed_norm_entropy_fiber_3 ℓ (m + padicValRat ℓ c) (c • S) :=
  h.integral_smul_padic_bound (padic_norm_le_pow_val c)

theorem integral_of_integer_combination (h : padic_valuation_bound_indexed_norm_entropy_fiber_3 ℓ m T) (a : (∀ v, X v) → (∀ v, Y v) → ℤ)
    (hS : ∀ x, S x = ∑ z, a x z * T z) : padic_valuation_bound_indexed_norm_entropy_fiber_3 ℓ m S := fun x => by
  rw [hS x]
  refine padicNorm.sum_le' (fun z _ => ?_) (by positivity)
  rw [padicNorm.mul]
  exact (mul_le_of_le_one_left (padicNorm.nonneg _) (padicNorm.of_int _)).trans (h z)

protected theorem factor_sum_product (h : padic_valuation_bound_indexed_norm_entropy_fiber_3 ℓ m T) (A : ∀ v, X v → Y v → ℤ) :
    padic_valuation_bound_indexed_norm_entropy_fiber_3 ℓ m (factor_sum_product (fun v a b => (A v a b : ℚ)) T) :=
  h.integral_of_integer_combination (fun x y => ∏ v, A v (x v) (y v)) fun x => by simp [entropy_decomposition_determinant.factor_sum_product]

theorem integer_coefficient_bivariate_approximation {b : ℕ} (h : padic_valuation_bound_indexed_norm_entropy_fiber_3 ℓ b S) (hS : Integral S) (x : ∀ v, X v) :
    ∃ k : ℤ, S x = ℓ ^ b * k := by
  obtain ⟨n, hn⟩ := hS x
  obtain ⟨k, hk⟩ := padicNorm.dvd_iff_norm_le.2 (hn ▸ h x)
  exact ⟨k, by rw [hn, hk]; push_cast; ring⟩

end padic_valuation_bound_indexed_norm_entropy_fiber_3

theorem integral_exists_level (S : (∀ v, X v) → ℚ) : ∃ m, padic_valuation_bound_indexed_norm_entropy_fiber_3 ℓ m S := by
  obtain ⟨m, hm⟩ := Finite.exists_ge fun x => padicValRat ℓ (S x)
  exact ⟨m, fun x => (padic_norm_le_pow_val _).trans
    (zpow_le_zpow_right₀ one_lt_prime.le (neg_le_neg (hm x)))⟩

theorem integral_sum_min_level_bound {ι : Type} [Fintype ι] {t : ι → (∀ v, X v) → ℚ} {m : ι → ℤ}
    (h : ∀ j, padic_valuation_bound_indexed_norm_entropy_fiber_3 ℓ (m j) (t j)) {x : ∀ v, X v} (hx : (∑ j, t j) x ≠ 0) :
    ∃ j, m j ≤ padicValRat ℓ ((∑ j, t j) x) := by
  by_contra! hc
  have h2 := padic_valuation_bound_indexed_norm_entropy_fiber_3.height_sum_le_bounded_arithmetic_instances_3 (s := univ) (fun j _ => (h j).mono (Int.add_one_le_iff.2 (hc j))) x
  rw [padicNorm.eq_zpow_of_nonzero hx, zpow_le_zpow_iff_right₀ one_lt_prime] at h2
  omega

private theorem padic_norm_le_one_den_coprime {c : ℚ} (h : padicNorm ℓ c ≤ 1) : c.den.Coprime ℓ := by
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hℓ.out]
  intro hd
  have hn : padicNorm ℓ c.num = 1 := (padicNorm.int_eq_one_iff _).2 fun hnum =>
    hℓ.out.not_dvd_one (c.reduced.gcd_eq_one ▸ Nat.dvd_gcd (Int.ofNat_dvd_left.1 hnum) hd)
  have hden := (padicNorm.nat_lt_one_iff _).2 hd
  rw [← Rat.mul_den_eq_num, padicNorm.mul] at hn
  linarith [mul_le_of_le_one_left (padicNorm.nonneg (p := ℓ) (c.den : ℚ)) h]

theorem padic_valuation_bound_indexed_norm_entropy_fiber_3.exists_positive_scalar_integral (h : padic_valuation_bound_indexed_norm_entropy_fiber_3 ℓ 0 S) (b : ℕ) :
    ∃ M : ℕ, Integral ((M : ℚ) • S) ∧ padic_valuation_bound_indexed_norm_entropy_fiber_3 ℓ b (S - (M : ℚ) • S) := by
  obtain ⟨d, hd, h_forall_k_j⟩ : ∃ d : ℕ, d.Coprime ℓ ∧ ∀ x, (S x).den ∣ d :=
    ⟨∏ x, (S x).den, Nat.Coprime.prod_left fun x _ => padic_norm_le_one_den_coprime (by simpa using h x),
      fun x => dvd_prod_of_mem _ (mem_univ x)⟩
  refine ⟨d ^ (ℓ ^ b).totient, fun x => ?_, fun x => ?_⟩
  · obtain ⟨e, he⟩ := (h_forall_k_j x).trans (dvd_pow_self d (Nat.totient_pos.2 (pow_pos hℓ.out.pos b)).ne')
    refine ⟨e * (S x).num, ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, he]
    push_cast
    rw [← Rat.mul_den_eq_num (S x)]
    ring
  · have hc := (padicNorm.dvd_iff_norm_le (p := ℓ) (z := 1 - (d ^ (ℓ ^ b).totient : ℕ))).1
      (by simpa using Nat.modEq_iff_dvd.1 (Nat.ModEq.pow_totient (hd.pow_right b)))
    simpa [sub_mul] using h.integral_smul_padic_bound hc x

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
