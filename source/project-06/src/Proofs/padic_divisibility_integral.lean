module

public import Proofs.finite_cover_cost

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {m k : ℤ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}

set_option linter.unusedSectionVars false

private theorem l_gt_one_indexed_norm_entropy_fiber : (1 : ℚ) < ℓ := by exact_mod_cast hℓ.out.one_lt

private theorem l_neg_pow_positive (m : ℤ) : (0 : ℚ) < (ℓ : ℚ) ^ (-m) := zpow_pos (one_pos.trans l_gt_one_indexed_norm_entropy_fiber) _

private theorem l_neg_pow_add_split (m k : ℤ) : (ℓ : ℚ) ^ (-(m + k)) = (ℓ : ℚ) ^ (-m) * (ℓ : ℚ) ^ (-k) := by
  rw [neg_add, zpow_add₀ (one_pos.trans l_gt_one_indexed_norm_entropy_fiber).ne']

private theorem padic_norm_bound_by_val (c : ℚ) : padicNorm ℓ c ≤ (ℓ : ℚ) ^ (-padicValRat ℓ c) := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (padicNorm.eq_zpow_of_nonzero hc).le

namespace padic_valuation_bound_indexed_norm_entropy_fiber_2

theorem mono (h : padic_valuation_bound_indexed_norm_entropy_fiber_2 ℓ m S) (hk : k ≤ m) : padic_valuation_bound_indexed_norm_entropy_fiber_2 ℓ k S := fun x =>
  (h x).trans (zpow_le_zpow_right₀ l_gt_one_indexed_norm_entropy_fiber.le (neg_le_neg hk))

theorem divisibility_zero_integral (h : Integral S) : padic_valuation_bound_indexed_norm_entropy_fiber_2 ℓ 0 S := fun x => by
  obtain ⟨n, hn⟩ := h x
  simpa [hn] using padicNorm.of_int n

theorem eval_finset_sum_valuation_height_bounds_5 {ι : Type} {s : Finset ι} {t : ι → (∀ v, X v) → ℚ} (h : ∀ j ∈ s, padic_valuation_bound_indexed_norm_entropy_fiber_2 ℓ m (t j)) :
    padic_valuation_bound_indexed_norm_entropy_fiber_2 ℓ m (∑ j ∈ s, t j) := fun x => by
  rw [Finset.sum_apply]
  exact padicNorm.sum_le' (fun j hj => h j hj x) (l_neg_pow_positive m).le

theorem add {S' : (∀ v, X v) → ℚ} (h : padic_valuation_bound_indexed_norm_entropy_fiber_2 ℓ m S) (h' : padic_valuation_bound_indexed_norm_entropy_fiber_2 ℓ m S') : padic_valuation_bound_indexed_norm_entropy_fiber_2 ℓ m (S + S') := fun x =>
  padicNorm.nonarchimedean.trans (max_le (h x) (h' x))

theorem sub_2 {S' : (∀ v, X v) → ℚ} (h : padic_valuation_bound_indexed_norm_entropy_fiber_2 ℓ m S) (h' : padic_valuation_bound_indexed_norm_entropy_fiber_2 ℓ m S') : padic_valuation_bound_indexed_norm_entropy_fiber_2 ℓ m (S - S') := fun x =>
  padicNorm.sub.trans (max_le (h x) (h' x))

protected theorem add_params (hS : padic_valuation_bound_indexed_norm_entropy_fiber_2 ℓ m S) (hT : padic_valuation_bound_indexed_norm_entropy_fiber_2 ℓ k T) : padic_valuation_bound_indexed_norm_entropy_fiber_2 ℓ (m + k) (add_params S T) := fun x => by
  rw [add_params, padicNorm.mul, l_neg_pow_add_split]
  exact mul_le_mul (hS _) (hT _) (padicNorm.nonneg _) (l_neg_pow_positive m).le

theorem divisibility_smul_bounded (h : padic_valuation_bound_indexed_norm_entropy_fiber_2 ℓ m S) {c : ℚ} (hc : padicNorm ℓ c ≤ (ℓ : ℚ) ^ (-k)) : padic_valuation_bound_indexed_norm_entropy_fiber_2 ℓ (m + k) (c • S) :=
  fun x => by
    rw [Pi.smul_apply, smul_eq_mul, mul_comm, padicNorm.mul, l_neg_pow_add_split]
    exact mul_le_mul (h _) hc (padicNorm.nonneg _) (l_neg_pow_positive m).le

theorem smul (h : padic_valuation_bound_indexed_norm_entropy_fiber_2 ℓ m S) (c : ℚ) : padic_valuation_bound_indexed_norm_entropy_fiber_2 ℓ (m + padicValRat ℓ c) (c • S) := h.divisibility_smul_bounded (padic_norm_bound_by_val c)

theorem divisibility_integer_linear_combination (h : padic_valuation_bound_indexed_norm_entropy_fiber_2 ℓ m T) (a : (∀ v, X v) → (∀ v, Y v) → ℤ) (hS : ∀ x, S x = ∑ z, a x z * T z) :
    padic_valuation_bound_indexed_norm_entropy_fiber_2 ℓ m S := fun x => by
  rw [hS]
  refine padicNorm.sum_le' (fun z _ => ?_) (l_neg_pow_positive m).le
  rw [padicNorm.mul]
  exact (mul_le_of_le_one_left (padicNorm.nonneg _) (padicNorm.of_int _)).trans (h z)

protected theorem tensor_contraction (h : padic_valuation_bound_indexed_norm_entropy_fiber_2 ℓ m T) (A : ∀ v, X v → Y v → ℤ) :
    padic_valuation_bound_indexed_norm_entropy_fiber_2 ℓ m (tensor_contraction (fun v a b => (A v a b : ℚ)) T) :=
  h.divisibility_integer_linear_combination (fun x z => ∏ v, A v (x v) (z v)) fun x => by simp [tensor_contraction]

theorem divisibility_integral_coefficient {b : ℕ} (h : padic_valuation_bound_indexed_norm_entropy_fiber_2 ℓ b S) (hS : Integral S) (x : ∀ v, X v) : ∃ k : ℤ, S x = ℓ ^ b * k := by
  obtain ⟨n, hn⟩ := hS x
  obtain ⟨k, hk⟩ := padicNorm.dvd_iff_norm_le.2 (hn ▸ h x)
  exact ⟨k, by rw [hn, hk]; push_cast; rfl⟩

end padic_valuation_bound_indexed_norm_entropy_fiber_2

theorem divisibility_exists (S : (∀ v, X v) → ℚ) : ∃ m, padic_valuation_bound_indexed_norm_entropy_fiber_2 ℓ m S := by
  obtain ⟨m, hm⟩ := Finite.exists_ge fun x => padicValRat ℓ (S x)
  exact ⟨m, fun x => (padic_norm_bound_by_val _).trans (zpow_le_zpow_right₀ l_gt_one_indexed_norm_entropy_fiber.le (neg_le_neg (hm x)))⟩

theorem divisibility_sum_valuation_bound {ι : Type} [Fintype ι] {t : ι → (∀ v, X v) → ℚ} {m : ι → ℤ} (h : ∀ j, padic_valuation_bound_indexed_norm_entropy_fiber_2 ℓ (m j) (t j))
    {x : ∀ v, X v} (hx : (∑ j, t j) x ≠ 0) : ∃ j, m j ≤ padicValRat ℓ ((∑ j, t j) x) := by
  by_contra hlt
  have := padic_valuation_bound_indexed_norm_entropy_fiber_2.eval_finset_sum_valuation_height_bounds_5 (s := univ) (fun j _ => (h j).mono (Int.add_one_le_of_lt (not_le.1 (not_exists.1 hlt j)))) x
  rw [padicNorm.eq_zpow_of_nonzero hx, zpow_le_zpow_iff_right₀ l_gt_one_indexed_norm_entropy_fiber] at this
  omega

private theorem padic_norm_le_one_denominator_coprime {c : ℚ} (h : padicNorm ℓ c ≤ 1) : c.den.Coprime ℓ := by
  refine ((Nat.Prime.coprime_iff_not_dvd hℓ.out).2 fun hd => ?_).symm
  have hnum : padicNorm ℓ (c.num : ℚ) = 1 := (padicNorm.int_eq_one_iff _).2 fun hn =>
    hℓ.out.one_lt.ne' (Nat.eq_one_of_dvd_coprimes c.reduced (Int.natCast_dvd.1 hn) hd)
  rw [← Rat.mul_den_eq_num, padicNorm.mul] at hnum
  have := (mul_le_of_le_one_left (padicNorm.nonneg _) h).trans_lt ((padicNorm.nat_lt_one_iff _).2 hd)
  exact this.ne hnum

theorem padic_valuation_bound_indexed_norm_entropy_fiber_2.exists_positive_scalar_integral (h : padic_valuation_bound_indexed_norm_entropy_fiber_2 ℓ 0 S) (b : ℕ) :
    ∃ M : ℕ, Integral ((M : ℚ) • S) ∧ padic_valuation_bound_indexed_norm_entropy_fiber_2 ℓ b (S - (M : ℚ) • S) := by
  set d := ∏ x, (S x).den
  have hd : d.Coprime (ℓ ^ b) :=
    (Nat.Coprime.prod_left fun x _ => padic_norm_le_one_denominator_coprime (by simpa using h x)).pow_right b
  have hφ : (ℓ ^ b).totient ≠ 0 := (Nat.totient_pos.2 (pow_pos hℓ.out.pos b)).ne'
  refine ⟨d ^ (ℓ ^ b).totient, fun x => ?_, ?_⟩
  · obtain ⟨k, hk⟩ := (dvd_prod_of_mem (fun x => (S x).den) (mem_univ x)).trans (dvd_pow_self d hφ)
    refine ⟨k * (S x).num, ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, hk, Int.cast_mul, ← Rat.den_mul_eq_num]
    push_cast
    ring
  · have hdvd := padicNorm.dvd_iff_norm_le.1 (Nat.ModEq.pow_totient hd).dvd
    simpa [sub_smul] using h.divisibility_smul_bounded hdvd

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
