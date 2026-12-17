module
public import Proofs.witt_filtration_graded
public import Auxiliary.geometric_series_inequalities

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.height_bound_implications.bounded_pole_structure
open scoped ENNReal

theorem euler_product_factorization (p : ℕ) [Fact p.Prime] {s m : ℕ} (x : ℝ≥0∞) :
    weighted_ennreal_sum p (s := s) (m := m) x (fun _ => True) = ∏ v : Fin s × Fin m, (1 - x ^ degree_weight_witt_verschiebung_filtration p v)⁻¹ := by
  rw [← valuation_weight_filtration.fintype_prod_pow_sum_eq_inv_one_minus]
  unfold weighted_ennreal_sum
  rw [← (Finsupp.equivFunOnFinite (α := Fin s × Fin m) (M := ℕ)).symm.tsum_eq]
  congr 1
  funext a
  rw [if_pos trivial, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
    ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, smul_eq_mul]
  rw [← pow_mul, mul_comm]

theorem euler_factor_nonzero_finite (p : ℕ) [Fact p.Prime] {s m : ℕ} {x : ℝ≥0∞} (hx : x < 1) :
    weighted_ennreal_sum p (s := s) (m := m) x (fun _ => True) ≠ 0 ∧
      weighted_ennreal_sum p (s := s) (m := m) x (fun _ => True) ≠ ⊤ := by
  rw [euler_product_factorization]
  refine ⟨Finset.prod_ne_zero_iff.2 fun v _ =>
    ENNReal.inv_ne_zero.2 (ENNReal.sub_ne_top ENNReal.one_ne_top),
    ENNReal.prod_ne_top fun v _ => ENNReal.inv_ne_top.2 ?_⟩
  have hw : degree_weight_witt_verschiebung_filtration p v ≠ 0 :=
    mul_ne_zero (Nat.succ_ne_zero _) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  exact (tsub_pos_of_lt (pow_lt_one₀ zero_le hx hw)).ne'

def half_pow_inv_N (N : ℕ) : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ ((N : ℝ)⁻¹)

theorem half_pow_inv_N_pow_N {N : ℕ} (hN : N ≠ 0) : half_pow_inv_N N ^ N = 2⁻¹ := by
  unfold half_pow_inv_N
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hN),
    ENNReal.rpow_one]

theorem half_pow_inv_N_pos (N : ℕ) : 0 < half_pow_inv_N N :=
  ENNReal.rpow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) (ENNReal.inv_ne_top.2 two_ne_zero)

theorem half_pow_inv_N_lt_one {N : ℕ} (hN : N ≠ 0) : half_pow_inv_N N < 1 := by
  by_contra h
  have h1 : 1 ≤ half_pow_inv_N N ^ N := one_le_pow₀ (not_lt.1 h)
  rw [half_pow_inv_N_pow_N hN] at h1
  exact absurd h1 (by norm_num)

end bounded_height_framework_2.height_bound_implications.bounded_pole_structure

theorem bounded_height_framework_2.height_bound_implications.bounded_pole_structure.holds_for_all_primes : ∀ (p : ℕ) [Fact p.Prime], bounded_height_framework_2.height_bound_implications.bounded_pole_structure.convergent_weighted_sum_exists p := by
  intro p _ s l _
  have hN : p ^ 2 ^ l ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hx := bounded_height_framework_2.height_bound_implications.bounded_pole_structure.half_pow_inv_N_lt_one hN
  exact ⟨_, bounded_height_framework_2.height_bound_implications.bounded_pole_structure.half_pow_inv_N_pos _, hx, bounded_height_framework_2.height_bound_implications.bounded_pole_structure.half_pow_inv_N_pow_N hN,
    bounded_height_framework_2.height_bound_implications.bounded_pole_structure.euler_factor_nonzero_finite p hx⟩
