import Proofs.iterated_power_tower
import Proofs.poly_size_bound

set_option autoImplicit false
namespace approximation_growth_bounds
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace efficient_domain_existence

theorem Le_iterated_shift {R j s : ℕ} (h : Le j R s) (k : ℕ) : Le (j + 3 * k) R (iterate_99^[k] s) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (ih.add Le.rational_num_bound).pow Le.rational_num_bound

theorem bound_E2 {R N : ℕ} (hR : growth_param_conditions R) (hN : N ≤ R) : c_n_le_D_n N ≤ E 2 R := by
  have a : ∀ j, Le j R N := fun _ => Le.le_of_le_R hN
  have s : Le 4 R ((N + 4) * (2 * N + 9) + 1) :=
    ((((a 1).add Le.rational_num_bound).mul ((Le.mul Le.rational_num_bound (a 0)).add Le.rational_num_bound)).add Le.rational_num_bound)
  obtain ⟨k, hk⟩ : ∃ k, k = 2 * ((N * N + (N * N + 3)) * (N * N) + 1 + 1) := ⟨_, rfl⟩
  have matrix_right_inverse : Le 7 R k := hk ▸ Le.mul Le.rational_num_bound ((((((a 1).mul (a 1)).add (((a 0).mul (a 0)).add Le.rational_num_bound)).mul
    ((a 2).mul (a 2))).add Le.rational_num_bound).add Le.rational_num_bound)
  have K : Le (4 + 3 * k + 1) R (ceil_t_pow N) := hk ▸ (Le_iterated_shift s _).add Le.rational_num_bound
  have c : Le (4 + 3 * k + 1 + 4) R (c_n_le_D_n N) := ((Le.pow Le.rational_num_bound K).add (a _)).add ((K.add Le.rational_num_bound).pow Le.rational_num_bound)
  have matrix_left_inverse : Le 11 R (4 + 3 * k + 1 + 4) := ((Le.add Le.rational_num_bound (Le.mul Le.rational_num_bound matrix_right_inverse)).add Le.rational_num_bound).add Le.rational_num_bound
  exact ((c hR).trans (iterated_op_monotone (le_one_of_le_enum hR matrix_left_inverse.mono) R)).trans (mono_right_2 _ (E_geq_R_monotone_lower_bound 1 R))

end efficient_domain_existence

theorem lie_algebra_divisibility_approximation_growth_bounds_3 : lie_algebra_divisibility_approximation_growth_bounds_2 := fun ι _ _ R hR hι => by
  refine ⟨efficient_domain_existence.c_n_le_D_n (Fintype.card ι), efficient_domain_existence.bound_E2 hR hι, fun 𝔫 q δ U hp hq _ hU H x hx ht i j => ?_⟩
  have := efficient_domain_existence.subpolynomial_counting_bound 𝔫.toSubmodule δ _ U q x rfl ⟨fun a ha b hb => 𝔫.lie_mem ha hb, hp, fun u hu => (hU u hu).1,
    fun u hu => (hU u hu).2, fun r hr x hx h i j => Int.natAbs_dvd.1 (H r.natAbs
      (Int.natCast_dvd_natCast.1 (Int.natAbs_dvd.2 hr)) x hx (fun u hu => Int.natAbs_dvd.2 (h u hu)) i j)⟩
    (Int.natCast_ne_zero.2 hq.ne') hx (fun w hw => trace_mul_comm x w ▸ ht w hw) i j
  exact_mod_cast this

end approximation_growth_bounds
