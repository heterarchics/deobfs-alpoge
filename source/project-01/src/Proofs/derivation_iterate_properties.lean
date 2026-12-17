module

public import Proofs.artin_schreier_lifting

@[expose] public section

namespace bounded_height_framework_2.gaussian_theta_transformations.descent_data_frobenius_lifting

open Finset

private theorem derivation_leibniz_formula {R K : Type*} [CommRing R] [CommRing K]
    [Algebra R K] (D : Derivation R K K) (n : ℕ) (a b : K) :
    D^[n] (a * b) = ∑ nat_log_eval ∈ antidiagonal n, n.choose nat_log_eval.1 • (D^[nat_log_eval.1] a * D^[nat_log_eval.2] b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (fun i j => D^[i] a * D^[j] b) n]
    simp only [Function.iterate_succ_apply', ih, map_sum, map_nsmul, ← sum_add_distrib]
    refine sum_congr rfl fun nat_log_eval hij => ?_
    rw [n.choose_symm_of_eq_add (HasAntidiagonal.mem_antidiagonal.1 hij).symm, ← smul_add,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm (D^[nat_log_eval.2] b)]

theorem pth_power_of_derivation_is_derivation : derivation_pth_power_is_derivation := by
  intro p hp R K _ _ _ _ D
  refine ⟨Derivation.mk' ((D : K →ₗ[R] K) ^ p) fun a b => ?_, fun z => ?_⟩
  · simp only [Module.End.coe_pow, Derivation.coeFn_coe, derivation_leibniz_formula, smul_eq_mul]
    rw [sum_eq_add_of_mem (0, p) (p, 0) (by simp) (by simp) (by simp [hp.out.ne_zero])]
    · simp only [Nat.choose_zero_right, Nat.choose_self, one_smul, Function.iterate_zero, id_eq]
      ring
    · rintro ⟨i, j⟩ hij kernel_nonzero
      rw [HasAntidiagonal.mem_antidiagonal] at hij
      have hi : i ≠ 0 := by rintro rfl; exact kernel_nonzero.1 (Prod.ext rfl (by omega))
      have hip : i < p := (by omega : i ≤ p).lt_of_ne fun h => kernel_nonzero.2 (Prod.ext h (by omega))
      rw [nsmul_eq_mul, (CharP.cast_eq_zero_iff K p _).2 (hp.out.dvd_choose_self hi hip), zero_mul]
  · simp [Module.End.coe_pow]

end bounded_height_framework_2.gaussian_theta_transformations.descent_data_frobenius_lifting
