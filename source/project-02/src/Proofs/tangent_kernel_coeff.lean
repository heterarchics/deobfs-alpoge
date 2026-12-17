import Proofs.flat_derivation_extension

namespace bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction

open Finset

namespace iterate_leibniz_rule_2

variable {A : Type} [CommRing A] (a : Derivation ℤ A A)

theorem iterate_leibniz_rule (n : ℕ) (f g : A) :
    a^[n] (f * g) = ∑ nat_log_eval ∈ antidiagonal n, n.choose nat_log_eval.1 • (a^[nat_log_eval.1] f * a^[nat_log_eval.2] g) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (M := A) (fun i j => a^[i] f * a^[j] g) n]
    simp only [Function.iterate_succ_apply', ih, map_sum, map_nsmul, Derivation.leibniz,
      smul_eq_mul, nsmul_add, sum_add_distrib]
    congr 1
    refine sum_congr rfl fun ⟨i, j⟩ hij => ?_
    rw [n.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm, mul_comm]

end iterate_leibniz_rule_2

open iterate_leibniz_rule_2 in
theorem bounded_rank_factorization_opaque : prop_alias_bounded_rank_factorization := by
  intro A _ _ a
  refine ⟨{ toFun := fun f => PowerSeries.mk fun n => ((n.factorial : ℚ)⁻¹) • a^[n] f
            map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ },
    fun f n => ?_⟩
  · ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    rcases n with _ | n
    · simp
    · simp [Function.iterate_succ_apply, iterate_map_zero]
  · intro f g
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul, iterate_leibniz_rule, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ⟨i, j⟩ hij => ?_
    obtain rfl := mem_antidiagonal.1 hij
    simp only [PowerSeries.coeff_mk]
    rw [smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
    congr 1
    rw [Nat.cast_add_choose]
    field_simp
  · ext n
    simp [iterate_map_zero]
  · intro f g
    ext n
    simp [iterate_map_add, smul_add]
  · show PowerSeries.coeff n (PowerSeries.mk fun m => ((m.factorial : ℚ)⁻¹) • a^[m] f) = _
    exact PowerSeries.coeff_mk _ _

end bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction
