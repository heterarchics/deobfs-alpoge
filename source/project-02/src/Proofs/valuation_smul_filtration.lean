import Proofs.valuation_norm_properties
import Proofs.norm_decomposition_properties

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.integral_element_structure

open Module reduced_basis_valuation IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace main_result_130

variable {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K]
  [IsAlgClosed K]

theorem valuation_smul_pow (a : ℤ) (D : lattice_integral_closure K) (V : ValuationSubring K) :
    weight_function_sieve_bilinear_intersection_axioms ((a : ℚ) • D) V = weight_function_sieve_bilinear_intersection_axioms D V ^ a := by
  cases a with
  | ofNat m => simpa using valuation_nsmul_divisor m D V
  | negSucc m =>
    have h := valuation_nsmul_divisor (m + 1) D V
    rw [Int.cast_negSucc, neg_smul, divisor_valuation_neg, zpow_negSucc, h]

theorem valuation_smul_preserves_property {N : lattice_integral_closure K} (h : norm_decomposition L Ω K N) (a : ℤ) : norm_decomposition L Ω K ((a : ℚ) • N) := by
  cases a with
  | ofNat m => simpa using h.nat_smul m
  | negSucc m =>
    have h' := (h.nat_smul (m + 1)).neg_mem_2
    rw [← neg_smul] at h'
    rwa [Int.cast_negSucc]

theorem cons_zero_extend (S : zeta_function_structure K) {n : ℕ} (hn : n ≠ 0) : ∃ R : Finset K, finset_nontrivial R ∧
    ∀ V : ValuationSubring K, weight_function_sieve_bilinear_intersection_axioms (norm_of_finset K R) V ^ n = S.1.sup V.valuation := by
  choose r hr using fun s : K => IsAlgClosed.exists_pow_nat_eq s (Nat.pos_of_ne_zero hn)
  obtain ⟨s0, hs0, h0⟩ := S.2
  have hR : finset_nontrivial (S.1.image r) :=
    ⟨r s0, Finset.mem_image_of_mem r hs0, fun e => h0 (by rw [← hr s0, e, zero_pow hn])⟩
  refine ⟨S.1.image r, hR, fun V => le_antisymm ?_ ?_⟩
  · obtain ⟨ρ, hρ, e⟩ := valuation_of_integral_closure_attained (K := K) hR V
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hρ
    rw [← e, Algebra.algebraMap_self_apply, ← map_pow, hr]
    exact Finset.le_sup (f := V.valuation) hs
  · obtain ⟨s, hs, e⟩ := Finset.exists_mem_eq_sup S.1 ⟨s0, hs0⟩ V.valuation
    have h := valuation_of_element_le_integral_closure (K := K) hR V (Finset.mem_image_of_mem r hs)
    rw [Algebra.algebraMap_self_apply] at h
    rw [e, ← hr s, map_pow]
    exact pow_le_pow_left' h n

theorem finsupp_single_valuation_property (S : zeta_function_structure K) (q : ℚ) : norm_decomposition L Ω K (Finsupp.single S q) := by
  obtain ⟨R, hR, e⟩ := cons_zero_extend S q.den_nz
  refine (valuation_smul_preserves_property (integral_closure_is_integral_element (L := L) (Ω := Ω) (K := K) hR) q.num).congr fun V _ => ?_
  apply value_group_pow_injective q.den_nz
  have h1 : (q.den : ℚ) • Finsupp.single S q =
      (q.num : ℚ) • Finsupp.single S (1 : ℚ) := by
    rw [Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_one, mul_comm,
      Rat.mul_den_eq_num]
  rw [← valuation_nsmul_divisor, h1, valuation_smul_pow, valuation_single_divisor, valuation_smul_pow, ← e, ← zpow_natCast, ← zpow_natCast,
    ← zpow_mul, ← zpow_mul, mul_comm]

end main_result_130

theorem main_result_130 : prop_j_implication := by
  intro L Ω K _ _ _ _ _ t x _ hx D
  have := hx.closed
  exact Finsupp.induction D zero_is_integral_element fun S q D _ _ ih => (main_result_130.finsupp_single_valuation_property S q).add ih

end bounded_height_framework.scheme_height_bounds.integral_element_structure
