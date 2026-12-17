import Mathlib
import Proofs.cyclotomic_quotient_cardinality

namespace invariant_function_structure

namespace artin_l_frobenius

namespace shift_operator_exact_sequences

variable {A : Type*} [AddCommGroup A]

theorem neille_poly_commutes_with_end (σ : AddMonoid.End A) (n : ℕ) : sum_of_iterated_endomorphism σ n * σ = σ * sum_of_iterated_endomorphism σ n := by
  unfold sum_of_iterated_endomorphism
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (pow_mul_comm' σ i)

theorem neille_poly_factorization (σ : AddMonoid.End A) (n : ℕ) : (1 - σ) * sum_of_iterated_endomorphism σ n = 1 - σ ^ n := by
  unfold sum_of_iterated_endomorphism
  exact mul_neg_geom_sum σ n

theorem neille_poly_range_in_ker_of_one_minus_sigma (σ : AddMonoid.End A) (n : ℕ) (hσ : σ ^ n = 1) :
    (sum_of_iterated_endomorphism σ n).range ≤ (1 - σ).ker := by
  rintro _ ⟨a, rfl⟩
  change ((1 - σ) * sum_of_iterated_endomorphism σ n) a = 0
  rw [neille_poly_factorization, hσ, sub_self]
  rfl

theorem one_minus_sigma_range_in_neille_poly_kernel (σ : AddMonoid.End A) (n : ℕ) (hσ : σ ^ n = 1) :
    (1 - σ).range ≤ (sum_of_iterated_endomorphism σ n).ker := by
  rintro _ ⟨a, rfl⟩
  change (sum_of_iterated_endomorphism σ n * (1 - σ)) a = 0
  have h : sum_of_iterated_endomorphism σ n * (1 - σ) = (1 - σ) * sum_of_iterated_endomorphism σ n := by
    rw [mul_sub, sub_mul, mul_one, one_mul, neille_poly_commutes_with_end]
  rw [h, neille_poly_factorization, hσ, sub_self]
  rfl

end shift_operator_exact_sequences

end artin_l_frobenius

end invariant_function_structure
