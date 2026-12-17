import Proofs.scheme_ideal_approximation

open bounded_height_framework.main_multivariable_approximation bounded_height_framework.V.extended_scheme_height_properties

namespace bounded_height_framework.main_multivariable_approximation.valuation_bound_integrality

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

variable (k) in
def valuation_bound_def (ξ : Fin n → K) (J : ℕ) (w : K) : Prop :=
  valuation_dominance_condition_main_multivariable_approximation k (fun i => (Fin.cons 1 ξ : Fin (n + 1) → K) i ^ J) w

variable {ξ : Fin n → K} {J J' : ℕ} {w w' : K}

theorem valuation_bound_iff_valuation_bound_integrality : valuation_bound_def k ξ J w ↔
    ∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) →
    ∀ i0 : Fin (n + 1), (∀ i, O.valuation ((Fin.cons 1 ξ : Fin (n + 1) → K) i) ≤
      O.valuation ((Fin.cons 1 ξ : Fin (n + 1) → K) i0)) →
        O.valuation w ≤ O.valuation ((Fin.cons 1 ξ : Fin (n + 1) → K) i0) ^ J := by
  constructor
  · intro h O hO i0 hmax
    obtain ⟨j, hj⟩ := h O hO
    rw [map_pow] at hj
    exact hj.trans (pow_le_pow_left₀ zero_le (hmax j) J)
  · intro h O hO
    obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ := Finite.exists_max fun i => O.valuation ((Fin.cons 1 ξ : Fin (n + 1) → K) i)
    exact ⟨i0, by rw [map_pow]; exact h O hO i0 kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩

theorem max_coordinate_valuation_ge_one {O : ValuationSubring K} {i0 : Fin (n + 1)}
    (hmax : ∀ i, O.valuation ((Fin.cons 1 ξ : Fin (n + 1) → K) i) ≤
      O.valuation ((Fin.cons 1 ξ : Fin (n + 1) → K) i0)) :
    1 ≤ O.valuation ((Fin.cons 1 ξ : Fin (n + 1) → K) i0) := by
  simpa using hmax 0

theorem valuation_bound_def.zero_2 : valuation_bound_def k ξ J 0 :=
  valuation_bound_iff_valuation_bound_integrality.2 fun O _ _ _ => by simp

theorem valuation_bound_def.add (h : valuation_bound_def k ξ J w) (h' : valuation_bound_def k ξ J w') :
    valuation_bound_def k ξ J (w + w') := by
  refine valuation_bound_iff_valuation_bound_integrality.2 fun O hO i0 hmax => ?_
  exact (O.valuation.map_add w w').trans
    (max_le (valuation_bound_iff_valuation_bound_integrality.1 h O hO i0 hmax) (valuation_bound_iff_valuation_bound_integrality.1 h' O hO i0 hmax))

theorem valuation_bound_def.smul (c : k) (h : valuation_bound_def k ξ J w) :
    valuation_bound_def k ξ J (algebraMap k K c * w) := by
  refine valuation_bound_iff_valuation_bound_integrality.2 fun O hO i0 hmax => ?_
  rw [map_mul]
  exact (mul_le_of_le_one_left' (O.valuation_le_one ⟨_, hO c⟩)).trans
    (valuation_bound_iff_valuation_bound_integrality.1 h O hO i0 hmax)

theorem valuation_bound_def.mul (h : valuation_bound_def k ξ J w) (h' : valuation_bound_def k ξ J' w') :
    valuation_bound_def k ξ (J + J') (w * w') := by
  refine valuation_bound_iff_valuation_bound_integrality.2 fun O hO i0 hmax => ?_
  rw [map_mul, pow_add]
  exact mul_le_mul' (valuation_bound_iff_valuation_bound_integrality.1 h O hO i0 hmax) (valuation_bound_iff_valuation_bound_integrality.1 h' O hO i0 hmax)

theorem valuation_bound_def.mono (left_kernel_of_one_minus_eps : J ≤ J') (h : valuation_bound_def k ξ J w) : valuation_bound_def k ξ J' w := by
  refine valuation_bound_iff_valuation_bound_integrality.2 fun O hO i0 hmax => ?_
  exact (valuation_bound_iff_valuation_bound_integrality.1 h O hO i0 hmax).trans (pow_le_pow_right₀ (max_coordinate_valuation_ge_one hmax) left_kernel_of_one_minus_eps)

theorem valuation_bound_def.growth_bound_finset_sum {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ a ∈ s, valuation_bound_def k ξ J (f a)) :
    valuation_bound_def k ξ J (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (valuation_bound_def.zero_2 : valuation_bound_def k ξ J 0)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem bounded_degree_polynomial_family.linear_combination_preserves_property_valuation_bound_integrality {N r E : ℕ} {x : Fin N → K} (c : Fin r → k) (s : Fin r → K)
    (h : ∀ a, bounded_degree_polynomial_family k x ξ E J (s a)) :
    bounded_degree_polynomial_family k x ξ E J (∑ a, algebraMap k K (c a) * s a) := by
  intro b
  rw [Finset.sum_mul]
  refine valuation_bound_def.growth_bound_finset_sum _ _ fun a _ => ?_
  rw [mul_assoc]
  exact valuation_bound_def.smul (c a) (h a b : valuation_bound_def k ξ J _)

theorem bounded_degree_polynomial_family.base_preimage {E : ℕ} (Y : presentation_data_descent_data_frobenius_lifting k K) {s : K} (h : bounded_degree_polynomial_family k Y.x ξ E J s) :
    valuation_bound_def k ξ J s := by
  simpa [valuation_bound_def, Y.x_zero] using h 0

end bounded_height_framework.main_multivariable_approximation.valuation_bound_integrality
