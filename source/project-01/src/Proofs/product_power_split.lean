import Proofs.witt_vector_valuation_bounds

namespace bounded_height_framework_2.witt_vector_valuation_filtration

private theorem product_power_split {R ι : Type} [CommRing R] [Fintype ι] (F : ι → R)
    (N : ℕ) (k : ι → ℕ) (hk : ∀ i, k i ≤ N) :
    (∏ i, F i ^ (N - k i)) * ∏ i, F i ^ k i = ∏ i, F i ^ N := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_add, Nat.sub_add_cancel (hk i)]

theorem product_power_cancellation_witt_vector_valuation_filtration_3_3 : product_power_cancellation_witt_vector_valuation_filtration_3_2 := by
  intro R _ ι _ F N k E a hk hE
  calc E * (a * ∏ i, F i ^ (N - k i)) * ∏ i, F i ^ k i
      = a * (E * ((∏ i, F i ^ (N - k i)) * ∏ i, F i ^ k i)) := by ring
    _ = a := by rw [product_power_split F N k hk, hE, mul_one]

end bounded_height_framework_2.witt_vector_valuation_filtration
