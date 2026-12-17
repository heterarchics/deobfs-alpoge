import Proofs.valuation_wronskian_bound_2
import Proofs.dvr_prime_ideal_valuation

set_option autoImplicit false
namespace derivation_approximation_framework.dvr_prime_ideal_valuation
open IntermediateField Set

theorem exists_polynomial_extending_derivations (monomial_weight : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) : derivation_approximation_framework.valuation_ring_special_element_existence := by
  intro k K _ _ _ _ fg σ _ _ O u i d
  obtain ⟨⟨height_data_distance, eventually_nonempty_reduction⟩, m, -⟩ := monomial_weight k K fg σ O u i d
  have := d.1.isAlgebraic_field
  have := fg_top_iff.1 fg
  have := Algebra.EssFiniteType.of_comp k (adjoin k (range u)) K
  have : Module.Finite (adjoin k (range u)) K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have : CharZero (adjoin k (range u)) := charZero_of_injective_algebraMap (algebraMap k _).injective
  have u0 := d.1.1.ne_zero i
  obtain ⟨⟨h, h1, h2, h3⟩, b⟩ := top (F := adjoin k (range u)) O (fun n z => by
    have := d.2.2 (MvPolynomial.C n) (MvPolynomial.C_ne_zero.2 (Nat.cast_ne_zero.2 z)) (by rw [MvPolynomial.vars_C]; exact Finset.notMem_empty i)
    rwa [MvPolynomial.aeval_C, map_natCast] at this) (u := ⟨u i, subset_adjoin _ _ ⟨i, rfl⟩⟩) (fun t => u0 (congrArg Subtype.val t)) d.2.1
  refine ⟨⟨h, h1, h2, fun O' d' => h3 O' ?_ d'.2.1⟩, fun un => b un.2.2⟩
  rintro ⟨a, t⟩ (o : a ∈ O)
  show a ∈ O'
  obtain ⟨⟨-, over_k_op⟩, m', -⟩ := monomial_weight k K fg σ O' u i d'
  obtain ⟨A, B, rfl⟩ := (mem_adjoin_range_iff k u a).1 t
  by_cases a0 : A = 0
  · simp [a0]
  by_cases index_three : B = 0
  · simp [index_three]
  obtain ⟨p, hp⟩ := to_fin_conversion u i a0
  obtain ⟨q, hq⟩ := to_fin_conversion u i index_three
  have z := zero_lt_iff.2 ((map_ne_zero O.valuation).2 u0)
  rw [← ValuationSubring.valuation_le_one_iff, map_div₀] at o ⊢
  rw [hp O eventually_nonempty_reduction m d.2.1 d.2.2, hq O eventually_nonempty_reduction m d.2.1 d.2.2, div_le_one₀ (pow_pos z _), pow_le_pow_iff_right_of_lt_one₀ z d.2.1] at o
  rw [hp O' over_k_op m' d'.2.1 d'.2.2, hq O' over_k_op m' d'.2.1 d'.2.2]
  exact div_le_one_of_le₀ (pow_le_pow_right_of_le_one' d'.2.1.le o) zero_le

end derivation_approximation_framework.dvr_prime_ideal_valuation
