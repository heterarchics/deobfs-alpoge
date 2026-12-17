import Proofs.basis_avoidance_ideal_powers
import Proofs.hahn_series_basis_span
import Proofs.dedekind_from_aeval

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
open integral_covering_and_lifting

theorem conclusion_g_holds : conclusion_g := by
  intro cl product_gaussian_measure fl valuation_to_absolute_value_valuation_norm_height_bounds dg g k C hC hn hk
  obtain ⟨e, he⟩ := exists_power_basis cl hC
  have hA := product_gaussian_measure.1 g C hC
  have sieve_nonzero_cond : ∀ j, 2 * g ≤ j → j ∉ C.cardinality_delta_norm_bounds := fun j hj h => absurd (hC.range j h).2 (not_lt.2 hj)
  have h_nat_degree_bound_3 : ∀ j (hj : 2 * g ≤ j), leading_term_at_k j (e ⟨j, sieve_nonzero_cond j hj⟩).1 := fun j hj => by
    simpa using valuation_preserved_by_linear_combination cl hC e he hj (sieve_nonzero_cond j hj) 0
  obtain ⟨⟨b₀, hb₀⟩, -⟩ := fl _ g k _ _ hA (by omega) (h_nat_degree_bound_3 k (by omega)) (h_nat_degree_bound_3 (k + 1) (by omega))
  obtain ⟨a, ha⟩ := surj_units_and_elements valuation_to_absolute_value_valuation_norm_height_bounds e _ hb₀.exists_element_with_property_j ((Finset.range k).subtype (· ∉ C.cardinality_delta_norm_bounds))
    ⟨k, sieve_nonzero_cond k (by omega)⟩
  have hφ := valuation_preserved_by_linear_combination cl hC e he (by omega) (sieve_nonzero_cond k (by omega)) a
  refine ⟨_, hφ, fun β => ?_⟩
  by_contra hβ
  obtain ⟨⟨b, hb⟩, -⟩ := fl _ g k _ _ hA (by omega) hφ (h_nat_degree_bound_3 (k + 1) (by omega))
  obtain ⟨hr, hd⟩ := dg _ k _ b β hb hn
  obtain ⟨x, x', h | h⟩ := hd (by omega)
  · have h₃ : Module.rank ℂ (C.ring ⧸ RingHom.ker x ^ 3 * RingHom.ker x ^ 0) = (2 + 1 : ℕ) := by
      rw [pow_zero, mul_one]
      exact (hr x x).1
    exact ha x x 3 0 2 h₃ (by simp)
      (span_plus_subalgebra_is_top cl product_gaussian_measure hC e he _ (rank_quotient_complement_subalgebra h₃) (by omega) (by omega)) β (by simpa using h)
  · have h₄ : Module.rank ℂ (C.ring ⧸ RingHom.ker x ^ 2 * RingHom.ker x' ^ 2) = (3 + 1 : ℕ) := (hr x x').2
    exact ha x x' 2 2 3 h₄ ((ncard_insert_le _ _).trans_lt (by simp))
      (span_plus_subalgebra_is_top cl product_gaussian_measure hC e he _ (rank_quotient_complement_subalgebra h₄) (by omega) (by omega)) β h

end bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
