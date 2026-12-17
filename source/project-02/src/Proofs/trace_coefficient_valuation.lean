import Proofs.polynomial_det_degree_bound
import Proofs.polynomial_basis_decomposition
import Proofs.fiber_discriminant_polynomial

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
open integral_covering_and_lifting

section
variable {R : Type} [CommRing R] {k m e : ℕ} {φ y : R⸨X⸩} {n : Fin k → ℕ} {b : Fin k → R⸨X⸩}
  {N : Matrix (Fin k) (Fin k) R[X]}

theorem distinct_residues_monic_family.trace_coeff_zero_below_threshold (hb : distinct_residues_monic_family n b) (hφ : leading_term_at_k k φ) (hy : pole_bound_property m y)
    (hN : ∀ l, y * b l = ∑ l', aeval φ (N l l') * b l') (he : m < e * k) : N.trace.coeff e = 0 := by
  rw [Matrix.trace, finsetSum_coeff]
  refine Finset.sum_eq_zero fun l _ => hb.coeff_zero_below_vanishing_bound (q := N l) (m := m + n l) hφ ?_ (by push_cast; omega)
  exact hN l ▸ hy.mul (hb.monic l).unit_series_implies_valuation

theorem distinct_residues_monic_family.trace_coeff_equals_k (hb : distinct_residues_monic_family n b) (hφ : leading_term_at_k k φ) (hy : leading_term_at_k (e * k) y)
    (hN : ∀ l, y * b l = ∑ l', aeval φ (N l l') * b l') : N.trace.coeff e = k := by
  have h : ∀ l, (N l l).coeff e = 1 := fun l => by
    have hm := hy.mul (hb.monic l)
    rw [hN l] at hm
    exact (hb.algHom_coeff_linear (q := N l) hφ hm.unit_series_implies_valuation).symm.trans hm.1
  simp [Matrix.trace, h]

end

theorem nonvanishing_tuple_implies_coefficient_valuation_bound : prop_a_implies_prop_d := by
  intro _ _ k m hk
  obtain ⟨c, hc, det_bound_divisibility⟩ := det_factorization_monic_polynomial k m hk
  refine ⟨c, hc, fun A γ φ f h hA hφ hf hh => ?_⟩
  obtain ⟨n, b, hn, hb⟩ := existence_of_n_and_b hA hk hφ hf
  choose N hN using fun a a' => hb.equiv_between_generators fun l => h a * h a' * b l
  have hN' : ∀ a a' l, ((h a).1 * (h a').1) * (b l).1 = ∑ l', aeval φ.1 (N a a' l l') * (b l').1 := fun a a' l => by
    simpa only [Subalgebra.coe_mul, AddSubmonoidClass.coe_finsetSum, aeval_coe_eq] using congrArg Subtype.val (hN a a' l)
  have hm : ∀ a a' : Fin k, leading_term_at_k (2 * m + a + a') ((h a).1 * (h a').1) := fun a a' => by
    rw [show 2 * m + a + a' = m + a + (m + a') by omega]
    exact (hh a).mul (hh a')
  obtain ⟨D, hD, hd, hG⟩ := det_bound_divisibility (Matrix.of fun a a' => (N a a').trace)
    (fun a a' e he => hn.trace_coeff_zero_below_threshold hφ (hm a a').unit_series_implies_valuation (hN' a a') he)
    fun a a' e he => hn.trace_coeff_equals_k hφ (he ▸ hm a a') (hN' a a')
  refine ⟨D, hD, hd, fun T hT => ?_⟩
  rw [← eval_C_mul, ← hG, ← coe_evalRingHom, RingHom.map_det, vandermonde_moment_matrix]
  congr 1
  ext a a'
  simpa using trace_eval_sum_eq_matrix_trace hk hT (hb.discriminant_nonzero_for_basis hk hT) (hN a a')

end bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
