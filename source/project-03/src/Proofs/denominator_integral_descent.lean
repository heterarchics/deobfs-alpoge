module
public import Proofs.minor_divisibility_lifting

public section

namespace bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer

private def ideal_from_algebra_element (A L : Type) [CommRing A] [Field L] [Algebra A L] (z : L) :
    Ideal A :=
  Submodule.comap (LinearMap.toSpanSingleton A L z) (LinearMap.range (Algebra.linearMap A L))

private theorem mem_integral_closure_iff_exists_mul {A L : Type} [CommRing A] [Field L] [Algebra A L] {z : L}
    {r : A} : r ∈ ideal_from_algebra_element A L z ↔ ∃ w, algebraMap A L r * z = algebraMap A L w := by
  simp [ideal_from_algebra_element, Algebra.smul_def, eq_comm]

theorem denominator_ideal_implies_integral_descent_valuation_ring_division_transfer_3 : denominator_ideal_implies_integral_descent_valuation_ring_division_transfer_2 := by
  intro h_deformation R K _ _ _ g F k _ ρ L _ _ _ z hz
  set J := ideal_from_algebra_element ρ.Red L z
  have H_product_rule : ∀ i E, ρ.red (F.den i) * ρ.red (F.minor E) ∈ J.radical := by
    intro i E
    by_cases hE : ρ.red (F.minor E) = 0
    · simp [hE]
    obtain ⟨n, w, hw⟩ := hz i E hE
    exact ⟨n, mem_integral_closure_iff_exists_mul.2 ⟨w, by simpa [map_pow] using hw⟩⟩
  have hden : ∀ i, ∃ N, ρ.red (F.den i) ^ N ∈ J := by
    intro i
    obtain ⟨m, hm⟩ := h_deformation R K g F i
    have hmul : ∀ x ∈ Ideal.span (Set.range F.minor), ρ.red (F.den i) * ρ.red x ∈ J.radical := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨E, rfl⟩ := hx
        exact H_product_rule i E
      | zero => simp
      | add x y _ _ hx hy => simpa [mul_add] using add_mem hx hy
      | smul a x _ hx =>
        simpa [mul_left_comm] using J.radical.mul_mem_left (ρ.red a) hx
    have key := hmul _ hm
    rw [map_pow, ← pow_succ'] at key
    obtain ⟨N, hN⟩ := key
    exact ⟨(m + 1) * N, by rwa [pow_mul]⟩
  obtain ⟨u, v, boolean_component_weight, rfl⟩ := IsFractionRing.div_surjective (A := ρ.Red) z
  have cons_le_sum_pairs : v ≠ 0 := nonZeroDivisors.ne_zero boolean_component_weight
  have h_minimal_norm : algebraMap ρ.Red L v ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors boolean_component_weight
  obtain ⟨c, rfl⟩ : v ∣ u := by
    refine ρ.dvr_characterization_of_range u v cons_le_sum_pairs fun i => ?_
    obtain ⟨N, hN⟩ := hden i
    obtain ⟨w, hw⟩ := mem_integral_closure_iff_exists_mul.1 hN
    refine ⟨N, w, IsFractionRing.injective ρ.Red L ?_⟩
    rw [map_mul, map_mul, ← hw]
    field_simp
  exact ⟨c, by rw [map_mul]; field_simp⟩

end bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer
