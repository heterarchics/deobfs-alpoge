import Proofs.valuation_dichotomy_height
import Proofs.asymptotic_index_bound

open bounded_height_framework_2.main_multivariable_approximation in
theorem derivation_frame_existence.main_result_41 : linear_independence_with_weighted_bound → bounded_linear_independence_degree → derivation_frame_existence.number_field_p_adic_transfer → derivation_frame_existence.equiv_structure := by
  intro ms sc addition_is_invariant k E _ _ _ _ p Y ξ t Δ Z X w B p0 b c x0 x power_sum_product_bound l
  have : CharZero k := RingHom.charZero (algebraMap k ℂ)
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero p0.ne'
  obtain ⟨a, h⟩ := (sc k E _ Y ξ p0 b).2
  obtain ⟨τ, u, e, v⟩ := ms _ _ 1 1 Z (fun b => map_polynomial_to_complex (X b)) w 1 B p0 zero_le_one (by rw [pow_one, c.1]; exact (congrArg map_polynomial_to_complex x0).trans (Polynomial.map_C _)) power_sum_product_bound
    (fun q m => by rw [Nat.cast_one, one_mul, one_mul]; exact l q m) (2 * 3 ^ p * a + 1 : ℕ)
  obtain ⟨m, ⟨r, S, n, i, d⟩, j, y, f, g, z⟩ := (v.and (derivation_frame_existence.local_isometry_decomposition_2.fiber_card a p e u)).exists
  rw [f, g] at d
  obtain ⟨s, q, o⟩ := addition_is_invariant k E _ _ _ _ r Y.x ξ t Δ Z X S c x i d
  exact ⟨j, by_contra fun w => (z r (h (j + 1) j y r s (fun t m => by_contra fun n => w ⟨t, n, m⟩) q o)).not_ge n⟩
