module
public import Proofs.power_basis_height_bound

@[expose] public section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.quotient_norm_decomposition

open NumberField Module

theorem opaque_height_bound_implies_lattice_bound : height_bound_implies_lattice_bound := by
  intro main_result_ref K _ _ θ H hθ hH t
  obtain ⟨r, hr⟩ := main_result_ref K (θ : K) hθ (fun w => w.embedding (t w)) fun w hw => by
    rw [← InfinitePlace.embedding_of_isReal_apply hw, Complex.ofReal_im]
  refine ⟨∑ i, (round (r i) : 𝓞 K) * θ ^ (i : ℕ), fun w => ?_⟩
  have ratio_bound_2 : ‖w.embedding (θ : K)‖ ≤ H := (norm_embedding_le_house _ _).trans hH
  rw [← InfinitePlace.norm_embedding_eq, map_sub, hr w]
  push_cast
  simp only [map_sum, map_mul, map_pow, map_intCast]
  rw [← Finset.sum_sub_distrib]
  calc ‖∑ i, ((r i : ℂ) * w.embedding (θ : K) ^ (i : ℕ) -
          (round (r i) : ℂ) * w.embedding (θ : K) ^ (i : ℕ))‖
      ≤ ∑ i : Fin (finrank ℚ K), H ^ (i : ℕ) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [← sub_mul, norm_mul, norm_pow]
        have hi : ‖(r i : ℂ) - (round (r i) : ℂ)‖ ≤ 1 := by
          rw [← Complex.ofReal_intCast, ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_eq_abs]
          exact (abs_sub_round (r i)).trans (by norm_num)
        calc ‖(r i : ℂ) - (round (r i) : ℂ)‖ * ‖w.embedding (θ : K)‖ ^ (i : ℕ)
            ≤ 1 * H ^ (i : ℕ) :=
              mul_le_mul hi (pow_le_pow_left₀ (norm_nonneg _) ratio_bound_2 _) (by positivity) zero_le_one
          _ = H ^ (i : ℕ) := one_mul _
    _ = ∑ i ∈ Finset.range (finrank ℚ K), H ^ i := Fin.sum_univ_eq_sum_range (H ^ ·) _
    _ ≤ 1 + ∑ i ∈ Finset.range (finrank ℚ K), H ^ i := le_add_of_nonneg_left zero_le_one

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.quotient_norm_decomposition
