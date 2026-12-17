module
public import Proofs.product_entropy_bounds
public import Proofs.prime_ideal_ramification
public import Proofs.height_degree_scaling

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds
open Finset Real NumberField IsDedekindDomain Module
open scoped Classical

theorem nsmul_map_descent : ramification_height := by
  intro K K' _ _ _ _ φ S
  let _ : Algebra K' K := φ.toAlgebra
  have hφ : ∀ x, φ x = algebraMap K' K x := fun _ => rfl
  obtain ⟨u, e, f, he, hf, add_order_eq_n, hnorm, hsurj, hsum⟩ := ramification_height.prime_ideal_ramification_decomposition.decomposition_data_exists_prime_ideal_ramification_decomposition K' K
  have total_coeff_degree : (finrank ℚ K : ℝ) = finrank K' K * finrank ℚ K' := by
    rw [← Module.finrank_mul_finrank ℚ K' K]; push_cast; ring
  have hd' : (0 : ℝ) < finrank ℚ K' := by exact_mod_cast Module.finrank_pos
  have hd : (0 : ℝ) < finrank K' K := by exact_mod_cast Module.finrank_pos
  have nonvanishing_log_representation : ∀ {L : Type} [Field L] [NumberField L] (p : HeightOneSpectrum (𝓞 L)), 0 ≤ local_height_weight p :=
    fun p => Real.log_natCast_nonneg _
  refine ⟨fun x => ?_, S.image u, ?_, fun x => ?_, fun x hx hS p hp => ?_⟩
  · simp only [degree_weight_finsupp, hφ, ramification_height.place_height_degree_scaling.logHeight_scales_by_finite_rank, total_coeff_degree]
    field_simp
  · have h1 : ∑ p ∈ S.image u, local_height_weight p ≤ ∑ q ∈ S, local_height_weight q := by
      refine (Finset.sum_image_le_of_nonneg fun p _ => nonvanishing_log_representation p).trans (Finset.sum_le_sum fun q _ => ?_)
      rw [hnorm q]
      have : (1 : ℝ) ≤ f q := by exact_mod_cast hf q
      nlinarith [nonvanishing_log_representation (u q)]
    have h0 : 0 ≤ ∑ p ∈ S.image u, local_height_weight p := Finset.sum_nonneg fun p _ => nonvanishing_log_representation p
    rw [div_le_iff₀ hd']
    have : (1 : ℝ) ≤ finrank ℚ K' := by exact_mod_cast Module.finrank_pos
    nlinarith
  · set g : HeightOneSpectrum (𝓞 K') → ℝ := fun p => (max 0 (valuation_log_val p x) : ℝ) * local_height_weight p with hg
    have hg0 : ∀ p, 0 ≤ g p := fun p => mul_nonneg (le_max_left _ _) (nonvanishing_log_representation p)
    have log_height_bound_2 : ∀ q ∈ S, (max 0 (valuation_log_val q (φ x)) : ℝ) * local_height_weight q = (e q * f q : ℕ) * g (u q) := by
      intro q _
      rw [hφ, add_order_eq_n, hnorm]
      have hm : max 0 ((e q : ℝ) * valuation_log_val (u q) x) = e q * max 0 (valuation_log_val (u q) x : ℝ) := by
        rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg _), mul_zero]
      simp only [hg, Int.cast_mul, Int.cast_natCast, hm, Nat.cast_mul]
      ring
    have log_bound : ∑ q ∈ S, (max 0 (valuation_log_val q (φ x)) : ℝ) * local_height_weight q ≤
        finrank K' K * ∑ p ∈ S.image u, g p := by
      rw [Finset.sum_congr rfl log_height_bound_2,
        ← Finset.sum_fiberwise_of_maps_to (g := u) (t := S.image u) (fun q hq => Finset.mem_image_of_mem u hq),
        Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ => ?_
      have last_component_2 : ∀ q ∈ S.filter (fun q => u q = p), ((e q * f q : ℕ) : ℝ) * g (u q) = (e q * f q : ℕ) * g p := by
        intro q hq; rw [(Finset.mem_filter.1 hq).2]
      rw [Finset.sum_congr rfl last_component_2, ← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (hg0 p)
      exact_mod_cast hsum p _ fun q hq => (Finset.mem_filter.1 hq).2
    rw [total_coeff_degree, div_le_div_iff₀ (by positivity) hd']
    calc (∑ q ∈ S, (max 0 (valuation_log_val q (φ x)) : ℝ) * local_height_weight q) * finrank ℚ K'
        ≤ (finrank K' K * ∑ p ∈ S.image u, g p) * finrank ℚ K' :=
          mul_le_mul_of_nonneg_right log_bound hd'.le
      _ = (∑ p ∈ S.image u, g p) * (finrank K' K * finrank ℚ K') := by ring
  · obtain ⟨q, rfl⟩ := hsurj p
    have hq : q ∉ S := fun h => hp (Finset.mem_image_of_mem u h)
    have := hS q hq
    rw [hφ, add_order_eq_n] at this
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (by exact_mod_cast (he q).ne')
    · exact h

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds
