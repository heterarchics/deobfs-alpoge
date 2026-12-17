module

public import Proofs.weighted_prime_sum_bounds

@[expose] public section

namespace additive_combinatorics_sieve

open Real MeasureTheory Filter Topology laplace_transform_lipschitz

theorem integrable_exp_lipschitz_product {n : ℕ} {a r : Fin n → ℝ} {D : ℝ → ℝ} {L : NNReal}
    (hr : ∀ k, 0 < r k) (hD : LipschitzWith L D) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun u => (∑ k, a k * rexp (-r k * u)) * D (t + u)) (Set.Ioi 0) := by
  have h : IntegrableOn (fun u => ∑ k, a k * (rexp (-r k * u) * D (t + u))) (Set.Ioi 0) :=
    integrable_finsetSum _ fun k _ => (integrable_exp_mul_lipschitz hD (hr k) ht).const_mul (a k)
  refine h.congr_fun (fun u _ => ?_) measurableSet_Ioi
  simp only [Finset.sum_mul, mul_assoc]

theorem sum_linearity_additive_combinatorics_sieve_2 {ι : Type*} (s : Finset ι) {n : ℕ} {a r : Fin n → ℝ}
    {D : ι → ℝ → ℝ} {L : ι → NNReal} (hr : ∀ k, 0 < r k) (hD : ∀ i, LipschitzWith (L i) (D i))
    {t : ℝ} (ht : 0 ≤ t) :
    exponential_sum_integral_transform a r (fun v => ∑ i ∈ s, D i v) t = ∑ i ∈ s, exponential_sum_integral_transform a r (D i) t := by
  unfold exponential_sum_integral_transform
  simp_rw [Finset.mul_sum]
  exact integral_finsetSum _ fun i _ => integrable_exp_lipschitz_product hr (hD i) ht

theorem sum_linearity_additive_combinatorics_sieve_3 {ι : Type*} (s : Finset ι) (a : ι → ℕ → ℝ) (X : ℝ) :
    weighted_log_sum_additive_combinatorics_sieve (fun p => ∑ i ∈ s, a i p) X = ∑ i ∈ s, weighted_log_sum_additive_combinatorics_sieve (a i) X := by
  unfold weighted_log_sum_additive_combinatorics_sieve
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul]

theorem sum_linearity_additive_combinatorics_sieve_4 {ι : Type*} (s : Finset ι) (a : ι → ℕ → ℝ)
    (α : ι → ℝ) (t : ℝ) :
    smoothed_log_integral (fun p => ∑ i ∈ s, a i p) (∑ i ∈ s, α i) t =
      ∑ i ∈ s, smoothed_log_integral (a i) (α i) t := by
  unfold smoothed_log_integral
  rw [← intervalIntegral.integral_finsetSum fun i _ =>
    (normalized_weighted_prime_sum_continuous (a i) (α i)).intervalIntegrable 0 t]
  refine intervalIntegral.integral_congr fun u _ => ?_
  simp only [sum_linearity_additive_combinatorics_sieve_3, Finset.sum_mul, Finset.sum_sub_distrib]

end additive_combinatorics_sieve
