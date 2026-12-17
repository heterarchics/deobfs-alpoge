module
public import Proofs.cubic_fourier_moments
import Mathlib.Algebra.Order.Chebyshev

public section

noncomputable section
namespace bounded_height_framework.divisor_bound_lattice_geometry.cubic_moment_bounds
open UnitAddTorus MeasureTheory

private lemma trig_sum_continuous (I : Finset ℤ) (a : ℤ → ℂ) : Continuous (fourier_sum_cubic I a) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (mFourier _).continuous

private lemma trig_polynomial_norm_pow8_integrable (I : Finset ℤ) (a : ℤ → ℂ) :
    Integrable fun t => ‖fourier_sum_cubic I a t‖ ^ 8 :=
  ((trig_sum_continuous I a).norm.pow 8).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma trig_polynomial_partition_sum {J : ℕ} {I : Finset ℤ} {P : Fin J → Finset ℤ} (a : ℤ → ℂ)
    (hdisj : ∀ j k, j ≠ k → Disjoint (P j) (P k)) (hsub : ∀ j, P j ⊆ I) (hcov : ∀ n ∈ I, ∃ j, n ∈ P j)
    (t : UnitAddTorus (Fin 2)) : fourier_sum_cubic I a t = ∑ j, fourier_sum_cubic (P j) a t := by
  classical
  have hI : I = Finset.univ.biUnion P := by
    ext n
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨hcov n, fun ⟨j, hj⟩ => hsub j hj⟩
  have hpd : (↑(Finset.univ : Finset (Fin J)) : Set (Fin J)).PairwiseDisjoint P :=
    fun j _ k _ hjk => hdisj j k hjk
  rw [hI]
  exact Finset.sum_biUnion hpd

private lemma power_mean_inequality_8 {J : ℕ} (z : Fin J → ℂ) :
    ‖∑ j, z j‖ ^ 8 ≤ (J : ℝ) ^ 7 * ∑ j, ‖z j‖ ^ 8 := by
  calc ‖∑ j, z j‖ ^ 8 ≤ (∑ j, ‖z j‖) ^ 8 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 8
    _ ≤ (J : ℝ) ^ 7 * ∑ j, ‖z j‖ ^ 8 := by
      simpa using pow_sum_le_card_mul_sum_pow (s := Finset.univ) (f := fun j => ‖z j‖)
        (fun j _ => norm_nonneg _) 7

theorem partition_eighth_power_integral_bound : partition_integral_eighth_power_bound := by
  intro J I P a hdisj hsub hcov
  calc ∫ t, ‖fourier_sum_cubic I a t‖ ^ 8 ≤ ∫ t, (J : ℝ) ^ 7 * ∑ j, ‖fourier_sum_cubic (P j) a t‖ ^ 8 := by
        refine integral_mono (trig_polynomial_norm_pow8_integrable I a) ?_ fun t => ?_
        · exact (integrable_finsetSum _ fun j _ => trig_polynomial_norm_pow8_integrable (P j) a).const_mul _
        · rw [trig_polynomial_partition_sum a hdisj hsub hcov t]
          exact power_mean_inequality_8 _
    _ = (J : ℝ) ^ 7 * ∑ j, ∫ t, ‖fourier_sum_cubic (P j) a t‖ ^ 8 := by
        rw [integral_const_mul, integral_finsetSum _ fun j _ => trig_polynomial_norm_pow8_integrable (P j) a]

end bounded_height_framework.divisor_bound_lattice_geometry.cubic_moment_bounds
