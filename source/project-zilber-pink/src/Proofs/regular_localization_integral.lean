module

public import Proofs.associated_prime_height_one

@[expose] public section

namespace bounded_height_framework.gaussian_theta_transformations.integral_closure_weighted_homogeneous

private lemma smul_regular_implies_nonzero_divisor {A : Type} [CommRing A] {x : A}
    (hx : IsSMulRegular A x) : x ∈ nonZeroDivisors A :=
  mem_nonZeroDivisors_iff_right.mpr fun y hy ↦
    hx.right_eq_zero_of_smul (by rw [smul_eq_mul, mul_comm, hy])

theorem away_localization_coprime_lift_integral_closure_weighted_homogeneous_3 : away_localization_coprime_lift_integral_closure_weighted_homogeneous_2 := by
  intro A _ a b ha hb hdvd z ⟨u, m, hu⟩ ⟨v, n, boolean_component_weight⟩
  have hinj : Function.Injective (algebraMap A (Localization.Away (a * b))) :=
    IsLocalization.injective _
      (Submonoid.powers_le.mpr (smul_regular_implies_nonzero_divisor (ha.mul hb)))
  obtain ⟨t, rfl, -⟩ := hdvd m n u v <| hinj <| by
    rw [map_mul, map_mul, ← hu, ← boolean_component_weight]
    ring
  have hunit : IsUnit (algebraMap A (Localization.Away (a * b)) (a ^ m)) :=
    map_pow (algebraMap A (Localization.Away (a * b))) a m ▸
      (IsLocalization.Away.isUnit_of_dvd (a * b) (dvd_mul_right a b)).pow m
  refine ⟨t, hunit.mul_left_inj.mp ?_⟩
  rw [hu, map_mul]
  exact mul_comm _ _

end bounded_height_framework.gaussian_theta_transformations.integral_closure_weighted_homogeneous
