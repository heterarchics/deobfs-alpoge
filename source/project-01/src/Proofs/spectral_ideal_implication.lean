import Proofs.irreducibility_framework
import Proofs.minkowski_lattice_bounds
set_option autoImplicit false

namespace ideal_saturation_main_theorems
open NumberField minkowski_lattice_bounds_2

theorem implies_to_ideal_saturation_main_theorems_3 : auxiliary_data_spectral_sl2_analytic → ideal_divisibility_and_approximation := by
  intro _ r
  refine ⟨4 ^ r + 4 + r * (4 * 2 ^ r) ^ r + r, fun K _ _ hr D norm_quotient_bound => ?_⟩
  generalize hc : 4 ^ r + 4 + r * (4 * 2 ^ r) ^ r + r = c
  have d := discr_abs_ge_one K
  have q : 0 < 4 ^ r := by positivity
  have h1 := up (a := 4 ^ r) (b := r) (c := c) d (by omega) (by omega)
  have h2 := mul_le_mul_of_nonneg_left (up (a := 4) (b := 1) (c := c) d (by omega) (by omega)) (Nat.cast_nonneg D)
  have h3 := mul_le_mul_of_nonneg_left (up (a := r * (4 * 2 ^ r) ^ r) (b := r) (c := c) d (by omega) (by omega)) (Nat.cast_nonneg D)
  push_cast at h1 h2 h3
  refine ⟨fun I hI => ?_, fun y => ?_⟩
  · obtain ⟨x, t, a, b, e, f, g⟩ := small K I norm_quotient_bound hI
    rw [hr, mul_pow] at e
    exact ⟨x, t, a, b, e.trans h1, ⟨x.isIntegral_coe, fun ι => (f ι).trans (by linarith)⟩, g⟩
  · obtain ⟨z, h⟩ := project_x K norm_quotient_bound y
    rw [hr, mul_pow] at h
    exact ⟨z, RingOfIntegers.isIntegral_coe _, fun ι => (h ι).trans (by linarith)⟩

end ideal_saturation_main_theorems
