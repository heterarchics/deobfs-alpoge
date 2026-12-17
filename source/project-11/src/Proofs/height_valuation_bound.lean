import Proofs.root_height_bound_3
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

section

namespace multivariate_polynomial_homogeneous.root_height_bounds.measure_minkowski_constructions

open Height

variable {K : Type*} [Field K]

theorem prod_pick_value {n : ℕ} (y : Fin n → K) (i : Fin n) :
    ∏ a, (![y a, 1] : Fin 2 → K) (if a = i then 0 else 1) = y i := by
  rw [Finset.prod_eq_single i (fun a _ ha => by simp [ha]) (by simp)]
  simp

theorem log_height_le_sum_log_height_one_height_bounds_valuations [AdmissibleAbsValues K] {n : ℕ} (y : Fin n → K) :
    logHeight y ≤ ∑ i, logHeight₁ (y i) := by
  have hx : ∀ a : Fin n, (![y a, 1] : Fin 2 → K) ≠ 0 := fun a h => by
    simpa using congrFun h 1
  have hy : y = (fun I : Fin n → Fin 2 => ∏ a, (![y a, 1] : Fin 2 → K) (I a)) ∘
      fun i a => if a = i then 0 else 1 := by
    funext i
    exact (prod_pick_value y i).symm
  calc logHeight y
      = logHeight ((fun I : Fin n → Fin 2 => ∏ a, (![y a, 1] : Fin 2 → K) (I a)) ∘
          fun i a => if a = i then 0 else 1) := by rw [← hy]
    _ ≤ logHeight (fun I : Fin n → Fin 2 => ∏ a, (![y a, 1] : Fin 2 → K) (I a)) :=
        logHeight_comp_le _ _
    _ = ∑ a, logHeight (![y a, 1] : Fin 2 → K) := logHeight_fun_prod_eq hx
    _ = ∑ i, logHeight₁ (y i) := by simp [logHeight₁_eq_logHeight]

theorem height_sum_bound_instance : height_sum_bound_height_bounds_valuations := fun _ _ _ _ y _ => log_height_le_sum_log_height_one_height_bounds_valuations y

end multivariate_polynomial_homogeneous.root_height_bounds.measure_minkowski_constructions
