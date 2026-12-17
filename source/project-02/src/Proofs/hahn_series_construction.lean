import Proofs.laurent_pole_approximation
import Proofs.ring_element_decomposition

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3
open integral_covering_and_lifting discriminant_fiber_algebra
open main_multivariable_approximation (lifting_data_valuation_ring_axioms)

variable {P R : Type} [CommRing R] {g : ℕ} {ρ : P → R →+* ℂ} {C : step_function_structure_matrix_step_filtration_foundations R g}

theorem hahn_series_global_membership (cl : conjecture_bundle_reduced_basis_valuation) (hρ : ∀ r, (∀ p, ρ p r = 0) → r = 0) (hC : C.good_hypotheses) {y : R⸨X⸩}
    (hy : ∀ p, y.map (ρ p) ∈ (C.map (ρ p)).ring) : y ∈ C.ring := by
  obtain ⟨m, hm⟩ := valuation_exists_nat y
  have h : y = ∑ j ∈ Finset.range (m + 1), y.coeff (-(j : ℤ)) • C.f j := by
    ext n
    refine sub_eq_zero.1 (hρ _ fun p => ?_)
    have h := (cl g ℂ _ ((cl g R C hC).2.2.2.2 ℂ (ρ p)).1).2.1 _ (hy p) m (hm.map (ρ p))
    have h' : map_data (ρ p) y = map_data (ρ p) (∑ j ∈ Finset.range (m + 1), y.coeff (-(j : ℤ)) • C.f j) := by
      simp only [map_sum, hahn_series_map_ring_hom_smul]
      exact h
    rw [map_sub, sub_eq_zero]
    exact congrArg (HahnSeries.coeff · n) h'
  rw [h]
  exact C.ring.sum_mem fun j _ => scalar_closure_of_R _ (config_element_in_ring C j)

theorem hahn_series_coordinate_realization (C : step_function_structure_matrix_step_filtration_foundations R g) (i : Fin g) : ∃ η : R⸨X⸩, ∀ ρ : R →+* ℂ, map_data ρ η = inv_sq (C.map ρ) i := by
  refine ⟨HahnSeries.ofPowerSeries ℤ R (PowerSeries.mk fun n => (if n + 1 = Nat.nth (· ∈ C.cardinality_delta_norm_bounds) i then 1 else 0) -
    (C.f (n + 1)).coeff (-(Nat.nth (· ∈ C.cardinality_delta_norm_bounds) i : ℕ))), fun ρ => ?_⟩
  ext n
  simp only [hahn_series_map_ring_hom_apply_hahn_series_integralize, HahnSeries.map_coeff, inv_sq, PowerSeries.coeff_coe, apply_ite ρ, map_zero, map_one,
    PowerSeries.coeff_mk, map_sub]
  rfl

theorem hahn_series_single_map (ρ : R →+* ℂ) (n : ℤ) (c : R) : map_data ρ (HahnSeries.single n c) = HahnSeries.single n (ρ c) := by
  ext m
  rcases eq_or_ne m n with rfl | h
  · simp [hahn_series_map_ring_hom_apply_hahn_series_integralize]
  · simp [hahn_series_map_ring_hom_apply_hahn_series_integralize, h]

theorem hahn_series_coefficient_descent (cl : conjecture_bundle_reduced_basis_valuation) (hρ : ∀ r, (∀ p, ρ p r = 0) → r = 0) (hC : C.good_hypotheses) {k : ℕ}
    (hk : IsUnit (k : R)) (D : R[X]) (i : Fin g) (φ a : ∀ p, (C.map (ρ p)).ring)
    (hφ : ∀ p, (φ p).1 = HahnSeries.single (-(k : ℤ)) 1)
    (ha : ∀ p, multiplicative_homomorphism_structure (φ p) (a p) (D.map (ρ p)) (inv_sq (C.map (ρ p)) i)) :
    ∃ a₀ ∈ C.ring, ∀ p, (a p).1 = a₀.map (ρ p) := by
  obtain ⟨η, hη⟩ := hahn_series_coordinate_realization C i
  obtain ⟨c, hc⟩ := hk.exists_right_inv
  have h : ∀ p, (a p).1 = map_data (ρ p)
      (aeval (HahnSeries.single (-(k : ℤ)) 1 : R⸨X⸩) D * η * HahnSeries.single (k + 1 : ℤ) (-c)) := fun p => by
    have hc' : (k : ℂ) * ρ p c = 1 := by rw [← map_natCast (ρ p), ← map_mul, hc, map_one]
    have hd : shift_deriv (φ p).1 * HahnSeries.single (k + 1 : ℤ) (ρ p (-c)) = 1 := by
      rw [hφ, shift_deriv, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_single, HahnSeries.single_mul_single]
      simp [hc']
    rw [map_mul, map_mul, hahn_series_map_ring_hom_aeval, hahn_series_single_map, hahn_series_single_map, map_one, hη, ← hφ p, ← aeval_coe_eq, ← (ha p).2,
      mul_assoc, hd, mul_one]
  exact ⟨_, hahn_series_global_membership cl hρ hC fun p => (h p).subst (a p).2, h⟩

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3
