module
public import Proofs.fourier_sphere_moment_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.divisor_bound_lattice_geometry.hensel_lift_transcendence
open bounded_height_framework.divisor_bound_lattice_geometry bounded_height_framework.divisor_bound_lattice_geometry.gowers_sphere_energy_bounds

namespace kernel_nonnegativity

private def unit_vector_fin4 : Fin 4 → ℤ := Pi.single 0 1

private def indicator_at_unit_vector : (Fin 4 → ℤ) → ℂ := fun x => if x = unit_vector_fin4 then 1 else 0

private lemma unit_vector_in_sphere : unit_vector_fin4 ∈ sphere_integer_points 4 1 := by
  simp [sphere_integer_points, squared_norm, unit_vector_fin4, dotProduct, Fin.sum_univ_four, Fintype.mem_piFinset, Fin.forall_fin_succ,
    Pi.single_apply]

private lemma l2_mass_indicator_at_unit_vector_eq_one : l2_mass_on_sphere 4 1 indicator_at_unit_vector = 1 := by
  unfold l2_mass_on_sphere
  rw [Finset.sum_eq_single_of_mem unit_vector_fin4 unit_vector_in_sphere]
  · simp [indicator_at_unit_vector]
  · intro x _ hx
    simp [indicator_at_unit_vector, hx]

private lemma additive_energy_indicator_at_unit_vector_eq_one : additive_energy 4 1 indicator_at_unit_vector = 1 := by
  unfold additive_energy quadruple_sum_with_relation
  have h0 : ∀ x, x ≠ unit_vector_fin4 → ‖indicator_at_unit_vector x‖ = 0 := fun x hx => by simp [indicator_at_unit_vector, hx]
  rw [Finset.sum_eq_single_of_mem unit_vector_fin4 unit_vector_in_sphere (fun x _ hx => by simp [h0 x hx]),
    Finset.sum_eq_single_of_mem unit_vector_fin4 unit_vector_in_sphere (fun x _ hx => by simp [h0 x hx]),
    Finset.sum_eq_single_of_mem unit_vector_fin4 unit_vector_in_sphere (fun x _ hx => by simp [h0 x hx]),
    Finset.sum_eq_single_of_mem unit_vector_fin4 unit_vector_in_sphere (fun x _ hx => by simp [h0 x hx])]
  simp [indicator_at_unit_vector]

end kernel_nonnegativity

open kernel_nonnegativity in
theorem kernel_nonnegativity_main : kernel_nonnegativity := by
  intro K hK ε hε
  have h := hK ε hε 1 indicator_at_unit_vector le_rfl
  rw [additive_energy_indicator_at_unit_vector_eq_one, l2_mass_indicator_at_unit_vector_eq_one] at h
  norm_num at h
  linarith

end bounded_height_framework.divisor_bound_lattice_geometry.hensel_lift_transcendence
