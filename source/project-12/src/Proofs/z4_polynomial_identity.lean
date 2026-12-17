import Proofs.quartic_eighth_power_expansion

noncomputable section
namespace bounded_height_framework.valuation_derivation_core
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [approximation_class_valuation_derivation_core K t]
local notation "A" => unit_ball_subring_valuation_derivation_core K t
local notation "T" => twentieth_root_of_J K t

variable {C : descent_data_structure_valuation_derivation_core_2 K t} {μ φ a δ : unit_ball_subring_valuation_derivation_core K t}
namespace solution_structure_valuation_derivation_core

theorem C_z_pow4_identity (N : solution_structure_valuation_derivation_core C μ φ a δ) : C.z ^ 4 - 1 =
    μ ^ 4 * (μ ^ 5 * φ ^ 16 * a + 3 * μ ^ 2 * φ ^ 8 * a ^ 2 + μ ^ 7 * φ ^ 16 * a ^ 3 + a ^ 4 : unit_ball_subring_valuation_derivation_core K t) := by
  rw [N.hz]
  linear_combination (μ * a * (2 + μ ^ 4 * φ ^ 8) + 3 * μ ^ 2 * a ^ 2 + μ ^ 3 * a ^ 3 * (2 + μ ^ 4 * φ ^ 8)) * N.two

theorem exists_r_remainder_identity (N : solution_structure_valuation_derivation_core C μ φ a δ) : ∃ r, C.x ^ 4 + 1 - T ^ 4 - C.z ^ 4 = μ ^ 4 * φ ^ 4 * (δ ^ 4 + φ ^ 4 * μ ^ 2 * r) := by
  obtain ⟨r, hr⟩ := quartic_difference_divisibility μ (φ ^ 8) a (φ * δ) T N.two
  rw [← N.hz, ← N.hx] at hr
  exact ⟨r, by linear_combination hr + μ ^ 2 * r * N.two⟩

theorem valuation_bound_estimate_discriminant_solution_decomposition (N : solution_structure_valuation_derivation_core C μ φ a δ) (k₀ : A) :
    cross_pair_norm (permuted_u_nonzero C.x C.z * C.p - k₀ * (T ^ 4 * (C.x ^ 5 * C.z) - C.x * C.z ^ 5) - (T ^ 7 * -(T * C.p) + C.p)) ≤
      max (cross_pair_norm (μ ^ 8 * φ ^ 4)) (cross_pair_norm (C.p - k₀ * C.x * C.z)) := by
  obtain ⟨r, he⟩ := N.exists_r_remainder_identity
  have hP := N.C_z_pow4_identity
  have e1 : permuted_u_nonzero C.x C.z * C.p - k₀ * (T ^ 4 * (C.x ^ 5 * C.z) - C.x * C.z ^ 5) - (T ^ 7 * -(T * C.p) + C.p) =
      μ ^ 8 * φ ^ 4 * ((δ ^ 4 + φ ^ 4 * μ ^ 2 * r) *
        (μ ^ 5 * φ ^ 16 * a + 3 * μ ^ 2 * φ ^ 8 * a ^ 2 + μ ^ 7 * φ ^ 16 * a ^ 3 + a ^ 4) * C.p) +
      (C.x ^ 4 * T ^ 4 - C.z ^ 4) * (C.p - k₀ * C.x * C.z) := by
    unfold permuted_u_nonzero
    linear_combination (C.z ^ 4 - 1) * C.p * he + μ ^ 4 * φ ^ 4 * (δ ^ 4 + φ ^ 4 * μ ^ 2 * r) * C.p * hP
  rw [e1]
  exact valuation_add_le_max_valuation_derivation_core_2 ((valuation_mul_le_left _ _).trans (le_max_left _ _)) ((valuation_mul_le_right_valuation_derivation_core _ _).trans (le_max_right _ _))
end solution_structure_valuation_derivation_core

end bounded_height_framework.valuation_derivation_core
