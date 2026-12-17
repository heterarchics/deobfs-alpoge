import Proofs.descent_frame_reduction

noncomputable section
namespace bounded_height_framework.valuation_derivation_core
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework

section
variable {B : Type} [CommRing B]
theorem quartic_expansion_identity_valuation_derivation_core (m u a d t : B) (h : 2 = m ^ 4 * u) : ∃ r, ((t + m * (a + d)) ^ 4 + 1 - t ^ 4 - (1 + m * a) ^ 4) *
    ((1 + m * a) ^ 4 - 1) + ((t + m * (a + d)) ^ 4 - t ^ 4) * t ^ 4 - ((1 + m * a) ^ 4 - 1) =
    m ^ 4 * (a * (1 + t) + d * (t + m * a)) ^ 4 + 2 * m ^ 2 * r :=
  ⟨-11*a^2 + m*(-26*a^3 + m*(-35*a^4 + m*(a*(a*(a*(a*(-26*a + 6*d) + 12*d^2) + 8*d^3) + 2*d^4) +
    m*(a^2*(a*(a*(a*(-11*a + 12*d) + 15*d^2) + 12*d^3) + 3*d^4) + m*(a^5*m*(a*(2*a*d + 3*d^2) + 2*d^3) +
    a^3*t*(a^2*(a*(2*a + 6*d) + 6*d^2) - 2*d^4) + a^3*(a*(a*(a*(-2*a + 8*d) + 12*d^2) + 6*d^3) +
    2*d^4)) + t*(a^3*(a*(a*(8*a + 24*d) + 18*d^2) + 2*d^3) + a^2*t*(a*(a^2*(3*a + 6*d) - 6*d^3) - 3*d^4))) +
    t*(a^2*(a*(a*(12*a + 30*d) + 30*d^2) + 12*d^3) + t*(a^2*(a^2*(12*a + 18*d) - 6*d^3) + a*t*(a*(a*(2*a^2 - 6*d^2) - 6*d^3) - 2*d^4)))) +
    t*(a*(a*(a*(6*a + 22*d) + 24*d^2) + 8*d^3) + t*(a^2*(a*(15*a + 30*d) + 15*d^2) + a*t*(a*(a*(6*a +
    2*d) - 6*d^2) - 2*d^3)))) + t^2*(a*(a*(12*a + 24*d) + 12*d^2) + t*(a^2*(12*a + 12*d) + t^2*(a*(a*(2*a +
    6*d) + 6*d^2) + 2*d^3)))) + t^3*(a*(8*a + 8*d) + t^3*(a*(3*a + 6*d) + 3*d^2)) +
    m ^ 3 * u * (a*t^7 - a + d*t^7), by linear_combination 2 * m * (a*t^7 - a + d*t^7) * h⟩
theorem quartic_difference_divisibility (m u a d t : B) (h : 2 = m ^ 4 * u) : ∃ r, (t + m * (a + d)) ^ 4 + 1 - t ^ 4 - (1 + m * a) ^ 4 =
    m ^ 4 * d ^ 4 + 2 * m ^ 2 * r :=
  ⟨-3*a^2 + m*(-2*a^3 + a*m*(a*(2*a*d + 3*d^2) + 2*d^3) + t*(a*(a*(2*a + 6*d) + 6*d^2) + 2*d^3)) +
    t^2*(a*(3*a + 6*d) + 3*d^2) +
    m ^ 3 * u * (a*t^3 - a + d*t^3), by linear_combination 2 * m * (a*t^3 - a + d*t^3) * h⟩
theorem eighth_power_expansion (m u a : B) (h : 2 = m ^ 4 * u) : ∃ r, (1 + m * a) ^ 8 - 1 = m ^ 8 * (a ^ 8 + u * a ^ 4 + u ^ 2 * m ^ 2 * r) :=
  ⟨7*a^2 + m*(14*a^3 + m*(17*a^4 + m*(14*a^5 + m*(2*a^7*m + 7*a^6)))) + m ^ 3 * u * a, by
    linear_combination (4 * m * a + m ^ 4 * a ^ 4 + (2 + m ^ 4 * u) * m ^ 2 *
      (7*a^2 + m*(14*a^3 + m*(17*a^4 + m*(14*a^5 + m*(2*a^7*m + 7*a^6)))) + m ^ 3 * u * a)) * h⟩
theorem binomial_eighth_power_mod_two (x y : B) : ∃ r, (x + y) ^ 8 = x ^ 8 + y ^ 8 + 2 * y * r := ⟨4*x^7 + 14*x^6*y + 28*x^5*y^2 + 35*x^4*y^3 + 28*x^3*y^4 + 14*x^2*y^5 + 4*x*y^6, by ring⟩
theorem binomial_eighth_power_mod_four (x y : B) : ∃ r, (x + y) ^ 8 = x ^ 8 + y ^ 8 + 2 * x ^ 4 * y ^ 4 + 4 * r := ⟨2*x^7*y + 7*x^6*y^2 + 14*x^5*y^3 + 17*x^4*y^4 + 14*x^3*y^5 + 7*x^2*y^6 + 2*x*y^7, by ring⟩
end

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [approximation_class_valuation_derivation_core K t]
local notation "A" => unit_ball_subring_valuation_derivation_core K t
local notation "T" => twentieth_root_of_J K t

structure solution_structure_valuation_derivation_core (C : descent_data_structure_valuation_derivation_core_2 K t) (μ φ a δ : A) : Prop where
  h_homogeneous_dynamics : element_in_image_of_embedding μ
  homogeneous_dynamical_system : element_in_image_of_embedding φ
  ga : mem_gauss_valuation_set 1 a
  exists_renaming_subgroup_2 : mem_gauss_valuation_set 1 δ
  hz : C.z = 1 + μ * a
  hx : C.x = T + μ * (a + φ * δ)
  two : 2 = μ ^ 4 * φ ^ 8

variable {C : descent_data_structure_valuation_derivation_core_2 K t} {μ φ a δ : unit_ball_subring_valuation_derivation_core K t}
theorem descent_data_structure_valuation_derivation_core_2.eighth_power_of_d_divisibility (C : descent_data_structure_valuation_derivation_core_2 K t) {u d : A} (h : 2 = μ ^ 4 * u) (hz : C.z = 1 + μ * a) (hx : C.x = T + μ * (a + d)) :
    ∃ r, d ^ 8 = u * (u * μ ^ 2 * r - (a * (1 + T) + d * (T + μ * a)) ^ 4) := by
  obtain ⟨r, hr⟩ := quartic_expansion_identity_valuation_derivation_core μ u a d T h
  obtain ⟨r', hr'⟩ := quartic_difference_divisibility μ u a d T h
  rw [← hz, ← hx] at hr hr'
  have m0 : μ ≠ 0 := by rintro rfl; exact C.two_nonzero (by simpa using h)
  refine ⟨-r - μ ^ 4 * d ^ 4 * r' - μ ^ 2 * r' ^ 2, mul_left_cancel₀ (pow_ne_zero 8 m0) ?_⟩
  generalize a * (1 + T) + d * (T + μ * a) = q at hr ⊢
  linear_combination C.eq - 2 * hr - (C.x ^ 4 + 1 - T ^ 4 - C.z ^ 4 + μ ^ 4 * d ^ 4 + 2 * μ ^ 2 * r') * hr' -
    (μ ^ 4 * q ^ 4 + (2 + μ ^ 4 * u) * μ ^ 2 * (r + μ ^ 4 * d ^ 4 * r' + μ ^ 2 * r' ^ 2)) * h
theorem descent_data_structure_valuation_derivation_core_2.index_shift_fn [IsAlgClosed K] (C : descent_data_structure_valuation_derivation_core_2 K t) (h_homogeneous_dynamics : element_in_image_of_embedding μ) (h : cross_pair_norm (2 : A) ≤ cross_pair_norm (μ ^ 4)) (hz : cross_pair_norm (C.z - 1) ≤ cross_pair_norm μ)
    (hx : cross_pair_norm (C.x - T) ≤ cross_pair_norm μ) : ∃ φ a δ, solution_structure_valuation_derivation_core C μ φ a δ := by
  have nested_aeval_evaluation_map := C.nested_aeval_evaluation_map
  have degree_shifted_map := C.degree_shifted_map
  obtain ⟨u, hu, curry_pair, -⟩ := (h_homogeneous_dynamics.pow 4).factor_unit_valuation_le h
  obtain ⟨φ, homogeneous_dynamical_system, rfl⟩ := (curry_pair (element_in_image_of_embedding.unit_of_nat 2)).H_sq_root (n := 8) (by norm_num)
  obtain ⟨a, ha, -, ga⟩ := h_homogeneous_dynamics.factor_unit_valuation_le hz
  obtain ⟨d, hd, -, kernel_induced_distance⟩ := h_homogeneous_dynamics.factor_unit_valuation_le (valuation_sub_le_max_valuation_derivation_core hx hz)
  have e1 : C.z = 1 + μ * a := by linear_combination ha
  have e2 : C.x = T + μ * (a + d) := by linear_combination ha + hd
  obtain ⟨r, hr⟩ := C.eighth_power_of_d_divisibility hu e1 e2
  obtain ⟨δ, rfl, -, exists_renaming_subgroup_2⟩ := homogeneous_dynamical_system.factor_unit_valuation_le (g := d) (le_of_pow_le_pow_left₀ (n := 8) (by norm_num) (norm_nonneg_valuation_derivation_core _) (by
    rw [← norm_pow_valuation_derivation_core, ← norm_pow_valuation_derivation_core, hr]; exact valuation_mul_le_left _ _))
  exact ⟨φ, a, δ, h_homogeneous_dynamics, homogeneous_dynamical_system, ga 1 (by gg), exists_renaming_subgroup_2 1 (kernel_induced_distance 1 (by gg)), e1, e2, hu⟩
namespace solution_structure_valuation_derivation_core
variable (N : solution_structure_valuation_derivation_core C μ φ a δ)
include N
theorem mu_is_nonzero : μ ≠ 0 := by rintro rfl; exact C.two_nonzero (by simpa using N.two)
theorem phi_is_nonzero : φ ≠ 0 := by rintro rfl; exact C.two_nonzero (by simpa using N.two)
theorem product_upper_set : ∃ r, (δ ^ 2 - (a * (1 + T) + φ * δ * (T + μ * a))) ^ 4 = φ ^ 8 * μ ^ 2 * r := by
  obtain ⟨r, hr⟩ := C.eighth_power_of_d_divisibility N.two N.hz N.hx
  generalize a * (1 + T) + φ * δ * (T + μ * a) = q at hr ⊢
  rw [mul_pow] at hr
  have := mul_left_cancel₀ (pow_ne_zero 8 N.phi_is_nonzero) hr
  exact ⟨r + μ ^ 2 * (-2 * δ ^ 6 * q + 3 * δ ^ 4 * q ^ 2 - 2 * δ ^ 2 * q ^ 3), by
    linear_combination this + (-2 * δ ^ 6 * q + 3 * δ ^ 4 * q ^ 2 - 2 * δ ^ 2 * q ^ 3) * N.two⟩
theorem up (n : ℕ) {f g : A} (h : cross_pair_norm f < cross_pair_norm g) : cross_pair_norm (μ ^ n * f) < cross_pair_norm (μ ^ n * g) := by
  rw [(N.h_homogeneous_dynamics.pow n).valuation_mul_nonneg, (N.h_homogeneous_dynamics.pow n).valuation_mul_nonneg]
  exact mul_lt_mul_of_pos_left h (norm_pos_of_ne_zero_valuation_derivation_core (pow_ne_zero n N.mu_is_nonzero))
theorem existence_of_solution_decomposition (L : List (ℕ × A)) {π s y₀ y₁ : A} (hL : L.Forall fun q => mem_gauss_valuation_set q.1 q.2) (dynamical_system : element_in_image_of_embedding π)
    (h1 : cross_pair_norm (φ ^ 8 * μ ^ 2) < cross_pair_norm π) (g₀ : mem_gauss_valuation_set 3 y₀) (g₁ : mem_gauss_valuation_set 3 y₁)
    (h : cross_pair_norm ((a * (1 + T) + φ * δ * (T + μ * a)) ^ 4 * C.p - π * s - T ^ 7 * y₀ - y₁) < cross_pair_norm π) :
    ∃ R : data_struct K t, R.compatibility_condition_extension_data_boundedness L ∧ ∃ y y', R.valuation_structure_valuation_core_properties 3 y ∧ R.valuation_structure_valuation_core_properties 3 y' ∧ ∀ v, R.ρ v s = R.T v ^ 7 * y v + y' v := by
  have h_homogeneous_dynamics := N.h_homogeneous_dynamics
  obtain ⟨r, hr⟩ := quartic_expansion_identity_valuation_derivation_core μ _ a (φ * δ) T N.two
  rw [← N.hz, ← N.hx] at hr
  have e : 2 * μ ^ 2 = μ ^ 4 * (φ ^ 8 * μ ^ 2) := by linear_combination μ ^ 2 * N.two
  refine C.shift_join L μ (μ ^ 4 * π) s (μ ^ 4 * y₀) (μ ^ 4 * y₁) hL (by cn) ((congrArg cross_pair_norm N.two).le.trans (valuation_mul_le_left _ _))
    (by rw [N.hz, add_sub_cancel_left]; exact valuation_mul_le_left _ _) (by rw [N.hx, add_sub_cancel_left]; exact valuation_mul_le_left _ _)
    ((congrArg cross_pair_norm e).trans_lt (N.up 4 h1)) (by gg) (by gg) ?_
  exact (congrArg cross_pair_norm (by rw [permuted_u_nonzero, hr, e]; ring)).trans_lt (N.up 4 (valuation_add_lt_max h ((valuation_mul_le_left _ (r * C.p)).trans_lt h1)))
theorem valuation_power_monotone {π s y y' : A} (dynamical_system : element_in_image_of_embedding π) (h1 : cross_pair_norm (φ ^ 16 * μ ^ 2) < cross_pair_norm π) (hy : mem_gauss_valuation_set 3 y) (hy' : mem_gauss_valuation_set 3 y')
    (h : cross_pair_norm ((a ^ 8 + φ ^ 8 * a ^ 4) * C.p - π * s - T ^ 7 * y - y') < cross_pair_norm π) :
    ∃ u u', mem_gauss_valuation_set 3 u ∧ mem_gauss_valuation_set 3 u' ∧ ∀ (R : data_struct K t) v, R.ρ v s = R.T v ^ 7 * R.ρ v u + R.ρ v u' := by
  have h_homogeneous_dynamics := N.h_homogeneous_dynamics
  obtain ⟨r, hr⟩ := eighth_power_expansion μ _ a N.two
  rw [← N.hz] at hr
  refine C.valuation_power_monotone (π := μ ^ 8 * π) (y := μ ^ 8 * y) (y' := μ ^ 8 * y') (by cn) (by gg) (by gg) ?_
  exact (congrArg cross_pair_norm (by rw [hr]; ring)).trans_lt (N.up 8 (valuation_add_lt_max h ((valuation_mul_le_left _ (r * C.p)).trans_lt h1)))
end solution_structure_valuation_derivation_core

end bounded_height_framework.valuation_derivation_core
