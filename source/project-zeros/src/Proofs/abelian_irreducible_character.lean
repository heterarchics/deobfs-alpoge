module

public import Proofs.induced_char_irreducible_rep
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

namespace spectral_character_approximation

open scoped Classical

open Module

namespace irreducible_scalar_actions

theorem commuting_irreducible_scalar {H W : Type*} [Group H] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (τ : Representation ℂ H W) (hirr : is_irreducible_representation τ)
    (hc : ∀ a b : H, a * b = b * a) (a : H) : ∃ c : ℂ, ∀ v : W, τ a v = c • v := by
  have := hirr.1
  obtain ⟨c, h_s_c_ne_zero⟩ := Module.End.exists_eigenvalue (τ a)
  refine ⟨c, fun v => ?_⟩
  have hinv : ∀ h : H, ∀ u ∈ Module.End.eigenspace (τ a) c,
      τ h u ∈ Module.End.eigenspace (τ a) c := by
    intro h u hu
    rw [Module.End.mem_eigenspace_iff] at hu ⊢
    have hcomm : τ a (τ h u) = τ h (τ a u) := by
      rw [← Module.End.mul_apply, ← map_mul, hc a h, map_mul, Module.End.mul_apply]
    rw [hcomm, hu, map_smul]
  rcases hirr.2 _ hinv with h | h
  · exact absurd h (Module.End.hasEigenvalue_iff.1 h_s_c_ne_zero)
  · have boolean_component_weight : v ∈ Module.End.eigenspace (τ a) c := by
      rw [h]
      exact Submodule.mem_top
    exact Module.End.mem_eigenspace_iff.1 boolean_component_weight

theorem scalar_irreducible_dim_one {H W : Type*} [Group H] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (τ : Representation ℂ H W) (hirr : is_irreducible_representation τ)
    (ball_nonzero : ∀ a : H, ∃ c : ℂ, ∀ v : W, τ a v = c • v) : finrank ℂ W = 1 := by
  have := hirr.1
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  have hinv : ∀ h : H, ∀ u ∈ ℂ ∙ w, τ h u ∈ ℂ ∙ w := by
    intro h u hu
    obtain ⟨c, hc⟩ := ball_nonzero h
    rw [hc]
    exact Submodule.smul_mem _ _ hu
  rcases hirr.2 _ hinv with h | h
  · have hmem : w ∈ ℂ ∙ w := Submodule.mem_span_singleton_self w
    rw [h, Submodule.mem_bot] at hmem
    exact absurd hmem hw
  · have house_one_le_one_house_function_and_theta_polynomials := finrank_span_singleton (K := ℂ) hw
    rw [h] at house_one_le_one_house_function_and_theta_polynomials
    simpa using house_one_le_one_house_function_and_theta_polynomials

end irreducible_scalar_actions

theorem abelian_irreducible_character_homomorphism {H : Type} [Group H] [Fintype H] {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (τ : Representation ℂ H W) (hirr : is_irreducible_representation τ) (hc : ∀ a b : H, a * b = b * a) :
    ∃ ψ : H →* ℂˣ, ∀ h : H, τ.character h = ψ h := by
  choose c h_s_c_ne_zero using irreducible_scalar_actions.commuting_irreducible_scalar τ hirr hc
  have := hirr.1
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  have hmul : ∀ a b : H, c (a * b) = c a * c b := by
    intro a b
    have h1 : τ (a * b) w = (c a * c b) • w := by
      rw [map_mul, Module.End.mul_apply, h_s_c_ne_zero b, map_smul, h_s_c_ne_zero a, smul_smul, mul_comm (c b)]
    rw [h_s_c_ne_zero] at h1
    exact smul_left_injective ℂ hw h1
  have house_one_le_one_house_function_and_theta_polynomials : c 1 = 1 := by
    have h1 := h_s_c_ne_zero 1 w
    rw [map_one, Module.End.one_apply] at h1
    exact smul_left_injective ℂ hw (h1.symm.trans (one_smul ℂ w).symm)
  let φ : H →* ℂ := { toFun := c, map_one' := house_one_le_one_house_function_and_theta_polynomials, map_mul' := hmul }
  refine ⟨φ.toHomUnits, fun h => ?_⟩
  rw [MonoidHom.coe_toHomUnits]
  have hτ : τ h = c h • LinearMap.id := LinearMap.ext fun v => by
    rw [h_s_c_ne_zero h v, LinearMap.smul_apply, LinearMap.id_apply]
  show LinearMap.trace ℂ W (τ h) = c h
  rw [hτ, map_smul, LinearMap.trace_id,
    irreducible_scalar_actions.scalar_irreducible_dim_one τ hirr fun a => ⟨c a, h_s_c_ne_zero a⟩, Nat.cast_one, smul_eq_mul, mul_one]

end spectral_character_approximation
