module
public import Proofs.restricted_eisenstein_series

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open valuation_height_bounds_4 diophantine_approximation_height_bounds Real UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace gamma_p_periodicity

private theorem gamma_p_is_strict_period (p : ℕ) :
    (p : ℝ) ∈ (Gamma p : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [strictPeriods_Gamma]
  exact AddSubgroup.mem_zmultiples _

theorem qexpansion_coeff_equals_eisstein (hE : restricted_eisenstein_qparam_identity) {p k : ℕ} [Fact p.Prime] (hk : 3 ≤ k)
    (a : Fin 2 → ZMod p) (g : ModularForm (Gamma p) k)
    (hg : ∀ τ, (2 * π * Complex.I) ^ k * g τ = ∑' v : Fin 2 → ℤ,
      if (fun i => (v i : ZMod p)) = a then EisensteinSeries.eisSummand k v τ else 0) (m : ℕ) :
    (qExpansion p g).coeff m = eis_cocoefficient p k a m := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have kernel_nonzero : (2 * π * Complex.I) ^ k ≠ 0 := pow_ne_zero _ (by simp [Real.pi_ne_zero, Complex.I_ne_zero])
  refine (ModularFormClass.qExpansion_coeff_unique hp (gamma_p_is_strict_period p) (fun τ => ?_) m).symm
  have hτ : g τ = ((2 * π * Complex.I) ^ k)⁻¹ * ∑' v : Fin 2 → ℤ,
      if (fun i => (v i : ZMod p)) = a then EisensteinSeries.eisSummand k v τ else 0 := by
    rw [← hg τ, inv_mul_cancel_left₀ kernel_nonzero]
  rw [hτ]
  simpa only [smul_eq_mul] using hE p k a τ hk

end gamma_p_periodicity

theorem restricted_eisenstein_main_chain_instance : gamma_p_periodicity := by
  intro hF hE hG p k _ hk
  choose g hg using hF p k hk
  refine ⟨g, hg, fun σ t ht a m => ?_⟩
  rw [gamma_p_periodicity.qexpansion_coeff_equals_eisstein hE hk a (g a) (hg a) m,
    gamma_p_periodicity.qexpansion_coeff_equals_eisstein hE hk _ (g _) (hg _) m]
  exact hG p k σ t ht a m

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
