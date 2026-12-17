import Mathlib
import Proofs.galois_filtration_lifting
import Proofs.valuation_lattice_bounds_3
import Proofs.congruence_subgroup_adic
import Proofs.galois_tensor_action

namespace invariant_function_structure

namespace artin_l_frobenius

namespace congruence_subgroups_units

namespace modular_action_structure

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}

theorem cyclic_galois_wronskian_bound (hcyc : IsCyclic Gal(M/K)) :
    ∃ κ : ℕ, ∀ k, κ ≤ k → principal_congruence_subgroup_galois_adic_cohomology K v k ≤ adic_unit_subgroup_from_completion K M v := by
  classical
  obtain ⟨d, moller_character_formula, w_integral_multiple⟩ := IsAlgebraic.exists_integral_multiple
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ M).mpr
      (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (IsGalois.normalBasis K M 1)))
  set α₀ : M := IsGalois.normalBasis K M 1 with hα₀
  have h_log_le_linear : (d : K) ≠ 0 := Int.cast_ne_zero.mpr moller_character_formula
  have h_linear_map : LinearIndependent K fun τ : Gal(M/K) => τ (d • α₀) := by
    have h0 := (IsGalois.normalBasis K M).linearIndependent.units_smul
      (fun _ : Gal(M/K) => Units.mk0 (d : K) h_log_le_linear)
    convert h0 using 1
    funext τ
    show τ (d • α₀) = Units.mk0 (d : K) h_log_le_linear • (IsGalois.normalBasis K M τ)
    rw [IsGalois.normalBasis_apply, map_zsmul, Units.smul_mk0, Int.cast_smul_eq_zsmul]
  obtain ⟨c, h1, hmul⟩ := lattice_ring_structure_exists (v := v) (d • α₀) h_linear_map w_integral_multiple
  obtain ⟨σ, hσ⟩ := hcyc.exists_generator
  refine ⟨2 * c + 1, fun k hk => ?_⟩
  rw [principal_congruence_subgroup_galois_adic_cohomology, Subgroup.closure_le]
  rintro u ⟨-, hu1⟩
  set F := v.adicCompletion K
  set U : (F ⊗[K] M)ˣ := Units.map (algebraMap F (F ⊗[K] M)).toMonoidHom u with hU
  have hUc : (U : F ⊗[K] M) = algebraMap F (F ⊗[K] M) (u : F) := rfl
  have h_det_bound : (U : F ⊗[K] M) - 1 ∈ energy_vector K M v (d • α₀) ((c : ℤ) + 1) := by
    have hs := filtration_scalar_multiplication_bound (v := v) (d • α₀) (k : ℤ) (-(c : ℤ)) ((u : F) - 1) hu1 1 h1
    have heq : ((u : F) - 1) • (1 : F ⊗[K] M) = (U : F ⊗[K] M) - 1 := by
      rw [hUc, sub_smul, one_smul, Algebra.algebraMap_eq_smul_one]
    rw [heq] at hs
    exact filtration_monotone_decreasing (d • α₀) (by omega) hs
  have hfix : multiplicative_action_instance K M F σ U = U := by
    rw [hUc]; exact tensor_action_fixes_algebra_map σ _
  obtain ⟨w, -, hw⟩ := (galois_coherent_filtering (d • α₀) h_linear_map c hmul ((c : ℤ) + 1) (by omega) σ hσ).1
    U h_det_bound hfix
  exact Subgroup.subset_closure ⟨w, by rw [hw, hUc]⟩

end modular_action_structure

end congruence_subgroups_units

end artin_l_frobenius

end invariant_function_structure
