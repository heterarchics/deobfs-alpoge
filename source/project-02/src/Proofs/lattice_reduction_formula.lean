import Proofs.constrained_solution_lattice
import Proofs.valuation_scaling_properties
import Proofs.valuation_lattice_reduction_2

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_dimension_formula

open Module lattice_reduction_core
open scoped Classical NNReal

theorem main_theorem_lattice_reduction_dimension_formula : galois_equivariance_from_lattice_axioms := by
  intro cl Ω F _ _ _ _ X j hx
  have hD : ∀ f, X.D (j.σ f) = j.σ (X.D f) := fun f => by
    let δ : Derivation Ω F F := Derivation.mk'
      { toFun := fun f => j.σ.symm (X.D (j.σ f))
        map_add' := by simp
        map_smul' := fun a f => j.σ.injective (by simp [Algebra.smul_def, j.comm]) } (by simp)
    have := congrArg (fun D : Derivation Ω F F => D f) (cl.derivation_scaling_value Ω F X.D δ _ X.hD)
    exact j.σ.symm_apply_eq.1 (by simpa [δ, hx, X.hD] using this)
  refine ⟨hD, fun n q hq => (frame_R_characterization cl).2 fun P => ?_, fun n b b' hb q => congrArg sSup (Set.ext fun s => ⟨?_, ?_⟩)⟩
  · obtain ⟨P, rfl⟩ := (valuation_subring_data_reduced_basis_valuation.valuation_map_bijective_reduced_basis_valuation j).2 P
    have o := fun f => (cl.frame_place_compat Ω F F j P f).1
    have derivation_pair_in_closure := P.valuation_uniformizer_val cl.h_val_surjective
    rw [cl.frame_k_formula Ω F X _ _ ((o _).trans derivation_pair_in_closure), hD, o, ← cl.frame_k_formula Ω F X _ _ derivation_pair_in_closure]
    exact ((frame_R_characterization cl).1 hq P).imp (fun h => by rw [h, map_zero]) fun h => by rwa [o]
  · rintro ⟨w, z, hw, rfl⟩
    refine ⟨w.comap j.σ.symm.toRingHom, j.σ z, fun c => ?_, by simp [hD]⟩
    obtain ⟨c, rfl⟩ := j.τ.surjective c
    simpa [← j.comm, hb] using hw c
  · rintro ⟨w, z, hw, rfl⟩
    obtain ⟨z, rfl⟩ := j.σ.surjective z
    refine ⟨w.comap j.σ.toRingHom, z, fun c => ?_, by simp [hD]⟩
    simpa [j.comm, hb, Valuation.comap_apply] using hw (j.τ c)

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_dimension_formula
