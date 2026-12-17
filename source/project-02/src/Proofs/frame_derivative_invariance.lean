import Proofs.equivariant_submodule
import Proofs.frame_derivative_root

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.injective_nonzero_galois_stable.equivariant_submodule_frame_properties

open bounded_height_framework.reduced_basis_valuation

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F]

theorem frame_D_commutes_with_sigma (hO : derivation_scaling_by_unit_value) (X : Frame Ω F) (j : F ≃+* F) (σ : Ω ≃+* Ω)
    (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c)) (hx : j X.x = X.x) (f : F) :
    X.D (j f) = j (X.D f) := by
  have hs : ∀ c, j.symm (algebraMap Ω F c) = algebraMap Ω F (σ.symm c) := fun c => by
    rw [RingEquiv.symm_apply_eq, hj, RingEquiv.apply_symm_apply]
  let D' : Derivation Ω F F :=
    { toFun := fun f => j (X.D (j.symm f))
      map_add' := fun a b => by simp only [map_add]
      map_smul' := fun c a => by
        change j (X.D (j.symm (c • a))) = c • j (X.D (j.symm a))
        rw [Algebra.smul_def, map_mul, hs, ← Algebra.smul_def, X.D.map_smul, Algebra.smul_def,
          map_mul, hj, RingEquiv.apply_symm_apply, ← Algebra.smul_def]
      map_one_eq_zero' := by
        change j (X.D (j.symm 1)) = 0
        rw [map_one, X.D.map_one_eq_zero, map_zero]
      leibniz' := fun a b => by
        change j (X.D (j.symm (a * b))) = a • j (X.D (j.symm b)) + b • j (X.D (j.symm a))
        simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, RingEquiv.apply_symm_apply] }
  have h_d_le_iterate : D' X.x = 1 := by
    change j (X.D (j.symm X.x)) = 1
    rw [j.symm_apply_eq.2 hx.symm, X.hD, map_one]
  have h := congrArg (fun E : Derivation Ω F F => E (j f)) (hO Ω F X.D D' X.x X.hD)
  simp only [h_d_le_iterate, one_smul] at h
  change j (X.D (j.symm (j f))) = X.D (j f) at h
  rw [RingEquiv.symm_apply_apply] at h
  exact h.symm

theorem frame_K_invariance (cl : conjecture_bundle_reduced_basis_valuation) (X : Frame Ω F) (j : F ≃+* F) (σ : Ω ≃+* Ω)
    (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c)) (hx : j X.x = X.x) (P : valuation_subring_data_reduced_basis_valuation Ω F) :
    X.K (P.map_3 ⟨j, σ, hj⟩) = X.K P := by
  have hp := P.valuation_uniformizer_val cl.h_val_surjective
  have hz : (P.map_3 ⟨j, σ, hj⟩).to_fin_conversion (j P.frame_K_of_other_place) = 1 :=
    ((cl.frame_place_compat Ω F F ⟨j, σ, hj⟩ P P.frame_K_of_other_place).1).trans hp
  rw [(X.frame_derivative_and_K_identity cl.trivial_on_base cl.exists_derivation_unit cl.derivation_scaling_value cl.frame_k_formula _ hz).2,
    (X.frame_derivative_and_K_identity cl.trivial_on_base cl.exists_derivation_unit cl.derivation_scaling_value cl.frame_k_formula P hp).2,
    frame_D_commutes_with_sigma cl.derivation_scaling_value X j σ hj hx, (cl.frame_place_compat Ω F F ⟨j, σ, hj⟩ P _).1]

theorem frame_K_property [Algebra ℂ Ω] (cl : conjecture_bundle_reduced_basis_valuation) (X : Frame Ω F) (hx : X.x ∈ galois_invariant_subfield Ω F) :
    filter_structure_shift_lift_convexity (bounded_element_submodule Ω X.K) := by
  intro j σ hj q hq
  have hs : ∀ c, j.symm (algebraMap Ω F c) = algebraMap Ω F (σ.symm c) := fun c => by
    rw [RingEquiv.symm_apply_eq, hj, AlgEquiv.apply_symm_apply]
  have hxs : j.symm X.x = X.x := j.symm_apply_eq.2 (hx j σ hj).symm
  rw [cl.valuation_ring_membership] at hq ⊢
  intro Q
  let φ : FieldIsomorphism Ω F F := ⟨j.symm, σ.symm.toRingEquiv, hs⟩
  have hK := frame_K_invariance cl X j.symm σ.symm.toRingEquiv hs hxs Q
  have add_order_eq_n := (cl.frame_place_compat Ω F F φ Q (j q)).1
  change (Q.map_3 φ).to_fin_conversion (j.symm (j q)) = Q.to_fin_conversion (j q) at add_order_eq_n
  rw [RingEquiv.symm_apply_apply] at add_order_eq_n
  rcases hq (Q.map_3 φ) with h | h
  · left
    rw [h, map_zero]
  · right
    change -(X.K (Q.map_3 φ)) ≤ (Q.map_3 φ).to_fin_conversion q at h
    rw [hK, add_order_eq_n] at h
    exact h

end bounded_height_framework.reduced_basis_valuation.injective_nonzero_galois_stable.equivariant_submodule_frame_properties
