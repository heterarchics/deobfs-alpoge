module
public import Proofs.valuation_comap_dual_place

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.Dual
open scoped NNReal ENNReal
open IntermediateField

variable {E F : Type} [Field E] [Field F] [Algebra dual_algebraic_closure_Q E] [Algebra dual_algebraic_closure_Q F] {g : ℕ} {s : ultrametric_data}

public theorem dual_wronskian_transfer_dual_space_heights_3.eq (h : dual_wronskian_transfer_dual_space_heights_3) (j : E →ₐ[dual_algebraic_closure_Q] F) {φ ψ : E} {x T : Fin g → E}
    (e : eval_2 dual_algebraic_closure_Q φ x = eval_2 dual_algebraic_closure_Q ψ T) : eval_2 dual_algebraic_closure_Q (j φ) (j ∘ x) = eval_2 dual_algebraic_closure_Q (j ψ) (j ∘ T) := by
  have := (h dual_algebraic_closure_Q E dual_algebraic_closure_Q F (RingHom.id _) j g 2 ![φ, -ψ] ![x, T] (RingHom.ext j.commutes)).1 (by
    simpa [eval_2, add_neg_eq_zero] using e)
  simpa [eval_2, add_neg_eq_zero] using this

private theorem dual_property_preserved_under_equiv (j : E ≃ₐ[dual_algebraic_closure_Q] F) {v : Valuation E ℝ≥0} {T : Fin g → E} (h : base_change_fiber_data v T) :
    base_change_fiber_data (v.comap (j.symm : F →+* E)) (j ∘ T) := by
  let _ := (j : E →+* F).toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := dual_algebraic_closure_Q) (S := E) (A := F) fun c => (j.commutes c).symm
  refine ⟨⟨h.basis.1.map' (f := (j : E →ₐ[dual_algebraic_closure_Q] F)) j.injective, ?_⟩, fun i => by simpa using h.mem i, fun f hf => ?_⟩
  · have := h.basis.2
    have e : (adjoin dual_algebraic_closure_Q (Set.range T)).map (j : E →ₐ[dual_algebraic_closure_Q] F) = adjoin dual_algebraic_closure_Q (Set.range (j ∘ T)) := by
      rw [adjoin_map, Set.range_comp]
      rfl
    exact Module.Finite.of_equiv_equiv (((adjoin dual_algebraic_closure_Q (Set.range T)).equivMap (j : E →ₐ[dual_algebraic_closure_Q] F)).trans
      (equivOfEq e)).toRingEquiv j.toRingEquiv (RingHom.ext fun _ => rfl)
  · obtain ⟨a, ha, hd⟩ := h.span (j.symm f) hf
    refine ⟨j ∘ a, fun i => by simpa using ha i, ?_⟩
    have := congrArg (KaehlerDifferential.map dual_algebraic_closure_Q dual_algebraic_closure_Q E F) hd
    simp only [map_sum, map_smul, KaehlerDifferential.map_D] at this
    rw [show algebraMap E F (j.symm f) = f from j.apply_symm_apply f] at this
    rw [this]
    exact Finset.sum_congr rfl fun i _ => (algebraMap_smul F (a i) _).symm

private theorem dual_bound_monotone_under_equiv (h : dual_wronskian_transfer_dual_space_heights_3) (j : E ≃ₐ[dual_algebraic_closure_Q] F) (φ : E) (x : Fin g → E) :
    dual_supremum_level s φ x ≤ dual_supremum_level s (j φ) (j ∘ x) :=
  iSup₂_le fun _ _ => iSup_le fun ⟨boolean_component_weight, T, ψ, hT, e, ht⟩ => valuation_tower_bound ⟨boolean_component_weight.reindex_T (j.symm : F →ₐ[dual_algebraic_closure_Q] E), j ∘ T, j ψ,
    dual_property_preserved_under_equiv j hT, h.eq (j : E →ₐ[dual_algebraic_closure_Q] F) e, by simpa using ht⟩

private theorem dual_scalar_mul_le (c : dual_algebraic_closure_Q) (φ : E) (x : Fin g → E) :
    s.v c * dual_supremum_level s φ x ≤ dual_supremum_level s (algebraMap dual_algebraic_closure_Q E c * φ) x := by
  simp only [dual_supremum_level.eq_1 s φ, ENNReal.mul_iSup]
  refine iSup₂_le fun _ _ => iSup_le fun ⟨boolean_component_weight, T, ψ, hT, e, ht⟩ => ?_
  rw [← ENNReal.coe_mul]
  refine valuation_tower_bound ⟨boolean_component_weight, T, algebraMap dual_algebraic_closure_Q E c * ψ, hT, ?_, by rw [map_mul, boolean_component_weight.const, ht]⟩
  simp only [eval_2, mul_smul] at e ⊢
  rw [e]

public theorem dual_wronskian_transfer_implies_isometry_asymptotics : dual_implication_g := by
  intro h E F _ _ _ _ s g φ x
  refine ⟨fun c hc => le_antisymm ?_ (dual_scalar_mul_le c φ x), fun j => le_antisymm ?_ (dual_bound_monotone_under_equiv h j φ x)⟩
  · have := mul_le_mul_right (dual_scalar_mul_le (s := s) c⁻¹ (algebraMap dual_algebraic_closure_Q E c * φ) x) (s.v c)
    rwa [← mul_assoc, ← ENNReal.coe_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, ENNReal.coe_one, one_mul,
      ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] at this
  · simpa [Function.comp_def] using dual_bound_monotone_under_equiv (s := s) h j.symm (j φ) (j ∘ x)

end bounded_height_framework.gaussian_theta_transformations.Dual
