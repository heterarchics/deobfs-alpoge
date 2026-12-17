import Proofs.irreducibility_framework
import Proofs.derivation_jacobian_tools

open MvPolynomial Matrix IsLocalRing

namespace ideal_saturation_main_theorems

open derivation_jacobian_determinant_tools in
theorem auxiliary_data_implies_local_ring_unit : auxiliary_data_spectral_sl2_analytic → local_ring_unit_property := by
  intro o N n a b e d A O J _ _ _ _ φ G γ l x hG can x1 z
  have ev : ∀ f : exponential_map_posdef N A, residue O (eval₂ φ x f) = eval₂ ((residue O).comp φ) (residue O ∘ x) f := eval₂_comp_left _ φ x
  have un : ∀ f : exponential_map_posdef N A, eval₂ ((residue O).comp φ) (residue O ∘ x) f ≠ 0 → IsUnit (eval₂ φ x f) := fun f h =>
    (residue_ne_zero_iff_isUnit _).1 ((ev f).trans_ne h)
  have parameter_y_at_least_one : (residue O ∘ x) l = 1 := (congrArg (residue O) x1).trans (map_one _)
  have g := (o.gen N A J G).1 _ ((residue O).comp φ) (residue O ∘ x)
  have on := g.1.2 ⟨fun h => one_ne_zero (parameter_y_at_least_one.symm.trans (congrFun h l)), fun j => by rw [← ev, z, map_zero]⟩
  obtain ⟨w, c, li, sp, c0, val⟩ := can.2 _ _ _ on.1 on.2
  obtain ⟨S, hS⟩ := sup_map_matrix li (sp.symm.subset (homogeneous_gen_jacobian_membership o.gen hG on)) (parameter_y_at_least_one.trans_ne one_ne_zero)
  obtain ⟨ι, κ, h, r⟩ := row_at_label hS (fun j i => eval₂ ((residue O).comp φ) (residue O ∘ x) (pderiv i (G j))) fun y h =>
    sp.symm.subset (((g.2 on).1 y).2 h)
  refine ⟨S, ι, κ, un _ ((val l _).trans_ne ?_), un _ ((RingHom.map_det (eval₂Hom ((residue O).comp φ) (residue O ∘ x)) _).trans_ne h),
    fun i => (r i).trans ?_⟩
  · rw [parameter_y_at_least_one, one_pow, mul_one]
    exact mul_ne_zero c0 (Finset.prod_ne_zero_iff.2 fun _ _ => hS)
  · rw [Fin.range_cons, Set.mem_insert_iff, not_or]

end ideal_saturation_main_theorems
