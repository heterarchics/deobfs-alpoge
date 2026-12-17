module
public import Proofs.dual_valuation_bound

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.Dual
open scoped NNReal ENNReal

public theorem dual_place_compatibility.reindex_T {E F : Type} [Field E] [Field F] [Algebra dual_algebraic_closure_Q E] [Algebra dual_algebraic_closure_Q F] {s : ultrametric_data}
    {v : Valuation F ℝ≥0} (h : dual_place_compatibility s v) (i : E →ₐ[dual_algebraic_closure_Q] F) : dual_place_compatibility s (v.comap (i : E →+* F)) := by
  classical
  refine ⟨fun c => by rw [Valuation.comap_apply, ← h.const c]; exact congrArg v (i.commutes c), fun S => ?_⟩
  obtain ⟨K, π, h₁, h₂, h₃, h₄, h₅⟩ := h.level (S.image i)
  exact ⟨K.comap (i : E →+* F), π, fun x hx => h₁ (Finset.mem_coe.2 (Finset.mem_image_of_mem i hx)),
    show i _ ∈ K by rwa [i.commutes], h₃, h₄, fun x hx h₀ => h₅ _ hx ((map_ne_zero i).2 h₀)⟩

public theorem dual_implication_chain : dual_implication_f := by
  intro hB hP hF hC hD J _ E _ _ F _ _ i g G e s φ x hx
  refine iSup₂_le fun v t => iSup_le fun h => ?_
  obtain ⟨T, ψ, hT, -, -⟩ := h.2
  have key (j : J) : ∃ (T' : Fin g → E j) (ψ' : E j), matrix_submodule_retraction (v.comap (i j : E j →+* F)) T' ∧
      eval_2 dual_algebraic_closure_Q (φ j) (x j) = eval_2 dual_algebraic_closure_Q ψ' T' := by
    let _ := (i j : E j →+* F).toAlgebra
    have := IsScalarTower.of_algebraMap_eq (R := dual_algebraic_closure_Q) (S := E j) (A := F) fun c => ((i j).commutes c).symm
    obtain ⟨T₁, b, g₁⟩ := hD (E j) F s v g G (x j) T (hx j) hT.basis (hF F s v G T h.1 hT)
    obtain ⟨T₂, c⟩ := (hC (E j) s _ g).1 T₁ (h.1.reindex_T (i j)) b g₁
    obtain ⟨ψ', e', -⟩ := ((hB dual_algebraic_closure_Q (E j) g T₂).2.2 c.frame.basis).1 (eval_2 dual_algebraic_closure_Q (φ j) (x j))
    exact ⟨T₂, ψ', c.frame, e'⟩
  choose T' ψ' fr eq using key
  have le := ((hC F s v G).2 _ t h).2 _ _ (fun n => (fr (e n).1).mem (e n).2) (hP J E F i g G e φ ψ' x T' hx eq)
  rw [map_prod] at le
  refine (ENNReal.coe_le_coe.2 le).trans ?_
  rw [ENNReal.coe_finset_prod]
  exact Finset.prod_le_prod' fun j _ => valuation_tower_bound ⟨h.1.reindex_T (i j), T' j, ψ' j, fr j, eq j, rfl⟩

end bounded_height_framework_2.gaussian_theta_transformations.Dual
