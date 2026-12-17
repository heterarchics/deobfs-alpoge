module
public import Proofs.dual_valuation_props

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.Dual
open scoped NNReal ENNReal
open IntermediateField

variable {F : Type} [Field F] [Algebra dual_algebraic_closure_Q F] {g : ℕ} {s : ultrametric_data} {v : Valuation F ℝ≥0}

private theorem det_valuation_le_one_dual_space_heights {a : Matrix (Fin g) (Fin g) F} (h : ∀ i j, v (a i j) ≤ 1) : v a.det ≤ 1 := by
  rw [Matrix.det_apply']
  refine v.map_sum_le fun σ _ => ?_
  rw [map_mul, map_prod]
  refine mul_le_one' ?_ (Finset.prod_le_one' fun i _ => h _ _)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]

private theorem valuation_inequality_via_linear_map (hB : dual_kaehler_jacobian_transcendence) {T f : Fin g → F} {ψ φ : F} (hT : base_change_fiber_data v T) (hf : ∀ i, v (f i) ≤ 1)
    (e : eval_2 dual_algebraic_closure_Q ψ T = eval_2 dual_algebraic_closure_Q φ f) : v ψ ≤ v φ := by
  choose a ha hd using fun i => hT.span (f i) (hf i)
  obtain ⟨h₁, -, h₃⟩ := hB dual_algebraic_closure_Q F g T
  rw [h₁ φ f (Matrix.of a) hd] at e
  rw [((h₃ hT.basis).1 _).unique rfl e, map_mul]
  exact mul_le_of_le_one_right' (det_valuation_le_one_dual_space_heights ha)

public theorem dual_lift_preserves_base_transfer : dual_long_implication_to_lift_preserves_base_transfer := by
  intro hB hC hG hE hF hS hX F _ _ s v g
  have adjoin_subalgebra (T : Fin g → F) (boolean_component_weight : dual_place_compatibility s v) (hT : dual_algebraic_independent_finite_adjoin dual_algebraic_closure_Q T) (hg : valuation_subring_condition_Frame s.v v T) :
      ∃ T' : Fin g → F, dual_structure_full s v T' := by
    obtain ⟨T', b, g', sep⟩ := hS F s v g T hT hg
    obtain ⟨y, hy⟩ := hX F s v g T' boolean_component_weight b sep
    let E := adjoin dual_algebraic_closure_Q (Set.range T')
    let t : Fin g → E := fun i => ⟨T' i, subset_adjoin _ _ ⟨i, rfl⟩⟩
    have top : adjoin dual_algebraic_closure_Q (Set.range t) = ⊤ := by
      apply lift_injective
      rw [lift_adjoin, lift_top, ← Set.range_comp]
      rfl
    have gauss_norm : valuation_subring_condition_Frame s.v (v.comap (algebraMap E F)) t := fun P => by
      rw [← g' P, Valuation.comap_apply]
      exact congrArg v (MvPolynomial.aeval_algebraMap_apply F t P).symm
    exact ⟨T', boolean_component_weight, hE.1 E F s v y g t (hG dual_algebraic_closure_Q E g t s s.v _ (hC s).1 top gauss_norm).1 hy (hE.2 E s _ g t top gauss_norm), g',
      sep, y, hy⟩
  refine ⟨adjoin_subalgebra, ?_⟩
  rintro _ _ ⟨boolean_component_weight, T, ψ, hT, rfl, rfl⟩
  refine ⟨?_, fun f φ hf e => valuation_inequality_via_linear_map hB hT hf e⟩
  obtain ⟨T', h⟩ := adjoin_subalgebra T boolean_component_weight hT.basis (hF F s v g T boolean_component_weight hT)
  obtain ⟨ψ', e, -⟩ := ((hB dual_algebraic_closure_Q F g T').2.2 h.frame.basis).1 (eval_2 dual_algebraic_closure_Q ψ T)
  exact ⟨T', ψ', h, e, le_antisymm (valuation_inequality_via_linear_map hB h.frame hT.mem e.symm) (valuation_inequality_via_linear_map hB hT h.frame.mem e)⟩

end bounded_height_framework.gaussian_theta_transformations.Dual
