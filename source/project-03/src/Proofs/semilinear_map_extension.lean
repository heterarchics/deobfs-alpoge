module
public import Proofs.dual_height_implication
public import Proofs.kaehler_differential_span

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems
open Dual
open scoped NNReal ENNReal
open NumberField smooth_frame_approximation_height_bounds IntermediateField
open scoped TensorProduct

private theorem fractional_ideal_norm_extension {L K F : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field F]
    [Algebra dual_algebraic_closure_Q F] {a : L →+* dual_algebraic_closure_Q} {ψ : K →+* F} (h : proper_flat_pullback_cover_structure a ψ) (φ : K →ₐ[L] K) :
    ∃ ν : F →ₐ[dual_algebraic_closure_Q] F, ∀ y, ν (ψ y) = ψ (φ y) := by
  let _ := a.toAlgebra
  let _ := (ψ.comp (algebraMap L K)).toAlgebra
  have : IsScalarTower L dual_algebraic_closure_Q F := .of_algebraMap_eq fun y => RingHom.congr_fun h.1 y
  have := valuation_extension_kahler_2.ring_hom_into_algebraic_closure_is_algebraic a
  let ψ' : K →ₐ[L] F := ⟨ψ, fun _ => rfl⟩
  let μ : ∀ _ : K →ₐ[L] F, dual_algebraic_closure_Q ⊗[L] K →ₐ[dual_algebraic_closure_Q] F := fun k => Algebra.TensorProduct.lift (Algebra.ofId _ _) k
    fun _ _ => .all _ _
  have inj : Function.Injective (μ ψ') := by
    let b := Module.Basis.ofVectorSpace L K
    have li := h.2.1
    rw [show (algebraMap L K).toAlgebra = ‹Algebra L K› from Algebra.algebra_ext _ _ fun _ => rfl,
      show (algebraMap dual_algebraic_closure_Q F).toAlgebra = ‹Algebra dual_algebraic_closure_Q F› from Algebra.algebra_ext _ _ fun _ => rfl] at li
    refine (μ ψ').toLinearMap.injective_of_linearIndependent (Algebra.TensorProduct.basis dual_algebraic_closure_Q b).span_eq ?_
    rw [show (μ ψ').toLinearMap ∘ Algebra.TensorProduct.basis dual_algebraic_closure_Q b = ψ ∘ b from funext fun i => by simp [μ, ψ'],
      linearIndependent_iff_finset_linearIndependent]
    exact fun t => (linearIndependent_equiv t.equivFin.symm).1
      (li _ _ (b.linearIndependent.comp _ (Subtype.val_injective.comp t.equivFin.symm.injective)))
  have : IsDomain (dual_algebraic_closure_Q ⊗[L] K) := inj.isDomain (μ ψ').toRingHom
  have fixed_field_of_character_galois_fixed_field : IsField (dual_algebraic_closure_Q ⊗[L] K) := Algebra.TensorProduct.isField_of_isAlgebraic L dual_algebraic_closure_Q K (.inl inferInstance)
  have surjective_cover : Function.Surjective (μ ψ') := fun y => by
    let _ := fixed_field_of_character_galois_fixed_field.toField
    refine (Subfield.closure_le (t := (μ ψ').toRingHom.fieldRange)).2 ?_ (h.2.2 ▸ Subfield.mem_top y)
    rintro _ (⟨c, rfl⟩ | ⟨x, rfl⟩)
    exacts [⟨_, (μ ψ').commutes c⟩, ⟨1 ⊗ₜ x, by simp [μ, ψ']⟩]
  refine ⟨(μ (ψ'.comp φ)).comp (AlgEquiv.ofBijective _ ⟨inj, surjective_cover⟩).symm, fun y => ?_⟩
  have e : (AlgEquiv.ofBijective _ ⟨inj, surjective_cover⟩).symm (ψ y) = 1 ⊗ₜ y :=
    (AlgEquiv.symm_apply_eq _).2 (show ψ y = μ ψ' (1 ⊗ₜ y) by simp [μ, ψ'])
  exact (congrArg (μ (ψ'.comp φ)) e).trans (by simp [μ, ψ'])

public theorem main_result_prop_triple_implication_a : triple_implication_to_automorphism_fixed_point := by
  intro K₀ hA hF L K F _ _ _ _ _ _ a ψ hψ g s w O T φ hs hT hb fix
  obtain ⟨ν, hν⟩ := fractional_ideal_norm_extension hψ φ
  obtain ⟨v, boolean_component_weight, fr, cut⟩ := K₀.dual_valuation_existence_dual_height_bound_instances L K F a ψ hψ g s w O T hs hT hb
  have h_valuation_bound_15 : ∀ (n : ℕ) x, x ∈ O ↔ edge_point v (ν ^ n) (ψ x) ≤ 1 := fun n => by
    induction n with
    | zero => exact cut
    | succ n ih => exact fun x => by rw [← fix, ih, ← hν, pow_succ]; rfl
  have pl := fun n : ℕ => hA L K F a ψ hψ g s w O T (edge_point v (ν ^ n)) hs hT hb
    (fun c => (congrArg v ((ν ^ n).commutes c)).trans (boolean_component_weight.const c)) (h_valuation_bound_15 n)
  have := fr.basis.2
  obtain ⟨i, j, lt, e⟩ := (hF (adjoin dual_algebraic_closure_Q (Set.range (ψ ∘ T))) F 
    (v.comap (algebraMap (adjoin dual_algebraic_closure_Q (Set.range (ψ ∘ T))) F))).exists_lt_map_eq_of_forall_mem
    (f := fun n : ℕ => edge_point v (ν ^ n)) fun n => by
      refine Valuation.ext (R := adjoin dual_algebraic_closure_Q (Set.range (ψ ∘ T))) fun ⟨x, hx⟩ => ?_
      obtain ⟨P, Q, rfl⟩ := (mem_adjoin_range_iff _ _ _).1 hx
      change edge_point v (ν ^ n) (_ / _) = v (_ / _)
      rw [map_div₀, map_div₀, K₀.dual_independence_from_valuation_theorem F s _ g _ (pl n).1 (pl n).2 P, K₀.dual_independence_from_valuation_theorem F s _ g _ (pl n).1 (pl n).2 Q,
        K₀.dual_independence_from_valuation_theorem F s _ g _ boolean_component_weight fr P, K₀.dual_independence_from_valuation_theorem F s _ g _ boolean_component_weight fr Q]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt lt
  exact ⟨ν, _, m + 1, hν, m.succ_pos, .trans (by rw [add_assoc, pow_add ν i]; rfl) e.symm, (pl i).1, (pl i).2, h_valuation_bound_15 i⟩

end bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems
