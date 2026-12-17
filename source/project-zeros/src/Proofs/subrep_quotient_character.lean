module

public import Proofs.regular_representation_galois
public import Proofs.trace_decomposition

@[expose] public section

namespace spectral_character_approximation.galois_trace_artin

noncomputable section

namespace representation_sub_quotient

def subrepresentation_on_invariant_submodule {G X : Type*} [Group G] [AddCommGroup X] [Module ℂ X] (ρ : Representation ℂ G X)
    (Y : Submodule ℂ X) (hY : ∀ g, ∀ x ∈ Y, ρ g x ∈ Y) : Representation ℂ G Y where
  toFun g := (ρ g).restrict (hY g)
  map_one' := LinearMap.ext fun x => Subtype.ext (by simp)
  map_mul' g h := LinearMap.ext fun x => Subtype.ext (by simp [Module.End.mul_apply])

def quotient_representation {G Y : Type*} [Group G] [AddCommGroup Y] [Module ℂ Y] (σ : Representation ℂ G Y)
    (U : Submodule ℂ Y) (hU : ∀ g, U ≤ U.comap (σ g)) : Representation ℂ G (Y ⧸ U) where
  toFun g := U.mapQ U (σ g) (hU g)
  map_one' := Submodule.linearMap_qext _ (LinearMap.ext fun x => by simp)
  map_mul' g h := Submodule.linearMap_qext _ (LinearMap.ext fun x => by
    simp [Module.End.mul_apply])

end representation_sub_quotient

open representation_sub_quotient

theorem character_difference_representation {G : Type*} [Group G] [Fintype G] {X : Type} [AddCommGroup X]
    [Module ℂ X] [FiniteDimensional ℂ X] (ρ : Representation ℂ G X) (U Y : Submodule ℂ X)
    (hUY : U ≤ Y) (hU : ∀ g, ∀ x ∈ U, ρ g x ∈ U) (hY : ∀ g, ∀ x ∈ Y, ρ g x ∈ Y)
    (hinv : ∀ y ∈ Y, (∀ g, ρ g y = y) → y ∈ U) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
      (ρ' : Representation ℂ G W),
      (∀ g, ρ'.character g = restricted_trace Y (ρ g) - restricted_trace U (ρ g)) ∧
        Module.finrank ℂ ρ'.invariants = 0 := by
  classical
  set σ := subrepresentation_on_invariant_submodule ρ Y hY with hσ
  set U' : Submodule ℂ Y := U.comap Y.subtype with hU'
  have phi_u : ∀ g, U' ≤ U'.comap (σ g) := fun g x hx => hU g x.1 hx
  refine ⟨Y ⧸ U', inferInstance, inferInstance, inferInstance, quotient_representation σ U' phi_u, fun g => ?_, ?_⟩
  ·
    have pred_trace := trace_decomposition_galois_trace_artin (σ g) U' (phi_u g)
    have h_trace_eq_4 : LinearMap.trace ℂ U ((ρ g).restrict (hU g)) =
        LinearMap.trace ℂ U' ((σ g).restrict (phi_u g)) := by
      rw [← LinearMap.trace_conj' ((σ g).restrict (phi_u g)) (Submodule.comapSubtypeEquivOfLe hUY)]
      congr 1
    rw [restricted_trace, dif_pos (hY g), restricted_trace, dif_pos (hU g), h_trace_eq_4]
    have h_trace_eq : LinearMap.trace ℂ Y ((ρ g).restrict (hY g)) = LinearMap.trace ℂ Y (σ g) := rfl
    rw [h_trace_eq, pred_trace]
    simp only [Representation.character]
    ring_nf
    rfl
  ·
    rw [Submodule.finrank_eq_zero, eq_bot_iff]
    intro w hw
    rw [Submodule.mem_bot]
    have hw' : ∀ g, quotient_representation σ U' phi_u g w = w := ((quotient_representation σ U' phi_u).mem_invariants w).1 hw
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective U' w
    have hc : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    set v : X := (Fintype.card G : ℂ)⁻¹ • ∑ g, ρ g (y : X) with boolean_component_weight
    have h_aeval_eq_eta : v ∈ Y := Y.smul_mem _ (Y.sum_mem fun g _ => hY g _ y.2)
    have h_valuation_result : ∀ h, ρ h v = v := fun h => by
      rw [boolean_component_weight, map_smul, map_sum]
      congr 1
      simp only [← Module.End.mul_apply, ← map_mul]
      exact Equiv.sum_comp (Equiv.mulLeft h) (fun g => ρ g (y : X))
    have hvU : v ∈ U := hinv v h_aeval_eq_eta h_valuation_result
    have cons_le_sum_pairs : (Submodule.Quotient.mk (⟨v, h_aeval_eq_eta⟩ : Y) : Y ⧸ U') = 0 :=
      (Submodule.Quotient.mk_eq_zero U').2 hvU
    have log_height_sum : (⟨v, h_aeval_eq_eta⟩ : Y) = (Fintype.card G : ℂ)⁻¹ • ∑ g, σ g y := by
      apply Subtype.ext
      simp [boolean_component_weight, σ, subrepresentation_on_invariant_submodule, Submodule.coe_sum]
    have main_conjunction_third_group_holds : ∀ g, (Submodule.Quotient.mk (σ g y) : Y ⧸ U') = Submodule.Quotient.mk y :=
      fun g => hw' g
    rw [log_height_sum, ← Submodule.mkQ_apply, map_smul, map_sum] at cons_le_sum_pairs
    simp only [Submodule.mkQ_apply, main_conjunction_third_group_holds, Finset.sum_const, Finset.card_univ] at cons_le_sum_pairs
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hc, one_smul] at cons_le_sum_pairs
    exact cons_le_sum_pairs

end

end spectral_character_approximation.galois_trace_artin
