import Proofs.eigenvalue_decomposition
import Proofs.valuation_reduction_map_2

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_main

open Module Finset
open scoped NNReal Classical

namespace conjugated_derivation

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

def conj (j : FieldIsomorphism Ω F F) (D : Derivation Ω F F) : Derivation Ω F F :=
  Derivation.mk' ⟨⟨fun f => j.σ.symm (D (j.σ f)), fun f g => by simp⟩, fun c f => by
    apply j.σ.injective
    simp only [RingEquiv.apply_symm_apply, RingHom.id_apply, Algebra.smul_def, map_mul, j.comm]
    rw [← Algebra.smul_def, ← Algebra.smul_def, D.map_smul]⟩ fun f g => by simp

theorem inclusion_commutes (hC : conjecture_bundle_reduced_basis_valuation) [alg_closed_char_zero_with_transcendental_ext Ω F] (X : Frame Ω F) (j : FieldIsomorphism Ω F F) (h : j.σ X.x = X.x) (f : F) :
    X.D (j.σ f) = j.σ (X.D f) := by
  have h1 : conj j X.D X.x = 1 := by
    change j.σ.symm (X.D (j.σ X.x)) = 1
    rw [h, X.hD, map_one]
  have h2 := hC.derivation_scaling_value Ω F X.D (conj j X.D) X.x X.hD
  rw [h1, one_smul] at h2
  exact j.σ.symm_apply_eq.1 (DFunLike.congr_fun h2 f)

end conjugated_derivation

theorem prop_four_hypothesis_chain_result : prop4_hypothesis_chain_b_variant := by
  intro hC hM hF L Ω F _ _ _ _ _ _ t hb hg X b S M hm
  have hV := hm.tocompatible_valuation_axioms
  refine ⟨fun j G hr hx q hq => funext fun i' => ?_, fun q a η hq ha => funext fun i => ?_⟩
  · obtain ⟨i, rfl⟩ := G.σ.surjective i'
    have f1 := (hF L Ω F t hb hg X b S M hm).1
    have sup_valuation_of_finite_family := hM.vertex L Ω F t hb X b S M hm.pre
    have hz := (hr.v i (M.z i)).trans_le (hV.frame i).1
    have r1 := hr.red i (G.σ i) _ (M.scaled_reduction X 2 q) rfl (hq i) rfl
    have r2 := hr.red i (G.σ i) _ (fun j => (S.X j).x) rfl (hV.frame i).1 (hV.frame i).2.symm
    have hq' := (hr.v i _).trans_le (hq i)
    rw [pow_one] at r1 r2 hz hq'
    have z0 := (sup_valuation_of_finite_family i).2.2
    have derivation_pair_in_closure := (sup_valuation_of_finite_family (G.σ i)).2.2
    have implies_E : ∀ c, M.red (G.σ i) (j.σ (M.z i)) ≠ algebraMap L _ c := fun c h => by
      have h1 : G.I.φ i (S.X i).x = G.I.φ i (algebraMap L _ c) :=
        ((G.map _ i).symm.trans (r2.trans h)).trans ((G.I.φ i).commutes c).symm
      have h2 := (S.X i).hD
      rw [(G.I.φ i).injective h1, Derivation.map_algebraMap] at h2
      exact zero_ne_one h2
    have v1 : M.v (G.σ i) (X.D (j.σ (M.z i)) / X.D (M.z (G.σ i)) ^ (1 : ℤ)) ≤ 1 := by
      rw [zpow_one, map_div₀, ((sup_valuation_of_finite_family (G.σ i)).1 _ hz implies_E).2]
      exact div_self_le_one _
    change _ = G.Φ _ (G.σ i) * (S.X (G.σ i)).D (G.Φ _ (G.σ i)) ^ 2
    rw [r1, r2, ← f1 _ _ hz, reduction_problem_data.scaled_reduction, reduction_problem_data.scaled_reduction, ← hV.red_pow_nat v1, ← hV.cast_zmod_mul _ _ _ hq' (by
      rw [map_pow]; exact pow_le_one₀ zero_le v1)]
    congr 1
    have total_scale : j.σ (X.D (M.z i)) ≠ 0 := (_root_.map_ne_zero _).2 z0
    rw [conjugated_derivation.inclusion_commutes hC X j hx, map_div₀, map_zpow₀]
    field_simp
  · have h1 : b.1 a ≤ 1 := by
      have := b.1.map_add_le ha.le (b.b_algebraMap_le_one η)
      rwa [sub_add_cancel] at this
    rw [Pi.smul_apply, reduction_problem_data.scaled_reduction, reduction_problem_data.scaled_reduction, Algebra.smul_def, mul_div_assoc,
      hV.cast_zmod_mul _ _ _ (by rw [hV.ext]; exact h1) (hq i), hV.red_algebraMap_omega (b.b_algebraMap_le_one η) ha, Algebra.smul_def]

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_main
