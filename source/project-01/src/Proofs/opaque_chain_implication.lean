import Proofs.diophantine_axiom_framework
import Proofs.derivation_kernel_vanishing

set_option autoImplicit false
namespace ideal_saturation_main_theorems
open MvPolynomial

theorem opaque_base_theorem : diophantine_full_statement_extends_hypotheses → derivation_frame_existence.derivation_axioms → valuation_reduction → derivation_coefficient_control → Base := by
  intro full_closure_structure_instance shift_deriv pointwise_eq_of_set_family sl s N c d k K _ _ _ _ F hF
  have pointwise_subset_of_family_eq := full_closure_structure_instance.matrix_substitution_polynomial
  obtain ⟨g, I, hg⟩ := pointwise_eq_of_set_family s N c d k (AlgebraicClosure K) ⊤ (map (algebraMap K _) F) (fun _ => ValuationSubring.mem_top _) hF
  clear hF
  have hfix : ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
      map (σ : AlgebraicClosure K →+* AlgebraicClosure K) (map (algebraMap K (AlgebraicClosure K)) F) =
        map (algebraMap K (AlgebraicClosure K)) F := fun σ => by
    rw [map_map]
    congr 2
    ext x
    exact σ.commutes x
  generalize map (algebraMap K (AlgebraicClosure K)) F = F' at hg hfix ⊢
  have co_intertwining : ∀ (D : Derivation k (AlgebraicClosure K) (AlgebraicClosure K)) α,
      (derivation_coefficient_map_ideal_saturation_main_theorems D (matrix_substitution_polynomial g.val F')).coeff α = D ((matrix_substitution_polynomial g.val F').coeff α) :=
    fun D => ((pointwise_subset_of_family_eq s N _ (matrix_substitution_polynomial g.val F')).2.2.2.2.2.2.2.2.2 k D).1
  obtain ⟨p, τ, h1, h2⟩ := derivation_frame_existence.completion_graph_closure.fixed_field_of_equivariance (k := k) (K := K) (L := AlgebraicClosure K)
    (fun D y hy => ((shift_deriv k _).1 _ y).1 hy D fun _ hs => hs) (matrix_substitution_polynomial g.val F').support
    (fun α => (matrix_substitution_polynomial g.val F').coeff α) (fun D hD α _ σ => by
      have e : matrix_substitution_polynomial (g⁻¹ * Matrix.GeneralLinearGroup.map (σ : AlgebraicClosure K →+* AlgebraicClosure K) g).val
          (matrix_substitution_polynomial g.val F') = map (σ : AlgebraicClosure K →+* AlgebraicClosure K) (matrix_substitution_polynomial g.val F') := by
        rw [(pointwise_subset_of_family_eq s N _ F').2.1, ← Units.val_mul, mul_inv_cancel_left, ((pointwise_subset_of_family_eq s N _ F').2.2.2.2.2.1 _ _).1, hfix]
        rfl
      have group_action_jet_smoothness : good_reduction_over_subfield k ⊤ (matrix_substitution_polynomial g.val F')
          (g⁻¹ * Matrix.GeneralLinearGroup.map (σ : AlgebraicClosure K →+* AlgebraicClosure K) g) I := by
        refine ⟨fun _ _ => ⟨ValuationSubring.mem_top _, ValuationSubring.mem_top _⟩, fun q => ?_, ?_⟩
        · obtain ⟨a, ha⟩ := hg.2.1 q
          refine ⟨a, ?_⟩
          rw [e, coeff_map, ← ha, IsScalarTower.algebraMap_apply k K (AlgebraicClosure K)]
          exact (σ.commutes _).symm
        · rw [e, ((pointwise_subset_of_family_eq s N _ (matrix_substitution_polynomial g.val F')).2.2.2.2.2.1 _ _).2.2.1]
          apply derivation_frame_existence.completion_graph_closure.top_valuation_subring_unit_value
          rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, _root_.map_ne_zero]
          intro h0
          have h3 := hg.2.2
          rw [h0, map_zero] at h3
          exact zero_ne_one h3
      obtain ⟨c, -, hc⟩ := (sl s N k _ ⊤ _ _ I group_action_jet_smoothness fun _ => ValuationSubring.mem_top _).1 α
      have h4 := hc D
      rw [e, coeff_map] at h4
      refine Eq.trans h4 (Finset.sum_eq_zero fun β hβ => ?_)
      rw [hD β hβ, mul_zero])
  have z : ∀ α, (0 : approximate_eigen_valuation s N (AlgebraicClosure K)).coeff α = 0 := fun _ => by simp
  refine ⟨p, τ, g, I, h1, hg, fun D => (h2 D).trans ⟨fun h => ?_, fun h α _ => ?_⟩⟩
  · refine MvPolynomial.ext _ _ fun α => (co_intertwining D α).trans (Eq.trans ?_ (z α).symm)
    by_cases hα : α ∈ (matrix_substitution_polynomial g.val F').support
    · exact h α hα
    · rw [notMem_support_iff.1 hα, map_zero]
  · rw [← co_intertwining, h, z]

end ideal_saturation_main_theorems
