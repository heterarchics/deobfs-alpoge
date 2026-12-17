module
public import Proofs.kahler_differential_nonvanishing

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open NumberField IsDedekindDomain

namespace transcendence_basis_data_gaussian_theta_transformations

variable {g : ℕ} {L K : Type} [Field L] [Field K] [Algebra L K]

private theorem product_map_injective_height_embedding_weight :
    Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L K K)
      (IsScalarTower.toAlgHom L L K)) := by
  have h : Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L K K)
      (IsScalarTower.toAlgHom L L K) = (Algebra.TensorProduct.rid L L K).toAlgHom :=
    Algebra.TensorProduct.ext' fun a b => by
      simp [Algebra.TensorProduct.productMap_apply_tmul, Algebra.smul_def, mul_comm]
  rw [h]
  exact (Algebra.TensorProduct.rid L L K).injective

private theorem adjoin_range_algebraMap_eq_top :
    IntermediateField.adjoin L (Set.range (algebraMap K K)) = ⊤ := by
  simp [Algebra.algebraMap_self, IntermediateField.adjoin_univ]

variable [NumberField L]

private theorem height_one_spectrum_reflexive (w : HeightOneSpectrum (𝓞 L)) : compatible_valuations w w :=
  fun _ => Iff.rfl

theorem holds_height_embedding_weight : implies_height_upper_bound (g := g) := by
  intro L K _ _ _ _ m hU
  obtain ⟨c, hc, h_det_bound⟩ := hU
  refine ⟨c, hc, fun w => ?_⟩
  have hsup : (⨆ (O : ValuationSubring K)
      (_ : ∀ c' : L, algebraMap L K c' ∈ O ↔ w.valuation L c' ≤ 1)
      (_ : ∀ a : K, ∃ k : ℕ, algebraMap L K ((Ideal.absNorm w.asIdeal : L) ^ k) * a ∈ O),
      sInf ((fun t : ℝ => (t : EReal)) '' m.height_value_set (L' := L) (K' := K) w w O)) ≤
      ((local_height_contribution_gaussian_theta_transformations w w c : ℝ) : EReal) := by
    refine iSup₂_le fun O hO => iSup_le fun _ => sInf_le ⟨local_height_contribution_gaussian_theta_transformations w w c, ?_, rfl⟩
    refine ⟨c, hc, ?_, rfl⟩
    exact h_det_bound L K w O fun c' h => (hO c').2 h
  unfold global_height_at_place
  refine le_trans ?_ hsup
  refine iInf_le_of_le L (iInf_le_of_le inferInstance (iInf_le_of_le inferInstance
    (iInf_le_of_le (Algebra.id L) (iInf_le_of_le K (iInf_le_of_le inferInstance
    (iInf_le_of_le inferInstance (iInf_le_of_le inferInstance (iInf_le_of_le (Algebra.id K)
    (iInf_le_of_le inferInstance (iInf_le_of_le inferInstance (iInf_le_of_le w
    (iInf_le_of_le product_map_injective_height_embedding_weight (iInf_le_of_le adjoin_range_algebraMap_eq_top
    (iInf_le_of_le (height_one_spectrum_reflexive w) le_rfl))))))))))))))

end transcendence_basis_data_gaussian_theta_transformations

end bounded_height_framework_2.gaussian_theta_transformations
