module
public import Proofs.valuation_wronskian_properties

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness.transcendence_basis_filtration_degree
open bounded_height_framework.distance_completeness bounded_height_framework.distance_completeness.proper_integral_group_object_etale_derivations_galois_spectrum bounded_height_framework.V Module

variable {k : Type} [Field k] {V : proper_integral_group_object_etale_derivations_galois_spectrum k}

variable [NumberField k]

theorem is_transcendence_basis_transcendence_basis_filtration_degree (hD : dual_basis_prop) {q s : ℕ} (𝒜 : V.covering_data_divisor_valuation_covering_data q s) : IsTranscendenceBasis k 𝒜.τ := by
  have h1 : AlgebraicIndependent ℚ 𝒜.τ := 𝒜.independent
  have hQ : IsTranscendenceBasis ℚ 𝒜.τ := by
    refine h1.isTranscendenceBasis_iff_isAlgebraic.mpr ⟨fun f => ?_⟩
    by_contra hf
    have hind := (h1.option_iff_transcendental f).mpr hf
    obtain ⟨H, h_alg_indep_apply, -, hH⟩ := ((hD k V 𝒜.τ h1).1 f).choose_spec
    apply h_alg_indep_apply
    apply MvPolynomial.map_injective (algebraMap ℤ ℚ) (RingHom.injective_int _)
    rw [map_zero]
    apply hind
    rw [map_zero, MvPolynomial.aeval_map_algebraMap]
    exact hH
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ k).mp hQ

theorem gen_is_finite_gen {q s : ℕ} (𝒜 : V.covering_data_divisor_valuation_covering_data q s) : (⊤ : IntermediateField k V.K).FG := by
  have hle : IntermediateField.adjoin ℚ (Set.range (𝒜.t 0)) ≤
      (IntermediateField.adjoin k (Set.range (𝒜.t 0))).restrictScalars ℚ :=
    IntermediateField.adjoin_le_iff.mpr (IntermediateField.subset_adjoin k _)
  have htop : IntermediateField.adjoin k (Set.range (𝒜.t 0)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ IntermediateField.adjoin ℚ (Set.range (𝒜.t 0)) := by
      rw [show IntermediateField.adjoin ℚ (Set.range (𝒜.t 0)) = ⊤ from 𝒜.unit_ratio_nonvanishing]
      trivial
    exact hle hx
  exact IntermediateField.fg_def.mpr ⟨_, Set.finite_range _, htop⟩

end bounded_height_framework.distance_completeness.transcendence_basis_filtration_degree
