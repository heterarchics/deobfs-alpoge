import Proofs.dual_valuation_props
import Proofs.domain_integrality
import Proofs.krull_dim_transcendence_2
import Proofs.ramification_finiteness
import Proofs.tangent_space_surjectivity

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.Dual
open NumberField IsDedekindDomain

namespace choice_admissibility

theorem trivial_dim_vanishing (K : IntermediateField ℚ dual_algebraic_closure_Q) (A : geometrically_integral_proper_over_spec K)
    (hd : A.dim = 0) : A.is_abelian_variety := by
  obtain ⟨c⟩ := kz_exponential_property.kz_exponential_property_holds K ⟨A.toOver, A.grp, A.proper, A.integral⟩
  have : Algebra.IsAlgebraic ℚ dual_algebraic_closure_Q := AlgebraicClosure.isAlgebraic ℚ
  let σ : K →+* ℂ := (IsAlgClosed.lift : dual_algebraic_closure_Q →ₐ[ℚ] ℂ).toRingHom.comp (algebraMap K dual_algebraic_closure_Q)
  obtain ⟨u, hu⟩ := c.exp σ
  have h0 : ∀ v : Fin A.dim → ℂ, v = 0 := fun v ↦ funext fun i ↦ absurd i.2 (by omega)
  have hasFDeriv_im_of_hasDerivAt : (Complex.I • (1 : Matrix (Fin A.dim) (Fin A.dim) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  refine ⟨σ, Complex.I • 1, ⟨Matrix.isSymm_one.smul _, hasFDeriv_im_of_hasDerivAt ▸ Matrix.PosDef.one⟩, c.U, c.t, u, 1,
    ⟨hu.1, hu.2, hu.3, hu.4⟩, by simp, fun v ↦ ⟨fun _ ↦ ⟨0, (h0 _).trans (h0 _).symm⟩, fun _ ↦ ?_⟩⟩
  rw [h0 v, Matrix.mulVec_zero]
  exact u.map_zero

theorem zero_dim_algebra_map_surjective {F : Type} [Field F] (A : geometrically_integral_proper_over_spec F)
    (hd : A.dim = 0) : Function.Surjective (algebraMap F A.functionField_abelian_scheme_morphisms) := by
  have h := main_krull_dim_trdeg_theorem F A
  rw [hd, Nat.cast_zero, nonpos_iff_eq_zero, trdeg_eq_zero_iff] at h
  exact fun x ↦ integrality_range_property_theorem F A x (h.isAlgebraic x).isIntegral

theorem finite_exceptional_height_one_spectrum (K : IntermediateField ℚ dual_algebraic_closure_Q) [NumberField K] (A : geometrically_integral_proper_over_spec K) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)), ∀ w ∉ S, A.galois_triviality_on_torsion w := by
  obtain ⟨-, S, good⟩ := matrix_quadratic_forms.ramification_finiteness_proved K ⟨A.toOver, A.grp, A.proper, A.integral⟩
  exact ⟨S, fun w hw γ hγ ⟨p, _, e, above, inertia⟩ m P hm hP ↦
    good w hw ⟨γ.toRingEquiv, fun z hz ↦ hγ ⟨z, hz⟩⟩ ⟨⟨p, e, above⟩, fun z hz ↦ by simpa using inertia z hz⟩ m P
      (by simpa [galois_stabilizer_spec.derivation_structure_standard_etale_charts] using hm) hP⟩

end choice_admissibility

theorem dual_algebraic_independence_valuation_transfer : dual_valuation_transfer_consequence := by
  intro K _ A
  exact ⟨fun hd ↦ ⟨choice_admissibility.trivial_dim_vanishing K A hd,
    choice_admissibility.zero_dim_algebra_map_surjective A hd⟩, choice_admissibility.finite_exceptional_height_one_spectrum K A⟩

end bounded_height_framework.gaussian_theta_transformations.Dual
