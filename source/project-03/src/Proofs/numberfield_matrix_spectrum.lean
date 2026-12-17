import Proofs.empty_module_13
import Proofs.ramification_finiteness
import Proofs.integral_points_abelian_variety

namespace matrix_quadratic_forms

open bounded_height_framework.gaussian_theta_transformations NumberField IsDedekindDomain

theorem existence_numberfield_matrix_spectrum (g : ℕ) : ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField K)
    (A : geometrically_integral_proper_over_spec K) (σ : K →+* ℂ) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ) (S : Finset (HeightOneSpectrum (𝓞 K))),
    A.dim = g ∧ symmetric_positive_definite_imag Ω ∧ A.has_periodicity_condition σ Ω ∧ ∀ w ∉ S, A.galois_triviality_on_torsion w := by
  obtain ⟨K, _, X, σ, U, t, u, Ω, N, d, x, s, n, k⟩ := integral_points_condition_holds g
  obtain ⟨-, S, good⟩ := ramification_finiteness_proved K X
  refine ⟨K, inferInstance, ⟨X.X, X.grp, X.proper, X.integral⟩, σ, Ω, S, d, s, ⟨U, t, u, N, ⟨x.1, x.2, x.3, x.4⟩, n, k⟩,
    fun w hw γ hγ ⟨p, prime, e, above, inertia⟩ m P hm hP => ?_⟩
  exact good w hw ⟨γ.toRingEquiv, fun z hz => hγ ⟨z, hz⟩⟩ ⟨⟨p, e, above⟩, fun z hz => by simpa using inertia z hz⟩ m P
    (by simpa [galois_stabilizer_spec.derivation_structure_standard_etale_charts] using hm) hP

end matrix_quadratic_forms
