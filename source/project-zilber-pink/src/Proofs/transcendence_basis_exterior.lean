module
public import Proofs.transcendence_weight_valuation

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

namespace transcendence_basis_data_gaussian_theta_transformations

variable {g : ℕ} {L K : Type} [Field L] [Field K] [Algebra L K]

def smul (m : transcendence_basis_data_gaussian_theta_transformations L K g) (c : L) (hc : c ≠ 0) : transcendence_basis_data_gaussian_theta_transformations L K g where
  ring := m.ring
  fg_property := m.fg_property
  isFractionRing := m.isFractionRing
  coord := m.coord
  isTranscendenceBasis := m.isTranscendenceBasis
  coeff := algebraMap L m.ring c * m.coeff
  coeff_ne_zero := by
    refine mul_ne_zero ?_ m.coeff_ne_zero
    intro h
    apply hc
    have h' := congrArg (fun x : m.ring => (x : K)) h
    simpa using h'

def four_point_cayley_matrix (m : transcendence_basis_data_gaussian_theta_transformations L K g) : ⋀[K]^g Ω[K⁄L] :=
  (m.coeff : K) • exteriorPower.ιMulti K g fun j => KaehlerDifferential.D L K (m.coord j : K)

def same_exterior_form (m m' : transcendence_basis_data_gaussian_theta_transformations L K g) : Prop := m.four_point_cayley_matrix = m'.four_point_cayley_matrix

end transcendence_basis_data_gaussian_theta_transformations

namespace transcendence_basis_data_gaussian_theta_transformations

variable {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] (m : transcendence_basis_data_gaussian_theta_transformations L K g)

open IsDedekindDomain NumberField

def height_one_spectrum_valuation_set {L' K' : Type} [Field L'] [NumberField L'] [Algebra L L'] [Field K'] [Algebra L K']
    [Algebra L' K'] [Algebra K K'] (w : HeightOneSpectrum (𝓞 L)) (w' : HeightOneSpectrum (𝓞 L')) :
    Set ℝ :=
  {s : ℝ | ∃ O : ValuationSubring K', (∀ c : L', algebraMap L' K' c ∈ O ↔ w'.valuation L' c ≤ 1) ∧
    (∀ a : K', ∃ k : ℕ, algebraMap L K' ((Ideal.absNorm w.asIdeal : L) ^ k) * a ∈ O) ∧
    (m.height_value_set w w' O).Nonempty ∧ BddBelow (m.height_value_set w w' O) ∧ s = sInf (m.height_value_set w w' O)}

end transcendence_basis_data_gaussian_theta_transformations

end bounded_height_framework.gaussian_theta_transformations
