module
public import Proofs.transcendence_wronskian_heights

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_conjectures.Frame
open Polynomial NumberField Height

section Defs
variable {F : Type} [Field F]

def frame_curve_points (N : ℕ) (f : F[X]) : Set (F × F) := {p | p.1 ^ N = f.eval p.2}

def frame_curve_base_domain (N : ℕ) (f : F[X]) : Set F := {t | f.eval t ≠ 0 ∧ ∃ y : F, y ^ N = f.eval t}

def taylor_shifted_polynomial (g : F[X]) : F[X] := taylor (-(g.nextCoeff / (g.natDegree : F))) g

def frame_coefficient_vector (g : F[X]) : Fin (g.natDegree - 1) → F :=
  fun i => (taylor_shifted_polynomial g).coeff (g.natDegree - (i + 2)) ^ (g.natDegree.factorial / (i + 2))

def frame_height [NumberField F] (g : F[X]) : ℝ := logHeight (frame_coefficient_vector g) / (g.natDegree.factorial : ℝ)

def inverse_taylor_reversed (f : F[X]) (t : F) : F[X] := C (f.eval t)⁻¹ * (taylor t f).reverse

def frame_height_of_polynomial_at_point [NumberField F] (f : F[X]) (t : F) : ℝ := frame_height (inverse_taylor_reversed f t)

def frame_sequence_values (f : F[X]) (t y : F) (i : ℕ) : F :=
  if i < f.natDegree then (derivative^[i] f).eval t
  else if i = f.natDegree then t
  else if i = f.natDegree + 1 then t + 1
  else if i = f.natDegree + 2 then 1 + 1 / t
  else 1 + y

def frame_ratio_sequence (N : ℕ) (f : F[X]) (t y : F) (i : ℕ) : F :=
  if i < f.natDegree then (derivative^[i + 1] f).eval t / (derivative^[i] f).eval t
  else if i = f.natDegree then 1 / t
  else if i = f.natDegree + 1 then 1 / (t + 1)
  else if i = f.natDegree + 2 then -1 / (t * (t + 1))
  else (derivative f).eval t / ((N : F) * y ^ (N - 1) * (1 + y))

def frame_matrix_polynomial (M : ℕ) (γ : Matrix (Fin 2) (Fin 2) F) (f : F[X]) : F[X] :=
  ∑ i ∈ Finset.range (M + 1), C (f.coeff i) * (C (γ 0 0) * X + C (γ 0 1)) ^ i * (C (γ 1 0) * X + C (γ 1 1)) ^ (M - i)

end Defs

def degree_preservation_with_transcendental {F : Type} [Field F] [NumberField F] (N : ℕ) (f : F[X]) (w : FinitePlace F) : Prop :=
  (∀ i, w (f.coeff i) ≤ 1) ∧ w (resultant f (derivative f)) = 1 ∧ w ((N * f.natDegree.factorial : ℕ) : F) = 1

def ratio_mod_p (N M : ℕ) : ℝ := 1 - (M : ℝ) / ((N : ℝ) * ((M : ℝ) - 2))

def height_upper_bound_property_with_derivation_valuation (𝒟 : Set ℕ) : Prop := bounded_height_framework.V.height_upper_bound_property_diophantine_approximation_framework_2 𝒟 fun C L => C * (1 + L)

end bounded_height_framework.height_bound_conjectures.Frame
