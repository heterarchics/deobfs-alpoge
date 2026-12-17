module
public import Proofs.cross_ratio_height_forms

@[expose] public section

noncomputable section

namespace bounded_height_framework.height_conjectures_and_cross_ratio

open NumberField Height IsDedekindDomain Real Module MvPolynomial

namespace homogeneous_form_data

variable {F : Type} [Field F] {δ : ℕ} (f : homogeneous_form_data F δ)

def basis_enum (e : Fin 2) (a : ℕ) : F := (f.form e).coeff (Finsupp.single 0 a + Finsupp.single 1 (δ - a))

def coeff_pair_indexed (p : Fin 2 × Fin (δ + 1)) : F := f.basis_enum p.1 p.2

def circulant_like_matrix : Matrix (Fin 2 × Fin δ) (Fin 2 × Fin δ) F := fun r c =>
  if (r.2 : ℕ) ≤ (c.2 : ℕ) + δ * (c.1 : ℕ) ∧ (c.2 : ℕ) + δ * (c.1 : ℕ) ≤ δ + r.2 then
    f.basis_enum r.1 (δ + r.2 - ((c.2 : ℕ) + δ * (c.1 : ℕ)))
  else 0

def matrix_determinant_form_lift_and_degenerate_orbits : F := f.circulant_like_matrix.det

def iterated_polynomial_substitution_resultant_iteration : ℕ → Fin 2 → MvPolynomial (Fin 2) F
  | 0 => X
  | i + 1 => fun e => bind₁ (iterated_polynomial_substitution_resultant_iteration i) (f.form e)

def product_of_powered_iterated_polynomials (j : ℕ) (a : Fin j → Fin δ) : MvPolynomial (Fin 2) F :=
  ∏ i : Fin j, f.iterated_polynomial_substitution_resultant_iteration i 0 ^ (a i : ℕ) * f.iterated_polynomial_substitution_resultant_iteration i 1 ^ (δ - 1 - a i)

def nonarchimedean_absolute_value_condition (v : AbsoluteValue F ℝ) : Prop :=
  IsNonarchimedean v ∧ v f.matrix_determinant_form_lift_and_degenerate_orbits = (⨆ p, v (f.coeff_pair_indexed p)) ^ (2 * δ)

end homogeneous_form_data

def gauss_norm_of_polynomial {F : Type} [Field F] {σ : Type} (P : MvPolynomial σ F) (v : AbsoluteValue F ℝ) : ℝ :=
  ⨆ s : P.support, v (P.coeff s)

end bounded_height_framework.height_conjectures_and_cross_ratio
