module
public import Proofs.power_bound_function
public import Proofs.derivation_basis_jacobian
public import Proofs.aeval_option_substitution

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivations_and_power_series_independence
open NumberField Height Module MvPolynomial

namespace algebraic_independence_bounding
open bounded_height_framework.V.algebraic_independence_bounding

variable {r : ℕ} {B : Finset (Fin (r + 1))}

abbrev variable_index_type_extension_existence_and_growth_bounds (r : ℕ) (B : Finset (Fin (r + 1))) : Type :=
  Unit ⊕ Fin (r + 1) ⊕ (Fin (r + 1) × B) ⊕ (Fin (r + 1) × B) ⊕ B

def variable_index_type_extension_existence_and_growth_bounds.root_element : variable_index_type_extension_existence_and_growth_bounds r B := Sum.inl ()

def variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image (l : Fin (r + 1)) : variable_index_type_extension_existence_and_growth_bounds r B := Sum.inr (Sum.inl l)

def variable_index_type_extension_existence_and_growth_bounds.derivation_quotient_rule_derivation_quotient_extension (l : Fin (r + 1)) (b : B) : variable_index_type_extension_existence_and_growth_bounds r B := Sum.inr (Sum.inr (Sum.inl (l, b)))

def variable_index_type_extension_existence_and_growth_bounds.shift (l : Fin (r + 1)) (b : B) : variable_index_type_extension_existence_and_growth_bounds r B :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inl (l, b))))

def variable_index_type_extension_existence_and_growth_bounds.variable_index_exponent (b : B) : variable_index_type_extension_existence_and_growth_bounds r B := Sum.inr (Sum.inr (Sum.inr (Sum.inr b)))

def rename_to_expanded_vars_extension_existence_and_growth_bounds (q : MvPolynomial (Option (Fin (r + 1))) ℤ) : MvPolynomial (variable_index_type_extension_existence_and_growth_bounds r B) ℤ :=
  rename (fun o : Option (Fin (r + 1)) => o.elim variable_index_type_extension_existence_and_growth_bounds.root_element variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image) q

theorem card_variable_index_type :
    Fintype.card (variable_index_type_extension_existence_and_growth_bounds r B) =
      1 + (r + 1 + ((r + 1) * B.card + ((r + 1) * B.card + B.card))) := by
  simp [variable_index_type_extension_existence_and_growth_bounds, Fintype.card_sum, Fintype.card_prod]

theorem card_variable_index_type_bounded {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {g : ℕ} (hr : r + 1 ≤ g) :
    Fintype.card (variable_index_type_extension_existence_and_growth_bounds r B) ≤ G g := by
  have hB : B.card ≤ r + 1 := by simpa using B.card_le_univ
  have h3 : (g + 2) ^ 3 ≤ G g := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 g)
  have hm : (r + 1) * B.card ≤ g * g := Nat.mul_le_mul hr (hB.trans hr)
  rw [card_variable_index_type]
  nlinarith

theorem aeval_rename_commutes_extension_existence_and_growth_bounds {A : Type} [CommRing A] (v : variable_index_type_extension_existence_and_growth_bounds r B → A)
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ) :
    aeval v (rename_to_expanded_vars_extension_existence_and_growth_bounds q) = aeval (fun o : Option (Fin (r + 1)) => o.elim (v variable_index_type_extension_existence_and_growth_bounds.root_element)
      fun l => v (variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image l)) q := by
  rw [rename_to_expanded_vars_extension_existence_and_growth_bounds, aeval_rename]
  congr 2
  funext o
  cases o <;> rfl

def system_polynomials_extension_existence_and_growth_bounds (μ : MvPolynomial Unit ℤ) (qs : MvPolynomial (Option (Fin (r + 1))) ℤ) (e : ℕ)
    (o : Fin (r + 1)) : variable_index_type_extension_existence_and_growth_bounds r B → MvPolynomial (variable_index_type_extension_existence_and_growth_bounds r B) ℤ
  | Sum.inl () => rename (fun _ => variable_index_type_extension_existence_and_growth_bounds.root_element) μ
  | Sum.inr (Sum.inl l) => if l = o then X (variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image l) - 1 else 0
  | Sum.inr (Sum.inr (Sum.inl (l, b))) =>
    X (variable_index_type_extension_existence_and_growth_bounds.derivation_quotient_rule_derivation_quotient_extension l b) * X (variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image b.1) - X (variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image l)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (l, b)))) =>
    X (variable_index_type_extension_existence_and_growth_bounds.shift l b) - 1 - X (variable_index_type_extension_existence_and_growth_bounds.derivation_quotient_rule_derivation_quotient_extension l b)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr b))) =>
    X (variable_index_type_extension_existence_and_growth_bounds.variable_index_exponent b) * X (variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image b.1) ^ e - rename_to_expanded_vars_extension_existence_and_growth_bounds qs

def linear_vars_excluding (o : Fin (r + 1)) : Finset (variable_index_type_extension_existence_and_growth_bounds r B) :=
  (Finset.univ.erase o).image variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image

def quotient_mk_xb_eq_one_and_sigma_vanishes {F : Type} [Field F] (t : F) (ζ : Fin (r + 1) → F) (e : ℕ) (σ : F) :
    variable_index_type_extension_existence_and_growth_bounds r B → F
  | Sum.inl () => t
  | Sum.inr (Sum.inl l) => ζ l
  | Sum.inr (Sum.inr (Sum.inl (l, b))) => ζ l / ζ b
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (l, b)))) => 1 + ζ l / ζ b
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr b))) => σ / ζ b ^ e

def iterate_sixteen (G : ℕ → ℕ) (m : ℕ) : ℕ := G^[16] m

end algebraic_independence_bounding

end valuation_height_bounds_3.derivations_and_power_series_independence
