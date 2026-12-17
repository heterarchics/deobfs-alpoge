import Proofs.galois_height_extension

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_approximation_theorem

open Module NumberField special_subvariety_dynamical_conjectures
open scoped Classical

def universally_over_number_fields (p : ∀ (F : Type) [Field F] [NumberField F] [Algebra F dual_algebraic_closure_Q], Prop) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [Algebra F dual_algebraic_closure_Q], p F

section

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

def index_shift_fn (l : FinitePlace F) : ℝ := Real.log (Ideal.absNorm l.maximalIdeal.asIdeal)

variable (F) in
def safe_pair_index : ℝ := Real.log |(discr F : ℝ)|

variable (F) in
structure minkowski_data where
  p : FinitePlace F → ℕ
  π : FinitePlace F → F
  prime : ∀ l, (p l).Prime
  lt : ∀ l : FinitePlace F, l (p l) < 1
  le : ∀ l, Real.log (p l) ≤ index_shift_fn l
  size : ∀ l : FinitePlace F, l (π l) = Real.exp (-index_shift_fn l)
  top : ∀ (l : FinitePlace F) (a : F), l a < 1 → l a ≤ l (π l)

def minkowski_data.restricted_degree (P : minkowski_data F) (l : FinitePlace F) : ℝ := Real.log (l (P.π l / P.p l))

variable [Algebra F dual_algebraic_closure_Q] [Algebra E dual_algebraic_closure_Q]

def weighted_homogeneous_support_condition (v : AbsoluteValue dual_algebraic_closure_Q ℝ) (l : FinitePlace F) : Prop :=
  IsNonarchimedean v ∧ ∃ t : ℝ, 0 < t ∧ ∀ a : F, v (up a) = l a ^ t

structure Std (T : Ext E) : Prop where
  inf : ∀ v, ∃ σ : dual_algebraic_closure_Q →+* ℂ, ∀ a, T.inf v a = ‖σ a‖
  fin : ∀ v, IsNonarchimedean (T.fin v)

variable (F) in
structure equiv_structure (T : Ext E) where
  inf : InfinitePlace E → InfinitePlace F
  fin : FinitePlace E → FinitePlace F
  t : FinitePlace E → ℝ
  pos : ∀ v, 1 ≤ t v
  inf_eq : ∀ v (a : F), T.inf v (up a) = inf v a
  finite_homogeneous_polynomial_vanishing : ∀ v (a : F), T.fin v (up a) = fin v a ^ t v
  fibre : ∀ l, {v | fin v = l}.Finite
  place_bound_2 : ∀ φ : InfinitePlace F → ℝ,
    finrank ℚ F * ∑ v, v.mult * φ (inf v) = finrank ℚ E * ∑ l, l.mult * φ l
  place_sum_scaling_by_degree : ∀ φ : FinitePlace F → ℝ, (Function.support φ).Finite →
    finrank ℚ F * ∑ᶠ v, t v * φ (fin v) = finrank ℚ E * ∑ᶠ l, φ l

end

def standard_extension_exists : Prop := universally_over_number_fields fun E _ _ _ => ∃ T : Ext E, Std T
def standard_extension_alias : Prop := standard_extension_exists

def iterative_approximation_estimates : Prop := universally_over_number_fields fun F _ _ _ => ∀ v : AbsoluteValue dual_algebraic_closure_Q ℝ, IsNonarchimedean v →
  (∃ n : ℕ, n ≠ 0 ∧ v n < 1) → ∃ l : FinitePlace F, weighted_homogeneous_support_condition v l
def nonarchimedean_place_extension_prop : Prop := iterative_approximation_estimates

def eval_polynomial_at_z : Prop := universally_over_number_fields fun F _ _ _ => ∀ v (l : FinitePlace F), weighted_homogeneous_support_condition v l →
  ∃ v' : AbsoluteValue dual_algebraic_closure_Q ℝ, (∀ a : F, v' (up a) = l a) ∧ ∀ a, v' a ≤ 1 ↔ v a ≤ 1
def place_lift_to_absolute_value_alias_prop : Prop := eval_polynomial_at_z

def cone_type : Prop := universally_over_number_fields fun E _ _ _ =>
  (∀ (T : Ext E) (φ : InfinitePlace E → ℝ) (ψ : FinitePlace E → ℝ), ∃ y : AbsoluteValue dual_algebraic_closure_Q ℝ → ℝ,
    (∀ v, y (T.inf v) = φ v) ∧ ∀ v, y (T.fin v) = ψ v) ∧
  (∀ Z : Finset dual_algebraic_closure_Q, ∃ (E' : Type) (_ : Field E') (_ : NumberField E') (_ : Algebra E' dual_algebraic_closure_Q),
    is_rational_over E ≤ is_rational_over E' ∧ ∀ a ∈ Z, is_rational_over E' a) ∧
  (∀ a : dual_algebraic_closure_Q, (∀ γ : dual_algebraic_closure_Q ≃ₐ[E] dual_algebraic_closure_Q, γ a = a) → is_rational_over E a) ∧ 0 ≤ safe_pair_index E ∧
  ∀ n : ℕ, n ≠ 0 → (Function.support fun v : FinitePlace E => Real.log (v n)).Finite ∧
    ∑ᶠ v : FinitePlace E, Real.log (v n) = -(finrank ℚ E * Real.log n)
def extended_scheme_hyperelliptic_implication_prop : Prop := cone_type

def infinite_place_degree_formula : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (φ : InfinitePlace F → ℝ),
    ∑ v : InfinitePlace E, v.mult * φ (v.comap (algebraMap F E)) = finrank F E * ∑ l, l.mult * φ l
def infinite_place_degree_formula_prop : Prop := infinite_place_degree_formula

def finite_place_ramification_formula_main_approximation_theorem_2 : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E],
  ∃ (f : FinitePlace E → FinitePlace F) (t : FinitePlace E → ℕ), (∀ v, 0 < t v) ∧
    (∀ v (a : F), v (algebraMap F E a) = f v a ^ t v) ∧
    ∀ l, ∃ S : Finset (FinitePlace E), (∀ v, v ∈ S ↔ f v = l) ∧ ∑ v ∈ S, t v = finrank F E
def places_restriction_and_local_degree : Prop := finite_place_ramification_formula_main_approximation_theorem_2

def extension_height_bound : Prop := universally_over_number_fields fun F _ _ _ => universally_over_number_fields fun E _ _ _ => ∀ T : Ext E, is_rational_over F ≤ is_rational_over E →
  Nonempty (equiv_structure F T)
def infinite_finite_implies_height_extension_main_approximation_theorem_2 : Prop := infinite_place_degree_formula → finite_place_ramification_formula_main_approximation_theorem_2 → extension_height_bound

def log_height_degree_formula : Prop := universally_over_number_fields fun E _ _ _ => ∀ (ι : Type) [Finite ι] (a : ι → E),
  Height.logHeight a = finrank ℚ E * log_height_with_one fun i => up (a i)
def place_formulas_implies_height_degree_main_approximation_theorem_3 : Prop := infinite_place_degree_formula → finite_place_ramification_formula_main_approximation_theorem_2 → log_height_degree_formula

def height_sum_bound : Prop := universally_over_number_fields fun E _ _ _ => ∀ (T : Ext E) (ι : Type) [Finite ι] (a : ι → dual_algebraic_closure_Q),
  (∀ i, is_rational_over E (a i)) → (a ≠ 0 → (Function.support fun v => Real.log (⨆ i, T.fin v (a i))).Finite ∧
    T.sum_phi (fun v => Real.log (⨆ i, v (a i))) = finrank ℚ E * log_height_with_one a) ∧
  (Function.support fun v => Real.log (max 1 (⨆ i, T.fin v (a i)))).Finite ∧
    T.sum_phi (fun v => Real.log (max 1 (⨆ i, v (a i)))) = finrank ℚ E * ht a
def height_degree_implies_extended_height : Prop := log_height_degree_formula → height_sum_bound

def analytic_inequality : Prop := (∀ (ι κ : Type) [Finite ι] [Finite κ] (a : ι → dual_algebraic_closure_Q) (a' : κ → dual_algebraic_closure_Q),
  (∀ j, a' j = 0 ∨ a' j = 1 ∨ ∃ i, a' j = a i) → 0 ≤ ht a' ∧ ht a' ≤ ht a) ∧
  universally_over_number_fields fun E _ _ _ => ∀ (ι : Type) [Finite ι] (a : ι → E) (i : ι),
    Height.logHeight₁ (a i) ≤ finrank ℚ E * ht fun i => up (a i)
def height_bound_implies_part_condition_main_approximation_theorem_2 : Prop := cone_type → log_height_degree_formula → analytic_inequality

def nonempty_special_object_for_number_fields : Prop := ∀ (F : Type) [Field F] [NumberField F], Nonempty (minkowski_data F)
def alias_nonempty_special_object : Prop := nonempty_special_object_for_number_fields

def valuation_exp_bounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : minkowski_data F),
  (Function.support P.restricted_degree).Finite ∧ ∑ᶠ l, P.restricted_degree l ≤ safe_pair_index F
def alias_support_finite_sum_bounded : Prop := valuation_exp_bounds

def integral_basis_with_place_bound : Prop := ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
  ∃ ω : Basis (Fin (finrank ℚ F)) ℚ F, ∀ i, IsIntegral ℤ (ω i) ∧
    ∀ v : InfinitePlace F, v (ω i) ≤ Real.exp (C * (safe_pair_index F + 1))
def alias_integral_basis_bound : Prop := integral_basis_with_place_bound

def approximation_sequence : Prop := ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
  ∀ (S : Finset (FinitePlace F)) (t : FinitePlace F → F) (Q : ℕ), Q ≠ 0 → (∀ l ∈ S, l (t l) ≤ 1) →
    ∃ z : F, (∀ l : FinitePlace F, l z ≤ 1) ∧ (∀ l ∈ S, l (z - t l) ≤ l Q) ∧
      ∀ v : InfinitePlace F, v z ≤ Q * Real.exp (C * (safe_pair_index F + 1))
def approximation_from_main_hypotheses : Prop := integral_basis_with_place_bound → approximation_sequence

def finite_derivation_data : Prop := ∀ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧ universally_over_number_fields fun F _ _ _ => finrank ℚ F ≤ d → ∀ (ι : Type) [Finite ι]
  (S : Finset (FinitePlace F)) (t : FinitePlace F → ι → F) (κ : FinitePlace F → ℝ),
  (∀ l ∈ S, 0 ≤ κ l ∧ ∀ i, l (t l i) ≤ Real.exp (κ l)) → ∃ z : ι → F,
    (∀ l ∈ S, ∀ i, l (z i - t l i) < Real.exp (-κ l)) ∧
      ht (fun i => up (z i)) ≤ C * (∑ l ∈ S, (κ l + index_shift_fn l) + safe_pair_index F + 1)
def scheme_prop_f : Prop := cone_type → log_height_degree_formula → nonempty_special_object_for_number_fields → approximation_sequence → finite_derivation_data

def Flat : Prop := universally_over_number_fields fun F _ _ _ => ∀ v (l : FinitePlace F), weighted_homogeneous_support_condition v l → ∀ (ι : Type) [Finite ι]
  (x : ι → dual_algebraic_closure_Q), (∀ i, v (x i) ≤ 1) → ∃ (n : ℕ) (β : Fin n → dual_algebraic_closure_Q) (z : Fin n → ι → F), LinearIndependent F β ∧
    (∀ j, v (β j) ≤ 1 ∧ ∀ i, l (z j i) ≤ 1) ∧ ∀ i, x i = ∑ j, β j * up (z j i)
def alias_Flat : Prop := Flat

structure main_hypotheses_bundle_main_approximation_theorem : Prop where
  ext : standard_extension_exists
  restrict : iterative_approximation_estimates
  root : eval_polynomial_at_z
  plain : cone_type
  below : extension_height_bound
  rel : log_height_degree_formula
  sum : height_sum_bound
  part : analytic_inequality
  prime_count_in_range : nonempty_special_object_for_number_fields
  derivative_of_minimal_polynomial : valuation_exp_bounds
  patch : finite_derivation_data
  flat : Flat

end bounded_height_framework.scheme_height_bounds.main_approximation_theorem
