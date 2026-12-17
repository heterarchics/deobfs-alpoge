module
public import Proofs.kahler_differential_scheme_3
import Proofs.valuation_height_properties

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties

open AlgebraicGeometry NumberField Module IsDedekindDomain

attribute [-instance] V_structure.adjoinRoot_charZero

private lemma aeval_normalized_poly_eq_x_times_x_minus_one {F : Type} [Field F] [Algebra ℚ F] (x : F) :
    MvPolynomial.aeval (fun i : Fin 2 => (![1, x] : Fin 2 → F) i / (![1, x] : Fin 2 → F) 0)
        (cubic_polynomial_kahler_differential_scheme_theory.map (algebraMap (𝓞 ℚ) ℚ)) = x * (x - 1) := by
  simp [cubic_polynomial_kahler_differential_scheme_theory]

private lemma aeval_normalized_poly_eq_x_minus_one_over_x_sq {F : Type} [Field F] [Algebra ℚ F] {x : F} (hx : x ≠ 0) :
    MvPolynomial.aeval (fun i : Fin 2 => (![1, x] : Fin 2 → F) i / (![1, x] : Fin 2 → F) 1)
        (cubic_polynomial_kahler_differential_scheme_theory.map (algebraMap (𝓞 ℚ) ℚ)) = (x - 1) / x ^ 2 := by
  simp [cubic_polynomial_kahler_differential_scheme_theory]
  field_simp

private lemma valuation_not_one_at_x_or_x_minus_one
    (boolean_component_weight : instance_kahler_differential_scheme_theory_2.ideal_sheaf_polynomial_vanishing vanishing_ideal_sheaf_data cubic_polynomial_kahler_differential_scheme_theory)
    {F : Type} [Field F] [NumberField F] [Algebra ℚ F] {x : F} (hx : x ≠ 0)
    {w : HeightOneSpectrum (𝓞 F)}
    (hw : instance_kahler_differential_scheme_theory_2.valuation_polynomial_condition vanishing_ideal_sheaf_data ![1, x] w) :
    w.valuation F x ≠ 1 ∨ w.valuation F (x - 1) ≠ 1 := by
  obtain ⟨b, -, -, hlt⟩ := hw cubic_polynomial_kahler_differential_scheme_theory boolean_component_weight
  by_contra! kernel_nonzero
  obtain ⟨h1, h2⟩ := kernel_nonzero
  change Fin 2 at b
  fin_cases b
  · have e := aeval_normalized_poly_eq_x_times_x_minus_one (F := F) x
    erw [e] at hlt
    rw [map_mul, h1, h2, mul_one] at hlt
    exact lt_irrefl _ hlt
  · have e := aeval_normalized_poly_eq_x_minus_one_over_x_sq (F := F) hx
    erw [e] at hlt
    rw [map_div₀, map_pow, h1, h2, one_pow, div_one] at hlt
    exact lt_irrefl _ hlt

private lemma tsum_finsupp_monotone_subset {α : Type*} {p q : α → Prop} {f : α → ℝ}
    (hf : ∀ a, 0 ≤ f a) (hq : {a | q a}.Finite) (h : ∀ a, p a → q a) :
    (∑ᶠ (a : α) (_ : p a), f a) ≤ ∑ᶠ (a : α) (_ : q a), f a := by
  have hp : {a | p a}.Finite := hq.subset fun a ha => h a ha
  change (∑ᶠ (a : α) (_ : a ∈ {a | p a}), f a) ≤ ∑ᶠ (a : α) (_ : a ∈ {a | q a}), f a
  rw [finsum_mem_eq_finite_toFinset_sum f hp, finsum_mem_eq_finite_toFinset_sum f hq]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun a ha => hq.mem_toFinset.2 (h a (hp.mem_toFinset.1 ha))) fun a _ _ => hf a

theorem implies_valuation_bound_kahler_differential_scheme_theory_3 : implies_valuation_bound_kahler_differential_scheme_theory_2 := by
  classical
  intro boolean_component_weight F _ _ inst x hx0 hx1
  have j_inv_variant_div : x - 1 ≠ 0 := sub_ne_zero.2 hx1
  have hS : {v : HeightOneSpectrum (𝓞 F) |
      v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1}.Finite := by
    refine (valuation_height_bounds_4.support_finset x ∪ valuation_height_bounds_4.support_finset (x - 1)).finite_toSet.subset ?_
    intro v hv'
    rcases hv' with h | h
    · exact Finset.mem_union_left _ ((valuation_height_bounds_4.mem_support_iff_valuation_ne_one hx0).2 h)
    · exact Finset.mem_union_right _ ((valuation_height_bounds_4.mem_support_iff_valuation_ne_one j_inv_variant_div).2 h)
  have hsum := tsum_finsupp_monotone_subset (f := fun v : HeightOneSpectrum (𝓞 F) =>
      Real.log (Ideal.absNorm v.asIdeal : ℝ)) (fun _ => Real.log_natCast_nonneg _) hS
      (p := fun w => instance_kahler_differential_scheme_theory_2.valuation_polynomial_condition vanishing_ideal_sheaf_data ![1, x] w)
      fun w hw => valuation_not_one_at_x_or_x_minus_one boolean_component_weight hx0 hw
  obtain rfl : inst = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  unfold V_structure.normalized_height_sum diophantine_approximation_height_bounds.normalized_varying_places_height
  exact div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)

end bounded_height_framework.V.extended_scheme_height_properties
