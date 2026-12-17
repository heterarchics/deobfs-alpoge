module
public import Proofs.bounded_integral_presentation
public import Proofs.poly_coefficient_norms
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.bounded_integral_presentation.Order
open MvPolynomial bounded_height_framework_2.V.primcodable_structure

section section_main_3
variable {σ : Type}

theorem poly_degree_monotone_algebraic_independence_bounding {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : bounded_height_number_field_conditions g P) (hg : g ≤ g') : bounded_height_number_field_conditions g' P :=
  (bounded_poly_closure_properties_holds σ σ g g' P P).1 hg h

theorem coeff_bound_variable_coefficient_bound_shift (i : σ) : bounded_height_number_field_conditions 1 (X i : MvPolynomial σ ℤ) := (bounded_poly_closure_properties_holds σ σ 0 0 0 0).2.2.1 i

theorem one_has_property (g : ℕ) : bounded_height_number_field_conditions g (1 : MvPolynomial σ ℤ) := by
  rw [← C_1]; exact (bounded_poly_closure_properties_holds σ σ g 0 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)

theorem degree_pderiv {g : ℕ} {P : MvPolynomial σ ℤ} (h : bounded_height_number_field_conditions g P) (i : σ) :
    bounded_height_number_field_conditions (2 * g) (pderiv i P) :=
  (bounded_poly_closure_properties_holds σ σ g 0 P 0).2.2.2.2.2.2.2.2.1 h i

theorem order_bound_sum {α : Type} {g : ℕ} (s : Finset α) (f : α → MvPolynomial σ ℤ) (h : ∀ i ∈ s, bounded_height_number_field_conditions g (f i)) :
    bounded_height_number_field_conditions (g + s.card) (∑ i ∈ s, f i) :=
  ((bounded_poly_closure_properties_holds σ α g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).1

theorem order_bound_sum_variables {ι : Type} [Fintype ι] {g : ℕ} (hg : 1 ≤ g) :
    bounded_height_number_field_conditions (g + Fintype.card ι) (∑ i, X i : MvPolynomial ι ℤ) :=
  order_bound_sum _ _ fun i _ => poly_degree_monotone_algebraic_independence_bounding (coeff_bound_variable_coefficient_bound_shift i) hg

theorem divisibility_X_pow (i : σ) (k : ℕ) : bounded_height_number_field_conditions k (X i ^ k : MvPolynomial σ ℤ) := by
  simpa using (bounded_poly_closure_properties_holds σ σ 1 0 (X i) 0).2.2.2.2.2.2.2.1 (coeff_bound_variable_coefficient_bound_shift i) k

end section_main_3

section Elements
variable {G : ℕ → ℕ}

theorem approx_bound_monotone_degree {K τ : Type} [CommRing K] {y : τ → K} {g g' : ℕ} {x : K} (h : bounded_dependence_with_constant g y x)
    (hg : g ≤ g') : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, h0, hb, he⟩ := h
  exact ⟨H, h0, poly_degree_monotone_algebraic_independence_bounding hb hg, he⟩

theorem degree_bound_aeval_2 (hR : size_bound_class.number_field_p_adic_transfer G) (E : alg_indep_data_algebraic_independence_bounding) {g : ℕ} {ι : Type} {w : ι → E.K}
    (hw : ∀ l, bounded_dependence_with_constant g E.y (w l)) {P : MvPolynomial ι ℤ} (hP : bounded_height_number_field_conditions g P) :
    bounded_dependence_with_constant (G g) E.y (aeval w P) :=
  (hR E g ι).1 w _ hw ⟨P, 1, hP, one_has_property g, by simp, by simp⟩

theorem approximation_finite_sum (hR : size_bound_class.number_field_p_adic_transfer G) (E : alg_indep_data_algebraic_independence_bounding) {g : ℕ} {ι : Type} [Fintype ι] {w : ι → E.K}
    (hw : ∀ l, bounded_dependence_with_constant g E.y (w l)) (hg : 1 ≤ g) : bounded_dependence_with_constant (G (g + Fintype.card ι)) E.y (∑ l, w l) := by
  have h := degree_bound_aeval_2 hR E (fun l => approx_bound_monotone_degree (hw l) (Nat.le_add_right g (Fintype.card ι)))
    (order_bound_sum_variables (ι := ι) hg)
  simpa using h

theorem alg_indep_dependent_elem_is_algebraic (E : alg_indep_data_algebraic_independence_bounding) {g : ℕ} {x : E.K} (h : bounded_dependence_with_constant g E.y x) :
    IsAlgebraic (gen E.y) x := by
  obtain ⟨H, h0, -, he⟩ := h
  have not_indep_x : ¬ AlgebraicIndependent ℚ (fun o : Option E.τ => o.elim x E.y) := fun hi => by
    have h1 := hi.eq_zero_of_aeval_eq_zero (map (algebraMap ℤ ℚ) H) (by rw [aeval_map_algebraMap]; exact he)
    exact h0 (map_injective _ (algebraMap ℤ ℚ).injective_int (by simpa using h1))
  have halg : IsAlgebraic (Algebra.adjoin ℚ (Set.range E.y)) x := by
    by_contra hx
    exact not_indep_x (AlgebraicIndependent.option_iff.mpr ⟨E.indep, hx⟩)
  exact halg.tower_top_of_subalgebra_le (IntermediateField.algebra_adjoin_le_adjoin ℚ (Set.range E.y))

end Elements

end bounded_height_framework_2.bounded_integral_presentation.Order
