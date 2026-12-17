import Proofs.fast_growing_dominance

section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding
open MvPolynomial

structure alg_indep_data_algebraic_independence_bounding : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  τ : Type
  [fintype : Fintype τ]
  y : τ → K
  indep : AlgebraicIndependent ℚ y

attribute [instance] alg_indep_data_algebraic_independence_bounding.field alg_indep_data_algebraic_independence_bounding.charZero alg_indep_data_algebraic_independence_bounding.fintype

def alg_indep_data_algebraic_independence_bounding.good_tuple_structure_truncated_gauge_approximation (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) {ι : Type} [Fintype ι] (w : ι → E.K) : Prop :=
  Fintype.card E.τ ≤ g ∧ Fintype.card ι ≤ g ∧ ∀ l, bounded_dependence_with_constant g E.y (w l)

abbrev gen {ι K : Type} [Field K] [CharZero K] (w : ι → K) : IntermediateField ℚ K :=
  IntermediateField.adjoin ℚ (Set.range w)

namespace size_parameter_class
variable (G : ℕ → ℕ)

def inverse_and_integer_relation_preservation : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) (a b : E.K), bounded_dependence_with_constant g E.y a → bounded_dependence_with_constant g E.y b →
  bounded_dependence_with_constant (G g) E.y (a + b) ∧ bounded_dependence_with_constant (G g) E.y (a * b) ∧ bounded_dependence_with_constant (G g) E.y (-a) ∧
      bounded_dependence_with_constant (G g) E.y a⁻¹ ∧
    (∀ i, bounded_dependence_with_constant (G g) E.y (E.y i)) ∧ ∀ m : ℤ, m.natAbs ≤ 2 ^ g → bounded_dependence_with_constant (G g) E.y (m : E.K)

def number_field_p_adic_transfer : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) (ι : Type),
  (∀ (w : ι → E.K) (x : E.K), (∀ l, bounded_dependence_with_constant g E.y (w l)) → bounded_rational_expression g w x →
      bounded_dependence_with_constant (G g) E.y x) ∧
  ∀ [Fintype ι] [DecidableEq ι] (M : Matrix ι ι E.K), Fintype.card ι ≤ g →
      (∀ i j, bounded_dependence_with_constant g E.y (M i j)) →
    bounded_dependence_with_constant (G g) E.y M.det

def non_indep_bounded_is_small : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) (ι : Type) [Fintype ι] (z : ι → E.K), E.good_tuple_structure_truncated_gauge_approximation g z →
  ¬ AlgebraicIndependent ℚ z → bounded_algebraic_dependence (G g) z

def partial_derivatives_and_aeval_injectivity : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K)
    (z : ι → E.K),
  E.good_tuple_structure_truncated_gauge_approximation g c → E.good_tuple_structure_truncated_gauge_approximation g z → ¬ AlgebraicIndependent (gen c) z → ∃ P : MvPolynomial (γ ⊕ ι) ℤ,
      main_estimates_and_descent (G g) P ∧
    aeval (Sum.elim c z) P = 0 ∧ ∃ i, aeval (Sum.elim c z) (pderiv (.inr i) P) ≠ 0

def cramer_rule_determinant : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) (L : IntermediateField ℚ E.K) (μ ι : Type) [Fintype ι]
    (A : μ → ι → E.K)
  (b : μ → E.K), Fintype.card ι ≤ g → (∀ m, (b m ∈ L ∧ bounded_dependence_with_constant g E.y (b m)) ∧ ∀ j, A m j ∈ L ∧
      bounded_dependence_with_constant g E.y (A m j)) →
  (∃ c : ι → E.K, ∀ m, ∑ j, A m j * c j = b m) →
    ∃ c : ι → E.K, (∀ j, c j ∈ L ∧ bounded_dependence_with_constant (G g) E.y (c j)) ∧ ∀ m, ∑ j, A m j * c j = b m

def Quot : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K) (x : E.K), E.good_tuple_structure_truncated_gauge_approximation g w →
  bounded_dependence_with_constant g E.y x → x ∈ gen w → bounded_rational_expression (G g) w x

def Span : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K)
    (z : ι → E.K) (x : E.K),
  E.good_tuple_structure_truncated_gauge_approximation g c → E.good_tuple_structure_truncated_gauge_approximation g z → bounded_dependence_with_constant g E.y x → x ∈ Submodule.span (gen c) (Set.range z) →
    ∃ a : ι → E.K, (∀ j, a j ∈ gen c ∧ bounded_dependence_with_constant (G g) E.y (a j)) ∧ x = ∑ j, a j * z j

def finite_dg_structure : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) (x : E.K), bounded_dependence_with_constant g E.y x → ∃ P :
    MvPolynomial (Option E.τ) ℤ,
  main_estimates_and_descent (G g) P ∧ aeval (fun o : Option E.τ => o.elim x E.y) P = 0 ∧
    aeval (fun o : Option E.τ => o.elim x E.y) (pderiv none P) ≠ 0

def derivation_preserves_height_bound_bounded_complexity_framework : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) (D : Derivation ℚ E.K E.K) (x : E.K),
    E.good_tuple_structure_truncated_gauge_approximation g (fun i => D (E.y i)) →
  bounded_dependence_with_constant g E.y x → bounded_dependence_with_constant (G g) E.y (D x)

def specialization_nonvanishing_transfer : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) (ι : Type) (w : ι → E.K) (T : E.τ → ι)
    (h : MvPolynomial ι ℤ), w ∘ T = E.y →
  (∀ l, bounded_dependence_with_constant g E.y (w l)) → main_estimates_and_descent g h → aeval w h ≠ 0 → ∃ H : MvPolynomial E.τ ℤ, H ≠ 0 ∧
      main_estimates_and_descent (G g) H ∧
    ∀ (F : Type) [Field F] (w' : ι → F), zero_preserving_map w w' → aeval w' h = 0 → aeval (w' ∘ T) H = 0

def nondegenerate_derivative_condition : Prop := ∀ (g : ℕ) (ι F : Type) [Fintype ι] [Field F] [CharZero F] (T : Finset ι)
  (ρ : ι → MvPolynomial ι ℤ) (x : ι → F), Fintype.card ι ≤ g → (∀ i ∉ T, main_estimates_and_descent g (ρ i)) →
      independent_extension_on_complement T ρ x →
    ∀ l, bounded_dependence_with_constant (G g) (fun t : T => x t) (x l)

def Integral : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K)
    (z : ι → E.K)
  (x : E.K), E.good_tuple_structure_truncated_gauge_approximation g c → E.good_tuple_structure_truncated_gauge_approximation g z → bounded_dependence_with_constant g E.y x →
      IsIntegral (Algebra.adjoin (gen c) (Set.range z)) x →
    ∃ W : Polynomial (MvPolynomial ι (gen c)), W.Monic ∧ W.natDegree ≤ G g ∧
      (∀ k, (W.coeff k).totalDegree ≤ G g ∧ ∀ a, bounded_dependence_with_constant (G g) E.y ((W.coeff k).coeff a : E.K)) ∧
      W.eval₂ (aeval z).toRingHom x = 0

def aeval_ring_hom_localization : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K)
    (w : ι → E.K),
  E.good_tuple_structure_truncated_gauge_approximation g c → E.good_tuple_structure_truncated_gauge_approximation g w → (∀ l, IsAlgebraic (gen c) (w l)) → ∃ ϑ ∈ gen w, bounded_dependence_with_constant (G g) E.y ϑ ∧
    IsAlgebraic (gen c) ϑ ∧ (minpoly (gen c) ϑ).natDegree ≤ G g ∧ ∀ l,
        w l ∈ IntermediateField.adjoin (gen c) {ϑ}

def entropy_admissibility : Prop := inverse_and_integer_relation_preservation G ∧ number_field_p_adic_transfer G ∧ non_indep_bounded_is_small G ∧ partial_derivatives_and_aeval_injectivity G ∧ Quot G ∧ Span G ∧
    finite_dg_structure G ∧ derivation_preserves_height_bound_bounded_complexity_framework G ∧
  specialization_nonvanishing_transfer G ∧ nondegenerate_derivative_condition G ∧ Integral G ∧ aeval_ring_hom_localization G

end size_parameter_class
end bounded_height_framework.V.algebraic_independence_bounding
