module
public import Proofs.fast_growing_dependence_bounds

@[expose] public section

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

namespace bounded_complexity_framework
variable (G : ℕ → ℕ)

def inverse_and_integer_relation_preservation : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) (a b : E.K), bounded_dependence_with_constant g E.y a → bounded_dependence_with_constant g E.y b →
  bounded_dependence_with_constant (G g) E.y (a + b) ∧ bounded_dependence_with_constant (G g) E.y (a * b) ∧ bounded_dependence_with_constant (G g) E.y (-a) ∧ bounded_dependence_with_constant (G g) E.y a⁻¹ ∧
    (∀ i, bounded_dependence_with_constant (G g) E.y (E.y i)) ∧ ∀ m : ℤ, m.natAbs ≤ 2 ^ g → bounded_dependence_with_constant (G g) E.y (m : E.K)

def number_field_p_adic_transfer : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) (ι : Type),
  (∀ (w : ι → E.K) (x : E.K), (∀ l, bounded_dependence_with_constant g E.y (w l)) → bounded_rational_expression g w x → bounded_dependence_with_constant (G g) E.y x) ∧
  ∀ [Fintype ι] [DecidableEq ι] (M : Matrix ι ι E.K), Fintype.card ι ≤ g → (∀ i j, bounded_dependence_with_constant g E.y (M i j)) →
    bounded_dependence_with_constant (G g) E.y M.det

def noetherian_fiberwise_analysis : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) (ι : Type) [Fintype ι] (z : ι → E.K), E.good_tuple_structure_truncated_gauge_approximation g z →
  Fintype.card E.τ < Fintype.card ι → has_small_degree_annihilator (G g) z

def non_indep_bounded_is_small : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) (ι : Type) [Fintype ι] (z : ι → E.K), E.good_tuple_structure_truncated_gauge_approximation g z →
  ¬ AlgebraicIndependent ℚ z → has_small_degree_annihilator (G g) z

def exists_nonzero_deriv_poly : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (z : ι → E.K),
  E.good_tuple_structure_truncated_gauge_approximation g c → E.good_tuple_structure_truncated_gauge_approximation g z → ¬ AlgebraicIndependent (gen c) z → ∃ P : MvPolynomial (γ ⊕ ι) ℤ, main_estimates_and_descent (G g) P ∧
    aeval (Sum.elim c z) P = 0 ∧ ∃ i, aeval (Sum.elim c z) (pderiv (.inr i) P) ≠ 0

def monic_poly_root_bounded : Prop := ∀ (g : ℕ) (τ : Type) [Fintype τ] (W : Polynomial (MvPolynomial τ ℤ)) (q : MvPolynomial τ ℤ),
  Fintype.card τ ≤ g → W.Monic → bounded_univariate_poly_of_mv g W → W.eval q = 0 → main_estimates_and_descent (G g) q

def mv_poly_content : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) (x : E.K), Fintype.card E.τ ≤ g → x ∈ gen E.y → bounded_dependence_with_constant g E.y x →
  bounded_rational_expression (G g) E.y x

def cramer_rule_determinant : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) (L : IntermediateField ℚ E.K) (μ ι : Type) [Fintype ι] (A : μ → ι → E.K)
  (b : μ → E.K), Fintype.card ι ≤ g → (∀ m, (b m ∈ L ∧ bounded_dependence_with_constant g E.y (b m)) ∧ ∀ j, A m j ∈ L ∧ bounded_dependence_with_constant g E.y (A m j)) →
  (∃ c : ι → E.K, ∀ m, ∑ j, A m j * c j = b m) →
    ∃ c : ι → E.K, (∀ j, c j ∈ L ∧ bounded_dependence_with_constant (G g) E.y (c j)) ∧ ∀ m, ∑ j, A m j * c j = b m

def span_membership_decomposition : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) (L : IntermediateField ℚ E.K) (ι : Type) [Fintype ι] (z : ι → E.K)
  (x : E.K), (∀ i, E.y i ∈ L) → E.good_tuple_structure_truncated_gauge_approximation g z → bounded_dependence_with_constant g E.y x → x ∈ Submodule.span L (Set.range z) →
    ∃ c : ι → E.K, (∀ j, c j ∈ L ∧ bounded_dependence_with_constant (G g) E.y (c j)) ∧ x = ∑ j, c j * z j

def Quot : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K) (x : E.K), E.good_tuple_structure_truncated_gauge_approximation g w →
  bounded_dependence_with_constant g E.y x → x ∈ gen w → bounded_rational_expression (G g) w x

def Span : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (z : ι → E.K) (x : E.K),
  E.good_tuple_structure_truncated_gauge_approximation g c → E.good_tuple_structure_truncated_gauge_approximation g z → bounded_dependence_with_constant g E.y x → x ∈ Submodule.span (gen c) (Set.range z) →
    ∃ a : ι → E.K, (∀ j, a j ∈ gen c ∧ bounded_dependence_with_constant (G g) E.y (a j)) ∧ x = ∑ j, a j * z j

def finite_dg_structure : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) (x : E.K), bounded_dependence_with_constant g E.y x → ∃ P : MvPolynomial (Option E.τ) ℤ,
  main_estimates_and_descent (G g) P ∧ aeval (fun o : Option E.τ => o.elim x E.y) P = 0 ∧
    aeval (fun o : Option E.τ => o.elim x E.y) (pderiv none P) ≠ 0

def derivation_preserves_bound : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) (D : Derivation ℚ E.K E.K) (x : E.K), E.good_tuple_structure_truncated_gauge_approximation g (fun i => D (E.y i)) →
  bounded_dependence_with_constant g E.y x → bounded_dependence_with_constant (G g) E.y (D x)

def polynomial_restriction_existence : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) (ι : Type) (w : ι → E.K) (T : E.τ → ι) (h : MvPolynomial ι ℤ), w ∘ T = E.y →
  (∀ l, bounded_dependence_with_constant g E.y (w l)) → main_estimates_and_descent g h → aeval w h ≠ 0 → ∃ H : MvPolynomial E.τ ℤ, H ≠ 0 ∧ main_estimates_and_descent (G g) H ∧
    ∀ (F : Type) [Field F] (w' : ι → F), zero_preserving_map w w' → aeval w' h = 0 → aeval (w' ∘ T) H = 0

def bounded_degree_polynomial_transfer : Prop := ∀ (g : ℕ) (ι : Type) [Fintype ι] (f : Option ι → MvPolynomial ι ℤ), Fintype.card ι ≤ g →
  (∀ o, main_estimates_and_descent g (f o)) → has_small_degree_annihilator (G g) f

def evaluation_complexity_bound_bounded_complexity_framework_3 : Prop := ∀ (ι F : Type) [Fintype ι] [DecidableEq ι] [Field F] [CharZero F] (T : Finset ι)
  (ρ : ι → MvPolynomial ι ℤ) (x : ι → F) (h : MvPolynomial ι ℤ) (g : ℕ), jacobian_nondegeneracy_algebraic_independence_bounding T ρ x →
  has_small_degree_annihilator g (fun o : Option ι => o.elim h fun i => if i ∈ T then X i else ρ i) →
    bounded_dependence_with_constant g (fun t : T => x t) (aeval x h)

def minimal_polynomial_condition_valuation_derivation_framework : Prop := ∀ (g : ℕ) (ι F : Type) [Fintype ι] [Field F] [CharZero F] (T : Finset ι)
  (ρ : ι → MvPolynomial ι ℤ) (x : ι → F), Fintype.card ι ≤ g → (∀ i ∉ T, main_estimates_and_descent g (ρ i)) → jacobian_nondegeneracy_algebraic_independence_bounding T ρ x →
    ∀ l, bounded_dependence_with_constant (G g) (fun t : T => x t) (x l)

def integral_element_valuation_subring : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (z : ι → E.K),
  E.good_tuple_structure_truncated_gauge_approximation g c → E.good_tuple_structure_truncated_gauge_approximation g z → ∃ (r : ℕ) (ℓ : Fin r → ι → ℤ), E.good_tuple_structure_truncated_gauge_approximation (G g) (fun k => ∑ i, ℓ k i * z i) ∧
    AlgebraicIndependent (gen c) (fun k => ∑ i, ℓ k i * z i) ∧
    ∀ i, IsIntegral (Algebra.adjoin (gen c) (Set.range fun k => ∑ i, ℓ k i * z i)) (z i)

def monic_polynomial_from_mvp : Prop := ∀ (κ K ι : Type) [Field κ] [Field K] [Algebra κ K] [Finite ι] (z : ι → K) (x : K) (g : ℕ)
  (P : MvPolynomial (Option ι) κ), AlgebraicIndependent κ z → IsIntegral (Algebra.adjoin κ (Set.range z)) x → P ≠ 0 →
  P.totalDegree ≤ g → aeval (fun o : Option ι => o.elim x z) P = 0 →
    ∃ W : Polynomial (MvPolynomial ι κ), W.Monic ∧ W.natDegree ≤ g ∧ (∀ k, (W.coeff k).totalDegree ≤ g) ∧
      W.eval₂ (aeval z).toRingHom x = 0

def Integral : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (z : ι → E.K)
  (x : E.K), E.good_tuple_structure_truncated_gauge_approximation g c → E.good_tuple_structure_truncated_gauge_approximation g z → bounded_dependence_with_constant g E.y x → IsIntegral (Algebra.adjoin (gen c) (Set.range z)) x →
    ∃ W : Polynomial (MvPolynomial ι (gen c)), W.Monic ∧ W.natDegree ≤ G g ∧
      (∀ k, (W.coeff k).totalDegree ≤ G g ∧ ∀ a, bounded_dependence_with_constant (G g) E.y ((W.coeff k).coeff a : E.K)) ∧
      W.eval₂ (aeval z).toRingHom x = 0

def aeval_ring_hom_localization : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (w : ι → E.K),
  E.good_tuple_structure_truncated_gauge_approximation g c → E.good_tuple_structure_truncated_gauge_approximation g w → (∀ l, IsAlgebraic (gen c) (w l)) → ∃ ϑ ∈ gen w, bounded_dependence_with_constant (G g) E.y ϑ ∧
    IsAlgebraic (gen c) ϑ ∧ (minpoly (gen c) ϑ).natDegree ≤ G g ∧ ∀ l, w l ∈ IntermediateField.adjoin (gen c) {ϑ}

def entropy_admissibility : Prop := inverse_and_integer_relation_preservation G ∧ number_field_p_adic_transfer G ∧ non_indep_bounded_is_small G ∧ exists_nonzero_deriv_poly G ∧ Quot G ∧ Span G ∧ finite_dg_structure G ∧ derivation_preserves_bound G ∧
  polynomial_restriction_existence G ∧ minimal_polynomial_condition_valuation_derivation_framework G ∧ Integral G ∧ aeval_ring_hom_localization G

def lift_preserves_bounded_complexity_framework : Prop := ∀ G G', Lift G G' → inverse_and_integer_relation_preservation G'
def base_case_preserves_bounded_complexity_framework : Prop := ∀ G G', level_relation 1 G G' → inverse_and_integer_relation_preservation G → number_field_p_adic_transfer G'
def universal_sum_bound : Prop := ∀ G G', Lift G G' → noetherian_fiberwise_analysis G'
def transcendence_basis_derivations_2 : Prop := ∀ G G', Lift G G' → inverse_and_integer_relation_preservation G → noetherian_fiberwise_analysis G → non_indep_bounded_is_small G'
def lift_preserves_prop_c_bounded_complexity_framework : Prop := ∀ G G', Lift G G' → non_indep_bounded_is_small G → exists_nonzero_deriv_poly G'
def lift_preserves_prop_d_bounded_complexity_framework : Prop := ∀ G G', Lift G G' → monic_poly_root_bounded G'
def lift_preserves_prop_e_bounded_complexity_framework : Prop := ∀ G G', Lift G G' → monic_poly_root_bounded G → mv_poly_content G'
def lift_preserves_prop_f_bounded_complexity_framework_2 : Prop := ∀ G G', Lift G G' → inverse_and_integer_relation_preservation G → number_field_p_adic_transfer G → cramer_rule_determinant G'
def lift_preserves_prop_g_bounded_complexity_framework : Prop := ∀ G G', Lift G G' → inverse_and_integer_relation_preservation G → cramer_rule_determinant G → span_membership_decomposition G'
def lift_preserves_prop_h_bounded_complexity_framework_3 : Prop := ∀ G G', Lift G G' → number_field_p_adic_transfer G → non_indep_bounded_is_small G → mv_poly_content G → span_membership_decomposition G → Quot G'
def lift_preserves_prop_i_bounded_complexity_framework_2 : Prop := ∀ G G', Lift G G' → inverse_and_integer_relation_preservation G → number_field_p_adic_transfer G → non_indep_bounded_is_small G → cramer_rule_determinant G → span_membership_decomposition G → Quot G → Span G'
def lift_preserves_prop_j_bounded_complexity_framework_3 : Prop := ∀ G G', Lift G G' → finite_dg_structure G'
def lift_preserves_prop_k_bounded_complexity_framework : Prop := ∀ G G', Lift G G' → inverse_and_integer_relation_preservation G → number_field_p_adic_transfer G → finite_dg_structure G → derivation_preserves_bound G'
def lift_preserves_prop_l_bounded_complexity_framework_2 : Prop := ∀ G G', Lift G G' → number_field_p_adic_transfer G → polynomial_restriction_existence G'
def lift_preserves_prop_m : Prop := ∀ G G', Lift G G' → noetherian_fiberwise_analysis G → bounded_degree_polynomial_transfer G'
def lift_preserves_prop_n_bounded_complexity_framework_2 : Prop := ∀ G G', Lift G G' → evaluation_complexity_bound_bounded_complexity_framework_3 → bounded_degree_polynomial_transfer G → minimal_polynomial_condition_valuation_derivation_framework G'
def lift_preserves_prop_o : Prop := ∀ G G', level_relation 1 G G' → inverse_and_integer_relation_preservation G → exists_nonzero_deriv_poly G → integral_element_valuation_subring G'
def lift_preserves_integral_bounded_complexity_framework : Prop := ∀ G G', Lift G G' → monic_polynomial_from_mvp → number_field_p_adic_transfer G → exists_nonzero_deriv_poly G → Span G →
  integral_element_valuation_subring G → Integral G'
def lift_preserves_bounded_determinant_and_limit : Prop := ∀ G G', Lift G G' → number_field_p_adic_transfer G → exists_nonzero_deriv_poly G → aeval_ring_hom_localization G'

def main_implication_with_many_hypotheses : Prop := lift_preserves_bounded_complexity_framework → base_case_preserves_bounded_complexity_framework → universal_sum_bound → transcendence_basis_derivations_2 → lift_preserves_prop_c_bounded_complexity_framework → lift_preserves_prop_d_bounded_complexity_framework → lift_preserves_prop_e_bounded_complexity_framework →
  lift_preserves_prop_f_bounded_complexity_framework_2 → lift_preserves_prop_g_bounded_complexity_framework → lift_preserves_prop_h_bounded_complexity_framework_3 → lift_preserves_prop_i_bounded_complexity_framework_2 → lift_preserves_prop_j_bounded_complexity_framework_3 → lift_preserves_prop_k_bounded_complexity_framework → lift_preserves_prop_l_bounded_complexity_framework_2 → lift_preserves_prop_m → evaluation_complexity_bound_bounded_complexity_framework_3 → lift_preserves_prop_n_bounded_complexity_framework_2 →
  lift_preserves_prop_o → monic_polynomial_from_mvp → lift_preserves_integral_bounded_complexity_framework → lift_preserves_bounded_determinant_and_limit → ∀ G G', level_relation 3 G G' → entropy_admissibility G'

end bounded_complexity_framework
end bounded_height_framework.V.algebraic_independence_bounding
