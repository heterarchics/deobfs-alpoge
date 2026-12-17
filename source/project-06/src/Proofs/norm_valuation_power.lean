module
public import Proofs.growth_function_iterates
import Proofs.resultant_integrality_valuation

@[expose] public section

noncomputable section
namespace bounded_height_framework.transcendence_degree_height_bounds
open diophantine_approximation_height_bounds NumberField MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.distance_completeness bounded_height_framework.height_bound_valuation_framework
open bounded_height_framework.height_bound_counting_lift bounded_height_framework.height_bound_counting_lift.error_bound_with_log_factor

namespace norm_valuation_power_rules

theorem norm_power_multiplicativity (hPL : product_formula_axiom) {F : Type} [Field F] [NumberField F] (w : theory_with_continuous_lub F) (x : F) (e : ℕ) :
    w.norm (x ^ e) = w.norm x ^ e := by
  have hl := (hPL F).1 w
  induction e with
  | zero =>
    have h1 : w.norm 1 * w.norm 1 = w.norm 1 * 1 := by rw [← (hl 1 1).1, mul_one, mul_one]
    have h0 : w.norm 1 ≠ 0 := fun h => one_ne_zero (((hl 1 1).2.2.2.1).1 h)
    rw [pow_zero, pow_zero]
    exact mul_left_cancel₀ h0 h1
  | succ e ih => rw [pow_succ, pow_succ, (hl _ _).1, ih]

theorem valuation_power_rule_norm_valuation_power_rules {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A)
    (e : ℕ) : z.val (b * a ^ e) = z.val b * z.val a ^ e := by
  rw [valuation_val_mul z hb (z.A.pow_mem ha e), field_val_agrees_with_phi z (z.A.pow_mem ha e), field_val_agrees_with_phi z ha]
  congr 1
  exact map_pow z.φ ⟨a, ha⟩ e

end norm_valuation_power_rules

open norm_valuation_power_rules bounded_height_framework.height_bound_valuation_framework.prop_chain_with_one_hypothesis in
theorem norm_valuation_namespace_result : transcendence_degree_height_bounds.norm_valuation_power_rules := by
  intro hPL a G G' hG h_val_bound_12 g s N E P T e r n t b h_total_deg_zero effective_transfer_hyp hs F _ _ z w hz ht
  obtain ⟨-, h_dual_derivations, he, h_extra_14, obtain_fifth, -, -⟩ := id effective_transfer_hyp
  have hT := hG.1
  have law := hT.field P.K P.n (P.x ∘ T) h_total_deg_zero.1 h_total_deg_zero.2.1
  have hgs : ∀ i ≤ 99, G^[i] g ≤ s := fun i hi => (hG.le hi le_rfl).trans hs
  have hL : ∀ u, matrix_submodule_retraction (G g) P T u → bounded_dependence_with_constant (G^[5] g) (P.x ∘ T) (P.determinant_ratio u) :=
    fun u hu => hT.pair_iterate_four_bound h_total_deg_zero h_dual_derivations hu.1
  have H_product_rule : ∀ u i, matrix_submodule_retraction (G g) P T u → bounded_dependence_with_constant (G^[6] g) (P.x ∘ T) (b i * P.determinant_ratio u ^ e) := by
    intro u i hu
    have hw : ∀ l, bounded_dependence_with_constant (G^[5] g) (P.x ∘ T) (![b i, P.determinant_ratio u] l) := by
      intro l
      fin_cases l
      · exact property_monotone_degree_transcendence_basis_existence_3_3 (hT.iterate_growth_lower_bound_field_lifting_and_implicit_function 5 g) (obtain_fifth i)
      · exact hL u hu
    have h_nat_degree_bound_2 : (X 0 * X 1 ^ e : MvPolynomial (Fin 2) ℤ) = monomial (Finsupp.single 0 1 + Finsupp.single 1 e) 1 := by
      rw [X_pow_eq_monomial, X, monomial_mul, one_mul]
    have hq : aeval ![b i, P.determinant_ratio u] (1 : MvPolynomial (Fin 2) ℤ) * (b i * P.determinant_ratio u ^ e) =
        aeval ![b i, P.determinant_ratio u] (X 0 * X 1 ^ e : MvPolynomial (Fin 2) ℤ) := by
      simp
    have hcard : Fintype.card (Fin 2) ≤ (a + 2) ^ 2 := by
      rw [Fintype.card_fin]
      exact le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ a + 2) 2)
    rw [Function.iterate_succ_apply']
    refine law.quot (G^[5] g) (Fin 2) _ _ hcard hw ⟨X 0 * X 1 ^ e, 1, monomial_is_integral_resultant_integrality_valuation _ h_nat_degree_bound_2 ?_,
      monomial_is_integral_resultant_integrality_valuation 0 (by rw [← C_1, C_apply]) (by simp), by simp, hq⟩
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, totalDegree_X_pow]
    have := hT.iterate_g_sum_bound 5 g
    omega
  let A : Set P.K := Set.range t
  let B : Set P.K := {c | ∃ u i, matrix_submodule_retraction (G g) P T u ∧ c = b i * P.determinant_ratio u ^ e}
  have hAB : ∀ x ∈ A ∪ B, bounded_dependence_with_constant s (P.x ∘ T) x := by
    rintro x (⟨j, rfl⟩ | ⟨u, i, hu, rfl⟩)
    · exact property_monotone_degree_transcendence_basis_existence_3_3 (hgs 0 (by norm_num)) (h_extra_14 j)
    · exact property_monotone_degree_transcendence_basis_existence_3_3 (hgs 6 (by norm_num)) (H_product_rule u i hu)
  have complex_sign_to_zmod2 : ∀ O : ValuationSubring P.K, rationals_and_elements_in_valuation_subring O (fun x : A => (x : P.K)) → ∃ c ∈ B, 1 ≤ O.valuation c := by
    intro O hO
    obtain ⟨u, i, hu, hle⟩ := h_val_bound_12 g P T e r n t b h_total_deg_zero effective_transfer_hyp O ⟨hO.1, fun j => hO.2 ⟨t j, j, rfl⟩⟩
    exact ⟨_, ⟨u, i, hu, rfl⟩, hle⟩
  obtain ⟨c, ⟨u, i, hu, rfl⟩, hc⟩ := hz.transfer A B hAB complex_sign_to_zmod2 w (by rintro x ⟨j, rfl⟩; exact ht j)
  have bound_le_t : b i ∈ z.A := hz.lifted_polynomial _ (property_monotone_degree_transcendence_basis_existence_3_3 (hgs 0 (by norm_num)) (obtain_fifth i))
  have h_witness_33 : P.determinant_ratio u ∈ z.A := hz.lifted_polynomial _ (property_monotone_degree_transcendence_basis_existence_3_3 (hgs 5 (by norm_num)) (hL u hu))
  have hnorm := (hPL F).1 w
  rw [valuation_power_rule_norm_valuation_power_rules z h_witness_33 bound_le_t, (hnorm _ _).1, norm_power_multiplicativity hPL w] at hc
  have l_nonzero_on_ball : z.val (P.determinant_ratio u) ≠ 0 := by
    intro h0
    have h_dual_pair : G (G^[5] g) ≤ s := by
      rw [← Function.iterate_succ_apply' G 5 g]
      exact hgs 6 (by norm_num)
    have h1 := hT.valuation_nonzero_on_units_height_bound_algebraic_independence_2 h_total_deg_zero.1.1 h_dual_pair hz.lifted_polynomial (hL u hu) hu.2
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have b_ne_zero_x : z.val (b i) ≠ 0 := by
    intro h0
    rw [h0, (hnorm 0 0).2.2.2.1.2 rfl, zero_mul, mul_zero] at hc
    exact absurd hc (by norm_num)
  exact ⟨u, i, ⟨fun l => property_monotone_degree_transcendence_basis_existence_3_3 (hgs 1 (by norm_num)) (hu.1 l), hu.2⟩, b_ne_zero_x, l_nonzero_on_ball, hc⟩

end bounded_height_framework.transcendence_degree_height_bounds
