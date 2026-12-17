module
public import Proofs.bounded_degree_witness
public import Proofs.weighted_poly_decomposition
public import Proofs.partial_deriv_decomposition
public import Proofs.mv_polynomial_l1_norm

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.bounded_solvability_iteration
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.four_distinct_indices bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.coefficientwise_boundedness bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.diophantine_approximation_main_3
  bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.partial_derivative_expansion
open Fintype (card)

namespace lifted_derivative_evaluation

section Eval
variable {κ K : Type} {s : ℕ} [CommRing K] (c : κ → K) (t : Fin s → K) (ϑ : K)

theorem evaluation_map_mul (p q : Polynomial (MvPolynomial (κ ⊕ Fin s) ℤ)) :
    poly_eval_via_split_hom c t ϑ (p * q) = poly_eval_via_split_hom c t ϑ p * poly_eval_via_split_hom c t ϑ q := Polynomial.eval₂_mul _ _

theorem evaluation_map_sum {ι : Type} (u : Finset ι) (p : ι → Polynomial (MvPolynomial (κ ⊕ Fin s) ℤ)) :
    poly_eval_via_split_hom c t ϑ (∑ j ∈ u, p j) = ∑ j ∈ u, poly_eval_via_split_hom c t ϑ (p j) := Polynomial.eval₂_finsetSum _ _ _ _

theorem evaluation_map_prod {ι : Type} (u : Finset ι) (p : ι → Polynomial (MvPolynomial (κ ⊕ Fin s) ℤ)) :
    poly_eval_via_split_hom c t ϑ (∏ j ∈ u, p j) = ∏ j ∈ u, poly_eval_via_split_hom c t ϑ (p j) := Polynomial.eval₂_finsetProd _ _ _ _

end Eval

variable {γ σ π : Type} [Fintype γ] [Fintype σ] {s r : ℕ} (𝒮 : structure_quotient_projection_lift γ s (σ ⊕ Fin r)) (emb : γ → π)

def mk_n_pair : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ) :=
  partial_derivative_expansion.lift emb (Polynomial.derivative 𝒮.W * 𝒮.B * ∏ l, 𝒮.A l)

def cramer_vector (ρ : MvPolynomial (σ ⊕ Fin r) ℤ) (D : ℕ) (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) :
    Polynomial (MvPolynomial (π ⊕ Fin s) ℤ) :=
  ∑ l, partial_derivative_expansion.lift emb (of_constant_weight (pderiv l ρ) 𝒮.A 𝒮.B D) * wronskian_style_cross_term 𝒮 emb Z l

variable {K : Type} [Field K] (p : π → K) (t : Fin s → K) (ϑ : K)

omit [Fintype γ] in
theorem eval_lifted_derivative_product : poly_eval_via_split_hom p t ϑ (mk_n_pair 𝒮 emb) = poly_eval_via_split_hom (p ∘ emb) t ϑ (Polynomial.derivative 𝒮.W) *
    poly_eval_via_split_hom (p ∘ emb) t ϑ 𝒮.B * ∏ l, poly_eval_via_split_hom (p ∘ emb) t ϑ (𝒮.A l) := by
  rw [mk_n_pair, partial_derivative_expansion.lift_commutes_with_evaluation, evaluation_map_mul, evaluation_map_mul, evaluation_map_prod]

theorem eval_lifted_partial_derivatives_formula (ρ : MvPolynomial (σ ⊕ Fin r) ℤ) {D : ℕ} (hD : ∀ l, (pderiv l ρ).totalDegree ≤ D)
    (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (hB : poly_eval_via_split_hom (p ∘ emb) t ϑ 𝒮.B ≠ 0)
    (hW : poly_eval_via_split_hom (p ∘ emb) t ϑ (Polynomial.derivative 𝒮.W) ≠ 0) (hA : ∀ l, poly_eval_via_split_hom (p ∘ emb) t ϑ (𝒮.A l) ≠ 0) :
    poly_eval_via_split_hom p t ϑ (cramer_vector 𝒮 emb ρ D Z) = poly_eval_via_split_hom (p ∘ emb) t ϑ 𝒮.B ^ (D + 2) *
      poly_eval_via_split_hom (p ∘ emb) t ϑ (Polynomial.derivative 𝒮.W) * ∑ l, aeval (𝒮.submodule_finite_support_basis (p ∘ emb) t ϑ) (pderiv l ρ) *
        (𝒮.submodule_finite_support_basis (p ∘ emb) t ϑ l * 𝒮.partial_derivative_log_ratio (p ∘ emb) t ϑ (fun k => eval_at_derivation p t (Z k)) l) := by
  rw [cramer_vector, evaluation_map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hH : poly_eval_via_split_hom (p ∘ emb) t ϑ (of_constant_weight (pderiv l ρ) 𝒮.A 𝒮.B D) =
      poly_eval_via_split_hom (p ∘ emb) t ϑ 𝒮.B ^ D * aeval (𝒮.submodule_finite_support_basis (p ∘ emb) t ϑ) (pderiv l ρ) :=
    weighted_sum_evaluation_formula (eval_at_derivation (p ∘ emb) t) ϑ _ _ _ (hD l) hB
  rw [evaluation_map_mul, partial_derivative_expansion.lift_commutes_with_evaluation, hH, cross_term_evaluation_product_formula 𝒮 emb p t ϑ Z l hW (hA l) hB, structure_quotient_projection_lift.submodule_finite_support_basis]
  field_simp
  ring


theorem vanishing_sum_iff_vanishing_polynomial (ρ : MvPolynomial (σ ⊕ Fin r) ℤ) {D : ℕ} (hD : ∀ l, (pderiv l ρ).totalDegree ≤ D)
    (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) :
    (𝒮.place_good_condition (p ∘ emb) t ϑ → ∑ l, aeval (𝒮.submodule_finite_support_basis (p ∘ emb) t ϑ) (pderiv l ρ) *
      (𝒮.submodule_finite_support_basis (p ∘ emb) t ϑ l * 𝒮.partial_derivative_log_ratio (p ∘ emb) t ϑ (fun k => eval_at_derivation p t (Z k)) l) = 0) ↔
    (poly_eval_via_split_hom (p ∘ emb) t ϑ 𝒮.W = 0 → poly_eval_via_split_hom p t ϑ (mk_n_pair 𝒮 emb) ≠ 0 →
      poly_eval_via_split_hom p t ϑ (cramer_vector 𝒮 emb ρ D Z) = 0) := by
  constructor
  · intro h h_w_nonneg hden
    rw [eval_lifted_derivative_product] at hden
    obtain ⟨coeff_sum_bounded, hA⟩ := mul_ne_zero_iff.mp hden
    obtain ⟨hW, hB⟩ := mul_ne_zero_iff.mp coeff_sum_bounded
    rw [Finset.prod_ne_zero_iff] at hA
    rw [eval_lifted_partial_derivatives_formula 𝒮 emb p t ϑ ρ hD Z hB hW fun l => hA l (Finset.mem_univ l),
      h ⟨h_w_nonneg, hW, fun l => div_ne_zero (hA l (Finset.mem_univ l)) hB⟩, mul_zero]
  · rintro h ⟨h_w_nonneg, hW, hc⟩
    by_cases hB : poly_eval_via_split_hom (p ∘ emb) t ϑ 𝒮.B = 0
    · exact Finset.sum_eq_zero fun l _ => absurd (by rw [structure_quotient_projection_lift.submodule_finite_support_basis, hB, div_zero]) (hc l)
    have hA : ∀ l, poly_eval_via_split_hom (p ∘ emb) t ϑ (𝒮.A l) ≠ 0 := fun l => (div_ne_zero_iff.mp (hc l)).1
    have hnum := h h_w_nonneg (by
      rw [eval_lifted_derivative_product]
      exact mul_ne_zero (mul_ne_zero hW hB) (Finset.prod_ne_zero_iff.mpr fun l _ => hA l))
    rw [eval_lifted_partial_derivatives_formula 𝒮 emb p t ϑ ρ hD Z hB hW hA] at hnum
    exact (mul_eq_zero.mp hnum).resolve_left (mul_ne_zero (pow_ne_zero _ hB) hW)

theorem cube_domination_basic {x k : ℕ} (hx : 1 ≤ x) (hk : k ≤ x) :
    1 ≤ x ^ 3 ∧ x ≤ x ^ 3 ∧ x * x ≤ x ^ 3 ∧ k * x ≤ x ^ 3 ∧ k * (k * x) ≤ x ^ 3 ∧ x * (x * x) = x ^ 3 := by
  have h2 : x * x ≤ x ^ 3 :=
    calc x * x = x * x * 1 := by ring
      _ ≤ x * x * x := Nat.mul_le_mul_left _ hx
      _ = x ^ 3 := by ring
  have h1 : x ≤ x * x := Nat.le_mul_of_pos_right _ hx
  have hkx : k * x ≤ x * x := Nat.mul_le_mul_right _ hk
  refine ⟨hx.trans (h1.trans h2), h1.trans h2, h2, hkx.trans h2, ?_, by ring⟩
  calc k * (k * x) ≤ x * (x * x) := Nat.mul_le_mul hk hkx
    _ = x ^ 3 := by ring

omit [Fintype γ] in
theorem lifted_poly_height_bound_lifted_derivative_evaluation (h_next_component : Function.Injective emb) {x : ℕ} (hx : 2 ≤ x)
    (hl : card (σ ⊕ Fin r) ≤ x) (hW : has_bound_predicate x x 𝒮.W) (hB : has_bound_predicate x x 𝒮.B) (hA : ∀ l, has_bound_predicate x x (𝒮.A l)) :
    has_bound_predicate (128 * x ^ 3) (128 * x ^ 3) (mk_n_pair 𝒮 emb) := by
  have H_product_rule : has_bound_predicate (card (σ ⊕ Fin r) * x) (card (σ ⊕ Fin r) * (x + card (σ ⊕ Fin r) * x + 1))
      (∏ l, 𝒮.A l) := by
    have h := poly_degree_finite_product 𝒮.A hA (fun _ => 1) Finset.univ
    simp only [pow_one, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at h
    exact h
  have h := partial_derivative_expansion.lift_preserves_height_bound_partial_deriv_sum_properties h_next_component (poly_degree_coeff_bound_mul (poly_degree_coeff_bound_mul (derivative_bound_preservation hW) hB) H_product_rule)
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := cube_domination_basic (by omega) hl
  refine poly_degree_coeff_bound_monotone h ?_ ?_
  · linarith
  · nlinarith

theorem partial_derivatives_poly_height_bound (h_next_component : Function.Injective emb) {x : ℕ} (hx : 2 ≤ x) (hγ : card γ ≤ x) (hs : s ≤ x)
    (hl : card (σ ⊕ Fin r) ≤ x) (ρ : MvPolynomial (σ ⊕ Fin r) ℤ) (hρ : main_estimates_and_descent x ρ)
    (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (one_point_weighted_sum_probabilistic_independence_bounds : ∀ k, main_estimates_and_descent x (Z k)) (hW : has_bound_predicate x x 𝒮.W)
    (hB : has_bound_predicate x x 𝒮.B) (hA : ∀ l, has_bound_predicate x x (𝒮.A l)) :
    has_bound_predicate (128 * x ^ 3) (128 * x ^ 3) (cramer_vector 𝒮 emb ρ (2 * x) Z) := by
  have log_height_bound_2 : ∀ l ∈ (Finset.univ : Finset (σ ⊕ Fin r)), has_bound_predicate (2 * x * x + 3 * x)
      (2 * x * (x + 2 * x * x + 1) + 2 * x + (9 * x + 5 + (card γ + s)) + (2 * x * x + 1))
      (partial_derivative_expansion.lift emb (of_constant_weight (pderiv l ρ) 𝒮.A 𝒮.B (2 * x)) * wronskian_style_cross_term 𝒮 emb Z l) := fun l _ =>
    poly_degree_coeff_bound_mul (partial_derivative_expansion.lift_preserves_height_bound_partial_deriv_sum_properties h_next_component (poly_substitution_degree (pderiv l ρ) (polynomial_l1_norm_height.degree_pderiv hρ l) 𝒮.A 𝒮.B hA hB))
      (cross_term_height_bound 𝒮 h_next_component one_point_weighted_sum_probabilistic_independence_bounds hW hB l (hA l))
  obtain ⟨h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy⟩ := cube_domination_basic (by omega) hl
  refine poly_degree_coeff_bound_monotone (poly_degree_coeff_bound_finset_sum _ _ log_height_bound_2) ?_ ?_
  · nlinarith
  · rw [Finset.card_univ]
    nlinarith

theorem parameter_lower_bound {a g : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) : 128 * (a + g + 2) ^ 3 ≤ G g := by
  refine le_trans ?_ (hG.2 g)
  have hx : 2 ≤ a + g + 2 := by omega
  calc 128 * (a + g + 2) ^ 3 ≤ (a + g + 2) ^ 7 * (a + g + 2) ^ 3 :=
        Nat.mul_le_mul_right _ ((show 128 = 2 ^ 7 by norm_num).trans_le (Nat.pow_le_pow_left hx 7))
    _ = (a + g + 2) ^ 10 := by ring
    _ ≤ (a + g + 2) ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right (by omega) (by nlinarith)

end lifted_derivative_evaluation

open lifted_derivative_evaluation in
theorem derivative_condition_witness_holds : derivative_condition_witness := by
  intro a G hG γ σ _ _ _ s r n g 𝒮 ρ hs ha hn hS b i
  obtain ⟨hγ, hW, hB, hA, hρ⟩ := hS
  have hl : card (σ ⊕ Fin r) ≤ a := by
    rw [Fintype.card_sum, Fintype.card_fin]
    exact (Nat.le_succ _).trans ((Nat.le_self_pow (Nat.succ_ne_zero _) _).trans ha)
  have hσ : card σ ≤ a := by
    rw [Fintype.card_sum] at hl
    omega
  have h_next_component : Function.Injective (Sum.inl : γ → γ ⊕ variable_index_type_bounded_solvability_iteration γ σ s r n) := Sum.inl_injective
  let Z : γ ⊕ Fin s → MvPolynomial ((γ ⊕ variable_index_type_bounded_solvability_iteration γ σ s r n) ⊕ Fin s) ℤ :=
    Sum.elim (fun k => X (Sum.inl (Sum.inr (Sum.inl (b, k))))) 0
  have one_point_weighted_sum_probabilistic_independence_bounds : ∀ k, main_estimates_and_descent (a + g + 2) (Z k) := by
    rintro (k | k)
    · exact polynomial_l1_norm_height.height_le_mono (by omega) (polynomial_l1_norm_height.degree_X_is_one _)
    · exact polynomial_l1_norm_height.zero_has_property _
  have hx : 2 ≤ a + g + 2 := by omega
  have hW' : has_bound_predicate (a + g + 2) (a + g + 2) 𝒮.W := poly_degree_coeff_bound_monotone hW (by omega) (by omega)
  have hB' : has_bound_predicate (a + g + 2) (a + g + 2) 𝒮.B := poly_degree_coeff_bound_monotone hB (by omega) (by omega)
  have hA' : ∀ l, has_bound_predicate (a + g + 2) (a + g + 2) (𝒮.A l) := fun l => poly_degree_coeff_bound_monotone (hA l) (by omega) (by omega)
  have hG' := parameter_lower_bound (g := g) hG
  refine ⟨mk_n_pair 𝒮 Sum.inl, cramer_vector 𝒮 Sum.inl (ρ i) (2 * (a + g + 2)) Z,
    poly_degree_coeff_bound_monotone (lifted_poly_height_bound_lifted_derivative_evaluation 𝒮 Sum.inl h_next_component hx (by omega) hW' hB' hA') hG' hG',
    poly_degree_coeff_bound_monotone (partial_derivatives_poly_height_bound 𝒮 Sum.inl h_next_component hx (by omega) (by omega) (by omega) (ρ i)
      (polynomial_l1_norm_height.height_le_mono (by omega) (hρ i)) Z one_point_weighted_sum_probabilistic_independence_bounds hW' hB' hA') hG' hG', ?_⟩
  intro S _ S' _ _ c u t ϑ
  have hD : ∀ l, (pderiv l (ρ i)).totalDegree ≤ 2 * (a + g + 2) := fun l =>
    (polynomial_l1_norm_height.pderiv_total_degree_bound_subst_degree_bounds _ _).trans ((hρ i).1.trans (by omega))
  have hz : (fun k => eval_at_derivation (algebraMap S S' ∘ Sum.elim c u) t (Z k)) = Sum.elim (algebraMap S S' ∘ base_variable_extraction u b) 0 := by
    funext k
    rcases k with k | k <;> simp [Z, eval_at_derivation, base_variable_extraction]
  have h := vanishing_sum_iff_vanishing_polynomial 𝒮 Sum.inl (algebraMap S S' ∘ Sum.elim c u) t ϑ (ρ i) hD Z
  rw [hz] at h
  exact h

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.bounded_solvability_iteration
