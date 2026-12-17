module
public import Proofs.teichmuller_lift_construction
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions NumberField diophantine_approximation_height_bounds bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization
open Fintype (card)

namespace integrality_degree_monotone

theorem integrality_degree_monotone_polynomial_homogenization_lift {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : main_estimates_and_descent g P) (hg : g ≤ g') :
    main_estimates_and_descent g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

theorem property_monotone_in_degree_mv_poly_degree_monotonicity {σ : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : bounded_univariate_poly_of_mv g q)
    (hg : g ≤ g') : bounded_univariate_poly_of_mv g' q :=
  ⟨h.1.trans hg, fun k => integrality_degree_monotone_polynomial_homogenization_lift (h.2 k) hg⟩

theorem upward_closed_field_jacobian_criterion_main_3 {γ ι ζ φ : Type} {g g' : ℕ} {𝒜 : auxiliary_decomposition_data_height_bound_specialization γ ι ζ φ} (h : is_good_parameter g 𝒜) (hg : g ≤ g') :
    is_good_parameter g' 𝒜 :=
  ⟨integrality_degree_monotone_polynomial_homogenization_lift h.1 hg, property_monotone_in_degree_mv_poly_degree_monotonicity h.2.1 hg, fun f i => property_monotone_in_degree_mv_poly_degree_monotonicity (h.2.2.1 f i) hg,
    fun f => property_monotone_in_degree_mv_poly_degree_monotonicity (h.2.2.2 f) hg⟩

theorem real_mul_monotone_nat {a b : ℕ} {x : ℝ} (hab : a ≤ b) (h : 1 ≤ (a : ℝ) * x) : 1 ≤ (b : ℝ) * x := by
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hab' : (a : ℝ) ≤ b := Nat.cast_le.2 hab
  have hx : 0 ≤ x := by
    by_contra hx
    nlinarith
  nlinarith

theorem quadratic_lower_bound_of_growth {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

end integrality_degree_monotone

open integrality_degree_monotone in
theorem second_main_theorem : integrality_degree_monotone := by
  intro lift G G' hL sum base form h γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e d g δ C r _ hn cylinder_indicator triple_from_pair hsum hcs hδ hC hr
  have hG := hL.1
  have hN : 𝒜.W.natDegree ≤ g := hcs.2.1.1
  have hM : ∀ f, (𝒜.β f).natDegree ≤ g ∧ ∀ i, (𝒜.z f i).natDegree ≤ g :=
    fun f => ⟨(hcs.2.2.2 f).1, fun i => (hcs.2.2.1 f i).1⟩
  obtain ⟨E, k', desc_factor, hE, hk, form⟩ := form 𝒜.W.natDegree g n k hn
  obtain ⟨τ, alg_indep_result, hτ⟩ := sum 𝒜.W.natDegree E
  have hτ₁ : main_estimates_and_descent (g + g + G (𝒜.W.natDegree + E + k')) τ :=
    integrality_degree_monotone_polynomial_homogenization_lift alg_indep_result ((hG.1 (by omega : 𝒜.W.natDegree + E ≤ 𝒜.W.natDegree + E + k')).trans (by omega))
  obtain ⟨ℬ, hℬs, hℬ⟩ := base γ σ ν ζ φ 𝒜 g (g + g + G (𝒜.W.natDegree + E + k')) τ (by omega)
    (upward_closed_field_jacobian_criterion_main_3 hcs (by omega)) hτ₁
  set g₁ := g + g + G (𝒜.W.natDegree + E + k') with hg₁
  have et' : ℬ.unramified_condition I := fun S _ c x Θ _ _ _ => by simp [hℬ.trivial, poly_eval_via_split_hom]
  have h_decomp_symm : ℬ.decomposition_existence_witt_vector_valuation_filtration_2 I n k' e := fun p _ hp c hc => by
    obtain ⟨m, Q, A, R, coefficients_realizable_as_mvpolynomials, h₀, he, hg, hR⟩ := triple_from_pair p (hk.trans_lt hp) c hc
    choose R' h₁ h₂ using fun i f => form γ σ ν ζ φ 𝒜 I τ ℬ rfl hM cylinder_indicator hτ hℬ p c f (Q i) hc
      fun S _ _ _ x hD => ⟨R i f, ((hR i).2 f).1, fun Θ β Z => ((hR i).2 f).2 S x Θ β Z hD⟩
    exact ⟨m, Q, A, R', coefficients_realizable_as_mvpolynomials, h₀, he, hg, fun i =>
      ⟨mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 (hR i).1 a ha).trans (Nat.cast_le.2 hk), fun f => ⟨h₁ i f, h₂ i f⟩⟩⟩
  have hk₁ : k' ≤ G (𝒜.W.natDegree + E + k') := (hG.lower_tail_sup _).le.trans' (by omega)
  have hsq := quadratic_lower_bound_of_growth hG g₁
  have hζ : (card ζ + 1) * (g + 1) ≤ (g + 1) * (g + 1) := Nat.mul_le_mul_right _ (by omega)
  have hcard : n + k' + e + d + card γ + card σ + card (Option ν) + card (Base 𝒜.W.natDegree g ζ) + card φ ≤
      G g₁ := by
    simp only [Base, Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_unit]
    refine le_trans ?_ hsq
    nlinarith [hg₁]
  have hgg : g ≤ G g₁ := le_trans (by omega) (hG.lower_tail_sup g₁).le
  obtain ⟨ρ, hρ, h_product_result⟩ := h γ σ (Option ν) (Base 𝒜.W.natDegree g ζ) φ ℬ I n k' e d (G g₁) δ C r
    (by simp [hℬ.trivial]) hn et' h_decomp_symm hcard hℬs (real_mul_monotone_nat hgg hδ)
    (hC.trans (Nat.cast_le.2 hgg)) (real_mul_monotone_nat hgg hr)
  have h₄ : 𝒜.W.natDegree + E + k' ≤ G^[4] g := by
    have h₀ : g ≤ G^[0] g := le_rfl
    have h₂ : 𝒜.W.natDegree + g + n + k ≤ G^[2] g :=
      (hG.c_plus_8_le_C (hG.c_plus_8_le_C h₀ h₀) (hG.c_plus_8_le_C h₀ h₀)).trans' (by omega)
    have h₃ : E + k' ≤ G^[3] g := desc_factor.trans (hG.iterate_bound_apply_g h₂)
    exact (hG.c_plus_8_le_C (hG.up h₀ (by omega : 0 ≤ 3)) h₃).trans' (by omega)
  have h₆ : g₁ ≤ G^[6] g := by
    have h₀ : g ≤ G^[0] g := le_rfl
    exact hG.c_plus_8_le_C (hG.up (hG.c_plus_8_le_C h₀ h₀) (by omega)) (hG.iterate_bound_apply_g h₄)
  have h₈ : G (G g₁) ≤ G' g := hL.le (hG.iterate_bound_apply_g (hG.iterate_bound_apply_g h₆)) (by omega)
  exact ⟨ρ, real_mul_monotone_nat h₈ hρ, lift γ σ ν ζ φ 𝒜 I g E τ ℬ d e δ C r ρ hE cylinder_indicator hτ hℬ h_product_result⟩

end bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
