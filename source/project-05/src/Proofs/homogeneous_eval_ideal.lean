module
public import Proofs.projective_aeval_jacobian
public import Proofs.poly_substitution_law

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.power_derivative_property
open MvPolynomial

variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : gluing_data_structure_derivation_height_main ρ}
  {E : Type} [Field E] [Algebra k E]

private theorem aeval_homogeneous_scaling_valuation_subring_evaluation_bounds {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, total_coeff_degree]
  ring

private theorem aeval_composition_vanishes (G : ω.group_structure_data) {σ : ι' → MvPolynomial (Fin (r + 1)) k}
    (hσ : aeval_scaling_coefficients σ) {P Q : G.pointed_stalk_hom E} {x y : Fin (r + 1) → E} (hx : P.compatibility_condition_extension_data_boundedness x) (hy : Q.compatibility_condition_extension_data_boundedness y)
    (hPQ : (P - Q).is_pull_family σ) (i : ι') (j : Fin G.n) : aeval x (substitute_law_into_polynomial (σ i) (G.law j) y) = 0 := by
  obtain ⟨e, he⟩ := hσ i
  rw [substitution_commutes_with_aeval]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  by_cases h0 : (fun l => aeval (Sum.elim x y) (G.law j l)) = 0
  · obtain ⟨z, hz⟩ : ∃ z, (P - Q).compatibility_condition_extension_data_boundedness z := ⟨_, gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation _⟩
    have h1 := aeval_homogeneous_scaling_valuation_subring_evaluation_bounds he (0 : E) z
    rw [zero_smul, (hz.membership_iff_range_subset hσ).1 hPQ i, mul_zero] at h1
    rw [h0]
    exact h1
  · obtain ⟨l, hl⟩ := Function.ne_iff.1 h0
    have hs : (P - Q).compatibility_condition_extension_data_boundedness fun l => aeval (Sum.elim x y) (G.law j l) := G.sound E P Q x y hx hy j l hl
    exact (hs.membership_iff_range_subset hσ).1 hPQ i

theorem ideal_membership_from_vanishing_galois_descent_height_bounds (hρ : aeval_scaling_coefficients ρ) (G : ω.group_structure_data) {σ : ι' → MvPolynomial (Fin (r + 1)) k}
    (hσ : aeval_scaling_coefficients σ) {P' Q : G.pointed_stalk_hom E} {x y : Fin (r + 1) → E} (hx : P'.compatibility_condition_extension_data_boundedness x) (hy : Q.compatibility_condition_extension_data_boundedness y)
    (h : ∀ i j, aeval x (substitute_law_into_polynomial (σ i) (G.law j) y) = 0) : (P' - Q).is_pull_family σ := by
  obtain ⟨j, l, hjl⟩ := G.complete E P' Q x y hx hy
  have hs : (P' - Q).compatibility_condition_extension_data_boundedness fun l => aeval (Sum.elim x y) (G.law j l) := G.sound E P' Q x y hx hy j l hjl
  refine (hs.membership_iff_range_subset hσ).2 fun i => ?_
  have := h i j
  rw [substitution_commutes_with_aeval] at this
  simpa only [Algebra.algebraMap_self, RingHom.id_apply] using this

theorem homogeneous_component_vanishes_galois_descent_height_bounds [Infinite E] (hρ : aeval_scaling_coefficients ρ) (G : ω.group_structure_data)
    {σ : ι' → MvPolynomial (Fin (r + 1)) k} (hσ : aeval_scaling_coefficients σ) {P Q : G.pointed_stalk_hom E} {x y : Fin (r + 1) → E}
    (hx : P.compatibility_condition_extension_data_boundedness x) (hy : Q.compatibility_condition_extension_data_boundedness y) (hPQ : (P - Q).is_pull_family σ) (i : ι') (j : Fin G.n) (d : ℕ) :
    aeval x (homogeneousComponent d (substitute_law_into_polynomial (σ i) (G.law j) y)) = 0 := by
  set p := substitute_law_into_polynomial (σ i) (G.law j) y
  have hsum : ∀ t : E, aeval (t • x) p =
      ∑ d ∈ Finset.range (p.totalDegree + 1), t ^ d * aeval x (homogeneousComponent d p) := by
    intro t
    conv_lhs => rw [← sum_homogeneousComponent p]
    rw [map_sum]
    exact Finset.sum_congr rfl fun d _ =>
      aeval_homogeneous_scaling_valuation_subring_evaluation_bounds (homogeneousComponent_isHomogeneous d p) t x
  set F : Polynomial E := ∑ d ∈ Finset.range (p.totalDegree + 1),
    Polynomial.C (aeval x (homogeneousComponent d p)) * Polynomial.X ^ d with h_theta_zero_linear
  have hF : ∀ t, F.eval t = aeval (t • x) p := by
    intro t
    simp only [h_theta_zero_linear, hsum, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
  have hF0 : F = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine (Set.infinite_univ.diff (Set.finite_singleton (0 : E))).mono fun t ht => ?_
    simp only [Set.mem_diff, Set.mem_univ, Set.mem_singleton_iff, true_and] at ht
    simp only [Set.mem_setOf_eq, Polynomial.IsRoot.def, hF]
    exact aeval_composition_vanishes G hσ (hx.smul ht) hy hPQ i j
  by_cases hd : d ≤ p.totalDegree
  · have := congrArg (fun q : Polynomial E => q.coeff d) hF0
    simp only [h_theta_zero_linear, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero,
      Finset.sum_ite_eq, Finset.mem_range] at this
    simpa [Nat.lt_succ_of_le hd] using this
  · rw [homogeneousComponent_eq_zero d p (by omega), map_zero]

theorem algebra_map_preserves_ideal_membership (hρ : aeval_scaling_coefficients ρ) (G : ω.group_structure_data) {σ : ι' → MvPolynomial (Fin (r + 1)) k}
    (hσ : aeval_scaling_coefficients σ) (f : E →ₐ[k] E) {P Q : G.pointed_stalk_hom E} {x y : Fin (r + 1) → E} (hx : P.compatibility_condition_extension_data_boundedness x)
    (hfx : ∀ l, f (x l) = x l) (hy : Q.compatibility_condition_extension_data_boundedness y) (hPQ : (P - Q).is_pull_family σ) :
    ∃ Q' : G.pointed_stalk_hom E, Q'.compatibility_condition_extension_data_boundedness (fun l => f (y l)) ∧ (P - Q').is_pull_family σ := by
  refine ⟨G.map hρ f Q, G.base_change_map_ideal_hom_spec hρ f hy, ?_⟩
  have hP : G.map hρ f P = P := by
    refine gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.ext ?_ hx
    have := G.base_change_map_ideal_hom_spec hρ f hx
    simpa only [hfx] using this
  obtain ⟨z, hz⟩ : ∃ z, (P - Q).compatibility_condition_extension_data_boundedness z := ⟨_, gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation _⟩
  have hfz := G.base_change_map_ideal_hom_spec hρ f hz
  rw [map_sub, hP] at hfz
  refine (hfz.membership_iff_range_subset hσ).2 fun i => ?_
  have hcomp := congrArg (fun φ : MvPolynomial (Fin (r + 1)) k →ₐ[k] E => φ (σ i)) (MvPolynomial.comp_aeval z f)
  simp only [AlgHom.comp_apply] at hcomp
  rw [← hcomp, (hz.membership_iff_range_subset hσ).1 hPQ i, map_zero]

end valuation_height_bounds_4.derivation_height_main.power_derivative_property
