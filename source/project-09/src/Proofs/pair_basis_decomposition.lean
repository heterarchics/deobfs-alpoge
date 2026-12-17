import Proofs.ring_hom_witness_transfer

noncomputable section

namespace bounded_height_framework.computable_polynomial_axioms_and_schanuel.rational_function_pair_decomposition

open MvPolynomial V.extended_scheme_height_properties V.algebraic_independence_bounding Module diophantine_approximation_height_bounds

theorem poly_eval_nonzero_from_specialization (hL : eval_ring_homomorphism_properties) {K : Type} [CommRing K] (Q : signed_nat_list) (a : K) (y : ℕ → K)
    (h1 : (Q.expand_by_count 0).val (cons_nat a y) ≠ 0) : Q.val (cons_nat Polynomial.X fun i => Polynomial.C (y i)) ≠ 0 := by
  intro hq
  let w : ℕ → Polynomial K := cons_nat Polynomial.X fun i => Polynomial.C (y i)
  change Q.val w = 0 at hq
  have hw : ((Polynomial.aeval a : Polynomial K →ₐ[K] K) : Polynomial K →+* K) ∘ w = cons_nat a y := by
    funext i
    cases i <;> simp [w]
  have hd := derivation_chain_rule_poly_type hL (Polynomial.derivative' (R := K)) w {0} ?_ Q
  · rw [hq, map_zero, Finset.sum_singleton] at hd
    have h2 : (Q.expand_by_count 0).val w = 0 := by simpa [w] using hd.symm
    have h3 := ring_hom_commutes_with_poly_eval_alt ((Polynomial.aeval a : Polynomial K →ₐ[K] K) : Polynomial K →+* K) w (Q.expand_by_count 0)
    rw [h2, hw, map_zero] at h3
    exact h1 h3.symm
  · intro i hi
    cases i with
    | zero => simp at hi
    | succ i => simp [w]

theorem pair_membership_in (P : Pair) (b : Fin (P.M + 1)) (q : PrimeSpectrum (P.adjoin_subalgebra b)) {y : P.K}
    (h : y ∈ P.adjoin_subalgebra b) : P.not_in_prime_condition b q y :=
  ⟨1, (Ideal.ne_top_iff_one _).1 q.isPrime.ne_top, by simpa using h⟩

variable {c : certificate_type} {N : ℕ} {T : List ℕ} {η : ℕ → ℂ} (boolean_component_weight : c.good_hypotheses N T η) (hT : ∀ i ∈ T, i < N)

include boolean_component_weight in
theorem rank_eq_witness_rank : c.2.1.length - 1 + 1 = c.2.1.length := by
  have := second_component_nonempty boolean_component_weight
  omega

abbrev shifted_pair (δ : Basis (Fin T.length) (intermediate_field_rational_function_pair_decomposition c N T η) (Derivation ℚ (intermediate_field_rational_function_pair_decomposition c N T η) (intermediate_field_rational_function_pair_decomposition c N T η))) : Pair where
  K := intermediate_field_rational_function_pair_decomposition c N T η
  M := c.2.1.length - 1
  x j := generator_in_field c N T η j
  x_zero := by
    show generator_in_field c N T η ((0 : Fin _) : ℕ) = 1
    rw [Fin.val_zero]
    exact Subtype.ext boolean_component_weight.2.1
  x_ne b h := (boolean_component_weight.2.2.2.1 b (by have := b.2; have := second_component_nonempty boolean_component_weight; omega)).1 (congrArg Subtype.val h)
  adjoin_eq_top_2 := adjoin_fin_range_top c N T η (rank_eq_witness_rank boolean_component_weight)
  n := T.length
  shift_deriv := δ
  r := 1
  g _ := 1
  deg _ := 0
  homogeneous _ := isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

variable (δ : Basis (Fin T.length) (intermediate_field_rational_function_pair_decomposition c N T η) (Derivation ℚ (intermediate_field_rational_function_pair_decomposition c N T η) (intermediate_field_rational_function_pair_decomposition c N T η)))
  (hδ : ∀ l a, δ l (eta_T_in_field boolean_component_weight hT a) = if l = a then 1 else 0)

theorem ratio_in_pair_set (b : Fin ((shifted_pair boolean_component_weight δ).M + 1)) (j : ℕ) :
    generator_in_field c N T η j / generator_in_field c N T η b ∈ (shifted_pair boolean_component_weight δ).adjoin_subalgebra b := by
  by_cases h : j < (shifted_pair boolean_component_weight δ).M + 1
  · exact Algebra.subset_adjoin ⟨⟨j, h⟩, rfl⟩
  · rw [generator_vanishes c N T η (by have := second_component_nonempty boolean_component_weight; have h2 : ¬ j < c.2.1.length - 1 + 1 := h; omega), zero_div]
    exact zero_mem _

include hδ in
theorem pair_holds (hL : eval_ring_homomorphism_properties) (h_val_bound_5 : property_v_pair_membership) {i : ℕ} (hi : i < T.length + 1) :
    (shifted_pair boolean_component_weight δ).decomposition_property c.2.2.2.1 0 (rational_function_eval_rational_function_pair_decomposition c N T η i) := by
  apply h_val_bound_5
  intro b q
  have hb : (b : ℕ) < c.2.1.length := by
    have h2 : (b : ℕ) < c.2.1.length - 1 + 1 := b.2
    have := second_component_nonempty boolean_component_weight
    omega
  refine ⟨_, fun a => ((((c.2.2.2.2.2.2.getD i []).getD b (0, [])).1 : ℕ) + 1 : intermediate_field_rational_function_pair_decomposition c N T η)⁻¹ *
      (((c.2.2.2.2.2.2.getD i []).getD b (0, [])).2[a]).1.val (fun j => generator_in_field c N T η j / generator_in_field c N T η b),
    fun a k l => generator_in_field c N T η (((((c.2.2.2.2.2.2.getD i []).getD b (0, [])).2[a]).2.getD k []).getD l 0) /
      generator_in_field c N T η b, fun a => pair_membership_in _ _ _ ?_, fun a k l => pair_membership_in _ _ _ ?_,
    expansion_rational_function_pair_decomposition boolean_component_weight hT δ hδ hL hi hb⟩
  · refine mul_mem ?_ (poly_val_mem_subalgebra _ _ (fun j => ratio_in_pair_set boolean_component_weight δ b j) _)
    have e : ((((c.2.2.2.2.2.2.getD i []).getD b (0, [])).1 : ℕ) + 1 : intermediate_field_rational_function_pair_decomposition c N T η)⁻¹ =
        algebraMap ℚ (intermediate_field_rational_function_pair_decomposition c N T η) ((((c.2.2.2.2.2.2.getD i []).getD b (0, [])).1 : ℚ) + 1)⁻¹ := by
      simp
    rw [e]
    exact Subalgebra.algebraMap_mem _ _
  · exact ratio_in_pair_set boolean_component_weight δ b _

end bounded_height_framework.computable_polynomial_axioms_and_schanuel.rational_function_pair_decomposition

