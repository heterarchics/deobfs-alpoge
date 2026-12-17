import Proofs.pair_basis_decomposition

noncomputable section

namespace bounded_height_framework.computable_polynomial_axioms_and_schanuel.rational_function_pair_decomposition

open MvPolynomial V.extended_scheme_height_properties V.algebraic_independence_bounding Module diophantine_approximation_height_bounds

variable {c : certificate_type} {N : ℕ} {T : List ℕ} {η : ℕ → ℂ} (boolean_component_weight : c.good_hypotheses N T η) (hT : ∀ i ∈ T, i < N)
  (δ : Basis (Fin T.length) (intermediate_field_rational_function_pair_decomposition c N T η) (Derivation ℚ (intermediate_field_rational_function_pair_decomposition c N T η) (intermediate_field_rational_function_pair_decomposition c N T η)))
  (hδ : ∀ l a, δ l (eta_T_in_field boolean_component_weight hT a) = if l = a then 1 else 0)

include boolean_component_weight hT in
theorem finite_set_injection_to_nat (hg : good_hypothesis T η) (l : Fin T.length) :
    ∃ j : Fin ((shifted_pair boolean_component_weight δ).M + 1), generator_in_field c N T η j = eta_T_in_field boolean_component_weight hT l := by
  have kernel_nonzero : eta_T_in_field boolean_component_weight hT l ≠ 0 := (algebraic_independent_of_generators boolean_component_weight hT hg).ne_zero l
  rcases boolean_component_weight.2.2.2.2.1 (T.get l) (hT _ (List.get_mem _ _)) with h | ⟨j, hj, h⟩
  · exact absurd (Subtype.ext h) kernel_nonzero
  · refine ⟨⟨j, ?_⟩, Subtype.ext h.symm⟩
    show j < c.2.1.length - 1 + 1
    have := second_component_nonempty boolean_component_weight
    omega

variable (T' : Fin T.length → Fin ((shifted_pair boolean_component_weight δ).M + 1)) (hT' : ∀ l, generator_in_field c N T η (T' l) = eta_T_in_field boolean_component_weight hT l)

include hδ hT' in
theorem product_inverse_identity_rational_function_pair_decomposition : (shifted_pair boolean_component_weight δ).determinant_ratio ((shifted_pair boolean_component_weight δ).x ∘ T') = ∏ l, (eta_T_in_field boolean_component_weight hT l)⁻¹ := by
  rw [Pair.determinant_ratio, ← Matrix.det_diagonal]
  congr 1
  ext a l
  simp only [Function.comp_apply, hT', Matrix.of_apply, Matrix.diagonal_apply]
  rw [hδ]
  by_cases h : a = l
  · subst h
    simp
  · simp [h, Ne.symm h]

include hT' in
theorem rational_function_degree_bound_rational_function_pair_decomposition (hC : computable_polynomial_axioms) (hB : polynomial_l1_norm_height) (hg : good_hypothesis T η) (A B : signed_nat_list) (m : ℕ) {g : ℕ}
    (hA : size A + T.length * m ≤ g) (hBs : size B ≤ g) :
    bounded_rational_expression g (shifted_pair boolean_component_weight δ).x (A.val (generator_in_field c N T η) / B.val (generator_in_field c N T η) / (∏ l, (eta_T_in_field boolean_component_weight hT l)⁻¹) ^ m) := by
  let vA : ℕ → MvPolynomial (Fin ((shifted_pair boolean_component_weight δ).M + 1)) ℤ := fun j =>
    if h : j < (shifted_pair boolean_component_weight δ).M + 1 then X ⟨j, h⟩ else 0
  have h_exists_poly : ∀ p : signed_nat_list, aeval (shifted_pair boolean_component_weight δ).x (p.val vA) = p.val (generator_in_field c N T η) := by
    intro p
    rw [← AlgHom.coe_toRingHom, ring_hom_commutes_with_poly_eval_alt]
    congr 1
    funext j
    by_cases h : j < (shifted_pair boolean_component_weight δ).M + 1
    · simp only [Function.comp_apply, vA, h, ↓reduceDIte, AlgHom.coe_toRingHom, aeval_X]
    · simp only [Function.comp_apply, vA, h, ↓reduceDIte, map_zero]
      have h2 : ¬ j < c.2.1.length - 1 + 1 := h
      have := second_component_nonempty boolean_component_weight
      exact (generator_vanishes c N T η (by omega)).symm
  have va_cases : ∀ k, vA k = 0 ∨ ∃ t, vA k = X t := fun k => by
    by_cases h : k < (shifted_pair boolean_component_weight δ).M + 1
    · exact Or.inr ⟨⟨k, h⟩, by simp only [vA, h, ↓reduceDIte]⟩
    · exact Or.inl (by simp only [vA, h, ↓reduceDIte])
  have kernel_nonzero : ∀ l, eta_T_in_field boolean_component_weight hT l ≠ 0 := (algebraic_independent_of_generators boolean_component_weight hT hg).ne_zero
  by_cases hB0 : B.val (generator_in_field c N T η) = 0
  · refine ⟨0, 1, (hB _ (Fin 1) g g 0 0).2.1, degree_bound_of_one_degree_valuation_growth_lemmas hB g, by simp, ?_⟩
    simp [hB0]
  · refine ⟨A.val vA * ∏ l, X (T' l) ^ m, B.val vA, ?_, poly_degree_monotone_algebraic_independence_bounding hB hBs (hC.bounded B vA va_cases), ?_, ?_⟩
    · have h3 := divisibility_product_add hB (hC.bounded A vA va_cases) (prod_powers hB Finset.univ T' m)
      rw [Finset.card_univ, Fintype.card_fin] at h3
      exact poly_degree_monotone_algebraic_independence_bounding hB hA h3
    · rwa [h_exists_poly]
    · rw [map_mul, h_exists_poly, h_exists_poly, map_prod]
      simp only [map_pow, aeval_X, hT']
      rw [Finset.prod_inv_distrib, inv_pow, div_inv_eq_mul, Finset.prod_pow]
      field_simp

include hδ hT' in
theorem indexed_rational_function_bound (hC : computable_polynomial_axioms) (hB : polynomial_l1_norm_height) (hg : good_hypothesis T η) {g : ℕ} (i : ℕ)
    (hA : size (c.2.2.2.2.1.getD i ([], [])).1 + T.length * c.2.2.2.1 ≤ g)
    (hBs : size (c.2.2.2.2.1.getD i ([], [])).2 ≤ g) :
    bounded_rational_expression g (shifted_pair boolean_component_weight δ).x (rational_function_eval_rational_function_pair_decomposition c N T η i / (shifted_pair boolean_component_weight δ).determinant_ratio ((shifted_pair boolean_component_weight δ).x ∘ T') ^ c.2.2.2.1) := by
  rw [product_inverse_identity_rational_function_pair_decomposition boolean_component_weight hT δ hδ T' hT']
  exact rational_function_degree_bound_rational_function_pair_decomposition boolean_component_weight hT δ T' hT' hC hB hg _ _ _ hA hBs

include hT' in
theorem composed_evaluation_predicate (hL : eval_ring_homomorphism_properties) (hC : computable_polynomial_axioms) (hB : polynomial_l1_norm_height) {g : ℕ} (b : Fin ((shifted_pair boolean_component_weight δ).M + 1))
    (hQ : size (c.2.2.1.getD b []) ≤ g) : bounded_dependence_with_constant g ((shifted_pair boolean_component_weight δ).x ∘ T') ((shifted_pair boolean_component_weight δ).x b) := by
  have hb : (b : ℕ) < c.2.1.length := by
    have h2 : (b : ℕ) < c.2.1.length - 1 + 1 := b.2
    have := second_component_nonempty boolean_component_weight
    omega
  obtain ⟨-, hs0, hs1⟩ := boolean_component_weight.2.2.2.1 b hb
  let term_jmicmq : ℕ → MvPolynomial (Option (Fin T.length)) ℤ :=
    cons_nat (X none) fun k => if h : k < T.length then X (some ⟨k, h⟩) else 0
  have h_zmod2 : ∀ k, term_jmicmq k = 0 ∨ ∃ t, term_jmicmq k = X t := by
    intro k
    cases k with
    | zero => exact Or.inr ⟨none, rfl⟩
    | succ k =>
      by_cases h : k < T.length
      · exact Or.inr ⟨some ⟨k, h⟩, by simp [term_jmicmq, h]⟩
      · exact Or.inl (by simp [term_jmicmq, h])
  let ψ : MvPolynomial (Option (Fin T.length)) ℤ →+* intermediate_field_rational_function_pair_decomposition c N T η :=
    ((aeval fun o : Option (Fin T.length) => o.elim ((shifted_pair boolean_component_weight δ).x b) ((shifted_pair boolean_component_weight δ).x ∘ T') :
      MvPolynomial (Option (Fin T.length)) ℤ →ₐ[ℤ] intermediate_field_rational_function_pair_decomposition c N T η) : _ →+* _)
  have homogeneous_form_eval_diophantine_approximation_main_2 : ψ ∘ term_jmicmq = cons_nat (generator_in_field c N T η b) (eta_T_extended boolean_component_weight hT) := by
    funext k
    cases k with
    | zero => simp [ψ, term_jmicmq]
    | succ k =>
      by_cases h : k < T.length
      · simp [ψ, term_jmicmq, h, eta_T_extended, hT']
      · simp [ψ, term_jmicmq, h, eta_T_extended]
  let φ : MvPolynomial (Option (Fin T.length)) ℤ →+* Polynomial (intermediate_field_rational_function_pair_decomposition c N T η) :=
    ((aeval fun o : Option (Fin T.length) => o.elim Polynomial.X fun l => Polynomial.C (eta_T_in_field boolean_component_weight hT l) :
      MvPolynomial (Option (Fin T.length)) ℤ →ₐ[ℤ] Polynomial (intermediate_field_rational_function_pair_decomposition c N T η)) : _ →+* _)
  have hφ : φ ∘ term_jmicmq = cons_nat Polynomial.X fun k => Polynomial.C (eta_T_extended boolean_component_weight hT k) := by
    funext k
    cases k with
    | zero => simp [φ, term_jmicmq]
    | succ k =>
      by_cases h : k < T.length
      · simp [φ, term_jmicmq, h, eta_T_extended]
      · simp [φ, term_jmicmq, h, eta_T_extended]
  refine ⟨(c.2.2.1.getD b []).val term_jmicmq, fun h0 => poly_eval_nonzero_from_specialization hL (c.2.2.1.getD b []) (generator_in_field c N T η b) (eta_T_extended boolean_component_weight hT) ?_ ?_,
    poly_degree_monotone_algebraic_independence_bounding hB hQ (hC.bounded _ term_jmicmq h_zmod2), ?_⟩
  · intro e
    apply hs1
    rw [← inclusion_generator, ← polynomial_eval_commute boolean_component_weight hT, e, map_zero]
  · have h3 := ring_hom_commutes_with_poly_eval_alt φ term_jmicmq (c.2.2.1.getD b [])
    rw [h0, map_zero, hφ] at h3
    exact h3.symm
  · have h3 := ring_hom_commutes_with_poly_eval_alt ψ term_jmicmq (c.2.2.1.getD b [])
    rw [homogeneous_form_eval_diophantine_approximation_main_2] at h3
    exact h3.trans (sigma_map_injective c N T η ((polynomial_eval_commute boolean_component_weight hT _ _).trans (hs0.trans (map_zero _).symm)))

end bounded_height_framework.computable_polynomial_axioms_and_schanuel.rational_function_pair_decomposition

