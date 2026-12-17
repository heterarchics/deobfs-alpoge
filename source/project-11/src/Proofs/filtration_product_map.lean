import Proofs.frobenius_substitution_ideal
import Proofs.polynomial_complexity_bounds

section

noncomputable section

namespace multivariate_polynomial_homogeneous.witt_vector_polynomial_bounds

open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial multivariate_polynomial_homogeneous.graded_ideal_witt_constructions
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

section Helpers

variable {p : ℕ}

private theorem null_step_one [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ}
    {rr : witt_vector_family p κ (computable_with_exp_bound K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → computable_with_exp_bound K fun _ : ι => n}
    {j : ℕ} {x : computable_with_exp_bound K fun _ : ι => n} (h1 : x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 k)
    (h2 : x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ bounded_height_framework.evaluation_submodule_bounded_height_framework p K n k rr ⊔
      bounded_height_framework.null p K n k rr τ γ U j) * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 k) :
    x ∈ bounded_height_framework.null p K n k rr τ γ U (j + 1) :=
  Submodule.mem_sup_right
    (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

private theorem submodule_product_monotone_valuation_set_filtration_properties {R A : Type} [CommSemiring R] [Semiring A] [Algebra R A]
    {M M' N N' : Submodule R A} (hM : M ≤ M') (hN : N ≤ N') {x : A} (hx : x ∈ M * N) :
    x ∈ M' * N' :=
  mul_le_mul' hM hN hx

private theorem map_preserves_filtration_product [Fact p.Prime] {d r m : ℕ} (i : Fin d)
    {M : Submodule (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (constant_dim_single_value r m))}
    {M' : Submodule (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (constant_dim_product_value d r m))}
    (hM : M.map (alg_hom_extend_index p _ d r m i).toLinearMap ≤ M') {a : ℝ} {x : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (constant_dim_single_value r m)}
    (hx : x ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_single_value r m) _ 1 a) :
    alg_hom_extend_index p _ d r m i x ∈ M' * weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_product_value d r m) _ 1 a := by
  have hN : (weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_single_value r m) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 a).map (alg_hom_extend_index p _ d r m i).toLinearMap ≤
      weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_product_value d r m) _ 1 a :=
    Submodule.map_le_iff_le_comap.2 fun Q hQ => witt_map_preserves_membership p d r m i 1 a Q hQ
  have hx' := Submodule.mem_map_of_mem (f := (alg_hom_extend_index p _ d r m i).toLinearMap) hx
  rw [Submodule.map_mul] at hx'
  exact submodule_product_monotone_valuation_set_filtration_properties hM hN hx'

private theorem map_preserves_span_filtration_join [Fact p.Prime] (d r m k : ℕ) (i : Fin d)
    (S : Set (computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (constant_dim_single_value r m))) (a b : ℝ) {x : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (constant_dim_single_value r m)}
    (hx : x ∈ Submodule.span _ S * weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_single_value r m) _ 1 a ⊔
      evaluation_submodule_from_relations p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m k * weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_single_value r m) _ 1 b) :
    alg_hom_extend_index p _ d r m i x ∈
      Submodule.span _ ((alg_hom_extend_index p _ d r m i).toLinearMap '' S) *
          weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_product_value d r m) _ 1 a ⊔
        submodule_from_eval_product_at_k p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r m k * weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_product_value d r m) _ 1 b := by
  obtain ⟨u, hu, v, boolean_component_weight, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add]
  exact add_mem (Submodule.mem_sup_left (map_preserves_filtration_product i (Submodule.map_span _ _).le hu))
    (Submodule.mem_sup_right
      (map_preserves_filtration_product i (witt_map_ideal_bound p d r m k i) boolean_component_weight))

private theorem map_span_power_filtration_bound [Fact p.Prime] (d r m k G : ℕ) (i : Fin d) :
    (Submodule.span (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {eval_X_at_element p _ r m bounded_height_framework.height_bound_monomial_system.index_type_convenience.constant_1 ^ G} ⊔
        evaluation_submodule_from_relations p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m k).map (alg_hom_extend_index p _ d r m i).toLinearMap ≤
      Submodule.span (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {map_stab p (constant_dim_product_value d r m) _ (X (bounded_height_framework.height_bound_monomial_system.index_type_convenience.constant_1, i)) ^ G} ⊔
        submodule_from_eval_product_at_k p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r m k := by
  rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton]
  refine sup_le_sup (le_of_eq ?_) (witt_map_ideal_bound p d r m k i)
  rw [AlgHom.toLinearMap_apply, map_pow, eval_X_at_element, witt_map_frobenius_compat, rename_X]

private theorem product_in_filtration_ideal [Fact p.Prime] {d r s l m κ k : ℕ} (τ : bounded_height_framework.height_bound_monomial_system.index_type_convenience r → ℝ)
    (hk : d * (complexity_bound_witt_vector_polynomial_bounds_2 r s l m + bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core m * (l - (2 * s + 1))) ≤ k)
    (g : Fin d → computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (constant_dim_product_value d r m))
    (hg : ∀ i, g i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_product_value d r m) _ 1 (complexity_bound_witt_vector_polynomial_bounds_2 r s l m) ∧
      g i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_product_value d r m) _ (fun x => τ x.1) (weighted_trace_sum r s l m τ) ∧
      g i ∈ (Submodule.span _
          {map_stab p (constant_dim_product_value d r m) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (bounded_height_framework.height_bound_monomial_system.index_type_convenience.constant_1, i)) ^ (bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core
              m * (l - (2 * s + 1)))} ⊔
        submodule_from_eval_product_at_k p _ d r m k) *
          weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_product_value d r m) _ 1 (complexity_bound_witt_vector_polynomial_bounds_2 r s l m)) :
    ∏ i, g i ∈ bounded_height_framework.height_bound_monomial_system.null_submodule_family p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r m k τ (bounded_height_framework.height_bound_monomial_system.indicator_nnreal_module_map_teichmuller d r s l m κ τ) (bounded_height_framework.height_bound_monomial_system.degree_sequence d s l m κ)
        1 := by
  classical
  set G := bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core m * (l - (2 * s + 1))
  have hG : (0 : ℝ) ≤ G := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ complexity_bound_witt_vector_polynomial_bounds_2 r s l m := Nat.cast_nonneg _
  have h_k_le_d : (d : ℝ) * (complexity_bound_witt_vector_polynomial_bounds_2 r s l m + G) ≤ k := by exact_mod_cast hk
  have moller_character_formula : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hA : ∀ i : Fin d, Submodule.span (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
      {map_stab p (constant_dim_product_value d r m) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (bounded_height_framework.height_bound_monomial_system.index_type_convenience.constant_1, i)) ^ G} ≤
        weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_product_value d r m) _ 1 G := fun i => by
    have hX : map_stab p (constant_dim_product_value d r m) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (bounded_height_framework.height_bound_monomial_system.index_type_convenience.constant_1, i)) ∈
        weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_product_value d r m) _ 1 1 := by
      simpa using homogeneous_poly_in_degree_filtration (p := p) (fun _ => Nat.le_add_left 1 m)
        (isHomogeneous_X (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (bounded_height_framework.height_bound_monomial_system.index_type_convenience.constant_1, i))
    exact (Submodule.span_singleton_le_iff_mem _ _).2 (by simpa using pow_mem_valuation_set_graded_ideal_witt_constructions_2 hX G)
  have hy : ∀ i, g i ∈ Submodule.span (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
      {map_stab p (constant_dim_product_value d r m) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (bounded_height_framework.height_bound_monomial_system.index_type_convenience.constant_1, i)) ^ G} *
        weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_product_value d r m) _ 1 (complexity_bound_witt_vector_polynomial_bounds_2 r s l m) ⊔
      submodule_from_eval_product_at_k p _ d r m k *
        weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_product_value d r m) _ 1 (complexity_bound_witt_vector_polynomial_bounds_2 r s l m) := fun i => by
    rw [← Submodule.sup_mul]; exact (hg i).2.2
  have hP := (product_bound_finite_family (submodule_from_eval_product_at_k p _ d r m k) _ g
    (β := G + complexity_bound_witt_vector_polynomial_bounds_2 r s l m) le_rfl (by linarith) (by linarith) hA hy (fun i => (hg i).1)
    Finset.univ).2
  rw [Finset.card_univ, Fintype.card_fin] at hP
  refine null_step_one (rr := eval_map_fin7_product_relations p _ d r m) (j := 0) ?_ ?_ fun _ => ?_
  · refine ball_monotonicity (product_in_valued_set _ g _ fun i _ => (hg i).1) ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith [mul_nonneg moller_character_formula hG]
  · refine ball_monotonicity (product_in_valued_set _ g _ fun i _ => (hg i).2.1) (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, bounded_height_framework.height_bound_monomial_system.indicator_nnreal_module_map_teichmuller,
      weighted_trace_sum]
    push_cast; ring
  · obtain ⟨u, hu, v, boolean_component_weight, huv⟩ := Submodule.mem_sup.1 hP
    rw [← huv]
    refine add_mem (submodule_product_monotone_valuation_set_filtration_properties ?_ (ball_monotone_inclusion (by nlinarith [mul_nonneg moller_character_formula hG])) hu)
      (submodule_product_monotone_valuation_set_filtration_properties (le_sup_right.trans le_sup_left) (ball_monotone_inclusion (by linarith)) boolean_component_weight)
    rw [Submodule.prod_span_singleton, Finset.prod_pow]
    exact le_sup_left.trans le_sup_left

end Helpers

theorem homogeneous_poly_filtration_membership (s l m κ d r k : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) (hl : 2 * s + 1 ≤ l)
    (hk : bounded_height_framework.height_bound_monomial_system.threshold_k d r s l m κ ≤ k) (p : ℕ) [Fact p.Prime] (hp : k < p)
    (h : MvPolynomial (Fin 2) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (δ : ℕ) (h0 : h ≠ 0) (hh : h.IsHomogeneous δ)
    (hδ : δ ≤ κ) (h_analytic_at_4 : map_stab p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) h ∈ span_product_submodule p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) m (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ)
    (τ : bounded_height_framework.height_bound_monomial_system.index_type_convenience r → ℝ) (hτ : ∀ x, 0 ≤ τ x) :
    map_stab p (constant_dim_product_value d r m) _ (split_product_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r h κ δ 0) ∈
      (bounded_height_framework.height_bound_monomial_system.null_submodule_family p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r m k τ (bounded_height_framework.height_bound_monomial_system.indicator_nnreal_module_map_teichmuller d r s l m κ τ) (bounded_height_framework.height_bound_monomial_system.degree_sequence d s l m κ) 1 ⊔
          submodule_from_eval_product_at_k p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r m k) *
        weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_product_value d r m) _ 1 ((bounded_height_framework.height_bound_monomial_system.threshold_k d r s l m κ / 2 : ℕ) : ℝ) := by
  obtain ⟨norm_inv_two_real_le_one, -, h_mul_le_mul_14⟩ := bound_triple_inequality_witt_vector_polynomial_bounds_2 s l m κ d r hd hr
  have htd : h.totalDegree ≤ δ := (hh.totalDegree h0).le
  set y := map_stab p (constant_dim_single_value r m) _
    (aeval (![X bounded_height_framework.height_bound_monomial_system.index_type_convenience.a, X bounded_height_framework.height_bound_monomial_system.index_type_convenience.c - X bounded_height_framework.height_bound_monomial_system.index_type_convenience.a] : Fin 2 → MvPolynomial
        (bounded_height_framework.height_bound_monomial_system.index_type_convenience r) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) h)
  have house_one_le_one_house_function_and_theta_polynomials := eval_in_span_or_module p r s l m k hr hl (by omega) (by omega) τ hτ h δ htd
    h_analytic_at_4
  have h_le_hi : map_stab p (constant_dim_product_value d r m) _ (split_product_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r h κ δ 0) =
      ∏ i, alg_hom_extend_index p _ d r m i y := by
    simp [split_product_polynomial, y, witt_map_frobenius_compat, frobenius_component_formula]
  rw [h_le_hi]
  have hg0 : (0 : ℝ) ≤ degree_formula_value r s l m := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ complexity_bound_witt_vector_polynomial_bounds_2 r s l m := Nat.cast_nonneg _
  have h_mul_nonneg_2 : (0 : ℝ) ≤ r * δ := by positivity
  have moller_character_formula : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hA : ∀ i,
      Submodule.span (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ((alg_hom_extend_index p _ d r m i).toLinearMap '' constrained_submodule_set p r s l m k τ) ≤
        weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_product_value d r m) _ 1 (complexity_bound_witt_vector_polynomial_bounds_2 r s l m) := fun i =>
    Submodule.span_le.2 (by rintro _ ⟨Q, hQ, rfl⟩; exact witt_map_preserves_membership p d r m i 1 _ Q hQ.2.1)
  have hP := (product_bound_finite_family (submodule_from_eval_product_at_k p _ d r m k)
    (fun i => Submodule.span _ ((alg_hom_extend_index p _ d r m i).toLinearMap '' constrained_submodule_set p r s l m k τ))
    (fun i => alg_hom_extend_index p _ d r m i y)
    (β := complexity_bound_witt_vector_polynomial_bounds_2 r s l m + (2 * degree_formula_value r s l m + ((r : ℝ) + 1) * δ)) le_rfl
    (by nlinarith) (by nlinarith) hA (fun i => map_preserves_span_filtration_join d r m k i _ _ _ house_one_le_one_house_function_and_theta_polynomials)
    (fun i => witt_map_preserves_membership p d r m i 1 _ _ (polynomial_eval_in_module p _ r m h δ htd))
    Finset.univ).2
  rw [Finset.card_univ, Fintype.card_fin] at hP
  have hb := (Nat.cast_le (α := ℝ)).2 (half_bound_inequality d r s l m κ δ hd hr hδ)
  push_cast at hb
  have evaluate_at_infty : ∏ i, Submodule.span (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
      ((alg_hom_extend_index p _ d r m i).toLinearMap '' constrained_submodule_set p r s l m k τ) ≤
        bounded_height_framework.height_bound_monomial_system.null_submodule_family p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r m k τ (bounded_height_framework.height_bound_monomial_system.indicator_nnreal_module_map_teichmuller d r s l m κ τ) (bounded_height_framework.height_bound_monomial_system.degree_sequence d s l m κ) 1 :=
            by
    rw [Submodule.prod_span]
    refine Submodule.span_le.2 fun z hz => ?_
    obtain ⟨g, hg, rfl⟩ := (Set.mem_finsetProd _ _ _).1 hz
    refine product_in_filtration_ideal τ ((linear_bound_inequality_witt_vector_polynomial_bounds_2 d r s l m κ hr).trans hk) g fun i => ?_
    obtain ⟨Q, hQ, h_mem_univ⟩ := hg (Finset.mem_univ i)
    rw [← h_mem_univ]
    exact ⟨witt_map_preserves_membership p d r m i 1 _ Q hQ.2.1, witt_map_preserves_membership p d r m i τ _ Q hQ.2.2,
      map_preserves_filtration_product i (map_span_power_filtration_bound d r m k _ i) hQ.1⟩
  obtain ⟨u, hu, v, boolean_component_weight, huv⟩ := Submodule.mem_sup.1 hP
  rw [← huv]
  refine add_mem (submodule_product_monotone_valuation_set_filtration_properties (evaluate_at_infty.trans le_sup_left) (ball_monotone_inclusion ?_) hu)
    (submodule_product_monotone_valuation_set_filtration_properties le_sup_right (ball_monotone_inclusion ?_) boolean_component_weight)
  · nlinarith [mul_nonneg moller_character_formula hK0]
  · nlinarith

end multivariate_polynomial_homogeneous.witt_vector_polynomial_bounds
