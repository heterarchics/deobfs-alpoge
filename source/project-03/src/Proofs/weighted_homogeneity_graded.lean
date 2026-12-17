module
public import Proofs.frobenius_weighted_homogeneity
public import Proofs.weight_submodule_monotone

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section
variable (p : ℕ) [Fact p.Prime]

theorem basis_elem_zero_val (i : Fin 2) : monomial_weight p (pair_to_fin2 i 0) = 1 / (p : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  show (p : ℝ) ^ (((0 : Fin 2) : ℕ) + 1) / (p : ℝ) ^ 2 = 1 / p
  rw [Fin.val_zero, zero_add, pow_one, pow_two, div_mul_eq_div_div, div_self hp]

theorem basis_elem_one_val (i : Fin 2) : monomial_weight p (pair_to_fin2 i 1) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  show (p : ℝ) ^ (((1 : Fin 2) : ℕ) + 1) / (p : ℝ) ^ 2 = 1
  rw [Fin.val_one]
  exact div_self (pow_ne_zero _ hp)

theorem power_of_basis_elem_zero_in_weighted_homog (a b : ℕ) (i : Fin 2) (k : ℕ) :
    (X (pair_to_fin2 i 0) ^ k : computable_with_exp_bound (base_ring_p p) uniform_degree_two) ∈ weight_eq_submodule p uniform_degree_two (base_ring_p p) (pair_to_real_vector a b) (k * (pair_to_real_vector a b i / p)) := by
  have h := pow_mem_valuation_set_graded_ideal_witt_constructions_4 (weight_submodule_polynomial_decomposition.ghost_component_membership (p := p) (K := base_ring_p p) (pair_to_real_vector a b) (pair_to_fin2 i 0)) k
  rw [basis_elem_zero_val, mul_one_div] at h
  exact h

theorem basis_elem_one_in_weighted_homog (a b : ℕ) (i : Fin 2) :
    (X (pair_to_fin2 i 1) : computable_with_exp_bound (base_ring_p p) uniform_degree_two) ∈ weight_eq_submodule p uniform_degree_two (base_ring_p p) (pair_to_real_vector a b) (pair_to_real_vector a b i) := by
  have h := weight_submodule_polynomial_decomposition.ghost_component_membership (p := p) (K := base_ring_p p) (pair_to_real_vector a b) (pair_to_fin2 i 1)
  rw [basis_elem_one_val, mul_one] at h
  exact h

theorem lo_map_weighted_homogeneous {a b w : ℕ} {f : mv_poly_ring_weighted_homogeneity_frobenius_approximation p} (hf : f.IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) w) :
    lo p f ∈ weight_eq_submodule p uniform_degree_two (base_ring_p p) (pair_to_real_vector a b) ((w : ℝ) / p) := by
  classical
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hw : Finsupp.weight (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) m = w := hf (mem_support_iff.1 hm)
  have hw' : ((m 0 * a + m 1 * b : ℕ) : ℝ) = w := by
    rw [← hw, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
    simp [bounded_height_framework.diophantine_approximation_bounds_2.wt]
  have h_nat_degree_bound_3 : lo p (monomial m (f.coeff m)) = f.coeff m • (X (pair_to_fin2 0 0) ^ m 0 * X (pair_to_fin2 1 0) ^ m 1) := by
    rw [smul_eq_C_mul, monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp [lo]
  rw [h_nat_degree_bound_3]
  refine Submodule.smul_mem _ _ ?_
  have h := mul_mem_valuation_set_graded_ideal_witt_constructions_4 (power_of_basis_elem_zero_in_weighted_homog p a b 0 (m 0)) (power_of_basis_elem_zero_in_weighted_homog p a b 1 (m 1))
  have e0 : pair_to_real_vector a b 0 = (a : ℝ) := rfl
  have e1 : pair_to_real_vector a b 1 = (b : ℝ) := rfl
  have hd : (w : ℝ) / p = (m 0 : ℝ) * (pair_to_real_vector a b 0 / p) + (m 1 : ℝ) * (pair_to_real_vector a b 1 / p) := by
    rw [← hw', e0, e1]
    push_cast
    ring
  rw [hd]
  exact h

theorem specific_element_in_graded_component (a b : ℕ) : artin_schreier_polynomial_weighted_homogeneity_frobenius_approximation p a b ∈ weight_eq_submodule p uniform_degree_two (base_ring_p p) (pair_to_real_vector a b) ((a : ℝ) + b) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hx : ∀ i j : Fin 2, (X (pair_to_fin2 i 0) ^ p * X (pair_to_fin2 j 1) : computable_with_exp_bound (base_ring_p p) uniform_degree_two) ∈
      weight_eq_submodule p uniform_degree_two (base_ring_p p) (pair_to_real_vector a b) (pair_to_real_vector a b i + pair_to_real_vector a b j) := by
    intro i j
    have h := mul_mem_valuation_set_graded_ideal_witt_constructions_4 (power_of_basis_elem_zero_in_weighted_homog p a b i p) (basis_elem_one_in_weighted_homog p a b j)
    have hd : pair_to_real_vector a b i + pair_to_real_vector a b j = (p : ℝ) * (pair_to_real_vector a b i / p) + pair_to_real_vector a b j := by
      rw [mul_div_cancel₀ _ hp]
    rw [hd]
    exact h
  have e : ((a : ℝ) + b) = pair_to_real_vector a b 1 + pair_to_real_vector a b 0 := by
    show (a : ℝ) + b = b + a
    ring
  have e' : ((a : ℝ) + b) = pair_to_real_vector a b 0 + pair_to_real_vector a b 1 := rfl
  unfold artin_schreier_polynomial_weighted_homogeneity_frobenius_approximation
  refine Submodule.sub_mem _ ?_ ?_
  · rw [mul_assoc, C_mul', e]
    exact Submodule.smul_mem _ _ (hx 1 0)
  · rw [mul_assoc, C_mul', e']
    exact Submodule.smul_mem _ _ (hx 0 1)

theorem of_constant_polynomial (a b : ℕ) (f : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) : pair_shift p a b (Polynomial.C f) = lo p f := by
  show Polynomial.eval₂ (lo p).toRingHom (artin_schreier_polynomial_weighted_homogeneity_frobenius_approximation p a b) (Polynomial.C f) = lo p f
  rw [Polynomial.eval₂_C]
  rfl

theorem in_graded_component {a b E : ℕ} {Q : poly_over_mv_poly p} (hQ : weighted_homogeneous_degree_bound_weighted_homogeneity_frobenius_approximation p a b E Q) :
    pair_shift p a b Q ∈ weight_eq_submodule p uniform_degree_two (base_ring_p p) (pair_to_real_vector a b) ((E : ℝ) / p) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  show Polynomial.eval₂ (lo p).toRingHom (artin_schreier_polynomial_weighted_homogeneity_frobenius_approximation p a b) Q ∈ _
  rw [Polynomial.eval₂_eq_sum_range]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases h0 : Q.coeff i = 0
  · rw [h0, map_zero, zero_mul]
    exact Submodule.zero_mem _
  · have hle : p * (a + b) * i ≤ E := by
      by_contra hlt
      exact h0 ((hQ i).2 (lt_of_not_ge hlt))
    have h1 := mul_mem_valuation_set_graded_ideal_witt_constructions_4 (lo_map_weighted_homogeneous p (hQ i).1) (pow_mem_valuation_set_graded_ideal_witt_constructions_4 (specific_element_in_graded_component p a b) i)
    have hd : (E : ℝ) / p = ((E - p * (a + b) * i : ℕ) : ℝ) / p + i * ((a : ℝ) + b) := by
      rw [Nat.cast_sub hle]
      push_cast
      field_simp
      try ring
    rw [hd]
    exact h1

end

theorem map_preserves_weighted_homogeneity_gaussian_theta_transformations {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {w : Fin 2 → ℕ} {n : ℕ}
    {φ : MvPolynomial (Fin 2) R} (h : φ.IsWeightedHomogeneous w n) : (map f φ).IsWeightedHomogeneous w n := by
  intro m hm
  rw [coeff_map] at hm
  exact h fun h0 => hm (by rw [h0, map_zero])

theorem weighted_homogeneous_partial_derivative {R : Type} [CommRing R] {w : Fin 2 → ℕ} {n : ℕ}
    {φ : MvPolynomial (Fin 2) R} (h : φ.IsWeightedHomogeneous w n) (i : Fin 2) :
    (pderiv i φ).IsWeightedHomogeneous w (n - w i) := by
  intro m hm
  rw [coeff_pderiv] at hm
  have h2 := h (left_ne_zero_of_mul hm)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega

private theorem expand_preserves_weighted_homogeneity (p : ℕ) {w : Fin 2 → ℕ} {n : ℕ} {φ : MvPolynomial (Fin 2) ℤ}
    (h : φ.IsWeightedHomogeneous w n) : (expand p φ).IsWeightedHomogeneous w (p * n) := by
  classical
  have hmem : expand p φ ∈ weightedHomogeneousSubmodule ℤ w (p * n) := by
    rw [φ.as_sum, map_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    rw [expand_monomial, mem_weightedHomogeneousSubmodule]
    exact isWeightedHomogeneous_monomial _ _ _ (by rw [map_nsmul, h (mem_support_iff.1 hm), smul_eq_mul])
  exact (mem_weightedHomogeneousSubmodule _ _ _ _).1 hmem

private theorem frobenius_weighted_homogeneous (p : ℕ) {w : Fin 2 → ℕ} {n : ℕ} {φ : MvPolynomial (Fin 2) ℤ}
    (h : φ.IsWeightedHomogeneous w n) : (frobenius_defect_divided p φ).IsWeightedHomogeneous w (p * n) := by
  classical
  have hS : (expand p φ - φ ^ p).IsWeightedHomogeneous w (p * n) := by
    have h1 := expand_preserves_weighted_homogeneity p h
    have h2 := h.pow p
    rw [smul_eq_mul] at h2
    have hmem : expand p φ - φ ^ p ∈ weightedHomogeneousSubmodule ℤ w (p * n) :=
      Submodule.sub_mem _ ((mem_weightedHomogeneousSubmodule _ _ _ _).2 h1)
        ((mem_weightedHomogeneousSubmodule _ _ _ _).2 h2)
    exact (mem_weightedHomogeneousSubmodule _ _ _ _).1 hmem
  have hmem : frobenius_defect_divided p φ ∈ weightedHomogeneousSubmodule ℤ w (p * n) := by
    unfold frobenius_defect_divided
    refine Submodule.sum_mem _ fun m hm => ?_
    rw [mem_weightedHomogeneousSubmodule]
    exact isWeightedHomogeneous_monomial _ _ _ (hS (mem_support_iff.1 hm))
  exact (mem_weightedHomogeneousSubmodule _ _ _ _).1 hmem

section
variable (p : ℕ) [Fact p.Prime]

theorem coeff_zero_bounded_by_weighted_homogeneity (const_coeff_cong : constant_coeff_congruence_weighted_homogeneity_frobenius_approximation) {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (hΦ : IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) Φ δ) :
    (eval_poly_as_witt_vector p Φ).coeff 0 ∈ weight_eq_submodule p uniform_degree_two (base_ring_p p) (pair_to_real_vector a b) ((δ : ℝ) / p) := by
  rw [const_coeff_cong p Φ]
  exact lo_map_weighted_homogeneous p (map_preserves_weighted_homogeneity_gaussian_theta_transformations _ hΦ)

theorem coeff_one_bounded_by_weighted_homogeneity (h_linear_coeff_cong : linear_coeff_congruence) {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} (ha : a ≤ δ) (hb : b ≤ δ)
    (hΦ : IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) Φ δ) :
    (eval_poly_as_witt_vector p Φ).coeff 1 ∈ weight_eq_submodule p uniform_degree_two (base_ring_p p) (pair_to_real_vector a b) (δ : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have chosen_prop : (reduce_phi_mod_p p Φ).IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) δ := map_preserves_weighted_homogeneity_gaussian_theta_transformations _ hΦ
  have log_height_bound_2 : ∀ i : Fin 2, bounded_height_framework.diophantine_approximation_bounds_2.wt a b i ≤ δ →
      lo p (pderiv i (reduce_phi_mod_p p Φ)) ^ p * X (pair_to_fin2 i 1) ∈ weight_eq_submodule p uniform_degree_two (base_ring_p p) (pair_to_real_vector a b) (δ : ℝ) := by
    intro i hi
    have h := mul_mem_valuation_set_graded_ideal_witt_constructions_4 (pow_mem_valuation_set_graded_ideal_witt_constructions_4 (lo_map_weighted_homogeneous p (weighted_homogeneous_partial_derivative chosen_prop i)) p)
      (basis_elem_one_in_weighted_homog p a b i)
    have hwi : pair_to_real_vector a b i = (bounded_height_framework.diophantine_approximation_bounds_2.wt a b i : ℝ) := by
      fin_cases i <;> rfl
    have hd : (δ : ℝ) = (p : ℝ) * (((δ - bounded_height_framework.diophantine_approximation_bounds_2.wt a b i : ℕ) : ℝ) / p) + pair_to_real_vector a b i := by
      rw [mul_div_cancel₀ _ hp, hwi, Nat.cast_sub hi]
      ring
    rw [hd]
    exact h
  have hc : lo p (reduce_frobenius_defect p Φ) ∈ weight_eq_submodule p uniform_degree_two (base_ring_p p) (pair_to_real_vector a b) (δ : ℝ) := by
    have h := lo_map_weighted_homogeneous p (map_preserves_weighted_homogeneity_gaussian_theta_transformations (Int.castRingHom (base_ring_p p)) (frobenius_weighted_homogeneous p hΦ))
    have hd : (δ : ℝ) = ((p * δ : ℕ) : ℝ) / p := by
      push_cast
      field_simp
      try ring
    rw [hd]
    exact h
  rw [h_linear_coeff_cong p Φ]
  exact Submodule.add_mem _ (Submodule.add_mem _ (log_height_bound_2 0 ha) (log_height_bound_2 1 hb)) hc

theorem decomposition_linear_plus_constant (a b : ℕ) (l m : ZMod p) (Ψ : MvPolynomial (Fin 2) ℤ) :
    ∃ v : mv_poly_ring_weighted_homogeneity_frobenius_approximation p, weighted_difference_poly p a b l m Ψ = Polynomial.C (computably_presentable_predicate_closure p l m Ψ ^ p) * Polynomial.X + Polynomial.C v := by
  haveI : CharP (base_ring_p p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (base_ring_p p)).injective p
  haveI : CharP (mv_poly_ring_weighted_homogeneity_frobenius_approximation p) p := charP_of_injective_algebraMap (MvPolynomial.C_injective (Fin 2) (base_ring_p p)) p
  refine ⟨C (algebraMap (ZMod p) (base_ring_p p) l) * (C (b : base_ring_p p) * X 1 ^ p * reduce_frobenius_defect p Ψ) -
    C (algebraMap (ZMod p) (base_ring_p p) m) * (C (a : base_ring_p p) * X 0 ^ p * reduce_frobenius_defect p Ψ), ?_⟩
  have hc : ∀ c : ZMod p, (C (algebraMap (ZMod p) (base_ring_p p) c) : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) ^ p = C (algebraMap (ZMod p) (base_ring_p p) c) := by
    intro c
    rw [← map_pow, ← map_pow, ZMod.pow_card]
  have hfr : computably_presentable_predicate_closure p l m Ψ ^ p = C (algebraMap (ZMod p) (base_ring_p p) l) * pderiv 0 (reduce_phi_mod_p p Ψ) ^ p +
      C (algebraMap (ZMod p) (base_ring_p p) m) * pderiv 1 (reduce_phi_mod_p p Ψ) ^ p := by
    unfold computably_presentable_predicate_closure
    rw [add_pow_char, mul_pow, mul_pow, hc, hc]
  rw [hfr]
  simp only [weighted_difference_poly, auxiliary_poly_b, auxiliary_poly_a, map_add, map_sub, map_mul, map_neg]
  ring

theorem eval_map_on_variable (i : Fin 2) : map_stab p uniform_degree_two (base_ring_p p) (X i) = X (pair_to_fin2 i 0) ^ p := by
  rw [map_stab, aeval_X]
  show (teichm_ller_lift p uniform_degree_two (base_ring_p p) i).coeff 0 ^ p ^ 1 = X (pair_to_fin2 i 0) ^ p
  rw [pow_one]
  rfl

private theorem lo_of_X_i (i : Fin 2) : lo p (X i) = X (pair_to_fin2 i 0) := rename_X _ _

theorem teichmuller_power_expansion (weighted_homogeneous_2 : weighted_homogeneous_polynomial_expansion) (coprime_coeff_divisibility : relprime_coefficient_divisibility) (binomial_reindex : binomial_reindexing_identity) (h_homog_coeff_id : weighted_homogeneous_coeff_identities)
    (const_coeff_cong : constant_coeff_congruence_weighted_homogeneity_frobenius_approximation) {a b δ ν T : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} {Q : poly_over_mv_poly p} (l m : ZMod p)
    (hΦ : IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) Φ δ) (hT : Q.natDegree ≤ T)
    (hr : IsRelPrime (computably_presentable_predicate_closure p l m Φ) (reduce_phi_mod_p p Φ)) (hI : coprime_factorization_condition p a b (reduce_phi_mod_p p Φ) (weighted_difference_poly p a b l m Φ) (p * ν) Q) :
    ∃ A' : ℕ → computable_with_exp_bound (base_ring_p p) uniform_degree_two, lo p ((computably_presentable_predicate_closure p l m Φ ^ p) ^ T) * pair_shift p a b Q =
      ∑ j ∈ Finset.range (ν + 1), ((eval_poly_as_witt_vector p Φ).coeff 0 ^ p) ^ (ν - j) * (eval_poly_as_witt_vector p Φ).coeff 1 ^ j * A' j := by
  obtain ⟨v, boolean_component_weight⟩ := decomposition_linear_plus_constant p a b l m Φ
  rw [boolean_component_weight] at hI
  obtain ⟨c, hc, -⟩ := weighted_homogeneous_2 p a b 0 T 0 (computably_presentable_predicate_closure p l m Φ ^ p) v Q hT
  have log_height_division_bound := coprime_coeff_divisibility p a b (p * ν) T (reduce_phi_mod_p p Φ) (computably_presentable_predicate_closure p l m Φ ^ p) v c Q (hr.pow_left) hI hT hc
  have hex : ∀ j, ∃ e : mv_poly_ring_weighted_homogeneity_frobenius_approximation p, j ≤ T → c j = reduce_phi_mod_p p Φ ^ (p * ν - p * j) * e := by
    intro j
    by_cases hj : j ≤ T
    · obtain ⟨e, he⟩ := log_height_division_bound j hj
      exact ⟨e, fun _ => he⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose e he using hex
  obtain ⟨hX, hY⟩ := h_homog_coeff_id p a b δ Φ hΦ
  have hom : pair_shift p a b (Polynomial.C (computably_presentable_predicate_closure p l m Φ ^ p) * Polynomial.X + Polynomial.C v) =
      (C (algebraMap (ZMod p) (base_ring_p p) l) * C (b : base_ring_p p) * X (pair_to_fin2 1 0) ^ p -
          C (algebraMap (ZMod p) (base_ring_p p) m) * C (a : base_ring_p p) * X (pair_to_fin2 0 0) ^ p) * (eval_poly_as_witt_vector p Φ).coeff 1 +
        (C (algebraMap (ZMod p) (base_ring_p p) m) * C (δ : base_ring_p p) * X (pair_to_fin2 0 1) -
          C (algebraMap (ZMod p) (base_ring_p p) l) * C (δ : base_ring_p p) * X (pair_to_fin2 1 1)) * (eval_poly_as_witt_vector p Φ).coeff 0 ^ p := by
    rw [← boolean_component_weight, weighted_difference_poly, map_sub, map_mul, map_mul, hX, hY, of_constant_polynomial, of_constant_polynomial]
    simp only [lo, rename_C]
    ring
  obtain ⟨A', hA'⟩ := binomial_reindex (computable_with_exp_bound (base_ring_p p) uniform_degree_two) ((eval_poly_as_witt_vector p Φ).coeff 0 ^ p) ((eval_poly_as_witt_vector p Φ).coeff 1)
    (C (algebraMap (ZMod p) (base_ring_p p) l) * C (b : base_ring_p p) * X (pair_to_fin2 1 0) ^ p -
      C (algebraMap (ZMod p) (base_ring_p p) m) * C (a : base_ring_p p) * X (pair_to_fin2 0 0) ^ p)
    (C (algebraMap (ZMod p) (base_ring_p p) m) * C (δ : base_ring_p p) * X (pair_to_fin2 0 1) -
      C (algebraMap (ZMod p) (base_ring_p p) l) * C (δ : base_ring_p p) * X (pair_to_fin2 1 1)) ν T (fun j => lo p (e j))
  refine ⟨A', ?_⟩
  rw [← hA', ← of_constant_polynomial p a b ((computably_presentable_predicate_closure p l m Φ ^ p) ^ T), ← map_mul (pair_shift p a b), hc, map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h_j_not_mem_t : j ≤ T := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hcj : lo p (c j) = ((eval_poly_as_witt_vector p Φ).coeff 0 ^ p) ^ (ν - j) * lo p (e j) := by
    rw [he j h_j_not_mem_t, map_mul, map_pow, ← const_coeff_cong p Φ, ← pow_mul, mul_tsub]
  rw [map_mul, map_pow, of_constant_polynomial, hom, hcj]

end

theorem main_approximation_expansion_under_hypotheses (h_frobenius_approx_2 : product_divides_delta_weighted_homogeneity_frobenius_approximation_3) (weighted_homogeneous_2 : weighted_homogeneous_polynomial_expansion) (coprime_coeff_divisibility : relprime_coefficient_divisibility) (binomial_reindex : binomial_reindexing_identity) (h_det_ideal : bezout_ideal_power_membership_weighted_homogeneity_frobenius_approximation_3) (h_relatively_prime_forms : two_relatively_prime_linear_forms_exist) (h_homog_coeff_id : weighted_homogeneous_coeff_identities) (const_coeff_cong : constant_coeff_congruence_weighted_homogeneity_frobenius_approximation) (h_linear_coeff_cong : linear_coeff_congruence) (term_mqibuz : coefficient_shift_in_graded_ring_weighted_homogeneity_frobenius_approximation_2) (h_approximation_expansion : weighted_homogeneity_bound) (h_vanishing_condition_2 : base_vanishing_condition) : main_approximation_expansion := by
  intro p _ a b δ ν E T Φ Q hΦ cone_satisfaction_2 hν h_intro_83 hT h_t_upper hiso hind i
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h_delta_in_p_2 : δ + 2 < p := by
    have h1 : δ + ν + 2 ≤ (δ + ν + 2) ^ 5 := Nat.le_self_pow (by norm_num) _
    omega
  have ha := hΦ.pos
  have hab := hΦ.le
  have h_det_norm_lower_bound := hΦ.sigma_tendsto_at_top
  obtain ⟨l₁, m₁, l₂, m₂, w₁, w₂, hw₁, hw₂, hr₁, hd₁, hG₁, hr₂, hd₂, hG₂, hr₁₂⟩ :=
    h_relatively_prime_forms p a b δ Φ hΦ cone_satisfaction_2 h_delta_in_p_2
  obtain ⟨A₁, h₁⟩ := teichmuller_power_expansion p weighted_homogeneous_2 coprime_coeff_divisibility binomial_reindex h_homog_coeff_id const_coeff_cong l₁ m₁ hΦ.iso hT hr₁ (hind l₁ m₁ hr₁ hd₁)
  obtain ⟨A₂, h₂⟩ := teichmuller_power_expansion p weighted_homogeneous_2 coprime_coeff_divisibility binomial_reindex h_homog_coeff_id const_coeff_cong l₂ m₂ hΦ.iso hT hr₂ (hind l₂ m₂ hr₂ hd₂)
  have hwi : 1 ≤ bounded_height_framework.diophantine_approximation_bounds_2.wt a b i := by
    fin_cases i
    · show 1 ≤ a
      omega
    · show 1 ≤ b
      omega
  have hf₁ := (hG₁.pow p).pow T
  have hf₂ := (hG₂.pow p).pow T
  have hlt : T • p • w₁ + T • p • w₂ < bounded_height_framework.diophantine_approximation_bounds_2.wt a b i * (p * (2 * δ * T)) + a + b := by
    simp only [smul_eq_mul]
    have e1 : T * (p * w₁) ≤ T * (p * δ) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hw₁.le)
    have e2 : T * (p * w₂) ≤ T * (p * δ) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hw₂.le)
    have eval_rename_sum_inr_eq_aeval_map : p * (2 * δ * T) ≤ bounded_height_framework.diophantine_approximation_bounds_2.wt a b i * (p * (2 * δ * T)) := Nat.le_mul_of_pos_left _ hwi
    have bounded_rational_projection_from_linear_map : p * (2 * δ * T) = T * (p * δ) + T * (p * δ) := by ring
    omega
  obtain ⟨A, B, hAB⟩ := h_det_ideal p a b _ _ (p * (2 * δ * T)) _ _ i ha (by omega) hΦ.frobenius_composition hf₁ hf₂
    hr₁₂.pow_left.pow_left.pow_right.pow_right hlt
  have hF : map_stab p uniform_degree_two (base_ring_p p) (X i) ^ (2 * δ * T) * pair_shift p a b Q = ∑ j ∈ Finset.range (ν + 1),
      ((eval_poly_as_witt_vector p Φ).coeff 0 ^ (p * (ν - j)) * (eval_poly_as_witt_vector p Φ).coeff 1 ^ j) * (lo p A * A₁ j + lo p B * A₂ j) := by
    rw [eval_map_on_variable, ← pow_mul, ← lo_of_X_i p i, ← map_pow, hAB, map_add, map_mul, map_mul, add_mul, mul_assoc,
      mul_assoc, h₁, h₂, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_mul]
    ring
  have phi_zero := coeff_zero_bounded_by_weighted_homogeneity p const_coeff_cong hΦ.iso
  have prop_2 := coeff_one_bounded_by_weighted_homogeneity p h_linear_coeff_cong (by omega : a ≤ δ) (by omega : b ≤ δ) hΦ.iso
  have h_exists_f_3 : map_stab p uniform_degree_two (base_ring_p p) (X i) ^ (2 * δ * T) * pair_shift p a b Q ∈
      weight_eq_submodule p uniform_degree_two (base_ring_p p) (pair_to_real_vector a b) (((2 * δ * T : ℕ) : ℝ) * pair_to_real_vector a b i + (E : ℝ) / p) := by
    refine mul_mem_valuation_set_graded_ideal_witt_constructions_4 ?_ (in_graded_component p hiso)
    rw [eval_map_on_variable, ← pow_mul]
    have h := power_of_basis_elem_zero_in_weighted_homog p a b i (p * (2 * δ * T))
    have hd : ((2 * δ * T : ℕ) : ℝ) * pair_to_real_vector a b i = ((p * (2 * δ * T) : ℕ) : ℝ) * (pair_to_real_vector a b i / p) := by
      push_cast
      field_simp
      try ring
    rw [hd]
    exact h
  have hG : ∀ j, (eval_poly_as_witt_vector p Φ).coeff 0 ^ (p * (ν - j)) * (eval_poly_as_witt_vector p Φ).coeff 1 ^ j ∈
      weight_eq_submodule p uniform_degree_two (base_ring_p p) (pair_to_real_vector a b) (((p * (ν - j) : ℕ) : ℝ) * ((δ : ℝ) / p) + (j : ℝ) * δ) :=
    fun j => mul_mem_valuation_set_graded_ideal_witt_constructions_4 (pow_mem_valuation_set_graded_ideal_witt_constructions_4 phi_zero _) (pow_mem_valuation_set_graded_ideal_witt_constructions_4 prop_2 _)
  obtain ⟨A', h_witness_30, hA'⟩ := term_mqibuz p (pair_to_real_vector a b) ν _
    (fun j => (eval_poly_as_witt_vector p Φ).coeff 0 ^ (p * (ν - j)) * (eval_poly_as_witt_vector p Φ).coeff 1 ^ j)
    (fun j => lo p A * A₁ j + lo p B * A₂ j) (((2 * δ * T : ℕ) : ℝ) * pair_to_real_vector a b i + (E : ℝ) / p)
    (fun j => ((p * (ν - j) : ℕ) : ℝ) * ((δ : ℝ) / p) + (j : ℝ) * δ) h_exists_f_3 hG hF
  refine ⟨2 * δ * T, A', h_t_upper, fun j => ?_, hA'⟩
  refine weight_submodule_polynomial_decomposition.norm_set_monotone_membership (fun _ => le_rfl) ?_ (h_witness_30 j)
  show ((2 * δ * T : ℕ) : ℝ) * pair_to_real_vector a b i + (E : ℝ) / p - (((p * (ν - j) : ℕ) : ℝ) * ((δ : ℝ) / p) + (j : ℝ) * δ) ≤
    (E : ℝ) / p + pair_to_real_vector a b i * ((2 * δ * T : ℕ) : ℝ) - δ * ν
  have h1 : ((p * (ν - j) : ℕ) : ℝ) * ((δ : ℝ) / p) = ((ν - j : ℕ) : ℝ) * δ := by
    rw [Nat.cast_mul]
    field_simp
    try ring
  have h2 : (ν : ℝ) ≤ ((ν - j : ℕ) : ℝ) + j := by exact_mod_cast (by omega : ν ≤ ν - j + j)
  have h4 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg δ : (0 : ℝ) ≤ δ)
  rw [h1]
  nlinarith [h4]

end bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure
