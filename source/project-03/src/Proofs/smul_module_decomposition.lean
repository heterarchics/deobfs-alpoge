module
public import Proofs.auxiliary_polynomial_cover

@[expose] public section

noncomputable section

open valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [transcendental_extension_class_valuation_derivation_degree k L]
variable {A : derivation_structure_standard_etale_charts k L} {n : ℕ}

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L] in
private theorem power_mem_smul_module {w : L} (hw : w ∈ bounded_element_submodule A) (j : ℕ) : w ^ j ∈ bounded_element_submodule ((j : ℤ) • A) := by
  induction j with
  | zero => simp [mem_bounded_iff_valuation_bound]
  | succ j ih =>
    rw [pow_succ, Nat.cast_succ, add_smul, one_smul]
    exact valuation_set_mul_closed_valuation_derivation_degree ih hw

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L] in
private theorem prod_powers_mem_smul_module {io : Type} {e : io → L} (he : ∀ a, e a ∈ bounded_element_submodule A) (d : io →₀ ℕ) :
    d.prod (fun a j => e a ^ j) ∈ bounded_element_submodule ((d.degree : ℤ) • A) := by
  refine Finsupp.induction d (by simp [mem_bounded_iff_valuation_bound]) fun a b f _ _ ih => ?_
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _), map_add,
    Nat.cast_add, add_smul, Finsupp.degree_single]
  simpa using valuation_set_mul_closed_valuation_derivation_degree (power_mem_smul_module (he a) b) ih

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L] in
theorem span_powers_le_smul_module {io : Type} {e : io → L} (he : ∀ a, e a ∈ bounded_element_submodule A) (m : ℕ) :
    homogeneous_submodule_image k e m ≤ bounded_element_submodule ((m : ℤ) • A) := by
  rw [homogeneous_submodule_image, MvPolynomial.homogeneousSubmodule_eq_finsupp_supported,
    AddMonoidAlgebra.supported_eq_span_single, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨d, hd, rfl⟩, rfl⟩
  change MvPolynomial.aeval e (MvPolynomial.monomial d 1) ∈ bounded_element_submodule _
  rw [MvPolynomial.aeval_monomial, map_one, one_mul, ← (hd : d.degree = m)]
  exact prod_powers_mem_smul_module he d

private theorem full_triple_polynomial_structure.eval_decomposition_single_cover {s : Fin 3 → L} {G : k[X][Y]}
    (h : full_triple_polynomial_structure A s G) (hn : 1 ≤ G.natDegree) {m : ℕ} {w : L} (hw : w ∈ bounded_element_submodule ((m : ℤ) • A)) :
    ∃ q : k[X][Y], poly_degree_le (m + G.natDegree) q ∧
      w * scaled_derivative_evaluation s G = poly_homogeneous_eval (m + G.natDegree) q (s 0) (s 1) (s 2) := by
  obtain ⟨q, -, hq, he⟩ := h.decomposition_with_polynomial hw
  have h0 := h.totriple_valuation_structure.ne_zero_of_equiv.1
  have hq' := hq.mono (Nat.sub_le (m + G.natDegree) 1)
  refine ⟨q, hq', ?_⟩
  rw [h.resultant_factorization_linear_recurrence_and_polynomial_bounds, mul_left_comm, he, hq.homogeneous_to_aevalAeval h0, hq'.homogeneous_to_aevalAeval h0, ← mul_assoc,
    ← pow_succ', Nat.sub_add_cancel (by omega)]

private theorem eval_decomposition_two_covers {s s' : Fin 3 → L} {G G' : k[X][Y]}
    (h : full_triple_polynomial_structure A s G) (h' : full_triple_polynomial_structure A s' G') (hA : A.degree = n)
    (hg : 2 * genus_2 k L + 1 ≤ n)
    (hcov : ∀ P, valuation_derivative_bound_linear_recurrence_and_polynomial_bounds (ratio_first_second s) (ratio_first_third s) G P ∨ valuation_derivative_bound_linear_recurrence_and_polynomial_bounds (ratio_first_second s') (ratio_first_third s') G' P)
    {j m : ℕ} (hm : 2 * j * n + 1 ≤ m) {w : L} (hw : w ∈ bounded_element_submodule ((m : ℤ) • A)) :
    ∃ al ∈ bounded_element_submodule (((m - j * n : ℕ) : ℤ) • A), ∃ h_is_algebraic_8 ∈ bounded_element_submodule (((m - j * n : ℕ) : ℤ) • A),
      w = scaled_derivative_evaluation s G ^ j * al + scaled_derivative_evaluation s' G' ^ j * h_is_algebraic_8 := by
  have house_pow_le_pow_house {t : Fin 3 → L} {F : k[X][Y]} (ht : full_triple_polynomial_structure A t F) :
      F.natDegree = n ∧ scaled_derivative_evaluation t F ^ j ∈ bounded_element_submodule (((j * n : ℕ) : ℤ) • A) ∧
        ∀ P, valuation_derivative_bound_linear_recurrence_and_polynomial_bounds (ratio_first_second t) (ratio_first_third t) F P →
          valuation_exponential_condition (((j * n : ℕ) : ℤ) • A) (scaled_derivative_evaluation t F ^ j) P := by
    have hF : F.natDegree = n := by have := ht.nat_degree_equals_A_degree; omega
    refine ⟨hF, ?_, fun P hP => ?_⟩
    · have := power_mem_smul_module ht.resultant_in_scaled_module j
      rwa [smul_smul, hF, ← Nat.cast_mul] at this
    · have := ((ht.valuation_condition_equivalence_linear_recurrence_and_polynomial_bounds P).2 hP).pow j
      rwa [smul_smul, hF, ← Nat.cast_mul] at this
  obtain ⟨-, hH, h_remaining_18⟩ := house_pow_le_pow_house h
  obtain ⟨-, h_apply_10, h_pow_le_pow_11⟩ := house_pow_le_pow_house h'
  have hg' : (2 * genus_2 k L + 1 : ℤ) ≤ n := by exact_mod_cast hg
  have hm' : (2 * j * n + 1 : ℤ) ≤ m := by exact_mod_cast hm
  have total_coeff_degree : 2 * (genus_2 k L : ℤ) - 1 ≤
      ((m : ℤ) • A - ((j * n : ℕ) : ℤ) • A - ((j * n : ℕ) : ℤ) • A).degree := by
    simp only [map_sub, map_zsmul, hA, smul_eq_mul]
    push_cast
    nlinarith
  have hD : (m : ℤ) • A - ((j * n : ℕ) : ℤ) • A = ((m - j * n : ℕ) : ℤ) • A := by
    rw [← sub_smul, Nat.cast_sub (by nlinarith)]
  obtain ⟨_, ⟨al, implies_hecke_eigenvec_and_sl2_triple_3, rfl⟩, _, ⟨h_is_algebraic_8, h_expr_le_k, rfl⟩, rfl⟩ := Submodule.mem_sup.1
    ((kernel_decomposition_via_covers hH h_apply_10 (pow_ne_zero _ h.resultant_nonzero_linear_recurrence_and_polynomial_bounds)
      (pow_ne_zero _ h'.resultant_nonzero_linear_recurrence_and_polynomial_bounds) (fun P => (hcov P).imp (h_remaining_18 P) (h_pow_le_pow_11 P)) total_coeff_degree).le hw)
  rw [hD] at implies_hecke_eigenvec_and_sl2_triple_3 h_expr_le_k
  exact ⟨al, implies_hecke_eigenvec_and_sl2_triple_3, h_is_algebraic_8, h_expr_le_k, rfl⟩

theorem eval_decomposition_product_form {s s' : Fin 3 → L} {G G' : k[X][Y]} (h : full_triple_polynomial_structure A s G)
    (h' : full_triple_polynomial_structure A s' G') (hA : A.degree = n) (hg : 2 * genus_2 k L + 1 ≤ n)
    (hcov : ∀ P, valuation_derivative_bound_linear_recurrence_and_polynomial_bounds (ratio_first_second s) (ratio_first_third s) G P ∨ valuation_derivative_bound_linear_recurrence_and_polynomial_bounds (ratio_first_second s') (ratio_first_third s') G' P) {m : ℕ}
    (hm : 4 * n + 1 ≤ m) {w : L} (hw : w ∈ bounded_element_submodule ((m : ℤ) • A)) :
    ∃ q q' : k[X][Y], poly_degree_le (m - n) q ∧ poly_degree_le (m - n) q' ∧
      w = poly_homogeneous_eval (m - n) q (s 0) (s 1) (s 2) * scaled_derivative_evaluation s G +
        poly_homogeneous_eval (m - n) q' (s' 0) (s' 1) (s' 2) * scaled_derivative_evaluation s' G' := by
  obtain ⟨al, implies_hecke_eigenvec_and_sl2_triple_3, h_is_algebraic_8, h_expr_le_k, rfl⟩ := eval_decomposition_two_covers h h' hA hg hcov (j := 2) (by omega) hw
  have hN : G.natDegree = n := by have := h.nat_degree_equals_A_degree; omega
  have hN' : G'.natDegree = n := by have := h'.nat_degree_equals_A_degree; omega
  obtain ⟨q, hq, he⟩ := h.eval_decomposition_single_cover (by omega) implies_hecke_eigenvec_and_sl2_triple_3
  obtain ⟨q', hq', coroot_commutes_with_other_e⟩ := h'.eval_decomposition_single_cover (by omega) h_expr_le_k
  rw [hN, show m - 2 * n + n = m - n by omega] at hq he
  rw [hN', show m - 2 * n + n = m - n by omega] at hq' coroot_commutes_with_other_e
  refine ⟨q, q', hq, hq', ?_⟩
  rw [← he, ← coroot_commutes_with_other_e]
  ring

theorem eval_decomposition_sum_form {s s' : Fin 3 → L} {G G' : k[X][Y]} (h : full_triple_polynomial_structure A s G)
    (h' : full_triple_polynomial_structure A s' G') (hA : A.degree = n) (hg : 2 * genus_2 k L + 1 ≤ n)
    (hcov : ∀ P, valuation_derivative_bound_linear_recurrence_and_polynomial_bounds (ratio_first_second s) (ratio_first_third s) G P ∨ valuation_derivative_bound_linear_recurrence_and_polynomial_bounds (ratio_first_second s') (ratio_first_third s') G' P) {m : ℕ}
    (hm : 2 * n + 1 ≤ m) {w : L} (hw : w ∈ bounded_element_submodule ((m : ℤ) • A)) :
    ∃ q q' : k[X][Y], poly_degree_le m q ∧ poly_degree_le m q' ∧
      w = poly_homogeneous_eval m q (s 0) (s 1) (s 2) + poly_homogeneous_eval m q' (s' 0) (s' 1) (s' 2) := by
  obtain ⟨al, implies_hecke_eigenvec_and_sl2_triple_3, h_is_algebraic_8, h_expr_le_k, rfl⟩ := eval_decomposition_two_covers h h' hA hg hcov (j := 1) (by omega) hw
  have hN : G.natDegree = n := by have := h.nat_degree_equals_A_degree; omega
  have hN' : G'.natDegree = n := by have := h'.nat_degree_equals_A_degree; omega
  obtain ⟨q, hq, he⟩ := h.eval_decomposition_single_cover (by omega) implies_hecke_eigenvec_and_sl2_triple_3
  obtain ⟨q', hq', coroot_commutes_with_other_e⟩ := h'.eval_decomposition_single_cover (by omega) h_expr_le_k
  rw [hN, show m - 1 * n + n = m by omega] at hq he
  rw [hN', show m - 1 * n + n = m by omega] at hq' coroot_commutes_with_other_e
  refine ⟨q, q', hq, hq', ?_⟩
  rw [← he, ← coroot_commutes_with_other_e]
  ring

theorem span_powers_eq_smul_module {io : Type} [Fintype io] {e : io → L} (hA : A.degree = n)
    (hg : 2 * genus_2 k L + 1 ≤ n) (hc : char_not_divides_up_to_c k (8 * n ^ 4))
    (he : Submodule.span k (Set.range e) = bounded_element_submodule A) {m : ℕ} (hm : 2 * n + 1 ≤ m) :
    homogeneous_submodule_image k e m = bounded_element_submodule ((m : ℤ) • A) := by
  have coroot_commutes_with_other_e : ∀ a, e a ∈ bounded_element_submodule A := fun a => by
    rw [← he]
    exact Submodule.subset_span ⟨a, rfl⟩
  refine le_antisymm (span_powers_le_smul_module coroot_commutes_with_other_e m) fun w hw => ?_
  obtain ⟨la, la', G, G', h, h', -, -, hcov⟩ := two_auxiliary_polynomials_cover_all (e := e) hA hg hc le_rfl he
  obtain ⟨q, q', -, -, rfl⟩ := eval_decomposition_sum_form h h' hA hg hcov hm hw
  have hmem (la : Fin 3 → io → Fin (8 * n ^ 4 + 1)) (i : Fin 3) :
      triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la i ∈ homogeneous_submodule_image k e 1 := by
    rw [degree_one_component_is_span]
    exact weighted_sum_in_span_linear_recurrence_and_polynomial_bounds e (la i)
  exact add_mem (evaluated_poly_in_degree_component (hmem la 0) (hmem la 1) (hmem la 2) m q)
    (evaluated_poly_in_degree_component (hmem la' 0) (hmem la' 1) (hmem la' 2) m q')

theorem module_element_decomposition_via_covers {io : Type} [Fintype io] {e : io → L} (hA : A.degree = n)
    (hg : 2 * genus_2 k L + 1 ≤ n) (hc : char_not_divides_up_to_c k (8 * n ^ 4))
    (he : Submodule.span k (Set.range e) = bounded_element_submodule A) {u v N : ℕ} {U V : L}
    (hU : U ∈ bounded_element_submodule ((u : ℤ) • A)) (hV : V ∈ bounded_element_submodule ((v : ℤ) • A)) (h_bound_42 : U ≠ 0) (hV0 : V ≠ 0)
    (h_generic : ∀ P, valuation_exponential_condition ((u : ℤ) • A) U P ∨ valuation_exponential_condition ((v : ℤ) • A) V P)
    (hN : u + v + 2 * n + 1 ≤ N) {w : L} (hw : w ∈ bounded_element_submodule ((N : ℤ) • A)) :
    ∃ b ∈ homogeneous_submodule_image k e (N - u), ∃ b' ∈ homogeneous_submodule_image k e (N - v), w = b * U + b' * V := by
  have hg' : (2 * genus_2 k L + 1 : ℤ) ≤ n := by exact_mod_cast hg
  have hN' : (u + v + 2 * n + 1 : ℤ) ≤ N := by exact_mod_cast hN
  have total_coeff_degree : 2 * (genus_2 k L : ℤ) - 1 ≤ ((N : ℤ) • A - (u : ℤ) • A - (v : ℤ) • A).degree := by
    simp only [map_sub, map_zsmul, hA, smul_eq_mul]
    nlinarith
  obtain ⟨_, ⟨b, hb, rfl⟩, _, ⟨b', hb', rfl⟩, rfl⟩ :=
    Submodule.mem_sup.1 ((kernel_decomposition_via_covers hU hV h_bound_42 hV0 h_generic total_coeff_degree).le hw)
  have hsub (t : ℕ) (ht : t ≤ N) : (N : ℤ) • A - (t : ℤ) • A = ((N - t : ℕ) : ℤ) • A := by
    rw [← sub_smul, Nat.cast_sub ht]
  rw [hsub u (by omega)] at hb
  rw [hsub v (by omega)] at hb'
  refine ⟨b, ?_, b', ?_, by simp only [LinearMap.mulLeft_apply]; ring⟩
  · rwa [span_powers_eq_smul_module hA hg hc he (by omega)]
  · rwa [span_powers_eq_smul_module hA hg hc he (by omega)]

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
