module
public import Proofs.linear_form_iteration
public import Proofs.valuation_rename_mul_bound

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
namespace polynomial_encoding_degree
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

variable {E ι : Type} [Field E] {r : ℕ}

abbrev poly_index_type (r : ℕ) (ι : Type) : Type := (ℕ × (Fin r →₀ ℕ)) ⊕ (Fin r × ι)

def nonunit_coeff_extract (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) : poly_index_type r ι → E :=
  Sum.elim (fun a => (P.coeff a.1).coeff a.2) fun a => ℓ a.1 a.2

def main_theorem_41 (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) :
    MvPolynomial (ι ⊕ poly_index_type r ι) ℤ →+* MvPolynomial ι E :=
  (map (aeval (nonunit_coeff_extract ℓ P)).toRingHom).comp (sumAlgEquiv ℤ ι (poly_index_type r ι)).toRingEquiv.toRingHom

theorem lifted_hom_maps_inl_to_X (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) (i : ι) :
    main_theorem_41 ℓ P (X (.inl i)) = X i := by
  simp [main_theorem_41, sumAlgEquiv_X_inl]

theorem lifted_hom_maps_inr_to_constant (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) (a : poly_index_type r ι) :
    main_theorem_41 ℓ P (X (.inr a)) = C (nonunit_coeff_extract ℓ P a) := by
  simp [main_theorem_41, sumAlgEquiv_X_inr]

variable [Fintype ι]

def elementary_symmetric_poly (j : Fin r) : MvPolynomial (ι ⊕ poly_index_type r ι) ℤ :=
  ∑ i, X (.inr (.inr (j, i))) * X (.inl i)

def weighted_variable_sum (t : ι → ℕ) : MvPolynomial (ι ⊕ poly_index_type r ι) ℤ :=
  ∑ i, (t i : MvPolynomial (ι ⊕ poly_index_type r ι) ℤ) * X (.inl i)

def expanded_polynomial_encoding (P : Polynomial (MvPolynomial (Fin r) E)) (t : ι → ℕ) : MvPolynomial (ι ⊕ poly_index_type r ι) ℤ :=
  ∑ k ∈ Finset.range (P.natDegree + 1), ∑ α ∈ (P.coeff k).support,
    X (.inr (.inl (k, α))) * (∏ j ∈ α.support, elementary_symmetric_poly j ^ α j) * weighted_variable_sum t ^ k

theorem eval_expansion_formula_polynomial_encoding_degree (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) (t : ι → ℕ) :
    constraint_vector ℓ P t = ∑ k ∈ Finset.range (P.natDegree + 1), ∑ α ∈ (P.coeff k).support,
      C ((P.coeff k).coeff α) * (∏ j ∈ α.support, submodule_x ℓ j ^ α j) * scaled_linear_polynomial t ^ k := by
  rw [constraint_vector, Polynomial.eval₂_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_def, eval₂_eq, Finset.sum_mul, algebraMap_eq]

theorem lifted_hom_applied_to_encoding (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) (t : ι → ℕ) :
    main_theorem_41 ℓ P (expanded_polynomial_encoding P t) = constraint_vector ℓ P t := by
  have hf : ∀ j, main_theorem_41 ℓ P (elementary_symmetric_poly j) = submodule_x ℓ j := fun j => by
    simp [elementary_symmetric_poly, submodule_x, lifted_hom_maps_inl_to_X, lifted_hom_maps_inr_to_constant, nonunit_coeff_extract]
  have hg : main_theorem_41 ℓ P (weighted_variable_sum t) = scaled_linear_polynomial t := by
    simp [weighted_variable_sum, scaled_linear_polynomial, lifted_hom_maps_inl_to_X]
  rw [eval_expansion_formula_polynomial_encoding_degree]
  simp only [expanded_polynomial_encoding, map_sum, map_mul, map_prod, map_pow, lifted_hom_maps_inr_to_constant, hf, hg]
  rfl

theorem coeff_eval_mv_poly_substitution (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) (t : ι → ℕ) (β : ι →₀ ℕ) :
    (constraint_vector ℓ P t).coeff β =
      aeval (nonunit_coeff_extract ℓ P) ((sumAlgEquiv ℤ ι (poly_index_type r ι) (expanded_polynomial_encoding P t)).coeff β) := by
  rw [← lifted_hom_applied_to_encoding]
  exact coeff_map _ _ _

private theorem support_exponent_le_totalDegree {q : MvPolynomial (Fin r) E} {α : Fin r →₀ ℕ} (hα : α ∈ q.support)
    (j : Fin r) : α j ≤ q.totalDegree := by
  refine le_trans ?_ (le_totalDegree hα)
  by_cases h : j ∈ α.support
  · exact Finset.single_le_sum (f := fun j => α j) (fun _ _ => Nat.zero_le _) h
  · rw [Finsupp.mem_support_iff, not_not] at h
    rw [h]
    exact Nat.zero_le _

private theorem mv_poly_support_card_bound_height_and_support_cardinality_bounds {q : MvPolynomial (Fin r) E} {m : ℕ} (hq : q.totalDegree ≤ m) :
    q.support.card ≤ (m + 1) ^ r := by
  have h := Finset.card_le_card_of_injOn (s := q.support) (t := (Finset.univ : Finset (Fin r → Fin (m + 1))))
    (fun α j => (⟨α j % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ : Fin (m + 1))) (fun _ _ => Finset.mem_univ _) ?_
  · simpa using h
  intro α hα α' hα' he
  ext j
  have h1 := (support_exponent_le_totalDegree (Finset.mem_coe.1 hα) j).trans hq
  have h2 := (support_exponent_le_totalDegree (Finset.mem_coe.1 hα') j).trans hq
  have := congrArg Fin.val (congrFun he j)
  dsimp only at this
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this

theorem single_index_bounded {m : ℕ} (hι : Fintype.card ι ≤ m) (j : Fin r) :
    bounded_height_number_field_structure (m + 2) (elementary_symmetric_poly (ι := ι) j) := by
  unfold elementary_symmetric_poly
  refine step_base_weak_bound.poly_degree_monotone_algebraic_independence_bounding ?_ (step_base_auxiliary_bound.gheight_finset_sum Finset.univ _ fun i _ =>
    step_base_auxiliary_bound.g_tightness_mul (step_base_weak_bound.poly_variable_degree_bound _) (step_base_weak_bound.poly_variable_degree_bound _))
  rw [Finset.card_univ]
  omega

theorem multi_index_bounded_polynomial_encoding_degree {m : ℕ} (hι : Fintype.card ι ≤ m) {t : ι → ℕ} (ht : ∀ i, t i ≤ m) :
    bounded_height_number_field_structure (2 * m + 1) (weighted_variable_sum (r := r) t) := by
  unfold weighted_variable_sum
  refine step_base_weak_bound.poly_degree_monotone_algebraic_independence_bounding ?_ (step_base_auxiliary_bound.gheight_finset_sum Finset.univ _ fun i _ =>
    step_base_auxiliary_bound.g_tightness_mul (g := m) ?_ (step_base_weak_bound.poly_variable_degree_bound _))
  · rw [Finset.card_univ]
    omega
  · have h := step_base_weak_bound.size_bound_constant (σ := ι ⊕ poly_index_type r ι) (g := m) (t i : ℤ)
      (by rw [Int.natAbs_natCast]; exact (ht i).trans (Nat.lt_two_pow_self).le)
    rwa [map_natCast] at h

private theorem sum_of_evaluations_bounded (m : ℕ) :
    1 + m * (m * (m + 2)) + m * (2 * m + 1) + (m + 1) ^ m + (m + 1) ≤ (m + 2) ^ (m + 4) := by
  have h1 : (m + 1) ^ m ≤ (m + 2) ^ m := Nat.pow_le_pow_left (by omega) m
  obtain ⟨a, ha⟩ : ∃ a, (m + 2) ^ m = a + 1 := ⟨(m + 2) ^ m - 1, by have := Nat.one_le_pow m (m + 2) (by omega); omega⟩
  have hX : 1 ≤ (m + 2) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have h4 : a ≤ a * (m + 2) ^ 4 := Nat.le_mul_of_pos_right a hX
  have h5 : 1 + m * (m * (m + 2)) + m * (2 * m + 1) + (m + 1) ≤ (m + 2) ^ 4 := by
    nlinarith [Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 2)]
  rw [pow_add, ha]
  rw [ha] at h1
  nlinarith

theorem interpolation_polynomial_complexity_bound {m : ℕ} {P : Polynomial (MvPolynomial (Fin r) E)} {t : ι → ℕ} (hr : r ≤ m)
    (hι : Fintype.card ι ≤ m) (ht : ∀ i, t i ≤ m) (h_divides_2 : P.natDegree ≤ m) (hPc : ∀ k, (P.coeff k).totalDegree ≤ m) :
    bounded_height_number_field_structure ((m + 2) ^ (m + 4)) (expanded_polynomial_encoding P t) := by
  refine step_base_weak_bound.poly_degree_monotone_algebraic_independence_bounding (sum_of_evaluations_bounded m) ?_
  unfold expanded_polynomial_encoding
  have log_height_bound : ∀ k ∈ Finset.range (P.natDegree + 1), ∀ α ∈ (P.coeff k).support,
      bounded_height_number_field_structure (1 + m * (m * (m + 2)) + m * (2 * m + 1))
        (X (.inr (.inl (k, α))) * (∏ j ∈ α.support, elementary_symmetric_poly (ι := ι) j ^ α j) * weighted_variable_sum t ^ k) := by
    intro k hk α hα
    have hk' : k ≤ m := by
      have := Finset.mem_range.1 hk
      omega
    have H_product_rule : bounded_height_number_field_structure (m * (m * (m + 2))) (∏ j ∈ α.support, elementary_symmetric_poly (ι := ι) j ^ α j) := by
      refine step_base_weak_bound.poly_degree_monotone_algebraic_independence_bounding ?_ (step_base_weak_bound.g_tightness_prod α.support _ fun j _ =>
        step_base_weak_bound.poly_degree_monotone_algebraic_independence_bounding (Nat.mul_le_mul_right _ ((support_exponent_le_totalDegree hα j).trans (hPc k)))
          (step_base_auxiliary_bound.divisibility_pow_le (single_index_bounded hι j) (α j)))
      refine Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans ?_)
      simpa using hr
    have h_intro_var_25 : bounded_height_number_field_structure (m * (2 * m + 1)) (weighted_variable_sum (r := r) t ^ k) :=
      step_base_weak_bound.poly_degree_monotone_algebraic_independence_bounding (Nat.mul_le_mul_right _ hk') (step_base_auxiliary_bound.divisibility_pow_le (multi_index_bounded_polynomial_encoding_degree hι ht) k)
    exact step_base_auxiliary_bound.g_tightness_mul (step_base_auxiliary_bound.g_tightness_mul (step_base_weak_bound.poly_variable_degree_bound _) H_product_rule) h_intro_var_25
  have hinner : ∀ k ∈ Finset.range (P.natDegree + 1),
      bounded_height_number_field_structure (1 + m * (m * (m + 2)) + m * (2 * m + 1) + (m + 1) ^ m) (∑ α ∈ (P.coeff k).support,
        X (.inr (.inl (k, α))) * (∏ j ∈ α.support, elementary_symmetric_poly (ι := ι) j ^ α j) * weighted_variable_sum t ^ k) :=
    fun k hk => step_base_weak_bound.poly_degree_monotone_algebraic_independence_bounding
      (Nat.add_le_add_left ((mv_poly_support_card_bound_height_and_support_cardinality_bounds (hPc k)).trans (Nat.pow_le_pow_right (Nat.succ_pos m) hr)) _)
      (step_base_auxiliary_bound.gheight_finset_sum _ _ (log_height_bound k hk))
  refine step_base_weak_bound.poly_degree_monotone_algebraic_independence_bounding ?_ (step_base_auxiliary_bound.gheight_finset_sum _ _ hinner)
  rw [Finset.card_range]
  omega

theorem poly_total_degree_bound {m : ℕ} (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) (t : ι → ℕ)
    (h_divides_2 : P.natDegree ≤ m) (hPc : ∀ k, (P.coeff k).totalDegree ≤ m) : (constraint_vector ℓ P t).totalDegree ≤ 2 * m := by
  have group_convolution_form : ∀ j, (submodule_x ℓ j).totalDegree ≤ 1 := fun j => totalDegree_finsetSum_le fun i _ =>
    (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
  have h_intro_var_25 : (scaled_linear_polynomial (E := E) t).totalDegree ≤ 1 := totalDegree_finsetSum_le fun i _ =>
    (totalDegree_mul _ _).trans (by rw [← map_natCast (C (σ := ι)), totalDegree_C, totalDegree_X])
  rw [eval_expansion_formula_polynomial_encoding_degree]
  refine totalDegree_finsetSum_le fun k hk => totalDegree_finsetSum_le fun α hα => ?_
  have hk' : k ≤ m := by
    have := Finset.mem_range.1 hk
    omega
  have h1 : (C ((P.coeff k).coeff α) * ∏ j ∈ α.support, submodule_x ℓ j ^ α j).totalDegree ≤ m := by
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun j _ =>
      (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (α j) (group_convolution_form j))).trans ?_)
    exact (le_totalDegree hα).trans (hPc k)
  have h2 : (scaled_linear_polynomial t ^ k).totalDegree ≤ m :=
    (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left k h_intro_var_25).trans (by omega))
  exact (totalDegree_mul _ _).trans (by omega)

private theorem evaluation_divisibility_monotone {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, h0, hb, hH⟩ := hx
  exact ⟨H, h0, step_base_weak_bound.poly_degree_monotone_algebraic_independence_bounding h hb, hH⟩

theorem eval_degree_and_coefficient_bound {G : ℕ → ℕ} (hG : size_bound_class.number_field_p_adic_transfer G) (B : alg_indep_data_algebraic_independence_bounding) {E ι : Type} [Field E]
    [Algebra E B.K] [Fintype ι] {r m : ℕ} (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) (t : ι → ℕ)
    (hr : r ≤ m) (hι : Fintype.card ι ≤ m) (ht : ∀ i, t i ≤ m) (h_divides_2 : P.natDegree ≤ m)
    (hPc : ∀ k, (P.coeff k).totalDegree ≤ m) (hℓ : ∀ k i, bounded_dependence_with_constant m B.y (algebraMap E B.K (ℓ k i)))
    (hPs : ∀ k α, bounded_dependence_with_constant m B.y (algebraMap E B.K ((P.coeff k).coeff α))) :
    (constraint_vector ℓ P t).totalDegree ≤ 2 * m ∧
      ∀ β, bounded_dependence_with_constant (G ((m + 2) ^ (m + 4))) B.y (algebraMap E B.K ((constraint_vector ℓ P t).coeff β)) := by
  refine ⟨poly_total_degree_bound ℓ P t h_divides_2 hPc, fun β => ?_⟩
  have filter_eval_clear_denominator : m ≤ (m + 2) ^ (m + 4) := le_trans (by omega) (sum_of_evaluations_bounded m)
  have hw : ∀ v, bounded_dependence_with_constant ((m + 2) ^ (m + 4)) B.y (algebraMap E B.K (nonunit_coeff_extract ℓ P v)) := by
    rintro (⟨k, α⟩ | ⟨j, i⟩)
    · exact evaluation_divisibility_monotone filter_eval_clear_denominator (hPs k α)
    · exact evaluation_divisibility_monotone filter_eval_clear_denominator (hℓ j i)
  refine (hG B _ (poly_index_type r ι)).1 _ _ hw ⟨(sumAlgEquiv ℤ ι (poly_index_type r ι) (expanded_polynomial_encoding P t)).coeff β, 1,
    step_base_weak_bound.gheight_sumAlgEquiv_coeff (interpolation_polynomial_complexity_bound hr hι ht h_divides_2 hPc) β, ?_, by simp, ?_⟩
  · simpa using step_base_weak_bound.size_bound_constant (σ := poly_index_type r ι) (g := (m + 2) ^ (m + 4)) 1 (by simp [Nat.one_le_two_pow])
  · rw [map_one, one_mul, coeff_eval_mv_poly_substitution, ← aeval_algebraMap_apply]
    rfl

end polynomial_encoding_degree
end valuation_height_bounds_4.derivation_height_main
