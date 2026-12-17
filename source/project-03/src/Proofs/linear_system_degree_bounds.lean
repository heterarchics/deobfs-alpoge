module
public import Proofs.jacobian_integrality_height
public import Proofs.bounded_finsupp_coefficients

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.hermitian_matrix_identities.linear_system_degree_bounds

open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding Fintype bounded_height_framework.bounded_integral_presentation.bounded_coefficient_extraction Matrix

variable {N m : ℕ}

def equations {κ : Type} (f : κ → MvPolynomial (Fin N) ℤ) (b : Fin m → Fin N) :
    κ ⊕ Fin m → MvPolynomial (Fin N) (MvPolynomial (Fin m) ℤ)
  | .inl j => map C (f j)
  | .inr i => X (b i) - C (X i)

def build_covering_data {ν : Type} (F : ν → MvPolynomial (Fin N) (MvPolynomial (Fin m) ℤ)) (D E : ℕ) :
    Matrix (bounded_finsupp_set (Fin N) E) ((ν × bounded_finsupp_set (Fin N) D) ⊕ Unit) (MvPolynomial (Fin m) ℤ) :=
  fun e q => match q with
    | .inl q => (monomial (q.2 : Fin N →₀ ℕ) 1 * F q.1).coeff e
    | .inr _ => if (e : Fin N →₀ ℕ) = 0 then -1 else 0

theorem monomial_mul_map_coeff {R : Type} [CommRing R] (φ : MvPolynomial (Fin m) ℤ →+* R) (s e : Fin N →₀ ℕ)
    (a : R) (F : MvPolynomial (Fin N) (MvPolynomial (Fin m) ℤ)) :
    (monomial s a * map φ F).coeff e = a * φ ((monomial s 1 * F).coeff e) := by
  rw [coeff_monomial_mul', coeff_monomial_mul']
  split_ifs <;> simp [coeff_map]

theorem matrix_vector_product_coefficient_formula {ν R : Type} [Fintype ν] [CommRing R] (φ : MvPolynomial (Fin m) ℤ →+* R)
    (F : ν → MvPolynomial (Fin N) (MvPolynomial (Fin m) ℤ)) (D E : ℕ)
    (v : (ν × bounded_finsupp_set (Fin N) D) ⊕ Unit → R) (e : bounded_finsupp_set (Fin N) E) :
    ((build_covering_data F D E).map φ *ᵥ v) e = (∑ j, mv_to_poly_equiv D (fun q => v (.inl q)) j * map φ (F j)).coeff e -
      if (e : Fin N →₀ ℕ) = 0 then v (.inr ()) else 0 := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.map_apply, build_covering_data, Fintype.sum_prod_type,
    Finset.univ_unique, Finset.sum_singleton, mv_to_poly_equiv, Finset.sum_mul, coeff_sum, monomial_mul_map_coeff]
  split_ifs <;> simp [mul_comm, sub_eq_add_neg]

theorem product_coeff_vanishes_beyond_degree_sum {R : Type} [CommRing R] {p q : MvPolynomial (Fin N) R} {D g : ℕ}
    (hp : ∀ s ∈ p.support, s ∈ bounded_finsupp_set (Fin N) D) (hq : q.totalDegree ≤ g) {e : Fin N →₀ ℕ}
    (he : e ∉ bounded_finsupp_set (Fin N) (D + g)) : (p * q).coeff e = 0 := by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  by_contra h
  apply he
  have h1 := hp _ (mem_support_iff.2 (left_ne_zero_of_mul h))
  have h2 := support_in_bounded_finsupp hq (mem_support_iff.2 (right_ne_zero_of_mul h))
  rw [mem_bounded_finsupp_iff] at h1 h2 ⊢
  intro i
  have hx' : x.1 + x.2 = e := by simpa using hx
  rw [← hx', Finsupp.add_apply]
  exact Nat.add_le_add (h1 i) (h2 i)

theorem support_bounded_by_degree_linear_system_degree_bounds {R ν : Type} [CommRing R] {D : ℕ} (c : ν × bounded_finsupp_set (Fin N) D → R) (j : ν) :
    ∀ s ∈ (mv_to_poly_equiv D c j).support, s ∈ bounded_finsupp_set (Fin N) D := by
  intro s hs
  by_contra h
  apply mem_support_iff.1 hs
  simp only [mv_to_poly_equiv, coeff_sum, coeff_monomial]
  exact Finset.sum_eq_zero fun t _ => ite_eq_right_iff.2 fun ht => absurd (ht ▸ t.2) h

theorem map_total_degree_leq {R S σ : Type} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (p : MvPolynomial σ R) : (map φ p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

def quotient_alg_hom_cyclotomic_quotient_ring_construction : MvPolynomial (Fin m) ℤ →+* FractionRing (MvPolynomial (Fin m) ℚ) :=
  (algebraMap (MvPolynomial (Fin m) ℚ) _).comp (map (Int.castRingHom ℚ))

theorem one_in_ideal_span_of_equations {κ : Type} {f : κ → MvPolynomial (Fin N) ℤ} {b : Fin m → Fin N}
    {r : MvPolynomial (Fin m) ℚ} (hr0 : r ≠ 0) (hr : rename b r ∈ bounded_integral_presentation.lifted_ideal ℚ f) :
    (1 : MvPolynomial (Fin N) (FractionRing (MvPolynomial (Fin m) ℚ))) ∈ Ideal.span (Set.range fun j =>
      map (quotient_alg_hom_cyclotomic_quotient_ring_construction (m := m)) (equations f b j)) := by
  classical
  set k := FractionRing (MvPolynomial (Fin m) ℚ)
  set τ : Fin m → k := fun i => algebraMap (MvPolynomial (Fin m) ℚ) k (X i) with hτ
  set J := Ideal.span (Set.range fun j => map (quotient_alg_hom_cyclotomic_quotient_ring_construction (m := m)) (equations f b j))
  have hinr : ∀ i, X (b i) - C (τ i) ∈ J := fun i =>
    Ideal.subset_span ⟨.inr i, by simp [equations, quotient_alg_hom_cyclotomic_quotient_ring_construction, τ] <;> rfl⟩
  have hind : ∀ p : MvPolynomial (Fin m) k, rename b p - C (aeval τ p) ∈ J := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq =>
      rw [map_add, map_add, map_add, add_sub_add_comm]; exact J.add_mem hp hq
    | mul_X p i hp =>
      have : rename b (p * X i) - C (aeval τ (p * X i)) =
          (rename b p - C (aeval τ p)) * X (b i) + C (aeval τ p) * (X (b i) - C (τ i)) := by
        simp only [map_mul, rename_X, aeval_X]; ring
      rw [this]
      exact J.add_mem (J.mul_mem_right _ hp) (J.mul_mem_left _ (hinr i))
  have det_ne_zero_4 : map (algebraMap ℚ k) (rename b r) ∈ J := by
    have h1 := Ideal.mem_map_of_mem (map (algebraMap ℚ k) : MvPolynomial (Fin N) ℚ →+* _) hr
    rw [bounded_integral_presentation.lifted_ideal, Ideal.map_span] at h1
    refine (Ideal.span_le.2 ?_) h1
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    refine Ideal.subset_span ⟨.inl j, ?_⟩
    show map quotient_alg_hom_cyclotomic_quotient_ring_construction (map C (f j)) = map (algebraMap ℚ k) (map (Int.castRingHom ℚ) (f j))
    rw [MvPolynomial.map_map, MvPolynomial.map_map]
    rw [RingHom.ext_int (quotient_alg_hom_cyclotomic_quotient_ring_construction.comp C) ((algebraMap ℚ k).comp (Int.castRingHom ℚ))]
  have imag_part_lower_bound : aeval τ r = algebraMap (MvPolynomial (Fin m) ℚ) k r := by
    have : (aeval τ : MvPolynomial (Fin m) ℚ →ₐ[ℚ] k).toRingHom = algebraMap (MvPolynomial (Fin m) ℚ) k := by
      refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
      · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
        rw [eq_ratCast (algebraMap ℚ k), ← RingHom.comp_apply, eq_ratCast ((algebraMap _ k).comp C)]
      · simp [τ]
    exact DFunLike.congr_fun this r
  have kernel_nonzero : aeval τ r ≠ 0 := by
    rw [imag_part_lower_bound]; exact fun h => hr0 (IsFractionRing.injective (MvPolynomial (Fin m) ℚ) k (by rw [h, map_zero]))
  have hC : C (aeval τ r) ∈ J := by
    have h2 := hind (map (algebraMap ℚ k) r)
    rw [aeval_map_algebraMap, ← map_rename] at h2
    have := J.sub_mem det_ne_zero_4 h2
    rwa [sub_sub_cancel] at this
  have : (1 : MvPolynomial (Fin N) k) = C (aeval τ r)⁻¹ * C (aeval τ r) := by
    rw [← map_mul, inv_mul_cancel₀ kernel_nonzero, map_one]
  rw [this]
  exact J.mul_mem_left _ hC

theorem property_monotone_in_degree_linear_system_degree_bounds {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : main_estimates_and_descent g P) :
    main_estimates_and_descent g' P :=
  (bounded_poly_closure_properties_holds σ σ g g' P P).1 h hP

theorem equations_total_degree_bound {κ : Type} {f : κ → MvPolynomial (Fin N) ℤ} {b : Fin m → Fin N} {g : ℕ}
    (hg : m ≤ g) (hf : ∀ j, main_estimates_and_descent g (f j)) (j : κ ⊕ Fin m) : (equations f b j).totalDegree ≤ g := by
  rcases j with j | i
  · exact (map_total_degree_leq _ _).trans (hf j).1
  · have h1 : (X (b i) - C (X i) : MvPolynomial (Fin N) (MvPolynomial (Fin m) ℤ)).totalDegree ≤ 1 :=
      (totalDegree_sub _ _).trans (by simp)
    have : 1 ≤ g := by have := i.2; omega
    exact h1.trans this

theorem valuation_bound_for_equations {κ : Type} {f : κ → MvPolynomial (Fin N) ℤ} {b : Fin m → Fin N} {g D E : ℕ}
    (hf : ∀ j, main_estimates_and_descent g (f j)) (e : bounded_finsupp_set (Fin N) E) (q : ((κ ⊕ Fin m) × bounded_finsupp_set (Fin N) D) ⊕ Unit) :
    main_estimates_and_descent (g + 2) (build_covering_data (equations f b) D E e q) := by
  have L := bounded_poly_closure_properties_holds (Fin m) (Fin m)
  have hC : ∀ (a : ℤ), a.natAbs ≤ 2 ^ g → main_estimates_and_descent (g + 2) (C a : MvPolynomial (Fin m) ℤ) := fun a ha =>
    property_monotone_in_degree_linear_system_degree_bounds (by omega) ((L g g 0 0).2.2.2.1 a ha)
  have h0 : main_estimates_and_descent (g + 2) (0 : MvPolynomial (Fin m) ℤ) := (L (g + 2) 0 0 0).2.1
  rcases q with ⟨j | i, s⟩ | _
  · simp only [build_covering_data, equations]
    rw [coeff_monomial_mul']
    split_ifs
    · rw [one_mul, coeff_map]
      exact hC _ (coeff_natAbs_bounded (hf j) _)
    · exact h0
  · simp only [build_covering_data, equations]
    rw [coeff_monomial_mul']
    split_ifs
    · rw [one_mul, coeff_sub, coeff_X', coeff_C]
      have hX : main_estimates_and_descent (g + 1) (X i : MvPolynomial (Fin m) ℤ) := property_monotone_in_degree_linear_system_degree_bounds (by omega) ((L 1 1 0 0).2.2.1 i)
      have h1 : main_estimates_and_descent (g + 1) (1 : MvPolynomial (Fin m) ℤ) := by
        have := (L (g + 1) (g + 1) 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])
        simpa using this
      have k_nonneg : main_estimates_and_descent (g + 1) (0 : MvPolynomial (Fin m) ℤ) := (L (g + 1) 0 0 0).2.1
      have hA : main_estimates_and_descent (g + 1) (if Finsupp.single (b i) 1 = (e : Fin N →₀ ℕ) - (s : Fin N →₀ ℕ) then (1 : MvPolynomial (Fin m) ℤ) else 0) := by
        split_ifs <;> assumption
      have hB : main_estimates_and_descent (g + 1) (if (0 : Fin N →₀ ℕ) = (e : Fin N →₀ ℕ) - (s : Fin N →₀ ℕ) then (X i : MvPolynomial (Fin m) ℤ) else 0) := by
        split_ifs <;> assumption
      rw [sub_eq_add_neg]
      exact (L (g + 1) (g + 1) _ _).2.2.2.2.2.1 hA ((L (g + 1) (g + 1) _ 0).2.2.2.2.1 hB)
    · exact h0
  · simp only [build_covering_data]
    split_ifs
    · simpa using hC (-1) (by simp [Nat.one_le_two_pow])
    · exact h0

theorem good_seq_iterated_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {g N m c : ℕ} (h : N + m + c ≤ g) :
    m + (G g + g + 1) ^ N + ((c + m) * (G g + 1) ^ N + 1) ≤ G^[7] g := by
  have h1 : G g ≤ G^[1] g := le_rfl
  have hg1 : g ≤ G^[1] g := hG.le_iterate_self 1 g
  have h2 : G g + g ≤ G^[2] g := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings h1 hg1
  have h3 : G g + g + 1 ≤ G^[3] g := (hG.lower_tail_sup _).trans_le (hG.apply_G_le_next_iterate h2)
  have hN : N ≤ G^[3] g := (by omega : N ≤ g).trans (hG.le_iterate_self 3 g)
  have h4 : (G g + g + 1) ^ N ≤ G^[4] g := hG.two_pow_q_le_C h3 hN
  have h_a4_ne_zero : (G g + 1) ^ N ≤ G^[4] g := (Nat.pow_le_pow_left (by omega) N).trans h4
  have hc : c + m ≤ G^[4] g := (by omega : c + m ≤ g).trans (hG.le_iterate_self 4 g)
  have h5 : (c + m) * (G g + 1) ^ N ≤ G^[5] g := hG.dual_scalar_mul_le hc h_a4_ne_zero
  have reduction_coordinate_height_dichotomy : (c + m) * (G g + 1) ^ N + 1 ≤ G^[6] g := (hG.lower_tail_sup _).trans_le (hG.apply_G_le_next_iterate h5)
  have h_rank_bound_2 : m + (G g + g + 1) ^ N ≤ G^[6] g :=
    hG.up (hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings ((by omega : m ≤ g).trans (hG.le_iterate_self 4 g)) h4) (by norm_num)
  exact hG.up (hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings h_rank_bound_2 reduction_coordinate_height_dichotomy) (by norm_num)

public theorem main_result_112 : height_iteration_integrality := by
  intro G hG lin g N m κ _ f b hcard hf ⟨r, hr0, hr⟩
  classical
  set k := FractionRing (MvPolynomial (Fin m) ℚ)
  set F := equations f b with h_theta_zero_linear
  set monotone_in_g_independence_valuation : κ ⊕ Fin m → MvPolynomial (Fin N) k := fun j => map (quotient_alg_hom_cyclotomic_quotient_ring_construction (m := m)) (F j) with finrank_pos_9
  have nat_degree_bound_6 : ∀ j, (F j).totalDegree ≤ g := equations_total_degree_bound (by omega) hf
  have h_coeff_degree_4 : ∀ j, (monotone_in_g_independence_valuation j).totalDegree ≤ g := fun j => (map_total_degree_leq _ _).trans (nat_degree_bound_6 j)
  obtain ⟨a, -, c, hc, total_degree_bound_4⟩ := lin.2.2.2.2.1 g k (Fin N) (κ ⊕ Fin m) monotone_in_g_independence_valuation 1 1
    (by simp only [Fintype.card_fin, Fintype.card_sum]; omega) h_coeff_degree_4 (by simp)
    ⟨0, by simpa using one_in_ideal_span_of_equations hr0 hr⟩
  simp only [one_pow, mul_one, totalDegree_one, zero_add] at hc total_degree_bound_4
  set D := G g with hD
  obtain ⟨⟨Q, hQ⟩, h_val_le_one⟩ := IsLocalization.exist_integer_multiples_of_finset
    (nonZeroDivisors (MvPolynomial (Fin m) ℚ)) (Finset.univ.biUnion fun j => (c j).support.image fun e => (c j).coeff e)
  have hint : ∀ j e, IsLocalization.IsInteger (MvPolynomial (Fin m) ℚ) (Q • (c j).coeff e) := by
    intro j e
    by_cases he : e ∈ (c j).support
    · exact h_val_le_one _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_image_of_mem _ he⟩)
    · rw [notMem_support_iff.1 he, smul_zero]; exact ⟨0, map_zero _⟩
  choose y hy using hint
  set c' : κ ⊕ Fin m → MvPolynomial (Fin N) (MvPolynomial (Fin m) ℚ) :=
    fun j => ∑ e ∈ (c j).support, monomial e (y j e) with hc'
  have h_c_prime_exists : ∀ j, (c' j).totalDegree ≤ D := by
    intro j
    refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun e he => ?_)
    refine (totalDegree_monomial_le _ _).trans ?_
    exact (le_totalDegree he).trans (total_degree_bound_4 j)
  have h_map_c_eq : ∀ j, map (algebraMap _ k) (c' j) = C (algebraMap _ k Q) * c j := by
    intro j
    conv_rhs => rw [← support_sum_monomial_coeff (c j)]
    simp only [hc', map_sum, map_monomial, Finset.mul_sum, C_mul_monomial, hy, Algebra.smul_def]
  have h_diophantine_result : ∀ j, map (algebraMap _ k) (map (bounded_integral_presentation.int_to_ring_map ℚ) (F j)) = monotone_in_g_independence_valuation j := by
    intro j
    simp only [finrank_pos_9, MvPolynomial.map_map]
    rfl
  have hident : ∑ j, c' j * map (bounded_integral_presentation.int_to_ring_map ℚ) (F j) = C Q := by
    apply map_injective _ (IsFractionRing.injective (MvPolynomial (Fin m) ℚ) k)
    simp only [map_sum, map_mul, h_map_c_eq, h_diophantine_result, map_C, mul_assoc, ← Finset.mul_sum, ← hc, mul_one]
  set v : ((κ ⊕ Fin m) × bounded_finsupp_set (Fin N) D) ⊕ Unit → MvPolynomial (Fin m) ℚ :=
    fun q => match q with
      | .inl q => coeff_pair_eval D c' q
      | .inr _ => Q with boolean_component_weight
  have v_eval_ratio_eq : mv_to_poly_equiv D (fun q => v (.inl q)) = c' := reconstruct_from_extracted_coeffs h_c_prime_exists
  have existence_of_differentiable_determinant_function : (build_covering_data F D (D + g)).map (bounded_integral_presentation.int_to_ring_map ℚ) *ᵥ v = 0 := by
    funext e
    rw [matrix_vector_product_coefficient_formula, Pi.zero_apply, v_eval_ratio_eq, hident, coeff_C]
    split_ifs with h1 h2 h2
    · simp [boolean_component_weight]
    · exact absurd h1.symm h2
    · exact absurd h2 (Ne.symm h1)
    · simp
  have h_j_bound_2 : bounded_integral_presentation.choice_admissibility (G^[7] g) (build_covering_data F D (D + g)) := by
    refine ⟨?_, fun e q => property_monotone_in_degree_linear_system_degree_bounds ?_ (valuation_bound_for_equations hf e q)⟩
    · simp only [Fintype.card_fin, Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, card_bounded_finsupp_set,
        Fintype.card_unit]
      exact good_seq_iterated_bound hG hcard
    · exact (hG.g_lower_bound_linear g).trans (hG.lift_iterate_monotone (i := 1) (by norm_num) le_rfl)
  obtain ⟨M', B, hB, hAB, h_lin_bound⟩ := lin.1 (G^[7] g) (Fin m) _ _ (build_covering_data F D (D + g)) h_j_bound_2
  obtain ⟨z, hz⟩ := h_lin_bound ℚ trivial (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit v existence_of_differentiable_determinant_function
  have h_log_height_nonneg_2 : Q ≠ 0 := nonZeroDivisors.ne_zero hQ
  obtain ⟨l, hl⟩ : ∃ l, B (.inr ()) l ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have h := congrFun hz (.inr ())
    simp [Matrix.mulVec, dotProduct, hcon, boolean_component_weight] at h
    exact h_log_height_nonneg_2 h.symm
  refine ⟨B (.inr ()) l, hl, property_monotone_in_degree_linear_system_degree_bounds ?_ (hB.2 _ _), ?_⟩
  · rw [← Function.iterate_succ_apply' G 7 g]
    exact hG.lift_iterate_monotone (by norm_num) le_rfl
  set w : ((κ ⊕ Fin m) × bounded_finsupp_set (Fin N) D) ⊕ Unit → MvPolynomial (Fin m) ℤ := fun q => B q l with hw
  have h_submodule_le : ∀ e, (build_covering_data F D (D + g) *ᵥ w) e = 0 := fun e => by
    have := congrFun (congrFun hAB e) l
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, hw] using this
  set P := ∑ j, mv_to_poly_equiv D (fun q => w (.inl q)) j * F j with h_p_def_4
  have hP : P = C (w (.inr ())) := by
    refine MvPolynomial.ext _ _ fun e => ?_
    rw [coeff_C]
    by_cases he : e ∈ bounded_finsupp_set (Fin N) (D + g)
    · have h1 := matrix_vector_product_coefficient_formula (RingHom.id _) F D (D + g) w ⟨e, he⟩
      simp only [RingHom.coe_id, Matrix.map_id, MvPolynomial.map_id] at h1
      rw [h_submodule_le] at h1
      have h2 := sub_eq_zero.1 h1.symm
      rw [← h_p_def_4] at h2
      rw [h2]
      by_cases h0 : e = 0 <;> simp [h0, eq_comm]
    · have h0 : e ≠ 0 := fun h => he (h ▸ mem_bounded_finsupp_iff.2 fun i => Nat.zero_le _)
      rw [ite_eq_right_iff.2 fun h => absurd h.symm h0, h_p_def_4, coeff_sum]
      exact Finset.sum_eq_zero fun j _ => product_coeff_vanishes_beyond_degree_sum (support_bounded_by_degree_linear_system_degree_bounds _ j) (nat_degree_bound_6 j) he
  let ψ : MvPolynomial (Fin N) (MvPolynomial (Fin m) ℤ) →+* MvPolynomial (Fin N) ℤ :=
    eval₂Hom (rename b).toRingHom X
  have h_fixes : ∀ a, ψ (C a) = rename b a := fun a => eval₂Hom_C _ _ _
  have psi_d_b : ∀ j, ψ (F (.inl j)) = f j := by
    intro j
    show eval₂ (rename b).toRingHom X (map C (f j)) = f j
    rw [eval₂_map, RingHom.ext_int ((rename b).toRingHom.comp C) C, eval₂_eta]
  have h_psi_inclusion_eq : ∀ i, ψ (F (.inr i)) = 0 := by
    intro i
    show eval₂ (rename b).toRingHom X (X (b i) - C (X i)) = 0
    simp
  rw [← h_fixes, ← hP, h_p_def_4, map_sum]
  refine Ideal.sum_mem _ fun j _ => ?_
  rw [map_mul]
  rcases j with j | i
  · exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, (psi_d_b j).symm⟩)
  · rw [h_psi_inclusion_eq i, mul_zero]; exact zero_mem _

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.hermitian_matrix_identities.linear_system_degree_bounds
