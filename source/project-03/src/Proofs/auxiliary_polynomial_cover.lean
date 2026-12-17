module
public import Proofs.poly_factorization_exist
public import Proofs.resultant_degree_bezout
public import Proofs.valuation_unit_condition

@[expose] public section

noncomputable section

open valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [transcendental_extension_class_valuation_derivation_degree k L]
variable {io : Type} [Fintype io] {A : derivation_structure_standard_etale_charts k L} {n c : ℕ} {e : io → L}

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L] in
private theorem coeff_natDegree_le_degree {G : k[X][Y]} {d : ℕ} (h : poly_degree_le d G) (j : ℕ) :
    (G.coeff j).natDegree ≤ d :=
  natDegree_le_iff_coeff_eq_zero.2 fun i hi => by
    by_contra kernel_nonzero
    have := h i j kernel_nonzero
    omega

private theorem abs_eval_polynomial_bound (P : place_type_measure_minkowski_constructions k L) {x : L} (hx : P.1 x ≤ 1) (N : k[X]) :
    P.1 (aeval x N) ≤ 1 ∧ P.ev (aeval x N) = N.eval (P.ev x) := by
  induction N using Polynomial.induction_on with
  | C a =>
    rw [aeval_C, eval_C]
    exact ⟨valuation_unit_bound_valuation_derivation_degree P a, P.ev_eq_section_hom (by simp)⟩
  | add p q hp hq =>
    rw [map_add, eval_add]
    exact ⟨P.1.map_add_le hp.1 hq.1, by rw [P.ev_add_tree_pullback_submodule hp.1 hq.1, hp.2, hq.2]⟩
  | monomial m a h =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, eval_mul, eval_X]
    exact ⟨(map_mul P.1 _ _).trans_le (mul_le_one' h.1 hx), by rw [P.ev_mul_valuation_derivation_degree h.1 hx, h.2]⟩

private theorem not_le_shifted_ideal (hA : A.degree = n) (hg : 2 * genus_2 k L + 1 ≤ n)
    (P : place_type_measure_minkowski_constructions k L) : ¬bounded_element_submodule A ≤ bounded_element_submodule (A - scaled_base_point P) := by
  intro h
  have h₁ := degree_plus_one_identity (D := A) (by omega)
  have h₂ := degree_plus_one_identity (D := A - scaled_base_point P) (by rw [map_sub, Finsupp.degree_single]; omega)
  have hle : A - scaled_base_point P ≤ A := sub_le_self _ (Finsupp.single_nonneg.2 zero_le_one)
  rw [bounded_dimension, le_antisymm (valuation_set_monotone_valuation_derivation_degree hle) h, ← bounded_dimension, map_sub, Finsupp.degree_single] at h₂
  omega

private theorem exists_linear_form_cover (hA : A.degree = n) (hg : 2 * genus_2 k L + 1 ≤ n)
    (hc : char_not_divides_up_to_c k c) (he : Submodule.span k (Set.range e) = bounded_element_submodule A) (T : Finset (place_type_measure_minkowski_constructions k L))
    (hT : T.card ≤ c) : ∃ la : io → Fin (c + 1), ∀ P ∈ T, valuation_exponential_condition A (weighted_sum_eval_linear_recurrence_and_polynomial_bounds e la) P := by
  obtain ⟨la, hla⟩ := avoid_finitely_many_submodules hc e T hT (fun P => bounded_element_submodule (A - scaled_base_point P)) fun P _ => by
    rw [he]
    exact not_le_shifted_ideal hA hg P
  exact ⟨la, fun P hP => (relation_iff_not_in_spectrum (he ▸ weighted_sum_in_span_linear_recurrence_and_polynomial_bounds e la)).2 (hla P hP)⟩

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L] in
private theorem map_matrix_columnwise (h_col_index la₁ la₂ : io → Fin (c + 1)) :
    triple_weighted_sum_linear_recurrence_and_polynomial_bounds e ![h_col_index, la₁, la₂] = ![weighted_sum_eval_linear_recurrence_and_polynomial_bounds e h_col_index, weighted_sum_eval_linear_recurrence_and_polynomial_bounds e la₁, weighted_sum_eval_linear_recurrence_and_polynomial_bounds e la₂] := by
  funext i
  fin_cases i <;> rfl

theorem exists_auxiliary_polynomial_finite_cover {n₀ : ℕ} (hA : A.degree = n) (hg : 2 * genus_2 k L + 1 ≤ n)
    (hc : char_not_divides_up_to_c k c) (hn₀ : 1 ≤ n₀) (derivation_valuation_transfer_from_hypotheses : n₀ * n + n ≤ c)
    (he : Submodule.span k (Set.range e) = bounded_element_submodule A) (T : Finset (place_type_measure_minkowski_constructions k L)) (hcard : T.card ≤ n₀) :
    ∃ (la : Fin 3 → io → Fin (c + 1)) (G : k[X][Y]), full_triple_polynomial_structure A (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la) G ∧
      ∀ P ∈ T, valuation_derivative_bound_linear_recurrence_and_polynomial_bounds (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) G P := by
  classical
  obtain ⟨T', hT', h_antidiag_card_bound, hsub⟩ :
      ∃ T' : Finset (place_type_measure_minkowski_constructions k L), T'.Nonempty ∧ T'.card ≤ n₀ ∧ T ⊆ T' := by
    rcases T.eq_empty_or_nonempty with rfl | hT
    · obtain ⟨P⟩ := (places_infinite_instance (k := k) (F := L)).nonempty
      exact ⟨{P}, Finset.singleton_nonempty P, by simpa using hn₀, Finset.empty_subset _⟩
    · exact ⟨T, hT, hcard, subset_rfl⟩
  have h_n_exists_2 : n₀ ≤ c := by nlinarith
  obtain ⟨h_col_index, h_cover_10⟩ := exists_linear_form_cover hA hg hc he T' (h_antidiag_card_bound.trans h_n_exists_2)
  obtain ⟨la₁, la₂, G, hG, cone_satisfaction_2⟩ := existence_of_polynomial_factorization_linear_recurrence_and_polynomial_bounds hA hg hc derivation_valuation_transfer_from_hypotheses he T' hT' h_antidiag_card_bound
    (he ▸ weighted_sum_in_span_linear_recurrence_and_polynomial_bounds e h_col_index) h_cover_10
  refine ⟨![h_col_index, la₁, la₂], G, by rw [map_matrix_columnwise]; exact hG, fun P hP => ?_⟩
  rw [map_matrix_columnwise]
  exact cone_satisfaction_2 P (hsub hP)

theorem exists_auxiliary_polynomial_all_abs (hA : A.degree = n) (hg : 2 * genus_2 k L + 1 ≤ n)
    (hc : char_not_divides_up_to_c k c) (derivation_valuation_transfer_from_hypotheses : 8 * n ^ 4 ≤ c) (he : Submodule.span k (Set.range e) = bounded_element_submodule A) :
    ∃ (la : Fin 3 → io → Fin (c + 1)) (G : k[X][Y]), full_triple_polynomial_structure A (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la) G ∧
      ∀ P, P.valuation_log_val (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la 0) + A P ≤ 1 := by
  classical
  have hn : 1 ≤ n := by omega
  have im_lower_bound_relaxation : n ^ 3 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  have h_sq_le_pow4 : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  have one_minus_s_sq : n ≤ n ^ 4 := by simpa using Nat.pow_le_pow_right hn (by norm_num : 1 ≤ 4)
  obtain ⟨la, G, hG, -⟩ := exists_auxiliary_polynomial_finite_cover (c := 2 * n) (n₀ := 1) (T := ∅) hA hg
    (hc.mono (by omega)) le_rfl (by omega) he (by simp)
  have h_gap_strict : G.natDegree = n := by have := hG.nat_degree_equals_A_degree; omega
  have valuation_bound_submodule_2 := hG.half_module.resultant_nonzero_under_condition hG.coordinate_field_transcendental_separable
  have h_exists_n : (discriminant_resultant_linear_recurrence_and_polynomial_bounds G.natDegree G).natDegree ≤ 2 * n ^ 2 := by
    rw [← h_gap_strict]
    exact resultant_degree_bound_linear_recurrence_and_polynomial_bounds (coeff_natDegree_le_degree hG.poly_degree_le_2)
  obtain ⟨a, ha⟩ : ∃ a : Fin (2 * n ^ 2 + 1), (discriminant_resultant_linear_recurrence_and_polynomial_bounds G.natDegree G).eval (-((a : ℕ) : k)) ≠ 0 := by
    by_contra! H
    have hinj := (hc.mono (by omega : 2 * n ^ 2 ≤ c)).nat_cast_injective_up_to_bound
    have hsub : (Finset.univ.image fun a : Fin (2 * n ^ 2 + 1) => -((a : ℕ) : k)) ⊆
        (discriminant_resultant_linear_recurrence_and_polynomial_bounds G.natDegree G).roots.toFinset := fun r hr => by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hr
      exact Multiset.mem_toFinset.2 ((mem_roots valuation_bound_submodule_2).2 (H a))
    have h₁ := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ fun a b h => hinj (neg_injective h), Finset.card_univ,
      Fintype.card_fin] at h₁
    have h₂ := (Multiset.toFinset_card_le _).trans (card_roots' (discriminant_resultant_linear_recurrence_and_polynomial_bounds G.natDegree G))
    omega
  set s := triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la with hs
  set b : k := ((a : ℕ) : k) with hb
  obtain ⟨hs0, -⟩ := hG.ne_zero_of_equiv
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ i, (la 1 i : ℕ) + a * la 0 i < c + 1 := fun i => by
    have h₁ := (la 1 i).isLt
    have h₀ := (la 0 i).isLt
    have hlt := a.isLt
    calc (la 1 i : ℕ) + a * la 0 i ≤ 2 * n + 2 * n ^ 2 * (2 * n) := by gcongr <;> omega
      _ < c + 1 := by nlinarith
  let h_col_index : io → Fin (c + 1) := fun i => ⟨la 1 i + a * la 0 i, homogeneous_poly_eval_bound_galois_valuation_analytic_structure i⟩
  have hs₀ : weighted_sum_eval_linear_recurrence_and_polynomial_bounds e h_col_index = (ratio_first_second s + algebraMap k L b) * s 0 := by
    rw [add_mul, ratio_first_second, div_mul_cancel₀ _ hs0]
    simp only [weighted_sum_eval_linear_recurrence_and_polynomial_bounds, h_col_index, hs, triple_weighted_sum_linear_recurrence_and_polynomial_bounds, hb, map_natCast, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    ring
  have hxb : ratio_first_second s + algebraMap k L b ≠ 0 := fun h =>
    transcendental_iff_not_in_range.1 hG.transcendental ⟨-b, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left h).symm⟩
  have kernel_nonzero : weighted_sum_eval_linear_recurrence_and_polynomial_bounds e h_col_index ≠ 0 := by rw [hs₀]; exact mul_ne_zero hxb hs0
  have hbound : ∀ P : place_type_measure_minkowski_constructions k L, P.valuation_log_val (weighted_sum_eval_linear_recurrence_and_polynomial_bounds e h_col_index) + A P ≤ 1 := by
    intro P
    by_cases h0 : valuation_exponential_condition A (s 0) P
    · have hx : P.1 (ratio_first_second s) ≤ 1 := (hG.valuation_bound_iff_condition P).2 h0
      have hxa : P.valuation_log_val (ratio_first_second s + algebraMap k L b) ≤ 1 := by
        by_cases hlt : P.1 (ratio_first_second s + algebraMap k L b) < 1
        · have homogeneous_form_eval_diophantine_approximation_main_2 : P.ev (ratio_first_second s) = -b := P.ev_eq_section_hom (by rwa [map_neg, sub_neg_eq_add])
          have eval_diophantine_fn := abs_eval_polynomial_bound P hx (discriminant_resultant_linear_recurrence_and_polynomial_bounds G.natDegree G)
          have h_descent_approx : P.1 (aeval (ratio_first_second s) (discriminant_resultant_linear_recurrence_and_polynomial_bounds G.natDegree G)) = 1 := by
            refine le_antisymm eval_diophantine_fn.1 (not_lt.1 fun hlt' => ha ?_)
            rw [← homogeneous_form_eval_diophantine_approximation_main_2, ← eval_diophantine_fn.2]
            exact (P.ev_eq_zero_iff_val_lt_one eval_diophantine_fn.1).2 hlt'
          have h1 := (hG.half_module.resultant_nonvanishing_implies_property hx h_descent_approx).monic_unit_condition hG.half_module.monic
            hG.half_module.aeval_eq_zero hG.half_module.adjoin_conjugate_ranges_is_top
          rw [homogeneous_form_eval_diophantine_approximation_main_2, map_neg, sub_neg_eq_add] at h1
          exact h1.le
        · have h₁ : 0 ≤ P.valuation_log_val (ratio_first_second s + algebraMap k L b) :=
            (P.valuation_le_one_implies_int_val_nonneg _).2 (P.1.map_add_le hx (valuation_unit_bound_valuation_derivation_degree P b))
          have h₂ : ¬0 < P.valuation_log_val (ratio_first_second s + algebraMap k L b) := fun h => hlt ((P.valuation_of_over_prime_positive hxb).1 h)
          omega
      rw [hs₀, P.valuation_mul_brunn_minkowski_lattice hxb hs0, (relation_iff_eval_eq_neg hs0).1 h0]
      omega
    · have h1 : valuation_exponential_condition A (s 1) P := (hG.free P).resolve_left h0
      have hlt : P.1 (algebraMap k L b * s 0) < P.1 (s 1) := by
        rw [map_mul, h1]
        exact (mul_le_of_le_one_left' (valuation_unit_bound_valuation_derivation_degree P b)).trans_lt
          (lt_of_le_of_ne (mem_bounded_iff_valuation_bound.1 (hG.mem 0) P) h0)
      have hex : valuation_exponential_condition A (weighted_sum_eval_linear_recurrence_and_polynomial_bounds e h_col_index) P := by
        rw [hs₀, add_mul, ratio_first_second, div_mul_cancel₀ _ hs0, valuation_exponential_condition,
          P.1.map_add_eq_of_lt_left hlt]
        exact h1
      rw [(relation_iff_eval_eq_neg kernel_nonzero).1 hex]
      omega
  obtain ⟨Z, -, morphism_evaluation_at_points⟩ := finite_complement_of_relation (he ▸ weighted_sum_in_span_linear_recurrence_and_polynomial_bounds e h_col_index) kernel_nonzero
  obtain ⟨P₀, hP₀⟩ := Infinite.exists_notMem_finset Z
  obtain ⟨la₁, la₂, G', hG', -⟩ := existence_of_polynomial_factorization_linear_recurrence_and_polynomial_bounds (n₀ := 1) hA hg hc (by omega) he {P₀}
    (Finset.singleton_nonempty _) (by simp) (he ▸ weighted_sum_in_span_linear_recurrence_and_polynomial_bounds e h_col_index) fun P hP => by
      rw [Finset.mem_singleton.1 hP]
      by_contra h
      exact hP₀ ((morphism_evaluation_at_points P₀).2 h)
  exact ⟨![h_col_index, la₁, la₂], G', by rw [map_matrix_columnwise]; exact hG', hbound⟩

theorem full_triple_polynomial_structure.auxiliary_polynomial_dichotomy {s : Fin 3 → L} {G : k[X][Y]} (h : full_triple_polynomial_structure A s G)
    (hA : A.degree = n) (hg : 2 * genus_2 k L + 1 ≤ n) (hc : char_not_divides_up_to_c k c) (derivation_valuation_transfer_from_hypotheses : 8 * n ^ 4 ≤ c)
    (he : Submodule.span k (Set.range e) = bounded_element_submodule A) :
    ∃ (la : Fin 3 → io → Fin (c + 1)) (G' : k[X][Y]), full_triple_polynomial_structure A (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la) G' ∧
      ∀ P : place_type_measure_minkowski_constructions k L, (P.1 (ratio_first_second s) ≤ 1 ∧ P.1 (aeval (ratio_first_second s) (discriminant_resultant_linear_recurrence_and_polynomial_bounds n G)) = 1) ∨
        valuation_derivative_bound_linear_recurrence_and_polynomial_bounds (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) G' P := by
  classical
  have hn : 1 ≤ n := by omega
  have h_sq_le_pow4 : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  have one_minus_s_sq : n ≤ n ^ 4 := by simpa using Nat.pow_le_pow_right hn (by norm_num : 1 ≤ 4)
  have h_gap_strict : G.natDegree = n := by have := h.nat_degree_equals_A_degree; omega
  have valuation_bound_submodule_2 : discriminant_resultant_linear_recurrence_and_polynomial_bounds n G ≠ 0 := h_gap_strict ▸ h.half_module.resultant_nonzero_under_condition h.coordinate_field_transcendental_separable
  have h_exists_n : (discriminant_resultant_linear_recurrence_and_polynomial_bounds n G).natDegree ≤ 2 * n ^ 2 :=
    resultant_degree_bound_linear_recurrence_and_polynomial_bounds (h_gap_strict ▸ coeff_natDegree_le_degree h.poly_degree_le_2)
  obtain ⟨hs0, -⟩ := h.ne_zero_of_equiv
  obtain ⟨Z₀, zero_set_exists, h_complement_prop⟩ := finite_complement_of_relation (h.mem 0) hs0
  have hz_property : ∀ r : k, ∃ Z : Finset (place_type_measure_minkowski_constructions k L), Z.card ≤ n ∧
      ∀ P, P.1 (ratio_first_second s) ≤ 1 → P.1 (ratio_first_second s - algebraMap k L r) < 1 → P ∈ Z := by
    intro r
    have hfac : s 1 - algebraMap k L r * s 0 = (ratio_first_second s - algebraMap k L r) * s 0 := by
      rw [sub_mul, ratio_first_second, div_mul_cancel₀ _ hs0]
    have hmem : s 1 - algebraMap k L r * s 0 ∈ bounded_element_submodule A := by
      rw [← Algebra.smul_def]
      exact sub_mem (h.mem 1) (Submodule.smul_mem _ r (h.mem 0))
    have hxr : ratio_first_second s - algebraMap k L r ≠ 0 := fun h' =>
      transcendental_iff_not_in_range.1 h.transcendental ⟨r, (sub_eq_zero.1 h').symm⟩
    obtain ⟨Z, morphism_evaluation_at_points, hZ'⟩ := finite_complement_of_relation hmem (by rw [hfac]; exact mul_ne_zero hxr hs0)
    refine ⟨Z, by omega, fun P hx hlt => (hZ' P).2 fun hex => hlt.ne ?_⟩
    rw [valuation_exponential_condition, hfac, map_mul, (h.valuation_bound_iff_condition P).1 hx] at hex
    exact mul_right_cancel₀ WithZero.exp_ne_zero (hex.trans (one_mul _).symm)
  choose isometry_structure hz_property using hz_property
  let T := Z₀ ∪ (discriminant_resultant_linear_recurrence_and_polynomial_bounds n G).roots.toFinset.biUnion isometry_structure
  have hT : T.card ≤ 2 * n ^ 3 + n :=
    calc T.card ≤ Z₀.card + ((discriminant_resultant_linear_recurrence_and_polynomial_bounds n G).roots.toFinset.biUnion isometry_structure).card :=
          Finset.card_union_le _ _
      _ ≤ n + (discriminant_resultant_linear_recurrence_and_polynomial_bounds n G).roots.toFinset.card * n :=
          add_le_add (by omega) (Finset.card_biUnion_le_card_mul _ _ _ fun r _ => (hz_property r).1)
      _ ≤ n + 2 * n ^ 2 * n := by
          gcongr
          exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans h_exists_n)
      _ = 2 * n ^ 3 + n := by ring
  obtain ⟨la, G', hG', cone_satisfaction_2⟩ := exists_auxiliary_polynomial_finite_cover (n₀ := 2 * n ^ 3 + n) hA hg hc (by omega)
    (by nlinarith) he T hT
  refine ⟨la, G', hG', fun P => ?_⟩
  by_cases hP : P ∈ T
  · exact Or.inr (cone_satisfaction_2 P hP)
  · have h0 : valuation_exponential_condition A (s 0) P := by
      by_contra h0
      exact hP (Finset.mem_union_left _ ((h_complement_prop P).2 h0))
    have hx := (h.valuation_bound_iff_condition P).2 h0
    have homogeneous_form_eval_diophantine_approximation_main_2 := abs_eval_polynomial_bound P hx (discriminant_resultant_linear_recurrence_and_polynomial_bounds n G)
    refine Or.inl ⟨hx, le_antisymm homogeneous_form_eval_diophantine_approximation_main_2.1 (not_lt.1 fun hlt => hP ?_)⟩
    have hr : (discriminant_resultant_linear_recurrence_and_polynomial_bounds n G).eval (P.ev (ratio_first_second s)) = 0 := homogeneous_form_eval_diophantine_approximation_main_2.2 ▸ (P.ev_eq_zero_iff_val_lt_one homogeneous_form_eval_diophantine_approximation_main_2.1).2 hlt
    exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨_,
      Multiset.mem_toFinset.2 ((mem_roots valuation_bound_submodule_2).2 hr), (hz_property _).2 P hx (P.ring_hom_to_spec_construction hx)⟩)

theorem two_auxiliary_polynomials_cover_all (hA : A.degree = n) (hg : 2 * genus_2 k L + 1 ≤ n) (hc : char_not_divides_up_to_c k c)
    (derivation_valuation_transfer_from_hypotheses : 8 * n ^ 4 ≤ c) (he : Submodule.span k (Set.range e) = bounded_element_submodule A) :
    ∃ (la la' : Fin 3 → io → Fin (c + 1)) (G G' : k[X][Y]), full_triple_polynomial_structure A (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la) G ∧
      full_triple_polynomial_structure A (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la') G' ∧ (∀ P, P.valuation_log_val (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la 0) + A P ≤ 1) ∧
      (∀ P : place_type_measure_minkowski_constructions k L, (P.1 (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) ≤ 1 ∧
          P.1 (aeval (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) (discriminant_resultant_linear_recurrence_and_polynomial_bounds n G)) = 1) ∨
        valuation_derivative_bound_linear_recurrence_and_polynomial_bounds (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la')) (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la')) G' P) ∧
      ∀ P, valuation_derivative_bound_linear_recurrence_and_polynomial_bounds (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) G P ∨
        valuation_derivative_bound_linear_recurrence_and_polynomial_bounds (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la')) (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la')) G' P := by
  obtain ⟨la, G, hG, every_mv_polynomial_is_bounded⟩ := exists_auxiliary_polynomial_all_abs hA hg hc derivation_valuation_transfer_from_hypotheses he
  obtain ⟨la', G', hG', h_move_eq_2⟩ := hG.auxiliary_polynomial_dichotomy hA hg hc derivation_valuation_transfer_from_hypotheses he
  have h_gap_strict : G.natDegree = n := by have := hG.nat_degree_equals_A_degree; omega
  refine ⟨la, la', G, G', hG, hG', every_mv_polynomial_is_bounded, h_move_eq_2, fun P => (h_move_eq_2 P).imp_left fun hP => ?_⟩
  exact hG.half_module.resultant_nonvanishing_implies_property hP.1 (by rw [h_gap_strict]; exact hP.2)

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
