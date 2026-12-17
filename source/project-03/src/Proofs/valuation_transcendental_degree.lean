module
public import Proofs.charpoly_iterated_composition
public import Proofs.resultant_degree_bezout
public import Proofs.valuation_unit_condition

@[expose] public section

noncomputable section

open valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [transcendental_extension_class_valuation_derivation_degree k L]
variable {x y : L} {G : k[X][Y]} {π : k[X]}

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L] in
private theorem valuation_polynomial_bound_linear_recurrence_and_polynomial_bounds (P : place_type_measure_minkowski_constructions k L) (x : L) (q : k[X]) {m : ℕ} (hm : q.natDegree ≤ m) :
    P.1 (aeval x q) ≤ max 1 (P.1 x) ^ m := by
  rw [aeval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i hi => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  have hi' : i ≤ m := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)).trans hm
  refine mul_le_of_le_one_of_le ((P.valuation_le_one_implies_int_val_nonneg _).1 (by rw [P.valuation_base_field_trivial])) ?_
  exact (pow_le_pow_left₀ zero_le (le_max_right _ _) i).trans
    (pow_le_pow_right₀ (le_max_left _ _) hi')

private theorem ev_aeval_mvPolynomial (P : place_type_measure_minkowski_constructions k L) (hx : P.1 x ≤ 1) (q : k[X]) :
    P.1 (aeval x q) ≤ 1 ∧ P.ev (aeval x q) = q.eval (P.ev x) := by
  refine Polynomial.induction_on q (fun a => ?_) (fun p q hp hq => ?_) (fun n a h => ?_)
  · rw [aeval_C, eval_C]
    exact ⟨(P.valuation_le_one_implies_int_val_nonneg _).1 (by rw [P.valuation_base_field_trivial]), P.ev_eq_section_hom (by simp)⟩
  · rw [map_add, eval_add]
    exact ⟨P.1.map_add_le hp.1 hq.1, by rw [P.ev_add_tree_pullback_submodule hp.1 hq.1, hp.2, hq.2]⟩
  · rw [pow_succ, ← mul_assoc, map_mul, aeval_X, eval_mul, eval_X]
    exact ⟨(map_mul P.1 _ _).trans_le (mul_le_one' h.1 hx), by rw [P.ev_mul_valuation_derivation_degree h.1 hx, h.2]⟩

private theorem valuation_unit_nonzero_eq_one (P : place_type_measure_minkowski_constructions k L) {f : L} (hf : P.1 f ≤ 1) (h : P.ev f ≠ 0) :
    P.1 f = 1 :=
  le_antisymm hf (not_lt.1 fun c => h ((P.ev_eq_zero_iff_val_lt_one hf).2 c))

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L] in
private theorem le_finsum_of_finsupp {D : derivation_structure_standard_etale_charts k L} (h : 0 ≤ D) (P : place_type_measure_minkowski_constructions k L) : D P ≤ D.degree := by
  rw [Finsupp.degree_apply]
  by_cases hP : P ∈ D.support
  · exact Finset.single_le_sum (fun Q _ => by simpa using Finsupp.le_def.1 h Q) hP
  · rw [Finsupp.notMem_support_iff.1 hP]
    exact Finset.sum_nonneg fun Q _ => by simpa using Finsupp.le_def.1 h Q

theorem valuation_composition_degree_scaling (x : L) (hπ : 0 < π.natDegree) :
    (monomial_weight k (aeval x π))⁻ = (π.natDegree : ℤ) • (monomial_weight k x)⁻ := by
  ext P
  simp only [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply,
    Finsupp.smul_apply, smul_eq_mul, valuation_of_element]
  rcases le_or_gt (P.1 x) 1 with h | h
  · have h1 := (P.valuation_le_one_implies_int_val_nonneg _).2
      ((valuation_polynomial_bound_linear_recurrence_and_polynomial_bounds P x π le_rfl).trans (by rw [max_eq_left h, one_pow]))
    have h2 := (P.valuation_le_one_implies_int_val_nonneg x).2 h
    rw [max_eq_right (neg_nonpos.2 h1), max_eq_right (neg_nonpos.2 h2), mul_zero]
  · have hc : π.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt hπ)
    have hlead : P.1 (aeval x π) = P.1 x ^ π.natDegree := by
      conv_lhs => rw [← eraseLead_add_C_mul_X_pow π]
      rw [map_add, map_mul, aeval_C, map_pow, aeval_X, Valuation.map_add_eq_of_lt_right, map_mul,
        P.2.2 _ hc, one_mul, map_pow]
      rw [map_mul, P.2.2 _ hc, one_mul, map_pow]
      refine (valuation_polynomial_bound_linear_recurrence_and_polynomial_bounds P x _ (eraseLead_natDegree_le π)).trans_lt ?_
      rw [max_eq_right h.le]
      exact pow_lt_pow_right₀ h (by omega)
    have ho : P.valuation_log_val (aeval x π) = π.natDegree * P.valuation_log_val x := by
      rw [← P.valuation_pow_additive_valuation_derivation_degree, zpow_natCast]
      simp only [place_type_measure_minkowski_constructions.valuation_log_val, hlead, map_pow]
    have hneg : P.valuation_log_val x < 0 := not_le.1 fun c => (not_le.2 h) ((P.valuation_le_one_implies_int_val_nonneg x).1 c)
    have hd : (0 : ℤ) < π.natDegree := by exact_mod_cast hπ
    rw [ho, max_eq_left (by nlinarith), max_eq_left (by omega)]
    ring

theorem transcendental_composition_degree (hx : Transcendental k x) (hπ : 0 < π.natDegree) :
    Transcendental k (aeval x π) ∧ finrank k⟮aeval x π⟯ L = π.natDegree * finrank k⟮x⟯ L := by
  have ht : Transcendental k (aeval x π) := hx.aeval π hπ.ne'
    (mem_nonZeroDivisors_of_ne_zero (leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt hπ)))
  refine ⟨ht, ?_⟩
  have := congrArg Finsupp.degree (valuation_composition_degree_scaling x hπ)
  rw [transcendental_negative_degree ht, map_zsmul, transcendental_negative_degree hx, smul_eq_mul] at this
  exact_mod_cast this

theorem transcendental_shift_bound {t : L} (ht : Transcendental k t) (P : place_type_measure_minkowski_constructions k L) (a : k) :
    P.valuation_log_val (t - algebraMap k L a) ≤ finrank k⟮t⟯ L := by
  have hs : Transcendental k (t - algebraMap k L a) := by
    rw [transcendental_iff_not_in_range] at ht ⊢
    rintro ⟨c, hc⟩
    exact ht ⟨c + a, by rw [map_add, hc, sub_add_cancel]⟩
  have e : k⟮t - algebraMap k L a⟯ = k⟮t⟯ := by
    rw [sub_eq_add_neg, ← map_neg, adjoin_simple_add_algebraMap]
  rw [← e, ← transcendental_positive_degree hs]
  refine le_trans ?_ (le_finsum_of_finsupp (posPart_nonneg _) P)
  rw [posPart_def, Finsupp.sup_apply, valuation_of_element]
  exact le_max_left _ _

theorem transcendental_pair_structure.root_separation_and_derivative_bound (h : transcendental_pair_structure x y G) {ι : Type} {a : ι → k}
    (hspec : ∀ b : k, (discriminant_resultant_linear_recurrence_and_polynomial_bounds G.natDegree G).eval b = 0 ∨ (derivative π).eval b = 0 →
      ∃ i, π.eval b = a i)
    {P : place_type_measure_minkowski_constructions k L} (hx : P.1 x ≤ 1) (ha : ∀ i, P.ev (aeval x π) ≠ a i) :
    valuation_derivative_bound_linear_recurrence_and_polynomial_bounds x y G P ∧ P.1 (aeval x (derivative π)) = 1 ∧
      P.valuation_log_val (aeval x π - algebraMap k L (P.ev (aeval x π))) = 1 := by
  set b := P.ev x
  have homogeneous_form_eval_diophantine_approximation_main_2 : P.ev (aeval x π) = π.eval b := (ev_aeval_mvPolynomial P hx π).2
  have homogeneous_submodule_as_span : (discriminant_resultant_linear_recurrence_and_polynomial_bounds G.natDegree G).eval b ≠ 0 ∧ (derivative π).eval b ≠ 0 := by
    by_contra c
    rw [not_and_or, not_not, not_not] at c
    obtain ⟨i, hi⟩ := hspec b c
    exact ha i (homogeneous_form_eval_diophantine_approximation_main_2.trans hi)
  have one : ∀ q : k[X], q.eval b ≠ 0 → P.1 (aeval x q) = 1 := fun q hq =>
    valuation_unit_nonzero_eq_one P (ev_aeval_mvPolynomial P hx q).1 (by rw [(ev_aeval_mvPolynomial P hx q).2]; exact hq)
  have cone_satisfaction_2 := h.resultant_nonvanishing_implies_property hx (one _ homogeneous_submodule_as_span.1)
  refine ⟨cone_satisfaction_2, one _ homogeneous_submodule_as_span.2, ?_⟩
  set u := (π - C (π.eval b)) /ₘ (X - C b)
  have hu : (X - C b) * u = π - C (π.eval b) := mul_divByMonic_eq_iff_isRoot.2 (by simp)
  have select_local_pick_structure : u.eval b = (derivative π).eval b := by
    simpa [derivative_mul] using congrArg (fun q => (derivative q).eval b) hu
  have hfac : aeval x π - algebraMap k L (π.eval b) = (x - algebraMap k L b) * aeval x u := by
    simpa using (congrArg (aeval x) hu).symm
  have hu1 : P.1 (aeval x u) = 1 := one u (by rw [select_local_pick_structure]; exact homogeneous_submodule_as_span.2)
  have hx1 : P.valuation_log_val (x - algebraMap k L b) = 1 :=
    cone_satisfaction_2.monic_unit_condition h.monic h.aeval_eq_zero h.adjoin_conjugate_ranges_is_top
  have hx0 : x - algebraMap k L b ≠ 0 := fun e => by simp [e, place_type_measure_minkowski_constructions.valuation_log_val] at hx1
  have hu0 : aeval x u ≠ 0 := fun e => by simp [e] at hu1
  rw [homogeneous_form_eval_diophantine_approximation_main_2, hfac, P.valuation_mul_brunn_minkowski_lattice hx0 hu0, hx1, place_type_measure_minkowski_constructions.valuation_log_val, hu1]
  simp

omit [IsAlgClosed k] in
theorem transcendental_pair_structure.auxiliary_polynomial_construction_linear_recurrence_and_polynomial_bounds_3 {F : Type} [Field F] [CharZero F] [Algebra F k] {n : ℕ}
    {G₀ : F[X][Y]} (h : transcendental_pair_structure x y (G₀.map (mapRingHom (algebraMap F k))))
    (hn : G₀.natDegree = n) (hd : poly_degree_le n G₀) {B : F[X]}
    (hB : B = reversed_polynomial (2 * n ^ 2) (discriminant_resultant_linear_recurrence_and_polynomial_bounds n G₀)) :
    discriminant_resultant_linear_recurrence_and_polynomial_bounds n G₀ ≠ 0 ∧ B.Monic ∧ B.natDegree = 2 * n ^ 2 ∧ (iterated_composition (2 * n ^ 2) B).Monic ∧
      (iterated_composition (2 * n ^ 2) B).natDegree = (2 * n ^ 2).factorial ∧
      ∀ b : k, (discriminant_resultant_linear_recurrence_and_polynomial_bounds n (G₀.map (mapRingHom (algebraMap F k)))).eval b = 0 ∨
          (derivative ((iterated_composition (2 * n ^ 2) B).map (algebraMap F k))).eval b = 0 →
        ∃ i, ((iterated_composition (2 * n ^ 2) B).map (algebraMap F k)).eval b =
          algebraMap F k (iterated_eval_sequence (2 * n ^ 2) B i) := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap F k).injective
  have : FiniteDimensional k⟮x⟯ L := transcendental_finite_dimensional_valuation_derivation_degree h.transcendental
  have h_gap_strict : (G₀.map (mapRingHom (algebraMap F k))).natDegree = n := by
    rw [natDegree_map_eq_of_injective (map_injective _ (algebraMap F k).injective), hn]
  have hsep : dual_separation_condition k x := finite_dim_implies_predicate h.transcendental h.adjoin_conjugate_ranges_is_top
    (Nat.cast_ne_zero.2 Module.finrank_pos.ne')
  have hN : discriminant_resultant_linear_recurrence_and_polynomial_bounds n G₀ ≠ 0 := by
    have h0 := h.resultant_nonzero_under_condition hsep
    rw [h_gap_strict, resultant_commutes_with_ring_map_linear_recurrence_and_polynomial_bounds] at h0
    exact fun e => h0 (by rw [e, Polynomial.map_zero])
  have total_coeff_degree : (discriminant_resultant_linear_recurrence_and_polynomial_bounds n G₀).natDegree ≤ 2 * n ^ 2 := resultant_degree_bound_linear_recurrence_and_polynomial_bounds fun j =>
    natDegree_le_iff_coeff_eq_zero.2 fun i hi => by_contra fun c => by have := hd i j c; omega
  obtain ⟨b_le_approximation, h_l1_norm_height, hdvd⟩ := monic_divisor_exists hN total_coeff_degree
  rw [← hB] at b_le_approximation h_l1_norm_height hdvd
  obtain ⟨p_eq_maximal_ideal, h_divides_2⟩ := monic_and_degree b_le_approximation h_l1_norm_height
  refine ⟨hN, b_le_approximation, h_l1_norm_height, p_eq_maximal_ideal, h_divides_2, fun b hb => ?_⟩
  have h_map_nat_degree : (B.map (algebraMap F k)).natDegree = 2 * n ^ 2 := by
    rw [natDegree_map_eq_of_injective (algebraMap F k).injective, h_l1_norm_height]
  obtain ⟨i, hi⟩ := eval_decomposition_linear_recurrence_and_polynomial_bounds (b_le_approximation.map _) h_map_nat_degree b (by
    rcases hb with hb | hb
    · rw [resultant_commutes_with_ring_map_linear_recurrence_and_polynomial_bounds] at hb
      exact Or.inl (eval_eq_zero_of_dvd_of_eval_eq_zero (Polynomial.map_dvd _ hdvd) hb)
    · rw [commutes_with_map_linear_recurrence_and_polynomial_bounds_3 b_le_approximation h_l1_norm_height]
      exact Or.inr hb)
  exact ⟨i, by rw [← commutes_with_map_linear_recurrence_and_polynomial_bounds_3 b_le_approximation h_l1_norm_height, hi, commutes_with_map_linear_recurrence_and_polynomial_bounds_4 b_le_approximation h_l1_norm_height]⟩

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
