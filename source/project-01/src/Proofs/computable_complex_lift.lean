import Proofs.gaussian_approximation

namespace number_field_discriminant_height_bounds

open Complex ComplexConjugate

variable [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] [prime_ideal_containment_set.computable_ring] {A : Type} [Primcodable A] {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ}

theorem pi_T_nonzero_implies_sigma : ∃ e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ, low_rank_decomposition_circuit_complexity_encoding_3 e :=
  ring_hom_exists

theorem low_rank_decomposition_circuit_complexity_encoding_3.adjoin_algebraic_of_algebraically_independent (he : low_rank_decomposition_circuit_complexity_encoding_3 e) {f : A → ℂ} (h : low_rank_decomposition_circuit_complexity_encoding_3 f) {b : A → ℕ} (hb : Computable b)
    (k : ∀ a, ∃ z ∈ noncontracting_embedding (b a), e z = f a) : ∃ x : A → algebraic_closure_Q_galois_stabilizer_arithmetic, Computable x ∧ ∀ a, e (x a) = f a := by
  obtain ⟨R, r1, r2⟩ := galois_stable_sets_ring_automorphisms.computable_enumeration_of_set_galois_stable_sets_ring_automorphisms
  obtain ⟨x, x1, C0prime_lower_bound⟩ := recursively_enumerable_predicates_2.redpred_choice_function (r := fun y : A × algebraic_closure_Q_galois_stabilizer_arithmetic =>
      ∀ z ∈ R (b y.1), z = y.2 ∨ e z ≠ f y.1)
    (recursively_enumerable_predicates_2.redpred_ball_list (p := fun y : (A × algebraic_closure_Q_galois_stabilizer_arithmetic) × algebraic_closure_Q_galois_stabilizer_arithmetic => y.2 = y.1.2 ∨ e y.2 ≠ f y.1.1)
      (recursively_enumerable_predicates_2.repred_or_recursively_enumerable_predicates_3 (prime_ideal_containment_set.computable_pred_eq_computable_function_closure_5 (by fun_prop) (by fun_prop)).to_re
        ((he.comp Computable.snd).map_ne_zero_2 (h.comp (by fun_prop)))) (by fun_prop)) fun a => by
      obtain ⟨z, -, hz⟩ := k a
      exact ⟨z, fun y _ => or_iff_not_imp_left.2 fun hy h0 => hy (e.injective (h0.trans hz.symm))⟩
  refine ⟨x, x1, fun a => ?_⟩
  obtain ⟨z, term_one_x, total_scale⟩ := k a
  rw [← total_scale, (C0prime_lower_bound a z ((r2 _ _).2 term_one_x)).resolve_right (not_not.2 total_scale)]

theorem exists_equiv_of_measurable (he : low_rank_decomposition_circuit_complexity_encoding_3 e) : ∃ c : algebraic_closure_Q_galois_stabilizer_arithmetic → algebraic_closure_Q_galois_stabilizer_arithmetic, Computable c ∧ ∀ z, e (c z) = conj (e z) := by
  obtain ⟨S, s1, s2⟩ := galois_stable_sets_ring_automorphisms.computable_sublist_and_membership
  refine he.adjoin_algebraic_of_algebraically_independent he.conj (b := fun z => (S [z]).2) (by fun_prop) fun z => ?_
  obtain ⟨σ, hσ⟩ := ring_homs_differ_by_automorphism e ((starRingEnd ℂ).comp e)
  exact ⟨σ z, prime_ideal_containment_set.bound_set_stable_under_aut σ (((s2 [z]).2 z).1 ((s2 [z]).1 z (by simp))), (hσ z).symm⟩

variable {x y : A → algebraic_closure_Q_galois_stabilizer_arithmetic}

theorem computable_imaginary_part_is_zero (he : low_rank_decomposition_circuit_complexity_encoding_3 e) (hx : Computable x) : ComputablePred fun a => (e (x a)).im = 0 := by
  obtain ⟨c, c1, c2⟩ := exists_equiv_of_measurable he
  exact (prime_ideal_containment_set.computable_pred_eq_computable_function_closure_5 (c1.comp hx) hx).of_eq fun a => by
    rw [← e.injective.eq_iff, c2, conj_eq_iff_im]

theorem computable_positive_real_part (he : low_rank_decomposition_circuit_complexity_encoding_3 e) (hx : Computable x) : ComputablePred fun a => 0 < (e (x a)).re := by
  obtain ⟨c, c1, c2⟩ := exists_equiv_of_measurable he
  refine ComputablePred.computable_iff_re_compl_re'.2 ⟨computable_complex_positive_real_part_is_repredicate (he.comp hx), (recursively_enumerable_predicates_2.repred_or_recursively_enumerable_predicates_3
    (prime_ideal_containment_set.computable_pred_eq_computable_function_closure_5 (prime_ideal_containment_set.computable_add_computable_function_closure_2_3 hx (c1.comp hx)) (.const 0)).to_re (computable_complex_positive_real_part_is_repredicate (he.comp hx).int_neg_primrec)).of_eq fun a => ?_⟩
  rw [← e.injective.eq_iff, map_add, c2, add_conj, map_zero, ofReal_eq_zero, neg_re, not_lt]
  constructor
  · rintro (h | h) <;> linarith
  · exact fun h => h.eq_or_lt.imp (fun h => by linarith) fun h => by linarith

theorem computable_real_part_strict_inequality (he : low_rank_decomposition_circuit_complexity_encoding_3 e) (hx : Computable x) (hy : Computable y) :
    ComputablePred fun a => (e (x a)).re < (e (y a)).re :=
  (computable_positive_real_part he (prime_ideal_containment_set.computable_sub_computable_function_closure_5_4 hy hx)).of_eq fun a => by rw [map_sub, sub_re, sub_pos]

theorem computable_real_part_nonstrict_inequality (he : low_rank_decomposition_circuit_complexity_encoding_3 e) (hx : Computable x) (hy : Computable y) :
    ComputablePred fun a => (e (x a)).re ≤ (e (y a)).re :=
  (computable_real_part_strict_inequality he hy hx).not.of_eq fun _ => not_lt

theorem computable_norm_strict_inequality (he : low_rank_decomposition_circuit_complexity_encoding_3 e) (hx : Computable x) (hy : Computable y) :
    ComputablePred fun a => ‖e (x a)‖ < ‖e (y a)‖ := by
  obtain ⟨c, c1, c2⟩ := exists_equiv_of_measurable he
  refine (computable_real_part_strict_inequality he (prime_ideal_containment_set.computable_mul_computable_function_closure_2_3 hx (c1.comp hx)) (prime_ideal_containment_set.computable_mul_computable_function_closure_2_3 hy (c1.comp hy))).of_eq fun a => ?_
  rw [map_mul, map_mul, c2, c2, mul_conj, mul_conj, ofReal_re, ofReal_re, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]

theorem computable_norm_nonstrict_inequality (he : low_rank_decomposition_circuit_complexity_encoding_3 e) (hx : Computable x) (hy : Computable y) :
    ComputablePred fun a => ‖e (x a)‖ ≤ ‖e (y a)‖ :=
  (computable_norm_strict_inequality he hy hx).not.of_eq fun _ => not_lt

theorem computable_finite_ring_hom_witness (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) : ∃ I : List algebraic_closure_Q_galois_stabilizer_arithmetic → List (List algebraic_closure_Q_galois_stabilizer_arithmetic), Computable I ∧
    ∀ xs (P : List ℂ → Prop), (∀ Y_sum_component ∈ I xs, P (Y_sum_component.map e)) ↔ ∀ e' : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ, P (xs.map e') := by
  obtain ⟨J, aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay⟩ := galois_stable_sets_ring_automorphisms.computable_fixed_point_aut_image list_aut_equiv_computable_pred_main
  refine ⟨fun xs => J ([], xs), by fun_prop, fun xs P => ⟨fun h e' => ?_, fun h Y_sum_component hy => ?_⟩⟩
  · obtain ⟨σ, hσ⟩ := ring_homs_differ_by_automorphism e e'
    have := h _ ((j_cusp_form_discriminant_decay _ _ _).2 ⟨σ, by simp, rfl⟩)
    rwa [List.map_map, show (e ∘ σ : algebraic_closure_Q_galois_stabilizer_arithmetic → ℂ) = e' from funext fun z => (hσ z).symm] at this
  · obtain ⟨σ, -, rfl⟩ := (j_cusp_form_discriminant_decay _ _ _).1 hy
    rw [List.map_map]
    exact h (e.comp (σ : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic))

end number_field_discriminant_height_bounds
