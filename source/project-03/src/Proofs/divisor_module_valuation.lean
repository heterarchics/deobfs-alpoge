module
public import Proofs.valuation_divisor_properties

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace valuation_derivation_degree.V

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [transcendental_extension_class_valuation_derivation_degree k F]

theorem degree_minus_invariant_monotone {D E : derivation_structure_standard_etale_charts k F} (hD : D ≤ E) : D.degree - bounded_dimension D ≤ E.degree - bounded_dimension E := by
  have := v_bound_sub_effective_divisor E (sub_nonneg.2 hD)
  rw [sub_sub_cancel, map_sub] at this
  omega

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
theorem valuation_of_element_in_module (f : F) : monomial_weight k f ∈ valuation_span_submodule k F := Submodule.subset_span ⟨f, rfl⟩

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
theorem exists_nonzero_in_divisor_module {D : derivation_structure_standard_etale_charts k F} (hD : 0 < bounded_dimension D) : ∃ f ∈ bounded_element_submodule D, f ≠ 0 :=
  (bounded_element_submodule D).exists_mem_ne_zero_of_ne_bot fun e => by
    rw [bounded_dimension, e, finrank_bot] at hD
    exact hD.false

theorem exists_degree_zero_shift_preserving_valuation {D : derivation_structure_standard_etale_charts k F} (hD : 0 < bounded_dimension D) :
    ∃ A : derivation_structure_standard_etale_charts k F, A.degree = 0 ∧ 0 ≤ D + A ∧ ∀ E, bounded_dimension (E + A) = bounded_dimension E := by
  obtain ⟨f, f1, pair_zero_eq_encode_decode_state⟩ := exists_nonzero_in_divisor_module hD
  exact ⟨monomial_weight k f, valuation_degree_zero f, add_comm D _ ▸ (mem_divisor_module_iff pair_zero_eq_encode_decode_state).1 f1, v_bound_add_principal_invariant (valuation_of_element_in_module f)⟩

theorem exists_nonneg_divisor_containing_element (f : F) : ∃ E : derivation_structure_standard_etale_charts k F, 0 ≤ E ∧ f ∈ bounded_element_submodule E := by
  rcases eq_or_ne f 0 with rfl | pair_zero_eq_encode_decode_state
  · exact ⟨0, le_rfl, zero_mem _⟩
  exact ⟨-monomial_weight k f ⊔ 0, le_sup_right, valuation_set_monotone_valuation_derivation_degree le_sup_left ((mem_divisor_module_iff pair_zero_eq_encode_decode_state).2 (by simp))⟩

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
theorem power_in_scaled_divisor_module {H : derivation_structure_standard_etale_charts k F} {t : F} (hH : t ∈ bounded_element_submodule H) (i : ℕ) : t ^ i ∈ bounded_element_submodule (i • H) := by
  induction i with
  | zero => exact mem_bounded_iff_valuation_bound.2 fun v => by simp
  | succ i ih =>
    rw [pow_succ, succ_nsmul]
    exact valuation_set_mul_closed_valuation_derivation_degree ih hH

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
theorem transcendental_powers_linearly_independent {t : F} (h : Transcendental k t) : LinearIndependent k fun i : ℕ => t ^ i := by
  have := (Polynomial.basisMonomials k).linearIndependent.map'
    (Polynomial.aeval t).toLinearMap (LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 h))
  simpa [Function.comp_def, Polynomial.aeval_monomial] using this

theorem bounded_degree_minus_valuation_for_transcendental {t : F} (h : Transcendental k t) :
    ∃ M : ℤ, ∀ n : ℕ, (n • (monomial_weight k t)⁻).degree - bounded_dimension (n • (monomial_weight k t)⁻) ≤ M := by
  have := transcendental_finite_dimensional_valuation_derivation_degree h
  have t0 : t ≠ 0 := fun c => h (c ▸ isAlgebraic_zero)
  have hH : t ∈ bounded_element_submodule (monomial_weight k t)⁻ := (mem_divisor_module_iff t0).2 (by
    rw [← eq_add_of_sub_eq (posPart_sub_negPart (monomial_weight k t))]
    exact posPart_nonneg _)
  have hd := transcendental_negative_degree h
  have H0 := negPart_nonneg (monomial_weight k t)
  generalize (monomial_weight k t)⁻ = H at hH hd H0
  let e := finBasis k⟮t⟯ F
  choose E schwarz_lemma_monotonicity apply_single_index using fun j => exists_nonneg_divisor_containing_element (k := k) (e j)
  have s0 : 0 ≤ ∑ j, E j := Finset.sum_nonneg fun j _ => schwarz_lemma_monotonicity j
  refine ⟨(∑ j, E j).degree, fun n => (degree_minus_invariant_monotone (le_add_of_nonneg_right s0)).trans ?_⟩
  have q_times_H1_times_exp_le_H1_pi : LinearIndependent k fun i : Fin n => AdjoinSimple.gen k t ^ i.val :=
    .of_comp k⟮t⟯.val.toLinearMap ((transcendental_powers_linearly_independent h).comp _ Fin.val_injective)
  have H1_pi_plus_terms_le_exp_T := linearIndependent_smul q_times_H1_times_exp_le_H1_pi e.linearIndependent
  have m : ∀ q : Fin n × Fin (finrank k⟮t⟯ F),
      AdjoinSimple.gen k t ^ q.1.val • e q.2 ∈ bounded_element_submodule (n • H + ∑ j, E j) := fun q =>
    valuation_set_mul_closed_valuation_derivation_degree (valuation_set_monotone_valuation_derivation_degree (nsmul_le_nsmul_left H0 q.1.2.le) (power_in_scaled_divisor_module hH _))
      (valuation_set_monotone_valuation_derivation_degree (Finset.single_le_sum (fun j _ => schwarz_lemma_monotonicity j) (Finset.mem_univ _)) (apply_single_index q.2))
  have cp_log_q_times_H1_pi_le_q_times := (LinearIndependent.of_comp (v := fun q => (⟨_, m q⟩ : bounded_element_submodule _)) (bounded_element_submodule _).subtype
    H1_pi_plus_terms_le_exp_T).fintype_card_le_finrank
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at cp_log_q_times_H1_pi_le_q_times
  rw [map_add, map_nsmul, hd, nsmul_eq_mul, bounded_dimension]
  have : (n : ℤ) * finrank k⟮t⟯ F ≤ finrank k (bounded_element_submodule (n • H + ∑ j, E j)) := by exact_mod_cast cp_log_q_times_H1_pi_le_q_times
  omega

theorem bounded_degree_minus_valuation : ∃ M : ℤ, ∀ D : derivation_structure_standard_etale_charts k F, D.degree - bounded_dimension D ≤ M := by
  obtain ⟨t, h, _⟩ := transcendental_extension_class_valuation_derivation_degree.ex (k := k) (F := F)
  obtain ⟨M, hM⟩ := bounded_degree_minus_valuation_for_transcendental h
  have hd := transcendental_negative_degree h
  generalize (monomial_weight k t)⁻ = H at hM hd
  refine ⟨M, fun D => (degree_minus_invariant_monotone (le_sup_left (b := 0))).trans ?_⟩
  let n := (M + (D ⊔ 0).degree + 1).toNat
  have h1 := hM n
  have h2 := v_bound_sub_effective_divisor (n • H) (le_sup_right : 0 ≤ D ⊔ 0)
  have h3 : (n : ℤ) ≤ (n • H).degree := by
    rw [map_nsmul, hd, nsmul_eq_mul]
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast finrank_pos)
  obtain ⟨A, a1, a2, a3⟩ := exists_degree_zero_shift_preserving_valuation (D := n • H - D ⊔ 0) (by omega)
  have h4 := degree_minus_invariant_monotone (D := D ⊔ 0 - A) (E := n • H) (by
    rw [← sub_nonneg]; convert a2 using 1; abel)
  rw [← a3, sub_add_cancel, map_sub, a1] at h4
  omega

theorem exists_galois_group_element : ∃ g, integral_covering_and_lifting k F g := by
  obtain ⟨M, hM⟩ := bounded_degree_minus_valuation (k := k) (F := F)
  obtain ⟨_, ⟨D₀, rfl⟩, h⟩ := Int.exists_greatest_of_bdd
    (P := fun z => ∃ D : derivation_structure_standard_etale_charts k F, D.degree - bounded_dimension D = z) ⟨M, by rintro _ ⟨D, rfl⟩; exact hM D⟩
    ⟨_, 0, rfl⟩
  replace h := fun D : derivation_structure_standard_etale_charts k F => h _ ⟨D, rfl⟩
  have drop_first_var_aeval := h 0
  have ceiling_quotient_formula := v_bound_le_degree_plus_one (k := k) (F := F) (D := 0) (by simp)
  rw [map_zero] at drop_first_var_aeval ceiling_quotient_formula
  refine ⟨(D₀.degree - bounded_dimension D₀ + 1).toNat, D₀.degree + (D₀.degree - bounded_dimension D₀ + 1), fun D hD => ?_⟩
  have degree_formula_local_embedding_approximation := h (D - D₀)
  rw [map_sub] at degree_formula_local_embedding_approximation
  obtain ⟨A, a1, a2, a3⟩ := exists_degree_zero_shift_preserving_valuation (D := D - D₀) (by omega)
  have unit_shift_lemma := degree_minus_invariant_monotone (D := D₀) (E := D + A) (by rw [← sub_nonneg]; convert a2 using 1; abel)
  have pair_four_eq_neg_2 := h D
  rw [a3, map_add, a1] at unit_shift_lemma
  omega

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
theorem valuation_gap_lemma {P : place_type_measure_minkowski_constructions k F} {f : F} {n : ℤ} (h : P.1 f < WithZero.exp n) :
    P.1 f ≤ WithZero.exp (n - 1) := by
  rcases eq_or_ne (P.1 f) 0 with z | z
  · rw [z]; exact zero_le
  rw [← WithZero.exp_log z, WithZero.exp_lt_exp] at h
  rw [← WithZero.exp_log z, WithZero.exp_le_exp]
  omega

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
theorem valuation_equals_exp_of_membership_split {D : derivation_structure_standard_etale_charts k F} {P : place_type_measure_minkowski_constructions k F} {f : F} (h : f ∈ bounded_element_submodule D) (h' : f ∉ bounded_element_submodule (D - scaled_base_point P)) :
    P.1 f = WithZero.exp (D P) := by
  by_contra c
  refine h' (mem_bounded_iff_valuation_bound.2 fun v => ?_)
  rcases eq_or_ne v P with rfl | e
  · rw [Finsupp.sub_apply, Finsupp.single_eq_same]
    exact valuation_gap_lemma (lt_of_le_of_ne (mem_bounded_iff_valuation_bound.1 h v) c)
  · rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne e, sub_zero]
    exact mem_bounded_iff_valuation_bound.1 h v

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
theorem non_membership_from_valuation_equals_exp {D : derivation_structure_standard_etale_charts k F} {P : place_type_measure_minkowski_constructions k F} {f : F} (h : P.1 f = WithZero.exp (D P)) :
    f ∉ bounded_element_submodule (D - scaled_base_point P) := fun c => by
  have := mem_bounded_iff_valuation_bound.1 c P
  rw [h, WithZero.exp_le_exp, Finsupp.sub_apply, Finsupp.single_eq_same] at this
  omega

omit [transcendental_extension_class_valuation_derivation_degree k F] in
theorem exists_element_matching_finite_valuations {A : derivation_structure_standard_etale_charts k F} {W : Submodule k F} (hW : W ≤ bounded_element_submodule A) (S : Finset (place_type_measure_minkowski_constructions k F))
    (h : ∀ P ∈ S, ¬ W ≤ bounded_element_submodule (A - scaled_base_point P)) : ∃ f ∈ W, ∀ P ∈ S, P.1 f = WithZero.exp (A P) := by
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun P : S => (bounded_element_submodule (A - scaled_base_point P.1)).comap W.subtype) fun P e => h P P.2 fun x hx =>
      e.ge (Submodule.mem_top (x := (⟨x, hx⟩ : W)))
  exact ⟨x, x.2, fun P hP => valuation_equals_exp_of_membership_split (hW x.2) (hx ⟨P, hP⟩)⟩

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
theorem valuation_component_from_exp_value {P : place_type_measure_minkowski_constructions k F} {f : F} {n : ℤ} (h : P.1 f = WithZero.exp n) : P.valuation_log_val f = -n := by
  rw [place_type_measure_minkowski_constructions.valuation_log_val, h, WithZero.log_exp]

theorem canonical_galois_element_satisfies_property : integral_covering_and_lifting k F (genus_2 k F) := by
  rw [genus_2, dif_pos exists_galois_group_element]
  exact exists_galois_group_element.choose_spec

theorem integral_covering_and_lifting.eq {g : ℕ} (h : integral_covering_and_lifting k F g) : g = genus_2 k F := by
  obtain ⟨N, hN⟩ := h
  obtain ⟨N', hN'⟩ := canonical_galois_element_satisfies_property (k := k) (F := F)
  obtain ⟨P⟩ := (places_infinite_instance (k := k) (F := F)).nonempty
  have a := hN (Finsupp.single P (max N N')) (by simp)
  have b := hN' (Finsupp.single P (max N N')) (by simp)
  omega

theorem degree_plus_one_le_val_plus_bound (D : derivation_structure_standard_etale_charts k F) : D.degree + 1 ≤ (bounded_dimension D : ℤ) + genus_2 k F := by
  obtain ⟨N, hN⟩ := canonical_galois_element_satisfies_property (k := k) (F := F)
  obtain ⟨P⟩ := (places_infinite_instance (k := k) (F := F)).nonempty
  have a := hN (D + Finsupp.single P ((N - D.degree).toNat : ℤ)) (by
    rw [map_add, Finsupp.degree_single]; omega)
  have b := degree_minus_invariant_monotone (D := D) (E := D + Finsupp.single P ((N - D.degree).toNat : ℤ))
    (le_add_of_nonneg_right (Finsupp.single_nonneg.2 (by omega)))
  omega

theorem valuation_degree_equality_preserved_under_extension {D E : derivation_structure_standard_etale_charts k F} (h : D ≤ E) (hD : (bounded_dimension D : ℤ) + genus_2 k F = D.degree + 1) :
    (bounded_dimension E : ℤ) + genus_2 k F = E.degree + 1 := by
  have := degree_minus_invariant_monotone h
  have := degree_plus_one_le_val_plus_bound E
  omega

theorem computable_binary_composition_computable_function_closure_5 {A : derivation_structure_standard_etale_charts k F} (L : Submodule k F) (hL : L ≤ bounded_element_submodule A)
    (hb : ∀ P : place_type_measure_minkowski_constructions k F, ∃ s ∈ L, P.1 s = WithZero.exp (A P)) :
    ∃ a ∈ L, ∃ b ∈ L, ∀ P : place_type_measure_minkowski_constructions k F, P.1 a = WithZero.exp (A P) ∨ P.1 b = WithZero.exp (A P) := by
  obtain ⟨P₀⟩ := (places_infinite_instance (k := k) (F := F)).nonempty
  obtain ⟨s, hs, hi⟩ := hb P₀
  have s0 : s ≠ 0 := fun c => by simpa [c] using hi.symm
  obtain ⟨b, b₁, b₂⟩ := exists_element_matching_finite_valuations hL (A + monomial_weight k s).support fun P _ c =>
    (hb P).elim fun j hj => non_membership_from_valuation_equals_exp hj.2 (c hj.1)
  refine ⟨s, hs, b, b₁, fun P => ?_⟩
  by_cases c : P ∈ (A + monomial_weight k s).support
  · exact .inr (b₂ P c)
  · rw [Finsupp.notMem_support_iff, Finsupp.add_apply, valuation_of_element] at c
    exact .inl (by rw [P.v_as_polynomial_in_V s0, show -P.valuation_log_val s = A P by omega])

theorem exists_uniform_bound_for_valuation_degree : ∃ N : ℕ, (∀ D : derivation_structure_standard_etale_charts k F, (N : ℤ) ≤ D.degree →
    (bounded_dimension D : ℤ) + genus_2 k F = D.degree + 1) ∧ ∀ A : derivation_structure_standard_etale_charts k F, (N : ℤ) ≤ A.degree →
      ∀ P : place_type_measure_minkowski_constructions k F, ∃ s ∈ bounded_element_submodule A, P.1 s = WithZero.exp (A P) := by
  obtain ⟨N, hN⟩ := canonical_galois_element_satisfies_property (k := k) (F := F)
  refine ⟨(N + 1).toNat, fun D h => hN D (by omega), fun A h P => ?_⟩
  have b := hN A (by omega)
  have b' := hN (A - scaled_base_point P) (by rw [map_sub, Finsupp.degree_single]; omega)
  rw [map_sub, Finsupp.degree_single] at b'
  obtain ⟨s, s1, s2⟩ := SetLike.not_le_iff_exists.1 fun c : bounded_element_submodule A ≤ bounded_element_submodule (A - scaled_base_point P) => by
    have a : bounded_dimension _ ≤ bounded_dimension _ := Submodule.finrank_mono c
    omega
  exact ⟨s, s1, valuation_equals_exp_of_membership_split s1 s2⟩

theorem element_is_ratio_of_integral_elements (o : place_type_measure_minkowski_constructions k F) (f : F) : ∃ (n : ℕ) (a b : F), a ∈ bounded_element_submodule (n • scaled_base_point o) ∧
    b ∈ bounded_element_submodule (n • scaled_base_point o) ∧ b ≠ 0 ∧ f = a / b := by
  obtain ⟨E, schwarz_lemma_monotonicity, hE⟩ := exists_nonneg_divisor_containing_element (k := k) f
  let n := (E.degree + genus_2 k F).toNat
  have r := degree_plus_one_le_val_plus_bound (n • scaled_base_point o - E)
  rw [map_sub, map_nsmul, Finsupp.degree_single, nsmul_eq_mul, mul_one] at r
  obtain ⟨b, hb, index_three⟩ := exists_nonzero_in_divisor_module (D := n • scaled_base_point o - E) (by omega)
  refine ⟨n, f * b, b, ?_, valuation_set_monotone_valuation_derivation_degree (sub_le_self _ schwarz_lemma_monotonicity) hb, index_three, (mul_div_cancel_right₀ f index_three).symm⟩
  simpa using valuation_set_mul_closed_valuation_derivation_degree hE hb

theorem bound_is_zero_when_field_is_generated {t : F} (ht : k⟮t⟯ = ⊤) : genus_2 k F = 0 := by
  obtain ⟨e, e1, e2⟩ := algebraically_closed_val_divisor_equiv ht
  obtain ⟨N, hN⟩ := canonical_galois_element_satisfies_property (k := k) (F := F)
  have tr : Transcendental k t := transcendental_iff_not_in_range.2 (by
    rintro ⟨a, rfl⟩
    rw [place_type_measure_minkowski_constructions.valuation_base_field_trivial] at e1
    omega)
  have t0 : t ≠ 0 := fun c => tr (c ▸ isAlgebraic_zero)
  have hH : t ∈ bounded_element_submodule (scaled_base_point (e none)) := (mem_divisor_module_iff t0).2 (by
    have := e2 0
    rw [map_zero, sub_zero] at this
    rw [this, sub_add_cancel]
    exact Finsupp.single_nonneg.2 zero_le_one)
  have m : ∀ i : Fin (N.toNat + 1), t ^ i.1 ∈ bounded_element_submodule (N.toNat • scaled_base_point (e none)) := fun i =>
    valuation_set_monotone_valuation_derivation_degree (nsmul_le_nsmul_left (Finsupp.single_nonneg.2 zero_le_one) (Nat.le_of_lt_succ i.2))
      (power_in_scaled_divisor_module hH _)
  have l := (LinearIndependent.of_comp (v := fun i => (⟨_, m i⟩ : bounded_element_submodule _)) (bounded_element_submodule _).subtype
    ((transcendental_powers_linearly_independent tr).comp _ Fin.val_injective)).fintype_card_le_finrank
  have d : (N.toNat • scaled_base_point (e none)).degree = N.toNat := by simp
  have := hN (N.toNat • scaled_base_point (e none)) (by omega)
  rw [Fintype.card_fin] at l
  rw [bounded_dimension] at this
  omega

end valuation_derivation_degree.V

end
