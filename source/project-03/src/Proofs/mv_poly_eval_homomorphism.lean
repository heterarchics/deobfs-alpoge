module
public import Proofs.sparse_poly_ops

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial sparse_poly_ops

namespace mv_poly_eval_ring_hom_properties

variable (epsilon_lift_satisfies_predicate : mv_poly_eval_ring_hom_properties)
include epsilon_lift_satisfies_predicate

private lemma eval_additivity (n : ℕ) (p q : sparse_poly_ops) :
    (add p q).mv_to_poly_equiv n = p.mv_to_poly_equiv n + q.mv_to_poly_equiv n := epsilon_lift_satisfies_predicate.1 n p q

private lemma eval_subtraction (n : ℕ) (p q : sparse_poly_ops) :
    (sub_2 p q).mv_to_poly_equiv n = p.mv_to_poly_equiv n - q.mv_to_poly_equiv n := epsilon_lift_satisfies_predicate.2.1 n p q

private lemma eval_multiplicativity (n : ℕ) (p q : sparse_poly_ops) :
    (mul p q).mv_to_poly_equiv n = p.mv_to_poly_equiv n * q.mv_to_poly_equiv n := epsilon_lift_satisfies_predicate.2.2.1 n p q

private lemma eval_power (n : ℕ) (p : sparse_poly_ops) (k : ℕ) :
    (pow p k).mv_to_poly_equiv n = p.mv_to_poly_equiv n ^ k := epsilon_lift_satisfies_predicate.2.2.2.1 n p k

private lemma eval_variable (n i : ℕ) (hi : i < n) : (block_to_move i).mv_to_poly_equiv n = X ⟨i, hi⟩ :=
  epsilon_lift_satisfies_predicate.2.2.2.2.2.1 n i hi

private lemma eval_pderiv (n i : ℕ) (hi : i < n) (p : sparse_poly_ops) :
    (sparse_poly_ops.sparse_poly_formal_derivative i p).mv_to_poly_equiv n = MvPolynomial.pderiv ⟨i, hi⟩ (p.mv_to_poly_equiv n) :=
  epsilon_lift_satisfies_predicate.2.2.2.2.2.2.1 n i hi p

private lemma eval_lambda_construction (n : ℕ) (lam : List ℤ) (p : sparse_poly_ops) (h : lam.length = n) :
    (expand_truncated n lam p).mv_to_poly_equiv n =
      aeval (Fin.lastCases (∑ l : Fin n, C (lam.getD l 0) * X l) X) (p.mv_to_poly_equiv (n + 1)) :=
  epsilon_lift_satisfies_predicate.2.2.2.2.2.2.2.1 n lam p h

private lemma eval_trunc (n : ℕ) (p : sparse_poly_ops) :
    (trunc n p).mv_to_poly_equiv (n + 1) = rename Fin.castSucc (p.mv_to_poly_equiv n) := epsilon_lift_satisfies_predicate.2.2.2.2.2.2.2.2.1 n p

private lemma eval_list_sum (n : ℕ) (l : List (sparse_poly_ops × sparse_poly_ops)) :
    (sparse_poly_sum_products l).mv_to_poly_equiv n = (l.map fun x => x.1.mv_to_poly_equiv n * x.2.mv_to_poly_equiv n).sum :=
  epsilon_lift_satisfies_predicate.2.2.2.2.2.2.2.2.2.1 n l

private lemma poly_eq_iff_eval_eq (n : ℕ) (p q : sparse_poly_ops) : equal_on_prefix n p q = true ↔ p.mv_to_poly_equiv n = q.mv_to_poly_equiv n :=
  epsilon_lift_satisfies_predicate.2.2.2.2.2.2.2.2.2.2.1 n p q

private lemma eval_vars_included (n : ℕ) (ok : ℕ → Bool) (p : sparse_poly_ops) (h : supported_on n ok p = true)
    (v : Fin n) (boolean_component_weight : v ∈ (p.mv_to_poly_equiv n).vars) : ok v = true :=
  epsilon_lift_satisfies_predicate.2.2.2.2.2.2.2.2.2.2.2.1 n ok p h v boolean_component_weight

private lemma eval_common_root {K : Type} [CommRing K] {n : ℕ} (x : Fin n → K)
    (l : List (sparse_poly_ops × sparse_poly_ops)) (h : ∀ p ∈ l, aeval x (p.2.mv_to_poly_equiv n) = 0) :
    aeval x ((sparse_poly_sum_products l).mv_to_poly_equiv n) = 0 := by
  rw [epsilon_lift_satisfies_predicate.eval_list_sum, map_list_sum, List.map_map]
  refine List.sum_eq_zero fun y hy => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
  simp [h p hp]

private lemma aeval_shifted_poly_identity_mv_poly_eval_ring_hom_properties {K : Type} [CommRing K] {n : ℕ} {lam : List ℤ}
    (is_homogeneous_3 : lam.length = n) (x : Fin n → K) (p : sparse_poly_ops) :
    aeval x ((expand_truncated n lam p).mv_to_poly_equiv n) =
      aeval (Fin.lastCases (∑ l : Fin n, (lam.getD l 0 : K) * x l) x) (p.mv_to_poly_equiv (n + 1)) := by
  rw [epsilon_lift_satisfies_predicate.eval_lambda_construction n lam p is_homogeneous_3, ← AlgHom.comp_apply, comp_aeval]
  have hf : (fun i => aeval x (Fin.lastCases (∑ l : Fin n, C (lam.getD l 0) * X l) X i)) =
      Fin.lastCases (∑ l : Fin n, (lam.getD l 0 : K) * x l) x := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [map_sum]
    · simp
  rw [hf]

end mv_poly_eval_ring_hom_properties

namespace system_state

private structure system_validity_conditions (n : ℕ) (s : system_state) (ρ opaque_composition_as_main_hypothesis : List sparse_poly_ops) : Prop where
  quad_var_length : s.linear_form_to_mv_polynomial.length = n
  h_others_nodup : s.others.Nodup
  others_lt_n : ∀ x ∈ s.others, x < n
  degree_pos : 0 < s.degree
  length_eq_x : s.simple_implication_b_2.length = s.others.length
  leading_supported : supported_on (n + 1) (s.is_extra_variable n) s.leading = true
  remainder_supported : supported_on (n + 1) (fun i => s.is_extra_variable n i || i == n) s.remainder = true
  remainder_lt : ∀ t ∈ s.remainder, t.1.getD n 0 < s.degree
  denom_supported : supported_on (n + 1) (s.is_extra_variable n) s.denominator = true
  h_system_validity :
    ∀ h ∈ s.simple_implication_b_2, supported_on (n + 1) (fun i => s.is_extra_variable n i || i == n) h = true
  discriminant_supported : supported_on (n + 1) (s.is_extra_variable n) s.discriminant = true
  bezout_identity_for_norm_derivative : equal_on_prefix (n + 1) (add (mul s.bezout_identity_for_norm_derivative.1 (s.evaluate_polynomial n))
    (mul s.bezout_identity_for_norm_derivative.2 (sparse_poly_ops.sparse_poly_formal_derivative n (s.evaluate_polynomial n)))) s.discriminant = true
  h_prefix_eq : equal_on_prefix (n + 1) (mul s.leading s.intermediate_field_of_rat_func.1) s.delta = true
  bottom_block_cocycle_product : equal_on_prefix (n + 1) (mul s.denominator s.intermediate_field_of_rat_func.2.1) s.delta = true
  equal_on_prefix_2 : equal_on_prefix (n + 1) (mul s.discriminant s.intermediate_field_of_rat_func.2.2.1) s.delta = true
  det_product_y_relation : equal_on_prefix (n + 1) (mul (mul (sparse_poly_ops.sparse_poly_formal_derivative n (s.evaluate_polynomial n))
    (pow s.denominator s.others.length)) s.intermediate_field_of_rat_func.2.2.2) s.delta = true
  membership_length_eq : s.membership.length = ρ.length
  membership : ∀ x ∈ (ρ.map (trunc n)).zip s.membership, x.2.length = (s.equations n).length ∧
    equal_on_prefix (n + 1) (mul s.delta x.1) (sparse_poly_sum_products (x.2.zip (s.equations n))) = true
  cover_eq_eqns_len : s.cover.length = (s.equations n).length
  cover : ∀ x ∈ (s.equations n).zip s.cover, x.2.1.length = ρ.length ∧
    x.2.2.length = opaque_composition_as_main_hypothesis.length ∧
    equal_on_prefix n (mul (pow (expand_truncated n s.linear_form_to_mv_polynomial s.delta) s.n_state)
      (pow (expand_truncated n s.linear_form_to_mv_polynomial x.1) s.n_state))
      (add (sparse_poly_sum_products (x.2.1.zip ρ)) (sparse_poly_sum_products (x.2.2.zip opaque_composition_as_main_hypothesis))) = true

private lemma check_implies_valid {n : ℕ} {s : system_state} {ρ opaque_composition_as_main_hypothesis : List sparse_poly_ops}
    (h : s.check n ρ opaque_composition_as_main_hypothesis = true) : s.system_validity_conditions n ρ opaque_composition_as_main_hypothesis := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, reduction_coordinate_height_dichotomy⟩, h7⟩, z_sub_x_ne_zero⟩, h_sub_ne_zero⟩, eval_sum_result⟩, hd_one_one⟩, h12⟩,
    h13⟩, one_minus_s_sq⟩, h_pow_le_2⟩, pow_k_eq_16⟩, apply_bound_lemma⟩, one_le_pow_eighteen⟩, u_pow_pos⟩, h_pow_le_pow_9⟩ := h
  exact ⟨h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7, z_sub_x_ne_zero, h_sub_ne_zero, eval_sum_result, hd_one_one, h12, h13, one_minus_s_sq, h_pow_le_2, pow_k_eq_16, apply_bound_lemma, one_le_pow_eighteen, u_pow_pos,
    fun x hx => ⟨(h_pow_le_pow_9 x hx).1.1, (h_pow_le_pow_9 x hx).1.2, (h_pow_le_pow_9 x hx).2⟩⟩

variable (n : ℕ) (s : system_state)

private lemma excluded_indices_characterization (i : ℕ) : s.is_extra_variable n i = false ↔ i = n ∨ i ∈ s.others := by
  by_cases h : i = n <;> simp [is_extra_variable, h]

private def excluded_finset : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun i => s.is_extra_variable n i = false

private lemma excluded_finset_membership (i : Fin (n + 1)) :
    i ∈ s.excluded_finset n ↔ (i : ℕ) = n ∨ (i : ℕ) ∈ s.others := by
  simp [excluded_finset, excluded_indices_characterization]

private lemma last_index_excluded : Fin.last n ∈ s.excluded_finset n :=
  (excluded_finset_membership n s _).2 (Or.inl (Fin.val_last n))

private def linear_form_at_index (i : ℕ) : sparse_poly_ops :=
  if i = n then s.evaluate_polynomial n
  else sub_2 (mul s.denominator (block_to_move i)) (s.simple_implication_b_2.getD (s.others.idxOf i) [])

variable {n s} {ρ opaque_composition_as_main_hypothesis : List sparse_poly_ops}

private lemma others_getD_mem (hc : s.system_validity_conditions n ρ opaque_composition_as_main_hypothesis) {i : ℕ} (hi : i ∈ s.others) :
    s.simple_implication_b_2.getD (s.others.idxOf i) [] ∈ s.simple_implication_b_2 := by
  have hk : s.others.idxOf i < s.simple_implication_b_2.length := by
    rw [hc.length_eq_x]; exact List.idxOf_lt_length_of_mem hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  exact List.getElem_mem hk

variable (epsilon_lift_satisfies_predicate : mv_poly_eval_ring_hom_properties)
include epsilon_lift_satisfies_predicate

private lemma vars_avoid_excluded {p : sparse_poly_ops} (h : supported_on (n + 1) (s.is_extra_variable n) p = true) :
    ∀ v ∈ (p.mv_to_poly_equiv (n + 1)).vars, v ∉ s.excluded_finset n := by
  intro v boolean_component_weight hmem
  have := epsilon_lift_satisfies_predicate.eval_vars_included (n + 1) _ p h v boolean_component_weight
  simp only [excluded_finset, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  rw [hmem] at this
  exact Bool.false_ne_true this

private lemma vars_avoid_excluded_or_last {p : sparse_poly_ops}
    (h : supported_on (n + 1) (fun i => s.is_extra_variable n i || i == n) p = true) :
    ∀ v ∈ (p.mv_to_poly_equiv (n + 1)).vars, v ∉ s.excluded_finset n ∨ v = Fin.last n := by
  intro v boolean_component_weight
  have := epsilon_lift_satisfies_predicate.eval_vars_included (n + 1) _ p h v boolean_component_weight
  simp only [Bool.or_eq_true, beq_iff_eq] at this
  rcases this with h' | h'
  · left
    intro hmem
    simp only [excluded_finset, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    rw [hmem] at h'
    exact Bool.false_ne_true h'
  · exact Or.inr (Fin.ext h')

private lemma main_poly_decomposition :
    (s.evaluate_polynomial n).mv_to_poly_equiv (n + 1) =
      s.leading.mv_to_poly_equiv (n + 1) * X (Fin.last n) ^ s.degree + s.remainder.mv_to_poly_equiv (n + 1) := by
  rw [evaluate_polynomial, epsilon_lift_satisfies_predicate.eval_additivity, epsilon_lift_satisfies_predicate.eval_multiplicativity, epsilon_lift_satisfies_predicate.eval_power,
    epsilon_lift_satisfies_predicate.eval_variable (n + 1) n (Nat.lt_succ_self n)]
  rfl

private lemma remainder_vars_covered (hc : s.system_validity_conditions n ρ opaque_composition_as_main_hypothesis) :
    ∀ v ∈ ((s.evaluate_polynomial n).mv_to_poly_equiv (n + 1)).vars,
      v ∉ s.excluded_finset n ∨ v = Fin.last n := by
  intro v boolean_component_weight
  rw [main_poly_decomposition epsilon_lift_satisfies_predicate] at boolean_component_weight
  rcases Finset.mem_union.1 (vars_add_subset _ _ boolean_component_weight) with h | h
  · rcases Finset.mem_union.1 (vars_mul _ _ h) with h | h
    · exact Or.inl (vars_avoid_excluded epsilon_lift_satisfies_predicate hc.leading_supported v h)
    · right
      have := vars_pow _ _ h
      rw [vars_X] at this
      exact Finset.mem_singleton.1 this
  · exact vars_avoid_excluded_or_last epsilon_lift_satisfies_predicate hc.remainder_supported v h

omit epsilon_lift_satisfies_predicate in
private lemma linear_form_last_is_main :
    (s.linear_form_at_index n (Fin.last n : ℕ)).mv_to_poly_equiv (n + 1) =
      (s.evaluate_polynomial n).mv_to_poly_equiv (n + 1) := by
  rw [linear_form_at_index]
  simp only [Fin.val_last, ↓reduceIte]

private lemma linear_form_nonlast_expansion (i : Fin (n + 1)) (hi : (i : ℕ) ≠ n) :
    (s.linear_form_at_index n i).mv_to_poly_equiv (n + 1) = s.denominator.mv_to_poly_equiv (n + 1) * X i -
      (s.simple_implication_b_2.getD (s.others.idxOf (i : ℕ)) []).mv_to_poly_equiv (n + 1) := by
  rw [linear_form_at_index]
  simp only [hi, ↓reduceIte]
  rw [epsilon_lift_satisfies_predicate.eval_subtraction, epsilon_lift_satisfies_predicate.eval_multiplicativity, epsilon_lift_satisfies_predicate.eval_variable (n + 1) i i.isLt, Fin.eta]

private lemma linear_form_vars_restricted (hc : s.system_validity_conditions n ρ opaque_composition_as_main_hypothesis) (i : Fin (n + 1))
    (hi : i ∈ s.excluded_finset n) :
    ∀ v ∈ ((s.linear_form_at_index n i).mv_to_poly_equiv (n + 1)).vars,
      v ∉ s.excluded_finset n ∨ v = Fin.last n ∨ v = i := by
  intro v boolean_component_weight
  by_cases opaque_X_property_from_group_data : (i : ℕ) = n
  · rw [linear_form_at_index] at boolean_component_weight
    simp only [opaque_X_property_from_group_data, ↓reduceIte] at boolean_component_weight
    rcases remainder_vars_covered epsilon_lift_satisfies_predicate hc v boolean_component_weight with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · have hmem : (i : ℕ) ∈ s.others := ((excluded_finset_membership n s i).1 hi).resolve_left opaque_X_property_from_group_data
    rw [linear_form_nonlast_expansion epsilon_lift_satisfies_predicate i opaque_X_property_from_group_data] at boolean_component_weight
    rcases Finset.mem_union.1 ((vars_sub_subset ..) boolean_component_weight) with h | h
    · rcases Finset.mem_union.1 (vars_mul _ _ h) with h | h
      · exact Or.inl (vars_avoid_excluded epsilon_lift_satisfies_predicate hc.denom_supported v h)
      · rw [vars_X] at h
        exact Or.inr (Or.inr (Finset.mem_singleton.1 h))
    · rcases vars_avoid_excluded_or_last epsilon_lift_satisfies_predicate
        (hc.h_system_validity _ (others_getD_mem hc hmem)) v h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)

private lemma pderiv_eq_denominator (hc : s.system_validity_conditions n ρ opaque_composition_as_main_hypothesis) (i : Fin (n + 1))
    (hi : i ∈ s.excluded_finset n) (opaque_X_property_from_group_data : (i : ℕ) ≠ n) :
    pderiv i ((s.linear_form_at_index n i).mv_to_poly_equiv (n + 1)) = s.denominator.mv_to_poly_equiv (n + 1) := by
  have hmem : (i : ℕ) ∈ s.others := ((excluded_finset_membership n s i).1 hi).resolve_left opaque_X_property_from_group_data
  have kernel_nonzero : i ≠ Fin.last n := fun h => opaque_X_property_from_group_data (by rw [h, Fin.val_last])
  rw [linear_form_nonlast_expansion epsilon_lift_satisfies_predicate i opaque_X_property_from_group_data, map_sub, Derivation.leibniz, pderiv_X,
    pderiv_eq_zero_of_notMem_vars (fun h => vars_avoid_excluded epsilon_lift_satisfies_predicate hc.denom_supported
      i h hi),
    pderiv_eq_zero_of_notMem_vars (fun h => (vars_avoid_excluded_or_last epsilon_lift_satisfies_predicate
      (hc.h_system_validity _ (others_getD_mem hc hmem)) i h).elim (· hi) kernel_nonzero)]
  simp

omit epsilon_lift_satisfies_predicate in
private lemma dependent_set_card_bound :
    (s.excluded_finset n).card ≤ s.others.length + 1 := by
  calc (s.excluded_finset n).card ≤ (n :: s.others).toFinset.card := by
        refine Finset.card_le_card_of_injOn (fun i => (i : ℕ)) (fun i hi => ?_)
          (Fin.val_injective.injOn)
        rcases (excluded_finset_membership n s i).1 hi with h | h <;> simp [h]
    _ ≤ (n :: s.others).length := List.toFinset_card_le _
    _ = s.others.length + 1 := rfl

private lemma pderiv_matrix_det_divides_delta (hc : s.system_validity_conditions n ρ opaque_composition_as_main_hypothesis) :
    (Matrix.of fun i j : s.excluded_finset n =>
      pderiv (j : Fin (n + 1)) ((s.linear_form_at_index n (i : Fin (n + 1))).mv_to_poly_equiv (n + 1))).det ∣
      s.delta.mv_to_poly_equiv (n + 1) := by
  rw [Matrix.det_of_isUpperTriangular]
  · let a : s.excluded_finset n := ⟨Fin.last n, last_index_excluded n s⟩
    rw [Fintype.prod_eq_mul_prod_compl a]
    have hdiag : ∀ i ∈ ({a}ᶜ : Finset (s.excluded_finset n)),
        Matrix.of (fun i j : s.excluded_finset n =>
          pderiv (j : Fin (n + 1)) ((s.linear_form_at_index n (i : Fin (n + 1))).mv_to_poly_equiv (n + 1))) i i =
          s.denominator.mv_to_poly_equiv (n + 1) := by
      intro i hi
      have hia : i ≠ a := by simpa using hi
      have opaque_X_property_from_group_data : ((i : Fin (n + 1)) : ℕ) ≠ n := fun h => hia (Subtype.ext (Fin.ext h))
      exact pderiv_eq_denominator epsilon_lift_satisfies_predicate hc i i.2 opaque_X_property_from_group_data
    rw [Finset.prod_congr rfl hdiag, Finset.prod_const, Finset.card_compl, Finset.card_singleton,
      Fintype.card_coe]
    have exists_orthogonal_nilpotent_element := (epsilon_lift_satisfies_predicate.poly_eq_iff_eval_eq _ _ _).1 hc.det_product_y_relation
    rw [epsilon_lift_satisfies_predicate.eval_multiplicativity, epsilon_lift_satisfies_predicate.eval_multiplicativity, epsilon_lift_satisfies_predicate.eval_power,
      epsilon_lift_satisfies_predicate.eval_pderiv (n + 1) n (Nat.lt_succ_self n)] at exists_orthogonal_nilpotent_element
    have hG : Matrix.of (fun i j : s.excluded_finset n =>
        pderiv (j : Fin (n + 1)) ((s.linear_form_at_index n (i : Fin (n + 1))).mv_to_poly_equiv (n + 1))) a a =
        pderiv (Fin.last n) ((s.evaluate_polynomial n).mv_to_poly_equiv (n + 1)) := by
      simp only [Matrix.of_apply, a]
      rw [linear_form_last_is_main]
    rw [hG]
    refine dvd_trans (mul_dvd_mul_left _ (pow_dvd_pow _ ?_)) (Dvd.intro _ exists_orthogonal_nilpotent_element)
    have := dependent_set_card_bound (n := n) (s := s)
    omega
  · intro i j hji
    simp only [Matrix.of_apply]
    apply pderiv_eq_zero_of_notMem_vars
    intro hj
    have j_lt_i : (j : Fin (n + 1)) < i := hji
    rcases linear_form_vars_restricted epsilon_lift_satisfies_predicate hc i i.2 j hj with h | h | h
    · exact h j.2
    · exact absurd (h ▸ j_lt_i.trans_le (Fin.le_last _)) (lt_irrefl _)
    · exact absurd (h ▸ j_lt_i) (lt_irrefl _)

private def mk_linear_system (hc : s.system_validity_conditions n ρ opaque_composition_as_main_hypothesis) : implicit_function_data_gaussian_theta_transformations (Fin (n + 1)) where
  dependent := s.excluded_finset n
  eqn i := (s.linear_form_at_index n (i : Fin (n + 1))).mv_to_poly_equiv (n + 1)
  Δ := s.delta.mv_to_poly_equiv (n + 1)
  det_divides_delta := pderiv_matrix_det_divides_delta epsilon_lift_satisfies_predicate hc

private lemma factor_divides_delta {p q : sparse_poly_ops} (h : equal_on_prefix (n + 1) (mul p q) s.delta = true) :
    p.mv_to_poly_equiv (n + 1) ∣ s.delta.mv_to_poly_equiv (n + 1) := by
  rw [epsilon_lift_satisfies_predicate.poly_eq_iff_eval_eq, epsilon_lift_satisfies_predicate.eval_multiplicativity] at h
  exact Dvd.intro _ h

private lemma linear_system_delta_eq (hc : s.system_validity_conditions n ρ opaque_composition_as_main_hypothesis) :
    (mk_linear_system epsilon_lift_satisfies_predicate hc).Δ = s.delta.mv_to_poly_equiv (n + 1) := rfl

private lemma linear_system_eqn_eq (hc : s.system_validity_conditions n ρ opaque_composition_as_main_hypothesis)
    (i : (mk_linear_system epsilon_lift_satisfies_predicate hc).dependent) :
    (mk_linear_system epsilon_lift_satisfies_predicate hc).eqn i = (s.linear_form_at_index n (i : Fin (n + 1))).mv_to_poly_equiv (n + 1) := rfl

private def mk_polynomial_division_data (hc : s.system_validity_conditions n ρ opaque_composition_as_main_hypothesis) :
    (mk_linear_system epsilon_lift_satisfies_predicate hc).elimination_data_elimination_data_jacobi_presentation where
  sub_fin_succ := Fin.last n
  sequence_membership := last_index_excluded n s
  degree := s.degree
  degree_pos := hc.degree_pos
  leading := s.leading.mv_to_poly_equiv (n + 1)
  remainder := s.remainder.mv_to_poly_equiv (n + 1)
  eqn_decomp := by
    change (s.linear_form_at_index n (Fin.last n : ℕ)).mv_to_poly_equiv (n + 1) = _
    rw [linear_form_last_is_main, main_poly_decomposition epsilon_lift_satisfies_predicate]
  remainder_degree_lt := epsilon_lift_satisfies_predicate.2.2.2.2.2.2.2.2.2.2.2.2.2 (n + 1) (Fin.last n) s.degree s.remainder
    hc.degree_pos
    (by simpa using hc.remainder_lt)
  var_not_dependent := by
    change ∀ v ∈ ((s.linear_form_at_index n (Fin.last n : ℕ)).mv_to_poly_equiv (n + 1)).vars, _
    rw [linear_form_last_is_main]
    exact remainder_vars_covered epsilon_lift_satisfies_predicate hc
  h_vars_indep := vars_avoid_excluded epsilon_lift_satisfies_predicate hc.leading_supported
  denominator := s.denominator.mv_to_poly_equiv (n + 1)
  non_dependent_vars := vars_avoid_excluded epsilon_lift_satisfies_predicate hc.denom_supported
  cramer_vector x := (s.simple_implication_b_2.getD (s.others.idxOf (x : ℕ)) []).mv_to_poly_equiv (n + 1)
  cramer_vars_bound x hx kernel_nonzero := vars_avoid_excluded_or_last epsilon_lift_satisfies_predicate (hc.h_system_validity _
    (others_getD_mem hc (((excluded_finset_membership n s x).1 hx).resolve_left
      fun h => kernel_nonzero (Fin.ext (by rw [h, Fin.val_last])))))
  h_elimination x hx := linear_form_nonlast_expansion epsilon_lift_satisfies_predicate x.1
    fun h => hx (Fin.ext (by rw [h, Fin.val_last]))
  discriminant := s.discriminant.mv_to_poly_equiv (n + 1)
  vars_not_dependent := vars_avoid_excluded epsilon_lift_satisfies_predicate hc.discriminant_supported
  bezout_coeff_a_bezout_coefficients_and_padic_valuation := s.bezout_identity_for_norm_derivative.1.mv_to_poly_equiv (n + 1)
  bezout_coeff_b_bezout_coefficients_and_padic_valuation := s.bezout_identity_for_norm_derivative.2.mv_to_poly_equiv (n + 1)
  bezout_identity_for_norm_derivative := by
    have h := (epsilon_lift_satisfies_predicate.poly_eq_iff_eval_eq _ _ _).1 hc.bezout_identity_for_norm_derivative
    rw [epsilon_lift_satisfies_predicate.eval_additivity, epsilon_lift_satisfies_predicate.eval_multiplicativity, epsilon_lift_satisfies_predicate.eval_multiplicativity,
      epsilon_lift_satisfies_predicate.eval_pderiv (n + 1) n (Nat.lt_succ_self n)] at h
    change _ * (s.linear_form_at_index n (Fin.last n : ℕ)).mv_to_poly_equiv (n + 1) +
      _ * pderiv (Fin.last n) ((s.linear_form_at_index n (Fin.last n : ℕ)).mv_to_poly_equiv (n + 1)) = _
    rw [linear_form_last_is_main]
    exact h
  leading_dvd_discriminant := factor_divides_delta epsilon_lift_satisfies_predicate hc.h_prefix_eq
  denominator_divides_discriminant := factor_divides_delta epsilon_lift_satisfies_predicate hc.bottom_block_cocycle_product
  disc_dvd_delta := factor_divides_delta epsilon_lift_satisfies_predicate hc.equal_on_prefix_2

omit epsilon_lift_satisfies_predicate in
private lemma equation_indexed_by_dependent_set (hc : s.system_validity_conditions n ρ opaque_composition_as_main_hypothesis) (i : Fin (n + 1))
    (hi : i ∈ s.excluded_finset n) : s.linear_form_at_index n i ∈ s.equations n := by
  by_cases opaque_X_property_from_group_data : (i : ℕ) = n
  · rw [linear_form_at_index]
    simp only [opaque_X_property_from_group_data, ↓reduceIte]
    exact List.mem_cons.2 (Or.inl rfl)
  · have hmem : (i : ℕ) ∈ s.others := ((excluded_finset_membership n s i).1 hi).resolve_left opaque_X_property_from_group_data
    have hk : s.others.idxOf (i : ℕ) < s.others.length := List.idxOf_lt_length_of_mem hmem
    have hk' : s.others.idxOf (i : ℕ) < s.simple_implication_b_2.length := hc.length_eq_x ▸ hk
    have hz : s.others.idxOf (i : ℕ) < (s.others.zip s.simple_implication_b_2).length := by
      rw [List.length_zip]; omega
    rw [linear_form_at_index]
    simp only [opaque_X_property_from_group_data, ↓reduceIte]
    refine List.mem_cons.2 (Or.inr (List.mem_map.2 ⟨_, List.getElem_mem hz, ?_⟩))
    rw [List.getElem_zip]
    simp only [List.getElem_idxOf hk]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]

omit epsilon_lift_satisfies_predicate in
private lemma equation_from_dependent_index (hc : s.system_validity_conditions n ρ opaque_composition_as_main_hypothesis) {e : sparse_poly_ops}
    (he : e ∈ s.equations n) : ∃ i ∈ s.excluded_finset n, s.linear_form_at_index n i = e := by
  rcases List.mem_cons.1 he with rfl | he
  · refine ⟨Fin.last n, last_index_excluded n s, ?_⟩
    rw [linear_form_at_index]
    simp only [Fin.val_last, ↓reduceIte]
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hp
    have from_membership : k < s.others.length := by rw [List.length_zip] at hk; omega
    have transfer_prop_a : k < s.simple_implication_b_2.length := by rw [List.length_zip] at hk; omega
    have hlt : s.others[k] < n := hc.others_lt_n _ (List.getElem_mem from_membership)
    refine ⟨⟨s.others[k], by omega⟩,
      (excluded_finset_membership n s _).2 (Or.inr (List.getElem_mem from_membership)), ?_⟩
    rw [linear_form_at_index]
    simp only [Nat.ne_of_lt hlt, ↓reduceIte, List.getElem_zip,
      hc.h_others_nodup.idxOf_getElem k from_membership]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem transfer_prop_a, Option.getD_some]

private lemma delta_times_renamed_in_ideal_span (hc : s.system_validity_conditions n ρ opaque_composition_as_main_hypothesis) (j : Fin ρ.length) :
    (mk_linear_system epsilon_lift_satisfies_predicate hc).Δ * rename Fin.castSucc ((ρ.get j).mv_to_poly_equiv n) ∈
      Ideal.span (Set.range (mk_linear_system epsilon_lift_satisfies_predicate hc).eqn) := by
  have hj : (j : ℕ) < ((ρ.map (trunc n)).zip s.membership).length := by
    simp [hc.membership_length_eq]
  obtain ⟨-, h⟩ := hc.membership _ (List.getElem_mem hj)
  rw [epsilon_lift_satisfies_predicate.poly_eq_iff_eval_eq] at h
  simp only [List.getElem_zip, List.getElem_map, epsilon_lift_satisfies_predicate.eval_multiplicativity, epsilon_lift_satisfies_predicate.eval_trunc,
    epsilon_lift_satisfies_predicate.eval_list_sum] at h
  change s.delta.mv_to_poly_equiv (n + 1) * _ ∈ _
  rw [List.get_eq_getElem, h]
  refine list_sum_mem fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  obtain ⟨i, hi, h_level_bound_3⟩ := equation_from_dependent_index hc (List.of_mem_zip (a := x.1) (b := x.2) hx).2
  refine Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨⟨i, hi⟩, ?_⟩)
  change (s.linear_form_at_index n i).mv_to_poly_equiv (n + 1) = _
  rw [h_level_bound_3]

private lemma linear_system_bound_property (hc : s.system_validity_conditions n ρ opaque_composition_as_main_hypothesis) {b : ℕ} (hb : s.size n ≤ b) :
    (mk_linear_system epsilon_lift_satisfies_predicate hc).bounded_size_condition b := by
  have hp : ∀ p ∈ s.delta :: s.equations n,
      (p.mv_to_poly_equiv (n + 1)).totalDegree ≤ b ∧ ∀ a, |(p.mv_to_poly_equiv (n + 1)).coeff a| ≤ b := by
    intro p hp
    have h1 := List.le_sum_of_mem (List.mem_map_of_mem (f := sparse_poly_ops.size (n + 1)) hp)
    have h2 : ((s.delta :: s.equations n).map (sparse_poly_ops.size (n + 1))).sum ≤ b := by
      unfold system_state.size at hb; omega
    obtain ⟨hd, h_deg⟩ := epsilon_lift_satisfies_predicate.2.2.2.2.2.2.2.2.2.2.2.2.1 (n + 1) p
    refine ⟨by omega, fun a => (h_deg a).trans ?_⟩
    exact_mod_cast h1.trans h2
  refine ⟨?_, fun i => hp _ (List.mem_cons_of_mem _ (equation_indexed_by_dependent_set hc i i.2)),
    hp _ (List.mem_cons.2 (Or.inl rfl))⟩
  rw [Fintype.card_fin]
  unfold system_state.size at hb
  omega

omit epsilon_lift_satisfies_predicate in
private lemma coefficient_abs_bound_poly_system_certificate {b : ℕ} (hb : s.size n ≤ b) (l : ℕ) :
    |s.linear_form_to_mv_polynomial.getD l 0| ≤ b := by
  have h : (s.linear_form_to_mv_polynomial.getD l 0).natAbs ≤ (s.linear_form_to_mv_polynomial.map Int.natAbs).sum := by
    by_cases hl : l < s.linear_form_to_mv_polynomial.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
      exact List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem hl))
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      simp
  unfold system_state.size at hb
  rw [Int.abs_eq_natAbs]
  exact_mod_cast (show (s.linear_form_to_mv_polynomial.getD l 0).natAbs ≤ b by omega)

end system_state

theorem main_result_via_main_implication : main_implication_gaussian_theta_transformations_2 := by
  classical
  intro epsilon_lift_satisfies_predicate n ρ c config_valid_gaussian
  simp only [config_valid_gaussian_theta_transformations, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range] at config_valid_gaussian
  obtain ⟨⟨⟨⟨hN, -⟩, -⟩, fiber_product_construction⟩, cubic_diophantine_bound_for_helper_fn⟩ := config_valid_gaussian
  have hc : ∀ t : Fin c.1.length,
      (c.1.get t).system_validity_conditions n ρ ((c.1.map (system_state.delta_expansion n)).take t) := by
    intro t
    have h := cubic_diophantine_bound_for_helper_fn t t.isLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem t.isLt, Option.getD_some] at h
    exact system_state.check_implies_valid h
  have hsize : ∀ t : Fin c.1.length, (c.1.get t).size n ≤ config_bound n c := by
    intro t
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := system_state.size n) (List.get_mem c.1 t))
    unfold config_bound
    omega
  refine ⟨fun t => system_state.mk_linear_system epsilon_lift_satisfies_predicate (hc t),
    fun t l => (c.1.get t).linear_form_to_mv_polynomial.getD l 0, fun t => ⟨⟨system_state.mk_polynomial_division_data epsilon_lift_satisfies_predicate (hc t)⟩,
      system_state.linear_system_bound_property epsilon_lift_satisfies_predicate (hc t) (hsize t),
      fun l => system_state.coefficient_abs_bound_poly_system_certificate (hsize t) l⟩,
    fun t j => system_state.delta_times_renamed_in_ideal_span epsilon_lift_satisfies_predicate (hc t) j, ?_⟩
  intro K _ _ x hx
  have hρ : ∀ r ∈ ρ, aeval x (r.mv_to_poly_equiv n) = 0 := by
    intro r hr
    obtain ⟨j, rfl⟩ := List.get_of_mem hr
    exact hx j
  have hex : ∃ t, ∃ ht : t < c.1.length,
      aeval x ((c.1[t].delta_expansion n).mv_to_poly_equiv n) ≠ 0 := by
    by_contra hno
    push Not at hno
    have h := congrArg (aeval x) ((epsilon_lift_satisfies_predicate.poly_eq_iff_eval_eq _ _ _).1 fiber_product_construction)
    rw [epsilon_lift_satisfies_predicate.eval_additivity, map_add,
      epsilon_lift_satisfies_predicate.eval_common_root x _ (fun p hp => hρ _ (List.of_mem_zip (a := p.1) hp).2),
      epsilon_lift_satisfies_predicate.eval_common_root x _ ?_, epsilon_lift_satisfies_predicate.2.2.2.2.1, aeval_C, add_zero] at h
    · have h' := h.symm
      rw [eq_intCast, Int.cast_eq_zero] at h'
      exact hN h'
    · intro p hp
      obtain ⟨k, hk, hkp⟩ := List.mem_iff_getElem.1 (List.of_mem_zip (a := p.1) hp).2
      rw [← hkp, List.getElem_map]
      exact hno k (by simpa using hk)
  obtain ⟨t, ht, kernel_nonzero, exists_orthogonal_nilpotent_element⟩ : ∃ t, ∃ ht : t < c.1.length,
      aeval x ((c.1[t].delta_expansion n).mv_to_poly_equiv n) ≠ 0 ∧
        ∀ k < t, ∀ hk : k < c.1.length, aeval x ((c.1[k].delta_expansion n).mv_to_poly_equiv n) = 0 := by
    refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun k hk hk' => ?_⟩
    by_contra h
    exact Nat.find_min hex hk ⟨hk', h⟩
  have hct := hc ⟨t, ht⟩
  have hne' : aeval x ((expand_truncated n (c.1.get ⟨t, ht⟩).linear_form_to_mv_polynomial
      (c.1.get ⟨t, ht⟩).delta).mv_to_poly_equiv n) ≠ 0 := by
    rw [List.get_eq_getElem]
    exact kernel_nonzero
  have is_homogeneous_3 := hct.quad_var_length
  have delta_expansion_prop : ∀ e ∈ (c.1.map (system_state.delta_expansion n)).take t,
      aeval x (e.mv_to_poly_equiv n) = 0 := by
    intro e he
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 he
    rw [List.getElem_take, List.getElem_map]
    simp only [List.length_take, List.length_map] at hk
    exact exists_orthogonal_nilpotent_element k (by omega) (by omega)
  refine ⟨⟨t, ht⟩, ?_, ?_⟩
  · beta_reduce
    have heq : ∀ e ∈ (c.1.get ⟨t, ht⟩).equations n,
        aeval (Fin.lastCases
          (∑ l : Fin n, ((c.1.get ⟨t, ht⟩).linear_form_to_mv_polynomial.getD (l : ℕ) 0 : K) * x l) x)
          (e.mv_to_poly_equiv (n + 1)) = 0 := by
      intro e he
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 he
      have hz : k < (((c.1.get ⟨t, ht⟩).equations n).zip (c.1.get ⟨t, ht⟩).cover).length := by
        rw [List.length_zip, hct.cover_eq_eqns_len]; omega
      obtain ⟨-, -, h⟩ := hct.cover _ (List.getElem_mem hz)
      have h' := congrArg (aeval x) ((epsilon_lift_satisfies_predicate.poly_eq_iff_eval_eq _ _ _).1 h)
      rw [epsilon_lift_satisfies_predicate.eval_multiplicativity, epsilon_lift_satisfies_predicate.eval_power, epsilon_lift_satisfies_predicate.eval_power, epsilon_lift_satisfies_predicate.eval_additivity, map_mul, map_pow,
        map_pow, map_add,
        epsilon_lift_satisfies_predicate.eval_common_root x _ (fun p hp => hρ _ (List.of_mem_zip (a := p.1) hp).2),
        epsilon_lift_satisfies_predicate.eval_common_root x _ (fun p hp => delta_expansion_prop _ (List.of_mem_zip (a := p.1) hp).2),
        add_zero, ← mul_pow] at h'
      rcases mul_eq_zero.1 (eq_zero_of_pow_eq_zero h') with h'' | h''
      · exact absurd h'' hne'
      · rw [epsilon_lift_satisfies_predicate.aeval_shifted_poly_identity_mv_poly_eval_ring_hom_properties is_homogeneous_3, List.getElem_zip] at h''
        exact h''
    intro i
    rw [system_state.linear_system_eqn_eq]
    exact heq _ (system_state.equation_indexed_by_dependent_set hct i i.2)
  · beta_reduce
    rw [system_state.linear_system_delta_eq, ← epsilon_lift_satisfies_predicate.aeval_shifted_poly_identity_mv_poly_eval_ring_hom_properties is_homogeneous_3]
    exact hne'

end bounded_height_framework.gaussian_theta_transformations
