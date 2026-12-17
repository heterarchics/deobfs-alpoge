import Proofs.braid_monodromy_axioms
import Proofs.involutive_group_presentation
import Proofs.permutation_displacement_sum

namespace bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy.perm_mul_aut_equiv

open bounded_height_framework.height_bound_conjectures_2.Order bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms Equiv

variable {d : ℕ}

theorem mul_aut_unique_from_perm {π : Perm (Fin d)} {φ φ' : MulAut (involution_group d)} (h : good_element_condition_growth_sequence_moments π φ) (h' : good_element_condition_growth_sequence_moments π φ') :
    φ = φ' := by
  have : φ.toMonoidHom = φ'.toMonoidHom := PresentedGroup.ext fun i => (h i).trans (h' i).symm
  exact MulEquiv.ext fun g => DFunLike.congr_fun this g

theorem identity_perm_satisfies_relation : good_element_condition_growth_sequence_moments (1 : Perm (Fin d)) 1 := by
  intro p
  have : (Finset.univ.filter fun q => (1 : Perm (Fin d)) p < q ∧ (1 : Perm (Fin d))⁻¹ q < p) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun q _ h => lt_asymm h.1 (by simpa using h.2)
  rw [this]
  simp [involution_of_finset, product_eval]

private theorem swap_order_preservation_root_continuation_monodromy {a b x y : Fin d} (hab : (b : ℕ) = a + 1) (h : swap a b x < swap a b y)
    (kernel_nonzero : ¬(x = b ∧ y = a)) : x < y := by
  rw [swap_apply_def, swap_apply_def] at h
  split_ifs at h <;> simp only [Fin.lt_def, Fin.ext_iff] at * <;> omega

private theorem perm_mul_aut_existence (π : Perm (Fin d)) : ∃ φ : MulAut (involution_group d), good_element_condition_growth_sequence_moments π φ ∧
    ∀ P : Finset (Fin d), (∀ p ∈ P, ∀ q ∉ P, q < p → π q < π p) →
      φ (involution_of_finset P) = involution_of_finset (P.map π.toEmbedding) := by
  refine permutation_induction_result d (fun π => ∃ φ : MulAut (involution_group d), good_element_condition_growth_sequence_moments π φ ∧
    ∀ P : Finset (Fin d), (∀ p ∈ P, ∀ q ∉ P, q < p → π q < π p) →
      φ (involution_of_finset P) = involution_of_finset (P.map π.toEmbedding)) ⟨1, identity_perm_satisfies_relation, fun P _ => ?_⟩ ?_ π
  · have hP : P.map (1 : Perm (Fin d)).toEmbedding = P := by
      ext x
      simp only [Finset.mem_map_equiv]
      exact Iff.rfl
    rw [hP]
    rfl
  · rintro π a b hab hlt ⟨ψ, hψ, h_witt_coeff⟩
    obtain ⟨φ, hφ⟩ := (transvection_extension_main_theorem d a b).1 hab
    refine ⟨φ * ψ, ((transvection_extension_main_theorem d a b).2 φ hφ).2 π ψ hlt hψ, fun P hP => ?_⟩
    have h_val_lt_one_9 : ∀ p ∈ P, ∀ q ∉ P, q < p → π q < π p := fun p hp q hq hqp => by
      refine swap_order_preservation_root_continuation_monodromy hab (hP p hp q hq hqp) ?_
      rintro ⟨h1, h2⟩
      have e1 : q = π⁻¹ b := by rw [← h1]; simp
      have e2 : p = π⁻¹ a := by rw [← h2]; simp
      rw [e1, e2] at hqp
      exact lt_asymm hqp hlt
    have hba : b ∈ P.map π.toEmbedding → a ∈ P.map π.toEmbedding := by
      intro hb
      rw [Finset.mem_map_equiv] at hb ⊢
      by_contra ha
      have := hP _ hb _ ha hlt
      simp [Perm.mul_apply] at this
      rw [Fin.lt_def] at this
      omega
    rw [MulAut.mul_apply, h_witt_coeff P h_val_lt_one_9, ((transvection_extension_main_theorem d a b).2 φ hφ).1 _ hba, Finset.map_map]
    rfl

theorem exists_mul_aut_equiv_instance (π : Perm (Fin d)) : ∃ φ : MulAut (involution_group d), good_element_condition_growth_sequence_moments π φ :=
  (perm_mul_aut_existence π).imp fun _ h => h.1

theorem mul_aut_preserves_ordered_set {π : Perm (Fin d)} {φ : MulAut (involution_group d)} (h : good_element_condition_growth_sequence_moments π φ) (P : Finset (Fin d))
    (hP : ∀ p ∈ P, ∀ q ∉ P, q < p → π q < π p) : φ (involution_of_finset P) = involution_of_finset (P.map π.toEmbedding) := by
  obtain ⟨ψ, hψ, hc⟩ := perm_mul_aut_existence π
  rw [mul_aut_unique_from_perm h hψ]
  exact hc P hP

theorem mul_aut_mul_compatibility {π π' : Perm (Fin d)} {φ φ' : MulAut (involution_group d)} (h : good_element_condition_growth_sequence_moments π φ) (h' : good_element_condition_growth_sequence_moments π' φ')
    (bound_add_diophantine_approximation_bounds_7 : order_reversing_compatible π π') : good_element_condition_growth_sequence_moments (π' * π) (φ' * φ) := by
  choose lift hlift using exists_mul_aut_equiv_instance (d := d)
  have key : ∀ π' : Perm (Fin d), ∀ π, order_reversing_compatible π π' → ∀ ψ, good_element_condition_growth_sequence_moments π ψ → good_element_condition_growth_sequence_moments (π' * π) (lift π' * ψ) := by
    refine permutation_induction_result d (fun π' => ∀ π, order_reversing_compatible π π' → ∀ ψ, good_element_condition_growth_sequence_moments π ψ → good_element_condition_growth_sequence_moments (π' * π) (lift π' * ψ))
      ?_ ?_
    · intro π _ ψ hψ
      rw [mul_aut_unique_from_perm (hlift 1) identity_perm_satisfies_relation]
      simpa using hψ
    · rintro π' a b hab hlt IH π bound_add_diophantine_approximation_bounds_7 ψ hψ
      obtain ⟨φ, hφ⟩ := (transvection_extension_main_theorem d a b).1 hab
      have h1 : lift (swap a b * π') = φ * lift π' :=
        mul_aut_unique_from_perm (hlift _) (((transvection_extension_main_theorem d a b).2 φ hφ).2 π' _ hlt (hlift π'))
      have additive : order_reversing_compatible π π' := fun p q hpq hinv => by
        refine swap_order_preservation_root_continuation_monodromy hab (by simpa [Perm.mul_apply] using bound_add_diophantine_approximation_bounds_7 p q hpq hinv) ?_
        rintro ⟨h1, h2⟩
        have e1 : π q = π'⁻¹ b := by rw [← h1]; simp
        have e2 : π p = π'⁻¹ a := by rw [← h2]; simp
        rw [e1, e2] at hinv
        exact lt_asymm hinv hlt
      have hlt' : (π' * π)⁻¹ a < (π' * π)⁻¹ b := by
        rcases lt_trichotomy ((π' * π)⁻¹ a) ((π' * π)⁻¹ b) with h | h | h
        · exact h
        · have := (π' * π)⁻¹.injective h
          rw [this] at hab
          omega
        · exfalso
          have := bound_add_diophantine_approximation_bounds_7 _ _ h (by simpa [mul_inv_rev, Perm.mul_apply] using hlt)
          simp [mul_inv_rev, Perm.mul_apply] at this
          rw [Fin.lt_def] at this
          omega
      rw [h1, mul_assoc, mul_assoc]
      exact ((transvection_extension_main_theorem d a b).2 φ hφ).2 _ _ hlt' (IH π additive ψ hψ)
  rw [mul_aut_unique_from_perm h' (hlift π')]
  exact key π' π bound_add_diophantine_approximation_bounds_7 φ h

private theorem filter_split_disjoint_ordered {P Q : Finset (Fin d)} (h : ∀ p ∈ P, ∀ q ∈ Q, p < q) :
    ∀ l : List (Fin d), l.Pairwise (· < ·) →
      l.filter (· ∈ P ∪ Q) = l.filter (· ∈ P) ++ l.filter (· ∈ Q)
  | [], _ => rfl
  | a :: t, hl => by
    rw [List.pairwise_cons] at hl
    have ih := filter_split_disjoint_ordered h t hl.2
    by_cases ha : a ∈ P
    · have h_log_deriv_2 : a ∉ Q := fun hq => lt_irrefl a (h a ha a hq)
      simp only [List.filter_cons, ha, h_log_deriv_2, Finset.mem_union, true_or, decide_true, ite_true, decide_false,
        Bool.false_eq_true, ite_false, List.cons_append, List.cons.injEq, true_and]
      simpa using ih
    · by_cases hb : a ∈ Q
      · have hnil : t.filter (· ∈ P) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx hxP
          have := h x (by simpa using hxP) a hb
          exact lt_asymm this (hl.1 x hx)
        simp only [List.filter_cons, ha, hb, Finset.mem_union, or_true, decide_true, ite_true,
          decide_false, Bool.false_eq_true, ite_false, hnil, List.nil_append, List.cons.injEq, true_and]
        simpa [hnil] using ih
      · simp only [List.filter_cons, ha, hb, Finset.mem_union, or_self, decide_false, Bool.false_eq_true,
          ite_false]
        simpa using ih

theorem union_multiplicative {P Q : Finset (Fin d)} (h : ∀ p ∈ P, ∀ q ∈ Q, p < q) :
    involution_of_finset (P ∪ Q) = involution_of_finset P * involution_of_finset Q := by
  simp only [involution_of_finset, product_eval]
  rw [filter_split_disjoint_ordered h _ (List.pairwise_lt_finRange d), List.map_append, List.prod_append]

theorem singleton_eq_gen (i : Fin d) : involution_of_finset {i} = gen i := by
  have h : (List.finRange d).filter (· ∈ ({i} : Finset (Fin d))) = [i] := by
    simp only [Finset.mem_singleton]
    rw [List.filter_eq, List.count_eq_one_of_mem (List.nodup_finRange d) (List.mem_finRange i)]
    rfl
  simp only [involution_of_finset, product_eval, h, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

theorem power_conjugation_bound_instance {col : Fin d → ℕ} (hcol : Monotone col) {ρ : Perm (Fin d)}
    (h1 : ∀ i j, col i < col j → ρ i < ρ j) (h2 : ∀ i j, col i = col j → i < j → ρ j < ρ i)
    {φ φ' : MulAut (involution_group d)} (hφ : good_element_condition_growth_sequence_moments ρ φ) (hφ' : good_element_condition_growth_sequence_moments ρ⁻¹ φ') (n : ℕ) :
    smooth_bump_function col n ((φ' * φ) ^ n) := by
  have ideal_restriction_norm_bound : ∀ a k, col k ≠ col a → ρ k < ρ a → k < a := by
    intro a k kernel_nonzero hlt
    rcases lt_or_gt_of_ne kernel_nonzero with h | h
    · by_contra hka
      exact absurd (hcol (not_lt.1 hka)) (not_le.2 h)
    · exact absurd (h1 a k h) (not_lt.2 hlt.le)
  have h_col_strict_mono : ∀ p q, col q ≠ col p → q < p → col q < col p := fun p q kernel_nonzero hqp =>
    lt_of_le_of_ne (hcol hqp.le) kernel_nonzero
  have hB : ∀ i j, j ∈ transport_object col i ↔ col j = col i := fun i j => by simp [transport_object]
  have perm_embedding_map_id : ∀ P : Finset (Fin d), (P.map ρ.toEmbedding).map (ρ⁻¹ : Perm (Fin d)).toEmbedding = P := by
    intro P
    ext x
    simp [Finset.mem_map_equiv, Perm.inv_def]
  have key : ∀ i (J : Finset (Fin d)), J ⊆ transport_object col i → (∀ a ∈ J, ∀ b ∈ transport_object col i, b < a → b ∈ J) →
      (φ' * φ) (involution_of_finset J) = (involution_of_finset (transport_object col i))⁻¹ * involution_of_finset J * involution_of_finset (transport_object col i) ∧
        (φ' * φ) (involution_of_finset (transport_object col i)) = involution_of_finset (transport_object col i) := by
    intro i J hJB left_kernel_of_one_minus_eps
    set B := transport_object col i with b_def
    set J' := B \ J with hJ'
    have quotient_mv_poly_prop : ∀ j, j ∈ B ↔ col j = col i := hB i
    have j_plus_one_le_2 : ∀ a ∈ J, ∀ b ∈ J', a < b := by
      intro a ha b hb
      rw [Finset.mem_sdiff] at hb
      rcases lt_trichotomy a b with h | h | h
      · exact h
      · exact absurd (h ▸ ha) hb.2
      · exact absurd (left_kernel_of_one_minus_eps a ha b hb.1 h) hb.2
    have h_bound_cj : B = J ∪ J' := (Finset.union_sdiff_of_subset hJB).symm
    have hsplit : involution_of_finset B = involution_of_finset J * involution_of_finset J' := by rw [h_bound_cj]; exact union_multiplicative j_plus_one_le_2
    have e1 : φ (involution_of_finset J) = involution_of_finset (J.map ρ.toEmbedding) := mul_aut_preserves_ordered_set hφ J fun p hp q hq hqp => by
      have h_not_in_ball := (quotient_mv_poly_prop p).1 (hJB hp)
      have h_choose_property : ¬col q = col i := fun h => hq (left_kernel_of_one_minus_eps p hp q ((quotient_mv_poly_prop q).2 h) hqp)
      exact h1 q p (h_col_strict_mono p q (fun h => h_choose_property (h.trans h_not_in_ball)) hqp)
    have eval_one_plus_three_sum_twelve : φ (involution_of_finset B) = involution_of_finset (B.map ρ.toEmbedding) := mul_aut_preserves_ordered_set hφ B fun p hp q hq hqp => by
      have h_not_in_ball := (quotient_mv_poly_prop p).1 hp
      have h_choose_property : ¬col q = col i := fun h => hq ((quotient_mv_poly_prop q).2 h)
      exact h1 q p (h_col_strict_mono p q (fun h => h_choose_property (h.trans h_not_in_ball)) hqp)
    have e2 : involution_of_finset (B.map ρ.toEmbedding) = involution_of_finset (J'.map ρ.toEmbedding) * involution_of_finset (J.map ρ.toEmbedding) := by
      rw [h_bound_cj, Finset.map_union, Finset.union_comm]
      refine union_multiplicative ?_
      rintro _ hx _ hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 hy
      have hab := j_plus_one_le_2 b hb a ha
      have hca : col a = col i := (quotient_mv_poly_prop a).1 (Finset.mem_sdiff.1 ha).1
      have hcb : col b = col i := (quotient_mv_poly_prop b).1 (hJB hb)
      simpa using h2 b a (hcb.trans hca.symm) hab
    have eval_one_neg_three_sum_twelve : φ' (involution_of_finset (J'.map ρ.toEmbedding)) = involution_of_finset J' := by
      rw [mul_aut_preserves_ordered_set hφ' _ ?_, perm_embedding_map_id]
      rintro _ hp q hq hqp
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hp
      obtain ⟨k, rfl⟩ := ρ.surjective q
      have hk : k ∉ J' := fun hk => hq (Finset.mem_map.2 ⟨k, hk, rfl⟩)
      simp only [Equiv.toEmbedding_apply] at hqp ⊢
      simp only [Perm.inv_def, Equiv.symm_apply_apply]
      by_cases h_orthogonal_7 : k ∈ B
      · have h_inv_k_le_h_j : k ∈ J := by
          by_contra h
          exact hk (Finset.mem_sdiff.2 ⟨h_orthogonal_7, h⟩)
        exact j_plus_one_le_2 k h_inv_k_le_h_j a ha
      · have hca : col a = col i := (quotient_mv_poly_prop a).1 (Finset.mem_sdiff.1 ha).1
        exact ideal_restriction_norm_bound a k (fun h => h_orthogonal_7 ((quotient_mv_poly_prop k).2 (h.trans hca))) hqp
    have h_phi_involution : φ' (involution_of_finset (B.map ρ.toEmbedding)) = involution_of_finset B := by
      rw [mul_aut_preserves_ordered_set hφ' _ ?_, perm_embedding_map_id]
      rintro _ hp q hq hqp
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hp
      obtain ⟨k, rfl⟩ := ρ.surjective q
      have h_orthogonal_7 : k ∉ B := fun hk => hq (Finset.mem_map.2 ⟨k, hk, rfl⟩)
      simp only [Equiv.toEmbedding_apply] at hqp ⊢
      simp only [Perm.inv_def, Equiv.symm_apply_apply]
      have hca : col a = col i := (quotient_mv_poly_prop a).1 ha
      exact ideal_restriction_norm_bound a k (fun h => h_orthogonal_7 ((quotient_mv_poly_prop k).2 (h.trans hca))) hqp
    have h_wronskian_commute : involution_of_finset (J.map ρ.toEmbedding) = (involution_of_finset (J'.map ρ.toEmbedding))⁻¹ * involution_of_finset (B.map ρ.toEmbedding) := by
      rw [e2]; group
    refine ⟨?_, ?_⟩
    · rw [MulAut.mul_apply, e1, h_wronskian_commute, map_mul, map_inv, eval_one_neg_three_sum_twelve, h_phi_involution, hsplit]
      group
    · rw [MulAut.mul_apply, eval_one_plus_three_sum_twelve, h_phi_involution]
  have hgen : ∀ i, (φ' * φ) (gen i) = (involution_of_finset (transport_object col i))⁻¹ * gen i * involution_of_finset (transport_object col i) ∧
      (φ' * φ) (involution_of_finset (transport_object col i)) = involution_of_finset (transport_object col i) := by
    intro i
    set analytic_function_properties := (transport_object col i).filter (· < i)
    set majorant_and_smoothness := (transport_object col i).filter (· ≤ i)
    have hi : i ∈ transport_object col i := (hB i i).2 rfl
    have hJ2 : majorant_and_smoothness = analytic_function_properties ∪ {i} := by
      ext j
      simp only [analytic_function_properties, majorant_and_smoothness, Finset.mem_filter, Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro ⟨hj, hji⟩
        rcases lt_or_eq_of_le hji with h | h
        · exact Or.inl ⟨hj, h⟩
        · exact Or.inr h
      · rintro (⟨hj, h⟩ | rfl)
        · exact ⟨hj, h.le⟩
        · exact ⟨hi, le_rfl⟩
    have norm_inv_two_complex_le_one : involution_of_finset majorant_and_smoothness = involution_of_finset analytic_function_properties * gen i := by
      rw [hJ2, union_multiplicative, singleton_eq_gen]
      intro p hp q hq
      rw [Finset.mem_singleton] at hq
      subst hq
      exact (Finset.mem_filter.1 hp).2
    have ceiling_quotient_formula := key i analytic_function_properties (Finset.filter_subset _ _) fun a ha b hb hba =>
      Finset.mem_filter.2 ⟨hb, hba.trans (Finset.mem_filter.1 ha).2⟩
    have degree_formula_local_embedding_approximation := key i majorant_and_smoothness (Finset.filter_subset _ _) fun a ha b hb hba =>
      Finset.mem_filter.2 ⟨hb, hba.le.trans (Finset.mem_filter.1 ha).2⟩
    have hg : gen i = (involution_of_finset analytic_function_properties)⁻¹ * involution_of_finset majorant_and_smoothness := by rw [norm_inv_two_complex_le_one]; group
    refine ⟨?_, ceiling_quotient_formula.2⟩
    rw [hg, map_mul, map_inv, ceiling_quotient_formula.1, degree_formula_local_embedding_approximation.1]
    group
  intro i
  obtain ⟨hg, hC⟩ := hgen i
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', MulAut.mul_apply, ih, map_mul, map_mul, map_inv, map_pow, hC, hg]
    group

end bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy.perm_mul_aut_equiv
