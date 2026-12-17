import Proofs.diophantine_valuation_bounds

noncomputable section

namespace bounded_height_framework.valuation_family_main_theorem

open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework IntermediateField

namespace main_theorem_12

theorem choose_eq_of_iff_bounded_span_approximation {α : Type} {p q : α → Prop} (h : ∀ x, p x ↔ q x) (hp : ∃ x, p x)
    (hq : ∃ x, q x) : hp.choose = hq.choose := by
  obtain rfl : p = q := funext fun x => propext (h x)
  rfl

section bounded_multiset_injection
variable {F : Type} [Field F]

theorem sublist_monotone {N M : ℕ} {L : List F} (h : N ≤ M) : bounded_integer_span_derivation_valuation_complex N L ⊆ bounded_integer_span_derivation_valuation_complex M L := by
  rintro g ⟨e, he, rfl⟩
  exact ⟨e, fun i => (he i).trans (by exact_mod_cast h), rfl⟩

theorem mem_first_sublist {L : List F} {x : F} (hx : x ∈ L) : x ∈ bounded_integer_span_derivation_valuation_complex 1 L := by
  obtain ⟨n, rfl⟩ := List.get_of_mem hx
  refine ⟨Pi.single n 1, fun i => ?_, ?_⟩
  · by_cases h : i = n
    · subst h; simp
    · simp [h]
  · rw [Finset.prod_eq_single n (fun b _ hb => by simp [hb]) (by simp)]
    simp

theorem one_in_closure {L : List F} (N : ℕ) : (1 : F) ∈ bounded_integer_span_derivation_valuation_complex N L :=
  ⟨0, fun _ => by simp, by simp⟩

theorem inv_mem_sublist {N : ℕ} {L : List F} {g : F} (hg : g ∈ bounded_integer_span_derivation_valuation_complex N L) : g⁻¹ ∈ bounded_integer_span_derivation_valuation_complex N L := by
  obtain ⟨e, he, rfl⟩ := hg
  refine ⟨-e, fun i => by simpa using he i, ?_⟩
  rw [← Finset.prod_inv_distrib]
  simp [zpow_neg]

theorem mul_mem_sublist {N M : ℕ} {L : List F} {g h : F} (hg : g ∈ bounded_integer_span_derivation_valuation_complex N L)
    (hh : h ∈ bounded_integer_span_derivation_valuation_complex M L) (h0 : g * h ≠ 0) : g * h ∈ bounded_integer_span_derivation_valuation_complex (N + M) L := by
  obtain ⟨e, he, rfl⟩ := hg
  obtain ⟨e', coroot_commutes_with_other_e, rfl⟩ := hh
  have hg0 := Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul h0)
  have height_bound_with_discriminant_height_and_lattice_definitions := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h0)
  refine ⟨e + e', fun i => ?_, ?_⟩
  · have h1 := abs_add_le (e i) (e' i)
    have h2 := he i
    have h3 := coroot_commutes_with_other_e i
    show |e i + e' i| ≤ ((N + M : ℕ) : ℤ)
    push_cast
    linarith
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hL : L.get i = 0
    · have h1 : e i = 0 := by
        by_contra kernel_nonzero_3
        exact hg0 i (Finset.mem_univ _) (by rw [hL, zero_zpow _ kernel_nonzero_3])
      have h2 : e' i = 0 := by
        by_contra kernel_nonzero_3
        exact height_bound_with_discriminant_height_and_lattice_definitions i (Finset.mem_univ _) (by rw [hL, zero_zpow _ kernel_nonzero_3])
      simp [h1, h2]
    · exact (zpow_add₀ hL _ _).symm

end bounded_multiset_injection

section Rep
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
  (w w' : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F)

def homogeneous_eval_membership_relation (N : ℕ) (f : Valuation F Γ → Γ) : Prop :=
  ∃ g ∈ bounded_integer_span_derivation_valuation_complex N (test_list D δ a ζ), f w = w g ∧ f w' = w' g

def is_special_tuple (b : Fin 4 → F) : Prop := ∃ k i, b = four_permutations k (flat_case_split ζ i a)

variable {D w w' δ a ζ}

theorem cross_diag_zero (b : Fin 4 → F) (i : Fin 4) : pairwise_wronskian D b i i = 0 := by simp [pairwise_wronskian]

theorem matrix_entry_in_ideal (i j : Fin 4) : pairwise_wronskian D a i j ∈ test_list D δ a ζ := by
  simp only [test_list, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_finRange,
    List.mem_ofFn, true_and]
  exact Or.inl (Or.inr ⟨i, j, rfl⟩)

theorem a_j_in_ideal (j : Fin 4) : a j ∈ test_list D δ a ζ := by
  simp only [test_list, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_finRange,
    List.mem_ofFn, true_and]
  exact Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))

theorem two_in_ideal : (2 : F) ∈ test_list D δ a ζ := by
  simp [test_list]

theorem special_tuple_elements_in_ideal {b : Fin 4 → F} (hb : is_special_tuple a ζ b) : ∀ x ∈
    ([diff_eighth_powers b, def_valuation_family_main_theorem_3 D δ b, def_valuation_family_main_theorem_4 D δ b, def_valuation_family_main_theorem_5 D δ b, def_valuation_family_main_theorem_5 D δ ![b 0, b 2, b 1, b 3]] ++
      List.ofFn (scaled_cross_difference D δ b)), x ∈ test_list D δ a ζ := by
  obtain ⟨k, i, rfl⟩ := hb
  intro x hx
  unfold test_list
  exact List.mem_append.2 (Or.inr (List.mem_flatMap.2 ⟨i, List.mem_finRange _,
    List.mem_flatMap.2 ⟨k, List.mem_finRange _, hx⟩⟩))

theorem zero_converges_to_zero {N : ℕ} (hN : 1 ≤ N) : homogeneous_eval_membership_relation D w w' δ a ζ N fun _ => 0 :=
  ⟨pairwise_wronskian D a 0 0, sublist_monotone hN (mem_first_sublist (matrix_entry_in_ideal 0 0)), by simp [cross_diag_zero],
    by simp [cross_diag_zero]⟩

theorem one_function_approximation (N : ℕ) : homogeneous_eval_membership_relation D w w' δ a ζ N fun _ => 1 :=
  ⟨1, one_in_closure N, by simp, by simp⟩

theorem approximation_monotone_level {N M : ℕ} {f : Valuation F Γ → Γ} (hf : homogeneous_eval_membership_relation D w w' δ a ζ N f) (h : N ≤ M) :
    homogeneous_eval_membership_relation D w w' δ a ζ M f :=
  let ⟨g, hg, h1, h2⟩ := hf; ⟨g, sublist_monotone h hg, h1, h2⟩

theorem ideal_element_valuation_approximation {x : F} (hx : x ∈ test_list D δ a ζ) : homogeneous_eval_membership_relation D w w' δ a ζ 1 fun v => v x :=
  ⟨x, mem_first_sublist hx, rfl, rfl⟩

theorem pred_comp_real_scalar_mul {N M : ℕ} {f h : Valuation F Γ → Γ} (hf : homogeneous_eval_membership_relation D w w' δ a ζ N f)
    (hh : homogeneous_eval_membership_relation D w w' δ a ζ M h) (hN : 1 ≤ N) : homogeneous_eval_membership_relation D w w' δ a ζ (N + M) fun v => f v * h v := by
  obtain ⟨g, hg, e1, e2⟩ := hf
  obtain ⟨g', hg', h_finrank_sum_eq, finrank_dual_sum⟩ := hh
  by_cases h0 : g * g' = 0
  · obtain ⟨z, hz, derivation_pair_in_closure, total_scale⟩ := zero_converges_to_zero (D := D) (w := w) (w' := w') (δ := δ) (a := a) (ζ := ζ)
      (N := N + M) (by omega)
    refine ⟨z, hz, ?_, ?_⟩
    · show f w * h w = w z
      rw [e1, h_finrank_sum_eq, ← Valuation.map_mul, h0, Valuation.map_zero]; exact derivation_pair_in_closure
    · show f w' * h w' = w' z
      rw [e2, finrank_dual_sum, ← Valuation.map_mul, h0, Valuation.map_zero]; exact total_scale
  · exact ⟨g * g', mul_mem_sublist hg hg' h0, by simp only [e1, h_finrank_sum_eq, Valuation.map_mul],
      by simp only [e2, finrank_dual_sum, Valuation.map_mul]⟩

theorem approximation_inverse_bounded_span_approximation {N : ℕ} {f : Valuation F Γ → Γ} (hf : homogeneous_eval_membership_relation D w w' δ a ζ N f) :
    homogeneous_eval_membership_relation D w w' δ a ζ N fun v => (f v)⁻¹ := by
  obtain ⟨g, hg, e1, e2⟩ := hf
  exact ⟨g⁻¹, inv_mem_sublist hg, by simp only [e1, map_inv₀], by simp only [e2, map_inv₀]⟩

theorem approximation_quotient_bounded_span_approximation {N M : ℕ} {f h : Valuation F Γ → Γ} (hf : homogeneous_eval_membership_relation D w w' δ a ζ N f)
    (hh : homogeneous_eval_membership_relation D w w' δ a ζ M h) (hN : 1 ≤ N) : homogeneous_eval_membership_relation D w w' δ a ζ (N + M) fun v => f v / h v := by
  simpa only [div_eq_mul_inv] using pred_comp_real_scalar_mul hf (approximation_inverse_bounded_span_approximation hh) hN

theorem approximation_power {N : ℕ} {f : Valuation F Γ → Γ} (hf : homogeneous_eval_membership_relation D w w' δ a ζ N f) (hN : 1 ≤ N)
    (k : ℕ) : homogeneous_eval_membership_relation D w w' δ a ζ (N * (k + 1)) fun v => f v ^ (k + 1) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    have h := pred_comp_real_scalar_mul ih hf (le_trans hN (Nat.le_mul_of_pos_right _ (Nat.succ_pos k)))
    have e : N * (k + 1 + 1) = N * (k + 1) + N := by ring
    rw [e]
    simpa only [pow_succ] using h

theorem approximation_piecewise {N M : ℕ} {f h : Valuation F Γ → Γ} (c : Valuation F Γ → Prop)
    [∀ v, Decidable (c v)] (hc : c w ↔ c w') (hf : homogeneous_eval_membership_relation D w w' δ a ζ N f)
    (hh : homogeneous_eval_membership_relation D w w' δ a ζ M h) : homogeneous_eval_membership_relation D w w' δ a ζ (max N M) fun v => if c v then f v else h v := by
  by_cases h1 : c w
  · obtain ⟨g, hg, e1, e2⟩ := hf
    exact ⟨g, sublist_monotone (le_max_left _ _) hg, by simp only [if_pos h1, e1],
      by simp only [if_pos (hc.1 h1), e2]⟩
  · obtain ⟨g, hg, e1, e2⟩ := hh
    exact ⟨g, sublist_monotone (le_max_right _ _) hg, by simp only [if_neg h1, e1],
      by simp only [if_neg (fun h2 => h1 (hc.2 h2)), e2]⟩

section Zeta

theorem zeta_valuation_trivial (hζ : ζ ^ 8 = -1) (v : Valuation F Γ) : v ζ = 1 := by
  have h : v ζ ^ 8 = 1 := by rw [← Valuation.map_pow, hζ, Valuation.map_neg, Valuation.map_one]
  exact (pow_eq_one_iff_of_nonneg zero_le' (by norm_num)).1 h

theorem d_of_8th_root_of_minus_one_is_zero [CharZero F] (hζ : ζ ^ 8 = -1) : D ζ = 0 := by
  have h := congrArg D hζ
  rw [Derivation.leibniz_pow, map_neg, Derivation.map_one_eq_zero, neg_zero] at h
  have hz : ζ ≠ 0 := by
    rintro rfl
    norm_num at hζ
  simpa [smul_eq_mul, nsmul_eq_mul, hz] using h

def conditional_select : Fin 4 → Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]]

theorem perm_apply_klein_four (k j : Fin 4) (x : Fin 4 → F) : four_permutations k x j = x (conditional_select k j) := by
  fin_cases k <;> fin_cases j <;> rfl

theorem klein_four_group_associativity (k k' j : Fin 4) : conditional_select k' (conditional_select k j) = conditional_select (conditional_select k' k) j := by
  revert k k' j; decide

def sf : Fin 3 → Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![0, 2, 1, 3], ![0, 3, 2, 1]]

theorem relation_element_sign_decomposition (i : Fin 3) (j : Fin 4) :
    ∃ c : F, (c = 1 ∨ c = ζ) ∧ flat_case_split ζ i a j = c * a (sf i j) := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact ⟨1, Or.inl rfl, (one_mul _).symm⟩
    | exact ⟨ζ, Or.inr rfl, rfl⟩

theorem valuation_invariant_under_c1_c2_twist [CharZero F] (hζ : ζ ^ 8 = -1) {c1 c2 : F} (h1 : c1 = 1 ∨ c1 = ζ)
    (h2 : c2 = 1 ∨ c2 = ζ) (x y : F) (v : Valuation F Γ) :
    v (c1 * x * D (c2 * y) - c2 * y * D (c1 * x)) = v (x * D y - y * D x) := by
  have hc : ∀ c : F, (c = 1 ∨ c = ζ) → D c = 0 ∧ v c = 1 := by
    rintro c (rfl | rfl)
    · exact ⟨Derivation.map_one_eq_zero D, Valuation.map_one v⟩
    · exact ⟨d_of_8th_root_of_minus_one_is_zero hζ, zeta_valuation_trivial hζ v⟩
  obtain ⟨d1, v1⟩ := hc c1 h1
  obtain ⟨d2, v2⟩ := hc c2 h2
  have e : c1 * x * D (c2 * y) - c2 * y * D (c1 * x) = c1 * c2 * (x * D y - y * D x) := by
    simp only [Derivation.leibniz, d1, d2, smul_eq_mul, mul_zero, add_zero, smul_zero]
    ring
  rw [e, Valuation.map_mul, Valuation.map_mul, v1, v2, one_mul, one_mul]

theorem relation_preserved_under_permutation {b : Fin 4 → F} (hb : is_special_tuple a ζ b) (k : Fin 4) : is_special_tuple a ζ (four_permutations k b) := by
  obtain ⟨k', i, rfl⟩ := hb
  exact ⟨conditional_select k' k, i, funext fun j => by simp only [perm_apply_klein_four, klein_four_group_associativity]⟩

theorem relation_self_satisfied : is_special_tuple a ζ a := ⟨0, 0, rfl⟩

theorem relation_construction_satisfied (q : Fin 3 × Bool) : is_special_tuple a ζ (permuted_b a ζ q) := by
  obtain ⟨i, s⟩ := q
  cases s
  · exact ⟨0, i, rfl⟩
  · exact ⟨2, i, rfl⟩

theorem relation_entry_valuation_match (hζ : ζ ^ 8 = -1) {b : Fin 4 → F} (hb : is_special_tuple a ζ b) (j : Fin 4) :
    ∃ j', ∀ v : Valuation F Γ, v (b j) = v (a j') := by
  obtain ⟨k, i, rfl⟩ := hb
  obtain ⟨c, hc, e⟩ := relation_element_sign_decomposition (a := a) (ζ := ζ) i (conditional_select k j)
  refine ⟨sf i (conditional_select k j), fun v => ?_⟩
  rw [perm_apply_klein_four, e, Valuation.map_mul]
  rcases hc with rfl | rfl
  · rw [Valuation.map_one, one_mul]
  · rw [zeta_valuation_trivial hζ v, one_mul]

theorem relation_derivation_entry_valuation_match [CharZero F] (hζ : ζ ^ 8 = -1) {b : Fin 4 → F} (hb : is_special_tuple a ζ b) (i j : Fin 4) :
    ∃ i' j', ∀ v : Valuation F Γ, v (pairwise_wronskian D b i j) = v (pairwise_wronskian D a i' j') := by
  obtain ⟨k, l, rfl⟩ := hb
  obtain ⟨c1, hc1, e1⟩ := relation_element_sign_decomposition (a := a) (ζ := ζ) l (conditional_select k i)
  obtain ⟨c2, norm_inv_two_complex_le_one, e2⟩ := relation_element_sign_decomposition (a := a) (ζ := ζ) l (conditional_select k j)
  refine ⟨sf l (conditional_select k i), sf l (conditional_select k j), fun v => ?_⟩
  simp only [pairwise_wronskian, perm_apply_klein_four, e1, e2]
  exact valuation_invariant_under_c1_c2_twist hζ hc1 norm_inv_two_complex_le_one _ _ v

end Zeta

section ultraproduct_valuation_hierarchy
variable (H : ∀ g ∈ closure_set D δ a ζ, (w g ≤ 1 ↔ w' g ≤ 1))
include H

theorem swap_sum_components {N M : ℕ} {f h : Valuation F Γ → Γ} (hf : homogeneous_eval_membership_relation D w w' δ a ζ N f)
    (hh : homogeneous_eval_membership_relation D w w' δ a ζ M h) (hNM : N + M ≤ 200) : f w ≤ h w ↔ f w' ≤ h w' := by
  obtain ⟨g, hg, e1, e2⟩ := hf
  obtain ⟨g', hg', h_finrank_sum_eq, finrank_dual_sum⟩ := hh
  rw [e1, e2, h_finrank_sum_eq, finrank_dual_sum]
  by_cases h0 : g = 0
  · simp [h0]
  have hn : ∀ v : Valuation F Γ, ¬ v g ≤ 0 := fun v boolean_component_weight =>
    h0 ((Valuation.zero_iff v).1 (le_antisymm boolean_component_weight zero_le'))
  by_cases k_nonneg : g' = 0
  · simp only [k_nonneg, Valuation.map_zero]
    exact iff_of_false (hn w) (hn w')
  have hm : g * g'⁻¹ ∈ bounded_integer_span_derivation_valuation_complex 200 (test_list D δ a ζ) :=
    sublist_monotone hNM (mul_mem_sublist hg (inv_mem_sublist hg') (mul_ne_zero h0 (inv_ne_zero k_nonneg)))
  have := H _ hm
  have p1 : 0 < w g' := (Valuation.pos_iff w).2 k_nonneg
  have p2 : 0 < w' g' := (Valuation.pos_iff w').2 k_nonneg
  simp only [Valuation.map_mul, map_inv₀, ← div_eq_mul_inv, Valuation.map_div, div_le_one₀ p1,
    div_le_one₀ p2]
    at this
  exact this

theorem valuation_comparison_transfer_lt {N M : ℕ} {f h : Valuation F Γ → Γ} (hf : homogeneous_eval_membership_relation D w w' δ a ζ N f)
    (hh : homogeneous_eval_membership_relation D w w' δ a ζ M h) (hNM : N + M ≤ 200) : f w < h w ↔ f w' < h w' := by
  rw [← not_le, ← not_le, swap_sum_components H hh hf (by omega)]

theorem valuation_comparison_transfer_eq {N M : ℕ} {f h : Valuation F Γ → Γ} (hf : homogeneous_eval_membership_relation D w w' δ a ζ N f)
    (hh : homogeneous_eval_membership_relation D w w' δ a ζ M h) (hNM : N + M ≤ 200) : f w = h w ↔ f w' = h w' := by
  rw [le_antisymm_iff, le_antisymm_iff, swap_sum_components H hf hh hNM, swap_sum_components H hh hf (by omega)]

theorem pred_comp_max_two {N M : ℕ} {f h : Valuation F Γ → Γ} (hf : homogeneous_eval_membership_relation D w w' δ a ζ N f)
    (hh : homogeneous_eval_membership_relation D w w' δ a ζ M h) (hNM : N + M ≤ 200) :
    homogeneous_eval_membership_relation D w w' δ a ζ (max N M) fun v => max (f v) (h v) := by
  have hc := swap_sum_components H hf hh hNM
  by_cases h1 : f w ≤ h w
  · obtain ⟨g, hg, e1, e2⟩ := hh
    refine ⟨g, sublist_monotone (le_max_right _ _) hg, ?_, ?_⟩
    · show max (f w) (h w) = w g
      rw [max_eq_right h1, e1]
    · show max (f w') (h w') = w' g
      rw [max_eq_right (hc.1 h1), e2]
  · have h2 : ¬ f w' ≤ h w' := fun h2 => h1 (hc.2 h2)
    obtain ⟨g, hg, e1, e2⟩ := hf
    refine ⟨g, sublist_monotone (le_max_left _ _) hg, ?_, ?_⟩
    · show max (f w) (h w) = w g
      rw [max_eq_left (not_le.1 h1).le, e1]
    · show max (f w') (h w') = w' g
      rw [max_eq_left (not_le.1 h2).le, e2]

theorem pred_comp_min_two {N M : ℕ} {f h : Valuation F Γ → Γ} (hf : homogeneous_eval_membership_relation D w w' δ a ζ N f)
    (hh : homogeneous_eval_membership_relation D w w' δ a ζ M h) (hNM : N + M ≤ 200) :
    homogeneous_eval_membership_relation D w w' δ a ζ (max N M) fun v => min (f v) (h v) := by
  have hc := swap_sum_components H hf hh hNM
  by_cases h1 : f w ≤ h w
  · obtain ⟨g, hg, e1, e2⟩ := hf
    refine ⟨g, sublist_monotone (le_max_left _ _) hg, ?_, ?_⟩
    · show min (f w) (h w) = w g
      rw [min_eq_left h1, e1]
    · show min (f w') (h w') = w' g
      rw [min_eq_left (hc.1 h1), e2]
  · have h2 : ¬ f w' ≤ h w' := fun h2 => h1 (hc.2 h2)
    obtain ⟨g, hg, e1, e2⟩ := hh
    refine ⟨g, sublist_monotone (le_max_right _ _) hg, ?_, ?_⟩
    · show min (f w) (h w) = w g
      rw [min_eq_right (not_le.1 h1).le, e1]
    · show min (f w') (h w') = w' g
      rw [min_eq_right (not_le.1 h2).le, e2]

theorem sup_of_finite_family_bounded_valuations {ι : Type} [Fintype ι] [Nonempty ι] {N : ℕ} (f : ι → Valuation F Γ → Γ)
    (hf : ∀ i, homogeneous_eval_membership_relation D w w' δ a ζ N (f i)) (hN : N + N ≤ 200) :
    homogeneous_eval_membership_relation D w w' δ a ζ N fun v => Finset.univ.sup fun i => f i v := by
  obtain ⟨i0, -, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ := Finset.exists_max_image Finset.univ (fun i => f i w)
    Finset.univ_nonempty
  have h_not_in_ideal : ∀ i, f i w' ≤ f i0 w' := fun i =>
    (swap_sum_components H (hf i) (hf i0) hN).1 (kernel_preservation_bounded_height_polynomials_and_eigenform_exi i (Finset.mem_univ _))
  obtain ⟨g, hg, e1, e2⟩ := hf i0
  refine ⟨g, hg, ?_, ?_⟩
  · show (Finset.univ.sup fun i => f i w) = w g
    rw [← e1]
    exact le_antisymm (Finset.sup_le fun i _ => kernel_preservation_bounded_height_polynomials_and_eigenform_exi i (Finset.mem_univ _))
      (Finset.le_sup (f := fun i => f i w) (Finset.mem_univ i0))
  · show (Finset.univ.sup fun i => f i w') = w' g
    rw [← e2]
    exact le_antisymm (Finset.sup_le fun i _ => h_not_in_ideal i)
      (Finset.le_sup (f := fun i => f i w') (Finset.mem_univ i0))

end ultraproduct_valuation_hierarchy

section extended_valuation_family
variable [CharZero F] (H : ∀ g ∈ closure_set D δ a ζ, (w g ≤ 1 ↔ w' g ≤ 1)) (hζ : ζ ^ 8 = -1)

theorem valuation_coord_2_bounded : homogeneous_eval_membership_relation D w w' δ a ζ 1 fun v => v 2 := ideal_element_valuation_approximation two_in_ideal

theorem valuation_coord_4_bounded : homogeneous_eval_membership_relation D w w' δ a ζ 2 fun v => v 4 := by
  obtain ⟨g, hg, e1, e2⟩ := approximation_power (valuation_coord_2_bounded (D := D) (w := w) (w' := w') (δ := δ) (a := a)
    (ζ := ζ)) le_rfl 1
  have e : ∀ v : Valuation F Γ, v 4 = v 2 ^ 2 := fun v => by
    rw [← Valuation.map_pow]; norm_num
  exact ⟨g, hg, by show w 4 = w g; rw [e]; exact e1, by show w' 4 = w' g; rw [e]; exact e2⟩

variable {b : Fin 4 → F} (hb : is_special_tuple a ζ b)
include H hζ hb

theorem valuation_b_j_bounded (j : Fin 4) : homogeneous_eval_membership_relation D w w' δ a ζ 1 fun v => v (b j) := by
  obtain ⟨j', hj⟩ := relation_entry_valuation_match hζ hb j
  exact ⟨a j', mem_first_sublist (a_j_in_ideal j'), hj w, hj w'⟩

theorem valuation_b_ij_bounded (i j : Fin 4) : homogeneous_eval_membership_relation D w w' δ a ζ 1 fun v => v (pairwise_wronskian D b i j) := by
  obtain ⟨i', j', hj⟩ := relation_derivation_entry_valuation_match (D := D) hζ hb i j
  exact ⟨pairwise_wronskian D a i' j', mem_first_sublist (matrix_entry_in_ideal i' j'), hj w, hj w'⟩

theorem valuation_b_bounded : homogeneous_eval_membership_relation D w w' δ a ζ 1 fun v => norm_sup v b :=
  sup_of_finite_family_bounded_valuations H (fun i v => v (b i)) (fun i => valuation_b_j_bounded H hζ hb i) (by norm_num)

theorem valuation_b_bounded_3 : homogeneous_eval_membership_relation D w w' δ a ζ 2 fun v => term_qmmesj v b :=
  approximation_monotone_level (approximation_quotient_bounded_span_approximation (pred_comp_max_two H (valuation_b_j_bounded H hζ hb 0) (valuation_b_j_bounded H hζ hb 1) (by norm_num))
    (valuation_b_bounded H hζ hb) (by norm_num)) (by norm_num)

theorem valuation_b_bounded_2 : homogeneous_eval_membership_relation D w w' δ a ζ 9 fun v => term_ajacic v b :=
  approximation_monotone_level (approximation_quotient_bounded_span_approximation (ideal_element_valuation_approximation (special_tuple_elements_in_ideal hb _ (by simp)))
    (approximation_power (valuation_b_bounded H hζ hb) le_rfl 7) le_rfl) (by norm_num)

theorem valuation_b_bounded_bounded_span_approximation_2 : homogeneous_eval_membership_relation D w w' δ a ζ 3 fun v => def_valuation_family_main_theorem_6 D v b :=
  approximation_monotone_level (approximation_quotient_bounded_span_approximation (valuation_b_ij_bounded H hζ hb 0 1) (approximation_power (valuation_b_bounded H hζ hb) le_rfl 1) le_rfl)
    (by norm_num)

theorem valuation_b_k_bounded (k : Fin 4) : homogeneous_eval_membership_relation D w w' δ a ζ 4 fun v => extended_model D v δ b k :=
  approximation_monotone_level (approximation_quotient_bounded_span_approximation (ideal_element_valuation_approximation (special_tuple_elements_in_ideal hb _
    (List.mem_append.2 (Or.inr ((List.mem_ofFn' _ _).2 ⟨k, rfl⟩)))))
    (approximation_power (valuation_b_bounded H hζ hb) le_rfl 2) le_rfl) (by norm_num)

theorem valuation_b_bounded_bounded_span_approximation_3 : homogeneous_eval_membership_relation D w w' δ a ζ 4 fun v => def_valuation_family_main_theorem_8 D v δ b :=
  sup_of_finite_family_bounded_valuations H (fun k v => extended_model D v δ b k) (fun k => valuation_b_k_bounded H hζ hb k) (by norm_num)

theorem valuation_b_bounded_5 : homogeneous_eval_membership_relation D w w' δ a ζ 3 fun v => pair_sup D v b :=
  approximation_monotone_level (approximation_quotient_bounded_span_approximation (sup_of_finite_family_bounded_valuations H (fun (q : Fin 4 × Fin 4) v => v (pairwise_wronskian D b q.1 q.2))
    (fun (q : Fin 4 × Fin 4) => valuation_b_ij_bounded H hζ hb q.1 q.2) (by norm_num))
    (approximation_power (valuation_b_bounded H hζ hb) le_rfl 1) le_rfl) (by norm_num)

theorem valuation_b_bounded_4 : homogeneous_eval_membership_relation D w w' δ a ζ 3 fun v => cross_pair_norm D v b :=
  approximation_monotone_level (approximation_quotient_bounded_span_approximation (pred_comp_max_two H (valuation_b_ij_bounded H hζ hb 0 1) (valuation_b_ij_bounded H hζ hb 2 3) (by norm_num))
    (approximation_power (valuation_b_bounded H hζ hb) le_rfl 1) (by norm_num)) (by norm_num)

theorem valuation_b_bounded_bounded_span_approximation_4 : homogeneous_eval_membership_relation D w w' δ a ζ 2 fun v => min_pair_ratio v b :=
  approximation_monotone_level (approximation_quotient_bounded_span_approximation (pred_comp_min_two H
    (pred_comp_max_two H (valuation_b_j_bounded H hζ hb 0) (valuation_b_j_bounded H hζ hb 1) (by norm_num))
    (pred_comp_max_two H (valuation_b_j_bounded H hζ hb 2) (valuation_b_j_bounded H hζ hb 3) (by norm_num)) (by norm_num))
    (valuation_b_bounded H hζ hb) (by norm_num)) (by norm_num)

theorem valuation_b_bounded_6 : homogeneous_eval_membership_relation D w w' δ a ζ 56 fun v => term_hjnnub D v b :=
  approximation_monotone_level (approximation_quotient_bounded_span_approximation
    (pred_comp_real_scalar_mul (approximation_power (valuation_b_bounded_5 H hζ hb) (by norm_num) 3) (approximation_power (valuation_b_bounded_2 H hζ hb) (by norm_num) 1)
      (by norm_num))
    (pred_comp_real_scalar_mul (approximation_power (valuation_b_bounded_3 H hζ hb) (by norm_num) 3)
      (pred_comp_max_two H (valuation_b_bounded_2 H hζ hb) (pred_comp_real_scalar_mul valuation_coord_4_bounded (approximation_power (valuation_b_bounded_3 H hζ hb) (by norm_num) 7)
        (by norm_num)) (by norm_num)) (by norm_num)) (by norm_num)) (by norm_num)

theorem valuation_case_56_bound : homogeneous_eval_membership_relation D w w' δ a ζ 56 fun v => def_valuation_family_main_theorem_10 D v δ b :=
  approximation_monotone_level (pred_comp_max_two H
    (pred_comp_max_two H (approximation_power (pred_comp_real_scalar_mul (valuation_b_bounded_4 H hζ hb) (valuation_b_bounded_5 H hζ hb) (by norm_num)) (by norm_num) 1)
      (valuation_b_bounded_6 H hζ hb) (by norm_num))
    (approximation_piecewise (fun v => term_ajacic v b < term_qmmesj v b ^ 8)
      (valuation_comparison_transfer_lt H (valuation_b_bounded_2 H hζ hb) (approximation_power (valuation_b_bounded_3 H hζ hb) (by norm_num) 7) (by norm_num))
      (approximation_power (ideal_element_valuation_approximation (special_tuple_elements_in_ideal hb _ (by simp))) le_rfl 1) (zero_converges_to_zero le_rfl))
    (by norm_num)) (by norm_num)

theorem valuation_case_2a_bound : homogeneous_eval_membership_relation D w w' δ a ζ 2 fun v => Le_one_valuation_le_one D v δ b :=
  approximation_monotone_level (pred_comp_real_scalar_mul (valuation_b_bounded H hζ hb)
    (approximation_piecewise (fun v => v (b 0) = norm_sup v b)
      (valuation_comparison_transfer_eq H (valuation_b_j_bounded H hζ hb 0) (valuation_b_bounded H hζ hb) (by norm_num))
      (ideal_element_valuation_approximation (special_tuple_elements_in_ideal hb _ (by simp)))
      (approximation_piecewise (fun v => v (b 2) = norm_sup v b)
        (valuation_comparison_transfer_eq H (valuation_b_j_bounded H hζ hb 2) (valuation_b_bounded H hζ hb) (by norm_num))
        (ideal_element_valuation_approximation (special_tuple_elements_in_ideal hb _ (by simp))) (ideal_element_valuation_approximation (special_tuple_elements_in_ideal hb _ (by simp)))))
    le_rfl) (by norm_num)

theorem valuation_case_2b_bound : homogeneous_eval_membership_relation D w w' δ a ζ 2 fun v => sup_of_transformed_values D v δ b :=
  sup_of_finite_family_bounded_valuations H (fun k v => Le_one_valuation_le_one D v δ (four_permutations k b)) (fun k => valuation_case_2a_bound H hζ (relation_preserved_under_permutation hb k))
    (by norm_num)

theorem valuation_case_6_bound : homogeneous_eval_membership_relation D w w' δ a ζ 6 fun v => conditional_bound_or_sup D v δ b :=
  approximation_monotone_level (approximation_piecewise (fun v => def_valuation_family_main_theorem_10 D v δ b ≤ (v 2 * (term_qmmesj v b * pair_sup D v b) ^ 2) ^ 2)
    (swap_sum_components H (valuation_case_56_bound H hζ hb) (approximation_power (pred_comp_real_scalar_mul valuation_coord_2_bounded (approximation_power (pred_comp_real_scalar_mul (valuation_b_bounded_3 H hζ hb)
      (valuation_b_bounded_5 H hζ hb) (by norm_num)) (by norm_num) 1) le_rfl) (by norm_num) 1) (by norm_num))
    (pred_comp_real_scalar_mul (valuation_b_bounded_4 H hζ hb) (valuation_b_bounded_5 H hζ hb) (by norm_num)) (valuation_case_2b_bound H hζ hb)) (by norm_num)

theorem valuation_predicate_equiv_w_w_prime : def_valuation_family_main_theorem_9 D w δ b ↔ def_valuation_family_main_theorem_9 D w' δ b := by
  have e1 := valuation_comparison_transfer_lt H (valuation_b_bounded_3 H hζ hb) (one_function_approximation 1) (by norm_num)
  have hac : is_special_tuple a ζ (swap_last_two b) := relation_preserved_under_permutation hb 2
  unfold def_valuation_family_main_theorem_9
  by_cases h : term_qmmesj w b < 1
  · have h' : term_qmmesj w' b < 1 := e1.1 h
    rw [if_pos h, if_pos h']
    exact and_congr
      (valuation_comparison_transfer_lt H (valuation_b_bounded_bounded_span_approximation_2 H hζ hb) (pred_comp_real_scalar_mul (valuation_b_bounded_3 H hζ hb) (valuation_b_bounded_5 H hζ hb) (by norm_num))
        (by norm_num))
      (valuation_comparison_transfer_lt H (valuation_b_k_bounded H hζ hb 2) (pred_comp_real_scalar_mul (valuation_b_bounded_3 H hζ hb) (valuation_b_bounded_5 H hζ hb) (by norm_num))
        (by norm_num))
  · have h' : ¬ term_qmmesj w' b < 1 := fun h' => h (e1.2 h')
    rw [if_neg h, if_neg h']
    exact and_congr (valuation_comparison_transfer_eq H (valuation_b_bounded_3 H hζ hac) (one_function_approximation 1) (by norm_num))
      (and_congr (valuation_comparison_transfer_lt H (valuation_b_bounded_2 H hζ hb) (one_function_approximation 1) (by norm_num))
        (and_congr (valuation_comparison_transfer_lt H (valuation_b_bounded_4 H hζ hb) (valuation_b_bounded_5 H hζ hb) (by norm_num))
          (valuation_comparison_transfer_lt H (valuation_b_bounded_bounded_span_approximation_3 H hζ hb) (valuation_b_bounded_5 H hζ hb) (by norm_num))))

theorem pairwise_extension_property_equivalence : witt_congruence_pair w b ↔ witt_congruence_pair w' b :=
  valuation_comparison_transfer_lt H (valuation_b_bounded_2 H hζ hb) (pred_comp_real_scalar_mul valuation_coord_4_bounded (approximation_power (valuation_b_bounded_bounded_span_approximation_4 H hζ hb) (by norm_num) 7)
    (by norm_num)) (by norm_num)

end extended_valuation_family

end Rep

end main_theorem_12

open main_theorem_12

theorem main_theorem_12 : valuation_comparison_property := by
  intro K F _ _ _ _ D w w' δ a ζ hζ _ H
  have hch : ∀ q, is_special_tuple a ζ (permuted_b a ζ q) := relation_construction_satisfied
  have hR : ∀ q, def_valuation_family_main_theorem_9 D w δ (permuted_b a ζ q) ↔ def_valuation_family_main_theorem_9 D w' δ (permuted_b a ζ q) := fun q => valuation_predicate_equiv_w_w_prime H hζ (hch q)
  have hE : ∀ q, term_qmmesj w (permuted_b a ζ q) < 1 ↔ term_qmmesj w' (permuted_b a ζ q) < 1 := fun q =>
    valuation_comparison_transfer_lt H (valuation_b_bounded_3 H hζ (hch q)) (one_function_approximation 1) (by norm_num)
  have hxi : homogeneous_eval_membership_relation D w w' δ a ζ 200 fun v => case_split_max_value D v δ a ζ := by
    by_cases h1 : ∃ q, def_valuation_family_main_theorem_9 D w δ (permuted_b a ζ q)
    · have h_coeff_eq_9 : ∃ q, def_valuation_family_main_theorem_9 D w' δ (permuted_b a ζ q) := let ⟨q, hq⟩ := h1; ⟨q, (hR q).1 hq⟩
      have hc : h1.choose = h_coeff_eq_9.choose := choose_eq_of_iff_bounded_span_approximation hR h1 h_coeff_eq_9
      obtain ⟨g, hg, e1, e2⟩ := valuation_case_56_bound H hζ (hch h1.choose)
      refine ⟨g, sublist_monotone (by norm_num) hg, ?_, ?_⟩
      · show case_split_max_value D w δ a ζ = w g
        rw [case_split_max_value, dif_pos h1]; exact e1
      · show case_split_max_value D w' δ a ζ = w' g
        rw [case_split_max_value, dif_pos h_coeff_eq_9, ← hc]; exact e2
    · have h_coeff_eq_9 : ¬ ∃ q, def_valuation_family_main_theorem_9 D w' δ (permuted_b a ζ q) := fun ⟨q, hq⟩ => h1 ⟨q, (hR q).2 hq⟩
      by_cases h2 : ∃ q, term_qmmesj w (permuted_b a ζ q) < 1
      · have h2' : ∃ q, term_qmmesj w' (permuted_b a ζ q) < 1 := let ⟨q, hq⟩ := h2; ⟨q, (hE q).1 hq⟩
        have hc : h2.choose = h2'.choose := choose_eq_of_iff_bounded_span_approximation hE h2 h2'
        obtain ⟨g, hg, e1, e2⟩ := approximation_power (pred_comp_max_two H
          (pred_comp_real_scalar_mul (valuation_b_bounded_bounded_span_approximation_2 H hζ (hch h2.choose)) (valuation_b_bounded_5 H hζ relation_self_satisfied) (by norm_num))
          (approximation_power (valuation_b_k_bounded H hζ (hch h2.choose) 2) (by norm_num) 1) (by norm_num))
          (by norm_num) 1
        refine ⟨g, sublist_monotone (by norm_num) hg, ?_, ?_⟩
        · show case_split_max_value D w δ a ζ = w g
          rw [case_split_max_value, dif_neg h1, dif_pos h2]; exact e1
        · show case_split_max_value D w' δ a ζ = w' g
          rw [case_split_max_value, dif_neg h_coeff_eq_9, dif_pos h2', ← hc]; exact e2
      · have h2' : ¬ ∃ q, term_qmmesj w' (permuted_b a ζ q) < 1 := fun ⟨q, hq⟩ => h2 ⟨q, (hE q).2 hq⟩
        obtain ⟨g, hg, e1, e2⟩ := approximation_power (pred_comp_max_two H (valuation_b_bounded_5 H hζ relation_self_satisfied)
          (valuation_b_bounded_bounded_span_approximation_3 H hζ relation_self_satisfied) (by norm_num)) (by norm_num) 3
        refine ⟨g, sublist_monotone (by norm_num) hg, ?_, ?_⟩
        · show case_split_max_value D w δ a ζ = w g
          rw [case_split_max_value, dif_neg h1, dif_neg h2]; exact e1
        · show case_split_max_value D w' δ a ζ = w' g
          rw [case_split_max_value, dif_neg h_coeff_eq_9, dif_neg h2']; exact e2
  have lift_zeros_mod_nilpotent : homogeneous_eval_membership_relation D w w' δ a ζ 200 fun v => case_split_companion_value D v δ a ζ := by
    by_cases h1 : ∃ q, def_valuation_family_main_theorem_9 D w δ (permuted_b a ζ q)
    · have h_coeff_eq_9 : ∃ q, def_valuation_family_main_theorem_9 D w' δ (permuted_b a ζ q) := let ⟨q, hq⟩ := h1; ⟨q, (hR q).1 hq⟩
      have hc : h1.choose = h_coeff_eq_9.choose := choose_eq_of_iff_bounded_span_approximation hR h1 h_coeff_eq_9
      obtain ⟨g, hg, e1, e2⟩ := valuation_case_6_bound H hζ (hch h1.choose)
      refine ⟨g, sublist_monotone (by norm_num) hg, ?_, ?_⟩
      · show case_split_companion_value D w δ a ζ = w g
        rw [case_split_companion_value, dif_pos h1]; exact e1
      · show case_split_companion_value D w' δ a ζ = w' g
        rw [case_split_companion_value, dif_pos h_coeff_eq_9, ← hc]; exact e2
    · have h_coeff_eq_9 : ¬ ∃ q, def_valuation_family_main_theorem_9 D w' δ (permuted_b a ζ q) := fun ⟨q, hq⟩ => h1 ⟨q, (hR q).2 hq⟩
      by_cases h2 : ∃ q, term_qmmesj w (permuted_b a ζ q) < 1
      · have h2' : ∃ q, term_qmmesj w' (permuted_b a ζ q) < 1 := let ⟨q, hq⟩ := h2; ⟨q, (hE q).1 hq⟩
        have hc : h2.choose = h2'.choose := choose_eq_of_iff_bounded_span_approximation hE h2 h2'
        obtain ⟨g, hg, e1, e2⟩ := valuation_case_2b_bound H hζ (hch h2.choose)
        refine ⟨g, sublist_monotone (by norm_num) hg, ?_, ?_⟩
        · show case_split_companion_value D w δ a ζ = w g
          rw [case_split_companion_value, dif_neg h1, dif_pos h2]; exact e1
        · show case_split_companion_value D w' δ a ζ = w' g
          rw [case_split_companion_value, dif_neg h_coeff_eq_9, dif_pos h2', ← hc]; exact e2
      · have h2' : ¬ ∃ q, term_qmmesj w' (permuted_b a ζ q) < 1 := fun ⟨q, hq⟩ => h2 ⟨q, (hE q).2 hq⟩
        obtain ⟨g, hg, e1, e2⟩ := valuation_case_2b_bound H hζ relation_self_satisfied
        refine ⟨g, sublist_monotone (by norm_num) hg, ?_, ?_⟩
        · show case_split_companion_value D w δ a ζ = w g
          rw [case_split_companion_value, dif_neg h1, dif_neg h2]; exact e1
        · show case_split_companion_value D w' δ a ζ = w' g
          rw [case_split_companion_value, dif_neg h_coeff_eq_9, dif_neg h2']; exact e2
  have hep : homogeneous_eval_membership_relation D w w' δ a ζ 200 fun v => pair_sup D v a := approximation_monotone_level (valuation_b_bounded_5 H hζ relation_self_satisfied) (by norm_num)
  refine ⟨?_, fun q => ⟨hR q, pairwise_extension_property_equivalence H hζ (hch q), ?_⟩⟩
  · intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl
    exacts [hxi, lift_zeros_mod_nilpotent, hep]
  · intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl | rfl
    exacts [approximation_monotone_level (valuation_b_bounded_3 H hζ (hch q)) (by norm_num),
      approximation_monotone_level (valuation_b_bounded_bounded_span_approximation_4 H hζ (hch q)) (by norm_num),
      approximation_monotone_level (valuation_b_bounded_4 H hζ (hch q)) (by norm_num), approximation_monotone_level (valuation_b_bounded_2 H hζ (hch q)) (by norm_num)]

end bounded_height_framework.valuation_family_main_theorem
