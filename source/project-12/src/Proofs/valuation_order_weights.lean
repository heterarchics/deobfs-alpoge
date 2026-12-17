import Proofs.valuation_geometric_conditions

noncomputable section

namespace bounded_height_framework.valuation_geometric_conditions

open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework bounded_height_framework.valuation_dichotomy_main
open Equiv

namespace valuation_order_and_derivation_weights

theorem gamma_lt_via_norm {a b : Γ} (hb : b ≠ 0) (h : log_cubed_bound a < log_cubed_bound b) : a < b := by
  by_cases ha : a = 0
  · subst ha; exact zero_lt_iff.2 hb
  · obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
    obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
    unfold log_cubed_bound at h
    simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
    rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt]
    exact Prod.Lex.lt_iff.2 (Or.inl h)

theorem eq_of_val_eq_eq_valuation_order_and_derivation_weights {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h1 : log_cubed_bound a = log_cubed_bound b) (h2 : valuation_int_part a = valuation_int_part b) :
    a = b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  unfold log_cubed_bound at h1
  unfold valuation_int_part at h2
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at h1 h2
  have h : ofLex (Multiplicative.toAdd x) = ofLex (Multiplicative.toAdd y) := Prod.ext h1 h2
  exact congrArg _ (Multiplicative.toAdd.injective (ofLex.injective h))

theorem derivation_val_zero_of_nonneg {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex p K F D) (g : F) (h : ∀ d, 0 ≤ valuation_int_part (S.w d g)) (d : S.Dir) : valuation_int_part (S.w d g) = 0 := by
  have hsum := S.sum g
  rw [finsum_eq_sum_of_support_subset_of_finite _ (s := {d | valuation_int_part (S.w d g) ≠ 0})
    (fun x hx => hx) (S.fin g)] at hsum
  by_contra hd
  exact hd ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h i)).1 hsum d (by simpa using hd))

theorem derivation_w_add_eq_w_of_lt {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex p K F D) (d : S.Dir) {g e : F} (hg : g ≠ 0) (h : log_cubed_bound (S.base_valuation e) < log_cubed_bound (S.base_valuation g)) :
    S.w d (g + e) = S.w d g := by
  apply Valuation.map_eq_of_sub_lt
  rw [add_sub_cancel_left]
  apply gamma_lt_via_norm ((Valuation.ne_zero_iff _).2 hg)
  rw [S.size, S.size]
  exact h

theorem val_swap_commutes_with_min {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    sorted_index_map w (swap_last_two u) = swap_last_two (sorted_index_map w u) := by
  funext i
  by_cases h1 : w (u 1) < w (u 0) <;> by_cases h3 : w (u 3) < w (u 2) <;>
    fin_cases i <;> simp [sorted_index_map, swap_last_two, h1, h3, Equiv.swap_apply_def]

theorem log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent : log_cubed_bound (1 : Γ) = 0 := by
  have h : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [h]; unfold log_cubed_bound
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl

theorem one_valuation_int_part_algebraic_laws : valuation_int_part (1 : Γ) = 0 := by
  have h : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [h]; unfold valuation_int_part
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl

theorem valuation_strict_mono_under_equal_image {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h1 : valuation_int_part a = valuation_int_part b) (h : a < b) :
    log_cubed_bound a < log_cubed_bound b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  unfold log_cubed_bound
  unfold valuation_int_part at h1
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at h1 ⊢
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff] at h
  rcases h with h | ⟨-, h⟩
  · exact h
  · exact absurd h1 (ne_of_lt h)

theorem val_neg_of_lt_one_zero_secondary {a : Γ} (ha : a ≠ 0) (ho : valuation_int_part a = 0) (h : a < 1) : log_cubed_bound a < 0 := by
  have h' := valuation_strict_mono_under_equal_image ha one_ne_zero (by rw [ho, one_valuation_int_part_algebraic_laws]) h
  rwa [log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent] at h'

theorem exists_min_weight_coord {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (hm : ¬ row_op_closed_property u S) :
    ∃ i, S.base_valuation (u i) = norm_sup S.base_valuation u ∧ ∀ d, norm_sup (S.w d) u = S.w d (u i) := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.base_valuation (u i))
  have hi' : S.base_valuation (u i) = norm_sup S.base_valuation u := hi.symm
  refine ⟨i, hi', fun d => le_antisymm (Finset.sup_le fun j _ => ?_) (Finset.le_sup (f :=
    fun i => S.w d (u i)) (Finset.mem_univ i))⟩
  have hui : S.base_valuation (u i) ≠ 0 := (Valuation.ne_zero_iff _).2 (hu i)
  by_cases hj : S.base_valuation (u j) = norm_sup S.base_valuation u
  · simp only [row_op_closed_property, not_exists, not_and, not_forall, not_not] at hm
    obtain ⟨c, hc⟩ := hm i j hi'
    set q := u j / u i with hq
    have integral_valued_implies_bounded_denominator : S.base_valuation q = 1 := by
      rw [hq, map_div₀, hj, ← hi', div_self hui]
    have hc1 : S.base_valuation (algebraMap K F c) = 1 := by
      rw [← integral_valued_implies_bounded_denominator]; apply Valuation.map_eq_of_sub_lt
      rw [Valuation.map_sub_swap, integral_valued_implies_bounded_denominator]; exact hc
    have hdc : S.w d (algebraMap K F c) = 1 := by
      apply eq_of_val_eq_eq_valuation_order_and_derivation_weights _ one_ne_zero
      · rw [S.size, hc1]
      · rw [S.const, one_valuation_int_part_algebraic_laws]
      · intro h0
        have := S.size d (algebraMap K F c)
        rw [h0, hc1, log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent] at this
        rw [(Valuation.zero_iff _).1 h0, map_zero] at hc1
        exact zero_ne_one hc1
    have h_q_in_omega_set : S.w d q = 1 := by
      rw [← hdc]
      by_cases hqc : q - algebraMap K F c = 0
      · rw [sub_eq_zero.1 hqc]
      · apply Valuation.map_eq_of_sub_lt
        rw [Valuation.map_sub_swap]
        apply gamma_lt_via_norm (by rw [hdc]; exact one_ne_zero)
        rw [S.size, S.size, hc1, log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent]
        have h0 := valuation_strict_mono_under_equal_image ((Valuation.ne_zero_iff _).2 hqc) one_ne_zero
          (by rw [S.valuation_int_zero, one_valuation_int_part_algebraic_laws]) hc
        rw [Valuation.map_sub_swap]
        rwa [log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent] at h0
    have : u j = q * u i := by rw [hq, div_mul_cancel₀ _ (hu i)]
    rw [this, map_mul, h_q_in_omega_set, one_mul]
  · have hlt : S.base_valuation (u j) < S.base_valuation (u i) := by
      rw [hi']; exact lt_of_le_of_ne (Finset.le_sup (f := fun i => S.base_valuation (u i))
        (Finset.mem_univ j)) hj
    apply le_of_lt
    apply gamma_lt_via_norm ((Valuation.ne_zero_iff _).2 (hu i))
    rw [S.size, S.size]
    exact valuation_strict_mono_under_equal_image ((Valuation.ne_zero_iff _).2 (hu j)) hui (by rw [S.valuation_int_zero, S.valuation_int_zero]) hlt

theorem companion_anti_monotone {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h1 : log_cubed_bound a = log_cubed_bound b) (h : a ≤ b) :
    valuation_int_part b ≤ valuation_int_part a := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  unfold log_cubed_bound at h1
  unfold valuation_int_part
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h1 ⊢
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  rcases h with h | ⟨-, h⟩
  · exact absurd h1 (ne_of_lt h)
  · exact neg_le_neg h

theorem derivation_w_eq_max_of_le {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex p K F D) {G : F} (hG : G ≠ 0)
    (h : ∀ d, S.w d G ≤ S.base_valuation G) (d : S.Dir) : S.w d G = S.base_valuation G := by
  have kernel_nonzero_3 : ∀ d, S.w d G ≠ 0 := fun d => (Valuation.ne_zero_iff _).2 hG
  have h0 : S.base_valuation G ≠ 0 := (Valuation.ne_zero_iff _).2 hG
  have specialized_chart_implication : ∀ d, 0 ≤ valuation_int_part (S.w d G) := fun d => by
    have := companion_anti_monotone (kernel_nonzero_3 d) h0 (S.size d G) (h d)
    rwa [S.valuation_int_zero] at this
  exact eq_of_val_eq_eq_valuation_order_and_derivation_weights (kernel_nonzero_3 d) h0 (S.size d G) (by rw [derivation_val_zero_of_nonneg S G specialized_chart_implication d, S.valuation_int_zero])

theorem min_val_le_of_cover {F : Type} [Field F] (w : Valuation F Γ) (a b : Fin 4 → F)
    (h : ∀ i, ∃ j, a i = b j) : norm_sup w a ≤ norm_sup w b := by
  unfold norm_sup
  refine Finset.sup_le fun i _ => ?_
  obtain ⟨j, hj⟩ := h i
  rw [hj]
  exact Finset.le_sup (f := fun j => w (b j)) (Finset.mem_univ j)

theorem min_val_perm_invariant {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ τ : Perm (Fin 4)) : norm_sup w (u ∘ σ ∘ τ) = norm_sup w u := by
  apply le_antisymm
  · exact min_val_le_of_cover w _ _ fun i => ⟨σ (τ i), rfl⟩
  · exact min_val_le_of_cover w _ _ fun i => ⟨τ.symm (σ.symm i), by simp⟩

theorem min_val_swap_invariant {F : Type} [Field F] (w : Valuation F Γ) (u b : Fin 4 → F)
    (hb : b ∈ [u, swap_last_two u]) :
    norm_sup w (sorted_index_map w b) = norm_sup w u := by
  have hs : norm_sup w (sorted_index_map w b) = norm_sup w b := min_val_perm_invariant w b _ _
  rw [hs]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · rfl
  · apply le_antisymm
    · apply min_val_le_of_cover
      intro i
      fin_cases i <;>
        first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
    · apply min_val_le_of_cover
      intro i
      fin_cases i <;>
        first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩

theorem min_coords_equal_weight {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (hm : ¬ row_op_closed_property u S) {i j : Fin 4}
    (hi : S.base_valuation (u i) = norm_sup S.base_valuation u) (hj : S.base_valuation (u j) = norm_sup S.base_valuation u) (d : S.Dir) :
    S.w d (u j) = S.w d (u i) := by
  have hui : S.base_valuation (u i) ≠ 0 := (Valuation.ne_zero_iff _).2 (hu i)
  simp only [row_op_closed_property, not_exists, not_and, not_forall, not_not] at hm
  obtain ⟨c, hc⟩ := hm i j hi
  set q := u j / u i with hq
  have integral_valued_implies_bounded_denominator : S.base_valuation q = 1 := by
    rw [hq, map_div₀, hj, ← hi, div_self hui]
  have hc1 : S.base_valuation (algebraMap K F c) = 1 := by
    rw [← integral_valued_implies_bounded_denominator]; apply Valuation.map_eq_of_sub_lt
    rw [Valuation.map_sub_swap, integral_valued_implies_bounded_denominator]; exact hc
  have hdc : S.w d (algebraMap K F c) = 1 := by
    apply eq_of_val_eq_eq_valuation_order_and_derivation_weights _ one_ne_zero
    · rw [S.size, hc1]
    · rw [S.const, one_valuation_int_part_algebraic_laws]
    · intro h0
      have := S.size d (algebraMap K F c)
      rw [h0, hc1, log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent] at this
      rw [(Valuation.zero_iff _).1 h0, map_zero] at hc1
      exact zero_ne_one hc1
  have h_q_in_omega_set : S.w d q = 1 := by
    rw [← hdc]
    by_cases hqc : q - algebraMap K F c = 0
    · rw [sub_eq_zero.1 hqc]
    · apply Valuation.map_eq_of_sub_lt
      rw [Valuation.map_sub_swap]
      apply gamma_lt_via_norm (by rw [hdc]; exact one_ne_zero)
      rw [S.size, S.size, hc1, log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent]
      have h0 := valuation_strict_mono_under_equal_image ((Valuation.ne_zero_iff _).2 hqc) one_ne_zero
        (by rw [S.valuation_int_zero, one_valuation_int_part_algebraic_laws]) hc
      rw [Valuation.map_sub_swap]
      rwa [log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent] at h0
  have : u j = q * u i := by rw [hq, div_mul_cancel₀ _ (hu i)]
  rw [this, map_mul, h_q_in_omega_set, one_mul]

theorem dir_weight_strictly_increasing_on_val {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex p K F D) (d : S.Dir) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : S.base_valuation x < S.base_valuation y) : S.w d x < S.w d y := by
  apply gamma_lt_via_norm ((Valuation.ne_zero_iff _).2 hy)
  rw [S.size, S.size]
  exact valuation_strict_mono_under_equal_image ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)
    (by rw [S.valuation_int_zero, S.valuation_int_zero]) h

theorem valuation_sum_eq_max_when_one_attains {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {N : Γ}
    (hxy : w (x + y) < N) (h : w y = N ∨ w x = N) :
    w x = N ∧ w y = N := by
  by_contra kernel_nonzero_3
  have hd : w x ≠ w y := by
    intro heq
    rcases h with h | h
    · exact kernel_nonzero_3 ⟨heq.trans h, h⟩
    · exact kernel_nonzero_3 ⟨h, heq.symm.trans h⟩
  have hm := (Valuation.map_add_of_distinct_val _ hd) ▸ hxy
  rcases h with h | h
  · exact (lt_of_le_of_lt (le_max_right _ _) hm).ne h
  · exact (lt_of_le_of_lt (le_max_left _ _) hm).ne h

theorem dir_weight_permutation_of_quadruple {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D) {L Θ : Γ}
    (hN : def_property_L_Theta u S L Θ) (morphism_evaluation_at_points : def_upper_bound_property u S Θ) (hY : def_lower_bound_property u S Θ) (hM : ¬ row_op_closed_property u S) {b : Fin 4 → F}
    (hb : b ∈ [u, swap_last_two u]) (hmax : def_delta_applied_term D S.base_valuation S.δ0 b = def_max_delta_term D S.base_valuation S.δ0 u) (d : S.Dir)
        (h3 : S.base_valuation (sorted_index_map S.base_valuation b 3) = norm_sup S.base_valuation u) :
    sorted_index_map (S.w d) b = sorted_index_map S.base_valuation b ∨ (S.base_valuation (sorted_index_map S.base_valuation b 0) = S.base_valuation (sorted_index_map S.base_valuation b 1) ∧
      S.w d (sorted_index_map S.base_valuation b 1) < S.w d (sorted_index_map S.base_valuation b 0) ∧
      sorted_index_map (S.w d) b = sorted_index_map S.base_valuation b ∘ (Equiv.swap (0 : Fin 4) 1 : Perm (Fin 4))) := by
  have hnb : ∀ k, b k ≠ 0 := by
    intro k
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact hu.ne k
    · rw [List.mem_singleton.1 h]; fin_cases k <;> simp [swap_last_two, hu.ne]
  have height_zero_one_bound : S.base_valuation (u 0 + u 1) < norm_sup S.base_valuation u := hN.2.2.2.2.2.1.2.1
  have h_g3_fixed : S.base_valuation (b 3) = norm_sup S.base_valuation u ∨ S.base_valuation (b 2) = norm_sup S.base_valuation u := by
    unfold sorted_index_map at h3
    by_cases h1 : S.base_valuation (b 1) < S.base_valuation (b 0) <;> by_cases h2 : S.base_valuation (b 3) < S.base_valuation (b 2) <;>
      simp [h1, h2, Equiv.swap_apply_def] at h3 <;> tauto
  have key : S.base_valuation (b 2) = S.base_valuation (b 3) ∧ S.w d (b 2) = S.w d (b 3) := by
    rcases List.mem_cons.1 hb with h | h
    · rw [h] at h_g3_fixed ⊢
      have hsum : u 2 + u 3 = -(u 0 + u 1) := by
        have := hu.eq
        rw [Fin.sum_univ_four] at this
        linear_combination this
      obtain ⟨h2, h3⟩ := valuation_sum_eq_max_when_one_attains S.base_valuation
        (by rw [hsum, Valuation.map_neg]; exact height_zero_one_bound) h_g3_fixed
      exact ⟨h2.trans h3.symm, (min_coords_equal_weight S u hu.ne hM h2 h3 d).symm⟩
    · rw [List.mem_singleton.1 h] at h_g3_fixed ⊢
      have h_iterate_bound_2 : S.base_valuation (u 1) = norm_sup S.base_valuation u ∨ S.base_valuation (u 0) = norm_sup S.base_valuation u := h_g3_fixed
      obtain ⟨h0, h1⟩ := valuation_sum_eq_max_when_one_attains S.base_valuation height_zero_one_bound h_iterate_bound_2
      exact ⟨h0.trans h1.symm, (min_coords_equal_weight S u hu.ne hM h0 h1 d).symm⟩
  have norm_inv_two_complex_le_one : ¬ S.base_valuation (b 3) < S.base_valuation (b 2) := by rw [key.1]; exact lt_irrefl _
  have modular_difference_expression_derivative : ¬ S.w d (b 3) < S.w d (b 2) := by rw [key.2]; exact lt_irrefl _
  by_cases hA : S.base_valuation (b 1) < S.base_valuation (b 0)
  · left
    unfold sorted_index_map
    simp only [hA, dir_weight_strictly_increasing_on_val S d (hnb 1) (hnb 0) hA, norm_inv_two_complex_le_one, modular_difference_expression_derivative, ↓reduceIte]
  · by_cases hB : S.base_valuation (b 0) < S.base_valuation (b 1)
    · left
      unfold sorted_index_map
      simp only [hA, lt_asymm (dir_weight_strictly_increasing_on_val S d (hnb 0) (hnb 1) hB), norm_inv_two_complex_le_one, modular_difference_expression_derivative, ↓reduceIte]
    · have h_hecke_relation_exists : S.base_valuation (b 0) = S.base_valuation (b 1) := le_antisymm (not_lt.1 hA) (not_lt.1 hB)
      by_cases h_val_nonneg : S.w d (b 1) < S.w d (b 0)
      · right
        unfold sorted_index_map
        simp only [hA, h_val_nonneg, norm_inv_two_complex_le_one, modular_difference_expression_derivative, ↓reduceIte, Equiv.Perm.coe_one, Function.comp_id,
          Function.comp_apply, id, and_true]
        exact h_hecke_relation_exists
      · left
        unfold sorted_index_map
        simp only [hA, h_val_nonneg, norm_inv_two_complex_le_one, modular_difference_expression_derivative, ↓reduceIte]

theorem dir_weight_fourth_power_shift {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex p K F D) (d : S.Dir) (x Y covering_property_fast_growing_bounds_algebraic : F) (hx : x ≠ 0) (log_height_nonneg_2 : covering_property_fast_growing_bounds_algebraic ≠ 0)
    (h : log_cubed_bound (S.base_valuation (Y - covering_property_fast_growing_bounds_algebraic)) < log_cubed_bound (S.base_valuation covering_property_fast_growing_bounds_algebraic)) : S.w d (x * Y ^ 4) = S.w d (x * covering_property_fast_growing_bounds_algebraic ^ 4) := by
  by_cases h0 : Y - covering_property_fast_growing_bounds_algebraic = 0
  · rw [sub_eq_zero.1 h0]
  have h_v_mul_inv_v_eq : S.base_valuation covering_property_fast_growing_bounds_algebraic ≠ 0 := (Valuation.ne_zero_iff _).2 log_height_nonneg_2
  have hlt : S.base_valuation (Y - covering_property_fast_growing_bounds_algebraic) < S.base_valuation covering_property_fast_growing_bounds_algebraic := gamma_lt_via_norm h_v_mul_inv_v_eq h
  have hY : S.base_valuation Y = S.base_valuation covering_property_fast_growing_bounds_algebraic := Valuation.map_eq_of_sub_lt _ hlt
  have prime_le_pb : S.base_valuation (Y ^ 3 + Y ^ 2 * covering_property_fast_growing_bounds_algebraic + Y * covering_property_fast_growing_bounds_algebraic ^ 2 + covering_property_fast_growing_bounds_algebraic ^ 3) ≤ S.base_valuation covering_property_fast_growing_bounds_algebraic ^ 3 := by
    refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_ <;>
      simp only [map_mul, map_pow, hY] <;>
      first
        | exact le_rfl
        | exact le_of_eq (pow_succ _ 2).symm
        | exact le_of_eq (pow_succ' _ 2).symm
  have he : x * Y ^ 4 =
      x * covering_property_fast_growing_bounds_algebraic ^ 4 + x * ((Y - covering_property_fast_growing_bounds_algebraic) * (Y ^ 3 + Y ^ 2 * covering_property_fast_growing_bounds_algebraic + Y * covering_property_fast_growing_bounds_algebraic ^ 2 + covering_property_fast_growing_bounds_algebraic ^ 3)) := by
    ring
  rw [he]
  have hg : x * covering_property_fast_growing_bounds_algebraic ^ 4 ≠ 0 := mul_ne_zero hx (pow_ne_zero 4 log_height_nonneg_2)
  by_cases he0 : x * ((Y - covering_property_fast_growing_bounds_algebraic) * (Y ^ 3 + Y ^ 2 * covering_property_fast_growing_bounds_algebraic + Y * covering_property_fast_growing_bounds_algebraic ^ 2 + covering_property_fast_growing_bounds_algebraic ^ 3)) = 0
  · rw [he0, add_zero]
  apply derivation_w_add_eq_w_of_lt S d hg
  apply valuation_strict_mono_under_equal_image ((Valuation.ne_zero_iff _).2 he0) ((Valuation.ne_zero_iff _).2 hg)
    (by rw [S.valuation_int_zero, S.valuation_int_zero])
  rw [map_mul, map_mul, map_mul, map_pow]
  have hx0 : 0 < S.base_valuation x := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx)
  apply mul_lt_mul_of_pos_left _ hx0
  calc S.base_valuation (Y - covering_property_fast_growing_bounds_algebraic) * S.base_valuation (Y ^ 3 + Y ^ 2 * covering_property_fast_growing_bounds_algebraic + Y * covering_property_fast_growing_bounds_algebraic ^ 2 + covering_property_fast_growing_bounds_algebraic ^ 3)
        ≤ S.base_valuation (Y - covering_property_fast_growing_bounds_algebraic) * S.base_valuation covering_property_fast_growing_bounds_algebraic ^ 3 := by gcongr
    _ < S.base_valuation covering_property_fast_growing_bounds_algebraic * S.base_valuation covering_property_fast_growing_bounds_algebraic ^ 3 := mul_lt_mul_of_pos_right hlt (pow_pos (zero_lt_iff.2 h_v_mul_inv_v_eq) 3)
    _ = S.base_valuation covering_property_fast_growing_bounds_algebraic ^ 4 := (pow_succ' _ 3).symm


theorem mul_valuation_order_and_derivation_weights {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : log_cubed_bound (a * b) = log_cubed_bound a + log_cubed_bound b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  unfold log_cubed_bound
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl

theorem inv_valuation_order_and_derivation_weights {a : Γ} (ha : a ≠ 0) : log_cubed_bound a⁻¹ = -log_cubed_bound a := by
  have h := mul_valuation_order_and_derivation_weights ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent] at h
  linarith

theorem div_valuation_order_and_derivation_weights {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : log_cubed_bound (a / b) = log_cubed_bound a - log_cubed_bound b := by
  rw [div_eq_mul_inv, mul_valuation_order_and_derivation_weights ha (inv_ne_zero hb), inv_valuation_order_and_derivation_weights hb]
  ring

theorem pow_valuation_order_and_derivation_weights {a : Γ} (ha : a ≠ 0) (n : ℕ) : log_cubed_bound (a ^ n) = n * log_cubed_bound a := by
  induction n with
  | zero => simp [log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent]
  | succ n ih =>
    rw [pow_succ, mul_valuation_order_and_derivation_weights (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem mul_zero_valuation_order_and_derivation_weights {a b : Γ} (ha : valuation_int_part a = 0) (hb : valuation_int_part b = 0) : valuation_int_part (a * b) = 0 := by
  by_cases h0 : a = 0
  · rw [h0, zero_mul]; exact ha ▸ h0 ▸ rfl
  by_cases h1 : b = 0
  · rw [h1, mul_zero]; exact hb ▸ h1 ▸ rfl
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 h0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 h1
  rw [← WithZero.coe_mul]
  unfold valuation_int_part at ha hb ⊢
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at ha hb ⊢
  show -((ofLex (Multiplicative.toAdd x)).2 + (ofLex (Multiplicative.toAdd y)).2) = 0
  linarith

theorem inv_zero_valuation_order_and_derivation_weights {a : Γ} (ha : valuation_int_part a = 0) : valuation_int_part a⁻¹ = 0 := by
  by_cases h0 : a = 0
  · rw [h0, inv_zero]; exact ha ▸ h0 ▸ rfl
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 h0
  rw [← WithZero.coe_inv]
  unfold valuation_int_part at ha ⊢
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at ha ⊢
  show -(-(ofLex (Multiplicative.toAdd x)).2) = 0
  linarith

theorem div_zero_valuation_order_and_derivation_weights {a b : Γ} (ha : valuation_int_part a = 0) (hb : valuation_int_part b = 0) : valuation_int_part (a / b) = 0 := by
  rw [div_eq_mul_inv]; exact mul_zero_valuation_order_and_derivation_weights ha (inv_zero_valuation_order_and_derivation_weights hb)

theorem pow_zero_valuation_order_and_derivation_weights {a : Γ} (ha : valuation_int_part a = 0) (n : ℕ) : valuation_int_part (a ^ n) = 0 := by
  induction n with
  | zero => simpa using one_valuation_int_part_algebraic_laws
  | succ n ih => rw [pow_succ]; exact mul_zero_valuation_order_and_derivation_weights ih ha

theorem order_equiv_le {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h_base_change_neg : valuation_int_part a = 0) (h_approximation_4 : valuation_int_part b = 0) :
    a ≤ b ↔ log_cubed_bound a ≤ log_cubed_bound b := by
  constructor
  · intro h
    rcases eq_or_lt_of_le h with h | h
    · rw [h]
    · exact le_of_lt (valuation_strict_mono_under_equal_image ha hb (h_base_change_neg.trans h_approximation_4.symm) h)
  · intro h
    by_contra h'
    have := valuation_strict_mono_under_equal_image hb ha (h_approximation_4.trans h_base_change_neg.symm) (not_le.1 h')
    linarith

theorem order_equiv_lt {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h_base_change_neg : valuation_int_part a = 0) (h_approximation_4 : valuation_int_part b = 0) :
    a < b ↔ log_cubed_bound a < log_cubed_bound b := by
  rw [← not_le, ← not_le, order_equiv_le hb ha h_approximation_4 h_base_change_neg]

theorem minus_delta0_expansion {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (intermediate_field_witness δ0 : F → F) (φ c : F) (a : Fin 4 → F) (h0 : a 0 ≠ 0) (h1 : a 1 ≠ 0) (h3 : a 3 ≠ 0)
    (hl : lam D a ≠ 0) (h2 : (2 : F) ≠ 0) :
    linear_expression D intermediate_field_witness a c - linear_expression D δ0 a c =
      (intermediate_field_witness (ratio_over_lam D a) - δ0 (ratio_over_lam D a) - φ * D (ratio_over_lam D a)) -
      (intermediate_field_witness (a 1 / a 3) - δ0 (a 1 / a 3) - φ * D (a 1 / a 3)) / (a 1 / a 3) *
        (D (ratio_over_lam D a) / lam D a) +
      c * ratio_over_lam D a * ((intermediate_field_witness (a 0 / a 1) - δ0 (a 0 / a 1) - φ * D (a 0 / a 1)) / (a 0 / a 1) -
        (intermediate_field_witness (a 1 / a 3) - δ0 (a 1 / a 3) - φ * D (a 1 / a 3)) / (a 1 / a 3) * ratio_over_lam D a) := by
  have hg : a 0 / a 1 ≠ 0 := div_ne_zero h0 h1
  have hh : a 1 / a 3 ≠ 0 := div_ne_zero h1 h3
  have hT : D (a 0 / a 1) = ratio_over_lam D a * lam D a * (a 0 / a 1) := by
    unfold ratio_over_lam; rw [div_mul_cancel₀ _ hl]; unfold derivative_ratio_valuation_dichotomy_main; field_simp
  have hL : D (a 1 / a 3) = lam D a * (a 1 / a 3) := by
    unfold lam derivative_ratio_valuation_dichotomy_main; field_simp
  unfold linear_expression delta_ratio_over_lam delta_symbol_half symbol
  rw [hT, hL]
  generalize D (ratio_over_lam D a) = X at *
  generalize ratio_over_lam D a = T at *
  generalize lam D a = l at *
  generalize a 0 / a 1 = g at *
  generalize a 1 / a 3 = h at *
  field_simp
  ring

theorem difference_valuation_bound_valuation_order_and_derivation_weights {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (intermediate_field_witness δ0 : F → F) (φ c : F) (a : Fin 4 → F) (h0 : a 0 ≠ 0) (h1 : a 1 ≠ 0)
    (h3 : a 3 ≠ 0) (h2 : (2 : F) ≠ 0) (he : ∀ g, w (intermediate_field_witness g - δ0 g - φ * D g) ≤ w 2 * w g)
    (hc : w c ≤ 1) (ht : w (ratio_over_lam D a) ≤ 1) :
    w (linear_expression D intermediate_field_witness a c - linear_expression D δ0 a c) ≤ w 2 * max (w (ratio_over_lam D a)) (w (D (ratio_over_lam D a) / lam D a)) := by
  by_cases hl : lam D a = 0
  · have hT : ratio_over_lam D a = 0 := by unfold ratio_over_lam; rw [hl, div_zero]
    have hd : linear_expression D intermediate_field_witness a c - linear_expression D δ0 a c = intermediate_field_witness 0 - δ0 0 - φ * D 0 := by
      unfold linear_expression; rw [hT, hl]; simp
    rw [hd]
    refine le_trans (he 0) ?_
    rw [map_zero, mul_zero]
    exact zero_le
  rw [minus_delta0_expansion D intermediate_field_witness δ0 φ c a h0 h1 h3 hl h2]
  have hE : ∀ g, g ≠ 0 → w ((intermediate_field_witness g - δ0 g - φ * D g) / g) ≤ w 2 := by
    intro g hg
    have hw : w g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
    rw [map_div₀, div_eq_mul_inv]
    calc w (intermediate_field_witness g - δ0 g - φ * D g) * (w g)⁻¹ ≤ w 2 * w g * (w g)⁻¹ :=
          mul_le_mul' (he g) le_rfl
      _ = w 2 := mul_inv_cancel_right₀ hw _
  have span_eps_eq_span_h := hE _ (div_ne_zero h1 h3)
  have h_eval_factorization := hE _ (div_ne_zero h0 h1)
  set M := max (w (ratio_over_lam D a)) (w (D (ratio_over_lam D a) / lam D a)) with hM
  have alt_path_symplectic : w (ratio_over_lam D a) ≤ M := le_max_left _ _
  have le_maximal : w (D (ratio_over_lam D a) / lam D a) ≤ M := le_max_right _ _
  apply Valuation.map_add_le
  · apply Valuation.map_sub_le
    · exact le_trans (he _) (mul_le_mul' le_rfl alt_path_symplectic)
    · rw [map_mul]; exact mul_le_mul' span_eps_eq_span_h le_maximal
  · have opaque_X_property_from_group_data : w ((intermediate_field_witness (a 0 / a 1) - δ0 (a 0 / a 1) - φ * D (a 0 / a 1)) / (a 0 / a 1) -
        (intermediate_field_witness (a 1 / a 3) - δ0 (a 1 / a 3) - φ * D (a 1 / a 3)) / (a 1 / a 3) * ratio_over_lam D a) ≤ w 2 := by
      apply Valuation.map_sub_le _ h_eval_factorization
      rw [map_mul]
      calc _ ≤ w 2 * 1 := mul_le_mul' span_eps_eq_span_h ht
        _ = w 2 := mul_one _
    rw [map_mul, map_mul]
    calc w c * w (ratio_over_lam D a) * _ ≤ 1 * M * w 2 := mul_le_mul' (mul_le_mul' hc alt_path_symplectic) opaque_X_property_from_group_data
      _ = w 2 * M := by rw [one_mul, mul_comm]

theorem valuation_of_transformed_first_le_second {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w (sorted_index_map w b 0) ≤ w (sorted_index_map w b 1) := by
  unfold sorted_index_map
  split_ifs with h1 h2 <;> simp [Equiv.swap_apply_def] <;>
    first | exact le_of_lt h1 | exact not_lt.1 h1

theorem transformed_components_two_three_sum {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    sorted_index_map w b 2 + sorted_index_map w b 3 = b 2 + b 3 := by
  unfold sorted_index_map
  split_ifs <;> simp [Equiv.swap_apply_def] <;> ring

theorem derivation_valuation_inequality_with_direction {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D) {L Θ : Γ}
    (hN : def_property_L_Theta u S L Θ) (morphism_evaluation_at_points : def_upper_bound_property u S Θ) (hY : def_lower_bound_property u S Θ) (hM : ¬ row_op_closed_property u S) {b : Fin 4 → F}
    (hb : b ∈ [u, swap_last_two u]) (hmax : def_delta_applied_term D S.base_valuation S.δ0 b = def_max_delta_term D S.base_valuation S.δ0 u) (d : S.Dir)
        (h3 : S.base_valuation (sorted_index_map S.base_valuation b 3) = norm_sup S.base_valuation u) (hz : def_case_split_term D S.base_valuation u = def_weighted_product_term D S.base_valuation (sorted_index_map S.base_valuation b))
    (ht : S.base_valuation (ratio_over_lam D (sorted_index_map S.base_valuation b)) ≤ 1) (c : F) (hc : c = 0 ∨ c = 1 / 7) (kernel_nonzero_3 : linear_expression D (S.δ d)
        (sorted_index_map S.base_valuation b) c ≠ linear_expression D S.δ0 (sorted_index_map S.base_valuation b) c) :
    log_cubed_bound (S.base_valuation (linear_expression D (S.δ d) (sorted_index_map S.base_valuation b) c - linear_expression D S.δ0 (sorted_index_map S.base_valuation b) c)) <
      log_cubed_bound (S.base_valuation (linear_expression D S.δ0 (sorted_index_map S.base_valuation b)
                       (if S.base_valuation (sorted_index_map S.base_valuation b 0) < S.base_valuation (sorted_index_map S.base_valuation b 1) then 1 / 7 else 0))) := by
  have hb' : ∀ i, b i ≠ 0 := by
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact hu.ne
    · rw [List.mem_singleton.1 h]; intro i; fin_cases i <;> simp [swap_last_two, hu.ne]
  have hbs : S.base_valuation (b 2 + b 3) = S.base_valuation (u 0 + u 1) := by
    rcases List.mem_cons.1 hb with h | h
    · have h4 := hu.eq
      rw [Fin.sum_univ_four] at h4
      have : u 2 + u 3 = -(u 0 + u 1) := by linear_combination h4
      rw [h, this, Valuation.map_neg]
    · rw [List.mem_singleton.1 h]; simp [swap_last_two]
  have sorted_index_id := transformed_components_two_three_sum S.base_valuation b
  have height_zero_one_bound := valuation_of_transformed_first_le_second S.base_valuation b
  have h_norm_convergence : norm_sup S.base_valuation (sorted_index_map S.base_valuation b) = S.base_valuation (sorted_index_map S.base_valuation b 3) := (min_val_swap_invariant S.base_valuation u b hb).trans h3.symm
  obtain ⟨-, aeval_homogeneous_scaling_span_integrality_transcendence, one_le_h, h_coeff_vanishes_4⟩ := hN.2.2.2.2.2.1
  have h_level2_nonvanishing : single_map_equivalence_data D S.base_valuation S.δ0 (sorted_index_map S.base_valuation b) Θ := by
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact one_le_h
    · rw [List.mem_singleton.1 h, val_swap_commutes_with_min]; exact h_coeff_vanishes_4
  have mem_inf_left : S.base_valuation 2 ^ 4 * Θ ^ 2 ≤ def_delta_weighted_term D S.base_valuation S.δ0 (sorted_index_map S.base_valuation b) := by
    have := hY.1; rw [← hmax] at this; exact this
  have z_l_product_formula : def_weighted_product_term D S.base_valuation (sorted_index_map S.base_valuation b) ≤ S.base_valuation 2 ^ 4 * Θ ^ 2 := by rw [← hz]; exact morphism_evaluation_at_points.1
  obtain ⟨φ, hφ⟩ := S.compat d
  simp only [Nat.cast_ofNat] at hφ
  have exists_lift_with_decomposition : S.base_valuation 2 < 1 := by have := S.small; simpa using this
  have h_9 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have hθ := hN.2.2.1
  have h_n_component := hN.2.2.2.1
  have h_theta_bound_2 := hN.2.2.2.2.1
  set a := sorted_index_map S.base_valuation b with a_norm_sq
  have ha : ∀ i, a i ≠ 0 := fun i => hb' _
  obtain ⟨-, -, hc3, -, -⟩ := h_level2_nonvanishing h_norm_convergence.symm
  have h13 : S.base_valuation (a 1) ≤ S.base_valuation (a 3) := by
    rw [← h_norm_convergence]; exact Finset.le_sup (f := fun i => S.base_valuation (a i)) (Finset.mem_univ 1)
  have pow_two_le_three : S.base_valuation (a 2) = S.base_valuation (a 3) := by
    have hs : S.base_valuation (a 2 + a 3) < S.base_valuation (a 3) := by rw [sorted_index_id, hbs, h3]; exact aeval_homogeneous_scaling_span_integrality_transcendence
    have he : a 2 = (a 2 + a 3) - a 3 := by ring
    conv_lhs => rw [he]
    exact Valuation.map_sub_eq_of_lt_right _ hs
  have delta_index_eq_one : S.base_valuation (3 : F) = 1 := by
    rw [show (3 : F) = 1 + 2 by norm_num]; exact Valuation.map_one_add_of_lt _ exists_lift_with_decomposition
  have delta_eq_one_2 : S.base_valuation (7 : F) = 1 := by
    rw [show (7 : F) = 1 + 2 * 3 by norm_num]
    apply Valuation.map_one_add_of_lt
    rw [map_mul, delta_index_eq_one, mul_one]; exact exists_lift_with_decomposition
  have h_aeval_eq_submodule : S.base_valuation c ≤ 1 := by
    rcases hc with h | h <;> rw [h]
    · simp
    · rw [map_div₀, map_one, delta_eq_one_2, div_one]
  have he : ∀ g, S.base_valuation (S.δ d g - S.δ0 g - φ * D g) ≤ S.base_valuation 2 * S.base_valuation g := hφ
  have hB := difference_valuation_bound_valuation_order_and_derivation_weights D S.base_valuation (S.δ d) S.δ0 φ c a (ha 0) (ha 1) (ha 3) h_9 he h_aeval_eq_submodule ht
  set c' : F := if S.base_valuation (a 0) < S.base_valuation (a 1) then 1 / 7 else 1 with hc'
  have h_ratio_bound : S.base_valuation c' ≤ 1 := by
    rw [hc']; split_ifs
    · rw [map_div₀, map_one, delta_eq_one_2, div_one]
    · rw [map_one]
  have hQ : S.base_valuation (D (ratio_over_lam D a) / lam D a) ≤ max (S.base_valuation (elliptic_curve_x_map D a c')) (S.base_valuation (ratio_over_lam D a)) := by
    have hq : D (ratio_over_lam D a) / lam D a = elliptic_curve_x_map D a c' - ratio_over_lam D a - c' * ratio_over_lam D a ^ 2 := by unfold elliptic_curve_x_map; ring
    rw [hq]
    apply Valuation.map_sub_le _ (Valuation.map_sub_le _ (le_max_left _ _) (le_max_right _ _))
    rw [map_mul, map_pow, pow_two]
    calc S.base_valuation c' * (S.base_valuation (ratio_over_lam D a) * S.base_valuation (ratio_over_lam D a)) ≤ 1 * (S.base_valuation (ratio_over_lam D a) * 1) :=
          mul_le_mul' h_ratio_bound (mul_le_mul' le_rfl ht)
      _ = S.base_valuation (ratio_over_lam D a) := by rw [one_mul, mul_one]
      _ ≤ _ := le_max_right _ _

  set c0 : F := if S.base_valuation (a 0) < S.base_valuation (a 1) then 1 / 7 else 0 with hc0
  have h_delta_bound_9 : S.base_valuation 2 ^ 4 * Θ ^ 2 ≤
      S.base_valuation (a 0) * S.base_valuation (a 1) * S.base_valuation (linear_expression D S.δ0 a c0) ^ 4 / S.base_valuation (a 3) ^ 2 := by
    have := mem_inf_left; unfold def_delta_weighted_term at this; rw [h_norm_convergence, map_mul, map_mul, map_pow] at this; exact this
  have h_kronecker_ne_zero_3 : S.base_valuation 2 ≠ 0 := (Valuation.ne_zero_iff _).2 h_9
  have hwa : ∀ i, S.base_valuation (a i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (ha i)
  have h_y_coord_ne_zero : linear_expression D S.δ0 a c0 ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_pow (by norm_num), mul_zero, zero_div] at h_delta_bound_9
    exact mul_ne_zero (pow_ne_zero _ h_kronecker_ne_zero_3) (pow_ne_zero _ hθ) (le_antisymm h_delta_bound_9 zero_le)
  have hwy : S.base_valuation (linear_expression D S.δ0 a c0) ≠ 0 := (Valuation.ne_zero_iff _).2 h_y_coord_ne_zero
  have h_residual := (order_equiv_le (by simp [h_kronecker_ne_zero_3, hθ]) (by simp [hwa, hwy])
    (mul_zero_valuation_order_and_derivation_weights (pow_zero_valuation_order_and_derivation_weights (S.valuation_int_zero _) _) (pow_zero_valuation_order_and_derivation_weights h_n_component _))
    (div_zero_valuation_order_and_derivation_weights (mul_zero_valuation_order_and_derivation_weights (mul_zero_valuation_order_and_derivation_weights (S.valuation_int_zero _) (S.valuation_int_zero _))
      (pow_zero_valuation_order_and_derivation_weights (S.valuation_int_zero _) _)) (pow_zero_valuation_order_and_derivation_weights (S.valuation_int_zero _) _))).1 h_delta_bound_9
  rw [mul_valuation_order_and_derivation_weights (pow_ne_zero _ h_kronecker_ne_zero_3) (pow_ne_zero _ hθ), pow_valuation_order_and_derivation_weights h_kronecker_ne_zero_3,
    pow_valuation_order_and_derivation_weights hθ, div_valuation_order_and_derivation_weights (by simp [hwa, hwy]) (pow_ne_zero _ (hwa 3)),
    mul_valuation_order_and_derivation_weights (by simp [hwa]) (pow_ne_zero _ hwy), mul_valuation_order_and_derivation_weights (hwa 0) (hwa 1),
    pow_valuation_order_and_derivation_weights hwy, pow_valuation_order_and_derivation_weights (hwa 3)] at h_residual
  have height_of_pair_u_one : log_cubed_bound (S.base_valuation 2) < 0 := by
    have := (order_equiv_lt h_kronecker_ne_zero_3 one_ne_zero (S.valuation_int_zero _) one_valuation_int_part_algebraic_laws).1 exists_lift_with_decomposition
    rwa [log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent] at this
  have h_obtained_3 : log_cubed_bound Θ < 0 := val_neg_of_lt_one_zero_secondary hθ h_n_component h_theta_bound_2
  have coeff_bilinear_bound : log_cubed_bound (S.base_valuation (a 0)) ≤ log_cubed_bound (S.base_valuation (a 1)) :=
    (order_equiv_le (hwa 0) (hwa 1) (S.valuation_int_zero _) (S.valuation_int_zero _)).1 height_zero_one_bound
  have h_a_le_iterated_g : log_cubed_bound (S.base_valuation (a 1)) ≤ log_cubed_bound (S.base_valuation (a 3)) :=
    (order_equiv_le (hwa 1) (hwa 3) (S.valuation_int_zero _) (S.valuation_int_zero _)).1 h13
  have hK2 : S.base_valuation 2 * S.base_valuation (elliptic_curve_x_map D a c') < S.base_valuation (linear_expression D S.δ0 a c0) := by
    by_cases norm_nonneg_z : elliptic_curve_x_map D a c' = 0
    · rw [norm_nonneg_z, map_zero, mul_zero]; exact zero_lt_iff.2 hwy
    have hwz : S.base_valuation (elliptic_curve_x_map D a c') ≠ 0 := (Valuation.ne_zero_iff _).2 norm_nonneg_z
    have hZ' : S.base_valuation (a 0) * S.base_valuation (a 1) * S.base_valuation (a 3) * S.base_valuation (elliptic_curve_x_map D a c') ^ 4 / S.base_valuation (a 3) ^ 3 ≤
        S.base_valuation 2 ^ 4 * Θ ^ 2 := by
      have := z_l_product_formula; unfold def_weighted_product_term at this
      rw [map_div₀, map_mul, map_mul, map_mul, map_pow, map_pow, pow_two_le_three] at this
      exact this
    have h_sigma_3 := (order_equiv_le (by simp [hwa, hwz])
      (mul_ne_zero (pow_ne_zero _ h_kronecker_ne_zero_3) (pow_ne_zero _ hθ))
      (div_zero_valuation_order_and_derivation_weights (mul_zero_valuation_order_and_derivation_weights (mul_zero_valuation_order_and_derivation_weights (mul_zero_valuation_order_and_derivation_weights (S.valuation_int_zero _)
        (S.valuation_int_zero _)) (S.valuation_int_zero _)) (pow_zero_valuation_order_and_derivation_weights (S.valuation_int_zero _) _)) (pow_zero_valuation_order_and_derivation_weights (S.valuation_int_zero _) _))
      (mul_zero_valuation_order_and_derivation_weights (pow_zero_valuation_order_and_derivation_weights (S.valuation_int_zero _) _)
        (pow_zero_valuation_order_and_derivation_weights h_n_component _))).1 hZ'
    rw [div_valuation_order_and_derivation_weights (by simp [hwa, hwz]) (pow_ne_zero _ (hwa 3)),
      mul_valuation_order_and_derivation_weights (by simp [hwa]) (pow_ne_zero _ hwz),
      mul_valuation_order_and_derivation_weights (by simp [hwa]) (hwa 3), mul_valuation_order_and_derivation_weights (hwa 0) (hwa 1),
      pow_valuation_order_and_derivation_weights hwz, pow_valuation_order_and_derivation_weights (hwa 3),
      mul_valuation_order_and_derivation_weights (pow_ne_zero _ h_kronecker_ne_zero_3) (pow_ne_zero _ hθ),
      pow_valuation_order_and_derivation_weights h_kronecker_ne_zero_3, pow_valuation_order_and_derivation_weights hθ] at h_sigma_3
    rw [order_equiv_lt (mul_ne_zero h_kronecker_ne_zero_3 hwz) hwy (mul_zero_valuation_order_and_derivation_weights (S.valuation_int_zero _) (S.valuation_int_zero _))
      (S.valuation_int_zero _), mul_valuation_order_and_derivation_weights h_kronecker_ne_zero_3 hwz]
    push_cast at h_residual h_sigma_3
    nlinarith
  have hK1 : S.base_valuation 2 * S.base_valuation (ratio_over_lam D a) < S.base_valuation (linear_expression D S.δ0 a c0) := by
    by_cases height_of_finite_family_nonneg : ratio_over_lam D a = 0
    · rw [height_of_finite_family_nonneg, map_zero, mul_zero]; exact zero_lt_iff.2 hwy
    have hwt : S.base_valuation (ratio_over_lam D a) ≠ 0 := (Valuation.ne_zero_iff _).2 height_of_finite_family_nonneg
    have valuation_subring_integral_2 : log_cubed_bound (S.base_valuation (ratio_over_lam D a)) ≤ 0 := by
      have := (order_equiv_le hwt one_ne_zero (S.valuation_int_zero _) one_valuation_int_part_algebraic_laws).1 ht
      rwa [log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent] at this
    rw [map_mul, map_div₀, map_pow, map_div₀] at hc3
    have hL : log_cubed_bound (S.base_valuation (a 0) / S.base_valuation (a 1) * S.base_valuation (ratio_over_lam D a) ^ 7) =
        log_cubed_bound (S.base_valuation (a 0)) - log_cubed_bound (S.base_valuation (a 1)) + 7 * log_cubed_bound (S.base_valuation (ratio_over_lam D a)) := by
      rw [mul_valuation_order_and_derivation_weights (div_ne_zero (hwa 0) (hwa 1)) (pow_ne_zero _ hwt),
        div_valuation_order_and_derivation_weights (hwa 0) (hwa 1), pow_valuation_order_and_derivation_weights hwt]
      push_cast; ring
    have h_degree_bound_19 : valuation_int_part (S.base_valuation (a 0) / S.base_valuation (a 1) * S.base_valuation (ratio_over_lam D a) ^ 7) = 0 :=
      mul_zero_valuation_order_and_derivation_weights (div_zero_valuation_order_and_derivation_weights (S.valuation_int_zero _) (S.valuation_int_zero _)) (pow_zero_valuation_order_and_derivation_weights (S.valuation_int_zero _) _)
    have scaled_bound_lower : S.base_valuation (a 0) / S.base_valuation (a 1) * S.base_valuation (ratio_over_lam D a) ^ 7 ≠ 0 :=
      mul_ne_zero (div_ne_zero (hwa 0) (hwa 1)) (pow_ne_zero _ hwt)
    have p_j_eq_two_false : log_cubed_bound (S.base_valuation (a 0)) - log_cubed_bound (S.base_valuation (a 1)) + 7 * log_cubed_bound (S.base_valuation (ratio_over_lam D a)) ≤
        7 * log_cubed_bound (S.base_valuation 2) + 4 * log_cubed_bound Θ - 3 * (log_cubed_bound (S.base_valuation (a 1)) - log_cubed_bound (S.base_valuation (a 3))) ∨
        log_cubed_bound (S.base_valuation (a 0)) - log_cubed_bound (S.base_valuation (a 1)) + 7 * log_cubed_bound (S.base_valuation (ratio_over_lam D a)) ≤ 7 * log_cubed_bound Θ := by
      rcases le_max_iff.1 hc3 with h | h
      · left
        have hx : S.base_valuation (a 1) / S.base_valuation (a 3) ≠ 0 := div_ne_zero (hwa 1) (hwa 3)
        have hr : S.base_valuation 2 ^ 7 * Θ ^ 4 / (S.base_valuation (a 1) / S.base_valuation (a 3)) ^ 3 ≠ 0 :=
          div_ne_zero (mul_ne_zero (pow_ne_zero _ h_kronecker_ne_zero_3) (pow_ne_zero _ hθ)) (pow_ne_zero _ hx)
        have hg := (order_equiv_le scaled_bound_lower hr h_degree_bound_19 (div_zero_valuation_order_and_derivation_weights (mul_zero_valuation_order_and_derivation_weights
          (pow_zero_valuation_order_and_derivation_weights (S.valuation_int_zero _) _) (pow_zero_valuation_order_and_derivation_weights h_n_component _))
          (pow_zero_valuation_order_and_derivation_weights (div_zero_valuation_order_and_derivation_weights (S.valuation_int_zero _) (S.valuation_int_zero _)) _))).1 h
        rw [hL, div_valuation_order_and_derivation_weights (mul_ne_zero (pow_ne_zero _ h_kronecker_ne_zero_3) (pow_ne_zero _ hθ))
          (pow_ne_zero _ hx), mul_valuation_order_and_derivation_weights (pow_ne_zero _ h_kronecker_ne_zero_3) (pow_ne_zero _ hθ),
          pow_valuation_order_and_derivation_weights h_kronecker_ne_zero_3, pow_valuation_order_and_derivation_weights hθ, pow_valuation_order_and_derivation_weights hx,
          div_valuation_order_and_derivation_weights (hwa 1) (hwa 3)] at hg
        push_cast at hg
        linarith
      · right
        have hg := (order_equiv_le scaled_bound_lower (pow_ne_zero _ hθ) h_degree_bound_19 (pow_zero_valuation_order_and_derivation_weights h_n_component _)).1 h
        rw [hL, pow_valuation_order_and_derivation_weights hθ] at hg
        push_cast at hg
        linarith
    rw [order_equiv_lt (mul_ne_zero h_kronecker_ne_zero_3 hwt) hwy (mul_zero_valuation_order_and_derivation_weights (S.valuation_int_zero _) (S.valuation_int_zero _))
      (S.valuation_int_zero _), mul_valuation_order_and_derivation_weights h_kronecker_ne_zero_3 hwt]
    push_cast at h_residual
    rcases p_j_eq_two_false with h | h <;> nlinarith
  have hlt : ∀ x, x ≤ max (S.base_valuation (elliptic_curve_x_map D a c')) (S.base_valuation (ratio_over_lam D a)) →
      S.base_valuation 2 * x < S.base_valuation (linear_expression D S.δ0 a c0) := fun x hx => by
    rcases le_max_iff.1 hx with h | h
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl h) hK2
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl h) hK1
  have hdiff := lt_of_le_of_lt hB (hlt _ (max_le (le_max_right _ _) hQ))
  exact valuation_strict_mono_under_equal_image ((Valuation.ne_zero_iff _).2 (sub_ne_zero.2 kernel_nonzero_3)) hwy
    (by rw [S.valuation_int_zero, S.valuation_int_zero]) hdiff

theorem all_components_nonzero {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) {b : Fin 4 → F} (hb : b ∈ [u, swap_last_two u]) :
    ∀ j, b j ≠ 0 := by
  rcases List.mem_cons.1 hb with h | h
  · rw [h]; exact hu.ne
  · rw [List.mem_singleton.1 h]
    intro j
    fin_cases j <;> simp [swap_last_two, hu.ne]

theorem valuation_product_equality_matching_ordering {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D) {L Θ : Γ}
    (hN : def_property_L_Theta u S L Θ) (morphism_evaluation_at_points : def_upper_bound_property u S Θ) (hY : def_lower_bound_property u S Θ) (hM : ¬ row_op_closed_property u S) {b : Fin 4 → F}
    (hb : b ∈ [u, swap_last_two u]) (hmax : def_delta_applied_term D S.base_valuation S.δ0 b = def_max_delta_term D S.base_valuation S.δ0 u) (d : S.Dir)
        (h3 : S.base_valuation (sorted_index_map S.base_valuation b 3) = norm_sup S.base_valuation u) (hz : def_case_split_term D S.base_valuation u = def_weighted_product_term D S.base_valuation (sorted_index_map S.base_valuation b))
    (hs : sorted_index_map (S.w d) b = sorted_index_map S.base_valuation b)
        (hc : (S.w d (sorted_index_map S.base_valuation b 0) < S.w d (sorted_index_map S.base_valuation b 1) ↔ S.base_valuation (sorted_index_map S.base_valuation b 0) < S.base_valuation (sorted_index_map S.base_valuation b
        1)))
    (ht : S.base_valuation (ratio_over_lam D (sorted_index_map S.base_valuation b)) ≤ 1) :
    S.w d (sorted_index_map (S.w d) b 0 * sorted_index_map (S.w d) b 1 * linear_expression D (S.δ d) (sorted_index_map (S.w d) b)
      (if S.w d (sorted_index_map (S.w d) b 0) < S.w d (sorted_index_map (S.w d) b 1) then 1 / 7 else 0) ^ 4) =
    S.w d (sorted_index_map S.base_valuation b 0 * sorted_index_map S.base_valuation b 1 * linear_expression D S.δ0 (sorted_index_map S.base_valuation b)
      (if S.base_valuation (sorted_index_map S.base_valuation b 0) < S.base_valuation (sorted_index_map S.base_valuation b 1) then 1 / 7 else 0) ^ 4) := by
  have hB : ∀ j, sorted_index_map S.base_valuation b j ≠ 0 := fun j => by unfold sorted_index_map; exact all_components_nonzero hu hb _
  rw [hs]
  have hif : (if S.w d (sorted_index_map S.base_valuation b 0) < S.w d (sorted_index_map S.base_valuation b 1) then (1 / 7 : F) else 0) =
      (if S.base_valuation (sorted_index_map S.base_valuation b 0) < S.base_valuation (sorted_index_map S.base_valuation b 1) then (1 / 7 : F) else 0) := by
    exact if_congr hc rfl rfl
  rw [hif]
  have hc' : (if S.base_valuation (sorted_index_map S.base_valuation b 0) < S.base_valuation (sorted_index_map S.base_valuation b 1) then (1 / 7 : F) else 0) = 0 ∨
      (if S.base_valuation (sorted_index_map S.base_valuation b 0) < S.base_valuation (sorted_index_map S.base_valuation b 1) then (1 / 7 : F) else 0) = 1 / 7 := by
    split_ifs <;> simp
  by_cases h_measure_bound : linear_expression D (S.δ d) (sorted_index_map S.base_valuation b)
      (if S.base_valuation (sorted_index_map S.base_valuation b 0) < S.base_valuation (sorted_index_map S.base_valuation b 1) then (1 / 7 : F) else 0) =
      linear_expression D S.δ0 (sorted_index_map S.base_valuation b) (if S.base_valuation (sorted_index_map S.base_valuation b 0) < S.base_valuation (sorted_index_map S.base_valuation b 1) then (1 / 7 : F) else 0)
  · rw [h_measure_bound]
  have hD := derivation_valuation_inequality_with_direction hu S hN morphism_evaluation_at_points hY hM hb hmax d h3 hz ht _ hc' h_measure_bound
  have h_9 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have log_height_nonneg_2 : linear_expression D S.δ0 (sorted_index_map S.base_valuation b)
      (if S.base_valuation (sorted_index_map S.base_valuation b 0) < S.base_valuation (sorted_index_map S.base_valuation b 1) then (1 / 7 : F) else 0) ≠ 0 := by
    intro h0
    have h1 := hY.1
    rw [← hmax] at h1
    unfold def_delta_applied_term def_delta_weighted_term at h1
    rw [h0] at h1
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, map_zero,
      zero_div] at h1
    have h2 : S.base_valuation 2 ^ 4 * Θ ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ ((Valuation.ne_zero_iff _).2 h_9)) (pow_ne_zero _ hN.2.2.1)
    exact h2 (le_antisymm h1 zero_le)
  exact dir_weight_fourth_power_shift S d _ _ _ (mul_ne_zero (hB 0) (hB 1)) log_height_nonneg_2 hD

theorem valuation_multiplicative_valuation_order_and_derivation_weights {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : log_cubed_bound (a * b) = log_cubed_bound a + log_cubed_bound b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  unfold log_cubed_bound
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl

theorem valuation_power_valuation_order_and_derivation_weights {a : Γ} (ha : a ≠ 0) (n : ℕ) : log_cubed_bound (a ^ n) = n * log_cubed_bound a := by
  induction n with
  | zero => simp [log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent]
  | succ n ih =>
    rw [pow_succ, valuation_multiplicative_valuation_order_and_derivation_weights (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem valuation_division_valuation_order_and_derivation_weights {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : log_cubed_bound (a / b) = log_cubed_bound a - log_cubed_bound b := by
  have h := valuation_multiplicative_valuation_order_and_derivation_weights (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ a hb] at h
  linarith

theorem valuation_monotone_valuation_order_and_derivation_weights_2 {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : log_cubed_bound a ≤ log_cubed_bound b := by
  by_contra h'
  exact absurd h (not_le.2 (gamma_lt_via_norm ha (not_le.1 h')))

theorem transformed_components_nonzero {F : Type} [Field F] (w : Valuation F Γ) {u b : Fin 4 → F}
    (hu : ∀ i, u i ≠ 0) (hb : b ∈ [u, swap_last_two u]) (i : Fin 4) : sorted_index_map w b i ≠ 0 := by
  have hb' : ∀ i, b i ≠ 0 := by
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact hu
    · rw [List.mem_singleton.1 h]; intro i; fin_cases i <;> simp [swap_last_two, hu]
  unfold sorted_index_map
  simp only [Function.comp_apply]
  exact hb' _

theorem valuation_transformed_first_le_second_v2 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w (sorted_index_map w b 0) ≤ w (sorted_index_map w b 1) := by
  unfold sorted_index_map
  by_cases h1 : w (b 1) < w (b 0) <;> by_cases h3 : w (b 3) < w (b 2) <;>
    simp [h1, h3, Equiv.swap_apply_def]
  all_goals first | exact le_of_lt h1 | exact not_lt.1 h1

theorem valuation_of_seven_is_one {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) : w 7 = 1 := by
  have h3 : w 3 = 1 := by
    have h : (3 : F) = 1 + 2 := by norm_num
    rw [h]; exact Valuation.map_one_add_of_lt w h2
  have reduction_coordinate_height_dichotomy : w 6 < 1 := by
    have h : (6 : F) = 2 * 3 := by norm_num
    rw [h, map_mul, h3, mul_one]; exact h2
  have h : (7 : F) = 1 + 6 := by norm_num
  rw [h]; exact Valuation.map_one_add_of_lt w reduction_coordinate_height_dichotomy


theorem valuation_product_equality_negated_ordering {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D) {L Θ : Γ}
    (hN : def_property_L_Theta u S L Θ) (morphism_evaluation_at_points : def_upper_bound_property u S Θ) (hY : def_lower_bound_property u S Θ) (hM : ¬ row_op_closed_property u S) {b : Fin 4 → F}
    (hb : b ∈ [u, swap_last_two u]) (hmax : def_delta_applied_term D S.base_valuation S.δ0 b = def_max_delta_term D S.base_valuation S.δ0 u) (d : S.Dir)
        (h3 : S.base_valuation (sorted_index_map S.base_valuation b 3) = norm_sup S.base_valuation u) (hz : def_case_split_term D S.base_valuation u = def_weighted_product_term D S.base_valuation (sorted_index_map S.base_valuation b))
    (hs : sorted_index_map (S.w d) b = sorted_index_map S.base_valuation b)
        (hc : ¬ (S.w d (sorted_index_map S.base_valuation b 0) < S.w d (sorted_index_map S.base_valuation b 1) ↔ S.base_valuation (sorted_index_map S.base_valuation b 0) < S.base_valuation (sorted_index_map S.base_valuation
        b 1))) :
    S.w d (sorted_index_map (S.w d) b 0 * sorted_index_map (S.w d) b 1 * linear_expression D (S.δ d) (sorted_index_map (S.w d) b)
      (if S.w d (sorted_index_map (S.w d) b 0) < S.w d (sorted_index_map (S.w d) b 1) then 1 / 7 else 0) ^ 4) =
    S.w d (sorted_index_map S.base_valuation b 0 * sorted_index_map S.base_valuation b 1 * linear_expression D S.δ0 (sorted_index_map S.base_valuation b)
      (if S.base_valuation (sorted_index_map S.base_valuation b 0) < S.base_valuation (sorted_index_map S.base_valuation b 1) then 1 / 7 else 0) ^ 4) := by
  have kernel_nonzero_3 : ∀ i, sorted_index_map S.base_valuation b i ≠ 0 := transformed_components_nonzero S.base_valuation hu.ne hb
  have boolean_component_weight : ∀ i, S.base_valuation (sorted_index_map S.base_valuation b i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (kernel_nonzero_3 i)
  have h_height_bound_9 := valuation_transformed_first_le_second_v2 S.base_valuation b
  have h_hecke_relation_exists : S.base_valuation (sorted_index_map S.base_valuation b 0) = S.base_valuation (sorted_index_map S.base_valuation b 1) := by
    by_contra h
    have hlt := lt_of_le_of_ne h_height_bound_9 h
    have h_delta_bound_3 : S.w d (sorted_index_map S.base_valuation b 0) < S.w d (sorted_index_map S.base_valuation b 1) := by
      apply gamma_lt_via_norm ((Valuation.ne_zero_iff _).2 (kernel_nonzero_3 1))
      rw [S.size, S.size]
      exact valuation_strict_mono_under_equal_image (boolean_component_weight 0) (boolean_component_weight 1) (by rw [S.valuation_int_zero, S.valuation_int_zero]) hlt
    exact hc ⟨fun _ => hlt, fun _ => h_delta_bound_3⟩
  have quadratic_form_real_part_nonnegativity : ¬ S.base_valuation (sorted_index_map S.base_valuation b 0) < S.base_valuation (sorted_index_map S.base_valuation b 1) := by rw [h_hecke_relation_exists]; exact lt_irrefl _
  have h_delta_bound_3 : S.w d (sorted_index_map S.base_valuation b 0) < S.w d (sorted_index_map S.base_valuation b 1) := by
    by_contra h
    exact hc ⟨fun h' => absurd h' h, fun h' => absurd h' quadratic_form_real_part_nonnegativity⟩
  rw [hs, ite_eq_left h_delta_bound_3, ite_eq_right quadratic_form_real_part_nonnegativity]
  have hnA : norm_sup S.base_valuation (sorted_index_map S.base_valuation b) = norm_sup S.base_valuation u := min_val_swap_invariant S.base_valuation u b hb
  have h_projection : S.base_valuation (sorted_index_map S.base_valuation b 3) = norm_sup S.base_valuation (sorted_index_map S.base_valuation b) := by rw [hnA]; exact h3
  have h_level2_nonvanishing : single_map_equivalence_data D S.base_valuation S.δ0 (sorted_index_map S.base_valuation b) Θ := by
    have h_identity_fixes_period := hN.2.2.2.2.2.1
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact h_identity_fixes_period.2.2.1
    · rw [List.mem_singleton.1 h, val_swap_commutes_with_min]; exact h_identity_fixes_period.2.2.2
  obtain ⟨hc1, -, hc3, h_c_sq_bound, -⟩ := h_level2_nonvanishing h_projection
  have specialization_transfer_preservation_polynomial_evaluation_and_n : S.base_valuation 2 ^ 4 * Θ ^ 2 ≤
      S.base_valuation (sorted_index_map S.base_valuation b 0 * sorted_index_map S.base_valuation b 1 * linear_expression D S.δ0 (sorted_index_map S.base_valuation b) 0 ^ 4) /
        norm_sup S.base_valuation (sorted_index_map S.base_valuation b) ^ 2 := by
    have h := hY.1
    rw [← hmax] at h
    unfold def_delta_applied_term def_delta_weighted_term at h
    rwa [ite_eq_right quadratic_form_real_part_nonnegativity] at h
  have h2 : S.base_valuation 2 < 1 := by
    have h := S.small
    simpa using h
  have h_9 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have h_pow_le_pow_6 : S.base_valuation 2 ≠ 0 := (Valuation.ne_zero_iff _).2 h_9
  have hΘ : Θ ≠ 0 := hN.2.2.1
  have h7 : S.base_valuation 7 = 1 := valuation_of_seven_is_one S.base_valuation h2
  have log_height_nonneg_2 : linear_expression D S.δ0 (sorted_index_map S.base_valuation b) 0 ≠ 0 := by
    intro h0
    have k_nonneg : S.base_valuation (sorted_index_map S.base_valuation b 0 * sorted_index_map S.base_valuation b 1 * linear_expression D S.δ0 (sorted_index_map S.base_valuation b) 0 ^ 4) /
        norm_sup S.base_valuation (sorted_index_map S.base_valuation b) ^ 2 = 0 := by
      rw [h0, zero_pow (by norm_num), mul_zero, map_zero, zero_div]
    rw [k_nonneg] at specialization_transfer_preservation_polynomial_evaluation_and_n
    exact mul_ne_zero (pow_ne_zero _ h_pow_le_pow_6) (pow_ne_zero _ hΘ) (le_antisymm specialization_transfer_preservation_polynomial_evaluation_and_n zero_le)
  have delta_index_nonzero : S.base_valuation (linear_expression D S.δ0 (sorted_index_map S.base_valuation b) 0) ≠ 0 := (Valuation.ne_zero_iff _).2 log_height_nonneg_2
  have hr1 : S.base_valuation (sorted_index_map S.base_valuation b 0 / sorted_index_map S.base_valuation b 1) = 1 := by rw [map_div₀, h_hecke_relation_exists, div_self (boolean_component_weight 1)]
  have hx0 : S.base_valuation (sorted_index_map S.base_valuation b 1 / sorted_index_map S.base_valuation b 3) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (div_ne_zero (kernel_nonzero_3 1) (kernel_nonzero_3 3))
  have h_log_cubed_neg_3 : log_cubed_bound (S.base_valuation 2) < 0 := by
    have h := valuation_strict_mono_under_equal_image h_pow_le_pow_6 one_ne_zero (by rw [S.valuation_int_zero, one_valuation_int_part_algebraic_laws]) h2
    rwa [log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent] at h
  have log_cubed_neg_2 : log_cubed_bound Θ < 0 := val_neg_of_lt_one_zero_secondary hΘ hN.2.2.2.1 hN.2.2.2.2.1
  have h_log_cubed_bound_2 : log_cubed_bound Θ ≤ log_cubed_bound (S.base_valuation (sorted_index_map S.base_valuation b 1 / sorted_index_map S.base_valuation b 3)) := valuation_monotone_valuation_order_and_derivation_weights_2 hΘ hc1
  have filtration_conjugation_approximation : log_cubed_bound (S.base_valuation (sorted_index_map S.base_valuation b 1 / sorted_index_map S.base_valuation b 3)) =
      log_cubed_bound (S.base_valuation (sorted_index_map S.base_valuation b 1)) - log_cubed_bound (S.base_valuation (sorted_index_map S.base_valuation b 3)) := by
    rw [map_div₀, valuation_division_valuation_order_and_derivation_weights (boolean_component_weight 1) (boolean_component_weight 3)]
  have integrality_implies_lie_condition_matrix_quadratic_form_bounds_2 : log_cubed_bound (S.base_valuation (sorted_index_map S.base_valuation b 1)) ≤ log_cubed_bound (S.base_valuation (sorted_index_map S.base_valuation b 3)) := by
    apply valuation_monotone_valuation_order_and_derivation_weights_2 (boolean_component_weight 1)
    rw [h_projection]
    exact Finset.le_sup (f := fun i => S.base_valuation (sorted_index_map S.base_valuation b i)) (Finset.mem_univ 1)
  have h_log_cubed_eq_11 : log_cubed_bound (S.base_valuation (sorted_index_map S.base_valuation b 0)) = log_cubed_bound (S.base_valuation (sorted_index_map S.base_valuation b 1)) := by rw [h_hecke_relation_exists]
  have lambda_squared_times_ratio : 4 * log_cubed_bound (S.base_valuation 2) + 2 * log_cubed_bound Θ ≤ log_cubed_bound (S.base_valuation (sorted_index_map S.base_valuation b 0)) + log_cubed_bound (S.base_valuation (sorted_index_map S.base_valuation b 1)) +
      4 * log_cubed_bound (S.base_valuation (linear_expression D S.δ0 (sorted_index_map S.base_valuation b) 0)) - 2 * log_cubed_bound (S.base_valuation (sorted_index_map S.base_valuation b 3)) := by
    rw [← h_projection, map_mul, map_mul, map_pow] at specialization_transfer_preservation_polynomial_evaluation_and_n
    have L := valuation_monotone_valuation_order_and_derivation_weights_2 (mul_ne_zero (pow_ne_zero 4 h_pow_le_pow_6) (pow_ne_zero 2 hΘ)) specialization_transfer_preservation_polynomial_evaluation_and_n
    rw [valuation_multiplicative_valuation_order_and_derivation_weights (pow_ne_zero 4 h_pow_le_pow_6) (pow_ne_zero 2 hΘ), valuation_power_valuation_order_and_derivation_weights h_pow_le_pow_6,
      valuation_power_valuation_order_and_derivation_weights hΘ, valuation_division_valuation_order_and_derivation_weights (mul_ne_zero (mul_ne_zero (boolean_component_weight 0) (boolean_component_weight 1))
      (pow_ne_zero 4 delta_index_nonzero)) (pow_ne_zero 2 (boolean_component_weight 3)), valuation_multiplicative_valuation_order_and_derivation_weights (mul_ne_zero (boolean_component_weight 0) (boolean_component_weight 1))
      (pow_ne_zero 4 delta_index_nonzero), valuation_multiplicative_valuation_order_and_derivation_weights (boolean_component_weight 0) (boolean_component_weight 1), valuation_power_valuation_order_and_derivation_weights delta_index_nonzero,
      valuation_power_valuation_order_and_derivation_weights (boolean_component_weight 3)] at L
    push_cast at L
    linarith
  rw [map_mul, hr1, one_mul, map_pow] at hc3
  rw [map_mul, map_pow, hr1, one_pow, one_mul, map_pow] at h_c_sq_bound
  have Lt : ratio_over_lam D (sorted_index_map S.base_valuation b) ≠ 0 →
      2 * log_cubed_bound (S.base_valuation (ratio_over_lam D (sorted_index_map S.base_valuation b))) + log_cubed_bound (S.base_valuation (sorted_index_map S.base_valuation b 1 / sorted_index_map S.base_valuation b 3)) < log_cubed_bound Θ ∧
      log_cubed_bound (S.base_valuation (ratio_over_lam D (sorted_index_map S.base_valuation b))) < 0 := by
    intro hT
    have hT' : S.base_valuation (ratio_over_lam D (sorted_index_map S.base_valuation b)) ≠ 0 := (Valuation.ne_zero_iff _).2 hT
    rcases le_max_iff.1 hc3 with h | h
    · have L := valuation_monotone_valuation_order_and_derivation_weights_2 (pow_ne_zero 7 hT') h
      rw [valuation_power_valuation_order_and_derivation_weights hT', valuation_division_valuation_order_and_derivation_weights (mul_ne_zero (pow_ne_zero _ h_pow_le_pow_6)
        (pow_ne_zero _ hΘ)) (pow_ne_zero _ hx0), valuation_multiplicative_valuation_order_and_derivation_weights (pow_ne_zero _ h_pow_le_pow_6)
        (pow_ne_zero _ hΘ), valuation_power_valuation_order_and_derivation_weights h_pow_le_pow_6, valuation_power_valuation_order_and_derivation_weights hΘ,
        valuation_power_valuation_order_and_derivation_weights hx0] at L
      push_cast at L
      constructor <;> linarith
    · have L := valuation_monotone_valuation_order_and_derivation_weights_2 (pow_ne_zero 7 hT') h
      rw [valuation_power_valuation_order_and_derivation_weights hT', valuation_power_valuation_order_and_derivation_weights hΘ] at L
      push_cast at L
      constructor <;> linarith
  have ht : S.base_valuation (ratio_over_lam D (sorted_index_map S.base_valuation b)) ≤ 1 := by
    by_cases hT : ratio_over_lam D (sorted_index_map S.base_valuation b) = 0
    · rw [hT, map_zero]; exact zero_le
    apply le_of_lt
    apply gamma_lt_via_norm one_ne_zero
    rw [log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent]
    exact (Lt hT).2
  have hX2 : S.base_valuation (linear_expression D S.δ0 (sorted_index_map S.base_valuation b) (1 / 7) - linear_expression D S.δ0 (sorted_index_map S.base_valuation b) 0) <
      S.base_valuation (linear_expression D S.δ0 (sorted_index_map S.base_valuation b) 0) := by
    have he : linear_expression D S.δ0 (sorted_index_map S.base_valuation b) (1 / 7) - linear_expression D S.δ0 (sorted_index_map S.base_valuation b) 0 =
        2 / 7 * (ratio_over_lam D (sorted_index_map S.base_valuation b) * delta_ratio_over_lam D S.δ0 (sorted_index_map S.base_valuation b)) := by
      unfold linear_expression; ring
    rw [he]
    by_cases hT : ratio_over_lam D (sorted_index_map S.base_valuation b) = 0
    · rw [hT, zero_mul, mul_zero, map_zero]; exact zero_lt_iff.2 delta_index_nonzero
    by_cases left_kernel_of_one_minus_eps : delta_ratio_over_lam D S.δ0 (sorted_index_map S.base_valuation b) = 0
    · rw [left_kernel_of_one_minus_eps, mul_zero, mul_zero, map_zero]; exact zero_lt_iff.2 delta_index_nonzero
    have hT' : S.base_valuation (ratio_over_lam D (sorted_index_map S.base_valuation b)) ≠ 0 := (Valuation.ne_zero_iff _).2 hT
    have hJ' : S.base_valuation (delta_ratio_over_lam D S.δ0 (sorted_index_map S.base_valuation b)) ≠ 0 := (Valuation.ne_zero_iff _).2 left_kernel_of_one_minus_eps
    have h_proximity : log_cubed_bound (S.base_valuation (delta_ratio_over_lam D S.δ0 (sorted_index_map S.base_valuation b))) ≤ 0 := by
      rcases le_max_iff.1 h_c_sq_bound with h | h
      · have L := valuation_monotone_valuation_order_and_derivation_weights_2 (pow_ne_zero 14 hJ') h
        rw [valuation_power_valuation_order_and_derivation_weights hJ', valuation_power_valuation_order_and_derivation_weights h_pow_le_pow_6] at L
        push_cast at L
        linarith
      · have L := valuation_monotone_valuation_order_and_derivation_weights_2 (pow_ne_zero 14 hJ') h
        rw [valuation_power_valuation_order_and_derivation_weights hJ', log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent] at L
        push_cast at L
        linarith
    have h_lt_2 := (Lt hT).1
    apply gamma_lt_via_norm delta_index_nonzero
    rw [map_mul, map_div₀, h7, div_one, map_mul, valuation_multiplicative_valuation_order_and_derivation_weights h_pow_le_pow_6 (mul_ne_zero hT' hJ'),
      valuation_multiplicative_valuation_order_and_derivation_weights hT' hJ']
    linarith
  have hD := fun h_measure_bound => derivation_valuation_inequality_with_direction hu S hN morphism_evaluation_at_points hY hM hb hmax d h3 hz ht (1 / 7) (Or.inr rfl) h_measure_bound
  rw [ite_eq_right quadratic_form_real_part_nonnegativity] at hD
  have hX1 : S.base_valuation (linear_expression D (S.δ d) (sorted_index_map S.base_valuation b) (1 / 7) - linear_expression D S.δ0 (sorted_index_map S.base_valuation b) (1 / 7)) <
      S.base_valuation (linear_expression D S.δ0 (sorted_index_map S.base_valuation b) 0) := by
    by_cases h_measure_bound : linear_expression D (S.δ d) (sorted_index_map S.base_valuation b) (1 / 7) = linear_expression D S.δ0 (sorted_index_map S.base_valuation b) (1 / 7)
    · rw [h_measure_bound, sub_self, map_zero]; exact zero_lt_iff.2 delta_index_nonzero
    · exact gamma_lt_via_norm delta_index_nonzero (hD h_measure_bound)
  by_cases h_le_y_prime : linear_expression D (S.δ d) (sorted_index_map S.base_valuation b) (1 / 7) - linear_expression D S.δ0 (sorted_index_map S.base_valuation b) 0 = 0
  · rw [sub_eq_zero.1 h_le_y_prime]
  have hsum : linear_expression D (S.δ d) (sorted_index_map S.base_valuation b) (1 / 7) - linear_expression D S.δ0 (sorted_index_map S.base_valuation b) 0 =
      (linear_expression D (S.δ d) (sorted_index_map S.base_valuation b) (1 / 7) - linear_expression D S.δ0 (sorted_index_map S.base_valuation b) (1 / 7)) +
      (linear_expression D S.δ0 (sorted_index_map S.base_valuation b) (1 / 7) - linear_expression D S.δ0 (sorted_index_map S.base_valuation b) 0) := by ring
  have hlt : S.base_valuation (linear_expression D (S.δ d) (sorted_index_map S.base_valuation b) (1 / 7) - linear_expression D S.δ0 (sorted_index_map S.base_valuation b) 0) <
      S.base_valuation (linear_expression D S.δ0 (sorted_index_map S.base_valuation b) 0) := by
    rw [hsum]
    exact Valuation.map_add_lt _ hX1 hX2
  exact dir_weight_fourth_power_shift S d _ _ _ (mul_ne_zero (kernel_nonzero_3 0) (kernel_nonzero_3 1)) log_height_nonneg_2
    (valuation_strict_mono_under_equal_image ((Valuation.ne_zero_iff _).2 h_le_y_prime) delta_index_nonzero (by rw [S.valuation_int_zero, S.valuation_int_zero]) hlt)

theorem valuation_multiplicative_v2 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : log_cubed_bound (a * b) = log_cubed_bound a + log_cubed_bound b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  unfold log_cubed_bound
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl

theorem valuation_inverse_valuation_order_and_derivation_weights {a : Γ} (ha : a ≠ 0) : log_cubed_bound a⁻¹ = -log_cubed_bound a := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  rw [← WithZero.coe_inv]
  unfold log_cubed_bound
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl

theorem valuation_division_v2 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : log_cubed_bound (a / b) = log_cubed_bound a - log_cubed_bound b := by
  rw [div_eq_mul_inv, valuation_multiplicative_v2 ha (inv_ne_zero hb), valuation_inverse_valuation_order_and_derivation_weights hb, sub_eq_add_neg]

theorem valuation_pow_mul_valuation_order_and_derivation_weights {a : Γ} (ha : a ≠ 0) (n : ℕ) : log_cubed_bound (a ^ n) = n * log_cubed_bound a := by
  induction n with
  | zero => simp [log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent]
  | succ n ih =>
    rw [pow_succ, valuation_multiplicative_v2 (pow_ne_zero _ ha) ha, ih]; push_cast; ring

theorem valuation_monotone_valuation_order_and_derivation_weights_3 {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : log_cubed_bound a ≤ log_cubed_bound b := by
  have hb : b ≠ 0 := (lt_of_lt_of_le (zero_lt_iff.2 ha) h).ne'
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  unfold log_cubed_bound
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  rcases h with h | ⟨h, -⟩
  · exact le_of_lt h
  · exact le_of_eq h

theorem lam_swap_indices {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a : Fin 4 → F) (h0 : a 0 ≠ 0) (h1 : a 1 ≠ 0) (h3 : a 3 ≠ 0) (hl : lam D a ≠ 0)
    (ht : 1 + ratio_over_lam D a ≠ 0) :
    lam D (a ∘ swap (0 : Fin 4) 1) = lam D a * (1 + ratio_over_lam D a) ∧
    ratio_over_lam D (a ∘ swap (0 : Fin 4) 1) = -ratio_over_lam D a / (1 + ratio_over_lam D a) ∧
    D (ratio_over_lam D (a ∘ swap (0 : Fin 4) 1)) = -D (ratio_over_lam D a) / (1 + ratio_over_lam D a) ^ 2 := by
  have h_derivative_extension : D (a 1 / a 3) = lam D a * (a 1 / a 3) := by
    simp only [lam, derivative_ratio_valuation_dichotomy_main]; field_simp
  have h_valuation_bound_7 : D (a 0 / a 1) = ratio_over_lam D a * lam D a * (a 0 / a 1) := by
    simp only [ratio_over_lam, derivative_ratio_valuation_dichotomy_main]; field_simp
  have e1 : (a ∘ swap (0 : Fin 4) 1) 1 / (a ∘ swap (0 : Fin 4) 1) 3 = a 0 / a 1 * (a 1 / a 3) := by
    simp [swap_apply_of_ne_of_ne]; field_simp
  have e0 : (a ∘ swap (0 : Fin 4) 1) 0 / (a ∘ swap (0 : Fin 4) 1) 1 = (a 0 / a 1)⁻¹ := by
    simp
  have hl' : lam D (a ∘ swap (0 : Fin 4) 1) = lam D a * (1 + ratio_over_lam D a) := by
    rw [show lam D (a ∘ swap (0 : Fin 4) 1) = D ((a ∘ swap (0 : Fin 4) 1) 1 /
      (a ∘ swap (0 : Fin 4) 1) 3) / ((a ∘ swap (0 : Fin 4) 1) 1 / (a ∘ swap (0 : Fin 4) 1) 3)
      from rfl, e1, Derivation.leibniz, smul_eq_mul, smul_eq_mul, h_derivative_extension, h_valuation_bound_7]
    field_simp
  have ht' : ratio_over_lam D (a ∘ swap (0 : Fin 4) 1) = -ratio_over_lam D a / (1 + ratio_over_lam D a) := by
    rw [show ratio_over_lam D (a ∘ swap (0 : Fin 4) 1) = D ((a ∘ swap (0 : Fin 4) 1) 0 /
      (a ∘ swap (0 : Fin 4) 1) 1) / ((a ∘ swap (0 : Fin 4) 1) 0 / (a ∘ swap (0 : Fin 4) 1) 1) /
      lam D (a ∘ swap (0 : Fin 4) 1) from rfl, e0, hl', Derivation.leibniz_inv, smul_eq_mul, h_valuation_bound_7]
    field_simp
  refine ⟨hl', ht', ?_⟩
  rw [ht', neg_div, map_neg, Derivation.leibniz_div, map_add, Derivation.map_one_eq_zero,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem perturbation_bound_valuation_order_and_derivation_weights {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F)
    (hε : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (c : Fin 4 → F) (h0 : c 0 ≠ 0)
    (h1 : c 1 ≠ 0) (h3 : c 3 ≠ 0) (hl : lam D c ≠ 0) (h2 : (2 : F) ≠ 0) (k : F) (hk : w k ≤ 1)
    (ht : w (ratio_over_lam D c) ≤ 1) :
    w (linear_expression D δ' c k - linear_expression D δ c k) ≤ w 2 * max (w (ratio_over_lam D c)) (w (D (ratio_over_lam D c) / lam D c)) := by
  obtain ⟨e, he, hb⟩ : ∃ e : F → F, (∀ y, δ' y = δ y + φ * D y + e y) ∧
      ∀ y, w (e y) ≤ w 2 * w y :=
    ⟨fun y => δ' y - δ y - φ * D y, fun y => by ring, hε⟩
  have h_derivative_extension : D (c 1 / c 3) = lam D c * (c 1 / c 3) := by
    simp only [lam, derivative_ratio_valuation_dichotomy_main]; field_simp
  have h_valuation_bound_7 : D (c 0 / c 1) = ratio_over_lam D c * lam D c * (c 0 / c 1) := by
    simp only [ratio_over_lam, derivative_ratio_valuation_dichotomy_main]; field_simp
  have hg : c 0 / c 1 ≠ 0 := div_ne_zero h0 h1
  have hh : c 1 / c 3 ≠ 0 := div_ne_zero h1 h3
  have key : linear_expression D δ' c k - linear_expression D δ c k = e (ratio_over_lam D c) - e (c 1 / c 3) / (c 1 / c 3) *
      (D (ratio_over_lam D c) / lam D c) + k * ratio_over_lam D c * (e (c 0 / c 1) / (c 0 / c 1) -
      e (c 1 / c 3) / (c 1 / c 3) * ratio_over_lam D c) := by
    simp only [linear_expression, delta_ratio_over_lam, delta_symbol_half, symbol, he, h_derivative_extension, h_valuation_bound_7]
    field_simp
    ring
  rw [key]
  have valuation_div_two_bound_valuation_component_power_bounds : w (e (c 1 / c 3) / (c 1 / c 3)) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hh))]; exact hb _
  have sc_iterate_predicate : w (e (c 0 / c 1) / (c 0 / c 1)) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hg))]; exact hb _
  have hT : w 2 * w (ratio_over_lam D c) ≤ w 2 * max (w (ratio_over_lam D c)) (w (D (ratio_over_lam D c) / lam D c)) :=
    mul_le_mul' le_rfl (le_max_left _ _)
  apply Valuation.map_add_le
  · apply Valuation.map_sub_le
    · exact (hb _).trans hT
    · rw [map_mul]; exact mul_le_mul' valuation_div_two_bound_valuation_component_power_bounds (le_max_right _ _)
  · rw [map_mul, map_mul]
    have hs : w (e (c 0 / c 1) / (c 0 / c 1) - e (c 1 / c 3) / (c 1 / c 3) * ratio_over_lam D c) ≤ w 2 :=
      Valuation.map_sub_le _ sc_iterate_predicate (by
        rw [map_mul]; exact (mul_le_mul' valuation_div_two_bound_valuation_component_power_bounds ht).trans (le_of_eq (mul_one _)))
    calc w k * w (ratio_over_lam D c) * w (e (c 0 / c 1) / (c 0 / c 1) - e (c 1 / c 3) / (c 1 / c 3) * ratio_over_lam D c)
        ≤ 1 * w (ratio_over_lam D c) * w 2 := mul_le_mul' (mul_le_mul' hk le_rfl) hs
      _ = w 2 * w (ratio_over_lam D c) := by rw [one_mul, mul_comm]
      _ ≤ _ := hT

theorem swap_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : approximation_sequence 2 w δ) (a : Fin 4 → F) (h0 : a 0 ≠ 0)
    (h1 : a 1 ≠ 0) (h3 : a 3 ≠ 0) (hl : lam D a ≠ 0) (h2 : (2 : F) ≠ 0) (exists_lift_with_decomposition : w 2 < 1)
    (h_seven_m_sq_le : w 7 = 1) (hT : w (ratio_over_lam D a) < 1) (left_kernel_of_one_minus_eps : w (delta_ratio_over_lam D δ a) ≤ 1) :
    w (linear_expression D δ (a ∘ swap (0 : Fin 4) 1) (1 / 7) + linear_expression D δ a 0) ≤
      max (w (linear_expression D δ a 0) * w (ratio_over_lam D a)) (w 2 * max (w (ratio_over_lam D a)) (w (D (ratio_over_lam D a) / lam D a))) := by
  have hX1 : w (1 + ratio_over_lam D a) = 1 := Valuation.map_one_add_of_lt _ hT
  have h_log_height_nonneg_3 : 1 + ratio_over_lam D a ≠ 0 := by intro h; rw [h, map_zero] at hX1; exact zero_ne_one hX1
  obtain ⟨hl', ht', hD'⟩ := lam_swap_indices D a h0 h1 h3 hl h_log_height_nonneg_3
  have h7 : (7 : F) ≠ 0 := by intro h; rw [h, map_zero] at h_seven_m_sq_le; exact zero_ne_one h_seven_m_sq_le
  have hg : a 0 / a 1 ≠ 0 := div_ne_zero h0 h1
  have hh : a 1 / a 3 ≠ 0 := div_ne_zero h1 h3
  have h_derivative_extension : D (a 1 / a 3) = lam D a * (a 1 / a 3) := by simp only [lam, derivative_ratio_valuation_dichotomy_main]; field_simp
  have h_valuation_bound_7 : D (a 0 / a 1) = ratio_over_lam D a * lam D a * (a 0 / a 1) := by
    simp only [ratio_over_lam, derivative_ratio_valuation_dichotomy_main]; field_simp
  have bound_add_diophantine_approximation_bounds_7 := hδ.add
  have hmul := hδ.mul
  simp only [Nat.cast_ofNat] at bound_add_diophantine_approximation_bounds_7 hmul
  have h_delta_nonneg : δ 0 = 0 := by
    have h' := bound_add_diophantine_approximation_bounds_7 0 0
    simp only [add_zero, map_zero, max_self, mul_zero] at h'
    have h'' : δ 0 - δ 0 - δ 0 = 0 := (Valuation.zero_iff _).1 (le_antisymm h' zero_le)
    linear_combination -h''
  have hδ1 : w (δ 1) ≤ w 2 := by
    have h' := hmul 1 1
    simp only [mul_one, one_mul, map_one] at h'
    rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at h'
  obtain ⟨e1, he1, hb1⟩ : ∃ e1, δ (-ratio_over_lam D a / (1 + ratio_over_lam D a)) =
      e1 - δ (ratio_over_lam D a) / (1 + ratio_over_lam D a) ^ 2 ∧ w e1 ≤ w 2 * w (ratio_over_lam D a) := by
    have hwy : w (-ratio_over_lam D a / (1 + ratio_over_lam D a)) = w (ratio_over_lam D a) := by
      rw [map_div₀, Valuation.map_neg, hX1, div_one]
    have h_dist : -ratio_over_lam D a / (1 + ratio_over_lam D a) * (1 + ratio_over_lam D a) = -ratio_over_lam D a := by field_simp
    have m1 := hmul (-ratio_over_lam D a / (1 + ratio_over_lam D a)) (1 + ratio_over_lam D a)
    have a1 := bound_add_diophantine_approximation_bounds_7 (ratio_over_lam D a) (-ratio_over_lam D a)
    have a2 := bound_add_diophantine_approximation_bounds_7 1 (ratio_over_lam D a)
    rw [h_dist, hwy, hX1, mul_one] at m1
    rw [add_neg_cancel, h_delta_nonneg, Valuation.map_neg, max_self] at a1
    rw [map_one, max_eq_left hT.le, mul_one] at a2
    refine ⟨δ (-ratio_over_lam D a / (1 + ratio_over_lam D a)) + δ (ratio_over_lam D a) / (1 + ratio_over_lam D a) ^ 2, by ring, ?_⟩
    generalize δ (-ratio_over_lam D a / (1 + ratio_over_lam D a)) = vanishing_on_invertible_R_matrices at m1 ⊢
    generalize δ (-ratio_over_lam D a) = half_rank at m1 a1 ⊢
    generalize δ (1 + ratio_over_lam D a) = delta_val at m1 a2 ⊢
    generalize δ (ratio_over_lam D a) = dX at a1 a2 ⊢
    generalize δ 1 = d1 at a2 hδ1 ⊢
    have key : vanishing_on_invertible_R_matrices + dX / (1 + ratio_over_lam D a) ^ 2 = -((0 - dX - half_rank) + -ratio_over_lam D a / (1 + ratio_over_lam D a) * d1 +
        -ratio_over_lam D a / (1 + ratio_over_lam D a) * (delta_val - d1 - dX) + (half_rank - -ratio_over_lam D a / (1 + ratio_over_lam D a) * delta_val -
        (1 + ratio_over_lam D a) * vanishing_on_invertible_R_matrices)) / (1 + ratio_over_lam D a) := by
      field_simp; ring
    rw [key, map_div₀, hX1, div_one, Valuation.map_neg]
    have hB : w 2 * w (ratio_over_lam D a) = w (ratio_over_lam D a) * w 2 := mul_comm _ _
    apply Valuation.map_add_le
    apply Valuation.map_add_le
    apply Valuation.map_add_le
    · exact a1
    · rw [map_mul, hwy, hB]; exact mul_le_mul' le_rfl hδ1
    · rw [map_mul, hwy, hB]; exact mul_le_mul' le_rfl a2
    · exact m1
  obtain ⟨e2, e2_intertwining, hb2⟩ : ∃ e2, δ (a 0 / a 1 * (a 1 / a 3)) = (e2 + δ (a 0 / a 1) / (a 0 / a 1) +
      δ (a 1 / a 3) / (a 1 / a 3)) * (a 0 / a 1 * (a 1 / a 3)) ∧ w e2 ≤ w 2 := by
    have m := hmul (a 0 / a 1) (a 1 / a 3)
    refine ⟨(δ (a 0 / a 1 * (a 1 / a 3)) - a 0 / a 1 * δ (a 1 / a 3) -
      a 1 / a 3 * δ (a 0 / a 1)) / (a 0 / a 1 * (a 1 / a 3)), by field_simp; ring, ?_⟩
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (mul_ne_zero hg hh))),
      map_mul, mul_comm (w 2)]
    exact m.trans (le_of_eq (mul_comm _ _))
  obtain ⟨ratio_bilinear_derivation_difference, h_ratio_bound_3, h_growth_bound_5⟩ : ∃ ratio_bilinear_derivation_difference, δ (a 0 / a 1)⁻¹ = (ratio_bilinear_derivation_difference - δ (a 0 / a 1) / (a 0 / a 1)) *
      (a 0 / a 1)⁻¹ ∧ w ratio_bilinear_derivation_difference ≤ w 2 := by
    have m := hmul (a 0 / a 1) (a 0 / a 1)⁻¹
    rw [mul_inv_cancel₀ hg, map_inv₀, mul_inv_cancel₀ ((Valuation.ne_zero_iff _).2 hg),
      mul_one] at m
    refine ⟨δ 1 - (δ 1 - a 0 / a 1 * δ (a 0 / a 1)⁻¹ - (a 0 / a 1)⁻¹ * δ (a 0 / a 1)),
      by field_simp; ring, ?_⟩
    exact Valuation.map_sub_le _ hδ1 m
  have h_finrank_sum_eq : (a ∘ swap (0 : Fin 4) 1) 1 / (a ∘ swap (0 : Fin 4) 1) 3 =
      a 0 / a 1 * (a 1 / a 3) := by
    simp [swap_apply_of_ne_of_ne]; field_simp
  have h_nsmul_succ : (a ∘ swap (0 : Fin 4) 1) 0 / (a ∘ swap (0 : Fin 4) 1) 1 = (a 0 / a 1)⁻¹ := by simp
  have hyc : linear_expression D δ (a ∘ swap (0 : Fin 4) 1) (1 / 7) = δ (ratio_over_lam D (a ∘ swap (0 : Fin 4) 1)) -
      δ (a 0 / a 1 * (a 1 / a 3)) / (a 0 / a 1 * (a 1 / a 3)) * D (ratio_over_lam D (a ∘ swap (0 : Fin 4) 1)) /
      lam D (a ∘ swap (0 : Fin 4) 1) + 1 / 7 * ratio_over_lam D (a ∘ swap (0 : Fin 4) 1) * 2 *
      (symbol D δ (a 0 / a 1)⁻¹ (a 0 / a 1 * (a 1 / a 3)) / 2 /
        lam D (a ∘ swap (0 : Fin 4) 1)) := by
    simp only [linear_expression, delta_ratio_over_lam, delta_symbol_half]; rw [h_finrank_sum_eq, h_nsmul_succ]
  have key : linear_expression D δ (a ∘ swap (0 : Fin 4) 1) (1 / 7) + linear_expression D δ a 0 =
      linear_expression D δ a 0 * (ratio_over_lam D a * (2 + ratio_over_lam D a) / (1 + ratio_over_lam D a) ^ 2) +
      2 * delta_ratio_over_lam D δ a * (D (ratio_over_lam D a) / lam D a / (1 + ratio_over_lam D a) + ratio_over_lam D a / 7) / (1 + ratio_over_lam D a) ^ 2 +
      (e1 + e2 * (D (ratio_over_lam D a) / lam D a) / (1 + ratio_over_lam D a) ^ 3 +
        1 / 7 * (-ratio_over_lam D a / (1 + ratio_over_lam D a)) * (ratio_bilinear_derivation_difference + e2 * ratio_over_lam D a / (1 + ratio_over_lam D a))) := by
    rw [hyc]
    simp only [symbol]
    rw [hD', ht', hl', he1, e2_intertwining, h_ratio_bound_3, Derivation.leibniz, Derivation.leibniz_inv]
    simp only [smul_eq_mul]
    rw [h_derivative_extension, h_valuation_bound_7]
    simp only [linear_expression, delta_ratio_over_lam, delta_symbol_half, symbol, h_derivative_extension, h_valuation_bound_7]
    field_simp
    ring
  rw [key]
  have hw1 : ∀ n : ℕ, w ((1 + ratio_over_lam D a) ^ n) = 1 := fun n => by rw [map_pow, hX1, one_pow]
  have hB : w 2 * w (ratio_over_lam D a) ≤ w 2 * max (w (ratio_over_lam D a)) (w (D (ratio_over_lam D a) / lam D a)) :=
    mul_le_mul' le_rfl (le_max_left _ _)
  have h_common_denom_2 : w 2 * w (D (ratio_over_lam D a) / lam D a) ≤
      w 2 * max (w (ratio_over_lam D a)) (w (D (ratio_over_lam D a) / lam D a)) :=
    mul_le_mul' le_rfl (le_max_right _ _)
  have apply_bound_lemma : w (1 / 7 : F) = 1 := by rw [map_div₀, map_one, h_seven_m_sq_le, div_one]
  have h_deriv_continuous : w (-ratio_over_lam D a / (1 + ratio_over_lam D a)) = w (ratio_over_lam D a) := by
    rw [map_div₀, Valuation.map_neg, hX1, div_one]
  apply Valuation.map_add_le
  apply Valuation.map_add_le
  · apply le_max_of_le_left
    rw [map_mul, map_div₀, map_mul, hw1, div_one]
    exact mul_le_mul' le_rfl (mul_le_of_le_one_right' (Valuation.map_add_le _ exists_lift_with_decomposition.le hT.le))
  · apply le_max_of_le_right
    rw [map_div₀, hw1, div_one, map_mul, map_mul]
    have hs : w (D (ratio_over_lam D a) / lam D a / (1 + ratio_over_lam D a) + ratio_over_lam D a / 7) ≤
        max (w (ratio_over_lam D a)) (w (D (ratio_over_lam D a) / lam D a)) := by
      apply Valuation.map_add_le
      · rw [map_div₀, hX1, div_one]; exact le_max_right _ _
      · rw [map_div₀, h_seven_m_sq_le, div_one]; exact le_max_left _ _
    exact (mul_le_mul' (mul_le_mul' le_rfl left_kernel_of_one_minus_eps) hs).trans (le_of_eq (by rw [mul_one]))
  · apply le_max_of_le_right
    apply Valuation.map_add_le
    apply Valuation.map_add_le
    · exact hb1.trans hB
    · rw [map_div₀, hw1, div_one, map_mul]; exact (mul_le_mul' hb2 le_rfl).trans h_common_denom_2
    · rw [map_mul, map_mul, apply_bound_lemma, one_mul, h_deriv_continuous]
      have hs : w (ratio_bilinear_derivation_difference + e2 * ratio_over_lam D a / (1 + ratio_over_lam D a)) ≤ w 2 := Valuation.map_add_le _ h_growth_bound_5 (by
        rw [map_div₀, hX1, div_one, map_mul]
        exact (mul_le_mul' hb2 hT.le).trans (le_of_eq (mul_one _)))
      exact ((mul_le_mul' le_rfl hs).trans (le_of_eq (mul_comm _ _))).trans hB

theorem weight_invariance_under_swap {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D) {L Θ : Γ}
    (hN : def_property_L_Theta u S L Θ) (morphism_evaluation_at_points : def_upper_bound_property u S Θ) (hY : def_lower_bound_property u S Θ) (hM : ¬ row_op_closed_property u S) {b : Fin 4 → F}
    (hb : b ∈ [u, swap_last_two u]) (hmax : def_delta_applied_term D S.base_valuation S.δ0 b = def_max_delta_term D S.base_valuation S.δ0 u) (d : S.Dir)
        (h3 : S.base_valuation (sorted_index_map S.base_valuation b 3) = norm_sup S.base_valuation u) (hz : def_case_split_term D S.base_valuation u = def_weighted_product_term D S.base_valuation (sorted_index_map S.base_valuation b))
    (h_hecke_relation_exists : S.base_valuation (sorted_index_map S.base_valuation b 0) = S.base_valuation (sorted_index_map S.base_valuation b 1))
    (hlt : S.w d (sorted_index_map S.base_valuation b 1) < S.w d (sorted_index_map S.base_valuation b 0))
    (hs : sorted_index_map (S.w d) b = sorted_index_map S.base_valuation b ∘ (Equiv.swap (0 : Fin 4) 1 : Perm (Fin 4))) :
    S.w d (sorted_index_map (S.w d) b 0 * sorted_index_map (S.w d) b 1 * linear_expression D (S.δ d) (sorted_index_map (S.w d) b)
      (if S.w d (sorted_index_map (S.w d) b 0) < S.w d (sorted_index_map (S.w d) b 1) then 1 / 7 else 0) ^ 4) =
    S.w d (sorted_index_map S.base_valuation b 0 * sorted_index_map S.base_valuation b 1 * linear_expression D S.δ0 (sorted_index_map S.base_valuation b)
      (if S.base_valuation (sorted_index_map S.base_valuation b 0) < S.base_valuation (sorted_index_map S.base_valuation b 1) then 1 / 7 else 0) ^ 4) := by
  generalize ha : sorted_index_map S.base_valuation b = a at hs h_hecke_relation_exists hlt h3 hz ⊢
  have hnt : ¬ S.base_valuation (a 0) < S.base_valuation (a 1) := by rw [h_hecke_relation_exists]; exact lt_irrefl _
  rw [hs]
  simp only [Function.comp_apply, swap_apply_left, swap_apply_right]
  rw [if_pos hlt, if_neg hnt]
  have number_field_height_bound_main : ∀ i, b i ≠ 0 := by
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact hu.ne
    · rw [List.mem_singleton.1 h]; intro i; fin_cases i <;> simp [swap_last_two, hu.ne]
  have han : ∀ i, a i ≠ 0 := by
    intro i; rw [← ha]; simp only [sorted_index_map, Function.comp_apply]; exact number_field_height_bound_main _
  have hwn : ∀ x : F, x ≠ 0 → S.base_valuation x ≠ 0 := fun x hx => (Valuation.ne_zero_iff _).2 hx
  have hnA : norm_sup S.base_valuation a = S.base_valuation (a 3) := by
    have h' := min_val_swap_invariant S.base_valuation u b hb
    rw [ha] at h'
    exact h'.trans h3.symm
  have h_trdeg_mono : ∀ i, S.base_valuation (a i) ≤ S.base_valuation (a 3) := fun i => by
    rw [← hnA]; exact Finset.le_sup (f := fun i => S.base_valuation (a i)) (Finset.mem_univ i)
  have h_identity_fixes_period := hN.2.2.2.2.2.1
  have h_level2_nonvanishing : single_map_equivalence_data D S.base_valuation S.δ0 a Θ := by
    rcases List.mem_cons.1 hb with h | h
    · rw [← ha, h]; exact h_identity_fixes_period.2.2.1
    · rw [← ha, List.mem_singleton.1 h, val_swap_commutes_with_min]; exact h_identity_fixes_period.2.2.2
  obtain ⟨one_le_h, -, h_ge_three, h_finite_size, -⟩ := h_level2_nonvanishing hnA.symm
  have hr : S.base_valuation (a 0 / a 1) = 1 := by rw [map_div₀, h_hecke_relation_exists, div_self (hwn _ (han 1))]
  have exists_lift_with_decomposition : S.base_valuation 2 < 1 := by simpa using S.small
  have h_9 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have weight_two_bound := hwn 2 h_9
  have j_inv_cubed_eq : S.base_valuation 8 = S.base_valuation 2 ^ 3 := by rw [← map_pow]; norm_num
  have h_seven_m_sq_le : S.base_valuation 7 = 1 := by
    rw [show (7 : F) = -1 + 8 by norm_num, Valuation.map_add_eq_of_lt_left, Valuation.map_neg,
      map_one]
    rw [Valuation.map_neg, map_one, j_inv_cubed_eq]; exact pow_lt_one' exists_lift_with_decomposition (by norm_num)
  have left_kernel_of_one_minus_eps : S.base_valuation (delta_ratio_over_lam D S.δ0 a) ≤ 1 := by
    rw [map_mul, map_pow, hr, one_pow, one_mul, map_pow,
      max_eq_right (pow_le_one' exists_lift_with_decomposition.le 7)] at h_finite_size
    exact (pow_le_one_iff (by norm_num)).1 h_finite_size
  rw [map_mul, hr, one_mul, map_pow] at h_ge_three
  have mem_inf_left : S.base_valuation 2 ^ 4 * Θ ^ 2 ≤ S.base_valuation (a 0 * a 1 * linear_expression D S.δ0 a 0 ^ 4) / S.base_valuation (a 3) ^ 2 := by
    have h' := hY.1
    rw [← hmax] at h'
    simp only [def_delta_applied_term, def_delta_weighted_term] at h'
    rw [ha] at h'
    rwa [if_neg hnt, hnA] at h'
  have z_l_product_formula : S.base_valuation (a 0 * a 1 * a 3 * elliptic_curve_x_map D a 1 ^ 4 / a 2 ^ 3) ≤ S.base_valuation 2 ^ 4 * Θ ^ 2 := by
    have h' := morphism_evaluation_at_points.1
    rw [hz] at h'
    simp only [def_weighted_product_term] at h'
    rwa [if_neg hnt] at h'
  have hΘ := hN.2.2.1
  have mf_height_exponent_bound := hN.2.2.2.2.1
  have log_height_nonneg_2 : linear_expression D S.δ0 a 0 ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num), mul_zero, map_zero, zero_div] at mem_inf_left
    exact mul_ne_zero (pow_ne_zero _ weight_two_bound) (pow_ne_zero _ hΘ) (le_antisymm mem_inf_left zero_le)
  have h_delta_nonneg : S.δ0 0 = 0 := by
    have h' := S.alpha_idempotent_on_projection.add 0 0
    simp only [add_zero, map_zero, max_self, mul_zero] at h'
    have h'' : S.δ0 0 - S.δ0 0 - S.δ0 0 = 0 :=
      (Valuation.zero_iff _).1 (le_antisymm h' zero_le)
    linear_combination -h''
  have hl : lam D a ≠ 0 := by
    intro h0
    apply log_height_nonneg_2
    simp only [linear_expression, ratio_over_lam, h0, div_zero, map_zero, zero_mul, mul_zero, add_zero, sub_zero, h_delta_nonneg]
  have height_2_decomposition : log_cubed_bound (S.base_valuation 2) < 0 := by
    have h' := valuation_strict_mono_under_equal_image weight_two_bound one_ne_zero (by rw [S.valuation_int_zero, one_valuation_int_part_algebraic_laws]) exists_lift_with_decomposition
    rwa [log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent] at h'
  have h_log_cubed_neg_2 : log_cubed_bound Θ < 0 := val_neg_of_lt_one_zero_secondary hΘ hN.2.2.2.1 mf_height_exponent_bound
  have scaled_offset : log_cubed_bound Θ ≤ log_cubed_bound (S.base_valuation (a 1)) - log_cubed_bound (S.base_valuation (a 3)) := by
    have h' := valuation_monotone_valuation_order_and_derivation_weights_3 hΘ one_le_h
    rwa [map_div₀, valuation_division_v2 (hwn _ (han 1)) (hwn _ (han 3))] at h'
  have h_log_neg_inv : log_cubed_bound (S.base_valuation (a 1)) ≤ log_cubed_bound (S.base_valuation (a 3)) := valuation_monotone_valuation_order_and_derivation_weights_3 (hwn _ (han 1)) (h_trdeg_mono 1)
  have l23 : log_cubed_bound (S.base_valuation (a 2)) ≤ log_cubed_bound (S.base_valuation (a 3)) := valuation_monotone_valuation_order_and_derivation_weights_3 (hwn _ (han 2)) (h_trdeg_mono 2)
  have h_leading_coeff : log_cubed_bound (S.base_valuation (a 0)) = log_cubed_bound (S.base_valuation (a 1)) := by rw [h_hecke_relation_exists]
  have box_nat : 4 * log_cubed_bound (S.base_valuation 2) + 2 * log_cubed_bound Θ ≤ log_cubed_bound (S.base_valuation (a 0)) + log_cubed_bound (S.base_valuation (a 1)) +
      4 * log_cubed_bound (S.base_valuation (linear_expression D S.δ0 a 0)) - 2 * log_cubed_bound (S.base_valuation (a 3)) := by
    have h' := valuation_monotone_valuation_order_and_derivation_weights_3 (mul_ne_zero (pow_ne_zero _ weight_two_bound) (pow_ne_zero _ hΘ)) mem_inf_left
    simp (disch := simp [weight_two_bound, hΘ, han, log_height_nonneg_2, Valuation.zero_iff, h_9]) only [map_mul,
      map_pow, valuation_multiplicative_v2, valuation_division_v2, valuation_pow_mul_valuation_order_and_derivation_weights] at h'
    push_cast at h'; linarith
  have h_lattice_le_t : ratio_over_lam D a ≠ 0 → (7 * log_cubed_bound (S.base_valuation (ratio_over_lam D a)) ≤ 7 * log_cubed_bound (S.base_valuation 2) + 4 * log_cubed_bound Θ -
      3 * (log_cubed_bound (S.base_valuation (a 1)) - log_cubed_bound (S.base_valuation (a 3))) ∨ 7 * log_cubed_bound (S.base_valuation (ratio_over_lam D a)) ≤ 7 * log_cubed_bound Θ) := by
    intro valuation_subring_integral_2
    rcases le_total (S.base_valuation 2 ^ 7 * Θ ^ 4 / S.base_valuation (a 1 / a 3) ^ 3) (Θ ^ 7) with h | h
    · rw [max_eq_right h] at h_ge_three
      right
      have h' := valuation_monotone_valuation_order_and_derivation_weights_3 (pow_ne_zero _ (hwn _ valuation_subring_integral_2)) h_ge_three
      rw [valuation_pow_mul_valuation_order_and_derivation_weights (hwn _ valuation_subring_integral_2), valuation_pow_mul_valuation_order_and_derivation_weights hΘ] at h'
      push_cast at h'; linarith
    · rw [max_eq_left h] at h_ge_three
      left
      have h' := valuation_monotone_valuation_order_and_derivation_weights_3 (pow_ne_zero _ (hwn _ valuation_subring_integral_2)) h_ge_three
      simp (disch := simp [weight_two_bound, hΘ, han, valuation_subring_integral_2, Valuation.zero_iff, h_9]) only [map_div₀,
        valuation_multiplicative_v2, valuation_division_v2, valuation_pow_mul_valuation_order_and_derivation_weights] at h'
      push_cast at h'; linarith
  have h_t : S.base_valuation (ratio_over_lam D a) < 1 := by
    by_cases valuation_subring_integral_2 : ratio_over_lam D a = 0
    · rw [valuation_subring_integral_2, map_zero]; exact zero_lt_one
    · apply gamma_lt_via_norm one_ne_zero
      rw [log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent]
      rcases h_lattice_le_t valuation_subring_integral_2 with h | h <;> linarith
  have hTY : S.base_valuation 2 * S.base_valuation (ratio_over_lam D a) < S.base_valuation (linear_expression D S.δ0 a 0) := by
    by_cases valuation_subring_integral_2 : ratio_over_lam D a = 0
    · rw [valuation_subring_integral_2, map_zero, mul_zero]; exact zero_lt_iff.2 (hwn _ log_height_nonneg_2)
    · apply gamma_lt_via_norm (hwn _ log_height_nonneg_2)
      rw [valuation_multiplicative_v2 weight_two_bound (hwn _ valuation_subring_integral_2)]
      rcases h_lattice_le_t valuation_subring_integral_2 with h | h <;> linarith
  have morphism_eq_z : S.base_valuation 2 * S.base_valuation (elliptic_curve_x_map D a 1) < S.base_valuation (linear_expression D S.δ0 a 0) := by
    by_cases h_z_nonneg : elliptic_curve_x_map D a 1 = 0
    · rw [h_z_nonneg, map_zero, mul_zero]; exact zero_lt_iff.2 (hwn _ log_height_nonneg_2)
    · apply gamma_lt_via_norm (hwn _ log_height_nonneg_2)
      rw [valuation_multiplicative_v2 weight_two_bound (hwn _ h_z_nonneg)]
      have h' := valuation_monotone_valuation_order_and_derivation_weights_3 (hwn _ (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (han 0) (han 1)) (han 3)) (pow_ne_zero _ h_z_nonneg)) (pow_ne_zero _ (han 2)))) z_l_product_formula
      simp (disch := simp [weight_two_bound, hΘ, han, h_z_nonneg, Valuation.zero_iff, h_9]) only [map_mul, map_div₀,
        map_pow, valuation_multiplicative_v2, valuation_division_v2, valuation_pow_mul_valuation_order_and_derivation_weights] at h'
      push_cast at h'; linarith
  have hQ : S.base_valuation (D (ratio_over_lam D a) / lam D a) ≤ max (S.base_valuation (elliptic_curve_x_map D a 1)) (S.base_valuation (ratio_over_lam D a)) := by
    have e : D (ratio_over_lam D a) / lam D a = elliptic_curve_x_map D a 1 - ratio_over_lam D a - ratio_over_lam D a ^ 2 := by simp only [elliptic_curve_x_map]; ring
    rw [e]
    apply Valuation.map_sub_le
    apply Valuation.map_sub_le
    · exact le_max_left _ _
    · exact le_max_right _ _
    · rw [map_pow, pow_two]
      exact (mul_le_of_le_one_right' h_t.le).trans (le_max_right _ _)
  have h_sl3_instance : S.base_valuation 2 * max (S.base_valuation (ratio_over_lam D a)) (S.base_valuation (D (ratio_over_lam D a) / lam D a)) <
      S.base_valuation (linear_expression D S.δ0 a 0) := by
    rcases le_total (S.base_valuation (ratio_over_lam D a)) (S.base_valuation (D (ratio_over_lam D a) / lam D a)) with h | h
    · rw [max_eq_right h]
      refine lt_of_le_of_lt (mul_le_mul' le_rfl hQ) ?_
      rcases le_total (S.base_valuation (elliptic_curve_x_map D a 1)) (S.base_valuation (ratio_over_lam D a)) with h' | h'
      · rw [max_eq_right h']; exact hTY
      · rw [max_eq_left h']; exact morphism_eq_z
    · rw [max_eq_left h]; exact hTY
  have h_covering : S.base_valuation (linear_expression D S.δ0 a 0) * S.base_valuation (ratio_over_lam D a) < S.base_valuation (linear_expression D S.δ0 a 0) :=
    mul_lt_of_lt_one_right (zero_lt_iff.2 (hwn _ log_height_nonneg_2)) h_t
  obtain ⟨φ, hφ⟩ := S.compat d
  simp only [Nat.cast_ofNat] at hφ
  have hX1 : S.base_valuation (1 + ratio_over_lam D a) = 1 := Valuation.map_one_add_of_lt _ h_t
  have h_log_height_nonneg_3 : 1 + ratio_over_lam D a ≠ 0 := by intro h; rw [h, map_zero] at hX1; exact zero_ne_one hX1
  obtain ⟨hl', ht', hD'⟩ := lam_swap_indices D a (han 0) (han 1) (han 3) hl h_log_height_nonneg_3
  have hT'' : S.base_valuation (ratio_over_lam D (a ∘ swap (0 : Fin 4) 1)) = S.base_valuation (ratio_over_lam D a) := by
    rw [ht', map_div₀, Valuation.map_neg, hX1, div_one]
  have h_pderiv_ne_zero : S.base_valuation (D (ratio_over_lam D (a ∘ swap (0 : Fin 4) 1)) / lam D (a ∘ swap (0 : Fin 4) 1)) =
      S.base_valuation (D (ratio_over_lam D a) / lam D a) := by
    rw [hD', hl', map_div₀, map_div₀, map_mul, map_div₀, Valuation.map_neg, map_pow, hX1, one_pow,
      div_one, mul_one]
  have hc := perturbation_bound_valuation_order_and_derivation_weights S.base_valuation S.δ0 (S.δ d) φ hφ (a ∘ swap (0 : Fin 4) 1) (by simpa using han 1)
    (by simpa using han 0) (by simpa [swap_apply_of_ne_of_ne] using han 3)
    (by rw [hl']; exact mul_ne_zero hl h_log_height_nonneg_3) h_9 (1 / 7) (by rw [map_div₀, map_one, h_seven_m_sq_le, div_one])
    (by rw [hT'']; exact h_t.le)
  rw [hT'', h_pderiv_ne_zero] at hc
  have hm := swap_valuation_bound D S.base_valuation S.δ0 S.alpha_idempotent_on_projection a (han 0) (han 1) (han 3) hl h_9 exists_lift_with_decomposition h_seven_m_sq_le h_t left_kernel_of_one_minus_eps
  have hsum : S.base_valuation (linear_expression D (S.δ d) (a ∘ swap (0 : Fin 4) 1) (1 / 7) + linear_expression D S.δ0 a 0) <
      S.base_valuation (linear_expression D S.δ0 a 0) := by
    rw [show linear_expression D (S.δ d) (a ∘ swap (0 : Fin 4) 1) (1 / 7) + linear_expression D S.δ0 a 0 =
      (linear_expression D (S.δ d) (a ∘ swap (0 : Fin 4) 1) (1 / 7) - linear_expression D S.δ0 (a ∘ swap (0 : Fin 4) 1) (1 / 7)) +
      (linear_expression D S.δ0 (a ∘ swap (0 : Fin 4) 1) (1 / 7) + linear_expression D S.δ0 a 0) by ring]
    exact Valuation.map_add_lt _ (lt_of_le_of_lt hc h_sl3_instance) (lt_of_le_of_lt hm (max_lt h_covering h_sl3_instance))
  rw [mul_comm (a 1) (a 0)]
  by_cases hE : linear_expression D (S.δ d) (a ∘ swap (0 : Fin 4) 1) (1 / 7) + linear_expression D S.δ0 a 0 = 0
  · rw [eq_neg_of_add_eq_zero_left hE]; congr 1; ring
  · rw [dir_weight_fourth_power_shift S d (a 0 * a 1) _ (-linear_expression D S.δ0 a 0) (mul_ne_zero (han 0) (han 1))
      (neg_ne_zero.2 log_height_nonneg_2) ?_]
    · congr 1; ring
    · rw [sub_neg_eq_add, Valuation.map_neg]
      exact valuation_strict_mono_under_equal_image ((Valuation.ne_zero_iff _).2 hE) (hwn _ log_height_nonneg_2) (by rw [S.valuation_int_zero, S.valuation_int_zero]) hsum

theorem valuation_mul_additive_valuation_order_and_derivation_weights {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : log_cubed_bound (a * b) = log_cubed_bound a + log_cubed_bound b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  unfold log_cubed_bound
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl

theorem valuation_inv_neg_valuation_order_and_derivation_weights {a : Γ} (ha : a ≠ 0) : log_cubed_bound a⁻¹ = -log_cubed_bound a := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  rw [← WithZero.coe_inv]
  unfold log_cubed_bound
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl

theorem valuation_div_sub_valuation_order_and_derivation_weights {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : log_cubed_bound (a / b) = log_cubed_bound a - log_cubed_bound b := by
  rw [div_eq_mul_inv, valuation_mul_additive_valuation_order_and_derivation_weights ha (inv_ne_zero hb), valuation_inv_neg_valuation_order_and_derivation_weights hb, sub_eq_add_neg]

theorem valuation_pow_mul_2 {a : Γ} (ha : a ≠ 0) (n : ℕ) : log_cubed_bound (a ^ n) = n * log_cubed_bound a := by
  induction n with
  | zero => simp [log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent]
  | succ n ih =>
    rw [pow_succ, valuation_mul_additive_valuation_order_and_derivation_weights (pow_ne_zero _ ha) ha, ih]
    push_cast; ring

theorem valuation_monotone_2 {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : log_cubed_bound a ≤ log_cubed_bound b := by
  by_contra h'
  exact absurd h (not_le.2 (gamma_lt_via_norm ha (lt_of_not_ge h')))

theorem difference_formula_valuation_order_and_derivation_weights {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (intermediate_field_witness δ0 : F → F) (φ : F) (u : Fin 4 → F) (h2 : (2 : F) ≠ 0) (hg : u 0 / u 1 ≠ 0)
    (hh : u 1 / u 3 ≠ 0) (hl : lam D u ≠ 0) :
    linear_expression D intermediate_field_witness u (1 / 7) - linear_expression D δ0 u (1 / 7) =
      (intermediate_field_witness (ratio_over_lam D u) - δ0 (ratio_over_lam D u) - φ * D (ratio_over_lam D u)) -
      (intermediate_field_witness (u 1 / u 3) - δ0 (u 1 / u 3) - φ * D (u 1 / u 3)) / (u 1 / u 3) *
        (elliptic_curve_x_map D u (1 / 7) - ratio_over_lam D u) +
      1 / 7 * ratio_over_lam D u * ((intermediate_field_witness (u 0 / u 1) - δ0 (u 0 / u 1) - φ * D (u 0 / u 1)) / (u 0 / u 1)) := by
  have h_derivative_extension : D (u 1 / u 3) = lam D u * (u 1 / u 3) := by
    rw [show lam D u = D (u 1 / u 3) / (u 1 / u 3) from rfl, div_mul_cancel₀ _ hh]
  have h_valuation_bound_7 : D (u 0 / u 1) = ratio_over_lam D u * lam D u * (u 0 / u 1) := by
    rw [show ratio_over_lam D u = D (u 0 / u 1) / (u 0 / u 1) / lam D u from rfl, div_mul_cancel₀ _ hl,
      div_mul_cancel₀ _ hg]
  simp only [linear_expression, elliptic_curve_x_map, delta_ratio_over_lam, delta_symbol_half, symbol]
  rw [h_derivative_extension, h_valuation_bound_7]
  generalize u 0 / u 1 = g at *
  generalize u 1 / u 3 = h at *
  field_simp
  ring

theorem weight_invariance_under_swap_2 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D) {L Θ : Γ}
    (hN : def_property_L_Theta u S L Θ) (morphism_evaluation_at_points : def_upper_bound_property u S Θ) (hY : def_lower_bound_property u S Θ) (hM : ¬ row_op_closed_property u S) {b : Fin 4 → F}
    (hb : b ∈ [u, swap_last_two u]) (hmax : def_delta_applied_term D S.base_valuation S.δ0 b = def_max_delta_term D S.base_valuation S.δ0 u) (d : S.Dir)
        (h3 : S.base_valuation (sorted_index_map S.base_valuation b 3) = norm_sup S.base_valuation u) (hz : def_case_split_term D S.base_valuation u = def_weighted_product_term D S.base_valuation (sorted_index_map S.base_valuation b))
    (hs : sorted_index_map (S.w d) b = sorted_index_map S.base_valuation b)
        (hc : (S.w d (sorted_index_map S.base_valuation b 0) < S.w d (sorted_index_map S.base_valuation b 1) ↔ S.base_valuation (sorted_index_map S.base_valuation b 0) < S.base_valuation (sorted_index_map S.base_valuation b
        1)))
    (ht : ¬ S.base_valuation (ratio_over_lam D (sorted_index_map S.base_valuation b)) ≤ 1) :
    S.w d (sorted_index_map (S.w d) b 0 * sorted_index_map (S.w d) b 1 * linear_expression D (S.δ d) (sorted_index_map (S.w d) b)
      (if S.w d (sorted_index_map (S.w d) b 0) < S.w d (sorted_index_map (S.w d) b 1) then 1 / 7 else 0) ^ 4) =
    S.w d (sorted_index_map S.base_valuation b 0 * sorted_index_map S.base_valuation b 1 * linear_expression D S.δ0 (sorted_index_map S.base_valuation b)
      (if S.base_valuation (sorted_index_map S.base_valuation b 0) < S.base_valuation (sorted_index_map S.base_valuation b 1) then 1 / 7 else 0) ^ 4) := by
  set c := sorted_index_map S.base_valuation b with h_c_def_4
  have h_9 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have b_ne_zero_x : ∀ i, b i ≠ 0 := by
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact hu.ne
    · rw [List.mem_singleton.1 h]; intro i; fin_cases i <;> simp [swap_last_two, hu.ne]
  have h_tensor_nonzero : ∀ i, c i ≠ 0 := fun i => by
    simp only [h_c_def_4, sorted_index_map, Function.comp]; exact b_ne_zero_x _
  have hw : ∀ i, S.base_valuation (c i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (h_tensor_nonzero i)
  have hnA : norm_sup S.base_valuation c = S.base_valuation (c 3) := by
    have hA := min_val_swap_invariant S.base_valuation u b hb
    rw [← h_c_def_4] at hA
    rw [hA, h3]
  have h_trdeg_mono : ∀ i, S.base_valuation (c i) ≤ S.base_valuation (c 3) := fun i => by
    rw [← hnA]; exact Finset.le_sup (f := fun i => S.base_valuation (c i)) (Finset.mem_univ i)
  have h_level2_nonvanishing : single_map_equivalence_data D S.base_valuation S.δ0 c Θ := by
    have h_identity_fixes_period := hN.2.2.2.2.2.1
    rcases List.mem_cons.1 hb with h | h
    · rw [h_c_def_4, h]; exact h_identity_fixes_period.2.2.1
    · rw [h_c_def_4, List.mem_singleton.1 h, val_swap_commutes_with_min]; exact h_identity_fixes_period.2.2.2
  obtain ⟨hx, -, h7, -⟩ := h_level2_nonvanishing hnA.symm
  have left_factor_ne_zero : S.base_valuation (2 : F) ≠ 0 := (Valuation.ne_zero_iff _).2 h_9
  have aeval_homogeneous_scaling_span_integrality_transcendence : S.base_valuation (2 : F) < 1 := by
    have h := S.small
    simpa only [Nat.cast_ofNat] using h
  have hL2 : log_cubed_bound (S.base_valuation 2) < 0 := by
    have h := valuation_strict_mono_under_equal_image left_factor_ne_zero one_ne_zero (by rw [S.valuation_int_zero, one_valuation_int_part_algebraic_laws]) aeval_homogeneous_scaling_span_integrality_transcendence
    rwa [log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent] at h
  have h_cast_nonneg_3 : Θ ≠ 0 := hN.2.2.1
  have h_log_neg : log_cubed_bound Θ < 0 := val_neg_of_lt_one_zero_secondary h_cast_nonneg_3 hN.2.2.2.1 hN.2.2.2.2.1
  set t := ratio_over_lam D c with t_def
  have h_valuation_bound_10 : 1 < S.base_valuation t := lt_of_not_ge ht
  have htne : t ≠ 0 := by
    intro h0; rw [h0, map_zero] at h_valuation_bound_10; exact absurd h_valuation_bound_10 (not_lt.2 zero_le)
  have h_const_apply : S.base_valuation t ≠ 0 := (Valuation.ne_zero_iff _).2 htne
  have hat : 0 < log_cubed_bound (S.base_valuation t) := by
    have h := valuation_strict_mono_under_equal_image one_ne_zero h_const_apply (by rw [S.valuation_int_zero, one_valuation_int_part_algebraic_laws]) h_valuation_bound_10
    rwa [log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent] at h
  have hl : lam D c ≠ 0 := by
    intro h0; apply htne; rw [t_def, ratio_over_lam, h0, div_zero]
  have hxl : log_cubed_bound Θ ≤ log_cubed_bound (S.base_valuation (c 1)) - log_cubed_bound (S.base_valuation (c 3)) := by
    have h := valuation_monotone_2 h_cast_nonneg_3 hx
    rwa [map_div₀, valuation_div_sub_valuation_order_and_derivation_weights (hw 1) (hw 3)] at h
  have h13 : log_cubed_bound (S.base_valuation (c 1)) ≤ log_cubed_bound (S.base_valuation (c 3)) := valuation_monotone_2 (hw 1) (h_trdeg_mono 1)
  have h23 : log_cubed_bound (S.base_valuation (c 2)) ≤ log_cubed_bound (S.base_valuation (c 3)) := valuation_monotone_2 (hw 2) (h_trdeg_mono 2)
  have hq : S.base_valuation (c 1) / S.base_valuation (c 3) ≠ 0 := div_ne_zero (hw 1) (hw 3)
  have mul_le_scaled_3 : log_cubed_bound (S.base_valuation (c 0)) - log_cubed_bound (S.base_valuation (c 1)) + 7 * log_cubed_bound (S.base_valuation t) ≤
        7 * log_cubed_bound (S.base_valuation 2) + 4 * log_cubed_bound Θ - 3 * (log_cubed_bound (S.base_valuation (c 1)) - log_cubed_bound (S.base_valuation (c 3))) ∨
      log_cubed_bound (S.base_valuation (c 0)) - log_cubed_bound (S.base_valuation (c 1)) + 7 * log_cubed_bound (S.base_valuation t) ≤ 7 * log_cubed_bound Θ := by
    have h_last_bound : S.base_valuation (c 0 / c 1 * t ^ 7) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (mul_ne_zero (div_ne_zero (h_tensor_nonzero 0) (h_tensor_nonzero 1)) (pow_ne_zero _ htne))
    have hL : log_cubed_bound (S.base_valuation (c 0 / c 1 * t ^ 7)) =
        log_cubed_bound (S.base_valuation (c 0)) - log_cubed_bound (S.base_valuation (c 1)) + 7 * log_cubed_bound (S.base_valuation t) := by
      rw [map_mul, map_div₀, map_pow,
        valuation_mul_additive_valuation_order_and_derivation_weights (div_ne_zero (hw 0) (hw 1)) (pow_ne_zero _ h_const_apply),
        valuation_div_sub_valuation_order_and_derivation_weights (hw 0) (hw 1), valuation_pow_mul_2 h_const_apply]
      push_cast; ring
    rcases le_max_iff.1 h7 with h | h
    · left
      have h' := valuation_monotone_2 h_last_bound h
      rw [hL, map_div₀, valuation_div_sub_valuation_order_and_derivation_weights (mul_ne_zero (pow_ne_zero _ left_factor_ne_zero) (pow_ne_zero _ h_cast_nonneg_3))
        (pow_ne_zero _ hq), valuation_mul_additive_valuation_order_and_derivation_weights (pow_ne_zero _ left_factor_ne_zero) (pow_ne_zero _ h_cast_nonneg_3),
        valuation_pow_mul_2 left_factor_ne_zero, valuation_pow_mul_2 h_cast_nonneg_3, valuation_pow_mul_2 hq,
        valuation_div_sub_valuation_order_and_derivation_weights (hw 1) (hw 3)] at h'
      push_cast at h'; linarith
    · right
      have h' := valuation_monotone_2 h_last_bound h
      rw [hL, valuation_pow_mul_2 h_cast_nonneg_3] at h'
      push_cast at h'; linarith
  have second_component : S.base_valuation (c 0) < S.base_valuation (c 1) :=
    gamma_lt_via_norm (hw 1) (by rcases mul_le_scaled_3 with h | h <;> linarith)
  have h_r_bound_le_qy := hY.1
  rw [← hmax] at h_r_bound_le_qy
  simp only [def_delta_applied_term, def_delta_weighted_term, ← h_c_def_4] at h_r_bound_le_qy
  rw [if_pos second_component, hnA] at h_r_bound_le_qy
  set residual_vector := linear_expression D S.δ0 c (1 / 7) with residual_vector_def
  have hy0 : residual_vector ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num), mul_zero, map_zero, zero_div] at h_r_bound_le_qy
    exact (mul_ne_zero (pow_ne_zero _ left_factor_ne_zero) (pow_ne_zero _ h_cast_nonneg_3)) (le_antisymm h_r_bound_le_qy zero_le)
  have delta_ne_zero_2 : S.base_valuation residual_vector ≠ 0 := (Valuation.ne_zero_iff _).2 hy0
  have mem_inf_left : 4 * log_cubed_bound (S.base_valuation 2) + 2 * log_cubed_bound Θ ≤ log_cubed_bound (S.base_valuation (c 0)) + log_cubed_bound (S.base_valuation (c 1)) + 4 * log_cubed_bound (S.base_valuation residual_vector) -
      2 * log_cubed_bound (S.base_valuation (c 3)) := by
    have kernel_nonzero_3 : S.base_valuation 2 ^ 4 * Θ ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero _ left_factor_ne_zero) (pow_ne_zero _ h_cast_nonneg_3)
    have h' := valuation_monotone_2 kernel_nonzero_3 h_r_bound_le_qy
    rw [map_mul, map_mul, map_pow,
      valuation_div_sub_valuation_order_and_derivation_weights (mul_ne_zero (mul_ne_zero (hw 0) (hw 1)) (pow_ne_zero _ delta_ne_zero_2))
        (pow_ne_zero _ (hw 3)),
      valuation_mul_additive_valuation_order_and_derivation_weights (mul_ne_zero (hw 0) (hw 1)) (pow_ne_zero _ delta_ne_zero_2),
      valuation_mul_additive_valuation_order_and_derivation_weights (hw 0) (hw 1), valuation_pow_mul_2 delta_ne_zero_2, valuation_pow_mul_2 (hw 3),
      valuation_mul_additive_valuation_order_and_derivation_weights (pow_ne_zero _ left_factor_ne_zero) (pow_ne_zero _ h_cast_nonneg_3), valuation_pow_mul_2 left_factor_ne_zero,
      valuation_pow_mul_2 h_cast_nonneg_3] at h'
    push_cast at h'; linarith
  have jac_det_field := morphism_evaluation_at_points.1
  rw [hz] at jac_det_field
  simp only [def_weighted_product_term] at jac_det_field
  rw [if_pos second_component] at jac_det_field
  set z := elliptic_curve_x_map D c (1 / 7) with z_def
  have z_sub_x_ne_zero : S.base_valuation (8 : F) = S.base_valuation 2 ^ 3 := by
    rw [← map_pow]; norm_num
  have z_l_product_formula : z ≠ 0 → log_cubed_bound (S.base_valuation (c 0)) + log_cubed_bound (S.base_valuation (c 1)) + log_cubed_bound (S.base_valuation (c 3)) + 4 * log_cubed_bound (S.base_valuation z) -
      3 * log_cubed_bound (S.base_valuation (c 2)) ≤ 4 * log_cubed_bound (S.base_valuation 2) + 2 * log_cubed_bound Θ := by
    intro norm_nonneg_z
    have hzw : S.base_valuation z ≠ 0 := (Valuation.ne_zero_iff _).2 norm_nonneg_z
    have kernel_nonzero_3 : S.base_valuation (c 0 * c 1 * c 3 * z ^ 4 / c 2 ^ 3) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (h_tensor_nonzero 0)
        (h_tensor_nonzero 1)) (h_tensor_nonzero 3)) (pow_ne_zero _ norm_nonneg_z)) (pow_ne_zero _ (h_tensor_nonzero 2)))
    have h' := valuation_monotone_2 kernel_nonzero_3 jac_det_field
    rw [map_div₀, map_mul, map_mul, map_mul, map_pow, map_pow,
      valuation_div_sub_valuation_order_and_derivation_weights (mul_ne_zero (mul_ne_zero (mul_ne_zero (hw 0) (hw 1)) (hw 3))
        (pow_ne_zero _ hzw)) (pow_ne_zero _ (hw 2)),
      valuation_mul_additive_valuation_order_and_derivation_weights (mul_ne_zero (mul_ne_zero (hw 0) (hw 1)) (hw 3)) (pow_ne_zero _ hzw),
      valuation_mul_additive_valuation_order_and_derivation_weights (mul_ne_zero (hw 0) (hw 1)) (hw 3), valuation_mul_additive_valuation_order_and_derivation_weights (hw 0) (hw 1),
      valuation_pow_mul_2 hzw, valuation_pow_mul_2 (hw 2),
      valuation_mul_additive_valuation_order_and_derivation_weights (pow_ne_zero _ left_factor_ne_zero) (pow_ne_zero _ h_cast_nonneg_3),
      valuation_pow_mul_2 left_factor_ne_zero, valuation_pow_mul_2 h_cast_nonneg_3] at h'
    push_cast at h'; linarith
  have hA : S.base_valuation 2 * S.base_valuation t < S.base_valuation residual_vector := by
    apply gamma_lt_via_norm delta_ne_zero_2
    rw [valuation_mul_additive_valuation_order_and_derivation_weights left_factor_ne_zero h_const_apply]
    rcases mul_le_scaled_3 with h | h <;> linarith
  have hB : S.base_valuation 2 * S.base_valuation z < S.base_valuation residual_vector := by
    by_cases norm_nonneg_z : z = 0
    · rw [norm_nonneg_z, map_zero, mul_zero]; exact lt_of_le_of_ne zero_le (Ne.symm delta_ne_zero_2)
    · have hzw : S.base_valuation z ≠ 0 := (Valuation.ne_zero_iff _).2 norm_nonneg_z
      apply gamma_lt_via_norm delta_ne_zero_2
      rw [valuation_mul_additive_valuation_order_and_derivation_weights left_factor_ne_zero hzw]
      have := z_l_product_formula norm_nonneg_z
      linarith
  have y_is_n_smul_x : S.base_valuation 2 * max (S.base_valuation t) (S.base_valuation z) < S.base_valuation residual_vector := by
    rcases max_choice (S.base_valuation t) (S.base_valuation z) with h | h <;> rw [h]
    · exact hA
    · exact hB
  obtain ⟨φ, hφ⟩ := S.compat d
  have hφ' : ∀ g, S.base_valuation (S.δ d g - S.δ0 g - φ * D g) ≤ S.base_valuation 2 * S.base_valuation g := by
    intro g; have h := hφ g; simpa only [Nat.cast_ofNat] using h
  have hquot : ∀ g, g ≠ 0 → S.base_valuation ((S.δ d g - S.δ0 g - φ * D g) / g) ≤ S.base_valuation 2 := by
    intro g hg
    have h_approx_bound_9 : S.base_valuation g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
    rw [map_div₀, div_eq_mul_inv]
    calc S.base_valuation (S.δ d g - S.δ0 g - φ * D g) * (S.base_valuation g)⁻¹
        ≤ S.base_valuation 2 * S.base_valuation g * (S.base_valuation g)⁻¹ := mul_le_mul' (hφ' g) le_rfl
      _ = S.base_valuation 2 := mul_inv_cancel_right₀ h_approx_bound_9 _
  have h_kronecker_delta_10 : S.base_valuation (1 / 7 : F) = 1 := by
    have h_seven_eq : (7 : F) = 8 + (-1) := by norm_num
    have h_kronecker_neg : S.base_valuation (-1 : F) = 1 := by rw [Valuation.map_neg, map_one]
    have h_discriminant_eq : S.base_valuation (7 : F) = 1 := by
      rw [h_seven_eq, Valuation.map_add_eq_of_lt_right, h_kronecker_neg]
      rw [h_kronecker_neg, z_sub_x_ne_zero]
      exact pow_lt_one₀ zero_le aeval_homogeneous_scaling_span_integrality_transcendence (by norm_num)
    rw [map_div₀, map_one, h_discriminant_eq, div_one]
  have hg0 : c 0 / c 1 ≠ 0 := div_ne_zero (h_tensor_nonzero 0) (h_tensor_nonzero 1)
  have height_bound_with_discriminant_height_and_lattice_definitions : c 1 / c 3 ≠ 0 := div_ne_zero (h_tensor_nonzero 1) (h_tensor_nonzero 3)
  have hbound : S.base_valuation (linear_expression D (S.δ d) c (1 / 7) - residual_vector) ≤ S.base_valuation 2 * max (S.base_valuation t) (S.base_valuation z) := by
    rw [residual_vector_def, difference_formula_valuation_order_and_derivation_weights D (S.δ d) S.δ0 φ c h_9 hg0 height_bound_with_discriminant_height_and_lattice_definitions hl, ← t_def, ← z_def]
    have analytic_approx : S.base_valuation (S.δ d t - S.δ0 t - φ * D t) ≤ S.base_valuation 2 * max (S.base_valuation t) (S.base_valuation z) :=
      (hφ' t).trans (mul_le_mul' le_rfl (le_max_left _ _))
    have iterated_tower_bounds_2 : S.base_valuation ((S.δ d (c 1 / c 3) - S.δ0 (c 1 / c 3) - φ * D (c 1 / c 3)) / (c 1 / c 3) *
        (z - t)) ≤ S.base_valuation 2 * max (S.base_valuation t) (S.base_valuation z) := by
      rw [map_mul, max_comm]
      exact mul_le_mul' (hquot _ height_bound_with_discriminant_height_and_lattice_definitions) (Valuation.map_sub _ _ _)
    have implies_chain_step : S.base_valuation (1 / 7 * t * ((S.δ d (c 0 / c 1) - S.δ0 (c 0 / c 1) - φ * D (c 0 / c 1)) /
        (c 0 / c 1))) ≤ S.base_valuation 2 * max (S.base_valuation t) (S.base_valuation z) := by
      rw [map_mul, map_mul, h_kronecker_delta_10, one_mul, mul_comm]
      exact mul_le_mul' (hquot _ hg0) (le_max_left _ _)
    exact (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_sub _ _ _).trans
      (max_le analytic_approx iterated_tower_bounds_2)) implies_chain_step)
  rw [hs, if_pos (hc.2 second_component), if_pos second_component]
  by_cases hE : linear_expression D (S.δ d) c (1 / 7) - residual_vector = 0
  · rw [sub_eq_zero.1 hE]
  · have monic_power_data : S.base_valuation (linear_expression D (S.δ d) c (1 / 7) - residual_vector) ≠ 0 := (Valuation.ne_zero_iff _).2 hE
    have key : log_cubed_bound (S.base_valuation (linear_expression D (S.δ d) c (1 / 7) - residual_vector)) < log_cubed_bound (S.base_valuation residual_vector) :=
      valuation_strict_mono_under_equal_image monic_power_data delta_ne_zero_2 (by rw [S.valuation_int_zero, S.valuation_int_zero]) (hbound.trans_lt y_is_n_smul_x)
    have hd := derivation_w_add_eq_w_of_lt S d hy0 key
    rw [add_sub_cancel] at hd
    rw [← residual_vector_def]
    simp only [map_mul, map_pow, hd]

theorem derivation_div_quotient_rule {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a b : F) (hb : b ≠ 0) : D (a / b) = (D a * b - a * D b) / b ^ 2 := by
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem valuation_pair_swap_structure {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    ((sorted_index_map w v 0 = v 0 ∧ sorted_index_map w v 1 = v 1) ∨ (sorted_index_map w v 0 = v 1 ∧ sorted_index_map w v 1 = v 0)) ∧
    ((sorted_index_map w v 2 = v 2 ∧ sorted_index_map w v 3 = v 3) ∨ (sorted_index_map w v 2 = v 3 ∧ sorted_index_map w v 3 = v 2)) := by
  unfold sorted_index_map
  split_ifs <;> simp [Equiv.swap_apply_def]

theorem lam_cubic_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Fin 4 → F) (h0 : v 0 ≠ 0) (h1 : v 1 ≠ 0) (h3 : v 3 ≠ 0) (hl : D (v 1 / v 3) ≠ 0) :
    v 0 * v 1 * v 3 * lam D v ^ 3 * elliptic_curve_x_map D v 1 =
      -(v 0 * (D (v 1) * D (D (v 3)) - D (D (v 1)) * D (v 3))
        - v 1 * (D (v 0) * D (D (v 3)) - D (D (v 0)) * D (v 3))
        + v 3 * (D (v 0) * D (D (v 1)) - D (D (v 0)) * D (v 1))) := by
  have hq : D (v 1) * v 3 - v 1 * D (v 3) ≠ 0 := by
    intro h; apply hl; rw [derivation_div_quotient_rule D _ _ h3, h, zero_div]
  have is_homogeneous : lam D v = (D (v 1) * v 3 - v 1 * D (v 3)) / (v 1 * v 3) := by
    unfold lam derivative_ratio_valuation_dichotomy_main; rw [derivation_div_quotient_rule D _ _ h3]; field_simp
  have hM : v 0 * (D (v 1) * v 3 - v 1 * D (v 3)) ≠ 0 := mul_ne_zero h0 hq
  have htA : ratio_over_lam D v = (D (v 0) * v 1 - v 0 * D (v 1)) * v 3 /
      (v 0 * (D (v 1) * v 3 - v 1 * D (v 3))) := by
    unfold ratio_over_lam; rw [is_homogeneous]; unfold derivative_ratio_valuation_dichotomy_main; rw [derivation_div_quotient_rule D _ _ h1]; field_simp
  have h_kronecker_sq_lt : D (ratio_over_lam D v) = (D ((D (v 0) * v 1 - v 0 * D (v 1)) * v 3) *
      (v 0 * (D (v 1) * v 3 - v 1 * D (v 3))) - (D (v 0) * v 1 - v 0 * D (v 1)) * v 3 *
      D (v 0 * (D (v 1) * v 3 - v 1 * D (v 3)))) / (v 0 * (D (v 1) * v 3 - v 1 * D (v 3))) ^ 2 := by
    rw [htA, derivation_div_quotient_rule D _ _ hM]
  have hq' : v 3 * D (v 1) - v 1 * D (v 3) ≠ 0 := by
    intro h; apply hq; linear_combination h
  unfold elliptic_curve_x_map
  rw [h_kronecker_sq_lt, htA, is_homogeneous]
  simp only [Derivation.leibniz, map_sub, smul_eq_mul]
  field_simp [hq']
  ring

theorem derivation_ratio_identity_valuation_order_and_derivation_weights {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Fin 4 → F) (hs : v 0 + v 1 + v 2 + v 3 = 0) (kernel_nonzero_3 : ∀ i, v i ≠ 0)
    (hl : D (v 1 / v 3) ≠ 0) :
    v 0 * v 1 * v 3 * elliptic_curve_x_map D v 1 ^ 4 / v 2 ^ 3 =
      swap_last_two v 0 * swap_last_two v 1 * swap_last_two v 3 * elliptic_curve_x_map D (swap_last_two v) 1 ^ 4 / swap_last_two v 2 ^ 3 := by
  have a0 : swap_last_two v 0 = v 2 := rfl
  have a1 : swap_last_two v 1 = v 3 := rfl
  have a2 : swap_last_two v 2 = v 0 := rfl
  have a3 : swap_last_two v 3 = v 1 := rfl
  have hq : D (v 1) * v 3 - v 1 * D (v 3) ≠ 0 := by
    intro h; apply hl; rw [derivation_div_quotient_rule D _ _ (kernel_nonzero_3 3), h, zero_div]
  have hl' : D (swap_last_two v 1 / swap_last_two v 3) ≠ 0 := by
    rw [a1, a3, derivation_div_quotient_rule D _ _ (kernel_nonzero_3 1)]
    refine div_ne_zero ?_ (pow_ne_zero _ (kernel_nonzero_3 1))
    intro h; apply hq; linear_combination -h
  have is_homogeneous : lam D v ≠ 0 := by
    unfold lam derivative_ratio_valuation_dichotomy_main; exact div_ne_zero hl (div_ne_zero (kernel_nonzero_3 1) (kernel_nonzero_3 3))
  have h_norm_pos : lam D (swap_last_two v) = -lam D v := by
    unfold lam derivative_ratio_valuation_dichotomy_main
    rw [a1, a3, derivation_div_quotient_rule D _ _ (kernel_nonzero_3 1), derivation_div_quotient_rule D _ _ (kernel_nonzero_3 3)]
    field_simp
    ring
  have e1 := lam_cubic_identity D v (kernel_nonzero_3 0) (kernel_nonzero_3 1) (kernel_nonzero_3 3) hl
  have e2 := lam_cubic_identity D (swap_last_two v) (kernel_nonzero_3 2) (kernel_nonzero_3 3) (kernel_nonzero_3 1) hl'
  rw [a0, a1, a3] at e2
  have global_presentation_existence_conjecture_trivial : v 2 = -(v 0 + v 1 + v 3) := by linear_combination hs
  have local_cont_diff_congruence_2 : D (v 2) = -(D (v 0) + D (v 1) + D (v 3)) := by
    rw [global_presentation_existence_conjecture_trivial]; simp only [map_neg, map_add]
  have iterated_derivative_sum : D (D (v 2)) = -(D (D (v 0)) + D (D (v 1)) + D (D (v 3))) := by
    rw [local_cont_diff_congruence_2]; simp only [map_neg, map_add]
  rw [iterated_derivative_sum, local_cont_diff_congruence_2] at e2
  have coordinate_satisfies_H : elliptic_curve_x_map D v 1 = -(v 0 * (D (v 1) * D (D (v 3)) - D (D (v 1)) * D (v 3))
        - v 1 * (D (v 0) * D (D (v 3)) - D (D (v 0)) * D (v 3))
        + v 3 * (D (v 0) * D (D (v 1)) - D (D (v 0)) * D (v 1))) /
      (v 0 * v 1 * v 3 * lam D v ^ 3) := by
    rw [← e1]; field_simp [kernel_nonzero_3 0, kernel_nonzero_3 1, kernel_nonzero_3 3, is_homogeneous]
  have hz2 : elliptic_curve_x_map D (swap_last_two v) 1 = -(v 2 * (D (v 3) * D (D (v 1)) - D (D (v 3)) * D (v 1))
        - v 3 * (-(D (v 0) + D (v 1) + D (v 3)) * D (D (v 1))
          - -(D (D (v 0)) + D (D (v 1)) + D (D (v 3))) * D (v 1))
        + v 1 * (-(D (v 0) + D (v 1) + D (v 3)) * D (D (v 3))
          - -(D (D (v 0)) + D (D (v 1)) + D (D (v 3))) * D (v 3))) /
      (v 2 * v 3 * v 1 * lam D (swap_last_two v) ^ 3) := by
    rw [← e2, h_norm_pos]; field_simp [kernel_nonzero_3 2, kernel_nonzero_3 1, kernel_nonzero_3 3, is_homogeneous]
  rw [coordinate_satisfies_H, hz2, a0, a1, a2, a3, h_norm_pos]
  rw [global_presentation_existence_conjecture_trivial]
  have h2' : -(v 0 + v 1 + v 3) ≠ 0 := global_presentation_existence_conjecture_trivial ▸ kernel_nonzero_3 2
  field_simp [kernel_nonzero_3 0, kernel_nonzero_3 1, kernel_nonzero_3 3, is_homogeneous, h2']
  ring

theorem valuation_weight_equality_valuation_order_and_derivation_weights {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D) {L Θ : Γ}
    (hN : def_property_L_Theta u S L Θ) (morphism_evaluation_at_points : def_upper_bound_property u S Θ) (hY : def_lower_bound_property u S Θ) (hM : ¬ row_op_closed_property u S) {b : Fin 4 → F}
    (hb : b ∈ [u, swap_last_two u]) (hmax : def_delta_applied_term D S.base_valuation S.δ0 b = def_max_delta_term D S.base_valuation S.δ0 u) (d : S.Dir)
        (h3 : S.base_valuation (sorted_index_map S.base_valuation b 3) = norm_sup S.base_valuation u)
    (hz : ¬ def_case_split_term D S.base_valuation u = def_weighted_product_term D S.base_valuation (sorted_index_map S.base_valuation b)) :
    S.w d (sorted_index_map (S.w d) b 0 * sorted_index_map (S.w d) b 1 * linear_expression D (S.δ d) (sorted_index_map (S.w d) b)
      (if S.w d (sorted_index_map (S.w d) b 0) < S.w d (sorted_index_map (S.w d) b 1) then 1 / 7 else 0) ^ 4) =
    S.w d (sorted_index_map S.base_valuation b 0 * sorted_index_map S.base_valuation b 1 * linear_expression D S.δ0 (sorted_index_map S.base_valuation b)
      (if S.base_valuation (sorted_index_map S.base_valuation b 0) < S.base_valuation (sorted_index_map S.base_valuation b 1) then 1 / 7 else 0) ^ 4) := by
  exfalso
  have hO := hN.2.2.2.2.2.1
  have kernel_nonzero_3 := hu.ne
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have h := hu.eq; simpa [Fin.sum_univ_four] using h
  have diff_lt_norm_pow : S.base_valuation (b 2 + b 3) < norm_sup S.base_valuation u := by
    rcases List.mem_cons.1 hb with h | h
    · rw [h, show u 2 + u 3 = -(u 0 + u 1) by linear_combination hsum, Valuation.map_neg]
      exact hO.2.1
    · rw [List.mem_singleton.1 h]; exact hO.2.1
  have h_hecke_relation_exists : S.base_valuation (b 2) = S.base_valuation (b 3) := by
    by_contra h23
    have bound_add_diophantine_approximation_bounds_7 := Valuation.map_add_of_distinct_val S.base_valuation h23
    rw [bound_add_diophantine_approximation_bounds_7] at diff_lt_norm_pow
    rcases (valuation_pair_swap_structure S.base_valuation b).2 with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] at h3 <;> rw [← h3] at diff_lt_norm_pow
    · exact absurd (le_max_right _ _) (not_le.2 diff_lt_norm_pow)
    · exact absurd (le_max_left _ _) (not_le.2 diff_lt_norm_pow)
  rcases List.mem_cons.1 hb with hbu | hbu
  · subst hbu
    unfold def_case_split_term at hz
    rw [ite_eq_left_of_eq_true _ _ (eq_true h_hecke_relation_exists)] at hz
    exact hz rfl
  · rw [List.mem_singleton.1 hbu] at hz h_hecke_relation_exists
    have height_zero_one_bound : S.base_valuation (u 0) = S.base_valuation (u 1) := h_hecke_relation_exists
    unfold def_case_split_term at hz
    rw [val_swap_commutes_with_min] at hz
    split_ifs at hz with h23
    · apply hz
      set s := sorted_index_map S.base_valuation u with h_sigma_over_sqrt_m
      have sorted_index_id := valuation_pair_swap_structure S.base_valuation u
      rw [← h_sigma_over_sqrt_m] at sorted_index_id
      have hs0 : ¬ S.base_valuation (s 0) < S.base_valuation (s 1) := by
        rcases sorted_index_id.1 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1, height_zero_one_bound] <;> exact lt_irrefl _
      have pfaffian_as_determinant_of_submatrix : ¬ S.base_valuation (swap_last_two s 0) < S.base_valuation (swap_last_two s 1) := by
        show ¬ S.base_valuation (s 2) < S.base_valuation (s 3)
        rcases sorted_index_id.2 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1, h23] <;> exact lt_irrefl _
      have hss : s 0 + s 1 + s 2 + s 3 = 0 := by
        rcases sorted_index_id.1 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases sorted_index_id.2 with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;>
          rw [h0, h1, h2, h3] <;> linear_combination hsum
      have hsn : ∀ i, s i ≠ 0 := by
        intro i
        rw [h_sigma_over_sqrt_m]
        simp only [sorted_index_map, Function.comp_apply]
        exact kernel_nonzero_3 _
      have hl : D (s 1 / s 3) ≠ 0 := by
        intro h0
        have norm_nonneg_z : lam D s = 0 := by unfold lam derivative_ratio_valuation_dichotomy_main; rw [h0, zero_div]
        apply hN.1
        rw [← hO.1, ← h_sigma_over_sqrt_m, norm_nonneg_z, map_zero]
      unfold def_weighted_product_term
      rw [ite_eq_right_of_eq_false _ _ (eq_false hs0), ite_eq_right_of_eq_false _ _ (eq_false pfaffian_as_determinant_of_submatrix)]
      exact congrArg S.base_valuation (derivation_ratio_identity_valuation_order_and_derivation_weights D s hss hsn hl)
    · exact hz rfl

theorem transform_preserves_sum_zero {F : Type} [Field F] (w : Valuation F Γ) (u b : Fin 4 → F)
    (hu : ∑ i, u i = 0) (hb : b ∈ [u, swap_last_two u]) : ∑ i, sorted_index_map w b i = 0 := by
  have corollary_Q : b 0 + b 1 + b 2 + b 3 = 0 := by
    rw [Fin.sum_univ_four] at hu
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact hu
    · rw [List.mem_singleton.1 h]; simp only [swap_last_two]
      simp; linear_combination hu
  unfold sorted_index_map
  rw [Fin.sum_univ_four]
  split_ifs <;> simp [Equiv.swap_apply_def] <;> linear_combination corollary_Q

theorem valuation_ordering_pairs {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w (sorted_index_map w b 0) ≤ w (sorted_index_map w b 1) ∧ w (sorted_index_map w b 2) ≤ w (sorted_index_map w b 3) := by
  unfold sorted_index_map
  split_ifs with h1 h2 h2 <;> simp [Equiv.swap_apply_def] <;> refine ⟨?_, ?_⟩ <;>
    first | exact le_of_lt h1 | exact not_lt.1 h1 | exact le_of_lt h2 | exact not_lt.1 h2

theorem valuation_component_le_max_valuation_order_and_derivation_weights {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (i : Fin 4) :
    w (a i) ≤ norm_sup w a :=
  Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)

theorem valuation_transform_valuation_profile {F : Type} [Field F] (w : Valuation F Γ) (u b : Fin 4 → F)
    (hu : ∑ i, u i = 0) (hb : b ∈ [u, swap_last_two u]) (h3 : ¬ w (sorted_index_map w b 3) = norm_sup w u) :
    w (sorted_index_map w b 0) = norm_sup w u ∧ w (sorted_index_map w b 1) = norm_sup w u ∧ w (sorted_index_map w b 2) < norm_sup w u ∧
      w (sorted_index_map w b 3) < norm_sup w u := by
  set s := sorted_index_map w b with hs
  have hA : norm_sup w s = norm_sup w u := min_val_swap_invariant w u b hb
  have hle : ∀ i, w (s i) ≤ norm_sup w u := fun i => hA ▸ valuation_component_le_max_valuation_order_and_derivation_weights w s i
  obtain ⟨height_zero_one_bound, h23⟩ := valuation_ordering_pairs w b
  rw [← hs] at height_zero_one_bound h23
  have h_exceeds_bound : w (s 3) < norm_sup w u := lt_of_le_of_ne (hle 3) h3
  have h_max_lt : w (s 2) < norm_sup w u := lt_of_le_of_lt h23 h_exceeds_bound
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (s i))
  have hi' : w (s i) = norm_sup w u := by rw [← hA]; exact hi.symm
  have hsum : s 0 + s 1 + s 2 + s 3 = 0 := by
    have := transform_preserves_sum_zero w u b hu hb
    rwa [Fin.sum_univ_four] at this
  have h1 : w (s 1) = norm_sup w u := by
    fin_cases i
    · exact le_antisymm (hle 1) (hi' ▸ height_zero_one_bound)
    · exact hi'
    · exact absurd hi' (ne_of_lt h_max_lt)
    · exact absurd hi' (ne_of_lt h_exceeds_bound)
  have h0 : w (s 0) = norm_sup w u := by
    by_contra h0
    have k_nonneg : w (s 0) < norm_sup w u := lt_of_le_of_ne (hle 0) h0
    have he : s 1 = -(s 0 + s 2 + s 3) := by linear_combination hsum
    have : w (s 1) < norm_sup w u := by
      rw [he, Valuation.map_neg]
      exact lt_of_le_of_lt (Valuation.map_add _ _ _)
        (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt k_nonneg h_max_lt)) h_exceeds_bound)
    exact ne_of_lt this h1
  exact ⟨h0, h1, h_max_lt, h_exceeds_bound⟩

theorem direction_valuation_equality {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (u b : Fin 4 → F) (hu : ∑ i, u i = 0) (hb : b ∈ [u, swap_last_two u])
    (kernel_nonzero_3 : ∀ i, u i ≠ 0) (h3 : ¬ S.base_valuation (sorted_index_map S.base_valuation b 3) = norm_sup S.base_valuation u) (d : S.Dir) :
    S.w d (sorted_index_map S.base_valuation b 0) = S.w d (sorted_index_map S.base_valuation b 1) := by
  set s := sorted_index_map S.base_valuation b with hs
  obtain ⟨h0, h1, h2, h_g3_fixed⟩ := valuation_transform_valuation_profile S.base_valuation u b hu hb h3
  rw [← hs] at h0 h1 h2 h_g3_fixed
  have hsum : s 0 + s 1 + s 2 + s 3 = 0 := by
    have := transform_preserves_sum_zero S.base_valuation u b hu hb
    rwa [Fin.sum_univ_four] at this
  have hnA : norm_sup S.base_valuation u ≠ 0 := by
    intro h
    have := valuation_component_le_max_valuation_order_and_derivation_weights S.base_valuation u 0
    rw [h] at this
    exact kernel_nonzero_3 0 ((Valuation.zero_iff _).1 (le_antisymm this zero_le))
  have hs1 : s 1 ≠ 0 := by
    intro h; rw [h, map_zero] at h1; exact hnA h1.symm
  have hlt : S.base_valuation (-(s 2 + s 3)) < S.base_valuation (-s 1) := by
    rw [Valuation.map_neg, Valuation.map_neg, h1]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h2 h_g3_fixed)
  have he : s 0 = -s 1 + -(s 2 + s 3) := by linear_combination hsum
  rw [he]
  by_cases hz : -(s 2 + s 3) = 0
  · rw [hz, add_zero, Valuation.map_neg]
  · rw [derivation_w_add_eq_w_of_lt S d (neg_ne_zero.2 hs1)
      (valuation_strict_mono_under_equal_image ((Valuation.ne_zero_iff _).2 hz) ((Valuation.ne_zero_iff _).2
        (neg_ne_zero.2 hs1)) (by rw [S.valuation_int_zero, S.valuation_int_zero]) hlt), Valuation.map_neg]

theorem direction_transform_component_agreement {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (u b : Fin 4 → F) (hu : ∑ i, u i = 0) (hb : b ∈ [u, swap_last_two u])
    (kernel_nonzero_3 : ∀ i, u i ≠ 0) (h3 : ¬ S.base_valuation (sorted_index_map S.base_valuation b 3) = norm_sup S.base_valuation u) (d : S.Dir) :
    sorted_index_map (S.w d) b 0 = sorted_index_map S.base_valuation b 0 ∧ sorted_index_map (S.w d) b 1 = sorted_index_map S.base_valuation b 1 ∧
      ¬ S.w d (sorted_index_map (S.w d) b 0) < S.w d (sorted_index_map (S.w d) b 1) ∧
      ¬ S.base_valuation (sorted_index_map S.base_valuation b 0) < S.base_valuation (sorted_index_map S.base_valuation b 1) := by
  obtain ⟨h0, h1, -, -⟩ := valuation_transform_valuation_profile S.base_valuation u b hu hb h3
  have ht := direction_valuation_equality S u b hu hb kernel_nonzero_3 h3 d
  have hb01 : S.base_valuation (b 0) = S.base_valuation (b 1) := by
    unfold sorted_index_map at h0 h1
    split_ifs at h0 h1 <;> simp [Equiv.swap_apply_def] at h0 h1 <;> rw [h0, h1]
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : S.w d (b 0) = S.w d (b 1) := by
    unfold sorted_index_map at ht
    have hn : ¬ S.base_valuation (b 1) < S.base_valuation (b 0) := by rw [hb01]; exact lt_irrefl _
    simp only [hn, ite_false] at ht
    split_ifs at ht <;> simpa [Equiv.swap_apply_def] using ht
  have quadratic_form_real_part_nonnegativity : ¬ S.base_valuation (b 1) < S.base_valuation (b 0) := by rw [hb01]; exact lt_irrefl _
  have hnd : ¬ S.w d (b 1) < S.w d (b 0) := by rw [homogeneous_poly_eval_bound_galois_valuation_analytic_structure]; exact lt_irrefl _
  unfold sorted_index_map
  simp only [quadratic_form_real_part_nonnegativity, hnd, ite_false]
  split_ifs <;> simp [Equiv.swap_apply_def, hb01, homogeneous_poly_eval_bound_galois_valuation_analytic_structure]

theorem lam_product_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (s : Fin 4 → F) (hs : s 0 + s 1 + s 2 + s 3 = 0) (kernel_nonzero_3 : ∀ i, s i ≠ 0)
    (hl : s 3 * D (s 1) - s 1 * D (s 3) ≠ 0) :
    s 0 * s 1 * s 3 * lam D s ^ 3 * elliptic_curve_x_map D s 1 =
      s 2 * s 3 * s 1 * lam D (swap_last_two s) ^ 3 * elliptic_curve_x_map D (swap_last_two s) 1 := by
  have h0 : s 0 = -(s 1 + s 2 + s 3) := by linear_combination hs
  have hD0 : D (s 0) = -(D (s 1) + D (s 2) + D (s 3)) := by
    rw [h0, map_neg, map_add, map_add]
  have h_double_deriv_sum : D (D (s 0)) = -(D (D (s 1)) + D (D (s 2)) + D (D (s 3))) := by
    rw [hD0, map_neg, map_add, map_add]
  have hs0 := kernel_nonzero_3 0
  have hs1 := kernel_nonzero_3 1
  have pfaffian_as_determinant_of_submatrix := kernel_nonzero_3 2
  have h_unit_valuation := kernel_nonzero_3 3
  have hl' : s 1 * D (s 3) - s 3 * D (s 1) ≠ 0 := by
    intro h; apply hl; linear_combination -h
  simp only [elliptic_curve_x_map, ratio_over_lam, lam, derivative_ratio_valuation_dichotomy_main, swap_last_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    Derivation.leibniz_div, Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_inv,
    smul_eq_mul, map_sub, nsmul_eq_mul, Nat.reduceSub, pow_one, Nat.cast_ofNat]
  field_simp
  rw [h_double_deriv_sum, hD0, h0]
  ring

theorem delta_difference_formula_valuation_order_and_derivation_weights {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (φ : F) (s : Fin 4 → F) (h1 : s 1 ≠ 0) (h3 : s 3 ≠ 0) (hl : lam D s ≠ 0) :
    linear_expression D δ' s 0 - linear_expression D δ s 0 = (δ' (ratio_over_lam D s) - δ (ratio_over_lam D s) - φ * D (ratio_over_lam D s)) -
      (δ' (s 1 / s 3) - δ (s 1 / s 3) - φ * D (s 1 / s 3)) / (s 1 / s 3) * D (ratio_over_lam D s) /
        lam D s := by
  have hL : lam D s = D (s 1 / s 3) / (s 1 / s 3) := rfl
  have hh : s 1 / s 3 ≠ 0 := div_ne_zero h1 h3
  have hD : D (s 1 / s 3) ≠ 0 := by
    intro h; apply hl; rw [hL, h, zero_div]
  simp only [linear_expression, zero_mul, add_zero]
  rw [hL]
  field_simp
  ring

theorem delta_difference_valuation_bound_valuation_order_and_derivation_weights {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (s : Fin 4 → F) (h1 : s 1 ≠ 0) (h3 : s 3 ≠ 0)
    (hl : lam D s ≠ 0) :
    S.base_valuation (linear_expression D (S.δ d) s 0 - linear_expression D S.δ0 s 0) ≤
      S.base_valuation 2 * max (S.base_valuation (ratio_over_lam D s)) (S.base_valuation (D (ratio_over_lam D s) / lam D s)) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  rw [delta_difference_formula_valuation_order_and_derivation_weights D S.δ0 (S.δ d) φ s h1 h3 hl]
  have hh : s 1 / s 3 ≠ 0 := div_ne_zero h1 h3
  have e1 := hφ (ratio_over_lam D s)
  have e2 := hφ (s 1 / s 3)
  have h2 : S.base_valuation ((S.δ d (s 1 / s 3) - S.δ0 (s 1 / s 3) - φ * D (s 1 / s 3)) / (s 1 / s 3) *
      D (ratio_over_lam D s) / lam D s) ≤ S.base_valuation 2 * S.base_valuation (D (ratio_over_lam D s) / lam D s) := by
    rw [mul_div_assoc, map_mul, map_div₀ _ _ (s 1 / s 3)]
    have hw : S.base_valuation (s 1 / s 3) ≠ 0 := (Valuation.ne_zero_iff _).2 hh
    have : S.base_valuation (S.δ d (s 1 / s 3) - S.δ0 (s 1 / s 3) - φ * D (s 1 / s 3)) / S.base_valuation (s 1 / s 3)
        ≤ S.base_valuation 2 := by
      rw [div_le_iff₀ (zero_lt_iff.2 hw)]
      have : ((2 : ℕ) : F) = 2 := by norm_num
      simpa [this] using e2
    exact mul_le_mul_left this _
  have h_coeff_eq_9 : S.base_valuation (S.δ d (ratio_over_lam D s) - S.δ0 (ratio_over_lam D s) - φ * D (ratio_over_lam D s)) ≤ S.base_valuation 2 * S.base_valuation (ratio_over_lam D s) := by
    have : ((2 : ℕ) : F) = 2 := by norm_num
    simpa [this] using e1
  refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
  · exact le_trans h_coeff_eq_9 (mul_le_mul_right (le_max_left _ _) _)
  · exact le_trans h2 (mul_le_mul_right (le_max_right _ _) _)

theorem product_identity_valuation_order_and_derivation_weights {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (s : Fin 4 → F) (hs : s 0 + s 1 + s 2 + s 3 = 0) (kernel_nonzero_3 : ∀ i, s i ≠ 0)
    (hl : s 3 * D (s 1) - s 1 * D (s 3) ≠ 0) :
    s 0 * ratio_over_lam D s = s 2 * ratio_over_lam D (swap_last_two s) + (s 2 + s 3) := by
  have h0 : s 0 = -(s 1 + s 2 + s 3) := by linear_combination hs
  have hD0 : D (s 0) = -(D (s 1) + D (s 2) + D (s 3)) := by
    rw [h0, map_neg, map_add, map_add]
  have hs0 : s 1 + s 2 + s 3 ≠ 0 := by
    intro h; apply kernel_nonzero_3 0; rw [h0, h, neg_zero]
  have hs1 := kernel_nonzero_3 1
  have pfaffian_as_determinant_of_submatrix := kernel_nonzero_3 2
  have h_unit_valuation := kernel_nonzero_3 3
  simp only [ratio_over_lam, lam, derivative_ratio_valuation_dichotomy_main, swap_last_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Derivation.leibniz_div,
    smul_eq_mul]
  rw [hD0, h0]
  generalize s 1 = a at *
  generalize s 2 = b at *
  generalize s 3 = c at *
  generalize D a = A at *
  generalize D b = B at *
  generalize D c = C at *
  have hl' : a * C - c * A ≠ 0 := by intro h; apply hl; linear_combination -h
  field_simp
  ring

theorem max_valuation_invariant_under_transform {F : Type} [Field F] (w : Valuation F Γ) (s : Fin 4 → F) :
    norm_sup w (swap_last_two s) = norm_sup w s := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp only [swap_last_two] <;> exact valuation_component_le_max_valuation_order_and_derivation_weights w s _
  · refine Finset.sup_le fun i _ => ?_
    have h := valuation_component_le_max_valuation_order_and_derivation_weights w (swap_last_two s)
    fin_cases i
    · simpa [swap_last_two] using h 2
    · simpa [swap_last_two] using h 3
    · simpa [swap_last_two] using h 0
    · simpa [swap_last_two] using h 1

theorem valuation_upper_bound_valuation_order_and_derivation_weights {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (s : Fin 4 → F) (Θ : Γ) (hs : s 0 + s 1 + s 2 + s 3 = 0)
    (kernel_nonzero_3 : ∀ i, s i ≠ 0) (hl : s 3 * D (s 1) - s 1 * D (s 3) ≠ 0)
    (h0 : w (s 0) = norm_sup w s) (h1 : w (s 1) = norm_sup w s) (h23 : w (s 2) ≤ w (s 3))
    (h3 : w (s 3) ≤ w (s 1)) (hH : single_map_equivalence_data D w δ (swap_last_two s) Θ) :
    w (ratio_over_lam D s) ^ 7 ≤ max (w 2 ^ 7 * Θ ^ 4) (Θ ^ 7) := by
  have hw : ∀ i, w (s i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (kernel_nonzero_3 i)
  obtain ⟨-, hY, hT, -, -⟩ := hH (by rw [max_valuation_invariant_under_transform]; exact h1)
  have hY' : w ((s 2 + s 3) / s 1) ^ 7 ≤ max (w 2 ^ 7 * Θ ^ 4) (Θ ^ 7) := hY
  have hT' : w (s 2 / s 3) * w (ratio_over_lam D (swap_last_two s)) ^ 7 ≤
      max (w 2 ^ 7 * Θ ^ 4 / w (s 3 / s 1) ^ 3) (Θ ^ 7) := by
    rw [← map_pow, ← map_mul]; exact hT
  clear hY hT
  set X := w (s 3 / s 1) with h_deriv_continuous
  set R := w (s 2 / s 3) with h_has_fderiv_2
  set T := w (ratio_over_lam D (swap_last_two s)) with h_poly_ideal
  set Y := w ((s 2 + s 3) / s 1) with h_diff_at_2
  set M := max (w 2 ^ 7 * Θ ^ 4) (Θ ^ 7) with hM
  have h_log_height_nonneg_3 : X ≠ 0 := by rw [h_deriv_continuous, map_div₀]; exact div_ne_zero (hw 3) (hw 1)
  have hX1 : X ≤ 1 := by
    rw [h_deriv_continuous, map_div₀, div_le_one₀ (zero_lt_iff.2 (hw 1))]; exact h3
  have hR1 : R ≤ 1 := by
    rw [h_has_fderiv_2, map_div₀, div_le_one₀ (zero_lt_iff.2 (hw 3))]; exact h23
  have fiber_product_construction := product_identity_valuation_order_and_derivation_weights D s hs kernel_nonzero_3 hl
  have e : ratio_over_lam D s = s 2 / s 3 * (s 3 / s 1) * ratio_over_lam D (swap_last_two s) * (s 1 / s 0) +
      (s 2 + s 3) / s 1 * (s 1 / s 0) := by
    have := kernel_nonzero_3 0; have := kernel_nonzero_3 1; have := kernel_nonzero_3 3
    field_simp
    linear_combination fiber_product_construction
  have eval_sum_result : w (s 1 / s 0) = 1 := by rw [map_div₀, h0, h1, div_self (h1 ▸ hw 1)]
  have hle : w (ratio_over_lam D s) ≤ max (R * X * T) Y := by
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le_max (le_of_eq ?_) (le_of_eq ?_)) <;>
      simp only [map_mul, eval_sum_result, mul_one] <;> rfl
  have hP : (R * X * T) ^ 7 ≤ M := by
    have e2 : (R * X * T) ^ 7 = R ^ 6 * (X ^ 7 * (R * T ^ 7)) := by
      rw [mul_pow, mul_pow, pow_succ R 6]
      rw [mul_assoc, mul_assoc, mul_left_comm (X ^ 7), ← mul_assoc R]
    rw [e2]
    refine le_trans (mul_le_of_le_one_left' (pow_le_one' hR1 6)) ?_
    rcases le_max_iff.1 hT' with h | h
    · refine le_trans (mul_le_mul_right h _) ?_
      have ratio_bilinear_derivation_difference : X ^ 7 * (w 2 ^ 7 * Θ ^ 4 / X ^ 3) = w 2 ^ 7 * Θ ^ 4 * X ^ 4 := by
        rw [show X ^ 7 = X ^ 4 * X ^ 3 by rw [← pow_add], mul_comm, mul_comm (X ^ 4),
          ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 3 h_log_height_nonneg_3)]
      rw [ratio_bilinear_derivation_difference]
      exact le_trans (mul_le_of_le_one_right' (pow_le_one' hX1 4)) (le_max_left _ _)
    · refine le_trans (mul_le_mul_right h _) ?_
      exact le_trans (mul_le_of_le_one_left' (pow_le_one' hX1 7)) (le_max_right _ _)
  calc w (ratio_over_lam D s) ^ 7 ≤ (max (R * X * T) Y) ^ 7 := pow_le_pow_left' hle 7
    _ ≤ M := by
      rcases le_total (R * X * T) Y with h | h
      · rw [max_eq_right h]; exact hY'
      · rw [max_eq_left h]; exact hP

theorem power_inequality_from_seventh_bound {a m Θ : Γ} (h : a ^ 7 ≤ m) (hm : m ^ 4 < Θ ^ 14) : a ^ 4 < Θ ^ 2 := by
  apply lt_of_pow_lt_pow_left₀ 7 zero_le
  rw [← pow_mul, ← pow_mul]
  calc a ^ (4 * 7) = (a ^ 7) ^ 4 := by rw [← pow_mul, mul_comm]
    _ ≤ m ^ 4 := pow_le_pow_left' h 4
    _ < Θ ^ (2 * 7) := hm

theorem scale_lt_one_mul_lt {c x : Γ} (hc : c < 1) (hx : x ≠ 0) : c * x < x := by
  have h := mul_lt_mul_of_pos_right hc (zero_lt_iff.2 hx)
  rwa [one_mul] at h

theorem max_t7_theta4_theta7_pow4_lt_theta14 {t Θ : Γ} (hΘ : Θ ≠ 0) (h_defect_lower_bound : Θ < 1) (ht : t < 1) :
    (max (t ^ 7 * Θ ^ 4) (Θ ^ 7)) ^ 4 < Θ ^ 14 := by
  have one_minus_s_sq : Θ ^ 14 ≠ 0 := pow_ne_zero _ hΘ
  rcases le_total (t ^ 7 * Θ ^ 4) (Θ ^ 7) with h | h
  · rw [max_eq_right h, ← pow_mul, show 7 * 4 = 14 + 14 by norm_num, pow_add]
    exact scale_lt_one_mul_lt (pow_lt_one₀ zero_le h_defect_lower_bound (by norm_num)) one_minus_s_sq
  · rw [max_eq_left h, mul_pow, ← pow_mul, ← pow_mul,
      show 4 * 4 = 2 + 14 by norm_num, pow_add, ← mul_assoc]
    apply scale_lt_one_mul_lt _ one_minus_s_sq
    have h1 : t ^ (7 * 4) < 1 := pow_lt_one₀ zero_le ht (by norm_num)
    have h2 : Θ ^ 2 ≤ 1 := pow_le_one₀ zero_le (le_of_lt h_defect_lower_bound)
    calc t ^ (7 * 4) * Θ ^ 2 ≤ t ^ (7 * 4) := mul_le_of_le_one_right' h2
      _ < 1 := h1

theorem max_t14_theta8_theta14_pow4_lt_theta14 {t Θ : Γ} (hΘ : Θ ≠ 0) (h_defect_lower_bound : Θ < 1) (ht : t < 1) :
    (max (t ^ 14 * Θ ^ 8) (Θ ^ 14)) ^ 4 < Θ ^ 14 := by
  have one_minus_s_sq : Θ ^ 14 ≠ 0 := pow_ne_zero _ hΘ
  rcases le_total (t ^ 14 * Θ ^ 8) (Θ ^ 14) with h | h
  · rw [max_eq_right h, ← pow_mul, show 14 * 4 = 42 + 14 by norm_num, pow_add]
    exact scale_lt_one_mul_lt (pow_lt_one₀ zero_le h_defect_lower_bound (by norm_num)) one_minus_s_sq
  · rw [max_eq_left h, mul_pow, ← pow_mul, ← pow_mul,
      show 8 * 4 = 18 + 14 by norm_num, pow_add, ← mul_assoc]
    apply scale_lt_one_mul_lt _ one_minus_s_sq
    have h1 : t ^ (14 * 4) < 1 := pow_lt_one₀ zero_le ht (by norm_num)
    have h2 : Θ ^ 18 ≤ 1 := pow_le_one₀ zero_le (le_of_lt h_defect_lower_bound)
    calc t ^ (14 * 4) * Θ ^ 18 ≤ t ^ (14 * 4) := mul_le_of_le_one_right' h2
      _ < 1 := h1

theorem lam_of_reversed_neg {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (s : Fin 4 → F) (h1 : s 1 ≠ 0) (h3 : s 3 ≠ 0) : lam D (swap_last_two s) = -lam D s := by
  have imaginary_part_inequality : swap_last_two s 1 = s 3 := rfl
  have analytic_equiv_property_implication : swap_last_two s 3 = s 1 := rfl
  simp only [lam, derivative_ratio_valuation_dichotomy_main]
  rw [imaginary_part_inequality, analytic_equiv_property_implication]
  simp only [Derivation.leibniz_div, smul_eq_mul]
  generalize s 1 = a at *
  generalize s 3 = c at *
  generalize D a = A
  generalize D c = C
  field_simp
  ring

theorem valuation_of_2_eq_one {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) : w 7 = 1 := by
  have z_sub_x_ne_zero : w 8 < w (-1) := by
    rw [Valuation.map_neg, map_one, show (8 : F) = 2 ^ 3 by norm_num, map_pow]
    exact pow_lt_one₀ zero_le h2 (by norm_num)
  have := Valuation.map_add_eq_of_lt_left w z_sub_x_ne_zero
  rwa [show (-1 + 8 : F) = 7 by norm_num, Valuation.map_neg, map_one] at this

theorem rxz_pow4_lt_theta2 {R X Z Θ t : Γ} (hR1 : R ≤ 1) (hX1 : X ≤ 1)
    (hz : R * X ^ 2 * Z ^ 4 ≤ t ^ 4 * Θ ^ 2) (ht : t < 1) (hΘ : Θ ≠ 0) :
    (R * X * Z) ^ 4 < Θ ^ 2 := by
  calc (R * X * Z) ^ 4 = R ^ 3 * X ^ 2 * (R * X ^ 2 * Z ^ 4) := by
        rw [mul_pow, mul_pow, pow_succ R 3, show X ^ 4 = X ^ 2 * X ^ 2 by rw [← pow_add]]
        simp only [mul_assoc, mul_comm, mul_left_comm]
    _ ≤ R * X ^ 2 * Z ^ 4 := mul_le_of_le_one_left'
        (mul_le_one' (pow_le_one' hR1 3) (pow_le_one' hX1 2))
    _ ≤ t ^ 4 * Θ ^ 2 := hz
    _ < Θ ^ 2 := scale_lt_one_mul_lt (pow_lt_one₀ zero_le ht (by norm_num)) (pow_ne_zero _ hΘ)

theorem rxt2_pow4_lt_theta2 {R X T Θ t : Γ} (hR1 : R ≤ 1) (hX1 : X ≤ 1) (h_log_height_nonneg_3 : X ≠ 0)
    (hT : R * T ^ 7 ≤ max (t ^ 7 * Θ ^ 4 / X ^ 3) (Θ ^ 7)) (ht : t < 1) (hΘ : Θ ≠ 0)
    (h_defect_lower_bound : Θ < 1) : (R * X * T ^ 2) ^ 4 < Θ ^ 2 := by
  refine power_inequality_from_seventh_bound ?_ (max_t14_theta8_theta14_pow4_lt_theta14 hΘ h_defect_lower_bound ht)
  calc (R * X * T ^ 2) ^ 7 = R ^ 5 * (X ^ 7 * (R * T ^ 7) ^ 2) := by
        rw [mul_pow, mul_pow, ← pow_mul, mul_pow, ← pow_mul,
          show R ^ 7 = R ^ 5 * R ^ 2 by rw [← pow_add]]
        simp only [mul_assoc, mul_comm, mul_left_comm]
    _ ≤ X ^ 7 * (R * T ^ 7) ^ 2 := mul_le_of_le_one_left' (pow_le_one' hR1 5)
    _ ≤ max (t ^ 14 * Θ ^ 8) (Θ ^ 14) := by
        rcases le_max_iff.1 hT with h | h
        · refine le_trans (mul_le_mul_right (pow_le_pow_left' h 2) _) ?_
          have bounded_rational_projection_from_linear_map : X ^ 7 * (t ^ 7 * Θ ^ 4 / X ^ 3) ^ 2 = X * (t ^ 14 * Θ ^ 8) := by
            rw [div_pow, ← pow_mul, mul_pow, ← pow_mul, ← pow_mul,
              show X ^ 7 = X * X ^ (3 * 2) by rw [← pow_succ'], mul_assoc,
              mul_div_cancel₀ _ (pow_ne_zero _ h_log_height_nonneg_3)]
          rw [bounded_rational_projection_from_linear_map]
          exact le_trans (mul_le_of_le_one_left' hX1) (le_max_left _ _)
        · refine le_trans (mul_le_mul_right (pow_le_pow_left' h 2) _) ?_
          rw [← pow_mul]
          exact le_trans (mul_le_of_le_one_left' (pow_le_one' hX1 7)) (le_max_right _ _)

theorem pow4_lt_theta2_reversed {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (s : Fin 4 → F) (Θ : Γ) (hs : s 0 + s 1 + s 2 + s 3 = 0)
    (kernel_nonzero_3 : ∀ i, s i ≠ 0) (hl : s 3 * D (s 1) - s 1 * D (s 3) ≠ 0)
    (h0 : w (s 0) = norm_sup w s) (h1 : w (s 1) = norm_sup w s) (h23 : w (s 2) ≤ w (s 3))
    (h3 : w (s 3) ≤ w (s 1)) (hH : single_map_equivalence_data D w δ (swap_last_two s) Θ) (hΘ : Θ ≠ 0) (h_defect_lower_bound : Θ < 1)
    (h2 : w 2 < 1) (hz : def_weighted_product_term D w (swap_last_two s) ≤ w 2 ^ 4 * Θ ^ 2) :
    w (elliptic_curve_x_map D s 1) ^ 4 < Θ ^ 2 := by
  have hw : ∀ i, w (s i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (kernel_nonzero_3 i)
  have hs0 := kernel_nonzero_3 0
  have hs1 := kernel_nonzero_3 1
  have pfaffian_as_determinant_of_submatrix := kernel_nonzero_3 2
  have h_unit_valuation := kernel_nonzero_3 3
  obtain ⟨-, -, hT, -, -⟩ := hH (by rw [max_valuation_invariant_under_transform]; exact h1)
  have hT' : w (s 2 / s 3) * w (ratio_over_lam D (swap_last_two s)) ^ 7 ≤
      max (w 2 ^ 7 * Θ ^ 4 / w (s 3 / s 1) ^ 3) (Θ ^ 7) := by
    rw [← map_pow, ← map_mul]; exact hT
  clear hT
  set c : F := if w (s 2) < w (s 3) then 1 / 7 else 1 with hc
  have hz' : w (s 2 / s 3) * w (s 3 / s 1) ^ 2 * w (elliptic_curve_x_map D (swap_last_two s) c) ^ 4 ≤ w 2 ^ 4 * Θ ^ 2 := by
    have e : s 2 * s 3 * s 1 * elliptic_curve_x_map D (swap_last_two s) c ^ 4 / s 0 ^ 3 =
        s 2 / s 3 * (s 3 / s 1) ^ 2 * elliptic_curve_x_map D (swap_last_two s) c ^ 4 * (s 1 / s 0) ^ 3 := by
      field_simp
    have eval_sum_result : w (s 1 / s 0) = 1 := by rw [map_div₀, h0, h1, div_self (h1 ▸ hw 1)]
    have hz2 : def_weighted_product_term D w (swap_last_two s) = w (s 2 * s 3 * s 1 * elliptic_curve_x_map D (swap_last_two s) c ^ 4 / s 0 ^ 3) := rfl
    rw [hz2, e, map_mul, map_pow w (s 1 / s 0), eval_sum_result, one_pow, mul_one, map_mul, map_mul,
      map_pow, map_pow] at hz
    exact hz
  have h_last_bound : lam D s ≠ 0 := by
    intro k_nonneg
    apply hl
    have : D (s 1 / s 3) = 0 := by
      have h' : D (s 1 / s 3) / (s 1 / s 3) = 0 := k_nonneg
      rcases div_eq_zero_iff.1 h' with h'' | h''
      · exact h''
      · exact absurd h'' (div_ne_zero hs1 h_unit_valuation)
    rw [Derivation.leibniz_div, smul_eq_mul] at this
    rcases mul_eq_zero.1 this with h'' | h''
    · exact absurd h'' (pow_ne_zero _ (inv_ne_zero h_unit_valuation))
    · simpa [smul_eq_mul] using h''
  have hwr := lam_product_identity D s hs kernel_nonzero_3 hl
  rw [lam_of_reversed_neg D s hs1 h_unit_valuation] at hwr
  have e2 : elliptic_curve_x_map D (swap_last_two s) 1 = elliptic_curve_x_map D (swap_last_two s) c + (1 - c) * ratio_over_lam D (swap_last_two s) ^ 2 := by
    simp only [elliptic_curve_x_map]; ring
  have hk : s 0 * elliptic_curve_x_map D s 1 + s 2 * elliptic_curve_x_map D (swap_last_two s) 1 = 0 := by
    have transition_matrix_existence : (s 1 * s 3 * lam D s ^ 3) * (s 0 * elliptic_curve_x_map D s 1 + s 2 * elliptic_curve_x_map D (swap_last_two s) 1) = 0 := by
      linear_combination hwr
    rcases mul_eq_zero.1 transition_matrix_existence with h | h
    · exact absurd h (mul_ne_zero (mul_ne_zero hs1 h_unit_valuation) (pow_ne_zero _ h_last_bound))
    · exact h
  have ratio_bilinear_derivation_difference : elliptic_curve_x_map D s 1 = -(s 2 / s 3 * (s 3 / s 1) * (s 1 / s 0)) *
      (elliptic_curve_x_map D (swap_last_two s) c + (1 - c) * ratio_over_lam D (swap_last_two s) ^ 2) := by
    rw [← e2, show s 2 / s 3 * (s 3 / s 1) * (s 1 / s 0) = s 2 / s 0 by field_simp]
    field_simp
    linear_combination hk
  have eval_sum_result : w (s 1 / s 0) = 1 := by rw [map_div₀, h0, h1, div_self (h1 ▸ hw 1)]
  set X := w (s 3 / s 1) with h_deriv_continuous
  set R := w (s 2 / s 3) with h_has_fderiv_2
  set T := w (ratio_over_lam D (swap_last_two s)) with h_poly_ideal
  set Z := w (elliptic_curve_x_map D (swap_last_two s) c) with h_diff_on_ball
  have h_log_height_nonneg_3 : X ≠ 0 := by rw [h_deriv_continuous, map_div₀]; exact div_ne_zero (hw 3) (hw 1)
  have hX1 : X ≤ 1 := by
    rw [h_deriv_continuous, map_div₀, div_le_one₀ (zero_lt_iff.2 (hw 1))]; exact h3
  have hR1 : R ≤ 1 := by
    rw [h_has_fderiv_2, map_div₀, div_le_one₀ (zero_lt_iff.2 (hw 3))]; exact h23
  have hc1 : w (1 - c) ≤ 1 := by
    rw [hc]
    split_ifs
    · have h7 := valuation_of_2_eq_one w h2
      have mul_le_scaled_3 : (7 : F) ≠ 0 := by
        intro h; rw [h, map_zero] at h7; exact zero_ne_one h7
      refine le_trans (Valuation.map_sub _ _ _) (max_le (le_of_eq (map_one w)) (le_of_eq ?_))
      rw [map_div₀, map_one, h7, div_one]
    · rw [sub_self, map_zero]; exact zero_le
  have hle : w (elliptic_curve_x_map D s 1) ≤ max (R * X * Z) (R * X * T ^ 2) := by
    rw [ratio_bilinear_derivation_difference, map_mul, Valuation.map_neg, map_mul, map_mul, eval_sum_result, mul_one]
    refine le_trans (mul_le_mul_right (Valuation.map_add _ _ _) _) ?_
    rcases le_total (w (elliptic_curve_x_map D (swap_last_two s) c)) (w ((1 - c) * ratio_over_lam D (swap_last_two s) ^ 2)) with h | h
    · rw [max_eq_right h]
      refine le_trans ?_ (le_max_right _ _)
      rw [map_mul, map_pow]
      exact mul_le_mul_right (mul_le_of_le_one_left' hc1) _
    · rw [max_eq_left h]; exact le_max_left _ _
  have j_inv_cubed_eq : w 8 < 1 := by
    rw [show (8 : F) = 2 ^ 3 by norm_num, map_pow]; exact pow_lt_one₀ zero_le h2 (by norm_num)
  have hA : (R * X * Z) ^ 4 < Θ ^ 2 := rxz_pow4_lt_theta2 hR1 hX1 hz' h2 hΘ
  have hB : (R * X * T ^ 2) ^ 4 < Θ ^ 2 := rxt2_pow4_lt_theta2 hR1 hX1 h_log_height_nonneg_3 hT' h2 hΘ h_defect_lower_bound
  calc w (elliptic_curve_x_map D s 1) ^ 4 ≤ (max (R * X * Z) (R * X * T ^ 2)) ^ 4 := pow_le_pow_left' hle 4
    _ < Θ ^ 2 := by
      rcases le_total (R * X * Z) (R * X * T ^ 2) with h | h
      · rw [max_eq_right h]; exact hB
      · rw [max_eq_left h]; exact hA

theorem sorted_entries_nonzero {F : Type} [Field F] (w : Valuation F Γ) (u b : Fin 4 → F)
    (kernel_nonzero_3 : ∀ i, u i ≠ 0) (hb : b ∈ [u, swap_last_two u]) (i : Fin 4) : sorted_index_map w b i ≠ 0 := by
  have hb' : ∀ j, b j ≠ 0 := by
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact kernel_nonzero_3
    · rw [List.mem_singleton.1 h]; intro j; fin_cases j <;> exact kernel_nonzero_3 _
  unfold sorted_index_map
  exact hb' _

theorem reverse_reverse_id {F : Type} (s : Fin 4 → F) : swap_last_two (swap_last_two s) = s := by
  funext i; fin_cases i <;> rfl

theorem lam_nonzero_implies_cross_term_nonzero {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (s : Fin 4 → F) (hl : lam D s ≠ 0) : s 3 * D (s 1) - s 1 * D (s 3) ≠ 0 := by
  intro h; apply hl
  simp only [lam, derivative_ratio_valuation_dichotomy_main, Derivation.leibniz_div, smul_eq_mul, h, mul_zero, zero_div]

theorem max_pow4_lt_of_both_lt {a b c : Γ} (ha : a ^ 4 < c) (hb : b ^ 4 < c) : (max a b) ^ 4 < c := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; exact hb
  · rw [max_eq_left h]; exact ha

theorem pow4_lt_theta2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (s : Fin 4 → F) (Θ : Γ) (kernel_nonzero_3 : ∀ i, s i ≠ 0)
    (h0 : w (s 0) = norm_sup w s) (h1 : w (s 1) = norm_sup w s) (h23 : w (s 2) ≤ w (s 3))
    (h3 : w (s 3) ≤ w (s 1)) (h2 : w 2 < 1) (hΘ : Θ ≠ 0) (hz : def_weighted_product_term D w s ≤ w 2 ^ 4 * Θ ^ 2) :
    w (elliptic_curve_x_map D s 1) ^ 4 < Θ ^ 2 := by
  have hs0 := kernel_nonzero_3 0
  have hs1 := kernel_nonzero_3 1
  have pfaffian_as_determinant_of_submatrix := kernel_nonzero_3 2
  have h_unit_valuation := kernel_nonzero_3 3
  have hc : ¬ w (s 0) < w (s 1) := by rw [h0, h1]; exact lt_irrefl _
  have hz2 : def_weighted_product_term D w s = w (s 0 * s 1 * s 3 * elliptic_curve_x_map D s 1 ^ 4 / s 2 ^ 3) := by
    simp only [def_weighted_product_term, hc, ite_false]
  have e : elliptic_curve_x_map D s 1 ^ 4 = s 0 * s 1 * s 3 * elliptic_curve_x_map D s 1 ^ 4 / s 2 ^ 3 *
      (s 2 ^ 3 / (s 0 * s 1 * s 3)) := by
    field_simp
  have h_pow_le_pow_6 : w (s 2) ≤ w (s 0) := by rw [h0, ← h1]; exact le_trans h23 h3
  have h21 : w (s 2) ≤ w (s 1) := le_trans h23 h3
  have hq : w (s 2 ^ 3 / (s 0 * s 1 * s 3)) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2
      (mul_ne_zero (mul_ne_zero hs0 hs1) h_unit_valuation))), map_pow, map_mul, map_mul]
    calc w (s 2) ^ 3 = w (s 2) * w (s 2) * w (s 2) := by rw [pow_succ, pow_two]
      _ ≤ w (s 0) * w (s 1) * w (s 3) := mul_le_mul' (mul_le_mul' h_pow_le_pow_6 h21) h23
  have j_inv_cubed_eq : w 8 < 1 := by
    rw [show (8 : F) = 2 ^ 3 by norm_num, map_pow]; exact pow_lt_one₀ zero_le h2 (by norm_num)
  calc w (elliptic_curve_x_map D s 1) ^ 4 = w (elliptic_curve_x_map D s 1 ^ 4) := (map_pow _ _ _).symm
    _ = w (s 0 * s 1 * s 3 * elliptic_curve_x_map D s 1 ^ 4 / s 2 ^ 3) * w (s 2 ^ 3 / (s 0 * s 1 * s 3)) := by
        conv_lhs => rw [e]
        rw [map_mul]
    _ ≤ w (s 0 * s 1 * s 3 * elliptic_curve_x_map D s 1 ^ 4 / s 2 ^ 3) := mul_le_of_le_one_right' hq
    _ ≤ w 2 ^ 4 * Θ ^ 2 := by rw [← hz2]; exact hz
    _ < Θ ^ 2 := scale_lt_one_mul_lt (pow_lt_one₀ zero_le h2 (by norm_num)) (pow_ne_zero _ hΘ)

theorem valuation_product_invariance_under_direction {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u)
    (S : complex_structure_derivation_valuation_complex 2 K F D) {L Θ : Γ} (hN : def_property_L_Theta u S L Θ) (morphism_evaluation_at_points : def_upper_bound_property u S Θ) (hY : def_lower_bound_property u S Θ)
    {b : Fin 4 → F} (hb : b ∈ [u, swap_last_two u]) (hmax : def_delta_applied_term D S.base_valuation S.δ0 b = def_max_delta_term D S.base_valuation S.δ0 u)
    (d : S.Dir) (h3 : ¬ S.base_valuation (sorted_index_map S.base_valuation b 3) = norm_sup S.base_valuation u) (hs : sorted_index_map (S.w d) b = sorted_index_map S.base_valuation b) :
    S.w d (sorted_index_map (S.w d) b 0 * sorted_index_map (S.w d) b 1 * linear_expression D (S.δ d) (sorted_index_map (S.w d) b)
      (if S.w d (sorted_index_map (S.w d) b 0) < S.w d (sorted_index_map (S.w d) b 1) then 1 / 7 else 0) ^ 4) =
    S.w d (sorted_index_map S.base_valuation b 0 * sorted_index_map S.base_valuation b 1 * linear_expression D S.δ0 (sorted_index_map S.base_valuation b)
      (if S.base_valuation (sorted_index_map S.base_valuation b 0) < S.base_valuation (sorted_index_map S.base_valuation b 1) then 1 / 7 else 0) ^ 4) := by
  have hsum : ∑ i, u i = 0 := hu.eq
  obtain ⟨-, -, hcd, hc0⟩ := direction_transform_component_agreement S u b hsum hb hu.ne h3 d
  simp only [hcd, hc0, ite_false]
  rw [hs]
  have hsne : ∀ i, sorted_index_map S.base_valuation b i ≠ 0 := sorted_entries_nonzero S.base_valuation u b hu.ne hb
  have h_matroid_closure : sorted_index_map S.base_valuation b 0 + sorted_index_map S.base_valuation b 1 + sorted_index_map S.base_valuation b 2 + sorted_index_map S.base_valuation b 3 = 0 := by
    have := transform_preserves_sum_zero S.base_valuation u b hsum hb; rwa [Fin.sum_univ_four] at this
  obtain ⟨t0, t1, -, bound_on_bind_one_pow_lie_lattice_entry_bounds⟩ := valuation_transform_valuation_profile S.base_valuation u b hsum hb h3
  have hA : norm_sup S.base_valuation (sorted_index_map S.base_valuation b) = norm_sup S.base_valuation u := min_val_swap_invariant S.base_valuation u b hb
  obtain ⟨-, h23⟩ := valuation_ordering_pairs S.base_valuation b
  have h_u_le_pow13 : u ∈ [u, swap_last_two u] := by simp
  have h_analytic_on_nhd : single_map_equivalence_data D S.base_valuation S.δ0 (swap_last_two (sorted_index_map S.base_valuation b)) Θ ∧ lam D (sorted_index_map S.base_valuation b) ≠ 0 ∧
      (def_case_split_term D S.base_valuation u = def_weighted_product_term D S.base_valuation (sorted_index_map S.base_valuation b) ∨
        def_case_split_term D S.base_valuation u = def_weighted_product_term D S.base_valuation (swap_last_two (sorted_index_map S.base_valuation b))) := by
    obtain ⟨l_pos, -, -, -, -, ⟨is_homogeneous, -, one_le_h, h_coeff_vanishes_4⟩, -⟩ := hN
    have h_last_bound : lam D (sorted_index_map S.base_valuation u) ≠ 0 := by
      intro h0; rw [h0, map_zero] at is_homogeneous; exact l_pos is_homogeneous.symm
    have off_diag_or_interleave : def_case_split_term D S.base_valuation u = def_weighted_product_term D S.base_valuation (sorted_index_map S.base_valuation u) ∨
        def_case_split_term D S.base_valuation u = def_weighted_product_term D S.base_valuation (swap_last_two (sorted_index_map S.base_valuation u)) := by
      unfold def_case_split_term; split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact ⟨h_coeff_vanishes_4, h_last_bound, off_diag_or_interleave⟩
    · rw [List.mem_singleton.1 h, val_swap_commutes_with_min, reverse_reverse_id,
        lam_of_reversed_neg D _ (sorted_entries_nonzero S.base_valuation u u hu.ne h_u_le_pow13 1)
          (sorted_entries_nonzero S.base_valuation u u hu.ne h_u_le_pow13 3)]
      exact ⟨one_le_h, neg_ne_zero.2 h_last_bound, off_diag_or_interleave.symm⟩
  set s := sorted_index_map S.base_valuation b with theorem_aux
  have k_nonneg : S.base_valuation (s 0) = norm_sup S.base_valuation s := by rw [hA]; exact t0
  have h_coeff_eq_9 : S.base_valuation (s 1) = norm_sup S.base_valuation s := by rw [hA]; exact t1
  have h31 : S.base_valuation (s 3) ≤ S.base_valuation (s 1) := by rw [t1]; exact le_of_lt bound_on_bind_one_pow_lie_lattice_entry_bounds
  obtain ⟨-, -, h_cast_nonneg_3, -, mf_height_exponent_bound, -, -⟩ := hN
  have h_9 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have exists_lift_with_decomposition : S.base_valuation 2 < 1 := by
    have := S.small; rwa [Nat.cast_ofNat] at this
  have h_defect_lower_bound : Θ < 1 := mf_height_exponent_bound
  have hl := lam_nonzero_implies_cross_term_nonzero D s h_analytic_on_nhd.2.1
  have htA : S.base_valuation (ratio_over_lam D s) ^ 4 < Θ ^ 2 := power_inequality_from_seventh_bound
    (valuation_upper_bound_valuation_order_and_derivation_weights D S.base_valuation S.δ0 s Θ h_matroid_closure hsne hl k_nonneg h_coeff_eq_9 h23 h31 h_analytic_on_nhd.1)
    (max_t7_theta4_theta7_pow4_lt_theta14 h_cast_nonneg_3 h_defect_lower_bound exists_lift_with_decomposition)
  have coeff_complex_height_bound : S.base_valuation (elliptic_curve_x_map D s 1) ^ 4 < Θ ^ 2 := by
    rcases h_analytic_on_nhd.2.2 with h | h
    · exact pow4_lt_theta2 D S.base_valuation s Θ hsne k_nonneg h_coeff_eq_9 h23 h31 exists_lift_with_decomposition h_cast_nonneg_3 (by rw [← h]; exact morphism_evaluation_at_points.1)
    · exact pow4_lt_theta2_reversed D S.base_valuation S.δ0 s Θ h_matroid_closure hsne hl k_nonneg h_coeff_eq_9 h23 h31 h_analytic_on_nhd.1 h_cast_nonneg_3 h_defect_lower_bound exists_lift_with_decomposition
        (by rw [← h]; exact morphism_evaluation_at_points.1)
  have v_exp_map_bound : S.base_valuation (ratio_over_lam D s) ≤ 1 := le_of_lt (lt_of_pow_lt_pow_left₀ 4 zero_le
    (by rw [one_pow]; exact lt_trans htA (pow_lt_one₀ zero_le h_defect_lower_bound (by norm_num))))
  have scaled_product_param : D (ratio_over_lam D s) / lam D s = elliptic_curve_x_map D s 1 - ratio_over_lam D s - ratio_over_lam D s ^ 2 := by simp only [elliptic_curve_x_map]; ring
  have h_diff_det : S.base_valuation (D (ratio_over_lam D s) / lam D s) ^ 4 < Θ ^ 2 := by
    rw [scaled_product_param]
    have hsq : S.base_valuation (ratio_over_lam D s ^ 2) ≤ S.base_valuation (ratio_over_lam D s) := by
      rw [map_pow, pow_two]; exact mul_le_of_le_one_left' v_exp_map_bound
    have hle : S.base_valuation (elliptic_curve_x_map D s 1 - ratio_over_lam D s - ratio_over_lam D s ^ 2) ≤ max (S.base_valuation (elliptic_curve_x_map D s 1)) (S.base_valuation (ratio_over_lam D s)) :=
      le_trans (Valuation.map_sub _ _ _) (max_le (Valuation.map_sub _ _ _)
        (le_trans hsq (le_max_right _ _)))
    exact lt_of_le_of_lt (pow_le_pow_left' hle 4) (max_pow4_lt_of_both_lt coeff_complex_height_bound htA)
  have hM : (max (S.base_valuation (ratio_over_lam D s)) (S.base_valuation (D (ratio_over_lam D s) / lam D s))) ^ 4 < Θ ^ 2 :=
    max_pow4_lt_of_both_lt htA h_diff_det
  have hnA : norm_sup S.base_valuation s ≠ 0 := by
    rw [← k_nonneg]; exact (Valuation.ne_zero_iff _).2 (hsne 0)
  have hyc : S.base_valuation 2 ^ 4 * Θ ^ 2 ≤ S.base_valuation (linear_expression D S.δ0 s 0) ^ 4 := by
    have h1 := hY.1
    rw [← hmax] at h1
    have e : def_delta_applied_term D S.base_valuation S.δ0 b = S.base_valuation (linear_expression D S.δ0 s 0) ^ 4 := by
      show S.base_valuation (s 0 * s 1 * linear_expression D S.δ0 s (if S.base_valuation (s 0) < S.base_valuation (s 1) then 1 / 7 else 0) ^ 4) /
        norm_sup S.base_valuation s ^ 2 = _
      simp only [hc0, ite_false]
      rw [map_mul, map_mul, map_pow, k_nonneg, h_coeff_eq_9, ← pow_two,
        mul_div_cancel_left₀ _ (pow_ne_zero 2 hnA)]
    rwa [e] at h1
  have h_w2_ne_zero : S.base_valuation 2 ≠ 0 := (Valuation.ne_zero_iff _).2 h_9
  have hlt : S.base_valuation 2 * max (S.base_valuation (ratio_over_lam D s)) (S.base_valuation (D (ratio_over_lam D s) / lam D s)) <
      S.base_valuation (linear_expression D S.δ0 s 0) := by
    apply lt_of_pow_lt_pow_left₀ 4 zero_le
    rw [mul_pow]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hM (zero_lt_iff.2 (pow_ne_zero 4 h_w2_ne_zero))) hyc
  have homogeneous_component_preserved_under_move := delta_difference_valuation_bound_valuation_order_and_derivation_weights S d s (hsne 1) (hsne 3) h_analytic_on_nhd.2.1
  have h_y_coord_ne_zero : linear_expression D S.δ0 s 0 ≠ 0 := by
    intro h; rw [h, map_zero] at hlt; exact not_lt_of_ge zero_le hlt
  have hx : s 0 * s 1 ≠ 0 := mul_ne_zero (hsne 0) (hsne 1)
  by_cases det_nonzero : linear_expression D (S.δ d) s 0 - linear_expression D S.δ0 s 0 = 0
  · rw [sub_eq_zero.1 det_nonzero]
  · exact dir_weight_fourth_power_shift S d (s 0 * s 1) (linear_expression D (S.δ d) s 0) (linear_expression D S.δ0 s 0) hx h_y_coord_ne_zero
      (valuation_strict_mono_under_equal_image ((Valuation.ne_zero_iff _).2 det_nonzero) ((Valuation.ne_zero_iff _).2 h_y_coord_ne_zero)
        (by rw [S.valuation_int_zero, S.valuation_int_zero]) (lt_of_le_of_lt homogeneous_component_preserved_under_move hlt))

theorem sort_swaps_2_3_by_valuation {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    sorted_index_map w b 2 = (if w (b 3) < w (b 2) then b 3 else b 2) ∧
      sorted_index_map w b 3 = (if w (b 3) < w (b 2) then b 2 else b 3) := by
  unfold sorted_index_map; split_ifs <;> simp [Equiv.swap_apply_def]

theorem direction_change_swaps_2_3 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (b : Fin 4 → F) (kernel_nonzero_3 : ∀ i, b i ≠ 0) (d : S.Dir)
    (h0 : sorted_index_map (S.w d) b 0 = sorted_index_map S.base_valuation b 0) (h1 : sorted_index_map (S.w d) b 1 = sorted_index_map S.base_valuation b 1)
    (hs : sorted_index_map (S.w d) b ≠ sorted_index_map S.base_valuation b) :
    S.base_valuation (sorted_index_map S.base_valuation b 2) = S.base_valuation (sorted_index_map S.base_valuation b 3) ∧
      S.w d (sorted_index_map S.base_valuation b 3) < S.w d (sorted_index_map S.base_valuation b 2) ∧
      sorted_index_map (S.w d) b = sorted_index_map S.base_valuation b ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4)) := by
  have hlt : ∀ {i j : Fin 4}, S.base_valuation (b i) < S.base_valuation (b j) → S.w d (b i) < S.w d (b j) := by
    intro i j h
    apply gamma_lt_via_norm ((Valuation.ne_zero_iff _).2 (kernel_nonzero_3 j))
    rw [S.size, S.size]
    exact valuation_strict_mono_under_equal_image ((Valuation.ne_zero_iff _).2 (kernel_nonzero_3 i)) ((Valuation.ne_zero_iff _).2 (kernel_nonzero_3 j))
      (by rw [S.valuation_int_zero, S.valuation_int_zero]) h
  obtain ⟨d2, d3⟩ := sort_swaps_2_3_by_valuation (S.w d) b
  obtain ⟨c2, matrix_divisibility_implies_subspace_preservation⟩ := sort_swaps_2_3_by_valuation S.base_valuation b
  have key : ¬ S.base_valuation (b 3) < S.base_valuation (b 2) ∧ S.w d (b 3) < S.w d (b 2) := by
    by_contra hc
    apply hs
    have h_log_sum_two_three : sorted_index_map (S.w d) b 2 = sorted_index_map S.base_valuation b 2 ∧ sorted_index_map (S.w d) b 3 = sorted_index_map S.base_valuation b 3 := by
      rw [d2, d3, c2, matrix_divisibility_implies_subspace_preservation]
      by_cases hc0 : S.base_valuation (b 3) < S.base_valuation (b 2)
      · simp [hc0, hlt hc0]
      · have hcd : ¬ S.w d (b 3) < S.w d (b 2) := fun h => hc ⟨hc0, h⟩
        simp [hc0, hcd]
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h_log_sum_two_three.1
    · exact h_log_sum_two_three.2
  obtain ⟨hc0, hcd⟩ := key
  have h_hecke_relation_exists : S.base_valuation (b 2) = S.base_valuation (b 3) := by
    rcases lt_or_eq_of_le (not_lt.1 hc0) with h | h
    · exact absurd (hlt h) (not_lt.2 (le_of_lt hcd))
    · exact h
  rw [c2, matrix_divisibility_implies_subspace_preservation]
  simp only [hc0, ite_false]
  refine ⟨h_hecke_relation_exists, hcd, ?_⟩
  funext i
  fin_cases i
  · simpa [Equiv.swap_apply_def] using h0
  · simpa [Equiv.swap_apply_def] using h1
  · simp [d2, matrix_divisibility_implies_subspace_preservation, hc0, hcd]
  · simp [d3, c2, hc0, hcd]

theorem main_estimates_for_sorted_reversed {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u)
    (S : complex_structure_derivation_valuation_complex 2 K F D) {L Θ : Γ} (hN : def_property_L_Theta u S L Θ) (morphism_evaluation_at_points : def_upper_bound_property u S Θ) (hY : def_lower_bound_property u S Θ)
    {b : Fin 4 → F} (hb : b ∈ [u, swap_last_two u]) (hmax : def_delta_applied_term D S.base_valuation S.δ0 b = def_max_delta_term D S.base_valuation S.δ0 u)
    (h3 : ¬ S.base_valuation (sorted_index_map S.base_valuation b 3) = norm_sup S.base_valuation u) :
    single_map_equivalence_data D S.base_valuation S.δ0 (swap_last_two (sorted_index_map S.base_valuation b)) Θ ∧ lam D (sorted_index_map S.base_valuation b) ≠ 0 ∧
      (def_case_split_term D S.base_valuation u = def_weighted_product_term D S.base_valuation (sorted_index_map S.base_valuation b) ∨ def_case_split_term D S.base_valuation u = def_weighted_product_term D S.base_valuation (swap_last_two (sorted_index_map S.base_valuation b))) ∧
      S.base_valuation (ratio_over_lam D (sorted_index_map S.base_valuation b)) ^ 4 < Θ ^ 2 ∧
      S.base_valuation (D (ratio_over_lam D (sorted_index_map S.base_valuation b)) / lam D (sorted_index_map S.base_valuation b)) ^ 4 < Θ ^ 2 ∧
      S.base_valuation 2 ^ 4 * Θ ^ 2 ≤ S.base_valuation (linear_expression D S.δ0 (sorted_index_map S.base_valuation b) 0) ^ 4 := by
  have hsum : ∑ i, u i = 0 := hu.eq
  have hsne : ∀ i, sorted_index_map S.base_valuation b i ≠ 0 := sorted_entries_nonzero S.base_valuation u b hu.ne hb
  have h_matroid_closure : sorted_index_map S.base_valuation b 0 + sorted_index_map S.base_valuation b 1 + sorted_index_map S.base_valuation b 2 + sorted_index_map S.base_valuation b 3 = 0 := by
    have := transform_preserves_sum_zero S.base_valuation u b hsum hb; rwa [Fin.sum_univ_four] at this
  obtain ⟨t0, t1, -, bound_on_bind_one_pow_lie_lattice_entry_bounds⟩ := valuation_transform_valuation_profile S.base_valuation u b hsum hb h3
  have hc0 : ¬ S.base_valuation (sorted_index_map S.base_valuation b 0) < S.base_valuation (sorted_index_map S.base_valuation b 1) := by rw [t0, t1]; exact lt_irrefl _
  have hA : norm_sup S.base_valuation (sorted_index_map S.base_valuation b) = norm_sup S.base_valuation u := min_val_swap_invariant S.base_valuation u b hb
  obtain ⟨-, h23⟩ := valuation_ordering_pairs S.base_valuation b
  have h_u_le_pow13 : u ∈ [u, swap_last_two u] := by simp
  have h_analytic_on_nhd : single_map_equivalence_data D S.base_valuation S.δ0 (swap_last_two (sorted_index_map S.base_valuation b)) Θ ∧ lam D (sorted_index_map S.base_valuation b) ≠ 0 ∧
      (def_case_split_term D S.base_valuation u = def_weighted_product_term D S.base_valuation (sorted_index_map S.base_valuation b) ∨
        def_case_split_term D S.base_valuation u = def_weighted_product_term D S.base_valuation (swap_last_two (sorted_index_map S.base_valuation b))) := by
    obtain ⟨l_pos, -, -, -, -, ⟨is_homogeneous, -, one_le_h, h_coeff_vanishes_4⟩, -⟩ := hN
    have h_last_bound : lam D (sorted_index_map S.base_valuation u) ≠ 0 := by
      intro h0; rw [h0, map_zero] at is_homogeneous; exact l_pos is_homogeneous.symm
    have off_diag_or_interleave : def_case_split_term D S.base_valuation u = def_weighted_product_term D S.base_valuation (sorted_index_map S.base_valuation u) ∨
        def_case_split_term D S.base_valuation u = def_weighted_product_term D S.base_valuation (swap_last_two (sorted_index_map S.base_valuation u)) := by
      unfold def_case_split_term; split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact ⟨h_coeff_vanishes_4, h_last_bound, off_diag_or_interleave⟩
    · rw [List.mem_singleton.1 h, val_swap_commutes_with_min, reverse_reverse_id,
        lam_of_reversed_neg D _ (sorted_entries_nonzero S.base_valuation u u hu.ne h_u_le_pow13 1)
          (sorted_entries_nonzero S.base_valuation u u hu.ne h_u_le_pow13 3)]
      exact ⟨one_le_h, neg_ne_zero.2 h_last_bound, off_diag_or_interleave.symm⟩
  refine ⟨h_analytic_on_nhd.1, h_analytic_on_nhd.2.1, h_analytic_on_nhd.2.2, ?_⟩
  set s := sorted_index_map S.base_valuation b with theorem_aux
  have k_nonneg : S.base_valuation (s 0) = norm_sup S.base_valuation s := by rw [hA]; exact t0
  have h_coeff_eq_9 : S.base_valuation (s 1) = norm_sup S.base_valuation s := by rw [hA]; exact t1
  have h31 : S.base_valuation (s 3) ≤ S.base_valuation (s 1) := by rw [t1]; exact le_of_lt bound_on_bind_one_pow_lie_lattice_entry_bounds
  obtain ⟨-, -, h_cast_nonneg_3, -, mf_height_exponent_bound, -, -⟩ := hN
  have exists_lift_with_decomposition : S.base_valuation 2 < 1 := by
    have := S.small; rwa [Nat.cast_ofNat] at this
  have h_defect_lower_bound : Θ < 1 := mf_height_exponent_bound
  have hl := lam_nonzero_implies_cross_term_nonzero D s h_analytic_on_nhd.2.1
  have htA : S.base_valuation (ratio_over_lam D s) ^ 4 < Θ ^ 2 := power_inequality_from_seventh_bound
    (valuation_upper_bound_valuation_order_and_derivation_weights D S.base_valuation S.δ0 s Θ h_matroid_closure hsne hl k_nonneg h_coeff_eq_9 h23 h31 h_analytic_on_nhd.1)
    (max_t7_theta4_theta7_pow4_lt_theta14 h_cast_nonneg_3 h_defect_lower_bound exists_lift_with_decomposition)
  have coeff_complex_height_bound : S.base_valuation (elliptic_curve_x_map D s 1) ^ 4 < Θ ^ 2 := by
    rcases h_analytic_on_nhd.2.2 with h | h
    · exact pow4_lt_theta2 D S.base_valuation s Θ hsne k_nonneg h_coeff_eq_9 h23 h31 exists_lift_with_decomposition h_cast_nonneg_3 (by rw [← h]; exact morphism_evaluation_at_points.1)
    · exact pow4_lt_theta2_reversed D S.base_valuation S.δ0 s Θ h_matroid_closure hsne hl k_nonneg h_coeff_eq_9 h23 h31 h_analytic_on_nhd.1 h_cast_nonneg_3 h_defect_lower_bound exists_lift_with_decomposition
        (by rw [← h]; exact morphism_evaluation_at_points.1)
  have v_exp_map_bound : S.base_valuation (ratio_over_lam D s) ≤ 1 := le_of_lt (lt_of_pow_lt_pow_left₀ 4 zero_le
    (by rw [one_pow]; exact lt_trans htA (pow_lt_one₀ zero_le h_defect_lower_bound (by norm_num))))
  have scaled_product_param : D (ratio_over_lam D s) / lam D s = elliptic_curve_x_map D s 1 - ratio_over_lam D s - ratio_over_lam D s ^ 2 := by simp only [elliptic_curve_x_map]; ring
  have h_diff_det : S.base_valuation (D (ratio_over_lam D s) / lam D s) ^ 4 < Θ ^ 2 := by
    rw [scaled_product_param]
    have hsq : S.base_valuation (ratio_over_lam D s ^ 2) ≤ S.base_valuation (ratio_over_lam D s) := by
      rw [map_pow, pow_two]; exact mul_le_of_le_one_left' v_exp_map_bound
    have hle : S.base_valuation (elliptic_curve_x_map D s 1 - ratio_over_lam D s - ratio_over_lam D s ^ 2) ≤ max (S.base_valuation (elliptic_curve_x_map D s 1)) (S.base_valuation (ratio_over_lam D s)) :=
      le_trans (Valuation.map_sub _ _ _) (max_le (Valuation.map_sub _ _ _)
        (le_trans hsq (le_max_right _ _)))
    exact lt_of_le_of_lt (pow_le_pow_left' hle 4) (max_pow4_lt_of_both_lt coeff_complex_height_bound htA)
  have hnA : norm_sup S.base_valuation s ≠ 0 := by
    rw [← k_nonneg]; exact (Valuation.ne_zero_iff _).2 (hsne 0)
  have hyc : S.base_valuation 2 ^ 4 * Θ ^ 2 ≤ S.base_valuation (linear_expression D S.δ0 s 0) ^ 4 := by
    have h1 := hY.1
    rw [← hmax] at h1
    have e : def_delta_applied_term D S.base_valuation S.δ0 b = S.base_valuation (linear_expression D S.δ0 s 0) ^ 4 := by
      show S.base_valuation (s 0 * s 1 * linear_expression D S.δ0 s (if S.base_valuation (s 0) < S.base_valuation (s 1) then 1 / 7 else 0) ^ 4) /
        norm_sup S.base_valuation s ^ 2 = _
      simp only [hc0, ite_false]
      rw [map_mul, map_mul, map_pow, k_nonneg, h_coeff_eq_9, ← pow_two,
        mul_div_cancel_left₀ _ (pow_ne_zero 2 hnA)]
    rwa [e] at h1
  exact ⟨htA, h_diff_det, hyc⟩

namespace swap_valuation_bounds

theorem valuation_ratio_bounds_under_swap {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (s : Fin 4 → F) (Θ : Γ) (kernel_nonzero_3 : ∀ i, s i ≠ 0)
    (h1 : w (s 1) = norm_sup w s) (h23 : w (s 2) = w (s 3)) (bound_add_diophantine_approximation_bounds_7 : w (s 2 + s 3) = w (s 3))
    (hH : single_map_equivalence_data D w δ (swap_last_two s) Θ) (h_defect_lower_bound : Θ < 1) (h2 : w 2 < 1) :
    w (s 3 / s 1) = Θ ∧ w (ratio_over_lam D (swap_last_two s)) < 1 ∧ w (delta_ratio_over_lam D δ (swap_last_two s)) ≤ 1 := by
  have hw : ∀ i, w (s i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (kernel_nonzero_3 i)
  obtain ⟨-, -, hT, left_kernel_of_one_minus_eps, hE⟩ := hH (by rw [max_valuation_invariant_under_transform]; exact h1)
  have hc : ¬ w (swap_last_two s 0 + swap_last_two s 1) < w (swap_last_two s 1) := by
    change ¬ w (s 2 + s 3) < w (s 3)
    rw [bound_add_diophantine_approximation_bounds_7]; exact lt_irrefl _
  rw [if_neg hc] at hE
  change w (s 3 / s 1) = Θ at hE
  have hT' : w (s 2 / s 3) * w (ratio_over_lam D (swap_last_two s)) ^ 7 ≤
      max (w 2 ^ 7 * Θ ^ 4 / w (s 3 / s 1) ^ 3) (Θ ^ 7) := by
    rw [← map_pow, ← map_mul]; exact hT
  have hJ' : w ((s 2 / s 3) ^ 2 * delta_ratio_over_lam D δ (swap_last_two s) ^ 14) ≤ max (w 2 ^ 7) (w (s 2 / s 3) ^ 2) :=
    left_kernel_of_one_minus_eps
  clear hT left_kernel_of_one_minus_eps
  have hR : w (s 2 / s 3) = 1 := by rw [map_div₀, h23, div_self (hw 3)]
  have h_cast_nonneg_3 : Θ ≠ 0 := by
    rw [← hE, map_div₀]; exact div_ne_zero (hw 3) (hw 1)
  have h_exp_lower_bound : w 2 ^ 7 < 1 := pow_lt_one₀ zero_le' h2 (by norm_num)
  refine ⟨hE, ?_, ?_⟩
  · rw [hR, one_mul, hE] at hT'
    have e : w 2 ^ 7 * Θ ^ 4 / Θ ^ 3 = w 2 ^ 7 * Θ := by
      rw [mul_div_assoc, pow_succ Θ 3, mul_div_cancel_left₀ _ (pow_ne_zero 3 h_cast_nonneg_3)]
    rw [e] at hT'
    have hm : max (w 2 ^ 7 * Θ) (Θ ^ 7) < 1 := by
      refine max_lt ?_ (pow_lt_one₀ zero_le' h_defect_lower_bound (by norm_num))
      calc w 2 ^ 7 * Θ ≤ w 2 ^ 7 * 1 := mul_le_mul' le_rfl h_defect_lower_bound.le
        _ = w 2 ^ 7 := mul_one _
        _ < 1 := h_exp_lower_bound
    by_contra h
    push_neg at h
    exact absurd (lt_of_le_of_lt hT' hm) (not_lt.2 (one_le_pow₀ h))
  · rw [map_mul, map_pow, map_pow, hR, one_pow, one_mul, max_eq_right h_exp_lower_bound.le] at hJ'
    by_contra h
    push_neg at h
    exact absurd hJ' (not_le.2 (one_lt_pow₀ h (by norm_num)))

theorem valuation_sum_eq_smaller_when_equal {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0)
    (h_hecke_relation_exists : S.base_valuation g = S.base_valuation h) (hlt : S.w d h < S.w d g) : S.base_valuation (g + h) = S.base_valuation h := by
  by_contra kernel_nonzero_3
  have hle : S.base_valuation (g + h) ≤ S.base_valuation h := by
    refine le_trans (Valuation.map_add _ _ _) (max_le (le_of_eq h_hecke_relation_exists) le_rfl)
  have h_finite_family : S.base_valuation (g + h) < S.base_valuation (-h) := by
    rw [Valuation.map_neg]; exact lt_of_le_of_ne hle kernel_nonzero_3
  have he : g = -h + (g + h) := by ring
  by_cases hz : g + h = 0
  · have hg' : g = -h := by linear_combination hz
    rw [hg', Valuation.map_neg] at hlt
    exact lt_irrefl _ hlt
  · rw [he, derivation_w_add_eq_w_of_lt S d (neg_ne_zero.2 hh)
      (valuation_strict_mono_under_equal_image ((Valuation.ne_zero_iff _).2 hz) ((Valuation.ne_zero_iff _).2
        (neg_ne_zero.2 hh)) (by rw [S.valuation_int_zero, S.valuation_int_zero]) h_finite_family), Valuation.map_neg] at hlt
    exact lt_irrefl _ hlt

theorem valuation_of_derivation_expression_bounded {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (s : Fin 4 → F) (Θ : Γ) (hs : s 0 + s 1 + s 2 + s 3 = 0)
    (kernel_nonzero_3 : ∀ i, s i ≠ 0) (hl : s 3 * D (s 1) - s 1 * D (s 3) ≠ 0)
    (height_zero_one_bound : w (s 0) = w (s 1)) (h23 : w (s 2) = w (s 3)) (hx : w (s 3 / s 1) = Θ)
    (h2 : w 2 < 1)
    (hz : def_weighted_product_term D w s ≤ w 2 ^ 4 * Θ ^ 2 ∨ def_weighted_product_term D w (swap_last_two s) ≤ w 2 ^ 4 * Θ ^ 2) :
    w (elliptic_curve_x_map D (swap_last_two s) 1) ≤ 1 := by
  have hs0 := kernel_nonzero_3 0
  have hs1 := kernel_nonzero_3 1
  have pfaffian_as_determinant_of_submatrix := kernel_nonzero_3 2
  have h_unit_valuation := kernel_nonzero_3 3
  have h_last_bound : lam D s ≠ 0 := by
    intro k_nonneg
    apply hl
    have : D (s 1 / s 3) = 0 := by
      have h' : D (s 1 / s 3) / (s 1 / s 3) = 0 := k_nonneg
      rcases div_eq_zero_iff.1 h' with h'' | h''
      · exact h''
      · exact absurd h'' (div_ne_zero hs1 h_unit_valuation)
    rw [Derivation.leibniz_div, smul_eq_mul] at this
    rcases mul_eq_zero.1 this with h'' | h''
    · exact absurd h'' (pow_ne_zero _ (inv_ne_zero h_unit_valuation))
    · simpa [smul_eq_mul] using h''
  have hwr := lam_product_identity D s hs kernel_nonzero_3 hl
  rw [lam_of_reversed_neg D s hs1 h_unit_valuation] at hwr
  have hk : s 0 * elliptic_curve_x_map D s 1 + s 2 * elliptic_curve_x_map D (swap_last_two s) 1 = 0 := by
    have transition_matrix_existence : (s 1 * s 3 * lam D s ^ 3) * (s 0 * elliptic_curve_x_map D s 1 + s 2 * elliptic_curve_x_map D (swap_last_two s) 1) = 0 := by
      linear_combination hwr
    rcases mul_eq_zero.1 transition_matrix_existence with h | h
    · exact absurd h (mul_ne_zero (mul_ne_zero hs1 h_unit_valuation) (pow_ne_zero _ h_last_bound))
    · exact h
  set e := elliptic_curve_x_map D (swap_last_two s) 1 with he
  have hzs : elliptic_curve_x_map D s 1 = -(s 2 * e) / s 0 := by
    field_simp; linear_combination hk
  have hc : ¬ w (s 0) < w (s 1) := by rw [height_zero_one_bound]; exact lt_irrefl _
  have hca : ¬ w (swap_last_two s 0) < w (swap_last_two s 1) := by
    show ¬ w (s 2) < w (s 3); rw [h23]; exact lt_irrefl _
  have hA : def_weighted_product_term D w (swap_last_two s) = w (s 2 * s 3 * s 1 * e ^ 4 / s 0 ^ 3) := by
    unfold def_weighted_product_term; simp only [hca, ite_false]; rfl
  have hS : def_weighted_product_term D w s = w (s 2 * s 3 * s 1 * e ^ 4 / s 0 ^ 3) := by
    unfold def_weighted_product_term; simp only [hc, ite_false]; rw [hzs]; congr 1; field_simp
  have hE : s 2 * s 3 * s 1 * e ^ 4 / s 0 ^ 3 =
      s 2 / s 3 * (s 3 / s 1) ^ 2 * (s 1 / s 0) ^ 3 * e ^ 4 := by
    field_simp
  have eval_sum_result : w (s 1 / s 0) = 1 := by
    rw [map_div₀, height_zero_one_bound, div_self ((Valuation.ne_zero_iff _).2 hs1)]
  have h32 : w (s 2 / s 3) = 1 := by
    rw [map_div₀, h23, div_self ((Valuation.ne_zero_iff _).2 h_unit_valuation)]
  have boolean_component_weight : w (s 2 * s 3 * s 1 * e ^ 4 / s 0 ^ 3) = Θ ^ 2 * w e ^ 4 := by
    rw [hE, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, hx, eval_sum_result, h32, one_pow,
      one_mul, mul_one]
  have hΘ : Θ ≠ 0 := by rw [← hx]; exact (Valuation.ne_zero_iff _).2 (div_ne_zero h_unit_valuation hs1)
  have hb : Θ ^ 2 * w e ^ 4 ≤ Θ ^ 2 * w 2 ^ 4 := by
    rw [mul_comm (Θ ^ 2) (w 2 ^ 4), ← boolean_component_weight]
    rcases hz with h | h
    · rwa [hS] at h
    · rwa [hA] at h
  have h4 : w e ^ 4 ≤ w 2 ^ 4 := by
    have := mul_le_mul_left hb (Θ ^ 2)⁻¹
    rwa [mul_comm (Θ ^ 2) (w e ^ 4), mul_comm (Θ ^ 2) (w 2 ^ 4), mul_assoc, mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero 2 hΘ), mul_one, mul_one] at this
  have h1 : w e ≤ w 2 := le_of_pow_le_pow_left₀ (by norm_num) zero_le h4
  exact h1.trans h2.le

theorem theta_squared_times_valuation_inequality {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u b : Fin 4 → F) (Θ : Γ) (hb : b ∈ [u, swap_last_two u])
    (kernel_nonzero_3 : ∀ i, sorted_index_map w b i ≠ 0) (hmax : def_delta_applied_term D w δ b = def_max_delta_term D w δ u)
    (height_zero_one_bound : w (sorted_index_map w b 0) = w (sorted_index_map w b 1)) (h23 : w (sorted_index_map w b 2) = w (sorted_index_map w b 3))
    (hx : w (sorted_index_map w b 3 / sorted_index_map w b 1) = Θ) :
    Θ ^ 2 * w (linear_expression D δ (swap_last_two (sorted_index_map w b)) 0) ^ 4 ≤ w (linear_expression D δ (sorted_index_map w b) 0) ^ 4 := by
  have hab : def_delta_applied_term D w δ (swap_last_two b) ≤ def_delta_applied_term D w δ b := by
    rw [hmax]
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact le_max_right _ _
    · rw [List.mem_singleton.1 h, reverse_reverse_id]; exact le_max_left _ _
  set s := sorted_index_map w b with hs
  have hc0 : ¬ w (s 0) < w (s 1) := by rw [height_zero_one_bound]; exact lt_irrefl _
  have norm_inv_two_complex_le_one : ¬ w (s 2) < w (s 3) := by rw [h23]; exact lt_irrefl _
  have e1 : def_delta_applied_term D w δ b = w (s 0 * s 1 * linear_expression D δ s 0 ^ 4) / norm_sup w s ^ 2 := by
    show w (s 0 * s 1 * linear_expression D δ s (if w (s 0) < w (s 1) then 1 / 7 else 0) ^ 4) / norm_sup w s ^ 2 = _
    simp only [hc0, ite_false]
  have e2 : def_delta_applied_term D w δ (swap_last_two b) = w (s 2 * s 3 * linear_expression D δ (swap_last_two s) 0 ^ 4) / norm_sup w s ^ 2 := by
    show def_delta_weighted_term D w δ (sorted_index_map w (swap_last_two b)) = _
    rw [val_swap_commutes_with_min, ← hs, ← max_valuation_invariant_under_transform w s]
    show w (s 2 * s 3 * linear_expression D δ (swap_last_two s) (if w (s 2) < w (s 3) then 1 / 7 else 0) ^ 4) /
      norm_sup w (swap_last_two s) ^ 2 = _
    simp only [norm_inv_two_complex_le_one, ite_false]
  have hnA : norm_sup w s ^ 2 ≠ 0 := by
    apply pow_ne_zero
    intro h0
    have h := valuation_component_le_max_valuation_order_and_derivation_weights w s 0
    rw [h0] at h
    exact (Valuation.ne_zero_iff _).2 (kernel_nonzero_3 0) (le_antisymm h zero_le)
  rw [e1, e2] at hab
  have hab' : w (s 2 * s 3 * linear_expression D δ (swap_last_two s) 0 ^ 4) ≤ w (s 0 * s 1 * linear_expression D δ s 0 ^ 4) := by
    have := mul_le_mul_left hab (norm_sup w s ^ 2)
    rwa [div_mul_cancel₀ _ hnA, div_mul_cancel₀ _ hnA] at this
  have h3 : w (s 3) = Θ * w (s 1) := by
    rw [← hx, map_div₀, div_mul_cancel₀ _ ((Valuation.ne_zero_iff _).2 (kernel_nonzero_3 1))]
  have h_x_nonzero : w (s 0) * w (s 1) ≠ 0 :=
    mul_ne_zero ((Valuation.ne_zero_iff _).2 (kernel_nonzero_3 0)) ((Valuation.ne_zero_iff _).2 (kernel_nonzero_3 1))
  simp only [map_mul, map_pow] at hab'
  rw [h23, h3, ← height_zero_one_bound] at hab'
  have key : (w (s 0) * w (s 0)) * (Θ ^ 2 * w (linear_expression D δ (swap_last_two s) 0) ^ 4) ≤
      (w (s 0) * w (s 0)) * w (linear_expression D δ s 0) ^ 4 := by
    calc (w (s 0) * w (s 0)) * (Θ ^ 2 * w (linear_expression D δ (swap_last_two s) 0) ^ 4)
        = Θ * w (s 0) * (Θ * w (s 0)) * w (linear_expression D δ (swap_last_two s) 0) ^ 4 := by
          rw [pow_two]; ac_rfl
      _ ≤ w (s 0) * w (s 0) * w (linear_expression D δ s 0) ^ 4 := hab'
  rw [height_zero_one_bound] at h_x_nonzero key
  have := mul_le_mul_right key (w (s 1) * w (s 1))⁻¹
  rwa [inv_mul_cancel_left₀ h_x_nonzero, inv_mul_cancel_left₀ h_x_nonzero] at this

theorem lam_and_w_under_index_swap {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (s : Fin 4 → F) (kernel_nonzero_3 : ∀ i, s i ≠ 0) (hl : lam D s ≠ 0)
    (k : F) (hk : k * (1 + ratio_over_lam D (swap_last_two s)) = 1) :
    lam D (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) = lam D s * (1 + ratio_over_lam D (swap_last_two s)) ∧
    ratio_over_lam D (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) = k * ratio_over_lam D s ∧
    D (ratio_over_lam D (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4)))) / lam D (s ∘ (Equiv.swap (2 : Fin 4) 3
        : Perm (Fin 4))) =
      k ^ 2 * (D (ratio_over_lam D s) / lam D s) - k ^ 3 * ratio_over_lam D s * (D (ratio_over_lam D (swap_last_two s)) / lam D s) := by
  have e0 : (Equiv.swap (2 : Fin 4) 3) 0 = 0 := by decide
  have e1 : (Equiv.swap (2 : Fin 4) 3) 1 = 1 := by decide
  have ratio_bilinear_derivation_difference : (Equiv.swap (2 : Fin 4) 3) 3 = 2 := by decide
  have hom : ∀ a b : F, a ≠ 0 → b ≠ 0 → derivative_ratio_valuation_dichotomy_main D (a / b) = D a / a - D b / b := by
    intro a b ha hb
    unfold derivative_ratio_valuation_dichotomy_main
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  have h0 := kernel_nonzero_3 0
  have h1 := kernel_nonzero_3 1
  have h2 := kernel_nonzero_3 2
  have h3 := kernel_nonzero_3 3
  have hL : lam D s = D (s 1) / s 1 - D (s 3) / s 3 := hom _ _ h1 h3
  have hL' : lam D (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) =
      D (s 1) / s 1 - D (s 2) / s 2 := by
    unfold lam
    simp only [Function.comp_apply, e1, ratio_bilinear_derivation_difference]
    exact hom _ _ h1 h2
  have h_analytic_on_ball : lam D (swap_last_two s) = -lam D s := by
    unfold lam
    show derivative_ratio_valuation_dichotomy_main D (s 3 / s 1) = -derivative_ratio_valuation_dichotomy_main D (s 1 / s 3)
    rw [hom _ _ h3 h1, hom _ _ h1 h3]
    ring
  have hT : ratio_over_lam D (swap_last_two s) * lam D s = -(D (s 2) / s 2 - D (s 3) / s 3) := by
    unfold ratio_over_lam
    rw [h_analytic_on_ball]
    show derivative_ratio_valuation_dichotomy_main D (s 2 / s 3) / -lam D s * lam D s = _
    rw [hom _ _ h2 h3]
    field_simp
  have h_norm_pos : lam D (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) =
      lam D s * (1 + ratio_over_lam D (swap_last_two s)) := by
    rw [mul_add, mul_one, mul_comm (lam D s), hT, hL', hL]
    ring
  have hu : 1 + ratio_over_lam D (swap_last_two s) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hk
    exact zero_ne_one hk
  have h_bounded_dep_3 : k = (1 + ratio_over_lam D (swap_last_two s))⁻¹ := eq_inv_of_mul_eq_one_left hk
  have gamma_inv_in_a : ratio_over_lam D (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) = k * ratio_over_lam D s := by
    have : ratio_over_lam D (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) =
        derivative_ratio_valuation_dichotomy_main D (s 0 / s 1) / lam D (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) := by
      unfold ratio_over_lam
      simp only [Function.comp_apply, e0, e1]
    rw [this, h_norm_pos, h_bounded_dep_3]
    unfold ratio_over_lam
    field_simp
  have mul_ineq : D k = -(k ^ 2 * D (ratio_over_lam D (swap_last_two s))) := by
    have h := congrArg D hk
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, map_add, Derivation.map_one_eq_zero,
      zero_add, smul_eq_mul, smul_eq_mul] at h
    have : D k = -(k * D (ratio_over_lam D (swap_last_two s))) * k := by
      calc D k = D k * (k * (1 + ratio_over_lam D (swap_last_two s))) := by rw [hk, mul_one]
        _ = -(k * D (ratio_over_lam D (swap_last_two s))) * k := by linear_combination k * h
    rw [this]
    ring
  refine ⟨h_norm_pos, gamma_inv_in_a, ?_⟩
  rw [gamma_inv_in_a, h_norm_pos, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_ineq]
  set T := ratio_over_lam D (swap_last_two s)
  have hk' : k * (1 + T) = 1 := hk
  field_simp
  linear_combination (D (ratio_over_lam D s) * k ^ 2 - k ^ 3 * ratio_over_lam D s * D T - k * (1 + k) * D (ratio_over_lam D s) +
    k ^ 2 * (1 + k) * ratio_over_lam D s * D T) * hk'

theorem lam_of_reversed_tuple_is_negation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (s : Fin 4 → F) (kernel_nonzero_3 : ∀ i, s i ≠ 0) : lam D (swap_last_two s) = -lam D s := by
  have h1 := kernel_nonzero_3 1
  have h3 := kernel_nonzero_3 3
  show D (s 3 / s 1) / (s 3 / s 1) = -(D (s 1 / s 3) / (s 1 / s 3))
  rw [Derivation.leibniz_div, Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem expansion_under_swap {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (s : Fin 4 → F) (kernel_nonzero_3 : ∀ i, s i ≠ 0) (hl : lam D s ≠ 0) (h2 : (2 : F) ≠ 0)
    (k : F) (hk : k * (1 + ratio_over_lam D (swap_last_two s)) = 1) :
    linear_expression D δ (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) 0 =
      k * linear_expression D δ s 0 - k ^ 2 * ratio_over_lam D s * linear_expression D δ (swap_last_two s) 0 +
      k ^ 2 * (2 * delta_ratio_over_lam D δ (swap_last_two s)) *
        (D (ratio_over_lam D s) / lam D s - k * ratio_over_lam D s * (D (ratio_over_lam D (swap_last_two s)) / lam D s)) +
      (ratio_over_lam D s * (δ k + k ^ 2 * δ (ratio_over_lam D (swap_last_two s))) +
        (δ (k * ratio_over_lam D s) - k * δ (ratio_over_lam D s) - ratio_over_lam D s * δ k) -
        (δ (s 1 / s 2) / (s 1 / s 2) - δ (s 1 / s 3) / (s 1 / s 3) + δ (s 2 / s 3) / (s 2 / s 3)) *
          (k ^ 2 * (D (ratio_over_lam D s) / lam D s) - k ^ 3 * ratio_over_lam D s * (D (ratio_over_lam D (swap_last_two s)) / lam D s)) +
        (δ (s 3 / s 1) / (s 3 / s 1) + δ (s 1 / s 3) / (s 1 / s 3)) *
          (k ^ 2 * ratio_over_lam D s * (D (ratio_over_lam D (swap_last_two s)) / lam D s) + ratio_over_lam D (swap_last_two s) *
            (k ^ 2 * (D (ratio_over_lam D s) / lam D s) - k ^ 3 * ratio_over_lam D s * (D (ratio_over_lam D (swap_last_two s)) / lam D s))))
                := by
  have h0 := kernel_nonzero_3 0
  have h1 := kernel_nonzero_3 1
  have h2' := kernel_nonzero_3 2
  have h3 := kernel_nonzero_3 3
  obtain ⟨-, gamma_inv_in_a, hP⟩ := lam_and_w_under_index_swap D s kernel_nonzero_3 hl k hk
  have e1 : (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) 1 = s 1 := by
    simp [Equiv.swap_apply_of_ne_of_ne]
  have ratio_bilinear_derivation_difference : (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) 3 = s 2 := by
    simp [Equiv.swap_apply_right]
  have h_analytic_on_ball : lam D (swap_last_two s) = -lam D s := lam_of_reversed_tuple_is_negation D s kernel_nonzero_3
  have h_lam_nonzero : lam D (swap_last_two s) ≠ 0 := by rw [h_analytic_on_ball]; exact neg_ne_zero.2 hl
  have hh : D (s 3 / s 1) = s 3 / s 1 * lam D (swap_last_two s) := by
    rw [show lam D (swap_last_two s) = D (s 3 / s 1) / (s 3 / s 1) from rfl]
    field_simp
  have hT : D (s 2 / s 3) = s 2 / s 3 * (ratio_over_lam D (swap_last_two s) * lam D (swap_last_two s)) := by
    rw [show ratio_over_lam D (swap_last_two s) = D (s 2 / s 3) / (s 2 / s 3) / lam D (swap_last_two s) from rfl]
    field_simp
  have hj : 2 * delta_ratio_over_lam D δ (swap_last_two s) = δ (s 2 / s 3) / (s 2 / s 3) -
      δ (s 3 / s 1) / (s 3 / s 1) * ratio_over_lam D (swap_last_two s) := by
    rw [show delta_ratio_over_lam D δ (swap_last_two s) = (δ (s 2 / s 3) * D (s 3 / s 1) - δ (s 3 / s 1) * D (s 2 / s 3)) /
      (s 2 / s 3 * (s 3 / s 1)) / 2 / lam D (swap_last_two s) from rfl, hT, hh]
    field_simp
  have opaque_theorem_in_namespace_Y : linear_expression D δ (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) 0 =
      δ (k * ratio_over_lam D s) - δ (s 1 / s 2) / (s 1 / s 2) *
        (k ^ 2 * (D (ratio_over_lam D s) / lam D s) - k ^ 3 * ratio_over_lam D s * (D (ratio_over_lam D (swap_last_two s)) / lam D s)) := by
    simp only [linear_expression, zero_mul, add_zero]
    rw [mul_div_assoc, hP, gamma_inv_in_a, e1, ratio_bilinear_derivation_difference]
  have hya : linear_expression D δ (swap_last_two s) 0 = δ (ratio_over_lam D (swap_last_two s)) -
      δ (s 3 / s 1) / (s 3 / s 1) * D (ratio_over_lam D (swap_last_two s)) / lam D (swap_last_two s) := by
    simp only [linear_expression, zero_mul, add_zero]
    rfl
  have unique_derivation_implies_homogeneous_irreducibility : linear_expression D δ s 0 = δ (ratio_over_lam D s) -
      δ (s 1 / s 3) / (s 1 / s 3) * D (ratio_over_lam D s) / lam D s := by
    simp only [linear_expression, zero_mul, add_zero]
  rw [opaque_theorem_in_namespace_Y, hya, hj, unique_derivation_implies_homogeneous_irreducibility, h_analytic_on_ball]
  linear_combination (-(δ (s 1 / s 3) / (s 1 / s 3)) *
    (k * (D (ratio_over_lam D s) / lam D s) - k ^ 2 * ratio_over_lam D s * (D (ratio_over_lam D (swap_last_two s)) / lam D s))) * hk

theorem derivation_logarithmic_valuation_bounds {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hδ : approximation_sequence 2 w δ)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ g⁻¹ / g⁻¹ + δ g / g) ≤ w 2 ∧ w (δ (g / h) / (g / h) - δ g / g + δ h / h) ≤ w 2 := by
  have hm := hδ.mul
  have h2 : w ((2 : ℕ) : F) = w 2 := by rw [Nat.cast_ofNat]
  have hinv : ∀ x : F, x ≠ 0 → w (δ x⁻¹ / x⁻¹ + δ x / x) ≤ w 2 := by
    intro x hx
    have h1 := hm 1 1
    have h3 := hm x x⁻¹
    simp only [h2, mul_one, one_mul, map_one] at h1
    rw [h2, ← map_mul, mul_inv_cancel₀ hx, map_one, mul_one] at h3
    have e1 : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
    rw [e1, Valuation.map_neg] at h1
    have e : δ x⁻¹ / x⁻¹ + δ x / x = δ 1 - (δ 1 - x * δ x⁻¹ - x⁻¹ * δ x) := by
      rw [div_inv_eq_mul, div_eq_mul_inv]; ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _) (max_le h1 h3)
  refine ⟨hinv g hg, ?_⟩
  have h4 := hm g h⁻¹
  rw [h2, ← map_mul, ← div_eq_mul_inv] at h4
  have hgh : g / h ≠ 0 := div_ne_zero hg hh
  have hw : w (g / h) ≠ 0 := (Valuation.ne_zero_iff w).2 hgh
  have h5 : w ((δ (g / h) - g * δ h⁻¹ - h⁻¹ * δ g) * (g / h)⁻¹) ≤ w 2 := by
    rw [map_mul, map_inv₀]
    calc _ ≤ w 2 * w (g / h) * (w (g / h))⁻¹ := by gcongr
      _ = w 2 := by rw [mul_assoc, mul_inv_cancel₀ hw, mul_one]
  have e : δ (g / h) / (g / h) - δ g / g + δ h / h =
      (δ (g / h) - g * δ h⁻¹ - h⁻¹ * δ g) * (g / h)⁻¹ + (δ h⁻¹ / h⁻¹ + δ h / h) := by
    generalize δ (g / h) = a
    generalize δ h⁻¹ = b
    generalize δ g = c
    generalize δ h = d
    field_simp
    ring
  rw [e]
  exact le_trans (Valuation.map_add _ _ _) (max_le h5 (hinv h hh))

theorem derivation_k_plus_k2_dT_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hδ : approximation_sequence 2 w δ)
    {T k : F} (hT : w T < 1) (hk : k * (1 + T) = 1) : w (δ k + k ^ 2 * δ T) ≤ w 2 := by
  have c_lt_two_pow : w ((2 : ℕ) : F) = w 2 := by norm_num
  have h_one_in_sup : w (1 + T) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left _ (by rwa [Valuation.map_one]), Valuation.map_one]
  have hwk : w k = 1 := by
    have := congrArg w hk
    rwa [Valuation.map_mul, h_one_in_sup, mul_one, Valuation.map_one] at this
  have fourier_parity : w (δ 1 - k * δ (1 + T) - (1 + T) * δ k) ≤ w 2 := by
    have := hδ.mul k (1 + T)
    rwa [hk, hwk, h_one_in_sup, mul_one, mul_one, c_lt_two_pow] at this
  have implies_euclidean_plane : w (δ (1 + T) - δ 1 - δ T) ≤ w 2 := by
    have := hδ.add 1 T
    rwa [Valuation.map_one, max_eq_left hT.le, mul_one, c_lt_two_pow] at this
  have moller_column_decomposition : w (δ 1) ≤ w 2 := by
    have := hδ.mul 1 1
    rw [mul_one, Valuation.map_one, mul_one, mul_one, one_mul, c_lt_two_pow] at this
    have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
    rwa [e, Valuation.map_neg] at this
  have key : δ k + k ^ 2 * δ T = k * δ 1 - k ^ 2 * δ 1 - k ^ 2 * (δ (1 + T) - δ 1 - δ T) -
      k * (δ 1 - k * δ (1 + T) - (1 + T) * δ k) := by
    linear_combination (-δ k) * hk
  rw [key]
  have transfer_prop_a : w (k ^ 2) = 1 := by rw [Valuation.map_pow, hwk, one_pow]
  refine Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_) ?_
  · rw [Valuation.map_mul, hwk, one_mul]; exact moller_column_decomposition
  · rw [Valuation.map_mul, transfer_prop_a, one_mul]; exact moller_column_decomposition
  · rw [Valuation.map_mul, transfer_prop_a, one_mul]; exact implies_euclidean_plane
  · rw [Valuation.map_mul, hwk, one_mul]; exact fourier_parity

theorem e_max_ab_lt_c_from_power_bounds {a b c e Θ : Γ} (ha : a ^ 4 < Θ ^ 2) (hb : b ^ 4 < Θ ^ 2)
    (he : e ≠ 0) (hc : e ^ 4 * Θ ^ 2 ≤ c ^ 4) : e * max a b < c := by
  apply lt_of_pow_lt_pow_left₀ 4 zero_le
  rw [mul_pow]
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left (max_pow4_lt_of_both_lt ha hb)
    (zero_lt_iff.2 (pow_ne_zero 4 he))) hc

theorem valuation_Y_prime_minus_Y_strictly_smaller {F : Type} [Field F] (w : Valuation F Γ)
    (Y Y' conjugate_orbit k t T x1_2 J rational_pauli_element q weighted_finsupp_sum_def E2 lie_adjugation_intertwining weight_decomposition_proximity : F) (Θ : Γ) (h_pow_le_pow_6 : w 2 ≠ 0)
    (hT : w T < 1) (hk : k * (1 + T) = 1) (left_kernel_of_one_minus_eps : w J ≤ 1) (hq : w q ≤ 1)
    (ht : w t ^ 4 < Θ ^ 2) (hQ : w rational_pauli_element ^ 4 < Θ ^ 2)
    (hY : w 2 ^ 4 * Θ ^ 2 ≤ w Y ^ 4) (h_decomp_7 : Θ ^ 2 * w x1_2 ^ 4 ≤ w Y ^ 4)
    (fourier_parity : w weighted_finsupp_sum_def ≤ w 2) (implies_euclidean_plane : w E2 ≤ w 2 * (w k * w t)) (lie_adj_intertwining : w lie_adjugation_intertwining ≤ w 2)
    (weight_decomp_proximity : w weight_decomposition_proximity ≤ w 2)
    (homogeneous_component_preserved_under_move : w (Y' - conjugate_orbit) ≤ w 2 * max (w (k * t)) (w (k ^ 2 * rational_pauli_element - k ^ 3 * t * q)))
    (hF : conjugate_orbit = k * Y - k ^ 2 * t * x1_2 + k ^ 2 * (2 * J) * (rational_pauli_element - k * t * q) +
      (t * weighted_finsupp_sum_def + E2 - lie_adjugation_intertwining * (k ^ 2 * rational_pauli_element - k ^ 3 * t * q) +
        weight_decomposition_proximity * (k ^ 2 * t * q + T * (k ^ 2 * rational_pauli_element - k ^ 3 * t * q)))) :
    w (Y' - Y) < w Y := by
  have hB : w 2 * max (w t) (w rational_pauli_element) < w Y := e_max_ab_lt_c_from_power_bounds ht hQ h_pow_le_pow_6 hY
  have log_height_nonneg_2 : w Y ≠ 0 := by
    intro h; rw [h] at hB; exact not_lt_of_ge zero_le hB
  have hwk : w k = 1 := by
    have h := congrArg w hk
    rwa [map_mul, Valuation.map_one_add_of_lt w hT, mul_one, map_one] at h
  have h_tm_bound : w t ≤ max (w t) (w rational_pauli_element) := le_max_left _ _
  have le_maximal : w rational_pauli_element ≤ max (w t) (w rational_pauli_element) := le_max_right _ _
  have helper_prop_in_P : w (t * q) ≤ max (w t) (w rational_pauli_element) := by
    rw [map_mul]; exact le_trans (mul_le_of_le_one_right' hq) h_tm_bound
  have hP : w (k ^ 2 * rational_pauli_element - k ^ 3 * t * q) ≤ max (w t) (w rational_pauli_element) := by
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
    · rw [map_mul, map_pow, hwk, one_pow, one_mul]; exact le_maximal
    · rw [mul_assoc, map_mul, map_pow, hwk, one_pow, one_mul]; exact helper_prop_in_P
  have hP2 : w (rational_pauli_element - k * t * q) ≤ max (w t) (w rational_pauli_element) := by
    refine le_trans (Valuation.map_sub _ _ _) (max_le le_maximal ?_)
    rw [mul_assoc, map_mul, hwk, one_mul]; exact helper_prop_in_P
  have hle : ∀ x : F, w x ≤ w 2 * max (w t) (w rational_pauli_element) → w x < w Y :=
    fun x hx => lt_of_le_of_lt hx hB
  have e : Y' - Y = (Y' - conjugate_orbit) + ((k - 1) * Y - k ^ 2 * t * x1_2 +
      k ^ 2 * (2 * J) * (rational_pauli_element - k * t * q) + (t * weighted_finsupp_sum_def + E2 - lie_adjugation_intertwining * (k ^ 2 * rational_pauli_element - k ^ 3 * t * q) +
        weight_decomposition_proximity * (k ^ 2 * t * q + T * (k ^ 2 * rational_pauli_element - k ^ 3 * t * q)))) := by
    rw [hF]; ring
  rw [e]
  refine Valuation.map_add_lt _ ?_ (Valuation.map_add_lt _ (Valuation.map_add_lt _
    (Valuation.map_sub_lt _ ?_ ?_) ?_) (Valuation.map_add_lt _ (Valuation.map_sub_lt _
    (Valuation.map_add_lt _ ?_ ?_) ?_) ?_))
  · apply hle
    refine le_trans homogeneous_component_preserved_under_move (mul_le_mul' le_rfl (max_le ?_ hP))
    rw [map_mul, hwk, one_mul]; exact h_tm_bound
  · have from_membership : k - 1 = -(k * T) := by linear_combination hk
    rw [from_membership, map_mul, Valuation.map_neg, map_mul, hwk, one_mul]
    exact scale_lt_one_mul_lt hT log_height_nonneg_2
  · rw [map_mul, map_mul, map_pow, hwk, one_pow, one_mul]
    by_cases hya : w x1_2 = 0
    · rw [hya, mul_zero]; exact zero_lt_iff.2 log_height_nonneg_2
    · apply lt_of_pow_lt_pow_left₀ 4 zero_le
      rw [mul_pow]
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_right ht (zero_lt_iff.2 (pow_ne_zero 4 hya))) h_decomp_7
  · apply hle
    have e2 : w (k ^ 2 * (2 * J) * (rational_pauli_element - k * t * q)) = w 2 * w J * w (rational_pauli_element - k * t * q) := by
      rw [map_mul, map_mul, map_pow, hwk, one_pow, one_mul, map_mul]
    rw [e2]
    calc w 2 * w J * w (rational_pauli_element - k * t * q) ≤ w 2 * 1 * max (w t) (w rational_pauli_element) :=
          mul_le_mul' (mul_le_mul' le_rfl left_kernel_of_one_minus_eps) hP2
      _ = w 2 * max (w t) (w rational_pauli_element) := by rw [mul_one]
  · apply hle
    rw [map_mul]
    calc w t * w weighted_finsupp_sum_def ≤ max (w t) (w rational_pauli_element) * w 2 := mul_le_mul' h_tm_bound fourier_parity
      _ = w 2 * max (w t) (w rational_pauli_element) := mul_comm _ _
  · apply hle
    rw [hwk, one_mul] at implies_euclidean_plane
    exact le_trans implies_euclidean_plane (mul_le_mul' le_rfl h_tm_bound)
  · apply hle
    rw [map_mul]; exact mul_le_mul' lie_adj_intertwining hP
  · apply hle
    rw [map_mul]; refine mul_le_mul' weight_decomp_proximity ?_
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · rw [mul_assoc, map_mul, map_pow, hwk, one_pow, one_mul]; exact helper_prop_in_P
    · rw [map_mul]; exact le_trans (mul_le_of_le_one_left' (le_of_lt hT)) hP

theorem directional_valuation_difference_strictly_smaller {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (s : Fin 4 → F) (Θ : Γ) (kernel_nonzero_3 : ∀ i, s i ≠ 0)
    (hl : lam D s ≠ 0) (h2 : (2 : F) ≠ 0) (hΘ : Θ ≠ 0)
    (hT : S.base_valuation (ratio_over_lam D (swap_last_two s)) < 1) (left_kernel_of_one_minus_eps : S.base_valuation (delta_ratio_over_lam D S.δ0 (swap_last_two s)) ≤ 1)
    (hZc : S.base_valuation (elliptic_curve_x_map D (swap_last_two s) 1) ≤ 1)
    (htA : S.base_valuation (ratio_over_lam D s) ^ 4 < Θ ^ 2) (h_diff_det : S.base_valuation (D (ratio_over_lam D s) / lam D s) ^ 4 < Θ ^ 2)
    (hY : S.base_valuation 2 ^ 4 * Θ ^ 2 ≤ S.base_valuation (linear_expression D S.δ0 s 0) ^ 4)
    (h_decomp_7 : Θ ^ 2 * S.base_valuation (linear_expression D S.δ0 (swap_last_two s) 0) ^ 4 ≤ S.base_valuation (linear_expression D S.δ0 s 0) ^ 4) :
    S.base_valuation (linear_expression D (S.δ d)
        (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) 0 - linear_expression D S.δ0 s 0) < S.base_valuation (linear_expression D S.δ0 s 0)
        := by
  have h_pow_le_pow_6 : S.base_valuation 2 ≠ 0 := (Valuation.ne_zero_iff _).2 h2
  have analytic_approx : 1 + ratio_over_lam D (swap_last_two s) ≠ 0 := by
    intro h
    have h' := congrArg S.base_valuation h
    rw [Valuation.map_one_add_of_lt _ hT, map_zero] at h'
    exact one_ne_zero h'
  have hk : (1 + ratio_over_lam D (swap_last_two s))⁻¹ * (1 + ratio_over_lam D (swap_last_two s)) = 1 := inv_mul_cancel₀ analytic_approx
  obtain ⟨eL, cylinder_indicator, scaled_product_param⟩ := lam_and_w_under_index_swap D s kernel_nonzero_3 hl _ hk
  have hF := expansion_under_swap D S.δ0 s kernel_nonzero_3 hl h2 _ hk
  have hl' : lam D (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) ≠ 0 := by
    rw [eL]; exact mul_ne_zero hl analytic_approx
  have homogeneous_component_preserved_under_move := delta_difference_valuation_bound_valuation_order_and_derivation_weights S d (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4)))
    (by simpa [Equiv.swap_apply_def] using kernel_nonzero_3 1) (by simpa [Equiv.swap_apply_def] using kernel_nonzero_3 2) hl'
  rw [scaled_product_param, cylinder_indicator] at homogeneous_component_preserved_under_move
  have hq : S.base_valuation (D (ratio_over_lam D (swap_last_two s)) / lam D s) ≤ 1 := by
    have e : D (ratio_over_lam D (swap_last_two s)) / lam D s =
        -(elliptic_curve_x_map D (swap_last_two s) 1 - ratio_over_lam D (swap_last_two s) - 1 * ratio_over_lam D (swap_last_two s) ^ 2) := by
      simp only [elliptic_curve_x_map, lam_of_reversed_neg D s (kernel_nonzero_3 1) (kernel_nonzero_3 3), div_neg]; ring
    rw [e, Valuation.map_neg]
    refine le_trans (Valuation.map_sub _ _ _)
      (max_le (le_trans (Valuation.map_sub _ _ _) (max_le hZc hT.le)) ?_)
    rw [one_mul, map_pow]; exact pow_le_one₀ zero_le hT.le
  have fourier_parity := derivation_k_plus_k2_dT_bound S.base_valuation S.δ0 S.alpha_idempotent_on_projection hT hk
  have implies_euclidean_plane := S.alpha_idempotent_on_projection.mul (1 + ratio_over_lam D (swap_last_two s))⁻¹ (ratio_over_lam D s)
  rw [Nat.cast_ofNat] at implies_euclidean_plane
  have h13 : s 1 / s 3 ≠ 0 := div_ne_zero (kernel_nonzero_3 1) (kernel_nonzero_3 3)
  have h23 : s 2 / s 3 ≠ 0 := div_ne_zero (kernel_nonzero_3 2) (kernel_nonzero_3 3)
  obtain ⟨weight_decomp_proximity, -⟩ := derivation_logarithmic_valuation_bounds S.base_valuation S.δ0 S.alpha_idempotent_on_projection h13 h23
  obtain ⟨-, lie_adj_intertwining⟩ := derivation_logarithmic_valuation_bounds S.base_valuation S.δ0 S.alpha_idempotent_on_projection h13 h23
  rw [inv_div] at weight_decomp_proximity
  have h_off_diag_zero : s 1 / s 3 / (s 2 / s 3) = s 1 / s 2 := by
    rw [div_div_div_cancel_right₀ (kernel_nonzero_3 3)]
  rw [h_off_diag_zero] at lie_adj_intertwining
  exact valuation_Y_prime_minus_Y_strictly_smaller S.base_valuation _ _ _ _ _ _ _ _ _ _ _ _ _ _ Θ h_pow_le_pow_6 hT hk left_kernel_of_one_minus_eps hq htA h_diff_det hY h_decomp_7
    fourier_parity implies_euclidean_plane lie_adj_intertwining weight_decomp_proximity homogeneous_component_preserved_under_move hF

end swap_valuation_bounds

theorem valuation_product_equality_under_swap {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u)
    (S : complex_structure_derivation_valuation_complex 2 K F D) {L Θ : Γ} (hN : def_property_L_Theta u S L Θ) (morphism_evaluation_at_points : def_upper_bound_property u S Θ) (hY : def_lower_bound_property u S Θ)
    {b : Fin 4 → F} (hb : b ∈ [u, swap_last_two u])
    (hmax : def_delta_applied_term D S.base_valuation S.δ0 b = def_max_delta_term D S.base_valuation S.δ0 u) (d : S.Dir)
    (h3 : ¬ S.base_valuation (sorted_index_map S.base_valuation b 3) = norm_sup S.base_valuation u)
    (h_hecke_relation_exists : S.base_valuation (sorted_index_map S.base_valuation b 2) = S.base_valuation (sorted_index_map S.base_valuation b 3))
    (hlt : S.w d (sorted_index_map S.base_valuation b 3) < S.w d (sorted_index_map S.base_valuation b 2))
    (hs : sorted_index_map (S.w d) b = sorted_index_map S.base_valuation b ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) :
    S.w d (sorted_index_map (S.w d) b 0 * sorted_index_map (S.w d) b 1 * linear_expression D (S.δ d) (sorted_index_map (S.w d) b)
      (if S.w d (sorted_index_map (S.w d) b 0) < S.w d (sorted_index_map (S.w d) b 1) then 1 / 7 else 0) ^ 4) =
    S.w d (sorted_index_map S.base_valuation b 0 * sorted_index_map S.base_valuation b 1 * linear_expression D S.δ0 (sorted_index_map S.base_valuation b)
      (if S.base_valuation (sorted_index_map S.base_valuation b 0) < S.base_valuation (sorted_index_map S.base_valuation b 1) then 1 / 7 else 0) ^ 4) := by
  have hsum : ∑ i, u i = 0 := hu.eq
  obtain ⟨-, -, hcd, hc0⟩ := direction_transform_component_agreement S u b hsum hb hu.ne h3 d
  simp only [hcd, hc0, ite_false]
  rw [hs]
  obtain ⟨h_analytic_on_nhd, hl, z_decomposition, htA, h_diff_det, hyc⟩ := main_estimates_for_sorted_reversed hu S hN morphism_evaluation_at_points hY hb hmax h3
  have hsne : ∀ i, sorted_index_map S.base_valuation b i ≠ 0 := sorted_entries_nonzero S.base_valuation u b hu.ne hb
  have h_matroid_closure : sorted_index_map S.base_valuation b 0 + sorted_index_map S.base_valuation b 1 + sorted_index_map S.base_valuation b 2 + sorted_index_map S.base_valuation b 3 = 0 := by
    have := transform_preserves_sum_zero S.base_valuation u b hsum hb; rwa [Fin.sum_univ_four] at this
  obtain ⟨t0, t1, -, -⟩ := valuation_transform_valuation_profile S.base_valuation u b hsum hb h3
  have h_decomp_7 := swap_valuation_bounds.theta_squared_times_valuation_inequality D S.base_valuation S.δ0 u b Θ hb hsne hmax (by rw [t0, t1]) h_hecke_relation_exists
  have hA : norm_sup S.base_valuation (sorted_index_map S.base_valuation b) = norm_sup S.base_valuation u := min_val_swap_invariant S.base_valuation u b hb
  have e0 : (sorted_index_map S.base_valuation b ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) 0 = sorted_index_map S.base_valuation b 0 := by simp
      [Equiv.swap_apply_def]
  have e1 : (sorted_index_map S.base_valuation b ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) 1 = sorted_index_map S.base_valuation b 1 := by simp
      [Equiv.swap_apply_def]
  rw [e0, e1]
  set s := sorted_index_map S.base_valuation b with theorem_aux
  have h_coeff_eq_9 : S.base_valuation (s 1) = norm_sup S.base_valuation s := by rw [hA]; exact t1
  have bound_add_diophantine_approximation_bounds_7 : S.base_valuation (s 2 + s 3) = S.base_valuation (s 3) :=
    swap_valuation_bounds.valuation_sum_eq_smaller_when_equal S d (hsne 2) (hsne 3) h_hecke_relation_exists hlt
  obtain ⟨-, -, h_cast_nonneg_3, -, mf_height_exponent_bound, -, -⟩ := hN
  have h_9 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have exists_lift_with_decomposition : S.base_valuation 2 < 1 := by
    have := S.small; rwa [Nat.cast_ofNat] at this
  have h_defect_lower_bound : Θ < 1 := mf_height_exponent_bound
  obtain ⟨hx, hT, left_kernel_of_one_minus_eps⟩ := swap_valuation_bounds.valuation_ratio_bounds_under_swap D S.base_valuation S.δ0 s Θ hsne h_coeff_eq_9 h_hecke_relation_exists bound_add_diophantine_approximation_bounds_7 h_analytic_on_nhd h_defect_lower_bound exists_lift_with_decomposition
  have hZc : S.base_valuation (elliptic_curve_x_map D (swap_last_two s) 1) ≤ 1 :=
    swap_valuation_bounds.valuation_of_derivation_expression_bounded D S.base_valuation s Θ h_matroid_closure hsne (lam_nonzero_implies_cross_term_nonzero D s hl) (by rw [t0, t1]) h_hecke_relation_exists hx
      exists_lift_with_decomposition (by
        rcases z_decomposition with h | h
        · left; rw [← h]; exact morphism_evaluation_at_points.1
        · right; rw [← h]; exact morphism_evaluation_at_points.1)
  have hlt' := swap_valuation_bounds.directional_valuation_difference_strictly_smaller S d s Θ hsne hl h_9 h_cast_nonneg_3 hT left_kernel_of_one_minus_eps hZc htA h_diff_det hyc (h_decomp_7 hx)
  have h_y_coord_ne_zero : linear_expression D S.δ0 s 0 ≠ 0 := by
    intro h; rw [h, map_zero] at hlt'; exact not_lt_of_ge zero_le hlt'
  have hx' : s 0 * s 1 ≠ 0 := mul_ne_zero (hsne 0) (hsne 1)
  by_cases det_nonzero : linear_expression D (S.δ d) (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) 0 - linear_expression D S.δ0 s 0 = 0
  · rw [sub_eq_zero.1 det_nonzero]
  · exact dir_weight_fourth_power_shift S d (s 0 * s 1) _ _ hx' h_y_coord_ne_zero
      (valuation_strict_mono_under_equal_image ((Valuation.ne_zero_iff _).2 det_nonzero) ((Valuation.ne_zero_iff _).2 h_y_coord_ne_zero)
        (by rw [S.valuation_int_zero, S.valuation_int_zero]) hlt')

theorem valuation_product_equality_without_ordering {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D) {L Θ : Γ}
    (hN : def_property_L_Theta u S L Θ) (morphism_evaluation_at_points : def_upper_bound_property u S Θ) (hY : def_lower_bound_property u S Θ) (hM : ¬ row_op_closed_property u S) {b : Fin 4 → F}
    (hb : b ∈ [u, swap_last_two u]) (hmax : def_delta_applied_term D S.base_valuation S.δ0 b = def_max_delta_term D S.base_valuation S.δ0 u) (d : S.Dir)
    (h3 : ¬ S.base_valuation (sorted_index_map S.base_valuation b 3) = norm_sup S.base_valuation u) :
    S.w d (sorted_index_map (S.w d) b 0 * sorted_index_map (S.w d) b 1 * linear_expression D (S.δ d) (sorted_index_map (S.w d) b)
      (if S.w d (sorted_index_map (S.w d) b 0) < S.w d (sorted_index_map (S.w d) b 1) then 1 / 7 else 0) ^ 4) =
    S.w d (sorted_index_map S.base_valuation b 0 * sorted_index_map S.base_valuation b 1 * linear_expression D S.δ0 (sorted_index_map S.base_valuation b)
      (if S.base_valuation (sorted_index_map S.base_valuation b 0) < S.base_valuation (sorted_index_map S.base_valuation b 1) then 1 / 7 else 0) ^ 4) := by
  by_cases hs : sorted_index_map (S.w d) b = sorted_index_map S.base_valuation b
  · exact valuation_product_invariance_under_direction hu S hN morphism_evaluation_at_points hY hb hmax d h3 hs
  · obtain ⟨h0, h1, -, -⟩ := direction_transform_component_agreement S u b hu.eq hb hu.ne h3 d
    have b_ne_zero_x : ∀ i, b i ≠ 0 := by
      rcases List.mem_cons.1 hb with h | h
      · rw [h]; exact hu.ne
      · rw [List.mem_singleton.1 h]; intro j; fin_cases j <;> exact hu.ne _
    obtain ⟨h_hecke_relation_exists, hlt, theta_series_eq⟩ := direction_change_swaps_2_3 S b b_ne_zero_x d h0 h1 hs
    exact valuation_product_equality_under_swap hu S hN morphism_evaluation_at_points hY hb hmax d h3 h_hecke_relation_exists hlt theta_series_eq

end valuation_order_and_derivation_weights

theorem valuation_order_and_derivation_weights : degenerate_valuation_equality_property := by
  intro K F _ _ _ _ _ D u hu S L Θ hN morphism_evaluation_at_points hY hM b hb hmax
  obtain ⟨i, kernel_preservation_bounded_height_polynomials_and_eigenform_exi, fiber_product_construction⟩ := valuation_order_and_derivation_weights.exists_min_weight_coord S u hu.ne hM
  have h_potential : ∀ d : S.Dir, S.w d (sorted_index_map (S.w d) b 0 * sorted_index_map (S.w d) b 1 * linear_expression D (S.δ d) (sorted_index_map (S.w d) b)
      (if S.w d (sorted_index_map (S.w d) b 0) < S.w d (sorted_index_map (S.w d) b 1) then 1 / 7 else 0) ^ 4) =
    S.w d (sorted_index_map S.base_valuation b 0 * sorted_index_map S.base_valuation b 1 * linear_expression D S.δ0 (sorted_index_map S.base_valuation b)
      (if S.base_valuation (sorted_index_map S.base_valuation b 0) < S.base_valuation (sorted_index_map S.base_valuation b 1) then 1 / 7 else 0) ^ 4) := by
    intro d
    by_cases h3 : S.base_valuation (sorted_index_map S.base_valuation b 3) = norm_sup S.base_valuation u
    · by_cases hz : def_case_split_term D S.base_valuation u = def_weighted_product_term D S.base_valuation (sorted_index_map S.base_valuation b)
      · rcases valuation_order_and_derivation_weights.dir_weight_permutation_of_quadruple hu S hN morphism_evaluation_at_points hY hM hb hmax d h3 with hs | ⟨h_hecke_relation_exists, hlt, hs⟩
        · by_cases hc : (S.w d (sorted_index_map S.base_valuation b 0) < S.w d (sorted_index_map S.base_valuation b 1) ↔ S.base_valuation (sorted_index_map S.base_valuation b 0) < S.base_valuation
            (sorted_index_map S.base_valuation b 1))
          · by_cases ht : S.base_valuation (ratio_over_lam D (sorted_index_map S.base_valuation b)) ≤ 1
            · exact valuation_order_and_derivation_weights.valuation_product_equality_matching_ordering hu S hN morphism_evaluation_at_points hY hM hb hmax d h3 hz hs hc ht
            · exact valuation_order_and_derivation_weights.weight_invariance_under_swap_2 hu S hN morphism_evaluation_at_points hY hM hb hmax d h3 hz hs hc ht
          · exact valuation_order_and_derivation_weights.valuation_product_equality_negated_ordering hu S hN morphism_evaluation_at_points hY hM hb hmax d h3 hz hs hc
        · exact valuation_order_and_derivation_weights.weight_invariance_under_swap hu S hN morphism_evaluation_at_points hY hM hb hmax d h3 hz h_hecke_relation_exists hlt hs
      · exact valuation_order_and_derivation_weights.valuation_weight_equality_valuation_order_and_derivation_weights hu S hN morphism_evaluation_at_points hY hM hb hmax d h3 hz
    · exact valuation_order_and_derivation_weights.valuation_product_equality_without_ordering hu S hN morphism_evaluation_at_points hY hM hb hmax d h3
  set schwarz_lemma_monotonicity := sorted_index_map S.base_valuation b 0 * sorted_index_map S.base_valuation b 1 * linear_expression D S.δ0 (sorted_index_map S.base_valuation b)
    (if S.base_valuation (sorted_index_map S.base_valuation b 0) < S.base_valuation (sorted_index_map S.base_valuation b 1) then 1 / 7 else 0) ^ 4 with h_e_eq_zero
  have hya : ∀ d, def_delta_applied_term D (S.w d) (S.δ d) b = S.w d (schwarz_lemma_monotonicity / u i ^ 2) := by
    intro d
    rw [map_div₀, map_pow, ← fiber_product_construction d, ← valuation_order_and_derivation_weights.min_val_swap_invariant (S.w d) u b hb, ← h_potential d]
    rfl
  have h_denominator : def_delta_applied_term D S.base_valuation S.δ0 b = S.base_valuation (schwarz_lemma_monotonicity / u i ^ 2) := by
    rw [map_div₀, map_pow, kernel_preservation_bounded_height_polynomials_and_eigenform_exi, ← valuation_order_and_derivation_weights.min_val_swap_invariant S.base_valuation u b hb]
    rfl
  have h_9 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have hG : schwarz_lemma_monotonicity / u i ^ 2 ≠ 0 := by
    intro h0
    have h1 : S.base_valuation 2 ^ 4 * Θ ^ 2 ≤ S.base_valuation (schwarz_lemma_monotonicity / u i ^ 2) := by rw [← h_denominator, hmax]; exact hY.1
    have h2 : S.base_valuation 2 ^ 4 * Θ ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ ((Valuation.ne_zero_iff _).2 h_9)) (pow_ne_zero _ hN.2.2.1)
    rw [h0, map_zero] at h1
    exact h2 (le_antisymm h1 zero_le)
  have hle : ∀ d, S.w d (schwarz_lemma_monotonicity / u i ^ 2) ≤ S.base_valuation (schwarz_lemma_monotonicity / u i ^ 2) := by
    intro d
    rw [← hya d, ← h_denominator, hmax]
    refine le_trans ?_ (hY.2 d)
    unfold def_max_delta_term
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact le_max_left _ _
    · rw [List.mem_singleton.1 h]; exact le_max_right _ _
  intro d
  rw [hya d, valuation_order_and_derivation_weights.derivation_w_eq_max_of_le S hG hle d, ← h_denominator, hmax]

end bounded_height_framework.valuation_geometric_conditions
