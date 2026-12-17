import Proofs.polynomial_valuation_dichotomy

namespace bounded_height_framework.valuation_dichotomy_main
open bounded_height_framework.derivation_valuation_complex Classical

theorem lex_order_le_iff_lex_order_valuation_injectivity {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : a ≤ b ↔ log_cubed_bound a < log_cubed_bound b ∨ (log_cubed_bound a = log_cubed_bound b ∧ valuation_int_part b ≤ valuation_int_part a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe, WithZero.coe_le_coe,
    neg_le_neg_iff]
  exact Prod.Lex.le_iff

theorem valuation_injective_on_positive {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : log_cubed_bound a = log_cubed_bound b) (h' : valuation_int_part a = valuation_int_part b) : a = b :=
  le_antisymm ((lex_order_le_iff_lex_order_valuation_injectivity ha hb).2 (.inr ⟨h, h'.ge⟩)) ((lex_order_le_iff_lex_order_valuation_injectivity hb ha).2 (.inr ⟨h.symm, h'.le⟩))

theorem lex_order_lt_iff_lex_order_valuation_injectivity {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : a < b ↔ log_cubed_bound a < log_cubed_bound b ∨ (log_cubed_bound a = log_cubed_bound b ∧ valuation_int_part b < valuation_int_part a) := by
  rw [← not_le, lex_order_le_iff_lex_order_valuation_injectivity hb ha]
  constructor
  · intro h
    rcases lt_trichotomy (log_cubed_bound a) (log_cubed_bound b) with c | c | c
    · exact .inl c
    · exact .inr ⟨c, not_le.1 fun e => h (.inr ⟨c.symm, e⟩)⟩
    · exact (h (.inl c)).elim
  · rintro (c | ⟨c, e⟩) (f | ⟨f, g⟩) <;> first | linarith | omega

theorem first_component_multiplicative {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : log_cubed_bound (a * b) = log_cubed_bound a + log_cubed_bound b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [← WithZero.coe_mul, log_cubed_bound, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe]
  rfl

theorem second_component_multiplicative {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : valuation_int_part (a * b) = valuation_int_part a + valuation_int_part b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [← WithZero.coe_mul, valuation_int_part, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe]
  exact neg_add _ _

theorem log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent : log_cubed_bound 1 = 0 := by have := first_component_multiplicative one_ne_zero one_ne_zero; simp at this; exact this
theorem one_valuation_int_part_algebraic_laws : valuation_int_part 1 = 0 := by have := second_component_multiplicative one_ne_zero one_ne_zero; simp at this; exact this
theorem valuation_pow_gamma_ordered_group_construction {a : Γ} (ha : a ≠ 0) (n : ℕ) : log_cubed_bound (a ^ n) = n * log_cubed_bound a := by
  induction n with
  | zero => simp [log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent]
  | succ n h => rw [pow_succ, first_component_multiplicative (pow_ne_zero _ ha) ha, h]; push_cast; ring
theorem residue_pow {a : Γ} (ha : a ≠ 0) (n : ℕ) : valuation_int_part (a ^ n) = n * valuation_int_part a := by
  induction n with
  | zero => simp [one_valuation_int_part_algebraic_laws]
  | succ n h => rw [pow_succ, second_component_multiplicative (pow_ne_zero _ ha) ha, h]; push_cast; ring
theorem exists_element_with_given_val_zero_res (r : ℝ) : ∃ Y : Γ, Y ≠ 0 ∧ log_cubed_bound Y = r ∧ valuation_int_part Y = 0 :=
  ⟨((Multiplicative.ofAdd (toLex (r, 0)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ), WithZero.coe_ne_zero, by simp [log_cubed_bound], by simp [valuation_int_part]⟩

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem finite_set_construction_valuation_residue_and_edge_descent (N : ℕ) (L : List F) : (bounded_integer_span_derivation_valuation_complex N L).Finite := by
  have h : {e : Fin L.length → ℤ | ∀ i, e i ∈ Set.Icc (-(N : ℤ)) N}.Finite :=
    Set.Finite.pi' fun _ => Set.finite_Icc _ _
  refine (h.image fun e => ∏ i, L.get i ^ e i).subset ?_
  rintro g ⟨e, he, rfl⟩
  exact ⟨e, fun i => abs_le.1 (he i), rfl⟩

theorem mem_of_list_in_construction {N : ℕ} (hN : 0 < N) {L : List F} {a : F} (ha : a ∈ L) : a ∈ bounded_integer_span_derivation_valuation_complex N L := by
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  refine ⟨fun t => if t = i then 1 else 0, fun t => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp; omega
  · rw [Finset.prod_eq_single i] <;> simp +contextual

theorem quotient_in_span_set {N : ℕ} (hN : 0 < N) {L : List F} {a b : F} (ha : a ∈ L) (hb : b ∈ L) (h0 : b ≠ 0) :
    a / b ∈ bounded_integer_span_derivation_valuation_complex N L := by
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  obtain ⟨j, rfl⟩ := List.get_of_mem hb
  by_cases h : i = j
  · subst h; exact ⟨0, fun t => by simp, by rw [div_self h0]; simp⟩
  refine ⟨fun t => if t = i then 1 else if t = j then -1 else 0, fun t => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp <;> omega
  · rw [Finset.prod_eq_mul i j h] <;> simp +contextual [Ne.symm h, div_eq_mul_inv]

theorem finite_derivation_set (u : Fin 4 → F) : (le_base u).Finite :=
  ((Set.finite_range u).union (Set.finite_range fun c : Fin 4 × Fin 4 => u c.1 + u c.2)).subset <| by
    rintro g (⟨i, rfl⟩ | ⟨i, j, rfl⟩)
    exacts [.inl ⟨i, rfl⟩, .inr ⟨(i, j), rfl⟩]

theorem mem_derivation_set (D : Derivation K F F) (δ : F → F) (u : Fin 4 → F) (i : Fin 4) : u i ∈ test_list D δ u := by
  unfold test_list
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨i, rfl⟩)))

theorem valuation_agrees_on_derivation_set {D : Derivation K F F} {δ : F → F} {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) {w v : Valuation F Γ}
    (h : ∀ g ∈ closure_set D δ u, valuation_int_part (w g) = valuation_int_part (v g) ∧ (w g ≤ 1 → v g ≤ 1)) (i : Fin 4) : to_fin_conversion w u i = to_fin_conversion v u i := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (u i)
  have boolean_component_weight : norm_sup v u = v (u j) := by
    refine le_antisymm (Finset.sup_le fun k _ => ?_) (Finset.le_sup (f := fun i => v (u i)) (Finset.mem_univ j))
    have h1 := (h _ (quotient_in_span_set (by norm_num) (mem_derivation_set D δ u k) (mem_derivation_set D δ u j) (hu j))).2
    rw [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [hu j])), div_le_one₀ (zero_lt_iff.2 (by simp [hu j]))] at h1
    exact h1 (hj ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k))
  have e := fun k => (h _ (mem_of_list_in_construction (by norm_num) (mem_derivation_set D δ u k))).1
  unfold to_fin_conversion
  rw [boolean_component_weight, show norm_sup w u = w (u j) from hj, e, e]

end bounded_height_framework.valuation_dichotomy_main
