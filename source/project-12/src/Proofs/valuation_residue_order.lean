import Proofs.valuation_geometric_conditions

noncomputable section

namespace bounded_height_framework.valuation_geometric_conditions

open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework bounded_height_framework.valuation_dichotomy_main
open Equiv

namespace valuation_residue_and_edge_descent

section
theorem lex_order_le_iff_lex_order_valuation_injectivity {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : a ≤ b ↔ log_cubed_bound a < log_cubed_bound b ∨ (log_cubed_bound a = log_cubed_bound b ∧ valuation_int_part b ≤ valuation_int_part
    a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe,
      WithZero.coe_le_coe,
    neg_le_neg_iff]
  exact Prod.Lex.le_iff

theorem valuation_injective_on_positive {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : log_cubed_bound a = log_cubed_bound b) (h' : valuation_int_part a = valuation_int_part b) : a = b :=
  le_antisymm ((lex_order_le_iff_lex_order_valuation_injectivity ha hb).2 (.inr ⟨h, h'.ge⟩)) ((lex_order_le_iff_lex_order_valuation_injectivity hb ha).2 (.inr ⟨h.symm, h'.le⟩))

theorem lex_order_lt_iff_lex_order_valuation_injectivity {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : a < b ↔ log_cubed_bound a < log_cubed_bound b ∨ (log_cubed_bound a = log_cubed_bound b ∧ valuation_int_part b < valuation_int_part
    a) := by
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
  simp only [← WithZero.coe_mul, log_cubed_bound, WithZero.coe_ne_zero, dif_neg, not_false_eq_true,
      WithZero.unzero_coe]
  rfl

theorem second_component_multiplicative {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : valuation_int_part (a * b) = valuation_int_part a + valuation_int_part b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [← WithZero.coe_mul, valuation_int_part, WithZero.coe_ne_zero, dif_neg, not_false_eq_true,
      WithZero.unzero_coe]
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
  ⟨((Multiplicative.ofAdd (toLex (r, 0)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ), WithZero.coe_ne_zero, by
      simp [log_cubed_bound], by simp [valuation_int_part]⟩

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

theorem quotient_in_span_set {N : ℕ} (hN : 0 < N) {L : List F} {a b : F} (ha : a ∈ L) (hb : b ∈ L) (h0 : b
    ≠ 0) :
    a / b ∈ bounded_integer_span_derivation_valuation_complex N L := by
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  obtain ⟨j, rfl⟩ := List.get_of_mem hb
  by_cases h : i = j
  · subst h; exact ⟨0, fun t => by simp, by rw [div_self h0]; simp⟩
  refine ⟨fun t => if t = i then 1 else if t = j then -1 else 0, fun t => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp <;> omega
  · rw [Finset.prod_eq_mul i j h] <;> simp +contextual [Ne.symm h, div_eq_mul_inv]

theorem finite_derivation_set (u : Fin 4 → F) : (valuation_dichotomy_main.le_base u).Finite :=
  ((Set.finite_range u).union (Set.finite_range fun c : Fin 4 × Fin 4 => u c.1 + u c.2)).subset <|
      by
    rintro g (⟨i, rfl⟩ | ⟨i, j, rfl⟩)
    exacts [.inl ⟨i, rfl⟩, .inr ⟨(i, j), rfl⟩]

theorem mem_derivation_set (D : Derivation K F F) (δ : F → F) (u : Fin 4 → F) (i : Fin 4) : u i ∈ valuation_dichotomy_main.test_list
    D δ u := by
  unfold valuation_dichotomy_main.test_list
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨i,
      rfl⟩)))

theorem valuation_agrees_on_derivation_set {D : Derivation K F F} {δ : F → F} {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) {w v :
    Valuation F Γ}
    (h : ∀ g ∈ valuation_dichotomy_main.closure_set D δ u, valuation_int_part (w g) = valuation_int_part (v g) ∧ (w g ≤ 1 → v g ≤ 1)) (i : Fin 4) : to_fin_conversion w u i
        = to_fin_conversion v u i := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (u i)
  have boolean_component_weight : norm_sup v u = v (u j) := by
    refine le_antisymm (Finset.sup_le fun k _ => ?_) (Finset.le_sup (f := fun i => v (u i))
        (Finset.mem_univ j))
    have h1 := (h _ (quotient_in_span_set (by norm_num) (mem_derivation_set D δ u k) (mem_derivation_set D δ u j) (hu
        j))).2
    rw [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [hu j])), div_le_one₀ (zero_lt_iff.2
        (by simp [hu j]))] at h1
    exact h1 (hj ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k))
  have e := fun k => (h _ (mem_of_list_in_construction (by norm_num) (mem_derivation_set D δ u k))).1
  unfold to_fin_conversion
  rw [boolean_component_weight, show norm_sup w u = w (u j) from hj, e, e]

variable {D : Derivation K F F}

theorem strict_mono_weight {p : ℕ} (S : complex_structure_derivation_valuation_complex p K F D) (d : S.Dir) {g h : F} (H : S.base_valuation g < S.base_valuation h) : S.w d g
    < S.w d h := by
  have hh : h ≠ 0 := by rintro rfl; simp at H
  rcases eq_or_ne g 0 with rfl | hg
  · simpa [zero_lt_iff] using hh
  rw [lex_order_lt_iff_lex_order_valuation_injectivity (by simpa using hg) (by simpa using hh)] at H ⊢
  rw [S.size, S.size]
  exact H.imp_right fun c => absurd c.2 (by rw [S.valuation_int_zero, S.valuation_int_zero]; exact lt_irrefl _)

theorem nonneg_finsupp_sum_zero_implies_zero {ι : Type} {f : ι → ℤ} (hf : f.support.Finite) (h0 : ∀ i, 0 ≤ f i) (hs : ∑ᶠ
    i, f i ≤ 0)
    (i : ι) : f i = 0 :=
  le_antisymm ((single_le_finsum i hf h0).trans hs) (h0 i)

variable {B : Set F} {T : (F → F) → (F → F) → Set F} (C : search_tree_structure D B T)

theorem connected_prop_spreads_along_edges (P : C.V → Prop) (h : ∀ e e', C.Edge e e' → P e.1 → P e'.1) {x : C.V} (hx : P x)
    (y : C.V) :
    P y := by
  have key : ∀ z, P C.root ↔ P z := fun z => by
    induction C.conn z with
    | refl => rfl
    | tail _ e ih => obtain ⟨d, d', e⟩ := e; exact ih.trans ⟨h _ _ e, h _ _ (C.symm _ _ e)⟩
  exact (key y).1 ((key x).2 hx)

theorem valuation_edge_descent_yields_zero (val : (Σ x, (C.S x).Dir) → Γ) (b : ℝ → Prop) (hb : ∀ r s, b r → r ≤ s → b s)
    (h1 : ∀ x d, val ⟨x, d⟩ ≠ 0 → b (log_cubed_bound (val ⟨x, d⟩)) → (∀ d', val ⟨x, d'⟩ ≠ 0 ∧ log_cubed_bound (val ⟨x, d'⟩) =
        log_cubed_bound (val ⟨x, d⟩)) ∧
      ((∀ d', 0 ≤ valuation_int_part (val ⟨x, d'⟩)) → ∀ d', valuation_int_part (val ⟨x, d'⟩) = 0))
    (h2 : ∀ e e', C.Edge e e' → val e ≠ 0 → val e' ≠ 0 ∧ ∃ l : ℝ, 0 < l ∧ log_cubed_bound (val e') = log_cubed_bound (val e) -
        l * valuation_int_part (val e))
    (h3 : ∀ e, (∃ e', C.Edge e e') ∨ 0 ≤ valuation_int_part (val e)) {e0} (n0 : val e0 ≠ 0) (index_three : b (log_cubed_bound (val e0))) :
    ∃ Y, Y ≠ 0 ∧ valuation_int_part Y = 0 ∧ ∀ e, val e = Y := by
  have := C.finite
  let A : Set C.V := {x | ∃ d, val ⟨x, d⟩ ≠ 0 ∧ b (log_cubed_bound (val ⟨x, d⟩))}
  let m : C.V → ℝ := fun x => if h : x ∈ A then log_cubed_bound (val ⟨x, h.choose⟩) else 0
  have hm : ∀ x d, val ⟨x, d⟩ ≠ 0 → b (log_cubed_bound (val ⟨x, d⟩)) → m x = log_cubed_bound (val ⟨x, d⟩) := fun x d n c => by
    have h : x ∈ A := ⟨d, n, c⟩
    simp only [m, dif_pos h]
    exact ((h1 x d n c).1 _).2
  obtain ⟨x0, ⟨d0, n1, g23_has_valuation_one⟩, hx⟩ := Set.exists_max_image A m (Set.toFinite _) ⟨e0.1, e0.2, n0, index_three⟩
  rw [hm x0 d0 n1 g23_has_valuation_one] at hx
  set M := log_cubed_bound (val ⟨x0, d0⟩)
  have top : ∀ x, (∃ d, val ⟨x, d⟩ ≠ 0 ∧ log_cubed_bound (val ⟨x, d⟩) = M) →
      ∀ d, val ⟨x, d⟩ ≠ 0 ∧ log_cubed_bound (val ⟨x, d⟩) = M ∧ valuation_int_part (val ⟨x, d⟩) = 0 := by
    rintro x ⟨d, n, c⟩
    obtain ⟨p, q⟩ := h1 x d n (c ▸ g23_has_valuation_one)
    refine fun d' => ⟨(p d').1, (p d').2.trans c, q (fun d' => ?_) d'⟩
    rcases h3 ⟨x, d'⟩ with ⟨e', he⟩ | h
    · obtain ⟨n', l, hl, el⟩ := h2 _ _ he (p d').1
      by_contra hn
      have : (valuation_int_part (val ⟨x, d'⟩) : ℝ) < 0 := by exact_mod_cast not_le.1 hn
      have lt : M < log_cubed_bound (val e') := by rw [el, (p d').2, c]; nlinarith
      have tower_function_growth_tower_construction := hb _ _ g23_has_valuation_one lt.le
      exact absurd (hm e'.1 e'.2 n' tower_function_growth_tower_construction ▸ hx e'.1 ⟨e'.2, n', tower_function_growth_tower_construction⟩) (not_le.2 lt)
    · exact h
  have all := connected_prop_spreads_along_edges C (fun x => ∃ d, val ⟨x, d⟩ ≠ 0 ∧ log_cubed_bound (val ⟨x, d⟩) = M) (fun e e' he h =>
      by
    obtain ⟨n, c, o⟩ := top _ h e.2
    obtain ⟨n', l, -, el⟩ := h2 _ _ he n
    exact ⟨e'.2, n', by rw [el, show valuation_int_part (val e) = 0 from o, show log_cubed_bound (val e) = M from c]; simp⟩) ⟨d0,
        n1, rfl⟩
  have approx_zero_diophantine_approximation_main_3 := (top _ (all x0) d0).2.2
  exact ⟨_, n1, approx_zero_diophantine_approximation_main_3, fun e => have ⟨n, c, o⟩ := top _ (all e.1) e.2; valuation_injective_on_positive n n1 c (o.trans
      approx_zero_diophantine_approximation_main_3.symm)⟩

theorem edge_valuation_value_decreases {e e'} (he : C.Edge e e') {g : F} (hg : g ∈ T ((C.S e.1).δ e.2) (C.q e.1 e.2))
    (n : (C.S e.1).w e.2 g ≠ 0) : (C.S e'.1).w e'.2 g ≠ 0 ∧ ∃ l : ℝ, 0 < l ∧
      log_cubed_bound ((C.S e'.1).w e'.2 g) = log_cubed_bound ((C.S e.1).w e.2 g) - l * valuation_int_part ((C.S e.1).w e.2 g) :=
  have ⟨_, _, l, hl, h⟩ := C.edge e e' he
  ⟨by simpa using n, l, hl, (h g hg).2.1⟩

theorem dependent_condition_perm_invariant {u : Fin 4 → F} (s : valuation_dichotomy_main.sub_equiv_inductive D u) (σ : Equiv.Perm (Fin 4)) : valuation_dichotomy_main.sub_equiv_inductive D (u ∘ σ)
    where
  eq := (Equiv.sum_comp σ u).trans s.eq
  ne _ := s.ne _
  off _ _ h := s.off _ _ (σ.injective.ne h)
  coprime_quadruple_derivative_nonzero := have ⟨i, j, h⟩ := s.coprime_quadruple_derivative_nonzero; ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem direction_nonempty_under_condition {u : Fin 4 → F} (s : valuation_dichotomy_main.sub_equiv_inductive D u) (hB : valuation_dichotomy_main.le_base u ⊆ B) (x : C.V) : Nonempty
    (C.S x).Dir :=
  have ⟨i, j, h⟩ := s.coprime_quadruple_derivative_nonzero
  have ⟨_, d, _⟩ := C.full _ (hB (.inl ⟨i, rfl⟩)) _ (hB (.inl ⟨j, rfl⟩)) h
  connected_prop_spreads_along_edges C (fun x => Nonempty (C.S x).Dir) (fun _ e' _ _ => ⟨e'.2⟩) ⟨d⟩ x

theorem perm_valuation_formula (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (E : F) :
    valuation_lt_r w (u ∘ σ) E = (w ((∏ i, u i) ^ 2 / u (σ 0)) * w E ^ 7) ^ 7 := by
  unfold valuation_lt_r
  rw [show ∏ i, (u ∘ σ) i = ∏ i, u i from Equiv.prod_comp σ u, ← map_pow w E, ← map_mul]
  congr 2
  simp only [Function.comp]; ring
end

theorem max_valuation_index_characterization {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (S : complex_structure_derivation_valuation_complex 2 K F D) (hS : ¬ row_op_closed_property u S) (d : S.Dir)
    (k : Fin 4) : S.base_valuation (u k) = norm_sup S.base_valuation u ↔ ∀ m, S.w d (u m) ≤ S.w d (u k) := by
  have h1 : ∀ c : K, S.base_valuation (algebraMap K F c) ≤ 1 → S.w d (algebraMap K F c) ≤ 1 := by
    intro c h
    rcases eq_or_ne (algebraMap K F c) 0 with h0 | h0
    · simp [h0]
    have n0 : S.base_valuation (algebraMap K F c) ≠ 0 := by simpa using h0
    have nd : S.w d (algebraMap K F c) ≠ 0 := by simpa using h0
    rw [lex_order_le_iff_lex_order_valuation_injectivity n0 one_ne_zero] at h
    rw [lex_order_le_iff_lex_order_valuation_injectivity nd one_ne_zero, S.size, S.const, one_valuation_int_part_algebraic_laws]
    rcases h with h | h
    · exact .inl h
    · exact .inr ⟨h.1, le_rfl⟩
  have h2 : ∀ g, S.base_valuation g < 1 → S.w d g < 1 := fun g h => by
    simpa using strict_mono_weight S d (g := g) (h := 1) (by simpa using h)
  have hle : ∀ m, S.base_valuation (u m) ≤ norm_sup S.base_valuation u := fun m =>
    Finset.le_sup (f := fun i => S.base_valuation (u i)) (Finset.mem_univ m)
  have pos : ∀ m, 0 < S.w d (u m) := fun m => zero_lt_iff.2 (by simpa using hu m)
  unfold row_op_closed_property at hS
  push Not at hS
  constructor
  · intro hk m
    by_cases hm : S.base_valuation (u m) = norm_sup S.base_valuation u
    · obtain ⟨c, hc⟩ := hS k m hk
      have g1 : S.base_valuation (u m / u k) = 1 := by
        rw [map_div₀, hm, hk, div_self]
        rw [← hk]; simpa using hu k
      have c1 : S.base_valuation (algebraMap K F c) ≤ 1 := by
        have := S.base_valuation.map_sub (u m / u k) (u m / u k - algebraMap K F c)
        rw [sub_sub_cancel, g1] at this
        exact this.trans (max_le le_rfl hc.le)
      have := S.w d |>.map_add (u m / u k - algebraMap K F c) (algebraMap K F c)
      rw [sub_add_cancel] at this
      have h3 := this.trans (max_le (h2 _ hc).le (h1 c c1))
      rwa [map_div₀, div_le_one₀ (pos k)] at h3
    · have lt : S.base_valuation (u m) < S.base_valuation (u k) := hk ▸ lt_of_le_of_ne (hle m) hm
      exact (strict_mono_weight S d lt).le
  · intro h
    by_contra hk
    obtain ⟨i, -, hi⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => S.base_valuation (u i)
    have lt : S.base_valuation (u k) < S.base_valuation (u i) := by
      have : S.base_valuation (u i) = norm_sup S.base_valuation u := hi.symm
      exact this ▸ lt_of_le_of_ne (hle k) hk
    exact absurd (h i) (not_le.2 (strict_mono_weight S d lt))

theorem exists_vertex_with_nonvanishing {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : valuation_dichotomy_main.sub_equiv_inductive D u) {B : Set F} (hB : def_set_F_generators D u ⊆ B)
    (C : search_tree_structure D B fun δ _ => def_set_F_extended D δ u) : ∃ x, row_op_closed_property u (C.S x) := by
  by_contra hno
  push Not at hno
  have hu := hs.ne
  have hmem : ∀ (δ : F → F) (m k : Fin 4), u m / u k ∈ def_set_F_extended D δ u := fun δ m k =>
    quotient_in_span_set (by norm_num) (List.mem_append_left _ (mem_derivation_set D δ u m))
      (List.mem_append_left _ (mem_derivation_set D δ u k)) (hu k)
  have conv : ∀ (w : Valuation F Γ) (m k : Fin 4), w (u m / u k) ≤ 1 ↔ w (u m) ≤ w (u k) :=
    fun w m k => by rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (by simpa using hu k))]
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => (C.S C.root).base_valuation (u i)
  have top : ∀ x, (C.S x).base_valuation (u i) = norm_sup (C.S x).base_valuation u := by
    intro x
    refine connected_prop_spreads_along_edges C (fun x => (C.S x).base_valuation (u i) = norm_sup (C.S x).base_valuation u) (fun e e' he h => ?_)
      (x := C.root) hi.symm x
    obtain ⟨-, -, len, -, H⟩ := C.edge e e' he
    have a := (max_valuation_index_characterization hu _ (hno e.1) e.2 i).1 h
    refine (max_valuation_index_characterization hu _ (hno e'.1) e'.2 i).2 fun m => ?_
    exact (conv _ m i).1 (((H _ (hmem _ m i)).2.2).1 ((conv _ m i).2 (a m)))
  have hD : ∀ m, D (u i / u m) = 0 := by
    intro m
    by_contra hD
    obtain ⟨x, d, lt⟩ := C.full _ (hB (.inl (.inl ⟨i, rfl⟩))) _ (hB (.inl (.inl ⟨m, rfl⟩))) hD
    exact absurd ((max_valuation_index_characterization hu _ (hno x) d i).1 (top x) m) (not_le.2 lt)
  obtain ⟨a, b, hab⟩ := hs.coprime_quadruple_derivative_nonzero
  apply hab
  have e : u a / u b = (u i / u b) / (u i / u a) := by
    have := hu a; have := hu b; have := hu i; field_simp
  rw [e, Derivation.leibniz_div, hD, hD]
  simp

theorem valuation_transform_mul {len : ℝ} {a a' b b' : Γ}
    (ha : (a = 0 ↔ a' = 0) ∧ valuation_int_part a' = -valuation_int_part a ∧ log_cubed_bound a' = log_cubed_bound a - len * valuation_int_part a)
    (hb : (b = 0 ↔ b' = 0) ∧ valuation_int_part b' = -valuation_int_part b ∧ log_cubed_bound b' = log_cubed_bound b - len * valuation_int_part b) :
    (a * b = 0 ↔ a' * b' = 0) ∧ valuation_int_part (a' * b') = -valuation_int_part (a * b) ∧
      log_cubed_bound (a' * b') = log_cubed_bound (a * b) - len * valuation_int_part (a * b) := by
  by_cases h0 : a = 0 ∨ b = 0
  · have k_nonneg : a' = 0 ∨ b' = 0 := h0.imp ha.1.1 hb.1.1
    have e1 : a * b = 0 := mul_eq_zero.2 h0
    have e2 : a' * b' = 0 := mul_eq_zero.2 k_nonneg
    rw [e1, e2]
    simp [valuation_int_part, log_cubed_bound]
  · rw [not_or] at h0
    have na' : a' ≠ 0 := fun h => h0.1 (ha.1.2 h)
    have alg_indep_tactic : b' ≠ 0 := fun h => h0.2 (hb.1.2 h)
    refine ⟨⟨fun h => absurd h (mul_ne_zero h0.1 h0.2),
      fun h => absurd h (mul_ne_zero na' alg_indep_tactic)⟩, ?_, ?_⟩
    · rw [second_component_multiplicative na' alg_indep_tactic, second_component_multiplicative h0.1 h0.2, ha.2.1, hb.2.1]; ring
    · rw [first_component_multiplicative na' alg_indep_tactic, first_component_multiplicative h0.1 h0.2, second_component_multiplicative h0.1 h0.2, ha.2.2, hb.2.2]; push_cast; ring

theorem valuation_transform_pow {len : ℝ} {a a' : Γ}
    (ha : (a = 0 ↔ a' = 0) ∧ valuation_int_part a' = -valuation_int_part a ∧ log_cubed_bound a' = log_cubed_bound a - len * valuation_int_part a) (n : ℕ) :
    (a ^ n = 0 ↔ a' ^ n = 0) ∧ valuation_int_part (a' ^ n) = -valuation_int_part (a ^ n) ∧
      log_cubed_bound (a' ^ n) = log_cubed_bound (a ^ n) - len * valuation_int_part (a ^ n) := by
  induction n with
  | zero => simp [one_valuation_int_part_algebraic_laws, log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent]
  | succ n ih => rw [pow_succ, pow_succ]; exact valuation_transform_mul ih ha

theorem valuation_transform_div {len : ℝ} {a a' b b' : Γ}
    (ha : (a = 0 ↔ a' = 0) ∧ valuation_int_part a' = -valuation_int_part a ∧ log_cubed_bound a' = log_cubed_bound a - len * valuation_int_part a)
    (hb : (b = 0 ↔ b' = 0) ∧ valuation_int_part b' = -valuation_int_part b ∧ log_cubed_bound b' = log_cubed_bound b - len * valuation_int_part b) (nb : b ≠ 0) :
    (a / b = 0 ↔ a' / b' = 0) ∧ valuation_int_part (a' / b') = -valuation_int_part (a / b) ∧
      log_cubed_bound (a' / b') = log_cubed_bound (a / b) - len * valuation_int_part (a / b) := by
  have alg_indep_tactic : b' ≠ 0 := fun h => nb (hb.1.2 h)
  have inv : ∀ c : Γ, c ≠ 0 → valuation_int_part c⁻¹ = -valuation_int_part c ∧ log_cubed_bound c⁻¹ = -log_cubed_bound c := fun c hc => by
    have h1 := second_component_multiplicative (inv_ne_zero hc) hc
    have h2 := first_component_multiplicative (inv_ne_zero hc) hc
    rw [inv_mul_cancel₀ hc, one_valuation_int_part_algebraic_laws] at h1
    rw [inv_mul_cancel₀ hc, log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent] at h2
    exact ⟨by linarith, by linarith⟩
  have hi : (b⁻¹ = 0 ↔ b'⁻¹ = 0) ∧ valuation_int_part b'⁻¹ = -valuation_int_part b⁻¹ ∧
      log_cubed_bound b'⁻¹ = log_cubed_bound b⁻¹ - len * valuation_int_part b⁻¹ := by
    refine ⟨by simp [nb, alg_indep_tactic], ?_, ?_⟩
    · rw [(inv b nb).1, (inv b' alg_indep_tactic).1, hb.2.1]
    · rw [(inv b nb).2, (inv b' alg_indep_tactic).2, (inv b nb).1, hb.2.2]; push_cast; ring
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact valuation_transform_mul ha hi

theorem valuation_transform_preserved_by_derivation_op {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : valuation_dichotomy_main.sub_equiv_inductive D u) (w w' : Valuation F Γ) (δ : F → F)
    (len : ℝ) (H : ∀ g ∈ def_set_F_extended D δ u, valuation_int_part (w' g) = -valuation_int_part (w g) ∧
      log_cubed_bound (w' g) = log_cubed_bound (w g) - len * valuation_int_part (w g) ∧ (w g ≤ 1 ↔ w' g ≤ 1))
    (b : Fin 4 → F) (hb : b ∈ [u, swap_last_two u]) :
    valuation_int_part (def_delta_applied_term D w' δ b) = -valuation_int_part (def_delta_applied_term D w δ b) ∧
      log_cubed_bound (def_delta_applied_term D w' δ b) = log_cubed_bound (def_delta_applied_term D w δ b) - len * valuation_int_part (def_delta_applied_term D w δ b) := by
  have G : ∀ g ∈ def_set_F_extended D δ u, (w g = 0 ↔ w' g = 0) ∧ valuation_int_part (w' g) = -valuation_int_part (w g) ∧
      log_cubed_bound (w' g) = log_cubed_bound (w g) - len * valuation_int_part (w g) := fun g hg =>
    ⟨by simp, (H g hg).1, (H g hg).2.1⟩
  have mu : ∀ i, u i ∈ def_set_F_extended D δ u := fun i =>
    mem_of_list_in_construction (by norm_num) (List.mem_append_left _ (mem_derivation_set D δ u i))
  have hA : ∀ i j, w (u i) < w (u j) ↔ w' (u i) < w' (u j) := fun i j => by
    have h := (H _ (quotient_in_span_set (by norm_num) (List.mem_append_left _ (mem_derivation_set D δ u j))
      (List.mem_append_left _ (mem_derivation_set D δ u i)) (hs.ne i))).2.2
    rw [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [hs.ne i])),
      div_le_one₀ (zero_lt_iff.2 (by simp [hs.ne i]))] at h
    rw [← not_le, ← not_le, h]
  have hB : ∀ i j, w (u i) ≤ w (u j) ↔ w' (u i) ≤ w' (u j) := fun i j => by
    rw [← not_lt, ← not_lt, hA]
  obtain ⟨ρ, rfl⟩ : ∃ ρ : Perm (Fin 4), b = u ∘ ρ := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact ⟨1, rfl⟩
    · refine ⟨swap 0 2 * swap 1 3, funext fun i => ?_⟩
      fin_cases i <;> simp [swap_last_two, Equiv.swap_apply_def]
  have sorted_index_id : sorted_index_map w (u ∘ ρ) = sorted_index_map w' (u ∘ ρ) := by
    simp only [sorted_index_map, Function.comp_apply, hA]
  obtain ⟨τ, hτ⟩ : ∃ τ : Perm (Fin 4), sorted_index_map w (u ∘ ρ) = u ∘ τ := by
    unfold sorted_index_map
    split_ifs
    · exact ⟨ρ * swap 0 1 * swap 2 3, rfl⟩
    · exact ⟨ρ * swap 0 1 * 1, rfl⟩
    · exact ⟨ρ * 1 * swap 2 3, rfl⟩
    · exact ⟨ρ * 1 * 1, rfl⟩
  unfold def_delta_applied_term
  rw [← sorted_index_id, hτ]
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun i => w ((u ∘ τ) i)
  have hn : norm_sup w (u ∘ τ) = w (u (τ k)) := hk
  have hn' : norm_sup w' (u ∘ τ) = w' (u (τ k)) :=
    le_antisymm (Finset.sup_le fun i _ => (hB _ _).1
      (hk ▸ Finset.le_sup (f := fun i => w ((u ∘ τ) i)) (Finset.mem_univ i)))
      (Finset.le_sup (f := fun i => w' ((u ∘ τ) i)) (Finset.mem_univ k))
  have my : ∀ c ∈ ({1 / 7, 0} : Set F), linear_expression D δ (u ∘ τ) c ∈ def_set_F_extended D δ u := fun c hc => by
    refine mem_of_list_in_construction (by norm_num) (List.mem_append_right _ (List.mem_flatMap.2
      ⟨⇑τ, by simp, ?_⟩))
    rcases hc with rfl | rfl <;> simp
  unfold def_delta_weighted_term
  rw [hn, hn']
  simp only [Function.comp_apply, map_mul, map_pow, hA]
  have gy := G _ (my (if w' (u (τ 0)) < w' (u (τ 1)) then 1 / 7 else 0) (by split_ifs <;> simp))
  have r := valuation_transform_div (valuation_transform_mul (valuation_transform_mul (G _ (mu (τ 0)))
    (G _ (mu (τ 1)))) (valuation_transform_pow gy 4)) (valuation_transform_pow (G _ (mu (τ k))) 2)
    (pow_ne_zero _ (by simp [hs.ne]))
  exact ⟨r.2.1, r.2.2⟩

theorem edge_valuation_transform_exists {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : valuation_dichotomy_main.sub_equiv_inductive D u) {B : Set F}
    (C : search_tree_structure D B fun δ _ => def_set_F_extended D δ u) (e e' : Σ x, (C.S x).Dir) (he : C.Edge e e') :
    ∃ len : ℝ, 0 < len ∧ ∀ b ∈ [u, swap_last_two u],
      valuation_int_part (def_delta_applied_term D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) b) = -valuation_int_part (def_delta_applied_term D ((C.S e.1).w e.2) ((C.S e.1).δ
                          e.2) b) ∧
      log_cubed_bound (def_delta_applied_term D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) b) = log_cubed_bound (def_delta_applied_term D ((C.S e.1).w e.2) ((C.S e.1).δ
                       e.2) b) - len * valuation_int_part (def_delta_applied_term D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) b) := by
  obtain ⟨hδ, -, len, hlen, H⟩ := C.edge e e' he
  refine ⟨len, hlen, fun b hb => ?_⟩
  rw [← hδ]
  exact valuation_transform_preserved_by_derivation_op hs _ _ _ len (fun g hg => H g hg) b hb

theorem valuation_commutes_with_transform {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    sorted_index_map w (swap_last_two u) = swap_last_two (sorted_index_map w u) := by
  funext i
  by_cases h1 : w (u 1) < w (u 0) <;> by_cases h2 : w (u 3) < w (u 2) <;>
    fin_cases i <;> simp [sorted_index_map, swap_last_two, h1, h2, Equiv.swap_apply_def]

theorem nonneg_leading_term_under_subalgebra {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (R : Subalgebra K F) (w : Valuation F Γ) (δ : F → F)
    (hR : ∀ g ∈ R, D g ∈ R ∧ δ g ∈ R ∧ 0 ≤ valuation_int_part (w g)) (s : Fin 4 → F)
    (hs : ∀ i, s i ∈ R ∧ (s i)⁻¹ ∈ R) (hl : (lam D s)⁻¹ ∈ R) : 0 ≤ valuation_int_part (def_delta_weighted_term D w δ s) := by
  have hc : ∀ c : K, algebraMap K F c ∈ R := R.algebraMap_mem
  have h2 : (2 : F) ∈ R := by have := hc 2; rwa [map_ofNat] at this
  have h2' : (2 : F)⁻¹ ∈ R := by have := hc 2⁻¹; rwa [map_inv₀, map_ofNat] at this
  have hd : ∀ a b : F, a ∈ R → b⁻¹ ∈ R → a / b ∈ R := fun a b ha hb => by
    rw [div_eq_mul_inv]; exact R.mul_mem ha hb
  have log_height_division_bound : ∀ i j, s i / s j ∈ R ∧ (s i / s j)⁻¹ ∈ R := fun i j => by
    rw [inv_div]
    exact ⟨hd _ _ (hs i).1 (hs j).2, hd _ _ (hs j).1 (hs i).2⟩
  have hom : ∀ i j, derivative_ratio_valuation_dichotomy_main D (s i / s j) ∈ R := fun i j => hd _ _ (hR _ (log_height_division_bound i j).1).1 (log_height_division_bound i j).2
  have htA : ratio_over_lam D s ∈ R := hd _ _ (hom 0 1) hl
  have h_is_integral_2 : delta_ratio_over_lam D δ s ∈ R := by
    have a := log_height_division_bound 0 1
    have b := log_height_division_bound 1 3
    refine hd _ _ (hd _ _ (hd _ _ (R.sub_mem (R.mul_mem (hR _ a.1).2.1 (hR _ b.1).1)
      (R.mul_mem (hR _ b.1).2.1 (hR _ a.1).1)) ?_) h2') hl
    rw [mul_inv]; exact R.mul_mem a.2 b.2
  have hyc : ∀ c : F, c ∈ R → linear_expression D δ s c ∈ R := fun c hc' => by
    have b := log_height_division_bound 1 3
    exact R.add_mem (R.sub_mem (hR _ htA).2.1 (hd _ _ (R.mul_mem (hd _ _ (hR _ b.1).2.1 b.2)
      (hR _ htA).1) hl)) (R.mul_mem (R.mul_mem (R.mul_mem hc' htA) h2) h_is_integral_2)
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (s i)
  unfold def_delta_weighted_term
  rw [show norm_sup w s = w (s j) from hj, ← map_pow, ← map_div₀]
  refine (hR _ (hd _ _ (R.mul_mem (R.mul_mem (hs 0).1 (hs 1).1) (R.pow_mem (hyc _ ?_) 4)) ?_)).2.2
  · split_ifs
    · have := hc (1 / 7); rwa [map_div₀, map_one, map_ofNat] at this
    · exact R.zero_mem
  · rw [← inv_pow]; exact R.pow_mem (hs j).2 2

theorem nonneg_valuation_at_leaf_no_edge {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : valuation_dichotomy_main.sub_equiv_inductive D u) (hu : valuation_divisibility_property_valuation_dichotomy_main K u fun _ e => e = 0
        ∨ 7 ≤ e)
    {B : Set F} (hB : def_set_F_generators D u ⊆ B) (C : search_tree_structure D B fun δ _ => def_set_F_extended D δ u) {L Θ : Γ}
    (hN : ∀ x, def_property_L_Theta u (C.S x) L Θ) (morphism_evaluation_at_points : ∀ x, def_upper_bound_property u (C.S x) Θ) (h_indep_4 : edge_valuation_divisibility_condition) (x : C.V) (d : (C.S
        x).Dir)
    (hd : ¬ ∃ e', C.Edge ⟨x, d⟩ e') : ∀ b ∈ [u, swap_last_two u], 0 ≤ valuation_int_part (def_delta_applied_term D ((C.S x).w d) ((C.S x).δ d)
        b) := by
  intro b hb
  have hb' : b = u ∨ b = swap_last_two u := by simpa using hb
  rcases C.kinds x d with h | h | h
  · exact absurd h hd
  · obtain ⟨R, hB', hR⟩ := h
    have hlist : ∀ i, ∃ k, b i = u k := fun i => by
      rcases hb' with rfl | rfl
      · exact ⟨i, rfl⟩
      · fin_cases i
        exacts [⟨2, by simp [swap_last_two]⟩, ⟨3, by simp [swap_last_two]⟩, ⟨0, by simp [swap_last_two]⟩,
          ⟨1, by simp [swap_last_two]⟩]
    have sorted_index_id : ∀ i, ∃ k, sorted_index_map ((C.S x).w d) b i = u k := fun i => by
      simp only [sorted_index_map, Function.comp_apply]; exact hlist _
    have hu' : ∀ k, u k ∈ R ∧ (u k)⁻¹ ∈ R := fun k =>
      hB' _ (hB (Set.mem_union_left _ (Or.inl ⟨k, rfl⟩)))
    obtain ⟨a, ha⟩ := sorted_index_id 1
    obtain ⟨c, hc⟩ := sorted_index_id 3
    have hl : lam D (sorted_index_map ((C.S x).w d) b) = derivative_ratio_valuation_dichotomy_main D (u a / u c) := by unfold lam; rw [ha, hc]
    refine nonneg_leading_term_under_subalgebra R _ _ (fun g hg => ⟨(hR g hg).1, (hR g hg).2.1, (hR g hg).2.2.2⟩) _
      (fun i => ?_) ?_
    · obtain ⟨k, hk⟩ := sorted_index_id i; rw [hk]; exact hu' k
    · rw [hl]; exact (hB' _ (hB (Set.mem_union_right _ (Or.inl ⟨a, c, rfl⟩)))).2
  · have h2 := h_indep_4 K F D u hs (C.S x) L Θ (hN x) hu d (C.q x d) h
    unfold def_delta_applied_term
    rcases hb' with rfl | rfl
    · exact (h2 _ (by simp)).2.1
    · rw [valuation_commutes_with_transform]; exact (h2 _ (by simp)).2.1

theorem two_ne_zero_in_field {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  intro h
  apply two_ne_zero (α := K)
  apply (algebraMap K F).injective
  rw [map_ofNat, h, map_zero]

theorem valuation_of_ratio_is_zero {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (g : F) (a : Fin 4 → F) : valuation_int_part (S.base_valuation g / norm_sup S.base_valuation a ^ 2) = 0 := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4)) Finset.univ_nonempty
    fun i => S.base_valuation (a i)
  unfold norm_sup
  rw [hi, ← map_pow, ← map_div₀]
  exact S.valuation_int_zero _

theorem valuation_of_delta_expression_is_zero {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (u : Fin 4 → F) : valuation_int_part (def_max_delta_term D S.base_valuation S.δ0 u) = 0 := by
  unfold def_max_delta_term
  rcases max_choice (def_delta_applied_term D S.base_valuation S.δ0 u) (def_delta_applied_term D S.base_valuation S.δ0 (swap_last_two u)) with h | h <;> rw [h] <;>
    · unfold def_delta_applied_term def_delta_weighted_term; exact valuation_of_ratio_is_zero S _ _

theorem valuation_le_max_valuation_residue_and_edge_descent {a Y : Γ} (ha : a ≠ 0) : log_cubed_bound a ≤ log_cubed_bound (max a Y) := by
  have hm : max a Y ≠ 0 := ((zero_lt_iff.2 ha).trans_le (le_max_left _ _)).ne'
  rcases (lex_order_le_iff_lex_order_valuation_injectivity ha hm).1 (le_max_left _ _) with h | h
  · exact h.le
  · exact h.1.le

theorem valuation_of_two_is_constant {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {B : Set F} (C : search_tree_structure D B fun δ _ => def_set_F_extended D δ u)
    (y z : C.V) : (C.S y).base_valuation 2 = (C.S z).base_valuation 2 := by
  have h2 := two_ne_zero_in_field (K := K) (F := F)
  have hc : ∀ x d, valuation_int_part ((C.S x).w d 2) = 0 := fun x d => by
    have := (C.S x).const d 2
    rwa [map_ofNat] at this
  refine connected_prop_spreads_along_edges C (fun x => (C.S x).base_valuation 2 = (C.S z).base_valuation 2) (fun e e' he h => ?_) rfl y
  have hm : (2 : F) ∈ def_set_F_extended D ((C.S e.1).δ e.2) u := by
    unfold def_set_F_extended
    exact mem_of_list_in_construction (by norm_num) (List.mem_append_left _ (by unfold valuation_dichotomy_main.test_list; simp))
  have n : (C.S e.1).w e.2 2 ≠ 0 := by simpa using h2
  obtain ⟨-, l, -, hl⟩ := edge_valuation_value_decreases C he hm n
  rw [← h]
  refine valuation_injective_on_positive (by simpa using h2) (by simpa using h2) ?_ (by rw [(C.S _).valuation_int_zero, (C.S _).valuation_int_zero])
  rw [← (C.S e'.1).size e'.2, hl, hc, (C.S e.1).size]
  simp


theorem maximal_vertex_satisfies_property {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : valuation_dichotomy_main.sub_equiv_inductive D u) (hu : valuation_divisibility_property_valuation_dichotomy_main K u fun _ e => e = 0
        ∨ 7 ≤ e)
    {B : Set F} (hB : def_set_F_generators D u ⊆ B) (C : search_tree_structure D B fun δ _ => def_set_F_extended D δ u) {L Θ : Γ}
    (hN : ∀ x, def_property_L_Theta u (C.S x) L Θ) (morphism_evaluation_at_points : ∀ x, def_upper_bound_property u (C.S x) Θ) (h_second : nondegenerate_case_property) (h_indep_4 : edge_valuation_divisibility_condition) (x : C.V)
    (hx : ∀ y, def_max_delta_term D (C.S y).base_valuation (C.S y).δ0 u ≤ def_max_delta_term D (C.S x).base_valuation (C.S x).δ0 u) : def_lower_bound_property u (C.S x) Θ := by
  have h2 := two_ne_zero_in_field (K := K) (F := F)
  have hw := valuation_of_two_is_constant C
  have hΘ : Θ ≠ 0 := (hN x).2.2.1
  have valuation_subring_integral_2 : (C.S x).base_valuation 2 ^ 4 * Θ ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by simpa using h2)) (pow_ne_zero _ hΘ)
  have h_t_eq_s : ∀ y, (C.S y).base_valuation 2 ^ 4 * Θ ^ 2 = (C.S x).base_valuation 2 ^ 4 * Θ ^ 2 := fun y => by rw [hw y x]
  obtain ⟨z, hz⟩ := exists_vertex_with_nonvanishing hs hB C
  have alt_path_symplectic : (C.S x).base_valuation 2 ^ 4 * Θ ^ 2 ≤ def_max_delta_term D (C.S x).base_valuation (C.S x).δ0 u :=
    (h_t_eq_s z).symm.le.trans (((h_second K F D u hs (C.S z) L Θ (hN z) (morphism_evaluation_at_points z)).1 hz).trans (hx z))
  have omega1_relation : def_max_delta_term D (C.S x).base_valuation (C.S x).δ0 u ≠ 0 := ((zero_lt_iff.2 valuation_subring_integral_2).trans_le alt_path_symplectic).ne'
  have finite_prod_swap := valuation_of_delta_expression_is_zero (C.S x) u
  have key : ∀ y, ∃ Y : Γ, Y ≠ 0 ∧ ∀ d, ∀ b ∈ [u, swap_last_two u],
      log_cubed_bound (max (def_delta_applied_term D ((C.S y).w d) ((C.S y).δ d) b) Y) ≤ log_cubed_bound (def_max_delta_term D (C.S x).base_valuation (C.S x).δ0 u) := by
    intro y
    obtain ⟨Y, log_height_nonneg_2, -, h_height_lower, hY⟩ := (h_second K F D u hs (C.S y) L Θ (hN y) (morphism_evaluation_at_points y)).2
    refine ⟨Y, log_height_nonneg_2, fun d b hb => ?_⟩
    rw [hY d b hb]
    have hyb : def_delta_applied_term D (C.S y).base_valuation (C.S y).δ0 b ≤ def_max_delta_term D (C.S y).base_valuation (C.S y).δ0 u := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    have hle : max (def_delta_applied_term D (C.S y).base_valuation (C.S y).δ0 b) Y ≤ def_max_delta_term D (C.S x).base_valuation (C.S x).δ0 u :=
      max_le (hyb.trans (hx y)) (h_height_lower.le.trans (max_le (hx y) ((h_t_eq_s y).le.trans alt_path_symplectic)))
    have hm0 : max (def_delta_applied_term D (C.S y).base_valuation (C.S y).δ0 b) Y ≠ 0 :=
      ((zero_lt_iff.2 log_height_nonneg_2).trans_le (le_max_right _ _)).ne'
    rcases (lex_order_le_iff_lex_order_valuation_injectivity hm0 omega1_relation).1 hle with h | h
    · exact h.le
    · exact h.1.le
  refine ⟨alt_path_symplectic, fun d => ?_⟩
  have hb : ∀ b ∈ [u, swap_last_two u],
      def_delta_applied_term D ((C.S x).w d) ((C.S x).δ d) b ≤ def_max_delta_term D (C.S x).base_valuation (C.S x).δ0 u := by
    intro b hb
    by_contra hlt
    rw [not_le] at hlt
    have ha : def_delta_applied_term D ((C.S x).w d) ((C.S x).δ d) b ≠ 0 := (zero_le.trans_lt hlt).ne'
    obtain ⟨Y, -, hY⟩ := key x
    have l1 := (valuation_le_max_valuation_residue_and_edge_descent (Y := Y) ha).trans (hY d b hb)
    rcases (lex_order_lt_iff_lex_order_valuation_injectivity omega1_relation ha).1 hlt with h | ⟨heq, ho⟩
    · linarith
    rw [finite_prod_swap] at ho
    by_cases he : ∃ e', C.Edge ⟨x, d⟩ e'
    · obtain ⟨e', coroot_commutes_with_other_e⟩ := he
      obtain ⟨len, hlen, hB'⟩ := edge_valuation_transform_exists hs C ⟨x, d⟩ e' coroot_commutes_with_other_e
      obtain ⟨ho', hl'⟩ := hB' b hb
      dsimp only at ho' hl'
      have ha' : def_delta_applied_term D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) b ≠ 0 := by
        intro h0
        rw [h0, show valuation_int_part (0 : Γ) = 0 by simp [valuation_int_part]] at ho'
        omega
      obtain ⟨Y', -, hY'⟩ := key e'.1
      have height_2_decomposition := (valuation_le_max_valuation_residue_and_edge_descent (Y := Y') ha').trans (hY' e'.2 b hb)
      have hr : ((valuation_int_part (def_delta_applied_term D ((C.S x).w d) ((C.S x).δ d) b) : ℤ) : ℝ) < 0 := by exact_mod_cast ho
      have := mul_neg_of_pos_of_neg hlen hr
      linarith
    · exact absurd (nonneg_valuation_at_leaf_no_edge hs hu hB C hN morphism_evaluation_at_points h_indep_4 x d he b hb) (not_le.2 ho)
  exact max_le (hb u (by simp)) (hb (swap_last_two u) (by simp))

theorem derivation_expression_is_valued_element {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) : ∃ g, def_delta_applied_term D w δ b = w g := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun i => w (sorted_index_map w b i)
  unfold def_delta_applied_term def_delta_weighted_term
  refine ⟨sorted_index_map w b 0 * sorted_index_map w b 1 * linear_expression D δ (sorted_index_map w b)
    (if w (sorted_index_map w b 0) < w (sorted_index_map w b 1) then 1 / 7 else 0) ^ 4 / sorted_index_map w b j ^ 2, ?_⟩
  rw [map_div₀, map_pow]
  unfold norm_sup
  rw [hj]

theorem nonvanishing_preserved_under_valuation_order {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w w' : Valuation F Γ} (δ : F → F) {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0)
    (hc : ∀ i j, w (b i) < w (b j) ↔ w' (b i) < w' (b j)) (h : def_delta_applied_term D w δ b ≠ 0) :
    def_delta_applied_term D w' δ b ≠ 0 := by
  have hs : sorted_index_map w b = sorted_index_map w' b := by unfold sorted_index_map; simp only [hc 1 0, hc 3 2]
  obtain ⟨drop_first_var_aeval, e0⟩ : ∃ k, sorted_index_map w' b 0 = b k := ⟨_, rfl⟩
  obtain ⟨product_le_c_m_sq_both_le_m, e1⟩ : ∃ k, sorted_index_map w' b 1 = b k := ⟨_, rfl⟩
  unfold def_delta_applied_term def_delta_weighted_term at h ⊢
  rw [hs, e0, e1] at h
  simp only [hc drop_first_var_aeval product_le_c_m_sq_both_le_m] at h
  rw [e0, e1]
  refine div_ne_zero (fun h0 => h ?_) (pow_ne_zero _ ?_)
  · rw [map_eq_zero] at h0
    rw [h0, map_zero, zero_div]
  · unfold norm_sup
    refine (lt_of_lt_of_le ?_
      (Finset.le_sup (f := fun i => w' (sorted_index_map w' b i)) (Finset.mem_univ 0))).ne'
    simpa [e0, zero_lt_iff] using hb drop_first_var_aeval

theorem edge_preserves_maximal_derivation_value {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hs : valuation_dichotomy_main.sub_equiv_inductive D u)
    (hu : valuation_divisibility_property_valuation_dichotomy_main K u fun _ e => e = 0 ∨ 7 ≤ e) {B : Set F} (hB : def_set_F_generators D u ⊆ B)
    (C : search_tree_structure D B fun δ _ => def_set_F_extended D δ u) {L Θ : Γ} (hN : ∀ x, def_property_L_Theta u (C.S x) L Θ)
    (morphism_evaluation_at_points : ∀ x, def_upper_bound_property u (C.S x) Θ) (h_second : nondegenerate_case_property) (shift_invariance_2 : degenerate_valuation_equality_property) (h_indep_4 : edge_valuation_divisibility_condition)
    (e e' : Σ x, (C.S x).Dir) (he : C.Edge e e')
    (hx : ∀ y, def_max_delta_term D (C.S y).base_valuation (C.S y).δ0 u ≤ def_max_delta_term D (C.S e.1).base_valuation (C.S e.1).δ0 u)
    (hnm : ¬ row_op_closed_property u (C.S e.1)) :
    def_max_delta_term D (C.S e'.1).base_valuation (C.S e'.1).δ0 u = def_max_delta_term D (C.S e.1).base_valuation (C.S e.1).δ0 u := by
  obtain ⟨x, d⟩ := e
  obtain ⟨y, d'⟩ := e'
  dsimp only at hx hnm ⊢
  set M := def_max_delta_term D (C.S x).base_valuation (C.S x).δ0 u with hM
  have hT := maximal_vertex_satisfies_property hs hu hB C hN morphism_evaluation_at_points h_second h_indep_4 x hx
  have h2 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero _).2 two_ne_zero
  have exists_lift_with_decomposition : ∀ w : Valuation F Γ, w 2 ≠ 0 := fun w => (map_ne_zero w).2 h2
  have hΘ : Θ ≠ 0 := (hN x).2.2.1
  have h_height_error_eq : (C.S x).base_valuation 2 ^ 4 * Θ ^ 2 ≤ M := hT.1
  have omega1_relation : M ≠ 0 := fun h0 => mul_ne_zero (pow_ne_zero 4 (exists_lift_with_decomposition _)) (pow_ne_zero 2 hΘ)
    (le_antisymm (h0 ▸ h_height_error_eq) zero_le')
  have exists_block_diagonal_realization : ∀ z : C.V, ∀ b, valuation_int_part (def_delta_applied_term D (C.S z).base_valuation (C.S z).δ0 b) = 0 := fun z b => by
    obtain ⟨g, hg⟩ := derivation_expression_is_valued_element D (C.S z).base_valuation (C.S z).δ0 b
    rw [hg]
    exact (C.S z).valuation_int_zero g
  obtain ⟨b, main_result_assembled_ultrametric_germ_davenport, hb⟩ : ∃ b ∈ [u, swap_last_two u], def_delta_applied_term D (C.S x).base_valuation (C.S x).δ0 b = M := by
    rcases max_choice (def_delta_applied_term D (C.S x).base_valuation (C.S x).δ0 u) (def_delta_applied_term D (C.S x).base_valuation (C.S x).δ0 (swap_last_two u))
      with h | h
    · exact ⟨u, by simp, by simp only [hM, def_max_delta_term]; exact h.symm⟩
    · exact ⟨swap_last_two u, by simp, by simp only [hM, def_max_delta_term]; exact h.symm⟩
  have hMod : valuation_int_part M = 0 := hb ▸ exists_block_diagonal_realization x b
  have homogeneous_lift_valuation_coefficient_matrix_encoding := shift_invariance_2 K F D u hs (C.S x) L Θ (hN x) (morphism_evaluation_at_points x) hT hnm b main_result_assembled_ultrametric_germ_davenport hb d
  obtain ⟨len, -, hBe⟩ := edge_valuation_transform_exists hs C ⟨x, d⟩ ⟨y, d'⟩ he
  obtain ⟨h_valuation_zero_4, h_le_seventh_iterate⟩ := hBe b main_result_assembled_ultrametric_germ_davenport
  dsimp only at h_valuation_zero_4 h_le_seventh_iterate
  rw [homogeneous_lift_valuation_coefficient_matrix_encoding, hMod] at h_valuation_zero_4 h_le_seventh_iterate
  simp only [neg_zero, Int.cast_zero, mul_zero, sub_zero] at h_valuation_zero_4 h_le_seventh_iterate
  obtain ⟨hδ, -, l, -, hg⟩ := C.edge ⟨x, d⟩ ⟨y, d'⟩ he
  have h_delta_prime_bound : (C.S x).δ d = (C.S y).δ d' := hδ
  have hbu : ∀ i, ∃ k, b i = u k := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at main_result_assembled_ultrametric_germ_davenport
    rcases main_result_assembled_ultrametric_germ_davenport with rfl | rfl
    · exact fun i => ⟨i, rfl⟩
    · intro i; fin_cases i
      exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
  have b_ne_zero_x : ∀ i, b i ≠ 0 := fun i => by
    obtain ⟨k, hk⟩ := hbu i
    rw [hk]
    exact hs.ne k
  have hmem : ∀ i j, b j / b i ∈ def_set_F_extended D ((C.S x).δ d) u := fun i j => by
    obtain ⟨k, hk⟩ := hbu i
    obtain ⟨k', hk'⟩ := hbu j
    rw [hk, hk']
    exact quotient_in_span_set (by norm_num) (List.mem_append_left _ (mem_derivation_set D _ u k'))
      (List.mem_append_left _ (mem_derivation_set D _ u k)) (hs.ne k)
  have hcmp : ∀ i j, (C.S x).w d (b i) < (C.S x).w d (b j) ↔
      (C.S y).w d' (b i) < (C.S y).w d' (b j) := fun i j => by
    have := (hg _ (hmem i j)).2.2
    dsimp only at this
    rw [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simpa using b_ne_zero_x i)),
      div_le_one₀ (zero_lt_iff.2 (by simpa using b_ne_zero_x i))] at this
    rw [← not_le, ← not_le, this]
  have hne' : def_delta_applied_term D ((C.S y).w d') ((C.S y).δ d') b ≠ 0 := by
    rw [← h_delta_prime_bound]
    exact nonvanishing_preserved_under_valuation_order D _ b_ne_zero_x hcmp (homogeneous_lift_valuation_coefficient_matrix_encoding ▸ omega1_relation)
  have h2_applied : (C.S y).base_valuation 2 = (C.S x).base_valuation 2 := by
    have module_hom : (2 : F) ∈ def_set_F_extended D ((C.S x).δ d) u :=
      mem_of_list_in_construction (by norm_num) (List.mem_append_left _ (by unfold valuation_dichotomy_main.test_list; simp))
    obtain ⟨-, linear_le_tower, -⟩ := hg 2 module_hom
    dsimp only at linear_le_tower
    have hc : ∀ z (generator_difference : (C.S z).Dir), valuation_int_part ((C.S z).w generator_difference 2) = 0 := fun z generator_difference => by
      have := (C.S z).const generator_difference 2
      rwa [map_ofNat] at this
    rw [hc] at linear_le_tower
    simp only [Int.cast_zero, mul_zero, sub_zero] at linear_le_tower
    apply valuation_injective_on_positive (exists_lift_with_decomposition _) (exists_lift_with_decomposition _)
    · rw [← (C.S y).size d' 2, linear_le_tower, (C.S x).size d 2]
    · rw [(C.S y).valuation_int_zero, (C.S x).valuation_int_zero]
  obtain ⟨-, Y, log_height_nonneg_2, constant_valuation, h_height_lower, h_morphism_result⟩ := h_second K F D u hs (C.S y) L Θ (hN y) (morphism_evaluation_at_points y)
  have m_sum_le_y : Y < M := lt_of_lt_of_le h_height_lower (max_le (hx y) (by rw [h2_applied]; exact h_height_error_eq))
  have h_log_cubed : log_cubed_bound Y < log_cubed_bound M := by
    rcases (lex_order_lt_iff_lex_order_valuation_injectivity log_height_nonneg_2 omega1_relation).1 m_sum_le_y with h | ⟨-, h⟩
    · exact h
    · rw [hMod, constant_valuation] at h
      exact absurd h (lt_irrefl _)
  have defect_bound_2 : max (def_delta_applied_term D ((C.S y).w d') ((C.S y).δ d') b) Y =
      def_delta_applied_term D ((C.S y).w d') ((C.S y).δ d') b :=
    max_eq_left ((lex_order_lt_iff_lex_order_valuation_injectivity log_height_nonneg_2 hne').2 (.inl (h_le_seventh_iterate ▸ h_log_cubed))).le
  have hy := h_morphism_result d' b main_result_assembled_ultrametric_germ_davenport
  rw [defect_bound_2, h_le_seventh_iterate] at hy
  have hy0 : Y < def_delta_applied_term D (C.S y).base_valuation (C.S y).δ0 b := by
    rcases lt_or_ge Y (def_delta_applied_term D (C.S y).base_valuation (C.S y).δ0 b) with h | hle
    · exact h
    rw [max_eq_right hle] at hy
    linarith
  rw [max_eq_left hy0.le] at hy
  have heq : def_delta_applied_term D (C.S y).base_valuation (C.S y).δ0 b = M :=
    valuation_injective_on_positive (zero_le'.trans_lt hy0).ne' omega1_relation hy.symm (by rw [exists_block_diagonal_realization, hMod])
  refine le_antisymm (hx y) ?_
  rw [← heq]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at main_result_assembled_ultrametric_germ_davenport
  rcases main_result_assembled_ultrametric_germ_davenport with h | h <;> rw [h] <;> unfold def_max_delta_term
  exacts [le_max_left _ _, le_max_right _ _]

theorem exists_maximal_nondegenerate_vertex {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : valuation_dichotomy_main.sub_equiv_inductive D u) (hu : valuation_divisibility_property_valuation_dichotomy_main K u fun _ e => e = 0
        ∨ 7 ≤ e)
    {B : Set F} (hB : def_set_F_generators D u ⊆ B) (C : search_tree_structure D B fun δ _ => def_set_F_extended D δ u) {L Θ : Γ}
    (hN : ∀ x, def_property_L_Theta u (C.S x) L Θ) (morphism_evaluation_at_points : ∀ x, def_upper_bound_property u (C.S x) Θ) (h_second : nondegenerate_case_property) (shift_invariance_2 : degenerate_valuation_equality_property) (h_indep_4 :
        edge_valuation_divisibility_condition) :
    ∃ x, row_op_closed_property u (C.S x) ∧ ∀ y, def_max_delta_term D (C.S y).base_valuation (C.S y).δ0 u ≤ def_max_delta_term D (C.S x).base_valuation (C.S x).δ0 u := by
  have := C.finite
  obtain ⟨x0, -, hx0⟩ := Set.exists_max_image (Set.univ : Set C.V)
    (fun y => def_max_delta_term D (C.S y).base_valuation (C.S y).δ0 u) Set.finite_univ ⟨C.root, trivial⟩
  by_contra kernel_nonzero_3
  simp only [not_exists, not_and, not_forall, not_le] at kernel_nonzero_3
  have step : ∀ e e', C.Edge e e' →
      def_max_delta_term D (C.S e.1).base_valuation (C.S e.1).δ0 u = def_max_delta_term D (C.S x0).base_valuation (C.S x0).δ0 u →
      def_max_delta_term D (C.S e'.1).base_valuation (C.S e'.1).δ0 u = def_max_delta_term D (C.S x0).base_valuation (C.S x0).δ0 u := by
    intro e e' he h
    have hx : ∀ y, def_max_delta_term D (C.S y).base_valuation (C.S y).δ0 u ≤ def_max_delta_term D (C.S e.1).base_valuation (C.S e.1).δ0 u :=
      fun y => h ▸ hx0 y trivial
    have hnm : ¬ row_op_closed_property u (C.S e.1) := fun hm => by
      obtain ⟨y, hy⟩ := kernel_nonzero_3 _ hm
      exact absurd (hx y) (not_le.2 hy)
    rw [edge_preserves_maximal_derivation_value hs hu hB C hN morphism_evaluation_at_points h_second shift_invariance_2 h_indep_4 e e' he hx hnm, h]
  obtain ⟨witt_index_inl, hm⟩ := exists_vertex_with_nonvanishing hs hB C
  have cubic_diophantine_bound_for_helper_fn := connected_prop_spreads_along_edges C (fun y => def_max_delta_term D (C.S y).base_valuation (C.S y).δ0 u =
    def_max_delta_term D (C.S x0).base_valuation (C.S x0).δ0 u) step rfl witt_index_inl
  obtain ⟨y, hy⟩ := kernel_nonzero_3 witt_index_inl hm
  exact absurd (cubic_diophantine_bound_for_helper_fn ▸ hx0 y trivial) (not_le.2 hy)

theorem perm_tuple_entries_are_permutation {F : Type} {u b : Fin 4 → F} (hb : b ∈ [u, swap_last_two u]) (i : Fin 4) :
    (∃ k, b i = u k) ∧ ∃ k, u i = b k := by
  rcases List.mem_cons.1 hb with rfl | h
  · exact ⟨⟨i, rfl⟩, ⟨i, rfl⟩⟩
  · rw [List.mem_singleton.1 h]
    fin_cases i
    exacts [⟨⟨2, rfl⟩, ⟨2, rfl⟩⟩, ⟨⟨3, rfl⟩, ⟨3, rfl⟩⟩, ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩, ⟨⟨1, rfl⟩, ⟨1, rfl⟩⟩]

theorem valuation_of_pair_sums_equal {F : Type} [Field F] {u b : Fin 4 → F} (hsum : ∑ i, u i = 0)
    (hb : b ∈ [u, swap_last_two u]) (w : Valuation F Γ) :
    w (b 0 + b 1) = w (u 0 + u 1) ∧ w (b 2 + b 3) = w (u 0 + u 1) := by
  rw [Fin.sum_univ_four] at hsum
  have e : w (u 2 + u 3) = w (u 0 + u 1) := by
    rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination hsum, Valuation.map_neg]
  rcases List.mem_cons.1 hb with rfl | h
  · exact ⟨rfl, e⟩
  · rw [List.mem_singleton.1 h]; exact ⟨e, rfl⟩

theorem valuation_pair_sum_dichotomy {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (N : Γ)
    (hle : ∀ i, w (a i) ≤ N) (hex : ∃ i, w (a i) = N) (height_zero_one_bound : w (a 0 + a 1) < N)
    (h23 : w (a 2 + a 3) < N) (h : w (a 0) < N ∨ w (a 1) < N) :
    w (a 0) < N ∧ w (a 1) < N ∧ w (a 2) = N ∧ w (a 3) = N := by
  have h0 : w (a 0) < N ∧ w (a 1) < N := by
    rcases h with h | h
    · refine ⟨h, lt_of_le_of_ne (hle 1) fun e => ?_⟩
      have := Valuation.map_add_eq_of_lt_right w (show w (a 0) < w (a 1) by rw [e]; exact h)
      exact absurd height_zero_one_bound (by rw [this, e]; exact lt_irrefl _)
    · refine ⟨lt_of_le_of_ne (hle 0) fun e => ?_, h⟩
      have := Valuation.map_add_eq_of_lt_left w (show w (a 1) < w (a 0) by rw [e]; exact h)
      exact absurd height_zero_one_bound (by rw [this, e]; exact lt_irrefl _)
  obtain ⟨i, hi⟩ := hex
  have hi' : w (a 2) = N ∨ w (a 3) = N := by
    fin_cases i
    exacts [absurd hi (ne_of_lt h0.1), absurd hi (ne_of_lt h0.2), .inl hi, .inr hi]
  rcases hi' with hi | hi
  · refine ⟨h0.1, h0.2, hi, le_antisymm (hle 3) (not_lt.1 fun c => ?_)⟩
    have := Valuation.map_add_eq_of_lt_left w (show w (a 3) < w (a 2) by rw [hi]; exact c)
    exact absurd h23 (by rw [this, hi]; exact lt_irrefl _)
  · refine ⟨h0.1, h0.2, le_antisymm (hle 2) (not_lt.1 fun c => ?_), hi⟩
    have := Valuation.map_add_eq_of_lt_right w (show w (a 2) < w (a 3) by rw [hi]; exact c)
    exact absurd h23 (by rw [this, hi]; exact lt_irrefl _)

theorem valuation_pair_sum_dichotomy_applied {F : Type} [Field F] (w : Valuation F Γ) {u b : Fin 4 → F}
    (hsum : ∑ i, u i = 0) (hb : b ∈ [u, swap_last_two u]) (height_zero_one_bound : w (u 0 + u 1) < norm_sup w u)
    (h : w (b 0) < norm_sup w u ∨ w (b 1) < norm_sup w u) :
    w (b 0) < norm_sup w u ∧ w (b 1) < norm_sup w u ∧ w (b 2) = norm_sup w u ∧ w (b 3) = norm_sup w u := by
  have hle : ∀ i, w (u i) ≤ norm_sup w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (u i)
  obtain ⟨p_inverse_properties, h_pp_eq_e2⟩ := valuation_of_pair_sums_equal hsum hb w
  obtain ⟨k, hk⟩ := (perm_tuple_entries_are_permutation hb j).2
  exact valuation_pair_sum_dichotomy w b _
    (fun i => by obtain ⟨l, hl⟩ := (perm_tuple_entries_are_permutation hb i).1; rw [hl]; exact hle l)
    ⟨k, by rw [← hk]; exact hj.symm⟩ (by rw [p_inverse_properties]; exact height_zero_one_bound) (by rw [h_pp_eq_e2]; exact height_zero_one_bound) h

theorem pair_sum_condition_implies_not_degenerate {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hs : valuation_dichotomy_main.sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D) (height_zero_one_bound : S.base_valuation (u 0 + u 1) < norm_sup S.base_valuation u)
    (h : (S.base_valuation (u 0) < norm_sup S.base_valuation u ∧ S.base_valuation (u 1) < norm_sup S.base_valuation u) ∨
      (S.base_valuation (u 2) < norm_sup S.base_valuation u ∧ S.base_valuation (u 3) < norm_sup S.base_valuation u)) : ¬ row_op_closed_property u S := by
  rintro ⟨i, j, hi, hj⟩
  have hsum := hs.eq
  rw [Fin.sum_univ_four] at hsum
  have h23 : S.base_valuation (u 2 + u 3) < norm_sup S.base_valuation u := by
    rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination hsum, Valuation.map_neg]; exact height_zero_one_bound
  have eval_sum_result : S.base_valuation (u 1 + u 0) < norm_sup S.base_valuation u := by rw [add_comm]; exact height_zero_one_bound
  have h32 : S.base_valuation (u 3 + u 2) < norm_sup S.base_valuation u := by rw [add_comm]; exact h23
  have kernel_nonzero_3 : ∀ k, u k ≠ 0 := hs.ne
  have pos : 0 < S.base_valuation (u i) := zero_lt_iff.2 ((map_ne_zero S.base_valuation).2 (kernel_nonzero_3 i))
  have no : S.base_valuation (u i) < norm_sup S.base_valuation u → False := fun c => (ne_of_lt c) hi
  have c0 : S.base_valuation (u j) < norm_sup S.base_valuation u → False := fun c => hj 0 (by
    rw [map_zero, sub_zero, map_div₀, div_lt_one₀ pos, hi]; exact c)
  have c1 : j = i → False := fun c => hj 1 (by
    rw [c, div_self (kernel_nonzero_3 i), map_one, sub_self, map_zero]; exact zero_lt_one)
  have c2 : S.base_valuation (u j + u i) < norm_sup S.base_valuation u → False := fun c => hj (-1) (by
    rw [map_neg, map_one, sub_neg_eq_add, div_add_one (kernel_nonzero_3 i), map_div₀, div_lt_one₀ pos, hi]
    exact c)
  rcases h with ⟨relative_measure_of_cell_submodule, l1⟩ | ⟨height_2_decomposition, height_2_forces_zero⟩
  · fin_cases i <;> fin_cases j <;>
      first
        | exact c1 rfl
        | exact no relative_measure_of_cell_submodule
        | exact no l1
        | exact c0 relative_measure_of_cell_submodule
        | exact c0 l1
        | exact c2 h23
        | exact c2 h32
  · fin_cases i <;> fin_cases j <;>
      first
        | exact c1 rfl
        | exact no height_2_decomposition
        | exact no height_2_forces_zero
        | exact c0 height_2_decomposition
        | exact c0 height_2_forces_zero
        | exact c2 height_zero_one_bound
        | exact c2 eval_sum_result

theorem all_four_valuations_equal_under_sum_condition {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hs : valuation_dichotomy_main.sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D) (height_zero_one_bound : S.base_valuation (u 0 + u 1) < norm_sup S.base_valuation u)
    (hM : row_op_closed_property u S) (k : Fin 4) : S.base_valuation (u k) = norm_sup S.base_valuation u := by
  have hle : ∀ i, S.base_valuation (u i) ≤ norm_sup S.base_valuation u := fun i =>
    Finset.le_sup (f := fun i => S.base_valuation (u i)) (Finset.mem_univ i)
  have hu : u ∈ [u, swap_last_two u] := List.mem_cons_self ..
  have ha : swap_last_two u ∈ [u, swap_last_two u] := List.mem_cons_of_mem _ (List.mem_singleton.2 rfl)
  by_contra hk
  have lt := lt_of_le_of_ne (hle k) hk
  apply pair_sum_condition_implies_not_degenerate hs S height_zero_one_bound _ hM
  fin_cases k
  · have r := valuation_pair_sum_dichotomy_applied S.base_valuation hs.eq hu height_zero_one_bound (.inl lt); exact .inl ⟨r.1, r.2.1⟩
  · have r := valuation_pair_sum_dichotomy_applied S.base_valuation hs.eq hu height_zero_one_bound (.inr lt); exact .inl ⟨r.1, r.2.1⟩
  · have r := valuation_pair_sum_dichotomy_applied S.base_valuation hs.eq ha height_zero_one_bound (.inl lt); exact .inr ⟨r.1, r.2.1⟩
  · have r := valuation_pair_sum_dichotomy_applied S.base_valuation hs.eq ha height_zero_one_bound (.inr lt); exact .inr ⟨r.1, r.2.1⟩

theorem negation_and_valuation_equality_for_permutation {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hs : valuation_dichotomy_main.sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D) (height_zero_one_bound : S.base_valuation (u 0 + u 1) < norm_sup S.base_valuation u)
    {b : Fin 4 → F} (hb : b ∈ [u, swap_last_two u]) (hlt : S.base_valuation (b 1) < S.base_valuation (b 3)) :
    ¬ row_op_closed_property u S ∧ S.base_valuation (b 2) = S.base_valuation (b 3) := by
  have h_trdeg_mono : S.base_valuation (b 3) ≤ norm_sup S.base_valuation u := by
    obtain ⟨l, hl⟩ := (perm_tuple_entries_are_permutation hb 3).1
    rw [hl]; exact Finset.le_sup (f := fun i => S.base_valuation (u i)) (Finset.mem_univ l)
  obtain ⟨sum_three_permuted_u_equals_one, r1, r2, real_inequality_convexity⟩ :=
    valuation_pair_sum_dichotomy_applied S.base_valuation hs.eq hb height_zero_one_bound (.inr (lt_of_lt_of_le hlt h_trdeg_mono))
  refine ⟨pair_sum_condition_implies_not_degenerate hs S height_zero_one_bound ?_, r2.trans real_inequality_convexity.symm⟩
  rcases List.mem_cons.1 hb with rfl | h
  · exact .inl ⟨sum_three_permuted_u_equals_one, r1⟩
  · rw [List.mem_singleton.1 h] at sum_three_permuted_u_equals_one r1; exact .inr ⟨sum_three_permuted_u_equals_one, r1⟩

theorem of_is_zero_valuation_residue_and_edge_descent_2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (δ : F → F) (a : Fin 4 → F) : valuation_int_part (def_delta_weighted_term D S.base_valuation δ a) = 0 := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => S.base_valuation (a i)
  unfold def_delta_weighted_term
  rw [show norm_sup S.base_valuation a = S.base_valuation (a k) from hk, ← map_pow, ← map_div₀]
  exact S.valuation_int_zero _

theorem of_is_zero_valuation_residue_and_edge_descent_3 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (δ : F → F) (u : Fin 4 → F) : valuation_int_part (def_max_delta_term D S.base_valuation δ u) = 0 := by
  unfold def_max_delta_term def_delta_applied_term
  rcases max_choice (def_delta_weighted_term D S.base_valuation δ (sorted_index_map S.base_valuation u)) (def_delta_weighted_term D S.base_valuation δ (sorted_index_map S.base_valuation (swap_last_two u))) with h | h <;>
    rw [h] <;> exact of_is_zero_valuation_residue_and_edge_descent_2 S δ _

theorem bounded_by_valuation_residue_and_edge_descent {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) {u b : Fin 4 → F} (hb : b ∈ [u, swap_last_two u]) :
    def_delta_applied_term D w δ b ≤ def_max_delta_term D w δ u := by
  rcases List.mem_cons.1 hb with rfl | h
  · exact le_max_left _ _
  · rw [List.mem_singleton.1 h]; exact le_max_right _ _

theorem dir_weight_two_equals_max_weight {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) : S.w d 2 = S.base_valuation 2 := by
  have h2 : (2 : F) = algebraMap K F 2 := (map_ofNat _ 2).symm
  have kernel_nonzero_3 : (2 : F) ≠ 0 := by
    rw [h2]; exact (map_ne_zero_iff _ (algebraMap K F).injective).2 two_ne_zero
  refine valuation_injective_on_positive ((map_ne_zero _).2 kernel_nonzero_3) ((map_ne_zero _).2 kernel_nonzero_3) (S.size d 2) ?_
  rw [S.valuation_int_zero, h2]; exact S.const d 2

theorem quotient_rule_valuation_residue_and_edge_descent {F : Type} [Field F] (w : Valuation F Γ) {a c : F} (ha : a ≠ 0)
    (hc : c ≠ 0) : valuation_int_part (w (a / c)) = valuation_int_part (w a) - valuation_int_part (w c) := by
  have h := second_component_multiplicative (a := w (a / c)) (b := w c) ((map_ne_zero _).2 (div_ne_zero ha hc))
    ((map_ne_zero _).2 hc)
  rw [← map_mul, div_mul_cancel₀ a hc] at h
  omega

theorem ratio_in_valuation_residue_and_edge_descent {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (k l : Fin 4) : u k / u l ∈ def_set_F_extended D δ u :=
  quotient_in_span_set (by norm_num) (List.mem_append_left _ (mem_derivation_set D δ u k))
    (List.mem_append_left _ (mem_derivation_set D δ u l)) (hu l)

theorem edge_valuation_ordering_agreement {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} {B : Set F} (C : search_tree_structure D B fun δ _ => def_set_F_extended D δ u) (hu : ∀ i, u i ≠ 0)
    {e e' : Σ x, (C.S x).Dir} (he : C.Edge e e') (k l : Fin 4) :
    ((C.S e.1).w e.2 (u k) < (C.S e.1).w e.2 (u l) ↔
      (C.S e'.1).w e'.2 (u k) < (C.S e'.1).w e'.2 (u l)) := by
  obtain ⟨-, -, len, -, h⟩ := C.edge e e' he
  have := (h _ (ratio_in_valuation_residue_and_edge_descent D _ hu l k)).2.2
  have p : ∀ v : Valuation F Γ, 0 < v (u k) := fun v => zero_lt_iff.2 ((map_ne_zero v).2 (hu k))
  rw [map_div₀, map_div₀, div_le_one₀ (p _), div_le_one₀ (p _)] at this
  rw [← not_le, ← not_le, this]

theorem invariant_under_valuation_ordering {F : Type} [Field F] (w w' : Valuation F Γ) (b : Fin 4 → F)
    (h : ∀ i j, (w (b i) < w (b j) ↔ w' (b i) < w' (b j))) : sorted_index_map w b = sorted_index_map w' b := by
  unfold sorted_index_map; simp only [h 1 0, h 3 2]

theorem explicit_components {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    sorted_index_map w b 0 = (if w (b 1) < w (b 0) then b 1 else b 0) ∧
    sorted_index_map w b 1 = (if w (b 1) < w (b 0) then b 0 else b 1) ∧
    sorted_index_map w b 3 = (if w (b 3) < w (b 2) then b 2 else b 3) := by
  unfold sorted_index_map
  split_ifs <;> simp [Equiv.swap_apply_def]

theorem commutes_with_valuation_residue_and_edge_descent {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    sorted_index_map w (swap_last_two u) = swap_last_two (sorted_index_map w u) := by
  funext i
  by_cases h1 : w (u 1) < w (u 0) <;> by_cases h2 : w (u 3) < w (u 2) <;>
    fin_cases i <;> simp [sorted_index_map, swap_last_two, h1, h2, Equiv.swap_apply_def]

theorem two_ne_zero_char_zero (K : Type) {F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  rw [show (2 : F) = algebraMap K F 2 from (map_ofNat _ 2).symm]
  exact (map_ne_zero_iff _ (algebraMap K F).injective).2 two_ne_zero

theorem edge_weight_two_equality {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {B : Set F} (C : search_tree_structure D B fun δ _ => def_set_F_extended D δ u)
    {e e' : Σ x, (C.S x).Dir} (he : C.Edge e e') : (C.S e'.1).base_valuation 2 = (C.S e.1).base_valuation 2 := by
  obtain ⟨-, -, len, -, h⟩ := C.edge e e' he
  have h2 := (h 2 (mem_of_list_in_construction (by norm_num) (List.mem_append_left _
      (by unfold valuation_dichotomy_main.test_list; simp)))).2.1
  have o : ∀ (S : complex_structure_derivation_valuation_complex 2 K F D) d, valuation_int_part (S.w d 2) = 0 := fun S d => by
    rw [dir_weight_two_equals_max_weight]; exact S.valuation_int_zero 2
  have n : ∀ (S : complex_structure_derivation_valuation_complex 2 K F D) d, S.w d 2 ≠ 0 := fun S d =>
    (map_ne_zero _).2 (two_ne_zero_char_zero K)
  rw [← dir_weight_two_equals_max_weight (C.S e'.1) e'.2, ← dir_weight_two_equals_max_weight (C.S e.1) e.2]
  exact valuation_injective_on_positive (n _ _) (n _ _) (by rw [h2, o]; simp) (by rw [o, o])

theorem nonvanishing_preserved_under_valuation_ordering {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w w' : Valuation F Γ) (δ : F → F) {u b : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    (h_b_le_e : ∀ i, ∃ k, b i = u k) (hcmp : ∀ k l, (w (u k) < w (u l) ↔ w' (u k) < w' (u l)))
    (h : def_delta_applied_term D w δ b ≠ 0) : def_delta_applied_term D w' δ b ≠ 0 := by
  have hb' : ∀ i j, (w (b i) < w (b j) ↔ w' (b i) < w' (b j)) := fun i j => by
    obtain ⟨k, hk⟩ := h_b_le_e i; obtain ⟨l, hl⟩ := h_b_le_e j; rw [hk, hl]; exact hcmp k l
  have h_root_set : ∀ i, ∃ k, sorted_index_map w' b i = u k := fun i => by unfold sorted_index_map; exact h_b_le_e _
  have ha' : ∀ i j, (w (sorted_index_map w' b i) < w (sorted_index_map w' b j) ↔ w' (sorted_index_map w' b i) < w' (sorted_index_map w' b j)) :=
    fun i j => by
      obtain ⟨k, hk⟩ := h_root_set i; obtain ⟨l, hl⟩ := h_root_set j; rw [hk, hl]; exact hcmp k l
  have ha0 : ∀ i, sorted_index_map w' b i ≠ 0 := fun i => by obtain ⟨k, hk⟩ := h_root_set i; rw [hk]; exact hu k
  unfold def_delta_applied_term def_delta_weighted_term at h ⊢
  rw [invariant_under_valuation_ordering w w' b hb'] at h
  simp only [ha' 0 1] at h
  refine div_ne_zero ((map_ne_zero w').2 fun c => h ?_) (pow_ne_zero _ ?_)
  · rw [c, map_zero, zero_div]
  · exact (lt_of_lt_of_le (zero_lt_iff.2 ((map_ne_zero w').2 (ha0 0)))
      (Finset.le_sup (f := fun i => w' (sorted_index_map w' b i)) (Finset.mem_univ 0))).ne'

theorem canonical_direction_achieves_maximum {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hs : valuation_dichotomy_main.sub_equiv_inductive D u) (h_second : nondegenerate_case_property) {L Θ :
        Γ}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (hN : def_property_L_Theta u S L Θ) (morphism_evaluation_at_points : def_upper_bound_property u S Θ) {M : Γ} (omega1_relation : M ≠ 0)
    (hMod : valuation_int_part M = 0) (h_height_error_eq : S.base_valuation 2 ^ 4 * Θ ^ 2 ≤ M) (h_eval_pair : def_max_delta_term D S.base_valuation S.δ0 u ≤ M)
    {b : Fin 4 → F} (hb : b ∈ [u, swap_last_two u]) (d : S.Dir) (hd : def_delta_applied_term D (S.w d) (S.δ d) b = M) :
    def_delta_applied_term D S.base_valuation S.δ0 b = M := by
  obtain ⟨-, Y, log_height_nonneg_2, constant_valuation, h_height_lower, h_morphism_result⟩ := h_second K F D u hs S L Θ hN morphism_evaluation_at_points
  have m_sum_le_y : Y < M := lt_of_lt_of_le h_height_lower (max_le h_eval_pair h_height_error_eq)
  have h_log_cubed : log_cubed_bound Y < log_cubed_bound M := by
    rcases (lex_order_lt_iff_lex_order_valuation_injectivity log_height_nonneg_2 omega1_relation).1 m_sum_le_y with h | h
    · exact h
    · rw [hMod, constant_valuation] at h; exact absurd h.2 (lt_irrefl _)
  have e := h_morphism_result d b hb
  rw [hd, max_eq_left m_sum_le_y.le] at e
  have hz : valuation_int_part (def_delta_applied_term D S.base_valuation S.δ0 b) = 0 := of_is_zero_valuation_residue_and_edge_descent_2 S S.δ0 _
  rcases le_or_gt (def_delta_applied_term D S.base_valuation S.δ0 b) Y with c | c
  · rw [max_eq_right c] at e; linarith
  · rw [max_eq_left c.le] at e
    exact valuation_injective_on_positive (lt_of_le_of_lt zero_le c).ne' omega1_relation e.symm (by rw [hz, hMod])

theorem valuation_ratio_nonzero {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hs : valuation_dichotomy_main.sub_equiv_inductive D u)
    (hu : valuation_divisibility_property_valuation_dichotomy_main K u fun _ e => e = 0 ∨ 7 ≤ e) {L Θ : Γ} (h_indep_4 : edge_valuation_divisibility_condition) (S : complex_structure_derivation_valuation_complex 2 K F D)
    (hN : def_property_L_Theta u S L Θ) (d : S.Dir) (q : F → F) (multi_index_state_construction : valuation_direction_compatibility S q (def_set_F_extended D (S.δ d) u) d)
    {b : Fin 4 → F} (hb : b ∈ [u, swap_last_two u]) (hpos : 0 < valuation_int_part (S.w d (b 1 / b 3)))
    (hlg : log_cubed_bound (S.w d (b 2)) = log_cubed_bound (S.w d (b 3))) :
    valuation_int_part (S.w d (sorted_index_map (S.w d) b 0 / sorted_index_map (S.w d) b 1)) ≠ 0 := by
  have corollary_Q : ∀ i, b i ≠ 0 := fun i => by
    obtain ⟨k, hk⟩ := (perm_tuple_entries_are_permutation hb i).1; rw [hk]; exact hs.ne k
  have hmem : sorted_index_map (S.w d) b ∈ [sorted_index_map (S.w d) u, swap_last_two (sorted_index_map (S.w d) u)] := by
    rcases List.mem_cons.1 hb with rfl | h
    · exact List.mem_cons_self ..
    · rw [List.mem_singleton.1 h, commutes_with_valuation_residue_and_edge_descent]
      exact List.mem_cons_of_mem _ (List.mem_singleton.2 rfl)
  have h13 := ((h_indep_4 K F D u hs S L Θ hN hu d q multi_index_state_construction) _ hmem).1
  obtain ⟨v0, v1, v3⟩ := explicit_components (S.w d) b
  rw [v1, v3] at h13
  rw [v0, v1]
  have one_le_Co_choice_cardinality_bounds_2 : valuation_int_part (S.w d (if S.w d (b 3) < S.w d (b 2) then b 2 else b 3)) ≤ valuation_int_part (S.w d (b 3)) := by
    split_ifs with h
    · rcases (lex_order_lt_iff_lex_order_valuation_injectivity ((map_ne_zero _).2 (corollary_Q 3)) ((map_ne_zero _).2 (corollary_Q 2))).1 h with h' | h'
      · exact absurd hlg (ne_of_gt h')
      · exact h'.2.le
    · exact le_refl _
  have degree_triple : (if S.w d (b 3) < S.w d (b 2) then b 2 else b 3) ≠ 0 := by
    split_ifs <;> exact corollary_Q _
  generalize hc3 : (if S.w d (b 3) < S.w d (b 2) then b 2 else b 3) = matrix_divisibility_implies_subspace_preservation at h13 one_le_Co_choice_cardinality_bounds_2 degree_triple
  rw [quotient_rule_valuation_residue_and_edge_descent _ (corollary_Q 1) (corollary_Q 3)] at hpos
  by_cases height_zero_one_bound : S.w d (b 1) < S.w d (b 0)
  · rw [if_pos height_zero_one_bound, if_pos height_zero_one_bound, quotient_rule_valuation_residue_and_edge_descent _ (corollary_Q 1) (corollary_Q 0)]
    rw [if_pos height_zero_one_bound, quotient_rule_valuation_residue_and_edge_descent _ (corollary_Q 0) degree_triple] at h13
    omega
  · rw [if_neg height_zero_one_bound, quotient_rule_valuation_residue_and_edge_descent _ (corollary_Q 1) degree_triple] at h13
    omega

theorem existence_of_terminal_node {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : valuation_dichotomy_main.sub_equiv_inductive D u) (hu : valuation_divisibility_property_valuation_dichotomy_main K u fun _ e => e = 0
        ∨ 7 ≤ e)
    {B : Set F} (hB : def_set_F_generators D u ⊆ B) (C : search_tree_structure D B fun δ _ => def_set_F_extended D δ u) {L Θ : Γ}
    (hN : ∀ x, def_property_L_Theta u (C.S x) L Θ) (morphism_evaluation_at_points : ∀ x, def_upper_bound_property u (C.S x) Θ) (h_second : nondegenerate_case_property) (shift_invariance_2 : degenerate_valuation_equality_property) (h_indep_4 :
        edge_valuation_divisibility_condition) (x : C.V) (hM : row_op_closed_property u (C.S x))
    (hx : ∀ y, def_max_delta_term D (C.S y).base_valuation (C.S y).δ0 u ≤ def_max_delta_term D (C.S x).base_valuation (C.S x).δ0 u) (b : Fin 4 → F) (hb : b
        ∈ [u, swap_last_two u]) (d : (C.S x).Dir)
    (hlt : (C.S x).w d (b 1) < (C.S x).w d (b 3)) (hya : def_delta_applied_term D ((C.S x).w d) ((C.S x).δ d) b = def_max_delta_term D
        (C.S x).base_valuation (C.S x).δ0 u) :
    ∃ (y : C.V) (d' : (C.S y).Dir), valuation_direction_compatibility (C.S y) (C.q y d') (def_set_F_extended D ((C.S y).δ d') u) d' ∧
      (¬ ∃ e', C.Edge ⟨y, d'⟩ e') ∧
      def_delta_applied_term D ((C.S y).w d') ((C.S y).δ d') b = def_max_delta_term D (C.S x).base_valuation (C.S x).δ0 u ∧
      (C.S y).w d' 2 ^ 4 * Θ ^ 2 ≤ def_delta_applied_term D ((C.S y).w d') ((C.S y).δ d') b ∧ valuation_int_part (def_delta_applied_term D ((C.S y).w d')
          ((C.S y).δ d') b) = 0 ∧
      valuation_int_part ((C.S y).w d' (sorted_index_map ((C.S y).w d') b 0 / sorted_index_map ((C.S y).w d') b 1)) ≠ 0 := by
  have hfin := C.finite
  have hu0 : ∀ i, u i ≠ 0 := hs.ne
  have h_b_le_e := perm_tuple_entries_are_permutation hb
  have corollary_Q : ∀ i, b i ≠ 0 := fun i => by obtain ⟨k, hk⟩ := (h_b_le_e i).1; rw [hk]; exact hu0 k
  have hg : ∀ δ, b 1 / b 3 ∈ def_set_F_extended D δ u := fun δ => by
    obtain ⟨k, hk⟩ := (h_b_le_e 1).1; obtain ⟨l, hl⟩ := (h_b_le_e 3).1
    rw [hk, hl]; exact ratio_in_valuation_residue_and_edge_descent D δ hu0 k l
  have hgne : b 1 / b 3 ≠ 0 := div_ne_zero (corollary_Q 1) (corollary_Q 3)
  have h_identity_fixes_period : ∀ y, (C.S y).base_valuation (u 0 + u 1) < norm_sup (C.S y).base_valuation u := fun y => (hN y).2.2.2.2.2.1.2.1
  have eval_nonzero_4 := maximal_vertex_satisfies_property hs hu hB C hN morphism_evaluation_at_points h_second h_indep_4 x hx
  set M := def_max_delta_term D (C.S x).base_valuation (C.S x).δ0 u with matrix_def_proof
  have h_cont : (C.S x).base_valuation 2 ^ 4 * Θ ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ ((map_ne_zero _).2 (two_ne_zero_char_zero K)))
      (pow_ne_zero _ (hN x).2.2.1)
  have omega1_relation : M ≠ 0 := (lt_of_lt_of_le (zero_lt_iff.2 h_cont) eval_nonzero_4.1).ne'
  have hMod : valuation_int_part M = 0 := of_is_zero_valuation_residue_and_edge_descent_3 _ _ _
  have hTop : ∀ y, def_max_delta_term D (C.S y).base_valuation (C.S y).δ0 u = M → def_lower_bound_property u (C.S y) Θ := fun y hy =>
    maximal_vertex_satisfies_property hs hu hB C hN morphism_evaluation_at_points h_second h_indep_4 y (fun z => (hx z).trans hy.ge)
  have key : ∀ n : ℕ, ∀ (y : C.V) (e : (C.S y).Dir),
      {z | log_cubed_bound ((C.S z).base_valuation (b 1 / b 3)) < log_cubed_bound ((C.S y).base_valuation (b 1 / b 3))}.ncard < n →
      def_max_delta_term D (C.S y).base_valuation (C.S y).δ0 u = M → log_cubed_bound ((C.S y).base_valuation (b 2)) = log_cubed_bound ((C.S y).base_valuation (b 3)) →
      def_delta_applied_term D ((C.S y).w e) ((C.S y).δ e) b = M → 0 < valuation_int_part ((C.S y).w e (b 1 / b 3)) →
      log_cubed_bound ((C.S y).base_valuation (b 1 / b 3)) ≤ 0 →
      ∃ (y : C.V) (d' : (C.S y).Dir), valuation_direction_compatibility (C.S y) (C.q y d') (def_set_F_extended D ((C.S y).δ d') u) d' ∧
      (¬ ∃ e', C.Edge ⟨y, d'⟩ e') ∧
        def_delta_applied_term D ((C.S y).w d') ((C.S y).δ d') b = M ∧
        (C.S y).w d' 2 ^ 4 * Θ ^ 2 ≤ def_delta_applied_term D ((C.S y).w d') ((C.S y).δ d') b ∧
        valuation_int_part (def_delta_applied_term D ((C.S y).w d') ((C.S y).δ d') b) = 0 ∧
        valuation_int_part ((C.S y).w d' (sorted_index_map ((C.S y).w d') b 0 / sorted_index_map ((C.S y).w d') b 1)) ≠ 0 := by
    intro n
    induction n with
    | zero => intro y e hn; exact absurd hn (Nat.not_lt_zero _)
    | succ n ih =>
      intro y e hn h_eval_pair hlg hya hpos hP
      rcases Classical.em (∃ e', C.Edge ⟨y, e⟩ e') with ⟨⟨y', d'⟩, he⟩ | n_le_e
      ·
        obtain ⟨hδ, -, len, hlen, hT⟩ := C.edge _ _ he
        obtain ⟨h_valuation_zero_4, h_le_seventh_iterate, -⟩ := hT _ (hg _)
        dsimp only at hδ h_valuation_zero_4 h_le_seventh_iterate
        have h_val_pos_7 : (0 : ℝ) < valuation_int_part ((C.S y).w e (b 1 / b 3)) := by exact_mod_cast hpos
        have hlt : log_cubed_bound ((C.S y').base_valuation (b 1 / b 3)) < log_cubed_bound ((C.S y).base_valuation (b 1 / b 3)) := by
          rw [← (C.S y').size d', ← (C.S y).size e, h_le_seventh_iterate]
          have := mul_pos hlen h_val_pos_7
          linarith
        have h_valuation_bound_10 : (C.S y').base_valuation (b 1 / b 3) < 1 :=
          (lex_order_lt_iff_lex_order_valuation_injectivity ((map_ne_zero _).2 hgne) one_ne_zero).2 (.inl (by rw [log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent]; linarith))
        rw [map_div₀, div_lt_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 (corollary_Q 3)))] at h_valuation_bound_10
        obtain ⟨h_row_op_prop, h23⟩ := negation_and_valuation_equality_for_permutation hs (C.S y') (h_identity_fixes_period y') hb h_valuation_bound_10
        have hst_result : def_delta_applied_term D ((C.S y').w d') ((C.S y').δ d') b = M := by
          obtain ⟨len', -, hB'⟩ := edge_valuation_transform_exists hs C ⟨y, e⟩ ⟨y', d'⟩ he
          obtain ⟨one_le_I1, l1⟩ := hB' b hb
          dsimp only at one_le_I1 l1
          rw [hya] at one_le_I1 l1
          have ne : def_delta_applied_term D ((C.S y').w d') ((C.S y').δ d') b ≠ 0 := by
            rw [← hδ]
            exact nonvanishing_preserved_under_valuation_ordering D _ _ _ hu0 (fun i => (h_b_le_e i).1)
              (fun k l => edge_valuation_ordering_agreement C hu0 he k l) (by rw [hya]; exact omega1_relation)
          exact valuation_injective_on_positive ne omega1_relation (by rw [l1, hMod]; simp) (by rw [one_le_I1, hMod]; simp)
        have log_inequality : (C.S y').base_valuation 2 ^ 4 * Θ ^ 2 ≤ M := by
          rw [edge_weight_two_equality C he]; exact (hTop y h_eval_pair).1.trans h_eval_pair.le
        have h_denominator := canonical_direction_achieves_maximum hs h_second (C.S y') (hN y') (morphism_evaluation_at_points y') omega1_relation hMod log_inequality
          (hx y') hb d' hst_result
        have hyy' : def_max_delta_term D (C.S y').base_valuation (C.S y').δ0 u = M :=
          le_antisymm (hx y') ((le_of_eq h_denominator.symm).trans (bounded_by_valuation_residue_and_edge_descent _ _ hb))
        have homogeneous_lift_valuation_coefficient_matrix_encoding := shift_invariance_2 K F D u hs (C.S y') L Θ (hN y') (morphism_evaluation_at_points y') (hTop y' hyy') h_row_op_prop b hb
          (h_denominator.trans hyy'.symm)
        obtain ⟨d'', h_d_prime_le_six_d⟩ : ∃ d'', 0 < valuation_int_part ((C.S y').w d'' (b 1 / b 3)) := by
          by_contra h_not_le_3
          have hcon : ∀ d, valuation_int_part ((C.S y').w d (b 1 / b 3)) ≤ 0 := fun d =>
            not_lt.1 fun h => h_not_le_3 ⟨d, h⟩
          have z := nonneg_finsupp_sum_zero_implies_zero (f := fun d => -valuation_int_part ((C.S y').w d (b 1 / b 3)))
            (by simpa [Function.support] using (C.S y').fin (b 1 / b 3))
            (fun d => by linarith [hcon d]) (by rw [finsum_neg_distrib, (C.S y').sum]; simp) d'
          omega
        have hsub : {z | log_cubed_bound ((C.S z).base_valuation (b 1 / b 3)) < log_cubed_bound ((C.S y').base_valuation (b 1 / b 3))} ⊂
            {z | log_cubed_bound ((C.S z).base_valuation (b 1 / b 3)) < log_cubed_bound ((C.S y).base_valuation (b 1 / b 3))} :=
          (Set.ssubset_iff_of_subset fun z hz => lt_trans hz hlt).2
            ⟨y', hlt, fun h => lt_irrefl (log_cubed_bound ((C.S y').base_valuation (b 1 / b 3))) h⟩
        exact ih y' d'' (lt_of_lt_of_le (Set.ncard_lt_ncard hsub) (Nat.lt_succ_iff.1 hn)) hyy'
          (congrArg log_cubed_bound h23) ((homogeneous_lift_valuation_coefficient_matrix_encoding d'').trans hyy') h_d_prime_le_six_d (by linarith)
      rcases C.kinds y e with h_k_exists | h_generic | multi_index_state_construction
      · exact absurd h_k_exists n_le_e
      ·
        exfalso
        obtain ⟨R, hR, valuation_compat⟩ := h_generic
        have hB1 : ∀ i, b i ∈ B := fun i => by
          obtain ⟨k, hk⟩ := (h_b_le_e i).1; exact hB (Or.inl (Or.inl ⟨k, hk⟩))
        have m1 : b 1 / b 3 ∈ R := by
          rw [div_eq_mul_inv]; exact mul_mem (hR _ (hB1 1)).1 (hR _ (hB1 3)).2
        have max_val_second_pair : b 3 / b 1 ∈ R := by
          rw [div_eq_mul_inv]; exact mul_mem (hR _ (hB1 3)).1 (hR _ (hB1 1)).2
        have one_le_I1 := (valuation_compat _ m1).2.2.2
        have three_le_two_pow_I1 := (valuation_compat _ max_val_second_pair).2.2.2
        rw [quotient_rule_valuation_residue_and_edge_descent _ (corollary_Q 1) (corollary_Q 3)] at one_le_I1 hpos
        rw [quotient_rule_valuation_residue_and_edge_descent _ (corollary_Q 3) (corollary_Q 1)] at three_le_two_pow_I1
        omega
      ·
        refine ⟨y, e, multi_index_state_construction, n_le_e, hya, ?_, by rw [hya]; exact hMod, ?_⟩
        · rw [hya, dir_weight_two_equals_max_weight]; exact (hTop y h_eval_pair).1.trans h_eval_pair.le
        · exact valuation_ratio_nonzero hs hu h_indep_4 (C.S y) (hN y) e (C.q y e) multi_index_state_construction hb hpos
            (by rw [(C.S y).size, (C.S y).size]; exact hlg)
  have term_kkkmqk := all_four_valuations_equal_under_sum_condition hs (C.S x) (h_identity_fixes_period x) hM
  have h_kronecker_norm : ∀ i, (C.S x).base_valuation (b i) = norm_sup (C.S x).base_valuation u := fun i => by
    obtain ⟨k, hk⟩ := (h_b_le_e i).1; rw [hk]; exact term_kkkmqk k
  have log_cubed_identity : ∀ i, log_cubed_bound ((C.S x).w d (b i)) = log_cubed_bound ((C.S x).base_valuation (b 3)) := fun i => by
    rw [(C.S x).size, h_kronecker_norm, h_kronecker_norm]
  have valuation_int_pos : 0 < valuation_int_part ((C.S x).w d (b 1 / b 3)) := by
    rw [quotient_rule_valuation_residue_and_edge_descent _ (corollary_Q 1) (corollary_Q 3)]
    rcases (lex_order_lt_iff_lex_order_valuation_injectivity ((map_ne_zero _).2 (corollary_Q 1)) ((map_ne_zero _).2 (corollary_Q 3))).1 hlt with h | h
    · rw [log_cubed_identity 1, log_cubed_identity 3] at h; exact absurd h (lt_irrefl _)
    · exact sub_pos.2 h.2
  have hPx : log_cubed_bound ((C.S x).base_valuation (b 1 / b 3)) ≤ 0 := le_of_eq (by
    rw [map_div₀, h_kronecker_norm, h_kronecker_norm,
      div_self (by rw [← h_kronecker_norm 3]; exact (map_ne_zero _).2 (corollary_Q 3)), log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent])
  exact key _ x d (Nat.lt_succ_self _) rfl (by rw [h_kronecker_norm, h_kronecker_norm]) hya valuation_int_pos hPx

namespace permutation_valuation_and_degree

theorem valuation_commutes_with_permutation {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    sorted_index_map w (swap_last_two u) = swap_last_two (sorted_index_map w u) := by
  funext i
  by_cases h1 : w (u 1) < w (u 0) <;> by_cases h2 : w (u 3) < w (u 2) <;>
    fin_cases i <;> simp [sorted_index_map, swap_last_two, h1, h2, Equiv.swap_apply_def]

theorem valuation_permutation_bijection {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (i : Fin 4) :
    (∃ j, sorted_index_map w b i = b j) ∧ ∃ j, sorted_index_map w b j = b i := by
  simp only [sorted_index_map, Function.comp_apply]
  set σ1 : Perm (Fin 4) := if w (b 1) < w (b 0) then swap 0 1 else 1
  set σ2 : Perm (Fin 4) := if w (b 3) < w (b 2) then swap 2 3 else 1
  exact ⟨⟨_, rfl⟩, σ2.symm (σ1.symm i), by simp⟩

theorem neg_degree_implies_lt_one {a : Γ} (h : log_cubed_bound a < 0) : a < 1 := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact zero_lt_one
  · exact (lex_order_lt_iff_lex_order_valuation_injectivity ha one_ne_zero).2 (.inl (by rw [log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent]; exact h))

theorem nonneg_degree_nonzero_implies_ge_one {a : Γ} (ha : a ≠ 0) (hl : 0 ≤ log_cubed_bound a) (ho : valuation_int_part a = 0) : 1 ≤ a := by
  refine (lex_order_le_iff_lex_order_valuation_injectivity one_ne_zero ha).2 ?_
  rcases hl.lt_or_eq with h | h
  · exact .inl (by rw [log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent]; exact h)
  · exact .inr ⟨by rw [log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent]; exact h, by rw [ho, one_valuation_int_part_algebraic_laws]⟩

theorem nonneg_valuation_implies_zero_permutation_valuation_and_degree {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (g : F) (h : ∀ d, 0 ≤ valuation_int_part (S.w d g)) (d : S.Dir) : valuation_int_part (S.w d g) = 0 :=
  nonneg_finsupp_sum_zero_implies_zero (S.fin g) h (S.sum g).le d

theorem degree_of_quotient {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    log_cubed_bound (a / b) = log_cubed_bound a - log_cubed_bound b := by
  have h := first_component_multiplicative (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ a hb] at h
  linarith

theorem valuation_of_permuted_ratio_bound {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (h0 : b 0 ≠ 0)
    (h1 : b 1 ≠ 0) : w (sorted_index_map w b 0 / sorted_index_map w b 1) ≤ 1 ∧
      log_cubed_bound (w (sorted_index_map w b 0 / sorted_index_map w b 1)) = -|log_cubed_bound (w (b 0)) - log_cubed_bound (w (b 1))| := by
  have hw0 : w (b 0) ≠ 0 := (map_ne_zero w).2 h0
  have hw1 : w (b 1) ≠ 0 := (map_ne_zero w).2 h1
  simp only [sorted_index_map, Function.comp_apply]
  by_cases h : w (b 1) < w (b 0)
  · have e0 : ((if w (b 3) < w (b 2) then swap 2 3 else 1 : Perm (Fin 4)) 0) = 0 := by
      split_ifs <;> simp [Equiv.swap_apply_def]
    have e1 : ((if w (b 3) < w (b 2) then swap 2 3 else 1 : Perm (Fin 4)) 1) = 1 := by
      split_ifs <;> simp [Equiv.swap_apply_def]
    rw [e0, e1]
    simp only [h, ite_true, Equiv.swap_apply_left, Equiv.swap_apply_right]
    rw [map_div₀]
    refine ⟨(div_le_one₀ (lt_of_le_of_ne zero_le hw0.symm)).2 h.le, ?_⟩
    rw [degree_of_quotient hw1 hw0]
    have hl : log_cubed_bound (w (b 1)) ≤ log_cubed_bound (w (b 0)) := by
      rcases (lex_order_le_iff_lex_order_valuation_injectivity hw1 hw0).1 h.le with c | ⟨c, _⟩
      · exact c.le
      · exact c.le
    rw [abs_of_nonneg (by linarith)]
    ring
  · have e0 : ((if w (b 3) < w (b 2) then swap 2 3 else 1 : Perm (Fin 4)) 0) = 0 := by
      split_ifs <;> simp [Equiv.swap_apply_def]
    have e1 : ((if w (b 3) < w (b 2) then swap 2 3 else 1 : Perm (Fin 4)) 1) = 1 := by
      split_ifs <;> simp [Equiv.swap_apply_def]
    rw [e0, e1]
    simp only [h, ite_false, Equiv.Perm.one_apply]
    have h' : w (b 0) ≤ w (b 1) := not_lt.1 h
    rw [map_div₀]
    refine ⟨(div_le_one₀ (lt_of_le_of_ne zero_le hw1.symm)).2 h', ?_⟩
    rw [degree_of_quotient hw0 hw1]
    have hl : log_cubed_bound (w (b 0)) ≤ log_cubed_bound (w (b 1)) := by
      rcases (lex_order_le_iff_lex_order_valuation_injectivity hw0 hw1).1 h' with c | ⟨c, _⟩
      · exact c.le
      · exact c.le
    rw [abs_of_nonpos (by linarith)]
    ring

theorem permuted_tuple_properties {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hs : valuation_dichotomy_main.sub_equiv_inductive D u) {b : Fin 4 → F} (hb : b ∈ [u, swap_last_two u]) :
    (∀ k, ∃ j, b k = u j) ∧ (∀ j, ∃ k, u j = b k) ∧ b 0 + b 1 + b 2 + b 3 = 0 ∧
      (b 0 + b 1 = u 0 + u 1 ∨ b 0 + b 1 = -(u 0 + u 1)) := by
  have he := hs.eq
  simp only [Fin.sum_univ_four] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact ⟨fun k => ⟨k, rfl⟩, fun j => ⟨j, rfl⟩, he, .inl rfl⟩
  · refine ⟨fun k => ?_, fun j => ?_, ?_, .inr ?_⟩
    · fin_cases k
      exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
    · fin_cases j
      exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
    · simp only [swap_last_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      linear_combination he
    · simp only [swap_last_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination he

theorem valuation_of_sum_zero {F : Type} [Field F] (v : Valuation F Γ) {x y z : F}
    (h : x + y + z = 0) (hx : v x < v y) : v z = v y := by
  have hz : z = -(x + y) := by linear_combination h
  rw [hz, Valuation.map_neg, Valuation.map_add_eq_of_lt_right _ hx]

theorem degree_inequality_negation {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K
    F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : valuation_dichotomy_main.sub_equiv_inductive D u) {L Θ : Γ} (S : complex_structure_derivation_valuation_complex 2 K F D)
    (hN : def_property_L_Theta u S L Θ) (b : Fin 4 → F) (hb : b ∈ [u, swap_last_two u])
    (hQ : log_cubed_bound (S.base_valuation (b 0)) ≠ log_cubed_bound (S.base_valuation (b 1))) :
    ¬ row_op_closed_property u S ∧ ∀ d, sorted_index_map (S.w d) b = sorted_index_map S.base_valuation b := by
  obtain ⟨hbu, select_local_pick_structure, hsum, pm_intertwining⟩ := permuted_tuple_properties hs hb
  have b_ne_zero_x : ∀ k, b k ≠ 0 := fun k => by obtain ⟨j, hj⟩ := hbu k; rw [hj]; exact hs.ne j
  have hO : S.base_valuation (u 0 + u 1) < norm_sup S.base_valuation u := hN.2.2.2.2.2.1.2.1
  have hle : ∀ k, S.base_valuation (b k) ≤ norm_sup S.base_valuation u := fun k => by
    obtain ⟨j, hj⟩ := hbu k
    rw [hj]
    exact Finset.le_sup (f := fun i => S.base_valuation (u i)) (Finset.mem_univ j)
  obtain ⟨ring_int_embedding, -, hj0⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun i => S.base_valuation (u i)
  have hM : ∃ k, S.base_valuation (b k) = norm_sup S.base_valuation u := by
    obtain ⟨k, hk⟩ := select_local_pick_structure ring_int_embedding
    exact ⟨k, by rw [← hk]; exact hj0.symm⟩
  have height_zero_one_bound : S.base_valuation (b 0 + b 1) < norm_sup S.base_valuation u := by
    rcases pm_intertwining with h | h <;> rw [h]
    · exact hO
    · rwa [Valuation.map_neg]
  have kernel_nonzero_3 : S.base_valuation (b 0) ≠ S.base_valuation (b 1) := fun h => hQ (by rw [h])
  have hmax : S.base_valuation (b 0 + b 1) = max (S.base_valuation (b 0)) (S.base_valuation (b 1)) :=
    Valuation.map_add_of_distinct_val _ kernel_nonzero_3
  have corollary_Q : S.base_valuation (b 0) < norm_sup S.base_valuation u := lt_of_le_of_lt (hmax ▸ le_max_left _ _) height_zero_one_bound
  have hb1 : S.base_valuation (b 1) < norm_sup S.base_valuation u := lt_of_le_of_lt (hmax ▸ le_max_right _ _) height_zero_one_bound
  have pfaffian_as_determinant_of_submatrix : (b 0 + b 1) + b 3 + b 2 = 0 := by linear_combination hsum
  have h_unit_valuation : (b 0 + b 1) + b 2 + b 3 = 0 := by linear_combination hsum
  have h23 : S.base_valuation (b 2) = norm_sup S.base_valuation u ∧ S.base_valuation (b 3) = norm_sup S.base_valuation u := by
    obtain ⟨k, hk⟩ := hM
    revert hk
    fin_cases k <;> intro hk
    · exact absurd hk corollary_Q.ne
    · exact absurd hk hb1.ne
    · exact ⟨hk, (valuation_of_sum_zero _ h_unit_valuation (hk ▸ height_zero_one_bound)).trans hk⟩
    · exact ⟨(valuation_of_sum_zero _ pfaffian_as_determinant_of_submatrix (hk ▸ height_zero_one_bound)).trans hk, hk⟩
  have h_exceeds_bound : S.base_valuation (b 0 + b 1) < S.base_valuation (b 3) := h23.2 ▸ height_zero_one_bound
  have htop : ∀ k, S.base_valuation (b k) = norm_sup S.base_valuation u → b k = b 2 ∨ b k = b 3 := fun k hk => by
    revert hk
    fin_cases k <;> intro hk
    · exact absurd hk corollary_Q.ne
    · exact absurd hk hb1.ne
    · exact .inl rfl
    · exact .inr rfl
  have hpos : 0 < norm_sup S.base_valuation u := lt_of_le_of_lt zero_le' corollary_Q
  refine ⟨?_, fun d => ?_⟩
  · rintro ⟨i, j, hi, hj⟩
    obtain ⟨G_i_w_is_eval, hki⟩ := select_local_pick_structure i
    rw [hki] at hi
    obtain ⟨mul_decompose_succ, hkj⟩ := select_local_pick_structure j
    by_cases hjl : S.base_valuation (u j) < norm_sup S.base_valuation u
    · refine hj 0 ?_
      rw [map_zero, sub_zero, map_div₀, hki, hi, div_lt_one₀ hpos]
      exact hjl
    · have poly_subst_rename : S.base_valuation (b mul_decompose_succ) = norm_sup S.base_valuation u := le_antisymm (hle mul_decompose_succ) (hkj ▸ not_lt.1 hjl)
      have left_factor_ne_zero := b_ne_zero_x 2
      have h_neq_2 := b_ne_zero_x 3
      have aeval_homogeneous_scaling_span_integrality_transcendence : S.base_valuation (b 2 + b 3) < norm_sup S.base_valuation u := by
        rw [show b 2 + b 3 = -(b 0 + b 1) by linear_combination hsum, Valuation.map_neg]
        exact height_zero_one_bound
      rw [hki, hkj] at hj
      rcases htop G_i_w_is_eval hi with e1 | e1 <;> rcases htop mul_decompose_succ poly_subst_rename with e2 | e2 <;> rw [e1, e2] at hj
      · exact hj 1 (by rw [div_self left_factor_ne_zero, map_one, sub_self, map_zero]; exact zero_lt_one)
      · refine hj (-1) ?_
        rw [show b 3 / b 2 - algebraMap K F (-1) = (b 2 + b 3) / b 2 by
          rw [map_neg, map_one]; field_simp; ring]
        rw [map_div₀, h23.1, div_lt_one₀ hpos]
        exact aeval_homogeneous_scaling_span_integrality_transcendence
      · refine hj (-1) ?_
        rw [show b 2 / b 3 - algebraMap K F (-1) = (b 2 + b 3) / b 3 by
          rw [map_neg, map_one]; field_simp; ring]
        rw [map_div₀, h23.2, div_lt_one₀ hpos]
        exact aeval_homogeneous_scaling_span_integrality_transcendence
      · exact hj 1 (by rw [div_self h_neq_2, map_one, sub_self, map_zero]; exact zero_lt_one)
  · have frame_e2_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant : ¬ S.base_valuation (b 3) < S.base_valuation (b 2) := by rw [h23.1, h23.2]; exact lt_irrefl _
    have h_not_weight_lt : ¬ S.w d (b 3) < S.w d (b 2) := by
      rw [valuation_of_sum_zero _ pfaffian_as_determinant_of_submatrix (strict_mono_weight                          S d h_exceeds_bound)]
      exact lt_irrefl _
    by_cases h : S.base_valuation (b 1) < S.base_valuation (b 0)
    · have h' : S.w d (b 1) < S.w d (b 0) := strict_mono_weight          S d h
      simp only [sorted_index_map, if_pos h, if_pos h', if_neg         h_not_weight_lt, if_neg frame_e2_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant]
    · have h'' : S.base_valuation (b 0) < S.base_valuation (b 1) := lt_of_le_of_ne (not_lt.1 h) kernel_nonzero_3
      have h' : ¬ S.w d (b 1) < S.w d (b 0) := not_lt.2       (strict_mono_weight S d h'').le
      simp only [sorted_index_map, if_neg h, if_neg h', if_neg         h_not_weight_lt, if_neg frame_e2_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant]

theorem dual_element_product {len : ℝ} {a a' b b' : Γ}
    (ha : (a = 0 ↔ a' = 0) ∧ valuation_int_part a' = -valuation_int_part a ∧ log_cubed_bound a' = log_cubed_bound a - len * valuation_int_part a)
    (hb : (b = 0 ↔ b' = 0) ∧ valuation_int_part b' = -valuation_int_part b ∧ log_cubed_bound b' = log_cubed_bound b - len * valuation_int_part b) :
    (a * b = 0 ↔ a' * b' = 0) ∧ valuation_int_part (a' * b') = -valuation_int_part (a * b) ∧
      log_cubed_bound (a' * b') = log_cubed_bound (a * b) - len * valuation_int_part (a * b) := by
  by_cases h0 : a = 0 ∨ b = 0
  · have k_nonneg : a' = 0 ∨ b' = 0 := h0.imp ha.1.1 hb.1.1
    have e1 : a * b = 0 := mul_eq_zero.2 h0
    have e2 : a' * b' = 0 := mul_eq_zero.2 k_nonneg
    rw [e1, e2]
    simp [valuation_int_part, log_cubed_bound]
  · rw [not_or] at h0
    have na' : a' ≠ 0 := fun h => h0.1 (ha.1.2 h)
    have alg_indep_tactic : b' ≠ 0 := fun h => h0.2 (hb.1.2 h)
    refine ⟨⟨fun h => absurd h (mul_ne_zero h0.1 h0.2),
      fun h => absurd h (mul_ne_zero na' alg_indep_tactic)⟩, ?_, ?_⟩
    · rw [second_component_multiplicative na' alg_indep_tactic, second_component_multiplicative h0.1 h0.2, ha.2.1, hb.2.1]; ring
    · rw [first_component_multiplicative na' alg_indep_tactic, first_component_multiplicative h0.1 h0.2, second_component_multiplicative h0.1 h0.2, ha.2.2, hb.2.2]; push_cast; ring

theorem dual_element_power {len : ℝ} {a a' : Γ}
    (ha : (a = 0 ↔ a' = 0) ∧ valuation_int_part a' = -valuation_int_part a ∧ log_cubed_bound a' = log_cubed_bound a - len * valuation_int_part a) (n : ℕ) :
    (a ^ n = 0 ↔ a' ^ n = 0) ∧ valuation_int_part (a' ^ n) = -valuation_int_part (a ^ n) ∧
      log_cubed_bound (a' ^ n) = log_cubed_bound (a ^ n) - len * valuation_int_part (a ^ n) := by
  induction n with
  | zero => simp [one_valuation_int_part_algebraic_laws, log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent]
  | succ n ih => rw [pow_succ, pow_succ]; exact dual_element_product ih ha

theorem dual_element_quotient {len : ℝ} {a a' b b' : Γ}
    (ha : (a = 0 ↔ a' = 0) ∧ valuation_int_part a' = -valuation_int_part a ∧ log_cubed_bound a' = log_cubed_bound a - len * valuation_int_part a)
    (hb : (b = 0 ↔ b' = 0) ∧ valuation_int_part b' = -valuation_int_part b ∧ log_cubed_bound b' = log_cubed_bound b - len * valuation_int_part b) :
    (a / b = 0 ↔ a' / b' = 0) ∧ valuation_int_part (a' / b') = -valuation_int_part (a / b) ∧
      log_cubed_bound (a' / b') = log_cubed_bound (a / b) - len * valuation_int_part (a / b) := by
  by_cases nb : b = 0
  · rw [nb, hb.1.1 nb, div_zero, div_zero]
    simp [valuation_int_part, log_cubed_bound]
  have alg_indep_tactic : b' ≠ 0 := fun h => nb (hb.1.2 h)
  have inv : ∀ c : Γ, c ≠ 0 → valuation_int_part c⁻¹ = -valuation_int_part c ∧ log_cubed_bound c⁻¹ = -log_cubed_bound c := fun c hc => by
    have h1 := second_component_multiplicative (inv_ne_zero hc) hc
    have h2 := first_component_multiplicative (inv_ne_zero hc) hc
    rw [inv_mul_cancel₀ hc, one_valuation_int_part_algebraic_laws] at h1
    rw [inv_mul_cancel₀ hc, log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent] at h2
    exact ⟨by linarith, by linarith⟩
  have hi : (b⁻¹ = 0 ↔ b'⁻¹ = 0) ∧ valuation_int_part b'⁻¹ = -valuation_int_part b⁻¹ ∧
      log_cubed_bound b'⁻¹ = log_cubed_bound b⁻¹ - len * valuation_int_part b⁻¹ := by
    refine ⟨by simp [nb, alg_indep_tactic], ?_, ?_⟩
    · rw [(inv b nb).1, (inv b' alg_indep_tactic).1, hb.2.1]
    · rw [(inv b nb).2, (inv b' alg_indep_tactic).2, (inv b nb).1, hb.2.2]; push_cast; ring
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact dual_element_product ha hi

theorem ratio_in_span {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (u : Fin 4 → F) (i j : Fin 4) :
    derivative_ratio_valuation_dichotomy_main D (u i / u j) ∈ valuation_dichotomy_main.test_list D δ u := by
  unfold valuation_dichotomy_main.test_list
  refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨i,
    List.mem_finRange i, ?_⟩))
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨j, rfl⟩))

theorem valuation_shift_preservation {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : valuation_dichotomy_main.sub_equiv_inductive D u) (w w' : Valuation F Γ) (δ : F → F)
    (len : ℝ) (H : ∀ g ∈ def_set_F_extended D δ u, valuation_int_part (w' g) = -valuation_int_part (w g) ∧
      log_cubed_bound (w' g) = log_cubed_bound (w g) - len * valuation_int_part (w g) ∧ (w g ≤ 1 ↔ w' g ≤ 1))
    (b : Fin 4 → F) (hb : b ∈ [u, swap_last_two u]) :
    sorted_index_map w' b = sorted_index_map w b ∧ ∀ g ∈ [sorted_index_map w b 0 / sorted_index_map w b 1,
                     sorted_index_map w b 0 / sorted_index_map w b 1 * ratio_over_lam D (sorted_index_map w b) ^ 8,
                     sorted_index_map w b 0 / sorted_index_map w b 1 * delta_ratio_over_lam D δ (sorted_index_map w b) ^ 8],
      valuation_int_part (w' g) = -valuation_int_part (w g) ∧ log_cubed_bound (w' g) = log_cubed_bound (w g) - len * valuation_int_part (w g) := by
  have G : ∀ g ∈ def_set_F_extended D δ u, (w g = 0 ↔ w' g = 0) ∧ valuation_int_part (w' g) = -valuation_int_part (w g) ∧
      log_cubed_bound (w' g) = log_cubed_bound (w g) - len * valuation_int_part (w g) := fun g hg =>
    ⟨by simp, (H g hg).1, (H g hg).2.1⟩
  have mu : ∀ i, u i ∈ def_set_F_extended D δ u := fun i =>
    mem_of_list_in_construction (by norm_num) (List.mem_append_left _ (mem_derivation_set D δ u i))
  have hA : ∀ i j, w (u i) < w (u j) ↔ w' (u i) < w' (u j) := fun i j => by
    have h := (H _ (quotient_in_span_set (by norm_num) (List.mem_append_left _ (mem_derivation_set D δ u j))
      (List.mem_append_left _ (mem_derivation_set D δ u i)) (hs.ne i))).2.2
    rw [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [hs.ne i])),
      div_le_one₀ (zero_lt_iff.2 (by simp [hs.ne i]))] at h
    rw [← not_le, ← not_le, h]
  obtain ⟨ρ, rfl⟩ : ∃ ρ : Perm (Fin 4), b = u ∘ ρ := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact ⟨1, rfl⟩
    · refine ⟨swap 0 2 * swap 1 3, funext fun i => ?_⟩
      fin_cases i <;> simp [swap_last_two, Equiv.swap_apply_def]
  have sorted_index_id : sorted_index_map w (u ∘ ρ) = sorted_index_map w' (u ∘ ρ) := by
    simp only [sorted_index_map, Function.comp_apply, hA]
  obtain ⟨τ, hτ⟩ : ∃ τ : Perm (Fin 4), sorted_index_map w (u ∘ ρ) = u ∘ τ := by
    unfold sorted_index_map
    split_ifs
    · exact ⟨ρ * swap 0 1 * swap 2 3, rfl⟩
    · exact ⟨ρ * swap 0 1 * 1, rfl⟩
    · exact ⟨ρ * 1 * swap 2 3, rfl⟩
    · exact ⟨ρ * 1 * 1, rfl⟩
  refine ⟨sorted_index_id.symm, ?_⟩
  rw [hτ]
  have h_ratio_in_def_set : ∀ i j, derivative_ratio_valuation_dichotomy_main D (u i / u j) ∈ def_set_F_extended D δ u := fun i j =>
    mem_of_list_in_construction (by norm_num) (List.mem_append_left _ (ratio_in_span D δ u i j))
  have gj : delta_ratio_over_lam D δ (u ∘ τ) ∈ def_set_F_extended D δ u :=
    mem_of_list_in_construction (by norm_num) (List.mem_append_right _ (List.mem_flatMap.2 ⟨⇑τ, by simp, by simp⟩))
  have exp_cancel := dual_element_quotient (G _ (mu (τ 0))) (G _ (mu (τ 1)))
  have htA := dual_element_quotient (G _ (h_ratio_in_def_set (τ 0) (τ 1))) (G _ (h_ratio_in_def_set (τ 1) (τ 3)))
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · simp only [Function.comp_apply, map_div₀]
    exact exp_cancel.2
  · simp only [ratio_over_lam, lam, Function.comp_apply, map_mul, map_pow, map_div₀]
    exact (dual_element_product exp_cancel (dual_element_power htA 8)).2
  · simp only [Function.comp_apply, map_mul, map_pow, map_div₀]
    exact (dual_element_product exp_cancel (dual_element_power (G _ gj) 8)).2

theorem edge_valuation_consistency {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K
    F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : valuation_dichotomy_main.sub_equiv_inductive D u) {B : Set F}
    (C : search_tree_structure D B fun δ _ => def_set_F_extended D δ u) (e e' : Σ x, (C.S x).Dir) (he : C.Edge e e')
    (b : Fin 4 → F) (hb : b ∈ [u, swap_last_two u]) :
    sorted_index_map ((C.S e'.1).w e'.2) b = sorted_index_map ((C.S e.1).w e.2) b ∧ (C.S e'.1).δ e'.2 = (C.S e.1).δ e.2 ∧
    ∃ len : ℝ, 0 < len ∧ ∀ g ∈ [sorted_index_map ((C.S e.1).w e.2) b 0 / sorted_index_map ((C.S e.1).w e.2) b 1,
        sorted_index_map ((C.S e.1).w e.2) b 0 / sorted_index_map ((C.S e.1).w e.2) b 1 * ratio_over_lam D (sorted_index_map ((C.S e.1).w e.2) b) ^ 8,
        sorted_index_map ((C.S e.1).w e.2) b 0 / sorted_index_map ((C.S e.1).w e.2) b 1 *
          delta_ratio_over_lam D ((C.S e.1).δ e.2) (sorted_index_map ((C.S e.1).w e.2) b) ^ 8],
      valuation_int_part ((C.S e'.1).w e'.2 g) = -valuation_int_part ((C.S e.1).w e.2 g) ∧
      log_cubed_bound ((C.S e'.1).w e'.2 g) = log_cubed_bound ((C.S e.1).w e.2 g) - len * valuation_int_part ((C.S e.1).w e.2 g) := by
  obtain ⟨hδ, -, len, hlen, H⟩ := C.edge e e' he
  have R := valuation_shift_preservation hs ((C.S e.1).w e.2) ((C.S e'.1).w e'.2) ((C.S e.1).δ e.2) len
    (fun g hg => H g hg) b hb
  exact ⟨R.1, hδ.symm, len, hlen, R.2⟩

theorem subalgebra_closure_of_ratios {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (R : Subalgebra K F) (δ : F → F) (hR : ∀ g ∈ R, D g ∈ R ∧ δ g ∈ R) (s : Fin 4 → F)
    (hs : ∀ i, s i ∈ R ∧ (s i)⁻¹ ∈ R) (hl : (lam D s)⁻¹ ∈ R) :
    s 0 / s 1 * ratio_over_lam D s ^ 8 ∈ R ∧ s 0 / s 1 * delta_ratio_over_lam D δ s ^ 8 ∈ R := by
  have hc : ∀ c : K, algebraMap K F c ∈ R := R.algebraMap_mem
  have h2' : (2 : F)⁻¹ ∈ R := by have := hc 2⁻¹; rwa [map_inv₀, map_ofNat] at this
  have hd : ∀ a b : F, a ∈ R → b⁻¹ ∈ R → a / b ∈ R := fun a b ha hb => by
    rw [div_eq_mul_inv]; exact R.mul_mem ha hb
  have log_height_division_bound : ∀ i j, s i / s j ∈ R ∧ (s i / s j)⁻¹ ∈ R := fun i j => by
    rw [inv_div]
    exact ⟨hd _ _ (hs i).1 (hs j).2, hd _ _ (hs j).1 (hs i).2⟩
  have hom : ∀ i j, derivative_ratio_valuation_dichotomy_main D (s i / s j) ∈ R := fun i j => hd _ _ (hR _ (log_height_division_bound i j).1).1 (log_height_division_bound i j).2
  have htA : ratio_over_lam D s ∈ R := hd _ _ (hom 0 1) hl
  have h_is_integral_2 : delta_ratio_over_lam D δ s ∈ R := by
    have a := log_height_division_bound 0 1
    have b := log_height_division_bound 1 3
    refine hd _ _ (hd _ _ (hd _ _ (R.sub_mem (R.mul_mem (hR _ a.1).2 (hR _ b.1).1)
      (R.mul_mem (hR _ b.1).2 (hR _ a.1).1)) ?_) h2') hl
    rw [mul_inv]; exact R.mul_mem a.2 b.2
  exact ⟨R.mul_mem (log_height_division_bound 0 1).1 (R.pow_mem htA 8), R.mul_mem (log_height_division_bound 0 1).1 (R.pow_mem h_is_integral_2 8)⟩

theorem nonneg_valuation_of_ratios {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K
    F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : valuation_dichotomy_main.sub_equiv_inductive D u) {B : Set F} (hB : def_set_F_generators D u ⊆ B)
    (S : complex_structure_derivation_valuation_complex 2 K F D) (q : F → F) (d : S.Dir) (hf : subalgebra_stability_property S q B d) (b : Fin 4 → F)
    (hb : b ∈ [u, swap_last_two u]) :
    0 ≤ valuation_int_part (S.w d (sorted_index_map (S.w d) b 0 / sorted_index_map (S.w d) b 1 * ratio_over_lam D (sorted_index_map (S.w d) b) ^ 8)) ∧
    0 ≤ valuation_int_part (S.w d (sorted_index_map (S.w d) b 0 / sorted_index_map (S.w d) b 1 * delta_ratio_over_lam D (S.δ d) (sorted_index_map (S.w d) b) ^ 8)) := by
  obtain ⟨R, hB', hR⟩ := hf
  have hb' : b = u ∨ b = swap_last_two u := by simpa using hb
  have hlist : ∀ i, ∃ k, b i = u k := fun i => by
    rcases hb' with rfl | rfl
    · exact ⟨i, rfl⟩
    · fin_cases i
      exacts [⟨2, by simp [swap_last_two]⟩, ⟨3, by simp [swap_last_two]⟩, ⟨0, by simp [swap_last_two]⟩,
        ⟨1, by simp [swap_last_two]⟩]
  have sorted_index_id : ∀ i, ∃ k, sorted_index_map (S.w d) b i = u k := fun i => by
    simp only [sorted_index_map, Function.comp_apply]; exact hlist _
  have hu' : ∀ k, u k ∈ R ∧ (u k)⁻¹ ∈ R := fun k =>
    hB' _ (hB (Set.mem_union_left _ (Or.inl ⟨k, rfl⟩)))
  obtain ⟨a, ha⟩ := sorted_index_id 1
  obtain ⟨c, hc⟩ := sorted_index_id 3
  have hl : lam D (sorted_index_map (S.w d) b) = derivative_ratio_valuation_dichotomy_main D (u a / u c) := by unfold lam; rw [ha, hc]
  have hm := subalgebra_closure_of_ratios R (S.δ d) (fun g hg => ⟨(hR g hg).1, (hR g hg).2.1⟩)
    (sorted_index_map (S.w d) b) (fun i => by obtain ⟨k, hk⟩ := sorted_index_id i; rw [hk]; exact hu' k)
    (by rw [hl]; exact (hB' _ (hB (Set.mem_union_right _ (Or.inl ⟨a, c, rfl⟩)))).2)
  exact ⟨(hR _ hm.1).2.2.2, (hR _ hm.2).2.2.2⟩

theorem nonneg_valuation_with_vanishing {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K
    F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : valuation_dichotomy_main.sub_equiv_inductive D u) (hu : valuation_divisibility_property_valuation_dichotomy_main K u fun _ e => e = 0
        ∨ 7 ≤ e)
    {L Θ : Γ} (S : complex_structure_derivation_valuation_complex 2 K F D) (hN : def_property_L_Theta u S L Θ) (h_indep_4 : edge_valuation_divisibility_condition) (d : S.Dir) (q : F → F)
    (multi_index_state_construction : valuation_direction_compatibility S q (def_set_F_extended D (S.δ d) u) d) (b : Fin 4 → F) (hb : b ∈ [u, swap_last_two u])
    (hy : def_delta_applied_term D (S.w d) (S.δ d) b ≠ 0) (hy0 : valuation_int_part (def_delta_applied_term D (S.w d) (S.δ d) b) = 0) :
    0 ≤ valuation_int_part (S.w d (sorted_index_map (S.w d) b 0 / sorted_index_map (S.w d) b 1 * ratio_over_lam D (sorted_index_map (S.w d) b) ^ 8)) ∧
    0 ≤ valuation_int_part (S.w d (sorted_index_map (S.w d) b 0 / sorted_index_map (S.w d) b 1 * delta_ratio_over_lam D (S.δ d) (sorted_index_map (S.w d) b) ^ 8)) := by
  have hb' : sorted_index_map (S.w d) b ∈ [sorted_index_map (S.w d) u, swap_last_two (sorted_index_map (S.w d) u)] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
    rcases hb with rfl | rfl
    · exact .inl rfl
    · exact .inr (valuation_commutes_with_permutation _ _)
  have hE := (h_indep_4 K F D u hs S L Θ hN hu d q multi_index_state_construction) _ hb'
  have hy' : def_delta_weighted_term D (S.w d) (S.δ d) (sorted_index_map (S.w d) b) ≠ 0 := hy
  have h_valued_nonzero : valuation_int_part (def_delta_weighted_term D (S.w d) (S.δ d) (sorted_index_map (S.w d) b)) = 0 := hy0
  apply hE.2.2.1
  by_cases h0 : valuation_int_part (S.w d (sorted_index_map (S.w d) b 0 / sorted_index_map (S.w d) b 1)) = 0
  · rw [h0]; exact dvd_zero 8
  · have z_sub_x_ne_zero := (hE.2.2.2 h0 hy' h_valued_nonzero).1
    rw [z_sub_x_ne_zero]

theorem log_monotone_permutation_valuation_and_degree {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : log_cubed_bound a ≤ log_cubed_bound b := by
  have hb : b ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ha) h)
  rcases (lex_order_le_iff_lex_order_valuation_injectivity ha hb).1 h with h | h
  · exact h.le
  · exact h.1.le

theorem log_division_rule {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    log_cubed_bound (a / b) = log_cubed_bound a - log_cubed_bound b := by
  have h := first_component_multiplicative (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ a hb] at h
  linarith

theorem normalized_tuple_sum_preserved {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    sorted_index_map w b 0 + sorted_index_map w b 1 = b 0 + b 1 := by
  by_cases h1 : w (b 1) < w (b 0) <;> by_cases h2 : w (b 3) < w (b 2) <;>
    simp [sorted_index_map, h1, h2, Equiv.swap_apply_def, add_comm]

theorem normalized_tuple_ordering {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w (sorted_index_map w b 2) ≤ w (sorted_index_map w b 3) := by
  by_cases h1 : w (b 1) < w (b 0) <;> by_cases h2 : w (b 3) < w (b 2) <;>
    simp [sorted_index_map, h1, h2, Equiv.swap_apply_def]
  · exact h2.le
  · exact not_lt.1 h2
  · exact h2.le
  · exact not_lt.1 h2

theorem norm_monotone_under_embedding {F : Type} [Field F] (w : Valuation F Γ) (a b : Fin 4 → F)
    (h : ∀ i, ∃ j, a i = b j) : norm_sup w a ≤ norm_sup w b :=
  Finset.sup_le fun i _ => by
    obtain ⟨j, hj⟩ := h i
    rw [hj]
    exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ j)

theorem small_valuation_preservation {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K
    F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : valuation_dichotomy_main.sub_equiv_inductive D u) {L Θ : Γ} (S : complex_structure_derivation_valuation_complex 2 K F D)
    (hN : def_property_L_Theta u S L Θ) (d : S.Dir) (b : Fin 4 → F) (hb : b ∈ [u, swap_last_two u])
    (h1 : S.w d (sorted_index_map (S.w d) b 0 / sorted_index_map (S.w d) b 1) < 1)
    (h0 : log_cubed_bound (S.w d (sorted_index_map (S.w d) b 0 / sorted_index_map (S.w d) b 1)) = 0) :
    S.w d (sorted_index_map (S.w d) b 0 / sorted_index_map (S.w d) b 1 * ratio_over_lam D (sorted_index_map (S.w d) b) ^ 8) < 1 ∧
    S.w d (sorted_index_map (S.w d) b 0 / sorted_index_map (S.w d) b 1 * delta_ratio_over_lam D (S.δ d) (sorted_index_map (S.w d) b) ^ 8) < 1 := by
  obtain ⟨-, -, h_cast_nonneg_3, obtain_fourth_component, h_defect_lower_bound, -, cubic_diophantine_bound_for_helper_fn⟩ := hN
  obtain ⟨-, hsum, h_h_le_u, h_analytic_on_nhd⟩ := cubic_diophantine_bound_for_helper_fn d
  have corollary_Q : ∀ i, b i ≠ 0 := by
    rcases List.mem_cons.1 hb with rfl | h
    · exact hs.ne
    · rw [List.mem_singleton.1 h]
      intro i; fin_cases i <;> simp [swap_last_two, hs.ne]
  have h_second_component_9 : single_map_equivalence_data D (S.w d) (S.δ d) (sorted_index_map (S.w d) b) Θ ∧ S.w d (b 0 + b 1) < norm_sup (S.w d) b := by
    rcases List.mem_cons.1 hb with rfl | h
    · exact ⟨h_h_le_u, hsum⟩
    · rw [List.mem_singleton.1 h, permutation_valuation_and_degree.valuation_commutes_with_permutation]
      refine ⟨h_analytic_on_nhd, ?_⟩
      have h4 := hs.eq
      simp only [Fin.sum_univ_four] at h4
      have e1 : swap_last_two u 0 + swap_last_two u 1 = -(u 0 + u 1) := by
        simp only [swap_last_two]; simp; linear_combination h4
      have e2 : norm_sup (S.w d) (swap_last_two u) = norm_sup (S.w d) u := le_antisymm
        (norm_monotone_under_embedding _ _ _ fun i => ⟨![2, 3, 0, 1] i, by fin_cases i <;> rfl⟩)
        (norm_monotone_under_embedding _ _ _ fun i => ⟨![2, 3, 0, 1] i, by fin_cases i <;> rfl⟩)
      rw [e1, Valuation.map_neg, e2]; exact hsum
  obtain ⟨hH, quadratic_form_bound_by_rank⟩ := h_second_component_9
  set w := S.w d with hw
  set b' := sorted_index_map w b with hb'
  have h_basis_prop : ∀ i, b' i ≠ 0 := fun i => by
    obtain ⟨j, hj⟩ := (permutation_valuation_and_degree.valuation_permutation_bijection w b i).1
    rw [hb', hj]; exact corollary_Q j
  have hnA : norm_sup w b' = norm_sup w b := le_antisymm
    (norm_monotone_under_embedding w _ _ fun i => (permutation_valuation_and_degree.valuation_permutation_bijection w b i).1)
    (norm_monotone_under_embedding w _ _ fun i => by
      obtain ⟨j, hj⟩ := (permutation_valuation_and_degree.valuation_permutation_bijection w b i).2; exact ⟨j, hj.symm⟩)
  have max_delta_lt_norm : w (b' 0) < w (b' 1) := by
    have h_coeff_eq_9 := h1
    rw [map_div₀] at h_coeff_eq_9
    exact (div_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (h_basis_prop 1)))).1 h_coeff_eq_9
  have one_mem_n : w (b' 1) < norm_sup w b' := by
    rw [← Valuation.map_add_eq_of_lt_right w max_delta_lt_norm, hb', normalized_tuple_sum_preserved, ← hb', hnA]
    exact quadratic_form_bound_by_rank
  have h3 : w (b' 3) = norm_sup w b' := by
    by_contra kernel_nonzero_3
    have hle : w (b' 3) ≤ norm_sup w b' := Finset.le_sup (f := fun i => w (b' i)) (Finset.mem_univ 3)
    have h_lt_norm_sup := lt_of_le_of_ne hle kernel_nonzero_3
    have : norm_sup w b' < norm_sup w b' := by
      refine (Finset.sup_lt_iff (lt_of_le_of_lt bot_le one_mem_n)).2 fun i _ => ?_
      fin_cases i
      · exact lt_trans max_delta_lt_norm one_mem_n
      · exact one_mem_n
      · exact lt_of_le_of_lt (normalized_tuple_ordering w b) h_lt_norm_sup
      · exact h_lt_norm_sup
    exact lt_irrefl _ this
  obtain ⟨hc1, -, hc3, h_c_sq_bound, -⟩ := hH h3
  have h_kronecker_ne_zero_2 : S.base_valuation 2 ≠ 0 := (map_ne_zero _).2 (two_ne_zero_in_field (K := K))
  have h_9 : (2 : F) ≠ 0 := fun h => h_kronecker_ne_zero_2 (by rw [h, map_zero])
  have exists_lift_with_decomposition : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 h_9
  have log_cubed_neg : log_cubed_bound (w 2) < 0 := by
    rw [hw, S.size]
    have aeval_homogeneous_scaling_span_integrality_transcendence := S.small
    have ho := S.valuation_int_zero 2
    simp only [Nat.cast_ofNat] at aeval_homogeneous_scaling_span_integrality_transcendence
    rcases (lex_order_lt_iff_lex_order_valuation_injectivity h_kronecker_ne_zero_2 one_ne_zero).1 aeval_homogeneous_scaling_span_integrality_transcendence with h | h
    · rwa [log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent] at h
    · rw [one_valuation_int_part_algebraic_laws, ho] at h; exact absurd h.2 (lt_irrefl 0)
  have h_log_cubed_neg : log_cubed_bound Θ < 0 := by
    rcases (lex_order_lt_iff_lex_order_valuation_injectivity h_cast_nonneg_3 one_ne_zero).1 h_defect_lower_bound with h | h
    · rwa [log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent] at h
    · rw [one_valuation_int_part_algebraic_laws, obtain_fourth_component] at h; exact absurd h.2 (lt_irrefl 0)
  have h_poly_coeff_nonneg : w (b' 0 / b' 1) ≠ 0 := (Valuation.ne_zero_iff w).2 (div_ne_zero (h_basis_prop 0) (h_basis_prop 1))
  have h_val_pos_6 : 0 < valuation_int_part (w (b' 0 / b' 1)) := by
    rcases (lex_order_lt_iff_lex_order_valuation_injectivity h_poly_coeff_nonneg one_ne_zero).1 h1 with h | h
    · rw [log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent, h0] at h; exact absurd h (lt_irrefl 0)
    · exact h.2
  constructor
  · by_cases hX : w (b' 0 / b' 1 * ratio_over_lam D b' ^ 8) = 0
    · rw [hX]; exact zero_lt_one
    have key : w (b' 0 / b' 1 * ratio_over_lam D b' ^ 7) ^ 8 =
        w (b' 0 / b' 1 * ratio_over_lam D b' ^ 8) ^ 7 * w (b' 0 / b' 1) := by
      rw [← map_pow, ← map_pow, ← map_mul]; congr 1; ring
    have hT : w (b' 0 / b' 1 * ratio_over_lam D b' ^ 7) ≠ 0 := fun h => by
      have k := key
      rw [h, zero_pow (by norm_num)] at k
      exact mul_ne_zero (pow_ne_zero _ hX) h_poly_coeff_nonneg k.symm
    have hl := congrArg log_cubed_bound key
    rw [valuation_pow_gamma_ordered_group_construction hT, first_component_multiplicative (pow_ne_zero _ hX) h_poly_coeff_nonneg, valuation_pow_gamma_ordered_group_construction hX, h0] at hl
    have r_nonneg : w (b' 1 / b' 3) ≠ 0 :=
      (Valuation.ne_zero_iff w).2 (div_ne_zero (h_basis_prop 1) (h_basis_prop 3))
    have l_eq_x : log_cubed_bound Θ ≤ log_cubed_bound (w (b' 1 / b' 3)) := log_monotone_permutation_valuation_and_degree h_cast_nonneg_3 hc1
    have hM : log_cubed_bound (max (w 2 ^ 7 * Θ ^ 4 / w (b' 1 / b' 3) ^ 3) (Θ ^ 7)) < 0 := by
      rcases max_choice (w 2 ^ 7 * Θ ^ 4 / w (b' 1 / b' 3) ^ 3) (Θ ^ 7) with h | h <;> rw [h]
      · rw [log_division_rule (mul_ne_zero (pow_ne_zero _ exists_lift_with_decomposition) (pow_ne_zero _ h_cast_nonneg_3))
          (pow_ne_zero _ r_nonneg), first_component_multiplicative (pow_ne_zero _ exists_lift_with_decomposition) (pow_ne_zero _ h_cast_nonneg_3), valuation_pow_gamma_ordered_group_construction exists_lift_with_decomposition,
          valuation_pow_gamma_ordered_group_construction h_cast_nonneg_3, valuation_pow_gamma_ordered_group_construction r_nonneg]
        push_cast; linarith
      · rw [valuation_pow_gamma_ordered_group_construction h_cast_nonneg_3]; push_cast; linarith
    have alt_path_symplectic := log_monotone_permutation_valuation_and_degree hT hc3
    push_cast at hl
    exact permutation_valuation_and_degree.neg_degree_implies_lt_one (by linarith)
  · by_cases hY : w (b' 0 / b' 1 * delta_ratio_over_lam D (S.δ d) b' ^ 8) = 0
    · rw [hY]; exact zero_lt_one
    have key : w ((b' 0 / b' 1) ^ 2 * delta_ratio_over_lam D (S.δ d) b' ^ 14) ^ 4 =
        w (b' 0 / b' 1 * delta_ratio_over_lam D (S.δ d) b' ^ 8) ^ 7 * w (b' 0 / b' 1) := by
      rw [← map_pow, ← map_pow, ← map_mul]; congr 1; ring
    have left_kernel_of_one_minus_eps : w ((b' 0 / b' 1) ^ 2 * delta_ratio_over_lam D (S.δ d) b' ^ 14) ≠ 0 := fun h => by
      have k := key
      rw [h, zero_pow (by norm_num)] at k
      exact mul_ne_zero (pow_ne_zero _ hY) h_poly_coeff_nonneg k.symm
    have hl := congrArg log_cubed_bound key
    rw [valuation_pow_gamma_ordered_group_construction left_kernel_of_one_minus_eps, first_component_multiplicative (pow_ne_zero _ hY) h_poly_coeff_nonneg, valuation_pow_gamma_ordered_group_construction hY, h0] at hl
    push_cast at hl
    rcases max_choice (w 2 ^ 7) (w (b' 0 / b' 1) ^ 2) with h | h <;> rw [h] at h_c_sq_bound
    · have param_ineq_result := log_monotone_permutation_valuation_and_degree left_kernel_of_one_minus_eps h_c_sq_bound
      rw [valuation_pow_gamma_ordered_group_construction exists_lift_with_decomposition] at param_ineq_result
      push_cast at param_ineq_result
      exact permutation_valuation_and_degree.neg_degree_implies_lt_one (by linarith)
    · have z_sub_x_ne_zero : w (b' 0 / b' 1 * delta_ratio_over_lam D (S.δ d) b' ^ 8) ^ 7 * w (b' 0 / b' 1) ≤
          w (b' 0 / b' 1) ^ 8 := by
        rw [← key, show w (b' 0 / b' 1) ^ 8 = (w (b' 0 / b' 1) ^ 2) ^ 4 by rw [← pow_mul]]
        exact pow_le_pow_left' h_c_sq_bound 4
      rcases (lex_order_le_iff_lex_order_valuation_injectivity (mul_ne_zero (pow_ne_zero _ hY) h_poly_coeff_nonneg) (pow_ne_zero _ h_poly_coeff_nonneg)).1 z_sub_x_ne_zero with h | h
      · rw [first_component_multiplicative (pow_ne_zero _ hY) h_poly_coeff_nonneg, valuation_pow_gamma_ordered_group_construction hY, valuation_pow_gamma_ordered_group_construction h_poly_coeff_nonneg, h0] at h
        push_cast at h
        exact permutation_valuation_and_degree.neg_degree_implies_lt_one (by linarith)
      · obtain ⟨hlg, specialized_chart_implication⟩ := h
        rw [second_component_multiplicative (pow_ne_zero _ hY) h_poly_coeff_nonneg, residue_pow hY, residue_pow h_poly_coeff_nonneg] at specialized_chart_implication
        rw [first_component_multiplicative (pow_ne_zero _ hY) h_poly_coeff_nonneg, valuation_pow_gamma_ordered_group_construction hY, valuation_pow_gamma_ordered_group_construction h_poly_coeff_nonneg, h0] at hlg
        push_cast at specialized_chart_implication hlg
        refine (lex_order_lt_iff_lex_order_valuation_injectivity hY one_ne_zero).2 (.inr ⟨?_, ?_⟩)
        · rw [log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent]; linarith
        · rw [one_valuation_int_part_algebraic_laws]; linarith

theorem delta_difference_formula_permutation_valuation_and_degree {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (ψ : F) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (h2 : (2 : F) ≠ 0)
    (hl : lam D u ≠ 0) :
    delta_ratio_over_lam D δ u - delta_ratio_over_lam D δ' u =
      (δ (u 0 / u 1) - δ' (u 0 / u 1) - ψ * D (u 0 / u 1)) / (2 * (u 0 / u 1)) -
        (δ (u 1 / u 3) - δ' (u 1 / u 3) - ψ * D (u 1 / u 3)) / (2 * (u 1 / u 3)) * ratio_over_lam D u := by
  have hg : u 0 / u 1 ≠ 0 := div_ne_zero (hu 0) (hu 1)
  have hh : u 1 / u 3 ≠ 0 := div_ne_zero (hu 1) (hu 3)
  simp only [delta_ratio_over_lam, delta_symbol_half, symbol, ratio_over_lam, lam, derivative_ratio_valuation_dichotomy_main] at hl ⊢
  generalize u 0 / u 1 = g at hg hl ⊢
  generalize u 1 / u 3 = h at hh hl ⊢
  have h_derivative_extension : D h ≠ 0 := by
    intro e
    simp [e] at hl
  field_simp
  ring

theorem valuation_quotient_bound_permutation_valuation_and_degree {F : Type} [Field F] (v : Valuation F Γ) (x g : F)
    (h : v x ≤ v 2 * v g) : v (x / (2 * g)) ≤ 1 := by
  rw [map_div₀, map_mul]
  exact div_le_one_of_le₀ h zero_le

theorem logarithmic_strict_inequality {X T A J : Γ} (hX : X ≠ 0) (h_max_bound_4 : X ≤ max 1 T) (h_poly_coeff_nonneg : A ≠ 0)
    (h_is_open : valuation_int_part A = 0) (h_transpose_eq : valuation_int_part (A * T ^ 8) = 0) (hA : A < 1) (ht : A * T ^ 8 < 1)
    (hj : 1 ≤ A * J ^ 8) : log_cubed_bound X < log_cubed_bound J := by
  have left_kernel_of_one_minus_eps : J ≠ 0 := by
    rintro rfl
    simp at hj
  have inverse_in_a_prime : log_cubed_bound A < 0 := by
    rcases (lex_order_lt_iff_lex_order_valuation_injectivity h_poly_coeff_nonneg one_ne_zero).1 hA with c | ⟨_, c⟩
    · simpa [log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent] using c
    · rw [one_valuation_int_part_algebraic_laws, h_is_open] at c
      exact absurd c (lt_irrefl 0)
  have a_prod_dvd_j : A * J ^ 8 ≠ 0 := mul_ne_zero h_poly_coeff_nonneg (pow_ne_zero _ left_kernel_of_one_minus_eps)
  have entropy_pow_eq := valuation_pow_gamma_ordered_group_construction left_kernel_of_one_minus_eps 8
  push_cast at entropy_pow_eq
  have h_log_cubed_nonneg : 0 ≤ log_cubed_bound A + 8 * log_cubed_bound J := by
    rcases (lex_order_le_iff_lex_order_valuation_injectivity one_ne_zero a_prod_dvd_j).1 hj with c | ⟨c, _⟩
    · rw [log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent, first_component_multiplicative h_poly_coeff_nonneg (pow_ne_zero _ left_kernel_of_one_minus_eps), entropy_pow_eq] at c
      linarith
    · rw [log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent, first_component_multiplicative h_poly_coeff_nonneg (pow_ne_zero _ left_kernel_of_one_minus_eps), entropy_pow_eq] at c
      linarith
  have hX1 : X ≤ 1 → log_cubed_bound X ≤ 0 := by
    intro h
    rcases (lex_order_le_iff_lex_order_valuation_injectivity hX one_ne_zero).1 h with c | ⟨c, _⟩
    · rw [log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent] at c
      linarith
    · rw [log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent] at c
      linarith
  by_cases hT : T = 0
  · subst hT
    rw [max_eq_left zero_le] at h_max_bound_4
    have := hX1 h_max_bound_4
    linarith
  · have h_at_ne_zero_2 : A * T ^ 8 ≠ 0 := mul_ne_zero h_poly_coeff_nonneg (pow_ne_zero _ hT)
    have h_entropy_pow_eq := valuation_pow_gamma_ordered_group_construction hT 8
    push_cast at h_entropy_pow_eq
    have h_log_sum_neg : log_cubed_bound A + 8 * log_cubed_bound T < 0 := by
      rcases (lex_order_lt_iff_lex_order_valuation_injectivity h_at_ne_zero_2 one_ne_zero).1 ht with c | ⟨_, c⟩
      · rw [log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent, first_component_multiplicative h_poly_coeff_nonneg (pow_ne_zero _ hT), h_entropy_pow_eq] at c
        exact c
      · rw [one_valuation_int_part_algebraic_laws, h_transpose_eq] at c
        exact absurd c (lt_irrefl 0)
    rcases le_max_iff.1 h_max_bound_4 with h | h
    · have := hX1 h
      linarith
    · rcases (lex_order_le_iff_lex_order_valuation_injectivity hX hT).1 h with c | ⟨c, _⟩
      · linarith
      · linarith

theorem direction_independent_valuation {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] {D :
    Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (hA : S.base_valuation (u 0 / u 1) < 1)
    (ht : S.base_valuation (u 0 / u 1 * ratio_over_lam D u ^ 8) < 1) (d : S.Dir)
    (hj : 1 ≤ S.base_valuation (u 0 / u 1 * delta_ratio_over_lam D (S.δ d) u ^ 8)) (d' : S.Dir) :
    S.w d' (u 0 / u 1 * delta_ratio_over_lam D (S.δ d') u ^ 8) = S.w d' (u 0 / u 1 * delta_ratio_over_lam D (S.δ d) u ^ 8) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  obtain ⟨φ', hφ'⟩ := S.compat d'
  simp only [Nat.cast_ofNat] at hφ hφ'
  suffices key : S.w d' (delta_ratio_over_lam D (S.δ d') u) = S.w d' (delta_ratio_over_lam D (S.δ d) u) by
    rw [map_mul, map_mul, map_pow, map_pow, key]
  by_cases hab : delta_ratio_over_lam D (S.δ d) u = delta_ratio_over_lam D (S.δ d') u
  · rw [hab]
  have h_9 : (2 : F) ≠ 0 := by
    have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [e]
    exact (map_ne_zero (algebraMap K F)).2 two_ne_zero
  have hl : lam D u ≠ 0 := by
    intro hl
    apply hab
    simp [delta_ratio_over_lam, hl]
  have hd := delta_difference_formula_permutation_valuation_and_degree D (S.δ d) (S.δ d') (φ - φ') u hu h_9 hl
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ g, S.base_valuation (S.δ d g - S.δ d' g - (φ - φ') * D g) ≤ S.base_valuation 2 * S.base_valuation g := by
    intro g
    have e : S.δ d g - S.δ d' g - (φ - φ') * D g =
        (S.δ d g - S.δ0 g - φ * D g) - (S.δ d' g - S.δ0 g - φ' * D g) := by ring
    rw [e]
    exact (Valuation.map_sub _ _ _).trans (max_le (hφ g) (hφ' g))
  have hX : S.base_valuation (delta_ratio_over_lam D (S.δ d) u - delta_ratio_over_lam D (S.δ d') u) ≤ max 1 (S.base_valuation (ratio_over_lam D u)) := by
    rw [hd]
    refine (Valuation.map_sub _ _ _).trans (max_le_max ?_ ?_)
    · exact valuation_quotient_bound_permutation_valuation_and_degree _ _ _ (homogeneous_poly_eval_bound_galois_valuation_analytic_structure _)
    · rw [map_mul]
      exact mul_le_of_le_one_left'
        (valuation_quotient_bound_permutation_valuation_and_degree _ _ _ (homogeneous_poly_eval_bound_galois_valuation_analytic_structure _))
  have kernel_nonzero_3 : delta_ratio_over_lam D (S.δ d) u - delta_ratio_over_lam D (S.δ d') u ≠ 0 := sub_ne_zero.2 hab
  have h_poly_coeff_nonneg : S.base_valuation (u 0 / u 1) ≠ 0 := (Valuation.ne_zero_iff _).2 (div_ne_zero (hu 0) (hu 1))
  have h_transpose_eq := S.valuation_int_zero (u 0 / u 1 * ratio_over_lam D u ^ 8)
  rw [map_mul, map_pow] at h_transpose_eq ht hj
  have hlt := logarithmic_strict_inequality ((Valuation.ne_zero_iff _).2 kernel_nonzero_3) hX h_poly_coeff_nonneg (S.valuation_int_zero _) h_transpose_eq hA ht hj
  have ha0 : delta_ratio_over_lam D (S.δ d) u ≠ 0 := by
    intro e
    rw [e, map_zero] at hj
    simp at hj
  have hw : S.w d' (delta_ratio_over_lam D (S.δ d) u - delta_ratio_over_lam D (S.δ d') u) < S.w d' (delta_ratio_over_lam D (S.δ d) u) := by
    refine (lex_order_lt_iff_lex_order_valuation_injectivity ((Valuation.ne_zero_iff _).2 kernel_nonzero_3) ((Valuation.ne_zero_iff _).2 ha0)).2 (.inl ?_)
    rw [S.size, S.size]
    exact hlt
  have e : delta_ratio_over_lam D (S.δ d') u = delta_ratio_over_lam D (S.δ d) u - (delta_ratio_over_lam D (S.δ d) u - delta_ratio_over_lam D (S.δ d') u) := by ring
  rw [e]
  exact Valuation.map_sub_eq_of_lt_left _ hw

theorem negative_log_measure_at_interior {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {B :
    Set F}
    {T : (F → F) → (F → F) → Set F} (C : search_tree_structure D B T) (P : Set C.V) (val : (Σ x, (C.S x).Dir) → Γ)
    (h1 : ∀ x ∈ P, ∀ d, val ⟨x, d⟩ ≠ 0 → 0 ≤ log_cubed_bound (val ⟨x, d⟩) →
      (∀ d', val ⟨x, d'⟩ ≠ 0 ∧ log_cubed_bound (val ⟨x, d'⟩) = log_cubed_bound (val ⟨x, d⟩)) ∧
      ((∀ d', 0 ≤ valuation_int_part (val ⟨x, d'⟩)) → ∀ d', valuation_int_part (val ⟨x, d'⟩) = 0))
    (h2 : ∀ e e', C.Edge e e' → e.1 ∈ P → val e ≠ 0 → val e' ≠ 0 ∧ valuation_int_part (val e') = -valuation_int_part (val e) ∧
      ∃ l : ℝ, 0 < l ∧ log_cubed_bound (val e') = log_cubed_bound (val e) - l * valuation_int_part (val e))
    (h3 : ∀ x ∈ P, ∀ d, (¬ ∃ e', C.Edge ⟨x, d⟩ e') → 0 ≤ valuation_int_part (val ⟨x, d⟩))
    (h4 : ∀ e e', C.Edge e e' → e.1 ∈ P → e'.1 ∉ P → val e' < 1)
    (hout : ∃ x, x ∉ P) (e : Σ x, (C.S x).Dir) (he : e.1 ∈ P) (kernel_nonzero_3 : val e ≠ 0) : log_cubed_bound (val e) < 0 :=
        by
  by_contra hc
  rw [not_lt] at hc
  have := C.finite
  let A : Set C.V := {x | x ∈ P ∧ ∃ d, val ⟨x, d⟩ ≠ 0 ∧ 0 ≤ log_cubed_bound (val ⟨x, d⟩)}
  let m : C.V → ℝ := fun x => if h : x ∈ A then log_cubed_bound (val ⟨x, h.2.choose⟩) else 0
  have hm : ∀ x ∈ P, ∀ d, val ⟨x, d⟩ ≠ 0 → 0 ≤ log_cubed_bound (val ⟨x, d⟩) → m x = log_cubed_bound (val ⟨x, d⟩) :=
    fun x hx d n c => by
      have h : x ∈ A := ⟨hx, d, n, c⟩
      simp only [m, dif_pos h]
      exact ((h1 x hx d n c).1 _).2
  obtain ⟨x0, ⟨hx0, d0, n1, g23_has_valuation_one⟩, hx⟩ :=
    Set.exists_max_image A m (Set.toFinite _) ⟨e.1, he, e.2, kernel_nonzero_3, hc⟩
  rw [hm x0 hx0 d0 n1 g23_has_valuation_one] at hx
  set M := log_cubed_bound (val ⟨x0, d0⟩)
  have top : ∀ x ∈ P, (∃ d, val ⟨x, d⟩ ≠ 0 ∧ log_cubed_bound (val ⟨x, d⟩) = M) →
      ∀ d, val ⟨x, d⟩ ≠ 0 ∧ log_cubed_bound (val ⟨x, d⟩) = M ∧ valuation_int_part (val ⟨x, d⟩) = 0 := by
    rintro x hxP ⟨d, n, c⟩
    obtain ⟨p, q⟩ := h1 x hxP d n (by rw [c]; exact g23_has_valuation_one)
    refine fun d' => ⟨(p d').1, (p d').2.trans c, q (fun d' => ?_) d'⟩
    by_cases hE : ∃ e', C.Edge ⟨x, d'⟩ e'
    · obtain ⟨e', coroot_commutes_with_other_e⟩ := hE
      obtain ⟨n', -, l, hl, el⟩ := h2 _ _ coroot_commutes_with_other_e hxP (p d').1
      by_contra hn
      have : (valuation_int_part (val ⟨x, d'⟩) : ℝ) < 0 := by exact_mod_cast not_le.1 hn
      have lt : M < log_cubed_bound (val e') := by rw [el, (p d').2, c]; nlinarith
      by_cases hP' : e'.1 ∈ P
      · have tower_function_growth_tower_construction : 0 ≤ log_cubed_bound (val ⟨e'.1, e'.2⟩) := g23_has_valuation_one.trans lt.le
        exact absurd (hm e'.1 hP' e'.2 n' tower_function_growth_tower_construction ▸ hx e'.1 ⟨hP', e'.2, n', tower_function_growth_tower_construction⟩) (not_le.2 lt)
      · have h_hp_left : 1 < val e' := (lex_order_lt_iff_lex_order_valuation_injectivity one_ne_zero n').2 (.inl (by rw [log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent]; linarith))
        exact absurd (h4 _ _ coroot_commutes_with_other_e hxP hP') (not_lt.2 h_hp_left.le)
    · exact h3 x hxP d' hE
  have all := connected_prop_spreads_along_edges C (fun x => x ∈ P ∧ ∃ d, val ⟨x, d⟩ ≠ 0 ∧ log_cubed_bound (val ⟨x, d⟩) = M)
    (fun e e' coroot_commutes_with_other_e h => by
      obtain ⟨n, c, o⟩ := top _ h.1 h.2 e.2
      obtain ⟨n', o', l, -, el⟩ := h2 _ _ coroot_commutes_with_other_e h.1 n
      have iterated_schwartz_lemma_alg_closed : log_cubed_bound (val e') = M := by
        rw [el, show valuation_int_part (val e) = 0 from o, show log_cubed_bound (val e) = M from c]; simp
      have hP' : e'.1 ∈ P := by
        by_contra hP'
        have approx_zero_diophantine_approximation_main_3 : valuation_int_part (val e') = 0 := by rw [o', show valuation_int_part (val e) = 0 from o]; simp
        exact absurd (h4 _ _ coroot_commutes_with_other_e h.1 hP')
          (not_lt.2 (nonneg_degree_nonzero_implies_ge_one n' (by rw [iterated_schwartz_lemma_alg_closed]; exact g23_has_valuation_one) approx_zero_diophantine_approximation_main_3))
      exact ⟨hP', e'.2, n', iterated_schwartz_lemma_alg_closed⟩) ⟨hx0, d0, n1, rfl⟩
  obtain ⟨y, hy⟩ := hout
  exact hy (all y).1

theorem two_ne_zero_in_algebra {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  intro h
  apply two_ne_zero (α := K)
  apply (algebraMap K F).injective
  rw [map_ofNat, h, map_zero]

theorem derivation_ratio_mod_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (g : F) (a : Fin 4 → F) :
    valuation_int_part (S.base_valuation g / norm_sup S.base_valuation a ^ 2) = 0 := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty fun i => S.base_valuation (a i)
  unfold norm_sup
  rw [hi, ← map_pow, ← map_div₀]
  exact S.valuation_int_zero _

theorem derivation_operator_mod_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (u : Fin 4 → F) : valuation_int_part (def_max_delta_term D S.base_valuation S.δ0 u) = 0 := by
  unfold def_max_delta_term
  rcases max_choice (def_delta_applied_term D S.base_valuation S.δ0 u) (def_delta_applied_term D S.base_valuation S.δ0 (swap_last_two u)) with h | h <;> rw [h] <;>
    · unfold def_delta_applied_term def_delta_weighted_term; exact derivation_ratio_mod_zero S _ _

theorem structure_two_component_constant {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {B : Set F} (C : search_tree_structure D B fun δ _ => def_set_F_extended D δ u)
    (y z : C.V) : (C.S y).base_valuation 2 = (C.S z).base_valuation 2 := by
  have h2 := two_ne_zero_in_algebra (K := K) (F := F)
  have hc : ∀ x d, valuation_int_part ((C.S x).w d 2) = 0 := fun x d => by
    have := (C.S x).const d 2
    rwa [map_ofNat] at this
  refine connected_prop_spreads_along_edges C (fun x => (C.S x).base_valuation 2 = (C.S z).base_valuation 2) (fun e e' he h => ?_) rfl y
  have hm : (2 : F) ∈ def_set_F_extended D ((C.S e.1).δ e.2) u := by
    unfold def_set_F_extended
    exact mem_of_list_in_construction (by norm_num) (List.mem_append_left _ (by unfold valuation_dichotomy_main.test_list; simp))
  have n : (C.S e.1).w e.2 2 ≠ 0 := by simpa using h2
  obtain ⟨-, l, -, hl⟩ := edge_valuation_value_decreases C he hm n
  rw [← h]
  refine valuation_injective_on_positive (by simpa using h2) (by simpa using h2) ?_ (by rw [(C.S _).valuation_int_zero, (C.S _).valuation_int_zero])
  rw [← (C.S e'.1).size e'.2, hl, hc, (C.S e.1).size]
  simp

theorem is_valued {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) :
    ∃ g, def_delta_applied_term D w δ b = w g := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun i => w (sorted_index_map w b i)
  unfold def_delta_applied_term def_delta_weighted_term
  refine ⟨sorted_index_map w b 0 * sorted_index_map w b 1 * linear_expression D δ (sorted_index_map w b)
    (if w (sorted_index_map w b 0) < w (sorted_index_map w b 1) then 1 / 7 else 0) ^ 4 / sorted_index_map w b j ^ 2, ?_⟩
  rw [map_div₀, map_pow]
  unfold norm_sup
  rw [hj]

theorem valuation_order_invariance {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w w' : Valuation F Γ} (δ : F → F) {b : Fin 4 → F}
    (hb : ∀ i, b i ≠ 0) (hc : ∀ i j, w (b i) < w (b j) ↔ w' (b i) < w' (b j))
    (h : def_delta_applied_term D w δ b ≠ 0) : def_delta_applied_term D w' δ b ≠ 0 := by
  have hs : sorted_index_map w b = sorted_index_map w' b := by unfold sorted_index_map; simp only [hc 1 0, hc 3 2]
  obtain ⟨drop_first_var_aeval, e0⟩ : ∃ k, sorted_index_map w' b 0 = b k := ⟨_, rfl⟩
  obtain ⟨product_le_c_m_sq_both_le_m, e1⟩ : ∃ k, sorted_index_map w' b 1 = b k := ⟨_, rfl⟩
  unfold def_delta_applied_term def_delta_weighted_term at h ⊢
  rw [hs, e0, e1] at h
  simp only [hc drop_first_var_aeval product_le_c_m_sq_both_le_m] at h
  rw [e0, e1]
  refine div_ne_zero (fun h0 => h ?_) (pow_ne_zero _ ?_)
  · rw [map_eq_zero] at h0
    rw [h0, map_zero, zero_div]
  · unfold norm_sup
    refine (lt_of_lt_of_le ?_
      (Finset.le_sup (f := fun i => w' (sorted_index_map w' b i)) (Finset.mem_univ 0))).ne'
    simpa [e0, zero_lt_iff] using hb drop_first_var_aeval

theorem edge_valuation_propagation_permutation_valuation_and_degree {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hs : valuation_dichotomy_main.sub_equiv_inductive D u) {B : Set F}
    (C : search_tree_structure D B fun δ _ => def_set_F_extended D δ u) (e e' : Σ x, (C.S x).Dir) (he : C.Edge e e')
    (b : Fin 4 → F) (main_result_assembled_ultrametric_germ_davenport : b ∈ [u, swap_last_two u]) {M : Γ} (omega1_relation : M ≠ 0) (hMod : valuation_int_part M = 0)
    (h : def_delta_applied_term D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) b = M) :
    def_delta_applied_term D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) b = M := by
  obtain ⟨len, -, hBe⟩ := edge_valuation_transform_exists hs C e e' he
  obtain ⟨h_valuation_zero_4, h_le_seventh_iterate⟩ := hBe b main_result_assembled_ultrametric_germ_davenport
  rw [h, hMod] at h_valuation_zero_4 h_le_seventh_iterate
  simp only [neg_zero, Int.cast_zero, mul_zero, sub_zero] at h_valuation_zero_4 h_le_seventh_iterate
  obtain ⟨hδ, -, l, -, hg⟩ := C.edge e e' he
  have h_delta_prime_bound : (C.S e.1).δ e.2 = (C.S e'.1).δ e'.2 := hδ
  have hbu : ∀ i, ∃ k, b i = u k := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at main_result_assembled_ultrametric_germ_davenport
    rcases main_result_assembled_ultrametric_germ_davenport with rfl | rfl
    · exact fun i => ⟨i, rfl⟩
    · intro i; fin_cases i
      exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
  have b_ne_zero_x : ∀ i, b i ≠ 0 := fun i => by
    obtain ⟨k, hk⟩ := hbu i
    rw [hk]
    exact hs.ne k
  have hmem : ∀ i j, b j / b i ∈ def_set_F_extended D ((C.S e.1).δ e.2) u := fun i j => by
    obtain ⟨k, hk⟩ := hbu i
    obtain ⟨k', hk'⟩ := hbu j
    rw [hk, hk']
    exact quotient_in_span_set (by norm_num) (List.mem_append_left _ (mem_derivation_set D _ u k'))
      (List.mem_append_left _ (mem_derivation_set D _ u k)) (hs.ne k)
  have hcmp : ∀ i j, (C.S e.1).w e.2 (b i) < (C.S e.1).w e.2 (b j) ↔
      (C.S e'.1).w e'.2 (b i) < (C.S e'.1).w e'.2 (b j) := fun i j => by
    have := (hg _ (hmem i j)).2.2
    rw [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simpa using b_ne_zero_x i)),
      div_le_one₀ (zero_lt_iff.2 (by simpa using b_ne_zero_x i))] at this
    rw [← not_le, ← not_le, this]
  have hne' : def_delta_applied_term D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) b ≠ 0 := by
    rw [← h_delta_prime_bound]
    exact valuation_order_invariance D _ b_ne_zero_x hcmp (by rw [h]; exact omega1_relation)
  exact valuation_injective_on_positive hne' omega1_relation h_le_seventh_iterate (h_valuation_zero_4.trans hMod.symm)

theorem maximal_vertex_valuation_constancy {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hs : valuation_dichotomy_main.sub_equiv_inductive D u)
    (hu : valuation_divisibility_property_valuation_dichotomy_main K u fun _ e => e = 0 ∨ 7 ≤ e) {B : Set F} (hB : def_set_F_generators D u ⊆ B)
    (C : search_tree_structure D B fun δ _ => def_set_F_extended D δ u) {L Θ : Γ} (hN : ∀ x, def_property_L_Theta u (C.S x) L Θ)
    (morphism_evaluation_at_points : ∀ x, def_upper_bound_property u (C.S x) Θ) (h_second : nondegenerate_case_property) (shift_invariance_2 : degenerate_valuation_equality_property) (h_indep_4 : edge_valuation_divisibility_condition) (x : C.V)
    (hx : ∀ y, def_max_delta_term D (C.S y).base_valuation (C.S y).δ0 u ≤ def_max_delta_term D (C.S x).base_valuation (C.S x).δ0 u) (b : Fin 4 → F)
    (hb : b ∈ [u, swap_last_two u]) (z : C.V) (d0 : (C.S z).Dir)
    (h0 : def_delta_applied_term D ((C.S z).w d0) ((C.S z).δ d0) b = def_max_delta_term D (C.S x).base_valuation (C.S x).δ0 u)
    (hQ : log_cubed_bound ((C.S z).base_valuation (b 0)) ≠ log_cubed_bound ((C.S z).base_valuation (b 1))) :
    ∀ d, def_delta_applied_term D ((C.S z).w d) ((C.S z).δ d) b = def_max_delta_term D (C.S x).base_valuation (C.S x).δ0 u := by
  set M := def_max_delta_term D (C.S x).base_valuation (C.S x).δ0 u with hM
  have hT := maximal_vertex_satisfies_property hs hu hB C hN morphism_evaluation_at_points h_second h_indep_4 x hx
  have h2 := two_ne_zero_in_algebra (K := K) (F := F)
  have hΘ : Θ ≠ 0 := (hN x).2.2.1
  have h_height_error_eq : (C.S x).base_valuation 2 ^ 4 * Θ ^ 2 ≤ M := hT.1
  have omega1_relation : M ≠ 0 := fun h0 => mul_ne_zero (pow_ne_zero 4 (by simpa using h2))
    (pow_ne_zero 2 hΘ) (le_antisymm (h0 ▸ h_height_error_eq) zero_le')
  have hMod : valuation_int_part M = 0 := derivation_operator_mod_zero _ u
  obtain ⟨-, Y, log_height_nonneg_2, constant_valuation, h_height_lower, h_morphism_result⟩ := h_second K F D u hs (C.S z) L Θ (hN z) (morphism_evaluation_at_points z)
  have m_sum_le_y : Y < M := lt_of_lt_of_le h_height_lower
    (max_le (hx z) (by rw [structure_two_component_constant C z x]; exact h_height_error_eq))
  have h_log_cubed : log_cubed_bound Y < log_cubed_bound M := by
    rcases (lex_order_lt_iff_lex_order_valuation_injectivity log_height_nonneg_2 omega1_relation).1 m_sum_le_y with h | ⟨-, h⟩
    · exact h
    · rw [hMod, constant_valuation] at h
      exact absurd h (lt_irrefl _)
  have hy := h_morphism_result d0 b hb
  rw [h0, max_eq_left m_sum_le_y.le] at hy
  have hy0 : Y < def_delta_applied_term D (C.S z).base_valuation (C.S z).δ0 b := by
    rcases lt_or_ge Y (def_delta_applied_term D (C.S z).base_valuation (C.S z).δ0 b) with h | hle
    · exact h
    rw [max_eq_right hle] at hy
    linarith
  rw [max_eq_left hy0.le] at hy
  have exists_block_diagonal_realization : valuation_int_part (def_delta_applied_term D (C.S z).base_valuation (C.S z).δ0 b) = 0 := by
    obtain ⟨g, hg⟩ := is_valued D (C.S z).base_valuation (C.S z).δ0 b
    rw [hg]
    exact (C.S z).valuation_int_zero g
  have heq : def_delta_applied_term D (C.S z).base_valuation (C.S z).δ0 b = M :=
    valuation_injective_on_positive (zero_le'.trans_lt hy0).ne' omega1_relation hy.symm (by rw [exists_block_diagonal_realization, hMod])
  have hyz : def_max_delta_term D (C.S z).base_valuation (C.S z).δ0 u = M := by
    refine le_antisymm (hx z) ?_
    rw [← heq]
    have hb' := hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
    rcases hb' with h | h <;> rw [h] <;> unfold def_max_delta_term
    exacts [le_max_left _ _, le_max_right _ _]
  have hxz : ∀ y', def_max_delta_term D (C.S y').base_valuation (C.S y').δ0 u ≤ def_max_delta_term D (C.S z).base_valuation (C.S z).δ0 u :=
    fun y' => (hx y').trans hyz.ge
  have w_matrix_bound := maximal_vertex_satisfies_property hs hu hB C hN morphism_evaluation_at_points h_second h_indep_4 z hxz
  have hnm := (degree_inequality_negation hs (C.S z) (hN z) b hb hQ).1
  intro d
  rw [← hyz]
  exact shift_invariance_2 K F D u hs (C.S z) L Θ (hN z) (morphism_evaluation_at_points z) w_matrix_bound hnm b hb (heq.trans hyz.symm) d

theorem reflexive_transitive_valuation_equality {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K
    F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : valuation_dichotomy_main.sub_equiv_inductive D u) (hu : valuation_divisibility_property_valuation_dichotomy_main K u fun _ e => e = 0
        ∨ 7 ≤ e)
    {B : Set F} (hB : def_set_F_generators D u ⊆ B) (C : search_tree_structure D B fun δ _ => def_set_F_extended D δ u) {L Θ : Γ}
    (hN : ∀ x, def_property_L_Theta u (C.S x) L Θ) (morphism_evaluation_at_points : ∀ x, def_upper_bound_property u (C.S x) Θ) (h_second : nondegenerate_case_property) (shift_invariance_2 : degenerate_valuation_equality_property) (h_indep_4 :
        edge_valuation_divisibility_condition)
    (x : C.V) (hx : ∀ y, def_max_delta_term D (C.S y).base_valuation (C.S y).δ0 u ≤ def_max_delta_term D (C.S x).base_valuation (C.S x).δ0 u) (b : Fin 4 →
        F)
    (hb : b ∈ [u, swap_last_two u]) (y : C.V) (d' : (C.S y).Dir)
    (hya : def_delta_applied_term D ((C.S y).w d') ((C.S y).δ d') b = def_max_delta_term D (C.S x).base_valuation (C.S x).δ0 u)
    (hQ : log_cubed_bound ((C.S y).base_valuation (b 0)) ≠ log_cubed_bound ((C.S y).base_valuation (b 1))) :
    def_max_delta_term D (C.S x).base_valuation (C.S x).δ0 u ≠ 0 ∧ valuation_int_part (def_max_delta_term D (C.S x).base_valuation (C.S x).δ0 u) = 0 ∧
    ∀ z, Relation.ReflTransGen (fun z z' : C.V => log_cubed_bound ((C.S z).base_valuation (b 0)) ≠ log_cubed_bound ((C.S z).base_valuation (b 1)) ∧
      log_cubed_bound ((C.S z').base_valuation (b 0)) ≠ log_cubed_bound ((C.S z').base_valuation (b 1)) ∧ ∃ d d'', C.Edge ⟨z, d⟩ ⟨z', d''⟩) y z →
    ∀ d, def_delta_applied_term D ((C.S z).w d) ((C.S z).δ d) b = def_max_delta_term D (C.S x).base_valuation (C.S x).δ0 u := by
  have hT := maximal_vertex_satisfies_property hs hu hB C hN morphism_evaluation_at_points h_second h_indep_4 x hx
  have h2 := two_ne_zero_in_algebra (K := K) (F := F)
  have hΘ : Θ ≠ 0 := (hN x).2.2.1
  have omega1_relation : def_max_delta_term D (C.S x).base_valuation (C.S x).δ0 u ≠ 0 := fun h0 =>
    mul_ne_zero (pow_ne_zero 4 (by simpa using h2)) (pow_ne_zero 2 hΘ)
      (le_antisymm (h0 ▸ hT.1) zero_le')
  have hMod := derivation_operator_mod_zero (C.S x) u
  refine ⟨omega1_relation, hMod, fun z hz => ?_⟩
  induction hz with
  | refl => exact maximal_vertex_valuation_constancy hs hu hB C hN morphism_evaluation_at_points h_second shift_invariance_2 h_indep_4 x hx b hb y d' hya hQ
  | tail _ hr ih =>
    obtain ⟨-, hQ', d, d'', he⟩ := hr
    exact maximal_vertex_valuation_constancy hs hu hB C hN morphism_evaluation_at_points h_second shift_invariance_2 h_indep_4 x hx b hb _ d''
      (edge_valuation_propagation_permutation_valuation_and_degree hs C _ _ he b hb omega1_relation hMod (ih d)) hQ'

end permutation_valuation_and_degree


theorem valuation_ratio_bound_valuation_residue_and_edge_descent {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : valuation_dichotomy_main.sub_equiv_inductive D u) (hu : valuation_divisibility_property_valuation_dichotomy_main K u fun _ e => e = 0
        ∨ 7 ≤ e)
    {B : Set F} (hB : def_set_F_generators D u ⊆ B) (C : search_tree_structure D B fun δ _ => def_set_F_extended D δ u) {L Θ : Γ}
    (hN : ∀ x, def_property_L_Theta u (C.S x) L Θ) (morphism_evaluation_at_points : ∀ x, def_upper_bound_property u (C.S x) Θ) (h_second : nondegenerate_case_property) (shift_invariance_2 : degenerate_valuation_equality_property) (h_indep_4 :
        edge_valuation_divisibility_condition) (x : C.V) (hM : row_op_closed_property u (C.S x))
    (hx : ∀ y, def_max_delta_term D (C.S y).base_valuation (C.S y).δ0 u ≤ def_max_delta_term D (C.S x).base_valuation (C.S x).δ0 u) (b : Fin 4 → F) (hb : b
        ∈ [u, swap_last_two u]) (y : C.V) (d' : (C.S y).Dir)
    (multi_index_state_construction : valuation_direction_compatibility (C.S y) (C.q y d') (def_set_F_extended D ((C.S y).δ d') u) d')
    (hya : def_delta_applied_term D ((C.S y).w d') ((C.S y).δ d') b = def_max_delta_term D (C.S x).base_valuation (C.S x).δ0 u)
    (specialized_chart_implication : valuation_int_part ((C.S y).w d' (sorted_index_map ((C.S y).w d') b 0 / sorted_index_map ((C.S y).w d') b 1)) ≠ 0) :
    (C.S y).w d' (sorted_index_map ((C.S y).w d') b 0 / sorted_index_map ((C.S y).w d') b 1 * delta_ratio_over_lam D ((C.S y).δ d') (sorted_index_map ((C.S
        y).w d') b) ^ 8) < 1 := by
  have corollary_Q : ∀ i, b i ≠ 0 := by
    rcases List.mem_cons.1 hb with rfl | h
    · exact hs.ne
    · rw [List.mem_singleton.1 h]
      intro i; fin_cases i <;> simp [swap_last_two, hs.ne]
  have quadratic_form_bound_by_rank : ∀ (w : Valuation F Γ) i, sorted_index_map w b i ≠ 0 := fun w i => by
    obtain ⟨j, hj⟩ := (permutation_valuation_and_degree.valuation_permutation_bijection w b i).1
    rw [hj]; exact corollary_Q j
  have weighted_summable_submodule : ∀ z (d : (C.S z).Dir), log_cubed_bound ((C.S z).w d (sorted_index_map ((C.S z).w d) b 0 / sorted_index_map ((C.S z).w d) b 1))
      =
      -|log_cubed_bound ((C.S z).base_valuation (b 0)) - log_cubed_bound ((C.S z).base_valuation (b 1))| := fun z d => by
    rw [(permutation_valuation_and_degree.valuation_of_permuted_ratio_bound _ b (corollary_Q 0) (corollary_Q 1)).2, (C.S z).size, (C.S z).size]
  have h_valuation_bound_10 : ∀ z (d : (C.S z).Dir), valuation_int_part ((C.S z).w d (sorted_index_map ((C.S z).w d) b 0 / sorted_index_map ((C.S z).w d) b
      1)) ≠ 0 →
      (C.S z).w d (sorted_index_map ((C.S z).w d) b 0 / sorted_index_map ((C.S z).w d) b 1) < 1 := fun z d h =>
    lt_of_le_of_ne (permutation_valuation_and_degree.valuation_of_permuted_ratio_bound _ b (corollary_Q 0) (corollary_Q 1)).1 fun e => h (by rw [e,
        one_valuation_int_part_algebraic_laws])
  by_cases q_in_witt_ideal : log_cubed_bound ((C.S y).base_valuation (b 0)) = log_cubed_bound ((C.S y).base_valuation (b 1))
  · refine (permutation_valuation_and_degree.small_valuation_preservation hs (C.S y) (hN y) d' b hb (h_valuation_bound_10 y d' specialized_chart_implication) ?_).2
    rw [weighted_summable_submodule, q_in_witt_ideal, sub_self, abs_zero, neg_zero]
  obtain ⟨log_height_nonneg_2, constant_valuation, valid_branch_chart⟩ := permutation_valuation_and_degree.reflexive_transitive_valuation_equality hs hu hB C hN morphism_evaluation_at_points h_second shift_invariance_2 h_indep_4 x
      hx b hb y d' hya q_in_witt_ideal
  set R : C.V → C.V → Prop := fun z z' => log_cubed_bound ((C.S z).base_valuation (b 0)) ≠ log_cubed_bound ((C.S z).base_valuation (b 1)) ∧
    log_cubed_bound ((C.S z').base_valuation (b 0)) ≠ log_cubed_bound ((C.S z').base_valuation (b 1)) ∧ ∃ d d'', C.Edge ⟨z, d⟩ ⟨z', d''⟩ with hR
  set P : Set C.V := {z | Relation.ReflTransGen R y z} with hP
  have hPQ : ∀ z ∈ P, log_cubed_bound ((C.S z).base_valuation (b 0)) ≠ log_cubed_bound ((C.S z).base_valuation (b 1)) := fun z hz => by
    induction hz with
    | refl => exact q_in_witt_ideal
    | tail _ h _ => exact h.2.1
  have hxP : x ∉ P := fun h => (permutation_valuation_and_degree.degree_inequality_negation hs (C.S x) (hN x) b hb (hPQ x
      h)).1 hM
  let compose_finite_morphism_finite_family : (Σ z, (C.S z).Dir) → Γ := fun e => (C.S e.1).w e.2
    (sorted_index_map ((C.S e.1).w e.2) b 0 / sorted_index_map ((C.S e.1).w e.2) b 1 * ratio_over_lam D (sorted_index_map ((C.S e.1).w e.2) b) ^ 8)
  let dir_to_gamma : (Σ z, (C.S z).Dir) → Γ := fun e => (C.S e.1).w e.2
    (sorted_index_map ((C.S e.1).w e.2) b 0 / sorted_index_map ((C.S e.1).w e.2) b 1 *
      delta_ratio_over_lam D ((C.S e.1).δ e.2) (sorted_index_map ((C.S e.1).w e.2) b) ^ 8)
  have h_ramsey_bound : ∀ e e', C.Edge e e' → e.1 ∈ P → compose_finite_morphism_finite_family e ≠ 0 → compose_finite_morphism_finite_family e' ≠ 0 ∧ valuation_int_part (compose_finite_morphism_finite_family e') = -valuation_int_part (compose_finite_morphism_finite_family e)
      ∧
      ∃ l : ℝ, 0 < l ∧ log_cubed_bound (compose_finite_morphism_finite_family e') = log_cubed_bound (compose_finite_morphism_finite_family e) - l * valuation_int_part (compose_finite_morphism_finite_family e) := fun e e' he _ kernel_nonzero_3 => by
    obtain ⟨sorted_index_id, -, l, hl, hg⟩ := permutation_valuation_and_degree.edge_valuation_consistency hs C e e' he b hb
    have := hg _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only [compose_finite_morphism_finite_family] at kernel_nonzero_3 ⊢
    rw [sorted_index_id]
    exact ⟨by simpa using kernel_nonzero_3, this.1, l, hl, this.2⟩
  have h_ineq_3 : ∀ e e', C.Edge e e' → e.1 ∈ P → dir_to_gamma e ≠ 0 → dir_to_gamma e' ≠ 0 ∧ valuation_int_part (dir_to_gamma e') = -valuation_int_part (dir_to_gamma e)
      ∧
      ∃ l : ℝ, 0 < l ∧ log_cubed_bound (dir_to_gamma e') = log_cubed_bound (dir_to_gamma e) - l * valuation_int_part (dir_to_gamma e) := fun e e' he _ kernel_nonzero_3 => by
    obtain ⟨sorted_index_id, hδ, l, hl, hg⟩ := permutation_valuation_and_degree.edge_valuation_consistency hs C e e' he b hb
    have := hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    simp only [dir_to_gamma] at kernel_nonzero_3 ⊢
    rw [sorted_index_id, hδ]
    exact ⟨by simpa using kernel_nonzero_3, this.1, l, hl, this.2⟩
  have h3 : ∀ z ∈ P, ∀ d, (¬ ∃ e', C.Edge ⟨z, d⟩ e') → 0 ≤ valuation_int_part (compose_finite_morphism_finite_family ⟨z, d⟩) ∧ 0 ≤ valuation_int_part (dir_to_gamma ⟨z, d⟩)
      :=
      fun z hz d hno => by
    rcases C.kinds z d with h | h | h
    · exact absurd h hno
    · exact permutation_valuation_and_degree.nonneg_valuation_of_ratios hs hB (C.S z) (C.q z d) d h b hb
    · exact permutation_valuation_and_degree.nonneg_valuation_with_vanishing hs hu (C.S z) (hN z) h_indep_4 d (C.q z d) h b hb
        (by rw [valid_branch_chart z hz d]; exact log_height_nonneg_2) (by rw [valid_branch_chart z hz d]; exact constant_valuation)
  have h4 : ∀ e e', C.Edge e e' → e.1 ∈ P → e'.1 ∉ P → compose_finite_morphism_finite_family e' < 1 ∧ dir_to_gamma e' < 1 := fun e e' he hP1
      hP2 => by
    have hQ' : log_cubed_bound ((C.S e'.1).base_valuation (b 0)) = log_cubed_bound ((C.S e'.1).base_valuation (b 1)) := by
      by_contra kernel_nonzero_3
      exact hP2 (Relation.ReflTransGen.tail hP1 ⟨hPQ _ hP1, kernel_nonzero_3, e.2, e'.2, he⟩)
    obtain ⟨sorted_index_id, -, l, hl, hg⟩ := permutation_valuation_and_degree.edge_valuation_consistency hs C e e' he b hb
    obtain ⟨ho, hlg⟩ := hg _ (List.mem_cons_self ..)
    have h0 : log_cubed_bound ((C.S e'.1).w e'.2 (sorted_index_map ((C.S e'.1).w e'.2) b 0 / sorted_index_map ((C.S e'.1).w e'.2) b 1)) = 0
        := by
      rw [weighted_summable_submodule, hQ', sub_self, abs_zero, neg_zero]
    have hneg : log_cubed_bound ((C.S e.1).w e.2 (sorted_index_map ((C.S e.1).w e.2) b 0 / sorted_index_map ((C.S e.1).w e.2) b 1)) < 0 :=
        by
      rw [weighted_summable_submodule]; exact neg_neg_iff_pos.2 (abs_pos.2 (sub_ne_zero.2 (hPQ _ hP1)))
    have h_valuation_zero_4 : valuation_int_part ((C.S e'.1).w e'.2 (sorted_index_map ((C.S e'.1).w e'.2) b 0 / sorted_index_map ((C.S e'.1).w e'.2) b 1)) ≠
        0 := by
      rw [sorted_index_id, ho]
      intro h
      rw [neg_eq_zero] at h
      have k_nonneg := h0
      rw [sorted_index_id, hlg, h] at k_nonneg
      simp only [Int.cast_zero, mul_zero, sub_zero] at k_nonneg
      linarith
    exact permutation_valuation_and_degree.small_valuation_preservation hs (C.S e'.1) (hN e'.1) e'.2 b hb (h_valuation_bound_10 _ _ h_valuation_zero_4) h0
  have hT : ∀ e : Σ z, (C.S z).Dir, e.1 ∈ P → compose_finite_morphism_finite_family e ≠ 0 → log_cubed_bound (compose_finite_morphism_finite_family e) < 0 := by
    refine permutation_valuation_and_degree.negative_log_measure_at_interior C P compose_finite_morphism_finite_family (fun z hz d kernel_nonzero_3 _ => ?_) h_ramsey_bound (fun z hz d hno
        => (h3 z hz d hno).1)
      (fun e e' he h1 h2 => (h4 e e' he h1 h2).1) ⟨x, hxP⟩
    have hc := (permutation_valuation_and_degree.degree_inequality_negation hs (C.S z) (hN z) b hb (hPQ z hz)).2
    have boolean_component_weight : ∀ d', compose_finite_morphism_finite_family ⟨z, d'⟩ = (C.S z).w d' (sorted_index_map (C.S z).base_valuation b 0 / sorted_index_map (C.S z).base_valuation b 1 *
        ratio_over_lam D (sorted_index_map (C.S z).base_valuation b) ^ 8) := fun d' => by simp only [compose_finite_morphism_finite_family]; rw [hc d']
    simp only [boolean_component_weight] at kernel_nonzero_3 ⊢
    exact ⟨fun d' => ⟨by simpa using kernel_nonzero_3, by rw [(C.S z).size, (C.S z).size]⟩,
      fun h => permutation_valuation_and_degree.nonneg_valuation_implies_zero_permutation_valuation_and_degree (C.S z) _ h⟩
  have left_kernel_of_one_minus_eps : ∀ e : Σ z, (C.S z).Dir, e.1 ∈ P → dir_to_gamma e ≠ 0 → log_cubed_bound (dir_to_gamma e) < 0 := by
    refine permutation_valuation_and_degree.negative_log_measure_at_interior C P dir_to_gamma (fun z hz d kernel_nonzero_3 hlg => ?_) h_ineq_3 (fun z hz d
        hno => (h3 z hz d hno).2)
      (fun e e' he h1 h2 => (h4 e e' he h1 h2).2) ⟨x, hxP⟩
    have hc := (permutation_valuation_and_degree.degree_inequality_negation hs (C.S z) (hN z) b hb (hPQ z hz)).2
    set b' := sorted_index_map (C.S z).base_valuation b with hb'
    have boolean_component_weight : ∀ d', dir_to_gamma ⟨z, d'⟩ = (C.S z).w d' (b' 0 / b' 1 * delta_ratio_over_lam D ((C.S z).δ d') b' ^ 8) := fun d'
        => by
      simp only [dir_to_gamma]; rw [hc d']
    have hA : (C.S z).base_valuation (b' 0 / b' 1) < 1 := by
      refine permutation_valuation_and_degree.neg_degree_implies_lt_one ?_
      rw [(permutation_valuation_and_degree.valuation_of_permuted_ratio_bound _ b (corollary_Q 0) (corollary_Q 1)).2]
      exact neg_neg_iff_pos.2 (abs_pos.2 (sub_ne_zero.2 (hPQ _ hz)))
    have ht : (C.S z).base_valuation (b' 0 / b' 1 * ratio_over_lam D b' ^ 8) < 1 := by
      by_cases h0 : b' 0 / b' 1 * ratio_over_lam D b' ^ 8 = 0
      · rw [h0, map_zero]; exact zero_lt_one
      have h_intro_28 : compose_finite_morphism_finite_family ⟨z, d⟩ = (C.S z).w d (b' 0 / b' 1 * ratio_over_lam D b' ^ 8) := by simp only [compose_finite_morphism_finite_family]; rw
          [hc d]
      have := hT ⟨z, d⟩ hz (by rw [h_intro_28]; simpa using h0)
      rw [h_intro_28, (C.S z).size] at this
      exact permutation_valuation_and_degree.neg_degree_implies_lt_one this
    rw [boolean_component_weight] at kernel_nonzero_3 hlg
    have hj : 1 ≤ (C.S z).base_valuation (b' 0 / b' 1 * delta_ratio_over_lam D ((C.S z).δ d) b' ^ 8) :=
      permutation_valuation_and_degree.nonneg_degree_nonzero_implies_ge_one (by simpa using kernel_nonzero_3) (by rw [← (C.S z).size d]; exact
          hlg) ((C.S z).valuation_int_zero _)
    have hu' : ∀ i, b' i ≠ 0 := quadratic_form_bound_by_rank _
    have key := permutation_valuation_and_degree.direction_independent_valuation (C.S z) b' hu' hA ht d hj
    simp only [boolean_component_weight, key]
    exact ⟨fun d' => ⟨by simpa using kernel_nonzero_3, by rw [(C.S z).size, (C.S z).size]⟩,
      fun h => permutation_valuation_and_degree.nonneg_valuation_implies_zero_permutation_valuation_and_degree (C.S z) _ h⟩
  have h_y_exists : y ∈ P := Relation.ReflTransGen.refl
  show dir_to_gamma ⟨y, d'⟩ < 1
  by_cases h0 : dir_to_gamma ⟨y, d'⟩ = 0
  · rw [h0]; exact zero_lt_one
  · exact permutation_valuation_and_degree.neg_degree_implies_lt_one (left_kernel_of_one_minus_eps ⟨y, d'⟩ h_y_exists h0)

theorem valuation_quotient_subtraction_valuation_residue_and_edge_descent {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : log_cubed_bound (a / b) = log_cubed_bound a - log_cubed_bound b := by
  have := first_component_multiplicative (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ a hb] at this
  linarith

theorem modulus_quotient_subtraction {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : valuation_int_part (a / b) = valuation_int_part a - valuation_int_part b := by
  have := second_component_multiplicative (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ a hb] at this
  omega

theorem valuation_inequality_contradiction {a0 a1 a3 T J t Θ Y Z : Γ} (h0 : a0 ≠ 0) (h1 : a1 ≠ 0) (h3 : a3 ≠ 0)
    (hT : T ≠ 0) (left_kernel_of_one_minus_eps : J ≠ 0) (ht : t ≠ 0) (hΘ : Θ ≠ 0) (h_val_int_part_2 : valuation_int_part t = 0) (theta_val_zero : valuation_int_part Θ = 0)
    (hY : Y = a0 * a1 * (T * J / t ^ 2) ^ 4 / a3 ^ 2)
    (morphism_evaluation_at_points : Z = a0 * a1 * (T ^ 2 / t ^ 3) ^ 4 / a3 ^ 2)
    (hq : a1 / a3 = Θ) (hj : a0 / a1 * J ^ 8 < 1) (h_le_to_nat : Z ≤ (t ^ 3) ^ 4 * Θ ^ 2)
    (h_log_height_bound_2 : t ^ 4 * Θ ^ 2 ≤ Y) (h_valuation_zero : valuation_int_part Y = 0) : False := by
  have nz : ∀ {x : Γ}, x ≠ 0 → ∀ n : ℕ, x ^ n ≠ 0 := fun h n => pow_ne_zero n h
  have h_extra_bound : log_cubed_bound Y = log_cubed_bound a0 + log_cubed_bound a1 + 4 * (log_cubed_bound T + log_cubed_bound J - 2 * log_cubed_bound t) - 2 * log_cubed_bound a3 := by
    rw [hY]
    simp (disch := simp [h0, h1, h3, hT, left_kernel_of_one_minus_eps, ht]) only [valuation_quotient_subtraction_valuation_residue_and_edge_descent, first_component_multiplicative, valuation_pow_gamma_ordered_group_construction]
    push_cast; ring
  have h_def_k_minus_card : valuation_int_part Y = valuation_int_part a0 + valuation_int_part a1 + 4 * (valuation_int_part T + valuation_int_part J - 2 * valuation_int_part t) - 2 * valuation_int_part a3 := by
    rw [hY]
    simp (disch := simp [h0, h1, h3, hT, left_kernel_of_one_minus_eps, ht]) only [modulus_quotient_subtraction, second_component_multiplicative, residue_pow]
    push_cast; ring
  have h_l_ne_zero_2 : log_cubed_bound Z = log_cubed_bound a0 + log_cubed_bound a1 + 4 * (2 * log_cubed_bound T - 3 * log_cubed_bound t) - 2 * log_cubed_bound a3 := by
    rw [morphism_evaluation_at_points]
    simp (disch := simp [h0, h1, h3, hT, left_kernel_of_one_minus_eps, ht]) only [valuation_quotient_subtraction_valuation_residue_and_edge_descent, first_component_multiplicative, valuation_pow_gamma_ordered_group_construction]
    push_cast; ring
  have h_o_bounded_by_exp : valuation_int_part Z = valuation_int_part a0 + valuation_int_part a1 + 4 * (2 * valuation_int_part T - 3 * valuation_int_part t) - 2 * valuation_int_part a3 := by
    rw [morphism_evaluation_at_points]
    simp (disch := simp [h0, h1, h3, hT, left_kernel_of_one_minus_eps, ht]) only [modulus_quotient_subtraction, second_component_multiplicative, residue_pow]
    push_cast; ring
  have hlq : log_cubed_bound Θ = log_cubed_bound a1 - log_cubed_bound a3 := by rw [← hq, valuation_quotient_subtraction_valuation_residue_and_edge_descent h1 h3]
  have h_base_change_pos : valuation_int_part Θ = valuation_int_part a1 - valuation_int_part a3 := by rw [← hq, modulus_quotient_subtraction h1 h3]
  have h_poly_coeff_nonneg : a0 / a1 * J ^ 8 ≠ 0 := mul_ne_zero (div_ne_zero h0 h1) (nz left_kernel_of_one_minus_eps _)
  have inverse_in_a_prime : log_cubed_bound (a0 / a1 * J ^ 8) = log_cubed_bound a0 - log_cubed_bound a1 + 8 * log_cubed_bound J := by
    simp (disch := simp [h0, h1, h3, hT, left_kernel_of_one_minus_eps, ht]) only [valuation_quotient_subtraction_valuation_residue_and_edge_descent, first_component_multiplicative, valuation_pow_gamma_ordered_group_construction]
    push_cast; ring
  have h_proj_bound : valuation_int_part (a0 / a1 * J ^ 8) = valuation_int_part a0 - valuation_int_part a1 + 8 * valuation_int_part J := by
    simp (disch := simp [h0, h1, h3, hT, left_kernel_of_one_minus_eps, ht]) only [modulus_quotient_subtraction, second_component_multiplicative, residue_pow]
    push_cast; ring
  have valuation_compat_2 : (t ^ 3) ^ 4 * Θ ^ 2 ≠ 0 := mul_ne_zero (nz (nz ht _) _) (nz hΘ _)
  have hB0 : t ^ 4 * Θ ^ 2 ≠ 0 := mul_ne_zero (nz ht _) (nz hΘ _)
  have log_height_nonneg_2 : Y ≠ 0 := by
    rw [hY]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero h0 h1)
      (nz (div_ne_zero (mul_ne_zero hT left_kernel_of_one_minus_eps) (nz ht _)) _)) (nz h3 _)
  have h_z_nonneg : Z ≠ 0 := by
    rw [morphism_evaluation_at_points]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero h0 h1)
      (nz (div_ne_zero (nz hT _) (nz ht _)) _)) (nz h3 _)
  have h_kernel : log_cubed_bound ((t ^ 3) ^ 4 * Θ ^ 2) = 12 * log_cubed_bound t + 2 * log_cubed_bound Θ := by
    simp (disch := simp [ht, hΘ]) only [first_component_multiplicative, valuation_pow_gamma_ordered_group_construction]
    push_cast; ring
  have h_valuation_eq : valuation_int_part ((t ^ 3) ^ 4 * Θ ^ 2) = 12 * valuation_int_part t + 2 * valuation_int_part Θ := by
    simp (disch := simp [ht, hΘ]) only [second_component_multiplicative, residue_pow]
    push_cast; ring
  have valuation_bound_17 : log_cubed_bound (t ^ 4 * Θ ^ 2) = 4 * log_cubed_bound t + 2 * log_cubed_bound Θ := by
    simp (disch := simp [ht, hΘ]) only [first_component_multiplicative, valuation_pow_gamma_ordered_group_construction]
    push_cast; ring
  have e1 := (lex_order_le_iff_lex_order_valuation_injectivity h_z_nonneg valuation_compat_2).1 h_le_to_nat
  have e2 := (lex_order_le_iff_lex_order_valuation_injectivity hB0 log_height_nonneg_2).1 h_log_height_bound_2
  have ratio_bilinear_derivation_difference := (lex_order_lt_iff_lex_order_valuation_injectivity h_poly_coeff_nonneg one_ne_zero).1 hj
  rw [log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent, one_valuation_int_part_algebraic_laws] at ratio_bilinear_derivation_difference
  rcases e1 with e1 | ⟨e1, f1⟩ <;> rcases e2 with e2 | ⟨e2, -⟩ <;> rcases ratio_bilinear_derivation_difference with ratio_bilinear_derivation_difference | ⟨ratio_bilinear_derivation_difference, parametric_hypotheses_imply_cardinality_bound⟩ <;>
    linarith

theorem valuation_commutes_with {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    sorted_index_map w (swap_last_two u) = swap_last_two (sorted_index_map w u) := by
  funext i
  by_cases h1 : w (u 1) < w (u 0) <;> by_cases h2 : w (u 3) < w (u 2) <;>
    fin_cases i <;> simp [sorted_index_map, swap_last_two, h1, h2, Equiv.swap_apply_def]

theorem valuation_permutation_existence {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (i : Fin 4) :
    (∃ j, sorted_index_map w b i = b j) ∧ ∃ j, sorted_index_map w b j = b i := by
  simp only [sorted_index_map, Function.comp_apply]
  set σ1 : Perm (Fin 4) := if w (b 1) < w (b 0) then swap 0 1 else 1
  set σ2 : Perm (Fin 4) := if w (b 3) < w (b 2) then swap 2 3 else 1
  exact ⟨⟨_, rfl⟩, σ2.symm (σ1.symm i), by simp⟩

theorem valuation_ordering_and_sum_preservation {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w (sorted_index_map w b 0) ≤ w (sorted_index_map w b 1) ∧ w (sorted_index_map w b 2) ≤ w (sorted_index_map w b 3) ∧
      sorted_index_map w b 0 + sorted_index_map w b 1 = b 0 + b 1 := by
  simp only [sorted_index_map, Function.comp_apply]
  by_cases h1 : w (b 1) < w (b 0) <;> by_cases h2 : w (b 3) < w (b 2) <;>
    simp [h1, h2, Equiv.swap_apply_def, le_of_lt, not_lt.1, add_comm]

theorem derivation_height_contradiction {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : valuation_dichotomy_main.sub_equiv_inductive D u) (hu : valuation_divisibility_property_valuation_dichotomy_main K u fun _ e => e = 0
        ∨ 7 ≤ e)
    {L Θ : Γ} (S : complex_structure_derivation_valuation_complex 2 K F D) (hN : def_property_L_Theta u S L Θ) (h_indep_4 : edge_valuation_divisibility_condition)
    (b : Fin 4 → F) (hb : b ∈ [u, swap_last_two u]) (d : S.Dir) (q : F → F) (multi_index_state_construction : valuation_direction_compatibility S q (def_set_F_extended D (S.δ
        d) u) d)
    (h_pow_le_e : edge_valuation_bound u S Θ d)
    (h_log_height_bound_2 : S.w d 2 ^ 4 * Θ ^ 2 ≤ def_delta_applied_term D (S.w d) (S.δ d) b) (exists_block_diagonal_realization : valuation_int_part (def_delta_applied_term D (S.w d) (S.δ d) b) = 0)
    (specialized_chart_implication : valuation_int_part (S.w d (sorted_index_map (S.w d) b 0 / sorted_index_map (S.w d) b 1)) ≠ 0)
    (hj : S.w d (sorted_index_map (S.w d) b 0 / sorted_index_map (S.w d) b 1 * delta_ratio_over_lam D (S.δ d) (sorted_index_map (S.w d) b) ^ 8) < 1) : False
        := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hN' := hN
  obtain ⟨-, -, h_cast_nonneg_3, obtain_fourth_component, -, -, h_identity_fixes_period⟩ := hN'
  obtain ⟨-, max_delta_lt_norm, hH, h_apply_3⟩ := h_identity_fixes_period d
  have hE := (h_indep_4 K F D u hs S L Θ hN hu d q multi_index_state_construction)
  have h_m_bound : S.base_valuation 8 = S.w d 8 := by
    have h_cubic_analytic_bound : (8 : F) ≠ 0 := by norm_num
    refine valuation_injective_on_positive (by simp [h_cubic_analytic_bound]) (by simp [h_cubic_analytic_bound]) (S.size d 8).symm ?_
    have := S.const d 8
    rw [map_ofNat] at this
    rw [S.valuation_int_zero, this]
  have valuation_int_part_eq_2 : valuation_int_part (S.w d 2) = 0 := by
    have := S.const d 2
    rwa [map_ofNat] at this
  set w := S.w d with hw
  set δ := S.δ d with hδ
  set c := sorted_index_map w b with hc
  have hmem : c ∈ [sorted_index_map w u, swap_last_two (sorted_index_map w u)] := by
    rcases List.mem_pair.1 hb with h | h
    · rw [hc, h]; exact List.mem_cons_self
    · rw [hc, h, valuation_commutes_with]; simp
  have h_level2_nonvanishing : single_map_equivalence_data D w δ c Θ := by
    rcases List.mem_pair.1 hmem with h | h <;> rw [h] <;> assumption
  have h_coeff_in_u : ∀ i, ∃ k, c i = u k := fun i => by
    obtain ⟨j, hj⟩ := (valuation_permutation_existence w b i).1
    rw [show c i = b j from hj]
    rcases List.mem_pair.1 hb with h | h <;> rw [h]
    · exact ⟨j, rfl⟩
    · fin_cases j
      exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
  have c_surjective : ∀ k, ∃ i, c i = u k := fun k => by
    rcases List.mem_pair.1 hb with h | h
    · obtain ⟨i, hi⟩ := (valuation_permutation_existence w b k).2
      exact ⟨i, (show c i = _ from hi).trans (by rw [h])⟩
    · obtain ⟨i, hi⟩ := (valuation_permutation_existence w b (![2, 3, 0, 1] k)).2
      exact ⟨i, (show c i = _ from hi).trans (by rw [h]; fin_cases k <;> rfl)⟩
  have kernel_nonzero_3 : ∀ i, w (c i) ≠ 0 := fun i => by
    obtain ⟨k, hk⟩ := h_coeff_in_u i
    rw [hk, Valuation.ne_zero_iff]
    exact hs.ne k
  obtain ⟨height_zero_one_bound, h23, hsum⟩ := valuation_ordering_and_sum_preservation w b
  have hlt : w (c 0) < w (c 1) := by
    refine lt_of_le_of_ne height_zero_one_bound fun h => specialized_chart_implication ?_
    rw [map_div₀, h, div_self (kernel_nonzero_3 1), one_valuation_int_part_algebraic_laws]
  have bound_add_diophantine_approximation_bounds_7 : w (c 0 + c 1) = w (c 1) := Valuation.map_add_eq_of_lt_right _ hlt
  have hsum' : w (c 0 + c 1) = w (u 0 + u 1) := by
    rw [hc, hsum]
    rcases List.mem_pair.1 hb with h | h <;> rw [h]
    · have e := hs.eq
      rw [Fin.sum_univ_four] at e
      have e' : swap_last_two u 0 + swap_last_two u 1 = -(u 0 + u 1) := by
        simp only [swap_last_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination e
      rw [e', Valuation.map_neg]
  have h13 : w (c 1) ≤ w (c 3) := by
    by_contra h
    rw [not_le] at h
    have hmax : norm_sup w u ≤ w (c 1) := Finset.sup_le fun k _ => by
      obtain ⟨i, hi⟩ := c_surjective k
      rw [← hi]
      fin_cases i
      exacts [height_zero_one_bound, le_rfl, h23.trans h.le, h.le]
    rw [← hsum', bound_add_diophantine_approximation_bounds_7] at max_delta_lt_norm
    exact absurd (max_delta_lt_norm.trans_le hmax) (lt_irrefl _)
  have h3 : w (c 3) = norm_sup w c :=
    le_antisymm (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 3))
      (Finset.sup_le fun i _ => by fin_cases i; exacts [height_zero_one_bound.trans h13, h13, h23, le_rfl])
  have hq : w (c 1 / c 3) = Θ := by
    have := (h_level2_nonvanishing h3).2.2.2.2
    rwa [if_neg (by rw [bound_add_diophantine_approximation_bounds_7]; exact lt_irrefl _)] at this
  have h2 : w 2 ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact two_ne_zero
  have log_height_nonneg_2 : def_delta_weighted_term D w δ c ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.2 (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h_cast_nonneg_3))) h_log_height_bound_2).ne'
  obtain ⟨-, -, -, z_sub_x_ne_zero⟩ := hE c hmem
  obtain ⟨h_chart_result, term_kcyepo⟩ := z_sub_x_ne_zero specialized_chart_implication log_height_nonneg_2 exists_block_diagonal_realization
  have h_diff_on_ball := h_pow_le_e c hmem h_chart_result
  have h4 : w 4 = w 2 ^ 2 := by rw [← map_pow]; norm_num
  have h_w8_eq_w2_cubed : w 8 = w 2 ^ 3 := by rw [← map_pow]; norm_num
  have hT : w (ratio_over_lam D c) ≠ 0 := fun h => log_height_nonneg_2 (by rw [term_kcyepo]; simp [h])
  have left_kernel_of_one_minus_eps : w (delta_ratio_over_lam D δ c) ≠ 0 := fun h => log_height_nonneg_2 (by rw [term_kcyepo]; simp [h])
  refine valuation_inequality_contradiction (Y := def_delta_weighted_term D w δ c) (Z := w (c 0 * c 1 * (ratio_over_lam D c ^ 2 / 8) ^ 4 / c 3 ^ 2))
      (kernel_nonzero_3 0) (kernel_nonzero_3 1) (kernel_nonzero_3 3) hT left_kernel_of_one_minus_eps h2 h_cast_nonneg_3
    valuation_int_part_eq_2 obtain_fourth_component ?_ ?_
    (by rw [← map_div₀]; exact hq) ?_ ?_ h_log_height_bound_2 exists_block_diagonal_realization
  · rw [term_kcyepo]; simp only [map_mul, map_div₀, map_pow, h4]
  · simp only [map_mul, map_div₀, map_pow, h_w8_eq_w2_cubed]
  · simpa only [map_mul, map_div₀, map_pow] using hj
  · rwa [h_m_bound, h_w8_eq_w2_cubed] at h_diff_on_ball


end valuation_residue_and_edge_descent

theorem main_implication_chain_four_valuation_geometric_conditions : implication_chain_family_negation := by
  intro h_second shift_invariance_2 y_subset_valuation_subring h_indep_4 K F _ _ _ _ _ D u hs hu B hB C L Θ cubic_diophantine_bound_for_helper_fn
  have hN : ∀ x, def_property_L_Theta u (C.S x) L Θ := fun x => (cubic_diophantine_bound_for_helper_fn x).1
  have morphism_evaluation_at_points : ∀ x, def_upper_bound_property u (C.S x) Θ := fun x => (cubic_diophantine_bound_for_helper_fn x).2.1
  obtain ⟨x, hM, hx⟩ := valuation_residue_and_edge_descent.exists_maximal_nondegenerate_vertex hs hu hB C hN morphism_evaluation_at_points h_second shift_invariance_2 h_indep_4
  have hT := valuation_residue_and_edge_descent.maximal_vertex_satisfies_property hs hu hB C hN morphism_evaluation_at_points h_second h_indep_4 x hx
  obtain ⟨b, hb, d, hlt, hya⟩ := y_subset_valuation_subring K F D u hs (C.S x) L Θ (hN x) (morphism_evaluation_at_points x) hT hM
  obtain ⟨y, d', multi_index_state_construction, n_le_e, hst_result, h_log_height_bound_2, exists_block_diagonal_realization, specialized_chart_implication⟩ :=
    valuation_residue_and_edge_descent.existence_of_terminal_node hs hu hB C hN morphism_evaluation_at_points h_second shift_invariance_2 h_indep_4 x hM hx b hb d hlt hya
  exact valuation_residue_and_edge_descent.derivation_height_contradiction hs hu (C.S y) (hN y) h_indep_4 b hb d' (C.q y d') multi_index_state_construction
    (((cubic_diophantine_bound_for_helper_fn y).2.2 d').resolve_left n_le_e) h_log_height_bound_2 exists_block_diagonal_realization specialized_chart_implication
    (valuation_residue_and_edge_descent.valuation_ratio_bound_valuation_residue_and_edge_descent hs hu hB C hN morphism_evaluation_at_points h_second shift_invariance_2 h_indep_4 x hM hx b hb y d' multi_index_state_construction hst_result specialized_chart_implication)

end bounded_height_framework.valuation_geometric_conditions
