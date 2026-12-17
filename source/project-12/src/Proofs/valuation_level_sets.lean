import Proofs.valuation_min_dichotomy

namespace bounded_height_framework.valuation_dichotomy_main
open bounded_height_framework.derivation_valuation_complex Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem sublist_monotone {N M : ℕ} (h : N ≤ M) {L : List F} {g : F} : g ∈ bounded_integer_span_derivation_valuation_complex N L → g ∈ bounded_integer_span_derivation_valuation_complex M L :=
  fun ⟨e, he, hg⟩ => ⟨e, fun i => (he i).trans (by exact_mod_cast h), hg⟩
theorem membership_closed_under_inverse {N : ℕ} {L : List F} {g : F} : g ∈ bounded_integer_span_derivation_valuation_complex N L → g⁻¹ ∈ bounded_integer_span_derivation_valuation_complex N L := by
  rintro ⟨e, he, rfl⟩
  exact ⟨-e, fun i => by simpa using he i, by simp [Finset.prod_inv_distrib]⟩
theorem membership_power_in_scaled_level {N : ℕ} {L : List F} {g : F} (n : ℕ) : g ∈ bounded_integer_span_derivation_valuation_complex N L → g ^ n ∈ bounded_integer_span_derivation_valuation_complex (N * n) L := by
  rintro ⟨e, he, rfl⟩
  refine ⟨fun i => e i * n, fun i => ?_, by simp only [← Finset.prod_pow, zpow_mul, zpow_natCast]⟩
  rw [abs_mul, Nat.abs_cast]; push_cast; gcongr; exact he i
theorem mem_mul_of_mem_levels {N M : ℕ} {L : List F} {g h : F} (permuted_u_nonzero : g ≠ 0) :
    g ∈ bounded_integer_span_derivation_valuation_complex N L → h ∈ bounded_integer_span_derivation_valuation_complex M L → g * h ∈ bounded_integer_span_derivation_valuation_complex (N + M) L := by
  rintro ⟨e, he, rfl⟩ ⟨f, hf, rfl⟩
  refine ⟨e + f, fun i => (abs_add_le _ _).trans (by push_cast; exact add_le_add (he i) (hf i)), ?_⟩
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases eq_or_ne (L.get i) 0 with z | n
  · have : e i = 0 := by
      by_contra c; exact Finset.prod_ne_zero_iff.1 permuted_u_nonzero i (Finset.mem_univ i) (by rw [z, zero_zpow _ c])
    simp [this]
  · exact (zpow_add₀ n _ _).symm

theorem ratio_in_span_of_derivatives (δ : F → F) (u : Fin 4 → F) (i j : Fin 4) : derivative_ratio_valuation_dichotomy_main D (u i / u j) ∈ test_list D δ u := by
  unfold test_list
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_finRange i,
    List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨j, rfl⟩))⟩))

noncomputable def pp_element (D : Derivation K F F) (u : Fin 4 → F) (i j n : Fin 4) : F :=
  (u n)⁻¹ ^ 2 * (u i * (u j * derivative_ratio_valuation_dichotomy_main D (u i / u j) ^ 7))
theorem valuation_of_pp_element {w : Valuation F Γ} {u : Fin 4 → F} {n : Fin 4} (h : w (u n) = norm_sup w u) (i j : Fin 4) :
    pp D w u i j = w (pp_element D u i j n) := by
  unfold pp pp_element
  rw [← h, ← map_pow, ← map_div₀]; congr 1; ring
theorem pp_element_in_level_set (δ : F → F) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (i j n : Fin 4) :
    pp_element D u i j n ∈ bounded_integer_span_derivation_valuation_complex 11 (test_list D δ u) :=
  have m := fun i => mem_of_list_in_construction one_pos (mem_derivation_set D δ u i)
  mem_mul_of_mem_levels (N := 1 * 2) (M := 1 + (1 + 1 * 7)) (by simp [hu]) (membership_power_in_scaled_level 2 (membership_closed_under_inverse (m n)))
    (mem_mul_of_mem_levels (hu i) (m i) (mem_mul_of_mem_levels (hu j) (m j) (membership_power_in_scaled_level 7 (mem_of_list_in_construction one_pos (ratio_in_span_of_derivatives δ u i j)))))
theorem pp_bounded_by_f (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) : pp D w u i j ≤ pair_sup D w u :=
  Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
theorem exists_minimizing_pp_element {u : Fin 4 → F} (s : sub_equiv_inductive D u) (w : Valuation F Γ) : ∃ i j n, w (u n) = norm_sup w u ∧
    pair_sup D w u = w (pp_element D u i j n) ∧ pp_element D u i j n ≠ 0 := by
  obtain ⟨n, hn⟩ := valuation_min_exists_fin4 w u
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2
  have e : pair_sup D w u = w (pp_element D u c.1 c.2 n) := hc.trans (valuation_of_pp_element hn _ _)
  refine ⟨_, _, n, hn, e, fun z => ?_⟩
  obtain ⟨i, j, h⟩ := s.coprime_quadruple_derivative_nonzero
  have := pp_bounded_by_f (D := D) w u i j
  rw [e, z, valuation_of_pp_element hn] at this
  simp [pp_element, derivative_ratio_valuation_dichotomy_main, s.ne, h] at this
theorem f_equals_pp_when_maximal {u : Fin 4 → F} {w : Valuation F Γ} {i j n} (hn : w (u n) = norm_sup w u)
    (h : ∀ k l, w (pp_element D u k l n) ≤ w (pp_element D u i j n)) : pair_sup D w u = w (pp_element D u i j n) :=
  le_antisymm (Finset.sup_le fun c _ => (valuation_of_pp_element hn c.1 c.2).trans_le (h _ _)) ((valuation_of_pp_element hn i j).symm.trans_le (pp_bounded_by_f w u i j))

theorem pp_element_valuation_nonneg {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) {v : Valuation F Γ} {i j n} (hn : valuation_int_part (v (u n)) = valuation_int_part (norm_sup v u))
    (h1 : ∀ g, D g ≠ 0 → (0 ≤ valuation_int_part (v g) → 0 ≤ valuation_int_part (v (D g))) ∧ -1 ≤ valuation_int_part (v (D g)) - valuation_int_part (v g))
    (f : ∀ i, to_fin_conversion v u i = 0 ∨ 7 ≤ to_fin_conversion v u i) (n0 : pp_element D u i j n ≠ 0) : 0 ≤ valuation_int_part (v (pp_element D u i j n)) := by
  have approx_zero_diophantine_approximation_main_3 : derivative_ratio_valuation_dichotomy_main D (u i / u j) ≠ 0 := fun z => n0 (by simp [pp_element, z])
  have d0 : D (u i / u j) ≠ 0 := fun z => approx_zero_diophantine_approximation_main_3 (by simp [derivative_ratio_valuation_dichotomy_main, z])
  have sum_three_permuted_u_equals_one := div_ne_zero (hu i) (hu j)
  have M : ∀ a b : F, a ≠ 0 → b ≠ 0 → valuation_int_part (v (a * b)) = valuation_int_part (v a) + valuation_int_part (v b) := fun a b ha hb => by
    rw [map_mul, second_component_multiplicative (by simpa) (by simpa)]
  have P : ∀ (a : F) (k : ℕ), a ≠ 0 → valuation_int_part (v (a ^ k)) = k * valuation_int_part (v a) := fun a k ha => by
    rw [map_pow, residue_pow (by simpa)]
  have a1 := M _ _ sum_three_permuted_u_equals_one (hu j)
  have a2 := M _ _ approx_zero_diophantine_approximation_main_3 sum_three_permuted_u_equals_one
  have a3 := M _ _ (inv_ne_zero (hu n)) (hu n)
  rw [div_mul_cancel₀ _ (hu j)] at a1
  rw [show derivative_ratio_valuation_dichotomy_main D (u i / u j) * (u i / u j) = D (u i / u j) from div_mul_cancel₀ _ sum_three_permuted_u_equals_one] at a2
  rw [inv_mul_cancel₀ (hu n), map_one, one_valuation_int_part_algebraic_laws] at a3
  have := h1 _ d0; have proper_subgroup_existence := f i; have fj := f j
  unfold to_fin_conversion at proper_subgroup_existence fj
  rw [pp_element, M _ _ (by simp [hu]) (by simp [hu, approx_zero_diophantine_approximation_main_3]), M _ _ (hu i) (by simp [hu, approx_zero_diophantine_approximation_main_3]), M _ _ (hu j) (by simp [approx_zero_diophantine_approximation_main_3]),
    P _ _ (inv_ne_zero (hu n)), P _ _ approx_zero_diophantine_approximation_main_3]
  push_cast; omega

theorem main_result_valuation_dichotomy_main_3 : full_conditions_imply_permutation_existence := by
  rintro ⟨⟨⟨hF, -⟩, -⟩, -, -, -, -, -, -, -, -, hE⟩ ho K F _ _ _ _ _ D u s f B hB C I hI ⟨-, ty⟩
  by_contra no
  have sub : ∀ δ q, closure_set D δ u ⊆ permuted_extended_span_set D δ q u := fun δ q => (hE K F D u s 1 1 δ q).2.1
  have cont : ∀ x d, pair_sup D ((C.S x).w d) u ≠ 0 ∧ log_cubed_bound (pair_sup D ((C.S x).w d) u) = log_cubed_bound (pair_sup D (C.S x).base_valuation u) := fun x d => by
    obtain ⟨i, j, n, hn, e, n0⟩ := exists_minimizing_pp_element s ((C.S x).w d)
    rw [e, f_equals_pp_when_maximal (valuation_min_char_fin4.2 fun k => complex_structure_derivation_valuation_complex.valuation_min_monotone _ d (valuation_min_char_fin4.1 hn k)) fun k l =>
      complex_structure_derivation_valuation_complex.valuation_min_monotone _ d ((valuation_of_pp_element hn k l).symm.trans_le ((pp_bounded_by_f _ u k l).trans e.le))]
    exact ⟨by simpa using n0, (C.S x).size _ _⟩
  have stop : ∀ x, (∀ d, 0 ≤ valuation_int_part (pair_sup D ((C.S x).w d) u)) → ¬ row_op_closed_property u (C.S x) := fun x h m => by
    obtain ⟨t, b, -⟩ := C.set_deriv_val_cond x
    obtain ⟨q, hq⟩ := hF K F D u s _ _ t (by simpa using (C.S x).small) (C.S x).alpha_idempotent_on_projection b.1
    obtain ⟨i, j, n, -, e, n0⟩ := exists_minimizing_pp_element s (C.S x).base_valuation
    obtain ⟨σ, z⟩ := ho K F D u s _ q _ ⟨t, b⟩ hq (C.frob x) I hI (ty x) m fun d =>
      (lex_order_le_iff_lex_order_valuation_injectivity (cont x d).1 (by rw [e]; simpa using n0)).2 (.inr ⟨(cont x d).2, by rw [e, (C.S x).valuation_int_zero]; exact h d⟩)
    exact no ⟨σ, x, m, z⟩
  obtain ⟨x, m⟩ := C.coprime_quadruple_derivative_nonzero s hB
  obtain ⟨d0⟩ := C.star_nonempty_dirs s hB x
  obtain ⟨Y, -, h_deficiency, hY⟩ := C.max (fun e => pair_sup D ((C.S e.1).w e.2) u) (fun _ => True) (fun _ _ _ _ => trivial)
    (fun x d _ _ => ⟨fun d' => ⟨(cont x d').1, (cont x d').2.trans (cont x d).2.symm⟩, fun h d' => by
      obtain ⟨i, j, n, hn, e, n0⟩ := exists_minimizing_pp_element s (C.S x).base_valuation
      have le : ∀ a, valuation_int_part (pair_sup D ((C.S x).w a) u) ≤ valuation_int_part ((C.S x).w a (pp_element D u i j n)) := fun a => by
        have := (valuation_of_pp_element (valuation_min_preserved_across_directions s.ne _ (stop x h) hn a) i j).symm.trans_le (pp_bounded_by_f (D := D) _ u i j)
        rw [lex_order_le_iff_lex_order_valuation_injectivity (by simpa using n0) (cont x a).1, (cont x a).2, e, (C.S x).size] at this
        exact (this.resolve_left (lt_irrefl _)).2
      exact le_antisymm (nonneg_finsupp_sum_zero_implies_zero ((C.S x).fin _) (fun a => (h a).trans (le a)) ((C.S x).sum _).le d' ▸ le d')
        (h d')⟩)
    (fun e e' he _ => by
      obtain ⟨i, j, n, hn, h, n0⟩ := exists_minimizing_pp_element s ((C.S e.1).w e.2)
      obtain ⟨-, -, l, -, t⟩ := C.edge e e' he
      have tr : ∀ a b : F, b ≠ 0 → b⁻¹ * a ∈ closure_set D ((C.S e.1).δ e.2) u → (C.S e.1).w e.2 a ≤ (C.S e.1).w e.2 b →
          (C.S e'.1).w e'.2 a ≤ (C.S e'.1).w e'.2 b := fun a b index_three hm => by
        have := (t _ (sub _ _ hm)).2.2
        rw [← div_eq_inv_mul, map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simpa)),
          div_le_one₀ (zero_lt_iff.2 (by simpa))] at this
        exact this.1
      have h' := f_equals_pp_when_maximal (valuation_min_char_fin4.2 fun k => tr _ _ (s.ne n) (div_eq_inv_mul (u k) (u n) ▸ quotient_in_span_set (by norm_num)
        (mem_derivation_set D _ u k) (mem_derivation_set D _ u n) (s.ne n)) (valuation_min_char_fin4.1 hn k)) fun k l => tr _ _ n0
          (sublist_monotone (by norm_num) (mem_mul_of_mem_levels (inv_ne_zero n0) (membership_closed_under_inverse (pp_element_in_level_set _ s.ne i j n)) (pp_element_in_level_set _ s.ne k l n)))
          ((valuation_of_pp_element hn k l).symm.trans_le ((pp_bounded_by_f _ u k l).trans h.le))
      rw [h, h']
      exact C.edge_valuation_difference_bound he (sub _ _ (sublist_monotone (by norm_num) (pp_element_in_level_set _ s.ne i j n))) (by simpa using n0))
    (fun e => (C.kinds e.1 e.2).imp_right <| by
      obtain ⟨i, j, n, hn, h, n0⟩ := exists_minimizing_pp_element s ((C.S e.1).w e.2)
      rw [h]
      rintro (⟨R, h1, h2⟩ | ⟨v, triple_from_xy, normed_field_to_absolute_value_eq_norm, h1, -, h3⟩)
      · have r := fun i => h1 _ (hB (.inl ⟨i, rfl⟩))
        have q : ∀ i j, u i / u j ∈ R := fun i j => div_eq_mul_inv (u i) (u j) ▸ R.mul_mem (r i).1 (r j).2
        refine (h2 _ (R.mul_mem (R.pow_mem (r n).2 2) (R.mul_mem (r i).1 (R.mul_mem (r j).1 (R.pow_mem ?_ 7))))).2.2.2
        rw [derivative_ratio_valuation_dichotomy_main, div_eq_mul_inv (D _), inv_div]
        exact R.mul_mem (h2 _ (q i j)).1 (q j i)
      · have := valuation_agrees_on_derivation_set s.ne (fun g hg => h3 g (sub _ _ hg)) n
        rw [(h3 _ (sub _ _ (sublist_monotone (by norm_num) (pp_element_in_level_set _ s.ne i j n)))).1]
        refine pp_element_valuation_nonneg s.ne ?_ h1 (f v triple_from_xy normed_field_to_absolute_value_eq_norm) n0
        unfold to_fin_conversion at this
        rw [hn] at this; omega)
    (e0 := ⟨x, d0⟩) (cont _ _).1 trivial
  exact stop x (fun d => ((congrArg valuation_int_part (hY ⟨x, d⟩)).trans h_deficiency).ge) m

end bounded_height_framework.valuation_dichotomy_main
