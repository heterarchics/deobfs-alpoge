import Proofs.valuation_lex_order

namespace bounded_height_framework.valuation_dichotomy_main
open bounded_height_framework.derivation_valuation_complex Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem complex_structure_derivation_valuation_complex.valuation_order_respects_height {p : ℕ} (S : complex_structure_derivation_valuation_complex p K F D) (d : S.Dir) {g h : F} (H : S.base_valuation g < S.base_valuation h) : S.w d g < S.w d h := by
  have hh : h ≠ 0 := by rintro rfl; simp at H
  rcases eq_or_ne g 0 with rfl | hg
  · simpa [zero_lt_iff] using hh
  rw [lex_order_lt_iff_lex_order_valuation_injectivity (by simpa using hg) (by simpa using hh)] at H ⊢
  rw [S.size, S.size]
  exact H.imp_right fun c => absurd c.2 (by rw [S.valuation_int_zero, S.valuation_int_zero]; exact lt_irrefl _)

theorem nonneg_finsupp_sum_zero_implies_zero {ι : Type} {f : ι → ℤ} (hf : f.support.Finite) (h0 : ∀ i, 0 ≤ f i) (hs : ∑ᶠ i, f i ≤ 0)
    (i : ι) : f i = 0 :=
  le_antisymm ((single_le_finsum i hf h0).trans hs) (h0 i)

variable {B : Set F} {T : (F → F) → (F → F) → Set F} (C : search_tree_structure D B T)

theorem search_tree_structure.lift_to_QD (P : C.V → Prop) (h : ∀ e e', C.Edge e e' → P e.1 → P e'.1) {x : C.V} (hx : P x) (y : C.V) :
    P y := by
  have key : ∀ z, P C.root ↔ P z := fun z => by
    induction C.conn z with
    | refl => rfl
    | tail _ e ih => obtain ⟨d, d', e⟩ := e; exact ih.trans ⟨h _ _ e, h _ _ (C.symm _ _ e)⟩
  exact (key y).1 ((key x).2 hx)

theorem search_tree_structure.max (val : (Σ x, (C.S x).Dir) → Γ) (b : ℝ → Prop) (hb : ∀ r s, b r → r ≤ s → b s)
    (h1 : ∀ x d, val ⟨x, d⟩ ≠ 0 → b (log_cubed_bound (val ⟨x, d⟩)) → (∀ d', val ⟨x, d'⟩ ≠ 0 ∧ log_cubed_bound (val ⟨x, d'⟩) = log_cubed_bound (val ⟨x, d⟩)) ∧
      ((∀ d', 0 ≤ valuation_int_part (val ⟨x, d'⟩)) → ∀ d', valuation_int_part (val ⟨x, d'⟩) = 0))
    (h2 : ∀ e e', C.Edge e e' → val e ≠ 0 → val e' ≠ 0 ∧ ∃ l : ℝ, 0 < l ∧ log_cubed_bound (val e') = log_cubed_bound (val e) - l * valuation_int_part (val e))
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
  have all := C.lift_to_QD (fun x => ∃ d, val ⟨x, d⟩ ≠ 0 ∧ log_cubed_bound (val ⟨x, d⟩) = M) (fun e e' he h => by
    obtain ⟨n, c, o⟩ := top _ h e.2
    obtain ⟨n', l, -, el⟩ := h2 _ _ he n
    exact ⟨e'.2, n', by rw [el, show valuation_int_part (val e) = 0 from o, show log_cubed_bound (val e) = M from c]; simp⟩) ⟨d0, n1, rfl⟩
  have approx_zero_diophantine_approximation_main_3 := (top _ (all x0) d0).2.2
  exact ⟨_, n1, approx_zero_diophantine_approximation_main_3, fun e => have ⟨n, c, o⟩ := top _ (all e.1) e.2; valuation_injective_on_positive n n1 c (o.trans approx_zero_diophantine_approximation_main_3.symm)⟩

theorem search_tree_structure.edge_valuation_difference_bound {e e'} (he : C.Edge e e') {g : F} (hg : g ∈ T ((C.S e.1).δ e.2) (C.q e.1 e.2))
    (n : (C.S e.1).w e.2 g ≠ 0) : (C.S e'.1).w e'.2 g ≠ 0 ∧ ∃ l : ℝ, 0 < l ∧
      log_cubed_bound ((C.S e'.1).w e'.2 g) = log_cubed_bound ((C.S e.1).w e.2 g) - l * valuation_int_part ((C.S e.1).w e.2 g) :=
  have ⟨_, _, l, hl, h⟩ := C.edge e e' he
  ⟨by simpa using n, l, hl, (h g hg).2.1⟩

theorem sub_equiv_inductive.bounded_equiv {u : Fin 4 → F} (s : sub_equiv_inductive D u) (σ : Equiv.Perm (Fin 4)) : sub_equiv_inductive D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans s.eq
  ne _ := s.ne _
  off _ _ h := s.off _ _ (σ.injective.ne h)
  coprime_quadruple_derivative_nonzero := have ⟨i, j, h⟩ := s.coprime_quadruple_derivative_nonzero; ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem search_tree_structure.star_nonempty_dirs {u : Fin 4 → F} (s : sub_equiv_inductive D u) (hB : le_base u ⊆ B) (x : C.V) : Nonempty (C.S x).Dir :=
  have ⟨i, j, h⟩ := s.coprime_quadruple_derivative_nonzero
  have ⟨_, d, _⟩ := C.full _ (hB (.inl ⟨i, rfl⟩)) _ (hB (.inl ⟨j, rfl⟩)) h
  C.lift_to_QD (fun x => Nonempty (C.S x).Dir) (fun _ e' _ _ => ⟨e'.2⟩) ⟨d⟩ x

theorem perm_valuation_formula (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (E : F) :
    valuation_lt_r w (u ∘ σ) E = (w ((∏ i, u i) ^ 2 / u (σ 0)) * w E ^ 7) ^ 7 := by
  unfold valuation_lt_r
  rw [show ∏ i, (u ∘ σ) i = ∏ i, u i from Equiv.prod_comp σ u, ← map_pow w E, ← map_mul]
  congr 2
  simp only [Function.comp]; ring

end bounded_height_framework.valuation_dichotomy_main
