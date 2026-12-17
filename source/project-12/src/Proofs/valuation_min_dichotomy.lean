import Proofs.valuation_dichotomy_permutation

namespace bounded_height_framework.valuation_dichotomy_main
open bounded_height_framework.derivation_valuation_complex Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem complex_structure_derivation_valuation_complex.valuation_min_monotone {p : ℕ} (S : complex_structure_derivation_valuation_complex p K F D) (d : S.Dir) {g h : F} (H : S.w d g ≤ S.w d h) : S.base_valuation g ≤ S.base_valuation h :=
  not_lt.1 fun c => absurd H (not_le.2 (complex_structure_derivation_valuation_complex.valuation_order_respects_height S d c))

theorem valuation_min_char_fin4 {w : Valuation F Γ} {u : Fin 4 → F} {i : Fin 4} : w (u i) = norm_sup w u ↔ ∀ j, w (u j) ≤ w (u i) :=
  ⟨fun h j => h ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ j), fun h =>
    le_antisymm (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)) (Finset.sup_le fun j _ => h j)⟩

theorem valuation_min_exists_fin4 (w : Valuation F Γ) (u : Fin 4 → F) : ∃ i, w (u i) = norm_sup w u :=
  have ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (u i)
  ⟨j, hj.symm⟩

theorem valuation_min_preserved_across_directions {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (S : complex_structure_derivation_valuation_complex 2 K F D) (hm : ¬ row_op_closed_property u S) {i : Fin 4}
    (hi : S.base_valuation (u i) = norm_sup S.base_valuation u) (d : S.Dir) : S.w d (u i) = norm_sup (S.w d) u := by
  refine valuation_min_char_fin4.2 fun j => ?_
  obtain ⟨c, hc⟩ : ∃ c : K, S.base_valuation (u j / u i - algebraMap K F c) < 1 := by
    by_contra h; exact hm ⟨i, j, hi, fun c hc => h ⟨c, hc⟩⟩
  have pos : ∀ w : Valuation F Γ, 0 < w (u i) := fun w => zero_lt_iff.2 (by simp [hu i])
  have h0 : S.base_valuation (u j / u i) ≤ 1 := by rw [map_div₀, div_le_one₀ (pos _)]; exact valuation_min_char_fin4.1 hi j
  have h1 : S.base_valuation (algebraMap K F c) ≤ 1 := by
    simpa using S.base_valuation.map_sub_le h0 hc.le
  have h2 : S.w d (algebraMap K F c) ≤ 1 := by
    rcases eq_or_ne (algebraMap K F c) 0 with z | n
    · simp [z]
    rw [lex_order_le_iff_lex_order_valuation_injectivity (by simpa using n) one_ne_zero] at h1 ⊢
    rw [S.size, S.const]; rwa [S.valuation_int_zero] at h1
  have h3 : S.w d (u j / u i - algebraMap K F c) < 1 := by
    simpa using complex_structure_derivation_valuation_complex.valuation_order_respects_height S d (h := 1) (by simpa using hc)
  have h4 : S.w d (u j / u i) ≤ 1 := by simpa using (S.w d).map_add_le h3.le h2
  rwa [map_div₀, div_le_one₀ (pos _)] at h4

theorem search_tree_structure.coprime_quadruple_derivative_nonzero {u : Fin 4 → F} {B : Set F} (C : search_tree_structure D B fun δ q => permuted_extended_span_set D δ q u) (s : sub_equiv_inductive D u)
    (hB : le_base u ⊆ B) : ∃ x, row_op_closed_property u (C.S x) := by
  by_contra h
  push_neg at h
  obtain ⟨i, hi⟩ := valuation_min_exists_fin4 (C.S C.root).base_valuation u
  have pos : ∀ w : Valuation F Γ, 0 < w (u i) := fun w => zero_lt_iff.2 (by simp [s.ne i])
  have all := C.lift_to_QD (fun x => (C.S x).base_valuation (u i) = norm_sup (C.S x).base_valuation u) (fun e e' he hx => valuation_min_char_fin4.2 fun j => by
    obtain ⟨-, -, l, -, t⟩ := C.edge e e' he
    have := (t _ (quotient_in_span_set (by norm_num) (List.mem_append_left _ (mem_derivation_set D _ u j))
      (List.mem_append_left _ (mem_derivation_set D _ u i)) (s.ne i))).2.2
    rw [map_div₀, map_div₀, div_le_one₀ (pos _), div_le_one₀ (pos _)] at this
    exact complex_structure_derivation_valuation_complex.valuation_min_monotone _ _ (this.1 (valuation_min_char_fin4.1 (valuation_min_preserved_across_directions s.ne _ (h _) hx e.2) j))) hi
  have z : ∀ j, D (u i / u j) = 0 := fun j => by
    by_contra n
    obtain ⟨x, d, lt⟩ := C.full _ (hB (.inl ⟨i, rfl⟩)) _ (hB (.inl ⟨j, rfl⟩)) n
    exact absurd (valuation_min_char_fin4.1 (valuation_min_preserved_across_directions s.ne _ (h x) (all x) d) j) (not_le.2 lt)
  obtain ⟨a, b, n⟩ := s.coprime_quadruple_derivative_nonzero
  have e : u a / u b = u i / u b / (u i / u a) := by field_simp [s.ne a, s.ne b, s.ne i]
  exact n (by rw [e, D.leibniz_div, z, z]; simp)

theorem search_tree_structure.factor_unit_valuation_le {B : Set F} {T : (F → F) → (F → F) → Set F} (C : search_tree_structure D B T) (g : F) (hg : ∀ δ q, g ∈ T δ q)
    (k : ℤ) (P : (Σ x, (C.S x).Dir) → Prop)
    (keep : ∀ e e', C.Edge e e' → C.height e'.1 < C.height e.1 → P e → ∀ d, P ⟨e'.1, d⟩)
    (two_element_finset : ∀ e, P e → (∃ e', C.Edge e e') ∨ k ∣ valuation_int_part ((C.S e.1).w e.2 g)) (x : C.V) :
    ∀ d, d ∉ C.total_coefficient_gap x → P ⟨x, d⟩ → k ∣ valuation_int_part ((C.S x).w d g) := by
  induction' hn : C.height x using Nat.strong_induction_on with n ih generalizing x
  intro d hd hp
  refine (two_element_finset _ hp).elim (fun ⟨⟨y, d'⟩, he⟩ => ?_) id
  obtain ⟨ex, lt⟩ := (C.side _ _ he).resolve_left hd
  obtain ⟨-, -, l, -, t⟩ := C.edge _ _ he
  have o : valuation_int_part ((C.S y).w d' g) = -valuation_int_part ((C.S x).w d g) := (t g (hg _ _)).1
  have fin : (Function.support fun a => valuation_int_part ((C.S y).w a g)).Finite := (C.S y).fin g
  have sum := (C.S y).sum g
  rw [finsum_eq_sum_of_support_subset _ (s := insert d' (fin.toFinset.erase d')) (fun a ha => by
    by_cases c : a = d' <;> simp_all), Finset.sum_insert (by simp), o, neg_add_eq_zero] at sum
  rw [sum]
  refine Finset.dvd_sum fun a ha => ih _ (hn ▸ lt) y rfl a ?_ (keep _ _ he lt hp a)
  rw [show C.total_coefficient_gap y = {d'} from ex]
  exact (Finset.mem_erase.1 ha).1

end bounded_height_framework.valuation_dichotomy_main
