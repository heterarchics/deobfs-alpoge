import Proofs.polynomial_valuation_dichotomy

noncomputable section

namespace bounded_height_framework.valuation_dichotomy_main

open bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework Polynomial Equiv
open Classical

namespace valuation_core_properties

def valuation_le_valuation_core_properties (b : ℤ) (γ : Γ) : Prop := γ = 0 ∨ b ≤ valuation_int_part γ

theorem valuation_of_lex_decomposition (a : Multiplicative (ℝ ×ₗ ℤ)) :
    valuation_int_part (a : Γ) = -(ofLex (Multiplicative.toAdd a)).2 := by
  simp [valuation_int_part]

theorem second_component_multiplicative {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : valuation_int_part (x * y) = valuation_int_part x + valuation_int_part y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul, valuation_of_lex_decomposition, valuation_of_lex_decomposition, valuation_of_lex_decomposition, toAdd_mul, ofLex_add, Prod.snd_add]; ring

theorem one_valuation_int_part_algebraic_laws : valuation_int_part (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, valuation_of_lex_decomposition]; simp

theorem log_valuation_inv {x : Γ} (hx : x ≠ 0) : valuation_int_part x⁻¹ = -valuation_int_part x := by
  have h := second_component_multiplicative hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, one_valuation_int_part_algebraic_laws] at h; linarith

theorem valuation_div_ordered_group_valuation {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : valuation_int_part (x / y) = valuation_int_part x - valuation_int_part y := by
  rw [div_eq_mul_inv, second_component_multiplicative hx (inv_ne_zero hy), log_valuation_inv hy]; ring

theorem residue_pow {x : Γ} (hx : x ≠ 0) (k : ℕ) : valuation_int_part (x ^ k) = k * valuation_int_part x := by
  induction k with
  | zero => simp [one_valuation_int_part_algebraic_laws]
  | succ k ih => rw [pow_succ, second_component_multiplicative (pow_ne_zero _ hx) hx, ih]; push_cast; ring

theorem valuation_anti_mono_valuation_core_properties {x y : Γ} (hx : x ≠ 0) (hl : log_cubed_bound x = log_cubed_bound y) (h : x ≤ y) : valuation_int_part y ≤ valuation_int_part x := by
  have hy : y ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hx) h)
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [valuation_of_lex_decomposition, valuation_of_lex_decomposition]
  have hl' : (ofLex (Multiplicative.toAdd a)).1 = (ofLex (Multiplicative.toAdd b)).1 := by
    simpa [log_cubed_bound] using hl
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le] at h
  rcases (Prod.Lex.le_iff).mp h with h | h
  · exact absurd hl' (ne_of_lt h)
  · linarith [h.2]

theorem valuation_le_valuation_core_properties.mul {b c : ℤ} {x y : Γ} (hx : valuation_le_valuation_core_properties b x) (hy : valuation_le_valuation_core_properties c y) : valuation_le_valuation_core_properties (b + c) (x * y) := by
  by_cases h0 : x = 0; · left; simp [h0]
  by_cases h1 : y = 0; · left; simp [h1]
  rcases hx with hx | hx; · exact absurd hx h0
  rcases hy with hy | hy; · exact absurd hy h1
  right; rw [second_component_multiplicative h0 h1]; omega

theorem valuation_le_valuation_core_properties.pow {b : ℤ} {x : Γ} (hx : valuation_le_valuation_core_properties b x) (k : ℕ) : valuation_le_valuation_core_properties (k * b) (x ^ k) := by
  by_cases h0 : x = 0
  · rcases k with _ | k
    · right; simp [one_valuation_int_part_algebraic_laws]
    · left; simp [h0]
  rcases hx with hx | hx; · exact absurd hx h0
  right; rw [residue_pow h0]; exact mul_le_mul_of_nonneg_left hx (by positivity)

theorem valuation_le_valuation_core_properties.log_level_div {b c : ℤ} {x y : Γ} (hx : valuation_le_valuation_core_properties b x) (hy : y ≠ 0) (hc : valuation_int_part y ≤ c) :
    valuation_le_valuation_core_properties (b - c) (x / y) := by
  by_cases h0 : x = 0; · left; simp [h0]
  rcases hx with hx | hx; · exact absurd hx h0
  right; rw [valuation_div_ordered_group_valuation h0 hy]; omega

theorem valuation_le_valuation_core_properties.max {b : ℤ} {x y : Γ} (hx : valuation_le_valuation_core_properties b x) (hy : valuation_le_valuation_core_properties b y) : valuation_le_valuation_core_properties b (max x y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx

theorem valuation_le_valuation_core_properties.mono {b c : ℤ} {x : Γ} (hx : valuation_le_valuation_core_properties b x) (h : c ≤ b) : valuation_le_valuation_core_properties c x := by
  rcases hx with hx | hx; · left; exact hx
  right; omega

theorem valuation_le_valuation_core_properties.sup_2 {ι : Type} [Fintype ι] [Nonempty ι] {b : ℤ} {f : ι → Γ} (h : ∀ i, valuation_le_valuation_core_properties b (f i)) :
    valuation_le_valuation_core_properties b (Finset.univ.sup f) := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty f
  rw [hi]; exact h i

theorem valuation_le_valuation_core_properties.weight_dominate {b : ℤ} {x y : Γ} (hl : log_cubed_bound x = log_cubed_bound y) (h : x ≤ y) (hy : valuation_le_valuation_core_properties b y) : valuation_le_valuation_core_properties b x := by
  by_cases hx : x = 0; · left; exact hx
  have hy0 : y ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hx) h)
  rcases hy with hy | hy; · exact absurd hy hy0
  right; have := valuation_anti_mono_valuation_core_properties hx hl h; omega

theorem log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent : log_cubed_bound (1 : Γ) = 0 := by
  unfold log_cubed_bound; split_ifs with h
  · exact absurd h one_ne_zero
  · rfl

section V
variable {K F : Type} [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)

theorem valuation_le_valuation_core_properties.add (boolean_component_weight : ∀ g, log_cubed_bound (v g) = 0) {b : ℤ} {x y : F} (hx : valuation_le_valuation_core_properties b (v x)) (hy : valuation_le_valuation_core_properties b (v y)) :
    valuation_le_valuation_core_properties b (v (x + y)) := by
  have hm : log_cubed_bound (Max.max (v x) (v y)) = 0 := by
    rcases max_choice (v x) (v y) with h | h <;> rw [h, boolean_component_weight]
  exact valuation_le_valuation_core_properties.weight_dominate (by rw [boolean_component_weight, hm]) (v.map_add x y) (valuation_le_valuation_core_properties.max hx hy)

theorem valuation_le_valuation_core_properties.val_le_neg {b : ℤ} {x : F} (hx : valuation_le_valuation_core_properties b (v x)) : valuation_le_valuation_core_properties b (v (-x)) := by
  rwa [Valuation.map_neg]

theorem valuation_le_valuation_core_properties.sub_2 (boolean_component_weight : ∀ g, log_cubed_bound (v g) = 0) {b : ℤ} {x y : F} (hx : valuation_le_valuation_core_properties b (v x)) (hy : valuation_le_valuation_core_properties b (v y)) :
    valuation_le_valuation_core_properties b (v (x - y)) := by
  rw [sub_eq_add_neg]; exact valuation_le_valuation_core_properties.add v boolean_component_weight hx (valuation_le_valuation_core_properties.val_le_neg v hy)

theorem valuation_le_valuation_core_properties.self (x : Γ) : valuation_le_valuation_core_properties (valuation_int_part x) x := Or.inr le_rfl

theorem val_nonneg_bound (boolean_component_weight : ∀ g, log_cubed_bound (v g) = 0) {x : F} (hx : x ≠ 0) (h : v x ≤ 1) : 0 ≤ valuation_int_part (v x) := by
  have := valuation_anti_mono_valuation_core_properties ((v.ne_zero_iff).mpr hx) (by rw [boolean_component_weight, log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent]) h
  rw [one_valuation_int_part_algebraic_laws] at this; exact this

theorem ord_mul_x {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : valuation_int_part (v (x * y)) = valuation_int_part (v x) + valuation_int_part (v y) := by
  rw [v.map_mul, second_component_multiplicative ((v.ne_zero_iff).mpr hx) ((v.ne_zero_iff).mpr hy)]

theorem ord_div {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : valuation_int_part (v (x / y)) = valuation_int_part (v x) - valuation_int_part (v y) := by
  rw [v.map_div, valuation_div_ordered_group_valuation ((v.ne_zero_iff).mpr hx) ((v.ne_zero_iff).mpr hy)]

variable (D : Derivation K F F) (n e : ℤ)

theorem val_D_bound (hD : ∀ g, D g ≠ 0 → (0 ≤ valuation_int_part (v g) → n ≤ valuation_int_part (v (D g))) ∧
    n - e ≤ valuation_int_part (v (D g)) - valuation_int_part (v g)) {x : F} (hx : x ≠ 0) :
    valuation_le_valuation_core_properties (n - min e (max (valuation_int_part (v x)) (-valuation_int_part (v x)))) (v (derivative_ratio_valuation_dichotomy_main D x)) := by
  by_cases h0 : D x = 0; · left; simp [derivative_ratio_valuation_dichotomy_main, h0]
  right
  have hom : valuation_int_part (v (derivative_ratio_valuation_dichotomy_main D x)) = valuation_int_part (v (D x)) - valuation_int_part (v x) := ord_div v h0 hx
  rw [hom]
  have h2 := (hD x h0).2
  rcases le_or_gt 0 (valuation_int_part (v x)) with h | h
  · have := (hD x h0).1 h; omega
  · have hi : x⁻¹ ≠ 0 := inv_ne_zero hx
    have d_is_integral : D x⁻¹ = -(D x / x ^ 2) := by
      rw [Derivation.leibniz_inv, smul_eq_mul]; field_simp
    have integrable_triangular : D x⁻¹ ≠ 0 := by rw [d_is_integral]; exact neg_ne_zero.mpr (div_ne_zero h0 (pow_ne_zero _ hx))
    have tendsto_v : valuation_int_part (v x⁻¹) = -valuation_int_part (v x) := by
      rw [v.map_inv, log_valuation_inv ((v.ne_zero_iff).mpr hx)]
    have h3 := (hD x⁻¹ integrable_triangular).1 (by omega)
    rw [d_is_integral, Valuation.map_neg, v.map_div, v.map_pow,
      valuation_div_ordered_group_valuation ((v.ne_zero_iff).mpr h0) (pow_ne_zero _ ((v.ne_zero_iff).mpr hx)),
      residue_pow ((v.ne_zero_iff).mpr hx)] at h3
    push_cast at h3; omega

end V

section J
variable {K F : Type} [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)
  (D : Derivation K F F) (δ : F → F) (n e : ℤ)

def open_ball (o : ℤ) : ℤ := n - min e (Max.max o (-o))

theorem val_delta_ratio_le_zero (boolean_component_weight : ∀ g, log_cubed_bound (v g) = 0) (hδ : ∀ g, v (δ g) ≤ v g) {g : F} (hg : g ≠ 0) :
    valuation_le_valuation_core_properties 0 (v (δ g / g)) := by
  by_cases h0 : δ g = 0; · left; simp [h0]
  right; rw [ord_div v h0 hg]
  have := valuation_anti_mono_valuation_core_properties ((v.ne_zero_iff).mpr h0) (by rw [boolean_component_weight, boolean_component_weight]) (hδ g); omega

theorem val_combined_bound (boolean_component_weight : ∀ g, log_cubed_bound (v g) = 0) (hδ : ∀ g, v (δ g) ≤ v g)
    (hD : ∀ g, D g ≠ 0 → (0 ≤ valuation_int_part (v g) → n ≤ valuation_int_part (v (D g))) ∧ n - e ≤ valuation_int_part (v (D g)) - valuation_int_part (v g))
    (h2 : (2 : F) ≠ 0) (val_int_zero : valuation_int_part (v 2) = 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    valuation_le_valuation_core_properties (min (open_ball n e (valuation_int_part (v g))) (open_ball n e (valuation_int_part (v h)))) (v (delta_symbol_half D δ g h)) := by
  have hs : symbol D δ g h = δ g / g * derivative_ratio_valuation_dichotomy_main D h - δ h / h * derivative_ratio_valuation_dichotomy_main D g := by
    simp only [symbol, derivative_ratio_valuation_dichotomy_main]; field_simp
  have a1 : valuation_le_valuation_core_properties (open_ball n e (valuation_int_part (v h))) (v (δ g / g * derivative_ratio_valuation_dichotomy_main D h)) := by
    rw [v.map_mul]; simpa [open_ball] using valuation_le_valuation_core_properties.mul (val_delta_ratio_le_zero v δ boolean_component_weight hδ hg) (val_D_bound v D n e hD hh)
  have a2 : valuation_le_valuation_core_properties (open_ball n e (valuation_int_part (v g))) (v (δ h / h * derivative_ratio_valuation_dichotomy_main D g)) := by
    rw [v.map_mul]; simpa [open_ball] using valuation_le_valuation_core_properties.mul (val_delta_ratio_le_zero v δ boolean_component_weight hδ hh) (val_D_bound v D n e hD hg)
  have a3 := valuation_le_valuation_core_properties.sub_2 v boolean_component_weight (a1.mono (min_le_right _ _)) (a2.mono (min_le_left _ _))
  rw [← hs] at a3
  have := valuation_le_valuation_core_properties.log_level_div a3 ((v.ne_zero_iff).mpr h2) (le_of_eq val_int_zero)
  rw [← v.map_div] at this; simpa [delta_symbol_half] using this

end J

section M
variable {F : Type} [Field F]

theorem list_elem_in_closure (L : List F) (p : Fin L.length) : L.get p ∈ bounded_integer_span_derivation_valuation_complex 400 L := by
  refine ⟨fun k => if k = p then 1 else 0, fun k => by dsimp only; split_ifs <;> simp, ?_⟩
  rw [Finset.prod_eq_single p (fun k _ hk => by simp [hk]) (by simp)]; simp

theorem one_in_closure (L : List F) : (1 : F) ∈ bounded_integer_span_derivation_valuation_complex 400 L :=
  ⟨fun _ => 0, fun k => by simp, by simp⟩

theorem quotient_in_span_set (L : List F) (p q : Fin L.length) (hpq : p ≠ q) :
    L.get p / L.get q ∈ bounded_integer_span_derivation_valuation_complex 400 L := by
  refine ⟨fun k => if k = p then 1 else if k = q then -1 else 0,
    fun k => by dsimp only; split_ifs <;> simp, ?_⟩
  rw [Finset.prod_eq_mul p q hpq (fun k _ hk => by simp [hk.1, hk.2]) (by simp) (by simp)]
  simp [hpq.symm, div_eq_mul_inv]

theorem mem_in_closure {L : List F} {x : F} (hx : x ∈ L) : x ∈ bounded_integer_span_derivation_valuation_complex 400 L := by
  obtain ⟨p, rfl⟩ := List.mem_iff_get.mp hx; exact list_elem_in_closure L p

theorem quotient_in_closure {L : List F} {x y : F} (hx : x ∈ L) (hy : y ∈ L) (hy0 : y ≠ 0) :
    x / y ∈ bounded_integer_span_derivation_valuation_complex 400 L := by
  by_cases hxy : x = y
  · rw [hxy, div_self hy0]; exact one_in_closure L
  obtain ⟨p, rfl⟩ := List.mem_iff_get.mp hx
  obtain ⟨q, rfl⟩ := List.mem_iff_get.mp hy
  exact quotient_in_span_set L p q (fun h => hxy (by rw [h]))

end M

section G
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
  (u : Fin 4 → F)

theorem u_in_generated_set (i : Fin 4) : u i ∈ test_list D δ u :=
  List.mem_append_left _
    (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i, rfl⟩)))
theorem sum_in_set (i j : Fin 4) : u i + u j ∈ test_list D δ u :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange _,
    List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩))
theorem quotient_in_set (i j : Fin 4) : derivative_ratio_valuation_dichotomy_main D (u i / u j) ∈ test_list D δ u :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange _,
    List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩))
theorem mixed_expr_in_set (i j k : Fin 4) : delta_symbol_half D δ (u i / u k) (u j / u k) ∈ test_list D δ u :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange _,
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange _,
      List.mem_ofFn.mpr ⟨k, rfl⟩⟩)⟩))
theorem triple_expr_in_set (i : Fin 3) : sum_ratio_term D δ (good_tuple_drop i u) ∈ test_list D δ u :=
  List.mem_append_right _ (List.mem_ofFn.mpr ⟨i, rfl⟩)

end G

section S
variable {K F : Type} [Field K] [Field F] [Algebra K F]

structure valuation_structure_valuation_core_properties (v w : Valuation F Γ) (D : Derivation K F F) (δ : F → F) (n e a m0 : ℤ)
    (u : Fin 4 → F) : Prop where
  boolean_component_weight : ∀ g, log_cubed_bound (v g) = 0
  constrained_kernel_image_submodule : sub_equiv_inductive D u
  he : 0 ≤ e
  ha : 0 ≤ a
  hD : ∀ g, D g ≠ 0 → (0 ≤ valuation_int_part (v g) → n ≤ valuation_int_part (v (D g))) ∧ n - e ≤ valuation_int_part (v (D g)) - valuation_int_part (v g)
  hδ : ∀ g, v (δ g) ≤ v g
  h2 : (2 : F) ≠ 0
  val_int_zero : valuation_int_part (v 2) = 0
  t1 : ∀ i, valuation_int_part (w (u i)) = valuation_int_part (v (u i))
  t2 : ∀ i j, valuation_int_part (w (u i + u j)) = valuation_int_part (v (u i + u j))
  bound_on_bind_one_pow_lie_lattice_entry_bounds : ∀ i j, valuation_int_part (w (derivative_ratio_valuation_dichotomy_main D (u i / u j))) = valuation_int_part (v (derivative_ratio_valuation_dichotomy_main D (u i / u j)))
  norm_of_four_lt_t : ∀ i j k, valuation_int_part (w (delta_symbol_half D δ (u i / u k) (u j / u k))) = valuation_int_part (v (delta_symbol_half D δ (u i / u k) (u j / u k)))
  x1 : ∀ i j, w (u i / u j) ≤ 1 → v (u i / u j) ≤ 1
  C0prime_lower_bound : ∀ i j k, w ((u i + u j) / u k) ≤ 1 → v ((u i + u j) / u k) ≤ 1
  hnA : valuation_int_part (norm_sup w u) = m0
  ord : ∀ i, valuation_int_part (v (u i)) - m0 = 0 ∨ a ≤ valuation_int_part (v (u i)) - m0

theorem perm_invariance_of (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    norm_sup w (u ∘ σ) = norm_sup w u := by
  unfold norm_sup
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem dependent_condition_perm_invariant {D : Derivation K F F} {u : Fin 4 → F} (h : sub_equiv_inductive D u) (σ : Perm (Fin 4)) :
    sub_equiv_inductive D (u ∘ σ) where
  eq := by rw [← h.eq]; exact Equiv.sum_comp σ u
  ne i := h.ne (σ i)
  off i j hij := h.off (σ i) (σ j) (fun h' => hij (σ.injective h'))
  coprime_quadruple_derivative_nonzero := by
    obtain ⟨i, j, hij⟩ := h.coprime_quadruple_derivative_nonzero
    exact ⟨σ.symm i, σ.symm j, by simpa using hij⟩

theorem valuation_structure_valuation_core_properties.bounded_equiv {v w : Valuation F Γ} {D : Derivation K F F} {δ : F → F} {n e a m0 : ℤ}
    {u : Fin 4 → F} (h : valuation_structure_valuation_core_properties v w D δ n e a m0 u) (σ : Perm (Fin 4)) :
    valuation_structure_valuation_core_properties v w D δ n e a m0 (u ∘ σ) where
  boolean_component_weight := h.boolean_component_weight
  constrained_kernel_image_submodule := dependent_condition_perm_invariant h.constrained_kernel_image_submodule σ
  he := h.he
  ha := h.ha
  hD := h.hD
  hδ := h.hδ
  h2 := h.h2
  val_int_zero := h.val_int_zero
  t1 i := h.t1 (σ i)
  t2 i j := h.t2 (σ i) (σ j)
  bound_on_bind_one_pow_lie_lattice_entry_bounds i j := h.bound_on_bind_one_pow_lie_lattice_entry_bounds (σ i) (σ j)
  norm_of_four_lt_t i j k := h.norm_of_four_lt_t (σ i) (σ j) (σ k)
  x1 i j := h.x1 (σ i) (σ j)
  C0prime_lower_bound i j k := h.C0prime_lower_bound (σ i) (σ j) (σ k)
  hnA := by rw [perm_invariance_of]; exact h.hnA
  ord i := h.ord (σ i)

theorem valuation_le_valuation_core_properties.alg_ev_map {v w : Valuation F Γ} {b : ℤ} {x : F} (ht : valuation_int_part (w x) = valuation_int_part (v x)) (h : valuation_le_valuation_core_properties b (v x)) :
    valuation_le_valuation_core_properties b (w x) := by
  by_cases hx : x = 0; · left; simp [hx]
  rcases h with h | h; · exact absurd h ((v.ne_zero_iff).mpr hx)
  right; omega

end S

section D
variable {K F : Type} [Field K] [Field F] [Algebra K F] {v w : Valuation F Γ}
  {D : Derivation K F F} {δ : F → F} {n e a m0 : ℤ} {u : Fin 4 → F}

theorem valuation_structure_valuation_core_properties.nonzero_valuation_core_properties (h : valuation_structure_valuation_core_properties v w D δ n e a m0 u) : norm_sup w u ≠ 0 := by
  have : w (u 0) ≤ norm_sup w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
  exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((w.ne_zero_iff).mpr (h.constrained_kernel_image_submodule.ne 0))) this)

theorem valuation_structure_valuation_core_properties.zero_2 (h : valuation_structure_valuation_core_properties v w D δ n e a m0 u) : ∃ j, valuation_int_part (v (u j)) = m0 := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  refine ⟨j, ?_⟩; rw [← h.t1, ← h.hnA]; unfold derivation_valuation_complex.norm_sup; rw [hj]

theorem valuation_structure_valuation_core_properties.valuation_above_m0 (h : valuation_structure_valuation_core_properties v w D δ n e a m0 u) (i : Fin 4) : 0 ≤ valuation_int_part (v (u i)) - m0 := by
  rcases h.ord i with h' | h' <;> linarith [h.ha]

theorem valuation_structure_valuation_core_properties.min_valuation_sum_bound (h : valuation_structure_valuation_core_properties v w D δ n e a m0 u) {x y : F} (_hx : x ≠ 0) (_hy : y ≠ 0)
    (hxy : x + y ≠ 0) : min (valuation_int_part (v x)) (valuation_int_part (v y)) ≤ valuation_int_part (v (x + y)) := by
  have := valuation_le_valuation_core_properties.add v h.boolean_component_weight ((valuation_le_valuation_core_properties.self (v x)).mono (min_le_left _ _))
    ((valuation_le_valuation_core_properties.self (v y)).mono (min_le_right _ _))
  rcases this with h' | h'
  · exact absurd h' ((v.ne_zero_iff).mpr hxy)
  · exact h'

theorem valuation_structure_valuation_core_properties.min_valuation_u_sum_bound (h : valuation_structure_valuation_core_properties v w D δ n e a m0 u) {i j : Fin 4} (hij : i ≠ j) :
    min (valuation_int_part (v (u i))) (valuation_int_part (v (u j))) ≤ valuation_int_part (v (u i + u j)) :=
  h.min_valuation_sum_bound (h.constrained_kernel_image_submodule.ne i) (h.constrained_kernel_image_submodule.ne j) (h.constrained_kernel_image_submodule.off i j hij)

theorem valuation_structure_valuation_core_properties.triangular_map (h : valuation_structure_valuation_core_properties v w D δ n e a m0 u) {i j : Fin 4} (hij : i ≠ j) :
    min (valuation_int_part (v (u i + u j))) (valuation_int_part (v (u j))) ≤ valuation_int_part (v (u i)) := by
  have := h.min_valuation_sum_bound (h.constrained_kernel_image_submodule.off i j hij) (neg_ne_zero.mpr (h.constrained_kernel_image_submodule.ne j)) (by simpa using h.constrained_kernel_image_submodule.ne i)
  rwa [Valuation.map_neg, add_neg_cancel_right] at this

theorem valuation_structure_valuation_core_properties.sum_relation_u (h : valuation_structure_valuation_core_properties v w D δ n e a m0 u) : u 0 + u 1 = -(u 2 + u 3) := by
  have := h.constrained_kernel_image_submodule.eq; rw [Fin.sum_univ_four] at this; linear_combination this

theorem valuation_structure_valuation_core_properties.main_comparison (h : valuation_structure_valuation_core_properties v w D δ n e a m0 u) :
    ¬ (0 < valuation_int_part (v (u 0)) - m0 ∧ 0 < valuation_int_part (v (u 1)) - m0 ∧ 0 < valuation_int_part (v (u 3)) - m0) := by
  rintro ⟨h0, h1, h3⟩
  have e2 : u 2 = -(u 0 + u 1 + u 3) := by
    have := h.constrained_kernel_image_submodule.eq; rw [Fin.sum_univ_four] at this; linear_combination this
  have l : ∀ i, 0 < valuation_int_part (v (u i)) - m0 → valuation_le_valuation_core_properties (m0 + 1) (v (u i)) := fun i hi => by
    right; omega
  have := valuation_le_valuation_core_properties.val_le_neg v (valuation_le_valuation_core_properties.add v h.boolean_component_weight (valuation_le_valuation_core_properties.add v h.boolean_component_weight (l 0 h0) (l 1 h1)) (l 3 h3))
  rw [← e2] at this
  rcases this with h' | h'; · exact (h.constrained_kernel_image_submodule.ne 2) ((v.zero_iff).mp h')
  obtain ⟨j, hj⟩ := h.zero_2
  have := h.valuation_above_m0 0; have := h.valuation_above_m0 1; have := h.valuation_above_m0 2; have := h.valuation_above_m0 3
  fin_cases j <;> simp at hj <;> omega

end D

section C
variable {K F : Type} [Field K] [Field F] [Algebra K F] {v w : Valuation F Γ}
  {D : Derivation K F F} {δ : F → F} {n e a m0 : ℤ} {u : Fin 4 → F}

theorem valuation_structure_valuation_core_properties.power_valuation_bound (h : valuation_structure_valuation_core_properties v w D δ n e a m0 u) (k : ℕ) : valuation_int_part (norm_sup w u ^ k) ≤ k * m0 := by
  rw [residue_pow h.nonzero_valuation_core_properties, h.hnA]

theorem valuation_structure_valuation_core_properties.valuation_divisibility_single (h : valuation_structure_valuation_core_properties v w D δ n e a m0 u) (i : Fin 4) : valuation_le_valuation_core_properties (valuation_int_part (v (u i))) (w (u i)) := by
  have := valuation_le_valuation_core_properties.self (w (u i)); rwa [h.t1] at this

theorem valuation_structure_valuation_core_properties.difference_divisibility_valuation_core_properties (h : valuation_structure_valuation_core_properties v w D δ n e a m0 u) (i j : Fin 4) :
    valuation_le_valuation_core_properties (open_ball n e (valuation_int_part (v (u i)) - valuation_int_part (v (u j)))) (w (derivative_ratio_valuation_dichotomy_main D (u i / u j))) := by
  refine valuation_le_valuation_core_properties.alg_ev_map (h.bound_on_bind_one_pow_lie_lattice_entry_bounds i j) ?_
  have := val_D_bound v D n e h.hD (div_ne_zero (h.constrained_kernel_image_submodule.ne i) (h.constrained_kernel_image_submodule.ne j))
  rwa [ord_div v (h.constrained_kernel_image_submodule.ne i) (h.constrained_kernel_image_submodule.ne j)] at this

theorem valuation_structure_valuation_core_properties.pp (h : valuation_structure_valuation_core_properties v w D δ n e a m0 u) (i j : Fin 4) :
    valuation_le_valuation_core_properties (7 * n + min (a - 7 * e) 0) (valuation_dichotomy_main.pp D w u i j) := by
  unfold valuation_dichotomy_main.pp
  rw [w.map_mul, w.map_mul, w.map_pow]
  refine (valuation_le_valuation_core_properties.log_level_div (((h.valuation_divisibility_single i).mul (h.valuation_divisibility_single j)).mul ((h.difference_divisibility_valuation_core_properties i j).pow 7)) (pow_ne_zero 2 h.nonzero_valuation_core_properties)
    (h.power_valuation_bound 2)).mono ?_
  have := h.ord i; have := h.ord j; have := h.he; have := h.ha
  simp only [open_ball]; push_cast; omega

theorem valuation_structure_valuation_core_properties.pair_sup (h : valuation_structure_valuation_core_properties v w D δ n e a m0 u) : valuation_le_valuation_core_properties (7 * n + min (a - 7 * e) 0) (valuation_dichotomy_main.pair_sup D w u) :=
  valuation_le_valuation_core_properties.sup_2 fun c => h.pp c.1 c.2

theorem valuation_structure_valuation_core_properties.cross_pair_norm (h : valuation_structure_valuation_core_properties v w D δ n e a m0 u) : valuation_le_valuation_core_properties (7 * n + min (a - 7 * e) 0) (valuation_dichotomy_main.cross_pair_norm D w u) :=
  valuation_le_valuation_core_properties.max (h.pp 0 1) (h.pp 2 3)

theorem valuation_structure_valuation_core_properties.nonzero_valuation_core_properties_2 (h : valuation_structure_valuation_core_properties v w D δ n e a m0 u) : valuation_dichotomy_main.pair_sup D w u ≠ 0 := by
  obtain ⟨i, j, hij⟩ := h.constrained_kernel_image_submodule.coprime_quadruple_derivative_nonzero
  have hp : valuation_dichotomy_main.pp D w u i j ≠ 0 := by
    unfold valuation_dichotomy_main.pp
    refine div_ne_zero ((w.ne_zero_iff).mpr ?_) (pow_ne_zero 2 h.nonzero_valuation_core_properties)
    exact mul_ne_zero (mul_ne_zero (h.constrained_kernel_image_submodule.ne i) (h.constrained_kernel_image_submodule.ne j))
      (pow_ne_zero _ (div_ne_zero hij (div_ne_zero (h.constrained_kernel_image_submodule.ne i) (h.constrained_kernel_image_submodule.ne j))))
  have : valuation_dichotomy_main.pp D w u i j ≤ valuation_dichotomy_main.pair_sup D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => valuation_dichotomy_main.pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hp) this)

theorem valuation_structure_valuation_core_properties.sum_valuation_divides_product (h : valuation_structure_valuation_core_properties v w D δ n e a m0 u) :
    valuation_le_valuation_core_properties (valuation_int_part (v (u 0)) + valuation_int_part (v (u 1)) + valuation_int_part (v (u 2)) + valuation_int_part (v (u 3))) (w (∏ i, u i)) := by
  rw [Fin.prod_univ_four, w.map_mul, w.map_mul, w.map_mul]
  exact (((h.valuation_divisibility_single 0).mul (h.valuation_divisibility_single 1)).mul (h.valuation_divisibility_single 2)).mul (h.valuation_divisibility_single 3)

theorem valuation_structure_valuation_core_properties.min_difference_divisibility (h : valuation_structure_valuation_core_properties v w D δ n e a m0 u) (i j k : Fin 4) :
    valuation_le_valuation_core_properties (min (open_ball n e (valuation_int_part (v (u i)) - valuation_int_part (v (u k)))) (open_ball n e (valuation_int_part (v (u j)) - valuation_int_part (v (u k)))))
      (w (delta_symbol_half D δ (u i / u k) (u j / u k))) := by
  refine valuation_le_valuation_core_properties.alg_ev_map (h.norm_of_four_lt_t i j k) ?_
  have := val_combined_bound v D δ n e h.boolean_component_weight h.hδ h.hD h.h2 h.val_int_zero (div_ne_zero (h.constrained_kernel_image_submodule.ne i) (h.constrained_kernel_image_submodule.ne k))
    (div_ne_zero (h.constrained_kernel_image_submodule.ne j) (h.constrained_kernel_image_submodule.ne k))
  rwa [ord_div v (h.constrained_kernel_image_submodule.ne i) (h.constrained_kernel_image_submodule.ne k), ord_div v (h.constrained_kernel_image_submodule.ne j) (h.constrained_kernel_image_submodule.ne k)] at this

theorem valuation_structure_valuation_core_properties.product_weight (h : valuation_structure_valuation_core_properties v w D δ n e a m0 u) :
    valuation_le_valuation_core_properties (7 * n + min (a - 7 * e) 0) (valuation_dichotomy_main.product_weight D w δ u) := by
  unfold valuation_dichotomy_main.product_weight
  rw [w.map_mul, w.map_pow]
  refine (valuation_le_valuation_core_properties.log_level_div (h.sum_valuation_divides_product.mul ((h.min_difference_divisibility 1 2 3).pow 7)) (pow_ne_zero 4 h.nonzero_valuation_core_properties) (h.power_valuation_bound 4)).mono ?_
  have := h.ord 0; have := h.ord 1; have := h.ord 2; have := h.ord 3; have := h.he; have := h.ha
  have := h.valuation_above_m0 0; have := h.valuation_above_m0 1; have := h.valuation_above_m0 2; have := h.valuation_above_m0 3
  simp only [open_ball]; push_cast; omega

end C

section Z
variable {K F : Type} [Field K] [Field F] [Algebra K F] {v w : Valuation F Γ}
  {D : Derivation K F F} {δ : F → F} {n e a m0 : ℤ} {u : Fin 4 → F}

theorem valuation_structure_valuation_core_properties.max_weight_equals_min_valuation (h : valuation_structure_valuation_core_properties v w D δ n e a m0 u) (i j : Fin 4) :
    valuation_int_part (Max.max (w (u i)) (w (u j))) = min (valuation_int_part (v (u i))) (valuation_int_part (v (u j))) := by
  have key : ∀ i j, w (u i) ≤ w (u j) → valuation_int_part (v (u j)) ≤ valuation_int_part (v (u i)) := fun i j hle => by
    have h1 : w (u i / u j) ≤ 1 := by
      rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr ((w.ne_zero_iff).mpr (h.constrained_kernel_image_submodule.ne j)))]; exact hle
    have := val_nonneg_bound v h.boolean_component_weight (div_ne_zero (h.constrained_kernel_image_submodule.ne i) (h.constrained_kernel_image_submodule.ne j)) (h.x1 i j h1)
    rw [ord_div v (h.constrained_kernel_image_submodule.ne i) (h.constrained_kernel_image_submodule.ne j)] at this; omega
  rcases le_total (w (u i)) (w (u j)) with hle | hle
  · rw [max_eq_right hle, h.t1]; have := key i j hle; omega
  · rw [max_eq_left hle, h.t1]; have := key j i hle; omega

theorem valuation_structure_valuation_core_properties.min_pair_ratio (h : valuation_structure_valuation_core_properties v w D δ n e a m0 u) : min_pair_ratio w u ≠ 0 ∧ 0 ≤ valuation_int_part (min_pair_ratio w u) ∧
    valuation_int_part (min_pair_ratio w u) ≤ valuation_int_part (v (u 0 + u 1)) - m0 := by
  have hm : ∀ i j, Max.max (w (u i)) (w (u j)) ≠ 0 := fun i j => by
    rcases max_choice (w (u i)) (w (u j)) with hc | hc <;> rw [hc] <;>
      exact (w.ne_zero_iff).mpr (h.constrained_kernel_image_submodule.ne _)
  have s1 := h.min_valuation_u_sum_bound (i := 0) (j := 1) (by decide)
  have s2 := h.min_valuation_u_sum_bound (i := 2) (j := 3) (by decide)
  have h_log_sum_two_three : valuation_int_part (v (u 0 + u 1)) = valuation_int_part (v (u 2 + u 3)) := by rw [h.sum_relation_u, Valuation.map_neg]
  have := h.valuation_above_m0 0; have := h.valuation_above_m0 1; have := h.valuation_above_m0 2; have := h.valuation_above_m0 3
  unfold derivation_valuation_complex.min_pair_ratio
  rcases min_choice (Max.max (w (u 0)) (w (u 1))) (Max.max (w (u 2)) (w (u 3))) with hc | hc <;>
    rw [hc]
  · refine ⟨div_ne_zero (hm 0 1) h.nonzero_valuation_core_properties, ?_⟩
    rw [valuation_div_ordered_group_valuation (hm 0 1) h.nonzero_valuation_core_properties, h.max_weight_equals_min_valuation, h.hnA]; omega
  · refine ⟨div_ne_zero (hm 2 3) h.nonzero_valuation_core_properties, ?_⟩
    rw [valuation_div_ordered_group_valuation (hm 2 3) h.nonzero_valuation_core_properties, h.max_weight_equals_min_valuation, h.hnA]; omega

theorem valuation_structure_valuation_core_properties.of_target (h : valuation_structure_valuation_core_properties v w D δ n e a m0 u) (hN : witt_congruence_pair D w u)
    (hj : valuation_int_part (w (sum_ratio_term D δ u)) = valuation_int_part (v (sum_ratio_term D δ u))) :
    valuation_le_valuation_core_properties (7 * n + min (a - 7 * e) 0) (w ((∏ i, u i) * sum_ratio_term D δ u ^ 7) * norm_sup w u ^ 3) := by
  have height_zero_one_bound : u 0 + u 1 ≠ 0 := h.constrained_kernel_image_submodule.off 0 1 (by decide)
  have cr : ∀ k, w (u 0 + u 1) < w (u k) → valuation_int_part (v (u k)) ≤ valuation_int_part (v (u 0 + u 1)) := fun k hk => by
    have h1 : w ((u 0 + u 1) / u k) ≤ 1 := by
      rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr ((w.ne_zero_iff).mpr (h.constrained_kernel_image_submodule.ne k)))]
      exact le_of_lt hk
    have := val_nonneg_bound v h.boolean_component_weight (div_ne_zero height_zero_one_bound (h.constrained_kernel_image_submodule.ne k)) (h.C0prime_lower_bound 0 1 k h1)
    rw [ord_div v height_zero_one_bound (h.constrained_kernel_image_submodule.ne k)] at this; omega
  have c1 := cr 1 hN.2.1
  have matrix_divisibility_implies_subspace_preservation := cr 3 hN.2.2
  have index_bound : valuation_le_valuation_core_properties (valuation_int_part (v (u 0 + u 1)) + min (open_ball n e (valuation_int_part (v (u 1)) - valuation_int_part (v (u 3))))
      (open_ball n e (valuation_int_part (v (u 0 + u 1)) - valuation_int_part (v (u 3)))) - (valuation_int_part (v (u 1)) + valuation_int_part (v (u 3))))
      (v (sum_ratio_term D δ u)) := by
    have := val_combined_bound v D δ n e h.boolean_component_weight h.hδ h.hD h.h2 h.val_int_zero (div_ne_zero (h.constrained_kernel_image_submodule.ne 1) (h.constrained_kernel_image_submodule.ne 3))
      (div_ne_zero height_zero_one_bound (h.constrained_kernel_image_submodule.ne 3))
    rw [ord_div v (h.constrained_kernel_image_submodule.ne 1) (h.constrained_kernel_image_submodule.ne 3), ord_div v height_zero_one_bound (h.constrained_kernel_image_submodule.ne 3)] at this
    have hd := valuation_le_valuation_core_properties.log_level_div ((valuation_le_valuation_core_properties.self (v (u 0 + u 1))).mul this)
      ((v.ne_zero_iff).mpr (mul_ne_zero (h.constrained_kernel_image_submodule.ne 1) (h.constrained_kernel_image_submodule.ne 3)))
      (le_of_eq (ord_mul_x v (h.constrained_kernel_image_submodule.ne 1) (h.constrained_kernel_image_submodule.ne 3)))
    rw [← v.map_mul, ← v.map_div] at hd
    simpa [sum_ratio_term] using hd
  have hw := valuation_le_valuation_core_properties.alg_ev_map hj index_bound
  rw [w.map_mul, w.map_pow]
  refine ((h.sum_valuation_divides_product.mul (hw.pow 7)).mul (valuation_le_valuation_core_properties.self (norm_sup w u ^ 3))).mono ?_
  rw [residue_pow h.nonzero_valuation_core_properties, h.hnA]
  have t := h.triangular_map (i := 0) (j := 1) (by decide)
  have s := h.min_valuation_u_sum_bound (i := 0) (j := 1) (by decide)
  have sc_nnreal := h.main_comparison
  have := h.ord 0; have := h.ord 1; have := h.ord 2; have := h.ord 3; have := h.he; have := h.ha
  have := h.valuation_above_m0 0; have := h.valuation_above_m0 1; have := h.valuation_above_m0 2; have := h.valuation_above_m0 3
  simp only [open_ball]; push_cast; omega

end Z

section R
variable {K F : Type} [Field K] [Field F] [Algebra K F] {v w : Valuation F Γ}
  {D : Derivation K F F} {δ : F → F} {n e a m0 : ℤ} {u : Fin 4 → F}

omit [Field F] in
theorem as_composition (x : Fin 4 → F) :
    swap_last_two x = x ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) := by
  funext i; fin_cases i <;> rfl

theorem valuation_structure_valuation_core_properties.divisibility_valuation_core_properties_3 (h : valuation_structure_valuation_core_properties v w D δ n e a m0 u)
    (hj : witt_congruence_pair D w u → valuation_int_part (w (sum_ratio_term D δ u)) = valuation_int_part (v (sum_ratio_term D δ u)))
    (norm_sup_smooth_eq : valuation_structure_valuation_core_properties v w D δ n e a m0 (swap_last_two u)) :
    valuation_le_valuation_core_properties (7 * n + min (a - 7 * e) 0) (valuation_dichotomy_main.case_bound D w δ u) := by
  unfold valuation_dichotomy_main.case_bound
  split_ifs with hN
  · exact h.of_target hN (hj hN)
  · exact h.product_weight
  · exact norm_sup_smooth_eq.product_weight

theorem valuation_structure_valuation_core_properties.single_point_height_bound (h : valuation_structure_valuation_core_properties v w D δ n e a m0 u)
    (hj : witt_congruence_pair D w u → valuation_int_part (w (sum_ratio_term D δ u)) = valuation_int_part (v (sum_ratio_term D δ u)))
    (norm_sup_smooth_eq : valuation_structure_valuation_core_properties v w D δ n e a m0 (swap_last_two u)) :
    valuation_le_valuation_core_properties (14 * (7 * n + min (a - 7 * e) 0)) (valuation_dichotomy_main.key_bound D w δ u) ∧ valuation_dichotomy_main.key_bound D w δ u ≠ 0 := by
  obtain ⟨subtype_lift, bound_integral_scaling, nonvanishing_or_specialization_dichotomy_result⟩ := h.min_pair_ratio
  have hjs := h.divisibility_valuation_core_properties_3 hj norm_sup_smooth_eq
  have height_zero_one_bound : u 0 + u 1 ≠ 0 := h.constrained_kernel_image_submodule.off 0 1 (by decide)
  have hX : w (u 0 + u 1) / norm_sup w u ≠ 0 := div_ne_zero ((w.ne_zero_iff).mpr height_zero_one_bound) h.nonzero_valuation_core_properties
  have valuation_int_eq : valuation_int_part (w (u 0 + u 1) / norm_sup w u) = valuation_int_part (v (u 0 + u 1)) - m0 := by
    rw [valuation_div_ordered_group_valuation ((w.ne_zero_iff).mpr height_zero_one_bound) h.nonzero_valuation_core_properties, h.t2, h.hnA]
  have power_ne_zero_x : ((w (u 0 + u 1) / norm_sup w u) ^ 7 * valuation_dichotomy_main.pair_sup D w u ^ 2 / derivation_valuation_complex.min_pair_ratio w u ^ 5) ^ 7 ≠ 0 :=
    pow_ne_zero _ (div_ne_zero (mul_ne_zero (pow_ne_zero _ hX) (pow_ne_zero _ h.nonzero_valuation_core_properties_2))
      (pow_ne_zero _ subtype_lift))
  have he := h.he; have ha := h.ha
  unfold valuation_dichotomy_main.key_bound
  refine ⟨valuation_le_valuation_core_properties.max (valuation_le_valuation_core_properties.max ?_ ?_) (valuation_le_valuation_core_properties.max ?_ ?_), ?_⟩
  · exact ((h.pair_sup.mul h.cross_pair_norm).pow 7).mono (by push_cast; omega)
  · refine ((valuation_le_valuation_core_properties.log_level_div (((valuation_le_valuation_core_properties.self _).pow 7).mul (h.pair_sup.pow 2)) (pow_ne_zero 5 subtype_lift)
      (le_of_eq (residue_pow subtype_lift 5))).pow 7).mono ?_
    rw [valuation_int_eq]; push_cast; omega
  · exact (((((valuation_le_valuation_core_properties.self (derivation_valuation_complex.min_pair_ratio w u)).mono bound_integral_scaling).mul h.pair_sup).pow 6).mul (hjs.pow 8)).mono
      (by push_cast; omega)
  · exact (hjs.pow 14).mono (by push_cast; omega)
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr power_ne_zero_x) (le_max_of_le_left (le_max_right _ _)))

theorem valuation_structure_valuation_core_properties.total_rank_sum (h : valuation_structure_valuation_core_properties v w D δ n e a m0 u)
    (hj : ∀ t : Fin 3, witt_congruence_pair D w (good_tuple_drop t u) →
      valuation_int_part (w (sum_ratio_term D δ (good_tuple_drop t u))) = valuation_int_part (v (sum_ratio_term D δ (good_tuple_drop t u)))) :
    valuation_le_valuation_core_properties (14 * (7 * n + min (a - 7 * e) 0)) (valuation_dichotomy_main.total_rank_sum D w δ u) ∧ valuation_dichotomy_main.total_rank_sum D w δ u ≠ 0 := by
  have he := h.he; have ha := h.ha
  unfold valuation_dichotomy_main.total_rank_sum
  split_ifs with hz
  · have g : valuation_structure_valuation_core_properties v w D δ n e a m0 (good_tuple_drop hz.choose u) := h.bounded_equiv _
    have ga : valuation_structure_valuation_core_properties v w D δ n e a m0 (swap_last_two (good_tuple_drop hz.choose u)) := by
      rw [as_composition]; exact g.bounded_equiv _
    exact g.single_point_height_bound (hj _) ga
  · refine ⟨((valuation_le_valuation_core_properties.max h.pair_sup (valuation_le_valuation_core_properties.sup_2 fun k => (h.bounded_equiv (Equiv.swap 0 k)).product_weight)).pow 14).mono
      (by push_cast; omega), pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr h.nonzero_valuation_core_properties_2)
      (le_max_left _ _)))⟩

end R

end valuation_core_properties

theorem valuation_core_properties : choice_nonneg_extended := by
  intro K F _ _ _ _ _ D u h_solution_exists w δ v n e a hP he ha hD hδ add_order_eq_n h_upper_bound
  have boolean_component_weight : ∀ g, log_cubed_bound (v g) = 0 := hP.1
  have hmem : ∀ g ∈ test_list D δ u, valuation_int_part (w g) = valuation_int_part (v g) := fun g hg =>
    (h_upper_bound g (valuation_core_properties.mem_in_closure hg)).1
  have hx : ∀ x y, x ∈ test_list D δ u → y ∈ test_list D δ u → y ≠ 0 → w (x / y) ≤ 1 → v (x / y) ≤ 1 :=
    fun x y hx hy hy0 => (h_upper_bound _ (valuation_core_properties.quotient_in_closure hx hy hy0)).2
  have h2 : (2 : F) ≠ 0 := by
    have : algebraMap K F 2 ≠ 0 := (map_ne_zero (algebraMap K F)).mpr two_ne_zero
    rwa [map_ofNat] at this
  have val_int_zero : valuation_int_part (v 2) = 0 := by have := hP.2 2; rwa [map_ofNat] at this
  obtain ⟨option_eval_selector, -, h_nilpotent⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  obtain ⟨alg_hom_rename, -, index_bound⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => v (u i))
  have lw : ∀ i, valuation_int_part (v (u option_eval_selector)) ≤ valuation_int_part (v (u i)) := fun i => by
    have hle : w (u i) ≤ w (u option_eval_selector) := by
      rw [← h_nilpotent]; exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
    have h1 : w (u i / u option_eval_selector) ≤ 1 := by
      rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr ((w.ne_zero_iff).mpr (h_solution_exists.ne option_eval_selector)))]; exact hle
    have := valuation_core_properties.val_nonneg_bound v boolean_component_weight (div_ne_zero (h_solution_exists.ne i) (h_solution_exists.ne option_eval_selector))
      (hx _ _ (valuation_core_properties.u_in_generated_set D δ u i) (valuation_core_properties.u_in_generated_set D δ u option_eval_selector) (h_solution_exists.ne option_eval_selector) h1)
    rw [valuation_core_properties.ord_div v (h_solution_exists.ne i) (h_solution_exists.ne option_eval_selector)] at this; omega
  have lv : ∀ i, valuation_int_part (v (u alg_hom_rename)) ≤ valuation_int_part (v (u i)) := fun i => by
    have hle : v (u i) ≤ v (u alg_hom_rename) := by
      rw [← index_bound]; exact Finset.le_sup (f := fun i => v (u i)) (Finset.mem_univ i)
    exact valuation_core_properties.valuation_anti_mono_valuation_core_properties ((v.ne_zero_iff).mpr (h_solution_exists.ne i)) (by rw [boolean_component_weight, boolean_component_weight]) hle
  have norm_sq_le_bound : valuation_int_part (norm_sup v u) = valuation_int_part (norm_sup w u) := by
    unfold derivation_valuation_complex.norm_sup; rw [h_nilpotent, index_bound, hmem _ (valuation_core_properties.u_in_generated_set D δ u option_eval_selector)]
    have := lw alg_hom_rename; have := lv option_eval_selector; omega
  have G : valuation_core_properties.valuation_structure_valuation_core_properties v w D δ n e a (valuation_int_part (norm_sup w u)) u :=
    { boolean_component_weight := boolean_component_weight, constrained_kernel_image_submodule := h_solution_exists, he := he, ha := ha, hD := hD, hδ := hδ, h2 := h2, val_int_zero := val_int_zero
      t1 := fun i => hmem _ (valuation_core_properties.u_in_generated_set D δ u i)
      t2 := fun i j => hmem _ (valuation_core_properties.sum_in_set D δ u i j)
      bound_on_bind_one_pow_lie_lattice_entry_bounds := fun i j => hmem _ (valuation_core_properties.quotient_in_set D δ u i j)
      norm_of_four_lt_t := fun i j k => hmem _ (valuation_core_properties.mixed_expr_in_set D δ u i j k)
      x1 := fun i j => hx _ _ (valuation_core_properties.u_in_generated_set D δ u i) (valuation_core_properties.u_in_generated_set D δ u j) (h_solution_exists.ne j)
      C0prime_lower_bound := fun i j k =>
        hx _ _ (valuation_core_properties.sum_in_set D δ u i j) (valuation_core_properties.u_in_generated_set D δ u k) (h_solution_exists.ne k)
      hnA := rfl
      ord := fun i => by have := add_order_eq_n i; unfold valuation_dichotomy_main.to_fin_conversion at this; rwa [norm_sq_le_bound] at this }
  obtain ⟨h1, h0⟩ := G.total_rank_sum (fun t _ => hmem _ (valuation_core_properties.triple_expr_in_set D δ u t))
  rcases h1 with h1 | h1
  · exact absurd h1 h0
  · omega

end bounded_height_framework.valuation_dichotomy_main
