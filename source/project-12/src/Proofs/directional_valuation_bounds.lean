import Proofs.polynomial_valuation_dichotomy

noncomputable section

namespace bounded_height_framework.valuation_dichotomy_main

open bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework Polynomial Equiv
open Classical

namespace main_theorem

theorem gamma_order_anti_lex {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a ≤ b ↔ log_cubed_bound a < log_cubed_bound b ∨ (log_cubed_bound a = log_cubed_bound b ∧ valuation_int_part b ≤ valuation_int_part a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, WithZero.coe_le_coe]
  rw [← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, by omega⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, by omega⟩

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
  (u : Fin 4 → F) (S : complex_structure_derivation_valuation_complex 2 K F D)

theorem sub_valuation_criterion (g : F) (h : ∀ d, ratio_mod_p u S d ≤ valuation_int_part (S.w d g)) : Sub u S :=
  ⟨fun d => valuation_int_part (S.w d g), S.fin g, h, (S.sum g).le⟩

theorem valuation_lt_implies_dir_lt (d : S.Dir) {a b : F} (h : S.base_valuation a < S.base_valuation b) : S.w d a < S.w d b := by
  have hb : b ≠ 0 := by
    rintro rfl
    simp at h
  by_cases ha : a = 0
  · subst ha
    simpa [pos_iff_ne_zero] using hb
  have ha0 : S.base_valuation a ≠ 0 := by simpa using ha
  have corollary_Q : S.base_valuation b ≠ 0 := by simpa using hb
  have hlg : log_cubed_bound (S.base_valuation a) < log_cubed_bound (S.base_valuation b) := by
    have := (gamma_order_anti_lex corollary_Q ha0).not.mp (not_le.mpr h)
    rw [S.valuation_int_zero, S.valuation_int_zero] at this
    simp only [le_refl, and_true, not_or, not_lt] at this
    exact lt_of_le_of_ne this.1 fun e => this.2 e.symm
  rw [← S.size d, ← S.size d] at hlg
  refine lt_of_not_ge fun hle => ?_
  rcases (gamma_order_anti_lex (by simpa using hb) (by simpa using ha)).mp hle with h1 | ⟨h1, _⟩
  · exact absurd h1 (not_lt.mpr hlg.le)
  · exact absurd h1 hlg.ne'

theorem valuation_bound_under_log_condition (d : S.Dir) (g : F) (hg : g ≠ 0)
    (hR : total_rank_sum D (S.w d) (S.δ d) u ≠ 0) (hlg : log_cubed_bound (S.w d g) = log_cubed_bound (total_rank_sum D (S.w d) (S.δ d) u))
    (hle : S.w d g ≤ total_rank_sum D (S.w d) (S.δ d) u) : ratio_mod_p u S d ≤ valuation_int_part (S.w d g) := by
  rcases (gamma_order_anti_lex (by simpa using hg) hR).mp hle with h | ⟨_, h⟩
  · exact absurd hlg h.ne
  · exact h

theorem derivative_component_bound (d : S.Dir) : S.w d 2 < 1 := by
  have := valuation_lt_implies_dir_lt S d (a := 2) (b := 1) (by simpa using S.small)
  simpa using this

theorem sub_under_uniform_valuation_conditions (hR : ∀ d, total_rank_sum D (S.w d) (S.δ d) u ≠ 0)
    (hC : ∀ d, log_cubed_bound (total_rank_sum D (S.w d) (S.δ d) u) = log_cubed_bound (total_rank_sum D S.base_valuation S.δ0 u))
    (g : F) (hg : g ≠ 0) (hg0 : log_cubed_bound (S.base_valuation g) = log_cubed_bound (total_rank_sum D S.base_valuation S.δ0 u))
    (hle : ∀ d, S.w d g ≤ total_rank_sum D (S.w d) (S.δ d) u) : Sub u S :=
  sub_valuation_criterion u S g fun d => valuation_bound_under_log_condition u S d g hg (hR d) (by rw [S.size, hg0, hC]) (hle d)

end

theorem zero_valuation_int_part_algebraic_laws {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (g : F) (h : ∀ d, 0 ≤ valuation_int_part (S.w d g)) (d : S.Dir) : valuation_int_part (S.w d g) = 0 := by
  have hs := S.sum g
  have hf : (Function.support fun d => valuation_int_part (S.w d g)).Finite := S.fin g
  rw [finsum_eq_sum _ hf] at hs
  by_contra kernel_nonzero_3
  have hd : d ∈ hf.toFinset := by simpa using kernel_nonzero_3
  have h1 := Finset.single_le_sum (fun i _ => h i) hd
  have hpos : 0 < valuation_int_part (S.w d g) := lt_of_le_of_ne (h d) (Ne.symm kernel_nonzero_3)
  omega

def V {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (η : F) : Γ :=
  w η ^ 98 * (w (u 0 + u 1) * w (u 0 + u 2) * w (u 0 + u 3)) ^ 28 *
    max (w (u 0 + u 1)) (max (w (u 0 + u 2)) (w (u 0 + u 3))) ^ 14

def field_element_weighted_product {F : Type} [Field F] (u : Fin 4 → F) (η : F) (m : Fin 4) : F :=
  η ^ 98 * ((u 0 + u 1) * (u 0 + u 2) * (u 0 + u 3)) ^ 28 * (u 0 + u m) ^ 14

def valid_index_config {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (η : F) : Prop :=
  (∀ k : Fin 4, k ≠ 0 → w (u 0 + u k) = norm_sup w u) ∧
  (∀ k l : Fin 4, k ≠ l → w (u k) = norm_sup w u → w (u l) = norm_sup w u →
    w (derivative_ratio_valuation_dichotomy_main D (u k / u l) - η * (u k + u l)) < w (η * (u k + u l))) ∧
  (∀ k l : Fin 4, k ≠ l → (w (u k) < norm_sup w u ∨ w (u l) < norm_sup w u) → pp D w u k l < pair_sup D w u)

def choice_admissibility {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : complex_structure_derivation_valuation_complex 2 K F D) (q : S.Dir → F → F) (u : Fin 4 → F) (η : F) : Prop :=
  (∀ k, S.base_valuation (u k) = norm_sup S.base_valuation u) → ∀ (σ : Perm (Fin 4)) (d : S.Dir),
    S.base_valuation (specific_cross_term D (S.δ d) (q d) (u ∘ σ)) < S.base_valuation (η * u 0) ^ 2

theorem delta_one_valuation_le_two {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : approximation_sequence 2 w δ) : w (δ 1) ≤ w 2 := by
  have := hA.mul 1 1
  simp only [mul_one, one_mul, map_one] at this
  have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
  rwa [e, Valuation.map_neg] at this

theorem delta_zero_is_zero_directional_valuation_and_cross_term_bounds {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : approximation_sequence 2 w δ) : δ 0 = 0 := by
  have := hA.mul 0 0
  simp only [mul_zero, zero_mul, map_zero, sub_zero, le_zero_iff] at this
  exact (Valuation.zero_iff w).mp this

theorem delta_neg_one_valuation_le_two {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : approximation_sequence 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h := hA.add 1 (-1)
  simp only [add_neg_cancel, delta_zero_is_zero_directional_valuation_and_cross_term_bounds hA, Valuation.map_neg, map_one, max_self,
    mul_one] at h
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact (Valuation.map_sub _ _ _).trans
    (max_le (by rwa [Valuation.map_neg]) (delta_one_valuation_le_two hA))

theorem formula_directional_valuation_and_cross_term_bounds {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    delta_symbol_half D δ g h = (δ g / g * derivative_ratio_valuation_dichotomy_main D h - δ h / h * derivative_ratio_valuation_dichotomy_main D g) / 2 := by
  unfold delta_symbol_half symbol derivative_ratio_valuation_dichotomy_main
  field_simp

theorem neg_symmetry {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : derivative_ratio_valuation_dichotomy_main D (-g) = derivative_ratio_valuation_dichotomy_main D g := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [map_neg, neg_div_neg_eq]

theorem quotient_rule_directional_valuation_and_cross_term_bounds_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : derivative_ratio_valuation_dichotomy_main D (g / h) = derivative_ratio_valuation_dichotomy_main D g - derivative_ratio_valuation_dichotomy_main D h := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem scaled_valuation_bound_directional_valuation_and_cross_term_bounds {F : Type} [Field F] {w : Valuation F Γ} (h_pow_le_pow_6 : w 2 ≠ 0) {e x : F}
    (he : w e ≤ w 2) : w (e / 2 * x) ≤ w x := by
  rw [map_mul, map_div₀]
  exact mul_le_of_le_one_left zero_le ((div_le_one₀ (zero_lt_iff.mpr h_pow_le_pow_6)).mpr he)

theorem delta_neg_A_symmetry {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : approximation_sequence 2 w δ) {A : F} (h_poly_coeff_nonneg : A ≠ 0) : w (δ (-A) / (-A) - δ A / A) ≤ w 2 := by
  have h := hA.mul (-1) A
  simp only [neg_one_mul, Valuation.map_neg, map_one, one_mul] at h
  have e : δ (-A) / (-A) - δ A / A =
      -((δ (-A) - -1 * δ A - A * δ (-1)) + A * δ (-1)) / A := by
    field_simp
    ring
  have hA' : w A ≠ 0 := (Valuation.ne_zero_iff w).mpr h_poly_coeff_nonneg
  rw [e, map_div₀, Valuation.map_neg, div_le_iff₀ (zero_lt_iff.mpr hA')]
  refine (Valuation.map_add _ _ _).trans (max_le (by simpa [mul_comm] using h) ?_)
  rw [map_mul, mul_comm (w 2)]
  exact mul_le_mul_of_nonneg_left (delta_neg_one_valuation_le_two hA) zero_le

theorem delta_quotient_ratio_bound {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : approximation_sequence 2 w δ) {A B : F} (h_poly_coeff_nonneg : A ≠ 0) (hB0 : B ≠ 0) :
    w (δ (B / A) / (B / A) - (δ B / B - δ A / A)) ≤ w 2 := by
  have h := hA.mul (B / A) A
  rw [div_mul_cancel₀ B h_poly_coeff_nonneg, map_div₀, div_mul_cancel₀ _ ((Valuation.ne_zero_iff w).mpr h_poly_coeff_nonneg)] at h
  have e : δ (B / A) / (B / A) - (δ B / B - δ A / A) =
      -(δ B - B / A * δ A - A * δ (B / A)) / B := by
    field_simp
    ring
  have hB' : w B ≠ 0 := (Valuation.ne_zero_iff w).mpr hB0
  rw [e, map_div₀, Valuation.map_neg, div_le_iff₀ (zero_lt_iff.mpr hB')]
  exact h

theorem delta_inverse_ratio_bound {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : approximation_sequence 2 w δ) {A : F} (h_poly_coeff_nonneg : A ≠ 0) : w (δ (1 / A) / (1 / A) + δ A / A) ≤ w 2 := by
  have h := hA.mul (1 / A) A
  rw [div_mul_cancel₀ 1 h_poly_coeff_nonneg, map_div₀, map_one,
    div_mul_cancel₀ _ ((Valuation.ne_zero_iff w).mpr h_poly_coeff_nonneg), mul_one] at h
  have e : δ (1 / A) / (1 / A) + δ A / A = δ 1 - (δ 1 - 1 / A * δ A - A * δ (1 / A)) := by
    field_simp
    ring
  rw [e]
  exact (Valuation.map_sub _ _ _).trans (max_le (delta_one_valuation_le_two hA) h)


theorem cross_term_negation_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (hA : approximation_sequence 2 w δ) (h_pow_le_pow_6 : w 2 ≠ 0)
    {A B : F} (h_poly_coeff_nonneg : A ≠ 0) (hB0 : B ≠ 0) :
    w (delta_symbol_half D δ (-A) (-B) - delta_symbol_half D δ A B) ≤ max (w (derivative_ratio_valuation_dichotomy_main D A)) (w (derivative_ratio_valuation_dichotomy_main D B)) := by
  have e : delta_symbol_half D δ (-A) (-B) - delta_symbol_half D δ A B =
      (δ (-A) / (-A) - δ A / A) / 2 * derivative_ratio_valuation_dichotomy_main D B - (δ (-B) / (-B) - δ B / B) / 2 * derivative_ratio_valuation_dichotomy_main D A := by
    rw [formula_directional_valuation_and_cross_term_bounds D δ (neg_ne_zero.mpr h_poly_coeff_nonneg) (neg_ne_zero.mpr hB0),
      formula_directional_valuation_and_cross_term_bounds D δ h_poly_coeff_nonneg hB0,
      neg_symmetry, neg_symmetry]
    ring
  rw [e]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · exact (scaled_valuation_bound_directional_valuation_and_cross_term_bounds h_pow_le_pow_6 (delta_neg_A_symmetry hA h_poly_coeff_nonneg)).trans (le_max_right _ _)
  · exact (scaled_valuation_bound_directional_valuation_and_cross_term_bounds h_pow_le_pow_6 (delta_neg_A_symmetry hA hB0)).trans (le_max_left _ _)

theorem cross_term_antisymmetry {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : delta_symbol_half D δ h g = -delta_symbol_half D δ g h := by
  unfold delta_symbol_half symbol
  rw [mul_comm h g]
  ring

theorem cross_term_quotient_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (hA : approximation_sequence 2 w δ) (h_pow_le_pow_6 : w 2 ≠ 0)
    {A B : F} (h_poly_coeff_nonneg : A ≠ 0) (hB0 : B ≠ 0) :
    w (delta_symbol_half D δ (B / A) (1 / A) - delta_symbol_half D δ A B) ≤ max (w (derivative_ratio_valuation_dichotomy_main D A)) (w (derivative_ratio_valuation_dichotomy_main D B)) := by
  have hBA : B / A ≠ 0 := div_ne_zero hB0 h_poly_coeff_nonneg
  have h_a_plus_two_ge_one : 1 / A ≠ 0 := one_div_ne_zero h_poly_coeff_nonneg
  have e : delta_symbol_half D δ (B / A) (1 / A) - delta_symbol_half D δ A B =
      -((δ (B / A) / (B / A) - (δ B / B - δ A / A)) / 2 * derivative_ratio_valuation_dichotomy_main D A)
        - (δ (1 / A) / (1 / A) + δ A / A) / 2 * derivative_ratio_valuation_dichotomy_main D B
        + (δ (1 / A) / (1 / A) + δ A / A) / 2 * derivative_ratio_valuation_dichotomy_main D A := by
    rw [formula_directional_valuation_and_cross_term_bounds D δ hBA h_a_plus_two_ge_one, formula_directional_valuation_and_cross_term_bounds D δ h_poly_coeff_nonneg hB0,
      quotient_rule_directional_valuation_and_cross_term_bounds_2 D hB0 h_poly_coeff_nonneg, quotient_rule_directional_valuation_and_cross_term_bounds_2 D one_ne_zero h_poly_coeff_nonneg]
    have : derivative_ratio_valuation_dichotomy_main D 1 = 0 := by simp [derivative_ratio_valuation_dichotomy_main]
    rw [this]
    ring
  rw [e]
  have t1 := scaled_valuation_bound_directional_valuation_and_cross_term_bounds (x := derivative_ratio_valuation_dichotomy_main D A) h_pow_le_pow_6 (delta_quotient_ratio_bound hA h_poly_coeff_nonneg hB0)
  have t2 := scaled_valuation_bound_directional_valuation_and_cross_term_bounds (x := derivative_ratio_valuation_dichotomy_main D B) h_pow_le_pow_6 (delta_inverse_ratio_bound hA h_poly_coeff_nonneg)
  have bound_on_bind_one_pow_lie_lattice_entry_bounds := scaled_valuation_bound_directional_valuation_and_cross_term_bounds (x := derivative_ratio_valuation_dichotomy_main D A) h_pow_le_pow_6 (delta_inverse_ratio_bound hA h_poly_coeff_nonneg)
  refine (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_sub _ _ _).trans
    (max_le ?_ ?_)) ?_)
  · rw [Valuation.map_neg]
    exact t1.trans (le_max_left _ _)
  · exact t2.trans (le_max_right _ _)
  · exact bound_on_bind_one_pow_lie_lattice_entry_bounds.trans (le_max_left _ _)

theorem cross_term_triple_quotient_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (hA : approximation_sequence 2 w δ) (h_pow_le_pow_6 : w 2 ≠ 0)
    {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    w (delta_symbol_half D δ (b / a) (c / a) - delta_symbol_half D δ (a / c) (b / c)) ≤
      max (w (derivative_ratio_valuation_dichotomy_main D (a / c))) (w (derivative_ratio_valuation_dichotomy_main D (b / c))) := by
  have h := cross_term_quotient_identity D hA h_pow_le_pow_6 (div_ne_zero ha hc) (div_ne_zero hb hc)
  have e1 : b / c / (a / c) = b / a := by field_simp
  have e2 : 1 / (a / c) = c / a := by field_simp
  rwa [e1, e2] at h

theorem cross_term_negation_valuation_equality {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ q : F → F} (hA : approximation_sequence 2 w δ)
    (hF : q_add_mul_structure w δ q) (h_pow_le_pow_6 : w 2 ≠ 0) {A B : F} (h_poly_coeff_nonneg : A ≠ 0) (hB0 : B ≠ 0)
    (h_proj_bound : w (derivative_ratio_valuation_dichotomy_main D A) < w (delta_symbol_half D δ A B)) (h_lt_pair : w (derivative_ratio_valuation_dichotomy_main D B) < w (delta_symbol_half D δ A B)) :
    w (submodule_x D δ q (-A) (-B)) = w (delta_symbol_half D δ A B) ^ 2 := by
  have hj : w (delta_symbol_half D δ (-A) (-B)) = w (delta_symbol_half D δ A B) := by
    have h := cross_term_negation_bound D hA h_pow_le_pow_6 h_poly_coeff_nonneg hB0
    have hlt : w (delta_symbol_half D δ (-A) (-B) - delta_symbol_half D δ A B) < w (delta_symbol_half D δ A B) := h.trans_lt (max_lt h_proj_bound h_lt_pair)
    have : delta_symbol_half D δ (-A) (-B) = delta_symbol_half D δ A B + (delta_symbol_half D δ (-A) (-B) - delta_symbol_half D δ A B) := by ring
    rw [this, Valuation.map_add_eq_of_lt_left _ hlt]
  have hq : ∀ g : F, g ≠ 0 → w (q g / g ^ 2) ≤ 1 := by
    intro g hg
    rw [map_div₀, map_pow]
    exact (div_le_one₀ (zero_lt_iff.mpr (pow_ne_zero 2 ((Valuation.ne_zero_iff w).mpr hg)))).mpr
      (hF.bound g)
  have j_cusp_form_discriminant_decay : ∀ x : F, w x < w (delta_symbol_half D δ A B) → w x ^ 2 < w (delta_symbol_half D δ A B) ^ 2 := fun x hx =>
    pow_lt_pow_left₀ hx zero_le two_ne_zero
  unfold submodule_x
  rw [neg_symmetry, neg_symmetry, add_assoc, add_assoc,
    Valuation.map_add_eq_of_lt_left, map_pow, hj]
  rw [map_pow, hj]
  refine Valuation.map_add_lt _ ?_ (Valuation.map_add_lt _ ?_ ?_)
  · rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left zero_le (hq _ (neg_ne_zero.mpr h_poly_coeff_nonneg))).trans_lt (j_cusp_form_discriminant_decay _ h_lt_pair)
  · rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left zero_le (hq _ (neg_ne_zero.mpr hB0))).trans_lt (j_cusp_form_discriminant_decay _ h_proj_bound)
  · rw [map_mul, sq]
    exact mul_lt_mul'' h_proj_bound h_lt_pair zero_le zero_le

theorem cross_term_valuation_symmetry {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (g h : F) : w (delta_symbol_half D δ h g) = w (delta_symbol_half D δ g h) := by
  rw [cross_term_antisymmetry, Valuation.map_neg]

theorem cross_term_quotient_valuation_equality {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (hA : approximation_sequence 2 w δ) (h_pow_le_pow_6 : w 2 ≠ 0)
    {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h_base_change_neg : w (derivative_ratio_valuation_dichotomy_main D (a / c)) < w (delta_symbol_half D δ (a / c) (b / c)))
    (h_approximation_4 : w (derivative_ratio_valuation_dichotomy_main D (b / c)) < w (delta_symbol_half D δ (a / c) (b / c))) :
    w (delta_symbol_half D δ (b / a) (c / a)) = w (delta_symbol_half D δ (a / c) (b / c)) := by
  have hlt := (cross_term_triple_quotient_bound D hA h_pow_le_pow_6 ha hb hc).trans_lt (max_lt h_base_change_neg h_approximation_4)
  have : delta_symbol_half D δ (b / a) (c / a) =
      delta_symbol_half D δ (a / c) (b / c) + (delta_symbol_half D δ (b / a) (c / a) - delta_symbol_half D δ (a / c) (b / c)) := by ring
  rw [this, Valuation.map_add_eq_of_lt_left _ hlt]

theorem cross_term_triple_permutation_invariance {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (hA : approximation_sequence 2 w δ) (h_pow_le_pow_6 : w 2 ≠ 0)
    {u : Fin 4 → F} (kernel_nonzero_3 : ∀ i, u i ≠ 0) {x y z : Fin 4} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hom : ∀ i j, i ≠ j → w (derivative_ratio_valuation_dichotomy_main D (u i / u j)) < w (delta_symbol_half D δ (u x / u z) (u y / u z)))
    {x' y' z' : Fin 4} (hx' : x' = x ∨ x' = y ∨ x' = z) (hy' : y' = x ∨ y' = y ∨ y' = z)
    (hz' : z' = x ∨ z' = y ∨ z' = z) (h1 : x' ≠ y') (h2 : x' ≠ z') (h3 : y' ≠ z') :
    w (delta_symbol_half D δ (u x' / u z') (u y' / u z')) = w (delta_symbol_half D δ (u x / u z) (u y / u z)) := by
  have c1 : w (delta_symbol_half D δ (u y / u x) (u z / u x)) = w (delta_symbol_half D δ (u x / u z) (u y / u z)) :=
    cross_term_quotient_valuation_equality D hA h_pow_le_pow_6 (kernel_nonzero_3 x) (kernel_nonzero_3 y) (kernel_nonzero_3 z) (hom x z hxz) (hom y z hyz)
  have c2 : w (delta_symbol_half D δ (u z / u y) (u x / u y)) = w (delta_symbol_half D δ (u x / u z) (u y / u z)) :=
    (cross_term_quotient_valuation_equality D hA h_pow_le_pow_6 (kernel_nonzero_3 y) (kernel_nonzero_3 z) (kernel_nonzero_3 x) (by rw [c1]; exact hom y x hxy.symm)
      (by rw [c1]; exact hom z x hxz.symm)).trans c1
  have s0 : w (delta_symbol_half D δ (u y / u z) (u x / u z)) = w (delta_symbol_half D δ (u x / u z) (u y / u z)) :=
    cross_term_valuation_symmetry D w δ _ _
  have s1 : w (delta_symbol_half D δ (u x / u y) (u z / u y)) = w (delta_symbol_half D δ (u x / u z) (u y / u z)) :=
    (cross_term_valuation_symmetry D w δ _ _).trans c2
  have s2 : w (delta_symbol_half D δ (u z / u x) (u y / u x)) = w (delta_symbol_half D δ (u x / u z) (u y / u z)) :=
    (cross_term_valuation_symmetry D w δ _ _).trans c1
  rcases hx' with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl <;>
    rcases hz' with rfl | rfl | rfl <;>
    first | rfl | exact s0 | exact c1 | exact c2 | exact s1 | exact s2 | contradiction

theorem small_valuation_implies_ratio_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (kernel_nonzero_3 : ∀ i, u i ≠ 0) (G : F)
    (h : pair_sup D w u < w ((∏ i, u i) * G ^ 7) / norm_sup w u ^ 4) :
    ∀ i j, i ≠ j → w (derivative_ratio_valuation_dichotomy_main D (u i / u j)) < w G := by
  intro i j hij
  by_contra hle
  rw [not_lt] at hle
  have hn : 0 < norm_sup w u := lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (kernel_nonzero_3 i)))
    (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i))
  have hpp : pp D w u i j ≤ pair_sup D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  have hP : w (∏ i, u i) ≤ w (u i) * w (u j) * norm_sup w u ^ 2 := by
    rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      ← mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    have := Finset.prod_le_pow_card ((Finset.univ.erase i).erase j) (fun i => w (u i)) (norm_sup w u)
      (fun x _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ x))
    rwa [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at this
  have h1 : w ((∏ i, u i) * G ^ 7) / norm_sup w u ^ 4 ≤
      w (u i) * w (u j) * norm_sup w u ^ 2 * w (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ^ 7 / norm_sup w u ^ 4 := by
    rw [map_mul, map_pow, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (mul_le_mul' hP (pow_le_pow_left₀ zero_le hle 7)) zero_le
  have h2 : w (u i) * w (u j) * norm_sup w u ^ 2 * w (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ^ 7 / norm_sup w u ^ 4 =
      pp D w u i j := by
    have := hn.ne'
    unfold pp
    rw [map_mul, map_mul, map_pow]
    field_simp
  exact absurd (hpp.trans_lt (h.trans_le (h1.trans h2.le))) (lt_irrefl _)

theorem bijective_invariance_2 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    {f : Fin 4 → Fin 4} (hf : Function.Bijective f) : norm_sup w (u ∘ f) = norm_sup w u := by
  unfold norm_sup
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (f i))
  · refine Finset.sup_le fun i _ => ?_
    obtain ⟨i', rfl⟩ := hf.2 i
    exact Finset.le_sup (f := fun i => w ((u ∘ f) i)) (Finset.mem_univ i')

theorem bijective_invariance {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : sub_equiv_inductive D u) {f : Fin 4 → Fin 4}
    (hf : Function.Bijective f) : sub_equiv_inductive D (u ∘ f) where
  eq := by
    rw [← hu.eq]
    exact hf.sum_comp u
  ne := fun i => hu.ne (f i)
  off := fun i j hij => hu.off (f i) (f j) (hf.1.ne hij)
  coprime_quadruple_derivative_nonzero := by
    obtain ⟨i, j, h⟩ := hu.coprime_quadruple_derivative_nonzero
    obtain ⟨i', rfl⟩ := hf.2 i
    obtain ⟨j', rfl⟩ := hf.2 j
    exact ⟨i', j', h⟩

theorem pp_bijective_reindex {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) {f : Fin 4 → Fin 4}
    (hf : Function.Bijective f) (a b : Fin 4) : pp D w (u ∘ f) a b = pp D w u (f a) (f b) := by
  unfold pp
  rw [bijective_invariance_2 w u hf]
  rfl

theorem pp_symmetry_directional_valuation_and_cross_term_bounds_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (kernel_nonzero_3 : ∀ i, u i ≠ 0)
    (a b : Fin 4) : pp D w u a b = pp D w u b a := by
  unfold pp
  have e : derivative_ratio_valuation_dichotomy_main D (u b / u a) = -derivative_ratio_valuation_dichotomy_main D (u a / u b) := by
    rw [quotient_rule_directional_valuation_and_cross_term_bounds_2 D (kernel_nonzero_3 b) (kernel_nonzero_3 a), quotient_rule_directional_valuation_and_cross_term_bounds_2 D (kernel_nonzero_3 a) (kernel_nonzero_3 b)]
    ring
  rw [e, Odd.neg_pow (by decide), mul_neg, Valuation.map_neg, mul_comm (u b)]

theorem permutation_invariant_directional_valuation_and_cross_term_bounds_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) {f : Fin 4 → Fin 4}
    (hf : Function.Bijective f) : pair_sup D w (u ∘ f) = pair_sup D w u := by
  unfold pair_sup
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [pp_bijective_reindex D w u hf]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (f c.1, f c.2))
  · refine Finset.sup_le fun c _ => ?_
    obtain ⟨a, ha⟩ := hf.2 c.1
    obtain ⟨b, hb⟩ := hf.2 c.2
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ f) c.1 c.2)
      (Finset.mem_univ (a, b))
    refine le_trans (le_of_eq ?_) this
    show pp D w u c.1 c.2 = pp D w (u ∘ f) a b
    rw [pp_bijective_reindex D w u hf, ha, hb]

theorem pairwise_max_formula {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) {f : Fin 4 → Fin 4}
    (hf : Function.Bijective f) :
    cross_pair_norm D w (u ∘ f) = max (pp D w u (f 0) (f 1)) (pp D w u (f 2) (f 3)) := by
  unfold cross_pair_norm
  rw [pp_bijective_reindex D w u hf, pp_bijective_reindex D w u hf]

theorem fin4_pair_partition_classification : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    (((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) ∧ ((c = 2 ∧ d = 3) ∨ (c = 3 ∧ d = 2))) ∨
    (((a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)) ∧ ((c = 0 ∧ d = 1) ∨ (c = 1 ∧ d = 0))) ∨
    (((a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)) ∧ ((c = 1 ∧ d = 3) ∨ (c = 3 ∧ d = 1))) ∨
    (((a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1)) ∧ ((c = 0 ∧ d = 2) ∨ (c = 2 ∧ d = 0))) ∨
    (((a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0)) ∧ ((c = 1 ∧ d = 2) ∨ (c = 2 ∧ d = 1))) ∨
    (((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) ∧ ((c = 0 ∧ d = 3) ∨ (c = 3 ∧ d = 0))) := by
  intro a b c d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp

theorem not_less_than {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (kernel_nonzero_3 : ∀ i, u i ≠ 0)
    (morphism_evaluation_at_points : ¬ exists_small_pair D w u) (π : Perm (Fin 4)) : ¬ cross_pair_norm D w (u ∘ π) < pair_sup D w u := by
  intro hlt
  have inj := π.injective
  have hj := fin4_pair_partition_classification (π 0) (π 1) (π 2) (π 3)
    (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
    (inj.ne (by decide)) (inj.ne (by decide))
  rw [pairwise_max_formula D w u π.bijective] at hlt
  have perm_cond_apply : ∀ a b x y : Fin 4, ((a = x ∧ b = y) ∨ (a = y ∧ b = x)) →
      pp D w u a b = pp D w u x y := by
    rintro a b x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact pp_symmetry_directional_valuation_and_cross_term_bounds_2 D w kernel_nonzero_3 _ _
  have t0 : cross_pair_norm D w (good_tuple_drop 0 u) = max (pp D w u 0 1) (pp D w u 2 3) := by
    rw [show good_tuple_drop 0 u = u ∘ swap (1 : Fin 4) 1 from rfl,
      pairwise_max_formula D w u (swap (1 : Fin 4) 1).bijective]
    simp
  have t1 : cross_pair_norm D w (good_tuple_drop 1 u) = max (pp D w u 0 2) (pp D w u 1 3) := by
    rw [show good_tuple_drop 1 u = u ∘ swap (1 : Fin 4) 2 from rfl,
      pairwise_max_formula D w u (swap (1 : Fin 4) 2).bijective]
    simp [Equiv.swap_apply_of_ne_of_ne]
  have t2 : cross_pair_norm D w (good_tuple_drop 2 u) = max (pp D w u 0 3) (pp D w u 1 2) := by
    rw [show good_tuple_drop 2 u = u ∘ swap (1 : Fin 4) 3 from rfl,
      pairwise_max_formula D w u (swap (1 : Fin 4) 3).bijective]
    simp [Equiv.swap_apply_of_ne_of_ne, pp_symmetry_directional_valuation_and_cross_term_bounds_2 D w kernel_nonzero_3 2 1]
  apply morphism_evaluation_at_points
  rcases hj with ⟨hab, hcd⟩ | ⟨hab, hcd⟩ | ⟨hab, hcd⟩ | ⟨hab, hcd⟩ | ⟨hab, hcd⟩ | ⟨hab, hcd⟩ <;>
    rw [perm_cond_apply _ _ _ _ hab, perm_cond_apply _ _ _ _ hcd] at hlt
  · exact ⟨0, by rw [t0]; exact hlt⟩
  · exact ⟨0, by rw [t0, max_comm]; exact hlt⟩
  · exact ⟨1, by rw [t1]; exact hlt⟩
  · exact ⟨1, by rw [t1, max_comm]; exact hlt⟩
  · exact ⟨2, by rw [t2]; exact hlt⟩
  · exact ⟨2, by rw [t2, max_comm]; exact hlt⟩

theorem min_valuation_attained_twice {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : sub_equiv_inductive D u) (w : Valuation F Γ) (l : Fin 4)
    (hl : w (u l) = norm_sup w u) : ∃ m, m ≠ l ∧ w (u m) = norm_sup w u := by
  by_contra h
  push Not at h
  have hlt : ∀ m ∈ Finset.univ.erase l, w (u m) < norm_sup w u := by
    intro m hm
    exact lt_of_le_of_ne (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ m))
      (h m (Finset.ne_of_mem_erase hm))
  have e : u l = -∑ i ∈ Finset.univ.erase l, u i := by
    rw [eq_neg_iff_add_eq_zero, Finset.add_sum_erase _ _ (Finset.mem_univ l)]
    exact hu.eq
  have h0 : norm_sup w u ≠ 0 := by
    rw [← hl]
    exact (Valuation.ne_zero_iff w).mpr (hu.ne l)
  have := Valuation.map_sum_lt w h0 hlt
  rw [← Valuation.map_neg, ← e, hl] at this
  exact lt_irrefl _ this

theorem fin4_exists_fourth_element : ∀ k l m : Fin 4, ∃ x, x ≠ k ∧ x ≠ l ∧ x ≠ m := by
  decide

theorem fin4_perm_surjective_covering (σ : Perm (Fin 4)) (y : Fin 4) (hy : y ≠ σ 0) :
    y = σ 1 ∨ y = σ 2 ∨ y = σ 3 := by
  obtain ⟨i, rfl⟩ := σ.surjective y
  fin_cases i <;> simp_all

theorem fin4_pairwise_distinct_injective {l k x m : Fin 4} (h1 : l ≠ k) (h2 : l ≠ x) (h3 : l ≠ m) (h4 : k ≠ x)
    (h5 : k ≠ m) (reduction_coordinate_height_dichotomy : x ≠ m) : Function.Injective ![l, k, x, m] := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all

theorem swapped_tuple_bound (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hA : approximation_sequence 2 w δ) (hF : q_add_mul_structure w δ q) (hw : ∀ g, valuation_int_part (w g) = 0)
    (h_last_component_3 : main_arithmetic_geometry_results D w δ q u) (morphism_evaluation_at_points : ¬ exists_small_pair D w u) (hO : ¬ all_sums_small w u) :
    ∀ k, product_weight D w δ (u ∘ swap 0 k) ≤ pair_sup D w u := by
  obtain ⟨⟨-, -, many_hyp_implies, -⟩, -⟩ := hL
  have kernel_nonzero_3 := hu.ne
  have h_pow_le_pow_6 : w 2 ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero (algebraMap K F)).mpr two_ne_zero
    exact (Valuation.ne_zero_iff w).mpr (by rw [← map_ofNat (algebraMap K F) 2]; exact h)
  let J : Fin 4 → F := fun k => delta_symbol_half D δ ((u ∘ swap 0 k) 1 / (u ∘ swap 0 k) 3)
    ((u ∘ swap 0 k) 2 / (u ∘ swap 0 k) 3)
  have hjk : ∀ k, product_weight D w δ (u ∘ swap 0 k) = w ((∏ i, u i) * J k ^ 7) / norm_sup w u ^ 4 := by
    intro k
    have hp : ∏ i, (u ∘ swap 0 k) i = ∏ i, u i := Equiv.prod_comp (swap 0 k) u
    unfold product_weight
    rw [bijective_invariance_2 w u (swap 0 k).bijective, hp]
  have quadratic_form_real_part_nonnegativity : norm_sup w u ≠ 0 := by
    refine ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (kernel_nonzero_3 0))) ?_)
    exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
  by_contra hcon
  push Not at hcon
  obtain ⟨drop_first_var_aeval, transition_matrix_existence⟩ := hcon
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ
    (fun k => product_weight D w δ (u ∘ swap 0 k)) Finset.univ_nonempty
  have h_det_norm_lower_bound : pair_sup D w u < product_weight D w δ (u ∘ swap 0 k) := transition_matrix_existence.trans_le (hk drop_first_var_aeval (Finset.mem_univ _))
  have hom := small_valuation_implies_ratio_bound D w u kernel_nonzero_3 (J k) (by rw [← hjk]; exact h_det_norm_lower_bound)
  by_cases term_kkkmqk : w (u k) = norm_sup w u
  · have h_sigma_exists : (swap (0 : Fin 4) k) 0 = k := swap_apply_left 0 k
    have h0 : w ((u ∘ swap 0 k) 0) = norm_sup w u := by simpa [h_sigma_exists] using term_kkkmqk
    have hIs : solution_form D w δ q (u ∘ swap 0 k) (specific_cross_term D δ q (u ∘ swap 0 k) / (u ∘ swap 0 k) 0) := by
      refine Or.inr ⟨fun i hN => ?_, Or.inl ⟨?_, rfl⟩⟩
      · have := hN.1
        rw [show good_tuple_drop i (u ∘ swap 0 k) = u ∘ ((swap (1 : Fin 4) i.succ).trans (swap 0 k)) from rfl,
          permutation_invariant_directional_valuation_and_cross_term_bounds_2 D w u ((swap (1 : Fin 4) i.succ).trans (swap 0 k)).bijective] at this
        exact not_less_than D w kernel_nonzero_3 morphism_evaluation_at_points _ this
      · rw [bijective_invariance_2 w u (swap 0 k).bijective]
        exact h0
    have ideal_restriction_norm_bound := h_last_component_3 (swap 0 k) _ hIs
    have h_matrix_eq : total_rank_sum D w δ u = product_weight D w δ (u ∘ swap 0 k) ^ 14 := by
      rw [total_rank_sum, dif_neg morphism_evaluation_at_points]
      congr 1
      apply le_antisymm
      · exact max_le h_det_norm_lower_bound.le (Finset.sup_le fun l _ => hk l (Finset.mem_univ l))
      · exact le_max_of_le_right
          (Finset.le_sup (f := fun l => product_weight D w δ (u ∘ swap 0 l)) (Finset.mem_univ k))
    have group_convolution_form : w (specific_cross_term D δ q (u ∘ swap 0 k)) = w (J k) ^ 2 := by
      unfold specific_cross_term
      rw [neg_div, neg_div]
      exact cross_term_negation_valuation_equality D hA hF h_pow_le_pow_6 (div_ne_zero (kernel_nonzero_3 _) (kernel_nonzero_3 _))
        (div_ne_zero (kernel_nonzero_3 _) (kernel_nonzero_3 _)) (hom _ _ ((swap 0 k).injective.ne (by decide)))
        (hom _ _ ((swap 0 k).injective.ne (by decide)))
    have norm_sq_eq_x : valuation_lt_r w (u ∘ swap 0 k) (specific_cross_term D δ q (u ∘ swap 0 k) / (u ∘ swap 0 k) 0) =
        product_weight D w δ (u ∘ swap 0 k) ^ 14 := by
      have hp : ∏ i, (u ∘ swap 0 k) i = ∏ i, u i := Equiv.prod_comp (swap 0 k) u
      rw [hjk k]
      unfold valuation_lt_r
      rw [hp]
      simp only [map_div₀, map_mul, map_pow]
      rw [group_convolution_form, h0]
      field_simp
    rw [h_matrix_eq, norm_sq_eq_x] at ideal_restriction_norm_bound
    exact lt_irrefl _ ideal_restriction_norm_bound
  · obtain ⟨l, -, hl⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => w (u i))
    have hl' : w (u l) = norm_sup w u := hl.symm
    obtain ⟨m, hml, hm⟩ := min_valuation_attained_twice hu w l hl'
    have hlk : l ≠ k := fun h => term_kkkmqk (h ▸ hl')
    have main_conjunction_third_group_holds : m ≠ k := fun h => term_kkkmqk (h ▸ hm)
    obtain ⟨x, hxk, hxl, hxm⟩ := fin4_exists_fourth_element k l m
    have hfi := fin4_pairwise_distinct_injective hlk hxl.symm hml.symm hxk.symm main_conjunction_third_group_holds.symm hxm
    have hf : Function.Bijective ![l, k, x, m] := Finite.injective_iff_bijective.mp hfi
    have cover : ∀ y, y ≠ l → y = k ∨ y = x ∨ y = m := by
      intro y hy
      obtain ⟨i, rfl⟩ := hf.2 y
      fin_cases i <;> simp_all
    have hK : w (u k * delta_symbol_half D δ (u k / u m) (u x / u m) + u l * delta_symbol_half D δ (u l / u m) (u x / u m)) ≤
        w (u m * derivative_ratio_valuation_dichotomy_main D (u x / u m)) :=
      (many_hyp_implies K F D (u ∘ ![l, k, x, m]) (bijective_invariance hu hf) w δ q h2 hA hF
        (by rw [bijective_invariance_2 w u hf]; exact hm)).1
    have hV : w (delta_symbol_half D δ (u l / u m) (u x / u m)) = w (J k) :=
      cross_term_triple_permutation_invariance D hA h_pow_le_pow_6 kernel_nonzero_3 (x := (swap 0 k) 1) (y := (swap 0 k) 2) (z := (swap 0 k) 3)
        ((swap 0 k).injective.ne (by decide)) ((swap 0 k).injective.ne (by decide))
        ((swap 0 k).injective.ne (by decide)) hom
        (fin4_perm_surjective_covering (swap 0 k) l (by rw [swap_apply_left]; exact hlk))
        (fin4_perm_surjective_covering (swap 0 k) x (by rw [swap_apply_left]; exact hxk))
        (fin4_perm_surjective_covering (swap 0 k) m (by rw [swap_apply_left]; exact main_conjunction_third_group_holds))
        hxl.symm hml.symm hxm
    have hV0 : 0 < w (J k) := lt_of_le_of_lt zero_le (hom l m hml.symm)
    have hlt : w (u m * derivative_ratio_valuation_dichotomy_main D (u x / u m)) < w (u l * delta_symbol_half D δ (u l / u m) (u x / u m)) := by
      rw [map_mul, map_mul, hm, hl', hV]
      exact mul_lt_mul_of_pos_left (hom x m hxm) (zero_lt_iff.mpr quadratic_form_real_part_nonnegativity)
    have heq : w (u k * delta_symbol_half D δ (u k / u m) (u x / u m)) =
        w (u l * delta_symbol_half D δ (u l / u m) (u x / u m)) := by
      have h1 := hK.trans_lt hlt
      have e : u k * delta_symbol_half D δ (u k / u m) (u x / u m) = -(u l * delta_symbol_half D δ (u l / u m) (u x / u m)) +
          (u k * delta_symbol_half D δ (u k / u m) (u x / u m) + u l * delta_symbol_half D δ (u l / u m) (u x / u m)) := by ring
      rw [e, Valuation.map_add_eq_of_lt_left _ (by rwa [Valuation.map_neg]), Valuation.map_neg]
    have hWV : w (J k) < w (delta_symbol_half D δ (u k / u m) (u x / u m)) := by
      by_contra hle
      rw [not_lt] at hle
      have hk' : w (u k) < norm_sup w u :=
        lt_of_le_of_ne (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k)) term_kkkmqk
      rw [map_mul, map_mul, hl', hV] at heq
      have := (mul_le_mul_of_nonneg_left hle zero_le).trans_lt (mul_lt_mul_of_pos_right hk' hV0)
      rw [heq] at this
      exact lt_irrefl _ this
    have hom' : ∀ i j, i ≠ j → w (derivative_ratio_valuation_dichotomy_main D (u i / u j)) <
        w (delta_symbol_half D δ (u k / u m) (u x / u m)) := fun i j h => (hom i j h).trans hWV
    have h_last_bound : ∀ i : Fin 4, i ≠ 0 → (swap 0 l) i ≠ l := fun i hi => by
      rw [← swap_apply_left (0 : Fin 4) l]
      exact (swap 0 l).injective.ne hi
    have param_ineq_result : w (J l) = w (delta_symbol_half D δ (u k / u m) (u x / u m)) :=
      cross_term_triple_permutation_invariance D hA h_pow_le_pow_6 kernel_nonzero_3 hxk.symm main_conjunction_third_group_holds.symm hxm hom'
        (cover _ (h_last_bound _ (by decide)))
        (cover _ (h_last_bound _ (by decide)))
        (cover _ (h_last_bound _ (by decide)))
        ((swap 0 l).injective.ne (by decide)) ((swap 0 l).injective.ne (by decide))
        ((swap 0 l).injective.ne (by decide))
    have hP : 0 < w (∏ i, u i) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr
      (Finset.prod_ne_zero_iff.mpr fun i _ => kernel_nonzero_3 i))
    have h_max_lt : product_weight D w δ (u ∘ swap 0 k) < product_weight D w δ (u ∘ swap 0 l) := by
      rw [hjk, hjk, map_mul, map_mul, map_pow, map_pow, param_ineq_result, div_eq_mul_inv, div_eq_mul_inv]
      exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
        (pow_lt_pow_left₀ hWV zero_le (by norm_num)) hP)
        (zero_lt_iff.mpr (inv_ne_zero (pow_ne_zero 4 quadratic_form_real_part_nonnegativity)))
    exact absurd (hk l (Finset.mem_univ l)) (not_le.mpr h_max_lt)

theorem valuation_two_mul_strict_directional_valuation_and_cross_term_bounds {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {x : F}
    {g : Γ} (hx : w x ≤ g) (hg : g ≠ 0) : w (2 * x) < g := by
  rw [map_mul]
  calc w 2 * w x ≤ w 2 * g := mul_le_mul_of_nonneg_left hx zero_le
    _ < g := mul_lt_of_lt_one_left (zero_lt_iff.mpr hg) h2

theorem ordered_group_left_cancel_mul {a b c : Γ} (h : a * b < a * c) : b < c :=
  lt_of_mul_lt_mul_left h zero_le

theorem equal_valuation_sum_pairwise_strict {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    (V : Fin 4 → F) (N : Γ) (hN : N ≠ 0) (hV : ∀ i, w (V i) = N)
    (hs : V 0 + V 1 + V 2 + V 3 = 0) (height_zero_one_bound : w (V 0 + V 1) < N) (h_height_bound_7 : w (V 0 + V 2) < N)
    (h12 : w (V 1 + V 2) < N) : ∀ i j, w (V i + V j) < N := by
  have hii : ∀ i, w (V i + V i) < N := fun i => by
    rw [← two_mul]; exact valuation_two_mul_strict_directional_valuation_and_cross_term_bounds w h2 (hV i).le hN
  have sum_ne_zero : w (V 0 + V 3) < N := by
    rw [show V 0 + V 3 = -(V 1 + V 2) by linear_combination hs, Valuation.map_neg]; exact h12
  have h13 : w (V 1 + V 3) < N := by
    rw [show V 1 + V 3 = -(V 0 + V 2) by linear_combination hs, Valuation.map_neg]; exact h_height_bound_7
  have h23 : w (V 2 + V 3) < N := by
    rw [show V 2 + V 3 = -(V 0 + V 1) by linear_combination hs, Valuation.map_neg]; exact height_zero_one_bound
  have eval_sum_result : w (V 1 + V 0) < N := by rw [add_comm]; exact height_zero_one_bound
  have h_pow_le_pow_6 : w (V 2 + V 0) < N := by rw [add_comm]; exact h_height_bound_7
  have t_pow_bound : w (V 3 + V 0) < N := by rw [add_comm]; exact sum_ne_zero
  have h21 : w (V 2 + V 1) < N := by rw [add_comm]; exact h12
  have h31 : w (V 3 + V 1) < N := by rw [add_comm]; exact h13
  have h32 : w (V 3 + V 2) < N := by rw [add_comm]; exact h23
  intro i j
  fin_cases i <;> fin_cases j <;> first | exact hii _ | assumption

theorem existence_of_eta_correction {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    (V P : Fin 4 → F) (N ε : Γ) (hN : N ≠ 0) (hε : ε ≠ 0) (hV : ∀ i, w (V i) = N)
    (hs : V 0 + V 1 + V 2 + V 3 = 0) (h_theta : P 3 = 0)
    (hR1 : V 0 * P 0 + V 1 * P 1 + V 2 * P 2 = 0)
    (hp0 : w (P 0) = ε) (hp : ∀ i, w (P i) ≤ ε) (valuation_compat : w (P 1 - P 2 + P 0) < ε)
    (jac_det_field : ε ≤ max (w (P 0 - P 1)) (w (P 2 - P 3)))
    (hZ2 : ε ≤ max (w (P 0 - P 2)) (w (P 1 - P 3)))
    (hO : ∃ i j, ¬ w (V i + V j) < N) :
    ∃ η, ∀ k l, k ≠ l → w (V k + V l) = N ∧
      w ((P k - P l) - η * (V k + V l)) < w (η * (V k + V l)) := by
  have h_structural_bound : N * ε ≠ 0 := mul_ne_zero hN hε
  have hε0 : 0 < ε := zero_lt_iff.mpr hε
  have valuation_bound_submodule_2 : 0 < N := zero_lt_iff.mpr hN
  have hle : ∀ i j, w (V i + V j) ≤ N := fun i j =>
    Valuation.map_add_le w (hV i).le (hV j).le
  set e := P 1 - P 2 + P 0 with he
  have hX : w ((V 1 + V 2) * P 2 + (V 0 + V 1) * P 0) < N * ε := by
    rw [show (V 1 + V 2) * P 2 + (V 0 + V 1) * P 0 = 2 * (V 1 * P 0) - V 1 * e by
      rw [he]; linear_combination hR1]
    refine Valuation.map_sub_lt w (valuation_two_mul_strict_directional_valuation_and_cross_term_bounds w h2 ?_ h_structural_bound) ?_
    · rw [map_mul, hV, hp0]
    · rw [map_mul, hV]; exact mul_lt_mul_of_pos_left valuation_compat valuation_bound_submodule_2
  have H_product_rule : ∀ a b : F, w a < N → w b ≤ ε → w (a * b) < N * ε := fun a b ha hb => by
    rw [map_mul]
    calc w a * w b ≤ w a * ε := mul_le_mul_of_nonneg_left hb zero_le
      _ < N * ε := mul_lt_mul_of_pos_right ha hε0
  have term_kkkmqk : ∀ a b : F, w a = N → w (a * b) < N * ε → w b < ε := fun a b ha h => by
    rw [map_mul, ha] at h; exact ordered_group_left_cancel_mul h
  have h12 : w (V 1 + V 2) = N := by
    refine le_antisymm (hle 1 2) (not_lt.mp fun h12 => ?_)
    have height_zero_one_bound : w (V 0 + V 1) < N := by
      have : w ((V 0 + V 1) * P 0) < N * ε := by
        rw [show (V 0 + V 1) * P 0 =
          ((V 1 + V 2) * P 2 + (V 0 + V 1) * P 0) - (V 1 + V 2) * P 2 by ring]
        exact Valuation.map_sub_lt w hX (H_product_rule _ _ h12 (hp 2))
      rw [map_mul, hp0] at this
      exact lt_of_mul_lt_mul_right this hε0.le
    have h_height_bound_7 : w (V 0 + V 2) < N := by
      rw [show V 0 + V 2 = (V 0 + V 1) - (V 1 + V 2) + 2 * V 2 by ring]
      exact Valuation.map_add_lt w (Valuation.map_sub_lt w height_zero_one_bound h12)
        (valuation_two_mul_strict_directional_valuation_and_cross_term_bounds w h2 (hV 2).le hN)
    obtain ⟨i, j, hij⟩ := hO
    exact hij (equal_valuation_sum_pairwise_strict w h2 V N hN hV hs height_zero_one_bound h_height_bound_7 h12 i j)
  have h_height_bound_7 : w (V 0 + V 2) = N := by
    refine le_antisymm (hle 0 2) (not_lt.mp fun h_height_bound_7 => ?_)
    have pfaffian_as_determinant_of_submatrix : w (P 2 + P 0) < ε := by
      refine term_kkkmqk (V 1 + V 2) _ h12 ?_
      rw [show (V 1 + V 2) * (P 2 + P 0) = ((V 1 + V 2) * P 2 + (V 0 + V 1) * P 0)
        - (V 0 + V 2) * P 0 + 2 * (V 2 * P 0) by ring]
      refine Valuation.map_add_lt w (Valuation.map_sub_lt w hX (H_product_rule _ _ h_height_bound_7 (hp 0))) ?_
      exact valuation_two_mul_strict_directional_valuation_and_cross_term_bounds w h2 (by rw [map_mul, hV, hp0]) h_structural_bound
    have ha : w (P 0 - P 2) < ε := by
      rw [show P 0 - P 2 = (P 2 + P 0) - 2 * P 2 by ring]
      exact Valuation.map_sub_lt w pfaffian_as_determinant_of_submatrix (valuation_two_mul_strict_directional_valuation_and_cross_term_bounds w h2 (hp 2) hε)
    have hb : w (P 1 - P 3) < ε := by
      rw [h_theta, sub_zero, show P 1 = e + (P 2 + P 0) - 2 * P 0 by rw [he]; ring]
      exact Valuation.map_sub_lt w (Valuation.map_add_lt w valuation_compat pfaffian_as_determinant_of_submatrix)
        (valuation_two_mul_strict_directional_valuation_and_cross_term_bounds w h2 (hp 0) hε)
    exact absurd hZ2 (not_le.mpr (max_lt ha hb))
  have height_zero_one_bound : w (V 0 + V 1) = N := by
    refine le_antisymm (hle 0 1) (not_lt.mp fun height_zero_one_bound => ?_)
    have hb : w (P 2) < ε := by
      refine term_kkkmqk (V 1 + V 2) _ h12 ?_
      rw [show (V 1 + V 2) * P 2 =
        ((V 1 + V 2) * P 2 + (V 0 + V 1) * P 0) - (V 0 + V 1) * P 0 by ring]
      exact Valuation.map_sub_lt w hX (H_product_rule _ _ height_zero_one_bound (hp 0))
    have ha : w (P 0 - P 1) < ε := by
      rw [show P 0 - P 1 = 2 * P 0 - e - P 2 by rw [he]; ring]
      exact Valuation.map_sub_lt w
        (Valuation.map_sub_lt w (valuation_two_mul_strict_directional_valuation_and_cross_term_bounds w h2 (hp 0) hε) valuation_compat) hb
    exact absurd jac_det_field (not_le.mpr (max_lt ha (by rw [h_theta, sub_zero]; exact hb)))
  have sum_ne_zero : w (V 0 + V 3) = N := by
    rw [show V 0 + V 3 = -(V 1 + V 2) by linear_combination hs, Valuation.map_neg, h12]
  have h13 : w (V 1 + V 3) = N := by
    rw [show V 1 + V 3 = -(V 0 + V 2) by linear_combination hs, Valuation.map_neg, h_height_bound_7]
  have h23 : w (V 2 + V 3) = N := by
    rw [show V 2 + V 3 = -(V 0 + V 1) by linear_combination hs, Valuation.map_neg, height_zero_one_bound]
  have nonzero_sum : V 0 + V 3 ≠ 0 := by
    intro h; rw [h, map_zero] at sum_ne_zero; exact hN sum_ne_zero.symm
  refine ⟨P 0 / (V 0 + V 3), ?_⟩
  set η := P 0 / (V 0 + V 3) with eta_def
  have h_cc_nonzero : P 0 = η * (V 0 + V 3) := by rw [eta_def, div_mul_cancel₀ _ nonzero_sum]
  have h_scaled_eq : w η * N = ε := by rw [eta_def, map_div₀, sum_ne_zero, hp0, div_mul_cancel₀ _ hN]
  have h_t_n_sq_le_p : ∀ x : F, w x = N → w (2 * (η * x)) < ε := fun x hx =>
    valuation_two_mul_strict_directional_valuation_and_cross_term_bounds w h2 (by rw [map_mul, hx, h_scaled_eq]) hε
  have h_diff_lt_eps : w ((P 2 - η * (V 2 + V 3)) - (P 1 - η * (V 1 + V 3))) < ε := by
    rw [show (P 2 - η * (V 2 + V 3)) - (P 1 - η * (V 1 + V 3)) = -(2 * (η * V 2)) - e by
      rw [he]; linear_combination h_cc_nonzero + η * hs]
    exact Valuation.map_sub_lt w (by rw [Valuation.map_neg]; exact h_t_n_sq_le_p _ (hV 2)) valuation_compat
  have hQ : w (V 0 * V 1 + V 0 * V 2 + V 1 * V 2) ≤ N * N := by
    refine Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_ <;>
      rw [map_mul, hV, hV]
  have moller_column_decomposition : w (P 1 - η * (V 1 + V 3)) < ε := by
    refine term_kkkmqk (V 1 + V 2) _ h12 ?_
    rw [show (V 1 + V 2) * (P 1 - η * (V 1 + V 3)) =
      2 * (η * (V 0 * V 1 + V 0 * V 2 + V 1 * V 2))
        - V 2 * ((P 2 - η * (V 2 + V 3)) - (P 1 - η * (V 1 + V 3))) by
      linear_combination hR1 - V 0 * h_cc_nonzero - η * (V 0 + V 1 + V 2) * hs]
    refine Valuation.map_sub_lt w (valuation_two_mul_strict_directional_valuation_and_cross_term_bounds w h2 ?_ h_structural_bound) ?_
    · rw [map_mul]
      calc w η * w (V 0 * V 1 + V 0 * V 2 + V 1 * V 2) ≤ w η * (N * N) :=
            mul_le_mul_of_nonneg_left hQ zero_le
        _ = N * ε := by rw [← mul_assoc, h_scaled_eq, mul_comm]
    · rw [map_mul, hV]; exact mul_lt_mul_of_pos_left h_diff_lt_eps valuation_bound_submodule_2
  have modular_difference_expression_derivative : w (P 2 - η * (V 2 + V 3)) < ε := by
    rw [show P 2 - η * (V 2 + V 3) = (P 1 - η * (V 1 + V 3)) +
      ((P 2 - η * (V 2 + V 3)) - (P 1 - η * (V 1 + V 3))) by ring]
    exact Valuation.map_add_lt w moller_column_decomposition h_diff_lt_eps
  have hd : ∀ k, w (P k - η * (V k + V 3)) < ε := by
    intro k
    fin_cases k
    · show w (P 0 - η * (V 0 + V 3)) < ε
      rw [← h_cc_nonzero, sub_self, map_zero]; exact hε0
    · exact moller_column_decomposition
    · exact modular_difference_expression_derivative
    · show w (P 3 - η * (V 3 + V 3)) < ε
      rw [h_theta, zero_sub, Valuation.map_neg, ← two_mul, mul_left_comm]
      exact h_t_n_sq_le_p _ (hV 3)
  have hsum : ∀ k l, k ≠ l → w (V k + V l) = N := by
    have eval_sum_result : w (V 1 + V 0) = N := by rw [add_comm]; exact height_zero_one_bound
    have h_pow_le_pow_6 : w (V 2 + V 0) = N := by rw [add_comm]; exact h_height_bound_7
    have t_pow_bound : w (V 3 + V 0) = N := by rw [add_comm]; exact sum_ne_zero
    have h21 : w (V 2 + V 1) = N := by rw [add_comm]; exact h12
    have h31 : w (V 3 + V 1) = N := by rw [add_comm]; exact h13
    have h32 : w (V 3 + V 2) = N := by rw [add_comm]; exact h23
    intro k l exists_compatible_beta
    fin_cases k <;> fin_cases l <;> first | exact absurd rfl exists_compatible_beta | assumption
  intro k l exists_compatible_beta
  refine ⟨hsum k l exists_compatible_beta, ?_⟩
  rw [map_mul, hsum k l exists_compatible_beta, h_scaled_eq]
  rw [show (P k - P l) - η * (V k + V l) = (P k - η * (V k + V 3)) - (P l - η * (V l + V 3))
    - 2 * (η * V l) by ring]
  exact Valuation.map_sub_lt w (Valuation.map_sub_lt w (hd k) (hd l)) (h_t_n_sq_le_p _ (hV l))

theorem quotient_rule_directional_valuation_and_cross_term_bounds_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    derivative_ratio_valuation_dichotomy_main D (g / h) = derivative_ratio_valuation_dichotomy_main D g - derivative_ratio_valuation_dichotomy_main D h := by
  simp only [derivative_ratio_valuation_dichotomy_main, Derivation.leibniz_div, smul_eq_mul]
  field_simp

theorem min_valuation_of_equal_valuations {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) (N : Γ)
    (boolean_component_weight : ∀ i, w (v i) = N) : norm_sup w v = N := by
  simp only [norm_sup, boolean_component_weight]; exact Finset.sup_const Finset.univ_nonempty N

theorem pp_equals_pow_seven {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (N : Γ) (hN : N ≠ 0) (boolean_component_weight : ∀ i, w (v i) = N)
    (i j : Fin 4) : pp D w v i j = w (derivative_ratio_valuation_dichotomy_main D (v i / v j)) ^ 7 := by
  rw [pp, min_valuation_of_equal_valuations w v N boolean_component_weight, map_mul, map_mul, boolean_component_weight, boolean_component_weight, Valuation.map_pow, sq,
    mul_div_cancel_left₀ _ (mul_ne_zero hN hN)]

theorem valuation_of_equals_seventh_power {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F) (N : Γ) (hN : N ≠ 0)
    (boolean_component_weight : ∀ i, w (v i) = N) : product_weight D w δ v = w (delta_symbol_half D δ (v 1 / v 3) (v 2 / v 3)) ^ 7 := by
  rw [product_weight, min_valuation_of_equal_valuations w v N boolean_component_weight, map_mul, map_prod, Valuation.map_pow]
  simp only [boolean_component_weight, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ hN)

theorem max_seventh_power_bound_directional_valuation_and_cross_term_bounds {ε a b : Γ} (h : ε ≤ max a b) : ε ^ 7 ≤ max (a ^ 7) (b ^ 7) := by
  rcases le_max_iff.mp h with h | h
  · exact le_max_of_le_left (pow_le_pow_left₀ zero_le h 7)
  · exact le_max_of_le_right (pow_le_pow_left₀ zero_le h 7)

theorem valuation_two_times_square_bound {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {M g : Γ}
    (hM : M ≤ g) (hg : g ≠ 0) : w 2 * M ^ 2 < g ^ 2 :=
  calc w 2 * M ^ 2 ≤ w 2 * g ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le hM 2) zero_le
    _ < g ^ 2 := mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero 2 hg)) h2

theorem symmetric_matrix_pairwise_valuation_bound {ε : Γ} (W : Fin 4 → Fin 4 → Γ) (eval_sum_result : W 1 0 = W 0 1)
    (h_pow_le_pow_6 : W 2 0 = W 0 2) (t_pow_bound : W 3 0 = W 0 3) (h21 : W 2 1 = W 1 2) (h31 : W 3 1 = W 1 3)
    (h32 : W 3 2 = W 2 3) (t0 : ε ≤ W 0 1 ∨ ε ≤ W 2 3) (t1 : ε ≤ W 0 2 ∨ ε ≤ W 1 3)
    (t2 : ε ≤ W 0 3 ∨ ε ≤ W 1 2) (a b c d : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (block_sign_matrix : a ≠ d)
    (hbc : b ≠ c) (homogeneous_poly_eval_bound_galois_valuation_analytic_structure : b ≠ d) (hcd : c ≠ d) : ε ≤ W a b ∨ ε ≤ W c d := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    (try simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue, ne_eq,
      not_true_eq_false, eval_sum_result, h_pow_le_pow_6, t_pow_bound, h21, h31, h32] at *) <;> tauto

theorem derivation_ratio_sum_valuation_bound (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : sub_equiv_inductive D u)
    (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1) (hA : approximation_sequence 2 w δ) (hF : q_add_mul_structure w δ q)
    (N ε : Γ) (hN : N ≠ 0) (hε : ε ≠ 0) (term_kkkmqk : ∀ k, w (u k) = N)
    (hmax : ∀ i j, w (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ≤ ε)
    (j_eq_j_prime : ∀ i j, i ≠ 3 → j ≠ 3 → w (delta_symbol_half D δ (u i / u 3) (u j / u 3)) ≤ ε)
    (h_shifted_eval : ∀ σ : Perm (Fin 4), w (specific_cross_term D δ q (u ∘ σ)) < ε ^ 2) (σ : Perm (Fin 4))
    (sigma_cube_fixes : σ 3 = 3) (hσ2 : w (derivative_ratio_valuation_dichotomy_main D (u (σ 2) / u 3)) = ε) :
    w (derivative_ratio_valuation_dichotomy_main D (u (σ 0) / u (σ 1)) + derivative_ratio_valuation_dichotomy_main D (u (σ 2) / u 3)) < ε := by
  have boolean_component_weight : ∀ i, w ((u ∘ σ) i) = N := fun i => term_kkkmqk _
  have h_solution_exists : sub_equiv_inductive D (u ∘ σ) := by
    refine ⟨(Equiv.sum_comp σ u).trans hu.eq, fun i => hu.ne _,
      fun i j hij => hu.off _ _ (σ.injective.ne hij), ?_⟩
    obtain ⟨i, j, h⟩ := hu.coprime_quadruple_derivative_nonzero
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩
  have hK := (hL.1.2.2.1 K F D (u ∘ σ) h_solution_exists w δ q h2 hA hF
    (by rw [min_valuation_of_equal_valuations w _ N boolean_component_weight]; exact boolean_component_weight 3)).2
  have kernel_nonzero_3 : ∀ x : Fin 4, x ≠ 3 → σ x ≠ 3 := fun x hx h =>
    hx (σ.injective (h.trans sigma_cube_fixes.symm))
  have hs1 : size D w δ ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 2 / (u ∘ σ) 3) ≤ ε := by
    simp only [size, Function.comp_apply, sigma_cube_fixes]
    exact max_le (j_eq_j_prime _ _ (kernel_nonzero_3 1 (by decide)) (kernel_nonzero_3 2 (by decide)))
      (max_le (hmax _ _) (hmax _ _))
  have hs0 : size D w δ ((u ∘ σ) 0 / (u ∘ σ) 3) ((u ∘ σ) 2 / (u ∘ σ) 3) ≤ ε := by
    simp only [size, Function.comp_apply, sigma_cube_fixes]
    exact max_le (j_eq_j_prime _ _ (kernel_nonzero_3 0 (by decide)) (kernel_nonzero_3 2 (by decide)))
      (max_le (hmax _ _) (hmax _ _))
  have hK2 := lt_of_le_of_lt hK (valuation_two_times_square_bound w h2 (max_le (max_le
    (by rw [boolean_component_weight]; exact mul_le_mul_of_nonneg_left hs1 zero_le)
    (by rw [boolean_component_weight]; exact mul_le_mul_of_nonneg_left hs0 zero_le))
    (by rw [map_mul, boolean_component_weight]; exact mul_le_mul_of_nonneg_left (hmax _ _) zero_le))
    (mul_ne_zero hN hε))
  have hA' : w (specific_cross_term D δ q (u ∘ σ)) < ε ^ 2 := h_shifted_eval σ
  have hB' : w (specific_cross_term D δ q ((u ∘ σ) ∘ swap 0 1)) < ε ^ 2 := by
    have e : (u ∘ σ) ∘ swap 0 1 = u ∘ ⇑(σ * swap (0 : Fin 4) 1 : Perm (Fin 4)) := by
      rw [Perm.coe_mul]; rfl
    rw [e]; exact h_shifted_eval _
  have hsq : ∀ (x : F) (y : F), w x = N → w y < ε ^ 2 → w (x ^ 2 * y) < (N * ε) ^ 2 :=
    fun x y hx hy => by
      rw [map_mul, Valuation.map_pow, hx, mul_pow]
      exact mul_lt_mul_of_pos_left hy (zero_lt_iff.mpr (pow_ne_zero 2 hN))
  have hlt := Valuation.map_sub_lt w (Valuation.map_add_lt w (hsq _ _ (boolean_component_weight 1) hA')
    (hsq _ _ (boolean_component_weight 0) hB')) hK2
  rw [sub_sub_cancel] at hlt
  have hom : w (derivative_ratio_valuation_dichotomy_main D ((u ∘ σ) 2 / (u ∘ σ) 3)) = ε := by
    simp only [Function.comp_apply, sigma_cube_fixes]; exact hσ2
  have hg : weight_function_sum_of_ratios D (u ∘ σ) = derivative_ratio_valuation_dichotomy_main D (u (σ 0) / u (σ 1)) + derivative_ratio_valuation_dichotomy_main D (u (σ 2) / u 3) := by
    simp only [weight_function_sum_of_ratios, Function.comp_apply, sigma_cube_fixes]
  rw [map_mul, map_mul, map_mul, boolean_component_weight, boolean_component_weight, hom, hg,
    show (N * ε) ^ 2 = N * N * ε * ε by rw [mul_pow, sq, sq, ← mul_assoc]] at hlt
  exact ordered_group_left_cancel_mul hlt

theorem existence_of_eta_under_valuation_conditions (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hA : approximation_sequence 2 w δ) (hF : q_add_mul_structure w δ q) (hw : ∀ g, valuation_int_part (w g) = 0)
    (h_last_component_3 : main_arithmetic_geometry_results D w δ q u) (morphism_evaluation_at_points : ¬ exists_small_pair D w u) (hO : ¬ all_sums_small w u)
    (left_kernel_of_one_minus_eps : ∀ k, product_weight D w δ (u ∘ swap 0 k) ≤ pair_sup D w u) (term_kkkmqk : ∀ k, w (u k) = norm_sup w u) :
    ∃ η, valid_index_config D w u η := by
  set N := norm_sup w u with card_def_x
  have hN : N ≠ 0 := by rw [← term_kkkmqk 0]; exact (Valuation.ne_zero_iff w).mpr (hu.ne 0)
  have valuation_bound_submodule_2 : 0 < N := zero_lt_iff.mpr hN
  have quotient_rule_derivation_valuation_bounds_3 : ∀ i j, derivative_ratio_valuation_dichotomy_main D (u i / u j) = derivative_ratio_valuation_dichotomy_main D (u i) - derivative_ratio_valuation_dichotomy_main D (u j) := fun i j =>
    quotient_rule_directional_valuation_and_cross_term_bounds_3 D (hu.ne i) (hu.ne j)
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ
    (fun i => w (derivative_ratio_valuation_dichotomy_main D (u i / u 3))) Finset.univ_nonempty
  set ε := w (derivative_ratio_valuation_dichotomy_main D (u m / u 3)) with set_eps
  have hmax : ∀ i j, w (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ≤ ε := by
    intro i j
    rw [show derivative_ratio_valuation_dichotomy_main D (u i / u j) = derivative_ratio_valuation_dichotomy_main D (u i / u 3) - derivative_ratio_valuation_dichotomy_main D (u j / u 3) by
      rw [quotient_rule_derivation_valuation_bounds_3, quotient_rule_derivation_valuation_bounds_3, quotient_rule_derivation_valuation_bounds_3]; ring]
    exact Valuation.map_sub_le w (hm i (Finset.mem_univ _)) (hm j (Finset.mem_univ _))
  have zv_pow_eq_one : ∀ σ : Perm (Fin 4), ∀ i, w ((u ∘ σ) i) = N := fun σ i => term_kkkmqk _
  have hpp : ∀ v : Fin 4 → F, (∀ i, w (v i) = N) →
      ∀ i j, pp D w v i j = w (derivative_ratio_valuation_dichotomy_main D (v i / v j)) ^ 7 :=
    fun v boolean_component_weight => pp_equals_pow_seven D w v N hN boolean_component_weight
  have poly_range_bound : ∀ σ : Perm (Fin 4), pair_sup D w (u ∘ σ) ≤ ε ^ 7 := fun σ =>
    Finset.sup_le fun c _ => by
      rw [hpp _ (zv_pow_eq_one σ)]; exact pow_le_pow_left₀ zero_le (hmax _ _) 7
  have hep : pair_sup D w u = ε ^ 7 := by
    apply le_antisymm (poly_range_bound 1)
    rw [set_eps, ← hpp u term_kkkmqk m 3]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (m, 3))
  have h_matrix_eq : total_rank_sum D w δ u = (ε ^ 7) ^ 14 := by
    unfold total_rank_sum; rw [dif_neg morphism_evaluation_at_points, max_eq_left (Finset.sup_le fun k _ => left_kernel_of_one_minus_eps k), hep]
  have hε : ε ≠ 0 := by
    intro h
    have := (hL.2.1 K F D u hu w δ q h2 hA hF).1
    rw [h_matrix_eq, h] at this; simp at this
  have hε0 : 0 < ε := zero_lt_iff.mpr hε
  have h_int_exists : ∀ i : Fin 3, ε ≤ max (w (derivative_ratio_valuation_dichotomy_main D (u (swap 1 i.succ 0) / u (swap 1 i.succ 1))))
      (w (derivative_ratio_valuation_dichotomy_main D (u (swap 1 i.succ 2) / u (swap 1 i.succ 3)))) := by
    intro i
    have h := not_lt.mp fun h => morphism_evaluation_at_points ⟨i, h⟩
    have boolean_component_weight : ∀ j, w (good_tuple_drop i u j) = N := fun j => term_kkkmqk _
    rw [cross_pair_norm, hpp _ boolean_component_weight, hpp _ boolean_component_weight, hep] at h
    by_contra hc
    push Not at hc
    have := max_lt
      (pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_left _ _) hc) zero_le (by norm_num : 7 ≠ 0))
      (pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_right _ _) hc) zero_le (by norm_num : 7 ≠ 0))
    exact absurd h (not_le.mpr this)
  have theta_series_eq : ∀ a b, w (derivative_ratio_valuation_dichotomy_main D (u a / u b)) = w (derivative_ratio_valuation_dichotomy_main D (u b / u a)) := fun a b => by
    rw [quotient_rule_derivation_valuation_bounds_3, quotient_rule_derivation_valuation_bounds_3, Valuation.map_sub_swap]
  have h_swap_condition : ∀ (i : Fin 3) (a b c d : Fin 4), swap 1 i.succ 0 = a → swap 1 i.succ 1 = b →
      swap 1 i.succ 2 = c → swap 1 i.succ 3 = d →
      ε ≤ w (derivative_ratio_valuation_dichotomy_main D (u a / u b)) ∨ ε ≤ w (derivative_ratio_valuation_dichotomy_main D (u c / u d)) := by
    intro i a b c d ha hb hc hd
    have := h_int_exists i
    rw [ha, hb, hc, hd] at this
    exact le_max_iff.mp this
  have h_lift_preserves_pair : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ε ≤ max (w (derivative_ratio_valuation_dichotomy_main D (u a / u b))) (w (derivative_ratio_valuation_dichotomy_main D (u c / u d))) := fun a b c d h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy =>
    le_max_iff.mpr (symmetric_matrix_pairwise_valuation_bound (fun a b => w (derivative_ratio_valuation_dichotomy_main D (u a / u b))) (theta_series_eq 1 0) (theta_series_eq 2 0)
      (theta_series_eq 3 0) (theta_series_eq 2 1) (theta_series_eq 3 1) (theta_series_eq 3 2) (h_swap_condition 0 0 1 2 3 (by decide) (by decide)
        (by decide) (by decide))
      (h_swap_condition 1 0 2 1 3 (by decide) (by decide) (by decide) (by decide))
      (by
        have h := h_swap_condition 2 0 3 2 1 (by decide) (by decide) (by decide) (by decide)
        rwa [theta_series_eq 2 1] at h)
      a b c d h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy)
  have box_extension_bound : ∀ σ : Perm (Fin 4), ∀ i : Fin 3, ¬ witt_congruence_pair D w (good_tuple_drop i (u ∘ σ)) := by
    intro σ i term_anbrpi
    have boolean_component_weight : ∀ j, w (good_tuple_drop i (u ∘ σ) j) = N := fun j => term_kkkmqk _
    have h1 := term_anbrpi.1
    rw [cross_pair_norm, hpp _ boolean_component_weight, hpp _ boolean_component_weight] at h1
    have h2' : pair_sup D w (good_tuple_drop i (u ∘ σ)) ≤ ε ^ 7 := poly_range_bound ((swap 1 i.succ).trans σ)
    set π : Perm (Fin 4) := (swap 1 i.succ).trans σ with hπ
    have hp := h_lift_preserves_pair (π 0) (π 1) (π 2) (π 3) (π.injective.ne (by decide))
      (π.injective.ne (by decide)) (π.injective.ne (by decide)) (π.injective.ne (by decide))
      (π.injective.ne (by decide)) (π.injective.ne (by decide))
    exact absurd (h1.trans_le h2') (not_lt.mpr (max_seventh_power_bound_directional_valuation_and_cross_term_bounds hp))
  have h_shifted_eval : ∀ σ : Perm (Fin 4), w (specific_cross_term D δ q (u ∘ σ)) < ε ^ 2 := by
    intro σ
    have ideal_restriction_norm_bound := h_last_component_3 σ (specific_cross_term D δ q (u ∘ σ) / (u ∘ σ) 0)
      (Or.inr ⟨box_extension_bound σ, Or.inl ⟨by rw [min_valuation_of_equal_valuations w _ N (zv_pow_eq_one σ)]; exact zv_pow_eq_one σ 0, rfl⟩⟩)
    have hx : w ((∏ i, (u ∘ σ) i) ^ 2 * (specific_cross_term D δ q (u ∘ σ) / (u ∘ σ) 0) ^ 7 / (u ∘ σ) 0)
        = w (specific_cross_term D δ q (u ∘ σ)) ^ 7 := by
      rw [map_div₀, map_mul, Valuation.map_pow, Valuation.map_pow, map_prod, map_div₀]
      simp only [zv_pow_eq_one σ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      field_simp
    have e1 : (w (specific_cross_term D δ q (u ∘ σ)) ^ 7) ^ 7 = w (specific_cross_term D δ q (u ∘ σ)) ^ 49 := by
      rw [← pow_mul]
    have e2 : (ε ^ 7) ^ 14 = (ε ^ 2) ^ 49 := by rw [← pow_mul, ← pow_mul]
    rw [h_matrix_eq, valuation_lt_r, hx, e1, e2] at ideal_restriction_norm_bound
    exact (pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)).mp ideal_restriction_norm_bound
  have h_pair_element_bound_3 : ∀ k, w (delta_symbol_half D δ ((u ∘ swap 0 k) 1 / (u ∘ swap 0 k) 3)
      ((u ∘ swap 0 k) 2 / (u ∘ swap 0 k) 3)) ≤ ε := by
    intro k
    have h := left_kernel_of_one_minus_eps k
    rw [valuation_of_equals_seventh_power D w δ (u ∘ swap 0 k) N hN (fun i => term_kkkmqk _), hep] at h
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h
  have pair_element_antisymm : ∀ g h, delta_symbol_half D δ h g = - delta_symbol_half D δ g h := by
    intro g h; simp only [delta_symbol_half, symbol]; ring
  have j_eq_j_prime : ∀ i j, i ≠ 3 → j ≠ 3 → w (delta_symbol_half D δ (u i / u 3) (u j / u 3)) ≤ ε := by
    have a0 : w (delta_symbol_half D δ (u 1 / u 3) (u 2 / u 3)) ≤ ε := h_pair_element_bound_3 0 |>.trans_eq' (by
      simp [Equiv.swap_apply_def])
    have a1 : w (delta_symbol_half D δ (u 0 / u 3) (u 2 / u 3)) ≤ ε := h_pair_element_bound_3 1 |>.trans_eq' (by
      simp [Equiv.swap_apply_def])
    have a2 : w (delta_symbol_half D δ (u 1 / u 3) (u 0 / u 3)) ≤ ε := h_pair_element_bound_3 2 |>.trans_eq' (by
      simp [Equiv.swap_apply_def])
    have index_three : w (delta_symbol_half D δ (u 2 / u 3) (u 1 / u 3)) ≤ ε := by rwa [pair_element_antisymm, Valuation.map_neg]
    have g23_has_valuation_one : w (delta_symbol_half D δ (u 2 / u 3) (u 0 / u 3)) ≤ ε := by rwa [pair_element_antisymm, Valuation.map_neg]
    have product_le_exponential : w (delta_symbol_half D δ (u 0 / u 3) (u 1 / u 3)) ≤ ε := by rwa [pair_element_antisymm, Valuation.map_neg]
    have hd : ∀ g, w (delta_symbol_half D δ g g) ≤ ε := fun g => by simp [delta_symbol_half, symbol]
    have d0 := hd (u 0 / u 3)
    have d1 := hd (u 1 / u 3)
    have d2 := hd (u 2 / u 3)
    intro i j hi hj
    fin_cases i <;> fin_cases j <;> first | assumption | (simp at hi; done) | (simp at hj; done)
  have h_length_bound_2 := derivation_ratio_sum_valuation_bound hL D u hu w δ q h2 hA hF N ε hN hε term_kkkmqk hmax j_eq_j_prime h_shifted_eval
  have m_ge_three : m ≠ 3 := by
    rintro rfl; apply hε; rw [set_eps, div_self (hu.ne 3)]; simp [derivative_ratio_valuation_dichotomy_main]
  obtain ⟨τ, cube_leq_square, g_nonzero_tau, tau_in_coset⟩ : ∃ τ : Perm (Fin 4), τ 3 = 3 ∧ τ 0 = m ∧ ∀ x, τ (τ x) = x :=
    ⟨swap 0 m, swap_apply_of_ne_of_ne (by decide) (Ne.symm m_ge_three), swap_apply_left 0 m,
      swap_apply_self 0 m⟩
  have h_w_composed : ∀ i, w ((u ∘ τ) i) = N := fun i => term_kkkmqk _
  have hs : (u ∘ τ) 0 + (u ∘ τ) 1 + (u ∘ τ) 2 + (u ∘ τ) 3 = 0 := by
    rw [← Fin.sum_univ_four]; exact (Equiv.sum_comp τ u).trans hu.eq
  have h_degree_bound_8 : ∀ k, derivative_ratio_valuation_dichotomy_main D ((u ∘ τ) k / (u ∘ τ) 3) = derivative_ratio_valuation_dichotomy_main D ((u ∘ τ) k) - derivative_ratio_valuation_dichotomy_main D ((u ∘ τ) 3) :=
    fun k => quotient_rule_derivation_valuation_bounds_3 (τ k) (τ 3)
  have h_theta : derivative_ratio_valuation_dichotomy_main D ((u ∘ τ) 3 / (u ∘ τ) 3) = 0 := by rw [h_degree_bound_8, sub_self]
  have hR1 : (u ∘ τ) 0 * derivative_ratio_valuation_dichotomy_main D ((u ∘ τ) 0 / (u ∘ τ) 3) + (u ∘ τ) 1 * derivative_ratio_valuation_dichotomy_main D ((u ∘ τ) 1 / (u ∘ τ) 3)
      + (u ∘ τ) 2 * derivative_ratio_valuation_dichotomy_main D ((u ∘ τ) 2 / (u ∘ τ) 3) = 0 := by
    have h_k_upper : ∀ k, (u ∘ τ) k * derivative_ratio_valuation_dichotomy_main D ((u ∘ τ) k) = D ((u ∘ τ) k) := fun k => by
      rw [derivative_ratio_valuation_dichotomy_main, mul_div_cancel₀ _ (show (u ∘ τ) k ≠ 0 from hu.ne _)]
    have hD : D ((u ∘ τ) 0) + D ((u ∘ τ) 1) + D ((u ∘ τ) 2) + D ((u ∘ τ) 3) = 0 := by
      rw [← map_add, ← map_add, ← map_add, hs, map_zero]
    rw [h_degree_bound_8, h_degree_bound_8, h_degree_bound_8]
    linear_combination h_k_upper 0 + h_k_upper 1 + h_k_upper 2 + hD - derivative_ratio_valuation_dichotomy_main D ((u ∘ τ) 3) * hs + h_k_upper 3
  have hp0 : w (derivative_ratio_valuation_dichotomy_main D ((u ∘ τ) 0 / (u ∘ τ) 3)) = ε := by
    simp only [Function.comp_apply, g_nonzero_tau, cube_leq_square]
    exact set_eps.symm
  have valuation_compat : w (derivative_ratio_valuation_dichotomy_main D ((u ∘ τ) 1 / (u ∘ τ) 3) - derivative_ratio_valuation_dichotomy_main D ((u ∘ τ) 2 / (u ∘ τ) 3)
      + derivative_ratio_valuation_dichotomy_main D ((u ∘ τ) 0 / (u ∘ τ) 3)) < ε := by
    have product_triple_homomorphism : (swap (0 : Fin 4) 1 * swap 1 2 : Perm (Fin 4)) 0 = 1 := by decide
    have product_triple_le : (swap (0 : Fin 4) 1 * swap 1 2 : Perm (Fin 4)) 1 = 2 := by decide
    have rho_eq_s_on_G2 : (swap (0 : Fin 4) 1 * swap 1 2 : Perm (Fin 4)) 2 = 0 := by decide
    have h_rho_properties : (swap (0 : Fin 4) 1 * swap 1 2 : Perm (Fin 4)) 3 = 3 := by decide
    have h := h_length_bound_2 (τ * (swap 0 1 * swap 1 2)) (by rw [Perm.mul_apply, h_rho_properties, cube_leq_square])
      (by rw [Perm.mul_apply, rho_eq_s_on_G2, g_nonzero_tau])
    simp only [Perm.mul_apply, product_triple_homomorphism, product_triple_le, rho_eq_s_on_G2, g_nonzero_tau] at h
    have e : derivative_ratio_valuation_dichotomy_main D ((u ∘ τ) 1 / (u ∘ τ) 3) - derivative_ratio_valuation_dichotomy_main D ((u ∘ τ) 2 / (u ∘ τ) 3)
        + derivative_ratio_valuation_dichotomy_main D ((u ∘ τ) 0 / (u ∘ τ) 3) = derivative_ratio_valuation_dichotomy_main D (u (τ 1) / u (τ 2)) + derivative_ratio_valuation_dichotomy_main D (u m / u 3) := by
      simp only [Function.comp_apply, g_nonzero_tau, cube_leq_square, quotient_rule_derivation_valuation_bounds_3]; ring
    rw [e]; exact h
  have hZ' : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ε ≤ max (w (derivative_ratio_valuation_dichotomy_main D ((u ∘ τ) a / (u ∘ τ) 3) - derivative_ratio_valuation_dichotomy_main D ((u ∘ τ) b / (u ∘ τ) 3)))
        (w (derivative_ratio_valuation_dichotomy_main D ((u ∘ τ) c / (u ∘ τ) 3) - derivative_ratio_valuation_dichotomy_main D ((u ∘ τ) d / (u ∘ τ) 3))) := by
    intro a b c d h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy
    have := h_lift_preserves_pair (τ a) (τ b) (τ c) (τ d) (τ.injective.ne h1) (τ.injective.ne h2)
      (τ.injective.ne h3) (τ.injective.ne h4) (τ.injective.ne h5) (τ.injective.ne reduction_coordinate_height_dichotomy)
    simp only [Function.comp_apply, quotient_rule_derivation_valuation_bounds_3] at this ⊢
    simpa only [sub_sub_sub_cancel_right] using this
  have h_comap_bound : ∃ i j, ¬ w ((u ∘ τ) i + (u ∘ τ) j) < N := by
    by_contra hc
    push Not at hc
    apply hO
    intro i j
    have := hc (τ i) (τ j)
    simpa only [Function.comp_apply, tau_in_coset] using this
  obtain ⟨η, hη⟩ := existence_of_eta_correction w h2 (u ∘ τ) (fun k => derivative_ratio_valuation_dichotomy_main D ((u ∘ τ) k / (u ∘ τ) 3)) N ε
    hN hε h_w_composed hs h_theta hR1 hp0 (fun i => hmax _ _) valuation_compat
    (hZ' 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (hZ' 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) h_comap_bound
  refine ⟨η, ?_⟩
  unfold valid_index_config
  refine ⟨fun k hk => ?_, fun k l exists_compatible_beta _ _ => ?_, fun k l _ h => ?_⟩
  · have := (hη (τ 0) (τ k) (τ.injective.ne (Ne.symm hk))).1
    simpa only [Function.comp_apply, tau_in_coset] using this
  · have := (hη (τ k) (τ l) (τ.injective.ne exists_compatible_beta)).2
    simp only [Function.comp_apply, tau_in_coset] at this
    rwa [quotient_rule_derivation_valuation_bounds_3 k, quotient_rule_derivation_valuation_bounds_3 l, sub_sub_sub_cancel_right, ← quotient_rule_derivation_valuation_bounds_3 k l] at this
  · exfalso
    rcases h with h | h <;> exact absurd (term_kkkmqk _) (ne_of_lt h)

theorem pp_symmetry_directional_valuation_and_cross_term_bounds_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (k l : Fin 4) : pp D w u k l = pp D w u l k := by
  have h : derivative_ratio_valuation_dichotomy_main D (u l / u k) = -derivative_ratio_valuation_dichotomy_main D (u k / u l) := by
    have hk := hu k
    have hl := hu l
    simp only [derivative_ratio_valuation_dichotomy_main, Derivation.leibniz_div, smul_eq_mul]
    field_simp
    ring
  rw [pp, pp, h, Odd.neg_pow (by decide), mul_neg, Valuation.map_neg, mul_comm (u k) (u l)]

theorem sum_zero_valuation_of_pair {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hsum : ∑ i, u i = 0) (a : Fin 4) (term_kkkmqk : ∀ k, k ≠ a → w (u k) = norm_sup w u)
    (ha : w (u a) < norm_sup w u) (k : Fin 4) (hk : k ≠ 0) : w (u 0 + u k) = norm_sup w u := by
  have h4 : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hsum
  have key : ∀ x y, w x < norm_sup w u → w y = norm_sup w u → w (x + y) = norm_sup w u := fun x y hx hy =>
    (w.map_add_eq_of_lt_right (hy ▸ hx)).trans hy
  have F_a_relation : ∀ x y z, x = -(y + z) → w y < norm_sup w u → w z = norm_sup w u → w x = norm_sup w u := by
    intro x y z h hy hz
    rw [h, Valuation.map_neg]
    exact key y z hy hz
  have main_bound_chain_3_2 : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  rcases main_bound_chain_3_2 k with rfl | rfl | rfl | rfl <;> rcases main_bound_chain_3_2 a with rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hk
    | exact key _ _ ha (term_kkkmqk _ (by decide))
    | (rw [add_comm]; exact key _ _ ha (term_kkkmqk _ (by decide)))
    | exact F_a_relation _ _ (u 3) (by linear_combination h4) ha (term_kkkmqk 3 (by decide))
    | exact F_a_relation _ _ (u 2) (by linear_combination h4) ha (term_kkkmqk 2 (by decide))
    | exact F_a_relation _ _ (u 1) (by linear_combination h4) ha (term_kkkmqk 1 (by decide))

theorem derivation_ratio_approximation_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (h2 : w 2 < 1) (x : Fin 4 → F) (N : Γ)
    (hx : x 0 + x 1 + x 2 + x 3 = 0) (kernel_nonzero_3 : ∀ i, x i ≠ 0)
    (h0 : w (x 0) < N) (h1 : w (x 1) = N) (h2' : w (x 2) = N) (h3 : w (x 3) = N)
    (hM : derivative_ratio_valuation_dichotomy_main D (x 1 / x 2) ≠ 0)
    (hp : w (x 0 * derivative_ratio_valuation_dichotomy_main D (x 0 / x 3)) < N * w (derivative_ratio_valuation_dichotomy_main D (x 1 / x 2))) :
    ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → i ≠ j →
      w (derivative_ratio_valuation_dichotomy_main D (x i / x j) - derivative_ratio_valuation_dichotomy_main D (x 1 / x 2) / (x 1 + x 2) * (x i + x j)) <
        w (derivative_ratio_valuation_dichotomy_main D (x 1 / x 2) / (x 1 + x 2) * (x i + x j)) := by
  set f : Fin 4 → F := fun i => D (x i) / x i with hf_def
  have hom : ∀ i j, derivative_ratio_valuation_dichotomy_main D (x i / x j) = f i - f j := by
    intro i j
    have hi := kernel_nonzero_3 i
    have hj := kernel_nonzero_3 j
    simp only [derivative_ratio_valuation_dichotomy_main, hf_def, Derivation.leibniz_div, smul_eq_mul]
    field_simp
    try ring
  have hxf : ∀ i, x i * f i = D (x i) := fun i => by
    simp only [hf_def]
    field_simp [kernel_nonzero_3 i]
  have hf : x 0 * f 0 + x 1 * f 1 + x 2 * f 2 + x 3 * f 3 = 0 := by
    rw [hxf, hxf, hxf, hxf, ← map_add, ← map_add, ← map_add, hx, map_zero]
  have hN : N ≠ 0 := by
    rw [← h1]
    simpa using kernel_nonzero_3 1
  have h_pos_n : 0 < N := pos_iff_ne_zero.mpr hN
  simp only [hom] at hM hp
  have m_pos_x : 0 < w (f 1 - f 2) := pos_iff_ne_zero.mpr (by simpa using hM)
  have hNM : 0 < N * w (f 1 - f 2) := mul_pos h_pos_n m_pos_x
  have h_pair_right : ∀ g, w g ≤ N * w (f 1 - f 2) → w (2 * g) < N * w (f 1 - f 2) := by
    intro g hg
    rw [map_mul]
    calc w 2 * w g ≤ w 2 * (N * w (f 1 - f 2)) := by gcongr
      _ < 1 * (N * w (f 1 - f 2)) := mul_lt_mul_of_pos_right h2 hNM
      _ = _ := one_mul _
  have hsum : ∀ y z, w y = N → w z < N → w (y + z) = N := fun y z hy hz =>
    (w.map_add_eq_of_lt_left (hy ▸ hz)).trans hy
  have hs : ∀ i j y z, x i + x j = -(y + z) → w y = N → w z < N → w (x i + x j) = N := by
    intro i j y z h hy hz
    rw [h, Valuation.map_neg]
    exact hsum y z hy hz
  have h12 : w (x 1 + x 2) = N := hs 1 2 (x 3) (x 0) (by linear_combination hx) h3 h0
  have h13 : w (x 1 + x 3) = N := hs 1 3 (x 2) (x 0) (by linear_combination hx) h2' h0
  have h23 : w (x 2 + x 3) = N := hs 2 3 (x 1) (x 0) (by linear_combination hx) h1 h0
  have h_cost_bound : x 1 + x 2 ≠ 0 := by
    intro h
    rw [h, map_zero] at h12
    exact hN h12.symm
  have restricted_product_implies_stabilizer_factorization : ∀ a b, w a < N * w (f 1 - f 2) → w b < N * w (f 1 - f 2) →
      w (a - b) < N * w (f 1 - f 2) := fun a b ha hb => by
    rw [sub_eq_add_neg]
    exact w.map_add_lt ha (by rwa [Valuation.map_neg])
  have h_val_bound_27 : ∀ a b, w a < N * w (f 1 - f 2) → w b < N * w (f 1 - f 2) →
      w (a + b) < N * w (f 1 - f 2) := fun a b ha hb => w.map_add_lt ha hb
  have hA : w (x 0 * (f 1 - f 2) - x 0 * (f 0 - f 3)) < N * w (f 1 - f 2) := by
    refine restricted_product_implies_stabilizer_factorization _ _ ?_ hp
    rw [map_mul]
    exact mul_lt_mul_of_pos_right h0 m_pos_x
  have hle : ∀ y, w y = N → w ((f 1 - f 2) * y) ≤ N * w (f 1 - f 2) := fun y hy => by
    rw [map_mul, hy, mul_comm]
  have h_card_sum : w (x 2 * (f 1 - f 2)) ≤ N * w (f 1 - f 2) := by
    rw [mul_comm]
    exact hle _ h2'
  have key : ∀ i j, w (x i + x j) = N → ∀ E, (f i - f j) * (x 1 + x 2) -
      (f 1 - f 2) * (x i + x j) = E → w E < N * w (f 1 - f 2) →
      w (f i - f j - (f 1 - f 2) / (x 1 + x 2) * (x i + x j)) <
        w ((f 1 - f 2) / (x 1 + x 2) * (x i + x j)) := by
    intro i j hij E hE h_applied
    have hT : f i - f j - (f 1 - f 2) / (x 1 + x 2) * (x i + x j) = E / (x 1 + x 2) := by
      rw [← hE]
      field_simp
    rw [hT, map_div₀, map_mul, map_div₀, h12, hij, div_mul_cancel₀ _ hN, div_lt_iff₀ h_pos_n,
      mul_comm]
    exact h_applied
  have hc : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  intro i j hi hj hij
  simp only [hom]
  rcases hc i with rfl | rfl | rfl | rfl <;> rcases hc j with rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hi | exact absurd rfl hj | exact absurd rfl hij | skip
  ·
    refine key 1 2 h12 0 (by ring) ?_
    rw [map_zero]
    exact hNM
  ·
    refine key 1 3 h13 _ (by linear_combination hf + (-f 1 + f 2 - f 3) * hx)
      (h_val_bound_27 _ _ hA (h_pair_right _ h_card_sum))
  ·
    have e : x 2 + x 1 = x 1 + x 2 := add_comm _ _
    refine key 2 1 (e ▸ h12) (-(2 * ((f 1 - f 2) * (x 1 + x 2)))) (by ring) ?_
    rw [Valuation.map_neg]
    exact h_pair_right _ (hle _ h12)
  ·
    exact key 2 3 h23 _ (by linear_combination hf + (-f 1 + f 2 - f 3) * hx) hA
  ·
    have e : x 3 + x 1 = x 1 + x 3 := add_comm _ _
    refine key 3 1 (e ▸ h13)
      (-(x 0 * (f 1 - f 2) - x 0 * (f 0 - f 3) + 2 * (x 2 * (f 1 - f 2))) -
        2 * ((f 1 - f 2) * (x 1 + x 3)))
      (by linear_combination -hf + (f 1 - f 2 + f 3) * hx) ?_
    refine restricted_product_implies_stabilizer_factorization _ _ ?_ (h_pair_right _ (hle _ h13))
    rw [Valuation.map_neg]
    exact h_val_bound_27 _ _ hA (h_pair_right _ h_card_sum)
  ·
    have e : x 3 + x 2 = x 2 + x 3 := add_comm _ _
    refine key 3 2 (e ▸ h23)
      (-(x 0 * (f 1 - f 2) - x 0 * (f 0 - f 3)) - 2 * ((f 1 - f 2) * (x 2 + x 3)))
      (by linear_combination -hf + (f 1 - f 2 + f 3) * hx) ?_
    refine restricted_product_implies_stabilizer_factorization _ _ ?_ (h_pair_right _ (hle _ h23))
    rw [Valuation.map_neg]
    exact hA

theorem seventh_power_cancellation_inequality {s X N M : Γ} (hs : s < N) (h : s * X ^ 7 < N * M ^ 7) :
    s * X < N * M := by
  by_contra hc
  rw [not_lt] at hc
  have hN : 0 < N := lt_of_le_of_lt zero_le hs
  have h1 : (N * M) ^ 7 ≤ s ^ 6 * (s * X ^ 7) := by
    calc (N * M) ^ 7 ≤ (s * X) ^ 7 := pow_le_pow_left' hc 7
      _ = s ^ 6 * (s * X ^ 7) := by rw [mul_pow, pow_succ, mul_assoc]
  have h2 : s ^ 6 * (s * X ^ 7) ≤ N ^ 6 * (s * X ^ 7) :=
    mul_le_mul' (pow_le_pow_left' hs.le 6) le_rfl
  have h3 : N ^ 6 * (s * X ^ 7) < N ^ 6 * (N * M ^ 7) := mul_lt_mul_of_pos_left h (pow_pos hN 6)
  have h4 : N ^ 6 * (N * M ^ 7) = (N * M) ^ 7 := by rw [mul_pow, pow_succ N 6, mul_assoc]
  exact lt_irrefl _ (h4 ▸ h1.trans_lt (h2.trans_lt h3))

theorem fin4_exhaustive_cases_directional_valuation_and_cross_term_bounds : ∀ a b c d x : Fin 4, b ≠ a → c ≠ a → d ≠ a → b ≠ c → b ≠ d →
    c ≠ d → x = a ∨ x = b ∨ x = c ∨ x = d := by
  decide

theorem fin4_exists_two_distinct_others : ∀ a : Fin 4, ∃ b c : Fin 4, b ≠ a ∧ c ≠ a ∧ b ≠ c := by
  decide

theorem fin4_exists_fourth_distinct : ∀ a b c : Fin 4, b ≠ a → c ≠ a → b ≠ c →
    ∃ d, d ≠ a ∧ d ≠ b ∧ d ≠ c := by
  decide

theorem pp_diagonal_zero_directional_valuation_and_cross_term_bounds_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (k : Fin 4) :
    pp D w u k k = 0 := by
  simp [pp, derivative_ratio_valuation_dichotomy_main, div_self (hu k)]

theorem existence_of_eta_from_pp_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (w : Valuation F Γ) (h2 : w 2 < 1) (a : Fin 4)
    (term_kkkmqk : ∀ k, k ≠ a → w (u k) = norm_sup w u) (ha : w (u a) < norm_sup w u)
    (hp : ∀ j, j ≠ a → pp D w u a j < pair_sup D w u) :
    ∃ η, ∀ k l : Fin 4, k ≠ l → w (u k) = norm_sup w u → w (u l) = norm_sup w u →
      w (derivative_ratio_valuation_dichotomy_main D (u k / u l) - η * (u k + u l)) < w (η * (u k + u l)) := by
  have kernel_nonzero_3 := hu.ne
  have hN : norm_sup w u ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le ha)
  have h_pos_n : 0 < norm_sup w u := pos_iff_ne_zero.mpr hN
  have hsn : (Finset.univ.filter fun p : Fin 4 × Fin 4 =>
      p.1 ≠ a ∧ p.2 ≠ a ∧ p.1 ≠ p.2).Nonempty := by
    obtain ⟨index_three, c0, h1, h2, h3⟩ := fin4_exists_two_distinct_others a
    exact ⟨(index_three, c0), by simp [h1, h2, h3]⟩
  obtain ⟨⟨b, c⟩, hbc, hmax⟩ := Finset.exists_max_image _
    (fun p : Fin 4 × Fin 4 => w (derivative_ratio_valuation_dichotomy_main D (u p.1 / u p.2))) hsn
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hbc hmax
  obtain ⟨hba, hca, hbc⟩ := hbc
  obtain ⟨d, hda, hdb, hdc⟩ := fin4_exists_fourth_distinct a b c hba hca hbc
  have hep : 0 < pair_sup D w u := by
    obtain ⟨i, j, hij⟩ := hu.coprime_quadruple_derivative_nonzero
    have homogeneous_aeval_eq_zero_implies_zero : derivative_ratio_valuation_dichotomy_main D (u i / u j) ≠ 0 := div_ne_zero hij (div_ne_zero (kernel_nonzero_3 i) (kernel_nonzero_3 j))
    have hpp : pp D w u i j ≠ 0 := by
      rw [pp]
      exact div_ne_zero ((w.ne_zero_iff).mpr
        (mul_ne_zero (mul_ne_zero (kernel_nonzero_3 i) (kernel_nonzero_3 j)) (pow_ne_zero 7 homogeneous_aeval_eq_zero_implies_zero))) (pow_ne_zero 2 hN)
    exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hpp)
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j)))
  obtain ⟨⟨i, j⟩, -, hij⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
  have hij' : pair_sup D w u = pp D w u i j := hij
  have hia : i ≠ a := by
    rintro rfl
    by_cases hj : j = i
    · subst hj
      rw [pp_diagonal_zero_directional_valuation_and_cross_term_bounds_2 D w u kernel_nonzero_3] at hij'
      exact hep.ne' hij'
    · exact (hp j hj).ne hij'.symm
  have h_val_lt_one_3 : j ≠ a := by
    rintro rfl
    rw [pp_symmetry_directional_valuation_and_cross_term_bounds_3 D w u kernel_nonzero_3] at hij'
    exact (hp i hia).ne hij'.symm
  have hii : i ≠ j := by
    rintro rfl
    rw [pp_diagonal_zero_directional_valuation_and_cross_term_bounds_2 D w u kernel_nonzero_3] at hij'
    exact hep.ne' hij'
  have hfp : ∀ k l, k ≠ a → l ≠ a → pp D w u k l = w (derivative_ratio_valuation_dichotomy_main D (u k / u l)) ^ 7 := by
    intro k l hk hl
    rw [pp, map_mul, map_mul, map_pow, term_kkkmqk k hk, term_kkkmqk l hl, ← pow_two, mul_div_cancel_left₀ _
      (pow_ne_zero 2 hN)]
  have hle : pair_sup D w u ≤ w (derivative_ratio_valuation_dichotomy_main D (u b / u c)) ^ 7 := by
    rw [hij', hfp i j hia h_val_lt_one_3]
    exact pow_le_pow_left' (hmax (i, j) ⟨hia, h_val_lt_one_3, hii⟩) 7
  have hM : derivative_ratio_valuation_dichotomy_main D (u b / u c) ≠ 0 := by
    intro h
    rw [h, map_zero, zero_pow (by norm_num)] at hle
    exact hep.ne' (le_antisymm hle zero_le)
  have hsum : u a + u b + u c + u d = 0 := by
    have hU : (Finset.univ : Finset (Fin 4)) = {a, b, c, d} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact fin4_exhaustive_cases_directional_valuation_and_cross_term_bounds a b c d x hba hca hda hbc hdb.symm hdc.symm
    have := hu.eq
    rw [hU, Finset.sum_insert (by simp [hba.symm, hca.symm, hda.symm]),
      Finset.sum_insert (by simp [hbc, hdb.symm]), Finset.sum_insert (by simp [hdc.symm]),
      Finset.sum_singleton] at this
    linear_combination this
  have hpd : w (u a * derivative_ratio_valuation_dichotomy_main D (u a / u d)) < norm_sup w u * w (derivative_ratio_valuation_dichotomy_main D (u b / u c)) := by
    have h1 := (hp d hda).trans_le hle
    rw [pp, map_mul, map_mul, map_pow, term_kkkmqk d hda, div_lt_iff₀ (pow_pos h_pos_n 2)] at h1
    rw [map_mul]
    refine seventh_power_cancellation_inequality ha ?_
    refine (mul_lt_mul_iff_of_pos_right h_pos_n).mp ?_
    calc w (u a) * w (derivative_ratio_valuation_dichotomy_main D (u a / u d)) ^ 7 * norm_sup w u
        = w (u a) * norm_sup w u * w (derivative_ratio_valuation_dichotomy_main D (u a / u d)) ^ 7 := by
          ac_rfl
      _ < w (derivative_ratio_valuation_dichotomy_main D (u b / u c)) ^ 7 * norm_sup w u ^ 2 := h1
      _ = norm_sup w u * w (derivative_ratio_valuation_dichotomy_main D (u b / u c)) ^ 7 * norm_sup w u := by
          rw [pow_two]
          ac_rfl
  have core := derivation_ratio_approximation_bound D w h2 ![u a, u b, u c, u d] (norm_sup w u) hsum
    (fun i => by fin_cases i <;> simp [kernel_nonzero_3]) ha (term_kkkmqk b hba) (term_kkkmqk c hca) (term_kkkmqk d hda)
    hM hpd
  refine ⟨derivative_ratio_valuation_dichotomy_main D (u b / u c) / (u b + u c), fun k l exists_compatible_beta hk hl => ?_⟩
  have hka : k ≠ a := fun h => (h ▸ ha).ne hk
  have hla : l ≠ a := fun h => (h ▸ ha).ne hl
  rcases fin4_exhaustive_cases_directional_valuation_and_cross_term_bounds a b c d k hba hca hda hbc hdb.symm hdc.symm with hk | hk | hk | hk <;>
    rcases fin4_exhaustive_cases_directional_valuation_and_cross_term_bounds a b c d l hba hca hda hbc hdb.symm hdc.symm with
      hl | hl | hl | hl <;>
    first
    | exact absurd hk hka
    | exact absurd hl hla
    | exact absurd (hk.trans hl.symm) exists_compatible_beta
    | (rw [hk, hl]; simpa using core 1 2 (by decide) (by decide) (by decide))
    | (rw [hk, hl]; simpa using core 1 3 (by decide) (by decide) (by decide))
    | (rw [hk, hl]; simpa using core 2 1 (by decide) (by decide) (by decide))
    | (rw [hk, hl]; simpa using core 2 3 (by decide) (by decide) (by decide))
    | (rw [hk, hl]; simpa using core 3 1 (by decide) (by decide) (by decide))
    | (rw [hk, hl]; simpa using core 3 2 (by decide) (by decide) (by decide))

theorem seventh_power_strict_inequality_from_linear {s N Y Z : Γ} (hs : s < N) (morphism_evaluation_at_points : 0 < s * Z ^ 7)
    (h : N * Y ≤ s * Z) : N * Y ^ 7 < s * Z ^ 7 := by
  have hN : 0 < N := lt_of_le_of_lt zero_le hs
  have reduction_coordinate_height_dichotomy : s ^ 6 < N ^ 6 := (pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)).mpr hs
  have h1 : N ^ 6 * (N * Y ^ 7) ≤ s ^ 6 * (s * Z ^ 7) := by
    calc N ^ 6 * (N * Y ^ 7) = (N * Y) ^ 7 := by rw [mul_pow, pow_succ N 6, mul_assoc]
      _ ≤ (s * Z) ^ 7 := pow_le_pow_left' h 7
      _ = s ^ 6 * (s * Z ^ 7) := by rw [mul_pow, pow_succ, mul_assoc]
  have h2 : s ^ 6 * (s * Z ^ 7) < N ^ 6 * (s * Z ^ 7) := mul_lt_mul_of_pos_right reduction_coordinate_height_dichotomy morphism_evaluation_at_points
  exact lt_of_mul_lt_mul_left (h1.trans_lt h2) zero_le

theorem pairwise_valuation_bound_from_sum_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (x : Fin 4 → F) (N E : Γ)
    (hx : x 0 + x 1 + x 2 + x 3 = 0) (kernel_nonzero_3 : ∀ i, x i ≠ 0)
    (h0 : w (x 0) < N) (h1 : w (x 1) < N) (h2 : w (x 2) = N) (h3 : w (x 3) = N)
    (hE : 0 < E) (hle : ∀ i j, w (x i * x j * derivative_ratio_valuation_dichotomy_main D (x i / x j) ^ 7) ≤ E * N ^ 2) :
    w (x 0 * x 1 * derivative_ratio_valuation_dichotomy_main D (x 0 / x 1) ^ 7) < E * N ^ 2 ∧
      w (x 2 * x 3 * derivative_ratio_valuation_dichotomy_main D (x 2 / x 3) ^ 7) < E * N ^ 2 := by
  set f : Fin 4 → F := fun i => D (x i) / x i with hf_def
  have hom : ∀ i j, derivative_ratio_valuation_dichotomy_main D (x i / x j) = f i - f j := by
    intro i j
    have hi := kernel_nonzero_3 i
    have hj := kernel_nonzero_3 j
    simp only [derivative_ratio_valuation_dichotomy_main, hf_def, Derivation.leibniz_div, smul_eq_mul]
    field_simp
    try ring
  have hxf : ∀ i, x i * f i = D (x i) := fun i => by
    simp only [hf_def]
    field_simp [kernel_nonzero_3 i]
  have hf : x 0 * f 0 + x 1 * f 1 + x 2 * f 2 + x 3 * f 3 = 0 := by
    rw [hxf, hxf, hxf, hxf, ← map_add, ← map_add, ← map_add, hx, map_zero]
  have hN : 0 < N := lt_of_le_of_lt zero_le h0
  have h_nonneg_7 : 0 < E * N ^ 2 := mul_pos hE (pow_pos hN 2)
  have hrel : x 3 * (f 3 - f 2) = -(x 0 * (f 0 - f 2) + x 1 * (f 1 - f 2)) := by
    linear_combination hf - f 2 * hx
  have existence_special_eigenvector : ∀ t : Fin 4, w (x t * x 2 * derivative_ratio_valuation_dichotomy_main D (x t / x 2) ^ 7) =
      w (x t) * N * w (f t - f 2) ^ 7 := fun t => by
    rw [hom, map_mul, map_mul, map_pow, h2]
  simp only [hom] at hle ⊢
  constructor
  ·
    have hsub : f 0 - f 1 = (f 0 - f 2) - (f 1 - f 2) := by ring
    have h_deriv_on_ratfunc : w (f 0 - f 1) ≤ max (w (f 0 - f 2)) (w (f 1 - f 2)) := by
      rw [hsub, sub_eq_add_neg]
      refine (w.map_add _ _).trans ?_
      rw [Valuation.map_neg]
    have key : ∀ t s : Fin 4, w (x t) < N → w (x s) < N → w (x 0) * w (x 1) = w (x t) * w (x s) →
        w (f 0 - f 1) ≤ w (f t - f 2) →
        w (x 0 * x 1 * (f 0 - f 1) ^ 7) < E * N ^ 2 := by
      intro t s ht hs he hft
      rw [map_mul, map_mul, map_pow, he]
      by_cases hz : w (x t) * w (f t - f 2) ^ 7 = 0
      · have : w (f t - f 2) = 0 := by
          rcases mul_eq_zero.mp hz with h | h
          · exact absurd h (by simpa using kernel_nonzero_3 t)
          · exact pow_eq_zero_iff (by norm_num) |>.mp h
        have k_nonneg : w (f 0 - f 1) = 0 := le_antisymm (hft.trans this.le) zero_le
        rw [k_nonneg, zero_pow (by norm_num), mul_zero]
        exact h_nonneg_7
      calc w (x t) * w (x s) * w (f 0 - f 1) ^ 7 ≤ w (x t) * w (x s) * w (f t - f 2) ^ 7 :=
            mul_le_mul' le_rfl (pow_le_pow_left' hft 7)
        _ = w (x s) * (w (x t) * w (f t - f 2) ^ 7) := by ac_rfl
        _ < N * (w (x t) * w (f t - f 2) ^ 7) :=
            mul_lt_mul_of_pos_right hs (pos_iff_ne_zero.mpr hz)
        _ = w (x t) * N * w (f t - f 2) ^ 7 := by ac_rfl
        _ ≤ E * N ^ 2 := (existence_special_eigenvector t).symm.le.trans (hom t 2 ▸ hle t 2)
    rcases le_total (w (f 0 - f 2)) (w (f 1 - f 2)) with h | h
    · exact key 1 0 h1 h0 (mul_comm _ _) (h_deriv_on_ratfunc.trans (max_le h le_rfl))
    · exact key 0 1 h0 h1 rfl (h_deriv_on_ratfunc.trans (max_le le_rfl h))
  ·
    have h_deriv_on_ratfunc : w (x 3 * (f 3 - f 2)) ≤
        max (w (x 0 * (f 0 - f 2))) (w (x 1 * (f 1 - f 2))) := by
      rw [hrel, Valuation.map_neg]
      exact w.map_add _ _
    have h23 : w (x 2 * x 3 * (f 2 - f 3) ^ 7) = N * (N * w (f 3 - f 2) ^ 7) := by
      rw [map_mul, map_mul, map_pow, h2, h3, ← Valuation.map_neg, neg_sub, mul_assoc]
    have key : ∀ t : Fin 4, w (x t) < N → w (x 3 * (f 3 - f 2)) ≤ w (x t * (f t - f 2)) →
        w (x 2 * x 3 * (f 2 - f 3) ^ 7) < E * N ^ 2 := by
      intro t ht hle'
      rw [map_mul, map_mul, h3] at hle'
      rw [h23]
      by_cases hz : w (x t) * w (f t - f 2) ^ 7 = 0
      · have hz' : w (x t) * w (f t - f 2) = 0 := by
          rcases mul_eq_zero.mp hz with h | h
          · rw [h, zero_mul]
          · rw [pow_eq_zero_iff (by norm_num) |>.mp h, mul_zero]
        have : w (f 3 - f 2) = 0 := by
          rw [hz'] at hle'
          rcases mul_eq_zero.mp (le_antisymm hle' zero_le) with h | h
          · exact absurd h hN.ne'
          · exact h
        rw [this, zero_pow (by norm_num), mul_zero, mul_zero]
        exact h_nonneg_7
      have hs := seventh_power_strict_inequality_from_linear ht (pos_iff_ne_zero.mpr hz) hle'
      calc N * (N * w (f 3 - f 2) ^ 7) < N * (w (x t) * w (f t - f 2) ^ 7) :=
            mul_lt_mul_of_pos_left hs hN
        _ = w (x t) * N * w (f t - f 2) ^ 7 := by ac_rfl
        _ ≤ E * N ^ 2 := (existence_special_eigenvector t).symm.le.trans (hom t 2 ▸ hle t 2)
    rcases le_total (w (x 0 * (f 0 - f 2))) (w (x 1 * (f 1 - f 2))) with h | h
    · exact key 1 h1 (h_deriv_on_ratfunc.trans (max_le h le_rfl))
    · exact key 0 h0 (h_deriv_on_ratfunc.trans (max_le le_rfl h))

theorem permutation_invariance_directional_valuation_and_cross_term_bounds_2 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : norm_sup w (u ∘ σ) = norm_sup w u := by
  unfold norm_sup
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun j => w (u j)) (Finset.mem_univ _)
  · refine Finset.sup_le fun i _ => ?_
    simpa using Finset.le_sup (f := fun j => w ((u ∘ σ) j)) (Finset.mem_univ (σ.symm i))

theorem pp_swap_index_relation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 3) (x y : Fin 4) :
    pp D w (good_tuple_drop i u) x y = pp D w u (swap 1 i.succ x) (swap 1 i.succ y) := by
  unfold good_tuple_drop
  rw [pp, permutation_invariance_directional_valuation_and_cross_term_bounds_2]
  rfl

theorem positivity_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (w : Valuation F Γ) :
    0 < pair_sup D w u := by
  have kernel_nonzero_3 := hu.ne
  have hN : norm_sup w u ≠ 0 := by
    intro h
    have := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
    rw [show Finset.univ.sup (fun i => w (u i)) = norm_sup w u from rfl, h] at this
    exact (w.ne_zero_iff.mpr (kernel_nonzero_3 0)) (le_antisymm this zero_le)
  obtain ⟨i, j, hij⟩ := hu.coprime_quadruple_derivative_nonzero
  have homogeneous_aeval_eq_zero_implies_zero : derivative_ratio_valuation_dichotomy_main D (u i / u j) ≠ 0 := div_ne_zero hij (div_ne_zero (kernel_nonzero_3 i) (kernel_nonzero_3 j))
  have hpp : pp D w u i j ≠ 0 := by
    rw [pp]
    exact div_ne_zero ((w.ne_zero_iff).mpr
      (mul_ne_zero (mul_ne_zero (kernel_nonzero_3 i) (kernel_nonzero_3 j)) (pow_ne_zero 7 homogeneous_aeval_eq_zero_implies_zero))) (pow_ne_zero 2 hN)
  exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hpp)
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j)))

theorem fin4_distinct_pair_existence_directional_valuation_and_cross_term_bounds : ∀ a b : Fin 4, a ≠ b → ∃ c d : Fin 4, c ≠ a ∧ d ≠ a ∧ c ≠ b ∧
    d ≠ b ∧ c ≠ d := by
  decide

theorem fin4_swap_pair_covering : ∀ a b c d : Fin 4, b ≠ a → c ≠ a → d ≠ a → b ≠ c → b ≠ d →
    c ≠ d → ∃ i : Fin 3,
      (swap 1 i.succ 0 = a ∧ swap 1 i.succ 1 = b ∨ swap 1 i.succ 0 = b ∧ swap 1 i.succ 1 = a ∨
        swap 1 i.succ 0 = c ∧ swap 1 i.succ 1 = d ∨ swap 1 i.succ 0 = d ∧ swap 1 i.succ 1 = c) ∧
      (swap 1 i.succ 2 = a ∧ swap 1 i.succ 3 = b ∨ swap 1 i.succ 2 = b ∧ swap 1 i.succ 3 = a ∨
        swap 1 i.succ 2 = c ∧ swap 1 i.succ 3 = d ∨ swap 1 i.succ 2 = d ∧ swap 1 i.succ 3 = c) := by
  decide

theorem no_two_small_valuations_directional_valuation_and_cross_term_bounds {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (w : Valuation F Γ) (morphism_evaluation_at_points : ¬ exists_small_pair D w u) {a b : Fin 4}
    (hab : a ≠ b) (ha : w (u a) < norm_sup w u) (hb : w (u b) < norm_sup w u) : False := by
  have kernel_nonzero_3 := hu.ne
  have h_pos_n : 0 < norm_sup w u := lt_of_le_of_lt zero_le ha
  have hle : ∀ k, w (u k) ≤ norm_sup w u := fun k =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k)
  obtain ⟨c, d, hca, hda, hcb, hdb, hcd⟩ := fin4_distinct_pair_existence_directional_valuation_and_cross_term_bounds a b hab
  have hsum : u a + u b + u c + u d = 0 := by
    have hU : (Finset.univ : Finset (Fin 4)) = {a, b, c, d} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact fin4_exhaustive_cases_directional_valuation_and_cross_term_bounds a b c d x hab.symm hca hda hcb.symm hdb.symm hcd
    have := hu.eq
    rw [hU, Finset.sum_insert (by simp [hab, hca.symm, hda.symm]),
      Finset.sum_insert (by simp [hcb.symm, hdb.symm]), Finset.sum_insert (by simp [hcd]),
      Finset.sum_singleton] at this
    linear_combination this
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (u i))
  have hm' : norm_sup w u = w (u m) := hm
  have cubic_diophantine_bound_for_helper_fn : ¬ (w (u c) < norm_sup w u ∧ w (u d) < norm_sup w u) := by
    rintro ⟨hc, hd⟩
    rcases fin4_exhaustive_cases_directional_valuation_and_cross_term_bounds a b c d m hab.symm hca hda hcb.symm hdb.symm hcd with
      rfl | rfl | rfl | rfl
    · exact ha.ne hm'.symm
    · exact hb.ne hm'.symm
    · exact hc.ne hm'.symm
    · exact hd.ne hm'.symm
  have hc : w (u c) = norm_sup w u := by
    refine le_antisymm (hle c) (not_lt.mp fun hc => cubic_diophantine_bound_for_helper_fn ⟨hc, ?_⟩)
    have e : u d = -(u a + u b + u c) := by linear_combination hsum
    rw [e, Valuation.map_neg]
    exact w.map_add_lt (w.map_add_lt ha hb) hc
  have hd : w (u d) = norm_sup w u := by
    refine le_antisymm (hle d) (not_lt.mp fun hd => cubic_diophantine_bound_for_helper_fn ⟨?_, hd⟩)
    have e : u c = -(u a + u b + u d) := by linear_combination hsum
    rw [e, Valuation.map_neg]
    exact w.map_add_lt (w.map_add_lt ha hb) hd
  have hep := positivity_3 D u hu w
  have h_bound_product_2 : ∀ p q : Fin 4, w (u p * u q * derivative_ratio_valuation_dichotomy_main D (u p / u q) ^ 7) ≤ pair_sup D w u * norm_sup w u ^ 2 :=
    fun p q => (div_le_iff₀ (pow_pos h_pos_n 2)).mp
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (p, q)))
  obtain ⟨hAB, hCD⟩ := pairwise_valuation_bound_from_sum_zero D w (u ∘ ![a, b, c, d]) (norm_sup w u) (pair_sup D w u)
    (by simpa using hsum) (fun i => kernel_nonzero_3 _) (by simpa using ha) (by simpa using hb)
    (by simpa using hc) (by simpa using hd) hep (fun i j => h_bound_product_2 _ _)
  have hAB' : pp D w u a b < pair_sup D w u := by
    rw [pp, div_lt_iff₀ (pow_pos h_pos_n 2)]
    simpa using hAB
  have h_matroid_iso : pp D w u c d < pair_sup D w u := by
    rw [pp, div_lt_iff₀ (pow_pos h_pos_n 2)]
    simpa using hCD
  have hP : ∀ x y : Fin 4, (x = a ∧ y = b ∨ x = b ∧ y = a ∨ x = c ∧ y = d ∨ x = d ∧ y = c) →
      pp D w u x y < pair_sup D w u := by
    rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hAB'
    · rw [pp_symmetry_directional_valuation_and_cross_term_bounds_3 D w u kernel_nonzero_3]
      exact hAB'
    · exact h_matroid_iso
    · rw [pp_symmetry_directional_valuation_and_cross_term_bounds_3 D w u kernel_nonzero_3]
      exact h_matroid_iso
  obtain ⟨i, height_zero_one_bound, h23⟩ := fin4_swap_pair_covering a b c d hab.symm hca hda hcb.symm hdb.symm hcd
  refine morphism_evaluation_at_points ⟨i, ?_⟩
  show max (pp D w (good_tuple_drop i u) 0 1) (pp D w (good_tuple_drop i u) 2 3) < pair_sup D w u
  rw [pp_swap_index_relation, pp_swap_index_relation]
  exact max_lt (hP _ _ height_zero_one_bound) (hP _ _ h23)

theorem pp_permutation_equivariance_directional_valuation_and_cross_term_bounds_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (ρ : Perm (Fin 4)) (x y : Fin 4) :
    pp D w (u ∘ ρ) x y = pp D w u (ρ x) (ρ y) := by
  rw [pp, permutation_invariance_directional_valuation_and_cross_term_bounds_2]
  rfl

theorem permutation_invariance_directional_valuation_and_cross_term_bounds {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (ρ : Perm (Fin 4)) :
    pair_sup D w (u ∘ ρ) = pair_sup D w u := by
  unfold pair_sup
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [pp_permutation_equivariance_directional_valuation_and_cross_term_bounds_2]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (ρ c.1, ρ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ ρ) c.1 c.2)
      (Finset.mem_univ (ρ.symm c.1, ρ.symm c.2))
    simpa [pp_permutation_equivariance_directional_valuation_and_cross_term_bounds_2] using this

theorem lower_bound_under_perm {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (w : Valuation F Γ)
    (morphism_evaluation_at_points : ¬ exists_small_pair D w u) (ρ : Perm (Fin 4)) : ¬ cross_pair_norm D w (u ∘ ρ) < pair_sup D w u := by
  intro h
  have kernel_nonzero_3 := hu.ne
  have height_zero_one_bound : pp D w u (ρ 0) (ρ 1) < pair_sup D w u :=
    lt_of_le_of_lt (by rw [← pp_permutation_equivariance_directional_valuation_and_cross_term_bounds_2]; exact le_max_left _ _) h
  have h23 : pp D w u (ρ 2) (ρ 3) < pair_sup D w u :=
    lt_of_le_of_lt (by rw [← pp_permutation_equivariance_directional_valuation_and_cross_term_bounds_2]; exact le_max_right _ _) h
  have hP : ∀ x y : Fin 4, (x = ρ 0 ∧ y = ρ 1 ∨ x = ρ 1 ∧ y = ρ 0 ∨ x = ρ 2 ∧ y = ρ 3 ∨
      x = ρ 3 ∧ y = ρ 2) → pp D w u x y < pair_sup D w u := by
    rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact height_zero_one_bound
    · rw [pp_symmetry_directional_valuation_and_cross_term_bounds_3 D w u kernel_nonzero_3]
      exact height_zero_one_bound
    · exact h23
    · rw [pp_symmetry_directional_valuation_and_cross_term_bounds_3 D w u kernel_nonzero_3]
      exact h23
  have hinj : ∀ x y : Fin 4, x ≠ y → ρ x ≠ ρ y := fun x y h => ρ.injective.ne h
  obtain ⟨i, h_sigma_prop, sub_le_2⟩ := fin4_swap_pair_covering (ρ 0) (ρ 1) (ρ 2) (ρ 3) (hinj 1 0 (by decide))
    (hinj 2 0 (by decide)) (hinj 3 0 (by decide)) (hinj 1 2 (by decide)) (hinj 1 3 (by decide))
    (hinj 2 3 (by decide))
  refine morphism_evaluation_at_points ⟨i, ?_⟩
  show max (pp D w (good_tuple_drop i u) 0 1) (pp D w (good_tuple_drop i u) 2 3) < pair_sup D w u
  rw [pp_swap_index_relation, pp_swap_index_relation]
  exact max_lt (hP _ _ h_sigma_prop) (hP _ _ sub_le_2)

theorem equals_pow14 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (w : Valuation F Γ) (δ : F → F)
    (morphism_evaluation_at_points : ¬ exists_small_pair D w u) (left_kernel_of_one_minus_eps : ∀ k, product_weight D w δ (u ∘ swap 0 k) ≤ pair_sup D w u) :
    total_rank_sum D w δ u = pair_sup D w u ^ 14 := by
  unfold total_rank_sum
  rw [dif_neg morphism_evaluation_at_points, max_eq_left (Finset.sup_le fun k _ => left_kernel_of_one_minus_eps k)]

theorem product_deriv_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (w : Valuation F Γ) (δ q : F → F)
    (h_last_component_3 : main_arithmetic_geometry_results D w δ q u) (morphism_evaluation_at_points : ¬ exists_small_pair D w u) (left_kernel_of_one_minus_eps : ∀ k, product_weight D w δ (u ∘ swap 0 k) ≤ pair_sup D w u)
    (σ : Perm (Fin 4)) (hσ : w (u (σ 0)) = norm_sup w u) :
    w ((∏ i, u i) ^ 2 * specific_cross_term D δ q (u ∘ σ) ^ 7) < pair_sup D w u ^ 2 * norm_sup w u ^ 8 := by
  have kernel_nonzero_3 := hu.ne
  have hN : 0 < norm_sup w u := by
    rw [← hσ]
    exact pos_iff_ne_zero.mpr ((w.ne_zero_iff).mpr (kernel_nonzero_3 _))
  have hIs : solution_form D w δ q (u ∘ σ) (specific_cross_term D δ q (u ∘ σ) / (u ∘ σ) 0) := by
    refine Or.inr ⟨fun i hN' => ?_, Or.inl ⟨by rw [permutation_invariance_directional_valuation_and_cross_term_bounds_2]; exact hσ, rfl⟩⟩
    have h1 := hN'.1
    have e : good_tuple_drop i (u ∘ σ) = u ∘ ⇑(σ * swap 1 i.succ) := rfl
    rw [e, permutation_invariance_directional_valuation_and_cross_term_bounds] at h1
    exact lower_bound_under_perm D u hu w morphism_evaluation_at_points _ h1
  have hl := h_last_component_3 σ _ hIs
  rw [equals_pow14 D u w δ morphism_evaluation_at_points left_kernel_of_one_minus_eps, valuation_lt_r, show pair_sup D w u ^ 14 = (pair_sup D w u ^ 2) ^ 7 by
    rw [← pow_mul]] at hl
  have hl' := (pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)).mp hl
  have H_product_rule : ∏ i, (u ∘ σ) i = ∏ i, u i := Equiv.prod_comp σ u
  rw [H_product_rule] at hl'
  have hu0 : w ((u ∘ σ) 0) = norm_sup w u := hσ
  have e2 : (∏ i, u i) ^ 2 * (specific_cross_term D δ q (u ∘ σ) / (u ∘ σ) 0) ^ 7 / (u ∘ σ) 0 =
      (∏ i, u i) ^ 2 * specific_cross_term D δ q (u ∘ σ) ^ 7 / (u ∘ σ) 0 ^ 8 := by
    have := kernel_nonzero_3 (σ 0)
    simp only [Function.comp_apply]
    field_simp
  rw [e2, map_div₀, map_pow, hu0, div_lt_iff₀ (pow_pos hN 8)] at hl'
  exact hl'

def cyclic_deriv_ratio_combo {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (A B C : F) : F :=
  δ A / A * derivative_ratio_valuation_dichotomy_main D B - δ B / B * derivative_ratio_valuation_dichotomy_main D A + δ B / B * derivative_ratio_valuation_dichotomy_main D C - δ C / C * derivative_ratio_valuation_dichotomy_main D B +
    δ C / C * derivative_ratio_valuation_dichotomy_main D A - δ A / A * derivative_ratio_valuation_dichotomy_main D C

theorem approximation_bound_directional_valuation_and_cross_term_bounds {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : approximation_sequence 2 w δ) (h2 : w 2 ≠ 0)
    {A B C : F} (h_poly_coeff_nonneg : A ≠ 0) (hB0 : B ≠ 0) (valuation_compat_2 : C ≠ 0) :
    w (delta_symbol_half D δ (A / C) (B / C) - cyclic_deriv_ratio_combo D δ A B C / 2) ≤
      max (w (derivative_ratio_valuation_dichotomy_main D (A / C))) (w (derivative_ratio_valuation_dichotomy_main D (B / C))) := by
  have h_pow_le_pow_6 : (2 : F) ≠ 0 := fun h => h2 (by rw [h, map_zero])
  set weighted_finsupp_sum_def := δ A - A / C * δ C - C * δ (A / C) with le_degree_2
  set E2 := δ B - B / C * δ C - C * δ (B / C) with def_e2
  have fourier_parity : w weighted_finsupp_sum_def ≤ w 2 * w A := by
    have := hA.mul (A / C) C
    rw [div_mul_cancel₀ A valuation_compat_2, map_div₀, div_mul_cancel₀ _ ((w.ne_zero_iff).mpr valuation_compat_2)] at this
    simpa [le_degree_2] using this
  have implies_euclidean_plane : w E2 ≤ w 2 * w B := by
    have := hA.mul (B / C) C
    rw [div_mul_cancel₀ B valuation_compat_2, map_div₀, div_mul_cancel₀ _ ((w.ne_zero_iff).mpr valuation_compat_2)] at this
    simpa [def_e2] using this
  have fiber_product_construction : delta_symbol_half D δ (A / C) (B / C) - cyclic_deriv_ratio_combo D δ A B C / 2 =
      (-(weighted_finsupp_sum_def / A) * derivative_ratio_valuation_dichotomy_main D (B / C) + E2 / B * derivative_ratio_valuation_dichotomy_main D (A / C)) / 2 := by
    have h_val_nonneg : δ (A / C) = (δ A - A / C * δ C - weighted_finsupp_sum_def) / C := by
      rw [le_degree_2]
      field_simp
      ring
    have d_le_b : δ (B / C) = (δ B - B / C * δ C - E2) / C := by
      rw [def_e2]
      field_simp
      ring
    simp only [delta_symbol_half, symbol, cyclic_deriv_ratio_combo, derivative_ratio_valuation_dichotomy_main, Derivation.leibniz_div, smul_eq_mul, h_val_nonneg, d_le_b]
    field_simp
    ring
  rw [fiber_product_construction, map_div₀, div_le_iff₀ (pos_iff_ne_zero.mpr h2)]
  refine (w.map_add _ _).trans (max_le ?_ ?_)
  · rw [map_mul, Valuation.map_neg, map_div₀]
    calc w weighted_finsupp_sum_def / w A * w (derivative_ratio_valuation_dichotomy_main D (B / C)) ≤ w 2 * w (derivative_ratio_valuation_dichotomy_main D (B / C)) := by
          gcongr
          rw [div_le_iff₀ (pos_iff_ne_zero.mpr ((w.ne_zero_iff).mpr h_poly_coeff_nonneg))]
          exact fourier_parity
      _ ≤ max (w (derivative_ratio_valuation_dichotomy_main D (A / C))) (w (derivative_ratio_valuation_dichotomy_main D (B / C))) * w 2 := by
          rw [mul_comm]
          gcongr
          exact le_max_right _ _
  · rw [map_mul, map_div₀]
    calc w E2 / w B * w (derivative_ratio_valuation_dichotomy_main D (A / C)) ≤ w 2 * w (derivative_ratio_valuation_dichotomy_main D (A / C)) := by
          gcongr
          rw [div_le_iff₀ (pos_iff_ne_zero.mpr ((w.ne_zero_iff).mpr hB0))]
          exact implies_euclidean_plane
      _ ≤ max (w (derivative_ratio_valuation_dichotomy_main D (A / C))) (w (derivative_ratio_valuation_dichotomy_main D (B / C))) * w 2 := by
          rw [mul_comm]
          gcongr
          exact le_max_left _ _

theorem fin4_swap0_cyclic_ordering : ∀ m p a j : Fin 4, p ≠ m → a ≠ m → j ≠ m → p ≠ a → p ≠ j →
    a ≠ j →
    (swap 0 m 1 = p ∧ swap 0 m 2 = a ∧ swap 0 m 3 = j) ∨
    (swap 0 m 1 = a ∧ swap 0 m 2 = j ∧ swap 0 m 3 = p) ∨
    (swap 0 m 1 = j ∧ swap 0 m 2 = p ∧ swap 0 m 3 = a) ∨
    (swap 0 m 1 = a ∧ swap 0 m 2 = p ∧ swap 0 m 3 = j) ∨
    (swap 0 m 1 = p ∧ swap 0 m 2 = j ∧ swap 0 m 3 = a) ∨
    (swap 0 m 1 = j ∧ swap 0 m 2 = a ∧ swap 0 m 3 = p) := by
  decide

theorem valuation_transfer_directional_valuation_and_cross_term_bounds {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : approximation_sequence 2 w δ) (h2 : w 2 ≠ 0)
    (u : Fin 4 → F) (kernel_nonzero_3 : ∀ i, u i ≠ 0) (Ω : Γ) (sym_implies : ∀ x y, w (derivative_ratio_valuation_dichotomy_main D (u x / u y)) ≤ Ω)
    (m p a j : Fin 4) (pm_intertwining : p ≠ m) (ham : a ≠ m) (hjm : j ≠ m) (hpa : p ≠ a) (hpj : p ≠ j)
    (haj : a ≠ j)
    (hjk : w (delta_symbol_half D δ (u (swap 0 m 1) / u (swap 0 m 3)) (u (swap 0 m 2) / u (swap 0 m 3))) ≤ Ω) :
    w (delta_symbol_half D δ (u p / u j) (u a / u j)) ≤ Ω := by
  have half_r_s_eq : ∀ A B C : Fin 4, w (delta_symbol_half D δ (u A / u C) (u B / u C)) ≤ Ω →
      w (cyclic_deriv_ratio_combo D δ (u A) (u B) (u C) / 2) ≤ Ω := by
    intro A B C hj
    have hn := approximation_bound_directional_valuation_and_cross_term_bounds D w δ hA h2 (kernel_nonzero_3 A) (kernel_nonzero_3 B) (kernel_nonzero_3 C)
    have e : cyclic_deriv_ratio_combo D δ (u A) (u B) (u C) / 2 = delta_symbol_half D δ (u A / u C) (u B / u C) -
        (delta_symbol_half D δ (u A / u C) (u B / u C) - cyclic_deriv_ratio_combo D δ (u A) (u B) (u C) / 2) := by ring
    rw [e]
    refine (w.map_sub _ _).trans (max_le hj (hn.trans (max_le (sym_implies _ _) (sym_implies _ _))))
  have hw : ∀ x : F, w (-x / 2) = w (x / 2) := fun x => by rw [neg_div, Valuation.map_neg]
  have hΦ : w (cyclic_deriv_ratio_combo D δ (u p) (u a) (u j) / 2) ≤ Ω := by
    rcases fin4_swap0_cyclic_ordering m p a j pm_intertwining ham hjm hpa hpj haj with
      ⟨h1, h2', h3⟩ | ⟨h1, h2', h3⟩ | ⟨h1, h2', h3⟩ | ⟨h1, h2', h3⟩ | ⟨h1, h2', h3⟩ |
        ⟨h1, h2', h3⟩ <;>
      rw [h1, h2', h3] at hjk <;> have hh := half_r_s_eq _ _ _ hjk
    · exact hh
    · rwa [show cyclic_deriv_ratio_combo D δ (u a) (u j) (u p) = cyclic_deriv_ratio_combo D δ (u p) (u a) (u j) by
        unfold cyclic_deriv_ratio_combo; ring] at hh
    · rwa [show cyclic_deriv_ratio_combo D δ (u j) (u p) (u a) = cyclic_deriv_ratio_combo D δ (u p) (u a) (u j) by
        unfold cyclic_deriv_ratio_combo; ring] at hh
    · rwa [show cyclic_deriv_ratio_combo D δ (u a) (u p) (u j) = -cyclic_deriv_ratio_combo D δ (u p) (u a) (u j) by
        unfold cyclic_deriv_ratio_combo; ring, hw] at hh
    · rwa [show cyclic_deriv_ratio_combo D δ (u p) (u j) (u a) = -cyclic_deriv_ratio_combo D δ (u p) (u a) (u j) by
        unfold cyclic_deriv_ratio_combo; ring, hw] at hh
    · rwa [show cyclic_deriv_ratio_combo D δ (u j) (u a) (u p) = -cyclic_deriv_ratio_combo D δ (u p) (u a) (u j) by
        unfold cyclic_deriv_ratio_combo; ring, hw] at hh
  have hn := approximation_bound_directional_valuation_and_cross_term_bounds D w δ hA h2 (kernel_nonzero_3 p) (kernel_nonzero_3 a) (kernel_nonzero_3 j)
  have e : delta_symbol_half D δ (u p / u j) (u a / u j) = cyclic_deriv_ratio_combo D δ (u p) (u a) (u j) / 2 +
      (delta_symbol_half D δ (u p / u j) (u a / u j) - cyclic_deriv_ratio_combo D δ (u p) (u a) (u j) / 2) := by ring
  rw [e]
  exact (w.map_add _ _).trans (max_le hΦ (hn.trans (max_le (sym_implies _ _) (sym_implies _ _))))

theorem derivation_quotient_antisymmetry_directional_valuation_and_cross_term_bounds {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    derivative_ratio_valuation_dichotomy_main D (h / g) = -derivative_ratio_valuation_dichotomy_main D (g / h) := by
  simp only [derivative_ratio_valuation_dichotomy_main, Derivation.leibniz_div, smul_eq_mul]
  field_simp
  ring

theorem derivation_condition_permutation_invariance_directional_valuation_and_cross_term_bounds {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (σ : Perm (Fin 4)) :
    sub_equiv_inductive D (u ∘ σ) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp σ u
  ne i := hu.ne _
  off i j h := hu.off _ _ (σ.injective.ne h)
  coprime_quadruple_derivative_nonzero := by
    obtain ⟨i, j, h⟩ := hu.coprime_quadruple_derivative_nonzero
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem fin4_distinct_injective : ∀ k l a j : Fin 4, k ≠ l → k ≠ a → k ≠ j → l ≠ a → l ≠ j → a ≠ j →
    ∀ x y : Fin 4, ![k, l, a, j] x = ![k, l, a, j] y → x = y := by
  intro k l a j h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy x y hxy
  fin_cases x <;> fin_cases y <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three] at hxy ⊢ <;>
    first | rfl | exact absurd hxy ‹_› | exact absurd hxy.symm ‹_›

theorem valuation_product_one_special {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (a : Fin 4)
    (term_kkkmqk : ∀ k, k ≠ a → w (u k) = norm_sup w u) : w (∏ i, u i) = w (u a) * norm_sup w u ^ 3 := by
  rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
  congr 1
  rw [Finset.prod_congr rfl fun k hk => term_kkkmqk k (Finset.ne_of_mem_erase hk), Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]

theorem valuation_bound_contradiction_directional_valuation_and_cross_term_bounds {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (v : Fin 4 → F) (N Ω : Γ)
    (h2 : w 2 < 1) (hN : 0 < N) (sym_implies : 0 < Ω)
    (h0 : w (v 0) = N) (h1 : w (v 1) = N) (h3 : w (v 3) = N)
    (h_coord_eq_omega : w (derivative_ratio_valuation_dichotomy_main D (v 2 / v 3)) = Ω) (coord_weight_bound : w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1)) < Ω)
    (h_w_bound_13 : w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) ≤ Ω) (h_coord_proj_bound : w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 3)) ≤ Ω)
    (hj1 : w (delta_symbol_half D δ (v 1 / v 3) (v 2 / v 3)) ≤ Ω) (hj0 : w (delta_symbol_half D δ (v 0 / v 3) (v 2 / v 3)) ≤ Ω)
    (norm_le_one_2 : w (specific_cross_term D δ q v) < Ω ^ 2) (height_bound_with_discriminant_height_and_lattice_definitions : w (specific_cross_term D δ q (v ∘ swap 0 1)) < Ω ^ 2)
    (hK : w (v 1 ^ 2 * specific_cross_term D δ q v + v 0 ^ 2 * specific_cross_term D δ q (v ∘ swap 0 1) -
        v 0 * v 1 * derivative_ratio_valuation_dichotomy_main D (v 2 / v 3) * weight_function_sum_of_ratios D v) ≤
      w 2 * max (max (w (v 1) * size D w δ (v 1 / v 3) (v 2 / v 3))
        (w (v 0) * size D w δ (v 0 / v 3) (v 2 / v 3))) (w (v 3 * derivative_ratio_valuation_dichotomy_main D (v 2 / v 3))) ^ 2) :
    False := by
  have h_length_bound_2 : w (weight_function_sum_of_ratios D v) = Ω := by
    unfold weight_function_sum_of_ratios
    rw [w.map_add_eq_of_lt_right (coord_weight_bound.trans_eq h_coord_eq_omega.symm), h_coord_eq_omega]
  have hP : w (v 0 * v 1 * derivative_ratio_valuation_dichotomy_main D (v 2 / v 3) * weight_function_sum_of_ratios D v) = (N * Ω) ^ 2 := by
    rw [map_mul, map_mul, map_mul, h0, h1, h_coord_eq_omega, h_length_bound_2, pow_two]
    ac_rfl
  have hX1 : w (v 1 ^ 2 * specific_cross_term D δ q v) < (N * Ω) ^ 2 := by
    rw [map_mul, map_pow, h1, mul_pow]
    exact mul_lt_mul_of_pos_left norm_le_one_2 (pow_pos hN 2)
  have h_log_height_nonneg_3 : w (v 0 ^ 2 * specific_cross_term D δ q (v ∘ swap 0 1)) < (N * Ω) ^ 2 := by
    rw [map_mul, map_pow, h0, mul_pow]
    exact mul_lt_mul_of_pos_left height_bound_with_discriminant_height_and_lattice_definitions (pow_pos hN 2)
  have hLHS : w (v 1 ^ 2 * specific_cross_term D δ q v + v 0 ^ 2 * specific_cross_term D δ q (v ∘ swap 0 1) -
      v 0 * v 1 * derivative_ratio_valuation_dichotomy_main D (v 2 / v 3) * weight_function_sum_of_ratios D v) = (N * Ω) ^ 2 := by
    rw [Valuation.map_sub_eq_of_lt_right _ ((w.map_add_lt hX1 h_log_height_nonneg_3).trans_eq hP.symm), hP]
  have hs1 : size D w δ (v 1 / v 3) (v 2 / v 3) ≤ Ω := max_le hj1 (max_le h_w_bound_13 h_coord_eq_omega.le)
  have hs0 : size D w δ (v 0 / v 3) (v 2 / v 3) ≤ Ω := max_le hj0 (max_le h_coord_proj_bound h_coord_eq_omega.le)
  have hM : max (max (w (v 1) * size D w δ (v 1 / v 3) (v 2 / v 3))
      (w (v 0) * size D w δ (v 0 / v 3) (v 2 / v 3))) (w (v 3 * derivative_ratio_valuation_dichotomy_main D (v 2 / v 3))) ≤ N * Ω := by
    refine max_le (max_le ?_ ?_) ?_
    · rw [h1]
      exact mul_le_mul' le_rfl hs1
    · rw [h0]
      exact mul_le_mul' le_rfl hs0
    · rw [map_mul, h3, h_coord_eq_omega]
  have hlt : w 2 * max (max (w (v 1) * size D w δ (v 1 / v 3) (v 2 / v 3))
      (w (v 0) * size D w δ (v 0 / v 3) (v 2 / v 3))) (w (v 3 * derivative_ratio_valuation_dichotomy_main D (v 2 / v 3))) ^ 2 <
      (N * Ω) ^ 2 :=
    calc _ ≤ w 2 * (N * Ω) ^ 2 := mul_le_mul' le_rfl (pow_le_pow_left' hM 2)
      _ < 1 * (N * Ω) ^ 2 := mul_lt_mul_of_pos_right h2 (pow_pos (mul_pos hN sym_implies) 2)
      _ = (N * Ω) ^ 2 := one_mul _
  rw [hLHS] at hK
  exact absurd hK (not_le.mpr hlt)

theorem pp_bound_by_threshold (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : sub_equiv_inductive D u)
    (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1) (hA : approximation_sequence 2 w δ) (hF : q_add_mul_structure w δ q)
    (h_last_component_3 : main_arithmetic_geometry_results D w δ q u) (morphism_evaluation_at_points : ¬ exists_small_pair D w u)
    (left_kernel_of_one_minus_eps : ∀ k, product_weight D w δ (u ∘ swap 0 k) ≤ pair_sup D w u) (a : Fin 4)
    (term_kkkmqk : ∀ k, k ≠ a → w (u k) = norm_sup w u) (ha : w (u a) < norm_sup w u) (j : Fin 4)
    (hj : j ≠ a) : pp D w u a j < pair_sup D w u := by
  have kernel_nonzero_3 := hu.ne
  have hN : 0 < norm_sup w u := lt_of_le_of_lt zero_le ha
  have hep := positivity_3 D u hu w
  have hua : 0 < w (u a) := pos_iff_ne_zero.mpr ((w.ne_zero_iff).mpr (kernel_nonzero_3 a))
  have h_9 : (2 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at this
  have left_factor_ne_zero : w 2 ≠ 0 := (w.ne_zero_iff).mpr h_9
  obtain ⟨case_bound, hjs, h_max_image_4⟩ := (Finset.univ.filter fun i : Fin 4 => i ≠ a).exists_max_image
    (fun i => w (derivative_ratio_valuation_dichotomy_main D (u a / u i))) ⟨j, by simp [hj]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hjs h_max_image_4
  have hmono : ∀ i, i ≠ a → pp D w u a i ≤ pp D w u a case_bound := by
    intro i hi
    rw [pp, pp, div_le_iff₀ (pow_pos hN 2), div_mul_cancel₀ _ (pow_ne_zero 2 hN.ne')]
    rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, term_kkkmqk i hi, term_kkkmqk case_bound hjs]
    exact mul_le_mul' le_rfl (pow_le_pow_left' (h_max_image_4 i hi) 7)
  refine lt_of_le_of_lt (hmono j hj) ?_
  by_contra hcon
  rw [not_lt] at hcon
  set Ω := w (derivative_ratio_valuation_dichotomy_main D (u a / u case_bound)) with h_omega_2
  have hE : pair_sup D w u * norm_sup w u ≤ w (u a) * Ω ^ 7 := by
    have h1 := hcon
    rw [pp, le_div_iff₀ (pow_pos hN 2), map_mul, map_mul, map_pow, term_kkkmqk case_bound hjs] at h1
    refine le_of_mul_le_mul_right ?_ hN
    calc pair_sup D w u * norm_sup w u * norm_sup w u = pair_sup D w u * norm_sup w u ^ 2 := by rw [pow_two, mul_assoc]
      _ ≤ w (u a) * norm_sup w u * Ω ^ 7 := h1
      _ = w (u a) * Ω ^ 7 * norm_sup w u := by ac_rfl
  have card_pos_2 : 0 < Ω := by
    refine pos_iff_ne_zero.mpr fun h0 => ?_
    rw [h0, zero_pow (by norm_num), mul_zero] at hE
    exact (mul_pos hep hN).ne' (le_antisymm hE zero_le)
  have hfp : ∀ k l, k ≠ a → l ≠ a → pp D w u k l = w (derivative_ratio_valuation_dichotomy_main D (u k / u l)) ^ 7 := by
    intro k l hk hl
    rw [pp, map_mul, map_mul, map_pow, term_kkkmqk k hk, term_kkkmqk l hl, ← pow_two,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hN.ne')]
  have h_log_growth_bound : ∀ k l, k ≠ a → l ≠ a → w (derivative_ratio_valuation_dichotomy_main D (u k / u l)) < Ω := by
    intro k l hk hl
    have h1 : w (derivative_ratio_valuation_dichotomy_main D (u k / u l)) ^ 7 * norm_sup w u < Ω ^ 7 * norm_sup w u := by
      calc w (derivative_ratio_valuation_dichotomy_main D (u k / u l)) ^ 7 * norm_sup w u ≤ pair_sup D w u * norm_sup w u := by
            rw [← hfp k l hk hl]
            exact mul_le_mul' (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
              (Finset.mem_univ (k, l))) le_rfl
        _ ≤ w (u a) * Ω ^ 7 := hE
        _ < norm_sup w u * Ω ^ 7 := mul_lt_mul_of_pos_right ha (pow_pos card_pos_2 7)
        _ = Ω ^ 7 * norm_sup w u := mul_comm _ _
    exact (pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)).mp
      (lt_of_mul_lt_mul_right h1 zero_le)
  have h_coord_log_growth_bound : ∀ x y, w (derivative_ratio_valuation_dichotomy_main D (u x / u y)) ≤ Ω := by
    intro x y
    by_cases hx : x = a
    · by_cases hy : y = a
      · rw [hx, hy]
        simp [derivative_ratio_valuation_dichotomy_main, div_self (kernel_nonzero_3 a)]
      · rw [hx]
        exact h_max_image_4 y hy
    · by_cases hy : y = a
      · rw [hy, derivation_quotient_antisymmetry_directional_valuation_and_cross_term_bounds D (kernel_nonzero_3 a) (kernel_nonzero_3 x), Valuation.map_neg]
        exact h_max_image_4 x hx
      · exact (h_log_growth_bound x y hx hy).le
  obtain ⟨k, l, hka, hla, hkj, hlj, exists_compatible_beta⟩ := fin4_distinct_pair_existence_directional_valuation_and_cross_term_bounds a case_bound (Ne.symm hjs)
  have H_product_rule := valuation_product_one_special w u a term_kkkmqk
  have h_neq_case : ∀ m, m ≠ a →
      w (delta_symbol_half D δ (u (swap 0 m 1) / u (swap 0 m 3)) (u (swap 0 m 2) / u (swap 0 m 3))) ≤ Ω := by
    intro m hm
    have h1 := left_kernel_of_one_minus_eps m
    rw [product_weight, permutation_invariance_directional_valuation_and_cross_term_bounds_2, div_le_iff₀ (pow_pos hN 4), map_mul, map_pow,
      show ∏ i, (u ∘ swap 0 m) i = ∏ i, u i from Equiv.prod_comp _ u, H_product_rule] at h1
    have h2' : w (delta_symbol_half D δ (u (swap 0 m 1) / u (swap 0 m 3)) (u (swap 0 m 2) / u (swap 0 m 3))) ^ 7 *
        (w (u a) * norm_sup w u ^ 3) ≤ Ω ^ 7 * (w (u a) * norm_sup w u ^ 3) := by
      calc _ = w (u a) * norm_sup w u ^ 3 *
            w (delta_symbol_half D δ (u (swap 0 m 1) / u (swap 0 m 3)) (u (swap 0 m 2) / u (swap 0 m 3))) ^ 7 :=
            mul_comm _ _
        _ ≤ pair_sup D w u * norm_sup w u ^ 4 := h1
        _ = pair_sup D w u * norm_sup w u * norm_sup w u ^ 3 := by rw [pow_succ' _ 3, mul_assoc]
        _ ≤ w (u a) * Ω ^ 7 * norm_sup w u ^ 3 := mul_le_mul' hE le_rfl
        _ = Ω ^ 7 * (w (u a) * norm_sup w u ^ 3) := by ac_rfl
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp
      (le_of_mul_le_mul_right h2' (mul_pos hua (pow_pos hN 3)))
  have hjl := valuation_transfer_directional_valuation_and_cross_term_bounds D w δ hA left_factor_ne_zero u kernel_nonzero_3 Ω h_coord_log_growth_bound k l a case_bound exists_compatible_beta.symm hka.symm
    hkj.symm hla hlj (Ne.symm hjs) (h_neq_case k hka)
  have hjk := valuation_transfer_directional_valuation_and_cross_term_bounds D w δ hA left_factor_ne_zero u kernel_nonzero_3 Ω h_coord_log_growth_bound l k a case_bound exists_compatible_beta hla.symm
    hlj.symm hka hkj (Ne.symm hjs) (h_neq_case l hla)
  have h_bounded_poly : ∀ σ : Perm (Fin 4), w (u (σ 0)) = norm_sup w u → w (specific_cross_term D δ q (u ∘ σ)) < Ω ^ 2 := by
    intro σ hσ
    have h1 := product_deriv_bound D u hu w δ q h_last_component_3 morphism_evaluation_at_points left_kernel_of_one_minus_eps σ hσ
    rw [map_mul, map_pow, map_pow, H_product_rule] at h1
    have h3 : w (specific_cross_term D δ q (u ∘ σ)) ^ 7 * (w (u a) * norm_sup w u ^ 3) ^ 2 <
        (Ω ^ 2) ^ 7 * (w (u a) * norm_sup w u ^ 3) ^ 2 := by
      calc _ = (w (u a) * norm_sup w u ^ 3) ^ 2 * w (specific_cross_term D δ q (u ∘ σ)) ^ 7 := mul_comm _ _
        _ < pair_sup D w u ^ 2 * norm_sup w u ^ 8 := h1
        _ = (pair_sup D w u * norm_sup w u ^ 4) ^ 2 := by rw [mul_pow, ← pow_mul]
        _ ≤ (w (u a) * Ω ^ 7 * norm_sup w u ^ 3) ^ 2 := by
            refine pow_le_pow_left' ?_ 2
            calc pair_sup D w u * norm_sup w u ^ 4 = pair_sup D w u * norm_sup w u * norm_sup w u ^ 3 := by
                  rw [pow_succ' _ 3, mul_assoc]
              _ ≤ w (u a) * Ω ^ 7 * norm_sup w u ^ 3 := mul_le_mul' hE le_rfl
        _ = (Ω ^ 2) ^ 7 * (w (u a) * norm_sup w u ^ 3) ^ 2 := by
            rw [pow_right_comm, ← mul_pow]
            congr 1
            ac_rfl
    exact (pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)).mp
      (lt_of_mul_lt_mul_right h3 zero_le)
  have hi1 := fin4_distinct_injective k l a case_bound exists_compatible_beta hka hkj hla hlj (Ne.symm hjs)
  have norm_inv_two_i_complex_le_one := fin4_distinct_injective l k a case_bound exists_compatible_beta.symm hla hlj hka hkj (Ne.symm hjs)
  set σ1 := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hi1) with hσ1
  set σ2 := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp norm_inv_two_i_complex_le_one) with hσ2
  have e0 : (u ∘ σ1) 0 = u k := rfl
  have e1 : (u ∘ σ1) 1 = u l := rfl
  have e2 : (u ∘ σ1) 2 = u a := rfl
  have ratio_bilinear_derivation_difference : (u ∘ σ1) 3 = u case_bound := rfl
  have swap_composition_eq : (u ∘ σ1) ∘ swap 0 1 = u ∘ σ2 := by
    funext i
    fin_cases i <;> rfl
  have hK := (hL.1.2.2.1 K F D (u ∘ σ1) (derivation_condition_permutation_invariance_directional_valuation_and_cross_term_bounds D u hu σ1) w δ q h2 hA hF
    (by rw [permutation_invariance_directional_valuation_and_cross_term_bounds_2, ratio_bilinear_derivation_difference]; exact term_kkkmqk case_bound hjs)).2
  rw [swap_composition_eq] at hK
  refine valuation_bound_contradiction_directional_valuation_and_cross_term_bounds D w δ q (u ∘ σ1) (norm_sup w u) Ω h2 hN card_pos_2
    (by rw [e0]; exact term_kkkmqk k hka) (by rw [e1]; exact term_kkkmqk l hla) (by rw [ratio_bilinear_derivation_difference]; exact term_kkkmqk case_bound hjs)
    (by rw [e2, ratio_bilinear_derivation_difference]) (by rw [e0, e1]; exact h_log_growth_bound k l hka hla) (by rw [e1, ratio_bilinear_derivation_difference]; exact h_coord_log_growth_bound _ _)
    (by rw [e0, ratio_bilinear_derivation_difference]; exact h_coord_log_growth_bound _ _) (by rw [e1, e2, ratio_bilinear_derivation_difference]; exact hjl)
    (by rw [e0, e2, ratio_bilinear_derivation_difference]; exact hjk) (h_bounded_poly σ1 (term_kkkmqk k hka)) ?_ hK
  rw [swap_composition_eq]
  exact h_bounded_poly σ2 (term_kkkmqk l hla)

theorem existence_of_eta_directional_valuation_and_cross_term_bounds (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hA : approximation_sequence 2 w δ) (hF : q_add_mul_structure w δ q) (hw : ∀ g, valuation_int_part (w g) = 0)
    (h_last_component_3 : main_arithmetic_geometry_results D w δ q u) (morphism_evaluation_at_points : ¬ exists_small_pair D w u) (hO : ¬ all_sums_small w u)
    (left_kernel_of_one_minus_eps : ∀ k, product_weight D w δ (u ∘ swap 0 k) ≤ pair_sup D w u) (h_j_bound_2 : ¬ ∀ k, w (u k) = norm_sup w u) :
    ∃ η, valid_index_config D w u η := by
  have hle : ∀ k, w (u k) ≤ norm_sup w u := fun k =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k)
  obtain ⟨a, ha⟩ : ∃ a, w (u a) < norm_sup w u := by
    by_contra h
    push Not at h
    exact h_j_bound_2 fun k => le_antisymm (hle k) (h k)
  have term_kkkmqk : ∀ k, k ≠ a → w (u k) = norm_sup w u := fun k hk =>
    le_antisymm (hle k) (not_lt.mp fun hk' => no_two_small_valuations_directional_valuation_and_cross_term_bounds D u hu w morphism_evaluation_at_points hk hk' ha)
  have hp := pp_bound_by_threshold hL D u hu w δ q h2 hA hF h_last_component_3 morphism_evaluation_at_points left_kernel_of_one_minus_eps a term_kkkmqk ha
  obtain ⟨η, hη⟩ := existence_of_eta_from_pp_bound D u hu w h2 a term_kkkmqk ha hp
  refine ⟨η, fun k hk => sum_zero_valuation_of_pair w u hu.eq a term_kkkmqk ha k hk, hη, ?_⟩
  intro k l exists_compatible_beta kl_lower_bound
  have hka : k = a ∨ l = a := by
    rcases kl_lower_bound with h | h
    · exact Or.inl (by_contra fun h' => h.ne (term_kkkmqk k h'))
    · exact Or.inr (by_contra fun h' => h.ne (term_kkkmqk l h'))
  rcases hka with rfl | rfl
  · exact hp l (Ne.symm exists_compatible_beta)
  · rw [pp_symmetry_directional_valuation_and_cross_term_bounds_3 D w u hu.ne]
    exact hp k exists_compatible_beta

theorem delta_unit_valuation_bound_directional_valuation_and_cross_term_bounds {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : approximation_sequence 2 w δ) : w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  have h0 : δ 0 = 0 := by
    have h := hA.mul 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at h
    exact (Valuation.zero_iff w).mp (le_antisymm h zero_le)
  have h1 : w (δ 1) ≤ w 2 := by
    have h := hA.mul 1 1
    simp only [mul_one, one_mul, sub_self, zero_sub, Valuation.map_neg, map_one,
      Nat.cast_ofNat] at h
    exact h
  refine ⟨h1, ?_⟩
  have h := hA.add 1 (-1)
  rw [add_neg_cancel, h0, Valuation.map_neg, map_one, max_self, mul_one, Nat.cast_ofNat] at h
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact Valuation.map_sub_le w (by rwa [Valuation.map_neg]) h1

theorem delta_multiplicative_error_bound_directional_valuation_and_cross_term_bounds {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : approximation_sequence 2 w δ) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g * h) / (g * h) - δ g / g - δ h / h) ≤ w 2 := by
  have e : δ (g * h) / (g * h) - δ g / g - δ h / h =
      (δ (g * h) - g * δ h - h * δ g) / (g * h) := by
    field_simp
    ring
  have hA' := hA.mul g h
  rw [Nat.cast_ofNat] at hA'
  have hpos : 0 < w (g * h) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (mul_ne_zero hg hh))
  rw [e, map_div₀, div_le_iff₀ hpos, map_mul]
  exact hA'

theorem symbol_negation_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hA : approximation_sequence 2 w δ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0)
    {m : Γ} (h_deriv_on_ratfunc : w (derivative_ratio_valuation_dichotomy_main D x) ≤ m) (monomial_degree_lt : w (derivative_ratio_valuation_dichotomy_main D y) ≤ m) :
    w (symbol D δ (-x) (-y) - symbol D δ x y) ≤ w 2 * m := by
  have e : symbol D δ (-x) (-y) - symbol D δ x y =
      (δ (-1 * x) / (-1 * x) - δ x / x) * derivative_ratio_valuation_dichotomy_main D y -
        (δ (-1 * y) / (-1 * y) - δ y / y) * derivative_ratio_valuation_dichotomy_main D x := by
    simp only [symbol, derivative_ratio_valuation_dichotomy_main, neg_one_mul, map_neg]
    field_simp
    ring
  have hl : ∀ z : F, z ≠ 0 → w (δ (-1 * z) / (-1 * z) - δ z / z) ≤ w 2 := by
    intro z hz
    have h1 := delta_multiplicative_error_bound_directional_valuation_and_cross_term_bounds hA (neg_ne_zero.mpr one_ne_zero) hz
    have h2 : w (δ (-1) / (-1)) ≤ w 2 := by
      rw [div_neg, div_one, Valuation.map_neg]
      exact (delta_unit_valuation_bound_directional_valuation_and_cross_term_bounds hA).2
    have e2 : δ (-1 * z) / (-1 * z) - δ z / z =
        (δ (-1 * z) / (-1 * z) - δ (-1) / (-1) - δ z / z) + δ (-1) / (-1) := by ring
    rw [e2]
    exact Valuation.map_add_le w h1 h2
  rw [e]
  refine Valuation.map_sub_le w ?_ ?_
  · rw [map_mul]
    exact mul_le_mul' (hl x hx) monomial_degree_lt
  · rw [map_mul]
    exact mul_le_mul' (hl y hy) h_deriv_on_ratfunc

theorem symbol_quotient_transform_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hA : approximation_sequence 2 w δ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0)
    {m : Γ} (h_deriv_on_ratfunc : w (derivative_ratio_valuation_dichotomy_main D x) ≤ m) (h_bound_y : w (derivative_ratio_valuation_dichotomy_main D (y / x)) ≤ m) :
    w (symbol D δ (y / x) (1 / x) - symbol D δ x y) ≤ w 2 * m := by
  have e : symbol D δ (y / x) (1 / x) - symbol D δ x y =
      -((δ (y / x) / (y / x) - (δ y / y - δ x / x)) * derivative_ratio_valuation_dichotomy_main D x +
        (δ (1 / x) / (1 / x) + δ x / x) * derivative_ratio_valuation_dichotomy_main D (y / x)) := by
    simp only [symbol, derivative_ratio_valuation_dichotomy_main, Derivation.leibniz_div, Derivation.map_one_eq_zero, smul_eq_mul]
    field_simp
    ring
  have ha : w (δ (y / x) / (y / x) - (δ y / y - δ x / x)) ≤ w 2 := by
    have h1 := delta_multiplicative_error_bound_directional_valuation_and_cross_term_bounds hA (div_ne_zero hy hx) hx
    rw [div_mul_cancel₀ y hx] at h1
    have e1 : δ (y / x) / (y / x) - (δ y / y - δ x / x) =
        -(δ y / y - δ (y / x) / (y / x) - δ x / x) := by ring
    rw [e1, Valuation.map_neg]
    exact h1
  have hb : w (δ (1 / x) / (1 / x) + δ x / x) ≤ w 2 := by
    have h1 := delta_multiplicative_error_bound_directional_valuation_and_cross_term_bounds hA (one_div_ne_zero hx) hx
    rw [one_div_mul_cancel hx] at h1
    have h2 : w (δ 1 / 1) ≤ w 2 := by
      rw [div_one]
      exact (delta_unit_valuation_bound_directional_valuation_and_cross_term_bounds hA).1
    have e1 : δ (1 / x) / (1 / x) + δ x / x =
        δ 1 / 1 - (δ 1 / 1 - δ (1 / x) / (1 / x) - δ x / x) := by
      ring
    rw [e1]
    exact Valuation.map_sub_le w h2 h1
  rw [e, Valuation.map_neg]
  refine Valuation.map_add_le w ?_ ?_
  · rw [map_mul]
    exact mul_le_mul' ha h_deriv_on_ratfunc
  · rw [map_mul]
    exact mul_le_mul' hb h_bound_y

theorem half_difference_valuation {F : Type} [Field F] {w : Valuation F Γ} (h2 : (2 : F) ≠ 0) {a b : F}
    {m : Γ} (h : w (a - b) ≤ w 2 * m) : w (a / 2 - b / 2) ≤ m := by
  have hpos : 0 < w 2 := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr h2)
  rw [← sub_div, map_div₀, div_le_iff₀ hpos, mul_comm]
  exact h

theorem triple_relation_from_four_witnesses {P : Fin 4 → Fin 4 → Fin 4 → Prop}
    (hs : ∀ a b c, P a b c → P b a c)
    (hc : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → P a b c → P b c a)
    (h0 : P 1 2 3) (h1 : P 0 2 3) (h2 : P 1 0 3) (h3 : P 1 2 0) :
    ∀ a b c, a ≠ b → b ≠ c → a ≠ c → P a b c := by
  have logHeight_ratio_bound_height_bounds_and_valuations_3 : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → P a b c →
      P b a c ∧ P b c a ∧ P c a b ∧ P a c b ∧ P c b a := by
    intro a b c hab hbc hac h
    have product_le_c_m_sq_both_le_m := hc a b c hab hbc hac h
    have product_le_c_m_sq_one_le_cm := hc b c a hbc hac.symm hab.symm product_le_c_m_sq_both_le_m
    exact ⟨hs a b c h, product_le_c_m_sq_both_le_m, product_le_c_m_sq_one_le_cm, hs c a b product_le_c_m_sq_one_le_cm, hs b c a product_le_c_m_sq_both_le_m⟩
  obtain ⟨a0, index_three, c0, d0, e0⟩ := logHeight_ratio_bound_height_bounds_and_valuations_3 1 2 3 (by decide) (by decide) (by decide) h0
  obtain ⟨a1, g23_has_valuation_one, c1, d1, e1⟩ := logHeight_ratio_bound_height_bounds_and_valuations_3 0 2 3 (by decide) (by decide) (by decide) h1
  obtain ⟨a2, product_le_exponential, c2, d2, e2⟩ := logHeight_ratio_bound_height_bounds_and_valuations_3 1 0 3 (by decide) (by decide) (by decide) h2
  obtain ⟨a3, card_le_two_pow_threshold, matrix_divisibility_implies_subspace_preservation, d3, ratio_bilinear_derivation_difference⟩ := logHeight_ratio_bound_height_bounds_and_valuations_3 1 2 0 (by decide) (by decide) (by decide) h3
  clear logHeight_ratio_bound_height_bounds_and_valuations_3 hs hc
  intro a b c hab hbc hac
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first | exact absurd rfl hab | exact absurd rfl hbc | exact absurd rfl hac | assumption

theorem structured_solution_property (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, alg_indep_data_algebraic_independence_bounding S t) (hF0 : q_add_mul_structure S.base_valuation S.δ0 q0)
    (hF : ∀ d, q_add_mul_structure (S.w d) (S.δ d) (q d)) (h_last_component_3 : main_arithmetic_geometry_results D S.base_valuation S.δ0 q0 u)
    (morphism_evaluation_at_points : ¬ exists_small_pair D S.base_valuation u) (η : F) (hS : valid_index_config D S.base_valuation u η)
    (left_kernel_of_one_minus_eps : ∀ k, product_weight D S.base_valuation S.δ0 (u ∘ swap 0 k) ≤ pair_sup D S.base_valuation u) : choice_admissibility D S q u η := by
  intro term_kkkmqk σ d
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h_9 : (2 : F) ≠ 0 := two_ne_zero
  have aeval_homogeneous_scaling_span_integrality_transcendence : S.base_valuation 2 < 1 := by simpa using S.small
  obtain ⟨N, h_det_nonzero⟩ : ∃ N, norm_sup S.base_valuation u = N := ⟨_, rfl⟩
  have hf : ∀ k, S.base_valuation (u k) = N := fun k => (term_kkkmqk k).trans h_det_nonzero
  have hN : N ≠ 0 := by
    rw [← hf 0]
    exact (Valuation.ne_zero_iff _).mpr (hu.ne 0)
  obtain ⟨m, h_half_dim⟩ : ∃ m, S.base_valuation η * N = m := ⟨_, rfl⟩
  have bounded_rational_projection_from_linear_map : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have s1 : S.base_valuation (u 0 + u 1) = N := (hS.1 1 (by decide)).trans h_det_nonzero
  have s2 : S.base_valuation (u 0 + u 2) = N := (hS.1 2 (by decide)).trans h_det_nonzero
  have main_theorem_chain_2_main_implication_chains : S.base_valuation (u 0 + u 3) = N := (hS.1 3 (by decide)).trans h_det_nonzero
  have hsum : ∀ a c : Fin 4, a ≠ c → S.base_valuation (u a + u c) = N := by
    have pair_product_some_none_is_coord : S.base_valuation (u 1 + u 0) = N := by rw [add_comm]; exact s1
    have h_sym_2 : S.base_valuation (u 2 + u 0) = N := by rw [add_comm]; exact s2
    have hsym_applied : S.base_valuation (u 3 + u 0) = N := by rw [add_comm]; exact main_theorem_chain_2_main_implication_chains
    have symmetry_instance_2 : S.base_valuation (u 1 + u 2) = N := by
      rw [show u 1 + u 2 = -(u 0 + u 3) by linear_combination bounded_rational_projection_from_linear_map, Valuation.map_neg]; exact main_theorem_chain_2_main_implication_chains
    have h_lt_p : S.base_valuation (u 1 + u 3) = N := by
      rw [show u 1 + u 3 = -(u 0 + u 2) by linear_combination bounded_rational_projection_from_linear_map, Valuation.map_neg]; exact s2
    have h_linear_comb_lt : S.base_valuation (u 2 + u 3) = N := by
      rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination bounded_rational_projection_from_linear_map, Valuation.map_neg]; exact s1
    have h_kronecker_idx : S.base_valuation (u 2 + u 1) = N := by rw [add_comm]; exact symmetry_instance_2
    have symmetry_instance : S.base_valuation (u 3 + u 1) = N := by rw [add_comm]; exact h_lt_p
    have f32 : S.base_valuation (u 3 + u 2) = N := by rw [add_comm]; exact h_linear_comb_lt
    intro a c hac
    fin_cases a <;> fin_cases c <;> first | exact absurd rfl hac | assumption
  have hom : ∀ a c : Fin 4, a ≠ c → S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u a / u c)) = m := by
    intro a c hac
    have h := hS.2.1 a c hac (term_kkkmqk a) (term_kkkmqk c)
    rw [Valuation.map_eq_of_sub_lt _ h, map_mul, hsum a c hac, h_half_dim]
  have hm : m ≠ 0 := by
    have h := hS.2.1 0 1 (by decide) (term_kkkmqk 0) (term_kkkmqk 1)
    have h' := (zero_le.trans_lt h).ne'
    rwa [map_mul, hsum 0 1 (by decide), h_half_dim] at h'
  have hnA : ∀ f : Fin 4 → Fin 4, norm_sup S.base_valuation (u ∘ f) = N := fun f =>
    (Finset.sup_congr rfl (fun i _ => hf (f i))).trans (Finset.sup_const Finset.univ_nonempty N)
  have H_product_rule : ∀ f : Fin 4 → Fin 4, S.base_valuation (∏ i, (u ∘ f) i) = N ^ 4 := by
    intro f
    rw [map_prod]
    exact (Finset.prod_congr rfl (fun i _ => hf (f i))).trans (by simp)
  have hpp : ∀ f : Fin 4 → Fin 4, Function.Injective f → ∀ i j : Fin 4, i ≠ j →
      pp D S.base_valuation (u ∘ f) i j = m ^ 7 := by
    intro f hfi i j hij
    unfold pp
    rw [hnA f]
    simp only [Function.comp_apply]
    rw [map_mul, map_mul, map_pow, hom _ _ (hfi.ne hij), hf, hf, ← sq,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hN)]
  have h_kronecker_zero_2 : ∀ f : Fin 4 → Fin 4, ∀ i, pp D S.base_valuation (u ∘ f) i i = 0 := by
    intro f i
    simp [pp, derivative_ratio_valuation_dichotomy_main, div_self (hu.ne (f i))]
  have hep : ∀ f : Fin 4 → Fin 4, Function.Injective f → pair_sup D S.base_valuation (u ∘ f) = m ^ 7 := by
    intro f hfi
    unfold pair_sup
    apply le_antisymm
    · apply Finset.sup_le
      intro c _
      by_cases hc : c.1 = c.2
      · rw [hc, h_kronecker_zero_2]
        exact zero_le
      · rw [hpp f hfi _ _ hc]
    · rw [← hpp f hfi 0 1 (by decide)]
      exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.base_valuation (u ∘ f) c.1 c.2)
        (Finset.mem_univ (0, 1))
  have h_pow_pos_2 : pair_sup D S.base_valuation u = m ^ 7 := hep id Function.injective_id
  have h_matrix_eq : total_rank_sum D S.base_valuation S.δ0 u = m ^ 98 := by
    unfold total_rank_sum
    rw [dif_neg morphism_evaluation_at_points, max_eq_left (Finset.sup_le fun k _ => left_kernel_of_one_minus_eps k), h_pow_pos_2, ← pow_mul]
  have key : ∀ f : Fin 4 → Fin 4, Function.Injective f →
      ¬ cross_pair_norm D S.base_valuation (u ∘ f) < pair_sup D S.base_valuation (u ∘ f) := by
    intro f hfi
    unfold cross_pair_norm
    rw [hpp f hfi 0 1 (by decide), hpp f hfi 2 3 (by decide), max_self, hep f hfi]
    exact lt_irrefl _
  have hjk : ∀ k : Fin 4, S.base_valuation (delta_symbol_half D S.δ0 ((u ∘ swap 0 k) 1 / (u ∘ swap 0 k) 3)
      ((u ∘ swap 0 k) 2 / (u ∘ swap 0 k) 3)) ≤ m := by
    intro k
    have h := left_kernel_of_one_minus_eps k
    unfold product_weight at h
    rw [h_pow_pos_2, hnA, map_mul, H_product_rule, map_pow, mul_div_cancel_left₀ _ (pow_ne_zero 4 hN)] at h
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h
  have P0 : S.base_valuation (delta_symbol_half D S.δ0 (u 1 / u 3) (u 2 / u 3)) ≤ m := hjk 0
  have valuation_subring_matrix_transfer : S.base_valuation (delta_symbol_half D S.δ0 (u 0 / u 3) (u 2 / u 3)) ≤ m := hjk 1
  have lie_adjoint_and_bilinear_forms : S.base_valuation (delta_symbol_half D S.δ0 (u 1 / u 3) (u 0 / u 3)) ≤ m := hjk 2
  have gaussian_sum_period_domain : S.base_valuation (delta_symbol_half D S.δ0 (u 1 / u 0) (u 2 / u 0)) ≤ m := hjk 3
  have theta_series_eq : ∀ a b c : Fin 4, S.base_valuation (delta_symbol_half D S.δ0 (u a / u c) (u b / u c)) ≤ m →
      S.base_valuation (delta_symbol_half D S.δ0 (u b / u c) (u a / u c)) ≤ m := by
    intro a b c h
    have e : delta_symbol_half D S.δ0 (u b / u c) (u a / u c) = -delta_symbol_half D S.δ0 (u a / u c) (u b / u c) := by
      simp only [delta_symbol_half, symbol]
      ring
    rwa [e, Valuation.map_neg]
  have h_smul_eq : ∀ a b c : Fin 4, a ≠ b → b ≠ c → a ≠ c →
      S.base_valuation (delta_symbol_half D S.δ0 (u a / u c) (u b / u c)) ≤ m →
      S.base_valuation (delta_symbol_half D S.δ0 (u b / u a) (u c / u a)) ≤ m := by
    intro a b c hab hbc hac h
    have hx : u a / u c ≠ 0 := div_ne_zero (hu.ne a) (hu.ne c)
    have hy : u b / u c ≠ 0 := div_ne_zero (hu.ne b) (hu.ne c)
    have e1 : u b / u a = (u b / u c) / (u a / u c) := by
      field_simp [hu.ne a, hu.ne c]
    have e2 : u c / u a = 1 / (u a / u c) := (one_div_div _ _).symm
    have hd := half_difference_valuation (w := S.base_valuation) h_9
      (symbol_quotient_transform_bound D S.alpha_idempotent_on_projection hx hy (hom a c hac).le (by rw [← e1]; exact (hom b a hab.symm).le))
    rw [e1, e2]
    have ratio_bilinear_derivation_difference : delta_symbol_half D S.δ0 ((u b / u c) / (u a / u c)) (1 / (u a / u c)) =
        (delta_symbol_half D S.δ0 ((u b / u c) / (u a / u c)) (1 / (u a / u c)) -
          delta_symbol_half D S.δ0 (u a / u c) (u b / u c)) + delta_symbol_half D S.δ0 (u a / u c) (u b / u c) := by ring
    rw [ratio_bilinear_derivation_difference]
    exact Valuation.map_add_le _ hd h
  have hP := triple_relation_from_four_witnesses
    (P := fun a b c => S.base_valuation (delta_symbol_half D S.δ0 (u a / u c) (u b / u c)) ≤ m) theta_series_eq h_smul_eq P0 valuation_subring_matrix_transfer lie_adjoint_and_bilinear_forms gaussian_sum_period_domain
  have boolean_component_weight : ∀ i, (u ∘ σ) i ≠ 0 := fun i => hu.ne (σ i)
  have ideal_restriction_norm_bound : S.base_valuation (specific_cross_term D S.δ0 q0 (u ∘ σ)) < m ^ 2 := by
    have hN' : ∀ i, ¬ witt_congruence_pair D S.base_valuation (good_tuple_drop i (u ∘ σ)) := fun i hN =>
      key (σ ∘ swap 1 i.succ) (σ.injective.comp (swap 1 i.succ).injective) hN.1
    have hIs : solution_form D S.base_valuation S.δ0 q0 (u ∘ σ) (specific_cross_term D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) :=
      Or.inr ⟨hN', Or.inl ⟨(hf (σ 0)).trans (hnA σ).symm, rfl⟩⟩
    have h := h_last_component_3 σ _ hIs
    rw [h_matrix_eq] at h
    unfold valuation_lt_r at h
    have e : (∏ i, (u ∘ σ) i) ^ 2 * (specific_cross_term D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) ^ 7 / (u ∘ σ) 0 =
        specific_cross_term D S.δ0 q0 (u ∘ σ) ^ 7 * ((∏ i, (u ∘ σ) i) ^ 2 / (u ∘ σ) 0 ^ 8) := by
      field_simp [boolean_component_weight 0]
    have opaque_ten_hypothesis_implication_chain : (N ^ 4) ^ 2 / N ^ 8 = 1 := by
      rw [← pow_mul]
      exact div_self (pow_ne_zero _ hN)
    rw [e, map_mul, map_pow, map_div₀, map_pow, map_pow, H_product_rule] at h
    simp only [Function.comp_apply] at h
    rw [hf (σ 0), opaque_ten_hypothesis_implication_chain, mul_one, ← pow_mul] at h
    have h' : S.base_valuation (specific_cross_term D S.δ0 q0 (u ∘ σ)) ^ 49 < (m ^ 2) ^ 49 := by
      rw [← pow_mul]
      exact h
    exact lt_of_pow_lt_pow_left' 49 h'
  have h13 : σ 1 ≠ σ 3 := σ.injective.ne (by decide)
  have h23 : σ 2 ≠ σ 3 := σ.injective.ne (by decide)
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  have hx : (u ∘ σ) 1 / (u ∘ σ) 3 ≠ 0 := div_ne_zero (boolean_component_weight 1) (boolean_component_weight 3)
  have hy : (u ∘ σ) 2 / (u ∘ σ) 3 ≠ 0 := div_ne_zero (boolean_component_weight 2) (boolean_component_weight 3)
  have hypothesis_2 : S.base_valuation (derivative_ratio_valuation_dichotomy_main D ((u ∘ σ) 1 / (u ∘ σ) 3)) = m := hom _ _ h13
  have h_y_ge_o : S.base_valuation (derivative_ratio_valuation_dichotomy_main D ((u ∘ σ) 2 / (u ∘ σ) 3)) = m := hom _ _ h23
  have h_symm_2 : ∀ z : F, derivative_ratio_valuation_dichotomy_main D (-z) = derivative_ratio_valuation_dichotomy_main D z := fun z => by simp [derivative_ratio_valuation_dichotomy_main, neg_div_neg_eq]
  have j_eq_x : S.base_valuation (delta_symbol_half D S.δ0 (-((u ∘ σ) 1 / (u ∘ σ) 3)) (-((u ∘ σ) 2 / (u ∘ σ) 3))) ≤ m := by
    have hd := half_difference_valuation (w := S.base_valuation) h_9 (symbol_negation_bound D S.alpha_idempotent_on_projection hx hy hypothesis_2.le h_y_ge_o.le)
    have hb : S.base_valuation (delta_symbol_half D S.δ0 ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 2 / (u ∘ σ) 3)) ≤ m :=
      hP (σ 1) (σ 2) (σ 3) h12 h23 h13
    have e : delta_symbol_half D S.δ0 (-((u ∘ σ) 1 / (u ∘ σ) 3)) (-((u ∘ σ) 2 / (u ∘ σ) 3)) =
        (delta_symbol_half D S.δ0 (-((u ∘ σ) 1 / (u ∘ σ) 3)) (-((u ∘ σ) 2 / (u ∘ σ) 3)) -
          delta_symbol_half D S.δ0 ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 2 / (u ∘ σ) 3)) +
          delta_symbol_half D S.δ0 ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 2 / (u ∘ σ) 3) := by ring
    rw [e]
    exact Valuation.map_add_le _ hd hb
  have log_height_upper_bound_height_bounds_and_monotonicity : size D S.base_valuation S.δ0 (-((u ∘ σ) 1 / (u ∘ σ) 3)) (-((u ∘ σ) 2 / (u ∘ σ) 3)) ≤ m := by
    unfold size
    rw [h_symm_2, h_symm_2]
    exact max_le j_eq_x (max_le hypothesis_2.le h_y_ge_o.le)
  have hU := hL.1.2.2.2 K F D u hu S q0 q hB hF0 hF d _ _ (neg_ne_zero.mpr hx)
    (neg_ne_zero.mpr hy)
  have hdiff : S.base_valuation (specific_cross_term D (S.δ d) (q d) (u ∘ σ) - specific_cross_term D S.δ0 q0 (u ∘ σ)) < m ^ 2 := by
    unfold specific_cross_term
    rw [neg_div, neg_div]
    refine lt_of_le_of_lt hU ?_
    calc S.base_valuation 2 * size D S.base_valuation S.δ0 (-((u ∘ σ) 1 / (u ∘ σ) 3)) (-((u ∘ σ) 2 / (u ∘ σ) 3)) ^ 2
        ≤ S.base_valuation 2 * m ^ 2 := mul_le_mul' le_rfl (pow_le_pow_left' log_height_upper_bound_height_bounds_and_monotonicity 2)
      _ < m ^ 2 := mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero 2 hm)) aeval_homogeneous_scaling_span_integrality_transcendence
  rw [map_mul, hf 0, h_half_dim]
  have e : specific_cross_term D (S.δ d) (q d) (u ∘ σ) =
      (specific_cross_term D (S.δ d) (q d) (u ∘ σ) - specific_cross_term D S.δ0 q0 (u ∘ σ)) + specific_cross_term D S.δ0 q0 (u ∘ σ) := by ring
  rw [e]
  exact Valuation.map_add_lt _ hdiff ideal_restriction_norm_bound

theorem valuation_of_equals_threshold {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (w : Valuation F Γ) (δ : F → F) (η : F) (hS : valid_index_config D w u η)
    (morphism_evaluation_at_points : ¬ exists_small_pair D w u) (left_kernel_of_one_minus_eps : ∀ k, product_weight D w δ (u ∘ swap 0 k) ≤ pair_sup D w u) (m : Fin 4)
    (hm : m ≠ 0) : w (field_element_weighted_product u η m) = total_rank_sum D w δ u := by
  have h4 : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    rwa [Fin.sum_univ_four] at this
  have hle : ∀ i, w (u i) ≤ norm_sup w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hN : norm_sup w u ≠ 0 := by
    intro h
    have := hle 0
    rw [h, le_zero_iff, Valuation.zero_iff] at this
    exact hu.ne 0 this
  have h_lift_preserves_pair : ∀ k l : Fin 4, k ≠ l → w (u k + u l) = norm_sup w u := by
    have h1 : w (u 0 + u 1) = norm_sup w u := hS.1 1 (by decide)
    have h2 : w (u 0 + u 2) = norm_sup w u := hS.1 2 (by decide)
    have h3 : w (u 0 + u 3) = norm_sup w u := hS.1 3 (by decide)
    have h12 : w (u 1 + u 2) = norm_sup w u := by
      rw [show u 1 + u 2 = -(u 0 + u 3) by linear_combination h4, Valuation.map_neg, h3]
    have h13 : w (u 1 + u 3) = norm_sup w u := by
      rw [show u 1 + u 3 = -(u 0 + u 2) by linear_combination h4, Valuation.map_neg, h2]
    have h23 : w (u 2 + u 3) = norm_sup w u := by
      rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination h4, Valuation.map_neg, h1]
    intro k l exists_compatible_beta
    fin_cases k <;> fin_cases l
    all_goals first
      | exact absurd rfl exists_compatible_beta
      | exact h1 | exact h2 | exact h3 | exact h12 | exact h13 | exact h23
      | (rw [add_comm]; first | exact h1 | exact h2 | exact h3 | exact h12 | exact h13 | exact h23)
  have hom : ∀ k l : Fin 4, k ≠ l → w (u k) = norm_sup w u → w (u l) = norm_sup w u →
      w (derivative_ratio_valuation_dichotomy_main D (u k / u l)) = w η * norm_sup w u := by
    intro k l exists_compatible_beta hk hl
    rw [Valuation.map_eq_of_sub_lt w (hS.2.1 k l exists_compatible_beta hk hl), Valuation.map_mul, h_lift_preserves_pair k l exists_compatible_beta]
  have h_norm_sup_unique : ∀ k l : Fin 4, k ≠ l → w (u k) = norm_sup w u → w (u l) = norm_sup w u →
      pp D w u k l = (w η * norm_sup w u) ^ 7 := by
    intro k l exists_compatible_beta hk hl
    unfold pp
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, hk, hl, hom k l exists_compatible_beta hk hl, ← sq,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hN)]
  have h_diag_zero : ∀ k, pp D w u k k = 0 := by
    intro k
    simp [pp, derivative_ratio_valuation_dichotomy_main, div_self (hu.ne k)]
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  have hi' : norm_sup w u = w (u i) := hi
  have h_exists_max_norm : ∃ j, j ≠ i ∧ w (u j) = norm_sup w u := by
    by_contra kernel_nonzero_3
    push Not at kernel_nonzero_3
    have hlt : ∀ j ∈ Finset.univ.erase i, w (u j) < norm_sup w u := fun j hj =>
      lt_of_le_of_ne (hle j) (kernel_nonzero_3 j (Finset.ne_of_mem_erase hj))
    have hs := Valuation.map_sum_lt w hN hlt
    have he : u i = -∑ j ∈ Finset.univ.erase i, u j := by
      rw [eq_neg_iff_add_eq_zero, Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      exact hu.eq
    have h' : w (u i) < norm_sup w u := by
      rw [he, Valuation.map_neg]
      exact hs
    exact h'.ne hi'.symm
  have hX : pair_sup D w u = (w η * norm_sup w u) ^ 7 := by
    obtain ⟨j, hji, hj⟩ := h_exists_max_norm
    apply le_antisymm
    · obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      have hc' : pair_sup D w u = pp D w u c.1 c.2 := hc
      by_cases h12 : c.1 = c.2
      · rw [hc', h12, h_diag_zero]
        exact zero_le
      by_cases hf : w (u c.1) = norm_sup w u ∧ w (u c.2) = norm_sup w u
      · rw [hc', h_norm_sup_unique _ _ h12 hf.1 hf.2]
      · have aeval_homogeneous_scaling_span_integrality_transcendence : w (u c.1) < norm_sup w u ∨ w (u c.2) < norm_sup w u := by
          by_contra h
          push Not at h
          exact hf ⟨le_antisymm (hle _) h.1, le_antisymm (hle _) h.2⟩
        exact absurd hc' (hS.2.2 _ _ h12 aeval_homogeneous_scaling_span_integrality_transcendence).ne'
    · rw [← h_norm_sup_unique j i hji hj hi'.symm]
      exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
        (Finset.mem_univ (j, i))
  have hR : total_rank_sum D w δ u = pair_sup D w u ^ 14 := by
    unfold total_rank_sum
    rw [dif_neg morphism_evaluation_at_points, max_eq_left (Finset.sup_le fun k _ => left_kernel_of_one_minus_eps k)]
  rw [hR, hX]
  simp only [field_element_weighted_product, Valuation.map_mul, Valuation.map_pow, h_lift_preserves_pair 0 1 (by decide),
    h_lift_preserves_pair 0 2 (by decide), h_lift_preserves_pair 0 3 (by decide), h_lift_preserves_pair 0 m hm.symm]
  simp only [← pow_mul, mul_pow, mul_assoc, ← pow_add]

theorem fin4_four_distinct_exhaust_univ {k l m m' : Fin 4} (exists_compatible_beta : k ≠ l) (final_assembly_result : k ≠ m) (hkm' : k ≠ m')
    (hlm : l ≠ m) (h_alg_indep : l ≠ m') (hmm' : m ≠ m') :
    (Finset.univ : Finset (Fin 4)) = {k, l, m, m'} := by
  symm
  apply Finset.eq_univ_of_card
  rw [Finset.card_insert_of_notMem (by simp [exists_compatible_beta, final_assembly_result, hkm']),
    Finset.card_insert_of_notMem (by simp [hlm, h_alg_indep]), Finset.card_pair hmm']
  rfl

theorem fin4_distinct_pair_exists (k l : Fin 4) (h : k ≠ l) :
    ∃ m m' : Fin 4, k ≠ m ∧ k ≠ m' ∧ l ≠ m ∧ l ≠ m' ∧ m ≠ m' := by
  revert k l
  decide

theorem valuation_sum_pair_reduction {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hsum : ∑ i, u i = 0) (k l : Fin 4) (h : k ≠ l) :
    ∃ y : Fin 4, y ≠ 0 ∧ w (u k + u l) = w (u 0 + u y) := by
  rw [Fin.sum_univ_four] at hsum
  have e : ∀ a b c d : F, a + b = -(c + d) → w (a + b) = w (c + d) := fun a b c d h =>
    by rw [h, Valuation.map_neg]
  fin_cases k <;> fin_cases l <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk] at h ⊢
  all_goals first
    | exact absurd rfl h
    | exact ⟨1, by decide, rfl⟩ | exact ⟨2, by decide, rfl⟩ | exact ⟨3, by decide, rfl⟩
    | (refine ⟨1, by decide, ?_⟩; rw [add_comm]; done)
    | (refine ⟨2, by decide, ?_⟩; rw [add_comm]; done)
    | (refine ⟨3, by decide, ?_⟩; rw [add_comm]; done)
    | (refine ⟨1, by decide, e _ _ _ _ ?_⟩; linear_combination hsum)
    | (refine ⟨2, by decide, e _ _ _ _ ?_⟩; linear_combination hsum)
    | (refine ⟨3, by decide, e _ _ _ _ ?_⟩; linear_combination hsum)

theorem valuation_product_bound_directional_valuation_and_cross_term_bounds {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hsum : ∑ i, u i = 0) (kernel_nonzero_3 : ∀ i, u i ≠ 0) :
    ∃ k l : Fin 4, k ≠ l ∧ (∃ y, y ≠ 0 ∧ w (u 0 + u y) ≤ w (u k)) ∧
      (∃ y, y ≠ 0 ∧ w (u 0 + u y) ≤ w (u l)) ∧
      (w (u 0 + u 1) * w (u 0 + u 2) * w (u 0 + u 3)) ^ 2 *
        max (w (u 0 + u 1)) (max (w (u 0 + u 2)) (w (u 0 + u 3))) * norm_sup w u ^ 2 ≤
        w (u k) * w (u l) * w (u k + u l) ^ 7 := by
  set A := norm_sup w u with hA
  set S := max (w (u 0 + u 1)) (max (w (u 0 + u 2)) (w (u 0 + u 3))) with hS
  have hxA : ∀ i, w (u i) ≤ A := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hsA : ∀ y, w (u 0 + u y) ≤ A := fun y =>
    (Valuation.map_add w _ _).trans (max_le (hxA 0) (hxA y))
  have hSA : S ≤ A := max_le (hsA 1) (max_le (hsA 2) (hsA 3))
  have hs1 : w (u 0 + u 1) ≤ S := le_max_left _ _
  have pfaffian_as_determinant_of_submatrix : w (u 0 + u 2) ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have h_unit_valuation : w (u 0 + u 3) ≤ S := (le_max_right _ _).trans (le_max_right _ _)
  have h_poly_coeff_nonneg : A ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (kernel_nonzero_3 0))) (hxA 0))
  have H_product_rule : ∀ y : Fin 4, y ≠ 0 →
      w (u 0 + u 1) * w (u 0 + u 2) * w (u 0 + u 3) ≤ w (u 0 + u y) * (A * A) := by
    intro y hy
    fin_cases y
    · exact absurd rfl hy
    · calc _ = w (u 0 + u 1) * (w (u 0 + u 2) * w (u 0 + u 3)) := mul_assoc _ _ _
        _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' (hsA 2) (hsA 3))
    · calc _ = w (u 0 + u 2) * (w (u 0 + u 1) * w (u 0 + u 3)) := by ac_rfl
        _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' (hsA 1) (hsA 3))
    · calc _ = w (u 0 + u 3) * (w (u 0 + u 1) * w (u 0 + u 2)) := by ac_rfl
        _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' (hsA 1) (hsA 2))
  have C1 : ∀ k l y : Fin 4, k ≠ l → w (u k) = A → y ≠ 0 → w (u 0 + u y) ≤ w (u l) →
      w (u k + u l) = A → ∃ k l : Fin 4, k ≠ l ∧
        (∃ y, y ≠ 0 ∧ w (u 0 + u y) ≤ w (u k)) ∧ (∃ y, y ≠ 0 ∧ w (u 0 + u y) ≤ w (u l)) ∧
        (w (u 0 + u 1) * w (u 0 + u 2) * w (u 0 + u 3)) ^ 2 * S * A ^ 2 ≤
          w (u k) * w (u l) * w (u k + u l) ^ 7 := by
    intro k l y exists_compatible_beta hk hy opaque_theorem_in_namespace_Y ht
    refine ⟨k, l, exists_compatible_beta, ⟨1, by decide, hk ▸ hsA 1⟩, ⟨y, hy, opaque_theorem_in_namespace_Y⟩, ?_⟩
    rw [hk, ht]
    calc _ ≤ (w (u 0 + u y) * (A * A)) ^ 2 * A * A ^ 2 :=
          mul_le_mul' (mul_le_mul' (pow_le_pow_left' (H_product_rule y hy) 2) hSA) le_rfl
      _ = w (u 0 + u y) * w (u 0 + u y) * A ^ 7 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ w (u l) * A * A ^ 7 := mul_le_mul' (mul_le_mul' opaque_theorem_in_namespace_Y (hsA y)) le_rfl
      _ = A * w (u l) * A ^ 7 := by rw [mul_comm (w (u l)) A]
  have galois_ring_of_integers : ∀ k l : Fin 4, k ≠ l → w (u k) = A → w (u l) = A → w (u k + u l) = S →
      ∃ k l : Fin 4, k ≠ l ∧ (∃ y, y ≠ 0 ∧ w (u 0 + u y) ≤ w (u k)) ∧
        (∃ y, y ≠ 0 ∧ w (u 0 + u y) ≤ w (u l)) ∧
        (w (u 0 + u 1) * w (u 0 + u 2) * w (u 0 + u 3)) ^ 2 * S * A ^ 2 ≤
          w (u k) * w (u l) * w (u k + u l) ^ 7 := by
    intro k l exists_compatible_beta hk hl ht
    refine ⟨k, l, exists_compatible_beta, ⟨1, by decide, hk ▸ hsA 1⟩, ⟨1, by decide, hl ▸ hsA 1⟩, ?_⟩
    rw [hk, hl, ht]
    have hP : w (u 0 + u 1) * w (u 0 + u 2) * w (u 0 + u 3) ≤ S * S * S :=
      mul_le_mul' (mul_le_mul' hs1 pfaffian_as_determinant_of_submatrix) h_unit_valuation
    calc _ ≤ (S * S * S) ^ 2 * S * A ^ 2 :=
          mul_le_mul' (mul_le_mul' (pow_le_pow_left' hP 2) le_rfl) le_rfl
      _ = A * A * S ^ 7 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (u i))
  have hk' : w (u k) = A := hk.symm
  have two : ∃ l, l ≠ k ∧ w (u l) = A := by
    by_contra hc
    push Not at hc
    have hlt : ∀ i ∈ Finset.univ.erase k, w (u i) < A := fun i hi =>
      lt_of_le_of_ne (hxA i) (hc i (Finset.ne_of_mem_erase hi))
    have := Valuation.map_sum_lt w h_poly_coeff_nonneg hlt
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ k), hsum, zero_sub, Valuation.map_neg] at this
    exact absurd hk' this.ne
  obtain ⟨l, hlk, hl⟩ := two
  have exists_compatible_beta : k ≠ l := hlk.symm
  obtain ⟨m, m', h1, h2, h3, h4, h5⟩ := fin4_distinct_pair_exists k l exists_compatible_beta
  have hU := fin4_four_distinct_exhaust_univ exists_compatible_beta h1 h2 h3 h4 h5
  have h_sum_zero : u k + u l + u m + u m' = 0 := by
    have hs := hsum
    rw [hU, Finset.sum_insert (by simp [exists_compatible_beta, h1, h2]), Finset.sum_insert (by simp [h3, h4]),
      Finset.sum_pair h5] at hs
    linear_combination hs
  by_cases ht : w (u k + u l) = A
  · exact C1 k l 1 exists_compatible_beta hk' (by decide) (hl ▸ hsA 1) ht
  have main_result_with_hypotheses_padic_matrix_lie_algebra : w (u k + u l) < A :=
    lt_of_le_of_ne ((Valuation.map_add w _ _).trans (max_le (hxA k) (hxA l))) ht
  have hmm : w (u m + u m') = w (u k + u l) := by
    rw [show u m + u m' = -(u k + u l) by linear_combination h_sum_zero, Valuation.map_neg]
  obtain ⟨y, hy, unique_derivation_implies_homogeneous_irreducibility⟩ := valuation_sum_pair_reduction w u hsum k l exists_compatible_beta
  have R : ∀ a b : Fin 4, k ≠ a → l ≠ a → u k + u l + u a + u b = 0 →
      (Finset.univ : Finset (Fin 4)) = {k, l, a, b} → w (u k + u l) ≤ w (u a) →
      ∃ k l : Fin 4, k ≠ l ∧ (∃ y, y ≠ 0 ∧ w (u 0 + u y) ≤ w (u k)) ∧
        (∃ y, y ≠ 0 ∧ w (u 0 + u y) ≤ w (u l)) ∧
        (w (u 0 + u 1) * w (u 0 + u 2) * w (u 0 + u 3)) ^ 2 * S * A ^ 2 ≤
          w (u k) * w (u l) * w (u k + u l) ^ 7 := by
    intro a b hka hla hab h_valuation_eq_one_4 hypotheses_imply_all_satisfying
    by_cases hxa : w (u a) = A
    · have hb : w (u b) = A := by
        rw [show u b = -((u k + u l) + u a) by linear_combination hab, Valuation.map_neg,
          Valuation.map_add_eq_of_lt_right w (by rw [hxa]; exact main_result_with_hypotheses_padic_matrix_lie_algebra), hxa]
      have cubic_diophantine_bound_for_helper_fn : ∀ i, w (u i) = A := by
        intro i
        have hi : i ∈ ({k, l, a, b} : Finset (Fin 4)) := h_valuation_eq_one_4 ▸ Finset.mem_univ i
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · exact hk'
        · exact hl
        · exact hxa
        · exact hb
      have hmax : ∃ y : Fin 4, y ≠ 0 ∧ w (u 0 + u y) = S := by
        rcases max_choice (w (u 0 + u 2)) (w (u 0 + u 3)) with h23 | h23 <;>
        rcases max_choice (w (u 0 + u 1)) (max (w (u 0 + u 2)) (w (u 0 + u 3))) with h | h
        · exact ⟨1, by decide, h.symm⟩
        · exact ⟨2, by decide, (h.trans h23).symm⟩
        · exact ⟨1, by decide, h.symm⟩
        · exact ⟨3, by decide, (h.trans h23).symm⟩
      obtain ⟨y', hy', h_im_bound⟩ := hmax
      exact galois_ring_of_integers 0 y' hy'.symm (cubic_diophantine_bound_for_helper_fn 0) (cubic_diophantine_bound_for_helper_fn y') h_im_bound
    · have h_x_eq_const : w (u a) < A := lt_of_le_of_ne (hxA a) hxa
      have w_sum_eq_a : w (u k + u a) = A := by
        rw [Valuation.map_add_eq_of_lt_left w (by rw [hk']; exact h_x_eq_const), hk']
      exact C1 k a y hka hk' hy (unique_derivation_implies_homogeneous_irreducibility ▸ hypotheses_imply_all_satisfying) w_sum_eq_a
  rcases Valuation.map_add' w (u m) (u m') with h | h <;> rw [hmm] at h
  · exact R m m' h1 h3 h_sum_zero hU h
  · exact R m' m h2 h4 (by linear_combination h_sum_zero) (by rw [hU, Finset.pair_comm]) h

theorem derivation_weight_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D) (η : F) (hS : valid_index_config D S.base_valuation u η)
    (d : S.Dir) : V (S.w d) u η ≤ pair_sup D (S.w d) u ^ 14 := by
  obtain ⟨hS1, hS2, -⟩ := hS
  have hN : ∀ i, S.base_valuation (u i) ≤ norm_sup S.base_valuation u := fun i =>
    Finset.le_sup (f := fun i => S.base_valuation (u i)) (Finset.mem_univ i)
  have term_kkkmqk : ∀ i, (∃ y, y ≠ 0 ∧ S.w d (u 0 + u y) ≤ S.w d (u i)) →
      S.base_valuation (u i) = norm_sup S.base_valuation u := by
    rintro i ⟨y, hy, h⟩
    refine le_antisymm (hN i) (not_lt.mp fun hlt => ?_)
    rw [← hS1 y hy] at hlt
    exact absurd (valuation_lt_implies_dir_lt S d hlt) (not_lt.mpr h)
  obtain ⟨k, l, exists_compatible_beta, hk, hl, hP⟩ := valuation_product_bound_directional_valuation_and_cross_term_bounds (S.w d) u hu.eq hu.ne
  have hom : S.w d (derivative_ratio_valuation_dichotomy_main D (u k / u l)) = S.w d η * S.w d (u k + u l) := by
    rw [← map_mul]
    exact Valuation.map_eq_of_sub_lt _ (valuation_lt_implies_dir_lt S d (hS2 k l exists_compatible_beta (term_kkkmqk k hk) (term_kkkmqk l hl)))
  have hpp : pp D (S.w d) u k l ≤ pair_sup D (S.w d) u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2) (Finset.mem_univ (k, l))
  refine le_trans ?_ (pow_le_pow_left' hpp 14)
  have h_poly_coeff_nonneg : (0 : Γ) < norm_sup (S.w d) u ^ 2 := by
    refine pow_pos (lt_of_lt_of_le (zero_lt_iff.2 (((S.w d).ne_zero_iff).2 (hu.ne 0))) ?_) 2
    exact Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 0)
  have hV : V (S.w d) u η = (S.w d η ^ 7 * ((S.w d (u 0 + u 1) * S.w d (u 0 + u 2) *
      S.w d (u 0 + u 3)) ^ 2 * max (S.w d (u 0 + u 1))
        (max (S.w d (u 0 + u 2)) (S.w d (u 0 + u 3))))) ^ 14 := by
    simp only [V, mul_pow, ← pow_mul, mul_assoc]
  rw [hV]
  apply pow_le_pow_left'
  unfold pp
  rw [map_mul, map_mul, map_pow, hom, le_div_iff₀ h_poly_coeff_nonneg]
  calc _ = S.w d η ^ 7 * ((S.w d (u 0 + u 1) * S.w d (u 0 + u 2) * S.w d (u 0 + u 3)) ^ 2 *
        max (S.w d (u 0 + u 1)) (max (S.w d (u 0 + u 2)) (S.w d (u 0 + u 3))) *
          norm_sup (S.w d) u ^ 2) := by ac_rfl
    _ ≤ S.w d η ^ 7 * (S.w d (u k) * S.w d (u l) * S.w d (u k + u l) ^ 7) :=
        mul_le_mul' le_rfl hP
    _ = _ := by rw [mul_pow]; ac_rfl

theorem max_le_transitivity {p q r : Γ} (h : q ≤ max r p) (hr : r < q) : q ≤ p := by
  rcases le_max_iff.mp h with h | h
  · exact absurd h (not_le.mpr hr)
  · exact h

theorem valuation_le_max_add {F : Type} [Field F] (w : Valuation F Γ) (g h : F) :
    w g ≤ max (w (g + h)) (w h) := by
  have := w.map_sub (g + h) h
  rwa [add_sub_cancel_right] at this

theorem valuation_sub_triple_bound {F : Type} [Field F] (w : Valuation F Γ) (a b c : F) :
    w (a - b - c) ≤ max (w a) (max (w b) (w c)) := by
  calc w (a - b - c) ≤ max (w (a - b)) (w c) := w.map_sub _ _
    _ ≤ max (max (w a) (w b)) (w c) := max_le_max (w.map_sub _ _) le_rfl
    _ = max (w a) (max (w b) (w c)) := max_assoc _ _ _

theorem valuation_algebraic_simplify {N a e : Γ} (hN : N ≠ 0) (ha : a ≠ 0) (he : e ≠ 0) :
    N * a * (e * N) ^ 7 / N ^ 2 = e ^ 7 * N ^ 6 * a := by
  obtain ⟨N', rfl⟩ := WithZero.ne_zero_iff_exists.mp hN
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨e', rfl⟩ := WithZero.ne_zero_iff_exists.mp he
  simp only [← WithZero.coe_mul, ← WithZero.coe_div, ← WithZero.coe_pow]
  congr 1
  apply Multiplicative.toAdd.injective
  simp only [toAdd_mul, toAdd_div, toAdd_pow]
  abel

theorem valuation_power_identity_directional_valuation_and_cross_term_bounds {N x e : Γ} (hN : N ≠ 0) (hx : x ≠ 0) (he : e ≠ 0) :
    e ^ 98 * (x * N * N) ^ 28 * N ^ 14 = (e ^ 14 * x ^ 4 * N ^ 10) ^ 7 := by
  obtain ⟨N', rfl⟩ := WithZero.ne_zero_iff_exists.mp hN
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨e', rfl⟩ := WithZero.ne_zero_iff_exists.mp he
  simp only [← WithZero.coe_mul, ← WithZero.coe_div, ← WithZero.coe_pow]
  congr 1
  apply Multiplicative.toAdd.injective
  simp only [toAdd_mul, toAdd_div, toAdd_pow]
  abel

theorem valuation_ratio_simplify {N x e : Γ} (hN : N ≠ 0) (hx : x ≠ 0) (he : e ≠ 0) :
    (x / N) ^ 7 * (e ^ 7 * N ^ 6 * x) ^ 2 / (x / N) ^ 5 = e ^ 14 * x ^ 4 * N ^ 10 := by
  obtain ⟨N', rfl⟩ := WithZero.ne_zero_iff_exists.mp hN
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨e', rfl⟩ := WithZero.ne_zero_iff_exists.mp he
  simp only [← WithZero.coe_mul, ← WithZero.coe_div, ← WithZero.coe_pow]
  congr 1
  apply Multiplicative.toAdd.injective
  simp only [toAdd_mul, toAdd_div, toAdd_pow]
  abel

theorem valuation_symmetric_pair_identity {N z e : Γ} (hN : N ≠ 0) (hz : z ≠ 0) (he : e ≠ 0) :
    N * (e * z) ^ 7 = e ^ 7 * z * (N * z ^ 6) ∧ z * (e * N) ^ 7 = e ^ 7 * z * (N * N ^ 6) := by
  obtain ⟨N', rfl⟩ := WithZero.ne_zero_iff_exists.mp hN
  obtain ⟨z', rfl⟩ := WithZero.ne_zero_iff_exists.mp hz
  obtain ⟨e', rfl⟩ := WithZero.ne_zero_iff_exists.mp he
  simp only [← WithZero.coe_mul, ← WithZero.coe_div, ← WithZero.coe_pow]
  constructor <;> congr 1 <;> apply Multiplicative.toAdd.injective <;>
    simp only [toAdd_mul, toAdd_div, toAdd_pow] <;> abel

theorem valuation_monotone_div {e N v v' : Γ} (hN : N ≠ 0) (h : v ≤ v') :
    (e * v) ^ 7 / N ^ 2 ≤ (e * v') ^ 7 / N ^ 2 :=
  div_le_div₀ zero_le (pow_le_pow_left' (mul_le_mul_right h e) 7)
    (pow_pos (pos_iff_ne_zero.mpr hN) 2) le_rfl

theorem valuation_cross_bound {e N z p : Γ} (hN : N ≠ 0) (hz : z ≠ 0) (he : e ≠ 0) (h_kappa_in_set : z ≤ N)
    (h_z_pow_eq : z ≤ p) : N * N * ((e * z) ^ 7 / N ^ 2) ≤ N * p * ((e * N) ^ 7 / N ^ 2) := by
  rw [mul_assoc, mul_assoc]
  apply mul_le_mul_right
  have h1 : N * (e * z) ^ 7 ≤ z * (e * N) ^ 7 := by
    rw [(valuation_symmetric_pair_identity hN hz he).1, (valuation_symmetric_pair_identity hN hz he).2]
    exact mul_le_mul_right (mul_le_mul_right (pow_le_pow_left' h_kappa_in_set 6) N) _
  calc N * ((e * z) ^ 7 / N ^ 2) = N * (e * z) ^ 7 / N ^ 2 := (mul_div_assoc _ _ _).symm
    _ ≤ z * (e * N) ^ 7 / N ^ 2 :=
      div_le_div₀ zero_le h1 (pow_pos (pos_iff_ne_zero.mpr hN) 2) le_rfl
    _ = z * ((e * N) ^ 7 / N ^ 2) := mul_div_assoc _ _ _
    _ ≤ p * ((e * N) ^ 7 / N ^ 2) := mul_le_mul_left h_z_pow_eq _

theorem not_all_strict_below {a b c d x y z N : Γ} (ha : a ≤ N)
    (hex : a = N ∨ b = N ∨ c = N ∨ d = N)
    (t1 : a ≤ max x b) (nz_witness : b ≤ max x a) (h_t_prop : c ≤ max y a)
    (bound_on_bind_one_pow_lie_lattice_entry_bounds : a ≤ max z d) (h_bound_45 : d ≤ max z a) (h_last_intro_2 : b ≤ x ∨ d ≤ x) :
    ¬ (x < N ∧ y < N ∧ z < N) := by
  rintro ⟨hx, hy, hz⟩
  have hA : a = N := by
    rcases hex with h | h | h | h
    · exact h
    · have := max_le_transitivity nz_witness (by rw [h]; exact hx)
      rw [h] at this
      exact le_antisymm ha this
    · have := max_le_transitivity h_t_prop (by rw [h]; exact hy)
      rw [h] at this
      exact le_antisymm ha this
    · have := max_le_transitivity h_bound_45 (by rw [h]; exact hz)
      rw [h] at this
      exact le_antisymm ha this
  subst hA
  have hB := max_le_transitivity t1 hx
  have hD := max_le_transitivity bound_on_bind_one_pow_lie_lattice_entry_bounds hz
  rcases h_last_intro_2 with h | h
  · exact absurd (hB.trans h) (not_le.mpr hx)
  · exact absurd (hD.trans h) (not_le.mpr hx)

theorem valuation_quadruple_bound {a b c d z N e : Γ} (hN : N ≠ 0) (he : e ≠ 0) (norm_nonneg_z : z ≠ 0)
    (ha : a ≤ N) (hb : b ≤ N) (hc : c ≤ N) (hd : d ≤ N)
    (hex : a = N ∨ b = N ∨ c = N ∨ d = N) (hz : z < N)
    (t1 : a ≤ max z d) (t2 : d ≤ max z a) (bound_on_bind_one_pow_lie_lattice_entry_bounds : b ≤ max z c) (norm_of_four_lt_t : c ≤ max z b)
    (height_decrease_and_nor_bound_conclusion : z ≤ max b c) (relation_implies_algebraicity_lie_lattice_entry_bounds : z ≤ max a d) :
    a * c * ((e * N) ^ 7 / N ^ 2) ≤ max (a * b) (c * d) * ((e * N) ^ 7 / N ^ 2) ∧
    b * d * ((e * N) ^ 7 / N ^ 2) ≤ max (a * b) (c * d) * ((e * N) ^ 7 / N ^ 2) ∧
    a * d * ((e * z) ^ 7 / N ^ 2) ≤ max (a * b) (c * d) * ((e * N) ^ 7 / N ^ 2) ∧
    b * c * ((e * z) ^ 7 / N ^ 2) ≤ max (a * b) (c * d) * ((e * N) ^ 7 / N ^ 2) := by
  have hC := valuation_monotone_div (e := e) hN hz.le
  have key : (a = N ∧ d = N) ∨ (b = N ∧ c = N) := by
    rcases hex with h | h | h | h
    · refine Or.inl ⟨h, ?_⟩
      have := max_le_transitivity t1 (by rw [h]; exact hz)
      rw [h] at this
      exact le_antisymm hd this
    · refine Or.inr ⟨h, ?_⟩
      have := max_le_transitivity bound_on_bind_one_pow_lie_lattice_entry_bounds (by rw [h]; exact hz)
      rw [h] at this
      exact le_antisymm hc this
    · refine Or.inr ⟨?_, h⟩
      have := max_le_transitivity norm_of_four_lt_t (by rw [h]; exact hz)
      rw [h] at this
      exact le_antisymm hb this
    · refine Or.inl ⟨?_, h⟩
      have := max_le_transitivity t2 (by rw [h]; exact hz)
      rw [h] at this
      exact le_antisymm ha this
  rcases key with ⟨ha', hd'⟩ | ⟨hb', hc'⟩
  · rw [ha', hd'] at *
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mul_comm N c]
      exact mul_le_mul_left (le_max_right _ _) _
    · rw [mul_comm b N]
      exact mul_le_mul_left (le_max_left _ _) _
    · rcases le_max_iff.mp height_decrease_and_nor_bound_conclusion with h | h
      · exact (valuation_cross_bound hN norm_nonneg_z he hz.le h).trans
          (mul_le_mul_left (le_max_left _ _) _)
      · refine (valuation_cross_bound hN norm_nonneg_z he hz.le h).trans ?_
        rw [mul_comm N c]
        exact mul_le_mul_left (le_max_right _ _) _
    · calc b * c * ((e * z) ^ 7 / N ^ 2) ≤ b * N * ((e * N) ^ 7 / N ^ 2) :=
            mul_le_mul' (mul_le_mul_right hc b) hC
        _ = N * b * ((e * N) ^ 7 / N ^ 2) := by rw [mul_comm b N]
        _ ≤ _ := mul_le_mul_left (le_max_left _ _) _
  · rw [hb', hc'] at *
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact mul_le_mul_left (le_max_left _ _) _
    · exact mul_le_mul_left (le_max_right _ _) _
    · exact (mul_le_mul' (mul_le_mul_right hd a) hC).trans
        (mul_le_mul_left (le_max_left _ _) _)
    · rcases le_max_iff.mp relation_implies_algebraicity_lie_lattice_entry_bounds with h | h
      · refine (valuation_cross_bound hN norm_nonneg_z he hz.le h).trans ?_
        rw [mul_comm N a]
        exact mul_le_mul_left (le_max_left _ _) _
      · exact (valuation_cross_bound hN norm_nonneg_z he hz.le h).trans
          (mul_le_mul_left (le_max_right _ _) _)

theorem derivation_weight_monotone_directional_valuation_and_cross_term_bounds {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) {a b : F} (h : S.w d a ≤ S.w d b) : S.base_valuation a ≤ S.base_valuation b :=
  not_lt.mp fun h' => not_le.mpr (valuation_lt_implies_dir_lt S d h') h

theorem mul_lt_mul_of_lt_of_le_2 {a b N : Γ} (ha : a ≤ N) (hb : b ≤ N) (hN : N ≠ 0)
    (h : a < N ∨ b < N) : a * b < N * N := by
  have hp : 0 < N := pos_iff_ne_zero.mpr hN
  rcases h with h | h
  · exact (mul_le_mul_right hb a).trans_lt (mul_lt_mul_of_pos_right h hp)
  · exact (mul_le_mul_left ha b).trans_lt (mul_lt_mul_of_pos_left h hp)

theorem pairwise_valuation_product_bound {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hsum : u 0 + u 1 + u 2 + u 3 = 0) (C : Γ → Γ) (M : Γ)
    (height_zero_one_bound : w (u 0) * w (u 1) * C (w (u 0 + u 1)) ≤ M)
    (h23 : w (u 2) * w (u 3) * C (w (u 0 + u 1)) ≤ M)
    (h_height_bound_7 : w (u 0) * w (u 2) * C (w (u 0 + u 2)) ≤ M)
    (h13 : w (u 1) * w (u 3) * C (w (u 0 + u 2)) ≤ M)
    (sum_ne_zero : w (u 0) * w (u 3) * C (w (u 0 + u 3)) ≤ M)
    (h12 : w (u 1) * w (u 2) * C (w (u 0 + u 3)) ≤ M) :
    ∀ k l, k ≠ l → w (u k) * w (u l) * C (w (u k + u l)) ≤ M := by
  have h_log_sum_two_three : w (u 2 + u 3) = w (u 0 + u 1) := by
    rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination hsum, Valuation.map_neg]
  have dot_product_expand : w (u 1 + u 3) = w (u 0 + u 2) := by
    rw [show u 1 + u 3 = -(u 0 + u 2) by linear_combination hsum, Valuation.map_neg]
  have h_off_diag_zero : w (u 1 + u 2) = w (u 0 + u 3) := by
    rw [show u 1 + u 2 = -(u 0 + u 3) by linear_combination hsum, Valuation.map_neg]
  intro k l exists_compatible_beta
  fin_cases k <;> fin_cases l
  all_goals (try simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk] at exists_compatible_beta ⊢)
  all_goals first
    | exact absurd rfl exists_compatible_beta
    | exact height_zero_one_bound
    | exact h_height_bound_7
    | exact sum_ne_zero
    | (rw [h_off_diag_zero]; exact h12)
    | (rw [dot_product_expand]; exact h13)
    | (rw [h_log_sum_two_three]; exact h23)
    | (rw [add_comm (u _) (u _), mul_comm (w (u _)) (w (u _))]; exact height_zero_one_bound)
    | (rw [add_comm (u _) (u _), mul_comm (w (u _)) (w (u _))]; exact h_height_bound_7)
    | (rw [add_comm (u _) (u _), mul_comm (w (u _)) (w (u _))]; exact sum_ne_zero)
    | (rw [add_comm (u _) (u _), mul_comm (w (u _)) (w (u _)), h_off_diag_zero]; exact h12)
    | (rw [add_comm (u _) (u _), mul_comm (w (u _)) (w (u _)), dot_product_expand]; exact h13)
    | (rw [add_comm (u _) (u _), mul_comm (w (u _)) (w (u _)), h_log_sum_two_three]; exact h23)

theorem derivation_valuation_bound_directional_valuation_and_cross_term_bounds {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D) (η : F) (hS : valid_index_config D S.base_valuation u η)
    (d : S.Dir) (hn : cross_pair_norm D (S.w d) u < pair_sup D (S.w d) u) (hN : ¬ witt_congruence_pair D (S.w d) u) :
    V (S.w d) u η ≤ key_bound D (S.w d) (S.δ d) u := by
  classical
  obtain ⟨hS1, hS2, det_diophantine⟩ := hS
  by_cases hη : η = 0
  · have h0 : V (S.w d) u η = 0 := by simp [V, hη]
    rw [h0]
    exact zero_le
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have kernel_nonzero_3 := hu.ne
  have h_height_bound_9 : ∀ i, S.base_valuation (u i) ≤ norm_sup S.base_valuation u := fun i =>
    Finset.le_sup (f := fun i => S.base_valuation (u i)) (Finset.mem_univ i)
  have hle : ∀ i, S.w d (u i) ≤ norm_sup (S.w d) u := fun i =>
    Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ i)
  obtain ⟨i0, -, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.base_valuation (u i))
  obtain ⟨ring_int_embedding, -, hj0⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.w d (u i))
  change norm_sup S.base_valuation u = S.base_valuation (u i0) at kernel_preservation_bounded_height_polynomials_and_eigenform_exi
  change norm_sup (S.w d) u = S.w d (u ring_int_embedding) at hj0
  have hex : S.w d (u 0) = norm_sup (S.w d) u ∨ S.w d (u 1) = norm_sup (S.w d) u ∨
      S.w d (u 2) = norm_sup (S.w d) u ∨ S.w d (u 3) = norm_sup (S.w d) u := by
    fin_cases ring_int_embedding
    · exact Or.inl hj0.symm
    · exact Or.inr (Or.inl hj0.symm)
    · exact Or.inr (Or.inr (Or.inl hj0.symm))
    · exact Or.inr (Or.inr (Or.inr hj0.symm))
  have hw0 : ∀ g : F, g ≠ 0 → S.w d g ≠ 0 := fun g hg => (Valuation.ne_zero_iff _).mpr hg
  have hai : ∀ i, S.w d (u i) ≠ 0 := fun i => hw0 _ (kernel_nonzero_3 i)
  have n_ne_zero : norm_sup (S.w d) u ≠ 0 := hj0 ▸ hai ring_int_embedding
  have norm_sup_nonzero : norm_sup S.base_valuation u ≠ 0 := kernel_preservation_bounded_height_polynomials_and_eigenform_exi ▸ (Valuation.ne_zero_iff _).mpr (kernel_nonzero_3 i0)
  have h_pos_n : 0 < norm_sup (S.w d) u ^ 2 := pow_pos (pos_iff_ne_zero.mpr n_ne_zero) 2
  have h_norm_sq_pos : 0 < norm_sup S.base_valuation u ^ 2 := pow_pos (pos_iff_ne_zero.mpr norm_sup_nonzero) 2
  have he : S.w d η ≠ 0 := hw0 _ hη
  have hX : ∀ k, k ≠ 0 → S.w d (u 0 + u k) ≠ 0 := fun k hk => hw0 _ (hu.off 0 k (Ne.symm hk))
  have t_symmetric : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
  have h_iterate_bound_product : u 1 + u 3 = -(u 0 + u 2) := by linear_combination hsum
  have t_symm_ij : u 1 + u 2 = -(u 0 + u 3) := by linear_combination hsum
  have h_log_sum_two_three : S.w d (u 2 + u 3) = S.w d (u 0 + u 1) := by rw [t_symmetric, Valuation.map_neg]
  have dot_product_expand : S.w d (u 1 + u 3) = S.w d (u 0 + u 2) := by rw [h_iterate_bound_product, Valuation.map_neg]
  have h_off_diag_zero : S.w d (u 1 + u 2) = S.w d (u 0 + u 3) := by rw [t_symm_ij, Valuation.map_neg]
  have field_element_is_zero_or_one : S.base_valuation (u 0 + u 1) = norm_sup S.base_valuation u := hS1 1 (by decide)
  have h_weight_lt_p : S.base_valuation (u 0 + u 2) = norm_sup S.base_valuation u := hS1 2 (by decide)
  have w_lt_p : S.base_valuation (u 0 + u 3) = norm_sup S.base_valuation u := hS1 3 (by decide)
  have h_linear_comb_lt : S.base_valuation (u 2 + u 3) = norm_sup S.base_valuation u := by rw [t_symmetric, Valuation.map_neg, field_element_is_zero_or_one]
  have h_lt_p : S.base_valuation (u 1 + u 3) = norm_sup S.base_valuation u := by rw [h_iterate_bound_product, Valuation.map_neg, h_weight_lt_p]
  have symmetry_instance_2 : S.base_valuation (u 1 + u 2) = norm_sup S.base_valuation u := by rw [t_symm_ij, Valuation.map_neg, w_lt_p]
  have delta_bound : ∀ (g : F) k, S.base_valuation g = norm_sup S.base_valuation u → S.w d g ≤ S.w d (u k) →
      S.base_valuation (u k) = norm_sup S.base_valuation u := fun g k hg h =>
    le_antisymm (h_height_bound_9 k) (hg ▸ derivation_weight_monotone_directional_valuation_and_cross_term_bounds S d h)
  have h_kronecker_delta_8 : ∀ k, S.w d (u k) = norm_sup (S.w d) u → S.base_valuation (u k) = norm_sup S.base_valuation u := fun k h =>
    delta_bound (u i0) k kernel_preservation_bounded_height_polynomials_and_eigenform_exi.symm (h ▸ hle i0)
  have valuation_bound_estimate_discriminant_solution_decomposition : ∀ (g : F) k, S.base_valuation (g + u k) = norm_sup S.base_valuation u → S.base_valuation g < norm_sup S.base_valuation u →
      S.base_valuation (u k) = norm_sup S.base_valuation u := by
    intro g k hs hg
    have := S.base_valuation.map_add g (u k)
    rw [hs] at this
    exact le_antisymm (h_height_bound_9 k) (max_le_transitivity this hg)
  have hpp : ∀ k l, k ≠ l → S.base_valuation (u k) = norm_sup S.base_valuation u → S.base_valuation (u l) = norm_sup S.base_valuation u →
      pp D (S.w d) u k l = S.w d (u k) * S.w d (u l) *
        ((S.w d η * S.w d (u k + u l)) ^ 7 / norm_sup (S.w d) u ^ 2) := by
    intro k l exists_compatible_beta hk hl
    have h := valuation_lt_implies_dir_lt S d (hS2 k l exists_compatible_beta hk hl)
    have hom : S.w d (derivative_ratio_valuation_dichotomy_main D (u k / u l)) = S.w d η * S.w d (u k + u l) := by
      rw [Valuation.map_eq_of_sub_lt _ h, map_mul]
    simp only [pp, map_mul, map_pow, hom, mul_div_assoc]
  have h_pp_degree_bound : ∀ k l, pp D (S.w d) u k l ≤ pair_sup D (S.w d) u := fun k l =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2) (Finset.mem_univ (k, l))
  obtain ⟨⟨product_le_c_m_sq_both_le_m, l1⟩, -, hep⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2)
  change pair_sup D (S.w d) u = pp D (S.w d) u product_le_c_m_sq_both_le_m l1 at hep
  have h_neq_ceiling : product_le_c_m_sq_both_le_m ≠ l1 := by
    rintro rfl
    have h0 : pp D (S.w d) u product_le_c_m_sq_both_le_m product_le_c_m_sq_both_le_m = 0 := by
      simp [pp, derivative_ratio_valuation_dichotomy_main, div_self (kernel_nonzero_3 product_le_c_m_sq_both_le_m)]
    rw [hep, h0] at hn
    exact absurd hn (not_lt.mpr zero_le)
  have h_kronecker_norm_2 : S.base_valuation (u product_le_c_m_sq_both_le_m) = norm_sup S.base_valuation u ∧ S.base_valuation (u l1) = norm_sup S.base_valuation u := by
    by_contra hc
    have hlt : S.base_valuation (u product_le_c_m_sq_both_le_m) < norm_sup S.base_valuation u ∨ S.base_valuation (u l1) < norm_sup S.base_valuation u := by
      rcases not_and_or.mp hc with h | h
      · exact Or.inl (lt_of_le_of_ne (h_height_bound_9 product_le_c_m_sq_both_le_m) h)
      · exact Or.inr (lt_of_le_of_ne (h_height_bound_9 l1) h)
    have h3 := det_diophantine product_le_c_m_sq_both_le_m l1 h_neq_ceiling hlt
    obtain ⟨⟨product_le_c_m_sq_one_le_cm, height_2_decomposition⟩, -, h_pow_pos_2⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun c : Fin 4 × Fin 4 => pp D S.base_valuation u c.1 c.2)
    change pair_sup D S.base_valuation u = pp D S.base_valuation u product_le_c_m_sq_one_le_cm height_2_decomposition at h_pow_pos_2
    rw [h_pow_pos_2] at h3
    simp only [pp] at h3
    have h4 := valuation_lt_implies_dir_lt S d ((div_lt_div_iff_of_pos_right h_norm_sq_pos).mp h3)
    have h5 : pp D (S.w d) u product_le_c_m_sq_both_le_m l1 < pp D (S.w d) u product_le_c_m_sq_one_le_cm height_2_decomposition := by
      simp only [pp]
      exact (div_lt_div_iff_of_pos_right h_pos_n).mpr h4
    exact absurd (hep ▸ h_pp_degree_bound product_le_c_m_sq_one_le_cm height_2_decomposition) (not_le.mpr h5)
  have hNN : max (S.w d (u 0) * S.w d (u 1)) (S.w d (u 2) * S.w d (u 3)) *
      ((S.w d η * S.w d (u 0 + u 1)) ^ 7 / norm_sup (S.w d) u ^ 2) ≤ cross_pair_norm D (S.w d) u := by
    unfold cross_pair_norm
    by_cases hA : S.base_valuation (u 0) = norm_sup S.base_valuation u ∧ S.base_valuation (u 1) = norm_sup S.base_valuation u
    · by_cases hB : S.base_valuation (u 2) = norm_sup S.base_valuation u ∧ S.base_valuation (u 3) = norm_sup S.base_valuation u
      · rw [hpp 0 1 (by decide) hA.1 hA.2, hpp 2 3 (by decide) hB.1 hB.2, h_log_sum_two_three]
        rcases le_total (S.w d (u 0) * S.w d (u 1)) (S.w d (u 2) * S.w d (u 3)) with h | h
        · rw [max_eq_right h]
          exact le_max_right _ _
        · rw [max_eq_left h]
          exact le_max_left _ _
      · have hlt : S.base_valuation (u 2 * u 3) < S.base_valuation (u 0 * u 1) := by
          rw [map_mul, map_mul, hA.1, hA.2]
          refine mul_lt_mul_of_lt_of_le_2 (h_height_bound_9 2) (h_height_bound_9 3) norm_sup_nonzero ?_
          rcases not_and_or.mp hB with h | h
          · exact Or.inl (lt_of_le_of_ne (h_height_bound_9 2) h)
          · exact Or.inr (lt_of_le_of_ne (h_height_bound_9 3) h)
        have h := valuation_lt_implies_dir_lt S d hlt
        rw [map_mul, map_mul] at h
        rw [max_eq_left h.le, hpp 0 1 (by decide) hA.1 hA.2]
        exact le_max_left _ _
    · have hB : S.base_valuation (u 2) = norm_sup S.base_valuation u ∧ S.base_valuation (u 3) = norm_sup S.base_valuation u := by
        rcases not_and_or.mp hA with h | h
        · have h' := lt_of_le_of_ne (h_height_bound_9 0) h
          exact ⟨valuation_bound_estimate_discriminant_solution_decomposition _ 2 h_weight_lt_p h', valuation_bound_estimate_discriminant_solution_decomposition _ 3 w_lt_p h'⟩
        · have h' := lt_of_le_of_ne (h_height_bound_9 1) h
          exact ⟨valuation_bound_estimate_discriminant_solution_decomposition _ 2 symmetry_instance_2 h', valuation_bound_estimate_discriminant_solution_decomposition _ 3 h_lt_p h'⟩
      have hlt : S.base_valuation (u 0 * u 1) < S.base_valuation (u 2 * u 3) := by
        rw [map_mul, map_mul, hB.1, hB.2]
        refine mul_lt_mul_of_lt_of_le_2 (h_height_bound_9 0) (h_height_bound_9 1) norm_sup_nonzero ?_
        rcases not_and_or.mp hA with h | h
        · exact Or.inl (lt_of_le_of_ne (h_height_bound_9 0) h)
        · exact Or.inr (lt_of_le_of_ne (h_height_bound_9 1) h)
      have h := valuation_lt_implies_dir_lt S d hlt
      rw [map_mul, map_mul] at h
      rw [max_eq_right h.le, hpp 2 3 (by decide) hB.1 hB.2, h_log_sum_two_three]
      exact le_max_right _ _
  have hcontra : ∀ M, (∀ k l, k ≠ l → S.w d (u k) * S.w d (u l) *
      ((S.w d η * S.w d (u k + u l)) ^ 7 / norm_sup (S.w d) u ^ 2) ≤ M) →
      M ≤ cross_pair_norm D (S.w d) u → False := by
    intro M hM h_power_ineq_3
    have := hM product_le_c_m_sq_both_le_m l1 h_neq_ceiling
    rw [← hpp product_le_c_m_sq_both_le_m l1 h_neq_ceiling h_kronecker_norm_2.1 h_kronecker_norm_2.2, ← hep] at this
    exact absurd (this.trans h_power_ineq_3) (not_le.mpr hn)
  have tr : ∀ k l, S.w d (u k) ≤ max (S.w d (u k + u l)) (S.w d (u l)) := fun k l =>
    valuation_le_max_add _ _ _
  have h_bound_35 := tr 0 1
  have t10 : S.w d (u 1) ≤ max (S.w d (u 0 + u 1)) (S.w d (u 0)) := by
    have := tr 1 0; rwa [add_comm (u 1) (u 0)] at this
  have trivial_bound := tr 0 2
  have t_ge_twenty : S.w d (u 2) ≤ max (S.w d (u 0 + u 2)) (S.w d (u 0)) := by
    have := tr 2 0; rwa [add_comm (u 2) (u 0)] at this
  have h_tr := tr 0 3
  have h_weight_bound_23 : S.w d (u 3) ≤ max (S.w d (u 0 + u 3)) (S.w d (u 0)) := by
    have := tr 3 0; rwa [add_comm (u 3) (u 0)] at this
  have weight_triangle_bound : S.w d (u 2) ≤ max (S.w d (u 0 + u 1)) (S.w d (u 3)) := by
    have := tr 2 3; rwa [h_log_sum_two_three] at this
  have h_w_u3_bound : S.w d (u 3) ≤ max (S.w d (u 0 + u 1)) (S.w d (u 2)) := by
    have := tr 3 2; rwa [add_comm (u 3) (u 2), h_log_sum_two_three] at this
  have h_val_int_parts_eq : S.w d (u 1) ≤ max (S.w d (u 0 + u 2)) (S.w d (u 3)) := by
    have := tr 1 3; rwa [dot_product_expand] at this
  have weight_subadditive : S.w d (u 3) ≤ max (S.w d (u 0 + u 2)) (S.w d (u 1)) := by
    have := tr 3 1; rwa [add_comm (u 3) (u 1), dot_product_expand] at this
  have weight_bound : S.w d (u 1) ≤ max (S.w d (u 0 + u 3)) (S.w d (u 2)) := by
    have := tr 1 2; rwa [h_off_diag_zero] at this
  have h_w_triangle : S.w d (u 2) ≤ max (S.w d (u 0 + u 3)) (S.w d (u 1)) := by
    have := tr 2 1; rwa [add_comm (u 2) (u 1), h_off_diag_zero] at this
  have h_gcd_dvd : S.w d (u 0 + u 1) ≤ max (S.w d (u 2)) (S.w d (u 3)) := by
    rw [← h_log_sum_two_three]; exact (S.w d).map_add _ _
  have weight_max_bound : S.w d (u 0 + u 2) ≤ max (S.w d (u 1)) (S.w d (u 3)) := by
    rw [← dot_product_expand]; exact (S.w d).map_add _ _
  have h_weight_bound_29 : S.w d (u 0 + u 3) ≤ max (S.w d (u 1)) (S.w d (u 2)) := by
    rw [← h_off_diag_zero]; exact (S.w d).map_add _ _
  have constant_six_twentyfifths : S.w d (u 0 + u 1) ≤ max (S.w d (u 0)) (S.w d (u 1)) := (S.w d).map_add _ _
  have h_linear_comb_bound_3 : S.w d (u 0 + u 2) ≤ max (S.w d (u 0)) (S.w d (u 2)) := (S.w d).map_add _ _
  have h_val_bound_22 : S.w d (u 0 + u 3) ≤ max (S.w d (u 0)) (S.w d (u 3)) := (S.w d).map_add _ _
  have h_max_bound_4 : ∀ k, S.w d (u 0 + u k) ≤ norm_sup (S.w d) u := fun k =>
    ((S.w d).map_add _ _).trans (max_le (hle 0) (hle k))
  have h2 : S.base_valuation 2 < 1 := by simpa using S.small
  have ht : ∀ k, k ≠ 0 → S.w d (2 * u 0) < S.w d (u 0 + u k) := by
    intro k hk
    apply valuation_lt_implies_dir_lt S d
    rw [map_mul, hS1 k hk]
    exact (mul_lt_of_lt_one_left (pos_iff_ne_zero.mpr
      ((Valuation.ne_zero_iff _).mpr (kernel_nonzero_3 0))) h2).trans_le (h_height_bound_9 0)
  have m1 : S.w d (u 0 + u 1) ≤
      max (S.w d (2 * u 0)) (max (S.w d (u 0 + u 2)) (S.w d (u 0 + u 3))) := by
    rw [show u 0 + u 1 = 2 * u 0 - (u 0 + u 2) - (u 0 + u 3) by linear_combination hsum]
    exact valuation_sub_triple_bound _ _ _ _
  have max_val_second_pair : S.w d (u 0 + u 2) ≤
      max (S.w d (2 * u 0)) (max (S.w d (u 0 + u 1)) (S.w d (u 0 + u 3))) := by
    rw [show u 0 + u 2 = 2 * u 0 - (u 0 + u 1) - (u 0 + u 3) by linear_combination hsum]
    exact valuation_sub_triple_bound _ _ _ _
  have implication_chain_2 : S.w d (u 0 + u 3) ≤
      max (S.w d (2 * u 0)) (max (S.w d (u 0 + u 1)) (S.w d (u 0 + u 2))) := by
    rw [show u 0 + u 3 = 2 * u 0 - (u 0 + u 1) - (u 0 + u 2) by linear_combination hsum]
    exact valuation_sub_triple_bound _ _ _ _
  have h_last_intro_2 : S.w d (u 1) ≤ S.w d (u 0 + u 1) ∨ S.w d (u 3) ≤ S.w d (u 0 + u 1) := by
    by_contra h
    simp only [not_or, not_le] at h
    exact hN ⟨hn, h.1, h.2⟩
  have hA1 := not_all_strict_below (hle 0) hex h_bound_35 t10 t_ge_twenty h_tr h_weight_bound_23 h_last_intro_2
  have h_norm_sup_bound : S.w d (u 0 + u 2) < norm_sup (S.w d) u → S.w d (u 0 + u 1) = norm_sup (S.w d) u →
      S.w d (u 0 + u 3) = norm_sup (S.w d) u → False := by
    intro hz h1 h3
    have hex' : S.w d (u 0) = norm_sup (S.w d) u ∨ S.w d (u 1) = norm_sup (S.w d) u ∨
        S.w d (u 3) = norm_sup (S.w d) u ∨ S.w d (u 2) = norm_sup (S.w d) u := by
      rcases hex with h | h | h | h <;> simp [h]
    have logHeight_ratio_bound_height_bounds_and_valuations_3 := valuation_quadruple_bound (e := S.w d η) n_ne_zero he (hX 2 (by decide)) (hle 0) (hle 1)
      (hle 3) (hle 2) hex' hz trivial_bound t_ge_twenty h_val_int_parts_eq weight_subadditive weight_max_bound h_linear_comb_bound_3
    rw [mul_comm (S.w d (u 3)) (S.w d (u 2))] at logHeight_ratio_bound_height_bounds_and_valuations_3
    refine hcontra _ (pairwise_valuation_product_bound (S.w d) u hsum
      (fun v => (S.w d η * v) ^ 7 / norm_sup (S.w d) u ^ 2) _ ?_ ?_ logHeight_ratio_bound_height_bounds_and_valuations_3.2.2.1 logHeight_ratio_bound_height_bounds_and_valuations_3.2.2.2 ?_ ?_) ?_
    · simp only [h1]; exact mul_le_mul_left (le_max_left _ _) _
    · simp only [h1]; exact mul_le_mul_left (le_max_right _ _) _
    · simp only [h3]; exact logHeight_ratio_bound_height_bounds_and_valuations_3.1
    · simp only [h3]; exact logHeight_ratio_bound_height_bounds_and_valuations_3.2.1
    · rw [h1] at hNN; exact hNN
  have h_sup_bound_3 : S.w d (u 0 + u 3) < norm_sup (S.w d) u → S.w d (u 0 + u 1) = norm_sup (S.w d) u →
      S.w d (u 0 + u 2) = norm_sup (S.w d) u → False := by
    intro hz h1 h2'
    have logHeight_ratio_bound_height_bounds_and_valuations_3 := valuation_quadruple_bound (e := S.w d η) n_ne_zero he (hX 3 (by decide)) (hle 0) (hle 1)
      (hle 2) (hle 3) hex hz h_tr h_weight_bound_23 weight_bound h_w_triangle h_weight_bound_29 h_val_bound_22
    refine hcontra _ (pairwise_valuation_product_bound (S.w d) u hsum
      (fun v => (S.w d η * v) ^ 7 / norm_sup (S.w d) u ^ 2) _ ?_ ?_ ?_ ?_ logHeight_ratio_bound_height_bounds_and_valuations_3.2.2.1 logHeight_ratio_bound_height_bounds_and_valuations_3.2.2.2) ?_
    · simp only [h1]; exact mul_le_mul_left (le_max_left _ _) _
    · simp only [h1]; exact mul_le_mul_left (le_max_right _ _) _
    · simp only [h2']; exact logHeight_ratio_bound_height_bounds_and_valuations_3.1
    · simp only [h2']; exact logHeight_ratio_bound_height_bounds_and_valuations_3.2.1
    · rw [h1] at hNN; exact hNN
  have hX2 : S.w d (u 0 + u 2) = norm_sup (S.w d) u := by
    by_contra left_factor_ne_zero
    have h_pair_right := lt_of_le_of_ne (h_max_bound_4 2) left_factor_ne_zero
    have hX1 : S.w d (u 0 + u 1) = norm_sup (S.w d) u := by
      by_contra a_one_ne_zero
      have h_hp_left := lt_of_le_of_ne (h_max_bound_4 1) a_one_ne_zero
      have h_lt_norm_sup : S.w d (u 0 + u 3) < norm_sup (S.w d) u := by
        refine lt_of_le_of_ne (h_max_bound_4 3) fun h3 => ?_
        have := implication_chain_2.trans_lt (max_lt ((ht 1 (by decide)).trans h_hp_left) (max_lt h_hp_left h_pair_right))
        exact absurd h3 this.ne
      exact hA1 ⟨h_hp_left, h_pair_right, h_lt_norm_sup⟩
    have h_x_cubed_le : S.w d (u 0 + u 3) = norm_sup (S.w d) u := by
      by_contra h_neq_2
      have h_lt_norm_sup := lt_of_le_of_ne (h_max_bound_4 3) h_neq_2
      have := m1.trans_lt (max_lt ((ht 2 (by decide)).trans h_pair_right) (max_lt h_pair_right h_lt_norm_sup))
      exact absurd hX1 this.ne
    exact h_norm_sup_bound h_pair_right hX1 h_x_cubed_le
  have h_x_cubed_le : S.w d (u 0 + u 3) = norm_sup (S.w d) u := by
    by_contra h_neq_2
    have h_lt_norm_sup := lt_of_le_of_ne (h_max_bound_4 3) h_neq_2
    have hX1 : S.w d (u 0 + u 1) = norm_sup (S.w d) u := by
      by_contra a_one_ne_zero
      have h_hp_left := lt_of_le_of_ne (h_max_bound_4 1) a_one_ne_zero
      have := max_val_second_pair.trans_lt (max_lt ((ht 1 (by decide)).trans h_hp_left) (max_lt h_hp_left h_lt_norm_sup))
      exact absurd hX2 this.ne
    exact h_sup_bound_3 h_lt_norm_sup hX1 hX2
  have implication_chain : min (max (S.w d (u 0)) (S.w d (u 1))) (max (S.w d (u 2)) (S.w d (u 3))) ≤
      S.w d (u 0 + u 1) := by
    rcases h_last_intro_2 with h | h
    · exact min_le_of_left_le (max_le (h_bound_35.trans (max_le le_rfl h)) h)
    · exact min_le_of_right_le (max_le (weight_triangle_bound.trans (max_le le_rfl h)) h)
  have kronecker_delta_unique : ∀ k l, k ≠ l → S.base_valuation (u k) = norm_sup S.base_valuation u → S.base_valuation (u l) = norm_sup S.base_valuation u →
      S.w d (u k + u l) = norm_sup (S.w d) u → S.w d (u k) = norm_sup (S.w d) u →
      S.w d (u 0 + u 1) ≤ S.w d (u l) →
      S.w d η ^ 7 * norm_sup (S.w d) u ^ 6 * S.w d (u 0 + u 1) ≤ pair_sup D (S.w d) u := by
    intro k l exists_compatible_beta hk hl hs transition_bound h_aeval_zero_2
    calc S.w d η ^ 7 * norm_sup (S.w d) u ^ 6 * S.w d (u 0 + u 1)
        ≤ S.w d η ^ 7 * norm_sup (S.w d) u ^ 6 * S.w d (u l) := mul_le_mul_right h_aeval_zero_2 _
      _ = S.w d (u k) * S.w d (u l) *
          ((S.w d η * S.w d (u k + u l)) ^ 7 / norm_sup (S.w d) u ^ 2) := by
        rw [hs, transition_bound, ← mul_div_assoc]
        exact (valuation_algebraic_simplify n_ne_zero (hai l) he).symm
      _ = pp D (S.w d) u k l := (hpp k l exists_compatible_beta hk hl).symm
      _ ≤ pair_sup D (S.w d) u := h_pp_degree_bound k l
  have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant : S.w d (u 1 + u 0) = S.w d (u 0 + u 1) := by rw [add_comm (u 1) (u 0)]
  have frame_e2_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant : S.w d (u 2 + u 0) = S.w d (u 0 + u 2) := by rw [add_comm (u 2) (u 0)]
  have h_pow_succ : S.w d (u 3 + u 0) = S.w d (u 0 + u 3) := by rw [add_comm (u 3) (u 0)]
  have frame_e2_minus_e1_nonzero_frame_lambda_nonzero_and_j_invariant : S.w d (u 2 + u 1) = S.w d (u 0 + u 3) := by rw [add_comm (u 2) (u 1), h_off_diag_zero]
  have h_delta_pow_succ : S.w d (u 3 + u 1) = S.w d (u 0 + u 2) := by rw [add_comm (u 3) (u 1), dot_product_expand]
  have valuation_bound_8 : S.w d η ^ 7 * norm_sup (S.w d) u ^ 6 * S.w d (u 0 + u 1) ≤ pair_sup D (S.w d) u := by
    rcases hex with h | h | h | h
    · rcases le_max_iff.mp h_gcd_dvd with h' | h'
      · exact kronecker_delta_unique 0 2 (by decide) (h_kronecker_delta_8 0 h) (delta_bound _ 2 field_element_is_zero_or_one h') hX2 h h'
      · exact kronecker_delta_unique 0 3 (by decide) (h_kronecker_delta_8 0 h) (delta_bound _ 3 field_element_is_zero_or_one h') h_x_cubed_le h h'
    · rcases le_max_iff.mp h_gcd_dvd with h' | h'
      · exact kronecker_delta_unique 1 2 (by decide) (h_kronecker_delta_8 1 h) (delta_bound _ 2 field_element_is_zero_or_one h') (h_off_diag_zero.trans h_x_cubed_le) h h'
      · exact kronecker_delta_unique 1 3 (by decide) (h_kronecker_delta_8 1 h) (delta_bound _ 3 field_element_is_zero_or_one h') (dot_product_expand.trans hX2) h h'
    · rcases le_max_iff.mp constant_six_twentyfifths with h' | h'
      · exact kronecker_delta_unique 2 0 (by decide) (h_kronecker_delta_8 2 h) (delta_bound _ 0 field_element_is_zero_or_one h') (frame_e2_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant.trans hX2) h h'
      · exact kronecker_delta_unique 2 1 (by decide) (h_kronecker_delta_8 2 h) (delta_bound _ 1 field_element_is_zero_or_one h') (frame_e2_minus_e1_nonzero_frame_lambda_nonzero_and_j_invariant.trans h_x_cubed_le) h h'
    · rcases le_max_iff.mp constant_six_twentyfifths with h' | h'
      · exact kronecker_delta_unique 3 0 (by decide) (h_kronecker_delta_8 3 h) (delta_bound _ 0 field_element_is_zero_or_one h') (h_pow_succ.trans h_x_cubed_le) h h'
      · exact kronecker_delta_unique 3 1 (by decide) (h_kronecker_delta_8 3 h) (delta_bound _ 1 field_element_is_zero_or_one h') (h_delta_pow_succ.trans hX2) h h'
  have x1_ne_zero := hX 1 (by decide)
  have h_coeff_pos : 0 < min_pair_ratio (S.w d) u := by
    unfold min_pair_ratio
    refine div_pos (lt_min ?_ ?_) (pos_iff_ne_zero.mpr n_ne_zero)
    · exact (pos_iff_ne_zero.mpr (hai 0)).trans_le (le_max_left _ _)
    · exact (pos_iff_ne_zero.mpr (hai 2)).trans_le (le_max_left _ _)
  have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio (S.w d) u ≤ S.w d (u 0 + u 1) / norm_sup (S.w d) u := by
    unfold min_pair_ratio
    exact div_le_div₀ zero_le implication_chain (pos_iff_ne_zero.mpr n_ne_zero) le_rfl
  have hV : V (S.w d) u η =
      (S.w d η ^ 14 * S.w d (u 0 + u 1) ^ 4 * norm_sup (S.w d) u ^ 10) ^ 7 := by
    unfold V
    rw [hX2, h_x_cubed_le, max_self, max_eq_right (h_max_bound_4 1)]
    exact valuation_power_identity_directional_valuation_and_cross_term_bounds n_ne_zero x1_ne_zero he
  have morphism_evaluation_at_points : S.w d η ^ 14 * S.w d (u 0 + u 1) ^ 4 * norm_sup (S.w d) u ^ 10 ≤
      (S.w d (u 0 + u 1) / norm_sup (S.w d) u) ^ 7 * pair_sup D (S.w d) u ^ 2 / min_pair_ratio (S.w d) u ^ 5 := by
    rw [← valuation_ratio_simplify n_ne_zero x1_ne_zero he]
    exact div_le_div₀ zero_le (mul_le_mul_right (pow_le_pow_left' valuation_bound_8 2) _)
      (pow_pos h_coeff_pos 5) (pow_le_pow_left' eval2_homogeneous_scaling_compatible_embedding_lifting 5)
  unfold key_bound
  refine le_max_of_le_left (le_max_of_le_right ?_)
  rw [hV]
  exact pow_le_pow_left' morphism_evaluation_at_points 7

theorem mul_lt_mul_right_directional_valuation_and_cross_term_bounds {a b c : Γ} (hc : c ≠ 0) (h : a < b) : a * c < b * c :=
  lt_of_not_ge fun h' => h.not_ge (by simpa [mul_inv_cancel_right₀ hc] using mul_le_mul_left h' c⁻¹)

theorem mul_lt_mul_mixed {a b c d : Γ} (h1 : a < b) (h2 : c ≤ d) (hd : d ≠ 0) : a * c < b * d :=
  (mul_le_mul_right h2 a).trans_lt (mul_lt_mul_right_directional_valuation_and_cross_term_bounds hd h1)

theorem lt_of_mul_lt_mul_right_2 {a b c : Γ} (h : a * c < b * c) : a < b :=
  lt_of_not_ge fun h' => h.not_ge (mul_le_mul_left h' c)

theorem eq_of_mul_eq_mul_right_2 {a b c : Γ} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  simpa [mul_inv_cancel_right₀ hc] using congrArg (· * c⁻¹) h

theorem derivation_valuation_monotone {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) {a b : F} (h : S.w d a ≤ S.w d b) : S.base_valuation a ≤ S.base_valuation b := by
  by_cases ha : a = 0
  · simp [ha]
  have hb : b ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact ha ((Valuation.zero_iff _).mp (le_antisymm h zero_le))
  have hlg : log_cubed_bound (S.w d a) ≤ log_cubed_bound (S.w d b) := by
    rcases (gamma_order_anti_lex (by simpa using ha) (by simpa using hb)).mp h with h1 | ⟨h1, _⟩
    · exact h1.le
    · exact h1.le
  rw [S.size, S.size] at hlg
  rw [gamma_order_anti_lex (by simpa using ha) (by simpa using hb), S.valuation_int_zero, S.valuation_int_zero]
  rcases hlg.lt_or_eq with h1 | h1
  · exact Or.inl h1
  · exact Or.inr ⟨h1, le_rfl⟩

theorem valuation_equality_from_sum_condition {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (base_valuation W : Valuation F Γ)
    (hdn : ∀ a b, W a ≤ W b → base_valuation a ≤ base_valuation b) (η : F) (hS : valid_index_config D base_valuation u η)
    (h1 : W (u 0 + u 1) < W (u 1)) (h3 : W (u 0 + u 1) < W (u 3)) :
    (∀ k, base_valuation (u k) = norm_sup base_valuation u) ∧ W (u 0) = W (u 1) ∧ W (u 2) = W (u 3) := by
  have hle : ∀ k, base_valuation (u k) ≤ norm_sup base_valuation u := fun k =>
    Finset.le_sup (f := fun i => base_valuation (u i)) (Finset.mem_univ k)
  have hs1 : base_valuation (u 0 + u 1) = norm_sup base_valuation u := hS.1 1 (by decide)
  have e0 : W (u 0) = W (u 1) := by
    have : u 0 = (u 0 + u 1) - u 1 := by ring
    rw [this, Valuation.map_sub_eq_of_lt_right _ h1]
  have e2 : W (u 2) = W (u 3) := by
    have hsum := hu.eq
    simp only [Fin.sum_univ_four] at hsum
    have : u 2 = -((u 0 + u 1) + u 3) := by linear_combination hsum
    rw [this, Valuation.map_neg, Valuation.map_add_eq_of_lt_right _ h3]
  have f1 : base_valuation (u 1) = norm_sup base_valuation u := le_antisymm (hle 1) (by rw [← hs1]; exact hdn _ _ h1.le)
  have parametric_hypotheses_imply_cardinality_bound : base_valuation (u 3) = norm_sup base_valuation u := le_antisymm (hle 3) (by rw [← hs1]; exact hdn _ _ h3.le)
  have pair_zero_eq_encode_decode_state : base_valuation (u 0) = norm_sup base_valuation u := by
    rw [← f1]; exact le_antisymm (hdn _ _ e0.le) (hdn _ _ e0.ge)
  have f2 : base_valuation (u 2) = norm_sup base_valuation u := by
    rw [← parametric_hypotheses_imply_cardinality_bound]; exact le_antisymm (hdn _ _ e2.le) (hdn _ _ e2.ge)
  refine ⟨fun k => ?_, e0, e2⟩
  match k with
  | 0 => exact pair_zero_eq_encode_decode_state
  | 1 => exact f1
  | 2 => exact f2
  | 3 => exact parametric_hypotheses_imply_cardinality_bound

theorem valuation_sub_lt_directional_valuation_and_cross_term_bounds {F : Type} [Field F] (v : Valuation F Γ) {x y : F} {L : Γ}
    (hx : v x < L) (hy : v y < L) : v (x - y) < L := by
  rw [sub_eq_add_neg]
  exact Valuation.map_add_lt _ hx (by rwa [Valuation.map_neg])

theorem div_le_one_2 {a c : Γ} (hc : c ≠ 0) (h : a ≤ c) : a / c ≤ 1 := by
  rw [div_eq_mul_inv]
  calc a * c⁻¹ ≤ c * c⁻¹ := mul_le_mul_left h _
    _ = 1 := mul_inv_cancel₀ hc

theorem le_of_mul_le_mul_right_directional_valuation_and_cross_term_bounds {a b c : Γ} (hc : c ≠ 0) (h : a * c ≤ b * c) : a ≤ b :=
  le_of_not_gt fun h' => h.not_gt (mul_lt_mul_right_directional_valuation_and_cross_term_bounds hc h')

theorem sq_lt_sq_2 {a b : Γ} (h : a < b) : a ^ 2 < b ^ 2 := by
  rw [sq, sq]
  exact mul_lt_mul_mixed h h.le (zero_le.trans_lt h).ne'

theorem exists_valuation_max_bounded {F : Type} [Field F] (base_valuation W : Valuation F Γ) (a b : F) {L : Γ}
    (ha : base_valuation a ≤ L) (hb : base_valuation b ≤ L) : ∃ z, W z = max (W a) (W b) ∧ base_valuation z ≤ L := by
  rcases le_total (W a) (W b) with h | h
  · exact ⟨b, (max_eq_right h).symm, hb⟩
  · exact ⟨a, (max_eq_left h).symm, ha⟩

theorem derivation_neg_eq_directional_valuation_and_cross_term_bounds {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : derivative_ratio_valuation_dichotomy_main D (-x) = derivative_ratio_valuation_dichotomy_main D x := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [map_neg, neg_div_neg_eq]

theorem valuation_lt_of_scaled_bound {F : Type} [Field F] (base_valuation : Valuation F Γ) (h2 : base_valuation 2 < 1) {a : F}
    {L : Γ} (hL : L ≠ 0) (ha : base_valuation a ≤ base_valuation 2 * L) : base_valuation a < L :=
  ha.trans_lt (by simpa using mul_lt_mul_right_directional_valuation_and_cross_term_bounds hL h2)

theorem valuation_inequality_from_scaled_products {F : Type} [Field F] (W : Valuation F Γ) {X Y c P Q z : F}
    (hX : X * z = c * P) (hY : Y * z = c * Q) (hc : c ≠ 0) (h : W P < W Q) : W X < W Y := by
  refine lt_of_mul_lt_mul_right_2 (c := W z) ?_
  rw [← map_mul, ← map_mul, hX, hY, map_mul, map_mul, mul_comm (W c), mul_comm (W c)]
  exact mul_lt_mul_right_directional_valuation_and_cross_term_bounds (by simpa using hc) h

theorem valuation_sum_inequality_four_elements {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (W : Valuation F Γ) (η : F)
    (kernel_nonzero_3 : ∀ k, u k ≠ 0) (hsum : u 0 + u 1 + u 2 + u 3 = 0)
    (hom : ∀ k l, k ≠ l → W (derivative_ratio_valuation_dichotomy_main D (u k / u l)) = W η * W (u k + u l))
    (boolean_component_weight : ∀ k, W (u k) = W (u 1)) (h2u : W (2 * u 0) < W (u 0 + u 1))
    (hn : cross_pair_norm D W u < pair_sup D W u) : W (u 0 + u 1) < W (u 1 + u 3) := by
  by_contra hc
  rw [not_lt] at hc
  have h_unit_valuation : W (u 0 + u 3) ≤ W (u 0 + u 1) := by
    have e : u 0 + u 3 = 2 * u 0 - (u 0 + u 1) + (u 1 + u 3) := by ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans
      (max_le ((Valuation.map_sub _ _ _).trans (max_le h2u.le le_rfl)) hc)
  have h_lift_preserves_pair : ∀ i j : Fin 4, i ≠ j → W (u i + u j) ≤ W (u 0 + u 1) := by
    intro i j hij
    match i, j with
    | 0, 0 => exact absurd rfl hij
    | 1, 1 => exact absurd rfl hij
    | 2, 2 => exact absurd rfl hij
    | 3, 3 => exact absurd rfl hij
    | 0, 1 => exact le_rfl
    | 1, 0 => rw [add_comm]
    | 2, 3 =>
      rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination hsum, Valuation.map_neg]
    | 3, 2 =>
      rw [show u 3 + u 2 = -(u 0 + u 1) by linear_combination hsum, Valuation.map_neg]
    | 0, 2 =>
      rw [show u 0 + u 2 = -(u 1 + u 3) by linear_combination hsum, Valuation.map_neg]
      exact hc
    | 2, 0 =>
      rw [show u 2 + u 0 = -(u 1 + u 3) by linear_combination hsum, Valuation.map_neg]
      exact hc
    | 1, 3 => exact hc
    | 3, 1 => rw [add_comm]; exact hc
    | 0, 3 => exact h_unit_valuation
    | 3, 0 => rw [add_comm]; exact h_unit_valuation
    | 1, 2 =>
      rw [show u 1 + u 2 = -(u 0 + u 3) by linear_combination hsum, Valuation.map_neg]
      exact h_unit_valuation
    | 2, 1 =>
      rw [show u 2 + u 1 = -(u 0 + u 3) by linear_combination hsum, Valuation.map_neg]
      exact h_unit_valuation
  have h_weight_bound : ∀ i j : Fin 4, W (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ≤ W η * W (u 0 + u 1) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [div_self (kernel_nonzero_3 i)]
      simp [derivative_ratio_valuation_dichotomy_main]
    · rw [hom i j hij]
      exact mul_le_mul_right (h_lift_preserves_pair i j hij) _
  have hpp : ∀ i j, pp D W u i j ≤ pp D W u 0 1 := by
    intro i j
    unfold pp
    rw [div_eq_mul_inv _ (norm_sup W u ^ 2), div_eq_mul_inv _ (norm_sup W u ^ 2)]
    refine mul_le_mul_left ?_ _
    rw [map_mul, map_mul, map_pow, map_mul, map_mul, map_pow, boolean_component_weight i, boolean_component_weight j, boolean_component_weight 0,
      hom 0 1 (by decide)]
    exact mul_le_mul_right (pow_le_pow_left' (h_weight_bound i j) 7) _
  have hle : pair_sup D W u ≤ cross_pair_norm D W u :=
    (Finset.sup_le fun c _ => hpp c.1 c.2).trans (le_max_left _ _)
  exact absurd hn (not_lt.mpr hle)

theorem valuation_bound_eta_squared_sum {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (base_valuation W : Valuation F Γ) (δ q : F → F) (η : F)
    (bound_monotone_exponent : ∀ a b, base_valuation a < base_valuation b → W a < W b) (hdn : ∀ a b, W a ≤ W b → base_valuation a ≤ base_valuation b)
    (h2 : base_valuation 2 < 1) (h_pow_le_pow_6 : (2 : F) ≠ 0) (hS : valid_index_config D base_valuation u η)
    (term_kkkmqk : ∀ k, base_valuation (u k) = norm_sup base_valuation u) (e0 : W (u 0) = W (u 1)) (e2 : W (u 2) = W (u 3))
    (hN : witt_congruence_pair D W u) (hH : base_valuation (specific_cross_term D δ q u) < base_valuation (η * u 0) ^ 2)
    (hA : approximation_sequence 2 W δ) (hq : ∀ g, W (q g) ≤ W g ^ 2)
    (analyticity_hyp : ∀ g h g' : F, g ≠ 0 → h ≠ 0 → g' ≠ 0 →
      W (submodule_x D δ q (g * g') h - submodule_x D δ q g h - submodule_x D δ q g' h) ≤
        W 2 * max (size D W δ g h) (size D W δ g' h) ^ 2 ∧
      W (submodule_x D δ q (-1) h - derivative_ratio_valuation_dichotomy_main D h ^ 2) ≤ W 2 * W (derivative_ratio_valuation_dichotomy_main D h) ^ 2 ∧
      W (submodule_x D δ q h h - derivative_ratio_valuation_dichotomy_main D h ^ 2) ≤ W 2 * W (derivative_ratio_valuation_dichotomy_main D h) ^ 2 ∧ (W h ≤ 1 → W (1 + h) = 1 →
        W ((1 + h) ^ 2 * submodule_x D δ q g (1 + h) - h ^ 2 * submodule_x D δ q g h -
          h * derivative_ratio_valuation_dichotomy_main D g * (derivative_ratio_valuation_dichotomy_main D h - derivative_ratio_valuation_dichotomy_main D g)) ≤
        W 2 * max (W (delta_symbol_half D δ g (1 + h))) (W (derivative_ratio_valuation_dichotomy_main D g)) * W (derivative_ratio_valuation_dichotomy_main D g))) :
    W (η ^ 2 * (u 0 + u 1)) * min (W (u 0 + u 2)) (W (u 0 + u 3)) ≤
      W (sum_ratio_term D δ u) ^ 2 * W (u 1 * u 3) := by
  have kernel_nonzero_3 := hu.ne
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hs1 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hu0 := kernel_nonzero_3 0
  have hu1 := kernel_nonzero_3 1
  have hu2 := kernel_nonzero_3 2
  have hu3 := kernel_nonzero_3 3
  have quadratic_form_real_part_nonnegativity : norm_sup base_valuation u ≠ 0 := by rw [← term_kkkmqk 0]; simpa using hu0
  have h_weyl_entries : base_valuation (u 0 + u 1) = norm_sup base_valuation u := hS.1 1 (by decide)
  have kronecker_norm_sup : base_valuation (u 0 + u 2) = norm_sup base_valuation u := hS.1 2 (by decide)
  have h_valuation_nonzero : base_valuation (u 1 + u 3) = norm_sup base_valuation u := by
    rw [show u 1 + u 3 = -(u 0 + u 2) by linear_combination hsum, Valuation.map_neg, kronecker_norm_sup]
  have h_norm_eq_5 : base_valuation (u 2 + u 3) = norm_sup base_valuation u := by
    rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination hsum, Valuation.map_neg, h_weyl_entries]
  have h_approx_cond_2 : ∀ k l, k ≠ l → base_valuation (derivative_ratio_valuation_dichotomy_main D (u k / u l) - η * (u k + u l)) < base_valuation (η * (u k + u l)) :=
    fun k l exists_compatible_beta => hS.2.1 k l exists_compatible_beta (term_kkkmqk k) (term_kkkmqk l)
  have hη : η ≠ 0 := by
    intro h
    have := h_approx_cond_2 0 1 (by decide)
    rw [h, zero_mul, map_zero] at this
    exact absurd this (not_lt.mpr zero_le)
  have lift_zeros_mod_nilpotent : base_valuation η * norm_sup base_valuation u ≠ 0 := mul_ne_zero (by simpa using hη) quadratic_form_real_part_nonnegativity
  have hom : ∀ k l, k ≠ l → W (derivative_ratio_valuation_dichotomy_main D (u k / u l)) = W η * W (u k + u l) := fun k l exists_compatible_beta => by
    rw [← map_mul]; exact Valuation.map_eq_of_sub_lt _ (bound_monotone_exponent _ _ (h_approx_cond_2 k l exists_compatible_beta))
  have homogeneous_aeval_eq_zero_implies_zero : ∀ k l, k ≠ l → base_valuation (derivative_ratio_valuation_dichotomy_main D (u k / u l)) = base_valuation η * base_valuation (u k + u l) := fun k l exists_compatible_beta => by
    rw [← map_mul]; exact Valuation.map_eq_of_sub_lt _ (h_approx_cond_2 k l exists_compatible_beta)
  obtain ⟨U, hU⟩ : ∃ U, U = u 1 / u 3 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (u 0 + u 1) / u 3 := ⟨_, rfl⟩
  have h_bound_26 : U ≠ 0 := by rw [hU]; exact div_ne_zero hu1 hu3
  have corollary_Q : b ≠ 0 := by rw [hb]; exact div_ne_zero hs1 hu3
  have hB : 1 + b = -u 2 / u 3 := by
    rw [hb]; field_simp; linear_combination hsum
  have hB0 : 1 + b ≠ 0 := by rw [hB]; exact div_ne_zero (neg_ne_zero.mpr hu2) hu3
  have hom_from_bounded_degree_family : derivative_ratio_valuation_dichotomy_main D (1 + b) = derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) := by rw [hB, neg_div, derivation_neg_eq_directional_valuation_and_cross_term_bounds]
  have h_param_power_bound : D b = -D (u 2 / u 3) := by
    have : b = -(u 2 / u 3) - 1 := by linear_combination hB
    rw [this, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
  have h_val_bound_18 : derivative_ratio_valuation_dichotomy_main D b = -(derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) * u 2 / (u 0 + u 1) := by
    unfold derivative_ratio_valuation_dichotomy_main
    rw [h_param_power_bound, hb]
    field_simp
    try ring
  have dot_product_expand : base_valuation (derivative_ratio_valuation_dichotomy_main D U - η * (u 1 + u 3)) < base_valuation η * norm_sup base_valuation u := by
    have := h_approx_cond_2 1 3 (by decide); rwa [map_mul, h_valuation_nonzero, ← hU] at this
  have h_log_sum_two_three : base_valuation (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) - η * (u 2 + u 3)) < base_valuation η * norm_sup base_valuation u := by
    have := h_approx_cond_2 2 3 (by decide); rwa [map_mul, h_norm_eq_5] at this
  have h_coord_eq_2 : derivative_ratio_valuation_dichotomy_main D b - η * u 2 =
      -(derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) - η * (u 2 + u 3)) * u 2 / (u 0 + u 1) := by
    rw [h_val_bound_18, show u 2 + u 3 = -(u 0 + u 1) by linear_combination hsum]
    field_simp
    ring
  have matrix_dim : base_valuation (derivative_ratio_valuation_dichotomy_main D b - η * u 2) < base_valuation η * norm_sup base_valuation u := by
    rw [h_coord_eq_2, map_div₀, map_mul, Valuation.map_neg, term_kkkmqk 2, h_weyl_entries, mul_div_cancel_right₀ _ quadratic_form_real_part_nonnegativity]
    exact h_log_sum_two_three
  have kd_index_bound : base_valuation (derivative_ratio_valuation_dichotomy_main D b - derivative_ratio_valuation_dichotomy_main D U - η * u 0) < base_valuation η * norm_sup base_valuation u := by
    have e : derivative_ratio_valuation_dichotomy_main D b - derivative_ratio_valuation_dichotomy_main D U - η * u 0 =
        (derivative_ratio_valuation_dichotomy_main D b - η * u 2) - (derivative_ratio_valuation_dichotomy_main D U - η * (u 1 + u 3)) + 2 * (η * u 2) := by
      linear_combination (-η) * hsum
    rw [e]
    refine Valuation.map_add_lt _ (valuation_sub_lt_directional_valuation_and_cross_term_bounds _ matrix_dim dot_product_expand) ?_
    apply valuation_lt_of_scaled_bound base_valuation h2 lift_zeros_mod_nilpotent
    rw [map_mul, map_mul, term_kkkmqk 2]
  have kronecker_delta_eq_2 : base_valuation (derivative_ratio_valuation_dichotomy_main D U) = base_valuation η * norm_sup base_valuation u := by rw [hU, homogeneous_aeval_eq_zero_implies_zero 1 3 (by decide), h_valuation_nonzero]
  have h_kronecker_delta_eq : base_valuation (derivative_ratio_valuation_dichotomy_main D (1 + b)) = base_valuation η * norm_sup base_valuation u := by
    rw [hom_from_bounded_degree_family, homogeneous_aeval_eq_zero_implies_zero 2 3 (by decide), h_norm_eq_5]
  have h_w_decomposition : W (derivative_ratio_valuation_dichotomy_main D U) = W η * W (u 1 + u 3) := by rw [hU]; exact hom 1 3 (by decide)
  have h_w_multiplicative : W (derivative_ratio_valuation_dichotomy_main D (1 + b)) = W η * W (u 0 + u 1) := by
    rw [hom_from_bounded_degree_family, hom 2 3 (by decide), show u 2 + u 3 = -(u 0 + u 1) by linear_combination hsum,
      Valuation.map_neg]
  have h_weight_eq_5 : W (derivative_ratio_valuation_dichotomy_main D b) = W (η * u 3) := by
    have : W (derivative_ratio_valuation_dichotomy_main D b) = W (η * u 2) :=
      Valuation.map_eq_of_sub_lt _ (bound_monotone_exponent _ _ (by rwa [map_mul, term_kkkmqk 2]))
    rw [this, map_mul, map_mul, e2]
  have equivariant_determinant_ratio_property : W (derivative_ratio_valuation_dichotomy_main D b - derivative_ratio_valuation_dichotomy_main D U) = W (η * u 0) :=
    Valuation.map_eq_of_sub_lt _ (bound_monotone_exponent _ _ (by rwa [map_mul, term_kkkmqk 0]))
  have shift_degree_step_bound : W (1 + b) = 1 := by
    rw [hB, map_div₀, Valuation.map_neg, e2, div_self (by simpa using hu3)]
  have h_w_le_one_2 : W b ≤ 1 := by
    rw [hb, map_div₀]; exact div_le_one_2 (by simpa using hu3) hN.2.2.le
  have h_kronecker_delta_6 : base_valuation (1 + b) = 1 := by
    rw [hB, map_div₀, Valuation.map_neg, term_kkkmqk 2, term_kkkmqk 3, div_self quadratic_form_real_part_nonnegativity]
  have h_kronecker_eq_one : base_valuation b = 1 := by rw [hb, map_div₀, h_weyl_entries, term_kkkmqk 3, div_self quadratic_form_real_part_nonnegativity]
  have h2u : W (2 * u 0) < W (u 0 + u 1) :=
    bound_monotone_exponent _ _ (by rw [h_weyl_entries]; exact valuation_lt_of_scaled_bound base_valuation h2 quadratic_form_real_part_nonnegativity (by rw [map_mul, term_kkkmqk 0]))
  have hK : W (u 0 + u 1) * W (u 3) < W (u 1 + u 3) * W (u 0) := by
    rw [e0]
    rcases lt_trichotomy (W (u 1)) (W (u 3)) with h | h | h
    · rw [Valuation.map_add_eq_of_lt_right _ h, mul_comm (W (u 3))]
      exact mul_lt_mul_right_directional_valuation_and_cross_term_bounds (by simpa using hu3) hN.2.1
    · have boolean_component_weight : ∀ k, W (u k) = W (u 1) := by
        intro k
        match k with
        | 0 => exact e0
        | 1 => rfl
        | 2 => rw [e2, h]
        | 3 => rw [h]
      have hz := valuation_sum_inequality_four_elements D u W η kernel_nonzero_3 hsum hom boolean_component_weight h2u hN.1
      rw [← h]
      exact mul_lt_mul_right_directional_valuation_and_cross_term_bounds (by simpa using hu1) hz
    · rw [Valuation.map_add_eq_of_lt_left _ h]
      exact mul_lt_mul_mixed hN.2.1 h.le (by simpa using hu1)
  have hK2 : W (u 0 + u 1) * W (u 1 + u 3) < W (u 3) * W (u 0) := by
    rw [e0]
    rcases le_total (W (u 1)) (W (u 3)) with h | h
    · have max_coefficient_norm : W (u 1 + u 3) ≤ W (u 3) := (Valuation.map_add _ _ _).trans (max_le h le_rfl)
      rw [mul_comm (W (u 3))]
      exact mul_lt_mul_mixed hN.2.1 max_coefficient_norm (by simpa using hu3)
    · have height_eq_one_when_in_ring : W (u 1 + u 3) ≤ W (u 1) := (Valuation.map_add _ _ _).trans (max_le le_rfl h)
      exact mul_lt_mul_mixed hN.2.2 height_eq_one_when_in_ring (by simpa using hu1)
  have h_one_le_pow : W (u 0 + u 1) < W (u 0) := by rw [e0]; exact hN.2.1
  obtain ⟨M', hM'⟩ : ∃ M', M' = b * (η * (u 1 + u 3)) * (η * u 0) := ⟨_, rfl⟩
  have h_w_eq_m_prime : W (b * derivative_ratio_valuation_dichotomy_main D U * (derivative_ratio_valuation_dichotomy_main D b - derivative_ratio_valuation_dichotomy_main D U)) = W M' := by
    rw [hM']; simp only [map_mul, h_w_decomposition, equivariant_determinant_ratio_property]
  have h_delta_sq : base_valuation M' = (base_valuation η * norm_sup base_valuation u) ^ 2 := by
    rw [hM']; simp only [map_mul, h_kronecker_eq_one, h_valuation_nonzero, term_kkkmqk 0, one_mul, sq]
  have h_mul_u_eq : M' * u 3 = η ^ 2 * (u 0 + u 1) * ((u 1 + u 3) * u 0) := by
    rw [hM', hb]; field_simp; try ring
  have h_poly_identity_2 : M' * u 3 ^ 2 = η ^ 2 * (u 0 + u 1) * (u 1 + u 3) * (u 3 * u 0) := by
    rw [hM', hb]; field_simp; try ring
  have h_mul_u_three : M' * u 3 = η ^ 2 * (u 0 + u 1) * (u 1 + u 3) * u 0 := by
    rw [h_mul_u_eq]; ring
  have hc1 : η ^ 2 * (u 0 + u 1) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hη) hs1
  have norm_inv_two_complex_le_one : η ^ 2 * (u 0 + u 1) * (u 1 + u 3) ≠ 0 := mul_ne_zero hc1 (hu.off 1 3 (by decide))
  have hqW : ∀ g, g ≠ 0 → W (q g / g ^ 2) ≤ 1 := fun g hg => by
    rw [map_div₀, map_pow]; exact div_le_one_2 (pow_ne_zero 2 (by simpa using hg)) (hq g)
  have hqd0 : ∀ g y, g ≠ 0 → base_valuation (q g / g ^ 2 * y) ≤ base_valuation y := fun g y hg => by
    rw [map_mul]
    have h1 : base_valuation (q g) ≤ base_valuation (g ^ 2) := hdn _ _ (by rw [map_pow]; exact hq g)
    have h3 : base_valuation (q g / g ^ 2) ≤ 1 := by
      rw [map_div₀]; exact div_le_one_2 (by simpa using pow_ne_zero 2 hg) h1
    exact (mul_le_mul_left h3 _).trans_eq (one_mul _)
  have iterated_tower_bounds : W ((1 + b) ^ 2 * derivative_ratio_valuation_dichotomy_main D (1 + b) ^ 2) < W M' := by
    have e : W ((1 + b) ^ 2 * derivative_ratio_valuation_dichotomy_main D (1 + b) ^ 2) = W ((η * (u 0 + u 1)) ^ 2) := by
      simp only [map_mul, map_pow, shift_degree_step_bound, h_w_multiplicative, one_pow, one_mul]
    rw [e]
    refine valuation_inequality_from_scaled_products W (z := u 3) (P := (u 0 + u 1) * u 3) (Q := (u 1 + u 3) * u 0)
      (by ring) h_mul_u_eq hc1 ?_
    rw [map_mul, map_mul]; exact hK
  have valuation_power_ratio : W (b ^ 2 * (q U / U ^ 2 * derivative_ratio_valuation_dichotomy_main D b ^ 2)) < W M' := by
    have e : W (b ^ 2 * (q U / U ^ 2 * derivative_ratio_valuation_dichotomy_main D b ^ 2)) ≤ W (b ^ 2 * (η * u 3) ^ 2) := by
      rw [map_mul W (b ^ 2), map_mul W (q U / U ^ 2), map_pow W (derivative_ratio_valuation_dichotomy_main D b), h_weight_eq_5,
        map_mul W (b ^ 2), map_pow W (η * u 3)]
      exact mul_le_mul_right ((mul_le_mul_left (hqW U h_bound_26) _).trans_eq (one_mul _)) _
    refine e.trans_lt (valuation_inequality_from_scaled_products W (z := u 3) (P := (u 0 + u 1) * u 3)
      (Q := (u 1 + u 3) * u 0) ?_ h_mul_u_eq hc1 ?_)
    · rw [hb]; field_simp; try ring
    · rw [map_mul, map_mul]; exact hK
  have basis_existence_decomposition : W (b ^ 2 * (q b / b ^ 2 * derivative_ratio_valuation_dichotomy_main D U ^ 2)) < W M' := by
    have e : W (b ^ 2 * (q b / b ^ 2 * derivative_ratio_valuation_dichotomy_main D U ^ 2)) ≤ W (b ^ 2 * (η * (u 1 + u 3)) ^ 2) := by
      rw [map_mul W (b ^ 2), map_mul W (q b / b ^ 2), map_pow W (derivative_ratio_valuation_dichotomy_main D U), h_w_decomposition,
        map_mul W (b ^ 2), map_pow W (η * (u 1 + u 3)), map_mul W η]
      exact mul_le_mul_right ((mul_le_mul_left (hqW b corollary_Q) _).trans_eq (one_mul _)) _
    refine e.trans_lt (valuation_inequality_from_scaled_products W (z := u 3 ^ 2) (P := (u 0 + u 1) * (u 1 + u 3))
      (Q := u 3 * u 0) ?_ h_poly_identity_2 norm_inv_two_complex_le_one ?_)
    · rw [hb]; field_simp; try ring
    · rw [map_mul, map_mul]; exact hK2
  have equivariant_pair_congruence : W (b ^ 2 * (derivative_ratio_valuation_dichotomy_main D U * derivative_ratio_valuation_dichotomy_main D b)) < W M' := by
    have e : W (b ^ 2 * (derivative_ratio_valuation_dichotomy_main D U * derivative_ratio_valuation_dichotomy_main D b)) = W (b ^ 2 * ((η * (u 1 + u 3)) * (η * u 3))) := by
      rw [map_mul W (b ^ 2), map_mul W (derivative_ratio_valuation_dichotomy_main D U), h_w_decomposition, h_weight_eq_5, ← map_mul W η (u 1 + u 3),
        ← map_mul W (η * (u 1 + u 3)) (η * u 3), ← map_mul W (b ^ 2)]
    rw [e]
    refine valuation_inequality_from_scaled_products W (z := u 3) (P := u 0 + u 1) (Q := u 0) ?_ h_mul_u_three norm_inv_two_complex_le_one h_one_le_pow
    rw [hb]; field_simp; try ring
  have h_apply_3 : specific_cross_term D δ q u = submodule_x D δ q (-1 * U) (1 + b) := by
    unfold specific_cross_term; rw [hB, hU, neg_one_mul, neg_div, neg_div]
  obtain ⟨weighted_finsupp_sum_def, le_degree_2⟩ : ∃ E, E = submodule_x D δ q (-1 * U) (1 + b) - submodule_x D δ q (-1) (1 + b) -
      submodule_x D δ q U (1 + b) := ⟨_, rfl⟩
  obtain ⟨E2, def_e2⟩ : ∃ E, E = submodule_x D δ q (-1) (1 + b) - derivative_ratio_valuation_dichotomy_main D (1 + b) ^ 2 := ⟨_, rfl⟩
  obtain ⟨weight_decomposition_proximity, h_submodule_exists⟩ : ∃ E, E = (1 + b) ^ 2 * submodule_x D δ q U (1 + b) - b ^ 2 * submodule_x D δ q U b -
      b * derivative_ratio_valuation_dichotomy_main D U * (derivative_ratio_valuation_dichotomy_main D b - derivative_ratio_valuation_dichotomy_main D U) := ⟨_, rfl⟩
  obtain ⟨c1, c2, -, -⟩ := analyticity_hyp (-1) (1 + b) U (by norm_num) hB0 h_bound_26
  obtain ⟨-, -, -, four_element_fin_vector⟩ := analyticity_hyp U b U h_bound_26 corollary_Q h_bound_26
  have delta_prime := four_element_fin_vector h_w_le_one_2 shift_degree_step_bound
  rw [← le_degree_2] at c1
  rw [← def_e2] at c2
  rw [← h_submodule_exists] at delta_prime
  simp only [size] at c1
  have h_delta_nonneg : δ 0 = 0 := by
    have := hA.mul 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at this
    exact (Valuation.zero_iff _).mp (le_antisymm this zero_le)
  have hδ1 : W (δ 1) ≤ W 2 := by
    have := hA.mul 1 1
    simp only [mul_one, one_mul, map_one, sub_self, zero_sub, Valuation.map_neg] at this
    exact this
  have h_triple_bound : W (δ (-1)) ≤ W 2 := by
    have := hA.add 1 (-1)
    simp only [add_neg_cancel, h_delta_nonneg, map_one, Valuation.map_neg, max_self, mul_one] at this
    have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]
    exact (Valuation.map_sub _ _ _).trans (max_le (by rwa [Valuation.map_neg]) hδ1)
  have hjm : delta_symbol_half D δ (-1) (1 + b) * 2 = -δ (-1) * derivative_ratio_valuation_dichotomy_main D (1 + b) := by
    unfold delta_symbol_half symbol derivative_ratio_valuation_dichotomy_main
    rw [map_neg, Derivation.map_one_eq_zero, neg_zero]
    field_simp
    try ring
  have h_weight_bound_26 : W (delta_symbol_half D δ (-1) (1 + b)) ≤ W (derivative_ratio_valuation_dichotomy_main D (1 + b)) := by
    refine le_of_mul_le_mul_right_directional_valuation_and_cross_term_bounds (c := W 2) (by simpa using h_pow_le_pow_6) ?_
    rw [← map_mul, hjm, map_mul, Valuation.map_neg, mul_comm (W (derivative_ratio_valuation_dichotomy_main D (1 + b)))]
    exact mul_le_mul_left h_triple_bound _
  have h_kronecker_zero : base_valuation (derivative_ratio_valuation_dichotomy_main D (-1)) = 0 := by simp [derivative_ratio_valuation_dichotomy_main]
  have fourier_parity : ∀ L', base_valuation η * norm_sup base_valuation u ≤ L' → base_valuation (delta_symbol_half D δ U (1 + b)) ≤ L' → base_valuation weighted_finsupp_sum_def ≤ base_valuation 2 * L' ^ 2 := by
    intro L' hL hj
    have h_abs_m_bound : base_valuation (derivative_ratio_valuation_dichotomy_main D (1 + b)) ≤ L' := h_kronecker_delta_eq.le.trans hL
    obtain ⟨derivation_pair_in_closure, coordinate_satisfies_H, stalk_ideal_is_bot⟩ := exists_valuation_max_bounded base_valuation W (derivative_ratio_valuation_dichotomy_main D (-1)) (derivative_ratio_valuation_dichotomy_main D (1 + b))
      (by rw [h_kronecker_zero]; exact zero_le) h_abs_m_bound
    obtain ⟨total_scale, hz2, log_house_bound_4⟩ := exists_valuation_max_bounded base_valuation W (delta_symbol_half D δ (-1) (1 + b)) derivation_pair_in_closure
      ((hdn _ _ h_weight_bound_26).trans h_abs_m_bound) stalk_ideal_is_bot
    obtain ⟨logHeight_ratio_bound_triple, hz3, h_valuation_max_bounded⟩ := exists_valuation_max_bounded base_valuation W (derivative_ratio_valuation_dichotomy_main D U) (derivative_ratio_valuation_dichotomy_main D (1 + b))
      (kronecker_delta_eq_2.le.trans hL) h_abs_m_bound
    obtain ⟨def_weighted_product_term, h_z_support, h_valuation_bound_22⟩ := exists_valuation_max_bounded base_valuation W (delta_symbol_half D δ U (1 + b)) logHeight_ratio_bound_triple hj h_valuation_max_bounded
    obtain ⟨convexity_bound_2, h_valuation_bound_4, h_third⟩ := exists_valuation_max_bounded base_valuation W total_scale def_weighted_product_term log_house_bound_4 h_valuation_bound_22
    rw [← coordinate_satisfies_H, ← hz2, ← hz3, ← h_z_support, ← h_valuation_bound_4] at c1
    have := hdn _ _ (c1.trans_eq (by rw [map_mul, map_pow]) : _ ≤ W (2 * convexity_bound_2 ^ 2))
    rw [map_mul, map_pow] at this
    exact this.trans (mul_le_mul_right (pow_le_pow_left' h_third 2) _)
  have implies_euclidean_plane : base_valuation E2 ≤ base_valuation 2 * (base_valuation η * norm_sup base_valuation u) ^ 2 := by
    have := hdn _ _ (c2.trans_eq (by rw [map_mul, map_pow]) : _ ≤ W (2 * derivative_ratio_valuation_dichotomy_main D (1 + b) ^ 2))
    rwa [map_mul, map_pow, h_kronecker_delta_eq] at this
  have weight_decomp_proximity : ∀ L', base_valuation η * norm_sup base_valuation u ≤ L' → base_valuation (delta_symbol_half D δ U (1 + b)) ≤ L' →
      base_valuation weight_decomposition_proximity ≤ base_valuation 2 * L' * (base_valuation η * norm_sup base_valuation u) := by
    intro L' hL hj
    obtain ⟨value_preservation, h_zeta_nonzero, h_valuation_bound_6⟩ := exists_valuation_max_bounded base_valuation W (delta_symbol_half D δ U (1 + b)) (derivative_ratio_valuation_dichotomy_main D U) hj
      (kronecker_delta_eq_2.le.trans hL)
    rw [← h_zeta_nonzero] at delta_prime
    have := hdn _ _ (delta_prime.trans_eq (by rw [map_mul, map_mul]) : _ ≤ W (2 * value_preservation * derivative_ratio_valuation_dichotomy_main D U))
    rw [map_mul, map_mul, kronecker_delta_eq_2] at this
    exact this.trans (mul_le_mul_left (mul_le_mul_right h_valuation_bound_6 _) _)
  have h_alg_indep_apply : base_valuation (specific_cross_term D δ q u) < (base_valuation η * norm_sup base_valuation u) ^ 2 := by
    have := hH; rwa [map_mul, term_kkkmqk 0] at this
  have h_s_lt_j_plus_l : base_valuation (delta_symbol_half D δ U (1 + b)) ≤ base_valuation η * norm_sup base_valuation u := by
    by_contra hc
    rw [not_le] at hc
    have hj0 : base_valuation (delta_symbol_half D δ U (1 + b)) ≠ 0 := (zero_le.trans_lt hc).ne'
    have hsq : (base_valuation η * norm_sup base_valuation u) ^ 2 < base_valuation (delta_symbol_half D δ U (1 + b)) ^ 2 := sq_lt_sq_2 hc
    have e : delta_symbol_half D δ U (1 + b) ^ 2 = specific_cross_term D δ q u - weighted_finsupp_sum_def - derivative_ratio_valuation_dichotomy_main D (1 + b) ^ 2 - E2 -
        (q U / U ^ 2 * derivative_ratio_valuation_dichotomy_main D (1 + b) ^ 2 + q (1 + b) / (1 + b) ^ 2 * derivative_ratio_valuation_dichotomy_main D U ^ 2 +
          derivative_ratio_valuation_dichotomy_main D U * derivative_ratio_valuation_dichotomy_main D (1 + b)) := by
      rw [le_degree_2, def_e2, h_apply_3]; unfold submodule_x; ring
    have hlt : base_valuation (delta_symbol_half D δ U (1 + b) ^ 2) < base_valuation (delta_symbol_half D δ U (1 + b)) ^ 2 := by
      rw [e]
      refine valuation_sub_lt_directional_valuation_and_cross_term_bounds _ (valuation_sub_lt_directional_valuation_and_cross_term_bounds _ (valuation_sub_lt_directional_valuation_and_cross_term_bounds _
        (valuation_sub_lt_directional_valuation_and_cross_term_bounds _ (h_alg_indep_apply.trans hsq) ?_) ?_) ?_) ?_
      · exact valuation_lt_of_scaled_bound base_valuation h2 (pow_ne_zero 2 hj0) (fourier_parity _ hc.le le_rfl)
      · rw [map_pow, h_kronecker_delta_eq]; exact hsq
      · exact (valuation_lt_of_scaled_bound base_valuation h2 (pow_ne_zero 2 lift_zeros_mod_nilpotent) implies_euclidean_plane).trans hsq
      · refine lt_of_le_of_lt ?_ hsq
        refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_
        · exact (hqd0 _ _ h_bound_26).trans (le_of_eq (by rw [map_pow, h_kronecker_delta_eq]))
        · exact (hqd0 _ _ hB0).trans (le_of_eq (by rw [map_pow, kronecker_delta_eq_2]))
        · exact le_of_eq (by rw [map_mul, kronecker_delta_eq_2, h_kronecker_delta_eq, sq])
    rw [map_pow] at hlt
    exact lt_irrefl _ hlt
  have fiber_product_construction : b ^ 2 * delta_symbol_half D δ U b ^ 2 = -(b * derivative_ratio_valuation_dichotomy_main D U * (derivative_ratio_valuation_dichotomy_main D b - derivative_ratio_valuation_dichotomy_main D U)) +
      ((1 + b) ^ 2 * specific_cross_term D δ q u - (1 + b) ^ 2 * weighted_finsupp_sum_def - (1 + b) ^ 2 * derivative_ratio_valuation_dichotomy_main D (1 + b) ^ 2 -
        (1 + b) ^ 2 * E2 - weight_decomposition_proximity - b ^ 2 * (q U / U ^ 2 * derivative_ratio_valuation_dichotomy_main D b ^ 2) -
        b ^ 2 * (q b / b ^ 2 * derivative_ratio_valuation_dichotomy_main D U ^ 2) - b ^ 2 * (derivative_ratio_valuation_dichotomy_main D U * derivative_ratio_valuation_dichotomy_main D b)) := by
    rw [le_degree_2, def_e2, h_submodule_exists, h_apply_3]; unfold submodule_x; ring
  have h_delta_periodic : ∀ x, base_valuation ((1 + b) ^ 2 * x) = base_valuation x := fun x => by
    rw [map_mul, map_pow, h_kronecker_delta_6, one_pow, one_mul]
  have T1 : W ((1 + b) ^ 2 * specific_cross_term D δ q u) < W M' :=
    bound_monotone_exponent _ _ (by rw [h_delta_periodic, h_delta_sq]; exact h_alg_indep_apply)
  have diophantine_approximation_and_covering : W ((1 + b) ^ 2 * weighted_finsupp_sum_def) < W M' := by
    refine bound_monotone_exponent _ _ ?_
    rw [h_delta_periodic, h_delta_sq]
    exact valuation_lt_of_scaled_bound base_valuation h2 (pow_ne_zero 2 lift_zeros_mod_nilpotent) (fourier_parity _ le_rfl h_s_lt_j_plus_l)
  have approximation_hypotheses_valuation_definitions : W ((1 + b) ^ 2 * E2) < W M' :=
    bound_monotone_exponent _ _ (by rw [h_delta_periodic, h_delta_sq]; exact valuation_lt_of_scaled_bound base_valuation h2 (pow_ne_zero 2 lift_zeros_mod_nilpotent) implies_euclidean_plane)
  have T5 : W weight_decomposition_proximity < W M' :=
    bound_monotone_exponent _ _ (by
      rw [h_delta_sq]
      exact valuation_lt_of_scaled_bound base_valuation h2 (pow_ne_zero 2 lift_zeros_mod_nilpotent)
        ((weight_decomp_proximity _ le_rfl h_s_lt_j_plus_l).trans_eq (by rw [mul_assoc, sq])))
  have hR := valuation_sub_lt_directional_valuation_and_cross_term_bounds W (valuation_sub_lt_directional_valuation_and_cross_term_bounds W (valuation_sub_lt_directional_valuation_and_cross_term_bounds W
    (valuation_sub_lt_directional_valuation_and_cross_term_bounds W (valuation_sub_lt_directional_valuation_and_cross_term_bounds W (valuation_sub_lt_directional_valuation_and_cross_term_bounds W
      (valuation_sub_lt_directional_valuation_and_cross_term_bounds W T1 diophantine_approximation_and_covering) iterated_tower_bounds) approximation_hypotheses_valuation_definitions) T5) valuation_power_ratio) basis_existence_decomposition) equivariant_pair_congruence
  have h_weighted_bound_5 : W (b ^ 2 * delta_symbol_half D δ U b ^ 2) = W M' := by
    rw [fiber_product_construction, Valuation.map_add_eq_of_lt_left, Valuation.map_neg, h_w_eq_m_prime]
    rwa [Valuation.map_neg, h_w_eq_m_prime]
  have h_is_integral_2 : sum_ratio_term D δ u = (u 0 + u 1) * delta_symbol_half D δ U b / (u 1 * u 3) := by
    unfold sum_ratio_term; rw [← hU, ← hb]
  have e1 : sum_ratio_term D δ u ^ 2 * (u 1 * u 3) * u 1 = b ^ 2 * delta_symbol_half D δ U b ^ 2 * u 3 := by
    rw [h_is_integral_2, hb]; field_simp; try ring
  have finrank_dual_sum : M' * u 3 = η ^ 2 * (u 0 + u 1) * (u 0 + u 2) * -u 0 := by
    rw [h_mul_u_eq]; linear_combination (η ^ 2 * (u 0 + u 1) * u 0) * hsum
  have key : W (sum_ratio_term D δ u ^ 2 * (u 1 * u 3)) = W (η ^ 2 * (u 0 + u 1)) * W (u 0 + u 2) := by
    apply eq_of_mul_eq_mul_right_2 (c := W (u 1)) (by simpa using hu1)
    rw [← map_mul W (sum_ratio_term D δ u ^ 2 * (u 1 * u 3)) (u 1), e1,
      map_mul W (b ^ 2 * delta_symbol_half D δ U b ^ 2) (u 3), h_weighted_bound_5, ← map_mul W M' (u 3), finrank_dual_sum,
      map_mul W (η ^ 2 * (u 0 + u 1) * (u 0 + u 2)) (-u 0),
      map_mul W (η ^ 2 * (u 0 + u 1)) (u 0 + u 2), Valuation.map_neg, e0]
  rw [← map_pow, ← map_mul W (sum_ratio_term D δ u ^ 2) (u 1 * u 3), key]
  exact mul_le_mul_right (min_le_left _ _) _

theorem valuation_bound_via_loc (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D)
    (q : S.Dir → F → F) (hF : ∀ d, q_add_mul_structure (S.w d) (S.δ d) (q d)) (η : F)
    (hS : valid_index_config D S.base_valuation u η) (aeval_homogeneous_scaling_span_integrality_transcendence : choice_admissibility D S q u η) (d : S.Dir) (hN : witt_congruence_pair D (S.w d) u) :
    S.w d (η ^ 2 * (u 0 + u 1)) * min (S.w d (u 0 + u 2)) (S.w d (u 0 + u 3)) ≤
      S.w d (sum_ratio_term D (S.δ d) u) ^ 2 * S.w d (u 1 * u 3) := by
  have hdn : ∀ a b, S.w d a ≤ S.w d b → S.base_valuation a ≤ S.base_valuation b := fun a b h => derivation_valuation_monotone S d h
  have bound_monotone_exponent : ∀ a b, S.base_valuation a < S.base_valuation b → S.w d a < S.w d b := fun a b h => valuation_lt_implies_dir_lt S d h
  obtain ⟨term_kkkmqk, e0, e2⟩ := valuation_equality_from_sum_condition D u hu S.base_valuation (S.w d) hdn η hS hN.2.1 hN.2.2
  have h_pow_le_pow_6 : (2 : F) ≠ 0 := by
    have : (algebraMap K F) 2 ≠ 0 := (_root_.map_ne_zero _).mpr two_ne_zero
    rwa [map_ofNat] at this
  have hH := aeval_homogeneous_scaling_span_integrality_transcendence term_kkkmqk 1 d
  simp only [Equiv.Perm.coe_one, Function.comp_id] at hH
  exact valuation_bound_eta_squared_sum D u hu S.base_valuation (S.w d) (S.δ d) (q d) η bound_monotone_exponent hdn (by simpa using S.small)
    h_pow_le_pow_6 hS term_kkkmqk e0 e2 hN hH (S.ap d) (hF d).bound
    (hL.1.2.1 K F D u hu (S.w d) (S.δ d) (q d) (derivative_component_bound S d) (S.ap d) (hF d))

theorem ordered_group_linear_combination_bound {G : Type} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    (e x1 n0_cubed_le_n m M a1 a2 a3 b c A J P : G) (hmM : m + M = x1 + n0_cubed_le_n) (hM1 : x1 ≤ M) (hM3 : n0_cubed_le_n ≤ M)
    (combined_geometry_hyp : M = x1 ∨ M = n0_cubed_le_n) (hbc : b + c = a2 + a3) (hermitian_matrix_eq : c ≤ A) (hA : A = a1 ∨ A = a2 ∨ A = a3)
    (hj : 2 • e + a1 + b ≤ 2 • J + (x1 + n0_cubed_le_n))
    (height_zero_one_bound : x1 + x1 + 7 • (e + a1) - 2 • M ≤ P) (h23 : n0_cubed_le_n + n0_cubed_le_n + 7 • (e + a1) - 2 • M ≤ P)
    (h_height_bound_7 : x1 + n0_cubed_le_n + 7 • (e + a2) - 2 • M ≤ P) (sum_ne_zero : x1 + n0_cubed_le_n + 7 • (e + a3) - 2 • M ≤ P) :
    98 • e + 28 • (a1 + a2 + a3) + 14 • A ≤
      6 • (m - M + P) + 8 • (x1 + x1 + n0_cubed_le_n + n0_cubed_le_n + 7 • J + 3 • M) := by
  have hP : x1 + n0_cubed_le_n + 7 • (e + A) - 2 • M ≤ P := by
    rcases hA with rfl | rfl | rfl
    · rcases combined_geometry_hyp with rfl | rfl
      · refine le_trans ?_ height_zero_one_bound
        gcongr
      · refine le_trans ?_ h23
        gcongr
    · exact h_height_bound_7
    · exact sum_ne_zero
  rw [← sub_nonneg]
  have key : 6 • (m - M + P) + 8 • (x1 + x1 + n0_cubed_le_n + n0_cubed_le_n + 7 • J + 3 • M) -
      (98 • e + 28 • (a1 + a2 + a3) + 14 • A) =
      6 • (P - (x1 + n0_cubed_le_n + 7 • (e + A) - 2 • M)) + 28 • (2 • J + (x1 + n0_cubed_le_n) - (2 • e + a1 + b)) +
        28 • (A - c) + 6 • (m + M - (x1 + n0_cubed_le_n)) - 28 • (a2 + a3 - (b + c)) := by
    abel
  rw [key, hmM, hbc, sub_self, sub_self, smul_zero, smul_zero, add_zero, sub_zero]
  exact add_nonneg (add_nonneg (nsmul_nonneg (sub_nonneg.2 hP) _)
    (nsmul_nonneg (sub_nonneg.2 hj) _)) (nsmul_nonneg (sub_nonneg.2 hermitian_matrix_eq) _)

theorem nonzero_element_representable {e : Γ} (he : e ≠ 0) :
    ∃ E : ℝ ×ₗ ℤ, e = ((Multiplicative.ofAdd E : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨E, h⟩ := WithZero.ne_zero_iff_exists.mp he
  exact ⟨Multiplicative.toAdd E, h.symm⟩

theorem multiplicative_valuation_bound (e x1 n0_cubed_le_n a1 a2 a3 J P : Γ) (he : e ≠ 0) (h1 : x1 ≠ 0) (h3 : n0_cubed_le_n ≠ 0)
    (imaginary_part_inequality : a1 ≠ 0) (main_implication_one_holds_number_theoretic_transfer : a2 ≠ 0) (analytic_equiv_property_implication : a3 ≠ 0)
    (hj : e ^ 2 * a1 * min a2 a3 ≤ J ^ 2 * (x1 * n0_cubed_le_n))
    (height_zero_one_bound : x1 * x1 * (e * a1) ^ 7 / max x1 n0_cubed_le_n ^ 2 ≤ P)
    (h23 : n0_cubed_le_n * n0_cubed_le_n * (e * a1) ^ 7 / max x1 n0_cubed_le_n ^ 2 ≤ P)
    (h_height_bound_7 : x1 * n0_cubed_le_n * (e * a2) ^ 7 / max x1 n0_cubed_le_n ^ 2 ≤ P)
    (sum_ne_zero : x1 * n0_cubed_le_n * (e * a3) ^ 7 / max x1 n0_cubed_le_n ^ 2 ≤ P) :
    e ^ 98 * (a1 * a2 * a3) ^ 28 * max a1 (max a2 a3) ^ 14 ≤
      (min x1 n0_cubed_le_n / max x1 n0_cubed_le_n * P) ^ 6 * (x1 * x1 * n0_cubed_le_n * n0_cubed_le_n * J ^ 7 * max x1 n0_cubed_le_n ^ 3) ^ 8 := by
  have corollary_Q : min a2 a3 ≠ 0 := by rcases min_choice a2 a3 with h | h <;> rw [h] <;> assumption
  have hc0 : max a2 a3 ≠ 0 := by rcases max_choice a2 a3 with h | h <;> rw [h] <;> assumption
  have hm0 : min x1 n0_cubed_le_n ≠ 0 := by rcases min_choice x1 n0_cubed_le_n with h | h <;> rw [h] <;> assumption
  have omega1_relation : max x1 n0_cubed_le_n ≠ 0 := by rcases max_choice x1 n0_cubed_le_n with h | h <;> rw [h] <;> assumption
  have h_poly_coeff_nonneg : max a1 (max a2 a3) ≠ 0 := by
    rcases max_choice a1 (max a2 a3) with h | h <;> rw [h] <;> assumption
  have left_kernel_of_one_minus_eps : J ≠ 0 := by
    rintro rfl
    have : e ^ 2 * a1 * min a2 a3 = 0 := le_antisymm (by simpa using hj) zero_le
    simp [he, imaginary_part_inequality, corollary_Q] at this
  have hP : P ≠ 0 := by
    rintro rfl
    have : x1 * n0_cubed_le_n * (e * a2) ^ 7 / max x1 n0_cubed_le_n ^ 2 = 0 := le_antisymm h_height_bound_7 zero_le
    simp [he, h1, h3, main_implication_one_holds_number_theoretic_transfer, omega1_relation] at this
  have hmM := min_mul_max x1 n0_cubed_le_n
  have hM1 : x1 ≤ max x1 n0_cubed_le_n := le_max_left _ _
  have hM3 : n0_cubed_le_n ≤ max x1 n0_cubed_le_n := le_max_right _ _
  have combined_geometry_hyp := max_choice x1 n0_cubed_le_n
  have hbc := min_mul_max a2 a3
  have hermitian_matrix_eq : max a2 a3 ≤ max a1 (max a2 a3) := le_max_right _ _
  have hA : max a1 (max a2 a3) = a1 ∨ max a1 (max a2 a3) = a2 ∨ max a1 (max a2 a3) = a3 := by
    rcases max_choice a1 (max a2 a3) with h | h
    · exact Or.inl h
    · rw [h]
      rcases max_choice a2 a3 with h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr h')
  generalize max a1 (max a2 a3) = A at *
  generalize max a2 a3 = c at *
  generalize min a2 a3 = b at *
  generalize max x1 n0_cubed_le_n = M at *
  generalize min x1 n0_cubed_le_n = m at *
  obtain ⟨E, rfl⟩ := nonzero_element_representable he
  obtain ⟨matrix_modular_reduction_p_adic, rfl⟩ := nonzero_element_representable h1
  obtain ⟨normalized_projection_continuity, rfl⟩ := nonzero_element_representable h3
  obtain ⟨A1, rfl⟩ := nonzero_element_representable imaginary_part_inequality
  obtain ⟨A2, rfl⟩ := nonzero_element_representable main_implication_one_holds_number_theoretic_transfer
  obtain ⟨coeff_map_ideal_image, rfl⟩ := nonzero_element_representable analytic_equiv_property_implication
  obtain ⟨J', rfl⟩ := nonzero_element_representable left_kernel_of_one_minus_eps
  obtain ⟨P', rfl⟩ := nonzero_element_representable hP
  obtain ⟨m', rfl⟩ := nonzero_element_representable hm0
  obtain ⟨M', rfl⟩ := nonzero_element_representable omega1_relation
  obtain ⟨b', rfl⟩ := nonzero_element_representable corollary_Q
  obtain ⟨c', rfl⟩ := nonzero_element_representable hc0
  obtain ⟨A', rfl⟩ := nonzero_element_representable h_poly_coeff_nonneg
  simp only [← WithZero.coe_mul, ← WithZero.coe_pow, ← WithZero.coe_div, ← ofAdd_add,
    ← ofAdd_nsmul, ← ofAdd_sub, WithZero.coe_le_coe, Multiplicative.ofAdd_le, WithZero.coe_inj,
    EmbeddingLike.apply_eq_iff_eq] at *
  exact ordered_group_linear_combination_bound E matrix_modular_reduction_p_adic normalized_projection_continuity m' M' A1 A2 coeff_map_ideal_image b' c' A' J' P' hmM hM1 hM3 combined_geometry_hyp hbc hermitian_matrix_eq hA hj
    height_zero_one_bound h23 h_height_bound_7 sum_ne_zero

theorem valuation_V_bound_from_direction {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D) (η : F) (hS : valid_index_config D S.base_valuation u η)
    (d : S.Dir) (hN : witt_congruence_pair D (S.w d) u)
    (hj : S.w d (η ^ 2 * (u 0 + u 1)) * min (S.w d (u 0 + u 2)) (S.w d (u 0 + u 3)) ≤
      S.w d (sum_ratio_term D (S.δ d) u) ^ 2 * S.w d (u 1 * u 3)) :
    V (S.w d) u η ≤ key_bound D (S.w d) (S.δ d) u := by
  obtain ⟨hnn, h_nn_bound, hnn_remaining⟩ := hN
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have h23 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
  have hw0 : S.w d (u 0) = S.w d (u 1) := by
    have := Valuation.map_add_eq_of_lt_right (S.w d) (x := u 0 + u 1) (y := -u 1)
      (by rwa [Valuation.map_neg])
    rwa [add_neg_cancel_right, Valuation.map_neg] at this
  have ratio_maps_to_one : S.w d (u 2 + u 3) = S.w d (u 0 + u 1) := by rw [h23, Valuation.map_neg]
  have exists_lift_with_decomposition : S.w d (u 2) = S.w d (u 3) := by
    have := Valuation.map_add_eq_of_lt_right (S.w d) (x := u 2 + u 3) (y := -u 3)
      (by rw [Valuation.map_neg, ratio_maps_to_one]; exact hnn_remaining)
    rwa [add_neg_cancel_right, Valuation.map_neg] at this
  have hlt : ∀ k, S.w d (u 0 + u 1) < S.w d (u k) := by
    intro k
    fin_cases k
    · simpa [hw0] using h_nn_bound
    · simpa using h_nn_bound
    · simpa [exists_lift_with_decomposition] using hnn_remaining
    · simpa using hnn_remaining
  have term_kkkmqk : ∀ k, S.base_valuation (u k) = norm_sup S.base_valuation u := by
    intro k
    refine le_antisymm (Finset.le_sup (f := fun i => S.base_valuation (u i)) (Finset.mem_univ k)) ?_
    by_contra hc
    replace hc := lt_of_not_ge hc
    rw [← hS.1 1 (by decide)] at hc
    exact lt_asymm (hlt k) (valuation_lt_implies_dir_lt S d hc)
  have hom : ∀ k l, k ≠ l → S.w d (derivative_ratio_valuation_dichotomy_main D (u k / u l)) = S.w d η * S.w d (u k + u l) := by
    intro k l exists_compatible_beta
    have h := valuation_lt_implies_dir_lt S d (hS.2.1 k l exists_compatible_beta (term_kkkmqk k) (term_kkkmqk l))
    rw [Valuation.map_eq_of_sub_lt _ h, map_mul]
  have hpp : ∀ k l, k ≠ l → pp D (S.w d) u k l =
      S.w d (u k) * S.w d (u l) * (S.w d η * S.w d (u k + u l)) ^ 7 / norm_sup (S.w d) u ^ 2 := by
    intro k l exists_compatible_beta
    simp only [pp, map_mul, map_pow, hom k l exists_compatible_beta]
  have hep : ∀ k l, pp D (S.w d) u k l ≤ pair_sup D (S.w d) u := fun k l =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2) (Finset.mem_univ (k, l))
  have hnA : norm_sup (S.w d) u = max (S.w d (u 1)) (S.w d (u 3)) := by
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i <;> simp [hw0, exists_lift_with_decomposition]
    · exact max_le (Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 1))
        (Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 3))
  have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio (S.w d) u = min (S.w d (u 1)) (S.w d (u 3)) / norm_sup (S.w d) u := by
    simp only [min_pair_ratio, hw0, exists_lift_with_decomposition, max_self]
  refine le_max_of_le_right (le_max_of_le_left ?_)
  simp only [bounded_height_framework.valuation_dichotomy_main.case_bound, show witt_congruence_pair D (S.w d) u from ⟨hnn, h_nn_bound, hnn_remaining⟩, ↓reduceIte]
  by_cases he : S.w d η = 0
  · simp [V, he]
  have hx : ∀ k, S.w d (u k) ≠ 0 := fun k => (Valuation.ne_zero_iff _).mpr (hu.ne k)
  have ha : ∀ k, k ≠ 0 → S.w d (u 0 + u k) ≠ 0 := fun k hk =>
    (Valuation.ne_zero_iff _).mpr (hu.off 0 k hk.symm)
  simp only [map_mul, map_pow] at hj
  have height_zero_one_bound := hep 0 1
  rw [hpp 0 1 (by decide), hw0, hnA] at height_zero_one_bound
  have sub_le_2 := hep 2 3
  rw [hpp 2 3 (by decide), exists_lift_with_decomposition, ratio_maps_to_one, hnA] at sub_le_2
  have h_height_bound_7 := hep 0 2
  rw [hpp 0 2 (by decide), hw0, exists_lift_with_decomposition, hnA] at h_height_bound_7
  have sum_ne_zero := hep 0 3
  rw [hpp 0 3 (by decide), hw0, hnA] at sum_ne_zero
  rw [eval2_homogeneous_scaling_compatible_embedding_lifting, hnA, Fin.prod_univ_four]
  simp only [V, map_mul, map_pow]
  rw [hw0, exists_lift_with_decomposition]
  exact multiplicative_valuation_bound _ _ _ _ _ _ _ _ he (hx 1) (hx 3) (ha 1 (by decide)) (ha 2 (by decide))
    (ha 3 (by decide)) hj height_zero_one_bound sub_le_2 h_height_bound_7 sum_ne_zero

theorem swap_fixes_zero (i : Fin 3) : swap (1 : Fin 4) i.succ 0 = 0 :=
  swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm

theorem permutation_invariant_directional_valuation_and_cross_term_bounds {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : norm_sup w (u ∘ σ) = norm_sup w u := by
  unfold norm_sup
  apply le_antisymm
  · exact Finset.sup_le fun k _ =>
      Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ k))
  · refine Finset.sup_le fun k _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm k))
    simpa using this

theorem pp_permutation_equivariance_directional_valuation_and_cross_term_bounds_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (k l : Fin 4) :
    pp D w (u ∘ σ) k l = pp D w u (σ k) (σ l) := by
  unfold bounded_height_framework.valuation_dichotomy_main.pp
  rw [permutation_invariant_directional_valuation_and_cross_term_bounds]
  rfl

theorem permutation_invariant_directional_valuation_and_cross_term_bounds_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    pair_sup D w (u ∘ σ) = pair_sup D w u := by
  unfold bounded_height_framework.valuation_dichotomy_main.pair_sup
  simp only [pp_permutation_equivariance_directional_valuation_and_cross_term_bounds_3]
  apply le_antisymm
  · exact Finset.sup_le fun c _ =>
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
        (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u (σ c.1) (σ c.2))
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa using this

theorem V_invariant_under_reindexing {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (η : F)
    (i : Fin 3) : V w (good_tuple_drop i u) η = V w u η := by
  fin_cases i
  · show V w (u ∘ swap 1 1) η = _
    rw [swap_self]
    rfl
  · show V w (u ∘ swap 1 2) η = _
    have e0 : swap (1 : Fin 4) 2 0 = 0 := by decide
    have e1 : swap (1 : Fin 4) 2 1 = 2 := by decide
    have e2 : swap (1 : Fin 4) 2 2 = 1 := by decide
    have ratio_bilinear_derivation_difference : swap (1 : Fin 4) 2 3 = 3 := by decide
    simp only [V, Function.comp_apply, e0, e1, e2, ratio_bilinear_derivation_difference]
    rw [mul_comm (w (u 0 + u 2)) (w (u 0 + u 1)), max_left_comm]
  · show V w (u ∘ swap 1 3) η = _
    have e0 : swap (1 : Fin 4) 3 0 = 0 := by decide
    have e1 : swap (1 : Fin 4) 3 1 = 3 := by decide
    have e2 : swap (1 : Fin 4) 3 2 = 2 := by decide
    have ratio_bilinear_derivation_difference : swap (1 : Fin 4) 3 3 = 1 := by decide
    simp only [V, Function.comp_apply, e0, e1, e2, ratio_bilinear_derivation_difference]
    have hp : w (u 0 + u 3) * w (u 0 + u 2) * w (u 0 + u 1) =
        w (u 0 + u 1) * w (u 0 + u 2) * w (u 0 + u 3) := by
      rw [mul_comm (w (u 0 + u 3)) (w (u 0 + u 2)), mul_right_comm,
        mul_comm (w (u 0 + u 2)) (w (u 0 + u 1))]
    have hm : max (w (u 0 + u 3)) (max (w (u 0 + u 2)) (w (u 0 + u 1))) =
        max (w (u 0 + u 1)) (max (w (u 0 + u 2)) (w (u 0 + u 3))) := by
      rw [max_comm (w (u 0 + u 2)) (w (u 0 + u 1)), max_left_comm,
        max_comm (w (u 0 + u 3)) (w (u 0 + u 2))]
    rw [hp, hm]

theorem reindexing_preserves_all_conditions {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : complex_structure_derivation_valuation_complex 2 K F D) (q : S.Dir → F → F) (u : Fin 4 → F) (η : F) (i : Fin 3)
    (hu : sub_equiv_inductive D u) (hS : valid_index_config D S.base_valuation u η) (aeval_homogeneous_scaling_span_integrality_transcendence : choice_admissibility D S q u η) :
    sub_equiv_inductive D (good_tuple_drop i u) ∧ valid_index_config D S.base_valuation (good_tuple_drop i u) η ∧ choice_admissibility D S q (good_tuple_drop i u) η ∧
      ∀ w : Valuation F Γ, pair_sup D w (good_tuple_drop i u) = pair_sup D w u ∧ V w (good_tuple_drop i u) η = V w u η := by
  obtain ⟨τ, hτ⟩ : ∃ τ : Perm (Fin 4), τ = swap 1 i.succ := ⟨_, rfl⟩
  have ht : good_tuple_drop i u = u ∘ τ := by rw [hτ]; rfl
  have h0 : τ 0 = 0 := by rw [hτ]; exact swap_fixes_zero i
  have tau_in_coset : ∀ k, τ (τ k) = k := fun k => by rw [hτ]; exact swap_apply_self _ _ _
  have kernel_nonzero_3 : ∀ k, k ≠ 0 → τ k ≠ 0 := fun k hk e => hk (by rw [← tau_in_coset k, e, h0])
  refine ⟨?_, ?_, ?_, fun w => ⟨?_, V_invariant_under_reindexing w u η i⟩⟩ <;> rw [ht]
  · refine ⟨(Equiv.sum_comp τ u).trans hu.eq, fun k => hu.ne _,
      fun k l exists_compatible_beta => hu.off _ _ (τ.injective.ne exists_compatible_beta), ?_⟩
    obtain ⟨k, l, h⟩ := hu.coprime_quadruple_derivative_nonzero
    exact ⟨τ k, τ l, by simp only [Function.comp_apply, tau_in_coset]; exact h⟩
  · obtain ⟨h1, h2, h3⟩ := hS
    refine ⟨fun k hk => ?_, fun k l exists_compatible_beta hk hl => ?_, fun k l exists_compatible_beta h => ?_⟩
    · rw [permutation_invariant_directional_valuation_and_cross_term_bounds]
      show S.base_valuation (u (τ 0) + u (τ k)) = _
      rw [h0]
      exact h1 _ (kernel_nonzero_3 k hk)
    · rw [permutation_invariant_directional_valuation_and_cross_term_bounds] at hk hl
      exact h2 _ _ (τ.injective.ne exists_compatible_beta) hk hl
    · rw [permutation_invariant_directional_valuation_and_cross_term_bounds] at h
      rw [pp_permutation_equivariance_directional_valuation_and_cross_term_bounds_3, permutation_invariant_directional_valuation_and_cross_term_bounds_3]
      exact h3 _ _ (τ.injective.ne exists_compatible_beta) h
  · intro term_kkkmqk σ d
    have copy_2 : ∀ k, S.base_valuation (u k) = norm_sup S.base_valuation u := fun k => by
      have := term_kkkmqk (τ k)
      rwa [permutation_invariant_directional_valuation_and_cross_term_bounds, Function.comp_apply, tau_in_coset] at this
    have := aeval_homogeneous_scaling_span_integrality_transcendence copy_2 (τ * σ) d
    rw [Perm.coe_mul] at this
    show S.base_valuation (specific_cross_term D (S.δ d) (q d) (u ∘ (τ ∘ σ))) < S.base_valuation (η * u (τ 0)) ^ 2
    rw [h0]
    exact this
  · exact permutation_invariant_directional_valuation_and_cross_term_bounds_3 D w u τ

theorem uniform_valuation_of_pairwise_sums {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (η : F)
    (hsum : ∑ i, u i = 0) (hη : η ≠ 0) (hoff : ∀ i j, i ≠ j → u i + u j ≠ 0)
    (h : ∀ m : Fin 4, m ≠ 0 → w (field_element_weighted_product u η m) = V w u η) :
    ∀ i j k l, i ≠ j → k ≠ l → w (u i + u j) = w (u k + u l) := by
  have hC : w η ^ 98 * (w (u 0 + u 1) * w (u 0 + u 2) * w (u 0 + u 3)) ^ 28 ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ ((map_ne_zero w).mpr hη)) (pow_ne_zero _ ?_)
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;> refine (map_ne_zero w).mpr (hoff _ _ ?_) <;>
      decide
  have hM : ∀ m : Fin 4, m ≠ 0 →
      w (u 0 + u m) = max (w (u 0 + u 1)) (max (w (u 0 + u 2)) (w (u 0 + u 3))) := by
    intro m hm
    have e := h m hm
    simp only [field_element_weighted_product, V, map_mul, map_pow] at e
    have e2 := mul_left_cancel₀ hC e
    exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp e2
  have h1 := hM 1 (by decide)
  have h2 := hM 2 (by decide)
  have h3 := hM 3 (by decide)
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by
    simpa [Fin.sum_univ_four] using hsum
  have h_off_diag_zero : u 1 + u 2 = -(u 0 + u 3) := by linear_combination hs
  have dot_product_expand : u 1 + u 3 = -(u 0 + u 2) := by linear_combination hs
  have h_log_sum_two_three : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hs
  have cubic_diophantine_bound_for_helper_fn : ∀ i j : Fin 4, i ≠ j →
      w (u i + u j) = max (w (u 0 + u 1)) (max (w (u 0 + u 2)) (w (u 0 + u 3))) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at * <;>
      first
      | exact h1 | exact h2 | exact h3
      | (rw [add_comm]; first | exact h1 | exact h2 | exact h3)
      | (rw [h_off_diag_zero, Valuation.map_neg]; exact h3)
      | (rw [dot_product_expand, Valuation.map_neg]; exact h2)
      | (rw [h_log_sum_two_three, Valuation.map_neg]; exact h1)
      | (rw [add_comm, h_off_diag_zero, Valuation.map_neg]; exact h3)
      | (rw [add_comm, dot_product_expand, Valuation.map_neg]; exact h2)
      | (rw [add_comm, h_log_sum_two_three, Valuation.map_neg]; exact h1)
  intro i j k l hij exists_compatible_beta
  rw [cubic_diophantine_bound_for_helper_fn i j hij, cubic_diophantine_bound_for_helper_fn k l exists_compatible_beta]

theorem contradiction_from_valuation_ordering {F : Type} [Field F] (w : Valuation F Γ) (a b c e : F)
    (hs : a + b + c + e = 0) (h1 : w (a + b) = w (a + c)) (h2 : w (c + e) = w (a + c))
    (hb : w b < w c) (he : w e < w a) : False := by
  have hac : w (a + c) = w (b + e) := by
    rw [← Valuation.map_neg w (a + c)]
    congr 1
    linear_combination -hs
  have hbe := w.map_add b e
  rcases le_or_gt (w c) (w a) with hca | hca
  · have hab : w (a + b) = w a := w.map_add_eq_of_lt_left (hb.trans_le hca)
    have h3 := hbe.trans_lt (max_lt (hb.trans_le hca) he)
    rw [← hac, ← h1, hab] at h3
    exact lt_irrefl _ h3
  · have hce : w (c + e) = w c := w.map_add_eq_of_lt_left (he.trans hca)
    have h3 := hbe.trans_lt (max_lt hb (he.trans hca))
    rw [← hac, ← h2, hce] at h3
    exact lt_irrefl _ h3

theorem min_val_index_has_smallest_weight {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (x z : Fin 4)
    (hx : S.base_valuation (u x) = norm_sup S.base_valuation u) (hz : S.base_valuation (u z) ≠ norm_sup S.base_valuation u) :
    S.w d (u z) < S.w d (u x) := by
  have hle : S.base_valuation (u z) ≤ norm_sup S.base_valuation u :=
    Finset.le_sup (f := fun i => S.base_valuation (u i)) (Finset.mem_univ z)
  exact valuation_lt_implies_dir_lt S d ((lt_of_le_of_ne hle hz).trans_eq hx.symm)

theorem min_val_sq_positive {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (w : Valuation F Γ) :
    0 < norm_sup w u ^ 2 := by
  have h0 : 0 < w (u 0) := pos_iff_ne_zero.mpr ((w.ne_zero_iff).mpr (hu.ne 0))
  have hle : w (u 0) ≤ norm_sup w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
  exact pow_pos (h0.trans_le hle) 2

theorem pp_diagonal_zero_directional_valuation_and_cross_term_bounds_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (w : Valuation F Γ) (x : Fin 4) :
    pp D w u x x = 0 := by
  simp [pp, derivative_ratio_valuation_dichotomy_main, div_self (hu.ne x)]

theorem pp_symmetric_directional_valuation_and_cross_term_bounds {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (w : Valuation F Γ) (x y : Fin 4) :
    pp D w u x y = pp D w u y x := by
  unfold pp
  congr 1
  have hom : derivative_ratio_valuation_dichotomy_main D (u y / u x) = -derivative_ratio_valuation_dichotomy_main D (u x / u y) := by
    rw [← inv_div, derivative_ratio_valuation_dichotomy_main, derivative_ratio_valuation_dichotomy_main, Derivation.leibniz_inv, smul_eq_mul]
    by_cases ha : u x / u y = 0
    · simp [ha]
    · field_simp
  rw [hom, show u y * u x * (-derivative_ratio_valuation_dichotomy_main D (u x / u y)) ^ 7 = -(u x * u y * derivative_ratio_valuation_dichotomy_main D (u x / u y) ^ 7) by
    ring, Valuation.map_neg]

theorem pp_permutation_equivariance_directional_valuation_and_cross_term_bounds_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (w : Valuation F Γ) (σ : Perm (Fin 4))
    (a b : Fin 4) : pp D w (u ∘ σ) a b = pp D w u (σ a) (σ b) := by
  have hN : norm_sup w (u ∘ σ) = norm_sup w u := by
    unfold norm_sup
    apply le_antisymm <;> apply Finset.sup_le <;> intro i _
    · exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
    · simpa using Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
  simp only [pp, hN, Function.comp]

theorem pp_min_val_pair_formula {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (S : complex_structure_derivation_valuation_complex 2 K F D) (η : F)
    (hS : valid_index_config D S.base_valuation u η) (d : S.Dir)
    (h : ∀ i j k l, i ≠ j → k ≠ l → S.w d (u i + u j) = S.w d (u k + u l)) (x y : Fin 4)
    (hxy : x ≠ y) (hx : S.base_valuation (u x) = norm_sup S.base_valuation u) (hy : S.base_valuation (u y) = norm_sup S.base_valuation u) :
    pp D (S.w d) u x y =
      S.w d (u x * u y) * (S.w d η * S.w d (u 0 + u 1)) ^ 7 / norm_sup (S.w d) u ^ 2 := by
  have h2 := valuation_lt_implies_dir_lt S d (hS.2.1 x y hxy hx hy)
  have h3 : S.w d (derivative_ratio_valuation_dichotomy_main D (u x / u y)) = S.w d (η * (u x + u y)) :=
    Valuation.map_eq_of_sub_lt _ h2
  unfold pp
  simp only [map_mul, map_pow, h3]
  rw [h x y 0 1 hxy (by decide)]

theorem pp_min_val_pair_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D) (η : F)
    (hS : valid_index_config D S.base_valuation u η) (d : S.Dir)
    (h : ∀ i j k l, i ≠ j → k ≠ l → S.w d (u i + u j) = S.w d (u k + u l))
    (x x' y y' : Fin 4) (h1 : x ≠ x') (h2 : x ≠ y) (h3 : x ≠ y') (h4 : x' ≠ y)
    (h5 : x' ≠ y') (reduction_coordinate_height_dichotomy : y ≠ y') (hs : u x + u x' + u y + u y' = 0)
    (hx : S.base_valuation (u x) = norm_sup S.base_valuation u) (hy : S.base_valuation (u y) = norm_sup S.base_valuation u) :
    pp D (S.w d) u x y ≤ pp D (S.w d) u x x' ∨ pp D (S.w d) u x y ≤ pp D (S.w d) u y y' := by
  by_contra hc
  push Not at hc
  obtain ⟨hc1, norm_inv_two_complex_le_one⟩ := hc
  have key : ∀ a b c : Fin 4, a ≠ b → a ≠ c → S.base_valuation (u a) = norm_sup S.base_valuation u →
      S.base_valuation (u c) = norm_sup S.base_valuation u → pp D (S.w d) u a b < pp D (S.w d) u a c →
      S.w d (u b) < S.w d (u c) := by
    intro a b c hab hac ha hc hlt
    by_cases hb : S.base_valuation (u b) = norm_sup S.base_valuation u
    · rw [pp_min_val_pair_formula u S η hS d h a b hab ha hb,
        pp_min_val_pair_formula u S η hS d h a c hac ha hc] at hlt
      have hm : S.w d (u a * u b) < S.w d (u a * u c) := lt_of_not_ge fun hle =>
        hlt.not_ge (by
          simp only [div_eq_mul_inv]
          exact mul_le_mul_left (mul_le_mul_left hle _) _)
      rw [map_mul, map_mul] at hm
      exact lt_of_not_ge fun hle => hm.not_ge (mul_le_mul_right hle _)
    · exact min_val_index_has_smallest_weight u S d c b hc hb
  have hb := key x x' y h1 h2 hx hy hc1
  have he := key y y' x reduction_coordinate_height_dichotomy h2.symm hy hx (by rw [pp_symmetric_directional_valuation_and_cross_term_bounds D u _ y x]; exact norm_inv_two_complex_le_one)
  exact contradiction_from_valuation_ordering (S.w d) (u x) (u x') (u y) (u y') hs (h x x' x y h1 h2)
    (h y y' x y reduction_coordinate_height_dichotomy h2) hb he

theorem pp_min_val_pair_max_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D) (η : F)
    (hS : valid_index_config D S.base_valuation u η) (d : S.Dir)
    (h : ∀ i j k l, i ≠ j → k ≠ l → S.w d (u i + u j) = S.w d (u k + u l))
    (k l m n : Fin 4) (exists_compatible_beta : k ≠ l) (final_assembly_result : k ≠ m) (main_result_q_submodule_and_formal_series : k ≠ n) (hlm : l ≠ m) (hln : l ≠ n)
    (hmn : m ≠ n) (hs : u k + u l + u m + u n = 0) (x y : Fin 4) (hxy : x ≠ y)
    (hx : S.base_valuation (u x) = norm_sup S.base_valuation u) (hy : S.base_valuation (u y) = norm_sup S.base_valuation u) :
    pp D (S.w d) u x y ≤ max (pp D (S.w d) u k l) (pp D (S.w d) u m n) := by
  have fin : ∀ a b, (k = a ∧ l = b ∨ l = a ∧ k = b ∨ m = a ∧ n = b ∨ n = a ∧ m = b) →
      pp D (S.w d) u a b ≤ max (pp D (S.w d) u k l) (pp D (S.w d) u m n) := by
    rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact le_max_left _ _
    · exact (pp_symmetric_directional_valuation_and_cross_term_bounds D u _ _ _).le.trans (le_max_left _ _)
    · exact le_max_right _ _
    · exact (pp_symmetric_directional_valuation_and_cross_term_bounds D u _ _ _).le.trans (le_max_right _ _)
  have cover : ∀ z : Fin 4, k = z ∨ l = z ∨ m = z ∨ n = z := by omega
  have cr := fun a a' b b' (h1 : a ≠ a') (h2 : a ≠ b) (h3 : a ≠ b') (h4 : a' ≠ b)
      (h5 : a' ≠ b') (reduction_coordinate_height_dichotomy : b ≠ b') (hs' : u a + u a' + u b + u b' = 0)
      (ha : S.base_valuation (u a) = norm_sup S.base_valuation u) (hb : S.base_valuation (u b) = norm_sup S.base_valuation u)
      (hp : k = a ∧ l = a' ∨ l = a ∧ k = a' ∨ m = a ∧ n = a' ∨ n = a ∧ m = a')
      (hq : k = b ∧ l = b' ∨ l = b ∧ k = b' ∨ m = b ∧ n = b' ∨ n = b ∧ m = b') =>
    (pp_min_val_pair_bound u hu S η hS d h a a' b b' h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy hs' ha hb).elim
      (fun H => H.trans (fin a a' hp)) (fun H => H.trans (fin b b' hq))
  rcases cover x with rfl | rfl | rfl | rfl <;> rcases cover y with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hxy
    | (refine fin _ _ ?_; simp; done)
    | exact cr k l m n exists_compatible_beta final_assembly_result main_result_q_submodule_and_formal_series hlm hln hmn (by linear_combination hs) hx hy (by simp)
        (by simp)
    | exact cr k l n m exists_compatible_beta main_result_q_submodule_and_formal_series final_assembly_result hln hlm hmn.symm (by linear_combination hs) hx hy (by simp)
        (by simp)
    | exact cr l k m n exists_compatible_beta.symm hlm hln final_assembly_result main_result_q_submodule_and_formal_series hmn (by linear_combination hs) hx hy (by simp)
        (by simp)
    | exact cr l k n m exists_compatible_beta.symm hln hlm main_result_q_submodule_and_formal_series final_assembly_result hmn.symm (by linear_combination hs) hx hy
        (by simp) (by simp)
    | exact cr m n k l hmn final_assembly_result.symm hlm.symm main_result_q_submodule_and_formal_series.symm hln.symm exists_compatible_beta (by linear_combination hs)
        hx hy (by simp) (by simp)
    | exact cr m n l k hmn hlm.symm final_assembly_result.symm hln.symm main_result_q_submodule_and_formal_series.symm exists_compatible_beta.symm
        (by linear_combination hs) hx hy (by simp) (by simp)
    | exact cr n m k l hmn.symm main_result_q_submodule_and_formal_series.symm hln.symm final_assembly_result.symm hlm.symm exists_compatible_beta
        (by linear_combination hs) hx hy (by simp) (by simp)
    | exact cr n m l k hmn.symm hln.symm main_result_q_submodule_and_formal_series.symm hlm.symm final_assembly_result.symm exists_compatible_beta.symm
        (by linear_combination hs) hx hy (by simp) (by simp)

theorem pp_non_min_val_dominated {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D) (η : F)
    (hS : valid_index_config D S.base_valuation u η) (d : S.Dir) (x y : Fin 4) (hxy : x ≠ y)
    (hn : ¬ (S.base_valuation (u x) = norm_sup S.base_valuation u ∧ S.base_valuation (u y) = norm_sup S.base_valuation u)) :
    ∃ x' y', x' ≠ y' ∧ S.base_valuation (u x') = norm_sup S.base_valuation u ∧ S.base_valuation (u y') = norm_sup S.base_valuation u ∧
      pp D (S.w d) u x y < pp D (S.w d) u x' y' := by
  have lt_of_log_lt_log : ∀ z, S.base_valuation (u z) ≠ norm_sup S.base_valuation u → S.base_valuation (u z) < norm_sup S.base_valuation u := fun z hz =>
    lt_of_le_of_ne (Finset.le_sup (f := fun i => S.base_valuation (u i)) (Finset.mem_univ z)) hz
  have h3 := hS.2.2 x y hxy (by
    rcases not_and_or.mp hn with h | h
    · exact Or.inl (lt_of_log_lt_log x h)
    · exact Or.inr (lt_of_log_lt_log y h))
  obtain ⟨⟨x', y'⟩, -, he⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun c => pp D S.base_valuation u c.1 c.2)
  have coroot_commutes_with_other_e : pair_sup D S.base_valuation u = pp D S.base_valuation u x' y' := he
  have hlt : pp D S.base_valuation u x y < pp D S.base_valuation u x' y' := coroot_commutes_with_other_e ▸ h3
  have x_ne_y : x' ≠ y' := by
    rintro rfl
    rw [pp_diagonal_zero_directional_valuation_and_cross_term_bounds_3 D u hu] at hlt
    exact not_lt_zero hlt
  have hf : S.base_valuation (u x') = norm_sup S.base_valuation u ∧ S.base_valuation (u y') = norm_sup S.base_valuation u := by
    by_contra hn'
    have h4 := hS.2.2 x' y' x_ne_y (by
      rcases not_and_or.mp hn' with h | h
      · exact Or.inl (lt_of_log_lt_log x' h)
      · exact Or.inr (lt_of_log_lt_log y' h))
    exact lt_irrefl _ (h4.trans_eq coroot_commutes_with_other_e)
  refine ⟨x', y', x_ne_y, hf.1, hf.2, ?_⟩
  unfold pp at hlt ⊢
  rw [div_lt_div_iff_of_pos_right (min_val_sq_positive u hu _)] at hlt ⊢
  exact valuation_lt_implies_dir_lt S d hlt

theorem pp_nondegenerate_negation {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D) (η : F) (hS : valid_index_config D S.base_valuation u η)
    (d : S.Dir) (h : ∀ i j k l, i ≠ j → k ≠ l → S.w d (u i + u j) = S.w d (u k + u l)) :
    ¬ exists_small_pair D (S.w d) u := by
  intro hz
  obtain ⟨i, hi⟩ := hz
  refine hi.not_ge ?_
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  obtain ⟨k, l, m, n, exists_compatible_beta, final_assembly_result, main_result_q_submodule_and_formal_series, hlm, hln, hmn, hs, hT⟩ : ∃ k l m n : Fin 4, k ≠ l ∧
      k ≠ m ∧ k ≠ n ∧ l ≠ m ∧ l ≠ n ∧ m ≠ n ∧ u k + u l + u m + u n = 0 ∧
      cross_pair_norm D (S.w d) (good_tuple_drop i u) = max (pp D (S.w d) u k l) (pp D (S.w d) u m n) := by
    fin_cases i
    · exact ⟨0, 1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide,
        hsum, by simp [cross_pair_norm, good_tuple_drop, pp_permutation_equivariance_directional_valuation_and_cross_term_bounds_4]⟩
    · exact ⟨0, 2, 1, 3, by decide, by decide, by decide, by decide, by decide, by decide,
        by linear_combination hsum, by simp [cross_pair_norm, good_tuple_drop, pp_permutation_equivariance_directional_valuation_and_cross_term_bounds_4, Equiv.swap_apply_def]⟩
    · exact ⟨0, 3, 2, 1, by decide, by decide, by decide, by decide, by decide, by decide,
        by linear_combination hsum, by simp [cross_pair_norm, good_tuple_drop, pp_permutation_equivariance_directional_valuation_and_cross_term_bounds_4, Equiv.swap_apply_def]⟩
  rw [hT]
  have term_kkkmqk := pp_min_val_pair_max_bound u hu S η hS d h k l m n exists_compatible_beta final_assembly_result main_result_q_submodule_and_formal_series hlm hln hmn hs
  unfold pair_sup
  refine Finset.sup_le fun c _ => ?_
  obtain ⟨x, y⟩ := c
  by_cases hxy : x = y
  · subst hxy
    rw [pp_diagonal_zero_directional_valuation_and_cross_term_bounds_3 D u hu]
    exact zero_le
  by_cases hf : S.base_valuation (u x) = norm_sup S.base_valuation u ∧ S.base_valuation (u y) = norm_sup S.base_valuation u
  · exact term_kkkmqk x y hxy hf.1 hf.2
  · obtain ⟨x', y', x_ne_y, hx', hy', hlt⟩ := pp_non_min_val_dominated u hu S η hS d x y hxy hf
    exact hlt.le.trans (term_kkkmqk x' y' x_ne_y hx' hy')

end main_theorem

open main_theorem in
theorem main_theorem : loc_implies_degenerate_case_sub_and_flat := by
  intro hL K F _ _ _ _ _ D u sub_equiv_inductive_4 S q0 q hB hF0 hF h_last_component_3 morphism_evaluation_at_points hO
  have h_pow_le_pow_6 : S.base_valuation 2 < 1 := by simpa using S.small
  have left_kernel_of_one_minus_eps := swapped_tuple_bound hL D u sub_equiv_inductive_4 S.base_valuation S.δ0 q0 h_pow_le_pow_6 S.alpha_idempotent_on_projection hF0 S.valuation_int_zero h_last_component_3 morphism_evaluation_at_points hO
  obtain ⟨η, hS⟩ : ∃ η, valid_index_config D S.base_valuation u η := by
    by_cases term_kkkmqk : ∀ k, S.base_valuation (u k) = norm_sup S.base_valuation u
    · exact existence_of_eta_under_valuation_conditions hL D u sub_equiv_inductive_4 S.base_valuation S.δ0 q0 h_pow_le_pow_6 S.alpha_idempotent_on_projection hF0 S.valuation_int_zero h_last_component_3 morphism_evaluation_at_points hO left_kernel_of_one_minus_eps term_kkkmqk
    · exact existence_of_eta_directional_valuation_and_cross_term_bounds hL D u sub_equiv_inductive_4 S.base_valuation S.δ0 q0 h_pow_le_pow_6 S.alpha_idempotent_on_projection hF0 S.valuation_int_zero h_last_component_3 morphism_evaluation_at_points hO left_kernel_of_one_minus_eps term_kkkmqk
  have aeval_homogeneous_scaling_span_integrality_transcendence := structured_solution_property hL D u sub_equiv_inductive_4 S q0 q hB hF0 hF h_last_component_3 morphism_evaluation_at_points η hS left_kernel_of_one_minus_eps
  have complex_sign_to_zmod2 : ∀ m : Fin 4, m ≠ 0 → S.base_valuation (field_element_weighted_product u η m) = total_rank_sum D S.base_valuation S.δ0 u :=
    fun m hm => valuation_of_equals_threshold D u sub_equiv_inductive_4 S.base_valuation S.δ0 η hS morphism_evaluation_at_points left_kernel_of_one_minus_eps m hm
  have r_nonneg : total_rank_sum D S.base_valuation S.δ0 u ≠ 0 := (hL.2.1 K F D u sub_equiv_inductive_4 S.base_valuation S.δ0 q0 h_pow_le_pow_6 S.alpha_idempotent_on_projection hF0).1
  have hg0 : ∀ m : Fin 4, m ≠ 0 → field_element_weighted_product u η m ≠ 0 := fun m hm h =>
    r_nonneg (by rw [← complex_sign_to_zmod2 m hm, h, map_zero])
  have hη : η ≠ 0 := fun h => hg0 1 (by decide) (by simp [field_element_weighted_product, h])
  have hR : ∀ d, total_rank_sum D (S.w d) (S.δ d) u ≠ 0 := fun d =>
    (hL.2.1 K F D u sub_equiv_inductive_4 (S.w d) (S.δ d) (q d) (derivative_component_bound S d) (S.ap d) (hF d)).1
  have hC : ∀ d, log_cubed_bound (total_rank_sum D (S.w d) (S.δ d) u) = log_cubed_bound (total_rank_sum D S.base_valuation S.δ0 u) :=
    hL.2.2.1 K F D u sub_equiv_inductive_4 S q0 q hB hF0 hF
  have hgV : ∀ m : Fin 4, m ≠ 0 → ∀ w : Valuation F Γ, w (field_element_weighted_product u η m) ≤ V w u η := by
    intro m hm w
    have hmax : w (u 0 + u m) ≤ max (w (u 0 + u 1)) (max (w (u 0 + u 2)) (w (u 0 + u 3))) := by
      fin_cases m
      · exact absurd rfl hm
      · exact le_max_left _ _
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    simp only [field_element_weighted_product, V, map_mul, map_pow]
    exact mul_le_mul' le_rfl (pow_le_pow_left' hmax 14)
  have hV : ∀ d, V (S.w d) u η ≤ total_rank_sum D (S.w d) (S.δ d) u := by
    intro d
    by_cases hz : exists_small_pair D (S.w d) u
    · obtain ⟨i, hi⟩ := hz
      obtain ⟨reindexed_set, hS', h_smooth_frac, hep⟩ := reindexing_preserves_all_conditions D S q u η i sub_equiv_inductive_4 hS aeval_homogeneous_scaling_span_integrality_transcendence
      have h_poly_range_eq_6 := (hep (S.w d)).1
      have hsym := hL.2.1 K F D u sub_equiv_inductive_4 (S.w d) (S.δ d) (q d) (derivative_component_bound S d) (S.ap d) (hF d)
      have tau_is_symm :=
        hL.2.1 K F D (good_tuple_drop i u) reindexed_set (S.w d) (S.δ d) (q d) (derivative_component_bound S d) (S.ap d) (hF d)
      have hn : cross_pair_norm D (S.w d) (good_tuple_drop i u) < pair_sup D (S.w d) (good_tuple_drop i u) := by rw [h_poly_range_eq_6]; exact hi
      have h_matrix_eq : total_rank_sum D (S.w d) (S.δ d) u = key_bound D (S.w d) (S.δ d) (good_tuple_drop i u) := by
        rw [← hsym.2.1 (Equiv.swap 1 i.succ)]
        exact tau_is_symm.2.2 hn
      rw [h_matrix_eq, ← (hep (S.w d)).2]
      by_cases hN : witt_congruence_pair D (S.w d) (good_tuple_drop i u)
      · exact valuation_V_bound_from_direction (good_tuple_drop i u) reindexed_set S η hS' d hN
          (valuation_bound_via_loc hL D (good_tuple_drop i u) reindexed_set S q hF η hS' h_smooth_frac d hN)
      · exact derivation_valuation_bound_directional_valuation_and_cross_term_bounds (good_tuple_drop i u) reindexed_set S η hS' d hn hN
    · refine (derivation_weight_bound u sub_equiv_inductive_4 S η hS d).trans ?_
      unfold total_rank_sum
      rw [dif_neg hz]
      exact pow_le_pow_left' (le_max_left _ _) 14
  have hle : ∀ m : Fin 4, m ≠ 0 → ∀ d, S.w d (field_element_weighted_product u η m) ≤ total_rank_sum D (S.w d) (S.δ d) u :=
    fun m hm d => (hgV m hm _).trans (hV d)
  have eventually_near_zero_2 : ∀ m : Fin 4, m ≠ 0 → ∀ d, ratio_mod_p u S d ≤ valuation_int_part (S.w d (field_element_weighted_product u η m)) :=
    fun m hm d => valuation_bound_under_log_condition u S d _ (hg0 m hm) (hR d) (by rw [S.size, complex_sign_to_zmod2 m hm, hC])
      (hle m hm d)
  refine ⟨sub_valuation_criterion u S (field_element_weighted_product u η 1) (eventually_near_zero_2 1 (by decide)), fun homogeneous_lift_valuation_coefficient_matrix_encoding => ?_⟩
  have specialized_chart_implication : ∀ m : Fin 4, m ≠ 0 → ∀ d, valuation_int_part (S.w d (field_element_weighted_product u η m)) = 0 := by
    intro m hm
    refine zero_valuation_int_part_algebraic_laws S _ fun d => ?_
    have := eventually_near_zero_2 m hm d
    rwa [homogeneous_lift_valuation_coefficient_matrix_encoding d] at this
  have heqR : ∀ m : Fin 4, m ≠ 0 → ∀ d, S.w d (field_element_weighted_product u η m) = total_rank_sum D (S.w d) (S.δ d) u := by
    intro m hm d
    refine le_antisymm (hle m hm d) ?_
    rw [gamma_order_anti_lex (hR d) (by simpa using hg0 m hm)]
    refine Or.inr ⟨by rw [S.size, complex_sign_to_zmod2 m hm, hC], ?_⟩
    rw [specialized_chart_implication m hm d]
    exact (homogeneous_lift_valuation_coefficient_matrix_encoding d).ge
  have local_hypothesis : ∀ d i j k l, i ≠ j → k ≠ l → S.w d (u i + u j) = S.w d (u k + u l) := fun d =>
    uniform_valuation_of_pairwise_sums (S.w d) u η sub_equiv_inductive_4.eq hη sub_equiv_inductive_4.off fun m hm =>
      le_antisymm (hgV m hm _) ((hV d).trans (heqR m hm d).ge)
  exact ⟨fun d => pp_nondegenerate_negation u sub_equiv_inductive_4 S η hS d (local_hypothesis d), fun _ => local_hypothesis⟩

end bounded_height_framework.valuation_dichotomy_main
