import Proofs.valuation_geometric_conditions

noncomputable section

namespace bounded_height_framework.valuation_geometric_conditions

open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework bounded_height_framework.valuation_dichotomy_main
open Equiv

namespace lex_gamma_valuation_homomorphism

structure Loc {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (t : F) : Prop where
  t0 : t ≠ 0
  lt : v t < 1
  D1 : ∀ g, v (D g) ≤ v g * (v t)⁻¹
  norm_quotient_bound : ∀ g, v g ≤ 1 → v (D g) ≤ 1
  δle : ∀ g, v (δ g) ≤ v g
  subfield_x : ∀ c : K, c ≠ 0 → v (algebraMap K F c) = 1

end lex_gamma_valuation_homomorphism

namespace lex_gamma_valuation_homomorphism

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

def mk (p : ℝ × ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex p) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem real_part_mk (p : ℝ × ℤ) : log_cubed_bound (mk p) = p.1 := by
  simp [log_cubed_bound, mk]

theorem int_part_mk (p : ℝ × ℤ) : valuation_int_part (mk p) = -p.2 := by
  simp [valuation_int_part, mk]

theorem mk_nonzero (p : ℝ × ℤ) : mk p ≠ 0 := WithZero.coe_ne_zero

theorem gamma_mk_mul_gamma_ordered_group_construction (p q : ℝ × ℤ) : mk p * mk q = mk (p + q) := by
  unfold mk; rw [← WithZero.coe_mul, ← ofAdd_add]; rfl

theorem inv_mk_2 (p : ℝ × ℤ) : (mk p)⁻¹ = mk (-p) := by
  unfold mk; rw [← WithZero.coe_inv, ← ofAdd_neg]; rfl

theorem mk_zero_zero_eq_one_value_group_mk_and_polynomial_valuation : mk 0 = 1 := by
  unfold mk; rfl

theorem eq_mk_of_ne_zero {a : Γ} (ha : a ≠ 0) : a = mk (log_cubed_bound a, -valuation_int_part a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  simp [mk, log_cubed_bound, valuation_int_part]

theorem mk_lt_mk_iff_gamma_order_cross_ratio (p q : ℝ × ℤ) : mk p < mk q ↔ toLex p < toLex q := by
  unfold mk
  rw [WithZero.coe_lt_coe]
  exact Multiplicative.ofAdd_lt

theorem zero_valuation_int_part_algebraic_laws : valuation_int_part (0 : Γ) = 0 := by simp [valuation_int_part]

theorem valuation_zero_lex_gamma_valuation_homomorphism : log_cubed_bound (0 : Γ) = 0 := by simp [log_cubed_bound]

theorem second_component_multiplicative {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : valuation_int_part (a * b) = valuation_int_part a + valuation_int_part b := by
  rw [eq_mk_of_ne_zero ha, eq_mk_of_ne_zero hb, gamma_mk_mul_gamma_ordered_group_construction]
  simp only [int_part_mk, Prod.snd_add]; ring

theorem first_component_multiplicative {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : log_cubed_bound (a * b) = log_cubed_bound a + log_cubed_bound b := by
  rw [eq_mk_of_ne_zero ha, eq_mk_of_ne_zero hb, gamma_mk_mul_gamma_ordered_group_construction]
  simp only [real_part_mk, Prod.fst_add]

theorem log_valuation_inv (a : Γ) : valuation_int_part a⁻¹ = -valuation_int_part a := by
  by_cases ha : a = 0
  · simp [ha, zero_valuation_int_part_algebraic_laws]
  · rw [eq_mk_of_ne_zero ha, inv_mk_2]
    simp only [int_part_mk, Prod.snd_neg]

theorem component_inv (a : Γ) : log_cubed_bound a⁻¹ = -log_cubed_bound a := by
  by_cases ha : a = 0
  · simp [ha, valuation_zero_lex_gamma_valuation_homomorphism]
  · rw [eq_mk_of_ne_zero ha, inv_mk_2]
    simp only [real_part_mk, Prod.fst_neg]

theorem one_valuation_int_part_algebraic_laws : valuation_int_part (1 : Γ) = 0 := by
  rw [← mk_zero_zero_eq_one_value_group_mk_and_polynomial_valuation, int_part_mk]; simp

theorem log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent : log_cubed_bound (1 : Γ) = 0 := by
  rw [← mk_zero_zero_eq_one_value_group_mk_and_polynomial_valuation, real_part_mk]; simp

theorem residue_pow (a : Γ) (n : ℕ) : valuation_int_part (a ^ n) = n * valuation_int_part a := by
  induction n with
  | zero => simp [one_valuation_int_part_algebraic_laws]
  | succ k ih =>
    by_cases ha : a = 0
    · simp [ha, zero_valuation_int_part_algebraic_laws]
    · rw [pow_succ, second_component_multiplicative (pow_ne_zero _ ha) ha, ih]; push_cast; ring

theorem valuation_pow_gamma_ordered_group_construction (a : Γ) (n : ℕ) : log_cubed_bound (a ^ n) = n * log_cubed_bound a := by
  induction n with
  | zero => simp [log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent]
  | succ k ih =>
    by_cases ha : a = 0
    · simp [ha, valuation_zero_lex_gamma_valuation_homomorphism]
    · rw [pow_succ, first_component_multiplicative (pow_ne_zero _ ha) ha, ih]; push_cast; ring

theorem valuation_order_hom_mul (a : Γ) (n : ℤ) : valuation_int_part (a ^ n) = n * valuation_int_part a := by
  cases n with
  | ofNat k => rw [Int.ofNat_eq_natCast, zpow_natCast, residue_pow]
  | negSucc k => rw [zpow_negSucc, log_valuation_inv, residue_pow, Int.negSucc_eq]; push_cast; ring

theorem valuation_group_hom_mul (a : Γ) (n : ℤ) : log_cubed_bound (a ^ n) = n * log_cubed_bound a := by
  cases n with
  | ofNat k => rw [Int.ofNat_eq_natCast, zpow_natCast, valuation_pow_gamma_ordered_group_construction]; push_cast; ring
  | negSucc k => rw [zpow_negSucc, component_inv, valuation_pow_gamma_ordered_group_construction, Int.negSucc_eq]; push_cast; ring

theorem valuation_div_ordered_group_valuation {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : valuation_int_part (a / b) = valuation_int_part a - valuation_int_part b := by
  rw [div_eq_mul_inv, second_component_multiplicative ha (inv_ne_zero hb), log_valuation_inv]; ring

theorem valuation_pair_injective_lex_gamma_valuation_homomorphism {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (hl : log_cubed_bound a = log_cubed_bound b) (ho : valuation_int_part a = valuation_int_part b) :
    a = b := by
  rw [eq_mk_of_ne_zero ha, eq_mk_of_ne_zero hb, hl, ho]

theorem lt_one_iff_log_val_pos {a : Γ} (ha : a ≠ 0) : a < 1 ↔ log_cubed_bound a < 0 ∨ (log_cubed_bound a = 0 ∧ 0 < valuation_int_part a) := by
  conv_lhs => rw [eq_mk_of_ne_zero ha, ← mk_zero_zero_eq_one_value_group_mk_and_polynomial_valuation, mk_lt_mk_iff_gamma_order_cross_ratio, Prod.Lex.toLex_lt_toLex]
  simp only [Prod.fst_zero, Prod.snd_zero]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, by omega⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, by omega⟩

theorem valuation_neg_group_hom_implies_lt_one {a : Γ} (ha : a ≠ 0) (h : log_cubed_bound a < 0) : a < 1 :=
  (lt_one_iff_log_val_pos ha).mpr (Or.inl h)

theorem val_neg_of_lt_one_zero_secondary {a : Γ} (ha : a ≠ 0) (h1 : a < 1) (h0 : valuation_int_part a = 0) : log_cubed_bound a < 0 := by
  rcases (lt_one_iff_log_val_pos ha).mp h1 with h | ⟨_, h2⟩
  · exact h
  · omega

theorem valuation_uniformizer_nonzero_and_lt_one {v : Valuation F Γ} (hP : ∀ g, log_cubed_bound (v g) = 0) {t : F} (ht : valuation_int_part (v t) = 1) :
    t ≠ 0 ∧ v t < 1 := by
  have t0 : t ≠ 0 := by
    rintro rfl; rw [map_zero, zero_valuation_int_part_algebraic_laws] at ht; exact absurd ht (by norm_num)
  refine ⟨t0, (lt_one_iff_log_val_pos ((Valuation.ne_zero_iff v).mpr t0)).mpr (Or.inr ⟨hP t, by omega⟩)⟩

theorem valuation_element_as_power_of_uniformizer {v : Valuation F Γ} (hP : ∀ g, log_cubed_bound (v g) = 0) {t : F} (ht : valuation_int_part (v t) = 1)
    {g : F} (hg : g ≠ 0) : v g = v t ^ valuation_int_part (v g) := by
  have t0 := (valuation_uniformizer_nonzero_and_lt_one hP ht).1
  refine valuation_pair_injective_lex_gamma_valuation_homomorphism ((Valuation.ne_zero_iff v).mpr hg)
    (zpow_ne_zero _ ((Valuation.ne_zero_iff v).mpr t0)) ?_ ?_
  · rw [valuation_group_hom_mul, hP, hP]; ring
  · rw [valuation_order_hom_mul, ht]; ring

theorem valuation_le_power_iff_order_le {v : Valuation F Γ} (hP : ∀ g, log_cubed_bound (v g) = 0) {t : F} (ht : valuation_int_part (v t) = 1)
    {g : F} (hg : g ≠ 0) (n : ℤ) : v g ≤ v t ^ n ↔ n ≤ valuation_int_part (v g) := by
  obtain ⟨t0, candidate_list⟩ := valuation_uniformizer_nonzero_and_lt_one hP ht
  have s_x_pow_two_eq_t_pow_n : 0 < v t := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr t0)
  conv_lhs => rw [valuation_element_as_power_of_uniformizer hP ht hg]
  exact zpow_le_zpow_iff_right_of_lt_one₀ s_x_pow_two_eq_t_pow_n candidate_list

theorem loc_condition_from_valuation_and_derivation {D : Derivation K F F} {v : Valuation F Γ} {δ : F → F} {t : F}
    (hP : theory_with_continuous_lub K v) (ht : valuation_int_part (v t) = 1)
    (hD : ∀ g, D g ≠ 0 → (0 ≤ valuation_int_part (v g) → 0 ≤ valuation_int_part (v (D g))) ∧
      -1 ≤ valuation_int_part (v (D g)) - valuation_int_part (v g))
    (hδ : ∀ g, v (δ g) ≤ v g) : Loc D v δ t := by
  obtain ⟨t0, candidate_list⟩ := valuation_uniformizer_nonzero_and_lt_one hP.1 ht
  have mk_indexed_function : v t ≠ 0 := (Valuation.ne_zero_iff v).mpr t0
  refine ⟨t0, candidate_list, fun g => ?_, fun g hg => ?_, hδ, fun c hc => ?_⟩
  · by_cases h_valuation_bound_7 : D g = 0
    · rw [h_valuation_bound_7, map_zero]; exact zero_le'
    have hg : g ≠ 0 := by rintro rfl; exact h_valuation_bound_7 (map_zero D)
    have h1 := (hD g h_valuation_bound_7).2
    have e : v g * (v t)⁻¹ = v t ^ (valuation_int_part (v g) - 1) := by
      conv_lhs => rw [valuation_element_as_power_of_uniformizer hP.1 ht hg]
      rw [zpow_sub₀ mk_indexed_function, zpow_one, div_eq_mul_inv]
    rw [e, valuation_le_power_iff_order_le hP.1 ht h_valuation_bound_7]; omega
  · by_cases h_valuation_bound_7 : D g = 0
    · rw [h_valuation_bound_7, map_zero]; exact zero_le'
    have hg0 : g ≠ 0 := by rintro rfl; exact h_valuation_bound_7 (map_zero D)
    have h0 : 0 ≤ valuation_int_part (v g) := by
      rw [← valuation_le_power_iff_order_le hP.1 ht hg0 0, zpow_zero]; exact hg
    have := (hD g h_valuation_bound_7).1 h0
    rw [← zpow_zero (v t), valuation_le_power_iff_order_le hP.1 ht h_valuation_bound_7]; exact this
  · have hc' : algebraMap K F c ≠ 0 := (map_ne_zero (algebraMap K F)).mpr hc
    rw [valuation_element_as_power_of_uniformizer hP.1 ht hc', hP.2 c, zpow_zero]

def triple_over_field (w v : Valuation F Γ) (g : F) : Prop := valuation_int_part (w g) = valuation_int_part (v g)

theorem triple_over_field.mul {w v : Valuation F Γ} {g h : F} (h1 : triple_over_field w v g) (h2 : triple_over_field w v h) :
    triple_over_field w v (g * h) := by
  unfold triple_over_field at *
  by_cases hg : g = 0
  · simp [hg]
  by_cases hh : h = 0
  · simp [hh]
  rw [map_mul, map_mul, second_component_multiplicative ((Valuation.ne_zero_iff w).mpr hg)
    ((Valuation.ne_zero_iff w).mpr hh),
    second_component_multiplicative ((Valuation.ne_zero_iff v).mpr hg) ((Valuation.ne_zero_iff v).mpr hh), h1, h2]

theorem triple_over_field.mem_inv_x {w v : Valuation F Γ} {g : F} (h1 : triple_over_field w v g) : triple_over_field w v g⁻¹ := by
  unfold triple_over_field at *
  rw [map_inv₀, map_inv₀, log_valuation_inv, log_valuation_inv, h1]

theorem triple_over_field.log_level_div {w v : Valuation F Γ} {g h : F} (h1 : triple_over_field w v g) (h2 : triple_over_field w v h) :
    triple_over_field w v (g / h) := by
  rw [div_eq_mul_inv]; exact h1.mul h2.mem_inv_x

theorem triple_over_field.pow {w v : Valuation F Γ} {g : F} (h1 : triple_over_field w v g) (n : ℕ) : triple_over_field w v (g ^ n) := by
  unfold triple_over_field at *
  rw [map_pow, map_pow, residue_pow, residue_pow, h1]

theorem triple_over_field.val_le_neg {w v : Valuation F Γ} {g : F} (h1 : triple_over_field w v g) : triple_over_field w v (-g) := by
  unfold triple_over_field at *
  rw [Valuation.map_neg, Valuation.map_neg]; exact h1

theorem triple_over_field.one_2 {w v : Valuation F Γ} : triple_over_field w v (1 : F) := by
  unfold triple_over_field; rw [map_one, map_one]

theorem triple_over_field.subfield_x {w v : Valuation F Γ} (hw : ∀ c : K, valuation_int_part (w (algebraMap K F c)) = 0)
    (boolean_component_weight : ∀ c : K, valuation_int_part (v (algebraMap K F c)) = 0) (c : K) : triple_over_field w v (algebraMap K F c) := by
  unfold triple_over_field; rw [hw c, boolean_component_weight c]

theorem triple_over_field.unit_of_nat {w v : Valuation F Γ} (hw : ∀ c : K, valuation_int_part (w (algebraMap K F c)) = 0)
    (boolean_component_weight : ∀ c : K, valuation_int_part (v (algebraMap K F c)) = 0) (n : ℕ) : triple_over_field w v (n : F) := by
  rw [← map_natCast (algebraMap K F) n]; exact triple_over_field.subfield_x hw boolean_component_weight _

theorem triple_over_field.equiv_valuation_of_nat {w v : Valuation F Γ} (hw : ∀ c : K, valuation_int_part (w (algebraMap K F c)) = 0)
    (boolean_component_weight : ∀ c : K, valuation_int_part (v (algebraMap K F c)) = 0) (n : ℕ) [n.AtLeastTwo] :
    triple_over_field w v (OfNat.ofNat n : F) := by
  rw [← map_ofNat (algebraMap K F) n]; exact triple_over_field.subfield_x hw boolean_component_weight _

theorem mem_in_closure {L : List F} {x : F} (hx : x ∈ L) {N : ℕ} (hN : 1 ≤ N) :
    x ∈ bounded_integer_span_derivation_valuation_complex N L := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
  refine ⟨fun j => if j = i then 1 else 0, fun j => ?_, ?_⟩
  · by_cases h : j = i <;> simp [h] <;> omega
  · rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ i) h

theorem quotient_in_span_set {L : List F} {x y : F} (hx : x ∈ L) (hy : y ∈ L) (hy0 : y ≠ 0) {N : ℕ}
    (hN : 1 ≤ N) : x / y ∈ bounded_integer_span_derivation_valuation_complex N L := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hy
  by_cases hij : i = j
  · subst hij
    exact ⟨fun _ => 0, fun _ => by simp, by simpa using hy0⟩
  refine ⟨fun k => if k = i then 1 else if k = j then -1 else 0, fun k => ?_, ?_⟩
  · have hN' : (1 : ℤ) ≤ N := by exact_mod_cast hN
    by_cases h1 : k = i <;> by_cases h2 : k = j <;> simp [h1, h2, Ne.symm hij] <;> omega
  · rw [Fintype.prod_eq_mul i j hij]
    · simp [Ne.symm hij, div_eq_mul_inv]
    · intro k hk; simp [hk.1, hk.2]

def candidate_set (D : Derivation K F F) (δ : F → F) (u : Fin 4 → F) : List F :=
  valuation_dichotomy_main.test_list D δ u ++ (Finset.univ : Finset (Perm (Fin 4))).toList.flatMap fun σ =>
    delta_ratio_over_lam D δ (u ∘ σ) :: sum_ratio_term D δ (u ∘ σ) :: [0, 1, 1 / 7, 1 / 8].flatMap fun c =>
      [elliptic_curve_x_map D (u ∘ σ) c, linear_expression D δ (u ∘ σ) c]

theorem value_group_eq_nth_powers (D : Derivation K F F) (δ : F → F) (u : Fin 4 → F) :
    def_set_F_extended D δ u = bounded_integer_span_derivation_valuation_complex 100 (candidate_set D δ u) := rfl

variable {D : Derivation K F F} {δ : F → F} {u : Fin 4 → F}

theorem candidate_mem_value_group {g : F} (hg : g ∈ candidate_set D δ u) : g ∈ def_set_F_extended D δ u := by
  rw [value_group_eq_nth_powers]; exact mem_in_closure hg (by norm_num)

theorem candidate_div_mem_value_group {x y : F} (hx : x ∈ candidate_set D δ u) (hy : y ∈ candidate_set D δ u) (hy0 : y ≠ 0) :
    x / y ∈ def_set_F_extended D δ u := by
  rw [value_group_eq_nth_powers]; exact quotient_in_span_set hx hy hy0 (by norm_num)

theorem tuple_component_mem_candidate (i : Fin 4) : u i ∈ candidate_set D δ u := by
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i, rfl⟩))))

theorem tuple_sum_mem_candidate (i j : Fin 4) : u i + u j ∈ candidate_set D δ u := by
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_append_left _
        (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩)))

theorem tuple_quotient_term_mem_candidate (i j : Fin 4) : derivative_ratio_valuation_dichotomy_main D (u i / u j) ∈ candidate_set D δ u := by
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_append_left _
        (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩)))

theorem perm_term_mem_candidate (σ : Perm (Fin 4)) {g : F}
    (hg : g ∈ delta_ratio_over_lam D δ (u ∘ σ) :: sum_ratio_term D δ (u ∘ σ) :: ([0, 1, 1 / 7, 1 / 8] : List F).flatMap
      fun c => [elliptic_curve_x_map D (u ∘ σ) c, linear_expression D δ (u ∘ σ) c]) : g ∈ candidate_set D δ u := by
  unfold candidate_set
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨⇑σ, ?_, hg⟩)
  simp

theorem perm_mem_candidate (σ : Perm (Fin 4)) : delta_ratio_over_lam D δ (u ∘ σ) ∈ candidate_set D δ u := perm_term_mem_candidate σ (by simp)

theorem perm_preserves_valuation_set (σ : Perm (Fin 4)) : sum_ratio_term D δ (u ∘ σ) ∈ candidate_set D δ u := perm_term_mem_candidate σ (by simp)

theorem perm_preserves_membership_lex_gamma_valuation_homomorphism_2 (σ : Perm (Fin 4)) {c : F} (hc : c = 0 ∨ c = 1 ∨ c = 1 / 7 ∨ c = 1 / 8) :
    elliptic_curve_x_map D (u ∘ σ) c ∈ candidate_set D δ u :=
  perm_term_mem_candidate σ (by rcases hc with rfl | rfl | rfl | rfl <;> simp)

theorem perm_preserves_membership_lex_gamma_valuation_homomorphism_3 (σ : Perm (Fin 4)) {c : F} (hc : c = 0 ∨ c = 1 ∨ c = 1 / 7 ∨ c = 1 / 8) :
    linear_expression D δ (u ∘ σ) c ∈ candidate_set D δ u :=
  perm_term_mem_candidate σ (by rcases hc with rfl | rfl | rfl | rfl <;> simp)

end

end lex_gamma_valuation_homomorphism


namespace lex_gamma_valuation_homomorphism

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
  {v : Valuation F Γ} {δ : F → F} {t : F}

theorem loc_valuation_positive_and_bounded (H : Loc D v δ t) : 0 < v t ∧ 1 ≤ (v t)⁻¹ := by
  have h0 : v t ≠ 0 := (Valuation.ne_zero_iff v).2 H.t0
  have hp : 0 < v t := lt_of_le_of_ne zero_le (Ne.symm h0)
  exact ⟨hp, (one_le_inv₀ hp).2 H.lt.le⟩

theorem valuation_mul_bound_lex_gamma_valuation_homomorphism {x y : F} {a b : Γ} (hx : v x ≤ a) (hy : v y ≤ b) : v (x * y) ≤ a * b := by
  rw [map_mul]; exact mul_le_mul' hx hy

theorem valuation_div_unit_eq {x y : F} (hy : v y = 1) : v (x / y) = v x := by
  rw [map_div₀, hy, div_one]

theorem valuation_div_t_bound {x : F} (hx : v x ≤ 1) : v (x / t) ≤ (v t)⁻¹ := by
  rw [map_div₀, div_eq_mul_inv]; exact mul_le_of_le_one_left' hx

theorem valuation_nat_cast_eq_one (H : Loc D v δ t) {n : ℕ} (hn : (n : F) ≠ 0) : v (n : F) = 1 := by
  have e : (n : F) = algebraMap K F (n : K) := (map_natCast (algebraMap K F) n).symm
  rw [e]
  exact H.subfield_x _ (fun h => hn (by rw [e, h, map_zero]))

theorem valuation_two_eq_one_lex_gamma_valuation_homomorphism [CharZero F] (H : Loc D v δ t) : v (2 : F) = 1 := by
  have h := valuation_nat_cast_eq_one H (n := 2) (by norm_num)
  simpa using h

theorem valuation_nonzero_bound (H : Loc D v δ t) {g : F} (hg : g ≠ 0) : v (derivative_ratio_valuation_dichotomy_main D g) ≤ (v t)⁻¹ := by
  have boolean_component_weight : v g ≠ 0 := (Valuation.ne_zero_iff v).2 hg
  unfold derivative_ratio_valuation_dichotomy_main
  rw [map_div₀, div_eq_mul_inv]
  calc v (D g) * (v g)⁻¹ ≤ v g * (v t)⁻¹ * (v g)⁻¹ := mul_le_mul' (H.D1 g) le_rfl
    _ = (v t)⁻¹ := by rw [mul_right_comm, mul_inv_cancel₀ boolean_component_weight, one_mul]

theorem valuation_unit_bound_lex_gamma_valuation_homomorphism_2 (H : Loc D v δ t) {g : F} (hg : v g = 1) : v (derivative_ratio_valuation_dichotomy_main D g) ≤ 1 := by
  unfold derivative_ratio_valuation_dichotomy_main; rw [map_div₀, hg, div_one]; exact H.norm_quotient_bound g hg.le

theorem valuation_delta_ratio_bound (H : Loc D v δ t) {g : F} (hg : g ≠ 0) : v (δ g / g) ≤ 1 := by
  have boolean_component_weight : v g ≠ 0 := (Valuation.ne_zero_iff v).2 hg
  rw [map_div₀, div_eq_mul_inv]
  calc v (δ g) * (v g)⁻¹ ≤ v g * (v g)⁻¹ := mul_le_mul' (H.δle g) le_rfl
    _ = 1 := mul_inv_cancel₀ boolean_component_weight

theorem symbol_expansion_formula_lex_gamma_valuation_homomorphism {g G : F} (hg : g ≠ 0) (hG : G ≠ 0) :
    symbol D δ g G = δ g / g * derivative_ratio_valuation_dichotomy_main D G - δ G / G * derivative_ratio_valuation_dichotomy_main D g := by
  unfold symbol derivative_ratio_valuation_dichotomy_main; field_simp

theorem valuation_bound_lex_gamma_valuation_homomorphism_2 [CharZero F] (H : Loc D v δ t) (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0)
    (hl : v (lam D b) = 1) (B : Γ) (hB : 1 ≤ B) (hom : v (derivative_ratio_valuation_dichotomy_main D (b 0 / b 1)) ≤ B) :
    v (delta_ratio_over_lam D δ b) ≤ B := by
  have hg : b 0 / b 1 ≠ 0 := div_ne_zero (hb 0) (hb 1)
  have hG : b 1 / b 3 ≠ 0 := div_ne_zero (hb 1) (hb 3)
  unfold delta_ratio_over_lam delta_symbol_half
  rw [valuation_div_unit_eq hl, valuation_div_unit_eq (valuation_two_eq_one_lex_gamma_valuation_homomorphism H), symbol_expansion_formula_lex_gamma_valuation_homomorphism hg hG]
  apply Valuation.map_sub_le
  · calc _ ≤ 1 * 1 := valuation_mul_bound_lex_gamma_valuation_homomorphism (valuation_delta_ratio_bound H hg) (show v (derivative_ratio_valuation_dichotomy_main D (b 1 / b 3)) ≤ 1 from le_of_eq hl)
      _ ≤ B := by rw [one_mul]; exact hB
  · calc _ ≤ 1 * B := valuation_mul_bound_lex_gamma_valuation_homomorphism (valuation_delta_ratio_bound H hG) hom
      _ = B := one_mul B

theorem valuation_strict_bound_lex_gamma_valuation_homomorphism (H : Loc D v δ t) (b : Fin 4 → F) (hl : v (lam D b) = 1)
    (htA : v (ratio_over_lam D b) ≤ (v t)⁻¹) (c : F) (hc : v c ≤ 1) :
    v (elliptic_curve_x_map D b c) ≤ (v t)⁻¹ * (v t)⁻¹ := by
  have hP := (loc_valuation_positive_and_bounded H).2
  unfold elliptic_curve_x_map
  apply Valuation.map_add_le
  apply Valuation.map_add_le
  · calc v (ratio_over_lam D b) ≤ (v t)⁻¹ * 1 := by rw [mul_one]; exact htA
      _ ≤ _ := mul_le_mul' le_rfl hP
  · rw [valuation_div_unit_eq hl]
    calc v (D (ratio_over_lam D b)) ≤ v (ratio_over_lam D b) * (v t)⁻¹ := H.D1 _
      _ ≤ _ := mul_le_mul' htA le_rfl
  · calc _ ≤ 1 * ((v t)⁻¹ * (v t)⁻¹) :=
        valuation_mul_bound_lex_gamma_valuation_homomorphism hc (by rw [map_pow, sq]; exact mul_le_mul' htA htA)
      _ = _ := one_mul _

theorem valuation_unit_bound_lex_gamma_valuation_homomorphism_3 (H : Loc D v δ t) (b : Fin 4 → F) (hl : v (lam D b) = 1)
    (htA : v (ratio_over_lam D b) ≤ 1) (c : F) (hc : v c ≤ 1) : v (elliptic_curve_x_map D b c) ≤ 1 := by
  unfold elliptic_curve_x_map
  apply Valuation.map_add_le
  apply Valuation.map_add_le
  · exact htA
  · rw [valuation_div_unit_eq hl]; exact H.norm_quotient_bound _ htA
  · rw [map_mul, map_pow]; exact mul_le_one' hc (pow_le_one' htA 2)

theorem expr_expansion [CharZero F] (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) (hl : lam D b ≠ 0) (c : F) :
    linear_expression D δ b c = δ (ratio_over_lam D b) - δ (b 1 / b 3) / (b 1 / b 3) * (elliptic_curve_x_map D b c - ratio_over_lam D b) +
      c * ratio_over_lam D b * (δ (b 0 / b 1) / (b 0 / b 1)) := by
  have hg : b 0 / b 1 ≠ 0 := div_ne_zero (hb 0) (hb 1)
  have hG : b 1 / b 3 ≠ 0 := div_ne_zero (hb 1) (hb 3)
  have corollary_Q := hb 0
  have hb1 := hb 1
  have h_growth_bound_5 := hb 3
  have e1 : derivative_ratio_valuation_dichotomy_main D (b 1 / b 3) = lam D b := rfl
  have e2 : derivative_ratio_valuation_dichotomy_main D (b 0 / b 1) = ratio_over_lam D b * lam D b := by
    show derivative_ratio_valuation_dichotomy_main D (b 0 / b 1) = derivative_ratio_valuation_dichotomy_main D (b 0 / b 1) / lam D b * lam D b
    field_simp
  unfold linear_expression elliptic_curve_x_map delta_ratio_over_lam delta_symbol_half
  rw [symbol_expansion_formula_lex_gamma_valuation_homomorphism hg hG, e1, e2]
  generalize δ (ratio_over_lam D b) = matrix_modular_reduction_p_adic
  generalize D (ratio_over_lam D b) = valuation_dependent_determinant
  generalize ratio_over_lam D b = T
  field_simp
  ring

theorem valuation_bound_lex_gamma_valuation_homomorphism_3 [CharZero F] (H : Loc D v δ t) (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0)
    (hl : v (lam D b) = 1) (B : Γ) (_hB : 1 ≤ B) (htA : v (ratio_over_lam D b) ≤ B) (c : F)
    (hc : v c ≤ 1) : v (linear_expression D δ b c) ≤ max (v (elliptic_curve_x_map D b c)) B := by
  have h_last_bound : lam D b ≠ 0 := (Valuation.ne_zero_iff v).1 (by rw [hl]; exact one_ne_zero)
  have hg : b 0 / b 1 ≠ 0 := div_ne_zero (hb 0) (hb 1)
  have hG : b 1 / b 3 ≠ 0 := div_ne_zero (hb 1) (hb 3)
  rw [expr_expansion b hb h_last_bound c]
  apply Valuation.map_add_le
  apply Valuation.map_sub_le
  · exact ((H.δle _).trans htA).trans (le_max_right _ _)
  · calc _ ≤ 1 * max (v (elliptic_curve_x_map D b c)) B :=
        valuation_mul_bound_lex_gamma_valuation_homomorphism (valuation_delta_ratio_bound H hG) (Valuation.map_sub_le v (le_max_left _ _) (htA.trans (le_max_right _ _)))
      _ = _ := one_mul _
  · calc _ ≤ 1 * B * 1 := valuation_mul_bound_lex_gamma_valuation_homomorphism (valuation_mul_bound_lex_gamma_valuation_homomorphism hc htA) (valuation_delta_ratio_bound H hg)
      _ ≤ _ := by rw [one_mul, mul_one]; exact le_max_right _ _

theorem valuation_bound_inverse_m [CharZero F] (H : Loc D v δ t) (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) (m : ℕ)
    (hm0 : 0 < m) (hm : v (b 0 / b 1) = v t ^ m) (hl : v (lam D b) = 1) :
    v (elliptic_curve_x_map D b ((m : F)⁻¹)) ≤ (v t)⁻¹ := by
  obtain ⟨hp, hP⟩ := loc_valuation_positive_and_bounded H
  have hg : b 0 / b 1 ≠ 0 := div_ne_zero (hb 0) (hb 1)
  have height_of_finite_family_nonneg := H.t0
  have isderm_implies_homogeneity : (m : F) ≠ 0 := Nat.cast_ne_zero.2 hm0.ne'
  have h_last_bound : lam D b ≠ 0 := (Valuation.ne_zero_iff v).1 (by rw [hl]; exact one_ne_zero)
  obtain ⟨h, hh⟩ : ∃ h, h = b 0 / b 1 / t ^ m := ⟨_, rfl⟩
  have h_tensor_table_evaluate : v h = 1 := by
    rw [hh, map_div₀, hm, map_pow, div_self (pow_ne_zero _ hp.ne')]
  have h0 : h ≠ 0 := (Valuation.ne_zero_iff v).1 (by rw [h_tensor_table_evaluate]; exact one_ne_zero)
  have h_ratio_eq_3 : b 0 / b 1 = t ^ m * h := by
    rw [hh]; field_simp
  obtain ⟨β, hβ⟩ : ∃ β, β = D h / h := ⟨_, rfl⟩
  have hO : derivative_ratio_valuation_dichotomy_main D (b 0 / b 1) = m * D t / t + β := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [hβ]
    unfold derivative_ratio_valuation_dichotomy_main
    rw [h_ratio_eq_3, Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    push_cast
    field_simp
    ring
  have closed_under_d : D (derivative_ratio_valuation_dichotomy_main D (b 0 / b 1)) = m * D (D t) / t - m * D t ^ 2 / t ^ 2 + D β := by
    rw [hO, map_add D, Derivation.leibniz_div, Derivation.leibniz, Derivation.map_natCast]
    simp only [smul_eq_mul, mul_zero, add_zero]
    field_simp
  have coeff_complex_height_bound : elliptic_curve_x_map D b ((m : F)⁻¹) = (m * D t / t + β) / lam D b -
      (m * D t / t + β) * D (lam D b) / lam D b ^ 3 +
      (m * D (D t) / t + 2 * D t * β / t + D β + β ^ 2 / m) / lam D b ^ 2 := by
    have htA : ratio_over_lam D b = derivative_ratio_valuation_dichotomy_main D (b 0 / b 1) / lam D b := rfl
    unfold elliptic_curve_x_map
    rw [htA, Derivation.leibniz_div, closed_under_d, hO]
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [coeff_complex_height_bound]
  have h_diff_det : v (D t) ≤ 1 := H.norm_quotient_bound t H.lt.le
  have h_norm_quotient_bound : v (D (D t)) ≤ 1 := H.norm_quotient_bound _ h_diff_det
  have one_le_exp_beta : v β ≤ 1 := by rw [hβ, map_div₀, h_tensor_table_evaluate, div_one]; exact H.norm_quotient_bound h h_tensor_table_evaluate.le
  have h_valuation_bound_14 : v (D β) ≤ 1 := H.norm_quotient_bound _ one_le_exp_beta
  have hvm : v (m : F) = 1 := valuation_nat_cast_eq_one H isderm_implies_homogeneity
  have h_comap_over : v (m * D t / t + β) ≤ (v t)⁻¹ := by rw [← hO]; exact valuation_nonzero_bound H hg
  have h_analytic_2 : v (D (lam D b)) ≤ 1 := H.norm_quotient_bound _ hl.le
  have h_witness_21 : v (lam D b ^ 3) = 1 := by rw [map_pow, hl, one_pow]
  have linear_le_tower : v (lam D b ^ 2) = 1 := by rw [map_pow, hl, one_pow]
  apply Valuation.map_add_le
  apply Valuation.map_sub_le
  · rw [valuation_div_unit_eq hl]; exact h_comap_over
  · rw [valuation_div_unit_eq h_witness_21]
    calc _ ≤ (v t)⁻¹ * 1 := valuation_mul_bound_lex_gamma_valuation_homomorphism h_comap_over h_analytic_2
      _ = _ := mul_one _
  · rw [valuation_div_unit_eq linear_le_tower]
    apply Valuation.map_add_le
    apply Valuation.map_add_le
    apply Valuation.map_add_le
    · apply valuation_div_t_bound
      calc _ ≤ 1 * 1 := valuation_mul_bound_lex_gamma_valuation_homomorphism hvm.le h_norm_quotient_bound
        _ = 1 := one_mul 1
    · apply valuation_div_t_bound
      calc _ ≤ 1 * 1 * 1 := valuation_mul_bound_lex_gamma_valuation_homomorphism (valuation_mul_bound_lex_gamma_valuation_homomorphism (valuation_two_eq_one_lex_gamma_valuation_homomorphism H).le h_diff_det) one_le_exp_beta
        _ = 1 := by rw [one_mul, one_mul]
    · exact h_valuation_bound_14.trans hP
    · rw [map_div₀, hvm, div_one, map_pow]; exact (pow_le_one' one_le_exp_beta 2).trans hP

theorem combined_valuation_bounds_lex_gamma_valuation_homomorphism [CharZero F] (H : Loc D v δ t) (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) (m : ℕ)
    (hm : v (b 0 / b 1) = v t ^ m) (h_extra_8 : v (b 1 / b 3) = 1) (hl : v (lam D b) = 1) :
    v (ratio_over_lam D b) ≤ (v t)⁻¹ ∧ v (delta_ratio_over_lam D δ b) ≤ (v t)⁻¹ ∧
    (∀ c : F, v c ≤ 1 → v (elliptic_curve_x_map D b c) ≤ (v t ^ 2)⁻¹) ∧
    (∀ c : F, v c ≤ 1 → v (linear_expression D δ b c) ≤ max (v (elliptic_curve_x_map D b c)) (v t)⁻¹) ∧
    (m = 0 → v (ratio_over_lam D b) ≤ 1 ∧ v (delta_ratio_over_lam D δ b) ≤ 1 ∧
      ∀ c : F, v c ≤ 1 → v (elliptic_curve_x_map D b c) ≤ 1 ∧ v (linear_expression D δ b c) ≤ 1) ∧
    (0 < m → v (elliptic_curve_x_map D b ((m : F)⁻¹)) ≤ (v t)⁻¹) := by
  obtain ⟨hp, hP⟩ := loc_valuation_positive_and_bounded H
  have hg : b 0 / b 1 ≠ 0 := div_ne_zero (hb 0) (hb 1)
  have htA : v (ratio_over_lam D b) ≤ (v t)⁻¹ := by
    show v (derivative_ratio_valuation_dichotomy_main D (b 0 / b 1) / lam D b) ≤ _
    rw [valuation_div_unit_eq hl]; exact valuation_nonzero_bound H hg
  refine ⟨htA, valuation_bound_lex_gamma_valuation_homomorphism_2 H b hb hl _ hP (valuation_nonzero_bound H hg), fun c hc => ?_,
    fun c hc => valuation_bound_lex_gamma_valuation_homomorphism_3 H b hb hl _ hP htA c hc, fun h0 => ?_,
    fun hm0 => valuation_bound_inverse_m H b hb m hm0 hm hl⟩
  · rw [← inv_pow, sq]; exact valuation_strict_bound_lex_gamma_valuation_homomorphism H b hl htA c hc
  · have hm1 : v (b 0 / b 1) = 1 := by rw [hm, h0, pow_zero]
    have hom : v (derivative_ratio_valuation_dichotomy_main D (b 0 / b 1)) ≤ 1 := valuation_unit_bound_lex_gamma_valuation_homomorphism_2 H hm1
    have v_exp_map_bound : v (ratio_over_lam D b) ≤ 1 := by
      show v (derivative_ratio_valuation_dichotomy_main D (b 0 / b 1) / lam D b) ≤ _
      rw [valuation_div_unit_eq hl]; exact hom
    refine ⟨v_exp_map_bound, valuation_bound_lex_gamma_valuation_homomorphism_2 H b hb hl 1 le_rfl hom, fun c hc => ⟨valuation_unit_bound_lex_gamma_valuation_homomorphism_3 H b hl v_exp_map_bound c hc, ?_⟩⟩
    exact (valuation_bound_lex_gamma_valuation_homomorphism_3 H b hb hl 1 le_rfl v_exp_map_bound c hc).trans (max_le (valuation_unit_bound_lex_gamma_valuation_homomorphism_3 H b hl v_exp_map_bound c hc) le_rfl)

end

end lex_gamma_valuation_homomorphism

namespace lex_gamma_valuation_homomorphism

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem valuation_above_m0 {a : Γ} (h : a ≠ 0) : 0 < a := lt_of_le_of_ne zero_le' (Ne.symm h)

theorem log_valuation_mul (v : Valuation F Γ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    valuation_int_part (v (x * y)) = valuation_int_part (v x) + valuation_int_part (v y) := by
  rw [map_mul]; exact second_component_multiplicative ((Valuation.ne_zero_iff v).2 hx) ((Valuation.ne_zero_iff v).2 hy)

theorem log_valuation_div (v : Valuation F Γ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    valuation_int_part (v (x / y)) = valuation_int_part (v x) - valuation_int_part (v y) := by
  rw [map_div₀]; exact valuation_div_ordered_group_valuation ((Valuation.ne_zero_iff v).2 hx) ((Valuation.ne_zero_iff v).2 hy)

theorem log_valuation_pow_lex_gamma_valuation_homomorphism (v : Valuation F Γ) (x : F) (n : ℕ) : valuation_int_part (v (x ^ n)) = n * valuation_int_part (v x) := by
  rw [map_pow]; exact residue_pow _ n


def combined_param : Perm (Fin 4) := swap 0 2 * swap 1 3

theorem as_composition (f : Fin 4 → F) : swap_last_two f = f ∘ combined_param := by
  funext i; fin_cases i <;> rfl

theorem swap_involution_valuation_group_fundamental (f : Fin 4 → F) : swap_last_two (swap_last_two f) = f := by
  funext i; fin_cases i <;> rfl

theorem perm_composition (u : Fin 4 → F) (τ : Perm (Fin 4)) : swap_last_two (u ∘ τ) = u ∘ ⇑(τ * combined_param) := by
  rw [as_composition, Perm.coe_mul]; rfl

theorem max_valuation_upper_bound (w : Valuation F Γ) (f : Fin 4 → F) (i : Fin 4) : w (f i) ≤ norm_sup w f :=
  Finset.le_sup (f := fun j => w (f j)) (Finset.mem_univ i)

theorem max_valuation_attained_lex_gamma_valuation_homomorphism (w : Valuation F Γ) (f : Fin 4 → F) : ∃ i, norm_sup w f = w (f i) := by
  obtain ⟨i, -, h⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun j => w (f j))
  exact ⟨i, h⟩

theorem max_valuation_permutation_invariance (w : Valuation F Γ) (f : Fin 4 → F) (τ : Perm (Fin 4)) :
    norm_sup w (f ∘ τ) = norm_sup w f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => max_valuation_upper_bound w f (τ i)
  · refine Finset.sup_le fun i _ => ?_
    have := max_valuation_upper_bound w (f ∘ τ) (τ.symm i)
    simpa using this

theorem max_valuation_from_pairs {w : Valuation F Γ} {b : Fin 4 → F} (height_zero_one_bound : w (b 0) ≤ w (b 1))
    (h23 : w (b 2) ≤ w (b 3)) : norm_sup w b = w (b 1) ∨ norm_sup w b = w (b 3) := by
  obtain ⟨i, hi⟩ := max_valuation_attained_lex_gamma_valuation_homomorphism w b
  match i, hi with
  | 0, hi => exact Or.inl (le_antisymm (hi.trans_le height_zero_one_bound) (max_valuation_upper_bound w b 1))
  | 1, hi => exact Or.inl hi
  | 2, hi => exact Or.inr (le_antisymm (hi.trans_le h23) (max_valuation_upper_bound w b 3))
  | 3, hi => exact Or.inr hi

theorem valuation_of_inverse_neg {g : F} (hg : g ≠ 0) : derivative_ratio_valuation_dichotomy_main D g⁻¹ = -derivative_ratio_valuation_dichotomy_main D g := by
  simp only [derivative_ratio_valuation_dichotomy_main, Derivation.leibniz_inv, smul_eq_mul]
  field_simp

structure weighted_family (D : Derivation K F F) (w v : Valuation F Γ) (δ : F → F) (t : F)
    (u : Fin 4 → F) : Prop where
  loc : Loc D v δ t
  pair_zmod_lift : ∀ g, log_cubed_bound (v g) = 0
  witt_vector_iterated_verschiebung : valuation_int_part (v t) = 1
  tr : ∀ g ∈ def_set_F_extended D δ u, valuation_int_part (w g) = valuation_int_part (v g) ∧ (w g ≤ 1 → v g ≤ 1)
  omega_matrix_def : ∀ c : K, valuation_int_part (w (algebraMap K F c)) = 0
  pi_coding : ∀ c : K, valuation_int_part (v (algebraMap K F c)) = 0
  weight_two_lt_one_implies_seven_and_six_seven : w 7 = 1
  ne : ∀ i, u i ≠ 0
  off : ∀ i j, i ≠ j → u i + u j ≠ 0
  mk_valuation_data_entropy_decomposition_determinant : ∀ i, valuation_int_part (v (u i)) - valuation_int_part (norm_sup v u) = 0 ∨ 7 ≤ valuation_int_part (v (u i)) - valuation_int_part (norm_sup v u)

section
variable [CharZero F] {w v : Valuation F Γ} {δ : F → F} {t : F} {u : Fin 4 → F}

theorem weighted_family.w_le_v_on_span (E : weighted_family D w v δ t u) {g : F} (hg : g ∈ candidate_set D δ u) : triple_over_field w v g :=
  (E.tr g (candidate_mem_value_group hg)).1

theorem weighted_family.w_le_v_on_naturals (E : weighted_family D w v δ t u) (n : ℕ) : triple_over_field w v (n : F) := by
  have := triple_over_field.subfield_x E.omega_matrix_def E.pi_coding (n : K); simpa using this

theorem weighted_family.valuation_power_bound_iff (E : weighted_family D w v δ t u) {x : F} (n : ℤ) :
    v x ≤ v t ^ n ↔ (x ≠ 0 → n ≤ valuation_int_part (v x)) := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [valuation_le_power_iff_order_le E.pair_zmod_lift E.witt_vector_iterated_verschiebung hx]; exact ⟨fun h _ => h, fun h => h hx⟩

theorem weighted_family.valuation_le_one_implies_nonneg_order (E : weighted_family D w v δ t u) {x : F} (h : v x ≤ 1) (hx : x ≠ 0) : 0 ≤ valuation_int_part (v x) :=
  (E.valuation_power_bound_iff 0).1 (by rwa [zpow_zero]) hx

theorem weighted_family.valuation_le_inv_t_implies_order_ge_neg_one (E : weighted_family D w v δ t u) {x : F} (h : v x ≤ (v t)⁻¹) (hx : x ≠ 0) :
    -1 ≤ valuation_int_part (v x) :=
  (E.valuation_power_bound_iff (-1)).1 (by rwa [zpow_neg_one]) hx

theorem weighted_family.valuation_le_inv_t_sq_implies_order_ge_neg_two (E : weighted_family D w v δ t u) {x : F} (h : v x ≤ (v t ^ 2)⁻¹) (hx : x ≠ 0) :
    -2 ≤ valuation_int_part (v x) :=
  (E.valuation_power_bound_iff (-2)).1 (by simpa [zpow_neg] using h) hx

theorem weighted_family.inv_fun_decode (E : weighted_family D w v δ t u) {n : ℕ} (hn : n ≠ 0) : v (n : F) = 1 := by
  have ho : valuation_int_part (v (n : F)) = 0 := by have := E.pi_coding (n : K); simpa using this
  rw [valuation_element_as_power_of_uniformizer E.pair_zmod_lift E.witt_vector_iterated_verschiebung (Nat.cast_ne_zero.2 hn), ho, zpow_zero]

theorem weighted_family.interval_index_set (E : weighted_family D w v δ t u) {x y : F} (hx : x ∈ candidate_set D δ u) (hy : y ∈ candidate_set D δ u)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (h : valuation_int_part (v y) < valuation_int_part (v x)) : w x < w y := by
  by_contra hc
  simp only [not_lt] at hc
  have h1 : w (y / x) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (valuation_above_m0 ((Valuation.ne_zero_iff w).2 hx0))]; exact hc
  have h2 := (E.tr _ (candidate_div_mem_value_group hy hx hx0)).2 h1
  have h3 := E.valuation_le_one_implies_nonneg_order h2 (div_ne_zero hy0 hx0)
  rw [log_valuation_div v hy0 hx0] at h3
  omega

theorem weighted_family.v_order_le_from_w_le (E : weighted_family D w v δ t u) {x y : F} (hx : x ∈ candidate_set D δ u) (hy : y ∈ candidate_set D δ u)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (h : w x ≤ w y) : valuation_int_part (v y) ≤ valuation_int_part (v x) := by
  by_contra hc; simp only [not_le] at hc
  exact absurd h (not_le.2 (E.interval_index_set hy hx hy0 hx0 hc))

theorem weighted_family.w_order_nonneg_from_v (E : weighted_family D w v δ t u) {x : F} (hx : triple_over_field w v x)
    (h : x ≠ 0 → 0 ≤ valuation_int_part (v x)) : 0 ≤ valuation_int_part (w x) := by
  by_cases h0 : x = 0
  · rw [h0, map_zero, zero_valuation_int_part_algebraic_laws]
  · rw [show valuation_int_part (w x) = valuation_int_part (v x) from hx]; exact h h0

theorem weighted_family.w_sum_eq_larger_val (E : weighted_family D w v δ t u) {a c : F} (ha : triple_over_field w v a) (hc : triple_over_field w v c)
    (hac : triple_over_field w v (a + c)) (hlt : v a < v c) : w (a + c) = w c := by
  have ha' : valuation_int_part (w a) = valuation_int_part (v a) := ha
  have hc' : valuation_int_part (w c) = valuation_int_part (v c) := hc
  have a_le_c : valuation_int_part (w (a + c)) = valuation_int_part (v (a + c)) := hac
  by_cases ha0 : a = 0
  · rw [ha0, zero_add]
  have hc0 : c ≠ 0 := by
    rintro rfl; rw [map_zero] at hlt; exact not_lt_zero hlt
  have h_val_div_2 : v (a + c) = v c := Valuation.map_add_eq_of_lt_right v hlt
  have specialized_chart_implication : valuation_int_part (v a) ≠ valuation_int_part (v c) := by
    intro h
    exact hlt.ne (valuation_pair_injective_lex_gamma_valuation_homomorphism ((Valuation.ne_zero_iff v).2 ha0) ((Valuation.ne_zero_iff v).2 hc0)
      (by rw [E.pair_zmod_lift, E.pair_zmod_lift]) h)
  rcases lt_trichotomy (w a) (w c) with h | h | h
  · exact Valuation.map_add_eq_of_lt_right w h
  · exact absurd (by rw [← ha', ← hc', h]) specialized_chart_implication
  · exfalso
    have h1 : w (a + c) = w a := Valuation.map_add_eq_of_lt_left w h
    apply specialized_chart_implication
    rw [← ha', ← h1, a_le_c, h_val_div_2]

theorem weighted_family.order_le_each_u_i (E : weighted_family D w v δ t u) (i : Fin 4) : valuation_int_part (norm_sup v u) ≤ valuation_int_part (v (u i)) := by
  rcases E.mk_valuation_data_entropy_decomposition_determinant i with h | h <;> omega

theorem weighted_family.order_eq_some_u_i (E : weighted_family D w v δ t u) : ∃ j, valuation_int_part (norm_sup v u) = valuation_int_part (v (u j)) := by
  obtain ⟨j, hj⟩ := max_valuation_attained_lex_gamma_valuation_homomorphism v u; exact ⟨j, by rw [hj]⟩

theorem perm_span_membership {δ : F → F} {b : Fin 4 → F} {τ : Perm (Fin 4)} (hb : b = u ∘ τ) (i : Fin 4) :
    b i ∈ candidate_set D δ u := by
  rw [hb]; exact tuple_component_mem_candidate (τ i)

theorem weighted_family.open_ball (E : weighted_family D w v δ t u) {b : Fin 4 → F} {τ : Perm (Fin 4)} (hb : b = u ∘ τ)
    (i : Fin 4) : b i ≠ 0 ∧ valuation_int_part (norm_sup v u) ≤ valuation_int_part (v (b i)) ∧
      (valuation_int_part (v (b i)) - valuation_int_part (norm_sup v u) = 0 ∨ 7 ≤ valuation_int_part (v (b i)) - valuation_int_part (norm_sup v u)) := by
  subst hb; exact ⟨E.ne _, E.order_le_each_u_i (τ i), E.mk_valuation_data_entropy_decomposition_determinant (τ i)⟩

theorem weighted_family.max_weight_val_equals_ref (E : weighted_family D w v δ t u) {b : Fin 4 → F} {τ : Perm (Fin 4)} (hb : b = u ∘ τ)
    {j : Fin 4} (hj : ∀ i, w (b i) ≤ w (b j)) : valuation_int_part (v (b j)) = valuation_int_part (norm_sup v u) := by
  obtain ⟨k, hk⟩ := E.order_eq_some_u_i
  have h1 : valuation_int_part (v (b j)) ≤ valuation_int_part (v (b (τ.symm k))) :=
    E.v_order_le_from_w_le (perm_span_membership hb _) (perm_span_membership hb _) (E.open_ball hb _).1 (E.open_ball hb _).1 (hj _)
  have h2 : b (τ.symm k) = u k := by rw [hb]; simp
  rw [h2] at h1
  have := (E.open_ball hb j).2.1
  omega

theorem discriminant_valuation_bound_lex_gamma_valuation_homomorphism {v : Valuation F Γ} {δ : F → F} {t : F} (H : Loc D v δ t) (h2 : v (2 : F) = 1)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : v (delta_symbol_half D δ g h) ≤ (v t)⁻¹ := by
  have injective_power_product := (Valuation.ne_zero_iff v).2 hg
  have h_tensor_table_evaluate := (Valuation.ne_zero_iff v).2 hh
  have hnum : v (δ g * D h - δ h * D g) ≤ v g * v h * (v t)⁻¹ := by
    apply Valuation.map_sub_le
    · rw [map_mul]
      calc v (δ g) * v (D h) ≤ v g * (v h * (v t)⁻¹) := mul_le_mul' (H.δle g) (H.D1 h)
        _ = v g * v h * (v t)⁻¹ := (mul_assoc _ _ _).symm
    · rw [map_mul]
      calc v (δ h) * v (D g) ≤ v h * (v g * (v t)⁻¹) := mul_le_mul' (H.δle h) (H.D1 g)
        _ = v g * v h * (v t)⁻¹ := by rw [← mul_assoc, mul_comm (v h)]
  have hgh : v g * v h ≠ 0 := mul_ne_zero injective_power_product h_tensor_table_evaluate
  simp only [delta_symbol_half, symbol, map_div₀, map_mul, h2, div_one]
  calc v (δ g * D h - δ h * D g) / (v g * v h) ≤ v g * v h * (v t)⁻¹ / (v g * v h) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul' hnum le_rfl
    _ = (v t)⁻¹ := by rw [mul_comm (v g * v h), mul_div_assoc, div_self hgh, mul_one]

theorem weighted_family.val_b1_eq_val_b3 (E : weighted_family D w v δ t u) (τ : Perm (Fin 4)) {b : Fin 4 → F} (hb : b = u ∘ τ)
    {L Θ : Γ} (height_zero_one_bound : w (b 0) ≤ w (b 1)) (h3 : w (b 3) = norm_sup w b) (hH : single_map_equivalence_data D w δ b Θ)
    (hΘ : Θ ≠ 0) (h_int_part_zero : valuation_int_part Θ = 0) (hL : w (lam D b) = L) (h_covering_condition : valuation_int_part L = 0) (l_pos : L ≠ 0) :
    valuation_int_part (v (b 1)) = valuation_int_part (v (b 3)) := by
  have height_of_variable_algebraic_adjoin_dependence : ∀ i, b i ∈ candidate_set D δ u := perm_span_membership hb
  have bne : ∀ i, b i ≠ 0 := fun i => (E.open_ball hb i).1
  have trace_scaling_relation : ∀ i, triple_over_field w v (b i) := fun i => E.w_le_v_on_span (height_of_variable_algebraic_adjoin_dependence i)
  have h_arith_eq : valuation_int_part (v (b 3)) = valuation_int_part (norm_sup v u) := E.max_weight_val_equals_ref hb (j := 3) (fun i => h3 ▸ max_valuation_upper_bound w b i)
  have h13 : valuation_int_part (v (b 3)) ≤ valuation_int_part (v (b 1)) :=
    E.v_order_le_from_w_le (height_of_variable_algebraic_adjoin_dependence 1) (height_of_variable_algebraic_adjoin_dependence 3) (bne 1) (bne 3) (h3 ▸ max_valuation_upper_bound w b 1)
  have eval_sum_result : valuation_int_part (v (b 1)) ≤ valuation_int_part (v (b 0)) := E.v_order_le_from_w_le (height_of_variable_algebraic_adjoin_dependence 0) (height_of_variable_algebraic_adjoin_dependence 1) (bne 0) (bne 1) height_zero_one_bound
  have hk := (E.open_ball hb 1).2.2
  have h_val_int_parts_eq : valuation_int_part (w (b 1 / b 3)) = valuation_int_part (v (b 1 / b 3)) := (trace_scaling_relation 1).log_level_div (trace_scaling_relation 3)
  have candidate_list : valuation_int_part (w (lam D b)) = valuation_int_part (v (lam D b)) := by
    have : triple_over_field w v (lam D b) := by rw [hb]; exact E.w_le_v_on_span (tuple_quotient_term_mem_candidate (τ 1) (τ 3))
    exact this
  have h_last_bound : lam D b ≠ 0 := by intro h0; rw [h0, map_zero] at hL; exact l_pos hL.symm
  have hlo : valuation_int_part (v (lam D b)) = 0 := by rw [← candidate_list, hL, h_covering_condition]
  have h_valuation_nonzero : w (b 1 / b 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (div_ne_zero (bne 1) (bne 3))
  have hlast := (hH h3).2.2.2.2
  split_ifs at hlast with hA
  · have h_log_height_nonneg_3 : b 1 * sum_ratio_term D δ b / lam D b ≠ 0 := by
      intro h0
      rw [h0, map_zero, zero_pow two_ne_zero] at hlast
      exact mul_ne_zero hΘ h_valuation_nonzero hlast.symm
    have tX : valuation_int_part (w (b 1 * sum_ratio_term D δ b / lam D b)) = valuation_int_part (v (b 1 * sum_ratio_term D δ b / lam D b)) := by
      have : triple_over_field w v (sum_ratio_term D δ b) := by rw [hb]; exact E.w_le_v_on_span (perm_preserves_valuation_set τ)
      have : triple_over_field w v (lam D b) := candidate_list
      exact ((trace_scaling_relation 1).mul ‹triple_over_field w v (sum_ratio_term D δ b)›).log_level_div this
    have he := congrArg valuation_int_part hlast
    rw [residue_pow, second_component_multiplicative hΘ h_valuation_nonzero, h_int_part_zero, h_val_int_parts_eq, tX, log_valuation_div v (bne 1) (bne 3)] at he
    have hs0 : b 0 + b 1 ≠ 0 := by rw [hb]; exact E.off _ _ (by simp)
    have h_min_spec : b 1 / b 3 ≠ 0 := div_ne_zero (bne 1) (bne 3)
    have h_alg_indep_apply : (b 0 + b 1) / b 3 ≠ 0 := div_ne_zero hs0 (bne 3)
    have hXe : b 1 * sum_ratio_term D δ b / lam D b =
        (b 0 + b 1) * delta_symbol_half D δ (b 1 / b 3) ((b 0 + b 1) / b 3) / (b 3 * lam D b) := by
      have := bne 1; have := bne 3
      simp only [sum_ratio_term]; field_simp
    have hj0 : delta_symbol_half D δ (b 1 / b 3) ((b 0 + b 1) / b 3) ≠ 0 := by
      intro h0; apply h_log_height_nonneg_3; rw [hXe, h0]; ring
    have h_j_eq_comp := E.valuation_le_inv_t_implies_order_ge_neg_one (discriminant_valuation_bound_lex_gamma_valuation_homomorphism E.loc (by simpa using E.inv_fun_decode (n := 2) (by norm_num)) h_min_spec h_alg_indep_apply) hj0
    have quadratic_form_bound_by_rank : valuation_int_part (v (b 1)) ≤ valuation_int_part (v (b 0 + b 1)) := by
      refine (E.valuation_power_bound_iff _).1 ?_ hs0
      apply Valuation.map_add_le
      · exact (E.valuation_power_bound_iff _).2 (fun _ => eval_sum_result)
      · exact (E.valuation_power_bound_iff _).2 (fun _ => le_refl _)
    rw [hXe, log_valuation_div v (mul_ne_zero hs0 hj0) (mul_ne_zero (bne 3) h_last_bound), log_valuation_mul v hs0 hj0,
      log_valuation_mul v (bne 3) h_last_bound, hlo] at he
    omega
  · have he := congrArg valuation_int_part hlast
    rw [h_val_int_parts_eq, h_int_part_zero, log_valuation_div v (bne 1) (bne 3)] at he
    omega

theorem weighted_family.ratio_val_and_divisibility_conditions (E : weighted_family D w v δ t u) (τ : Perm (Fin 4)) {b : Fin 4 → F} (hb : b = u ∘ τ)
    {L Θ : Γ} (height_zero_one_bound : w (b 0) ≤ w (b 1)) (h23 : w (b 2) ≤ w (b 3))
    (hS : w (b 0 + b 1) < norm_sup w b) (hsum : w (b 2 + b 3) = w (b 0 + b 1))
    (hH : single_map_equivalence_data D w δ b Θ) (h_apply_3 : single_map_equivalence_data D w δ (swap_last_two b) Θ) (hΘ : Θ ≠ 0) (h_int_part_zero : valuation_int_part Θ = 0)
    (hL : w (lam D b) = L) (hL' : w (lam D (swap_last_two b)) = L) (l_pos : L ≠ 0) (h_covering_condition : valuation_int_part L = 0) :
    valuation_int_part (w (b 1 / b 3)) = 0 ∧ 0 ≤ valuation_int_part (def_delta_weighted_term D w δ b) ∧
    (8 ∣ valuation_int_part (w (b 0 / b 1)) → 0 ≤ valuation_int_part (w (b 0 / b 1 * ratio_over_lam D b ^ 8)) ∧
      0 ≤ valuation_int_part (w (b 0 / b 1 * delta_ratio_over_lam D δ b ^ 8))) ∧
    (w (b 0) < w (b 1) → w (b 2) = w (b 3)) ∧
    (w (b 2) = w (b 3) → 0 ≤ valuation_int_part (def_weighted_product_term D w b)) ∧
    (valuation_int_part (w (b 0 / b 1)) ≠ 0 → w (b 0) < w (b 1) ∧
      (def_delta_weighted_term D w δ b ≠ 0 → valuation_int_part (def_delta_weighted_term D w δ b) = 0 → valuation_int_part (w (b 0 / b 1)) = 8 ∧
        def_delta_weighted_term D w δ b = w (b 0 * b 1 * (ratio_over_lam D b * delta_ratio_over_lam D δ b / 4) ^ 4 / b 3 ^ 2) ∧
        def_weighted_product_term D w b = w (b 0 * b 1 * (ratio_over_lam D b ^ 2 / 8) ^ 4 / b 3 ^ 2)) ∧
      (def_weighted_product_term D w b ≠ 0 → valuation_int_part (def_weighted_product_term D w b) = 0 → valuation_int_part (w (b 0 / b 1)) = 8 ∧
        def_weighted_product_term D w b = w (b 0 * b 1 * (ratio_over_lam D b ^ 2 / 8) ^ 4 / b 3 ^ 2))) := by
  have height_of_variable_algebraic_adjoin_dependence : ∀ i, b i ∈ candidate_set D δ u := perm_span_membership hb
  have bne : ∀ i, b i ≠ 0 := fun i => (E.open_ball hb i).1
  have trace_scaling_relation : ∀ i, triple_over_field w v (b i) := fun i => E.w_le_v_on_span (height_of_variable_algebraic_adjoin_dependence i)
  have hA : valuation_int_part (v (b 1)) = valuation_int_part (v (b 3)) := by
    rcases max_valuation_from_pairs height_zero_one_bound h23 with h | h
    · have hb' : swap_last_two b = u ∘ ⇑(τ * combined_param) := by rw [hb, perm_composition]
      have hn : norm_sup w (swap_last_two b) = norm_sup w b := by rw [as_composition, max_valuation_permutation_invariance]
      have h' := E.val_b1_eq_val_b3 (τ * combined_param) hb' (L := L)  (Θ := Θ) h23 (by rw [hn]; exact h.symm) h_apply_3 hΘ
        h_int_part_zero hL' h_covering_condition l_pos
      exact h'.symm
    · exact E.val_b1_eq_val_b3 τ hb height_zero_one_bound h.symm hH hΘ h_int_part_zero hL h_covering_condition l_pos
  have one_mem_n : valuation_int_part (v (b 1)) = valuation_int_part (norm_sup v u) := by
    rcases max_valuation_from_pairs height_zero_one_bound h23 with h | h
    · exact E.max_weight_val_equals_ref hb (j := 1) (fun i => h ▸ max_valuation_upper_bound w b i)
    · rw [hA]; exact E.max_weight_val_equals_ref hb (j := 3) (fun i => h ▸ max_valuation_upper_bound w b i)
  have h_arith_eq : valuation_int_part (v (b 3)) = valuation_int_part (norm_sup v u) := by rw [← hA]; exact one_mem_n
  have eval_sum_result : valuation_int_part (v (b 1)) ≤ valuation_int_part (v (b 0)) := E.v_order_le_from_w_le (height_of_variable_algebraic_adjoin_dependence 0) (height_of_variable_algebraic_adjoin_dependence 1) (bne 0) (bne 1) height_zero_one_bound
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = valuation_int_part (v (b 0)) - valuation_int_part (norm_sup v u) :=
    ⟨(valuation_int_part (v (b 0)) - valuation_int_part (norm_sup v u)).toNat, Int.toNat_of_nonneg (by omega)⟩
  have h_iterate_bound_3 : m = 0 ∨ 7 ≤ m := by have := (E.open_ball hb 0).2.2; omega
  have hom : valuation_int_part (v (b 0 / b 1)) = m := by rw [log_valuation_div v (bne 0) (bne 1), one_mem_n, hm]
  have h_wm_formula : valuation_int_part (w (b 0 / b 1)) = m := by
    have : valuation_int_part (w (b 0 / b 1)) = valuation_int_part (v (b 0 / b 1)) := (trace_scaling_relation 0).log_level_div (trace_scaling_relation 1)
    rw [this, hom]
  have hvm : v (b 0 / b 1) = v t ^ m := by
    rw [valuation_element_as_power_of_uniformizer E.pair_zmod_lift E.witt_vector_iterated_verschiebung (div_ne_zero (bne 0) (bne 1)), hom, zpow_natCast]
  have h_bool_component : v (b 1 / b 3) = 1 := by
    rw [valuation_element_as_power_of_uniformizer E.pair_zmod_lift E.witt_vector_iterated_verschiebung (div_ne_zero (bne 1) (bne 3)), log_valuation_div v (bne 1) (bne 3), hA, sub_self,
      zpow_zero]
  have auxiliary_data_weight_decomposition_proximity : triple_over_field w v (lam D b) := by rw [hb]; exact E.w_le_v_on_span (tuple_quotient_term_mem_candidate (τ 1) (τ 3))
  have h_last_bound : lam D b ≠ 0 := by intro h0; rw [h0, map_zero] at hL; exact l_pos hL.symm
  have v_eval_ratio_eq : v (lam D b) = 1 := by
    rw [valuation_element_as_power_of_uniformizer E.pair_zmod_lift E.witt_vector_iterated_verschiebung h_last_bound, ← show valuation_int_part (w (lam D b)) = valuation_int_part (v (lam D b)) from auxiliary_data_weight_decomposition_proximity, hL, h_covering_condition,
      zpow_zero]
  obtain ⟨valuation_bound_result, h_valuation_bound_8, valuation_bound_7, valuation_bound_12, e_two_arg_function, consistency_condition_masking_complexity_framework⟩ := combined_valuation_bounds_lex_gamma_valuation_homomorphism E.loc b bne m hvm h_bool_component v_eval_ratio_eq
  have h_periodicity_4 : triple_over_field w v (ratio_over_lam D b) := by
    rw [hb]; exact (E.w_le_v_on_span (tuple_quotient_term_mem_candidate (τ 0) (τ 1))).log_level_div (E.w_le_v_on_span (tuple_quotient_term_mem_candidate (τ 1) (τ 3)))
  have h_periodicity_2 : triple_over_field w v (delta_ratio_over_lam D δ b) := by rw [hb]; exact E.w_le_v_on_span (perm_mem_candidate τ)
  have periodicity_for_special_c : ∀ c : F, (c = 0 ∨ c = 1 ∨ c = 1 / 7 ∨ c = 1 / 8) → triple_over_field w v (elliptic_curve_x_map D b c) := by
    intro c hc; rw [hb]; exact E.w_le_v_on_span (perm_preserves_membership_lex_gamma_valuation_homomorphism_2 τ hc)
  have periodicity_for_c : ∀ c : F, (c = 0 ∨ c = 1 ∨ c = 1 / 7 ∨ c = 1 / 8) → triple_over_field w v (linear_expression D δ b c) := by
    intro c hc; rw [hb]; exact E.w_le_v_on_span (perm_preserves_membership_lex_gamma_valuation_homomorphism_3 τ hc)
  have h_discriminant_eq : v (1 / 7 : F) = 1 := by
    rw [map_div₀, map_one, show (7 : F) = ((7 : ℕ) : F) by norm_num, E.inv_fun_decode (by norm_num), div_one]
  have hv1 : v (1 : F) ≤ 1 := le_of_eq (map_one v)
  have cons_le_sum_pairs : v (0 : F) ≤ 1 := by rw [map_zero]; exact zero_le'
  have hlt : 0 < m → w (b 0) < w (b 1) := fun h =>
    E.interval_index_set (height_of_variable_algebraic_adjoin_dependence 0) (height_of_variable_algebraic_adjoin_dependence 1) (bne 0) (bne 1) (by omega)
  have h_indexed_family_bound : m = 7 → v (elliptic_curve_x_map D b (1 / 7)) ≤ (v t)⁻¹ := by
    intro h7; have := consistency_condition_masking_complexity_framework (by omega); subst h7; simpa [one_div] using this
  have valuation_bound_m8 : m = 8 → v (elliptic_curve_x_map D b (1 / 8)) ≤ (v t)⁻¹ := by
    intro z_sub_x_ne_zero; have := consistency_condition_masking_complexity_framework (by omega); subst z_sub_x_ne_zero; simpa [one_div] using this
  have h_v_ne_zero : v t ≠ 0 := (Valuation.ne_zero_iff v).2 E.loc.t0
  have hπ : (v t)⁻¹ ≤ (v t ^ 2)⁻¹ := by
    rw [inv_le_inv₀ (valuation_above_m0 h_v_ne_zero) (valuation_above_m0 (pow_ne_zero 2 h_v_ne_zero))]
    calc v t ^ 2 = v t * v t := sq _
      _ ≤ v t * 1 := mul_le_mul' le_rfl E.loc.lt.le
      _ = v t := mul_one _
  have h_val_lt_one_11 : v t ^ (-1 : ℤ) < v t ^ (-2 : ℤ) :=
    zpow_lt_zpow_right_of_lt_one₀ (valuation_above_m0 h_v_ne_zero) E.loc.lt (by norm_num)
  have h_one_le_pow_7 : v (1 / 8 : F) = 1 := by
    rw [map_div₀, map_one, show (8 : F) = ((8 : ℕ) : F) by norm_num, E.inv_fun_decode (by norm_num), div_one]
  have h_w_ne_zero_2 : ∀ i, w (b i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).2 (bne i)
  have periodicity_data : triple_over_field w v (56 : F) := by simpa using E.w_le_v_on_naturals 56
  have h_periodicity_3 : triple_over_field w v (28 : F) := by simpa using E.w_le_v_on_naturals 28
  have h_val_int_part_3 : valuation_int_part (v (56 : F)) = 0 := by
    rw [show (56 : F) = ((56 : ℕ) : F) by norm_num, E.inv_fun_decode (by norm_num), one_valuation_int_part_algebraic_laws]
  have h_pow_le_pow_5 : valuation_int_part (v (28 : F)) = 0 := by
    rw [show (28 : F) = ((28 : ℕ) : F) by norm_num, E.inv_fun_decode (by norm_num), one_valuation_int_part_algebraic_laws]
  have Ha : valuation_int_part (w (b 1 / b 3)) = 0 := by
    rw [show valuation_int_part (w (b 1 / b 3)) = valuation_int_part (v (b 1 / b 3)) from (trace_scaling_relation 1).log_level_div (trace_scaling_relation 3),
      log_valuation_div v (bne 1) (bne 3), hA, sub_self]
  have h_norm_sup_eq_4 : w (b 0) < w (b 1) → norm_sup w b = w (b 3) ∧ w (b 2) = w (b 3) := by
    intro h
    have e1 : w (b 0 + b 1) = w (b 1) := Valuation.map_add_eq_of_lt_right w h
    have hn : norm_sup w b = w (b 3) := by
      rcases max_valuation_from_pairs height_zero_one_bound h23 with h' | h'
      · rw [e1, h'] at hS; exact absurd hS (lt_irrefl _)
      · exact h'
    refine ⟨hn, ?_⟩
    by_contra kernel_nonzero_3
    have h2 : w (b 2) < w (b 3) := lt_of_le_of_ne h23 kernel_nonzero_3
    have e2 : w (b 2 + b 3) = w (b 3) := Valuation.map_add_eq_of_lt_right w h2
    rw [e2, e1] at hsum
    rw [e1, hn, hsum] at hS
    exact lt_irrefl _ hS
  have h_val_nonneg_3 : 0 ≤ valuation_int_part (def_delta_weighted_term D w δ b) := by
    obtain ⟨j, hj, h_deficiency_nonneg⟩ : ∃ j, norm_sup w b = w (b j) ∧ valuation_int_part (v (b j)) = valuation_int_part (norm_sup v u) := by
      rcases max_valuation_from_pairs height_zero_one_bound h23 with h | h
      · exact ⟨1, h, one_mem_n⟩
      · exact ⟨3, h, h_arith_eq⟩
    have key : ∀ c : F, (c = 0 ∨ c = 1 / 7) → (0 < m → c = 1 / 7) →
        0 ≤ valuation_int_part (w (b 0 * b 1 * linear_expression D δ b c ^ 4) / norm_sup w b ^ 2) := by
      intro c hc preservation
      rw [hj, ← map_pow, ← map_div₀]
      have hvc : v c ≤ 1 := by rcases hc with rfl | rfl; exact cons_le_sum_pairs; exact h_discriminant_eq.le
      have theta_shifted_by_characteristic : triple_over_field w v (linear_expression D δ b c) := periodicity_for_c c (by rcases hc with rfl | rfl <;> simp)
      apply E.w_order_nonneg_from_v ((((trace_scaling_relation 0).mul (trace_scaling_relation 1)).mul (theta_shifted_by_characteristic.pow 4)).log_level_div ((trace_scaling_relation j).pow 2))
      intro hx
      have hy0 : linear_expression D δ b c ≠ 0 := by intro h0; apply hx; rw [h0]; ring
      rw [log_valuation_div v (mul_ne_zero (mul_ne_zero (bne 0) (bne 1)) (pow_ne_zero _ hy0))
        (pow_ne_zero _ (bne j)), log_valuation_mul v (mul_ne_zero (bne 0) (bne 1)) (pow_ne_zero _ hy0),
        log_valuation_mul v (bne 0) (bne 1), log_valuation_pow_lex_gamma_valuation_homomorphism, log_valuation_pow_lex_gamma_valuation_homomorphism, h_deficiency_nonneg, one_mem_n]
      rcases h_iterate_bound_3 with h0 | h7
      · have := E.valuation_le_one_implies_nonneg_order ((e_two_arg_function h0).2.2 c hvc).2 hy0
        push_cast; omega
      · by_cases m_eq_seven : m = 7
        · have h_cost_monotone := preservation (by omega); subst h_cost_monotone
          have h2 : v (linear_expression D δ b (1 / 7)) ≤ (v t)⁻¹ :=
            (valuation_bound_12 (1 / 7) h_discriminant_eq.le).trans (max_le (h_indexed_family_bound m_eq_seven) le_rfl)
          have := E.valuation_le_inv_t_implies_order_ge_neg_one h2 hy0
          push_cast; omega
        · have h2 : v (linear_expression D δ b c) ≤ (v t ^ 2)⁻¹ := (valuation_bound_12 c hvc).trans (max_le (valuation_bound_7 c hvc) hπ)
          have := E.valuation_le_inv_t_sq_implies_order_ge_neg_two h2 hy0
          push_cast; omega
    unfold def_delta_weighted_term
    split_ifs with hc
    · exact key _ (Or.inr rfl) (fun _ => rfl)
    · exact key _ (Or.inl rfl) (fun h => absurd (hlt h) hc)
  have Hc : 8 ∣ valuation_int_part (w (b 0 / b 1)) → 0 ≤ valuation_int_part (w (b 0 / b 1 * ratio_over_lam D b ^ 8)) ∧
      0 ≤ valuation_int_part (w (b 0 / b 1 * delta_ratio_over_lam D δ b ^ 8)) := by
    intro z_sub_x_ne_zero
    rw [h_wm_formula] at z_sub_x_ne_zero
    have iterate_grow_bound : m = 0 ∨ 8 ≤ m := by omega
    constructor
    · apply E.w_order_nonneg_from_v (((trace_scaling_relation 0).log_level_div (trace_scaling_relation 1)).mul (h_periodicity_4.pow 8))
      intro hx
      have h0 : ratio_over_lam D b ≠ 0 := by intro h0; apply hx; rw [h0]; ring
      rw [log_valuation_mul v (div_ne_zero (bne 0) (bne 1)) (pow_ne_zero _ h0), log_valuation_pow_lex_gamma_valuation_homomorphism, hom]
      rcases iterate_grow_bound with h | h
      · have := E.valuation_le_one_implies_nonneg_order (e_two_arg_function h).1 h0; push_cast; omega
      · have := E.valuation_le_inv_t_implies_order_ge_neg_one valuation_bound_result h0; push_cast; omega
    · apply E.w_order_nonneg_from_v (((trace_scaling_relation 0).log_level_div (trace_scaling_relation 1)).mul (h_periodicity_2.pow 8))
      intro hx
      have h0 : delta_ratio_over_lam D δ b ≠ 0 := by intro h0; apply hx; rw [h0]; ring
      rw [log_valuation_mul v (div_ne_zero (bne 0) (bne 1)) (pow_ne_zero _ h0), log_valuation_pow_lex_gamma_valuation_homomorphism, hom]
      rcases iterate_grow_bound with h | h
      · have := E.valuation_le_one_implies_nonneg_order (e_two_arg_function h).2.1 h0; push_cast; omega
      · have := E.valuation_le_inv_t_implies_order_ge_neg_one h_valuation_bound_8 h0; push_cast; omega
  have bounded_integral_element_conjecture_hypothesis_coercions : w (b 2) = w (b 3) → 0 ≤ valuation_int_part (def_weighted_product_term D w b) := by
    intro h_intro_45
    have h2n : valuation_int_part (v (b 2)) = valuation_int_part (norm_sup v u) := by
      have := congrArg valuation_int_part h_intro_45
      rw [show valuation_int_part (w (b 2)) = valuation_int_part (v (b 2)) from trace_scaling_relation 2,
        show valuation_int_part (w (b 3)) = valuation_int_part (v (b 3)) from trace_scaling_relation 3] at this
      omega
    have key : ∀ c : F, (c = 1 ∨ c = 1 / 7) → (0 < m → c = 1 / 7) →
        0 ≤ valuation_int_part (w (b 0 * b 1 * b 3 * elliptic_curve_x_map D b c ^ 4 / b 2 ^ 3)) := by
      intro c hc preservation
      have hvc : v c ≤ 1 := by rcases hc with rfl | rfl; exact hv1; exact h_discriminant_eq.le
      have theta_shifted_by_characteristic : triple_over_field w v (elliptic_curve_x_map D b c) := periodicity_for_special_c c (by rcases hc with rfl | rfl <;> simp)
      apply E.w_order_nonneg_from_v (((((trace_scaling_relation 0).mul (trace_scaling_relation 1)).mul (trace_scaling_relation 3)).mul (theta_shifted_by_characteristic.pow 4)).log_level_div ((trace_scaling_relation 2).pow 3))
      intro hx
      have norm_nonneg_z : elliptic_curve_x_map D b c ≠ 0 := by intro h0; apply hx; rw [h0]; ring
      have h_u0_u1_ne_zero := mul_ne_zero (bne 0) (bne 1)
      have h_mul_ne_zero_2 := mul_ne_zero h_u0_u1_ne_zero (bne 3)
      rw [log_valuation_div v (mul_ne_zero h_mul_ne_zero_2 (pow_ne_zero _ norm_nonneg_z)) (pow_ne_zero _ (bne 2)),
        log_valuation_mul v h_mul_ne_zero_2 (pow_ne_zero _ norm_nonneg_z), log_valuation_mul v h_u0_u1_ne_zero (bne 3), log_valuation_mul v (bne 0) (bne 1),
        log_valuation_pow_lex_gamma_valuation_homomorphism, log_valuation_pow_lex_gamma_valuation_homomorphism, one_mem_n, h_arith_eq, h2n]
      rcases h_iterate_bound_3 with h0 | h7
      · have := E.valuation_le_one_implies_nonneg_order ((e_two_arg_function h0).2.2 c hvc).1 norm_nonneg_z
        push_cast; omega
      · by_cases m_eq_seven : m = 7
        · have h_cost_monotone := preservation (by omega); subst h_cost_monotone
          have := E.valuation_le_inv_t_implies_order_ge_neg_one (h_indexed_family_bound m_eq_seven) norm_nonneg_z
          push_cast; omega
        · have := E.valuation_le_inv_t_sq_implies_order_ge_neg_two (valuation_bound_7 c hvc) norm_nonneg_z
          push_cast; omega
    unfold def_weighted_product_term
    split_ifs with hc
    · exact key _ (Or.inr rfl) (fun _ => rfl)
    · exact key _ (Or.inl rfl) (fun h => absurd (hlt h) hc)
  have spectral_sl2_analytic : valuation_int_part (w (b 0 / b 1)) ≠ 0 → w (b 0) < w (b 1) ∧
      (def_delta_weighted_term D w δ b ≠ 0 → valuation_int_part (def_delta_weighted_term D w δ b) = 0 → valuation_int_part (w (b 0 / b 1)) = 8 ∧
        def_delta_weighted_term D w δ b = w (b 0 * b 1 * (ratio_over_lam D b * delta_ratio_over_lam D δ b / 4) ^ 4 / b 3 ^ 2) ∧
        def_weighted_product_term D w b = w (b 0 * b 1 * (ratio_over_lam D b ^ 2 / 8) ^ 4 / b 3 ^ 2)) ∧
      (def_weighted_product_term D w b ≠ 0 → valuation_int_part (def_weighted_product_term D w b) = 0 → valuation_int_part (w (b 0 / b 1)) = 8 ∧
        def_weighted_product_term D w b = w (b 0 * b 1 * (ratio_over_lam D b ^ 2 / 8) ^ 4 / b 3 ^ 2)) := by
    intro h_measure_bound
    rw [h_wm_formula] at h_measure_bound ⊢
    have mpos : 0 < m := by omega
    have h_lt := hlt mpos
    obtain ⟨hn3, h_intro_45⟩ := h_norm_sup_eq_4 h_lt
    have h2n : valuation_int_part (v (b 2)) = valuation_int_part (norm_sup v u) := by
      have := congrArg valuation_int_part h_intro_45
      rw [show valuation_int_part (w (b 2)) = valuation_int_part (v (b 2)) from trace_scaling_relation 2,
        show valuation_int_part (w (b 3)) = valuation_int_part (v (b 3)) from trace_scaling_relation 3] at this
      omega
    have eval_mv_poly_map : def_delta_weighted_term D w δ b = w (b 0 * b 1 * linear_expression D δ b (1 / 7) ^ 4 / b 3 ^ 2) := by
      unfold def_delta_weighted_term; rw [if_pos h_lt, hn3, ← map_pow, ← map_div₀]
    have int_mv_polynomial_eval : def_weighted_product_term D w b = w (b 0 * b 1 * b 3 * elliptic_curve_x_map D b (1 / 7) ^ 4 / b 2 ^ 3) := by
      unfold def_weighted_product_term; rw [if_pos h_lt]
    have family_construction : elliptic_curve_x_map D b (1 / 7) = elliptic_curve_x_map D b (1 / 8) + ratio_over_lam D b ^ 2 / 56 := by unfold elliptic_curve_x_map; ring
    have h_y_coord_eq : linear_expression D δ b (1 / 7) = linear_expression D δ b (1 / 8) + ratio_over_lam D b * delta_ratio_over_lam D δ b / 28 := by
      unfold linear_expression; ring
    have h_one_seventh_bound := periodicity_for_special_c (1 / 7) (by simp)
    have h_apply_at_eighth := periodicity_for_special_c (1 / 8) (by simp)
    have h_apply_4 := periodicity_for_c (1 / 7) (by simp)
    have h_inv_bound := periodicity_for_c (1 / 8) (by simp)
    have h_periodicity : triple_over_field w v (ratio_over_lam D b ^ 2 / 56) := (h_periodicity_4.pow 2).log_level_div periodicity_data
    have h_periodicity_data : triple_over_field w v (ratio_over_lam D b * delta_ratio_over_lam D δ b / 28) := (h_periodicity_4.mul h_periodicity_2).log_level_div h_periodicity_3
    have dom : ∀ x : F, v x ≤ (v t)⁻¹ → ∀ y : F, y ≠ 0 → valuation_int_part (v y) = -2 → v x < v y := by
      intro x hx y hy hyo
      rw [valuation_element_as_power_of_uniformizer E.pair_zmod_lift E.witt_vector_iterated_verschiebung hy, hyo]
      exact lt_of_le_of_lt (by rwa [zpow_neg_one]) h_val_lt_one_11
    have h_exp_nonzero : m = 8 → ratio_over_lam D b ≠ 0 → valuation_int_part (v (ratio_over_lam D b)) = -1 →
        def_weighted_product_term D w b = w (b 0 * b 1 * (ratio_over_lam D b ^ 2 / 8) ^ 4 / b 3 ^ 2) := by
      intro z_sub_x_ne_zero height_of_finite_family_nonneg hto
      have hy : ratio_over_lam D b ^ 2 / 56 ≠ 0 := div_ne_zero (pow_ne_zero _ height_of_finite_family_nonneg) (by norm_num)
      have hyo : valuation_int_part (v (ratio_over_lam D b ^ 2 / 56)) = -2 := by
        rw [log_valuation_div v (pow_ne_zero _ height_of_finite_family_nonneg) (by norm_num), log_valuation_pow_lex_gamma_valuation_homomorphism, hto, h_val_int_part_3]; norm_num
      have hW : w (elliptic_curve_x_map D b (1 / 7)) = w (ratio_over_lam D b ^ 2 / 56) := by
        rw [family_construction]
        exact E.w_sum_eq_larger_val h_apply_at_eighth h_periodicity (by rw [← family_construction]; exact h_one_seventh_bound) (dom _ (valuation_bound_m8 z_sub_x_ne_zero) _ hy hyo)
      have e1 : b 0 * b 1 * b 3 * elliptic_curve_x_map D b (1 / 7) ^ 4 / b 2 ^ 3 =
          b 0 * b 1 / b 3 ^ 2 * (b 3 / b 2) ^ 3 * elliptic_curve_x_map D b (1 / 7) ^ 4 := by
        have := bne 2; have := bne 3; field_simp
      have e2 : b 0 * b 1 * (ratio_over_lam D b ^ 2 / 8) ^ 4 / b 3 ^ 2 =
          b 0 * b 1 / b 3 ^ 2 * (ratio_over_lam D b ^ 2 / 56 * 7) ^ 4 := by ring
      have h32 : w (b 3 / b 2) = 1 := by rw [map_div₀, h_intro_45, div_self (h_w_ne_zero_2 3)]
      rw [int_mv_polynomial_eval, e1, e2]
      simp only [map_mul, map_pow]
      rw [hW, h32, E.weight_two_lt_one_implies_seven_and_six_seven]
      simp only [one_pow, mul_one]
    refine ⟨h_lt, ?_, ?_⟩
    · intro hy0 hyo
      have h_y_coord_ne_zero : linear_expression D δ b (1 / 7) ≠ 0 := by intro h0; apply hy0; rw [eval_mv_poly_map, h0]; simp
      have h_basis_2 : (m : ℤ) + 4 * valuation_int_part (v (linear_expression D δ b (1 / 7))) = 0 := by
        rw [eval_mv_poly_map, show valuation_int_part (w (b 0 * b 1 * linear_expression D δ b (1 / 7) ^ 4 / b 3 ^ 2)) =
          valuation_int_part (v (b 0 * b 1 * linear_expression D δ b (1 / 7) ^ 4 / b 3 ^ 2)) from
          (((trace_scaling_relation 0).mul (trace_scaling_relation 1)).mul (h_apply_4.pow 4)).log_level_div ((trace_scaling_relation 3).pow 2)] at hyo
        rw [log_valuation_div v (mul_ne_zero (mul_ne_zero (bne 0) (bne 1)) (pow_ne_zero _ h_y_coord_ne_zero))
          (pow_ne_zero _ (bne 3)), log_valuation_mul v (mul_ne_zero (bne 0) (bne 1)) (pow_ne_zero _ h_y_coord_ne_zero),
          log_valuation_mul v (bne 0) (bne 1), log_valuation_pow_lex_gamma_valuation_homomorphism, log_valuation_pow_lex_gamma_valuation_homomorphism, one_mem_n, h_arith_eq] at hyo
        push_cast at hyo; omega
      have hy2 := E.valuation_le_inv_t_sq_implies_order_ge_neg_two ((valuation_bound_12 _ h_discriminant_eq.le).trans (max_le (valuation_bound_7 _ h_discriminant_eq.le) hπ)) h_y_coord_ne_zero
      have h_one_le_pow_5 : m = 7 → -1 ≤ valuation_int_part (v (linear_expression D δ b (1 / 7))) := fun h7 =>
        E.valuation_le_inv_t_implies_order_ge_neg_one ((valuation_bound_12 _ h_discriminant_eq.le).trans (max_le (h_indexed_family_bound h7) le_rfl)) h_y_coord_ne_zero
      have iterate_grow_bound : m = 8 := by
        by_cases h7 : m = 7
        · have := h_one_le_pow_5 h7; omega
        · omega
      have valuation_eq_neg_two : valuation_int_part (v (linear_expression D δ b (1 / 7))) = -2 := by omega
      have h_pow_eq_k : v (linear_expression D δ b (1 / 8)) ≤ (v t)⁻¹ :=
        (valuation_bound_12 _ h_one_le_pow_7.le).trans (max_le (valuation_bound_m8 iterate_grow_bound) le_rfl)
      have v_point_y_coord : v (linear_expression D δ b (1 / 7)) = v t ^ (-2 : ℤ) := by
        rw [valuation_element_as_power_of_uniformizer E.pair_zmod_lift E.witt_vector_iterated_verschiebung h_y_coord_ne_zero, valuation_eq_neg_two]
      have h_delta_lt_2 : v (linear_expression D δ b (1 / 8)) < v (linear_expression D δ b (1 / 7)) := by
        rw [v_point_y_coord]; exact lt_of_le_of_lt (by rwa [zpow_neg_one]) h_val_lt_one_11
      have main_theorem_conjugation_vanishing : v (ratio_over_lam D b * delta_ratio_over_lam D δ b / 28) = v (linear_expression D δ b (1 / 7)) := by
        have : ratio_over_lam D b * delta_ratio_over_lam D δ b / 28 = linear_expression D δ b (1 / 7) - linear_expression D δ b (1 / 8) := by
          rw [h_y_coord_eq]; ring
        rw [this, Valuation.map_sub_swap, Valuation.map_sub_eq_of_lt_right v h_delta_lt_2]
      have h_t_ne_embedding : ratio_over_lam D b * delta_ratio_over_lam D δ b / 28 ≠ 0 := by
        intro h0; rw [h0, map_zero] at main_theorem_conjugation_vanishing; exact h_y_coord_ne_zero ((Valuation.zero_iff v).1 main_theorem_conjugation_vanishing.symm)
      have height_of_finite_family_nonneg : ratio_over_lam D b ≠ 0 := by intro h0; apply h_t_ne_embedding; rw [h0]; ring
      have hj0 : delta_ratio_over_lam D δ b ≠ 0 := by intro h0; apply h_t_ne_embedding; rw [h0]; ring
      have valuation_sum_eq : valuation_int_part (v (ratio_over_lam D b)) + valuation_int_part (v (delta_ratio_over_lam D δ b)) = -2 := by
        have := congrArg valuation_int_part main_theorem_conjugation_vanishing
        rw [log_valuation_div v (mul_ne_zero height_of_finite_family_nonneg hj0) (by norm_num), log_valuation_mul v height_of_finite_family_nonneg hj0, h_pow_le_pow_5, valuation_eq_neg_two] at this
        omega
      have hto := E.valuation_le_inv_t_implies_order_ge_neg_one valuation_bound_result height_of_finite_family_nonneg
      have h_deficiency_nonneg := E.valuation_le_inv_t_implies_order_ge_neg_one h_valuation_bound_8 hj0
      have hW : w (linear_expression D δ b (1 / 7)) = w (ratio_over_lam D b * delta_ratio_over_lam D δ b / 28) := by
        rw [h_y_coord_eq]
        exact E.w_sum_eq_larger_val h_inv_bound h_periodicity_data (by rw [← h_y_coord_eq]; exact h_apply_4) (by rw [main_theorem_conjugation_vanishing]; exact h_delta_lt_2)
      refine ⟨by omega, ?_, h_exp_nonzero iterate_grow_bound height_of_finite_family_nonneg (by omega)⟩
      have ratio_bilinear_derivation_difference : b 0 * b 1 * linear_expression D δ b (1 / 7) ^ 4 / b 3 ^ 2 =
          b 0 * b 1 / b 3 ^ 2 * linear_expression D δ b (1 / 7) ^ 4 := by ring
      have bounded_rational_projection_from_linear_map : b 0 * b 1 * (ratio_over_lam D b * delta_ratio_over_lam D δ b / 4) ^ 4 / b 3 ^ 2 =
          b 0 * b 1 / b 3 ^ 2 * (ratio_over_lam D b * delta_ratio_over_lam D δ b / 28 * 7) ^ 4 := by ring
      rw [eval_mv_poly_map, ratio_bilinear_derivation_difference, bounded_rational_projection_from_linear_map]
      simp only [map_mul, map_pow]
      rw [hW, E.weight_two_lt_one_implies_seven_and_six_seven]
      simp only [mul_one]
    · intro norm_nonneg_z h_cross_block
      have h_ne_zero_9 : elliptic_curve_x_map D b (1 / 7) ≠ 0 := by intro h0; apply norm_nonneg_z; rw [int_mv_polynomial_eval, h0]; simp
      have h_u0_u1_ne_zero := mul_ne_zero (bne 0) (bne 1)
      have h_mul_ne_zero_2 := mul_ne_zero h_u0_u1_ne_zero (bne 3)
      have h_basis_2 : (m : ℤ) + 4 * valuation_int_part (v (elliptic_curve_x_map D b (1 / 7))) = 0 := by
        rw [int_mv_polynomial_eval, show valuation_int_part (w (b 0 * b 1 * b 3 * elliptic_curve_x_map D b (1 / 7) ^ 4 / b 2 ^ 3)) =
          valuation_int_part (v (b 0 * b 1 * b 3 * elliptic_curve_x_map D b (1 / 7) ^ 4 / b 2 ^ 3)) from
          ((((trace_scaling_relation 0).mul (trace_scaling_relation 1)).mul (trace_scaling_relation 3)).mul (h_one_seventh_bound.pow 4)).log_level_div ((trace_scaling_relation 2).pow 3)] at h_cross_block
        rw [log_valuation_div v (mul_ne_zero h_mul_ne_zero_2 (pow_ne_zero _ h_ne_zero_9)) (pow_ne_zero _ (bne 2)),
          log_valuation_mul v h_mul_ne_zero_2 (pow_ne_zero _ h_ne_zero_9), log_valuation_mul v h_u0_u1_ne_zero (bne 3), log_valuation_mul v (bne 0) (bne 1),
          log_valuation_pow_lex_gamma_valuation_homomorphism, log_valuation_pow_lex_gamma_valuation_homomorphism, one_mem_n, h_arith_eq, h2n] at h_cross_block
        push_cast at h_cross_block; omega
      have hz2 := E.valuation_le_inv_t_sq_implies_order_ge_neg_two (valuation_bound_7 _ h_discriminant_eq.le) h_ne_zero_9
      have exp_bound_mem : m = 7 → -1 ≤ valuation_int_part (v (elliptic_curve_x_map D b (1 / 7))) := fun h7 => E.valuation_le_inv_t_implies_order_ge_neg_one (h_indexed_family_bound h7) h_ne_zero_9
      have iterate_grow_bound : m = 8 := by
        by_cases h7 : m = 7
        · have := exp_bound_mem h7; omega
        · omega
      have h_val_int_part : valuation_int_part (v (elliptic_curve_x_map D b (1 / 7))) = -2 := by omega
      have htA : ratio_over_lam D b ≠ 0 ∧ valuation_int_part (v (ratio_over_lam D b)) = -1 := by
        by_contra hc
        have hle : v (ratio_over_lam D b ^ 2 / 56) ≤ v t ^ (-1 : ℤ) := by
          rw [E.valuation_power_bound_iff]
          intro hx
          have height_of_finite_family_nonneg : ratio_over_lam D b ≠ 0 := by intro h0; apply hx; rw [h0]; ring
          have := E.valuation_le_inv_t_implies_order_ge_neg_one valuation_bound_result height_of_finite_family_nonneg
          have h' : valuation_int_part (v (ratio_over_lam D b)) ≠ -1 := fun h => hc ⟨height_of_finite_family_nonneg, h⟩
          rw [log_valuation_div v (pow_ne_zero _ height_of_finite_family_nonneg) (by norm_num), log_valuation_pow_lex_gamma_valuation_homomorphism, h_val_int_part_3]
          push_cast; omega
        have hz : v (elliptic_curve_x_map D b (1 / 7)) ≤ v t ^ (-1 : ℤ) := by
          rw [family_construction]; exact Valuation.map_add_le v (by rw [zpow_neg_one]; exact valuation_bound_m8 iterate_grow_bound) hle
        have := (E.valuation_power_bound_iff _).1 hz h_ne_zero_9
        omega
      exact ⟨by omega, h_exp_nonzero iterate_grow_bound htA.1 htA.2⟩
  exact ⟨Ha, h_val_nonneg_3, Hc, fun h => (h_norm_sup_eq_4 h).2, bounded_integral_element_conjecture_hypothesis_coercions, spectral_sl2_analytic⟩

end

theorem pair_min_index0 (w : Valuation F Γ) (u : Fin 4 → F) :
    sorted_index_map w u 0 = if w (u 1) < w (u 0) then u 1 else u 0 := by
  unfold sorted_index_map; split_ifs <;> rfl

theorem pair_min_index1 (w : Valuation F Γ) (u : Fin 4 → F) :
    sorted_index_map w u 1 = if w (u 1) < w (u 0) then u 0 else u 1 := by
  unfold sorted_index_map; split_ifs <;> rfl

theorem pair_min_index2 (w : Valuation F Γ) (u : Fin 4 → F) :
    sorted_index_map w u 2 = if w (u 3) < w (u 2) then u 3 else u 2 := by
  unfold sorted_index_map; split_ifs <;> rfl

theorem pair_min_index3 (w : Valuation F Γ) (u : Fin 4 → F) :
    sorted_index_map w u 3 = if w (u 3) < w (u 2) then u 2 else u 3 := by
  unfold sorted_index_map; split_ifs <;> rfl

theorem pairwise_min_permutation_properties (w : Valuation F Γ) (u : Fin 4 → F) : ∃ τ : Perm (Fin 4),
    sorted_index_map w u = u ∘ ⇑τ ∧ w (sorted_index_map w u 0) ≤ w (sorted_index_map w u 1) ∧ w (sorted_index_map w u 2) ≤ w (sorted_index_map w u 3) ∧
    sorted_index_map w u 0 + sorted_index_map w u 1 = u 0 + u 1 ∧ sorted_index_map w u 2 + sorted_index_map w u 3 = u 2 + u 3 ∧
    (w (sorted_index_map w u 2) = w (sorted_index_map w u 3) ↔ w (u 2) = w (u 3)) := by
  refine ⟨(if w (u 1) < w (u 0) then swap 0 1 else 1) *
    (if w (u 3) < w (u 2) then swap 2 3 else 1), by unfold sorted_index_map; rw [Perm.coe_mul], ?_⟩
  rw [pair_min_index0, pair_min_index1, pair_min_index2, pair_min_index3]
  by_cases h1 : w (u 1) < w (u 0) <;> by_cases h2 : w (u 3) < w (u 2) <;>
    simp only [h1, h2, ↓reduceIte]
  · exact ⟨h1.le, h2.le, add_comm _ _, add_comm _ _, eq_comm⟩
  · exact ⟨h1.le, not_lt.1 h2, add_comm _ _, trivial, trivial⟩
  · exact ⟨not_lt.1 h1, h2.le, trivial, add_comm _ _, eq_comm⟩
  · exact ⟨not_lt.1 h1, not_lt.1 h2, trivial, trivial, trivial⟩

theorem main_result_special_solution : edge_valuation_divisibility_condition := by
  unfold edge_valuation_divisibility_condition bounded_height_framework.valuation_geometric_conditions.single_element_property_scheme type_c
  intro K F _ _ _ _ _ D u hu S L Θ hN h_extra_12 d q hE
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨l_pos, h_covering_condition, h_cast_nonneg_3, h_int_part_zero, -, -, h_identity_fixes_period⟩ := hN
  obtain ⟨is_homogeneous, hS, hH, h_apply_3⟩ := h_identity_fixes_period d
  obtain ⟨v, neg_j_matrix_linear_form, ⟨t, ht⟩, h_denominator_one, h_ne_zero_7, h_intro_28⟩ := hE
  have weight_two_lt_one_implies_seven_and_six_seven : S.w d 7 = 1 := by
    have h7_applied : (7 : F) = algebraMap K F 7 := (map_ofNat (algebraMap K F) 7).symm
    have h_seven_ne_zero : (7 : F) ≠ 0 := by norm_num
    have hw0 : S.base_valuation 7 = 1 := by
      have h2 : S.base_valuation 2 < 1 := S.small
      have z_sub_x_ne_zero : S.base_valuation 8 < 1 := by
        rw [show (8 : F) = 2 ^ 3 by norm_num, map_pow]
        exact pow_lt_one₀ zero_le' h2 (by norm_num)
      rw [show (7 : F) = 8 - 1 by norm_num,
        Valuation.map_sub_eq_of_lt_right _ (by rwa [map_one]), map_one]
    apply valuation_pair_injective_lex_gamma_valuation_homomorphism ((Valuation.ne_zero_iff _).2 h_seven_ne_zero) one_ne_zero
    · rw [S.size, hw0, log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent]
    · rw [h7_applied, S.const d, one_valuation_int_part_algebraic_laws]
  have E : weighted_family D (S.w d) v (S.δ d) t u :=
    { loc := loc_condition_from_valuation_and_derivation neg_j_matrix_linear_form ht h_denominator_one (fun g => (h_ne_zero_7 g).1)
      pair_zmod_lift := neg_j_matrix_linear_form.1
      witt_vector_iterated_verschiebung := ht
      tr := h_intro_28
      omega_matrix_def := S.const d
      pi_coding := neg_j_matrix_linear_form.2
      weight_two_lt_one_implies_seven_and_six_seven := weight_two_lt_one_implies_seven_and_six_seven
      ne := hu.ne
      off := hu.off
      mk_valuation_data_entropy_decomposition_determinant := fun i => by have := h_extra_12 v neg_j_matrix_linear_form ⟨t, ht⟩ i; exact this }
  obtain ⟨τ, hB, height_zero_one_bound, h23, quad_eq_three_q, h_s2_le, -⟩ := pairwise_min_permutation_properties (S.w d) u
  have eta_in_interval : u 0 + u 1 + u 2 + u 3 = 0 := by rw [← Fin.sum_univ_four]; exact hu.eq
  have hnB : norm_sup (S.w d) (sorted_index_map (S.w d) u) = norm_sup (S.w d) u := by rw [hB, max_valuation_permutation_invariance]
  have hnA : norm_sup (S.w d) (swap_last_two (sorted_index_map (S.w d) u)) = norm_sup (S.w d) u := by
    rw [as_composition, max_valuation_permutation_invariance, hnB]
  have hsB : S.w d (sorted_index_map (S.w d) u 2 + sorted_index_map (S.w d) u 3) =
      S.w d (sorted_index_map (S.w d) u 0 + sorted_index_map (S.w d) u 1) := by
    rw [quad_eq_three_q, h_s2_le, show u 2 + u 3 = -(u 0 + u 1) by linear_combination eta_in_interval, Valuation.map_neg]
  have hSB : S.w d (sorted_index_map (S.w d) u 0 + sorted_index_map (S.w d) u 1) < norm_sup (S.w d) (sorted_index_map (S.w d) u) := by
    rw [quad_eq_three_q, hnB]; exact hS
  have inverse_in_a_prime : S.w d (lam D (swap_last_two (sorted_index_map (S.w d) u))) = L := by
    have kernel_nonzero_3 : sorted_index_map (S.w d) u 1 / sorted_index_map (S.w d) u 3 ≠ 0 := by
      rw [hB]; exact div_ne_zero (hu.ne _) (hu.ne _)
    have : lam D (swap_last_two (sorted_index_map (S.w d) u)) = -lam D (sorted_index_map (S.w d) u) := by
      show derivative_ratio_valuation_dichotomy_main D (sorted_index_map (S.w d) u 3 / sorted_index_map (S.w d) u 1) = -derivative_ratio_valuation_dichotomy_main D (sorted_index_map (S.w d) u 1 / sorted_index_map (S.w d) u 3)
      rw [← inv_div, valuation_of_inverse_neg kernel_nonzero_3]
    rw [this, Valuation.map_neg, is_homogeneous]
  have hA' : swap_last_two (sorted_index_map (S.w d) u) = u ∘ ⇑(τ * combined_param) := by rw [hB, perm_composition]
  have existence_of_bounded_extension := E.ratio_val_and_divisibility_conditions τ hB height_zero_one_bound h23 hSB hsB hH h_apply_3 h_cast_nonneg_3 h_int_part_zero is_homogeneous inverse_in_a_prime l_pos h_covering_condition
  have uniformly_expressible_family := E.ratio_val_and_divisibility_conditions (τ * combined_param) hA' h23 height_zero_one_bound
    (by rw [hnA]; exact hsB.trans_lt (by rw [quad_eq_three_q]; exact hS))
    hsB.symm h_apply_3 (by rw [swap_involution_valuation_group_fundamental]; exact hH) h_cast_nonneg_3 h_int_part_zero inverse_in_a_prime
    (by rw [swap_involution_valuation_group_fundamental]; exact is_homogeneous) l_pos h_covering_condition
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · obtain ⟨integral_matrix_structure, sign_stabilization_ackermann_bounds, sign_order_encard_bounds, -, -, modular_function_space⟩ := existence_of_bounded_extension
    exact ⟨integral_matrix_structure, sign_stabilization_ackermann_bounds, sign_order_encard_bounds, fun hm h1 h2 => ⟨((modular_function_space hm).2.1 h1 h2).1, ((modular_function_space hm).2.1 h1 h2).2.1⟩⟩
  · obtain ⟨integral_matrix_structure, sign_stabilization_ackermann_bounds, sign_order_encard_bounds, -, -, modular_function_space⟩ := uniformly_expressible_family
    exact ⟨integral_matrix_structure, sign_stabilization_ackermann_bounds, sign_order_encard_bounds, fun hm h1 h2 => ⟨((modular_function_space hm).2.1 h1 h2).1, ((modular_function_space hm).2.1 h1 h2).2.1⟩⟩

end lex_gamma_valuation_homomorphism

theorem lex_gamma_valuation_homomorphism : edge_valuation_divisibility_condition := by
  exact lex_gamma_valuation_homomorphism.main_result_special_solution

end bounded_height_framework.valuation_geometric_conditions
