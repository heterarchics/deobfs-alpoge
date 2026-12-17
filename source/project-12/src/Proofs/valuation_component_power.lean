import Proofs.polynomial_valuation_dichotomy

noncomputable section

namespace bounded_height_framework.valuation_dichotomy_main

open bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework Polynomial Equiv
open Classical

namespace valuation_component_power_bounds

section

theorem valuation_zero_characterization_valuation_component_power_bounds (γ : Γ) (h : γ ≠ 0) (h0 : log_cubed_bound γ = 0) :
    γ = ((Multiplicative.ofAdd (toLex ((0:ℝ), -valuation_int_part γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h0 ⊢
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  ext <;> simp [h0]

theorem residue_pow (γ : Γ) (n : ℕ) : valuation_int_part (γ ^ n) = n * valuation_int_part γ := by
  rcases eq_or_ne γ 0 with rfl | h
  · rcases n with _ | n
    · simp only [pow_zero, valuation_int_part]
      split_ifs with h
      · simp
      · exact rfl
    · simp [valuation_int_part]
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  rw [← WithZero.coe_pow]
  simp only [valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_pow]
  simp

theorem valuation_unit_power_formula (γ : Γ) (h : γ ≠ 0) (h0 : log_cubed_bound γ = 0) (h1 : valuation_int_part γ = 1) (n : ℤ) :
    γ ^ n = ((Multiplicative.ofAdd (toLex ((0:ℝ), -n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  rw [valuation_zero_characterization_valuation_component_power_bounds γ h h0, h1, ← WithZero.coe_zpow, ← ofAdd_zsmul]
  congr 1
  change toLex (n • ((0:ℝ), (-1:ℤ))) = _
  simp
  rfl

variable {F : Type} [Field F] {v : Valuation F Γ} {t : F}

theorem linear_factor_nonzero_valuation_subgroup_linear_eval (ht : valuation_int_part (v t) = 1) : v t ≠ 0 := by
  intro h; rw [h] at ht; simp [valuation_int_part] at ht

theorem valuation_power_component (boolean_component_weight : ∀ g, log_cubed_bound (v g) = 0) (ht : valuation_int_part (v t) = 1) (n : ℤ) : valuation_int_part (v t ^ n) = n := by
  rw [valuation_unit_power_formula _ (linear_factor_nonzero_valuation_subgroup_linear_eval ht) (boolean_component_weight t) ht n]
  simp [valuation_int_part]

theorem valuation_t_less_than_one (boolean_component_weight : ∀ g, log_cubed_bound (v g) = 0) (ht : valuation_int_part (v t) = 1) : v t < 1 := by
  have := valuation_unit_power_formula _ (linear_factor_nonzero_valuation_subgroup_linear_eval ht) (boolean_component_weight t) ht 1
  rw [zpow_one] at this
  rw [this, ← WithZero.coe_one, WithZero.coe_lt_coe, ← ofAdd_zero, Multiplicative.ofAdd_lt]
  change toLex ((0:ℝ), (-1:ℤ)) < toLex (0, 0)
  rw [Prod.Lex.toLex_lt_toLex]
  right; exact ⟨rfl, by norm_num⟩

theorem basic_pair_val_eq_real (boolean_component_weight : ∀ g, log_cubed_bound (v g) = 0) (ht : valuation_int_part (v t) = 1) {g : F} (hg : g ≠ 0) :
    v g = v t ^ valuation_int_part (v g) := by
  rw [valuation_unit_power_formula _ (linear_factor_nonzero_valuation_subgroup_linear_eval ht) (boolean_component_weight t) ht, ← valuation_zero_characterization_valuation_component_power_bounds _ ((map_ne_zero v).mpr hg) (boolean_component_weight g)]

theorem gamma_order_anti_lex (boolean_component_weight : ∀ g, log_cubed_bound (v g) = 0) (ht : valuation_int_part (v t) = 1) {g : F} (hg : g ≠ 0) (n : ℤ) :
    v g ≤ v t ^ n ↔ n ≤ valuation_int_part (v g) := by
  rw [basic_pair_val_eq_real boolean_component_weight ht hg, zpow_le_zpow_iff_right_of_lt_one₀ (zero_lt_iff.mpr (linear_factor_nonzero_valuation_subgroup_linear_eval ht))
      (valuation_t_less_than_one boolean_component_weight ht),
    ← basic_pair_val_eq_real boolean_component_weight ht hg]

end

section

variable {K F : Type} [Field K] [Field F] [Algebra K F] {v : Valuation F Γ} {t : F}

structure derivation_valuation_structure_valuation_component_power_bounds (D : Derivation K F F) (δ q : F → F) (v : Valuation F Γ) (t : F) : Prop where
  exp_local_factorization : ∀ g, log_cubed_bound (v g) = 0
  ht : valuation_int_part (v t) = 1
  hD : ∀ g, D g ≠ 0 → (0 ≤ valuation_int_part (v g) → 0 ≤ valuation_int_part (v (D g))) ∧ -1 ≤ valuation_int_part (v (D g)) - valuation_int_part (v g)
  hδ : ∀ g, v (δ g) ≤ v g
  hq : ∀ g, v (q g) ≤ v g ^ 2
  two : v 2 = 1

section
variable (ht : valuation_int_part (v t) = 1) (boolean_component_weight : ∀ g, log_cubed_bound (v g) = 0)
include ht boolean_component_weight

theorem valuation_mul_bound_valuation_component_power_bounds {x y : F} {a b : ℤ} (hx : v x ≤ v t ^ a) (hy : v y ≤ v t ^ b) :
    v (x * y) ≤ v t ^ (a + b) := by
  rw [map_mul, zpow_add₀ (linear_factor_nonzero_valuation_subgroup_linear_eval ht)]; exact mul_le_mul' hx hy

theorem valuation_power_monotone {x : F} {a b : ℤ} (hx : v x ≤ v t ^ a) (hb : b ≤ a) : v x ≤ v t ^ b :=
  hx.trans (zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.mpr (linear_factor_nonzero_valuation_subgroup_linear_eval ht)) (valuation_t_less_than_one boolean_component_weight ht).le hb)

theorem valuation_add_bound_valuation_component_power_bounds {x y : F} {a b c : ℤ} (hx : v x ≤ v t ^ a) (hy : v y ≤ v t ^ b) (ha : c ≤ a)
    (hb : c ≤ b) :
    v (x + y) ≤ v t ^ c :=
  v.map_add_le (valuation_power_monotone ht boolean_component_weight hx ha) (valuation_power_monotone ht boolean_component_weight hy hb)

theorem valuation_sub_bound_valuation_component_power_bounds {x y : F} {a b c : ℤ} (hx : v x ≤ v t ^ a) (hy : v y ≤ v t ^ b) (ha : c ≤ a)
    (hb : c ≤ b) :
    v (x - y) ≤ v t ^ c :=
  v.map_sub_le (valuation_power_monotone ht boolean_component_weight hx ha) (valuation_power_monotone ht boolean_component_weight hy hb)

theorem valuation_nat_pow_bound {x : F} {a : ℤ} (hx : v x ≤ v t ^ a) (n : ℕ) : v (x ^ n) ≤ v t ^ (n * a) := by
  rw [map_pow, mul_comm, zpow_mul, zpow_natCast]
  exact pow_le_pow_left₀ zero_le hx n

theorem valuation_le_self_power {g : F} (hg : g ≠ 0) : v g ≤ v t ^ valuation_int_part (v g) := le_of_eq (basic_pair_val_eq_real boolean_component_weight ht hg)

theorem valuation_of_inverse_upper_bound {g : F} (hg : g ≠ 0) : v g⁻¹ ≤ v t ^ (-valuation_int_part (v g)) := by
  rw [map_inv₀, basic_pair_val_eq_real boolean_component_weight ht hg, zpow_neg, valuation_power_component boolean_component_weight ht]

end

variable {D : Derivation K F F} {δ q : F → F}

theorem valuation_div_two_bound_valuation_component_power_bounds (e : derivation_valuation_structure_valuation_component_power_bounds D δ q v t) {x : F} {a : ℤ} (hx : v x ≤ v t ^ a) : v (x / 2) ≤ v t ^ a := by
  rw [map_div₀, e.two, div_one]; exact hx

theorem delta_ratio_valuation_bound (e : derivation_valuation_structure_valuation_component_power_bounds D δ q v t) (g : F) : v (δ g / g) ≤ v t ^ (0 : ℤ) := by
  rw [zpow_zero, map_div₀]
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  exact (div_le_one₀ (zero_lt_iff.mpr ((map_ne_zero v).mpr hg))).mpr (e.hδ g)

theorem q_ratio_valuation_bound (e : derivation_valuation_structure_valuation_component_power_bounds D δ q v t) (g : F) : v (q g / g ^ 2) ≤ v t ^ (0 : ℤ) := by
  rw [zpow_zero, map_div₀]
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  exact (div_le_one₀ (zero_lt_iff.mpr ((map_ne_zero v).mpr (pow_ne_zero 2 hg)))).mpr
    (by rw [map_pow]; exact e.hq g)

theorem valuation_bound_valuation_component_power_bounds_2 (e : derivation_valuation_structure_valuation_component_power_bounds D δ q v t) {g : F} (hg : g ≠ 0) (n : ℤ) (hn : 1 ≤ n ∨ (0 ≤ n ∧ valuation_int_part (v g) = 0)) :
    v (derivative_ratio_valuation_dichotomy_main D g) ≤ v t ^ (-n) := by
  unfold derivative_ratio_valuation_dichotomy_main
  by_cases h_valuation_bound_7 : D g = 0
  · simp [h_valuation_bound_7]
  have h12 := e.hD g h_valuation_bound_7
  rw [map_div₀, basic_pair_val_eq_real e.exp_local_factorization e.ht h_valuation_bound_7, basic_pair_val_eq_real e.exp_local_factorization e.ht hg, ← zpow_sub₀ (linear_factor_nonzero_valuation_subgroup_linear_eval e.ht)]
  apply zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.mpr (linear_factor_nonzero_valuation_subgroup_linear_eval e.ht)) (valuation_t_less_than_one e.exp_local_factorization e.ht).le
  rcases hn with hn | ⟨hn, h0⟩
  · omega
  · have := h12.1 (by omega); omega

theorem valuation_bound_valuation_component_power_bounds_3 (e : derivation_valuation_structure_valuation_component_power_bounds D δ q v t) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) {n : ℤ}
    (h1 : v (derivative_ratio_valuation_dichotomy_main D g) ≤ v t ^ (-n)) (h2 : v (derivative_ratio_valuation_dichotomy_main D h) ≤ v t ^ (-n)) : v (delta_symbol_half D δ g h) ≤ v t ^
        (-n) := by
  have : delta_symbol_half D δ g h = (δ g / g * derivative_ratio_valuation_dichotomy_main D h - δ h / h * derivative_ratio_valuation_dichotomy_main D g) / 2 := by
    unfold delta_symbol_half symbol derivative_ratio_valuation_dichotomy_main; field_simp
  rw [this]
  refine valuation_div_two_bound_valuation_component_power_bounds e (valuation_sub_bound_valuation_component_power_bounds e.ht e.exp_local_factorization (valuation_mul_bound_valuation_component_power_bounds e.ht e.exp_local_factorization (delta_ratio_valuation_bound e g) h2) (valuation_mul_bound_valuation_component_power_bounds e.ht e.exp_local_factorization
      (delta_ratio_valuation_bound e h) h1) ?_ ?_) <;> omega

theorem valuation_bound_valuation_component_power_bounds_4 (e : derivation_valuation_structure_valuation_component_power_bounds D δ q v t) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) {n : ℤ}
    (h1 : v (derivative_ratio_valuation_dichotomy_main D g) ≤ v t ^ (-n)) (h2 : v (derivative_ratio_valuation_dichotomy_main D h) ≤ v t ^ (-n)) :
    v (submodule_x D δ q g h) ≤ v t ^ (-n + -n) := by
  have hj := valuation_bound_valuation_component_power_bounds_3 e hg hh h1 h2
  unfold submodule_x
  have ht := e.ht; have boolean_component_weight := e.exp_local_factorization
  refine valuation_add_bound_valuation_component_power_bounds (c := -n + -n) ht boolean_component_weight (valuation_add_bound_valuation_component_power_bounds (c := -n + -n) ht boolean_component_weight (valuation_add_bound_valuation_component_power_bounds (c := -n + -n) ht boolean_component_weight (valuation_nat_pow_bound ht boolean_component_weight hj 2)
    (valuation_mul_bound_valuation_component_power_bounds ht boolean_component_weight (q_ratio_valuation_bound e g) (valuation_nat_pow_bound ht boolean_component_weight h2 2)) ?_ ?_) (valuation_mul_bound_valuation_component_power_bounds ht boolean_component_weight (q_ratio_valuation_bound e h) (valuation_nat_pow_bound ht boolean_component_weight h1 2)) ?_ ?_)
    (valuation_mul_bound_valuation_component_power_bounds ht boolean_component_weight h1 h2) ?_ ?_ <;> push_cast <;> omega

end

section

variable {F : Type} [Field F]

theorem bounded_power_of_list_member {L : List F} {x : F} (hx : x ∈ L) {N : ℕ} (n : ℤ) (hn : |n| ≤ N) :
    x ^ n ∈ bounded_integer_span_derivation_valuation_complex N L := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
  refine ⟨fun j => if j = i then n else 0, fun j => ?_, ?_⟩
  · show |(if j = i then n else 0)| ≤ _
    split_ifs <;> simp [hn]
  · rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp

theorem mono_sign_at_zero {L : List F} (e : Fin L.length → ℤ) (h : ∏ i, L.get i ^ e i ≠ 0)
    (i : Fin L.length)
    (hi : L.get i = 0) : e i = 0 := by
  by_contra he
  exact h (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi]; exact zero_zpow _ he))

theorem product_in_valuation_component_power_bounds {L : List F} {a b : ℕ} {g h : F} (hg : g ∈ bounded_integer_span_derivation_valuation_complex a L) (hh : h ∈ bounded_integer_span_derivation_valuation_complex b L)
    (permuted_u_nonzero : g ≠ 0)
    (h0 : h ≠ 0) : g * h ∈ bounded_integer_span_derivation_valuation_complex (a + b) L := by
  obtain ⟨e, he, rfl⟩ := hg
  obtain ⟨e', coroot_commutes_with_other_e, rfl⟩ := hh
  refine ⟨e + e', fun i => ?_, ?_⟩
  · simp only [Pi.add_apply]; push_cast
    exact (abs_add_le _ _).trans (add_le_add (he i) (coroot_commutes_with_other_e i))
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rcases eq_or_ne (L.get i) 0 with hi | hi
    · simp [mono_sign_at_zero e permuted_u_nonzero i hi, mono_sign_at_zero e' h0 i hi]
    · simp only [Pi.add_apply]; rw [zpow_add₀ hi]

theorem monotone_in_index_valuation_component_power_bounds {L : List F} {a b : ℕ} (hab : a ≤ b) {g : F}
    (hg : g ∈ bounded_integer_span_derivation_valuation_complex a L) : g ∈ bounded_integer_span_derivation_valuation_complex b L := by
  obtain ⟨e, he, rfl⟩ := hg
  exact ⟨e, fun i => (he i).trans (by exact_mod_cast hab), rfl⟩

end

section

variable {K F : Type} [Field K] [Field F] [Algebra K F] {v w : Valuation F Γ} {t : F} {L : List F}

theorem list_member_in_400 {x : F} (hx : x ∈ L) : x ∈ bounded_integer_span_derivation_valuation_complex 400 L := by
  have := bounded_power_of_list_member hx (N := 400) 1 (by norm_num)
  rwa [zpow_one] at this

theorem valuation_div_ordered_group_valuation (boolean_component_weight : ∀ g, log_cubed_bound (v g) = 0) (ht : valuation_int_part (v t) = 1) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    valuation_int_part (v (x / y)) = valuation_int_part (v x) - valuation_int_part (v y) := by
  rw [map_div₀, basic_pair_val_eq_real boolean_component_weight ht hx, basic_pair_val_eq_real boolean_component_weight ht hy, ← zpow_sub₀ (linear_factor_nonzero_valuation_subgroup_linear_eval ht)]
  simp only [valuation_power_component boolean_component_weight ht]

theorem valuation_order_reversal_valuation_component_power_bounds (boolean_component_weight : ∀ g, log_cubed_bound (v g) = 0) (ht : valuation_int_part (v t) = 1)
    (hT : ∀ g ∈ bounded_integer_span_derivation_valuation_complex 400 L, valuation_int_part (w g) = valuation_int_part (v g) ∧ (w g ≤ 1 → v g ≤ 1))
    {x y : F} (hx : x ∈ L) (hy : y ∈ L) (x0 : x ≠ 0) (residual_vector : y ≠ 0) (hxy : w x ≤ w y) :
    valuation_int_part (v y) ≤ valuation_int_part (v x) := by
  have hm : x * y ^ (-1 : ℤ) ∈ bounded_integer_span_derivation_valuation_complex 400 L := by
    have := product_in_valuation_component_power_bounds (bounded_power_of_list_member hx (N := 1) 1 (by norm_num)) (bounded_power_of_list_member hy (N := 1) (-1)
        (by norm_num))
      (zpow_ne_zero _ x0) (zpow_ne_zero _ residual_vector)
    rw [zpow_one] at this
    exact monotone_in_index_valuation_component_power_bounds (by norm_num) this
  have hw : w (x * y ^ (-1 : ℤ)) ≤ 1 := by
    rw [map_mul, map_zpow₀, zpow_neg_one, ← div_eq_mul_inv]
    exact (div_le_one₀ (zero_lt_iff.mpr ((map_ne_zero w).mpr residual_vector))).mpr hxy
  have hv1 := (hT _ hm).2 hw
  rw [map_mul, map_zpow₀, zpow_neg_one, ← div_eq_mul_inv,
    div_le_one₀ (zero_lt_iff.mpr ((map_ne_zero v).mpr residual_vector))] at hv1
  rwa [basic_pair_val_eq_real boolean_component_weight ht residual_vector, gamma_order_anti_lex boolean_component_weight ht x0] at hv1

theorem valuation_equal_w_implies_equal_fv (hT : ∀ g ∈ bounded_integer_span_derivation_valuation_complex 400 L, valuation_int_part (w g) = valuation_int_part (v g) ∧ (w g ≤ 1 → v g ≤ 1))
    {x y : F} (hx : x ∈ L) (hy : y ∈ L) (hxy : w x = w y) : valuation_int_part (v x) = valuation_int_part (v y) := by
  rw [← (hT x (list_member_in_400 hx)).1, ← (hT y (list_member_in_400 hy)).1, hxy]

theorem valuation_bound_implies_log_lower_bound (boolean_component_weight : ∀ g, log_cubed_bound (v g) = 0) (ht : valuation_int_part (v t) = 1)
    (hT : ∀ g ∈ bounded_integer_span_derivation_valuation_complex 400 L, valuation_int_part (w g) = valuation_int_part (v g) ∧ (w g ≤ 1 → v g ≤ 1))
    {X : F} (hX : X ∈ bounded_integer_span_derivation_valuation_complex 400 L) (lam_sq_over_56 : X ≠ 0) {N : ℤ} (hN : v X ≤ v t ^ N) : N ≤ valuation_int_part (w X) := by
  rw [(hT X hX).1]; exact (gamma_order_anti_lex boolean_component_weight ht lam_sq_over_56 N).mp hN

theorem product_squares_times_m_pow_seven_in_set (u : Fin 4 → F) (hu : ∀ i, u i ∈ L) (u0 : ∀ i, u i ≠ 0) {M : F} (hM : M ∈ L)
    (M0 : M ≠ 0)
    (k : ℕ) (hk : k ≤ 8) :
    u 0 ^ (2 : ℤ) * u 1 ^ (2 : ℤ) * u 2 ^ (2 : ℤ) * u 3 ^ (2 : ℤ) * M ^ (7 : ℤ) * u 0 ^ (-(k : ℤ))
      ∈ bounded_integer_span_derivation_valuation_complex 400 L := by
  have s := fun i (n : ℤ) => bounded_power_of_list_member (hu i) (N := n.natAbs) n (by simp)
  have z := fun i (n : ℤ) => zpow_ne_zero n (u0 i)
  have h := product_in_valuation_component_power_bounds (product_in_valuation_component_power_bounds (product_in_valuation_component_power_bounds (product_in_valuation_component_power_bounds (product_in_valuation_component_power_bounds (s 0 2) (s 1 2) (z 0 2) (z 1 2))
      (s 2 2)
    (by simp [u0]) (z 2 2)) (s 3 2) (by simp [u0]) (z 3 2))
    (bounded_power_of_list_member hM (N := 7) 7 (by norm_num)) (by simp [u0]) (zpow_ne_zero _ M0)) (s 0 (-(k : ℤ)))
    (by simp [u0, M0]) (z 0 _)
  exact monotone_in_index_valuation_component_power_bounds (by simp; omega) h

theorem mod7_pairwise_congruence (m : Fin 4 → ℤ) (h1 : 7 ∣ m 1 - m 0) (h2 : 7 ∣ m 2 - m 0) (h3 : 7 ∣ m 3 - m 0) :
    ∀ i j, 7 ∣ m i - m j := by
  have h : ∀ i, 7 ∣ m i - m 0 := by
    intro i; fin_cases i
    · simp
    · exact h1
    · exact h2
    · exact h3
  intro i j
  have := dvd_sub (h i) (h j)
  rwa [sub_sub_sub_cancel_right] at this

theorem exists_min_with_equality_mod7 (m : Fin 4 → ℤ) (h : ∃ j, ∀ i, m i = m j ∨ m j + 7 ≤ m i) :
    ∃ extended_model, (m 0 = extended_model ∨ extended_model + 7 ≤ m 0) ∧ (m 1 = extended_model ∨ extended_model + 7 ≤ m 1) ∧ (m 2 = extended_model ∨ extended_model + 7 ≤ m 2) ∧
      (m 3 = extended_model ∨ extended_model + 7 ≤ m 3) ∧ (m 0 = extended_model ∨ m 1 = extended_model ∨ m 2 = extended_model ∨ m 3 = extended_model) := by
  obtain ⟨j, hj⟩ := h
  refine ⟨m j, hj 0, hj 1, hj 2, hj 3, ?_⟩
  fin_cases j <;> simp

end

section

variable {K F : Type} [Field K] [Field F] [Algebra K F] {v w : Valuation F Γ} {t : F} {L : List F}
  {D : Derivation K F F} {δ q : F → F}

theorem valuation_quotient_subtraction_valuation_component_power_bounds (boolean_component_weight : ∀ g, log_cubed_bound (v g) = 0) (ht : valuation_int_part (v t) = 1) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    valuation_int_part (v (-x / y)) = valuation_int_part (v x) - valuation_int_part (v y) := by
  rw [neg_div, Valuation.map_neg, valuation_div_ordered_group_valuation boolean_component_weight ht hx hy]

theorem valuation_bound_for_quotient (e : derivation_valuation_structure_valuation_component_power_bounds D δ q v t) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    v (derivative_ratio_valuation_dichotomy_main D (x / y)) ≤ v t ^ (-(if valuation_int_part (v x) = valuation_int_part (v y) then 0 else 1 : ℤ)) := by
  apply valuation_bound_valuation_component_power_bounds_2 e (div_ne_zero hx hy)
  split_ifs with h
  · right; rw [valuation_div_ordered_group_valuation e.exp_local_factorization e.ht hx hy]; omega
  · left; rfl

theorem valuation_bound_for_neg_quotient (e : derivation_valuation_structure_valuation_component_power_bounds D δ q v t) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    v (derivative_ratio_valuation_dichotomy_main D (-x / y)) ≤ v t ^ (-(if valuation_int_part (v x) = valuation_int_part (v y) then 0 else 1 : ℤ)) := by
  have : derivative_ratio_valuation_dichotomy_main D (-x / y) = derivative_ratio_valuation_dichotomy_main D (x / y) := by
    unfold derivative_ratio_valuation_dichotomy_main; rw [neg_div, map_neg, neg_div_neg_eq]
  rw [this]; exact valuation_bound_for_quotient e hx hy

end

section

variable {K F : Type} [Field K] [Field F] [Algebra K F] {v w : Valuation F Γ} {t : F} {L : List F}
  {D : Derivation K F F} {δ q : F → F}

theorem valuation_nonneg_and_mod7_consequence (e : derivation_valuation_structure_valuation_component_power_bounds D δ q v t) (hT : ∀ g ∈ bounded_integer_span_derivation_valuation_complex 400 L, valuation_int_part (w g) = valuation_int_part (v g) ∧
    (w g ≤ 1 → v g ≤ 1))
    (u : Fin 4 → F) (kernel_nonzero_3 : ∀ i, u i ≠ 0) (hL : ∀ i, u i ∈ L) (hM : specific_cross_term D δ q u ∈ L)
    (hmax : w (u 0) = norm_sup w u)
    (h_extra_12 : ∃ j, ∀ i, valuation_int_part (v (u i)) = valuation_int_part (v (u j)) ∨ valuation_int_part (v (u j)) + 7 ≤ valuation_int_part (v (u i)))
    (hX : (∏ i, u i) ^ 2 * (specific_cross_term D δ q u / u 0) ^ 7 / u 0 ≠ 0) :
    0 ≤ valuation_int_part (w ((∏ i, u i) ^ 2 * (specific_cross_term D δ q u / u 0) ^ 7 / u 0)) ∧
    (valuation_int_part (w ((∏ i, u i) ^ 2 * (specific_cross_term D δ q u / u 0) ^ 7 / u 0)) = 0 →
      ∀ i j, 7 ∣ valuation_int_part (v (u i)) - valuation_int_part (v (u j))) := by
  have boolean_component_weight := e.exp_local_factorization; have ht := e.ht
  have omega1_relation : specific_cross_term D δ q u ≠ 0 := by
    intro h; apply hX; simp [h]
  have h1 : (∏ i, u i) ^ 2 * (specific_cross_term D δ q u / u 0) ^ 7 / u 0 = u 0 ^ (2 : ℤ) * u 1 ^ (2 : ℤ) *
      u 2 ^ (2 : ℤ) * u 3 ^ (2 : ℤ) * specific_cross_term D δ q u ^ (7 : ℤ) * u 0 ^ (-((8 : ℕ) : ℤ)) := by
    rw [Fin.prod_univ_four, zpow_neg, zpow_natCast]; simp only [zpow_ofNat]; field_simp
  have h2 : (∏ i, u i) ^ 2 * (specific_cross_term D δ q u / u 0) ^ 7 / u 0 =
      u 0 ^ 2 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * specific_cross_term D δ q u ^ 7 * (u 0)⁻¹ ^ 8 := by
    rw [Fin.prod_univ_four]; field_simp
  have hXm : (∏ i, u i) ^ 2 * (specific_cross_term D δ q u / u 0) ^ 7 / u 0 ∈ bounded_integer_span_derivation_valuation_complex 400 L := by
    rw [h1]; exact product_squares_times_m_pow_seven_in_set u hL kernel_nonzero_3 hM omega1_relation 8 (by norm_num)
  have exists_orthogonal_nilpotent_element : ∀ j, valuation_int_part (v (u 0)) ≤ valuation_int_part (v (u j)) := fun j =>
    valuation_order_reversal_valuation_component_power_bounds boolean_component_weight ht hT (hL j) (hL 0) (kernel_nonzero_3 j) (kernel_nonzero_3 0)
      (hmax ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ j))
  obtain ⟨extended_model, a0, a1, a2, a3, valuation_bounds_for_delta_expressions⟩ := exists_min_with_equality_mod7 (fun i => valuation_int_part (v (u i))) h_extra_12
  have m1 := exists_orthogonal_nilpotent_element 1; have max_val_second_pair := exists_orthogonal_nilpotent_element 2; have implication_chain_2 := exists_orthogonal_nilpotent_element 3
  set n : ℤ := if valuation_int_part (v (u 1)) = valuation_int_part (v (u 3)) ∧ valuation_int_part (v (u 2)) = valuation_int_part (v (u 3)) then 0 else 1 with hn
  have hn' : (n = 0 ∧ valuation_int_part (v (u 1)) = valuation_int_part (v (u 3)) ∧ valuation_int_part (v (u 2)) = valuation_int_part (v (u 3))) ∨ n = 1 := by
    rw [hn]; split_ifs with h
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr rfl
  have hf : v (specific_cross_term D δ q u) ≤ v t ^ (-n + -n) := by
    unfold specific_cross_term
    refine valuation_bound_valuation_component_power_bounds_4 e (div_ne_zero (neg_ne_zero.mpr (kernel_nonzero_3 1)) (kernel_nonzero_3 3))
      (div_ne_zero (neg_ne_zero.mpr (kernel_nonzero_3 2)) (kernel_nonzero_3 3))
      (valuation_power_monotone ht boolean_component_weight (valuation_bound_for_neg_quotient e (kernel_nonzero_3 1) (kernel_nonzero_3 3)) ?_) (valuation_power_monotone ht boolean_component_weight (valuation_bound_for_neg_quotient e (kernel_nonzero_3 2) (kernel_nonzero_3 3)) ?_)
    · split_ifs <;> omega
    · split_ifs <;> omega
  have hb := valuation_mul_bound_valuation_component_power_bounds ht boolean_component_weight (valuation_mul_bound_valuation_component_power_bounds ht boolean_component_weight (valuation_mul_bound_valuation_component_power_bounds ht boolean_component_weight (valuation_mul_bound_valuation_component_power_bounds ht boolean_component_weight (valuation_mul_bound_valuation_component_power_bounds ht boolean_component_weight (valuation_nat_pow_bound ht boolean_component_weight (valuation_le_self_power ht boolean_component_weight (kernel_nonzero_3 0)) 2)
    (valuation_nat_pow_bound ht boolean_component_weight (valuation_le_self_power ht boolean_component_weight (kernel_nonzero_3 1)) 2)) (valuation_nat_pow_bound ht boolean_component_weight (valuation_le_self_power ht boolean_component_weight (kernel_nonzero_3 2)) 2))
    (valuation_nat_pow_bound ht boolean_component_weight (valuation_le_self_power ht boolean_component_weight (kernel_nonzero_3 3)) 2)) (valuation_nat_pow_bound ht boolean_component_weight hf 7)) (valuation_nat_pow_bound ht boolean_component_weight (valuation_of_inverse_upper_bound ht boolean_component_weight (kernel_nonzero_3 0)) 8)
  rw [← h2] at hb
  have hfin := valuation_bound_implies_log_lower_bound boolean_component_weight ht hT hXm hX hb
  push_cast at hfin
  refine ⟨by omega, fun h0 => mod7_pairwise_congruence (fun i => valuation_int_part (v (u i))) ?_ ?_ ?_⟩ <;> omega

end

section

variable {K F : Type} [Field K] [Field F] [Algebra K F] {v w : Valuation F Γ} {t : F} {L : List F}
  {D : Derivation K F F} {δ q : F → F}

theorem valuation_nonneg_and_mod7_consequence_swap (e : derivation_valuation_structure_valuation_component_power_bounds D δ q v t) (hT : ∀ g ∈ bounded_integer_span_derivation_valuation_complex 400 L, valuation_int_part (w g) = valuation_int_part (v g) ∧
    (w g ≤ 1 → v g ≤ 1))
    (u : Fin 4 → F) (kernel_nonzero_3 : ∀ i, u i ≠ 0) (hL : ∀ i, u i ∈ L)
    (hM : u 0 * specific_cross_term D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * weight_function_sum_of_ratios D u / u 2 ∈ L)
    (h_le_max_right : w (u 2) = norm_sup w u) (le_max_left_one : w (u 3) = norm_sup w u)
    (h_extra_12 : ∃ j, ∀ i, valuation_int_part (v (u i)) = valuation_int_part (v (u j)) ∨ valuation_int_part (v (u j)) + 7 ≤ valuation_int_part (v (u i)))
    (hX : (∏ i, u i) ^ 2 *
      (u 0 * specific_cross_term D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + derivative_ratio_valuation_dichotomy_main D
          (u 1 / u 3) * weight_function_sum_of_ratios D u / u 2) ^ 7 / u 0 ≠ 0) :
    0 ≤ valuation_int_part (w ((∏ i, u i) ^ 2 *
      (u 0 * specific_cross_term D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + derivative_ratio_valuation_dichotomy_main D
          (u 1 / u 3) * weight_function_sum_of_ratios D u / u 2) ^ 7 / u 0)) ∧
    (valuation_int_part (w ((∏ i, u i) ^ 2 *
      (u 0 * specific_cross_term D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + derivative_ratio_valuation_dichotomy_main D
          (u 1 / u 3) * weight_function_sum_of_ratios D u / u 2) ^ 7 / u 0)) = 0 →
      ∀ i j, 7 ∣ valuation_int_part (v (u i)) - valuation_int_part (v (u j))) := by
  have boolean_component_weight := e.exp_local_factorization; have ht := e.ht
  set M := u 0 * specific_cross_term D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + derivative_ratio_valuation_dichotomy_main D
      (u 1 / u 3) * weight_function_sum_of_ratios D u / u 2 with matrix_def_proof
  have omega1_relation : M ≠ 0 := by
    intro h; apply hX; simp [h]
  have h1 : (∏ i, u i) ^ 2 * M ^ 7 / u 0 = u 0 ^ (2 : ℤ) * u 1 ^ (2 : ℤ) *
      u 2 ^ (2 : ℤ) * u 3 ^ (2 : ℤ) * M ^ (7 : ℤ) * u 0 ^ (-((1 : ℕ) : ℤ)) := by
    rw [Fin.prod_univ_four, zpow_neg, zpow_natCast]; simp only [zpow_ofNat]; field_simp
  have h2 : (∏ i, u i) ^ 2 * M ^ 7 / u 0 =
      u 0 ^ 2 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * M ^ 7 * (u 0)⁻¹ ^ 1 := by
    rw [Fin.prod_univ_four]; field_simp
  have hXm : (∏ i, u i) ^ 2 * M ^ 7 / u 0 ∈ bounded_integer_span_derivation_valuation_complex 400 L := by
    rw [h1]; exact product_squares_times_m_pow_seven_in_set u hL kernel_nonzero_3 hM omega1_relation 1 (by norm_num)
  have exists_orthogonal_nilpotent_element : ∀ j, valuation_int_part (v (u 2)) ≤ valuation_int_part (v (u j)) := fun j =>
    valuation_order_reversal_valuation_component_power_bounds boolean_component_weight ht hT (hL j) (hL 2) (kernel_nonzero_3 j) (kernel_nonzero_3 2)
      (h_le_max_right ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ j))
  have sep_poly_cond : ∀ j, valuation_int_part (v (u 3)) ≤ valuation_int_part (v (u j)) := fun j =>
    valuation_order_reversal_valuation_component_power_bounds boolean_component_weight ht hT (hL j) (hL 3) (kernel_nonzero_3 j) (kernel_nonzero_3 3)
      (le_max_left_one ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ j))
  obtain ⟨extended_model, a0, a1, a2, a3, valuation_bounds_for_delta_expressions⟩ := exists_min_with_equality_mod7 (fun i => valuation_int_part (v (u i))) h_extra_12
  have m0 := exists_orthogonal_nilpotent_element 0; have m1 := exists_orthogonal_nilpotent_element 1; have implication_chain_2 := exists_orthogonal_nilpotent_element 3; have max_val_second_pair := sep_poly_cond 2
  have theta_series_eq : specific_cross_term D δ q (u ∘ Equiv.swap 0 2) = submodule_x D δ q (-u 1 / u 3) (-u 0 / u 3) := by
    simp [specific_cross_term, Equiv.swap_apply_of_ne_of_ne]
  set n1 : ℤ := if valuation_int_part (v (u 1)) = valuation_int_part (v (u 3)) ∧ valuation_int_part (v (u 0)) = valuation_int_part (v (u 3)) then 0 else 1 with hn1
  have n1_bound : (n1 = 0 ∧ valuation_int_part (v (u 1)) = valuation_int_part (v (u 3)) ∧ valuation_int_part (v (u 0)) = valuation_int_part (v (u 3))) ∨ n1 = 1 := by
    rw [hn1]; split_ifs with h
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr rfl
  set norm_of_two_eq_half : ℤ := if valuation_int_part (v (u 1)) = valuation_int_part (v (u 3)) then 0 else 1 with hn2
  have h_n_leq_2n : (norm_of_two_eq_half = 0 ∧ valuation_int_part (v (u 1)) = valuation_int_part (v (u 3))) ∨ norm_of_two_eq_half = 1 := by
    rw [hn2]; split_ifs with h
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr rfl
  set degree_triple : ℤ := if valuation_int_part (v (u 0)) = valuation_int_part (v (u 1)) then 0 else 1 with hn3
  have degree_triple_cases : (degree_triple = 0 ∧ valuation_int_part (v (u 0)) = valuation_int_part (v (u 1))) ∨ degree_triple = 1 := by
    rw [hn3]; split_ifs with h
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr rfl
  have hf : v (specific_cross_term D δ q (u ∘ Equiv.swap 0 2)) ≤ v t ^ (-n1 + -n1) := by
    rw [theta_series_eq]
    refine valuation_bound_valuation_component_power_bounds_4 e (div_ne_zero (neg_ne_zero.mpr (kernel_nonzero_3 1)) (kernel_nonzero_3 3))
      (div_ne_zero (neg_ne_zero.mpr (kernel_nonzero_3 0)) (kernel_nonzero_3 3))
      (valuation_power_monotone ht boolean_component_weight (valuation_bound_for_neg_quotient e (kernel_nonzero_3 1) (kernel_nonzero_3 3)) ?_) (valuation_power_monotone ht boolean_component_weight (valuation_bound_for_neg_quotient e (kernel_nonzero_3 0) (kernel_nonzero_3 3)) ?_)
    · split_ifs <;> omega
    · split_ifs <;> omega
  have analytic_approx : v (u 0 * specific_cross_term D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2) ≤
      v t ^ (valuation_int_part (v (u 0)) + (-n1 + -n1) + 2 * -valuation_int_part (v (u 2))) := by
    rw [div_eq_mul_inv, ← inv_pow]
    exact valuation_mul_bound_valuation_component_power_bounds ht boolean_component_weight (valuation_mul_bound_valuation_component_power_bounds ht boolean_component_weight (valuation_le_self_power ht boolean_component_weight (kernel_nonzero_3 0)) hf) (valuation_nat_pow_bound ht boolean_component_weight (valuation_of_inverse_upper_bound ht boolean_component_weight (kernel_nonzero_3 2)) 2)
  have h_length_bound_2 : v (weight_function_sum_of_ratios D u) ≤ v t ^ (-degree_triple) := by
    unfold weight_function_sum_of_ratios
    refine valuation_add_bound_valuation_component_power_bounds ht boolean_component_weight (valuation_bound_for_quotient e (kernel_nonzero_3 0) (kernel_nonzero_3 1)) (valuation_bound_for_quotient e (kernel_nonzero_3 2) (kernel_nonzero_3 3)) le_rfl ?_
    split_ifs <;> omega
  have iterated_tower_bounds_2 : v (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * weight_function_sum_of_ratios D u / u 2) ≤ v t ^ (-norm_of_two_eq_half + -degree_triple + -valuation_int_part (v (u 2))) := by
    rw [div_eq_mul_inv]
    exact valuation_mul_bound_valuation_component_power_bounds ht boolean_component_weight (valuation_mul_bound_valuation_component_power_bounds ht boolean_component_weight (valuation_bound_for_quotient e (kernel_nonzero_3 1) (kernel_nonzero_3 3)) h_length_bound_2) (valuation_of_inverse_upper_bound ht boolean_component_weight (kernel_nonzero_3 2))
  have hE := valuation_add_bound_valuation_component_power_bounds ht boolean_component_weight analytic_approx iterated_tower_bounds_2 (min_le_left _ _) (min_le_right _ _)
  rw [← matrix_def_proof] at hE
  have hb := valuation_mul_bound_valuation_component_power_bounds ht boolean_component_weight (valuation_mul_bound_valuation_component_power_bounds ht boolean_component_weight (valuation_mul_bound_valuation_component_power_bounds ht boolean_component_weight (valuation_mul_bound_valuation_component_power_bounds ht boolean_component_weight (valuation_mul_bound_valuation_component_power_bounds ht boolean_component_weight (valuation_nat_pow_bound ht boolean_component_weight (valuation_le_self_power ht boolean_component_weight (kernel_nonzero_3 0)) 2)
    (valuation_nat_pow_bound ht boolean_component_weight (valuation_le_self_power ht boolean_component_weight (kernel_nonzero_3 1)) 2)) (valuation_nat_pow_bound ht boolean_component_weight (valuation_le_self_power ht boolean_component_weight (kernel_nonzero_3 2)) 2))
    (valuation_nat_pow_bound ht boolean_component_weight (valuation_le_self_power ht boolean_component_weight (kernel_nonzero_3 3)) 2)) (valuation_nat_pow_bound ht boolean_component_weight hE 7)) (valuation_nat_pow_bound ht boolean_component_weight (valuation_of_inverse_upper_bound ht boolean_component_weight (kernel_nonzero_3 0)) 1)
  rw [← h2] at hb
  have hfin := valuation_bound_implies_log_lower_bound boolean_component_weight ht hT hXm hX hb
  push_cast at hfin
  refine ⟨by omega, fun h0 => mod7_pairwise_congruence (fun i => valuation_int_part (v (u i))) ?_ ?_ ?_⟩ <;> omega

end

section

variable {K F : Type} [Field K] [Field F] [Algebra K F] {v w : Valuation F Γ} {t : F} {L : List F}
  {D : Derivation K F F} {δ q : F → F}

theorem valuation_nonneg_and_mod7_consequence_sum_zero (e : derivation_valuation_structure_valuation_component_power_bounds D δ q v t) (hT : ∀ g ∈ bounded_integer_span_derivation_valuation_complex 400 L, valuation_int_part (w g) = valuation_int_part (v g) ∧
    (w g ≤ 1 → v g ≤ 1))
    (u : Fin 4 → F) (kernel_nonzero_3 : ∀ i, u i ≠ 0) (hsum : ∑ i, u i = 0) (height_zero_one_bound : u 0 + u 1 ≠ 0)
        (hL : ∀ i, u i ∈ L)
    (h_log_cubed_eq_7 : u 0 + u 1 ∈ L) (hM : normalized_cross_term D δ q u ∈ L) (hN : witt_congruence_pair D w u)
    (h_extra_12 : ∃ j, ∀ i, valuation_int_part (v (u i)) = valuation_int_part (v (u j)) ∨ valuation_int_part (v (u j)) + 7 ≤ valuation_int_part (v (u i)))
    (hX : (∏ i, u i) ^ 2 * (normalized_cross_term D δ q u / u 0) ^ 7 / u 0 ≠ 0) :
    0 ≤ valuation_int_part (w ((∏ i, u i) ^ 2 * (normalized_cross_term D δ q u / u 0) ^ 7 / u 0)) ∧
    (valuation_int_part (w ((∏ i, u i) ^ 2 * (normalized_cross_term D δ q u / u 0) ^ 7 / u 0)) = 0 →
      ∀ i j, 7 ∣ valuation_int_part (v (u i)) - valuation_int_part (v (u j))) := by
  have boolean_component_weight := e.exp_local_factorization; have ht := e.ht
  obtain ⟨-, hn1, hn3⟩ := hN
  have omega1_relation : normalized_cross_term D δ q u ≠ 0 := by
    intro h; apply hX; simp [h]
  have h1 : (∏ i, u i) ^ 2 * (normalized_cross_term D δ q u / u 0) ^ 7 / u 0 = u 0 ^ (2 : ℤ) * u 1 ^ (2 : ℤ) *
      u 2 ^ (2 : ℤ) * u 3 ^ (2 : ℤ) * normalized_cross_term D δ q u ^ (7 : ℤ) * u 0 ^ (-((8 : ℕ) : ℤ)) := by
    rw [Fin.prod_univ_four, zpow_neg, zpow_natCast]; simp only [zpow_ofNat]; field_simp
  have h2 : (∏ i, u i) ^ 2 * (normalized_cross_term D δ q u / u 0) ^ 7 / u 0 =
      u 0 ^ 2 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * normalized_cross_term D δ q u ^ 7 * (u 0)⁻¹ ^ 8 := by
    rw [Fin.prod_univ_four]; field_simp
  have hXm : (∏ i, u i) ^ 2 * (normalized_cross_term D δ q u / u 0) ^ 7 / u 0 ∈ bounded_integer_span_derivation_valuation_complex 400 L := by
    rw [h1]; exact product_squares_times_m_pow_seven_in_set u hL kernel_nonzero_3 hM omega1_relation 8 (by norm_num)
  obtain ⟨extended_model, a0, a1, a2, a3, valuation_bounds_for_delta_expressions⟩ := exists_min_with_equality_mod7 (fun i => valuation_int_part (v (u i))) h_extra_12
  rw [Fin.sum_univ_four] at hsum
  have hw01 : w (u 0) = w (u 1) := by
    have := w.map_sub_eq_of_lt_right hn1
    rwa [add_sub_cancel_right] at this
  have ratio_maps_to_one : w (u 2) = w (u 3) := by
    have h23 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
    have : w (u 2 + u 3) < w (u 3) := by rw [h23, Valuation.map_neg]; exact hn3
    have := w.map_sub_eq_of_lt_right this
    rwa [add_sub_cancel_right] at this
  have h_upper_unipotent_apply := valuation_equal_w_implies_equal_fv hT (hL 0) (hL 1) hw01
  have h_log_sum_two_three := valuation_equal_w_implies_equal_fv hT (hL 2) (hL 3) ratio_maps_to_one
  have s1 := valuation_order_reversal_valuation_component_power_bounds boolean_component_weight ht hT h_log_cubed_eq_7 (hL 1) height_zero_one_bound (kernel_nonzero_3 1) hn1.le
  have main_theorem_chain_2_main_implication_chains := valuation_order_reversal_valuation_component_power_bounds boolean_component_weight ht hT h_log_cubed_eq_7 (hL 3) height_zero_one_bound (kernel_nonzero_3 3) hn3.le
  set s := valuation_int_part (v (u 0 + u 1))
  set base_u_squared : ℤ := if valuation_int_part (v (u 1)) = valuation_int_part (v (u 3)) then 0 else 1 with nonnegativity_bound
  have valuation_cases : (base_u_squared = 0 ∧ valuation_int_part (v (u 1)) = valuation_int_part (v (u 3))) ∨ base_u_squared = 1 := by
    rw [nonnegativity_bound]; split_ifs with h
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr rfl
  set nb : ℤ := if s = valuation_int_part (v (u 3)) then 0 else 1 with hnb
  set h_finite_place_log : ℤ := if valuation_int_part (v (u 1)) = valuation_int_part (v (u 3)) ∧ s = valuation_int_part (v (u 3)) then 0 else 1 with log_lead_exists
  have finite_place_eq : (h_finite_place_log = 0 ∧ valuation_int_part (v (u 1)) = valuation_int_part (v (u 3)) ∧ s = valuation_int_part (v (u 3))) ∨ h_finite_place_log = 1 := by
    rw [log_lead_exists]; split_ifs with h
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr rfl
  have corollary_Q : (u 0 + u 1) / u 3 ≠ 0 := div_ne_zero height_zero_one_bound (kernel_nonzero_3 3)
  have h_bound_26 : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (kernel_nonzero_3 1)) (kernel_nonzero_3 3)
  have hvb : v ((u 0 + u 1) / u 3) ≤ v t ^ (s - valuation_int_part (v (u 3))) := by
    have := valuation_le_self_power ht boolean_component_weight corollary_Q; rwa [valuation_div_ordered_group_valuation boolean_component_weight ht height_zero_one_bound (kernel_nonzero_3 3)] at this
  have h_val_bound_4 : v (derivative_ratio_valuation_dichotomy_main D (-u 1 / u 3)) ≤ v t ^ (-base_u_squared) := valuation_bound_for_neg_quotient e (kernel_nonzero_3 1) (kernel_nonzero_3 3)
  have h_val_bound_18 : v (derivative_ratio_valuation_dichotomy_main D ((u 0 + u 1) / u 3)) ≤ v t ^ (-nb) := valuation_bound_for_quotient e height_zero_one_bound (kernel_nonzero_3 3)
  have hf : v (submodule_x D δ q (-u 1 / u 3) ((u 0 + u 1) / u 3)) ≤ v t ^ (-h_finite_place_log + -h_finite_place_log) := by
    refine valuation_bound_valuation_component_power_bounds_4 e h_bound_26 corollary_Q (valuation_power_monotone ht boolean_component_weight h_val_bound_4 ?_) (valuation_power_monotone ht boolean_component_weight h_val_bound_18 ?_)
    · simp only [log_lead_exists, nonnegativity_bound]; split_ifs <;> omega
    · simp only [log_lead_exists, hnb]; split_ifs <;> omega
  have hnum := valuation_add_bound_valuation_component_power_bounds ht boolean_component_weight (valuation_mul_bound_valuation_component_power_bounds ht boolean_component_weight (valuation_nat_pow_bound ht boolean_component_weight hvb 2) hf)
    (valuation_mul_bound_valuation_component_power_bounds ht boolean_component_weight (valuation_mul_bound_valuation_component_power_bounds ht boolean_component_weight hvb h_val_bound_4) (valuation_sub_bound_valuation_component_power_bounds ht boolean_component_weight h_val_bound_18 h_val_bound_4 (c := -h_finite_place_log)
                                                          (by simp only [log_lead_exists, hnb]; split_ifs <;> omega)
      (by simp only [log_lead_exists, nonnegativity_bound]; split_ifs <;> omega))) (min_le_left _ _) (min_le_right _ _)
  have h1b : 1 + (u 0 + u 1) / u 3 = -u 2 / u 3 := by
    rw [eq_div_iff (kernel_nonzero_3 3), add_mul, div_mul_cancel₀ _ (kernel_nonzero_3 3)]; linear_combination hsum
  have v_eval_eq_one : v (1 + (u 0 + u 1) / u 3) = 1 := by
    rw [h1b, basic_pair_val_eq_real boolean_component_weight ht (div_ne_zero (neg_ne_zero.mpr (kernel_nonzero_3 2)) (kernel_nonzero_3 3)),
      valuation_quotient_subtraction_valuation_component_power_bounds boolean_component_weight ht (kernel_nonzero_3 2) (kernel_nonzero_3 3), h_log_sum_two_three, sub_self, zpow_zero]
  have hA : v (normalized_cross_term D δ q u) ≤ v t ^ (min (2 * (s - valuation_int_part (v (u 3))) + (-h_finite_place_log + -h_finite_place_log))
      (s - valuation_int_part (v (u 3)) + -base_u_squared + -h_finite_place_log)) := by
    unfold normalized_cross_term
    simp only
    rw [map_div₀, map_pow, v_eval_eq_one, one_pow, div_one]
    push_cast at hnum
    exact hnum
  have hb := valuation_mul_bound_valuation_component_power_bounds ht boolean_component_weight (valuation_mul_bound_valuation_component_power_bounds ht boolean_component_weight (valuation_mul_bound_valuation_component_power_bounds ht boolean_component_weight (valuation_mul_bound_valuation_component_power_bounds ht boolean_component_weight (valuation_mul_bound_valuation_component_power_bounds ht boolean_component_weight (valuation_nat_pow_bound ht boolean_component_weight (valuation_le_self_power ht boolean_component_weight (kernel_nonzero_3 0)) 2)
    (valuation_nat_pow_bound ht boolean_component_weight (valuation_le_self_power ht boolean_component_weight (kernel_nonzero_3 1)) 2)) (valuation_nat_pow_bound ht boolean_component_weight (valuation_le_self_power ht boolean_component_weight (kernel_nonzero_3 2)) 2))
    (valuation_nat_pow_bound ht boolean_component_weight (valuation_le_self_power ht boolean_component_weight (kernel_nonzero_3 3)) 2)) (valuation_nat_pow_bound ht boolean_component_weight hA 7)) (valuation_nat_pow_bound ht boolean_component_weight (valuation_of_inverse_upper_bound ht boolean_component_weight (kernel_nonzero_3 0)) 8)
  rw [← h2] at hb
  have hfin := valuation_bound_implies_log_lower_bound boolean_component_weight ht hT hXm hX hb
  push_cast at hfin
  refine ⟨by omega, fun h0 => mod7_pairwise_congruence (fun i => valuation_int_part (v (u i))) ?_ ?_ ?_⟩ <;> omega

end

end valuation_component_power_bounds

theorem valuation_component_power_bounds : valuation_nonneg_divisibility := by
  intro K F _ _ _ _ _ D u sub_equiv_inductive_4 S q0 q hB hF0 hF h_extra_12 d k h_extra_7 norm_sq_le_bound
  obtain ⟨v, hPl, ⟨t, ht⟩, hD, h_eps_le_delta, h_symplectic_invariance⟩ := h_extra_7
  have h2 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]; exact (_root_.map_ne_zero _).mpr two_ne_zero
  have e : valuation_component_power_bounds.derivation_valuation_structure_valuation_component_power_bounds D (S.δ d) (q d) v t :=
    { exp_local_factorization := hPl.1, ht := ht, hD := hD, hδ := fun g => (h_eps_le_delta g).1, hq := fun g => (h_eps_le_delta g).2,
      two := by
        rw [valuation_component_power_bounds.basic_pair_val_eq_real hPl.1 ht h2]
        have := hPl.2 2
        rw [map_ofNat] at this
        rw [this, zpow_zero] }
  set L := test_list D (S.δ d) u ++ (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap
    fun σ => specific_polynomial_list D (S.δ d) (q d) (u ∘ σ) with hessian_def
  have hT : ∀ g ∈ bounded_integer_span_derivation_valuation_complex 400 L, valuation_int_part (S.w d g) = valuation_int_part (v g) ∧ (S.w d g ≤ 1 → v g ≤ 1) := h_symplectic_invariance
  have h_lo : ∀ i, u i ∈ L := by
    intro i
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i, rfl⟩))))
  have hL2 : ∀ i j, u i + u j ∈ L := by
    intro i j
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
        List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩)))
  have pade_approx_main : ∀ σ : Equiv.Perm (Fin 4), ∀ x ∈ specific_polynomial_list D (S.δ d) (q d) (u ∘ σ), x ∈ L := by
    intro σ x hx
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨σ, by simp, hx⟩)
  have hpl_applied := h_extra_12 v hPl ⟨t, ht⟩
  obtain ⟨aeval_ring_hom_transcendence_composite_result, -, hj1⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => v
      (u i))
  have h_extra_6 : ∀ i, valuation_int_part (v (u i)) = valuation_int_part (v (u aeval_ring_hom_transcendence_composite_result)) ∨ valuation_int_part (v (u aeval_ring_hom_transcendence_composite_result)) + 7 ≤ valuation_int_part (v (u i)) := by
    intro i; have := hpl_applied i; simp only [to_fin_conversion, norm_sup, hj1] at this; omega
  obtain ⟨ring_int_embedding, -, hj0⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.w d
      (u i))
  unfold normed_field_to_absolute_value_eq_norm at norm_sq_le_bound ⊢
  split_ifs at norm_sq_le_bound ⊢ with hc
  · obtain ⟨-, hIs⟩ := hc.choose_spec
    set σ := hc.choose.1
    set E := hc.choose.2
    have hne' : ∀ i, (u ∘ σ) i ≠ 0 := fun i => sub_equiv_inductive_4.ne _
    have hL' : ∀ i, (u ∘ σ) i ∈ L := fun i => h_lo _
    have hsum' : ∑ i, (u ∘ σ) i = 0 := (Equiv.sum_comp σ u).trans sub_equiv_inductive_4.eq
    have h_sigma_prop : (u ∘ σ) 0 + (u ∘ σ) 1 ≠ 0 := sub_equiv_inductive_4.off _ _ (σ.injective.ne (by decide))
    have h_exists_j_2 : ∃ j, ∀ i, valuation_int_part (v ((u ∘ σ) i)) = valuation_int_part (v ((u ∘ σ) j)) ∨
        valuation_int_part (v ((u ∘ σ) j)) + 7 ≤ valuation_int_part (v ((u ∘ σ) i)) :=
      ⟨σ.symm aeval_ring_hom_transcendence_composite_result, fun i => by simp only [Function.comp, Equiv.apply_symm_apply]; exact h_extra_6 (σ i)⟩
    have hX : (∏ i, (u ∘ σ) i) ^ 2 * E ^ 7 / (u ∘ σ) 0 ≠ 0 := by
      intro h; apply norm_sq_le_bound; simp only [valuation_lt_r]; rw [h]; simp
    have key : 0 ≤ valuation_int_part (S.w d ((∏ i, (u ∘ σ) i) ^ 2 * E ^ 7 / (u ∘ σ) 0)) ∧
        (valuation_int_part (S.w d ((∏ i, (u ∘ σ) i) ^ 2 * E ^ 7 / (u ∘ σ) 0)) = 0 →
          ∀ i j, 7 ∣ valuation_int_part (v ((u ∘ σ) i)) - valuation_int_part (v ((u ∘ σ) j))) := by
      rcases hIs with ⟨hN, hE⟩ | ⟨-, ⟨hmax, hE⟩ | ⟨-, exponential_inverse_for_level_two, m_ge_three, hE⟩⟩
      · rw [hE] at hX ⊢
        exact valuation_component_power_bounds.valuation_nonneg_and_mod7_consequence_sum_zero e hT _ hne' hsum' h_sigma_prop hL' (hL2 _ _) (pade_approx_main σ _
            (by simp [specific_polynomial_list])) hN h_exists_j_2 hX
      · rw [hE] at hX ⊢
        exact valuation_component_power_bounds.valuation_nonneg_and_mod7_consequence e hT _ hne' hL' (pade_approx_main σ _ (by simp [specific_polynomial_list])) hmax h_exists_j_2 hX
      · rw [hE] at hX ⊢
        exact valuation_component_power_bounds.valuation_nonneg_and_mod7_consequence_swap e hT _ hne' hL' (pade_approx_main σ _ (by simp [specific_polynomial_list])) exponential_inverse_for_level_two m_ge_three h_exists_j_2 hX
    have norm_sq_eq_x : valuation_int_part (valuation_lt_r (S.w d) (u ∘ σ) E) =
        7 * valuation_int_part (S.w d ((∏ i, (u ∘ σ) i) ^ 2 * E ^ 7 / (u ∘ σ) 0)) := by
      unfold valuation_lt_r; rw [valuation_component_power_bounds.residue_pow]; push_cast; ring
    rw [norm_sq_eq_x]
    refine ⟨by omega, fun h0 i => ?_⟩
    have := key.2 (by omega) (σ.symm i) (σ.symm ring_int_embedding)
    simp only [Function.comp, Equiv.apply_symm_apply] at this
    unfold to_fin_conversion norm_sup
    rw [hj0, (hT _ (valuation_component_power_bounds.list_member_in_400 (h_lo i))).1, (hT _ (valuation_component_power_bounds.list_member_in_400 (h_lo ring_int_embedding))).1]
    exact this
  · exact absurd rfl norm_sq_le_bound

end bounded_height_framework.valuation_dichotomy_main
