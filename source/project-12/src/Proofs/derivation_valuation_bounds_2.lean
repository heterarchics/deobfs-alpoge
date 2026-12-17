import Proofs.polynomial_valuation_dichotomy

noncomputable section

namespace bounded_height_framework.valuation_dichotomy_main

open bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework Polynomial Equiv
open Classical

namespace all_key_properties_conjunction

variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
  (w : Valuation F Γ) (δ q : F → F)

theorem valuation_congruence_valuation_bounds_for_derivations {x y : F} {A : Γ} (e : x = y) (h : w y ≤ A) : w x ≤ A := e ▸ h

theorem valuation_mul_bound_valuation_bounds_for_derivations {x y : F} {A B : Γ} (hx : w x ≤ A) (hy : w y ≤ B) : w (x * y) ≤ A * B := by
  rw [map_mul]; exact mul_le_mul' hx hy

theorem valuation_div_two_bound_valuation_bounds_for_derivations {x y : F} (h2 : (2 : F) ≠ 0) (hx : w x ≤ w 2) (hy : w y ≤ w 2) :
    w (x * y / 2) ≤ w 2 := by
  rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 h2), map_mul]
  exact mul_le_mul' hx hy

theorem valuation_quadratic_ratio_bound (hF : q_add_mul_structure w δ q) {h : F} (hh : h ≠ 0) : w (q h / h ^ 2) ≤ 1 := by
  rw [map_div₀, div_le_one₀ ((Valuation.pos_iff w).2 (pow_ne_zero 2 hh)), map_pow]
  exact hF.bound h

theorem delta_one_bound_valuation_bounds_for_derivations (hmul : ∀ a b, w (δ (a * b) - a * δ b - b * δ a) ≤ w 2 * (w a * w b)) :
    w (δ 1) ≤ w 2 := by
  have := hmul 1 1
  simp only [mul_one, one_mul, map_one] at this
  exact valuation_congruence_valuation_bounds_for_derivations w (by ring) ((Valuation.map_neg w _).trans_le this)

theorem q_one_identity_bound (hF : q_add_mul_structure w δ q) : w (q 1 - q 1 - q 1 - ((δ 1 - δ 1 - δ 1) / 2) ^ 2) ≤ w 2 := by
  have := hF.mul 1 1
  simp only [mul_one, one_mul, one_pow, map_one] at this
  exact this

theorem product_bound_valuation_bounds_for_derivations (h2 : (2 : F) ≠ 0)
    (hmul : ∀ a b, w (δ (a * b) - a * δ b - b * δ a) ≤ w 2 * (w a * w b))
    (hF : q_add_mul_structure w δ q) {g h g' : F} (hg : g ≠ 0) (hh : h ≠ 0) (hg' : g' ≠ 0) :
    w (submodule_x D δ q (g * g') h - submodule_x D δ q g h - submodule_x D δ q g' h) ≤
      w 2 * max (size D w δ g h) (size D w δ g' h) ^ 2 := by
  set S := max (size D w δ g h) (size D w δ g' h) with hS
  have hs1 : max (w (delta_symbol_half D δ g h)) (max (w (derivative_ratio_valuation_dichotomy_main D g)) (w (derivative_ratio_valuation_dichotomy_main D h))) ≤ S := le_max_left _ _
  have pfaffian_as_determinant_of_submatrix : max (w (delta_symbol_half D δ g' h)) (max (w (derivative_ratio_valuation_dichotomy_main D g')) (w (derivative_ratio_valuation_dichotomy_main D h))) ≤ S := le_max_right _ _
  have left_kernel_of_one_minus_eps : w (delta_symbol_half D δ g h) ≤ S := (le_max_left _ _).trans hs1
  have hJ' : w (delta_symbol_half D δ g' h) ≤ S := (le_max_left _ _).trans pfaffian_as_determinant_of_submatrix
  have ha : w (derivative_ratio_valuation_dichotomy_main D g) ≤ S := ((le_max_left _ _).trans (le_max_right _ _)).trans hs1
  have ha' : w (derivative_ratio_valuation_dichotomy_main D g') ≤ S := ((le_max_left _ _).trans (le_max_right _ _)).trans pfaffian_as_determinant_of_submatrix
  have hb : w (derivative_ratio_valuation_dichotomy_main D h) ≤ S := ((le_max_right _ _).trans (le_max_right _ _)).trans hs1
  obtain ⟨ε, hε⟩ : ∃ ε, ε = (δ (g * g') - g * δ g' - g' * δ g) / (g * g') := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = (q (g * g') - g ^ 2 * q g' - g' ^ 2 * q g -
      ((δ (g * g') - g * δ g' - g' * δ g) / 2) ^ 2) / (g * g') ^ 2 := ⟨_, rfl⟩
  have key : submodule_x D δ q (g * g') h - submodule_x D δ q g h - submodule_x D δ q g' h =
      2 * (delta_symbol_half D δ g h * delta_symbol_half D δ g' h) + ε * ε / 2 * (derivative_ratio_valuation_dichotomy_main D h * derivative_ratio_valuation_dichotomy_main D h) +
      ε * ((delta_symbol_half D δ g h + delta_symbol_half D δ g' h) * derivative_ratio_valuation_dichotomy_main D h) + R * (derivative_ratio_valuation_dichotomy_main D h * derivative_ratio_valuation_dichotomy_main D h) +
      2 * (q h / h ^ 2 * (derivative_ratio_valuation_dichotomy_main D g * derivative_ratio_valuation_dichotomy_main D g')) := by
    subst hε hR
    simp only [submodule_x, delta_symbol_half, symbol, derivative_ratio_valuation_dichotomy_main, Derivation.leibniz, smul_eq_mul]
    field_simp
    ring
  have epsilon_minus_one_mem : w ε ≤ w 2 := by
    rw [hε, map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 (mul_ne_zero hg hg')), map_mul]
    exact hmul g g'
  have hR1 : w R ≤ w 2 := by
    rw [hR, map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 (pow_ne_zero 2 (mul_ne_zero hg hg'))),
      map_pow, map_mul]
    exact hF.mul g g'
  rw [key, sq S]
  refine w.map_add_le (w.map_add_le (w.map_add_le (w.map_add_le ?_ ?_) ?_) ?_) ?_
  · exact valuation_mul_bound_valuation_bounds_for_derivations w le_rfl (valuation_mul_bound_valuation_bounds_for_derivations w left_kernel_of_one_minus_eps hJ')
  · exact valuation_mul_bound_valuation_bounds_for_derivations w (valuation_div_two_bound_valuation_bounds_for_derivations w h2 epsilon_minus_one_mem epsilon_minus_one_mem) (valuation_mul_bound_valuation_bounds_for_derivations w hb hb)
  · exact valuation_mul_bound_valuation_bounds_for_derivations w epsilon_minus_one_mem (valuation_mul_bound_valuation_bounds_for_derivations w (w.map_add_le left_kernel_of_one_minus_eps hJ') hb)
  · exact valuation_mul_bound_valuation_bounds_for_derivations w hR1 (valuation_mul_bound_valuation_bounds_for_derivations w hb hb)
  · simpa only [one_mul] using valuation_mul_bound_valuation_bounds_for_derivations w le_rfl (valuation_mul_bound_valuation_bounds_for_derivations w (valuation_quadratic_ratio_bound w δ q hF hh) (valuation_mul_bound_valuation_bounds_for_derivations w ha ha'))

theorem neg_one_bound_valuation_bounds_for_derivations (h2 : (2 : F) ≠ 0)
    (bound_add_diophantine_approximation_bounds_7 : ∀ a b, w (δ (a + b) - δ a - δ b) ≤ w 2 * max (w a) (w b))
    (hmul : ∀ a b, w (δ (a * b) - a * δ b - b * δ a) ≤ w 2 * (w a * w b))
    (hF : q_add_mul_structure w δ q) {h : F} (hh : h ≠ 0) :
    w (submodule_x D δ q (-1) h - derivative_ratio_valuation_dichotomy_main D h ^ 2) ≤ w 2 * w (derivative_ratio_valuation_dichotomy_main D h) ^ 2 := by
  have moller_character_formula : δ 0 = 0 := by
    have := bound_add_diophantine_approximation_bounds_7 0 0
    simp only [add_zero, map_zero, max_self, mul_zero] at this
    have h0 := (Valuation.zero_iff w).1 (le_antisymm this zero_le)
    linear_combination -h0
  have zero_character_bounded_denominator : q 0 = 0 := by
    have := hF.bound 0
    rw [map_zero, zero_pow two_ne_zero] at this
    exact (Valuation.zero_iff w).1 (le_antisymm this zero_le)
  have moller_column_decomposition := delta_one_bound_valuation_bounds_for_derivations w δ hmul
  have hdm : w (δ (-1)) ≤ w 2 := by
    have := bound_add_diophantine_approximation_bounds_7 1 (-1)
    simp only [add_neg_cancel, moller_character_formula, Valuation.map_neg, map_one, max_self, mul_one] at this
    exact valuation_congruence_valuation_bounds_for_derivations w (by ring : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1)
      (w.map_sub_le ((Valuation.map_neg w _).trans_le this) moller_column_decomposition)
  have hA1 := hF.add 1 (-1)
  simp only [add_neg_cancel, moller_character_formula, zero_character_bounded_denominator, Valuation.map_neg, map_one, max_self, one_pow, mul_one,
    one_mul] at hA1
  have hE : w ((δ (-1) / 2) ^ 2 + q (-1) - 1) ≤ w 2 :=
    valuation_congruence_valuation_bounds_for_derivations w (by field_simp; ring : (δ (-1) / 2) ^ 2 + q (-1) - 1 =
      -(0 - q 1    - q (-1) - -1 - ((0 - δ 1 - δ (-1)) / 2) ^ 2) +
        (q 1 -     q 1 - q 1 - ((δ 1 - δ 1 - δ 1) / 2) ^ 2) - δ 1 * δ (-1) / 2)
      (w.map_sub_le (w.map_add_le ((Valuation.map_neg w _).trans_le hA1) (q_one_identity_bound w δ q hF))
        (valuation_div_two_bound_valuation_bounds_for_derivations w h2 moller_column_decomposition hdm))
  have key : submodule_x D δ q (-1) h - derivative_ratio_valuation_dichotomy_main D h ^ 2 =
      ((δ (-1) / 2) ^ 2 + q (-1) - 1) * derivative_ratio_valuation_dichotomy_main D h ^ 2 := by
    simp only [submodule_x, delta_symbol_half, symbol, derivative_ratio_valuation_dichotomy_main, map_neg, Derivation.map_one_eq_zero, neg_zero]
    field_simp
    ring
  rw [key, map_mul, map_pow]
  exact mul_le_mul' hE le_rfl

theorem diag_bound (hF : q_add_mul_structure w δ q) {h : F} (hh : h ≠ 0) :
    w (submodule_x D δ q h h - derivative_ratio_valuation_dichotomy_main D h ^ 2) ≤ w 2 * w (derivative_ratio_valuation_dichotomy_main D h) ^ 2 := by
  have key : submodule_x D δ q h h - derivative_ratio_valuation_dichotomy_main D h ^ 2 = 2 * (q h / h ^ 2) * derivative_ratio_valuation_dichotomy_main D h ^ 2 := by
    simp only [submodule_x, delta_symbol_half, symbol, derivative_ratio_valuation_dichotomy_main]
    field_simp
    ring
  rw [key, map_mul, map_mul, map_pow]
  exact mul_le_mul' (mul_le_of_le_one_right' (valuation_quadratic_ratio_bound w δ q hF hh)) le_rfl

theorem perturbation_bound_valuation_bounds_for_derivations (h2 : (2 : F) ≠ 0)
    (bound_add_diophantine_approximation_bounds_7 : ∀ a b, w (δ (a + b) - δ a - δ b) ≤ w 2 * max (w a) (w b))
    (hmul : ∀ a b, w (δ (a * b) - a * δ b - b * δ a) ≤ w 2 * (w a * w b))
    (hF : q_add_mul_structure w δ q) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) (norm_le_one_2 : w h ≤ 1)
    (hH : w (1 + h) = 1) :
    w ((1 + h) ^ 2 * submodule_x D δ q g (1 + h) - h ^ 2 * submodule_x D δ q g h -
      h * derivative_ratio_valuation_dichotomy_main D g * (derivative_ratio_valuation_dichotomy_main D h - derivative_ratio_valuation_dichotomy_main D g)) ≤
      w 2 * max (w (delta_symbol_half D δ g (1 + h))) (w (derivative_ratio_valuation_dichotomy_main D g)) * w (derivative_ratio_valuation_dichotomy_main D g) := by
  have h_alg_indep_apply : (1 + h) ≠ 0 := by
    intro e; rw [e, map_zero] at hH; exact zero_ne_one hH
  have moller_column_decomposition := delta_one_bound_valuation_bounds_for_derivations w δ hmul
  have hmax : max (w 1) (w h) = 1 := by rw [map_one]; exact max_eq_left norm_le_one_2
  have he : w (δ (1 + h) - δ 1 - δ h) ≤ w 2 := by
    have := bound_add_diophantine_approximation_bounds_7 1 h; rwa [hmax, mul_one] at this
  have hA := hF.add 1 h
  rw [hmax, one_pow, mul_one, one_mul] at hA
  obtain ⟨e, e_def⟩ : ∃ e, e = δ (1 + h) - δ 1 - δ h := ⟨_, rfl⟩
  obtain ⟨A, set_a_def⟩ : ∃ A, A = q (1 + h) - q 1 - q h - h - ((δ (1 + h) - δ 1 - δ h) / 2) ^ 2 :=
    ⟨_, rfl⟩
  obtain ⟨B, filter_set⟩ : ∃ B, B = q 1 - q 1 - q 1 - ((δ 1 - δ 1 - δ 1) / 2) ^ 2 := ⟨_, rfl⟩
  have key : (1 + h) ^ 2 * submodule_x D δ q g (1 + h) - h ^ 2 * submodule_x D δ q g h -
      h * derivative_ratio_valuation_dichotomy_main D g * (derivative_ratio_valuation_dichotomy_main D h - derivative_ratio_valuation_dichotomy_main D g) =
      -((1 + h) * delta_symbol_half D δ g (1 + h) * (δ 1 + e) * derivative_ratio_valuation_dichotomy_main D g) +
        (A - B + 2 * h - δ 1 * (δ 1 + e) / 2) * derivative_ratio_valuation_dichotomy_main D g ^ 2 := by
    subst e_def set_a_def filter_set
    simp only [submodule_x, delta_symbol_half, symbol, derivative_ratio_valuation_dichotomy_main, map_add, Derivation.map_one_eq_zero, zero_add]
    field_simp
    ring
  have hde : w (δ 1 + e) ≤ w 2 := w.map_add_le moller_column_decomposition (e_def ▸ he)
  have h2h : w (2 * h) ≤ w 2 := by rw [map_mul]; exact mul_le_of_le_one_right' norm_le_one_2
  have hc : w (A - B + 2 * h - δ 1 * (δ 1 + e) / 2) ≤ w 2 :=
    w.map_sub_le (w.map_add_le (w.map_sub_le (set_a_def ▸ hA) (filter_set ▸ q_one_identity_bound w δ q hF)) h2h)
      (valuation_div_two_bound_valuation_bounds_for_derivations w h2 moller_column_decomposition hde)
  rw [key]
  refine w.map_add_le ((Valuation.map_neg w _).trans_le ?_) ?_
  · calc _ ≤ 1 * max (w (delta_symbol_half D δ g (1 + h))) (w (derivative_ratio_valuation_dichotomy_main D g)) * w 2 * w (derivative_ratio_valuation_dichotomy_main D g) :=
          valuation_mul_bound_valuation_bounds_for_derivations w (valuation_mul_bound_valuation_bounds_for_derivations w (valuation_mul_bound_valuation_bounds_for_derivations w hH.le (le_max_left _ _)) hde) le_rfl
      _ = _ := by rw [one_mul, mul_comm (max _ _) (w 2)]
  · calc _ = w (A - B + 2 * h - δ 1 * (δ 1 + e) / 2) * (w (derivative_ratio_valuation_dichotomy_main D g) * w (derivative_ratio_valuation_dichotomy_main D g)) := by
          rw [map_mul, map_pow, sq]
      _ ≤ w 2 * (max (w (delta_symbol_half D δ g (1 + h))) (w (derivative_ratio_valuation_dichotomy_main D g)) * w (derivative_ratio_valuation_dichotomy_main D g)) :=
          mul_le_mul' hc (mul_le_mul' (le_max_right _ _) le_rfl)
      _ = _ := (mul_assoc _ _ _).symm

end all_key_properties_conjunction

theorem all_key_properties_conjunction : entropy_admissibility := by
  intro K F _ _ _ _ _ D u _ w δ q _ hA hF g h g' hg hh hg'
  have left_factor_ne_zero : (2 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).2 (two_ne_zero (α := K))
    rwa [map_ofNat] at this
  have bound_add_diophantine_approximation_bounds_7 : ∀ a b, w (δ (a + b) - δ a - δ b) ≤ w 2 * max (w a) (w b) := fun a b => by
    have := hA.add a b; rwa [Nat.cast_ofNat] at this
  have hmul : ∀ a b, w (δ (a * b) - a * δ b - b * δ a) ≤ w 2 * (w a * w b) := fun a b => by
    have := hA.mul a b; rwa [Nat.cast_ofNat] at this
  exact ⟨all_key_properties_conjunction.product_bound_valuation_bounds_for_derivations D w δ q left_factor_ne_zero hmul hF hg hh hg',
    all_key_properties_conjunction.neg_one_bound_valuation_bounds_for_derivations D w δ q left_factor_ne_zero bound_add_diophantine_approximation_bounds_7 hmul hF hh, all_key_properties_conjunction.diag_bound D w δ q hF hh,
    fun norm_le_one_2 hH => all_key_properties_conjunction.perturbation_bound_valuation_bounds_for_derivations D w δ q left_factor_ne_zero bound_add_diophantine_approximation_bounds_7 hmul hF hg hh norm_le_one_2 hH⟩

end bounded_height_framework.valuation_dichotomy_main
