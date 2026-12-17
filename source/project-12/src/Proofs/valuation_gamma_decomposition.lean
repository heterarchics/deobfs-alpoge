import Proofs.diophantine_valuation_bounds

noncomputable section

namespace bounded_height_framework.valuation_family_main_theorem

open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework IntermediateField

namespace value_group_decomposition_and_root_selection

theorem gamma_decomposition_via_lex {γ : Γ} (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (log_cubed_bound γ, -valuation_int_part γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp [log_cubed_bound, valuation_int_part]

theorem gamma_injective_on_components {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : log_cubed_bound γ = log_cubed_bound γ') (ho : valuation_int_part γ = valuation_int_part γ') :
    γ = γ' := by
  rw [gamma_decomposition_via_lex h, gamma_decomposition_via_lex h', hl, ho]

theorem gamma_order_anti_lex {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : log_cubed_bound γ = log_cubed_bound γ') :
    γ ≤ γ' ↔ valuation_int_part γ' ≤ valuation_int_part γ := by
  have e : γ ≤ γ' ↔ toLex (log_cubed_bound γ, -valuation_int_part γ) ≤ toLex (log_cubed_bound γ', -valuation_int_part γ') := by
    conv_lhs => rw [gamma_decomposition_via_lex h, gamma_decomposition_via_lex h']
    rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  rw [e, Prod.Lex.toLex_le_toLex]
  constructor
  · rintro (h1 | ⟨-, h2⟩)
    · exact absurd hl (ne_of_lt h1)
    · omega
  · intro h2
    exact Or.inr ⟨hl, by omega⟩

theorem valuation_zero_when_nonneg {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex p K F D) (g : F) (h : ∀ d, 0 ≤ valuation_int_part (S.w d g)) (d : S.Dir) :
    valuation_int_part (S.w d g) = 0 := by
  by_contra kernel_nonzero_3
  have hp := finsum_pos h ⟨d, lt_of_le_of_ne (h d) (Ne.symm kernel_nonzero_3)⟩ (S.fin g)
  rw [S.sum g] at hp
  exact lt_irrefl _ hp

theorem valuation_of_algebraMap_equals_base {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex p K F D) (d : S.Dir) (c : K) :
    S.w d (algebraMap K F c) = S.base_valuation (algebraMap K F c) := by
  by_cases hc : c = 0
  · simp [hc]
  have h0 : algebraMap K F c ≠ 0 := (map_ne_zero _).mpr hc
  exact gamma_injective_on_components (by simpa using h0) (by simpa using h0) (S.size d _) (by rw [S.const d c, S.valuation_int_zero])

theorem valuation_of_two_lt_one_value_group_decomposition_and_root_selection {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) : S.w d 2 < 1 := by
  have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  rw [e, valuation_of_algebraMap_equals_base S d, ← e]
  exact_mod_cast S.small

theorem root_selection_and_uniqueness (h_module_ext : Choice) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (ζ : F)
    (hz : ζ ^ 8 = -1) (hs : sub_equiv_inductive D a) (d : S.Dir) (q : Fin 3 × Bool) :
    sub_equiv_inductive D (permuted_b a ζ q) ∧ (def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a ζ q) →
      case_split_max_value D (S.w d) (S.δ d) a ζ = def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) (permuted_b a ζ q) ∧
      case_split_companion_value D (S.w d) (S.δ d) a ζ = conditional_bound_or_sup D (S.w d) (S.δ d) (permuted_b a ζ q) ∧
      ∀ q', def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a ζ q') → q'.1 = q.1) :=
  h_module_ext K F D (S.w d) (S.δ d) a ζ (valuation_of_two_lt_one_value_group_decomposition_and_root_selection S d) (S.ap d) hz hs q

theorem nondegeneracy_conditions_value_group_decomposition_and_root_selection {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w : Valuation F Γ} {δ : F → F} {b : Fin 4 → F} {X : Γ} (morphism_evaluation_at_points : exists_transformed_bound D w δ b X)
    (hF : ¬ normalization_structure D w δ b X) : term_ajacic w b ≠ min_pair_ratio w b ^ 8 ∧ w (def_valuation_family_main_theorem_3 D δ b) ≠ X :=
  ⟨fun h => hF ⟨morphism_evaluation_at_points, Or.inl h⟩, fun h => hF ⟨morphism_evaluation_at_points, Or.inr h⟩⟩

def definition_value_group_decomposition_and_root_selection_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (c : Fin 4 → F) : F :=
  lam D c * (pairwise_wronskian D c 1 0 / (c 0 * c 1)) * (c 0 / c 1) ^ 8 * (c 1 / c 3) ^ 4

def definition_value_group_decomposition_and_root_selection_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (c : Fin 4 → F) : F :=
  lam D c * (pairwise_wronskian D c 3 2 / (c 2 * c 3)) * (c 2 / c 3) ^ 8 / (c 1 / c 3) ^ 4

theorem equals_X_squared {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ) (h2 : def_valuation_family_main_theorem_10 D w δ c = X ^ 2)
    (hA : (cross_pair_norm D w c * pair_sup D w c) ^ 2 < X ^ 2) (hnb : term_ajacic w c < term_qmmesj w c ^ 8)
    (hE : w (def_valuation_family_main_theorem_3 D δ c) ^ 2 < X ^ 2) : term_hjnnub D w c = X ^ 2 := by
  unfold def_valuation_family_main_theorem_10 at h2
  rw [ite_cond_eq_true _ _ (eq_true hnb)] at h2
  have hle : term_hjnnub D w c ≤ X ^ 2 := by
    rw [← h2]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  rcases lt_or_ge (term_hjnnub D w c) (X ^ 2) with hlt | independent_on_Z
  · have h := max_lt (max_lt hA hlt) hE
    rw [h2] at h
    exact absurd h (lt_irrefl _)
  · exact le_antisymm hle independent_on_Z

theorem sq_bound_from_scaled_lt_one {t t2 X : Γ} (h2 : t2 < 1) (hX : X ≠ 0) (ht : t ≤ t2 * X) :
    t ^ 2 < X ^ 2 := by
  have h1 : t2 * X < X := by
    have := mul_lt_mul_of_pos_right h2 (zero_lt_iff.mpr hX)
    simpa using this
  exact pow_lt_pow_left₀ (lt_of_le_of_lt ht h1) zero_le two_ne_zero

theorem symbol_factorization_under_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (hd : def_valuation_family_main_theorem_10 D w δ c ≤ (w 2 * (term_qmmesj w c * pair_sup D w c) ^ 2) ^ 2) :
    conditional_bound_or_sup D w δ c = cross_pair_norm D w c * pair_sup D w c := by
  simp only [conditional_bound_or_sup, hd, ↓reduceIte]

namespace valuation_eighth_power_bounds

theorem valuation_eighth_root_approximation {F : Type} [Field F] (w : Valuation F Γ) (B : F)
    (h2 : w 2 < 1) (hw : w (B ^ 8 - 1) < 1) : w (B - 1) < 1 := by
  have hB : w B ≤ 1 := by
    by_contra h
    push_neg at h
    have z_sub_x_ne_zero : w 1 < w (B ^ 8) := by
      rw [Valuation.map_one, Valuation.map_pow]; exact one_lt_pow₀ h (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left w z_sub_x_ne_zero, Valuation.map_pow] at hw
    exact absurd hw (not_lt.mpr (one_lt_pow₀ h (by norm_num)).le)
  have hBi : B ∈ w.integer := (Valuation.mem_integer_iff w B).mpr hB
  have t : ∀ (n : ℤ) (k : ℕ), (n : F) * B ^ k ∈ w.integer := fun n k =>
    mul_mem (intCast_mem _ n) (pow_mem hBi k)
  have hP : ((1 : ℤ) : F) * B ^ 0 + ((-4 : ℤ) : F) * B ^ 1 + ((14 : ℤ) : F) * B ^ 2 +
      ((-28 : ℤ) : F) * B ^ 3 + ((35 : ℤ) : F) * B ^ 4 + ((-28 : ℤ) : F) * B ^ 5 +
      ((14 : ℤ) : F) * B ^ 6 + ((-4 : ℤ) : F) * B ^ 7 ∈ w.integer :=
    add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (t _ _) (t _ _)) (t _ _))
      (t _ _)) (t _ _)) (t _ _)) (t _ _)) (t _ _)
  rw [Valuation.mem_integer_iff] at hP
  have key : (B - 1) ^ 8 = (B ^ 8 - 1) + 2 * (((1 : ℤ) : F) * B ^ 0 + ((-4 : ℤ) : F) * B ^ 1 +
      ((14 : ℤ) : F) * B ^ 2 + ((-28 : ℤ) : F) * B ^ 3 + ((35 : ℤ) : F) * B ^ 4 +
      ((-28 : ℤ) : F) * B ^ 5 + ((14 : ℤ) : F) * B ^ 6 + ((-4 : ℤ) : F) * B ^ 7) := by
    push_cast; ring
  have z_sub_x_ne_zero : w ((B - 1) ^ 8) < 1 := by
    rw [key]
    refine Valuation.map_add_lt w hw ?_
    rw [Valuation.map_mul]
    calc w 2 * _ ≤ w 2 * 1 := mul_le_mul_right hP _
      _ < 1 := by rw [mul_one]; exact h2
  rw [Valuation.map_pow] at z_sub_x_ne_zero
  exact (pow_lt_one_iff_of_nonneg zero_le (by norm_num)).mp z_sub_x_ne_zero

theorem symbol_eighth_power_identity {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (B b : F) (hB : B ≠ 0) (hb : b ≠ 0) (h1 : B ^ 8 ≠ 1) :
    (B ^ 8 - 1) / 2 * symbol D δ (B ^ 8 - 1) b - 4 * B ^ 8 * symbol D δ B b -
      (B ^ 4 - 1) * (D b / b) =
      (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) * (D b / b) := by
  have hβ : B ^ 8 - 1 ≠ 0 := sub_ne_zero.mpr h1
  have h_9 : (2 : F) ≠ 0 := by
    have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [e]; exact (map_ne_zero _).mpr two_ne_zero
  have hD : D (B ^ 8 - 1) = 8 * B ^ 7 * D B := by
    rw [map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero, sub_zero, nsmul_eq_mul,
      smul_eq_mul]
    push_cast; ring
  unfold symbol
  rw [hD]
  field_simp
  ring

theorem symbol_eighth_power_valuation_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient)
    (h2 : w 2 < 1) (hap : approximation_sequence 2 w δ) (B b : F) (hB : B ≠ 0) (hb : b ≠ 0) (h1 : B ^ 8 ≠ 1)
    (hw : w (B ^ 8 - 1) < 1) :
    w ((B ^ 8 - 1) / 2 * symbol D δ (B ^ 8 - 1) b - 4 * B ^ 8 * symbol D δ B b -
      (B ^ 4 - 1) * (D b / b)) ≤
      w (D b / b) * max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1))) := by
  rw [symbol_eighth_power_identity D δ B b hB hb h1, Valuation.map_mul]
  exact (mul_comm _ _).trans_le (mul_le_mul_right
    ((polynomial_evaluation_main_result K F w δ h2 hap).2 B (valuation_eighth_root_approximation w B h2 hw)) _)

theorem derivation_quotient_log_rule_valuation_eighth_power_bounds {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x / y) / (x / y) = D x / x - D y / y := by
  have h := D.leibniz (x / y) y
  rw [div_mul_cancel₀ x hy, smul_eq_mul, smul_eq_mul] at h
  rw [h]
  field_simp
  ring

theorem delta_quotient_approximation_bound_valuation_eighth_power_bounds {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : approximation_sequence 2 w δ) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ x / x - δ y / y - δ (x / y) / (x / y)) ≤ w 2 := by
  have h := hap.mul (x / y) y
  rw [div_mul_cancel₀ x hy, ← map_mul, div_mul_cancel₀ x hy] at h
  have e : δ x / x - δ y / y - δ (x / y) / (x / y) =
      (δ x - x / y * δ y - y * δ (x / y)) / x := by
    field_simp
  have hwx : w x ≠ 0 := (Valuation.ne_zero_iff w).mpr hx
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.mpr hwx)]
  simpa using h

theorem linear_combination_valuation_bound_valuation_eighth_power_bounds {F : Type} [Field F] (w : Valuation F Γ) (s x y e f : F)
    (he : w e ≤ w 2) (hf : w f ≤ w 2) :
    w (4 * s + 4 * (x * e - f * y)) ≤ max (w (4 * s)) (w 8 * max (w x) (w y)) := by
  refine le_trans (Valuation.map_add w _ _) (max_le_max le_rfl ?_)
  have z_sub_x_ne_zero : (8 : F) = 4 * 2 := by norm_num
  rw [map_mul, z_sub_x_ne_zero, map_mul, mul_assoc]
  refine mul_le_mul_right ?_ _
  refine le_trans (Valuation.map_sub w _ _) (max_le ?_ ?_)
  · rw [map_mul, mul_comm]
    exact le_trans (mul_le_mul_left he _) (mul_le_mul_right (le_max_left _ _) _)
  · rw [map_mul]
    exact le_trans (mul_le_mul_left hf _) (mul_le_mul_right (le_max_right _ _) _)

theorem valuation_bounds_3 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ) (c : Fin 4 → F)
    (hc : ∀ k, c k ≠ 0) :
    w (scaled_cross_difference D δ c 0) ≤ w (c 1 * c 2 * c 3) * max (w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)))
        (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 2 / c 3) / (c 2 / c 3)))) ∧
      w (scaled_cross_difference D δ c 2) ≤ w (c 0 * c 1 * c 3) * max (w (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)))
        (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 0 / c 1) / (c 0 / c 1)))) := by
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  have h3 := hc 3
  have d_a_param := derivation_quotient_log_rule_valuation_eighth_power_bounds D (c 2) (c 3) h2 h3
  have fourier_transform_sum_b_identity := derivation_quotient_log_rule_valuation_eighth_power_bounds D (c 1) (c 3) h1 h3
  have dA := derivation_quotient_log_rule_valuation_eighth_power_bounds D (c 0) (c 1) h0 h1
  have eB := delta_quotient_approximation_bound_valuation_eighth_power_bounds w δ hap (c 2) (c 3) h2 h3
  have matrix_dim := delta_quotient_approximation_bound_valuation_eighth_power_bounds w δ hap (c 1) (c 3) h1 h3
  have eA := delta_quotient_approximation_bound_valuation_eighth_power_bounds w δ hap (c 0) (c 1) h0 h1
  have hB : c 2 / c 3 ≠ 0 := div_ne_zero h2 h3
  have hb : c 1 / c 3 ≠ 0 := div_ne_zero h1 h3
  have hA : c 0 / c 1 ≠ 0 := div_ne_zero h0 h1
  have derivation_basis_derivation_wronskian_galois_invariance : D (c 2 / c 3) = c 2 / c 3 * (D (c 2) / c 2 - D (c 3) / c 3) := by
    rw [← d_a_param]; field_simp
  have integrally_bounded : D (c 1 / c 3) = c 1 / c 3 * (D (c 1) / c 1 - D (c 3) / c 3) := by
    rw [← fourier_transform_sum_b_identity]; field_simp
  have derivative_extension_analytic : D (c 0 / c 1) = c 0 / c 1 * (D (c 0) / c 0 - D (c 1) / c 1) := by
    rw [← dA]; field_simp
  constructor
  · have e : scaled_cross_difference D δ c 0 = c 1 * c 2 * c 3 * (4 * symbol D δ (c 2 / c 3) (c 1 / c 3) +
        4 * (D (c 1 / c 3) / (c 1 / c 3) * (δ (c 2) / c 2 - δ (c 3) / c 3 -
          δ (c 2 / c 3) / (c 2 / c 3)) - (δ (c 1) / c 1 - δ (c 3) / c 3 -
          δ (c 1 / c 3) / (c 1 / c 3)) * (D (c 2 / c 3) / (c 2 / c 3)))) := by
      unfold scaled_cross_difference three_by_three_determinant_minor symbol
      simp only [Matrix.det_fin_three, Matrix.of_apply, Fin.succAbove, Function.comp]
      simp
      rw [derivation_basis_derivation_wronskian_galois_invariance, integrally_bounded]
      generalize δ (c 2 / c 3) = β
      generalize δ (c 1 / c 3) = γ
      field_simp
      ring
    rw [e, map_mul]
    exact mul_le_mul_right (linear_combination_valuation_bound_valuation_eighth_power_bounds w _ _ _ _ _ eB matrix_dim) _
  · have e : scaled_cross_difference D δ c 2 = -(c 0 * c 1 * c 3 * (4 * symbol D δ (c 0 / c 1) (c 1 / c 3) +
        4 * (D (c 1 / c 3) / (c 1 / c 3) * (δ (c 0) / c 0 - δ (c 1) / c 1 -
          δ (c 0 / c 1) / (c 0 / c 1)) - (δ (c 1) / c 1 - δ (c 3) / c 3 -
          δ (c 1 / c 3) / (c 1 / c 3)) * (D (c 0 / c 1) / (c 0 / c 1))))) := by
      unfold scaled_cross_difference three_by_three_determinant_minor symbol
      simp only [Matrix.det_fin_three, Matrix.of_apply, Fin.succAbove, Function.comp]
      simp
      rw [derivative_extension_analytic, integrally_bounded]
      generalize δ (c 0 / c 1) = β
      generalize δ (c 1 / c 3) = γ
      field_simp
      ring
    rw [e, Valuation.map_neg, map_mul]
    exact mul_le_mul_right (linear_combination_valuation_bound_valuation_eighth_power_bounds w _ _ _ _ _ eA matrix_dim) _

theorem max_valuation_squared_bound_valuation_eighth_power_bounds {E x a b c d R : Γ} (h : x ≤ max a (max b (max c d)))
    (ha : (E * a) ^ 2 ≤ R) (hb : (E * b) ^ 2 ≤ R) (hc : (E * c) ^ 2 ≤ R)
    (hd : (E * d) ^ 2 ≤ R) : (E * x) ^ 2 ≤ R := by
  have key : ∀ t, x ≤ t → (E * t) ^ 2 ≤ R → (E * x) ^ 2 ≤ R := fun t hx ht =>
    le_trans (pow_le_pow_left₀ zero_le (mul_le_mul_of_nonneg_left hx zero_le) 2) ht
  rcases le_max_iff.mp h with h' | h'
  · exact key _ h' ha
  rcases le_max_iff.mp h' with h' | h'
  · exact key _ h' hb
  rcases le_max_iff.mp h' with h' | h'
  · exact key _ h' hc
  · exact key _ h' hd

theorem derivation_quotient_ratio_identity_valuation_eighth_power_bounds {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (kernel_nonzero_3 : ∀ k, c k ≠ 0) (i j : Fin 4) :
    D (c i / c j) / (c i / c j) = pairwise_wronskian D c j i / (c i * c j) := by
  rw [Derivation.leibniz_div, pairwise_wronskian]
  simp only [smul_eq_mul]
  field_simp [kernel_nonzero_3 i, kernel_nonzero_3 j]

theorem main_valuation_inequality_valuation_eighth_power_bounds {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hsym : (∀ B b : F, B ≠ 0 → b ≠ 0 → B ^ 8 ≠ 1 → w (B ^ 8 - 1) < 1 →
      w ((B ^ 8 - 1) / 2 * symbol D δ (B ^ 8 - 1) b - 4 * B ^ 8 * symbol D δ B b -
        (B ^ 4 - 1) * (D b / b)) ≤
        w (D b / b) * max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1)))))
    (exists_orthogonal_nilpotent_element : ∀ c : Fin 4 → F, (∀ k, c k ≠ 0) →
      w (scaled_cross_difference D δ c 0) ≤ w (c 1 * c 2 * c 3) * max (w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)))
        (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 2 / c 3) / (c 2 / c 3)))) ∧
      w (scaled_cross_difference D δ c 2) ≤ w (c 0 * c 1 * c 3) * max (w (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)))
        (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 0 / c 1) / (c 0 / c 1)))))
    (h2 : w 2 < 1) (hap : approximation_sequence 2 w δ) (c : Fin 4 → F) (hs : sub_equiv_inductive D c)
    (hc : ∀ k, w (c k) = norm_sup w c) (hnb : term_ajacic w c < 1)
    (hla : w (pairwise_wronskian D c 1 3) = pair_sup D w c * norm_sup w c ^ 2) :
    (pair_sup D w c * extended_model D w δ c 0) ^ 2 ≤
      max (max (w (def_valuation_family_main_theorem_3 D δ c) ^ 2) (term_hjnnub D w c)) ((w 2 * pair_sup D w c ^ 2) ^ 2) := by
  have kernel_nonzero_3 := hs.ne
  have valuation_bound_submodule_2 : norm_sup w c ≠ 0 := by rw [← hc 0]; exact (Valuation.ne_zero_iff w).mpr (kernel_nonzero_3 0)
  have h_intro_14 : ∀ n : ℕ, 0 < norm_sup w c ^ n := fun n => zero_lt_iff.mpr (pow_ne_zero n valuation_bound_submodule_2)
  have hem : term_qmmesj w c = 1 := by rw [term_qmmesj, hc 0, hc 1, max_self, div_self valuation_bound_submodule_2]
  have hsup : ∀ i j, w (pairwise_wronskian D c i j) ≤ pair_sup D w c * norm_sup w c ^ 2 := by
    intro i j
    rw [pair_sup, div_mul_cancel₀ _ (pow_ne_zero 2 valuation_bound_submodule_2)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D c q.1 q.2)) (Finset.mem_univ (i, j))
  have h_weight_ratio_eq : ∀ i j, w (D (c i / c j) / (c i / c j)) = w (pairwise_wronskian D c j i) / norm_sup w c ^ 2 := by
    intro i j
    rw [derivation_quotient_ratio_identity_valuation_eighth_power_bounds D c kernel_nonzero_3, map_div₀, map_mul, hc i, hc j, ← sq]
  have h31 : pairwise_wronskian D c 3 1 = -pairwise_wronskian D c 1 3 := by simp only [pairwise_wronskian]; ring
  have hdb : w (D (c 1 / c 3) / (c 1 / c 3)) = pair_sup D w c := by
    rw [h_weight_ratio_eq, h31, Valuation.map_neg, hla, mul_div_cancel_right₀ _ (pow_ne_zero 2 valuation_bound_submodule_2)]
  have d_le_b : w (D (c 2 / c 3) / (c 2 / c 3)) ≤ pair_sup D w c := by
    rw [h_weight_ratio_eq, div_le_iff₀ (h_intro_14 2)]; exact hsup 3 2
  have hB1 : w (c 2 / c 3) = 1 := by rw [map_div₀, hc 2, hc 3, div_self valuation_bound_submodule_2]
  have hb1 : w (c 1 / c 3) = 1 := by rw [map_div₀, hc 1, hc 3, div_self valuation_bound_submodule_2]
  have hB0 : c 2 / c 3 ≠ 0 := div_ne_zero (kernel_nonzero_3 2) (kernel_nonzero_3 3)
  have corollary_Q : c 1 / c 3 ≠ 0 := div_ne_zero (kernel_nonzero_3 1) (kernel_nonzero_3 3)
  have beta_eq_sum : diff_eighth_powers c / c 3 ^ 8 = (c 2 / c 3) ^ 8 - 1 := by
    have e := hs.eq
    rw [div_pow, div_sub_one (pow_ne_zero 8 (kernel_nonzero_3 3))]
    unfold diff_eighth_powers
    congr 1
    linear_combination e
  have h_shift_bound : diff_eighth_powers c ≠ 0 := sub_ne_zero.mpr hs.off.1
  have counting_eq_div : w ((c 2 / c 3) ^ 8 - 1) = term_ajacic w c := by
    rw [← beta_eq_sum, map_div₀, map_pow, hc 3]; rfl
  have one_le_exp_beta : (c 2 / c 3) ^ 8 ≠ 1 := by
    intro h
    apply h_shift_bound
    have h0 : diff_eighth_powers c / c 3 ^ 8 = 0 := by rw [beta_eq_sum, h, sub_self]
    exact (div_eq_zero_iff.mp h0).resolve_right (pow_ne_zero 8 (kernel_nonzero_3 3))
  have hy := hsym _ _ hB0 corollary_Q one_le_exp_beta (counting_eq_div ▸ hnb)
  rw [hdb, counting_eq_div] at hy
  obtain ⟨x, hx⟩ : ∃ x, x = ((c 2 / c 3) ^ 8 - 1) / 2 *
      symbol D δ ((c 2 / c 3) ^ 8 - 1) (c 1 / c 3) := ⟨_, rfl⟩
  obtain ⟨y, hy'⟩ : ∃ y, y = 4 * (c 2 / c 3) ^ 8 * symbol D δ (c 2 / c 3) (c 1 / c 3) :=
    ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (c 2 / c 3) ^ 4 - 1 := ⟨_, rfl⟩
  rw [← hx, ← hy', ← hq] at hy
  have hwy : w y = w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)) := by
    rw [hy', show 4 * (c 2 / c 3) ^ 8 * symbol D δ (c 2 / c 3) (c 1 / c 3) =
      (c 2 / c 3) ^ 8 * (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)) by ring, map_mul, map_pow, hB1,
      one_pow, one_mul]
  have hwz : w (q * (D (c 1 / c 3) / (c 1 / c 3))) = w q * pair_sup D w c := by rw [map_mul, hdb]
  have h_place_attained : w y ≤ max (w x) (max (w (q * (D (c 1 / c 3) / (c 1 / c 3))))
      (w (x - y - q * (D (c 1 / c 3) / (c 1 / c 3))))) := by
    set z := q * (D (c 1 / c 3) / (c 1 / c 3))
    have e : y = x - (x - y - z) - z := by ring
    have h1 := w.map_sub (x - (x - y - z)) z
    have h2 := w.map_sub x (x - y - z)
    rw [← e] at h1
    exact le_trans h1 (max_le (le_trans h2 (max_le (le_max_left _ _)
      (le_max_of_le_right (le_max_right _ _)))) (le_max_of_le_right (le_max_left _ _)))
  have h_final_prop : w (def_valuation_family_main_theorem_3 D δ c) = pair_sup D w c * w x := by
    have e : def_valuation_family_main_theorem_3 D δ c = lam D c * x * (c 3 ^ 4 / c 1 ^ 4) := by
      rw [def_valuation_family_main_theorem_3, beta_eq_sum, hx, ← beta_eq_sum]
      by_cases h_pow_le_pow_6 : (2 : F) = 0
      · simp [h_pow_le_pow_6]
      · field_simp [kernel_nonzero_3 1, kernel_nonzero_3 3]
    have hl : lam D c = D (c 1 / c 3) / (c 1 / c 3) := by
      rw [lam, derivation_quotient_ratio_identity_valuation_eighth_power_bounds D c kernel_nonzero_3]
    rw [e, map_mul, map_mul, hl, hdb, map_div₀, map_pow, map_pow, hc 1, hc 3,
      div_self (pow_ne_zero 4 valuation_bound_submodule_2), mul_one]
  have h_lift_decomposition : w 4 = w 2 ^ 2 := by
    rw [sq, ← map_mul]; norm_num
  have h_w4_le_w2 : w 4 ≤ w 2 := by
    rw [h_lift_decomposition, sq]; exact (mul_le_mul_of_nonneg_left h2.le zero_le).trans (mul_one _).le
  have w4_le_one : w 4 ≤ 1 := h_w4_le_w2.trans h2.le
  have j_inv_cubed_eq : w 8 ≤ w 2 := by
    have e : w 8 = w 2 * w 4 := by rw [← map_mul]; norm_num
    rw [e]; exact (mul_le_mul_of_nonneg_left w4_le_one zero_le).trans (mul_one _).le
  have padic_val_bound : w ((c 2 / c 3) ^ 2 - 1) ≤ 1 :=
    (w.map_sub _ _).trans (max_le (by rw [map_pow, hB1, one_pow]) w.map_one.le)
  have blocks_eq : w (2 * ((c 2 / c 3) ^ 2 - 1)) ≤ w 2 := by
    rw [map_mul]; exact (mul_le_mul_of_nonneg_left padic_val_bound zero_le).trans (mul_one _).le
  have hS : w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)) ≤
      max (w x) (max (w q * pair_sup D w c) (max (w 2 * pair_sup D w c) (term_ajacic w c * pair_sup D w c))) := by
    rw [← hwy]
    refine le_trans h_place_attained (max_le (le_max_left _ _) (max_le ?_ ?_))
    · rw [hwz]; exact le_max_of_le_right (le_max_left _ _)
    · refine le_trans hy ?_
      have hm : max (w (2 * ((c 2 / c 3) ^ 2 - 1))) (max (w 4) (term_ajacic w c)) ≤ max (w 2) (term_ajacic w c) :=
        max_le (le_max_of_le_left blocks_eq) (max_le (le_max_of_le_left h_w4_le_w2) (le_max_right _ _))
      rcases le_max_iff.mp hm with h' | h'
      · calc _ ≤ pair_sup D w c * w 2 := mul_le_mul_of_nonneg_left h' zero_le
          _ = w 2 * pair_sup D w c := mul_comm _ _
          _ ≤ _ := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
      · calc _ ≤ pair_sup D w c * term_ajacic w c := mul_le_mul_of_nonneg_left h' zero_le
          _ = term_ajacic w c * pair_sup D w c := mul_comm _ _
          _ ≤ _ := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have hmn : extended_model D w δ c 0 ≤ max (w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3))) (w 8 * pair_sup D w c) := by
    have hm := (exists_orthogonal_nilpotent_element c kernel_nonzero_3).1
    rw [extended_model, div_le_iff₀ (h_intro_14 3)]
    calc w (scaled_cross_difference D δ c 0) ≤ _ := hm
      _ = max (w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)))
          (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 2 / c 3) / (c 2 / c 3)))) *
          norm_sup w c ^ 3 := by
        rw [map_mul, map_mul, hc 1, hc 2, hc 3, mul_comm]; congr 1; rw [pow_three, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (max_le_max le_rfl
          (mul_le_mul_of_nonneg_left (max_le hdb.le d_le_b) zero_le)) zero_le
  have hmn' : extended_model D w δ c 0 ≤
      max (w x) (max (w q * pair_sup D w c) (max (w 2 * pair_sup D w c) (term_ajacic w c * pair_sup D w c))) :=
    hmn.trans (max_le hS (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left
      (mul_le_mul_of_nonneg_right j_inv_cubed_eq zero_le)))))
  have hpos : term_hjnnub D w c = pair_sup D w c ^ 4 * term_ajacic w c ^ 2 / max (term_ajacic w c) (w 4) := by
    rw [term_hjnnub, hem]; simp only [one_pow, one_mul, mul_one]
  have hnab_bound : term_ajacic w c ≠ 0 :=
    div_ne_zero ((Valuation.ne_zero_iff w).mpr h_shift_bound) (pow_ne_zero 8 valuation_bound_submodule_2)
  have h_max_ne_zero : 0 < max (term_ajacic w c) (w 4) := lt_of_lt_of_le (zero_lt_iff.mpr hnab_bound) (le_max_left _ _)
  have h_kronecker_delta_4 : max (term_ajacic w c) (w 4) ≤ 1 := max_le hnb.le w4_le_one
  refine max_valuation_squared_bound_valuation_eighth_power_bounds hmn' ?_ ?_ ?_ ?_
  · rw [← h_final_prop]; exact le_max_of_le_left (le_max_left _ _)
  · rcases le_or_gt (w q) (w 2) with norm_inv_two_rat_le_one | norm_inv_two_rat_le_one
    · refine le_trans (pow_le_pow_left₀ zero_le (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right norm_inv_two_rat_le_one zero_le) zero_le) 2) ?_
      refine le_max_of_le_right (le_of_eq ?_)
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · have h_eq_q : w (q + 2) = w q := w.map_add_eq_of_lt_left norm_inv_two_rat_le_one
      have hqb : term_ajacic w c = w q ^ 2 := by
        rw [← counting_eq_div, show (c 2 / c 3) ^ 8 - 1 = q * (q + 2) by rw [hq]; ring, map_mul, h_eq_q, sq]
      have h4 : w 4 < term_ajacic w c := by rw [h_lift_decomposition, hqb]; exact pow_lt_pow_left₀ norm_inv_two_rat_le_one zero_le two_ne_zero
      refine le_max_of_le_left (le_max_of_le_right (le_of_eq ?_))
      rw [hpos, max_eq_left h4.le, hqb, eq_div_iff (pow_ne_zero 2 (zero_le.trans_lt norm_inv_two_rat_le_one).ne')]
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  · refine le_max_of_le_right (le_of_eq ?_)
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  · refine le_max_of_le_left (le_max_of_le_right ?_)
    rw [hpos, le_div_iff₀ h_max_ne_zero]
    calc _ ≤ (pair_sup D w c * (term_ajacic w c * pair_sup D w c)) ^ 2 * 1 := mul_le_mul_of_nonneg_left h_kronecker_delta_4 zero_le
      _ = _ := by simp only [mul_one, pow_succ, pow_zero, one_mul]; ac_rfl

theorem delta_square_approximation {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hap : approximation_sequence 2 w δ) (h d : F) (hh : w (δ h - d) ≤ w 2 * w h) :
    w (δ (h ^ 2) - 2 * h * d) ≤ w 2 * w h ^ 2 := by
  have e : δ (h ^ 2) - 2 * h * d = (δ (h * h) - h * δ h - h * δ h) + 2 * h * (δ h - d) := by
    rw [pow_two]; ring
  rw [e]
  apply Valuation.map_add_le
  · have hm := hap.mul h h
    push_cast at hm
    rw [pow_two]; exact hm
  · rw [Valuation.map_mul, Valuation.map_mul, pow_two]
    calc w 2 * w h * w (δ h - d) ≤ w 2 * w h * (w 2 * w h) := mul_le_mul_right hh _
      _ = w 2 * (w h * w h) * w 2 := by simp only [mul_comm, mul_left_comm]
      _ ≤ w 2 * (w h * w h) := mul_le_of_le_one_right' h2.le

theorem delta_eighth_power_approximation {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hap : approximation_sequence 2 w δ) (b : F) :
    w (δ (b ^ 8) - 8 * b ^ 7 * δ b) ≤ w 2 * w b ^ 8 := by
  have s1 := delta_square_approximation w δ h2 hap b (δ b) (by simp)
  have s2 := delta_square_approximation w δ h2 hap (b ^ 2) (2 * b * δ b) (by
    rw [Valuation.map_pow]; exact s1)
  have main_theorem_chain_2_main_implication_chains := delta_square_approximation w δ h2 hap (b ^ 4) (2 * b ^ 2 * (2 * b * δ b)) (by
    have e1 : b ^ 4 = (b ^ 2) ^ 2 := by ring
    rw [e1, Valuation.map_pow w (b ^ 2) 2]; exact s2)
  have e2 : (8 : F) * b ^ 7 * δ b = 2 * b ^ 4 * (2 * b ^ 2 * (2 * b * δ b)) := by ring
  have ratio_bilinear_derivation_difference : b ^ 8 = (b ^ 4) ^ 2 := by ring
  have bounded_rational_projection_from_linear_map : w b ^ 8 = w (b ^ 4) ^ 2 := by rw [Valuation.map_pow, ← pow_mul]
  rw [bounded_rational_projection_from_linear_map, e2, ratio_bilinear_derivation_difference]
  exact main_theorem_chain_2_main_implication_chains

theorem symbol_scaled_argument_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : approximation_sequence 2 w δ) (al b : F) (implies_hecke_eigenvec_and_sl2_triple_3 : al ≠ 0) (hb : b ≠ 0) :
    w (symbol D δ (b ^ 8 * al) b - symbol D δ al b) ≤ w 2 * w (D b / b) := by
  have key : symbol D δ (b ^ 8 * al) b - symbol D δ al b =
      (δ (b ^ 8 * al) - b ^ 8 * δ al - al * (8 * b ^ 7 * δ b)) / b ^ 8 / al * (D b / b) := by
    simp only [symbol, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
    generalize δ (b ^ 8 * al) = d1
    generalize δ al = d2
    generalize δ b = d3
    generalize D b = two_le_W3_two_pow_2
    generalize D al = complex_sum_le
    field_simp
    ring
  have hE : w (δ (b ^ 8 * al) - b ^ 8 * δ al - al * (8 * b ^ 7 * δ b)) ≤
      w 2 * (w b ^ 8 * w al) := by
    have e : δ (b ^ 8 * al) - b ^ 8 * δ al - al * (8 * b ^ 7 * δ b) =
        (δ (b ^ 8 * al) - b ^ 8 * δ al - al * δ (b ^ 8)) + al * (δ (b ^ 8) - 8 * b ^ 7 * δ b) := by
      ring
    rw [e]
    apply Valuation.map_add_le
    · have hm := hap.mul (b ^ 8) al
      push_cast at hm
      rwa [Valuation.map_pow] at hm
    · rw [Valuation.map_mul]
      calc w al * w (δ (b ^ 8) - 8 * b ^ 7 * δ b) ≤ w al * (w 2 * w b ^ 8) :=
            mul_le_mul_right (delta_eighth_power_approximation w δ h2 hap b) _
        _ = w 2 * (w b ^ 8 * w al) := by simp only [mul_comm, mul_left_comm]
  have h_scaled_degree_bound : w b ^ 8 * w al ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ ((Valuation.ne_zero_iff w).mpr hb))
      ((Valuation.ne_zero_iff w).mpr implies_hecke_eigenvec_and_sl2_triple_3)
  rw [key, Valuation.map_mul, Valuation.map_div, Valuation.map_div, Valuation.map_pow]
  apply mul_le_mul_left
  rw [div_div, div_le_iff₀ (zero_lt_iff.mpr h_scaled_degree_bound)]
  exact hE

theorem main_ordered_group_inequality {M L S extended_model Y p2 t2 norm_of_four_lt_t t8 a x is_anti_derivation sc_from_ack_two : Γ}
    (hmn : extended_model ≤ M ^ 2 * max sc_from_ack_two (t8 * max L is_anti_derivation)) (h_witness_24 : is_anti_derivation ≤ L)
    (hsA : sc_from_ack_two ≤ max S (L * max t2 (max a x))) (z_sub_x_ne_zero : t8 ≤ t2) (hY : Y = M ^ 4 * L * S)
    (hp : norm_of_four_lt_t < a → p2 = (M * (M * L)) ^ 4 * a) (hx : x ≤ t2 ∨ a = x ^ 2) (ha : a ≤ 1)
    (h4 : norm_of_four_lt_t = t2 ^ 2) :
    (M * (M * L) * extended_model) ^ 2 ≤ max (max (Y ^ 2) p2) ((t2 * (M * (M * L)) ^ 2) ^ 2) := by
  have hX : max sc_from_ack_two (t8 * max L is_anti_derivation) ≤ max S (L * max t2 (max a x)) := by
    refine max_le hsA (le_trans ?_ (le_max_right _ _))
    rw [max_eq_left h_witness_24, mul_comm]
    exact mul_le_mul_right (le_trans z_sub_x_ne_zero (le_max_left _ _)) _
  have h1 : M * (M * L) * extended_model ≤ max Y ((M * (M * L)) ^ 2 * max t2 (max a x)) := by
    calc M * (M * L) * extended_model ≤ M * (M * L) * (M ^ 2 * max S (L * max t2 (max a x))) :=
          mul_le_mul_right (le_trans hmn (mul_le_mul_right hX _)) _
      _ = max Y ((M * (M * L)) ^ 2 * max t2 (max a x)) := by
        rw [mul_max, mul_max, hY]
        congr 1
        all_goals
          (simp only [pow_succ, pow_zero, one_mul]
           try simp only [mul_comm, mul_left_comm, mul_assoc])
  have h2' : (M * (M * L) * extended_model) ^ 2 ≤
      max (Y ^ 2) (((M * (M * L)) ^ 2 * max t2 (max a x)) ^ 2) := by
    rcases le_total Y ((M * (M * L)) ^ 2 * max t2 (max a x)) with h | h
    · rw [max_eq_right h] at h1
      exact le_trans (pow_le_pow_left₀ zero_le h1 2) (le_max_right _ _)
    · rw [max_eq_left h] at h1
      exact le_trans (pow_le_pow_left₀ zero_le h1 2) (le_max_left _ _)
  have h_idempotent_3 : a ^ 2 ≤ a := by rw [pow_two]; exact mul_le_of_le_one_right' ha
  have hc : max t2 (max a x) ^ 2 ≤ t2 ^ 2 ∨ (norm_of_four_lt_t < a ∧ max t2 (max a x) ^ 2 ≤ a) := by
    rcases le_or_gt a norm_of_four_lt_t with hat | hat
    · left
      rcases max_choice t2 (max a x) with e | e <;> rw [e]
      rcases max_choice a x with e' | e' <;> rw [e']
      · exact le_trans h_idempotent_3 (h4 ▸ hat)
      · rcases hx with hx | hx
        · exact pow_le_pow_left₀ zero_le hx 2
        · rw [← hx]; exact h4 ▸ hat
    · right
      refine ⟨hat, ?_⟩
      rcases max_choice t2 (max a x) with e | e <;> rw [e]
      · exact (h4 ▸ hat).le
      rcases max_choice a x with e' | e' <;> rw [e']
      · exact h_idempotent_3
      · rcases hx with hx | hx
        · exact le_trans (pow_le_pow_left₀ zero_le hx 2) (h4 ▸ hat).le
        · exact hx.symm.le
  have e2 : ((M * (M * L)) ^ 2 * max t2 (max a x)) ^ 2 =
      (M * (M * L)) ^ 4 * max t2 (max a x) ^ 2 := by
    rw [mul_pow, ← pow_mul]
  refine le_trans h2' (max_le (le_trans (le_max_left _ _) (le_max_left _ _)) ?_)
  rw [e2]
  rcases hc with h | ⟨hlt, h⟩
  · refine le_trans ?_ (le_max_right _ _)
    have ratio_bilinear_derivation_difference : (t2 * (M * (M * L)) ^ 2) ^ 2 = (M * (M * L)) ^ 4 * t2 ^ 2 := by
      rw [mul_pow, mul_comm, ← pow_mul]
    rw [ratio_bilinear_derivation_difference]
    exact mul_le_mul_right h _
  · refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_left _ _))
    rw [hp hlt]
    exact mul_le_mul_right h _

theorem valuation_power_ratio_simplification {M L a norm_of_four_lt_t : Γ} (hM : M ≠ 0) (ha : a ≠ 0) (h : norm_of_four_lt_t ≤ a) :
    (M * L) ^ 4 * (M ^ 8 * a) ^ 2 / (M ^ 4 * max (M ^ 8 * a) (norm_of_four_lt_t * M ^ 8)) =
      (M * (M * L)) ^ 4 * a := by
  have h_deriv_on_ratfunc : max (M ^ 8 * a) (norm_of_four_lt_t * M ^ 8) = M ^ 8 * a :=
    max_eq_left (by rw [mul_comm]; exact mul_le_mul_right h _)
  have hn : M ^ 8 * a ≠ 0 := mul_ne_zero (pow_ne_zero 8 hM) ha
  rw [h_deriv_on_ratfunc, div_eq_iff (mul_ne_zero (pow_ne_zero 4 hM) hn)]
  have opaque_ten_hypothesis_implication_chain : M ^ 8 = M ^ 4 * M ^ 4 := by rw [← pow_add]
  rw [pow_two, opaque_ten_hypothesis_implication_chain, mul_pow M (M * L)]
  generalize M ^ 4 = P
  generalize (M * L) ^ 4 = X
  simp only [mul_comm, mul_left_comm]

theorem main_valuation_bound_valuation_eighth_power_bounds {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hsym : (∀ B b : F, B ≠ 0 → b ≠ 0 → B ^ 8 ≠ 1 → w (B ^ 8 - 1) < 1 →
      w ((B ^ 8 - 1) / 2 * symbol D δ (B ^ 8 - 1) b - 4 * B ^ 8 * symbol D δ B b -
        (B ^ 4 - 1) * (D b / b)) ≤
        w (D b / b) * max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1)))))
    (exists_orthogonal_nilpotent_element : ∀ c : Fin 4 → F, (∀ k, c k ≠ 0) →
      w (scaled_cross_difference D δ c 0) ≤ w (c 1 * c 2 * c 3) * max (w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)))
        (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 2 / c 3) / (c 2 / c 3)))) ∧
      w (scaled_cross_difference D δ c 2) ≤ w (c 0 * c 1 * c 3) * max (w (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)))
        (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 0 / c 1) / (c 0 / c 1)))))
    (h2 : w 2 < 1) (hap : approximation_sequence 2 w δ) (c : Fin 4 → F) (hs : sub_equiv_inductive D c)
    (h_witness_19 : w (c 0) = w (c 1)) (norm_inv_two_complex_le_one : w (c 2) = norm_sup w c) (hc3 : w (c 3) = norm_sup w c)
    (hnb : term_ajacic w c < term_qmmesj w c ^ 8) (hpn : def_valuation_family_main_theorem_6 D w c ≤ term_qmmesj w c * pair_sup D w c)
    (hla : w (pairwise_wronskian D c 1 3) = pair_sup D w c * norm_sup w c ^ 2) :
    (term_qmmesj w c * pair_sup D w c * extended_model D w δ c 2) ^ 2 ≤
      max (max (w (def_valuation_family_main_theorem_3 D δ c) ^ 2) (term_hjnnub D w c)) ((w 2 * (term_qmmesj w c * pair_sup D w c) ^ 2) ^ 2) := by
  have kernel_nonzero_3 := hs.ne
  have hw : ∀ k, w (c k) ≠ 0 := fun k => (Valuation.ne_zero_iff w).mpr (kernel_nonzero_3 k)
  have valuation_bound_submodule_2 : norm_sup w c ≠ 0 := by rw [← hc3]; exact hw 3
  have hMN : w (c 1) = term_qmmesj w c * norm_sup w c := by
    unfold term_qmmesj; rw [h_witness_19, max_self, div_mul_cancel₀ _ valuation_bound_submodule_2]
  have omega1_relation : term_qmmesj w c ≠ 0 := by intro h; apply hw 1; rw [hMN, h, zero_mul]
  have zmod_two_2 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at h
  have exists_lift_with_decomposition : w 2 ≠ 0 := (Valuation.ne_zero_iff w).mpr zmod_two_2
  have h_poly_coeff_nonneg : c 0 / c 1 ≠ 0 := div_ne_zero (kernel_nonzero_3 0) (kernel_nonzero_3 1)
  have corollary_Q : c 1 / c 3 ≠ 0 := div_ne_zero (kernel_nonzero_3 1) (kernel_nonzero_3 3)
  have h_chart_smooth_injective : (c 0 / c 1) ^ 8 ≠ 1 := by
    rw [div_pow, ne_eq, div_eq_one_iff_eq (pow_ne_zero _ (kernel_nonzero_3 1))]; exact hs.off.1
  have hα0 : (c 0 / c 1) ^ 8 - 1 ≠ 0 := sub_ne_zero.mpr h_chart_smooth_injective
  have hbe : diff_eighth_powers c = c 1 ^ 8 * ((c 0 / c 1) ^ 8 - 1) := by
    have := kernel_nonzero_3 1
    unfold diff_eighth_powers; field_simp; try ring
  have hβ : diff_eighth_powers c / c 3 ^ 8 = (c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1) := by
    have := kernel_nonzero_3 1; have := kernel_nonzero_3 3
    unfold diff_eighth_powers; field_simp; try ring
  have is_homogeneous : D (c 1 / c 3) / (c 1 / c 3) = lam D c := by
    have := kernel_nonzero_3 1; have := kernel_nonzero_3 3
    unfold lam pairwise_wronskian; rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp; try ring
  have h_lam_bound_2 : D (c 0 / c 1) / (c 0 / c 1) = pairwise_wronskian D c 1 0 / (c 0 * c 1) := by
    have := kernel_nonzero_3 0; have := kernel_nonzero_3 1
    unfold pairwise_wronskian; rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp; try ring
  have h_final_prop : def_valuation_family_main_theorem_3 D δ c = (c 1 / c 3) ^ 4 * (D (c 1 / c 3) / (c 1 / c 3)) *
      (((c 0 / c 1) ^ 8 - 1) / 2 *
        symbol D δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) (c 1 / c 3)) := by
    unfold def_valuation_family_main_theorem_3
    rw [hβ, is_homogeneous]
    generalize symbol D δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) (c 1 / c 3) = s
    generalize lam D c = l
    have := kernel_nonzero_3 0; have := kernel_nonzero_3 1; have := kernel_nonzero_3 3
    unfold diff_eighth_powers; field_simp; try ring
  have h_instance_2 : w (pairwise_wronskian D c 3 1) = w (pairwise_wronskian D c 1 3) := by
    rw [show pairwise_wronskian D c 3 1 = -pairwise_wronskian D c 1 3 by unfold pairwise_wronskian; ring, Valuation.map_neg]
  have h_eval_ne_zero_4 : w (pairwise_wronskian D c 1 0) = w (pairwise_wronskian D c 0 1) := by
    rw [show pairwise_wronskian D c 1 0 = -pairwise_wronskian D c 0 1 by unfold pairwise_wronskian; ring, Valuation.map_neg]
  have hwb : w (c 1 / c 3) = term_qmmesj w c := by
    rw [Valuation.map_div, hMN, hc3, mul_div_cancel_right₀ _ valuation_bound_submodule_2]
  have h_counting_eq_3 : term_ajacic w c = term_qmmesj w c ^ 8 * w ((c 0 / c 1) ^ 8 - 1) := by
    unfold term_ajacic
    rw [hbe, Valuation.map_mul, Valuation.map_pow, hMN, mul_pow, div_eq_iff (pow_ne_zero 8 valuation_bound_submodule_2)]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have imaginary_part_inequality : w ((c 0 / c 1) ^ 8 - 1) < 1 := by
    rw [h_counting_eq_3] at hnb
    by_contra hc
    exact absurd hnb (not_lt.mpr (le_mul_of_one_le_right' (not_lt.mp hc)))
  have h_tl_upper_bound : pair_sup D w c = term_qmmesj w c * w (D (c 1 / c 3) / (c 1 / c 3)) := by
    rw [is_homogeneous]; unfold lam
    rw [Valuation.map_div, Valuation.map_mul, h_instance_2, hla, hMN, hc3, ← mul_div_assoc, eq_comm,
      div_eq_iff (mul_ne_zero (mul_ne_zero omega1_relation valuation_bound_submodule_2) valuation_bound_submodule_2), pow_two]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have h_witness_24 : w (D (c 0 / c 1) / (c 0 / c 1)) ≤ w (D (c 1 / c 3) / (c 1 / c 3)) := by
    rw [h_lam_bound_2, Valuation.map_div, Valuation.map_mul, h_eval_ne_zero_4,
      div_le_iff₀ (zero_lt_iff.mpr (mul_ne_zero (hw 0) (hw 1)))]
    unfold def_valuation_family_main_theorem_6 at hpn
    rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 2 valuation_bound_submodule_2)), h_tl_upper_bound] at hpn
    refine le_trans hpn (le_of_eq ?_)
    rw [h_witness_19, hMN, pow_two]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have hmn : extended_model D w δ c 2 ≤ term_qmmesj w c ^ 2 * max (w (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)))
      (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 0 / c 1) / (c 0 / c 1)))) := by
    unfold extended_model
    rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 3 valuation_bound_submodule_2))]
    refine le_trans (exists_orthogonal_nilpotent_element c kernel_nonzero_3).2 (le_of_eq ?_)
    rw [Valuation.map_mul, Valuation.map_mul, h_witness_19, hMN, hc3]
    simp only [pow_succ, pow_zero, one_mul]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have h_submodule_le : w (c 0 / c 1) = 1 := by rw [Valuation.map_div, h_witness_19, div_self (hw 1)]
  have h_w_pow_eq_one : w ((c 0 / c 1) ^ 8) = 1 := by rw [Valuation.map_pow, h_submodule_le, one_pow]
  have h4 : w 4 = w 2 ^ 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, Valuation.map_mul, pow_two]
  have h42 : w 4 ≤ w 2 := by rw [h4, pow_two]; exact mul_le_of_le_one_left' h2.le
  have z_sub_x_ne_zero : w 8 ≤ w 2 := by
    rw [show (8 : F) = 2 * 4 by norm_num, Valuation.map_mul]
    exact mul_le_of_le_one_right' (le_trans h42 h2.le)
  have h_pow_pos_3 : w (2 * ((c 0 / c 1) ^ 2 - 1)) ≤ w 2 := by
    rw [Valuation.map_mul]
    refine mul_le_of_le_one_right' (Valuation.map_sub_le w ?_ ?_)
    · rw [Valuation.map_pow, h_submodule_le, one_pow]
    · rw [Valuation.map_one]
  have hx : w ((c 0 / c 1) ^ 4 - 1) ≤ w 2 ∨
      w ((c 0 / c 1) ^ 8 - 1) = w ((c 0 / c 1) ^ 4 - 1) ^ 2 := by
    rcases le_or_gt (w ((c 0 / c 1) ^ 4 - 1)) (w 2) with h | h
    · exact Or.inl h
    · right
      have e : (c 0 / c 1) ^ 8 - 1 = ((c 0 / c 1) ^ 4 - 1) * (((c 0 / c 1) ^ 4 - 1) + 2) := by ring
      rw [e, Valuation.map_mul, Valuation.map_add_eq_of_lt_left w h, pow_two]
  have hsA := hsym (c 0 / c 1) (c 1 / c 3) h_poly_coeff_nonneg corollary_Q h_chart_smooth_injective imaginary_part_inequality
  have quadratic_form_bound_by_rank := symbol_scaled_argument_bound D w δ h2 hap ((c 0 / c 1) ^ 8 - 1) (c 1 / c 3) hα0 corollary_Q
  have v_le_bound_expr : 4 * symbol D δ (c 0 / c 1) (c 1 / c 3) * (c 0 / c 1) ^ 8 =
      ((c 0 / c 1) ^ 8 - 1) / 2 * symbol D δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) (c 1 / c 3)
      - ((c 0 / c 1) ^ 8 - 1) / 2 *
        (symbol D δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) (c 1 / c 3)
          - symbol D δ ((c 0 / c 1) ^ 8 - 1) (c 1 / c 3))
      - ((c 0 / c 1) ^ 4 - 1) * (D (c 1 / c 3) / (c 1 / c 3))
      - (((c 0 / c 1) ^ 8 - 1) / 2 * symbol D δ ((c 0 / c 1) ^ 8 - 1) (c 1 / c 3)
        - 4 * (c 0 / c 1) ^ 8 * symbol D δ (c 0 / c 1) (c 1 / c 3)
        - ((c 0 / c 1) ^ 4 - 1) * (D (c 1 / c 3) / (c 1 / c 3))) := by ring
  set A := c 0 / c 1 with hA
  set b := c 1 / c 3 with hb
  set L := w (D b / b) with hL
  set a := w (A ^ 8 - 1) with ha
  set x := w (A ^ 4 - 1) with hxd
  have hG : w (4 * symbol D δ A b) ≤
      max (w ((A ^ 8 - 1) / 2 * symbol D δ (b ^ 8 * (A ^ 8 - 1)) b)) (L * max (w 2) (max a x)) := by
    have e : w (4 * symbol D δ A b) = w (4 * symbol D δ A b * A ^ 8) := by
      rw [Valuation.map_mul w _ (A ^ 8), h_w_pow_eq_one, mul_one]
    rw [e, v_le_bound_expr]
    refine Valuation.map_sub_le w (Valuation.map_sub_le w
      (Valuation.map_sub_le w (le_max_left _ _) ?_) ?_) ?_
    · refine le_trans ?_ (le_max_right _ _)
      rw [Valuation.map_mul, Valuation.map_div]
      calc w (A ^ 8 - 1) / w 2 * w (symbol D δ (b ^ 8 * (A ^ 8 - 1)) b
            - symbol D δ (A ^ 8 - 1) b) ≤ w (A ^ 8 - 1) / w 2 * (w 2 * L) :=
            mul_le_mul_right quadratic_form_bound_by_rank _
        _ = L * a := by rw [← mul_assoc, div_mul_cancel₀ _ exists_lift_with_decomposition, mul_comm]
        _ ≤ L * max (w 2) (max a x) :=
            mul_le_mul_right (le_trans (le_max_left _ _) (le_max_right _ _)) _
    · refine le_trans ?_ (le_max_right _ _)
      rw [Valuation.map_mul, mul_comm]
      exact mul_le_mul_right (le_trans (le_max_right _ _) (le_max_right _ _)) _
    · refine le_trans hsA (le_trans ?_ (le_max_right _ _))
      exact mul_le_mul_right (max_le (le_trans h_pow_pos_3 (le_max_left _ _))
        (max_le (le_trans h42 (le_max_left _ _)) (le_trans (le_max_left a x) (le_max_right _ _)))) _
  have hY : w (def_valuation_family_main_theorem_3 D δ c) = term_qmmesj w c ^ 4 * L *
      w ((A ^ 8 - 1) / 2 * symbol D δ (b ^ 8 * (A ^ 8 - 1)) b) := by
    rw [h_final_prop, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, hwb]
  have hp : w 4 < a → term_hjnnub D w c = (term_qmmesj w c * (term_qmmesj w c * L)) ^ 4 * a := by
    intro hlt
    have ha0 : a ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hlt)
    unfold term_hjnnub
    rw [h_tl_upper_bound, h_counting_eq_3]
    exact valuation_power_ratio_simplification omega1_relation ha0 hlt.le
  rw [h_tl_upper_bound]
  exact main_ordered_group_inequality hmn h_witness_24 hG z_sub_x_ne_zero hY hp hx imaginary_part_inequality.le h4

theorem symmetry_valuation_eighth_power_bounds {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (i j : Fin 4) :
    w (pairwise_wronskian D c j i) = w (pairwise_wronskian D c i j) := by
  have e : pairwise_wronskian D c j i = -pairwise_wronskian D c i j := by simp only [pairwise_wronskian]; ring
  rw [e, Valuation.map_neg]

theorem valuation_dominance_valuation_eighth_power_bounds {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (h : w (x - y) < w x) : w y = w x := by
  have e : y = x - (x - y) := by ring
  rw [e, Valuation.map_sub_eq_of_lt_left w h]

theorem ordered_semiring_cancellation {a a' b b' : Γ} (ha : a ≠ 0) (hab : a ≤ a') (hb : b ≤ b')
    (h : a * b = a' * b') : b = b' := by
  by_contra kernel_nonzero_3
  have h1 : a * b < a * b' := mul_lt_mul_of_pos_left (lt_of_le_of_ne hb kernel_nonzero_3) (zero_lt_iff.mpr ha)
  have h2 : a * b' ≤ a' * b' := mul_le_mul_left hab b'
  exact absurd h (ne_of_lt (lt_of_lt_of_le h1 h2))

theorem conditional_equality {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (hs : sub_equiv_inductive D c)
    (norm_inv_two_complex_le_one : w (c 2) = norm_sup w c) (hc3 : w (c 3) = norm_sup w c) (hpn : def_valuation_family_main_theorem_6 D w c < term_qmmesj w c * pair_sup D w c)
    (h23 : w (pairwise_wronskian D c 2 3) < pair_sup D w c * norm_sup w c ^ 2) :
    (w (c 0) ≤ w (c 1) → w (pairwise_wronskian D c 1 3) = pair_sup D w c * norm_sup w c ^ 2) ∧
      (w (c 1) ≤ w (c 0) → w (pairwise_wronskian D c 0 2) = pair_sup D w c * norm_sup w c ^ 2) := by
  have hN : norm_sup w c ≠ 0 := by rw [← norm_inv_two_complex_le_one]; exact (Valuation.ne_zero_iff w).mpr (hs.ne 2)
  have pow_le_house_pow : ∀ i, w (c i) ≤ norm_sup w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have hE : pair_sup D w c * norm_sup w c ^ 2 =
      Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D c q.1 q.2) := by
    unfold pair_sup; exact div_mul_cancel₀ _ (pow_ne_zero 2 hN)
  have hP : def_valuation_family_main_theorem_6 D w c * norm_sup w c ^ 2 = w (pairwise_wronskian D c 0 1) := by
    unfold def_valuation_family_main_theorem_6; exact div_mul_cancel₀ _ (pow_ne_zero 2 hN)
  have hM : term_qmmesj w c * norm_sup w c = max (w (c 0)) (w (c 1)) := by
    unfold term_qmmesj; exact div_mul_cancel₀ _ hN
  have coeff_sum_eq_w : w (pairwise_wronskian D c 0 1) * norm_sup w c <
      max (w (c 0)) (w (c 1)) * (pair_sup D w c * norm_sup w c ^ 2) := by
    have h := mul_lt_mul_of_pos_right hpn (zero_lt_iff.mpr (pow_ne_zero 3 hN))
    rw [← hP, ← hM]
    calc def_valuation_family_main_theorem_6 D w c * norm_sup w c ^ 2 * norm_sup w c = def_valuation_family_main_theorem_6 D w c * norm_sup w c ^ 3 := by
          rw [mul_assoc, show norm_sup w c ^ 3 = norm_sup w c ^ 2 * norm_sup w c from pow_succ _ 2]
      _ < term_qmmesj w c * pair_sup D w c * norm_sup w c ^ 3 := h
      _ = term_qmmesj w c * norm_sup w c * (pair_sup D w c * norm_sup w c ^ 2) := by
          rw [show norm_sup w c ^ 3 = norm_sup w c ^ 2 * norm_sup w c from pow_succ _ 2]; ac_rfl
  set S := pair_sup D w c * norm_sup w c ^ 2 with hS
  have hpS : ∀ i j, w (pairwise_wronskian D c i j) ≤ S := fun i j => by
    rw [hE]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D c q.1 q.2)) (Finset.mem_univ (i, j))
  have hS0 : S ≠ 0 := fun h0 =>
    ((Valuation.ne_zero_iff w).mpr (hs.coprime_quadruple_derivative_nonzero 0 1 (by decide)))
      (le_antisymm ((hpS 0 1).trans h0.le) zero_le)
  have hdiag : ∀ i, w (pairwise_wronskian D c i i) = 0 := fun i => by simp [pairwise_wronskian]
  have height_zero_one_bound : w (pairwise_wronskian D c 0 1) < S := by
    by_contra independent_on_Z
    replace independent_on_Z := not_lt.mp independent_on_Z
    have h1 : norm_sup w c * S ≤ w (pairwise_wronskian D c 0 1) * norm_sup w c := by
      rw [mul_comm (w (pairwise_wronskian D c 0 1))]; exact mul_le_mul_right independent_on_Z _
    have h2 : max (w (c 0)) (w (c 1)) * S ≤ norm_sup w c * S :=
      mul_le_mul_left (max_le (pow_le_house_pow 0) (pow_le_house_pow 1)) _
    exact absurd (lt_of_lt_of_le coeff_sum_eq_w (h2.trans h1)) (lt_irrefl _)
  have h_analytic_on_ball : ∀ i, w (pairwise_wronskian D c i 2) = S ↔ w (pairwise_wronskian D c i 3) = S := by
    intro i
    have fiber_product_construction : c 3 * pairwise_wronskian D c i 2 - c 2 * pairwise_wronskian D c i 3 = c i * pairwise_wronskian D c 3 2 := by simp only [pairwise_wronskian]; ring
    have aeval_homogeneous_scaling_span_integrality_transcendence : w (c 3 * pairwise_wronskian D c i 2 - c 2 * pairwise_wronskian D c i 3) < norm_sup w c * S := by
      rw [fiber_product_construction, map_mul, symmetry_valuation_eighth_power_bounds D w c 2 3]
      exact lt_of_le_of_lt (mul_le_mul_left (pow_le_house_pow i) _)
        (mul_lt_mul_of_pos_left h23 (zero_lt_iff.mpr hN))
    constructor
    · intro h
      have hx : w (c 3 * pairwise_wronskian D c i 2) = norm_sup w c * S := by rw [map_mul, hc3, h]
      have h3 := valuation_dominance_valuation_eighth_power_bounds w (by rw [hx]; exact aeval_homogeneous_scaling_span_integrality_transcendence)
      rw [hx, map_mul, norm_inv_two_complex_le_one] at h3
      exact mul_left_cancel₀ hN h3
    · intro h
      have hy : w (c 2 * pairwise_wronskian D c i 3) = norm_sup w c * S := by rw [map_mul, norm_inv_two_complex_le_one, h]
      rw [Valuation.map_sub_swap] at aeval_homogeneous_scaling_span_integrality_transcendence
      have h3 := valuation_dominance_valuation_eighth_power_bounds w (by rw [hy]; exact aeval_homogeneous_scaling_span_integrality_transcendence)
      rw [hy, map_mul, hc3] at h3
      exact mul_left_cancel₀ hN h3
  have h_j_bound_2 : ∀ j, w (c 1 * pairwise_wronskian D c 0 j - c 0 * pairwise_wronskian D c 1 j) <
      max (w (c 0)) (w (c 1)) * S := by
    intro j
    have fiber_product_construction : c 1 * pairwise_wronskian D c 0 j - c 0 * pairwise_wronskian D c 1 j = c j * pairwise_wronskian D c 0 1 := by simp only [pairwise_wronskian]; ring
    rw [fiber_product_construction, map_mul, mul_comm (w (c j))]
    exact lt_of_le_of_lt (mul_le_mul_right (pow_le_house_pow j) _) coeff_sum_eq_w
  have hB1 : ∀ j, w (c 0) ≤ w (c 1) → w (pairwise_wronskian D c 0 j) = S → w (pairwise_wronskian D c 1 j) = S := by
    intro j hle h
    have hx : w (c 1 * pairwise_wronskian D c 0 j) = w (c 1) * S := by rw [map_mul, h]
    have hlt := h_j_bound_2 j
    rw [max_eq_right hle, ← hx] at hlt
    have h3 := valuation_dominance_valuation_eighth_power_bounds w hlt
    rw [hx, map_mul] at h3
    exact ordered_semiring_cancellation ((Valuation.ne_zero_iff w).mpr (hs.ne 0)) hle (hpS 1 j) h3
  have etale_lifting_3 : ∀ j, w (c 1) ≤ w (c 0) → w (pairwise_wronskian D c 1 j) = S → w (pairwise_wronskian D c 0 j) = S := by
    intro j hle h
    have hy : w (c 0 * pairwise_wronskian D c 1 j) = w (c 0) * S := by rw [map_mul, h]
    have hlt := h_j_bound_2 j
    rw [max_eq_left hle, ← hy, Valuation.map_sub_swap] at hlt
    have h3 := valuation_dominance_valuation_eighth_power_bounds w hlt
    rw [hy, map_mul] at h3
    exact ordered_semiring_cancellation ((Valuation.ne_zero_iff w).mpr (hs.ne 1)) hle (hpS 0 j) h3
  have H : w (pairwise_wronskian D c 0 2) = S ∨ w (pairwise_wronskian D c 1 2) = S := by
    obtain ⟨⟨i, j⟩, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D c q.1 q.2))
    have ht : w (pairwise_wronskian D c i j) = S := by rw [hE]; exact hq.symm
    fin_cases i <;> fin_cases j
    all_goals first
      | exact Or.inl ht
      | exact Or.inr ht
      | exact Or.inl ((symmetry_valuation_eighth_power_bounds D w c 0 2).symm.trans ht)
      | exact Or.inr ((symmetry_valuation_eighth_power_bounds D w c 1 2).symm.trans ht)
      | exact Or.inl ((h_analytic_on_ball 0).mpr ht)
      | exact Or.inl ((h_analytic_on_ball 0).mpr ((symmetry_valuation_eighth_power_bounds D w c 0 3).symm.trans ht))
      | exact Or.inr ((h_analytic_on_ball 1).mpr ht)
      | exact Or.inr ((h_analytic_on_ball 1).mpr ((symmetry_valuation_eighth_power_bounds D w c 1 3).symm.trans ht))
      | exact absurd ht (ne_of_lt height_zero_one_bound)
      | exact absurd ((symmetry_valuation_eighth_power_bounds D w c 0 1).symm.trans ht) (ne_of_lt height_zero_one_bound)
      | exact absurd ht (ne_of_lt h23)
      | exact absurd ((symmetry_valuation_eighth_power_bounds D w c 2 3).symm.trans ht) (ne_of_lt h23)
      | exact absurd ((hdiag _).symm.trans ht).symm hS0
  refine ⟨fun hle => ?_, fun hle => ?_⟩
  · rcases H with h | h
    · exact (h_analytic_on_ball 1).mp (hB1 2 hle h)
    · exact (h_analytic_on_ball 1).mp h
  · rcases H with h | h
    · exact h
    · exact etale_lifting_3 2 hle h

theorem cross_relation {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hs : sub_equiv_inductive D c) :
    c 1 * c 2 ^ 7 * pairwise_wronskian D c 2 3 = c 0 ^ 7 * c 3 * pairwise_wronskian D c 0 1 + diff_eighth_powers c * pairwise_wronskian D c 1 3 ∧
      c 0 * c 3 ^ 7 * pairwise_wronskian D c 2 3 = c 1 ^ 7 * c 2 * pairwise_wronskian D c 0 1 + diff_eighth_powers c * pairwise_wronskian D c 0 2 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hE := hs.eq
  have hD := congrArg D hE
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat,
    show (8 : ℕ) - 1 = 7 from rfl] at hD
  have z_sub_x_ne_zero : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) = 0 := by
    have h : (8 : F) * (c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) - c 1 ^ 7 * D (c 1) -
        c 2 ^ 7 * D (c 2)) = 0 := by
      linear_combination hD
    rcases mul_eq_zero.mp h with h | h
    · norm_num at h
    · exact h
  simp only [pairwise_wronskian, diff_eighth_powers]
  constructor
  · linear_combination (c 1 * c 3) * z_sub_x_ne_zero - (c 1 * D (c 3)) * hE
  · linear_combination (c 0 * c 2) * z_sub_x_ne_zero - (c 0 * D (c 2)) * hE

theorem valuation_bound_transfer_valuation_eighth_power_bounds {M N em a p b e L P : Γ} (hem : em * N = M) (hN : N ≠ 0)
    (hM : M ≠ 0) (ha : a ≤ M) (hP : P ≤ e * N ^ 2)
    (h : M * N ^ 7 * L ≤ max (a ^ 7 * N * (p * N ^ 2)) (b * N ^ 8 * P)) :
    L ≤ max (em ^ 6 * p) (b * e / em) * N ^ 2 := by
  have h_pow_ne_zero_3 : em ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hem
    exact hM hem.symm
  have hpos : 0 < M * N ^ 7 := mul_pos (zero_lt_iff.mpr hM) (pow_pos (zero_lt_iff.mpr hN) 7)
  refine le_of_mul_le_mul_left (h.trans (max_le ?_ ?_)) hpos
  · calc a ^ 7 * N * (p * N ^ 2) ≤ M ^ 7 * N * (p * N ^ 2) := by
          gcongr
      _ = M * N ^ 7 * (em ^ 6 * p * N ^ 2) := by
          rw [← hem]
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
      _ ≤ M * N ^ 7 * (max (em ^ 6 * p) (b * e / em) * N ^ 2) := by
          gcongr
          exact le_max_left _ _
  · have hy : b * e / em * em = b * e := div_mul_cancel₀ _ h_pow_ne_zero_3
    calc b * N ^ 8 * P ≤ b * N ^ 8 * (e * N ^ 2) := by
          gcongr
      _ = b * e / em * em * N ^ 10 := by
          rw [hy]
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
      _ = M * N ^ 7 * (b * e / em * N ^ 2) := by
          rw [← hem]
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
      _ ≤ M * N ^ 7 * (max (em ^ 6 * p) (b * e / em) * N ^ 2) := by
          gcongr
          exact le_max_right _ _

theorem valuation_upper_bound_valuation_eighth_power_bounds {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (hs : sub_equiv_inductive D c)
    (norm_inv_two_complex_le_one : w (c 2) = norm_sup w c) (hc3 : w (c 3) = norm_sup w c) :
    w (pairwise_wronskian D c 2 3) / norm_sup w c ^ 2 ≤ max (term_qmmesj w c ^ 6 * def_valuation_family_main_theorem_6 D w c) (term_ajacic w c * pair_sup D w c / term_qmmesj w c) := by
  obtain ⟨e1, e2⟩ := cross_relation D c hs
  have kernel_nonzero_3 : ∀ k, w (c k) ≠ 0 := fun k => (Valuation.ne_zero_iff w).mpr (hs.ne k)
  have valuation_bound_submodule_2 : norm_sup w c ≠ 0 := by
    rw [← norm_inv_two_complex_le_one]
    exact kernel_nonzero_3 2
  have omega1_relation : max (w (c 0)) (w (c 1)) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (kernel_nonzero_3 0)) (le_max_left _ _))
  have hem : term_qmmesj w c * norm_sup w c = max (w (c 0)) (w (c 1)) := div_mul_cancel₀ _ valuation_bound_submodule_2
  have hpn : def_valuation_family_main_theorem_6 D w c * norm_sup w c ^ 2 = w (pairwise_wronskian D c 0 1) := div_mul_cancel₀ _ (pow_ne_zero 2 valuation_bound_submodule_2)
  have hnb : term_ajacic w c * norm_sup w c ^ 8 = w (diff_eighth_powers c) := div_mul_cancel₀ _ (pow_ne_zero 8 valuation_bound_submodule_2)
  have hep : ∀ i j, w (pairwise_wronskian D c i j) ≤ pair_sup D w c * norm_sup w c ^ 2 := by
    intro i j
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D c q.1 q.2))
      (Finset.mem_univ (i, j))
    unfold pair_sup
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 valuation_bound_submodule_2)]
    exact this
  rw [div_le_iff₀ (pow_pos (zero_lt_iff.mpr valuation_bound_submodule_2) 2)]
  rcases le_total (w (c 0)) (w (c 1)) with h | h
  · have hM : max (w (c 0)) (w (c 1)) = w (c 1) := max_eq_right h
    refine valuation_bound_transfer_valuation_eighth_power_bounds hem valuation_bound_submodule_2 omega1_relation (le_max_left _ _) (hep 1 3) ?_
    have boolean_component_weight := w.map_add (c 0 ^ 7 * c 3 * pairwise_wronskian D c 0 1) (diff_eighth_powers c * pairwise_wronskian D c 1 3)
    rw [← e1] at boolean_component_weight
    simpa only [map_mul, map_pow, norm_inv_two_complex_le_one, hc3, hM, ← hpn, ← hnb] using boolean_component_weight
  · have hM : max (w (c 0)) (w (c 1)) = w (c 0) := max_eq_left h
    refine valuation_bound_transfer_valuation_eighth_power_bounds hem valuation_bound_submodule_2 omega1_relation (le_max_right _ _) (hep 0 2) ?_
    have boolean_component_weight := w.map_add (c 1 ^ 7 * c 2 * pairwise_wronskian D c 0 1) (diff_eighth_powers c * pairwise_wronskian D c 0 2)
    rw [← e2] at boolean_component_weight
    simpa only [map_mul, map_pow, norm_inv_two_complex_le_one, hc3, hM, ← hpn, ← hnb] using boolean_component_weight

theorem product_identity_valuation_eighth_power_bounds {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (h2 : c 2 ≠ 0) :
    pairwise_wronskian D c 0 1 / c 2 ^ 2 * (pairwise_wronskian D c 1 3 / c 2 ^ 2) * (c 3 / c 2) =
      c 2 * def_valuation_family_main_theorem_5 D δ c - (c 0 / c 2) ^ 7 * (scaled_cross_difference D δ c 2 / c 2 ^ 3) ^ 2 -
        diff_eighth_powers c / c 2 ^ 8 * (c 0 / c 2) * (pairwise_wronskian D c 1 3 / c 2 ^ 2) ^ 2 := by
  unfold def_valuation_family_main_theorem_5
  field_simp
  ring

theorem valuation_subtraction_bound_valuation_eighth_power_bounds {F : Type} [Field F] (w : Valuation F Γ) (u y z : F) (P : Γ)
    (hu : w u ≤ P) : w (u - y - z) ≤ max P (max (w y) (w z)) := by
  refine le_trans (Valuation.map_sub w _ _) (max_le ?_ ?_)
  · exact le_trans (Valuation.map_sub w _ _)
      (max_le (le_max_of_le_left hu) (le_max_of_le_right (le_max_left _ _)))
  · exact le_max_of_le_right (le_max_right _ _)

theorem bound_2 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : sub_equiv_inductive D c)
    (hc0 : w (c 0) < norm_sup w c) (norm_inv_two_complex_le_one : w (c 2) = norm_sup w c) (hc3 : w (c 3) = norm_sup w c)
    (hla : w (pairwise_wronskian D c 1 3) = pair_sup D w c * norm_sup w c ^ 2) (X : Γ) (norm_sq_eq_x : Le_one_valuation_le_one D w δ c ≤ w 2 * X) :
    def_valuation_family_main_theorem_6 D w c * pair_sup D w c ≤ max (w 2 * X) (max ((w (c 0) / norm_sup w c) ^ 7 * extended_model D w δ c 2 ^ 2)
      (term_ajacic w c * (w (c 0) / norm_sup w c) * pair_sup D w c ^ 2)) := by
  have left_factor_ne_zero : c 2 ≠ 0 := hs.ne 2
  have exists_lift_with_decomposition : w (c 2) ≠ 0 := (Valuation.ne_zero_iff w).mpr left_factor_ne_zero
  have hn : norm_sup w c = w (c 2) := norm_inv_two_complex_le_one.symm
  have hpn : def_valuation_family_main_theorem_6 D w c = w (pairwise_wronskian D c 0 1 / c 2 ^ 2) := by
    rw [def_valuation_family_main_theorem_6, hn, map_div₀, map_pow]
  have hep : pair_sup D w c = w (pairwise_wronskian D c 1 3 / c 2 ^ 2) := by
    rw [map_div₀, map_pow, hla, hn, mul_div_assoc, div_self (pow_ne_zero 2 exists_lift_with_decomposition), mul_one]
  have ha : w (c 0) / norm_sup w c = w (c 0 / c 2) := by rw [hn, map_div₀]
  have hmn : extended_model D w δ c 2 = w (scaled_cross_difference D δ c 2 / c 2 ^ 3) := by rw [extended_model, hn, map_div₀, map_pow]
  have hnb : term_ajacic w c = w (diff_eighth_powers c / c 2 ^ 8) := by rw [term_ajacic, hn, map_div₀, map_pow]
  have scale_selection_trivial : Le_one_valuation_le_one D w δ c = w (c 2 * def_valuation_family_main_theorem_5 D δ c) := by
    rw [Le_one_valuation_le_one, if_neg (ne_of_lt hc0), if_pos norm_inv_two_complex_le_one, hn, map_mul]
  have h3 : w (c 3 / c 2) = 1 := by rw [map_div₀, hc3, hn, div_self exists_lift_with_decomposition]
  have key : def_valuation_family_main_theorem_6 D w c * pair_sup D w c = w (c 2 * def_valuation_family_main_theorem_5 D δ c - (c 0 / c 2) ^ 7 *
      (scaled_cross_difference D δ c 2 / c 2 ^ 3) ^ 2 - diff_eighth_powers c / c 2 ^ 8 * (c 0 / c 2) * (pairwise_wronskian D c 1 3 / c 2 ^ 2) ^ 2) := by
    rw [← product_identity_valuation_eighth_power_bounds D δ c left_factor_ne_zero, map_mul, map_mul, h3, mul_one, hpn, hep]
  have hu : w (c 2 * def_valuation_family_main_theorem_5 D δ c) ≤ w 2 * X := scale_selection_trivial ▸ norm_sq_eq_x
  have hy : w ((c 0 / c 2) ^ 7 * (scaled_cross_difference D δ c 2 / c 2 ^ 3) ^ 2) =
      w (c 0 / c 2) ^ 7 * w (scaled_cross_difference D δ c 2 / c 2 ^ 3) ^ 2 := by
    rw [map_mul, map_pow, map_pow]
  have hz : w (diff_eighth_powers c / c 2 ^ 8 * (c 0 / c 2) * (pairwise_wronskian D c 1 3 / c 2 ^ 2) ^ 2) =
      w (diff_eighth_powers c / c 2 ^ 8) * w (c 0 / c 2) * w (pairwise_wronskian D c 1 3 / c 2 ^ 2) ^ 2 := by
    rw [map_mul, map_mul, map_pow]
  rw [key, ha, hmn, hnb, hep, ← hy, ← hz]
  exact valuation_subtraction_bound_valuation_eighth_power_bounds w _ _ _ _ hu

theorem cyclic_shift {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    scaled_cross_difference D δ (four_permutations 1 c) 2 = -scaled_cross_difference D δ c 3 := by
  simp only [scaled_cross_difference, three_by_three_determinant_minor, four_permutations, Matrix.det_fin_three]
  simp [Fin.succAbove, Fin.lt_def]
  ring

theorem cyclic_invariance {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    norm_sup w (four_permutations 1 c) = norm_sup w c := by
  unfold norm_sup
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    obtain ⟨j, hj⟩ : ∃ j, c j = four_permutations 1 c i := by
      fin_cases i
      exacts [⟨1, rfl⟩, ⟨0, rfl⟩, ⟨3, rfl⟩, ⟨2, rfl⟩]
    rw [← hj]
    exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ j)
  · refine Finset.sup_le fun i _ => ?_
    obtain ⟨j, hj⟩ : ∃ j, four_permutations 1 c j = c i := by
      fin_cases i
      exacts [⟨1, rfl⟩, ⟨0, rfl⟩, ⟨3, rfl⟩, ⟨2, rfl⟩]
    rw [← hj]
    exact Finset.le_sup (f := fun i => w (four_permutations 1 c i)) (Finset.mem_univ j)

theorem cyclic_shift_formula {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    def_valuation_family_main_theorem_5 D δ (four_permutations 1 c) = (c 1 ^ 7 * scaled_cross_difference D δ c 3 ^ 2 + pairwise_wronskian D c 0 2 *
      (c 3 ^ 8 * c 2 * pairwise_wronskian D c 1 0 + -diff_eighth_powers c * c 1 * pairwise_wronskian D c 0 2)) / c 3 ^ 14 := by
  rw [def_valuation_family_main_theorem_5, cyclic_shift]
  simp only [four_permutations, diff_eighth_powers, pairwise_wronskian, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.cons_val, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  ring

theorem bound_cyclic {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : sub_equiv_inductive D c)
    (hc1 : w (c 1) < norm_sup w c) (norm_inv_two_complex_le_one : w (c 2) = norm_sup w c) (hc3 : w (c 3) = norm_sup w c)
    (hla : w (pairwise_wronskian D c 0 2) = pair_sup D w c * norm_sup w c ^ 2) (X : Γ)
    (norm_sq_eq_x : Le_one_valuation_le_one D w δ (four_permutations 1 c) ≤ w 2 * X) :
    def_valuation_family_main_theorem_6 D w c * pair_sup D w c ≤ max (w 2 * X) (max ((w (c 1) / norm_sup w c) ^ 7 * extended_model D w δ c 3 ^ 2)
      (term_ajacic w c * (w (c 1) / norm_sup w c) * pair_sup D w c ^ 2)) := by
  have valuation_bound_submodule_2 : norm_sup w c ≠ 0 := by rw [← norm_inv_two_complex_le_one]; exact (Valuation.ne_zero_iff w).2 (hs.ne 2)
  have h_intro_14 : 0 < norm_sup w c ^ 13 := zero_lt_iff.2 (pow_ne_zero _ valuation_bound_submodule_2)
  set m := scaled_cross_difference D δ c 3 with hm
  set P := pairwise_wronskian D c 0 2 with hP
  set Q := pairwise_wronskian D c 1 0 with hq_exists
  set T1 := c 1 ^ 7 * m ^ 2 with analytic_approx
  set approximation_hypotheses_valuation_definitions := P * (-diff_eighth_powers c * c 1 * P) with implies_chain_step
  set M := P * (c 3 ^ 8 * c 2 * Q) with hM
  set S := c 1 ^ 7 * m ^ 2 + P * (c 3 ^ 8 * c 2 * Q + -diff_eighth_powers c * c 1 * P) with hS
  have bounded_lie_approx : M = S - T1 - approximation_hypotheses_valuation_definitions := by rw [hM, hS, analytic_approx, implies_chain_step]; ring
  have h_bound_result : w M ≤ max (w S) (max (w T1) (w approximation_hypotheses_valuation_definitions)) := by
    rw [bounded_lie_approx]
    refine (w.map_sub _ _).trans (max_le ((w.map_sub _ _).trans ?_) ?_)
    · exact max_le_max le_rfl (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have h_has_fderiv : Le_one_valuation_le_one D w δ (four_permutations 1 c) = norm_sup w c * (w S / norm_sup w c ^ 14) := by
    have e0 : ¬ w (four_permutations 1 c 0) = norm_sup w c := ne_of_lt hc1
    have e2 : w (four_permutations 1 c 2) = norm_sup w c := hc3
    unfold Le_one_valuation_le_one
    rw [cyclic_invariance, if_neg e0, if_pos e2, cyclic_shift_formula, map_div₀, map_pow,
      hc3]
  have hQ : w Q = w (pairwise_wronskian D c 0 1) := by
    rw [show Q = -pairwise_wronskian D c 0 1 by rw [hq_exists]; simp only [pairwise_wronskian]; ring, w.map_neg]
  have derivation_mul_valuation_bound_valuation_quadratic_form_bounds : def_valuation_family_main_theorem_6 D w c * pair_sup D w c * norm_sup w c ^ 13 = w M := by
    simp only [hM, map_mul, map_pow, hc3, norm_inv_two_complex_le_one, hQ, hla, def_valuation_family_main_theorem_6]
    field_simp
  have C_times_plus_T_pow : Le_one_valuation_le_one D w δ (four_permutations 1 c) * norm_sup w c ^ 13 = w S := by rw [h_has_fderiv]; field_simp
  have h_index_one_identity : (w (c 1) / norm_sup w c) ^ 7 * extended_model D w δ c 3 ^ 2 * norm_sup w c ^ 13 = w T1 := by
    simp only [analytic_approx, map_mul, map_pow, extended_model, hm]
    field_simp
  have h_counting_eq_2 : term_ajacic w c * (w (c 1) / norm_sup w c) * pair_sup D w c ^ 2 * norm_sup w c ^ 13 = w approximation_hypotheses_valuation_definitions := by
    simp only [implies_chain_step, map_mul, Valuation.map_neg, hla, term_ajacic]
    field_simp
  have key : ∀ A : Γ, w M ≤ A * norm_sup w c ^ 13 → def_valuation_family_main_theorem_6 D w c * pair_sup D w c ≤ A := fun A h =>
    le_of_mul_le_mul_right (derivation_mul_valuation_bound_valuation_quadratic_form_bounds.symm ▸ h) h_intro_14
  rcases le_max_iff.1 h_bound_result with h | h
  · exact (key _ (h.trans C_times_plus_T_pow.ge)).trans (norm_sq_eq_x.trans (le_max_left _ _))
  rcases le_max_iff.1 h with h | h
  · exact (key _ (h.trans h_index_one_identity.ge)).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (key _ (h.trans h_counting_eq_2.ge)).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem seventh_power_symmetry {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (hs : sub_equiv_inductive D c) :
    c 2 ^ 7 * scaled_cross_difference D δ c 3 = c 3 ^ 7 * scaled_cross_difference D δ c 2 -
      4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) *
        pairwise_wronskian D c 0 1 := by
  have z_sub_x_ne_zero : (8 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 8]
    exact (map_ne_zero _).mpr (by norm_num)
  have hD : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) = 0 := by
    have e := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at e
    norm_num at e
    have opaque_ten_hypothesis_implication_chain : (8 : F) * (c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) - c 1 ^ 7 * D (c 1) -
        c 2 ^ 7 * D (c 2)) = 0 := by
      linear_combination e
    exact (mul_eq_zero.mp opaque_ten_hypothesis_implication_chain).resolve_left z_sub_x_ne_zero
  have s0 : (2 : Fin 4).succAbove 0 = 0 := by decide
  have s1 : (2 : Fin 4).succAbove 1 = 1 := by decide
  have s2 : (2 : Fin 4).succAbove 2 = 3 := by decide
  have t0 : (3 : Fin 4).succAbove 0 = 0 := by decide
  have t1 : (3 : Fin 4).succAbove 1 = 1 := by decide
  have t2 : (3 : Fin 4).succAbove 2 = 2 := by decide
  simp only [scaled_cross_difference, three_by_three_determinant_minor, pairwise_wronskian, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply, s0, s1,
    s2, t0, t1, t2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, Fin.succ_zero_eq_one]
  linear_combination (4 : F) * (-(D (c 0) * δ (c 1) - D (c 1) * δ (c 0)) * hs.eq +
    (c 0 * δ (c 1) - c 1 * δ (c 0)) * hD)

theorem c3_leq_max_c2 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient)
    (h2 : w 2 < 1) (hap : approximation_sequence 2 w δ) (c : Fin 4 → F) (hs : sub_equiv_inductive D c)
    (norm_inv_two_complex_le_one : w (c 2) = norm_sup w c) (hc3 : w (c 3) = norm_sup w c) :
    extended_model D w δ c 3 ≤ max (extended_model D w δ c 2) (def_valuation_family_main_theorem_6 D w c) := by
  have hF : ∀ k, w (c k) ≤ norm_sup w c := fun k =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ k)
  have hN : norm_sup w c ≠ 0 := by rw [← norm_inv_two_complex_le_one]; exact (Valuation.ne_zero_iff w).mpr (hs.ne 2)
  have h_9 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero _).mpr (by norm_num)
  have hx : ∀ k, w (c k ^ 4) ≤ norm_sup w c ^ 4 := fun k => by
    rw [map_pow]; exact pow_le_pow_left₀ zero_le (hF k) 4
  have h_poly_eval_2 := (polynomial_evaluation_main_result K F w δ h2 hap).1 c hs.eq
  have product_over_complement_vars : w (c 0 ^ 4 - c 1 ^ 4) ≤ norm_sup w c ^ 4 := (w.map_sub _ _).trans (max_le (hx 0) (hx 1))
  have choice_extension : w (c 0 ^ 4 - c 2 ^ 4) ≤ norm_sup w c ^ 4 := (w.map_sub _ _).trans (max_le (hx 0) (hx 2))
  have holds_quadratic_form_packing_bounds : w (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ≤ norm_sup w c ^ 4 :=
    (w.map_sub _ _).trans (max_le ((w.map_sub _ _).trans
      (max_le ((w.map_add _ _).trans (max_le (hx 0) (hx 3))) (hx 1))) (hx 2))
  have h_lift_comp : (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 = 2 * ((c 0 ^ 4 - c 1 ^ 4) *
      (c 0 ^ 4 - c 2 ^ 4) + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4) := by
    linear_combination (-1 : F) * hs.eq
  have fiber_product_construction : (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2 = (c 0 ^ 4 - c 1 ^ 4) *
      (c 0 ^ 4 - c 2 ^ 4) + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4 := by
    rw [h_lift_comp, mul_div_cancel_left₀ _ h_9]
  have h4 : w (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) -
      c 2 ^ 7 * δ (c 2))) ≤ norm_sup w c ^ 8 := by
    rw [← add_sub_cancel_right (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) -
      c 2 ^ 7 * δ (c 2))) ((c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2)]
    refine (w.map_sub _ _).trans (max_le (h_poly_eval_2.trans (mul_le_of_le_one_left zero_le h2.le)) ?_)
    rw [fiber_product_construction]
    refine (w.map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul, show norm_sup w c ^ 8 = norm_sup w c ^ 4 * norm_sup w c ^ 4 by rw [← pow_add]]
      exact mul_le_mul' product_over_complement_vars choice_extension
    · rw [map_mul, show norm_sup w c ^ 8 = norm_sup w c ^ 4 * norm_sup w c ^ 4 by rw [← pow_add]]
      exact mul_le_mul' holds_quadratic_form_packing_bounds (hx 3)
  have key := seventh_power_symmetry D δ c hs
  have hle : norm_sup w c ^ 7 * w (scaled_cross_difference D δ c 3) ≤
      norm_sup w c ^ 7 * max (w (scaled_cross_difference D δ c 2)) (norm_sup w c * w (pairwise_wronskian D c 0 1)) := by
    have e1 : norm_sup w c ^ 7 * w (scaled_cross_difference D δ c 3) = w (c 2 ^ 7 * scaled_cross_difference D δ c 3) := by
      rw [map_mul, map_pow, norm_inv_two_complex_le_one]
    rw [e1, key, mul_max]
    refine (w.map_sub _ _).trans (max_le_max (le_of_eq (by rw [map_mul, map_pow, hc3])) ?_)
    rw [map_mul, ← mul_assoc, ← pow_succ]
    exact mul_le_mul_left h4 _
  have h7 := le_of_mul_le_mul_left hle (pow_pos (zero_lt_iff.mpr hN) 7)
  have e2 : w (pairwise_wronskian D c 0 1) / norm_sup w c ^ 2 = norm_sup w c * w (pairwise_wronskian D c 0 1) / norm_sup w c ^ 3 := by
    rw [pow_succ' (norm_sup w c) 2, mul_div_mul_left _ _ hN]
  unfold extended_model def_valuation_family_main_theorem_6
  rw [e2]
  rcases le_max_iff.mp h7 with h | h
  · exact le_max_of_le_left (by
      rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _)
  · exact le_max_of_le_right (by
      rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _)

theorem valuation_eighth_power_equality_valuation_eighth_power_bounds {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hx : w x ≤ N) (hy : w y ≤ N) (hm : max (w x) (w y) = N) (hb : w (x ^ 8 - y ^ 8) < N ^ 8) :
    w x = N ∧ w y = N := by
  have key : ∀ u v : F, w u = N → w v ≤ N → w (u ^ 8 - v ^ 8) < N ^ 8 → w v = N := by
    intro u v hu boolean_component_weight hb'
    have h1 : w (u ^ 8) ≤ max (w (v ^ 8)) (w (u ^ 8 - v ^ 8)) := by
      have e : u ^ 8 = v ^ 8 + (u ^ 8 - v ^ 8) := by ring
      conv_lhs => rw [e]
      exact w.map_add _ _
    rw [map_pow, map_pow, hu] at h1
    have z_sub_x_ne_zero : N ^ 8 ≤ w v ^ 8 := by
      rcases le_max_iff.mp h1 with h | h
      · exact h
      · exact absurd h (not_le.mpr hb')
    exact le_antisymm boolean_component_weight ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp z_sub_x_ne_zero)
  rcases le_total (w x) (w y) with h | h
  · have h_10 : w y = N := by rw [← hm, max_eq_right h]
    refine ⟨key y x h_10 hx ?_, h_10⟩
    rwa [Valuation.map_sub_swap]
  · have h_alpha_coord_eq : w x = N := by rw [← hm, max_eq_left h]
    exact ⟨h_alpha_coord_eq, key x y h_alpha_coord_eq hy hb⟩

theorem swap_invariance_2 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    norm_sup w (swap_last_two c) = norm_sup w c := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i
    · exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 2)
    · exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 3)
    · exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 0)
    · exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 1)
  · apply Finset.sup_le
    intro i _
    fin_cases i
    · exact Finset.le_sup (f := fun i => w (swap_last_two c i)) (Finset.mem_univ 2)
    · exact Finset.le_sup (f := fun i => w (swap_last_two c i)) (Finset.mem_univ 3)
    · exact Finset.le_sup (f := fun i => w (swap_last_two c i)) (Finset.mem_univ 0)
    · exact Finset.le_sup (f := fun i => w (swap_last_two c i)) (Finset.mem_univ 1)

theorem all_valuations_equal_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (hs : sub_equiv_inductive D c)
    (hem : ¬ term_qmmesj w c < 1) (hr1_witness : term_qmmesj w (swap_last_two c) = 1) (hnb : term_ajacic w c < 1) :
    ∀ k, w (c k) = norm_sup w c := by
  have hle : ∀ k, w (c k) ≤ norm_sup w c := fun k =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ k)
  have hN : norm_sup w c ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hs.ne 0))) (hle 0))
  have valuation_bound_submodule_2 : 0 < norm_sup w c := zero_lt_iff.mpr hN
  have hbe : w (diff_eighth_powers c) < norm_sup w c ^ 8 := by
    have h := hnb
    unfold term_ajacic at h
    rwa [div_lt_iff₀ (pow_pos valuation_bound_submodule_2 8), one_mul] at h
  have height_zero_one_bound : max (w (c 0)) (w (c 1)) = norm_sup w c := by
    refine le_antisymm (max_le (hle 0) (hle 1)) ?_
    have h := not_lt.mp hem
    unfold term_qmmesj at h
    rwa [le_div_iff₀ valuation_bound_submodule_2, one_mul] at h
  have h23 : max (w (c 2)) (w (c 3)) = norm_sup w c := by
    have h := hr1_witness
    unfold term_qmmesj at h
    rw [swap_invariance_2, div_eq_one_iff_eq hN] at h
    exact h
  have h_b_e_scaling : w (c 2 ^ 8 - c 3 ^ 8) < norm_sup w c ^ 8 := by
    have e : c 2 ^ 8 - c 3 ^ 8 = diff_eighth_powers c := by
      unfold diff_eighth_powers
      linear_combination (-1 : F) * hs.eq
    rw [e]
    exact hbe
  obtain ⟨h0, h1⟩ := valuation_eighth_power_equality_valuation_eighth_power_bounds w (c 0) (c 1) _ (hle 0) (hle 1) height_zero_one_bound hbe
  obtain ⟨h2, h3⟩ := valuation_eighth_power_equality_valuation_eighth_power_bounds w (c 2) (c 3) _ (hle 2) (hle 3) h23 h_b_e_scaling
  intro k
  fin_cases k
  exacts [h0, h1, h2, h3]

theorem swap_index {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    scaled_cross_difference D δ (swap_last_two c) 0 = scaled_cross_difference D δ c 2 := by
  unfold scaled_cross_difference
  congr 1
  simp [three_by_three_determinant_minor, Matrix.det_fin_three, swap_last_two, Fin.succAbove, Fin.lt_def]
  ring

theorem valuation_u2_plus_v {F : Type} [Field F] (w : Valuation F Γ) (u v : F)
    (N e m X : Γ) (hN : N ≠ 0) (hX : X ≠ 0) (hu : w u = m * N ^ 3) (boolean_component_weight : w v = X * N ^ 6)
    (mem_map_witness : m < e) (hem : e * m ≤ X) : w (u ^ 2 + v) = X * N ^ 6 := by
  have exponential_inverse_for_level_two : m ^ 2 < X := by
    rcases eq_or_ne m 0 with h0 | h0
    · rw [h0, pow_two, mul_zero]
      exact zero_lt_iff.mpr hX
    · calc m ^ 2 = m * m := pow_two m
        _ < e * m := mul_lt_mul_of_pos_right mem_map_witness (zero_lt_iff.mpr h0)
        _ ≤ X := hem
  have hlt : w (u ^ 2) < w v := by
    rw [map_pow, hu, boolean_component_weight, mul_pow, ← pow_mul]
    exact mul_lt_mul_of_pos_right exponential_inverse_for_level_two (pow_pos (zero_lt_iff.mpr hN) _)
  rw [Valuation.map_add_eq_of_lt_right w hlt, boolean_component_weight]

theorem gamma_division_simplify (N X : Γ) (hN : N ≠ 0) : N * (X * N ^ 6 / N ^ 7) = X := by
  rw [mul_div_assoc', div_eq_iff (pow_ne_zero 7 hN), show N ^ 7 = N ^ 6 * N from pow_succ N 6]
  ac_rfl

theorem gamma_power_six_factorization (N : Γ) : N ^ 6 = N * N * N ^ 2 * N ^ 2 := by
  rw [show (6 : ℕ) = 1 + 1 + 2 + 2 from rfl, pow_add, pow_add, pow_add, pow_one]

theorem main_bound_case_non_small {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hAC : ∀ c : Fin 4 → F, sub_equiv_inductive D c → (∀ k, w (c k) = norm_sup w c) → term_ajacic w c < 1 →
      w (pairwise_wronskian D c 1 3) = pair_sup D w c * norm_sup w c ^ 2 →
      (pair_sup D w c * extended_model D w δ c 0) ^ 2 ≤
        max (max (w (def_valuation_family_main_theorem_3 D δ c) ^ 2) (term_hjnnub D w c)) ((w 2 * pair_sup D w c ^ 2) ^ 2))
    (hAD : ∀ c : Fin 4 → F, sub_equiv_inductive D c → w (c 0) = w (c 1) → w (c 2) = norm_sup w c →
      w (c 3) = norm_sup w c → term_ajacic w c < term_qmmesj w c ^ 8 → def_valuation_family_main_theorem_6 D w c ≤ term_qmmesj w c * pair_sup D w c →
      w (pairwise_wronskian D c 1 3) = pair_sup D w c * norm_sup w c ^ 2 →
      (term_qmmesj w c * pair_sup D w c * extended_model D w δ c 2) ^ 2 ≤
        max (max (w (def_valuation_family_main_theorem_3 D δ c) ^ 2) (term_hjnnub D w c)) ((w 2 * (term_qmmesj w c * pair_sup D w c) ^ 2) ^ 2))
    (h_le_sup_left : ∀ c : Fin 4 → F, sub_equiv_inductive D c → w (c 2) = norm_sup w c → w (c 3) = norm_sup w c →
      def_valuation_family_main_theorem_6 D w c < term_qmmesj w c * pair_sup D w c → w (pairwise_wronskian D c 2 3) < pair_sup D w c * norm_sup w c ^ 2 →
      (w (c 0) ≤ w (c 1) → w (pairwise_wronskian D c 1 3) = pair_sup D w c * norm_sup w c ^ 2) ∧
      (w (c 1) ≤ w (c 0) → w (pairwise_wronskian D c 0 2) = pair_sup D w c * norm_sup w c ^ 2))
    (h2 : w 2 < 1) (X : Γ) (hX : X ≠ 0) (c : Fin 4 → F) (hs : sub_equiv_inductive D c) (hem : ¬ term_qmmesj w c < 1)
    (hR : term_qmmesj w (swap_last_two c) = 1 ∧ term_ajacic w c < 1 ∧ cross_pair_norm D w c < pair_sup D w c ∧ def_valuation_family_main_theorem_8 D w δ c < pair_sup D w c)
    (hz : def_valuation_family_main_theorem_10 D w δ c = X ^ 2)
    (hd : ¬ def_valuation_family_main_theorem_10 D w δ c ≤ (w 2 * (term_qmmesj w c * pair_sup D w c) ^ 2) ^ 2)
    (h_val_nonneg_2 : sup_of_transformed_values D w δ c ≤ w 2 * X) :
    (cross_pair_norm D w c * pair_sup D w c) ^ 2 < X ^ 2 := by
  have cubic_diophantine_bound_for_helper_fn := all_valuations_equal_2 D w c hs hem hR.1 hR.2.1
  have hN : norm_sup w c ≠ 0 := by
    rw [← cubic_diophantine_bound_for_helper_fn 0]
    exact (Valuation.ne_zero_iff w).mpr (hs.ne 0)
  have hN2 : 0 < norm_sup w c ^ 2 := pow_pos (zero_lt_iff.mpr hN) 2
  have kron_delta_eq_one : term_qmmesj w c = 1 := by
    unfold term_qmmesj
    rw [cubic_diophantine_bound_for_helper_fn 0, cubic_diophantine_bound_for_helper_fn 1, max_self, div_self hN]
  have counting_bound : term_ajacic w c < term_qmmesj w c ^ 8 := by
    rw [kron_delta_eq_one, one_pow]
    exact hR.2.1
  have hz' := hz
  unfold def_valuation_family_main_theorem_10 at hz'
  rw [if_pos counting_bound] at hz'
  have hA2 : (cross_pair_norm D w c * pair_sup D w c) ^ 2 ≤ X ^ 2 := by
    rw [← hz']
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hP2 : term_hjnnub D w c ≤ X ^ 2 := by
    rw [← hz']
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have implies_euclidean_plane : w (def_valuation_family_main_theorem_3 D δ c) ^ 2 ≤ X ^ 2 := by
    rw [← hz']
    exact le_max_right _ _
  have h_intro_hypothesis : (w 2 * pair_sup D w c ^ 2) ^ 2 < X ^ 2 := by
    have h := not_le.mp hd
    rwa [hz, kron_delta_eq_one, one_mul] at h
  have bound : ∀ t : Γ,
      t ≤ max (max (w (def_valuation_family_main_theorem_3 D δ c) ^ 2) (term_hjnnub D w c)) ((w 2 * pair_sup D w c ^ 2) ^ 2) → t ≤ X ^ 2 :=
    fun t ht => ht.trans (max_le (max_le implies_euclidean_plane hP2) h_intro_hypothesis.le)
  have sqrt_le_linear_bound : ∀ a b : Γ, a ^ 2 ≤ b ^ 2 → a ≤ b := fun a b h =>
    (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h
  by_contra hlt
  have hX' : cross_pair_norm D w c * pair_sup D w c = X := le_antisymm (sqrt_le_linear_bound _ _ hA2) (sqrt_le_linear_bound _ _ (not_lt.mp hlt))
  have h_max_lt_bound : max (w (pairwise_wronskian D c 0 1)) (w (pairwise_wronskian D c 2 3)) < pair_sup D w c * norm_sup w c ^ 2 := by
    have h := hR.2.2.1
    unfold cross_pair_norm at h
    exact (div_lt_iff₀ hN2).mp h
  have hpn : def_valuation_family_main_theorem_6 D w c < term_qmmesj w c * pair_sup D w c := by
    rw [kron_delta_eq_one, one_mul]
    unfold def_valuation_family_main_theorem_6
    exact (div_lt_iff₀ hN2).mpr (lt_of_le_of_lt (le_max_left _ _) h_max_lt_bound)
  have h23 : w (pairwise_wronskian D c 2 3) < pair_sup D w c * norm_sup w c ^ 2 := lt_of_le_of_lt (le_max_right _ _) h_max_lt_bound
  have h13 := (h_le_sup_left c hs (cubic_diophantine_bound_for_helper_fn 2) (cubic_diophantine_bound_for_helper_fn 3) hpn h23).1 (le_of_eq ((cubic_diophantine_bound_for_helper_fn 0).trans (cubic_diophantine_bound_for_helper_fn 1).symm))
  have h_j_bound_2 : w 2 * X < X := by
    simpa using mul_lt_mul_of_pos_right h2 (zero_lt_iff.mpr hX)
  have hmn : ∀ k, extended_model D w δ c k < pair_sup D w c := fun k =>
    lt_of_le_of_lt (Finset.le_sup (f := extended_model D w δ c) (Finset.mem_univ k)) hR.2.2.2
  have hmi : ∀ k, w (scaled_cross_difference D δ c k) = extended_model D w δ c k * norm_sup w c ^ 3 := fun k => by
    unfold extended_model
    rw [div_mul_cancel₀ _ (pow_ne_zero 3 hN)]
  rcases le_total (w (pairwise_wronskian D c 0 1)) (w (pairwise_wronskian D c 2 3)) with hle | hle
  ·
    have hQ : w (pairwise_wronskian D c 2 3) = cross_pair_norm D w c * norm_sup w c ^ 2 := by
      unfold cross_pair_norm
      rw [max_eq_right hle, div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
    have hm0 : pair_sup D w c * extended_model D w δ c 0 ≤ X := sqrt_le_linear_bound _ _ (bound _ (hAC c hs cubic_diophantine_bound_for_helper_fn hR.2.1 h13))
    have boolean_component_weight : w (c 1 * c 2 * pairwise_wronskian D c 1 3 * pairwise_wronskian D c 2 3) = X * norm_sup w c ^ 6 := by
      simp only [map_mul]
      rw [cubic_diophantine_bound_for_helper_fn 1, cubic_diophantine_bound_for_helper_fn 2, h13, hQ, ← hX', gamma_power_six_factorization]
      ac_rfl
    have hsum := valuation_u2_plus_v w _ _ _ _ _ _ hN hX (hmi 0) boolean_component_weight (hmn 0) hm0
    have norm_sq_eq_x : Le_one_valuation_le_one D w δ c = X := by
      unfold Le_one_valuation_le_one
      rw [if_pos (cubic_diophantine_bound_for_helper_fn 0)]
      unfold def_valuation_family_main_theorem_4
      rw [map_div₀, map_pow, hsum, cubic_diophantine_bound_for_helper_fn 0]
      exact gamma_division_simplify _ _ hN
    have hle' : Le_one_valuation_le_one D w δ (four_permutations 0 c) ≤ sup_of_transformed_values D w δ c :=
      Finset.le_sup (f := fun k => Le_one_valuation_le_one D w δ (four_permutations k c)) (Finset.mem_univ 0)
    have hk : four_permutations 0 c = c := rfl
    rw [hk, norm_sq_eq_x] at hle'
    exact lt_irrefl _ (lt_of_le_of_lt (hle'.trans h_val_nonneg_2) h_j_bound_2)
  ·
    have hP : w (pairwise_wronskian D c 0 1) = cross_pair_norm D w c * norm_sup w c ^ 2 := by
      unfold cross_pair_norm
      rw [max_eq_left hle, div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
    have hD := hAD c hs ((cubic_diophantine_bound_for_helper_fn 0).trans (cubic_diophantine_bound_for_helper_fn 1).symm) (cubic_diophantine_bound_for_helper_fn 2) (cubic_diophantine_bound_for_helper_fn 3) counting_bound hpn.le h13
    rw [kron_delta_eq_one, one_mul] at hD
    have exponential_inverse_for_level_two : pair_sup D w c * extended_model D w δ c 2 ≤ X := sqrt_le_linear_bound _ _ (bound _ hD)
    have h_poly_coeff_nonneg : norm_sup w (swap_last_two c) = norm_sup w c := swap_invariance_2 w c
    have h31 : pairwise_wronskian D c 3 1 = -pairwise_wronskian D c 1 3 := by
      unfold pairwise_wronskian
      ring
    have boolean_component_weight : w (swap_last_two c 1 * swap_last_two c 2 * pairwise_wronskian D (swap_last_two c) 1 3 * pairwise_wronskian D (swap_last_two c) 2 3) =
        X * norm_sup w c ^ 6 := by
      show w (c 3 * c 0 * pairwise_wronskian D c 3 1 * pairwise_wronskian D c 0 1) = X * norm_sup w c ^ 6
      simp only [map_mul]
      rw [h31, Valuation.map_neg, cubic_diophantine_bound_for_helper_fn 3, cubic_diophantine_bound_for_helper_fn 0, h13, hP, ← hX', gamma_power_six_factorization]
      ac_rfl
    have hsum := valuation_u2_plus_v w _ _ _ _ _ _ hN hX (hmi 2) boolean_component_weight (hmn 2) exponential_inverse_for_level_two
    have norm_sq_eq_x : Le_one_valuation_le_one D w δ (swap_last_two c) = X := by
      unfold Le_one_valuation_le_one
      rw [if_pos (show w (swap_last_two c 0) = norm_sup w (swap_last_two c) from by rw [h_poly_coeff_nonneg]; exact cubic_diophantine_bound_for_helper_fn 2)]
      unfold def_valuation_family_main_theorem_4
      rw [swap_index, h_poly_coeff_nonneg, map_div₀, map_pow, hsum,
        show swap_last_two c 0 = c 2 from rfl, cubic_diophantine_bound_for_helper_fn 2]
      exact gamma_division_simplify _ _ hN
    have hle' : Le_one_valuation_le_one D w δ (four_permutations 2 c) ≤ sup_of_transformed_values D w δ c :=
      Finset.le_sup (f := fun k => Le_one_valuation_le_one D w δ (four_permutations k c)) (Finset.mem_univ 2)
    have hk : four_permutations 2 c = swap_last_two c := rfl
    rw [hk, norm_sq_eq_x] at hle'
    exact lt_irrefl _ (lt_of_le_of_lt (hle'.trans h_val_nonneg_2) h_j_bound_2)

theorem c2_c3_valuation_determined {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (w : Valuation F Γ) (c : Fin 4 → F) (hs : sub_equiv_inductive D c)
    (h_finite_family : w (c 0) < norm_sup w c) (h_valuation_bound_10 : w (c 1) < norm_sup w c) :
    w (c 2) = norm_sup w c ∧ w (c 3) = norm_sup w c := by
  have hle : ∀ i, w (c i) ≤ norm_sup w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (c i))
  have hi' : norm_sup w c = w (c i) := hi
  have hbe : w (c 2 ^ 8 - c 3 ^ 8) < norm_sup w c ^ 8 := by
    have e : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * hs.eq
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt ?_ ?_) <;> rw [map_pow]
    · exact pow_lt_pow_left₀ h_finite_family zero_le (by norm_num)
    · exact pow_lt_pow_left₀ h_valuation_bound_10 zero_le (by norm_num)
  have h23 : w (c 2) = norm_sup w c ∨ w (c 3) = norm_sup w c := by
    fin_cases i
    · exact absurd hi' (ne_of_gt h_finite_family)
    · exact absurd hi' (ne_of_gt h_valuation_bound_10)
    · exact Or.inl hi'.symm
    · exact Or.inr hi'.symm
  rcases h23 with h | h
  · refine ⟨h, ?_⟩
    by_contra kernel_nonzero_3
    have hl : w (c 3 ^ 8) < w (c 2 ^ 8) := by
      rw [map_pow, map_pow, h]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne (hle 3) kernel_nonzero_3) zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left w hl, map_pow, h] at hbe
    exact lt_irrefl _ hbe
  · refine ⟨?_, h⟩
    by_contra kernel_nonzero_3
    have hl : w (c 2 ^ 8) < w (c 3 ^ 8) := by
      rw [map_pow, map_pow, h]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne (hle 2) kernel_nonzero_3) zero_le (by norm_num)
    rw [Valuation.map_sub_swap, Valuation.map_sub_eq_of_lt_left w hl, map_pow, h] at hbe
    exact lt_irrefl _ hbe

theorem main_bound_case_small_equal_c0c1 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hAD : ∀ c : Fin 4 → F, sub_equiv_inductive D c → w (c 0) = w (c 1) → w (c 2) = norm_sup w c →
      w (c 3) = norm_sup w c → term_ajacic w c < term_qmmesj w c ^ 8 → def_valuation_family_main_theorem_6 D w c ≤ term_qmmesj w c * pair_sup D w c →
      w (pairwise_wronskian D c 1 3) = pair_sup D w c * norm_sup w c ^ 2 →
      (term_qmmesj w c * pair_sup D w c * extended_model D w δ c 2) ^ 2 ≤
        max (max (w (def_valuation_family_main_theorem_3 D δ c) ^ 2) (term_hjnnub D w c)) ((w 2 * (term_qmmesj w c * pair_sup D w c) ^ 2) ^ 2))
    (h_le_sup_left : ∀ c : Fin 4 → F, sub_equiv_inductive D c → w (c 2) = norm_sup w c → w (c 3) = norm_sup w c →
      def_valuation_family_main_theorem_6 D w c < term_qmmesj w c * pair_sup D w c → w (pairwise_wronskian D c 2 3) < pair_sup D w c * norm_sup w c ^ 2 →
      (w (c 0) ≤ w (c 1) → w (pairwise_wronskian D c 1 3) = pair_sup D w c * norm_sup w c ^ 2) ∧
      (w (c 1) ≤ w (c 0) → w (pairwise_wronskian D c 0 2) = pair_sup D w c * norm_sup w c ^ 2))
    (hAF : ∀ c : Fin 4 → F, sub_equiv_inductive D c → w (c 2) = norm_sup w c → w (c 3) = norm_sup w c →
      w (pairwise_wronskian D c 2 3) / norm_sup w c ^ 2 ≤ max (term_qmmesj w c ^ 6 * def_valuation_family_main_theorem_6 D w c) (term_ajacic w c * pair_sup D w c / term_qmmesj w c))
    (g_norm_bound : ∀ c : Fin 4 → F, sub_equiv_inductive D c → w (c 0) < norm_sup w c → w (c 2) = norm_sup w c → w (c 3) = norm_sup w c →
      w (pairwise_wronskian D c 1 3) = pair_sup D w c * norm_sup w c ^ 2 → ∀ X : Γ, Le_one_valuation_le_one D w δ c ≤ w 2 * X →
      def_valuation_family_main_theorem_6 D w c * pair_sup D w c ≤ max (w 2 * X) (max ((w (c 0) / norm_sup w c) ^ 7 * extended_model D w δ c 2 ^ 2)
        (term_ajacic w c * (w (c 0) / norm_sup w c) * pair_sup D w c ^ 2)))
    (h2 : w 2 < 1) (X : Γ) (hX : X ≠ 0) (c : Fin 4 → F) (hs : sub_equiv_inductive D c) (hem : term_qmmesj w c < 1)
    (hR : def_valuation_family_main_theorem_6 D w c < term_qmmesj w c * pair_sup D w c ∧ extended_model D w δ c 2 < term_qmmesj w c * pair_sup D w c)
    (height_zero_one_bound : w (c 0) = w (c 1))
    (hz : def_valuation_family_main_theorem_10 D w δ c = X ^ 2)
    (hd : ¬ def_valuation_family_main_theorem_10 D w δ c ≤ (w 2 * (term_qmmesj w c * pair_sup D w c) ^ 2) ^ 2)
    (h_val_nonneg_2 : sup_of_transformed_values D w δ c ≤ w 2 * X) :
    (cross_pair_norm D w c * pair_sup D w c) ^ 2 < X ^ 2 := by
  have hc0 : w (c 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hs.ne 0)
  have hle : ∀ i, w (c i) ≤ norm_sup w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have valuation_bound_submodule_2 : 0 < norm_sup w c := lt_of_lt_of_le (zero_lt_iff.mpr hc0) (hle 0)
  have hm : w (c 0) / norm_sup w c = term_qmmesj w c := by
    show w (c 0) / norm_sup w c = max (w (c 0)) (w (c 1)) / norm_sup w c
    rw [← height_zero_one_bound, max_self]
  have hw0 : w (c 0) = term_qmmesj w c * norm_sup w c := by rw [← hm, div_mul_cancel₀ _ valuation_bound_submodule_2.ne']
  have hm0 : 0 < term_qmmesj w c := by rw [← hm]; exact div_pos (zero_lt_iff.mpr hc0) valuation_bound_submodule_2
  have h_finite_family : w (c 0) < norm_sup w c := by rw [hw0]; exact mul_lt_of_lt_one_left valuation_bound_submodule_2 hem
  have h_valuation_bound_10 : w (c 1) < norm_sup w c := height_zero_one_bound ▸ h_finite_family
  obtain ⟨norm_inv_two_complex_le_one, hc3⟩ := c2_c3_valuation_determined w c hs h_finite_family h_valuation_bound_10
  have hnb : term_ajacic w c ≤ term_qmmesj w c ^ 8 := by
    show w (c 0 ^ 8 - c 1 ^ 8) / norm_sup w c ^ 8 ≤ _
    rw [div_le_iff₀ (pow_pos valuation_bound_submodule_2 8), ← mul_pow, ← hw0]
    refine le_trans (Valuation.map_sub w _ _) (max_le ?_ ?_) <;> rw [map_pow]
    rw [height_zero_one_bound]
  have he0 : 0 < pair_sup D w c := zero_lt_iff.mpr fun h => by
    have := hR.1
    rw [h, mul_zero] at this
    exact not_lt_zero this
  have h4 : w 4 ≤ 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]
    exact mul_le_one' h2.le h2.le
  have h_one_le_pow_8 : term_qmmesj w c ^ 6 ≤ 1 := pow_le_one₀ zero_le hem.le
  have hF := hAF c hs norm_inv_two_complex_le_one hc3
  have hmax : max (term_qmmesj w c ^ 6 * def_valuation_family_main_theorem_6 D w c) (term_ajacic w c * pair_sup D w c / term_qmmesj w c) < pair_sup D w c := by
    refine max_lt ?_ ?_
    · calc term_qmmesj w c ^ 6 * def_valuation_family_main_theorem_6 D w c ≤ def_valuation_family_main_theorem_6 D w c := mul_le_of_le_one_left zero_le h_one_le_pow_8
        _ < term_qmmesj w c * pair_sup D w c := hR.1
        _ < pair_sup D w c := mul_lt_of_lt_one_left he0 hem
    · rw [div_lt_iff₀ hm0]
      calc term_ajacic w c * pair_sup D w c ≤ term_qmmesj w c ^ 8 * pair_sup D w c := mul_le_mul_of_nonneg_right hnb zero_le
        _ = term_qmmesj w c ^ 7 * (pair_sup D w c * term_qmmesj w c) := by rw [pow_succ]; ac_rfl
        _ < pair_sup D w c * term_qmmesj w c :=
          mul_lt_of_lt_one_left (mul_pos he0 hm0) (pow_lt_one₀ zero_le hem (by norm_num))
  have h23 : w (pairwise_wronskian D c 2 3) < pair_sup D w c * norm_sup w c ^ 2 := by
    rw [← div_lt_iff₀ (pow_pos valuation_bound_submodule_2 2)]
    exact lt_of_le_of_lt hF hmax
  have hla := (h_le_sup_left c hs norm_inv_two_complex_le_one hc3 hR.1 h23).1 height_zero_one_bound.le
  have h_log_height_nonneg_3 : 0 < X := zero_lt_iff.mpr hX
  have hpos : term_hjnnub D w c ≤ X ^ 2 := by
    rw [← hz]; unfold def_valuation_family_main_theorem_10; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have h_intro_hypothesis : (w 2 * (term_qmmesj w c * pair_sup D w c) ^ 2) ^ 2 < X ^ 2 := by
    rw [← hz]; exact not_le.mp hd
  have h_witness_32 : term_ajacic w c * pair_sup D w c ^ 2 ≤ X * term_qmmesj w c ^ 6 := by
    rcases eq_or_ne (term_ajacic w c) 0 with hb | hb
    · rw [hb, zero_mul]; exact zero_le
    have h_approximation_bound : 0 < term_qmmesj w c ^ 4 * max (term_ajacic w c) (w 4 * term_qmmesj w c ^ 8) :=
      mul_pos (pow_pos hm0 4) (lt_of_lt_of_le (zero_lt_iff.mpr hb) (le_max_left _ _))
    have h_eval_eq_zero : term_qmmesj w c ^ 4 * max (term_ajacic w c) (w 4 * term_qmmesj w c ^ 8) ≤ term_qmmesj w c ^ 4 * term_qmmesj w c ^ 8 :=
      mul_le_mul_of_nonneg_left (max_le hnb (mul_le_of_le_one_left zero_le h4)) zero_le
    have h1 : pair_sup D w c ^ 4 * term_ajacic w c ^ 2 ≤ X ^ 2 * (term_qmmesj w c ^ 4 * term_qmmesj w c ^ 8) := by
      have h := hpos
      unfold term_hjnnub at h
      rw [div_le_iff₀ h_approximation_bound] at h
      exact h.trans (mul_le_mul_of_nonneg_left h_eval_eq_zero zero_le)
    have h3 : (term_ajacic w c * pair_sup D w c ^ 2) ^ 2 ≤ (X * term_qmmesj w c ^ 6) ^ 2 := by
      calc (term_ajacic w c * pair_sup D w c ^ 2) ^ 2 = pair_sup D w c ^ 4 * term_ajacic w c ^ 2 := by
            simp only [mul_pow, ← pow_mul]; ac_rfl
        _ ≤ X ^ 2 * (term_qmmesj w c ^ 4 * term_qmmesj w c ^ 8) := h1
        _ = (X * term_qmmesj w c ^ 6) ^ 2 := by simp only [mul_pow, ← pow_mul, ← pow_add]
    exact le_of_pow_le_pow_left₀ two_ne_zero zero_le h3
  have subalgebra_from_hypotheses : term_qmmesj w c * pair_sup D w c * extended_model D w δ c 2 ≤ X := by
    rcases lt_or_eq_of_le hnb with hb | hb
    · have h := hAD c hs height_zero_one_bound norm_inv_two_complex_le_one hc3 hb hR.1.le hla
      have hE : w (def_valuation_family_main_theorem_3 D δ c) ^ 2 ≤ X ^ 2 := by
        rw [← hz]; unfold def_valuation_family_main_theorem_10; rw [if_pos hb]; exact le_max_right _ _
      exact le_of_pow_le_pow_left₀ two_ne_zero zero_le
        (h.trans (max_le (max_le hE hpos) h_intro_hypothesis.le))
    · have h1 : (term_qmmesj w c * pair_sup D w c) ^ 2 * term_qmmesj w c ^ 6 ≤ X * term_qmmesj w c ^ 6 := by
        calc (term_qmmesj w c * pair_sup D w c) ^ 2 * term_qmmesj w c ^ 6 = term_ajacic w c * pair_sup D w c ^ 2 := by
              rw [hb, mul_pow, mul_right_comm, ← pow_add]
          _ ≤ X * term_qmmesj w c ^ 6 := h_witness_32
      have h2' := le_of_mul_le_mul_right h1 (pow_pos hm0 6)
      calc term_qmmesj w c * pair_sup D w c * extended_model D w δ c 2 ≤ term_qmmesj w c * pair_sup D w c * (term_qmmesj w c * pair_sup D w c) :=
            mul_le_mul_of_nonneg_left hR.2.le zero_le
        _ = (term_qmmesj w c * pair_sup D w c) ^ 2 := (sq _).symm
        _ ≤ X := h2'
  have hM2 : extended_model D w δ c 2 ^ 2 < X := by
    rcases eq_or_ne (extended_model D w δ c 2) 0 with h0 | h0
    · rw [h0, sq, mul_zero]; exact h_log_height_nonneg_3
    · calc extended_model D w δ c 2 ^ 2 = extended_model D w δ c 2 * extended_model D w δ c 2 := sq _
        _ < term_qmmesj w c * pair_sup D w c * extended_model D w δ c 2 :=
          mul_lt_mul_of_pos_right hR.2 (zero_lt_iff.mpr h0)
        _ ≤ X := subalgebra_from_hypotheses
  have norm_sq_eq_x : Le_one_valuation_le_one D w δ c ≤ w 2 * X := by
    refine le_trans ?_ h_val_nonneg_2
    have h := Finset.le_sup (f := fun k => Le_one_valuation_le_one D w δ (four_permutations k c)) (Finset.mem_univ 0)
    have hk : four_permutations 0 c = c := by simp [four_permutations]
    simp only [hk] at h
    exact h
  have hG := g_norm_bound c hs h_finite_family norm_inv_two_complex_le_one hc3 hla X norm_sq_eq_x
  rw [hm] at hG
  have gauss_theta_witness : def_valuation_family_main_theorem_6 D w c * pair_sup D w c < X := by
    refine lt_of_le_of_lt hG (max_lt (mul_lt_of_lt_one_left h_log_height_nonneg_3 h2) (max_lt ?_ ?_))
    · exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hem.le)) hM2
    · have h1 : term_ajacic w c * term_qmmesj w c * pair_sup D w c ^ 2 * term_qmmesj w c ^ 6 ≤ term_qmmesj w c ^ 7 * X * term_qmmesj w c ^ 6 := by
        calc term_ajacic w c * term_qmmesj w c * pair_sup D w c ^ 2 * term_qmmesj w c ^ 6
            = term_qmmesj w c ^ 7 * (term_ajacic w c * pair_sup D w c ^ 2) := by rw [pow_succ' (term_qmmesj w c) 6]; ac_rfl
          _ ≤ term_qmmesj w c ^ 7 * (X * term_qmmesj w c ^ 6) := mul_le_mul_of_nonneg_left h_witness_32 zero_le
          _ = term_qmmesj w c ^ 7 * X * term_qmmesj w c ^ 6 := (mul_assoc _ _ _).symm
      exact lt_of_le_of_lt (le_of_mul_le_mul_right h1 (pow_pos hm0 6))
        (mul_lt_of_lt_one_left h_log_height_nonneg_3 (pow_lt_one₀ zero_le hem (by norm_num)))
  have poly_range_bound_3 : w (pairwise_wronskian D c 2 3) / norm_sup w c ^ 2 * pair_sup D w c < X := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hF zero_le) ?_
    rcases max_choice (term_qmmesj w c ^ 6 * def_valuation_family_main_theorem_6 D w c) (term_ajacic w c * pair_sup D w c / term_qmmesj w c) with h | h <;>
      rw [h]
    · rw [mul_assoc]
      exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le h_one_le_pow_8) gauss_theta_witness
    · have h1 : term_ajacic w c * pair_sup D w c / term_qmmesj w c * pair_sup D w c * term_qmmesj w c ≤
          X * term_qmmesj w c ^ 5 * term_qmmesj w c := by
        calc term_ajacic w c * pair_sup D w c / term_qmmesj w c * pair_sup D w c * term_qmmesj w c = term_ajacic w c * pair_sup D w c ^ 2 := by
              rw [mul_right_comm, div_mul_cancel₀ _ hm0.ne', sq, mul_assoc]
          _ ≤ X * term_qmmesj w c ^ 6 := h_witness_32
          _ = X * term_qmmesj w c ^ 5 * term_qmmesj w c := by rw [mul_assoc, ← pow_succ]
      exact lt_of_le_of_lt (le_of_mul_le_mul_right h1 hm0)
        (mul_lt_of_lt_one_right h_log_height_nonneg_3 (pow_lt_one₀ zero_le hem (by norm_num)))
  have hnn : cross_pair_norm D w c * pair_sup D w c < X := by
    show max (w (pairwise_wronskian D c 0 1)) (w (pairwise_wronskian D c 2 3)) / norm_sup w c ^ 2 * pair_sup D w c < X
    rcases max_choice (w (pairwise_wronskian D c 0 1)) (w (pairwise_wronskian D c 2 3)) with h | h <;> rw [h]
    · exact gauss_theta_witness
    · exact poly_range_bound_3
  exact pow_lt_pow_left₀ hnn zero_le two_ne_zero

theorem lt_one_mul_leq_lt {a b X : Γ} (ha : a < 1) (hb : b ≤ X) (hX : X ≠ 0) :
    a * b < X := by
  rcases eq_or_ne b 0 with rfl | corollary_Q
  · rw [mul_zero]; exact zero_lt_iff.mpr hX
  · exact lt_of_lt_of_le (mul_lt_of_lt_one_left (zero_lt_iff.mpr corollary_Q) ha) hb

theorem valuation_eighth_power_diff_neq {F : Type} [Field F] (w : Valuation F Γ) (x y : F)
    (h : w x ≠ w y) : w (x ^ 8 - y ^ 8) = max (w x) (w y) ^ 8 := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [w.map_sub_eq_of_lt_right (by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)),
      map_pow, max_eq_right h.le]
  · rw [w.map_sub_eq_of_lt_left (by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)),
      map_pow, max_eq_left h.le]

theorem m8_r_e2_lt_X {m r e X : Γ} (hm : m < 1) (hr : r ≤ m) (hX : (m * e) ^ 2 ≤ X)
    (h_log_height_nonneg_3 : X ≠ 0) : m ^ 8 * r * e ^ 2 < X := by
  have h : m ^ 8 * r * e ^ 2 ≤ m ^ 7 * (m * e) ^ 2 := by
    calc m ^ 8 * r * e ^ 2 ≤ m ^ 8 * m * e ^ 2 := mul_le_mul_left (mul_le_mul_right hr _) _
      _ = m ^ 7 * (m * e) ^ 2 := by
        rw [mul_pow, sq m, (pow_succ m 7 : m ^ 8 = m ^ 7 * m)]
        simp only [mul_comm, mul_assoc, mul_left_comm]
  exact lt_of_le_of_lt h (lt_one_mul_leq_lt (pow_lt_one₀ zero_le hm (by norm_num)) hX h_log_height_nonneg_3)

theorem main_bound_case_small_neq_c0c1 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (h_le_sup_left : ∀ c : Fin 4 → F, sub_equiv_inductive D c → w (c 2) = norm_sup w c → w (c 3) = norm_sup w c →
      def_valuation_family_main_theorem_6 D w c < term_qmmesj w c * pair_sup D w c → w (pairwise_wronskian D c 2 3) < pair_sup D w c * norm_sup w c ^ 2 →
      (w (c 0) ≤ w (c 1) → w (pairwise_wronskian D c 1 3) = pair_sup D w c * norm_sup w c ^ 2) ∧
      (w (c 1) ≤ w (c 0) → w (pairwise_wronskian D c 0 2) = pair_sup D w c * norm_sup w c ^ 2))
    (hAF : ∀ c : Fin 4 → F, sub_equiv_inductive D c → w (c 2) = norm_sup w c → w (c 3) = norm_sup w c →
      w (pairwise_wronskian D c 2 3) / norm_sup w c ^ 2 ≤ max (term_qmmesj w c ^ 6 * def_valuation_family_main_theorem_6 D w c) (term_ajacic w c * pair_sup D w c / term_qmmesj w c))
    (g_norm_bound : ∀ c : Fin 4 → F, sub_equiv_inductive D c → w (c 0) < norm_sup w c → w (c 2) = norm_sup w c → w (c 3) = norm_sup w c →
      w (pairwise_wronskian D c 1 3) = pair_sup D w c * norm_sup w c ^ 2 → ∀ X : Γ, Le_one_valuation_le_one D w δ c ≤ w 2 * X →
      def_valuation_family_main_theorem_6 D w c * pair_sup D w c ≤ max (w 2 * X) (max ((w (c 0) / norm_sup w c) ^ 7 * extended_model D w δ c 2 ^ 2)
        (term_ajacic w c * (w (c 0) / norm_sup w c) * pair_sup D w c ^ 2)))
    (h_subgroup_le : ∀ c : Fin 4 → F, sub_equiv_inductive D c → w (c 1) < norm_sup w c → w (c 2) = norm_sup w c → w (c 3) = norm_sup w c →
      w (pairwise_wronskian D c 0 2) = pair_sup D w c * norm_sup w c ^ 2 → ∀ X : Γ, Le_one_valuation_le_one D w δ (four_permutations 1 c) ≤ w 2 * X →
      def_valuation_family_main_theorem_6 D w c * pair_sup D w c ≤ max (w 2 * X) (max ((w (c 1) / norm_sup w c) ^ 7 * extended_model D w δ c 3 ^ 2)
        (term_ajacic w c * (w (c 1) / norm_sup w c) * pair_sup D w c ^ 2)))
    (hAI : ∀ c : Fin 4 → F, sub_equiv_inductive D c → w (c 2) = norm_sup w c → w (c 3) = norm_sup w c →
      extended_model D w δ c 3 ≤ max (extended_model D w δ c 2) (def_valuation_family_main_theorem_6 D w c))
    (h2 : w 2 < 1) (X : Γ) (hX : X ≠ 0) (c : Fin 4 → F) (hs : sub_equiv_inductive D c) (hem : term_qmmesj w c < 1)
    (hR : def_valuation_family_main_theorem_6 D w c < term_qmmesj w c * pair_sup D w c ∧ extended_model D w δ c 2 < term_qmmesj w c * pair_sup D w c)
    (height_zero_one_bound : w (c 0) ≠ w (c 1))
    (hz : def_valuation_family_main_theorem_10 D w δ c = X ^ 2)
    (hd : ¬ def_valuation_family_main_theorem_10 D w δ c ≤ (w 2 * (term_qmmesj w c * pair_sup D w c) ^ 2) ^ 2)
    (h_val_nonneg_2 : sup_of_transformed_values D w δ c ≤ w 2 * X) :
    (cross_pair_norm D w c * pair_sup D w c) ^ 2 < X ^ 2 := by
  obtain ⟨hpn, h_shift_two⟩ := hR
  have kernel_nonzero_3 : ∀ i, w (c i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).mpr (hs.ne i)
  have hle : ∀ i, w (c i) ≤ norm_sup w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have hN : 0 < norm_sup w c := lt_of_lt_of_le (zero_lt_iff.mpr (kernel_nonzero_3 0)) (hle 0)
  have hr1_witness : max (w (c 0)) (w (c 1)) / norm_sup w c < 1 := hem
  have hM : max (w (c 0)) (w (c 1)) < norm_sup w c := (div_lt_one₀ hN).mp hr1_witness
  have h_radius_ineq : w (c 0) < norm_sup w c := lt_of_le_of_lt (le_max_left _ _) hM
  have h_dist_bound_3 : w (c 1) < norm_sup w c := lt_of_le_of_lt (le_max_right _ _) hM
  have hsub : c 3 ^ 8 - c 2 ^ 8 = c 1 ^ 8 - c 0 ^ 8 := by linear_combination hs.eq
  have h_j_bound_2 : w (c 1 ^ 8 - c 0 ^ 8) < norm_sup w c ^ 8 :=
    w.map_sub_lt (by rw [map_pow]; exact pow_lt_pow_left₀ h_dist_bound_3 zero_le (by norm_num))
      (by rw [map_pow]; exact pow_lt_pow_left₀ h_radius_ineq zero_le (by norm_num))
  have hA : w (c 2) = norm_sup w c → w (c 3) = norm_sup w c := by
    intro he
    by_contra h3
    have h_g3_fixed : w (c 3) < norm_sup w c := lt_of_le_of_ne (hle 3) h3
    have boolean_component_weight : w (c 3 ^ 8 - c 2 ^ 8) = norm_sup w c ^ 8 := by
      rw [w.map_sub_eq_of_lt_right (by
        rw [map_pow, map_pow, he]; exact pow_lt_pow_left₀ h_g3_fixed zero_le (by norm_num)),
        map_pow, he]
    rw [hsub] at boolean_component_weight
    exact absurd boolean_component_weight (ne_of_lt h_j_bound_2)
  have hB : w (c 3) = norm_sup w c → w (c 2) = norm_sup w c := by
    intro he
    by_contra h2'
    have t_sq_le_iterate_113 : w (c 2) < norm_sup w c := lt_of_le_of_ne (hle 2) h2'
    have boolean_component_weight : w (c 3 ^ 8 - c 2 ^ 8) = norm_sup w c ^ 8 := by
      rw [w.map_sub_eq_of_lt_left (by
        rw [map_pow, map_pow, he]; exact pow_lt_pow_left₀ t_sq_le_iterate_113 zero_le (by norm_num)),
        map_pow, he]
    rw [hsub] at boolean_component_weight
    exact absurd boolean_component_weight (ne_of_lt h_j_bound_2)
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (c i))
  have hi' : norm_sup w c = w (c i) := hi
  obtain ⟨h2_applied, h_prop_factorization⟩ : w (c 2) = norm_sup w c ∧ w (c 3) = norm_sup w c := by
    fin_cases i
    · exact absurd hi' (ne_of_gt h_radius_ineq)
    · exact absurd hi' (ne_of_gt h_dist_bound_3)
    · exact ⟨hi'.symm, hA hi'.symm⟩
    · exact ⟨hB hi'.symm, hi'.symm⟩
  have hbe : w (diff_eighth_powers c) = max (w (c 0)) (w (c 1)) ^ 8 := valuation_eighth_power_diff_neq w _ _ height_zero_one_bound
  have hnb : term_ajacic w c = term_qmmesj w c ^ 8 := by
    unfold term_ajacic term_qmmesj; rw [hbe, div_pow]
  have hE : term_qmmesj w c * pair_sup D w c ≠ 0 := (lt_of_le_of_lt zero_le hpn).ne'
  have h_pow_ne_zero_3 : term_qmmesj w c ≠ 0 := left_ne_zero_of_mul hE
  have h_pow_pos_2 : pair_sup D w c ≠ 0 := right_ne_zero_of_mul hE
  have kron_delta_eq_one : term_qmmesj w c ≤ 1 := hem.le
  have h_lift_decomposition : w 4 < 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact lt_one_mul_leq_lt h2 h2.le one_ne_zero
  have hpos : term_hjnnub D w c = (term_qmmesj w c * pair_sup D w c) ^ 4 := by
    have hmax : max (term_ajacic w c) (w 4 * term_qmmesj w c ^ 8) = term_qmmesj w c ^ 8 := by
      rw [hnb]; exact max_eq_left (mul_le_of_le_one_left zero_le h_lift_decomposition.le)
    unfold term_hjnnub
    rw [hmax, hnb, div_eq_iff (mul_ne_zero (pow_ne_zero _ h_pow_ne_zero_3) (pow_ne_zero _ h_pow_ne_zero_3)),
      mul_pow, ← pow_mul, ← pow_add, mul_comm (term_qmmesj w c ^ 4) (pair_sup D w c ^ 4), mul_assoc,
      ← pow_add]
  have hXE : (term_qmmesj w c * pair_sup D w c) ^ 2 ≤ X := by
    refine le_of_not_gt fun hlt => ?_
    have h1 : X ^ 2 < ((term_qmmesj w c * pair_sup D w c) ^ 2) ^ 2 := pow_lt_pow_left₀ hlt zero_le two_ne_zero
    have h2' : term_hjnnub D w c ≤ X ^ 2 := by
      rw [← hz]; unfold def_valuation_family_main_theorem_10; exact le_trans (le_max_right _ _) (le_max_left _ _)
    rw [hpos, (pow_mul _ 2 2 : (term_qmmesj w c * pair_sup D w c) ^ 4 = _)] at h2'
    exact absurd h2' (not_le.mpr h1)
  have lin_comb_bound : w (pairwise_wronskian D c 2 3) / norm_sup w c ^ 2 ≤
      max (term_qmmesj w c ^ 6 * def_valuation_family_main_theorem_6 D w c) (term_qmmesj w c ^ 7 * pair_sup D w c) := by
    have h := hAF c hs h2_applied h_prop_factorization
    rwa [hnb, (pow_succ (term_qmmesj w c) 7 : term_qmmesj w c ^ 8 = term_qmmesj w c ^ 7 * term_qmmesj w c), mul_right_comm,
      mul_div_cancel_right₀ _ h_pow_ne_zero_3] at h
  have term_fcxpvw : w (pairwise_wronskian D c 2 3) < pair_sup D w c * norm_sup w c ^ 2 := by
    have hN2 : 0 < norm_sup w c ^ 2 := zero_lt_iff.mpr (pow_ne_zero 2 hN.ne')
    refine (div_lt_iff₀ hN2).mp (lt_of_le_of_lt lin_comb_bound (max_lt ?_ ?_))
    · exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le kron_delta_eq_one))
        (lt_of_lt_of_le hpn (mul_le_of_le_one_left zero_le kron_delta_eq_one))
    · exact lt_one_mul_leq_lt (pow_lt_one₀ zero_le hem (by norm_num)) le_rfl h_pow_pos_2
  have hr0 : w (c 0) / norm_sup w c ≤ term_qmmesj w c := by
    unfold term_qmmesj
    simpa only [div_eq_mul_inv] using
      mul_le_mul_left (le_max_left (w (c 0)) (w (c 1))) (norm_sup w c)⁻¹
  have hr1 : w (c 1) / norm_sup w c ≤ term_qmmesj w c := by
    unfold term_qmmesj
    simpa only [div_eq_mul_inv] using
      mul_le_mul_left (le_max_right (w (c 0)) (w (c 1))) (norm_sup w c)⁻¹
  have h_valuation_le_w : ∀ k, Le_one_valuation_le_one D w δ (four_permutations k c) ≤ w 2 * X := fun k =>
    le_trans (Finset.le_sup (f := fun k => Le_one_valuation_le_one D w δ (four_permutations k c)) (Finset.mem_univ k)) h_val_nonneg_2
  have analytic_approx : w 2 * X < X := lt_one_mul_leq_lt h2 le_rfl hX
  have coeff_sq_bound : def_valuation_family_main_theorem_6 D w c * pair_sup D w c < X := by
    rcases lt_or_gt_of_ne height_zero_one_bound with h | h
    · have hla := (h_le_sup_left c hs h2_applied h_prop_factorization hpn term_fcxpvw).1 h.le
      refine lt_of_le_of_lt (g_norm_bound c hs h_radius_ineq h2_applied h_prop_factorization hla X (h_valuation_le_w 0)) (max_lt analytic_approx (max_lt ?_ ?_))
      · exact lt_of_le_of_lt
          (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le (le_trans hr0 kron_delta_eq_one)))
          (lt_of_lt_of_le (pow_lt_pow_left₀ h_shift_two zero_le two_ne_zero) hXE)
      · rw [hnb]; exact m8_r_e2_lt_X hem hr0 hXE hX
    · have hla := (h_le_sup_left c hs h2_applied h_prop_factorization hpn term_fcxpvw).2 h.le
      have m_ge_three : extended_model D w δ c 3 < term_qmmesj w c * pair_sup D w c :=
        lt_of_le_of_lt (hAI c hs h2_applied h_prop_factorization) (max_lt h_shift_two hpn)
      refine lt_of_le_of_lt (h_subgroup_le c hs h_dist_bound_3 h2_applied h_prop_factorization hla X (h_valuation_le_w 1)) (max_lt analytic_approx (max_lt ?_ ?_))
      · exact lt_of_le_of_lt
          (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le (le_trans hr1 kron_delta_eq_one)))
          (lt_of_lt_of_le (pow_lt_pow_left₀ m_ge_three zero_le two_ne_zero) hXE)
      · rw [hnb]; exact m8_r_e2_lt_X hem hr1 hXE hX
  have h_sq_bound_2 : cross_pair_norm D w c * pair_sup D w c < X := by
    unfold cross_pair_norm
    rcases max_choice (w (pairwise_wronskian D c 0 1)) (w (pairwise_wronskian D c 2 3)) with h | h <;> rw [h]
    · exact coeff_sq_bound
    · refine lt_of_le_of_lt (mul_le_mul_left lin_comb_bound _) ?_
      rcases max_choice (term_qmmesj w c ^ 6 * def_valuation_family_main_theorem_6 D w c) (term_qmmesj w c ^ 7 * pair_sup D w c) with h' | h' <;>
        rw [h']
      · rw [mul_assoc]
        exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le kron_delta_eq_one)) coeff_sq_bound
      · have he : term_qmmesj w c ^ 7 * pair_sup D w c * pair_sup D w c =
            term_qmmesj w c ^ 5 * (term_qmmesj w c * pair_sup D w c) ^ 2 := by
          rw [mul_pow, sq (pair_sup D w c), (pow_add (term_qmmesj w c) 5 2 : term_qmmesj w c ^ 7 = _)]
          simp only [mul_comm, mul_assoc, mul_left_comm]
        rw [he]
        exact lt_one_mul_leq_lt (pow_lt_one₀ zero_le hem (by norm_num)) hXE hX
  exact pow_lt_pow_left₀ h_sq_bound_2 zero_le two_ne_zero

end valuation_eighth_power_bounds

theorem valuation_eighth_power_bounds (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice) (h_cond_2 : choice_nonvanishing) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (morphism_evaluation_at_points : exists_transformed_bound D S.base_valuation S.δ0 (flat_case_split (algebraMap K F z) i a) X)
    (hF : ¬ normalization_structure D S.base_valuation S.δ0 (flat_case_split (algebraMap K F z) i a) X) (s : Bool)
    (hR : def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) (i, s)))
    (h2 : def_valuation_family_main_theorem_10 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : conditional_bound_or_sup D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) (i, s)) ≤ S.base_valuation 2 * X) :
    (cross_pair_norm D S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) * pair_sup D S.base_valuation (permuted_b a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2 := by
  have hX : X ≠ 0 := ht.1.1
  have h_pair_right : S.base_valuation 2 < 1 := by exact_mod_cast S.small
  by_cases hd : def_valuation_family_main_theorem_10 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) (i, s)) ≤
      (S.base_valuation 2 * (term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) *
        pair_sup D S.base_valuation (permuted_b a (algebraMap K F z) (i, s))) ^ 2) ^ 2
  · rw [symbol_factorization_under_valuation_bound D S.base_valuation S.δ0 _ hd] at hN
    exact sq_bound_from_scaled_lt_one h_pair_right hX hN
  ·
    have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
    have h_solution_exists : sub_equiv_inductive D (permuted_b a (algebraMap K F z) (i, s)) :=
      (h_module_ext K F D S.base_valuation S.δ0 a (algebraMap K F z) h_pair_right S.alpha_idempotent_on_projection hζ hs (i, s)).1
    have h_val_nonneg_2 : sup_of_transformed_values D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) (i, s)) ≤ S.base_valuation 2 * X := by
      unfold conditional_bound_or_sup at hN
      rwa [if_neg hd] at hN
    have exp_cancel := bounded_height_framework.valuation_family_main_theorem.value_group_decomposition_and_root_selection.valuation_eighth_power_bounds.symbol_eighth_power_valuation_bound D S.base_valuation S.δ0 polynomial_evaluation_main_result h_pair_right S.alpha_idempotent_on_projection
    have hAB := bounded_height_framework.valuation_family_main_theorem.value_group_decomposition_and_root_selection.valuation_eighth_power_bounds.valuation_bounds_3 D S.base_valuation S.δ0 S.alpha_idempotent_on_projection
    have hAC := bounded_height_framework.valuation_family_main_theorem.value_group_decomposition_and_root_selection.valuation_eighth_power_bounds.main_valuation_inequality_valuation_eighth_power_bounds D S.base_valuation S.δ0 exp_cancel hAB h_pair_right S.alpha_idempotent_on_projection
    have hAD := bounded_height_framework.valuation_family_main_theorem.value_group_decomposition_and_root_selection.valuation_eighth_power_bounds.main_valuation_bound_valuation_eighth_power_bounds D S.base_valuation S.δ0 exp_cancel hAB h_pair_right S.alpha_idempotent_on_projection
    have h_le_sup_left := bounded_height_framework.valuation_family_main_theorem.value_group_decomposition_and_root_selection.valuation_eighth_power_bounds.conditional_equality D S.base_valuation
    have hAF := bounded_height_framework.valuation_family_main_theorem.value_group_decomposition_and_root_selection.valuation_eighth_power_bounds.valuation_upper_bound_valuation_eighth_power_bounds D S.base_valuation
    have g_norm_bound := bounded_height_framework.valuation_family_main_theorem.value_group_decomposition_and_root_selection.valuation_eighth_power_bounds.bound_2 D S.base_valuation S.δ0
    have h_subgroup_le := bounded_height_framework.valuation_family_main_theorem.value_group_decomposition_and_root_selection.valuation_eighth_power_bounds.bound_cyclic D S.base_valuation S.δ0
    have hAI := bounded_height_framework.valuation_family_main_theorem.value_group_decomposition_and_root_selection.valuation_eighth_power_bounds.c3_leq_max_c2 D S.base_valuation S.δ0 polynomial_evaluation_main_result h_pair_right S.alpha_idempotent_on_projection
    by_cases hem : term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) < 1
    · have hR' := hR
      rw [def_valuation_family_main_theorem_9, if_pos hem] at hR'
      by_cases height_zero_one_bound : S.base_valuation (permuted_b a (algebraMap K F z) (i, s) 0) = S.base_valuation (permuted_b a (algebraMap K F z) (i, s) 1)
      · exact bounded_height_framework.valuation_family_main_theorem.value_group_decomposition_and_root_selection.valuation_eighth_power_bounds.main_bound_case_small_equal_c0c1 D S.base_valuation S.δ0 hAD h_le_sup_left hAF g_norm_bound h_pair_right X hX _ h_solution_exists hem hR' height_zero_one_bound
          h2 hd h_val_nonneg_2
      · exact bounded_height_framework.valuation_family_main_theorem.value_group_decomposition_and_root_selection.valuation_eighth_power_bounds.main_bound_case_small_neq_c0c1 D S.base_valuation S.δ0 h_le_sup_left hAF g_norm_bound h_subgroup_le hAI h_pair_right X hX _ h_solution_exists hem hR'
          height_zero_one_bound h2 hd h_val_nonneg_2
    · have hR' := hR
      rw [def_valuation_family_main_theorem_9, if_neg hem] at hR'
      exact bounded_height_framework.valuation_family_main_theorem.value_group_decomposition_and_root_selection.valuation_eighth_power_bounds.main_bound_case_non_small D S.base_valuation S.δ0 hAC hAD h_le_sup_left h_pair_right X hX _ h_solution_exists hem hR' h2 hd h_val_nonneg_2

theorem max_of_four_equals_pairwise_max {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    norm_sup w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  simp [norm_sup, Fin.univ_succ, max_assoc]

theorem max_valuation_invariant_under_reorder {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    norm_sup w (swap_last_two c) = norm_sup w c := by
  rw [max_of_four_equals_pairwise_max, max_of_four_equals_pairwise_max]
  exact max_comm _ _

theorem valuation_eighth_power_difference_bound {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (h : w (x ^ 8 - y ^ 8) < max (w x) (w y) ^ 8) : w x = w y := by
  rcases lt_trichotomy (w x) (w y) with hl | he | hl
  · have z_sub_x_ne_zero : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le (by norm_num)
    rw [Valuation.map_sub_swap, Valuation.map_sub_eq_of_lt_left w z_sub_x_ne_zero, map_pow,
      max_eq_right hl.le] at h
    exact absurd h (lt_irrefl _)
  · exact he
  · have z_sub_x_ne_zero : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left w z_sub_x_ne_zero, map_pow, max_eq_left hl.le] at h
    exact absurd h (lt_irrefl _)

theorem valuation_strict_inequality_under_swap {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {w : Valuation F Γ} {b : Fin 4 → F} (hs : sub_equiv_inductive D b)
    (hn : term_ajacic w b ≠ min_pair_ratio w b ^ 8) (s : Bool) : term_ajacic w (conditional_swap s b) < term_qmmesj w (conditional_swap s b) ^ 8 := by
  have h_index_one_expand : diff_eighth_powers b = b 2 ^ 8 - b 3 ^ 8 := by unfold diff_eighth_powers; linear_combination hs.eq
  have quadratic_form_real_part_nonnegativity : norm_sup w b ≠ 0 := by
    have : w (b 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hs.ne 0)
    intro h; apply this; apply le_antisymm _ zero_le
    rw [← h, max_of_four_equals_pairwise_max]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hpos : 0 < norm_sup w b ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ quadratic_form_real_part_nonnegativity)
  have hle : term_ajacic w b ≤ min_pair_ratio w b ^ 8 := by
    unfold term_ajacic min_pair_ratio; rw [div_pow, div_le_div_iff_of_pos_right hpos]
    have height_zero_one_bound : w (diff_eighth_powers b) ≤ max (w (b 0)) (w (b 1)) ^ 8 := by
      refine le_trans (Valuation.map_sub _ _ _) ?_
      rw [map_pow, map_pow]
      exact max_le (pow_le_pow_left₀ zero_le (le_max_left _ _) 8)
        (pow_le_pow_left₀ zero_le (le_max_right _ _) 8)
    have h23 : w (diff_eighth_powers b) ≤ max (w (b 2)) (w (b 3)) ^ 8 := by
      rw [h_index_one_expand]; refine le_trans (Valuation.map_sub _ _ _) ?_
      rw [map_pow, map_pow]
      exact max_le (pow_le_pow_left₀ zero_le (le_max_left _ _) 8)
        (pow_le_pow_left₀ zero_le (le_max_right _ _) 8)
    rcases min_cases (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) with ⟨h, -⟩ | ⟨h, -⟩ <;>
      rw [h] <;> assumption
  have hlt : term_ajacic w b < min_pair_ratio w b ^ 8 := lt_of_le_of_ne hle hn
  have hp : 0 < norm_sup w b := zero_lt_iff.mpr quadratic_form_real_part_nonnegativity
  have tensor_eval_eq_one : min_pair_ratio w b ≤ term_qmmesj w b := by
    unfold min_pair_ratio term_qmmesj; exact (div_le_div_iff_of_pos_right hp).mpr (min_le_left _ _)
  have h_phi_bound : min_pair_ratio w b ≤ term_qmmesj w (swap_last_two b) := by
    unfold min_pair_ratio term_qmmesj; rw [max_valuation_invariant_under_reorder]
    exact (div_le_div_iff_of_pos_right hp).mpr (min_le_right _ _)
  have h_counting_bound : term_ajacic w (swap_last_two b) = term_ajacic w b := by
    unfold term_ajacic; rw [max_valuation_invariant_under_reorder]
    rw [show diff_eighth_powers (swap_last_two b) = diff_eighth_powers b from h_index_one_expand.symm]
  cases s
  · show term_ajacic w b < term_qmmesj w b ^ 8
    exact lt_of_lt_of_le hlt (pow_le_pow_left₀ zero_le tensor_eval_eq_one 8)
  · show term_ajacic w (swap_last_two b) < term_qmmesj w (swap_last_two b) ^ 8
    rw [h_counting_bound]; exact lt_of_lt_of_le hlt (pow_le_pow_left₀ zero_le h_phi_bound 8)

theorem derivation_product_logarithmic_bound {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : approximation_sequence 2 w δ) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g * h) / (g * h) - δ g / g - δ h / h) ≤ w 2 := by
  have e : δ (g * h) / (g * h) - δ g / g - δ h / h =
      (δ (g * h) - g * δ h - h * δ g) / (g * h) := by
    field_simp; ring
  have hm : w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := by
    exact_mod_cast hA.mul g h
  have h0 : w (g * h) ≠ 0 := (Valuation.ne_zero_iff w).mpr (mul_ne_zero hg hh)
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.mpr h0), map_mul]
  exact hm

theorem derivation_one_bound {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : approximation_sequence 2 w δ) : w (δ 1) ≤ w 2 := by
  have hm : w (δ (1 * 1) - 1 * δ 1 - 1 * δ 1) ≤ w 2 * (w 1 * w 1) := by
    exact_mod_cast hA.mul 1 1
  have e : δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -δ 1 := by simp
  rw [e, Valuation.map_neg, map_one, mul_one, mul_one] at hm
  exact hm

theorem derivation_power_logarithmic_bound {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : approximation_sequence 2 w δ) {h : F} (hh : h ≠ 0) (n : ℕ) :
    w (δ (h ^ n) / h ^ n - n * (δ h / h)) ≤ w 2 := by
  induction n with
  | zero => simpa using derivation_one_bound hA
  | succ n ih =>
    have e : δ (h ^ (n + 1)) / h ^ (n + 1) - ((n + 1 : ℕ) : F) * (δ h / h) =
        (δ (h ^ n * h) / (h ^ n * h) - δ (h ^ n) / h ^ n - δ h / h) +
          (δ (h ^ n) / h ^ n - n * (δ h / h)) := by
      rw [pow_succ]; push_cast; ring
    rw [e]
    exact le_trans (Valuation.map_add _ _ _)
      (max_le (derivation_product_logarithmic_bound hA (pow_ne_zero _ hh) hh) ih)

theorem reversed_tuple_difference_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) {c : Fin 4 → F} (hs : sub_equiv_inductive D c) (two : (2 : F) ≠ 0) :
    def_valuation_family_main_theorem_3 D δ c - def_valuation_family_main_theorem_3 D δ (swap_last_two c) =
      def_valuation_family_main_theorem_2 D c * (δ (diff_eighth_powers c / c 3 ^ 8) / (diff_eighth_powers c / c 3 ^ 8) + 8 * (δ (c 3 / c 1) / (c 3 / c 1)) -
        δ (diff_eighth_powers c / c 1 ^ 8) / (diff_eighth_powers c / c 1 ^ 8)) -
      (4 * definition_value_group_decomposition_and_root_selection_2 D c + 8 * def_valuation_family_main_theorem_2 D c) *
        (δ (c 1 / c 3) / (c 1 / c 3) + δ (c 3 / c 1) / (c 3 / c 1)) := by
  have h0 := hs.ne 0
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have hbe : c 0 ^ 8 - c 1 ^ 8 ≠ 0 := sub_ne_zero.mpr hs.off.1
  have hba : diff_eighth_powers (swap_last_two c) = diff_eighth_powers c := by
    show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8
    linear_combination (-1 : F) * hs.eq
  have hla : lam D (swap_last_two c) = -lam D c := by
    show (c 1 * D (c 3) - c 3 * D (c 1)) / (c 3 * c 1) =
      -((c 3 * D (c 1) - c 1 * D (c 3)) / (c 1 * c 3))
    field_simp; ring
  have imaginary_part_inequality : swap_last_two c 1 = c 3 := rfl
  have analytic_equiv_property_implication : swap_last_two c 3 = c 1 := rfl
  unfold def_valuation_family_main_theorem_3
  rw [hba, hla, imaginary_part_inequality, analytic_equiv_property_implication]
  unfold symbol
  generalize δ (diff_eighth_powers c / c 3 ^ 8) = x1
  generalize δ (diff_eighth_powers c / c 1 ^ 8) = C0prime_lower_bound
  generalize δ (c 1 / c 3) = parameter_y_at_least_one
  generalize δ (c 3 / c 1) = y2
  simp only [def_valuation_family_main_theorem_2, definition_value_group_decomposition_and_root_selection_2, lam, pairwise_wronskian, diff_eighth_powers, Derivation.leibniz_div, Derivation.leibniz_pow, map_sub,
    smul_eq_mul, nsmul_eq_mul]
  push_cast
  field_simp
  ring

theorem valuation_linear_combination_bound_value_group_decomposition_and_root_selection {F : Type} [Field F] (w : Valuation F Γ) (X : Γ) (s t e1 e2 : F)
    (exists_lift_with_decomposition : w 2 < 1) (he1 : w e1 ≤ w 2) (e2_intertwining : w e2 ≤ w 2) (hE : w (2 * s) < X)
    (hT : w t < X) : w (s * e1 - (4 * t + 8 * s) * e2) < X := by
  have h_pullback_base : w 2 ≤ 1 := exists_lift_with_decomposition.le
  have h_lift_decomposition : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact le_trans (mul_le_mul' le_rfl h_pullback_base) (by rw [mul_one]; exact h_pullback_base)
  refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
  · rw [map_mul]
    calc w s * w e1 ≤ w s * w 2 := mul_le_mul' le_rfl he1
      _ = w (2 * s) := by rw [map_mul, mul_comm]
      _ < X := hE
  · rw [show 4 * t + 8 * s = 4 * (t + 2 * s) by ring, map_mul, map_mul]
    calc w 4 * w (t + 2 * s) * w e2 ≤ 1 * w (t + 2 * s) * 1 :=
          mul_le_mul' (mul_le_mul' h_lift_decomposition le_rfl) (le_trans e2_intertwining h_pullback_base)
      _ = w (t + 2 * s) := by rw [one_mul, mul_one]
      _ < X := lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hT hE)

theorem tuple_difference_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (exists_lift_with_decomposition : w 2 < 1) (hA : approximation_sequence 2 w δ) (two : (2 : F) ≠ 0) (hs : sub_equiv_inductive D c)
    (hE : w (2 * def_valuation_family_main_theorem_2 D c) < X) (hT : w (definition_value_group_decomposition_and_root_selection_2 D c) < X) :
    w (def_valuation_family_main_theorem_3 D δ c - def_valuation_family_main_theorem_3 D δ (swap_last_two c)) < X := by
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have hbe : diff_eighth_powers c ≠ 0 := sub_ne_zero.mpr hs.off.1
  have hg1 : diff_eighth_powers c / c 3 ^ 8 ≠ 0 := div_ne_zero hbe (pow_ne_zero _ h3)
  have h_infimum : c 3 / c 1 ≠ 0 := div_ne_zero h3 h1
  have norm_le_one_2 : c 1 / c 3 ≠ 0 := div_ne_zero h1 h3
  have key : diff_eighth_powers c / c 1 ^ 8 = diff_eighth_powers c / c 3 ^ 8 * (c 3 / c 1) ^ 8 := by field_simp
  have he1 : w (δ (diff_eighth_powers c / c 3 ^ 8) / (diff_eighth_powers c / c 3 ^ 8) + 8 * (δ (c 3 / c 1) / (c 3 / c 1)) -
      δ (diff_eighth_powers c / c 1 ^ 8) / (diff_eighth_powers c / c 1 ^ 8)) ≤ w 2 := by
    rw [key]
    have hm := derivation_product_logarithmic_bound hA hg1 (pow_ne_zero 8 h_infimum)
    have hp := derivation_power_logarithmic_bound hA h_infimum 8
    push_cast at hp
    have e : δ (diff_eighth_powers c / c 3 ^ 8) / (diff_eighth_powers c / c 3 ^ 8) + 8 * (δ (c 3 / c 1) / (c 3 / c 1)) -
        δ (diff_eighth_powers c / c 3 ^ 8 * (c 3 / c 1) ^ 8) / (diff_eighth_powers c / c 3 ^ 8 * (c 3 / c 1) ^ 8) =
        -((δ (diff_eighth_powers c / c 3 ^ 8 * (c 3 / c 1) ^ 8) / (diff_eighth_powers c / c 3 ^ 8 * (c 3 / c 1) ^ 8) -
          δ (diff_eighth_powers c / c 3 ^ 8) / (diff_eighth_powers c / c 3 ^ 8) - δ ((c 3 / c 1) ^ 8) / (c 3 / c 1) ^ 8) +
          (δ ((c 3 / c 1) ^ 8) / (c 3 / c 1) ^ 8 - 8 * (δ (c 3 / c 1) / (c 3 / c 1)))) := by
      ring
    rw [e, Valuation.map_neg]
    exact le_trans (Valuation.map_add _ _ _) (max_le hm hp)
  have e2_intertwining : w (δ (c 1 / c 3) / (c 1 / c 3) + δ (c 3 / c 1) / (c 3 / c 1)) ≤ w 2 := by
    have hm := derivation_product_logarithmic_bound hA norm_le_one_2 h_infimum
    have hd_one_one : c 1 / c 3 * (c 3 / c 1) = 1 := by field_simp
    rw [hd_one_one, div_one] at hm
    have e : δ (c 1 / c 3) / (c 1 / c 3) + δ (c 3 / c 1) / (c 3 / c 1) =
        δ 1 - (δ 1 - δ (c 1 / c 3) / (c 1 / c 3) - δ (c 3 / c 1) / (c 3 / c 1)) := by ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _) (max_le (derivation_one_bound hA) hm)
  rw [reversed_tuple_difference_identity D δ hs two]
  exact valuation_linear_combination_bound_value_group_decomposition_and_root_selection w X _ _ _ _ exists_lift_with_decomposition he1 e2_intertwining hE hT

theorem derivation_coefficient_valuation_bounds {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (exists_lift_with_decomposition : w 2 < 1) (two : (2 : F) ≠ 0) (hs : sub_equiv_inductive D c) (hR : def_valuation_family_main_theorem_9 D w δ c)
    (h2 : def_valuation_family_main_theorem_10 D w δ c = X ^ 2) (hX : X ≠ 0) (hA : (cross_pair_norm D w c * pair_sup D w c) ^ 2 < X ^ 2)
    (hnb : term_ajacic w c < term_qmmesj w c ^ 8) : w (2 * def_valuation_family_main_theorem_2 D c) < X ∧ w (definition_value_group_decomposition_and_root_selection_2 D c) < X := by
  have hc : ∀ k, w (c k) ≠ 0 := fun k => (Valuation.ne_zero_iff w).mpr (hs.ne k)
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have hbe : diff_eighth_powers c ≠ 0 := sub_ne_zero.mpr hs.off.1
  have hn := max_of_four_equals_pairwise_max w c
  have quadratic_form_real_part_nonnegativity : norm_sup w c ≠ 0 := by
    intro h; apply hc 0; apply le_antisymm _ zero_le
    rw [← h, hn]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hnpos : 0 < norm_sup w c := zero_lt_iff.mpr quadratic_form_real_part_nonnegativity
  have h_b_e_scaling : w (diff_eighth_powers c) < max (w (c 0)) (w (c 1)) ^ 8 := by
    unfold term_ajacic term_qmmesj at hnb
    rwa [div_pow, div_lt_div_iff_of_pos_right (zero_lt_iff.mpr (pow_ne_zero _ quadratic_form_real_part_nonnegativity))] at hnb
  have height_zero_one_bound : w (c 0) = w (c 1) := valuation_eighth_power_difference_bound w h_b_e_scaling
  have m_01_eq_ba : max (w (c 0)) (w (c 1)) = w (c 1) := by rw [height_zero_one_bound, max_self]
  have h23 : max (w (c 2)) (w (c 3)) = norm_sup w c := by
    unfold def_valuation_family_main_theorem_9 at hR
    split_ifs at hR with hem
    · have hlt : max (w (c 0)) (w (c 1)) < norm_sup w c := by
        unfold term_qmmesj at hem; rwa [div_lt_iff₀ hnpos, one_mul] at hem
      rw [hn] at hlt ⊢
      rcases max_cases (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) with ⟨h, -⟩ | ⟨h, -⟩
      · rw [h] at hlt; exact absurd hlt (lt_irrefl _)
      · exact h.symm
    · have he := hR.1
      unfold term_qmmesj at he
      rw [max_valuation_invariant_under_reorder, div_eq_iff quadratic_form_real_part_nonnegativity, one_mul] at he
      exact he
  have h_index_one_expand : diff_eighth_powers c = c 2 ^ 8 - c 3 ^ 8 := by unfold diff_eighth_powers; linear_combination hs.eq
  have sub_le_2 : w (c 2 ^ 8 - c 3 ^ 8) < max (w (c 2)) (w (c 3)) ^ 8 := by
    rw [← h_index_one_expand, h23]
    exact h_b_e_scaling.trans_le (pow_le_pow_left₀ zero_le (hn ▸ le_max_left _ _) 8)
  have hc3 : w (c 3) = norm_sup w c := by rw [← h23, valuation_eighth_power_difference_bound w sub_le_2, max_self]
  have hem : term_qmmesj w c = w (c 1 / c 3) := by unfold term_qmmesj; rw [m_01_eq_ba, map_div₀, hc3]
  have counting_eq_div : term_ajacic w c = w (diff_eighth_powers c / c 3 ^ 8) := by unfold term_ajacic; rw [map_div₀, map_pow, hc3]
  have e_def_le_one : term_qmmesj w c ≤ 1 := by
    unfold term_qmmesj; rw [div_le_iff₀ hnpos, one_mul, hn]; exact le_max_left _ _
  have hn2 : 0 < norm_sup w c ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ quadratic_form_real_part_nonnegativity)
  have hep : w (pairwise_wronskian D c 3 1 / c 3 ^ 2) ≤ pair_sup D w c := by
    unfold pair_sup; rw [map_div₀, map_pow, hc3]
    exact (div_le_div_iff_of_pos_right hn2).mpr
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D c q.1 q.2)) (Finset.mem_univ (3, 1)))
  have h_dot_product_nonneg_2 : w (pairwise_wronskian D c 1 0 / c 3 ^ 2) ≤ cross_pair_norm D w c := by
    unfold cross_pair_norm; rw [map_div₀, map_pow, hc3]
    have : w (pairwise_wronskian D c 1 0) = w (pairwise_wronskian D c 0 1) := by
      rw [show pairwise_wronskian D c 1 0 = -pairwise_wronskian D c 0 1 by unfold pairwise_wronskian; ring, Valuation.map_neg]
    rw [this]; exact (div_le_div_iff_of_pos_right hn2).mpr (le_max_left _ _)
  have obtain_first_component : cross_pair_norm D w c * pair_sup D w c < X := lt_of_pow_lt_pow_left' 2 hA
  constructor
  swap
  · have fiber_product_construction : definition_value_group_decomposition_and_root_selection_2 D c = (pairwise_wronskian D c 3 1 / c 3 ^ 2) * (pairwise_wronskian D c 1 0 / c 3 ^ 2) * (c 1 / c 3) *
        (c 0 / c 1) ^ 7 := by
      unfold definition_value_group_decomposition_and_root_selection_2 lam; field_simp
    have h_sigma_prop : w (c 0 / c 1) = 1 := by rw [map_div₀, height_zero_one_bound, div_self (hc 1)]
    rw [fiber_product_construction, map_mul, map_mul, map_mul, map_pow, h_sigma_prop, one_pow, mul_one, ← hem]
    calc _ ≤ pair_sup D w c * cross_pair_norm D w c * 1 := mul_le_mul' (mul_le_mul' hep h_dot_product_nonneg_2) e_def_le_one
      _ = cross_pair_norm D w c * pair_sup D w c := by rw [mul_one, mul_comm]
      _ < X := obtain_first_component
  · obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D c q.1 q.2))
    have h_subset_span : w (pairwise_wronskian D c 3 1) ≤ w (pairwise_wronskian D c q.1 q.2) := by
      rw [← hq]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D c q.1 q.2))
        (Finset.mem_univ (3, 1))
    have w_lc_ne_zero : w (pairwise_wronskian D c 3 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hs.coprime_quadruple_derivative_nonzero 3 1 (by decide))
    have hq_inv : 0 < w (pairwise_wronskian D c q.1 q.2) := lt_of_lt_of_le (zero_lt_iff.mpr w_lc_ne_zero) h_subset_span
    have p_eq_maximal_ideal : pairwise_wronskian D c q.1 q.2 ≠ 0 := (Valuation.ne_zero_iff w).mp hq_inv.ne'
    have poly_range_eq_3 : pair_sup D w c = w (pairwise_wronskian D c q.1 q.2 / c 3 ^ 2) := by
      unfold pair_sup; rw [hq, map_div₀, map_pow, hc3]
    have hU : w (c 1 / c 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr (div_ne_zero h1 h3)
    have h_lift_decomposition : w 4 < 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
      exact lt_of_le_of_lt (mul_le_mul' le_rfl exists_lift_with_decomposition.le) (by rw [mul_one]; exact exists_lift_with_decomposition)
    have hMf : ∃ Mf : F, Mf ≠ 0 ∧ max (term_ajacic w c) (w 4 * term_qmmesj w c ^ 8) = w Mf := by
      rcases le_total (term_ajacic w c) (w 4 * term_qmmesj w c ^ 8) with h | h
      · refine ⟨4 * (c 1 / c 3) ^ 8, ?_, ?_⟩
        · have h4 : (4 : F) ≠ 0 := by
            rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero two two
          exact mul_ne_zero h4 (pow_ne_zero _ (div_ne_zero h1 h3))
        · rw [max_eq_right h, hem, map_mul, map_pow]
      · exact ⟨diff_eighth_powers c / c 3 ^ 8, div_ne_zero hbe (pow_ne_zero _ h3), by rw [max_eq_left h, counting_eq_div]⟩
    obtain ⟨Mf, h_inverse_bound, h_eval_property⟩ := hMf
    have m_plus_one_le_exp : w Mf < w (c 1 / c 3) ^ 8 := by
      rw [← h_eval_property, ← hem]
      refine max_lt hnb (mul_lt_of_lt_one_left ?_ h_lift_decomposition)
      rw [hem]; exact zero_lt_iff.mpr (pow_ne_zero _ hU)
    have hpos : term_hjnnub D w c = w ((pairwise_wronskian D c q.1 q.2 / c 3 ^ 2) ^ 4 * (diff_eighth_powers c / c 3 ^ 8) ^ 2 /
        ((c 1 / c 3) ^ 4 * Mf)) := by
      unfold term_hjnnub; rw [h_eval_property, poly_range_eq_3, counting_eq_div, hem]; simp only [map_div₀, map_mul, map_pow]
    have local_height_eq_q : term_hjnnub D w c ≤ X ^ 2 := by
      rw [← h2]; unfold def_valuation_family_main_theorem_10; exact le_trans (le_max_right _ _) (le_max_left _ _)
    have h_eventually_bound : w (pairwise_wronskian D c 3 1 / pairwise_wronskian D c q.1 q.2) ≤ 1 := by
      rw [map_div₀, div_le_iff₀ hq_inv, one_mul]; exact h_subset_span
    have h_lift_comp : (2 * def_valuation_family_main_theorem_2 D c) ^ 2 * (c 1 / c 3) ^ 8 =
        (pairwise_wronskian D c q.1 q.2 / c 3 ^ 2) ^ 4 * (diff_eighth_powers c / c 3 ^ 8) ^ 2 / ((c 1 / c 3) ^ 4 * Mf) * Mf *
          (pairwise_wronskian D c 3 1 / pairwise_wronskian D c q.1 q.2) ^ 4 := by
      unfold def_valuation_family_main_theorem_2 lam; field_simp
    have e : w (2 * def_valuation_family_main_theorem_2 D c) ^ 2 * w (c 1 / c 3) ^ 8 =
        term_hjnnub D w c * w Mf * w (pairwise_wronskian D c 3 1 / pairwise_wronskian D c q.1 q.2) ^ 4 := by
      rw [hpos]; simp only [← map_pow, ← map_mul]; exact congrArg w h_lift_comp
    have hX2 : 0 < X ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hX)
    have key : w (2 * def_valuation_family_main_theorem_2 D c) ^ 2 * w (c 1 / c 3) ^ 8 < X ^ 2 * w (c 1 / c 3) ^ 8 := by
      rw [e]
      calc term_hjnnub D w c * w Mf * w (pairwise_wronskian D c 3 1 / pairwise_wronskian D c q.1 q.2) ^ 4 ≤ X ^ 2 * w Mf * 1 :=
            mul_le_mul' (mul_le_mul' local_height_eq_q le_rfl) (pow_le_one₀ zero_le h_eventually_bound)
        _ = X ^ 2 * w Mf := mul_one _
        _ < X ^ 2 * w (c 1 / c 3) ^ 8 := mul_lt_mul_of_pos_left m_plus_one_le_exp hX2
    exact lt_of_pow_lt_pow_left' 2 (lt_of_mul_lt_mul_right' key)

theorem root_of_unity_valuation_pair_bound (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice) (h_cond_2 : choice_nonvanishing) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (morphism_evaluation_at_points : exists_transformed_bound D S.base_valuation S.δ0 (flat_case_split (algebraMap K F z) i a) X)
    (hF : ¬ normalization_structure D S.base_valuation S.δ0 (flat_case_split (algebraMap K F z) i a) X) (s : Bool)
    (hR : def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) (i, s)))
    (h2 : def_valuation_family_main_theorem_10 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : conditional_bound_or_sup D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) (i, s)) ≤ S.base_valuation 2 * X) :
    term_ajacic S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) < term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) ^ 8 ∧ S.base_valuation (def_valuation_family_main_theorem_3 D S.δ0 (permuted_b a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2 := by
  have exists_lift_with_decomposition : S.base_valuation 2 < 1 := by exact_mod_cast S.small
  have h_factorization : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have two : (2 : F) ≠ 0 := by
    have : algebraMap K F 2 ≠ 0 := (map_ne_zero _).mpr two_ne_zero
    rwa [map_ofNat] at this
  have h_divisibility_2 := h_module_ext K F D S.base_valuation S.δ0 a (algebraMap K F z) exists_lift_with_decomposition S.alpha_idempotent_on_projection h_factorization hs (i, s)
  have h_exists_bound : sub_equiv_inductive D (flat_case_split (algebraMap K F z) i a) :=
    (h_module_ext K F D S.base_valuation S.δ0 a (algebraMap K F z) exists_lift_with_decomposition S.alpha_idempotent_on_projection h_factorization hs (i, false)).1
  have hSc := h_divisibility_2.1
  obtain ⟨log_lead_exists, heF⟩ := nondegeneracy_conditions_value_group_decomposition_and_root_selection morphism_evaluation_at_points hF
  have hX : X ≠ 0 := ht.1.1
  have hnb : term_ajacic S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) <
      term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) ^ 8 := valuation_strict_inequality_under_swap h_exists_bound log_lead_exists s
  refine ⟨hnb, ?_⟩
  have hle : S.base_valuation (def_valuation_family_main_theorem_3 D S.δ0 (permuted_b a (algebraMap K F z) (i, s))) ^ 2 ≤ X ^ 2 := by
    rw [← h2]; unfold def_valuation_family_main_theorem_10; rw [if_pos hnb]; exact le_max_right _ _
  have hle' : S.base_valuation (def_valuation_family_main_theorem_3 D S.δ0 (permuted_b a (algebraMap K F z) (i, s))) ≤ X :=
    (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp hle
  have kernel_nonzero_3 : S.base_valuation (def_valuation_family_main_theorem_3 D S.δ0 (permuted_b a (algebraMap K F z) (i, s))) ≠ X := by
    cases s
    · exact heF
    · have hA := valuation_eighth_power_bounds polynomial_evaluation_main_result h_module_ext h_cond_2 D S a z X hz hs ht i morphism_evaluation_at_points hF true hR h2 hN
      obtain ⟨hE, hT⟩ := derivation_coefficient_valuation_bounds D S.base_valuation S.δ0 _ X exists_lift_with_decomposition two hSc hR h2 hX hA hnb
      have hd := tuple_difference_valuation_bound D S.base_valuation S.δ0 _ X exists_lift_with_decomposition S.alpha_idempotent_on_projection two hSc hE hT
      have norm_sup_smooth_eq : swap_last_two (permuted_b a (algebraMap K F z) (i, true)) = flat_case_split (algebraMap K F z) i a := by
        funext k; fin_cases k <;> rfl
      rw [norm_sup_smooth_eq] at hd
      intro heq
      apply heF
      have e : def_valuation_family_main_theorem_3 D S.δ0 (flat_case_split (algebraMap K F z) i a) =
          def_valuation_family_main_theorem_3 D S.δ0 (permuted_b a (algebraMap K F z) (i, true)) -
            (def_valuation_family_main_theorem_3 D S.δ0 (permuted_b a (algebraMap K F z) (i, true)) -
              def_valuation_family_main_theorem_3 D S.δ0 (flat_case_split (algebraMap K F z) i a)) := by ring
      rw [e, Valuation.map_sub_eq_of_lt_left _ (by rw [heq]; exact hd)]
      exact heq
  exact pow_lt_pow_left₀ (lt_of_le_of_ne hle' kernel_nonzero_3) zero_le two_ne_zero

theorem valuation_eighth_power_upper_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (X : Γ) (hX : X ≠ 0)
    (hpos : term_hjnnub D w c = X ^ 2) (hem : term_qmmesj w c ≠ 0)
    (hd : X ^ 2 ≤ (w 2 * (term_qmmesj w c * pair_sup D w c) ^ 2) ^ 2) :
    term_ajacic w c ≤ w 4 * term_qmmesj w c ^ 8 := by
  by_contra hlt
  rw [not_le] at hlt
  have hnb : 0 < term_ajacic w c := lt_of_le_of_lt zero_le hlt
  have h4 : w 4 = w 2 ^ 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul, sq]
  have hX2 : X ^ 2 ≠ 0 := pow_ne_zero 2 hX
  have hep : pair_sup D w c ≠ 0 := by
    intro h0
    apply hX2
    rw [← hpos]
    simp [term_hjnnub, h0]
  have hmax : max (term_ajacic w c) (w 4 * term_qmmesj w c ^ 8) = term_ajacic w c := max_eq_left hlt.le
  have hden : 0 < term_qmmesj w c ^ 4 * term_ajacic w c := mul_pos (pow_pos (zero_lt_iff.mpr hem) 4) hnb
  have heq : pair_sup D w c ^ 4 * term_ajacic w c ^ 2 = X ^ 2 * (term_qmmesj w c ^ 4 * term_ajacic w c) := by
    have h := hpos
    unfold term_hjnnub at h
    rw [hmax, div_eq_iff hden.ne'] at h
    exact h
  have hle : pair_sup D w c ^ 4 * term_ajacic w c ^ 2 ≤
      (w 2 * (term_qmmesj w c * pair_sup D w c) ^ 2) ^ 2 * (term_qmmesj w c ^ 4 * term_ajacic w c) := by
    rw [heq]
    gcongr
  have hq : 0 < pair_sup D w c ^ 4 * term_ajacic w c := mul_pos (pow_pos (zero_lt_iff.mpr hep) 4) hnb
  have e1 : pair_sup D w c ^ 4 * term_ajacic w c ^ 2 = (pair_sup D w c ^ 4 * term_ajacic w c) * term_ajacic w c := by
    rw [sq, mul_assoc]
  have e2 : (w 2 * (term_qmmesj w c * pair_sup D w c) ^ 2) ^ 2 * (term_qmmesj w c ^ 4 * term_ajacic w c) =
      (pair_sup D w c ^ 4 * term_ajacic w c) * (w 4 * term_qmmesj w c ^ 8) := by
    rw [h4, show term_qmmesj w c ^ 8 = term_qmmesj w c ^ 4 * term_qmmesj w c ^ 4 by rw [← pow_add]]
    simp only [mul_pow, ← pow_mul, Nat.reduceMul]
    simp only [mul_comm, mul_assoc, mul_left_comm]
  rw [e1, e2, mul_le_mul_iff_right₀ hq] at hle
  exact absurd hle (not_le.mpr hlt)

namespace upper_bound_3

theorem derivation_wronskian_expansion {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : Fin 4 → F)
    (h1 : g 1 ≠ 0) (h2 : g 2 ≠ 0) (h3 : g 3 ≠ 0) :
    three_by_three_determinant_minor D g (δ ∘ g) 0 - g 1 * g 2 * g 3 * symbol D δ (g 2 / g 3) (g 1 / g 3) =
      pairwise_wronskian D g 3 1 * (δ (g 2 / g 3 * g 3) - g 2 / g 3 * δ (g 3) - g 3 * δ (g 2 / g 3)) -
      (δ (g 1 / g 3 * g 3) - g 1 / g 3 * δ (g 3) - g 3 * δ (g 1 / g 3)) * pairwise_wronskian D g 3 2 := by
  rw [div_mul_cancel₀ _ h3, div_mul_cancel₀ _ h3]
  simp only [three_by_three_determinant_minor, symbol, pairwise_wronskian, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply,
    Derivation.leibniz_div, smul_eq_mul, Fin.succAbove_zero]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two]
  have ratio_bilinear_derivation_difference : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
  rw [ratio_bilinear_derivation_difference]
  simp only [Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
    Matrix.cons_val_one, Matrix.cons_val_zero]
  field_simp
  ring

theorem derivation_wronskian_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (g : Fin 4 → F) (hap : approximation_sequence 2 w δ)
    (h1 : g 1 ≠ 0) (h2 : g 2 ≠ 0) (h3 : g 3 ≠ 0) :
    w (three_by_three_determinant_minor D g (δ ∘ g) 0 - g 1 * g 2 * g 3 * symbol D δ (g 2 / g 3) (g 1 / g 3)) ≤
      w 2 * max (w (pairwise_wronskian D g 3 1) * w (g 2)) (w (g 1) * w (pairwise_wronskian D g 3 2)) := by
  have hB := hap.mul (g 2 / g 3) (g 3)
  have hb := hap.mul (g 1 / g 3) (g 3)
  rw [show w (g 2 / g 3) * w (g 3) = w (g 2) by rw [← map_mul, div_mul_cancel₀ _ h3]] at hB
  rw [show w (g 1 / g 3) * w (g 3) = w (g 1) by rw [← map_mul, div_mul_cancel₀ _ h3]] at hb
  simp only [Nat.cast_ofNat] at hB hb
  rw [derivation_wronskian_expansion D δ g h1 h2 h3]
  refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
  · rw [map_mul]
    calc _ ≤ w (pairwise_wronskian D g 3 1) * (w 2 * w (g 2)) := by gcongr
      _ = w 2 * (w (pairwise_wronskian D g 3 1) * w (g 2)) := mul_left_comm _ _ _
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · rw [map_mul]
    calc _ ≤ (w 2 * w (g 1)) * w (pairwise_wronskian D g 3 2) := by gcongr
      _ = w 2 * (w (g 1) * w (pairwise_wronskian D g 3 2)) := mul_assoc _ _ _
      _ ≤ _ := by gcongr; exact le_max_right _ _

theorem derivative_of_one_valuation_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : approximation_sequence 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := hap.mul 1 1
  simp only [Nat.cast_ofNat, one_mul, mul_one, map_one] at h
  have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
  rwa [e, Valuation.map_neg] at h

theorem derivative_product_rule_valuation_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : approximation_sequence 2 w δ) (u v : F) (hu : u ≠ 0) (boolean_component_weight : v ≠ 0) :
    w (δ (u * v) / (u * v) - δ u / u - δ v / v) ≤ w 2 := by
  have e : δ (u * v) / (u * v) - δ u / u - δ v / v =
      (δ (u * v) - u * δ v - v * δ u) / (u * v) := by
    field_simp
    ring
  have h := hap.mul u v
  simp only [Nat.cast_ofNat] at h
  have hw : w (u * v) ≠ 0 := (Valuation.ne_zero_iff w).mpr (mul_ne_zero hu boolean_component_weight)
  rw [← Valuation.map_mul] at h
  rw [e, map_div₀]
  calc w (δ (u * v) - u * δ v - v * δ u) / w (u * v)
      ≤ w 2 * w (u * v) / w (u * v) := by gcongr; exact zero_le
    _ = w 2 := mul_div_cancel_right₀ _ hw

theorem derivative_power_rule_valuation_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : approximation_sequence 2 w δ) (y : F) (hy : y ≠ 0) :
    ∀ n : ℕ, w (δ (y ^ n) / y ^ n - (n : F) * (δ y / y)) ≤ w 2
  | 0 => by simpa using derivative_of_one_valuation_bound w δ hap
  | n + 1 => by
    have e : δ (y ^ (n + 1)) / y ^ (n + 1) - ((n + 1 : ℕ) : F) * (δ y / y) =
        (δ (y ^ n * y) / (y ^ n * y) - δ (y ^ n) / y ^ n - δ y / y) +
          (δ (y ^ n) / y ^ n - (n : F) * (δ y / y)) := by
      rw [pow_succ]
      push_cast
      ring
    rw [e]
    exact (Valuation.map_add w _ _).trans (max_le
      (derivative_product_rule_valuation_bound w δ hap _ _ (pow_ne_zero _ hy) hy)
      (derivative_power_rule_valuation_bound w δ hap y hy n))

theorem derivative_quotient_valuation_bounds {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : approximation_sequence 2 w δ) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ (x / y ^ 8) / (x / y ^ 8) - δ x / x + 8 * (δ y / y)) ≤ w 2 ∧
      w (δ y⁻¹ / y⁻¹ + δ y / y) ≤ w 2 := by
  constructor
  · have h_pow_eq_k : y ^ 8 ≠ 0 := pow_ne_zero _ hy
    have hq : x / y ^ 8 ≠ 0 := div_ne_zero hx h_pow_eq_k
    have h1 := derivative_product_rule_valuation_bound w δ hap (x / y ^ 8) (y ^ 8) hq h_pow_eq_k
    rw [div_mul_cancel₀ x h_pow_eq_k] at h1
    have h2 := derivative_power_rule_valuation_bound w δ hap y hy 8
    have e : δ (x / y ^ 8) / (x / y ^ 8) - δ x / x + 8 * (δ y / y) =
        -(δ x / x - δ (x / y ^ 8) / (x / y ^ 8) - δ (y ^ 8) / y ^ 8) -
          (δ (y ^ 8) / y ^ 8 - ((8 : ℕ) : F) * (δ y / y)) := by
      push_cast
      ring
    rw [e]
    refine (Valuation.map_sub w _ _).trans (max_le ?_ h2)
    rwa [Valuation.map_neg]
  · have h := derivative_product_rule_valuation_bound w δ hap y⁻¹ y (inv_ne_zero hy) hy
    rw [inv_mul_cancel₀ hy, div_one] at h
    have e : δ y⁻¹ / y⁻¹ + δ y / y = δ 1 - (δ 1 - δ y⁻¹ / y⁻¹ - δ y / y) := by ring
    rw [e]
    exact (Valuation.map_sub w _ _).trans (max_le (derivative_of_one_valuation_bound w δ hap) h)

theorem approximation_a_squared_bound {F : Type} [Field F] (w : Valuation F Γ) (Y a R E P : F)
    (h2 : w 2 < 1) (hY : w (Y - 1) < 1) (h_valid_pair : w 2 < w (Y ^ 4 - 1))
    (hR : w (R - (Y ^ 4 - 1)) ≤ max (w (2 * (Y ^ 2 - 1))) (max (w 4) (w (Y ^ 8 - 1))))
    (hE : w E < w P * w (Y ^ 4 - 1)) (h_conjugation : E = P * (Y ^ 8 * a + R)) :
    w (a ^ 2 - (Y ^ 8 - 1)) < w (Y ^ 8 - 1) := by
  set d := w (Y ^ 4 - 1) with hd
  have h_r_bound_le_qy : w Y = 1 := by
    have e : Y = 1 + (Y - 1) := by ring
    rw [e, Valuation.map_one_add_of_lt _ hY]
  have y_le_p : ∀ n : ℕ, w (Y ^ n) = 1 := fun n => by rw [map_pow, h_r_bound_le_qy, one_pow]
  have moller_character_formula : 0 < d := lt_of_le_of_lt zero_le' h_valid_pair
  have moller_column_decomposition : d < 1 := by
    have e : Y ^ 4 - 1 = (Y - 1) * (Y ^ 3 + Y ^ 2 + Y + 1) := by ring
    have hq : w (Y ^ 3 + Y ^ 2 + Y + 1) ≤ 1 :=
      Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ (y_le_p 3).le
        (y_le_p 2).le) h_r_bound_le_qy.le) (map_one w).le
    rw [hd, e, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hq) hY
  have z_sub_x_ne_zero : w (Y ^ 8 - 1) = d ^ 2 := by
    have e : Y ^ 8 - 1 = (Y ^ 4 - 1) * ((Y ^ 4 - 1) + 2) := by ring
    rw [e, map_mul, Valuation.map_add_eq_of_lt_left _ h_valid_pair, sq]
  have iterated_deriv_eq : d ^ 2 < d := by rw [sq]; exact mul_lt_of_lt_one_left moller_character_formula moller_column_decomposition
  have modular_difference_expression_derivative : 0 < d ^ 2 := pow_pos moller_character_formula 2
  have h_has_fderiv_2 : w (R - (Y ^ 4 - 1)) < d := by
    refine lt_of_le_of_lt hR (max_lt ?_ (max_lt ?_ (by rw [z_sub_x_ne_zero]; exact iterated_deriv_eq)))
    · have hq : w (Y ^ 2 - 1) ≤ 1 := Valuation.map_sub_le _ (y_le_p 2).le (map_one w).le
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hq) h_valid_pair
    · have e : (4 : F) = 2 * 2 := by norm_num
      rw [e, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' h2.le) h_valid_pair
  have hP : 0 < w P := by
    rcases eq_or_lt_of_le (zero_le' : (0 : Γ) ≤ w P) with h | h
    · rw [← h, zero_mul] at hE
      exact absurd hE (not_lt.mpr zero_le')
    · exact h
  have hS : w (Y ^ 8 * a + R) < d := by
    rw [h_conjugation, map_mul, mul_lt_mul_iff_right₀ hP] at hE
    exact hE
  set u := Y ^ 8 * a + (Y ^ 4 - 1) with h_u_exists_2
  have hu : w u < d := by
    have e : u = (Y ^ 8 * a + R) - (R - (Y ^ 4 - 1)) := by rw [h_u_exists_2]; ring
    rw [e]
    exact Valuation.map_sub_lt _ hS h_has_fderiv_2
  have key : Y ^ 16 * (a ^ 2 - (Y ^ 8 - 1)) =
      (Y ^ 8 - 1) * (1 - Y ^ 16) - 2 * (Y ^ 4 - 1) - 2 * u * (Y ^ 4 - 1) + u ^ 2 := by
    rw [h_u_exists_2]; ring
  have hw : w (a ^ 2 - (Y ^ 8 - 1)) =
      w ((Y ^ 8 - 1) * (1 - Y ^ 16) - 2 * (Y ^ 4 - 1) - 2 * u * (Y ^ 4 - 1) + u ^ 2) := by
    rw [← key, map_mul, y_le_p, one_mul]
  rw [hw, z_sub_x_ne_zero]
  have t1 : w ((Y ^ 8 - 1) * (1 - Y ^ 16)) < d ^ 2 := by
    have e : 1 - Y ^ 16 = -((Y ^ 8 - 1) * (Y ^ 8 + 1)) := by ring
    have hq : w (Y ^ 8 + 1) ≤ 1 := Valuation.map_add_le _ (y_le_p 8).le (map_one w).le
    have pow_k_eq_16 : w (1 - Y ^ 16) < 1 := by
      rw [e, Valuation.map_neg, map_mul, z_sub_x_ne_zero]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hq) (lt_trans iterated_deriv_eq moller_column_decomposition)
    rw [map_mul, z_sub_x_ne_zero]
    exact mul_lt_of_lt_one_right modular_difference_expression_derivative pow_k_eq_16
  have t2 : w (2 * (Y ^ 4 - 1)) < d ^ 2 := by
    rw [map_mul, ← hd, sq]
    exact mul_lt_mul_of_pos_right h_valid_pair moller_character_formula
  have bound_on_bind_one_pow_lie_lattice_entry_bounds : w (2 * u * (Y ^ 4 - 1)) < d ^ 2 := by
    rw [map_mul, map_mul, ← hd, sq]
    refine mul_lt_mul_of_pos_right ?_ moller_character_formula
    exact lt_of_le_of_lt (mul_le_of_le_one_left' h2.le) hu
  have norm_of_four_lt_t : w (u ^ 2) < d ^ 2 := by
    rw [map_pow, sq, sq]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hu.le zero_le')
      (mul_lt_mul_of_pos_right hu moller_character_formula)
  exact Valuation.map_add_lt _ (Valuation.map_sub_lt _ (Valuation.map_sub_lt _ t1 t2) bound_on_bind_one_pow_lie_lattice_entry_bounds) norm_of_four_lt_t

theorem eighth_power_valuation_equality_derivation_wronskian_valuation_bounds_3 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hb : w (x ^ 8 - y ^ 8) < N ^ 8) (hm : max (w x) (w y) = N) : w x = N ∧ w y = N := by
  rcases lt_trichotomy (w x) (w y) with h | h | h
  · have z_sub_x_ne_zero : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ z_sub_x_ne_zero, map_pow, ← hm, max_eq_right h.le] at hb
    exact absurd hb (lt_irrefl _)
  · rw [← h, max_self] at hm
    exact ⟨hm, h ▸ hm⟩
  · have z_sub_x_ne_zero : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ z_sub_x_ne_zero, map_pow, ← hm, max_eq_left h.le] at hb
    exact absurd hb (lt_irrefl _)

theorem four_tuple_valuation_equals_N {F : Type} [Field F] (w : Valuation F Γ) (g : Fin 4 → F) (N : Γ)
    (h : ∀ k, w (g k) = N) : norm_sup w g = N := by
  unfold norm_sup
  simp only [h]
  exact Finset.sup_const Finset.univ_nonempty N

theorem square_minus_one_valuation {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (x : F)
    (hx : w (x - 1) = 1) : w (x ^ 2 - 1) = 1 := by
  have hp : w (x + 1) = 1 := by
    rw [show x + 1 = (x - 1) + 2 by ring,
      Valuation.map_add_eq_of_lt_left _ (by rw [hx]; exact h2), hx]
  rw [show x ^ 2 - 1 = (x - 1) * (x + 1) by ring, map_mul, hx, hp, one_mul]

theorem eighth_power_strict_valuation {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (x : F)
    (hle : w (x - 1) ≤ 1) (z_sub_x_ne_zero : w (x ^ 8 - 1) < 1) : w (x - 1) < 1 := by
  refine lt_of_le_of_ne hle fun h => ?_
  have a := square_minus_one_valuation w h2 x h
  have b := square_minus_one_valuation w h2 (x ^ 2) a
  have c := square_minus_one_valuation w h2 ((x ^ 2) ^ 2) b
  rw [show x ^ 8 = ((x ^ 2) ^ 2) ^ 2 by ring, c] at z_sub_x_ne_zero
  exact lt_irrefl _ z_sub_x_ne_zero

theorem derivation_four_tuple_properties {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (g : Fin 4 → F) (N : Γ) (h2 : w 2 < 1)
    (hg : ∀ k, g k ≠ 0) (hN : ∀ k, w (g k) = N) (hb : w (g 2 ^ 8 - g 3 ^ 8) < N ^ 8)
    (height_zero_one_bound : w (pairwise_wronskian D g 0 1) < Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D g q.1 q.2))
    (h23 : w (pairwise_wronskian D g 2 3) < Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D g q.1 q.2)) :
    (∀ k, w (g k) = norm_sup w g) ∧ w (g 2 / g 3 - 1) < 1 ∧ w (lam D g) = pair_sup D w g := by
  have hnA := four_tuple_valuation_equals_N w g N hN
  have valuation_bound_submodule_2 : N ≠ 0 := by rw [← hN 0]; exact (map_ne_zero w).mpr (hg 0)
  have h_intro_14 : 0 < N := zero_lt_iff.mpr valuation_bound_submodule_2
  refine ⟨fun k => by rw [hnA, hN], ?_, ?_⟩
  · apply eighth_power_strict_valuation w h2
    · rw [show g 2 / g 3 - 1 = (g 2 - g 3) / g 3 by field_simp [hg 3], map_div₀, hN 3,
        div_le_one₀ h_intro_14]
      exact Valuation.map_sub_le _ (hN 2).le (hN 3).le
    · rw [show (g 2 / g 3) ^ 8 - 1 = (g 2 ^ 8 - g 3 ^ 8) / g 3 ^ 8 by field_simp [hg 3],
        map_div₀, map_pow, hN 3, div_lt_one₀ (pow_pos h_intro_14 8)]
      exact hb
  · set M := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D g q.1 q.2) with hM
    set u : Fin 4 → F := fun k => g 1 * g 3 * (D (g k) / g k) with hu
    have hNN : N * N ≠ 0 := mul_ne_zero valuation_bound_submodule_2 valuation_bound_submodule_2
    have key : ∀ i j, w (pairwise_wronskian D g i j) = w (u j - u i) := by
      intro i j
      have e : pairwise_wronskian D g i j * (g 1 * g 3) = g i * g j * (u j - u i) := by
        simp only [pairwise_wronskian, hu]
        field_simp [hg i, hg j]
      have e' := congrArg w e
      rw [map_mul, map_mul, map_mul, map_mul, hN, hN, hN, hN] at e'
      exact mul_right_cancel₀ hNN (by rw [e', mul_comm])
    have omega1_relation : 0 < M := lt_of_le_of_lt zero_le height_zero_one_bound
    have h31 : w (pairwise_wronskian D g 3 1) = M := by
      refine le_antisymm (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D g q.1 q.2))
        (Finset.mem_univ (3, 1))) (not_lt.mp fun hlt => ?_)
      have hd : ∀ k, w (u k - u 1) < M := by
        intro k
        fin_cases k
        · show w (u 0 - u 1) < M
          rw [Valuation.map_sub_swap, ← key]; exact height_zero_one_bound
        · show w (u 1 - u 1) < M
          simp [omega1_relation]
        · show w (u 2 - u 1) < M
          rw [show u 2 - u 1 = (u 3 - u 1) - (u 3 - u 2) by ring]
          refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
          · rw [Valuation.map_sub_swap, ← key]; exact hlt
          · rw [← key]; exact h23
        · show w (u 3 - u 1) < M
          rw [Valuation.map_sub_swap, ← key]; exact hlt
      have cubic_diophantine_bound_for_helper_fn : M < M := by
        rw [Finset.sup_lt_iff (by simpa using omega1_relation)]
        intro q _
        rw [key, show u q.2 - u q.1 = (u q.2 - u 1) - (u q.1 - u 1) by ring]
        exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (hd _) (hd _))
      exact lt_irrefl _ cubic_diophantine_bound_for_helper_fn
    rw [lam, map_div₀, map_mul, h31, hN, hN, pair_sup, hnA, sq]

theorem derivation_pair_properties {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : sub_equiv_inductive D c)
    (h2 : w 2 < 1) (hem : ¬ term_qmmesj w c < 1)
    (hR : term_qmmesj w (swap_last_two c) = 1 ∧ term_ajacic w c < 1 ∧ cross_pair_norm D w c < pair_sup D w c ∧ def_valuation_family_main_theorem_8 D w δ c < pair_sup D w c) :
    ∀ g ∈ ({c, swap_last_two c} : Set (Fin 4 → F)), (∀ k, w (g k) = norm_sup w g) ∧ w (g 2 / g 3 - 1) < 1 ∧
      w (lam D g) = pair_sup D w g := by
  have kernel_nonzero_3 := hs.ne
  set N := norm_sup w c with card_def_x
  have hc0 : 0 < w (c 0) := (Valuation.pos_iff w).mpr (kernel_nonzero_3 0)
  have hle : ∀ k, w (c k) ≤ N := fun k =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ k)
  have h_intro_14 : 0 < N := lt_of_lt_of_le hc0 (hle 0)
  have valuation_bound_submodule_2 : N ≠ 0 := h_intro_14.ne'
  have hbe : diff_eighth_powers c = c 2 ^ 8 - c 3 ^ 8 := by
    unfold diff_eighth_powers
    linear_combination hs.eq
  have hb : w (diff_eighth_powers c) < N ^ 8 := by
    have h := hR.2.1
    unfold term_ajacic at h
    rwa [div_lt_one₀ (pow_pos h_intro_14 8)] at h
  have h_max_eq_sup : max (w (c 0)) (w (c 1)) = N := by
    refine le_antisymm (max_le (hle 0) (hle 1)) (not_lt.mp fun hlt => hem ?_)
    unfold term_qmmesj
    rw [div_lt_one₀ h_intro_14]
    exact hlt
  obtain ⟨h0, h1⟩ := eighth_power_valuation_equality_derivation_wronskian_valuation_bounds_3 w (c 0) (c 1) N (by unfold diff_eighth_powers at hb; exact hb) h_max_eq_sup
  have hac : ∀ i, swap_last_two c (i + 2) = c i := by
    intro i
    fin_cases i <;> rfl
  have h_pow_le_6 : max (w (c 2)) (w (c 3)) = N := by
    have h := hR.1
    unfold term_qmmesj at h
    have norm_eq_a : 0 < norm_sup w (swap_last_two c) := lt_of_lt_of_le hc0
      (by rw [← hac 0]; exact Finset.le_sup (f := fun i => w (swap_last_two c i)) (Finset.mem_univ _))
    rw [div_eq_one_iff_eq norm_eq_a.ne'] at h
    change max (w (c 2)) (w (c 3)) = norm_sup w (swap_last_two c) at h
    refine le_antisymm (max_le (hle 2) (hle 3)) ?_
    rw [h, ← h0, ← hac 0]
    exact Finset.le_sup (f := fun i => w (swap_last_two c i)) (Finset.mem_univ _)
  obtain ⟨h2', h3⟩ := eighth_power_valuation_equality_derivation_wronskian_valuation_bounds_3 w (c 2) (c 3) N (by rw [← hbe]; exact hb) h_pow_le_6
  have hN : ∀ k, w (c k) = N := by
    intro k
    fin_cases k
    · exact h0
    · exact h1
    · exact h2'
    · exact h3
  have hnn := hR.2.2.1
  unfold cross_pair_norm pair_sup at hnn
  rw [div_lt_div_iff_of_pos_right (pow_pos h_intro_14 2)] at hnn
  have hpa : ∀ i j, pairwise_wronskian D (swap_last_two c) (i + 2) (j + 2) = pairwise_wronskian D c i j := by
    intro i j
    simp only [pairwise_wronskian, hac]
  have m_le_m_sq : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D c q.1 q.2)) ≤
      Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D (swap_last_two c) q.1 q.2) := by
    refine Finset.sup_le fun q _ => ?_
    rw [← hpa]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D (swap_last_two c) q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))
  intro g hg
  rcases hg with rfl | rfl
  · exact derivation_four_tuple_properties D w g N h2 kernel_nonzero_3 hN (by rw [← hbe]; exact hb)
      (lt_of_le_of_lt (le_max_left _ _) hnn) (lt_of_le_of_lt (le_max_right _ _) hnn)
  · have h_upper_unipotent_apply : pairwise_wronskian D (swap_last_two c) 0 1 = pairwise_wronskian D c 2 3 := hpa 2 3
    have h_log_sum_two_three : pairwise_wronskian D (swap_last_two c) 2 3 = pairwise_wronskian D c 0 1 := hpa 0 1
    refine derivation_four_tuple_properties D w (swap_last_two c) N h2 (fun k => ?_) (fun k => ?_) ?_ ?_ ?_
    · fin_cases k <;> exact kernel_nonzero_3 _
    · fin_cases k
      · exact h2'
      · exact h3
      · exact h0
      · exact h1
    · show w (c 0 ^ 8 - c 1 ^ 8) < N ^ 8
      unfold diff_eighth_powers at hb
      exact hb
    · rw [h_upper_unipotent_apply]
      exact lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hnn m_le_m_sq)
    · rw [h_log_sum_two_three]
      exact lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hnn m_le_m_sq)

theorem eighth_power_valuation_factorization {F : Type} [Field F] (w : Valuation F Γ) (Y : F)
    (h : w 4 < w (Y ^ 8 - 1)) : w 2 < w (Y ^ 4 - 1) ∧ w (Y ^ 8 - 1) = w (Y ^ 4 - 1) ^ 2 := by
  have h4 : w 4 = w 2 * w 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
  have e : Y ^ 8 - 1 = (Y ^ 4 - 1) * ((Y ^ 4 - 1) + 2) := by ring
  have hlt : w 2 < w (Y ^ 4 - 1) := by
    by_contra hle
    rw [not_lt] at hle
    have h1 : w ((Y ^ 4 - 1) + 2) ≤ w 2 := Valuation.map_add_le w hle le_rfl
    have z_sub_x_ne_zero : w (Y ^ 8 - 1) ≤ w 4 := by
      rw [e, map_mul, h4]
      exact mul_le_mul' hle h1
    exact absurd h (not_lt.mpr z_sub_x_ne_zero)
  refine ⟨hlt, ?_⟩
  rw [e, map_mul, Valuation.map_add_eq_of_lt_left w hlt, sq]

theorem fourth_power_near_one_valuation {F : Type} [Field F] (w : Valuation F Γ) (Y : F)
    (hY : w (Y - 1) < 1) : w (Y ^ 4 - 1) < 1 := by
  have h_r_bound_le_qy : w Y ≤ 1 := by
    have e : Y = (Y - 1) + 1 := by ring
    rw [e]
    exact Valuation.map_add_le w hY.le (by rw [map_one])
  have hk : ∀ k : ℕ, w (Y ^ k) ≤ 1 := fun k => by rw [map_pow]; exact pow_le_one' h_r_bound_le_qy k
  have hs : w (((Y ^ 3 + Y ^ 2) + Y) + 1) ≤ 1 :=
    Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w (hk 3) (hk 2)) h_r_bound_le_qy)
      (by rw [map_one])
  have e : Y ^ 4 - 1 = (Y - 1) * (((Y ^ 3 + Y ^ 2) + Y) + 1) := by ring
  rw [e, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' hs) hY

theorem derivation_deep_valuation_bounds {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ) (hs : sub_equiv_inductive D c)
    (h2 : w 2 < 1) (hem : ¬ term_qmmesj w c < 1)
    (hu : ∀ g ∈ ({c, swap_last_two c} : Set (Fin 4 → F)), (∀ k, w (g k) = norm_sup w g) ∧ w (g 2 / g 3 - 1) < 1 ∧
      w (lam D g) = pair_sup D w g)
    (hpos : term_hjnnub D w c = X ^ 2) (hlt : w 4 * term_qmmesj w c ^ 8 < term_ajacic w c)
    (etale_lifting_3 : w (def_valuation_family_main_theorem_3 D δ c) ^ 2 < X ^ 2)
    (hcc : w (def_valuation_family_main_theorem_3 D δ (swap_last_two c) - def_valuation_family_main_theorem_3 D δ c) ≤ w 2 * max (w (def_valuation_family_main_theorem_2 D c))
      (w (diff_eighth_powers c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (diff_eighth_powers c / c 3 ^ 8) / (diff_eighth_powers c / c 3 ^ 8)) -
        8 * def_valuation_family_main_theorem_2 D c))) :
    ∀ g ∈ ({c, swap_last_two c} : Set (Fin 4 → F)), w 2 < w ((g 2 / g 3) ^ 4 - 1) ∧
      X = pair_sup D w g ^ 2 * w ((g 2 / g 3) ^ 4 - 1) ∧
      w (def_valuation_family_main_theorem_3 D δ g) < w ((g 3 / g 1) ^ 4 * lam D g ^ 2) * w ((g 2 / g 3) ^ 4 - 1) := by
  have kernel_nonzero_3 := hs.ne
  obtain ⟨hu0, h_continuous_ext, h_last_bound⟩ := hu c (Set.mem_insert _ _)
  obtain ⟨-, -, inverse_in_a_prime⟩ := hu (swap_last_two c) (Set.mem_insert_of_mem _ rfl)
  have hnA : norm_sup w c ≠ 0 := by rw [← hu0 0]; exact (Valuation.ne_zero_iff w).mpr (kernel_nonzero_3 0)
  have norm_nonzero_3 : 0 < norm_sup w c := zero_lt_iff.mpr hnA
  have kron_delta_eq_one : term_qmmesj w c = 1 := by
    unfold term_qmmesj
    rw [hu0 0, hu0 1, max_self, div_self hnA]
  rw [kron_delta_eq_one, one_pow, mul_one] at hlt
  have w_index_bound_2 : diff_eighth_powers c = c 3 ^ 8 * ((c 2 / c 3) ^ 8 - 1) := by
    have h3 := kernel_nonzero_3 3
    unfold diff_eighth_powers
    rw [div_pow]
    field_simp
    linear_combination hs.eq
  have index_conv_eq : diff_eighth_powers c = c 1 ^ 8 * ((c 0 / c 1) ^ 8 - 1) := by
    have h1 := kernel_nonzero_3 1
    unfold diff_eighth_powers
    rw [div_pow]
    field_simp
  have h_count_eq_2 : term_ajacic w c = w ((c 2 / c 3) ^ 8 - 1) := by
    unfold term_ajacic
    rw [w_index_bound_2, map_mul, map_pow, hu0 3, mul_div_cancel_left₀ _ (pow_ne_zero _ hnA)]
  have h_counting_bound : term_ajacic w c = w ((c 0 / c 1) ^ 8 - 1) := by
    unfold term_ajacic
    rw [index_conv_eq, map_mul, map_pow, hu0 1, mul_div_cancel_left₀ _ (pow_ne_zero _ hnA)]
  obtain ⟨integrality_adjoint_kernel_2, h_valuation_lift⟩ := eighth_power_valuation_factorization w (c 2 / c 3) (h_count_eq_2 ▸ hlt)
  obtain ⟨homogeneous_ideal_mem, h_chart_smooth_injective⟩ := eighth_power_valuation_factorization w (c 0 / c 1) (h_counting_bound ▸ hlt)
  have mem_sup_2 : w ((c 0 / c 1) ^ 4 - 1) = w ((c 2 / c 3) ^ 4 - 1) := by
    rw [← pow_left_inj₀ zero_le zero_le two_ne_zero, ← h_chart_smooth_injective, ← h_counting_bound, h_count_eq_2, h_valuation_lift]
  have moller_column_decomposition : w ((c 2 / c 3) ^ 4 - 1) < 1 := fourth_power_near_one_valuation w _ h_continuous_ext
  have moller_character_formula : 0 < w ((c 2 / c 3) ^ 4 - 1) := lt_of_le_of_lt zero_le integrality_adjoint_kernel_2
  have hnab_bound : term_ajacic w c ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hlt)
  have h_lam_nonneg : lam D c ≠ 0 :=
    div_ne_zero (hs.coprime_quadruple_derivative_nonzero 3 1 (by decide)) (mul_ne_zero (kernel_nonzero_3 1) (kernel_nonzero_3 3))
  have h_pow_pos_2 : 0 < pair_sup D w c := by
    rw [← h_last_bound]
    exact zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr h_lam_nonneg)
  have h_poly_range_bound_5 : 0 < pair_sup D w c ^ 2 := pow_pos h_pow_pos_2 2
  have h_lam_bound_2 : lam D (swap_last_two c) = - lam D c := by
    unfold lam pairwise_wronskian swap_last_two
    simp only [Matrix.cons_val_one, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Matrix.cons_val_zero]
    ring
  have poly_range_le_pp : pair_sup D w (swap_last_two c) = pair_sup D w c := by
    rw [← inverse_in_a_prime, h_lam_bound_2, Valuation.map_neg, h_last_bound]
  have hX : X = pair_sup D w c ^ 2 * w ((c 2 / c 3) ^ 4 - 1) := by
    have hp : term_hjnnub D w c = pair_sup D w c ^ 4 * term_ajacic w c := by
      unfold term_hjnnub
      simp only [kron_delta_eq_one, one_pow, one_mul, mul_one]
      rw [max_eq_left hlt.le, sq, mul_div_assoc, mul_div_cancel_right₀ _ hnab_bound]
    rw [hp, h_count_eq_2, h_valuation_lift] at hpos
    have e : X ^ 2 = (pair_sup D w c ^ 2 * w ((c 2 / c 3) ^ 4 - 1)) ^ 2 := by
      rw [← hpos]
      simp only [mul_pow, ← pow_mul, Nat.reduceMul]
    exact (pow_left_inj₀ zero_le zero_le two_ne_zero).mp e
  have h_log_height_nonneg_3 : 0 < X := by rw [hX]; exact mul_pos h_poly_range_bound_5 moller_character_formula
  have h_special_derivation : w (def_valuation_family_main_theorem_3 D δ c) < X := (sq_lt_sq₀ zero_le zero_le).mp etale_lifting_3
  have j_inv_cubed_eq : w 8 ≤ w 2 := by
    rw [show (8 : F) = 2 * (2 * 2) by norm_num, map_mul, map_mul]
    exact mul_le_of_le_one_right' (mul_le_one' h2.le h2.le)
  have h_v8_le_v2 : w 8 ≤ 1 := le_trans j_inv_cubed_eq h2.le
  have hdiff : w (def_valuation_family_main_theorem_3 D δ (swap_last_two c) - def_valuation_family_main_theorem_3 D δ c) < X := by
    by_cases h_9 : (2 : F) = 0
    · rw [h_9, map_zero, zero_mul] at hcc
      exact lt_of_le_of_lt hcc h_log_height_nonneg_3
    have h1 := kernel_nonzero_3 1
    have h3 := kernel_nonzero_3 3
    have h_shift_bound : diff_eighth_powers c ≠ 0 := sub_ne_zero.mpr hs.off.1
    have w_index_eq_counting : w (diff_eighth_powers c) = term_ajacic w c * norm_sup w c ^ 8 := by
      unfold term_ajacic
      rw [div_mul_cancel₀ _ (pow_ne_zero 8 hnA)]
    have h_and_x4_coprime : w 2 * w (def_valuation_family_main_theorem_2 D c) = pair_sup D w c ^ 2 * term_ajacic w c := by
      have e : def_valuation_family_main_theorem_2 D c * (2 * c 1 ^ 4 * c 3 ^ 4) = lam D c ^ 2 * diff_eighth_powers c := by
        unfold def_valuation_family_main_theorem_2
        field_simp
      have e1 := congrArg w e
      simp only [map_mul, map_pow, hu0 1, hu0 3, h_last_bound, w_index_eq_counting] at e1
      apply mul_right_cancel₀ (pow_ne_zero 8 hnA)
      calc w 2 * w (def_valuation_family_main_theorem_2 D c) * norm_sup w c ^ 8 = w (def_valuation_family_main_theorem_2 D c) * (w 2 * norm_sup w c ^ 4 * norm_sup w c ^ 4) := by
            rw [show w 2 * norm_sup w c ^ 4 * norm_sup w c ^ 4 = w 2 * norm_sup w c ^ 8 by
              rw [mul_assoc, ← pow_add]]
            ac_rfl
        _ = pair_sup D w c ^ 2 * (term_ajacic w c * norm_sup w c ^ 8) := e1
        _ = pair_sup D w c ^ 2 * term_ajacic w c * norm_sup w c ^ 8 := by rw [mul_assoc]
    have hG : diff_eighth_powers c / c 3 ^ 8 = (c 2 / c 3) ^ 8 - 1 := by
      rw [w_index_bound_2]
      field_simp
    have h_intro_var2 : D (c 2 / c 3) * c 3 ^ 2 = pairwise_wronskian D c 3 2 := by
      unfold pairwise_wronskian
      rw [Derivation.leibniz_div]
      simp only [smul_eq_mul]
      field_simp
    have h_remaining_6 : D (diff_eighth_powers c / c 3 ^ 8) = 8 * (c 2 / c 3) ^ 7 * D (c 2 / c 3) := by
      rw [hG, map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz_pow]
      simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat, Nat.reduceSub]
      ring
    have hwB : w (c 2 / c 3) = 1 := by
      rw [map_div₀, hu0 2, hu0 3, div_self hnA]
    have h_w_bound_14 : w (D (c 2 / c 3)) ≤ pair_sup D w c := by
      have e := congrArg w h_intro_var2
      rw [map_mul, map_pow, hu0 3] at e
      have hle : w (pairwise_wronskian D c 3 2) ≤ pair_sup D w c * norm_sup w c ^ 2 := by
        unfold pair_sup
        rw [div_mul_cancel₀ _ (pow_ne_zero 2 hnA)]
        exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D c q.1 q.2))
          (Finset.mem_univ (3, 2))
      rw [← e] at hle
      exact (mul_le_mul_iff_left₀ (pow_pos norm_nonzero_3 2)).mp hle
    set T := diff_eighth_powers c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (diff_eighth_powers c / c 3 ^ 8) / (diff_eighth_powers c / c 3 ^ 8))
      with ht_def
    have eT : T * (2 * c 1 ^ 4) = lam D c * c 3 ^ 4 * D (diff_eighth_powers c / c 3 ^ 8) := by
      rw [ht_def]
      field_simp
    have hT : w 2 * w T ≤ w 8 * pair_sup D w c ^ 2 := by
      have e1 := congrArg w eT
      simp only [map_mul, map_pow, hu0 1, hu0 3, h_last_bound] at e1
      have e2 : w 2 * w T = pair_sup D w c * w (D (diff_eighth_powers c / c 3 ^ 8)) := by
        apply mul_right_cancel₀ (pow_ne_zero 4 hnA)
        calc w 2 * w T * norm_sup w c ^ 4 = w T * (w 2 * norm_sup w c ^ 4) := by ac_rfl
          _ = pair_sup D w c * norm_sup w c ^ 4 * w (D (diff_eighth_powers c / c 3 ^ 8)) := e1
          _ = _ := by ac_rfl
      rw [e2, h_remaining_6, map_mul, map_mul, map_pow, hwB, one_pow, mul_one, sq]
      calc pair_sup D w c * (w 8 * w (D (c 2 / c 3))) ≤ pair_sup D w c * (w 8 * pair_sup D w c) := by
            gcongr
        _ = w 8 * (pair_sup D w c * pair_sup D w c) := by ac_rfl
    have h_b_le_e : w 2 * w (def_valuation_family_main_theorem_2 D c) < X := by
      rw [h_and_x4_coprime, hX, h_count_eq_2, h_valuation_lift]
      apply mul_lt_mul_of_pos_left _ h_poly_range_bound_5
      calc w ((c 2 / c 3) ^ 4 - 1) ^ 2 < w ((c 2 / c 3) ^ 4 - 1) * 1 := by
            rw [sq]
            exact mul_lt_mul_of_pos_left moller_column_decomposition moller_character_formula
        _ = _ := mul_one _
    have h_ball_bound_2 : w 2 * w T < X := by
      refine lt_of_le_of_lt hT ?_
      rw [hX, mul_comm]
      exact mul_lt_mul_of_pos_left (lt_of_le_of_lt j_inv_cubed_eq integrality_adjoint_kernel_2) h_poly_range_bound_5
    have hL : w (T - 8 * def_valuation_family_main_theorem_2 D c) ≤ max (w T) (w (def_valuation_family_main_theorem_2 D c)) :=
      Valuation.map_sub_le w (le_max_left _ _)
        (by rw [map_mul]; exact le_trans (mul_le_of_le_one_left' h_v8_le_v2) (le_max_right _ _))
    have hmax : ∀ a b : Γ, w 2 * a < X → w 2 * b < X → w 2 * max a b < X := by
      intro a b ha hb
      rcases le_total a b with h | h
      · rw [max_eq_right h]; exact hb
      · rw [max_eq_left h]; exact ha
    refine lt_of_le_of_lt hcc (hmax _ _ h_b_le_e ?_)
    exact lt_of_le_of_lt (by gcongr) (hmax _ _ h_ball_bound_2 h_b_le_e)
  have subalgebra_le_e : w (def_valuation_family_main_theorem_3 D δ (swap_last_two c)) < X := by
    have e : def_valuation_family_main_theorem_3 D δ (swap_last_two c) = (def_valuation_family_main_theorem_3 D δ (swap_last_two c) - def_valuation_family_main_theorem_3 D δ c) + def_valuation_family_main_theorem_3 D δ c := by ring
    rw [e]
    exact Valuation.map_add_lt w hdiff h_special_derivation
  have kronecker_delta_eq_one_5 : w ((c 3 / c 1) ^ 4 * lam D c ^ 2) = pair_sup D w c ^ 2 := by
    rw [map_mul, map_pow, map_pow, map_div₀, hu0 3, hu0 1, div_self hnA, one_pow, one_mul, h_last_bound]
  have delta_index_eq_3 : w ((c 1 / c 3) ^ 4 * lam D (swap_last_two c) ^ 2) = pair_sup D w c ^ 2 := by
    rw [map_mul, map_pow, map_pow, map_div₀, hu0 3, hu0 1, div_self hnA, one_pow, one_mul, inverse_in_a_prime,
      poly_range_le_pp]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro g (rfl | rfl)
  · refine ⟨integrality_adjoint_kernel_2, hX, ?_⟩
    rw [kronecker_delta_eq_one_5, ← hX]
    exact h_special_derivation
  · show w 2 < w ((c 0 / c 1) ^ 4 - 1) ∧ X = pair_sup D w (swap_last_two c) ^ 2 * w ((c 0 / c 1) ^ 4 - 1) ∧
      w (def_valuation_family_main_theorem_3 D δ (swap_last_two c)) < w ((c 1 / c 3) ^ 4 * lam D (swap_last_two c) ^ 2) * w ((c 0 / c 1) ^ 4 - 1)
    rw [poly_range_le_pp, delta_index_eq_3, mem_sup_2, ← hX]
    exact ⟨integrality_adjoint_kernel_2, rfl, subalgebra_le_e⟩

theorem explicit_formula_derivation_wronskian_valuation_bounds_3_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : Fin 4 → F) (hg : ∀ k, g k ≠ 0) :
    def_valuation_family_main_theorem_4 D δ g = (g 1 * g 2 * g 3) ^ 2 * ((4 * three_by_three_determinant_minor D g (δ ∘ g) 0 / (g 1 * g 2 * g 3)) ^ 2 +
      lam D g * (D (g 2 / g 3) / (g 2 / g 3))) / g 0 ^ 7 := by
  have h0 := hg 0
  have h1 := hg 1
  have h2 := hg 2
  have h3 := hg 3
  unfold def_valuation_family_main_theorem_4 scaled_cross_difference lam pairwise_wronskian
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem valuation_simplification {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (g : Fin 4 → F)
    (hg : ∀ k, g k ≠ 0) (hu : ∀ k, w (g k) = norm_sup w g) :
    Le_one_valuation_le_one D w δ g = w ((4 * three_by_three_determinant_minor D g (δ ∘ g) 0 / (g 1 * g 2 * g 3)) ^ 2 +
      lam D g * (D (g 2 / g 3) / (g 2 / g 3))) := by
  have hN : norm_sup w g ≠ 0 := by rw [← hu 0]; exact (Valuation.ne_zero_iff w).mpr (hg 0)
  unfold Le_one_valuation_le_one
  rw [if_pos (hu 0), explicit_formula_derivation_wronskian_valuation_bounds_3_2 D δ g hg, map_div₀, map_mul, map_pow, map_pow,
    map_mul, map_mul, hu 0, hu 1, hu 2, hu 3, mul_div_assoc', div_eq_iff (pow_ne_zero 7 hN)]
  simp only [pow_succ, pow_zero, one_mul]
  ac_rfl

theorem valuation_bound_quartic_derivation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (g : Fin 4 → F)
    (hg : ∀ k, g k ≠ 0) (hu : ∀ k, w (g k) = norm_sup w g)
    (hm : w (three_by_three_determinant_minor D g (δ ∘ g) 0 - g 1 * g 2 * g 3 * symbol D δ (g 2 / g 3) (g 1 / g 3)) ≤
      w 2 * max (w (pairwise_wronskian D g 3 1) * w (g 2)) (w (g 1) * w (pairwise_wronskian D g 3 2))) :
    w (4 * three_by_three_determinant_minor D g (δ ∘ g) 0 / (g 1 * g 2 * g 3) - 4 * symbol D δ (g 2 / g 3) (g 1 / g 3)) ≤
      w 2 * w 2 * w 2 * pair_sup D w g := by
  have hN : norm_sup w g ≠ 0 := by rw [← hu 0]; exact (Valuation.ne_zero_iff w).mpr (hg 0)
  have hP : g 1 * g 2 * g 3 ≠ 0 := mul_ne_zero (mul_ne_zero (hg 1) (hg 2)) (hg 3)
  have hsup : ∀ i j, w (pairwise_wronskian D g i j) ≤ pair_sup D w g * norm_sup w g ^ 2 := by
    intro i j
    unfold pair_sup
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D g q.1 q.2)) (Finset.mem_univ (i, j))
  have e1 : 4 * three_by_three_determinant_minor D g (δ ∘ g) 0 / (g 1 * g 2 * g 3) - 4 * symbol D δ (g 2 / g 3) (g 1 / g 3) =
      2 * 2 * (three_by_three_determinant_minor D g (δ ∘ g) 0 - g 1 * g 2 * g 3 * symbol D δ (g 2 / g 3) (g 1 / g 3)) /
        (g 1 * g 2 * g 3) := by
    have h1 := hg 1
    have h2 := hg 2
    have h3 := hg 3
    field_simp
    ring
  have hmax : max (w (pairwise_wronskian D g 3 1) * w (g 2)) (w (g 1) * w (pairwise_wronskian D g 3 2)) ≤
      pair_sup D w g * norm_sup w g ^ 2 * norm_sup w g := by
    rw [hu 1, hu 2]
    refine max_le ?_ ?_
    · exact mul_le_mul_of_nonneg_right (hsup 3 1) zero_le'
    · rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hsup 3 2) zero_le'
  have hpos : 0 < norm_sup w g * norm_sup w g * norm_sup w g := by
    have := zero_lt_iff.mpr hN
    positivity
  rw [e1, map_div₀, map_mul, map_mul, map_mul, map_mul, hu 1, hu 2, hu 3, div_le_iff₀ hpos]
  calc w 2 * w 2 * w (three_by_three_determinant_minor D g (δ ∘ g) 0 - g 1 * g 2 * g 3 * symbol D δ (g 2 / g 3) (g 1 / g 3))
      ≤ w 2 * w 2 * (w 2 * (pair_sup D w g * norm_sup w g ^ 2 * norm_sup w g)) :=
        mul_le_mul_of_nonneg_left (hm.trans (mul_le_mul_of_nonneg_left hmax zero_le'))
          zero_le'
    _ = w 2 * w 2 * w 2 * pair_sup D w g * (norm_sup w g * norm_sup w g * norm_sup w g) := by
        simp only [sq]; ac_rfl

theorem valuation_mu_plus_Y8L_bound {F : Type} [Field F] (w : Valuation F Γ) (Y L μ m a : F)
    (e : Γ) (h2 : w 2 < 1) (hL : w L = e) (he : e ≠ 0) (hd : w 2 < w (Y ^ 4 - 1))
    (hQ : w (m ^ 2 + L * μ) ≤ w 2 * (e ^ 2 * w (Y ^ 4 - 1)))
    (hε : w (m - a * L) ≤ w 2 * w 2 * w 2 * e)
    (ha : w (a ^ 2 - (Y ^ 8 - 1)) < w (Y ^ 8 - 1)) :
    w (μ + (Y ^ 8 - 1) * L) < w ((Y ^ 8 - 1) * L) := by
  set d := w (Y ^ 4 - 1) with d_finrank
  have moller_character_formula : 0 < d := lt_of_le_of_lt zero_le' hd
  have he0 : 0 < e := zero_lt_iff.mpr he
  have hV : w (Y ^ 8 - 1) = d * d := by
    have e1 : Y ^ 8 - 1 = (Y ^ 4 - 1) * ((Y ^ 4 - 1) + 2) := by ring
    rw [e1, map_mul, Valuation.map_add_eq_of_lt_left _ hd]
  have hwa : w a ≤ d := by
    have h := Valuation.map_eq_of_sub_lt w ha
    rw [map_pow, hV, sq] at h
    by_contra hc
    rw [not_le] at hc
    have h' := mul_self_lt_mul_self (zero_le') hc
    rw [h] at h'
    exact lt_irrefl _ h'
  have z_sub_x_ne_zero : w 2 * w 2 * w 2 < d := by
    have h1 : w 2 * w 2 ≤ 1 := mul_le_one' h2.le h2.le
    calc w 2 * w 2 * w 2 ≤ 1 * w 2 := mul_le_mul_of_nonneg_right h1 zero_le'
      _ = w 2 := one_mul _
      _ < d := hd
  have hR : w (L * ((Y ^ 8 - 1) * L)) = d * d * (e * e) := by
    rw [map_mul, map_mul, hV, hL]; ac_rfl
  have hT : L * (μ + (Y ^ 8 - 1) * L) = (m ^ 2 + L * μ) - (a ^ 2 - (Y ^ 8 - 1)) * L ^ 2 -
      2 * a * L * (m - a * L) - (m - a * L) ^ 2 := by ring
  have hee : 0 < e * e := mul_pos he0 he0
  have t1 : w (m ^ 2 + L * μ) < d * d * (e * e) := by
    calc w (m ^ 2 + L * μ) ≤ w 2 * (e ^ 2 * d) := hQ
      _ < d * (e ^ 2 * d) := mul_lt_mul_of_pos_right hd (mul_pos (pow_pos he0 2) moller_character_formula)
      _ = d * d * (e * e) := by simp only [sq]; ac_rfl
  have t2 : w ((a ^ 2 - (Y ^ 8 - 1)) * L ^ 2) < d * d * (e * e) := by
    rw [map_mul, map_pow, hL, ← hV, ← sq e]
    exact mul_lt_mul_of_pos_right ha (pow_pos he0 2)
  have bound_on_bind_one_pow_lie_lattice_entry_bounds : w (2 * a * L * (m - a * L)) < d * d * (e * e) := by
    rw [map_mul, map_mul, map_mul, hL]
    calc w 2 * w a * e * w (m - a * L) ≤ w 2 * d * e * (w 2 * w 2 * w 2 * e) := by gcongr
      _ = (w 2 * w 2 * w 2 * w 2) * (d * (e * e)) := by ac_rfl
      _ ≤ (w 2 * w 2 * w 2) * (d * (e * e)) := by
          gcongr
          exact mul_le_of_le_one_right' h2.le
      _ < d * (d * (e * e)) := mul_lt_mul_of_pos_right z_sub_x_ne_zero (mul_pos moller_character_formula hee)
      _ = d * d * (e * e) := by ac_rfl
  have norm_of_four_lt_t : w ((m - a * L) ^ 2) < d * d * (e * e) := by
    rw [map_pow, sq]
    calc w (m - a * L) * w (m - a * L) ≤ (w 2 * w 2 * w 2 * e) * (w 2 * w 2 * w 2 * e) :=
          mul_le_mul' hε hε
      _ = ((w 2 * w 2 * w 2) * (w 2 * w 2 * w 2)) * (e * e) := by ac_rfl
      _ < (d * d) * (e * e) :=
          mul_lt_mul_of_pos_right (mul_self_lt_mul_self zero_le' z_sub_x_ne_zero) hee
  have hlt : w (L * (μ + (Y ^ 8 - 1) * L)) < w (L * ((Y ^ 8 - 1) * L)) := by
    rw [hR, hT]
    refine lt_of_le_of_lt (w.map_sub _ _) (max_lt ?_ norm_of_four_lt_t)
    refine lt_of_le_of_lt (w.map_sub _ _) (max_lt ?_ bound_on_bind_one_pow_lie_lattice_entry_bounds)
    exact lt_of_le_of_lt (w.map_sub _ _) (max_lt t1 t2)
  rw [map_mul, map_mul w L ((Y ^ 8 - 1) * L), hL] at hlt
  exact (mul_lt_mul_iff_right₀ he0).mp hlt

theorem valuation_D_ratio_over_ratio_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (g : Fin 4 → F) (X : Γ)
    (h2 : w 2 < 1) (hg : ∀ k, g k ≠ 0) (hu : ∀ k, w (g k) = norm_sup w g)
    (hla : w (lam D g) = pair_sup D w g) (h_last_bound : lam D g ≠ 0) (h_valid_pair : w 2 < w ((g 2 / g 3) ^ 4 - 1))
    (hX : X = pair_sup D w g ^ 2 * w ((g 2 / g 3) ^ 4 - 1)) (norm_sq_eq_x : Le_one_valuation_le_one D w δ g ≤ w 2 * X)
    (hm : w (three_by_three_determinant_minor D g (δ ∘ g) 0 - g 1 * g 2 * g 3 * symbol D δ (g 2 / g 3) (g 1 / g 3)) ≤
      w 2 * max (w (pairwise_wronskian D g 3 1) * w (g 2)) (w (g 1) * w (pairwise_wronskian D g 3 2)))
    (ha : w ((4 * symbol D δ (g 2 / g 3) (g 1 / g 3) / lam D g) ^ 2 - ((g 2 / g 3) ^ 8 - 1)) <
      w ((g 2 / g 3) ^ 8 - 1)) :
    w (D (g 2 / g 3) / (g 2 / g 3) + ((g 2 / g 3) ^ 8 - 1) * lam D g) <
      w (((g 2 / g 3) ^ 8 - 1) * lam D g) := by
  have hQ := valuation_simplification D w δ g hg hu
  rw [hQ, hX] at norm_sq_eq_x
  have hε := valuation_bound_quartic_derivation D w δ g hg hu hm
  have hL : 4 * symbol D δ (g 2 / g 3) (g 1 / g 3) / lam D g * lam D g =
      4 * symbol D δ (g 2 / g 3) (g 1 / g 3) := div_mul_cancel₀ _ h_last_bound
  refine valuation_mu_plus_Y8L_bound w (g 2 / g 3) (lam D g) (D (g 2 / g 3) / (g 2 / g 3))
    (4 * three_by_three_determinant_minor D g (δ ∘ g) 0 / (g 1 * g 2 * g 3))
    (4 * symbol D δ (g 2 / g 3) (g 1 / g 3) / lam D g) (pair_sup D w g) h2 hla ?_ h_valid_pair norm_sq_eq_x ?_ ha
  · rw [← hla]; exact (Valuation.ne_zero_iff w).mpr h_last_bound
  · rw [hL]; exact hε

theorem derivation_quotient_log_rule_derivation_wronskian_valuation_bounds_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x / y) / (x / y) = D x / x - D y / y := by
  have h := D.leibniz (x / y) y
  rw [div_mul_cancel₀ x hy, smul_eq_mul, smul_eq_mul] at h
  rw [h]
  field_simp
  ring

theorem valuation_x_near_one_eighth_power {F : Type} [Field F] (w : Valuation F Γ) (x : F)
    (hx : w (x - 1) < 1) : w x = 1 ∧ w (x ^ 8 - 1) < 1 := by
  have h1 : w x = 1 := by
    have := Valuation.map_eq_of_sub_lt w (x := (1 : F)) (y := x) (by rwa [map_one])
    rwa [map_one] at this
  refine ⟨h1, ?_⟩
  rw [← geom_sum_mul x 8, map_mul]
  have hs : w (∑ i ∈ Finset.range 8, x ^ i) ≤ 1 := by
    apply Valuation.map_sum_le
    intro i _
    rw [map_pow, h1, one_pow]
  calc w (∑ i ∈ Finset.range 8, x ^ i) * w (x - 1) ≤ 1 * w (x - 1) := by gcongr
    _ < 1 := by rwa [one_mul]

theorem eighth_power_weighted_identity {F : Type} [Field F] (c0 c1 c2 matrix_divisibility_implies_subspace_preservation h_zero_smul L1 L2 pade_approximation_main : F)
    (h : c0 ^ 8 + matrix_divisibility_implies_subspace_preservation ^ 8 = c1 ^ 8 + c2 ^ 8)
    (hD : c0 ^ 8 * h_zero_smul + matrix_divisibility_implies_subspace_preservation ^ 8 * pade_approximation_main = c1 ^ 8 * L1 + c2 ^ 8 * L2) :
    c2 ^ 8 * (L2 - pade_approximation_main) - c0 ^ 8 * (h_zero_smul - L1) = (c0 ^ 8 - c1 ^ 8) * (L1 - pade_approximation_main) := by
  linear_combination (-1 : F) * hD + pade_approximation_main * h

theorem char_two_cubic_identity {F : Type} [Field F] (c0 c1 c2 matrix_divisibility_implies_subspace_preservation d0 d1 d2 d3 : F)
    (h2 : (2 : F) = 0) (hc3 : matrix_divisibility_implies_subspace_preservation = -(c0 + c1 + c2)) (h_poly_expr : d3 = -(d0 + d1 + d2)) :
    (matrix_divisibility_implies_subspace_preservation * d1 - c1 * d3) * (c2 - matrix_divisibility_implies_subspace_preservation) * (c0 - c1) - c1 * (matrix_divisibility_implies_subspace_preservation * d2 - c2 * d3) * (c0 - c1) +
      matrix_divisibility_implies_subspace_preservation * (c1 * d0 - c0 * d1) * (c2 - matrix_divisibility_implies_subspace_preservation) = 0 := by
  subst hc3 h_poly_expr
  linear_combination
    c1 * (c0 + c1 + c2) * (c0 * d1 + c0 * d2 - c1 * d0 - c1 * d2 - c2 * d0 + c2 * d1) * h2

theorem derivation_valuation_contradiction_derivation_wronskian_valuation_bounds_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (hs : sub_equiv_inductive D c) (h2 : w 2 < 1)
    (hB : w (c 2 / c 3 - 1) < 1) (hA : w (swap_last_two c 2 / swap_last_two c 3 - 1) < 1)
    (h_ih_result_2 : w (D (c 2 / c 3) / (c 2 / c 3) + ((c 2 / c 3) ^ 8 - 1) * lam D c) <
      w (((c 2 / c 3) ^ 8 - 1) * lam D c))
    (r_le_a_prime : w (D (swap_last_two c 2 / swap_last_two c 3) / (swap_last_two c 2 / swap_last_two c 3) +
        ((swap_last_two c 2 / swap_last_two c 3) ^ 8 - 1) * lam D (swap_last_two c)) <
      w (((swap_last_two c 2 / swap_last_two c 3) ^ 8 - 1) * lam D (swap_last_two c))) :
    False := by
  have kernel_nonzero_3 := hs.ne
  have hc0 := kernel_nonzero_3 0
  have hc1 := kernel_nonzero_3 1
  have norm_inv_two_complex_le_one := kernel_nonzero_3 2
  have hc3 := kernel_nonzero_3 3
  have hac : swap_last_two c 2 / swap_last_two c 3 = c 0 / c 1 := by simp [swap_last_two]
  have lam_neg : lam D (swap_last_two c) = - lam D c := by
    simp only [lam, pairwise_wronskian, swap_last_two]
    simp
    ring
  rw [hac, lam_neg] at r_le_a_prime
  rw [hac] at hA
  have is_homogeneous : lam D c = D (c 1) / c 1 - D (c 3) / c 3 := by
    unfold lam pairwise_wronskian
    field_simp
  obtain ⟨hB1, h_valuation_lift⟩ := valuation_x_near_one_eighth_power w (c 2 / c 3) hB
  obtain ⟨hA1, h_chart_smooth_injective⟩ := valuation_x_near_one_eighth_power w (c 0 / c 1) hA
  by_cases h_section_relation : (2 : F) = 0
  · have hsq : ∀ x y : F, (x + y) ^ 2 = x ^ 2 + y ^ 2 := fun x y => by
      linear_combination x * y * h_section_relation
    have h_m_bound : ∀ x y : F, (x + y) ^ 8 = x ^ 8 + y ^ 8 := fun x y => by
      have e : (x + y) ^ 8 = (((x + y) ^ 2) ^ 2) ^ 2 := by ring
      rw [e, hsq, hsq, hsq]
      ring
    have h_iterate_lower_bound : (c 0 + c 1 + c 2 + c 3) ^ 8 = 0 := by
      rw [h_m_bound, h_m_bound, h_m_bound]
      linear_combination hs.eq + (c 1 ^ 8 + c 2 ^ 8) * h_section_relation
    have hs0 : c 0 + c 1 + c 2 + c 3 = 0 := pow_eq_zero_iff (n := 8) (by norm_num) |>.1 h_iterate_lower_bound
    have h_c3_sum : c 3 = -(c 0 + c 1 + c 2) := by linear_combination hs0
    have hDs : D (c 3) = -(D (c 0) + D (c 1) + D (c 2)) := by
      have h := congrArg D hs0
      simp only [map_add, map_zero] at h
      linear_combination h
    have hP := char_two_cubic_identity (c 0) (c 1) (c 2) (c 3) (D (c 0)) (D (c 1)) (D (c 2))
      (D (c 3)) h_section_relation h_c3_sum hDs
    have fiber_product_construction : lam D c * (c 2 / c 3 - 1) * (c 0 / c 1 - 1) =
        D (c 2 / c 3) / (c 2 / c 3) * (c 2 / c 3) * (c 0 / c 1 - 1) +
          -(D (c 0 / c 1) / (c 0 / c 1) * (c 0 / c 1) * (c 2 / c 3 - 1)) := by
      have e : lam D c * (c 2 / c 3 - 1) * (c 0 / c 1 - 1) -
          (D (c 2 / c 3) / (c 2 / c 3) * (c 2 / c 3) * (c 0 / c 1 - 1) +
            -(D (c 0 / c 1) / (c 0 / c 1) * (c 0 / c 1) * (c 2 / c 3 - 1))) =
          ((c 3 * D (c 1) - c 1 * D (c 3)) * (c 2 - c 3) * (c 0 - c 1) -
            c 1 * (c 3 * D (c 2) - c 2 * D (c 3)) * (c 0 - c 1) +
            c 3 * (c 1 * D (c 0) - c 0 * D (c 1)) * (c 2 - c 3)) / (c 1 * c 3) ^ 2 := by
        rw [is_homogeneous, derivation_quotient_log_rule_derivation_wronskian_valuation_bounds_3 D _ _ norm_inv_two_complex_le_one hc3, derivation_quotient_log_rule_derivation_wronskian_valuation_bounds_3 D _ _ hc0 hc1]
        field_simp
        ring
      rw [hP, zero_div] at e
      exact sub_eq_zero.mp e
    have h_ratio_pow_identity : (c 2 / c 3) ^ 8 - 1 = (c 2 / c 3 - 1) ^ 8 := by
      have h := h_m_bound (c 2 / c 3) (-1)
      linear_combination (-1 : F) * h - h_section_relation
    have ratio_pow_eight_eq : (c 0 / c 1) ^ 8 - 1 = (c 0 / c 1 - 1) ^ 8 := by
      have h := h_m_bound (c 0 / c 1) (-1)
      linear_combination (-1 : F) * h - h_section_relation
    rw [h_ratio_pow_identity] at h_ih_result_2
    rw [ratio_pow_eight_eq] at r_le_a_prime
    have h_mu_bound_2 : w (D (c 2 / c 3) / (c 2 / c 3)) = w ((c 2 / c 3 - 1) ^ 8 * lam D c) := by
      have h := Valuation.map_eq_of_sub_lt w (x := -((c 2 / c 3 - 1) ^ 8 * lam D c))
        (y := D (c 2 / c 3) / (c 2 / c 3)) (by rw [sub_neg_eq_add, Valuation.map_neg]; exact h_ih_result_2)
      rwa [Valuation.map_neg] at h
    have norm_sq_eq_x : w (D (c 0 / c 1) / (c 0 / c 1)) = w ((c 0 / c 1 - 1) ^ 8 * -lam D c) := by
      have h := Valuation.map_eq_of_sub_lt w (x := -((c 0 / c 1 - 1) ^ 8 * -lam D c))
        (y := D (c 0 / c 1) / (c 0 / c 1)) (by rw [sub_neg_eq_add, Valuation.map_neg]; exact r_le_a_prime)
      rwa [Valuation.map_neg] at h
    have mem_inf_left : (c 2 / c 3 - 1) ^ 8 * lam D c ≠ 0 :=
      (Valuation.pos_iff w).1 (lt_of_le_of_lt zero_le' h_ih_result_2)
    have h_aeval_zero_2 : (c 0 / c 1 - 1) ^ 8 * -lam D c ≠ 0 :=
      (Valuation.pos_iff w).1 (lt_of_le_of_lt zero_le' r_le_a_prime)
    have log_height_nonneg_2 : c 2 / c 3 - 1 ≠ 0 := fun h => mem_inf_left (by rw [h]; ring)
    have h_log_height_nonneg_3 : c 0 / c 1 - 1 ≠ 0 := fun h => h_aeval_zero_2 (by rw [h]; ring)
    have h_last_bound : lam D c ≠ 0 := fun h => mem_inf_left (by rw [h]; ring)
    have morphism_evaluation_at_points : 0 < w (lam D c * (c 2 / c 3 - 1) * (c 0 / c 1 - 1)) :=
      (Valuation.pos_iff w).2 (mul_ne_zero (mul_ne_zero h_last_bound log_height_nonneg_2) h_log_height_nonneg_3)
    have h_pow_lt_one : w (c 2 / c 3 - 1) ^ 7 < 1 := pow_lt_one₀ zero_le' hB (by norm_num)
    have h_iterate_le : w (c 0 / c 1 - 1) ^ 7 < 1 := pow_lt_one₀ zero_le' hA (by norm_num)
    have t1 : w (D (c 2 / c 3) / (c 2 / c 3) * (c 2 / c 3) * (c 0 / c 1 - 1)) =
        w (c 2 / c 3 - 1) ^ 7 * w (lam D c * (c 2 / c 3 - 1) * (c 0 / c 1 - 1)) := by
      rw [map_mul, map_mul, h_mu_bound_2, hB1, map_mul, map_pow, map_mul, map_mul, pow_succ, mul_one]
      ac_rfl
    have t2 : w (D (c 0 / c 1) / (c 0 / c 1) * (c 0 / c 1) * (c 2 / c 3 - 1)) =
        w (c 0 / c 1 - 1) ^ 7 * w (lam D c * (c 2 / c 3 - 1) * (c 0 / c 1 - 1)) := by
      rw [map_mul, map_mul, norm_sq_eq_x, hA1, map_mul, map_pow, Valuation.map_neg, map_mul, map_mul,
        pow_succ, mul_one]
      ac_rfl
    have hlt : w (lam D c * (c 2 / c 3 - 1) * (c 0 / c 1 - 1)) <
        w (lam D c * (c 2 / c 3 - 1) * (c 0 / c 1 - 1)) := by
      conv_lhs => rw [fiber_product_construction]
      refine Valuation.map_add_lt w ?_ ?_
      · rw [t1]
        exact mul_lt_of_lt_one_left morphism_evaluation_at_points h_pow_lt_one
      · rw [Valuation.map_neg, t2]
        exact mul_lt_of_lt_one_left morphism_evaluation_at_points h_iterate_le
    exact lt_irrefl _ hlt
  have z_sub_x_ne_zero : (8 : F) ≠ 0 := by
    have : (8 : F) = 2 ^ 3 := by norm_num
    rw [this]
    exact pow_ne_zero 3 h_section_relation
  have hI : c 2 ^ 8 * (D (c 2 / c 3) / (c 2 / c 3)) - c 0 ^ 8 * (D (c 0 / c 1) / (c 0 / c 1)) =
      diff_eighth_powers c * lam D c := by
    rw [derivation_quotient_log_rule_derivation_wronskian_valuation_bounds_3 D _ _ (kernel_nonzero_3 2) (kernel_nonzero_3 3),
      derivation_quotient_log_rule_derivation_wronskian_valuation_bounds_3 D _ _ (kernel_nonzero_3 0) (kernel_nonzero_3 1), is_homogeneous]
    unfold diff_eighth_powers
    apply eighth_power_weighted_identity _ _ _ _ _ _ _ _ hs.eq
    have hD := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hD
    have e : ∀ i, c i ^ 8 * (D (c i) / c i) = c i ^ 7 * D (c i) := fun i => by
      field_simp [kernel_nonzero_3 i]
    rw [e, e, e, e]
    apply mul_left_cancel₀ z_sub_x_ne_zero
    norm_num at hD
    linear_combination hD
  have hbe : diff_eighth_powers c = c 2 ^ 8 - c 3 ^ 8 := by
    unfold diff_eighth_powers
    linear_combination hs.eq
  have h_nonvanishing_3 : c 2 ^ 8 * ((c 2 / c 3) ^ 8 - 1) = (c 2 / c 3) ^ 8 * diff_eighth_powers c := by
    rw [hbe]
    field_simp
  have hermitian_matrix_eq : c 0 ^ 8 * ((c 0 / c 1) ^ 8 - 1) = (c 0 / c 1) ^ 8 * diff_eighth_powers c := by
    unfold diff_eighth_powers
    field_simp
  have eB : c 2 ^ 8 * (((c 2 / c 3) ^ 8 - 1) * lam D c) = (c 2 / c 3) ^ 8 * (diff_eighth_powers c * lam D c) := by
    linear_combination lam D c * h_nonvanishing_3
  have eA : c 0 ^ 8 * (((c 0 / c 1) ^ 8 - 1) * -lam D c) =
      -((c 0 / c 1) ^ 8 * (diff_eighth_powers c * lam D c)) := by
    linear_combination -lam D c * hermitian_matrix_eq
  have hp2 : 0 < w (c 2 ^ 8) := (Valuation.pos_iff w).2 (pow_ne_zero 8 (kernel_nonzero_3 2))
  have hp0 : 0 < w (c 0 ^ 8) := (Valuation.pos_iff w).2 (pow_ne_zero 8 (kernel_nonzero_3 0))
  have hw1 : w (c 2 ^ 8 * (D (c 2 / c 3) / (c 2 / c 3) + ((c 2 / c 3) ^ 8 - 1) * lam D c)) <
      w (diff_eighth_powers c * lam D c) := by
    calc _ = w (c 2 ^ 8) * w (D (c 2 / c 3) / (c 2 / c 3) + ((c 2 / c 3) ^ 8 - 1) * lam D c) :=
          map_mul _ _ _
      _ < w (c 2 ^ 8) * w (((c 2 / c 3) ^ 8 - 1) * lam D c) := mul_lt_mul_of_pos_left h_ih_result_2 hp2
      _ = w (diff_eighth_powers c * lam D c) := by
          rw [← map_mul, eB, map_mul, map_pow, hB1, one_pow, one_mul]
  have exists_lift_with_decomposition : w (c 0 ^ 8 * (D (c 0 / c 1) / (c 0 / c 1) + ((c 0 / c 1) ^ 8 - 1) * -lam D c)) <
      w (diff_eighth_powers c * lam D c) := by
    calc _ = w (c 0 ^ 8) * w (D (c 0 / c 1) / (c 0 / c 1) + ((c 0 / c 1) ^ 8 - 1) * -lam D c) :=
          map_mul _ _ _
      _ < w (c 0 ^ 8) * w (((c 0 / c 1) ^ 8 - 1) * -lam D c) := mul_lt_mul_of_pos_left r_le_a_prime hp0
      _ = w (diff_eighth_powers c * lam D c) := by
          rw [← map_mul, eA, Valuation.map_neg, map_mul, map_pow, hA1, one_pow, one_mul]
  have key : diff_eighth_powers c * lam D c =
      c 2 ^ 8 * (D (c 2 / c 3) / (c 2 / c 3) + ((c 2 / c 3) ^ 8 - 1) * lam D c) +
      -(c 0 ^ 8 * (D (c 0 / c 1) / (c 0 / c 1) + ((c 0 / c 1) ^ 8 - 1) * -lam D c)) +
      -((2 + ((c 0 / c 1) ^ 8 - 1) + ((c 2 / c 3) ^ 8 - 1)) * (diff_eighth_powers c * lam D c)) := by
    linear_combination (-1 : F) * hI - lam D c * h_nonvanishing_3 - lam D c * hermitian_matrix_eq
  have hpos : 0 < w (diff_eighth_powers c * lam D c) := lt_of_le_of_lt zero_le' hw1
  have hsum : w (2 + ((c 0 / c 1) ^ 8 - 1) + ((c 2 / c 3) ^ 8 - 1)) < 1 :=
    Valuation.map_add_lt w (Valuation.map_add_lt w h2 h_chart_smooth_injective) h_valuation_lift
  have h3 : w ((2 + ((c 0 / c 1) ^ 8 - 1) + ((c 2 / c 3) ^ 8 - 1)) * (diff_eighth_powers c * lam D c)) <
      w (diff_eighth_powers c * lam D c) := by
    rw [map_mul]
    exact mul_lt_of_lt_one_left hpos hsum
  have hlt : w (diff_eighth_powers c * lam D c) < w (diff_eighth_powers c * lam D c) := by
    conv_lhs => rw [key]
    refine Valuation.map_add_lt w (Valuation.map_add_lt w hw1 ?_) ?_
    · rwa [Valuation.map_neg]
    · rwa [Valuation.map_neg]
  exact lt_irrefl _ hlt

theorem valuation_eighth_power_difference {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (M : Γ)
    (hx : w x = M) (hy : w y ≤ M) (h : w (x ^ 8 - y ^ 8) < M ^ 8) : w y = M := by
  by_contra kernel_nonzero_3
  have hlt : w y < M := lt_of_le_of_ne hy kernel_nonzero_3
  have z_sub_x_ne_zero : w (y ^ 8) < w (x ^ 8) := by
    rw [map_pow, map_pow, hx]
    exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
  rw [Valuation.map_sub_eq_of_lt_left w z_sub_x_ne_zero, map_pow, hx] at h
  exact lt_irrefl _ h

theorem valuation_sum_lower_bound_derivation_wronskian_valuation_bounds_3 {F : Type} [Field F] (w : Valuation F Γ) (x y : F)
    (hx : 1 ≤ w x) (hy : w y < 1) : 1 ≤ w (x + y) := by
  rw [Valuation.map_add_eq_of_lt_left w (lt_of_lt_of_le hy hx)]
  exact hx

theorem valuation_A_near_one_from_eighth_power {F : Type} [Field F] (w : Valuation F Γ) (A : F)
    (h2 : w 2 < 1) (hA : w A = 1) (z_sub_x_ne_zero : w (A ^ 8 - 1) < 1) : w (A - 1) < 1 := by
  by_contra hc
  rw [not_lt] at hc
  have t2 : ∀ k : ℕ, w (-(2 * A ^ k)) < 1 := by
    intro k
    rw [Valuation.map_neg, map_mul, map_pow, hA, one_pow, mul_one]
    exact h2
  have h1 : 1 ≤ w (A + 1) := by
    have := valuation_sum_lower_bound_derivation_wronskian_valuation_bounds_3 w (A - 1) 2 hc h2
    rwa [show A - 1 + 2 = A + 1 by ring] at this
  have h_coeff_eq_9 : 1 ≤ w ((A + 1) ^ 2) := by
    rw [map_pow]
    exact one_le_pow₀ h1
  have hq : 1 ≤ w (A ^ 2 + 1) := by
    have := valuation_sum_lower_bound_derivation_wronskian_valuation_bounds_3 w _ _ h_coeff_eq_9 (t2 1)
    rwa [show (A + 1) ^ 2 + -(2 * A ^ 1) = A ^ 2 + 1 by ring] at this
  have hq' : 1 ≤ w ((A ^ 2 + 1) ^ 2) := by
    rw [map_pow]
    exact one_le_pow₀ hq
  have ho : 1 ≤ w (A ^ 4 + 1) := by
    have := valuation_sum_lower_bound_derivation_wronskian_valuation_bounds_3 w _ _ hq' (t2 2)
    rwa [show (A ^ 2 + 1) ^ 2 + -(2 * A ^ 2) = A ^ 4 + 1 by ring] at this
  have e : A ^ 8 - 1 = (A - 1) * (A + 1) * (A ^ 2 + 1) * (A ^ 4 + 1) := by ring
  rw [e, map_mul, map_mul, map_mul] at z_sub_x_ne_zero
  exact absurd z_sub_x_ne_zero (not_lt.mpr (one_le_mul (one_le_mul (one_le_mul hc h1) hq) ho))

theorem valuation_sum_scaled_bound {F : Type} [Field F] (w : Valuation F Γ) (m e : Γ) (x y : F)
    (hx : w x * m < e) (hy : w y * m < e) : w (x + y) * m < e := by
  rcases le_total (w x) (w y) with h | h
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Valuation.map_add_le w h le_rfl) zero_le) hy
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Valuation.map_add_le w le_rfl h) zero_le) hx


theorem valuation_fin4_derivation_properties {K F : Type} [Field K] [Field F] [Algebra K F] (z_sub_x_ne_zero : (2 : F) ≠ 0)
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (hs : sub_equiv_inductive D c) (h2 : w 2 < 1)
    (hem : term_qmmesj w c < 1) (hpn : def_valuation_family_main_theorem_6 D w c < term_qmmesj w c * pair_sup D w c) (hB1 : term_ajacic w c < term_qmmesj w c ^ 8) :
    w (c 0) = term_qmmesj w c * norm_sup w c ∧ w (c 1) = term_qmmesj w c * norm_sup w c ∧ w (c 2) = norm_sup w c ∧
      w (c 3) = norm_sup w c ∧ w (swap_last_two c 2 / swap_last_two c 3 - 1) < 1 ∧
      w (lam D c) * term_qmmesj w c = pair_sup D w c ∧
      w (D (c 2 / c 3) / (c 2 / c 3)) < term_qmmesj w c ^ 7 * pair_sup D w c := by
  have kernel_nonzero_3 := hs.ne
  have hpos : ∀ i, 0 < w (c i) := fun i =>
    zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (kernel_nonzero_3 i))
  have hle : ∀ i, w (c i) ≤ norm_sup w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have valuation_bound_submodule_2 : 0 < norm_sup w c := lt_of_lt_of_le (hpos 2) (hle 2)
  have hMN : max (w (c 0)) (w (c 1)) = term_qmmesj w c * norm_sup w c := by
    unfold term_qmmesj
    rw [div_mul_cancel₀ _ valuation_bound_submodule_2.ne']
  have m_plus_one_le_exp : max (w (c 0)) (w (c 1)) < norm_sup w c := by
    have h := hem
    unfold term_qmmesj at h
    have := (div_lt_iff₀ valuation_bound_submodule_2).mp h
    rwa [one_mul] at this
  have hbe : w (diff_eighth_powers c) < (term_qmmesj w c * norm_sup w c) ^ 8 := by
    have h := hB1
    unfold term_ajacic at h
    rw [mul_pow]
    exact (div_lt_iff₀ (pow_pos valuation_bound_submodule_2 8)).mp h
  have h_index_one_expand : diff_eighth_powers c = c 2 ^ 8 - c 3 ^ 8 := by
    unfold diff_eighth_powers
    linear_combination hs.eq
  have kronecker_idx_lt : w (diff_eighth_powers c) < norm_sup w c ^ 8 := by
    refine lt_trans hbe (pow_lt_pow_left₀ ?_ zero_le (by norm_num))
    rw [← hMN]
    exact m_plus_one_le_exp
  have h4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  obtain ⟨k, -, hk⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (c i))
  have hk' : norm_sup w c = w (c k) := hk
  have h23 : w (c 2) = norm_sup w c ∧ w (c 3) = norm_sup w c := by
    rcases h4 k with rfl | rfl | rfl | rfl
    · exact absurd hk' (ne_of_gt (lt_of_le_of_lt (le_max_left _ _) m_plus_one_le_exp))
    · exact absurd hk' (ne_of_gt (lt_of_le_of_lt (le_max_right _ _) m_plus_one_le_exp))
    · refine ⟨hk'.symm, valuation_eighth_power_difference w (c 2) (c 3) _ hk'.symm (hle 3) ?_⟩
      rw [← h_index_one_expand]
      exact kronecker_idx_lt
    · refine ⟨valuation_eighth_power_difference w (c 3) (c 2) _ hk'.symm (hle 2) ?_, hk'.symm⟩
      rw [Valuation.map_sub_swap, ← h_index_one_expand]
      exact kronecker_idx_lt
  have height_zero_one_bound : w (c 0) = term_qmmesj w c * norm_sup w c ∧ w (c 1) = term_qmmesj w c * norm_sup w c := by
    have hb' : w (c 0 ^ 8 - c 1 ^ 8) < (term_qmmesj w c * norm_sup w c) ^ 8 := hbe
    rcases le_total (w (c 0)) (w (c 1)) with h | h
    · have e1 : w (c 1) = term_qmmesj w c * norm_sup w c := by rw [← hMN, max_eq_right h]
      refine ⟨valuation_eighth_power_difference w (c 1) (c 0)                        _ e1 (by rw [← e1]; exact h) ?_, e1⟩
      rw [Valuation.map_sub_swap]
      exact hb'
    · have e0 : w (c 0) = term_qmmesj w c * norm_sup w c := by rw [← hMN, max_eq_left h]
      exact ⟨e0, valuation_eighth_power_difference w (c 0) (c                        1) _ e0 (by rw [← e0]; exact h) hb'⟩
  have omega1_relation : 0 < term_qmmesj w c * norm_sup w c := by
    rw [← height_zero_one_bound.1]
    exact hpos 0
  have hA : w (swap_last_two c 2 / swap_last_two c 3 - 1) < 1 := by
    have hac : swap_last_two c 2 / swap_last_two c 3 = c 0 / c 1 := rfl
    rw [hac]
    apply valuation_A_near_one_from_eighth_power w _ h2
    · rw [map_div₀, height_zero_one_bound.1, height_zero_one_bound.2, div_self omega1_relation.ne']
    · have opaque_ten_hypothesis_implication_chain : (c 0 / c 1) ^ 8 - 1 = diff_eighth_powers c / c 1 ^ 8 := by
        unfold diff_eighth_powers
        have := kernel_nonzero_3 1
        field_simp
      rw [opaque_ten_hypothesis_implication_chain, map_div₀, map_pow, height_zero_one_bound.2, div_lt_iff₀ (pow_pos omega1_relation 8), one_mul]
      exact hbe
  have intertwining_structured_decomposition_partition_3 : ∀ i j, pairwise_wronskian D c i j = c i * c j * (D (c j) / c j - D (c i) / c i) := by
    intro i j
    have := kernel_nonzero_3 i
    have := kernel_nonzero_3 j
    unfold pairwise_wronskian
    field_simp
  have is_homogeneous : lam D c = D (c 1) / c 1 - D (c 3) / c 3 := by
    unfold lam
    rw [intertwining_structured_decomposition_partition_3]
    have := kernel_nonzero_3 1
    have := kernel_nonzero_3 3
    field_simp
  have h_mu_bound_2 : D (c 2 / c 3) / (c 2 / c 3) = D (c 2) / c 2 - D (c 3) / c 3 := by
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    have := kernel_nonzero_3 2
    have := kernel_nonzero_3 3
    field_simp
  have h_m_bound : (8 : F) ≠ 0 := by
    have e : (8 : F) = 2 * 2 * 2 := by norm_num
    rw [e]
    exact mul_ne_zero (mul_ne_zero z_sub_x_ne_zero z_sub_x_ne_zero) z_sub_x_ne_zero
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ∀ i, c i ^ 8 * (D (c i) / c i) = c i ^ 7 * D (c i) := by
    intro i
    have := kernel_nonzero_3 i
    field_simp
  have hI : c 0 ^ 8 * (D (c 0) / c 0) + c 3 ^ 8 * (D (c 3) / c 3) =
      c 1 ^ 8 * (D (c 1) / c 1) + c 2 ^ 8 * (D (c 2) / c 2) := by
    have hD := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hD
    norm_num at hD
    rw [nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat]
    apply mul_left_cancel₀ h_m_bound
    linear_combination hD
  have hI2 : c 2 ^ 8 * (D (c 2 / c 3) / (c 2 / c 3)) =
      c 0 ^ 8 * (D (c 0) / c 0 - D (c 1) / c 1) + diff_eighth_powers c * lam D c := by
    rw [h_mu_bound_2, is_homogeneous]
    unfold diff_eighth_powers
    linear_combination (-1 : F) * hI + (D (c 3) / c 3) * hs.eq
  obtain ⟨norm_inv_two_complex_le_one, hc3⟩ := h23
  obtain ⟨hc0, hc1⟩ := height_zero_one_bound
  have hN2 : 0 < norm_sup w c ^ 2 := pow_pos valuation_bound_submodule_2 2
  have hm0 : 0 < term_qmmesj w c := by
    refine zero_lt_iff.mpr (fun h0 => ?_)
    rw [h0, zero_mul] at omega1_relation
    exact lt_irrefl _ omega1_relation
  have hS : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D c q.1 q.2)) =
      pair_sup D w c * norm_sup w c ^ 2 := by
    unfold pair_sup
    rw [div_mul_cancel₀ _ hN2.ne']
  have linear_comb_bound_2 : ∀ i j, w (pairwise_wronskian D c i j) ≤ pair_sup D w c * norm_sup w c ^ 2 := fun i j => by
    rw [← hS]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D c q.1 q.2)) (Finset.mem_univ (i, j))
  have h_norm_pos : w (lam D c) * term_qmmesj w c * norm_sup w c ^ 2 = w (pairwise_wronskian D c 3 1) := by
    rw [intertwining_structured_decomposition_partition_3, map_mul, map_mul, hc3, hc1, ← is_homogeneous, sq]
    ac_rfl
  have h_support_finite : w (lam D c) * term_qmmesj w c ≤ pair_sup D w c := by
    have := linear_comb_bound_2 3 1
    rw [← h_norm_pos, mul_le_mul_iff_left₀ hN2] at this
    exact this
  have l_pos : 0 < w (lam D c) := by
    refine zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr ?_)
    unfold lam
    exact div_ne_zero (hs.coprime_quadruple_derivative_nonzero 3 1 (by decide)) (mul_ne_zero (kernel_nonzero_3 1) (kernel_nonzero_3 3))
  have norm_sq_eq_x : w (D (c 0) / c 0 - D (c 1) / c 1) * term_qmmesj w c < pair_sup D w c := by
    have h := hpn
    unfold def_valuation_family_main_theorem_6 at h
    rw [div_lt_iff₀ hN2, intertwining_structured_decomposition_partition_3, map_mul, map_mul, hc0, hc1, Valuation.map_sub_swap] at h
    have e1 : term_qmmesj w c * norm_sup w c * (term_qmmesj w c * norm_sup w c) * w (D (c 0) / c 0 - D (c 1) / c 1) =
        (w (D (c 0) / c 0 - D (c 1) / c 1) * term_qmmesj w c) * (term_qmmesj w c * norm_sup w c ^ 2) := by
      rw [sq]
      ac_rfl
    have e2 : term_qmmesj w c * pair_sup D w c * norm_sup w c ^ 2 = pair_sup D w c * (term_qmmesj w c * norm_sup w c ^ 2) := by ac_rfl
    rw [e1, e2, mul_lt_mul_iff_left₀ (mul_pos hm0 hN2)] at h
    exact h
  have h_p_ge_eight : ∀ x : Γ, x ^ 8 = x * x ^ 7 := fun x => pow_succ' x 7
  have poly_range_bound_2 : w (D (c 2 / c 3) / (c 2 / c 3)) < term_qmmesj w c ^ 7 * pair_sup D w c := by
    have T1 : w (c 0 ^ 8 * (D (c 0) / c 0 - D (c 1) / c 1)) <
        term_qmmesj w c ^ 7 * pair_sup D w c * norm_sup w c ^ 8 := by
      rw [map_mul, map_pow, hc0]
      have e1 : (term_qmmesj w c * norm_sup w c) ^ 8 * w (D (c 0) / c 0 - D (c 1) / c 1) =
          (w (D (c 0) / c 0 - D (c 1) / c 1) * term_qmmesj w c) * (term_qmmesj w c ^ 7 * norm_sup w c ^ 8) := by
        rw [mul_pow, h_p_ge_eight (term_qmmesj w c)]
        simp only [mul_comm, mul_left_comm, mul_assoc]
      have e2 : term_qmmesj w c ^ 7 * pair_sup D w c * norm_sup w c ^ 8 =
          pair_sup D w c * (term_qmmesj w c ^ 7 * norm_sup w c ^ 8) := by ac_rfl
      rw [e1, e2]
      exact mul_lt_mul_of_pos_right norm_sq_eq_x (mul_pos (pow_pos hm0 7) (pow_pos valuation_bound_submodule_2 8))
    have iterated_tower_bounds : w (diff_eighth_powers c * lam D c) < term_qmmesj w c ^ 7 * pair_sup D w c * norm_sup w c ^ 8 := by
      rw [map_mul]
      calc w (diff_eighth_powers c) * w (lam D c) < (term_qmmesj w c * norm_sup w c) ^ 8 * w (lam D c) :=
            mul_lt_mul_of_pos_right hbe l_pos
        _ = (w (lam D c) * term_qmmesj w c) * (term_qmmesj w c ^ 7 * norm_sup w c ^ 8) := by
            rw [mul_pow, h_p_ge_eight (term_qmmesj w c)]
            simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ pair_sup D w c * (term_qmmesj w c ^ 7 * norm_sup w c ^ 8) := mul_le_mul_of_nonneg_right h_support_finite zero_le
        _ = term_qmmesj w c ^ 7 * pair_sup D w c * norm_sup w c ^ 8 := by ac_rfl
    have h := Valuation.map_add_lt w T1 iterated_tower_bounds
    rw [← hI2, map_mul, map_pow, norm_inv_two_complex_le_one] at h
    have ratio_bilinear_derivation_difference : term_qmmesj w c ^ 7 * pair_sup D w c * norm_sup w c ^ 8 = norm_sup w c ^ 8 * (term_qmmesj w c ^ 7 * pair_sup D w c) := by
      ac_rfl
    rw [ratio_bilinear_derivation_difference, mul_lt_mul_iff_right₀ (pow_pos valuation_bound_submodule_2 8)] at h
    exact h
  have hla : w (lam D c) * term_qmmesj w c = pair_sup D w c := by
    refine le_antisymm h_support_finite (not_lt.mp fun hlt => ?_)
    have he0 : 0 < pair_sup D w c := lt_of_le_of_lt zero_le hlt
    have mu_eq_one : w (D (c 2 / c 3) / (c 2 / c 3)) < pair_sup D w c :=
      lt_of_lt_of_le poly_range_bound_2 (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hem.le))
    have hrep : ∀ i, ∃ x, D (c i) / c i = D (c 3) / c 3 + x ∧ w x * term_qmmesj w c < pair_sup D w c := by
      intro i
      rcases h4 i with rfl | rfl | rfl | rfl
      · refine ⟨lam D c + (D (c 0) / c 0 - D (c 1) / c 1), by rw [is_homogeneous]; ring, ?_⟩
        exact valuation_sum_scaled_bound w _ _ _ _ hlt norm_sq_eq_x
      · exact ⟨lam D c, by rw [is_homogeneous]; ring, hlt⟩
      · refine ⟨D (c 2 / c 3) / (c 2 / c 3), by rw [h_mu_bound_2]; ring, ?_⟩
        exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le hem.le) mu_eq_one
      · refine ⟨0, by ring, ?_⟩
        rw [map_zero, zero_mul]
        exact he0
    have hd : ∀ i j, w (D (c j) / c j - D (c i) / c i) * term_qmmesj w c < pair_sup D w c := by
      intro i j
      obtain ⟨x, hx, hxw⟩ := hrep i
      obtain ⟨y, hy, hyw⟩ := hrep j
      rw [hx, hy, show D (c 3) / c 3 + y - (D (c 3) / c 3 + x) = y + -x by ring]
      exact valuation_sum_scaled_bound w _ _ _ _ hyw (by rwa [Valuation.map_neg])
    have hA1 : ∀ i j, (i = 0 ∨ i = 1) → w (pairwise_wronskian D c i j) < pair_sup D w c * norm_sup w c ^ 2 := by
      intro i j hi
      have hci : w (c i) = term_qmmesj w c * norm_sup w c := by
        rcases hi with rfl | rfl <;> assumption
      rw [intertwining_structured_decomposition_partition_3, map_mul, map_mul, hci]
      calc term_qmmesj w c * norm_sup w c * w (c j) * w (D (c j) / c j - D (c i) / c i)
          ≤ term_qmmesj w c * norm_sup w c * norm_sup w c * w (D (c j) / c j - D (c i) / c i) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hle j) zero_le) zero_le
        _ = (w (D (c j) / c j - D (c i) / c i) * term_qmmesj w c) * norm_sup w c ^ 2 := by
            rw [sq]
            ac_rfl
        _ < pair_sup D w c * norm_sup w c ^ 2 := mul_lt_mul_of_pos_right (hd i j) hN2
    have theta_series_eq : ∀ i j, w (pairwise_wronskian D c i j) = w (pairwise_wronskian D c j i) := by
      intro i j
      rw [show pairwise_wronskian D c i j = -pairwise_wronskian D c j i by unfold pairwise_wronskian; ring, Valuation.map_neg]
    have sub_le_2 : w (pairwise_wronskian D c 2 3) < pair_sup D w c * norm_sup w c ^ 2 := by
      rw [intertwining_structured_decomposition_partition_3, map_mul, map_mul, norm_inv_two_complex_le_one, hc3, Valuation.map_sub_swap, ← h_mu_bound_2]
      have bounded_rational_projection_from_linear_map : norm_sup w c * norm_sup w c * w (D (c 2 / c 3) / (c 2 / c 3)) =
          w (D (c 2 / c 3) / (c 2 / c 3)) * norm_sup w c ^ 2 := by
        rw [sq]
        ac_rfl
      rw [bounded_rational_projection_from_linear_map]
      exact mul_lt_mul_of_pos_right mu_eq_one hN2
    have hz : ∀ i, w (pairwise_wronskian D c i i) < pair_sup D w c * norm_sup w c ^ 2 := by
      intro i
      rw [show pairwise_wronskian D c i i = 0 by unfold pairwise_wronskian; ring, map_zero]
      exact mul_pos he0 hN2
    have key : ∀ q ∈ (Finset.univ : Finset (Fin 4 × Fin 4)),
        w (pairwise_wronskian D c q.1 q.2) < pair_sup D w c * norm_sup w c ^ 2 := by
      rintro ⟨i, j⟩ -
      show w (pairwise_wronskian D c i j) < _
      rcases h4 i with rfl | rfl | rfl | rfl
      · exact hA1 0 j (Or.inl rfl)
      · exact hA1 1 j (Or.inr rfl)
      · rcases h4 j with rfl | rfl | rfl | rfl
        · rw [theta_series_eq]
          exact hA1 0 2 (Or.inl rfl)
        · rw [theta_series_eq]
          exact hA1 1 2 (Or.inr rfl)
        · exact hz 2
        · exact sub_le_2
      · rcases h4 j with rfl | rfl | rfl | rfl
        · rw [theta_series_eq]
          exact hA1 0 3 (Or.inl rfl)
        · rw [theta_series_eq]
          exact hA1 1 3 (Or.inr rfl)
        · rw [theta_series_eq]
          exact sub_le_2
        · exact hz 3
    have h_max_lt := (Finset.sup_lt_iff (lt_of_le_of_lt bot_le (mul_pos he0 hN2))).mpr key
    rw [hS] at h_max_lt
    exact lt_irrefl _ h_max_lt
  exact ⟨hc0, hc1, norm_inv_two_complex_le_one, hc3, hA, hla, poly_range_bound_2⟩

theorem lam_of_frobenius_negation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) : lam D (swap_last_two c) = -lam D c := by
  have h1 : swap_last_two c 1 = c 3 := rfl
  have h3 : swap_last_two c 3 = c 1 := rfl
  simp only [lam, pairwise_wronskian, h1, h3]
  ring

theorem square_le_iff_le {x y : Γ} : x ^ 2 ≤ y ^ 2 ↔ x ≤ y :=
  pow_le_pow_iff_left₀ (zero_le ..) (zero_le ..) two_ne_zero

theorem square_lt_iff_lt {x y : Γ} : x ^ 2 < y ^ 2 ↔ x < y := by
  simp only [lt_iff_not_ge, square_le_iff_le]

theorem valuation_eighth_power_inequality {F : Type} [Field F] (w : Valuation F Γ) (A : F)
    (h : w 4 < w (A ^ 8 - 1)) : w 2 < w (A ^ 4 - 1) ∧ w (A ^ 8 - 1) = w (A ^ 4 - 1) ^ 2 := by
  have opaque_ten_hypothesis_implication_chain : A ^ 8 - 1 = (A ^ 4 - 1) * ((A ^ 4 - 1) + 2) := by ring
  have bounded_rational_projection_from_linear_map : (4 : F) = 2 * 2 := by norm_num
  have hd : w 2 < w (A ^ 4 - 1) := by
    by_contra hle
    replace hle := not_lt.mp hle
    have h1 : w ((A ^ 4 - 1) + 2) ≤ w 2 := w.map_add_le hle le_rfl
    have h2 : w (A ^ 8 - 1) ≤ w 4 := by
      rw [opaque_ten_hypothesis_implication_chain, map_mul, bounded_rational_projection_from_linear_map, map_mul]
      exact mul_le_mul' hle h1
    exact absurd h (not_lt.mpr h2)
  refine ⟨hd, ?_⟩
  rw [opaque_ten_hypothesis_implication_chain, map_mul, w.map_add_eq_of_lt_left hd, sq]


theorem main_valuation_bound_conclusion_derivation_wronskian_valuation_bounds_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ) (hs : sub_equiv_inductive D c)
    (h2 : w 2 < 1) (hem : term_qmmesj w c < 1) (hc0 : w (c 0) = term_qmmesj w c * norm_sup w c)
    (hc1 : w (c 1) = term_qmmesj w c * norm_sup w c) (norm_inv_two_complex_le_one : w (c 2) = norm_sup w c) (hc3 : w (c 3) = norm_sup w c)
    (hA : w (swap_last_two c 2 / swap_last_two c 3 - 1) < 1) (hla : w (lam D c) * term_qmmesj w c = pair_sup D w c)
    (h_mu_bound_2 : w (D (c 2 / c 3) / (c 2 / c 3)) < term_qmmesj w c ^ 7 * pair_sup D w c)
    (hpos : term_hjnnub D w c = X ^ 2) (hlt : w 4 * term_qmmesj w c ^ 8 < term_ajacic w c)
    (etale_lifting_3 : w (def_valuation_family_main_theorem_3 D δ c) ^ 2 < X ^ 2)
    (hcc : w (def_valuation_family_main_theorem_3 D δ (swap_last_two c) - def_valuation_family_main_theorem_3 D δ c) ≤ w 2 * max (w (def_valuation_family_main_theorem_2 D c))
      (w (diff_eighth_powers c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (diff_eighth_powers c / c 3 ^ 8) / (diff_eighth_powers c / c 3 ^ 8)) -
        8 * def_valuation_family_main_theorem_2 D c))) :
    w 2 < w ((swap_last_two c 2 / swap_last_two c 3) ^ 4 - 1) ∧
      X = (pair_sup D w c * term_qmmesj w c) ^ 2 * w ((swap_last_two c 2 / swap_last_two c 3) ^ 4 - 1) ∧
      w (def_valuation_family_main_theorem_3 D δ (swap_last_two c)) < w ((swap_last_two c 3 / swap_last_two c 1) ^ 4 * lam D (swap_last_two c) ^ 2) *
        w ((swap_last_two c 2 / swap_last_two c 3) ^ 4 - 1) := by
  have kernel_nonzero_3 := hs.ne
  have h_c0_ne_zero := kernel_nonzero_3 0
  have h_geom_decay_ne_zero := kernel_nonzero_3 1
  have h_c_sq_bound_2 := kernel_nonzero_3 2
  have h_deriv_bound := kernel_nonzero_3 3
  have e2 : swap_last_two c 2 = c 0 := rfl
  have ratio_bilinear_derivation_difference : swap_last_two c 3 = c 1 := rfl
  have e1 : swap_last_two c 1 = c 3 := rfl
  rw [e2, ratio_bilinear_derivation_difference] at hA
  rw [e2, ratio_bilinear_derivation_difference, e1, lam_of_frobenius_negation]
  have hnA : norm_sup w c ≠ 0 := by rw [← hc3]; exact (Valuation.ne_zero_iff w).mpr h_deriv_bound
  have h_pow_ne_zero_3 : term_qmmesj w c ≠ 0 := by
    intro h
    apply (Valuation.ne_zero_iff w).mpr h_geom_decay_ne_zero
    rw [hc1, h, zero_mul]
  have hr1_witness : 0 < term_qmmesj w c := lt_of_le_of_ne (zero_le ..) (Ne.symm h_pow_ne_zero_3)
  have delta_index_eq_3 : w (c 1 / c 3) = term_qmmesj w c := by
    rw [map_div₀, hc1, hc3, mul_div_cancel_right₀ _ hnA]
  have kronecker_delta_eq_one_5 : w (c 3 / c 1) * term_qmmesj w c = 1 := by
    rw [← delta_index_eq_3, ← map_mul, div_mul_div_comm, mul_comm (c 3) (c 1),
      div_self (mul_ne_zero h_geom_decay_ne_zero h_deriv_bound), map_one]
  have hwB : w (c 2 / c 3) = 1 := by rw [map_div₀, norm_inv_two_complex_le_one, hc3, div_self hnA]
  have hbe : diff_eighth_powers c = c 1 ^ 8 * ((c 0 / c 1) ^ 8 - 1) := by
    rw [diff_eighth_powers, div_pow, mul_sub, mul_div_cancel₀ _ (pow_ne_zero 8 h_geom_decay_ne_zero), mul_one]
  have hnb : term_ajacic w c = term_qmmesj w c ^ 8 * w ((c 0 / c 1) ^ 8 - 1) := by
    rw [term_ajacic, hbe, map_mul, map_pow, hc1, mul_pow, mul_right_comm,
      mul_div_cancel_right₀ _ (pow_ne_zero 8 hnA)]
  have z_sub_x_ne_zero : w 4 < w ((c 0 / c 1) ^ 8 - 1) := by
    by_contra hle
    replace hle := not_lt.mp hle
    have h := mul_le_mul_right hle (term_qmmesj w c ^ 8)
    rw [← hnb, mul_comm] at h
    exact absurd hlt (not_lt.mpr h)
  obtain ⟨hd, hsq⟩ := valuation_eighth_power_inequality w (c 0 / c 1) z_sub_x_ne_zero
  have moller_column_decomposition : w ((c 0 / c 1) ^ 4 - 1) < 1 := by
    have hA1 : w (c 0 / c 1) ≤ 1 := by
      have e : c 0 / c 1 = (c 0 / c 1 - 1) + 1 := by ring
      rw [e]
      exact w.map_add_le hA.le (le_of_eq w.map_one)
    have hP : w ((c 0 / c 1) ^ 3 + (c 0 / c 1) ^ 2 + c 0 / c 1 + 1) ≤ 1 := by
      refine w.map_add_le (w.map_add_le (w.map_add_le ?_ ?_) hA1) (le_of_eq w.map_one) <;>
        rw [map_pow] <;> exact pow_le_one' hA1 _
    have e : (c 0 / c 1) ^ 4 - 1 =
        (c 0 / c 1 - 1) * ((c 0 / c 1) ^ 3 + (c 0 / c 1) ^ 2 + c 0 / c 1 + 1) := by ring
    rw [e, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hP) hA
  have h_lam_nonneg : lam D c ≠ 0 := by
    simp only [lam]
    exact div_ne_zero (hs.coprime_quadruple_derivative_nonzero 3 1 (by decide)) (mul_ne_zero h_geom_decay_ne_zero h_deriv_bound)
  have hwl : 0 < w (lam D c) := (Valuation.pos_iff w).mpr h_lam_nonneg
  have hep : pair_sup D w c = w (lam D c) * term_qmmesj w c := hla.symm
  have hX : X = (pair_sup D w c * term_qmmesj w c) ^ 2 * w ((c 0 / c 1) ^ 4 - 1) := by
    have hnab_bound : term_ajacic w c ≠ 0 := ne_of_gt (lt_of_le_of_lt (zero_le ..) hlt)
    have hP : term_hjnnub D w c = ((pair_sup D w c * term_qmmesj w c) ^ 2 * w ((c 0 / c 1) ^ 4 - 1)) ^ 2 := by
      rw [term_hjnnub, max_eq_left hlt.le, div_eq_iff (mul_ne_zero (pow_ne_zero 4 h_pow_ne_zero_3) hnab_bound), hnb,
        hsq]
      simp only [pow_succ, pow_zero, one_mul, mul_pow]
      ac_rfl
    rw [hP] at hpos
    exact le_antisymm (square_le_iff_le.mp hpos.ge) (square_le_iff_le.mp hpos.le)
  have moller_character_formula : 0 < w ((c 0 / c 1) ^ 4 - 1) := lt_of_le_of_lt (zero_le ..) hd
  have morphism_evaluation_at_points : 0 < w (lam D c) ^ 2 * term_qmmesj w c ^ 4 := mul_pos (pow_pos hwl 2) (pow_pos hr1_witness 4)
  have hXZ : X = w ((c 0 / c 1) ^ 4 - 1) * (w (lam D c) ^ 2 * term_qmmesj w c ^ 4) := by
    rw [hX, hep]
    simp only [pow_succ, pow_zero, one_mul, mul_pow]
    ac_rfl
  have h_log_height_nonneg_3 : 0 < X := by rw [hXZ]; exact mul_pos moller_character_formula morphism_evaluation_at_points
  refine ⟨hd, hX, ?_⟩
  have hR : w ((c 1 / c 3) ^ 4 * (-lam D c) ^ 2) * w ((c 0 / c 1) ^ 4 - 1) = X := by
    rw [hXZ, map_mul, map_pow, map_pow, Valuation.map_neg, delta_index_eq_3]
    simp only [pow_succ, pow_zero, one_mul, mul_pow]
    ac_rfl
  rw [hR]
  have hE : w (def_valuation_family_main_theorem_3 D δ c) < X := square_lt_iff_lt.mp etale_lifting_3
  have hdiff : w (def_valuation_family_main_theorem_3 D δ (swap_last_two c) - def_valuation_family_main_theorem_3 D δ c) < X := by
    by_cases h_pow_le_pow_6 : (2 : F) = 0
    · have exists_lift_with_decomposition : w 2 = 0 := by rw [h_pow_le_pow_6, map_zero]
      rw [exists_lift_with_decomposition, zero_mul] at hcc
      exact lt_of_le_of_lt hcc h_log_height_nonneg_3
    have h_cubic_bound_6 : w 8 < w ((c 0 / c 1) ^ 4 - 1) := by
      have e : (8 : F) = 2 ^ 3 := by norm_num
      rw [e, map_pow, pow_succ']
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (pow_le_one' h2.le _)) hd
    have j_inv_cubed_eq : w 8 ≤ 1 := (h_cubic_bound_6.trans moller_column_decomposition).le
    have h_and_x4_coprime : w 2 * w (def_valuation_family_main_theorem_2 D c) < X := by
      have e : 2 * def_valuation_family_main_theorem_2 D c = lam D c ^ 2 * (c 1 / c 3) ^ 4 * ((c 0 / c 1) ^ 8 - 1) := by
        rw [def_valuation_family_main_theorem_2, diff_eighth_powers]
        field_simp
      rw [← map_mul, e, map_mul, map_mul, map_pow, map_pow, delta_index_eq_3, hsq]
      have e' : w (lam D c) ^ 2 * term_qmmesj w c ^ 4 * w ((c 0 / c 1) ^ 4 - 1) ^ 2 =
          X * w ((c 0 / c 1) ^ 4 - 1) := by
        rw [hXZ]
        simp only [pow_succ, pow_zero, one_mul, mul_pow]
        ac_rfl
      rw [e']
      exact mul_lt_of_lt_one_right h_log_height_nonneg_3 moller_column_decomposition
    have h_index_one_expand : diff_eighth_powers c = c 2 ^ 8 - c 3 ^ 8 := by rw [diff_eighth_powers]; linear_combination hs.eq
    have wronskian_valuation_bounds_2 : c 2 ^ 8 - c 3 ^ 8 ≠ 0 := h_index_one_expand ▸ sub_ne_zero.mpr hs.off.1
    have hG : diff_eighth_powers c / c 3 ^ 8 = (c 2 / c 3) ^ 8 - 1 := by
      rw [h_index_one_expand, div_pow, sub_div, div_self (pow_ne_zero 8 h_deriv_bound)]
    have h_min_spec : (c 2 / c 3) ^ 8 - 1 ≠ 0 := by
      rw [← hG]
      exact div_ne_zero (sub_ne_zero.mpr hs.off.1) (pow_ne_zero 8 h_deriv_bound)
    have h_remaining_6 : D ((c 2 / c 3) ^ 8 - 1) = 8 * (c 2 / c 3) ^ 7 * D (c 2 / c 3) := by
      rw [map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero, sub_zero, nsmul_eq_mul,
        smul_eq_mul]
      norm_num
      ring
    have hT : w 2 * w (diff_eighth_powers c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
        (D (diff_eighth_powers c / c 3 ^ 8) / (diff_eighth_powers c / c 3 ^ 8))) < X := by
      have h_b_e_scaling : diff_eighth_powers c = c 3 ^ 8 * ((c 2 / c 3) ^ 8 - 1) := by
        rw [← hG, mul_div_cancel₀ _ (pow_ne_zero 8 h_deriv_bound)]
      have e : 2 * (diff_eighth_powers c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
          (D (diff_eighth_powers c / c 3 ^ 8) / (diff_eighth_powers c / c 3 ^ 8))) =
          8 * lam D c * (c 3 / c 1) ^ 4 * (c 2 / c 3) ^ 8 * (D (c 2 / c 3) / (c 2 / c 3)) := by
        rw [hG, h_remaining_6, h_b_e_scaling]
        field_simp
      rw [← map_mul, e, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, hwB, one_pow,
        mul_one]
      calc w 8 * w (lam D c) * w (c 3 / c 1) ^ 4 * w (D (c 2 / c 3) / (c 2 / c 3))
          ≤ w 8 * w (lam D c) * w (c 3 / c 1) ^ 4 * (term_qmmesj w c ^ 7 * pair_sup D w c) :=
            mul_le_mul_right h_mu_bound_2.le _
        _ = w 8 * (w (lam D c) ^ 2 * term_qmmesj w c ^ 4) * (w (c 3 / c 1) * term_qmmesj w c) ^ 4 := by
            rw [hep]
            simp only [pow_succ, pow_zero, one_mul, mul_pow]
            ac_rfl
        _ = w 8 * (w (lam D c) ^ 2 * term_qmmesj w c ^ 4) := by rw [kronecker_delta_eq_one_5, one_pow, mul_one]
        _ < w ((c 0 / c 1) ^ 4 - 1) * (w (lam D c) ^ 2 * term_qmmesj w c ^ 4) :=
            mul_lt_mul_of_pos_right h_cubic_bound_6 morphism_evaluation_at_points
        _ = X := hXZ.symm
    have cast_expansion_eq : w (diff_eighth_powers c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
        (D (diff_eighth_powers c / c 3 ^ 8) / (diff_eighth_powers c / c 3 ^ 8)) - 8 * def_valuation_family_main_theorem_2 D c) ≤
        max (w (diff_eighth_powers c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
          (D (diff_eighth_powers c / c 3 ^ 8) / (diff_eighth_powers c / c 3 ^ 8)))) (w (def_valuation_family_main_theorem_2 D c)) := by
      refine (Valuation.map_sub w _ _).trans (max_le_max le_rfl ?_)
      rw [map_mul]
      exact mul_le_of_le_one_left' j_inv_cubed_eq
    calc w (def_valuation_family_main_theorem_3 D δ (swap_last_two c) - def_valuation_family_main_theorem_3 D δ c)
        ≤ w 2 * max (w (def_valuation_family_main_theorem_2 D c)) (w (diff_eighth_powers c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
          (D (diff_eighth_powers c / c 3 ^ 8) / (diff_eighth_powers c / c 3 ^ 8)) - 8 * def_valuation_family_main_theorem_2 D c)) := hcc
      _ ≤ w 2 * max (w (def_valuation_family_main_theorem_2 D c)) (w (diff_eighth_powers c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
          (D (diff_eighth_powers c / c 3 ^ 8) / (diff_eighth_powers c / c 3 ^ 8)))) :=
          mul_le_mul_right (max_le (le_max_left _ _)
            (cast_expansion_eq.trans (max_le (le_max_right _ _) (le_max_left _ _)))) _
      _ < X := by
          rcases max_choice (w (def_valuation_family_main_theorem_2 D c)) (w (diff_eighth_powers c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
            (D (diff_eighth_powers c / c 3 ^ 8) / (diff_eighth_powers c / c 3 ^ 8)))) with hm | hm <;> rw [hm]
          exacts [h_and_x4_coprime, hT]
  have e : def_valuation_family_main_theorem_3 D δ (swap_last_two c) = def_valuation_family_main_theorem_3 D δ c + (def_valuation_family_main_theorem_3 D δ (swap_last_two c) - def_valuation_family_main_theorem_3 D δ c) := by ring
  rw [e]
  exact lt_of_le_of_lt (w.map_add _ _) (max_lt hE hdiff)

theorem valuation_arithmetic_bound_derivation_wronskian_valuation_bounds_3 (n e p q d t z : Γ) (hn : n ≠ 0) (he : e ≠ 0) (hp : p ≠ 0)
    (he1 : e < 1) (hd : t < d)
    (implies_euclidean_plane : z ^ 2 ≤ max (t * (e ^ 2 * p ^ 2 * d) * n ^ 6) (e * p * n ^ 4 * q))
    (fourier_parity : p * n ^ 11 * q ≤ max (max (t * (e ^ 2 * p ^ 2 * d) * n ^ 13) (e ^ 7 * n ^ 7 * z ^ 2))
      (e ^ 9 * p ^ 2 * d ^ 2 * n ^ 13)) :
    z < e * p * d * n ^ 3 := by
  by_contra hc
  rw [not_lt] at hc
  have moller_character_formula : d ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hd)
  have hM : 0 < e ^ 2 * p ^ 2 * d * n ^ 6 := zero_lt_iff.mpr (by simp [he, hp, moller_character_formula, hn])
  have hG : 0 < e * p * d * n ^ 3 := zero_lt_iff.mpr (by simp [he, hp, moller_character_formula, hn])
  have term_ssveny : (e * p * d * n ^ 3) ^ 2 = d * (e ^ 2 * p ^ 2 * d * n ^ 6) := by
    simp only [mul_pow, ← pow_mul]
    simp only [pow_succ, pow_zero, one_mul]
    ac_rfl
  have ha : t * (e ^ 2 * p ^ 2 * d) * n ^ 6 < (e * p * d * n ^ 3) ^ 2 := by
    rw [term_ssveny, mul_assoc t]
    exact (mul_lt_mul_iff_left₀ hM).mpr hd
  have hz2 : (e * p * d * n ^ 3) ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ zero_le hc 2
  have norm_nonneg_z : 0 < z ^ 2 := lt_of_lt_of_le (pow_pos hG 2) hz2
  have filtration_bound : 0 < n ^ 7 := pow_pos (zero_lt_iff.mpr hn) 7
  have hq : z ^ 2 ≤ e * p * n ^ 4 * q := by
    rcases le_max_iff.mp implies_euclidean_plane with h | h
    · exact absurd (lt_of_le_of_lt h (lt_of_lt_of_le ha hz2)) (lt_irrefl _)
    · exact h
  have ideal_restriction_norm_bound : z ^ 2 * n ^ 7 ≤ e * (p * n ^ 11 * q) := by
    calc z ^ 2 * n ^ 7 ≤ e * p * n ^ 4 * q * n ^ 7 := by gcongr
      _ = e * (p * n ^ 11 * q) := by
        simp only [pow_succ, pow_zero, one_mul]
        ac_rfl
  have bound_monotone_exponent : e * (p * n ^ 11 * q) < z ^ 2 * n ^ 7 := by
    rcases le_max_iff.mp fourier_parity with h | h
    · rcases le_max_iff.mp h with h | h
      · calc e * (p * n ^ 11 * q) ≤ e * (t * (e ^ 2 * p ^ 2 * d) * n ^ 13) := by gcongr
          _ ≤ t * (e ^ 2 * p ^ 2 * d) * n ^ 13 := mul_le_of_le_one_left' he1.le
          _ = t * (e ^ 2 * p ^ 2 * d) * n ^ 6 * n ^ 7 := by rw [mul_assoc _ (n ^ 6), ← pow_add]
          _ < z ^ 2 * n ^ 7 := (mul_lt_mul_iff_left₀ filtration_bound).mpr (lt_of_lt_of_le ha hz2)
      · calc e * (p * n ^ 11 * q) ≤ e * (e ^ 7 * n ^ 7 * z ^ 2) := by gcongr
          _ = e ^ 8 * (z ^ 2 * n ^ 7) := by
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
          _ < z ^ 2 * n ^ 7 :=
            mul_lt_of_lt_one_left (mul_pos norm_nonneg_z filtration_bound) (pow_lt_one₀ zero_le he1 (by norm_num))
    · calc e * (p * n ^ 11 * q) ≤ e * (e ^ 9 * p ^ 2 * d ^ 2 * n ^ 13) := by gcongr
        _ = e ^ 8 * ((e * p * d * n ^ 3) ^ 2 * n ^ 7) := by
          simp only [mul_pow, ← pow_mul]
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
        _ < (e * p * d * n ^ 3) ^ 2 * n ^ 7 :=
          mul_lt_of_lt_one_left (mul_pos (pow_pos hG 2) filtration_bound)
            (pow_lt_one₀ zero_le he1 (by norm_num))
        _ ≤ z ^ 2 * n ^ 7 := by gcongr
  exact absurd (lt_of_le_of_lt ideal_restriction_norm_bound bound_monotone_exponent) (lt_irrefl _)

theorem shift_index_derivation_wronskian_valuation_bounds_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    scaled_cross_difference D δ (swap_last_two c) 0 = scaled_cross_difference D δ c 2 := by
  unfold scaled_cross_difference three_by_three_determinant_minor
  congr 1
  simp [Matrix.det_fin_three, swap_last_two, Fin.succAbove]
  ring

theorem valuation_upper_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ) (hs : sub_equiv_inductive D c)
    (h2 : w 2 < 1) (hem : term_qmmesj w c < 1) (hc0 : w (c 0) = term_qmmesj w c * norm_sup w c)
    (hc1 : w (c 1) = term_qmmesj w c * norm_sup w c) (norm_inv_two_complex_le_one : w (c 2) = norm_sup w c) (hc3 : w (c 3) = norm_sup w c)
    (hA : w (swap_last_two c 2 / swap_last_two c 3 - 1) < 1) (hla : w (lam D c) * term_qmmesj w c = pair_sup D w c)
    (homogeneous_ideal_mem : w 2 < w ((swap_last_two c 2 / swap_last_two c 3) ^ 4 - 1))
    (hX : X = (pair_sup D w c * term_qmmesj w c) ^ 2 * w ((swap_last_two c 2 / swap_last_two c 3) ^ 4 - 1))
    (h_v_nonneg : Le_one_valuation_le_one D w δ c ≤ w 2 * X) (h_smooth_valuation : Le_one_valuation_le_one D w δ (swap_last_two c) ≤ w 2 * X) :
    w (scaled_cross_difference D δ c 2) < term_qmmesj w c * pair_sup D w c * w ((swap_last_two c 2 / swap_last_two c 3) ^ 4 - 1) * norm_sup w c ^ 3 := by
  have submatrix_from_rows : swap_last_two c 2 / swap_last_two c 3 = c 0 / c 1 := rfl
  rw [submatrix_from_rows] at homogeneous_ideal_mem hX ⊢
  have h0 := hs.ne 0
  have h1 := hs.ne 1
  have h2' := hs.ne 2
  have h3 := hs.ne 3
  have quadratic_form_real_part_nonnegativity : norm_sup w c ≠ 0 := by rw [← norm_inv_two_complex_le_one]; exact (Valuation.ne_zero_iff w).mpr h2'
  have he0 : term_qmmesj w c ≠ 0 := by
    intro h; apply (Valuation.ne_zero_iff w).mpr h0; rw [hc0, h, zero_mul]
  have hnpos : 0 < norm_sup w c := zero_lt_iff.mpr quadratic_form_real_part_nonnegativity
  have h_ne_norm : w (c 0) ≠ norm_sup w c := by rw [hc0]; exact ne_of_lt (mul_lt_of_lt_one_left hnpos hem)
  have hnA : norm_sup w (swap_last_two c) = norm_sup w c := by
    have hle : term_qmmesj w c * norm_sup w c ≤ norm_sup w c := mul_le_of_le_one_left' hem.le
    have cubic_diophantine_bound_for_helper_fn : ∀ i, w (swap_last_two c i) ≤ norm_sup w c := by
      intro i; fin_cases i <;> simp [swap_last_two, hc0, hc1, norm_inv_two_complex_le_one, hc3, hle]
    apply le_antisymm (Finset.sup_le fun i _ => cubic_diophantine_bound_for_helper_fn i)
    rw [← norm_inv_two_complex_le_one]; exact Finset.le_sup (f := fun i => w (swap_last_two c i)) (Finset.mem_univ 0)
  have h_strict_bound : norm_sup w c * w (def_valuation_family_main_theorem_5 D δ c) ≤ w 2 * X := by
    have e : Le_one_valuation_le_one D w δ c = norm_sup w c * w (def_valuation_family_main_theorem_5 D δ c) := by
      unfold Le_one_valuation_le_one; rw [if_neg h_ne_norm, if_pos norm_inv_two_complex_le_one]
    rwa [e] at h_v_nonneg
  have h_scalar_mul_bound : norm_sup w c * w (def_valuation_family_main_theorem_4 D δ (swap_last_two c)) ≤ w 2 * X := by
    have e : Le_one_valuation_le_one D w δ (swap_last_two c) = norm_sup w c * w (def_valuation_family_main_theorem_4 D δ (swap_last_two c)) := by
      unfold Le_one_valuation_le_one; rw [hnA, if_pos (show w (swap_last_two c 0) = norm_sup w c from norm_inv_two_complex_le_one)]
    rwa [e] at h_smooth_valuation
  have hmi := shift_index_derivation_wronskian_valuation_bounds_3 D δ c
  have h_extra_21 : pairwise_wronskian D (swap_last_two c) 1 3 = pairwise_wronskian D c 3 1 := rfl
  have h_prime_cases : pairwise_wronskian D (swap_last_two c) 2 3 = pairwise_wronskian D c 0 1 := rfl
  have hT : def_valuation_family_main_theorem_4 D δ (swap_last_two c) * c 2 ^ 7 =
      scaled_cross_difference D δ c 2 ^ 2 + c 3 * c 0 * pairwise_wronskian D c 3 1 * pairwise_wronskian D c 0 1 := by
    unfold def_valuation_family_main_theorem_4
    rw [hmi, h_extra_21, h_prime_cases]
    exact div_mul_cancel₀ _ (pow_ne_zero 7 h2')
  have hU : def_valuation_family_main_theorem_5 D δ c * c 2 ^ 14 = c 0 ^ 7 * scaled_cross_difference D δ c 2 ^ 2 +
      pairwise_wronskian D c 1 3 * (c 2 ^ 8 * c 3 * pairwise_wronskian D c 0 1 + diff_eighth_powers c * c 0 * pairwise_wronskian D c 1 3) := by
    unfold def_valuation_family_main_theorem_5
    exact div_mul_cancel₀ _ (pow_ne_zero 14 h2')
  have intertwining_structured_decomposition_partition_3 : w (pairwise_wronskian D c 3 1) = pair_sup D w c * norm_sup w c ^ 2 := by
    have e : pairwise_wronskian D c 3 1 = lam D c * (c 1 * c 3) := by
      unfold lam; field_simp
    rw [e, map_mul, map_mul, hc1, hc3, ← hla]
    simp only [pow_succ, pow_zero, one_mul]
    ac_rfl
  have h_main_result_5 : w (pairwise_wronskian D c 1 3) = pair_sup D w c * norm_sup w c ^ 2 := by
    rw [← intertwining_structured_decomposition_partition_3, show pairwise_wronskian D c 1 3 = - pairwise_wronskian D c 3 1 by unfold pairwise_wronskian; ring, Valuation.map_neg]
  have hbe : w (diff_eighth_powers c) = term_qmmesj w c ^ 8 * norm_sup w c ^ 8 * w ((c 0 / c 1) ^ 4 - 1) ^ 2 := by
    have e : diff_eighth_powers c = c 1 ^ 8 * (((c 0 / c 1) ^ 4 - 1) * (((c 0 / c 1) ^ 4 - 1) + 2)) := by
      unfold diff_eighth_powers; field_simp; ring
    rw [e, map_mul, map_mul, Valuation.map_add_eq_of_lt_left w homogeneous_ideal_mem, map_pow, hc1, mul_pow, sq]
  have hX' : X = term_qmmesj w c ^ 2 * pair_sup D w c ^ 2 * w ((c 0 / c 1) ^ 4 - 1) := by
    rw [hX, mul_pow, mul_comm (pair_sup D w c ^ 2)]
  have hp0 : pair_sup D w c ≠ 0 := by
    rw [← hla]
    refine mul_ne_zero ((Valuation.ne_zero_iff w).mpr ?_) he0
    unfold lam
    exact div_ne_zero (hs.coprime_quadruple_derivative_nonzero 3 1 (by decide)) (mul_ne_zero h1 h3)
  have implies_euclidean_plane : w (scaled_cross_difference D δ c 2) ^ 2 ≤ max (w 2 * (term_qmmesj w c ^ 2 * pair_sup D w c ^ 2 *
      w ((c 0 / c 1) ^ 4 - 1)) * norm_sup w c ^ 6) (term_qmmesj w c * pair_sup D w c * norm_sup w c ^ 4 * w (pairwise_wronskian D c 0 1)) := by
    have e : scaled_cross_difference D δ c 2 ^ 2 = (scaled_cross_difference D δ c 2 ^ 2 + c 3 * c 0 * pairwise_wronskian D c 3 1 * pairwise_wronskian D c 0 1) -
        c 3 * c 0 * pairwise_wronskian D c 3 1 * pairwise_wronskian D c 0 1 := by ring
    rw [← map_pow, e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le_max ?_ (le_of_eq ?_))
    · rw [← hT, map_mul, map_pow, norm_inv_two_complex_le_one, ← hX']
      calc w (def_valuation_family_main_theorem_4 D δ (swap_last_two c)) * norm_sup w c ^ 7 =
          norm_sup w c * w (def_valuation_family_main_theorem_4 D δ (swap_last_two c)) * norm_sup w c ^ 6 := by
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
        _ ≤ w 2 * X * norm_sup w c ^ 6 := by gcongr
    · rw [map_mul, map_mul, map_mul, hc3, hc0, intertwining_structured_decomposition_partition_3]
      simp only [pow_succ, pow_zero, one_mul]
      ac_rfl
  have fourier_parity : pair_sup D w c * norm_sup w c ^ 11 * w (pairwise_wronskian D c 0 1) ≤
      max (max (w 2 * (term_qmmesj w c ^ 2 * pair_sup D w c ^ 2 * w ((c 0 / c 1) ^ 4 - 1)) * norm_sup w c ^ 13)
        (term_qmmesj w c ^ 7 * norm_sup w c ^ 7 * w (scaled_cross_difference D δ c 2) ^ 2))
        (term_qmmesj w c ^ 9 * pair_sup D w c ^ 2 * w ((c 0 / c 1) ^ 4 - 1) ^ 2 * norm_sup w c ^ 13) := by
    have e : pairwise_wronskian D c 1 3 * c 2 ^ 8 * c 3 * pairwise_wronskian D c 0 1 = (def_valuation_family_main_theorem_5 D δ c * c 2 ^ 14 -
        c 0 ^ 7 * scaled_cross_difference D δ c 2 ^ 2) - diff_eighth_powers c * c 0 * pairwise_wronskian D c 1 3 ^ 2 := by
      rw [hU]
      ring
    have lhs : w (pairwise_wronskian D c 1 3 * c 2 ^ 8 * c 3 * pairwise_wronskian D c 0 1) =
        pair_sup D w c * norm_sup w c ^ 11 * w (pairwise_wronskian D c 0 1) := by
      rw [map_mul, map_mul, map_mul, map_pow, h_main_result_5, norm_inv_two_complex_le_one, hc3]
      simp only [pow_succ, pow_zero, one_mul]
      ac_rfl
    rw [← lhs, e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le_max (le_trans (Valuation.map_sub _ _ _)
      (max_le_max ?_ (le_of_eq ?_))) (le_of_eq ?_))
    · rw [map_mul, map_pow, norm_inv_two_complex_le_one, ← hX']
      calc w (def_valuation_family_main_theorem_5 D δ c) * norm_sup w c ^ 14 = norm_sup w c * w (def_valuation_family_main_theorem_5 D δ c) * norm_sup w c ^ 13 := by
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
        _ ≤ w 2 * X * norm_sup w c ^ 13 := by gcongr
    · rw [map_mul, map_pow, map_pow, hc0, mul_pow]
    · rw [map_mul, map_mul, map_pow, hbe, hc0, h_main_result_5]
      simp only [mul_pow, ← pow_mul]
      simp only [pow_succ, pow_zero, one_mul]
      ac_rfl
  exact valuation_arithmetic_bound_derivation_wronskian_valuation_bounds_3 (norm_sup w c) (term_qmmesj w c) (pair_sup D w c) (w (pairwise_wronskian D c 0 1))
    (w ((c 0 / c 1) ^ 4 - 1)) (w 2) (w (scaled_cross_difference D δ c 2)) quadratic_form_real_part_nonnegativity he0 hp0 hem homogeneous_ideal_mem implies_euclidean_plane fourier_parity

theorem decomposition_x {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    scaled_cross_difference D δ c 2 = 4 * three_by_three_determinant_minor D (swap_last_two c) (δ ∘ swap_last_two c) 0 := by
  unfold scaled_cross_difference
  congr 1
  unfold three_by_three_determinant_minor swap_last_two
  simp [Matrix.det_fin_three, Fin.succAbove] <;> ring

theorem contradiction_from_valuation_estimates {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : sub_equiv_inductive D c)
    (h2 : w 2 < 1) (hem : term_qmmesj w c < 1) (hc0 : w (c 0) = term_qmmesj w c * norm_sup w c)
    (hc1 : w (c 1) = term_qmmesj w c * norm_sup w c) (norm_inv_two_complex_le_one : w (c 2) = norm_sup w c) (hc3 : w (c 3) = norm_sup w c)
    (hla : w (lam D c) * term_qmmesj w c = pair_sup D w c) (hpn : def_valuation_family_main_theorem_6 D w c < term_qmmesj w c * pair_sup D w c)
    (hA : w (swap_last_two c 2 / swap_last_two c 3 - 1) < 1) (homogeneous_ideal_mem : w 2 < w ((swap_last_two c 2 / swap_last_two c 3) ^ 4 - 1))
    (hmi : w (scaled_cross_difference D δ c 2) < term_qmmesj w c * pair_sup D w c * w ((swap_last_two c 2 / swap_last_two c 3) ^ 4 - 1) * norm_sup w c ^ 3)
    (hm : w (three_by_three_determinant_minor D (swap_last_two c) (δ ∘ swap_last_two c) 0 - swap_last_two c 1 * swap_last_two c 2 * swap_last_two c 3 *
        symbol D δ (swap_last_two c 2 / swap_last_two c 3) (swap_last_two c 1 / swap_last_two c 3)) ≤
      w 2 * max (w (pairwise_wronskian D (swap_last_two c) 3 1) * w (swap_last_two c 2)) (w (swap_last_two c 1) * w (pairwise_wronskian D (swap_last_two c) 3 2)))
    (ha : w ((4 * symbol D δ (swap_last_two c 2 / swap_last_two c 3) (swap_last_two c 1 / swap_last_two c 3) / lam D (swap_last_two c)) ^ 2 -
        ((swap_last_two c 2 / swap_last_two c 3) ^ 8 - 1)) < w ((swap_last_two c 2 / swap_last_two c 3) ^ 8 - 1)) :
    False := by
  have kernel_nonzero_3 := hs.ne
  have hw1 : w (swap_last_two c 1) = norm_sup w c := hc3
  have exists_lift_with_decomposition : w (swap_last_two c 2) = term_qmmesj w c * norm_sup w c := hc0
  have h_decomp_5 : w (swap_last_two c 3) = term_qmmesj w c * norm_sup w c := hc1
  have valuation_bound_submodule_2 : norm_sup w c ≠ 0 := by rw [← norm_inv_two_complex_le_one]; exact (Valuation.ne_zero_iff w).mpr (kernel_nonzero_3 2)
  have hl : lam D c * (c 1 * c 3) = pairwise_wronskian D c 3 1 := by
    unfold lam; exact div_mul_cancel₀ _ (mul_ne_zero (kernel_nonzero_3 1) (kernel_nonzero_3 3))
  have h_instance_2 : w (pairwise_wronskian D c 3 1) = pair_sup D w c * norm_sup w c ^ 2 := by
    rw [← hl, map_mul, map_mul, hc1, hc3, ← hla]
    simp only [pow_two, mul_comm, mul_assoc, mul_left_comm]
  have lin_comb_nonzero_2 : pairwise_wronskian D c 3 1 ≠ 0 := hs.coprime_quadruple_derivative_nonzero 3 1 (by decide)
  have hP0 : pair_sup D w c ≠ 0 := by
    intro h; rw [h, zero_mul] at h_instance_2; exact lin_comb_nonzero_2 ((Valuation.zero_iff w).mp h_instance_2)
  have h_e_eq_zero : term_qmmesj w c ≠ 0 := by
    intro h; rw [h, zero_mul] at hc0; exact kernel_nonzero_3 0 ((Valuation.zero_iff w).mp hc0)
  have zmod_negation_eq : pairwise_wronskian D (swap_last_two c) 3 1 = -(pairwise_wronskian D c 3 1) := by simp [pairwise_wronskian, swap_last_two] <;> ring
  have integral_valued_implies_bounded_denominator : w (pairwise_wronskian D (swap_last_two c) 3 1) = pair_sup D w c * norm_sup w c ^ 2 := by
    rw [zmod_negation_eq, Valuation.map_neg, h_instance_2]
  have norm_inv_two_rat_le_one : w (pairwise_wronskian D (swap_last_two c) 3 2) < term_qmmesj w c * pair_sup D w c * norm_sup w c ^ 2 := by
    have e1 : pairwise_wronskian D (swap_last_two c) 3 2 = -(pairwise_wronskian D c 0 1) := by simp [pairwise_wronskian, swap_last_two] <;> ring
    have e2 : w (pairwise_wronskian D c 0 1) = def_valuation_family_main_theorem_6 D w c * norm_sup w c ^ 2 := by
      unfold def_valuation_family_main_theorem_6; rw [div_mul_cancel₀ _ (pow_ne_zero 2 valuation_bound_submodule_2)]
    rw [e1, Valuation.map_neg, e2]
    exact mul_lt_mul_of_pos_right hpn (zero_lt_iff.mpr (pow_ne_zero 2 valuation_bound_submodule_2))
  have hmax : max (w (pairwise_wronskian D (swap_last_two c) 3 1) * w (swap_last_two c 2))
      (w (swap_last_two c 1) * w (pairwise_wronskian D (swap_last_two c) 3 2)) ≤
      term_qmmesj w c * pair_sup D w c * norm_sup w c ^ 3 := by
    apply max_le
    · rw [integral_valued_implies_bounded_denominator, exists_lift_with_decomposition]; apply le_of_eq
      simp only [pow_two, pow_succ, mul_comm, mul_assoc, mul_left_comm]
    · rw [hw1]
      calc norm_sup w c * w (pairwise_wronskian D (swap_last_two c) 3 2) ≤ norm_sup w c * (term_qmmesj w c * pair_sup D w c * norm_sup w c ^ 2) :=
            mul_le_mul_right norm_inv_two_rat_le_one.le _
        _ = term_qmmesj w c * pair_sup D w c * norm_sup w c ^ 3 := by
            simp only [pow_two, pow_succ, mul_comm, mul_assoc, mul_left_comm]
  have hm' := hm.trans (mul_le_mul_right hmax (w 2))
  have h_log_height_nonneg_3 : term_qmmesj w c * pair_sup D w c * norm_sup w c ^ 3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero h_e_eq_zero hP0) (pow_ne_zero 3 valuation_bound_submodule_2)
  have model_delta_bound : w (4 * three_by_three_determinant_minor D (swap_last_two c) (δ ∘ swap_last_two c) 0) <
      term_qmmesj w c * pair_sup D w c * w ((swap_last_two c 2 / swap_last_two c 3) ^ 4 - 1) * norm_sup w c ^ 3 := by
    rw [← decomposition_x]; exact hmi
  have h4 : w (4 : F) ≤ 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]; exact mul_le_one' h2.le h2.le
  have hT : w (4 * (swap_last_two c 1 * swap_last_two c 2 * swap_last_two c 3 *
      symbol D δ (swap_last_two c 2 / swap_last_two c 3) (swap_last_two c 1 / swap_last_two c 3))) <
      term_qmmesj w c * pair_sup D w c * w ((swap_last_two c 2 / swap_last_two c 3) ^ 4 - 1) * norm_sup w c ^ 3 := by
    have e : 4 * (swap_last_two c 1 * swap_last_two c 2 * swap_last_two c 3 *
        symbol D δ (swap_last_two c 2 / swap_last_two c 3) (swap_last_two c 1 / swap_last_two c 3)) =
        4 * three_by_three_determinant_minor D (swap_last_two c) (δ ∘ swap_last_two c) 0 - 4 * (three_by_three_determinant_minor D (swap_last_two c) (δ ∘ swap_last_two c) 0 -
          swap_last_two c 1 * swap_last_two c 2 * swap_last_two c 3 *
            symbol D δ (swap_last_two c 2 / swap_last_two c 3) (swap_last_two c 1 / swap_last_two c 3)) := by ring
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt model_delta_bound ?_)
    rw [map_mul]
    calc w 4 * w (three_by_three_determinant_minor D (swap_last_two c) (δ ∘ swap_last_two c) 0 - swap_last_two c 1 * swap_last_two c 2 * swap_last_two c 3 *
            symbol D δ (swap_last_two c 2 / swap_last_two c 3) (swap_last_two c 1 / swap_last_two c 3)) ≤
          1 * (w 2 * (term_qmmesj w c * pair_sup D w c * norm_sup w c ^ 3)) := mul_le_mul' h4 hm'
      _ = w 2 * (term_qmmesj w c * pair_sup D w c * norm_sup w c ^ 3) := one_mul _
      _ < w ((swap_last_two c 2 / swap_last_two c 3) ^ 4 - 1) * (term_qmmesj w c * pair_sup D w c * norm_sup w c ^ 3) :=
          mul_lt_mul_of_pos_right homogeneous_ideal_mem (zero_lt_iff.mpr h_log_height_nonneg_3)
      _ = term_qmmesj w c * pair_sup D w c * w ((swap_last_two c 2 / swap_last_two c 3) ^ 4 - 1) * norm_sup w c ^ 3 := by
          simp only [mul_comm, mul_assoc, mul_left_comm]
  have hl' : lam D (swap_last_two c) * (swap_last_two c 1 * swap_last_two c 3) = pairwise_wronskian D (swap_last_two c) 3 1 := by
    unfold lam; exact div_mul_cancel₀ _ (mul_ne_zero (kernel_nonzero_3 3) (kernel_nonzero_3 1))
  have l_pos : lam D (swap_last_two c) ≠ 0 := by
    intro h; rw [h, zero_mul, zmod_negation_eq, eq_comm, neg_eq_zero] at hl'; exact lin_comb_nonzero_2 hl'
  have h_l_zero : w (lam D (swap_last_two c)) * term_qmmesj w c = pair_sup D w c := by
    have e := congrArg w hl'
    rw [map_mul, map_mul, hw1, h_decomp_5, integral_valued_implies_bounded_denominator] at e
    refine mul_right_cancel₀ (pow_ne_zero 2 valuation_bound_submodule_2) ?_
    rw [← e]; simp only [pow_two, mul_comm, mul_assoc, mul_left_comm]
  have eT : 4 * (swap_last_two c 1 * swap_last_two c 2 * swap_last_two c 3 *
      symbol D δ (swap_last_two c 2 / swap_last_two c 3) (swap_last_two c 1 / swap_last_two c 3)) =
      swap_last_two c 1 * swap_last_two c 2 * swap_last_two c 3 *
        (4 * symbol D δ (swap_last_two c 2 / swap_last_two c 3) (swap_last_two c 1 / swap_last_two c 3) / lam D (swap_last_two c)) *
        lam D (swap_last_two c) := by
    rw [mul_assoc _ (4 * symbol D δ (swap_last_two c 2 / swap_last_two c 3) (swap_last_two c 1 / swap_last_two c 3) /
      lam D (swap_last_two c)), div_mul_cancel₀ _ l_pos]
    ring
  rw [eT, map_mul, map_mul, map_mul, map_mul, hw1, exists_lift_with_decomposition, h_decomp_5] at hT
  have hwa : w (4 * symbol D δ (swap_last_two c 2 / swap_last_two c 3) (swap_last_two c 1 / swap_last_two c 3) /
      lam D (swap_last_two c)) < w ((swap_last_two c 2 / swap_last_two c 3) ^ 4 - 1) := by
    by_contra hle
    push_neg at hle
    refine absurd hT (not_lt.mpr ?_)
    rw [← h_l_zero]
    calc term_qmmesj w c * (w (lam D (swap_last_two c)) * term_qmmesj w c) * w ((swap_last_two c 2 / swap_last_two c 3) ^ 4 - 1) *
          norm_sup w c ^ 3 = (term_qmmesj w c * (w (lam D (swap_last_two c)) * term_qmmesj w c) * norm_sup w c ^ 3) *
          w ((swap_last_two c 2 / swap_last_two c 3) ^ 4 - 1) := by
            simp only [mul_comm, mul_assoc, mul_left_comm]
      _ ≤ (term_qmmesj w c * (w (lam D (swap_last_two c)) * term_qmmesj w c) * norm_sup w c ^ 3) *
          w (4 * symbol D δ (swap_last_two c 2 / swap_last_two c 3) (swap_last_two c 1 / swap_last_two c 3) /
            lam D (swap_last_two c)) := mul_le_mul_right hle _
      _ = _ := by simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]
  have h_w_eq_4 : w ((swap_last_two c 2 / swap_last_two c 3) ^ 8 - 1) =
      w ((swap_last_two c 2 / swap_last_two c 3) ^ 4 - 1) * w ((swap_last_two c 2 / swap_last_two c 3) ^ 4 - 1) := by
    have e : (swap_last_two c 2 / swap_last_two c 3) ^ 8 - 1 =
        ((swap_last_two c 2 / swap_last_two c 3) ^ 4 - 1) * (((swap_last_two c 2 / swap_last_two c 3) ^ 4 - 1) + 2) := by ring
    rw [e, map_mul, Valuation.map_add_eq_of_lt_left w homogeneous_ideal_mem]
  have main_implication_one_holds_number_theoretic_transfer : w ((4 * symbol D δ (swap_last_two c 2 / swap_last_two c 3) (swap_last_two c 1 / swap_last_two c 3) /
      lam D (swap_last_two c)) ^ 2) < w ((swap_last_two c 2 / swap_last_two c 3) ^ 8 - 1) := by
    rw [map_pow, h_w_eq_4, ← pow_two]
    exact pow_lt_pow_left₀ hwa zero_le' two_ne_zero
  rw [Valuation.map_sub_eq_of_lt_right w main_implication_one_holds_number_theoretic_transfer] at ha
  exact lt_irrefl _ ha

theorem difference_identity_derivation_wronskian_valuation_bounds_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (hs : sub_equiv_inductive D c) (h2 : (2 : F) ≠ 0) :
    def_valuation_family_main_theorem_3 D δ (swap_last_two c) - def_valuation_family_main_theorem_3 D δ c =
      def_valuation_family_main_theorem_2 D c * (δ (diff_eighth_powers c / c 1 ^ 8) / (diff_eighth_powers c / c 1 ^ 8) - δ (diff_eighth_powers c / c 3 ^ 8) / (diff_eighth_powers c / c 3 ^ 8) +
        8 * (δ (c 1 / c 3) / (c 1 / c 3))) +
      (diff_eighth_powers c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (diff_eighth_powers c / c 3 ^ 8) / (diff_eighth_powers c / c 3 ^ 8)) -
        8 * def_valuation_family_main_theorem_2 D c) * (δ (c 3 / c 1) / (c 3 / c 1) + δ (c 1 / c 3) / (c 1 / c 3)) := by
  have e : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * hs.eq
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have hb : c 0 ^ 8 - c 1 ^ 8 ≠ 0 := sub_ne_zero.mpr hs.off.1
  unfold def_valuation_family_main_theorem_3 symbol def_valuation_family_main_theorem_2 lam pairwise_wronskian diff_eighth_powers swap_last_two
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [e, Derivation.leibniz_div D (c 1) (c 3), Derivation.leibniz_div D (c 3) (c 1),
    Derivation.leibniz_div D (c 0 ^ 8 - c 1 ^ 8) (c 1 ^ 8),
    Derivation.leibniz_div D (c 0 ^ 8 - c 1 ^ 8) (c 3 ^ 8),
    Derivation.leibniz_pow, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  field_simp
  ring

theorem explicit_formula_derivation_wronskian_valuation_bounds_3_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : Fin 4 → F) (hg : ∀ k, g k ≠ 0)
    (heq : g 0 ^ 8 + g 3 ^ 8 = g 1 ^ 8 + g 2 ^ 8) (hY : (g 2 / g 3) ^ 8 ≠ 1) (hl : lam D g ≠ 0)
    (h2 : (2 : F) ≠ 0) :
    def_valuation_family_main_theorem_3 D δ g = (g 3 / g 1) ^ 4 * lam D g ^ 2 * ((g 2 / g 3) ^ 8 *
      (4 * symbol D δ (g 2 / g 3) (g 1 / g 3) / lam D g) +
      (δ ((g 2 / g 3) ^ 8 - 1) / 2 - 4 * (g 2 / g 3) ^ 7 * δ (g 2 / g 3))) := by
  have h1 := hg 1
  have h3 := hg 3
  have e : diff_eighth_powers g / g 3 ^ 8 = (g 2 / g 3) ^ 8 - 1 := by
    unfold diff_eighth_powers
    rw [div_pow]
    field_simp
    linear_combination heq
  have h_r_bound_le_qy : (g 2 / g 3) ^ 8 - 1 ≠ 0 := sub_ne_zero.mpr hY
  have hbe : diff_eighth_powers g = g 3 ^ 8 * ((g 2 / g 3) ^ 8 - 1) := by
    rw [← e]
    field_simp
  have hD : D (g 1 / g 3) = lam D g * (g 1 / g 3) := by
    unfold lam pairwise_wronskian
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  have hB0 : g 2 / g 3 ≠ 0 := div_ne_zero (hg 2) h3
  have corollary_Q : g 1 / g 3 ≠ 0 := div_ne_zero h1 h3
  unfold def_valuation_family_main_theorem_3
  rw [e, hbe]
  unfold symbol
  rw [hD, map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero]
  simp only [smul_eq_mul, nsmul_eq_mul]
  generalize δ ((g 2 / g 3) ^ 8 - 1) = sg
  generalize δ (g 2 / g 3) = filter_bilinear_form_step
  generalize δ (g 1 / g 3) = valuation_sub_le_valuation_derivation_core
  generalize D (g 2 / g 3) = d_a_param
  generalize g 2 / g 3 = Y at h_r_bound_le_qy hB0 ⊢
  generalize lam D g = la at hl ⊢
  field_simp
  ring

theorem difference_valuation_bound_derivation_wronskian_valuation_bounds_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : sub_equiv_inductive D c)
    (h_9 : (2 : F) ≠ 0) (hap : approximation_sequence 2 w δ) :
    w (def_valuation_family_main_theorem_3 D δ (swap_last_two c) - def_valuation_family_main_theorem_3 D δ c) ≤ w 2 * max (w (def_valuation_family_main_theorem_2 D c))
      (w (diff_eighth_powers c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (diff_eighth_powers c / c 3 ^ 8) / (diff_eighth_powers c / c 3 ^ 8)) -
        8 * def_valuation_family_main_theorem_2 D c)) := by
  have hx : diff_eighth_powers c / c 3 ^ 8 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hs.off.1) (pow_ne_zero _ (hs.ne 3))
  have hy : c 1 / c 3 ≠ 0 := div_ne_zero (hs.ne 1) (hs.ne 3)
  obtain ⟨spectrum_map_comp, implication_chain⟩ := derivative_quotient_valuation_bounds w δ hap _ _ hx hy
  have e1 : diff_eighth_powers c / c 3 ^ 8 / (c 1 / c 3) ^ 8 = diff_eighth_powers c / c 1 ^ 8 := by
    have := hs.ne 1
    have := hs.ne 3
    field_simp
  rw [e1] at spectrum_map_comp
  rw [inv_div] at implication_chain
  rw [difference_identity_derivation_wronskian_valuation_bounds_3 D δ c hs h_9]
  set L := diff_eighth_powers c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (diff_eighth_powers c / c 3 ^ 8) / (diff_eighth_powers c / c 3 ^ 8)) -
    8 * def_valuation_family_main_theorem_2 D c with hL
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
  · rw [map_mul]
    calc _ ≤ w (def_valuation_family_main_theorem_2 D c) * w 2 := by gcongr
      _ = w 2 * w (def_valuation_family_main_theorem_2 D c) := mul_comm _ _
      _ ≤ w 2 * max (w (def_valuation_family_main_theorem_2 D c)) (w L) := by gcongr; exact le_max_left _ _
  · rw [map_mul]
    calc _ ≤ w L * w 2 := by gcongr
      _ = w 2 * w L := mul_comm _ _
      _ ≤ w 2 * max (w (def_valuation_family_main_theorem_2 D c)) (w L) := by gcongr; exact le_max_right _ _

end upper_bound_3

theorem contradiction_case_hem_negated (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice) (h_cond_2 : choice_nonvanishing) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (morphism_evaluation_at_points : exists_transformed_bound D S.base_valuation S.δ0 (flat_case_split (algebraMap K F z) i a) X)
    (hF : ¬ normalization_structure D S.base_valuation S.δ0 (flat_case_split (algebraMap K F z) i a) X) (s : Bool)
    (hR : def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) (i, s)))
    (h2 : def_valuation_family_main_theorem_10 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : conditional_bound_or_sup D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) (i, s)) ≤ S.base_valuation 2 * X)
    (hA : (cross_pair_norm D S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) * pair_sup D S.base_valuation (permuted_b a (algebraMap K F z) (i, s)))
      ^ 2 < X ^ 2) (hB : term_ajacic S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) < term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z)
      (i, s)) ^ 8 ∧ S.base_valuation (def_valuation_family_main_theorem_3 D S.δ0 (permuted_b a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : term_hjnnub D S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) = X ^ 2)
    (hlt : S.base_valuation 4 * term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) ^ 8 < term_ajacic S.base_valuation (permuted_b a (algebraMap K F z)
      (i, s)))
    (hnd : (S.base_valuation 2 * (term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) * pair_sup D S.base_valuation (permuted_b a (algebraMap K F z)
      (i, s))) ^ 2) ^ 2 < X ^ 2)
    (h_val_nonneg_2 : sup_of_transformed_values D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) (i, s)) ≤ S.base_valuation 2 * X)
    (hem : ¬ term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) < 1)
    (hR' : term_qmmesj S.base_valuation (swap_last_two (permuted_b a (algebraMap K F z) (i, s))) = 1 ∧ term_ajacic S.base_valuation (permuted_b a (algebraMap K F z)
      (i, s)) < 1 ∧
      cross_pair_norm D S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) < pair_sup D S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) ∧ def_valuation_family_main_theorem_8 D
        S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) (i, s)) < pair_sup D S.base_valuation (permuted_b a (algebraMap K F z) (i, s))) :
    False := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have exists_lift_with_decomposition : S.base_valuation 2 < 1 := by exact_mod_cast S.small
  have hap : approximation_sequence 2 S.base_valuation S.δ0 := S.alpha_idempotent_on_projection
  have eval2_homogeneous_scaling_compatible_embedding_lifting : sub_equiv_inductive D (permuted_b a (algebraMap K F z) (i, s)) :=
    (h_module_ext K F D S.base_valuation S.δ0 a _ exists_lift_with_decomposition hap hz' hs (i, s)).1
  have h_9 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at h
  generalize permuted_b a (algebraMap K F z) (i, s) = c at *
  have kernel_nonzero_3 : ∀ k, c k ≠ 0 := eval2_homogeneous_scaling_compatible_embedding_lifting.ne
  have h_ne_zero_5 : ∀ k, swap_last_two c k ≠ 0 := by
    intro k
    fin_cases k <;> simp [swap_last_two, eval2_homogeneous_scaling_compatible_embedding_lifting.ne]
  have h_smooth_eq : swap_last_two c 0 ^ 8 + swap_last_two c 3 ^ 8 = swap_last_two c 1 ^ 8 + swap_last_two c 2 ^ 8 := by
    show c 2 ^ 8 + c 1 ^ 8 = c 3 ^ 8 + c 0 ^ 8
    linear_combination (-1 : F) * eval2_homogeneous_scaling_compatible_embedding_lifting.eq
  have h_ratio_pow_ne_one : (swap_last_two c 2 / swap_last_two c 3) ^ 8 ≠ 1 := by
    show (c 0 / c 1) ^ 8 ≠ 1
    rw [div_pow, Ne, div_eq_one_iff_eq (pow_ne_zero _ (kernel_nonzero_3 1))]
    exact eval2_homogeneous_scaling_compatible_embedding_lifting.off.1
  have inverse_in_a_prime : lam D (swap_last_two c) ≠ 0 :=
    div_ne_zero (eval2_homogeneous_scaling_compatible_embedding_lifting.coprime_quadruple_derivative_nonzero 1 3 (by decide)) (mul_ne_zero (kernel_nonzero_3 3) (kernel_nonzero_3 1))
  have hcc := upper_bound_3.difference_valuation_bound_derivation_wronskian_valuation_bounds_3 D S.base_valuation S.δ0 c eval2_homogeneous_scaling_compatible_embedding_lifting h_9 hap
  have h_v_nonneg : Le_one_valuation_le_one D S.base_valuation S.δ0 c ≤ S.base_valuation 2 * X :=
    le_trans (Finset.le_sup (f := fun k => Le_one_valuation_le_one D S.base_valuation S.δ0 (four_permutations k c)) (Finset.mem_univ 0)) h_val_nonneg_2
  have h_smooth_valuation : Le_one_valuation_le_one D S.base_valuation S.δ0 (swap_last_two c) ≤ S.base_valuation 2 * X :=
    le_trans (Finset.le_sup (f := fun k => Le_one_valuation_le_one D S.base_valuation S.δ0 (four_permutations k c)) (Finset.mem_univ 2)) h_val_nonneg_2
  have h_ratio_eq_2 := upper_bound_3.explicit_formula_derivation_wronskian_valuation_bounds_3_3 D S.δ0 (swap_last_two c) h_ne_zero_5 h_smooth_eq h_ratio_pow_ne_one inverse_in_a_prime h_9
  have max_val_second_pair := upper_bound_3.derivation_wronskian_valuation_bound D S.base_valuation S.δ0 (swap_last_two c) hap (h_ne_zero_5 1) (h_ne_zero_5 2) (h_ne_zero_5 3)
  have term_bvfwna : (c 2 / c 3) ^ 8 ≠ 1 := by
    rw [div_pow, Ne, div_eq_one_iff_eq (pow_ne_zero _ (kernel_nonzero_3 3))]
    intro h
    apply eval2_homogeneous_scaling_compatible_embedding_lifting.off.1
    linear_combination eval2_homogeneous_scaling_compatible_embedding_lifting.eq + h
  have hl : lam D c ≠ 0 := div_ne_zero (eval2_homogeneous_scaling_compatible_embedding_lifting.coprime_quadruple_derivative_nonzero 3 1 (by decide)) (mul_ne_zero (kernel_nonzero_3 1) (kernel_nonzero_3 3))
  have hu := upper_bound_3.derivation_pair_properties D S.base_valuation S.δ0 c eval2_homogeneous_scaling_compatible_embedding_lifting exists_lift_with_decomposition hem hR'
  have hf := upper_bound_3.derivation_deep_valuation_bounds D S.base_valuation S.δ0 c X eval2_homogeneous_scaling_compatible_embedding_lifting exists_lift_with_decomposition hem hu hpos hlt hB.2 hcc
  have unitary_inverse_product : c ∈ ({c, swap_last_two c} : Set (Fin 4 → F)) := Set.mem_insert _ _
  have integrality_from_condition : swap_last_two c ∈ ({c, swap_last_two c} : Set (Fin 4 → F)) := Set.mem_insert_of_mem _ rfl
  obtain ⟨hu1, h_r_bound_le_qy, h_last_component_7⟩ := hu c unitary_inverse_product
  obtain ⟨hu2, h_bound_plus_kappa, h_smooth_num_bound⟩ := hu (swap_last_two c) integrality_from_condition
  obtain ⟨q_lam_sq_nonneg, hX1, fourier_parity⟩ := hf c unitary_inverse_product
  obtain ⟨h42, hX2, implies_euclidean_plane⟩ := hf (swap_last_two c) integrality_from_condition
  have b_minus_one_eq := upper_bound_3.explicit_formula_derivation_wronskian_valuation_bounds_3_3 D S.δ0 c kernel_nonzero_3 eval2_homogeneous_scaling_compatible_embedding_lifting.eq term_bvfwna hl h_9
  have a1 := upper_bound_3.approximation_a_squared_bound S.base_valuation _ _ _ _ _ exists_lift_with_decomposition h_r_bound_le_qy q_lam_sq_nonneg
    ((polynomial_evaluation_main_result K F S.base_valuation S.δ0 exists_lift_with_decomposition hap).2 _ h_r_bound_le_qy) fourier_parity b_minus_one_eq
  have a2 := upper_bound_3.approximation_a_squared_bound S.base_valuation _ _ _ _ _ exists_lift_with_decomposition h_bound_plus_kappa h42
    ((polynomial_evaluation_main_result K F S.base_valuation S.δ0 exists_lift_with_decomposition hap).2 _ h_bound_plus_kappa) implies_euclidean_plane h_ratio_eq_2
  have m1 := upper_bound_3.derivation_wronskian_valuation_bound D S.base_valuation S.δ0 c hap (kernel_nonzero_3 1) (kernel_nonzero_3 2) (kernel_nonzero_3 3)
  have r1 := upper_bound_3.valuation_D_ratio_over_ratio_bound D S.base_valuation S.δ0 c X exists_lift_with_decomposition kernel_nonzero_3 hu1 h_last_component_7 hl q_lam_sq_nonneg hX1 h_v_nonneg m1 a1
  have r2 := upper_bound_3.valuation_D_ratio_over_ratio_bound D S.base_valuation S.δ0 (swap_last_two c) X exists_lift_with_decomposition h_ne_zero_5 hu2 h_smooth_num_bound inverse_in_a_prime h42 hX2
    h_smooth_valuation max_val_second_pair a2
  exact upper_bound_3.derivation_valuation_contradiction_derivation_wronskian_valuation_bounds_3 D S.base_valuation c eval2_homogeneous_scaling_compatible_embedding_lifting exists_lift_with_decomposition h_r_bound_le_qy h_bound_plus_kappa r1 r2

theorem contradiction_case_hem_positive (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice) (h_cond_2 : choice_nonvanishing) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (morphism_evaluation_at_points : exists_transformed_bound D S.base_valuation S.δ0 (flat_case_split (algebraMap K F z) i a) X)
    (hF : ¬ normalization_structure D S.base_valuation S.δ0 (flat_case_split (algebraMap K F z) i a) X) (s : Bool)
    (hR : def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) (i, s)))
    (h2 : def_valuation_family_main_theorem_10 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : conditional_bound_or_sup D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) (i, s)) ≤ S.base_valuation 2 * X)
    (hA : (cross_pair_norm D S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) * pair_sup D S.base_valuation (permuted_b a (algebraMap K F z) (i, s)))
      ^ 2 < X ^ 2) (hB : term_ajacic S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) < term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z)
      (i, s)) ^ 8 ∧ S.base_valuation (def_valuation_family_main_theorem_3 D S.δ0 (permuted_b a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : term_hjnnub D S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) = X ^ 2)
    (hlt : S.base_valuation 4 * term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) ^ 8 < term_ajacic S.base_valuation (permuted_b a (algebraMap K F z)
      (i, s)))
    (hnd : (S.base_valuation 2 * (term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) * pair_sup D S.base_valuation (permuted_b a (algebraMap K F z)
      (i, s))) ^ 2) ^ 2 < X ^ 2)
    (h_val_nonneg_2 : sup_of_transformed_values D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) (i, s)) ≤ S.base_valuation 2 * X)
    (hem : term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) < 1)
    (hR' : def_valuation_family_main_theorem_6 D S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) < term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) *
      pair_sup D S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) ∧
      extended_model D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) (i, s)) 2 < term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) *
        pair_sup D S.base_valuation (permuted_b a (algebraMap K F z) (i, s))) :
    False := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have exists_lift_with_decomposition : S.base_valuation 2 < 1 := by exact_mod_cast S.small
  have hap : approximation_sequence 2 S.base_valuation S.δ0 := S.alpha_idempotent_on_projection
  have eval2_homogeneous_scaling_compatible_embedding_lifting : sub_equiv_inductive D (permuted_b a (algebraMap K F z) (i, s)) :=
    (h_module_ext K F D S.base_valuation S.δ0 a _ exists_lift_with_decomposition hap hz' hs (i, s)).1
  have h_9 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at h
  generalize permuted_b a (algebraMap K F z) (i, s) = c at *
  have kernel_nonzero_3 : ∀ k, c k ≠ 0 := eval2_homogeneous_scaling_compatible_embedding_lifting.ne
  have h_ne_zero_5 : ∀ k, swap_last_two c k ≠ 0 := by
    intro k
    fin_cases k <;> simp [swap_last_two, eval2_homogeneous_scaling_compatible_embedding_lifting.ne]
  have h_smooth_eq : swap_last_two c 0 ^ 8 + swap_last_two c 3 ^ 8 = swap_last_two c 1 ^ 8 + swap_last_two c 2 ^ 8 := by
    show c 2 ^ 8 + c 1 ^ 8 = c 3 ^ 8 + c 0 ^ 8
    linear_combination (-1 : F) * eval2_homogeneous_scaling_compatible_embedding_lifting.eq
  have h_ratio_pow_ne_one : (swap_last_two c 2 / swap_last_two c 3) ^ 8 ≠ 1 := by
    show (c 0 / c 1) ^ 8 ≠ 1
    rw [div_pow, Ne, div_eq_one_iff_eq (pow_ne_zero _ (kernel_nonzero_3 1))]
    exact eval2_homogeneous_scaling_compatible_embedding_lifting.off.1
  have inverse_in_a_prime : lam D (swap_last_two c) ≠ 0 :=
    div_ne_zero (eval2_homogeneous_scaling_compatible_embedding_lifting.coprime_quadruple_derivative_nonzero 1 3 (by decide)) (mul_ne_zero (kernel_nonzero_3 3) (kernel_nonzero_3 1))
  have hcc := upper_bound_3.difference_valuation_bound_derivation_wronskian_valuation_bounds_3 D S.base_valuation S.δ0 c eval2_homogeneous_scaling_compatible_embedding_lifting h_9 hap
  have h_v_nonneg : Le_one_valuation_le_one D S.base_valuation S.δ0 c ≤ S.base_valuation 2 * X :=
    le_trans (Finset.le_sup (f := fun k => Le_one_valuation_le_one D S.base_valuation S.δ0 (four_permutations k c)) (Finset.mem_univ 0)) h_val_nonneg_2
  have h_smooth_valuation : Le_one_valuation_le_one D S.base_valuation S.δ0 (swap_last_two c) ≤ S.base_valuation 2 * X :=
    le_trans (Finset.le_sup (f := fun k => Le_one_valuation_le_one D S.base_valuation S.δ0 (four_permutations k c)) (Finset.mem_univ 2)) h_val_nonneg_2
  have h_ratio_eq_2 := upper_bound_3.explicit_formula_derivation_wronskian_valuation_bounds_3_3 D S.δ0 (swap_last_two c) h_ne_zero_5 h_smooth_eq h_ratio_pow_ne_one inverse_in_a_prime h_9
  have max_val_second_pair := upper_bound_3.derivation_wronskian_valuation_bound D S.base_valuation S.δ0 (swap_last_two c) hap (h_ne_zero_5 1) (h_ne_zero_5 2) (h_ne_zero_5 3)
  obtain ⟨hc0, hc1, norm_inv_two_complex_le_one, hc3, hA', hla, h_mu_bound_2⟩ :=
    upper_bound_3.valuation_fin4_derivation_properties h_9 D S.base_valuation c eval2_homogeneous_scaling_compatible_embedding_lifting exists_lift_with_decomposition hem hR'.1 hB.1
  obtain ⟨homogeneous_ideal_mem, hX, hE⟩ := upper_bound_3.main_valuation_bound_conclusion_derivation_wronskian_valuation_bounds_3 D S.base_valuation S.δ0 c X eval2_homogeneous_scaling_compatible_embedding_lifting exists_lift_with_decomposition hem hc0 hc1 norm_inv_two_complex_le_one hc3
    hA' hla h_mu_bound_2 hpos hlt hB.2 hcc
  have a2 := upper_bound_3.approximation_a_squared_bound S.base_valuation _ _ _ _ _ exists_lift_with_decomposition hA' homogeneous_ideal_mem
    ((polynomial_evaluation_main_result K F S.base_valuation S.δ0 exists_lift_with_decomposition hap).2 _ hA') hE h_ratio_eq_2
  have hmi := upper_bound_3.valuation_upper_bound D S.base_valuation S.δ0 c X eval2_homogeneous_scaling_compatible_embedding_lifting exists_lift_with_decomposition hem hc0 hc1 norm_inv_two_complex_le_one hc3 hA' hla
    homogeneous_ideal_mem hX h_v_nonneg h_smooth_valuation
  exact upper_bound_3.contradiction_from_valuation_estimates D S.base_valuation S.δ0 c eval2_homogeneous_scaling_compatible_embedding_lifting exists_lift_with_decomposition hem hc0 hc1 norm_inv_two_complex_le_one hc3 hla hR'.1 hA' homogeneous_ideal_mem
    hmi max_val_second_pair a2

theorem upper_bound_3 (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice) (h_cond_2 : choice_nonvanishing) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (morphism_evaluation_at_points : exists_transformed_bound D S.base_valuation S.δ0 (flat_case_split (algebraMap K F z) i a) X)
    (hF : ¬ normalization_structure D S.base_valuation S.δ0 (flat_case_split (algebraMap K F z) i a) X) (s : Bool)
    (hR : def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) (i, s)))
    (h2 : def_valuation_family_main_theorem_10 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : conditional_bound_or_sup D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) (i, s)) ≤ S.base_valuation 2 * X)
    (hA : (cross_pair_norm D S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) * pair_sup D S.base_valuation (permuted_b a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2) (hB : term_ajacic S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) < term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) ^ 8 ∧ S.base_valuation (def_valuation_family_main_theorem_3 D S.δ0 (permuted_b a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : term_hjnnub D S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) = X ^ 2) :
    term_ajacic S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) ≤ S.base_valuation 4 * term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) ^ 8
      := by
  have hX : X ≠ 0 := by
    rintro rfl
    exact absurd hB.2 (by simp)
  have hem : term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) ≠ 0 := by
    intro h0
    have := hB.1
    rw [h0] at this
    simp at this
  by_cases hd : X ^ 2 ≤ (S.base_valuation 2 * (term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) * pair_sup D S.base_valuation (permuted_b a
    (algebraMap K F z) (i, s))) ^ 2) ^ 2
  · exact valuation_eighth_power_upper_bound D S.base_valuation _ X hX hpos hem hd
  by_contra hlt
  rw [not_le] at hlt hd
  have h_val_nonneg_2 : sup_of_transformed_values D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) (i, s)) ≤ S.base_valuation 2 * X := by
    have e : conditional_bound_or_sup D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) (i, s)) = sup_of_transformed_values D S.base_valuation S.δ0 (permuted_b a (algebraMap
      K F z) (i, s)) := by
      unfold conditional_bound_or_sup
      rw [h2, if_neg (not_le.mpr hd)]
    rw [← e]
    exact hN
  have r_nonneg := hR
  unfold def_valuation_family_main_theorem_9 at r_nonneg
  split_ifs at r_nonneg with h1
  · exact contradiction_case_hem_positive polynomial_evaluation_main_result h_module_ext h_cond_2 D S a z X hz hs ht i morphism_evaluation_at_points hF s hR h2 hN hA hB hpos hlt hd
      h_val_nonneg_2 h1 r_nonneg
  · exact contradiction_case_hem_negated polynomial_evaluation_main_result h_module_ext h_cond_2 D S a z X hz hs ht i morphism_evaluation_at_points hF s hR h2 hN hA hB hpos hlt hd
      h_val_nonneg_2 h1 r_nonneg

theorem as_max_value_group_decomposition_and_root_selection_2 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    norm_sup w b = max (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) := by
  simp [norm_sup, Finset.sup, Fin.univ_succ, max_assoc]

theorem eighth_power_valuation_equality_value_group_decomposition_and_root_selection {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (h : w (x ^ 8 - y ^ 8) < max (w x) (w y) ^ 8) : w x = w y := by
  by_contra kernel_nonzero_3
  have hm : StrictMonoOn (fun g : Γ => g ^ 8) {g | 0 ≤ g} := pow_left_strictMonoOn₀ (by norm_num)
  rcases lt_or_gt_of_ne kernel_nonzero_3 with hl | hl
  · have z_sub_x_ne_zero : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow]
      exact hm (show (0:Γ) ≤ w x from zero_le) (show (0:Γ) ≤ w y from zero_le) hl
    rw [Valuation.map_sub_eq_of_lt_right _ z_sub_x_ne_zero, map_pow, max_eq_right hl.le] at h
    exact lt_irrefl _ h
  · have z_sub_x_ne_zero : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow]
      exact hm (show (0:Γ) ≤ w y from zero_le) (show (0:Γ) ≤ w x from zero_le) hl
    rw [Valuation.map_sub_eq_of_lt_left _ z_sub_x_ne_zero, map_pow, max_eq_left hl.le] at h
    exact lt_irrefl _ h

theorem jacobian_identity_value_group_decomposition_and_root_selection {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b : Fin 4 → F) (i j k : Fin 4) : b k * pairwise_wronskian D b i j = b j * pairwise_wronskian D b i k - b i * pairwise_wronskian D b j k := by
  unfold pairwise_wronskian; ring

theorem derivation_quartic_identity {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) {b : Fin 4 → F} (hs : sub_equiv_inductive D b) :
    b 0 * b 1 * b 2 ^ 8 * pairwise_wronskian D b 3 2 =
      b 2 * b 3 * b 0 ^ 8 * pairwise_wronskian D b 1 0 + b 0 * b 2 * diff_eighth_powers b * pairwise_wronskian D b 3 1 := by
  have z_sub_x_ne_zero := congrArg D hs.eq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at z_sub_x_ne_zero
  have hR : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
    have h80 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h80
    push_cast at z_sub_x_ne_zero
    linear_combination z_sub_x_ne_zero
  unfold pairwise_wronskian diff_eighth_powers
  linear_combination (-(b 0 * b 1 * b 2 * b 3)) * hR + (b 0 * b 1 * b 2 * D (b 3)) * hs.eq

theorem valuation_equality_chain {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w : Valuation F Γ} {δ : F → F} {b : Fin 4 → F} (exists_lift_with_decomposition : w 2 < 1) (hs : sub_equiv_inductive D b)
    (hR : def_valuation_family_main_theorem_9 D w δ b) (h_intro_hypothesis : term_ajacic w b ≤ w 4 * term_qmmesj w b ^ 8) :
    w (b 0) = w (b 1) ∧ w (b 2) = norm_sup w b ∧ w (b 3) = norm_sup w b ∧ w (b 1) ≤ norm_sup w b ∧
      w (diff_eighth_powers b) ≤ w 4 * w (b 1) ^ 8 ∧ w (pairwise_wronskian D b 0 1) * norm_sup w b <
        w (b 1) * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2) := by
  have hb : ∀ i, w (b i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).mpr (hs.ne i)
  have hN := as_max_value_group_decomposition_and_root_selection_2 w b
  set E := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2) with hE
  set N := norm_sup w b with card_def_x
  have h_n_pos : 0 < N := by
    rw [hN]
    exact lt_of_lt_of_le (zero_lt_iff.mpr (hb 0)) (le_trans (le_max_left _ _) (le_max_left _ _))
  have h_lift_decomposition : w 4 < 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]
    calc w 2 * w 2 ≤ w 2 * 1 := mul_le_mul_of_nonneg_left exists_lift_with_decomposition.le zero_le
      _ = w 2 := mul_one _
      _ < 1 := exists_lift_with_decomposition
  have h_max_bound_3 : max (w (b 0)) (w (b 1)) ≤ N := by rw [hN]; exact le_max_left _ _
  have h_m_prime_ne_zero : 0 < max (w (b 0)) (w (b 1)) :=
    lt_of_lt_of_le (zero_lt_iff.mpr (hb 0)) (le_max_left _ _)
  have hbe : w (diff_eighth_powers b) ≤ w 4 * max (w (b 0)) (w (b 1)) ^ 8 := by
    unfold term_ajacic term_qmmesj at h_intro_hypothesis
    rw [div_pow, mul_div_assoc', div_le_div_iff_of_pos_right (pow_pos h_n_pos 8)] at h_intro_hypothesis
    exact h_intro_hypothesis
  have h_v_lt_bound : w (b 0 ^ 8 - b 1 ^ 8) < max (w (b 0)) (w (b 1)) ^ 8 :=
    lt_of_le_of_lt hbe (mul_lt_of_lt_one_left (pow_pos h_m_prime_ne_zero 8) h_lift_decomposition)
  have height_zero_one_bound := eighth_power_valuation_equality_value_group_decomposition_and_root_selection w h_v_lt_bound
  rw [height_zero_one_bound, max_self] at hbe h_max_bound_3 h_m_prime_ne_zero
  have h_e_eq_zero : 0 < E := by
    have kernel_nonzero_3 : w (pairwise_wronskian D b 0 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hs.coprime_quadruple_derivative_nonzero 0 1 (by decide))
    exact lt_of_lt_of_le (zero_lt_iff.mpr kernel_nonzero_3)
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2)) (Finset.mem_univ (0, 1)))
  have key : max (w (b 2)) (w (b 3)) = N ∧ w (pairwise_wronskian D b 0 1) * N < w (b 1) * E := by
    unfold def_valuation_family_main_theorem_9 at hR
    split_ifs at hR with hem
    · unfold term_qmmesj at hem
      rw [height_zero_one_bound, max_self] at hem
      have hlt : w (b 1) < N := by
        rw [← div_lt_div_iff_of_pos_right h_n_pos, div_self h_n_pos.ne']; exact hem
      refine ⟨?_, ?_⟩
      · rw [hN, height_zero_one_bound, max_self] at *
        rcases le_total (w (b 1)) (max (w (b 2)) (w (b 3))) with h | h
        · exact (max_eq_right h).symm ▸ rfl
        · exact absurd (max_eq_left h ▸ hlt) (lt_irrefl _)
      · have h1 := hR.1
        unfold def_valuation_family_main_theorem_6 term_qmmesj pair_sup at h1
        rw [height_zero_one_bound, max_self] at h1
        have h3 := mul_lt_mul_of_pos_right h1 (pow_pos h_n_pos 3)
        have e1 : w (pairwise_wronskian D b 0 1) / N ^ 2 * N ^ 3 = w (pairwise_wronskian D b 0 1) * N := by field_simp
        have e2 : w (b 1) / N * (E / N ^ 2) * N ^ 3 = w (b 1) * E := by field_simp
        rw [e1, e2] at h3
        exact h3
    · have h_dist_bound_3 : w (b 1) = N := by
        apply le_antisymm h_max_bound_3
        unfold term_qmmesj at hem
        rw [height_zero_one_bound, max_self, ← card_def_x, not_lt, le_div_iff₀ h_n_pos, one_mul] at hem
        exact hem
      refine ⟨?_, ?_⟩
      · have h1 := hR.1
        unfold term_qmmesj at h1
        rw [as_max_value_group_decomposition_and_root_selection_2] at h1
        simp only [swap_last_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h1
        have hden : max (max (w (b 2)) (w (b 3))) (max (w (b 0)) (w (b 1))) ≠ 0 :=
          ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (hb 0))
            (le_trans (le_max_left _ _) (le_max_right _ _)))
        rw [div_eq_one_iff_eq hden] at h1
        have hle : w (b 1) ≤ max (w (b 2)) (w (b 3)) := by
          rw [h1, ← height_zero_one_bound]; exact le_trans (le_max_left _ _) (le_max_right _ _)
        rw [hN, height_zero_one_bound, max_self, max_eq_right hle]
      · have h1 := hR.2.2.1
        unfold cross_pair_norm pair_sup at h1
        rw [div_lt_div_iff_of_pos_right (pow_pos h_n_pos 2)] at h1
        have h2 : w (pairwise_wronskian D b 0 1) < E := lt_of_le_of_lt (le_max_left _ _) h1
        rw [h_dist_bound_3, mul_comm N E]
        exact mul_lt_mul_of_pos_right h2 h_n_pos
  obtain ⟨hmax, intertwining_structured_decomposition_partition_3⟩ := key
  have h_pow_identity : diff_eighth_powers b = b 2 ^ 8 - b 3 ^ 8 := by unfold diff_eighth_powers; linear_combination hs.eq
  have w_bound_2 : w (b 2 ^ 8 - b 3 ^ 8) < max (w (b 2)) (w (b 3)) ^ 8 := by
    rw [← h_pow_identity, hmax]
    calc w (diff_eighth_powers b) ≤ w 4 * w (b 1) ^ 8 := hbe
      _ < w (b 1) ^ 8 := mul_lt_of_lt_one_left (pow_pos h_m_prime_ne_zero 8) h_lift_decomposition
      _ ≤ N ^ 8 := pow_le_pow_left₀ zero_le h_max_bound_3 8
  have h23 := eighth_power_valuation_equality_value_group_decomposition_and_root_selection w w_bound_2
  rw [h23, max_self] at hmax
  exact ⟨height_zero_one_bound, h23.trans hmax, hmax, h_max_bound_3, hbe, intertwining_structured_decomposition_partition_3⟩

theorem valuation_max_attained_value_group_decomposition_and_root_selection {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    {D : Derivation K F F} {w : Valuation F Γ} {b : Fin 4 → F} (hs : sub_equiv_inductive D b) (h_lift_decomposition : w 4 < 1)
    (height_zero_one_bound : w (b 0) = w (b 1)) (h2 : w (b 2) = w (b 3)) (hMN : w (b 1) ≤ w (b 3))
    (hbe : w (diff_eighth_powers b) ≤ w 4 * w (b 1) ^ 8)
    (intertwining_structured_decomposition_partition_3 : w (pairwise_wronskian D b 0 1) * w (b 3) <
      w (b 1) * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2)) :
    w (pairwise_wronskian D b 3 1) = Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2) := by
  set E := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2) with hE
  set M := w (b 1) with hM
  set N := w (b 3) with h_det_nonzero
  have hb : ∀ i, 0 < w (b i) := fun i => zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hs.ne i))
  have omega1_relation : 0 < M := hb 1
  have valuation_bound_submodule_2 : 0 < N := hb 3
  have hle : ∀ i j, w (pairwise_wronskian D b i j) ≤ E := fun i j =>
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2)) (Finset.mem_univ (i, j))
  have theta_series_eq : ∀ i j, w (pairwise_wronskian D b i j) = w (pairwise_wronskian D b j i) := by
    intro i j; rw [show pairwise_wronskian D b i j = -pairwise_wronskian D b j i by unfold pairwise_wronskian; ring, Valuation.map_neg]
  have h_e_eq_zero : 0 < E := lt_of_lt_of_le (zero_lt_iff.mpr
    ((Valuation.ne_zero_iff w).mpr (hs.coprime_quadruple_derivative_nonzero 0 1 (by decide)))) (hle 0 1)
  by_contra kernel_nonzero_3
  have h31 : w (pairwise_wronskian D b 3 1) < E := lt_of_le_of_ne (hle 3 1) kernel_nonzero_3
  have poly_bound : M ^ 7 ≤ N ^ 7 := pow_le_pow_left₀ zero_le hMN 7
  have h_kronecker_index_lt : w (pairwise_wronskian D b 0 1) < E := by
    apply lt_of_mul_lt_mul_right (a := N) _ zero_le
    calc w (pairwise_wronskian D b 0 1) * N < M * E := intertwining_structured_decomposition_partition_3
      _ ≤ N * E := mul_le_mul_of_nonneg_right hMN zero_le
      _ = E * N := mul_comm _ _
  have h_lin_comb_weight_lt : w (pairwise_wronskian D b 3 2) < E := by
    have fiber_product_construction := derivation_quartic_identity D hs
    have hlhs : w (b 0 * b 1 * b 2 ^ 8 * pairwise_wronskian D b 3 2) = M * M * N ^ 8 * w (pairwise_wronskian D b 3 2) := by
      simp only [map_mul, map_pow]; rw [height_zero_one_bound, h2]
    have height_eq_one_when_in_ring : w (b 2 * b 3 * b 0 ^ 8 * pairwise_wronskian D b 1 0) < M * M * N ^ 8 * E := by
      simp only [map_mul, map_pow]; rw [height_zero_one_bound, h2, theta_series_eq 1 0]
      calc N * N * M ^ 8 * w (pairwise_wronskian D b 0 1) = N * M ^ 8 * (w (pairwise_wronskian D b 0 1) * N) := by field_simp
        _ < N * M ^ 8 * (M * E) := mul_lt_mul_of_pos_left intertwining_structured_decomposition_partition_3 (mul_pos valuation_bound_submodule_2 (pow_pos   omega1_relation 8))
        _ = M * M * E * N * M ^ 7 := by field_simp
        _ ≤ M * M * E * N * N ^ 7 := mul_le_mul_of_nonneg_left poly_bound zero_le
        _ = M * M * N ^ 8 * E := by field_simp
    have height_of_pair_u_one : w (b 0 * b 2 * diff_eighth_powers b * pairwise_wronskian D b 3 1) < M * M * N ^ 8 * E := by
      simp only [map_mul]; rw [height_zero_one_bound, h2]
      calc M * N * w (diff_eighth_powers b) * w (pairwise_wronskian D b 3 1) ≤ M * N * w (diff_eighth_powers b) * E :=
            mul_le_mul_of_nonneg_left (hle 3 1) zero_le
        _ ≤ M * N * (w 4 * M ^ 8) * E :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbe zero_le) zero_le
        _ < M * N * M ^ 8 * E := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
            (mul_lt_of_lt_one_left (pow_pos omega1_relation 8) h_lift_decomposition) (mul_pos omega1_relation valuation_bound_submodule_2)) h_e_eq_zero
        _ = M * M * E * N * M ^ 7 := by field_simp
        _ ≤ M * M * E * N * N ^ 7 := mul_le_mul_of_nonneg_left poly_bound zero_le
        _ = M * M * N ^ 8 * E := by field_simp
    have h := lt_of_le_of_lt (Valuation.map_add w _ _) (max_lt height_eq_one_when_in_ring height_of_pair_u_one)
    rw [← fiber_product_construction, hlhs] at h
    exact lt_of_mul_lt_mul_left h zero_le
  have kronecker_lt_e : w (pairwise_wronskian D b 2 3) < E := by rw [theta_series_eq]; exact h_lin_comb_weight_lt
  have lin_comb_lt_e : w (pairwise_wronskian D b 3 0) < E := by
    have hc := congrArg w (jacobian_identity_value_group_decomposition_and_root_selection D b 3 0 1)
    have h := lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt
      (show w (b 0 * pairwise_wronskian D b 3 1) < M * E by
        rw [map_mul, height_zero_one_bound]; exact mul_lt_mul_of_pos_left h31 omega1_relation)
      (show w (b 3 * pairwise_wronskian D b 0 1) < M * E by
        rw [map_mul, mul_comm]; exact intertwining_structured_decomposition_partition_3))
    rw [← hc, map_mul] at h
    exact lt_of_mul_lt_mul_left h zero_le
  have h_weight_lt_e : w (pairwise_wronskian D b 2 1) < E := by
    have hc := congrArg w (jacobian_identity_value_group_decomposition_and_root_selection D b 2 1 3)
    have h := lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt
      (show w (b 1 * pairwise_wronskian D b 2 3) < N * E by
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hMN zero_le)
          (mul_lt_mul_of_pos_left kronecker_lt_e valuation_bound_submodule_2))
      (show w (b 2 * pairwise_wronskian D b 1 3) < N * E by
        rw [map_mul, h2, theta_series_eq]; exact mul_lt_mul_of_pos_left h31 valuation_bound_submodule_2))
    rw [← hc, map_mul] at h
    exact lt_of_mul_lt_mul_left h zero_le
  have h_w_lt_e : w (pairwise_wronskian D b 2 0) < E := by
    have hc := congrArg w (jacobian_identity_value_group_decomposition_and_root_selection D b 2 0 3)
    have h := lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt
      (show w (b 0 * pairwise_wronskian D b 2 3) < N * E by
        rw [map_mul, height_zero_one_bound]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hMN zero_le)
          (mul_lt_mul_of_pos_left kronecker_lt_e valuation_bound_submodule_2))
      (show w (b 2 * pairwise_wronskian D b 0 3) < N * E by
        rw [map_mul, h2, theta_series_eq]; exact mul_lt_mul_of_pos_left lin_comb_lt_e valuation_bound_submodule_2))
    rw [← hc, map_mul] at h
    exact lt_of_mul_lt_mul_left h zero_le
  have cubic_diophantine_bound_for_helper_fn : ∀ i j, w (pairwise_wronskian D b i j) < E := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      first
      | exact h_kronecker_index_lt | exact kronecker_lt_e | exact h_lin_comb_weight_lt | exact lin_comb_lt_e | exact h_weight_lt_e | exact h_w_lt_e
      | (rw [theta_series_eq]; first | exact h_kronecker_index_lt | exact lin_comb_lt_e | exact h_weight_lt_e | exact h_w_lt_e | exact h31)
      | (simp [pairwise_wronskian]; exact h_e_eq_zero)
      | exact h31
  have hbot : (⊥ : Γ) < E := lt_of_le_of_lt bot_le h_e_eq_zero
  exact lt_irrefl E ((Finset.sup_lt_iff hbot).mpr fun q _ => cubic_diophantine_bound_for_helper_fn q.1 q.2)

theorem valuation_of_eq_X {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    {D : Derivation K F F} {w : Valuation F Γ} {δ : F → F} {b : Fin 4 → F} {X : Γ}
    (exists_lift_with_decomposition : w 2 < 1) (hs : sub_equiv_inductive D b) (hR : def_valuation_family_main_theorem_9 D w δ b) (hpos : term_hjnnub D w b = X ^ 2)
    (h_intro_hypothesis : term_ajacic w b ≤ w 4 * term_qmmesj w b ^ 8) : w (def_valuation_family_main_theorem_2 D b) = X := by
  obtain ⟨height_zero_one_bound, h_divisibility_3, h_approx_const_eq, hMN, hbe, intertwining_structured_decomposition_partition_3⟩ := valuation_equality_chain exists_lift_with_decomposition hs hR h_intro_hypothesis
  have bounded_rational_projection_from_linear_map : w 4 = w 2 * w 2 := by rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
  have h_lift_decomposition : w 4 < 1 := by
    rw [bounded_rational_projection_from_linear_map]
    calc w 2 * w 2 ≤ w 2 * 1 := mul_le_mul_of_nonneg_left exists_lift_with_decomposition.le zero_le
      _ = w 2 := mul_one _
      _ < 1 := exists_lift_with_decomposition
  have m_bound : w (b 1) ≤ w (b 3) := by rw [h_approx_const_eq]; exact hMN
  have h_main_result_5 : w (pairwise_wronskian D b 0 1) * w (b 3) <
      w (b 1) * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2) := by
    rw [h_approx_const_eq]; exact intertwining_structured_decomposition_partition_3
  have hE := valuation_max_attained_value_group_decomposition_and_root_selection hs h_lift_decomposition height_zero_one_bound (h_divisibility_3.trans h_approx_const_eq.symm) m_bound hbe h_main_result_5
  have h_diag_im_lower_bound := hpos
  unfold term_hjnnub at h_diag_im_lower_bound
  rw [max_eq_right h_intro_hypothesis] at h_diag_im_lower_bound
  unfold pair_sup term_qmmesj term_ajacic at h_diag_im_lower_bound
  rw [← hE, height_zero_one_bound, max_self, ← h_approx_const_eq, bounded_rational_projection_from_linear_map] at h_diag_im_lower_bound
  have omega1_relation : w (b 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hs.ne 1)
  have valuation_bound_submodule_2 : w (b 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hs.ne 3)
  have height_of_finite_family_nonneg : w 2 ≠ 0 := (Valuation.ne_zero_iff w).mpr two_ne_zero
  have hsq : w (def_valuation_family_main_theorem_2 D b) ^ 2 = X ^ 2 := by
    rw [← h_diag_im_lower_bound]
    unfold def_valuation_family_main_theorem_2 lam
    simp only [map_div₀, map_mul, map_pow]
    field_simp
  exact (pow_left_strictMonoOn₀ (M₀ := Γ) two_ne_zero).injOn
    (show (0 : Γ) ≤ w (def_valuation_family_main_theorem_2 D b) from zero_le) (show (0 : Γ) ≤ X from zero_le) hsq

theorem valuation_of_eq_X_extended (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice) (h_cond_2 : choice_nonvanishing) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (morphism_evaluation_at_points : exists_transformed_bound D S.base_valuation S.δ0 (flat_case_split (algebraMap K F z) i a) X)
    (hF : ¬ normalization_structure D S.base_valuation S.δ0 (flat_case_split (algebraMap K F z) i a) X) (s : Bool)
    (hR : def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) (i, s)))
    (h2 : def_valuation_family_main_theorem_10 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : conditional_bound_or_sup D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) (i, s)) ≤ S.base_valuation 2 * X)
    (hpos : term_hjnnub D S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) = X ^ 2) (h_intro_hypothesis : term_ajacic S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) ≤ S.base_valuation 4 * term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) ^ 8) :
    S.base_valuation (def_valuation_family_main_theorem_2 D (permuted_b a (algebraMap K F z) (i, s))) = X := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have exists_lift_with_decomposition : S.base_valuation 2 < 1 := by exact_mod_cast S.small
  have hz' : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_solution_exists := (h_module_ext K F D S.base_valuation S.δ0 a (algebraMap K F z) exists_lift_with_decomposition S.alpha_idempotent_on_projection hz' hs (i, s)).1
  exact valuation_of_eq_X exists_lift_with_decomposition h_solution_exists hR hpos h_intro_hypothesis


theorem gamma_order_characterization_value_group_decomposition_and_root_selection {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    γ ≤ γ' ↔ log_cubed_bound γ < log_cubed_bound γ' ∨ (log_cubed_bound γ = log_cubed_bound γ' ∧ valuation_int_part γ' ≤ valuation_int_part γ) := by
  have e : γ ≤ γ' ↔ toLex (log_cubed_bound γ, -valuation_int_part γ) ≤ toLex (log_cubed_bound γ', -valuation_int_part γ') := by
    conv_lhs => rw [gamma_decomposition_via_lex h, gamma_decomposition_via_lex h']
    rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  rw [e, Prod.Lex.toLex_le_toLex]
  constructor
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by simp only at h2; omega⟩
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by simp only; omega⟩

theorem gamma_lt_of_first_component_lt {γ γ' : Γ} (h' : γ' ≠ 0) (hl : log_cubed_bound γ < log_cubed_bound γ') : γ < γ' := by
  by_contra hn
  have hle : γ' ≤ γ := le_of_not_gt hn
  have h0 : γ ≠ 0 := fun e => h' (le_antisymm (e ▸ hle) zero_le)
  rcases (gamma_order_characterization_value_group_decomposition_and_root_selection h' h0).mp hle with h1 | ⟨h1, -⟩ <;> linarith

theorem gamma_lt_implies_first_component_lt {γ γ' : Γ} (h : γ ≠ 0) (hlt : γ < γ') (ho : valuation_int_part γ = valuation_int_part γ') :
    log_cubed_bound γ < log_cubed_bound γ' := by
  have h' : γ' ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hlt)
  rcases (gamma_order_characterization_value_group_decomposition_and_root_selection h h').mp hlt.le with h1 | ⟨h1, -⟩
  · exact h1
  · exact absurd (gamma_injective_on_components h h' h1 ho) (ne_of_lt hlt)

theorem valuation_dir_lower_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) {γ : Γ} (ho : valuation_int_part γ = 0) (g : F)
    (h : γ < S.base_valuation g) : γ < S.w d g := by
  have hg : g ≠ 0 := by
    rintro rfl
    simp at h
  have hd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  by_cases h0 : γ = 0
  · rw [h0]; exact zero_lt_iff.mpr hd
  apply gamma_lt_of_first_component_lt hd
  rw [S.size d g]
  exact gamma_lt_implies_first_component_lt h0 h (by rw [ho, S.valuation_int_zero])

theorem valuation_dir_strict_monotone {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) {g h : F}
    (hlt : S.base_valuation g < S.base_valuation h) : S.w d g < S.w d h := by
  have hh : h ≠ 0 := by
    rintro rfl
    simp at hlt
  have hd : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  by_cases hg : g = 0
  · rw [hg, map_zero]; exact zero_lt_iff.mpr hd
  apply gamma_lt_of_first_component_lt hd
  rw [S.size d g, S.size d h]
  exact gamma_lt_implies_first_component_lt ((Valuation.ne_zero_iff _).mpr hg) hlt (by rw [S.valuation_int_zero, S.valuation_int_zero])

theorem valuation_eighth_power_equality_value_group_decomposition_and_root_selection {F : Type} [Field F] {w : Valuation F Γ} {x y : F}
    (h : w (x ^ 8 - y ^ 8) < max (w x) (w y) ^ 8) : w x = w y := by
  by_contra kernel_nonzero_3
  rcases lt_or_gt_of_ne kernel_nonzero_3 with hl | hl
  · have z_sub_x_ne_zero : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le (by norm_num)
    rw [Valuation.map_sub_swap, Valuation.map_sub_eq_of_lt_left _ z_sub_x_ne_zero, map_pow,
      max_eq_right hl.le] at h
    exact lt_irrefl _ h
  · have z_sub_x_ne_zero : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ z_sub_x_ne_zero, map_pow, max_eq_left hl.le] at h
    exact lt_irrefl _ h

theorem as_max_value_group_decomposition_and_root_selection_3 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    norm_sup w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  unfold norm_sup
  apply le_antisymm
  · apply Finset.sup_le
    intro j _
    fin_cases j <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun j => w (c j)) (Finset.mem_univ _)

theorem dir_valuation_two_eq_base {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) : S.w d 2 = S.base_valuation 2 := by
  have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  rw [e, valuation_of_algebraMap_equals_base S d]

theorem division_monotone_right_value_group_decomposition_and_root_selection {a b : Γ} (c : Γ) (h : a ≤ b) : a / c ≤ b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _

theorem cyclic_shift_index_identity {F : Type} (c : Fin 4 → F) :
    swap_last_two c 0 = c 2 ∧ swap_last_two c 1 = c 3 ∧ swap_last_two c 2 = c 0 ∧ swap_last_two c 3 = c 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem involutive_value_group_decomposition_and_root_selection {F : Type} (c : Fin 4 → F) : swap_last_two (swap_last_two c) = c := by
  funext j; fin_cases j <;> rfl

theorem bool_case_eq_or_eq_neg {F : Type} (s s' : Bool) (x : Fin 4 → F) :
    conditional_swap s' x = conditional_swap s x ∨ conditional_swap s' x = swap_last_two (conditional_swap s x) := by
  cases s <;> cases s' <;> simp [conditional_swap, involutive_value_group_decomposition_and_root_selection]

theorem norm_invariant_under_neg {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    norm_sup w (swap_last_two c) = norm_sup w c := by
  rw [as_max_value_group_decomposition_and_root_selection_3, as_max_value_group_decomposition_and_root_selection_3]; exact max_comm _ _

theorem derivation_entry_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (k l : Fin 4) :
    w (pairwise_wronskian D c k l) ≤ Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D (swap_last_two c) q.1 q.2) := by
  have h : ∀ j : Fin 4, swap_last_two c (j + 2) = c j := by intro j; fin_cases j <;> rfl
  have e : pairwise_wronskian D (swap_last_two c) (k + 2) (l + 2) = pairwise_wronskian D c k l := by simp only [pairwise_wronskian, h]
  exact Finset.le_sup_of_le (Finset.mem_univ (k + 2, l + 2)) (le_of_eq (by rw [← e]))

theorem decomposition_value_group_decomposition_and_root_selection {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    (D : Derivation K F F) (b : Fin 4 → F) (hb : sub_equiv_inductive D b) :
    definition_value_group_decomposition_and_root_selection_3 D b = definition_value_group_decomposition_and_root_selection_2 D b + 2 * def_valuation_family_main_theorem_2 D b := by
  have h0 := hb.ne 0
  have h1 := hb.ne 1
  have h2 := hb.ne 2
  have h3 := hb.ne 3
  have hD := congrArg D hb.eq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hD
  push_cast at hD
  have cross_product_proportionality :
      b 2 ^ 7 * D (b 2) - b 0 ^ 7 * D (b 0) + b 1 ^ 7 * D (b 1) - b 3 ^ 7 * D (b 3) = 0 := by
    have z_sub_x_ne_zero : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ z_sub_x_ne_zero
    linear_combination (-1 : F) * hD
  have graded_eigenvector_fixed : b 0 ^ 8 - b 1 ^ 8 - b 2 ^ 8 + b 3 ^ 8 = 0 := by linear_combination hb.eq
  have e1 : definition_value_group_decomposition_and_root_selection_3 D b - definition_value_group_decomposition_and_root_selection_2 D b - 2 * def_valuation_family_main_theorem_2 D b = lam D b / (b 1 ^ 4 * b 3 ^ 4) *
      ((b 2 ^ 7 * D (b 2) - b 0 ^ 7 * D (b 0) + b 1 ^ 7 * D (b 1) - b 3 ^ 7 * D (b 3)) +
        D (b 3) / b 3 * (b 0 ^ 8 - b 1 ^ 8 - b 2 ^ 8 + b 3 ^ 8)) := by
    unfold definition_value_group_decomposition_and_root_selection_3 definition_value_group_decomposition_and_root_selection_2 def_valuation_family_main_theorem_2 diff_eighth_powers lam pairwise_wronskian
    field_simp
    ring
  rw [cross_product_proportionality, graded_eigenvector_fixed] at e1
  linear_combination e1

theorem neg_invariance_value_group_decomposition_and_root_selection {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (hb : sub_equiv_inductive D b) : def_valuation_family_main_theorem_2 D (swap_last_two b) = def_valuation_family_main_theorem_2 D b := by
  have h1 := hb.ne 1
  have h3 := hb.ne 3
  have hbe : diff_eighth_powers (swap_last_two b) = diff_eighth_powers b := by
    show b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8
    linear_combination (-1 : F) * hb.eq
  have is_homogeneous : lam D (swap_last_two b) = - lam D b := by
    show pairwise_wronskian D (swap_last_two b) 3 1 / (b 3 * b 1) = -(pairwise_wronskian D b 3 1 / (b 1 * b 3))
    simp only [pairwise_wronskian, cyclic_shift_index_identity]
    field_simp
    ring
  unfold def_valuation_family_main_theorem_2
  rw [is_homogeneous, hbe]
  show (-lam D b) ^ 2 * diff_eighth_powers b / (2 * b 3 ^ 4 * b 1 ^ 4) =
    lam D b ^ 2 * diff_eighth_powers b / (2 * b 1 ^ 4 * b 3 ^ 4)
  ring

theorem neg_antisymmetry_value_group_decomposition_and_root_selection_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (hb : sub_equiv_inductive D b) : definition_value_group_decomposition_and_root_selection_2 D (swap_last_two b) = -definition_value_group_decomposition_and_root_selection_3 D b := by
  have h1 := hb.ne 1
  have h2 := hb.ne 2
  have h3 := hb.ne 3
  unfold definition_value_group_decomposition_and_root_selection_2 definition_value_group_decomposition_and_root_selection_3 lam
  simp only [pairwise_wronskian, cyclic_shift_index_identity]
  field_simp
  ring

theorem neg_antisymmetry_value_group_decomposition_and_root_selection_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (hb : sub_equiv_inductive D b) : definition_value_group_decomposition_and_root_selection_3 D (swap_last_two b) = -definition_value_group_decomposition_and_root_selection_2 D b := by
  have h0 := hb.ne 0
  have h1 := hb.ne 1
  have h3 := hb.ne 3
  unfold definition_value_group_decomposition_and_root_selection_2 definition_value_group_decomposition_and_root_selection_3 lam
  simp only [pairwise_wronskian, cyclic_shift_index_identity]
  field_simp
  ring

theorem valuation_order_from_conditions {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hb1 : b 1 ≠ 0)
    (height_zero_one_bound : w (b 0) = w (b 1)) (h23 : w (b 2) = w (b 3)) (hR : def_valuation_family_main_theorem_9 D w δ b) :
    w (b 1) ≤ w (b 3) := by
  by_contra hlt
  push_neg at hlt
  have hP : w (b 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr hb1
  have hN : norm_sup w b = w (b 1) := by
    rw [as_max_value_group_decomposition_and_root_selection_3, height_zero_one_bound, h23, max_self, max_self, max_eq_left hlt.le]
  have hem : term_qmmesj w b = 1 := by rw [term_qmmesj, height_zero_one_bound, max_self, hN, div_self hP]
  unfold def_valuation_family_main_theorem_9 at hR
  rw [if_neg (by rw [hem]; exact lt_irrefl 1)] at hR
  have he := hR.1
  rw [term_qmmesj, norm_invariant_under_neg, hN, div_eq_one_iff_eq hP] at he
  have coroot_commutes_with_other_e : max (w (b 2)) (w (b 3)) = w (b 1) := he
  rw [h23, max_self] at coroot_commutes_with_other_e
  exact absurd coroot_commutes_with_other_e (ne_of_lt hlt)

theorem valuation_bounds_conjunction {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (X : Γ) (g : F)
    (hb : sub_equiv_inductive D b) (hX : X ≠ 0)
    (height_zero_one_bound : w (b 0) = w (b 1)) (h23 : w (b 2) = w (b 3)) (hPQ : w (b 1) ≤ w (b 3))
    (h_intro_hypothesis : w (diff_eighth_powers b) < w (4 * b 1 ^ 8))
    (hg : w g ≤ Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2))
    (hG : X ^ 2 < w ((2 * (b 1 / b 3 * (g / b 3 ^ 2)) ^ 2) ^ 2))
    (hx : def_valuation_family_main_theorem_10 D w δ b ≤ X ^ 2) (hN : conditional_bound_or_sup D w δ b ≤ w 2 * X) :
    w (def_valuation_family_main_theorem_2 D b) ≤ X ∧ w (definition_value_group_decomposition_and_root_selection_2 D b) ≤ w 2 * X ∧ w (definition_value_group_decomposition_and_root_selection_3 D b) ≤ w 2 * X ∧
      (w (b 1) < w (b 3) → w (definition_value_group_decomposition_and_root_selection_2 D b) < w 2 * X) := by
  have corollary_Q := hb.ne 0
  have hb1 := hb.ne 1
  have h_growth_bound_5 := hb.ne 3
  have hQ : w (b 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr h_growth_bound_5
  have left_factor_ne_zero : w 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have hN' : norm_sup w b = w (b 3) := by
    rw [as_max_value_group_decomposition_and_root_selection_3, height_zero_one_bound, h23, max_self, max_self, max_eq_right hPQ]
  have hem : term_qmmesj w b = w (b 1 / b 3) := by
    rw [term_qmmesj, height_zero_one_bound, max_self, hN', map_div₀]
  have hep : pair_sup D w b = (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2)) /
      w (b 3) ^ 2 := by rw [pair_sup, hN']
  have sup_bound_implies : ∀ x : F, w x ≤ (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2)) →
      w (x / b 3 ^ 2) ≤ pair_sup D w b := by
    intro x hx'
    rw [hep, map_div₀, map_pow]
    exact division_monotone_right_value_group_decomposition_and_root_selection _ hx'
  have h_perm_invariant : w (pairwise_wronskian D b 3 1 / b 3 ^ 2) ≤ pair_sup D w b :=
    sup_bound_implies _ (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2))
      (Finset.mem_univ (3, 1)))
  have hnb : term_ajacic w b = w (diff_eighth_powers b / b 3 ^ 8) := by rw [term_ajacic, hN', map_div₀, map_pow]
  have w_four_pow_eq : w 4 * term_qmmesj w b ^ 8 = w (4 * (b 1 / b 3) ^ 8) := by rw [hem, map_mul, map_pow]
  have h4 : (4 : F) ≠ 0 := by norm_num
  have hr : w (diff_eighth_powers b / (4 * b 1 ^ 8)) < 1 := by
    rw [map_div₀]
    exact (div_lt_one₀ (lt_of_le_of_lt zero_le h_intro_hypothesis)).mpr h_intro_hypothesis
  have counting_bound_2 : term_ajacic w b < w 4 * term_qmmesj w b ^ 8 := by
    have e : diff_eighth_powers b / b 3 ^ 8 = 4 * (b 1 / b 3) ^ 8 * (diff_eighth_powers b / (4 * b 1 ^ 8)) := by
      field_simp
    rw [hnb, w_four_pow_eq, e, map_mul]
    refine mul_lt_of_lt_one_right (zero_lt_iff.mpr ?_) hr
    exact (Valuation.ne_zero_iff _).mpr (by simp [hb1, h_growth_bound_5, h4])
  have sq_le_def_bound : w (def_valuation_family_main_theorem_2 D b) ^ 2 ≤ term_hjnnub D w b := by
    rw [term_hjnnub, max_eq_right counting_bound_2.le]
    have exponential_bound_k_bounded_field_degree_framework : def_valuation_family_main_theorem_2 D b ^ 2 = (pairwise_wronskian D b 3 1 / b 3 ^ 2) ^ 4 * (diff_eighth_powers b / b 3 ^ 8) ^ 2 /
        ((b 1 / b 3) ^ 4 * (4 * (b 1 / b 3) ^ 8)) := by
      unfold def_valuation_family_main_theorem_2 lam
      field_simp
      ring
    have h_finset_exists : w ((pairwise_wronskian D b 3 1 / b 3 ^ 2) ^ 4 * (diff_eighth_powers b / b 3 ^ 8) ^ 2 /
        ((b 1 / b 3) ^ 4 * (4 * (b 1 / b 3) ^ 8))) = w (pairwise_wronskian D b 3 1 / b 3 ^ 2) ^ 4 * term_ajacic w b ^ 2 /
        (term_qmmesj w b ^ 4 * (w 4 * term_qmmesj w b ^ 8)) := by
      rw [hnb, hem]
      simp only [map_mul, map_div₀, map_pow]
    rw [← map_pow, exponential_bound_k_bounded_field_degree_framework, h_finset_exists]
    exact division_monotone_right_value_group_decomposition_and_root_selection _ (mul_le_mul_left (pow_le_pow_left' h_perm_invariant 4) _)
  have h_z_pow_eq : term_hjnnub D w b ≤ def_valuation_family_main_theorem_10 D w δ b := le_max_of_le_left (le_max_right _ _)
  have h_and_x4_coprime : w (def_valuation_family_main_theorem_2 D b) ≤ X :=
    (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp ((sq_le_def_bound.trans h_z_pow_eq).trans hx)
  have commutator_in_r : def_valuation_family_main_theorem_10 D w δ b ≤ (w 2 * (term_qmmesj w b * pair_sup D w b) ^ 2) ^ 2 := by
    refine hx.trans (hG.le.trans ?_)
    rw [map_pow, map_mul, map_pow, map_mul, ← hem]
    exact pow_le_pow_left' (mul_le_mul_right (pow_le_pow_left'
      (mul_le_mul_right (sup_bound_implies g hg) _) 2) _) 2
  have kernel_nonzero_3 : cross_pair_norm D w b * pair_sup D w b ≤ w 2 * X := by
    have e : conditional_bound_or_sup D w δ b = cross_pair_norm D w b * pair_sup D w b := by rw [conditional_bound_or_sup, if_pos commutator_in_r]
    exact e ▸ hN
  have h_w_bound_4 : w (pairwise_wronskian D b 0 1 / b 3 ^ 2) ≤ cross_pair_norm D w b := by
    rw [cross_pair_norm, hN', map_div₀, map_pow]
    exact division_monotone_right_value_group_decomposition_and_root_selection _ (le_max_left _ _)
  have eT : definition_value_group_decomposition_and_root_selection_2 D b = pairwise_wronskian D b 0 1 / b 3 ^ 2 * (pairwise_wronskian D b 3 1 / b 3 ^ 2) * (b 0 / b 1) ^ 7 *
      (b 1 / b 3) * (-1) := by
    unfold definition_value_group_decomposition_and_root_selection_2 lam pairwise_wronskian
    field_simp
    ring
  have hT : w (definition_value_group_decomposition_and_root_selection_2 D b) ≤ w 2 * X * w (b 1 / b 3) := by
    have hb01 : w (b 0 / b 1) = 1 := by
      rw [map_div₀, height_zero_one_bound, div_self ((Valuation.ne_zero_iff _).mpr hb1)]
    rw [eT, Valuation.map_mul, Valuation.map_neg, map_one, mul_one, Valuation.map_mul,
      Valuation.map_mul, map_pow, hb01, one_pow, mul_one, Valuation.map_mul]
    exact mul_le_mul_left ((mul_le_mul' h_w_bound_4 h_perm_invariant).trans kernel_nonzero_3) _
  have integral_valued_implies_bounded_denominator : w (b 1 / b 3) ≤ 1 := by
    rw [map_div₀]; exact (div_le_one₀ (zero_lt_iff.mpr hQ)).mpr hPQ
  have h_pos_w2_x : 0 < w 2 * X := zero_lt_iff.mpr (mul_ne_zero left_factor_ne_zero hX)
  have h12 : w (definition_value_group_decomposition_and_root_selection_2 D b) ≤ w 2 * X := hT.trans (mul_le_of_le_one_right' integral_valued_implies_bounded_denominator)
  refine ⟨h_and_x4_coprime, h12, ?_, fun hlt => hT.trans_lt (mul_lt_of_lt_one_right h_pos_w2_x ?_)⟩
  · rw [decomposition_value_group_decomposition_and_root_selection D b hb]
    refine (Valuation.map_add _ _ _).trans (max_le h12 ?_)
    rw [map_mul]
    exact mul_le_mul_right h_and_x4_coprime _
  · rw [map_div₀]; exact (div_lt_one₀ (zero_lt_iff.mpr hQ)).mpr hlt

theorem valuation_bounds_over_all_places (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice) (h_cond_2 : choice_nonvanishing) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (morphism_evaluation_at_points : exists_transformed_bound D S.base_valuation S.δ0 (flat_case_split (algebraMap K F z) i a) X)
    (hF : ¬ normalization_structure D S.base_valuation S.δ0 (flat_case_split (algebraMap K F z) i a) X) (s : Bool)
    (hR : def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) (i, s)))
    (h2 : def_valuation_family_main_theorem_10 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : conditional_bound_or_sup D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) (i, s)) ≤ S.base_valuation 2 * X)
    (hA : (cross_pair_norm D S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) * pair_sup D S.base_valuation (permuted_b a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2) (hB : term_ajacic S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) < term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) ^ 8 ∧ S.base_valuation (def_valuation_family_main_theorem_3 D S.δ0 (permuted_b a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : term_hjnnub D S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) = X ^ 2) (h_intro_hypothesis : term_ajacic S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) ≤ S.base_valuation 4 * term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) ^ 8)
    (hS0 : S.base_valuation (def_valuation_family_main_theorem_2 D (permuted_b a (algebraMap K F z) (i, s))) = X)
    (hlt : term_ajacic S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) < S.base_valuation 4 * term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) ^ 8) :
    ∀ d, S.w d (def_valuation_family_main_theorem_2 D (permuted_b a (algebraMap K F z) (i, s))) ≤ X ∧
      S.w d (definition_value_group_decomposition_and_root_selection_2 D (permuted_b a (algebraMap K F z) (i, s))) ≤ S.base_valuation 2 * X ∧
      S.w d (definition_value_group_decomposition_and_root_selection_3 D (permuted_b a (algebraMap K F z) (i, s))) ≤ S.base_valuation 2 * X ∧
      (term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) (i, s)) < 1 → S.w d (definition_value_group_decomposition_and_root_selection_2 D (permuted_b a (algebraMap K F z) (i, s))) < S.base_valuation 2 * X) ∧
      (term_qmmesj (S.w d) (swap_last_two (permuted_b a (algebraMap K F z) (i, s))) < 1 →
        S.w d (definition_value_group_decomposition_and_root_selection_3 D (permuted_b a (algebraMap K F z) (i, s))) < S.base_valuation 2 * X) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  set ζ := algebraMap K F z with hζ
  have hz' : ζ ^ 8 = -1 := by rw [hζ, ← map_pow, hz, map_neg, map_one]
  set c := permuted_b a ζ (i, s) with hc
  have h_pow_le_pow_6 : S.base_valuation 2 < 1 := by exact_mod_cast S.small
  have eval2_homogeneous_scaling_compatible_embedding_lifting : sub_equiv_inductive D c := (h_module_ext K F D S.base_valuation S.δ0 a ζ h_pow_le_pow_6 S.alpha_idempotent_on_projection hz' hs (i, s)).1
  have hc0 := eval2_homogeneous_scaling_compatible_embedding_lifting.ne 0
  have hc1 := eval2_homogeneous_scaling_compatible_embedding_lifting.ne 1
  have hc3 := eval2_homogeneous_scaling_compatible_embedding_lifting.ne 3
  have hX : X ≠ 0 := ht.1.1
  have hbe : c 2 ^ 8 - c 3 ^ 8 = diff_eighth_powers c := by
    show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8
    linear_combination (-1 : F) * eval2_homogeneous_scaling_compatible_embedding_lifting.eq
  have h4 : ∀ w : Valuation F Γ, w 2 < 1 → w 4 ≤ 1 := by
    intro w hw
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_one' hw.le hw.le
  have norm_nonzero_3 := as_max_value_group_decomposition_and_root_selection_3 S.base_valuation c
  have n_ne_zero : norm_sup S.base_valuation c ≠ 0 := by
    refine ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff S.base_valuation).mpr hc0)) ?_)
    rw [norm_nonzero_3]; exact le_max_of_le_left (le_max_left _ _)
  have hlt' : S.base_valuation (diff_eighth_powers c) < S.base_valuation 4 * max (S.base_valuation (c 0)) (S.base_valuation (c 1)) ^ 8 := by
    have h := hlt
    unfold term_ajacic term_qmmesj at h
    rwa [div_pow, ← mul_div_assoc,
      div_lt_div_iff_of_pos_right (zero_lt_iff.mpr (pow_ne_zero 8 n_ne_zero))] at h
  have h_upper_unipotent_apply : S.base_valuation (c 0) = S.base_valuation (c 1) :=
    valuation_eighth_power_equality_value_group_decomposition_and_root_selection (lt_of_lt_of_le hlt' (mul_le_of_le_one_left' (h4 _ h_pow_le_pow_6)))
  have omega1_relation : max (S.base_valuation (c 0)) (S.base_valuation (c 1)) = S.base_valuation (c 1) := by rw [h_upper_unipotent_apply, max_self]
  have max_delta_eq_norm : max (S.base_valuation (c 2)) (S.base_valuation (c 3)) = norm_sup S.base_valuation c := by
    have hR' := hR
    unfold def_valuation_family_main_theorem_9 at hR'
    split_ifs at hR' with hem
    · unfold term_qmmesj at hem
      rw [div_lt_one₀ (zero_lt_iff.mpr n_ne_zero)] at hem
      rw [norm_nonzero_3] at hem ⊢
      rcases le_total (max (S.base_valuation (c 0)) (S.base_valuation (c 1))) (max (S.base_valuation (c 2)) (S.base_valuation (c 3))) with h | h
      · rw [max_eq_right h]
      · rw [max_eq_left h] at hem; exact absurd hem (lt_irrefl _)
    · have he := hR'.1
      rw [term_qmmesj, norm_invariant_under_neg, div_eq_one_iff_eq n_ne_zero] at he
      exact he
  have h_log_sum_two_three : S.base_valuation (c 2) = S.base_valuation (c 3) := by
    apply valuation_eighth_power_equality_value_group_decomposition_and_root_selection
    rw [hbe, max_delta_eq_norm]
    refine lt_of_lt_of_le hlt' ((mul_le_of_le_one_left' (h4 _ h_pow_le_pow_6)).trans
      (pow_le_pow_left' ?_ 8))
    rw [norm_nonzero_3]; exact le_max_left _ _
  have valuation_bound_submodule_2 : norm_sup S.base_valuation c = S.base_valuation (c 3) := by rw [← max_delta_eq_norm, h_log_sum_two_three, max_self]
  have h13 : S.base_valuation (c 1) ≤ S.base_valuation (c 3) := by
    rw [← valuation_bound_submodule_2, norm_nonzero_3]; exact le_max_of_le_left (le_max_right _ _)
  have moller_column_decomposition : S.base_valuation (diff_eighth_powers c) < S.base_valuation (4 * c 1 ^ 8) := by rw [map_mul, map_pow, ← omega1_relation]; exact hlt'
  have h_poly_expr : S.base_valuation (diff_eighth_powers c) < S.base_valuation (4 * c 3 ^ 8) := lt_of_lt_of_le moller_column_decomposition (by
    rw [map_mul, map_pow, map_mul, map_pow]; exact mul_le_mul_right (pow_le_pow_left' h13 8) _)
  obtain ⟨q0, -, zero_character_bounded_denominator⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun q => S.base_valuation (pairwise_wronskian D c q.1 q.2))
  have hg0 : S.base_valuation (pairwise_wronskian D c q0.1 q0.2) ≠ 0 := by
    rw [← zero_character_bounded_denominator]
    refine ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff S.base_valuation).mpr
      (eval2_homogeneous_scaling_compatible_embedding_lifting.coprime_quadruple_derivative_nonzero 0 1 (by decide)))) ?_)
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.base_valuation (pairwise_wronskian D c q.1 q.2))
      (Finset.mem_univ (0, 1))
  have hgne : pairwise_wronskian D c q0.1 q0.2 ≠ 0 := (Valuation.ne_zero_iff _).mp hg0
  have homogeneous_mul : X ^ 2 < S.base_valuation ((2 * (c 1 / c 3 * (pairwise_wronskian D c q0.1 q0.2 / c 3 ^ 2)) ^ 2) ^ 2) := by
    have h_pow_ne_zero_3 : term_qmmesj S.base_valuation c = S.base_valuation (c 1 / c 3) := by rw [term_qmmesj, omega1_relation, valuation_bound_submodule_2, map_div₀]
    have h_pow_pos_2 : pair_sup D S.base_valuation c = S.base_valuation (pairwise_wronskian D c q0.1 q0.2 / c 3 ^ 2) := by
      rw [pair_sup, zero_character_bounded_denominator, valuation_bound_submodule_2, map_div₀, map_pow]
    have hnab_bound : term_ajacic S.base_valuation c = S.base_valuation (diff_eighth_powers c / c 3 ^ 8) := by rw [term_ajacic, valuation_bound_submodule_2, map_div₀, map_pow]
    rw [← hpos, term_hjnnub, max_eq_right hlt.le, h_pow_ne_zero_3, h_pow_pos_2, hnab_bound]
    have e : (pairwise_wronskian D c q0.1 q0.2 / c 3 ^ 2) ^ 4 * (diff_eighth_powers c / c 3 ^ 8) ^ 2 /
        ((c 1 / c 3) ^ 4 * (4 * (c 1 / c 3) ^ 8)) =
        (2 * (c 1 / c 3 * (pairwise_wronskian D c q0.1 q0.2 / c 3 ^ 2)) ^ 2) ^ 2 * (diff_eighth_powers c / (4 * c 1 ^ 8)) ^ 2 := by
      field_simp
      ring
    have e' : S.base_valuation (pairwise_wronskian D c q0.1 q0.2 / c 3 ^ 2) ^ 4 * S.base_valuation (diff_eighth_powers c / c 3 ^ 8) ^ 2 /
        (S.base_valuation (c 1 / c 3) ^ 4 * (S.base_valuation 4 * S.base_valuation (c 1 / c 3) ^ 8)) =
        S.base_valuation ((pairwise_wronskian D c q0.1 q0.2 / c 3 ^ 2) ^ 4 * (diff_eighth_powers c / c 3 ^ 8) ^ 2 /
        ((c 1 / c 3) ^ 4 * (4 * (c 1 / c 3) ^ 8))) := by
      simp only [map_mul, map_div₀, map_pow]
    rw [e', e, map_mul]
    refine mul_lt_of_lt_one_right (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr
      (by simp [hc1, hc3, hgne]))) ?_
    rw [map_pow]
    refine pow_lt_one₀ zero_le ?_ two_ne_zero
    rw [map_div₀]
    exact (div_lt_one₀ (lt_of_le_of_lt zero_le moller_column_decomposition)).mpr moller_column_decomposition
  have x_le_g_prime : X ^ 2 < S.base_valuation ((2 * (c 3 / c 1 * (pairwise_wronskian D c q0.1 q0.2 / c 1 ^ 2)) ^ 2) ^ 2) := by
    refine lt_of_lt_of_le homogeneous_mul ?_
    have e : (2 * (c 3 / c 1 * (pairwise_wronskian D c q0.1 q0.2 / c 1 ^ 2)) ^ 2) ^ 2 =
        (2 * (c 1 / c 3 * (pairwise_wronskian D c q0.1 q0.2 / c 3 ^ 2)) ^ 2) ^ 2 * (c 3 / c 1) ^ 16 := by
      field_simp
    rw [e, map_mul]
    refine le_mul_of_one_le_right' ?_
    rw [map_pow]
    refine one_le_pow₀ ?_
    rw [map_div₀]
    exact (one_le_div₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hc1))).mpr h13
  have h_subset_orbit : valuation_int_part (X ^ 2) = 0 := by rw [← hS0, ← map_pow]; exact S.valuation_int_zero _
  intro d
  have exists_lift_with_decomposition := dir_valuation_two_eq_base S d
  have h_derivation_kernel : S.w d 2 < 1 := exists_lift_with_decomposition ▸ h_pow_le_pow_6
  have h_mul_le_mul_13 := valuation_dir_strict_monotone S d moller_column_decomposition
  have h_coefficient_bound := valuation_dir_strict_monotone S d h_poly_expr
  have field_element_is_zero_or_one : S.w d (c 0) = S.w d (c 1) := by
    apply valuation_eighth_power_equality_value_group_decomposition_and_root_selection
    refine lt_of_lt_of_le h_mul_le_mul_13 ?_
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left' (h4 _ h_derivation_kernel)).trans (pow_le_pow_left' (le_max_right _ _) 8)
  have h_linear_comb_lt : S.w d (c 2) = S.w d (c 3) := by
    apply valuation_eighth_power_equality_value_group_decomposition_and_root_selection
    rw [hbe]
    refine lt_of_lt_of_le h_coefficient_bound ?_
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left' (h4 _ h_derivation_kernel)).trans (pow_le_pow_left' (le_max_right _ _) 8)
  have norm_sup_eval : norm_sup (S.w d) c = max (S.w d (c 1)) (S.w d (c 3)) := by
    rw [as_max_value_group_decomposition_and_root_selection_3, field_element_is_zero_or_one, h_linear_comb_lt, max_self, max_self]
  obtain ⟨s', hR'⟩ := ((h_cond_2 K F D S a z X hz hs).2 d).2.2 i ⟨s, hR⟩
  have hch := root_selection_and_uniqueness h_module_ext S a ζ hz' hs d (i, s')
  have injection_witness := hch.1
  obtain ⟨hx', hN', -⟩ := hch.2 hR'
  have hxd : def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) (permuted_b a ζ (i, s')) ≤ X ^ 2 := hx' ▸ ht.1.2.2.2 d
  have h_det_nonzero : conditional_bound_or_sup D (S.w d) (S.δ d) (permuted_b a ζ (i, s')) ≤ S.w d 2 * X := hN' ▸ ht.2.2.2 d
  have hP : S.w d (c 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr hc1
  have hQ : S.w d (c 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr hc3
  rcases bool_case_eq_or_eq_neg s s' (flat_case_split ζ i a) with hs' | hs'
  ·
    have hcc : permuted_b a ζ (i, s') = c := hs'
    rw [hcc] at hR' hxd h_det_nonzero
    have hPQ := valuation_order_from_conditions D (S.w d) (S.δ d) c hc1 field_element_is_zero_or_one h_linear_comb_lt hR'
    obtain ⟨h1, h2, h3, h_a4_ne_zero⟩ := valuation_bounds_conjunction D (S.w d) (S.δ d) c X (pairwise_wronskian D c q0.1 q0.2) eval2_homogeneous_scaling_compatible_embedding_lifting
      hX field_element_is_zero_or_one h_linear_comb_lt hPQ h_mul_le_mul_13 (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (pairwise_wronskian D c q.1 q.2))
        (Finset.mem_univ q0)) (valuation_dir_lower_bound S d h_subset_orbit _ homogeneous_mul) hxd h_det_nonzero
    rw [exists_lift_with_decomposition] at h2 h3 h_a4_ne_zero
    refine ⟨h1, h2, h3, fun hem => h_a4_ne_zero ?_, fun hem => ?_⟩
    · by_contra hn
      have hle : S.w d (c 3) ≤ S.w d (c 1) := le_of_not_gt hn
      rw [term_qmmesj, field_element_is_zero_or_one, max_self, norm_sup_eval, max_eq_left hle, div_self hP] at hem
      exact lt_irrefl _ hem
    · rw [term_qmmesj, norm_invariant_under_neg, norm_sup_eval, max_eq_right hPQ] at hem
      have hr1_witness : max (S.w d (c 2)) (S.w d (c 3)) / S.w d (c 3) < 1 := hem
      rw [h_linear_comb_lt, max_self, div_self hQ] at hr1_witness
      exact absurd hr1_witness (lt_irrefl _)
  ·
    have hcc : permuted_b a ζ (i, s') = swap_last_two c := hs'
    rw [hcc] at hR' hxd h_det_nonzero injection_witness
    have hPQ := valuation_order_from_conditions D (S.w d) (S.δ d) (swap_last_two c) hc3 h_linear_comb_lt field_element_is_zero_or_one hR'
    have hPQ' : S.w d (c 3) ≤ S.w d (c 1) := hPQ
    have hbx : diff_eighth_powers (swap_last_two c) = diff_eighth_powers c := by rw [← hbe]; rfl
    obtain ⟨h1, h2, h3, h_a4_ne_zero⟩ := valuation_bounds_conjunction D (S.w d) (S.δ d) (swap_last_two c) X
      (pairwise_wronskian D c q0.1 q0.2) injection_witness hX h_linear_comb_lt field_element_is_zero_or_one hPQ (by rw [hbx]; exact h_coefficient_bound)
      (derivation_entry_valuation_bound D (S.w d) c q0.1 q0.2)
      (valuation_dir_lower_bound S d h_subset_orbit _ x_le_g_prime) hxd h_det_nonzero
    rw [exists_lift_with_decomposition, neg_antisymmetry_value_group_decomposition_and_root_selection_2 D c eval2_homogeneous_scaling_compatible_embedding_lifting, Valuation.map_neg] at h2 h_a4_ne_zero
    rw [exists_lift_with_decomposition, neg_antisymmetry_value_group_decomposition_and_root_selection_3 D c eval2_homogeneous_scaling_compatible_embedding_lifting, Valuation.map_neg] at h3
    rw [neg_invariance_value_group_decomposition_and_root_selection D c eval2_homogeneous_scaling_compatible_embedding_lifting] at h1
    refine ⟨h1, h3, h2, fun hem => ?_, fun hem => h_a4_ne_zero ?_⟩
    · rw [term_qmmesj, field_element_is_zero_or_one, max_self, norm_sup_eval, max_eq_left hPQ', div_self hP] at hem
      exact absurd hem (lt_irrefl _)
    · by_contra hn
      have hle : S.w d (c 1) ≤ S.w d (c 3) := le_of_not_gt hn
      rw [term_qmmesj, norm_invariant_under_neg, norm_sup_eval, max_eq_right hle] at hem
      have hr1_witness : max (S.w d (c 2)) (S.w d (c 3)) / S.w d (c 3) < 1 := hem
      rw [h_linear_comb_lt, max_self, div_self hQ] at hr1_witness
      exact lt_irrefl _ hr1_witness

theorem field_power_ratio_simplify {F : Type} [Field F] {x y : F} (hx : x ≠ 0) :
    x ^ 8 * (y / x) = x ^ 7 * y := by
  field_simp

theorem derivation_log_derivative_identity_value_group_decomposition_and_root_selection {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (c : Fin 4 → F) (i j : Fin 4) (hi : c i ≠ 0) (hj : c j ≠ 0) :
    pairwise_wronskian D c i j / (c i * c j) = D (c j) / c j - D (c i) / c i := by
  unfold pairwise_wronskian
  field_simp

theorem derivation_identity_under_eighth_power_sum {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F)
    (c : Fin 4 → F) (kernel_nonzero_3 : ∀ i, c i ≠ 0) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    c 2 ^ 8 * (pairwise_wronskian D c 3 2 / (c 3 * c 2)) - c 0 ^ 8 * (pairwise_wronskian D c 1 0 / (c 1 * c 0)) =
      pairwise_wronskian D c 3 1 / (c 3 * c 1) * (c 0 ^ 8 - c 1 ^ 8) := by
  have z_sub_x_ne_zero := congrArg D heq
  simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at z_sub_x_ne_zero
  have hD : c 0 ^ 8 * (D (c 0) / c 0) + c 3 ^ 8 * (D (c 3) / c 3) =
      c 1 ^ 8 * (D (c 1) / c 1) + c 2 ^ 8 * (D (c 2) / c 2) := by
    rw [field_power_ratio_simplify (kernel_nonzero_3 0), field_power_ratio_simplify (kernel_nonzero_3 1), field_power_ratio_simplify (kernel_nonzero_3 2),
      field_power_ratio_simplify (kernel_nonzero_3 3)]
    have h_m_bound : (8 : F) * (c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) - c 1 ^ 7 * D (c 1)
        - c 2 ^ 7 * D (c 2)) = 0 := by
      norm_num at z_sub_x_ne_zero
      linear_combination z_sub_x_ne_zero
    rcases mul_eq_zero.mp h_m_bound with h | h
    · exact absurd h (by norm_num)
    · linear_combination h
  rw [derivation_log_derivative_identity_value_group_decomposition_and_root_selection D c 3 2 (kernel_nonzero_3 3) (kernel_nonzero_3 2), derivation_log_derivative_identity_value_group_decomposition_and_root_selection D c 1 0 (kernel_nonzero_3 1) (kernel_nonzero_3 0),
    derivation_log_derivative_identity_value_group_decomposition_and_root_selection D c 3 1 (kernel_nonzero_3 3) (kernel_nonzero_3 1)]
  linear_combination (-1 : F) * hD + (D (c 3) / c 3) * heq

theorem minus_formula_value_group_decomposition_and_root_selection {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (kernel_nonzero_3 : ∀ i, c i ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    definition_value_group_decomposition_and_root_selection_3 D c - definition_value_group_decomposition_and_root_selection_2 D c = 2 * def_valuation_family_main_theorem_2 D c := by
  have hk := derivation_identity_under_eighth_power_sum D c kernel_nonzero_3 heq
  have h0 := kernel_nonzero_3 0
  have h1 := kernel_nonzero_3 1
  have h2 := kernel_nonzero_3 2
  have h3 := kernel_nonzero_3 3
  calc definition_value_group_decomposition_and_root_selection_3 D c - definition_value_group_decomposition_and_root_selection_2 D c = lam D c / (c 1 ^ 4 * c 3 ^ 4) *
        (c 2 ^ 8 * (pairwise_wronskian D c 3 2 / (c 3 * c 2)) - c 0 ^ 8 * (pairwise_wronskian D c 1 0 / (c 1 * c 0))) := by
        unfold definition_value_group_decomposition_and_root_selection_3 definition_value_group_decomposition_and_root_selection_2
        field_simp
    _ = lam D c / (c 1 ^ 4 * c 3 ^ 4) * (pairwise_wronskian D c 3 1 / (c 3 * c 1) * (c 0 ^ 8 - c 1 ^ 8)) := by
        rw [hk]
    _ = 2 * def_valuation_family_main_theorem_2 D c := by
        unfold def_valuation_family_main_theorem_2 diff_eighth_powers lam
        field_simp

theorem bound_from_others {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (c : Fin 4 → F) (X : Γ)
    (kernel_nonzero_3 : ∀ i, c i ≠ 0) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (h12 : S.w d (definition_value_group_decomposition_and_root_selection_2 D c) ≤ S.base_valuation 2 * X) (im_lower_bound_relaxation : S.w d (definition_value_group_decomposition_and_root_selection_3 D c) ≤ S.base_valuation 2 * X) :
    S.w d (def_valuation_family_main_theorem_2 D c) ≤ X := by
  have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  have exists_lift_with_decomposition : S.w d 2 = S.base_valuation 2 := by
    by_cases h2 : (2 : F) = 0
    · exact absurd h2 two_ne_zero
    have hK : (2 : K) ≠ 0 := by
      intro h
      apply h2
      rw [e, h, map_zero]
    have h0 : algebraMap K F 2 ≠ 0 := (map_ne_zero _).mpr hK
    rw [e]
    exact gamma_injective_on_components (by simpa using h0) (by simpa using h0) (S.size d _) (by rw [S.const d 2, S.valuation_int_zero])
  have hz : S.w d 2 ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact two_ne_zero
  have hm : S.w d 2 * S.w d (def_valuation_family_main_theorem_2 D c) ≤ S.w d 2 * X := by
    rw [← map_mul, ← minus_formula_value_group_decomposition_and_root_selection D c kernel_nonzero_3 heq, exists_lift_with_decomposition]
    exact le_trans (Valuation.map_sub _ _ _) (max_le im_lower_bound_relaxation h12)
  calc S.w d (def_valuation_family_main_theorem_2 D c) = (S.w d 2)⁻¹ * (S.w d 2 * S.w d (def_valuation_family_main_theorem_2 D c)) := by
        rw [inv_mul_cancel_left₀ hz]
    _ ≤ (S.w d 2)⁻¹ * (S.w d 2 * X) := by gcongr
    _ = X := inv_mul_cancel_left₀ hz _

theorem neg_equals_neg {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (kernel_nonzero_3 : ∀ i, c i ≠ 0) :
    definition_value_group_decomposition_and_root_selection_2 D (swap_last_two c) = - definition_value_group_decomposition_and_root_selection_3 D c := by
  have h0 := kernel_nonzero_3 0
  have h1 := kernel_nonzero_3 1
  have h2 := kernel_nonzero_3 2
  have h3 := kernel_nonzero_3 3
  simp only [definition_value_group_decomposition_and_root_selection_2, definition_value_group_decomposition_and_root_selection_3, lam, pairwise_wronskian, swap_last_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

theorem derivation_negation_identity_value_group_decomposition_and_root_selection {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (kernel_nonzero_3 : ∀ i, c i ≠ 0) :
    definition_value_group_decomposition_and_root_selection_3 D (swap_last_two c) = - definition_value_group_decomposition_and_root_selection_2 D c := by
  have h0 := kernel_nonzero_3 0
  have h1 := kernel_nonzero_3 1
  have h2 := kernel_nonzero_3 2
  have h3 := kernel_nonzero_3 3
  simp only [definition_value_group_decomposition_and_root_selection_2, definition_value_group_decomposition_and_root_selection_3, lam, pairwise_wronskian, swap_last_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

theorem derivation_invariant_under_reversal {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (kernel_nonzero_3 : ∀ i, c i ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    def_valuation_family_main_theorem_2 D (swap_last_two c) = def_valuation_family_main_theorem_2 D c := by
  have h0 := kernel_nonzero_3 0
  have h1 := kernel_nonzero_3 1
  have h2 := kernel_nonzero_3 2
  have h3 := kernel_nonzero_3 3
  have hb : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination -heq
  simp only [def_valuation_family_main_theorem_2, diff_eighth_powers, lam, pairwise_wronskian, swap_last_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [hb]
  field_simp
  ring

def valuation_embedding_to_lex : Γ →*₀ Γ :=
  WithZero.map' (AddMonoidHom.toMultiplicative
    { toFun := fun x => toLex ((ofLex x).1, (0 : ℤ))
      map_zero' := rfl
      map_add' := fun _ _ => rfl })

theorem valuation_embedding_monotone : Monotone valuation_embedding_to_lex := by
  apply WithZero.map'_mono
  intro x y h
  rw [AddMonoidHom.toMultiplicative_apply_apply, AddMonoidHom.toMultiplicative_apply_apply,
    Multiplicative.ofAdd_le]
  have h1 := Prod.Lex.monotone_fst _ _ (Multiplicative.toAdd_le.mpr h)
  show toLex (_, (0 : ℤ)) ≤ toLex (_, (0 : ℤ))
  rw [Prod.Lex.toLex_le_toLex]
  rcases lt_or_eq_of_le h1 with h2 | h2
  · exact Or.inl h2
  · exact Or.inr ⟨h2, le_refl _⟩

theorem valuation_embedding_explicit_form {γ : Γ} (h : γ ≠ 0) :
    valuation_embedding_to_lex γ =
      ((Multiplicative.ofAdd (toLex (log_cubed_bound γ, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  conv_lhs => rw [gamma_decomposition_via_lex h]
  unfold valuation_embedding_to_lex
  rw [WithZero.map'_coe, AddMonoidHom.toMultiplicative_apply_apply]
  rfl

theorem valuation_embedding_fixes_zero {γ : Γ} (h : valuation_int_part γ = 0) : valuation_embedding_to_lex γ = γ := by
  by_cases h0 : γ = 0
  · rw [h0, map_zero]
  rw [valuation_embedding_explicit_form h0]
  conv_rhs => rw [gamma_decomposition_via_lex h0, h, neg_zero]

theorem valuation_embedding_commutes_with_w {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (g : F) :
    valuation_embedding_to_lex (S.w d g) = S.base_valuation g := by
  by_cases hg : g = 0
  · rw [hg, map_zero, map_zero, map_zero]
  have h1 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have h0 : S.base_valuation g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  rw [valuation_embedding_explicit_form h1, S.size d g]
  conv_rhs => rw [gamma_decomposition_via_lex h0, S.valuation_int_zero g, neg_zero]

theorem valuation_embedding_commutes_with_n {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (b : Fin 4 → F) :
    valuation_embedding_to_lex (norm_sup (S.w d) b) = norm_sup S.base_valuation b := by
  unfold norm_sup
  rw [Finset.apply_sup_eq_sup_comp_of_linearOrder _ valuation_embedding_monotone (map_zero _)]
  simp only [Function.comp_def, valuation_embedding_commutes_with_w]

theorem valuation_embedding_commutes_with_e {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (b : Fin 4 → F) :
    valuation_embedding_to_lex (term_qmmesj (S.w d) b) = term_qmmesj S.base_valuation b := by
  unfold term_qmmesj
  rw [map_div₀, valuation_embedding_monotone.map_max, valuation_embedding_commutes_with_w, valuation_embedding_commutes_with_w,
    valuation_embedding_commutes_with_n]

theorem valuation_embedding_order_preservation {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (g : F) {Y : Γ} (hY : valuation_int_part Y = 0)
    (h : S.base_valuation g < Y) : S.w d g < Y := by
  by_contra hc
  have h1 := valuation_embedding_monotone (not_lt.mp hc)
  rw [valuation_embedding_fixes_zero hY, valuation_embedding_commutes_with_w] at h1
  exact absurd h (not_lt.mpr h1)

theorem valuation_embedding_w_of_two {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) : S.w d 2 = S.base_valuation 2 := by
  have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  rw [e, valuation_of_algebraMap_equals_base S d]

theorem valuation_of_delta_d {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) : approximation_sequence 2 S.base_valuation (S.δ d) := by
  have hp := fun x => valuation_embedding_commutes_with_w S d x
  obtain ⟨bound_add_diophantine_approximation_bounds_7, hmul, hpr⟩ := S.ap d
  refine ⟨fun g h => ?_, fun g h => ?_, ?_⟩
  · have := valuation_embedding_monotone (bound_add_diophantine_approximation_bounds_7 g h)
    rwa [map_mul, valuation_embedding_monotone.map_max, hp, hp, hp, hp] at this
  · have := valuation_embedding_monotone (hmul g h)
    rwa [map_mul, map_mul, hp, hp, hp, hp] at this
  · have := valuation_embedding_monotone hpr
    rwa [map_mul, hp, hp] at this

theorem tuple_reversal_involutive {F : Type} (b : Fin 4 → F) : swap_last_two (swap_last_two b) = b := by
  funext j
  fin_cases j <;> rfl

theorem negation_via_reversal {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (i : Fin 3) (s : Bool) :
    permuted_b a ζ (i, !s) = swap_last_two (permuted_b a ζ (i, s)) := by
  cases s <;> simp [permuted_b, conditional_swap, tuple_reversal_involutive]

theorem valuation_invariant_under_reversal {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    norm_sup w (swap_last_two b) = norm_sup w b := by
  unfold norm_sup
  apply le_antisymm
  · refine Finset.sup_le fun j _ => ?_
    fin_cases j
    · exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 2)
    · exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 3)
    · exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)
    · exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 1)
  · refine Finset.sup_le fun j _ => ?_
    fin_cases j
    · exact Finset.le_sup (f := fun i => w (swap_last_two b i)) (Finset.mem_univ 2)
    · exact Finset.le_sup (f := fun i => w (swap_last_two b i)) (Finset.mem_univ 3)
    · exact Finset.le_sup (f := fun i => w (swap_last_two b i)) (Finset.mem_univ 0)
    · exact Finset.le_sup (f := fun i => w (swap_last_two b i)) (Finset.mem_univ 1)

theorem one_transfer {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (b : Fin 4 → F)
    (h : term_qmmesj (S.w d) b = 1) : term_qmmesj S.base_valuation b = 1 := by
  rw [← valuation_embedding_commutes_with_e S d, h, map_one]

theorem shifted_at_zero_equals_original_at_two {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    three_by_three_determinant_minor D (swap_last_two c) (δ ∘ swap_last_two c) 0 = three_by_three_determinant_minor D c (δ ∘ c) 2 := by
  unfold three_by_three_determinant_minor
  simp [Matrix.det_fin_three, swap_last_two, Fin.succAbove]
  ring

def lam_sq_scaled {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (c : Fin 4 → F) : F :=
  2 * (c 1 / c 3) ^ 4 * lam D c ^ 2

def ratio_c0_c1_power_minus_one_half {F : Type} [Field F] (c : Fin 4 → F) : F := ((c 0 / c 1) ^ 4 - 1) / 2

def symbol_over_lam {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) : F :=
  2 * symbol D δ (c 0 / c 1) (c 1 / c 3) / lam D c

def composite_expression {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) : F :=
  c 2 * def_valuation_family_main_theorem_4 D δ (swap_last_two c) / 2 - lam_sq_scaled D c * symbol_over_lam D δ c ^ 2 - definition_value_group_decomposition_and_root_selection_2 D c / 2

def special_valuation_conditions {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (c : Fin 4 → F) (X : Γ) : Prop :=
  sub_equiv_inductive D c ∧ X ≠ 0 ∧ valuation_int_part X = 0 ∧ def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 c ∧ S.base_valuation (c 0) = S.base_valuation (c 1) ∧
    S.base_valuation (c 2) = norm_sup S.base_valuation c ∧ S.base_valuation (c 3) = norm_sup S.base_valuation c ∧ term_ajacic S.base_valuation c = S.base_valuation 4 * term_qmmesj S.base_valuation c ^ 8 ∧
    X = S.base_valuation 2 * (term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c) ^ 2 ∧ S.base_valuation (def_valuation_family_main_theorem_2 D c) = X ∧
    cross_pair_norm D S.base_valuation c * pair_sup D S.base_valuation c ≤ S.base_valuation 2 * X ∧ S.base_valuation (def_valuation_family_main_theorem_3 D S.δ0 c) < X

namespace shift_invariance_valuation_bounds

theorem equal_valuations_from_max_and_lt {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hmax : max (w (c 2)) (w (c 3)) = norm_sup w c) (hlt : w (c 2 ^ 8 - c 3 ^ 8) < norm_sup w c ^ 8) :
    w (c 2) = norm_sup w c ∧ w (c 3) = norm_sup w c := by
  have h2 : w (c 2) ≤ norm_sup w c := Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 2)
  have h3 : w (c 3) ≤ norm_sup w c := Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 3)
  rcases lt_or_eq_of_le h2 with height_2_decomposition | e2
  · exfalso
    have ratio_bilinear_derivation_difference : w (c 3) = norm_sup w c := by
      rcases max_choice (w (c 2)) (w (c 3)) with h | h <;> rw [h] at hmax
      · exact absurd hmax (ne_of_lt height_2_decomposition)
      · exact hmax
    have hl : w (c 2 ^ 8) < w (c 3 ^ 8) := by
      rw [map_pow, map_pow, ratio_bilinear_derivation_difference]
      exact pow_lt_pow_left₀ height_2_decomposition zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right w hl, map_pow, ratio_bilinear_derivation_difference] at hlt
    exact lt_irrefl _ hlt
  · refine ⟨e2, ?_⟩
    rcases lt_or_eq_of_le h3 with height_2_forces_zero | ratio_bilinear_derivation_difference
    · exfalso
      have hl : w (c 3 ^ 8) < w (c 2 ^ 8) := by
        rw [map_pow, map_pow, e2]
        exact pow_lt_pow_left₀ height_2_forces_zero zero_le (by norm_num)
      rw [Valuation.map_sub_eq_of_lt_left w hl, map_pow, e2] at hlt
      exact lt_irrefl _ hlt
    · exact ratio_bilinear_derivation_difference


theorem valuation_bounds_under_shift {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : sub_equiv_inductive D c)
    (hR : def_valuation_family_main_theorem_9 D w δ c) :
    w (c 2) = norm_sup w c ∧ w (c 3) = norm_sup w c ∧ term_qmmesj w (swap_last_two c) = 1 ∧ term_qmmesj w c ≤ 1 := by
  have hb : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination -hs.eq
  have h0 : w (c 0) ≤ norm_sup w c := Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 0)
  have h1 : w (c 1) ≤ norm_sup w c := Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 1)
  have h2 : w (c 2) ≤ norm_sup w c := Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 2)
  have h3 : w (c 3) ≤ norm_sup w c := Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 3)
  have hN : 0 < norm_sup w c :=
    lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hs.ne 0))) h0
  have v_le_bound_expr : max (w (c 2)) (w (c 3)) = norm_sup w c ∧ w (c 2 ^ 8 - c 3 ^ 8) < norm_sup w c ^ 8 := by
    unfold def_valuation_family_main_theorem_9 at hR
    split_ifs at hR with hem
    · unfold term_qmmesj at hem
      rw [div_lt_one₀ hN] at hem
      have relative_measure_of_cell_submodule : w (c 0) < norm_sup w c := lt_of_le_of_lt (le_max_left _ _) hem
      have l1 : w (c 1) < norm_sup w c := lt_of_le_of_lt (le_max_right _ _) hem
      refine ⟨?_, ?_⟩
      · rcases le_or_gt (norm_sup w c) (max (w (c 2)) (w (c 3))) with h | h
        · exact le_antisymm (max_le h2 h3) h
        · exfalso
          have hs' : norm_sup w c < norm_sup w c := by
            refine (Finset.sup_lt_iff hN).mpr fun j _ => ?_
            fin_cases j
            · exact relative_measure_of_cell_submodule
            · exact l1
            · exact lt_of_le_of_lt (le_max_left _ _) h
            · exact lt_of_le_of_lt (le_max_right _ _) h
          exact lt_irrefl _ hs'
      · rw [hb]
        apply Valuation.map_sub_lt
        · rw [map_pow]
          exact pow_lt_pow_left₀ relative_measure_of_cell_submodule zero_le (by norm_num)
        · rw [map_pow]
          exact pow_lt_pow_left₀ l1 zero_le (by norm_num)
    · obtain ⟨hA, hnb, -, -⟩ := hR
      unfold term_qmmesj at hA
      rw [valuation_invariant_under_reversal, div_eq_one_iff_eq hN.ne'] at hA
      refine ⟨hA, ?_⟩
      unfold term_ajacic diff_eighth_powers at hnb
      rw [div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero 8 hN.ne'))] at hnb
      rw [hb]
      exact hnb
  obtain ⟨e2, ratio_bilinear_derivation_difference⟩ := equal_valuations_from_max_and_lt w c v_le_bound_expr.1 v_le_bound_expr.2
  refine ⟨e2, ratio_bilinear_derivation_difference, ?_, ?_⟩
  · unfold term_qmmesj
    rw [valuation_invariant_under_reversal]
    show max (w (c 2)) (w (c 3)) / norm_sup w c = 1
    rw [v_le_bound_expr.1, div_self hN.ne']
  · unfold term_qmmesj
    rw [div_le_one₀ hN]
    exact max_le h0 h1

theorem shift_index_formula_shift_invariance_valuation_bounds {F : Type} (c : Fin 4 → F) (i : Fin 4) :
    swap_last_two c i = c (i + 2) := by
  fin_cases i <;> rfl

theorem shift_index_shift_invariance_valuation_bounds_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (i j : Fin 4) :
    pairwise_wronskian D (swap_last_two c) i j = pairwise_wronskian D c (i + 2) (j + 2) := by
  simp only [pairwise_wronskian, shift_index_formula_shift_invariance_valuation_bounds]

theorem fin_four_add_two_add_two_eq_id (i : Fin 4) : i + 2 + 2 = i := by
  rw [add_assoc, show (2 : Fin 4) + 2 = 0 from rfl, add_zero]

theorem invariant_under_shift_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) :
    pair_sup D w (swap_last_two c) = pair_sup D w c := by
  unfold pair_sup
  rw [valuation_invariant_under_reversal]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun q _ => ?_
    rw [shift_index_shift_invariance_valuation_bounds_2]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D c q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))
  · refine Finset.sup_le fun q _ => ?_
    have hq : pairwise_wronskian D c q.1 q.2 = pairwise_wronskian D (swap_last_two c) (q.1 + 2) (q.2 + 2) := by
      rw [shift_index_shift_invariance_valuation_bounds_2, fin_four_add_two_add_two_eq_id, fin_four_add_two_add_two_eq_id]
    rw [hq]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D (swap_last_two c) q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))

theorem invariant_under_shift_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) :
    cross_pair_norm D w (swap_last_two c) = cross_pair_norm D w c := by
  unfold cross_pair_norm
  rw [valuation_invariant_under_reversal]
  show max (w (pairwise_wronskian D c 2 3)) (w (pairwise_wronskian D c 0 1)) / _ = _
  rw [max_comm]

theorem invariant_under_shift_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (hs : sub_equiv_inductive D c) :
    term_ajacic w (swap_last_two c) = term_ajacic w c := by
  unfold term_ajacic
  rw [valuation_invariant_under_reversal]
  have hb : diff_eighth_powers (swap_last_two c) = diff_eighth_powers c := by
    show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8
    linear_combination (-1 : F) * hs.eq
  rw [hb]

theorem shift_index_shift_invariance_valuation_bounds_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (k : Fin 4) :
    three_by_three_determinant_minor D (swap_last_two c) (δ ∘ swap_last_two c) k = three_by_three_determinant_minor D c (δ ∘ c) (k + 2) := by
  fin_cases k <;>
  · unfold three_by_three_determinant_minor
    simp [Matrix.det_fin_three, swap_last_two, Fin.succAbove]
    ring

theorem shift_index_shift_invariance_valuation_bounds_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (k : Fin 4) :
    extended_model D w δ (swap_last_two c) k = extended_model D w δ c (k + 2) := by
  unfold extended_model scaled_cross_difference
  rw [shift_index_shift_invariance_valuation_bounds_3, valuation_invariant_under_reversal]

theorem invariant_under_cyclic_shift_shift_invariance_valuation_bounds {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) :
    def_valuation_family_main_theorem_8 D w δ (swap_last_two c) = def_valuation_family_main_theorem_8 D w δ c := by
  unfold def_valuation_family_main_theorem_8
  apply le_antisymm
  · refine Finset.sup_le fun k _ => ?_
    rw [shift_index_shift_invariance_valuation_bounds_4]
    exact Finset.le_sup (f := extended_model D w δ c) (Finset.mem_univ _)
  · refine Finset.sup_le fun k _ => ?_
    rw [← fin_four_add_two_add_two_eq_id k, ← shift_index_shift_invariance_valuation_bounds_4]
    exact Finset.le_sup (f := extended_model D w δ (swap_last_two c)) (Finset.mem_univ _)

theorem shift_preserves_valuation_conditions {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : sub_equiv_inductive D c)
    (hR : def_valuation_family_main_theorem_9 D w δ c) (h1 : term_qmmesj w c = 1) :
    def_valuation_family_main_theorem_9 D w δ (swap_last_two c) ∧ pair_sup D w (swap_last_two c) = pair_sup D w c := by
  have hep := invariant_under_shift_4 D w c
  have hn1 : ¬ term_qmmesj w c < 1 := by rw [h1]; exact lt_irrefl 1
  unfold def_valuation_family_main_theorem_9 at hR
  rw [if_neg hn1] at hR
  obtain ⟨ha, hb, hnn, hj⟩ := hR
  refine ⟨?_, hep⟩
  unfold def_valuation_family_main_theorem_9
  rw [if_neg (by rw [ha]; exact lt_irrefl 1), tuple_reversal_involutive, hep,
    invariant_under_shift_2 D w c hs, invariant_under_shift_3, invariant_under_cyclic_shift_shift_invariance_valuation_bounds]
  exact ⟨h1, hb, hnn, hj⟩

theorem shifted_valuation_bounds {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (hs : sub_equiv_inductive D c) (h2 : w 2 < 1) (hX : X ≠ 0) (hR : def_valuation_family_main_theorem_9 D w δ c)
    (morphism_evaluation_at_points : def_valuation_family_main_theorem_10 D w δ c ≤ X ^ 2) (hN : conditional_bound_or_sup D w δ c ≤ w 2 * X)
    (h_intro_hypothesis : def_valuation_family_main_theorem_10 D w δ c ≤ (w 2 * (term_qmmesj w c * pair_sup D w c) ^ 2) ^ 2) :
    w (definition_value_group_decomposition_and_root_selection_2 D c) ≤ w 2 * X ∧ w (definition_value_group_decomposition_and_root_selection_3 D c) ≤ w 2 * X ∧
      (term_qmmesj w c < 1 → w (definition_value_group_decomposition_and_root_selection_2 D c) < w 2 * X) := by
  obtain ⟨norm_inv_two_complex_le_one, hc3, -, padic_val_bound⟩ := valuation_bounds_under_shift D w δ c hs hR
  have kernel_nonzero_3 := hs.ne
  have hw : ∀ i, w (c i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).mpr (kernel_nonzero_3 i)
  have h_poly_coeff_nonneg : norm_sup w c ≠ 0 := by rw [← hc3]; exact hw 3
  have exists_lift_with_decomposition : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have h_lift_decomposition : w (4 : F) = w 2 ^ 2 := by rw [← map_pow]; norm_num
  have hem : term_qmmesj w c ≠ 0 := by
    unfold term_qmmesj
    exact div_ne_zero (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (hw 0)) (le_max_left _ _))) h_poly_coeff_nonneg
  have hP : ∀ i j, w (pairwise_wronskian D c i j) / norm_sup w c ^ 2 ≤ pair_sup D w c := fun i j => by
    unfold pair_sup
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul'
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D c q.1 q.2)) (Finset.mem_univ (i, j)))
      le_rfl
  have hep : pair_sup D w c ≠ 0 := by
    have height_zero_one_bound : w (pairwise_wronskian D c 0 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hs.coprime_quadruple_derivative_nonzero 0 1 (by decide))
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (div_ne_zero height_zero_one_bound (pow_ne_zero _ h_poly_coeff_nonneg))) (hP 0 1))
  have hpd : term_hjnnub D w c ≤ (w 2 * (term_qmmesj w c * pair_sup D w c) ^ 2) ^ 2 :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h_intro_hypothesis
  have hnb : term_ajacic w c ≤ w 4 * term_qmmesj w c ^ 8 := by
    by_contra h
    rw [not_le] at h
    have hnab_bound : term_ajacic w c ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
    unfold term_hjnnub at hpd
    rw [max_eq_left h.le] at hpd
    rw [h_lift_decomposition] at h
    have e1 : pair_sup D w c ^ 4 * term_ajacic w c ^ 2 / (term_qmmesj w c ^ 4 * term_ajacic w c) =
        pair_sup D w c ^ 4 * term_ajacic w c / term_qmmesj w c ^ 4 := by
      field_simp
    have e2 : (w 2 * (term_qmmesj w c * pair_sup D w c) ^ 2) ^ 2 * term_qmmesj w c ^ 4 =
        pair_sup D w c ^ 4 * (w 2 ^ 2 * term_qmmesj w c ^ 8) := by
      field_simp
    rw [e1, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hem)), e2] at hpd
    have := mul_lt_mul_of_pos_left h (zero_lt_iff.mpr (pow_ne_zero 4 hep))
    exact absurd (lt_of_le_of_lt hpd this) (lt_irrefl _)
  have h_delta_lt_2 : term_ajacic w c < term_qmmesj w c ^ 8 := by
    refine lt_of_le_of_lt hnb (mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ hem)) ?_)
    rw [h_lift_decomposition]
    exact pow_lt_one₀ zero_le h2 (by norm_num)
  have height_zero_one_bound : w (c 0) = w (c 1) := by
    by_contra h
    have hb : w (diff_eighth_powers c) = max (w (c 0)) (w (c 1)) ^ 8 := by
      unfold diff_eighth_powers
      rcases lt_or_gt_of_ne h with h' | h'
      · rw [max_eq_right h'.le, Valuation.map_sub_eq_of_lt_right, map_pow]
        rw [map_pow, map_pow]
        exact pow_lt_pow_left₀ h' zero_le (by norm_num)
      · rw [max_eq_left h'.le, Valuation.map_sub_eq_of_lt_left, map_pow]
        rw [map_pow, map_pow]
        exact pow_lt_pow_left₀ h' zero_le (by norm_num)
    have : term_ajacic w c = term_qmmesj w c ^ 8 := by
      unfold term_ajacic term_qmmesj
      rw [hb, div_pow]
    exact absurd this (ne_of_lt h_delta_lt_2)
  have hc1 : w (c 1) = term_qmmesj w c * norm_sup w c := by
    unfold term_qmmesj
    rw [height_zero_one_bound, max_self, div_mul_cancel₀ _ h_poly_coeff_nonneg]
  have hc0 : w (c 0) = term_qmmesj w c * norm_sup w c := height_zero_one_bound.trans hc1
  have h_kappa_in_set : cross_pair_norm D w c * pair_sup D w c ≤ w 2 * X := by
    have e : conditional_bound_or_sup D w δ c = cross_pair_norm D w c * pair_sup D w c := by
      unfold conditional_bound_or_sup
      simp only [h_intro_hypothesis, ite_true]
    rw [← e]
    exact hN
  have h_val_subring_ne_zero : w (pairwise_wronskian D c 1 0) / norm_sup w c ^ 2 ≤ cross_pair_norm D w c := by
    have e : pairwise_wronskian D c 1 0 = -(pairwise_wronskian D c 0 1) := by
      unfold pairwise_wronskian
      ring
    unfold cross_pair_norm
    rw [e, Valuation.map_neg, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' (le_max_left _ _) le_rfl
  have h12 : w (definition_value_group_decomposition_and_root_selection_2 D c) ≤ w 2 * X * term_qmmesj w c := by
    have e : w (definition_value_group_decomposition_and_root_selection_2 D c) =
        w (pairwise_wronskian D c 3 1) / norm_sup w c ^ 2 * (w (pairwise_wronskian D c 1 0) / norm_sup w c ^ 2) * term_qmmesj w c := by
      simp only [definition_value_group_decomposition_and_root_selection_2, lam, map_mul, map_div₀, map_pow]
      rw [hc0, hc1, hc3]
      field_simp
    rw [e]
    refine mul_le_mul' (le_trans ?_ h_kappa_in_set) le_rfl
    rw [mul_comm (cross_pair_norm D w c)]
    exact mul_le_mul' (hP 3 1) h_val_subring_ne_zero
  have hpos : 0 < w 2 * X := zero_lt_iff.mpr (mul_ne_zero exists_lift_with_decomposition hX)
  have comp_eq_x : w (definition_value_group_decomposition_and_root_selection_2 D c) ≤ w 2 * X :=
    le_trans h12 (mul_le_of_le_one_right zero_le padic_val_bound)
  have h_and_x4_coprime : w (def_valuation_family_main_theorem_2 D c) ≤ X := by
    have hbe : w (diff_eighth_powers c) = term_ajacic w c * norm_sup w c ^ 8 := by
      unfold term_ajacic
      rw [div_mul_cancel₀ _ (pow_ne_zero _ h_poly_coeff_nonneg)]
    have e : w (def_valuation_family_main_theorem_2 D c) =
        (w (pairwise_wronskian D c 3 1) / norm_sup w c ^ 2) ^ 2 * (term_ajacic w c / (w 2 * term_qmmesj w c ^ 6)) := by
      simp only [def_valuation_family_main_theorem_2, lam, map_mul, map_div₀, map_pow]
      rw [hbe, hc1, hc3]
      field_simp
    have hq : w (def_valuation_family_main_theorem_2 D c) ≤ pair_sup D w c ^ 2 * (term_ajacic w c / (w 2 * term_qmmesj w c ^ 6)) := by
      rw [e]
      exact mul_le_mul' (pow_le_pow_left₀ zero_le (hP 3 1) 2) le_rfl
    have central_idempotent_axioms_conclusion : term_hjnnub D w c = (pair_sup D w c ^ 2 * (term_ajacic w c / (w 2 * term_qmmesj w c ^ 6))) ^ 2 := by
      unfold term_hjnnub
      rw [max_eq_right hnb, h_lift_decomposition]
      field_simp
    have hz : term_hjnnub D w c ≤ X ^ 2 :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) morphism_evaluation_at_points
    rw [central_idempotent_axioms_conclusion] at hz
    exact le_trans hq ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp hz)
  refine ⟨comp_eq_x, ?_, fun hlt => lt_of_le_of_lt h12 (mul_lt_of_lt_one_right hpos hlt)⟩
  have hsub := minus_formula_value_group_decomposition_and_root_selection D c kernel_nonzero_3 hs.eq
  have e : definition_value_group_decomposition_and_root_selection_3 D c = 2 * def_valuation_family_main_theorem_2 D c + definition_value_group_decomposition_and_root_selection_2 D c := sub_eq_iff_eq_add.mp hsub
  rw [e]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ comp_eq_x)
  rw [map_mul]
  exact mul_le_mul' le_rfl h_and_x4_coprime

theorem product_formula_shift_invariance_valuation_bounds {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (h1 : c 1 ≠ 0) (h3 : c 3 ≠ 0)
    (h2 : (2 : F) ≠ 0) :
    lam_sq_scaled D c * ratio_c0_c1_power_minus_one_half c =
      (c 1 / c 3 * (pairwise_wronskian D c 3 1 / c 3 ^ 2)) ^ 2 * ((c 0 ^ 4 - c 1 ^ 4) / c 1 ^ 4) := by
  unfold lam_sq_scaled ratio_c0_c1_power_minus_one_half lam
  field_simp

theorem ratio_formula_shift_invariance_valuation_bounds {F : Type} [Field F] (c : Fin 4 → F) (h1 : c 1 ≠ 0)
    (h3 : c 3 ≠ 0) :
    diff_eighth_powers c / c 3 ^ 8 =
      (c 0 ^ 4 - c 1 ^ 4) / c 1 ^ 4 * ((c 0 ^ 4 + c 1 ^ 4) / c 1 ^ 4) * (c 1 / c 3) ^ 8 := by
  unfold diff_eighth_powers
  field_simp
  ring

theorem product_valuation_bound_X {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (hs : sub_equiv_inductive D c) (h2 : w 2 < 1) (hR : def_valuation_family_main_theorem_9 D w δ c) (hb : term_ajacic w c < term_qmmesj w c ^ 8)
    (morphism_evaluation_at_points : def_valuation_family_main_theorem_10 D w δ c ≤ X ^ 2)
    (hnd : (w 2 * (term_qmmesj w c * pair_sup D w c) ^ 2) ^ 2 < def_valuation_family_main_theorem_10 D w δ c) :
    w (lam_sq_scaled D c * ratio_c0_c1_power_minus_one_half c) ≤ X := by
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have h_9 : (2 : F) ≠ 0 := two_ne_zero
  obtain ⟨-, hc3, -, -⟩ := valuation_bounds_under_shift D w δ c hs hR
  have hN : w (c 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr h3
  have hb' : term_ajacic w c = w (diff_eighth_powers c) / w (c 3) ^ 8 := by unfold term_ajacic; rw [← hc3]
  have hr1_witness : term_qmmesj w c = max (w (c 0)) (w (c 1)) / w (c 3) := by unfold term_qmmesj; rw [← hc3]
  have height_zero_one_bound : w (c 0) = w (c 1) := by
    by_contra kernel_nonzero_3
    refine lt_irrefl (term_ajacic w c) (lt_of_lt_of_le hb (le_of_eq ?_))
    rw [hb', hr1_witness, div_pow]
    congr 1
    unfold diff_eighth_powers
    rcases lt_or_gt_of_ne kernel_nonzero_3 with h | h
    · have hlt : w (c 0 ^ 8) < w (c 1 ^ 8) := by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [max_eq_right h.le, Valuation.map_sub_eq_of_lt_right w hlt, map_pow]
    · have hlt : w (c 1 ^ 8) < w (c 0 ^ 8) := by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [max_eq_left h.le, Valuation.map_sub_eq_of_lt_left w hlt, map_pow]
  have hem : term_qmmesj w c = w (c 1 / c 3) := by rw [hr1_witness, height_zero_one_bound, max_self, map_div₀]
  obtain ⟨Y, hY⟩ : ∃ Y : F, Y = (c 0 ^ 4 - c 1 ^ 4) / c 1 ^ 4 := ⟨_, rfl⟩
  obtain ⟨Z, h_diff_on_ball⟩ : ∃ Z : F, Z = (c 0 ^ 4 + c 1 ^ 4) / c 1 ^ 4 := ⟨_, rfl⟩
  have hnb : term_ajacic w c = w Y * w Z * term_qmmesj w c ^ 8 := by
    have e := congrArg w (ratio_formula_shift_invariance_valuation_bounds c h1 h3)
    rw [← hY, ← h_diff_on_ball] at e
    rw [hb', hem]
    simpa only [map_mul, map_div₀, map_pow] using e
  have hE : w (pairwise_wronskian D c 3 1 / c 3 ^ 2) ≤ pair_sup D w c := by
    unfold pair_sup
    rw [map_div₀, map_pow, hc3]
    exact (div_le_div_iff_of_pos_right (zero_lt_iff.mpr (pow_ne_zero 2 (hc3 ▸ hN)))).mpr
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D c q.1 q.2)) (Finset.mem_univ (3, 1)))
  have hL : w (lam_sq_scaled D c * ratio_c0_c1_power_minus_one_half c) =
      (term_qmmesj w c * w (pairwise_wronskian D c 3 1 / c 3 ^ 2)) ^ 2 * w Y := by
    rw [product_formula_shift_invariance_valuation_bounds D c h1 h3 h_9, ← hY, hem]
    simp only [map_mul, map_pow]
  rw [← pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero]
  refine le_trans ?_ morphism_evaluation_at_points
  rcases le_or_gt (w Y) (w 2) with hy | hy
  ·
    have hle : w (lam_sq_scaled D c * ratio_c0_c1_power_minus_one_half c) ≤
        w 2 * (term_qmmesj w c * pair_sup D w c) ^ 2 := by
      rw [hL, mul_comm (w 2)]
      exact mul_le_mul' (pow_le_pow_left₀ zero_le (mul_le_mul' le_rfl hE) 2) hy
    exact (lt_of_le_of_lt (pow_le_pow_left₀ zero_le hle 2) hnd).le
  ·
    have hz : w Z = w Y := by
      have e : Z = Y + 2 := by rw [h_diff_on_ball, hY]; field_simp; ring
      rw [e, Valuation.map_add_eq_of_lt_left w hy]
    have h4 : w 4 = w 2 ^ 2 := by rw [← map_pow w 2 2]; norm_num
    have hmax : max (term_ajacic w c) (w 4 * term_qmmesj w c ^ 8) = term_ajacic w c := by
      apply max_eq_left
      rw [hnb, hz, h4, ← sq]
      exact mul_le_mul' (pow_le_pow_left₀ zero_le hy.le 2) le_rfl
    have log_height_nonneg_2 : Y ≠ 0 := (Valuation.ne_zero_iff w).mp (ne_of_gt (lt_of_le_of_lt zero_le hy))
    have he0 : c 1 / c 3 ≠ 0 := div_ne_zero h1 h3
    have h_kronecker_mul : term_ajacic w c = w (Y * Y * (c 1 / c 3) ^ 8) := by
      rw [hnb, hz, hem]; simp only [map_mul, map_pow]
    have hpos : term_hjnnub D w c = pair_sup D w c ^ 4 * (w Y * w Y * term_qmmesj w c ^ 4) := by
      unfold term_hjnnub
      rw [hmax, mul_div_assoc, h_kronecker_mul, hem]
      congr 1
      simp only [← map_pow, ← map_mul, ← map_div₀]
      congr 1
      field_simp
    have hsq : w (lam_sq_scaled D c * ratio_c0_c1_power_minus_one_half c) ^ 2 =
        w (pairwise_wronskian D c 3 1 / c 3 ^ 2) ^ 4 * (w Y * w Y * term_qmmesj w c ^ 4) := by
      rw [hL, hem]
      simp only [← map_pow, ← map_mul]
      congr 1
      ring
    unfold def_valuation_family_main_theorem_10
    refine le_max_of_le_left (le_max_of_le_right ?_)
    rw [hpos, hsq]
    exact mul_le_mul' (pow_le_pow_left₀ zero_le hE 4) le_rfl

theorem second_order_symbol_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F)
    (h0 : c 0 ≠ 0) (h1 : c 1 ≠ 0) (h3 : c 3 ≠ 0) :
    three_by_three_determinant_minor D c (δ ∘ c) 2 + c 0 * c 1 * c 3 * symbol D δ (c 0 / c 1) (c 1 / c 3) =
      -((δ (c 0) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) * pairwise_wronskian D c 3 1) +
        c 3 / c 1 * (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) *
          pairwise_wronskian D c 1 0 := by
  unfold three_by_three_determinant_minor symbol pairwise_wronskian
  simp only [Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply, Derivation.leibniz_div,
    smul_eq_mul]
  simp [Fin.succAbove]
  field_simp
  ring

theorem symbol_expression_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hap : approximation_sequence 2 w δ)
    (h0 : c 0 ≠ 0) (h1 : c 1 ≠ 0) (h3 : c 3 ≠ 0) :
    w (three_by_three_determinant_minor D c (δ ∘ c) 2 + c 0 * c 1 * c 3 * symbol D δ (c 0 / c 1) (c 1 / c 3)) ≤
      w 2 * max (w (c 0) * w (pairwise_wronskian D c 3 1)) (w (c 3) * w (pairwise_wronskian D c 1 0)) := by
  have e2 : w ((2 : ℕ) : F) = w 2 := by rw [Nat.cast_ofNat]
  have hA := hap.mul (c 0 / c 1) (c 1)
  have hB := hap.mul (c 1 / c 3) (c 3)
  rw [e2, ← map_mul, div_mul_cancel₀ _ h1] at hA
  rw [e2, ← map_mul, div_mul_cancel₀ _ h3] at hB
  rw [second_order_symbol_identity D δ c h0 h1 h3]
  have hw1 : w (c 1) ≠ 0 := by simpa using h1
  refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
  · refine le_trans ?_ (mul_le_mul_right (le_max_left _ _) _)
    rw [Valuation.map_neg, map_mul, ← mul_assoc]
    exact mul_le_mul_left hA _
  · refine le_trans ?_ (mul_le_mul_right (le_max_right _ _) _)
    rw [map_mul, map_mul, map_div₀]
    calc w (c 3) / w (c 1) * w (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) *
          w (pairwise_wronskian D c 1 0) ≤ w (c 3) / w (c 1) * (w 2 * w (c 1)) * w (pairwise_wronskian D c 1 0) := by
          gcongr
      _ = w 2 * (w (c 3) * w (pairwise_wronskian D c 1 0)) := by
          rw [div_eq_mul_inv]
          calc w (c 3) * (w (c 1))⁻¹ * (w 2 * w (c 1)) * w (pairwise_wronskian D c 1 0)
              = w 2 * (w (c 3) * w (pairwise_wronskian D c 1 0)) * ((w (c 1))⁻¹ * w (c 1)) := by
                simp only [mul_comm, mul_left_comm, mul_assoc]
            _ = _ := by rw [inv_mul_cancel₀ hw1, mul_one]

theorem comm_monoid_power_identity_shift_invariance_valuation_bounds {M : Type} [CommMonoid M] (e t m : M) :
    e ^ 4 * (t * t * m ^ 8) ^ 2 = (t * (m * e) ^ 2) ^ 2 * (m ^ 4 * (t * t * m ^ 8)) := by
  simp only [pow_succ, pow_zero, one_mul]
  ac_rfl

theorem valuation_case_analysis_conclusion (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice) (h_cond_2 : choice_nonvanishing) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (morphism_evaluation_at_points : exists_transformed_bound D S.base_valuation S.δ0 (flat_case_split (algebraMap K F z) i a) X)
    (hF : ¬ normalization_structure D S.base_valuation S.δ0 (flat_case_split (algebraMap K F z) i a) X) (s : Bool)
    (hR : def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) (i, s)))
    (h2 : def_valuation_family_main_theorem_10 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : conditional_bound_or_sup D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) (i, s)) ≤ S.base_valuation 2 * X)
    (hA : (cross_pair_norm D S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) * pair_sup D S.base_valuation (permuted_b a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2) (hB : term_ajacic S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) < term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) ^ 8 ∧ S.base_valuation (def_valuation_family_main_theorem_3 D S.δ0 (permuted_b a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : term_hjnnub D S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) = X ^ 2) (h_intro_hypothesis : term_ajacic S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) ≤ S.base_valuation 4 * term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) ^ 8)
    (hS0 : S.base_valuation (def_valuation_family_main_theorem_2 D (permuted_b a (algebraMap K F z) (i, s))) = X)
    (heq : term_ajacic S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) = S.base_valuation 4 * term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) ^ 8) :
    special_valuation_conditions S (permuted_b a (algebraMap K F z) (i, s)) X := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have exists_lift_with_decomposition : S.base_valuation 2 < 1 := by
    have e : (2 : F) = ((2 : ℕ) : F) := by norm_num
    rw [e]; exact S.small
  obtain ⟨⟨h_log_height_nonneg_3, specialized_chart_implication, -⟩, -⟩ := ht
  set c := permuted_b a (algebraMap K F z) (i, s) with hc
  have eval2_homogeneous_scaling_compatible_embedding_lifting : sub_equiv_inductive D c := (h_module_ext K F D S.base_valuation S.δ0 a (algebraMap K F z) exists_lift_with_decomposition S.alpha_idempotent_on_projection hz' hs (i, s)).1
  obtain ⟨norm_inv_two_complex_le_one, hc3, -, -⟩ := valuation_bounds_under_shift D S.base_valuation S.δ0 c eval2_homogeneous_scaling_compatible_embedding_lifting hR
  have hp0 : 0 < S.base_valuation (c 0) :=
    lt_of_le_of_ne zero_le' (Ne.symm ((Valuation.ne_zero_iff _).mpr (eval2_homogeneous_scaling_compatible_embedding_lifting.ne 0)))
  have hnA : norm_sup S.base_valuation c ≠ 0 := by
    refine (lt_of_lt_of_le hp0 ?_).ne'
    exact Finset.le_sup (f := fun j => S.base_valuation (c j)) (Finset.mem_univ 0)
  have hem : term_qmmesj S.base_valuation c ≠ 0 := by
    unfold term_qmmesj
    exact div_ne_zero (lt_of_lt_of_le hp0 (le_max_left _ _)).ne' hnA
  have h4 : S.base_valuation 4 = S.base_valuation 2 * S.base_valuation 2 := by rw [← map_mul]; norm_num
  have left_factor_ne_zero : S.base_valuation 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have hnab_bound : term_ajacic S.base_valuation c ≠ 0 := by
    rw [heq, h4]; exact mul_ne_zero (mul_ne_zero left_factor_ne_zero left_factor_ne_zero) (pow_ne_zero _ hem)
  have height_zero_one_bound : S.base_valuation (c 0) = S.base_valuation (c 1) := by
    by_contra kernel_nonzero_3
    have opaque_ten_hypothesis_implication_chain : term_ajacic S.base_valuation c = term_qmmesj S.base_valuation c ^ 8 := by
      unfold term_ajacic term_qmmesj diff_eighth_powers
      rw [div_pow]
      congr 1
      rcases lt_or_gt_of_ne kernel_nonzero_3 with h | h
      · rw [max_eq_right h.le, Valuation.map_sub_eq_of_lt_right, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)
      · rw [max_eq_left h.le, Valuation.map_sub_eq_of_lt_left, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)
    exact absurd hB.1 (by rw [opaque_ten_hypothesis_implication_chain]; exact lt_irrefl _)
  have hX : X = S.base_valuation 2 * (term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c) ^ 2 := by
    have hp := hpos
    unfold term_hjnnub at hp
    rw [← heq, max_self, div_eq_iff (mul_ne_zero (pow_ne_zero _ hem) hnab_bound), heq, h4,
      comm_monoid_power_identity_shift_invariance_valuation_bounds] at hp
    have h_z_nonneg : term_qmmesj S.base_valuation c ^ 4 * (S.base_valuation 2 * S.base_valuation 2 * term_qmmesj S.base_valuation c ^ 8) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hem) (mul_ne_zero (mul_ne_zero left_factor_ne_zero left_factor_ne_zero) (pow_ne_zero _ hem))
    exact ((pow_left_inj₀ zero_le' zero_le' two_ne_zero).mp (mul_right_cancel₀ h_z_nonneg hp)).symm
  have hN' : cross_pair_norm D S.base_valuation c * pair_sup D S.base_valuation c ≤ S.base_valuation 2 * X := by
    unfold conditional_bound_or_sup at hN
    rwa [if_pos (le_of_eq (by rw [h2, hX]))] at hN
  exact ⟨eval2_homogeneous_scaling_compatible_embedding_lifting, h_log_height_nonneg_3, specialized_chart_implication, hR, height_zero_one_bound, norm_inv_two_complex_le_one, hc3, heq, hX, hS0, hN',
    lt_of_pow_lt_pow_left₀ 2 zero_le' hB.2⟩

theorem nat_cast_valuation_le_one_shift_invariance_valuation_bounds {F : Type} [Field F] (w : Valuation F Γ) (n : ℕ) :
    w (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact le_trans (Valuation.map_add _ _ _) (max_le ih (le_of_eq (map_one w)))

theorem delta_one_valuation_bound_shift_invariance_valuation_bounds {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : approximation_sequence 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := hap.mul 1 1
  simp only [mul_one, one_mul, map_one] at h
  have e : δ 1 - δ 1 - δ 1 = - δ 1 := by ring
  rwa [e, Valuation.map_neg] at h

theorem delta_multiplicative_error_bound_shift_invariance_valuation_bounds {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : approximation_sequence 2 w δ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ (x * y) / (x * y) - δ x / x - δ y / y) ≤ w 2 := by
  have h := hap.mul x y
  have e : δ (x * y) / (x * y) - δ x / x - δ y / y =
      (δ (x * y) - x * δ y - y * δ x) * (x * y)⁻¹ := by
    field_simp
    ring
  have hxy : w (x * y) ≠ 0 := (Valuation.ne_zero_iff _).mpr (mul_ne_zero hx hy)
  rw [e, map_mul, map_inv₀]
  calc w (δ (x * y) - x * δ y - y * δ x) * (w (x * y))⁻¹
      ≤ w 2 * (w x * w y) * (w (x * y))⁻¹ := mul_le_mul_left h _
    _ = w 2 := by rw [← map_mul, mul_assoc, mul_inv_cancel₀ hxy, mul_one]

theorem delta_inverse_valuation_bound_shift_invariance_valuation_bounds {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : approximation_sequence 2 w δ) {x : F} (hx : x ≠ 0) :
    w (δ x⁻¹ / x⁻¹ + δ x / x) ≤ w 2 := by
  have h := delta_multiplicative_error_bound_shift_invariance_valuation_bounds hap hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, div_one] at h
  have e : δ x⁻¹ / x⁻¹ + δ x / x = δ 1 - (δ 1 - δ x / x - δ x⁻¹ / x⁻¹) := by ring
  rw [e]
  exact le_trans (Valuation.map_sub _ _ _) (max_le (delta_one_valuation_bound_shift_invariance_valuation_bounds hap) h)

theorem delta_power_rule_error_bound {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : approximation_sequence 2 w δ) {x : F} (hx : x ≠ 0) (n : ℕ) :
    w (δ (x ^ n) / x ^ n - n * (δ x / x)) ≤ w 2 := by
  induction n with
  | zero => simpa using delta_one_valuation_bound_shift_invariance_valuation_bounds hap
  | succ n ih =>
    have h := delta_multiplicative_error_bound_shift_invariance_valuation_bounds hap (pow_ne_zero n hx) hx
    have e : δ (x ^ (n + 1)) / x ^ (n + 1) - ((n + 1 : ℕ) : F) * (δ x / x) =
        (δ (x ^ n * x) / (x ^ n * x) - δ (x ^ n) / x ^ n - δ x / x) +
          (δ (x ^ n) / x ^ n - n * (δ x / x)) := by
      rw [← pow_succ]
      push_cast
      ring
    rw [e]
    exact le_trans (Valuation.map_add _ _ _) (max_le h ih)

theorem symbol_expansion_formula_shift_invariance_valuation_bounds {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    symbol D δ g h = δ g / g * (D h / h) - δ h / h * (D g / g) := by
  unfold symbol
  field_simp

theorem derivation_inverse_log_negation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {h : F} (hh : h ≠ 0) : D h⁻¹ / h⁻¹ = -(D h / h) := by
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem derivation_power_eight_log_sum {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g k : F} (hg : g ≠ 0) (hk : k ≠ 0) :
    D (g * k ^ 8) / (g * k ^ 8) = D g / g + 8 * (D k / k) := by
  rw [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, nsmul_eq_mul,
    smul_eq_mul]
  field_simp
  push_cast
  ring

theorem valuation_bound_symbol_quotient {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (hap : approximation_sequence 2 w δ) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) :
    w (symbol D δ (g * h⁻¹ ^ 8) h⁻¹ + symbol D δ g h) ≤
      w 2 * max (w (D h / h)) (w (D (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8))) := by
  have hk : h⁻¹ ≠ 0 := inv_ne_zero hh
  have truncated_lemma : h⁻¹ ^ 8 ≠ 0 := pow_ne_zero 8 hk
  have hg' : g * h⁻¹ ^ 8 ≠ 0 := mul_ne_zero hg truncated_lemma
  have implies_euclidean_plane := delta_inverse_valuation_bound_shift_invariance_valuation_bounds hap hh
  have fourier_parity : w (δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g + 8 * (δ h / h)) ≤ w 2 := by
    have e : δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g + 8 * (δ h / h) =
        (δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g - δ (h⁻¹ ^ 8) / h⁻¹ ^ 8) +
          (δ (h⁻¹ ^ 8) / h⁻¹ ^ 8 - ((8 : ℕ) : F) * (δ h⁻¹ / h⁻¹)) +
          ((8 : ℕ) : F) * (δ h⁻¹ / h⁻¹ + δ h / h) := by
      push_cast
      ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans (Valuation.map_add _ _ _)
      (max_le (delta_multiplicative_error_bound_shift_invariance_valuation_bounds hap hg truncated_lemma) (delta_power_rule_error_bound hap hk 8))) ?_)
    rw [map_mul]
    calc w ((8 : ℕ) : F) * w (δ h⁻¹ / h⁻¹ + δ h / h) ≤ 1 * w 2 :=
          mul_le_mul' (nat_cast_valuation_le_one_shift_invariance_valuation_bounds w 8) implies_euclidean_plane
      _ = w 2 := one_mul _
  have key : symbol D δ (g * h⁻¹ ^ 8) h⁻¹ + symbol D δ g h =
      -((δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g + 8 * (δ h / h)) * (D h / h) +
        (δ h⁻¹ / h⁻¹ + δ h / h) * (D (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8))) := by
    rw [symbol_expansion_formula_shift_invariance_valuation_bounds D δ hg' hk, symbol_expansion_formula_shift_invariance_valuation_bounds D δ hg hh,
      derivation_power_eight_log_sum D hg hk, derivation_inverse_log_negation D hh]
    ring
  rw [key, Valuation.map_neg]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_) <;> rw [map_mul]
  · exact le_trans (mul_le_mul_left fourier_parity _) (mul_le_mul_right (le_max_left _ _) _)
  · exact le_trans (mul_le_mul_left implies_euclidean_plane _) (mul_le_mul_right (le_max_right _ _) _)

theorem transformed_tuple_symbol_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (kernel_nonzero_3 : ∀ i, c i ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    def_valuation_family_main_theorem_3 D δ (swap_last_two c) - def_valuation_family_main_theorem_3 D δ c = -(diff_eighth_powers c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4)) *
      (symbol D δ (diff_eighth_powers c / c 3 ^ 8 * (c 1 / c 3)⁻¹ ^ 8) (c 1 / c 3)⁻¹ +
        symbol D δ (diff_eighth_powers c / c 3 ^ 8) (c 1 / c 3)) := by
  have h1 := kernel_nonzero_3 1
  have h3 := kernel_nonzero_3 3
  have bounded_height_and_index_main_implication : swap_last_two c 1 = c 3 := rfl
  have nonzero_weight_existence_main_implication_chains_2 : swap_last_two c 3 = c 1 := rfl
  have ratio_bilinear_derivation_difference : diff_eighth_powers (swap_last_two c) = diff_eighth_powers c := by
    show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8
    linear_combination (-1 : F) * heq
  have e1 : diff_eighth_powers (swap_last_two c) / swap_last_two c 3 ^ 8 = diff_eighth_powers c / c 3 ^ 8 * (c 1 / c 3)⁻¹ ^ 8 := by
    rw [ratio_bilinear_derivation_difference, nonzero_weight_existence_main_implication_chains_2]
    field_simp
  have e2 : swap_last_two c 1 / swap_last_two c 3 = (c 1 / c 3)⁻¹ := by
    rw [bounded_height_and_index_main_implication, nonzero_weight_existence_main_implication_chains_2, inv_div]
  have bounded_rational_projection_from_linear_map : lam D (swap_last_two c) = - lam D c := by
    show (c 1 * D (c 3) - c 3 * D (c 1)) / (c 3 * c 1) =
      -((c 3 * D (c 1) - c 1 * D (c 3)) / (c 1 * c 3))
    field_simp
    ring
  unfold def_valuation_family_main_theorem_3
  rw [e1, e2, ratio_bilinear_derivation_difference, bounded_rational_projection_from_linear_map, bounded_height_and_index_main_implication, nonzero_weight_existence_main_implication_chains_2]
  field_simp
  ring

theorem ratio_log_derivative_equals_lam {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (kernel_nonzero_3 : ∀ i, c i ≠ 0) :
    D (c 1 / c 3) / (c 1 / c 3) = lam D c := by
  have h1 := kernel_nonzero_3 1
  have h3 := kernel_nonzero_3 3
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  unfold lam pairwise_wronskian
  field_simp

theorem transformed_ratio_log_derivative_formula {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (kernel_nonzero_3 : ∀ i, c i ≠ 0) (hb : c 0 ^ 8 ≠ c 1 ^ 8) :
    D (diff_eighth_powers c / c 3 ^ 8 * (c 1 / c 3)⁻¹ ^ 8) / (diff_eighth_powers c / c 3 ^ 8 * (c 1 / c 3)⁻¹ ^ 8) =
      8 * c 0 ^ 7 * pairwise_wronskian D c 1 0 / (c 1 * diff_eighth_powers c) := by
  have h0 := kernel_nonzero_3 0
  have h1 := kernel_nonzero_3 1
  have h3 := kernel_nonzero_3 3
  have hb' : c 0 ^ 8 - c 1 ^ 8 ≠ 0 := sub_ne_zero.mpr hb
  have eg : diff_eighth_powers c / c 3 ^ 8 * (c 1 / c 3)⁻¹ ^ 8 = (c 0 ^ 8 - c 1 ^ 8) / c 1 ^ 8 := by
    unfold diff_eighth_powers
    field_simp
  rw [eg, Derivation.leibniz_div, map_sub, Derivation.leibniz_pow, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  unfold pairwise_wronskian diff_eighth_powers
  field_simp
  push_cast
  ring

theorem transformed_tuple_valuation_bound_shift_invariance_valuation_bounds {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ) (h2 : w 2 < 1)
    (c : Fin 4 → F) (X N : Γ) (kernel_nonzero_3 : ∀ i, c i ≠ 0) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (hb : c 0 ^ 8 ≠ c 1 ^ 8) (hc : ∀ i, w (c i) = N) (hnA : norm_sup w c = N)
    (hbe : w (diff_eighth_powers c) = w 4 * N ^ 8) (h_log_height_nonneg_3 : X ≠ 0) (hX : X = w 2 * pair_sup D w c ^ 2)
    (h_and_x4_coprime : w (def_valuation_family_main_theorem_2 D c) = X) (hnn : cross_pair_norm D w c * pair_sup D w c ≤ w 2 * X)
    (h_final_prop : w (def_valuation_family_main_theorem_3 D δ c) < X) :
    w (def_valuation_family_main_theorem_3 D δ (swap_last_two c)) < X := by
  have h1 := kernel_nonzero_3 1
  have h3 := kernel_nonzero_3 3
  have height_of_finite_family_nonneg : w 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have valuation_bound_submodule_2 : N ≠ 0 := by rw [← hc 0]; exact (Valuation.ne_zero_iff _).mpr (kernel_nonzero_3 0)
  have h_lift_decomposition : w 4 = w 2 * w 2 := by rw [← map_mul]; norm_num
  have j_inv_cubed_eq : w 8 = w 2 * w 2 * w 2 := by rw [← map_mul, ← map_mul]; norm_num
  have is_homogeneous : w (lam D c) ^ 2 * w 2 = X := by
    have e : def_valuation_family_main_theorem_2 D c = lam D c ^ 2 * (diff_eighth_powers c / (2 * c 1 ^ 4 * c 3 ^ 4)) := by
      unfold def_valuation_family_main_theorem_2
      ring
    rw [← h_and_x4_coprime, e, map_mul, map_pow, map_div₀, map_mul, map_mul, map_pow, map_pow, hc 1, hc 3,
      hbe, h_lift_decomposition]
    congr 1
    field_simp
  have hep : w (lam D c) = pair_sup D w c := by
    have e : w (lam D c) ^ 2 * w 2 = pair_sup D w c ^ 2 * w 2 := by rw [is_homogeneous, hX, mul_comm]
    exact pow_left_injective two_ne_zero (mul_right_cancel₀ height_of_finite_family_nonneg e)
  have h_pow_pos_2 : pair_sup D w c ≠ 0 := by
    intro h
    apply h_log_height_nonneg_3
    rw [hX, h]
    simp
  have hQ : w (8 * c 0 ^ 7 * pairwise_wronskian D c 1 0 / (c 1 * diff_eighth_powers c)) = w 2 * (w (pairwise_wronskian D c 1 0) / N ^ 2) := by
    rw [map_div₀, map_mul, map_mul, map_mul, map_pow, j_inv_cubed_eq, hc 0, hc 1, hbe, h_lift_decomposition]
    field_simp
  have intertwining_structured_decomposition_partition_3 : w (pairwise_wronskian D c 1 0) ≤ max (w (pairwise_wronskian D c 0 1)) (w (pairwise_wronskian D c 2 3)) := by
    have e : pairwise_wronskian D c 1 0 = - pairwise_wronskian D c 0 1 := by
      unfold pairwise_wronskian
      ring
    rw [e, Valuation.map_neg]
    exact le_max_left _ _
  have h_admissible_eq : w (pairwise_wronskian D c 1 0) / N ^ 2 ≤ cross_pair_norm D w c := by
    unfold cross_pair_norm
    rw [hnA, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_left intertwining_structured_decomposition_partition_3 _
  have h_dot_product_nonneg_2 : cross_pair_norm D w c ≤ w 2 * w 2 * pair_sup D w c := by
    refine le_of_mul_le_mul_right ?_ (zero_lt_iff.mpr h_pow_pos_2)
    calc cross_pair_norm D w c * pair_sup D w c ≤ w 2 * X := hnn
      _ = w 2 * w 2 * pair_sup D w c * pair_sup D w c := by rw [hX]; simp only [sq, mul_assoc]
  have height_eq_one_when_in_ring : w 2 ≤ 1 := le_of_lt h2
  have prime_le_pb : w (8 * c 0 ^ 7 * pairwise_wronskian D c 1 0 / (c 1 * diff_eighth_powers c)) ≤ w (lam D c) := by
    rw [hQ, hep]
    calc w 2 * (w (pairwise_wronskian D c 1 0) / N ^ 2) ≤ w 2 * (w 2 * w 2 * pair_sup D w c) :=
          mul_le_mul_right (le_trans h_admissible_eq h_dot_product_nonneg_2) _
      _ ≤ 1 * (1 * 1 * pair_sup D w c) :=
          mul_le_mul' height_eq_one_when_in_ring (mul_le_mul_left (mul_le_mul' height_eq_one_when_in_ring height_eq_one_when_in_ring) _)
      _ = pair_sup D w c := by simp
  have hg : diff_eighth_powers c / c 3 ^ 8 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hb) (pow_ne_zero 8 h3)
  have hh : c 1 / c 3 ≠ 0 := div_ne_zero h1 h3
  have theta_series_eq := valuation_bound_symbol_quotient D hap hg hh
  rw [ratio_log_derivative_equals_lam D c kernel_nonzero_3, transformed_ratio_log_derivative_formula D c kernel_nonzero_3 hb, max_eq_left prime_le_pb] at theta_series_eq
  have h_ess_finite_eq : def_valuation_family_main_theorem_2 D c = diff_eighth_powers c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * lam D c := by
    unfold def_valuation_family_main_theorem_2
    ring
  have hdiff : w (def_valuation_family_main_theorem_3 D δ (swap_last_two c) - def_valuation_family_main_theorem_3 D δ c) ≤ w 2 * X := by
    rw [transformed_tuple_symbol_identity D δ c kernel_nonzero_3 heq, map_mul, Valuation.map_neg]
    calc w (diff_eighth_powers c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4)) *
          w (symbol D δ (diff_eighth_powers c / c 3 ^ 8 * (c 1 / c 3)⁻¹ ^ 8) (c 1 / c 3)⁻¹ +
            symbol D δ (diff_eighth_powers c / c 3 ^ 8) (c 1 / c 3))
        ≤ w (diff_eighth_powers c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4)) * (w 2 * w (lam D c)) :=
          mul_le_mul_right theta_series_eq _
      _ = w 2 * w (def_valuation_family_main_theorem_2 D c) := by rw [h_ess_finite_eq, map_mul, mul_left_comm]
      _ = w 2 * X := by rw [h_and_x4_coprime]
  have hlt : w 2 * X < X := by
    calc w 2 * X < 1 * X := mul_lt_mul_of_pos_right h2 (zero_lt_iff.mpr h_log_height_nonneg_3)
      _ = X := one_mul X
  have e : def_valuation_family_main_theorem_3 D δ (swap_last_two c) = (def_valuation_family_main_theorem_3 D δ (swap_last_two c) - def_valuation_family_main_theorem_3 D δ c) + def_valuation_family_main_theorem_3 D δ c := by ring
  rw [e]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (lt_of_le_of_lt hdiff hlt) h_final_prop)

theorem transformed_tuple_preserves_condition (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (c : Fin 4 → F) (X : Γ)
    (hC : special_valuation_conditions S c X) (h1 : term_qmmesj S.base_valuation c = 1)
    (hs' : sub_equiv_inductive D (swap_last_two c)) :
    special_valuation_conditions S (swap_last_two c) X := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hs, hX, specialized_chart_implication, hR, height_zero_one_bound, h2n, h_arith_eq, hnb, hXe, h_and_x4_coprime, hnn, h_final_prop⟩ := hC
  obtain ⟨-, -, h_remainder_2, -⟩ := valuation_bounds_under_shift D S.base_valuation S.δ0 c hs hR
  obtain ⟨h_main_apply, hep⟩ := shift_preserves_valuation_conditions D S.base_valuation S.δ0 c hs hR h1
  have kernel_nonzero_3 := hs.ne
  have h_norm_convergence := valuation_invariant_under_reversal S.base_valuation c
  have valuation_bound_submodule_2 : norm_sup S.base_valuation c ≠ 0 := by rw [← h2n]; exact (Valuation.ne_zero_iff _).mpr (kernel_nonzero_3 2)
  have hmax : max (S.base_valuation (c 0)) (S.base_valuation (c 1)) = norm_sup S.base_valuation c := by
    have e := h1
    unfold term_qmmesj at e
    exact (div_eq_one_iff_eq valuation_bound_submodule_2).mp e
  have hc0 : S.base_valuation (c 0) = norm_sup S.base_valuation c := by rw [← hmax, ← height_zero_one_bound, max_self]
  have hc1 : S.base_valuation (c 1) = norm_sup S.base_valuation c := by rw [← height_zero_one_bound, hc0]
  have ratio_bilinear_derivation_difference : diff_eighth_powers (swap_last_two c) = diff_eighth_powers c := by
    show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8
    linear_combination (-1 : F) * hs.eq
  have h_counting_eq : term_ajacic S.base_valuation (swap_last_two c) = term_ajacic S.base_valuation c := by unfold term_ajacic; rw [ratio_bilinear_derivation_difference, h_norm_convergence]
  have h_dot_product_nonneg : cross_pair_norm D S.base_valuation (swap_last_two c) = cross_pair_norm D S.base_valuation c := by
    show max (S.base_valuation (pairwise_wronskian D c 2 3)) (S.base_valuation (pairwise_wronskian D c 0 1)) / norm_sup S.base_valuation (swap_last_two c) ^ 2 = _
    rw [max_comm, h_norm_convergence]
    rfl
  have hbe : S.base_valuation (diff_eighth_powers c) = S.base_valuation 4 * norm_sup S.base_valuation c ^ 8 := by
    have e := hnb
    rw [h1, one_pow, mul_one] at e
    unfold term_ajacic at e
    exact (div_eq_iff (pow_ne_zero 8 valuation_bound_submodule_2)).mp e
  have hci : ∀ i, S.base_valuation (c i) = norm_sup S.base_valuation c := by
    intro i
    fin_cases i
    · exact hc0
    · exact hc1
    · exact h2n
    · exact h_arith_eq
  refine ⟨hs', hX, specialized_chart_implication, h_main_apply, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show S.base_valuation (c 2) = S.base_valuation (c 3)
    rw [h2n, h_arith_eq]
  · show S.base_valuation (c 0) = _
    rw [h_norm_convergence, hc0]
  · show S.base_valuation (c 1) = _
    rw [h_norm_convergence, hc1]
  · rw [h_counting_eq, hnb, h_remainder_2, h1]
  · rw [hXe, h_remainder_2, h1, hep]
  · rw [derivation_invariant_under_reversal D c kernel_nonzero_3 hs.eq, h_and_x4_coprime]
  · rw [h_dot_product_nonneg, hep]
    exact hnn
  · refine transformed_tuple_valuation_bound_shift_invariance_valuation_bounds D S.base_valuation S.δ0 S.alpha_idempotent_on_projection S.small c X (norm_sup S.base_valuation c) kernel_nonzero_3 hs.eq hs.off.1
      hci rfl hbe hX ?_ h_and_x4_coprime hnn h_final_prop
    rw [hXe, h1, one_mul]

theorem delta_power_succ_valuation_bound {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : approximation_sequence 2 w δ) (g : F) (n : ℕ) :
    w (δ (g ^ (n + 1)) - ((n : F) + 1) * g ^ n * δ g) ≤ w 2 * w g ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm := hap.mul (g ^ (n + 1)) g
    simp only [Nat.cast_ofNat] at hm
    have e : δ (g ^ (n + 1 + 1)) - (((n + 1 : ℕ) : F) + 1) * g ^ (n + 1) * δ g =
        (δ (g ^ (n + 1) * g) - g ^ (n + 1) * δ g - g * δ (g ^ (n + 1))) +
          g * (δ (g ^ (n + 1)) - ((n : F) + 1) * g ^ n * δ g) := by
      rw [← pow_succ]
      push_cast
      ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · refine le_trans hm (le_of_eq ?_)
      rw [map_pow, pow_succ (w g) (n + 1)]
    · rw [map_mul]
      calc w g * w (δ (g ^ (n + 1)) - ((n : F) + 1) * g ^ n * δ g)
          ≤ w g * (w 2 * w g ^ (n + 1)) := mul_le_mul' le_rfl ih
        _ = w 2 * w g ^ (n + 1 + 1) := by rw [pow_succ (w g) (n + 1)]; ac_rfl

theorem quotient_valuation_lt_one_shift_invariance_valuation_bounds {F : Type} [Field F] (w : Valuation F Γ) {x y : F} (hy : y ≠ 0)
    (h : w x < w y) : w (x / y) < 1 := by
  rw [map_div₀]
  exact (div_lt_one₀ ((Valuation.pos_iff w).mpr hy)).mpr h

theorem eighth_power_symbol_valuation_bound (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : approximation_sequence 2 w δ) (A b : F) (hA : A ≠ 0) (hb : b ≠ 0) (h_param_power_bound : D b ≠ 0)
    (hA1 : w (A - 1) < 1) (hA2 : w (A ^ 2 - 1) < 1) (hE : w (A ^ 8 - 1) = w 4) :
    w ((A ^ 8 - 1) * symbol D δ (b ^ 8 * (A ^ 8 - 1)) b / (4 * (D b / b)) -
      (A ^ 8 * (2 * symbol D δ A b / (D b / b)) + (A ^ 4 - 1) / 2)) < 1 := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h_pow_le_pow_6 : (2 : F) ≠ 0 := two_ne_zero
  have h_bound_40 : (4 : F) ≠ 0 := by norm_num
  have h_val_pos_5 : 0 < w 2 := (Valuation.pos_iff w).mpr h_pow_le_pow_6
  have h_lift_decomposition : w 4 = w 2 * w 2 := by rw [← map_mul]; norm_num
  have h_w_pos_3 : 0 < w 4 := (Valuation.pos_iff w).mpr h_bound_40
  have h_e_eq_zero : A ^ 8 - 1 ≠ 0 := by
    intro h
    rw [h, map_zero] at hE
    exact absurd hE.symm (ne_of_gt h_w_pos_3)
  have hP0 : b ^ 8 ≠ 0 := pow_ne_zero _ hb
  set E := A ^ 8 - 1 with h_e_def
  set P := b ^ 8 with h_p_def
  have hDE : D E = 8 * A ^ 7 * D A := by
    rw [h_e_def, map_sub, Derivation.map_one_eq_zero, Derivation.leibniz_pow]
    simp only [nsmul_eq_mul, smul_eq_mul]
    norm_num
    ring
  have h_divisor : D P = 8 * b ^ 7 * D b := by
    rw [h_p_def, Derivation.leibniz_pow]
    simp only [nsmul_eq_mul, smul_eq_mul]
    norm_num
    ring
  have h_decomposition_eq : D (P * E) = P * (8 * A ^ 7 * D A) + E * (8 * b ^ 7 * D b) := by
    rw [Derivation.leibniz, hDE, h_divisor, smul_eq_mul, smul_eq_mul]
  have key : E * symbol D δ (P * E) b / (4 * (D b / b)) -
      (A ^ 8 * (2 * symbol D δ A b / (D b / b)) + (A ^ 4 - 1) / 2) =
      (δ E / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1)) / 2 +
        (δ (P * E) - P * δ E - E * δ P) / (4 * P) +
        E * (δ P - (((7 : ℕ) : F) + 1) * b ^ 7 * δ b) / (4 * P) := by
    unfold symbol
    rw [h_decomposition_eq]
    rw [h_p_def]
    field_simp
    push_cast
    ring
  rw [key]
  have hr := (polynomial_evaluation_main_result K F w δ h2 hap).2 A hA1
  refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_
  · apply quotient_valuation_lt_one_shift_invariance_valuation_bounds w h_pow_le_pow_6
    refine lt_of_le_of_lt hr (max_lt ?_ (max_lt ?_ ?_))
    · rw [map_mul]; exact mul_lt_of_lt_one_right h_val_pos_5 hA2
    · rw [h_lift_decomposition]; exact mul_lt_of_lt_one_right h_val_pos_5 h2
    · rw [hE, h_lift_decomposition]; exact mul_lt_of_lt_one_right h_val_pos_5 h2
  · apply quotient_valuation_lt_one_shift_invariance_valuation_bounds w (mul_ne_zero h_bound_40 hP0)
    have hm := hap.mul P E
    simp only [Nat.cast_ofNat] at hm
    refine lt_of_le_of_lt hm ?_
    rw [map_mul, hE]
    have hpos : 0 < w P * w 4 := mul_pos ((Valuation.pos_iff w).mpr hP0) h_w_pos_3
    calc w 2 * (w P * w 4) < w P * w 4 := mul_lt_of_lt_one_left hpos h2
      _ = w 4 * w P := mul_comm _ _
  · apply quotient_valuation_lt_one_shift_invariance_valuation_bounds w (mul_ne_zero h_bound_40 hP0)
    have hp : w (δ P - (((7 : ℕ) : F) + 1) * b ^ 7 * δ b) ≤ w 2 * w b ^ 8 :=
      delta_power_succ_valuation_bound hap b 7
    rw [map_mul, map_mul, hE]
    refine mul_lt_mul_of_pos_left (lt_of_le_of_lt hp ?_) h_w_pos_3
    have hpos : 0 < w P := (Valuation.pos_iff w).mpr hP0
    rw [h_p_def, map_pow] at hpos ⊢
    exact mul_lt_of_lt_one_left hpos h2

theorem delta_approximation_difference_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (h2 : w 2 < 1)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (A b : F) (hA : A ≠ 0) (hb : b ≠ 0)
    (h_param_power_bound : D b ≠ 0) (hμ : w (D A / A) ≤ w 4 * w (D b / b)) :
    w (2 * symbol D δ' A b / (D b / b) - 2 * symbol D δ A b / (D b / b)) < 1 := by
  have h_last_bound : D b / b ≠ 0 := div_ne_zero h_param_power_bound hb
  have ring_equiv_mul_div_identity : 0 < w (D b / b) := (Valuation.pos_iff w).mpr h_last_bound
  have h_lift_decomposition : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_one' (le_of_lt h2) (le_of_lt h2)
  have e : 2 * symbol D δ' A b / (D b / b) - 2 * symbol D δ A b / (D b / b) =
      2 * ((δ' A - δ A - φ * D A) / A) -
        2 * ((D A / A) / (D b / b)) * ((δ' b - δ b - φ * D b) / b) := by
    unfold symbol
    field_simp
    ring
  rw [e]
  have hq : ∀ g, g ≠ 0 → w ((δ' g - δ g - φ * D g) / g) ≤ w 2 := fun g hg => by
    rw [map_div₀]
    exact (div_le_iff₀ ((Valuation.pos_iff w).mpr hg)).mpr (hc g)
  refine Valuation.map_sub_lt _ ?_ ?_
  · rw [map_mul]
    exact mul_lt_one' h2 (lt_of_le_of_lt (hq A hA) h2)
  · rw [map_mul, map_mul]
    have hy : w ((D A / A) / (D b / b)) ≤ 1 := by
      rw [map_div₀]
      exact (div_le_one₀ ring_equiv_mul_div_identity).mpr (le_trans hμ (mul_le_of_le_one_left (zero_le') h_lift_decomposition))
    refine mul_lt_one' ?_ (lt_of_le_of_lt (hq b hb) h2)
    exact lt_of_le_of_lt (mul_le_of_le_one_right (zero_le') hy) h2

theorem dir_element_valuation_bound (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (c : Fin 4 → F) (X : Γ)
    (hC : special_valuation_conditions S c X) (d : S.Dir) :
    S.base_valuation (lam_sq_scaled D c * (symbol_over_lam D (S.δ d) c + ratio_c0_c1_power_minus_one_half c)) < X := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hs, hX, -, -, height_zero_one_bound, -, h_exp_le_pow, hnb, -, h_and_x4_coprime, hnn, h_final_prop⟩ := hC
  have h0 := hs.ne 0
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have h_pow_le_pow_6 : (2 : F) ≠ 0 := two_ne_zero
  have h_bound_40 : (4 : F) ≠ 0 := by norm_num
  have exists_lift_with_decomposition : S.base_valuation 2 < 1 := by exact_mod_cast S.small
  have h_val_pos_5 : 0 < S.base_valuation 2 := (Valuation.pos_iff _).mpr h_pow_le_pow_6
  have h_lift_decomposition : S.base_valuation 4 = S.base_valuation 2 * S.base_valuation 2 := by rw [← map_mul]; norm_num
  have h_w_pos_3 : 0 < S.base_valuation 4 := (Valuation.pos_iff _).mpr h_bound_40
  have kronecker_lt_one : S.base_valuation 4 < 1 := by rw [h_lift_decomposition]; exact mul_lt_one' exists_lift_with_decomposition exists_lift_with_decomposition
  have h_pow_bound_7 : 0 < X := zero_lt_iff.mpr hX
  have h_ap_nonneg : approximation_sequence 2 S.base_valuation S.δ0 := S.alpha_idempotent_on_projection
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.base_valuation (S.δ d g - S.δ0 g - φ * D g) ≤ S.base_valuation 2 * S.base_valuation g := fun g => by
    have h := hφ g
    simp only [Nat.cast_ofNat] at h
    exact h
  have hnA : norm_sup S.base_valuation c = S.base_valuation (c 3) := h_exp_le_pow.symm
  have h_c1_ge_one : 0 < S.base_valuation (c 1) := (Valuation.pos_iff _).mpr h1
  have w_delta_pos : 0 < S.base_valuation (c 3) := (Valuation.pos_iff _).mpr h3
  have h_cost_pow_le : S.base_valuation (c 1) ≤ S.base_valuation (c 3) := by
    rw [← hnA]
    exact Finset.le_sup (f := fun i => S.base_valuation (c i)) (Finset.mem_univ 1)
  set A := c 0 / c 1 with ha_def_2
  set b := c 1 / c 3 with b_def_3
  have h_poly_coeff_nonneg : A ≠ 0 := div_ne_zero h0 h1
  have corollary_Q : b ≠ 0 := div_ne_zero h1 h3
  have h_w_ne_zero : S.base_valuation A = 1 := by rw [ha_def_2, map_div₀, height_zero_one_bound, div_self (ne_of_gt h_c1_ge_one)]
  have hwb : S.base_valuation b ≤ 1 := by
    rw [b_def_3, map_div₀]
    exact (div_le_one₀ w_delta_pos).mpr h_cost_pow_le
  have h_c0_ne_zero : c 0 = A * c 1 := by rw [ha_def_2]; field_simp
  have h_geom_decay_ne_zero : c 1 = b * c 3 := by rw [b_def_3]; field_simp
  have h_analytic_on_ball : lam_sq_scaled D c = 2 * b ^ 4 * lam D c ^ 2 := rfl
  have hat : ∀ δ, symbol_over_lam D δ c = 2 * symbol D δ A b / lam D c := fun δ => rfl
  have imaginary_part_inequality : ratio_c0_c1_power_minus_one_half c = (A ^ 4 - 1) / 2 := rfl
  have hbe : diff_eighth_powers c / c 3 ^ 8 = b ^ 8 * (A ^ 8 - 1) := by
    unfold diff_eighth_powers
    rw [ha_def_2, b_def_3]
    field_simp
  have h_weight_bound_6 : def_valuation_family_main_theorem_3 D S.δ0 c =
      diff_eighth_powers c * lam D c * symbol D S.δ0 (b ^ 8 * (A ^ 8 - 1)) b / (2 * c 1 ^ 4 * c 3 ^ 4) := by
    unfold def_valuation_family_main_theorem_3
    rw [hbe]
  clear_value A b
  have h_instance_2 : pairwise_wronskian D c 3 1 = c 3 ^ 2 * D b := by
    unfold pairwise_wronskian
    rw [h_geom_decay_ne_zero, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  have h_eval_ne_zero_4 : pairwise_wronskian D c 1 0 = c 1 ^ 2 * D A := by
    unfold pairwise_wronskian
    rw [h_c0_ne_zero, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  have quotient_map_ne_bot : D b ≠ 0 := by
    intro h
    apply hs.coprime_quadruple_derivative_nonzero 3 1 (by decide)
    rw [h_instance_2, h, mul_zero]
  have h_witness_18 : D A ≠ 0 := by
    intro h
    apply hs.coprime_quadruple_derivative_nonzero 1 0 (by decide)
    rw [h_eval_ne_zero_4, h, mul_zero]
  have is_homogeneous : lam D c = D b / b := by
    unfold lam
    rw [h_instance_2, h_geom_decay_ne_zero]
    field_simp
  rw [is_homogeneous] at h_analytic_on_ball hat h_weight_bound_6
  have hE : S.base_valuation (A ^ 8 - 1) = S.base_valuation 4 := by
    have h := hnb
    unfold term_ajacic term_qmmesj at h
    rw [height_zero_one_bound, max_self, hnA] at h
    have h' : S.base_valuation (b ^ 8 * (A ^ 8 - 1)) = S.base_valuation 4 * S.base_valuation (b ^ 8) := by
      rw [← hbe, map_div₀, map_pow, h, b_def_3, map_pow, map_div₀]
    rw [map_mul, mul_comm (S.base_valuation 4)] at h'
    exact mul_left_cancel₀ ((Valuation.ne_zero_iff _).mpr (pow_ne_zero 8 corollary_Q)) h'
  have h_bound_33 : ∀ x : F, S.base_valuation x ≤ 1 → S.base_valuation (x - 1) ≤ 1 := fun x hx =>
    le_trans (Valuation.map_sub _ _ _) (max_le hx (le_of_eq (map_one _)))
  have det_function_exists : ∀ x : F, S.base_valuation 2 < S.base_valuation x → S.base_valuation (x + 2) = S.base_valuation x := fun x hx =>
    Valuation.map_add_eq_of_lt_left _ hx
  have hA1 : S.base_valuation (A - 1) < 1 := by
    by_contra kernel_nonzero_3
    have e1 : S.base_valuation (A - 1) = 1 := le_antisymm (h_bound_33 A (le_of_eq h_w_ne_zero)) (not_lt.mp kernel_nonzero_3)
    have g : ∀ y : F, S.base_valuation y = 1 → S.base_valuation (y + 2) = 1 := fun y hy => by
      rw [det_function_exists y (by rw [hy]; exact exists_lift_with_decomposition), hy]
    have e2 : S.base_valuation (A ^ 2 - 1) = 1 := by
      rw [show A ^ 2 - 1 = (A - 1) * ((A - 1) + 2) by ring, map_mul, e1, g _ e1, one_mul]
    have bounded_rational_projection_from_linear_map : S.base_valuation (A ^ 4 - 1) = 1 := by
      rw [show A ^ 4 - 1 = (A ^ 2 - 1) * ((A ^ 2 - 1) + 2) by ring, map_mul, e2, g _ e2, one_mul]
    have opaque_ten_hypothesis_implication_chain : S.base_valuation (A ^ 8 - 1) = 1 := by
      rw [show A ^ 8 - 1 = (A ^ 4 - 1) * ((A ^ 4 - 1) + 2) by ring, map_mul, bounded_rational_projection_from_linear_map, g _ bounded_rational_projection_from_linear_map, one_mul]
    rw [hE] at opaque_ten_hypothesis_implication_chain
    exact absurd opaque_ten_hypothesis_implication_chain (ne_of_lt kronecker_lt_one)
  have hA2 : S.base_valuation (A ^ 2 - 1) < 1 := by
    rw [show A ^ 2 - 1 = (A - 1) * ((A - 1) + 2) by ring, map_mul]
    exact mul_lt_one' hA1 (Valuation.map_add_lt _ hA1 exists_lift_with_decomposition)
  have homogeneous_ideal_mem : S.base_valuation (A ^ 4 - 1) ≤ S.base_valuation 2 := by
    by_contra kernel_nonzero_3
    have hgt := not_le.mp kernel_nonzero_3
    have e : S.base_valuation (A ^ 8 - 1) = S.base_valuation (A ^ 4 - 1) * S.base_valuation (A ^ 4 - 1) := by
      rw [show A ^ 8 - 1 = (A ^ 4 - 1) * ((A ^ 4 - 1) + 2) by ring, map_mul, det_function_exists _ hgt]
    rw [hE, h_lift_decomposition] at e
    have hlt : S.base_valuation 2 * S.base_valuation 2 < S.base_valuation (A ^ 4 - 1) * S.base_valuation (A ^ 4 - 1) :=
      mul_lt_mul'' hgt hgt zero_le' zero_le'
    exact absurd e (ne_of_lt hlt)
  have h_delta_index_le : S.base_valuation (ratio_c0_c1_power_minus_one_half c) ≤ 1 := by
    rw [imaginary_part_inequality, map_div₀]
    exact (div_le_one₀ h_val_pos_5).mpr homogeneous_ideal_mem
  have hμ : S.base_valuation (D A / A) ≤ S.base_valuation 4 * S.base_valuation (D b / b) := by
    have hn1 : S.base_valuation (pairwise_wronskian D c 0 1) / norm_sup S.base_valuation c ^ 2 ≤ cross_pair_norm D S.base_valuation c := by
      unfold cross_pair_norm
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul' (le_max_left _ _) le_rfl
    have he1 : S.base_valuation (pairwise_wronskian D c 3 1) / norm_sup S.base_valuation c ^ 2 ≤ pair_sup D S.base_valuation c := by
      unfold pair_sup
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.base_valuation (pairwise_wronskian D c q.1 q.2))
        (Finset.mem_univ ((3 : Fin 4), (1 : Fin 4)))) le_rfl
    have H_product_rule := le_trans (mul_le_mul' hn1 he1) hnn
    rw [hnA, ← h_and_x4_coprime] at H_product_rule
    have hP : S.base_valuation (pairwise_wronskian D c 0 1 / c 3 ^ 2 * (pairwise_wronskian D c 3 1 / c 3 ^ 2)) ≤ S.base_valuation (2 * def_valuation_family_main_theorem_2 D c) := by
      rw [map_mul, map_mul, map_div₀, map_div₀, map_pow]
      exact H_product_rule
    have perm_valuation_pair : pairwise_wronskian D c 0 1 = - (c 1 ^ 2 * D A) := by
      rw [← h_eval_ne_zero_4]
      unfold pairwise_wronskian
      ring
    have fiber_product_construction : 2 * def_valuation_family_main_theorem_2 D c = -(pairwise_wronskian D c 0 1 / c 3 ^ 2 * (pairwise_wronskian D c 3 1 / c 3 ^ 2)) *
        (D b / b * (A ^ 8 - 1) * b / (A * (D A / A))) := by
      rw [perm_valuation_pair, h_instance_2]
      unfold def_valuation_family_main_theorem_2 diff_eighth_powers
      rw [is_homogeneous, h_c0_ne_zero, h_geom_decay_ne_zero]
      field_simp
    have hP0 : 0 < S.base_valuation (pairwise_wronskian D c 0 1 / c 3 ^ 2 * (pairwise_wronskian D c 3 1 / c 3 ^ 2)) := by
      rw [Valuation.pos_iff, perm_valuation_pair, h_instance_2]
      have n1 : c 1 ^ 2 * D A ≠ 0 := mul_ne_zero (pow_ne_zero _ h1) h_witness_18
      have norm_of_two_eq_half : c 3 ^ 2 * D b ≠ 0 := mul_ne_zero (pow_ne_zero _ h3) quotient_map_ne_bot
      exact mul_ne_zero (div_ne_zero (neg_ne_zero.mpr n1) (pow_ne_zero _ h3))
        (div_ne_zero norm_of_two_eq_half (pow_ne_zero _ h3))
    generalize hQ : pairwise_wronskian D c 0 1 / c 3 ^ 2 * (pairwise_wronskian D c 3 1 / c 3 ^ 2) = Q at hP fiber_product_construction hP0
    generalize morphism_evaluation_at_points : D b / b * (A ^ 8 - 1) * b / (A * (D A / A)) = Z at fiber_product_construction
    rw [fiber_product_construction, map_mul, Valuation.map_neg] at hP
    have kronecker_delta_ge_one : 1 ≤ S.base_valuation Z := by
      rw [← mul_le_mul_iff_right₀ hP0, mul_one]
      exact hP
    rw [← morphism_evaluation_at_points, map_div₀, map_mul, map_mul, map_mul, h_w_ne_zero, one_mul, hE] at kronecker_delta_ge_one
    have hμp : 0 < S.base_valuation (D A / A) := (Valuation.pos_iff _).mpr (div_ne_zero h_witness_18 h_poly_coeff_nonneg)
    rw [le_div_iff₀ hμp, one_mul] at kronecker_delta_ge_one
    calc S.base_valuation (D A / A) ≤ S.base_valuation (D b / b) * S.base_valuation 4 * S.base_valuation b := kronecker_delta_ge_one
      _ ≤ S.base_valuation (D b / b) * S.base_valuation 4 := mul_le_of_le_one_right zero_le' hwb
      _ = S.base_valuation 4 * S.base_valuation (D b / b) := mul_comm _ _
  have kronecker_delta_eq_3 : S.base_valuation (lam_sq_scaled D c) = X := by
    have e : lam_sq_scaled D c * (A ^ 8 - 1) = 4 * def_valuation_family_main_theorem_2 D c := by
      rw [h_analytic_on_ball]
      unfold def_valuation_family_main_theorem_2 diff_eighth_powers
      rw [is_homogeneous, h_c0_ne_zero, h_geom_decay_ne_zero]
      field_simp
      ring
    have e' := congrArg S.base_valuation e
    rw [map_mul, map_mul, hE, h_and_x4_coprime, mul_comm] at e'
    exact mul_left_cancel₀ (ne_of_gt h_w_pos_3) e'
  have hm := eighth_power_symbol_valuation_bound polynomial_evaluation_main_result D S.base_valuation S.δ0 exists_lift_with_decomposition h_ap_nonneg A b h_poly_coeff_nonneg corollary_Q quotient_map_ne_bot hA1 hA2 hE
  have hY : S.base_valuation ((A ^ 8 - 1) * symbol D S.δ0 (b ^ 8 * (A ^ 8 - 1)) b / (4 * (D b / b))) < 1 := by
    have e : def_valuation_family_main_theorem_3 D S.δ0 c = lam_sq_scaled D c *
        ((A ^ 8 - 1) * symbol D S.δ0 (b ^ 8 * (A ^ 8 - 1)) b / (4 * (D b / b))) := by
      rw [h_weight_bound_6, h_analytic_on_ball]
      generalize symbol D S.δ0 (b ^ 8 * (A ^ 8 - 1)) b = s
      unfold diff_eighth_powers
      rw [h_c0_ne_zero, h_geom_decay_ne_zero]
      field_simp
      ring
    have h := h_final_prop
    rw [e, map_mul, kronecker_delta_eq_3] at h
    exact (mul_lt_mul_iff_right₀ h_pow_bound_7).mp (by rw [mul_one]; exact h)
  rw [← hat S.δ0] at hm
  rw [← imaginary_part_inequality] at hm
  have h_z_nonneg : S.base_valuation (A ^ 8 * symbol_over_lam D S.δ0 c + ratio_c0_c1_power_minus_one_half c) < 1 := by
    have e : A ^ 8 * symbol_over_lam D S.δ0 c + ratio_c0_c1_power_minus_one_half c =
        (A ^ 8 - 1) * symbol D S.δ0 (b ^ 8 * (A ^ 8 - 1)) b / (4 * (D b / b)) -
          ((A ^ 8 - 1) * symbol D S.δ0 (b ^ 8 * (A ^ 8 - 1)) b / (4 * (D b / b)) -
            (A ^ 8 * symbol_over_lam D S.δ0 c + ratio_c0_c1_power_minus_one_half c)) := by ring
    rw [e]
    exact Valuation.map_sub_lt _ hY hm
  have h_at_ne_zero : S.base_valuation (symbol_over_lam D S.δ0 c) ≤ 1 := by
    have e : A ^ 8 * symbol_over_lam D S.δ0 c =
        (A ^ 8 * symbol_over_lam D S.δ0 c + ratio_c0_c1_power_minus_one_half c) - ratio_c0_c1_power_minus_one_half c := by ring
    have h := le_trans (Valuation.map_sub _ _ _) (max_le (le_of_lt h_z_nonneg) h_delta_index_le)
    rw [← e, map_mul, map_pow, h_w_ne_zero, one_pow, one_mul] at h
    exact h
  have hs0 : S.base_valuation (symbol_over_lam D S.δ0 c + ratio_c0_c1_power_minus_one_half c) < 1 := by
    have e : symbol_over_lam D S.δ0 c + ratio_c0_c1_power_minus_one_half c =
        (A ^ 8 * symbol_over_lam D S.δ0 c + ratio_c0_c1_power_minus_one_half c) -
          (A ^ 8 - 1) * symbol_over_lam D S.δ0 c := by ring
    rw [e]
    refine Valuation.map_sub_lt _ h_z_nonneg ?_
    rw [map_mul, hE]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le' h_at_ne_zero) kronecker_lt_one
  have hdir := delta_approximation_difference_bound D S.base_valuation S.δ0 (S.δ d) φ exists_lift_with_decomposition hc A b h_poly_coeff_nonneg corollary_Q quotient_map_ne_bot hμ
  rw [← hat S.δ0, ← hat (S.δ d)] at hdir
  have theorem_aux : S.base_valuation (symbol_over_lam D (S.δ d) c + ratio_c0_c1_power_minus_one_half c) < 1 := by
    have e : symbol_over_lam D (S.δ d) c + ratio_c0_c1_power_minus_one_half c =
        (symbol_over_lam D S.δ0 c + ratio_c0_c1_power_minus_one_half c) +
          (symbol_over_lam D (S.δ d) c - symbol_over_lam D S.δ0 c) := by ring
    rw [e]
    exact Valuation.map_add_lt _ hs0 hdir
  rw [map_mul, kronecker_delta_eq_3]
  exact mul_lt_of_lt_one_right h_pow_bound_7 theorem_aux

theorem square_near_one_implies_near_one {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {x : F}
    (hx : w x ≤ 1) (h : w (x ^ 2 - 1) < 1) : w (x - 1) < 1 := by
  have h1 : w (x - 1) ≤ 1 := Valuation.map_sub_le w hx (by rw [Valuation.map_one])
  have e : (x - 1) ^ 2 = (x ^ 2 - 1) - 2 * (x - 1) := by ring
  have hs : w ((x - 1) ^ 2) < 1 := by
    rw [e]
    refine Valuation.map_sub_lt w h ?_
    rw [Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' h1) h2
  by_contra hc
  push_neg at hc
  rw [Valuation.map_pow, sq] at hs
  exact absurd hs (not_lt.mpr (one_le_mul hc hc))

theorem eighth_power_near_one_implies_near_one {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {x : F}
    (hx : w x ≤ 1) (h : w (x ^ 8 - 1) < 1) : w (x - 1) < 1 := by
  have hp : ∀ n : ℕ, w (x ^ n) ≤ 1 := fun n => by
    rw [Valuation.map_pow]; exact pow_le_one' hx n
  have h4 : w (x ^ 4 - 1) < 1 :=
    square_near_one_implies_near_one w h2 (hp 4) (by rw [← pow_mul]; exact h)
  have h2' : w (x ^ 2 - 1) < 1 :=
    square_near_one_implies_near_one w h2 (hp 2) (by rw [← pow_mul]; exact h4)
  exact square_near_one_implies_near_one w h2 hx h2'

theorem near_one_implies_valuation_eq_one {F : Type} [Field F] (w : Valuation F Γ) {x : F}
    (h : w (x - 1) < 1) : w x = 1 := by
  have e : x = 1 - (1 - x) := by ring
  have h' : w (1 - x) < w 1 := by rw [Valuation.map_sub_swap, Valuation.map_one]; exact h
  rw [e, Valuation.map_sub_eq_of_lt_left w h', Valuation.map_one]

theorem valuation_mul_close_to_one_shift_invariance_valuation_bounds {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (hx : w (x - 1) < 1) (hy : w (y - 1) < 1) : w (x * y - 1) < 1 := by
  have e : x * y - 1 = x * (y - 1) + (x - 1) := by ring
  rw [e]
  refine Valuation.map_add_lt w ?_ hx
  rw [Valuation.map_mul, near_one_implies_valuation_eq_one w hx, one_mul]
  exact hy

theorem valuation_inv_close_to_one {F : Type} [Field F] (w : Valuation F Γ) {x : F}
    (hx : w (x - 1) < 1) : w (x⁻¹ - 1) < 1 := by
  have h1 := near_one_implies_valuation_eq_one w hx
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, Valuation.map_zero] at h1
    exact zero_ne_one h1
  have e : x⁻¹ - 1 = -(x - 1) * x⁻¹ := by field_simp; ring
  rw [e, Valuation.map_mul, Valuation.map_neg, Valuation.map_inv, h1, inv_one, mul_one]
  exact hx

theorem valuation_pow_close_to_one {F : Type} [Field F] (w : Valuation F Γ) {x : F}
    (hx : w (x - 1) < 1) (n : ℕ) : w (x ^ n - 1) < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    exact valuation_mul_close_to_one_shift_invariance_valuation_bounds w ih hx

theorem valuation_order_mul_lt {X y z : Γ} (hX : X ≠ 0) (hz : z ≤ X * y) (hy : y < 1) : z < X :=
  lt_of_le_of_lt hz (mul_lt_of_lt_one_right (zero_lt_iff.mpr hX) hy)

theorem derivation_valuation_bound_shift_invariance_valuation_bounds_2 (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (c : Fin 4 → F) (X : Γ)
    (hC : special_valuation_conditions S c X) (d : S.Dir) :
    S.base_valuation (composite_expression D (S.δ d) c) < X := by
  have hH := dir_element_valuation_bound polynomial_evaluation_main_result D S c X hC d
  have hCF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hs, hX, -, -, height_zero_one_bound, h_pow_pos_3, h_exp_le_pow, hnb, hXe, h_and_x4_coprime, hnn, -⟩ := hC
  have hap : approximation_sequence 2 S.base_valuation (S.δ d) := valuation_of_delta_d S d
  have hE := symbol_expression_valuation_bound D S.base_valuation (S.δ d) c hap (hs.ne 0) (hs.ne 1) (hs.ne 3)
  have ht : S.base_valuation 2 < 1 := by exact_mod_cast S.small
  have h0 := hs.ne 0
  have h1 := hs.ne 1
  have h2 := hs.ne 2
  have h3 := hs.ne 3
  have h_instance_2 : pairwise_wronskian D c 3 1 ≠ 0 := hs.coprime_quadruple_derivative_nonzero 3 1 (by decide)
  have hl : lam D c ≠ 0 := div_ne_zero h_instance_2 (mul_ne_zero h1 h3)
  have key : composite_expression D (S.δ d) c =
      lam_sq_scaled D c * symbol_over_lam D (S.δ d) c ^ 2 *
          ((c 0 / c 1) ^ 2 * ((c 2 / c 3)⁻¹) ^ 6 - 1) +
        8 * (three_by_three_determinant_minor D c (S.δ d ∘ c) 2 +
          c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) ^ 2 / c 2 ^ 6 -
        4 * (three_by_three_determinant_minor D c (S.δ d ∘ c) 2 +
          c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) *
          (2 * c 0 * pairwise_wronskian D c 3 1 * symbol_over_lam D (S.δ d) c) / c 2 ^ 6 -
        definition_value_group_decomposition_and_root_selection_2 D c / 2 * (2 + (((c 0 / c 1)⁻¹) ^ 6 * ((c 2 / c 3)⁻¹) ^ 6 - 1)) := by
    have hm : scaled_cross_difference D (S.δ d) (swap_last_two c) 0 = 4 * three_by_three_determinant_minor D c (S.δ d ∘ c) 2 := by
      unfold scaled_cross_difference
      rw [shifted_at_zero_equals_original_at_two]
    have iterate_bound_2 : pairwise_wronskian D (swap_last_two c) 1 3 = pairwise_wronskian D c 3 1 := rfl
    have h_power_ineq : pairwise_wronskian D (swap_last_two c) 2 3 = pairwise_wronskian D c 0 1 := rfl
    have h_recurrence_step : pairwise_wronskian D c 1 0 = - pairwise_wronskian D c 0 1 := by unfold pairwise_wronskian; ring
    have a0 : swap_last_two c 0 = c 2 := rfl
    have a1 : swap_last_two c 1 = c 3 := rfl
    have a2 : swap_last_two c 2 = c 0 := rfl
    unfold composite_expression def_valuation_family_main_theorem_4
    rw [hm, iterate_bound_2, h_power_ineq, a0, a1, a2]
    simp only [lam_sq_scaled, symbol_over_lam, definition_value_group_decomposition_and_root_selection_2, lam, h_recurrence_step]
    generalize three_by_three_determinant_minor D c (S.δ d ∘ c) 2 = extended_model
    generalize symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3) = cross_term_matrix
    generalize pairwise_wronskian D c 0 1 = Q
    generalize pairwise_wronskian D c 3 1 = P at h_instance_2 ⊢
    field_simp
    ring
  have valuation_bound_submodule_2 : norm_sup S.base_valuation c ≠ 0 := by rw [← h_exp_le_pow]; exact (Valuation.ne_zero_iff _).mpr h3
  have hN : 0 < norm_sup S.base_valuation c := zero_lt_iff.mpr valuation_bound_submodule_2
  have ha0 : S.base_valuation (c 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr h1
  have hem : term_qmmesj S.base_valuation c * norm_sup S.base_valuation c = S.base_valuation (c 1) := by
    unfold term_qmmesj
    rw [height_zero_one_bound, max_self, div_mul_cancel₀ _ valuation_bound_submodule_2]
  have hep : ∀ i j, S.base_valuation (pairwise_wronskian D c i j) ≤ pair_sup D S.base_valuation c * norm_sup S.base_valuation c ^ 2 := by
    intro i j
    unfold pair_sup
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 valuation_bound_submodule_2)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.base_valuation (pairwise_wronskian D c q.1 q.2))
      (Finset.mem_univ (i, j))
  have hnn' : S.base_valuation (pairwise_wronskian D c 1 0) ≤ cross_pair_norm D S.base_valuation c * norm_sup S.base_valuation c ^ 2 := by
    have h_recurrence_step : pairwise_wronskian D c 1 0 = - pairwise_wronskian D c 0 1 := by unfold pairwise_wronskian; ring
    rw [h_recurrence_step, Valuation.map_neg]
    unfold cross_pair_norm
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 valuation_bound_submodule_2)]
    exact le_max_left _ _
  have h4 : S.base_valuation 4 = S.base_valuation 2 ^ 2 := by
    rw [show (4 : F) = 2 ^ 2 by norm_num, Valuation.map_pow]
  have z_sub_x_ne_zero : S.base_valuation 8 = S.base_valuation 2 ^ 3 := by
    rw [show (8 : F) = 2 ^ 3 by norm_num, Valuation.map_pow]
  have numeric_ineq : S.base_valuation 4 < 1 := by
    rw [h4, sq]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ht.le) ht
  have h_kronecker_delta_ne_zero : S.base_valuation 4 ≠ 0 := (Valuation.ne_zero_iff _).mpr (by norm_num)
  have hbe : S.base_valuation (diff_eighth_powers c) = S.base_valuation 4 * S.base_valuation (c 1) ^ 8 := by
    have h := hnb
    unfold term_ajacic at h
    rw [div_eq_iff (pow_ne_zero 8 valuation_bound_submodule_2)] at h
    rw [h, ← hem, mul_pow, mul_assoc]
  have h_dist_bound_3 : S.base_valuation (c 1) ≤ norm_sup S.base_valuation c :=
    Finset.le_sup (f := fun i => S.base_valuation (c i)) (Finset.mem_univ 1)
  have he1 : term_qmmesj S.base_valuation c ≤ 1 := by
    unfold term_qmmesj
    rw [height_zero_one_bound, max_self, div_le_one₀ hN]
    exact h_dist_bound_3
  have hp0 : pair_sup D S.base_valuation c ≠ 0 := by
    intro h
    apply hX
    rw [hXe, h]
    simp
  have nonneg_admissible : cross_pair_norm D S.base_valuation c ≤ term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c := by
    have h := mul_le_mul' hnn (le_refl (pair_sup D S.base_valuation c)⁻¹)
    rw [mul_inv_cancel_right₀ hp0, hXe] at h
    refine le_trans h ?_
    have e : S.base_valuation 2 * (S.base_valuation 2 * (term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c) ^ 2) * (pair_sup D S.base_valuation c)⁻¹ =
        (S.base_valuation 2 * S.base_valuation 2 * term_qmmesj S.base_valuation c) * (term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c) *
          (pair_sup D S.base_valuation c * (pair_sup D S.base_valuation c)⁻¹) := by
      rw [sq]; ac_rfl
    rw [e, mul_inv_cancel₀ hp0, mul_one]
    exact mul_le_of_le_one_left' (mul_le_one' (mul_le_one' ht.le ht.le) he1)
  have h_ess_finite_type_2 : def_valuation_family_main_theorem_2 D c = lam_sq_scaled D c *
      (ratio_c0_c1_power_minus_one_half c ^ 2 + ratio_c0_c1_power_minus_one_half c) := by
    unfold def_valuation_family_main_theorem_2 lam_sq_scaled ratio_c0_c1_power_minus_one_half diff_eighth_powers
    field_simp
    ring
  have haI : ratio_c0_c1_power_minus_one_half c ^ 2 + ratio_c0_c1_power_minus_one_half c = diff_eighth_powers c / (4 * c 1 ^ 8) := by
    unfold ratio_c0_c1_power_minus_one_half diff_eighth_powers
    field_simp
    ring
  have imaginary_part_inequality : S.base_valuation (ratio_c0_c1_power_minus_one_half c ^ 2 + ratio_c0_c1_power_minus_one_half c) = 1 := by
    rw [haI, Valuation.map_div, Valuation.map_mul, Valuation.map_pow, hbe]
    exact div_self (mul_ne_zero h_kronecker_delta_ne_zero (pow_ne_zero 8 ha0))
  have h_analytic_on_ball : S.base_valuation (lam_sq_scaled D c) = X := by
    rw [← h_and_x4_coprime, h_ess_finite_type_2, Valuation.map_mul, imaginary_part_inequality, mul_one]
  have h_kronecker_bound_6 : S.base_valuation (ratio_c0_c1_power_minus_one_half c) ≤ 1 := by
    by_contra hc
    push_neg at hc
    have e : ratio_c0_c1_power_minus_one_half c ^ 2 + ratio_c0_c1_power_minus_one_half c =
        ratio_c0_c1_power_minus_one_half c * (ratio_c0_c1_power_minus_one_half c + 1) := by ring
    have bound_add_diophantine_approximation_bounds_7 : S.base_valuation (ratio_c0_c1_power_minus_one_half c + 1) = S.base_valuation (ratio_c0_c1_power_minus_one_half c) :=
      Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_one]; exact hc)
    rw [e, Valuation.map_mul, bound_add_diophantine_approximation_bounds_7] at imaginary_part_inequality
    exact absurd imaginary_part_inequality (ne_of_gt (lt_of_lt_of_le hc (le_mul_of_one_le_right' hc.le)))
  have hat_eval_formula : S.base_valuation (symbol_over_lam D (S.δ d) c + ratio_c0_c1_power_minus_one_half c) < 1 := by
    rw [Valuation.map_mul, h_analytic_on_ball] at hH
    by_contra hc
    push_neg at hc
    exact absurd hH (not_lt.mpr (le_mul_of_one_le_right' hc))
  have hat : S.base_valuation (symbol_over_lam D (S.δ d) c) ≤ 1 := by
    have e : symbol_over_lam D (S.δ d) c =
        (symbol_over_lam D (S.δ d) c + ratio_c0_c1_power_minus_one_half c) - ratio_c0_c1_power_minus_one_half c := by ring
    rw [e]
    exact Valuation.map_sub_le _ hat_eval_formula.le h_kronecker_bound_6
  have hAv : S.base_valuation (c 0 / c 1) = 1 := by rw [Valuation.map_div, height_zero_one_bound, div_self ha0]
  have h_chart_smooth_injective : S.base_valuation ((c 0 / c 1) ^ 8 - 1) < 1 := by
    have e : (c 0 / c 1) ^ 8 - 1 = diff_eighth_powers c / c 1 ^ 8 := by unfold diff_eighth_powers; field_simp
    rw [e, Valuation.map_div, Valuation.map_pow, hbe, mul_div_assoc,
      div_self (pow_ne_zero 8 ha0), mul_one]
    exact numeric_ineq
  have hA : S.base_valuation (c 0 / c 1 - 1) < 1 := eighth_power_near_one_implies_near_one S.base_valuation ht hAv.le h_chart_smooth_injective
  have h_special_eigvec : S.base_valuation (c 2 / c 3) = 1 := by
    rw [Valuation.map_div, h_pow_pos_3, h_exp_le_pow, div_self valuation_bound_submodule_2]
  have h_valuation_lift : S.base_valuation ((c 2 / c 3) ^ 8 - 1) < 1 := by
    have e : (c 2 / c 3) ^ 8 - 1 = diff_eighth_powers c / c 3 ^ 8 := by
      unfold diff_eighth_powers
      field_simp
      linear_combination -hs.eq
    rw [e, Valuation.map_div, Valuation.map_pow, hbe, h_exp_le_pow, div_lt_one₀ (pow_pos hN 8)]
    calc S.base_valuation 4 * S.base_valuation (c 1) ^ 8 ≤ S.base_valuation 4 * norm_sup S.base_valuation c ^ 8 := by gcongr
      _ < norm_sup S.base_valuation c ^ 8 := mul_lt_of_lt_one_left (pow_pos hN 8) numeric_ineq
  have hB : S.base_valuation (c 2 / c 3 - 1) < 1 := eighth_power_near_one_implies_near_one S.base_valuation ht h_special_eigvec.le h_valuation_lift
  have hR : S.base_valuation ((c 0 / c 1) ^ 2 * ((c 2 / c 3)⁻¹) ^ 6 - 1) < 1 :=
    valuation_mul_close_to_one_shift_invariance_valuation_bounds S.base_valuation (valuation_pow_close_to_one S.base_valuation hA 2)
      (valuation_pow_close_to_one S.base_valuation (valuation_inv_close_to_one S.base_valuation hB) 6)
  have hQ : S.base_valuation (2 + (((c 0 / c 1)⁻¹) ^ 6 * ((c 2 / c 3)⁻¹) ^ 6 - 1)) < 1 :=
    Valuation.map_add_lt _ ht (valuation_mul_close_to_one_shift_invariance_valuation_bounds S.base_valuation
      (valuation_pow_close_to_one S.base_valuation (valuation_inv_close_to_one S.base_valuation hA) 6)
      (valuation_pow_close_to_one S.base_valuation (valuation_inv_close_to_one S.base_valuation hB) 6))
  have htp : ∀ n : ℕ, S.base_valuation 2 ^ (n + 1) < 1 := fun n => by
    rw [pow_succ]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (pow_le_one' ht.le n)) ht
  have h_t_pos : 0 < S.base_valuation 2 := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr two_ne_zero)
  have hK : S.base_valuation 2 * (term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c * norm_sup S.base_valuation c ^ 3) ^ 2 = X * norm_sup S.base_valuation c ^ 6 := by
    rw [hXe]
    simp only [mul_pow, pow_succ, pow_zero, one_mul]
    ac_rfl
  have h_sum_elim_comp : S.base_valuation (three_by_three_determinant_minor D c (S.δ d ∘ c) 2 +
      c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) ≤
      S.base_valuation 2 * (term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c * norm_sup S.base_valuation c ^ 3) := by
    refine le_trans hE (mul_le_mul' le_rfl (max_le ?_ ?_))
    · rw [height_zero_one_bound]
      calc S.base_valuation (c 1) * S.base_valuation (pairwise_wronskian D c 3 1) ≤ S.base_valuation (c 1) * (pair_sup D S.base_valuation c * norm_sup S.base_valuation c ^ 2) := by
            gcongr
            exact hep 3 1
        _ = term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c * norm_sup S.base_valuation c ^ 3 := by
            rw [← hem]
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
    · rw [h_exp_le_pow]
      calc norm_sup S.base_valuation c * S.base_valuation (pairwise_wronskian D c 1 0) ≤ norm_sup S.base_valuation c * (cross_pair_norm D S.base_valuation c * norm_sup S.base_valuation c ^ 2) := by
            gcongr
        _ ≤ norm_sup S.base_valuation c * (term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c * norm_sup S.base_valuation c ^ 2) := by gcongr
        _ = term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c * norm_sup S.base_valuation c ^ 3 := by
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
  have select_local_pick_structure : S.base_valuation (2 * c 0 * pairwise_wronskian D c 3 1 * symbol_over_lam D (S.δ d) c) ≤
      S.base_valuation 2 * (term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c * norm_sup S.base_valuation c ^ 3) := by
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, height_zero_one_bound]
    calc S.base_valuation 2 * S.base_valuation (c 1) * S.base_valuation (pairwise_wronskian D c 3 1) * S.base_valuation (symbol_over_lam D (S.δ d) c) ≤
          S.base_valuation 2 * S.base_valuation (c 1) * (pair_sup D S.base_valuation c * norm_sup S.base_valuation c ^ 2) * 1 := by
          gcongr
          exact hep 3 1
      _ = S.base_valuation 2 * (term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c * norm_sup S.base_valuation c ^ 3) := by
          rw [← hem]
          simp only [pow_succ, pow_zero, one_mul, mul_one]
          ac_rfl
  have analytic_approx : S.base_valuation (lam_sq_scaled D c * symbol_over_lam D (S.δ d) c ^ 2 *
      ((c 0 / c 1) ^ 2 * ((c 2 / c 3)⁻¹) ^ 6 - 1)) < X := by
    refine valuation_order_mul_lt hX ?_ hR
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, h_analytic_on_ball]
    calc X * S.base_valuation (symbol_over_lam D (S.δ d) c) ^ 2 *
          S.base_valuation ((c 0 / c 1) ^ 2 * ((c 2 / c 3)⁻¹) ^ 6 - 1) ≤
          X * 1 * S.base_valuation ((c 0 / c 1) ^ 2 * ((c 2 / c 3)⁻¹) ^ 6 - 1) := by
          gcongr
          exact pow_le_one' hat 2
      _ = X * S.base_valuation ((c 0 / c 1) ^ 2 * ((c 2 / c 3)⁻¹) ^ 6 - 1) := by rw [mul_one]
  have iterated_tower_bounds_2 : S.base_valuation (8 * (three_by_three_determinant_minor D c (S.δ d ∘ c) 2 +
      c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) ^ 2 / c 2 ^ 6) < X := by
    rw [Valuation.map_div, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, z_sub_x_ne_zero, h_pow_pos_3,
      div_lt_iff₀ (pow_pos hN 6)]
    refine valuation_order_mul_lt (mul_ne_zero hX (pow_ne_zero 6 valuation_bound_submodule_2)) ?_ (htp 3)
    calc S.base_valuation 2 ^ 3 * S.base_valuation (three_by_three_determinant_minor D c (S.δ d ∘ c) 2 +
          c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) ^ 2 ≤
          S.base_valuation 2 ^ 3 * (S.base_valuation 2 * (term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c * norm_sup S.base_valuation c ^ 3)) ^ 2 := by
          gcongr
      _ = S.base_valuation 2 * (term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c * norm_sup S.base_valuation c ^ 3) ^ 2 * S.base_valuation 2 ^ (3 + 1) := by
          simp only [mul_pow, pow_succ, pow_zero, one_mul]
          ac_rfl
      _ = X * norm_sup S.base_valuation c ^ 6 * S.base_valuation 2 ^ (3 + 1) := by rw [hK]
  have implies_chain_step : S.base_valuation (4 * (three_by_three_determinant_minor D c (S.δ d ∘ c) 2 +
      c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) *
      (2 * c 0 * pairwise_wronskian D c 3 1 * symbol_over_lam D (S.δ d) c) / c 2 ^ 6) < X := by
    rw [Valuation.map_div, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, h4, h_pow_pos_3,
      div_lt_iff₀ (pow_pos hN 6)]
    refine valuation_order_mul_lt (mul_ne_zero hX (pow_ne_zero 6 valuation_bound_submodule_2)) ?_ (htp 2)
    calc S.base_valuation 2 ^ 2 * S.base_valuation (three_by_three_determinant_minor D c (S.δ d ∘ c) 2 +
          c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) *
          S.base_valuation (2 * c 0 * pairwise_wronskian D c 3 1 * symbol_over_lam D (S.δ d) c) ≤
          S.base_valuation 2 ^ 2 * (S.base_valuation 2 * (term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c * norm_sup S.base_valuation c ^ 3)) *
          (S.base_valuation 2 * (term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c * norm_sup S.base_valuation c ^ 3)) := by
          gcongr
      _ = S.base_valuation 2 * (term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c * norm_sup S.base_valuation c ^ 3) ^ 2 * S.base_valuation 2 ^ (2 + 1) := by
          simp only [mul_pow, pow_succ, pow_zero, one_mul]
          ac_rfl
      _ = X * norm_sup S.base_valuation c ^ 6 * S.base_valuation 2 ^ (2 + 1) := by rw [hK]
  have cumulative_implication : S.base_valuation (definition_value_group_decomposition_and_root_selection_2 D c / 2 *
      (2 + (((c 0 / c 1)⁻¹) ^ 6 * ((c 2 / c 3)⁻¹) ^ 6 - 1))) < X := by
    refine valuation_order_mul_lt hX ?_ hQ
    rw [Valuation.map_mul]
    refine mul_le_mul' ?_ le_rfl
    have e : definition_value_group_decomposition_and_root_selection_2 D c = pairwise_wronskian D c 3 1 * pairwise_wronskian D c 1 0 * c 0 ^ 7 / (c 1 ^ 6 * c 3 ^ 5) := by
      unfold definition_value_group_decomposition_and_root_selection_2 lam
      field_simp
    rw [Valuation.map_div, div_le_iff₀ h_t_pos, e, Valuation.map_div, Valuation.map_mul,
      Valuation.map_mul, Valuation.map_pow, Valuation.map_mul, Valuation.map_pow,
      Valuation.map_pow, height_zero_one_bound, h_exp_le_pow, div_le_iff₀ (mul_pos (pow_pos (zero_lt_iff.mpr ha0) 6)
        (pow_pos hN 5))]
    calc S.base_valuation (pairwise_wronskian D c 3 1) * S.base_valuation (pairwise_wronskian D c 1 0) * S.base_valuation (c 1) ^ 7 ≤
          (pair_sup D S.base_valuation c * norm_sup S.base_valuation c ^ 2) * (cross_pair_norm D S.base_valuation c * norm_sup S.base_valuation c ^ 2) * S.base_valuation (c 1) ^ 7 := by
          gcongr
          exact hep 3 1
      _ = cross_pair_norm D S.base_valuation c * pair_sup D S.base_valuation c * S.base_valuation (c 1) * (S.base_valuation (c 1) ^ 6 * norm_sup S.base_valuation c ^ 4) := by
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
      _ ≤ S.base_valuation 2 * X * norm_sup S.base_valuation c * (S.base_valuation (c 1) ^ 6 * norm_sup S.base_valuation c ^ 4) := by gcongr
      _ = X * S.base_valuation 2 * (S.base_valuation (c 1) ^ 6 * norm_sup S.base_valuation c ^ 5) := by
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
  rw [key]
  exact Valuation.map_sub_lt _ (Valuation.map_sub_lt _ (Valuation.map_add_lt _ analytic_approx iterated_tower_bounds_2) implies_chain_step) cumulative_implication

theorem field_algebraic_identity_shift_invariance_valuation_bounds {F : Type} [Field F] [CharZero F] (w_val weight_bound s lambda_squared_times_ratio a1 tt e1 projective_three_points : F)
    (h_analytic_on_ball : lambda_squared_times_ratio ≠ 0) (hsub : w_val - weight_bound = 2 * s) (hs : s = lambda_squared_times_ratio * (a1 ^ 2 + a1))
    (he : e1 = projective_three_points / 2 - lambda_squared_times_ratio * tt ^ 2 - weight_bound / 2) :
    w_val = 2 * (projective_three_points / 2 + lambda_squared_times_ratio * a1 + 2 * a1 * (lambda_squared_times_ratio * (tt + a1)) - (lambda_squared_times_ratio * (tt + a1)) ^ 2 / lambda_squared_times_ratio - e1) := by
  have h : (lambda_squared_times_ratio * (tt + a1)) ^ 2 / lambda_squared_times_ratio = lambda_squared_times_ratio * (tt + a1) ^ 2 := by
    field_simp
  rw [h, he]
  linear_combination (norm := skip) hsub + 2 * hs
  field_simp
  ring

theorem factorization_shift_invariance_valuation_bounds {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (h1 : c 1 ≠ 0) (h3 : c 3 ≠ 0) :
    def_valuation_family_main_theorem_2 D c = lam_sq_scaled D c * (ratio_c0_c1_power_minus_one_half c ^ 2 + ratio_c0_c1_power_minus_one_half c) := by
  unfold def_valuation_family_main_theorem_2 diff_eighth_powers lam_sq_scaled ratio_c0_c1_power_minus_one_half
  field_simp
  ring

theorem quadratic_formula {F : Type} [Field F] [CharZero F] (c : Fin 4 → F)
    (h1 : c 1 ≠ 0) :
    ratio_c0_c1_power_minus_one_half c ^ 2 + ratio_c0_c1_power_minus_one_half c = diff_eighth_powers c / (4 * c 1 ^ 8) := by
  unfold ratio_c0_c1_power_minus_one_half diff_eighth_powers
  field_simp
  ring

theorem linear_formula {F : Type} [Field F] [CharZero F] (c : Fin 4 → F) :
    2 * ratio_c0_c1_power_minus_one_half c = (c 0 / c 1) ^ 4 - 1 := by
  unfold ratio_c0_c1_power_minus_one_half
  field_simp


theorem derivation_valuation_bound_shift_invariance_valuation_bounds_3 (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (c : Fin 4 → F) (X : Γ)
    (hC : special_valuation_conditions S c X)
    (d : S.Dir) (hR : def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) c)
    (morphism_evaluation_at_points : def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) c ≤ X ^ 2) (hN : conditional_bound_or_sup D (S.w d) (S.δ d) c ≤ S.base_valuation 2 * X)
    (hnd : (S.w d 2 * (term_qmmesj (S.w d) c * pair_sup D (S.w d) c) ^ 2) ^ 2 < def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) c) :
    S.w d (definition_value_group_decomposition_and_root_selection_3 D c) ≤ S.base_valuation 2 * X := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hH := dir_element_valuation_bound polynomial_evaluation_main_result D S c X hC d
  have hI := derivation_valuation_bound_shift_invariance_valuation_bounds_2 polynomial_evaluation_main_result D S c X hC d
  obtain ⟨hs, hX, specialized_chart_implication, -, height_zero_one_bound, h2n, -, hnb, -, h_and_x4_coprime, -, -⟩ := hC
  have exists_lift_with_decomposition : S.w d 2 = S.base_valuation 2 := valuation_embedding_w_of_two S d
  have h_pair_right : S.base_valuation 2 < 1 := by exact_mod_cast S.small
  have left_factor_ne_zero : S.base_valuation (2 : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have h_delta_positive : 0 < S.base_valuation (2 : F) := lt_of_le_of_ne zero_le (Ne.symm left_factor_ne_zero)
  have h_pos_x : 0 < X := lt_of_le_of_ne zero_le (Ne.symm hX)
  have hc : ∀ i, S.base_valuation (c i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).mpr (hs.ne i)
  have hnA : norm_sup S.base_valuation c ≠ 0 := by rw [← h2n]; exact hc 2
  have hmax : max (S.base_valuation (c 0)) (S.base_valuation (c 1)) = S.base_valuation (c 1) := by rw [height_zero_one_bound, max_self]
  have hbe : S.base_valuation (diff_eighth_powers c) = S.base_valuation 4 * S.base_valuation (c 1) ^ 8 := by
    have h := hnb
    unfold term_ajacic term_qmmesj at h
    rw [hmax, div_pow, mul_div_assoc', div_left_inj' (pow_ne_zero 8 hnA)] at h
    exact h
  have h_kronecker_delta_ne_zero : S.base_valuation (4 : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr (by norm_num)
  have h_analytic_on_ball : lam_sq_scaled D c ≠ 0 := by
    simp [lam_sq_scaled, lam, hs.ne, hs.coprime_quadruple_derivative_nonzero 3 1 (by decide)]
  have h_kronecker_eq_2 : S.base_valuation (lam_sq_scaled D c) = X := by
    have h := h_and_x4_coprime
    rw [factorization_shift_invariance_valuation_bounds D c (hs.ne 1) (hs.ne 3), map_mul,
      quadratic_formula c (hs.ne 1), map_div₀, map_mul, map_pow, hbe,
      div_self (mul_ne_zero h_kronecker_delta_ne_zero (pow_ne_zero 8 (hc 1))), mul_one] at h
    exact h
  have fiber_product_construction := field_algebraic_identity_shift_invariance_valuation_bounds (definition_value_group_decomposition_and_root_selection_3 D c) (definition_value_group_decomposition_and_root_selection_2 D c) (def_valuation_family_main_theorem_2 D c) (lam_sq_scaled D c)
    (ratio_c0_c1_power_minus_one_half c) (symbol_over_lam D (S.δ d) c) (composite_expression D (S.δ d) c)
    (c 2 * def_valuation_family_main_theorem_4 D (S.δ d) (swap_last_two c)) h_analytic_on_ball (minus_formula_value_group_decomposition_and_root_selection D c hs.ne hs.eq)
    (factorization_shift_invariance_valuation_bounds D c (hs.ne 1) (hs.ne 3)) rfl
  have h_scaled_bound_5 : S.w d (c 2 * def_valuation_family_main_theorem_4 D (S.δ d) (swap_last_two c)) ≤ S.base_valuation 2 * X := by
    have hA := (valuation_bounds_under_shift D (S.w d) (S.δ d) c hs hR).1
    have hz : conditional_bound_or_sup D (S.w d) (S.δ d) c = sup_of_transformed_values D (S.w d) (S.δ d) c := by
      unfold conditional_bound_or_sup
      rw [if_neg (not_le.mpr hnd)]
    have hle : Le_one_valuation_le_one D (S.w d) (S.δ d) (four_permutations 2 c) ≤ sup_of_transformed_values D (S.w d) (S.δ d) c :=
      Finset.le_sup (f := fun k => Le_one_valuation_le_one D (S.w d) (S.δ d) (four_permutations k c)) (Finset.mem_univ 2)
    have hk : four_permutations 2 c = swap_last_two c := rfl
    have e0 : swap_last_two c 0 = c 2 := rfl
    have norm_sq_eq_x : Le_one_valuation_le_one D (S.w d) (S.δ d) (swap_last_two c) = S.w d (c 2 * def_valuation_family_main_theorem_4 D (S.δ d) (swap_last_two c)) := by
      unfold Le_one_valuation_le_one
      rw [valuation_invariant_under_reversal, e0, if_pos hA, map_mul, hA]
    rw [← norm_sq_eq_x, ← hk]
    exact le_trans hle (hz ▸ hN)
  have h_aux_2 : term_ajacic (S.w d) c < term_qmmesj (S.w d) c ^ 8 := by
    by_contra hcon
    have h1 := valuation_embedding_monotone (not_lt.mp hcon)
    have hpr : valuation_embedding_to_lex (term_ajacic (S.w d) c) = term_ajacic S.base_valuation c := by
      unfold term_ajacic
      rw [map_div₀, map_pow, valuation_embedding_commutes_with_w, valuation_embedding_commutes_with_n]
    rw [map_pow, valuation_embedding_commutes_with_e, hpr, hnb] at h1
    have hem : term_qmmesj S.base_valuation c ≠ 0 := by
      unfold term_qmmesj
      rw [hmax]
      exact div_ne_zero (hc 1) hnA
    have h4 : S.base_valuation 4 < 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
      exact mul_lt_one' h_pair_right h_pair_right
    exact absurd h1 (not_le.mpr (mul_lt_of_lt_one_left
      (pow_pos (lt_of_le_of_ne zero_le (Ne.symm hem)) 8) h4))
  have hD := product_valuation_bound_X D (S.w d) (S.δ d) c X hs (valuation_of_two_lt_one_value_group_decomposition_and_root_selection S d) hR h_aux_2 morphism_evaluation_at_points hnd
  have h3 : S.base_valuation (2 * ratio_c0_c1_power_minus_one_half c * (lam_sq_scaled D c *
      (symbol_over_lam D (S.δ d) c + ratio_c0_c1_power_minus_one_half c))) < X := by
    have h1 : S.base_valuation ((c 0 / c 1) ^ 4 - 1) ≤ 1 := Valuation.map_sub_le _
      (by rw [map_pow, map_div₀, height_zero_one_bound, div_self (hc 1), one_pow]) (by rw [map_one])
    rw [map_mul, linear_formula]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' h1) hH
  have h4 : S.base_valuation ((lam_sq_scaled D c *
      (symbol_over_lam D (S.δ d) c + ratio_c0_c1_power_minus_one_half c)) ^ 2 / lam_sq_scaled D c) < X := by
    rw [map_div₀, map_pow, h_kronecker_eq_2, div_lt_iff₀ h_pos_x, pow_two]
    exact mul_lt_mul'' hH hH zero_le zero_le
  have hN2 : S.w d (c 2 * def_valuation_family_main_theorem_4 D (S.δ d) (swap_last_two c) / 2) ≤ X := by
    rw [map_div₀, exists_lift_with_decomposition, div_le_iff₀ h_delta_positive, mul_comm X]
    exact h_scaled_bound_5
  rw [fiber_product_construction, map_mul, exists_lift_with_decomposition]
  gcongr
  exact Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_add_le _
    (Valuation.map_add_le _ hN2 hD) (valuation_embedding_order_preservation S d _ specialized_chart_implication h3).le)
    (valuation_embedding_order_preservation S d _ specialized_chart_implication h4).le) (valuation_embedding_order_preservation S d _ specialized_chart_implication hI).le

theorem valuation_zero_transfer {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (g : F) {X : Γ} (hX : valuation_int_part X = 0)
    (h : S.base_valuation g < S.base_valuation 2 * X) : S.w d g < S.base_valuation 2 * X := by
  by_contra hc
  have h1 := valuation_embedding_monotone (not_lt.mp hc)
  rw [map_mul, valuation_embedding_fixes_zero hX, valuation_embedding_fixes_zero (S.valuation_int_zero 2),
    valuation_embedding_commutes_with_w] at h1
  exact absurd h (not_lt.mpr h1)

theorem valuation_compatibility {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (b : Fin 4 → F) :
    valuation_embedding_to_lex (term_ajacic (S.w d) b) = term_ajacic S.base_valuation b := by
  unfold term_ajacic
  rw [map_div₀, map_pow, valuation_embedding_commutes_with_w, valuation_embedding_commutes_with_n]

theorem derivation_coefficient_identity {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (kernel_nonzero_3 : ∀ i, c i ≠ 0) :
    c 0 * def_valuation_family_main_theorem_5 D δ c / 2 = c 0 ^ 8 * scaled_cross_difference D δ c 2 ^ 2 / (2 * c 2 ^ 14) +
      definition_value_group_decomposition_and_root_selection_2 D c / 2 * (c 1 ^ 6 * c 3 ^ 6 / (c 0 ^ 6 * c 2 ^ 6)) +
      def_valuation_family_main_theorem_2 D c * (c 0 ^ 2 * c 1 ^ 6 * c 3 ^ 6 / c 2 ^ 14) := by
  have h0 := kernel_nonzero_3 0
  have h1 := kernel_nonzero_3 1
  have h2 := kernel_nonzero_3 2
  have h3 := kernel_nonzero_3 3
  unfold def_valuation_family_main_theorem_5 definition_value_group_decomposition_and_root_selection_2 def_valuation_family_main_theorem_2 lam diff_eighth_powers pairwise_wronskian
  field_simp
  ring

theorem derivation_expanded_identity {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (kernel_nonzero_3 : ∀ i, c i ≠ 0)
    (hl : lam D c ≠ 0) :
    c 0 ^ 8 * scaled_cross_difference D δ c 2 ^ 2 / (2 * c 2 ^ 14) + def_valuation_family_main_theorem_2 D c * (c 0 ^ 2 * c 1 ^ 6 * c 3 ^ 6 / c 2 ^ 14) =
      c 0 ^ 6 * c 1 ^ 2 * c 3 ^ 6 / c 2 ^ 14 * (lam_sq_scaled D c * ratio_c0_c1_power_minus_one_half c) +
      c 0 ^ 2 * c 1 ^ 6 * c 3 ^ 6 / c 2 ^ 14 *
        (lam_sq_scaled D c * (symbol_over_lam D δ c + ratio_c0_c1_power_minus_one_half c) *
            (symbol_over_lam D δ c + ratio_c0_c1_power_minus_one_half c) -
          2 * ratio_c0_c1_power_minus_one_half c *
            (lam_sq_scaled D c * (symbol_over_lam D δ c + ratio_c0_c1_power_minus_one_half c)) +
          ((c 0 / c 1) ^ 8 - 1) * (lam_sq_scaled D c * symbol_over_lam D δ c) *
            symbol_over_lam D δ c) +
      8 * c 0 ^ 8 * (three_by_three_determinant_minor D c (δ ∘ c) 2 + c 0 * c 1 * c 3 * symbol D δ (c 0 / c 1) (c 1 / c 3)) *
        (three_by_three_determinant_minor D c (δ ∘ c) 2 + c 0 * c 1 * c 3 * symbol D δ (c 0 / c 1) (c 1 / c 3) -
          c 0 * c 1 * c 3 * lam D c * symbol_over_lam D δ c) / c 2 ^ 14 := by
  have h0 := kernel_nonzero_3 0
  have h1 := kernel_nonzero_3 1
  have h2 := kernel_nonzero_3 2
  have h3 := kernel_nonzero_3 3
  unfold scaled_cross_difference def_valuation_family_main_theorem_2 diff_eighth_powers lam_sq_scaled ratio_c0_c1_power_minus_one_half symbol_over_lam
  generalize three_by_three_determinant_minor D c (δ ∘ c) 2 = m
  generalize symbol D δ (c 0 / c 1) (c 1 / c 3) = y
  generalize hL : lam D c = L at hl ⊢
  field_simp
  ring

theorem derivation_valuation_strict_bound_shift_invariance_valuation_bounds (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (c : Fin 4 → F) (X : Γ)
    (hC : special_valuation_conditions S c X)
    (d : S.Dir) (hR : def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) c)
    (morphism_evaluation_at_points : def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) c ≤ X ^ 2) (hN : conditional_bound_or_sup D (S.w d) (S.δ d) c ≤ S.base_valuation 2 * X)
    (hnd : (S.w d 2 * (term_qmmesj (S.w d) c * pair_sup D (S.w d) c) ^ 2) ^ 2 < def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) c) (hV : term_qmmesj (S.w d) c < 1) :
    S.w d (definition_value_group_decomposition_and_root_selection_2 D c) < S.base_valuation 2 * X := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have valuation_compat_2 := hC
  obtain ⟨hs, hX, h_coeff_map_eq, r_nonneg, height_zero_one_bound, c_lt_two_pow, norm_bound_4, hnab_bound, hXe, h_and_x4_coprime, hnn, h_final_prop⟩ := hC
  have kernel_nonzero_3 := hs.ne
  have h_norm_convergence : norm_sup S.base_valuation c ≠ 0 := by rw [← norm_bound_4]; exact (Valuation.ne_zero_iff _).mpr (kernel_nonzero_3 3)
  have exists_lift_with_decomposition : S.base_valuation 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have h_delta_lt_one_3 : S.base_valuation 2 < 1 := by rw [← valuation_embedding_w_of_two S d]; exact valuation_of_two_lt_one_value_group_decomposition_and_root_selection S d
  have h_pow_bound_7 : 0 < X := zero_lt_iff.mpr hX
  have hep : ∀ i j, S.base_valuation (pairwise_wronskian D c i j) ≤ pair_sup D S.base_valuation c * norm_sup S.base_valuation c ^ 2 := by
    intro i j
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.base_valuation (pairwise_wronskian D c q.1 q.2))
      (Finset.mem_univ (i, j))
    unfold pair_sup
    rwa [div_mul_cancel₀ _ (pow_ne_zero 2 h_norm_convergence)]
  obtain ⟨-, -, -, h_pow_ne_zero_3⟩ := valuation_bounds_under_shift D S.base_valuation S.δ0 c hs r_nonneg
  have hc0 : S.base_valuation (c 0) = term_qmmesj S.base_valuation c * norm_sup S.base_valuation c := by
    unfold term_qmmesj; rw [← height_zero_one_bound, max_self, div_mul_cancel₀ _ h_norm_convergence]
  have hc1 : S.base_valuation (c 1) = term_qmmesj S.base_valuation c * norm_sup S.base_valuation c := height_zero_one_bound ▸ hc0
  rcases lt_or_eq_of_le h_pow_ne_zero_3 with hlt | heq1
  ·
    apply valuation_zero_transfer S d _ h_coeff_map_eq
    have hem : term_qmmesj S.base_valuation c ≠ 0 := by
      intro h; rw [h, zero_mul] at hc0; exact (kernel_nonzero_3 0) ((Valuation.zero_iff _).mp hc0)
    have hypotheses_imply_all_satisfying : S.base_valuation (definition_value_group_decomposition_and_root_selection_2 D c) = term_qmmesj S.base_valuation c * (S.base_valuation (pairwise_wronskian D c 3 1) / norm_sup S.base_valuation c ^ 2) *
        (S.base_valuation (pairwise_wronskian D c 1 0) / norm_sup S.base_valuation c ^ 2) := by
      unfold definition_value_group_decomposition_and_root_selection_2 lam
      simp only [map_mul, map_div₀, map_pow]
      rw [hc0, hc1, norm_bound_4]
      field_simp
    have h31 : S.base_valuation (pairwise_wronskian D c 3 1) / norm_sup S.base_valuation c ^ 2 ≤ pair_sup D S.base_valuation c := by
      rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 2 h_norm_convergence))]; exact hep 3 1
    have eval_sum_result : S.base_valuation (pairwise_wronskian D c 1 0) / norm_sup S.base_valuation c ^ 2 ≤ cross_pair_norm D S.base_valuation c := by
      have e : pairwise_wronskian D c 1 0 = - pairwise_wronskian D c 0 1 := by unfold pairwise_wronskian; ring
      unfold cross_pair_norm
      rw [e, Valuation.map_neg, div_le_div_iff_of_pos_right (zero_lt_iff.mpr (pow_ne_zero 2 h_norm_convergence))]
      exact le_max_left _ _
    calc S.base_valuation (definition_value_group_decomposition_and_root_selection_2 D c) ≤ term_qmmesj S.base_valuation c * (cross_pair_norm D S.base_valuation c * pair_sup D S.base_valuation c) := by
          rw [hypotheses_imply_all_satisfying, mul_assoc]
          exact mul_le_mul_right (by rw [mul_comm (cross_pair_norm D S.base_valuation c)]; exact mul_le_mul' h31 eval_sum_result) _
      _ ≤ term_qmmesj S.base_valuation c * (S.base_valuation 2 * X) := mul_le_mul_right hnn _
      _ < S.base_valuation 2 * X := mul_lt_of_lt_one_left (zero_lt_iff.mpr (mul_ne_zero exists_lift_with_decomposition hX)) hlt
  ·
    have hH := dir_element_valuation_bound polynomial_evaluation_main_result D S c X valuation_compat_2 d
    rw [heq1, one_mul] at hc0 hc1
    rw [heq1, one_pow, mul_one] at hnab_bound
    rw [heq1, one_mul] at hXe
    have h_lift_decomposition : S.base_valuation 4 = S.base_valuation 2 * S.base_valuation 2 := by rw [← map_mul]; norm_num
    have kronecker_lt_one : S.base_valuation 4 < 1 := by
      rw [h_lift_decomposition]; exact lt_of_le_of_lt (mul_le_of_le_one_right' h_delta_lt_one_3.le) h_delta_lt_one_3
    have kronecker_delta_ne_zero : S.base_valuation 4 ≠ 0 := (Valuation.ne_zero_iff _).mpr (by norm_num)
    have delta_index_lt_one : S.base_valuation 8 < 1 := by
      rw [show (8 : F) = 2 * 4 by norm_num, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' kronecker_lt_one.le) h_delta_lt_one_3
    have hbe : S.base_valuation (diff_eighth_powers c) = S.base_valuation 4 * norm_sup S.base_valuation c ^ 8 := by
      unfold term_ajacic at hnab_bound; rwa [div_eq_iff (pow_ne_zero 8 h_norm_convergence)] at hnab_bound
    have h_chart_smooth_injective : S.base_valuation ((c 0 / c 1) ^ 8 - 1) = S.base_valuation 4 := by
      have e : (c 0 / c 1) ^ 8 - 1 = diff_eighth_powers c / c 1 ^ 8 := by
        have := kernel_nonzero_3 1
        unfold diff_eighth_powers; field_simp
      rw [e, map_div₀, map_pow, hbe, hc1]
      field_simp
    have h_analytic_on_ball : S.base_valuation (lam_sq_scaled D c) = X := by
      have e : def_valuation_family_main_theorem_2 D c = lam_sq_scaled D c * (((c 0 / c 1) ^ 8 - 1) / 4) := by
        have := kernel_nonzero_3 1
        have := kernel_nonzero_3 3
        unfold def_valuation_family_main_theorem_2 diff_eighth_powers lam_sq_scaled; field_simp; ring
      rw [e, map_mul, map_div₀, h_chart_smooth_injective, div_self kronecker_delta_ne_zero, mul_one] at h_and_x4_coprime
      exact h_and_x4_coprime
    have imaginary_part_inequality : S.base_valuation (ratio_c0_c1_power_minus_one_half c) ≤ 1 := by
      have e : ratio_c0_c1_power_minus_one_half c * (ratio_c0_c1_power_minus_one_half c + 1) = ((c 0 / c 1) ^ 8 - 1) / 4 := by
        unfold ratio_c0_c1_power_minus_one_half; ring
      have h1 : S.base_valuation (ratio_c0_c1_power_minus_one_half c * (ratio_c0_c1_power_minus_one_half c + 1)) = 1 := by
        rw [e, map_div₀, h_chart_smooth_injective, div_self kronecker_delta_ne_zero]
      by_contra hc
      have hc' := not_le.mp hc
      have h2 : S.base_valuation (ratio_c0_c1_power_minus_one_half c + 1) = S.base_valuation (ratio_c0_c1_power_minus_one_half c) :=
        Valuation.map_add_eq_of_lt_left _ (by rw [map_one]; exact hc')
      rw [map_mul, h2] at h1
      have h3 : S.base_valuation (ratio_c0_c1_power_minus_one_half c) ≤
          S.base_valuation (ratio_c0_c1_power_minus_one_half c) * S.base_valuation (ratio_c0_c1_power_minus_one_half c) :=
        le_mul_of_one_le_left' hc'.le
      exact (lt_of_lt_of_le hc' h3).ne' h1
    have hk : S.base_valuation (symbol_over_lam D (S.δ d) c + ratio_c0_c1_power_minus_one_half c) < 1 := by
      have h := hH
      rw [map_mul, h_analytic_on_ball] at h
      exact (mul_lt_mul_iff_right₀ h_pow_bound_7).mp (by rwa [mul_one])
    have htA : S.base_valuation (symbol_over_lam D (S.δ d) c) ≤ 1 := by
      have e : symbol_over_lam D (S.δ d) c =
          (symbol_over_lam D (S.δ d) c + ratio_c0_c1_power_minus_one_half c) - ratio_c0_c1_power_minus_one_half c := by ring
      rw [e]
      exact le_trans (Valuation.map_sub _ _ _) (max_le hk.le imaginary_part_inequality)
    have hT : S.base_valuation (lam_sq_scaled D c * (symbol_over_lam D (S.δ d) c + ratio_c0_c1_power_minus_one_half c) *
            (symbol_over_lam D (S.δ d) c + ratio_c0_c1_power_minus_one_half c) -
          2 * ratio_c0_c1_power_minus_one_half c *
            (lam_sq_scaled D c * (symbol_over_lam D (S.δ d) c + ratio_c0_c1_power_minus_one_half c)) +
          ((c 0 / c 1) ^ 8 - 1) * (lam_sq_scaled D c * symbol_over_lam D (S.δ d) c) *
            symbol_over_lam D (S.δ d) c) < X := by
      apply Valuation.map_add_lt
      · apply Valuation.map_sub_lt
        · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hk.le) hH
        · rw [map_mul, map_mul]
          exact lt_of_le_of_lt (mul_le_of_le_one_left' (mul_le_one' h_delta_lt_one_3.le imaginary_part_inequality)) hH
      · rw [map_mul, map_mul, h_chart_smooth_injective, map_mul, h_analytic_on_ball]
        calc S.base_valuation 4 * (X * S.base_valuation (symbol_over_lam D (S.δ d) c)) *
              S.base_valuation (symbol_over_lam D (S.δ d) c) ≤ S.base_valuation 4 * X := by
              rw [mul_assoc]
              exact mul_le_mul_right (le_trans (mul_le_of_le_one_right' htA)
                (mul_le_of_le_one_right' htA)) _
          _ < X := mul_lt_of_lt_one_left h_pow_bound_7 kronecker_lt_one
    have hP0 : S.base_valuation (c 0 ^ 2 * c 1 ^ 6 * c 3 ^ 6 / c 2 ^ 14) = 1 := by
      simp only [map_div₀, map_mul, map_pow]
      rw [hc0, hc1, c_lt_two_pow, norm_bound_4]
      field_simp
    have wronskian_vanishing_membership := valuation_embedding_order_preservation S d (c 0 ^ 2 * c 1 ^ 6 * c 3 ^ 6 / c 2 ^ 14 *
        (lam_sq_scaled D c * (symbol_over_lam D (S.δ d) c + ratio_c0_c1_power_minus_one_half c) *
            (symbol_over_lam D (S.δ d) c + ratio_c0_c1_power_minus_one_half c) -
          2 * ratio_c0_c1_power_minus_one_half c *
            (lam_sq_scaled D c * (symbol_over_lam D (S.δ d) c + ratio_c0_c1_power_minus_one_half c)) +
          ((c 0 / c 1) ^ 8 - 1) * (lam_sq_scaled D c * symbol_over_lam D (S.δ d) c) *
            symbol_over_lam D (S.δ d) c)) h_coeff_map_eq (by rw [map_mul, hP0, one_mul]; exact hT)
    have h_e_eq_zero := symbol_expression_valuation_bound D S.base_valuation (S.δ d) c (valuation_of_delta_d S d) (kernel_nonzero_3 0) (kernel_nonzero_3 1)
      (kernel_nonzero_3 3)
    have hM : norm_sup S.base_valuation c * (pair_sup D S.base_valuation c * norm_sup S.base_valuation c ^ 2) =
        norm_sup S.base_valuation c * norm_sup S.base_valuation c * norm_sup S.base_valuation c * pair_sup D S.base_valuation c := by
      rw [pow_two]; ac_rfl
    have hε : S.base_valuation (three_by_three_determinant_minor D c (S.δ d ∘ c) 2 +
        c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) ≤
        S.base_valuation 2 * (norm_sup S.base_valuation c * norm_sup S.base_valuation c * norm_sup S.base_valuation c * pair_sup D S.base_valuation c) := by
      rw [← hM]
      refine le_trans h_e_eq_zero (mul_le_mul_right (max_le ?_ ?_) _)
      · rw [hc0]; exact mul_le_mul_right (hep 3 1) _
      · rw [norm_bound_4]; exact mul_le_mul_right (hep 1 0) _
    have is_homogeneous : S.base_valuation (lam D c) ≤ pair_sup D S.base_valuation c := by
      unfold lam
      rw [map_div₀, map_mul, hc1, norm_bound_4, div_le_iff₀ (zero_lt_iff.mpr (mul_ne_zero h_norm_convergence h_norm_convergence)),
        ← pow_two]
      exact hep 3 1
    have pfaffian_as_determinant_of_submatrix : S.base_valuation (c 0 * c 1 * c 3 * lam D c * symbol_over_lam D (S.δ d) c) ≤
        norm_sup S.base_valuation c * norm_sup S.base_valuation c * norm_sup S.base_valuation c * pair_sup D S.base_valuation c := by
      simp only [map_mul]
      rw [hc0, hc1, norm_bound_4]
      exact le_trans (mul_le_mul' (mul_le_mul_right is_homogeneous _) htA) (le_of_eq (mul_one _))
    have hε2 : S.base_valuation (three_by_three_determinant_minor D c (S.δ d ∘ c) 2 +
        c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3) -
        c 0 * c 1 * c 3 * lam D c * symbol_over_lam D (S.δ d) c) ≤
        norm_sup S.base_valuation c * norm_sup S.base_valuation c * norm_sup S.base_valuation c * pair_sup D S.base_valuation c :=
      le_trans (Valuation.map_sub _ _ _) (max_le (le_trans hε (mul_le_of_le_one_left' h_delta_lt_one_3.le)) pfaffian_as_determinant_of_submatrix)
    have monic_power_data : S.base_valuation (8 * c 0 ^ 8 * (three_by_three_determinant_minor D c (S.δ d ∘ c) 2 +
        c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) *
        (three_by_three_determinant_minor D c (S.δ d ∘ c) 2 + c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3) -
          c 0 * c 1 * c 3 * lam D c * symbol_over_lam D (S.δ d) c) / c 2 ^ 14) < X := by
      rw [map_div₀, map_mul, map_mul, map_mul, map_pow, map_pow, hc0, c_lt_two_pow]
      calc _ ≤ S.base_valuation 8 * norm_sup S.base_valuation c ^ 8 *
            (S.base_valuation 2 * (norm_sup S.base_valuation c * norm_sup S.base_valuation c * norm_sup S.base_valuation c * pair_sup D S.base_valuation c)) *
            (norm_sup S.base_valuation c * norm_sup S.base_valuation c * norm_sup S.base_valuation c * pair_sup D S.base_valuation c) / norm_sup S.base_valuation c ^ 14 := by
            rw [div_le_div_iff_of_pos_right (zero_lt_iff.mpr (pow_ne_zero 14 h_norm_convergence))]
            exact mul_le_mul' (mul_le_mul_right hε _) hε2
        _ = S.base_valuation 8 * X := by rw [hXe]; field_simp
        _ < X := mul_lt_of_lt_one_left h_pow_bound_7 delta_index_lt_one
    have disc_formula := valuation_embedding_order_preservation S d _ h_coeff_map_eq monic_power_data
    obtain ⟨h_derivation_kernel, term_fmmkwo, -, -⟩ := valuation_bounds_under_shift D (S.w d) (S.δ d) c hs hR
    have hn : norm_sup (S.w d) c ≠ 0 := by rw [← term_fmmkwo]; exact (Valuation.ne_zero_iff _).mpr (kernel_nonzero_3 3)
    have h_aux_2 : term_ajacic (S.w d) c < term_qmmesj (S.w d) c ^ 8 := by
      by_contra hc
      have h := valuation_embedding_monotone (not_lt.mp hc)
      rw [map_pow, valuation_embedding_commutes_with_e, heq1, one_pow, valuation_compatibility, hnab_bound] at h
      exact absurd h (not_le.mpr kronecker_lt_one)
    have hcd : S.w d (c 0) = S.w d (c 1) := by
      by_contra hc
      have h : term_ajacic (S.w d) c = term_qmmesj (S.w d) c ^ 8 := by
        unfold term_ajacic term_qmmesj diff_eighth_powers
        rw [div_pow]
        congr 1
        rcases lt_or_gt_of_ne hc with hl | hl
        · rw [Valuation.map_sub_eq_of_lt_right _
            (by rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le' (by norm_num)),
            map_pow, max_eq_right hl.le]
        · rw [Valuation.map_sub_eq_of_lt_left _
            (by rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le' (by norm_num)),
            map_pow, max_eq_left hl.le]
      exact absurd h (ne_of_lt h_aux_2)
    have h_wd_decomp : S.w d (c 0) = term_qmmesj (S.w d) c * norm_sup (S.w d) c := by
      unfold term_qmmesj; rw [← hcd, max_self, div_mul_cancel₀ _ hn]
    have h_w_eq_norm_sup : S.w d (c 1) = term_qmmesj (S.w d) c * norm_sup (S.w d) c := hcd ▸ h_wd_decomp
    have he : term_qmmesj (S.w d) c ≠ 0 := by
      intro h; rw [h, zero_mul] at h_wd_decomp; exact (kernel_nonzero_3 0) ((Valuation.zero_iff _).mp h_wd_decomp)
    have h_ne_norm : S.w d (c 0) ≠ norm_sup (S.w d) c := by
      rw [h_wd_decomp]; exact ne_of_lt (mul_lt_of_lt_one_left (zero_lt_iff.mpr hn) hV)
    have norm_sq_eq_x : norm_sup (S.w d) c * S.w d (def_valuation_family_main_theorem_5 D (S.δ d) c) ≤ S.base_valuation 2 * X := by
      have hz : conditional_bound_or_sup D (S.w d) (S.δ d) c = sup_of_transformed_values D (S.w d) (S.δ d) c := by
        unfold conditional_bound_or_sup; rw [if_neg (not_le.mpr hnd)]
      have h1 : Le_one_valuation_le_one D (S.w d) (S.δ d) c ≤ sup_of_transformed_values D (S.w d) (S.δ d) c := by
        unfold sup_of_transformed_values
        exact Finset.le_sup (f := fun k => Le_one_valuation_le_one D (S.w d) (S.δ d) (four_permutations k c)) (Finset.mem_univ 0)
      unfold Le_one_valuation_le_one at h1
      rw [if_neg h_ne_norm, if_pos h_derivation_kernel] at h1
      exact le_trans h1 (hz ▸ hN)
    have h_norm_bound_3 := product_valuation_bound_X D (S.w d) (S.δ d) c X hs (valuation_of_two_lt_one_value_group_decomposition_and_root_selection S d) hR h_aux_2 morphism_evaluation_at_points hnd
    have height_eq_one_when_in_ring : S.w d (c 0 ^ 6 * c 1 ^ 2 * c 3 ^ 6 / c 2 ^ 14 *
        (lam_sq_scaled D c * ratio_c0_c1_power_minus_one_half c)) < X := by
      have shift_span_pair_third : S.w d (c 0 ^ 6 * c 1 ^ 2 * c 3 ^ 6 / c 2 ^ 14) = term_qmmesj (S.w d) c ^ 8 := by
        simp only [map_div₀, map_mul, map_pow]
        rw [h_wd_decomp, h_w_eq_norm_sup, h_derivation_kernel, term_fmmkwo]
        field_simp
      rw [map_mul, shift_span_pair_third]
      exact lt_of_le_of_lt (mul_le_mul_right h_norm_bound_3 _)
        (mul_lt_of_lt_one_left h_pow_bound_7 (pow_lt_one₀ zero_le' hV (by norm_num)))
    have h_teichmuller_zero : S.w d (c 0 * def_valuation_family_main_theorem_5 D (S.δ d) c / 2) < X := by
      rw [map_div₀, map_mul, h_wd_decomp, valuation_embedding_w_of_two, mul_assoc]
      calc term_qmmesj (S.w d) c * (norm_sup (S.w d) c * S.w d (def_valuation_family_main_theorem_5 D (S.δ d) c)) / S.base_valuation 2 ≤
            term_qmmesj (S.w d) c * (S.base_valuation 2 * X) / S.base_valuation 2 :=
            (div_le_div_iff_of_pos_right (zero_lt_iff.mpr exists_lift_with_decomposition)).mpr (mul_le_mul_right norm_sq_eq_x _)
        _ = term_qmmesj (S.w d) c * X := by field_simp
        _ < X := mul_lt_of_lt_one_left h_pow_bound_7 hV
    have h_has_fderiv_2 : S.w d (c 1 ^ 6 * c 3 ^ 6 / (c 0 ^ 6 * c 2 ^ 6)) = 1 := by
      simp only [map_div₀, map_mul, map_pow]
      rw [h_wd_decomp, h_w_eq_norm_sup, h_derivation_kernel, term_fmmkwo]
      field_simp
    have hl : lam D c ≠ 0 := div_ne_zero (hs.coprime_quadruple_derivative_nonzero 3 1 (by decide)) (mul_ne_zero (kernel_nonzero_3 1) (kernel_nonzero_3 3))
    have fiber_product_construction := derivation_coefficient_identity D (S.δ d) c kernel_nonzero_3
    have homogeneous_submodule_as_span := derivation_expanded_identity D (S.δ d) c kernel_nonzero_3 hl
    have e1 : definition_value_group_decomposition_and_root_selection_2 D c / 2 * (c 1 ^ 6 * c 3 ^ 6 / (c 0 ^ 6 * c 2 ^ 6)) =
        c 0 * def_valuation_family_main_theorem_5 D (S.δ d) c / 2 - (c 0 ^ 8 * scaled_cross_difference D (S.δ d) c 2 ^ 2 / (2 * c 2 ^ 14) +
          def_valuation_family_main_theorem_2 D c * (c 0 ^ 2 * c 1 ^ 6 * c 3 ^ 6 / c 2 ^ 14)) := by
      rw [fiber_product_construction]; ring
    have hlt : S.w d (definition_value_group_decomposition_and_root_selection_2 D c / 2 * (c 1 ^ 6 * c 3 ^ 6 / (c 0 ^ 6 * c 2 ^ 6))) < X := by
      rw [e1, homogeneous_submodule_as_span]
      exact Valuation.map_sub_lt _ h_teichmuller_zero (Valuation.map_add_lt _ (Valuation.map_add_lt _ height_eq_one_when_in_ring wronskian_vanishing_membership) disc_formula)
    rw [map_mul, h_has_fderiv_2, mul_one] at hlt
    have e2 : definition_value_group_decomposition_and_root_selection_2 D c = 2 * (definition_value_group_decomposition_and_root_selection_2 D c / 2) := by ring
    rw [e2, map_mul, valuation_embedding_w_of_two]
    exact mul_lt_mul_of_pos_left hlt (zero_lt_iff.mpr exists_lift_with_decomposition)

end shift_invariance_valuation_bounds

theorem derivation_valuation_combined_bounds (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (c : Fin 4 → F) (X : Γ)
    (hC : special_valuation_conditions S c X)
    (degree_upper_bound : term_qmmesj S.base_valuation c = 1 → special_valuation_conditions S (swap_last_two c) X)
    (d : S.Dir) (hR : def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) c) (morphism_evaluation_at_points : def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) c ≤ X ^ 2)
    (hN : conditional_bound_or_sup D (S.w d) (S.δ d) c ≤ S.base_valuation 2 * X)
    (h_main_apply : term_qmmesj (S.w d) c = 1 → def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) (swap_last_two c) = def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) c ∧
      conditional_bound_or_sup D (S.w d) (S.δ d) (swap_last_two c) = conditional_bound_or_sup D (S.w d) (S.δ d) c) :
    S.w d (definition_value_group_decomposition_and_root_selection_2 D c) ≤ S.base_valuation 2 * X ∧ S.w d (definition_value_group_decomposition_and_root_selection_3 D c) ≤ S.base_valuation 2 * X ∧
      (term_qmmesj (S.w d) c < 1 → S.w d (definition_value_group_decomposition_and_root_selection_2 D c) < S.base_valuation 2 * X) ∧
      (term_qmmesj (S.w d) (swap_last_two c) < 1 → S.w d (definition_value_group_decomposition_and_root_selection_3 D c) < S.base_valuation 2 * X) := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hs : sub_equiv_inductive D c := hC.1
  have hX : X ≠ 0 := hC.2.1
  have exists_lift_with_decomposition := valuation_embedding_w_of_two S d
  obtain ⟨-, -, h_remainder_2, hem⟩ := shift_invariance_valuation_bounds.valuation_bounds_under_shift D (S.w d) (S.δ d) c hs hR
  have hna : ¬ term_qmmesj (S.w d) (swap_last_two c) < 1 := by rw [h_remainder_2]; exact lt_irrefl 1
  by_cases h_intro_hypothesis : def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) c ≤ (S.w d 2 * (term_qmmesj (S.w d) c * pair_sup D (S.w d) c) ^ 2) ^ 2
  · obtain ⟨t1, t2, bound_on_bind_one_pow_lie_lattice_entry_bounds⟩ := shift_invariance_valuation_bounds.shifted_valuation_bounds D (S.w d) (S.δ d) c X hs
      (valuation_of_two_lt_one_value_group_decomposition_and_root_selection S d) hX hR morphism_evaluation_at_points (by rw [exists_lift_with_decomposition]; exact hN) h_intro_hypothesis
    rw [exists_lift_with_decomposition] at t1 t2 bound_on_bind_one_pow_lie_lattice_entry_bounds
    exact ⟨t1, t2, bound_on_bind_one_pow_lie_lattice_entry_bounds, fun h => absurd h hna⟩
  · push_neg at h_intro_hypothesis
    have t2 := shift_invariance_valuation_bounds.derivation_valuation_bound_shift_invariance_valuation_bounds_3 polynomial_evaluation_main_result D S c X hC d hR morphism_evaluation_at_points hN h_intro_hypothesis
    have bound_on_bind_one_pow_lie_lattice_entry_bounds := fun h => shift_invariance_valuation_bounds.derivation_valuation_strict_bound_shift_invariance_valuation_bounds polynomial_evaluation_main_result D S c X hC d hR morphism_evaluation_at_points hN h_intro_hypothesis h
    refine ⟨?_, t2, bound_on_bind_one_pow_lie_lattice_entry_bounds, fun h => absurd h hna⟩
    rcases lt_or_eq_of_le hem with h | h
    · exact le_of_lt (bound_on_bind_one_pow_lie_lattice_entry_bounds h)
    · have one_transfer_2 := degree_upper_bound (one_transfer S d c h)
      obtain ⟨h_r_le_a_prime, hep⟩ := shift_invariance_valuation_bounds.shift_preserves_valuation_conditions D (S.w d) (S.δ d) c hs hR h
      obtain ⟨hz2, h_kappa_in_set⟩ := h_main_apply h
      have h_not_diff : (S.w d 2 * (term_qmmesj (S.w d) (swap_last_two c) * pair_sup D (S.w d) (swap_last_two c)) ^ 2) ^ 2 <
          def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) (swap_last_two c) := by
        rw [h_remainder_2, hep, hz2, ← h]
        exact h_intro_hypothesis
      have := shift_invariance_valuation_bounds.derivation_valuation_bound_shift_invariance_valuation_bounds_3 polynomial_evaluation_main_result D S (swap_last_two c) X one_transfer_2 d h_r_le_a_prime
        (by rw [hz2]; exact morphism_evaluation_at_points) (by rw [h_kappa_in_set]; exact hN) h_not_diff
      rwa [derivation_negation_identity_value_group_decomposition_and_root_selection D c hs.ne, Valuation.map_neg] at this

theorem valuation_eq_one_under_height_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (c : Fin 4 → F) (hs : sub_equiv_inductive D (swap_last_two c))
    (hR : def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (swap_last_two c)) : term_qmmesj S.base_valuation c = 1 := by
  obtain ⟨h2, -, -, -⟩ := shift_invariance_valuation_bounds.valuation_bounds_under_shift D (S.w d) (S.δ d) (swap_last_two c) hs hR
  have h0 : S.base_valuation (c 0) = norm_sup S.base_valuation c := by
    rw [← valuation_embedding_commutes_with_w S d, ← valuation_embedding_commutes_with_n S d, ← valuation_invariant_under_reversal]
    exact congrArg valuation_embedding_to_lex h2
  have kernel_nonzero_3 : norm_sup S.base_valuation c ≠ 0 := by
    rw [← h0]
    exact (Valuation.ne_zero_iff _).mpr (hs.ne 2)
  have hm : max (S.base_valuation (c 0)) (S.base_valuation (c 1)) = norm_sup S.base_valuation c := by
    apply le_antisymm
    · exact max_le (Finset.le_sup (f := fun j => S.base_valuation (c j)) (Finset.mem_univ 0))
        (Finset.le_sup (f := fun j => S.base_valuation (c j)) (Finset.mem_univ 1))
    · rw [← h0]; exact le_max_left _ _
  unfold term_qmmesj
  rw [hm, div_self kernel_nonzero_3]

theorem shift_invariance_valuation_bounds (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice) (h_cond_2 : choice_nonvanishing) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (morphism_evaluation_at_points : exists_transformed_bound D S.base_valuation S.δ0 (flat_case_split (algebraMap K F z) i a) X)
    (hF : ¬ normalization_structure D S.base_valuation S.δ0 (flat_case_split (algebraMap K F z) i a) X) (s : Bool)
    (hR : def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) (i, s)))
    (h2 : def_valuation_family_main_theorem_10 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : conditional_bound_or_sup D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) (i, s)) ≤ S.base_valuation 2 * X)
    (hA : (cross_pair_norm D S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) * pair_sup D S.base_valuation (permuted_b a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2) (hB : term_ajacic S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) < term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) ^ 8 ∧ S.base_valuation (def_valuation_family_main_theorem_3 D S.δ0 (permuted_b a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : term_hjnnub D S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) = X ^ 2) (h_intro_hypothesis : term_ajacic S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) ≤ S.base_valuation 4 * term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) ^ 8)
    (hS0 : S.base_valuation (def_valuation_family_main_theorem_2 D (permuted_b a (algebraMap K F z) (i, s))) = X)
    (heq : term_ajacic S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) = S.base_valuation 4 * term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) ^ 8) :
    ∀ d, S.w d (def_valuation_family_main_theorem_2 D (permuted_b a (algebraMap K F z) (i, s))) ≤ X ∧
      S.w d (definition_value_group_decomposition_and_root_selection_2 D (permuted_b a (algebraMap K F z) (i, s))) ≤ S.base_valuation 2 * X ∧
      S.w d (definition_value_group_decomposition_and_root_selection_3 D (permuted_b a (algebraMap K F z) (i, s))) ≤ S.base_valuation 2 * X ∧
      (term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) (i, s)) < 1 → S.w d (definition_value_group_decomposition_and_root_selection_2 D (permuted_b a (algebraMap K F z) (i, s))) < S.base_valuation 2 * X) ∧
      (term_qmmesj (S.w d) (swap_last_two (permuted_b a (algebraMap K F z) (i, s))) < 1 →
        S.w d (definition_value_group_decomposition_and_root_selection_3 D (permuted_b a (algebraMap K F z) (i, s))) < S.base_valuation 2 * X) := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hC := shift_invariance_valuation_bounds.valuation_case_analysis_conclusion polynomial_evaluation_main_result h_module_ext h_cond_2 D S a z X hz hs ht i morphism_evaluation_at_points hF s hR h2 hN hA
    hB hpos h_intro_hypothesis hS0 heq
  intro d
  have h_solution_exists : ∀ q, sub_equiv_inductive D (permuted_b a (algebraMap K F z) q) := fun q =>
    (root_selection_and_uniqueness h_module_ext S a (algebraMap K F z) hz' hs d q).1
  have exists_lift_with_decomposition := valuation_embedding_w_of_two S d
  have hcd : ∀ s', def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (i, s')) →
      def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (i, s')) ≤ X ^ 2 ∧
      conditional_bound_or_sup D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (i, s')) ≤ S.base_valuation 2 * X := by
    intro s' h
    obtain ⟨hx2, h_alpha_coord_eq, -⟩ := (root_selection_and_uniqueness h_module_ext S a (algebraMap K F z) hz' hs d (i, s')).2 h
    refine ⟨by rw [← hx2]; exact ht.1.2.2.2 d, ?_⟩
    rw [← h_alpha_coord_eq, ← exists_lift_with_decomposition]
    exact ht.2.2.2 d
  have h_main_apply : ∀ s', def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (i, s')) →
      term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) (i, s')) = 1 →
      def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) (swap_last_two (permuted_b a (algebraMap K F z) (i, s'))) =
        def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (i, s')) ∧
      conditional_bound_or_sup D (S.w d) (S.δ d) (swap_last_two (permuted_b a (algebraMap K F z) (i, s'))) =
        conditional_bound_or_sup D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (i, s')) := by
    intro s' h h1
    have hR' := (shift_invariance_valuation_bounds.shift_preserves_valuation_conditions D (S.w d) (S.δ d) _ (h_solution_exists _) h h1).1
    rw [← negation_via_reversal] at hR' ⊢
    obtain ⟨e1, e2, -⟩ := (root_selection_and_uniqueness h_module_ext S a (algebraMap K F z) hz' hs d (i, !s')).2 hR'
    obtain ⟨f1, f2, -⟩ := (root_selection_and_uniqueness h_module_ext S a (algebraMap K F z) hz' hs d (i, s')).2 h
    exact ⟨e1.symm.trans f1, e2.symm.trans f2⟩
  have degree_upper_bound : term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) = 1 →
      special_valuation_conditions S (swap_last_two (permuted_b a (algebraMap K F z) (i, s))) X := fun h1 =>
    shift_invariance_valuation_bounds.transformed_tuple_preserves_condition polynomial_evaluation_main_result D S _ X hC h1
      (by rw [← negation_via_reversal]; exact h_solution_exists _)
  obtain ⟨s', hR'⟩ := ((h_cond_2 K F D S a z X hz hs).2 d).2.2 i ⟨s, hR⟩
  have kernel_nonzero_3 := (h_solution_exists (i, s)).ne
  have heqs := (h_solution_exists (i, s)).eq
  rcases Bool.eq_or_eq_not s' s with e | e
  · subst e
    obtain ⟨t1, t2, bound_on_bind_one_pow_lie_lattice_entry_bounds, norm_of_four_lt_t⟩ := derivation_valuation_combined_bounds polynomial_evaluation_main_result D S _ X hC degree_upper_bound d hR' (hcd _ hR').1
      (hcd _ hR').2 (h_main_apply _ hR')
    exact ⟨bound_from_others S d _ X kernel_nonzero_3 heqs t1 t2, t1, t2, bound_on_bind_one_pow_lie_lattice_entry_bounds, norm_of_four_lt_t⟩
  · subst e
    rw [negation_via_reversal] at hR'
    have h_mul_le_mul_3 := hcd _ (by rw [negation_via_reversal]; exact hR')
    rw [negation_via_reversal] at h_mul_le_mul_3
    have h1 : term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) = 1 :=
      valuation_eq_one_under_height_bound S d _ (by rw [← negation_via_reversal]; exact h_solution_exists _) hR'
    have h_r_le_a_prime := h_main_apply (!s) (by rw [negation_via_reversal]; exact hR')
    rw [negation_via_reversal] at h_r_le_a_prime
    obtain ⟨t1, t2, bound_on_bind_one_pow_lie_lattice_entry_bounds, norm_of_four_lt_t⟩ := derivation_valuation_combined_bounds polynomial_evaluation_main_result D S _ X (degree_upper_bound h1)
      (fun _ => by rw [tuple_reversal_involutive]; exact hC) d hR' h_mul_le_mul_3.1 h_mul_le_mul_3.2 h_r_le_a_prime
    rw [neg_equals_neg D _ kernel_nonzero_3, Valuation.map_neg] at t1 bound_on_bind_one_pow_lie_lattice_entry_bounds
    rw [derivation_negation_identity_value_group_decomposition_and_root_selection D _ kernel_nonzero_3, Valuation.map_neg] at t2 norm_of_four_lt_t
    rw [tuple_reversal_involutive] at norm_of_four_lt_t
    exact ⟨bound_from_others S d _ X kernel_nonzero_3 heqs t2 t1, t2, t1, norm_of_four_lt_t, bound_on_bind_one_pow_lie_lattice_entry_bounds⟩

theorem lt_iff_valuation_or_tiebreak {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    γ < γ' ↔ log_cubed_bound γ < log_cubed_bound γ' ∨ (log_cubed_bound γ = log_cubed_bound γ' ∧ valuation_int_part γ' < valuation_int_part γ) := by
  have e : γ < γ' ↔ toLex (log_cubed_bound γ, -valuation_int_part γ) < toLex (log_cubed_bound γ', -valuation_int_part γ') := by
    conv_lhs => rw [gamma_decomposition_via_lex h, gamma_decomposition_via_lex h']
    rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt]
  rw [e, Prod.Lex.toLex_lt_toLex]
  constructor
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by omega⟩
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by omega⟩

theorem valuation_one_is_zero_value_group_decomposition_and_root_selection : log_cubed_bound (1 : Γ) = 0 := by
  simp [log_cubed_bound]
  rfl

theorem secondary_invariant_one_is_zero : valuation_int_part (1 : Γ) = 0 := by
  simp [valuation_int_part]
  rfl

theorem secondary_invariant_multiplicative {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    valuation_int_part (γ * γ') = valuation_int_part γ + valuation_int_part γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  have e : ∀ t : Multiplicative (ℝ ×ₗ ℤ), valuation_int_part (t : Γ) = -(ofLex (Multiplicative.toAdd t)).2 :=
    fun t => by simp [valuation_int_part]
  rw [← WithZero.coe_mul, e, e, e, toAdd_mul, ofLex_add, Prod.snd_add]
  ring

theorem strict_height_bound_from_valuation {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex p K F D) (g : F) {B : Γ} (hB : B ≠ 0) (h_lt_pair : valuation_int_part B = 0)
    (hle : ∀ d, S.w d g ≤ B) (d0 : S.Dir) (hlt : S.w d0 g < B) : S.base_valuation g < B := by
  by_contra independent_on_Z
  push_neg at independent_on_Z
  have hg : g ≠ 0 := by
    rintro rfl
    rw [map_zero] at independent_on_Z
    exact hB (le_antisymm independent_on_Z zero_le')
  have h0 : S.base_valuation g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have hd : ∀ d, S.w d g ≠ 0 := fun d => (Valuation.ne_zero_iff _).mpr hg
  rcases lt_trichotomy (log_cubed_bound B) (log_cubed_bound (S.base_valuation g)) with h1 | h1 | h1
  · have : B < S.w d0 g :=
      (lt_iff_valuation_or_tiebreak hB (hd d0)).mpr (Or.inl (by rw [S.size]; exact h1))
    exact absurd (hle d0) (not_le.mpr this)
  · have specialized_chart_implication : ∀ d, 0 ≤ valuation_int_part (S.w d g) := fun d => by
      have := (gamma_order_anti_lex (hd d) hB (by rw [S.size]; exact h1.symm)).mp (hle d)
      omega
    have h2 := valuation_zero_when_nonneg S g specialized_chart_implication d0
    have heq : S.w d0 g = B :=
      gamma_injective_on_components (hd d0) hB (by rw [S.size]; exact h1.symm) (by rw [h2, h_lt_pair])
    exact absurd heq (ne_of_lt hlt)
  · have : S.base_valuation g < B := (lt_iff_valuation_or_tiebreak h0 hB).mpr (Or.inl h1)
    exact absurd independent_on_Z (not_le.mpr this)

theorem valuation_lt_one_implies_height_lt_one {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex p K F D) {g : F} (h : S.base_valuation g < 1) (d : S.Dir) :
    S.w d g < 1 := by
  by_cases hg : g = 0
  · rw [hg, map_zero]
    exact zero_lt_one
  have h0 : S.base_valuation g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have hd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  rcases (lt_iff_valuation_or_tiebreak h0 one_ne_zero).mp h with h1 | ⟨-, h2⟩
  · exact (lt_iff_valuation_or_tiebreak hd one_ne_zero).mpr (Or.inl (by rw [S.size]; exact h1))
  · rw [S.valuation_int_zero, secondary_invariant_one_is_zero] at h2
    exact absurd h2 (lt_irrefl 0)

theorem valuation_eq_of_ratio_close_to_one {F : Type} [Field F] (w : Valuation F Γ) {u v : F} (boolean_component_weight : v ≠ 0)
    (h : w (u / v - 1) < 1) : w u = w v := by
  have h1 : w (u / v) = 1 := by
    have := w.map_eq_of_sub_lt (x := 1) (y := u / v) (by rwa [map_one])
    rwa [map_one] at this
  have e : u = u / v * v := by field_simp
  rw [e, map_mul, h1, one_mul]

theorem valuation_eighth_root_close_to_one {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {x : F}
    (h : w (x ^ 8 - 1) < 1) : w (x - 1) < 1 := by
  by_contra hx
  push_neg at hx
  have bound_add_diophantine_approximation_bounds_7 : ∀ A : F, 1 ≤ w A → w (A + 2) = w A := fun A hA =>
    w.map_add_eq_of_lt_left (lt_of_lt_of_le h2 hA)
  have hm : ∀ A B : F, 1 ≤ w A → 1 ≤ w B → 1 ≤ w (A * B) := fun A B hA hB => by
    rw [map_mul]
    exact one_le_mul hA hB
  have a1 : 1 ≤ w (x - 1 + 2) := by rw [bound_add_diophantine_approximation_bounds_7 _ hx]; exact hx
  have a2 := hm _ _ hx a1
  have a3 : 1 ≤ w ((x - 1) * (x - 1 + 2) + 2) := by rw [bound_add_diophantine_approximation_bounds_7 _ a2]; exact a2
  have a_le_t_minus_invR_times_J_with_Q := hm _ _ a2 a3
  have ackermann_bound_by_A : 1 ≤ w ((x - 1) * (x - 1 + 2) * ((x - 1) * (x - 1 + 2) + 2) + 2) := by
    rw [bound_add_diophantine_approximation_bounds_7 _ a_le_t_minus_invR_times_J_with_Q]; exact a_le_t_minus_invR_times_J_with_Q
  have iterate_ack_four_le_ack_six := hm _ _ a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A
  have e : x ^ 8 - 1 = (x - 1) * (x - 1 + 2) * ((x - 1) * (x - 1 + 2) + 2) *
      ((x - 1) * (x - 1 + 2) * ((x - 1) * (x - 1 + 2) + 2) + 2) := by ring
  rw [e] at h
  exact absurd h (not_lt.mpr iterate_ack_four_le_ack_six)

theorem valuation_eighth_power_ratio_close {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {u v : F}
    (boolean_component_weight : v ≠ 0) (h : w (u ^ 8 - v ^ 8) < max (w u) (w v) ^ 8) : w (u / v - 1) < 1 := by
  rcases le_or_gt (w u) (w v) with huv | huv
  · rw [max_eq_right huv] at h
    apply valuation_eighth_root_close_to_one w h2
    have e : (u / v) ^ 8 - 1 = (u ^ 8 - v ^ 8) / v ^ 8 := by field_simp
    have hp : 0 < w v ^ 8 := pow_pos (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr boolean_component_weight)) 8
    rw [e, map_div₀, map_pow, div_lt_one₀ hp]
    exact h
  · rw [max_eq_left huv.le] at h
    have e : w (u ^ 8 - v ^ 8) = w u ^ 8 := by
      rw [w.map_sub_eq_of_lt_left, map_pow]
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ huv zero_le' (by norm_num)
    rw [e] at h
    exact absurd h (lt_irrefl _)

theorem residue_closed_under_multiplication {K F : Type} [Field K] [Field F] [Algebra K F]
    (w : Valuation F Γ) {x y : F} (hx : ∃ κ : K, w (x - algebraMap K F κ) < 1)
    (hy : ∃ κ : K, w (y - algebraMap K F κ) < 1) (hxl : w x ≤ 1) (opaque_theorem_in_namespace_Y : w y ≤ 1) :
    ∃ κ : K, w (x * y - algebraMap K F κ) < 1 := by
  obtain ⟨κ, hk⟩ := hx
  obtain ⟨l, hl⟩ := hy
  refine ⟨κ * l, ?_⟩
  have hL : w (algebraMap K F l) ≤ 1 := by
    have e : algebraMap K F l = y - (y - algebraMap K F l) := by ring
    rw [e]
    exact w.map_sub_le opaque_theorem_in_namespace_Y hl.le
  have e : x * y - algebraMap K F (κ * l) =
      x * (y - algebraMap K F l) + algebraMap K F l * (x - algebraMap K F κ) := by
    rw [map_mul]
    ring
  rw [e]
  apply w.map_add_lt
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le' hxl) hl
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le' hL) hk

theorem residue_closed_under_inverse {K F : Type} [Field K] [Field F] [Algebra K F]
    (w : Valuation F Γ) {x : F} (hx : ∃ κ : K, w (x - algebraMap K F κ) < 1) (h1 : w x = 1) :
    ∃ κ : K, w (x⁻¹ - algebraMap K F κ) < 1 := by
  obtain ⟨κ, hk⟩ := hx
  have hK : w (algebraMap K F κ) = 1 := by
    have := w.map_eq_of_sub_lt (x := x) (y := algebraMap K F κ)
      (by rw [w.map_sub_swap, h1]; exact hk)
    rwa [h1] at this
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  have transition_matrix_existence : algebraMap K F κ ≠ 0 := by
    intro h
    rw [h, map_zero] at hK
    exact zero_ne_one hK
  refine ⟨κ⁻¹, ?_⟩
  have e : x⁻¹ - algebraMap K F κ⁻¹ =
      (algebraMap K F κ - x) * x⁻¹ * (algebraMap K F κ)⁻¹ := by
    rw [map_inv₀]
    field_simp
  rw [e, map_mul, map_mul, map_inv₀, map_inv₀, h1, hK, inv_one, mul_one, mul_one,
    w.map_sub_swap]
  exact hk

theorem max_valuation_of_four_tuple {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    norm_sup w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ _)

theorem ratio_close_to_K_via_max_valuation {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (c : Fin 4 → F) (kernel_nonzero_3 : ∀ i, c i ≠ 0) (h3 : w (c 3) = norm_sup w c)
    (hR : ∀ j, ∃ κ : K, w (c j / c 3 - algebraMap K F κ) < 1) :
    ∀ i j, w (c i) = norm_sup w c → ∃ κ : K, w (c j / c i - algebraMap K F κ) < 1 := by
  have hn : norm_sup w c ≠ 0 := by
    rw [← h3]
    exact (Valuation.ne_zero_iff _).mpr (kernel_nonzero_3 3)
  have hle : ∀ j, w (c j / c 3) ≤ 1 := fun j => by
    rw [map_div₀, h3, div_le_one₀ (zero_lt_iff.mpr hn)]
    exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ j)
  intro i j hi
  have hi1 : w (c i / c 3) = 1 := by rw [map_div₀, hi, h3, div_self hn]
  have e : c j / c i = c j / c 3 * (c i / c 3)⁻¹ := by
    have := kernel_nonzero_3 i
    have := kernel_nonzero_3 3
    field_simp
  rw [e]
  apply residue_closed_under_multiplication w (hR j) (residue_closed_under_inverse w (hR i) hi1) (hle j)
  rw [map_inv₀, hi1, inv_one]

theorem ratio_close_to_K_under_permutation {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (a c : Fin 4 → F)
    (hac : ∀ k, ∃ (k' : Fin 4) (u : K), w (algebraMap K F u) = 1 ∧ a k = algebraMap K F u * c k')
    (hca : ∀ k', ∃ k, w (c k') = w (a k))
    (hc : ∀ i j, w (c i) = norm_sup w c → ∃ κ : K, w (c j / c i - algebraMap K F κ) < 1) :
    ∀ i j, w (a i) = norm_sup w a → ∃ κ : K, w (a j / a i - algebraMap K F κ) < 1 := by
  intro i j hi
  obtain ⟨i', u, hu, block_index_injection⟩ := hac i
  obtain ⟨j', u', hu', moment_generating_function⟩ := hac j
  have hci : w (c i') = w (a i) := by rw [block_index_injection, map_mul, hu, one_mul]
  have htop : w (c i') = norm_sup w c := by
    apply le_antisymm (Finset.le_sup (f := fun k => w (c k)) (Finset.mem_univ i'))
    apply Finset.sup_le
    intro k _
    obtain ⟨drop_first_var_aeval, transition_matrix_existence⟩ := hca k
    show w (c k) ≤ w (c i')
    rw [transition_matrix_existence, hci, hi]
    exact Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ drop_first_var_aeval)
  obtain ⟨κ, hk⟩ := hc i' j' htop
  refine ⟨u' / u * κ, ?_⟩
  have e : a j / a i - algebraMap K F (u' / u * κ) =
      algebraMap K F (u' / u) * (c j' / c i' - algebraMap K F κ) := by
    rw [block_index_injection, moment_generating_function, map_mul, map_div₀]
    ring
  rw [e, map_mul, map_div₀ (algebraMap K F), map_div₀ w, hu, hu', div_one, one_mul]
  exact hk

theorem valuation_preserving_index_swap {K F : Type} [Field K] [Field F] [Algebra K F]
    (w : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : w (algebraMap K F z) = 1) (norm_nonneg_z : z ≠ 0)
    (q : Fin 3 × Bool) :
    (∀ k, ∃ (k' : Fin 4) (u : K), w (algebraMap K F u) = 1 ∧
      a k = algebraMap K F u * permuted_b a (algebraMap K F z) q k') ∧
    ∀ k', ∃ k, w (permuted_b a (algebraMap K F z) q k') = w (a k) := by
  have h1 : w (algebraMap K F 1) = 1 := by simp
  have hi : w (algebraMap K F z⁻¹) = 1 := by rw [map_inv₀, map_inv₀, hz, inv_one]
  have zeta_nonneg : algebraMap K F z ≠ 0 := (map_ne_zero _).mpr norm_nonneg_z
  obtain ⟨i, s⟩ := q
  constructor
  · intro k
    fin_cases i <;> cases s <;> fin_cases k <;>
      first
      | (refine ⟨0, 1, h1, ?_⟩; simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]; done)
      | (refine ⟨1, 1, h1, ?_⟩; simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]; done)
      | (refine ⟨2, 1, h1, ?_⟩; simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]; done)
      | (refine ⟨3, 1, h1, ?_⟩; simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]; done)
      | (refine ⟨1, z⁻¹, hi, ?_⟩; simp [permuted_b, conditional_swap, flat_case_split, swap_last_two, zeta_nonneg]; done)
      | (refine ⟨3, z⁻¹, hi, ?_⟩; simp [permuted_b, conditional_swap, flat_case_split, swap_last_two, zeta_nonneg]; done)
  · intro k
    fin_cases i <;> cases s <;> fin_cases k <;>
      first
      | (refine ⟨0, ?_⟩; simp [permuted_b, conditional_swap, flat_case_split, swap_last_two, hz]; done)
      | (refine ⟨1, ?_⟩; simp [permuted_b, conditional_swap, flat_case_split, swap_last_two, hz]; done)
      | (refine ⟨2, ?_⟩; simp [permuted_b, conditional_swap, flat_case_split, swap_last_two, hz]; done)
      | (refine ⟨3, ?_⟩; simp [permuted_b, conditional_swap, flat_case_split, swap_last_two, hz]; done)

theorem derivation_difference_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hc : sub_equiv_inductive D c) (h2 : (2 : F) ≠ 0) :
    definition_value_group_decomposition_and_root_selection_3 D c - definition_value_group_decomposition_and_root_selection_2 D c = 2 * def_valuation_family_main_theorem_2 D c := by
  have h0 := hc.ne 0
  have h1 := hc.ne 1
  have h3 := hc.ne 3
  have z_sub_x_ne_zero : (8 : F) ≠ 0 := by
    rw [show (8 : F) = 2 * 2 * 2 by norm_num]
    exact mul_ne_zero (mul_ne_zero h2 h2) h2
  have hE : c 0 ^ 8 + c 3 ^ 8 - c 1 ^ 8 - c 2 ^ 8 = 0 := by rw [hc.eq]; ring
  have hS : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) = 0 := by
    have h := congrArg D hc.eq
    simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.reduceSub,
      Nat.cast_ofNat] at h
    apply mul_left_cancel₀ z_sub_x_ne_zero
    linear_combination h
  have key : definition_value_group_decomposition_and_root_selection_3 D c - definition_value_group_decomposition_and_root_selection_2 D c - 2 * def_valuation_family_main_theorem_2 D c =
      lam D c / (c 1 ^ 4 * c 3 ^ 5) * (D (c 3) * (c 0 ^ 8 + c 3 ^ 8 - c 1 ^ 8 - c 2 ^ 8) -
        c 3 * (c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) - c 1 ^ 7 * D (c 1) -
          c 2 ^ 7 * D (c 2))) := by
    have h2' := hc.ne 2
    unfold definition_value_group_decomposition_and_root_selection_3 definition_value_group_decomposition_and_root_selection_2 def_valuation_family_main_theorem_2 diff_eighth_powers lam pairwise_wronskian
    field_simp
    ring
  rw [hE, hS] at key
  linear_combination key

theorem main_negation_under_height_bounds (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice) (h_cond_2 : choice_nonvanishing) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (morphism_evaluation_at_points : exists_transformed_bound D S.base_valuation S.δ0 (flat_case_split (algebraMap K F z) i a) X)
    (hF : ¬ normalization_structure D S.base_valuation S.δ0 (flat_case_split (algebraMap K F z) i a) X) (s : Bool)
    (hR : def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) (i, s)))
    (h2 : def_valuation_family_main_theorem_10 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : conditional_bound_or_sup D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) (i, s)) ≤ S.base_valuation 2 * X)
    (hA : (cross_pair_norm D S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) * pair_sup D S.base_valuation (permuted_b a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2) (hB : term_ajacic S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) < term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) ^ 8 ∧ S.base_valuation (def_valuation_family_main_theorem_3 D S.δ0 (permuted_b a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : term_hjnnub D S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) = X ^ 2) (h_intro_hypothesis : term_ajacic S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) ≤ S.base_valuation 4 * term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) ^ 8)
    (hS0 : S.base_valuation (def_valuation_family_main_theorem_2 D (permuted_b a (algebraMap K F z) (i, s))) = X)
    (hreg : ∀ d, S.w d (def_valuation_family_main_theorem_2 D (permuted_b a (algebraMap K F z) (i, s))) ≤ X ∧
      S.w d (definition_value_group_decomposition_and_root_selection_2 D (permuted_b a (algebraMap K F z) (i, s))) ≤ S.base_valuation 2 * X ∧
      S.w d (definition_value_group_decomposition_and_root_selection_3 D (permuted_b a (algebraMap K F z) (i, s))) ≤ S.base_valuation 2 * X ∧
      (term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) (i, s)) < 1 → S.w d (definition_value_group_decomposition_and_root_selection_2 D (permuted_b a (algebraMap K F z) (i, s))) < S.base_valuation 2 * X) ∧
      (term_qmmesj (S.w d) (swap_last_two (permuted_b a (algebraMap K F z) (i, s))) < 1 →
        S.w d (definition_value_group_decomposition_and_root_selection_3 D (permuted_b a (algebraMap K F z) (i, s))) < S.base_valuation 2 * X)) :
    ¬ row_op_closed_property S a := by
  set c := permuted_b a (algebraMap K F z) (i, s) with hc
  have exists_lift_with_decomposition : S.base_valuation 2 < 1 := by exact_mod_cast S.small
  have z_upper_bound : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have eval2_homogeneous_scaling_compatible_embedding_lifting : sub_equiv_inductive D c := (h_module_ext K F D S.base_valuation S.δ0 a _ exists_lift_with_decomposition S.alpha_idempotent_on_projection z_upper_bound hs (i, s)).1
  have kernel_nonzero_3 := eval2_homogeneous_scaling_compatible_embedding_lifting.ne
  have h_pow_le_pow_6 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero _).mpr two_ne_zero
  have norm_nonneg_z : z ≠ 0 := by
    rintro rfl
    norm_num at hz
  have hζ1 : S.base_valuation (algebraMap K F z) = 1 := by
    have z_sub_x_ne_zero : S.base_valuation (algebraMap K F z) ^ 8 = 1 := by
      rw [← map_pow, z_upper_bound, Valuation.map_neg, map_one]
    rcases lt_trichotomy (S.base_valuation (algebraMap K F z)) 1 with h | h | h
    · exact absurd z_sub_x_ne_zero (ne_of_lt (pow_lt_one₀ zero_le' h (by norm_num)))
    · exact h
    · exact absurd z_sub_x_ne_zero (ne_of_gt (one_lt_pow₀ h (by norm_num)))
  suffices hP : ∀ i j, S.base_valuation (c i) = norm_sup S.base_valuation c →
      ∃ κ : K, S.base_valuation (c j / c i - algebraMap K F κ) < 1 by
    obtain ⟨hac, hca⟩ := valuation_preserving_index_swap S.base_valuation a z hζ1 norm_nonneg_z (i, s)
    have hPa := ratio_close_to_K_under_permutation S.base_valuation a c hac hca hP
    rintro ⟨i0, ring_int_embedding, kernel_preservation_bounded_height_polynomials_and_eigenform_exi, hno⟩
    obtain ⟨κ, hk⟩ := hPa i0 ring_int_embedding kernel_preservation_bounded_height_polynomials_and_eigenform_exi
    exact hno κ hk
  have boolean_component_weight : ∀ k, S.base_valuation (c k) ≠ 0 := fun k => (Valuation.ne_zero_iff _).mpr (kernel_nonzero_3 k)
  have hnA := max_valuation_of_four_tuple S.base_valuation c
  have hnpos : 0 < norm_sup S.base_valuation c := by
    rw [hnA]
    exact lt_of_lt_of_le (zero_lt_iff.mpr (boolean_component_weight 3)) (le_trans (le_max_right _ _) (le_max_right _ _))
  have quadratic_form_real_part_nonnegativity : norm_sup S.base_valuation c ≠ 0 := ne_of_gt hnpos
  have heq : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * eval2_homogeneous_scaling_compatible_embedding_lifting.eq
  have hb01 : S.base_valuation (c 0 ^ 8 - c 1 ^ 8) ≤ max (S.base_valuation (c 0)) (S.base_valuation (c 1)) ^ 8 := by
    apply S.base_valuation.map_sub_le <;> rw [map_pow] <;>
      exact pow_le_pow_left₀ zero_le' (by simp) 8
  by_cases hem : term_qmmesj S.base_valuation c < 1
  · have height_zero_one_bound : max (S.base_valuation (c 0)) (S.base_valuation (c 1)) < norm_sup S.base_valuation c := (div_lt_one₀ hnpos).mp hem
    have h23 : max (S.base_valuation (c 2)) (S.base_valuation (c 3)) = norm_sup S.base_valuation c := by
      rw [hnA] at height_zero_one_bound ⊢
      rcases le_total (max (S.base_valuation (c 0)) (S.base_valuation (c 1))) (max (S.base_valuation (c 2)) (S.base_valuation (c 3))) with
        h | h
      · rw [max_eq_right h]
      · rw [max_eq_left h] at height_zero_one_bound
        exact absurd height_zero_one_bound (lt_irrefl _)
    have h_delta_lt_2 : S.base_valuation (c 2 ^ 8 - c 3 ^ 8) < max (S.base_valuation (c 2)) (S.base_valuation (c 3)) ^ 8 := by
      rw [heq, h23]
      exact lt_of_le_of_lt hb01 (pow_lt_pow_left₀ height_zero_one_bound zero_le' (by norm_num))
    have pow_sq_le_pow_cube := valuation_eighth_power_ratio_close S.base_valuation exists_lift_with_decomposition (kernel_nonzero_3 3) h_delta_lt_2
    have h_valuation_eq_5 := valuation_eq_of_ratio_close_to_one S.base_valuation (kernel_nonzero_3 3) pow_sq_le_pow_cube
    have h3 : S.base_valuation (c 3) = norm_sup S.base_valuation c := by rw [← h23, h_valuation_eq_5, max_self]
    apply ratio_close_to_K_via_max_valuation S.base_valuation c kernel_nonzero_3 h3
    intro j
    fin_cases j
    · refine ⟨0, ?_⟩
      show S.base_valuation (c 0 / c 3 - algebraMap K F 0) < 1
      rw [map_zero, sub_zero, map_div₀, h3, div_lt_one₀ hnpos]
      exact lt_of_le_of_lt (le_max_left _ _) height_zero_one_bound
    · refine ⟨0, ?_⟩
      show S.base_valuation (c 1 / c 3 - algebraMap K F 0) < 1
      rw [map_zero, sub_zero, map_div₀, h3, div_lt_one₀ hnpos]
      exact lt_of_le_of_lt (le_max_right _ _) height_zero_one_bound
    · refine ⟨1, ?_⟩
      show S.base_valuation (c 2 / c 3 - algebraMap K F 1) < 1
      rw [map_one]
      exact pow_sq_le_pow_cube
    · refine ⟨1, ?_⟩
      show S.base_valuation (c 3 / c 3 - algebraMap K F 1) < 1
      rw [div_self (kernel_nonzero_3 3), map_one, sub_self, map_zero]
      exact zero_lt_one
  · have hR' := hR
    unfold def_valuation_family_main_theorem_9 at hR'
    rw [if_neg hem] at hR'
    obtain ⟨h_def_eq_one, hnb, -, -⟩ := hR'
    have height_zero_one_bound : max (S.base_valuation (c 0)) (S.base_valuation (c 1)) = norm_sup S.base_valuation c := by
      have hle : max (S.base_valuation (c 0)) (S.base_valuation (c 1)) ≤ norm_sup S.base_valuation c := by
        rw [hnA]
        exact le_max_left _ _
      exact le_antisymm hle (not_lt.mp fun h => hem ((div_lt_one₀ hnpos).mpr h))
    have hA : norm_sup S.base_valuation (swap_last_two c) = norm_sup S.base_valuation c := by
      rw [max_valuation_of_four_tuple, max_valuation_of_four_tuple]
      exact max_comm _ _
    have h23 : max (S.base_valuation (c 2)) (S.base_valuation (c 3)) = norm_sup S.base_valuation c := by
      unfold term_qmmesj at h_def_eq_one
      rw [hA, div_eq_one_iff_eq quadratic_form_real_part_nonnegativity] at h_def_eq_one
      exact h_def_eq_one
    have hb : S.base_valuation (c 0 ^ 8 - c 1 ^ 8) < norm_sup S.base_valuation c ^ 8 := by
      unfold term_ajacic diff_eighth_powers at hnb
      rwa [div_lt_one₀ (pow_pos hnpos 8)] at hnb
    have h_r_in_interval := valuation_eighth_power_ratio_close S.base_valuation exists_lift_with_decomposition (kernel_nonzero_3 1) (by rw [height_zero_one_bound]; exact hb)
    have pow_sq_le_pow_cube := valuation_eighth_power_ratio_close S.base_valuation exists_lift_with_decomposition (kernel_nonzero_3 3) (by rw [h23, heq]; exact hb)
    have delta_index_eq_4 := valuation_eq_of_ratio_close_to_one S.base_valuation (kernel_nonzero_3 1) h_r_in_interval
    have h_valuation_eq_5 := valuation_eq_of_ratio_close_to_one S.base_valuation (kernel_nonzero_3 3) pow_sq_le_pow_cube
    have h1 : S.base_valuation (c 1) = norm_sup S.base_valuation c := by rw [← height_zero_one_bound, delta_index_eq_4, max_self]
    have h3 : S.base_valuation (c 3) = norm_sup S.base_valuation c := by rw [← h23, h_valuation_eq_5, max_self]
    have hg1 : S.base_valuation (c 1 / c 3) = 1 := by rw [map_div₀, h1, h3, div_self quadratic_form_real_part_nonnegativity]
    by_cases h_main_bound_2 : ∃ κ : K, S.base_valuation (c 1 / c 3 - algebraMap K F κ) < 1
    · apply ratio_close_to_K_via_max_valuation S.base_valuation c kernel_nonzero_3 h3
      intro j
      fin_cases j
      · show ∃ κ : K, S.base_valuation (c 0 / c 3 - algebraMap K F κ) < 1
        have e : c 0 / c 3 = c 0 / c 1 * (c 1 / c 3) := by
          have := kernel_nonzero_3 1
          have := kernel_nonzero_3 3
          field_simp
        rw [e]
        refine residue_closed_under_multiplication S.base_valuation ⟨1, by rw [map_one]; exact h_r_in_interval⟩ h_main_bound_2 ?_ hg1.le
        rw [map_div₀, delta_index_eq_4, div_self (boolean_component_weight 1)]
      · exact h_main_bound_2
      · refine ⟨1, ?_⟩
        show S.base_valuation (c 2 / c 3 - algebraMap K F 1) < 1
        rw [map_one]
        exact pow_sq_le_pow_cube
      · refine ⟨1, ?_⟩
        show S.base_valuation (c 3 / c 3 - algebraMap K F 1) < 1
        rw [div_self (kernel_nonzero_3 3), map_one, sub_self, map_zero]
        exact zero_lt_one
    · exfalso
      have h_map_degree : ¬ ∃ κ : K, S.base_valuation (c 3 / c 1 - algebraMap K F κ) < 1 := by
        intro h
        apply h_main_bound_2
        have := residue_closed_under_inverse S.base_valuation h (by rw [map_div₀, h1, h3, div_self quadratic_form_real_part_nonnegativity])
        rwa [inv_div] at this
      obtain ⟨d1, moller_column_decomposition⟩ : ∃ d, 1 < S.w d (c 1 / c 3) := by
        by_contra hn
        push_neg at hn
        exact h_main_bound_2 (S.regular _ hn)
      obtain ⟨d2, modular_difference_expression_derivative⟩ : ∃ d, 1 < S.w d (c 3 / c 1) := by
        by_contra hn
        push_neg at hn
        exact h_map_degree (S.regular _ hn)
      have hpos : ∀ d k, 0 < S.w d (c k) := fun d k =>
        zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (kernel_nonzero_3 k))
      have pair_neq_f1 : ∀ d, S.w d (c 0) = S.w d (c 1) := fun d =>
        valuation_eq_of_ratio_close_to_one (S.w d) (kernel_nonzero_3 1) (valuation_lt_one_implies_height_lt_one S h_r_in_interval d)
      have divisibility_claim : ∀ d, S.w d (c 2) = S.w d (c 3) := fun d =>
        valuation_eq_of_ratio_close_to_one (S.w d) (kernel_nonzero_3 3) (valuation_lt_one_implies_height_lt_one S pow_sq_le_pow_cube d)
      have l1 : S.w d1 (c 3) < S.w d1 (c 1) := by
        rwa [map_div₀, one_lt_div₀ (hpos d1 3)] at moller_column_decomposition
      have height_2_decomposition : S.w d2 (c 1) < S.w d2 (c 3) := by
        rwa [map_div₀, one_lt_div₀ (hpos d2 1)] at modular_difference_expression_derivative
      have weight_inequality_2 : term_qmmesj (S.w d2) c < 1 := by
        have h_trdeg_mono : S.w d2 (c 3) ≤ norm_sup (S.w d2) c :=
          Finset.le_sup (f := fun k => S.w d2 (c k)) (Finset.mem_univ 3)
        unfold term_qmmesj
        rw [div_lt_one₀ (lt_of_lt_of_le (hpos d2 3) h_trdeg_mono), pair_neq_f1, max_self]
        exact lt_of_lt_of_le height_2_decomposition h_trdeg_mono
      have h_eventually_neg_one : term_qmmesj (S.w d1) (swap_last_two c) < 1 := by
        have padic_val_bound : S.w d1 (c 1) ≤ norm_sup (S.w d1) (swap_last_two c) :=
          Finset.le_sup (f := fun k => S.w d1 (swap_last_two c k)) (Finset.mem_univ 3)
        unfold term_qmmesj
        rw [div_lt_one₀ (lt_of_lt_of_le (hpos d1 1) padic_val_bound)]
        show max (S.w d1 (c 2)) (S.w d1 (c 3)) < norm_sup (S.w d1) (swap_last_two c)
        rw [divisibility_claim, max_self]
        exact lt_of_lt_of_le l1 padic_val_bound
      have hB : S.base_valuation 2 * X ≠ 0 := mul_ne_zero ((Valuation.ne_zero_iff _).mpr h_pow_le_pow_6) ht.1.1
      have h_lt_pair : valuation_int_part (S.base_valuation 2 * X) = 0 := by
        rw [secondary_invariant_multiplicative ((Valuation.ne_zero_iff _).mpr h_pow_le_pow_6) ht.1.1, S.valuation_int_zero, ht.1.2.1]
        rfl
      have h_pow_le_7 := strict_height_bound_from_valuation S (definition_value_group_decomposition_and_root_selection_2 D c) hB h_lt_pair (fun d => (hreg d).2.1) d2
        ((hreg d2).2.2.2.1 weight_inequality_2)
      have h_cost_bound_3 := strict_height_bound_from_valuation S (definition_value_group_decomposition_and_root_selection_3 D c) hB h_lt_pair (fun d => (hreg d).2.2.1) d1
        ((hreg d1).2.2.2.2 h_eventually_neg_one)
      have hlt : S.base_valuation (2 * def_valuation_family_main_theorem_2 D c) < S.base_valuation 2 * X := by
        rw [← derivation_difference_identity D c eval2_homogeneous_scaling_compatible_embedding_lifting h_pow_le_pow_6]
        exact S.base_valuation.map_sub_lt h_cost_bound_3 h_pow_le_7
      rw [map_mul, hS0] at hlt
      exact lt_irrefl _ hlt

def valuation_to_lex_embedding : Γ →*₀ Γ :=
  WithZero.map' (AddMonoidHom.toMultiplicative
    { toFun := fun x => toLex ((ofLex x).1, (0 : ℤ))
      map_zero' := rfl
      map_add' := fun _ _ => rfl })

theorem valuation_to_lex_embedding_monotone : Monotone valuation_to_lex_embedding := by
  apply WithZero.map'_mono
  intro x y h
  rw [AddMonoidHom.toMultiplicative_apply_apply, AddMonoidHom.toMultiplicative_apply_apply,
    Multiplicative.ofAdd_le]
  have h1 := Prod.Lex.monotone_fst _ _ (Multiplicative.toAdd_le.mpr h)
  show toLex (_, (0 : ℤ)) ≤ toLex (_, (0 : ℤ))
  rw [Prod.Lex.toLex_le_toLex]
  rcases lt_or_eq_of_le h1 with h2 | h2
  · exact Or.inl h2
  · exact Or.inr ⟨h2, le_refl _⟩

theorem valuation_to_lex_embedding_nonzero_formula {γ : Γ} (h : γ ≠ 0) :
    valuation_to_lex_embedding γ =
      ((Multiplicative.ofAdd (toLex (log_cubed_bound γ, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  conv_lhs => rw [gamma_decomposition_via_lex h]
  unfold valuation_to_lex_embedding
  rw [WithZero.map'_coe, AddMonoidHom.toMultiplicative_apply_apply]
  rfl

theorem valuation_to_lex_embedding_fix {γ : Γ} (h : valuation_int_part γ = 0) : valuation_to_lex_embedding γ = γ := by
  by_cases h0 : γ = 0
  · rw [h0, map_zero]
  rw [valuation_to_lex_embedding_nonzero_formula h0]
  conv_rhs => rw [gamma_decomposition_via_lex h0, h, neg_zero]

theorem embedding_commutes_with_weighted_valuation {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (g : F) :
    valuation_to_lex_embedding (S.w d g) = S.base_valuation g := by
  by_cases hg : g = 0
  · rw [hg, map_zero, map_zero, map_zero]
  have h1 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have h0 : S.base_valuation g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  rw [valuation_to_lex_embedding_nonzero_formula h1, S.size d g]
  conv_rhs => rw [gamma_decomposition_via_lex h0, S.valuation_int_zero g, neg_zero]

theorem embedding_commutes_with_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (b : Fin 4 → F) :
    valuation_to_lex_embedding (norm_sup (S.w d) b) = norm_sup S.base_valuation b := by
  unfold norm_sup
  rw [Finset.apply_sup_eq_sup_comp_of_linearOrder _ valuation_to_lex_embedding_monotone (map_zero _)]
  simp only [Function.comp_def, embedding_commutes_with_weighted_valuation]

theorem embedding_commutes_with {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (b : Fin 4 → F) :
    valuation_to_lex_embedding (term_ajacic (S.w d) b) = term_ajacic S.base_valuation b := by
  unfold term_ajacic
  rw [map_div₀, map_pow, embedding_commutes_with_weighted_valuation, embedding_commutes_with_2]

theorem embedding_commutes_with_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (b : Fin 4 → F) :
    valuation_to_lex_embedding (min_pair_ratio (S.w d) b) = min_pair_ratio S.base_valuation b := by
  unfold min_pair_ratio
  rw [map_div₀, valuation_to_lex_embedding_monotone.map_min, valuation_to_lex_embedding_monotone.map_max,
    valuation_to_lex_embedding_monotone.map_max, embedding_commutes_with_weighted_valuation, embedding_commutes_with_weighted_valuation, embedding_commutes_with_weighted_valuation,
    embedding_commutes_with_weighted_valuation, embedding_commutes_with_2]

theorem derivation_delta_difference_formula {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ δ' : F → F) (φ : F) (b : Fin 4 → F) (h1 : b 1 ≠ 0) (h3 : b 3 ≠ 0)
    (hb : diff_eighth_powers b ≠ 0) (h2 : (2 : F) ≠ 0) :
    def_valuation_family_main_theorem_3 D δ' b - def_valuation_family_main_theorem_3 D δ b =
      def_valuation_family_main_theorem_2 D b * ((δ' (diff_eighth_powers b / b 3 ^ 8) - δ (diff_eighth_powers b / b 3 ^ 8) - φ * D (diff_eighth_powers b / b 3 ^ 8)) /
        (diff_eighth_powers b / b 3 ^ 8)) -
      (δ' (b 1 / b 3) - δ (b 1 / b 3) - φ * D (b 1 / b 3)) / (b 1 / b 3) *
        (diff_eighth_powers b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4) * (D (diff_eighth_powers b / b 3 ^ 8) / (diff_eighth_powers b / b 3 ^ 8))) := by
  unfold def_valuation_family_main_theorem_3 symbol def_valuation_family_main_theorem_2 lam pairwise_wronskian
  rw [Derivation.leibniz_div D (b 1) (b 3)]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem invariant_under_swap_value_group_decomposition_and_root_selection {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (hb : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (s : Bool) : def_valuation_family_main_theorem_2 D (conditional_swap s b) = def_valuation_family_main_theorem_2 D b := by
  cases s
  · simp [conditional_swap]
  · show def_valuation_family_main_theorem_2 D (swap_last_two b) = def_valuation_family_main_theorem_2 D b
    unfold def_valuation_family_main_theorem_2 lam diff_eighth_powers pairwise_wronskian swap_last_two
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    have e : b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8 := by linear_combination (-1 : F) * hb
    rw [e]
    ring

theorem delta_independence_of_height {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (b : Fin 4 → F) (X : Γ)
    (h_solution_exists : sub_equiv_inductive D b) (h_9 : (2 : F) ≠ 0) (h_and_x4_coprime : S.base_valuation (def_valuation_family_main_theorem_2 D b) = X)
    (hT : S.base_valuation 2 * S.base_valuation (diff_eighth_powers b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4) *
      (D (diff_eighth_powers b / b 3 ^ 8) / (diff_eighth_powers b / b 3 ^ 8))) < X)
    (hX : S.base_valuation (def_valuation_family_main_theorem_3 D (S.δ d) b) = X) : S.base_valuation (def_valuation_family_main_theorem_3 D S.δ0 b) = X := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have hbe : diff_eighth_powers b ≠ 0 := sub_ne_zero.mpr h_solution_exists.off.1
  have hd := derivation_delta_difference_formula D S.δ0 (S.δ d) φ b (h_solution_exists.ne 1) (h_solution_exists.ne 3) hbe h_9
  have h_log_height_nonneg_3 : 0 < X := lt_of_le_of_lt zero_le hT
  have hg : S.base_valuation (diff_eighth_powers b / b 3 ^ 8) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (div_ne_zero hbe (pow_ne_zero _ (h_solution_exists.ne 3)))
  have hh : S.base_valuation (b 1 / b 3) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (div_ne_zero (h_solution_exists.ne 1) (h_solution_exists.ne 3))
  have e1 := div_le_of_le_mul₀ zero_le zero_le (hφ (diff_eighth_powers b / b 3 ^ 8))
  have e2 := div_le_of_le_mul₀ zero_le zero_le (hφ (b 1 / b 3))
  simp only [Nat.cast_ofNat] at e1 e2
  have t1 : S.base_valuation (def_valuation_family_main_theorem_2 D b * ((S.δ d (diff_eighth_powers b / b 3 ^ 8) - S.δ0 (diff_eighth_powers b / b 3 ^ 8) -
      φ * D (diff_eighth_powers b / b 3 ^ 8)) / (diff_eighth_powers b / b 3 ^ 8))) < X := by
    rw [map_mul, map_div₀, h_and_x4_coprime]
    calc X * (S.base_valuation (S.δ d (diff_eighth_powers b / b 3 ^ 8) - S.δ0 (diff_eighth_powers b / b 3 ^ 8) - φ * D (diff_eighth_powers b / b 3 ^ 8)) /
          S.base_valuation (diff_eighth_powers b / b 3 ^ 8)) ≤ X * S.base_valuation 2 := by gcongr
      _ < X := mul_lt_of_lt_one_right h_log_height_nonneg_3 S.small
  have t2 : S.base_valuation ((S.δ d (b 1 / b 3) - S.δ0 (b 1 / b 3) - φ * D (b 1 / b 3)) / (b 1 / b 3) *
      (diff_eighth_powers b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4) * (D (diff_eighth_powers b / b 3 ^ 8) / (diff_eighth_powers b / b 3 ^ 8)))) < X := by
    rw [map_mul, map_div₀]
    refine lt_of_le_of_lt ?_ hT
    gcongr
  have hdiff : S.base_valuation (def_valuation_family_main_theorem_3 D (S.δ d) b - def_valuation_family_main_theorem_3 D S.δ0 b) < X := by
    rw [hd]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt t1 t2)
  have := S.base_valuation.map_sub_eq_of_lt_left (x := def_valuation_family_main_theorem_3 D (S.δ d) b)
    (y := def_valuation_family_main_theorem_3 D (S.δ d) b - def_valuation_family_main_theorem_3 D S.δ0 b) (by rw [hX]; exact hdiff)
  rwa [sub_sub_cancel, hX] at this

namespace valuation_equality_and_delta_bounds

theorem is_max_of_valuations_valuation_equality_and_delta_bounds {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    norm_sup w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp [le_max_iff]
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ _)

theorem valuation_of_eighth_power_difference {F : Type} [Field F] (w : Valuation F Γ) (x y : F)
    (h : w x ≠ w y) : w (x ^ 8 - y ^ 8) = max (w x) (w y) ^ 8 := by
  rcases lt_or_gt_of_ne h with h | h
  · have z_sub_x_ne_zero : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ z_sub_x_ne_zero, map_pow, max_eq_right h.le]
  · have z_sub_x_ne_zero : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ z_sub_x_ne_zero, map_pow, max_eq_left h.le]

theorem valuation_equality_under_bound_valuation_equality_and_delta_bounds {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : sub_equiv_inductive D c)
    (hB : term_ajacic w c < term_qmmesj w c ^ 8) (hR : def_valuation_family_main_theorem_9 D w δ c) :
    w (c 0) = w (c 1) ∧ w (c 3) = norm_sup w c := by
  have hnA := is_max_of_valuations_valuation_equality_and_delta_bounds w c
  have h0 : w (c 0) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hs.ne 0)
  have h_height_bound_9 : w (c 0) ≤ norm_sup w c := by rw [hnA]; exact le_max_of_le_left (le_max_left _ _)
  have norm_nonzero_3 : norm_sup w c ≠ 0 := (lt_of_lt_of_le (zero_lt_iff.mpr h0) h_height_bound_9).ne'
  have hM : max (w (c 0)) (w (c 1)) ≤ norm_sup w c := by rw [hnA]; exact le_max_left _ _
  have hbe : w (diff_eighth_powers c) < max (w (c 0)) (w (c 1)) ^ 8 := by
    by_contra hc
    replace hc := not_lt.mp hc
    refine absurd hB (not_lt.mpr ?_)
    simp only [term_ajacic, term_qmmesj, div_eq_mul_inv, mul_pow, inv_pow]
    exact mul_le_mul_left hc _
  have index_conv_eq : w (diff_eighth_powers c) < norm_sup w c ^ 8 :=
    lt_of_lt_of_le hbe (pow_le_pow_left' hM 8)
  have h_log_sum_two_three : diff_eighth_powers c = c 2 ^ 8 - c 3 ^ 8 := by
    unfold diff_eighth_powers; linear_combination hs.eq
  refine ⟨?_, ?_⟩
  · by_contra h
    have := valuation_of_eighth_power_difference w (c 0) (c 1) h
    rw [← diff_eighth_powers] at this
    exact absurd hbe (by rw [this]; exact lt_irrefl _)
  ·
    have h23 : max (w (c 2)) (w (c 3)) = norm_sup w c := by
      unfold def_valuation_family_main_theorem_9 at hR
      split_ifs at hR with hem
      · have hlt : max (w (c 0)) (w (c 1)) < norm_sup w c := by
          by_contra hc
          replace hc := not_lt.mp hc
          refine absurd hem (not_lt.mpr ?_)
          unfold term_qmmesj
          rw [← div_self norm_nonzero_3]
          simp only [div_eq_mul_inv]
          exact mul_le_mul_left hc _
        rw [hnA] at hlt ⊢
        rcases le_total (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) with h | h
        · rw [max_eq_right h]
        · rw [max_eq_left h] at hlt; exact absurd hlt (lt_irrefl _)
      · have hx := hR.1
        have norm_sup_smooth_eq : norm_sup w (swap_last_two c) = norm_sup w c := by
          rw [is_max_of_valuations_valuation_equality_and_delta_bounds, hnA]; simp [swap_last_two, max_comm]
        unfold term_qmmesj at hx
        rw [norm_sup_smooth_eq, div_eq_one_iff_eq norm_nonzero_3] at hx
        simpa [swap_last_two] using hx
    by_contra h3
    have h_lt_norm_sup : w (c 3) < norm_sup w c := lt_of_le_of_ne (h23 ▸ le_max_right _ _) h3
    have h2 : w (c 2) = norm_sup w c := by
      rcases le_total (w (c 2)) (w (c 3)) with h | h
      · rw [max_eq_right h] at h23; exact absurd h23 h3
      · rwa [max_eq_left h] at h23
    have kernel_nonzero_3 : w (c 2) ≠ w (c 3) := by rw [h2]; exact h_lt_norm_sup.ne'
    have := valuation_of_eighth_power_difference w (c 2) (c 3) kernel_nonzero_3
    rw [← h_log_sum_two_three, h23] at this
    exact absurd index_conv_eq (by rw [this]; exact lt_irrefl _)

theorem algebraic_identity_for_tuple {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hs : sub_equiv_inductive D c) (h_9 : (2 : F) ≠ 0) :
    2 * (diff_eighth_powers c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (diff_eighth_powers c / c 3 ^ 8) / (diff_eighth_powers c / c 3 ^ 8))) =
      8 * (c 1 / c 3) * (pairwise_wronskian D c 1 0 / c 3 ^ 2) * (pairwise_wronskian D c 3 1 / c 3 ^ 2) * (c 0 / c 1) ^ 7 +
        2 ^ 4 * def_valuation_family_main_theorem_2 D c := by
  have h0 := hs.ne 0
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have hb : diff_eighth_powers c ≠ 0 := sub_ne_zero.mpr hs.off.1
  rw [Derivation.leibniz_div D (diff_eighth_powers c) (c 3 ^ 8)]
  unfold def_valuation_family_main_theorem_2 lam pairwise_wronskian diff_eighth_powers at *
  simp only [map_sub, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
  field_simp
  ring

theorem valuation_bound_from_inequalities {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (X : Γ) (hs : sub_equiv_inductive D c)
    (h2 : w 2 < 1) (hA : (cross_pair_norm D w c * pair_sup D w c) ^ 2 < X ^ 2) (height_zero_one_bound : w (c 0) = w (c 1))
    (h3 : w (c 3) = norm_sup w c) (h_and_x4_coprime : w (def_valuation_family_main_theorem_2 D c) = X) :
    w 2 * w (diff_eighth_powers c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (diff_eighth_powers c / c 3 ^ 8) / (diff_eighth_powers c / c 3 ^ 8))) < X := by
  have h_log_height_nonneg_3 : 0 < X := by
    have h := lt_of_le_of_lt zero_le hA
    exact zero_lt_iff.mpr (fun h0 => by simp [h0] at h)
  by_cases h_9 : (2 : F) = 0
  · rw [h_9, map_zero, zero_mul]
    exact h_log_height_nonneg_3
  have kernel_nonzero_3 : cross_pair_norm D w c * pair_sup D w c < X := by
    by_contra hc
    exact absurd hA (not_lt.mpr (pow_le_pow_left' (not_lt.mp hc) 2))
  have hN : w (c 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hs.ne 3)
  have h_dist_bound_3 : w (c 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hs.ne 1)
  rw [← map_mul, algebraic_identity_for_tuple D c hs h_9]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · refine lt_of_le_of_lt ?_ kernel_nonzero_3
    have opaque_ten_hypothesis_implication_chain : w 8 ≤ 1 := by
      rw [show (8 : F) = 2 ^ 3 by norm_num, map_pow]
      exact pow_le_one' h2.le 3
    have dot_product_expand : w (c 1 / c 3) ≤ 1 := by
      rw [map_div₀]
      refine (div_le_one₀ (zero_lt_iff.mpr hN)).mpr ?_
      rw [h3]
      exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 1)
    have root_of_unity_eq : w (c 0 / c 1) ^ 7 = 1 := by
      rw [map_div₀, height_zero_one_bound, div_self h_dist_bound_3, one_pow]
    have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant : w (pairwise_wronskian D c 1 0 / c 3 ^ 2) ≤ cross_pair_norm D w c := by
      unfold cross_pair_norm
      rw [map_div₀, map_pow, h3, show pairwise_wronskian D c 1 0 = -pairwise_wronskian D c 0 1 by unfold pairwise_wronskian; ring,
        Valuation.map_neg]
      simp only [div_eq_mul_inv]
      exact mul_le_mul' (le_max_left _ _) le_rfl
    have h_delta_pow_succ : w (pairwise_wronskian D c 3 1 / c 3 ^ 2) ≤ pair_sup D w c := by
      unfold pair_sup
      rw [map_div₀, map_pow, h3]
      simp only [div_eq_mul_inv]
      exact mul_le_mul'
        (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D c q.1 q.2))
          (Finset.mem_univ ((3 : Fin 4), (1 : Fin 4)))) le_rfl
    rw [map_mul, map_pow, root_of_unity_eq, mul_one, map_mul, map_mul, map_mul]
    calc w 8 * w (c 1 / c 3) * w (pairwise_wronskian D c 1 0 / c 3 ^ 2) * w (pairwise_wronskian D c 3 1 / c 3 ^ 2)
        ≤ 1 * 1 * cross_pair_norm D w c * pair_sup D w c := mul_le_mul' (mul_le_mul' (mul_le_mul' opaque_ten_hypothesis_implication_chain dot_product_expand) frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant) h_delta_pow_succ
      _ = cross_pair_norm D w c * pair_sup D w c := by rw [one_mul, one_mul]
  · rw [map_mul, h_and_x4_coprime, map_pow]
    exact mul_lt_of_lt_one_left h_log_height_nonneg_3 (pow_lt_one' h2 (by norm_num))

theorem delta_product_approximation_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : approximation_sequence 2 w δ) (u v : F) (hu : u ≠ 0) (boolean_component_weight : v ≠ 0) :
    w (δ (u * v) / (u * v) - δ u / u - δ v / v) ≤ w 2 := by
  have h := hap.mul u v
  simp only [Nat.cast_ofNat] at h
  have e : δ (u * v) / (u * v) - δ u / u - δ v / v =
      (δ (u * v) - u * δ v - v * δ u) / (u * v) := by
    field_simp
    ring
  rw [e, map_div₀, map_mul]
  exact div_le_of_le_mul₀ zero_le zero_le h

theorem delta_one_bound_valuation_equality_and_delta_bounds {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : approximation_sequence 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := delta_product_approximation_bound w δ hap 1 1 one_ne_zero one_ne_zero
  have e : δ (1 * 1) / (1 * 1) - δ 1 / 1 - δ 1 / 1 = -δ 1 := by
    simp only [mul_one, div_one, sub_self, zero_sub]
  rwa [e, Valuation.map_neg] at h

theorem delta_power_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : approximation_sequence 2 w δ) (y : F) (hy : y ≠ 0) (n : ℕ) :
    w (δ (y ^ n) / y ^ n - n * (δ y / y)) ≤ w 2 := by
  induction n with
  | zero => simpa using delta_one_bound_valuation_equality_and_delta_bounds w δ hap
  | succ n ih =>
    have h := delta_product_approximation_bound w δ hap (y ^ n) y (pow_ne_zero _ hy) hy
    have e : δ (y ^ (n + 1)) / y ^ (n + 1) - ((n + 1 : ℕ) : F) * (δ y / y) =
        (δ (y ^ n * y) / (y ^ n * y) - δ (y ^ n) / y ^ n - δ y / y) +
          (δ (y ^ n) / y ^ n - n * (δ y / y)) := by
      rw [← pow_succ]
      push_cast
      ring
    rw [e]
    exact le_trans (Valuation.map_add _ _ _) (max_le h ih)

theorem delta_quotient_and_inverse_bounds {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : approximation_sequence 2 w δ) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ (x / y ^ 8) / (x / y ^ 8) - δ x / x + 8 * (δ y / y)) ≤ w 2 ∧
      w (δ y⁻¹ / y⁻¹ + δ y / y) ≤ w 2 := by
  constructor
  · have h1 := delta_product_approximation_bound w δ hap (x / y ^ 8) (y ^ 8)
      (div_ne_zero hx (pow_ne_zero _ hy)) (pow_ne_zero _ hy)
    have h2 := delta_power_bound w δ hap y hy 8
    rw [div_mul_cancel₀ x (pow_ne_zero 8 hy)] at h1
    have e : δ (x / y ^ 8) / (x / y ^ 8) - δ x / x + 8 * (δ y / y) =
        -(δ x / x - δ (x / y ^ 8) / (x / y ^ 8) - δ (y ^ 8) / y ^ 8) -
          (δ (y ^ 8) / y ^ 8 - ((8 : ℕ) : F) * (δ y / y)) := by
      push_cast
      ring
    rw [e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ h2)
    rwa [Valuation.map_neg]
  · have h1 := delta_product_approximation_bound w δ hap y⁻¹ y (inv_ne_zero hy) hy
    rw [inv_mul_cancel₀ hy] at h1
    have h0 := delta_one_bound_valuation_equality_and_delta_bounds w δ hap
    have e : δ y⁻¹ / y⁻¹ + δ y / y = δ 1 / 1 - (δ 1 / 1 - δ y⁻¹ / y⁻¹ - δ y / y) := by ring
    rw [e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ h1)
    rwa [div_one]

theorem transformed_tuple_difference_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (hs : sub_equiv_inductive D c) (h2 : (2 : F) ≠ 0) :
    def_valuation_family_main_theorem_3 D δ (swap_last_two c) - def_valuation_family_main_theorem_3 D δ c =
      def_valuation_family_main_theorem_2 D c * (δ (diff_eighth_powers c / c 1 ^ 8) / (diff_eighth_powers c / c 1 ^ 8) - δ (diff_eighth_powers c / c 3 ^ 8) / (diff_eighth_powers c / c 3 ^ 8) +
        8 * (δ (c 1 / c 3) / (c 1 / c 3))) +
      (diff_eighth_powers c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (diff_eighth_powers c / c 3 ^ 8) / (diff_eighth_powers c / c 3 ^ 8)) -
        8 * def_valuation_family_main_theorem_2 D c) * (δ (c 3 / c 1) / (c 3 / c 1) + δ (c 1 / c 3) / (c 1 / c 3)) := by
  have e : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * hs.eq
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have hb : c 0 ^ 8 - c 1 ^ 8 ≠ 0 := sub_ne_zero.mpr hs.off.1
  unfold def_valuation_family_main_theorem_3 symbol def_valuation_family_main_theorem_2 lam pairwise_wronskian diff_eighth_powers swap_last_two
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [e, Derivation.leibniz_div D (c 1) (c 3), Derivation.leibniz_div D (c 3) (c 1),
    Derivation.leibniz_div D (c 0 ^ 8 - c 1 ^ 8) (c 1 ^ 8),
    Derivation.leibniz_div D (c 0 ^ 8 - c 1 ^ 8) (c 3 ^ 8),
    Derivation.leibniz_pow, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  field_simp
  ring

theorem transformed_tuple_valuation_bound_valuation_equality_and_delta_bounds {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (hs : sub_equiv_inductive D c) (h2 : w 2 < 1) (hap : approximation_sequence 2 w δ) (h_and_x4_coprime : w (def_valuation_family_main_theorem_2 D c) = X)
    (hT : w 2 * w (diff_eighth_powers c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
      (D (diff_eighth_powers c / c 3 ^ 8) / (diff_eighth_powers c / c 3 ^ 8))) < X) :
    w (def_valuation_family_main_theorem_3 D δ (swap_last_two c) - def_valuation_family_main_theorem_3 D δ c) < X := by
  have h_log_height_nonneg_3 : 0 < X := lt_of_le_of_lt zero_le hT
  have h_9 : (2 : F) ≠ 0 := by
    intro h0
    have e0 : def_valuation_family_main_theorem_2 D c = 0 := by unfold def_valuation_family_main_theorem_2; rw [h0]; simp
    rw [e0, map_zero] at h_and_x4_coprime
    rw [← h_and_x4_coprime] at h_log_height_nonneg_3
    exact lt_irrefl _ h_log_height_nonneg_3
  have hx : diff_eighth_powers c / c 3 ^ 8 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hs.off.1) (pow_ne_zero _ (hs.ne 3))
  have hy : c 1 / c 3 ≠ 0 := div_ne_zero (hs.ne 1) (hs.ne 3)
  obtain ⟨spectrum_map_comp, implication_chain⟩ := delta_quotient_and_inverse_bounds w δ hap _ _ hx hy
  have e1 : diff_eighth_powers c / c 3 ^ 8 / (c 1 / c 3) ^ 8 = diff_eighth_powers c / c 1 ^ 8 := by
    have := hs.ne 1
    have := hs.ne 3
    field_simp
  rw [e1] at spectrum_map_comp
  rw [inv_div] at implication_chain
  have z_sub_x_ne_zero : w 8 ≤ 1 := by
    have opaque_ten_hypothesis_implication_chain : (8 : F) = 2 ^ 3 := by norm_num
    rw [opaque_ten_hypothesis_implication_chain, map_pow]
    exact pow_le_one' h2.le 3
  rw [transformed_tuple_difference_identity D δ c hs h_9]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · rw [map_mul, h_and_x4_coprime]
    calc X * _ ≤ X * w 2 := by gcongr
      _ < X := mul_lt_of_lt_one_right h_log_height_nonneg_3 h2
  · rw [map_mul]
    have hm : w (diff_eighth_powers c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (diff_eighth_powers c / c 3 ^ 8) / (diff_eighth_powers c / c 3 ^ 8)) -
        8 * def_valuation_family_main_theorem_2 D c) ≤ max (w (diff_eighth_powers c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
          (D (diff_eighth_powers c / c 3 ^ 8) / (diff_eighth_powers c / c 3 ^ 8)))) (w (8 * def_valuation_family_main_theorem_2 D c)) := Valuation.map_sub _ _ _
    rcases le_total (w (diff_eighth_powers c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
        (D (diff_eighth_powers c / c 3 ^ 8) / (diff_eighth_powers c / c 3 ^ 8)))) (w (8 * def_valuation_family_main_theorem_2 D c)) with hle | hle
    · rw [max_eq_right hle] at hm
      calc _ ≤ w (8 * def_valuation_family_main_theorem_2 D c) * w 2 := by gcongr
        _ ≤ X * w 2 := by
          gcongr
          rw [map_mul, h_and_x4_coprime]
          exact mul_le_of_le_one_left' z_sub_x_ne_zero
        _ < X := mul_lt_of_lt_one_right h_log_height_nonneg_3 h2
    · rw [max_eq_left hle] at hm
      calc _ ≤ w (diff_eighth_powers c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
            (D (diff_eighth_powers c / c 3 ^ 8) / (diff_eighth_powers c / c 3 ^ 8))) * w 2 := by gcongr
        _ < X := by rw [mul_comm]; exact hT

theorem delta_preserves {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) : approximation_sequence 2 S.base_valuation (S.δ d) := by
  have hp := fun x => embedding_commutes_with_weighted_valuation S d x
  obtain ⟨bound_add_diophantine_approximation_bounds_7, hmul, hpr⟩ := S.ap d
  refine ⟨fun g h => ?_, fun g h => ?_, ?_⟩
  · have := valuation_to_lex_embedding_monotone (bound_add_diophantine_approximation_bounds_7 g h)
    rwa [map_mul, valuation_to_lex_embedding_monotone.map_max, hp, hp, hp, hp] at this
  · have := valuation_to_lex_embedding_monotone (hmul g h)
    rwa [map_mul, map_mul, hp, hp, hp, hp] at this
  · have := valuation_to_lex_embedding_monotone hpr
    rwa [map_mul, hp, hp] at this

end valuation_equality_and_delta_bounds


theorem valuation_equality_and_delta_bounds (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice) (h_cond_2 : choice_nonvanishing) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (morphism_evaluation_at_points : exists_transformed_bound D S.base_valuation S.δ0 (flat_case_split (algebraMap K F z) i a) X)
    (hF : ¬ normalization_structure D S.base_valuation S.δ0 (flat_case_split (algebraMap K F z) i a) X) (s : Bool)
    (hR : def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) (i, s)))
    (h2 : def_valuation_family_main_theorem_10 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : conditional_bound_or_sup D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) (i, s)) ≤ S.base_valuation 2 * X) :
    ∀ d, ¬ normalization_structure D (S.w d) (S.δ d) (flat_case_split (algebraMap K F z) i a) X := by
  intro d h_exists_f
  have bounded_integer_matrix_span := nondegeneracy_conditions_value_group_decomposition_and_root_selection morphism_evaluation_at_points hF
  rcases h_exists_f.2 with h | h
  · apply bounded_integer_matrix_span.1
    have := congrArg valuation_to_lex_embedding h
    rwa [embedding_commutes_with, map_pow, embedding_commutes_with_3] at this
  · have hX : S.base_valuation (def_valuation_family_main_theorem_3 D (S.δ d) (flat_case_split (algebraMap K F z) i a)) = X := by
      have := congrArg valuation_to_lex_embedding h
      rwa [embedding_commutes_with_weighted_valuation, valuation_to_lex_embedding_fix ht.1.2.1] at this
    have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
    have h_solution_exists : sub_equiv_inductive D (permuted_b a (algebraMap K F z) (i, s)) := (root_selection_and_uniqueness h_module_ext S a _ hz' hs d (i, s)).1
    have h_9 : (2 : F) ≠ 0 := by
      rw [← map_ofNat (algebraMap K F) 2]
      exact (map_ne_zero _).mpr two_ne_zero
    have aeval_homogeneous_scaling_span_integrality_transcendence : S.base_valuation 2 < 1 := by exact_mod_cast S.small
    have hA := valuation_eighth_power_bounds polynomial_evaluation_main_result h_module_ext h_cond_2 D S a z X hz hs ht i morphism_evaluation_at_points hF s hR h2 hN
    have hB := root_of_unity_valuation_pair_bound polynomial_evaluation_main_result h_module_ext h_cond_2 D S a z X hz hs ht i morphism_evaluation_at_points hF s hR h2 hN
    have hpos := equals_X_squared D S.base_valuation S.δ0 _ X h2 hA hB.1 hB.2
    have h_intro_hypothesis := upper_bound_3 polynomial_evaluation_main_result h_module_ext h_cond_2 D S a z X hz hs ht i morphism_evaluation_at_points hF s hR h2 hN hA hB hpos
    have hS0 := valuation_of_eq_X_extended polynomial_evaluation_main_result h_module_ext h_cond_2 D S a z X hz hs ht i morphism_evaluation_at_points hF s hR h2 hN hpos h_intro_hypothesis
    have hP := bounded_height_framework.valuation_family_main_theorem.value_group_decomposition_and_root_selection.valuation_equality_and_delta_bounds.valuation_equality_under_bound_valuation_equality_and_delta_bounds D S.base_valuation S.δ0 _ h_solution_exists hB.1 hR
    have hT := bounded_height_framework.valuation_family_main_theorem.value_group_decomposition_and_root_selection.valuation_equality_and_delta_bounds.valuation_bound_from_inequalities D S.base_valuation _ X h_solution_exists aeval_homogeneous_scaling_span_integrality_transcendence hA
      hP.1 hP.2 hS0
    have h_analytic_at_2 : S.base_valuation (def_valuation_family_main_theorem_3 D (S.δ d) (permuted_b a (algebraMap K F z) (i, s))) = X := by
      cases s
      · simpa [permuted_b, conditional_swap] using hX
      · have hE := bounded_height_framework.valuation_family_main_theorem.value_group_decomposition_and_root_selection.valuation_equality_and_delta_bounds.transformed_tuple_valuation_bound_valuation_equality_and_delta_bounds D S.base_valuation (S.δ d) _ X
          h_solution_exists aeval_homogeneous_scaling_span_integrality_transcendence (bounded_height_framework.valuation_family_main_theorem.value_group_decomposition_and_root_selection.valuation_equality_and_delta_bounds.delta_preserves S d) hS0 hT
        have hb : swap_last_two (permuted_b a (algebraMap K F z) (i, true)) = flat_case_split (algebraMap K F z) i a := by
          funext k; fin_cases k <;> simp [permuted_b, conditional_swap, swap_last_two]
        rw [hb] at hE
        have := S.base_valuation.map_sub_eq_of_lt_left (x := def_valuation_family_main_theorem_3 D (S.δ d) (flat_case_split (algebraMap K F z) i a))
          (y := def_valuation_family_main_theorem_3 D (S.δ d) (flat_case_split (algebraMap K F z) i a) -
            def_valuation_family_main_theorem_3 D (S.δ d) (permuted_b a (algebraMap K F z) (i, true))) (by rw [hX]; exact hE)
        rwa [sub_sub_cancel, hX] at this
    have h0 := delta_independence_of_height S d _ X h_solution_exists h_9 hS0 hT h_analytic_at_2
    have hlt := hB.2
    rw [h0] at hlt
    exact lt_irrefl _ hlt

theorem monotone_value_group_decomposition_and_root_selection {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : γ ≤ γ') :
    log_cubed_bound γ ≤ log_cubed_bound γ' := by
  have e : γ ≤ γ' ↔ toLex (log_cubed_bound γ, -valuation_int_part γ) ≤ toLex (log_cubed_bound γ', -valuation_int_part γ') := by
    conv_lhs => rw [gamma_decomposition_via_lex h, gamma_decomposition_via_lex h']
    rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  rcases Prod.Lex.toLex_le_toLex.mp (e.mp hl) with h1 | ⟨h2, -⟩
  · exact h1.le
  · exact h2.le

theorem strict_order_from {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : log_cubed_bound γ < log_cubed_bound γ') :
    γ < γ' := by
  rcases lt_or_ge γ γ' with h1 | h1
  · exact h1
  · exact absurd (monotone_value_group_decomposition_and_root_selection h' h h1) (not_le.mpr hl)

theorem unit_valuation_zero_value_group_decomposition_and_root_selection : log_cubed_bound (1 : Γ) = 0 ∧ valuation_int_part (1 : Γ) = 0 := by
  rw [← WithZero.coe_one]
  constructor <;> simp [log_cubed_bound, valuation_int_part] <;> rfl

theorem multiplicative_value_group_decomposition_and_root_selection {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : valuation_int_part (x * y) = valuation_int_part x + valuation_int_part y := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  have e : ∀ m : Multiplicative (ℝ ×ₗ ℤ), valuation_int_part (m : Γ) = -(ofLex (Multiplicative.toAdd m)).2 :=
    fun m => by simp [valuation_int_part]
  rw [e, e, e, toAdd_mul, ofLex_add, Prod.snd_add]
  ring

theorem power_rule_value_group_decomposition_and_root_selection {x : Γ} (hx : x ≠ 0) (n : ℕ) : valuation_int_part (x ^ n) = n * valuation_int_part x := by
  induction n with
  | zero => simp [unit_valuation_zero_value_group_decomposition_and_root_selection.2]
  | succ n ih =>
    rw [pow_succ, multiplicative_value_group_decomposition_and_root_selection (pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

theorem valuation_inv_neg_value_group_decomposition_and_root_selection {x : Γ} (hx : x ≠ 0) : valuation_int_part x⁻¹ = -valuation_int_part x := by
  have h := multiplicative_value_group_decomposition_and_root_selection hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, unit_valuation_zero_value_group_decomposition_and_root_selection.2] at h
  linarith

theorem valuation_lt_one_of_dir {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) {g : F} (hg : S.base_valuation g < 1) (d : S.Dir) :
    S.w d g < 1 := by
  by_cases permuted_u_nonzero : g = 0
  · rw [permuted_u_nonzero, map_zero]; exact zero_lt_one
  have h0 : S.base_valuation g ≠ 0 := (Valuation.ne_zero_iff _).mpr permuted_u_nonzero
  have hd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr permuted_u_nonzero
  have hl : log_cubed_bound (S.base_valuation g) < log_cubed_bound 1 := by
    rcases (monotone_value_group_decomposition_and_root_selection h0 one_ne_zero hg.le).lt_or_eq with h | h
    · exact h
    · exact absurd (gamma_injective_on_components h0 one_ne_zero h (by rw [S.valuation_int_zero, unit_valuation_zero_value_group_decomposition_and_root_selection.2])) hg.ne
  exact strict_order_from hd one_ne_zero (by rw [S.size]; exact hl)

theorem valuation_two_lt_one_implies_four_lt_one {F : Type} [Field F] (w : Valuation F Γ) (h : w 2 < 1) : w 4 < 1 := by
  have e : (4 : F) = 2 * 2 := by norm_num
  rw [e, map_mul]
  calc w 2 * w 2 ≤ w 2 * 1 := mul_le_mul_right h.le _
    _ = w 2 := mul_one _
    _ < 1 := h

theorem valuation_eighth_power_eq {F : Type} [Field F] (w : Valuation F Γ) (x y : F)
    (h : w (x ^ 8 - y ^ 8) < max (w x) (w y) ^ 8) : w x = w y := by
  by_contra kernel_nonzero_3
  rcases lt_or_gt_of_ne kernel_nonzero_3 with hlt | hlt
  · have z_sub_x_ne_zero : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hlt zero_le' (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right w z_sub_x_ne_zero, map_pow, max_eq_right hlt.le] at h
    exact lt_irrefl _ h
  · have z_sub_x_ne_zero : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hlt zero_le' (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left w z_sub_x_ne_zero, map_pow, max_eq_left hlt.le] at h
    exact lt_irrefl _ h

theorem norm_four_eq_max_valuation {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    norm_sup w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  unfold norm_sup
  apply le_antisymm
  · apply Finset.sup_le
    intro k _
    fin_cases k <;> simp
  · have l : ∀ k, w (c k) ≤ Finset.univ.sup fun k => w (c k) := fun k =>
      Finset.le_sup (f := fun k => w (c k)) (Finset.mem_univ k)
    exact max_le (max_le (l 0) (l 1)) (max_le (l 2) (l 3))

theorem norm_bound_equiv_max_bound {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hc : ∀ k, c k ≠ 0) :
    term_ajacic w c ≤ w 4 * term_qmmesj w c ^ 8 ↔ w (diff_eighth_powers c) ≤ w 4 * max (w (c 0)) (w (c 1)) ^ 8 := by
  have hA : 0 < norm_sup w c ^ 8 := by
    rw [norm_four_eq_max_valuation]
    exact pow_pos (lt_max_of_lt_left (lt_max_of_lt_left
      (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hc 0))))) 8
  unfold term_ajacic term_qmmesj
  rw [div_pow, ← mul_div_assoc, div_le_div_iff_of_pos_right hA]

theorem valuation_bound_implies_equal {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hc : ∀ k, c k ≠ 0) (h4 : w 4 < 1) (hd : w (diff_eighth_powers c) ≤ w 4 * max (w (c 0)) (w (c 1)) ^ 8) :
    w (c 0) = w (c 1) := by
  apply valuation_eighth_power_eq w
  have hM : 0 < max (w (c 0)) (w (c 1)) ^ 8 :=
    pow_pos (lt_max_of_lt_left (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hc 0)))) 8
  calc w (c 0 ^ 8 - c 1 ^ 8) = w (diff_eighth_powers c) := rfl
    _ ≤ _ := hd
    _ < 1 * max (w (c 0)) (w (c 1)) ^ 8 := mul_lt_mul_of_pos_right h4 hM
    _ = _ := one_mul _

theorem valuation_root_neg_one_eq_one {F : Type} [Field F] (w : Valuation F Γ) {ζ : F} (hz : ζ ^ 8 = -1) :
    w ζ = 1 :=
  pow_left_injective (M := Γ) (n := 8) (by norm_num) (by
    show w ζ ^ 8 = 1 ^ 8
    rw [← map_pow, hz, Valuation.map_neg, map_one, one_pow])

theorem permuted_tuple_invariants {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b b' u : Fin 4 → F) (σ τ : Fin 4 → Fin 4)
    (hστ : ∀ k, σ (τ k) = k) (hu : ∀ k, w (u k) = 1 ∧ D (u k) = 0)
    (hb : ∀ k, b' k = u k * b (σ k)) :
    (∀ k, w (b' k) = w (b (σ k))) ∧ norm_sup w b' = norm_sup w b ∧ pair_sup D w b' = pair_sup D w b := by
  have hw : ∀ k, w (b' k) = w (b (σ k)) := fun k => by rw [hb, map_mul, (hu k).1, one_mul]
  have intertwining_structured_decomposition_partition_3 : ∀ i j, w (pairwise_wronskian D b' i j) = w (pairwise_wronskian D b (σ i) (σ j)) := by
    intro i j
    have e : pairwise_wronskian D b' i j = u i * u j * pairwise_wronskian D b (σ i) (σ j) := by
      simp only [pairwise_wronskian, hb, Derivation.leibniz, (hu i).2, (hu j).2, smul_eq_mul]
      ring
    rw [e, map_mul, map_mul, (hu i).1, (hu j).1, one_mul, one_mul]
  have hA : norm_sup w b' = norm_sup w b := by
    unfold norm_sup
    apply le_antisymm
    · exact Finset.sup_le fun k _ =>
        (hw k).trans_le (Finset.le_sup (f := fun k => w (b k)) (Finset.mem_univ _))
    · refine Finset.sup_le fun k _ => ?_
      calc w (b k) = w (b' (τ k)) := by rw [hw, hστ]
        _ ≤ _ := Finset.le_sup (f := fun k => w (b' k)) (Finset.mem_univ _)
  refine ⟨hw, hA, ?_⟩
  unfold pair_sup
  rw [hA]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => (intertwining_structured_decomposition_partition_3 q.1 q.2).trans_le
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2))
        (Finset.mem_univ (σ q.1, σ q.2)))
  · refine Finset.sup_le fun q _ => ?_
    calc w (pairwise_wronskian D b q.1 q.2) = w (pairwise_wronskian D b' (τ q.1) (τ q.2)) := by rw [intertwining_structured_decomposition_partition_3, hστ, hστ]
      _ ≤ _ := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian     D b' q.1 q.2))
          (Finset.mem_univ (τ q.1, τ q.2))

theorem exists_permutation_decomposition {F : Type} [Field F] (ζ : F) (a : Fin 4 → F) (q : Fin 3 × Bool) :
    ∃ (σ τ : Fin 4 → Fin 4) (u : Fin 4 → F), (∀ k, σ (τ k) = k) ∧ (∀ k, u k = 1 ∨ u k = ζ) ∧
      ∀ k, permuted_b a ζ q k = u k * a (σ k) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · exact ⟨![0, 1, 2, 3], ![0, 1, 2, 3], fun _ => 1, by intro k; fin_cases k <;> rfl,
      fun _ => Or.inl rfl, by intro k; fin_cases k <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]⟩
  · exact ⟨![2, 3, 0, 1], ![2, 3, 0, 1], fun _ => 1, by intro k; fin_cases k <;> rfl,
      fun _ => Or.inl rfl, by intro k; fin_cases k <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]⟩
  · exact ⟨![0, 2, 1, 3], ![0, 2, 1, 3], fun _ => 1, by intro k; fin_cases k <;> rfl,
      fun _ => Or.inl rfl, by intro k; fin_cases k <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]⟩
  · exact ⟨![1, 3, 0, 2], ![2, 0, 3, 1], fun _ => 1, by intro k; fin_cases k <;> rfl,
      fun _ => Or.inl rfl, by intro k; fin_cases k <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]⟩
  · exact ⟨![0, 3, 2, 1], ![0, 3, 2, 1], ![1, ζ, 1, ζ], by intro k; fin_cases k <;> rfl,
      by intro k; fin_cases k <;> simp, by intro k; fin_cases k <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]⟩
  · exact ⟨![2, 1, 0, 3], ![2, 1, 0, 3], ![1, ζ, 1, ζ], by intro k; fin_cases k <;> rfl,
      by intro k; fin_cases k <;> simp, by intro k; fin_cases k <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]⟩

theorem transformed_tuple_preserves_invariants {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) {ζ : F} (hz : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) :
    (∀ k, ∃ k', w (permuted_b a ζ q k) = w (a k')) ∧ (∀ k, ∃ k', w (a k) = w (permuted_b a ζ q k')) ∧
      norm_sup w (permuted_b a ζ q) = norm_sup w a ∧ pair_sup D w (permuted_b a ζ q) = pair_sup D w a := by
  obtain ⟨σ, τ, u, hστ, hu, hb⟩ := exists_permutation_decomposition ζ a q
  have hu' : ∀ k, w (u k) = 1 ∧ D (u k) = 0 := by
    intro k
    rcases hu k with h | h <;> rw [h]
    · exact ⟨map_one w, D.map_one_eq_zero⟩
    · exact ⟨valuation_root_neg_one_eq_one w hz, hD⟩
  obtain ⟨h1, h2, h3⟩ := permuted_tuple_invariants D w a (permuted_b a ζ q) u σ τ hστ hu' hb
  exact ⟨fun k => ⟨σ k, h1 k⟩, fun k => ⟨τ k, by rw [h1, hστ]⟩, h2, h3⟩

theorem preserves_invariants_value_group_decomposition_and_root_selection {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) :
    norm_sup w (swap_last_two b) = norm_sup w b ∧ pair_sup D w (swap_last_two b) = pair_sup D w b ∧ min_pair_ratio w (swap_last_two b) = min_pair_ratio w b ∧
      term_qmmesj w (swap_last_two b) = max (w (b 2)) (w (b 3)) / norm_sup w b := by
  obtain ⟨-, h2, h3⟩ := permuted_tuple_invariants D w b (swap_last_two b) (fun _ => 1) ![2, 3, 0, 1]
    ![2, 3, 0, 1] (by intro k; fin_cases k <;> rfl) (fun _ => ⟨map_one w, D.map_one_eq_zero⟩)
    (by intro k; fin_cases k <;> simp [swap_last_two])
  refine ⟨h2, h3, ?_, ?_⟩
  · show min (max (w (b 2)) (w (b 3))) (max (w (b 0)) (w (b 1))) / norm_sup w (swap_last_two b) = _
    rw [h2, min_comm]
    rfl
  · show max (w (b 2)) (w (b 3)) / norm_sup w (swap_last_two b) = _
    rw [h2]

theorem preserves_value_group_decomposition_and_root_selection {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) (s : Bool) :
    min_pair_ratio w (conditional_swap s b) = min_pair_ratio w b := by
  cases s
  · rfl
  · exact (preserves_invariants_value_group_decomposition_and_root_selection D w b).2.2.1

theorem complement_relation {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (i : Fin 3)
    (s s' : Bool) (h : s' ≠ s) : permuted_b a ζ (i, s') = swap_last_two (permuted_b a ζ (i, s)) := by
  cases s <;> cases s'
  · exact absurd rfl h
  · rfl
  · funext k; fin_cases k <;> rfl
  · exact absurd rfl h

theorem detailed_valuation_bounds {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (hc : ∀ k, c k ≠ 0) (h2 : (2 : F) ≠ 0) (hbe : diff_eighth_powers c ≠ 0)
    (intertwining_structured_decomposition_partition_3 : pairwise_wronskian D c 3 1 ≠ 0) (height_zero_one_bound : w (c 0) = w (c 1)) (h23 : w (c 2) = w (c 3))
    (h13 : w (c 1) ≤ w (c 3)) (hh : w (diff_eighth_powers c) ≤ w 4 * w (c 1) ^ 8) :
    norm_sup w c = w (c 3) ∧ term_qmmesj w c = w (c 1) / w (c 3) ∧ min_pair_ratio w c = w (c 1) / w (c 3) ∧
      w (def_valuation_family_main_theorem_2 D c) ^ 2 ≤ term_hjnnub D w c ∧ (w (def_valuation_family_main_theorem_2 D c) ^ 2 = term_hjnnub D w c →
        w (def_valuation_family_main_theorem_2 D c) = w 2 * (pair_sup D w c * term_qmmesj w c) ^ 2 * (w (diff_eighth_powers c) / (w 2 ^ 2 * w (c 1) ^ 8))) := by
  have hw : ∀ k, w (c k) ≠ 0 := fun k => (Valuation.ne_zero_iff w).mpr (hc k)
  have exists_lift_with_decomposition : w 2 ≠ 0 := (Valuation.ne_zero_iff w).mpr h2
  have hwb : w (diff_eighth_powers c) ≠ 0 := (Valuation.ne_zero_iff w).mpr hbe
  have hwp : w (pairwise_wronskian D c 3 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr intertwining_structured_decomposition_partition_3
  have hw1 := hw 1
  have h_decomp_5 := hw 3
  have hnA : norm_sup w c = w (c 3) := by
    rw [norm_four_eq_max_valuation, height_zero_one_bound, h23, max_self, max_self, max_eq_right h13]
  have hem : term_qmmesj w c = w (c 1) / w (c 3) := by unfold term_qmmesj; rw [hnA, height_zero_one_bound, max_self]
  have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio w c = w (c 1) / w (c 3) := by
    unfold min_pair_ratio; rw [hnA, height_zero_one_bound, h23, max_self, max_self, min_eq_left h13]
  have h4 : w 4 = w 2 ^ 2 := by rw [← map_pow]; norm_num
  have hnb : term_ajacic w c = w (diff_eighth_powers c) / w (c 3) ^ 8 := by unfold term_ajacic; rw [hnA]
  have h_positivity_bound : 0 < w (c 3) := zero_lt_iff.mpr h_decomp_5
  have hP : w (pairwise_wronskian D c 3 1) / w (c 3) ^ 2 ≤ pair_sup D w c := by
    unfold pair_sup; rw [hnA]
    exact (div_le_div_iff_of_pos_right (pow_pos h_positivity_bound 2)).mpr
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D c q.1 q.2)) (Finset.mem_univ (3, 1)))
  have hmax : max (term_ajacic w c) (w 4 * term_qmmesj w c ^ 8) = w 4 * term_qmmesj w c ^ 8 := by
    apply max_eq_right
    rw [hnb, hem, div_pow, ← mul_div_assoc]
    exact (div_le_div_iff_of_pos_right (pow_pos h_positivity_bound 8)).mpr hh
  have h_pow_pos : term_hjnnub D w c = (w 2 * (pair_sup D w c * (w (c 1) / w (c 3))) ^ 2 *
      (w (diff_eighth_powers c) / (w 2 ^ 2 * w (c 1) ^ 8))) ^ 2 := by
    unfold term_hjnnub; rw [hmax, hnb, hem, h4]; field_simp
  have h_and_x4_coprime : w (def_valuation_family_main_theorem_2 D c) = w 2 * (w (pairwise_wronskian D c 3 1) / w (c 3) ^ 2 * (w (c 1) / w (c 3))) ^ 2 *
      (w (diff_eighth_powers c) / (w 2 ^ 2 * w (c 1) ^ 8)) := by
    unfold def_valuation_family_main_theorem_2 lam; simp only [map_div₀, map_mul, map_pow]; field_simp
  refine ⟨hnA, hem, eval2_homogeneous_scaling_compatible_embedding_lifting, ?_, ?_⟩
  · rw [h_and_x4_coprime, h_pow_pos]
    apply pow_le_pow_left₀ zero_le'
    apply mul_le_mul_left
    apply mul_le_mul_right
    exact pow_le_pow_left₀ zero_le' (mul_le_mul_left hP _) 2
  · intro heq
    rw [hem]
    exact pow_left_injective (M := Γ) (n := 2) two_ne_zero (heq.trans h_pow_pos)


theorem main_lower_bound_value_group_decomposition_and_root_selection (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice) (h_cond_2 : choice_nonvanishing) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (morphism_evaluation_at_points : exists_transformed_bound D S.base_valuation S.δ0 (flat_case_split (algebraMap K F z) i a) X)
    (hF : ¬ normalization_structure D S.base_valuation S.δ0 (flat_case_split (algebraMap K F z) i a) X) (s : Bool)
    (hR : def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) (i, s)))
    (h2 : def_valuation_family_main_theorem_10 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : conditional_bound_or_sup D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) (i, s)) ≤ S.base_valuation 2 * X)
    (hA : (cross_pair_norm D S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) * pair_sup D S.base_valuation (permuted_b a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2) (hB : term_ajacic S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) < term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) ^ 8 ∧ S.base_valuation (def_valuation_family_main_theorem_3 D S.δ0 (permuted_b a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : term_hjnnub D S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) = X ^ 2) (h_intro_hypothesis : term_ajacic S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) ≤ S.base_valuation 4 * term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) ^ 8)
    (hS0 : S.base_valuation (def_valuation_family_main_theorem_2 D (permuted_b a (algebraMap K F z) (i, s))) = X)
    (hreg : ∀ d, S.w d (def_valuation_family_main_theorem_2 D (permuted_b a (algebraMap K F z) (i, s))) ≤ X ∧
      S.w d (definition_value_group_decomposition_and_root_selection_2 D (permuted_b a (algebraMap K F z) (i, s))) ≤ S.base_valuation 2 * X ∧
      S.w d (definition_value_group_decomposition_and_root_selection_3 D (permuted_b a (algebraMap K F z) (i, s))) ≤ S.base_valuation 2 * X ∧
      (term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) (i, s)) < 1 → S.w d (definition_value_group_decomposition_and_root_selection_2 D (permuted_b a (algebraMap K F z) (i, s))) < S.base_valuation 2 * X) ∧
      (term_qmmesj (S.w d) (swap_last_two (permuted_b a (algebraMap K F z) (i, s))) < 1 →
        S.w d (definition_value_group_decomposition_and_root_selection_3 D (permuted_b a (algebraMap K F z) (i, s))) < S.base_valuation 2 * X))
    (hM : ¬ row_op_closed_property S a)
    (h_le_submodule : ∀ d, case_split_max_value D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2 →
      0 ≤ valuation_int_part (min_pair_ratio (S.w d) (flat_case_split (algebraMap K F z) i a) * pair_sup D (S.w d) a)) :
    ∀ d, X ^ 2 ≤ case_split_max_value D (S.w d) (S.δ d) a (algebraMap K F z) := by
  set ζ : F := algebraMap K F z with hζ
  set c := permuted_b a ζ (i, s) with h_c_def_4
  have hz' : ζ ^ 8 = -1 := by rw [hζ, ← map_pow, hz, map_neg, map_one]
  have hDz : D ζ = 0 := D.map_algebraMap z
  have h_pow_le_pow_6 : S.base_valuation 2 < 1 := by exact_mod_cast S.small
  have h_solution_exists : sub_equiv_inductive D c := (h_module_ext K F D S.base_valuation S.δ0 a ζ h_pow_le_pow_6 S.alpha_idempotent_on_projection hz' hs (i, s)).1
  have hc0 : ∀ k, c k ≠ 0 := h_solution_exists.ne
  have hbe : diff_eighth_powers c ≠ 0 := sub_ne_zero.mpr h_solution_exists.off.1
  have intertwining_structured_decomposition_partition_3 : pairwise_wronskian D c 3 1 ≠ 0 := h_solution_exists.coprime_quadruple_derivative_nonzero 3 1 (by decide)
  have h_9 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]; exact (map_ne_zero _).mpr two_ne_zero
  have four_ne_zero_2 : (4 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 4]; exact (map_ne_zero _).mpr (by norm_num)
  have h_b_e_scaling : diff_eighth_powers c = c 2 ^ 8 - c 3 ^ 8 := by unfold diff_eighth_powers; linear_combination h_solution_exists.eq
  have index_conv_eq : diff_eighth_powers (swap_last_two c) = diff_eighth_powers c := by
    show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8
    linear_combination -h_solution_exists.eq
  have h_log_height_nonneg_3 : X ≠ 0 := ht.1.1
  have h_subset_orbit : valuation_int_part X = 0 := ht.1.2.1
  have hE : ∀ d, S.w d (def_valuation_family_main_theorem_2 D c) = X := by
    have kernel_nonzero_3 : def_valuation_family_main_theorem_2 D c ≠ 0 := by
      intro h0; rw [h0, map_zero] at hS0; exact h_log_height_nonneg_3 hS0.symm
    have hnd : ∀ d, S.w d (def_valuation_family_main_theorem_2 D c) ≠ 0 := fun d => (Valuation.ne_zero_iff _).mpr kernel_nonzero_3
    have hlg : ∀ d, log_cubed_bound (S.w d (def_valuation_family_main_theorem_2 D c)) = log_cubed_bound X := fun d => by rw [S.size, hS0]
    have specialized_chart_implication : ∀ d, 0 ≤ valuation_int_part (S.w d (def_valuation_family_main_theorem_2 D c)) := fun d => by
      have h := (gamma_order_anti_lex (hnd d) h_log_height_nonneg_3 (hlg d)).mp (hreg d).1
      rwa [h_subset_orbit] at h
    intro d
    exact gamma_injective_on_components (hnd d) h_log_height_nonneg_3 (hlg d) (by rw [valuation_zero_when_nonneg S _ specialized_chart_implication d, h_subset_orbit])
  have third_component : ∀ w : Valuation F Γ,
      w (diff_eighth_powers c / (4 * c 1 ^ 8)) ≤ 1 ↔ w (diff_eighth_powers c) ≤ w 4 * w (c 1) ^ 8 := by
    intro w
    have hp : 0 < w 4 * w (c 1) ^ 8 := zero_lt_iff.mpr (mul_ne_zero
      ((Valuation.ne_zero_iff _).mpr four_ne_zero_2) (pow_ne_zero _ ((Valuation.ne_zero_iff _).mpr (hc0 1))))
    rw [map_div₀, map_mul, map_pow, div_le_one₀ hp]
  have h_bound_40 : S.base_valuation 4 < 1 := valuation_two_lt_one_implies_four_lt_one S.base_valuation h_pow_le_pow_6
  have moller_character_formula : S.base_valuation (diff_eighth_powers c) ≤ S.base_valuation 4 * max (S.base_valuation (c 0)) (S.base_valuation (c 1)) ^ 8 :=
    (norm_bound_equiv_max_bound S.base_valuation c hc0).mp h_intro_hypothesis
  have h_kdelta_eq : S.base_valuation (c 0) = S.base_valuation (c 1) := valuation_bound_implies_equal S.base_valuation c hc0 h_bound_40 moller_character_formula
  have delta_nonzero : S.base_valuation (diff_eighth_powers c / (4 * c 1 ^ 8)) ≤ 1 := by
    rw [third_component]; rw [h_kdelta_eq, max_self] at moller_character_formula; exact moller_character_formula
  have h_n_ge_four := norm_four_eq_max_valuation S.base_valuation c
  have omega1_relation : 0 < max (S.base_valuation (c 0)) (S.base_valuation (c 1)) :=
    lt_max_of_lt_left (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hc0 0)))
  have h_delta_index_lt : S.base_valuation (diff_eighth_powers c) < max (S.base_valuation (c 0)) (S.base_valuation (c 1)) ^ 8 := by
    refine moller_character_formula.trans_lt ?_
    calc S.base_valuation 4 * max (S.base_valuation (c 0)) (S.base_valuation (c 1)) ^ 8
        < 1 * max (S.base_valuation (c 0)) (S.base_valuation (c 1)) ^ 8 := mul_lt_mul_of_pos_right h_bound_40 (pow_pos omega1_relation 8)
      _ = _ := one_mul _
  have spectrum_map_composition_2 : ∀ d, S.w d (c 2) = S.w d (c 3) ∧ S.w d (c 1) ≤ S.w d (c 3) ∧
      S.w d (c 0) ≤ S.w d (c 3) := by
    by_cases hA : max (S.base_valuation (c 0)) (S.base_valuation (c 1)) < norm_sup S.base_valuation c
    · rw [h_n_ge_four] at hA
      have hlt : max (S.base_valuation (c 0)) (S.base_valuation (c 1)) < max (S.base_valuation (c 2)) (S.base_valuation (c 3)) := by
        rcases lt_max_iff.mp hA with h | h
        · exact absurd h (lt_irrefl _)
        · exact h
      have h_log_sum_two_three : S.base_valuation (c 2) = S.base_valuation (c 3) := valuation_eighth_power_eq S.base_valuation (c 2) (c 3) (by
        rw [← h_b_e_scaling]; exact h_delta_index_lt.trans (pow_lt_pow_left₀ hlt zero_le' (by norm_num)))
      rw [h_log_sum_two_three, max_self] at hlt
      have h_positivity_bound : 0 < S.base_valuation (c 3) := lt_of_le_of_lt zero_le' hlt
      have sum_three_permuted_u_equals_one : S.base_valuation (c 0 / c 3) < 1 := by
        rw [map_div₀, div_lt_one₀ h_positivity_bound]; exact (le_max_left _ _).trans_lt hlt
      have r1 : S.base_valuation (c 1 / c 3) < 1 := by
        rw [map_div₀, div_lt_one₀ h_positivity_bound]; exact (le_max_right _ _).trans_lt hlt
      intro d
      have term_fmmkwo : 0 < S.w d (c 3) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hc0 3))
      have d0 := valuation_lt_one_of_dir S sum_three_permuted_u_equals_one d
      have d1 := valuation_lt_one_of_dir S r1 d
      rw [map_div₀, div_lt_one₀ term_fmmkwo] at d0 d1
      have hb : S.w d (c 2 ^ 8 - c 3 ^ 8) < max (S.w d (c 2)) (S.w d (c 3)) ^ 8 := by
        rw [← h_b_e_scaling]
        calc S.w d (diff_eighth_powers c) ≤ max (S.w d (c 0 ^ 8)) (S.w d (c 1 ^ 8)) := Valuation.map_sub _ _ _
          _ < S.w d (c 3) ^ 8 := by
            rw [map_pow, map_pow]
            exact max_lt (pow_lt_pow_left₀ d0 zero_le' (by norm_num))
              (pow_lt_pow_left₀ d1 zero_le' (by norm_num))
          _ ≤ _ := pow_le_pow_left₀ zero_le' (le_max_right _ _) 8
      exact ⟨valuation_eighth_power_eq (S.w d) _ _ hb, d1.le, d0.le⟩
    · have submatrix_from_rows : max (S.base_valuation (c 0)) (S.base_valuation (c 1)) = norm_sup S.base_valuation c :=
        le_antisymm (by rw [h_n_ge_four]; exact le_max_left _ _) (not_lt.mp hA)
      have norm_nonzero_3 : 0 < norm_sup S.base_valuation c := submatrix_from_rows ▸ omega1_relation
      have kron_delta_eq_one : ¬ term_qmmesj S.base_valuation c < 1 := by unfold term_qmmesj; rw [div_lt_one₀ norm_nonzero_3]; exact hA
      have h_main_apply := hR
      unfold def_valuation_family_main_theorem_9 at h_main_apply
      rw [if_neg kron_delta_eq_one] at h_main_apply
      have hac := h_main_apply.1
      rw [(preserves_invariants_value_group_decomposition_and_root_selection D S.base_valuation c).2.2.2, div_eq_one_iff_eq norm_nonzero_3.ne'] at hac
      have h_log_sum_two_three : S.base_valuation (c 2) = S.base_valuation (c 3) := valuation_eighth_power_eq S.base_valuation (c 2) (c 3) (by
        rw [← h_b_e_scaling, hac, ← submatrix_from_rows]; exact h_delta_index_lt)
      have h_case_2 : ∀ k, S.base_valuation (c k) = norm_sup S.base_valuation c := by
        intro k
        rw [h_kdelta_eq, max_self] at submatrix_from_rows
        rw [h_log_sum_two_three, max_self] at hac
        fin_cases k
        · exact h_kdelta_eq.trans submatrix_from_rows
        · exact submatrix_from_rows
        · exact h_log_sum_two_three.trans hac
        · exact hac
      obtain ⟨-, global_presentation_existence_conjecture_trivial, h_exists_poly, -⟩ := transformed_tuple_preserves_invariants D S.base_valuation a hz' hDz (i, s)
      rw [← h_c_def_4] at global_presentation_existence_conjecture_trivial h_exists_poly
      have ha : ∀ k, S.base_valuation (a k) = norm_sup S.base_valuation a := by
        intro k; obtain ⟨k', hk'⟩ := global_presentation_existence_conjecture_trivial k; rw [hk', h_case_2, h_exists_poly]
      have row_op_closed := hM
      unfold row_op_closed_property at row_op_closed
      push_neg at row_op_closed
      intro d
      have hj : ∀ j, S.w d (a j) = S.w d (a 0) := by
        intro j
        obtain ⟨k, hk⟩ := row_op_closed 0 j (ha 0)
        have ha0 : S.base_valuation (a 0) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hs.ne 0)
        have hq : S.base_valuation (a j / a 0) = 1 := by
          rw [map_div₀, ha j, ← ha 0]; exact div_self ha0
        have from_membership : S.base_valuation (algebraMap K F k) = 1 := by
          rw [← hq]
          exact Valuation.map_eq_of_sub_lt _ (by rw [Valuation.map_sub_swap, hq]; exact hk)
        have factorial_divisibility_preservation : S.w d (algebraMap K F k) = 1 := by rw [valuation_of_algebraMap_equals_base S d k, from_membership]
        have hd := valuation_lt_one_of_dir S hk d
        have e : S.w d (a j / a 0) = 1 := by
          rw [← factorial_divisibility_preservation]; exact Valuation.map_eq_of_sub_lt _ (by rw [factorial_divisibility_preservation]; exact hd)
        rwa [map_div₀, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).mpr (hs.ne 0))] at e
      obtain ⟨hw1, -, -, -⟩ := transformed_tuple_preserves_invariants D (S.w d) a hz' hDz (i, s)
      rw [← h_c_def_4] at hw1
      have hcd : ∀ k, S.w d (c k) = S.w d (a 0) := by
        intro k; obtain ⟨k', hk'⟩ := hw1 k; rw [hk', hj]
      exact ⟨(hcd 2).trans (hcd 3).symm, ((hcd 1).trans (hcd 3).symm).le,
        ((hcd 0).trans (hcd 3).symm).le⟩
  have log_bound : ∀ d, S.w d (diff_eighth_powers c / (4 * c 1 ^ 8)) ≤ 1 →
      X ^ 2 ≤ term_hjnnub D (S.w d) c ∧ term_hjnnub D (S.w d) c ≤ case_split_max_value D (S.w d) (S.δ d) a ζ ∧
      (X ^ 2 = term_hjnnub D (S.w d) c → X = S.w d 2 * (pair_sup D (S.w d) c * term_qmmesj (S.w d) c) ^ 2 *
        (S.w d (diff_eighth_powers c) / (S.w d 2 ^ 2 * S.w d (c 1) ^ 8))) ∧
      min_pair_ratio (S.w d) c = term_qmmesj (S.w d) c := by
    intro d hle
    obtain ⟨h_linear_comb_lt, f1, pair_zero_eq_encode_decode_state⟩ := spectrum_map_composition_2 d
    have hb := (third_component (S.w d)).mp hle
    have four_le_pow_d := valuation_two_lt_one_implies_four_lt_one (S.w d) (valuation_of_two_lt_one_value_group_decomposition_and_root_selection S d)
    have field_element_is_zero_or_one : S.w d (c 0) = S.w d (c 1) := valuation_bound_implies_equal (S.w d) c hc0 four_le_pow_d
      (hb.trans (mul_le_mul_right (pow_le_pow_left₀ zero_le' (le_max_right _ _) 8) _))
    obtain ⟨hnA, hem, eval2_homogeneous_scaling_compatible_embedding_lifting, h_card_sum, heq2⟩ :=
      detailed_valuation_bounds D (S.w d) c hc0 h_9 hbe intertwining_structured_decomposition_partition_3 field_element_is_zero_or_one h_linear_comb_lt f1 hb
    rw [hE d] at h_card_sum heq2
    refine ⟨h_card_sum, ?_, heq2, by rw [eval2_homogeneous_scaling_compatible_embedding_lifting, hem]⟩
    obtain ⟨s', hR'⟩ : ∃ s', def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a ζ (i, s')) :=
      ((h_cond_2 K F D S a z X hz hs).2 d).2.2 i ⟨s, hR⟩
    have hx := ((root_selection_and_uniqueness h_module_ext S a ζ hz' hs d (i, s')).2 hR').1
    have hz2 : term_hjnnub D (S.w d) (permuted_b a ζ (i, s')) ≤ case_split_max_value D (S.w d) (S.δ d) a ζ := by
      rw [hx]; unfold def_valuation_family_main_theorem_10; exact le_max_of_le_left (le_max_right _ _)
    by_cases hss : s' = s
    · rw [hss] at hz2; exact hz2
    · rw [complement_relation a ζ i s s' hss, ← h_c_def_4] at hR' hz2
      obtain ⟨hA', h_valuation, -, hr1_witness⟩ := preserves_invariants_value_group_decomposition_and_root_selection D (S.w d) c
      have kron_delta_eq_one : term_qmmesj (S.w d) (swap_last_two c) = 1 := by
        rw [hr1_witness, hnA, h_linear_comb_lt, max_self, div_self ((Valuation.ne_zero_iff _).mpr (hc0 3))]
      unfold def_valuation_family_main_theorem_9 at hR'
      rw [if_neg (by rw [kron_delta_eq_one]; exact lt_irrefl 1)] at hR'
      have hcc : swap_last_two (swap_last_two c) = c := by funext k; fin_cases k <;> rfl
      have def_eq_one : term_qmmesj (S.w d) c = 1 := by rw [← hcc]; exact hR'.1
      have hp : term_hjnnub D (S.w d) (swap_last_two c) = term_hjnnub D (S.w d) c := by
        unfold term_hjnnub term_ajacic; rw [h_valuation, hA', index_conv_eq, kron_delta_eq_one, def_eq_one]
      rw [hp] at hz2; exact hz2
  have kernel_nonzero_3 : diff_eighth_powers c / (4 * c 1 ^ 8) ≠ 0 :=
    div_ne_zero hbe (mul_ne_zero four_ne_zero_2 (pow_ne_zero _ (hc0 1)))
  have cubic_diophantine_bound_for_helper_fn : ∀ d, S.w d (diff_eighth_powers c / (4 * c 1 ^ 8)) ≤ 1 := by
    rcases delta_nonzero.lt_or_eq with hlt | heq
    · exact fun d => (valuation_lt_one_of_dir S hlt d).le
    · have hnd : ∀ d, S.w d (diff_eighth_powers c / (4 * c 1 ^ 8)) ≠ 0 :=
        fun d => (Valuation.ne_zero_iff _).mpr kernel_nonzero_3
      have h_norm_lower : S.base_valuation (diff_eighth_powers c / (4 * c 1 ^ 8)) ≠ 0 := (Valuation.ne_zero_iff _).mpr kernel_nonzero_3
      have specialized_chart_implication : ∀ d, valuation_int_part (S.w d (diff_eighth_powers c / (4 * c 1 ^ 8))) ≤ 0 := by
        intro d
        by_contra hpos
        push_neg at hpos
        have hle : S.w d (diff_eighth_powers c / (4 * c 1 ^ 8)) ≤ 1 := by
          rw [← heq]
          exact (gamma_order_anti_lex (hnd d) h_norm_lower (S.size d _)).mpr (by rw [S.valuation_int_zero]; exact hpos.le)
        obtain ⟨p1, p2, two_pow_le_ack_three, pow_four_le_two_pow⟩ := log_bound d hle
        have hx : case_split_max_value D (S.w d) (S.δ d) a ζ = X ^ 2 := le_antisymm (ht.1.2.2.2 d) (p1.trans p2)
        have hY := two_pow_le_ack_three (le_antisymm p1 (p2.trans hx.le))
        have hT := h_le_submodule d hx
        obtain ⟨-, -, -, h_cover_exists⟩ := transformed_tuple_preserves_invariants D (S.w d) a hz' hDz (i, s)
        rw [← h_c_def_4] at h_cover_exists
        have h_coeff_eq_7 : min_pair_ratio (S.w d) (flat_case_split ζ i a) = min_pair_ratio (S.w d) c :=
          (preserves_value_group_decomposition_and_root_selection D (S.w d) (flat_case_split ζ i a) s).symm
        rw [h_coeff_eq_7, ← h_cover_exists, pow_four_le_two_pow, mul_comm] at hT
        have h_pow_four : S.w d 4 = S.w d 2 ^ 2 := by rw [← map_pow]; norm_num
        have linear_map_diff : S.w d (diff_eighth_powers c / (4 * c 1 ^ 8)) =
            S.w d (diff_eighth_powers c) / (S.w d 2 ^ 2 * S.w d (c 1) ^ 8) := by
          rw [map_div₀, map_mul, map_pow, h_pow_four]
        rw [← linear_map_diff] at hY
        have hX' := h_log_height_nonneg_3
        rw [hY] at hX'
        have hA1 := left_ne_zero_of_mul hX'
        have hW := right_ne_zero_of_mul hX'
        have exists_lift_with_decomposition := left_ne_zero_of_mul hA1
        have right_ne_zero := right_ne_zero_of_mul hA1
        have h_e_le_m : pair_sup D (S.w d) c * term_qmmesj (S.w d) c ≠ 0 := fun h0 => right_ne_zero (by rw [h0]; simp)
        have e := congrArg valuation_int_part hY
        rw [multiplicative_value_group_decomposition_and_root_selection hA1 hW, multiplicative_value_group_decomposition_and_root_selection exists_lift_with_decomposition right_ne_zero,
          power_rule_value_group_decomposition_and_root_selection h_e_le_m] at e
        have three_le_two_pow_I1 : valuation_int_part (S.w d 2) = 0 := by
          have h := S.const d 2
          rwa [map_ofNat] at h
        push_cast at e
        linarith
      have norm_nonneg_z : ∀ d, valuation_int_part (S.w d (diff_eighth_powers c / (4 * c 1 ^ 8))) = 0 := by
        have hinv := valuation_zero_when_nonneg S (diff_eighth_powers c / (4 * c 1 ^ 8))⁻¹ (fun d => by
          rw [map_inv₀, valuation_inv_neg_value_group_decomposition_and_root_selection (hnd d)]; linarith [specialized_chart_implication d])
        intro d
        have h := hinv d
        rw [map_inv₀, valuation_inv_neg_value_group_decomposition_and_root_selection (hnd d)] at h
        linarith
      intro d
      exact (gamma_injective_on_components (hnd d) h_norm_lower (S.size d _) (by rw [norm_nonneg_z d, S.valuation_int_zero])).trans_le delta_nonzero
  intro d
  obtain ⟨p1, p2, -⟩ := log_bound d (cubic_diophantine_bound_for_helper_fn d)
  exact p1.trans p2

def lex_real_proj_add_hom : ℝ ×ₗ ℤ →+ ℝ ×ₗ ℤ where
  toFun x := toLex ((ofLex x).1, 0)
  map_zero' := rfl
  map_add' x y := by
    show toLex ((ofLex x).1 + (ofLex y).1, (0 : ℤ)) =
      toLex ((ofLex x).1, 0) + toLex ((ofLex y).1, 0)
    rfl

def lex_real_proj_mul_hom : Γ →*₀ Γ := WithZero.map' (AddMonoidHom.toMultiplicative lex_real_proj_add_hom)

theorem lex_real_proj_mul_hom_apply (x : Multiplicative (ℝ ×ₗ ℤ)) :
    lex_real_proj_mul_hom (x : Γ) = ((Multiplicative.ofAdd
      (toLex ((ofLex (Multiplicative.toAdd x)).1, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl

theorem lex_real_proj_monotone : Monotone lex_real_proj_mul_hom := by
  intro x y h
  rcases eq_or_ne x 0 with hx | hx
  · rw [hx, map_zero]; exact zero_le
  have hy : y ≠ 0 := fun hy => hx (le_antisymm (hy ▸ h) zero_le)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [lex_real_proj_mul_hom_apply, lex_real_proj_mul_hom_apply, WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  rw [WithZero.coe_le_coe] at h
  have h1 := Prod.Lex.monotone_fst _ _ (Multiplicative.toAdd_le.mpr h)
  rw [Prod.Lex.toLex_le_toLex]
  rcases h1.lt_or_eq with h2 | h2
  · exact Or.inl h2
  · exact Or.inr ⟨h2, le_rfl⟩

theorem lex_real_proj_preserves_val (γ : Γ) : log_cubed_bound (lex_real_proj_mul_hom γ) = log_cubed_bound γ := by
  rcases eq_or_ne γ 0 with h | h
  · rw [h, map_zero]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  rw [lex_real_proj_mul_hom_apply]
  simp [log_cubed_bound]

theorem lex_real_proj_injective_on_nonzero {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : log_cubed_bound γ = log_cubed_bound γ') :
    lex_real_proj_mul_hom γ = lex_real_proj_mul_hom γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [log_cubed_bound, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl
  rw [lex_real_proj_mul_hom_apply, lex_real_proj_mul_hom_apply, hl]

theorem lex_real_proj_order_reflect {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : log_cubed_bound γ < log_cubed_bound γ') :
    γ < γ' := by
  rw [gamma_decomposition_via_lex h, gamma_decomposition_via_lex h', WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
    Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem one_maps_to_zero_pair : log_cubed_bound (1 : Γ) = 0 ∧ valuation_int_part (1 : Γ) = 0 := by
  constructor <;> simp [log_cubed_bound, valuation_int_part] <;> rfl

theorem commutes_with_proj {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F) :
    norm_sup (v.map lex_real_proj_mul_hom lex_real_proj_monotone) b = lex_real_proj_mul_hom (norm_sup v b) := by
  unfold norm_sup
  rw [Finset.apply_sup_eq_sup_comp_of_linearOrder _ lex_real_proj_monotone (map_zero _)]
  rfl

theorem commutes_with_proj_2 {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F) :
    min_pair_ratio (v.map lex_real_proj_mul_hom lex_real_proj_monotone) b = lex_real_proj_mul_hom (min_pair_ratio v b) := by
  unfold min_pair_ratio
  rw [map_div₀, lex_real_proj_monotone.map_min, lex_real_proj_monotone.map_max,
    lex_real_proj_monotone.map_max, commutes_with_proj]
  rfl

theorem commutes_with_proj_3 {K F : Type} [Field F] [Field K] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (b : Fin 4 → F) :
    pair_sup D (v.map lex_real_proj_mul_hom lex_real_proj_monotone) b = lex_real_proj_mul_hom (pair_sup D v b) := by
  unfold pair_sup
  rw [map_div₀, map_pow, commutes_with_proj,
    Finset.apply_sup_eq_sup_comp_of_linearOrder _ lex_real_proj_monotone (map_zero _)]
  rfl

theorem dir_weight_map_eq {p : ℕ} {K F : Type} [Field F] [Field K] [Algebra K F]
    {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex p K F D) (d : S.Dir) :
    (S.w d).map lex_real_proj_mul_hom lex_real_proj_monotone =
      S.base_valuation.map lex_real_proj_mul_hom lex_real_proj_monotone := by
  refine Valuation.ext fun x => ?_
  rw [Valuation.map_apply, Valuation.map_apply]
  rcases eq_or_ne x 0 with hx | hx
  · simp [hx]
  exact lex_real_proj_injective_on_nonzero ((Valuation.ne_zero_iff _).mpr hx) ((Valuation.ne_zero_iff _).mpr hx)
    (S.size d x)

theorem dir_weight_lt_one_from_canonical {p : ℕ} {K F : Type} [Field F] [Field K] [Algebra K F]
    {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex p K F D) (d : S.Dir) (x : F) (h : S.base_valuation x < 1) : S.w d x < 1 := by
  rcases eq_or_ne x 0 with hx | hx
  · simp [hx]
  have h0 : S.base_valuation x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  have hd : S.w d x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  have hl : log_cubed_bound (S.base_valuation x) < 0 := by
    by_contra hc
    replace hc := not_lt.mp hc
    rcases hc.lt_or_eq with hc | hc
    · have := lex_real_proj_order_reflect one_ne_zero h0 (one_maps_to_zero_pair.1 ▸ hc)
      exact absurd h (not_lt.mpr this.le)
    · have := (gamma_order_anti_lex one_ne_zero h0 (one_maps_to_zero_pair.1.trans hc)).mpr
        (by rw [S.valuation_int_zero, one_maps_to_zero_pair.2])
      exact absurd h (not_lt.mpr this)
  exact lex_real_proj_order_reflect hd one_ne_zero
    (by rw [S.size, one_maps_to_zero_pair.1]; exact hl)

theorem eighth_root_of_minus_one_val_one {F : Type} [Field F] (v : Valuation F Γ) (ζ : F) (hz : ζ ^ 8 = -1) :
    v ζ = 1 := by
  have z_sub_x_ne_zero : v ζ ^ 8 = 1 := by rw [← map_pow, hz, Valuation.map_neg, map_one]
  rcases lt_trichotomy (v ζ) 1 with h | h | h
  · exact absurd z_sub_x_ne_zero (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
  · exact h
  · exact absurd z_sub_x_ne_zero (ne_of_gt (one_lt_pow₀ h (by norm_num)))

theorem as_max_value_group_decomposition_and_root_selection_4 {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F) :
    norm_sup v b = max (max (v (b 0)) (v (b 1))) (max (v (b 2)) (v (b 3))) := by
  unfold norm_sup
  rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} from rfl]
  simp [Finset.sup_insert, max_assoc]

theorem invariant_under_value_group_decomposition_and_root_selection {F : Type} [Field F] (v : Valuation F Γ) (ζ : F) (hz : ζ ^ 8 = -1)
    (i : Fin 3)
    (a : Fin 4 → F) : norm_sup v (flat_case_split ζ i a) = norm_sup v a := by
  have hu := eighth_root_of_minus_one_val_one v ζ hz
  rw [as_max_value_group_decomposition_and_root_selection_4, as_max_value_group_decomposition_and_root_selection_4]
  fin_cases i <;> simp [flat_case_split, hu] <;> simp only [max_comm, max_left_comm]

theorem valuation_max_product_formula {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F) :
    min_pair_ratio v b = max (v (b 0)) (v (b 1)) * max (v (b 2)) (v (b 3)) / norm_sup v b ^ 2 := by
  unfold min_pair_ratio
  rw [as_max_value_group_decomposition_and_root_selection_4]
  set x := max (v (b 0)) (v (b 1))
  set y := max (v (b 2)) (v (b 3))
  rcases eq_or_ne (max x y) 0 with h0 | h0
  · have hx : x = 0 := le_antisymm (h0 ▸ le_max_left x y) zero_le
    have hy : y = 0 := le_antisymm (h0 ▸ le_max_right x y) zero_le
    simp [hx, hy]
  rw [← min_mul_max x y, sq, ← div_div, mul_div_assoc, div_self h0, mul_one]

theorem derivation_valuation_zero_under_regularity (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice) (h_cond_2 : choice_nonvanishing) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (morphism_evaluation_at_points : exists_transformed_bound D S.base_valuation S.δ0 (flat_case_split (algebraMap K F z) i a) X)
    (hF : ¬ normalization_structure D S.base_valuation S.δ0 (flat_case_split (algebraMap K F z) i a) X) (s : Bool)
    (hR : def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) (i, s)))
    (h2 : def_valuation_family_main_theorem_10 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : conditional_bound_or_sup D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) (i, s)) ≤ S.base_valuation 2 * X)
    (hA : (cross_pair_norm D S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) * pair_sup D S.base_valuation (permuted_b a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2) (hB : term_ajacic S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) < term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) ^ 8 ∧ S.base_valuation (def_valuation_family_main_theorem_3 D S.δ0 (permuted_b a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : term_hjnnub D S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) = X ^ 2) (h_intro_hypothesis : term_ajacic S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) ≤ S.base_valuation 4 * term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) ^ 8)
    (hS0 : S.base_valuation (def_valuation_family_main_theorem_2 D (permuted_b a (algebraMap K F z) (i, s))) = X)
    (hreg : ∀ d, S.w d (def_valuation_family_main_theorem_2 D (permuted_b a (algebraMap K F z) (i, s))) ≤ X ∧
      S.w d (definition_value_group_decomposition_and_root_selection_2 D (permuted_b a (algebraMap K F z) (i, s))) ≤ S.base_valuation 2 * X ∧
      S.w d (definition_value_group_decomposition_and_root_selection_3 D (permuted_b a (algebraMap K F z) (i, s))) ≤ S.base_valuation 2 * X ∧
      (term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) (i, s)) < 1 → S.w d (definition_value_group_decomposition_and_root_selection_2 D (permuted_b a (algebraMap K F z) (i, s))) < S.base_valuation 2 * X) ∧
      (term_qmmesj (S.w d) (swap_last_two (permuted_b a (algebraMap K F z) (i, s))) < 1 →
        S.w d (definition_value_group_decomposition_and_root_selection_3 D (permuted_b a (algebraMap K F z) (i, s))) < S.base_valuation 2 * X))
    (hM : ¬ row_op_closed_property S a)
    (h_le_submodule : ∀ d, case_split_max_value D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2 →
      0 ≤ valuation_int_part (min_pair_ratio (S.w d) (flat_case_split (algebraMap K F z) i a) * pair_sup D (S.w d) a))
    (hx : ∀ d, case_split_max_value D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2) :
    ∀ d, valuation_int_part (min_pair_ratio (S.w d) (flat_case_split (algebraMap K F z) i a) * pair_sup D (S.w d) a) = 0 := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  set b := flat_case_split (algebraMap K F z) i a with b_def_3
  have quadratic_form_bound_by_rank : sub_equiv_inductive D b := by
    have := (h_module_ext K F D S.base_valuation S.δ0 a (algebraMap K F z) S.small S.alpha_idempotent_on_projection hz' hs (i, false)).1
    simpa [permuted_b, conditional_swap] using this
  have hnA : ∀ v : Valuation F Γ, norm_sup v b = norm_sup v a := fun v =>
    invariant_under_value_group_decomposition_and_root_selection v _ hz' i a
  obtain ⟨i0, -, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => S.base_valuation (a k))
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.base_valuation (pairwise_wronskian D a q.1 q.2))
  obtain ⟨j, hj0, hj⟩ : ∃ j, S.base_valuation (b j) = max (S.base_valuation (b 0)) (S.base_valuation (b 1)) ∧
      ∀ v : Valuation F Γ, v (b j) ≤ max (v (b 0)) (v (b 1)) := by
    rcases le_total (S.base_valuation (b 0)) (S.base_valuation (b 1)) with h | h
    · exact ⟨1, (max_eq_right h).symm, fun v => le_max_right _ _⟩
    · exact ⟨0, (max_eq_left h).symm, fun v => le_max_left _ _⟩
  obtain ⟨k, transition_matrix_existence, hk⟩ : ∃ k, S.base_valuation (b k) = max (S.base_valuation (b 2)) (S.base_valuation (b 3)) ∧
      ∀ v : Valuation F Γ, v (b k) ≤ max (v (b 2)) (v (b 3)) := by
    rcases le_total (S.base_valuation (b 2)) (S.base_valuation (b 3)) with h | h
    · exact ⟨3, (max_eq_right h).symm, fun v => le_max_right _ _⟩
    · exact ⟨2, (max_eq_left h).symm, fun v => le_max_left _ _⟩
  have h_det_eq : ∀ d, norm_sup (S.w d) a = S.w d (a i0) := by
    intro d
    refine le_antisymm (Finset.sup_le fun l _ => ?_) (Finset.le_sup (f := fun k => S.w d (a k))
      (Finset.mem_univ i0))
    have kernel_nonzero_3 : a i0 ≠ 0 := hs.ne i0
    obtain ⟨κ, hκ⟩ : ∃ κ : K, S.base_valuation (a l / a i0 - algebraMap K F κ) < 1 := by
      by_contra hc
      exact hM ⟨i0, l, kernel_preservation_bounded_height_polynomials_and_eigenform_exi.symm, fun c h => hc ⟨c, h⟩⟩
    have hy0 : S.base_valuation (a l / a i0) ≤ 1 := by
      rw [Valuation.map_div, div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr kernel_nonzero_3)),
        ← kernel_preservation_bounded_height_polynomials_and_eigenform_exi]
      exact Finset.le_sup (f := fun k => S.base_valuation (a k)) (Finset.mem_univ l)
    have h_nonneg_expression : S.base_valuation (algebraMap K F κ) ≤ 1 := by
      have e : algebraMap K F κ = a l / a i0 - (a l / a i0 - algebraMap K F κ) := by ring
      rw [e]
      exact le_trans (Valuation.map_sub _ _ _) (max_le hy0 hκ.le)
    have h_directed : S.w d (a l / a i0) ≤ 1 := by
      have e : a l / a i0 = (a l / a i0 - algebraMap K F κ) + algebraMap K F κ := by ring
      rw [e]
      exact le_trans (Valuation.map_add _ _ _)
        (max_le (dir_weight_lt_one_from_canonical S d _ hκ).le (by rw [valuation_of_algebraMap_equals_base S d κ]; exact h_nonneg_expression))
    have e : a l = a l / a i0 * a i0 := (div_mul_cancel₀ _ kernel_nonzero_3).symm
    show S.w d (a l) ≤ S.w d (a i0)
    rw [e, map_mul]
    exact mul_le_of_le_one_left' h_directed
  have quadratic_form_real_part_nonnegativity : norm_sup S.base_valuation a = S.base_valuation (a i0) := kernel_preservation_bounded_height_polynomials_and_eigenform_exi
  have h_linear_comb_ne_zero : pairwise_wronskian D a q.1 q.2 ≠ 0 := by
    have h1 : S.base_valuation (pairwise_wronskian D a 0 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hs.coprime_quadruple_derivative_nonzero 0 1 (by decide))
    have h2 : S.base_valuation (pairwise_wronskian D a 0 1) ≤ S.base_valuation (pairwise_wronskian D a q.1 q.2) := by
      rw [← hq]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.base_valuation (pairwise_wronskian D a q.1 q.2))
        (Finset.mem_univ ((0, 1) : Fin 4 × Fin 4))
    intro h
    rw [h, map_zero] at h2
    exact h1 (le_antisymm h2 zero_le)
  set g := b j * b k * pairwise_wronskian D a q.1 q.2 / a i0 ^ 4 with g_def_2
  have hgne : g ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (quadratic_form_bound_by_rank.ne j) (quadratic_form_bound_by_rank.ne k)) h_linear_comb_ne_zero) (pow_ne_zero _ (hs.ne i0))
  have hP : ∀ v : Valuation F Γ, norm_sup v a = v (a i0) →
      min_pair_ratio v b * pair_sup D v a = max (v (b 0)) (v (b 1)) * max (v (b 2)) (v (b 3)) *
        (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (pairwise_wronskian D a q.1 q.2)) / v (a i0) ^ 4 := by
    intro v boolean_component_weight
    rw [valuation_max_product_formula, pair_sup, hnA, boolean_component_weight, div_mul_div_comm, ← pow_add]
  have hg : ∀ v : Valuation F Γ,
      v g = v (b j) * v (b k) * v (pairwise_wronskian D a q.1 q.2) / v (a i0) ^ 4 := by
    intro v
    simp only [g_def_2, map_div₀, map_mul, map_pow]
  have hg0 : S.base_valuation g = min_pair_ratio S.base_valuation b * pair_sup D S.base_valuation a := by
    rw [hP S.base_valuation quadratic_form_real_part_nonnegativity, hg, hj0, transition_matrix_existence, hq]
  have hgd : ∀ d, S.w d g ≤ min_pair_ratio (S.w d) b * pair_sup D (S.w d) a := by
    intro d
    rw [hP (S.w d) (h_det_eq d), hg]
    apply div_le_div_of_nonneg_right _ zero_le
    exact mul_le_mul' (mul_le_mul' (hj _) (hk _))
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (pairwise_wronskian D a q.1 q.2)) (Finset.mem_univ q))
  have hlg : ∀ d, log_cubed_bound (min_pair_ratio (S.w d) b * pair_sup D (S.w d) a) = log_cubed_bound (S.w d g) := by
    intro d
    have hfl : lex_real_proj_mul_hom (min_pair_ratio (S.w d) b * pair_sup D (S.w d) a) =
        lex_real_proj_mul_hom (min_pair_ratio S.base_valuation b * pair_sup D S.base_valuation a) := by
      rw [map_mul, map_mul, ← commutes_with_proj_2, ← commutes_with_proj_2, ← commutes_with_proj_3,
        ← commutes_with_proj_3, dir_weight_map_eq]
    calc log_cubed_bound (min_pair_ratio (S.w d) b * pair_sup D (S.w d) a)
        = log_cubed_bound (lex_real_proj_mul_hom (min_pair_ratio (S.w d) b * pair_sup D (S.w d) a)) := (lex_real_proj_preserves_val _).symm
      _ = log_cubed_bound (lex_real_proj_mul_hom (min_pair_ratio S.base_valuation b * pair_sup D S.base_valuation a)) := by rw [hfl]
      _ = log_cubed_bound (S.base_valuation g) := by rw [lex_real_proj_preserves_val, hg0]
      _ = log_cubed_bound (S.w d g) := (S.size d g).symm
  have specialized_chart_implication : ∀ d, valuation_int_part (min_pair_ratio (S.w d) b * pair_sup D (S.w d) a) ≤ valuation_int_part (S.w d g) := by
    intro d
    have h_weight_eq_4 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hgne
    have h_divides : min_pair_ratio (S.w d) b * pair_sup D (S.w d) a ≠ 0 := fun h =>
      h_weight_eq_4 (le_antisymm (h ▸ hgd d) zero_le)
    exact (gamma_order_anti_lex h_weight_eq_4 h_divides (hlg d).symm).mp (hgd d)
  have hnn : ∀ d, 0 ≤ valuation_int_part (S.w d g) := fun d => le_trans (h_le_submodule d (hx d)) (specialized_chart_implication d)
  intro d
  exact le_antisymm (valuation_zero_when_nonneg S g hnn d ▸ specialized_chart_implication d) (h_le_submodule d (hx d))

end value_group_decomposition_and_root_selection

theorem value_group_decomposition_and_root_selection : valuation_family_structure choice_flat_negation := by
  intro polynomial_evaluation_main_result h_module_ext h_cond_2 K F _ _ _ _ _ D S a z X hz hs ht i morphism_evaluation_at_points hF
  obtain ⟨s, hR, h2, hN⟩ := id morphism_evaluation_at_points
  have hA := value_group_decomposition_and_root_selection.valuation_eighth_power_bounds polynomial_evaluation_main_result h_module_ext h_cond_2 D S a z X hz hs ht i morphism_evaluation_at_points hF s hR h2 hN
  have hB := value_group_decomposition_and_root_selection.root_of_unity_valuation_pair_bound polynomial_evaluation_main_result h_module_ext h_cond_2 D S a z X hz hs ht i morphism_evaluation_at_points hF s hR h2 hN
  have hpos := value_group_decomposition_and_root_selection.equals_X_squared D S.base_valuation S.δ0 _ X h2 hA hB.1 hB.2
  have h_intro_hypothesis := value_group_decomposition_and_root_selection.upper_bound_3 polynomial_evaluation_main_result h_module_ext h_cond_2 D S a z X hz hs ht i morphism_evaluation_at_points hF s hR h2 hN hA hB hpos
  have hS0 := value_group_decomposition_and_root_selection.valuation_of_eq_X_extended polynomial_evaluation_main_result h_module_ext h_cond_2 D S a z X hz hs ht i morphism_evaluation_at_points hF s hR h2 hN hpos h_intro_hypothesis
  have hreg := (lt_or_eq_of_le h_intro_hypothesis).elim
    (fun hlt => value_group_decomposition_and_root_selection.valuation_bounds_over_all_places polynomial_evaluation_main_result h_module_ext h_cond_2 D S a z X hz hs ht i morphism_evaluation_at_points hF s hR h2 hN hA hB hpos h_intro_hypothesis hS0 hlt)
    (fun heq => value_group_decomposition_and_root_selection.shift_invariance_valuation_bounds polynomial_evaluation_main_result h_module_ext h_cond_2 D S a z X hz hs ht i morphism_evaluation_at_points hF s hR h2 hN hA hB hpos h_intro_hypothesis hS0 heq)
  have hM := value_group_decomposition_and_root_selection.main_negation_under_height_bounds polynomial_evaluation_main_result h_module_ext h_cond_2 D S a z X hz hs ht i morphism_evaluation_at_points hF s hR h2 hN hA hB hpos h_intro_hypothesis hS0 hreg
  refine ⟨hM, value_group_decomposition_and_root_selection.valuation_equality_and_delta_bounds polynomial_evaluation_main_result h_module_ext h_cond_2 D S a z X hz hs ht i morphism_evaluation_at_points hF s hR h2 hN, fun h_le_submodule => ?_⟩
  have hx : ∀ d, case_split_max_value D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2 := fun d =>
    le_antisymm (ht.1.2.2.2 d)
      (value_group_decomposition_and_root_selection.main_lower_bound_value_group_decomposition_and_root_selection polynomial_evaluation_main_result h_module_ext h_cond_2 D S a z X hz hs ht i morphism_evaluation_at_points hF s hR h2 hN hA hB hpos h_intro_hypothesis hS0 hreg hM h_le_submodule d)
  exact fun d => ⟨hx d,
    value_group_decomposition_and_root_selection.derivation_valuation_zero_under_regularity polynomial_evaluation_main_result h_module_ext h_cond_2 D S a z X hz hs ht i morphism_evaluation_at_points hF s hR h2 hN hA hB hpos h_intro_hypothesis hS0 hreg hM h_le_submodule hx d⟩

end bounded_height_framework.valuation_family_main_theorem
