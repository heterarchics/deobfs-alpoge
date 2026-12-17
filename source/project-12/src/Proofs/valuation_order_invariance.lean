import Proofs.diophantine_valuation_bounds
set_option maxHeartbeats 1000000

noncomputable section

namespace bounded_height_framework.valuation_family_main_theorem

open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework IntermediateField

namespace valuation_order_invariance_and_selection


theorem valuation_strict_mono_under_equal_image {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (specialized_chart_implication : valuation_int_part x = valuation_int_part y) (h : x < y) : log_cubed_bound x < log_cubed_bound y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at specialized_chart_implication ⊢
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt] at h
  have h2 : (ofLex (Multiplicative.toAdd x')).2 = (ofLex (Multiplicative.toAdd y')).2 := by omega
  rcases Prod.Lex.lt_iff.mp h with h | ⟨_, h⟩
  · exact h
  · exact absurd h2 (ne_of_lt h)

theorem gamma_lt_via_norm {x y : Γ} (hy : y ≠ 0) (h : log_cubed_bound x < log_cubed_bound y) (hx : x ≠ 0) : x < y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [log_cubed_bound, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt]
  exact Prod.Lex.lt_iff.mpr (Or.inl h)

theorem valuation_order_respects_height {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) {x y : F} (h : S.base_valuation x < S.base_valuation y) (d : S.Dir) : S.w d x < S.w d y := by
  have hy0 : S.base_valuation y ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
  have hy : y ≠ 0 := fun h' => hy0 (by simp [h'])
  have hdy : S.w d y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  by_cases hx : x = 0
  · subst hx; simpa using zero_lt_iff.mpr hdy
  have hx0 : S.base_valuation x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  have hl := valuation_strict_mono_under_equal_image hx0 hy0 (by rw [S.valuation_int_zero, S.valuation_int_zero]) h
  rw [← S.size d x, ← S.size d y] at hl
  exact gamma_lt_via_norm hdy hl ((Valuation.ne_zero_iff _).mpr hx)

theorem le_of_tendsto_const {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (e : S.Dir → Γ) (g : F) (k : ℕ)
    (hd : ∀ d, ∃ H, S.w d H * norm_sup (S.w d) a ^ k ≤ e d ∧ S.base_valuation (g - H) < S.base_valuation g) :
    ∀ d, S.w d g * norm_sup (S.w d) a ^ k ≤ e d := by
  intro d
  obtain ⟨H, hH, hc⟩ := hd d
  have h1 := valuation_order_respects_height S hc d
  have h2 : S.w d g ≤ max (S.w d H) (S.w d (g - H)) := by
    simpa using Valuation.map_add (S.w d) H (g - H)
  rcases le_max_iff.mp h2 with h | h
  · exact le_trans (mul_le_mul_left h _) hH
  · exact absurd h (not_le.mpr h1)

theorem fin_four_sup_equals_nested_max {b : Fin 4 → Γ} : Finset.univ.sup b = max (max (b 0) (b 1)) (max (b 2) (b 3)) := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => by fin_cases i <;> simp
  · exact max_le (max_le (Finset.le_sup (Finset.mem_univ 0)) (Finset.le_sup (Finset.mem_univ 1)))
      (max_le (Finset.le_sup (Finset.mem_univ 2)) (Finset.le_sup (Finset.mem_univ 3)))

theorem zeta_valuation_trivial {F : Type} [Field F] (v : Valuation F Γ) {ζ : F} (hζ : ζ ^ 8 = -1) : v ζ = 1 := by
  have h : v ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
  rcases lt_trichotomy (v ζ) 1 with h1 | h1 | h1
  · exact absurd h (ne_of_lt (pow_lt_one₀ zero_le h1 (by norm_num)))
  · exact h1
  · exact absurd h (ne_of_gt (one_lt_pow₀ h1 (by norm_num)))

theorem valuation_invariant_under_cyclic_permutation {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F) (k : Fin 4) :
    norm_sup v (four_permutations k c) = norm_sup v c := by
  fin_cases k <;> simp [four_permutations, swap_last_two, norm_sup, fin_four_sup_equals_nested_max, max_comm, max_left_comm]

theorem valuation_invariant_under_specific_transform {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F) {ζ : F} (hζ : v ζ = 1)
    (q : Fin 3 × Bool) : norm_sup v (permuted_b a ζ q) = norm_sup v a := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two, norm_sup, fin_four_sup_equals_nested_max, hζ, max_comm, max_left_comm]

def select_derivation_by_valuation_comparison {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ)
    (δ : F → F) (c : Fin 4 → F) : F :=
  if v (c 0) = norm_sup v c then def_valuation_family_main_theorem_4 D δ c else if v (c 2) = norm_sup v c then def_valuation_family_main_theorem_5 D δ c
  else def_valuation_family_main_theorem_5 D δ ![c 0, c 2, c 1, c 3]

theorem valuation_factorization_via_selection {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) : Le_one_valuation_le_one D v δ c = norm_sup v c * v (select_derivation_by_valuation_comparison D v δ c) := by
  unfold Le_one_valuation_le_one select_derivation_by_valuation_comparison; split_ifs <;> rfl

theorem exists_k_equiv_cyclic_shift {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) : ∃ k, sup_of_transformed_values D v δ c = Le_one_valuation_le_one D v δ (four_permutations k c) := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => Le_one_valuation_le_one D v δ (four_permutations k c))
  exact ⟨k, hk⟩


theorem antitone_on_equal_lead {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : log_cubed_bound x = log_cubed_bound y) (h : x ≤ y) :
    valuation_int_part y ≤ valuation_int_part x := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le] at h
  rcases Prod.Lex.le_iff.mp h with h | ⟨_, h⟩
  · exact absurd hl (ne_of_lt h)
  · omega

theorem eq_of_equal_lead_and_tail {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : log_cubed_bound x = log_cubed_bound y)
    (ho : valuation_int_part x = valuation_int_part y) : x = y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  have h : x' = y' := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    exact Prod.ext hl (by omega)
  rw [h]

theorem valuation_le_max_of_tuple {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F) (j : Fin 4) :
    v (a j) ≤ norm_sup v a :=
  Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ j)

theorem max_valuation_component_equality {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (e : S.Dir → Γ) (E : Γ) (g : F)
    (k : ℕ) (hk : 0 < k) (h_nonneg_7 : E < S.base_valuation g * norm_sup S.base_valuation a ^ k)
    (hle : ∀ d, e d ≤ S.base_valuation g * norm_sup S.base_valuation a ^ k)
    (group_convolution_form : ∀ d, S.w d g * norm_sup (S.w d) a ^ k ≤ max (e d) E)
    (i : Fin 4) (hi : S.base_valuation (a i) = norm_sup S.base_valuation a) (d : S.Dir) :
    S.w d (a i) = norm_sup (S.w d) a ∧ e d = S.base_valuation g * norm_sup S.base_valuation a ^ k := by
  have valuation_bound_submodule_2 : S.base_valuation g * norm_sup S.base_valuation a ^ k ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h_nonneg_7)
  have hg : g ≠ 0 := by
    rintro rfl
    exact valuation_bound_submodule_2 (by simp)
  have hgi : g * a i ^ k ≠ 0 := mul_ne_zero hg (pow_ne_zero _ (ha i))
  have hw0 : S.base_valuation (g * a i ^ k) = S.base_valuation g * norm_sup S.base_valuation a ^ k := by rw [map_mul, map_pow, hi]
  have val_eq_3 : valuation_int_part (S.base_valuation g * norm_sup S.base_valuation a ^ k) = 0 := by rw [← hw0]; exact S.valuation_int_zero _
  have hM : ∀ d, S.w d (g * a i ^ k) ≤ S.w d g * norm_sup (S.w d) a ^ k := by
    intro d
    rw [map_mul, map_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le (valuation_le_max_of_tuple _ a i) k) zero_le
  have hP : ∀ d, S.w d (g * a i ^ k) ≤ S.base_valuation g * norm_sup S.base_valuation a ^ k := fun d =>
    le_trans (hM d) (le_trans (group_convolution_form d) (max_le (hle d) h_nonneg_7.le))
  have hpos : ∀ d, 0 ≤ valuation_int_part (S.w d (g * a i ^ k)) := by
    intro d
    have h := antitone_on_equal_lead ((Valuation.ne_zero_iff _).mpr hgi) valuation_bound_submodule_2
      (by rw [S.size, hw0]) (hP d)
    rwa [val_eq_3] at h
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ d, valuation_int_part (S.w d (g * a i ^ k)) = 0 := by
    have hs := S.sum (g * a i ^ k)
    have hf := S.fin (g * a i ^ k)
    intro d
    by_contra kernel_nonzero_3
    rw [finsum_eq_sum _ hf] at hs
    have hmem : d ∈ hf.toFinset := by simpa using kernel_nonzero_3
    exact kernel_nonzero_3 ((Finset.sum_eq_zero_iff_of_nonneg (fun d _ => hpos d)).mp hs d hmem)
  have hPN : S.w d (g * a i ^ k) = S.base_valuation g * norm_sup S.base_valuation a ^ k :=
    eq_of_equal_lead_and_tail ((Valuation.ne_zero_iff _).mpr hgi) valuation_bound_submodule_2 (by rw [S.size, hw0])
      (by rw [house_zero_eq_zero_house_function_and_theta_polynomials, val_eq_3])
  have hMN : S.w d g * norm_sup (S.w d) a ^ k = S.base_valuation g * norm_sup S.base_valuation a ^ k :=
    le_antisymm (le_trans (group_convolution_form d) (max_le (hle d) h_nonneg_7.le)) (hPN ▸ hM d)
  refine ⟨?_, ?_⟩
  · apply le_antisymm (valuation_le_max_of_tuple _ a i)
    have hgd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
    have h2 : S.w d g * S.w d (a i) ^ k = S.w d g * norm_sup (S.w d) a ^ k := by
      rw [← map_pow, ← map_mul, hPN, hMN]
    exact le_of_pow_le_pow_left₀ (Nat.pos_iff_ne_zero.mp hk) zero_le
      (mul_left_cancel₀ hgd h2).symm.le
  · apply le_antisymm (hle d)
    have h3 := group_convolution_form d
    rw [hMN] at h3
    rcases le_max_iff.mp h3 with h | h
    · exact h
    · exact absurd h (not_le.mpr h_nonneg_7)

theorem negation_and_uniform_e_under_zero_tail {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (e : S.Dir → Γ) (E : Γ) (g : F)
    (k : ℕ) (hk : 0 < k) (hE : valuation_int_part E = 0) (h_nonneg_7 : E < S.base_valuation g * norm_sup S.base_valuation a ^ k)
    (hle : ∀ d, e d ≤ S.base_valuation g * norm_sup S.base_valuation a ^ k)
    (group_convolution_form : ∀ d, S.w d g * norm_sup (S.w d) a ^ k ≤ max (e d) E) :
    ¬ row_op_closed_property S a ∧ ∀ d, e d = S.base_valuation g * norm_sup S.base_valuation a ^ k := by
  refine ⟨?_, fun d => ?_⟩
  · rintro ⟨i, j, hi, hj⟩
    obtain ⟨c, hc⟩ := S.regular (a j / a i) (fun d => by
      rw [map_div₀, (max_valuation_component_equality S a ha e E g k hk h_nonneg_7 hle group_convolution_form i hi d).1]
      exact div_le_one_of_le₀ (valuation_le_max_of_tuple _ a j) zero_le)
    exact hj c hc
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.base_valuation (a i))
    exact (max_valuation_component_equality S a ha e E g k hk h_nonneg_7 hle group_convolution_form i hi.symm d).2

theorem difference_of_expansion {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (φ : F) (a : Fin 4 → F) (k : Fin 4) :
    scaled_cross_difference D δ' a k - scaled_cross_difference D δ a k = 4 * (
      (δ' (a (k.succAbove 0)) - δ (a (k.succAbove 0)) - φ * D (a (k.succAbove 0))) *
        pairwise_wronskian D a (k.succAbove 1) (k.succAbove 2) -
      (δ' (a (k.succAbove 1)) - δ (a (k.succAbove 1)) - φ * D (a (k.succAbove 1))) *
        pairwise_wronskian D a (k.succAbove 0) (k.succAbove 2) +
      (δ' (a (k.succAbove 2)) - δ (a (k.succAbove 2)) - φ * D (a (k.succAbove 2))) *
        pairwise_wronskian D a (k.succAbove 0) (k.succAbove 1)) := by
  simp only [scaled_cross_difference, three_by_three_determinant_minor, pairwise_wronskian, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, Fin.succ_zero_eq_one]
  ring

theorem valuation_bound_valuation_order_invariance_and_selection_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (a : Fin 4 → F) (i j : Fin 4) :
    v (pairwise_wronskian D a i j) ≤ pair_sup D v a * norm_sup v a ^ 2 := by
  by_cases h0 : norm_sup v a = 0
  · have ha : ∀ l, a l = 0 := fun l => by
      have : v (a l) ≤ norm_sup v a := Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ l)
      rw [h0] at this
      exact (Valuation.zero_iff v).mp (le_antisymm this zero_le)
    simp [pairwise_wronskian, ha]
  · rw [pair_sup, div_mul_cancel₀ _ (pow_ne_zero _ h0)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (pairwise_wronskian D a q.1 q.2))
      (Finset.mem_univ (i, j))

theorem valuation_product_bound_valuation_order_invariance_and_selection {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ δ' : F → F) (φ : F) (a : Fin 4 → F)
    (h : ∀ i, v (δ' (a i) - δ (a i) - φ * D (a i)) ≤ v 2 * v (a i)) (i j l : Fin 4) :
    v ((δ' (a i) - δ (a i) - φ * D (a i)) * pairwise_wronskian D a j l) ≤ v 2 * (pair_sup D v a * norm_sup v a ^ 3) := by
  rw [Valuation.map_mul]
  have hi : v (a i) ≤ norm_sup v a := Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ i)
  calc v (δ' (a i) - δ (a i) - φ * D (a i)) * v (pairwise_wronskian D a j l)
      ≤ (v 2 * norm_sup v a) * (pair_sup D v a * norm_sup v a ^ 2) :=
        mul_le_mul' (le_trans (h i) (mul_le_mul_right hi _)) (valuation_bound_valuation_order_invariance_and_selection_2 D v a j l)
    _ = v 2 * (pair_sup D v a * norm_sup v a ^ 3) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem valuation_difference_bound_valuation_order_invariance_and_selection {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ δ' : F → F) (φ : F) (a : Fin 4 → F)
    (h : ∀ i, v (δ' (a i) - δ (a i) - φ * D (a i)) ≤ v 2 * v (a i)) (k : Fin 4) :
    v (scaled_cross_difference D δ' a k - scaled_cross_difference D δ a k) ≤ v 8 * (pair_sup D v a * norm_sup v a ^ 3) := by
  rw [difference_of_expansion D δ δ' φ a k, Valuation.map_mul]
  have z_sub_x_ne_zero : v 8 = v 4 * v 2 := by rw [← Valuation.map_mul]; norm_num
  rw [z_sub_x_ne_zero, mul_assoc (v 4)]
  refine mul_le_mul_right (α := Γ) ?_ _
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (valuation_product_bound_valuation_order_invariance_and_selection D v δ δ' φ a h _ _ _))
  refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_) <;>
    exact valuation_product_bound_valuation_order_invariance_and_selection D v δ δ' φ a h _ _ _

theorem no_strictly_smaller_component_valuation_order_invariance_and_selection {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (v : Valuation F Γ) {a : Fin 4 → F} (hs : sub_equiv_inductive D a) (j : Fin 4)
    (h : ∀ i, i ≠ j → v (a i) < norm_sup v a) : False := by
  obtain ⟨k, -, hk⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => v (a i))
  have hN : norm_sup v a = v (a k) := hk
  have hkj : k = j := by
    by_contra kernel_nonzero_3
    exact lt_irrefl _ (hN ▸ h k kernel_nonzero_3)
  subst hkj
  have hp : ∀ i, i ≠ k → v (a i ^ 8) < v (a k ^ 8) := fun i hi => by
    rw [map_pow, map_pow, ← hN]
    exact pow_lt_pow_left₀ (h i hi) zero_le (by norm_num)
  have he := hs.eq
  obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  · have e : a 0 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 3 ^ 8 := by linear_combination he
    have := v.map_sub_lt (v.map_add_lt (hp 1 (by decide)) (hp 2 (by decide))) (hp 3 (by decide))
    rw [← e] at this
    exact lt_irrefl _ this
  · have e : a 1 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 2 ^ 8 := by linear_combination -he
    have := v.map_sub_lt (v.map_add_lt (hp 0 (by decide)) (hp 3 (by decide))) (hp 2 (by decide))
    rw [← e] at this
    exact lt_irrefl _ this
  · have e : a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 1 ^ 8 := by linear_combination -he
    have := v.map_sub_lt (v.map_add_lt (hp 0 (by decide)) (hp 3 (by decide))) (hp 1 (by decide))
    rw [← e] at this
    exact lt_irrefl _ this
  · have e : a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 0 ^ 8 := by linear_combination he
    have := v.map_sub_lt (v.map_add_lt (hp 1 (by decide)) (hp 2 (by decide))) (hp 0 (by decide))
    rw [← e] at this
    exact lt_irrefl _ this

theorem components_below_max {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F) {ζ : F}
    (hζ : v ζ = 1) (hN : 0 < norm_sup v a) (q : Fin 3 × Bool) (hq : term_qmmesj v (permuted_b a ζ q) < 1) :
    v (permuted_b a ζ q 0) < norm_sup v a ∧ v (permuted_b a ζ q 1) < norm_sup v a := by
  unfold term_qmmesj at hq
  rw [valuation_invariant_under_specific_transform v a hζ q, div_lt_one₀ hN, max_lt_iff] at hq
  exact hq

theorem index_uniqueness {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hs : sub_equiv_inductive D a)
    (q q' : Fin 3 × Bool) (hq : term_qmmesj v (permuted_b a ζ q) < 1) (hq' : term_qmmesj v (permuted_b a ζ q') < 1) : q = q' := by
  have hz := zeta_valuation_trivial v hζ
  have hN : 0 < norm_sup v a :=
    lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr (hs.ne 0)))
    (Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ 0))
  have h := components_below_max v a hz hN q hq
  have h' := components_below_max v a hz hN q' hq'
  have key := no_strictly_smaller_component_valuation_order_invariance_and_selection v hs
  obtain ⟨i, s⟩ := q
  obtain ⟨i', s'⟩ := q'
  fin_cases i <;> cases s <;> fin_cases i' <;> cases s' <;>
    simp [permuted_b, conditional_swap, flat_case_split, swap_last_two, map_mul, hz] at h h' ⊢ <;>
    obtain ⟨h0, h1⟩ := h <;> obtain ⟨h2, h3⟩ := h' <;>
    first
    | (refine (key 0 ?_).elim; intro i hi
       fin_cases i <;> first | exact absurd rfl hi | assumption)
    | (refine (key 1 ?_).elim; intro i hi
       fin_cases i <;> first | exact absurd rfl hi | assumption)
    | (refine (key 2 ?_).elim; intro i hi
       fin_cases i <;> first | exact absurd rfl hi | assumption)
    | (refine (key 3 ?_).elim; intro i hi
       fin_cases i <;> first | exact absurd rfl hi | assumption)

theorem char_zero_inherits {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    CharZero F :=
  charZero_of_injective_algebraMap (algebraMap K F).injective

theorem valuation_nat_le_one_valuation_order_invariance_and_selection {F : Type} [Field F] (v : Valuation F Γ) (n : ℕ) : v (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact le_trans (Valuation.map_add _ _ _) (max_le ih (le_of_eq (map_one v)))

theorem algebraic_identity_eighth_powers_valuation_order_invariance_and_selection {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (h : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    a 2 ^ 7 * a 1 * pairwise_wronskian D a 2 3 - a 0 ^ 7 * a 3 * pairwise_wronskian D a 0 1 = diff_eighth_powers a * pairwise_wronskian D a 1 3 := by
  have := char_zero_inherits (K := K) (F := F)
  have hD := congrArg D h
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hD
  have hD' : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
    have z_sub_x_ne_zero : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ z_sub_x_ne_zero
    norm_num at hD
    linear_combination hD
  simp only [pairwise_wronskian, diff_eighth_powers]
  linear_combination (-(a 1) * D (a 3)) * h + (a 1 * a 3) * hD'

theorem valuation_x8_minus1_implies_x_minus1 {F : Type} [Field F] (v : Valuation F Γ) (h2 : v 2 < 1) (x : F)
    (hx : v (x ^ 8 - 1) < 1) : v (x - 1) < 1 := by
  by_contra hy
  rw [not_lt] at hy
  have hpos : (0 : Γ) < v (x - 1) := lt_of_lt_of_le zero_lt_one hy
  have hk : ∀ (n k : ℕ), k ≤ 7 → v ((n : F) * (x - 1) ^ k) ≤ v (x - 1) ^ 7 := by
    intro n k hk
    rw [Valuation.map_mul, map_pow]
    calc v (n : F) * v (x - 1) ^ k ≤ 1 * v (x - 1) ^ k :=
          mul_le_mul_left (valuation_nat_le_one_valuation_order_invariance_and_selection v n) _
      _ = v (x - 1) ^ k := one_mul _
      _ ≤ v (x - 1) ^ 7 := pow_le_pow_right₀ hy hk
  have hP : v ((4 : ℕ) * (x - 1) ^ 7 + (14 : ℕ) * (x - 1) ^ 6 + (28 : ℕ) * (x - 1) ^ 5 +
      (35 : ℕ) * (x - 1) ^ 4 + (28 : ℕ) * (x - 1) ^ 3 + (14 : ℕ) * (x - 1) ^ 2 +
      (4 : ℕ) * (x - 1) ^ 1) ≤ v (x - 1) ^ 7 := by
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (hk _ _ (by norm_num)))
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (hk _ _ (by norm_num)))
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (hk _ _ (by norm_num)))
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (hk _ _ (by norm_num)))
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (hk _ _ (by norm_num)))
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (hk _ _ (by norm_num)))
    exact hk _ _ (by norm_num)
  have he : (x - 1) ^ 8 = (x ^ 8 - 1) - 2 * ((4 : ℕ) * (x - 1) ^ 7 + (14 : ℕ) * (x - 1) ^ 6 +
      (28 : ℕ) * (x - 1) ^ 5 + (35 : ℕ) * (x - 1) ^ 4 + (28 : ℕ) * (x - 1) ^ 3 +
      (14 : ℕ) * (x - 1) ^ 2 + (4 : ℕ) * (x - 1) ^ 1) := by
    push_cast; ring
  have h7 : v (x - 1) ^ 7 ≤ v (x - 1) ^ 8 := pow_le_pow_right₀ hy (by norm_num)
  have h1 : 1 ≤ v (x - 1) ^ 8 := one_le_pow₀ hy
  have hlt : v ((x - 1) ^ 8) < v (x - 1) ^ 8 := by
    rw [he]
    refine Valuation.map_sub_lt _ (lt_of_lt_of_le hx h1) ?_
    rw [Valuation.map_mul]
    calc v 2 * _ ≤ v 2 * v (x - 1) ^ 7 := mul_le_mul_right hP _
      _ < 1 * v (x - 1) ^ 7 := by
          apply mul_lt_mul_of_pos_right h2 (pow_pos hpos 7)
      _ = v (x - 1) ^ 7 := one_mul _
      _ ≤ v (x - 1) ^ 8 := h7
  rw [map_pow] at hlt
  exact lt_irrefl _ hlt

theorem norm_invariant_under_valuation_order_invariance_and_selection_2 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F) :
    norm_sup v (swap_last_two c) = norm_sup v c := by
  simpa [four_permutations] using valuation_invariant_under_cyclic_permutation v c 2

theorem invariant_under_valuation_order_invariance_and_selection_2_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (c : Fin 4 → F) :
    cross_pair_norm D v (swap_last_two c) = cross_pair_norm D v c := by
  simp only [cross_pair_norm, norm_invariant_under_valuation_order_invariance_and_selection_2]
  rw [max_comm]
  rfl

theorem invariant_under_valuation_order_invariance_and_selection_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (c : Fin 4 → F) :
    pair_sup D v (swap_last_two c) = pair_sup D v c := by
  have h : ∀ i j, pairwise_wronskian D (swap_last_two c) i j = pairwise_wronskian D c (i + 2) (j + 2) := by
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  have h4 : ∀ i : Fin 4, i + 2 + 2 = i := by decide
  simp only [pair_sup, norm_invariant_under_valuation_order_invariance_and_selection_2]
  congr 1
  apply le_antisymm
  · apply Finset.sup_le
    intro q _
    rw [h]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (pairwise_wronskian D c q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))
  · apply Finset.sup_le
    intro q _
    have e : pairwise_wronskian D c q.1 q.2 = pairwise_wronskian D (swap_last_two c) (q.1 + 2) (q.2 + 2) := by rw [h, h4, h4]
    rw [e]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (pairwise_wronskian D (swap_last_two c) q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))

theorem pair_determines_element_valuation_order_invariance_and_selection {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : log_cubed_bound x = log_cubed_bound y)
    (ho : valuation_int_part x = valuation_int_part y) : x = y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  have h : ofLex (Multiplicative.toAdd x') = ofLex (Multiplicative.toAdd y') :=
    Prod.ext hl (by omega)
  rw [ofLex_inj] at h
  rw [Multiplicative.toAdd.injective h]

theorem w_d_2_equals_2 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) : S.w d 2 = S.base_valuation 2 := by
  have := char_zero_inherits (K := K) (F := F)
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  apply pair_determines_element_valuation_order_invariance_and_selection ((Valuation.ne_zero_iff _).mpr h2)
    ((Valuation.ne_zero_iff _).mpr h2) (S.size d 2)
  rw [S.valuation_int_zero, e, S.const]

theorem norm_invariant_under_valuation_order_invariance_and_selection_3 {F : Type} [Field F] (v : Valuation F Γ) (s : Bool) (c : Fin 4 → F) :
    norm_sup v (conditional_swap s c) = norm_sup v c := by
  cases s <;> simp [conditional_swap, norm_invariant_under_valuation_order_invariance_and_selection_2]

theorem invariant_under_valuation_order_invariance_and_selection_3_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (s : Bool) (c : Fin 4 → F) :
    cross_pair_norm D v (conditional_swap s c) = cross_pair_norm D v c := by
  cases s <;> simp [conditional_swap, invariant_under_valuation_order_invariance_and_selection_2_2]

theorem invariant_under_valuation_order_invariance_and_selection_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (s : Bool) (c : Fin 4 → F) :
    pair_sup D v (conditional_swap s c) = pair_sup D v c := by
  cases s <;> simp [conditional_swap, invariant_under_valuation_order_invariance_and_selection_2]

theorem exists_good_direction_with_bound (hC : Choice) (hT : choice_nonvanishing) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (q : Fin 3 × Bool)
    (hq : def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q)) (d : S.Dir) :
    ∃ s, def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (q.1, s)) ∧
      case_split_companion_value D (S.w d) (S.δ d) a (algebraMap K F z) =
        conditional_bound_or_sup D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (q.1, s)) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨s, hs'⟩ := ((hT K F D S a z X hz hs).2 d).2.2 q.1 ⟨q.2, hq⟩
  have h2 : S.w d 2 < 1 := by rw [w_d_2_equals_2]; exact S.small
  exact ⟨s, hs', ((hC K F D (S.w d) (S.δ d) a _ h2 (S.ap d) hζ hs (q.1, s)).2 hs').2.1⟩

theorem valuation_bound_on_ratio {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (c : Fin 4 → F) (j : Fin 4)
    (hj : v (c j) = norm_sup v c) (p : F) (hp : p = pairwise_wronskian D c 0 1 ∨ p = pairwise_wronskian D c 2 3) (i i' : Fin 4) :
    v (p * pairwise_wronskian D c i i' / c j ^ 6) * norm_sup v c ^ 2 ≤ cross_pair_norm D v c * pair_sup D v c := by
  by_cases h0 : norm_sup v c = 0
  · rw [h0]; simp
  have hp1 : v p ≤ max (v (pairwise_wronskian D c 0 1)) (v (pairwise_wronskian D c 2 3)) := by
    rcases hp with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hp2 : v (pairwise_wronskian D c i i') ≤ Finset.univ.sup fun q : Fin 4 × Fin 4 => v (pairwise_wronskian D c q.1 q.2) :=
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (pairwise_wronskian D c q.1 q.2)) (Finset.mem_univ (i, i'))
  have e1 : v (p * pairwise_wronskian D c i i' / c j ^ 6) * norm_sup v c ^ 2 =
      v p * v (pairwise_wronskian D c i i') / (norm_sup v c ^ 2 * norm_sup v c ^ 2) := by
    rw [Valuation.map_div, Valuation.map_mul, map_pow, hj, div_mul_eq_mul_div,
      div_eq_div_iff (pow_ne_zero _ h0) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h0))]
    simp only [mul_assoc, ← pow_add, Nat.reduceAdd]
  rw [e1, cross_pair_norm, pair_sup, div_mul_div_comm]
  exact div_le_div_of_nonneg_right (mul_le_mul' hp1 hp2) zero_le'

theorem c3_valuation_equals_min {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (c : Fin 4 → F) (hc : sub_equiv_inductive D c) (hem : term_qmmesj S.base_valuation c < 1) :
    S.base_valuation (c 3) = norm_sup S.base_valuation c ∧ ∀ d, S.w d (c 3) = norm_sup (S.w d) c := by
  have hn : ∀ v : Valuation F Γ,
      norm_sup v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := fun v => fin_four_sup_equals_nested_max
  have hc3 : c 3 ≠ 0 := hc.ne 3
  have hpos : (0 : Γ) < norm_sup S.base_valuation c := by
    rw [hn]
    exact lt_of_lt_of_le ((Valuation.pos_iff _).mpr hc3)
      (le_trans (le_max_right _ _) (le_max_right _ _))
  have height_zero_one_bound : max (S.base_valuation (c 0)) (S.base_valuation (c 1)) < norm_sup S.base_valuation c := (div_lt_one₀ hpos).mp hem
  have hbe : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * hc.eq
  have kronecker_delta_bound_3 : S.base_valuation (c 2 ^ 8 - c 3 ^ 8) < norm_sup S.base_valuation c ^ 8 := by
    rw [hbe]
    refine Valuation.map_sub_lt _ ?_ ?_ <;> rw [map_pow] <;>
      refine pow_lt_pow_left₀ (lt_of_le_of_lt ?_ height_zero_one_bound) zero_le' (by norm_num)
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hm : max (S.base_valuation (c 2)) (S.base_valuation (c 3)) = norm_sup S.base_valuation c := by
    have e := hn S.base_valuation
    rcases le_total (max (S.base_valuation (c 0)) (S.base_valuation (c 1))) (max (S.base_valuation (c 2)) (S.base_valuation (c 3))) with h | h
    · rw [e, max_eq_right h]
    · rw [e, max_eq_left h] at height_zero_one_bound
      exact absurd height_zero_one_bound (lt_irrefl _)
  have h23 : S.base_valuation (c 2) = S.base_valuation (c 3) := by
    by_contra kernel_nonzero_3
    rcases lt_or_gt_of_ne kernel_nonzero_3 with h | h
    · have e : S.base_valuation (c 2 ^ 8 - c 3 ^ 8) = S.base_valuation (c 3) ^ 8 := by
        rw [Valuation.map_sub_eq_of_lt_right _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)), map_pow]
      have ratio_bilinear_derivation_difference : S.base_valuation (c 3) = norm_sup S.base_valuation c := by rw [← hm, max_eq_right (le_of_lt h)]
      rw [e, ratio_bilinear_derivation_difference] at kronecker_delta_bound_3
      exact lt_irrefl _ kronecker_delta_bound_3
    · have e : S.base_valuation (c 2 ^ 8 - c 3 ^ 8) = S.base_valuation (c 2) ^ 8 := by
        rw [Valuation.map_sub_eq_of_lt_left _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)), map_pow]
      have e2 : S.base_valuation (c 2) = norm_sup S.base_valuation c := by rw [← hm, max_eq_left (le_of_lt h)]
      rw [e, e2] at kronecker_delta_bound_3
      exact lt_irrefl _ kronecker_delta_bound_3
  have h3 : S.base_valuation (c 3) = norm_sup S.base_valuation c := by rw [← hm, h23, max_self]
  have h_projection : (0 : Γ) < S.base_valuation (c 3) := (Valuation.pos_iff _).mpr hc3
  have h_x_le_pow8 : S.base_valuation ((c 2 / c 3) ^ 8 - 1) < 1 := by
    have e : (c 2 / c 3) ^ 8 - 1 = (c 2 ^ 8 - c 3 ^ 8) / c 3 ^ 8 := by field_simp
    rw [e, Valuation.map_div, map_pow, div_lt_one₀ (pow_pos h_projection 8), h3]
    exact kronecker_delta_bound_3
  have box_extension_bound := valuation_x8_minus1_implies_x_minus1 S.base_valuation S.small (c 2 / c 3) h_x_le_pow8
  have hlt : S.base_valuation (c 2 - c 3) < S.base_valuation (c 3) := by
    have e : c 2 - c 3 = c 3 * (c 2 / c 3 - 1) := by field_simp
    rw [e, Valuation.map_mul]
    calc S.base_valuation (c 3) * S.base_valuation (c 2 / c 3 - 1) < S.base_valuation (c 3) * 1 :=
          mul_lt_mul_of_pos_left box_extension_bound h_projection
      _ = S.base_valuation (c 3) := mul_one _
  refine ⟨h3, fun d => ?_⟩
  have h_log_sum_two_three : S.w d (c 2) = S.w d (c 3) := Valuation.map_eq_of_sub_lt _ (valuation_order_respects_height S hlt d)
  have h0d : S.w d (c 0) < S.w d (c 3) :=
    valuation_order_respects_height S (lt_of_le_of_lt (le_max_left _ _) (height_zero_one_bound.trans_eq h3.symm)) d
  have h_deriv_ext_alg_closed : S.w d (c 1) < S.w d (c 3) :=
    valuation_order_respects_height S (lt_of_le_of_lt (le_max_right _ _) (height_zero_one_bound.trans_eq h3.symm)) d
  rw [hn, h_log_sum_two_three, max_self, max_eq_right (max_le h0d.le h_deriv_ext_alg_closed.le)]

theorem exists_g_with_power_bound (hC : Choice) (hT : choice_nonvanishing) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (q : Fin 3 × Bool)
    (hq : def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q))
    (lift_zeros_mod_nilpotent : case_split_companion_value D S.base_valuation S.δ0 a (algebraMap K F z) =
      cross_pair_norm D S.base_valuation (permuted_b a (algebraMap K F z) q) * pair_sup D S.base_valuation (permuted_b a (algebraMap K F z) q))
    (g : F) (hg0 : S.base_valuation g * norm_sup S.base_valuation (permuted_b a (algebraMap K F z) q) ^ 2 =
      cross_pair_norm D S.base_valuation (permuted_b a (algebraMap K F z) q) * pair_sup D S.base_valuation (permuted_b a (algebraMap K F z) q))
    (hgd : ∀ d, S.w d g * norm_sup (S.w d) (permuted_b a (algebraMap K F z) q) ^ 2 ≤
      cross_pair_norm D (S.w d) (permuted_b a (algebraMap K F z) q) * pair_sup D (S.w d) (permuted_b a (algebraMap K F z) q))
    (hnd : ∀ d s, def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (q.1, s)) →
      ¬ def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (q.1, s)) ≤
        (S.w d 2 * (term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) (q.1, s)) *
          pair_sup D (S.w d) (permuted_b a (algebraMap K F z) (q.1, s))) ^ 2) ^ 2 →
      cross_pair_norm D (S.w d) (permuted_b a (algebraMap K F z) q) * pair_sup D (S.w d) (permuted_b a (algebraMap K F z) q) ≤
        max (sup_of_transformed_values D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (q.1, s))) (S.base_valuation 2 * X)) :
    ∃ (g : F) (k : ℕ), 0 < k ∧ S.base_valuation g * norm_sup S.base_valuation a ^ k = case_split_companion_value D S.base_valuation S.δ0 a (algebraMap K F z) ∧
      ∀ d, S.w d g * norm_sup (S.w d) a ^ k ≤
        max (case_split_companion_value D (S.w d) (S.δ d) a (algebraMap K F z)) (S.base_valuation 2 * X) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hA : ∀ v : Valuation F Γ, norm_sup v a = norm_sup v (permuted_b a (algebraMap K F z) q) :=
    fun v => (valuation_invariant_under_specific_transform v a (zeta_valuation_trivial v hζ) q).symm
  refine ⟨g, 2, by norm_num, by rw [lift_zeros_mod_nilpotent, hA, hg0], fun d => ?_⟩
  rw [hA]
  obtain ⟨s, h_has_fderiv_2, multi_index_state_construction⟩ := exists_good_direction_with_bound hC hT K F D S a z X hz hs q hq d
  have hb := hgd d
  rw [multi_index_state_construction, conditional_bound_or_sup]
  split_ifs with h_intro_hypothesis
  · have hnn : cross_pair_norm D (S.w d) (permuted_b a (algebraMap K F z) (q.1, s)) *
        pair_sup D (S.w d) (permuted_b a (algebraMap K F z) (q.1, s)) =
        cross_pair_norm D (S.w d) (permuted_b a (algebraMap K F z) q) * pair_sup D (S.w d) (permuted_b a (algebraMap K F z) q) := by
      have e : permuted_b a (algebraMap K F z) (q.1, s) = conditional_swap s (flat_case_split (algebraMap K F z) q.1 a) := rfl
      have e' : permuted_b a (algebraMap K F z) q = conditional_swap q.2 (flat_case_split (algebraMap K F z) q.1 a) := rfl
      rw [e, e', invariant_under_valuation_order_invariance_and_selection_3_2, invariant_under_valuation_order_invariance_and_selection_3, invariant_under_valuation_order_invariance_and_selection_3_2, invariant_under_valuation_order_invariance_and_selection_3]
    rw [hnn]
    exact le_trans hb (le_max_left _ _)
  · exact le_trans hb (hnd d s h_has_fderiv_2 h_intro_hypothesis)

theorem exists_g_with_valuation_identity {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (c : Fin 4 → F) (hc : sub_equiv_inductive D c) (j : Fin 4)
    (hj0 : S.base_valuation (c j) = norm_sup S.base_valuation c) (h_j_def : ∀ d, S.w d (c j) = norm_sup (S.w d) c) :
    ∃ g : F, S.base_valuation g * norm_sup S.base_valuation c ^ 2 = cross_pair_norm D S.base_valuation c * pair_sup D S.base_valuation c ∧
      ∀ d, S.w d g * norm_sup (S.w d) c ^ 2 ≤ cross_pair_norm D (S.w d) c * pair_sup D (S.w d) c := by
  obtain ⟨p, hp, h_selector_def⟩ : ∃ p, (p = pairwise_wronskian D c 0 1 ∨ p = pairwise_wronskian D c 2 3) ∧
      S.base_valuation p = max (S.base_valuation (pairwise_wronskian D c 0 1)) (S.base_valuation (pairwise_wronskian D c 2 3)) := by
    rcases le_total (S.base_valuation (pairwise_wronskian D c 0 1)) (S.base_valuation (pairwise_wronskian D c 2 3)) with h | h
    · exact ⟨_, Or.inr rfl, (max_eq_right h).symm⟩
    · exact ⟨_, Or.inl rfl, (max_eq_left h).symm⟩
  obtain ⟨r, -, hr⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.base_valuation (pairwise_wronskian D c q.1 q.2))
  refine ⟨p * pairwise_wronskian D c r.1 r.2 / c j ^ 6, ?_,
    fun d => valuation_bound_on_ratio D (S.w d) c j (h_j_def d) p hp r.1 r.2⟩
  have h0 : norm_sup S.base_valuation c ≠ 0 := by
    rw [← hj0]; exact (Valuation.ne_zero_iff _).mpr (hc.ne j)
  rw [cross_pair_norm, pair_sup, hr, ← h_selector_def, Valuation.map_div, Valuation.map_mul, map_pow, hj0,
    div_mul_div_comm, div_mul_eq_mul_div,
    div_eq_div_iff (pow_ne_zero _ h0) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h0))]
  simp only [mul_assoc, ← pow_add, Nat.reduceAdd]

theorem valuation_xn_minus1 {F : Type} [Field F] (v : Valuation F Γ) (x : F)
    (hx : v (x - 1) < 1) (n : ℕ) : v (x ^ n - 1) < 1 := by
  have h1 : v x = 1 := by
    have := Valuation.map_eq_of_sub_lt v (x := (1 : F)) (y := x) (by rwa [map_one])
    rwa [map_one] at this
  rw [← geom_sum_mul, Valuation.map_mul]
  have hs : v (∑ i ∈ Finset.range n, x ^ i) ≤ 1 :=
    Valuation.map_sum_le v fun i _ => by rw [map_pow, h1, one_pow]
  calc v (∑ i ∈ Finset.range n, x ^ i) * v (x - 1) ≤ 1 * v (x - 1) := mul_le_mul_left hs _
    _ < 1 := by rw [one_mul]; exact hx

theorem valuation_x_minus_y_bound {F : Type} [Field F] (v : Valuation F Γ) (x y : F) (hy : y ≠ 0)
    (h : v (x / y - 1) < 1) : v (x - y) < v y := by
  have boolean_component_weight : (0 : Γ) < v y := (Valuation.pos_iff _).mpr hy
  have e : x - y = y * (x / y - 1) := by field_simp
  rw [e, Valuation.map_mul]
  calc v y * v (x / y - 1) < v y * 1 := mul_lt_mul_of_pos_left h boolean_component_weight
    _ = v y := mul_one _

theorem valuation_eighth_power_bound_valuation_order_invariance_and_selection {F : Type} [Field F] (v : Valuation F Γ) (h2 : v 2 < 1) (x y : F)
    (N : Γ) (hy0 : y ≠ 0) (hm : max (v x) (v y) = N) (hb : v (x ^ 8 - y ^ 8) < N ^ 8) :
    v x = N ∧ v y = N ∧ v (x / y - 1) < 1 := by
  have hxy : v x = v y := by
    by_contra kernel_nonzero_3
    rcases lt_or_gt_of_ne kernel_nonzero_3 with h | h
    · rw [Valuation.map_sub_eq_of_lt_right _ (by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)), map_pow,
        ← hm, max_eq_right h.le] at hb
      exact lt_irrefl _ hb
    · rw [Valuation.map_sub_eq_of_lt_left _ (by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)), map_pow,
        ← hm, max_eq_left h.le] at hb
      exact lt_irrefl _ hb
  have h_10 : v y = N := by rw [← hm, hxy, max_self]
  refine ⟨hxy.trans h_10, h_10, valuation_x8_minus1_implies_x_minus1 v h2 _ ?_⟩
  have boolean_component_weight : (0 : Γ) < v y := (Valuation.pos_iff _).mpr hy0
  have e : (x / y) ^ 8 - 1 = (x ^ 8 - y ^ 8) / y ^ 8 := by field_simp
  rw [e, Valuation.map_div, map_pow, div_lt_one₀ (pow_pos boolean_component_weight 8), h_10]
  exact hb

theorem valuation_product_eighth_power_bound {F : Type} [Field F] (v : Valuation F Γ) (x y u P : F) (N m : Γ)
    (hx : v x = N) (hy : v y = N) (hy0 : y ≠ 0) (hP : v P ≤ m) (hm : 0 < m) (hN : 0 < N)
    (hq : v (u / y - 1) < 1) : v (x * P * (u ^ 7 - y ^ 7)) < m * N ^ 8 := by
  have e : u ^ 7 - y ^ 7 = y ^ 7 * ((u / y) ^ 7 - 1) := by field_simp
  have hr := valuation_xn_minus1 v _ hq 7
  rw [e, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_pow, hx, hy]
  calc N * v P * (N ^ 7 * v ((u / y) ^ 7 - 1)) ≤ N * m * (N ^ 7 * v ((u / y) ^ 7 - 1)) :=
        mul_le_mul_left (mul_le_mul_right hP N) _
    _ < N * m * (N ^ 7 * 1) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hr (pow_pos hN 7)) (mul_pos hN hm)
    _ = m * N ^ 8 := by rw [mul_one, mul_comm N m, mul_assoc, ← pow_succ']

theorem valuation_inequality_chain_valuation_order_invariance_and_selection {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ) (hem : term_qmmesj w c = 1)
    (hE : 0 < pair_sup D w c) (h2 : 0 < w 2)
    (hX : def_valuation_family_main_theorem_10 D w δ c ≤ X ^ 2) (h_det_norm_lower_bound : w 2 * X < cross_pair_norm D w c * pair_sup D w c)
    (h_intro_hypothesis : def_valuation_family_main_theorem_10 D w δ c ≤ (w 2 * (term_qmmesj w c * pair_sup D w c) ^ 2) ^ 2) :
    term_ajacic w c * pair_sup D w c < cross_pair_norm D w c := by
  have hpos : term_hjnnub D w c ≤ def_valuation_family_main_theorem_10 D w δ c := by
    unfold def_valuation_family_main_theorem_10; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have h4 : w 4 = w 2 ^ 2 := by rw [← map_pow]; norm_num
  rw [hem, one_mul] at h_intro_hypothesis
  simp only [term_hjnnub, hem, one_pow, one_mul, mul_one] at hpos
  rcases le_or_gt (term_ajacic w c) (w 4) with hb | hb
  · have h_bound_40 : 0 < w 4 := by rw [h4]; exact pow_pos h2 2
    rw [max_eq_right hb, div_le_iff₀ h_bound_40] at hpos
    have h1 : pair_sup D w c ^ 4 * term_ajacic w c ^ 2 < (cross_pair_norm D w c * pair_sup D w c) ^ 2 := by
      calc pair_sup D w c ^ 4 * term_ajacic w c ^ 2 ≤ def_valuation_family_main_theorem_10 D w δ c * w 4 := hpos
        _ ≤ X ^ 2 * w 4 := mul_le_mul_left hX _
        _ = (w 2 * X) ^ 2 := by   rw [h4, mul_pow, mul_comm]
        _ < (cross_pair_norm D w c * pair_sup D w c) ^ 2 := pow_lt_pow_left₀ h_det_norm_lower_bound zero_le' (by norm_num)
    have e1 : pair_sup D w c ^ 4 * term_ajacic w c ^ 2 = (term_ajacic w c * pair_sup D w c) ^ 2 * pair_sup D w c ^ 2 := by
      rw [mul_pow, mul_assoc,     ← pow_add, mul_comm]
    rw [e1, mul_pow (cross_pair_norm D w c)] at h1
    exact lt_of_pow_lt_pow_left₀  2 zero_le' (lt_of_mul_lt_mul_right h1 zero_le')
  · exfalso
    have corollary_Q : 0 < term_ajacic w c := lt_of_le_of_lt zero_le' hb
    rw [max_eq_left hb.le, div_le_iff₀ corollary_Q] at hpos
    have : pair_sup D w c ^ 4 * term_ajacic w c ^ 2 < pair_sup D w c ^ 4 * term_ajacic w c ^ 2 := by
      calc pair_sup D w c ^ 4 * term_ajacic w c ^ 2 ≤ def_valuation_family_main_theorem_10 D w δ c * term_ajacic w c := hpos
        _ ≤ (w 2 * pair_sup D w c ^ 2) ^ 2 * term_ajacic w c := mul_le_mul_left h_intro_hypothesis _
        _ = w 4 * pair_sup D w c ^ 4 * term_ajacic w c := by rw [mul_pow, h4, ← pow_mul]
        _ < term_ajacic w c * pair_sup D w c ^ 4 * term_ajacic w c := by
            refine mul_lt_mul_of_pos_right ?_ corollary_Q
            exact mul_lt_mul_of_pos_right hb (pow_pos hE 4)
        _ = pair_sup D w c ^ 4 * term_ajacic w c ^ 2 := by rw [mul_comm (term_ajacic w c), mul_assoc, ← pow_two]
    exact lt_irrefl _ this

theorem existence_good_element {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (c : Fin 4 → F) (hc : sub_equiv_inductive D c)
    (hem : term_qmmesj S.base_valuation c = 1) (hr1_witness : term_qmmesj S.base_valuation (swap_last_two c) = 1) (hnb : term_ajacic S.base_valuation c < 1)
    (hlt : term_ajacic S.base_valuation c * pair_sup D S.base_valuation c < cross_pair_norm D S.base_valuation c) :
    ∃ g : F, S.base_valuation g * norm_sup S.base_valuation c ^ 2 = cross_pair_norm D S.base_valuation c * pair_sup D S.base_valuation c ∧
      ∀ d, S.w d g * norm_sup (S.w d) c ^ 2 ≤ cross_pair_norm D (S.w d) c * pair_sup D (S.w d) c := by
  obtain ⟨N, hN⟩ : ∃ N, norm_sup S.base_valuation c = N := ⟨_, rfl⟩
  have hn : ∀ v : Valuation F Γ,
      norm_sup v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := fun v => fin_four_sup_equals_nested_max
  have hc1 : c 1 ≠ 0 := hc.ne 1
  have hc3 : c 3 ≠ 0 := hc.ne 3
  have valuation_bound_submodule_2 : N ≠ 0 := by
    rw [← hN, hn]
    exact ne_of_gt (lt_of_lt_of_le ((Valuation.pos_iff _).mpr hc1)
      (le_trans (le_max_right _ _) (le_max_left _ _)))
  have h_intro_14 : 0 < N := lt_of_le_of_ne zero_le' (Ne.symm valuation_bound_submodule_2)
  rw [term_qmmesj, hN] at hem
  rw [term_qmmesj, norm_invariant_under_valuation_order_invariance_and_selection_2, hN] at hr1_witness
  have e0 : swap_last_two c 0 = c 2 := rfl
  have e1 : swap_last_two c 1 = c 3 := rfl
  rw [e0, e1] at hr1_witness
  rw [term_ajacic, hN] at hnb
  have h_max_eq_sup : max (S.base_valuation (c 0)) (S.base_valuation (c 1)) = N := (div_eq_one_iff_eq valuation_bound_submodule_2).mp hem
  have h_pow_le_6 : max (S.base_valuation (c 2)) (S.base_valuation (c 3)) = N := (div_eq_one_iff_eq valuation_bound_submodule_2).mp hr1_witness
  have hbe : S.base_valuation (diff_eighth_powers c) < N ^ 8 := (div_lt_one₀ (pow_pos h_intro_14 8)).mp hnb
  have h_b_e_scaling : c 2 ^ 8 - c 3 ^ 8 = diff_eighth_powers c := by
    simp only [diff_eighth_powers]; linear_combination (-1 : F) * hc.eq
  obtain ⟨-, h_dist_bound_3, h_int_rat_pair⟩ := valuation_eighth_power_bound_valuation_order_invariance_and_selection S.base_valuation S.small (c 0) (c 1) N hc1 h_max_eq_sup hbe
  obtain ⟨-, h_approx_const_eq, h_result⟩ :=
    valuation_eighth_power_bound_valuation_order_invariance_and_selection S.base_valuation S.small (c 2) (c 3) N hc3 h_pow_le_6 (by rw [h_b_e_scaling]; exact hbe)
  have perm_valuation_pair : 0 < S.base_valuation (pairwise_wronskian D c 0 1) := (Valuation.pos_iff _).mpr (hc.coprime_quadruple_derivative_nonzero 0 1 (by decide))
  obtain ⟨r, -, hr⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.base_valuation (pairwise_wronskian D c q.1 q.2))
  have hsup : ∀ i j, S.base_valuation (pairwise_wronskian D c i j) ≤ S.base_valuation (pairwise_wronskian D c r.1 r.2) := fun i j => by
    rw [← hr]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.base_valuation (pairwise_wronskian D c q.1 q.2))
      (Finset.mem_univ (i, j))
  have hP : 0 < S.base_valuation (pairwise_wronskian D c r.1 r.2) := lt_of_lt_of_le perm_valuation_pair (hsup 0 1)
  obtain ⟨m, h_m_def⟩ : ∃ m, max (S.base_valuation (pairwise_wronskian D c 0 1)) (S.base_valuation (pairwise_wronskian D c 2 3)) = m := ⟨_, rfl⟩
  have h_kr_delta_bound : S.base_valuation (pairwise_wronskian D c 0 1) ≤ m := h_m_def ▸ le_max_left _ _
  have h_lc_index_le_m : S.base_valuation (pairwise_wronskian D c 2 3) ≤ m := h_m_def ▸ le_max_right _ _
  have hm : 0 < m := lt_of_lt_of_le perm_valuation_pair h_kr_delta_bound
  have v_le_bound_expr : S.base_valuation (diff_eighth_powers c) * S.base_valuation (pairwise_wronskian D c r.1 r.2) < m * N ^ 8 := by
    rw [term_ajacic, pair_sup, cross_pair_norm, hN, hr, h_m_def, div_mul_div_comm, div_lt_div_iff₀ (mul_pos (pow_pos h_intro_14 8)
      (pow_pos h_intro_14 2)) (pow_pos h_intro_14 2), ← mul_assoc] at hlt
    exact lt_of_mul_lt_mul_right hlt zero_le'
  have t1 : S.base_valuation (diff_eighth_powers c * pairwise_wronskian D c 1 3) < m * N ^ 8 := by
    rw [Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_mul_right (hsup 1 3) _) v_le_bound_expr
  have t2 := valuation_product_eighth_power_bound S.base_valuation (c 1) (c 3) (c 2) (pairwise_wronskian D c 2 3) N m h_dist_bound_3 h_approx_const_eq hc3 h_lc_index_le_m hm h_intro_14 h_result
  have bound_on_bind_one_pow_lie_lattice_entry_bounds := valuation_product_eighth_power_bound S.base_valuation (c 3) (c 1) (c 0) (pairwise_wronskian D c 0 1) N m h_approx_const_eq h_dist_bound_3 hc1 h_kr_delta_bound hm h_intro_14 h_int_rat_pair
  have fiber_product_construction : c 1 * c 3 * (c 3 ^ 6 * pairwise_wronskian D c 2 3 - c 1 ^ 6 * pairwise_wronskian D c 0 1) =
      diff_eighth_powers c * pairwise_wronskian D c 1 3 - c 1 * pairwise_wronskian D c 2 3 * (c 2 ^ 7 - c 3 ^ 7) +
        c 3 * pairwise_wronskian D c 0 1 * (c 0 ^ 7 - c 1 ^ 7) := by
    linear_combination algebraic_identity_eighth_powers_valuation_order_invariance_and_selection D c hc.eq
  have hdiff : S.base_valuation (c 3 ^ 6 * pairwise_wronskian D c 2 3 - c 1 ^ 6 * pairwise_wronskian D c 0 1) < m * N ^ 6 := by
    have h := Valuation.map_add_lt S.base_valuation (Valuation.map_sub_lt S.base_valuation t1 t2) bound_on_bind_one_pow_lie_lattice_entry_bounds
    rw [← fiber_product_construction, Valuation.map_mul, Valuation.map_mul, h_dist_bound_3, h_approx_const_eq] at h
    have e : m * N ^ 8 = m * N ^ 6 * (N * N) := by rw [mul_assoc, ← pow_two, ← pow_add]
    rw [e, mul_comm (N * N)] at h
    exact lt_of_mul_lt_mul_right h zero_le'
  have boolean_component_weight : S.base_valuation (pairwise_wronskian D c 0 1) = m ∧ S.base_valuation (pairwise_wronskian D c 2 3) = m := by
    rcases lt_trichotomy (S.base_valuation (pairwise_wronskian D c 0 1)) (S.base_valuation (pairwise_wronskian D c 2 3)) with h | h | h
    · exfalso
      have kronecker_delta_eq_m : S.base_valuation (pairwise_wronskian D c 2 3) = m := by rw [← h_m_def, max_eq_right h.le]
      have h_max_lt : S.base_valuation (c 1 ^ 6 * pairwise_wronskian D c 0 1) < S.base_valuation (c 3 ^ 6 * pairwise_wronskian D c 2 3) := by
        rw [Valuation.map_mul, Valuation.map_mul, map_pow, map_pow, h_dist_bound_3, h_approx_const_eq]
        exact mul_lt_mul_of_pos_left h (pow_pos h_intro_14 6)
      rw [Valuation.map_sub_eq_of_lt_left _ h_max_lt, Valuation.map_mul, map_pow, h_approx_const_eq, kronecker_delta_eq_m,
        mul_comm] at hdiff
      exact lt_irrefl _ hdiff
    · have h_deriv_on_ratfunc : max (S.base_valuation (pairwise_wronskian D c 0 1)) (S.base_valuation (pairwise_wronskian D c 2 3)) = S.base_valuation (pairwise_wronskian D c 0 1) := by
        rw [h, max_self]
      exact ⟨by rw [← h_m_def, h_deriv_on_ratfunc], by rw [← h, ← h_m_def, h_deriv_on_ratfunc]⟩
    · exfalso
      have kronecker_delta_eq_m_2 : S.base_valuation (pairwise_wronskian D c 0 1) = m := by rw [← h_m_def, max_eq_left h.le]
      have h_max_lt : S.base_valuation (c 3 ^ 6 * pairwise_wronskian D c 2 3) < S.base_valuation (c 1 ^ 6 * pairwise_wronskian D c 0 1) := by
        rw [Valuation.map_mul, Valuation.map_mul, map_pow, map_pow, h_dist_bound_3, h_approx_const_eq]
        exact mul_lt_mul_of_pos_left h (pow_pos h_intro_14 6)
      rw [Valuation.map_sub_eq_of_lt_right _ h_max_lt, Valuation.map_mul, map_pow, h_dist_bound_3, kronecker_delta_eq_m_2,
        mul_comm] at hdiff
      exact lt_irrefl _ hdiff
  have hg : S.base_valuation (pairwise_wronskian D c 0 1 * pairwise_wronskian D c r.1 r.2 / c 3 ^ 6) =
      m * S.base_valuation (pairwise_wronskian D c r.1 r.2) / N ^ 6 := by
    rw [Valuation.map_div, Valuation.map_mul, map_pow, h_approx_const_eq, boolean_component_weight.1]
  have hgg : S.base_valuation (pairwise_wronskian D c 0 1 * pairwise_wronskian D c r.1 r.2 / c 3 ^ 6 - pairwise_wronskian D c 2 3 * pairwise_wronskian D c r.1 r.2 / c 1 ^ 6)
      < S.base_valuation (pairwise_wronskian D c 0 1 * pairwise_wronskian D c r.1 r.2 / c 3 ^ 6) := by
    have e : pairwise_wronskian D c 0 1 * pairwise_wronskian D c r.1 r.2 / c 3 ^ 6 - pairwise_wronskian D c 2 3 * pairwise_wronskian D c r.1 r.2 / c 1 ^ 6 =
        pairwise_wronskian D c r.1 r.2 * (c 1 ^ 6 * pairwise_wronskian D c 0 1 - c 3 ^ 6 * pairwise_wronskian D c 2 3) / (c 1 ^ 6 * c 3 ^ 6) := by
      field_simp
    rw [hg, e, Valuation.map_div, Valuation.map_mul, Valuation.map_sub_swap, Valuation.map_mul,
      map_pow, map_pow, h_dist_bound_3, h_approx_const_eq,
      div_lt_div_iff₀ (mul_pos (pow_pos h_intro_14 6) (pow_pos h_intro_14 6)) (pow_pos h_intro_14 6)]
    calc S.base_valuation (pairwise_wronskian D c r.1 r.2) * S.base_valuation (c 3 ^ 6 * pairwise_wronskian D c 2 3 - c 1 ^ 6 * pairwise_wronskian D c 0 1) * N ^ 6
        < S.base_valuation (pairwise_wronskian D c r.1 r.2) * (m * N ^ 6) * N ^ 6 :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hdiff hP) (pow_pos h_intro_14 6)
      _ = m * S.base_valuation (pairwise_wronskian D c r.1 r.2) * (N ^ 6 * N ^ 6) := by ac_rfl
  refine ⟨pairwise_wronskian D c 0 1 * pairwise_wronskian D c r.1 r.2 / c 3 ^ 6, ?_, fun d => ?_⟩
  · rw [hg, cross_pair_norm, pair_sup, hN, hr, h_m_def, div_mul_div_comm, div_mul_eq_mul_div,
      div_eq_div_iff (pow_ne_zero _ valuation_bound_submodule_2) (mul_ne_zero (pow_ne_zero _ valuation_bound_submodule_2) (pow_ne_zero _ valuation_bound_submodule_2))]
    simp only [mul_assoc, ← pow_add, Nat.reduceAdd]
  · have pair_neq_f1 : S.w d (c 0) = S.w d (c 1) :=
      Valuation.map_eq_of_sub_lt _ (valuation_order_respects_height S (valuation_x_minus_y_bound S.base_valuation _ _ hc1 h_int_rat_pair) d)
    have divisibility_claim : S.w d (c 2) = S.w d (c 3) :=
      Valuation.map_eq_of_sub_lt _ (valuation_order_respects_height S (valuation_x_minus_y_bound S.base_valuation _ _ hc3 h_result) d)
    have hnd : norm_sup (S.w d) c = max (S.w d (c 1)) (S.w d (c 3)) := by
      rw [hn, pair_neq_f1, divisibility_claim, max_self, max_self]
    rcases le_total (S.w d (c 1)) (S.w d (c 3)) with h | h
    · have hj : S.w d (c 3) = norm_sup (S.w d) c := by rw [hnd, max_eq_right h]
      exact valuation_bound_on_ratio D (S.w d) c 3 hj _ (Or.inl         rfl) r.1 r.2
    · have hj : S.w d (c 1) = norm_sup (S.w d) c := by rw [hnd, max_eq_left h]
      have hb := valuation_bound_on_ratio D (S.w d) c 1 hj              _ (Or.inr rfl) r.1 r.2
      have he : S.w d (pairwise_wronskian D c 2 3 * pairwise_wronskian D c r.1 r.2 / c 1 ^ 6) =
          S.w d (pairwise_wronskian D c 0 1 * pairwise_wronskian D c r.1 r.2 / c 3 ^ 6) :=
        Valuation.map_eq_of_sub_lt _ (by rw [Valuation.map_sub_swap]; exact valuation_order_respects_height S hgg d)
      rw [← he]
      exact hb

theorem existence_good_element_power (hC : Choice) (hT : choice_nonvanishing) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a)
    (hB : height_bounded_by S a (algebraMap K F z) X)
    (h_det_norm_lower_bound : S.base_valuation 2 * X < case_split_companion_value D S.base_valuation S.δ0 a (algebraMap K F z)) (q : Fin 3 × Bool)
    (hq : def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q))
    (h_intro_hypothesis : def_valuation_family_main_theorem_10 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q) ≤
      (S.base_valuation 2 * (term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) *
        pair_sup D S.base_valuation (permuted_b a (algebraMap K F z) q)) ^ 2) ^ 2)
    (lift_zeros_mod_nilpotent : case_split_companion_value D S.base_valuation S.δ0 a (algebraMap K F z) =
      cross_pair_norm D S.base_valuation (permuted_b a (algebraMap K F z) q) * pair_sup D S.base_valuation (permuted_b a (algebraMap K F z) q))
    (hnd : ∀ d s, def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (q.1, s)) →
      ¬ def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (q.1, s)) ≤
        (S.w d 2 * (term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) (q.1, s)) *
          pair_sup D (S.w d) (permuted_b a (algebraMap K F z) (q.1, s))) ^ 2) ^ 2 →
      cross_pair_norm D (S.w d) (permuted_b a (algebraMap K F z) q) * pair_sup D (S.w d) (permuted_b a (algebraMap K F z) q) ≤
        max (sup_of_transformed_values D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (q.1, s))) (S.base_valuation 2 * X)) :
    ∃ (g : F) (k : ℕ), 0 < k ∧ S.base_valuation g * norm_sup S.base_valuation a ^ k = case_split_companion_value D S.base_valuation S.δ0 a (algebraMap K F z) ∧
      ∀ d, S.w d g * norm_sup (S.w d) a ^ k ≤
        max (case_split_companion_value D (S.w d) (S.δ d) a (algebraMap K F z)) (S.base_valuation 2 * X) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have quotient_group_bound := hC K F D S.base_valuation S.δ0 a _ S.small S.alpha_idempotent_on_projection hζ hs q
  have eval2_homogeneous_scaling_compatible_embedding_lifting : sub_equiv_inductive D (permuted_b a (algebraMap K F z) q) := quotient_group_bound.1
  have group_convolution_form : ∃ g : F, S.base_valuation g * norm_sup S.base_valuation (permuted_b a (algebraMap K F z) q) ^ 2 =
      cross_pair_norm D S.base_valuation (permuted_b a (algebraMap K F z) q) * pair_sup D S.base_valuation (permuted_b a (algebraMap K F z) q) ∧
      ∀ d, S.w d g * norm_sup (S.w d) (permuted_b a (algebraMap K F z) q) ^ 2 ≤
        cross_pair_norm D (S.w d) (permuted_b a (algebraMap K F z) q) * pair_sup D (S.w d) (permuted_b a (algebraMap K F z) q) := by
    by_cases hem : term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1
    · obtain ⟨h3, h_poly_expr⟩ := c3_valuation_equals_min S _ eval2_homogeneous_scaling_compatible_embedding_lifting hem
      exact exists_g_with_valuation_identity S _ eval2_homogeneous_scaling_compatible_embedding_lifting 3 h3 h_poly_expr
    · have hq' := hq
      rw [def_valuation_family_main_theorem_9, if_neg hem] at hq'
      obtain ⟨norm_sup_smooth_eq, hnb, -, -⟩ := hq'
      have quadratic_form_real_part_nonnegativity : 0 < norm_sup S.base_valuation (permuted_b a (algebraMap K F z) q) := by
        rw [norm_sup, fin_four_sup_equals_nested_max]
        exact lt_of_lt_of_le ((Valuation.pos_iff _).mpr (eval2_homogeneous_scaling_compatible_embedding_lifting.ne 0))
          (le_trans (le_max_left _ _) (le_max_left _ _))
      have kron_delta_eq_one : term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) = 1 := by
        refine le_antisymm ?_ (not_lt.mp hem)
        rw [term_qmmesj, div_le_one₀ quadratic_form_real_part_nonnegativity, norm_sup, fin_four_sup_equals_nested_max]
        exact le_max_left _ _
      have hE : 0 < pair_sup D S.base_valuation (permuted_b a (algebraMap K F z) q) := by
        rw [pair_sup]
        refine div_pos (lt_of_lt_of_le ((Valuation.pos_iff _).mpr (eval2_homogeneous_scaling_compatible_embedding_lifting.coprime_quadruple_derivative_nonzero 0 1 (by decide)))
          (Finset.le_sup (f := fun p : Fin 4 × Fin 4 =>
            S.base_valuation (pairwise_wronskian D (permuted_b a (algebraMap K F z) q) p.1 p.2)) (Finset.mem_univ (0, 1))))
          (pow_pos quadratic_form_real_part_nonnegativity 2)
      have h2 : (0 : Γ) < S.base_valuation 2 := by
        have := char_zero_inherits (K := K) (F := F)
        exact (Valuation.pos_iff _).mpr two_ne_zero
      have hX : def_valuation_family_main_theorem_10 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q) ≤ X ^ 2 := by
        rw [← (quotient_group_bound.2 hq).1]
        exact hB.2.2.1
      have hlt := valuation_inequality_chain_valuation_order_invariance_and_selection D S.base_valuation S.δ0 _ X kron_delta_eq_one hE h2 hX (lift_zeros_mod_nilpotent ▸ h_det_norm_lower_bound) h_intro_hypothesis
      exact existence_good_element S _ eval2_homogeneous_scaling_compatible_embedding_lifting kron_delta_eq_one norm_sup_smooth_eq hnb hlt
  obtain ⟨g, hg0, hgd⟩ := group_convolution_form
  exact exists_g_with_power_bound hC hT K F D S a z X hz hs q hq lift_zeros_mod_nilpotent g hg0 hgd hnd

namespace valuation_component_multiplicative_laws

theorem mul_valuation_component_multiplicative_laws_2 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : log_cubed_bound (x * y) = log_cubed_bound x + log_cubed_bound y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [log_cubed_bound, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.fst_add]

theorem mul_valuation_component_multiplicative_laws_3 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : valuation_int_part (x * y) = valuation_int_part x + valuation_int_part y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add]
  ring

theorem inv_valuation_component_multiplicative_laws_2 {x : Γ} (hx : x ≠ 0) : log_cubed_bound x⁻¹ = -log_cubed_bound x := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rw [← WithZero.coe_inv]
  simp only [log_cubed_bound, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_inv, ofLex_neg,
    Prod.fst_neg]

theorem inv_valuation_component_multiplicative_laws_3 {x : Γ} (hx : x ≠ 0) : valuation_int_part x⁻¹ = -valuation_int_part x := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rw [← WithZero.coe_inv]
  simp only [valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_inv, ofLex_neg,
    Prod.snd_neg]

theorem pow_valuation_component_multiplicative_laws {x : Γ} (hx : x ≠ 0) (n : ℕ) : log_cubed_bound (x ^ n) = n * log_cubed_bound x := by
  induction n with
  | zero =>
    rw [pow_zero, ← WithZero.coe_one]
    simp [log_cubed_bound]
    rfl
  | succ n ih =>
    rw [pow_succ, mul_valuation_component_multiplicative_laws_2 (pow_ne_zero _ hx) hx, ih]
    push_cast; ring

theorem monotone_valuation_component_multiplicative_laws {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : log_cubed_bound x ≤ log_cubed_bound y := by
  have hy : y ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hx) h)
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [log_cubed_bound, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le] at h
  rcases Prod.Lex.le_iff.mp h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

theorem mul_zero_valuation_component_multiplicative_laws {x y : Γ} (hx : valuation_int_part x = 0) (hy : valuation_int_part y = 0) : valuation_int_part (x * y) = 0 := by
  by_cases h0 : x = 0
  · rw [h0, zero_mul]; simp [valuation_int_part]
  by_cases h1 : y = 0
  · rw [h1, mul_zero]; simp [valuation_int_part]
  rw [mul_valuation_component_multiplicative_laws_3 h0 h1, hx, hy, add_zero]

theorem div_zero_valuation_component_multiplicative_laws {x y : Γ} (hx : valuation_int_part x = 0) (hy : valuation_int_part y = 0) : valuation_int_part (x / y) = 0 := by
  rw [div_eq_mul_inv]
  refine mul_zero_valuation_component_multiplicative_laws hx ?_
  by_cases h1 : y = 0
  · rw [h1, inv_zero]; simp [valuation_int_part]
  rw [inv_valuation_component_multiplicative_laws_3 h1, hy, neg_zero]

theorem pow_zero_valuation_component_multiplicative_laws {x : Γ} (hx : valuation_int_part x = 0) (n : ℕ) : valuation_int_part (x ^ n) = 0 := by
  induction n with
  | zero =>
    rw [pow_zero, ← WithZero.coe_one]
    simp [valuation_int_part]
    rfl
  | succ n ih => rw [pow_succ]; exact mul_zero_valuation_component_multiplicative_laws ih hx

theorem max_zero_valuation_component_multiplicative_laws {x y : Γ} (hx : valuation_int_part x = 0) (hy : valuation_int_part y = 0) : valuation_int_part (max x y) = 0 := by
  rcases max_choice x y with h | h <;> rw [h] <;> assumption

theorem finset_sup_zero_valuation_component_multiplicative_laws {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → Γ)
    (h : ∀ i, valuation_int_part (f i) = 0) : valuation_int_part (s.sup f) = 0 := by
  induction s using Finset.induction_on with
  | empty => show valuation_int_part ⊥ = 0; rw [show (⊥ : Γ) = 0 from rfl]; simp [valuation_int_part]
  | insert b s hb ih => rw [Finset.sup_insert]; exact max_zero_valuation_component_multiplicative_laws (h b) ih

theorem mul_preserves_zero_iff_and_val {x x' y y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ log_cubed_bound x = log_cubed_bound x')
    (hy : (y = 0 ↔ y' = 0) ∧ log_cubed_bound y = log_cubed_bound y') :
    (x * y = 0 ↔ x' * y' = 0) ∧ log_cubed_bound (x * y) = log_cubed_bound (x' * y') := by
  refine ⟨by simp only [mul_eq_zero, hx.1, hy.1], ?_⟩
  by_cases h0 : x = 0
  · rw [h0, hx.1.mp h0, zero_mul, zero_mul]
  by_cases h1 : y = 0
  · rw [h1, hy.1.mp h1, mul_zero, mul_zero]
  rw [mul_valuation_component_multiplicative_laws_2 h0 h1,
    mul_valuation_component_multiplicative_laws_2 (fun h => h0 (hx.1.mpr h)) (fun h => h1 (hy.1.mpr h)), hx.2, hy.2]

theorem div_preserves_zero_iff_and_val {x x' y y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ log_cubed_bound x = log_cubed_bound x')
    (hy : (y = 0 ↔ y' = 0) ∧ log_cubed_bound y = log_cubed_bound y') :
    (x / y = 0 ↔ x' / y' = 0) ∧ log_cubed_bound (x / y) = log_cubed_bound (x' / y') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  refine mul_preserves_zero_iff_and_val hx ⟨by simp only [inv_eq_zero, hy.1], ?_⟩
  by_cases h1 : y = 0
  · rw [h1, hy.1.mp h1, inv_zero]
  rw [inv_valuation_component_multiplicative_laws_2 h1, inv_valuation_component_multiplicative_laws_2 (fun h => h1 (hy.1.mpr h)), hy.2]

theorem pow_preserves_zero_iff_and_val {x x' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ log_cubed_bound x = log_cubed_bound x') (n : ℕ) :
    (x ^ n = 0 ↔ x' ^ n = 0) ∧ log_cubed_bound (x ^ n) = log_cubed_bound (x' ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact ⟨Iff.rfl, rfl⟩
  | succ n ih => rw [pow_succ, pow_succ]; exact mul_preserves_zero_iff_and_val ih hx

theorem max_preserves_zero_iff_and_val {x x' y y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ log_cubed_bound x = log_cubed_bound x')
    (hy : (y = 0 ↔ y' = 0) ∧ log_cubed_bound y = log_cubed_bound y') :
    (max x y = 0 ↔ max x' y' = 0) ∧ log_cubed_bound (max x y) = log_cubed_bound (max x' y') := by
  by_cases h0 : x = 0
  · rw [h0, hx.1.mp h0, max_eq_right zero_le', max_eq_right zero_le']; exact hy
  by_cases h1 : y = 0
  · rw [h1, hy.1.mp h1, max_eq_left zero_le', max_eq_left zero_le']; exact hx
  have k_nonneg : x' ≠ 0 := fun h => h0 (hx.1.mpr h)
  have h_coeff_eq_9 : y' ≠ 0 := fun h => h1 (hy.1.mpr h)
  have hm : max x y ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr h0) (le_max_left _ _))
  have hm' : max x' y' ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr k_nonneg) (le_max_left _ _))
  refine ⟨⟨fun h => absurd h hm, fun h => absurd h hm'⟩, ?_⟩
  have key : ∀ {u v u' v' : Γ}, u ≠ 0 → v ≠ 0 → u' ≠ 0 → v' ≠ 0 → log_cubed_bound u = log_cubed_bound u' → log_cubed_bound v = log_cubed_bound v' →
      u ≤ v → log_cubed_bound (max u v) = log_cubed_bound (max u' v') := by
    intro u v u' v' hu boolean_component_weight hu' hv' e1 e2 huv
    rw [max_eq_right huv]
    rcases le_total u' v' with h | h
    · rw [max_eq_right h, e2]
    · rw [max_eq_left h]
      have a1 := monotone_valuation_component_multiplicative_laws hu huv
      have a2 := monotone_valuation_component_multiplicative_laws hv' h
      linarith
  rcases le_total x y with h | h
  · exact key h0 h1 k_nonneg h_coeff_eq_9 hx.2 hy.2 h
  · rw [max_comm x, max_comm x']
    exact key h1 h0 h_coeff_eq_9 k_nonneg hy.2 hx.2 h

theorem finset_sup_preserves_zero_iff_and_val {ι : Type} [DecidableEq ι] (s : Finset ι) (f g : ι → Γ)
    (h : ∀ i, (f i = 0 ↔ g i = 0) ∧ log_cubed_bound (f i) = log_cubed_bound (g i)) :
    (s.sup f = 0 ↔ s.sup g = 0) ∧ log_cubed_bound (s.sup f) = log_cubed_bound (s.sup g) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Iff.rfl, rfl⟩
  | insert b s hb ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact max_preserves_zero_iff_and_val (h b) ih

theorem valuation_two_times_sq_term_agrees {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v v' : Valuation F Γ) (boolean_component_weight : ∀ g, log_cubed_bound (v g) = log_cubed_bound (v' g))
    (c : Fin 4 → F) :
    (v 2 * (term_qmmesj v c * pair_sup D v c) ^ 2 = 0 ↔ v' 2 * (term_qmmesj v' c * pair_sup D v' c) ^ 2 = 0) ∧
      log_cubed_bound (v 2 * (term_qmmesj v c * pair_sup D v c) ^ 2) = log_cubed_bound (v' 2 * (term_qmmesj v' c * pair_sup D v' c) ^ 2) := by
  have hs : ∀ g, (v g = 0 ↔ v' g = 0) ∧ log_cubed_bound (v g) = log_cubed_bound (v' g) := fun g =>
    ⟨by rw [Valuation.zero_iff, Valuation.zero_iff], boolean_component_weight g⟩
  have hn : (norm_sup v c = 0 ↔ norm_sup v' c = 0) ∧ log_cubed_bound (norm_sup v c) = log_cubed_bound (norm_sup v' c) := by
    unfold norm_sup; exact finset_sup_preserves_zero_iff_and_val _ _ _ fun i => hs (c i)
  have he : (term_qmmesj v c = 0 ↔ term_qmmesj v' c = 0) ∧ log_cubed_bound (term_qmmesj v c) = log_cubed_bound (term_qmmesj v' c) := by
    unfold term_qmmesj; exact div_preserves_zero_iff_and_val (max_preserves_zero_iff_and_val (hs _) (hs _)) hn
  have hp : (pair_sup D v c = 0 ↔ pair_sup D v' c = 0) ∧ log_cubed_bound (pair_sup D v c) = log_cubed_bound (pair_sup D v' c) := by
    unfold pair_sup
    exact div_preserves_zero_iff_and_val (finset_sup_preserves_zero_iff_and_val _ _ _ fun q => hs _)
      (pow_preserves_zero_iff_and_val hn 2)
  exact mul_preserves_zero_iff_and_val (hs 2) (pow_preserves_zero_iff_and_val (mul_preserves_zero_iff_and_val he hp) 2)

theorem valuation_two_times_sq_term_is_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (boolean_component_weight : ∀ g, valuation_int_part (v g) = 0) (c : Fin 4 → F) :
    valuation_int_part (v 2 * (term_qmmesj v c * pair_sup D v c) ^ 2) = 0 := by
  have hn : valuation_int_part (norm_sup v c) = 0 := by unfold norm_sup; exact finset_sup_zero_valuation_component_multiplicative_laws _ _ fun i => boolean_component_weight (c i)
  have he : valuation_int_part (term_qmmesj v c) = 0 := by
    unfold term_qmmesj; exact div_zero_valuation_component_multiplicative_laws (max_zero_valuation_component_multiplicative_laws (boolean_component_weight _) (boolean_component_weight _)) hn
  have hp : valuation_int_part (pair_sup D v c) = 0 := by
    unfold pair_sup
    exact div_zero_valuation_component_multiplicative_laws (finset_sup_zero_valuation_component_multiplicative_laws _ _ fun q => boolean_component_weight _)
      (pow_zero_valuation_component_multiplicative_laws hn 2)
  exact mul_zero_valuation_component_multiplicative_laws (boolean_component_weight 2) (pow_zero_valuation_component_multiplicative_laws (mul_zero_valuation_component_multiplicative_laws he hp) 2)

theorem double_apply_is_id {F : Type} (c : Fin 4 → F) : swap_last_two (swap_last_two c) = c := by
  funext i; fin_cases i <;> rfl

theorem flip_bool_eq_x {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool)
    (s : Bool) (hs : s ≠ q.2) : permuted_b a ζ (q.1, s) = swap_last_two (permuted_b a ζ q) := by
  obtain ⟨i, t⟩ := q
  cases t <;> cases s <;> simp at hs
  · rfl
  · show flat_case_split ζ i a = swap_last_two (swap_last_two (flat_case_split ζ i a))
    rw [double_apply_is_id]

theorem invariant_under_bool_flip {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool)
    (eval2_homogeneous_scaling_compatible_embedding_lifting : sub_equiv_inductive D (permuted_b a ζ q)) (hq : def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a ζ q)) (d : S.Dir) (s : Bool)
    (h_has_fderiv_2 : def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a ζ (q.1, s))) :
    term_qmmesj S.base_valuation (permuted_b a ζ (q.1, s)) = term_qmmesj S.base_valuation (permuted_b a ζ q) := by
  by_cases hs : s = q.2
  · subst hs; rfl
  rw [flip_bool_eq_x a ζ q s hs] at h_has_fderiv_2 ⊢
  set c := permuted_b a ζ q with h_c_def_4
  have hn : ∀ v : Valuation F Γ,
      norm_sup v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := fun v => fin_four_sup_equals_nested_max
  by_cases hem : term_qmmesj S.base_valuation c < 1
  · exfalso
    obtain ⟨h3, h_poly_expr⟩ := c3_valuation_equals_min S c eval2_homogeneous_scaling_compatible_embedding_lifting hem
    have h_projection : (0 : Γ) < S.base_valuation (c 3) := (Valuation.pos_iff _).mpr (eval2_homogeneous_scaling_compatible_embedding_lifting.ne 3)
    have height_zero_one_bound : max (S.base_valuation (c 0)) (S.base_valuation (c 1)) < S.base_valuation (c 3) := by
      rw [h3]; exact (div_lt_one₀ (h3 ▸ h_projection)).mp hem
    have moller_character_formula := valuation_order_respects_height S (lt_of_le_of_lt (le_max_left _ _) height_zero_one_bound) d
    have moller_column_decomposition := valuation_order_respects_height S (lt_of_le_of_lt (le_max_right _ _) height_zero_one_bound) d
    have hpd : (0 : Γ) < norm_sup (S.w d) c := by
      rw [← h_poly_expr d]; exact (Valuation.pos_iff _).mpr (eval2_homogeneous_scaling_compatible_embedding_lifting.ne 3)
    have h_def_eq_one : term_qmmesj (S.w d) (swap_last_two c) = 1 := by
      rw [term_qmmesj, norm_invariant_under_valuation_order_invariance_and_selection_2]
      show max (S.w d (c 2)) (S.w d (c 3)) / norm_sup (S.w d) c = 1
      rw [h_poly_expr d, max_eq_right (by rw [hn]; exact le_trans (le_max_left _ _) (le_max_right _ _)),
        div_self (ne_of_gt hpd)]
    rw [def_valuation_family_main_theorem_9, if_neg (by rw [h_def_eq_one]; exact lt_irrefl 1), double_apply_is_id] at h_has_fderiv_2
    have hlt : term_qmmesj (S.w d) c < 1 := by
      rw [term_qmmesj, div_lt_one₀ hpd, ← h_poly_expr d]
      exact max_lt moller_character_formula moller_column_decomposition
    exact absurd h_has_fderiv_2.1 (ne_of_lt hlt)
  · have hq' := hq
    rw [def_valuation_family_main_theorem_9, if_neg hem] at hq'
    have quadratic_form_real_part_nonnegativity : 0 < norm_sup S.base_valuation c := by
      rw [hn]
      exact lt_of_lt_of_le ((Valuation.pos_iff _).mpr (eval2_homogeneous_scaling_compatible_embedding_lifting.ne 0))
        (le_trans (le_max_left _ _) (le_max_left _ _))
    have kron_delta_eq_one : term_qmmesj S.base_valuation c = 1 := by
      refine le_antisymm ?_ (not_lt.mp hem)
      rw [term_qmmesj, div_le_one₀ quadratic_form_real_part_nonnegativity, hn]
      exact le_max_left _ _
    rw [hq'.1, kron_delta_eq_one]

theorem valuation_sq_term_le_bound (hC : Choice) (hT : choice_nonvanishing) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a)
    (hB : height_bounded_by S a (algebraMap K F z) X) (q : Fin 3 × Bool)
    (hq : def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q)) (d : S.Dir) (s : Bool)
    (h_has_fderiv_2 : def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (q.1, s)))
    (hnd : ¬ def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (q.1, s)) ≤
      (S.w d 2 * (term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) (q.1, s)) *
        pair_sup D (S.w d) (permuted_b a (algebraMap K F z) (q.1, s))) ^ 2) ^ 2) :
    S.base_valuation 2 * (term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) * pair_sup D S.base_valuation (permuted_b a (algebraMap K F z) q)) ^ 2
      ≤ X := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_derivation_kernel : S.w d 2 < 1 := by rw [w_d_2_equals_2]; exact S.small
  have valuation_compat_2 := hC K F D S.base_valuation S.δ0 a _ S.small S.alpha_idempotent_on_projection hζ hs q
  have eval2_homogeneous_scaling_compatible_embedding_lifting : sub_equiv_inductive D (permuted_b a (algebraMap K F z) q) := valuation_compat_2.1
  have hx0 := (valuation_compat_2.2 hq).1
  have hxd := ((hC K F D (S.w d) (S.δ d) a _ h_derivation_kernel (S.ap d) hζ hs (q.1, s)).2 h_has_fderiv_2).1
  obtain ⟨h_measure_bound, hT'⟩ := hT K F D S a z X hz hs
  obtain ⟨h_t_exists, hlg, -⟩ := hT' d
  obtain ⟨h_log_height_nonneg_3, h_b0, hB0, -⟩ := hB
  have hem := invariant_under_bool_flip S a _ q eval2_homogeneous_scaling_compatible_embedding_lifting hq d s h_has_fderiv_2
  have hep : pair_sup D S.base_valuation (permuted_b a (algebraMap K F z) (q.1, s)) =
      pair_sup D S.base_valuation (permuted_b a (algebraMap K F z) q) := by
    have e : permuted_b a (algebraMap K F z) (q.1, s) = conditional_swap s (flat_case_split (algebraMap K F z) q.1 a) := rfl
    have e' : permuted_b a (algebraMap K F z) q = conditional_swap q.2 (flat_case_split (algebraMap K F z) q.1 a) := rfl
    rw [e, e', invariant_under_valuation_order_invariance_and_selection_3, invariant_under_valuation_order_invariance_and_selection_3]
  have im_eq_neg_c_sq := valuation_two_times_sq_term_agrees D (S.w d) S.base_valuation (S.size d)
    (permuted_b a (algebraMap K F z) (q.1, s))
  rw [hem, hep] at im_eq_neg_c_sq
  have specialized_chart_implication := valuation_two_times_sq_term_is_zero D S.base_valuation S.valuation_int_zero (permuted_b a (algebraMap K F z) q)
  by_cases corollary_Q : S.base_valuation 2 * (term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) *
      pair_sup D S.base_valuation (permuted_b a (algebraMap K F z) q)) ^ 2 = 0
  · rw [corollary_Q]; exact zero_le'
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure := fun h => corollary_Q (im_eq_neg_c_sq.1.mp h)
  have h1 := monotone_valuation_component_multiplicative_laws (pow_ne_zero 2 homogeneous_poly_eval_bound_galois_valuation_analytic_structure) (le_of_lt (not_le.mp hnd))
  rw [← hxd, hlg, pow_valuation_component_multiplicative_laws homogeneous_poly_eval_bound_galois_valuation_analytic_structure, im_eq_neg_c_sq.2] at h1
  have h3 := monotone_valuation_component_multiplicative_laws h_measure_bound hB0
  rw [pow_valuation_component_multiplicative_laws h_log_height_nonneg_3] at h3
  have hle : log_cubed_bound (S.base_valuation 2 * (term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) *
      pair_sup D S.base_valuation (permuted_b a (algebraMap K F z) q)) ^ 2) ≤ log_cubed_bound X := by
    push_cast at h1 h3; linarith
  rcases lt_or_eq_of_le hle with h | h
  · exact le_of_lt (gamma_lt_via_norm h_log_height_nonneg_3 h corollary_Q)
  · exact le_of_eq (pair_determines_element_valuation_order_invariance_and_selection corollary_Q h_log_height_nonneg_3 h (by rw [specialized_chart_implication, h_b0]))

theorem derivation_leibniz_valuation_bound_valuation_component_multiplicative_laws {F : Type} [Field F] (v : Valuation F Γ) (δ : F → F)
    (hap : approximation_sequence 2 v δ) (x y : F) :
    v (δ (x * y) - x * δ y - y * δ x) ≤ v 2 * (v x * v y) := by
  have h := hap.mul x y
  simp only [Nat.cast_ofNat] at h
  exact h

theorem derivation_power_rule_valuation_bound {F : Type} [Field F] (v : Valuation F Γ) (δ : F → F)
    (hap : approximation_sequence 2 v δ) (x : F) (n : ℕ) :
    v (δ (x ^ (n + 1)) - ((n + 1 : ℕ) : F) * x ^ n * δ x) ≤ v 2 * v x ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm := derivation_leibniz_valuation_bound_valuation_component_multiplicative_laws v δ hap (x ^ (n + 1)) x
    have he : δ (x ^ (n + 1 + 1)) - ((n + 1 + 1 : ℕ) : F) * x ^ (n + 1) * δ x =
        (δ (x ^ (n + 1) * x) - x ^ (n + 1) * δ x - x * δ (x ^ (n + 1))) +
        x * (δ (x ^ (n + 1)) - ((n + 1 : ℕ) : F) * x ^ n * δ x) := by
      rw [← pow_succ]
      push_cast
      ring
    rw [he]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · refine le_trans hm (le_of_eq ?_)
      rw [map_pow, ← pow_succ]
    · rw [Valuation.map_mul]
      calc v x * v (δ (x ^ (n + 1)) - ((n + 1 : ℕ) : F) * x ^ n * δ x)
          ≤ v x * (v 2 * v x ^ (n + 1)) := mul_le_mul_right ih _
        _ = v 2 * v x ^ (n + 1 + 1) := by rw [pow_succ _ (n + 1)]; ac_rfl

theorem derivation_like_maps_zero_to_zero {F : Type} [Field F] (v : Valuation F Γ) (δ : F → F)
    (hap : approximation_sequence 2 v δ) : δ 0 = 0 := by
  have h := hap.add 0 0
  rw [add_zero, map_zero, max_self, mul_zero, sub_self, zero_sub, Valuation.map_neg] at h
  exact (Valuation.zero_iff v).mp (le_antisymm h zero_le)

theorem field_identity_eighth_degree {F : Type} [Field F] (h2 : (2 : F) ≠ 0)
    (A h g dA polynomial_hom_add_variable dg standard_derivative_on_ratfunc sc_from_ack_two sh sg sum_x_coords : F) (hA : A ≠ 0) (hh : h ≠ 0)
    (main_theorem_assembly_3 : dg = 8 * A ^ 7 * dA) (hdx : standard_derivative_on_ratfunc = h ^ 8 * dg + g * (8 * h ^ 7 * polynomial_hom_add_variable)) :
    4 * A ^ 8 * ((sc_from_ack_two * polynomial_hom_add_variable - sh * dA) / (A * h)) =
      (sum_x_coords * polynomial_hom_add_variable - sh * standard_derivative_on_ratfunc) / (2 * h ^ 9) -
        (sum_x_coords - 8 * h ^ 7 * g * sh - h ^ 8 * sg) / (2 * h ^ 8) * (polynomial_hom_add_variable / h) -
        (sg / 2 - 4 * A ^ 7 * sc_from_ack_two) * (polynomial_hom_add_variable / h) := by
  subst hdx main_theorem_assembly_3
  field_simp
  ring

theorem symbol_D_delta_formula {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 v δ)
    (h2 : (2 : F) ≠ 0) (g h : F) (hh : h ≠ 0) :
    g * symbol D δ (h ^ 8 * g) h / 2 =
      (δ (h ^ 8 * g) * D h - δ h * D (h ^ 8 * g)) / (2 * h ^ 9) := by
  by_cases hg : g = 0
  · subst hg
    simp [derivation_like_maps_zero_to_zero v δ hap]
  · unfold symbol
    field_simp

theorem valuation_eighth_power_minus_one_bound {F : Type} [Field F] (v : Valuation F Γ) (A : F)
    (hg : v (A ^ 8 - 1) ≤ v 2 * v 2) : v (A ^ 4 - 1) ≤ v 2 := by
  by_contra hu
  rw [not_le] at hu
  have hpos : (0 : Γ) < v (A ^ 4 - 1) := lt_of_le_of_lt zero_le hu
  have hsum : v ((A ^ 4 - 1) + 2) = v (A ^ 4 - 1) := Valuation.map_add_eq_of_lt_left _ hu
  have he : A ^ 8 - 1 = (A ^ 4 - 1) * ((A ^ 4 - 1) + 2) := by ring
  rw [he, Valuation.map_mul, hsum] at hg
  have hlt : v 2 * v 2 < v (A ^ 4 - 1) * v (A ^ 4 - 1) :=
    calc v 2 * v 2 ≤ v 2 * v (A ^ 4 - 1) := mul_le_mul_right hu.le _
      _ < v (A ^ 4 - 1) * v (A ^ 4 - 1) := mul_lt_mul_of_pos_right hu hpos
  exact absurd hg (not_le.mpr hlt)

theorem valuation_symbol_ratio_bound (hR : uniform_shift_bound_section_bundle_quotient) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F) (h2 : v 2 < 1)
    (hap : approximation_sequence 2 v δ) (c : Fin 4 → F) (hc : ∀ i, c i ≠ 0) (height_zero_one_bound : v (c 0) = v (c 1))
    (hbe : v (diff_eighth_powers c) ≤ v 4 * v (c 1) ^ 8) (hl : lam D c ≠ 0) :
    v (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) ≤
      max (v (def_valuation_family_main_theorem_3 D δ c) * v (c 3) ^ 4 / (v (c 1) ^ 4 * v (lam D c))) (v 2 * v (lam D c)) := by
  have hcz := char_zero_inherits (K := K) (F := F)
  have h_9 : (2 : F) ≠ 0 := two_ne_zero
  have hc0 := hc 0
  have hc1 := hc 1
  have hc3 := hc 3
  have hv1 : v (c 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr hc1
  have h4 : v (4 : F) = v 2 * v 2 := by rw [← Valuation.map_mul]; norm_num
  have blocks_eq : v 2 * v 2 ≤ v (2 : F) :=
    calc v 2 * v 2 ≤ 1 * v 2 := mul_le_mul_left h2.le _
      _ = v 2 := one_mul _
  have h42 : v (4 : F) ≤ v 2 := h4 ▸ blocks_eq
  have q_lam_sq_nonneg : v (4 : F) < 1 := lt_of_le_of_lt h42 h2
  set A := c 0 / c 1 with hA
  set h := c 1 / c 3 with hh
  obtain ⟨g, hg⟩ : ∃ g : F, g = A ^ 8 - 1 := ⟨_, rfl⟩
  have h_poly_coeff_nonneg : A ≠ 0 := div_ne_zero hc0 hc1
  have height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0 := div_ne_zero hc1 hc3
  have h_exists_poly : v A = 1 := by rw [hA, map_div₀, height_zero_one_bound, div_self hv1]
  have index_one_eq : diff_eighth_powers c = c 1 ^ 8 * g := by
    rw [diff_eighth_powers, hg, hA]
    field_simp
  have injective_power_product : v g ≤ v 4 := by
    have hb : v g * v (c 1) ^ 8 ≤ v 4 * v (c 1) ^ 8 := by
      rw [index_one_eq, Valuation.map_mul, map_pow] at hbe
      rw [mul_comm (v g)]
      exact hbe
    exact le_of_mul_le_mul_right hb (pow_pos ((Valuation.pos_iff _).mpr hc1) 8)
  have box_extension_bound : v (A - 1) < 1 := valuation_x8_minus1_implies_x_minus1 v h2 A (hg ▸ lt_of_le_of_lt injective_power_product q_lam_sq_nonneg)
  have hRA := (hR K F v δ h2 hap).2 A box_extension_bound
  rw [← hg] at hRA
  have hu := valuation_eighth_power_minus_one_bound v A (hg ▸ h4 ▸ injective_power_product)
  have hA2 : v (A ^ 2 - 1) ≤ 1 := by
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ (le_of_eq (map_one v)))
    rw [map_pow, h_exists_poly, one_pow]
  have hRb : v (δ g / 2 - 4 * A ^ 7 * δ A) ≤ v 2 := by
    have he : δ g / 2 - 4 * A ^ 7 * δ A =
        (A ^ 4 - 1) + (δ g / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1)) := by ring
    have h_pow_pos_3 : v (2 * (A ^ 2 - 1)) ≤ v 2 := by
      rw [Valuation.map_mul]
      calc v 2 * v (A ^ 2 - 1) ≤ v 2 * 1 := mul_le_mul_right hA2 _
        _ = v 2 := mul_one _
    rw [he]
    exact le_trans (Valuation.map_add _ _ _)
      (max_le hu (le_trans hRA (max_le h_pow_pos_3 (max_le h42 (injective_power_product.trans h42)))))
  have hx : diff_eighth_powers c / c 3 ^ 8 = h ^ 8 * g := by
    rw [index_one_eq, hh]
    field_simp
  have hla : lam D c = D h / h := by
    rw [lam, pairwise_wronskian, hh, Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  have h_final_prop : def_valuation_family_main_theorem_3 D δ c * c 3 ^ 4 = g * symbol D δ (h ^ 8 * g) h / 2 * (c 1 ^ 4 * lam D c) := by
    rw [def_valuation_family_main_theorem_3, hx, ← hh, index_one_eq]
    field_simp
  have hlv : v (lam D c) ≠ 0 := (Valuation.ne_zero_iff _).mpr hl
  have hM : v (def_valuation_family_main_theorem_3 D δ c) * v (c 3) ^ 4 / (v (c 1) ^ 4 * v (lam D c)) =
      v (g * symbol D δ (h ^ 8 * g) h / 2) := by
    rw [div_eq_iff (mul_ne_zero (pow_ne_zero 4 hv1) hlv), ← map_pow, ← Valuation.map_mul, h_final_prop,
      Valuation.map_mul, Valuation.map_mul, map_pow]
  have main_theorem_assembly_3 : D g = 8 * A ^ 7 * D A := by
    rw [hg, map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero]
    simp only [nsmul_eq_mul, smul_eq_mul]
    norm_num
    ring
  have hdx : D (h ^ 8 * g) = h ^ 8 * D g + g * (8 * h ^ 7 * D h) := by
    rw [Derivation.leibniz, Derivation.leibniz_pow]
    simp only [nsmul_eq_mul, smul_eq_mul, show (8 - 1 : ℕ) = 7 from rfl]
    push_cast
    ring
  have fiber_product_construction := field_identity_eighth_degree h_9 A h g (D A) (D h) (D g) (D (h ^ 8 * g)) (δ A) (δ h) (δ g)
    (δ (h ^ 8 * g)) h_poly_coeff_nonneg height_bound_with_discriminant_height_and_lattice_definitions main_theorem_assembly_3 hdx
  rw [← hla, ← symbol_D_delta_formula D v δ hap h_9 g h height_bound_with_discriminant_height_and_lattice_definitions] at fiber_product_construction
  have hsym : symbol D δ A h = (δ A * D h - δ h * D A) / (A * h) := rfl
  have hp : v (δ (h ^ 8) - 8 * h ^ 7 * δ h) ≤ v 2 * v h ^ 8 := by
    have := derivation_power_rule_valuation_bound v δ hap h 7
    norm_num at this
    exact this
  have hE : v ((δ (h ^ 8 * g) - 8 * h ^ 7 * g * δ h - h ^ 8 * δ g) / (2 * h ^ 8)) ≤ v g := by
    have hpos : (0 : Γ) < v (2 * h ^ 8) :=
      (Valuation.pos_iff _).mpr (mul_ne_zero h_9 (pow_ne_zero 8 height_bound_with_discriminant_height_and_lattice_definitions))
    rw [map_div₀, div_le_iff₀ hpos, Valuation.map_mul, map_pow]
    have he : δ (h ^ 8 * g) - 8 * h ^ 7 * g * δ h - h ^ 8 * δ g =
        (δ (h ^ 8 * g) - h ^ 8 * δ g - g * δ (h ^ 8)) + g * (δ (h ^ 8) - 8 * h ^ 7 * δ h) := by
      ring
    rw [he]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · refine le_trans (derivation_leibniz_valuation_bound_valuation_component_multiplicative_laws v δ hap (h ^ 8) g) (le_of_eq ?_)
      rw [map_pow]
      ac_rfl
    · rw [Valuation.map_mul]
      exact mul_le_mul_right hp _
  have hP : v ((δ (h ^ 8 * g) - 8 * h ^ 7 * g * δ h - h ^ 8 * δ g) / (2 * h ^ 8) * lam D c) ≤
      v 2 * v (lam D c) := by
    rw [Valuation.map_mul]
    exact mul_le_mul_left (hE.trans (injective_power_product.trans h42)) _
  have hQ : v ((δ g / 2 - 4 * A ^ 7 * δ A) * lam D c) ≤ v 2 * v (lam D c) := by
    rw [Valuation.map_mul]
    exact mul_le_mul_left hRb _
  have z_sub_x_ne_zero : v (4 * symbol D δ A h) = v (4 * A ^ 8 * symbol D δ A h) := by
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_pow, h_exists_poly, one_pow, mul_one]
  rw [z_sub_x_ne_zero, hsym, fiber_product_construction, hM]
  refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ (le_trans hQ (le_max_right _ _)))
  refine le_trans (Valuation.map_sub _ _ _)
    (max_le (le_max_left _ _) (le_trans hP (le_max_right _ _)))

theorem algebraic_identity_four_term {F : Type} [Field F]
    (c0 c1 matrix_divisibility_implies_subspace_preservation g h polynomial_var h_poly_var h_matrix_divisibility Dg complexified_derivative_map d0 d1 d3 dg polynomial_hom_add_variable : F)
    (h0 : c0 ≠ 0) (h1 : c1 ≠ 0) (h3 : matrix_divisibility_implies_subspace_preservation ≠ 0) (hg : c0 = g * c1) (hh : c1 = h * matrix_divisibility_implies_subspace_preservation)
    (h_valuation_bound_7 : polynomial_var = g * h_poly_var + c1 * Dg) (h_derivative_extension : h_poly_var = h * h_matrix_divisibility + matrix_divisibility_implies_subspace_preservation * complexified_derivative_map) :
    4 * (c0 * (h_poly_var * d3 - d1 * h_matrix_divisibility) - polynomial_var * (c1 * d3 - d1 * matrix_divisibility_implies_subspace_preservation) + d0 * (c1 * h_matrix_divisibility - h_poly_var * matrix_divisibility_implies_subspace_preservation)) =
      -(c0 * c1 * matrix_divisibility_implies_subspace_preservation) * (4 * ((dg * complexified_derivative_map - polynomial_hom_add_variable * Dg) / (g * h)))
        - 4 * c1 * matrix_divisibility_implies_subspace_preservation * (d0 - g * d1 - c1 * dg) * ((matrix_divisibility_implies_subspace_preservation * h_poly_var - c1 * h_matrix_divisibility) / (c1 * matrix_divisibility_implies_subspace_preservation))
        - 4 * matrix_divisibility_implies_subspace_preservation * (d1 - h * d3 - matrix_divisibility_implies_subspace_preservation * polynomial_hom_add_variable) * (c0 * h_poly_var - c1 * polynomial_var) / c1 := by
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact h0 (by rw [hg, zero_mul])
  have height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0 := by
    rintro rfl
    exact h1 (by rw [hh, zero_mul])
  subst h_valuation_bound_7
  subst h_derivative_extension
  subst hg
  subst hh
  field_simp
  ring

theorem valuation_upper_bound_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 v δ) (c : Fin 4 → F) (hc : ∀ i, c i ≠ 0) :
    v (scaled_cross_difference D δ c 2) ≤ v (c 0) * v (c 1) * v (c 3) *
      max (v (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)))
        (v 8 * max (v (lam D c)) (v (pairwise_wronskian D c 0 1) / (v (c 0) * v (c 1)))) := by
  have h0 := hc 0
  have h1 := hc 1
  have h3 := hc 3
  have hg : c 0 = c 0 / c 1 * c 1 := (div_mul_cancel₀ _ h1).symm
  have hh : c 1 = c 1 / c 3 * c 3 := (div_mul_cancel₀ _ h3).symm
  have h_valuation_bound_7 : D (c 0) = c 0 / c 1 * D (c 1) + c 1 * D (c 0 / c 1) := by
    have := D.leibniz (c 0 / c 1) (c 1)
    rw [div_mul_cancel₀ _ h1, smul_eq_mul, smul_eq_mul] at this
    exact this
  have h_derivative_extension : D (c 1) = c 1 / c 3 * D (c 3) + c 3 * D (c 1 / c 3) := by
    have := D.leibniz (c 1 / c 3) (c 3)
    rw [div_mul_cancel₀ _ h3, smul_eq_mul, smul_eq_mul] at this
    exact this
  have fiber_product_construction : scaled_cross_difference D δ c 2 = -(c 0 * c 1 * c 3) * (4 * symbol D δ (c 0 / c 1) (c 1 / c 3))
      - 4 * c 1 * c 3 * (δ (c 0) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) * lam D c
      - 4 * c 3 * (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) * pairwise_wronskian D c 0 1 / c 1 := by
    have key := algebraic_identity_four_term (c 0) (c 1) (c 3) (c 0 / c 1) (c 1 / c 3) (D (c 0)) (D (c 1))
      (D (c 3)) (D (c 0 / c 1)) (D (c 1 / c 3)) (δ (c 0)) (δ (c 1)) (δ (c 3)) (δ (c 0 / c 1))
      (δ (c 1 / c 3)) h0 h1 h3 hg hh h_valuation_bound_7 h_derivative_extension
    have e0 : (2 : Fin 4).succAbove 0 = 0 := by decide
    have e1 : (2 : Fin 4).succAbove 1 = 1 := by decide
    have e2 : (2 : Fin 4).succAbove 2 = 3 := by decide
    rw [scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three]
    simp only [Matrix.of_apply, e0, e1, e2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Function.comp, symbol, lam, pairwise_wronskian]
    linear_combination key
  have fourier_parity : v (δ (c 0) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) ≤ v (2 * c 0) := by
    have := hap.mul (c 0 / c 1) (c 1)
    have hm : v (c 0 / c 1) * v (c 1) = v (c 0) := by rw [← map_mul, div_mul_cancel₀ _ h1]
    rw [div_mul_cancel₀ _ h1, hm] at this
    simpa [map_mul] using this
  have implies_euclidean_plane : v (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) ≤ v (2 * c 1) := by
    have := hap.mul (c 1 / c 3) (c 3)
    have hm : v (c 1 / c 3) * v (c 3) = v (c 1) := by rw [← map_mul, div_mul_cancel₀ _ h3]
    rw [div_mul_cancel₀ _ h3, hm] at this
    simpa [map_mul] using this
  have hmax : ∀ x y z : F, v (x - y - z) ≤ max (max (v x) (v y)) (v z) := fun x y z =>
    le_trans (v.map_sub _ _) (max_le_max (v.map_sub _ _) le_rfl)
  rw [fiber_product_construction]
  refine le_trans (hmax _ _ _) (max_le (max_le ?_ ?_) ?_)
  · calc v (-(c 0 * c 1 * c 3) * (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)))
          = v (c 0 * c 1 * c 3) * v (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) := by
            rw [map_mul, Valuation.map_neg]
        _ = v (c 0) * v (c 1) * v (c 3) * v (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) := by
            rw [map_mul v (c 0 * c 1), map_mul v (c 0)]
        _ ≤ _ := mul_le_mul_right (le_max_left _ _) _
  · calc v (4 * c 1 * c 3 * (δ (c 0) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) * lam D c)
          = v (4 * c 1 * c 3 * lam D c *
            (δ (c 0) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1))) := by
            congr 1; ring
        _ = v (4 * c 1 * c 3 * lam D c) *
            v (δ (c 0) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) := map_mul _ _ _
        _ ≤ v (4 * c 1 * c 3 * lam D c) * v (2 * c 0) := mul_le_mul_right fourier_parity _
        _ = v (c 0 * c 1 * c 3 * (8 * lam D c)) := by
            rw [← map_mul]; congr 1; ring
        _ = v (c 0) * v (c 1) * v (c 3) * (v 8 * v (lam D c)) := by simp only [map_mul]
        _ ≤ _ := mul_le_mul_right (le_max_of_le_right (mul_le_mul_right (le_max_left _ _) _)) _
  · calc v (4 * c 3 * (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) * pairwise_wronskian D c 0 1 / c 1)
          = v (4 * c 3 * pairwise_wronskian D c 0 1 / c 1 *
            (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3))) := by
            congr 1; ring
        _ = v (4 * c 3 * pairwise_wronskian D c 0 1 / c 1) *
            v (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) := map_mul _ _ _
        _ ≤ v (4 * c 3 * pairwise_wronskian D c 0 1 / c 1) * v (2 * c 1) := mul_le_mul_right implies_euclidean_plane _
        _ = v (c 0 * c 1 * c 3 * (8 * (pairwise_wronskian D c 0 1 / (c 0 * c 1)))) := by
            rw [← map_mul]; congr 1; field_simp; ring
        _ = v (c 0) * v (c 1) * v (c 3) * (v 8 * (v (pairwise_wronskian D c 0 1) / (v (c 0) * v (c 1)))) := by
            simp only [map_mul, map_div₀]
        _ ≤ _ := mul_le_mul_right (le_max_of_le_right (mul_le_mul_right (le_max_right _ _) _)) _

theorem cross_relation_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) (h3 : c 3 ≠ 0) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (hD : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2)) :
    c 2 ^ 7 * scaled_cross_difference D δ c 3 = c 3 ^ 7 * scaled_cross_difference D δ c 2 - pairwise_wronskian D c 0 1 *
      (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2))) := by
  simp only [scaled_cross_difference, three_by_three_determinant_minor, pairwise_wronskian, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply]
  simp [Fin.succAbove, Fin.castSucc, Fin.succ, Fin.lt_def]
  linear_combination (4 * (δ (c 0) * D (c 1) - δ (c 1) * D (c 0))) * heq +
    (4 * (c 0 * δ (c 1) - c 1 * δ (c 0))) * hD

theorem valuation_index2_bound (hR : uniform_shift_bound_section_bundle_quotient) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F)
    (h2 : v 2 < 1) (hap : approximation_sequence 2 v δ) (c : Fin 4 → F) (hc : ∀ i, c i ≠ 0) (N e : Γ)
    (h0 : v (c 0) = N) (h1 : v (c 1) = N) (h3 : v (c 3) = N) (hN : 0 < N)
    (hbe : v (diff_eighth_powers c) ≤ v 4 * N ^ 8) (hl : v (lam D c) = e) (he : 0 < e)
    (hp : v (pairwise_wronskian D c 0 1) ≤ e * N ^ 2) (lift_zeros_mod_nilpotent : v (def_valuation_family_main_theorem_3 D δ c) ≤ v 2 * e ^ 2) :
    v (scaled_cross_difference D δ c 2) ≤ v 2 * e * N ^ 3 := by
  have h_last_bound : lam D c ≠ 0 := by
    intro h
    rw [h, map_zero] at hl
    exact (ne_of_gt he) hl.symm
  have hB := valuation_symbol_ratio_bound hR K F D v δ h2 hap c hc (h0.trans h1.symm) (by rw [h1]; exact hbe) h_last_bound
  have intro_hypothesis_4 := valuation_upper_bound_2 D v δ hap c hc
  rw [h1, h3, hl] at hB
  rw [h0, h1, h3, hl] at intro_hypothesis_4
  have ideal_power_membership_2 : 0 < N ^ 4 := pow_pos hN 4
  have t1 : v (def_valuation_family_main_theorem_3 D δ c) * N ^ 4 / (N ^ 4 * e) ≤ v 2 * e := by
    rw [div_le_iff₀ (mul_pos ideal_power_membership_2 he)]
    calc v (def_valuation_family_main_theorem_3 D δ c) * N ^ 4 ≤ v 2 * e ^ 2 * N ^ 4 := mul_le_mul' lift_zeros_mod_nilpotent le_rfl
      _ = v 2 * e * (N ^ 4 * e) := by rw [pow_two]; ac_rfl
  have hS : v (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) ≤ v 2 * e :=
    le_trans hB (max_le t1 le_rfl)
  have z_sub_x_ne_zero : v (8 : F) ≤ v 2 := by
    have opaque_ten_hypothesis_implication_chain : (8 : F) = 2 * 4 := by norm_num
    have h4 : v (4 : F) ≤ 1 := by simpa using valuation_nat_le_one_valuation_order_invariance_and_selection v 4
    rw [opaque_ten_hypothesis_implication_chain, Valuation.map_mul]
    calc v 2 * v 4 ≤ v 2 * 1 := mul_le_mul' le_rfl h4
      _ = v 2 := mul_one _
  have t2 : v (pairwise_wronskian D c 0 1) / (N * N) ≤ e := by
    rw [div_le_iff₀ (mul_pos hN hN), ← pow_two]
    exact hp
  have bound_on_bind_one_pow_lie_lattice_entry_bounds : v 8 * max e (v (pairwise_wronskian D c 0 1) / (N * N)) ≤ v 2 * e :=
    mul_le_mul' z_sub_x_ne_zero (max_le le_rfl t2)
  calc v (scaled_cross_difference D δ c 2) ≤ N * N * N * max (v (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)))
        (v 8 * max e (v (pairwise_wronskian D c 0 1) / (N * N))) := intro_hypothesis_4
    _ ≤ N * N * N * (v 2 * e) := mul_le_mul' le_rfl (max_le hS bound_on_bind_one_pow_lie_lattice_entry_bounds)
    _ = v 2 * e * N ^ 3 := by rw [pow_three]; ac_rfl

theorem max_valuation_index_1_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (c : Fin 4 → F) (N : Γ) (hN : 0 < N) (h0 : v (c 0) = N)
    (h1 : v (c 1) = N) (h2 : v (c 2) = N) (h3 : v (c 3) = N)
    (hlt : max (v (pairwise_wronskian D c 0 1)) (v (pairwise_wronskian D c 2 3)) <
      Finset.univ.sup fun q : Fin 4 × Fin 4 => v (pairwise_wronskian D c q.1 q.2)) :
    v (pairwise_wronskian D c 1 3) = Finset.univ.sup fun q : Fin 4 × Fin 4 => v (pairwise_wronskian D c q.1 q.2) := by
  obtain ⟨B, hB⟩ : ∃ B, max (v (pairwise_wronskian D c 1 3)) (max (v (pairwise_wronskian D c 0 1)) (v (pairwise_wronskian D c 2 3))) = B :=
    ⟨_, rfl⟩
  have h_lin_comb_bound_2 : v (pairwise_wronskian D c 1 3) ≤ B := hB ▸ le_max_left _ _
  have zero_one_in_off_diag : v (pairwise_wronskian D c 0 1) ≤ B := hB ▸ le_trans (le_max_left _ _) (le_max_right _ _)
  have h_val_bound_3 : v (pairwise_wronskian D c 2 3) ≤ B := hB ▸ le_trans (le_max_right _ _) (le_max_right _ _)
  have cancel : ∀ x y : Γ, N * x ≤ N * y → x ≤ y := fun x y h =>
    not_lt.mp fun hxy => not_le.mpr (mul_lt_mul_of_pos_left hxy hN) h
  have hanti : ∀ i j, v (pairwise_wronskian D c j i) = v (pairwise_wronskian D c i j) := by
    intro i j
    have e : pairwise_wronskian D c j i = -pairwise_wronskian D c i j := by simp only [pairwise_wronskian]; ring
    rw [e, Valuation.map_neg]
  have hz : ∀ i, v (pairwise_wronskian D c i i) ≤ B := fun i => by
    have e : pairwise_wronskian D c i i = 0 := by simp only [pairwise_wronskian]; ring
    rw [e, map_zero]
    exact zero_le'
  have lin_comb_zmod_id : c 1 * pairwise_wronskian D c 0 3 = c 0 * pairwise_wronskian D c 1 3 + c 3 * pairwise_wronskian D c 0 1 := by simp only [pairwise_wronskian]; ring
  have bounded_order_property_holds : c 3 * pairwise_wronskian D c 1 2 = c 2 * pairwise_wronskian D c 1 3 - c 1 * pairwise_wronskian D c 2 3 := by simp only [pairwise_wronskian]; ring
  have h_lin_comb_zmod : c 3 * pairwise_wronskian D c 0 2 = c 2 * pairwise_wronskian D c 0 3 - c 0 * pairwise_wronskian D c 2 3 := by simp only [pairwise_wronskian]; ring
  have h_val_bound_22 : v (pairwise_wronskian D c 0 3) ≤ B := by
    apply cancel
    calc N * v (pairwise_wronskian D c 0 3) = v (c 1 * pairwise_wronskian D c 0 3) := by rw [Valuation.map_mul, h1]
      _ = v (c 0 * pairwise_wronskian D c 1 3 + c 3 * pairwise_wronskian D c 0 1) := by rw [lin_comb_zmod_id]
      _ ≤ max (v (c 0 * pairwise_wronskian D c 1 3)) (v (c 3 * pairwise_wronskian D c 0 1)) := Valuation.map_add _ _ _
      _ ≤ N * B := max_le (by rw [Valuation.map_mul, h0];           exact mul_le_mul' le_rfl h_lin_comb_bound_2)
          (by rw [Valuation.map_mul, h3]; exact mul_le_mul'         le_rfl zero_one_in_off_diag)
  have ad_grade_one_times_grade_two_is_zero : v (pairwise_wronskian D c 1 2) ≤ B := by
    apply cancel
    calc N * v (pairwise_wronskian D c 1 2) = v (c 3 * pairwise_wronskian D c 1 2) := by rw [Valuation.map_mul, h3]
      _ = v (c 2 * pairwise_wronskian D c 1 3 - c 1 * pairwise_wronskian D c 2 3) := by rw [bounded_order_property_holds]
      _ ≤ max (v (c 2 * pairwise_wronskian D c 1 3)) (v (c 1 * pairwise_wronskian D c 2 3)) := Valuation.map_sub _ _ _
      _ ≤ N * B := max_le (by rw [Valuation.map_mul, h2];           exact mul_le_mul' le_rfl h_lin_comb_bound_2)
          (by rw [Valuation.map_mul, h1]; exact mul_le_mul'         le_rfl h_val_bound_3)
  have h_linear_comb_bound_3 : v (pairwise_wronskian D c 0 2) ≤ B := by
    apply cancel
    calc N * v (pairwise_wronskian D c 0 2) = v (c 3 * pairwise_wronskian D c 0 2) := by rw [Valuation.map_mul, h3]
      _ = v (c 2 * pairwise_wronskian D c 0 3 - c 0 * pairwise_wronskian D c 2 3) := by rw [h_lin_comb_zmod]
      _ ≤ max (v (c 2 * pairwise_wronskian D c 0 3)) (v (c 0 * pairwise_wronskian D c 2 3)) := Valuation.map_sub _ _ _
      _ ≤ N * B := max_le (by rw [Valuation.map_mul, h2];           exact mul_le_mul' le_rfl h_val_bound_22)
          (by rw [Valuation.map_mul, h0]; exact mul_le_mul'         le_rfl h_val_bound_3)
  have cubic_diophantine_bound_for_helper_fn : ∀ i j, v (pairwise_wronskian D c i j) ≤ B := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | exact hz _
      | exact zero_one_in_off_diag | exact h_val_bound_3 | exact h_lin_comb_bound_2 | exact h_val_bound_22 | exact ad_grade_one_times_grade_two_is_zero | exact h_linear_comb_bound_3
      | (rw [hanti]; first
          | exact zero_one_in_off_diag | exact h_val_bound_3 | exact h_lin_comb_bound_2 | exact h_val_bound_22 | exact ad_grade_one_times_grade_two_is_zero | exact h_linear_comb_bound_3)
  have ps_val_galois : (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (pairwise_wronskian D c q.1 q.2)) ≤ B :=
    Finset.sup_le fun q _ => cubic_diophantine_bound_for_helper_fn q.1 q.2
  refine le_antisymm (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (pairwise_wronskian D c q.1 q.2))
    (Finset.mem_univ (1, 3))) ?_
  by_contra h
  push_neg at h
  rw [← hB] at ps_val_galois
  exact lt_irrefl _ (lt_of_le_of_lt ps_val_galois (max_lt h hlt))

theorem bound_pair (hR : uniform_shift_bound_section_bundle_quotient) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F) (h2 : v 2 < 1)
    (hap : approximation_sequence 2 v δ) (c : Fin 4 → F) (hc : sub_equiv_inductive D c) (hem : term_qmmesj v c = 1)
    (hr1_witness : term_qmmesj v (swap_last_two c) = 1) (hnb : term_ajacic v c < 1) (hnn : cross_pair_norm D v c < pair_sup D v c)
    (h_intro_hypothesis : def_valuation_family_main_theorem_10 D v δ c ≤ (v 2 * pair_sup D v c ^ 2) ^ 2)
    (h_remaining_5 : def_valuation_family_main_theorem_10 D v δ (swap_last_two c) ≤ (v 2 * pair_sup D v c ^ 2) ^ 2) :
    extended_model D v δ c 0 ≤ v 2 * pair_sup D v c ∧ extended_model D v δ c 2 ≤ v 2 * pair_sup D v c := by
  have hn : ∀ a : Fin 4 → F,
      norm_sup v a = max (max (v (a 0)) (v (a 1))) (max (v (a 2)) (v (a 3))) := fun a => fin_four_sup_equals_nested_max
  obtain ⟨N, hN⟩ : ∃ N, norm_sup v c = N := ⟨_, rfl⟩
  have hc1 : c 1 ≠ 0 := hc.ne 1
  have hc3 : c 3 ≠ 0 := hc.ne 3
  have valuation_bound_submodule_2 : N ≠ 0 := by
    rw [← hN, hn]
    exact ne_of_gt (lt_of_lt_of_le ((Valuation.pos_iff _).mpr hc1)
      (le_trans (le_max_right _ _) (le_max_left _ _)))
  have h_intro_14 : 0 < N := lt_of_le_of_ne zero_le' (Ne.symm valuation_bound_submodule_2)
  have h_pow_ne_zero_3 := hem
  rw [term_qmmesj, hN] at h_pow_ne_zero_3
  have kron_delta_eq_one := hr1_witness
  rw [term_qmmesj, norm_invariant_under_valuation_order_invariance_and_selection_2, hN] at kron_delta_eq_one
  have e0 : swap_last_two c 0 = c 2 := rfl
  have e1 : swap_last_two c 1 = c 3 := rfl
  rw [e0, e1] at kron_delta_eq_one
  have hnab_bound := hnb
  rw [term_ajacic, hN] at hnab_bound
  have h_max_eq_sup : max (v (c 0)) (v (c 1)) = N := (div_eq_one_iff_eq valuation_bound_submodule_2).mp h_pow_ne_zero_3
  have h_pow_le_6 : max (v (c 2)) (v (c 3)) = N := (div_eq_one_iff_eq valuation_bound_submodule_2).mp kron_delta_eq_one
  have h_v_lt_bound : v (diff_eighth_powers c) < N ^ 8 := (div_lt_one₀ (pow_pos h_intro_14 8)).mp hnab_bound
  have h_b_e_scaling : c 2 ^ 8 - c 3 ^ 8 = diff_eighth_powers c := by
    simp only [diff_eighth_powers]; linear_combination (-1 : F) * hc.eq
  obtain ⟨h_radius_ineq, h_dist_bound_3, -⟩ := valuation_eighth_power_bound_valuation_order_invariance_and_selection v h2 (c 0) (c 1) N hc1 h_max_eq_sup h_v_lt_bound
  obtain ⟨h_divisibility_3, h_approx_const_eq, -⟩ := valuation_eighth_power_bound_valuation_order_invariance_and_selection v h2 (c 2) (c 3) N hc3 h_pow_le_6 (by rw [h_b_e_scaling]; exact h_v_lt_bound)
  obtain ⟨M, hM⟩ : ∃ M, (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (pairwise_wronskian D c q.1 q.2)) = M :=
    ⟨_, rfl⟩
  have hep : pair_sup D v c = M / N ^ 2 := by rw [pair_sup, hN, hM]
  have hsup : ∀ i j, v (pairwise_wronskian D c i j) ≤ M := fun i j => hM ▸
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (pairwise_wronskian D c q.1 q.2)) (Finset.mem_univ (i, j))
  have h_max_lt_m : max (v (pairwise_wronskian D c 0 1)) (v (pairwise_wronskian D c 2 3)) < M := by
    have h := hnn
    rw [cross_pair_norm, hep, hN, div_lt_div_iff₀ (pow_pos h_intro_14 2) (pow_pos h_intro_14 2)] at h
    exact lt_of_mul_lt_mul_right h zero_le'
  have omega1_relation : 0 < M := lt_of_le_of_lt zero_le' h_max_lt_m
  have hE : 0 < pair_sup D v c := by rw [hep]; exact div_pos omega1_relation (pow_pos h_intro_14 2)
  have norm_sum_eq_m : M = pair_sup D v c * N ^ 2 := (div_eq_iff (pow_ne_zero 2 valuation_bound_submodule_2)).mp hep.symm
  have h_extra_21 : v (pairwise_wronskian D c 1 3) = M := by
    rw [← hM]
    exact max_valuation_index_1_3 D v c N h_intro_14 h_radius_ineq h_dist_bound_3 h_divisibility_3 h_approx_const_eq (hM ▸ h_max_lt_m)
  have h4 : v 4 = v 2 ^ 2 := by rw [← map_pow]; norm_num
  have hpos : term_hjnnub D v c ≤ def_valuation_family_main_theorem_10 D v δ c := by
    unfold def_valuation_family_main_theorem_10; exact le_trans (le_max_right _ _) (le_max_left _ _)
  simp only [term_hjnnub, hem, one_pow, one_mul, mul_one] at hpos
  have predicate_counting_bound : term_ajacic v c ≤ v 4 := by
    by_contra hb
    push_neg at hb
    have corollary_Q : 0 < term_ajacic v c := lt_of_le_of_lt zero_le' hb
    rw [max_eq_left hb.le, div_le_iff₀ corollary_Q] at hpos
    have : pair_sup D v c ^ 4 * term_ajacic v c ^ 2 < pair_sup D v c ^ 4 * term_ajacic v c ^ 2 := by
      calc pair_sup D v c ^ 4 * term_ajacic v c ^ 2 ≤ def_valuation_family_main_theorem_10 D v δ c * term_ajacic v c := hpos
        _ ≤ (v 2 * pair_sup D v c ^ 2) ^ 2 * term_ajacic v c := mul_le_mul' h_intro_hypothesis le_rfl
        _ = v 4 * pair_sup D v c ^ 4 * term_ajacic v c := by rw [mul_pow, h4, ← pow_mul]
        _ < term_ajacic v c * pair_sup D v c ^ 4 * term_ajacic v c := by
            refine mul_lt_mul_of_pos_right ?_ corollary_Q
            exact mul_lt_mul_of_pos_right hb (pow_pos hE 4)
        _ = pair_sup D v c ^ 4 * term_ajacic v c ^ 2 := by rw [mul_comm (term_ajacic v c), mul_assoc, ← pow_two]
    exact lt_irrefl _ this
  have h_val_bound_2 : v (diff_eighth_powers c) ≤ v 4 * N ^ 8 := by
    have h := predicate_counting_bound
    rw [term_ajacic, hN, div_le_iff₀ (pow_pos h_intro_14 8)] at h
    exact h
  have sq_le : ∀ x y : Γ, x ^ 2 ≤ y ^ 2 → x ≤ y := fun x y h =>
    not_lt.mp fun hlt => not_le.mpr (pow_lt_pow_left₀ hlt zero_le' (by norm_num)) h
  have lift_zeros_mod_nilpotent : v (def_valuation_family_main_theorem_3 D δ c) ≤ v 2 * pair_sup D v c ^ 2 := by
    apply sq_le
    refine le_trans ?_ h_intro_hypothesis
    unfold def_valuation_family_main_theorem_10
    rw [if_pos (by rw [hem, one_pow]; exact hnb)]
    exact le_max_right _ _
  have index_conv_eq : diff_eighth_powers (swap_last_two c) = diff_eighth_powers c := by rw [← h_b_e_scaling]; rfl
  have h_counting_bound : term_ajacic v (swap_last_two c) = term_ajacic v c := by rw [term_ajacic, term_ajacic, index_conv_eq, norm_invariant_under_valuation_order_invariance_and_selection_2]
  have h_val_bound_14 : v (def_valuation_family_main_theorem_3 D δ (swap_last_two c)) ≤ v 2 * pair_sup D v c ^ 2 := by
    apply sq_le
    refine le_trans ?_ h_remaining_5
    unfold def_valuation_family_main_theorem_10
    rw [if_pos (by rw [hr1_witness, one_pow, h_counting_bound]; exact hnb)]
    exact le_max_right _ _
  have is_homogeneous : v (lam D c) = pair_sup D v c := by
    have e : pairwise_wronskian D c 3 1 = -pairwise_wronskian D c 1 3 := by simp only [pairwise_wronskian]; ring
    rw [lam, Valuation.map_div, Valuation.map_mul, e, Valuation.map_neg, h_dist_bound_3, h_approx_const_eq, h_extra_21, hep,
      pow_two]
  have h_lam_bound_2 : v (lam D (swap_last_two c)) = pair_sup D v c := by
    rw [lam, Valuation.map_div, Valuation.map_mul]
    show v (pairwise_wronskian D c 1 3) / (v (c 3) * v (c 1)) = _
    rw [h_approx_const_eq, h_dist_bound_3, h_extra_21, hep, pow_two]
  have hermitian_matrix_eq : ∀ i, swap_last_two c i ≠ 0 := by
    intro i
    fin_cases i
    exacts [hc.ne 2, hc.ne 3, hc.ne 0, hc.ne 1]
  have hmi : scaled_cross_difference D δ (swap_last_two c) 2 = scaled_cross_difference D δ c 0 := by
    have s0 : (2 : Fin 4).succAbove 0 = 0 := by decide
    have s1 : (2 : Fin 4).succAbove 1 = 1 := by decide
    have s2 : (2 : Fin 4).succAbove 2 = 3 := by decide
    have t0 : (0 : Fin 4).succAbove 0 = 1 := by decide
    have t1 : (0 : Fin 4).succAbove 1 = 2 := by decide
    have t2 : (0 : Fin 4).succAbove 2 = 3 := by decide
    simp only [scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three, Matrix.of_apply, s0, s1, s2, t0, t1, t2,
      Function.comp_apply]
    have a0 : swap_last_two c 0 = c 2 := rfl
    have a1 : swap_last_two c 1 = c 3 := rfl
    have a3 : swap_last_two c 3 = c 1 := rfl
    simp only [a0, a1, a3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    ring
  have max_val_second_pair := valuation_index2_bound hR K F D v δ h2 hap c hc.ne N (pair_sup D v c) h_radius_ineq h_dist_bound_3 h_approx_const_eq h_intro_14 h_val_bound_2
    is_homogeneous hE (le_trans (le_max_left _ _) (le_of_lt (norm_sum_eq_m ▸ h_max_lt_m))) lift_zeros_mod_nilpotent
  have m0 := valuation_index2_bound hR K F D v δ h2 hap (swap_last_two c) hermitian_matrix_eq N (pair_sup D v c) h_divisibility_3 h_approx_const_eq h_dist_bound_3 h_intro_14
    (by rw [index_conv_eq]; exact h_val_bound_2) h_lam_bound_2 hE
    (le_trans (le_max_right _ _) (le_of_lt (norm_sum_eq_m ▸ h_max_lt_m))) h_val_bound_14
  rw [hmi] at m0
  constructor
  · rw [extended_model, hN, div_le_iff₀ (pow_pos h_intro_14 3)]
    exact m0
  · rw [extended_model, hN, div_le_iff₀ (pow_pos h_intro_14 3)]
    exact max_val_second_pair

theorem ordered_semiring_mul_left_cancel_le {x y z : Γ} (hz : 0 < z) (h : z * x ≤ z * y) : x ≤ y := by
  by_contra hxy
  rw [not_le] at hxy
  exact absurd h (not_le.mpr (mul_lt_mul_of_pos_left hxy hz))

theorem sq_le_sq_implies_le_valuation_component_multiplicative_laws {x y : Γ} (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  by_contra hxy
  rw [not_le] at hxy
  exact absurd h (not_le.mpr (pow_lt_pow_left₀ hxy zero_le' (by norm_num)))

theorem valuation_x_times_x_plus_2u_bound {F : Type} [Field F] (v : Valuation F Γ) (x u : F) (U : Γ)
    (hu : v u ≤ U) (h : v (x * (x + 2 * u)) ≤ (v 2 * U) ^ 2) : v x ≤ v 2 * U := by
  by_contra hx
  rw [not_le] at hx
  have h2u : v (2 * u) < v x := by
    rw [Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_mul' le_rfl hu) hx
  rw [Valuation.map_mul, Valuation.map_add_eq_of_lt_left _ h2u, ← pow_two] at h
  exact absurd h (not_le.mpr (pow_lt_pow_left₀ hx zero_le' (by norm_num)))

theorem ordered_semiring_mul_right_cancel_le {x y z : Γ} (hz : 0 < z) (h : x * z ≤ y * z) : x ≤ y := by
  by_contra hxy
  rw [not_le] at hxy
  exact absurd h (not_le.mpr (mul_lt_mul_of_pos_right hxy hz))

theorem valuation_conjunction_bound_case (hR : uniform_shift_bound_section_bundle_quotient) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F)
    (h2 : v 2 < 1) (hap : approximation_sequence 2 v δ) (c : Fin 4 → F) (hc : sub_equiv_inductive D c) (hem : term_qmmesj v c < 1)
    (hpn : def_valuation_family_main_theorem_6 D v c < term_qmmesj v c * pair_sup D v c)
    (h_intro_hypothesis : def_valuation_family_main_theorem_10 D v δ c ≤ (v 2 * (term_qmmesj v c * pair_sup D v c) ^ 2) ^ 2)
    (h_det_norm_lower_bound : v 4 * (term_qmmesj v c * pair_sup D v c) ^ 2 < cross_pair_norm D v c * pair_sup D v c)
    (h13 : v (pairwise_wronskian D c 1 3) = pair_sup D v c * norm_sup v c ^ 2) :
    term_ajacic v c ≤ v 4 * term_qmmesj v c ^ 8 ∧ v (pairwise_wronskian D c 2 3) < v (pairwise_wronskian D c 0 1) ∧
      extended_model D v δ c 2 ≤ v 2 * (term_qmmesj v c * pair_sup D v c) ∧
      extended_model D v δ c 3 ≤ v 2 * (term_qmmesj v c * pair_sup D v c) := by
  have := char_zero_inherits (K := K) (F := F)
  have hn : norm_sup v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := fin_four_sup_equals_nested_max
  have h_pow_pos : term_hjnnub D v c ≤ def_valuation_family_main_theorem_10 D v δ c := by
    unfold def_valuation_family_main_theorem_10; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have counting_bound_3 : term_ajacic v c < term_qmmesj v c ^ 8 → v (def_valuation_family_main_theorem_3 D δ c) ^ 2 ≤ def_valuation_family_main_theorem_10 D v δ c := by
    intro h; unfold def_valuation_family_main_theorem_10; rw [if_pos h]; exact le_max_right _ _
  obtain ⟨N, hN⟩ : ∃ N, norm_sup v c = N := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, max (v (c 0)) (v (c 1)) = m := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, term_qmmesj v c = e := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, pair_sup D v c = E := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, v (pairwise_wronskian D c 0 1) = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, v (pairwise_wronskian D c 2 3) = b := ⟨_, rfl⟩
  have hc1 : c 1 ≠ 0 := hc.ne 1
  have hc3 : c 3 ≠ 0 := hc.ne 3
  have hmp : 0 < m := by
    rw [← hm]; exact lt_of_lt_of_le ((Valuation.pos_iff _).mpr hc1) (le_max_right _ _)
  have h_ceil_le : m ≤ N := by rw [← hm, ← hN, hn]; exact le_max_left _ _
  have h_intro_14 : 0 < N := lt_of_lt_of_le hmp h_ceil_le
  have hmN : m < N := by
    rw [term_qmmesj, hm, hN] at hem; exact (div_lt_one₀ h_intro_14).mp hem
  have term_ukhbto : m = e * N := by rw [← he, term_qmmesj, hm, hN, div_mul_cancel₀ _ (ne_of_gt h_intro_14)]
  have hep : 0 < e := by rw [← he, term_qmmesj, hm, hN]; exact div_pos hmp h_intro_14
  have global_presentation_existence_conjecture_trivial : (0 : Γ) < v 2 := (Valuation.pos_iff _).mpr two_ne_zero
  have h4 : v 4 = v 2 ^ 2 := by rw [← map_pow]; norm_num
  have z_sub_x_ne_zero : v 8 = v 2 ^ 3 := by rw [← map_pow]; norm_num
  have numeric_ineq : v 4 < 1 := by
    rw [h4, pow_two]
    calc v 2 * v 2 < 1 * v 2 := mul_lt_mul_of_pos_right h2 global_presentation_existence_conjecture_trivial
      _ = v 2 := one_mul _
      _ < 1 := h2
  have ha0 : 0 < a := by rw [← ha]; exact (Valuation.pos_iff _).mpr (hc.coprime_quadruple_derivative_nonzero 0 1 (by decide))
  have corollary_Q : 0 < b := by rw [← hb]; exact (Valuation.pos_iff _).mpr (hc.coprime_quadruple_derivative_nonzero 2 3 (by decide))
  have term_fotevt : v (pairwise_wronskian D c 1 3) = E * N ^ 2 := by rw [h13, hE, hN]
  have h_trunc_error_bound : 0 < E := by
    have h := (Valuation.pos_iff v).mpr (hc.coprime_quadruple_derivative_nonzero 1 3 (by decide))
    rw [term_fotevt] at h
    exact lt_of_le_of_ne zero_le' (fun h0 => by rw [← h0, zero_mul] at h; exact lt_irrefl _ h)
  rw [he, hE] at hpn h_intro_hypothesis h_det_norm_lower_bound
  rw [he] at counting_bound_3
  rw [he, hE]
  have hB1 : term_ajacic v c ≤ v 4 * e ^ 8 := by
    by_contra hlt
    rw [not_le] at hlt
    have b_zero_eq : 0 < term_ajacic v c := lt_of_le_of_lt zero_le' hlt
    have h := h_pow_pos.trans h_intro_hypothesis
    rw [term_hjnnub, he, hE, max_eq_left hlt.le, div_le_iff₀ (mul_pos (pow_pos hep 4) b_zero_eq)] at h
    have e1 : (v 2 * (e * E) ^ 2) ^ 2 * (e ^ 4 * term_ajacic v c) =
        E ^ 4 * term_ajacic v c * (v 4 * e ^ 8) := by
      rw [h4, show e ^ 8 = e ^ 4 * e ^ 4 from pow_add e 4 4]
      simp only [mul_pow, ← pow_mul, Nat.reduceMul, mul_comm, mul_assoc, mul_left_comm]
    rw [e1] at h
    have h' : E ^ 4 * term_ajacic v c * term_ajacic v c ≤ E ^ 4 * term_ajacic v c * (v 4 * e ^ 8) :=
      calc E ^ 4 * term_ajacic v c * term_ajacic v c = E ^ 4 * term_ajacic v c ^ 2 := by rw [mul_assoc, ← pow_two]
        _ ≤ _ := h
    exact absurd h' (not_le.mpr (mul_lt_mul_of_pos_left hlt (mul_pos (pow_pos h_trunc_error_bound 4) b_zero_eq)))

  have counting_bound : term_ajacic v c < e ^ 8 :=
    lt_of_le_of_lt hB1 (by
      calc v 4 * e ^ 8 < 1 * e ^ 8 := mul_lt_mul_of_pos_right numeric_ineq (pow_pos hep 8)
        _ = e ^ 8 := one_mul _)
  have hbe : v (diff_eighth_powers c) ≤ v 4 * m ^ 8 := by
    have h := hB1
    rw [term_ajacic, hN, div_le_iff₀ (pow_pos h_intro_14 8)] at h
    rw [term_ukhbto, mul_pow, ← mul_assoc]; exact h
  have h_v_lt_bound : v (diff_eighth_powers c) < m ^ 8 :=
    lt_of_le_of_lt hbe (by
      calc v 4 * m ^ 8 < 1 * m ^ 8 := mul_lt_mul_of_pos_right numeric_ineq (pow_pos hmp 8)
        _ = m ^ 8 := one_mul _)
  have h_b_e_scaling : c 2 ^ 8 - c 3 ^ 8 = diff_eighth_powers c := by
    simp only [diff_eighth_powers]; linear_combination (-1 : F) * hc.eq
  obtain ⟨period_pair_lattice, h_witness_17, -⟩ := valuation_eighth_power_bound_valuation_order_invariance_and_selection v h2 (c 0) (c 1) m hc1 hm h_v_lt_bound
  have max_val_eq_n : max (v (c 2)) (v (c 3)) = N := by
    rcases le_total m (max (v (c 2)) (v (c 3))) with h | h
    · rw [← hN, hn, hm, max_eq_right h]
    · exfalso; rw [← hN, hn, hm, max_eq_left h] at hmN; exact lt_irrefl _ hmN
  obtain ⟨h_divisibility_3, h_approx_const_eq, -⟩ := valuation_eighth_power_bound_valuation_order_invariance_and_selection v h2 (c 2) (c 3) N hc3 max_val_eq_n (by
    rw [h_b_e_scaling]; exact h_v_lt_bound.trans (pow_lt_pow_left₀ hmN zero_le' (by norm_num)))
  have h_cell_property : v 4 * m ^ 2 * E < max a b := by
    rw [cross_pair_norm, hN, ha, hb, div_mul_eq_mul_div, lt_div_iff₀ (pow_pos h_intro_14 2)] at h_det_norm_lower_bound
    have e1 : v 4 * (e * E) ^ 2 * N ^ 2 = v 4 * m ^ 2 * E * E := by
      rw [term_ukhbto]; simp only [pow_two, mul_comm, mul_assoc, mul_left_comm]
    rw [e1] at h_det_norm_lower_bound
    exact lt_of_mul_lt_mul_right h_det_norm_lower_bound zero_le'
  have hsum : c 2 ^ 7 * c 1 * pairwise_wronskian D c 2 3 =
      c 0 ^ 7 * c 3 * pairwise_wronskian D c 0 1 + diff_eighth_powers c * pairwise_wronskian D c 1 3 := by
    linear_combination algebraic_identity_eighth_powers_valuation_order_invariance_and_selection D c hc.eq
  have complex_sign_to_zmod2 : N ^ 7 * m * b ≤ max (m ^ 7 * N * a) (v (diff_eighth_powers c) * (E * N ^ 2)) := by
    have h := Valuation.map_add v (c 0 ^ 7 * c 3 * pairwise_wronskian D c 0 1) (diff_eighth_powers c * pairwise_wronskian D c 1 3)
    rw [← hsum] at h
    simpa only [Valuation.map_mul, map_pow, h_divisibility_3, h_witness_17, period_pair_lattice, h_approx_const_eq, term_fotevt, ha, hb] using h
  have hab : b < a := by
    by_contra hba
    rw [not_lt] at hba
    rw [max_eq_right hba] at h_cell_property
    rcases le_max_iff.mp complex_sign_to_zmod2 with h | h
    · have h1 : m ^ 7 * N * a ≤ m ^ 7 * N * b := mul_le_mul' le_rfl hba
      have h3 : m ^ 7 * N * b < N ^ 7 * m * b := by
        have e1 : m ^ 7 * N * b = m ^ 6 * (m * N * b) := by
          rw [show m ^ 7 = m ^ 6 * m from pow_succ m 6]
          simp only [mul_comm, mul_assoc, mul_left_comm]
        have e2 : N ^ 7 * m * b = N ^ 6 * (m * N * b) := by
          rw [show N ^ 7 = N ^ 6 * N from pow_succ N 6]
          simp only [mul_comm, mul_assoc, mul_left_comm]
        rw [e1, e2]
        exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hmN zero_le' (by norm_num))
          (mul_pos (mul_pos hmp h_intro_14) corollary_Q)
      exact lt_irrefl _ (lt_of_le_of_lt (h.trans h1) h3)
    · have h1 : v (diff_eighth_powers c) * (E * N ^ 2) ≤ v 4 * m ^ 8 * (E * N ^ 2) := mul_le_mul' hbe le_rfl
      have e1 : v 4 * m ^ 8 * (E * N ^ 2) = v 4 * m ^ 2 * E * (m ^ 5 * (m * N ^ 2)) := by
        rw [show m ^ 8 = m ^ 2 * m ^ 6 from pow_add m 2 6,
          show m ^ 6 = m ^ 5 * m from pow_succ m 5]; simp only [mul_comm, mul_assoc, mul_left_comm]
      have e2 : N ^ 7 * m * b = b * (N ^ 5 * (m * N ^ 2)) := by
        rw [show N ^ 7 = N ^ 5 * N ^ 2 from pow_add N 5 2]
        simp only [mul_comm, mul_assoc, mul_left_comm]
      have h3 : v 4 * m ^ 2 * E * (m ^ 5 * (m * N ^ 2)) < b * (N ^ 5 * (m * N ^ 2)) :=
        calc v 4 * m ^ 2 * E * (m ^ 5 * (m * N ^ 2)) < b * (m ^ 5 * (m * N ^ 2)) :=
              mul_lt_mul_of_pos_right h_cell_property
                (mul_pos (pow_pos hmp 5) (mul_pos hmp (pow_pos h_intro_14 2)))
          _ ≤ b * (N ^ 5 * (m * N ^ 2)) :=
              mul_le_mul' le_rfl (mul_le_mul' (pow_le_pow_left₀ zero_le' hmN.le 5) le_rfl)
      rw [← e1, ← e2] at h3
      exact lt_irrefl _ (lt_of_le_of_lt (h.trans h1) h3)

  have l_pos : lam D c ≠ 0 := by
    simp only [lam]; exact div_ne_zero (hc.coprime_quadruple_derivative_nonzero 3 1 (by decide)) (mul_ne_zero hc1 hc3)
  have h31 : v (pairwise_wronskian D c 3 1) = E * N ^ 2 := by
    have e : pairwise_wronskian D c 3 1 = -pairwise_wronskian D c 1 3 := by simp only [pairwise_wronskian]; ring
    rw [e, Valuation.map_neg, term_fotevt]
  obtain ⟨L, hL⟩ : ∃ L, v (lam D c) = L := ⟨_, rfl⟩
  have hLp : 0 < L := by rw [← hL]; exact (Valuation.pos_iff _).mpr l_pos
  have h_support_finite : m * L = E * N := by
    have h : L * (m * N) = E * N ^ 2 := by
      rw [← hL, lam, Valuation.map_div, Valuation.map_mul, h31, h_witness_17, h_approx_const_eq,
        div_mul_cancel₀ _ (mul_ne_zero (ne_of_gt hmp) (ne_of_gt h_intro_14))]
    apply mul_right_cancel₀ (ne_of_gt h_intro_14)
    calc m * L * N = L * (m * N) := by simp only [mul_comm, mul_assoc, mul_left_comm]
      _ = E * N ^ 2 := h
      _ = E * N * N := by rw [pow_two, mul_assoc]
  have h_final_prop : v (def_valuation_family_main_theorem_3 D δ c) ≤ v 2 * (e * E) ^ 2 :=
    sq_le_sq_implies_le_valuation_component_multiplicative_laws ((counting_bound_3 counting_bound).trans h_intro_hypothesis)
  have h_val_ineq : v (def_valuation_family_main_theorem_3 D δ c) * N ^ 2 ≤ v 2 * m ^ 2 * E ^ 2 :=
    calc v (def_valuation_family_main_theorem_3 D δ c) * N ^ 2 ≤ v 2 * (e * E) ^ 2 * N ^ 2 := mul_le_mul' h_final_prop le_rfl
      _ = v 2 * m ^ 2 * E ^ 2 := by
        rw [term_ukhbto]; simp only [mul_pow, mul_comm, mul_assoc, mul_left_comm]
  have hB := valuation_symbol_ratio_bound hR K F D v δ h2 hap c hc.ne (period_pair_lattice.trans h_witness_17.symm)
    (by rw [h_witness_17]; exact hbe) l_pos
  obtain ⟨algebraic_dependence_matroid_closure, alg_dep_matroid_closure⟩ : ∃ algebraic_dependence_matroid_closure, v (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) = algebraic_dependence_matroid_closure := ⟨_, rfl⟩
  rw [h_approx_const_eq, h_witness_17, hL, alg_dep_matroid_closure] at hB
  have h_mem_filter_3 : m * algebraic_dependence_matroid_closure ≤ v 2 * E * N := by
    rcases le_max_iff.mp hB with h | h
    · have h' : m * algebraic_dependence_matroid_closure * (m ^ 4 * L) ≤ v 2 * E * N * (m ^ 4 * L) :=
        calc m * algebraic_dependence_matroid_closure * (m ^ 4 * L)
            ≤ m * (v (def_valuation_family_main_theorem_3 D δ c) * N ^ 4 / (m ^ 4 * L)) * (m ^ 4 * L) :=
              mul_le_mul' (mul_le_mul' le_rfl h) le_rfl
          _ = m * (v (def_valuation_family_main_theorem_3 D δ c) * N ^ 4) := by
              rw [mul_assoc m, div_mul_cancel₀ _ (ne_of_gt (mul_pos (pow_pos hmp 4) hLp))]
          _ = (m * N ^ 2) * (v (def_valuation_family_main_theorem_3 D δ c) * N ^ 2) := by
              rw [show N ^ 4 = N ^ 2 * N ^ 2 from pow_add N 2 2]
              simp only [mul_comm, mul_assoc, mul_left_comm]
          _ ≤ (m * N ^ 2) * (v 2 * m ^ 2 * E ^ 2) := mul_le_mul' le_rfl h_val_ineq
          _ = v 2 * E * N * (m ^ 3 * (E * N)) := by
              rw [show m ^ 3 = m ^ 2 * m from pow_succ m 2, pow_two E, pow_two N]
              simp only [mul_comm, mul_assoc, mul_left_comm]
          _ = v 2 * E * N * (m ^ 4 * L) := by
              rw [← h_support_finite, show m ^ 4 = m ^ 3 * m from pow_succ m 3]
              simp only [mul_comm, mul_assoc, mul_left_comm]
      exact ordered_semiring_mul_right_cancel_le (mul_pos (pow_pos hmp 4) hLp) h'
    · calc m * algebraic_dependence_matroid_closure ≤ m * (v 2 * L) := mul_le_mul' le_rfl h
        _ = v 2 * (m * L) := by simp only [mul_comm, mul_assoc, mul_left_comm]
        _ = v 2 * E * N := by rw [h_support_finite, mul_assoc]
  have hpa : a < m * E * N := by
    rw [def_valuation_family_main_theorem_6, hN, ha, div_lt_iff₀ (pow_pos h_intro_14 2)] at hpn
    calc a < e * E * N ^ 2 := hpn
      _ = m * E * N := by rw [term_ukhbto, pow_two]; simp only [mul_comm, mul_assoc, mul_left_comm]
  have hC := valuation_upper_bound_2 D v δ hap c hc.ne
  rw [period_pair_lattice, h_witness_17, h_approx_const_eq, alg_dep_matroid_closure, hL, ha] at hC
  have h_v8_le_v2 : v 8 ≤ v 2 := by
    rw [z_sub_x_ne_zero, pow_succ]
    calc v 2 ^ 2 * v 2 ≤ 1 * v 2 := mul_le_mul' (by rw [← h4]; exact numeric_ineq.le) le_rfl
      _ = v 2 := one_mul _
  have hmM : m * max algebraic_dependence_matroid_closure (v 8 * max L (a / (m * m))) ≤ v 2 * E * N := by
    rcases max_choice algebraic_dependence_matroid_closure (v 8 * max L (a / (m * m))) with h | h <;> rw [h]
    · exact h_mem_filter_3
    · rcases max_choice L (a / (m * m)) with h' | h' <;> rw [h']
      · calc m * (v 8 * L) ≤ m * (v 2 * L) := mul_le_mul' le_rfl (mul_le_mul' h_v8_le_v2 le_rfl)
          _ = v 2 * (m * L) := by simp only [mul_comm, mul_assoc, mul_left_comm]
          _ = v 2 * E * N := by rw [h_support_finite, mul_assoc]
      · have h'' : m * (v 8 * (a / (m * m))) * m ≤ v 2 * E * N * m :=
          calc m * (v 8 * (a / (m * m))) * m ≤ m * (v 2 * (a / (m * m))) * m :=
                mul_le_mul' (mul_le_mul' le_rfl (mul_le_mul' h_v8_le_v2 le_rfl)) le_rfl
            _ = v 2 * (a / (m * m) * (m * m)) := by simp only [mul_comm, mul_assoc, mul_left_comm]
            _ = v 2 * a := by rw [div_mul_cancel₀ _ (ne_of_gt (mul_pos hmp hmp))]
            _ ≤ v 2 * (m * E * N) := mul_le_mul' le_rfl hpa.le
            _ = v 2 * E * N * m := by simp only [mul_comm, mul_assoc, mul_left_comm]
        exact ordered_semiring_mul_right_cancel_le hmp h''
  have iterated_tower_bounds_2 : v (scaled_cross_difference D δ c 2) ≤ v 2 * m * E * N ^ 2 :=
    calc v (scaled_cross_difference D δ c 2) ≤ m * m * N * max algebraic_dependence_matroid_closure (v 8 * max L (a / (m * m))) := hC
      _ = (m * N) * (m * max algebraic_dependence_matroid_closure (v 8 * max L (a / (m * m)))) := by
        simp only [mul_comm, mul_assoc, mul_left_comm]
      _ ≤ (m * N) * (v 2 * E * N) := mul_le_mul' le_rfl hmM
      _ = v 2 * m * E * N ^ 2 := by rw [pow_two]; simp only [mul_comm, mul_assoc, mul_left_comm]
  have hconv : ∀ x : F, v x ≤ v 2 * m * E * N ^ 2 → v x / N ^ 3 ≤ v 2 * (e * E) := by
    intro x hx
    rw [div_le_iff₀ (pow_pos h_intro_14 3)]
    calc v x ≤ v 2 * m * E * N ^ 2 := hx
      _ = v 2 * (e * E) * N ^ 3 := by
        rw [term_ukhbto, show N ^ 3 = N ^ 2 * N from pow_succ N 2]
        simp only [mul_comm, mul_assoc, mul_left_comm]

  have hD : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2) := by
    have h_sigma_eval_sub := congrArg D hc.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h_sigma_eval_sub
    have h_m_bound : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h_m_bound
    norm_num at h_sigma_eval_sub
    linear_combination h_sigma_eval_sub
  have fiber_product_construction := cross_relation_3 D δ c hc3 hc.eq hD
  generalize hQ : 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) -
    c 2 ^ 7 * δ (c 2)) = Q at fiber_product_construction
  have hrel := (hR K F v δ h2 hap).1 c hc.eq
  rw [hQ, hN] at hrel
  have h_x_le_shift : v (c 0 ^ 4 - c 1 ^ 4) ≤ v 2 * N ^ 4 := by
    apply valuation_x_times_x_plus_2u_bound v _ (c 1 ^ 4) (N ^ 4)
    · rw [map_pow, h_witness_17]; exact pow_le_pow_left₀ zero_le' h_ceil_le 4
    · have e : (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 1 ^ 4 + 2 * c 1 ^ 4) = diff_eighth_powers c := by
        simp only [diff_eighth_powers]; ring
      rw [e, mul_pow, show (N ^ 4) ^ 2 = N ^ 8 from (pow_mul N 4 2).symm, ← h4]
      exact hbe.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le' h_ceil_le 8))
  have h_y_in_ball : v (c 3 ^ 4 - c 2 ^ 4) ≤ v 2 * N ^ 4 := by
    apply valuation_x_times_x_plus_2u_bound v _ (c 2 ^ 4) (N ^ 4)
    · exact le_of_eq (by rw [map_pow, h_divisibility_3])
    · have e : (c 3 ^ 4 - c 2 ^ 4) * (c 3 ^ 4 - c 2 ^ 4 + 2 * c 2 ^ 4) = -diff_eighth_powers c := by
        simp only [diff_eighth_powers]; linear_combination hc.eq
      rw [e, Valuation.map_neg, mul_pow, show (N ^ 4) ^ 2 = N ^ 8 from (pow_mul N 4 2).symm,
        ← h4]
      exact hbe.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le' h_ceil_le 8))
  have h_component_weight_2 : v (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ≤ v 2 * N ^ 4 := by
    have e : c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4 =
        (c 0 ^ 4 - c 1 ^ 4) + (c 3 ^ 4 - c 2 ^ 4) := by ring
    rw [e]; exact (Valuation.map_add _ _ _).trans (max_le h_x_le_shift h_y_in_ball)
  have hq : v ((c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2) ≤ v 2 * N ^ 8 := by
    rw [Valuation.map_div, map_pow, div_le_iff₀ global_presentation_existence_conjecture_trivial]
    calc v (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 ≤ (v 2 * N ^ 4) ^ 2 :=
          pow_le_pow_left₀ zero_le' h_component_weight_2 2
      _ = v 2 * N ^ 8 * v 2 := by
          rw [mul_pow, show (N ^ 4) ^ 2 = N ^ 8 from (pow_mul N 4 2).symm, pow_two]
          simp only [mul_comm, mul_assoc, mul_left_comm]
  have h_q_exists_4 : v Q ≤ v 2 * N ^ 8 := by
    have e : Q = (Q + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2) -
        (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2 := by ring
    rw [e]; exact (Valuation.map_sub _ _ _).trans (max_le hrel hq)
  have h7 : N ^ 7 * v (scaled_cross_difference D δ c 3) ≤ N ^ 7 * (v 2 * m * E * N ^ 2) := by
    have h := Valuation.map_sub v (c 3 ^ 7 * scaled_cross_difference D δ c 2) (pairwise_wronskian D c 0 1 * Q)
    rw [← fiber_product_construction, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_pow, map_pow,
      h_divisibility_3, h_approx_const_eq, ha] at h
    refine h.trans (max_le (mul_le_mul' le_rfl iterated_tower_bounds_2) ?_)
    calc a * v Q ≤ (m * E * N) * (v 2 * N ^ 8) := mul_le_mul' hpa.le h_q_exists_4
      _ = N ^ 7 * (v 2 * m * E * N ^ 2) := by
        rw [show N ^ 8 = N ^ 7 * N from pow_succ N 7, pow_two]
        simp only [mul_comm, mul_assoc, mul_left_comm]
  have h_g3_fixed : v (scaled_cross_difference D δ c 3) ≤ v 2 * m * E * N ^ 2 := ordered_semiring_mul_left_cancel_le (pow_pos h_intro_14 7) h7
  refine ⟨hB1, by rw [ha, hb]; exact hab, ?_, ?_⟩
  · rw [extended_model, hN]; exact hconv _ iterated_tower_bounds_2
  · rw [extended_model, hN]; exact hconv _ h_g3_fixed

theorem valuation_conjunction_bound_case_alt (hR : uniform_shift_bound_section_bundle_quotient) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F) (h2 : v 2 < 1)
    (hap : approximation_sequence 2 v δ) (c : Fin 4 → F) (hc : sub_equiv_inductive D c) (hem : term_qmmesj v c < 1)
    (hpn : def_valuation_family_main_theorem_6 D v c < term_qmmesj v c * pair_sup D v c)
    (h_intro_hypothesis : def_valuation_family_main_theorem_10 D v δ c ≤ (v 2 * (term_qmmesj v c * pair_sup D v c) ^ 2) ^ 2)
    (h_det_norm_lower_bound : v 4 * (term_qmmesj v c * pair_sup D v c) ^ 2 < cross_pair_norm D v c * pair_sup D v c)
    (h13 : v (pairwise_wronskian D c 1 3) = pair_sup D v c * norm_sup v c ^ 2) :
    term_ajacic v c ≤ v 4 * term_qmmesj v c ^ 8 ∧ v (pairwise_wronskian D c 2 3) < v (pairwise_wronskian D c 0 1) ∧
      extended_model D v δ c 2 ≤ v 2 * (term_qmmesj v c * pair_sup D v c) ∧ extended_model D v δ c 3 ≤ v 2 * (term_qmmesj v c * pair_sup D v c) :=
  valuation_conjunction_bound_case hR K F D v δ h2 hap c hc hem hpn h_intro_hypothesis h_det_norm_lower_bound h13

theorem valuation_eq_from_linear_relation {F : Type} [Field F] (v : Valuation F Γ) {x y z A B C : F}
    (h : x * A = y * B + z * C) (hlt : v (z * C) < v (x * A)) (hxy : v x = v y) (hx : x ≠ 0) :
    v B = v A := by
  have e : v (y * B) = v (x * A) := by
    have e1 : y * B = x * A + -(z * C) := by linear_combination -h
    rw [e1, Valuation.map_add_eq_of_lt_left _ (by rwa [Valuation.map_neg])]
  rw [Valuation.map_mul, Valuation.map_mul, ← hxy] at e
  exact mul_left_cancel₀ ((Valuation.ne_zero_iff _).mpr hx) e

theorem valuation_A_leq_max_B_C {F : Type} [Field F] (v : Valuation F Γ) {x y z A B C : F} {n : Γ}
    (h : x * A = y * B + z * C) (hx : v x = n) (hy : v y = n) (hz : v z = n) (hn : 0 < n) :
    v A ≤ max (v B) (v C) := by
  have e := congrArg v h
  rw [Valuation.map_mul, hx] at e
  rw [← mul_le_mul_iff_right₀ hn, e, ← max_mul_mul_left]
  calc v (y * B + z * C) ≤ max (v (y * B)) (v (z * C)) := Valuation.map_add _ _ _
    _ = max (n * v B) (n * v C) := by rw [Valuation.map_mul, Valuation.map_mul, hy, hz]

theorem weight_of_sum_equals_weight_of_largest {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) {T M A B : F} (h : T = A + M + B) (hA : S.base_valuation A < S.base_valuation M)
    (hB : S.base_valuation B < S.base_valuation M) (d : S.Dir) : S.w d T = S.w d M := by
  apply Valuation.map_eq_of_sub_lt
  apply valuation_order_respects_height S _ d
  rw [show T - M = A + B by rw [h]; ring]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hA hB)

theorem transformed_sequence_shift {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) : scaled_cross_difference D δ (swap_last_two c) 2 = scaled_cross_difference D δ c 0 := by
  unfold scaled_cross_difference three_by_three_determinant_minor
  congr 1
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp [swap_last_two, Fin.succAbove, Fin.lt_def]
  ring

theorem uniform_valuation_bound_on_pairs {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (c : Fin 4 → F) (B : Γ) (height_zero_one_bound : v (pairwise_wronskian D c 0 1) ≤ B)
    (h_height_bound_7 : v (pairwise_wronskian D c 0 2) ≤ B) (sum_ne_zero : v (pairwise_wronskian D c 0 3) ≤ B) (h12 : v (pairwise_wronskian D c 1 2) ≤ B)
    (h13 : v (pairwise_wronskian D c 1 3) ≤ B) (h23 : v (pairwise_wronskian D c 2 3) ≤ B) (i j : Fin 4) :
    v (pairwise_wronskian D c i j) ≤ B := by
  have hsym : ∀ i j, v (pairwise_wronskian D c i j) ≤ B → v (pairwise_wronskian D c j i) ≤ B := fun i j h => by
    rw [show pairwise_wronskian D c j i = -pairwise_wronskian D c i j by simp only [pairwise_wronskian]; ring, Valuation.map_neg]; exact h
  have hdiag : ∀ i, v (pairwise_wronskian D c i i) ≤ B := fun i => by simp [pairwise_wronskian]
  fin_cases i <;> fin_cases j
  all_goals first
    | exact hdiag _
    | exact height_zero_one_bound | exact h_height_bound_7 | exact sum_ne_zero | exact h12 | exact h13 | exact h23
    | exact hsym _ _ height_zero_one_bound | exact hsym _ _ h_height_bound_7 | exact hsym _ _ sum_ne_zero
    | exact hsym _ _ h12 | exact hsym _ _ h13 | exact hsym _ _ h23

theorem valuation_ratio_bound_valuation_component_multiplicative_laws {F : Type} [Field F] (v : Valuation F Γ) {x y P Q : F} (hx : x ≠ 0)
    (hyx : v y ≤ v x) (h : v (y ^ 6 * Q) = v (x ^ 6 * P)) : v P ≤ v Q := by
  by_contra hlt
  rw [not_le] at hlt
  have hx0 : 0 < v x := (Valuation.pos_iff _).mpr hx
  rw [Valuation.map_mul, Valuation.map_mul, map_pow, map_pow] at h
  have : v y ^ 6 * v Q < v x ^ 6 * v P :=
    lt_of_le_of_lt (mul_le_mul_left (pow_le_pow_left₀ zero_le' hyx 6) _)
      (mul_lt_mul_of_pos_left hlt (pow_pos hx0 6))
  exact absurd h (ne_of_lt this)

theorem mu_squared_upper_bound {μ t E n N : Γ} (hμ : μ ≤ t * E * N ^ 3)
    (h_det_norm_lower_bound : t ^ 2 * E ^ 2 < n * E) (hN : 0 < N) :
    N ^ 7 * μ ^ 2 < E * N ^ 2 * (N ^ 8 * N * (n * N ^ 2)) := by
  calc N ^ 7 * μ ^ 2 ≤ N ^ 7 * (t * E * N ^ 3) ^ 2 :=
        mul_le_mul_right (pow_le_pow_left₀ zero_le' hμ 2) _
    _ = t ^ 2 * E ^ 2 * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    _ < n * E * N ^ 13 := mul_lt_mul_of_pos_right h_det_norm_lower_bound (pow_pos hN 13)
    _ = E * N ^ 2 * (N ^ 8 * N * (n * N ^ 2)) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem mu_squared_simplified_bound {μ t E n N : Γ} (hμ : μ ≤ t * E * N ^ 3)
    (h_det_norm_lower_bound : t ^ 2 * E ^ 2 < n * E) (hN : 0 < N) :
    μ ^ 2 < N * N * (E * N ^ 2) * (n * N ^ 2) := by
  calc μ ^ 2 ≤ (t * E * N ^ 3) ^ 2 := pow_le_pow_left₀ zero_le' hμ 2
    _ = t ^ 2 * E ^ 2 * N ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    _ < n * E * N ^ 6 := mul_lt_mul_of_pos_right h_det_norm_lower_bound (pow_pos hN 6)
    _ = N * N * (E * N ^ 2) * (n * N ^ 2) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem strict_inequality_via_bE_lt_n {b E n N : Γ} (hlt : b * E < n) (hE : 0 < E) (hN : 0 < N) :
    E * N ^ 2 * (b * N ^ 8 * N * (E * N ^ 2)) < E * N ^ 2 * (N ^ 8 * N * (n * N ^ 2)) := by
  calc E * N ^ 2 * (b * N ^ 8 * N * (E * N ^ 2)) = b * E * (E * N ^ 13) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    _ < n * (E * N ^ 13) := mul_lt_mul_of_pos_right hlt (mul_pos hE (pow_pos hN 13))
    _ = E * N ^ 2 * (N ^ 8 * N * (n * N ^ 2)) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem derivation_weight_product_bound {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (c : Fin 4 → F) (hc : sub_equiv_inductive D c)
    (hem : term_qmmesj S.base_valuation c = 1) (hr1_witness : term_qmmesj S.base_valuation (swap_last_two c) = 1) (hnb : term_ajacic S.base_valuation c < 1)
    (hnn : cross_pair_norm D S.base_valuation c < pair_sup D S.base_valuation c) (hlt : term_ajacic S.base_valuation c * pair_sup D S.base_valuation c < cross_pair_norm D S.base_valuation c)
    (hmi : extended_model D S.base_valuation S.δ0 c 0 ≤ S.base_valuation 2 * pair_sup D S.base_valuation c ∧ extended_model D S.base_valuation S.δ0 c 2 ≤ S.base_valuation 2 * pair_sup D S.base_valuation c)
    (h_det_norm_lower_bound : S.base_valuation 4 * pair_sup D S.base_valuation c ^ 2 < cross_pair_norm D S.base_valuation c * pair_sup D S.base_valuation c) (d : S.Dir) :
    cross_pair_norm D (S.w d) c * pair_sup D (S.w d) c ≤ sup_of_transformed_values D (S.w d) (S.δ d) c := by
  have hn : ∀ v : Valuation F Γ,
      norm_sup v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := fun v => fin_four_sup_equals_nested_max
  have hc0 : c 0 ≠ 0 := hc.ne 0
  have hc1 : c 1 ≠ 0 := hc.ne 1
  have norm_inv_two_complex_le_one : c 2 ≠ 0 := hc.ne 2
  have hc3 : c 3 ≠ 0 := hc.ne 3
  have hneg : ∀ (v : Valuation F Γ) (i j : Fin 4), v (pairwise_wronskian D c j i) = v (pairwise_wronskian D c i j) := by
    intro v i j
    rw [show pairwise_wronskian D c j i = -pairwise_wronskian D c i j by simp only [pairwise_wronskian]; ring, Valuation.map_neg]
  obtain ⟨N, hN⟩ : ∃ N, norm_sup S.base_valuation c = N := ⟨_, rfl⟩
  have valuation_bound_submodule_2 : N ≠ 0 := by
    rw [← hN, hn]
    exact ne_of_gt (lt_of_lt_of_le ((Valuation.pos_iff _).mpr hc1)
      (le_trans (le_max_right _ _) (le_max_left _ _)))
  have h_intro_14 : 0 < N := lt_of_le_of_ne zero_le' (Ne.symm valuation_bound_submodule_2)
  have h_max_eq_sup : max (S.base_valuation (c 0)) (S.base_valuation (c 1)) = N := by
    have h := hem
    rw [term_qmmesj, hN] at h
    exact (div_eq_one_iff_eq valuation_bound_submodule_2).mp h
  have h_pow_le_6 : max (S.base_valuation (c 2)) (S.base_valuation (c 3)) = N := by
    have h := hr1_witness
    rw [term_qmmesj, norm_invariant_under_valuation_order_invariance_and_selection_2, hN] at h
    exact (div_eq_one_iff_eq valuation_bound_submodule_2).mp h
  have hbe : S.base_valuation (diff_eighth_powers c) < N ^ 8 := by
    have h := hnb
    rw [term_ajacic, hN] at h
    exact (div_lt_one₀ (pow_pos h_intro_14 8)).mp h
  have h_b_e_scaling : c 2 ^ 8 - c 3 ^ 8 = diff_eighth_powers c := by
    simp only [diff_eighth_powers]; linear_combination (-1 : F) * hc.eq
  obtain ⟨h_radius_ineq, h_dist_bound_3, h_int_rat_pair⟩ := valuation_eighth_power_bound_valuation_order_invariance_and_selection S.base_valuation S.small (c 0) (c 1) N hc1 h_max_eq_sup hbe
  obtain ⟨h_divisibility_3, h_approx_const_eq, h_result⟩ :=
    valuation_eighth_power_bound_valuation_order_invariance_and_selection S.base_valuation S.small (c 2) (c 3) N hc3 h_pow_le_6 (by rw [h_b_e_scaling]; exact hbe)
  have perm_valuation_pair : 0 < S.base_valuation (pairwise_wronskian D c 0 1) := (Valuation.pos_iff _).mpr (hc.coprime_quadruple_derivative_nonzero 0 1 (by decide))
  obtain ⟨r, -, hr⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.base_valuation (pairwise_wronskian D c q.1 q.2))
  have hsup : ∀ i j, S.base_valuation (pairwise_wronskian D c i j) ≤ S.base_valuation (pairwise_wronskian D c r.1 r.2) := fun i j => by
    rw [← hr]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.base_valuation (pairwise_wronskian D c q.1 q.2))
      (Finset.mem_univ (i, j))
  obtain ⟨m, h_m_def⟩ : ∃ m, max (S.base_valuation (pairwise_wronskian D c 0 1)) (S.base_valuation (pairwise_wronskian D c 2 3)) = m := ⟨_, rfl⟩
  have h_kr_delta_bound : S.base_valuation (pairwise_wronskian D c 0 1) ≤ m := h_m_def ▸ le_max_left _ _
  have h_lc_index_le_m : S.base_valuation (pairwise_wronskian D c 2 3) ≤ m := h_m_def ▸ le_max_right _ _
  have hm : 0 < m := lt_of_lt_of_le perm_valuation_pair h_kr_delta_bound
  have v_le_bound_expr : S.base_valuation (diff_eighth_powers c) * S.base_valuation (pairwise_wronskian D c r.1 r.2) < m * N ^ 8 := by
    have h := hlt
    rw [term_ajacic, pair_sup, cross_pair_norm, hN, hr, h_m_def, div_mul_div_comm, div_lt_div_iff₀ (mul_pos (pow_pos h_intro_14 8)
      (pow_pos h_intro_14 2)) (pow_pos h_intro_14 2), ← mul_assoc] at h
    exact lt_of_mul_lt_mul_right h zero_le'
  have t1 : S.base_valuation (diff_eighth_powers c * pairwise_wronskian D c 1 3) < m * N ^ 8 := by
    rw [Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_mul_right (hsup 1 3) _) v_le_bound_expr
  have t2 := valuation_product_eighth_power_bound S.base_valuation (c 1) (c 3) (c 2) (pairwise_wronskian D c 2 3) N m h_dist_bound_3 h_approx_const_eq hc3 h_lc_index_le_m hm h_intro_14 h_result
  have bound_on_bind_one_pow_lie_lattice_entry_bounds := valuation_product_eighth_power_bound S.base_valuation (c 3) (c 1) (c 0) (pairwise_wronskian D c 0 1) N m h_approx_const_eq h_dist_bound_3 hc1 h_kr_delta_bound hm h_intro_14 h_int_rat_pair
  have fiber_product_construction : c 1 * c 3 * (c 3 ^ 6 * pairwise_wronskian D c 2 3 - c 1 ^ 6 * pairwise_wronskian D c 0 1) =
      diff_eighth_powers c * pairwise_wronskian D c 1 3 - c 1 * pairwise_wronskian D c 2 3 * (c 2 ^ 7 - c 3 ^ 7) +
        c 3 * pairwise_wronskian D c 0 1 * (c 0 ^ 7 - c 1 ^ 7) := by
    linear_combination algebraic_identity_eighth_powers_valuation_order_invariance_and_selection D c hc.eq
  have hdiff : S.base_valuation (c 3 ^ 6 * pairwise_wronskian D c 2 3 - c 1 ^ 6 * pairwise_wronskian D c 0 1) < m * N ^ 6 := by
    have h := Valuation.map_add_lt S.base_valuation (Valuation.map_sub_lt S.base_valuation t1 t2) bound_on_bind_one_pow_lie_lattice_entry_bounds
    rw [← fiber_product_construction, Valuation.map_mul, Valuation.map_mul, h_dist_bound_3, h_approx_const_eq] at h
    have e : m * N ^ 8 = m * N ^ 6 * (N * N) := by rw [mul_assoc, ← pow_two, ← pow_add]
    rw [e, mul_comm (N * N)] at h
    exact lt_of_mul_lt_mul_right h zero_le'
  have boolean_component_weight : S.base_valuation (pairwise_wronskian D c 0 1) = m ∧ S.base_valuation (pairwise_wronskian D c 2 3) = m := by
    rcases lt_trichotomy (S.base_valuation (pairwise_wronskian D c 0 1)) (S.base_valuation (pairwise_wronskian D c 2 3)) with h | h | h
    · exfalso
      have kronecker_delta_eq_m : S.base_valuation (pairwise_wronskian D c 2 3) = m := by rw [← h_m_def, max_eq_right h.le]
      have h_max_lt : S.base_valuation (c 1 ^ 6 * pairwise_wronskian D c 0 1) < S.base_valuation (c 3 ^ 6 * pairwise_wronskian D c 2 3) := by
        rw [Valuation.map_mul, Valuation.map_mul, map_pow, map_pow, h_dist_bound_3, h_approx_const_eq]
        exact mul_lt_mul_of_pos_left h (pow_pos h_intro_14 6)
      rw [Valuation.map_sub_eq_of_lt_left _ h_max_lt, Valuation.map_mul, map_pow, h_approx_const_eq, kronecker_delta_eq_m,
        mul_comm] at hdiff
      exact lt_irrefl _ hdiff
    · have h_deriv_on_ratfunc : max (S.base_valuation (pairwise_wronskian D c 0 1)) (S.base_valuation (pairwise_wronskian D c 2 3)) = S.base_valuation (pairwise_wronskian D c 0 1) := by
        rw [h, max_self]
      exact ⟨by rw [← h_m_def, h_deriv_on_ratfunc], by rw [← h, ← h_m_def, h_deriv_on_ratfunc]⟩
    · exfalso
      have kronecker_delta_eq_m_2 : S.base_valuation (pairwise_wronskian D c 0 1) = m := by rw [← h_m_def, max_eq_left h.le]
      have h_max_lt : S.base_valuation (c 3 ^ 6 * pairwise_wronskian D c 2 3) < S.base_valuation (c 1 ^ 6 * pairwise_wronskian D c 0 1) := by
        rw [Valuation.map_mul, Valuation.map_mul, map_pow, map_pow, h_dist_bound_3, h_approx_const_eq]
        exact mul_lt_mul_of_pos_left h (pow_pos h_intro_14 6)
      rw [Valuation.map_sub_eq_of_lt_right _ h_max_lt, Valuation.map_mul, map_pow, h_dist_bound_3, kronecker_delta_eq_m_2,
        mul_comm] at hdiff
      exact lt_irrefl _ hdiff
  have hep : S.base_valuation (pairwise_wronskian D c r.1 r.2) = pair_sup D S.base_valuation c * N ^ 2 := by
    rw [pair_sup, hN, hr, div_mul_cancel₀ _ (pow_ne_zero 2 valuation_bound_submodule_2)]
  have h_m_eq : m = cross_pair_norm D S.base_valuation c * N ^ 2 := by
    rw [cross_pair_norm, hN, h_m_def, div_mul_cancel₀ _ (pow_ne_zero 2 valuation_bound_submodule_2)]
  have h_kronecker_count : S.base_valuation (diff_eighth_powers c) = term_ajacic S.base_valuation c * N ^ 8 := by
    rw [term_ajacic, hN, div_mul_cancel₀ _ (pow_ne_zero 8 valuation_bound_submodule_2)]
  have mul_le_mul_right_4 : m < S.base_valuation (pairwise_wronskian D c r.1 r.2) := by
    rw [h_m_eq, hep]; exact mul_lt_mul_of_pos_right hnn (pow_pos h_intro_14 2)
  have h_e_eq_zero : 0 < pair_sup D S.base_valuation c := lt_of_le_of_lt zero_le' hnn
  have local_term_lattice_bound : c 1 * pairwise_wronskian D c 0 3 = c 0 * pairwise_wronskian D c 1 3 + c 3 * pairwise_wronskian D c 0 1 := by simp only [pairwise_wronskian]; ring
  have galois_root_adjoin : c 3 * pairwise_wronskian D c 1 2 = c 2 * pairwise_wronskian D c 1 3 + c 1 * pairwise_wronskian D c 3 2 := by simp only [pairwise_wronskian]; ring
  have integral_element_valuation_characterization : c 1 * pairwise_wronskian D c 0 2 = c 0 * pairwise_wronskian D c 1 2 + c 2 * pairwise_wronskian D c 0 1 := by simp only [pairwise_wronskian]; ring
  have valuation_of_invariant_element : c 0 * pairwise_wronskian D c 1 3 = c 1 * pairwise_wronskian D c 0 3 + c 3 * pairwise_wronskian D c 1 0 := by simp only [pairwise_wronskian]; ring
  have germ_alg_closed_prop : c 2 * pairwise_wronskian D c 1 3 = c 3 * pairwise_wronskian D c 1 2 + c 1 * pairwise_wronskian D c 2 3 := by simp only [pairwise_wronskian]; ring
  have zero_sets_countable : c 0 * pairwise_wronskian D c 1 2 = c 1 * pairwise_wronskian D c 0 2 + c 2 * pairwise_wronskian D c 1 0 := by simp only [pairwise_wronskian]; ring
  have h_val_bound_22 : S.base_valuation (pairwise_wronskian D c 0 3) ≤ max (S.base_valuation (pairwise_wronskian D c 1 3)) m := by
    refine le_trans (valuation_A_leq_max_B_C S.base_valuation local_term_lattice_bound h_dist_bound_3 h_radius_ineq h_approx_const_eq h_intro_14) ?_
    exact max_le_max le_rfl h_kr_delta_bound
  have ad_grade_one_times_grade_two_is_zero : S.base_valuation (pairwise_wronskian D c 1 2) ≤ max (S.base_valuation (pairwise_wronskian D c 1 3)) m := by
    refine le_trans (valuation_A_leq_max_B_C S.base_valuation galois_root_adjoin h_approx_const_eq h_divisibility_3 h_dist_bound_3 h_intro_14) ?_
    rw [hneg S.base_valuation 2 3]
    exact max_le_max le_rfl h_lc_index_le_m
  have h_linear_comb_bound_3 : S.base_valuation (pairwise_wronskian D c 0 2) ≤ max (S.base_valuation (pairwise_wronskian D c 1 3)) m := by
    refine le_trans (valuation_A_leq_max_B_C S.base_valuation integral_element_valuation_characterization h_dist_bound_3 h_radius_ineq h_divisibility_3 h_intro_14) ?_
    exact max_le ad_grade_one_times_grade_two_is_zero (le_trans h_kr_delta_bound (le_max_right _ _))
  have cubic_diophantine_bound_for_helper_fn := uniform_valuation_bound_on_pairs D S.base_valuation c (max (S.base_valuation (pairwise_wronskian D c 1 3)) m)
    (le_trans h_kr_delta_bound (le_max_right _ _)) h_linear_comb_bound_3 h_val_bound_22 ad_grade_one_times_grade_two_is_zero (le_max_left _ _)
    (le_trans h_lc_index_le_m (le_max_right _ _))
  have h_kronecker_eq_3 : S.base_valuation (pairwise_wronskian D c 1 3) = pair_sup D S.base_valuation c * N ^ 2 := by
    rw [← hep]
    refine le_antisymm (hsup 1 3) ?_
    rcases le_max_iff.mp (cubic_diophantine_bound_for_helper_fn r.1 r.2) with h | h
    · exact h
    · exact absurd (lt_of_le_of_lt h mul_le_mul_right_4) (lt_irrefl _)
  rw [hep] at mul_le_mul_right_4
  have h_max_lt : S.base_valuation (c 1 * pairwise_wronskian D c 2 3) < S.base_valuation (c 2 * pairwise_wronskian D c 1 3) := by
    rw [Valuation.map_mul, Valuation.map_mul, h_dist_bound_3, h_divisibility_3, boolean_component_weight.2, h_kronecker_eq_3]
    exact mul_lt_mul_of_pos_left mul_le_mul_right_4 h_intro_14
  have h_pow_bound_6 : S.base_valuation (pairwise_wronskian D c 1 2) = pair_sup D S.base_valuation c * N ^ 2 :=
    (valuation_eq_from_linear_relation S.base_valuation germ_alg_closed_prop h_max_lt (h_divisibility_3.trans h_approx_const_eq.symm) norm_inv_two_complex_le_one).trans h_kronecker_eq_3
  have pair_neq_f1 : S.w d (c 0) = S.w d (c 1) :=
    Valuation.map_eq_of_sub_lt _ (valuation_order_respects_height S (valuation_x_minus_y_bound S.base_valuation _ _ hc1 h_int_rat_pair) d)
  have divisibility_claim : S.w d (c 2) = S.w d (c 3) :=
    Valuation.map_eq_of_sub_lt _ (valuation_order_respects_height S (valuation_x_minus_y_bound S.base_valuation _ _ hc3 h_result) d)
  have h_valuation_bound_10 : S.base_valuation (c 3 * pairwise_wronskian D c 1 0) < S.base_valuation (c 0 * pairwise_wronskian D c 1 3) := by
    rw [Valuation.map_mul, Valuation.map_mul, h_approx_const_eq, h_radius_ineq, hneg S.base_valuation 0 1, boolean_component_weight.1, h_kronecker_eq_3]
    exact mul_lt_mul_of_pos_left mul_le_mul_right_4 h_intro_14
  have h_exceeds_bound : S.base_valuation (c 2 * pairwise_wronskian D c 1 0) < S.base_valuation (c 0 * pairwise_wronskian D c 1 2) := by
    rw [Valuation.map_mul, Valuation.map_mul, h_divisibility_3, h_radius_ineq, hneg S.base_valuation 0 1, boolean_component_weight.1, h_pow_bound_6]
    exact mul_lt_mul_of_pos_left mul_le_mul_right_4 h_intro_14
  have h_weight_eq_6 : S.w d (pairwise_wronskian D c 0 3) = S.w d (pairwise_wronskian D c 1 3) :=
    valuation_eq_from_linear_relation (S.w d) valuation_of_invariant_element (valuation_order_respects_height S h_valuation_bound_10 d) pair_neq_f1 hc0
  have h_f1_ne_f2 : S.w d (pairwise_wronskian D c 1 2) = S.w d (pairwise_wronskian D c 1 3) :=
    valuation_eq_from_linear_relation (S.w d) germ_alg_closed_prop (valuation_order_respects_height S h_max_lt d) divisibility_claim norm_inv_two_complex_le_one
  have h_neq_f2 : S.w d (pairwise_wronskian D c 0 2) = S.w d (pairwise_wronskian D c 1 2) :=
    valuation_eq_from_linear_relation (S.w d) zero_sets_countable (valuation_order_respects_height S h_exceeds_bound d) pair_neq_f1 hc0
  have h_weight_lt : S.w d (pairwise_wronskian D c 0 1) < S.w d (pairwise_wronskian D c 1 3) :=
    valuation_order_respects_height S (by rw [boolean_component_weight.1, h_kronecker_eq_3]; exact mul_le_mul_right_4) d
  have weight_strict_lt : S.w d (pairwise_wronskian D c 2 3) < S.w d (pairwise_wronskian D c 1 3) :=
    valuation_order_respects_height S (by rw [boolean_component_weight.2, h_kronecker_eq_3]; exact mul_le_mul_right_4) d
  have h_sup_linear_comb : (Finset.univ.sup fun q : Fin 4 × Fin 4 => S.w d (pairwise_wronskian D c q.1 q.2)) =
      S.w d (pairwise_wronskian D c 1 3) := by
    refine le_antisymm (Finset.sup_le fun q _ => ?_)
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (pairwise_wronskian D c q.1 q.2))
        (Finset.mem_univ (1, 3)))
    exact uniform_valuation_bound_on_pairs D (S.w d) c _ h_weight_lt.le (h_neq_f2.trans h_f1_ne_f2).le h_weight_eq_6.le h_f1_ne_f2.le le_rfl
      weight_strict_lt.le q.1 q.2
  have h_prod_ne_zero : 0 < norm_sup (S.w d) c := by
    rw [hn]
    exact lt_of_lt_of_le ((Valuation.pos_iff _).mpr hc1)
      (le_trans (le_max_right _ _) (le_max_left _ _))
  have h_poly_range_eq_6 : pair_sup D (S.w d) c * norm_sup (S.w d) c ^ 2 = S.w d (pairwise_wronskian D c 1 3) := by
    rw [pair_sup, h_sup_linear_comb, div_mul_cancel₀ _ (pow_ne_zero 2 h_prod_ne_zero.ne')]
  have admissible_norm_eq : cross_pair_norm D (S.w d) c * norm_sup (S.w d) c ^ 2 =
      max (S.w d (pairwise_wronskian D c 0 1)) (S.w d (pairwise_wronskian D c 2 3)) := by
    rw [cross_pair_norm, div_mul_cancel₀ _ (pow_ne_zero 2 h_prod_ne_zero.ne')]
  have disc_formula : S.w d (c 3 ^ 6 * pairwise_wronskian D c 2 3) = S.w d (c 1 ^ 6 * pairwise_wronskian D c 0 1) :=
    Valuation.map_eq_of_sub_lt _ (valuation_order_respects_height S (by
      rw [Valuation.map_mul, map_pow, h_dist_bound_3, boolean_component_weight.1, mul_comm (N ^ 6) m]; exact hdiff) d)
  obtain ⟨φ, hφ⟩ := S.compat d
  have h_kronecker_le_one : S.base_valuation 4 ≤ 1 := by simpa using valuation_nat_le_one_valuation_order_invariance_and_selection S.base_valuation 4
  have z_sub_x_ne_zero : S.base_valuation 8 ≤ S.base_valuation 2 := by
    rw [show (8 : F) = 2 * 4 by norm_num, Valuation.map_mul]
    calc S.base_valuation 2 * S.base_valuation 4 ≤ S.base_valuation 2 * 1 := mul_le_mul_right h_kronecker_le_one _
      _ = S.base_valuation 2 := mul_one _
  have h_mu_bound_2 : ∀ k, extended_model D S.base_valuation S.δ0 c k ≤ S.base_valuation 2 * pair_sup D S.base_valuation c →
      S.base_valuation (scaled_cross_difference D (S.δ d) c k) ≤ S.base_valuation 2 * pair_sup D S.base_valuation c * N ^ 3 := by
    intro k hk
    rw [extended_model, hN, div_le_iff₀ (pow_pos h_intro_14 3)] at hk
    have hB := valuation_difference_bound_valuation_order_invariance_and_selection D S.base_valuation S.δ0 (S.δ d) φ c (fun i => hφ (c i)) k
    rw [hN] at hB
    have e : scaled_cross_difference D (S.δ d) c k = scaled_cross_difference D S.δ0 c k + (scaled_cross_difference D (S.δ d) c k - scaled_cross_difference D S.δ0 c k) := by ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le hk ?_)
    calc _ ≤ S.base_valuation 8 * (pair_sup D S.base_valuation c * N ^ 3) := hB
      _ ≤ S.base_valuation 2 * (pair_sup D S.base_valuation c * N ^ 3) := mul_le_mul_left z_sub_x_ne_zero _
      _ = S.base_valuation 2 * pair_sup D S.base_valuation c * N ^ 3 := (mul_assoc _ _ _).symm
  have h_v_mu_nonneg := h_mu_bound_2 0 hmi.1
  have h_intro_var_22 := h_mu_bound_2 2 hmi.2
  have h4 : S.base_valuation 4 = S.base_valuation 2 ^ 2 := by rw [← map_pow]; norm_num
  have h_cell_property : S.base_valuation 2 ^ 2 * pair_sup D S.base_valuation c ^ 2 < cross_pair_norm D S.base_valuation c * pair_sup D S.base_valuation c := by
    rw [← h4]; exact h_det_norm_lower_bound
  have hlast : S.base_valuation (pairwise_wronskian D c 1 3) * (S.base_valuation (diff_eighth_powers c) * N * S.base_valuation (pairwise_wronskian D c 1 3)) <
      S.base_valuation (pairwise_wronskian D c 1 3) * (N ^ 8 * N * m) := by
    rw [h_kronecker_eq_3, h_kronecker_count, h_m_eq]
    exact strict_inequality_via_bE_lt_n hlt h_e_eq_zero h_intro_14
  obtain ⟨state_type_bounded_approximation_arrays, h_det_nonzero⟩ : ∃ state_type_bounded_approximation_arrays, norm_sup (S.w d) c = state_type_bounded_approximation_arrays := ⟨_, rfl⟩
  rw [h_det_nonzero] at h_prod_ne_zero h_poly_range_eq_6 admissible_norm_eq
  have a_sup_morphism_eq_top : ∀ k, Le_one_valuation_le_one D (S.w d) (S.δ d) (four_permutations k c) ≤ sup_of_transformed_values D (S.w d) (S.δ d) c := fun k =>
    Finset.le_sup (f := fun k => Le_one_valuation_le_one D (S.w d) (S.δ d) (four_permutations k c)) (Finset.mem_univ k)
  rcases lt_trichotomy (S.w d (c 1)) (S.w d (c 3)) with h | h | h
  ·
    have h_scaled_bound_5 : S.w d (c 3) = state_type_bounded_approximation_arrays := by
      rw [← h_det_nonzero, hn, pair_neq_f1, divisibility_claim, max_self, max_self, max_eq_right h.le]
    have fiber_product_construction : def_valuation_family_main_theorem_5 D (S.δ d) c * c 2 ^ 14 = c 0 ^ 7 * scaled_cross_difference D (S.δ d) c 2 ^ 2 +
        pairwise_wronskian D c 1 3 * (c 2 ^ 8 * c 3 * pairwise_wronskian D c 0 1) + pairwise_wronskian D c 1 3 * (diff_eighth_powers c * c 0 * pairwise_wronskian D c 1 3) := by
      rw [def_valuation_family_main_theorem_5, div_mul_cancel₀ _ (pow_ne_zero 14 norm_inv_two_complex_le_one)]; ring
    have hA : S.base_valuation (c 0 ^ 7 * scaled_cross_difference D (S.δ d) c 2 ^ 2) <
        S.base_valuation (pairwise_wronskian D c 1 3 * (c 2 ^ 8 * c 3 * pairwise_wronskian D c 0 1)) := by
      simp only [Valuation.map_mul, map_pow]
      rw [h_radius_ineq, h_divisibility_3, h_approx_const_eq, h_kronecker_eq_3, boolean_component_weight.1, h_m_eq]
      exact mu_squared_upper_bound h_intro_var_22 h_cell_property h_intro_14
    have hB : S.base_valuation (pairwise_wronskian D c 1 3 * (diff_eighth_powers c * c 0 * pairwise_wronskian D c 1 3)) <
        S.base_valuation (pairwise_wronskian D c 1 3 * (c 2 ^ 8 * c 3 * pairwise_wronskian D c 0 1)) := by
      simp only [Valuation.map_mul, map_pow]
      rw [h_radius_ineq, h_divisibility_3, h_approx_const_eq, boolean_component_weight.1]
      exact hlast
    have hT := weight_of_sum_equals_weight_of_largest S fiber_product_construction hA hB d
    have h_lift_preserves_pair : S.w d (pairwise_wronskian D c 2 3) ≤ S.w d (pairwise_wronskian D c 0 1) :=
      valuation_ratio_bound_valuation_component_multiplicative_laws (S.w d) hc3 h.le disc_formula.symm
    have norm_sq_eq_x : Le_one_valuation_le_one D (S.w d) (S.δ d) (four_permutations 0 c) = state_type_bounded_approximation_arrays * S.w d (def_valuation_family_main_theorem_5 D (S.δ d) c) := by
      have hk : four_permutations 0 c = c := rfl
      have k_nonneg : ¬ S.w d (c 0) = norm_sup (S.w d) c := by
        rw [h_det_nonzero, ← h_scaled_bound_5, pair_neq_f1]; exact ne_of_lt h
      have h2' : S.w d (c 2) = norm_sup (S.w d) c := by rw [h_det_nonzero, ← h_scaled_bound_5, divisibility_claim]
      rw [hk, Le_one_valuation_le_one, if_neg k_nonneg, if_pos h2', h_det_nonzero]
    refine le_trans ?_ (a_sup_morphism_eq_top 0)
    rw [norm_sq_eq_x, ← mul_le_mul_iff_left₀ (pow_pos h_prod_ne_zero 13)]
    calc cross_pair_norm D (S.w d) c * pair_sup D (S.w d) c * state_type_bounded_approximation_arrays ^ 13
        = (cross_pair_norm D (S.w d) c * state_type_bounded_approximation_arrays ^ 2) * (pair_sup D (S.w d) c * state_type_bounded_approximation_arrays ^ 2) * state_type_bounded_approximation_arrays ^ 9 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ = max (S.w d (pairwise_wronskian D c 0 1)) (S.w d (pairwise_wronskian D c 2 3)) * S.w d (pairwise_wronskian D c 1 3) * state_type_bounded_approximation_arrays ^ 9 := by
          rw [admissible_norm_eq, h_poly_range_eq_6]
      _ ≤ S.w d (pairwise_wronskian D c 0 1) * S.w d (pairwise_wronskian D c 1 3) * state_type_bounded_approximation_arrays ^ 9 :=
          mul_le_mul_left (mul_le_mul_left (max_le le_rfl h_lift_preserves_pair) _) _
      _ = S.w d (pairwise_wronskian D c 1 3 * (c 2 ^ 8 * c 3 * pairwise_wronskian D c 0 1)) := by
          simp only [Valuation.map_mul, map_pow]
          rw [divisibility_claim, h_scaled_bound_5]
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ = S.w d (def_valuation_family_main_theorem_5 D (S.δ d) c * c 2 ^ 14) := hT.symm
      _ = state_type_bounded_approximation_arrays * S.w d (def_valuation_family_main_theorem_5 D (S.δ d) c) * state_type_bounded_approximation_arrays ^ 13 := by
          simp only [Valuation.map_mul, map_pow]
          rw [divisibility_claim, h_scaled_bound_5]
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  ·
    have hN1 : S.w d (c 1) = state_type_bounded_approximation_arrays := by
      rw [← h_det_nonzero, hn, pair_neq_f1, divisibility_claim, max_self, max_self, h, max_self]
    have fiber_product_construction : def_valuation_family_main_theorem_4 D (S.δ d) c * c 0 ^ 7 = scaled_cross_difference D (S.δ d) c 0 ^ 2 +
        c 1 * c 2 * pairwise_wronskian D c 1 3 * pairwise_wronskian D c 2 3 + 0 := by
      rw [def_valuation_family_main_theorem_4, div_mul_cancel₀ _ (pow_ne_zero 7 hc0)]; ring
    have hA : S.base_valuation (scaled_cross_difference D (S.δ d) c 0 ^ 2) < S.base_valuation (c 1 * c 2 * pairwise_wronskian D c 1 3 * pairwise_wronskian D c 2 3) := by
      simp only [Valuation.map_mul, map_pow]
      rw [h_dist_bound_3, h_divisibility_3, h_kronecker_eq_3, boolean_component_weight.2, h_m_eq]
      exact mu_squared_simplified_bound h_v_mu_nonneg h_cell_property h_intro_14
    have hB : S.base_valuation (0 : F) < S.base_valuation (c 1 * c 2 * pairwise_wronskian D c 1 3 * pairwise_wronskian D c 2 3) := by
      rw [Valuation.map_zero]; exact lt_of_le_of_lt zero_le' hA
    have hT := weight_of_sum_equals_weight_of_largest S fiber_product_construction hA hB d
    have h_lift_preserves_pair : S.w d (pairwise_wronskian D c 0 1) ≤ S.w d (pairwise_wronskian D c 2 3) :=
      valuation_ratio_bound_valuation_component_multiplicative_laws (S.w d) hc1 h.ge disc_formula
    have norm_sq_eq_x : Le_one_valuation_le_one D (S.w d) (S.δ d) (four_permutations 0 c) = state_type_bounded_approximation_arrays * S.w d (def_valuation_family_main_theorem_4 D (S.δ d) c) := by
      have hk : four_permutations 0 c = c := rfl
      have k_nonneg : S.w d (c 0) = norm_sup (S.w d) c := by rw [h_det_nonzero, ← hN1, pair_neq_f1]
      rw [hk, Le_one_valuation_le_one, if_pos k_nonneg, h_det_nonzero]
    refine le_trans ?_ (a_sup_morphism_eq_top 0)
    rw [norm_sq_eq_x, ← mul_le_mul_iff_left₀ (pow_pos h_prod_ne_zero 6)]
    calc cross_pair_norm D (S.w d) c * pair_sup D (S.w d) c * state_type_bounded_approximation_arrays ^ 6
        = (cross_pair_norm D (S.w d) c * state_type_bounded_approximation_arrays ^ 2) * (pair_sup D (S.w d) c * state_type_bounded_approximation_arrays ^ 2) * state_type_bounded_approximation_arrays ^ 2 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ = max (S.w d (pairwise_wronskian D c 0 1)) (S.w d (pairwise_wronskian D c 2 3)) * S.w d (pairwise_wronskian D c 1 3) * state_type_bounded_approximation_arrays ^ 2 := by
          rw [admissible_norm_eq, h_poly_range_eq_6]
      _ ≤ S.w d (pairwise_wronskian D c 2 3) * S.w d (pairwise_wronskian D c 1 3) * state_type_bounded_approximation_arrays ^ 2 :=
          mul_le_mul_left (mul_le_mul_left (max_le h_lift_preserves_pair le_rfl) _) _
      _ = S.w d (c 1 * c 2 * pairwise_wronskian D c 1 3 * pairwise_wronskian D c 2 3) := by
          simp only [Valuation.map_mul]
          rw [divisibility_claim, ← h, hN1]
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ = S.w d (def_valuation_family_main_theorem_4 D (S.δ d) c * c 0 ^ 7) := hT.symm
      _ = state_type_bounded_approximation_arrays * S.w d (def_valuation_family_main_theorem_4 D (S.δ d) c) * state_type_bounded_approximation_arrays ^ 6 := by
          simp only [Valuation.map_mul, map_pow]
          rw [pair_neq_f1, hN1]
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  ·
    have hN1 : S.w d (c 1) = state_type_bounded_approximation_arrays := by
      rw [← h_det_nonzero, hn, pair_neq_f1, divisibility_claim, max_self, max_self, max_eq_left h.le]
    have fiber_product_construction : def_valuation_family_main_theorem_5 D (S.δ d) (swap_last_two c) * c 0 ^ 14 = c 2 ^ 7 * scaled_cross_difference D (S.δ d) c 0 ^ 2 +
        pairwise_wronskian D c 3 1 * (c 0 ^ 8 * c 1 * pairwise_wronskian D c 2 3) + pairwise_wronskian D c 3 1 * (diff_eighth_powers c * c 2 * pairwise_wronskian D c 3 1) := by
      have e : def_valuation_family_main_theorem_5 D (S.δ d) (swap_last_two c) = (c 2 ^ 7 * scaled_cross_difference D (S.δ d) c 0 ^ 2 + pairwise_wronskian D c 3 1 *
          (c 0 ^ 8 * c 1 * pairwise_wronskian D c 2 3 + diff_eighth_powers c * c 2 * pairwise_wronskian D c 3 1)) / c 0 ^ 14 := by
        rw [def_valuation_family_main_theorem_5, transformed_sequence_shift, ← h_b_e_scaling]; rfl
      rw [e, div_mul_cancel₀ _ (pow_ne_zero 14 hc0)]; ring
    have hA : S.base_valuation (c 2 ^ 7 * scaled_cross_difference D (S.δ d) c 0 ^ 2) <
        S.base_valuation (pairwise_wronskian D c 3 1 * (c 0 ^ 8 * c 1 * pairwise_wronskian D c 2 3)) := by
      simp only [Valuation.map_mul, map_pow]
      rw [hneg S.base_valuation 1 3, h_radius_ineq, h_dist_bound_3, h_divisibility_3, h_kronecker_eq_3, boolean_component_weight.2, h_m_eq]
      exact mu_squared_upper_bound h_v_mu_nonneg h_cell_property h_intro_14
    have hB : S.base_valuation (pairwise_wronskian D c 3 1 * (diff_eighth_powers c * c 2 * pairwise_wronskian D c 3 1)) <
        S.base_valuation (pairwise_wronskian D c 3 1 * (c 0 ^ 8 * c 1 * pairwise_wronskian D c 2 3)) := by
      simp only [Valuation.map_mul, map_pow]
      rw [hneg S.base_valuation 1 3, h_radius_ineq, h_dist_bound_3, h_divisibility_3, boolean_component_weight.2]
      exact hlast
    have hT := weight_of_sum_equals_weight_of_largest S fiber_product_construction hA hB d
    have h_lift_preserves_pair : S.w d (pairwise_wronskian D c 0 1) ≤ S.w d (pairwise_wronskian D c 2 3) :=
      valuation_ratio_bound_valuation_component_multiplicative_laws (S.w d) hc1 h.le disc_formula
    have norm_sq_eq_x : Le_one_valuation_le_one D (S.w d) (S.δ d) (four_permutations 2 c) = state_type_bounded_approximation_arrays * S.w d (def_valuation_family_main_theorem_5 D (S.δ d) (swap_last_two c)) := by
      have hk : four_permutations 2 c = swap_last_two c := rfl
      have k_nonneg : ¬ S.w d (swap_last_two c 0) = norm_sup (S.w d) (swap_last_two c) := by
        rw [norm_invariant_under_valuation_order_invariance_and_selection_2, h_det_nonzero, ← hN1]
        show ¬ S.w d (c 2) = S.w d (c 1)
        rw [divisibility_claim]; exact ne_of_lt h
      have h2' : S.w d (swap_last_two c 2) = norm_sup (S.w d) (swap_last_two c) := by
        rw [norm_invariant_under_valuation_order_invariance_and_selection_2, h_det_nonzero, ← hN1]
        exact pair_neq_f1
      rw [hk, Le_one_valuation_le_one, if_neg k_nonneg, if_pos h2', norm_invariant_under_valuation_order_invariance_and_selection_2, h_det_nonzero]
    refine le_trans ?_ (a_sup_morphism_eq_top 2)
    rw [norm_sq_eq_x, ← mul_le_mul_iff_left₀ (pow_pos h_prod_ne_zero 13)]
    calc cross_pair_norm D (S.w d) c * pair_sup D (S.w d) c * state_type_bounded_approximation_arrays ^ 13
        = (cross_pair_norm D (S.w d) c * state_type_bounded_approximation_arrays ^ 2) * (pair_sup D (S.w d) c * state_type_bounded_approximation_arrays ^ 2) * state_type_bounded_approximation_arrays ^ 9 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ = max (S.w d (pairwise_wronskian D c 0 1)) (S.w d (pairwise_wronskian D c 2 3)) * S.w d (pairwise_wronskian D c 1 3) * state_type_bounded_approximation_arrays ^ 9 := by
          rw [admissible_norm_eq, h_poly_range_eq_6]
      _ ≤ S.w d (pairwise_wronskian D c 2 3) * S.w d (pairwise_wronskian D c 1 3) * state_type_bounded_approximation_arrays ^ 9 :=
          mul_le_mul_left (mul_le_mul_left (max_le h_lift_preserves_pair le_rfl) _) _
      _ = S.w d (pairwise_wronskian D c 3 1 * (c 0 ^ 8 * c 1 * pairwise_wronskian D c 2 3)) := by
          simp only [Valuation.map_mul, map_pow]
          rw [hneg (S.w d) 1 3, pair_neq_f1, hN1]
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ = S.w d (def_valuation_family_main_theorem_5 D (S.δ d) (swap_last_two c) * c 0 ^ 14) := hT.symm
      _ = state_type_bounded_approximation_arrays * S.w d (def_valuation_family_main_theorem_5 D (S.δ d) (swap_last_two c)) * state_type_bounded_approximation_arrays ^ 13 := by
          simp only [Valuation.map_mul, map_pow]
          rw [pair_neq_f1, hN1]
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem algebraic_identities {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (c : Fin 4 → F) :
    c 3 * (pairwise_wronskian D c 0 3 - pairwise_wronskian D c 0 2) = c 0 * pairwise_wronskian D c 2 3 - (c 2 - c 3) * pairwise_wronskian D c 0 3 ∧
      c 3 * (pairwise_wronskian D c 1 2 - pairwise_wronskian D c 1 3) = (c 2 - c 3) * pairwise_wronskian D c 1 3 - c 1 * pairwise_wronskian D c 2 3 := by
  constructor <;> simp only [pairwise_wronskian] <;> ring

theorem product_strict_inequality {x y N M : Γ} (hx : x < N) (hy : y ≤ M) (hM : 0 < M) :
    x * y < N * M :=
  lt_of_le_of_lt (mul_le_mul' le_rfl hy) (mul_lt_mul_of_pos_right hx hM)

theorem max_valuation_pair_dichotomy {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (c : Fin 4 → F) (N M : Γ) (h3 : v (c 3) = N) (h0 : v (c 0) < N)
    (h1 : v (c 1) < N) (h23 : v (c 2 - c 3) < N) (hM : ∀ i j, v (pairwise_wronskian D c i j) ≤ M)
    (height_zero_one_bound : v (pairwise_wronskian D c 0 1) < M) (h_prime_cases : v (pairwise_wronskian D c 2 3) < M) (i j : Fin 4)
    (hij : v (pairwise_wronskian D c i j) = M) : v (pairwise_wronskian D c 0 2) = M ∨ v (pairwise_wronskian D c 1 3) = M := by
  have hMp : 0 < M := lt_of_le_of_lt zero_le' height_zero_one_bound
  have hsym : ∀ i j, v (pairwise_wronskian D c j i) = v (pairwise_wronskian D c i j) := fun i j => by
    rw [show pairwise_wronskian D c j i = -pairwise_wronskian D c i j by simp only [pairwise_wronskian]; ring, Valuation.map_neg]
  have hdiag : ∀ i, pairwise_wronskian D c i i = 0 := fun i => by simp only [pairwise_wronskian]; ring
  obtain ⟨r1, r2⟩ := algebraic_identities D c
  have hlt : ∀ x y : F, v (c 3 * (x - y)) < N * M → v (x - y) < M := fun x y h => by
    rw [Valuation.map_mul, h3] at h; exact lt_of_mul_lt_mul_left h zero_le'
  have h_linear_rel : v (pairwise_wronskian D c 0 3 - pairwise_wronskian D c 0 2) < M := hlt _ _ (by
    rw [r1]
    exact Valuation.map_sub_lt _
      (by rw [Valuation.map_mul]; exact product_strict_inequality h0 h_prime_cases.le hMp)
      (by rw [Valuation.map_mul]; exact product_strict_inequality h23 (hM 0 3) hMp))
  have h_off_diag_zero : v (pairwise_wronskian D c 1 2 - pairwise_wronskian D c 1 3) < M := hlt _ _ (by
    rw [r2]
    exact Valuation.map_sub_lt _
      (by rw [Valuation.map_mul]; exact product_strict_inequality h23 (hM 1 3) hMp)
      (by rw [Valuation.map_mul]; exact product_strict_inequality h1 h_prime_cases.le hMp))
  have h_product_set_component : v (pairwise_wronskian D c 0 3) = M → v (pairwise_wronskian D c 0 2) = M := fun h => by
    rw [← h]; exact Valuation.map_eq_of_sub_lt _ (by rw [Valuation.map_sub_swap, h]; exact h_linear_rel)
  have h_pow_le_7 : v (pairwise_wronskian D c 1 2) = M → v (pairwise_wronskian D c 1 3) = M := fun h => by
    rw [← h]; exact Valuation.map_eq_of_sub_lt _ (by rw [Valuation.map_sub_swap, h]; exact h_off_diag_zero)
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij
  all_goals first
    | exact Or.inl hij | exact Or.inr hij
    | exact Or.inl (by rw [← hsym]; exact hij) | exact Or.inr (by rw [← hsym]; exact hij)
    | exact Or.inl (h_product_set_component hij) | exact Or.inr (h_pow_le_7 hij)
    | exact Or.inl (h_product_set_component (by rw [← hsym]; exact hij))
    | exact Or.inr (h_pow_le_7 (by rw [← hsym]; exact hij))
    | (exfalso; rw [hdiag, map_zero] at hij; exact absurd hij (ne_of_lt hMp))
    | (exfalso; exact absurd hij (ne_of_lt height_zero_one_bound)) | (exfalso; exact absurd hij (ne_of_lt h_prime_cases))
    | (exfalso; rw [hsym] at hij; exact absurd hij (ne_of_lt height_zero_one_bound))
    | (exfalso; rw [hsym] at hij; exact absurd hij (ne_of_lt h_prime_cases))

theorem e_seventh_power_max_bound {t e E n : Γ} (ht : t ≤ 1) (he : e ≤ 1)
    (h_det_norm_lower_bound : t ^ 2 * (e * E) ^ 2 < n * E) : e ^ 7 * max (t * (e * E)) (t ^ 3 * E) ^ 2 < E * n := by
  rw [mul_comm E n]
  refine lt_of_le_of_lt ?_ h_det_norm_lower_bound
  rcases le_total (t * (e * E)) (t ^ 3 * E) with h | h
  · rw [max_eq_right h]
    have e1 : e ^ 7 * (t ^ 3 * E) ^ 2 = (e ^ 5 * t ^ 4) * (t ^ 2 * (e * E) ^ 2) := by
      simp only [mul_pow, ← pow_mul]
      rw [show e ^ 7 = e ^ 5 * e ^ 2 by rw [← pow_add],
        show t ^ (3 * 2) = t ^ 4 * t ^ 2 by rw [← pow_add]]
      simp only [mul_comm, mul_left_comm, mul_assoc]
    rw [e1]
    exact mul_le_of_le_one_left zero_le' (mul_le_one' (pow_le_one' he 5) (pow_le_one' ht 4))
  · rw [max_eq_left h, mul_pow, ← mul_assoc, mul_comm (e ^ 7)]
    rw [show t ^ 2 * e ^ 7 * (e * E) ^ 2 = e ^ 7 * (t ^ 2 * (e * E) ^ 2) by
      simp only [mul_comm, mul_left_comm, mul_assoc]]
    exact mul_le_of_le_one_left zero_le' (pow_le_one' he 7)

theorem t2_e8_E_bound {t e E n : Γ} (he : e ≤ 1) (h_det_norm_lower_bound : t ^ 2 * (e * E) ^ 2 < n * E) :
    t ^ 2 * e ^ 8 * E < n := by
  have h1 : t ^ 2 * e ^ 2 * E < n := by
    have e1 : t ^ 2 * (e * E) ^ 2 = t ^ 2 * e ^ 2 * E * E := by
      rw [mul_pow, sq E]; simp only [mul_comm, mul_left_comm, mul_assoc]
    rw [e1] at h_det_norm_lower_bound
    exact lt_of_mul_lt_mul_right h_det_norm_lower_bound zero_le'
  refine lt_of_le_of_lt ?_ h1
  refine mul_le_mul' (mul_le_mul' le_rfl ?_) le_rfl
  exact pow_le_pow_right_of_le_one' he (by norm_num)

theorem weight_of_formula {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (δ : F → F) (c : Fin 4 → F) (d : S.Dir) (N e E n : Γ) (hN : 0 < N)
    (hE : 0 < E) (he : e ≤ 1) (h0 : S.base_valuation (c 0) ≤ e * N) (h2 : S.base_valuation (c 2) = N)
    (h3 : S.base_valuation (c 3) = N)
    (hmi : S.base_valuation (scaled_cross_difference D δ c 2) ≤ max (S.base_valuation 2 * (e * E)) (S.base_valuation 2 ^ 3 * E) * N ^ 3)
    (hP : S.base_valuation (pairwise_wronskian D c 1 3) = E * N ^ 2) (hQ : S.base_valuation (pairwise_wronskian D c 0 1) = n * N ^ 2)
    (hB : S.base_valuation (diff_eighth_powers c) ≤ S.base_valuation 2 ^ 2 * e ^ 8 * N ^ 8)
    (h_det_norm_lower_bound : S.base_valuation 2 ^ 2 * (e * E) ^ 2 < n * E) :
    S.w d (def_valuation_family_main_theorem_5 D δ c) =
      S.w d (pairwise_wronskian D c 1 3 * (c 2 ^ 8 * c 3 * pairwise_wronskian D c 0 1)) / S.w d (c 2) ^ 14 := by
  have ht : S.base_valuation 2 ≤ 1 := S.small.le
  have hnum : def_valuation_family_main_theorem_5 D δ c = (c 0 ^ 7 * scaled_cross_difference D δ c 2 ^ 2 + (pairwise_wronskian D c 1 3 * (c 2 ^ 8 * c 3 * pairwise_wronskian D c 0 1) +
      pairwise_wronskian D c 1 3 * (diff_eighth_powers c * c 0 * pairwise_wronskian D c 1 3))) / c 2 ^ 14 := by
    simp only [def_valuation_family_main_theorem_5]; ring
  have hY : S.base_valuation (pairwise_wronskian D c 1 3 * (c 2 ^ 8 * c 3 * pairwise_wronskian D c 0 1)) = E * N ^ 2 * (N ^ 11 * n) := by
    simp only [Valuation.map_mul, map_pow, hP, h2, h3, hQ]
    rw [show N ^ 11 = N ^ 8 * N * N ^ 2 by rw [← pow_succ, ← pow_add]]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have h_nonneg_7 : 0 < E * N ^ 2 := mul_pos hE (pow_pos hN 2)
  have hX : S.base_valuation (c 0 ^ 7 * scaled_cross_difference D δ c 2 ^ 2) <
      S.base_valuation (pairwise_wronskian D c 1 3 * (c 2 ^ 8 * c 3 * pairwise_wronskian D c 0 1)) := by
    rw [hY, Valuation.map_mul, map_pow, map_pow]
    have e1 : (e * N) ^ 7 * (max (S.base_valuation 2 * (e * E)) (S.base_valuation 2 ^ 3 * E) * N ^ 3) ^ 2 =
        e ^ 7 * max (S.base_valuation 2 * (e * E)) (S.base_valuation 2 ^ 3 * E) ^ 2 * N ^ 13 := by
      rw [mul_pow, mul_pow, ← pow_mul, show N ^ 13 = N ^ 7 * N ^ (3 * 2) by rw [← pow_add]]
      simp only [mul_comm, mul_left_comm, mul_assoc]
    have e2 : E * N ^ 2 * (N ^ 11 * n) = E * n * N ^ 13 := by
      rw [show N ^ 13 = N ^ 2 * N ^ 11 by rw [← pow_add]]
      simp only [mul_comm, mul_left_comm, mul_assoc]
    calc S.base_valuation (c 0) ^ 7 * S.base_valuation (scaled_cross_difference D δ c 2) ^ 2
        ≤ (e * N) ^ 7 * (max (S.base_valuation 2 * (e * E)) (S.base_valuation 2 ^ 3 * E) * N ^ 3) ^ 2 :=
          mul_le_mul' (pow_le_pow_left₀ zero_le' h0 7) (pow_le_pow_left₀ zero_le' hmi 2)
      _ < E * N ^ 2 * (N ^ 11 * n) := by
          rw [e1, e2]
          exact mul_lt_mul_of_pos_right (e_seventh_power_max_bound ht he h_det_norm_lower_bound) (pow_pos hN 13)
  have morphism_evaluation_at_points : S.base_valuation (pairwise_wronskian D c 1 3 * (diff_eighth_powers c * c 0 * pairwise_wronskian D c 1 3)) <
      S.base_valuation (pairwise_wronskian D c 1 3 * (c 2 ^ 8 * c 3 * pairwise_wronskian D c 0 1)) := by
    rw [hY, Valuation.map_mul, hP]
    refine mul_lt_mul_of_pos_left ?_ h_nonneg_7
    rw [Valuation.map_mul, Valuation.map_mul, hP]
    have hx0 : S.base_valuation (c 0) ≤ N := le_trans h0 (mul_le_of_le_one_left zero_le' he)
    calc S.base_valuation (diff_eighth_powers c) * S.base_valuation (c 0) * (E * N ^ 2) ≤ S.base_valuation (diff_eighth_powers c) * (N * (E * N ^ 2)) := by
          rw [mul_assoc]; exact mul_le_mul' le_rfl (mul_le_mul' hx0 le_rfl)
      _ ≤ S.base_valuation 2 ^ 2 * e ^ 8 * N ^ 8 * (N * (E * N ^ 2)) :=
          mul_le_mul' hB le_rfl
      _ = S.base_valuation 2 ^ 2 * e ^ 8 * E * N ^ 11 := by
          rw [show N ^ 11 = N ^ 8 * N * N ^ 2 by rw [← pow_succ, ← pow_add]]
          simp only [mul_comm, mul_left_comm, mul_assoc]
      _ < N ^ 11 * n := by
          rw [mul_comm (N ^ 11)]
          exact mul_lt_mul_of_pos_right (t2_e8_E_bound he h_det_norm_lower_bound) (pow_pos hN 11)
  have h_deriv_continuous := valuation_order_respects_height S hX d
  have h_diff_on_ball := valuation_order_respects_height S morphism_evaluation_at_points d
  have map_eq_target := Valuation.map_add_eq_of_lt_left (S.w d) h_diff_on_ball
  rw [hnum, Valuation.map_div, map_pow, Valuation.map_add_eq_of_lt_right _ (by rw [map_eq_target]; exact h_deriv_continuous),
    map_eq_target]

theorem transformed_sequence_shift_negation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) : scaled_cross_difference D δ (four_permutations 1 c) 2 = -scaled_cross_difference D δ c 3 := by
  simp [scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three, four_permutations, Fin.succAbove]
  ring

theorem transformed_element_weight_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (c : Fin 4 → F) (hc : sub_equiv_inductive D c) (k : Fin 4) (d : S.Dir) (x : Γ)
    (h : extended_model D S.base_valuation S.δ0 c k ≤ S.base_valuation 2 * x) :
    S.base_valuation (scaled_cross_difference D (S.δ d) c k) ≤
      max (S.base_valuation 2 * x) (S.base_valuation 2 ^ 3 * pair_sup D S.base_valuation c) * norm_sup S.base_valuation c ^ 3 := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have hB := valuation_difference_bound_valuation_order_invariance_and_selection D S.base_valuation S.δ0 (S.δ d) φ c (fun i => hφ (c i)) k
  have hN : 0 < norm_sup S.base_valuation c := lt_of_lt_of_le ((Valuation.pos_iff _).mpr (hc.ne 0))
    (Finset.le_sup (f := fun i => S.base_valuation (c i)) (Finset.mem_univ 0))
  have z_sub_x_ne_zero : S.base_valuation 8 = S.base_valuation 2 ^ 3 := by rw [← map_pow]; norm_num
  have h0 : S.base_valuation (scaled_cross_difference D S.δ0 c k) ≤ S.base_valuation 2 * x * norm_sup S.base_valuation c ^ 3 := by
    rw [extended_model, div_le_iff₀ (pow_pos hN 3)] at h; exact h
  rw [z_sub_x_ne_zero, ← mul_assoc] at hB
  have e : scaled_cross_difference D (S.δ d) c k = scaled_cross_difference D S.δ0 c k + (scaled_cross_difference D (S.δ d) c k - scaled_cross_difference D S.δ0 c k) := by ring
  rw [e]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
  · exact le_trans h0 (mul_le_mul' (le_max_left _ _) le_rfl)
  · exact le_trans hB (mul_le_mul' (le_max_right _ _) le_rfl)

theorem div_pow_identity (N M p : Γ) (hN : N ≠ 0) :
    p / N ^ 2 * (M / N ^ 2) = N * (M * (N ^ 8 * N * p) / N ^ 14) := by
  rw [div_mul_div_comm, mul_div_assoc', div_eq_div_iff (mul_ne_zero (pow_ne_zero _ hN)
    (pow_ne_zero _ hN)) (pow_ne_zero _ hN)]
  rw [show N ^ 14 = N * (N ^ 8 * N) * (N ^ 2 * N ^ 2) by
    rw [← pow_succ, ← pow_succ', ← pow_add, ← pow_add]]
  simp only [mul_comm, mul_left_comm, mul_assoc]

theorem derivation_bound_main_inequality {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (c : Fin 4 → F) (hc : sub_equiv_inductive D c)
    (hem : term_qmmesj S.base_valuation c < 1) (hpn : def_valuation_family_main_theorem_6 D S.base_valuation c < term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c)
    (hnb : term_ajacic S.base_valuation c ≤ S.base_valuation 4 * term_qmmesj S.base_valuation c ^ 8) (h23 : S.base_valuation (pairwise_wronskian D c 2 3) < S.base_valuation (pairwise_wronskian D c 0 1))
    (hmi : extended_model D S.base_valuation S.δ0 c 2 ≤ S.base_valuation 2 * (term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c) ∧
      extended_model D S.base_valuation S.δ0 c 3 ≤ S.base_valuation 2 * (term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c))
    (h_det_norm_lower_bound : S.base_valuation 4 * (term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c) ^ 2 < cross_pair_norm D S.base_valuation c * pair_sup D S.base_valuation c) (d : S.Dir) :
    cross_pair_norm D (S.w d) c * pair_sup D (S.w d) c ≤ sup_of_transformed_values D (S.w d) (S.δ d) c := by
  have h_ne_three := hc.ne 3
  obtain ⟨h3, h_poly_expr⟩ := c3_valuation_equals_min S c hc hem
  obtain ⟨N, hN⟩ : ∃ N, norm_sup S.base_valuation c = N := ⟨_, rfl⟩
  have valuation_bound_submodule_2 : N ≠ 0 := by rw [← hN, ← h3]; exact (Valuation.ne_zero_iff _).mpr h_ne_three
  have h_intro_14 : 0 < N := lt_of_le_of_ne zero_le' (Ne.symm valuation_bound_submodule_2)
  rw [hN] at h3
  obtain ⟨e, he⟩ : ∃ e, term_qmmesj S.base_valuation c = e := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, pair_sup D S.base_valuation c = E := ⟨_, rfl⟩
  have h_kron_delta_eq : max (S.base_valuation (c 0)) (S.base_valuation (c 1)) = e * N := by
    rw [← he, term_qmmesj, hN, div_mul_cancel₀ _ valuation_bound_submodule_2]
  rw [he, hE] at hpn hmi h_det_norm_lower_bound
  rw [he] at hnb hem
  have h0 : S.base_valuation (c 0) ≤ e * N := h_kron_delta_eq ▸ le_max_left _ _
  have h1 : S.base_valuation (c 1) ≤ e * N := h_kron_delta_eq ▸ le_max_right _ _
  have heN : e * N < N := mul_lt_of_lt_one_left h_intro_14 hem
  have h_b_e_scaling : c 2 ^ 8 - c 3 ^ 8 = diff_eighth_powers c := by simp only [diff_eighth_powers]; linear_combination (-1 : F) * hc.eq
  have h4 : S.base_valuation 4 = S.base_valuation 2 ^ 2 := by rw [← map_pow]; norm_num
  have hB : S.base_valuation (diff_eighth_powers c) ≤ S.base_valuation 2 ^ 2 * e ^ 8 * N ^ 8 := by
    rw [term_ajacic, hN, div_le_iff₀ (pow_pos h_intro_14 8), h4] at hnb; exact hnb
  have hB1 : S.base_valuation (diff_eighth_powers c) < N ^ 8 := lt_of_le_of_lt hB (mul_lt_of_lt_one_left (pow_pos h_intro_14 8)
      (lt_of_le_of_lt (mul_le_of_le_one_right zero_le' (pow_le_one' hem.le 8))
        (pow_lt_one₀ zero_le' S.small (by norm_num))))
  have h_card_sum : S.base_valuation (c 2) ≤ N := by
    rw [← hN]; exact Finset.le_sup (f := fun i => S.base_valuation (c i)) (Finset.mem_univ 2)
  obtain ⟨h2, -, h_result⟩ := valuation_eighth_power_bound_valuation_order_invariance_and_selection S.base_valuation S.small (c 2) (c 3) N h_ne_three
    (by rw [h3, max_eq_right h_card_sum]) (by rw [h_b_e_scaling]; exact hB1)
  have hsub : S.base_valuation (c 2 - c 3) < S.base_valuation (c 3) := valuation_x_minus_y_bound S.base_valuation _ _ h_ne_three h_result
  obtain ⟨r, -, hr⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.base_valuation (pairwise_wronskian D c q.1 q.2))
  have omega1_relation : S.base_valuation (pairwise_wronskian D c r.1 r.2) = E * N ^ 2 := by
    rw [← hE, pair_sup, hr, hN, div_mul_cancel₀ _ (pow_ne_zero 2 valuation_bound_submodule_2)]
  have sup_norm_nonneg : ∀ i j, S.base_valuation (pairwise_wronskian D c i j) ≤ E * N ^ 2 := fun i j => by
    rw [← omega1_relation]
    exact (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.base_valuation (pairwise_wronskian D c q.1 q.2))
      (Finset.mem_univ (i, j))).trans_eq hr
  obtain ⟨n, hn⟩ : ∃ n, def_valuation_family_main_theorem_6 D S.base_valuation c = n := ⟨_, rfl⟩
  have hQ : S.base_valuation (pairwise_wronskian D c 0 1) = n * N ^ 2 := by
    rw [← hn, def_valuation_family_main_theorem_6, hN, div_mul_cancel₀ _ (pow_ne_zero 2 valuation_bound_submodule_2)]
  have hnn : cross_pair_norm D S.base_valuation c = n := by rw [cross_pair_norm, max_eq_left h23.le, ← hn, def_valuation_family_main_theorem_6]
  rw [hnn, h4] at h_det_norm_lower_bound
  rw [hn] at hpn
  have h_trunc_error_bound : 0 < E := by
    have hpos := lt_of_lt_of_le ((Valuation.pos_iff _).mpr (hc.coprime_quadruple_derivative_nonzero 0 1 (by decide))) (sup_norm_nonneg 0 1)
    refine lt_of_le_of_ne zero_le' fun h => ?_
    rw [← h, zero_mul] at hpos
    exact lt_irrefl _ hpos
  have perm_valuation_pair : S.base_valuation (pairwise_wronskian D c 0 1) < S.base_valuation (pairwise_wronskian D c r.1 r.2) := by
    rw [hQ, omega1_relation]
    exact mul_lt_mul_of_pos_right (lt_of_lt_of_le hpn (mul_le_of_le_one_left zero_le' hem.le))
      (pow_pos h_intro_14 2)
  have moller_character_formula : S.w d (c 0) < norm_sup (S.w d) c := by
    rw [← h_poly_expr d]; exact valuation_order_respects_height S (by rw [h3]; exact lt_of_le_of_lt h0 heN) d
  have moller_column_decomposition : S.w d (c 1) < norm_sup (S.w d) c := by
    rw [← h_poly_expr d]; exact valuation_order_respects_height S (by rw [h3]; exact lt_of_le_of_lt h1 heN) d
  have modular_difference_expression_derivative : S.w d (c 2) = norm_sup (S.w d) c := by
    rw [← h_poly_expr d]; exact Valuation.map_eq_of_sub_lt _ (valuation_order_respects_height S hsub d)
  have dist_sub_eq_sub : S.w d (c 2 - c 3) < norm_sup (S.w d) c := by rw [← h_poly_expr d]; exact valuation_order_respects_height S hsub d
  obtain ⟨reindex_multiset_element, -, hrd⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.w d (pairwise_wronskian D c q.1 q.2))
  have h_sup_linear_comb : ∀ i j, S.w d (pairwise_wronskian D c i j) ≤ S.w d (pairwise_wronskian D c reindex_multiset_element.1 reindex_multiset_element.2) := fun i j =>
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (pairwise_wronskian D c q.1 q.2))
      (Finset.mem_univ (i, j))).trans_eq hrd
  have pair_neq_f1 : S.w d (pairwise_wronskian D c 0 1) < S.w d (pairwise_wronskian D c reindex_multiset_element.1 reindex_multiset_element.2) :=
    lt_of_lt_of_le (valuation_order_respects_height S perm_valuation_pair d) (h_sup_linear_comb _ _)
  have weight_strict_lt : S.w d (pairwise_wronskian D c 2 3) < S.w d (pairwise_wronskian D c 0 1) := valuation_order_respects_height S h23 d
  have aeval_gen_zero := max_valuation_pair_dichotomy D (S.w d) c _ _ (h_poly_expr d) moller_character_formula moller_column_decomposition dist_sub_eq_sub h_sup_linear_comb pair_neq_f1
    (weight_strict_lt.trans pair_neq_f1) reindex_multiset_element.1 reindex_multiset_element.2 rfl
  have term_kkkmqk : ∀ i j, S.w d (pairwise_wronskian D c i j) = S.w d (pairwise_wronskian D c reindex_multiset_element.1 reindex_multiset_element.2) →
      S.base_valuation (pairwise_wronskian D c i j) = E * N ^ 2 := by
    intro i j h
    refine le_antisymm (sup_norm_nonneg i j) (not_lt.mp fun hlt => ?_)
    rw [← omega1_relation] at hlt
    have := lt_of_lt_of_le (valuation_order_respects_height S hlt d) (h_sup_linear_comb _ _)
    rw [h] at this
    exact lt_irrefl _ this
  have h_prod_ne_zero : norm_sup (S.w d) c ≠ 0 := by
    rw [← h_poly_expr d]; exact (Valuation.ne_zero_iff _).mpr h_ne_three
  have model_delta_bound : ∀ k, extended_model D S.base_valuation S.δ0 c k ≤ S.base_valuation 2 * (e * E) →
      S.base_valuation (scaled_cross_difference D (S.δ d) c k) ≤ max (S.base_valuation 2 * (e * E)) (S.base_valuation 2 ^ 3 * E) * N ^ 3 := by
    intro k hk
    have := transformed_element_weight_bound S c hc k d _ hk
    rwa [hE, hN] at this
  rw [cross_pair_norm, max_eq_left weight_strict_lt.le, pair_sup, hrd]
  rcases aeval_gen_zero with h_nonvanishing_product | h_extra_21
  · have hk : Le_one_valuation_le_one D (S.w d) (S.δ d) (four_permutations 1 c) ≤ sup_of_transformed_values D (S.w d) (S.δ d) c :=
      Finset.le_sup (f := fun k => Le_one_valuation_le_one D (S.w d) (S.δ d) (four_permutations k c)) (Finset.mem_univ 1)
    refine le_trans (le_of_eq ?_) hk
    rw [valuation_factorization_via_selection, select_derivation_by_valuation_comparison, valuation_invariant_under_cyclic_permutation]
    split_ifs with ha hb
    · exact absurd (show S.w d (c 1) = norm_sup (S.w d) c from ha) (ne_of_lt moller_column_decomposition)
    · have hm : S.base_valuation (scaled_cross_difference D (S.δ d) (four_permutations 1 c) 2) ≤
          max (S.base_valuation 2 * (e * E)) (S.base_valuation 2 ^ 3 * E) * N ^ 3 := by
        rw [transformed_sequence_shift_negation, Valuation.map_neg]; exact model_delta_bound 3 hmi.2
      have hQ' : S.base_valuation (pairwise_wronskian D (four_permutations 1 c) 0 1) = n * N ^ 2 := by
        show S.base_valuation (pairwise_wronskian D c 1 0) = _
        rw [← hQ, show pairwise_wronskian D c 1 0 = -pairwise_wronskian D c 0 1 by simp only [pairwise_wronskian]; ring, Valuation.map_neg]
      have hB' : S.base_valuation (diff_eighth_powers (four_permutations 1 c)) ≤ S.base_valuation 2 ^ 2 * e ^ 8 * N ^ 8 := by
        show S.base_valuation (c 1 ^ 8 - c 0 ^ 8) ≤ _
        rw [show c 1 ^ 8 - c 0 ^ 8 = -diff_eighth_powers c by simp only [diff_eighth_powers]; ring, Valuation.map_neg]
        exact hB
      rw [weight_of_formula S (S.δ d) (four_permutations 1 c) d N e E n h_intro_14 h_trunc_error_bound hem.le h1 h3 h2 hm
        (term_kkkmqk 0 2 h_nonvanishing_product) hQ' hB' h_det_norm_lower_bound]
      have delta_two_bound_valuation_quadratic_form_bounds_2 : S.w d (pairwise_wronskian D (four_permutations 1 c) 1 3) = S.w d (pairwise_wronskian D c reindex_multiset_element.1 reindex_multiset_element.2) := h_nonvanishing_product
      have ring_of_integers_equiv_primitive_recursive_computability : S.w d (pairwise_wronskian D (four_permutations 1 c) 0 1) = S.w d (pairwise_wronskian D c 0 1) := by
        show S.w d (pairwise_wronskian D c 1 0) = _
        rw [show pairwise_wronskian D c 1 0 = -pairwise_wronskian D c 0 1 by simp only [pairwise_wronskian]; ring, Valuation.map_neg]
      have e2 : S.w d (four_permutations 1 c 2) = norm_sup (S.w d) c := h_poly_expr d
      have ratio_bilinear_derivation_difference : S.w d (four_permutations 1 c 3) = norm_sup (S.w d) c := modular_difference_expression_derivative
      rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_pow, delta_two_bound_valuation_quadratic_form_bounds_2, ring_of_integers_equiv_primitive_recursive_computability, e2, ratio_bilinear_derivation_difference]
      exact div_pow_identity _ _ _ h_prod_ne_zero
    · exact absurd (show S.w d (c 3) = norm_sup (S.w d) c from h_poly_expr d) hb
  · have hk : Le_one_valuation_le_one D (S.w d) (S.δ d) (four_permutations 0 c) ≤ sup_of_transformed_values D (S.w d) (S.δ d) c :=
      Finset.le_sup (f := fun k => Le_one_valuation_le_one D (S.w d) (S.δ d) (four_permutations k c)) (Finset.mem_univ 0)
    have transition_matrix_existence : Le_one_valuation_le_one D (S.w d) (S.δ d) c ≤ sup_of_transformed_values D (S.w d) (S.δ d) c := hk
    refine le_trans (le_of_eq ?_) transition_matrix_existence
    rw [valuation_factorization_via_selection, select_derivation_by_valuation_comparison]
    split_ifs with ha hb
    · exact absurd ha (ne_of_lt moller_character_formula)
    · rw [weight_of_formula S (S.δ d) c d N e E n h_intro_14 h_trunc_error_bound hem.le h0 h2 h3 (model_delta_bound 2 hmi.1)
        (term_kkkmqk 1 3 h_extra_21) hQ hB h_det_norm_lower_bound]
      rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_pow, h_extra_21, modular_difference_expression_derivative, h_poly_expr d]
      exact div_pow_identity _ _ _ h_prod_ne_zero

theorem bracket_antisymmetry_jacobi {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (c : Fin 4 → F) (i j k : Fin 4) :
    c i * pairwise_wronskian D c j k - c j * pairwise_wronskian D c i k + c k * pairwise_wronskian D c i j = 0 := by
  simp only [pairwise_wronskian]; ring

theorem bracket_valuation_symmetry {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Valuation F Γ) (c : Fin 4 → F) (i j : Fin 4) :
    u (pairwise_wronskian D c j i) = u (pairwise_wronskian D c i j) := by
  rw [show pairwise_wronskian D c j i = -pairwise_wronskian D c i j by simp only [pairwise_wronskian]; ring, Valuation.map_neg]

theorem bracket_diagonal_zero_valuation_component_multiplicative_laws {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (i : Fin 4) : pairwise_wronskian D c i i = 0 := by
  simp only [pairwise_wronskian]; ring

theorem bracket_valuation_uniform_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Valuation F Γ) (c : Fin 4 → F) (X : Γ)
    (height_zero_one_bound : u (pairwise_wronskian D c 0 1) ≤ X) (h12 : u (pairwise_wronskian D c 1 2) ≤ X) (h13 : u (pairwise_wronskian D c 1 3) ≤ X)
    (h23 : u (pairwise_wronskian D c 2 3) ≤ X) (h_height_bound_7 : u (pairwise_wronskian D c 0 2) ≤ X) (sum_ne_zero : u (pairwise_wronskian D c 0 3) ≤ X) :
    ∀ q : Fin 4 × Fin 4, u (pairwise_wronskian D c q.1 q.2) ≤ X := by
  have theta_series_eq : ∀ i j, u (pairwise_wronskian D c j i) = u (pairwise_wronskian D c i j) := bracket_valuation_symmetry D u c
  have hd : ∀ i, u (pairwise_wronskian D c i i) ≤ X := fun i => by rw [bracket_diagonal_zero_valuation_component_multiplicative_laws]; simp
  rintro ⟨i, j⟩
  fin_cases i <;> fin_cases j
  all_goals first
    | exact hd _
    | exact height_zero_one_bound | exact h_height_bound_7 | exact sum_ne_zero | exact h12 | exact h13 | exact h23
    | exact (theta_series_eq 0 1).trans_le height_zero_one_bound | exact (theta_series_eq 0 2).trans_le h_height_bound_7
    | exact (theta_series_eq 0 3).trans_le sum_ne_zero | exact (theta_series_eq 1 2).trans_le h12
    | exact (theta_series_eq 1 3).trans_le h13 | exact (theta_series_eq 2 3).trans_le h23

theorem valuation_o_bound_from {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hm : 0 < term_qmmesj w c) (hE : 0 < pair_sup D w c)
    (h_intro_hypothesis : def_valuation_family_main_theorem_10 D w δ c ≤ (w 2 * (term_qmmesj w c * pair_sup D w c) ^ 2) ^ 2) :
    term_ajacic w c ≤ w 4 * term_qmmesj w c ^ 8 := by
  have hpos : term_hjnnub D w c ≤ def_valuation_family_main_theorem_10 D w δ c := by
    unfold def_valuation_family_main_theorem_10; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have h4 : w 4 = w 2 ^ 2 := by rw [← map_pow]; norm_num
  by_contra hb
  rw [not_le] at hb
  have corollary_Q : 0 < term_ajacic w c := lt_of_le_of_lt zero_le' hb
  simp only [term_hjnnub] at hpos
  rw [max_eq_left hb.le] at hpos
  have key : pair_sup D w c ^ 4 * term_ajacic w c ^ 2 ≤
      (w 2 * (term_qmmesj w c * pair_sup D w c) ^ 2) ^ 2 * (term_qmmesj w c ^ 4 * term_ajacic w c) := by
    rw [← div_le_iff₀ (mul_pos (pow_pos hm 4) corollary_Q)]
    exact le_trans hpos h_intro_hypothesis
  have : pair_sup D w c ^ 4 * term_ajacic w c ^ 2 < pair_sup D w c ^ 4 * term_ajacic w c ^ 2 := by
    calc pair_sup D w c ^ 4 * term_ajacic w c ^ 2
        ≤ (w 2 * (term_qmmesj w c * pair_sup D w c) ^ 2) ^ 2 * (term_qmmesj w c ^ 4 * term_ajacic w c) := key
      _ = (w 4 * term_qmmesj w c ^ 8) * pair_sup D w c ^ 4 * term_ajacic w c := by
          rw [h4]; simp only [mul_pow, pow_succ, pow_zero, one_mul]; ac_rfl
      _ < term_ajacic w c * pair_sup D w c ^ 4 * term_ajacic w c := by
          refine mul_lt_mul_of_pos_right ?_ corollary_Q
          exact mul_lt_mul_of_pos_right hb (pow_pos hE 4)
      _ = pair_sup D w c ^ 4 * term_ajacic w c ^ 2 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  exact lt_irrefl _ this

theorem index1_formula {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    def_valuation_family_main_theorem_5 D δ (four_permutations 1 c) = (-(pairwise_wronskian D c 0 2 * (c 3 ^ 8 * c 2 * pairwise_wronskian D c 0 1)) +
      (c 1 ^ 7 * scaled_cross_difference D δ c 3 ^ 2 - pairwise_wronskian D c 0 2 * (diff_eighth_powers c * c 1 * pairwise_wronskian D c 0 2))) / c 3 ^ 14 := by
  have hmi : scaled_cross_difference D δ (four_permutations 1 c) 2 = -scaled_cross_difference D δ c 3 := by
    simp only [scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three, Matrix.of_apply, four_permutations, Function.comp_apply]
    simp [Fin.succAbove, Fin.lt_def]
    ring
  rw [def_valuation_family_main_theorem_5, hmi]
  simp only [four_permutations, diff_eighth_powers, pairwise_wronskian]
  simp
  ring

theorem index3_formula {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    def_valuation_family_main_theorem_4 D δ (four_permutations 3 c) = (scaled_cross_difference D δ c 3 ^ 2 + c 2 * c 1 * pairwise_wronskian D c 0 2 * pairwise_wronskian D c 0 1) / c 3 ^ 7 := by
  have hmi : scaled_cross_difference D δ (four_permutations 3 c) 0 = -scaled_cross_difference D δ c 3 := by
    simp only [scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three, Matrix.of_apply, four_permutations, Function.comp_apply]
    simp [Fin.succAbove, Fin.lt_def]
    ring
  rw [def_valuation_family_main_theorem_4, hmi]
  simp only [four_permutations, pairwise_wronskian]
  simp
  ring

theorem derivation_bound_by_contradiction (hR : uniform_shift_bound_section_bundle_quotient) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (c : Fin 4 → F) (hc : sub_equiv_inductive D c)
    (hem : term_qmmesj S.base_valuation c < 1) (hq : def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 c)
    (h_intro_hypothesis : def_valuation_family_main_theorem_10 D S.base_valuation S.δ0 c ≤ (S.base_valuation 2 * (term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c) ^ 2) ^ 2)
    (h_det_norm_lower_bound : S.base_valuation 4 * (term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c) ^ 2 < cross_pair_norm D S.base_valuation c * pair_sup D S.base_valuation c)
    (h13 : S.base_valuation (pairwise_wronskian D c 1 3) < pair_sup D S.base_valuation c * norm_sup S.base_valuation c ^ 2) (d : S.Dir)
    (h_has_fderiv_2 : def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) c)
    (hd : ¬ def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) c ≤ (S.w d 2 * (term_qmmesj (S.w d) c * pair_sup D (S.w d) c) ^ 2) ^ 2) :
    cross_pair_norm D (S.w d) c * pair_sup D (S.w d) c ≤ sup_of_transformed_values D (S.w d) (S.δ d) c := by
  have := char_zero_inherits (K := K) (F := F)
  have kernel_nonzero_3 : ∀ i, c i ≠ 0 := hc.ne
  have hpos : ∀ (u : Valuation F Γ) {x : F}, x ≠ 0 → 0 < u x :=
    fun u x hx => (Valuation.pos_iff _).mpr hx
  obtain ⟨h3, term_fmmkwo⟩ := c3_valuation_equals_min S c hc hem
  have h2 : S.base_valuation 2 < 1 := S.small
  obtain ⟨N, hN⟩ : ∃ N, norm_sup S.base_valuation c = N := ⟨_, rfl⟩
  rw [hN] at h3
  have h_intro_14 : 0 < N := h3 ▸ hpos _ (kernel_nonzero_3 3)
  have valuation_bound_submodule_2 : N ≠ 0 := h_intro_14.ne'
  have hle : ∀ i, S.base_valuation (c i) ≤ N := fun i =>
    hN ▸ Finset.le_sup (f := fun i => S.base_valuation (c i)) (Finset.mem_univ i)
  obtain ⟨μ, hμ⟩ : ∃ μ, max (S.base_valuation (c 0)) (S.base_valuation (c 1)) = μ := ⟨_, rfl⟩
  have e_def_unfold : term_qmmesj S.base_valuation c = μ / N := by rw [term_qmmesj, hN, hμ]
  have h_log_house_bound_12 : μ < N := by have h := hem; rwa [e_def_unfold, div_lt_one₀ h_intro_14] at h
  have hμp : 0 < μ := hμ ▸ lt_of_lt_of_le (hpos _ (kernel_nonzero_3 0)) (le_max_left _ _)
  obtain ⟨E, hE⟩ : ∃ E, (Finset.univ.sup fun q : Fin 4 × Fin 4 => S.base_valuation (pairwise_wronskian D c q.1 q.2)) = E :=
    ⟨_, rfl⟩
  have poly_range_eq_3 : pair_sup D S.base_valuation c = E / N ^ 2 := by rw [pair_sup, hN, hE]
  have kron_delta_bound : ∀ i j, S.base_valuation (pairwise_wronskian D c i j) ≤ E := fun i j => hE ▸
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.base_valuation (pairwise_wronskian D c q.1 q.2)) (Finset.mem_univ (i, j))
  have h_trunc_error_bound : 0 < E := lt_of_lt_of_le (hpos _ (hc.coprime_quadruple_derivative_nonzero 0 2 (by decide))) (kron_delta_bound 0 2)
  have hN2 : 0 < N ^ 2 := pow_pos h_intro_14 2
  have hbe : S.base_valuation (diff_eighth_powers c) ≤ S.base_valuation 4 * μ ^ 8 := by
    have h := valuation_o_bound_from D S.base_valuation S.δ0 c (by rw [e_def_unfold]; exact div_pos hμp h_intro_14)
      (by rw [poly_range_eq_3]; exact div_pos h_trunc_error_bound hN2) h_intro_hypothesis
    rw [term_ajacic, hN, e_def_unfold] at h
    field_simp at h

    exact h
  have h4 : S.base_valuation 4 < 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, Valuation.map_mul]
    calc S.base_valuation 2 * S.base_valuation 2 ≤ S.base_valuation 2 * 1 := mul_le_mul' le_rfl h2.le
      _ = S.base_valuation 2 := mul_one _
      _ < 1 := h2
  have h_lift_decomposition : 0 < S.base_valuation 4 := hpos _ (by norm_num)
  have index_one_eq : S.base_valuation (diff_eighth_powers c) < μ ^ 8 := lt_of_le_of_lt hbe (by
    calc S.base_valuation 4 * μ ^ 8 < 1 * μ ^ 8 := mul_lt_mul_of_pos_right h4 (pow_pos hμp 8)
      _ = μ ^ 8 := one_mul _)
  obtain ⟨h_zero_ne_mu, one_le_inv_2, -⟩ := valuation_eighth_power_bound_valuation_order_invariance_and_selection S.base_valuation h2 (c 0) (c 1) μ (kernel_nonzero_3 1) hμ index_one_eq
  have h_pow_identity : c 2 ^ 8 - c 3 ^ 8 = diff_eighth_powers c := by
    simp only [diff_eighth_powers]; linear_combination (-1 : F) * hc.eq
  have kronecker_idx_lt : S.base_valuation (diff_eighth_powers c) < N ^ 8 := lt_trans index_one_eq (pow_lt_pow_left₀ h_log_house_bound_12 zero_le (by norm_num))
  have h_pow_le_6 : max (S.base_valuation (c 2)) (S.base_valuation (c 3)) = N := by rw [h3]; exact max_eq_right (hle 2)
  obtain ⟨h_divisibility_3, -, -⟩ :=
    valuation_eighth_power_bound_valuation_order_invariance_and_selection S.base_valuation h2 (c 2) (c 3) N (kernel_nonzero_3 3) h_pow_le_6 (by rw [h_pow_identity]; exact kronecker_idx_lt)
  have h_bound_32 := hq
  rw [def_valuation_family_main_theorem_9, if_pos hem] at h_bound_32
  have h_kronecker_index_lt : S.base_valuation (pairwise_wronskian D c 0 1) < E := by
    have h := lt_of_lt_of_le h_bound_32.1
      (le_of_le_of_eq (mul_le_mul' hem.le le_rfl) (one_mul (pair_sup D S.base_valuation c)))
    rw [def_valuation_family_main_theorem_6, hN, poly_range_eq_3] at h
    field_simp at h
    exact h
  have h_delta_index_lt_2 : S.base_valuation (pairwise_wronskian D c 1 3) < E := by
    rw [poly_range_eq_3, hN, div_mul_cancel₀ _ hN2.ne'] at h13; exact h13
  have h_cell_property : S.base_valuation 4 * μ ^ 2 * E <
      max (S.base_valuation (pairwise_wronskian D c 0 1)) (S.base_valuation (pairwise_wronskian D c 2 3)) * N ^ 2 := by
    have h := h_det_norm_lower_bound
    rw [e_def_unfold, poly_range_eq_3, cross_pair_norm, hN] at h
    field_simp at h

    rwa [mul_comm (N ^ 2)] at h
  have perm_valuation_pair : 0 < S.base_valuation (pairwise_wronskian D c 0 1) := hpos _ (hc.coprime_quadruple_derivative_nonzero 0 1 (by decide))
  have hI2 := algebraic_identity_eighth_powers_valuation_order_invariance_and_selection D c hc.eq
  have h23 : S.base_valuation (pairwise_wronskian D c 2 3) < S.base_valuation (pairwise_wronskian D c 0 1) := by
    by_contra independent_on_Z
    rw [not_lt] at independent_on_Z
    rw [max_eq_right independent_on_Z] at h_cell_property
    have h_prime_cases : 0 < S.base_valuation (pairwise_wronskian D c 2 3) := lt_of_lt_of_le perm_valuation_pair independent_on_Z
    have hL : S.base_valuation (c 2 ^ 7 * c 1 * pairwise_wronskian D c 2 3) = N ^ 7 * μ * S.base_valuation (pairwise_wronskian D c 2 3) := by
      rw [Valuation.map_mul, Valuation.map_mul, map_pow, h_divisibility_3, one_le_inv_2]
    have hA : S.base_valuation (c 0 ^ 7 * c 3 * pairwise_wronskian D c 0 1) < N ^ 7 * μ * S.base_valuation (pairwise_wronskian D c 2 3) := by
      rw [Valuation.map_mul, Valuation.map_mul, map_pow, h_zero_ne_mu, h3]
      calc μ ^ 7 * N * S.base_valuation (pairwise_wronskian D c 0 1) ≤ μ ^ 7 * N * S.base_valuation (pairwise_wronskian D c 2 3) := mul_le_mul' le_rfl independent_on_Z
        _ < N ^ 7 * μ * S.base_valuation (pairwise_wronskian D c 2 3) := by
          apply mul_lt_mul_of_pos_right _ h_prime_cases
          calc μ ^ 7 * N = μ ^ 6 * (μ * N) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
            _ < N ^ 6 * (μ * N) := mul_lt_mul_of_pos_right
                (pow_lt_pow_left₀ h_log_house_bound_12 zero_le (by norm_num)) (mul_pos hμp h_intro_14)
            _ = N ^ 7 * μ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    have hB : S.base_valuation (diff_eighth_powers c * pairwise_wronskian D c 1 3) ≤ S.base_valuation 4 * μ ^ 8 * E := by
      rw [Valuation.map_mul]; exact mul_le_mul' hbe (kron_delta_bound 1 3)
    have hsum : c 2 ^ 7 * c 1 * pairwise_wronskian D c 2 3 = c 0 ^ 7 * c 3 * pairwise_wronskian D c 0 1 + diff_eighth_powers c * pairwise_wronskian D c 1 3 := by
      linear_combination hI2
    have hL2 : N ^ 7 * μ * S.base_valuation (pairwise_wronskian D c 2 3) ≤ S.base_valuation 4 * μ ^ 8 * E := by
      have h := Valuation.map_add S.base_valuation (c 0 ^ 7 * c 3 * pairwise_wronskian D c 0 1) (diff_eighth_powers c * pairwise_wronskian D c 1 3)
      rw [← hsum, hL] at h
      rcases le_max_iff.mp h with h | h
      · exact absurd h (not_le.mpr hA)
      · exact le_trans h hB
    have hX : S.base_valuation 4 * μ ^ 2 * E * (N ^ 5 * μ) < S.base_valuation 4 * μ ^ 2 * E * μ ^ 6 := by
      calc S.base_valuation 4 * μ ^ 2 * E * (N ^ 5 * μ) < S.base_valuation (pairwise_wronskian D c 2 3) * N ^ 2 * (N ^ 5 * μ) :=
            mul_lt_mul_of_pos_right h_cell_property (mul_pos (pow_pos h_intro_14 5) hμp)
        _ = N ^ 7 * μ * S.base_valuation (pairwise_wronskian D c 2 3) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ S.base_valuation 4 * μ ^ 8 * E := hL2
        _ = S.base_valuation 4 * μ ^ 2 * E * μ ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    have hY : μ ^ 6 < N ^ 5 * μ := by
      calc μ ^ 6 = μ ^ 5 * μ := pow_succ _ _
        _ < N ^ 5 * μ := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h_log_house_bound_12 zero_le (by norm_num)) hμp
    exact absurd (lt_of_mul_lt_mul_left hX zero_le) (not_lt.mpr hY.le)
  rw [max_eq_left h23.le] at h_cell_property
  have kronecker_lt_e : S.base_valuation (pairwise_wronskian D c 2 3) < E := h23.trans h_kronecker_index_lt
  have h_kronecker_lt_3 : S.base_valuation (pairwise_wronskian D c 1 2) < E := by
    have e : c 3 * pairwise_wronskian D c 1 2 = c 2 * pairwise_wronskian D c 1 3 - c 1 * pairwise_wronskian D c 2 3 := by
      linear_combination bracket_antisymmetry_jacobi D c 1 2 3
    have h : S.base_valuation (c 3 * pairwise_wronskian D c 1 2) < N * E := by
      rw [e]
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
      · rw [Valuation.map_mul, h_divisibility_3]; exact mul_lt_mul_of_pos_left h_delta_index_lt_2 h_intro_14
      · rw [Valuation.map_mul, one_le_inv_2]
        calc μ * S.base_valuation (pairwise_wronskian D c 2 3) ≤ N * S.base_valuation (pairwise_wronskian D c 2 3) := mul_le_mul' h_log_house_bound_12.le le_rfl
          _ < N * E := mul_lt_mul_of_pos_left kronecker_lt_e h_intro_14
    rw [Valuation.map_mul, h3] at h
    exact lt_of_mul_lt_mul_left h zero_le
  have h_kronecker_bound_10 : S.base_valuation (c 2 * pairwise_wronskian D c 0 3 - c 3 * pairwise_wronskian D c 0 2) < N * E := by
    have e : c 2 * pairwise_wronskian D c 0 3 - c 3 * pairwise_wronskian D c 0 2 = c 0 * pairwise_wronskian D c 2 3 := by
      linear_combination -(bracket_antisymmetry_jacobi D c 0 2 3)
    rw [e, Valuation.map_mul, h_zero_ne_mu]
    calc μ * S.base_valuation (pairwise_wronskian D c 2 3) ≤ N * S.base_valuation (pairwise_wronskian D c 2 3) := mul_le_mul' h_log_house_bound_12.le le_rfl
      _ < N * E := mul_lt_mul_of_pos_left kronecker_lt_e h_intro_14
  have kronecker_delta_eq_4 : S.base_valuation (pairwise_wronskian D c 0 2) = E := by
    rcases (kron_delta_bound 0 3).lt_or_eq with lt_or_eq_2 | h_kronecker_eq_5
    · rcases (kron_delta_bound 0 2).lt_or_eq with h_lt_or_eq | h_exact
      · exfalso
        obtain ⟨X, hX⟩ : ∃ X, max (max (S.base_valuation (pairwise_wronskian D c 0 1)) (S.base_valuation (pairwise_wronskian D c 1 2)))
            (max (S.base_valuation (pairwise_wronskian D c 1 3)) (max (S.base_valuation (pairwise_wronskian D c 2 3))
              (max (S.base_valuation (pairwise_wronskian D c 0 2)) (S.base_valuation (pairwise_wronskian D c 0 3))))) = X := ⟨_, rfl⟩
        have hXE : X < E := hX ▸ max_lt (max_lt h_kronecker_index_lt h_kronecker_lt_3)
          (max_lt h_delta_index_lt_2 (max_lt kronecker_lt_e (max_lt h_lt_or_eq lt_or_eq_2)))
        have hs : E ≤ X := hE ▸ Finset.sup_le fun q _ => bracket_valuation_uniform_bound D S.base_valuation c X
          (hX ▸ le_max_of_le_left (le_max_left _ _)) (hX ▸ le_max_of_le_left (le_max_right _ _))
          (hX ▸ le_max_of_le_right (le_max_left _ _))
          (hX ▸ le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
          (hX ▸ le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))
          (hX ▸ le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))) q
        exact lt_irrefl _ (lt_of_le_of_lt hs hXE)
      · exact h_exact
    · have h1 : S.base_valuation (c 2 * pairwise_wronskian D c 0 3) = N * E := by rw [Valuation.map_mul, h_divisibility_3, h_kronecker_eq_5]
      have h2' := Valuation.map_eq_of_sub_lt S.base_valuation (x :=     c 2 * pairwise_wronskian D c 0 3) (y := c 3 * pairwise_wronskian D c 0 2)
        (by rw [h1, ← Valuation.map_neg, neg_sub]; exact         h_kronecker_bound_10)
      rw [Valuation.map_mul, h3, h1] at h2'
      exact mul_left_cancel₀ valuation_bound_submodule_2 h2'

  have modular_difference_expression_derivative : S.w d 2 < 1 := by rw [w_d_2_equals_2]; exact S.small
  obtain ⟨state_type_bounded_approximation_arrays, h_det_nonzero⟩ : ∃ state_type_bounded_approximation_arrays, norm_sup (S.w d) c = state_type_bounded_approximation_arrays := ⟨_, rfl⟩
  have homogeneous_approx_eq : S.w d (c 3) = state_type_bounded_approximation_arrays := (term_fmmkwo d).trans h_det_nonzero
  have good_data_pos : 0 < state_type_bounded_approximation_arrays := homogeneous_approx_eq ▸ hpos _ (kernel_nonzero_3 3)
  have homogeneous_approx_4 : ∀ i, S.w d (c i) ≤ state_type_bounded_approximation_arrays := fun i =>
    h_det_nonzero ▸ Finset.le_sup (f := fun i => S.w d (c i)) (Finset.mem_univ i)
  have approx_bound : S.w d (c 2 ^ 8 - c 3 ^ 8) < state_type_bounded_approximation_arrays ^ 8 := by
    rw [← homogeneous_approx_eq, ← map_pow]
    apply valuation_order_respects_height S _ d
    rw [h_pow_identity, map_pow, h3]; exact kronecker_idx_lt
  obtain ⟨h_derivation_kernel, -, -⟩ := valuation_eighth_power_bound_valuation_order_invariance_and_selection (S.w d) modular_difference_expression_derivative (c 2) (c 3) state_type_bounded_approximation_arrays (kernel_nonzero_3 3)
    (by rw [homogeneous_approx_eq]; exact max_eq_right (homogeneous_approx_4 2)) approx_bound
  have h_deriv_ext_alg_closed : S.w d (c 1) < state_type_bounded_approximation_arrays := by
    rw [← homogeneous_approx_eq]; apply valuation_order_respects_height S _ d; rw [one_le_inv_2, h3]; exact h_log_house_bound_12
  have pair_neq_f1 : S.w d (pairwise_wronskian D c 0 1) < S.w d (pairwise_wronskian D c 0 2) := valuation_order_respects_height S (h_kronecker_index_lt.trans_eq kronecker_delta_eq_4.symm) d
  have h_f1_ne_f2 : S.w d (pairwise_wronskian D c 1 2) < S.w d (pairwise_wronskian D c 0 2) := valuation_order_respects_height S (h_kronecker_lt_3.trans_eq kronecker_delta_eq_4.symm) d
  have h_div_bound : S.w d (pairwise_wronskian D c 1 3) < S.w d (pairwise_wronskian D c 0 2) := valuation_order_respects_height S (h_delta_index_lt_2.trans_eq kronecker_delta_eq_4.symm) d
  have divisibility_claim : S.w d (pairwise_wronskian D c 2 3) < S.w d (pairwise_wronskian D c 0 2) := valuation_order_respects_height S (kronecker_lt_e.trans_eq kronecker_delta_eq_4.symm) d
  have h_weight_eq_6 : S.w d (pairwise_wronskian D c 0 3) = S.w d (pairwise_wronskian D c 0 2) := by
    have hlt : S.w d (c 2 * pairwise_wronskian D c 0 3 - c 3 * pairwise_wronskian D c 0 2) < S.w d (c 3 * pairwise_wronskian D c 0 2) := by
      apply valuation_order_respects_height S _ d
      rw [Valuation.map_mul, h3, kronecker_delta_eq_4]; exact h_kronecker_bound_10
    have h := Valuation.map_eq_of_sub_lt (S.w d) hlt
    rw [Valuation.map_mul, Valuation.map_mul, h_derivation_kernel, homogeneous_approx_eq] at h
    exact mul_left_cancel₀ good_data_pos.ne' h
  have h_poly_range_eq_6 : pair_sup D (S.w d) c ≤ S.w d (pairwise_wronskian D c 0 2) / state_type_bounded_approximation_arrays ^ 2 := by
    rw [pair_sup, h_det_nonzero]
    exact div_le_div_of_nonneg_right (Finset.sup_le fun q _ => bracket_valuation_uniform_bound D (S.w d) c _
      pair_neq_f1.le h_f1_ne_f2.le h_div_bound.le divisibility_claim.le le_rfl h_weight_eq_6.le q) zero_le
  have admissible_norm_eq : cross_pair_norm D (S.w d) c = S.w d (pairwise_wronskian D c 0 1) / state_type_bounded_approximation_arrays ^ 2 := by
    rw [cross_pair_norm, h_det_nonzero, max_eq_left (valuation_order_respects_height S h23 d).le]
  have hLHS : cross_pair_norm D (S.w d) c * pair_sup D (S.w d) c ≤
      S.w d (pairwise_wronskian D c 0 1) / state_type_bounded_approximation_arrays ^ 2 * (S.w d (pairwise_wronskian D c 0 2) / state_type_bounded_approximation_arrays ^ 2) := by
    rw [admissible_norm_eq]; exact mul_le_mul' le_rfl h_poly_range_eq_6
  have h_val_nonneg_2 : ∀ k, Le_one_valuation_le_one D (S.w d) (S.δ d) (four_permutations k c) ≤ sup_of_transformed_values D (S.w d) (S.δ d) c := fun k =>
    Finset.le_sup (f := fun k => Le_one_valuation_le_one D (S.w d) (S.δ d) (four_permutations k c)) (Finset.mem_univ k)
  have from_membership : Le_one_valuation_le_one D (S.w d) (S.δ d) (four_permutations 1 c) = state_type_bounded_approximation_arrays * S.w d (def_valuation_family_main_theorem_5 D (S.δ d) (four_permutations 1 c)) := by
    rw [valuation_factorization_via_selection, valuation_invariant_under_cyclic_permutation, h_det_nonzero, select_derivation_by_valuation_comparison, valuation_invariant_under_cyclic_permutation, h_det_nonzero,
      if_neg (show ¬ S.w d (four_permutations 1 c 0) = state_type_bounded_approximation_arrays from h_deriv_ext_alg_closed.ne),
      if_pos (show S.w d (four_permutations 1 c 2) = state_type_bounded_approximation_arrays from homogeneous_approx_eq)]
  have k_at_least_three : Le_one_valuation_le_one D (S.w d) (S.δ d) (four_permutations 3 c) = state_type_bounded_approximation_arrays * S.w d (def_valuation_family_main_theorem_4 D (S.δ d) (four_permutations 3 c)) := by
    rw [valuation_factorization_via_selection, valuation_invariant_under_cyclic_permutation, h_det_nonzero, select_derivation_by_valuation_comparison, valuation_invariant_under_cyclic_permutation, h_det_nonzero,
      if_pos (show S.w d (four_permutations 3 c 0) = state_type_bounded_approximation_arrays from homogeneous_approx_eq)]

  obtain ⟨m, hm⟩ : ∃ m, scaled_cross_difference D (S.δ d) c 3 = m := ⟨_, rfl⟩
  have omega1_relation : S.base_valuation (-(pairwise_wronskian D c 0 2 * (c 3 ^ 8 * c 2 * pairwise_wronskian D c 0 1))) =
      E * (N ^ 8 * N * S.base_valuation (pairwise_wronskian D c 0 1)) := by
    rw [Valuation.map_neg, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_pow, h3,
      h_divisibility_3, kronecker_delta_eq_4]
  have h_det_eq : S.w d (-(pairwise_wronskian D c 0 2 * (c 3 ^ 8 * c 2 * pairwise_wronskian D c 0 1))) =
      S.w d (pairwise_wronskian D c 0 2) * (state_type_bounded_approximation_arrays ^ 8 * state_type_bounded_approximation_arrays * S.w d (pairwise_wronskian D c 0 1)) := by
    rw [Valuation.map_neg, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_pow, homogeneous_approx_eq,
      h_derivation_kernel]
  by_cases p_j_eq_two_false : S.base_valuation (c 1 ^ 7 * m ^ 2) < S.base_valuation (-(pairwise_wronskian D c 0 2 * (c 3 ^ 8 * c 2 * pairwise_wronskian D c 0 1)))
  ·
    have implies_euclidean_plane : S.base_valuation (pairwise_wronskian D c 0 2 * (diff_eighth_powers c * c 1 * pairwise_wronskian D c 0 2)) <
        S.base_valuation (-(pairwise_wronskian D c 0 2 * (c 3 ^ 8 * c 2 * pairwise_wronskian D c 0 1))) := by
      rw [omega1_relation, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, kronecker_delta_eq_4, one_le_inv_2]
      apply mul_lt_mul_of_pos_left _ h_trunc_error_bound
      calc S.base_valuation (diff_eighth_powers c) * μ * E ≤ S.base_valuation 4 * μ ^ 8 * μ * E :=
            mul_le_mul' (mul_le_mul' hbe le_rfl) le_rfl
        _ = S.base_valuation 4 * μ ^ 2 * E * μ ^ 7 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ < S.base_valuation (pairwise_wronskian D c 0 1) * N ^ 2 * μ ^ 7 := mul_lt_mul_of_pos_right h_cell_property (pow_pos hμp 7)
        _ ≤ S.base_valuation (pairwise_wronskian D c 0 1) * N ^ 2 * N ^ 7 :=
            mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h_log_house_bound_12.le 7)
        _ = N ^ 8 * N * S.base_valuation (pairwise_wronskian D c 0 1) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    have r_nonneg : S.base_valuation (c 1 ^ 7 * m ^ 2 - pairwise_wronskian D c 0 2 * (diff_eighth_powers c * c 1 * pairwise_wronskian D c 0 2)) <
        S.base_valuation (-(pairwise_wronskian D c 0 2 * (c 3 ^ 8 * c 2 * pairwise_wronskian D c 0 1))) :=
      lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt p_j_eq_two_false implies_euclidean_plane)
    have h_val_order_2 := valuation_order_respects_height S r_nonneg d
    have hnum := Valuation.map_eq_of_sub_lt (S.w d)
      (x := -(pairwise_wronskian D c 0 2 * (c 3 ^ 8 * c 2 * pairwise_wronskian D c 0 1)))
      (y := -(pairwise_wronskian D c 0 2 * (c 3 ^ 8 * c 2 * pairwise_wronskian D c 0 1)) +
        (c 1 ^ 7 * m ^ 2 - pairwise_wronskian D c 0 2 * (diff_eighth_powers c * c 1 * pairwise_wronskian D c 0 2)))
      (by rwa [add_sub_cancel_left])
    have hk := h_val_nonneg_2 1
    rw [from_membership, index1_formula, hm, Valuation.map_div, hnum, h_det_eq, map_pow, homogeneous_approx_eq] at hk
    refine le_trans hLHS (le_of_eq_of_le ?_ hk)
    field_simp

  ·
    rw [not_lt, omega1_relation, Valuation.map_mul, map_pow, map_pow, one_le_inv_2] at p_j_eq_two_false
    have hp0 : 0 < N ^ 2 * (E * S.base_valuation (pairwise_wronskian D c 0 1)) := mul_pos hN2 (mul_pos h_trunc_error_bound perm_valuation_pair)
    have hmi : N ^ 2 * (E * S.base_valuation (pairwise_wronskian D c 0 1)) < S.base_valuation m ^ 2 := by
      by_contra h
      rw [not_lt] at h
      have : E * (N ^ 8 * N * S.base_valuation (pairwise_wronskian D c 0 1)) < E * (N ^ 8 * N * S.base_valuation (pairwise_wronskian D c 0 1)) := by
        calc E * (N ^ 8 * N * S.base_valuation (pairwise_wronskian D c 0 1)) ≤ μ ^ 7 * S.base_valuation m ^ 2 := p_j_eq_two_false
          _ ≤ μ ^ 7 * (N ^ 2 * (E * S.base_valuation (pairwise_wronskian D c 0 1))) := mul_le_mul' le_rfl h
          _ < N ^ 7 * (N ^ 2 * (E * S.base_valuation (pairwise_wronskian D c 0 1))) :=
              mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h_log_house_bound_12 zero_le (by norm_num)) hp0
          _ = E * (N ^ 8 * N * S.base_valuation (pairwise_wronskian D c 0 1)) := by
              simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      exact lt_irrefl _ this
    have h1 : S.base_valuation (c 3 ^ 2 * (pairwise_wronskian D c 0 2 * pairwise_wronskian D c 0 1)) < S.base_valuation (m ^ 2) := by
      rw [Valuation.map_mul, Valuation.map_mul, map_pow, map_pow, h3, kronecker_delta_eq_4]; exact hmi
    have c_lt_two_pow : S.base_valuation (c 2 * c 1 * pairwise_wronskian D c 0 2 * pairwise_wronskian D c 0 1) < S.base_valuation (m ^ 2) := by
      rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_pow, h_divisibility_3, one_le_inv_2, kronecker_delta_eq_4]
      refine lt_trans ?_ hmi
      calc N * μ * E * S.base_valuation (pairwise_wronskian D c 0 1) = (μ * N) * (E * S.base_valuation (pairwise_wronskian D c 0 1)) := by ac_rfl
        _ < (N * N) * (E * S.base_valuation (pairwise_wronskian D c 0 1)) :=
            mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h_log_house_bound_12 h_intro_14) (mul_pos h_trunc_error_bound perm_valuation_pair)
        _ = N ^ 2 * (E * S.base_valuation (pairwise_wronskian D c 0 1)) := by rw [pow_two]
    have hnum := Valuation.map_eq_of_sub_lt (S.w d) (x := m ^ 2)
      (y := m ^ 2 + c 2 * c 1 * pairwise_wronskian D c 0 2 * pairwise_wronskian D c 0 1)
      (by rw [add_sub_cancel_left]; exact valuation_order_respects_height S c_lt_two_pow d)
    have hk := h_val_nonneg_2 3
    rw [k_at_least_three, index3_formula, hm, Valuation.map_div, hnum, map_pow (S.w d) (c 3), homogeneous_approx_eq] at hk
    refine le_trans hLHS (le_trans ?_ hk)
    calc S.w d (pairwise_wronskian D c 0 1) / state_type_bounded_approximation_arrays ^ 2 * (S.w d (pairwise_wronskian D c 0 2) / state_type_bounded_approximation_arrays ^ 2) =
        state_type_bounded_approximation_arrays * (S.w d (c 3 ^ 2 * (pairwise_wronskian D c 0 2 * pairwise_wronskian D c 0 1)) / state_type_bounded_approximation_arrays ^ 7) := by
          rw [Valuation.map_mul, Valuation.map_mul, map_pow, homogeneous_approx_eq]
          field_simp
      _ ≤ state_type_bounded_approximation_arrays * (S.w d (m ^ 2) / state_type_bounded_approximation_arrays ^ 7) :=
          mul_le_mul' le_rfl (div_le_div_of_nonneg_right (valuation_order_respects_height S h1 d).le zero_le)

theorem involutive_valuation_component_multiplicative_laws {F : Type} (x : Fin 4 → F) : swap_last_two (swap_last_two x) = x := by
  funext i; fin_cases i <;> rfl

theorem negation_relation {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) :
    permuted_b a ζ (q.1, !q.2) = swap_last_two (permuted_b a ζ q) := by
  obtain ⟨i, b⟩ := q
  cases b <;> simp [permuted_b, conditional_swap, involutive_valuation_component_multiplicative_laws]

theorem bool_dichotomy {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool)
    (s : Bool) : permuted_b a ζ (q.1, s) = permuted_b a ζ q ∨ permuted_b a ζ (q.1, s) = swap_last_two (permuted_b a ζ q) := by
  by_cases h : s = q.2
  · left; rw [h]
  · right
    have e : s = !q.2 := by cases s <;> cases hq : q.2 <;> simp_all
    rw [e, negation_relation]

theorem fin4_shift_sup_invariant (f : Fin 4 → Γ) :
    (Finset.univ.sup fun k => f (k + 2)) = Finset.univ.sup f := by
  rw [fin_four_sup_equals_nested_max, fin_four_sup_equals_nested_max]
  exact max_comm _ _

theorem shift_by_involution {F : Type} (x : Fin 4 → F) (k : Fin 4) :
    four_permutations k (swap_last_two x) = four_permutations (k + 2) x := by
  fin_cases k <;> funext i <;> fin_cases i <;> rfl

theorem involution_invariant {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F) (x : Fin 4 → F) :
    sup_of_transformed_values D v δ (swap_last_two x) = sup_of_transformed_values D v δ x := by
  unfold sup_of_transformed_values
  simp only [shift_by_involution]
  exact fin4_shift_sup_invariant (fun k => Le_one_valuation_le_one D v δ (four_permutations k x))

theorem shift_by_two_valuation_component_multiplicative_laws {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (x : Fin 4 → F) (k : Fin 4) :
    scaled_cross_difference D δ (swap_last_two x) k = scaled_cross_difference D δ x (k + 2) := by
  unfold scaled_cross_difference
  congr 1
  fin_cases k <;>
    simp [three_by_three_determinant_minor, Matrix.det_fin_three, swap_last_two, Fin.succAbove, Fin.lt_def] <;> ring

theorem invariant_under_shift_valuation_component_multiplicative_laws {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (x : Fin 4 → F) :
    def_valuation_family_main_theorem_8 D w δ (swap_last_two x) = def_valuation_family_main_theorem_8 D w δ x := by
  have e : extended_model D w δ (swap_last_two x) = fun k => extended_model D w δ x (k + 2) := by
    funext k
    simp only [extended_model, shift_by_two_valuation_component_multiplicative_laws, norm_invariant_under_valuation_order_invariance_and_selection_2]
  rw [def_valuation_family_main_theorem_8, def_valuation_family_main_theorem_8, e, fin4_shift_sup_invariant]

theorem invariant_under_shift_with_eighth_power_condition {F : Type} [Field F] (w : Valuation F Γ) (x : Fin 4 → F)
    (heq : x 0 ^ 8 + x 3 ^ 8 = x 1 ^ 8 + x 2 ^ 8) : term_ajacic w (swap_last_two x) = term_ajacic w x := by
  have e : diff_eighth_powers (swap_last_two x) = diff_eighth_powers x := by
    simp only [diff_eighth_powers, swap_last_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (-1 : F) * heq
  rw [term_ajacic, term_ajacic, e, norm_invariant_under_valuation_order_invariance_and_selection_2]

theorem upper_bound_one {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F) :
    term_qmmesj v c ≤ 1 := by
  rcases eq_or_ne (norm_sup v c) 0 with h | h
  · rw [term_qmmesj, h, div_zero]; exact zero_le'
  · rw [term_qmmesj, div_le_one₀ (lt_of_le_of_ne zero_le' (Ne.symm h)), norm_sup, fin_four_sup_equals_nested_max]
    exact le_max_left _ _

theorem preserved_under_shift_valuation_component_multiplicative_laws {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hem : ¬ term_qmmesj w c < 1) (hR : def_valuation_family_main_theorem_9 D w δ c) :
    def_valuation_family_main_theorem_9 D w δ (swap_last_two c) := by
  rw [def_valuation_family_main_theorem_9, if_neg hem] at hR
  obtain ⟨norm_sup_smooth_eq, hnb, hnn, hjm⟩ := hR
  have kron_delta_eq_one : term_qmmesj w c = 1 := le_antisymm (upper_bound_one w c) (not_lt.mp hem)
  have hna : ¬ term_qmmesj w (swap_last_two c) < 1 := by rw [norm_sup_smooth_eq]; exact lt_irrefl 1
  rw [def_valuation_family_main_theorem_9, if_neg hna, involutive_valuation_component_multiplicative_laws, invariant_under_shift_with_eighth_power_condition w c heq,
    invariant_under_valuation_order_invariance_and_selection_2_2, invariant_under_valuation_order_invariance_and_selection_2, invariant_under_shift_valuation_component_multiplicative_laws]
  exact ⟨kron_delta_eq_one, hnb, hnn, hjm⟩

theorem fails_for_shifted_tuple {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (c : Fin 4 → F) (hc : sub_equiv_inductive D c)
    (hem : term_qmmesj S.base_valuation c < 1) (d : S.Dir) : ¬ def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (swap_last_two c) := by
  obtain ⟨h3, h_poly_expr⟩ := c3_valuation_equals_min S c hc hem
  have quadratic_form_real_part_nonnegativity : (0 : Γ) < norm_sup S.base_valuation c := by rw [← h3]; exact (Valuation.pos_iff _).mpr (hc.ne 3)
  have height_zero_one_bound : max (S.base_valuation (c 0)) (S.base_valuation (c 1)) < S.base_valuation (c 3) := by
    rw [h3]; exact (div_lt_one₀ quadratic_form_real_part_nonnegativity).mp hem
  have moller_character_formula := valuation_order_respects_height S (lt_of_le_of_lt (le_max_left _ _) height_zero_one_bound) d
  have moller_column_decomposition := valuation_order_respects_height S (lt_of_le_of_lt (le_max_right _ _) height_zero_one_bound) d
  have hnd : (0 : Γ) < norm_sup (S.w d) c := by
    rw [← h_poly_expr d]; exact (Valuation.pos_iff _).mpr (hc.ne 3)
  have h_def_lt_one : term_qmmesj (S.w d) c < 1 := by
    rw [term_qmmesj, div_lt_one₀ hnd, ← h_poly_expr d]; exact max_lt moller_character_formula moller_column_decomposition
  have h_smooth_not_lt_one : ¬ term_qmmesj (S.w d) (swap_last_two c) < 1 := by
    intro h
    rw [term_qmmesj, norm_invariant_under_valuation_order_invariance_and_selection_2, div_lt_one₀ hnd, ← h_poly_expr d] at h
    exact absurd h (not_lt.mpr (le_max_right (S.w d (c 2)) (S.w d (c 3))))
  intro hR
  rw [def_valuation_family_main_theorem_9, if_neg h_smooth_not_lt_one, involutive_valuation_component_multiplicative_laws] at hR
  rw [hR.1] at h_def_lt_one
  exact lt_irrefl _ h_def_lt_one

theorem times_bounded_by_max (hR : uniform_shift_bound_section_bundle_quotient) (hC : Choice) (hT : choice_nonvanishing) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a)
    (hB : height_bounded_by S a (algebraMap K F z) X)
    (h_det_norm_lower_bound : S.base_valuation 2 * X < case_split_companion_value D S.base_valuation S.δ0 a (algebraMap K F z)) (q : Fin 3 × Bool)
    (hq : def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q))
    (h_intro_hypothesis : def_valuation_family_main_theorem_10 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q) ≤
      (S.base_valuation 2 * (term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) * pair_sup D S.base_valuation (permuted_b a (algebraMap K F z) q)) ^ 2) ^ 2)
    (lift_zeros_mod_nilpotent : case_split_companion_value D S.base_valuation S.δ0 a (algebraMap K F z) = cross_pair_norm D S.base_valuation (permuted_b a (algebraMap K F z) q) * pair_sup D S.base_valuation (permuted_b a (algebraMap K F z) q)) :
    ∀ d s, def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (q.1, s)) →
      ¬ def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (q.1, s)) ≤
        (S.w d 2 * (term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) (q.1, s)) * pair_sup D (S.w d) (permuted_b a (algebraMap K F z) (q.1, s))) ^ 2) ^ 2 →
      cross_pair_norm D (S.w d) (permuted_b a (algebraMap K F z) q) * pair_sup D (S.w d) (permuted_b a (algebraMap K F z) q) ≤
        max (sup_of_transformed_values D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (q.1, s))) (S.base_valuation 2 * X) := by
  intro d s h_has_fderiv_2 h_intro_43
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have quotient_group_bound := hC K F D S.base_valuation S.δ0 a _ S.small S.alpha_idempotent_on_projection hζ hs q
  have eval2_homogeneous_scaling_compatible_embedding_lifting : sub_equiv_inductive D (permuted_b a (algebraMap K F z) q) := quotient_group_bound.1
  have hA := valuation_sq_term_le_bound hC hT K F D S a z X hz hs hB q hq d s h_has_fderiv_2 h_intro_43
  have depth_bound_hypothesis := bool_dichotomy a (algebraMap K F z) q s
  have h_val_nonneg_2 : sup_of_transformed_values D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (q.1, s)) =
      sup_of_transformed_values D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q) := by
    rcases depth_bound_hypothesis with h | h
    · rw [h]
    · rw [h, involution_invariant]
  rw [h_val_nonneg_2]
  refine le_trans ?_ (le_max_left _ _)
  set c := permuted_b a (algebraMap K F z) q with h_c_def_4
  have h4 : S.base_valuation 4 = S.base_valuation 2 ^ 2 := by rw [← map_pow]; norm_num
  have h_kronecker_bound : S.base_valuation 4 * (term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c) ^ 2 < cross_pair_norm D S.base_valuation c * pair_sup D S.base_valuation c := by
    rw [← lift_zeros_mod_nilpotent, h4, pow_two, mul_assoc]
    exact lt_of_le_of_lt (mul_le_mul_right hA _) h_det_norm_lower_bound
  have quadratic_form_real_part_nonnegativity : norm_sup S.base_valuation c ≠ 0 := by
    rw [norm_sup, fin_four_sup_equals_nested_max]
    exact ne_of_gt (lt_of_lt_of_le ((Valuation.pos_iff _).mpr (eval2_homogeneous_scaling_compatible_embedding_lifting.ne 0))
      (le_trans (le_max_left _ _) (le_max_left _ _)))
  by_cases hem : term_qmmesj S.base_valuation c < 1
  · have hq' := hq
    rw [def_valuation_family_main_theorem_9, if_pos hem] at hq'
    obtain ⟨hpn, -⟩ := hq'
    have hsq : permuted_b a (algebraMap K F z) (q.1, s) = c := by
      rcases depth_bound_hypothesis with h | h
      · exact h
      · exact absurd (h ▸ h_has_fderiv_2) (fails_for_shifted_tuple S c eval2_homogeneous_scaling_compatible_embedding_lifting hem d)
    rw [hsq] at h_has_fderiv_2 h_intro_43
    have h_extra_21 : S.base_valuation (pairwise_wronskian D c 1 3) ≤ pair_sup D S.base_valuation c * norm_sup S.base_valuation c ^ 2 := by
      rw [pair_sup, div_mul_cancel₀ _ (pow_ne_zero 2 quadratic_form_real_part_nonnegativity)]
      exact Finset.le_sup (f := fun p : Fin 4 × Fin 4 => S.base_valuation (pairwise_wronskian D c p.1 p.2))
        (Finset.mem_univ (1, 3))
    rcases eq_or_lt_of_le h_extra_21 with h13 | h13
    · obtain ⟨hnb, h23, h_fst_sq_le_prod_sq, h_witness4⟩ :=
        valuation_conjunction_bound_case_alt hR K F D S.base_valuation S.δ0 S.small S.alpha_idempotent_on_projection c eval2_homogeneous_scaling_compatible_embedding_lifting hem hpn h_intro_hypothesis h_kronecker_bound h13
      exact derivation_bound_main_inequality S c eval2_homogeneous_scaling_compatible_embedding_lifting hem hpn hnb h23 ⟨h_fst_sq_le_prod_sq, h_witness4⟩ h_kronecker_bound d
    · exact derivation_bound_by_contradiction hR K F D S c eval2_homogeneous_scaling_compatible_embedding_lifting hem hq h_intro_hypothesis h_kronecker_bound h13 d h_has_fderiv_2 h_intro_43
  · have hq' := hq
    rw [def_valuation_family_main_theorem_9, if_neg hem] at hq'
    obtain ⟨norm_sup_smooth_eq, hnb, hnn, -⟩ := hq'
    have kron_delta_eq_one : term_qmmesj S.base_valuation c = 1 := le_antisymm (upper_bound_one _ _) (not_lt.mp hem)
    have h_main_apply : def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (swap_last_two c) := preserved_under_shift_valuation_component_multiplicative_laws D S.base_valuation S.δ0 c eval2_homogeneous_scaling_compatible_embedding_lifting.eq hem hq
    have norm_inv_two_rat_le_one : permuted_b a (algebraMap K F z) (q.1, !q.2) = swap_last_two c := negation_relation _ _ q
    have h_r_le_a_prime : def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) (q.1, !q.2)) := by rw [norm_inv_two_rat_le_one]; exact h_main_apply
    have hz2 := ((hC K F D S.base_valuation S.δ0 a _ S.small S.alpha_idempotent_on_projection hζ hs (q.1, !q.2)).2 h_r_le_a_prime).1
    have coordinate_satisfies_H := (quotient_group_bound.2 hq).1
    have z_decomposition : def_valuation_family_main_theorem_10 D S.base_valuation S.δ0 (swap_last_two c) = def_valuation_family_main_theorem_10 D S.base_valuation S.δ0 c := by
      rw [← norm_inv_two_rat_le_one, ← hz2, coordinate_satisfies_H]
    have valuation_bound_15 : def_valuation_family_main_theorem_10 D S.base_valuation S.δ0 c ≤ (S.base_valuation 2 * pair_sup D S.base_valuation c ^ 2) ^ 2 := by
      rw [kron_delta_eq_one, one_mul] at h_intro_hypothesis; exact h_intro_hypothesis
    have hmi := bound_pair hR K F D S.base_valuation S.δ0 S.small S.alpha_idempotent_on_projection c eval2_homogeneous_scaling_compatible_embedding_lifting kron_delta_eq_one norm_sup_smooth_eq hnb hnn valuation_bound_15
      (by rw [z_decomposition]; exact valuation_bound_15)
    have hE : 0 < pair_sup D S.base_valuation c := by
      rw [pair_sup]
      refine div_pos (lt_of_lt_of_le ((Valuation.pos_iff _).mpr (eval2_homogeneous_scaling_compatible_embedding_lifting.coprime_quadruple_derivative_nonzero 0 1 (by decide)))
        (Finset.le_sup (f := fun p : Fin 4 × Fin 4 => S.base_valuation (pairwise_wronskian D c p.1 p.2))
          (Finset.mem_univ (0, 1)))) (pow_pos (zero_lt_iff.mpr quadratic_form_real_part_nonnegativity) 2)
    have h2 : (0 : Γ) < S.base_valuation 2 := by
      have := char_zero_inherits (K := K) (F := F)
      exact (Valuation.pos_iff _).mpr two_ne_zero
    have hX : def_valuation_family_main_theorem_10 D S.base_valuation S.δ0 c ≤ X ^ 2 := by
      rw [← coordinate_satisfies_H]; exact hB.2.2.1
    have hlt := valuation_inequality_chain_valuation_order_invariance_and_selection D S.base_valuation S.δ0 c X kron_delta_eq_one hE h2 hX (lift_zeros_mod_nilpotent ▸ h_det_norm_lower_bound) h_intro_hypothesis
    rw [kron_delta_eq_one, one_mul] at h_kronecker_bound
    exact derivation_weight_product_bound S c eval2_homogeneous_scaling_compatible_embedding_lifting kron_delta_eq_one norm_sup_smooth_eq hnb hnn hlt hmi h_kronecker_bound d

end valuation_component_multiplicative_laws

theorem exists_g_k_with_valuation_bound (hR : uniform_shift_bound_section_bundle_quotient) (hC : Choice) (hT : choice_nonvanishing) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (hB : height_bounded_by S a (algebraMap K F z) X)
    (h_det_norm_lower_bound : S.base_valuation 2 * X < case_split_companion_value D S.base_valuation S.δ0 a (algebraMap K F z))
    (hmax : ∀ d, case_split_companion_value D (S.w d) (S.δ d) a (algebraMap K F z) ≤ case_split_companion_value D S.base_valuation S.δ0 a (algebraMap K F z))
    (q : Fin 3 × Bool) (hq : def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q))
    (h_intro_hypothesis : def_valuation_family_main_theorem_10 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q) ≤
      (S.base_valuation 2 * (term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) * pair_sup D S.base_valuation (permuted_b a (algebraMap K F z) q)) ^ 2) ^ 2)
    (lift_zeros_mod_nilpotent : case_split_companion_value D S.base_valuation S.δ0 a (algebraMap K F z) = cross_pair_norm D S.base_valuation (permuted_b a (algebraMap K F z) q) * pair_sup D S.base_valuation (permuted_b a (algebraMap K F z) q)) :
    ∃ (g : F) (k : ℕ), 0 < k ∧ S.base_valuation g * norm_sup S.base_valuation a ^ k = case_split_companion_value D S.base_valuation S.δ0 a (algebraMap K F z) ∧
      ∀ d, S.w d g * norm_sup (S.w d) a ^ k ≤ max (case_split_companion_value D (S.w d) (S.δ d) a (algebraMap K F z)) (S.base_valuation 2 * X) := by
  exact existence_good_element_power hC hT K F D S a z X hz hs hB h_det_norm_lower_bound q hq h_intro_hypothesis lift_zeros_mod_nilpotent
    (valuation_component_multiplicative_laws.times_bounded_by_max hR hC hT K F D S a z X hz hs hB h_det_norm_lower_bound q hq h_intro_hypothesis lift_zeros_mod_nilpotent)

def lex_real_int_zero_snd_add_hom : (ℝ ×ₗ ℤ) →+ (ℝ ×ₗ ℤ) where
  toFun x := toLex ((ofLex x).1, 0)
  map_zero' := rfl
  map_add' x y := by
    apply (toLex : ℝ × ℤ ≃ _).symm.injective
    simp

def gamma_map_zero_snd : Γ →*₀ Γ := WithZero.map' (AddMonoidHom.toMultiplicative lex_real_int_zero_snd_add_hom)

theorem gamma_snd_map_monotone : Monotone gamma_map_zero_snd := by
  intro x y h
  induction x using WithZero.recZeroCoe with
  | zero => simp
  | coe x =>
    induction y using WithZero.recZeroCoe with
    | zero => exact absurd h (by simp)
    | coe y =>
      simp only [gamma_map_zero_snd, WithZero.map'_coe, WithZero.coe_le_coe] at h ⊢
      rw [← Multiplicative.toAdd_le] at h ⊢
      show toLex ((ofLex (Multiplicative.toAdd x)).1, (0:ℤ)) ≤
        toLex ((ofLex (Multiplicative.toAdd y)).1, 0)
      rcases Prod.Lex.le_iff.mp h with h | ⟨h, _⟩
      · exact Prod.Lex.le_iff.mpr (Or.inl h)
      · exact Prod.Lex.le_iff.mpr (Or.inr ⟨h, le_rfl⟩)

theorem gamma_map_zero_snd_explicit_formula (x : Multiplicative (ℝ ×ₗ ℤ)) :
    gamma_map_zero_snd (x : Γ) = ((Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd x)).1,
      (0:ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl

theorem gamma_map_zero_snd_fixes_nonpositive {x : Γ} (h : valuation_int_part x = 0) : gamma_map_zero_snd x = x := by
  induction x using WithZero.recZeroCoe with
  | zero => simp
  | coe x =>
    rw [gamma_map_zero_snd_explicit_formula]
    simp only [valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at h
    have e : (ofLex (Multiplicative.toAdd x)) = ((ofLex (Multiplicative.toAdd x)).1, 0) :=
      Prod.ext rfl h
    exact congrArg (fun p => ((Multiplicative.ofAdd (toLex p) : Multiplicative (ℝ ×ₗ ℤ)) : Γ))
      e.symm

theorem gamma_map_zero_snd_respects {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : log_cubed_bound x = log_cubed_bound y) :
    gamma_map_zero_snd x = gamma_map_zero_snd y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [log_cubed_bound, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
  rw [gamma_map_zero_snd_explicit_formula, gamma_map_zero_snd_explicit_formula, h]

theorem gamma_map_zero_snd_agrees_across_directions {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (g : F) : gamma_map_zero_snd (S.w d g) = gamma_map_zero_snd (S.base_valuation g) := by
  by_cases hg : g = 0
  · simp [hg]
  · exact gamma_map_zero_snd_respects ((Valuation.ne_zero_iff _).mpr hg)
      ((Valuation.ne_zero_iff _).mpr hg) (S.size d g)

theorem map_gamma_zero_snd_eq {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) : S.base_valuation.map gamma_map_zero_snd gamma_snd_map_monotone = S.base_valuation :=
  Valuation.ext fun g => by rw [Valuation.map_apply]; exact gamma_map_zero_snd_fixes_nonpositive (S.valuation_int_zero g)

theorem derivation_dir_map_commute {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) : (S.w d).map gamma_map_zero_snd gamma_snd_map_monotone = S.base_valuation :=
  Valuation.ext fun g => by
    rw [Valuation.map_apply, gamma_map_zero_snd_agrees_across_directions]; exact gamma_map_zero_snd_fixes_nonpositive (S.valuation_int_zero g)

theorem valuation_map_apply {F : Type} [Field F] (v : Valuation F Γ) (g : F) :
    gamma_map_zero_snd (v g) = v.map gamma_map_zero_snd gamma_snd_map_monotone g := rfl

theorem norm_map_commute {F : Type} [Field F] (v : Valuation F Γ) (x : Fin 4 → F) :
    gamma_map_zero_snd (norm_sup v x) = norm_sup (v.map gamma_map_zero_snd gamma_snd_map_monotone) x := by
  unfold norm_sup
  rw [Finset.apply_sup_eq_sup_comp_of_linearOrder _ gamma_snd_map_monotone rfl]
  rfl

theorem map_commute_2 {F : Type} [Field F] (v : Valuation F Γ) (x : Fin 4 → F) :
    gamma_map_zero_snd (term_qmmesj v x) = term_qmmesj (v.map gamma_map_zero_snd gamma_snd_map_monotone) x := by
  unfold term_qmmesj
  rw [map_div₀, gamma_snd_map_monotone.map_max, norm_map_commute]
  rfl

theorem map_commute {F : Type} [Field F] (v : Valuation F Γ) (x : Fin 4 → F) :
    gamma_map_zero_snd (term_ajacic v x) = term_ajacic (v.map gamma_map_zero_snd gamma_snd_map_monotone) x := by
  unfold term_ajacic
  rw [map_div₀, map_pow, norm_map_commute]
  rfl

theorem map_commute_4 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (x : Fin 4 → F) :
    gamma_map_zero_snd (pair_sup D v x) = pair_sup D (v.map gamma_map_zero_snd gamma_snd_map_monotone) x := by
  unfold pair_sup
  rw [map_div₀, map_pow, norm_map_commute,
    Finset.apply_sup_eq_sup_comp_of_linearOrder _ gamma_snd_map_monotone rfl]
  rfl

theorem map_commute_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (x : Fin 4 → F) :
    gamma_map_zero_snd (cross_pair_norm D v x) = cross_pair_norm D (v.map gamma_map_zero_snd gamma_snd_map_monotone) x := by
  unfold cross_pair_norm
  rw [map_div₀, map_pow, gamma_snd_map_monotone.map_max, norm_map_commute]
  rfl

theorem fixed_under_map {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (x : Fin 4 → F)
    (boolean_component_weight : v.map gamma_map_zero_snd gamma_snd_map_monotone = v) :
    gamma_map_zero_snd (def_valuation_family_main_theorem_10 D v δ x) = def_valuation_family_main_theorem_10 D v δ x := by
  unfold def_valuation_family_main_theorem_10 term_hjnnub
  rw [gamma_snd_map_monotone.map_max, gamma_snd_map_monotone.map_max, apply_ite gamma_map_zero_snd, map_zero]
  simp only [map_pow, map_mul, map_div₀, gamma_snd_map_monotone.map_max, map_commute_3,
    map_commute, map_commute_4, map_commute_2, valuation_map_apply, boolean_component_weight]

theorem involutive_valuation_order_invariance_and_selection {F : Type} (x : Fin 4 → F) : swap_last_two (swap_last_two x) = x := by
  funext i; fin_cases i <;> rfl

theorem as_cyclic_shift {F : Type} (x : Fin 4 → F) : swap_last_two x = x ∘ ![2, 3, 0, 1] := by
  funext i; fin_cases i <;> rfl

theorem sup_shift_inequality {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (y : Fin 4 → F) :
    (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (pairwise_wronskian D (swap_last_two y) q.1 q.2)) ≤
      Finset.univ.sup fun q : Fin 4 × Fin 4 => v (pairwise_wronskian D y q.1 q.2) := by
  refine Finset.sup_le fun p _ => ?_
  rw [as_cyclic_shift]
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (pairwise_wronskian D y q.1 q.2))
    (Finset.mem_univ (![2, 3, 0, 1] p.1, ![2, 3, 0, 1] p.2))

theorem shift_invariant {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (x : Fin 4 → F) : pair_sup D v (swap_last_two x) = pair_sup D v x := by
  have hA : norm_sup v (swap_last_two x) = norm_sup v x := valuation_invariant_under_cyclic_permutation v x 2
  unfold pair_sup
  rw [hA]
  congr 1
  apply le_antisymm (sup_shift_inequality D v x)
  have h := sup_shift_inequality D v (swap_last_two x)
  rwa [involutive_valuation_order_invariance_and_selection] at h

theorem shift_invariant_valuation_order_invariance_and_selection {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F) (x : Fin 4 → F) :
    sup_of_transformed_values D v δ (swap_last_two x) = sup_of_transformed_values D v δ x := by
  have h0 : four_permutations 0 (swap_last_two x) = four_permutations 2 x := rfl
  have h1 : four_permutations 1 (swap_last_two x) = four_permutations 3 x := by funext i; fin_cases i <;> rfl
  have h2 : four_permutations 2 (swap_last_two x) = four_permutations 0 x := involutive_valuation_order_invariance_and_selection x
  have h3 : four_permutations 3 (swap_last_two x) = four_permutations 1 x := by funext i; fin_cases i <;> rfl
  unfold sup_of_transformed_values
  simp only [fin_four_sup_equals_nested_max, h0, h1, h2, h3]
  exact max_comm _ _

theorem norm_positive_nonzero_valuation_order_invariance_and_selection {F : Type} [Field F] (v : Valuation F Γ) (x : Fin 4 → F)
    (kernel_nonzero_3 : ∀ i, x i ≠ 0) : 0 < norm_sup v x :=
  lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr (kernel_nonzero_3 0)))
    (Finset.le_sup (f := fun i => v (x i)) (Finset.mem_univ 0))

theorem bounded_by_one_valuation_order_invariance_and_selection {F : Type} [Field F] (v : Valuation F Γ) (x : Fin 4 → F)
    (kernel_nonzero_3 : ∀ i, x i ≠ 0) : term_qmmesj v x ≤ 1 := by
  unfold term_qmmesj
  rw [div_le_one₀ (norm_positive_nonzero_valuation_order_invariance_and_selection v x kernel_nonzero_3)]
  exact max_le (Finset.le_sup (f := fun i => v (x i)) (Finset.mem_univ 0))
    (Finset.le_sup (f := fun i => v (x i)) (Finset.mem_univ 1))

theorem not_both_less_than_one {F : Type} [Field F] (v : Valuation F Γ) (x : Fin 4 → F)
    (kernel_nonzero_3 : ∀ i, x i ≠ 0) (h1 : term_qmmesj v x < 1) (h2 : term_qmmesj v (swap_last_two x) < 1) : False := by
  have hpos := norm_positive_nonzero_valuation_order_invariance_and_selection v x kernel_nonzero_3
  have hA : norm_sup v (swap_last_two x) = norm_sup v x := valuation_invariant_under_cyclic_permutation v x 2
  unfold term_qmmesj at h1 h2
  rw [div_lt_one₀ hpos] at h1
  rw [hA, div_lt_one₀ hpos] at h2
  have h4 : norm_sup v x = max (max (v (x 0)) (v (x 1))) (max (v (x 2)) (v (x 3))) := fin_four_sup_equals_nested_max
  have h2' : max (v (x 2)) (v (x 3)) < norm_sup v x := h2
  have h5 := max_lt h1 h2'
  rw [← h4] at h5
  exact lt_irrefl _ h5

theorem bool_case_eq_or_transformed {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool)
    (s : Bool) : permuted_b a ζ (q.1, s) = permuted_b a ζ q ∨ permuted_b a ζ (q.1, s) = swap_last_two (permuted_b a ζ q) := by
  obtain ⟨i, t⟩ := q
  cases s <;> cases t <;> simp [permuted_b, conditional_swap, involutive_valuation_order_invariance_and_selection]

theorem eq_for_index (hC : Choice) (hT : choice_nonvanishing) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D)
    (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (q : Fin 3 × Bool)
    (hq : def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q))
    (h_intro_hypothesis : ¬ def_valuation_family_main_theorem_10 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q) ≤
      (S.base_valuation 2 * (term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) *
        pair_sup D S.base_valuation (permuted_b a (algebraMap K F z) q)) ^ 2) ^ 2) (d : S.Dir) :
    case_split_companion_value D (S.w d) (S.δ d) a (algebraMap K F z) =
      sup_of_transformed_values D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_derivation_kernel : S.w d 2 < 1 := by
    by_contra h
    have h' := gamma_snd_map_monotone (not_lt.mp h)
    rw [map_one, gamma_map_zero_snd_agrees_across_directions, gamma_map_zero_snd_fixes_nonpositive (S.valuation_int_zero 2)] at h'
    exact absurd S.small (not_lt.mpr h')
  obtain ⟨eval2_homogeneous_scaling_compatible_embedding_lifting, valuation_compat_2⟩ := hC K F D S.base_valuation S.δ0 a _ S.small S.alpha_idempotent_on_projection hζ hs q
  obtain ⟨h_first_component_3, -, -⟩ := valuation_compat_2 hq
  obtain ⟨hx0, h_poly_ideal⟩ := hT K F D S a z 1 hz hs
  obtain ⟨hxd, hlg, weighted_monomial_function⟩ := h_poly_ideal d
  obtain ⟨s', hs'⟩ := weighted_monomial_function q.1 ⟨q.2, hq⟩
  obtain ⟨-, h_finrank_bound_2⟩ := hC K F D (S.w d) (S.δ d) a _ h_derivation_kernel (S.ap d) hζ hs (q.1, s')
  obtain ⟨witness_exists_2, h_witness_29, -⟩ := h_finrank_bound_2 hs'
  have depth_bound_hypothesis := bool_case_eq_or_transformed a (algebraMap K F z) q s'
  set c := permuted_b a (algebraMap K F z) q with hc
  set c' := permuted_b a (algebraMap K F z) (q.1, s') with hc'
  have hem : term_qmmesj S.base_valuation c' = term_qmmesj S.base_valuation c ∧ pair_sup D S.base_valuation c' = pair_sup D S.base_valuation c := by
    rcases depth_bound_hypothesis with h | h
    · rw [h]; exact ⟨rfl, rfl⟩
    · refine ⟨?_, by rw [h, shift_invariant]⟩
      have hA : ¬ term_qmmesj S.base_valuation c < 1 := by
        intro hlt
        have h_val_lt_one_6 : term_qmmesj (S.w d) c < 1 := by
          by_contra independent_on_Z
          have h' := gamma_snd_map_monotone (not_lt.mp independent_on_Z)
          rw [map_one, map_commute_2, derivation_dir_map_commute] at h'
          exact absurd hlt (not_lt.mpr h')
        have hna : ¬ term_qmmesj (S.w d) (swap_last_two c) < 1 := not_both_less_than_one (S.w d) c eval2_homogeneous_scaling_compatible_embedding_lifting.ne h_val_lt_one_6
        rw [h] at hs'
        unfold def_valuation_family_main_theorem_9 at hs'
        rw [if_neg hna, involutive_valuation_order_invariance_and_selection] at hs'
        exact absurd hs'.1 (ne_of_lt h_val_lt_one_6)
      have hq' := hq
      unfold def_valuation_family_main_theorem_9 at hq'
      rw [if_neg hA] at hq'
      rw [h, hq'.1]
      exact (le_antisymm (bounded_by_one_valuation_order_invariance_and_selection S.base_valuation c eval2_homogeneous_scaling_compatible_embedding_lifting.ne) (not_lt.mp hA)).symm
  have hnd : ¬ def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) c' ≤
      (S.w d 2 * (term_qmmesj (S.w d) c' * pair_sup D (S.w d) c') ^ 2) ^ 2 := by
    intro hle
    have hm := gamma_snd_map_monotone hle
    rw [← witness_exists_2, gamma_map_zero_snd_respects hxd hx0 hlg, h_first_component_3,
      fixed_under_map D S.base_valuation S.δ0 c (map_gamma_zero_snd_eq S)] at hm
    simp only [map_pow, map_mul, map_commute_2, map_commute_4, valuation_map_apply,
      derivation_dir_map_commute, hem.1, hem.2] at hm
    exact h_intro_hypothesis hm
  rw [h_witness_29, conditional_bound_or_sup, if_neg hnd]
  rcases depth_bound_hypothesis with h | h
  · rw [h]
  · rw [h, shift_invariant_valuation_order_invariance_and_selection]

theorem exists_g_k_valuation_bound (hC : Choice) (hT : choice_nonvanishing) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (q : Fin 3 × Bool)
    (hq : def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q))
    (h_intro_hypothesis : ¬ def_valuation_family_main_theorem_10 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q) ≤
      (S.base_valuation 2 * (term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) *
        pair_sup D S.base_valuation (permuted_b a (algebraMap K F z) q)) ^ 2) ^ 2)
    (lift_zeros_mod_nilpotent : case_split_companion_value D S.base_valuation S.δ0 a (algebraMap K F z) = sup_of_transformed_values D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q))
    (box_extension_bound : ∀ drop_first_var_aeval : Fin 4, sup_of_transformed_values D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q) =
      Le_one_valuation_le_one D S.base_valuation S.δ0 (four_permutations drop_first_var_aeval (permuted_b a (algebraMap K F z) q)) → ∀ d,
      S.base_valuation (select_derivation_by_valuation_comparison D S.base_valuation S.δ0 (four_permutations drop_first_var_aeval (permuted_b a (algebraMap K F z) q)) -
        select_derivation_by_valuation_comparison D (S.w d) (S.δ d) (four_permutations drop_first_var_aeval (permuted_b a (algebraMap K F z) q))) <
      S.base_valuation (select_derivation_by_valuation_comparison D S.base_valuation S.δ0 (four_permutations drop_first_var_aeval (permuted_b a (algebraMap K F z) q)))) :
    ∃ (g : F) (k : ℕ), 0 < k ∧ S.base_valuation g * norm_sup S.base_valuation a ^ k = case_split_companion_value D S.base_valuation S.δ0 a (algebraMap K F z) ∧
      ∀ d, S.w d g * norm_sup (S.w d) a ^ k ≤
        max (case_split_companion_value D (S.w d) (S.δ d) a (algebraMap K F z)) (S.base_valuation 2 * X) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨drop_first_var_aeval, transition_matrix_existence⟩ := exists_k_equiv_cyclic_shift D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q)
  refine ⟨select_derivation_by_valuation_comparison D S.base_valuation S.δ0 (four_permutations drop_first_var_aeval (permuted_b a (algebraMap K F z) q)), 1, one_pos, ?_, ?_⟩
  · rw [pow_one, lift_zeros_mod_nilpotent, transition_matrix_existence, valuation_factorization_via_selection, valuation_invariant_under_cyclic_permutation, valuation_invariant_under_specific_transform S.base_valuation a (zeta_valuation_trivial S.base_valuation hζ)]
    exact mul_comm _ _
  · refine le_of_tendsto_const S a (fun d => max (case_split_companion_value D (S.w d) (S.δ d) a (algebraMap K F z))
      (S.base_valuation 2 * X)) _ 1 fun d => ?_
    refine ⟨select_derivation_by_valuation_comparison D (S.w d) (S.δ d) (four_permutations drop_first_var_aeval (permuted_b a (algebraMap K F z) q)), ?_, box_extension_bound drop_first_var_aeval transition_matrix_existence d⟩
    have h1 := valuation_factorization_via_selection D (S.w d) (S.δ d) (four_permutations drop_first_var_aeval (permuted_b a (algebraMap K F z) q))
    rw [valuation_invariant_under_cyclic_permutation, valuation_invariant_under_specific_transform (S.w d) a (zeta_valuation_trivial (S.w d) hζ)] at h1
    rw [pow_one, mul_comm (S.w d _), ← h1, eq_for_index hC hT K F D S a z hz hs q hq h_intro_hypothesis d]
    exact le_trans (Finset.le_sup (f := fun k => Le_one_valuation_le_one D (S.w d) (S.δ d)
      (four_permutations k (permuted_b a (algebraMap K F z) q))) (Finset.mem_univ drop_first_var_aeval)) (le_max_left _ _)

theorem valuation_triangle_ineq_valuation_order_invariance_and_selection {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (b : Fin 4 → F) (d : S.Dir)
    (commutator_in_r : S.base_valuation (select_derivation_by_valuation_comparison D S.base_valuation S.δ0 b - select_derivation_by_valuation_comparison D (S.w d) S.δ0 b) < S.base_valuation (select_derivation_by_valuation_comparison D S.base_valuation S.δ0 b))
    (hdl : S.base_valuation (select_derivation_by_valuation_comparison D (S.w d) S.δ0 b - select_derivation_by_valuation_comparison D (S.w d) (S.δ d) b) <
      S.base_valuation (select_derivation_by_valuation_comparison D S.base_valuation S.δ0 b)) :
    S.base_valuation (select_derivation_by_valuation_comparison D S.base_valuation S.δ0 b - select_derivation_by_valuation_comparison D (S.w d) (S.δ d) b) < S.base_valuation (select_derivation_by_valuation_comparison D S.base_valuation S.δ0 b) := by
  have h := Valuation.map_add S.base_valuation (select_derivation_by_valuation_comparison D S.base_valuation S.δ0 b - select_derivation_by_valuation_comparison D (S.w d) S.δ0 b)
    (select_derivation_by_valuation_comparison D (S.w d) S.δ0 b - select_derivation_by_valuation_comparison D (S.w d) (S.δ d) b)
  rw [sub_add_sub_cancel] at h
  exact lt_of_le_of_lt h (max_lt commutator_in_r hdl)

def def_valuation_order_invariance_and_selection {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : F :=
  pairwise_wronskian D b 1 3 ^ 2 * (16 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) - b 2 ^ 7 * δ (b 2)) ^ 2 - diff_eighth_powers b * (b 0 ^ 8 - b 2 ^ 8)) / (b 0 ^ 7 * b 2 ^ 14) -
    8 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) - b 2 ^ 7 * δ (b 2)) * scaled_cross_difference D δ b 2 * pairwise_wronskian D b 1 3 / b 2 ^ 14

namespace valuation_descent_and_permutation_invariance

theorem sub_eq_x {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hD : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2)) :
    def_valuation_family_main_theorem_4 D δ b - def_valuation_family_main_theorem_5 D δ b = def_valuation_order_invariance_and_selection D δ b := by
  have h0 := hb 0
  have h2 := hb 2
  have h_div_ne_zero_2 : (0 : Fin 4).succAbove 0 = 1 := rfl
  have indicator_bounded : (0 : Fin 4).succAbove 1 = 2 := rfl
  have succ_above_zero_two : (0 : Fin 4).succAbove 2 = 3 := rfl
  have succ_above_eq : (2 : Fin 4).succAbove 0 = 0 := rfl
  have h_succ_above : (2 : Fin 4).succAbove 1 = 1 := rfl
  have h_succ_eq : (2 : Fin 4).succAbove 2 = 3 := rfl
  rw [← sub_eq_zero]
  have hk : def_valuation_family_main_theorem_4 D δ b - def_valuation_family_main_theorem_5 D δ b - def_valuation_order_invariance_and_selection D δ b =
      ((
        32 * b 0 ^ 8 * b 1 * D (b 1) * δ (b 3) ^ 2
        - 32 * b 0 ^ 8 * b 1 * D (b 3) * δ (b 1) * δ (b 3)
        + 16 * b 0 ^ 8 * b 3 * D (b 3) * δ (b 1) ^ 2
        - 16 * b 0 ^ 7 * b 1 ^ 2 * D (b 0) * δ (b 3) ^ 2
        + 32 * b 0 ^ 7 * b 1 * b 3 * D (b 0) * δ (b 1) * δ (b 3)
        - 16 * b 0 ^ 7 * b 3 ^ 2 * D (b 0) * δ (b 1) ^ 2 - 16 * b 1 ^ 9 * D (b 1) * δ (b 3) ^ 2
        + 32 * b 1 ^ 9 * D (b 3) * δ (b 1) * δ (b 3)
        - 32 * b 1 ^ 8 * b 3 * D (b 1) * δ (b 1) * δ (b 3)
        - 16 * b 1 ^ 8 * b 3 * D (b 3) * δ (b 1) ^ 2
        + 16 * b 1 ^ 7 * b 3 ^ 2 * D (b 1) * δ (b 1) ^ 2 + b 1 ^ 2 * b 2 ^ 8 * b 3 * D (b 3)
        - 16 * b 1 ^ 2 * b 2 ^ 7 * D (b 2) * δ (b 3) ^ 2
        + 32 * b 1 ^ 2 * b 2 ^ 7 * D (b 3) * δ (b 2) * δ (b 3)
        - 16 * b 1 ^ 2 * b 3 ^ 7 * D (b 3) * δ (b 3) ^ 2 - b 1 * b 2 ^ 8 * b 3 ^ 2 * D (b 1)
        - 32 * b 1 * b 2 ^ 7 * b 3 * D (b 1) * δ (b 2) * δ (b 3)
        + 32 * b 1 * b 2 ^ 7 * b 3 * D (b 2) * δ (b 1) * δ (b 3)
        - 32 * b 1 * b 2 ^ 7 * b 3 * D (b 3) * δ (b 1) * δ (b 2)
        + 32 * b 1 * b 3 ^ 8 * D (b 1) * δ (b 3) ^ 2
        - 32 * b 2 ^ 8 * b 3 * D (b 1) * δ (b 1) * δ (b 3)
        + 16 * b 2 ^ 8 * b 3 * D (b 3) * δ (b 1) ^ 2
        + 32 * b 2 ^ 7 * b 3 ^ 2 * D (b 1) * δ (b 1) * δ (b 2)
        - 16 * b 2 ^ 7 * b 3 ^ 2 * D (b 2) * δ (b 1) ^ 2
        ) * ((b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3)) -
          (b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2))) + (
        -16 * b 0 ^ 8 * D (b 1) ^ 2 * δ (b 3) ^ 2
        + 32 * b 0 ^ 8 * D (b 1) * D (b 3) * δ (b 1) * δ (b 3)
        - 16 * b 0 ^ 8 * D (b 3) ^ 2 * δ (b 1) ^ 2
        - 32 * b 0 ^ 7 * b 3 * D (b 0) * D (b 1) * δ (b 1) * δ (b 3)
        + 16 * b 0 ^ 7 * b 3 * D (b 0) * D (b 3) * δ (b 1) ^ 2
        + 16 * b 1 ^ 8 * D (b 1) ^ 2 * δ (b 3) ^ 2
        - 32 * b 1 ^ 8 * D (b 1) * D (b 3) * δ (b 1) * δ (b 3)
        + 16 * b 1 ^ 8 * D (b 3) ^ 2 * δ (b 1) ^ 2
        + 32 * b 1 ^ 7 * b 3 * D (b 1) ^ 2 * δ (b 1) * δ (b 3)
        - 16 * b 1 ^ 7 * b 3 * D (b 1) * D (b 3) * δ (b 1) ^ 2 - b 1 ^ 2 * b 2 ^ 8 * D (b 3) ^ 2
        + b 1 * b 2 ^ 8 * b 3 * D (b 1) * D (b 3)
        + 32 * b 1 * b 2 ^ 7 * D (b 1) * D (b 2) * δ (b 3) ^ 2
        - 32 * b 1 * b 2 ^ 7 * D (b 1) * D (b 3) * δ (b 2) * δ (b 3)
        - 32 * b 1 * b 2 ^ 7 * D (b 2) * D (b 3) * δ (b 1) * δ (b 3)
        + 32 * b 1 * b 2 ^ 7 * D (b 3) ^ 2 * δ (b 1) * δ (b 2)
        - 16 * b 2 ^ 8 * D (b 1) ^ 2 * δ (b 3) ^ 2
        + 32 * b 2 ^ 8 * D (b 1) * D (b 3) * δ (b 1) * δ (b 3)
        - 16 * b 2 ^ 8 * D (b 3) ^ 2 * δ (b 1) ^ 2
        + 32 * b 2 ^ 7 * b 3 * D (b 1) ^ 2 * δ (b 2) * δ (b 3)
        - 32 * b 2 ^ 7 * b 3 * D (b 1) * D (b 3) * δ (b 1) * δ (b 2)
        + 16 * b 2 ^ 7 * b 3 * D (b 2) * D (b 3) * δ (b 1) ^ 2
        - 16 * b 3 ^ 8 * D (b 1) ^ 2 * δ (b 3) ^ 2
        ) * ((b 0 ^ 8 + b 3 ^ 8) - (b 1 ^ 8 + b 2 ^ 8))) / (b 0 ^ 7 * b 2 ^ 14) := by
    simp only [def_valuation_family_main_theorem_4, def_valuation_family_main_theorem_5, def_valuation_order_invariance_and_selection, scaled_cross_difference, three_by_three_determinant_minor, pairwise_wronskian, diff_eighth_powers, Matrix.det_fin_three,
      Matrix.of_apply, Function.comp_apply, h_div_ne_zero_2, indicator_bounded, succ_above_zero_two, succ_above_eq, h_succ_above, h_succ_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp
    ring
  rw [hk, sub_eq_zero.mpr hD, sub_eq_zero.mpr heq]
  simp

theorem algebraic_identity_squares {F : Type} [Field F] (h2 : (2 : F) ≠ 0) (base_valuation period_matrix_col0 between_points_inequality weight_vector_root_height_bounds_3_3 : F)
    (heq : base_valuation ^ 2 + weight_vector_root_height_bounds_3_3 ^ 2 = period_matrix_col0 ^ 2 + between_points_inequality ^ 2) :
    (base_valuation + weight_vector_root_height_bounds_3_3 - period_matrix_col0 - between_points_inequality) ^ 2 / 2 = (base_valuation - period_matrix_col0) * (base_valuation - between_points_inequality) + (base_valuation + weight_vector_root_height_bounds_3_3 - period_matrix_col0 - between_points_inequality) * weight_vector_root_height_bounds_3_3 ∧
      ((base_valuation + weight_vector_root_height_bounds_3_3 - period_matrix_col0 - between_points_inequality) ^ 2 / 2) ^ 2 - (base_valuation ^ 2 - period_matrix_col0 ^ 2) * (base_valuation ^ 2 - between_points_inequality ^ 2) =
        2 * ((base_valuation + weight_vector_root_height_bounds_3_3 - period_matrix_col0 - between_points_inequality) ^ 2 / 2 * weight_vector_root_height_bounds_3_3 ^ 2 + (base_valuation - period_matrix_col0) * (base_valuation - between_points_inequality) *
          ((base_valuation + weight_vector_root_height_bounds_3_3 - period_matrix_col0 - between_points_inequality) * weight_vector_root_height_bounds_3_3 + base_valuation * ((base_valuation - period_matrix_col0) + (base_valuation - between_points_inequality)))) -
          4 * (base_valuation ^ 2 * ((base_valuation - period_matrix_col0) * (base_valuation - between_points_inequality))) := by
  have hsq : (base_valuation + weight_vector_root_height_bounds_3_3 - period_matrix_col0 - between_points_inequality) ^ 2 =
      2 * ((base_valuation - period_matrix_col0) * (base_valuation - between_points_inequality) + (base_valuation + weight_vector_root_height_bounds_3_3 - period_matrix_col0 - between_points_inequality) * weight_vector_root_height_bounds_3_3) := by
    linear_combination (-1 : F) * heq
  have h1 : (base_valuation + weight_vector_root_height_bounds_3_3 - period_matrix_col0 - between_points_inequality) ^ 2 / 2 = (base_valuation - period_matrix_col0) * (base_valuation - between_points_inequality) + (base_valuation + weight_vector_root_height_bounds_3_3 - period_matrix_col0 - between_points_inequality) * weight_vector_root_height_bounds_3_3 := by
    rw [hsq, mul_div_cancel_left₀ _ h2]
  refine ⟨h1, ?_⟩
  rw [h1]
  linear_combination (-(weight_vector_root_height_bounds_3_3 ^ 2)) * heq

theorem valuation_bound_sq_diff {F : Type} [Field F] (v : Valuation F Γ) (h2 : (2 : F) ≠ 0)
    (base_valuation period_matrix_col0 between_points_inequality weight_vector_root_height_bounds_3_3 : F) (Q : Γ) (h3 : v weight_vector_root_height_bounds_3_3 = Q)
    (heq : base_valuation ^ 2 + weight_vector_root_height_bounds_3_3 ^ 2 = period_matrix_col0 ^ 2 + between_points_inequality ^ 2) :
    v ((base_valuation + weight_vector_root_height_bounds_3_3 - period_matrix_col0 - between_points_inequality) ^ 2 / 2) ≤ max (v ((base_valuation - period_matrix_col0) * (base_valuation - between_points_inequality))) (v 2 * Q ^ 2) := by
  have fiber_product_construction := (algebraic_identity_squares h2 base_valuation period_matrix_col0 between_points_inequality weight_vector_root_height_bounds_3_3 heq).1
  have hy2 : v ((base_valuation + weight_vector_root_height_bounds_3_3 - period_matrix_col0 - between_points_inequality) ^ 2 / 2) * v 2 = v (base_valuation + weight_vector_root_height_bounds_3_3 - period_matrix_col0 - between_points_inequality) ^ 2 := by
    rw [← map_mul, ← map_pow, div_mul_cancel₀ _ h2]
  rcases le_or_gt (v ((base_valuation + weight_vector_root_height_bounds_3_3 - period_matrix_col0 - between_points_inequality) ^ 2 / 2)) (v ((base_valuation - period_matrix_col0) * (base_valuation - between_points_inequality))) with hc | hc
  · exact le_max_of_le_left hc
  · apply le_max_of_le_right
    have hle : v ((base_valuation + weight_vector_root_height_bounds_3_3 - period_matrix_col0 - between_points_inequality) ^ 2 / 2) ≤ v (base_valuation + weight_vector_root_height_bounds_3_3 - period_matrix_col0 - between_points_inequality) * Q := by
      have h := v.map_add ((base_valuation - period_matrix_col0) * (base_valuation - between_points_inequality)) ((base_valuation + weight_vector_root_height_bounds_3_3 - period_matrix_col0 - between_points_inequality) * weight_vector_root_height_bounds_3_3)
      rw [← fiber_product_construction, map_mul (v) (base_valuation + weight_vector_root_height_bounds_3_3 - period_matrix_col0 - between_points_inequality) weight_vector_root_height_bounds_3_3, h3] at h
      rcases le_max_iff.mp h with h | h
      · exact absurd h (not_le.mpr hc)
      · exact h
    have homogeneous_form_eval_diophantine_approximation_main_2 : v (base_valuation + weight_vector_root_height_bounds_3_3 - period_matrix_col0 - between_points_inequality) ≤ v 2 * Q := by
      rcases eq_or_ne (v (base_valuation + weight_vector_root_height_bounds_3_3 - period_matrix_col0 - between_points_inequality)) 0 with h_result_5 | h_result_5
      · rw [h_result_5]; exact zero_le
      · apply le_of_mul_le_mul_left _ (zero_lt_iff.mpr h_result_5)
        calc v (base_valuation + weight_vector_root_height_bounds_3_3 - period_matrix_col0 - between_points_inequality) * v (base_valuation + weight_vector_root_height_bounds_3_3 - period_matrix_col0 - between_points_inequality) = v (base_valuation + weight_vector_root_height_bounds_3_3 - period_matrix_col0 - between_points_inequality) ^ 2 :=
              (sq _).symm
          _ = v ((base_valuation + weight_vector_root_height_bounds_3_3 - period_matrix_col0 - between_points_inequality) ^ 2 / 2) * v 2 := hy2.symm
          _ ≤ v (base_valuation + weight_vector_root_height_bounds_3_3 - period_matrix_col0 - between_points_inequality) * Q * v 2 := mul_le_mul' hle le_rfl
          _ = v (base_valuation + weight_vector_root_height_bounds_3_3 - period_matrix_col0 - between_points_inequality) * (v 2 * Q) := by ac_rfl
    calc v ((base_valuation + weight_vector_root_height_bounds_3_3 - period_matrix_col0 - between_points_inequality) ^ 2 / 2) ≤ v (base_valuation + weight_vector_root_height_bounds_3_3 - period_matrix_col0 - between_points_inequality) * Q := hle
      _ ≤ v 2 * Q * Q := mul_le_mul' homogeneous_form_eval_diophantine_approximation_main_2 le_rfl
      _ = v 2 * Q ^ 2 := by rw [sq, mul_assoc]

theorem valuation_triangle_ineq_simple {F : Type} [Field F] (v : Valuation F Γ) (x y : F) (M : Γ)
    (h1 : v (x + y) ≤ M) (h2 : v y ≤ M) : v x ≤ M := by
  have h := v.map_sub_le h1 h2
  rwa [add_sub_cancel_right] at h

theorem valuation_bound_quadratic_expr {F : Type} [Field F] (v : Valuation F Γ) (g y e base_valuation weight_vector_root_height_bounds_3_3 P R : F)
    (N M : Γ) (height_eq_one_when_in_ring : v 2 ≤ 1) (h_pr_le_m : v (P * R) ≤ M) (h_tm_bound : v 2 * N ^ 8 ≤ M)
    (hg : v g ≤ v 2 * N ^ 8) (hy : v y ≤ M) (he : v e ≤ N ^ 4) (hw0 : v base_valuation = N ^ 4)
    (h_decomp_5 : v weight_vector_root_height_bounds_3_3 = N ^ 4) (hs : v (P + R) ≤ N ^ 4) :
    v (g ^ 2 - 2 * y * g + (2 * (y * weight_vector_root_height_bounds_3_3 ^ 2 + P * R * (e * weight_vector_root_height_bounds_3_3 + base_valuation * (P + R))) -
      4 * (base_valuation ^ 2 * (P * R)))) ≤ v 2 * (M * N ^ 8) := by
  have n_def_eq : (N ^ 4) ^ 2 = N ^ 8 := by rw [← pow_mul]
  have opaque_X_property_from_group_data : v (e * weight_vector_root_height_bounds_3_3 + base_valuation * (P + R)) ≤ N ^ 8 := by
    rw [← n_def_eq, sq]
    refine v.map_add_le ?_ ?_
    · rw [map_mul, h_decomp_5]; exact mul_le_mul' he le_rfl
    · rw [map_mul, hw0]; exact mul_le_mul' le_rfl hs
  have hS : v (y * weight_vector_root_height_bounds_3_3 ^ 2 + P * R * (e * weight_vector_root_height_bounds_3_3 + base_valuation * (P + R))) ≤ M * N ^ 8 := by
    refine v.map_add_le ?_ ?_
    · rw [map_mul, map_pow, h_decomp_5, n_def_eq]; exact mul_le_mul' hy le_rfl
    · rw [map_mul (v) (P * R)]; exact mul_le_mul' h_pr_le_m opaque_X_property_from_group_data
  have h4 : v (4 : F) ≤ v 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    calc v 2 * v 2 ≤ v 2 * 1 := mul_le_mul' le_rfl height_eq_one_when_in_ring
      _ = v 2 := mul_one _
  refine v.map_add_le (v.map_sub_le ?_ ?_) (v.map_sub_le ?_ ?_)
  · rw [map_pow, sq]
    calc v g * v g ≤ (v 2 * N ^ 8) * M := mul_le_mul' hg (hg.trans h_tm_bound)
      _ = v 2 * (M * N ^ 8) := by ac_rfl
  · rw [map_mul, map_mul]
    calc v 2 * v y * v g ≤ v 2 * M * (v 2 * N ^ 8) := mul_le_mul' (mul_le_mul' le_rfl hy) hg
      _ ≤ 1 * M * (v 2 * N ^ 8) := mul_le_mul' (mul_le_mul' height_eq_one_when_in_ring le_rfl) le_rfl
      _ = v 2 * (M * N ^ 8) := by rw [one_mul]; ac_rfl
  · rw [map_mul]; exact mul_le_mul' le_rfl hS
  · rw [map_mul, map_mul (v) (base_valuation ^ 2), map_pow, hw0, n_def_eq]
    calc v 4 * (N ^ 8 * v (P * R)) ≤ v 2 * (N ^ 8 * M) := mul_le_mul' h4 (mul_le_mul' le_rfl h_pr_le_m)
      _ = v 2 * (M * N ^ 8) := by ac_rfl

theorem valuation_bound_rational_expr {F : Type} [Field F] (v : Valuation F Γ) (p X H m c0 c2 gamma_matrix_symplectic_identities : F)
    (N E M : Γ) (hN : 0 < N) (hc0 : v c0 = N) (norm_inv_two_complex_le_one : v c2 = N) (hp : v p ≤ E * N ^ 2)
    (hm : v m ≤ E * N ^ 3) (hM : M ≤ max (v gamma_matrix_symplectic_identities / N ^ 8) (v 2) * N ^ 8)
    (hX : v X ≤ v 2 * (M * N ^ 8)) (hH : v (4 * H) ≤ M) :
    N * v (p ^ 2 * X / (c0 ^ 7 * c2 ^ 14) - 8 * H * m * p / c2 ^ 14) ≤
      v 2 * E ^ 2 * max (v gamma_matrix_symplectic_identities / N ^ 8) (v 2) := by
  have hA : N ^ 9 * v (p ^ 2 * X / (c0 ^ 7 * c2 ^ 14)) ≤ v 2 * E ^ 2 * M := by
    simp only [map_div₀, map_mul, map_pow, hc0, norm_inv_two_complex_le_one]
    rw [← mul_div_assoc, div_le_iff₀ (mul_pos (pow_pos hN 7) (pow_pos hN 14))]
    calc N ^ 9 * (v p ^ 2 * v X) = N ^ 9 * (v p * v p * v X) := by rw [sq]
      _ ≤ N ^ 9 * (E * N ^ 2 * (E * N ^ 2) * (v 2 * (M * N ^ 8))) :=
          mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' hp hp) hX)
      _ = v 2 * E ^ 2 * M * (N ^ 7 * N ^ 14) := by
          rw [sq E, show N ^ 7 * N ^ 14 = N ^ 9 * (N ^ 2 * (N ^ 2 * N ^ 8)) by
            simp only [← pow_add]]
          ac_rfl
  have z_sub_x_ne_zero : v (8 : F) * v H = v 2 * v (4 * H) := by
    rw [show (8 : F) = 2 * 4 by norm_num, map_mul, map_mul (v) 4 H, mul_assoc]
  have hB : N ^ 9 * v (8 * H * m * p / c2 ^ 14) ≤ v 2 * E ^ 2 * M := by
    simp only [map_div₀, map_mul, map_pow, norm_inv_two_complex_le_one]
    rw [← mul_div_assoc, div_le_iff₀ (pow_pos hN 14), z_sub_x_ne_zero]
    calc N ^ 9 * (v 2 * v (4 * H) * v m * v p) ≤ N ^ 9 * (v 2 * M * (E * N ^ 3) * (E * N ^ 2)) :=
          mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hH) hm) hp)
      _ = v 2 * E ^ 2 * M * N ^ 14 := by
          rw [show N ^ 14 = N ^ 9 * (N ^ 3 * N ^ 2) by rw [← pow_add, ← pow_add], sq E]
          ac_rfl
  have hR : v 2 * E ^ 2 * M ≤ v 2 * E ^ 2 * max (v gamma_matrix_symplectic_identities / N ^ 8) (v 2) * N ^ 8 := by
    rw [mul_assoc (v 2 * E ^ 2)]
    exact mul_le_mul' le_rfl hM
  have n_def_eq : 0 < N ^ 8 := pow_pos hN 8
  have key : N ^ 9 * v (p ^ 2 * X / (c0 ^ 7 * c2 ^ 14) - 8 * H * m * p / c2 ^ 14) ≤
      v 2 * E ^ 2 * M := by
    refine (mul_le_mul' le_rfl (Valuation.map_sub _ _ _)).trans ?_
    rcases le_total (v (p ^ 2 * X / (c0 ^ 7 * c2 ^ 14))) (v (8 * H * m * p / c2 ^ 14)) with h | h
    · rw [max_eq_right h]; exact hB
    · rw [max_eq_left h]; exact hA
  apply le_of_mul_le_mul_left _ n_def_eq
  rw [← mul_assoc, ← pow_succ, mul_comm (N ^ 8)]
  exact key.trans hR


theorem valuation_bound_valuation_descent_and_permutation_invariance {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (h2 : (2 : F) ≠ 0) (hb : ∀ i, b i ≠ 0)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (cubic_diophantine_bound_for_helper_fn : ∀ i, v (b i) = norm_sup v b)
    (hrel : v (4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) - b 2 ^ 7 * δ (b 2)) + (b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ^ 2 / 2) ≤ v 2 * norm_sup v b ^ 8)
    (hjm : def_valuation_family_main_theorem_8 D v δ b ≤ pair_sup D v b) :
    norm_sup v b * v (def_valuation_order_invariance_and_selection D δ b) ≤
      v 2 * pair_sup D v b ^ 2 * max (v ((b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4)) / norm_sup v b ^ 8) (v 2) := by
  have valuation_bound_submodule_2 : 0 < norm_sup v b := by
    rw [← cubic_diophantine_bound_for_helper_fn 0]; exact zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr (hb 0))
  have height_eq_one_when_in_ring : v (2 : F) ≤ 1 := by
    have h := v.map_add (1 : F) 1
    rwa [one_add_one_eq_two, map_one, max_self] at h
  have hw : ∀ i, v (b i ^ 4) = norm_sup v b ^ 4 := fun i => by rw [map_pow, cubic_diophantine_bound_for_helper_fn]
  have h_sum_zero_2 : (b 0 ^ 4) ^ 2 + (b 3 ^ 4) ^ 2 = (b 1 ^ 4) ^ 2 + (b 2 ^ 4) ^ 2 := by
    simp only [← pow_mul]; exact heq
  have n_def_eq : (norm_sup v b ^ 4) ^ 2 = norm_sup v b ^ 8 := by rw [← pow_mul]
  have hy := valuation_bound_sq_diff v h2 _ _ _ _ _ (hw 3) h_sum_zero_2
  rw [n_def_eq] at hy
  have fiber_product_construction := (algebraic_identity_squares h2 _ _ _ _ h_sum_zero_2).2
  have h_valuation_bound_24 : v (b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ≤ norm_sup v b ^ 4 :=
    v.map_sub_le (v.map_sub_le (v.map_add_le (hw 0).le (hw 3).le) (hw 1).le) (hw 2).le
  have hs : v ((b 0 ^ 4 - b 1 ^ 4) + (b 0 ^ 4 - b 2 ^ 4)) ≤ norm_sup v b ^ 4 :=
    v.map_add_le (v.map_sub_le (hw 0).le (hw 1).le) (v.map_sub_le (hw 0).le (hw 2).le)
  have intertwining_structured_decomposition_partition_3 : v (pairwise_wronskian D b 1 3) ≤ pair_sup D v b * norm_sup v b ^ 2 := by
    unfold pair_sup
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 valuation_bound_submodule_2.ne')]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (pairwise_wronskian D b q.1 q.2))
      (Finset.mem_univ (1, 3))
  have hmi : v (scaled_cross_difference D δ b 2) ≤ pair_sup D v b * norm_sup v b ^ 3 := by
    have h := (Finset.le_sup (f := extended_model D v δ b) (Finset.mem_univ 2)).trans hjm
    unfold extended_model at h
    rwa [div_le_iff₀ (pow_pos valuation_bound_submodule_2 3)] at h
  have hbe : diff_eighth_powers b * (b 0 ^ 8 - b 2 ^ 8) =
      ((b 0 ^ 4) ^ 2 - (b 1 ^ 4) ^ 2) * ((b 0 ^ 4) ^ 2 - (b 2 ^ 4) ^ 2) := by
    unfold diff_eighth_powers; ring
  have hsplit : ∀ H y X : F,
      16 * H ^ 2 - X = (4 * H + y) ^ 2 - 2 * y * (4 * H + y) + (y ^ 2 - X) :=
    fun H y X => by ring
  have hH := valuation_triangle_ineq_simple v _ _ _ (hrel.trans (le_max_right _ _)) hy
  have hM : max (v ((b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4))) (v 2 * norm_sup v b ^ 8) ≤
      max (v ((b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4)) / norm_sup v b ^ 8) (v 2) * norm_sup v b ^ 8 := by
    refine max_le ?_ (mul_le_mul' (le_max_right _ _) le_rfl)
    rw [← div_le_iff₀ (pow_pos valuation_bound_submodule_2 8)]
    exact le_max_left _ _
  rw [def_valuation_order_invariance_and_selection, hbe, hsplit _ ((b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ^ 2 / 2), fiber_product_construction]
  exact valuation_bound_rational_expr v _ _ _ _ _ _ _ _ _ _ valuation_bound_submodule_2 (cubic_diophantine_bound_for_helper_fn 0) (cubic_diophantine_bound_for_helper_fn 2) intertwining_structured_decomposition_partition_3 hmi hM
    (valuation_bound_quadratic_expr v _ _ _ _ _ _ _ _ _ height_eq_one_when_in_ring (le_max_left _ _) (le_max_right _ _) hrel hy h_valuation_bound_24
      (hw 0) (hw 3) hs) hH

theorem valuation_ineq_max_ratio {F : Type} [Field F] (v : Valuation F Γ) (x y : F) (M E : Γ)
    (hM : M ≠ 0) (hy : v y = M) :
    (E * max (v (x - y) / M) (v 2)) ^ 2 ≤
      max (E ^ 2 * (v (x ^ 2 - y ^ 2) / M ^ 2) ^ 2 / max (v (x ^ 2 - y ^ 2) / M ^ 2) (v 4))
        ((v 2 * E) ^ 2) := by
  by_cases hp : v (x - y) / M ≤ v 2
  · rw [max_eq_right hp, mul_comm E]
    exact le_max_right _ _
  · rw [not_le] at hp
    have hp0 : v (x - y) / M ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hp)
    have hxy : v (x - y) = v (x - y) / M * M := by rw [div_mul_cancel₀ _ hM]
    have h_two_y_is_unit : v (2 * y) < v (x - y) := by
      rw [map_mul, hy, hxy]
      exact mul_lt_mul_of_pos_right hp (zero_lt_iff.mpr hM)
    have hsum : v (x + y) = v (x - y) := by
      have e : x + y = (x - y) + 2 * y := by ring
      rw [e]
      exact Valuation.map_add_eq_of_lt_left v h_two_y_is_unit
    have hsq : v (x ^ 2 - y ^ 2) / M ^ 2 = (v (x - y) / M) ^ 2 := by
      have e : x ^ 2 - y ^ 2 = (x - y) * (x + y) := by ring
      rw [e, map_mul, hsum, ← pow_two, div_pow]
    have h_four_le_v : v 4 ≤ (v (x - y) / M) ^ 2 := by
      rw [show (4 : F) = 2 ^ 2 by norm_num, map_pow]
      exact pow_le_pow_left' hp.le 2
    rw [hsq, max_eq_left h_four_le_v, max_eq_left hp.le, mul_div_assoc, sq ((v (x - y) / M) ^ 2),
      mul_div_cancel_right₀ _ (pow_ne_zero 2 hp0), mul_pow]
    exact le_max_left _ _

theorem valuation_bound_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (c : Fin 4 → F) (hc : ∀ i, c i ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (cubic_diophantine_bound_for_helper_fn : ∀ i, v (c i) = norm_sup v c) :
    (pair_sup D v c ^ 2 * max (v (c 0 ^ 4 - c 1 ^ 4) / norm_sup v c ^ 4) (v 2)) ^ 2 ≤
              max (term_hjnnub D v c) ((v 2 * pair_sup D v c ^ 2) ^ 2) ∧
      (pair_sup D v c ^ 2 * max (v (c 2 ^ 4 - c 3 ^ 4) / norm_sup v c ^ 4) (v 2)) ^ 2 ≤
        max (term_hjnnub D v c) ((v 2 * pair_sup D v c ^ 2) ^ 2) := by
  have hN : norm_sup v c ≠ 0 := by
    rw [← cubic_diophantine_bound_for_helper_fn 0]
    exact (Valuation.ne_zero_iff v).mpr (hc 0)
  have hem : term_qmmesj v c = 1 := by
    unfold term_qmmesj
    rw [cubic_diophantine_bound_for_helper_fn 0, cubic_diophantine_bound_for_helper_fn 1, max_self, div_self hN]
  have hpos : term_hjnnub D v c = (pair_sup D v c ^ 2) ^ 2 * (v (diff_eighth_powers c) / (norm_sup v c ^ 4) ^ 2) ^ 2 /
      max (v (diff_eighth_powers c) / (norm_sup v c ^ 4) ^ 2) (v 4) := by
    unfold term_hjnnub term_ajacic
    rw [hem, ← pow_mul, ← pow_mul]
    simp only [one_pow, one_mul, mul_one]
  have hx : ∀ i, v (c i ^ 4) = norm_sup v c ^ 4 := fun i => by rw [map_pow, cubic_diophantine_bound_for_helper_fn]
  have e1 : (c 0 ^ 4) ^ 2 - (c 1 ^ 4) ^ 2 = diff_eighth_powers c := by
    unfold diff_eighth_powers
    ring
  have e2 : (c 2 ^ 4) ^ 2 - (c 3 ^ 4) ^ 2 = diff_eighth_powers c := by
    unfold diff_eighth_powers
    linear_combination -heq
  rw [hpos]
  constructor
  · have h := valuation_ineq_max_ratio v (c 0 ^ 4) (c 1 ^ 4) (norm_sup v c ^ 4) (pair_sup D v c ^ 2)
      (pow_ne_zero 4 hN) (hx 1)
    rwa [e1] at h
  · have h := valuation_ineq_max_ratio v (c 2 ^ 4) (c 3 ^ 4) (norm_sup v c ^ 4) (pair_sup D v c ^ 2)
      (pow_ne_zero 4 hN) (hx 3)
    rwa [e2] at h

theorem finset_sup_perm_invariant_valuation_descent_and_permutation_invariance {ι : Type} [Fintype ι] (f : ι → Γ) (σ : Equiv.Perm ι) :
    (Finset.univ.sup fun i => f (σ i)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => f (σ i)) (Finset.mem_univ (σ.symm i))
    simpa using h

theorem valuation_perm {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (a c : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (k : Fin 4) : v (three_by_three_determinant_minor D (a ∘ σ) (c ∘ σ) k) = v (three_by_three_determinant_minor D a c (σ k)) := by
  have kernel_nonzero_3 : ∀ i : Fin 3, σ (k.succAbove i) ≠ σ k := fun i h =>
    Fin.succAbove_ne k i (σ.injective h)
  choose τ hτ using fun i => Fin.exists_succAbove_eq (kernel_nonzero_3 i)
  have hinj : Function.Injective τ := by
    intro i j h
    have h' := congrArg (σ k).succAbove h
    rw [hτ, hτ] at h'
    exact Fin.succAbove_right_injective (σ.injective h')
  let perm_from_tau : Equiv.Perm (Fin 3) := Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hinj)
  have hm : (Matrix.of fun (i j : Fin 3) => ![(a ∘ σ) (k.succAbove i),
        D ((a ∘ σ) (k.succAbove i)), (c ∘ σ) (k.succAbove i)] j) =
      (Matrix.of fun (i j : Fin 3) => ![a ((σ k).succAbove i), D (a ((σ k).succAbove i)),
        c ((σ k).succAbove i)] j).submatrix perm_from_tau id := by
    ext i j
    simp [perm_from_tau, hτ]
  unfold three_by_three_determinant_minor
  rw [hm, Matrix.det_permute, map_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign perm_from_tau) with h | h <;> simp [h]

theorem valuation_deriv_invariant_under_perm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    norm_sup v (b ∘ σ) = norm_sup v b ∧ pair_sup D v (b ∘ σ) = pair_sup D v b ∧ def_valuation_family_main_theorem_8 D v δ (b ∘ σ) = def_valuation_family_main_theorem_8 D v δ b := by
  have hA : norm_sup v (b ∘ σ) = norm_sup v b := finset_sup_perm_invariant_valuation_descent_and_permutation_invariance (fun i => v (b i)) σ
  refine ⟨hA, ?_, ?_⟩
  · unfold pair_sup
    rw [hA]
    congr 1
    exact finset_sup_perm_invariant_valuation_descent_and_permutation_invariance (fun q : Fin 4 × Fin 4 => v (pairwise_wronskian D b q.1 q.2)) (σ.prodCongr σ)
  · have h : ∀ k, extended_model D v δ (b ∘ σ) k = extended_model D v δ b (σ k) := by
      intro k
      simp only [extended_model, hA]
      congr 1
      show v (4 * three_by_three_determinant_minor D (b ∘ σ) ((δ ∘ b) ∘ σ) k) = v (4 * three_by_three_determinant_minor D b (δ ∘ b) (σ k))
      rw [map_mul, map_mul, valuation_perm]
    unfold def_valuation_family_main_theorem_8
    rw [show extended_model D v δ (b ∘ σ) = fun k => extended_model D v δ b (σ k) from funext h]
    exact finset_sup_perm_invariant_valuation_descent_and_permutation_invariance _ σ

theorem equal_valuation_from_eighth_power_diff_valuation_descent_and_permutation_invariance {F : Type} [Field F] (v : Valuation F Γ) (x y : F) (N : Γ)
    (hm : max (v x) (v y) = N) (hs : v (x ^ 8 - y ^ 8) < N ^ 8) : v x = N ∧ v y = N := by
  have key : ∀ x y : F, max (v x) (v y) = N → v (x ^ 8 - y ^ 8) < N ^ 8 → v x = N := by
    intro x y hm hs
    by_contra kernel_nonzero_3
    have hlt : v x < N := lt_of_le_of_ne (hm ▸ le_max_left _ _) kernel_nonzero_3
    have h_10 : v y = N := by
      rcases max_choice (v x) (v y) with h | h
      · rw [h] at hm; exact absurd hm (ne_of_lt hlt)
      · rw [h] at hm; exact hm
    have z_sub_x_ne_zero : v (x ^ 8) < v (y ^ 8) := by
      rw [map_pow, map_pow, h_10]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right v z_sub_x_ne_zero, map_pow, h_10] at hs
    exact lt_irrefl _ hs
  refine ⟨key x y hm hs, key y x (by rw [max_comm]; exact hm) ?_⟩
  rw [Valuation.map_sub_swap]; exact hs

theorem all_valuations_equal_min_under_conditions {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (hc : ∀ i, c i ≠ 0) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (h1 : term_qmmesj v c = 1)
    (h2 : term_qmmesj v (swap_last_two c) = 1) (hnb : term_ajacic v c < 1) : ∀ i, v (c i) = norm_sup v c := by
  have hpos := norm_positive_nonzero_valuation_order_invariance_and_selection v c hc
  have hA : norm_sup v (swap_last_two c) = norm_sup v c := valuation_invariant_under_cyclic_permutation v c 2
  unfold term_qmmesj at h1 h2
  unfold term_ajacic diff_eighth_powers at hnb
  rw [div_eq_one_iff_eq hpos.ne'] at h1
  rw [hA, div_eq_one_iff_eq hpos.ne'] at h2
  change max (v (c 2)) (v (c 3)) = norm_sup v c at h2
  rw [div_lt_one₀ (pow_pos hpos 8)] at hnb
  have hb : c 0 ^ 8 - c 1 ^ 8 = c 2 ^ 8 - c 3 ^ 8 := by linear_combination heq
  obtain ⟨e0, e1⟩ := equal_valuation_from_eighth_power_diff_valuation_descent_and_permutation_invariance v (c 0) (c 1) _ h1 hnb
  obtain ⟨e2, ratio_bilinear_derivation_difference⟩ := equal_valuation_from_eighth_power_diff_valuation_descent_and_permutation_invariance v (c 2) (c 3) _ h2 (hb ▸ hnb)
  intro i; fin_cases i
  · exact e0
  · exact e1
  · exact e2
  · exact ratio_bilinear_derivation_difference

theorem perm_realizes_index_map {F : Type} (c : Fin 4 → F) (k : Fin 4) :
    ∃ σ : Equiv.Perm (Fin 4), four_permutations k c = c ∘ σ := by
  fin_cases k
  · exact ⟨1, rfl⟩
  · exact ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by funext i; fin_cases i <;> rfl⟩
  · exact ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by funext i; fin_cases i <;> rfl⟩
  · exact ⟨Equiv.swap 0 3 * Equiv.swap 1 2, by funext i; fin_cases i <;> rfl⟩

theorem perm_preserves_eighth_power_sum_valuation_descent_and_permutation_invariance {F : Type} [Field F] (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (k : Fin 4) :
    four_permutations k c 0 ^ 8 + four_permutations k c 3 ^ 8 = four_permutations k c 1 ^ 8 + four_permutations k c 2 ^ 8 := by
  fin_cases k
  · exact heq
  · change c 1 ^ 8 + c 2 ^ 8 = c 0 ^ 8 + c 3 ^ 8; exact heq.symm
  · change c 2 ^ 8 + c 1 ^ 8 = c 3 ^ 8 + c 0 ^ 8; linear_combination -heq
  · change c 3 ^ 8 + c 0 ^ 8 = c 2 ^ 8 + c 1 ^ 8; linear_combination heq

theorem valuation_fourth_power_diff_alternative {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F) (k : Fin 4) :
    v (four_permutations k c 0 ^ 4 - four_permutations k c 1 ^ 4) = v (c 0 ^ 4 - c 1 ^ 4) ∨
      v (four_permutations k c 0 ^ 4 - four_permutations k c 1 ^ 4) = v (c 2 ^ 4 - c 3 ^ 4) := by
  fin_cases k
  · exact Or.inl rfl
  · exact Or.inl (Valuation.map_sub_swap v (c 1 ^ 4) (c 0 ^ 4))
  · exact Or.inr rfl
  · exact Or.inr (Valuation.map_sub_swap v (c 3 ^ 4) (c 2 ^ 4))

theorem perm_preserves_valuation_deriv_bounds {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (hc : ∀ i, c i ≠ 0) (cubic_diophantine_bound_for_helper_fn : ∀ i, v (c i) = norm_sup v c) (hjm : def_valuation_family_main_theorem_8 D v δ c < pair_sup D v c) :
    (∀ i, (c ∘ σ) i ≠ 0) ∧ (∀ i, v ((c ∘ σ) i) = norm_sup v (c ∘ σ)) ∧
      def_valuation_family_main_theorem_8 D v δ (c ∘ σ) ≤ pair_sup D v (c ∘ σ) ∧ norm_sup v (c ∘ σ) = norm_sup v c ∧ pair_sup D v (c ∘ σ) = pair_sup D v c := by
  obtain ⟨h1, h2, h3⟩ := valuation_deriv_invariant_under_perm D v δ c σ
  exact ⟨fun i => hc (σ i), fun i => by rw [h1]; exact cubic_diophantine_bound_for_helper_fn (σ i), by rw [h3, h2]; exact hjm.le,
    h1, h2⟩

theorem swap_middle_indices_invariance {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : def_valuation_family_main_theorem_4 D δ ![b 0, b 2, b 1, b 3] = def_valuation_family_main_theorem_4 D δ b := by
  simp [def_valuation_family_main_theorem_4, scaled_cross_difference, three_by_three_determinant_minor, pairwise_wronskian, Matrix.det_fin_three, Fin.succAbove]
  ring

theorem product_valuation_bound_valuation_descent_and_permutation_invariance {F : Type} [Field F] (v : Valuation F Γ) (b c : Fin 4 → F)
    (N E Y : Γ) (hN : 0 < N) (corollary_Q : v (b 0) = N) (hb2 : v (b 2) = N)
    (hP : v (b 0 ^ 4 - b 1 ^ 4) = v (c 0 ^ 4 - c 1 ^ 4) ∨
      v (b 0 ^ 4 - b 1 ^ 4) = v (c 2 ^ 4 - c 3 ^ 4))
    (spectrum_map_comp : (E ^ 2 * max (v (c 0 ^ 4 - c 1 ^ 4) / N ^ 4) (v 2)) ^ 2 ≤ Y ^ 2)
    (implication_chain : (E ^ 2 * max (v (c 2 ^ 4 - c 3 ^ 4) / N ^ 4) (v 2)) ^ 2 ≤ Y ^ 2) :
    E ^ 2 * max (v ((b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4)) / N ^ 8) (v 2) ≤ Y := by
  have hR : v (b 0 ^ 4 - b 2 ^ 4) ≤ N ^ 4 :=
    (Valuation.map_sub v _ _).trans (by rw [map_pow, map_pow, corollary_Q, hb2, max_self])
  have fraction_surj : v ((b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4)) / N ^ 8 ≤
      v (b 0 ^ 4 - b 1 ^ 4) / N ^ 4 := by
    rw [map_mul, show N ^ 8 = N ^ 4 * N ^ 4 by rw [← pow_add], mul_div_mul_comm]
    exact mul_le_of_le_one_right' ((div_le_one₀ (pow_pos hN 4)).mpr hR)
  have hsq : (E ^ 2 * max (v (b 0 ^ 4 - b 1 ^ 4) / N ^ 4) (v 2)) ^ 2 ≤ Y ^ 2 := by
    rcases hP with h | h
    · rw [h]; exact spectrum_map_comp
    · rw [h]; exact implication_chain
  have hle : E ^ 2 * max (v (b 0 ^ 4 - b 1 ^ 4) / N ^ 4) (v 2) ≤ Y := by
    by_contra hlt
    exact absurd hsq (not_le.mpr (pow_lt_pow_left₀ (not_le.mp hlt) zero_le (by norm_num)))
  exact le_trans (mul_le_mul_right (max_le (le_max_of_le_left fraction_surj) (le_max_right _ _)) _) hle

theorem strict_valuation_inequality_under_conditions (hR : uniform_shift_bound_section_bundle_quotient) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F)
    (val_int_zero : v 2 < 1) (hap : approximation_sequence 2 v δ) (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (cubic_diophantine_bound_for_helper_fn : ∀ i, v (b i) = norm_sup v b)
    (hjm : def_valuation_family_main_theorem_8 D v δ b ≤ pair_sup D v b) (Y : Γ)
    (hY : pair_sup D v b ^ 2 * max (v ((b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4)) / norm_sup v b ^ 8) (v 2) ≤ Y)
    (h_det_norm_lower_bound : v 2 * Y < norm_sup v b * v (def_valuation_family_main_theorem_4 D δ b)) :
    v (def_valuation_family_main_theorem_4 D δ b - def_valuation_family_main_theorem_5 D δ b) < v (def_valuation_family_main_theorem_4 D δ b) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hD : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
    have h := congrArg D heq
    simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h
    have z_sub_x_ne_zero : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ z_sub_x_ne_zero
    norm_num at h
    linear_combination h
  have hrel := (hR K F v δ val_int_zero hap).1 b heq
  have hA := sub_eq_x D δ b hb heq hD
  have hB := valuation_bound_valuation_descent_and_permutation_invariance D v δ b h2 hb heq cubic_diophantine_bound_for_helper_fn hrel hjm
  rw [hA]
  by_contra independent_on_Z
  have h1 : norm_sup v b * v (def_valuation_family_main_theorem_4 D δ b) ≤ norm_sup v b * v (def_valuation_order_invariance_and_selection D δ b) :=
    mul_le_mul_right (not_lt.mp independent_on_Z) _
  have h3 : v 2 * pair_sup D v b ^ 2 *
      max (v ((b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4)) / norm_sup v b ^ 8) (v 2) ≤ v 2 * Y := by
    rw [mul_assoc]; exact mul_le_mul_right hY _
  exact lt_irrefl _ (lt_of_lt_of_le h_det_norm_lower_bound (h1.trans (hB.trans h3)))

theorem valuation_drop_nonunit_case (hR : uniform_shift_bound_section_bundle_quotient) (hC : Choice) (hT : choice_nonvanishing) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (hB : height_bounded_by S a (algebraMap K F z) X)
    (h_det_norm_lower_bound : S.base_valuation 2 * X < case_split_companion_value D S.base_valuation S.δ0 a (algebraMap K F z))
    (hmax : ∀ d, case_split_companion_value D (S.w d) (S.δ d) a (algebraMap K F z) ≤ case_split_companion_value D S.base_valuation S.δ0 a (algebraMap K F z))
    (q : Fin 3 × Bool) (hq : def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q))
    (h_intro_hypothesis : ¬ def_valuation_family_main_theorem_10 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q) ≤
      (S.base_valuation 2 * (term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) * pair_sup D S.base_valuation (permuted_b a (algebraMap K F z) q)) ^ 2) ^ 2)
    (lift_zeros_mod_nilpotent : case_split_companion_value D S.base_valuation S.δ0 a (algebraMap K F z) = sup_of_transformed_values D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q))
    (drop_first_var_aeval : Fin 4) (transition_matrix_existence : sup_of_transformed_values D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q) =
      Le_one_valuation_le_one D S.base_valuation S.δ0 (four_permutations drop_first_var_aeval (permuted_b a (algebraMap K F z) q))) (d : S.Dir)
    (hem : ¬ term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1) :
    S.base_valuation (select_derivation_by_valuation_comparison D S.base_valuation S.δ0 (four_permutations drop_first_var_aeval (permuted_b a (algebraMap K F z) q)) - select_derivation_by_valuation_comparison D (S.w d) S.δ0 (four_permutations drop_first_var_aeval (permuted_b a (algebraMap K F z) q))) <
      S.base_valuation (select_derivation_by_valuation_comparison D S.base_valuation S.δ0 (four_permutations drop_first_var_aeval (permuted_b a (algebraMap K F z) q))) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨eval2_homogeneous_scaling_compatible_embedding_lifting, valuation_compat_2⟩ := hC K F D S.base_valuation S.δ0 a _ S.small S.alpha_idempotent_on_projection hζ hs q
  obtain ⟨hxi, -, -⟩ := valuation_compat_2 hq
  set c := permuted_b a (algebraMap K F z) q with hc
  have kron_delta_eq_one : term_qmmesj S.base_valuation c = 1 := le_antisymm (bounded_by_one_valuation_order_invariance_and_selection S.base_valuation c eval2_homogeneous_scaling_compatible_embedding_lifting.ne) (not_lt.mp hem)
  have hq' := hq
  unfold def_valuation_family_main_theorem_9 at hq'
  rw [if_neg hem] at hq'
  obtain ⟨norm_sup_smooth_eq, hnb, -, hjm⟩ := hq'
  have cubic_diophantine_bound_for_helper_fn := all_valuations_equal_min_under_conditions S.base_valuation c eval2_homogeneous_scaling_compatible_embedding_lifting.ne eval2_homogeneous_scaling_compatible_embedding_lifting.eq kron_delta_eq_one norm_sup_smooth_eq hnb
  have hN := norm_positive_nonzero_valuation_order_invariance_and_selection S.base_valuation c eval2_homogeneous_scaling_compatible_embedding_lifting.ne
  have h_valuation_le_x_sq : def_valuation_family_main_theorem_10 D S.base_valuation S.δ0 c ≤ X ^ 2 := by rw [← hxi]; exact hB.2.2.1
  have h_pow_pos : term_hjnnub D S.base_valuation c ≤ X ^ 2 :=
    le_trans (by unfold def_valuation_family_main_theorem_10; exact le_max_of_le_left (le_max_right _ _)) h_valuation_le_x_sq
  have factorial_smul_divided_power : (S.base_valuation 2 * pair_sup D S.base_valuation c ^ 2) ^ 2 ≤ X ^ 2 := by
    have h := not_le.mp h_intro_hypothesis
    rw [kron_delta_eq_one, one_mul] at h
    exact h.le.trans h_valuation_le_x_sq
  obtain ⟨spectrum_map_comp, implication_chain⟩ := valuation_bound_2 D S.base_valuation c eval2_homogeneous_scaling_compatible_embedding_lifting.ne eval2_homogeneous_scaling_compatible_embedding_lifting.eq cubic_diophantine_bound_for_helper_fn
  have h_one_le_c := spectrum_map_comp.trans (max_le h_pow_pos factorial_smul_divided_power)
  have r_mul_height_bound := implication_chain.trans (max_le h_pow_pos factorial_smul_divided_power)
  have h_perm_invariance := perm_preserves_eighth_power_sum_valuation_descent_and_permutation_invariance c eval2_homogeneous_scaling_compatible_embedding_lifting.eq drop_first_var_aeval
  have hPb := valuation_fourth_power_diff_alternative S.base_valuation c drop_first_var_aeval
  obtain ⟨σ, hσ⟩ := perm_realizes_index_map c drop_first_var_aeval
  generalize b_def_3 : four_permutations drop_first_var_aeval c = b at transition_matrix_existence h_perm_invariance hPb hσ ⊢
  subst hσ
  obtain ⟨hb, hball, valuation_deriv_bound, h_b_le_n, valuation_deriv_bound_2⟩ := perm_preserves_valuation_deriv_bounds D S.base_valuation S.δ0 c σ eval2_homogeneous_scaling_compatible_embedding_lifting.ne cubic_diophantine_bound_for_helper_fn hjm
  have log_height_nonneg_2 := product_valuation_bound_valuation_descent_and_permutation_invariance S.base_valuation (c ∘ σ) c (norm_sup S.base_valuation c) (pair_sup D S.base_valuation c) X hN
    ((hball 0).trans h_b_le_n) ((hball 2).trans h_b_le_n) hPb h_one_le_c r_mul_height_bound
  have hY := log_height_nonneg_2
  rw [← h_b_le_n, ← valuation_deriv_bound_2] at hY
  have hF0 : select_derivation_by_valuation_comparison D S.base_valuation S.δ0 (c ∘ σ) = def_valuation_family_main_theorem_4 D S.δ0 (c ∘ σ) := by
    unfold select_derivation_by_valuation_comparison; rw [if_pos (hball 0)]
  have h_cell_property : S.base_valuation 2 * X < norm_sup S.base_valuation (c ∘ σ) * S.base_valuation (def_valuation_family_main_theorem_4 D S.δ0 (c ∘ σ)) := by
    rw [← hF0, ← valuation_factorization_via_selection, ← transition_matrix_existence, ← lift_zeros_mod_nilpotent]; exact h_det_norm_lower_bound
  have v_le_bound_expr := strict_valuation_inequality_under_conditions hR K F D S.base_valuation S.δ0 S.small S.alpha_idempotent_on_projection (c ∘ σ) hb h_perm_invariance hball valuation_deriv_bound X
    hY h_cell_property
  rw [hF0]
  unfold select_derivation_by_valuation_comparison
  split_ifs with h1 h2
  · rw [sub_self, map_zero]
    exact zero_lt_iff.mpr fun h0 => by rw [h0, mul_zero] at h_cell_property; exact not_lt_zero' h_cell_property
  · exact v_le_bound_expr
  · have hb' : (![(c ∘ σ) 0, (c ∘ σ) 2, (c ∘ σ) 1, (c ∘ σ) 3] : Fin 4 → F) =
        c ∘ ⇑((Equiv.swap 1 2).trans σ) := by
      funext i; fin_cases i <;> rfl
    obtain ⟨hb2, h_bound_1, h_bound_2, h_fourth_component, last_component_2⟩ :=
      perm_preserves_valuation_deriv_bounds D S.base_valuation S.δ0 c ((Equiv.swap 1 2).trans σ) eval2_homogeneous_scaling_compatible_embedding_lifting.ne cubic_diophantine_bound_for_helper_fn hjm
    rw [← swap_middle_indices_invariance D S.δ0 (c ∘ σ), hb']
    refine strict_valuation_inequality_under_conditions hR K F D S.base_valuation S.δ0 S.small S.alpha_idempotent_on_projection _ hb2 ?_ h_bound_1 h_bound_2 X ?_ ?_
    · rw [← hb']
      change (c ∘ σ) 0 ^ 8 + (c ∘ σ) 3 ^ 8 = (c ∘ σ) 2 ^ 8 + (c ∘ σ) 1 ^ 8
      rw [h_perm_invariance, add_comm]
    · rw [last_component_2, h_fourth_component, ← hb']
      change pair_sup D S.base_valuation c ^ 2 * max (S.base_valuation (((c ∘ σ) 0 ^ 4 - (c ∘ σ) 2 ^ 4) *
        ((c ∘ σ) 0 ^ 4 - (c ∘ σ) 1 ^ 4)) / norm_sup S.base_valuation c ^ 8) (S.base_valuation 2) ≤ X
      rw [mul_comm ((c ∘ σ) 0 ^ 4 - (c ∘ σ) 2 ^ 4)]
      exact log_height_nonneg_2
    · rw [h_fourth_component, ← h_b_le_n, ← hb', swap_middle_indices_invariance]
      exact h_cell_property

theorem equal_valuation_from_max_inequality {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (h : max (v (c 0)) (v (c 1)) < max (v (c 2)) (v (c 3))) : v (c 2) = v (c 3) := by
  have hd : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * heq
  have hs : v (c 0 ^ 8 - c 1 ^ 8) < max (v (c 2)) (v (c 3)) ^ 8 := by
    refine Valuation.map_sub_lt v ?_ ?_
    · rw [map_pow]
      exact pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_left _ _) h) zero_le (by norm_num)
    · rw [map_pow]
      exact pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_right _ _) h) zero_le (by norm_num)
  rcases lt_trichotomy (v (c 2)) (v (c 3)) with hlt | he | hgt
  · have z_sub_x_ne_zero : v (c 2 ^ 8) < v (c 3 ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    have boolean_component_weight := Valuation.map_sub_eq_of_lt_right v z_sub_x_ne_zero
    rw [hd, map_pow] at boolean_component_weight
    rw [max_eq_right (le_of_lt hlt), ← boolean_component_weight] at hs
    exact absurd hs (lt_irrefl _)
  · exact he
  · have z_sub_x_ne_zero : v (c 3 ^ 8) < v (c 2 ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hgt zero_le (by norm_num)
    have boolean_component_weight := Valuation.map_sub_eq_of_lt_left v z_sub_x_ne_zero
    rw [hd, map_pow] at boolean_component_weight
    rw [max_eq_left (le_of_lt hgt), ← boolean_component_weight] at hs
    exact absurd hs (lt_irrefl _)

theorem valuation_pattern_from_max_inequality {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (h : max (v (c 0)) (v (c 1)) < max (v (c 2)) (v (c 3))) :
    v (c 0) < norm_sup v c ∧ v (c 1) < norm_sup v c ∧ v (c 2) = norm_sup v c ∧ v (c 3) = norm_sup v c := by
  have h23 := equal_valuation_from_max_inequality v c heq h
  have h4 : norm_sup v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := fin_four_sup_equals_nested_max
  rw [max_eq_right (le_of_lt h), ← h23, max_self] at h4
  rw [← h23, max_self] at h
  refine ⟨?_, ?_, h4.symm, by rw [← h23, h4]⟩
  · rw [h4]; exact lt_of_le_of_lt (le_max_left _ _) h
  · rw [h4]; exact lt_of_le_of_lt (le_max_right _ _) h

theorem valuation_independence_under_pattern {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v v' : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (boolean_component_weight : v (c 0) < norm_sup v c ∧ v (c 1) < norm_sup v c ∧ v (c 2) = norm_sup v c ∧ v (c 3) = norm_sup v c)
    (hv' : v' (c 0) < norm_sup v' c ∧ v' (c 1) < norm_sup v' c ∧ v' (c 2) = norm_sup v' c ∧ v' (c 3) = norm_sup v' c)
    (k : Fin 4) : select_derivation_by_valuation_comparison D v' δ (four_permutations k c) = select_derivation_by_valuation_comparison D v δ (four_permutations k c) := by
  obtain ⟨h0, h1, h2, h3⟩ := boolean_component_weight
  obtain ⟨k_nonneg, h_coeff_eq_9, h2', h_g3_fixed⟩ := hv'
  unfold select_derivation_by_valuation_comparison
  rw [valuation_invariant_under_cyclic_permutation, valuation_invariant_under_cyclic_permutation]
  fin_cases k <;>
    simp [four_permutations, swap_last_two, h2, h3, h2', h_g3_fixed, ne_of_lt h0, ne_of_lt h1, ne_of_lt k_nonneg, ne_of_lt h_coeff_eq_9]

theorem valuation_drop_unit_case (hR : uniform_shift_bound_section_bundle_quotient) (hC : Choice) (hT : choice_nonvanishing) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (hB : height_bounded_by S a (algebraMap K F z) X)
    (h_det_norm_lower_bound : S.base_valuation 2 * X < case_split_companion_value D S.base_valuation S.δ0 a (algebraMap K F z))
    (hmax : ∀ d, case_split_companion_value D (S.w d) (S.δ d) a (algebraMap K F z) ≤ case_split_companion_value D S.base_valuation S.δ0 a (algebraMap K F z))
    (q : Fin 3 × Bool) (hq : def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q))
    (h_intro_hypothesis : ¬ def_valuation_family_main_theorem_10 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q) ≤
      (S.base_valuation 2 * (term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) * pair_sup D S.base_valuation (permuted_b a (algebraMap K F z) q)) ^ 2) ^ 2)
    (lift_zeros_mod_nilpotent : case_split_companion_value D S.base_valuation S.δ0 a (algebraMap K F z) = sup_of_transformed_values D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q))
    (drop_first_var_aeval : Fin 4) (transition_matrix_existence : sup_of_transformed_values D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q) =
      Le_one_valuation_le_one D S.base_valuation S.δ0 (four_permutations drop_first_var_aeval (permuted_b a (algebraMap K F z) q))) (d : S.Dir)
    (hem : term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1) :
    S.base_valuation (select_derivation_by_valuation_comparison D S.base_valuation S.δ0 (four_permutations drop_first_var_aeval (permuted_b a (algebraMap K F z) q)) - select_derivation_by_valuation_comparison D (S.w d) S.δ0 (four_permutations drop_first_var_aeval (permuted_b a (algebraMap K F z) q))) <
      S.base_valuation (select_derivation_by_valuation_comparison D S.base_valuation S.δ0 (four_permutations drop_first_var_aeval (permuted_b a (algebraMap K F z) q))) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨eval2_homogeneous_scaling_compatible_embedding_lifting, -⟩ := hC K F D S.base_valuation S.δ0 a _ S.small S.alpha_idempotent_on_projection hζ hs q
  set c := permuted_b a (algebraMap K F z) q with hc
  have hpos := norm_positive_nonzero_valuation_order_invariance_and_selection S.base_valuation c eval2_homogeneous_scaling_compatible_embedding_lifting.ne
  have hm : max (S.base_valuation (c 0)) (S.base_valuation (c 1)) < norm_sup S.base_valuation c := by
    unfold term_qmmesj at hem
    rwa [div_lt_one₀ hpos] at hem
  have h4 : norm_sup S.base_valuation c = max (max (S.base_valuation (c 0)) (S.base_valuation (c 1))) (max (S.base_valuation (c 2)) (S.base_valuation (c 3))) :=
    fin_four_sup_equals_nested_max
  have hm0 : max (S.base_valuation (c 0)) (S.base_valuation (c 1)) < max (S.base_valuation (c 2)) (S.base_valuation (c 3)) := by
    rw [h4] at hm
    rcases lt_max_iff.mp hm with h | h
    · exact absurd h (lt_irrefl _)
    · exact h
  have hs0 := valuation_pattern_from_max_inequality S.base_valuation c eval2_homogeneous_scaling_compatible_embedding_lifting.eq hm0
  have h0 := hs0.1
  have h1 := hs0.2.1
  have h2 := hs0.2.2.1
  have h_half_dim : max (S.w d (c 0)) (S.w d (c 1)) < max (S.w d (c 2)) (S.w d (c 3)) := by
    refine lt_of_lt_of_le (max_lt ?_ ?_) (le_max_left _ _)
    · exact valuation_order_respects_height S (by rw [h2]; exact h0) d
    · exact valuation_order_respects_height S (by rw [h2]; exact h1) d
  rw [valuation_independence_under_pattern D S.base_valuation (S.w d) S.δ0 c hs0 (valuation_pattern_from_max_inequality (S.w d) c eval2_homogeneous_scaling_compatible_embedding_lifting.eq h_half_dim) drop_first_var_aeval,
    sub_self, map_zero]
  have hn := valuation_factorization_via_selection D S.base_valuation S.δ0 (four_permutations drop_first_var_aeval c)
  rw [← transition_matrix_existence, ← lift_zeros_mod_nilpotent] at hn
  have hp : 0 < case_split_companion_value D S.base_valuation S.δ0 a (algebraMap K F z) := lt_of_le_of_lt zero_le h_det_norm_lower_bound
  rw [hn] at hp
  refine zero_lt_iff.mpr fun k_nonneg => ?_
  rw [k_nonneg, mul_zero] at hp
  exact lt_irrefl _ hp

theorem first_valuation_equals_max {F : Type} [Field F] (v : Valuation F Γ) (N : Γ) (g h : F)
    (hmax : max (v g) (v h) = N) (hd : v (g ^ 8 - h ^ 8) < N ^ 8) : v g = N := by
  have hg : v g ≤ N := hmax ▸ le_max_left _ _
  by_contra kernel_nonzero_3
  have hlt : v g < N := lt_of_le_of_ne hg kernel_nonzero_3
  have hhN : v h = N := by
    rcases le_total (v g) (v h) with h1 | h1
    · rwa [max_eq_right h1] at hmax
    · rw [max_eq_left h1] at hmax; exact absurd hmax (ne_of_lt hlt)
  have z_sub_x_ne_zero : v (g ^ 8) < N ^ 8 := by
    rw [map_pow]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
  have e : h ^ 8 = g ^ 8 - (g ^ 8 - h ^ 8) := by ring
  have hs := Valuation.map_sub v (g ^ 8) (g ^ 8 - h ^ 8)
  rw [← e, map_pow, hhN] at hs
  exact lt_irrefl _ (lt_of_le_of_lt hs (max_lt z_sub_x_ne_zero hd))

theorem valuation_eighth_power_max {F : Type} [Field F] (v : Valuation F Γ) (N : Γ) (g h : F)
    (hmax : max (v g) (v h) = N) (hd : v (g ^ 8 - h ^ 8) < N ^ 8) : v g = N ∧ v h = N :=
  ⟨first_valuation_equals_max v N g h hmax hd,
    first_valuation_equals_max v N h g (by rw [max_comm]; exact hmax)
      (by rw [Valuation.map_sub_swap]; exact hd)⟩

theorem equal_valuation_from_sum_eighth_powers {F : Type} [Field F] (v : Valuation F Γ) (x : Fin 4 → F)
    (heq : x 0 ^ 8 + x 3 ^ 8 = x 1 ^ 8 + x 2 ^ 8) (hN : norm_sup v x ≠ 0) (h1 : term_qmmesj v x = 1)
    (h2 : term_qmmesj v (swap_last_two x) = 1) (hnb : term_ajacic v x < 1) : ∀ i, v (x i) = norm_sup v x := by
  have hA : norm_sup v (swap_last_two x) = norm_sup v x := valuation_invariant_under_cyclic_permutation v x 2
  unfold term_qmmesj at h1 h2
  rw [hA] at h2
  rw [div_eq_one_iff_eq hN] at h1 h2
  have h2' : max (v (x 2)) (v (x 3)) = norm_sup v x := h2
  unfold term_ajacic at hnb
  rw [div_lt_one₀ (pow_pos (zero_lt_iff.mpr hN) 8)] at hnb
  have modular_difference_expression_derivative : v (x 2 ^ 8 - x 3 ^ 8) < norm_sup v x ^ 8 := by
    have e : x 2 ^ 8 - x 3 ^ 8 = diff_eighth_powers x := by unfold diff_eighth_powers; linear_combination (-1 : F) * heq
    rw [e]; exact hnb
  obtain ⟨a0, a1⟩ := valuation_eighth_power_max v _ _ _ h1 hnb
  obtain ⟨a2, a3⟩ := valuation_eighth_power_max v _ _ _ h2' modular_difference_expression_derivative
  intro i
  fin_cases i
  · exact a0
  · exact a1
  · exact a2
  · exact a3

theorem perm_exists_reindex {F : Type} (c : Fin 4 → F) (k : Fin 4) :
    ∃ σ : Equiv.Perm (Fin 4), four_permutations k c = c ∘ σ := by
  fin_cases k
  · exact ⟨1, rfl⟩
  · exact ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by funext i; fin_cases i <;> rfl⟩
  · exact ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by funext i; fin_cases i <;> rfl⟩
  · exact ⟨Equiv.swap 0 3 * Equiv.swap 1 2, by funext i; fin_cases i <;> rfl⟩

theorem derivation_squared_difference_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ δ' : F → F) (φ : F) (x : Fin 4 → F)
    (hφ : ∀ i, v (δ' (x i) - δ (x i) - φ * D (x i)) ≤ v 2 * v (x i))
    (hN : norm_sup v x ≠ 0) (h2 : v 2 ≤ 1) (hjm : def_valuation_family_main_theorem_8 D v δ x ≤ pair_sup D v x) (k : Fin 4) :
    v (scaled_cross_difference D δ x k ^ 2 - scaled_cross_difference D δ' x k ^ 2) ≤ v 8 * pair_sup D v x ^ 2 * norm_sup v x ^ 6 := by
  have hB := valuation_difference_bound_valuation_order_invariance_and_selection D v δ δ' φ x hφ k
  have z_sub_x_ne_zero : v 8 ≤ 1 := by
    rw [show (8 : F) = 2 ^ 3 by norm_num, map_pow]; exact pow_le_one' h2 3
  have hm : v (scaled_cross_difference D δ x k) ≤ pair_sup D v x * norm_sup v x ^ 3 := by
    have h1 : extended_model D v δ x k ≤ def_valuation_family_main_theorem_8 D v δ x := Finset.le_sup (f := extended_model D v δ x) (Finset.mem_univ k)
    have h3 : v (scaled_cross_difference D δ x k) = extended_model D v δ x k * norm_sup v x ^ 3 := by
      unfold extended_model; rw [div_mul_cancel₀ _ (pow_ne_zero 3 hN)]
    rw [h3]; exact mul_le_mul_left (h1.trans hjm) _
  have hd : v (scaled_cross_difference D δ' x k - scaled_cross_difference D δ x k) ≤ pair_sup D v x * norm_sup v x ^ 3 :=
    hB.trans (mul_le_of_le_one_left' z_sub_x_ne_zero)
  have hs : v (scaled_cross_difference D δ x k + scaled_cross_difference D δ' x k) ≤ pair_sup D v x * norm_sup v x ^ 3 := by
    have e : scaled_cross_difference D δ x k + scaled_cross_difference D δ' x k = 2 * scaled_cross_difference D δ x k + (scaled_cross_difference D δ' x k - scaled_cross_difference D δ x k) := by ring
    rw [e]
    refine (Valuation.map_add v _ _).trans (max_le ?_ hd)
    rw [map_mul]; exact (mul_le_of_le_one_left' h2).trans hm
  have e : scaled_cross_difference D δ x k ^ 2 - scaled_cross_difference D δ' x k ^ 2 =
      (scaled_cross_difference D δ x k - scaled_cross_difference D δ' x k) * (scaled_cross_difference D δ x k + scaled_cross_difference D δ' x k) := by ring
  rw [e, map_mul, Valuation.map_sub_swap]
  calc v (scaled_cross_difference D δ' x k - scaled_cross_difference D δ x k) * v (scaled_cross_difference D δ x k + scaled_cross_difference D δ' x k)
        ≤ (v 8 * (pair_sup D v x * norm_sup v x ^ 3)) * (pair_sup D v x * norm_sup v x ^ 3) := mul_le_mul' hB hs
    _ = v 8 * pair_sup D v x ^ 2 * norm_sup v x ^ 6 := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem valuation_inequality_mul_lt (N E e M R : Γ) (hR : R * N ^ 7 = 1) (hM : M ≤ e * N ^ 6)
    (he : e < N * E) : M * R < E := by
  by_contra h
  replace h := not_lt.mp h
  have h1 : N * E ≤ N * (M * R) := mul_le_mul_right h N
  have h2 : N * (M * R) ≤ N * (e * N ^ 6 * R) := mul_le_mul_right (mul_le_mul_left hM R) N
  have h3 : N * (e * N ^ 6 * R) = e := by
    calc N * (e * N ^ 6 * R) = e * (R * (N ^ 6 * N)) := by ac_rfl
      _ = e := by rw [← pow_succ, hR, mul_one]
  exact lt_irrefl _ (he.trans_le (h1.trans (h2.trans h3.le)))

theorem derivation_diff_valuation_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ δ' : F → F) (x : Fin 4 → F) :
    v (def_valuation_family_main_theorem_4 D δ x - def_valuation_family_main_theorem_4 D δ' x) = v (scaled_cross_difference D δ x 0 ^ 2 - scaled_cross_difference D δ' x 0 ^ 2) * (v (x 0) ^ 7)⁻¹ := by
  have e : def_valuation_family_main_theorem_4 D δ x - def_valuation_family_main_theorem_4 D δ' x = (scaled_cross_difference D δ x 0 ^ 2 - scaled_cross_difference D δ' x 0 ^ 2) * (x 0 ^ 7)⁻¹ := by
    unfold def_valuation_family_main_theorem_4; ring
  rw [e, map_mul, map_inv₀, map_pow]

theorem derivation_diff_valuation_identity_alt {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ δ' : F → F) (x : Fin 4 → F) :
    v (def_valuation_family_main_theorem_5 D δ x - def_valuation_family_main_theorem_5 D δ' x) =
      v (scaled_cross_difference D δ x 2 ^ 2 - scaled_cross_difference D δ' x 2 ^ 2) * (v (x 0) ^ 7 / v (x 2) ^ 14) := by
  have e : def_valuation_family_main_theorem_5 D δ x - def_valuation_family_main_theorem_5 D δ' x =
      (scaled_cross_difference D δ x 2 ^ 2 - scaled_cross_difference D δ' x 2 ^ 2) * (x 0 ^ 7 / x 2 ^ 14) := by
    unfold def_valuation_family_main_theorem_5; ring
  rw [e, map_mul, map_div₀, map_pow, map_pow]

theorem descent_step_strict_inequality (hR : uniform_shift_bound_section_bundle_quotient) (hC : Choice) (hT : choice_nonvanishing) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (hB : height_bounded_by S a (algebraMap K F z) X)
    (h_det_norm_lower_bound : S.base_valuation 2 * X < case_split_companion_value D S.base_valuation S.δ0 a (algebraMap K F z))
    (hmax : ∀ d, case_split_companion_value D (S.w d) (S.δ d) a (algebraMap K F z) ≤ case_split_companion_value D S.base_valuation S.δ0 a (algebraMap K F z))
    (q : Fin 3 × Bool) (hq : def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q))
    (h_intro_hypothesis : ¬ def_valuation_family_main_theorem_10 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q) ≤
      (S.base_valuation 2 * (term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) * pair_sup D S.base_valuation (permuted_b a (algebraMap K F z) q)) ^ 2) ^ 2)
    (lift_zeros_mod_nilpotent : case_split_companion_value D S.base_valuation S.δ0 a (algebraMap K F z) = sup_of_transformed_values D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q))
    (drop_first_var_aeval : Fin 4) (transition_matrix_existence : sup_of_transformed_values D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q) =
      Le_one_valuation_le_one D S.base_valuation S.δ0 (four_permutations drop_first_var_aeval (permuted_b a (algebraMap K F z) q))) (d : S.Dir)
    (hem : ¬ term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1) :
    S.base_valuation (select_derivation_by_valuation_comparison D (S.w d) S.δ0 (four_permutations drop_first_var_aeval (permuted_b a (algebraMap K F z) q)) - select_derivation_by_valuation_comparison D (S.w d) (S.δ d) (four_permutations drop_first_var_aeval (permuted_b a (algebraMap K F z) q))) <
      S.base_valuation (select_derivation_by_valuation_comparison D S.base_valuation S.δ0 (four_permutations drop_first_var_aeval (permuted_b a (algebraMap K F z) q))) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨eval2_homogeneous_scaling_compatible_embedding_lifting, valuation_compat_2⟩ := hC K F D S.base_valuation S.δ0 a _ S.small S.alpha_idempotent_on_projection hζ hs q
  obtain ⟨hxi, -, -⟩ := valuation_compat_2 hq
  obtain ⟨φ, hφ⟩ := S.compat d
  set c := permuted_b a (algebraMap K F z) q with hc
  set b := four_permutations drop_first_var_aeval c with hb
  have h2 : S.base_valuation 2 ≤ 1 := by
    have h := S.small; simp only [Nat.cast_ofNat] at h; exact h.le
  have hφ' : ∀ g, S.base_valuation (S.δ d g - S.δ0 g - φ * D g) ≤ S.base_valuation 2 * S.base_valuation g := by
    intro g; have h := hφ g; simp only [Nat.cast_ofNat] at h; exact h
  have hN : norm_sup S.base_valuation c ≠ 0 := ne_of_gt (norm_positive_nonzero_valuation_order_invariance_and_selection S.base_valuation c eval2_homogeneous_scaling_compatible_embedding_lifting.ne)
  have hR := hq
  unfold def_valuation_family_main_theorem_9 at hR
  rw [if_neg hem] at hR
  obtain ⟨norm_sup_smooth_eq, hnb, -, hjm⟩ := hR
  have kron_delta_eq_one : term_qmmesj S.base_valuation c = 1 := le_antisymm (bounded_by_one_valuation_order_invariance_and_selection S.base_valuation c eval2_homogeneous_scaling_compatible_embedding_lifting.ne) (not_lt.mp hem)
  have cubic_diophantine_bound_for_helper_fn := equal_valuation_from_sum_eighth_powers S.base_valuation c eval2_homogeneous_scaling_compatible_embedding_lifting.eq hN kron_delta_eq_one norm_sup_smooth_eq hnb
  have hE : S.base_valuation 8 * pair_sup D S.base_valuation c ^ 2 < norm_sup S.base_valuation c * S.base_valuation (select_derivation_by_valuation_comparison D S.base_valuation S.δ0 b) := by
    have h_eval_grid_pair_eq : case_split_companion_value D S.base_valuation S.δ0 a (algebraMap K F z) = norm_sup S.base_valuation c * S.base_valuation (select_derivation_by_valuation_comparison D S.base_valuation S.δ0 b) := by
      rw [lift_zeros_mod_nilpotent, transition_matrix_existence, valuation_factorization_via_selection, valuation_invariant_under_cyclic_permutation]
    have hX : S.base_valuation 2 * pair_sup D S.base_valuation c ^ 2 < X := by
      apply lt_of_pow_lt_pow_left₀ 2 zero_le
      rw [kron_delta_eq_one, one_mul] at h_intro_hypothesis
      refine lt_of_lt_of_le (not_le.mp h_intro_hypothesis) ?_
      rw [← hxi]; exact hB.2.2.1
    have z_sub_x_ne_zero : S.base_valuation 8 * pair_sup D S.base_valuation c ^ 2 = S.base_valuation 2 * (S.base_valuation 2 * (S.base_valuation 2 * pair_sup D S.base_valuation c ^ 2)) := by
      rw [show (8 : F) = 2 * 2 * 2 by norm_num, map_mul, map_mul]; simp only [mul_assoc]
    rw [z_sub_x_ne_zero, ← h_eval_grid_pair_eq]
    refine lt_of_le_of_lt ?_ h_det_norm_lower_bound
    exact mul_le_mul_right ((mul_le_of_le_one_left' h2).trans hX.le) _
  obtain ⟨σ, hσ⟩ := perm_exists_reindex c drop_first_var_aeval
  rw [← hb] at hσ
  obtain ⟨h_b_le_n, valuation_deriv_bound_2, valuation_deriv_bound⟩ := valuation_deriv_invariant_under_perm D S.base_valuation S.δ0 c σ
  rw [← hσ] at h_b_le_n valuation_deriv_bound_2 valuation_deriv_bound
  have hball : ∀ i, S.base_valuation (b i) = norm_sup S.base_valuation c := by
    intro i; rw [hσ]; exact cubic_diophantine_bound_for_helper_fn (σ i)
  have norm_sup_ne_zero : norm_sup S.base_valuation b ≠ 0 := by rw [h_b_le_n]; exact hN
  have h_ratio_bound_6 : def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 b ≤ pair_sup D S.base_valuation b := by rw [valuation_deriv_bound, valuation_deriv_bound_2]; exact hjm.le
  have h_norm_sup_eq_one : norm_sup S.base_valuation c ^ 7 / norm_sup S.base_valuation c ^ 14 * norm_sup S.base_valuation c ^ 7 = 1 := by
    rw [div_mul_eq_mul_div, ← pow_add]; exact div_self (pow_ne_zero _ hN)
  generalize S.base_valuation (select_derivation_by_valuation_comparison D S.base_valuation S.δ0 b) = G at hE ⊢
  unfold select_derivation_by_valuation_comparison
  split_ifs with hi1 norm_inv_two_i_complex_le_one
  · rw [derivation_diff_valuation_identity, hball 0]
    have hsq := derivation_squared_difference_bound D S.base_valuation S.δ0 (S.δ d) φ b (fun i => hφ' (b i)) norm_sup_ne_zero h2 h_ratio_bound_6 0
    rw [valuation_deriv_bound_2, h_b_le_n] at hsq
    exact valuation_inequality_mul_lt _ _ _ _ _ (inv_mul_cancel₀ (pow_ne_zero 7 hN)) hsq hE
  · rw [derivation_diff_valuation_identity_alt, hball 0, hball 2]
    have hsq := derivation_squared_difference_bound D S.base_valuation S.δ0 (S.δ d) φ b (fun i => hφ' (b i)) norm_sup_ne_zero h2 h_ratio_bound_6 2
    rw [valuation_deriv_bound_2, h_b_le_n] at hsq
    exact valuation_inequality_mul_lt _ _ _ _ _ h_norm_sup_eq_one hsq hE
  · have hb' : ![b 0, b 2, b 1, b 3] = b ∘ Equiv.swap 1 2 := by
      funext i; fin_cases i <;> rfl
    obtain ⟨h_alpha_coord_eq, h_val_deriv_invariant, h_deriv_invariant⟩ := valuation_deriv_invariant_under_perm D S.base_valuation S.δ0 b (Equiv.swap 1 2)
    rw [hb', derivation_diff_valuation_identity_alt]
    have hx0 : S.base_valuation ((b ∘ Equiv.swap 1 2) 0) = norm_sup S.base_valuation c := hball _
    have hx2 : S.base_valuation ((b ∘ Equiv.swap 1 2) 2) = norm_sup S.base_valuation c := hball _
    rw [hx0, hx2]
    have hsq := derivation_squared_difference_bound D S.base_valuation S.δ0 (S.δ d) φ (b ∘ Equiv.swap 1 2)
      (fun i => hφ' _) (by rw [h_alpha_coord_eq]; exact norm_sup_ne_zero) h2 (by rw [h_deriv_invariant, h_val_deriv_invariant]; exact h_ratio_bound_6) 2
    rw [h_val_deriv_invariant, h_alpha_coord_eq, valuation_deriv_bound_2, h_b_le_n] at hsq
    exact valuation_inequality_mul_lt _ _ _ _ _ h_norm_sup_eq_one hsq hE

theorem derivation_index2_expansion {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (φ : F) (c : Fin 4 → F) :
    scaled_cross_difference D δ' c 2 - scaled_cross_difference D δ c 2 = 4 * ((δ' (c 0) - δ (c 0) - φ * D (c 0)) * pairwise_wronskian D c 1 3 -
      (δ' (c 1) - δ (c 1) - φ * D (c 1)) * pairwise_wronskian D c 0 3 +
      (δ' (c 3) - δ (c 3) - φ * D (c 3)) * pairwise_wronskian D c 0 1) := by
  have h0 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have h1 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have h2 : (2 : Fin 4).succAbove 2 = 3 := rfl
  simp [scaled_cross_difference, three_by_three_determinant_minor, pairwise_wronskian, Matrix.det_fin_three, h0, h1, h2]
  ring

theorem derivation_shift {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) : scaled_cross_difference D δ (swap_last_two c) 0 = scaled_cross_difference D δ c 2 := by
  have h0 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have h1 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have h2 : (2 : Fin 4).succAbove 2 = 3 := rfl
  unfold scaled_cross_difference
  congr 1
  simp [three_by_three_determinant_minor, swap_last_two, Matrix.det_fin_three, h0, h1, h2]
  ring

theorem equal_valuation_eighth_power_diff {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (h : v (c 2 ^ 8 - c 3 ^ 8) < v (c 3 ^ 8)) : v (c 2) = v (c 3) := by
  have z_sub_x_ne_zero := Valuation.map_eq_of_sub_lt v h
  rw [map_pow, map_pow] at z_sub_x_ne_zero
  exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp z_sub_x_ne_zero

theorem equal_valuation_and_min_eighth_power {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (h0 : v (c 0) < v (c 2)) (h1 : v (c 1) < v (c 2))
    (h23 : v (c 2 ^ 8 - c 3 ^ 8) < v (c 3 ^ 8)) :
    v (c 2) = v (c 3) ∧ norm_sup v c = v (c 2) := by
  have e := equal_valuation_eighth_power_diff v c h23
  refine ⟨e, ?_⟩
  have h4 : norm_sup v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := fin_four_sup_equals_nested_max
  rw [h4, ← e, max_self]
  exact max_eq_right (max_le h0.le h1.le)

theorem descent_step_strict_inequality_case (hR : uniform_shift_bound_section_bundle_quotient) (hC : Choice) (hT : choice_nonvanishing) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (hB : height_bounded_by S a (algebraMap K F z) X)
    (h_det_norm_lower_bound : S.base_valuation 2 * X < case_split_companion_value D S.base_valuation S.δ0 a (algebraMap K F z))
    (hmax : ∀ d, case_split_companion_value D (S.w d) (S.δ d) a (algebraMap K F z) ≤ case_split_companion_value D S.base_valuation S.δ0 a (algebraMap K F z))
    (q : Fin 3 × Bool) (hq : def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q))
    (h_intro_hypothesis : ¬ def_valuation_family_main_theorem_10 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q) ≤
      (S.base_valuation 2 * (term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) * pair_sup D S.base_valuation (permuted_b a (algebraMap K F z) q)) ^ 2) ^ 2)
    (lift_zeros_mod_nilpotent : case_split_companion_value D S.base_valuation S.δ0 a (algebraMap K F z) = sup_of_transformed_values D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q))
    (drop_first_var_aeval : Fin 4) (transition_matrix_existence : sup_of_transformed_values D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q) =
      Le_one_valuation_le_one D S.base_valuation S.δ0 (four_permutations drop_first_var_aeval (permuted_b a (algebraMap K F z) q))) (d : S.Dir)
    (hem : term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1) (hk : drop_first_var_aeval = 0 ∨ drop_first_var_aeval = 2) :
    S.base_valuation (select_derivation_by_valuation_comparison D (S.w d) S.δ0 (four_permutations drop_first_var_aeval (permuted_b a (algebraMap K F z) q)) - select_derivation_by_valuation_comparison D (S.w d) (S.δ d) (four_permutations drop_first_var_aeval (permuted_b a (algebraMap K F z) q))) <
      S.base_valuation (select_derivation_by_valuation_comparison D S.base_valuation S.δ0 (four_permutations drop_first_var_aeval (permuted_b a (algebraMap K F z) q))) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨eval2_homogeneous_scaling_compatible_embedding_lifting, valuation_compat_2⟩ := hC K F D S.base_valuation S.δ0 a _ S.small S.alpha_idempotent_on_projection hζ hs q
  have hxi := (valuation_compat_2 hq).1
  have hX2 := hB.2.2.1
  set c := permuted_b a (algebraMap K F z) q with hc
  have h_pair_right : S.base_valuation 2 < 1 := by exact_mod_cast S.small
  have h_two_pow_bound : S.base_valuation 2 ≤ 1 := h_pair_right.le
  have h_pos_n : 0 < norm_sup S.base_valuation c := norm_positive_nonzero_valuation_order_invariance_and_selection S.base_valuation c eval2_homogeneous_scaling_compatible_embedding_lifting.ne
  have valuation_bound_submodule_2 : norm_sup S.base_valuation c ≠ 0 := h_pos_n.ne'
  have hle : ∀ i, S.base_valuation (c i) ≤ norm_sup S.base_valuation c := fun i =>
    Finset.le_sup (f := fun i => S.base_valuation (c i)) (Finset.mem_univ i)
  have max_delta_lt_norm : max (S.base_valuation (c 0)) (S.base_valuation (c 1)) < norm_sup S.base_valuation c := by
    have h := hem
    unfold term_qmmesj at h
    rwa [div_lt_one₀ h_pos_n] at h
  have h0 : S.base_valuation (c 0) < norm_sup S.base_valuation c := lt_of_le_of_lt (le_max_left _ _) max_delta_lt_norm
  have h1 : S.base_valuation (c 1) < norm_sup S.base_valuation c := lt_of_le_of_lt (le_max_right _ _) max_delta_lt_norm
  have h4 : norm_sup S.base_valuation c = max (max (S.base_valuation (c 0)) (S.base_valuation (c 1))) (max (S.base_valuation (c 2)) (S.base_valuation (c 3))) :=
    fin_four_sup_equals_nested_max
  have h_val_bound_3 : norm_sup S.base_valuation c ≤ max (S.base_valuation (c 2)) (S.base_valuation (c 3)) := by
    by_contra hcon
    have h5 := max_lt max_delta_lt_norm (not_le.mp hcon)
    rw [← h4] at h5
    exact lt_irrefl _ h5
  have h_exp_bound_3 : S.base_valuation (c 2 ^ 8 - c 3 ^ 8) < norm_sup S.base_valuation c ^ 8 := by
    have e : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * eval2_homogeneous_scaling_compatible_embedding_lifting.eq
    rw [e]
    exact Valuation.map_sub_lt _ (by rw [map_pow]; exact pow_lt_pow_left₀ h0 zero_le (by norm_num))
      (by rw [map_pow]; exact pow_lt_pow_left₀ h1 zero_le (by norm_num))
  have h_delta_lt_2 : S.base_valuation (c 2 ^ 8 - c 3 ^ 8) < S.base_valuation (c 3 ^ 8) := by
    rcases le_max_iff.mp h_val_bound_3 with h | h
    · have e2 : S.base_valuation (c 2 ^ 8) = norm_sup S.base_valuation c ^ 8 := by rw [map_pow, le_antisymm (hle 2) h]
      have ratio_bilinear_derivation_difference : S.base_valuation (c 3 ^ 8) = S.base_valuation (c 2 ^ 8) := by
        have reduction_coordinate_height_dichotomy := Valuation.map_sub_eq_of_lt_left S.base_valuation    (x := c 2 ^ 8) (y := c 2 ^ 8 - c 3 ^ 8)
          (by rw [e2]; exact h_exp_bound_3)
        rwa [sub_sub_cancel] at reduction_coordinate_height_dichotomy
      rw [ratio_bilinear_derivation_difference, e2]
      exact h_exp_bound_3
    · rw [map_pow, le_antisymm (hle 3) h]
      exact h_exp_bound_3
  have h_log_sum_two_three := equal_valuation_eighth_power_diff S.base_valuation c h_delta_lt_2
  have norm_inv_two_complex_le_one : S.base_valuation (c 2) = norm_sup S.base_valuation c := by
    rw [← h_log_sum_two_three, max_self] at h_val_bound_3
    exact le_antisymm (hle 2) h_val_bound_3
  have k_nonneg : S.base_valuation (c 0) < S.base_valuation (c 2) := by rw [norm_inv_two_complex_le_one]; exact h0
  have h_coeff_eq_9 : S.base_valuation (c 1) < S.base_valuation (c 2) := by rw [norm_inv_two_complex_le_one]; exact h1
  obtain ⟨-, modular_difference_expression_derivative⟩ := equal_valuation_and_min_eighth_power (S.w d) c (valuation_order_respects_height S k_nonneg d) (valuation_order_respects_height S h_coeff_eq_9 d) (valuation_order_respects_height S h_delta_lt_2 d)
  have moller_character_formula : S.w d (c 0) ≠ norm_sup (S.w d) c := by rw [modular_difference_expression_derivative]; exact (valuation_order_respects_height S k_nonneg d).ne
  have hR := hq
  unfold def_valuation_family_main_theorem_9 at hR
  rw [if_pos hem] at hR
  obtain ⟨hpn, hmn⟩ := hR
  have omega1_relation : S.base_valuation (c 0) ≤ term_qmmesj S.base_valuation c * norm_sup S.base_valuation c := by
    unfold term_qmmesj; rw [div_mul_cancel₀ _ valuation_bound_submodule_2]; exact le_max_left _ _
  have hM1 : S.base_valuation (c 1) ≤ term_qmmesj S.base_valuation c * norm_sup S.base_valuation c := by
    unfold term_qmmesj; rw [div_mul_cancel₀ _ valuation_bound_submodule_2]; exact le_max_right _ _
  have intertwining_structured_decomposition_partition_3 : ∀ i j, S.base_valuation (pairwise_wronskian D c i j) ≤ pair_sup D S.base_valuation c * norm_sup S.base_valuation c ^ 2 := fun i j => by
    unfold pair_sup
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 valuation_bound_submodule_2)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.base_valuation (pairwise_wronskian D c q.1 q.2))
      (Finset.mem_univ (i, j))
  have perm_valuation_pair : S.base_valuation (pairwise_wronskian D c 0 1) ≤ term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c * norm_sup S.base_valuation c ^ 2 := by
    unfold def_valuation_family_main_theorem_6 at hpn
    rw [← div_mul_cancel₀ (S.base_valuation (pairwise_wronskian D c 0 1)) (pow_ne_zero 2 valuation_bound_submodule_2)]
    exact mul_le_mul' hpn.le le_rfl
  have hm : S.base_valuation (scaled_cross_difference D S.δ0 c 2) ≤ term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c * norm_sup S.base_valuation c ^ 3 := by
    unfold extended_model at hmn
    rw [← div_mul_cancel₀ (S.base_valuation (scaled_cross_difference D S.δ0 c 2)) (pow_ne_zero 3 valuation_bound_submodule_2)]
    exact mul_le_mul' hmn.le le_rfl
  obtain ⟨φ, hφ⟩ := S.compat d
  have hφ' : ∀ g, S.base_valuation (S.δ d g - S.δ0 g - φ * D g) ≤ S.base_valuation 2 * S.base_valuation g := fun g => by
    exact_mod_cast hφ g
  have h3 : norm_sup S.base_valuation c ^ 3 = norm_sup S.base_valuation c * norm_sup S.base_valuation c ^ 2 := pow_succ' _ 2
  have h_bound_35 : ∀ i j k, S.base_valuation (c i) ≤ term_qmmesj S.base_valuation c * norm_sup S.base_valuation c →
      S.base_valuation ((S.δ d (c i) - S.δ0 (c i) - φ * D (c i)) * pairwise_wronskian D c j k) ≤
        S.base_valuation 2 * (term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c * norm_sup S.base_valuation c ^ 3) := by
    intro i j k hi
    rw [map_mul]
    calc _ ≤ (S.base_valuation 2 * (term_qmmesj S.base_valuation c * norm_sup S.base_valuation c)) * (pair_sup D S.base_valuation c * norm_sup S.base_valuation c ^ 2) :=
          mul_le_mul' (le_trans (hφ' _) (mul_le_mul' le_rfl hi)) (intertwining_structured_decomposition_partition_3 j k)
      _ = _ := by rw [h3]; ac_rfl
  have bound_on_bind_one_pow_lie_lattice_entry_bounds : S.base_valuation ((S.δ d (c 3) - S.δ0 (c 3) - φ * D (c 3)) * pairwise_wronskian D c 0 1) ≤
      S.base_valuation 2 * (term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c * norm_sup S.base_valuation c ^ 3) := by
    rw [map_mul]
    calc _ ≤ (S.base_valuation 2 * norm_sup S.base_valuation c) * (term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c * norm_sup S.base_valuation c ^ 2) :=
          mul_le_mul' (le_trans (hφ' _) (mul_le_mul' le_rfl (hle 3))) perm_valuation_pair
      _ = _ := by rw [h3]; ac_rfl
  have z_sub_x_ne_zero : S.base_valuation 8 = S.base_valuation 4 * S.base_valuation 2 := by rw [← map_mul]; norm_num
  have h_a4_ne_zero : S.base_valuation 4 = S.base_valuation 2 * S.base_valuation 2 := by rw [← map_mul]; norm_num
  have h_v8_le_v2 : S.base_valuation 8 ≤ 1 := by
    rw [z_sub_x_ne_zero, h_a4_ne_zero]
    exact mul_le_one' (mul_le_one' h_two_pow_bound h_two_pow_bound) h_two_pow_bound
  have hdm : S.base_valuation (scaled_cross_difference D (S.δ d) c 2 - scaled_cross_difference D S.δ0 c 2) ≤
      S.base_valuation 8 * (term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c * norm_sup S.base_valuation c ^ 3) := by
    rw [derivation_index2_expansion D S.δ0 (S.δ d) φ c, map_mul, z_sub_x_ne_zero, mul_assoc]
    refine mul_le_mul' le_rfl ?_
    exact Valuation.map_add_le _ (Valuation.map_sub_le _ (h_bound_35 0 1 3 omega1_relation) (h_bound_35 1 0 3 hM1)) bound_on_bind_one_pow_lie_lattice_entry_bounds
  have hm' : S.base_valuation (scaled_cross_difference D (S.δ d) c 2) ≤ term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c * norm_sup S.base_valuation c ^ 3 := by
    have e : scaled_cross_difference D (S.δ d) c 2 = scaled_cross_difference D S.δ0 c 2 + (scaled_cross_difference D (S.δ d) c 2 - scaled_cross_difference D S.δ0 c 2) := by ring
    rw [e]
    exact Valuation.map_add_le _ hm (le_trans hdm (mul_le_of_le_one_left' h_v8_le_v2))
  have hsq : S.base_valuation (scaled_cross_difference D S.δ0 c 2 ^ 2 - scaled_cross_difference D (S.δ d) c 2 ^ 2) ≤
      S.base_valuation 8 * (term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c * norm_sup S.base_valuation c ^ 3) *
        (term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c * norm_sup S.base_valuation c ^ 3) := by
    have e : scaled_cross_difference D S.δ0 c 2 ^ 2 - scaled_cross_difference D (S.δ d) c 2 ^ 2 =
        -(scaled_cross_difference D (S.δ d) c 2 - scaled_cross_difference D S.δ0 c 2) * (scaled_cross_difference D S.δ0 c 2 + scaled_cross_difference D (S.δ d) c 2) := by ring
    rw [e, map_mul, Valuation.map_neg]
    exact mul_le_mul' hdm (Valuation.map_add_le _ hm hm')
  have group_convolution_form : case_split_companion_value D S.base_valuation S.δ0 a (algebraMap K F z) =
      norm_sup S.base_valuation c * S.base_valuation (select_derivation_by_valuation_comparison D S.base_valuation S.δ0 (four_permutations drop_first_var_aeval c)) := by
    rw [lift_zeros_mod_nilpotent, transition_matrix_existence, valuation_factorization_via_selection, valuation_invariant_under_cyclic_permutation]
  have hXE : S.base_valuation 2 * (term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c) ^ 2 < X := by
    refine lt_of_pow_lt_pow_left₀ 2 zero_le (lt_of_lt_of_le (not_le.mp h_intro_hypothesis) ?_)
    rw [← hxi]
    exact hX2
  have delta_sq_lt_eval : S.base_valuation 8 * (term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c) ^ 2 < case_split_companion_value D S.base_valuation S.δ0 a (algebraMap K F z) := by
    refine lt_of_le_of_lt ?_ h_det_norm_lower_bound
    rw [z_sub_x_ne_zero, h_a4_ne_zero, mul_assoc, mul_assoc]
    refine mul_le_mul' le_rfl ?_
    exact le_trans (mul_le_of_le_one_left' h_two_pow_bound) hXE.le
  have construction_bound : S.base_valuation ((scaled_cross_difference D S.δ0 c 2 ^ 2 - scaled_cross_difference D (S.δ d) c 2 ^ 2) / c 2 ^ 7) <
      S.base_valuation (select_derivation_by_valuation_comparison D S.base_valuation S.δ0 (four_permutations drop_first_var_aeval c)) := by
    rw [map_div₀, map_pow, norm_inv_two_complex_le_one, div_lt_iff₀ (pow_pos h_pos_n 7)]
    have reduction_coordinate_height_dichotomy : norm_sup S.base_valuation c ^ 6 = norm_sup S.base_valuation c ^ 3 * norm_sup S.base_valuation c ^ 3 := pow_add _ 3 3
    have h7 : norm_sup S.base_valuation c ^ 7 = norm_sup S.base_valuation c * norm_sup S.base_valuation c ^ 6 := pow_succ' _ 6
    calc _ ≤ _ := hsq
      _ = S.base_valuation 8 * (term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c) ^ 2 * norm_sup S.base_valuation c ^ 6 := by rw [reduction_coordinate_height_dichotomy, sq]; ac_rfl
      _ < case_split_companion_value D S.base_valuation S.δ0 a (algebraMap K F z) * norm_sup S.base_valuation c ^ 6 :=
          mul_lt_mul_of_pos_right delta_sq_lt_eval (pow_pos h_pos_n 6)
      _ = _ := by rw [group_convolution_form, h7]; ac_rfl
  rcases hk with rfl | rfl
  ·
    have h_zero_ne_k : four_permutations 0 c = c := rfl
    rw [h_zero_ne_k] at construction_bound ⊢
    have h_norm_bound_14 : S.w d (c 2) = norm_sup (S.w d) c := modular_difference_expression_derivative.symm
    have f1 : ∀ δ, select_derivation_by_valuation_comparison D (S.w d) δ c = def_valuation_family_main_theorem_5 D δ c := fun δ => by
      unfold select_derivation_by_valuation_comparison
      rw [if_neg moller_character_formula, if_pos h_norm_bound_14]
    rw [f1, f1]
    have e : def_valuation_family_main_theorem_5 D S.δ0 c - def_valuation_family_main_theorem_5 D (S.δ d) c =
        (c 0 / c 2) ^ 7 * ((scaled_cross_difference D S.δ0 c 2 ^ 2 - scaled_cross_difference D (S.δ d) c 2 ^ 2) / c 2 ^ 7) := by
      have h_c_sq_bound_2 : c 2 ≠ 0 := eval2_homogeneous_scaling_compatible_embedding_lifting.ne 2
      unfold def_valuation_family_main_theorem_5
      field_simp
      ring
    rw [e, map_mul, map_pow]
    refine lt_of_le_of_lt (mul_le_of_le_one_left' (pow_le_one₀ zero_le ?_)) construction_bound
    rw [map_div₀, div_le_one₀ (lt_of_le_of_lt zero_le k_nonneg)]
    exact k_nonneg.le
  ·
    have transfer_prop_a : four_permutations 2 c = swap_last_two c := rfl
    rw [transfer_prop_a] at construction_bound ⊢
    have h_val_nonneg : S.w d (swap_last_two c 0) = norm_sup (S.w d) (swap_last_two c) := by
      have hA : norm_sup (S.w d) (swap_last_two c) = norm_sup (S.w d) c := valuation_invariant_under_cyclic_permutation (S.w d) c 2
      rw [hA]
      exact modular_difference_expression_derivative.symm
    have f1 : ∀ δ, select_derivation_by_valuation_comparison D (S.w d) δ (swap_last_two c) = def_valuation_family_main_theorem_4 D δ (swap_last_two c) := fun δ => by
      unfold select_derivation_by_valuation_comparison
      rw [if_pos h_val_nonneg]
    rw [f1, f1]
    have e : def_valuation_family_main_theorem_4 D S.δ0 (swap_last_two c) - def_valuation_family_main_theorem_4 D (S.δ d) (swap_last_two c) =
        (scaled_cross_difference D S.δ0 c 2 ^ 2 - scaled_cross_difference D (S.δ d) c 2 ^ 2) / swap_last_two c 0 ^ 7 := by
      unfold def_valuation_family_main_theorem_4
      rw [derivation_shift, derivation_shift]
      ring
    rw [e]
    exact construction_bound

theorem mul_lt_of_lt_pos {x y c : Γ} (h : x < y) (hc : c ≠ 0) : x * c < y * c := by
  by_contra h'
  have h3 : y * c ≤ x * c := not_lt.mp h'
  have h2 : y * c * c⁻¹ ≤ x * c * c⁻¹ := by gcongr
  rw [mul_assoc, mul_assoc, mul_inv_cancel₀ hc, mul_one, mul_one] at h2
  exact absurd h (not_lt.mpr h2)

theorem quadratic_approximation_valuation {F : Type} [Field F] (v : Valuation F Γ) (A P B x y : F) (N M : Γ)
    (hB : B ≠ 0) (hY : M < v ((A * x ^ 2 + P) / B) * N)
    (h1 : v A * v (x - y) ^ 2 * N ≤ M * v B)
    (h2 : v A * v (x - y) ^ 2 * v P * N ^ 2 ≤ M ^ 2 * v B ^ 2) :
    v ((A * x ^ 2 + P) / B - (A * y ^ 2 + P) / B) < v ((A * x ^ 2 + P) / B) := by
  have h_mu_prop_2 : v B ≠ 0 := (Valuation.ne_zero_iff v).mpr hB
  have hd : (A * x ^ 2 + P) / B - (A * y ^ 2 + P) / B = A * ((x - y) * (x + y)) / B := by
    field_simp; ring
  have hY' : v ((A * x ^ 2 + P) / B) * v B = v (A * x ^ 2 + P) := by
    rw [map_div₀, div_mul_cancel₀ _ h_mu_prop_2]
  have hD' : v ((A * x ^ 2 + P) / B - (A * y ^ 2 + P) / B) * v B =
      v A * (v (x - y) * v (x + y)) := by
    rw [hd, map_div₀, div_mul_cancel₀ _ h_mu_prop_2, map_mul, map_mul]
  have hxy : v (x + y) ≤ max (v x) (v (x - y)) := by
    have e1 : x + y = x + (x - (x - y)) := by ring
    have e2 := Valuation.map_add v x (x - (x - y))
    have ratio_bilinear_derivation_difference := Valuation.map_sub v x (x - y)
    rw [← e1] at e2
    exact le_trans e2 (max_le (le_max_left _ _) ratio_bilinear_derivation_difference)
  set Y := v ((A * x ^ 2 + P) / B)
  set Δ := v ((A * x ^ 2 + P) / B - (A * y ^ 2 + P) / B)
  set t := v (x - y)
  have key : ∀ Z : Γ, Z * v B * N ≤ M * v B → Z < Y := by
    intro Z morphism_evaluation_at_points
    have h3 : M * v B < Y * N * v B := mul_lt_of_lt_pos hY h_mu_prop_2
    have h4 : Z * (v B * N) < Y * (v B * N) := by
      calc Z * (v B * N) = Z * v B * N := by rw [mul_assoc]
        _ ≤ M * v B := morphism_evaluation_at_points
        _ < Y * N * v B := h3
        _ = Y * (v B * N) := by rw [mul_assoc, mul_comm N]
    exact lt_of_mul_lt_mul_right' h4
  rcases le_or_gt (v x) t with hx | hx
  · apply key
    have : v (x + y) ≤ t := le_trans hxy (max_le hx le_rfl)
    calc Δ * v B * N = v A * (t * v (x + y)) * N := by rw [hD']
      _ ≤ v A * (t * t) * N := by gcongr
      _ = v A * t ^ 2 * N := by simp only [sq]
      _ ≤ M * v B := h1
  · have hxy' : v (x + y) ≤ v x := le_trans hxy (max_le le_rfl hx.le)
    have hΔ : Δ * v B ≤ v A * t * v x := by
      rw [hD', ← mul_assoc]; gcongr
    rcases lt_or_ge (v P) (v (A * x ^ 2)) with hP | hP
    · have hsum : v (A * x ^ 2 + P) = v (A * x ^ 2) := Valuation.map_add_eq_of_lt_left v hP
      rw [map_mul, map_pow] at hsum hP
      have hA : v A * v x ≠ 0 := by
        intro h0
        rw [sq, ← mul_assoc, h0, zero_mul] at hP
        exact absurd hP (not_lt.mpr zero_le')
      have h5 : Δ * v B < Y * v B := by
        rw [hY', hsum]
        calc Δ * v B ≤ v A * t * v x := hΔ
          _ = t * (v A * v x) := by ac_rfl
          _ < v x * (v A * v x) := mul_lt_of_lt_pos hx hA
          _ = v A * v x ^ 2 := by simp only [sq]; ac_rfl
      exact lt_of_mul_lt_mul_right' h5
    · rw [map_mul, map_pow] at hP
      apply key
      have reduction_coordinate_height_dichotomy : (Δ * v B * N) ^ 2 ≤ (M * v B) ^ 2 := by
        calc (Δ * v B * N) ^ 2 = (Δ * v B) ^ 2 * N ^ 2 := by rw [mul_pow]
          _ ≤ (v A * t * v x) ^ 2 * N ^ 2 := by gcongr
          _ = v A * t ^ 2 * (v A * v x ^ 2) * N ^ 2 := by
            simp only [sq]; ac_rfl
          _ ≤ v A * t ^ 2 * v P * N ^ 2 := by gcongr
          _ ≤ M ^ 2 * v B ^ 2 := h2
          _ = (M * v B) ^ 2 := by rw [mul_pow]
      by_contra h7
      have z_sub_x_ne_zero := pow_lt_pow_left₀ (not_le.mp h7) zero_le' (n := 2) (by norm_num)
      exact absurd reduction_coordinate_height_dichotomy (not_le.mpr z_sub_x_ne_zero)

theorem quadratic_approximation_valuation_simplified {F : Type} [Field F] (v : Valuation F Γ) (P B x y : F) (N M : Γ)
    (hB : B ≠ 0) (hY : M < v ((x ^ 2 + P) / B) * N) (h1 : v (x - y) ^ 2 * N ≤ M * v B)
    (h2 : v (x - y) ^ 2 * v P * N ^ 2 ≤ M ^ 2 * v B ^ 2) :
    v ((x ^ 2 + P) / B - (y ^ 2 + P) / B) < v ((x ^ 2 + P) / B) := by
  have h := quadratic_approximation_valuation v 1 P B x y N M hB (by rwa [one_mul])
    (by rwa [map_one, one_mul]) (by rwa [map_one, one_mul])
  simp only [one_mul] at h
  exact h

theorem expansion_valuation_descent_and_permutation_invariance {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) :
    scaled_cross_difference D δ (four_permutations 1 c) 2 =
        4 * (δ (c 1) * pairwise_wronskian D c 0 2 - δ (c 0) * pairwise_wronskian D c 1 2 + δ (c 2) * pairwise_wronskian D c 1 0) ∧
      scaled_cross_difference D δ (four_permutations 3 c) 0 =
        4 * (δ (c 1) * pairwise_wronskian D c 0 2 - δ (c 0) * pairwise_wronskian D c 1 2 + δ (c 2) * pairwise_wronskian D c 1 0) := by
  constructor <;>
  · unfold scaled_cross_difference three_by_three_determinant_minor
    simp only [Matrix.det_fin_three, Matrix.of_apply]
    simp [four_permutations, swap_last_two, Fin.succAbove, pairwise_wronskian, Fin.lt_def]
    left; ring

theorem valuation_bound_on_delta_difference {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ δ' : F → F) (φ : F) (c : Fin 4 → F) (T : Γ)
    (hφ : ∀ g, v (δ' g - δ g - φ * D g) ≤ v 2 * v g)
    (h0 : v (c 0) * v (pairwise_wronskian D c 1 2) ≤ T) (h1 : v (c 1) * v (pairwise_wronskian D c 0 2) ≤ T)
    (h2 : v (c 2) * v (pairwise_wronskian D c 1 0) ≤ T) :
    v (4 * (δ (c 1) * pairwise_wronskian D c 0 2 - δ (c 0) * pairwise_wronskian D c 1 2 + δ (c 2) * pairwise_wronskian D c 1 0) -
      4 * (δ' (c 1) * pairwise_wronskian D c 0 2 - δ' (c 0) * pairwise_wronskian D c 1 2 + δ' (c 2) * pairwise_wronskian D c 1 0)) ≤
      v 2 ^ 3 * T := by
  have fiber_product_construction : 4 * (δ (c 1) * pairwise_wronskian D c 0 2 - δ (c 0) * pairwise_wronskian D c 1 2 + δ (c 2) * pairwise_wronskian D c 1 0) -
      4 * (δ' (c 1) * pairwise_wronskian D c 0 2 - δ' (c 0) * pairwise_wronskian D c 1 2 + δ' (c 2) * pairwise_wronskian D c 1 0) =
      -(2 * 2) * ((δ' (c 1) - δ (c 1) - φ * D (c 1)) * pairwise_wronskian D c 0 2 -
        (δ' (c 0) - δ (c 0) - φ * D (c 0)) * pairwise_wronskian D c 1 2 +
        (δ' (c 2) - δ (c 2) - φ * D (c 2)) * pairwise_wronskian D c 1 0) := by
    simp only [pairwise_wronskian]; ring
  have h_four_le_v : v (-(2 * 2) : F) = v 2 ^ 2 := by rw [Valuation.map_neg, map_mul, sq]
  have hb : ∀ i j k, v (c i) * v (pairwise_wronskian D c j k) ≤ T →
      v ((δ' (c i) - δ (c i) - φ * D (c i)) * pairwise_wronskian D c j k) ≤ v 2 * T := by
    intro i j k h
    rw [map_mul]
    calc v (δ' (c i) - δ (c i) - φ * D (c i)) * v (pairwise_wronskian D c j k)
        ≤ v 2 * v (c i) * v (pairwise_wronskian D c j k) := by gcongr; exact hφ (c i)
      _ = v 2 * (v (c i) * v (pairwise_wronskian D c j k)) := mul_assoc _ _ _
      _ ≤ v 2 * T := by gcongr
  rw [fiber_product_construction, map_mul, h_four_le_v]
  have hs := le_trans (Valuation.map_add v _ _) (max_le (le_trans (Valuation.map_sub v _ _)
      (max_le (hb 1 0 2 h1) (hb 0 1 2 h0))) (hb 2 1 0 h2))
  calc v 2 ^ 2 * _ ≤ v 2 ^ 2 * (v 2 * T) := by gcongr
    _ = v 2 ^ 3 * T := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]

theorem valuation_eighth_power_sum_constraint_valuation_descent_and_permutation_invariance {F : Type} [Field F] (u : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (h0 : u (c 0) < norm_sup u c)
    (h1 : u (c 1) < norm_sup u c) : u (c 2) = norm_sup u c ∧ u (c 3) = norm_sup u c := by
  have hN : norm_sup u c = max (max (u (c 0)) (u (c 1))) (max (u (c 2)) (u (c 3))) := by
    unfold norm_sup; exact fin_four_sup_equals_nested_max
  have h23 : max (u (c 2)) (u (c 3)) = norm_sup u c := by
    rcases le_total (max (u (c 0)) (u (c 1))) (max (u (c 2)) (u (c 3))) with h | h
    · rw [hN, max_eq_right h]
    · exfalso
      have := hN ▸ (max_eq_left h)
      rw [this] at h0 h1
      exact absurd (max_lt h0 h1) (lt_irrefl _)
  have aeval_homogeneous_scaling_span_integrality_transcendence : u (c 2 ^ 8 - c 3 ^ 8) < norm_sup u c ^ 8 := by
    have e : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * heq
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_sub u _ _) (max_lt ?_ ?_) <;> rw [map_pow] <;>
      exact pow_lt_pow_left₀ (by assumption) zero_le' (by norm_num)
  have u_c_eq : u (c 2) = u (c 3) := by
    by_contra kernel_nonzero_3
    rcases lt_or_gt_of_ne kernel_nonzero_3 with h | h
    · have hm : max (u (c 2)) (u (c 3)) = u (c 3) := max_eq_right h.le
      have : u (c 2 ^ 8 - c 3 ^ 8) = u (c 3) ^ 8 := by
        rw [Valuation.map_sub_swap, ← map_pow, Valuation.map_sub_eq_of_lt_left]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)
      rw [this, ← hm, h23] at aeval_homogeneous_scaling_span_integrality_transcendence; exact lt_irrefl _ aeval_homogeneous_scaling_span_integrality_transcendence
    · have hm : max (u (c 2)) (u (c 3)) = u (c 2) := max_eq_left h.le
      have : u (c 2 ^ 8 - c 3 ^ 8) = u (c 2) ^ 8 := by
        rw [← map_pow, Valuation.map_sub_eq_of_lt_left]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)
      rw [this, ← hm, h23] at aeval_homogeneous_scaling_span_integrality_transcendence; exact lt_irrefl _ aeval_homogeneous_scaling_span_integrality_transcendence
  rw [← u_c_eq, max_self] at h23
  exact ⟨h23, u_c_eq ▸ h23⟩

theorem valuation_product_bound_with_c1 (between_points_inequality em pair_sup N c1 t P : Γ) (hw : between_points_inequality ≤ 1) (hc1 : c1 ≤ em * N)
    (h_c1_le_n : c1 ≤ N) (ht : t ≤ between_points_inequality ^ 3 * (em * pair_sup * N ^ 3)) (hP : P ≤ pair_sup * (em * pair_sup) * N ^ 13) :
    c1 ^ 7 * t ^ 2 * N ≤ between_points_inequality * (between_points_inequality * (em * pair_sup) ^ 2) * N ^ 14 ∧
      c1 ^ 7 * t ^ 2 * P * N ^ 2 ≤ (between_points_inequality * (between_points_inequality * (em * pair_sup) ^ 2)) ^ 2 * (N ^ 14) ^ 2 := by
  have h_lift_decomposition : between_points_inequality ^ 4 ≤ 1 := pow_le_one₀ zero_le' hw
  have exists_lift_with_decomposition : between_points_inequality ^ 2 ≤ 1 := pow_le_one₀ zero_le' hw
  constructor
  · calc c1 ^ 7 * t ^ 2 * N ≤ N ^ 7 * (between_points_inequality ^ 3 * (em * pair_sup * N ^ 3)) ^ 2 * N := by gcongr
      _ = between_points_inequality * (between_points_inequality * (em * pair_sup) ^ 2) * N ^ 14 * between_points_inequality ^ 4 := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ between_points_inequality * (between_points_inequality * (em * pair_sup) ^ 2) * N ^ 14 * 1 := by gcongr
      _ = _ := mul_one _
  · have h_cost_monotone : c1 ^ 7 ≤ em * N * N ^ 6 := by
      rw [pow_succ']; gcongr
    calc c1 ^ 7 * t ^ 2 * P * N ^ 2 ≤ em * N * N ^ 6 * (between_points_inequality ^ 3 * (em * pair_sup * N ^ 3)) ^ 2 *
          (pair_sup * (em * pair_sup) * N ^ 13) * N ^ 2 := by gcongr
      _ = (between_points_inequality * (between_points_inequality * (em * pair_sup) ^ 2)) ^ 2 * (N ^ 14) ^ 2 * between_points_inequality ^ 2 := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ (between_points_inequality * (between_points_inequality * (em * pair_sup) ^ 2)) ^ 2 * (N ^ 14) ^ 2 * 1 := by gcongr
      _ = _ := mul_one _

theorem valuation_product_bound_without_c1 (between_points_inequality em pair_sup N t P : Γ) (hw : between_points_inequality ≤ 1)
    (ht : t ≤ between_points_inequality ^ 3 * (em * pair_sup * N ^ 3)) (hP : P ≤ (em * pair_sup) ^ 2 * N ^ 6) :
    t ^ 2 * N ≤ between_points_inequality * (between_points_inequality * (em * pair_sup) ^ 2) * N ^ 7 ∧
      t ^ 2 * P * N ^ 2 ≤ (between_points_inequality * (between_points_inequality * (em * pair_sup) ^ 2)) ^ 2 * (N ^ 7) ^ 2 := by
  have h_lift_decomposition : between_points_inequality ^ 4 ≤ 1 := pow_le_one₀ zero_le' hw
  have exists_lift_with_decomposition : between_points_inequality ^ 2 ≤ 1 := pow_le_one₀ zero_le' hw
  constructor
  · calc t ^ 2 * N ≤ (between_points_inequality ^ 3 * (em * pair_sup * N ^ 3)) ^ 2 * N := by gcongr
      _ = between_points_inequality * (between_points_inequality * (em * pair_sup) ^ 2) * N ^ 7 * between_points_inequality ^ 4 := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ between_points_inequality * (between_points_inequality * (em * pair_sup) ^ 2) * N ^ 7 * 1 := by gcongr
      _ = _ := mul_one _
  · calc t ^ 2 * P * N ^ 2
          ≤ (between_points_inequality ^ 3 * (em * pair_sup * N ^ 3)) ^ 2 * ((em * pair_sup) ^ 2 * N ^ 6) * N ^ 2 := by gcongr
      _ = (between_points_inequality * (between_points_inequality * (em * pair_sup) ^ 2)) ^ 2 * (N ^ 7) ^ 2 * between_points_inequality ^ 2 := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ (between_points_inequality * (between_points_inequality * (em * pair_sup) ^ 2)) ^ 2 * (N ^ 7) ^ 2 * 1 := by gcongr
      _ = _ := mul_one _

theorem strict_valuation_inequality_for_permuted_element (hR : uniform_shift_bound_section_bundle_quotient) (hC : Choice) (hT : choice_nonvanishing) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (hB : height_bounded_by S a (algebraMap K F z) X)
    (h_det_norm_lower_bound : S.base_valuation 2 * X < case_split_companion_value D S.base_valuation S.δ0 a (algebraMap K F z))
    (hmax : ∀ d, case_split_companion_value D (S.w d) (S.δ d) a (algebraMap K F z) ≤ case_split_companion_value D S.base_valuation S.δ0 a (algebraMap K F z))
    (q : Fin 3 × Bool) (hq : def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q))
    (h_intro_hypothesis : ¬ def_valuation_family_main_theorem_10 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q) ≤
      (S.base_valuation 2 * (term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) * pair_sup D S.base_valuation (permuted_b a (algebraMap K F z) q)) ^ 2) ^ 2)
    (lift_zeros_mod_nilpotent : case_split_companion_value D S.base_valuation S.δ0 a (algebraMap K F z) = sup_of_transformed_values D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q))
    (drop_first_var_aeval : Fin 4) (transition_matrix_existence : sup_of_transformed_values D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q) =
      Le_one_valuation_le_one D S.base_valuation S.δ0 (four_permutations drop_first_var_aeval (permuted_b a (algebraMap K F z) q))) (d : S.Dir)
    (hem : term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1) (hk : drop_first_var_aeval = 1 ∨ drop_first_var_aeval = 3) :
    S.base_valuation (select_derivation_by_valuation_comparison D (S.w d) S.δ0 (four_permutations drop_first_var_aeval (permuted_b a (algebraMap K F z) q)) - select_derivation_by_valuation_comparison D (S.w d) (S.δ d) (four_permutations drop_first_var_aeval (permuted_b a (algebraMap K F z) q))) <
      S.base_valuation (select_derivation_by_valuation_comparison D S.base_valuation S.δ0 (four_permutations drop_first_var_aeval (permuted_b a (algebraMap K F z) q))) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨eval2_homogeneous_scaling_compatible_embedding_lifting, valuation_compat_2⟩ := hC K F D S.base_valuation S.δ0 a _ S.small S.alpha_idempotent_on_projection hζ hs q
  obtain ⟨h_first_component_3, -, -⟩ := valuation_compat_2 hq
  set c := permuted_b a (algebraMap K F z) q with hc
  have kernel_nonzero_3 := eval2_homogeneous_scaling_compatible_embedding_lifting.ne
  have hN : norm_sup S.base_valuation c ≠ 0 := (norm_positive_nonzero_valuation_order_invariance_and_selection S.base_valuation c kernel_nonzero_3).ne'
  have exists_lift_with_decomposition : S.base_valuation 2 ≤ 1 := by
    have h := S.small.le
    rwa [Nat.cast_ofNat] at h
  have norm_sup_eq_max : term_qmmesj S.base_valuation c * norm_sup S.base_valuation c = max (S.base_valuation (c 0)) (S.base_valuation (c 1)) := by
    unfold term_qmmesj; exact div_mul_cancel₀ _ hN
  have hc0 : S.base_valuation (c 0) ≤ term_qmmesj S.base_valuation c * norm_sup S.base_valuation c := by rw [norm_sup_eq_max]; exact le_max_left _ _
  have hc1 : S.base_valuation (c 1) ≤ term_qmmesj S.base_valuation c * norm_sup S.base_valuation c := by rw [norm_sup_eq_max]; exact le_max_right _ _
  have h_def_times_norm_lt_norm : term_qmmesj S.base_valuation c * norm_sup S.base_valuation c < norm_sup S.base_valuation c := by
    simpa using mul_lt_of_lt_pos hem hN
  have h_finite_family : S.base_valuation (c 0) < norm_sup S.base_valuation c := lt_of_le_of_lt hc0 h_def_times_norm_lt_norm
  have h_valuation_bound_10 : S.base_valuation (c 1) < norm_sup S.base_valuation c := lt_of_le_of_lt hc1 h_def_times_norm_lt_norm
  have pow_le_house_pow : ∀ i, S.base_valuation (c i) ≤ norm_sup S.base_valuation c := fun i =>
    Finset.le_sup (f := fun i => S.base_valuation (c i)) (Finset.mem_univ i)
  have intertwining_structured_decomposition_partition_3 : ∀ i j, S.base_valuation (pairwise_wronskian D c i j) ≤ pair_sup D S.base_valuation c * norm_sup S.base_valuation c ^ 2 := by
    intro i j
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.base_valuation (pairwise_wronskian D c q.1 q.2))
      (Finset.mem_univ (i, j))
    unfold pair_sup
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
    exact h
  have h_bound_32 := hq
  unfold def_valuation_family_main_theorem_9 at h_bound_32
  rw [if_pos hem] at h_bound_32
  have h_delta_bound_14 : S.base_valuation (pairwise_wronskian D c 1 0) ≤ term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c * norm_sup S.base_valuation c ^ 2 := by
    have h := h_bound_32.1.le
    unfold def_valuation_family_main_theorem_6 at h
    have e : pairwise_wronskian D c 1 0 = -pairwise_wronskian D c 0 1 := by simp only [pairwise_wronskian]; ring
    rw [e, Valuation.map_neg]
    calc S.base_valuation (pairwise_wronskian D c 0 1) = S.base_valuation (pairwise_wronskian D c 0 1) / norm_sup S.base_valuation c ^ 2 * norm_sup S.base_valuation c ^ 2 :=
          (div_mul_cancel₀ _ (pow_ne_zero 2 hN)).symm
      _ ≤ _ := by gcongr
  have top_nonneg := valuation_eighth_power_sum_constraint_valuation_descent_and_permutation_invariance S.base_valuation c eval2_homogeneous_scaling_compatible_embedding_lifting.eq h_finite_family h_valuation_bound_10
  have h_delta_bound_3 : ∀ i, S.base_valuation (c i) < norm_sup S.base_valuation c → S.w d (c i) < norm_sup (S.w d) c := by
    intro i h
    by_contra h'
    have h2 := gamma_snd_map_monotone (not_lt.mp h')
    rw [norm_map_commute, valuation_map_apply, derivation_dir_map_commute] at h2
    exact absurd h (not_lt.mpr h2)
  have h_center_trivial := valuation_eighth_power_sum_constraint_valuation_descent_and_permutation_invariance (S.w d) c eval2_homogeneous_scaling_compatible_embedding_lifting.eq (h_delta_bound_3 0 h_finite_family) (h_delta_bound_3 1 h_valuation_bound_10)
  have commutator_in_r : ∀ (u : Valuation F Γ) (δ : F → F), u (c 1) < norm_sup u c → u (c 3) = norm_sup u c →
      select_derivation_by_valuation_comparison D u δ (four_permutations 1 c) = def_valuation_family_main_theorem_5 D δ (four_permutations 1 c) ∧
        select_derivation_by_valuation_comparison D u δ (four_permutations 3 c) = def_valuation_family_main_theorem_4 D δ (four_permutations 3 c) := by
    intro u δ h1 h3
    constructor
    · unfold select_derivation_by_valuation_comparison
      rw [if_neg (by rw [valuation_invariant_under_cyclic_permutation, show four_permutations 1 c 0 = c 1 by simp [four_permutations]]; exact h1.ne),
        if_pos (by rw [valuation_invariant_under_cyclic_permutation, show four_permutations 1 c 2 = c 3 by simp [four_permutations]]; exact h3)]
    · unfold select_derivation_by_valuation_comparison
      rw [if_pos (by rw [valuation_invariant_under_cyclic_permutation, show four_permutations 3 c 0 = c 3 by simp [four_permutations]]; exact h3)]
  have b_pos_2 := fun δ => commutator_in_r S.base_valuation δ h_valuation_bound_10 top_nonneg.2
  have h_delta_fn := fun δ => commutator_in_r (S.w d) δ (h_delta_bound_3 1 h_valuation_bound_10) h_center_trivial.2
  have hY : S.base_valuation 2 * (S.base_valuation 2 * (term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c) ^ 2) <
      S.base_valuation (select_derivation_by_valuation_comparison D S.base_valuation S.δ0 (four_permutations drop_first_var_aeval c)) * norm_sup S.base_valuation c := by
    have h1 := valuation_factorization_via_selection D S.base_valuation S.δ0 (four_permutations drop_first_var_aeval c)
    rw [valuation_invariant_under_cyclic_permutation] at h1
    rw [mul_comm (S.base_valuation (select_derivation_by_valuation_comparison D S.base_valuation S.δ0 (four_permutations drop_first_var_aeval c))), ← h1, ← transition_matrix_existence, ← lift_zeros_mod_nilpotent]
    refine lt_of_le_of_lt ?_ h_det_norm_lower_bound
    gcongr
    by_contra hX
    apply h_intro_hypothesis
    rw [← h_first_component_3]
    exact le_trans hB.2.2.1 (pow_le_pow_left₀ zero_le' (not_le.mp hX).le 2)
  obtain ⟨φ, hφ⟩ := S.compat d
  have hφ' : ∀ g, S.base_valuation (S.δ d g - S.δ0 g - φ * D g) ≤ S.base_valuation 2 * S.base_valuation g := fun g => by
    have h := hφ g
    rwa [Nat.cast_ofNat] at h
  have homogeneous_component_preserved_under_move := valuation_bound_on_delta_difference D S.base_valuation S.δ0 (S.δ d) φ c
    (term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c * norm_sup S.base_valuation c ^ 3) hφ'
    (by calc S.base_valuation (c 0) * S.base_valuation (pairwise_wronskian D c 1 2)
          ≤ term_qmmesj S.base_valuation c * norm_sup S.base_valuation c * (pair_sup D S.base_valuation c * norm_sup S.base_valuation c ^ 2) := by gcongr; exact intertwining_structured_decomposition_partition_3 1 2
        _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
    (by calc S.base_valuation (c 1) * S.base_valuation (pairwise_wronskian D c 0 2)
          ≤ term_qmmesj S.base_valuation c * norm_sup S.base_valuation c * (pair_sup D S.base_valuation c * norm_sup S.base_valuation c ^ 2) := by gcongr; exact intertwining_structured_decomposition_partition_3 0 2
        _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
    (by calc S.base_valuation (c 2) * S.base_valuation (pairwise_wronskian D c 1 0)
          ≤ norm_sup S.base_valuation c * (term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c * norm_sup S.base_valuation c ^ 2) := by gcongr; exact pow_le_house_pow 2
        _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
  rcases hk with rfl | rfl
  ·
    rw [(b_pos_2 S.δ0).1] at hY ⊢
    rw [(h_delta_fn S.δ0).1, (h_delta_fn (S.δ d)).1]
    unfold def_valuation_family_main_theorem_5 at hY ⊢
    have corollary_Q : four_permutations 1 c 0 = c 1 := by simp [four_permutations]
    have hb2 : four_permutations 1 c 2 = c 3 := by simp [four_permutations]
    have hB0 : four_permutations 1 c 2 ^ 14 ≠ 0 := pow_ne_zero _ (by rw [hb2]; exact kernel_nonzero_3 3)
    have hP : S.base_valuation (pairwise_wronskian D (four_permutations 1 c) 1 3 * (four_permutations 1 c 2 ^ 8 * four_permutations 1 c 3 * pairwise_wronskian D (four_permutations 1 c) 0 1 +
        diff_eighth_powers (four_permutations 1 c) * four_permutations 1 c 0 * pairwise_wronskian D (four_permutations 1 c) 1 3)) ≤
        pair_sup D S.base_valuation c * (term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c) * norm_sup S.base_valuation c ^ 13 := by
      have e : pairwise_wronskian D (four_permutations 1 c) 1 3 * (four_permutations 1 c 2 ^ 8 * four_permutations 1 c 3 * pairwise_wronskian D (four_permutations 1 c) 0 1 +
          diff_eighth_powers (four_permutations 1 c) * four_permutations 1 c 0 * pairwise_wronskian D (four_permutations 1 c) 1 3) =
          pairwise_wronskian D c 0 2 * (c 3 ^ 8 * c 2 * pairwise_wronskian D c 1 0 + (c 1 ^ 8 - c 0 ^ 8) * c 1 * pairwise_wronskian D c 0 2) := by
        simp [four_permutations, pairwise_wronskian, diff_eighth_powers]
      rw [e, map_mul]
      have hbe : S.base_valuation (c 1 ^ 8 - c 0 ^ 8) ≤ norm_sup S.base_valuation c ^ 8 := by
        refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_) <;> rw [map_pow] <;>
          exact pow_le_pow_left₀ zero_le' (pow_le_house_pow _) 8
      have hs : S.base_valuation (c 3 ^ 8 * c 2 * pairwise_wronskian D c 1 0 + (c 1 ^ 8 - c 0 ^ 8) * c 1 * pairwise_wronskian D c 0 2) ≤
          term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c * norm_sup S.base_valuation c ^ 11 := by
        refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
        · rw [map_mul, map_mul, map_pow]
          calc S.base_valuation (c 3) ^ 8 * S.base_valuation (c 2) * S.base_valuation (pairwise_wronskian D c 1 0)
              ≤ norm_sup S.base_valuation c ^ 8 * norm_sup S.base_valuation c * (term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c * norm_sup S.base_valuation c ^ 2) := by
                gcongr
                · exact pow_le_house_pow 3
                · exact pow_le_house_pow 2
            _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        · rw [map_mul, map_mul]
          calc S.base_valuation (c 1 ^ 8 - c 0 ^ 8) * S.base_valuation (c 1) * S.base_valuation (pairwise_wronskian D c 0 2)
              ≤ norm_sup S.base_valuation c ^ 8 * (term_qmmesj S.base_valuation c * norm_sup S.base_valuation c) * (pair_sup D S.base_valuation c * norm_sup S.base_valuation c ^ 2) := by
                gcongr
                exact intertwining_structured_decomposition_partition_3 0 2
            _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      calc S.base_valuation (pairwise_wronskian D c 0 2) *
            S.base_valuation (c 3 ^ 8 * c 2 * pairwise_wronskian D c 1 0 + (c 1 ^ 8 - c 0 ^ 8) * c 1 * pairwise_wronskian D c 0 2)
          ≤ pair_sup D S.base_valuation c * norm_sup S.base_valuation c ^ 2 * (term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c * norm_sup S.base_valuation c ^ 11) := by
            gcongr
            exact intertwining_structured_decomposition_partition_3 0 2
        _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    have hm := (expansion_valuation_descent_and_permutation_invariance D S.δ0 c).1
    have h_half_dim := (expansion_valuation_descent_and_permutation_invariance D (S.δ d) c).1
    have ht : S.base_valuation (scaled_cross_difference D S.δ0 (four_permutations 1 c) 2 - scaled_cross_difference D (S.δ d) (four_permutations 1 c) 2) ≤
        S.base_valuation 2 ^ 3 * (term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c * norm_sup S.base_valuation c ^ 3) := by
      rw [hm, h_half_dim]; exact homogeneous_component_preserved_under_move
    obtain ⟨choice_I2_lower_bound, choice_alpha_exponential_bound⟩ := valuation_product_bound_with_c1 (S.base_valuation 2) (term_qmmesj S.base_valuation c) (pair_sup D S.base_valuation c) (norm_sup S.base_valuation c)
      (S.base_valuation (c 1)) _ _ exists_lift_with_decomposition hc1 (pow_le_house_pow 1) ht hP
    refine quadratic_approximation_valuation S.base_valuation _ _ _ _ _ (norm_sup S.base_valuation c) _ hB0 hY ?_ ?_
    · rw [map_pow, map_pow, corollary_Q, hb2, top_nonneg.2]; exact choice_I2_lower_bound
    · rw [map_pow, map_pow, corollary_Q, hb2, top_nonneg.2]; exact choice_alpha_exponential_bound
  ·
    rw [(b_pos_2 S.δ0).2] at hY ⊢
    rw [(h_delta_fn S.δ0).2, (h_delta_fn (S.δ d)).2]
    unfold def_valuation_family_main_theorem_4 at hY ⊢
    have corollary_Q : four_permutations 3 c 0 = c 3 := by simp [four_permutations]
    have hB0 : four_permutations 3 c 0 ^ 7 ≠ 0 := pow_ne_zero _ (by rw [corollary_Q]; exact kernel_nonzero_3 3)
    have hP : S.base_valuation (four_permutations 3 c 1 * four_permutations 3 c 2 * pairwise_wronskian D (four_permutations 3 c) 1 3 * pairwise_wronskian D (four_permutations 3 c) 2 3) ≤
        (term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c) ^ 2 * norm_sup S.base_valuation c ^ 6 := by
      have e : four_permutations 3 c 1 * four_permutations 3 c 2 * pairwise_wronskian D (four_permutations 3 c) 1 3 * pairwise_wronskian D (four_permutations 3 c) 2 3 =
          c 2 * c 1 * pairwise_wronskian D c 2 0 * pairwise_wronskian D c 1 0 := by
        simp [four_permutations, pairwise_wronskian]
      rw [e, map_mul, map_mul, map_mul]
      calc S.base_valuation (c 2) * S.base_valuation (c 1) * S.base_valuation (pairwise_wronskian D c 2 0) * S.base_valuation (pairwise_wronskian D c 1 0)
          ≤ norm_sup S.base_valuation c * (term_qmmesj S.base_valuation c * norm_sup S.base_valuation c) * (pair_sup D S.base_valuation c * norm_sup S.base_valuation c ^ 2) *
            (term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c * norm_sup S.base_valuation c ^ 2) := by
            gcongr
            · exact pow_le_house_pow 2
            · exact intertwining_structured_decomposition_partition_3 2 0
        _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    have hm := (expansion_valuation_descent_and_permutation_invariance D S.δ0 c).2
    have h_half_dim := (expansion_valuation_descent_and_permutation_invariance D (S.δ d) c).2
    have ht : S.base_valuation (scaled_cross_difference D S.δ0 (four_permutations 3 c) 0 - scaled_cross_difference D (S.δ d) (four_permutations 3 c) 0) ≤
        S.base_valuation 2 ^ 3 * (term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c * norm_sup S.base_valuation c ^ 3) := by
      rw [hm, h_half_dim]; exact homogeneous_component_preserved_under_move
    obtain ⟨choice_I2_lower_bound, choice_alpha_exponential_bound⟩ := valuation_product_bound_without_c1 (S.base_valuation 2) (term_qmmesj S.base_valuation c) (pair_sup D S.base_valuation c) (norm_sup S.base_valuation c)
      _ _ exists_lift_with_decomposition ht hP
    refine quadratic_approximation_valuation_simplified S.base_valuation _ _ _ _ (norm_sup S.base_valuation c) _ hB0 hY ?_ ?_
    · rw [map_pow, corollary_Q, top_nonneg.2]; exact choice_I2_lower_bound
    · rw [map_pow, corollary_Q, top_nonneg.2]; exact choice_alpha_exponential_bound

end valuation_descent_and_permutation_invariance

theorem existence_of_element_with_valuation_bound (hR : uniform_shift_bound_section_bundle_quotient) (hC : Choice) (hT : choice_nonvanishing) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (hB : height_bounded_by S a (algebraMap K F z) X)
    (h_det_norm_lower_bound : S.base_valuation 2 * X < case_split_companion_value D S.base_valuation S.δ0 a (algebraMap K F z))
    (hmax : ∀ d, case_split_companion_value D (S.w d) (S.δ d) a (algebraMap K F z) ≤ case_split_companion_value D S.base_valuation S.δ0 a (algebraMap K F z))
    (q : Fin 3 × Bool) (hq : def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q))
    (h_intro_hypothesis : ¬ def_valuation_family_main_theorem_10 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q) ≤
      (S.base_valuation 2 * (term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) * pair_sup D S.base_valuation (permuted_b a (algebraMap K F z) q)) ^ 2) ^ 2)
    (lift_zeros_mod_nilpotent : case_split_companion_value D S.base_valuation S.δ0 a (algebraMap K F z) = sup_of_transformed_values D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q)) :
    ∃ (g : F) (k : ℕ), 0 < k ∧ S.base_valuation g * norm_sup S.base_valuation a ^ k = case_split_companion_value D S.base_valuation S.δ0 a (algebraMap K F z) ∧
      ∀ d, S.w d g * norm_sup (S.w d) a ^ k ≤ max (case_split_companion_value D (S.w d) (S.δ d) a (algebraMap K F z)) (S.base_valuation 2 * X) := by
  exact exists_g_k_valuation_bound hC hT K F D S a z X hz hs q hq h_intro_hypothesis lift_zeros_mod_nilpotent fun drop_first_var_aeval transition_matrix_existence d => by
    by_cases hem : term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1
    · refine valuation_triangle_ineq_valuation_order_invariance_and_selection S _ d (valuation_descent_and_permutation_invariance.valuation_drop_unit_case hR hC hT K F D S a z X hz
        hs hB h_det_norm_lower_bound hmax q hq h_intro_hypothesis lift_zeros_mod_nilpotent drop_first_var_aeval transition_matrix_existence d hem) ?_
      by_cases hk : drop_first_var_aeval = 0 ∨ drop_first_var_aeval = 2
      · exact valuation_descent_and_permutation_invariance.descent_step_strict_inequality_case hR hC hT K F D S a z X hz hs hB h_det_norm_lower_bound hmax q hq h_intro_hypothesis lift_zeros_mod_nilpotent
          drop_first_var_aeval transition_matrix_existence d hem hk
      · have key : ∀ k : Fin 4, ¬ (k = 0 ∨ k = 2) → k = 1 ∨ k = 3 := by decide
        exact valuation_descent_and_permutation_invariance.strict_valuation_inequality_for_permuted_element hR hC hT K F D S a z X hz hs hB            h_det_norm_lower_bound hmax q hq h_intro_hypothesis lift_zeros_mod_nilpotent
          drop_first_var_aeval transition_matrix_existence d hem (key drop_first_var_aeval hk)
    · exact valuation_triangle_ineq_valuation_order_invariance_and_selection S _ d (valuation_descent_and_permutation_invariance.valuation_drop_nonunit_case hR hC hT K F D S a z X hz
        hs hB h_det_norm_lower_bound hmax q hq h_intro_hypothesis lift_zeros_mod_nilpotent drop_first_var_aeval transition_matrix_existence d hem) (valuation_descent_and_permutation_invariance.descent_step_strict_inequality hR hC hT K F D S
        a z X hz hs hB h_det_norm_lower_bound hmax q hq h_intro_hypothesis lift_zeros_mod_nilpotent drop_first_var_aeval transition_matrix_existence d hem)

def permutation_index_map (q : Fin 3 × Bool) : Fin 4 → Fin 4 :=
  if q.2 then ![![2, 3, 0, 1], ![1, 3, 0, 2], ![2, 1, 0, 3]] q.1
  else ![![0, 1, 2, 3], ![0, 2, 1, 3], ![0, 3, 2, 1]] q.1

def scalar_factor_for_permutation {F : Type} [Field F] (ζ : F) (q : Fin 3 × Bool) (i : Fin 4) : F :=
  if q.1 = 2 ∧ (i = 1 ∨ i = 3) then ζ else 1

theorem decomposition_valuation_order_invariance_and_selection {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool)
    (i : Fin 4) : permuted_b a ζ q i = scalar_factor_for_permutation ζ q i * a (permutation_index_map q i) := by
  obtain ⟨j, s⟩ := q
  fin_cases j <;> cases s <;> fin_cases i <;>
    simp [permuted_b, conditional_swap, flat_case_split, swap_last_two, scalar_factor_for_permutation, permutation_index_map]

theorem valuation_of_equals_valuation_of_permuted {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F) {ζ : F}
    (hζ : v ζ = 1) (q : Fin 3 × Bool) (i : Fin 4) :
    v (permuted_b a ζ q i) = v (a (permutation_index_map q i)) := by
  rw [decomposition_valuation_order_invariance_and_selection, map_mul]; unfold scalar_factor_for_permutation; split_ifs <;> simp [hζ]

theorem under_permutation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) (q : Fin 3 × Bool) (i j : Fin 4) :
    pairwise_wronskian D (permuted_b a ζ q) i j = scalar_factor_for_permutation ζ q i * scalar_factor_for_permutation ζ q j *
        pairwise_wronskian D a (permutation_index_map q i) (permutation_index_map q j) := by
  have hu : ∀ k, D (scalar_factor_for_permutation ζ q k) = 0 := by
    intro k; unfold scalar_factor_for_permutation; split_ifs
    · exact hD
    · simp
  simp only [pairwise_wronskian, decomposition_valuation_order_invariance_and_selection, Derivation.leibniz, hu, smul_eq_mul]; ring

theorem valuation_permutation_invariant_valuation_order_invariance_and_selection {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) (boolean_component_weight : v ζ = 1)
    (q : Fin 3 × Bool) (i j : Fin 4) : v (pairwise_wronskian D (permuted_b a ζ q) i j) =
      v (pairwise_wronskian D a (permutation_index_map q i) (permutation_index_map q j)) := by
  rw [under_permutation D a ζ hD, map_mul, map_mul]; unfold scalar_factor_for_permutation; split_ifs <;> simp [boolean_component_weight]

theorem permutation_uniqueness_from_valuation_pattern (f : Fin 4 → Γ) (N : Γ) (q q' : Fin 3 × Bool)
    (h0 : f (permutation_index_map q 0) < N) (h1 : f (permutation_index_map q 1) < N)
    (e0 : f (permutation_index_map q' 0) = N) (e1 : f (permutation_index_map q' 1) = N)
    (h_log_sum_two_three : f (permutation_index_map q' 2) = N ∨ f (permutation_index_map q' 3) = N) : q' = q := by
  obtain ⟨i, s⟩ := q
  obtain ⟨j, t⟩ := q'
  fin_cases i <;> fin_cases j <;> cases s <;> cases t <;>
    simp [permutation_index_map] at h0 h1 e0 e1 h_log_sum_two_three ⊢ <;> rcases h_log_sum_two_three with e | e <;> simp_all

theorem valuation_max_constraint_eighth_power {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hm : max (v (c 0)) (v (c 1)) < norm_sup v c) :
    v (c 2) = norm_sup v c ∧ v (c 3) = norm_sup v c := by
  have hs : norm_sup v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := fin_four_sup_equals_nested_max
  have h23 : max (v (c 2)) (v (c 3)) = norm_sup v c := by
    rcases le_total (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) with h | h
    · rw [hs, max_eq_right h]
    · rw [hs, max_eq_left h] at hm; exact absurd hm (lt_irrefl _)
  have hd : v (c 3 ^ 8 - c 2 ^ 8) < norm_sup v c ^ 8 := by
    have : c 3 ^ 8 - c 2 ^ 8 = c 1 ^ 8 - c 0 ^ 8 := by linear_combination heq
    rw [this]
    apply Valuation.map_sub_lt
    · rw [map_pow]
      exact pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_right _ _) hm) zero_le' (by norm_num)
    · rw [map_pow]
      exact pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_left _ _) hm) zero_le' (by norm_num)
  rcases lt_trichotomy (v (c 2)) (v (c 3)) with h | h | h
  · exfalso
    have h3 : v (c 3) = norm_sup v c := by rw [← h23, max_eq_right h.le]
    have z_sub_x_ne_zero : v (c 2 ^ 8) < v (c 3 ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left v z_sub_x_ne_zero, map_pow, h3] at hd
    exact lt_irrefl _ hd
  · exact ⟨by rw [← h23, ← h, max_self], by rw [← h23, h, max_self]⟩
  · exfalso
    have h2 : v (c 2) = norm_sup v c := by rw [← h23, max_eq_left h.le]
    have z_sub_x_ne_zero : v (c 3 ^ 8) < v (c 2 ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right v z_sub_x_ne_zero, map_pow, h2] at hd
    exact lt_irrefl _ hd

theorem positive_when_nonzero {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (hc : c 0 ≠ 0) : 0 < norm_sup v c :=
  lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hc))
    (Finset.le_sup (f := fun i => v (c i)) (Finset.mem_univ 0))

theorem max_val_le_wronskian_bound {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F) :
    max (v (c 0)) (v (c 1)) ≤ norm_sup v c :=
  max_le (Finset.le_sup (f := fun i => v (c i)) (Finset.mem_univ 0))
    (Finset.le_sup (f := fun i => v (c i)) (Finset.mem_univ 1))

theorem e_lt_one_iff_max_lt_n {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (hc : 0 < norm_sup v c) : term_qmmesj v c < 1 ↔ max (v (c 0)) (v (c 1)) < norm_sup v c := by
  unfold term_qmmesj; rw [div_lt_iff₀ hc, one_mul]

theorem unique_index_under_valuation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hz : ζ ^ 8 = -1) (hs : sub_equiv_inductive D a)
    (q q' : Fin 3 × Bool) (hq : term_qmmesj v (permuted_b a ζ q) < 1) (hr : def_valuation_family_main_theorem_9 D v δ (permuted_b a ζ q')) :
    q' = q := by
  have boolean_component_weight : v ζ = 1 := zeta_valuation_trivial v hz
  have hN : ∀ q, norm_sup v (permuted_b a ζ q) = norm_sup v a := valuation_invariant_under_specific_transform v a boolean_component_weight
  have hpos : 0 < norm_sup v a := positive_when_nonzero v a (hs.ne 0)
  unfold def_valuation_family_main_theorem_9 at hr
  split_ifs at hr with h
  · exact index_uniqueness D v a _ hz hs q' q h hq
  · obtain ⟨he, hb, -, -⟩ := hr
    have norm_inv_two_rat_le_one := (e_lt_one_iff_max_lt_n v _ (by rw [hN]; exact hpos)).mp hq
    rw [hN] at norm_inv_two_rat_le_one
    set c := permuted_b a ζ q' with hc
    have hm : max (v (c 0)) (v (c 1)) = norm_sup v a := by
      rw [e_lt_one_iff_max_lt_n v c (by rw [hN]; exact hpos), hN] at h
      exact le_antisymm (by rw [← hN q']; exact max_val_le_wronskian_bound v c) (not_lt.mp h)
    have height_zero_one_bound : v (c 0) = v (c 1) := by
      by_contra kernel_nonzero_3
      unfold term_ajacic at hb
      rw [div_lt_iff₀ (pow_pos (by rw [hN]; exact hpos) 8), one_mul, hN] at hb
      rcases lt_or_gt_of_ne kernel_nonzero_3 with hl | hl
      · have z_sub_x_ne_zero : v (c 0 ^ 8) < v (c 1 ^ 8) := by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le' (by norm_num)
        rw [diff_eighth_powers, Valuation.map_sub_eq_of_lt_right v z_sub_x_ne_zero, map_pow, ← hm, max_eq_right hl.le] at hb
        exact lt_irrefl _ hb
      · have z_sub_x_ne_zero : v (c 1 ^ 8) < v (c 0 ^ 8) := by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le' (by norm_num)
        rw [diff_eighth_powers, Valuation.map_sub_eq_of_lt_left v z_sub_x_ne_zero, map_pow, ← hm, max_eq_left hl.le] at hb
        exact lt_irrefl _ hb
    have norm_eq_a : norm_sup v (swap_last_two c) = norm_sup v c := by simpa [four_permutations] using valuation_invariant_under_cyclic_permutation v c 2
    have coroot_commutes_with_other_e : max (v (c 2)) (v (c 3)) = norm_sup v a := by
      unfold term_qmmesj at he
      rw [div_eq_one_iff_eq (ne_of_gt (by rw [norm_eq_a, hN]; exact hpos)), norm_eq_a, hN] at he
      simpa [swap_last_two] using he
    have e0 : v (c 0) = norm_sup v a := by rw [← hm, ← height_zero_one_bound, max_self]
    have e1 : v (c 1) = norm_sup v a := by rw [← height_zero_one_bound]; exact e0
    refine permutation_uniqueness_from_valuation_pattern (fun i => v (a i)) (norm_sup v a) q q' ?_ ?_ ?_ ?_ ?_
    · show v (a _) < _
      rw [← valuation_of_equals_valuation_of_permuted v a boolean_component_weight]; exact lt_of_le_of_lt (le_max_left _ _) norm_inv_two_rat_le_one
    · show v (a _) < _
      rw [← valuation_of_equals_valuation_of_permuted v a boolean_component_weight]; exact lt_of_le_of_lt (le_max_right _ _) norm_inv_two_rat_le_one
    · show v (a _) = _
      rw [← valuation_of_equals_valuation_of_permuted v a boolean_component_weight]; exact e0
    · show v (a _) = _
      rw [← valuation_of_equals_valuation_of_permuted v a boolean_component_weight]; exact e1
    · show v (a _) = _ ∨ v (a _) = _
      rw [← valuation_of_equals_valuation_of_permuted v a boolean_component_weight, ← valuation_of_equals_valuation_of_permuted v a boolean_component_weight]
      rcases max_choice (v (c 2)) (v (c 3)) with h' | h'
      · left; rw [← h']; exact coroot_commutes_with_other_e
      · right; rw [← h']; exact coroot_commutes_with_other_e

theorem monotone_valuation_order_invariance_and_selection_2 {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : log_cubed_bound x ≤ log_cubed_bound y := by
  have hy : y ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hx) h)
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [log_cubed_bound, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le] at h
  rcases Prod.Lex.le_iff.mp h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

theorem multiplicative_valuation_order_invariance_and_selection_2 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : log_cubed_bound (x * y) = log_cubed_bound x + log_cubed_bound y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [log_cubed_bound, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.fst_add]

theorem index0_expansion {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b f : Fin 4 → F) : three_by_three_determinant_minor D b f 0 = f 1 * pairwise_wronskian D b 2 3 - f 2 * pairwise_wronskian D b 1 3 + f 3 * pairwise_wronskian D b 1 2 := by
  simp [three_by_three_determinant_minor, Matrix.det_fin_three, pairwise_wronskian]; ring

theorem index2_expansion {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b f : Fin 4 → F) : three_by_three_determinant_minor D b f 2 = f 0 * pairwise_wronskian D b 1 3 - f 1 * pairwise_wronskian D b 0 3 + f 3 * pairwise_wronskian D b 0 1 := by
  simp [three_by_three_determinant_minor, Matrix.det_fin_three, pairwise_wronskian, Fin.succAbove]; ring

theorem diff_index0 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (φ : F) (b : Fin 4 → F) : scaled_cross_difference D δ' b 0 - scaled_cross_difference D δ b 0 =
      4 * ((δ' (b 1) - δ (b 1) - φ * D (b 1)) * pairwise_wronskian D b 2 3 -
        (δ' (b 2) - δ (b 2) - φ * D (b 2)) * pairwise_wronskian D b 1 3 +
          (δ' (b 3) - δ (b 3) - φ * D (b 3)) * pairwise_wronskian D b 1 2) := by
  simp only [scaled_cross_difference, index0_expansion, Function.comp]; unfold pairwise_wronskian; ring

theorem diff_index2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (φ : F) (b : Fin 4 → F) : scaled_cross_difference D δ' b 2 - scaled_cross_difference D δ b 2 =
      4 * ((δ' (b 0) - δ (b 0) - φ * D (b 0)) * pairwise_wronskian D b 1 3 -
        (δ' (b 1) - δ (b 1) - φ * D (b 1)) * pairwise_wronskian D b 0 3 +
          (δ' (b 3) - δ (b 3) - φ * D (b 3)) * pairwise_wronskian D b 0 1) := by
  simp only [scaled_cross_difference, index2_expansion, Function.comp]; unfold pairwise_wronskian; ring

theorem valuation_bound_linear_combination {F : Type} [Field F] (v : Valuation F Γ) (x y z : F) (B : Γ)
    (hx : v x ≤ B) (hy : v y ≤ B) (hz : v z ≤ B) : v (4 * (x - y + z)) ≤ v 4 * B := by
  rw [map_mul]; exact mul_le_mul_right (Valuation.map_add_le v (Valuation.map_sub_le v hx hy) hz) _

theorem valuation_bound_product {F : Type} [Field F] (v : Valuation F Γ) (e b p : F) (B : Γ)
    (he : v e ≤ v 2 * v b) (hb : v b * v p ≤ B) : v (e * p) ≤ v 2 * B := by
  rw [map_mul]
  calc v e * v p ≤ v 2 * v b * v p := mul_le_mul_left he _
    _ = v 2 * (v b * v p) := mul_assoc _ _ _
    _ ≤ v 2 * B := mul_le_mul_right hb _

theorem perturbation_valuation_strict {F : Type} [Field F] (v : Valuation F Γ) (p m m' r : F) (t : Γ)
    (h2 : v 2 < 1) (ht : v (m' - m) ≤ t) (ha : v p * t ^ 2 < v (p * m ^ 2 + r))
    (hb : v 2 * v r < v (p * m ^ 2 + r)) :
    v ((p * m' ^ 2 + r) - (p * m ^ 2 + r)) < v (p * m ^ 2 + r) := by
  have hG : 0 < v (p * m ^ 2 + r) := lt_of_le_of_lt zero_le' hb
  have hk : (p * m' ^ 2 + r) - (p * m ^ 2 + r) = p * (m' - m) * ((m' - m) + 2 * m) := by ring
  rw [hk, map_mul, map_mul]
  rcases le_total (v (2 * m)) (v (m' - m)) with h | h
  · have h1 : v ((m' - m) + 2 * m) ≤ t := le_trans (Valuation.map_add_le v le_rfl h) ht
    calc v p * v (m' - m) * v ((m' - m) + 2 * m) ≤ v p * t * t :=
          mul_le_mul' (mul_le_mul_right ht _) h1
      _ = v p * t ^ 2 := by rw [mul_assoc, ← pow_two]
      _ < _ := ha
  · have h1 : v ((m' - m) + 2 * m) ≤ v (2 * m) := Valuation.map_add_le v h le_rfl
    have pm_intertwining : v (p * m ^ 2) ≤ max (v (p * m ^ 2 + r)) (v r) := by
      have := Valuation.map_sub v (p * m ^ 2 + r) r
      rwa [add_sub_cancel_right] at this
    have blocks_eq : v 2 * (v 2 * max (v (p * m ^ 2 + r)) (v r)) < v (p * m ^ 2 + r) := by
      rcases le_total (v (p * m ^ 2 + r)) (v r) with h' | h'
      · rw [max_eq_right h']
        exact lt_of_le_of_lt (mul_le_of_le_one_left' h2.le) hb
      · rw [max_eq_left h']
        exact lt_of_le_of_lt (mul_le_of_le_one_left' h2.le) (mul_lt_of_lt_one_left hG h2)
    calc v p * v (m' - m) * v ((m' - m) + 2 * m) ≤ v p * v (2 * m) * v (2 * m) :=
          mul_le_mul' (mul_le_mul_right h _) h1
      _ = v 2 * (v 2 * v (p * m ^ 2)) := by simp only [map_mul, map_pow, pow_two]; ac_rfl
      _ ≤ v 2 * (v 2 * max (v (p * m ^ 2 + r)) (v r)) :=
          mul_le_mul_right (mul_le_mul_right pm_intertwining _) _
      _ < _ := blocks_eq

def fin4_pairwise_swap_valuation_order_invariance_and_selection (k : Fin 4) : Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]] k

theorem eq_compose_swap {F : Type} [Field F] (c : Fin 4 → F) (k i : Fin 4) :
    four_permutations k c i = c (fin4_pairwise_swap_valuation_order_invariance_and_selection k i) := by
  fin_cases k <;> fin_cases i <;> simp [four_permutations, swap_last_two, fin4_pairwise_swap_valuation_order_invariance_and_selection]

theorem permutation_invariance_valuation_order_invariance_and_selection {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (c : Fin 4 → F) (k i j : Fin 4) :
    pairwise_wronskian D (four_permutations k c) i j = pairwise_wronskian D c (fin4_pairwise_swap_valuation_order_invariance_and_selection k i) (fin4_pairwise_swap_valuation_order_invariance_and_selection k j) := by
  simp only [pairwise_wronskian, eq_compose_swap]

theorem perturbation_valuation_bound_valuation_order_invariance_and_selection {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ δ' : F → F) (φ : F) (b : Fin 4 → F) (N s T X : Γ) (h2 : v 2 < 1)
    (hc : ∀ i, v (δ' (b i) - δ (b i) - φ * D (b i)) ≤ v 2 * v (b i))
    (h0 : v (b 0) ≤ s) (h1 : v (b 1) ≤ s) (hb2 : v (b 2) = N) (h_growth_bound_5 : v (b 3) = N)
    (hsN : s ≤ N) (hT : ∀ i j, v (pairwise_wronskian D b i j) ≤ T) (hP : N * v (pairwise_wronskian D b 0 1) ≤ s * T)
    (hX1 : (s * T) ^ 2 ≤ X * N ^ 6) (hX2 : v (pairwise_wronskian D b 0 1) * T ≤ X * N ^ 4)
    (hg : v 2 * X < v (def_valuation_family_main_theorem_5 D δ b) * N) : v (def_valuation_family_main_theorem_5 D δ' b - def_valuation_family_main_theorem_5 D δ b) < v (def_valuation_family_main_theorem_5 D δ b) := by
  have hN : 0 < N := by
    rcases (zero_le' : 0 ≤ N).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hg; exact absurd hg (not_lt.mpr zero_le')
  have h_four_le_v : v 4 = v 2 ^ 2 := by rw [← map_pow]; norm_num
  set m := scaled_cross_difference D δ b 2
  set m' := scaled_cross_difference D δ' b 2
  set R := pairwise_wronskian D b 1 3 * (b 2 ^ 8 * b 3 * pairwise_wronskian D b 0 1 + diff_eighth_powers b * b 0 * pairwise_wronskian D b 1 3)
  have e : def_valuation_family_main_theorem_5 D δ b = (b 0 ^ 7 * m ^ 2 + R) / b 2 ^ 14 := rfl
  have e' : def_valuation_family_main_theorem_5 D δ' b = (b 0 ^ 7 * m' ^ 2 + R) / b 2 ^ 14 := rfl
  have hd : def_valuation_family_main_theorem_5 D δ' b - def_valuation_family_main_theorem_5 D δ b =
      ((b 0 ^ 7 * m' ^ 2 + R) - (b 0 ^ 7 * m ^ 2 + R)) / b 2 ^ 14 := by rw [e, e', div_sub_div_same]
  have h_v_pow_val : v (b 2 ^ 14) = N ^ 14 := by rw [map_pow, hb2]
  have hG : v (b 0 ^ 7 * m ^ 2 + R) = v (def_valuation_family_main_theorem_5 D δ b) * N ^ 14 := by
    rw [e, map_div₀, h_v_pow_val, div_mul_cancel₀ _ (pow_pos hN 14).ne']
  have ht : v (m' - m) ≤ v 4 * (v 2 * (s * T)) := by
    rw [diff_index2]
    apply valuation_bound_linear_combination
    · exact valuation_bound_product v _ _ _ _ (hc 0) (mul_le_mul' h0 (hT 1 3))
    · exact valuation_bound_product v _ _ _ _ (hc 1) (mul_le_mul' h1 (hT 0 3))
    · exact valuation_bound_product v _ _ _ _ (hc 3) (by rw [h_growth_bound_5]; exact hP)
  have hlt : v 2 * X * N ^ 13 < v (b 0 ^ 7 * m ^ 2 + R) := by
    rw [hG]
    calc v 2 * X * N ^ 13 < v (def_valuation_family_main_theorem_5 D δ b) * N * N ^ 13 :=
          mul_lt_mul_of_pos_right hg (pow_pos hN 13)
      _ = v (def_valuation_family_main_theorem_5 D δ b) * N ^ 14 := by rw [mul_assoc, ← pow_succ']
  have ha : v (b 0 ^ 7) * (v 4 * (v 2 * (s * T))) ^ 2 < v (b 0 ^ 7 * m ^ 2 + R) := by
    refine lt_of_le_of_lt ?_ hlt
    calc v (b 0 ^ 7) * (v 4 * (v 2 * (s * T))) ^ 2 = v (b 0) ^ 7 * v 2 ^ 6 * (s * T) ^ 2 := by
          rw [map_pow, h_four_le_v]; simp only [mul_pow, ← pow_mul, ← mul_assoc]
          rw [mul_assoc (v (b 0) ^ 7) (v 2 ^ 4), ← pow_add]
      _ ≤ N ^ 7 * v 2 * (X * N ^ 6) :=
          mul_le_mul' (mul_le_mul' (pow_le_pow_left₀ zero_le' (h0.trans hsN) 7)
            (pow_le_of_le_one zero_le' h2.le (by norm_num))) hX1
      _ = v 2 * X * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hR : v R ≤ X * N ^ 13 := by
    have hR' : R = pairwise_wronskian D b 1 3 * (b 2 ^ 8 * b 3 * pairwise_wronskian D b 0 1) +
        pairwise_wronskian D b 1 3 * (diff_eighth_powers b * b 0 * pairwise_wronskian D b 1 3) := by rw [← mul_add]
    rw [hR']
    apply Valuation.map_add_le
    · rw [map_mul, map_mul, map_mul, map_pow, hb2, h_growth_bound_5]
      calc v (pairwise_wronskian D b 1 3) * (N ^ 8 * N * v (pairwise_wronskian D b 0 1))
          = N ^ 9 * (v (pairwise_wronskian D b 0 1) * v (pairwise_wronskian D b 1 3)) := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ N ^ 9 * (X * N ^ 4) := mul_le_mul_right (le_trans
            (mul_le_mul_right (hT 1 3) _) hX2) _
        _ = X * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · have hbe : v (diff_eighth_powers b) ≤ s ^ 8 := by
        unfold diff_eighth_powers
        apply Valuation.map_sub_le <;> rw [map_pow]
        · exact pow_le_pow_left₀ zero_le' h0 8
        · exact pow_le_pow_left₀ zero_le' h1 8
      rw [map_mul, map_mul, map_mul]
      calc v (pairwise_wronskian D b 1 3) * (v (diff_eighth_powers b) * v (b 0) * v (pairwise_wronskian D b 1 3))
          ≤ T * (s ^ 8 * s * T) :=
            mul_le_mul' (hT 1 3) (mul_le_mul' (mul_le_mul' hbe h0) (hT 1 3))
        _ = s ^ 7 * (s * T) ^ 2 := by simp only [pow_succ, pow_zero, one_mul, mul_pow]; ac_rfl
        _ ≤ N ^ 7 * (X * N ^ 6) := mul_le_mul' (pow_le_pow_left₀ zero_le' hsN 7) hX1
        _ = X * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hb : v 2 * v R < v (b 0 ^ 7 * m ^ 2 + R) := by
    refine lt_of_le_of_lt ?_ hlt
    rw [mul_assoc]; exact mul_le_mul_right hR _
  have hc' := perturbation_valuation_strict v (b 0 ^ 7) m m' R _ h2 ht ha hb
  rw [hd, map_div₀, h_v_pow_val, e, map_div₀, h_v_pow_val]
  exact (div_lt_div_iff_of_pos_right (pow_pos hN 14)).mpr hc'

theorem perturbed_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ δ' : F → F) (φ : F) (b : Fin 4 → F) (N s T X : Γ) (h2 : v 2 < 1)
    (hc : ∀ i, v (δ' (b i) - δ (b i) - φ * D (b i)) ≤ v 2 * v (b i))
    (corollary_Q : v (b 0) = N) (hb1 : v (b 1) = N) (h2s : v (b 2) ≤ s) (h3 : v (b 3) ≤ s)
    (hsN : s ≤ N) (hT : ∀ i j, v (pairwise_wronskian D b i j) ≤ T) (hP : N * v (pairwise_wronskian D b 2 3) ≤ s * T)
    (hX1 : (s * T) ^ 2 ≤ X * N ^ 6) (hX2 : v (pairwise_wronskian D b 2 3) * T ≤ X * N ^ 4)
    (hg : v 2 * X < v (def_valuation_family_main_theorem_4 D δ b) * N) : v (def_valuation_family_main_theorem_4 D δ' b - def_valuation_family_main_theorem_4 D δ b) < v (def_valuation_family_main_theorem_4 D δ b) := by
  have hN : 0 < N := by
    rcases (zero_le' : 0 ≤ N).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hg; exact absurd hg (not_lt.mpr zero_le')
  have h_four_le_v : v 4 = v 2 ^ 2 := by rw [← map_pow]; norm_num
  set m := scaled_cross_difference D δ b 0
  set m' := scaled_cross_difference D δ' b 0
  set R := b 1 * b 2 * pairwise_wronskian D b 1 3 * pairwise_wronskian D b 2 3
  have e : def_valuation_family_main_theorem_4 D δ b = (1 * m ^ 2 + R) / b 0 ^ 7 := by rw [one_mul]; rfl
  have e' : def_valuation_family_main_theorem_4 D δ' b = (1 * m' ^ 2 + R) / b 0 ^ 7 := by rw [one_mul]; rfl
  have hd : def_valuation_family_main_theorem_4 D δ' b - def_valuation_family_main_theorem_4 D δ b = ((1 * m' ^ 2 + R) - (1 * m ^ 2 + R)) / b 0 ^ 7 := by
    rw [e, e', div_sub_div_same]
  have field_extension_transfer : v (b 0 ^ 7) = N ^ 7 := by rw [map_pow, corollary_Q]
  have hG : v (1 * m ^ 2 + R) = v (def_valuation_family_main_theorem_4 D δ b) * N ^ 7 := by
    rw [e, map_div₀, field_extension_transfer, div_mul_cancel₀ _ (pow_pos hN 7).ne']
  have ht : v (m' - m) ≤ v 4 * (v 2 * (s * T)) := by
    rw [diff_index0]
    apply valuation_bound_linear_combination
    · exact valuation_bound_product v _ _ _ _ (hc 1) (by rw [hb1]; exact hP)
    · exact valuation_bound_product v _ _ _ _ (hc 2) (mul_le_mul' h2s (hT 1 3))
    · exact valuation_bound_product v _ _ _ _ (hc 3) (mul_le_mul' h3 (hT 1 2))
  have hlt : v 2 * X * N ^ 6 < v (1 * m ^ 2 + R) := by
    rw [hG]
    calc v 2 * X * N ^ 6 < v (def_valuation_family_main_theorem_4 D δ b) * N * N ^ 6 :=
          mul_lt_mul_of_pos_right hg (pow_pos hN 6)
      _ = v (def_valuation_family_main_theorem_4 D δ b) * N ^ 7 := by rw [mul_assoc, ← pow_succ']
  have ha : v 1 * (v 4 * (v 2 * (s * T))) ^ 2 < v (1 * m ^ 2 + R) := by
    refine lt_of_le_of_lt ?_ hlt
    calc v 1 * (v 4 * (v 2 * (s * T))) ^ 2 = v 2 ^ 6 * (s * T) ^ 2 := by
          rw [map_one, one_mul, h_four_le_v]; simp only [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add]
      _ ≤ v 2 * (X * N ^ 6) :=
          mul_le_mul' (pow_le_of_le_one zero_le' h2.le (by norm_num)) hX1
      _ = v 2 * X * N ^ 6 := (mul_assoc _ _ _).symm
  have hR : v R ≤ X * N ^ 6 := by
    rw [map_mul, map_mul, map_mul, hb1]
    calc N * v (b 2) * v (pairwise_wronskian D b 1 3) * v (pairwise_wronskian D b 2 3)
          = N * v (b 2) * (v (pairwise_wronskian D b 2 3) * v (pairwise_wronskian D b 1 3)) := by ac_rfl
      _ ≤ N * N * (v (pairwise_wronskian D b 2 3) * T) :=
          mul_le_mul' (mul_le_mul_right (h2s.trans hsN) N) (mul_le_mul_right (hT 1 3) _)
      _ ≤ N * N * (X * N ^ 4) := mul_le_mul_right hX2 _
      _ = X * N ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hb : v 2 * v R < v (1 * m ^ 2 + R) := by
    refine lt_of_le_of_lt ?_ hlt
    rw [mul_assoc]; exact mul_le_mul_right hR _
  have hc' := perturbation_valuation_strict v 1 m m' R _ h2 ht ha hb
  rw [hd, map_div₀, field_extension_transfer, e, map_div₀, field_extension_transfer]
  exact (div_lt_div_iff_of_pos_right (pow_pos hN 7)).mpr hc'

theorem eq_strict_case {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (h0 : v (b 0) < norm_sup v b)
    (h2 : v (b 2) = norm_sup v b) : select_derivation_by_valuation_comparison D v δ b = def_valuation_family_main_theorem_5 D δ b := by
  unfold select_derivation_by_valuation_comparison; rw [if_neg h0.ne, if_pos h2]

theorem eq_equality_case {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (h0 : v (b 0) = norm_sup v b) :
    select_derivation_by_valuation_comparison D v δ b = def_valuation_family_main_theorem_4 D δ b := by
  unfold select_derivation_by_valuation_comparison; rw [if_pos h0]

theorem valuation_div_mul_law (x y n : Γ) : x / n * (y / n ^ 2) = x * y / n ^ 3 := by
  rw [div_mul_div_comm, ← pow_succ']

theorem existence_of_power_bound_element (hR : uniform_shift_bound_section_bundle_quotient) (hC : Choice) (hT : choice_nonvanishing) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (hB : height_bounded_by S a (algebraMap K F z) X)
    (h_det_norm_lower_bound : S.base_valuation 2 * X < case_split_companion_value D S.base_valuation S.δ0 a (algebraMap K F z))
    (hmax : ∀ d, case_split_companion_value D (S.w d) (S.δ d) a (algebraMap K F z) ≤ case_split_companion_value D S.base_valuation S.δ0 a (algebraMap K F z))
    (hno : ¬ ∃ q, def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q))
    (q : Fin 3 × Bool) (hq : term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1)
    (lift_zeros_mod_nilpotent : case_split_companion_value D S.base_valuation S.δ0 a (algebraMap K F z) = sup_of_transformed_values D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q)) :
    ∃ (g : F) (k : ℕ), 0 < k ∧ S.base_valuation g * norm_sup S.base_valuation a ^ k = case_split_companion_value D S.base_valuation S.δ0 a (algebraMap K F z) ∧
      ∀ d, S.w d g * norm_sup (S.w d) a ^ k ≤ max (case_split_companion_value D (S.w d) (S.δ d) a (algebraMap K F z)) (S.base_valuation 2 * X) := by
  have hT' := hT K F D S a z X hz hs
  have z_pow_eight_eq_neg_one : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  generalize algebraMap K F z = ζ at hT' z_pow_eight_eq_neg_one hD hB h_det_norm_lower_bound hmax hno hq lift_zeros_mod_nilpotent ⊢
  have boolean_component_weight : ∀ v : Valuation F Γ, v ζ = 1 := fun v => zeta_valuation_trivial v z_pow_eight_eq_neg_one
  have eval2_homogeneous_scaling_compatible_embedding_lifting : sub_equiv_inductive D (permuted_b a ζ q) := (hC K F D S.base_valuation S.δ0 a ζ S.small S.alpha_idempotent_on_projection z_pow_eight_eq_neg_one hs q).1
  have hN : ∀ v : Valuation F Γ, norm_sup v (permuted_b a ζ q) = norm_sup v a := fun v => valuation_invariant_under_specific_transform v a (boolean_component_weight v) q
  have h_cast_left : ∀ (v : Valuation F Γ) k, norm_sup v (four_permutations k (permuted_b a ζ q)) = norm_sup v a :=
    fun v k => by rw [valuation_invariant_under_cyclic_permutation, hN]
  have hpos : ∀ v : Valuation F Γ, 0 < norm_sup v a := fun v => positive_when_nonzero v a (hs.ne 0)
  have aeval_homogeneous_scaling_span_integrality_transcendence : ∀ v : Valuation F Γ, term_qmmesj v (permuted_b a ζ q) < 1 →
      max (v (permuted_b a ζ q 0)) (v (permuted_b a ζ q 1)) < norm_sup v a ∧ v (permuted_b a ζ q 2) = norm_sup v a ∧
        v (permuted_b a ζ q 3) = norm_sup v a := by
    intro v h
    have h1 := (e_lt_one_iff_max_lt_n v _ (by rw [hN]; exact hpos v)).mp h
    rw [hN] at h1
    obtain ⟨e2, ratio_bilinear_derivation_difference⟩ := valuation_max_constraint_eighth_power v _ eval2_homogeneous_scaling_compatible_embedding_lifting.eq (by rw [hN]; exact h1)
    rw [hN] at e2 ratio_bilinear_derivation_difference
    exact ⟨h1, e2, ratio_bilinear_derivation_difference⟩
  obtain ⟨hm0, aeval_scaling_result, h_integrality_2⟩ := aeval_homogeneous_scaling_span_integrality_transcendence S.base_valuation hq
  have h_fourth_component_2 : ∀ d, term_qmmesj (S.w d) (permuted_b a ζ q) < 1 := by
    intro d
    rw [e_lt_one_iff_max_lt_n _ _ (by rw [hN]; exact hpos _), hN]
    have u : S.w d (permuted_b a ζ q 2) ≤ norm_sup (S.w d) a := by
      rw [← hN (S.w d)]
      exact Finset.le_sup (f := fun i => S.w d (permuted_b a ζ q i)) (Finset.mem_univ 2)
    have relative_measure_of_cell_submodule : S.base_valuation (permuted_b a ζ q 0) < S.base_valuation (permuted_b a ζ q 2) := by
      rw [aeval_scaling_result]; exact lt_of_le_of_lt (le_max_left _ _) hm0
    have l1 : S.base_valuation (permuted_b a ζ q 1) < S.base_valuation (permuted_b a ζ q 2) := by
      rw [aeval_scaling_result]; exact lt_of_le_of_lt (le_max_right _ _) hm0
    exact max_lt ((valuation_order_respects_height S relative_measure_of_cell_submodule d).trans_le u) ((valuation_order_respects_height S l1 d).trans_le u)
  set c := permuted_b a ζ q with h_c_def_4
  set N := norm_sup S.base_valuation a with card_def_x
  set s := max (S.base_valuation (c 0)) (S.base_valuation (c 1)) with h_sigma_over_sqrt_m
  set T := Finset.univ.sup fun p : Fin 4 × Fin 4 => S.base_valuation (pairwise_wronskian D c p.1 p.2) with ht_def
  set domain_equiv_transfer := Finset.univ.sup fun p : Fin 4 × Fin 4 => S.base_valuation (pairwise_wronskian D a p.1 p.2) with h_kernel_sup
  have h_intro_14 : 0 < N := hpos S.base_valuation
  have hsN : s ≤ N := hm0.le
  have h_continuous : ∀ i j, S.base_valuation (pairwise_wronskian D c i j) ≤ T := fun i j =>
    Finset.le_sup (f := fun p : Fin 4 × Fin 4 => S.base_valuation (pairwise_wronskian D c p.1 p.2)) (Finset.mem_univ (i, j))
  have h_t_le_kernel_valuation : T ≤ domain_equiv_transfer := Finset.sup_le fun p _ => by
    show S.base_valuation (pairwise_wronskian D c p.1 p.2) ≤ domain_equiv_transfer
    rw [h_c_def_4, valuation_permutation_invariant_valuation_order_invariance_and_selection D S.base_valuation a ζ hD (boolean_component_weight _)]
    exact Finset.le_sup (f := fun p : Fin 4 × Fin 4 => S.base_valuation (pairwise_wronskian D a p.1 p.2))
      (Finset.mem_univ (permutation_index_map q p.1, permutation_index_map q p.2))
  have hP : N * S.base_valuation (pairwise_wronskian D c 0 1) ≤ s * T := by
    have fiber_product_construction : c 2 * pairwise_wronskian D c 0 1 = c 0 * pairwise_wronskian D c 2 1 - c 1 * pairwise_wronskian D c 2 0 := by unfold pairwise_wronskian; ring
    have h := congrArg S.base_valuation fiber_product_construction
    rw [map_mul, aeval_scaling_result] at h
    rw [h]
    apply Valuation.map_sub_le <;> rw [map_mul]
    · exact mul_le_mul' (le_max_left _ _) (h_continuous 2 1)
    · exact mul_le_mul' (le_max_right _ _) (h_continuous 2 0)
  have h_val_subring_ne_zero : S.base_valuation (pairwise_wronskian D c 1 0) = S.base_valuation (pairwise_wronskian D c 0 1) := by
    rw [show pairwise_wronskian D c 1 0 = -pairwise_wronskian D c 0 1 by unfold pairwise_wronskian; ring, Valuation.map_neg]
  have hex : ∃ q', term_qmmesj S.base_valuation (permuted_b a ζ q') < 1 := ⟨q, hq⟩
  have hx0 : case_split_max_value D S.base_valuation S.δ0 a ζ =
      max (def_valuation_family_main_theorem_6 D S.base_valuation c * pair_sup D S.base_valuation a) (extended_model D S.base_valuation S.δ0 c 2 ^ 2) ^ 2 := by
    rw [case_split_max_value, dif_neg hno, dif_pos hex, index_uniqueness D S.base_valuation a ζ z_pow_eight_eq_neg_one hs _ q hex.choose_spec hq]
  have h_deriv_on_ratfunc : max (def_valuation_family_main_theorem_6 D S.base_valuation c * pair_sup D S.base_valuation a) (extended_model D S.base_valuation S.δ0 c 2 ^ 2) ≤ X := by
    have h := hB.2.2.1; rw [hx0] at h
    exact le_of_pow_le_pow_left₀ two_ne_zero zero_le' (h.trans_eq (by rfl))
  have neg_low_s : term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c ≤ def_valuation_family_main_theorem_6 D S.base_valuation c ∨
      term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c ≤ extended_model D S.base_valuation S.δ0 c 2 := by
    by_contra h
    simp only [not_or, not_le] at h
    exact hno ⟨q, by unfold def_valuation_family_main_theorem_9; rw [if_pos hq]; exact h⟩
  have hem : term_qmmesj S.base_valuation c = s / N := by unfold term_qmmesj; rw [hN]
  have poly_range_eq_2 : pair_sup D S.base_valuation c = T / N ^ 2 := by unfold pair_sup; rw [hN]
  have h_cover_exists : pair_sup D S.base_valuation a = domain_equiv_transfer / N ^ 2 := rfl
  have hpn : def_valuation_family_main_theorem_6 D S.base_valuation c = S.base_valuation (pairwise_wronskian D c 0 1) / N ^ 2 := by unfold def_valuation_family_main_theorem_6; rw [hN]
  have hmn : extended_model D S.base_valuation S.δ0 c 2 = S.base_valuation (scaled_cross_difference D S.δ0 c 2) / N ^ 3 := by unfold extended_model; rw [hN]
  have hu : (term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c) ^ 2 ≤
      max (def_valuation_family_main_theorem_6 D S.base_valuation c * pair_sup D S.base_valuation a) (extended_model D S.base_valuation S.δ0 c 2 ^ 2) := by
    have poly_range_le : pair_sup D S.base_valuation c ≤ pair_sup D S.base_valuation a := by
      rw [poly_range_eq_2, h_cover_exists]; exact (div_le_div_iff_of_pos_right (pow_pos h_intro_14 2)).mpr h_t_le_kernel_valuation
    have kron_delta_eq_one : term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c ≤ pair_sup D S.base_valuation a :=
      le_trans (mul_le_of_le_one_left' hq.le) poly_range_le
    rcases neg_low_s with h | h
    · exact le_trans (by rw [pow_two]; exact mul_le_mul' h kron_delta_eq_one) (le_max_left _ _)
    · exact le_trans (pow_le_pow_left₀ zero_le' h 2) (le_max_right _ _)
  have hX2 : S.base_valuation (pairwise_wronskian D c 0 1) * T ≤ X * N ^ 4 := by
    have h := (le_max_left _ _).trans h_deriv_on_ratfunc
    rw [hpn, h_cover_exists, div_mul_div_comm, ← pow_add, div_le_iff₀ (pow_pos h_intro_14 _)] at h
    exact (mul_le_mul_right h_t_le_kernel_valuation _).trans h
  have hX1 : (s * T) ^ 2 ≤ X * N ^ 6 := by
    rw [hem, poly_range_eq_2, hpn, hmn, valuation_div_mul_law] at neg_low_s
    rcases neg_low_s with h | h
    · have h' : s * T ≤ S.base_valuation (pairwise_wronskian D c 0 1) * N := by
        rw [← mul_div_mul_right (S.base_valuation (pairwise_wronskian D c 0 1)) (N ^ 2) h_intro_14.ne', ← pow_succ] at h
        exact (div_le_div_iff_of_pos_right (pow_pos h_intro_14 3)).mp h
      calc (s * T) ^ 2 = (s * T) * (s * T) := pow_two _
        _ ≤ (S.base_valuation (pairwise_wronskian D c 0 1) * N) * (N * T) := mul_le_mul' h' (mul_le_mul_left hsN T)
        _ = N ^ 2 * (S.base_valuation (pairwise_wronskian D c 0 1) * T) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ N ^ 2 * (X * N ^ 4) := mul_le_mul_right hX2 _
        _ = X * N ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · have h' : s * T ≤ S.base_valuation (scaled_cross_difference D S.δ0 c 2) :=
        (div_le_div_iff_of_pos_right (pow_pos h_intro_14 3)).mp h
      have exponential_inverse_for_level_two := (le_max_right _ _).trans h_deriv_on_ratfunc
      rw [hmn, div_pow, ← pow_mul, div_le_iff₀ (pow_pos h_intro_14 _)] at exponential_inverse_for_level_two
      exact (pow_le_pow_left₀ zero_le' h' 2).trans exponential_inverse_for_level_two
  have h_val_ge_one : valuation_int_part 1 = 0 := by have h := S.valuation_int_zero 1; rwa [map_one] at h
  have l_ne_one : log_cubed_bound 1 = 0 := by
    have h := multiplicative_valuation_order_invariance_and_selection_2 (x := 1) (y := 1) one_ne_zero one_ne_zero
    rw [mul_one] at h; linarith
  have four_ne_zero_2 : (4 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 4]; exact (map_ne_zero _).mpr (by norm_num)
  have h_lift_decomposition : S.base_valuation 4 = S.base_valuation 2 ^ 2 := by rw [← map_pow]; norm_num
  have log_4_le_3 : log_cubed_bound (S.base_valuation 4) < 0 := by
    have h4 : S.base_valuation 4 < 1 := by rw [h_lift_decomposition]; exact pow_lt_one₀ zero_le' S.small two_ne_zero
    have h_kronecker_delta_ne_zero : S.base_valuation 4 ≠ 0 := (Valuation.ne_zero_iff _).mpr four_ne_zero_2
    have h := valuation_strict_mono_under_equal_image h_kronecker_delta_ne_zero one_ne_zero (by rw [S.valuation_int_zero, h_val_ge_one]) h4
    rw [l_ne_one] at h; exact h
  have multi_index_state_construction : ∀ d, sup_of_transformed_values D (S.w d) (S.δ d) c ≤ case_split_companion_value D (S.w d) (S.δ d) a ζ := by
    intro d
    obtain ⟨h_half_dim, h_boundary_map, h_integrality_result⟩ := aeval_homogeneous_scaling_span_integrality_transcendence (S.w d) (h_fourth_component_2 d)
    unfold case_split_companion_value
    split_ifs with h1 h2
    · have integral_valued_implies_bounded_denominator : h1.choose = q :=
        unique_index_under_valuation D (S.w d) (S.δ d) a ζ z_pow_eight_eq_neg_one hs q _ (h_fourth_component_2 d) h1.choose_spec
      rw [integral_valued_implies_bounded_denominator]
      unfold conditional_bound_or_sup
      split_ifs with h_intro_hypothesis
      · exfalso
        obtain ⟨-, h_poly_ideal⟩ := hT'
        obtain ⟨h_witness_2, hlg, -⟩ := h_poly_ideal d
        have hxd : case_split_max_value D (S.w d) (S.δ d) a ζ = def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) c := by
          rw [case_split_max_value, dif_pos h1, integral_valued_implies_bounded_denominator]
        obtain ⟨i, h_index_exists, hi⟩ : ∃ i : Fin 4, (i = 0 ∨ i = 1) ∧
            max (S.w d (c 0)) (S.w d (c 1)) = S.w d (c i) := by
          rcases max_choice (S.w d (c 0)) (S.w d (c 1)) with h | h
          · exact ⟨0, Or.inl rfl, h⟩
          · exact ⟨1, Or.inr rfl, h⟩
        obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
          (fun p : Fin 4 × Fin 4 => S.w d (pairwise_wronskian D c p.1 p.2))
        have lin_comb_nonzero_2 : pairwise_wronskian D c p.1 p.2 ≠ 0 := by
          intro h0
          have height_zero_one_bound : S.w d (pairwise_wronskian D c 0 1) ≤ S.w d (pairwise_wronskian D c p.1 p.2) := by
            rw [← hp]
            exact Finset.le_sup (f := fun p : Fin 4 × Fin 4 => S.w d (pairwise_wronskian D c p.1 p.2))
              (Finset.mem_univ (0, 1))
          rw [h0, map_zero] at height_zero_one_bound
          exact eval2_homogeneous_scaling_compatible_embedding_lifting.coprime_quadruple_derivative_nonzero 0 1 (by decide) ((Valuation.zero_iff _).mp (le_antisymm height_zero_one_bound zero_le'))
        obtain ⟨y, hy⟩ : ∃ y, y = c i * pairwise_wronskian D c p.1 p.2 / c 2 ^ 3 := ⟨_, rfl⟩
        have hy0 : y ≠ 0 := by
          rw [hy]; exact div_ne_zero (mul_ne_zero (eval2_homogeneous_scaling_compatible_embedding_lifting.ne i) lin_comb_nonzero_2) (pow_ne_zero _ (eval2_homogeneous_scaling_compatible_embedding_lifting.ne 2))
        have h_directed : S.w d y = term_qmmesj (S.w d) c * pair_sup D (S.w d) c := by
          unfold term_qmmesj pair_sup
          rw [hN, ← h_boundary_map, hi, hp, valuation_div_mul_law, hy, map_div₀, map_mul, map_pow]
        have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : S.base_valuation (c i) ≤ s := by
          rcases h_index_exists with rfl | rfl
          · exact le_max_left _ _
          · exact le_max_right _ _
        have h_delta_bound_7 : S.base_valuation y ≤ term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c := by
          rw [hem, poly_range_eq_2, valuation_div_mul_law, hy, map_div₀, map_mul, map_pow, aeval_scaling_result]
          exact (div_le_div_iff_of_pos_right (pow_pos h_intro_14 3)).mpr (mul_le_mul' kernel_preservation_bounded_height_polynomials_and_eigenform_exi (h_continuous _ _))
        have hA : case_split_max_value D (S.w d) (S.δ d) a ζ ≤ S.w d (4 * y ^ 4) := by
          rw [hxd, map_mul, map_pow, h_directed, show (4 : F) = 2 ^ 2 by norm_num, map_pow]
          refine h_intro_hypothesis.trans (le_of_eq ?_)
          rw [mul_pow, ← pow_mul]
        have hB0 : S.base_valuation (y ^ 4) ≤ case_split_max_value D S.base_valuation S.δ0 a ζ := by
          rw [hx0, map_pow]
          calc S.base_valuation y ^ 4 ≤ (term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c) ^ 4 := pow_le_pow_left₀ zero_le' h_delta_bound_7 4
            _ = ((term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c) ^ 2) ^ 2 := by rw [← pow_mul]
            _ ≤ _ := pow_le_pow_left₀ zero_le' hu 2
        have h_y_in_ball : S.base_valuation (y ^ 4) ≠ 0 := (Valuation.ne_zero_iff _).mpr (pow_ne_zero _ hy0)
        have e1 := monotone_valuation_order_invariance_and_selection_2 h_witness_2 hA
        rw [S.size, map_mul, multiplicative_valuation_order_invariance_and_selection_2 ((Valuation.ne_zero_iff _).mpr four_ne_zero_2) h_y_in_ball] at e1
        have e2 := monotone_valuation_order_invariance_and_selection_2 h_y_in_ball hB0
        linarith
      · exact le_rfl
    · rw [index_uniqueness D (S.w d) a ζ z_pow_eight_eq_neg_one hs _ q h2.choose_spec (h_fourth_component_2 d)]
    · exact absurd ⟨q, h_fourth_component_2 d⟩ h2
  obtain ⟨drop_first_var_aeval, transition_matrix_existence⟩ := exists_k_equiv_cyclic_shift D S.base_valuation S.δ0 c
  have hE : S.base_valuation (select_derivation_by_valuation_comparison D S.base_valuation S.δ0 (four_permutations drop_first_var_aeval c)) * N = case_split_companion_value D S.base_valuation S.δ0 a ζ := by
    rw [lift_zeros_mod_nilpotent, transition_matrix_existence, valuation_factorization_via_selection, h_cast_left, mul_comm]
  refine ⟨select_derivation_by_valuation_comparison D S.base_valuation S.δ0 (four_permutations drop_first_var_aeval c), 1, one_pos, by rw [pow_one]; exact hE, ?_⟩
  refine le_of_tendsto_const S a (fun d => max (case_split_companion_value D (S.w d) (S.δ d) a ζ) (S.base_valuation 2 * X)) _ 1 fun d => ?_
  refine ⟨select_derivation_by_valuation_comparison D (S.w d) (S.δ d) (four_permutations drop_first_var_aeval c), ?_, ?_⟩
  · calc S.w d (select_derivation_by_valuation_comparison D (S.w d) (S.δ d) (four_permutations drop_first_var_aeval c)) * norm_sup (S.w d) a ^ 1
        = Le_one_valuation_le_one D (S.w d) (S.δ d) (four_permutations drop_first_var_aeval c) := by rw [valuation_factorization_via_selection, h_cast_left, pow_one, mul_comm]
      _ ≤ sup_of_transformed_values D (S.w d) (S.δ d) c :=
          Finset.le_sup (f := fun k => Le_one_valuation_le_one D (S.w d) (S.δ d) (four_permutations k c)) (Finset.mem_univ drop_first_var_aeval)
      _ ≤ case_split_companion_value D (S.w d) (S.δ d) a ζ := multi_index_state_construction d
      _ ≤ _ := le_max_left _ _
  obtain ⟨φ, hφ⟩ := S.compat d
  obtain ⟨h_half_dim, h_boundary_map, h_integrality_result⟩ := aeval_homogeneous_scaling_span_integrality_transcendence (S.w d) (h_fourth_component_2 d)
  have hg : S.base_valuation 2 * X < S.base_valuation (select_derivation_by_valuation_comparison D S.base_valuation S.δ0 (four_permutations drop_first_var_aeval c)) * N := hE ▸ h_det_norm_lower_bound
  have h_t_upper : ∀ k i j, S.base_valuation (pairwise_wronskian D (four_permutations k c) i j) ≤ T := fun k i j => by
    rw [permutation_invariance_valuation_order_invariance_and_selection]; exact h_continuous _ _
  have hc0 : ∀ v : Valuation F Γ, max (v (c 0)) (v (c 1)) < norm_sup v a → v (c 0) < norm_sup v a :=
    fun v h => lt_of_le_of_lt (le_max_left _ _) h
  have hc1 : ∀ v : Valuation F Γ, max (v (c 0)) (v (c 1)) < norm_sup v a → v (c 1) < norm_sup v a :=
    fun v h => lt_of_le_of_lt (le_max_right _ _) h
  rw [Valuation.map_sub_swap]
  have hk : drop_first_var_aeval = 0 ∨ drop_first_var_aeval = 1 ∨ drop_first_var_aeval = 2 ∨ drop_first_var_aeval = 3 := by fin_cases drop_first_var_aeval <;> simp
  rcases hk with rfl | rfl | rfl | rfl
  · have e0 : ∀ (v : Valuation F Γ) (δ : F → F), v (c 0) < norm_sup v a → v (c 2) = norm_sup v a →
        select_derivation_by_valuation_comparison D v δ (four_permutations 0 c) = def_valuation_family_main_theorem_5 D δ (four_permutations 0 c) := fun v δ h0 h2 =>
      eq_strict_case D v δ _ (by rw [h_cast_left]; exact h0) (by rw [h_cast_left]; exact h2)
    rw [e0 S.base_valuation S.δ0 (hc0 _ hm0) aeval_scaling_result] at hg ⊢
    rw [e0 (S.w d) (S.δ d) (hc0 _ h_half_dim) h_boundary_map]
    exact perturbation_valuation_bound_valuation_order_invariance_and_selection D S.base_valuation S.δ0 (S.δ d) φ (four_permutations 0 c) N s T X S.small (fun i => hφ _)
      (by show S.base_valuation (c 0) ≤ s; exact le_max_left _ _)
      (by show S.base_valuation (c 1) ≤ s; exact le_max_right _ _)
      (by show S.base_valuation (c 2) = N; exact aeval_scaling_result) (by show S.base_valuation (c 3) = N; exact h_integrality_2) hsN (h_t_upper 0)
      (by show N * S.base_valuation (pairwise_wronskian D c 0 1) ≤ s * T; exact hP) hX1
      (by show S.base_valuation (pairwise_wronskian D c 0 1) * T ≤ X * N ^ 4; exact hX2) hg
  · have e0 : ∀ (v : Valuation F Γ) (δ : F → F), v (c 1) < norm_sup v a → v (c 3) = norm_sup v a →
        select_derivation_by_valuation_comparison D v δ (four_permutations 1 c) = def_valuation_family_main_theorem_5 D δ (four_permutations 1 c) := fun v δ h0 h2 =>
      eq_strict_case D v δ _ (by rw [h_cast_left]; exact h0) (by rw [h_cast_left]; exact h2)
    rw [e0 S.base_valuation S.δ0 (hc1 _ hm0) h_integrality_2] at hg ⊢
    rw [e0 (S.w d) (S.δ d) (hc1 _ h_half_dim) h_integrality_result]
    exact perturbation_valuation_bound_valuation_order_invariance_and_selection D S.base_valuation S.δ0 (S.δ d) φ (four_permutations 1 c) N s T X S.small (fun i => hφ _)
      (by show S.base_valuation (c 1) ≤ s; exact le_max_right _ _)
      (by show S.base_valuation (c 0) ≤ s; exact le_max_left _ _)
      (by show S.base_valuation (c 3) = N; exact h_integrality_2) (by show S.base_valuation (c 2) = N; exact aeval_scaling_result) hsN (h_t_upper 1)
      (by show N * S.base_valuation (pairwise_wronskian D c 1 0) ≤ s * T; rw [h_val_subring_ne_zero]; exact hP) hX1
      (by show S.base_valuation (pairwise_wronskian D c 1 0) * T ≤ X * N ^ 4; rw [h_val_subring_ne_zero]; exact hX2) hg
  · have e0 : ∀ (v : Valuation F Γ) (δ : F → F), v (c 2) = norm_sup v a →
        select_derivation_by_valuation_comparison D v δ (four_permutations 2 c) = def_valuation_family_main_theorem_4 D δ (four_permutations 2 c) := fun v δ h0 =>
      eq_equality_case D v δ _ (by rw [h_cast_left]; exact h0)
    rw [e0 S.base_valuation S.δ0 aeval_scaling_result] at hg ⊢
    rw [e0 (S.w d) (S.δ d) h_boundary_map]
    exact perturbed_valuation_bound D S.base_valuation S.δ0 (S.δ d) φ (four_permutations 2 c) N s T X S.small (fun i => hφ _)
      (by show S.base_valuation (c 2) = N; exact aeval_scaling_result) (by show S.base_valuation (c 3) = N; exact h_integrality_2)
      (by show S.base_valuation (c 0) ≤ s; exact le_max_left _ _)
      (by show S.base_valuation (c 1) ≤ s; exact le_max_right _ _) hsN (h_t_upper 2)
      (by show N * S.base_valuation (pairwise_wronskian D c 0 1) ≤ s * T; exact hP) hX1
      (by show S.base_valuation (pairwise_wronskian D c 0 1) * T ≤ X * N ^ 4; exact hX2) hg
  · have e0 : ∀ (v : Valuation F Γ) (δ : F → F), v (c 3) = norm_sup v a →
        select_derivation_by_valuation_comparison D v δ (four_permutations 3 c) = def_valuation_family_main_theorem_4 D δ (four_permutations 3 c) := fun v δ h0 =>
      eq_equality_case D v δ _ (by rw [h_cast_left]; exact h0)
    rw [e0 S.base_valuation S.δ0 h_integrality_2] at hg ⊢
    rw [e0 (S.w d) (S.δ d) h_integrality_result]
    exact perturbed_valuation_bound D S.base_valuation S.δ0 (S.δ d) φ (four_permutations 3 c) N s T X S.small (fun i => hφ _)
      (by show S.base_valuation (c 3) = N; exact h_integrality_2) (by show S.base_valuation (c 2) = N; exact aeval_scaling_result)
      (by show S.base_valuation (c 1) ≤ s; exact le_max_right _ _)
      (by show S.base_valuation (c 0) ≤ s; exact le_max_left _ _) hsN (h_t_upper 3)
      (by show N * S.base_valuation (pairwise_wronskian D c 1 0) ≤ s * T; rw [h_val_subring_ne_zero]; exact hP) hX1
      (by show S.base_valuation (pairwise_wronskian D c 1 0) * T ≤ X * N ^ 4; rw [h_val_subring_ne_zero]; exact hX2) hg

theorem derivative_of_eighth_power_relation_valuation_order_invariance_and_selection {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    8 * (b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) - b 1 ^ 7 * D (b 1) - b 2 ^ 7 * D (b 2)) = 0 := by
  have h := congrArg D hE
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
  push_cast at h
  linear_combination h

def weighted_derivative_sum {F : Type} [Field F] (δ : F → F) (b : Fin 4 → F) : F :=
  4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) - b 2 ^ 7 * δ (b 2))

def fourth_power_difference_sum {F : Type} [Field F] (b : Fin 4 → F) : F := b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4

def mixed_fourth_power_product {F : Type} [Field F] (b : Fin 4 → F) : F :=
  (b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4) + fourth_power_difference_sum b * b 3 ^ 4

def eighth_power_expansion_term {F : Type} [Field F] (b : Fin 4 → F) : F :=
  (b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4) * fourth_power_difference_sum b * b 3 ^ 4 + mixed_fourth_power_product b * b 3 ^ 8 -
    (b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4) * ((b 0 ^ 4 - b 1 ^ 4) * b 2 ^ 4 +
      (b 0 ^ 4 - b 2 ^ 4) * b 1 ^ 4) -
    2 * (b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4) * b 1 ^ 4 * b 2 ^ 4

theorem fourth_power_sum_squared_identity {F : Type} [Field F] (b : Fin 4 → F)
    (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    fourth_power_difference_sum b ^ 2 = 2 * mixed_fourth_power_product b := by
  unfold mixed_fourth_power_product fourth_power_difference_sum
  linear_combination (-1 : F) * hE

theorem minus_formula_valuation_order_invariance_and_selection {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h0 : b 0 ≠ 0)
    (h2 : b 2 ≠ 0) (z_sub_x_ne_zero : (8 : F) ≠ 0) :
    def_valuation_family_main_theorem_4 D δ b - def_valuation_family_main_theorem_5 D δ b = (pairwise_wronskian D b 1 3 ^ 2 * (weighted_derivative_sum δ b ^ 2 - diff_eighth_powers b * (b 0 ^ 8 - b 2 ^ 8)) -
      2 * b 0 ^ 7 * weighted_derivative_sum δ b * scaled_cross_difference D δ b 2 * pairwise_wronskian D b 1 3) / (b 0 ^ 7 * b 2 ^ 14) := by
  have hD := derivative_of_eighth_power_relation_valuation_order_invariance_and_selection D b hE
  have implies_euclidean_plane : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) - b 1 ^ 7 * D (b 1) - b 2 ^ 7 * D (b 2) = 0 := by
    rcases mul_eq_zero.mp hD with h | h
    · exact absurd h z_sub_x_ne_zero
    · exact h
  have hI2 : b 0 ^ 7 * scaled_cross_difference D δ b 2 + b 2 ^ 7 * scaled_cross_difference D δ b 0 = weighted_derivative_sum δ b * pairwise_wronskian D b 1 3 := by
    simp only [scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply, pairwise_wronskian,
      weighted_derivative_sum]
    simp [Fin.succAbove, Fin.lt_def]
    linear_combination (4 * (D (b 1) * δ (b 3) - D (b 3) * δ (b 1))) * hE -
      (4 * (b 1 * δ (b 3) - b 3 * δ (b 1))) * implies_euclidean_plane
  have hP : b 1 * b 2 ^ 7 * pairwise_wronskian D b 2 3 - b 0 ^ 7 * b 3 * pairwise_wronskian D b 0 1 = diff_eighth_powers b * pairwise_wronskian D b 1 3 := by
    simp only [pairwise_wronskian, diff_eighth_powers]
    linear_combination (-(b 1 * D (b 3))) * hE + (b 1 * b 3) * implies_euclidean_plane
  have hA : def_valuation_family_main_theorem_4 D δ b * b 0 ^ 7 = scaled_cross_difference D δ b 0 ^ 2 + b 1 * b 2 * pairwise_wronskian D b 1 3 * pairwise_wronskian D b 2 3 :=
    div_mul_cancel₀ _ (pow_ne_zero _ h0)
  have hB : def_valuation_family_main_theorem_5 D δ b * b 2 ^ 14 = b 0 ^ 7 * scaled_cross_difference D δ b 2 ^ 2 +
      pairwise_wronskian D b 1 3 * (b 2 ^ 8 * b 3 * pairwise_wronskian D b 0 1 + diff_eighth_powers b * b 0 * pairwise_wronskian D b 1 3) :=
    div_mul_cancel₀ _ (pow_ne_zero _ h2)
  rw [eq_div_iff (by positivity)]
  linear_combination b 2 ^ 14 * hA - b 0 ^ 7 * hB + ((b 2 ^ 7 * scaled_cross_difference D δ b 0 +
    weighted_derivative_sum δ b * pairwise_wronskian D b 1 3 - b 0 ^ 7 * scaled_cross_difference D δ b 2) * hI2 + pairwise_wronskian D b 1 3 * b 2 ^ 8 * hP)

theorem weighted_derivative_squared_expansion {F : Type} [Field F] (δ : F → F) (b : Fin 4 → F)
    (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    weighted_derivative_sum δ b ^ 2 - diff_eighth_powers b * (b 0 ^ 8 - b 2 ^ 8) =
      (weighted_derivative_sum δ b + mixed_fourth_power_product b) ^ 2 -
        2 * (weighted_derivative_sum δ b + mixed_fourth_power_product b) * mixed_fourth_power_product b +
        2 * eighth_power_expansion_term b := by
  have h := fourth_power_sum_squared_identity b hE
  unfold eighth_power_expansion_term diff_eighth_powers
  unfold mixed_fourth_power_product at h ⊢
  linear_combination (b 3 ^ 8) * h

theorem valuation_bounded_by_max {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (i : Fin 4) :
    w (b i) ≤ norm_sup w b :=
  Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)

theorem valuation_product_power_bound {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {n : Γ} {i j : ℕ}
    (hx : w x ≤ n ^ i) (hy : w y ≤ n ^ j) : w (x * y) ≤ n ^ (i + j) := by
  rw [map_mul, pow_add]; exact mul_le_mul' hx hy

theorem valuation_power_bound_valuation_order_invariance_and_selection {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (i : Fin 4)
    (k : ℕ) : w (b i ^ k) ≤ norm_sup w b ^ k := by
  rw [map_pow]; exact pow_le_pow_left' (valuation_bounded_by_max w b i) k

theorem derivation_valuation_bound_valuation_order_invariance_and_selection {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) (hn : norm_sup w b ≠ 0) (i j : Fin 4) :
    w (pairwise_wronskian D b i j) ≤ pair_sup D w b * norm_sup w b ^ 2 := by
  unfold pair_sup
  rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2)) (Finset.mem_univ (i, j))

theorem derivation_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hn : norm_sup w b ≠ 0) (k : Fin 4) :
    w (scaled_cross_difference D δ b k) ≤ def_valuation_family_main_theorem_8 D w δ b * norm_sup w b ^ 3 := by
  have h : extended_model D w δ b k ≤ def_valuation_family_main_theorem_8 D w δ b := Finset.le_sup (f := extended_model D w δ b) (Finset.mem_univ k)
  unfold extended_model at h
  calc w (scaled_cross_difference D δ b k) = w (scaled_cross_difference D δ b k) / norm_sup w b ^ 3 * norm_sup w b ^ 3 :=
        (div_mul_cancel₀ _ (pow_ne_zero _ hn)).symm
    _ ≤ def_valuation_family_main_theorem_8 D w δ b * norm_sup w b ^ 3 := mul_le_mul' h le_rfl

theorem difference_fourth_powers_bound {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (i j : Fin 4) :
    w (b i ^ 4 - b j ^ 4) ≤ norm_sup w b ^ 4 :=
  Valuation.map_sub_le _ (valuation_power_bound_valuation_order_invariance_and_selection w b i 4) (valuation_power_bound_valuation_order_invariance_and_selection w b j 4)

theorem valuation_bound_valuation_order_invariance_and_selection_3 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w (fourth_power_difference_sum b) ≤ norm_sup w b ^ 4 :=
  Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_add_le _ (valuation_power_bound_valuation_order_invariance_and_selection w b 0 4)
    (valuation_power_bound_valuation_order_invariance_and_selection w b 3 4)) (valuation_power_bound_valuation_order_invariance_and_selection w b 1 4)) (valuation_power_bound_valuation_order_invariance_and_selection w b 2 4)

theorem valuation_bound_valuation_order_invariance_and_selection_4 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w (mixed_fourth_power_product b) ≤ norm_sup w b ^ 8 :=
  Valuation.map_add_le _ (valuation_product_power_bound w (difference_fourth_powers_bound w b 0 1) (difference_fourth_powers_bound w b 0 2))
    (valuation_product_power_bound w (valuation_bound_valuation_order_invariance_and_selection_3 w b) (valuation_power_bound_valuation_order_invariance_and_selection w b 3 4))

theorem valuation_bound_valuation_order_invariance_and_selection_5 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (h2 : w 2 ≤ 1) :
    w (eighth_power_expansion_term b) ≤ norm_sup w b ^ 16 := by
  have hPR := valuation_product_power_bound w (difference_fourth_powers_bound w b 0 1) (difference_fourth_powers_bound w b 0 2)
  unfold eighth_power_expansion_term
  refine Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_
  · exact valuation_product_power_bound w (valuation_product_power_bound w hPR (valuation_bound_valuation_order_invariance_and_selection_3 w b)) (valuation_power_bound_valuation_order_invariance_and_selection w b 3 4)
  · exact valuation_product_power_bound w (valuation_bound_valuation_order_invariance_and_selection_4 w b) (valuation_power_bound_valuation_order_invariance_and_selection w b 3 8)
  · exact valuation_product_power_bound w hPR (Valuation.map_add_le _
      (valuation_product_power_bound w (difference_fourth_powers_bound w b 0 1) (valuation_power_bound_valuation_order_invariance_and_selection w b 2 4))
      (valuation_product_power_bound w (difference_fourth_powers_bound w b 0 2) (valuation_power_bound_valuation_order_invariance_and_selection w b 1 4)))
  · have h := valuation_product_power_bound w (valuation_product_power_bound w hPR (valuation_power_bound_valuation_order_invariance_and_selection w b 1 4))
      (valuation_power_bound_valuation_order_invariance_and_selection w b 2 4)
    have e : 2 * (b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4) * b 1 ^ 4 * b 2 ^ 4 =
        2 * ((b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4) * b 1 ^ 4 * b 2 ^ 4) := by ring
    rw [e, map_mul]
    calc _ ≤ 1 * norm_sup w b ^ (4 + 4 + 4 + 4) := mul_le_mul' h2 h
      _ = norm_sup w b ^ 16 := by rw [one_mul]

theorem char_zero_nat_cast_nonzero_valuation_order_invariance_and_selection {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] (m : ℕ)
    (hm : m ≠ 0) : (m : F) ≠ 0 := by
  have h : algebraMap K F (m : K) ≠ 0 := (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr hm)
  simpa using h

theorem plus_valuation_bound (hR : uniform_shift_bound_section_bundle_quotient) (K : Type) {F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : approximation_sequence 2 w δ)
    (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    w (weighted_derivative_sum δ b + mixed_fourth_power_product b) ≤ w 2 * norm_sup w b ^ 8 := by
  have h := (hR K F w δ hw hap).1 b hE
  have h2 : (2 : F) ≠ 0 := by exact_mod_cast char_zero_nat_cast_nonzero_valuation_order_invariance_and_selection (K := K) (F := F) 2 (by norm_num)
  have hY : mixed_fourth_power_product b = fourth_power_difference_sum b ^ 2 / 2 := by
    rw [fourth_power_sum_squared_identity b hE]; field_simp
  rw [hY]
  exact h

theorem valuation_bound_valuation_order_invariance_and_selection_6 (hR : uniform_shift_bound_section_bundle_quotient) (K : Type) {F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : approximation_sequence 2 w δ)
    (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    w (weighted_derivative_sum δ b) ≤ norm_sup w b ^ 8 := by
  have h := plus_valuation_bound hR K w δ hw hap b hE
  have e : weighted_derivative_sum δ b = (weighted_derivative_sum δ b + mixed_fourth_power_product b) - mixed_fourth_power_product b := by ring
  rw [e]
  exact Valuation.map_sub_le _ (le_trans h (mul_le_of_le_one_left' hw.le)) (valuation_bound_valuation_order_invariance_and_selection_4 w b)

theorem squared_minus_bound (hR : uniform_shift_bound_section_bundle_quotient) (K : Type) {F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : approximation_sequence 2 w δ)
    (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    w (weighted_derivative_sum δ b ^ 2 - diff_eighth_powers b * (b 0 ^ 8 - b 2 ^ 8)) ≤ w 2 * norm_sup w b ^ 16 := by
  have he := plus_valuation_bound hR K w δ hw hap b hE
  have hY := valuation_bound_valuation_order_invariance_and_selection_4 w b
  have morphism_evaluation_at_points := valuation_bound_valuation_order_invariance_and_selection_5 w b hw.le
  have h1 : w 2 ≤ 1 := hw.le
  rw [weighted_derivative_squared_expansion δ b hE]
  refine Valuation.map_add_le _ (Valuation.map_sub_le _ ?_ ?_) ?_
  · rw [map_pow]
    calc w (weighted_derivative_sum δ b + mixed_fourth_power_product b) ^ 2 ≤ (w 2 * norm_sup w b ^ 8) ^ 2 := pow_le_pow_left' he 2
      _ = w 2 * (w 2 * norm_sup w b ^ 16) := by rw [mul_pow, ← pow_mul, sq, mul_assoc]
      _ ≤ w 2 * norm_sup w b ^ 16 := mul_le_mul' le_rfl (mul_le_of_le_one_left' h1)
  · rw [map_mul, map_mul]
    calc w 2 * w (weighted_derivative_sum δ b + mixed_fourth_power_product b) * w (mixed_fourth_power_product b)
        ≤ w 2 * (w 2 * norm_sup w b ^ 8) * norm_sup w b ^ 8 := mul_le_mul' (mul_le_mul' le_rfl he) hY
      _ = w 2 * (w 2 * norm_sup w b ^ 16) := by rw [mul_assoc, mul_assoc, ← pow_add]
      _ ≤ w 2 * norm_sup w b ^ 16 := mul_le_mul' le_rfl (mul_le_of_le_one_left' h1)
  · rw [map_mul]; exact mul_le_mul' le_rfl morphism_evaluation_at_points

theorem difference_bound_valuation_order_invariance_and_selection_2 (hR : uniform_shift_bound_section_bundle_quotient) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hw : w 2 < 1) (hap : approximation_sequence 2 w δ) (b : Fin 4 → F)
    (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hn : norm_sup w b ≠ 0) (h0 : w (b 0) = norm_sup w b)
    (h2 : w (b 2) = norm_sup w b) :
    w (def_valuation_family_main_theorem_4 D δ b - def_valuation_family_main_theorem_5 D δ b) * norm_sup w b ≤ w 2 * max (pair_sup D w b) (def_valuation_family_main_theorem_8 D w δ b) ^ 2 := by
  set n := norm_sup w b with h_degree_eq_4
  set T := max (pair_sup D w b) (def_valuation_family_main_theorem_8 D w δ b)
  have corollary_Q : b 0 ≠ 0 := fun h => hn (by rw [← h0, h, map_zero])
  have hb2 : b 2 ≠ 0 := fun h => hn (by rw [← h2, h, map_zero])
  have z_sub_x_ne_zero : (8 : F) ≠ 0 := by exact_mod_cast char_zero_nat_cast_nonzero_valuation_order_invariance_and_selection (K := K) (F := F) 8 (by norm_num)
  have hp := derivation_valuation_bound_valuation_order_invariance_and_selection D w b hn 1 3
  have hm := derivation_valuation_bound D w δ b hn 2
  have hH := valuation_bound_valuation_order_invariance_and_selection_6 hR K w δ hw hap b hE
  have het := squared_minus_bound hR K w δ hw hap b hE
  have hep : pair_sup D w b ≤ T := le_max_left _ _
  have hjm : def_valuation_family_main_theorem_8 D w δ b ≤ T := le_max_right _ _
  have hnum : w (pairwise_wronskian D b 1 3 ^ 2 * (weighted_derivative_sum δ b ^ 2 - diff_eighth_powers b * (b 0 ^ 8 - b 2 ^ 8)) -
      2 * b 0 ^ 7 * weighted_derivative_sum δ b * scaled_cross_difference D δ b 2 * pairwise_wronskian D b 1 3) ≤ w 2 * T ^ 2 * n ^ 20 := by
    refine Valuation.map_sub_le _ ?_ ?_
    · rw [map_mul, map_pow]
      calc w (pairwise_wronskian D b 1 3) ^ 2 * w (weighted_derivative_sum δ b ^ 2 - diff_eighth_powers b * (b 0 ^ 8 - b 2 ^ 8))
          ≤ (T * n ^ 2) ^ 2 * (w 2 * n ^ 16) :=
            mul_le_mul' (pow_le_pow_left' (le_trans hp (mul_le_mul' hep le_rfl)) 2) het
        _ = w 2 * T ^ 2 * n ^ 20 := by
          rw [mul_pow, ← pow_mul, show n ^ 20 = n ^ (2 * 2) * n ^ 16 by rw [← pow_add]]
          simp only [mul_comm, mul_left_comm, mul_assoc]
    · rw [map_mul, map_mul, map_mul, map_mul, map_pow, h0]
      calc w 2 * n ^ 7 * w (weighted_derivative_sum δ b) * w (scaled_cross_difference D δ b 2) * w (pairwise_wronskian D b 1 3)
          ≤ w 2 * n ^ 7 * n ^ 8 * (T * n ^ 3) * (T * n ^ 2) :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hH) (le_trans hm (mul_le_mul' hjm le_rfl)))
              (le_trans hp (mul_le_mul' hep le_rfl))
        _ = w 2 * T ^ 2 * n ^ 20 := by
          rw [show n ^ 20 = n ^ 7 * n ^ 8 * n ^ 3 * n ^ 2 by simp only [← pow_add]]
          simp only [sq, mul_comm, mul_left_comm, mul_assoc]
  rw [minus_formula_valuation_order_invariance_and_selection D δ b hE corollary_Q hb2 z_sub_x_ne_zero, map_div₀, map_mul, map_pow, map_pow, h0, h2] at *
  have h_pow_ne_zero_4 : n ^ 20 ≠ 0 := pow_ne_zero _ hn
  have key : w (pairwise_wronskian D b 1 3 ^ 2 * (weighted_derivative_sum δ b ^ 2 - diff_eighth_powers b * (b 0 ^ 8 - b 2 ^ 8)) -
      2 * b 0 ^ 7 * weighted_derivative_sum δ b * scaled_cross_difference D δ b 2 * pairwise_wronskian D b 1 3) / (n ^ 7 * n ^ 14) * n =
      w (pairwise_wronskian D b 1 3 ^ 2 * (weighted_derivative_sum δ b ^ 2 - diff_eighth_powers b * (b 0 ^ 8 - b 2 ^ 8)) -
      2 * b 0 ^ 7 * weighted_derivative_sum δ b * scaled_cross_difference D δ b 2 * pairwise_wronskian D b 1 3) / n ^ 20 := by
    rw [show n ^ 7 * n ^ 14 = n ^ 20 * n by rw [← pow_add, ← pow_succ], div_mul_eq_mul_div,
      mul_div_mul_right _ _ hn]
  rw [key, div_le_iff₀ (zero_lt_iff.mpr h_pow_ne_zero_4)]
  exact hnum

theorem valuation_eight_le_valuation_two {F : Type} [Field F] (w : Valuation F Γ) (hw : w 2 ≤ 1) : w 8 ≤ w 2 := by
  have e : (8 : F) = 2 * 2 * 2 := by norm_num
  rw [e, map_mul, map_mul]
  exact mul_le_of_le_one_left' (mul_le_one' hw hw)

theorem squared_difference_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (b : Fin 4 → F) (hw : w 2 ≤ 1) (hn : norm_sup w b ≠ 0)
    (h : ∀ i, w (δ' (b i) - δ (b i) - φ * D (b i)) ≤ w 2 * w (b i)) (k : Fin 4) :
    w (scaled_cross_difference D δ' b k ^ 2 - scaled_cross_difference D δ b k ^ 2) ≤
      w 8 * max (pair_sup D w b) (def_valuation_family_main_theorem_8 D w δ b) ^ 2 * norm_sup w b ^ 6 := by
  set n := norm_sup w b
  set T := max (pair_sup D w b) (def_valuation_family_main_theorem_8 D w δ b)
  have z_sub_x_ne_zero : w 8 ≤ 1 := le_trans (valuation_eight_le_valuation_two w hw) hw
  have hd := valuation_difference_bound_valuation_order_invariance_and_selection D w δ δ' φ b h k
  have hd' : w (scaled_cross_difference D δ' b k - scaled_cross_difference D δ b k) ≤ w 8 * (T * n ^ 3) :=
    le_trans hd (mul_le_mul' le_rfl (mul_le_mul' (le_max_left _ _) le_rfl))
  have hm : w (scaled_cross_difference D δ b k) ≤ T * n ^ 3 :=
    le_trans (derivation_valuation_bound D w δ b hn k) (mul_le_mul' (le_max_right _ _) le_rfl)
  have hs : w (scaled_cross_difference D δ' b k + scaled_cross_difference D δ b k) ≤ T * n ^ 3 := by
    have e : scaled_cross_difference D δ' b k + scaled_cross_difference D δ b k = (scaled_cross_difference D δ' b k - scaled_cross_difference D δ b k) + 2 * scaled_cross_difference D δ b k := by ring
    rw [e]
    refine Valuation.map_add_le _ (le_trans hd' (mul_le_of_le_one_left' z_sub_x_ne_zero)) ?_
    rw [map_mul]; exact le_trans (mul_le_of_le_one_left' hw) hm
  have e : scaled_cross_difference D δ' b k ^ 2 - scaled_cross_difference D δ b k ^ 2 =
      (scaled_cross_difference D δ' b k - scaled_cross_difference D δ b k) * (scaled_cross_difference D δ' b k + scaled_cross_difference D δ b k) := by ring
  rw [e, map_mul]
  calc _ ≤ w 8 * (T * n ^ 3) * (T * n ^ 3) := mul_le_mul' hd' hs
    _ = w 8 * T ^ 2 * n ^ 6 := by
      rw [show n ^ 6 = n ^ 3 * n ^ 3 by rw [← pow_add]]
      simp only [sq, mul_comm, mul_left_comm, mul_assoc]

theorem difference_bound_valuation_order_invariance_and_selection_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (b : Fin 4 → F) (hw : w 2 ≤ 1) (hn : norm_sup w b ≠ 0)
    (h : ∀ i, w (δ' (b i) - δ (b i) - φ * D (b i)) ≤ w 2 * w (b i)) (h0 : w (b 0) = norm_sup w b) :
    w (def_valuation_family_main_theorem_4 D δ' b - def_valuation_family_main_theorem_4 D δ b) * norm_sup w b ≤ w 8 * max (pair_sup D w b) (def_valuation_family_main_theorem_8 D w δ b) ^ 2 := by
  have hs := squared_difference_bound D w δ δ' φ b hw hn h 0
  have e : def_valuation_family_main_theorem_4 D δ' b - def_valuation_family_main_theorem_4 D δ b = (scaled_cross_difference D δ' b 0 ^ 2 - scaled_cross_difference D δ b 0 ^ 2) / b 0 ^ 7 := by
    unfold def_valuation_family_main_theorem_4; rw [div_sub_div_same]; congr 1; ring
  rw [e, map_div₀, map_pow, h0, div_mul_eq_mul_div,
    show norm_sup w b ^ 7 = norm_sup w b ^ 6 * norm_sup w b by rw [← pow_succ], mul_div_mul_right _ _ hn,
    div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))]
  exact hs

theorem difference_bound_valuation_order_invariance_and_selection_4 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (b : Fin 4 → F) (hw : w 2 ≤ 1) (hn : norm_sup w b ≠ 0)
    (h : ∀ i, w (δ' (b i) - δ (b i) - φ * D (b i)) ≤ w 2 * w (b i)) (h2 : w (b 2) = norm_sup w b) :
    w (def_valuation_family_main_theorem_5 D δ' b - def_valuation_family_main_theorem_5 D δ b) * norm_sup w b ≤ w 8 * max (pair_sup D w b) (def_valuation_family_main_theorem_8 D w δ b) ^ 2 := by
  have hs := squared_difference_bound D w δ δ' φ b hw hn h 2
  have e : def_valuation_family_main_theorem_5 D δ' b - def_valuation_family_main_theorem_5 D δ b = b 0 ^ 7 * (scaled_cross_difference D δ' b 2 ^ 2 - scaled_cross_difference D δ b 2 ^ 2) / b 2 ^ 14 := by
    unfold def_valuation_family_main_theorem_5; rw [div_sub_div_same]; congr 1; ring
  have hb := valuation_power_bound_valuation_order_invariance_and_selection w b 0 7
  rw [e, map_div₀, map_mul, map_pow w (b 2), h2, div_mul_eq_mul_div,
    div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))]
  calc w (b 0 ^ 7) * w (scaled_cross_difference D δ' b 2 ^ 2 - scaled_cross_difference D δ b 2 ^ 2) * norm_sup w b
      ≤ norm_sup w b ^ 7 * (w 8 * max (pair_sup D w b) (def_valuation_family_main_theorem_8 D w δ b) ^ 2 * norm_sup w b ^ 6) * norm_sup w b :=
        mul_le_mul' (mul_le_mul' hb hs) le_rfl
    _ = w 8 * max (pair_sup D w b) (def_valuation_family_main_theorem_8 D w δ b) ^ 2 * norm_sup w b ^ 14 := by
      rw [show norm_sup w b ^ 14 = norm_sup w b ^ 7 * norm_sup w b ^ 6 * norm_sup w b by rw [← pow_add, ← pow_succ]]
      simp only [mul_comm, mul_left_comm, mul_assoc]

def swap_indices_0_2 {F : Type} (b : Fin 4 → F) : Fin 4 → F := ![b 0, b 2, b 1, b 3]

theorem sym4_sum_invariance {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : def_valuation_family_main_theorem_4 D δ (swap_indices_0_2 b) = def_valuation_family_main_theorem_4 D δ b := by
  simp only [def_valuation_family_main_theorem_4, scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply, pairwise_wronskian,
    swap_indices_0_2]
  simp [Fin.succAbove, Fin.lt_def]
  ring

theorem permuted_sym2_index_shift {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : scaled_cross_difference D δ (swap_indices_0_2 b) 2 = scaled_cross_difference D δ b 1 := by
  simp only [scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply, swap_indices_0_2]
  simp [Fin.succAbove, Fin.lt_def]

theorem power8_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (z_sub_x_ne_zero : (8 : F) ≠ 0) :
    b 1 ^ 7 * pairwise_wronskian D b 1 3 + b 2 ^ 7 * pairwise_wronskian D b 2 3 = b 0 ^ 7 * pairwise_wronskian D b 0 3 := by
  have hD := derivative_of_eighth_power_relation_valuation_order_invariance_and_selection D b hE
  have implies_euclidean_plane : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) - b 1 ^ 7 * D (b 1) - b 2 ^ 7 * D (b 2) = 0 := by
    rcases mul_eq_zero.mp hD with h | h
    · exact absurd h z_sub_x_ne_zero
    · exact h
  simp only [pairwise_wronskian]
  linear_combination (-(D (b 3))) * hE + (b 3) * implies_euclidean_plane

theorem permutation_difference_formula {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h0 : b 0 ≠ 0)
    (h1 : b 1 ≠ 0) (h2 : b 2 ≠ 0) (z_sub_x_ne_zero : (8 : F) ≠ 0) :
    def_valuation_family_main_theorem_5 D δ (swap_indices_0_2 b) - def_valuation_family_main_theorem_5 D δ b =
      (weighted_derivative_sum δ b ^ 2 - diff_eighth_powers b * (b 0 ^ 8 - b 2 ^ 8)) * pairwise_wronskian D b 0 3 *
        (pairwise_wronskian D b 1 3 * b 1 ^ 7 - pairwise_wronskian D b 2 3 * b 2 ^ 7) / (b 1 ^ 14 * b 2 ^ 14) -
      2 * weighted_derivative_sum δ b *
        (scaled_cross_difference D δ b 2 * pairwise_wronskian D b 1 3 / b 2 ^ 14 - scaled_cross_difference D δ b 1 * pairwise_wronskian D b 2 3 / b 1 ^ 14) := by
  have h_k_exists : swap_indices_0_2 b 0 ^ 8 + swap_indices_0_2 b 3 ^ 8 =
      swap_indices_0_2 b 1 ^ 8 + swap_indices_0_2 b 2 ^ 8 := by
    simp only [swap_indices_0_2]; simp; linear_combination hE
  have product_le_c_m_sq_both_le_m := minus_formula_valuation_order_invariance_and_selection D δ b hE h0 h2 z_sub_x_ne_zero
  have product_le_c_m_sq_one_le_cm := minus_formula_valuation_order_invariance_and_selection D δ (swap_indices_0_2 b) h_k_exists (by simpa [swap_indices_0_2] using h0)
    (by simpa [swap_indices_0_2] using h1) z_sub_x_ne_zero
  rw [sym4_sum_invariance, permuted_sym2_index_shift] at product_le_c_m_sq_one_le_cm
  have hH : weighted_derivative_sum δ (swap_indices_0_2 b) = weighted_derivative_sum δ b := by
    unfold weighted_derivative_sum swap_indices_0_2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring
  have intertwining_structured_decomposition_partition_3 : pairwise_wronskian D (swap_indices_0_2 b) 1 3 = pairwise_wronskian D b 2 3 := by simp [pairwise_wronskian, swap_indices_0_2]
  have hbe : diff_eighth_powers (swap_indices_0_2 b) = b 0 ^ 8 - b 2 ^ 8 := by simp [diff_eighth_powers, swap_indices_0_2]
  have hb : swap_indices_0_2 b 0 = b 0 ∧ swap_indices_0_2 b 2 = b 1 := by simp [swap_indices_0_2]
  rw [hH, intertwining_structured_decomposition_partition_3, hbe, hb.1, hb.2] at product_le_c_m_sq_one_le_cm
  have h_theta := power8_identity D b hE z_sub_x_ne_zero
  have key : def_valuation_family_main_theorem_5 D δ (swap_indices_0_2 b) - def_valuation_family_main_theorem_5 D δ b =
      (def_valuation_family_main_theorem_4 D δ b - def_valuation_family_main_theorem_5 D δ b) - (def_valuation_family_main_theorem_4 D δ b - def_valuation_family_main_theorem_5 D δ (swap_indices_0_2 b)) := by ring
  rw [key, product_le_c_m_sq_both_le_m, product_le_c_m_sq_one_le_cm, ← sub_eq_zero]
  have e : (pairwise_wronskian D b 1 3 ^ 2 * (weighted_derivative_sum δ b ^ 2 - diff_eighth_powers b * (b 0 ^ 8 - b 2 ^ 8)) -
        2 * b 0 ^ 7 * weighted_derivative_sum δ b * scaled_cross_difference D δ b 2 * pairwise_wronskian D b 1 3) / (b 0 ^ 7 * b 2 ^ 14) -
      (pairwise_wronskian D b 2 3 ^ 2 * (weighted_derivative_sum δ b ^ 2 - (b 0 ^ 8 - b 2 ^ 8) * (b 0 ^ 8 - b 1 ^ 8)) -
        2 * b 0 ^ 7 * weighted_derivative_sum δ b * scaled_cross_difference D δ b 1 * pairwise_wronskian D b 2 3) / (b 0 ^ 7 * b 1 ^ 14) -
      ((weighted_derivative_sum δ b ^ 2 - diff_eighth_powers b * (b 0 ^ 8 - b 2 ^ 8)) * pairwise_wronskian D b 0 3 *
        (pairwise_wronskian D b 1 3 * b 1 ^ 7 - pairwise_wronskian D b 2 3 * b 2 ^ 7) / (b 1 ^ 14 * b 2 ^ 14) -
      2 * weighted_derivative_sum δ b * (scaled_cross_difference D δ b 2 * pairwise_wronskian D b 1 3 / b 2 ^ 14 -
        scaled_cross_difference D δ b 1 * pairwise_wronskian D b 2 3 / b 1 ^ 14)) =
      (weighted_derivative_sum δ b ^ 2 - diff_eighth_powers b * (b 0 ^ 8 - b 2 ^ 8)) *
        (pairwise_wronskian D b 1 3 * b 1 ^ 7 - pairwise_wronskian D b 2 3 * b 2 ^ 7) *
        (b 1 ^ 7 * pairwise_wronskian D b 1 3 + b 2 ^ 7 * pairwise_wronskian D b 2 3 - b 0 ^ 7 * pairwise_wronskian D b 0 3) /
        (b 0 ^ 7 * b 1 ^ 14 * b 2 ^ 14) := by
    unfold diff_eighth_powers
    field_simp
    ring
  rw [e, h_theta, sub_self, mul_zero, zero_div]

theorem valuation_quotient_bound_valuation_order_invariance_and_selection {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {n c : Γ} {j k : ℕ}
    (hn : n ≠ 0) (hy : w y = n ^ (j + k)) (hx : w x ≤ c * n ^ j) : w (x / y) * n ^ k ≤ c := by
  rw [map_div₀, hy, pow_add, div_mul_eq_mul_div, mul_div_mul_right _ _ (pow_ne_zero _ hn),
    div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))]
  exact hx

theorem valuation_difference_bound_valuation_order_invariance_and_selection_2 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {n c : Γ}
    (hx : w x * n ≤ c) (hy : w y * n ≤ c) : w (x - y) * n ≤ c := by
  rcases le_max_iff.mp (Valuation.map_sub w x y) with h | h
  · exact le_trans (mul_le_mul' h le_rfl) hx
  · exact le_trans (mul_le_mul' h le_rfl) hy

theorem permutation_valuation_bound (hR : uniform_shift_bound_section_bundle_quotient) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hw : w 2 < 1) (hap : approximation_sequence 2 w δ) (b : Fin 4 → F)
    (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hn : norm_sup w b ≠ 0) (h0 : b 0 ≠ 0)
    (h1 : w (b 1) = norm_sup w b) (h2 : w (b 2) = norm_sup w b) :
    w (def_valuation_family_main_theorem_5 D δ (swap_indices_0_2 b) - def_valuation_family_main_theorem_5 D δ b) * norm_sup w b ≤
      w 2 * max (pair_sup D w b) (def_valuation_family_main_theorem_8 D w δ b) ^ 2 := by
  set n := norm_sup w b with h_degree_eq_4
  set T := max (pair_sup D w b) (def_valuation_family_main_theorem_8 D w δ b)
  have hb1 : b 1 ≠ 0 := fun h => hn (by rw [← h1, h, map_zero])
  have hb2 : b 2 ≠ 0 := fun h => hn (by rw [← h2, h, map_zero])
  have z_sub_x_ne_zero : (8 : F) ≠ 0 := by exact_mod_cast char_zero_nat_cast_nonzero_valuation_order_invariance_and_selection (K := K) (F := F) 8 (by norm_num)
  have intertwining_structured_decomposition_partition_3 : ∀ i j, w (pairwise_wronskian D b i j) ≤ T * n ^ 2 := fun i j =>
    le_trans (derivation_valuation_bound_valuation_order_invariance_and_selection D w b hn i j) (mul_le_mul' (le_max_left _ _) le_rfl)
  have hmi : ∀ k, w (scaled_cross_difference D δ b k) ≤ T * n ^ 3 := fun k =>
    le_trans (derivation_valuation_bound D w δ b hn k) (mul_le_mul' (le_max_right _ _) le_rfl)
  have hH := valuation_bound_valuation_order_invariance_and_selection_6 hR K w δ hw hap b hE
  have het := squared_minus_bound hR K w δ hw hap b hE
  rw [permutation_difference_formula D δ b hE h0 hb1 hb2 z_sub_x_ne_zero]
  refine valuation_difference_bound_valuation_order_invariance_and_selection_2 w ?_ ?_
  · have e1 : w (b 1 ^ 14 * b 2 ^ 14) = n ^ (27 + 1) := by
      rw [map_mul, map_pow, map_pow, h1, h2, ← pow_add]
    have hx : w ((weighted_derivative_sum δ b ^ 2 - diff_eighth_powers b * (b 0 ^ 8 - b 2 ^ 8)) * pairwise_wronskian D b 0 3 *
        (pairwise_wronskian D b 1 3 * b 1 ^ 7 - pairwise_wronskian D b 2 3 * b 2 ^ 7)) ≤ w 2 * T ^ 2 * n ^ 27 := by
      have hd : w (pairwise_wronskian D b 1 3 * b 1 ^ 7 - pairwise_wronskian D b 2 3 * b 2 ^ 7) ≤ T * n ^ 9 := by
        refine Valuation.map_sub_le _ ?_ ?_
        · rw [map_mul, map_pow, h1, show n ^ 9 = n ^ 2 * n ^ 7 by rw [← pow_add], ← mul_assoc]
          exact mul_le_mul' (intertwining_structured_decomposition_partition_3 1 3) le_rfl
        · rw [map_mul, map_pow, h2, show n ^ 9 = n ^ 2 * n ^ 7 by rw [← pow_add], ← mul_assoc]
          exact mul_le_mul' (intertwining_structured_decomposition_partition_3 2 3) le_rfl
      rw [map_mul, map_mul]
      calc _ ≤ w 2 * n ^ 16 * (T * n ^ 2) * (T * n ^ 9) :=
            mul_le_mul' (mul_le_mul' het (intertwining_structured_decomposition_partition_3 0 3)) hd
        _ = w 2 * T ^ 2 * n ^ 27 := by
          rw [show n ^ 27 = n ^ 16 * n ^ 2 * n ^ 9 by simp only [← pow_add]]
          simp only [sq, mul_comm, mul_left_comm, mul_assoc]
    simpa using valuation_quotient_bound_valuation_order_invariance_and_selection w (k := 1) hn e1 hx
  · have q_bracket_bound : w (scaled_cross_difference D δ b 2 * pairwise_wronskian D b 1 3 / b 2 ^ 14) * n ^ 9 ≤ T ^ 2 := by
      refine valuation_quotient_bound_valuation_order_invariance_and_selection w (j := 5) hn (by rw [map_pow, h2]) ?_
      rw [map_mul, show n ^ 5 = n ^ 3 * n ^ 2 by rw [← pow_add]]
      calc _ ≤ T * n ^ 3 * (T * n ^ 2) := mul_le_mul' (hmi 2) (intertwining_structured_decomposition_partition_3 1 3)
        _ = T ^ 2 * (n ^ 3 * n ^ 2) := by simp only [sq, mul_comm, mul_left_comm, mul_assoc]
    have pm_identity : w (scaled_cross_difference D δ b 1 * pairwise_wronskian D b 2 3 / b 1 ^ 14) * n ^ 9 ≤ T ^ 2 := by
      refine valuation_quotient_bound_valuation_order_invariance_and_selection w (j := 5) hn (by rw [map_pow, h1]) ?_
      rw [map_mul, show n ^ 5 = n ^ 3 * n ^ 2 by rw [← pow_add]]
      calc _ ≤ T * n ^ 3 * (T * n ^ 2) := mul_le_mul' (hmi 1) (intertwining_structured_decomposition_partition_3 2 3)
        _ = T ^ 2 * (n ^ 3 * n ^ 2) := by simp only [sq, mul_comm, mul_left_comm, mul_assoc]
    have q : w (scaled_cross_difference D δ b 2 * pairwise_wronskian D b 1 3 / b 2 ^ 14 - scaled_cross_difference D δ b 1 * pairwise_wronskian D b 2 3 / b 1 ^ 14) * n ^ 9
        ≤ T ^ 2 := valuation_difference_bound_valuation_order_invariance_and_selection_2 w q_bracket_bound pm_identity
    rw [map_mul, map_mul]
    calc w 2 * w (weighted_derivative_sum δ b) *
          w (scaled_cross_difference D δ b 2 * pairwise_wronskian D b 1 3 / b 2 ^ 14 - scaled_cross_difference D δ b 1 * pairwise_wronskian D b 2 3 / b 1 ^ 14) * n
        ≤ w 2 * n ^ 8 *
          w (scaled_cross_difference D δ b 2 * pairwise_wronskian D b 1 3 / b 2 ^ 14 - scaled_cross_difference D δ b 1 * pairwise_wronskian D b 2 3 / b 1 ^ 14) * n :=
          mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hH) le_rfl) le_rfl
      _ = w 2 * (w (scaled_cross_difference D δ b 2 * pairwise_wronskian D b 1 3 / b 2 ^ 14 - scaled_cross_difference D δ b 1 * pairwise_wronskian D b 2 3 / b 1 ^ 14) *
          n ^ 9) := by
          rw [show n ^ 9 = n ^ 8 * n by rw [← pow_succ]]
          simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ w 2 * T ^ 2 := mul_le_mul' le_rfl q

theorem valuation_preservation {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (b : Fin 4 → F) (d : S.Dir) (i : Fin 4)
    (h : S.w d (b i) = norm_sup (S.w d) b) : S.base_valuation (b i) = norm_sup S.base_valuation b := by
  refine le_antisymm (valuation_bounded_by_max _ b i) (Finset.sup_le fun j _ => ?_)
  by_contra hlt
  have h' := valuation_order_respects_height S (not_le.mp hlt) d
  rw [h] at h'
  exact absurd (valuation_bounded_by_max (S.w d) b j) (not_le.mpr h')

theorem max_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (ζ : F) (X : Γ) (hB : height_bounded_by S a ζ X)
    (hno : ¬ ∃ q, def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a ζ q)) (h_no_small_deriv : ¬ ∃ q, term_qmmesj S.base_valuation (permuted_b a ζ q) < 1) :
    max (pair_sup D S.base_valuation a) (def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a) ^ 2 ≤ X := by
  have h := hB.2.2.1
  rw [case_split_max_value, dif_neg hno, dif_neg h_no_small_deriv] at h
  rw [show max (pair_sup D S.base_valuation a) (def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a) ^ 4 =
    (max (pair_sup D S.base_valuation a) (def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a) ^ 2) ^ 2 by rw [← pow_mul]] at h
  exact (pow_le_pow_iff_left₀ zero_le' zero_le' (by norm_num)).mp h

def approximation_condition_valuation_order_invariance_and_selection {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (u g : F) (n B : Γ) : Prop :=
  (w (c 0) = norm_sup w c → w (def_valuation_family_main_theorem_4 D δ c - u * g) * n ≤ B) ∧
  (w (c 2) = norm_sup w c → w (def_valuation_family_main_theorem_5 D δ c - u * g) * n ≤ B) ∧
  (w (c 1) = norm_sup w c → w (def_valuation_family_main_theorem_5 D δ (swap_indices_0_2 c) - u * g) * n ≤ B)

theorem multiplicative_valuation_order_invariance_and_selection_3 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    log_cubed_bound (x * y) = log_cubed_bound x + log_cubed_bound y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [log_cubed_bound, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul]
  rfl

theorem power_valuation_order_invariance_and_selection {x : Γ} (hx : x ≠ 0) (n : ℕ) : log_cubed_bound (x ^ n) = n * log_cubed_bound x := by
  induction n with
  | zero =>
    have h := multiplicative_valuation_order_invariance_and_selection_3 (one_ne_zero (α := Γ)) (one_ne_zero (α := Γ))
    rw [one_mul] at h
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    linarith
  | succ n ih =>
    rw [pow_succ, multiplicative_valuation_order_invariance_and_selection_3 (pow_ne_zero _ hx) hx, ih]
    push_cast; ring

theorem quotient_valuation_order_invariance_and_selection {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    log_cubed_bound (x / y) = log_cubed_bound x - log_cubed_bound y := by
  have h := multiplicative_valuation_order_invariance_and_selection_3 (div_ne_zero hx hy) hy
  rw [div_mul_cancel₀ x hy] at h
  linarith

theorem monotone_valuation_order_invariance_and_selection_3 {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : log_cubed_bound x ≤ log_cubed_bound y := by
  by_contra hlt
  have hy : y ≠ 0 := fun h0 => hx (le_antisymm (h0 ▸ h) zero_le')
  exact absurd h (not_le.mpr (gamma_lt_via_norm hx (not_le.mp hlt) hy))

theorem sup_preservation {K F ι : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} [Fintype ι] (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (g : ι → F) (i0 : ι)
    (h0 : g i0 ≠ 0) :
    log_cubed_bound (Finset.univ.sup fun i => S.w d (g i)) = log_cubed_bound (Finset.univ.sup fun i => S.base_valuation (g i)) := by
  have key : ∀ v v' : Valuation F Γ, (∀ x, log_cubed_bound (v x) = log_cubed_bound (v' x)) →
      log_cubed_bound (Finset.univ.sup fun i => v (g i)) ≤ log_cubed_bound (Finset.univ.sup fun i => v' (g i)) := by
    intro v v' boolean_component_weight
    have : Nonempty ι := ⟨i0⟩
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => v (g i))
    have hi' : (Finset.univ.sup fun i => v (g i)) = v (g i) := hi
    rw [hi', boolean_component_weight]
    by_cases hgi : g i = 0
    · exfalso
      have h1 : v (g i0) ≤ Finset.univ.sup fun i => v (g i) :=
        Finset.le_sup (f := fun i => v (g i)) (Finset.mem_univ i0)
      rw [hi', hgi, map_zero] at h1
      exact (Valuation.ne_zero_iff v).mpr h0 (le_antisymm h1 zero_le')
    · exact monotone_valuation_order_invariance_and_selection_3 ((Valuation.ne_zero_iff v').mpr hgi)
        (Finset.le_sup (f := fun i => v' (g i)) (Finset.mem_univ i))
  exact le_antisymm (key _ _ (S.size d)) (key _ _ fun x => (S.size d x).symm)

theorem permutation_decomposition_valuation_order_invariance_and_selection {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) :
    ∃ (σ : Fin 4 → Fin 4) (u : Fin 4 → F), (∀ i, u i = 1 ∨ u i = ζ) ∧
      permuted_b a ζ q = fun i => u i * a (σ i) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · exact ⟨![0, 1, 2, 3], fun _ => 1, fun _ => Or.inl rfl,
      by funext j; fin_cases j <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]⟩
  · exact ⟨![2, 3, 0, 1], fun _ => 1, fun _ => Or.inl rfl,
      by funext j; fin_cases j <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]⟩
  · exact ⟨![0, 2, 1, 3], fun _ => 1, fun _ => Or.inl rfl,
      by funext j; fin_cases j <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]⟩
  · exact ⟨![1, 3, 0, 2], fun _ => 1, fun _ => Or.inl rfl,
      by funext j; fin_cases j <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]⟩
  · exact ⟨![0, 3, 2, 1], ![1, ζ, 1, ζ], fun j => by fin_cases j <;> simp,
      by funext j; fin_cases j <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]⟩
  · exact ⟨![2, 1, 0, 3], ![1, ζ, 1, ζ], fun j => by fin_cases j <;> simp,
      by funext j; fin_cases j <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]⟩

theorem derivation_product_scaling_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a : Fin 4 → F) (σ : Fin 4 → Fin 4) (u : Fin 4 → F) (hu : ∀ i, D (u i) = 0)
    (i j : Fin 4) :
    pairwise_wronskian D (fun k => u k * a (σ k)) i j = u i * u j * pairwise_wronskian D a (σ i) (σ j) := by
  simp only [pairwise_wronskian, Derivation.leibniz, hu, smul_eq_mul]
  ring

theorem valuation_bound_under_indexed_family_transform {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (q : Fin 3 × Bool) :
    pair_sup D v (permuted_b a (algebraMap K F z) q) ≤ pair_sup D v a := by
  have boolean_component_weight : v (algebraMap K F z) = 1 := zeta_valuation_trivial v (by rw [← map_pow, hz, map_neg, map_one])
  obtain ⟨σ, u, hu, hc⟩ := permutation_decomposition_valuation_order_invariance_and_selection a (algebraMap K F z) q
  have hD : ∀ i, D (u i) = 0 := fun i => by
    rcases hu i with h | h <;> rw [h] <;> simp
  have hvu : ∀ i, v (u i) = 1 := fun i => by
    rcases hu i with h | h <;> rw [h] <;> simp [boolean_component_weight]
  unfold pair_sup
  rw [valuation_invariant_under_specific_transform v a boolean_component_weight q, div_eq_mul_inv, div_eq_mul_inv]
  refine mul_le_mul' (Finset.sup_le fun p _ => ?_) le_rfl
  rw [hc, derivation_product_scaling_identity D a σ u hD p.1 p.2, map_mul, map_mul, hvu, hvu, one_mul, one_mul]
  exact Finset.le_sup (f := fun p : Fin 4 × Fin 4 => v (pairwise_wronskian D a p.1 p.2))
    (Finset.mem_univ (σ p.1, σ p.2))

theorem contradiction_from_valuation_bounds_and_inequality (hT : choice_nonvanishing) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K)
    (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a)
    (hno : ¬ ∃ q, def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q))
    (h_no_small_deriv : ¬ ∃ q, term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1) (d : S.Dir) (q : Fin 3 × Bool)
    (hx : case_split_max_value D (S.w d) (S.δ d) a (algebraMap K F z) =
      def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q))
    (h_intro_hypothesis : def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q) ≤
      (S.w d 2 * (term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) q) *
        pair_sup D (S.w d) (permuted_b a (algebraMap K F z) q)) ^ 2) ^ 2) : False := by
  obtain ⟨h_det_existence, hdir⟩ := hT K F D S a z 1 hz hs
  obtain ⟨h_det_ne_zero_3, hlg, -⟩ := hdir d
  have hx0 : case_split_max_value D S.base_valuation S.δ0 a (algebraMap K F z) =
      max (pair_sup D S.base_valuation a) (def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a) ^ 4 := by
    unfold case_split_max_value; rw [dif_neg hno, dif_neg h_no_small_deriv]
  have type_nonempty : max (pair_sup D S.base_valuation a) (def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a) ≠ 0 := by
    intro h0; apply h_det_existence; rw [hx0, h0]; simp
  have morphism_evaluation_at_points : def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q) ≠ 0 := hx ▸ h_det_ne_zero_3
  have hem : term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) q) ≤ 1 := by
    unfold term_qmmesj
    by_cases hN : norm_sup (S.w d) (permuted_b a (algebraMap K F z) q) = 0
    · rw [hN, div_zero]; exact zero_le'
    · rw [div_le_iff₀ (zero_lt_iff.mpr hN), one_mul]
      exact max_le (valuation_bounded_by_max _ _ 0) (valuation_bounded_by_max _ _ 1)
  have hep := valuation_bound_under_indexed_family_transform D (S.w d) a z hz q
  have hR : def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q) ≤
      (S.w d 2 * pair_sup D (S.w d) a ^ 2) ^ 2 := by
    refine le_trans h_intro_hypothesis ?_
    have h1 : term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) q) * pair_sup D (S.w d) (permuted_b a (algebraMap K F z) q)
        ≤ pair_sup D (S.w d) a := by
      calc _ ≤ 1 * pair_sup D (S.w d) a := mul_le_mul' hem hep
        _ = _ := one_mul _
    exact pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' h1 2)) 2
  have r_exists_2 : (S.w d 2 * pair_sup D (S.w d) a ^ 2) ^ 2 ≠ 0 :=
    fun h0 => morphism_evaluation_at_points (le_antisymm (h0 ▸ hR) zero_le')
  have h_w_ne_zero_4 : S.w d 2 ≠ 0 := by intro h0; apply r_exists_2; simp [h0]
  have h_poly_range_eq_6 : pair_sup D (S.w d) a ≠ 0 := by intro h0; apply r_exists_2; simp [h0]
  have l1 := monotone_valuation_order_invariance_and_selection_3 morphism_evaluation_at_points hR
  rw [← hx, hlg, hx0, power_valuation_order_invariance_and_selection type_nonempty,
    power_valuation_order_invariance_and_selection (mul_ne_zero h_w_ne_zero_4 (pow_ne_zero _ h_poly_range_eq_6)),
    multiplicative_valuation_order_invariance_and_selection_3 h_w_ne_zero_4 (pow_ne_zero _ h_poly_range_eq_6), power_valuation_order_invariance_and_selection h_poly_range_eq_6] at l1
  have h2 : (2 : F) ≠ 0 := by exact_mod_cast char_zero_nat_cast_nonzero_valuation_order_invariance_and_selection (K := K) (F := F) 2 (by norm_num)
  have hw0 : S.base_valuation 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr h2
  have h_val_ge_one : valuation_int_part (1 : Γ) = 0 := by simpa using S.valuation_int_zero 1
  have aeval_homogeneous_scaling_span_integrality_transcendence : S.base_valuation 2 < 1 := by simpa using S.small
  have h_log_height_7 : log_cubed_bound (S.base_valuation 2) < log_cubed_bound 1 :=
    valuation_strict_mono_under_equal_image hw0 one_ne_zero (by rw [S.valuation_int_zero, h_val_ge_one]) aeval_homogeneous_scaling_span_integrality_transcendence
  have l_ne_one : log_cubed_bound (1 : Γ) = 0 := by
    have h := multiplicative_valuation_order_invariance_and_selection_3 (one_ne_zero (α := Γ)) (one_ne_zero (α := Γ))
    rw [one_mul] at h; linarith
  have hN : ∀ v : Valuation F Γ, norm_sup v a ≠ 0 := fun v h0 => by
    have h1 := valuation_bounded_by_max v a 0
    rw [h0] at h1
    exact (Valuation.ne_zero_iff v).mpr (hs.ne 0) (le_antisymm h1 zero_le')
  have hP : ∀ v : Valuation F Γ,
      (Finset.univ.sup fun p : Fin 4 × Fin 4 => v (pairwise_wronskian D a p.1 p.2)) ≠ 0 := fun v =>
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr
      (hs.coprime_quadruple_derivative_nonzero 0 1 (by decide))))
      (Finset.le_sup (f := fun p : Fin 4 × Fin 4 => v (pairwise_wronskian D a p.1 p.2)) (Finset.mem_univ (0, 1))))
  have log_bound_eq : log_cubed_bound (pair_sup D (S.w d) a) = log_cubed_bound (pair_sup D S.base_valuation a) := by
    unfold pair_sup
    rw [quotient_valuation_order_invariance_and_selection (hP _) (pow_ne_zero _ (hN _)),
      quotient_valuation_order_invariance_and_selection (hP _) (pow_ne_zero _ (hN _)),
      power_valuation_order_invariance_and_selection (hN _), power_valuation_order_invariance_and_selection (hN _),
      sup_preservation S d (fun p : Fin 4 × Fin 4 => pairwise_wronskian D a p.1 p.2) (0, 1)
        (hs.coprime_quadruple_derivative_nonzero 0 1 (by decide))]
    unfold norm_sup
    rw [sup_preservation S d a 0 (hs.ne 0)]
  have h_pow_pos_2 : log_cubed_bound (pair_sup D S.base_valuation a) ≤ log_cubed_bound (max (pair_sup D S.base_valuation a) (def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a)) :=
    monotone_valuation_order_invariance_and_selection_3 (div_ne_zero (hP _) (pow_ne_zero _ (hN _))) (le_max_left _ _)
  rw [S.size d 2] at l1
  push_cast at l1
  linarith

theorem existence_of_matching_companion_value_index (hC : Choice) (hT : choice_nonvanishing) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K)
    (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a)
    (hno : ¬ ∃ q, def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q))
    (h_no_small_deriv : ¬ ∃ q, term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1) (d : S.Dir) :
    ∃ q, case_split_companion_value D (S.w d) (S.δ d) a (algebraMap K F z) = sup_of_transformed_values D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q) := by
  have z_pow_eight_eq_neg_one : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  unfold case_split_companion_value
  by_cases h : ∃ q, def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q)
  · rw [dif_pos h]
    have hx : case_split_max_value D (S.w d) (S.δ d) a (algebraMap K F z) =
        def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) h.choose) := by
      unfold case_split_max_value; rw [dif_pos h]
    unfold conditional_bound_or_sup
    split_ifs with h_intro_hypothesis
    · exact (contradiction_from_valuation_bounds_and_inequality hT K F D S a z hz hs hno h_no_small_deriv d h.choose hx h_intro_hypothesis).elim
    · exact ⟨h.choose, rfl⟩
  · rw [dif_neg h]
    split_ifs with h2
    · exact ⟨h2.choose, rfl⟩
    · exact ⟨(0, false), by simp [permuted_b, conditional_swap, flat_case_split]⟩

theorem max_valuation_equals_opaque_norm_when_not_small {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (h : ¬ term_qmmesj w c < 1) : max (w (c 0)) (w (c 1)) = norm_sup w c := by
  have hle : max (w (c 0)) (w (c 1)) ≤ norm_sup w c :=
    max_le (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 0))
      (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 1))
  refine le_antisymm hle (not_lt.mp fun hlt => h ?_)
  have hN : 0 < norm_sup w c := lt_of_le_of_lt zero_le' hlt
  unfold term_qmmesj
  exact (div_lt_iff₀ hN).mpr (by simpa using hlt)

theorem pairwise_max_valuation_equals_opaque_norm {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (z : K) (hz : z ^ 8 = -1)
    (h_no_small_deriv : ¬ ∃ q, term_qmmesj w (permuted_b a (algebraMap K F z) q) < 1) (i j : Fin 4) (hij : i ≠ j) :
    max (w (a i)) (w (a j)) = norm_sup w a := by
  have hζ : w (algebraMap K F z) = 1 := zeta_valuation_trivial w (by rw [← map_pow, hz, map_neg, map_one])
  have P : ∀ q, max (w (permuted_b a (algebraMap K F z) q 0)) (w (permuted_b a (algebraMap K F z) q 1)) =
      norm_sup w a := fun q => by
    rw [← valuation_invariant_under_specific_transform w a hζ q]
    exact max_valuation_equals_opaque_norm_when_not_small w _ fun h => h_no_small_deriv ⟨q, h⟩
  have h_p_apply := P (0, false)
  have h_p_zero := P (0, true)
  have predicate_apply := P (1, false)
  have h_p_instance_2 := P (1, true)
  have h_p_instance := P (2, false)
  have h_p_instance_3 := P (2, true)
  simp only [permuted_b, conditional_swap, flat_case_split, swap_last_two, map_mul, hζ, one_mul, Bool.false_eq_true, ite_true, ite_false,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.cons_val_three] at h_p_apply h_p_zero predicate_apply h_p_instance_2 h_p_instance h_p_instance_3
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
    first | assumption | rwa [max_comm]

theorem valuation_of_natural_number_le_one_valuation_order_invariance_and_selection {F : Type} [Field F] (w : Valuation F Γ) (n : ℕ) :
    w (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ]
    exact Valuation.map_add_le _ ih (by rw [map_one])

theorem valuation_linear_combination_le_one {F : Type} [Field F] (w : Valuation F Γ) {a x c : F} (ha : w a ≤ 1)
    (hx : w x ≤ 1) (hc : w c ≤ 1) : w (a * x + c) ≤ 1 :=
  Valuation.map_add_le _ (by rw [map_mul]; exact mul_le_one' ha hx) hc

theorem valuation_root_of_minus_one_close_to_one {F : Type} [Field F] (w : Valuation F Γ) (hw : w 2 < 1) {ζ : F}
    (hζ : ζ ^ 8 = -1) : w (ζ - 1) < 1 := by
  have h1 : w ζ = 1 := zeta_valuation_trivial w hζ
  have hx : w (ζ - 1) ≤ 1 := Valuation.map_sub_le _ h1.le (by rw [map_one])
  have hn : ∀ n : ℕ, w ((OfNat.ofNat n : ℕ) : F) ≤ 1 := fun n => valuation_of_natural_number_le_one_valuation_order_invariance_and_selection w _
  have four_element_fin_vector : w (4 : F) ≤ 1 := by simpa using hn 4
  have h_level5_prop : w (14 : F) ≤ 1 := by simpa using hn 14
  have h_weight_bound_30 : w (28 : F) ≤ 1 := by simpa using hn 28
  have h_val_bound_26 : w (35 : F) ≤ 1 := by simpa using hn 35
  have c1 : w (1 : F) ≤ 1 := by rw [map_one]
  set x := ζ - 1 with hxd
  have hP : w (((((((4 * x + 14) * x + 28) * x + 35) * x + 28) * x + 14) * x + 4) * x + 1) ≤ 1 :=
    valuation_linear_combination_le_one w (valuation_linear_combination_le_one w (valuation_linear_combination_le_one w (valuation_linear_combination_le_one w
      (valuation_linear_combination_le_one w (valuation_linear_combination_le_one w (valuation_linear_combination_le_one w four_element_fin_vector hx h_level5_prop) hx h_weight_bound_30) hx h_val_bound_26)
      hx h_weight_bound_30) hx h_level5_prop) hx four_element_fin_vector) hx c1
  have e : x ^ 8 =
      -2 * (((((((4 * x + 14) * x + 28) * x + 35) * x + 28) * x + 14) * x + 4) * x + 1) := by
    rw [hxd]; linear_combination hζ
  have z_sub_x_ne_zero : w x ^ 8 < 1 := by
    rw [← map_pow, e, map_mul, Valuation.map_neg]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hP) hw
  by_contra hc
  exact absurd z_sub_x_ne_zero (not_lt.mpr (one_le_pow₀ (not_lt.mp hc)))

theorem approximation_error_bound_valuation_order_invariance_and_selection {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : approximation_sequence 2 w δ) : w (δ (-2) + 2) ≤ w 2 * w 2 := by
  have bound_add_diophantine_approximation_bounds_7 := hap.add
  have hmul := hap.mul
  have hpr := hap.prime
  simp only [Nat.cast_ofNat] at bound_add_diophantine_approximation_bounds_7 hmul hpr
  have h0 : δ 0 = 0 := by
    have h := hmul 0 0
    simp only [mul_zero, zero_mul, map_zero, sub_zero] at h
    exact (Valuation.zero_iff w).mp (le_antisymm h zero_le')
  have moller_column_decomposition : w (δ 1) ≤ w 2 := by
    have h := hmul 1 1
    rw [one_mul, show δ 1 - 1 * δ 1 - 1 * δ 1 = -δ 1 by ring, Valuation.map_neg, map_one,
      mul_one, mul_one] at h
    exact h
  have hdm : w (δ (-1)) ≤ w 2 := by
    have h := bound_add_diophantine_approximation_bounds_7 1 (-1)
    rw [show (1 : F) + -1 = 0 by ring, h0, Valuation.map_neg, map_one, max_self, mul_one] at h
    rw [show δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 by ring]
    exact Valuation.map_sub_le _ (by rw [Valuation.map_neg]; exact h) moller_column_decomposition
  have h3 := hmul (-1) 2
  rw [show (-1 : F) * 2 = -2 by ring, Valuation.map_neg, map_one, one_mul] at h3
  rw [show δ (-2) + 2 = (δ (-2) - -1 * δ 2 - 2 * δ (-1)) - (δ 2 - 2) + 2 * δ (-1) by ring]
  refine Valuation.map_add_le _ (Valuation.map_sub_le _ h3 hpr) ?_
  rw [map_mul]
  exact mul_le_mul_of_nonneg_left hdm zero_le'

theorem valuation_bound_four_delta_minus_z_fifth (hR : uniform_shift_bound_section_bundle_quotient) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : approximation_sequence 2 w δ) (z : K)
    (hz : z ^ 8 = -1) : w (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) ≤ w 2 := by
  set ζ := algebraMap K F z with zeta_m
  have hζ : ζ ^ 8 = -1 := by rw [zeta_m, ← map_pow, hz, map_neg, map_one]
  have h1 : w ζ = 1 := zeta_valuation_trivial w hζ
  have h2 : (2 : F) ≠ 0 := by exact_mod_cast char_zero_nat_cast_nonzero_valuation_order_invariance_and_selection (K := K) (F := F) 2 (by norm_num)
  have h_w2_ne_zero : w 2 ≠ 0 := (Valuation.ne_zero_iff w).mpr h2
  have valuation_compat := (hR K F w δ hw hap).2 ζ (valuation_root_of_minus_one_close_to_one w hw hζ)
  rw [show ζ ^ 8 - 1 = -2 by rw [hζ]; ring] at valuation_compat
  have hsq : w (ζ ^ 2 - 1) ≤ 1 :=
    Valuation.map_sub_le _ (by rw [map_pow, h1, one_pow]) (by rw [map_one])
  have hrhs : max (w (2 * (ζ ^ 2 - 1))) (max (w 4) (w (-2 : F))) ≤ w 2 := by
    refine max_le ?_ (max_le ?_ ?_)
    · rw [map_mul]; exact mul_le_of_le_one_right' hsq
    · rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_of_le_one_left' hw.le
    · rw [Valuation.map_neg]
  have hE := valuation_compat.trans hrhs
  have half_r_s_eq : w (δ (-2) / 2 + 1) ≤ w 2 := by
    have e : w (δ (-2) / 2 + 1) = w (δ (-2) + 2) / w 2 := by
      rw [← map_div₀]; congr 1; field_simp
    rw [e, div_le_iff₀ (zero_lt_iff.mpr h_w2_ne_zero)]
    exact approximation_error_bound_valuation_order_invariance_and_selection w δ hap
  have hmid : w (4 * ζ ^ 7 * δ ζ + ζ ^ 4) ≤ w 2 := by
    rw [show 4 * ζ ^ 7 * δ ζ + ζ ^ 4 =
      (δ (-2) / 2 + 1) - (δ (-2) / 2 - 4 * ζ ^ 7 * δ ζ - (ζ ^ 4 - 1)) by ring]
    exact Valuation.map_sub_le _ half_r_s_eq hE
  rw [show 4 * δ ζ - ζ ^ 5 = -ζ * (4 * ζ ^ 7 * δ ζ + ζ ^ 4) by
      linear_combination (4 * δ ζ) * hζ,
    map_mul, Valuation.map_neg, h1, one_mul]
  exact hmid

theorem derivation_commutes_with_scalar {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (z : K) (x : F) : D (algebraMap K F z * x) = algebraMap K F z * D x := by
  rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]

def derivation_leibniz_defect {F : Type} [Field F] (δ : F → F) (ζ x : F) : F :=
  δ (ζ * x) - ζ * δ x - x * δ ζ

theorem leibniz_defect_valuation_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : approximation_sequence 2 w δ) (ζ : F) (boolean_component_weight : w ζ = 1) (x : F) :
    w (derivation_leibniz_defect δ ζ x) ≤ w 2 * w x := by
  have h := hap.mul ζ x
  simp only [Nat.cast_ofNat, boolean_component_weight, one_mul] at h
  exact h

def cross_term_negative_def {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (ζ : F) (b : Fin 4 → F) : F :=
  -(4 * ζ * (derivation_leibniz_defect δ ζ (b 3) * pairwise_wronskian D b 1 2 + derivation_leibniz_defect δ ζ (b 1) * pairwise_wronskian D b 2 3))

def cross_term_positive_def {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (ζ : F) (b : Fin 4 → F) : F :=
  4 * ζ * (derivation_leibniz_defect δ ζ (b 1) * pairwise_wronskian D b 0 3 - derivation_leibniz_defect δ ζ (b 3) * pairwise_wronskian D b 0 1)

theorem transformed_index0 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (ζ : F) (hD : ∀ x, D (ζ * x) = ζ * D x) (b : Fin 4 → F) :
    scaled_cross_difference D δ (flat_case_split ζ 2 b) 0 = -(ζ ^ 2 * scaled_cross_difference D δ b 0) - ζ * (4 * δ ζ) * (b 2 * pairwise_wronskian D b 1 3) +
      cross_term_negative_def D δ ζ b := by
  simp only [scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply, pairwise_wronskian,
    cross_term_negative_def, derivation_leibniz_defect, flat_case_split]
  simp [Fin.succAbove, hD]
  ring

theorem transformed_index2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (ζ : F) (hD : ∀ x, D (ζ * x) = ζ * D x) (b : Fin 4 → F) :
    scaled_cross_difference D δ (flat_case_split ζ 2 b) 2 = -(ζ ^ 2 * scaled_cross_difference D δ b 2) + ζ * (4 * δ ζ) * (b 0 * pairwise_wronskian D b 1 3) +
      cross_term_positive_def D δ ζ b := by
  simp only [scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply, pairwise_wronskian,
    cross_term_positive_def, derivation_leibniz_defect, flat_case_split]
  simp [Fin.succAbove, Fin.lt_def, hD]
  ring

theorem transformed_difference_expansion_valuation_order_invariance_and_selection_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : ∀ x, D (ζ * x) = ζ * D x) (b : Fin 4 → F)
    (h0 : b 0 ≠ 0) :
    def_valuation_family_main_theorem_4 D δ (flat_case_split ζ 2 b) - ζ ^ 4 * def_valuation_family_main_theorem_4 D δ b =
      (b 2 * pairwise_wronskian D b 1 3 * (2 * ζ ^ 3 * (4 * δ ζ - ζ ^ 5) * scaled_cross_difference D δ b 0 - 2 * scaled_cross_difference D δ b 0 +
          ζ ^ 2 * (4 * δ ζ - ζ ^ 5) ^ 2 * (b 2 * pairwise_wronskian D b 1 3) +
          2 * ζ ^ 7 * (4 * δ ζ - ζ ^ 5) * (b 2 * pairwise_wronskian D b 1 3) - 2 * ζ ^ 4 * (b 1 * pairwise_wronskian D b 2 3)) +
        2 * (-(ζ ^ 2 * scaled_cross_difference D δ b 0) - ζ * (4 * δ ζ) * (b 2 * pairwise_wronskian D b 1 3)) *
          cross_term_negative_def D δ ζ b + cross_term_negative_def D δ ζ b ^ 2) / b 0 ^ 7 := by
  have hM := transformed_index0 D δ ζ hD b
  have hc : def_valuation_family_main_theorem_4 D δ (flat_case_split ζ 2 b) * b 0 ^ 7 = scaled_cross_difference D δ (flat_case_split ζ 2 b) 0 ^ 2 +
      ζ ^ 4 * b 2 * b 3 * pairwise_wronskian D b 1 3 * pairwise_wronskian D b 1 2 := by
    have e : def_valuation_family_main_theorem_4 D δ (flat_case_split ζ 2 b) = (scaled_cross_difference D δ (flat_case_split ζ 2 b) 0 ^ 2 +
        ζ ^ 4 * b 2 * b 3 * pairwise_wronskian D b 1 3 * pairwise_wronskian D b 1 2) / b 0 ^ 7 := by
      unfold def_valuation_family_main_theorem_4
      congr 1
      simp [flat_case_split, pairwise_wronskian, hD]
      ring
    rw [e]
    exact div_mul_cancel₀ _ (pow_ne_zero _ h0)
  have hb : def_valuation_family_main_theorem_4 D δ b * b 0 ^ 7 = scaled_cross_difference D δ b 0 ^ 2 + b 1 * b 2 * pairwise_wronskian D b 1 3 * pairwise_wronskian D b 2 3 :=
    div_mul_cancel₀ _ (pow_ne_zero _ h0)
  rw [hM] at hc
  rw [eq_div_iff (pow_ne_zero _ h0)]
  unfold cross_term_negative_def pairwise_wronskian at *
  linear_combination hc - ζ ^ 4 * hb + (b 2 * (b 1 * D (b 3) - b 3 * D (b 1)) *
    (ζ ^ 4 * b 2 * (b 1 * D (b 3) - b 3 * D (b 1)) + 2 * scaled_cross_difference D δ b 0)) * hζ

theorem transformed_difference_expansion_valuation_order_invariance_and_selection_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : ∀ x, D (ζ * x) = ζ * D x) (b : Fin 4 → F)
    (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h2 : b 2 ≠ 0) :
    def_valuation_family_main_theorem_5 D δ (flat_case_split ζ 2 b) - ζ ^ 4 * def_valuation_family_main_theorem_5 D δ b =
      (pairwise_wronskian D b 1 3 * (2 * scaled_cross_difference D δ b 2 * b 0 ^ 8 -
                          2 * ζ ^ 3 * (4 * δ ζ - ζ ^ 5) * scaled_cross_difference D δ b 2 * b 0 ^ 8 +
                          (ζ ^ 2 * (4 * δ ζ - ζ ^ 5) ^ 2 + 2 * ζ ^ 7 * (4 * δ ζ - ζ ^ 5)) * (b 0 ^ 9 * pairwise_wronskian D b 1 3) +
                          2 * ζ ^ 4 * (pairwise_wronskian D b 1 3 * b 0 * (b 3 ^ 8 - b 2 ^ 8)) -
                          2 * ζ ^ 4 * (b 2 ^ 8 * b 3 * pairwise_wronskian D b 0 1)) +
        b 0 ^ 7 * (2 * (-(ζ ^ 2 * scaled_cross_difference D δ b 2) + ζ * (4 * δ ζ) * (b 0 * pairwise_wronskian D b 1 3)) *
          cross_term_positive_def D δ ζ b + cross_term_positive_def D δ ζ b ^ 2)) / b 2 ^ 14 := by
  have hM := transformed_index2 D δ ζ hD b
  have hc : def_valuation_family_main_theorem_5 D δ (flat_case_split ζ 2 b) * b 2 ^ 14 = b 0 ^ 7 * scaled_cross_difference D δ (flat_case_split ζ 2 b) 2 ^ 2 +
      ζ ^ 2 * pairwise_wronskian D b 3 1 * (b 2 ^ 8 * (ζ * b 1) * (ζ * pairwise_wronskian D b 0 3) +
        (b 0 ^ 8 - (ζ * b 3) ^ 8) * b 0 * (ζ ^ 2 * pairwise_wronskian D b 3 1)) := by
    have e : def_valuation_family_main_theorem_5 D δ (flat_case_split ζ 2 b) = (b 0 ^ 7 * scaled_cross_difference D δ (flat_case_split ζ 2 b) 2 ^ 2 +
        ζ ^ 2 * pairwise_wronskian D b 3 1 * (b 2 ^ 8 * (ζ * b 1) * (ζ * pairwise_wronskian D b 0 3) +
          (b 0 ^ 8 - (ζ * b 3) ^ 8) * b 0 * (ζ ^ 2 * pairwise_wronskian D b 3 1))) / b 2 ^ 14 := by
      unfold def_valuation_family_main_theorem_5
      congr 1
      simp [flat_case_split, pairwise_wronskian, hD, diff_eighth_powers]
      ring
    rw [e]
    exact div_mul_cancel₀ _ (pow_ne_zero _ h2)
  have hb : def_valuation_family_main_theorem_5 D δ b * b 2 ^ 14 = b 0 ^ 7 * scaled_cross_difference D δ b 2 ^ 2 +
      pairwise_wronskian D b 1 3 * (b 2 ^ 8 * b 3 * pairwise_wronskian D b 0 1 + diff_eighth_powers b * b 0 * pairwise_wronskian D b 1 3) :=
    div_mul_cancel₀ _ (pow_ne_zero _ h2)
  rw [hM] at hc
  rw [eq_div_iff (pow_ne_zero _ h2)]
  unfold cross_term_positive_def pairwise_wronskian diff_eighth_powers at *
  linear_combination hc - ζ ^ 4 * hb + (b 0 * (b 1 * D (b 3) - b 3 * D (b 1)) *
    (ζ ^ 4 * b 0 ^ 8 * (b 1 * D (b 3) - b 3 * D (b 1)) - 2 * b 0 ^ 7 * scaled_cross_difference D δ b 2 -
      ζ ^ 4 * b 3 ^ 8 * (b 1 * D (b 3) - b 3 * D (b 1)))) * hζ -
    (b 0 * ζ ^ 4 * (b 1 * D (b 3) - b 3 * D (b 1)) ^ 2) * hE

theorem valuation_mul_le_valuation_order_invariance_and_selection {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {p q : Γ}
    (hx : w x ≤ p) (hy : w y ≤ q) : w (x * y) ≤ p * q := by
  rw [map_mul]; exact mul_le_mul' hx hy

theorem valuation_div_mul_bound {F : Type} [Field F] (w : Valuation F Γ) {N d : F} {n c : Γ} {k : ℕ}
    (hn : n ≠ 0) (hd : w d = n ^ (k + 1)) (hN : w N ≤ c * n ^ k) : w (N / d) * n ≤ c := by
  rw [map_div₀, hd, pow_succ, div_mul_eq_mul_div, mul_div_mul_right _ _ hn,
    div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))]
  exact hN

theorem valuation_bounds_collection {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : approximation_sequence 2 w δ) (ζ : F)
    (hζ : ζ ^ 8 = -1) (hk : w (4 * δ ζ - ζ ^ 5) ≤ w 2) (b : Fin 4 → F) (hn : norm_sup w b ≠ 0) :
    (∀ k : ℕ, w (ζ ^ k) = 1) ∧ w ζ = 1 ∧ w (4 * δ ζ - ζ ^ 5) ≤ 1 ∧
      w ((4 * δ ζ - ζ ^ 5) ^ 2) ≤ w 2 ∧ w (4 * δ ζ) ≤ 1 ∧ w (4 : F) ≤ 1 ∧
      (∀ i j, w (pairwise_wronskian D b i j) ≤ max (pair_sup D w b) (def_valuation_family_main_theorem_8 D w δ b) * norm_sup w b ^ 2) ∧
      (∀ k, w (scaled_cross_difference D δ b k) ≤ max (pair_sup D w b) (def_valuation_family_main_theorem_8 D w δ b) * norm_sup w b ^ 3) ∧
      (∀ i j k, w (b i * pairwise_wronskian D b j k) ≤ max (pair_sup D w b) (def_valuation_family_main_theorem_8 D w δ b) * norm_sup w b ^ 3) ∧
      ∀ i j k, w (derivation_leibniz_defect δ ζ (b i) * pairwise_wronskian D b j k) ≤
        w 2 * (max (pair_sup D w b) (def_valuation_family_main_theorem_8 D w δ b) * norm_sup w b ^ 3) := by
  have boolean_component_weight : w ζ = 1 := zeta_valuation_trivial w hζ
  have hz : ∀ k : ℕ, w (ζ ^ k) = 1 := fun k => by rw [map_pow, boolean_component_weight, one_pow]
  have h1 : w 2 ≤ 1 := hw.le
  have hs1 : w (4 * δ ζ - ζ ^ 5) ≤ 1 := hk.trans h1
  have intertwining_structured_decomposition_partition_3 : ∀ i j, w (pairwise_wronskian D b i j) ≤ max (pair_sup D w b) (def_valuation_family_main_theorem_8 D w δ b) * norm_sup w b ^ 2 := fun i j =>
    (derivation_valuation_bound_valuation_order_invariance_and_selection D w b hn i j).trans (mul_le_mul' (le_max_left _ _) le_rfl)
  refine ⟨hz, boolean_component_weight, hs1, ?_, ?_, ?_, intertwining_structured_decomposition_partition_3, fun k =>
    (derivation_valuation_bound D w δ b hn k).trans (mul_le_mul' (le_max_right _ _) le_rfl), ?_, ?_⟩
  · rw [map_pow, sq]
    exact (mul_le_mul' hk hs1).trans (le_of_eq (mul_one _))
  · have e : 4 * δ ζ = (4 * δ ζ - ζ ^ 5) + ζ ^ 5 := by ring
    rw [e]; exact Valuation.map_add_le _ hs1 (hz 5).le
  · rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h1 h1
  · intro i j k
    refine (valuation_mul_le_valuation_order_invariance_and_selection w (valuation_bounded_by_max w b i) (intertwining_structured_decomposition_partition_3 j k)).trans (le_of_eq ?_)
    simp only [pow_succ, pow_zero, one_mul]
    ac_rfl
  · intro i j k
    refine (valuation_mul_le_valuation_order_invariance_and_selection w ((leibniz_defect_valuation_bound w δ hap ζ boolean_component_weight (b i)).trans
      (mul_le_mul' le_rfl (valuation_bounded_by_max w b i))) (intertwining_structured_decomposition_partition_3 j k)).trans (le_of_eq ?_)
    simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]

theorem transformed_valuation_bound_valuation_order_invariance_and_selection_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : approximation_sequence 2 w δ) (ζ : F)
    (hζ : ζ ^ 8 = -1) (hD : ∀ x, D (ζ * x) = ζ * D x) (hk : w (4 * δ ζ - ζ ^ 5) ≤ w 2)
    (b : Fin 4 → F) (hn : norm_sup w b ≠ 0) (h0 : w (b 0) = norm_sup w b) :
    w (def_valuation_family_main_theorem_4 D δ (flat_case_split ζ 2 b) - ζ ^ 4 * def_valuation_family_main_theorem_4 D δ b) * norm_sup w b ≤
      w 2 * max (pair_sup D w b) (def_valuation_family_main_theorem_8 D w δ b) ^ 2 := by
  have corollary_Q : b 0 ≠ 0 := fun h => hn (by rw [← h0, h, map_zero])
  obtain ⟨hz, boolean_component_weight, hs1, pfaffian_as_determinant_of_submatrix, h4, h_odd_integer_exists, -, hmi, uniform_height_bound_for_large_k, hE⟩ :=
    valuation_bounds_collection D w δ hw hap ζ hζ hk b hn
  rw [transformed_difference_expansion_valuation_order_invariance_and_selection_2 D δ ζ hζ hD b corollary_Q]
  set n := norm_sup w b
  set T := max (pair_sup D w b) (def_valuation_family_main_theorem_8 D w δ b)
  have h1 : w 2 ≤ 1 := hw.le
  have hR : w (cross_term_negative_def D δ ζ b) ≤ w 2 * (T * n ^ 3) := by
    unfold cross_term_negative_def
    rw [Valuation.map_neg]
    exact (valuation_mul_le_valuation_order_invariance_and_selection w (valuation_mul_le_valuation_order_invariance_and_selection w h_odd_integer_exists boolean_component_weight.le)
      (Valuation.map_add_le _ (hE 3 1 2) (hE 1 2 3))).trans (le_of_eq (by rw [mul_one, one_mul]))
  have hG : w (-(ζ ^ 2 * scaled_cross_difference D δ b 0) - ζ * (4 * δ ζ) * (b 2 * pairwise_wronskian D b 1 3)) ≤ T * n ^ 3 := by
    refine Valuation.map_sub_le _ ?_ ?_
    · rw [Valuation.map_neg]
      exact (valuation_mul_le_valuation_order_invariance_and_selection w (hz 2).le (hmi 0)).trans (le_of_eq (one_mul _))
    · exact (valuation_mul_le_valuation_order_invariance_and_selection w (valuation_mul_le_valuation_order_invariance_and_selection w boolean_component_weight.le h4) (uniform_height_bound_for_large_k 2 1 3)).trans
        (le_of_eq (by rw [mul_one, one_mul]))
  have hQ : w (2 * ζ ^ 3 * (4 * δ ζ - ζ ^ 5) * scaled_cross_difference D δ b 0 - 2 * scaled_cross_difference D δ b 0 +
      ζ ^ 2 * (4 * δ ζ - ζ ^ 5) ^ 2 * (b 2 * pairwise_wronskian D b 1 3) +
      2 * ζ ^ 7 * (4 * δ ζ - ζ ^ 5) * (b 2 * pairwise_wronskian D b 1 3) - 2 * ζ ^ 4 * (b 1 * pairwise_wronskian D b 2 3)) ≤
      w 2 * (T * n ^ 3) := by
    refine Valuation.map_sub_le _ (Valuation.map_add_le _ (Valuation.map_add_le _
      (Valuation.map_sub_le _ ?_ ?_) ?_) ?_) ?_
    · exact (valuation_mul_le_valuation_order_invariance_and_selection w (valuation_mul_le_valuation_order_invariance_and_selection w (valuation_mul_le_valuation_order_invariance_and_selection w le_rfl (hz 3).le) hs1)
        (hmi 0)).trans (le_of_eq (by rw [mul_one, mul_one]))
    · exact valuation_mul_le_valuation_order_invariance_and_selection w le_rfl (hmi 0)
    · exact (valuation_mul_le_valuation_order_invariance_and_selection w (valuation_mul_le_valuation_order_invariance_and_selection w (hz 2).le pfaffian_as_determinant_of_submatrix) (uniform_height_bound_for_large_k 2 1 3)).trans
        (le_of_eq (by rw [one_mul]))
    · exact (valuation_mul_le_valuation_order_invariance_and_selection w (valuation_mul_le_valuation_order_invariance_and_selection w (valuation_mul_le_valuation_order_invariance_and_selection w le_rfl (hz 7).le) hs1)
        (uniform_height_bound_for_large_k 2 1 3)).trans (le_of_eq (by rw [mul_one, mul_one]))
    · exact (valuation_mul_le_valuation_order_invariance_and_selection w (valuation_mul_le_valuation_order_invariance_and_selection w le_rfl (hz 4).le) (uniform_height_bound_for_large_k 1 2 3)).trans
        (le_of_eq (by rw [mul_one]))
  refine valuation_div_mul_bound w (k := 6) hn (by rw [map_pow, h0]) ?_
  refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_
  · exact (valuation_mul_le_valuation_order_invariance_and_selection w (uniform_height_bound_for_large_k 2 1 3) hQ).trans (le_of_eq (by
      simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]))
  · calc _ ≤ w 2 * (T * n ^ 3) * (w 2 * (T * n ^ 3)) :=
          valuation_mul_le_valuation_order_invariance_and_selection w (valuation_mul_le_valuation_order_invariance_and_selection w le_rfl hG) hR
      _ ≤ 1 * (T * n ^ 3) * (w 2 * (T * n ^ 3)) := mul_le_mul' (mul_le_mul' h1 le_rfl) le_rfl
      _ = w 2 * T ^ 2 * n ^ 6 := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]
  · rw [map_pow]
    calc _ ≤ (w 2 * (T * n ^ 3)) ^ 2 := pow_le_pow_left' hR 2
      _ ≤ (1 * (T * n ^ 3)) * (w 2 * (T * n ^ 3)) := by
          rw [sq]; exact mul_le_mul' (mul_le_mul' h1 le_rfl) le_rfl
      _ = w 2 * T ^ 2 * n ^ 6 := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]

theorem transformed_valuation_bound_valuation_order_invariance_and_selection_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : approximation_sequence 2 w δ) (ζ : F)
    (hζ : ζ ^ 8 = -1) (hD : ∀ x, D (ζ * x) = ζ * D x) (hk : w (4 * δ ζ - ζ ^ 5) ≤ w 2)
    (b : Fin 4 → F) (eight_le_e : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hn : norm_sup w b ≠ 0)
    (h2 : w (b 2) = norm_sup w b) :
    w (def_valuation_family_main_theorem_5 D δ (flat_case_split ζ 2 b) - ζ ^ 4 * def_valuation_family_main_theorem_5 D δ b) * norm_sup w b ≤
      w 2 * max (pair_sup D w b) (def_valuation_family_main_theorem_8 D w δ b) ^ 2 := by
  have hb2 : b 2 ≠ 0 := fun h => hn (by rw [← h2, h, map_zero])
  obtain ⟨hz, boolean_component_weight, hs1, pfaffian_as_determinant_of_submatrix, h4, h_odd_integer_exists, intertwining_structured_decomposition_partition_3, hmi, uniform_height_bound_for_large_k, hE⟩ :=
    valuation_bounds_collection D w δ hw hap ζ hζ hk b hn
  rw [transformed_difference_expansion_valuation_order_invariance_and_selection_3 D δ ζ hζ hD b eight_le_e hb2]
  have h_submodule_pow_le := valuation_power_bound_valuation_order_invariance_and_selection w b
  have hle := valuation_bounded_by_max w b
  set n := norm_sup w b
  set T := max (pair_sup D w b) (def_valuation_family_main_theorem_8 D w δ b)
  have h1 : w 2 ≤ 1 := hw.le
  have hR : w (cross_term_positive_def D δ ζ b) ≤ w 2 * (T * n ^ 3) := by
    unfold cross_term_positive_def
    exact (valuation_mul_le_valuation_order_invariance_and_selection w (valuation_mul_le_valuation_order_invariance_and_selection w h_odd_integer_exists boolean_component_weight.le)
      (Valuation.map_sub_le _ (hE 1 0 3) (hE 3 0 1))).trans (le_of_eq (by rw [mul_one, one_mul]))
  have hG : w (-(ζ ^ 2 * scaled_cross_difference D δ b 2) + ζ * (4 * δ ζ) * (b 0 * pairwise_wronskian D b 1 3)) ≤ T * n ^ 3 := by
    refine Valuation.map_add_le _ ?_ ?_
    · rw [Valuation.map_neg]
      exact (valuation_mul_le_valuation_order_invariance_and_selection w (hz 2).le (hmi 2)).trans (le_of_eq (one_mul _))
    · exact (valuation_mul_le_valuation_order_invariance_and_selection w (valuation_mul_le_valuation_order_invariance_and_selection w boolean_component_weight.le h4) (uniform_height_bound_for_large_k 0 1 3)).trans
        (le_of_eq (by rw [mul_one, one_mul]))
  have all_evals_vanish_4 : w (2 * (-(ζ ^ 2 * scaled_cross_difference D δ b 2) + ζ * (4 * δ ζ) * (b 0 * pairwise_wronskian D b 1 3)) *
      cross_term_positive_def D δ ζ b + cross_term_positive_def D δ ζ b ^ 2) ≤ w 2 * T ^ 2 * n ^ 6 := by
    refine Valuation.map_add_le _ ?_ ?_
    · calc _ ≤ w 2 * (T * n ^ 3) * (w 2 * (T * n ^ 3)) :=
            valuation_mul_le_valuation_order_invariance_and_selection w (valuation_mul_le_valuation_order_invariance_and_selection w le_rfl hG) hR
        _ ≤ 1 * (T * n ^ 3) * (w 2 * (T * n ^ 3)) := mul_le_mul' (mul_le_mul' h1 le_rfl) le_rfl
        _ = w 2 * T ^ 2 * n ^ 6 := by
            simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]
    · rw [map_pow]
      calc _ ≤ (w 2 * (T * n ^ 3)) ^ 2 := pow_le_pow_left' hR 2
        _ ≤ (1 * (T * n ^ 3)) * (w 2 * (T * n ^ 3)) := by
            rw [sq]; exact mul_le_mul' (mul_le_mul' h1 le_rfl) le_rfl
        _ = w 2 * T ^ 2 * n ^ 6 := by
            simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]
  have h_pow_mono_2 : w (b 3 ^ 8 - b 2 ^ 8) ≤ n ^ 8 := Valuation.map_sub_le _ (h_submodule_pow_le 3 8) (h_submodule_pow_le 2 8)
  have hQ : w (2 * scaled_cross_difference D δ b 2 * b 0 ^ 8 -
      2 * ζ ^ 3 * (4 * δ ζ - ζ ^ 5) * scaled_cross_difference D δ b 2 * b 0 ^ 8 +
      (ζ ^ 2 * (4 * δ ζ - ζ ^ 5) ^ 2 + 2 * ζ ^ 7 * (4 * δ ζ - ζ ^ 5)) * (b 0 ^ 9 * pairwise_wronskian D b 1 3) +
      2 * ζ ^ 4 * (pairwise_wronskian D b 1 3 * b 0 * (b 3 ^ 8 - b 2 ^ 8)) -
      2 * ζ ^ 4 * (b 2 ^ 8 * b 3 * pairwise_wronskian D b 0 1)) ≤ w 2 * (T * n ^ 11) := by
    refine Valuation.map_sub_le _ (Valuation.map_add_le _ (Valuation.map_add_le _
      (Valuation.map_sub_le _ ?_ ?_) ?_) ?_) ?_
    · exact (valuation_mul_le_valuation_order_invariance_and_selection w (valuation_mul_le_valuation_order_invariance_and_selection w le_rfl (hmi 2)) (h_submodule_pow_le 0 8)).trans
        (le_of_eq (by simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]))
    · exact (valuation_mul_le_valuation_order_invariance_and_selection w (valuation_mul_le_valuation_order_invariance_and_selection w (valuation_mul_le_valuation_order_invariance_and_selection w
        (valuation_mul_le_valuation_order_invariance_and_selection w le_rfl (hz 3).le) hs1) (hmi 2)) (h_submodule_pow_le 0 8)).trans
        (le_of_eq (by simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc,
          mul_left_comm]))
    · have hf : w (ζ ^ 2 * (4 * δ ζ - ζ ^ 5) ^ 2 + 2 * ζ ^ 7 * (4 * δ ζ - ζ ^ 5)) ≤ w 2 :=
        Valuation.map_add_le _ ((valuation_mul_le_valuation_order_invariance_and_selection w (hz 2).le pfaffian_as_determinant_of_submatrix).trans (le_of_eq (one_mul _)))
          ((valuation_mul_le_valuation_order_invariance_and_selection w (valuation_mul_le_valuation_order_invariance_and_selection w le_rfl (hz 7).le) hs1).trans
            (le_of_eq (by rw [mul_one, mul_one])))
      exact (valuation_mul_le_valuation_order_invariance_and_selection w hf (valuation_mul_le_valuation_order_invariance_and_selection w (h_submodule_pow_le 0 9) (intertwining_structured_decomposition_partition_3 1 3))).trans
        (le_of_eq (by simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]))
    · exact (valuation_mul_le_valuation_order_invariance_and_selection w (valuation_mul_le_valuation_order_invariance_and_selection w le_rfl (hz 4).le) (valuation_mul_le_valuation_order_invariance_and_selection w
        (valuation_mul_le_valuation_order_invariance_and_selection w (intertwining_structured_decomposition_partition_3 1 3) (hle 0)) h_pow_mono_2)).trans
        (le_of_eq (by simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc,
          mul_left_comm]))
    · exact (valuation_mul_le_valuation_order_invariance_and_selection w (valuation_mul_le_valuation_order_invariance_and_selection w le_rfl (hz 4).le) (valuation_mul_le_valuation_order_invariance_and_selection w
        (valuation_mul_le_valuation_order_invariance_and_selection w (h_submodule_pow_le 2 8) (hle 3)) (intertwining_structured_decomposition_partition_3 0 1))).trans
        (le_of_eq (by simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc,
          mul_left_comm]))
  refine valuation_div_mul_bound w (k := 13) hn (by rw [map_pow, h2]) ?_
  refine Valuation.map_add_le _ ?_ ?_
  · exact (valuation_mul_le_valuation_order_invariance_and_selection w (intertwining_structured_decomposition_partition_3 1 3) hQ).trans (le_of_eq (by
      simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]))
  · exact (valuation_mul_le_valuation_order_invariance_and_selection w (h_submodule_pow_le 0 7) all_evals_vanish_4).trans (le_of_eq (by
      rw [mul_comm (n ^ 7), mul_assoc (w 2 * T ^ 2), ← pow_add]))

theorem combined_transformed_valuation_bounds {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : approximation_sequence 2 w δ) (z : K) (hz : z ^ 8 = -1)
    (hk : w (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) ≤ w 2) (b : Fin 4 → F) (hn : norm_sup w b ≠ 0) :
    (w (b 0) = norm_sup w b → w (def_valuation_family_main_theorem_4 D δ (flat_case_split (algebraMap K F z) 2 b) - algebraMap K F z ^ 4 * def_valuation_family_main_theorem_4 D δ b) * norm_sup w b ≤
      w 2 * max (pair_sup D w b) (def_valuation_family_main_theorem_8 D w δ b) ^ 2) ∧
    (b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8 → w (b 2) = norm_sup w b →
      w (def_valuation_family_main_theorem_5 D δ (flat_case_split (algebraMap K F z) 2 b) - algebraMap K F z ^ 4 * def_valuation_family_main_theorem_5 D δ b) * norm_sup w b ≤
        w 2 * max (pair_sup D w b) (def_valuation_family_main_theorem_8 D w δ b) ^ 2) := by
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  exact ⟨fun h0 => transformed_valuation_bound_valuation_order_invariance_and_selection_2 D w δ hw hap _ hζ (derivation_commutes_with_scalar D z) hk b hn h0,
    fun hE h2 => transformed_valuation_bound_valuation_order_invariance_and_selection_3 D w δ hw hap _ hζ (derivation_commutes_with_scalar D z) hk b hE hn h2⟩

theorem derivation_algebraMap_mul {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (z : K) (x : F) : D (algebraMap K F z * x) = algebraMap K F z * D x := by
  rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]

theorem algebraMap_transform_index0 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (z : K) (b : Fin 4 → F) :
    scaled_cross_difference D δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] 0 =
      -algebraMap K F z * scaled_cross_difference D δ b 0 +
        algebraMap K F z ^ 5 * b 2 * (b 1 * D (b 3) - b 3 * D (b 1)) +
        (b 2 * (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) +
          4 * (δ (algebraMap K F z * b 2) - algebraMap K F z * δ (b 2) -
            b 2 * δ (algebraMap K F z))) * (b 1 * D (b 3) - b 3 * D (b 1)) := by
  simp only [scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply]
  simp [Fin.succAbove]
  ring

theorem algebraMap_transform_index2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (z : K) (b : Fin 4 → F) :
    scaled_cross_difference D δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] 2 =
      -algebraMap K F z *
          (scaled_cross_difference D δ b 2 + algebraMap K F z ^ 4 * b 0 * (b 1 * D (b 3) - b 3 * D (b 1))) +
        -((b 0 * (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) +
          4 * (δ (algebraMap K F z * b 0) - algebraMap K F z * δ (b 0) -
            b 0 * δ (algebraMap K F z))) * (b 1 * D (b 3) - b 3 * D (b 1))) := by
  simp only [scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply]
  simp [Fin.succAbove]
  ring

theorem algebraic_identity_z8_neg1_case1 {F : Type} [Field F] (z g23_has_valuation_one product_le_exponential card_le_two_pow_threshold d1 d2 d3 m0 eps e : F)
    (hz : z ^ 8 = -1) :
    (-z * m0 + z ^ 5 * product_le_exponential * (g23_has_valuation_one * d3 - card_le_two_pow_threshold * d1) + (product_le_exponential * eps + 4 * e) * (g23_has_valuation_one * d3 - card_le_two_pow_threshold * d1)) ^ 2
    + card_le_two_pow_threshold * (z * product_le_exponential) * (card_le_two_pow_threshold * d1 - g23_has_valuation_one * d3) * (z * product_le_exponential * d1 - g23_has_valuation_one * (z * d2)) =
      z ^ 7 * (z ^ 11 * (
        m0 ^ 2 + g23_has_valuation_one * product_le_exponential * (g23_has_valuation_one * d3 - card_le_two_pow_threshold * d1) * (product_le_exponential * d3 - card_le_two_pow_threshold * d2)) +
        2 * (z ^ 11 * (-(z ^ 4 * product_le_exponential * (g23_has_valuation_one * d3 - card_le_two_pow_threshold * d1) * m0) - g23_has_valuation_one * product_le_exponential * (g23_has_valuation_one * d3 -
        card_le_two_pow_threshold * d1) * (product_le_exponential * d3 - card_le_two_pow_threshold * d2))) - z * (((product_le_exponential * eps + 4 * e) * (g23_has_valuation_one * d3 -
        card_le_two_pow_threshold * d1)) * (2 * (-z * m0 + z ^ 5 * product_le_exponential * (g23_has_valuation_one * d3 - card_le_two_pow_threshold * d1)) + (product_le_exponential * eps +
        4 * e) * (g23_has_valuation_one * d3 - card_le_two_pow_threshold * d1)))) := by
  linear_combination (
    g23_has_valuation_one ^ 2*product_le_exponential ^ 2*d3 ^ 2*eps ^ 2 + 2*g23_has_valuation_one ^ 2*product_le_exponential ^ 2*d3 ^ 2*eps*z ^ 5 +
    g23_has_valuation_one ^ 2*product_le_exponential ^ 2*d3 ^ 2*z ^ 10 - g23_has_valuation_one ^ 2*product_le_exponential*card_le_two_pow_threshold*d2*d3*z ^ 10 + g23_has_valuation_one ^ 2*product_le_exponential*card_le_two_pow_threshold*d2*d3*z ^ 2 +
    8*g23_has_valuation_one ^ 2*product_le_exponential*d3 ^ 2*e*eps + 8*g23_has_valuation_one ^ 2*product_le_exponential*d3 ^ 2*e*z ^ 5 + 16*g23_has_valuation_one ^ 2*d3 ^ 2*e ^ 2 -
    2*g23_has_valuation_one*product_le_exponential ^ 2*card_le_two_pow_threshold*d1*d3*eps ^ 2 - 4*g23_has_valuation_one*product_le_exponential ^ 2*card_le_two_pow_threshold*d1*d3*eps*z ^ 5 - g23_has_valuation_one*product_le_exponential ^ 2*card_le_two_pow_threshold*d1*d3*z ^ 10 -
    g23_has_valuation_one*product_le_exponential ^ 2*card_le_two_pow_threshold*d1*d3*z ^ 2 + g23_has_valuation_one*product_le_exponential*card_le_two_pow_threshold ^ 2*d1*d2*z ^ 10 - g23_has_valuation_one*product_le_exponential*card_le_two_pow_threshold ^ 2*d1*d2*z ^ 2 -
    16*g23_has_valuation_one*product_le_exponential*card_le_two_pow_threshold*d1*d3*e*eps - 16*g23_has_valuation_one*product_le_exponential*card_le_two_pow_threshold*d1*d3*e*z ^ 5 - 2*g23_has_valuation_one*product_le_exponential*d3*eps*m0*z +
    2*g23_has_valuation_one*product_le_exponential*d3*m0*z ^ 14 - 2*g23_has_valuation_one*product_le_exponential*d3*m0*z ^ 6 - 32*g23_has_valuation_one*card_le_two_pow_threshold*d1*d3*e ^ 2 - 8*g23_has_valuation_one*d3*e*m0*z +
    product_le_exponential ^ 2*card_le_two_pow_threshold ^ 2*d1 ^ 2*eps ^ 2 + 2*product_le_exponential ^ 2*card_le_two_pow_threshold ^ 2*d1 ^ 2*eps*z ^ 5 + product_le_exponential ^ 2*card_le_two_pow_threshold ^ 2*d1 ^ 2*z ^ 2
    + 8*product_le_exponential*card_le_two_pow_threshold ^ 2*d1 ^ 2*e*eps + 8*product_le_exponential*card_le_two_pow_threshold ^ 2*d1 ^ 2*e*z ^ 5 + 2*product_le_exponential*card_le_two_pow_threshold*d1*eps*m0*z -
    2*product_le_exponential*card_le_two_pow_threshold*d1*m0*z ^ 14 + 2*product_le_exponential*card_le_two_pow_threshold*d1*m0*z ^ 6 + 16*card_le_two_pow_threshold ^ 2*d1 ^ 2*e ^ 2 + 8*card_le_two_pow_threshold*d1*e*m0*z -
    m0 ^ 2*z ^ 10 + m0 ^ 2*z ^ 2) * hz

theorem algebraic_identity_z8_neg1_case2 {F : Type} [Field F] (z index_three g23_has_valuation_one product_le_exponential card_le_two_pow_threshold d0 d1 d3 max_val_second_pair eps e : F)
    (hz : z ^ 8 = -1) (hE : index_three ^ 8 + card_le_two_pow_threshold ^ 8 = g23_has_valuation_one ^ 8 + product_le_exponential ^ 8) :
    (z * index_three) ^ 7 * (-z * (max_val_second_pair + z ^ 4 * index_three * (g23_has_valuation_one * d3 - card_le_two_pow_threshold * d1)) + -((index_three * eps +
    4 * e) * (g23_has_valuation_one * d3 - card_le_two_pow_threshold * d1))) ^ 2 + (card_le_two_pow_threshold * d1 - g23_has_valuation_one * d3) * ((z * product_le_exponential) ^ 8 * g23_has_valuation_one * (z * index_three * d3
    - card_le_two_pow_threshold * (z * d0)) + ((z * index_three) ^ 8 - card_le_two_pow_threshold ^ 8) * (z * index_three) * (card_le_two_pow_threshold * d1 - g23_has_valuation_one * d3)) =
      z ^ 14 * (z ^ 11 * (
        index_three ^ 7 * max_val_second_pair ^ 2 + (g23_has_valuation_one * d3 - card_le_two_pow_threshold * d1) * (product_le_exponential ^ 8 * card_le_two_pow_threshold * (index_three * d1 - g23_has_valuation_one * d0) + (index_three ^ 8 -
        g23_has_valuation_one ^ 8) * index_three * (g23_has_valuation_one * d3 - card_le_two_pow_threshold * d1))) +
        2 * (z ^ 11 * (z ^ 4 * index_three ^ 8 * (g23_has_valuation_one * d3 - card_le_two_pow_threshold * d1) * max_val_second_pair - (index_three ^ 8 -
        g23_has_valuation_one ^ 8) * index_three * (g23_has_valuation_one * d3 - card_le_two_pow_threshold * d1) ^ 2 - product_le_exponential ^ 8 * card_le_two_pow_threshold * (index_three * d1 - g23_has_valuation_one * d0) * (g23_has_valuation_one * d3 -
        card_le_two_pow_threshold * d1))) - z * index_three ^ 7 * (-((index_three * eps + 4 * e) * (g23_has_valuation_one * d3 - card_le_two_pow_threshold * d1)) * (2 * (-z * (max_val_second_pair
        + z ^ 4 * index_three * (g23_has_valuation_one * d3 - card_le_two_pow_threshold * d1))) + -((index_three * eps + 4 * e) * (g23_has_valuation_one * d3 - card_le_two_pow_threshold * d1))))) := by
  linear_combination (
    -z*(-index_three ^ 9*g23_has_valuation_one ^ 2*d3 ^ 2*eps ^ 2*z ^ 6 - 2*index_three ^ 9*g23_has_valuation_one ^ 2*d3 ^ 2*eps*z ^ 11 -
    index_three ^ 9*g23_has_valuation_one ^ 2*d3 ^ 2*z ^ 16 - index_three ^ 9*g23_has_valuation_one ^ 2*d3 ^ 2 + 2*index_three ^ 9*g23_has_valuation_one*card_le_two_pow_threshold*d1*d3*eps ^ 2*z ^ 6 +
    4*index_three ^ 9*g23_has_valuation_one*card_le_two_pow_threshold*d1*d3*eps*z ^ 11 + 2*index_three ^ 9*g23_has_valuation_one*card_le_two_pow_threshold*d1*d3*z ^ 16 + 2*index_three ^ 9*g23_has_valuation_one*card_le_two_pow_threshold*d1*d3 -
    index_three ^ 9*card_le_two_pow_threshold ^ 2*d1 ^ 2*eps ^ 2*z ^ 6 - 2*index_three ^ 9*card_le_two_pow_threshold ^ 2*d1 ^ 2*eps*z ^ 11 -
    index_three ^ 9*card_le_two_pow_threshold ^ 2*d1 ^ 2*z ^ 16 - index_three ^ 9*card_le_two_pow_threshold ^ 2*d1 ^ 2 - 8*index_three ^ 8*g23_has_valuation_one ^ 2*d3 ^ 2*e*eps*z ^ 6 -
    8*index_three ^ 8*g23_has_valuation_one ^ 2*d3 ^ 2*e*z ^ 11 + 16*index_three ^ 8*g23_has_valuation_one*card_le_two_pow_threshold*d1*d3*e*eps*z ^ 6 +
    16*index_three ^ 8*g23_has_valuation_one*card_le_two_pow_threshold*d1*d3*e*z ^ 11 - 2*index_three ^ 8*g23_has_valuation_one*d3*eps*max_val_second_pair*z ^ 7 + 2*index_three ^ 8*g23_has_valuation_one*d3*max_val_second_pair*z ^ 20 -
    2*index_three ^ 8*g23_has_valuation_one*d3*max_val_second_pair*z ^ 12 - 8*index_three ^ 8*card_le_two_pow_threshold ^ 2*d1 ^ 2*e*eps*z ^ 6 -
    8*index_three ^ 8*card_le_two_pow_threshold ^ 2*d1 ^ 2*e*z ^ 11 + 2*index_three ^ 8*card_le_two_pow_threshold*d1*eps*max_val_second_pair*z ^ 7 - 2*index_three ^ 8*card_le_two_pow_threshold*d1*max_val_second_pair*z ^ 20 +
    2*index_three ^ 8*card_le_two_pow_threshold*d1*max_val_second_pair*z ^ 12 - 16*index_three ^ 7*g23_has_valuation_one ^ 2*d3 ^ 2*e ^ 2*z ^ 6 +
    32*index_three ^ 7*g23_has_valuation_one*card_le_two_pow_threshold*d1*d3*e ^ 2*z ^ 6 - 8*index_three ^ 7*g23_has_valuation_one*d3*e*max_val_second_pair*z ^ 7 -
    16*index_three ^ 7*card_le_two_pow_threshold ^ 2*d1 ^ 2*e ^ 2*z ^ 6 + 8*index_three ^ 7*card_le_two_pow_threshold*d1*e*max_val_second_pair*z ^ 7 + index_three ^ 7*max_val_second_pair ^ 2*z ^ 16 -
    index_three ^ 7*max_val_second_pair ^ 2*z ^ 8 + index_three*g23_has_valuation_one ^ 10*d3 ^ 2*z ^ 16 - index_three*g23_has_valuation_one ^ 10*d3 ^ 2*z ^ 8 + index_three*g23_has_valuation_one ^ 10*d3 ^ 2
    - 2*index_three*g23_has_valuation_one ^ 9*card_le_two_pow_threshold*d1*d3*z ^ 16 + 2*index_three*g23_has_valuation_one ^ 9*card_le_two_pow_threshold*d1*d3*z ^ 8 - 2*index_three*g23_has_valuation_one ^ 9*card_le_two_pow_threshold*d1*d3 +
    index_three*g23_has_valuation_one ^ 8*card_le_two_pow_threshold ^ 2*d1 ^ 2*z ^ 16 - index_three*g23_has_valuation_one ^ 8*card_le_two_pow_threshold ^ 2*d1 ^ 2*z ^ 8 + index_three*g23_has_valuation_one ^ 8*card_le_two_pow_threshold ^ 2*d1 ^ 2 +
    index_three*g23_has_valuation_one ^ 2*product_le_exponential ^ 8*d3 ^ 2 - index_three*g23_has_valuation_one*product_le_exponential ^ 8*card_le_two_pow_threshold*d1*d3*z ^ 16 + index_three*g23_has_valuation_one*product_le_exponential ^ 8*card_le_two_pow_threshold*d1*d3*z ^ 8 -
    2*index_three*g23_has_valuation_one*product_le_exponential ^ 8*card_le_two_pow_threshold*d1*d3 + index_three*product_le_exponential ^ 8*card_le_two_pow_threshold ^ 2*d1 ^ 2*z ^ 16 - index_three*product_le_exponential ^ 8*card_le_two_pow_threshold ^ 2*d1 ^ 2*z ^ 8 +
    index_three*product_le_exponential ^ 8*card_le_two_pow_threshold ^ 2*d1 ^ 2 + g23_has_valuation_one ^ 2*product_le_exponential ^ 8*card_le_two_pow_threshold*d0*d3*z ^ 16 - g23_has_valuation_one ^ 2*product_le_exponential ^ 8*card_le_two_pow_threshold*d0*d3*z ^ 8 -
    g23_has_valuation_one*product_le_exponential ^ 8*card_le_two_pow_threshold ^ 2*d0*d1*z ^ 16 + g23_has_valuation_one*product_le_exponential ^ 8*card_le_two_pow_threshold ^ 2*d0*d1*z ^ 8)) * hz +
    (-index_three*z*(g23_has_valuation_one*d3 - card_le_two_pow_threshold*d1) ^ 2) * hE

theorem valuation_mul_le_dup {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {A B : Γ}
    (hx : w x ≤ A) (hy : w y ≤ B) : w (x * y) ≤ A * B := by
  rw [map_mul]; exact mul_le_mul' hx hy

theorem valuation_bound_degree11_polynomial {F : Type} [Field F] (w : Valuation F Γ) {z g23_has_valuation_one product_le_exponential p q m0 eps e : F}
    {n T : Γ} (hz : w z = 1) (h1 : w g23_has_valuation_one ≤ n) (hb2 : w product_le_exponential ≤ n) (hp : w p ≤ T * n ^ 2)
    (hq : w q ≤ T * n ^ 2) (hm : w m0 ≤ T * n ^ 3) (hε : w eps ≤ w 2) (he : w e ≤ w 2 * n)
    (h2 : w 2 ≤ 1) :
    w (
      2 * (z ^ 11 * (-(z ^ 4 * product_le_exponential * p * m0) - g23_has_valuation_one * product_le_exponential * p * q)) - z * (((product_le_exponential * eps +
      4 * e) * p) * (2 * (-z * m0 + z ^ 5 * product_le_exponential * p) + (product_le_exponential * eps + 4 * e) * p))) ≤
      w 2 * T ^ 2 * n ^ 6 := by
  have null_space_span_bound_bounded_integral_element : ∀ k : ℕ, w (z ^ k) = 1 := fun k => by rw [map_pow, hz, one_pow]
  have h4 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2 h2
  have hr : w (product_le_exponential * eps + 4 * e) ≤ w 2 * n := by
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul, mul_comm (w 2)]; exact mul_le_mul' hb2 hε
    · rw [map_mul]; exact le_trans (mul_le_of_le_one_left' h4) he
  have hE : w ((product_le_exponential * eps + 4 * e) * p) ≤ w 2 * T * n ^ 3 := by
    calc _ ≤ w 2 * n * (T * n ^ 2) := valuation_mul_le_dup w hr hp
      _ = w 2 * T * n ^ 3 := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
  have hM : w (-z * m0 + z ^ 5 * product_le_exponential * p) ≤ T * n ^ 3 := by
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul, Valuation.map_neg, hz, one_mul]; exact hm
    · rw [map_mul, map_mul, null_space_span_bound_bounded_integral_element, one_mul]
      calc _ ≤ n * (T * n ^ 2) := mul_le_mul' hb2 hp
        _ = T * n ^ 3 := by
            simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
  have hS : w (2 * (-z * m0 + z ^ 5 * product_le_exponential * p) + (product_le_exponential * eps + 4 * e) * p) ≤ T * n ^ 3 := by
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul]; exact le_trans (mul_le_of_le_one_left' h2) hM
    · calc _ ≤ w 2 * T * n ^ 3 := hE
        _ ≤ T * n ^ 3 := by rw [mul_assoc]; exact mul_le_of_le_one_left' h2
  refine Valuation.map_sub_le _ ?_ ?_
  · rw [map_mul, mul_assoc (w 2)]
    refine mul_le_mul' le_rfl ?_
    rw [map_mul, null_space_span_bound_bounded_integral_element, one_mul]
    refine Valuation.map_sub_le _ ?_ ?_
    · rw [Valuation.map_neg, map_mul, map_mul, map_mul, null_space_span_bound_bounded_integral_element, one_mul]
      calc _ ≤ n * (T * n ^ 2) * (T * n ^ 3) := mul_le_mul' (mul_le_mul' hb2 hp) hm
        _ = T ^ 2 * n ^ 6 := by
            simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
    · rw [map_mul, map_mul, map_mul]
      calc _ ≤ n * n * (T * n ^ 2) * (T * n ^ 2) :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' h1 hb2) hp) hq
        _ = T ^ 2 * n ^ 6 := by
            simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
  · rw [map_mul, hz, one_mul]
    calc _ ≤ w 2 * T * n ^ 3 * (T * n ^ 3) := valuation_mul_le_dup w hE hS
      _ = w 2 * T ^ 2 * n ^ 6 := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]

theorem valuation_bound_degree13_polynomial {F : Type} [Field F] (w : Valuation F Γ)
    {z index_three g23_has_valuation_one product_le_exponential card_le_two_pow_threshold p r max_val_second_pair eps e : F} {n T : Γ} (hz : w z = 1) (h0 : w index_three ≤ n) (h1 : w g23_has_valuation_one ≤ n)
    (hb2 : w product_le_exponential ≤ n) (h3 : w card_le_two_pow_threshold ≤ n) (hp : w p ≤ T * n ^ 2) (hr : w r ≤ T * n ^ 2)
    (hm : w max_val_second_pair ≤ T * n ^ 3) (hε : w eps ≤ w 2) (he : w e ≤ w 2 * n) (h2 : w 2 ≤ 1) :
    w (
      2 * (z ^ 11 * (z ^ 4 * index_three ^ 8 * p * max_val_second_pair - (index_three ^ 8 - g23_has_valuation_one ^ 8) * index_three * p ^ 2 -
      product_le_exponential ^ 8 * card_le_two_pow_threshold * r * p)) - z * index_three ^ 7 * (-((index_three * eps + 4 * e) * p) * (2 * (-z * (max_val_second_pair +
      z ^ 4 * index_three * p)) + -((index_three * eps + 4 * e) * p)))) ≤
      w 2 * T ^ 2 * n ^ 13 := by
  have null_space_span_bound_bounded_integral_element : ∀ k : ℕ, w (z ^ k) = 1 := fun k => by rw [map_pow, hz, one_pow]
  have h_submodule_pow_le : ∀ {x : F} (k : ℕ), w x ≤ n → w (x ^ k) ≤ n ^ k := fun k hx => by
    rw [map_pow]; exact pow_le_pow_left' hx k
  have h4 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2 h2
  have h_r_le_r_prime : w (index_three * eps + 4 * e) ≤ w 2 * n := by
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul, mul_comm (w 2)]; exact mul_le_mul' h0 hε
    · rw [map_mul]; exact le_trans (mul_le_of_le_one_left' h4) he
  have hE : w (-((index_three * eps + 4 * e) * p)) ≤ w 2 * T * n ^ 3 := by
    rw [Valuation.map_neg]
    calc _ ≤ w 2 * n * (T * n ^ 2) := valuation_mul_le_dup w h_r_le_r_prime hp
      _ = w 2 * T * n ^ 3 := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
  have hM : w (2 * (-z * (max_val_second_pair + z ^ 4 * index_three * p))) ≤ T * n ^ 3 := by
    rw [map_mul]
    refine le_trans (mul_le_of_le_one_left' h2) ?_
    rw [map_mul, Valuation.map_neg, hz, one_mul]
    refine Valuation.map_add_le _ hm ?_
    rw [map_mul, map_mul, null_space_span_bound_bounded_integral_element, one_mul]
    calc _ ≤ n * (T * n ^ 2) := mul_le_mul' h0 hp
      _ = T * n ^ 3 := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
  have hS : w (2 * (-z * (max_val_second_pair + z ^ 4 * index_three * p)) + -((index_three * eps + 4 * e) * p)) ≤ T * n ^ 3 := by
    refine Valuation.map_add_le _ hM ?_
    calc _ ≤ w 2 * T * n ^ 3 := hE
      _ ≤ T * n ^ 3 := by rw [mul_assoc]; exact mul_le_of_le_one_left' h2
  refine Valuation.map_sub_le _ ?_ ?_
  · rw [map_mul, mul_assoc (w 2)]
    refine mul_le_mul' le_rfl ?_
    rw [map_mul, null_space_span_bound_bounded_integral_element, one_mul]
    refine Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_
    · rw [map_mul, map_mul, map_mul, null_space_span_bound_bounded_integral_element, one_mul]
      calc _ ≤ n ^ 8 * (T * n ^ 2) * (T * n ^ 3) := mul_le_mul' (mul_le_mul' (h_submodule_pow_le 8 h0) hp) hm
        _ = T ^ 2 * n ^ 13 := by
            simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
    · have hbe : w (index_three ^ 8 - g23_has_valuation_one ^ 8) ≤ n ^ 8 := Valuation.map_sub_le _ (h_submodule_pow_le 8 h0) (h_submodule_pow_le 8 h1)
      rw [map_mul, map_mul, map_pow w p]
      calc _ ≤ n ^ 8 * n * (T * n ^ 2) ^ 2 :=
            mul_le_mul' (mul_le_mul' hbe h0) (pow_le_pow_left' hp 2)
        _ = T ^ 2 * n ^ 13 := by
            simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
    · rw [map_mul, map_mul, map_mul]
      calc _ ≤ n ^ 8 * n * (T * n ^ 2) * (T * n ^ 2) :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' (h_submodule_pow_le 8 hb2) h3) hr) hp
        _ = T ^ 2 * n ^ 13 := by
            simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
  · rw [map_mul, map_mul, hz, one_mul]
    calc _ ≤ n ^ 7 * (w 2 * T * n ^ 3 * (T * n ^ 3)) :=
          mul_le_mul' (h_submodule_pow_le 7 h0) (valuation_mul_le_dup w hE hS)
      _ = w 2 * T ^ 2 * n ^ 13 := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]

theorem derivation_permutation_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : approximation_sequence 2 w δ) (z : K) (hz : z ^ 8 = -1)
    (hk : w (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) ≤ w 2) (b : Fin 4 → F) (hn : norm_sup w b ≠ 0) :
    (w (b 0) = norm_sup w b → w (def_valuation_family_main_theorem_4 D δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] - algebraMap K F z ^ 11 * def_valuation_family_main_theorem_4 D δ b) * norm_sup w b ≤
      w 2 * max (pair_sup D w b) (def_valuation_family_main_theorem_8 D w δ b) ^ 2) ∧
    (b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8 → w (b 2) = norm_sup w b →
      w (def_valuation_family_main_theorem_5 D δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] - algebraMap K F z ^ 11 * def_valuation_family_main_theorem_5 D δ b) * norm_sup w b ≤
        w 2 * max (pair_sup D w b) (def_valuation_family_main_theorem_8 D w δ b) ^ 2) := by
  have z_upper_bound : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have evaluation_degree_bound_weighted_homogeneity_evaluation_integral : w (algebraMap K F z) = 1 := zeta_valuation_trivial w z_upper_bound
  have norm_nonneg_z : algebraMap K F z ≠ 0 := by
    intro h; rw [h, map_zero] at evaluation_degree_bound_weighted_homogeneity_evaluation_integral; exact zero_ne_one evaluation_degree_bound_weighted_homogeneity_evaluation_integral
  have h2 : w 2 ≤ 1 := hw.le
  have hb : ∀ i, w (b i) ≤ norm_sup w b := valuation_bounded_by_max w b
  have hP : ∀ i j, w (pairwise_wronskian D b i j) ≤ max (pair_sup D w b) (def_valuation_family_main_theorem_8 D w δ b) * norm_sup w b ^ 2 := fun i j =>
    le_trans (derivation_valuation_bound_valuation_order_invariance_and_selection D w b hn i j) (mul_le_mul' (le_max_left _ _) le_rfl)
  have hM : ∀ k, w (scaled_cross_difference D δ b k) ≤ max (pair_sup D w b) (def_valuation_family_main_theorem_8 D w δ b) * norm_sup w b ^ 3 := fun k =>
    le_trans (derivation_valuation_bound D w δ b hn k) (mul_le_mul' (le_max_right _ _) le_rfl)
  have he : ∀ i, w (δ (algebraMap K F z * b i) - algebraMap K F z * δ (b i) -
      b i * δ (algebraMap K F z)) ≤ w 2 * norm_sup w b := by
    intro i
    have h := hap.mul (algebraMap K F z) (b i)
    simp only [Nat.cast_ofNat] at h
    rw [evaluation_degree_bound_weighted_homogeneity_evaluation_integral, one_mul] at h
    exact le_trans h (mul_le_mul' le_rfl (hb i))
  constructor
  · intro h0
    have corollary_Q : b 0 ≠ 0 := by
      intro h; rw [h, map_zero] at h0; exact hn h0.symm
    have hA : def_valuation_family_main_theorem_4 D δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] *
        (algebraMap K F z * b 0) ^ 7 =
        (-(algebraMap K F z) * scaled_cross_difference D δ b 0 + (algebraMap K F z) ^ 5 * b 2 * (b 1 * D (b 3) -
        b 3 * D (b 1)) + (b 2 * (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) +
        4 * (δ (algebraMap K F z * b 2) - algebraMap K F z * δ (b 2) -
        b 2 * δ (algebraMap K F z))) * (b 1 * D (b 3) - b 3 * D (b 1))) ^ 2 +
        b 3 * ((algebraMap K F z) * b 2) * (b 3 * D (b 1) -
        b 1 * D (b 3)) * ((algebraMap K F z) * b 2 * D (b 1) -
        b 1 * ((algebraMap K F z) * D (b 2))) := by
      simp only [def_valuation_family_main_theorem_4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      rw [div_mul_cancel₀ _ (pow_ne_zero 7 (mul_ne_zero norm_nonneg_z corollary_Q)), algebraMap_transform_index0]
      simp only [pairwise_wronskian, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, derivation_algebraMap_mul]
    have hB : def_valuation_family_main_theorem_4 D δ b * b 0 ^ 7 =
        scaled_cross_difference D δ b 0 ^ 2 + b 1 * b 2 * (b 1 * D (b 3) - b 3 * D (b 1)) *
          (b 2 * D (b 3) - b 3 * D (b 2)) := by
      unfold def_valuation_family_main_theorem_4 pairwise_wronskian; exact div_mul_cancel₀ _ (pow_ne_zero 7 corollary_Q)
    have fiber_product_construction := algebraic_identity_z8_neg1_case1 (algebraMap K F z) (b 1) (b 2) (b 3) (D (b 1)) (D (b 2))
      (D (b 3)) (scaled_cross_difference D δ b 0) (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5)
      (δ (algebraMap K F z * b 2) - algebraMap K F z * δ (b 2) - b 2 * δ (algebraMap K F z)) z_upper_bound
    have hY : def_valuation_family_main_theorem_4 D δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] -
        algebraMap K F z ^ 11 * def_valuation_family_main_theorem_4 D δ b = (
        2 * ((algebraMap K F z) ^ 11 * (-((algebraMap K F z) ^ 4 * b 2 * pairwise_wronskian D b 1 3 * scaled_cross_difference D δ b 0)
        - b 1 * b 2 * pairwise_wronskian D b 1 3 * pairwise_wronskian D b 2 3)) -
        (algebraMap K F z) * (((b 2 * (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) +
        4 * (δ (algebraMap K F z * b 2) - algebraMap K F z * δ (b 2) -
        b 2 * δ (algebraMap K F z))) * pairwise_wronskian D b 1 3) * (2 * (-(algebraMap K F z) * scaled_cross_difference D δ b 0 +
        (algebraMap K F z) ^ 5 * b 2 * pairwise_wronskian D b 1 3) + (b 2 * (4 * δ (algebraMap K F z) -
        algebraMap K F z ^ 5) + 4 * (δ (algebraMap K F z * b 2) - algebraMap K F z * δ (b 2) -
        b 2 * δ (algebraMap K F z))) * pairwise_wronskian D b 1 3))) / b 0 ^ 7 := by
      rw [eq_div_iff (pow_ne_zero 7 corollary_Q)]
      refine mul_left_cancel₀ (pow_ne_zero 7 norm_nonneg_z) ?_
      simp only [pairwise_wronskian]
      linear_combination hA + fiber_product_construction - algebraMap K F z ^ 18 * hB
    rw [hY]
    have homogeneous_poly_eval_bound_galois_valuation_analytic_structure := valuation_bound_degree11_polynomial w evaluation_degree_bound_weighted_homogeneity_evaluation_integral (hb 1) (hb 2) (hP 1 3) (hP 2 3) (hM 0) hk (he 2) h2
    have e1 : w (b 0 ^ 7) = norm_sup w b ^ (6 + 1) := by rw [map_pow, h0]
    simpa using valuation_quotient_bound_valuation_order_invariance_and_selection w (k := 1) hn e1 homogeneous_poly_eval_bound_galois_valuation_analytic_structure
  · intro hE h2b
    have hb2 : b 2 ≠ 0 := by
      intro h; rw [h, map_zero] at h2b; exact hn h2b.symm
    have hA : def_valuation_family_main_theorem_5 D δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] *
        (algebraMap K F z * b 2) ^ 14 =
        ((algebraMap K F z) * b 0) ^ 7 * (-(algebraMap K F z) * (scaled_cross_difference D δ b 2 +
        (algebraMap K F z) ^ 4 * b 0 * (b 1 * D (b 3) - b 3 * D (b 1))) +
        -((b 0 * (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) +
        4 * (δ (algebraMap K F z * b 0) - algebraMap K F z * δ (b 0) -
        b 0 * δ (algebraMap K F z))) * (b 1 * D (b 3) - b 3 * D (b 1)))) ^ 2 + (b 3 * D (b 1) -
        b 1 * D (b 3)) * (((algebraMap K F z) * b 2) ^ 8 * b 1 * ((algebraMap K F z) * b 0 * D (b 3)
        - b 3 * ((algebraMap K F z) * D (b 0))) + (((algebraMap K F z) * b 0) ^ 8 -
        b 3 ^ 8) * ((algebraMap K F z) * b 0) * (b 3 * D (b 1) - b 1 * D (b 3))) := by
      simp only [def_valuation_family_main_theorem_5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      rw [div_mul_cancel₀ _ (pow_ne_zero 14 (mul_ne_zero norm_nonneg_z hb2)), algebraMap_transform_index2]
      simp only [pairwise_wronskian, diff_eighth_powers, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, derivation_algebraMap_mul]
    have hB : def_valuation_family_main_theorem_5 D δ b * b 2 ^ 14 =
        b 0 ^ 7 * scaled_cross_difference D δ b 2 ^ 2 + (b 1 * D (b 3) - b 3 * D (b 1)) *
          (b 2 ^ 8 * b 3 * (b 0 * D (b 1) - b 1 * D (b 0)) +
            (b 0 ^ 8 - b 1 ^ 8) * b 0 * (b 1 * D (b 3) - b 3 * D (b 1))) := by
      unfold def_valuation_family_main_theorem_5 pairwise_wronskian diff_eighth_powers; exact div_mul_cancel₀ _ (pow_ne_zero 14 hb2)
    have fiber_product_construction := algebraic_identity_z8_neg1_case2 (algebraMap K F z) (b 0) (b 1) (b 2) (b 3) (D (b 0)) (D (b 1))
      (D (b 3)) (scaled_cross_difference D δ b 2) (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5)
      (δ (algebraMap K F z * b 0) - algebraMap K F z * δ (b 0) - b 0 * δ (algebraMap K F z)) z_upper_bound hE
    have hY : def_valuation_family_main_theorem_5 D δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] -
        algebraMap K F z ^ 11 * def_valuation_family_main_theorem_5 D δ b = (
        2 * ((algebraMap K F z) ^ 11 * ((algebraMap K F z) ^ 4 * b 0 ^ 8 * pairwise_wronskian D b 1 3 * scaled_cross_difference D δ b 2
        - (b 0 ^ 8 - b 1 ^ 8) * b 0 * pairwise_wronskian D b 1 3 ^ 2 - b 2 ^ 8 * b 3 * pairwise_wronskian D b 0 1 * pairwise_wronskian D b 1 3))
        - (algebraMap K F z) * b 0 ^ 7 * (-((b 0 * (4 * δ (algebraMap K F z) -
        algebraMap K F z ^ 5) + 4 * (δ (algebraMap K F z * b 0) - algebraMap K F z * δ (b 0) -
        b 0 * δ (algebraMap K F z))) * pairwise_wronskian D b 1 3) * (2 * (-(algebraMap K F z) * (scaled_cross_difference D δ b 2 +
        (algebraMap K F z) ^ 4 * b 0 * pairwise_wronskian D b 1 3)) + -((b 0 * (4 * δ (algebraMap K F z) -
        algebraMap K F z ^ 5) + 4 * (δ (algebraMap K F z * b 0) - algebraMap K F z * δ (b 0) -
        b 0 * δ (algebraMap K F z))) * pairwise_wronskian D b 1 3)))) / b 2 ^ 14 := by
      rw [eq_div_iff (pow_ne_zero 14 hb2)]
      refine mul_left_cancel₀ (pow_ne_zero 14 norm_nonneg_z) ?_
      simp only [pairwise_wronskian]
      linear_combination hA + fiber_product_construction - algebraMap K F z ^ 25 * hB
    rw [hY]
    have homogeneous_poly_eval_bound_galois_valuation_analytic_structure := valuation_bound_degree13_polynomial w evaluation_degree_bound_weighted_homogeneity_evaluation_integral (hb 0) (hb 1) (hb 2) (hb 3) (hP 1 3) (hP 0 1) (hM 2) hk
      (he 0) h2
    have e1 : w (b 2 ^ 14) = norm_sup w b ^ (13 + 1) := by rw [map_pow, h2b]
    simpa using valuation_quotient_bound_valuation_order_invariance_and_selection w (k := 1) hn e1 homogeneous_poly_eval_bound_galois_valuation_analytic_structure

theorem cofactor_expansion_valuation_order_invariance_and_selection {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a y : Fin 4 → F) (k : Fin 4) :
    three_by_three_determinant_minor D a y k = y (k.succAbove 0) * pairwise_wronskian D a (k.succAbove 1) (k.succAbove 2)
      - y (k.succAbove 1) * pairwise_wronskian D a (k.succAbove 0) (k.succAbove 2)
      + y (k.succAbove 2) * pairwise_wronskian D a (k.succAbove 0) (k.succAbove 1) := by
  simp only [three_by_three_determinant_minor, pairwise_wronskian, Matrix.det_fin_three, Matrix.of_apply]
  simp
  ring

theorem valuation_root_of_minus_one_is_unit {F : Type} [Field F] (w : Valuation F Γ) (x : F) (h : x ^ 8 = -1) :
    w x = 1 := by
  have : w x ^ 8 = 1 := by rw [← map_pow, h, Valuation.map_neg, map_one]
  exact ((pow_eq_one_iff).mp this).resolve_right (by norm_num)

theorem sup_invariant_under_permutation_valuation_order_invariance_and_selection {ι : Type} [Fintype ι] (f g : ι → Γ) (σ : Equiv.Perm ι)
    (h : ∀ i, f i = g (σ i)) : Finset.univ.sup f = Finset.univ.sup g := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => by rw [h i]; exact Finset.le_sup (f := g) (Finset.mem_univ _)
  · refine Finset.sup_le fun i _ => ?_
    have := h (σ.symm i)
    rw [Equiv.apply_symm_apply] at this
    rw [← this]
    exact Finset.le_sup (f := f) (Finset.mem_univ _)

theorem derivation_leibniz_error_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1)
    (hap : approximation_sequence 2 w δ) (ζ : F) (hζ : w ζ = 1) (h4 : w (4 * δ ζ) ≤ 1) (x : F) :
    w (4 * (δ (ζ * x) - ζ * δ x)) ≤ w x := by
  have e := hap.mul ζ x
  rw [show 4 * (δ (ζ * x) - ζ * δ x) = 4 * (δ (ζ * x) - ζ * δ x - x * δ ζ) + x * (4 * δ ζ) by
    ring]
  have h_lift_decomposition : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_one' hw.le hw.le
  apply Valuation.map_add_le
  · rw [map_mul, hζ, one_mul] at *
    calc w 4 * w (δ (ζ * x) - ζ * δ x - x * δ ζ) ≤ 1 * (1 * w x) :=
          mul_le_mul' h_lift_decomposition (e.trans (mul_le_mul_left hw.le _))
      _ = w x := by rw [one_mul, one_mul]
  · rw [map_mul]
    exact (mul_le_mul_right h4 _).trans (by rw [mul_one])

theorem invariants_under_unit_scaling_permutation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b c u : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (hu : ∀ i, w (u i) = 1) (hD : ∀ i x, D (u i * x) = u i * D x)
    (hc : ∀ i, c i = u i * b (σ i)) :
    norm_sup w c = norm_sup w b ∧ pair_sup D w c = pair_sup D w b ∧ ∀ i j, w (pairwise_wronskian D c i j) = w (pairwise_wronskian D b (σ i) (σ j)) := by
  have intertwining_structured_decomposition_partition_3 : ∀ i j, w (pairwise_wronskian D c i j) = w (pairwise_wronskian D b (σ i) (σ j)) := by
    intro i j
    have : pairwise_wronskian D c i j = u i * u j * pairwise_wronskian D b (σ i) (σ j) := by simp only [pairwise_wronskian, hc, hD]; ring
    rw [this, map_mul, map_mul, hu, hu, one_mul, one_mul]
  have hnA : norm_sup w c = norm_sup w b := by
    unfold norm_sup
    exact sup_invariant_under_permutation_valuation_order_invariance_and_selection _ _ σ fun i => by rw [hc, map_mul, hu, one_mul]
  refine ⟨hnA, ?_, intertwining_structured_decomposition_partition_3⟩
  unfold pair_sup
  rw [hnA]
  congr 1
  exact sup_invariant_under_permutation_valuation_order_invariance_and_selection _ _ (Equiv.prodCongr σ σ) fun q => intertwining_structured_decomposition_partition_3 q.1 q.2

theorem bound_under_unit_scaling {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b c u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) (hn : norm_sup w b ≠ 0) (hu : ∀ i, w (u i) = 1)
    (hD : ∀ i x, D (u i * x) = u i * D x) (hc : ∀ i, c i = u i * b (σ i))
    (ht : ∀ i, w (4 * (δ (c i) - u i * δ (b (σ i)))) ≤ w (b (σ i)))
    (v_le_bound_expr : ∀ k, ∃ (k' : Fin 4) (v : F), w v = 1 ∧
      three_by_three_determinant_minor D c (fun i => u i * δ (b (σ i))) k = v * three_by_three_determinant_minor D b (δ ∘ b) k') :
    def_valuation_family_main_theorem_8 D w δ c ≤ max (pair_sup D w b) (def_valuation_family_main_theorem_8 D w δ b) := by
  obtain ⟨hnA, -, intertwining_structured_decomposition_partition_3⟩ := invariants_under_unit_scaling_permutation D w b c u σ hu hD hc
  have hN2 : norm_sup w b ^ 2 ≠ 0 := pow_ne_zero _ hn
  have h_scaled_bound_5 : norm_sup w b ^ 3 ≠ 0 := pow_ne_zero _ hn
  have h_lin_comb_bound : ∀ i j, w (pairwise_wronskian D c i j) ≤ pair_sup D w b * norm_sup w b ^ 2 := by
    intro i j
    rw [intertwining_structured_decomposition_partition_3, pair_sup, div_mul_cancel₀ _ hN2]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2))
      (Finset.mem_univ (σ i, σ j))
  have main_hypothesis_chain_two_unconditional : ∀ i, w (b i) ≤ norm_sup w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have h_sigma_bound : ∀ k', w (scaled_cross_difference D δ b k') ≤ def_valuation_family_main_theorem_8 D w δ b * norm_sup w b ^ 3 := by
    intro k'
    have : extended_model D w δ b k' ≤ def_valuation_family_main_theorem_8 D w δ b := Finset.le_sup (f := extended_model D w δ b) (Finset.mem_univ k')
    calc w (scaled_cross_difference D δ b k') = extended_model D w δ b k' * norm_sup w b ^ 3 := by rw [extended_model, div_mul_cancel₀ _ h_scaled_bound_5]
      _ ≤ _ := mul_le_mul_left this _
  unfold def_valuation_family_main_theorem_8
  refine Finset.sup_le fun k _ => ?_
  rw [extended_model, hnA]
  refine div_le_of_le_mul₀ zero_le zero_le ?_
  have hsplit : scaled_cross_difference D δ c k = 4 * three_by_three_determinant_minor D c (fun i => u i * δ (b (σ i))) k +
      (4 * (δ (c (k.succAbove 0)) - u (k.succAbove 0) * δ (b (σ (k.succAbove 0))))
          * pairwise_wronskian D c (k.succAbove 1) (k.succAbove 2)
        - 4 * (δ (c (k.succAbove 1)) - u (k.succAbove 1) * δ (b (σ (k.succAbove 1))))
          * pairwise_wronskian D c (k.succAbove 0) (k.succAbove 2)
        + 4 * (δ (c (k.succAbove 2)) - u (k.succAbove 2) * δ (b (σ (k.succAbove 2))))
          * pairwise_wronskian D c (k.succAbove 0) (k.succAbove 1)) := by
    simp only [scaled_cross_difference, cofactor_expansion_valuation_order_invariance_and_selection, Function.comp_apply]
    ring
  obtain ⟨k', v, boolean_component_weight, hk'⟩ := v_le_bound_expr k
  rw [hsplit]
  apply Valuation.map_add_le
  · rw [hk', show (4 : F) * (v * three_by_three_determinant_minor D b (δ ∘ b) k') = v * scaled_cross_difference D δ b k' by rw [scaled_cross_difference]; ring,
      map_mul, boolean_component_weight, one_mul]
    exact (h_sigma_bound k').trans (mul_le_mul_left (le_max_right _ _) _)
  · have log_height_bound : ∀ i j l, w (4 * (δ (c i) - u i * δ (b (σ i))) * pairwise_wronskian D c j l) ≤
        max (pair_sup D w b) (def_valuation_family_main_theorem_8 D w δ b) * norm_sup w b ^ 3 := by
      intro i j l
      rw [map_mul]
      calc w (4 * (δ (c i) - u i * δ (b (σ i)))) * w (pairwise_wronskian D c j l)
            ≤ norm_sup w b * (pair_sup D w b * norm_sup w b ^ 2) := mul_le_mul' ((ht i).trans (main_hypothesis_chain_two_unconditional _)) (h_lin_comb_bound j l)
        _ = pair_sup D w b * norm_sup w b ^ 3 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ _ := mul_le_mul_left (le_max_left _ _) _
    exact Valuation.map_add_le _ (Valuation.map_sub_le _ (log_height_bound _ _ _) (log_height_bound _ _ _)) (log_height_bound _ _ _)

theorem invariants_preserved_under_z_multiplication {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : approximation_sequence 2 w δ) (z : K) (hz : z ^ 8 = -1)
    (hk : w (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) ≤ w 2) (b : Fin 4 → F) (hn : norm_sup w b ≠ 0) :
    pair_sup D w (flat_case_split (algebraMap K F z) 2 b) = pair_sup D w b ∧ def_valuation_family_main_theorem_8 D w δ (flat_case_split (algebraMap K F z) 2 b) ≤ max (pair_sup D w b) (def_valuation_family_main_theorem_8 D w δ b) ∧
    pair_sup D w ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] = pair_sup D w b ∧ def_valuation_family_main_theorem_8 D w δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] ≤ max (pair_sup D w b) (def_valuation_family_main_theorem_8 D w δ b) := by
  have z_pow_eight_eq_neg_one : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hζ1 : w (algebraMap K F z) = 1 := valuation_root_of_minus_one_is_unit w _ z_pow_eight_eq_neg_one
  have aeval_ne_zero_2 : ∀ x, D (algebraMap K F z * x) = algebraMap K F z * D x := by
    intro x
    rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
  have h4 : w (4 * δ (algebraMap K F z)) ≤ 1 := by
    rw [show 4 * δ (algebraMap K F z) = (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5)
      + algebraMap K F z ^ 5 by ring]
    apply Valuation.map_add_le
    · exact hk.trans hw.le
    · rw [map_pow, hζ1, one_pow]
  have iterated_deriv_eq := derivation_leibniz_error_bound w δ hw hap _ hζ1 h4
  have hu1 : ∀ i, w (![1, algebraMap K F z, 1, algebraMap K F z] i) = 1 := by
    intro i; fin_cases i <;> simp [hζ1]
  have hu2 : ∀ i, w (![algebraMap K F z, 1, algebraMap K F z, 1] i) = 1 := by
    intro i; fin_cases i <;> simp [hζ1]
  have hD1 : ∀ i x, D (![1, algebraMap K F z, 1, algebraMap K F z] i * x) =
      ![1, algebraMap K F z, 1, algebraMap K F z] i * D x := by
    intro i x; fin_cases i <;> simp [aeval_ne_zero_2]
  have local_cont_diff_congruence_2 : ∀ i x, D (![algebraMap K F z, 1, algebraMap K F z, 1] i * x) =
      ![algebraMap K F z, 1, algebraMap K F z, 1] i * D x := by
    intro i x; fin_cases i <;> simp [aeval_ne_zero_2]
  have hc1 : ∀ i, flat_case_split (algebraMap K F z) 2 b i =
      ![1, algebraMap K F z, 1, algebraMap K F z] i * b (Equiv.swap 1 3 i) := by
    intro i; fin_cases i <;> simp [flat_case_split, Equiv.swap_apply_of_ne_of_ne]
  have norm_inv_two_complex_le_one : ∀ i, ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] i =
      ![algebraMap K F z, 1, algebraMap K F z, 1] i * b (Equiv.swap 1 3 i) := by
    intro i; fin_cases i <;> simp [Equiv.swap_apply_of_ne_of_ne]
  have hsa : Fin.succAbove (1 : Fin 4) 0 = 0 ∧ Fin.succAbove (1 : Fin 4) 1 = 2 ∧
      Fin.succAbove (1 : Fin 4) 2 = 3 ∧ Fin.succAbove (2 : Fin 4) 0 = 0 ∧
      Fin.succAbove (2 : Fin 4) 1 = 1 ∧ Fin.succAbove (2 : Fin 4) 2 = 3 ∧
      Fin.succAbove (3 : Fin 4) 0 = 0 ∧ Fin.succAbove (3 : Fin 4) 1 = 1 ∧
      Fin.succAbove (3 : Fin 4) 2 = 2 := by decide
  obtain ⟨-, h_perm_invariant, -⟩ := invariants_under_unit_scaling_permutation D w b _ _ _ hu1 hD1 hc1
  obtain ⟨-, h_poly_range_bound_5, -⟩ := invariants_under_unit_scaling_permutation D w b _ _ _ hu2 local_cont_diff_congruence_2 norm_inv_two_complex_le_one
  refine ⟨h_perm_invariant, ?_, h_poly_range_bound_5, ?_⟩
  · refine bound_under_unit_scaling D w δ b _ _ _ hn hu1 hD1 hc1 ?_ ?_
    · intro i; rw [hc1]; fin_cases i <;> simp <;> simpa using iterated_deriv_eq _
    · intro k
      refine ⟨Equiv.swap 1 3 k, ?_⟩
      fin_cases k
      · refine ⟨-algebraMap K F z ^ 2, by simp [hζ1], ?_⟩
        simp [cofactor_expansion_valuation_order_invariance_and_selection, pairwise_wronskian, flat_case_split, aeval_ne_zero_2, Equiv.swap_apply_of_ne_of_ne, hsa]
        ring
      · refine ⟨-algebraMap K F z, by simp [hζ1], ?_⟩
        simp [cofactor_expansion_valuation_order_invariance_and_selection, pairwise_wronskian, flat_case_split, aeval_ne_zero_2, Equiv.swap_apply_of_ne_of_ne, hsa]
        ring
      · refine ⟨-algebraMap K F z ^ 2, by simp [hζ1], ?_⟩
        simp [cofactor_expansion_valuation_order_invariance_and_selection, pairwise_wronskian, flat_case_split, aeval_ne_zero_2, Equiv.swap_apply_of_ne_of_ne, hsa]
        ring
      · refine ⟨-algebraMap K F z, by simp [hζ1], ?_⟩
        simp [cofactor_expansion_valuation_order_invariance_and_selection, pairwise_wronskian, flat_case_split, aeval_ne_zero_2, Equiv.swap_apply_of_ne_of_ne, hsa]
        ring
  · refine bound_under_unit_scaling D w δ b _ _ _ hn hu2 local_cont_diff_congruence_2 norm_inv_two_complex_le_one ?_ ?_
    · intro i; rw [norm_inv_two_complex_le_one]; fin_cases i <;> simp <;> simpa using iterated_deriv_eq _
    · intro k
      refine ⟨Equiv.swap 1 3 k, ?_⟩
      fin_cases k
      · refine ⟨-algebraMap K F z, by simp [hζ1], ?_⟩
        simp [cofactor_expansion_valuation_order_invariance_and_selection, pairwise_wronskian,  aeval_ne_zero_2, Equiv.swap_apply_of_ne_of_ne, hsa]
        ring
      · refine ⟨-algebraMap K F z ^ 2, by simp [hζ1], ?_⟩
        simp [cofactor_expansion_valuation_order_invariance_and_selection, pairwise_wronskian,  aeval_ne_zero_2, Equiv.swap_apply_of_ne_of_ne, hsa]
        ring
      · refine ⟨-algebraMap K F z, by simp [hζ1], ?_⟩
        simp [cofactor_expansion_valuation_order_invariance_and_selection, pairwise_wronskian,  aeval_ne_zero_2, Equiv.swap_apply_of_ne_of_ne, hsa]
        ring
      · refine ⟨-algebraMap K F z ^ 2, by simp [hζ1], ?_⟩
        simp [cofactor_expansion_valuation_order_invariance_and_selection, pairwise_wronskian,  aeval_ne_zero_2, Equiv.swap_apply_of_ne_of_ne, hsa]
        ring

theorem sup_invariant_under_equiv_valuation_order_invariance_and_selection {α : Type} [Fintype α] (e : α ≃ α) (f : α → Γ) :
    Finset.univ.sup (fun x => f (e x)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun x _ => Finset.le_sup (f := f) (Finset.mem_univ (e x))
  · refine Finset.sup_le fun x _ => ?_
    have h := Finset.le_sup (f := fun x => f (e x)) (Finset.mem_univ (e.symm x))
    simpa using h

theorem invariants_preserved_under_permutation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b c : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (hb : ∀ i, b i = c (σ i)) (hm : ∀ k, w (scaled_cross_difference D δ b k) = w (scaled_cross_difference D δ c (σ k))) :
    norm_sup w b = norm_sup w c ∧ pair_sup D w b = pair_sup D w c ∧ def_valuation_family_main_theorem_8 D w δ b = def_valuation_family_main_theorem_8 D w δ c := by
  have hn : norm_sup w b = norm_sup w c := by
    unfold norm_sup
    simp only [hb]
    exact sup_invariant_under_equiv_valuation_order_invariance_and_selection σ (fun i => w (c i))
  refine ⟨hn, ?_, ?_⟩
  · unfold pair_sup
    rw [hn]
    congr 1
    simp only [pairwise_wronskian, hb]
    exact sup_invariant_under_equiv_valuation_order_invariance_and_selection (σ.prodCongr σ) (fun q => w (pairwise_wronskian D c q.1 q.2))
  · unfold def_valuation_family_main_theorem_8 extended_model
    simp only [hm, hn]
    exact sup_invariant_under_equiv_valuation_order_invariance_and_selection σ (fun k => w (scaled_cross_difference D δ c k) / norm_sup w c ^ 3)

theorem valuation_equality_from_proportional {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b c : Fin 4 → F) (k l : Fin 4)
    (h : three_by_three_determinant_minor D b (δ ∘ b) k = three_by_three_determinant_minor D c (δ ∘ c) l ∨ three_by_three_determinant_minor D b (δ ∘ b) k = -three_by_three_determinant_minor D c (δ ∘ c) l) :
    w (scaled_cross_difference D δ b k) = w (scaled_cross_difference D δ c l) := by
  rcases h with h | h <;> simp [scaled_cross_difference, h]

theorem invariants_preserved_under_signed_permutation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b c : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (hb : ∀ i, b i = c (σ i))
    (hm : ∀ k, three_by_three_determinant_minor D b (δ ∘ b) k = three_by_three_determinant_minor D c (δ ∘ c) (σ k) ∨
      three_by_three_determinant_minor D b (δ ∘ b) k = -three_by_three_determinant_minor D c (δ ∘ c) (σ k)) :
    norm_sup w b = norm_sup w c ∧ pair_sup D w b = pair_sup D w c ∧ def_valuation_family_main_theorem_8 D w δ b = def_valuation_family_main_theorem_8 D w δ c :=
  invariants_preserved_under_permutation D w δ b c σ hb fun k => valuation_equality_from_proportional D w δ b c k (σ k) (hm k)

theorem invariants_preserved_under_symmetries {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) :
    (∀ k, norm_sup w (four_permutations k c) = norm_sup w c ∧ pair_sup D w (four_permutations k c) = pair_sup D w c ∧
      def_valuation_family_main_theorem_8 D w δ (four_permutations k c) = def_valuation_family_main_theorem_8 D w δ c) ∧
    norm_sup w (swap_indices_0_2 c) = norm_sup w c ∧ pair_sup D w (swap_indices_0_2 c) = pair_sup D w c ∧
      def_valuation_family_main_theorem_8 D w δ (swap_indices_0_2 c) = def_valuation_family_main_theorem_8 D w δ c := by
  refine ⟨fun k => ?_, ?_⟩
  · fin_cases k
    · simp [four_permutations]
    · refine invariants_preserved_under_signed_permutation D w δ _ c ⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩
        (fun i => by fin_cases i <;> rfl) fun k => ?_
      fin_cases k <;>
        first
        | (left; simp [three_by_three_determinant_minor, Matrix.det_fin_three, four_permutations, swap_last_two, Fin.succAbove] <;> ring1)
        | (right; simp [three_by_three_determinant_minor, Matrix.det_fin_three, four_permutations, swap_last_two, Fin.succAbove] <;> ring1)
    · refine invariants_preserved_under_signed_permutation D w δ _ c ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩
        (fun i => by fin_cases i <;> rfl) fun k => ?_
      fin_cases k <;>
        first
        | (left; simp [three_by_three_determinant_minor, Matrix.det_fin_three, four_permutations, swap_last_two, Fin.succAbove] <;> ring1)
        | (right; simp [minor, Matrix.det_fin_three, four_permutations, swap_last_two, Fin.succAbove] <;> ring1)
    · refine invariants_preserved_under_signed_permutation D w δ _ c ⟨![3, 2, 1, 0], ![3, 2, 1, 0], by decide, by decide⟩
        (fun i => by fin_cases i <;> rfl) fun k => ?_
      fin_cases k <;>
        first
        | (left; simp [three_by_three_determinant_minor, Matrix.det_fin_three, four_permutations, swap_last_two, Fin.succAbove] <;> ring1)
        | (right; simp [three_by_three_determinant_minor, Matrix.det_fin_three, four_permutations, swap_last_two, Fin.succAbove] <;> ring1)
  · refine invariants_preserved_under_signed_permutation D w δ _ c ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩
      (fun i => by fin_cases i <;> rfl) fun k => ?_
    fin_cases k <;>
      first
      | (left; simp [three_by_three_determinant_minor, Matrix.det_fin_three, swap_indices_0_2, Fin.succAbove] <;> ring1)
      | (right; simp [three_by_three_determinant_minor, Matrix.det_fin_three, swap_indices_0_2, Fin.succAbove] <;> ring1)

theorem is_involution_valuation_order_invariance_and_selection {F : Type} (b : Fin 4 → F) : swap_indices_0_2 (swap_indices_0_2 b) = b := by
  funext i; fin_cases i <;> rfl

theorem perm_preserves_eighth_power_sum_valuation_order_invariance_and_selection {F : Type} [Field F] (b : Fin 4 → F)
    (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    swap_indices_0_2 b 0 ^ 8 + swap_indices_0_2 b 3 ^ 8 =
      swap_indices_0_2 b 1 ^ 8 + swap_indices_0_2 b 2 ^ 8 := by
  simp only [swap_indices_0_2]; simp; linear_combination hE


theorem approximation_for_permuted_tuple (hR : uniform_shift_bound_section_bundle_quotient) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1)
    (hap : approximation_sequence 2 w δ) (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hb : ∀ i, b i ≠ 0) (h3 : ∀ i j, i ≠ j → max (w (b i)) (w (b j)) = norm_sup w b) :
    approximation_condition_valuation_order_invariance_and_selection D w δ b 1 (select_derivation_by_valuation_comparison D w δ b) (norm_sup w b) (w 2 * max (pair_sup D w b) (def_valuation_family_main_theorem_8 D w δ b) ^ 2) ∧
    approximation_condition_valuation_order_invariance_and_selection D w δ (swap_indices_0_2 b) 1 (select_derivation_by_valuation_comparison D w δ b) (norm_sup w b) (w 2 * max (pair_sup D w b) (def_valuation_family_main_theorem_8 D w δ b) ^ 2) := by
  obtain ⟨hnA, hep, hjm⟩ := (invariants_preserved_under_symmetries D w δ b).2
  have hn : norm_sup w b ≠ 0 := by
    intro h
    have k := valuation_bounded_by_max w b 0
    rw [h] at k
    exact hb 0 ((Valuation.zero_iff w).mp (le_antisymm k zero_le'))
  have h_k_exists := perm_preserves_eighth_power_sum_valuation_order_invariance_and_selection b hE
  have w_norm_sup_cond : w (b 0) = norm_sup w b → w (b 2) = norm_sup w b →
      w (def_valuation_family_main_theorem_5 D δ b - def_valuation_family_main_theorem_4 D δ b) * norm_sup w b ≤ w 2 * max (pair_sup D w b) (def_valuation_family_main_theorem_8 D w δ b) ^ 2 := by
    intro h0 h2
    rw [Valuation.map_sub_swap]
    exact difference_bound_valuation_order_invariance_and_selection_2 hR D w δ hw hap b hE hn h0 h2
  have norm_sup_imp : w (b 0) = norm_sup w b → w (b 1) = norm_sup w b →
      w (def_valuation_family_main_theorem_5 D δ (swap_indices_0_2 b) - def_valuation_family_main_theorem_4 D δ b) * norm_sup w b ≤
        w 2 * max (pair_sup D w b) (def_valuation_family_main_theorem_8 D w δ b) ^ 2 := by
    intro h0 h1
    have k := difference_bound_valuation_order_invariance_and_selection_2 hR D w δ hw hap (swap_indices_0_2 b) h_k_exists (by rwa [hnA])
      (by rw [hnA]; exact h0) (by rw [hnA]; exact h1)
    rw [hnA, hep, hjm, sym4_sum_invariance, Valuation.map_sub_swap] at k
    exact k
  have b_one_two_norm_eq : w (b 1) = norm_sup w b → w (b 2) = norm_sup w b →
      w (def_valuation_family_main_theorem_5 D δ (swap_indices_0_2 b) - def_valuation_family_main_theorem_5 D δ b) * norm_sup w b ≤
        w 2 * max (pair_sup D w b) (def_valuation_family_main_theorem_8 D w δ b) ^ 2 :=
    fun h1 h2 => permutation_valuation_bound hR D w δ hw hap b hE hn (hb 0) h1 h2
  have hF : ∀ x : F, w (x - x) * norm_sup w b ≤ w 2 * max (pair_sup D w b) (def_valuation_family_main_theorem_8 D w δ b) ^ 2 := by
    intro x; rw [sub_self, map_zero, zero_mul]; exact zero_le'
  unfold approximation_condition_valuation_order_invariance_and_selection select_derivation_by_valuation_comparison
  rw [show (![b 0, b 2, b 1, b 3] : Fin 4 → F) = swap_indices_0_2 b from rfl, hnA,
    sym4_sum_invariance, is_involution_valuation_order_invariance_and_selection]
  simp only [one_mul]
  by_cases h0 : w (b 0) = norm_sup w b
  · rw [if_pos h0]
    exact ⟨⟨fun _ => hF _, fun h2 => w_norm_sup_cond h0 h2, fun h1 => norm_sup_imp h0 h1⟩,
      ⟨fun _ => hF _, fun h1 => norm_sup_imp h0 h1, fun h2 => w_norm_sup_cond h0 h2⟩⟩
  · rw [if_neg h0]
    by_cases h2 : w (b 2) = norm_sup w b
    · rw [if_pos h2]
      exact ⟨⟨fun h => absurd h h0, fun _ => hF _, fun h1 => b_one_two_norm_eq h1 h2⟩,
        ⟨fun h => absurd h h0, fun h1 => b_one_two_norm_eq h1 h2, fun _ => hF _⟩⟩
    · rw [if_neg h2]
      exact ⟨⟨fun h => absurd h h0, fun h => absurd h h2, fun _ => hF _⟩,
        ⟨fun h => absurd h h0, fun _ => hF _, fun h => absurd h h2⟩⟩

theorem valuation_triangle_variant {F : Type} [Field F] (w : Valuation F Γ) {x y z u : F} {n c : Γ}
    (hu : w u = 1) (h1 : w (x - u * y) * n ≤ c) (h2 : w (y - z) * n ≤ c) :
    w (x - u * z) * n ≤ c := by
  have e : x - u * z = (x - u * y) - u * (z - y) := by ring
  rw [e]
  refine valuation_difference_bound_valuation_order_invariance_and_selection_2 w h1 ?_
  rw [map_mul, hu, one_mul, Valuation.map_sub_swap]
  exact h2

theorem valuation_triangle_variant_two {F : Type} [Field F] (w : Valuation F Γ) {x y z u : F} {n c : Γ}
    (h1 : w (x - y) * n ≤ c) (h2 : w (y - u * z) * n ≤ c) : w (x - u * z) * n ≤ c := by
  have e : x - u * z = (x - y) - (u * z - y) := by ring
  rw [e]
  refine valuation_difference_bound_valuation_order_invariance_and_selection_2 w h1 ?_
  rw [Valuation.map_sub_swap]
  exact h2

theorem approximation_with_valuation_matching (hR : uniform_shift_bound_section_bundle_quotient) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hw : w 2 < 1) (hap : approximation_sequence 2 w δ) (b c : Fin 4 → F) (u : F) (hu : w u = 1)
    (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hb : ∀ i, b i ≠ 0)
    (h3 : ∀ i j, i ≠ j → max (w (b i)) (w (b j)) = norm_sup w b)
    (h_special_derivation : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hc0 : c 0 ≠ 0) (hnc : norm_sup w c = norm_sup w b)
    (e0 : w (c 0) = w (b 0)) (e1 : w (c 1) = w (b 3)) (e2 : w (c 2) = w (b 2))
    (hT : max (pair_sup D w c) (def_valuation_family_main_theorem_8 D w δ c) ≤ max (pair_sup D w b) (def_valuation_family_main_theorem_8 D w δ b))
    (hA : w (b 0) = norm_sup w b →
      w (def_valuation_family_main_theorem_4 D δ c - u * def_valuation_family_main_theorem_4 D δ b) * norm_sup w b ≤ w 2 * max (pair_sup D w b) (def_valuation_family_main_theorem_8 D w δ b) ^ 2)
    (hB : w (b 2) = norm_sup w b →
      w (def_valuation_family_main_theorem_5 D δ c - u * def_valuation_family_main_theorem_5 D δ b) * norm_sup w b ≤ w 2 * max (pair_sup D w b) (def_valuation_family_main_theorem_8 D w δ b) ^ 2) :
    approximation_condition_valuation_order_invariance_and_selection D w δ c u (select_derivation_by_valuation_comparison D w δ b) (norm_sup w b) (w 2 * max (pair_sup D w b) (def_valuation_family_main_theorem_8 D w δ b) ^ 2) := by
  have hn : norm_sup w b ≠ 0 := fun h =>
    hb 0 ((Valuation.zero_iff w).mp (le_antisymm (h ▸ valuation_bounded_by_max w b 0) zero_le'))
  have h_continuous : w 2 * max (pair_sup D w c) (def_valuation_family_main_theorem_8 D w δ c) ^ 2 ≤ w 2 * max (pair_sup D w b) (def_valuation_family_main_theorem_8 D w δ b) ^ 2 :=
    mul_le_mul' le_rfl (pow_le_pow_left' hT 2)
  obtain ⟨-, hsn, orthogonal_bracket_yields_scalar, hsj⟩ := invariants_preserved_under_symmetries D w δ c
  have s0 : swap_indices_0_2 c 0 = c 0 := by simp [swap_indices_0_2]
  have s2 : swap_indices_0_2 c 2 = c 1 := by simp [swap_indices_0_2]
  have h_trans : swap_indices_0_2 c 0 ^ 8 + swap_indices_0_2 c 3 ^ 8 =
      swap_indices_0_2 c 1 ^ 8 + swap_indices_0_2 c 2 ^ 8 := by
    simp only [swap_indices_0_2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    linear_combination h_special_derivation
  refine ⟨fun h0 => ?_, fun h2 => ?_, fun h1 => ?_⟩
  · rw [hnc, e0] at h0
    have hF : select_derivation_by_valuation_comparison D w δ b = def_valuation_family_main_theorem_4 D δ b := by unfold select_derivation_by_valuation_comparison; rw [if_pos h0]
    rw [hF]
    exact hA h0
  · rw [hnc, e2] at h2
    by_cases h0 : w (b 0) = norm_sup w b
    · have hF : select_derivation_by_valuation_comparison D w δ b = def_valuation_family_main_theorem_4 D δ b := by unfold select_derivation_by_valuation_comparison; rw [if_pos h0]
      rw [hF]
      refine valuation_triangle_variant w hu (hB h2) ?_
      rw [Valuation.map_sub_swap]
      exact difference_bound_valuation_order_invariance_and_selection_2 hR D w δ hw hap b                  hE hn h0 h2
    · have hF : select_derivation_by_valuation_comparison D w δ b = def_valuation_family_main_theorem_5 D δ b := by unfold select_derivation_by_valuation_comparison; rw [if_neg h0, if_pos h2]
      rw [hF]
      exact hB h2
  · rw [hnc, e1] at h1
    by_cases h0 : w (b 0) = norm_sup w b
    · have hF : select_derivation_by_valuation_comparison D w δ b = def_valuation_family_main_theorem_4 D δ b := by unfold select_derivation_by_valuation_comparison; rw [if_pos h0]
      rw [hF]
      have k := difference_bound_valuation_order_invariance_and_selection_2 hR D w δ hw hap                (swap_indices_0_2 c) h_trans
        (by rw [hsn, hnc]; exact hn) (by rw [s0,       hsn, hnc, e0]; exact h0)
        (by rw [s2, hsn, hnc, e1]; exact h1)
      rw [sym4_sum_invariance, hsn, orthogonal_bracket_yields_scalar, hsj, hnc]             at k
      refine valuation_triangle_variant_two w ?_ (hA h0)
      rw [Valuation.map_sub_swap]
      exact le_trans k h_continuous
    · have hx : ∀ i : Fin 4, i ≠ 0 → w (b i) = norm_sup w b := fun i hi => by
        have h := h3 0 i (Ne.symm hi)
        rcases max_choice (w (b 0)) (w (b i)) with hm | hm
        · rw [hm] at h; exact absurd h h0
        · rw [hm] at h; exact h
      have h2 := hx 2 (by decide)
      have hF : select_derivation_by_valuation_comparison D w δ b = def_valuation_family_main_theorem_5 D δ b := by unfold select_derivation_by_valuation_comparison; rw [if_neg h0, if_pos h2]
      rw [hF]
      have k := permutation_valuation_bound hR D w δ hw hap c h_special_derivation (by rw [hnc]; exact hn) hc0
        (by rw [e1, hnc]; exact h1) (by rw [e2, hnc]; exact h2)
      rw [hnc] at k
      exact valuation_triangle_variant_two w (le_trans k h_continuous) (hB h2)

theorem approximation_with_root_of_minus_one (hR : uniform_shift_bound_section_bundle_quotient) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1)
    (hap : approximation_sequence 2 w δ) (z : K) (hz : z ^ 8 = -1) (hk : w (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) ≤ w 2)
    (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hb : ∀ i, b i ≠ 0)
    (h3 : ∀ i j, i ≠ j → max (w (b i)) (w (b j)) = norm_sup w b) :
    approximation_condition_valuation_order_invariance_and_selection D w δ (flat_case_split (algebraMap K F z) 2 b) (algebraMap K F z ^ 4) (select_derivation_by_valuation_comparison D w δ b) (norm_sup w b)
      (w 2 * max (pair_sup D w b) (def_valuation_family_main_theorem_8 D w δ b) ^ 2) ∧
    approximation_condition_valuation_order_invariance_and_selection D w δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] (algebraMap K F z ^ 11) (select_derivation_by_valuation_comparison D w δ b) (norm_sup w b)
      (w 2 * max (pair_sup D w b) (def_valuation_family_main_theorem_8 D w δ b) ^ 2) := by
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hw1 := zeta_valuation_trivial w hζ
  have zeta_nonneg : algebraMap K F z ≠ 0 := fun h => by rw [h, map_zero] at hw1; exact zero_ne_one hw1
  have hn : norm_sup w b ≠ 0 := fun h =>
    hb 0 ((Valuation.zero_iff w).mp (le_antisymm (h ▸ valuation_bounded_by_max w b 0) zero_le'))
  have eta_in_interval : w (algebraMap K F z ^ 4) = 1 := by rw [map_pow, hw1, one_pow]
  have u_one_one_eq_one : w (algebraMap K F z ^ 11) = 1 := by rw [map_pow, hw1, one_pow]
  obtain ⟨hD1, local_cont_diff_congruence_2⟩ := combined_transformed_valuation_bounds D w δ hw hap z hz hk b hn
  obtain ⟨fourier_parity, implies_euclidean_plane⟩ := derivation_permutation_valuation_bound D w δ hw hap z hz hk b hn
  obtain ⟨spectrum_map_composition_2, zmod_two_2, ext_2, coord_projection_conv⟩ := invariants_preserved_under_z_multiplication D w δ hw hap z hz hk b hn
  refine ⟨approximation_with_valuation_matching hR D w δ hw hap b _ _ eta_in_interval hE hb h3 ?_ ?_ ?_ ?_ ?_ ?_
      (by rw [spectrum_map_composition_2]; exact max_le (le_max_left _ _) zmod_two_2) hD1 (local_cont_diff_congruence_2 hE),
    approximation_with_valuation_matching hR D w δ hw hap b _ _ u_one_one_eq_one hE hb h3 ?_ ?_ ?_ ?_ ?_ ?_
      (by rw [ext_2]; exact max_le (le_max_left _ _) coord_projection_conv) fourier_parity (implies_euclidean_plane hE)⟩
  · simp only [flat_case_split, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    linear_combination hE + (b 1 ^ 8 - b 3 ^ 8) * hζ
  · simpa [flat_case_split] using hb 0
  · simp [norm_sup, fin_four_sup_equals_nested_max, flat_case_split, hw1, max_comm, max_left_comm]
  · simp [flat_case_split]
  · simp [flat_case_split, hw1]
  · simp [flat_case_split]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    linear_combination -hE + (b 0 ^ 8 - b 2 ^ 8) * hζ
  · simpa using mul_ne_zero zeta_nonneg (hb 0)
  · simp [norm_sup, fin_four_sup_equals_nested_max, hw1, max_comm, max_left_comm]
  · simp [hw1]
  · simp
  · simp [hw1]

theorem valuation_max_determined_by_c1 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hE : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (h0 : w (c 0) ≠ norm_sup w c)
    (h2 : w (c 2) ≠ norm_sup w c) : w (c 1) = norm_sup w c := by
  by_contra h1
  have relative_measure_of_cell_submodule := lt_of_le_of_ne (valuation_bounded_by_max w c 0) h0
  have l1 := lt_of_le_of_ne (valuation_bounded_by_max w c 1) h1
  have height_2_decomposition := lt_of_le_of_ne (valuation_bounded_by_max w c 2) h2
  have height_2_forces_zero : ¬ w (c 3) < norm_sup w c := fun height_2_forces_zero => by
    have e : norm_sup w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) :=
      fin_four_sup_equals_nested_max (b := fun i => w (c i))
    have h : norm_sup w c < norm_sup w c := by
      calc norm_sup w c = _ := e
        _ < norm_sup w c := max_lt (max_lt relative_measure_of_cell_submodule l1) (max_lt height_2_decomposition height_2_forces_zero)
    exact lt_irrefl _ h
  have h3 := le_antisymm (valuation_bounded_by_max w c 3) (not_lt.mp height_2_forces_zero)
  have hlt : w (c 3 ^ 8) < norm_sup w c ^ 8 := by
    have ratio_bilinear_derivation_difference : c 3 ^ 8 = (c 1 ^ 8 + c 2 ^ 8) - c 0 ^ 8 := by rw [← hE]; ring
    rw [ratio_bilinear_derivation_difference]
    refine Valuation.map_sub_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_
    · rw [map_pow]; exact pow_lt_pow_left₀ l1 zero_le' (by norm_num)
    · rw [map_pow]; exact pow_lt_pow_left₀ height_2_decomposition zero_le' (by norm_num)
    · rw [map_pow]; exact pow_lt_pow_left₀ relative_measure_of_cell_submodule zero_le' (by norm_num)
  rw [map_pow, h3] at hlt
  exact lt_irrefl _ hlt

theorem valuation_inverse_triangle {F : Type} [Field F] (w : Valuation F Γ) {u g X Y : F} {n B : Γ}
    (hu : w u = 1) (hY : w (Y - u * g) * n ≤ B) (hX : w (X - Y) * n ≤ B) :
    w (g - u⁻¹ * X) * n ≤ B := by
  have hu0 : u ≠ 0 := fun h => by rw [h, map_zero] at hu; exact zero_ne_one hu
  have e : g - u⁻¹ * X = u⁻¹ * ((u * g - Y) - (X - Y)) := by
    rw [show u * g - Y - (X - Y) = u * g - X by ring, mul_sub, ← mul_assoc,
      inv_mul_cancel₀ hu0, one_mul]
  rw [e, map_mul, map_inv₀, hu, inv_one, one_mul]
  exact valuation_difference_bound_valuation_order_invariance_and_selection_2 w (by rwa [Valuation.map_sub_swap]) hX

theorem valuation_power_inequality_valuation_order_invariance_and_selection {F : Type} [Field F] (w : Valuation F Γ) (hw : w 2 ≤ 1) {s t : Γ}
    (h : s ≤ t) : w 8 * s ^ 2 ≤ w 2 * t ^ 2 :=
  mul_le_mul' (valuation_eight_le_valuation_two w hw) (pow_le_pow_left' h 2)

theorem existence_of_correction_element {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (a b c : Fin 4 → F) (u : F) (hu0 : S.base_valuation u = 1) (hud : ∀ d, S.w d u = 1)
    (hE : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hc : ∀ i, c i ≠ 0)
    (quadratic_form_real_part_nonnegativity : norm_sup S.base_valuation c = norm_sup S.base_valuation a) (hnd : ∀ d, norm_sup (S.w d) c = norm_sup (S.w d) a)
    (hT : max (pair_sup D S.base_valuation c) (def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 c) ≤ max (pair_sup D S.base_valuation a) (def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a))
    (hW : approximation_condition_valuation_order_invariance_and_selection D S.base_valuation S.δ0 c u (select_derivation_by_valuation_comparison D S.base_valuation S.δ0 b) (norm_sup S.base_valuation a)
      (S.base_valuation 2 * max (pair_sup D S.base_valuation a) (def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a) ^ 2)) (d : S.Dir) :
    ∃ H : F, S.w d H * norm_sup (S.w d) a = Le_one_valuation_le_one D (S.w d) (S.δ d) c ∧
      S.base_valuation (select_derivation_by_valuation_comparison D S.base_valuation S.δ0 b - H) * norm_sup S.base_valuation a ≤ S.base_valuation 2 * max (pair_sup D S.base_valuation a) (def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a) ^ 2 := by
  have hw : S.base_valuation 2 ≤ 1 := le_of_lt (by simpa using S.small)
  have hnc : norm_sup S.base_valuation c ≠ 0 := by
    intro h
    have h' := valuation_bounded_by_max S.base_valuation c 0
    rw [h] at h'
    exact hc 0 ((Valuation.zero_iff _).mp (le_antisymm h' zero_le'))
  obtain ⟨φ, hφ⟩ := S.compat d
  have hφ' : ∀ x : Fin 4 → F, ∀ i,
      S.base_valuation (S.δ d (x i) - S.δ0 (x i) - φ * D (x i)) ≤ S.base_valuation 2 * S.base_valuation (x i) := fun x i => by
    have h := hφ (x i)
    rwa [Nat.cast_ofNat] at h
  have h_indep_family := valuation_power_inequality_valuation_order_invariance_and_selection S.base_valuation hw hT
  refine ⟨u⁻¹ * select_derivation_by_valuation_comparison D (S.w d) (S.δ d) c, ?_, ?_⟩
  · rw [valuation_factorization_via_selection, hnd d, map_mul, map_inv₀, hud d, inv_one, one_mul, mul_comm]
  obtain ⟨hA, hB, hC⟩ := hW
  by_cases h0 : S.w d (c 0) = norm_sup (S.w d) c
  · have e : select_derivation_by_valuation_comparison D (S.w d) (S.δ d) c = def_valuation_family_main_theorem_4 D (S.δ d) c := by unfold select_derivation_by_valuation_comparison; rw [if_pos h0]
    have m0 := valuation_preservation S c d 0 h0
    rw [e]
    refine valuation_inverse_triangle S.base_valuation hu0 (hA m0) ?_
    have h := difference_bound_valuation_order_invariance_and_selection_3 D S.base_valuation S.δ0 (S.δ d) φ c hw hnc (hφ'        c) m0
    rw [quadratic_form_real_part_nonnegativity] at h
    exact le_trans h h_indep_family
  by_cases h2 : S.w d (c 2) = norm_sup (S.w d) c
  · have e : select_derivation_by_valuation_comparison D (S.w d) (S.δ d) c = def_valuation_family_main_theorem_5 D (S.δ d) c := by
      unfold select_derivation_by_valuation_comparison; rw [if_neg h0, if_pos h2]
    have max_val_second_pair := valuation_preservation S c d 2 h2
    rw [e]
    refine valuation_inverse_triangle S.base_valuation hu0 (hB max_val_second_pair) ?_
    have h := difference_bound_valuation_order_invariance_and_selection_4 D S.base_valuation S.δ0 (S.δ d) φ c hw hnc (hφ' c) max_val_second_pair
    rw [quadratic_form_real_part_nonnegativity] at h
    exact le_trans h h_indep_family
  have h1 := valuation_max_determined_by_c1 (S.w d) c hE h0 h2
  have e : select_derivation_by_valuation_comparison D (S.w d) (S.δ d) c = def_valuation_family_main_theorem_5 D (S.δ d) (swap_indices_0_2 c) := by
    unfold select_derivation_by_valuation_comparison; rw [if_neg h0, if_neg h2]; rfl
  have m1 := valuation_preservation S c d 1 h1
  rw [e]
  refine valuation_inverse_triangle S.base_valuation hu0 (hC m1) ?_
  obtain ⟨-, inv_delta_bound, h_inv_preserved, h_invariants⟩ := invariants_preserved_under_symmetries D S.base_valuation S.δ0 c
  have h_norm_ne_zero_6 : norm_sup S.base_valuation (swap_indices_0_2 c) ≠ 0 := by rw [inv_delta_bound]; exact hnc
  have h_mem_lattice : S.base_valuation (swap_indices_0_2 c 2) = norm_sup S.base_valuation (swap_indices_0_2 c) := by rw [inv_delta_bound]; exact m1
  have h := difference_bound_valuation_order_invariance_and_selection_4 D S.base_valuation S.δ0 (S.δ d) φ (swap_indices_0_2 c) hw h_norm_ne_zero_6
    (hφ' (swap_indices_0_2 c)) h_mem_lattice
  rw [inv_delta_bound, h_inv_preserved, h_invariants, quadratic_form_real_part_nonnegativity] at h
  exact le_trans h h_indep_family

theorem orbit_under_covers_permutations {F : Type} [Field F] (ζ : F) (a : Fin 4 → F) (s : Bool) (drop_first_var_aeval : Fin 4) :
    (∃ k, four_permutations k (permuted_b a ζ (0, s)) = four_permutations drop_first_var_aeval a) ∧
    (∃ k, four_permutations k (permuted_b a ζ (1, s)) = swap_indices_0_2 (four_permutations drop_first_var_aeval a)) ∧
    ∃ k, four_permutations k (permuted_b a ζ (2, s)) = flat_case_split ζ 2 (four_permutations drop_first_var_aeval a) ∨
      four_permutations k (permuted_b a ζ (2, s)) = ![ζ * four_permutations drop_first_var_aeval a 0, four_permutations drop_first_var_aeval a 3, ζ * four_permutations drop_first_var_aeval a 2, four_permutations drop_first_var_aeval a 1] := by
  cases s <;> fin_cases drop_first_var_aeval
  · refine ⟨⟨0, ?_⟩, ⟨0, ?_⟩, 0, Or.inl ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [four_permutations, permuted_b, conditional_swap, flat_case_split, swap_last_two, swap_indices_0_2]
  · refine ⟨⟨1, ?_⟩, ⟨2, ?_⟩, 3, Or.inr ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [four_permutations, permuted_b, conditional_swap, flat_case_split, swap_last_two, swap_indices_0_2]
  · refine ⟨⟨2, ?_⟩, ⟨1, ?_⟩, 2, Or.inl ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [four_permutations, permuted_b, conditional_swap, flat_case_split, swap_last_two, swap_indices_0_2]
  · refine ⟨⟨3, ?_⟩, ⟨3, ?_⟩, 1, Or.inr ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [four_permutations, permuted_b, conditional_swap, flat_case_split, swap_last_two, swap_indices_0_2]
  · refine ⟨⟨2, ?_⟩, ⟨2, ?_⟩, 2, Or.inl ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [four_permutations, permuted_b, conditional_swap, flat_case_split, swap_last_two, swap_indices_0_2]
  · refine ⟨⟨3, ?_⟩, ⟨0, ?_⟩, 1, Or.inr ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [four_permutations, permuted_b, conditional_swap, flat_case_split, swap_last_two, swap_indices_0_2]
  · refine ⟨⟨0, ?_⟩, ⟨3, ?_⟩, 0, Or.inl ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [four_permutations, permuted_b, conditional_swap, flat_case_split, swap_last_two, swap_indices_0_2]
  · refine ⟨⟨1, ?_⟩, ⟨1, ?_⟩, 3, Or.inr ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [four_permutations, permuted_b, conditional_swap, flat_case_split, swap_last_two, swap_indices_0_2]

theorem is_injective_reindexing {F : Type} (a : Fin 4 → F) (drop_first_var_aeval : Fin 4) :
    ∃ π : Fin 4 → Fin 4, Function.Injective π ∧ ∀ i, four_permutations drop_first_var_aeval a i = a (π i) := by
  fin_cases drop_first_var_aeval
  · exact ⟨![0, 1, 2, 3], by decide, fun i => by fin_cases i <;> rfl⟩
  · exact ⟨![1, 0, 3, 2], by decide, fun i => by fin_cases i <;> rfl⟩
  · exact ⟨![2, 3, 0, 1], by decide, fun i => by fin_cases i <;> rfl⟩
  · exact ⟨![3, 2, 1, 0], by decide, fun i => by fin_cases i <;> rfl⟩

theorem existence_of_good_transform (hR : uniform_shift_bound_section_bundle_quotient) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K)
    (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a)
    (h3 : ∀ i j, i ≠ j → max (S.base_valuation (a i)) (S.base_valuation (a j)) = norm_sup S.base_valuation a)
    (q : Fin 3 × Bool) (drop_first_var_aeval : Fin 4) :
    ∃ (c : Fin 4 → F) (m : ℕ), (∃ k, c = four_permutations k (permuted_b a (algebraMap K F z) q)) ∧
      c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8 ∧ (∀ i, c i ≠ 0) ∧
      (∀ v : Valuation F Γ, norm_sup v c = norm_sup v a) ∧
      max (pair_sup D S.base_valuation c) (def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 c) ≤ max (pair_sup D S.base_valuation a) (def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a) ∧
      approximation_condition_valuation_order_invariance_and_selection D S.base_valuation S.δ0 c (algebraMap K F z ^ m) (select_derivation_by_valuation_comparison D S.base_valuation S.δ0 (four_permutations drop_first_var_aeval a)) (norm_sup S.base_valuation a)
        (S.base_valuation 2 * max (pair_sup D S.base_valuation a) (def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a) ^ 2) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have zeta_nonneg : algebraMap K F z ≠ 0 := by
    intro h0; rw [h0] at hζ; norm_num at hζ
  have hw : S.base_valuation 2 < 1 := by simpa using S.small
  have hap : approximation_sequence 2 S.base_valuation S.δ0 := S.alpha_idempotent_on_projection
  obtain ⟨π, hπi, hπ⟩ := is_injective_reindexing a drop_first_var_aeval
  set b := four_permutations drop_first_var_aeval a with b_def_3
  have h_b_le_e : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8 := by
    have := hs.eq
    fin_cases drop_first_var_aeval <;> simp [b_def_3, four_permutations, swap_last_two] <;>
      first | linear_combination this | linear_combination -this
  have corollary_Q : ∀ i, b i ≠ 0 := fun i => by rw [hπ i]; exact hs.ne _
  have hG := invariants_preserved_under_symmetries D S.base_valuation S.δ0 a
  obtain ⟨hnb, h_remainder_7, h_j_eq_comp⟩ := hG.1 drop_first_var_aeval
  have h_norm_sup_eq_3 : ∀ v : Valuation F Γ, norm_sup v b = norm_sup v a := fun v => valuation_invariant_under_cyclic_permutation v a drop_first_var_aeval
  have h_growth_bound_5 : ∀ i j, i ≠ j → max (S.base_valuation (b i)) (S.base_valuation (b j)) = norm_sup S.base_valuation b := by
    intro i j hij
    rw [hπ i, hπ j, hnb]
    exact h3 _ _ (hπi.ne hij)
  have hn : norm_sup S.base_valuation b ≠ 0 := by
    intro h0
    have h1 : S.base_valuation (b 0) ≤ norm_sup S.base_valuation b :=
      Finset.le_sup (f := fun i => S.base_valuation (b i)) (Finset.mem_univ 0)
    rw [h0, le_zero_iff, Valuation.zero_iff] at h1
    exact corollary_Q 0 h1
  have h_t_upper : max (pair_sup D S.base_valuation b) (def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 b) = max (pair_sup D S.base_valuation a) (def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a) := by
    rw [h_remainder_7, h_j_eq_comp]
  obtain ⟨i, s⟩ := q
  obtain ⟨⟨product_le_c_m_sq_both_le_m, from_membership⟩, ⟨product_le_c_m_sq_one_le_cm, transfer_prop_a⟩, ⟨product_le_c_m_sq_one_le_cm_sym, k_at_least_three⟩⟩ := orbit_under_covers_permutations (algebraMap K F z) a s drop_first_var_aeval
  fin_cases i
  ·
    have hH := (approximation_for_permuted_tuple hR D S.base_valuation S.δ0 hw hap b h_b_le_e corollary_Q h_growth_bound_5).1
    refine ⟨b, 0, ⟨product_le_c_m_sq_both_le_m, from_membership.symm⟩, h_b_le_e, corollary_Q, h_norm_sup_eq_3, le_of_eq h_t_upper, ?_⟩
    rw [pow_zero, ← hnb, ← h_t_upper]
    exact hH
  ·
    have hH := (approximation_for_permuted_tuple hR D S.base_valuation S.δ0 hw hap b h_b_le_e corollary_Q h_growth_bound_5).2
    have hG' := invariants_preserved_under_symmetries D S.base_valuation S.δ0 b
    refine ⟨swap_indices_0_2 b, 0, ⟨product_le_c_m_sq_one_le_cm, transfer_prop_a.symm⟩, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [swap_indices_0_2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
      linear_combination h_b_le_e
    · intro i; fin_cases i <;> simp [swap_indices_0_2, corollary_Q]
    · intro v; rw [(invariants_preserved_under_symmetries D v S.δ0 b).2.1, h_norm_sup_eq_3]
    · rw [hG'.2.2.1, hG'.2.2.2, h_t_upper]
    · rw [pow_zero, ← hnb, ← h_t_upper]
      exact hH
  ·
    have hk := valuation_bound_four_delta_minus_z_fifth hR S.base_valuation S.δ0 hw hap z hz
    have hI := approximation_with_root_of_minus_one hR D S.base_valuation S.δ0 hw hap z hz hk b h_b_le_e corollary_Q h_growth_bound_5
    have hF := invariants_preserved_under_z_multiplication D S.base_valuation S.δ0 hw hap z hz hk b hn
    rcases k_at_least_three with k_at_least_three | k_at_least_three
    · refine ⟨flat_case_split (algebraMap K F z) 2 b, 4, ⟨product_le_c_m_sq_one_le_cm_sym, k_at_least_three.symm⟩, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [flat_case_split, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
        linear_combination (b 1 ^ 8 - b 3 ^ 8) * hζ + h_b_le_e
      · intro i; fin_cases i <;> simp [flat_case_split, corollary_Q, zeta_nonneg]
      · intro v
        rw [← h_norm_sup_eq_3 v]
        simp [flat_case_split, norm_sup, fin_four_sup_equals_nested_max, zeta_valuation_trivial v hζ, max_comm, max_left_comm]
      · rw [hF.1, ← h_t_upper]; exact max_le (le_max_left _ _) hF.2.1
      · rw [← hnb, ← h_t_upper]; exact hI.1
    · refine ⟨![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1], 11, ⟨product_le_c_m_sq_one_le_cm_sym, k_at_least_three.symm⟩,
        ?_, ?_, ?_, ?_, ?_⟩
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
        linear_combination (b 0 ^ 8 - b 2 ^ 8) * hζ - h_b_le_e
      · intro i; fin_cases i <;> simp [corollary_Q, zeta_nonneg]
      · intro v
        rw [← h_norm_sup_eq_3 v]
        simp [norm_sup, fin_four_sup_equals_nested_max, zeta_valuation_trivial v hζ, max_comm, max_left_comm]
      · rw [hF.2.2.1, ← h_t_upper]; exact max_le (le_max_left _ _) hF.2.2.2
      · rw [← hnb, ← h_t_upper]; exact hI.2

theorem main_bound_with_valuation_power (hR : uniform_shift_bound_section_bundle_quotient) (hC : Choice) (hT : choice_nonvanishing) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (hB : height_bounded_by S a (algebraMap K F z) X)
    (h_det_norm_lower_bound : S.base_valuation 2 * X < case_split_companion_value D S.base_valuation S.δ0 a (algebraMap K F z))
    (hmax : ∀ d, case_split_companion_value D (S.w d) (S.δ d) a (algebraMap K F z) ≤ case_split_companion_value D S.base_valuation S.δ0 a (algebraMap K F z))
    (hno : ¬ ∃ q, def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q))
    (h_no_small_deriv : ¬ ∃ q, term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1)
    (lift_zeros_mod_nilpotent : case_split_companion_value D S.base_valuation S.δ0 a (algebraMap K F z) = sup_of_transformed_values D S.base_valuation S.δ0 a) :
    ∃ (g : F) (k : ℕ), 0 < k ∧ S.base_valuation g * norm_sup S.base_valuation a ^ k = case_split_companion_value D S.base_valuation S.δ0 a (algebraMap K F z) ∧
      ∀ d, S.w d g * norm_sup (S.w d) a ^ k ≤ max (case_split_companion_value D (S.w d) (S.δ d) a (algebraMap K F z)) (S.base_valuation 2 * X) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h3 := pairwise_max_valuation_equals_opaque_norm S.base_valuation a hs.ne z hz h_no_small_deriv
  obtain ⟨drop_first_var_aeval, transition_matrix_existence⟩ := exists_k_equiv_cyclic_shift D S.base_valuation S.δ0 a
  have hg0 : S.base_valuation (select_derivation_by_valuation_comparison D S.base_valuation S.δ0 (four_permutations drop_first_var_aeval a)) * norm_sup S.base_valuation a = case_split_companion_value D S.base_valuation S.δ0 a (algebraMap K F z) := by
    rw [lift_zeros_mod_nilpotent, transition_matrix_existence, valuation_factorization_via_selection, valuation_invariant_under_cyclic_permutation, mul_comm]
  refine ⟨select_derivation_by_valuation_comparison D S.base_valuation S.δ0 (four_permutations drop_first_var_aeval a), 1, one_pos, by rw [pow_one]; exact hg0, ?_⟩
  have mul_support_subset := max_bound S a _ X hB hno h_no_small_deriv
  refine le_of_tendsto_const S a (fun d => max (case_split_companion_value D (S.w d) (S.δ d) a (algebraMap K F z)) (S.base_valuation 2 * X)) _ 1 ?_
  intro d
  obtain ⟨q, hq⟩ := existence_of_matching_companion_value_index hC hT K F D S a z hz hs hno h_no_small_deriv d
  obtain ⟨c, m, ⟨k, rfl⟩, hE, hc, norm_sq_le_bound, hT', hW⟩ := existence_of_good_transform hR K F D S a z hz hs h3 q drop_first_var_aeval
  have hu : ∀ v : Valuation F Γ, v (algebraMap K F z ^ m) = 1 := fun v => by
    rw [map_pow, zeta_valuation_trivial v hζ, one_pow]
  obtain ⟨H, one_le_h, h_coeff_vanishes_4⟩ := existence_of_correction_element S a (four_permutations drop_first_var_aeval a) _ _ (hu _) (fun _ => hu _) hE hc (norm_sq_le_bound _)
    (fun _ => norm_sq_le_bound _) hT' hW d
  refine ⟨H, ?_, ?_⟩
  · rw [pow_one, one_le_h, hq]
    refine le_trans ?_ (le_max_left _ _)
    unfold sup_of_transformed_values
    exact Finset.le_sup (f := fun k => Le_one_valuation_le_one D (S.w d) (S.δ d) (four_permutations k (permuted_b a (algebraMap K F z) q)))
      (Finset.mem_univ k)
  · have h1 : S.base_valuation (select_derivation_by_valuation_comparison D S.base_valuation S.δ0 (four_permutations drop_first_var_aeval a) - H) * norm_sup S.base_valuation a <
        S.base_valuation (select_derivation_by_valuation_comparison D S.base_valuation S.δ0 (four_permutations drop_first_var_aeval a)) * norm_sup S.base_valuation a :=
      calc _ ≤ _ := h_coeff_vanishes_4
        _ ≤ S.base_valuation 2 * X := mul_le_mul' le_rfl mul_support_subset
        _ < _ := by rw [hg0]; exact h_det_norm_lower_bound
    exact lt_of_mul_lt_mul_right' h1

theorem submodule_x : uniform_shift_bound_section_bundle_quotient → Choice → choice_nonvanishing → ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ),
    z ^ 8 = -1 → sub_equiv_inductive D a → height_bounded_by S a (algebraMap K F z) X →
    S.base_valuation 2 * X < case_split_companion_value D S.base_valuation S.δ0 a (algebraMap K F z) →
    (∀ d, case_split_companion_value D (S.w d) (S.δ d) a (algebraMap K F z) ≤ case_split_companion_value D S.base_valuation S.δ0 a (algebraMap K F z)) →
    ∃ (g : F) (k : ℕ), 0 < k ∧ S.base_valuation g * norm_sup S.base_valuation a ^ k = case_split_companion_value D S.base_valuation S.δ0 a (algebraMap K F z) ∧
      ∀ d, S.w d g * norm_sup (S.w d) a ^ k ≤ max (case_split_companion_value D (S.w d) (S.δ d) a (algebraMap K F z)) (S.base_valuation 2 * X) := by
  intro hR hC hT K F _ _ _ _ _ D S a z X hz hs hB h_det_norm_lower_bound hmax
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  by_cases r_nonneg : ∃ q, def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q)
  · obtain ⟨q, hq⟩ := r_nonneg
    have lift_zeros_mod_nilpotent := ((hC K F D S.base_valuation S.δ0 a _ S.small S.alpha_idempotent_on_projection hζ hs q).2 hq).2.1
    by_cases h_intro_hypothesis : def_valuation_family_main_theorem_10 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q) ≤
      (S.base_valuation 2 * (term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) * pair_sup D S.base_valuation (permuted_b a (algebraMap K F z) q)) ^ 2) ^ 2
    · rw [conditional_bound_or_sup, if_pos h_intro_hypothesis] at lift_zeros_mod_nilpotent
      exact exists_g_k_with_valuation_bound hR hC hT K F D S a z X hz hs hB h_det_norm_lower_bound hmax q hq h_intro_hypothesis lift_zeros_mod_nilpotent
    · rw [conditional_bound_or_sup, if_neg h_intro_hypothesis] at lift_zeros_mod_nilpotent
      exact existence_of_element_with_valuation_bound hR hC hT K F D S a z X hz hs hB h_det_norm_lower_bound hmax q hq h_intro_hypothesis lift_zeros_mod_nilpotent
  · by_cases h2 : ∃ q, term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1
    · have lift_zeros_mod_nilpotent : case_split_companion_value D S.base_valuation S.δ0 a (algebraMap K F z) = sup_of_transformed_values D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) h2.choose) := by
        rw [case_split_companion_value, dif_neg r_nonneg, dif_pos h2]
      exact existence_of_power_bound_element hR hC hT K F D S a z X hz hs hB h_det_norm_lower_bound hmax r_nonneg h2.choose h2.choose_spec lift_zeros_mod_nilpotent
    · have lift_zeros_mod_nilpotent : case_split_companion_value D S.base_valuation S.δ0 a (algebraMap K F z) = sup_of_transformed_values D S.base_valuation S.δ0 a := by
        rw [case_split_companion_value, dif_neg r_nonneg, dif_neg h2]
      exact main_bound_with_valuation_power hR hC hT K F D S a z X hz hs hB h_det_norm_lower_bound hmax r_nonneg h2 lift_zeros_mod_nilpotent

end valuation_order_invariance_and_selection

theorem valuation_order_invariance_and_selection : valuation_family_structure choice_dominance := by
  intro hR hC hT K F _ _ _ _ _ D S a z X hz hs hB h_det_norm_lower_bound hmax
  obtain ⟨g, k, hk, hg, hd⟩ := valuation_order_invariance_and_selection.submodule_x hR hC hT K F D S a z X hz hs hB h_det_norm_lower_bound hmax
  have specialized_chart_implication : valuation_int_part (S.base_valuation 2 * X) = 0 := by
    have h2 : valuation_int_part (S.base_valuation 2) = 0 := S.valuation_int_zero 2
    have hX : valuation_int_part X = 0 := hB.2.1
    by_cases h : S.base_valuation 2 = 0
    · simp [h, valuation_int_part]
    · have hm : S.base_valuation 2 * X ≠ 0 := mul_ne_zero h hB.1
      unfold valuation_int_part at h2 hX ⊢
      rw [dif_neg h] at h2
      rw [dif_neg hB.1] at hX
      rw [dif_neg hm]
      have : WithZero.unzero hm = WithZero.unzero h * WithZero.unzero hB.1 := by
        apply WithZero.coe_injective; simp
      rw [this, toAdd_mul]
      simp only [ofLex_add, Prod.snd_add, neg_add] at *
      omega
  rw [← hg] at h_det_norm_lower_bound hmax ⊢
  exact valuation_order_invariance_and_selection.negation_and_uniform_e_under_zero_tail S a hs.ne _ _ g k hk specialized_chart_implication h_det_norm_lower_bound hmax hd

end bounded_height_framework.valuation_family_main_theorem
