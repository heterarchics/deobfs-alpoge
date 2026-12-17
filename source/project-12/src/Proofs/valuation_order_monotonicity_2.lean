import Proofs.diophantine_valuation_bounds

noncomputable section

namespace bounded_height_framework.valuation_family_main_theorem

open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework IntermediateField

namespace valuation_order_monotonicity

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

theorem eq_of_val_and_v_eq {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : log_cubed_bound x = log_cubed_bound y)
    (ho : valuation_int_part x = valuation_int_part y) : x = y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  have h : ofLex (Multiplicative.toAdd x') = ofLex (Multiplicative.toAdd y') :=
    Prod.ext hl (by omega)
  rw [ofLex_inj] at h
  rw [Multiplicative.toAdd.injective h]

theorem rank_mono_x {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : log_cubed_bound x ≤ log_cubed_bound y := by
  have hy : y ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hx) h)
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [log_cubed_bound, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le] at h
  rcases Prod.Lex.le_iff.mp h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

theorem second_component_multiplicative {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : valuation_int_part (x * y) = valuation_int_part x + valuation_int_part y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add]
  ring

theorem valuation_log_zero_product {x y : Γ} (hx : valuation_int_part x = 0) (hy : valuation_int_part y = 0) : valuation_int_part (x * y) = 0 := by
  by_cases h0 : x = 0
  · rw [h0, zero_mul]; simp [valuation_int_part]
  by_cases h1 : y = 0
  · rw [h1, mul_zero]; simp [valuation_int_part]
  rw [second_component_multiplicative h0 h1, hx, hy, add_zero]

theorem valuation_log_zero_max {x y : Γ} (hx : valuation_int_part x = 0) (hy : valuation_int_part y = 0) : valuation_int_part (max x y) = 0 := by
  rcases max_choice x y with h | h <;> rw [h] <;> assumption

theorem char_zero_of_algebra_extension {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    CharZero F :=
  charZero_of_injective_algebraMap (algebraMap K F).injective

theorem between_points_inequality {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) : S.w d 2 = S.base_valuation 2 := by
  have := char_zero_of_algebra_extension (K := K) (F := F)
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  apply eq_of_val_and_v_eq ((Valuation.ne_zero_iff _).mpr h2)
    ((Valuation.ne_zero_iff _).mpr h2) (S.size d 2)
  rw [S.valuation_int_zero, e, S.const]

theorem valuation_of_one_is_zero_valuation_order_monotonicity_2 : log_cubed_bound (1 : Γ) = 0 ∧ valuation_int_part (1 : Γ) = 0 := by
  constructor <;> simp [log_cubed_bound, valuation_int_part] <;> rfl

theorem negative_valuation_implies_less_than_one {γ : Γ} (h : log_cubed_bound γ < 0) : γ < 1 := by
  by_cases h0 : γ = 0
  · rw [h0]; exact zero_lt_one
  · exact gamma_lt_via_norm one_ne_zero (by rw [valuation_of_one_is_zero_valuation_order_monotonicity_2.1]; exact h) h0

theorem nonpositive_valuation_and_zero_implies_le_one {γ : Γ} (hl : log_cubed_bound γ ≤ 0) (ho : valuation_int_part γ = 0) : γ ≤ 1 := by
  rcases hl.lt_or_eq with h | h
  · exact (negative_valuation_implies_less_than_one h).le
  · by_cases h0 : γ = 0
    · rw [h0]; exact zero_le
    · exact (eq_of_val_and_v_eq h0 one_ne_zero (h.trans valuation_of_one_is_zero_valuation_order_monotonicity_2.1.symm)
        (ho.trans valuation_of_one_is_zero_valuation_order_monotonicity_2.2.symm)).le

theorem le_one_implies_nonpositive_valuation {γ : Γ} (h0 : γ ≠ 0) (h : γ ≤ 1) : log_cubed_bound γ ≤ 0 :=
  (rank_mono_x h0 h).trans valuation_of_one_is_zero_valuation_order_monotonicity_2.1.le

theorem strict_weight_bound_transfer {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) {g : F} (h : S.base_valuation g < 1) :
    S.w d g < 1 := by
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero]; exact zero_lt_one
  have h0 : S.base_valuation g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  apply negative_valuation_implies_less_than_one
  rw [S.size]
  exact (valuation_strict_mono_under_equal_image h0 one_ne_zero ((S.valuation_int_zero g).trans valuation_of_one_is_zero_valuation_order_monotonicity_2.2.symm) h).trans_eq
    valuation_of_one_is_zero_valuation_order_monotonicity_2.1

theorem nonstrict_weight_bound_transfer {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) {g : F} (h : S.w d g ≤ 1) :
    S.base_valuation g ≤ 1 := by
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero]; exact zero_le
  apply nonpositive_valuation_and_zero_implies_le_one _ (S.valuation_int_zero g)
  rw [← S.size d]
  exact le_one_implies_nonpositive_valuation ((Valuation.ne_zero_iff _).mpr hg) h

theorem algebra_map_weight_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (c : K)
    (h : S.base_valuation (algebraMap K F c) ≤ 1) : S.w d (algebraMap K F c) ≤ 1 := by
  by_cases hg : algebraMap K F c = 0
  · rw [hg, Valuation.map_zero]; exact zero_le
  apply nonpositive_valuation_and_zero_implies_le_one _ (S.const d c)
  rw [S.size d]
  exact le_one_implies_nonpositive_valuation ((Valuation.ne_zero_iff _).mpr hg) h

theorem shifted_element_weight_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) {g : F} (hg : S.base_valuation g ≤ 1) (c : K)
    (hc : S.base_valuation (g - algebraMap K F c) < 1) (d : S.Dir) : S.w d g ≤ 1 := by
  have h1 : S.base_valuation (algebraMap K F c) ≤ 1 := by
    have := Valuation.map_sub S.base_valuation g (g - algebraMap K F c)
    rw [sub_sub_cancel] at this
    exact this.trans (max_le hg hc.le)
  have h2 := Valuation.map_add (S.w d) (algebraMap K F c) (g - algebraMap K F c)
  rw [add_sub_cancel] at h2
  exact h2.trans (max_le (algebra_map_weight_bound S d c h1) (strict_weight_bound_transfer S d hc).le)

theorem valuation_division_inequality_valuation_order_monotonicity_2 {F : Type} [Field F] (v : Valuation F Γ) {x y : F} (hy : y ≠ 0) :
    v (x / y) ≤ 1 ↔ v x ≤ v y := by
  have boolean_component_weight : v y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  rw [Valuation.map_div]
  exact div_le_one₀ (zero_lt_iff.mpr boolean_component_weight)

theorem ratio_of_distinct_list_elements_in_set {F : Type} [Field F] {L : List F} (p q : Fin L.length) (hpq : p ≠ q) :
    L.get p / L.get q ∈ bounded_integer_span_derivation_valuation_complex 200 L := by
  refine ⟨fun m => if m = p then 1 else if m = q then -1 else 0, fun m => ?_, ?_⟩
  · dsimp only
    split_ifs <;> norm_num
  · rw [Finset.prod_eq_mul p q hpq]
    · simp [hpq.symm, div_eq_mul_inv]
    · intro c _ hc
      simp [hc.1, hc.2]
    · simp
    · simp

theorem sequence_contains_elements {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (k : Fin 4) :
    ∃ h : k.val + 1 < (valuation_family_main_theorem.test_list D δ a ζ).length,
      (valuation_family_main_theorem.test_list D δ a ζ).get ⟨k.val + 1, h⟩ = a k := by
  have hl : 5 ≤ (valuation_family_main_theorem.test_list D δ a ζ).length := by
    simp [valuation_family_main_theorem.test_list]
  refine ⟨by omega, ?_⟩
  fin_cases k <;> simp [valuation_family_main_theorem.test_list]

theorem ratio_of_distinct_tuple_elements_in_set {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) {k i : Fin 4} (h : k ≠ i) :
    a k / a i ∈ valuation_family_main_theorem.closure_set D δ a ζ := by
  obtain ⟨hk, eval2_hom_from_base⟩ := sequence_contains_elements D δ a ζ k
  obtain ⟨hi, block_index_injection⟩ := sequence_contains_elements D δ a ζ i
  rw [← eval2_hom_from_base, ← block_index_injection]
  exact ratio_of_distinct_list_elements_in_set _ _ fun e => h (Fin.ext (by have := Fin.mk.inj_iff.mp e; omega))

theorem derivation_of_ratio_nonzero {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {a : Fin 4 → F} (ha : valuation_family_main_theorem.sub_equiv_inductive D a) {i j : Fin 4} (hij : i ≠ j) :
    D (a i / a j) ≠ 0 := by
  intro h0
  apply ha.coprime_quadruple_derivative_nonzero i j hij
  have e : a i = a i / a j * a j := (div_mul_cancel₀ _ (ha.ne j)).symm
  have hD : D (a i) = a i / a j * D (a j) := by
    conv_lhs => rw [e]
    rw [Derivation.leibniz, h0, smul_zero, add_zero, smul_eq_mul]
  rw [pairwise_wronskian, hD, show a j * (a i / a j * D (a j)) = a i * D (a j) by
    field_simp [ha.ne j], sub_self]

theorem valuation_of_ratio_bounded {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (kernel_nonzero_3 : ∀ k, a k ≠ 0)
    (hS : ¬ row_op_closed_property S a) {i : Fin 4} (hi : S.base_valuation (a i) = norm_sup S.base_valuation a) (d : S.Dir) (k : Fin 4) :
    S.w d (a k / a i) ≤ 1 := by
  simp only [row_op_closed_property, not_exists, not_and, not_forall, not_not] at hS
  obtain ⟨c, hc⟩ := hS i k hi
  refine shifted_element_weight_bound S ?_ c hc d
  rw [valuation_division_inequality_valuation_order_monotonicity_2 _ (kernel_nonzero_3 i), hi]
  exact Finset.le_sup (f := fun i => S.base_valuation (a i)) (Finset.mem_univ k)

theorem edge_preserves_extremal_index {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (a : Fin 4 → F) (ζ : F) {B : Set F}
    (C : Complex 2 K F D B fun δ => valuation_family_main_theorem.closure_set D δ a ζ) (kernel_nonzero_3 : ∀ k, a k ≠ 0) (x y : C.V)
    (d : (C.S x).Dir) (d' : (C.S y).Dir) (he : C.Edge ⟨x, d⟩ ⟨y, d'⟩) (hx : ¬ row_op_closed_property (C.S x) a)
    {i : Fin 4} (hi : (C.S x).base_valuation (a i) = norm_sup (C.S x).base_valuation a) :
    (C.S y).base_valuation (a i) = norm_sup (C.S y).base_valuation a := by
  obtain ⟨-, len, -, hg⟩ := C.edge _ _ he
  have hk : ∀ k, (C.S y).base_valuation (a k) ≤ (C.S y).base_valuation (a i) := by
    intro k
    rw [← valuation_division_inequality_valuation_order_monotonicity_2 _ (kernel_nonzero_3 i)]
    by_cases hki : k = i
    · rw [hki, div_self (kernel_nonzero_3 i), Valuation.map_one]
    apply nonstrict_weight_bound_transfer (C.S y) d'
    exact ((hg _ (ratio_of_distinct_tuple_elements_in_set D _ a ζ hki)).2.2).mp
      (valuation_of_ratio_bounded (C.S x) a kernel_nonzero_3 hx hi d k)
  apply le_antisymm (Finset.le_sup (f := fun k => (C.S y).base_valuation (a k)) (Finset.mem_univ i))
  exact Finset.sup_le fun k _ => hk k

theorem core_complex_has_special_vertex {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (a : Fin 4 → F) (ζ : F) {B : Set F} (C : Complex 2 K F D B fun δ => closure_set D δ a ζ)
    (hC : Core C) (ha : sub_equiv_inductive D a) (hB : le_base D a ⊆ B) : ∃ x, row_op_closed_property (C.S x) a := by
  by_contra hno
  simp only [not_exists] at hno
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty fun k => (C.S C.root).base_valuation (a k)
  have hP : ∀ x, (C.S x).base_valuation (a i) = norm_sup (C.S x).base_valuation a := by
    intro x
    have hcx := C.conn x
    induction hcx with
    | refl => exact hi.symm
    | tail _ hbc ih =>
      obtain ⟨d, d', he⟩ := hbc
      exact edge_preserves_extremal_index a ζ C ha.ne _ _ d d' he (hno _) ih
  obtain ⟨j, hj⟩ := exists_ne i
  obtain ⟨x, d, hlt⟩ := hC.full (a i) (hB ⟨i, i, Or.inl rfl⟩) (a j) (hB ⟨j, j, Or.inl rfl⟩)
    (derivation_of_ratio_nonzero ha hj.symm)
  have hle := valuation_of_ratio_bounded (C.S x) a ha.ne (hno x) (hP x) d j
  rw [valuation_division_inequality_valuation_order_monotonicity_2 _ (ha.ne i)] at hle
  exact absurd hlt (not_lt.mpr hle)

theorem valuation_of_inverse_negates_valuation_order_monotonicity_2 {x : Γ} (hx : x ≠ 0) : valuation_int_part x⁻¹ = -valuation_int_part x := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rw [← WithZero.coe_inv]
  simp only [valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_inv, ofLex_neg,
    Prod.snd_neg]

theorem valuation_of_quotient_zero {x y : Γ} (hx : valuation_int_part x = 0) (hy : valuation_int_part y = 0) : valuation_int_part (x / y) = 0 := by
  rw [div_eq_mul_inv]
  refine valuation_log_zero_product hx ?_
  by_cases h1 : y = 0
  · rw [h1, inv_zero]; simp [valuation_int_part]
  rw [valuation_of_inverse_negates_valuation_order_monotonicity_2 h1, hy, neg_zero]

theorem valuation_of_power_zero {x : Γ} (hx : valuation_int_part x = 0) (n : ℕ) : valuation_int_part (x ^ n) = 0 := by
  induction n with
  | zero =>
    rw [pow_zero, ← WithZero.coe_one]
    simp [valuation_int_part]
    rfl
  | succ n ih => rw [pow_succ]; exact valuation_log_zero_product ih hx

theorem valuation_of_finset_sup_zero {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → Γ)
    (h : ∀ i, valuation_int_part (f i) = 0) : valuation_int_part (s.sup f) = 0 := by
  induction s using Finset.induction_on with
  | empty => show valuation_int_part ⊥ = 0; rw [show (⊥ : Γ) = 0 from rfl]; simp [valuation_int_part]
  | insert b s hb ih => rw [Finset.sup_insert]; exact valuation_log_zero_max (h b) ih

theorem seven_expressions_have_zero_valuation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hw : ∀ g, valuation_int_part (w g) = 0)
    (a : Fin 4 → F) :
    valuation_int_part (def_valuation_family_main_theorem_10 D w δ a) = 0 ∧ valuation_int_part (conditional_bound_or_sup D w δ a) = 0 ∧ valuation_int_part (sup_of_transformed_values D w δ a) = 0 ∧
      valuation_int_part (def_valuation_family_main_theorem_6 D w a) = 0 ∧ valuation_int_part (pair_sup D w a) = 0 ∧ valuation_int_part (extended_model D w δ a 2) = 0 ∧
      valuation_int_part (def_valuation_family_main_theorem_8 D w δ a) = 0 := by
  have hA : ∀ b : Fin 4 → F, valuation_int_part (norm_sup w b) = 0 := fun b =>
    valuation_of_finset_sup_zero _ _ fun i => hw _
  have hep : ∀ b : Fin 4 → F, valuation_int_part (pair_sup D w b) = 0 := fun b =>
    valuation_of_quotient_zero (valuation_of_finset_sup_zero _ _ fun q => hw _) (valuation_of_power_zero (hA b) _)
  have hnn : valuation_int_part (cross_pair_norm D w a) = 0 :=
    valuation_of_quotient_zero (valuation_log_zero_max (hw _) (hw _)) (valuation_of_power_zero (hA a) _)
  have hem : valuation_int_part (term_qmmesj w a) = 0 := valuation_of_quotient_zero (valuation_log_zero_max (hw _) (hw _)) (hA a)
  have hnb : valuation_int_part (term_ajacic w a) = 0 := valuation_of_quotient_zero (hw _) (valuation_of_power_zero (hA a) _)
  have hmn : ∀ k, valuation_int_part (extended_model D w δ a k) = 0 := fun k =>
    valuation_of_quotient_zero (hw _) (valuation_of_power_zero (hA a) _)
  have hjm : valuation_int_part (def_valuation_family_main_theorem_8 D w δ a) = 0 := valuation_of_finset_sup_zero _ _ hmn
  have hpos : valuation_int_part (term_hjnnub D w a) = 0 := by
    unfold term_hjnnub
    refine valuation_of_quotient_zero (valuation_log_zero_product (valuation_of_power_zero (hep a) _)
      (valuation_of_power_zero hnb _)) (valuation_log_zero_product (valuation_of_power_zero hem _) (valuation_log_zero_max hnb ?_))
    exact valuation_log_zero_product (hw _) (valuation_of_power_zero hem _)
  have hz2 : valuation_int_part (def_valuation_family_main_theorem_10 D w δ a) = 0 := by
    unfold def_valuation_family_main_theorem_10
    refine valuation_log_zero_max (valuation_log_zero_max (valuation_of_power_zero (valuation_log_zero_product hnn (hep a)) _) hpos) ?_
    split_ifs
    · exact valuation_of_power_zero (hw _) _
    · simp [valuation_int_part]
  have norm_sq_eq_x : ∀ b : Fin 4 → F, valuation_int_part (Le_one_valuation_le_one D w δ b) = 0 := fun b => by
    unfold Le_one_valuation_le_one
    refine valuation_log_zero_product (hA b) ?_
    split_ifs <;> exact hw _
  have h_val_nonneg_2 : valuation_int_part (sup_of_transformed_values D w δ a) = 0 := valuation_of_finset_sup_zero _ _ fun k => norm_sq_eq_x _
  refine ⟨hz2, ?_, h_val_nonneg_2, valuation_of_quotient_zero (hw _) (valuation_of_power_zero (hA a) _), hep a,
    hmn 2, hjm⟩
  unfold conditional_bound_or_sup
  split_ifs
  · exact valuation_log_zero_product hnn (hep a)
  · exact h_val_nonneg_2

theorem two_expressions_have_zero_valuation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hw : ∀ g, valuation_int_part (w g) = 0) :
    valuation_int_part (case_split_max_value D w δ a ζ) = 0 ∧ valuation_int_part (case_split_companion_value D w δ a ζ) = 0 := by
  have P := seven_expressions_have_zero_valuation D w δ hw
  constructor
  · unfold case_split_max_value
    split_ifs with h1 h2
    · exact (P _).1
    · exact valuation_of_power_zero (valuation_log_zero_max (valuation_log_zero_product (P _).2.2.2.1 (P a).2.2.2.2.1)
        (valuation_of_power_zero (P _).2.2.2.2.2.1 _)) _
    · exact valuation_of_power_zero (valuation_log_zero_max (P a).2.2.2.2.1 (P a).2.2.2.2.2.2) _
  · unfold case_split_companion_value
    split_ifs with h1 h2
    · exact (P _).2.1
    · exact (P _).2.2.1
    · exact (P a).2.2.1

theorem same_log_ordering_implies_le {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : log_cubed_bound x = log_cubed_bound y)
    (ho : valuation_int_part y ≤ valuation_int_part x) : x ≤ y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le]
  exact Prod.Lex.le_iff.mpr (Or.inr ⟨hl, by omega⟩)

theorem complex_has_maximal_vertex {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {B : Set F} {T : (F → F) → Set F} (C : Complex 2 K F D B T) (pair_zero_eq_encode_decode_state : C.V → Γ)
    (fd : ∀ x, (C.S x).Dir → Γ) (h0 : ∀ x, pair_zero_eq_encode_decode_state x ≠ 0 ∧ valuation_int_part (pair_zero_eq_encode_decode_state x) = 0)
    (hd : ∀ x d, fd x d ≠ 0 ∧ log_cubed_bound (fd x d) = log_cubed_bound (pair_zero_eq_encode_decode_state x))
    (he : ∀ e e' : (Σ x, (C.S x).Dir), C.Edge e e' → valuation_int_part (fd e.1 e.2) < 0 →
      log_cubed_bound (fd e.1 e.2) < log_cubed_bound (fd e'.1 e'.2))
    (hn : ∀ x d, (∀ e', ¬ C.Edge ⟨x, d⟩ e') → 0 ≤ valuation_int_part (fd x d)) :
    ∃ x₀, ∀ x, pair_zero_eq_encode_decode_state x ≤ pair_zero_eq_encode_decode_state x₀ ∧ ∀ d, fd x d ≤ pair_zero_eq_encode_decode_state x₀ := by
  have := C.finite
  have : Nonempty C.V := ⟨C.root⟩
  obtain ⟨x₀, hx₀⟩ := Finite.exists_max (fun x => log_cubed_bound (pair_zero_eq_encode_decode_state x))
  have rational_in_zmultiples_implies_zero : ∀ x, pair_zero_eq_encode_decode_state x ≤ pair_zero_eq_encode_decode_state x₀ := by
    intro x
    rcases (hx₀ x).lt_or_eq with h | h
    · exact (gamma_lt_via_norm (h0 x₀).1 h (h0 x).1).le
    · exact (eq_of_val_and_v_eq (h0 x).1 (h0 x₀).1 h (by rw [(h0 x).2, (h0 x₀).2])).le
  refine ⟨x₀, fun x => ⟨rational_in_zmultiples_implies_zero x, fun d => ?_⟩⟩
  have hle : log_cubed_bound (fd x d) ≤ log_cubed_bound (pair_zero_eq_encode_decode_state x₀) := by rw [(hd x d).2]; exact hx₀ x
  rcases hle.lt_or_eq with h | h
  · exact (gamma_lt_via_norm (h0 x₀).1 h (hd x d).1).le
  · have specialized_chart_implication : 0 ≤ valuation_int_part (fd x d) := by
      by_cases hE : ∃ e', C.Edge ⟨x, d⟩ e'
      · obtain ⟨e', coroot_commutes_with_other_e⟩ := hE
        by_contra hneg
        have h1 : log_cubed_bound (fd x d) < log_cubed_bound (fd e'.1 e'.2) := he ⟨x, d⟩ e' coroot_commutes_with_other_e (not_le.mp hneg)
        have h2 : log_cubed_bound (fd e'.1 e'.2) ≤ log_cubed_bound (pair_zero_eq_encode_decode_state x₀) := by rw [(hd e'.1 e'.2).2]; exact hx₀ e'.1
        linarith
      · exact hn x d fun e' coroot_commutes_with_other_e => hE ⟨e', coroot_commutes_with_other_e⟩
    exact same_log_ordering_implies_le (hd x d).1 (h0 x₀).1 h (by rw [(h0 x₀).2]; exact specialized_chart_implication)

theorem valuation_transform_under_negation {F : Type} [Field F] {w w' : Valuation F Γ} {g : F} {x x' : Γ}
    {len : ℝ} (hx : x = w g) (hx' : x' = w' g) (ho : valuation_int_part (w' g) = -valuation_int_part (w g))
    (hl : log_cubed_bound (w' g) = log_cubed_bound (w g) - len * valuation_int_part (w g)) :
    (x' = 0 ↔ x = 0) ∧ valuation_int_part x' = -valuation_int_part x ∧ log_cubed_bound x' = log_cubed_bound x - len * valuation_int_part x := by
  subst hx hx'
  exact ⟨by simp only [Valuation.zero_iff], ho, hl⟩

theorem edge_valuation_negation_and_log_shift (hM : valuation_comparison_property) {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (a : Fin 4 → F) (ζ : F) {B : Set F}
    (C : Complex 2 K F D B fun δ => closure_set D δ a ζ) (hz : ζ ^ 8 = -1) (ha : sub_equiv_inductive D a)
    (e e' : Σ x, (C.S x).Dir) (h : C.Edge e e') : ∃ len : ℝ, 0 < len ∧
    ((case_split_max_value D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) a ζ = 0 ↔
        case_split_max_value D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a ζ = 0) ∧
      valuation_int_part (case_split_max_value D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) a ζ) =
        -valuation_int_part (case_split_max_value D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a ζ) ∧
      log_cubed_bound (case_split_max_value D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) a ζ) =
        log_cubed_bound (case_split_max_value D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a ζ) -
          len * valuation_int_part (case_split_max_value D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a ζ)) ∧
    ((case_split_companion_value D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) a ζ = 0 ↔
        case_split_companion_value D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a ζ = 0) ∧
      valuation_int_part (case_split_companion_value D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) a ζ) =
        -valuation_int_part (case_split_companion_value D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a ζ) ∧
      log_cubed_bound (case_split_companion_value D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) a ζ) =
        log_cubed_bound (case_split_companion_value D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a ζ) -
          len * valuation_int_part (case_split_companion_value D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a ζ)) := by
  have : CharZero F := char_zero_of_algebra_extension (K := K) (F := F)
  obtain ⟨hδ, len, hlen, hg⟩ := C.edge e e' h
  rw [← hδ]
  obtain ⟨hf, -⟩ := hM K F D ((C.S e.1).w e.2) ((C.S e'.1).w e'.2) ((C.S e.1).δ e.2) a ζ hz ha
    (fun g hg' => (hg g hg').2.2)
  obtain ⟨g1, hg1, h1, h_coeff_eq_9⟩ := hf _ (Set.mem_insert _ _)
  obtain ⟨g2, hg2, h2, h2'⟩ := hf _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  exact ⟨len, hlen, valuation_transform_under_negation h1 h_coeff_eq_9 (hg g1 hg1).1 (hg g1 hg1).2.1,
    valuation_transform_under_negation h2 h2' (hg g2 hg2).1 (hg g2 hg2).2.1⟩

theorem terminal_vertex_nonneg_valuation (hF : choice_nonneg_valuation) (hE : choice_nonneg_extended) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (a : Fin 4 → F) (z : K)
    {B : Set F} (C : Complex 2 K F D B fun δ => closure_set D δ a (algebraMap K F z))
    (hz : z ^ 8 = -1) (ha : sub_equiv_inductive D a) (hm : max_valuation_uniform K a) (hB : le_base D a ⊆ B) (x : C.V)
    (d : (C.S x).Dir) (hd : ∀ e', ¬ C.Edge ⟨x, d⟩ e') :
    0 ≤ valuation_int_part (case_split_max_value D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)) ∧
      0 ≤ valuation_int_part (case_split_companion_value D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)) := by
  rcases C.kinds x d with h | h | ⟨n, hn, h⟩
  · exact absurd h fun ⟨e', coroot_commutes_with_other_e⟩ => hd e' coroot_commutes_with_other_e
  · obtain ⟨h1, h2, -⟩ := hF K F D (C.S x) a z 1 hz ha d B hB h
    exact ⟨h1, h2⟩
  · obtain ⟨h1, h2, -⟩ := hE K F D (C.S x) a z 1 hz ha hm d n hn h
    exact ⟨h1, h2⟩

theorem two_in_transition_set {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) :
    (2 : F) ∈ closure_set D δ a ζ := by
  have hlen : 0 < (test_list D δ a ζ).length := by simp [test_list]
  refine ⟨Pi.single ⟨0, hlen⟩ 1, fun i => ?_, ?_⟩
  · by_cases h : i = ⟨0, hlen⟩
    · subst h; simp
    · simp [h]
  · rw [Finset.prod_eq_single ⟨0, hlen⟩]
    · rw [Pi.single_eq_same, zpow_one]; simp [test_list]
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem two_equals_root {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (a : Fin 4 → F) (ζ : F) {B : Set F}
    (C : Complex 2 K F D B fun δ => closure_set D δ a ζ) (x : C.V) :
    (C.S x).base_valuation 2 = (C.S C.root).base_valuation 2 := by
  have := char_zero_of_algebra_extension (K := K) (F := F)
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have e2 : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  have hc := C.conn x
  induction hc with
  | refl => rfl
  | @tail b c _ hbc ih =>
    obtain ⟨d, d', he⟩ := hbc
    rw [← ih, ← between_points_inequality (C.S c) d', ← between_points_inequality (C.S b) d]
    obtain ⟨-, len, -, H⟩ := C.edge ⟨b, d⟩ ⟨c, d'⟩ he
    obtain ⟨-, hl, -⟩ := H 2 (two_in_transition_set D _ a ζ)
    have ho : ∀ (y : C.V) (d : (C.S y).Dir), valuation_int_part ((C.S y).w d 2) = 0 := fun y d => by
      rw [e2, (C.S y).const]
    apply eq_of_val_and_v_eq ((Valuation.ne_zero_iff _).mpr h2) ((Valuation.ne_zero_iff _).mpr h2)
    · simp only at hl
      rw [hl, ho b d]; simp
    · rw [ho c d', ho b d]

theorem zero_valuation_element_has_sqrt {γ : Γ} (h0 : γ ≠ 0) (specialized_chart_implication : valuation_int_part γ = 0) :
    ∃ X : Γ, X ≠ 0 ∧ valuation_int_part X = 0 ∧ X ^ 2 = γ := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have h2 : (ofLex (Multiplicative.toAdd g)).2 = 0 := by
    simp only [valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at specialized_chart_implication
    omega
  refine ⟨((Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd g)).1 / 2, (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ), WithZero.coe_ne_zero, ?_, ?_⟩
  · simp only [valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_ofAdd,
      ofLex_toLex, neg_zero]
  · rw [sq, ← WithZero.coe_mul, WithZero.coe_inj]
    apply Multiplicative.toAdd.injective
    apply ofLex_inj.mp
    rw [toAdd_mul, ofLex_add, toAdd_ofAdd, ofLex_toLex]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add]
      ring
    · simp only [Prod.snd_add, h2, add_zero]

theorem graph_property_propagation_valuation_order_monotonicity_2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {B : Set F} {T : (F → F) → Set F} (C : Complex 2 K F D B T) (P : C.V → Prop) (x₁ : C.V)
    (h1 : P x₁) (reduce_polynomial_identity_to_S : ∀ x d y d', P x → C.Edge ⟨x, d⟩ ⟨y, d'⟩ → P y) : ∀ x, P x := by
  have hiff : ∀ y z,
      Relation.ReflTransGen (fun y z : C.V => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) y z →
      (P y ↔ P z) := by
    intro y z h
    induction h with
    | refl => exact Iff.rfl
    | tail _ hbc ih =>
      obtain ⟨d, d', he⟩ := hbc
      exact ih.trans ⟨fun hb => reduce_polynomial_identity_to_S _ d _ d' hb he,
        fun hc => reduce_polynomial_identity_to_S _ d' _ d hc (C.symm _ _ he)⟩
  have bounded_integral_power_and_root : P C.root := (hiff _ _ (C.conn x₁)).mpr h1
  intro x
  exact (hiff _ _ (C.conn x)).mp bounded_integral_power_and_root


theorem chain_to_top_predicate_implies_main_result : top_predicate_derivation := by
  intro h_intro_26 h_intro_var_18 h_intro_44 h_indep_pair_5 h_param_9 h_approx_monotone K F _ _ _ _ _ D a z B C hz ha h_ultrafilter_empty hB construction_bound
  have hCF : CharZero F := char_zero_of_algebra_extension (K := K) (F := F)
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨x₀, hx₀⟩ := complex_has_maximal_vertex C
    (fun x => case_split_max_value D (C.S x).base_valuation (C.S x).δ0 a (algebraMap K F z))
    (fun x d => case_split_max_value D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z))
    (fun x => ⟨(h_intro_26 K F D (C.S x) a z 1 hz ha).1,
      (two_expressions_have_zero_valuation D (C.S x).base_valuation (C.S x).δ0 a _ (C.S x).valuation_int_zero).1⟩)
    (fun x d => ⟨((h_intro_26 K F D (C.S x) a z 1 hz ha).2 d).1,
      ((h_intro_26 K F D (C.S x) a z 1 hz ha).2 d).2.1⟩)
    (fun e e' h hneg => by
      obtain ⟨len, hlen, ⟨-, -, hl⟩, -⟩ := edge_valuation_negation_and_log_shift h_approx_monotone a _ C hz' ha e e' h
      have h_not_ge : ((valuation_int_part (case_split_max_value D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a (algebraMap K F z)) : ℤ) : ℝ)
          < 0 := by exact_mod_cast hneg
      rw [hl]
      have := mul_neg_of_pos_of_neg hlen h_not_ge
      linarith)
    (fun x d h => (terminal_vertex_nonneg_valuation h_indep_pair_5 h_param_9 a z C hz ha h_ultrafilter_empty hB x d h).1)
  obtain ⟨X, h_log_height_nonneg_3, valuation_has_sqrt, hX2⟩ := zero_valuation_element_has_sqrt (h_intro_26 K F D (C.S x₀) a z 1 hz ha).1
    (two_expressions_have_zero_valuation D (C.S x₀).base_valuation (C.S x₀).δ0 a _ (C.S x₀).valuation_int_zero).1
  have h_l1_norm_height : ∀ x, height_bounded_by (C.S x) a (algebraMap K F z) X := fun x =>
    ⟨h_log_height_nonneg_3, valuation_has_sqrt, by rw [hX2]; exact (hx₀ x).1, fun d => by rw [hX2]; exact (hx₀ x).2 d⟩
  obtain ⟨witt_index_inl, hxm⟩ := core_complex_has_special_vertex a (algebraMap K F z) C construction_bound ha hB
  obtain ⟨T, ht_def⟩ : ∃ T, T = (C.S C.root).base_valuation 2 * X := ⟨_, rfl⟩
  have left_factor_ne_zero : (C.S C.root).base_valuation 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have valuation_subring_integral_2 : T ≠ 0 := by rw [ht_def]; exact mul_ne_zero left_factor_ne_zero h_log_height_nonneg_3
  have h_valuation_int_part_pos : valuation_int_part T = 0 := by rw [ht_def]; exact valuation_log_zero_product ((C.S C.root).valuation_int_zero 2) valuation_has_sqrt
  have eval_nonzero_4 : ∀ x, (C.S x).base_valuation 2 * X = T := fun x => by rw [ht_def, two_equals_root a _ C x]
  have h_poly_ideal : ∀ x d, (C.S x).w d 2 * X = T := fun x d => by rw [between_points_inequality (C.S x) d, eval_nonzero_4]
  have valuation_int_part_zero_3 : ∀ x, valuation_int_part (case_split_companion_value D (C.S x).base_valuation (C.S x).δ0 a (algebraMap K F z)) = 0 := fun x =>
    (two_expressions_have_zero_valuation D (C.S x).base_valuation (C.S x).δ0 a _ (C.S x).valuation_int_zero).2
  have hN : ∀ x d, log_cubed_bound (max (case_split_companion_value D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)) T) =
      log_cubed_bound (max (case_split_companion_value D (C.S x).base_valuation (C.S x).δ0 a (algebraMap K F z)) T) := fun x d => by
    have := h_intro_var_18 K F D (C.S x) a z X hz ha (h_l1_norm_height x) d
    rw [eval_nonzero_4 x] at this
    exact this
  have ideal_ne_bot : ∀ x, max (case_split_companion_value D (C.S x).base_valuation (C.S x).δ0 a (algebraMap K F z)) T ≠ 0 := fun x =>
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr valuation_subring_integral_2) (le_max_right _ _))
  have eval_grid_nonzero : ∀ x d, max (case_split_companion_value D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)) T ≠ 0 :=
    fun x d => ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr valuation_subring_integral_2) (le_max_right _ _))
  obtain ⟨x₁, hx₁⟩ := complex_has_maximal_vertex C
    (fun x => max (case_split_companion_value D (C.S x).base_valuation (C.S x).δ0 a (algebraMap K F z)) T)
    (fun x d => max (case_split_companion_value D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)) T)
    (fun x => ⟨ideal_ne_bot x, valuation_log_zero_max (valuation_int_part_zero_3 x) h_valuation_int_part_pos⟩)
    (fun x d => ⟨eval_grid_nonzero x d, hN x d⟩)
    (fun e e' h hneg => by
      obtain ⟨len, hlen, -, norm_nonneg_z, -, hl⟩ := edge_valuation_negation_and_log_shift h_approx_monotone a _ C hz' ha e e' h
      rcases max_choice (case_split_companion_value D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a (algebraMap K F z)) T
        with hm | hm
      · rw [hm] at hneg ⊢
        have kernel_nonzero_3 : case_split_companion_value D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a (algebraMap K F z) ≠ 0 := by
          intro h0; rw [h0] at hneg; simp [valuation_int_part] at hneg
        have hne' : case_split_companion_value D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) a (algebraMap K F z) ≠ 0 :=
          fun h0 => kernel_nonzero_3 (norm_nonneg_z.mp h0)
        have h_not_ge : ((valuation_int_part (case_split_companion_value D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a (algebraMap K F z)) : ℤ) : ℝ)
            < 0 := by exact_mod_cast hneg
        have := mul_neg_of_pos_of_neg hlen h_not_ge
        refine lt_of_lt_of_le ?_ (rank_mono_x hne' (le_max_left _ T))
        rw [hl]
        linarith
      · rw [hm, h_valuation_int_part_pos] at hneg
        exact absurd hneg (lt_irrefl 0))
    (fun x d h => by
      rcases max_choice (case_split_companion_value D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)) T with hm | hm
      · rw [hm]; exact (terminal_vertex_nonneg_valuation h_indep_pair_5 h_param_9 a z C hz ha h_ultrafilter_empty hB x d h).2
      · rw [hm, h_valuation_int_part_pos])
  have hTop : ∀ x, case_split_companion_value D (C.S x).base_valuation (C.S x).δ0 a (algebraMap K F z) ≤ T ∧
      ∀ d, case_split_companion_value D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z) ≤ T := by
    by_cases hle : case_split_companion_value D (C.S x₁).base_valuation (C.S x₁).δ0 a (algebraMap K F z) ≤ T
    · have hg : max (case_split_companion_value D (C.S x₁).base_valuation (C.S x₁).δ0 a (algebraMap K F z)) T = T :=
        max_eq_right hle
      intro x
      refine ⟨le_trans (le_max_left _ T) (le_of_le_of_eq (hx₁ x).1 hg),
        fun d => le_trans (le_max_left _ T) (le_of_le_of_eq ((hx₁ x).2 d) hg)⟩
    · exfalso
      replace hle := not_le.mp hle
      have h_compact_support_exists : ∀ x, T < case_split_companion_value D (C.S x).base_valuation (C.S x).δ0 a (algebraMap K F z) →
          max (case_split_companion_value D (C.S x).base_valuation (C.S x).δ0 a (algebraMap K F z)) T =
            max (case_split_companion_value D (C.S x₁).base_valuation (C.S x₁).δ0 a (algebraMap K F z)) T →
          ¬ row_op_closed_property (C.S x) a ∧ ∀ d, case_split_companion_value D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z) =
            case_split_companion_value D (C.S x).base_valuation (C.S x).δ0 a (algebraMap K F z) := by
        intro x hlt heq
        have hg : max (case_split_companion_value D (C.S x).base_valuation (C.S x).δ0 a (algebraMap K F z)) T =
            case_split_companion_value D (C.S x).base_valuation (C.S x).δ0 a (algebraMap K F z) := max_eq_left hlt.le
        refine h_intro_44 K F D (C.S x) a z X hz ha (h_l1_norm_height x) (by rw [eval_nonzero_4 x]; exact hlt) (fun d => ?_)
        calc case_split_companion_value D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)
            ≤ max (case_split_companion_value D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)) T := le_max_left _ _
          _ ≤ max (case_split_companion_value D (C.S x₁).base_valuation (C.S x₁).δ0 a (algebraMap K F z)) T := (hx₁ x).2 d
          _ = case_split_companion_value D (C.S x).base_valuation (C.S x).δ0 a (algebraMap K F z) := by rw [← heq, hg]
      have cubic_diophantine_bound_for_helper_fn := graph_property_propagation_valuation_order_monotonicity_2 C
        (fun x => T < case_split_companion_value D (C.S x).base_valuation (C.S x).δ0 a (algebraMap K F z) ∧
          max (case_split_companion_value D (C.S x).base_valuation (C.S x).δ0 a (algebraMap K F z)) T =
            max (case_split_companion_value D (C.S x₁).base_valuation (C.S x₁).δ0 a (algebraMap K F z)) T)
        x₁ ⟨hle, rfl⟩ (fun x d y d' hP h => by
          obtain ⟨-, cubic_diophantine_bound_for_helper_fn⟩ := h_compact_support_exists x hP.1 hP.2
          obtain ⟨len, hlen, -, norm_nonneg_z, specialized_chart_implication, hl⟩ :=
            edge_valuation_negation_and_log_shift h_approx_monotone a _ C hz' ha ⟨x, d⟩ ⟨y, d'⟩ h
          dsimp only at norm_nonneg_z specialized_chart_implication hl
          have hed := cubic_diophantine_bound_for_helper_fn d
          have h_eval_ne_zero_6 : case_split_companion_value D (C.S x).base_valuation (C.S x).δ0 a (algebraMap K F z) ≠ 0 :=
            ne_of_gt (lt_of_le_of_lt zero_le hP.1)
          have h_valuation_zero_4 : valuation_int_part (case_split_companion_value D ((C.S y).w d') ((C.S y).δ d') a (algebraMap K F z)) = 0 := by
            rw [specialized_chart_implication, hed, valuation_int_part_zero_3 x, neg_zero]
          have hl' : log_cubed_bound (case_split_companion_value D ((C.S y).w d') ((C.S y).δ d') a (algebraMap K F z)) =
              log_cubed_bound (case_split_companion_value D (C.S x).base_valuation (C.S x).δ0 a (algebraMap K F z)) := by
            rw [hl, hed, valuation_int_part_zero_3 x]; simp
          have hne' : case_split_companion_value D ((C.S y).w d') ((C.S y).δ d') a (algebraMap K F z) ≠ 0 := by
            intro h0; exact h_eval_ne_zero_6 (hed ▸ norm_nonneg_z.mp h0)
          have hlt' : T < case_split_companion_value D ((C.S y).w d') ((C.S y).δ d') a (algebraMap K F z) :=
            gamma_lt_via_norm hne' (by
              rw [hl']; exact valuation_strict_mono_under_equal_image valuation_subring_integral_2 h_eval_ne_zero_6 (by rw [h_valuation_int_part_pos, valuation_int_part_zero_3 x]) hP.1) valuation_subring_integral_2
          have h_log_cubed_eq_13 : log_cubed_bound (max (case_split_companion_value D (C.S y).base_valuation (C.S y).δ0 a (algebraMap K F z)) T) =
              log_cubed_bound (case_split_companion_value D (C.S x).base_valuation (C.S x).δ0 a (algebraMap K F z)) := by
            rw [← hN y d', max_eq_left hlt'.le, hl']
          have h_max_eval_eq : max (case_split_companion_value D (C.S y).base_valuation (C.S y).δ0 a (algebraMap K F z)) T =
              max (case_split_companion_value D (C.S x).base_valuation (C.S x).δ0 a (algebraMap K F z)) T :=
            eq_of_val_and_v_eq (ideal_ne_bot y) (ideal_ne_bot x) (by rw [h_log_cubed_eq_13, max_eq_left hP.1.le])
              (by rw [valuation_log_zero_max (valuation_int_part_zero_3 y) h_valuation_int_part_pos, valuation_log_zero_max (valuation_int_part_zero_3 x) h_valuation_int_part_pos])
          refine ⟨?_, h_max_eval_eq.trans hP.2⟩
          by_contra hn
          replace hn := not_lt.mp hn
          rw [max_eq_right hn, max_eq_left hP.1.le] at h_max_eval_eq
          exact absurd h_max_eval_eq (ne_of_lt hP.1))
      exact (h_compact_support_exists witt_index_inl (cubic_diophantine_bound_for_helper_fn witt_index_inl).1 (cubic_diophantine_bound_for_helper_fn witt_index_inl).2).1 hxm
  refine ⟨⟨witt_index_inl, hxm⟩, X, ⟨x₀, ?_⟩, fun x hx => ?_⟩
  · exact ⟨h_l1_norm_height x₀, hX2.symm, by rw [eval_nonzero_4 x₀]; exact (hTop x₀).1,
      fun d => by rw [h_poly_ideal x₀ d]; exact (hTop x₀).2 d⟩
  · exact ⟨h_l1_norm_height x, hx, by rw [eval_nonzero_4 x]; exact (hTop x).1, fun d => by rw [h_poly_ideal x d]; exact (hTop x).2 d⟩

end valuation_order_monotonicity

theorem valuation_order_monotonicity : top_predicate_derivation := by
  exact valuation_order_monotonicity.chain_to_top_predicate_implies_main_result

end bounded_height_framework.valuation_family_main_theorem
