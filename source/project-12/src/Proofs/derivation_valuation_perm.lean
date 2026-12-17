import Proofs.polynomial_valuation_dichotomy

noncomputable section

namespace bounded_height_framework.valuation_dichotomy_main

open bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework Polynomial Equiv
open Classical

namespace main_result_loc_implies_prop_a

theorem le_one_implies_fst_nonpos {γ : Γ} (h0 : γ ≠ 0) (h1 : γ ≤ 1) : log_cubed_bound γ ≤ 0 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hx : x ≤ 1 := WithZero.coe_le_one.mp h1
  simp only [log_cubed_bound, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  have : Multiplicative.toAdd x ≤ 0 := hx
  rcases (Prod.Lex.le_iff).mp this with h | ⟨h, _⟩
  · exact le_of_lt h
  · exact le_of_eq h

theorem valuation_conditions_imply_le_one {γ : Γ} (h0 : γ ≠ 0) (hl : log_cubed_bound γ ≤ 0) (ho : valuation_int_part γ = 0) : γ ≤ 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at hl ho
  refine WithZero.coe_le_one.mpr ?_
  show Multiplicative.toAdd x ≤ 0
  rcases hl.lt_or_eq with h | h
  · exact (Prod.Lex.le_iff).mpr (Or.inl h)
  · exact (Prod.Lex.le_iff).mpr (Or.inr ⟨h, le_of_eq ho⟩)

theorem derivation_existence_positive {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex p K F D) {g : F} (hg : S.base_valuation g ≤ 1)
    (hc : ∀ c : K, ¬ S.base_valuation (g - algebraMap K F c) < 1) : ∃ d, 0 < valuation_int_part (S.w d g) := by
  by_contra kernel_nonzero_3
  simp only [not_exists, not_lt] at kernel_nonzero_3
  have permuted_u_nonzero : g ≠ 0 := by
    rintro rfl
    exact hc 0 (by simp)
  have hfin : (Function.support fun d => valuation_int_part (S.w d g)).Finite := S.fin g
  have cubic_diophantine_bound_for_helper_fn : ∀ d, valuation_int_part (S.w d g) = 0 := by
    have hs := S.sum g
    rw [finsum_eq_sum _ hfin] at hs
    have hz := (Finset.sum_eq_zero_iff_of_nonpos (fun d _ => kernel_nonzero_3 d)).mp hs
    intro d
    by_contra h
    exact h (hz d (by simpa using h))
  have hle : ∀ d, S.w d g ≤ 1 := fun d =>
    valuation_conditions_imply_le_one ((S.w d).ne_zero_iff.mpr permuted_u_nonzero)
      (by rw [S.size]; exact le_one_implies_fst_nonpos ((S.base_valuation).ne_zero_iff.mpr permuted_u_nonzero) hg) (cubic_diophantine_bound_for_helper_fn d)
  obtain ⟨c, hc'⟩ := S.regular g hle
  exact hc c hc'

theorem derivation_ratio_positive {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (u : Fin 4 → F) (hm : row_op_closed_property u S) :
    ∃ i j d, S.base_valuation (u i) = norm_sup S.base_valuation u ∧ 0 < valuation_int_part (S.w d (u j / u i)) := by
  obtain ⟨i, j, hi, hc⟩ := hm
  have membership_implies_cauchy : u i ≠ 0 := by
    intro h
    apply hc 0
    simp [h]
  have hle : S.base_valuation (u j / u i) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr ((S.base_valuation).ne_zero_iff.mpr membership_implies_cauchy)), hi]
    exact Finset.le_sup (f := fun k => S.base_valuation (u k)) (Finset.mem_univ j)
  obtain ⟨d, hd⟩ := derivation_existence_positive S hle hc
  exact ⟨i, j, d, hi, hd⟩

def double_swap_perm : Perm (Fin 4) := swap 0 2 * swap 1 3

theorem max_valuation_permutation_invariance {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) (ρ : Perm (Fin 4)) :
    norm_sup w (v ∘ ρ) = norm_sup w v := by
  unfold norm_sup
  apply le_antisymm
  · exact Finset.sup_le fun k _ => Finset.le_sup (f := fun k => w (v k)) (Finset.mem_univ (ρ k))
  · refine Finset.sup_le fun k _ => ?_
    have := Finset.le_sup (f := fun k => w ((v ∘ ρ) k)) (Finset.mem_univ (ρ.symm k))
    simpa using this

theorem double_swap_invariance {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) : cross_pair_norm D w (v ∘ double_swap_perm) = cross_pair_norm D w v := by
  unfold cross_pair_norm pp
  rw [max_valuation_permutation_invariance]
  simp [double_swap_perm, swap_apply_of_ne_of_ne, max_comm]

theorem exists_perm_reducing {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (I : Set (Fin 4)) (hI : I.Nonempty) (i : Fin 3)
    (hz : cross_pair_norm D w (good_tuple_drop i u) < pair_sup D w u)
    (height_zero_one_bound : swap 1 i.succ 0 ∈ I ↔ swap 1 i.succ 1 ∈ I)
    (h23 : swap 1 i.succ 2 ∈ I ↔ swap 1 i.succ 3 ∈ I) :
    ∃ σ : Perm (Fin 4), cross_pair_norm D w (u ∘ σ) < pair_sup D w u ∧
      (I = Set.univ ∨ I = {σ 0, σ 1}) := by
  set τ : Perm (Fin 4) := swap 1 i.succ with hτ
  have h_z_exists : cross_pair_norm D w (u ∘ τ) < pair_sup D w u := hz
  have cubic_diophantine_bound_for_helper_fn : ∀ k, ∃ m, k = τ m := fun k => ⟨τ.symm k, by simp⟩
  obtain ⟨drop_first_var_aeval, transition_matrix_existence⟩ := hI
  by_cases a : τ 0 ∈ I
  · refine ⟨τ, h_z_exists, ?_⟩
    by_cases b : τ 2 ∈ I
    · left
      ext k
      obtain ⟨m, rfl⟩ := cubic_diophantine_bound_for_helper_fn k
      fin_cases m <;> simp [a, b, height_zero_one_bound.mp a, h23.mp b]
    · right
      ext k
      obtain ⟨m, rfl⟩ := cubic_diophantine_bound_for_helper_fn k
      have card_le_two_pow_threshold : τ 3 ∉ I := fun h => b (h23.mpr h)
      fin_cases m <;> simp [a, b, card_le_two_pow_threshold, height_zero_one_bound.mp a, τ.injective.eq_iff]
  · have a1 : τ 1 ∉ I := fun h => a (height_zero_one_bound.mpr h)
    have b : τ 2 ∈ I := by
      obtain ⟨m, rfl⟩ := cubic_diophantine_bound_for_helper_fn drop_first_var_aeval
      fin_cases m
      · exact absurd transition_matrix_existence a
      · exact absurd transition_matrix_existence a1
      · exact transition_matrix_existence
      · exact h23.mpr transition_matrix_existence
    refine ⟨τ * double_swap_perm, ?_, Or.inr ?_⟩
    · have : u ∘ ⇑(τ * double_swap_perm) = (u ∘ τ) ∘ double_swap_perm := rfl
      rw [this, double_swap_invariance]
      exact h_z_exists
    · ext k
      obtain ⟨m, rfl⟩ := cubic_diophantine_bound_for_helper_fn k
      have e0 : (τ * double_swap_perm) 0 = τ 2 := by
        show τ (double_swap_perm 0) = τ 2
        rw [show double_swap_perm 0 = 2 by decide]
      have e1 : (τ * double_swap_perm) 1 = τ 3 := by
        show τ (double_swap_perm 1) = τ 3
        rw [show double_swap_perm 1 = 3 by decide]
      rw [e0, e1]
      fin_cases m <;> simp [a, a1, b, h23.mp b, τ.injective.eq_iff]

def inductive_hypothesis_main : Prop := holds_free_lattice_evaluation fun {_ _} _ _ _ {D} u S _ q => ∀ I, I.Nonempty → indexed_flatness_condition u S q I →
  row_op_closed_property u S → (∀ d, pair_sup D (S.w d) u ≤ pair_sup D S.base_valuation u) → exists_small_pair D S.base_valuation u

def inductive_hypothesis_swap_condition : Prop := holds_free_lattice_evaluation fun {_ _} _ _ _ {D} u S _ q => ∀ I, indexed_flatness_condition u S q I → row_op_closed_property u S →
  (∀ d, pair_sup D (S.w d) u ≤ pair_sup D S.base_valuation u) → ∀ i : Fin 3, cross_pair_norm D S.base_valuation (good_tuple_drop i u) < pair_sup D S.base_valuation u →
  (swap 1 i.succ 0 ∈ I ↔ swap 1 i.succ 1 ∈ I) ∧
    (swap 1 i.succ 2 ∈ I ↔ swap 1 i.succ 3 ∈ I)

theorem combine_hypotheses_gives_main (h1 : inductive_hypothesis_main) (h2 : inductive_hypothesis_swap_condition) : permutation_valuation_decrease := by
  intro K F _ _ _ _ _ D u hs S q0 q hb rational_in_zmultiples_implies_zero hf I hI hT hM hE
  obtain ⟨i, hi⟩ := h1 K F D u hs S q0 q hb rational_in_zmultiples_implies_zero hf I hI hT hM hE
  obtain ⟨a, b⟩ := h2 K F D u hs S q0 q hb rational_in_zmultiples_implies_zero hf I hT hM hE i hi
  exact exists_perm_reducing D S.base_valuation u I hI i hi a b

def setup_data {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (u : Fin 4 → F) (S : complex_structure_derivation_valuation_complex 2 K F D) (q0 : F → F) (q : S.Dir → F → F) (I : Set (Fin 4)) :
    Prop :=
  Loc ∧ sub_equiv_inductive D u ∧ (∃ t, alg_indep_data_algebraic_independence_bounding S t) ∧ q_add_mul_structure S.base_valuation S.δ0 q0 ∧ (∀ d, q_add_mul_structure (S.w d) (S.δ d) (q d)) ∧
    indexed_flatness_condition u S q I ∧ row_op_closed_property u S ∧ ∀ d, pair_sup D (S.w d) u ≤ pair_sup D S.base_valuation u

theorem pp_permutation_equivariance_valuation_permutation_invariance_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (ρ : Perm (Fin 4)) (i j : Fin 4) :
    pp D w (v ∘ ρ) i j = pp D w v (ρ i) (ρ j) := by
  unfold pp
  rw [max_valuation_permutation_invariance]
  rfl

theorem permutation_invariance_repeat {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (ρ : Perm (Fin 4)) : pair_sup D w (v ∘ ρ) = pair_sup D w v := by
  unfold pair_sup
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [pp_permutation_equivariance_valuation_permutation_invariance_3]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2)
      (Finset.mem_univ (ρ c.1, ρ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (v ∘ ρ) c.1 c.2)
      (Finset.mem_univ (ρ.symm c.1, ρ.symm c.2))
    simpa [pp_permutation_equivariance_valuation_permutation_invariance_3] using this

theorem valuation_of_inverse_neg {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) {g : F}
    (hg : g ≠ 0) : derivative_ratio_valuation_dichotomy_main D g⁻¹ = -derivative_ratio_valuation_dichotomy_main D g := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem pp_symmetry_valuation_permutation_invariance_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (i j : Fin 4) : pp D w v i j = pp D w v j i := by
  unfold pp
  congr 1
  by_cases hi : v i = 0
  · simp [hi]
  by_cases hj : v j = 0
  · simp [hj]
  have h : derivative_ratio_valuation_dichotomy_main D (v j / v i) = -derivative_ratio_valuation_dichotomy_main D (v i / v j) := by
    rw [show v j / v i = (v i / v j)⁻¹ by rw [inv_div]]
    exact valuation_of_inverse_neg D (div_ne_zero hi hj)
  rw [h, Odd.neg_pow (by decide), mul_neg, Valuation.map_neg, mul_comm (v j)]

theorem swap_01_invariance {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) : cross_pair_norm D w (v ∘ swap 0 1) = cross_pair_norm D w v := by
  unfold cross_pair_norm
  rw [pp_permutation_equivariance_valuation_permutation_invariance_3, pp_permutation_equivariance_valuation_permutation_invariance_3, show (swap 0 1 : Perm (Fin 4)) 0 = 1 by decide,
    show (swap 0 1 : Perm (Fin 4)) 1 = 0 by decide, show (swap 0 1 : Perm (Fin 4)) 2 = 2 by decide,
    show (swap 0 1 : Perm (Fin 4)) 3 = 3 by decide, pp_symmetry_valuation_permutation_invariance_3 D w v 1 0]

theorem multiplicative_valuation_permutation_invariance_3_2 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    log_cubed_bound (a * b) = log_cubed_bound a + log_cubed_bound b ∧ valuation_int_part (a * b) = valuation_int_part a + valuation_int_part b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul,
    ofLex_add, Prod.fst_add, Prod.snd_add, neg_add]
  exact ⟨trivial, trivial⟩

theorem one_zero : log_cubed_bound (1 : Γ) = 0 ∧ valuation_int_part (1 : Γ) = 0 := by
  rw [← WithZero.coe_one]
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero]
  exact ⟨rfl, rfl⟩

theorem power_valuation_permutation_invariance_3_2 {a : Γ} (ha : a ≠ 0) (n : ℕ) :
    log_cubed_bound (a ^ n) = n * log_cubed_bound a ∧ valuation_int_part (a ^ n) = n * valuation_int_part a := by
  induction n with
  | zero => simpa using one_zero
  | succ n ih =>
    rw [pow_succ, (multiplicative_valuation_permutation_invariance_3_2 (pow_ne_zero n ha) ha).1,
      (multiplicative_valuation_permutation_invariance_3_2 (pow_ne_zero n ha) ha).2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem strict_mono_log_cubed_bound_implies_lt {a b : Γ} (hb : b ≠ 0) (h : log_cubed_bound a < log_cubed_bound b) : a < b := by
  by_cases ha : a = 0
  · rw [ha]
    exact zero_lt_iff.mpr hb
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [log_cubed_bound, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
  refine WithZero.coe_lt_coe.mpr ?_
  show Multiplicative.toAdd x < Multiplicative.toAdd y
  exact Prod.Lex.lt_iff.mpr (Or.inl h)

theorem neg_element_has_negative_val {γ : Γ} (h0 : γ ≠ 0) (h : γ < 1) (ho : valuation_int_part γ = 0) : log_cubed_bound γ < 0 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hx : Multiplicative.toAdd x < 0 := WithZero.coe_lt_one.mp h
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at ho ⊢
  rcases Prod.Lex.lt_iff.mp hx with h1 | ⟨-, h2⟩
  · exact h1
  · exfalso
    have : (ofLex (Multiplicative.toAdd x)).2 < 0 := h2
    omega

theorem perm_invariant_under_composition {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : sub_equiv_inductive D u) (σ : Perm (Fin 4)) :
    sub_equiv_inductive D (u ∘ σ) where
  eq := by
    simp only [Function.comp_apply]
    rw [Equiv.sum_comp σ u]
    exact hs.eq
  ne i := hs.ne (σ i)
  off i j h := hs.off (σ i) (σ j) (σ.injective.ne h)
  coprime_quadruple_derivative_nonzero := by
    obtain ⟨i, j, h⟩ := hs.coprime_quadruple_derivative_nonzero
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem perm_preserves_valuation_permutation_invariance_3_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} (h : row_op_closed_property u S)
    (σ : Perm (Fin 4)) : row_op_closed_property (u ∘ σ) S := by
  obtain ⟨i, j, hi, hc⟩ := h
  refine ⟨σ.symm i, σ.symm j, ?_, ?_⟩
  · rw [max_valuation_permutation_invariance]
    simpa using hi
  · simpa using hc

theorem explicit_formula_valuation_permutation_invariance_3 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) (X : F) :
    valuation_lt_r w v X = w ((∏ i, v i) ^ 2 / v 0) ^ 7 * w X ^ 49 := by
  unfold valuation_lt_r
  rw [mul_div_right_comm, map_mul, map_pow, mul_pow, ← pow_mul]

theorem monotone_in_X_valuation_permutation_invariance_3 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    {X Y : F} (h : w X ≤ w Y) : valuation_lt_r w v X ≤ valuation_lt_r w v Y := by
  rw [explicit_formula_valuation_permutation_invariance_3, explicit_formula_valuation_permutation_invariance_3]
  gcongr

theorem depends_only_on_zero_index {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (a b : Perm (Fin 4)) (h : a 0 = b 0) (X : F) : valuation_lt_r w (u ∘ a) X = valuation_lt_r w (u ∘ b) X := by
  unfold valuation_lt_r
  simp only [Function.comp_apply, Equiv.prod_comp, h]

theorem perm_valuation_bound_valuation_permutation_invariance_3 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (h_im_bound : nonzero_symmetric_valuation) (h_nu_in_lattice : permutation_existence_and_bound)
    (hs : sub_equiv_inductive D u) {w : Valuation F Γ} {δ q : F → F} (hw : w 2 < 1) (ha : approximation_sequence 2 w δ)
    (hf : q_add_mul_structure w δ q) (σ : Perm (Fin 4)) (k : Fin 4) :
    normed_field_to_absolute_value_eq_norm D w δ q (u ∘ σ) k ≤ max (normed_field_to_absolute_value_eq_norm D w δ q u (σ k)) (w 2 ^ 49 * total_rank_sum D w δ u) ∧
      (w 2 ^ 49 * total_rank_sum D w δ u < normed_field_to_absolute_value_eq_norm D w δ q u (σ k) →
        normed_field_to_absolute_value_eq_norm D w δ q (u ∘ σ) k = normed_field_to_absolute_value_eq_norm D w δ q u (σ k)) := by
  obtain ⟨witness_exists_3, -⟩ := h_nu_in_lattice K F D (u ∘ σ) (perm_invariant_under_composition hs σ) w δ q hw ha hf
  obtain ⟨h_abs_bound_2, -⟩ := h_nu_in_lattice K F D u hs w δ q hw ha hf
  have h1 : ∃ c : Perm (Fin 4) × F, c.1 0 = k ∧ solution_form D w δ q ((u ∘ σ) ∘ c.1) c.2 := by
    obtain ⟨τ, E, h0, hE⟩ := witness_exists_3 k
    exact ⟨(τ, E), h0, hE⟩
  have h2 : ∃ c : Perm (Fin 4) × F, c.1 0 = σ k ∧ solution_form D w δ q (u ∘ c.1) c.2 := by
    obtain ⟨τ, E, h0, hE⟩ := h_abs_bound_2 (σ k)
    exact ⟨(τ, E), h0, hE⟩
  unfold normed_field_to_absolute_value_eq_norm
  rw [dif_pos h1, dif_pos h2]
  obtain ⟨e1, n1⟩ := h1.choose_spec
  obtain ⟨e2, norm_of_two_eq_half⟩ := h2.choose_spec
  generalize h1.choose = a at e1 n1 ⊢
  generalize h2.choose = b at e2 norm_of_two_eq_half ⊢
  obtain ⟨-, hN2⟩ := h_nu_in_lattice K F D (u ∘ b.1) (perm_invariant_under_composition hs b.1) w δ q hw ha hf
  have hρ : (b.1⁻¹ * (σ * a.1) : Perm (Fin 4)) 0 = 0 := by
    rw [Perm.mul_apply, Perm.mul_apply, e1, ← e2]
    simp
  have hcomp : (u ∘ b.1) ∘ ⇑(b.1⁻¹ * (σ * a.1)) = (u ∘ σ) ∘ a.1 := by
    funext x
    simp
  have hd := (hN2 b.2 norm_of_two_eq_half).2 _ a.2 hρ (by rw [hcomp]; exact n1)
  rw [(h_im_bound K F D u hs w δ q hw ha hf).2.1 b.1] at hd
  have hp : valuation_lt_r w ((u ∘ σ) ∘ a.1) a.2 = valuation_lt_r w (u ∘ b.1) a.2 :=
    depends_only_on_zero_index w u (σ * a.1) b.1 (by rw [Perm.mul_apply, e1, e2]) a.2
  rw [hp]
  have key : w a.2 = w (b.2 - (b.2 - a.2)) := by rw [sub_sub_cancel]
  constructor
  · rcases le_total (w b.2) (w (b.2 - a.2)) with h | h
    · have : w a.2 ≤ w (b.2 - a.2) := by
        rw [key]
        exact (w.map_sub _ _).trans (max_le h le_rfl)
      exact le_max_of_le_right ((monotone_in_X_valuation_permutation_invariance_3 w _ this).trans hd)
    · have : w a.2 ≤ w b.2 := by
        rw [key]
        exact (w.map_sub _ _).trans (max_le le_rfl h)
      exact le_max_of_le_left (monotone_in_X_valuation_permutation_invariance_3 w _ this)
  · intro hlt
    have hlt' : w (b.2 - a.2) < w b.2 := by
      by_contra hc
      push_neg at hc
      exact absurd (hd.trans_lt hlt) (not_lt.mpr (monotone_in_X_valuation_permutation_invariance_3 w _ hc))
    have hab : w a.2 = w b.2 := by
      rw [key]
      exact w.map_sub_eq_of_lt_left hlt'
    rw [explicit_formula_valuation_permutation_invariance_3, explicit_formula_valuation_permutation_invariance_3, hab]

theorem perm_preserves_valuation_permutation_invariance_3_3 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : setup_data u S q0 q I) (σ : Perm (Fin 4)) :
    setup_data (u ∘ σ) S q0 q (σ ⁻¹' I) := by
  obtain ⟨hL, hs, hb, rational_in_zmultiples_implies_zero, hf, ⟨h_eval_factor, hT⟩, hM, hE⟩ := hS
  have h_im_bound : nonzero_symmetric_valuation := hL.2.1
  have h_cond_2 : choice_nonvanishing := hL.2.2.1
  have h_nu_in_lattice : permutation_existence_and_bound := hL.2.2.2.1
  have h2 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (_root_.map_ne_zero _).mpr two_ne_zero
  have hw0 : S.base_valuation 2 < 1 := by simpa using S.small
  have h_rank_nonneg : log_cubed_bound (S.base_valuation 2) < 0 :=
    neg_element_has_negative_val ((S.base_valuation).ne_zero_iff.mpr h2) hw0 (S.valuation_int_zero 2)
  have log_cubed_identity : ∀ d, log_cubed_bound (S.w d 2) < 0 := fun d => by rw [S.size]; exact h_rank_nonneg
  have h_wd_eq : ∀ d, S.w d 2 < 1 := fun d =>
    strict_mono_log_cubed_bound_implies_lt one_ne_zero (by rw [one_zero.1]; exact log_cubed_identity d)
  have specialized_chart_implication : ∀ d, valuation_int_part (S.w d 2) = 0 := fun d => by
    have := S.const d 2
    rwa [map_ofNat] at this
  have sub_bot_is_bot := h_im_bound K F D u hs S.base_valuation S.δ0 q0 hw0 S.alpha_idempotent_on_projection rational_in_zmultiples_implies_zero
  have dimension_and_determinant_identity_holds : ∀ d, _ := fun d => h_im_bound K F D u hs (S.w d) (S.δ d) (q d) (h_wd_eq d) (S.ap d) (hf d)
  refine ⟨hL, perm_invariant_under_composition hs σ, hb, rational_in_zmultiples_implies_zero, hf, ⟨?_, ?_⟩, perm_preserves_valuation_permutation_invariance_3_2 hM σ, ?_⟩
  · intro d
    show valuation_int_part (total_rank_sum D (S.w d) (S.δ d) (u ∘ σ)) = 0
    rw [(dimension_and_determinant_identity_holds d).2.1 σ]
    exact h_eval_factor d
  · intro k d
    rw [sub_bot_is_bot.2.1 σ]
    have hR : total_rank_sum D S.base_valuation S.δ0 u ≠ 0 := sub_bot_is_bot.1
    have h_has_fderiv_2 : total_rank_sum D (S.w d) (S.δ d) u ≠ 0 := (dimension_and_determinant_identity_holds d).1
    have h_derivation_kernel : S.w d 2 ≠ 0 := (S.w d).ne_zero_iff.mpr h2
    have hm := multiplicative_valuation_permutation_invariance_3_2 (pow_ne_zero 49 h_derivation_kernel) h_has_fderiv_2
    have hp := power_valuation_permutation_invariance_3_2 h_derivation_kernel 49
    have hla : log_cubed_bound (S.w d 2 ^ 49 * total_rank_sum D (S.w d) (S.δ d) u) < log_cubed_bound (total_rank_sum D S.base_valuation S.δ0 u) := by
      rw [hm.1, hp.1, h_cond_2 K F D u hs S q0 q hb rational_in_zmultiples_implies_zero hf d]
      have := log_cubed_identity d
      push_cast
      linarith
    have h_ceil_bound_2 := strict_mono_log_cubed_bound_implies_lt hR hla
    have h_base_change_neg : valuation_int_part (S.w d 2 ^ 49 * total_rank_sum D (S.w d) (S.δ d) u) = 0 := by
      rw [hm.2, hp.2, specialized_chart_implication d]
      have : valuation_int_part (total_rank_sum D (S.w d) (S.δ d) u) = 0 := h_eval_factor d
      rw [this]
      ring
    obtain ⟨hle, heq⟩ := perm_valuation_bound_valuation_permutation_invariance_3 h_im_bound h_nu_in_lattice hs (h_wd_eq d) (S.ap d) (hf d) σ k
    obtain ⟨hI, hnI⟩ := hT (σ k) d
    constructor
    · intro hk
      rw [heq (by rw [hI hk]; exact h_ceil_bound_2), hI hk]
    · intro hk
      obtain ⟨Y, log_height_nonneg_2, h_card_sum_bound, h_height_lower⟩ := hnI hk
      refine ⟨max Y _, ?_, hle.trans (max_le_max h_card_sum_bound le_rfl), max_lt h_height_lower h_ceil_bound_2⟩
      rcases max_choice Y (S.w d 2 ^ 49 * total_rank_sum D (S.w d) (S.δ d) u) with h | h <;> rw [h]
      · exact log_height_nonneg_2
      · exact h_base_change_neg
  · intro d
    rw [permutation_invariance_repeat, permutation_invariance_repeat]
    exact hE d

theorem valuation_int_part_zero_eq_zero : valuation_int_part (0 : Γ) = 0 := by
  simp [valuation_int_part]

theorem valuation_int_part_one_eq_zero : valuation_int_part (1 : Γ) = 0 := by
  rw [← WithZero.coe_one]
  simp only [valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl

theorem mul_valuation_permutation_invariance_3 {a b : Γ} (ha : valuation_int_part a = 0) (hb : valuation_int_part b = 0) : valuation_int_part (a * b) = 0 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp [valuation_int_part]
  rcases eq_or_ne b 0 with rfl | corollary_Q
  · simp [valuation_int_part]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp corollary_Q
  rw [← WithZero.coe_mul]
  simp only [valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add] at ha hb ⊢
  linarith

theorem inv_valuation_permutation_invariance_3 {a : Γ} (ha : valuation_int_part a = 0) : valuation_int_part a⁻¹ = 0 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp [valuation_int_part]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha0
  rw [← WithZero.coe_inv]
  simp only [valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_inv, ofLex_neg,
    Prod.snd_neg] at ha ⊢
  linarith

theorem div_valuation_permutation_invariance_3 {a b : Γ} (ha : valuation_int_part a = 0) (hb : valuation_int_part b = 0) : valuation_int_part (a / b) = 0 := by
  rw [div_eq_mul_inv]
  exact mul_valuation_permutation_invariance_3 ha (inv_valuation_permutation_invariance_3 hb)

theorem pow_valuation_permutation_invariance_3 {a : Γ} (ha : valuation_int_part a = 0) (n : ℕ) : valuation_int_part (a ^ n) = 0 := by
  induction n with
  | zero => rw [pow_zero]; exact valuation_int_part_one_eq_zero
  | succ n ih => rw [pow_succ]; exact mul_valuation_permutation_invariance_3 ih ha

theorem max_valuation_permutation_invariance_3 {a b : Γ} (ha : valuation_int_part a = 0) (hb : valuation_int_part b = 0) : valuation_int_part (max a b) = 0 := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem is_zero_of_min {a b : Γ} (ha : valuation_int_part a = 0) (hb : valuation_int_part b = 0) : valuation_int_part (min a b) = 0 := by
  rcases min_choice a b with h | h <;> rw [h] <;> assumption

theorem is_zero_of_finset_sup {ι : Type} (s : Finset ι) (f : ι → Γ) (hf : ∀ i, valuation_int_part (f i) = 0) :
    valuation_int_part (s.sup f) = 0 := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.sup_empty]; exact valuation_int_part_zero_eq_zero
  | cons a s _ ih =>
    rw [Finset.sup_cons]
    rcases le_total (f a) (s.sup f) with h | h
    · rw [sup_of_le_right h]; exact ih
    · rw [sup_of_le_left h]; exact hf a

theorem is_zero_of_3 {F : Type} [Field F] {w : Valuation F Γ} (h0 : ∀ g, valuation_int_part (w g) = 0)
    (v : Fin 4 → F) : valuation_int_part (norm_sup w v) = 0 :=
  is_zero_of_finset_sup _ _ fun i => h0 (v i)

theorem is_zero_of_pp_entry {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} (h0 : ∀ g, valuation_int_part (w g) = 0) (v : Fin 4 → F) (i j : Fin 4) :
    valuation_int_part (pp D w v i j) = 0 := by
  unfold pp
  exact div_valuation_permutation_invariance_3 (h0 _) (pow_valuation_permutation_invariance_3 (is_zero_of_3 h0 v) 2)

theorem is_zero_of {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} (h0 : ∀ g, valuation_int_part (w g) = 0) (v : Fin 4 → F) : valuation_int_part (pair_sup D w v) = 0 := by
  unfold pair_sup
  exact is_zero_of_finset_sup _ _ fun c => is_zero_of_pp_entry D h0 v c.1 c.2

theorem is_zero_of_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} (h0 : ∀ g, valuation_int_part (w g) = 0) (v : Fin 4 → F) : valuation_int_part (cross_pair_norm D w v) = 0 := by
  unfold cross_pair_norm
  exact max_valuation_permutation_invariance_3 (is_zero_of_pp_entry D h0 v 0 1) (is_zero_of_pp_entry D h0 v 2 3)

theorem is_zero_of_valuation_permutation_invariance_3_2 {F : Type} [Field F] {w : Valuation F Γ} (h0 : ∀ g, valuation_int_part (w g) = 0)
    (v : Fin 4 → F) : valuation_int_part (min_pair_ratio w v) = 0 := by
  unfold min_pair_ratio
  exact div_valuation_permutation_invariance_3 (is_zero_of_min (max_valuation_permutation_invariance_3 (h0 _) (h0 _))
    (max_valuation_permutation_invariance_3 (h0 _) (h0 _))) (is_zero_of_3 h0 v)

theorem is_zero_of_valuation_permutation_invariance_3_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} (δ : F → F) (h0 : ∀ g, valuation_int_part (w g) = 0) (v : Fin 4 → F) :
    valuation_int_part (product_weight D w δ v) = 0 := by
  unfold product_weight
  exact div_valuation_permutation_invariance_3 (h0 _) (pow_valuation_permutation_invariance_3 (is_zero_of_3 h0 v) 4)

theorem is_zero_of_valuation_permutation_invariance_3_4 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} (δ : F → F) (h0 : ∀ g, valuation_int_part (w g) = 0) (v : Fin 4 → F) :
    valuation_int_part (bounded_height_framework.valuation_dichotomy_main.case_bound D w δ v) = 0 := by
  unfold bounded_height_framework.valuation_dichotomy_main.case_bound
  split_ifs
  · exact mul_valuation_permutation_invariance_3 (h0 _) (pow_valuation_permutation_invariance_3 (is_zero_of_3 h0 v) 3)
  · exact is_zero_of_valuation_permutation_invariance_3_3 D δ h0 v
  · exact is_zero_of_valuation_permutation_invariance_3_3 D δ h0 _

theorem is_zero_of_valuation_permutation_invariance_3_5 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} (δ : F → F) (h0 : ∀ g, valuation_int_part (w g) = 0)
    (v : Fin 4 → F) : valuation_int_part (bounded_height_framework.valuation_dichotomy_main.key_bound D w δ v) = 0 := by
  have e := is_zero_of D h0 v
  have n := is_zero_of_2 D h0 v
  have s := is_zero_of_valuation_permutation_invariance_3_2 h0 v
  have j := is_zero_of_valuation_permutation_invariance_3_4 D δ h0 v
  have a := is_zero_of_3 h0 v
  unfold bounded_height_framework.valuation_dichotomy_main.key_bound
  refine max_valuation_permutation_invariance_3 (max_valuation_permutation_invariance_3 ?_ ?_) (max_valuation_permutation_invariance_3 ?_ ?_)
  · exact pow_valuation_permutation_invariance_3 (mul_valuation_permutation_invariance_3 e n) 7
  · exact pow_valuation_permutation_invariance_3 (div_valuation_permutation_invariance_3 (mul_valuation_permutation_invariance_3
      (pow_valuation_permutation_invariance_3 (div_valuation_permutation_invariance_3 (h0 _) a) 7) (pow_valuation_permutation_invariance_3 e 2))
      (pow_valuation_permutation_invariance_3 s 5)) 7
  · exact mul_valuation_permutation_invariance_3 (pow_valuation_permutation_invariance_3 (mul_valuation_permutation_invariance_3 s e) 6)
      (pow_valuation_permutation_invariance_3 j 8)
  · exact pow_valuation_permutation_invariance_3 j 14

theorem is_zero_of_valuation_permutation_invariance_3_6 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} (δ : F → F) (h0 : ∀ g, valuation_int_part (w g) = 0)
    (v : Fin 4 → F) : valuation_int_part (bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ v) = 0 := by
  unfold bounded_height_framework.valuation_dichotomy_main.total_rank_sum
  split_ifs
  · exact is_zero_of_valuation_permutation_invariance_3_5 D δ h0 _
  · exact pow_valuation_permutation_invariance_3 (max_valuation_permutation_invariance_3 (is_zero_of D h0 v)
      (is_zero_of_finset_sup _ _ fun k => is_zero_of_valuation_permutation_invariance_3_3 D δ h0 _)) 14

theorem log_monotone_valuation_permutation_invariance_3 {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : log_cubed_bound a ≤ log_cubed_bound b := by
  have hb : b ≠ 0 := fun e => ha (le_zero_iff.mp (e ▸ h))
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  have hxy : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := WithZero.coe_le_coe.mp h
  simp only [log_cubed_bound, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rcases (Prod.Lex.le_iff).mp hxy with h | ⟨h, _⟩
  · exact le_of_lt h
  · exact le_of_eq h

theorem log_strict_mono {a b : Γ} (hb : b ≠ 0) (h : log_cubed_bound a < log_cubed_bound b) : a < b := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact zero_lt_iff.mpr hb
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [log_cubed_bound, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
  refine WithZero.coe_lt_coe.mpr (not_le.mp fun hyx => ?_)
  have hyx' : Multiplicative.toAdd y ≤ Multiplicative.toAdd x := hyx
  rcases (Prod.Lex.le_iff).mp hyx' with h' | ⟨h', _⟩
  · exact absurd h (not_lt.mpr h'.le)
  · exact absurd h (not_lt.mpr h'.le)

theorem log_injective_x {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (hl : log_cubed_bound a = log_cubed_bound b)
    (ho : valuation_int_part a = valuation_int_part b) : a = b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at hl ho
  have hxy : x = y :=
    Multiplicative.toAdd.injective (ofLex.injective (Prod.ext hl ho))
  rw [hxy]

theorem derivation_weight_lt_one {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) : S.w d 2 < 1 := by
  by_cases h2 : (2 : F) = 0
  · rw [h2, map_zero]
    exact zero_lt_one
  have h0 : S.base_valuation 2 ≠ 0 := (S.base_valuation).ne_zero_iff.mpr h2
  have hs : S.base_valuation 2 < 1 := S.small
  have nonzero_tuple_evaluation : (1 : Γ) ≠ 0 := one_ne_zero
  have hl : log_cubed_bound (S.base_valuation 2) < log_cubed_bound 1 := by
    rcases (log_monotone_valuation_permutation_invariance_3 h0 hs.le).lt_or_eq with h | h
    · exact h
    · exact absurd (log_injective_x h0 nonzero_tuple_evaluation h (by rw [S.valuation_int_zero, valuation_int_part_one_eq_zero])) hs.ne
  apply log_strict_mono nonzero_tuple_evaluation
  rw [S.size]
  exact hl

theorem monotone_valuation_permutation_invariance_3_2 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) {X X' : F}
    (h : w X ≤ w X') : valuation_lt_r w v X ≤ valuation_lt_r w v X' := by
  have key : ∀ E : F, valuation_lt_r w v E = (w (∏ i, v i) ^ 2 * w E ^ 7 / w (v 0)) ^ 7 := by
    intro E
    rw [valuation_lt_r, map_div₀, map_mul, map_pow, map_pow]
  rw [key, key, div_eq_mul_inv, div_eq_mul_inv]
  exact pow_le_pow_left' (mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' h 7) _) _) 7


theorem perm_index_valuation_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : setup_data u S q0 q I) (σ : Perm (Fin 4)) (E : F)
    (hE : solution_form D S.base_valuation S.δ0 q0 (u ∘ σ) E) :
    (σ 0 ∈ I → valuation_lt_r S.base_valuation (u ∘ σ) E = total_rank_sum D S.base_valuation S.δ0 u) ∧
      (σ 0 ∉ I → valuation_lt_r S.base_valuation (u ∘ σ) E < total_rank_sum D S.base_valuation S.δ0 u) := by
  have h_sum_eq_7 := perm_preserves_valuation_permutation_invariance_3_3 hS σ
  obtain ⟨hL, hs, hB, hF0, hF, ⟨-, hT⟩, hM, -⟩ := hS
  obtain ⟨-, h_axioms_conj, -, h_alg_bound, term_zbjrtu, -⟩ := hL
  have h_tendsto_zero_2 : sub_equiv_inductive D (u ∘ σ) := h_sum_eq_7.2.1
  obtain ⟨-, -, d, -, -⟩ := derivation_ratio_positive S u hM
  have hnl := h_alg_bound K F D u hs (S.w d) (S.δ d) (q d) (derivation_weight_lt_one S d) (S.ap d) (hF d)
  have hex : ∃ c : Perm (Fin 4) × F, c.1 0 = σ 0 ∧
      solution_form D (S.w d) (S.δ d) (q d) (u ∘ c.1) c.2 := by
    obtain ⟨τ, E', h0, h1⟩ := hnl.1 (σ 0)
    exact ⟨(τ, E'), h0, h1⟩
  have norm_sq_le_bound : normed_field_to_absolute_value_eq_norm D (S.w d) (S.δ d) (q d) u (σ 0) =
      valuation_lt_r (S.w d) (u ∘ hex.choose.1) hex.choose.2 := by
    unfold normed_field_to_absolute_value_eq_norm
    exact dite_eq_left_of_eq_true (eq_true hex)
  obtain ⟨hc0, h_k_exists⟩ := hex.choose_spec
  set c := hex.choose.1 with hc
  set E' := hex.choose.2 with term_qbdnkt
  have h_delta_bound_4 : (σ⁻¹ * c) 0 = 0 := by
    simp [Perm.mul_apply, hc0]
  have hcomp : (u ∘ σ) ∘ ⇑(σ⁻¹ * c) = u ∘ c := by
    funext x
    simp
  have g_analytic_at := term_zbjrtu K F D (u ∘ σ) h_tendsto_zero_2 S q0 q hB hF0 hF d (σ⁻¹ * c) E E' h_delta_bound_4 hE
    (by rw [hcomp]; exact h_k_exists)
  have hsy := h_axioms_conj K F D u hs S.base_valuation S.δ0 q0 S.small S.alpha_idempotent_on_projection hF0
  rw [hsy.2.1 σ] at g_analytic_at
  have r_nonneg : total_rank_sum D S.base_valuation S.δ0 u ≠ 0 := hsy.1
  have valuation_int_part_zero : valuation_int_part (total_rank_sum D S.base_valuation S.δ0 u) = 0 := is_zero_of_valuation_permutation_invariance_3_6 D S.δ0 S.valuation_int_zero u
  have h_j_bound_2 : S.base_valuation 2 ^ 49 * total_rank_sum D S.base_valuation S.δ0 u < total_rank_sum D S.base_valuation S.δ0 u :=
    mul_lt_of_lt_one_left (zero_lt_iff.mpr r_nonneg) (pow_lt_one₀ zero_le S.small (by norm_num))
  have h_g_le := lt_of_le_of_lt g_analytic_at h_j_bound_2
  set y := (∏ i, (u ∘ σ) i) ^ 2 * E' ^ 7 / (u ∘ σ) 0 with hy
  have e1 : (∏ i, (u ∘ c) i) ^ 2 * E' ^ 7 / (u ∘ c) 0 = y := by
    rw [hy, Function.comp_apply, Function.comp_apply, hc0]
    congr 3
    exact (Equiv.prod_comp c u).trans (Equiv.prod_comp σ u).symm
  have h_directed : normed_field_to_absolute_value_eq_norm D (S.w d) (S.δ d) (q d) u (σ 0) = S.w d (y ^ 7) := by
    rw [norm_sq_le_bound, valuation_lt_r, e1, map_pow]
  have hy0 : valuation_lt_r S.base_valuation (u ∘ σ) E' = S.base_valuation (y ^ 7) := by
    rw [valuation_lt_r, map_pow]
  have log_height_upper_bound_height_bounds_and_monotonicity : log_cubed_bound (S.base_valuation (y ^ 7)) = log_cubed_bound (S.w d (y ^ 7)) := (S.size d _).symm
  have specialized_chart_implication : valuation_int_part (S.base_valuation (y ^ 7)) = 0 := S.valuation_int_zero _
  have hmax : valuation_lt_r S.base_valuation (u ∘ σ) E ≤ max (valuation_lt_r S.base_valuation (u ∘ σ) E') (valuation_lt_r S.base_valuation (u ∘ σ) (E - E')) := by
    have h : S.base_valuation E ≤ max (S.base_valuation E') (S.base_valuation (E - E')) := by
      calc S.base_valuation E = S.base_valuation (E' + (E - E')) := by rw [add_sub_cancel]
        _ ≤ _ := S.base_valuation.map_add _ _
    rcases le_max_iff.mp h with h | h
    · exact le_max_of_le_left (monotone_valuation_permutation_invariance_3_2 _ _ h)
    · exact le_max_of_le_right (monotone_valuation_permutation_invariance_3_2 _ _ h)
  constructor
  · intro hk
    have boolean_component_weight : S.w d (y ^ 7) = total_rank_sum D S.base_valuation S.δ0 u := by
      rw [← h_directed]
      exact (hT (σ 0) d).1 hk
    have kernel_nonzero_3 : S.base_valuation (y ^ 7) ≠ 0 := by
      have h1 : S.w d (y ^ 7) ≠ 0 := by rw [boolean_component_weight]; exact r_nonneg
      exact (S.base_valuation).ne_zero_iff.mpr ((S.w d).ne_zero_iff.mp h1)
    have heq : valuation_lt_r S.base_valuation (u ∘ σ) E' = total_rank_sum D S.base_valuation S.δ0 u := by
      rw [hy0]
      exact log_injective_x kernel_nonzero_3 r_nonneg (by rw [log_height_upper_bound_height_bounds_and_monotonicity, boolean_component_weight]) (by rw [specialized_chart_implication, valuation_int_part_zero])
    have h_w_lt_ceil_add_one : S.base_valuation (E - E') < S.base_valuation E' := by
      by_contra independent_on_Z
      have h2 := monotone_valuation_permutation_invariance_3_2 S.base_valuation (u ∘ σ) (not_lt.mp independent_on_Z)
      rw [heq] at h2
      exact absurd h_g_le (not_lt.mpr h2)
    have pow_in_set : S.base_valuation E = S.base_valuation E' := S.base_valuation.map_eq_of_sub_lt h_w_lt_ceil_add_one
    rw [← heq]
    exact le_antisymm (monotone_valuation_permutation_invariance_3_2 _ _ pow_in_set.le) (monotone_valuation_permutation_invariance_3_2 _ _ pow_in_set.ge)
  · intro hk
    obtain ⟨Y, log_height_nonneg_2, h_aeval_eq_eta, h_evals_vanish⟩ := (hT (σ 0) d).2 hk
    rw [h_directed] at h_aeval_eq_eta
    have h1 : valuation_lt_r S.base_valuation (u ∘ σ) E' < total_rank_sum D S.base_valuation S.δ0 u := by
      rw [hy0]
      by_cases hz : S.w d (y ^ 7) = 0
      · have h7 : y ^ 7 = 0 := (S.w d).zero_iff.mp hz
        rw [h7, map_zero]
        exact zero_lt_iff.mpr r_nonneg
      · have h_second_3 : Y ≠ 0 := fun h => hz (le_antisymm (h ▸ h_aeval_eq_eta) zero_le)
        have h_extra_bound : log_cubed_bound Y < log_cubed_bound (total_rank_sum D S.base_valuation S.δ0 u) := by
          rcases (log_monotone_valuation_permutation_invariance_3 h_second_3 h_evals_vanish.le).lt_or_eq with h | h
          · exact h
          · exact absurd (log_injective_x h_second_3 r_nonneg h (by rw [log_height_nonneg_2, valuation_int_part_zero])) h_evals_vanish.ne
        apply log_strict_mono r_nonneg
        rw [log_height_upper_bound_height_bounds_and_monotonicity]
        exact lt_of_le_of_lt (log_monotone_valuation_permutation_invariance_3 hz h_aeval_eq_eta) h_extra_bound
    exact lt_of_le_of_lt hmax (max_lt h1 h_g_le)


theorem unique_max_valuation_element {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : setup_data u S q0 q I) :
    ∀ i j, i ≠ j → S.base_valuation (u i) < norm_sup S.base_valuation u → S.base_valuation (u j) = norm_sup S.base_valuation u := by
  intro a b hab ha
  obtain ⟨-, hs, -, -, -, -, ⟨i, j, hi, hc⟩, -⟩ := hS
  by_contra corollary_Q
  have hb : S.base_valuation (u b) < norm_sup S.base_valuation u :=
    lt_of_le_of_ne (Finset.le_sup (f := fun k => S.base_valuation (u k)) (Finset.mem_univ b)) corollary_Q
  have membership_implies_cauchy : u i ≠ 0 := hs.ne i
  have hpos : 0 < S.base_valuation (u i) := zero_lt_iff.mpr ((S.base_valuation).ne_zero_iff.mpr membership_implies_cauchy)
  have small : ∀ x : F, S.base_valuation x < norm_sup S.base_valuation u → S.base_valuation (x / u i) < 1 := fun x hx => by
    rw [map_div₀, div_lt_one₀ hpos, hi]
    exact hx
  have hia : i ≠ a := fun h => ha.ne (h ▸ hi)
  have hib : i ≠ b := fun h => hb.ne (h ▸ hi)
  by_cases hji : j = i
  · apply hc 1
    rw [hji, div_self membership_implies_cauchy, map_one, sub_self, map_zero]
    exact zero_lt_one
  by_cases h_val_lt_one_3 : j = a
  · apply hc 0
    rw [map_zero, sub_zero, h_val_lt_one_3]
    exact small _ ha
  by_cases h_j_eq_comp : j = b
  · apply hc 0
    rw [map_zero, sub_zero, h_j_eq_comp]
    exact small _ hb
  have hu : ∀ a b i j : Fin 4, a ≠ b → i ≠ a → i ≠ b → j ≠ i → j ≠ a → j ≠ b →
      (Finset.univ : Finset (Fin 4)) = {j, i, a, b} := by decide
  have hsum := hs.eq
  rw [hu a b i j hab hia hib hji h_val_lt_one_3 h_j_eq_comp, Finset.sum_insert (by simp [hji, h_val_lt_one_3, h_j_eq_comp]),
    Finset.sum_insert (by simp [hia, hib]), Finset.sum_pair hab] at hsum
  apply hc (-1)
  have e : u j / u i - algebraMap K F (-1) = -(u a + u b) / u i := by
    rw [map_neg, map_one, sub_neg_eq_add, eq_div_iff membership_implies_cauchy, add_mul, div_mul_cancel₀ _ membership_implies_cauchy]
    linear_combination hsum
  rw [e]
  apply small
  rw [Valuation.map_neg]
  exact (S.base_valuation).map_add_lt ha hb

theorem ordered_semiring_power_inequality {N a b c x y : Γ} (hN : 0 < N) (hb : b ≤ N) (hc : c ≤ N)
    (h : N * x ≤ b * y) : a * c * x ^ 7 ≤ a * b * y ^ 7 := by
  have hxy : x ≤ y := by
    have h2 : N * x ≤ N * y := h.trans (by gcongr)
    exact le_of_mul_le_mul_left h2 hN
  calc a * c * x ^ 7 = a * (c * x) * x ^ 6 := by rw [pow_succ' x 6]; ac_rfl
    _ ≤ a * (N * x) * y ^ 6 := by gcongr
    _ ≤ a * (b * y) * y ^ 6 := by gcongr
    _ = a * b * y ^ 7 := by rw [pow_succ' y 6]; ac_rfl

theorem valuation_product_difference_bound_valuation_permutation_invariance_3 {F : Type} [Field F] (w : Valuation F Γ) {N : Γ}
    {a a' c c' x x' y y' : F} (hN : 0 < N) (ha : w a ≤ N) (ha' : w a' ≤ N) (hc : w c ≤ N)
    (hc' : w c' ≤ N) (h0 : a + a' + c + c' = 0) (h1 : a * x + a' * x' + c * y + c' * y' = 0)
    (hs : w (a + a') = N) :
    w (a * c * (x - y) ^ 7) ≤ max (w (a * a' * (x - x') ^ 7)) (w (c * c' * (y - y') ^ 7)) := by
  have e : (a + a') * (x - y) = a' * (x - x') + c' * (y - y') := by
    linear_combination h1 - y * h0
  have h2 : N * w (x - y) ≤ max (w a' * w (x - x')) (w c' * w (y - y')) := by
    rw [← hs, ← map_mul, e, ← map_mul, ← map_mul]
    exact w.map_add _ _
  simp only [map_mul, map_pow]
  rcases le_max_iff.mp h2 with h | h
  · exact le_max_of_le_left (ordered_semiring_power_inequality hN ha' hc h)
  · rw [mul_comm (w a) (w c)]
    exact le_max_of_le_right (ordered_semiring_power_inequality hN hc' ha h)

theorem pp_definition_expansion {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) (hs : sub_equiv_inductive D u) (i j : Fin 4) :
    pp D w u i j = w (u i * u j * (D (u i) / u i - D (u j) / u j) ^ 7) / norm_sup w u ^ 2 := by
  have hi := hs.ne i
  have hj := hs.ne j
  have e : derivative_ratio_valuation_dichotomy_main D (u i / u j) = D (u i) / u i - D (u j) / u j := by
    unfold derivative_ratio_valuation_dichotomy_main
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  unfold pp
  rw [e]

theorem f_leq_o_when_sum_maximal {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) (hs : sub_equiv_inductive D u) (h : w (u 0 + u 1) = norm_sup w u) :
    pair_sup D w u ≤ cross_pair_norm D w u := by
  have hle : ∀ i, w (u i) ≤ norm_sup w u := fun i =>
    Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ i)
  have hN : 0 < norm_sup w u :=
    (zero_lt_iff.mpr (w.ne_zero_iff.mpr (hs.ne 0))).trans_le (hle 0)
  have h0 : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hs.eq
    rwa [Fin.sum_univ_four] at this
  have hl : ∀ i, u i * (D (u i) / u i) = D (u i) := fun i => mul_div_cancel₀ _ (hs.ne i)
  have h1 : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, h0, map_zero]
  have weighted_sum_over_extensions : ∀ a a' c c' : Fin 4, u a + u a' + u c + u c' = 0 →
      D (u a) + D (u a') + D (u c) + D (u c') = 0 → w (u a + u a') = norm_sup w u →
      pp D w u a c ≤ max (pp D w u a a') (pp D w u c c') := by
    intro a a' c c' e0 e1 e2
    have k := valuation_product_difference_bound_valuation_permutation_invariance_3 w (x := D (u a) / u a) (x' := D (u a') / u a')
      (y := D (u c) / u c) (y' := D (u c') / u c') hN (hle a) (hle a') (hle c) (hle c') e0
      (by rw [hl, hl, hl, hl]; exact e1) e2
    rw [pp_definition_expansion D u w hs, pp_definition_expansion D u w hs, pp_definition_expansion D u w hs]
    rcases le_max_iff.mp k with k | k
    · exact le_max_of_le_left (div_le_div_of_nonneg_right k zero_le)
    · exact le_max_of_le_right (div_le_div_of_nonneg_right k zero_le)
  have h' : w (u 1 + u 0) = norm_sup w u := by rwa [add_comm]
  have p_inverse_properties : pp D w u 0 1 ≤ cross_pair_norm D w u := le_max_left _ _
  have h_pp_eq_e2 : pp D w u 2 3 ≤ cross_pair_norm D w u := le_max_right _ _
  have h_w_pos_2 : pp D w u 1 0 ≤ cross_pair_norm D w u := pp_symmetry_valuation_permutation_invariance_3 D w u 0 1 ▸ p_inverse_properties
  have h_sq_le_cube : pp D w u 3 2 ≤ cross_pair_norm D w u := pp_symmetry_valuation_permutation_invariance_3 D w u 2 3 ▸ h_pp_eq_e2
  have h_pp_nonneg_2 : pp D w u 0 2 ≤ cross_pair_norm D w u := (weighted_sum_over_extensions 0 1 2 3 h0 h1 h).trans (max_le p_inverse_properties h_pp_eq_e2)
  have linear_relation : pp D w u 0 3 ≤ cross_pair_norm D w u :=
    (weighted_sum_over_extensions 0 1 3 2 (by linear_combination h0) (by linear_combination h1) h).trans
      (max_le p_inverse_properties h_sq_le_cube)
  have intersection_preserves_invariants : pp D w u 1 2 ≤ cross_pair_norm D w u :=
    (weighted_sum_over_extensions 1 0 2 3 (by linear_combination h0) (by linear_combination h1) h').trans
      (max_le h_w_pos_2 h_pp_eq_e2)
  have h_pp_nonneg : pp D w u 1 3 ≤ cross_pair_norm D w u :=
    (weighted_sum_over_extensions 1 0 3 2 (by linear_combination h0) (by linear_combination h1) h').trans
      (max_le h_w_pos_2 h_sq_le_cube)
  have h_pp_bound_5 : pp D w u 2 0 ≤ cross_pair_norm D w u := pp_symmetry_valuation_permutation_invariance_3 D w u 0 2 ▸ h_pp_nonneg_2
  have h_pp_bound_2 : pp D w u 3 0 ≤ cross_pair_norm D w u := pp_symmetry_valuation_permutation_invariance_3 D w u 0 3 ▸ linear_relation
  have pp_bound_2 : pp D w u 2 1 ≤ cross_pair_norm D w u := pp_symmetry_valuation_permutation_invariance_3 D w u 1 2 ▸ intersection_preserves_invariants
  have h_pp_bound : pp D w u 3 1 ≤ cross_pair_norm D w u := pp_symmetry_valuation_permutation_invariance_3 D w u 1 3 ▸ h_pp_nonneg
  have pd : ∀ i, pp D w u i i ≤ cross_pair_norm D w u := fun i => by
    rw [pp_definition_expansion D u w hs]
    simp
  unfold pair_sup
  refine Finset.sup_le fun c _ => ?_
  obtain ⟨i, j⟩ := c
  fin_cases i <;> fin_cases j
  exacts [pd 0, p_inverse_properties, h_pp_nonneg_2, linear_relation, h_w_pos_2, pd 1, intersection_preserves_invariants, h_pp_nonneg, h_pp_bound_5, pp_bound_2, pd 2, h_pp_eq_e2, h_pp_bound_2, h_pp_bound, h_sq_le_cube, pd 3]

theorem all_equal_valuation_when_strict {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) (hs : sub_equiv_inductive D u) (hz : cross_pair_norm D w u < pair_sup D w u)
    (h1 : ∀ i j, i ≠ j → w (u i) < norm_sup w u → w (u j) = norm_sup w u) : ∀ i, w (u i) = norm_sup w u := by
  intro i
  by_contra kernel_preservation_bounded_height_polynomials_and_eigenform_exi
  have hi : w (u i) < norm_sup w u :=
    lt_of_le_of_ne (Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ i)) kernel_preservation_bounded_height_polynomials_and_eigenform_exi
  refine hz.not_ge (f_leq_o_when_sum_maximal D u w hs ?_)
  have h0 : u 0 + u 1 = -(u 2 + u 3) := by
    have := hs.eq
    rw [Fin.sum_univ_four] at this
    linear_combination this
  have key : ∀ a b : Fin 4, a ≠ b → w (u a) < norm_sup w u → w (u a + u b) = norm_sup w u := by
    intro a b hab ha
    have hb := h1 a b hab ha
    rw [← hb] at ha ⊢
    exact w.map_add_eq_of_lt_right ha
  fin_cases i
  · exact key 0 1 (by decide) hi
  · rw [add_comm]
    exact key 1 0 (by decide) hi
  · rw [h0, Valuation.map_neg]
    exact key 2 3 (by decide) hi
  · rw [h0, Valuation.map_neg, add_comm]
    exact key 3 2 (by decide) hi

theorem quotient_rule_valuation_permutation_invariance_3_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : derivative_ratio_valuation_dichotomy_main D (g / h) = derivative_ratio_valuation_dichotomy_main D g - derivative_ratio_valuation_dichotomy_main D h := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem holds_under_conditions {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) (hs : sub_equiv_inductive D u) (hz : cross_pair_norm D w u < pair_sup D w u)
    (hu : ∀ i, w (u i) = norm_sup w u) : witt_congruence_pair D w u := by
  have hN : 0 < norm_sup w u := by
    rw [← hu 0]
    exact zero_lt_iff.mpr (w.ne_zero_iff.mpr (hs.ne 0))
  have hpp : ∀ i j, pp D w u i j = w (derivative_ratio_valuation_dichotomy_main D (u i) - derivative_ratio_valuation_dichotomy_main D (u j)) ^ 7 := fun i j => by
    unfold pp
    rw [quotient_rule_valuation_permutation_invariance_3_2 D (hs.ne i) (hs.ne j), map_mul, map_mul, map_pow, hu i, hu j, ← pow_two,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hN.ne')]
  suffices h : w (u 0 + u 1) < norm_sup w u from ⟨hz, by rwa [hu 1], by rwa [hu 3]⟩
  by_contra independent_on_Z
  rw [not_lt] at independent_on_Z
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hs.eq
    rwa [Fin.sum_univ_four] at this
  have hD : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, hsum, map_zero]
  have hL : ∀ i, u i * derivative_ratio_valuation_dichotomy_main D (u i) = D (u i) := fun i => by
    unfold derivative_ratio_valuation_dichotomy_main
    exact mul_div_cancel₀ _ (hs.ne i)
  have key : (u 0 + u 1) * (derivative_ratio_valuation_dichotomy_main D (u 1) - derivative_ratio_valuation_dichotomy_main D (u 3)) =
      -(u 0 * (derivative_ratio_valuation_dichotomy_main D (u 0) - derivative_ratio_valuation_dichotomy_main D (u 1)) + u 2 * (derivative_ratio_valuation_dichotomy_main D (u 2) - derivative_ratio_valuation_dichotomy_main D (u 3))) := by
    linear_combination hD - derivative_ratio_valuation_dichotomy_main D (u 3) * hsum + hL 0 + hL 1 + hL 2 + hL 3
  obtain ⟨M, hM⟩ : ∃ M, M = max (w (derivative_ratio_valuation_dichotomy_main D (u 0) - derivative_ratio_valuation_dichotomy_main D (u 1))) (w (derivative_ratio_valuation_dichotomy_main D (u 2) - derivative_ratio_valuation_dichotomy_main D (u 3))) :=
    ⟨_, rfl⟩
  have height_zero_one_bound : w (derivative_ratio_valuation_dichotomy_main D (u 0) - derivative_ratio_valuation_dichotomy_main D (u 1)) ≤ M := hM ▸ le_max_left _ _
  have h23 : w (derivative_ratio_valuation_dichotomy_main D (u 2) - derivative_ratio_valuation_dichotomy_main D (u 3)) ≤ M := hM ▸ le_max_right _ _
  have h13 : w (derivative_ratio_valuation_dichotomy_main D (u 1) - derivative_ratio_valuation_dichotomy_main D (u 3)) ≤ M := by
    have h1 : w ((u 0 + u 1) * (derivative_ratio_valuation_dichotomy_main D (u 1) - derivative_ratio_valuation_dichotomy_main D (u 3))) ≤ norm_sup w u * M := by
      rw [key, Valuation.map_neg]
      refine w.map_add_le ?_ ?_
      · rw [map_mul, hu 0]
        exact mul_le_mul_of_nonneg_left height_zero_one_bound hN.le
      · rw [map_mul, hu 2]
        exact mul_le_mul_of_nonneg_left h23 hN.le
    rw [map_mul] at h1
    exact le_of_mul_le_mul_left
      ((mul_le_mul_of_nonneg_right independent_on_Z zero_le).trans h1) hN
  have h3 : ∀ i, w (derivative_ratio_valuation_dichotomy_main D (u i) - derivative_ratio_valuation_dichotomy_main D (u 3)) ≤ M := fun i => by
    fin_cases i
    · have e : derivative_ratio_valuation_dichotomy_main D (u 0) - derivative_ratio_valuation_dichotomy_main D (u 3) =
          (derivative_ratio_valuation_dichotomy_main D (u 0) - derivative_ratio_valuation_dichotomy_main D (u 1)) + (derivative_ratio_valuation_dichotomy_main D (u 1) - derivative_ratio_valuation_dichotomy_main D (u 3)) := by ring
      show w (derivative_ratio_valuation_dichotomy_main D (u 0) - derivative_ratio_valuation_dichotomy_main D (u 3)) ≤ M
      rw [e]
      exact w.map_add_le height_zero_one_bound h13
    · exact h13
    · exact h23
    · show w (derivative_ratio_valuation_dichotomy_main D (u 3) - derivative_ratio_valuation_dichotomy_main D (u 3)) ≤ M
      rw [sub_self, map_zero]
      exact zero_le
  have cubic_diophantine_bound_for_helper_fn : ∀ i j, w (derivative_ratio_valuation_dichotomy_main D (u i) - derivative_ratio_valuation_dichotomy_main D (u j)) ≤ M := fun i j => by
    have e : derivative_ratio_valuation_dichotomy_main D (u i) - derivative_ratio_valuation_dichotomy_main D (u j) =
        (derivative_ratio_valuation_dichotomy_main D (u i) - derivative_ratio_valuation_dichotomy_main D (u 3)) - (derivative_ratio_valuation_dichotomy_main D (u j) - derivative_ratio_valuation_dichotomy_main D (u 3)) := by ring
    rw [e]
    exact w.map_sub_le (h3 i) (h3 j)
  have h_power_ineq_3 : M ^ 7 ≤ cross_pair_norm D w u := by
    unfold cross_pair_norm
    rw [hpp, hpp, hM]
    rcases le_total (w (derivative_ratio_valuation_dichotomy_main D (u 0) - derivative_ratio_valuation_dichotomy_main D (u 1))) (w (derivative_ratio_valuation_dichotomy_main D (u 2) - derivative_ratio_valuation_dichotomy_main D (u 3))) with h | h
    · rw [max_eq_right h]
      exact le_max_right _ _
    · rw [max_eq_left h]
      exact le_max_left _ _
  refine absurd hz (not_lt.mpr ?_)
  unfold pair_sup
  refine Finset.sup_le fun c _ => ?_
  rw [hpp]
  exact (pow_le_pow_left₀ zero_le (cubic_diophantine_bound_for_helper_fn _ _) 7).trans h_power_ineq_3

theorem antitone_on_equal_log {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (hl : log_cubed_bound a = log_cubed_bound b) (h : a ≤ b) :
    valuation_int_part b ≤ valuation_int_part a := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  have hxy : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := WithZero.coe_le_coe.mp h
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rcases (Prod.Lex.le_iff).mp hxy with h | ⟨_, h⟩
  · exact absurd hl (ne_of_lt h)
  · exact neg_le_neg h

theorem quotient_rule_valuation_permutation_invariance_3_3 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : valuation_int_part (a / b) = valuation_int_part a - valuation_int_part b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_div]
  simp only [valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_div, ofLex_sub,
    Prod.snd_sub]
  ring

theorem finite_support_negative_sum {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (u : Fin 4 → F) (hu : ∀ i, S.base_valuation (u i) = norm_sup S.base_valuation u) (hM : row_op_closed_property u S) :
    (Function.support fun d => valuation_int_part (norm_sup (S.w d) u)).Finite ∧ ∑ᶠ d, valuation_int_part (norm_sup (S.w d) u) < 0 := by
  obtain ⟨i, j, d0, hi, moller_character_formula⟩ := derivation_ratio_positive S u hM
  have membership_implies_cauchy : u i ≠ 0 := by
    intro h
    simp [h, valuation_int_part] at moller_character_formula
  have u0 : ∀ k, u k ≠ 0 := fun k =>
    (S.base_valuation).ne_zero_iff.mp (by rw [hu k, ← hu i]; exact (S.base_valuation).ne_zero_iff.mpr membership_implies_cauchy)
  have base_valuation : ∀ d k, S.w d (u k) ≠ 0 := fun d k => (S.w d).ne_zero_iff.mpr (u0 k)
  have hex : ∀ d, ∃ k, norm_sup (S.w d) u = S.w d (u k) := fun d => by
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun k => S.w d (u k))
    exact ⟨k, hk⟩
  have hle : ∀ d k, valuation_int_part (norm_sup (S.w d) u) ≤ valuation_int_part (S.w d (u k)) := fun d k => by
    have h1 : S.w d (u k) ≤ norm_sup (S.w d) u :=
      Finset.le_sup (f := fun k => S.w d (u k)) (Finset.mem_univ k)
    obtain ⟨l, hl⟩ := hex d
    rw [hl] at h1 ⊢
    refine antitone_on_equal_log (base_valuation d k) (base_valuation d l) ?_ h1
    rw [S.size, S.size, hu k, hu l]
  have hU : (⋃ k, {d | valuation_int_part (S.w d (u k)) ≠ 0}).Finite :=
    Set.finite_iUnion fun k => S.fin (u k)
  have hsub : (Function.support fun d => valuation_int_part (norm_sup (S.w d) u)) ⊆
      ⋃ k, {d | valuation_int_part (S.w d (u k)) ≠ 0} := by
    intro d hd
    obtain ⟨l, hl⟩ := hex d
    refine Set.mem_iUnion.mpr ⟨l, ?_⟩
    rw [Function.mem_support, hl] at hd
    exact hd
  refine ⟨hU.subset hsub, ?_⟩
  have hlt : valuation_int_part (norm_sup (S.w d0) u) < valuation_int_part (S.w d0 (u j)) := by
    rw [map_div₀, quotient_rule_valuation_permutation_invariance_3_3 (base_valuation d0 j) (base_valuation d0 i)] at moller_character_formula
    have := hle d0 i
    omega
  have hT : (insert d0 (⋃ k, {d | valuation_int_part (S.w d (u k)) ≠ 0})).Finite := hU.insert d0
  have h1 : (Function.support fun d => valuation_int_part (norm_sup (S.w d) u)) ⊆ hT.toFinset := by
    rw [hT.coe_toFinset]
    exact hsub.trans (Set.subset_insert _ _)
  have h2 : (Function.support fun d => valuation_int_part (S.w d (u j))) ⊆ hT.toFinset := by
    rw [hT.coe_toFinset]
    intro d hd
    exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨j, hd⟩)
  rw [← S.sum (u j), finsum_eq_sum_of_support_subset _ h1, finsum_eq_sum_of_support_subset _ h2]
  exact Finset.sum_lt_sum (fun d _ => hle d j)
    ⟨d0, hT.mem_toFinset.mpr (Set.mem_insert _ _), hlt⟩

theorem difference_valuation_bound_valuation_permutation_invariance_3 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) {g h : F} (hg : g ≠ 0)
    (hh : h ≠ 0) :
    S.base_valuation (delta_symbol_half D (S.δ d) g h - delta_symbol_half D S.δ0 g h) ≤ max (S.base_valuation (derivative_ratio_valuation_dichotomy_main D g)) (S.base_valuation (derivative_ratio_valuation_dichotomy_main D h)) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have h2 : (2 : F) ≠ 0 := by
    have : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [this]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have key : ∀ x : F, x ≠ 0 → S.base_valuation ((S.δ d x - S.δ0 x - φ * D x) / (2 * x)) ≤ 1 := by
    intro x hx
    have hx2 : S.base_valuation (2 * x) ≠ 0 := (S.base_valuation).ne_zero_iff.mpr (mul_ne_zero h2 hx)
    rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr hx2), map_mul]
    simpa using hφ x
  have e : delta_symbol_half D (S.δ d) g h - delta_symbol_half D S.δ0 g h =
      (S.δ d g - S.δ0 g - φ * D g) / (2 * g) * derivative_ratio_valuation_dichotomy_main D h -
        (S.δ d h - S.δ0 h - φ * D h) / (2 * h) * derivative_ratio_valuation_dichotomy_main D g := by
    unfold delta_symbol_half symbol derivative_ratio_valuation_dichotomy_main
    field_simp
    ring
  rw [e]
  refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
  · rw [map_mul]
    exact le_trans (mul_le_of_le_one_left' (key g hg)) (le_max_right _ _)
  · rw [map_mul]
    exact le_trans (mul_le_of_le_one_left' (key h hh)) (le_max_left _ _)

theorem bilinear_error_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hA : approximation_sequence 2 w δ) (h2 : (2 : F) ≠ 0) {g h k : F}
    (hg : g ≠ 0) (hh : h ≠ 0) (hk : k ≠ 0) :
    w (delta_symbol_half D δ (g * h) k - delta_symbol_half D δ g k - delta_symbol_half D δ h k) ≤ w (derivative_ratio_valuation_dichotomy_main D k) := by
  have hm := hA.mul g h
  have e : delta_symbol_half D δ (g * h) k - delta_symbol_half D δ g k - delta_symbol_half D δ h k =
      (δ (g * h) - g * δ h - h * δ g) * derivative_ratio_valuation_dichotomy_main D k / (2 * (g * h)) := by
    unfold delta_symbol_half symbol derivative_ratio_valuation_dichotomy_main
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  have hp : 0 < w (2 * (g * h)) :=
    zero_lt_iff.mpr (w.ne_zero_iff.mpr (mul_ne_zero h2 (mul_ne_zero hg hh)))
  rw [e, map_div₀, div_le_iff₀ hp, map_mul, mul_comm (w (derivative_ratio_valuation_dichotomy_main D k)), map_mul, map_mul]
  exact mul_le_mul_left (by simpa using hm) _

theorem multiplicative_rule {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : valuation_int_part (a * b) = valuation_int_part a + valuation_int_part b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp only [valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add]
  ring

theorem power_rule_valuation_permutation_invariance_3 {a : Γ} (ha : a ≠ 0) (n : ℕ) : valuation_int_part (a ^ n) = n * valuation_int_part a := by
  induction n with
  | zero =>
    rw [pow_zero, ← WithZero.coe_one]
    simp [valuation_int_part]
    rfl
  | succ n ih =>
    rw [pow_succ, multiplicative_rule (pow_ne_zero n ha) ha, ih]
    push_cast
    ring

theorem valuation_strictly_increasing_on_equal_class {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (ho : valuation_int_part a = valuation_int_part b) (h : a < b) :
    log_cubed_bound a < log_cubed_bound b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  have hxy : Multiplicative.toAdd x < Multiplicative.toAdd y := WithZero.coe_lt_coe.mp h
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at ho ⊢
  rcases (Prod.Lex.lt_iff).mp hxy with h | ⟨_, h⟩
  · exact h
  · exact absurd ho h.ne

theorem valuation_order_from {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : log_cubed_bound a < log_cubed_bound b) : a < b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [log_cubed_bound, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
  refine WithZero.coe_lt_coe.mpr ?_
  show Multiplicative.toAdd x < Multiplicative.toAdd y
  exact (Prod.Lex.lt_iff).mpr (Or.inl h)

theorem derivation_weight_monotone_on_valued_pair {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) {x y : F} (h : S.base_valuation x < S.base_valuation y) (d : S.Dir) :
    S.w d x < S.w d y := by
  have hy : y ≠ 0 := by
    rintro rfl
    simp at h
  by_cases hx : x = 0
  · rw [hx, map_zero]
    exact zero_lt_iff.mpr ((S.w d).ne_zero_iff.mpr hy)
  refine valuation_order_from ((S.w d).ne_zero_iff.mpr hx) ((S.w d).ne_zero_iff.mpr hy) ?_
  rw [S.size, S.size]
  exact valuation_strictly_increasing_on_equal_class ((S.base_valuation).ne_zero_iff.mpr hx) ((S.base_valuation).ne_zero_iff.mpr hy)
    (by rw [S.valuation_int_zero, S.valuation_int_zero]) h

theorem derivation_weight_equal_under_valuation_condition {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) {x y : F} (h : S.base_valuation (x - y) < S.base_valuation y)
    (d : S.Dir) : S.w d x = S.w d y := by
  have h' := derivation_weight_monotone_on_valued_pair S h d
  calc S.w d x = S.w d ((x - y) + y) := by rw [sub_add_cancel]
    _ = S.w d y := (S.w d).map_add_eq_of_lt_right h'

theorem pp_equals_to_seventh_power {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, w (u i) = norm_sup w u)
    (valuation_bound_submodule_2 : norm_sup w u ≠ 0) (i j : Fin 4) : pp D w u i j = w (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ^ 7 := by
  unfold pp
  rw [map_mul, map_mul, map_pow]
  simp only [hu]
  rw [← pow_two, mul_div_cancel_left₀ _ (pow_ne_zero 2 valuation_bound_submodule_2)]

theorem nondegeneracy_preserved_under_direction {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) {u : Fin 4 → F} (kernel_nonzero_3 : ∀ i, u i ≠ 0)
    (hN : witt_congruence_pair D S.base_valuation u) (d : S.Dir) : witt_congruence_pair D (S.w d) u := by
  obtain ⟨hz, h1, h3⟩ := hN
  refine ⟨?_, derivation_weight_monotone_on_valued_pair S h1 d, derivation_weight_monotone_on_valued_pair S h3 d⟩
  have hpos : ∀ w : Valuation F Γ, 0 < norm_sup w u ^ 2 := fun w => by
    refine pow_pos ((zero_lt_iff.mpr (w.ne_zero_iff.mpr (kernel_nonzero_3 0))).trans_le ?_) 2
    exact Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ 0)
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun c => pp D S.base_valuation u c.1 c.2)
  have hep : pair_sup D S.base_valuation u = pp D S.base_valuation u c.1 c.2 := hc
  have step : ∀ i j, pp D S.base_valuation u i j ≤ cross_pair_norm D S.base_valuation u →
      pp D (S.w d) u i j < pp D (S.w d) u c.1 c.2 := by
    intro i j hij
    have h0 : pp D S.base_valuation u i j < pp D S.base_valuation u c.1 c.2 := by
      rw [← hep]
      exact hij.trans_lt hz
    unfold pp at h0 ⊢
    rw [div_lt_div_iff_of_pos_right (hpos _)] at h0 ⊢
    exact derivation_weight_monotone_on_valued_pair S h0 d
  have hd : pp D (S.w d) u c.1 c.2 ≤ pair_sup D (S.w d) u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2) (Finset.mem_univ c)
  exact (max_lt (step 0 1 (le_max_left _ _)) (step 2 3 (le_max_right _ _))).trans_le hd

theorem delta0_weighted_bound_inequality {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : setup_data u S q0 q I)
    (hz : cross_pair_norm D S.base_valuation u < pair_sup D S.base_valuation u) (hu : ∀ i, S.base_valuation (u i) = norm_sup S.base_valuation u)
    (hN : witt_congruence_pair D S.base_valuation u) : case_bound D S.base_valuation S.δ0 u ^ 14 < total_rank_sum D S.base_valuation S.δ0 u := by
  obtain ⟨L, hs, hb, rational_in_zmultiples_implies_zero, hf, hT, hM, -⟩ := hS
  obtain ⟨-, h_im_bound, h_cond_2, -, -, -⟩ := L
  have kernel_nonzero_3 := hs.ne
  have height_zero_one_bound : u 0 + u 1 ≠ 0 := hs.off 0 1 (by decide)
  have valuation_bound_submodule_2 : norm_sup S.base_valuation u ≠ 0 := by
    rw [← hu 0]
    exact (S.base_valuation).ne_zero_iff.mpr (kernel_nonzero_3 0)
  have h_pow_le_pow_6 : S.base_valuation 2 < 1 := by simpa using S.small
  have h_derivation_kernel : ∀ d, S.w d 2 < 1 := fun d => by
    have := derivation_weight_monotone_on_valued_pair S (x := 2) (y := 1) (by rwa [map_one]) d
    rwa [map_one] at this
  obtain ⟨pair_relation_def, -, h_witness_7⟩ := h_im_bound K F D u hs S.base_valuation S.δ0 q0 h_pow_le_pow_6 S.alpha_idempotent_on_projection rational_in_zmultiples_implies_zero
  have h_matrix_eq := h_witness_7 hz
  have j_eq_inv_mul : case_bound D S.base_valuation S.δ0 u ^ 14 ≤ key_bound D S.base_valuation S.δ0 u := by
    unfold key_bound
    exact le_max_of_le_right (le_max_right _ _)
  by_contra hlt
  have hle : total_rank_sum D S.base_valuation S.δ0 u ≤ case_bound D S.base_valuation S.δ0 u ^ 14 := not_lt.mp hlt
  have tower_height_le_j : case_bound D S.base_valuation S.δ0 u ^ 14 = total_rank_sum D S.base_valuation S.δ0 u := le_antisymm (j_eq_inv_mul.trans_eq h_matrix_eq.symm) hle
  have j_squared_eq_neg_one : case_bound D S.base_valuation S.δ0 u ≠ 0 := by
    have one_minus_s_sq : case_bound D S.base_valuation S.δ0 u ^ 14 ≠ 0 := tower_height_le_j ▸ pair_relation_def
    exact fun h => one_minus_s_sq (by rw [h]; norm_num)
  have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio S.base_valuation u = 1 := by
    unfold min_pair_ratio
    rw [hu 0, hu 1, hu 2, hu 3, max_self, min_self, div_self valuation_bound_submodule_2]
  have h_e_le_m : pair_sup D S.base_valuation u * cross_pair_norm D S.base_valuation u ≤ case_bound D S.base_valuation S.δ0 u ^ 2 := by
    have coordinate_satisfies_H : (pair_sup D S.base_valuation u * cross_pair_norm D S.base_valuation u) ^ 7 ≤ key_bound D S.base_valuation S.δ0 u := by
      unfold key_bound
      exact le_max_of_le_left (le_max_left _ _)
    have h : (pair_sup D S.base_valuation u * cross_pair_norm D S.base_valuation u) ^ 7 ≤ (case_bound D S.base_valuation S.δ0 u ^ 2) ^ 7 := by
      rw [← pow_mul]
      exact coordinate_satisfies_H.trans (h_matrix_eq.symm.le.trans hle)
    exact le_of_pow_le_pow_left₀ (by norm_num) zero_le h
  have h_sup_le_sup : (S.base_valuation (u 0 + u 1) / norm_sup S.base_valuation u) ^ 7 * pair_sup D S.base_valuation u ^ 2 ≤ case_bound D S.base_valuation S.δ0 u ^ 2 := by
    have hz2 : ((S.base_valuation (u 0 + u 1) / norm_sup S.base_valuation u) ^ 7 * pair_sup D S.base_valuation u ^ 2 / min_pair_ratio S.base_valuation u ^ 5) ^ 7 ≤
        key_bound D S.base_valuation S.δ0 u := by
      unfold key_bound
      exact le_max_of_le_left (le_max_right _ _)
    rw [eval2_homogeneous_scaling_compatible_embedding_lifting, one_pow, div_one] at hz2
    have h : ((S.base_valuation (u 0 + u 1) / norm_sup S.base_valuation u) ^ 7 * pair_sup D S.base_valuation u ^ 2) ^ 7 ≤
        (case_bound D S.base_valuation S.δ0 u ^ 2) ^ 7 := by
      rw [← pow_mul]
      exact hz2.trans (h_matrix_eq.symm.le.trans hle)
    exact le_of_pow_le_pow_left₀ (by norm_num) zero_le h
  have h_e_eq_zero : pair_sup D S.base_valuation u ≠ 0 := (zero_le.trans_lt hz).ne'
  have hB1 : S.base_valuation (u 0 + u 1) / norm_sup S.base_valuation u < 1 := by
    rw [div_lt_one₀ (zero_lt_iff.mpr valuation_bound_submodule_2), ← hu 1]
    exact hN.2.1
  have hB0 : S.base_valuation (u 0 + u 1) / norm_sup S.base_valuation u ≠ 0 := div_ne_zero ((S.base_valuation).ne_zero_iff.mpr height_zero_one_bound) valuation_bound_submodule_2
  have hc1 : (S.base_valuation (u 0 + u 1) / norm_sup S.base_valuation u) ^ 7 * pair_sup D S.base_valuation u < case_bound D S.base_valuation S.δ0 u := by
    refine lt_of_pow_lt_pow_left₀ 2 zero_le ?_
    have hp : 0 < (S.base_valuation (u 0 + u 1) / norm_sup S.base_valuation u) ^ 7 * pair_sup D S.base_valuation u ^ 2 :=
      zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ hB0) (pow_ne_zero _ h_e_eq_zero))
    calc ((S.base_valuation (u 0 + u 1) / norm_sup S.base_valuation u) ^ 7 * pair_sup D S.base_valuation u) ^ 2
        = (S.base_valuation (u 0 + u 1) / norm_sup S.base_valuation u) ^ 7 *
          ((S.base_valuation (u 0 + u 1) / norm_sup S.base_valuation u) ^ 7 * pair_sup D S.base_valuation u ^ 2) := by
          rw [mul_pow, pow_two ((S.base_valuation (u 0 + u 1) / norm_sup S.base_valuation u) ^ 7), mul_assoc]
      _ < (S.base_valuation (u 0 + u 1) / norm_sup S.base_valuation u) ^ 7 * pair_sup D S.base_valuation u ^ 2 :=
          mul_lt_of_lt_one_left hp (pow_lt_one₀ zero_le hB1 (by norm_num))
      _ ≤ case_bound D S.base_valuation S.δ0 u ^ 2 := h_sup_le_sup
  have norm_inv_two_complex_le_one : cross_pair_norm D S.base_valuation u < case_bound D S.base_valuation S.δ0 u := by
    rcases eq_or_ne (cross_pair_norm D S.base_valuation u) 0 with h | h
    · rw [h]
      exact zero_lt_iff.mpr j_squared_eq_neg_one
    · refine lt_of_pow_lt_pow_left₀ 2 zero_le ?_
      calc cross_pair_norm D S.base_valuation u ^ 2 = cross_pair_norm D S.base_valuation u * cross_pair_norm D S.base_valuation u := pow_two _
        _ < pair_sup D S.base_valuation u * cross_pair_norm D S.base_valuation u := mul_lt_mul_of_pos_right hz (zero_lt_iff.mpr h)
        _ ≤ case_bound D S.base_valuation S.δ0 u ^ 2 := h_e_le_m
  have hP : S.base_valuation (∏ i, u i) = norm_sup S.base_valuation u ^ 4 := by
    rw [map_prod, Fin.prod_univ_four, hu, hu, hu, hu]
    simp only [pow_succ, pow_zero, one_mul]
  have h_j_le_span : case_bound D S.base_valuation S.δ0 u = S.base_valuation ((∏ i, u i) * sum_ratio_term D S.δ0 u ^ 7) * norm_sup S.base_valuation u ^ 3 := by
    unfold case_bound
    rw [if_pos hN]
  have left_kernel_of_one_minus_eps : case_bound D S.base_valuation S.δ0 u = S.base_valuation (u 3 * sum_ratio_term D S.δ0 u) ^ 7 := by
    rw [h_j_le_span, map_mul, map_pow, hP, map_mul, mul_pow, hu 3, mul_right_comm, ← pow_add]
  have sup_bound_implies : ∀ i j, pp D S.base_valuation u i j ≤ pair_sup D S.base_valuation u := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.base_valuation u c.1 c.2) (Finset.mem_univ (i, j))
  have analytic_approx : S.base_valuation ((u 0 + u 1) / u 1) * S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) <
      S.base_valuation (u 3 * sum_ratio_term D S.δ0 u) := by
    refine lt_of_pow_lt_pow_left₀ 7 zero_le ?_
    rw [← left_kernel_of_one_minus_eps, mul_pow, map_div₀, hu 1, ← pp_equals_to_seventh_power D S.base_valuation u hu valuation_bound_submodule_2 1 3]
    exact (mul_le_mul_right (sup_bound_implies 1 3) _).trans_lt hc1
  have fiber_product_construction : (u 0 + u 1) / u 1 * derivative_ratio_valuation_dichotomy_main D ((u 0 + u 1) / u 3) = -(u 2 / u 1) * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) := by
    have h1 := kernel_nonzero_3 1
    have h2 := kernel_nonzero_3 2
    have h3 := kernel_nonzero_3 3
    have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
      have := hs.eq
      rwa [Fin.sum_univ_four] at this
    have h_derivative : D ((u 0 + u 1) / u 3) = -D (u 2 / u 3) := by
      have e : (u 0 + u 1) / u 3 = -(u 2 / u 3) - 1 := by
        field_simp
        linear_combination hsum
      rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
    unfold derivative_ratio_valuation_dichotomy_main
    rw [h_derivative]
    field_simp
  have iterated_tower_bounds_2 : S.base_valuation ((u 0 + u 1) / u 1) * S.base_valuation (derivative_ratio_valuation_dichotomy_main D ((u 0 + u 1) / u 3)) <
      S.base_valuation (u 3 * sum_ratio_term D S.δ0 u) := by
    refine lt_of_pow_lt_pow_left₀ 7 zero_le ?_
    rw [← left_kernel_of_one_minus_eps, ← map_mul, fiber_product_construction, map_mul, Valuation.map_neg, map_div₀, hu 1, hu 2, div_self valuation_bound_submodule_2,
      one_mul, ← pp_equals_to_seventh_power D S.base_valuation u hu valuation_bound_submodule_2 2 3]
    exact (le_max_right _ _ : pp D S.base_valuation u 2 3 ≤ cross_pair_norm D S.base_valuation u).trans_lt norm_inv_two_complex_le_one
  have ratio_bilinear_derivation_difference : ∀ δ : F → F, u 3 * sum_ratio_term D δ u =
      (u 0 + u 1) / u 1 * delta_symbol_half D δ (u 1 / u 3) ((u 0 + u 1) / u 3) := by
    intro δ
    have h1 := kernel_nonzero_3 1
    have h3 := kernel_nonzero_3 3
    unfold sum_ratio_term
    field_simp
  rw [ratio_bilinear_derivation_difference] at analytic_approx iterated_tower_bounds_2
  have v_le_bound_expr : ∀ d, S.w d (sum_ratio_term D (S.δ d) u) = S.w d (sum_ratio_term D S.δ0 u) := by
    intro d
    have hd := derivation_weight_equal_under_valuation_condition S (x := u 3 * sum_ratio_term D (S.δ d) u) (y := u 3 * sum_ratio_term D S.δ0 u) ?_ d
    · rw [map_mul, map_mul] at hd
      exact mul_left_cancel₀ ((S.w d).ne_zero_iff.mpr (kernel_nonzero_3 3)) hd
    · rw [ratio_bilinear_derivation_difference, ratio_bilinear_derivation_difference, ← mul_sub, map_mul]
      rcases le_max_iff.mp (difference_valuation_bound_valuation_permutation_invariance_3 S d (div_ne_zero (kernel_nonzero_3 1) (kernel_nonzero_3 3)) (div_ne_zero height_zero_one_bound (kernel_nonzero_3 3)))
        with h | h
      · exact (mul_le_mul_right h _).trans_lt analytic_approx
      · exact (mul_le_mul_right h _).trans_lt iterated_tower_bounds_2
  have hg : (∏ i, u i) * sum_ratio_term D S.δ0 u ^ 7 ≠ 0 := by
    intro h
    apply j_squared_eq_neg_one
    rw [h_j_le_span, h, map_zero, zero_mul]
  have cubic_diophantine_bound_for_helper_fn : ∀ d, 0 ≤ valuation_int_part (S.w d ((∏ i, u i) * sum_ratio_term D S.δ0 u ^ 7)) + 3 * valuation_int_part (norm_sup (S.w d) u) := by
    intro d
    have h_det_nonzero := nondegeneracy_preserved_under_direction S kernel_nonzero_3 hN d
    obtain ⟨h_obtained_5, -, h_last_component_5⟩ := h_im_bound K F D u hs (S.w d) (S.δ d) (q d) (h_derivation_kernel d) (S.ap d) (hf d)
    have h_has_fderiv_2 := h_last_component_5 h_det_nonzero.1
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun k => S.w d (u k))
    have hnA : norm_sup (S.w d) u = S.w d (u k) := hk
    have h_case_bound_2 : case_bound D (S.w d) (S.δ d) u =
        S.w d ((∏ i, u i) * sum_ratio_term D S.δ0 u ^ 7) * norm_sup (S.w d) u ^ 3 := by
      unfold case_bound
      rw [if_pos h_det_nonzero]
      simp only [map_mul, map_pow, v_le_bound_expr d]
    have hG : (∏ i, u i) * sum_ratio_term D S.δ0 u ^ 7 * u k ^ 3 ≠ 0 := mul_ne_zero hg (pow_ne_zero _ (kernel_nonzero_3 k))
    have h_case_bound : case_bound D (S.w d) (S.δ d) u = S.w d ((∏ i, u i) * sum_ratio_term D S.δ0 u ^ 7 * u k ^ 3) := by
      rw [h_case_bound_2, hnA, map_mul (S.w d) _ (u k ^ 3), map_pow]
    have h_left_kernel_3 : case_bound D S.base_valuation S.δ0 u = S.base_valuation ((∏ i, u i) * sum_ratio_term D S.δ0 u ^ 7 * u k ^ 3) := by
      rw [h_j_le_span, map_mul S.base_valuation _ (u k ^ 3), map_pow, hu k]
    have hlg : log_cubed_bound (case_bound D (S.w d) (S.δ d) u ^ 14) = log_cubed_bound (total_rank_sum D (S.w d) (S.δ d) u) := by
      rw [h_cond_2 K F D u hs S q0 q hb rational_in_zmultiples_implies_zero hf d, h_case_bound, ← map_pow, S.size, map_pow, ← h_left_kernel_3, tower_height_le_j]
    have h_case_bound_le_sum : case_bound D (S.w d) (S.δ d) u ^ 14 ≤ total_rank_sum D (S.w d) (S.δ d) u := by
      rw [h_has_fderiv_2]
      unfold key_bound
      exact le_max_of_le_right (le_max_right _ _)
    have h_case_nonzero : case_bound D (S.w d) (S.δ d) u ≠ 0 := by
      rw [h_case_bound]
      exact (S.w d).ne_zero_iff.mpr hG
    have specialized_chart_implication := antitone_on_equal_log (pow_ne_zero 14 h_case_nonzero) h_obtained_5 hlg h_case_bound_le_sum
    have hfl : valuation_int_part (total_rank_sum D (S.w d) (S.δ d) u) = 0 := hT.1 d
    have hgd : S.w d ((∏ i, u i) * sum_ratio_term D S.δ0 u ^ 7) ≠ 0 := (S.w d).ne_zero_iff.mpr hg
    have hnd : norm_sup (S.w d) u ≠ 0 := by
      rw [hnA]
      exact (S.w d).ne_zero_iff.mpr (kernel_nonzero_3 k)
    rw [hfl, power_rule_valuation_permutation_invariance_3 h_case_nonzero, h_case_bound_2, multiplicative_rule hgd (pow_ne_zero 3 hnd),
      power_rule_valuation_permutation_invariance_3 hnd] at specialized_chart_implication
    push_cast at specialized_chart_implication
    omega
  obtain ⟨gen_set_finite, sum_swap_2⟩ := finite_support_negative_sum S u hu hM
  have h3 : (Function.support fun d => 3 * valuation_int_part (norm_sup (S.w d) u)).Finite := by
    refine gen_set_finite.subset fun d hd => ?_
    simp only [Function.mem_support] at hd ⊢
    intro h
    exact hd (by rw [h, mul_zero])
  have h_sum_bound_5 : ∑ᶠ d, (valuation_int_part (S.w d ((∏ i, u i) * sum_ratio_term D S.δ0 u ^ 7)) + 3 * valuation_int_part (norm_sup (S.w d) u)) =
      3 * ∑ᶠ d, valuation_int_part (norm_sup (S.w d) u) := by
    rw [finsum_add_distrib (S.fin _) h3, S.sum, zero_add, mul_finsum]
  have hnn := finsum_nonneg cubic_diophantine_bound_for_helper_fn
  rw [h_sum_bound_5] at hnn
  omega

theorem multiplicative_valuation_permutation_invariance_3_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    derivative_ratio_valuation_dichotomy_main D (g * h) = derivative_ratio_valuation_dichotomy_main D g + derivative_ratio_valuation_dichotomy_main D h := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem negation_invariant_valuation_permutation_invariance_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : derivative_ratio_valuation_dichotomy_main D (-g) = derivative_ratio_valuation_dichotomy_main D g := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [map_neg, neg_div_neg_eq]

theorem max_square_pow49_bound {R x y : Γ} (hx : (x ^ 2) ^ 49 < R) (hy : (y ^ 2) ^ 49 < R) :
    (max x y ^ 2) ^ 49 < R := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]
    exact hy
  · rw [max_eq_left h]
    exact hx

theorem delta_neg_one_valuation_bound_valuation_permutation_invariance_3 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hA : approximation_sequence 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h0 : δ 0 = 0 := by
    have := hA.mul 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at this
    exact (w.zero_iff).mp (le_antisymm this zero_le)
  have h1 : w (δ 1) ≤ w 2 := by
    have := hA.mul 1 1
    simp only [mul_one, one_mul, map_one, Nat.cast_ofNat] at this
    rw [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at this
    exact this
  have h2 := hA.add 1 (-1)
  rw [add_neg_cancel, Valuation.map_neg, max_self, map_one, mul_one, h0] at h2
  simp only [Nat.cast_ofNat] at h2
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact Valuation.map_sub_le w (by rw [Valuation.map_neg]; exact h2) h1

theorem of_equal_valuations {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (hvw : ∀ i, w (v i) = w (v 3)) : norm_sup w v = w (v 3) :=
  le_antisymm (Finset.sup_le fun i _ => (hvw i).le)
    (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 3))

theorem equals_power_of_valuation {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (boolean_component_weight : ∀ i, v i ≠ 0) (hvw : ∀ i, w (v i) = w (v 3)) (E : F) :
    valuation_lt_r w v E = w (v 3 * E) ^ 49 := by
  have hN : w (v 3) ≠ 0 := w.ne_zero_iff.mpr (boolean_component_weight 3)
  have hC : w (v 0 / v 3 * (v 1 / v 3) ^ 2 * (v 2 / v 3) ^ 2) = 1 := by
    simp only [map_mul, map_div₀, map_pow, hvw, div_self hN, one_pow, mul_one]
  have e : (∏ i, v i) ^ 2 * E ^ 7 / v 0 =
      (v 3 * E) ^ 7 * (v 0 / v 3 * (v 1 / v 3) ^ 2 * (v 2 / v 3) ^ 2) := by
    rw [Fin.prod_univ_four]
    have := boolean_component_weight 0
    have := boolean_component_weight 1
    have := boolean_component_weight 2
    have := boolean_component_weight 3
    field_simp
  unfold valuation_lt_r
  rw [e, Valuation.map_mul, Valuation.map_pow, hC, mul_one, ← pow_mul]

theorem formula_via {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F) (boolean_component_weight : ∀ i, v i ≠ 0)
    (hvw : ∀ i, w (v i) = w (v 3)) (hN : witt_congruence_pair D w v) :
    case_bound D w δ v = w ((v 0 + v 1) / v 3 * delta_symbol_half D δ (v 1 / v 3) ((v 0 + v 1) / v 3)) ^ 7 := by
  have h_scaled_bound_5 : w (v 3) ≠ 0 := w.ne_zero_iff.mpr (boolean_component_weight 3)
  have hC : w (v 0 / v 1 * (v 2 / v 1) * (v 3 / v 1) ^ 4) = 1 := by
    simp only [map_mul, map_div₀, map_pow, hvw, div_self h_scaled_bound_5, one_pow, mul_one]
  have e : (∏ i, v i) * ((v 0 + v 1) * delta_symbol_half D δ (v 1 / v 3) ((v 0 + v 1) / v 3) / (v 1 * v 3)) ^ 7 *
      v 3 ^ 3 = ((v 0 + v 1) / v 3 * delta_symbol_half D δ (v 1 / v 3) ((v 0 + v 1) / v 3)) ^ 7 *
      (v 0 / v 1 * (v 2 / v 1) * (v 3 / v 1) ^ 4) := by
    rw [Fin.prod_univ_four]
    have := boolean_component_weight 0
    have := boolean_component_weight 1
    have := boolean_component_weight 2
    have := boolean_component_weight 3
    field_simp
  unfold case_bound sum_ratio_term
  rw [if_pos hN, of_equal_valuations w v hvw, ← Valuation.map_pow w (v 3) 3, ← Valuation.map_mul w, e,
    Valuation.map_mul, Valuation.map_pow, hC, mul_one]

theorem valuation_bound_delta_neg_one_times_b {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : approximation_sequence 2 w δ)
    (h2 : (2 : F) ≠ 0) {b : F} (hb : b ≠ 0) : w (b * delta_symbol_half D δ (-1) b) ≤ w (D b) := by
  have e : b * delta_symbol_half D δ (-1) b = -(δ (-1) / 2) * D b := by
    unfold delta_symbol_half symbol
    rw [map_neg, Derivation.map_one_eq_zero]
    field_simp
    ring
  have w_le_a_w : 0 < w 2 := zero_lt_iff.mpr (w.ne_zero_iff.mpr h2)
  rw [e, Valuation.map_mul, Valuation.map_neg]
  refine mul_le_of_le_one_left' ?_
  rw [map_div₀, div_le_one₀ w_le_a_w]
  exact delta_neg_one_valuation_bound_valuation_permutation_invariance_3 w δ hA

theorem product_expansion_identity_valuation_permutation_invariance_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) {U V b : F} (hU : U ≠ 0) (hV : V ≠ 0) :
    (b ^ 2 * submodule_x D δ q (U * V) b + b * derivative_ratio_valuation_dichotomy_main D (U * V) * (derivative_ratio_valuation_dichotomy_main D b - derivative_ratio_valuation_dichotomy_main D (U * V))) -
      (b ^ 2 * submodule_x D δ q U b + b * derivative_ratio_valuation_dichotomy_main D U * (derivative_ratio_valuation_dichotomy_main D b - derivative_ratio_valuation_dichotomy_main D U)) =
    b ^ 2 * (submodule_x D δ q (U * V) b - submodule_x D δ q U b - submodule_x D δ q V b) + b ^ 2 * submodule_x D δ q V b +
      derivative_ratio_valuation_dichotomy_main D V * (b * derivative_ratio_valuation_dichotomy_main D b - 2 * b * derivative_ratio_valuation_dichotomy_main D U - b * derivative_ratio_valuation_dichotomy_main D V) := by
  rw [multiplicative_valuation_permutation_invariance_3_3 D hU hV]
  ring

theorem mul_max_le_of_mul_le {a p q r M : Γ} (hp : a * p ≤ M) (hq : a * q ≤ M)
    (hr : a * r ≤ M) : a * max p (max q r) ≤ M := by
  rcases le_total p (max q r) with h | h
  · rw [max_eq_right h]
    rcases le_total q r with h' | h'
    · rw [max_eq_right h']
      exact hr
    · rw [max_eq_left h']
      exact hq
  · rw [max_eq_left h]
    exact hp

theorem valuation_bound_swap_sum {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F) (R : Γ)
    (kernel_nonzero_3 : ∀ i, u i ≠ 0) (hu : ∀ i, w (u i) = w (u 3)) (hoff : u 0 + u 1 ≠ 0)
    (hsum : u 0 + u 1 + u 2 + u 3 = 0) (exists_lift_with_decomposition : w 2 < 1) (hA : approximation_sequence 2 w δ) (hF : q_add_mul_structure w δ q)
    (h2 : (2 : F) ≠ 0)
    (analyticity_hyp : ∀ g h g', g ≠ 0 → h ≠ 0 → g' ≠ 0 → w (submodule_x D δ q (g * g') h - submodule_x D δ q g h -
      submodule_x D δ q g' h) ≤ w 2 * max (size D w δ g h) (size D w δ g' h) ^ 2)
    (hb : w (u 0 + u 1) < w (u 3)) (hR : R ≠ 0)
    (hm : (max (w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1))) (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3))) ^ 2) ^ 49 < R)
    (hJ1 : (w ((u 0 + u 1) / u 3 * delta_symbol_half D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2) ^ 49 < R)
    (j_squared_eq_neg_one : (w ((u 0 + u 1) / u 3 * delta_symbol_half D δ (u 0 / u 3) ((u 0 + u 1) / u 3)) ^ 2) ^ 49 < R)
    (hX : w (u 3 * (normalized_cross_term D δ q (u ∘ swap 0 1) / u 1)) ^ 49 ≤ R) :
    w (u 3 * (normalized_cross_term D δ q u / u 0 + normalized_cross_term D δ q (u ∘ swap 0 1) / u 1)) ^ 49 < R := by
  obtain ⟨b, b_def_3⟩ : ∃ b, b = (u 0 + u 1) / u 3 := ⟨_, rfl⟩
  obtain ⟨U, submatrix_def⟩ : ∃ U, U = -u 1 / u 3 := ⟨_, rfl⟩
  obtain ⟨V, h_eval⟩ : ∃ V, V = u 0 / u 1 := ⟨_, rfl⟩
  obtain ⟨x, h_x_def⟩ : ∃ x, x = u 1 / u 3 := ⟨_, rfl⟩
  have h_measure_bound := kernel_nonzero_3 0
  have hne1 := kernel_nonzero_3 1
  have hne2 := kernel_nonzero_3 2
  have h_valid_configuration := kernel_nonzero_3 3
  have corollary_Q : b ≠ 0 := by rw [b_def_3]; exact div_ne_zero hoff h_valid_configuration
  have h_bound_26 : U ≠ 0 := by rw [submatrix_def]; exact div_ne_zero (neg_ne_zero.mpr hne1) h_valid_configuration
  have hV0 : V ≠ 0 := by rw [h_eval]; exact div_ne_zero h_measure_bound hne1
  have hx0 : x ≠ 0 := by rw [h_x_def]; exact div_ne_zero hne1 h_valid_configuration
  have hN : w (u 3) ≠ 0 := w.ne_zero_iff.mpr h_valid_configuration
  have unit : ∀ i j, w (u i / u j) = 1 := fun i j => by rw [map_div₀, hu i, hu j, div_self hN]
  have hwb : w b < 1 := by
    rw [b_def_3, map_div₀, div_lt_one₀ (zero_lt_iff.mpr hN)]
    exact hb
  have h_w_le_one : w b ≤ 1 := hwb.le
  have j_pow_eq_inv : w 2 ≤ 1 := exists_lift_with_decomposition.le
  have hbu : u 0 = b * u 3 - u 1 := by rw [b_def_3]; field_simp; ring
  have h1b : 1 + b = -(u 2 / u 3) := by
    rw [b_def_3]
    field_simp
    linear_combination hsum
  have h_one_add : w (1 + b) = 1 := by rw [h1b, Valuation.map_neg, unit]
  have h_one_add_b_ne_zero : 1 + b ≠ 0 := by
    intro h
    rw [h, map_zero] at h_one_add
    exact zero_ne_one h_one_add
  obtain ⟨unit_X_power, h_x_le_u⟩ : ∃ X, X = b ^ 2 * submodule_x D δ q U b + b * derivative_ratio_valuation_dichotomy_main D U * (derivative_ratio_valuation_dichotomy_main D b - derivative_ratio_valuation_dichotomy_main D U) :=
    ⟨_, rfl⟩
  obtain ⟨adj_sylvester, h_sieve_params⟩ : ∃ X, X = b ^ 2 * submodule_x D δ q (U * V) b +
      b * derivative_ratio_valuation_dichotomy_main D (U * V) * (derivative_ratio_valuation_dichotomy_main D b - derivative_ratio_valuation_dichotomy_main D (U * V)) := ⟨_, rfl⟩
  have mul_nonneg_result : normalized_cross_term D δ q u = unit_X_power / (1 + b) ^ 2 := by
    rw [h_x_le_u, b_def_3, submatrix_def]
    rfl
  have e0 : (u ∘ swap (0 : Fin 4) 1) 0 = u 1 := by simp [swap_apply_left]
  have e1 : (u ∘ swap (0 : Fin 4) 1) 1 = u 0 := by simp [swap_apply_right]
  have ratio_bilinear_derivation_difference : (u ∘ swap (0 : Fin 4) 1) 3 = u 3 := by
    simp [swap_apply_of_ne_of_ne (show (3 : Fin 4) ≠ 0 by decide)
      (show (3 : Fin 4) ≠ 1 by decide)]
  have h_val_lt_one_10 : normalized_cross_term D δ q (u ∘ swap 0 1) = adj_sylvester / (1 + b) ^ 2 := by
    have hUV : U * V = -u 0 / u 3 := by rw [submatrix_def, h_eval]; field_simp
    rw [h_sieve_params, hUV, b_def_3]
    simp only [normalized_cross_term, e0, e1, ratio_bilinear_derivation_difference, add_comm (u 1) (u 0)]
  have hsplit : u 3 * (normalized_cross_term D δ q u / u 0 + normalized_cross_term D δ q (u ∘ swap 0 1) / u 1) =
      u 3 / u 0 * (u 3 / u 1) * (u 1 / u 3 * (unit_X_power - adj_sylvester) + b * adj_sylvester) / (1 + b) ^ 2 := by
    rw [mul_nonneg_result, h_val_lt_one_10]
    field_simp
    rw [hbu]
    ring
  have h_span_bound : w adj_sylvester ^ 49 ≤ R := by
    have e : u 3 * (normalized_cross_term D δ q (u ∘ swap 0 1) / u 1) = u 3 / u 1 * adj_sylvester / (1 + b) ^ 2 := by
      rw [h_val_lt_one_10]
      field_simp
    rw [e, map_div₀, Valuation.map_mul, unit, one_mul, Valuation.map_pow, h_one_add, one_pow,
      div_one] at hX
    exact hX
  obtain ⟨m, h_m_def⟩ : ∃ m, m = max (w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1))) (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3))) := ⟨_, rfl⟩
  rw [← h_m_def] at hm
  have hwa : w (derivative_ratio_valuation_dichotomy_main D V) ≤ m := by rw [h_m_def, h_eval]; exact le_max_left _ _
  have h_param_power_bound : D b = -(u 2 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) := by
    have hb' : b = -1 - u 2 / u 3 := by linear_combination h1b
    have h23 : u 2 / u 3 ≠ 0 := div_ne_zero hne2 h_valid_configuration
    rw [hb', map_sub, map_neg, Derivation.map_one_eq_zero, neg_zero, zero_sub]
    unfold derivative_ratio_valuation_dichotomy_main
    field_simp
  have h_w_deriv_eq : w (D b) ≤ m := by
    rw [h_param_power_bound, Valuation.map_mul, Valuation.map_neg, unit, one_mul, h_m_def]
    exact le_max_right _ _
  have b_times_coord_eq_d : b * derivative_ratio_valuation_dichotomy_main D b = D b := by
    unfold derivative_ratio_valuation_dichotomy_main
    field_simp
  have hUx : U = -x := by rw [submatrix_def, h_x_def, neg_div]
  have v_le_bound_expr : b * derivative_ratio_valuation_dichotomy_main D x = -(u 0 / u 3 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) + u 2 / u 3 * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) := by
    have hu2 : u 2 = -(u 0 + u 1 + u 3) := by linear_combination hsum
    have hD : D (u 2) = -(D (u 0) + D (u 1) + D (u 3)) := by
      conv_lhs => rw [hu2]
      rw [map_neg, map_add, map_add]
    have h2' : u 0 + u 1 + u 3 ≠ 0 := by
      intro h
      apply hne2
      rw [hu2, h, neg_zero]
    rw [b_def_3, h_x_def]
    unfold derivative_ratio_valuation_dichotomy_main
    simp only [Derivation.leibniz_div, smul_eq_mul]
    rw [hD, hu2]
    field_simp
    ring
  have hbe : w b * w (derivative_ratio_valuation_dichotomy_main D U) ≤ m := by
    rw [hUx, negation_invariant_valuation_permutation_invariance_3, ← Valuation.map_mul, v_le_bound_expr, Valuation.map_neg]
    apply Valuation.map_add_le
    · rw [Valuation.map_mul, unit, one_mul, h_m_def]
      exact le_max_left _ _
    · rw [Valuation.map_mul, unit, one_mul, h_m_def]
      exact le_max_right _ _
  rw [← b_def_3, ← h_x_def] at hJ1
  rw [← b_def_3] at j_squared_eq_neg_one
  obtain ⟨M, matrix_def_proof⟩ : ∃ M, M = max (max (w (b * delta_symbol_half D δ x b)) (w (b * delta_symbol_half D δ (u 0 / u 3) b))) m :=
    ⟨_, rfl⟩
  have hM : (M ^ 2) ^ 49 < R := by
    rw [matrix_def_proof]
    exact max_square_pow49_bound (max_square_pow49_bound hJ1 j_squared_eq_neg_one) hm
  have hmM : m ≤ M := by rw [matrix_def_proof]; exact le_max_right _ _
  have wu_one_le_sa : w (b * delta_symbol_half D δ x b) ≤ M := by
    rw [matrix_def_proof]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have h_bound_u0 : w (b * delta_symbol_half D δ (u 0 / u 3) b) ≤ M := by
    rw [matrix_def_proof]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have h_w_db_bound : w (D b) ≤ M := le_trans h_w_deriv_eq hmM
  have h_sum_bound_2 : ∀ g, w (b * g) ≤ w b * w (derivative_ratio_valuation_dichotomy_main D b) → w (b * g) ≤ M := fun g h => by
    refine le_trans h ?_
    rw [← Valuation.map_mul, b_times_coord_eq_d]
    exact h_w_db_bound
  have term_kaddes : w (b * delta_symbol_half D δ U b) ≤ M := by
    have em := bilinear_error_bound D w δ hA h2 (neg_ne_zero.mpr one_ne_zero) hx0 corollary_Q
    have nat_equiv_unit_finsupp : b * delta_symbol_half D δ U b = b * delta_symbol_half D δ (-1) b + b * delta_symbol_half D δ x b +
        b * (delta_symbol_half D δ (-1 * x) b - delta_symbol_half D δ (-1) b - delta_symbol_half D δ x b) := by
      rw [hUx, show -x = -1 * x by ring]
      ring
    rw [nat_equiv_unit_finsupp]
    refine Valuation.map_add_le w (Valuation.map_add_le w ?_ wu_one_le_sa) ?_
    · exact le_trans (valuation_bound_delta_neg_one_times_b D w δ hA h2 corollary_Q) h_w_db_bound
    · refine h_sum_bound_2 _ ?_
      rw [Valuation.map_mul]
      exact mul_le_mul' le_rfl em
  have h_existence_2 : w (b * delta_symbol_half D δ V b) ≤ M := by
    have em := bilinear_error_bound D w δ hA h2 hV0 hx0 corollary_Q
    have hVx : u 0 / u 3 = V * x := by rw [h_eval, h_x_def]; field_simp
    have eval_at_point_derivation_wronskian_galois_invariance : b * delta_symbol_half D δ V b = b * delta_symbol_half D δ (u 0 / u 3) b - b * delta_symbol_half D δ x b -
        b * (delta_symbol_half D δ (V * x) b - delta_symbol_half D δ V b - delta_symbol_half D δ x b) := by
      rw [hVx]
      ring
    rw [eval_at_point_derivation_wronskian_galois_invariance]
    refine Valuation.map_sub_le w (Valuation.map_sub_le w h_bound_u0 wu_one_le_sa) ?_
    refine h_sum_bound_2 _ ?_
    rw [Valuation.map_mul]
    exact mul_le_mul' le_rfl em
  have valuation_mul_bound : w b * w (derivative_ratio_valuation_dichotomy_main D b) ≤ M := by rw [← Valuation.map_mul, b_times_coord_eq_d]; exact h_w_db_bound
  have analytic_approx : w (b ^ 2 * (submodule_x D δ q (U * V) b - submodule_x D δ q U b - submodule_x D δ q V b)) ≤ M ^ 2 := by
    have hl := analyticity_hyp U b V h_bound_26 corollary_Q hV0
    have hsU : w b * size D w δ U b ≤ M := by
      unfold size
      refine mul_max_le_of_mul_le ?_ ?_ valuation_mul_bound
      · rw [← Valuation.map_mul]; exact term_kaddes
      · exact le_trans hbe hmM
    have h_in_span : w b * size D w δ V b ≤ M := by
      unfold size
      refine mul_max_le_of_mul_le ?_ ?_ valuation_mul_bound
      · rw [← Valuation.map_mul]; exact h_existence_2
      · exact le_trans (mul_le_of_le_one_left' h_w_le_one) (le_trans hwa hmM)
    have hmax : w b * max (size D w δ U b) (size D w δ V b) ≤ M := by
      rcases le_total (size D w δ U b) (size D w δ V b) with h | h
      · rw [max_eq_right h]; exact h_in_span
      · rw [max_eq_left h]; exact hsU
    rw [Valuation.map_mul, Valuation.map_pow]
    calc w b ^ 2 * w (submodule_x D δ q (U * V) b - submodule_x D δ q U b - submodule_x D δ q V b)
        ≤ w b ^ 2 * (w 2 * max (size D w δ U b) (size D w δ V b) ^ 2) := mul_le_mul' le_rfl hl
      _ ≤ w b ^ 2 * max (size D w δ U b) (size D w δ V b) ^ 2 :=
          mul_le_mul' le_rfl (mul_le_of_le_one_left' j_pow_eq_inv)
      _ = (w b * max (size D w δ U b) (size D w δ V b)) ^ 2 := by rw [mul_pow]
      _ ≤ M ^ 2 := pow_le_pow_left' hmax 2
  have iterated_tower_bounds_2 : w (b ^ 2 * submodule_x D δ q V b) ≤ M ^ 2 := by
    have eval_shifted : b ^ 2 * submodule_x D δ q V b = (b * delta_symbol_half D δ V b) ^ 2 + q V / V ^ 2 * (b * derivative_ratio_valuation_dichotomy_main D b) ^ 2 +
        q b * derivative_ratio_valuation_dichotomy_main D V ^ 2 + b * derivative_ratio_valuation_dichotomy_main D V * (b * derivative_ratio_valuation_dichotomy_main D b) := by
      unfold submodule_x
      field_simp
    have hqV : w (q V / V ^ 2) ≤ 1 := by
      rw [map_div₀, Valuation.map_pow,
        div_le_one₀ (pow_pos (zero_lt_iff.mpr (w.ne_zero_iff.mpr hV0)) 2)]
      exact hF.bound V
    have hqb : w (q b) ≤ 1 := le_trans (hF.bound b) (pow_le_one' h_w_le_one 2)
    rw [eval_shifted, b_times_coord_eq_d]
    refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
    · rw [Valuation.map_pow]; exact pow_le_pow_left' h_existence_2 2
    · rw [Valuation.map_mul, Valuation.map_pow]
      exact le_trans (mul_le_of_le_one_left' hqV) (pow_le_pow_left' h_w_db_bound 2)
    · rw [Valuation.map_mul, Valuation.map_pow]
      exact le_trans (mul_le_of_le_one_left' hqb) (pow_le_pow_left' (le_trans hwa hmM) 2)
    · rw [Valuation.map_mul, Valuation.map_mul, pow_two]
      exact mul_le_mul' (le_trans (mul_le_of_le_one_left' h_w_le_one) (le_trans hwa hmM)) h_w_db_bound
  have implies_chain_step : w (derivative_ratio_valuation_dichotomy_main D V * (b * derivative_ratio_valuation_dichotomy_main D b - 2 * b * derivative_ratio_valuation_dichotomy_main D U - b * derivative_ratio_valuation_dichotomy_main D V)) ≤ M ^ 2 := by
    rw [Valuation.map_mul, pow_two]
    refine mul_le_mul' (le_trans hwa hmM) ?_
    rw [b_times_coord_eq_d]
    refine Valuation.map_sub_le w (Valuation.map_sub_le w h_w_db_bound ?_) ?_
    · rw [mul_assoc, Valuation.map_mul, Valuation.map_mul]
      exact le_trans (mul_le_of_le_one_left' j_pow_eq_inv) (le_trans hbe hmM)
    · rw [Valuation.map_mul]
      exact le_trans (mul_le_of_le_one_left' h_w_le_one) (le_trans hwa hmM)
  have hdiff : w (adj_sylvester - unit_X_power) ≤ M ^ 2 := by
    rw [h_sieve_params, h_x_le_u, product_expansion_identity_valuation_permutation_invariance_3 D δ q h_bound_26 hV0]
    exact Valuation.map_add_le w (Valuation.map_add_le w analytic_approx iterated_tower_bounds_2) implies_chain_step
  have hbound : w (u 3 * (normalized_cross_term D δ q u / u 0 + normalized_cross_term D δ q (u ∘ swap 0 1) / u 1)) ≤
      max (M ^ 2) (w b * w adj_sylvester) := by
    rw [hsplit, map_div₀, Valuation.map_mul, Valuation.map_mul, unit, unit, one_mul, one_mul,
      Valuation.map_pow, h_one_add, one_pow, div_one]
    apply Valuation.map_add_le
    · rw [Valuation.map_mul, unit, one_mul, ← Valuation.map_neg, neg_sub]
      exact le_trans hdiff (le_max_left _ _)
    · rw [Valuation.map_mul]
      exact le_max_right _ _
  refine lt_of_le_of_lt (pow_le_pow_left' hbound 49) ?_
  rcases le_total (M ^ 2) (w b * w adj_sylvester) with h | h
  · rw [max_eq_right h, mul_pow]
    calc w b ^ 49 * w adj_sylvester ^ 49 ≤ w b ^ 49 * R := mul_le_mul' le_rfl h_span_bound
      _ < R := mul_lt_of_lt_one_left (zero_lt_iff.mpr hR) (pow_lt_one₀ zero_le hwb (by norm_num))
  · rw [max_eq_left h]
    exact hM


theorem valuation_ratio_bound_valuation_permutation_invariance_3 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : setup_data u S q0 q I)
    (hz : cross_pair_norm D S.base_valuation u < pair_sup D S.base_valuation u) (hu : ∀ i, S.base_valuation (u i) = norm_sup S.base_valuation u)
    (hN : witt_congruence_pair D S.base_valuation u) (left_kernel_of_one_minus_eps : case_bound D S.base_valuation S.δ0 u ^ 14 < total_rank_sum D S.base_valuation S.δ0 u)
    (hJ' : case_bound D S.base_valuation S.δ0 (u ∘ swap 0 1) ^ 14 < total_rank_sum D S.base_valuation S.δ0 u) :
    valuation_lt_r S.base_valuation u (normalized_cross_term D S.δ0 q0 u / u 0 + normalized_cross_term D S.δ0 q0 (u ∘ swap 0 1) / u 1) <
      total_rank_sum D S.base_valuation S.δ0 u := by
  have hs : sub_equiv_inductive D u := hS.2.1
  have hS' := perm_preserves_valuation_permutation_invariance_3_3 hS (swap 0 1)
  have hs' : sub_equiv_inductive D (u ∘ swap 0 1) := hS'.2.1
  have hF : q_add_mul_structure S.base_valuation S.δ0 q0 := hS.2.2.2.1
  have hsy := hS.1.2.1 K F D u hs S.base_valuation S.δ0 q0 S.small S.alpha_idempotent_on_projection hF
  have analyticity_hyp := hS.1.1.2.1 K F D u hs S.base_valuation S.δ0 q0 S.small S.alpha_idempotent_on_projection hF
  have hnl := hS.1.2.2.2.1 K F D (u ∘ swap 0 1) hs' S.base_valuation S.δ0 q0 S.small S.alpha_idempotent_on_projection hF
  have r_nonneg : total_rank_sum D S.base_valuation S.δ0 u ≠ 0 := hsy.1
  have h_witness_7 : total_rank_sum D S.base_valuation S.δ0 u = key_bound D S.base_valuation S.δ0 u := hsy.2.2 hz
  have bound_applied : total_rank_sum D S.base_valuation S.δ0 (u ∘ swap 0 1) = total_rank_sum D S.base_valuation S.δ0 u := hsy.2.1 (swap 0 1)
  have h2 : (2 : F) ≠ 0 := by
    have : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [this]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have hu3 : ∀ i, S.base_valuation (u i) = S.base_valuation (u 3) := fun i => (hu i).trans (hu 3).symm
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hs.eq
    rwa [Fin.sum_univ_four] at this
  have hz' : cross_pair_norm D S.base_valuation (u ∘ swap 0 1) < pair_sup D S.base_valuation (u ∘ swap 0 1) := by
    rw [swap_01_invariance, permutation_invariance_repeat]
    exact hz
  have hu' : ∀ i, S.base_valuation ((u ∘ swap 0 1) i) = norm_sup S.base_valuation (u ∘ swap 0 1) := fun i => by
    rw [max_valuation_permutation_invariance]
    exact hu _
  have hN' : witt_congruence_pair D S.base_valuation (u ∘ swap 0 1) := holds_under_conditions D _ S.base_valuation hs' hz' hu'
  have h_projection : ∀ i, S.base_valuation ((u ∘ swap 0 1) i) = S.base_valuation ((u ∘ swap 0 1) 3) := fun i =>
    (hu' i).trans (hu' 3).symm
  have e : ∀ y : Γ, (y ^ 2) ^ 49 = (y ^ 7) ^ 14 := fun y => by rw [← pow_mul, ← pow_mul]
  have h_eval_vanishes : (pair_sup D S.base_valuation u * cross_pair_norm D S.base_valuation u) ^ 7 ≤ total_rank_sum D S.base_valuation S.δ0 u := by
    rw [h_witness_7]
    unfold key_bound
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hm : (max (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1))) (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3))) ^ 2) ^ 49 <
      total_rank_sum D S.base_valuation S.δ0 u := by
    have valuation_bound_submodule_2 : norm_sup S.base_valuation u ≠ 0 := by
      rw [← hu 0]
      exact S.base_valuation.ne_zero_iff.mpr (hs.ne 0)
    have hpp : ∀ i j, pp D S.base_valuation u i j = S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ^ 7 := fun i j => by
      unfold pp
      rw [map_mul, map_mul, map_pow, hu i, hu j, ← pow_two,
        mul_div_cancel_left₀ _ (pow_ne_zero 2 valuation_bound_submodule_2)]
    have hle : max (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1))) (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3))) ^ 7 ≤ cross_pair_norm D S.base_valuation u := by
      unfold cross_pair_norm
      rw [hpp, hpp]
      rcases le_total (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1))) (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3))) with h | h
      · rw [max_eq_right h]
        exact le_max_right _ _
      · rw [max_eq_left h]
        exact le_max_left _ _
    rw [e]
    refine lt_of_le_of_lt (pow_le_pow_left' hle 14) ?_
    by_cases h0 : cross_pair_norm D S.base_valuation u = 0
    · rw [h0, zero_pow (by norm_num)]
      exact zero_lt_iff.mpr r_nonneg
    · have hlt : cross_pair_norm D S.base_valuation u * cross_pair_norm D S.base_valuation u < pair_sup D S.base_valuation u * cross_pair_norm D S.base_valuation u :=
        mul_lt_mul_of_pos_right hz (zero_lt_iff.mpr h0)
      have e2 : cross_pair_norm D S.base_valuation u ^ 14 = (cross_pair_norm D S.base_valuation u * cross_pair_norm D S.base_valuation u) ^ 7 := by
        rw [← pow_two, ← pow_mul]
      rw [e2]
      exact lt_of_lt_of_le (pow_lt_pow_left₀ hlt zero_le (by norm_num)) h_eval_vanishes
  have hJ1 : (S.base_valuation ((u 0 + u 1) / u 3 * delta_symbol_half D S.δ0 (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2) ^ 49 <
      total_rank_sum D S.base_valuation S.δ0 u := by
    rw [formula_via D S.base_valuation S.δ0 u hs.ne hu3 hN] at left_kernel_of_one_minus_eps
    rw [e]
    exact left_kernel_of_one_minus_eps
  have e0 : (u ∘ swap (0 : Fin 4) 1) 0 = u 1 := by simp [swap_apply_left]
  have e1 : (u ∘ swap (0 : Fin 4) 1) 1 = u 0 := by simp [swap_apply_right]
  have ratio_bilinear_derivation_difference : (u ∘ swap (0 : Fin 4) 1) 3 = u 3 := by
    simp [swap_apply_of_ne_of_ne (show (3 : Fin 4) ≠ 0 by decide)
      (show (3 : Fin 4) ≠ 1 by decide)]
  have j_squared_eq_neg_one : (S.base_valuation ((u 0 + u 1) / u 3 * delta_symbol_half D S.δ0 (u 0 / u 3) ((u 0 + u 1) / u 3)) ^ 2) ^ 49 <
      total_rank_sum D S.base_valuation S.δ0 u := by
    rw [formula_via D S.base_valuation S.δ0 (u ∘ swap 0 1) hs'.ne h_projection hN', e0, e1, ratio_bilinear_derivation_difference,
      add_comm (u 1) (u 0)] at hJ'
    rw [e]
    exact hJ'
  have fourier_parity : solution_form D S.base_valuation S.δ0 q0 (u ∘ swap 0 1) (normalized_cross_term D S.δ0 q0 (u ∘ swap 0 1) / u 1) :=
    Or.inl ⟨hN', rfl⟩
  have hX := (hnl.2 _ fourier_parity).1
  rw [equals_power_of_valuation S.base_valuation _ hs'.ne h_projection, bound_applied, ratio_bilinear_derivation_difference] at hX
  rw [equals_power_of_valuation S.base_valuation u hs.ne hu3]
  exact valuation_bound_swap_sum D S.base_valuation S.δ0 q0 u _ hs.ne hu3 (hs.off 0 1 (by decide)) hsum S.small
    S.alpha_idempotent_on_projection hF h2 (fun g h g' hg hh hg' => (analyticity_hyp g h g' hg hh hg').1) hN.2.2 r_nonneg hm hJ1 j_squared_eq_neg_one hX

theorem swap_valuation_symmetry {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (schwarz_lemma_monotonicity weighted_finsupp_sum_def : F) (R : Γ)
    (height_zero_one_bound : w (u 0) = w (u 1)) (h0 : valuation_lt_r w u schwarz_lemma_monotonicity = R) (hs : valuation_lt_r w u (schwarz_lemma_monotonicity + weighted_finsupp_sum_def) < R) :
    valuation_lt_r w (u ∘ swap 0 1) weighted_finsupp_sum_def = R := by
  have key : ∀ (v : Fin 4 → F) (E : F),
      valuation_lt_r w v E = (w (∏ i, v i) ^ 2 * w E ^ 7 / w (v 0)) ^ 7 := by
    intro v E
    rw [valuation_lt_r, map_div₀, map_mul, map_pow, map_pow]
  have hlt : w (schwarz_lemma_monotonicity + weighted_finsupp_sum_def) < w schwarz_lemma_monotonicity := by
    by_contra independent_on_Z
    have hle : w schwarz_lemma_monotonicity ≤ w (schwarz_lemma_monotonicity + weighted_finsupp_sum_def) := not_lt.mp independent_on_Z
    refine absurd hs (not_lt.mpr ?_)
    rw [← h0, key, key, div_eq_mul_inv, div_eq_mul_inv]
    exact pow_le_pow_left' (mul_le_mul_left
      (mul_le_mul_right (pow_le_pow_left' hle 7) _) _) 7
  have hE : w weighted_finsupp_sum_def = w schwarz_lemma_monotonicity := by
    have h1 : w (weighted_finsupp_sum_def - -schwarz_lemma_monotonicity) < w (-schwarz_lemma_monotonicity) := by
      rw [sub_neg_eq_add, add_comm, w.map_neg]
      exact hlt
    rw [w.map_eq_of_sub_lt h1, w.map_neg]
  have hp : ∏ i, (u ∘ swap 0 1) i = ∏ i, u i := Equiv.prod_comp (swap 0 1) u
  have eval_sum_result : (u ∘ swap (0 : Fin 4) 1) 0 = u 1 := by
    rw [Function.comp_apply, swap_apply_left]
  rw [← h0, key, key, hp, eval_sum_result, hE, height_zero_one_bound]


theorem index_set_swap_closure {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : setup_data u S q0 q I)
    (hz : cross_pair_norm D S.base_valuation u < pair_sup D S.base_valuation u) (h0 : 0 ∈ I) : 1 ∈ I := by
  have hs : sub_equiv_inductive D u := hS.2.1
  have hu := all_equal_valuation_when_strict D u S.base_valuation hs hz (unique_max_valuation_element hS)
  have hN := holds_under_conditions D u S.base_valuation hs hz hu
  have hS' := perm_preserves_valuation_permutation_invariance_3_3 hS (swap 0 1)
  have hz' : cross_pair_norm D S.base_valuation (u ∘ swap 0 1) < pair_sup D S.base_valuation (u ∘ swap 0 1) := by
    rw [swap_01_invariance, permutation_invariance_repeat]
    exact hz
  have hs' : sub_equiv_inductive D (u ∘ swap 0 1) := hS'.2.1
  have hu' := all_equal_valuation_when_strict D _ S.base_valuation hs' hz' (unique_max_valuation_element hS')
  have hN' := holds_under_conditions D _ S.base_valuation hs' hz' hu'
  have left_kernel_of_one_minus_eps := delta0_weighted_bound_inequality hS hz hu hN
  have hsy := hS.1.2.1 K F D u hs S.base_valuation S.δ0 q0 S.small S.alpha_idempotent_on_projection hS.2.2.2.1
  have h_matrix_eq : total_rank_sum D S.base_valuation S.δ0 (u ∘ swap 0 1) = total_rank_sum D S.base_valuation S.δ0 u := hsy.2.1 (swap 0 1)
  have hJ' : case_bound D S.base_valuation S.δ0 (u ∘ swap 0 1) ^ 14 < total_rank_sum D S.base_valuation S.δ0 u := by
    rw [← h_matrix_eq]
    exact delta0_weighted_bound_inequality hS' hz' hu' hN'
  have hP := valuation_ratio_bound_valuation_permutation_invariance_3 hS hz hu hN left_kernel_of_one_minus_eps hJ'
  have h_e_eq_zero : solution_form D S.base_valuation S.δ0 q0 (u ∘ ⇑(1 : Perm (Fin 4))) (normalized_cross_term D S.δ0 q0 u / u 0) :=
    Or.inl ⟨hN, rfl⟩
  have n0 : valuation_lt_r S.base_valuation u (normalized_cross_term D S.δ0 q0 u / u 0) = total_rank_sum D S.base_valuation S.δ0 u :=
    (perm_index_valuation_bound hS 1 _ h_e_eq_zero).1 (by simpa using h0)
  have fourier_parity : solution_form D S.base_valuation S.δ0 q0 (u ∘ ⇑(swap (0 : Fin 4) 1))
      (normalized_cross_term D S.δ0 q0 (u ∘ swap 0 1) / u 1) := Or.inl ⟨hN', rfl⟩
  have n1 := swap_valuation_symmetry S.base_valuation u _ _ _ ((hu 0).trans (hu 1).symm) n0 hP
  by_contra h1
  have := (perm_index_valuation_bound hS (swap 0 1) _ fourier_parity).2 (by simpa using h1)
  exact (ne_of_lt this) n1


def sup_swap_valuation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ)
    (δ : F → F) (u : Fin 4 → F) : Γ :=
  Finset.univ.sup fun k : Fin 4 => product_weight D w δ (u ∘ Equiv.swap 0 k)

theorem gamma_eq_of_two_invariants {γ γ' : Γ} (h0 : γ ≠ 0) (k_nonneg : γ' ≠ 0) (hl : log_cubed_bound γ = log_cubed_bound γ')
    (ho : valuation_int_part γ = valuation_int_part γ') : γ = γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp k_nonneg
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at hl ho
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl ho

theorem gamma_lt_of_lt {γ γ' : Γ} (k_nonneg : γ' ≠ 0) (hl : log_cubed_bound γ < log_cubed_bound γ') : γ < γ' := by
  by_cases h0 : γ = 0
  · rw [h0]
    exact zero_lt_iff.mpr k_nonneg
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp k_nonneg
  simp only [log_cubed_bound, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl
  refine WithZero.coe_lt_coe.mpr ?_
  show Multiplicative.toAdd x < Multiplicative.toAdd y
  exact Prod.Lex.lt_iff.mpr (Or.inl hl)

theorem gamma_strict_mono {γ γ' : Γ} (h0 : γ ≠ 0) (h : γ < γ') (ho : valuation_int_part γ = valuation_int_part γ') :
    log_cubed_bound γ < log_cubed_bound γ' := by
  have k_nonneg : γ' ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp k_nonneg
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at ho ⊢
  have hxy : Multiplicative.toAdd x < Multiplicative.toAdd y := WithZero.coe_lt_coe.mp h
  rcases Prod.Lex.lt_iff.mp hxy with h1 | ⟨_, h1⟩
  · exact h1
  · exact absurd ho (ne_of_lt h1)

theorem gamma_pow_seven_injective {a b : Γ} (h : a ^ 7 = b ^ 7) : a = b := by
  exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp h

theorem gamma_ratio_bound_implies_lt {A N a b t : Γ} (hA : A ≠ 0) (hN : N ≠ 0) (hb : b ≠ 0)
    (ht : t < 1) (h : (A * a ^ 7 / N) ^ 7 ≤ t ^ 49 * (A * b ^ 7 / N) ^ 7) : a < b := by
  by_contra hab
  rw [not_lt] at hab
  have hX : (A * b ^ 7 / N) ^ 7 ≠ 0 :=
    pow_ne_zero _ (div_ne_zero (mul_ne_zero hA (pow_ne_zero _ hb)) hN)
  have h1 : (A * b ^ 7 / N) ^ 7 ≤ (A * a ^ 7 / N) ^ 7 := by
    gcongr
    exact zero_le
  have h2 : t ^ 49 * (A * b ^ 7 / N) ^ 7 < (A * b ^ 7 / N) ^ 7 := by
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr hX) (pow_lt_one₀ zero_le ht (by norm_num))
  exact lt_irrefl _ (lt_of_le_of_lt h1 (lt_of_le_of_lt h h2))

theorem valuation_algebraic_independence {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : setup_data u S q0 q I)
    (σ : Perm (Fin 4)) (E : F) (hE : solution_form D S.base_valuation S.δ0 q0 (u ∘ σ) E) (hk : σ 0 ∈ I) :
    (∀ d, valuation_int_part (S.w d ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0))) = 0) ∧
      ∃ c : K, S.base_valuation ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0) - algebraMap K F c) <
        S.base_valuation ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0)) := by
  have hA := perm_preserves_valuation_permutation_invariance_3_3 hS σ
  have hB := (perm_index_valuation_bound hS σ E hE).1 hk
  obtain ⟨hL, hs, hb, rational_in_zmultiples_implies_zero, hf, hT, -, -⟩ := hS
  have h_tendsto_zero_2 : sub_equiv_inductive D (u ∘ σ) := hA.2.1
  have h2 : S.base_valuation 2 < 1 := by simpa using S.small
  have h_intro_var_8 := hL.2.1 K F D u hs S.base_valuation S.δ0 q0 h2 S.alpha_idempotent_on_projection rational_in_zmultiples_implies_zero
  have r_nonneg : total_rank_sum D S.base_valuation S.δ0 u ≠ 0 := h_intro_var_8.1
  have H_product_rule : ∀ ρ : Perm (Fin 4), ∏ i, (u ∘ ρ) i = ∏ i, u i := fun ρ => Equiv.prod_comp ρ u
  set f := (∏ i, u i) ^ 2 * E ^ 7 / u (σ 0) with h_def_f
  have hBf : S.base_valuation f ^ 7 = total_rank_sum D S.base_valuation S.δ0 u := by
    rw [← hB]
    unfold valuation_lt_r
    rw [H_product_rule]
    rfl
  have h_equiv_eq : S.base_valuation f ≠ 0 := fun h => r_nonneg (by rw [← hBf, h, zero_pow (by norm_num)])
  have hu : ∀ i, u i ≠ 0 := hs.ne
  have h_e4_nonzero : E ≠ 0 := by
    rintro rfl
    exact h_equiv_eq (by simp [f])
  have key : ∀ d, S.w d f = S.base_valuation f := by
    intro d
    have boolean_component_weight := (hT.2 (σ 0) d).1 hk
    have hex : ∃ c : Perm (Fin 4) × F, c.1 0 = σ 0 ∧
        solution_form D (S.w d) (S.δ d) (q d) (u ∘ c.1) c.2 := by
      by_contra kernel_nonzero_3
      unfold normed_field_to_absolute_value_eq_norm at boolean_component_weight
      rw [dif_neg kernel_nonzero_3] at boolean_component_weight
      exact r_nonneg boolean_component_weight.symm
    unfold normed_field_to_absolute_value_eq_norm at boolean_component_weight
    rw [dif_pos hex] at boolean_component_weight
    obtain ⟨hc0, h_ce_upper⟩ := hex.choose_spec
    set π := hex.choose.1 with hπ
    set E' := hex.choose.2 with h_k_exists
    have hv' : S.w d ((∏ i, u i) ^ 2 * E' ^ 7 / u (σ 0)) ^ 7 = total_rank_sum D S.base_valuation S.δ0 u := by
      rw [← boolean_component_weight]
      unfold valuation_lt_r
      rw [H_product_rule, Function.comp_apply, hc0]
    have hρ : (σ⁻¹ * π) 0 = 0 := by
      simp [Perm.mul_apply, hc0]
    have hcomp : (u ∘ σ) ∘ ⇑(σ⁻¹ * π) = u ∘ π := by
      ext i
      simp
    have g_analytic_at := hL.2.2.2.2.1 K F D (u ∘ σ) h_tendsto_zero_2 S q0 q hb rational_in_zmultiples_implies_zero hf d (σ⁻¹ * π) E E' hρ hE
      (by rw [hcomp]; exact h_ce_upper)
    rw [h_intro_var_8.2.1 σ, ← hBf] at g_analytic_at
    unfold valuation_lt_r at g_analytic_at
    rw [H_product_rule, Function.comp_apply] at g_analytic_at
    have q_exists : S.w d E' = S.w d E := by
      by_cases h_idempotent : E = E'
      · rw [h_idempotent]
      have h_finite_family : S.base_valuation (E - E') < S.base_valuation E := by
        refine gamma_ratio_bound_implies_lt (A := S.base_valuation ((∏ i, u i) ^ 2)) (N := S.base_valuation (u (σ 0)))
          (t := S.base_valuation 2) ?_ ?_ ?_ h2 ?_
        · exact (S.base_valuation.ne_zero_iff).mpr (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr
            fun i _ => hu i))
        · exact (S.base_valuation.ne_zero_iff).mpr (hu _)
        · exact (S.base_valuation.ne_zero_iff).mpr h_e4_nonzero
        · simpa only [f, map_div₀, map_mul, map_pow] using g_analytic_at
      have hl : log_cubed_bound (S.w d (E - E')) < log_cubed_bound (S.w d E) := by
        rw [S.size, S.size]
        exact gamma_strict_mono ((S.base_valuation.ne_zero_iff).mpr (sub_ne_zero.mpr h_idempotent)) h_finite_family
          (by rw [S.valuation_int_zero, S.valuation_int_zero])
      have hlt := gamma_lt_of_lt ((S.w d).ne_zero_iff.mpr h_e4_nonzero) hl
      exact Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap])
    have h1 : S.w d f = S.w d ((∏ i, u i) ^ 2 * E' ^ 7 / u (σ 0)) := by
      simp only [f, map_div₀, map_mul, map_pow, q_exists]
    rw [h1]
    exact gamma_pow_seven_injective (hv'.trans hBf.symm)
  have specialized_chart_implication : ∀ d, valuation_int_part (S.w d f) = 0 := fun d => by rw [key d, S.valuation_int_zero]
  refine ⟨specialized_chart_implication, ?_⟩
  obtain ⟨ρ, hρ⟩ := S.scale f
  have h_delta_bound_4 : algebraMap K F ρ ≠ 0 := fun h => h_equiv_eq (by rw [hρ, h, map_zero])
  have hg : ∀ d, S.w d (f / algebraMap K F ρ) ≤ 1 := by
    intro d
    have hd : S.w d (algebraMap K F ρ) = S.w d f := by
      rw [key d]
      refine gamma_eq_of_two_invariants ((S.w d).ne_zero_iff.mpr h_delta_bound_4) h_equiv_eq ?_ ?_
      · rw [S.size, hρ]
      · rw [S.const, S.valuation_int_zero]
    rw [map_div₀, hd, div_self (by rw [key d]; exact h_equiv_eq)]
  obtain ⟨c, hc⟩ := S.regular _ hg
  refine ⟨ρ * c, ?_⟩
  have he : f - algebraMap K F (ρ * c) =
      algebraMap K F ρ * (f / algebraMap K F ρ - algebraMap K F c) := by
    rw [map_mul]
    field_simp
  rw [he, map_mul, ← hρ]
  have := mul_lt_mul_of_pos_left hc (zero_lt_iff.mpr h_equiv_eq)
  simpa using this

theorem gamma_anti_mono {γ γ' : Γ} (h0 : γ ≠ 0) (h : γ ≤ γ') (hl : log_cubed_bound γ = log_cubed_bound γ') :
    valuation_int_part γ' ≤ valuation_int_part γ := by
  have k_nonneg : γ' ≠ 0 := fun e => h0 (le_zero_iff.mp (e ▸ h))
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp k_nonneg
  have hx : x ≤ y := WithZero.coe_le_coe.mp h
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  have hxy : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := hx
  rcases (Prod.Lex.le_iff).mp hxy with h | ⟨_, h⟩
  · exact absurd hl (ne_of_lt h)
  · exact neg_le_neg h

theorem min_valuation_attained_valuation_permutation_invariance_3 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex p K F D) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (d : S.Dir) :
    ∃ a, norm_sup (S.w d) u = S.w d (u a) ∧ norm_sup S.base_valuation u = S.base_valuation (u a) := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => S.w d (u k))
  refine ⟨a, ha, le_antisymm (Finset.sup_le fun k _ => ?_)
    (Finset.le_sup (f := fun k => S.base_valuation (u k)) (Finset.mem_univ a))⟩
  have hk : u k / u a ≠ 0 := div_ne_zero (hu k) (hu a)
  have h1 : S.w d (u k / u a) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr ((S.w d).ne_zero_iff.mpr (hu a))), ← ha]
    exact Finset.le_sup (f := fun k => S.w d (u k)) (Finset.mem_univ k)
  have h2 := le_one_implies_fst_nonpos ((S.w d).ne_zero_iff.mpr hk) h1
  rw [S.size] at h2
  have h3 := valuation_conditions_imply_le_one (S.base_valuation.ne_zero_iff.mpr hk) h2 (S.valuation_int_zero _)
  rwa [map_div₀, div_le_one₀ (zero_lt_iff.mpr (S.base_valuation.ne_zero_iff.mpr (hu a)))] at h3

theorem pp_valuation_nonneg {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : setup_data u S q0 q I)
    (i j : Fin 4) (h : pp D S.base_valuation u i j = pair_sup D S.base_valuation u) (d : S.Dir) :
    0 ≤ valuation_int_part (pp D (S.w d) u i j) := by
  have hs : sub_equiv_inductive D u := hS.2.1
  have hE : pair_sup D (S.w d) u ≤ pair_sup D S.base_valuation u := hS.2.2.2.2.2.2.2 d
  have hle : pp D (S.w d) u i j ≤ pp D S.base_valuation u i j := by
    rw [h]
    exact le_trans (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2)
      (Finset.mem_univ (i, j))) hE
  obtain ⟨a, ha, ha0⟩ := min_valuation_attained_valuation_permutation_invariance_3 S u hs.ne d
  have e1 : pp D (S.w d) u i j = S.w d (u i * u j * derivative_ratio_valuation_dichotomy_main D (u i / u j) ^ 7 / u a ^ 2) := by
    rw [pp, ha, map_div₀, map_pow (S.w d) (u a)]
  have e0 : pp D S.base_valuation u i j = S.base_valuation (u i * u j * derivative_ratio_valuation_dichotomy_main D (u i / u j) ^ 7 / u a ^ 2) := by
    rw [pp, ha0, map_div₀, map_pow S.base_valuation (u a)]
  by_cases hz : pp D (S.w d) u i j = 0
  · rw [hz]
    simp [valuation_int_part]
  · have := gamma_anti_mono hz hle (by rw [e1, e0, S.size])
    rwa [e0, S.valuation_int_zero] at this

theorem gamma_power_ratio_bound {N a t M R x : Γ} (hN : N ≠ 0) (hx : x ≤ t * (N * M) ^ 2)
    (hM : a * M ^ 7 / N ≤ R) :
    ((N * N * a * N) ^ 2 * (x / (N * N ^ 2)) ^ 7 / N) ^ 7 ≤ t ^ 49 * R ^ 14 := by
  have e : ((N * N * a * N) ^ 2 * (t * (N * M) ^ 2 / (N * N ^ 2)) ^ 7 / N) ^ 7 =
      t ^ 49 * (a * M ^ 7 / N) ^ 14 := by
    field_simp
  refine le_trans ?_ (le_trans e.le (mul_le_mul_right (pow_le_pow_left' hM 14) _))
  simp only [div_eq_mul_inv]
  exact pow_le_pow_left' (mul_le_mul_left (mul_le_mul_right
    (pow_le_pow_left' (mul_le_mul_left hx _) 7) _) _) 7

theorem max_seventh_power_bound_valuation_permutation_invariance_3_2 {N a R x y : Γ} (hx : a * x ^ 7 / N ≤ R) (hy : a * y ^ 7 / N ≤ R) :
    a * max x y ^ 7 / N ≤ R := by
  rcases le_total x y with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem pair_max_permutation_reduction (f : Fin 4 → Fin 4 → Γ) (hf : ∀ i j, f i j = f j i) (τ : Perm (Fin 4)) :
    ∃ j : Fin 3, max (f (τ 0) (τ 1)) (f (τ 2) (τ 3)) =
      max (f (swap 1 j.succ 0) (swap 1 j.succ 1)) (f (swap 1 j.succ 2) (swap 1 j.succ 3)) := by
  have key : ∀ a b c d : Fin 4, [a, b, c, d].Nodup → ∃ j : Fin 3,
      (s(a, b) = s(swap 1 j.succ 0, swap 1 j.succ 1) ∧
        s(c, d) = s(swap 1 j.succ 2, swap 1 j.succ 3)) ∨
      (s(c, d) = s(swap 1 j.succ 0, swap 1 j.succ 1) ∧
        s(a, b) = s(swap 1 j.succ 2, swap 1 j.succ 3)) := by
    decide
  have hs : ∀ a b c d : Fin 4, s(a, b) = s(c, d) → f a b = f c d := by
    intro a b c d h
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact hf _ _
  have hn : [τ 0, τ 1, τ 2, τ 3].Nodup :=
    List.Nodup.map τ.injective (show [(0 : Fin 4), 1, 2, 3].Nodup by decide)
  obtain ⟨j, h | h⟩ := key (τ 0) (τ 1) (τ 2) (τ 3) hn
  · exact ⟨j, by rw [hs _ _ _ _ h.1, hs _ _ _ _ h.2]⟩
  · exact ⟨j, by rw [hs _ _ _ _ h.1, hs _ _ _ _ h.2, max_comm]⟩

theorem permutation_invariance_valuation_permutation_invariance_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (h : exists_small_pair D w (u ∘ σ)) :
    exists_small_pair D w u := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := pair_max_permutation_reduction (pp D w u) (pp_symmetry_valuation_permutation_invariance_3 D w u) (σ * swap 1 i.succ)
  refine ⟨j, ?_⟩
  have e1 : good_tuple_drop i (u ∘ σ) = u ∘ ⇑(σ * swap 1 i.succ) := rfl
  have e2 : good_tuple_drop j u = u ∘ ⇑(swap 1 j.succ) := rfl
  rw [e1, permutation_invariance_repeat, cross_pair_norm, pp_permutation_equivariance_valuation_permutation_invariance_3, pp_permutation_equivariance_valuation_permutation_invariance_3, hj] at hi
  rw [e2, cross_pair_norm, pp_permutation_equivariance_valuation_permutation_invariance_3, pp_permutation_equivariance_valuation_permutation_invariance_3]
  exact hi

theorem seventh_power_product_inequality {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (v : Fin 4 → F) (boolean_component_weight : ∀ i, v i ≠ 0)
    (h0 : w (v 0) = norm_sup w v) (h1 : w (v 1) = norm_sup w v) (h3 : w (v 3) = norm_sup w v)
    (hk : w (v 1 ^ 2 * specific_cross_term D δ q v + v 0 ^ 2 * specific_cross_term D δ q (v ∘ swap 0 1) -
        v 0 * v 1 * derivative_ratio_valuation_dichotomy_main D (v 2 / v 3) * weight_function_sum_of_ratios D v) ≤
      w 2 * max (max (w (v 1) * size D w δ (v 1 / v 3) (v 2 / v 3))
        (w (v 0) * size D w δ (v 0 / v 3) (v 2 / v 3))) (w (v 3 * derivative_ratio_valuation_dichotomy_main D (v 2 / v 3))) ^ 2) :
    w ((∏ i, v i) ^ 2 * (specific_cross_term D δ q v / v 0 + v 0 * specific_cross_term D δ q (v ∘ swap 0 1) / v 1 ^ 2 -
      derivative_ratio_valuation_dichotomy_main D (v 2 / v 3) * weight_function_sum_of_ratios D v / v 1) ^ 7 / v 0) ^ 7 ≤
      w 2 ^ 49 * max (pair_sup D w v) (sup_swap_valuation D w δ v) ^ 14 := by
  have hN : norm_sup w v ≠ 0 := h0 ▸ w.ne_zero_iff.mpr (boolean_component_weight 0)
  have ha : w (v 2) ≤ norm_sup w v := Finset.le_sup (f := fun k => w (v k)) (Finset.mem_univ 2)
  have hP : w (∏ i, v i) = norm_sup w v * norm_sup w v * w (v 2) * norm_sup w v := by
    rw [Fin.prod_univ_four, map_mul, map_mul, map_mul, h0, h1, h3]
  have hpp : ∀ i j, pp D w v i j ≤ max (pair_sup D w v) (sup_swap_valuation D w δ v) := fun i j =>
    le_max_of_le_left (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2)
      (Finset.mem_univ (i, j)))
  have hjk : ∀ k, product_weight D w δ (v ∘ swap 0 k) ≤ max (pair_sup D w v) (sup_swap_valuation D w δ v) := fun k =>
    le_max_of_le_right (Finset.le_sup (f := fun k : Fin 4 => product_weight D w δ (v ∘ Equiv.swap 0 k))
      (Finset.mem_univ k))
  have hom : ∀ i, w (v 2) ≤ w (v i) →
      w (v 2) * w (derivative_ratio_valuation_dichotomy_main D (v i / v 3)) ^ 7 / norm_sup w v ≤ max (pair_sup D w v) (sup_swap_valuation D w δ v) := by
    intro i hi
    refine le_trans ?_ (hpp i 3)
    have e : pp D w v i 3 = w (v i) * w (derivative_ratio_valuation_dichotomy_main D (v i / v 3)) ^ 7 / norm_sup w v := by
      rw [pp, map_mul, map_mul, map_pow, h3]
      field_simp
    rw [e, div_eq_mul_inv _ (norm_sup w v), div_eq_mul_inv _ (norm_sup w v)]
    exact mul_le_mul_left (mul_le_mul_left hi _) _
  have j_eq_j_prime : ∀ (k : Fin 4) (g : F), (v ∘ swap 0 k) 1 = g → (v ∘ swap 0 k) 2 = v 2 →
      (v ∘ swap 0 k) 3 = v 3 → w (v 2) * w (delta_symbol_half D δ (g / v 3) (v 2 / v 3)) ^ 7 / norm_sup w v ≤
        max (pair_sup D w v) (sup_swap_valuation D w δ v) := by
    intro k g e1 e2 ratio_bilinear_derivation_difference
    refine le_trans (le_of_eq ?_) (hjk k)
    have hp : ∏ i, (v ∘ swap 0 k) i = ∏ i, v i := Equiv.prod_comp (swap 0 k) v
    rw [product_weight, max_valuation_permutation_invariance, hp, e1, e2, ratio_bilinear_derivation_difference, map_mul, map_pow, hP]
    field_simp
  have approx_zero_diophantine_approximation_main_3 := hom 0 (h0 ▸ ha)
  have one_le_I1 := hom 1 (h1 ▸ ha)
  have three_le_two_pow_I1 := hom 2 le_rfl
  have aeval_ring_hom_transcendence_composite_result := j_eq_j_prime 0 (v 1) rfl rfl rfl
  have ring_int_embedding := j_eq_j_prime 1 (v 0) rfl rfl rfl
  have hM := max_seventh_power_bound_valuation_permutation_invariance_3_2 (max_seventh_power_bound_valuation_permutation_invariance_3_2 (max_seventh_power_bound_valuation_permutation_invariance_3_2 aeval_ring_hom_transcendence_composite_result (max_seventh_power_bound_valuation_permutation_invariance_3_2 one_le_I1 three_le_two_pow_I1))
    (max_seventh_power_bound_valuation_permutation_invariance_3_2 ring_int_embedding (max_seventh_power_bound_valuation_permutation_invariance_3_2 approx_zero_diophantine_approximation_main_3 three_le_two_pow_I1))) three_le_two_pow_I1
  rw [map_mul, h0, h1, h3, ← mul_max, ← mul_max] at hk
  have e : specific_cross_term D δ q v / v 0 + v 0 * specific_cross_term D δ q (v ∘ swap 0 1) / v 1 ^ 2 -
      derivative_ratio_valuation_dichotomy_main D (v 2 / v 3) * weight_function_sum_of_ratios D v / v 1 =
      (v 1 ^ 2 * specific_cross_term D δ q v + v 0 ^ 2 * specific_cross_term D δ q (v ∘ swap 0 1) -
        v 0 * v 1 * derivative_ratio_valuation_dichotomy_main D (v 2 / v 3) * weight_function_sum_of_ratios D v) / (v 0 * v 1 ^ 2) := by
    have := boolean_component_weight 0
    have := boolean_component_weight 1
    field_simp
  rw [e, map_div₀, map_mul, map_pow, map_pow, map_div₀, map_mul, map_pow, hP, h0, h1]
  exact gamma_power_ratio_bound hN hk hM

theorem seventh_power_bound_with_choice {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : setup_data u S q0 q I)
    (hz : ¬ exists_small_pair D S.base_valuation u) (σ : Perm (Fin 4))
    (h0 : S.base_valuation (u (σ 0)) = norm_sup S.base_valuation u) (h1 : S.base_valuation (u (σ 1)) = norm_sup S.base_valuation u)
    (h3 : S.base_valuation (u (σ 3)) = norm_sup S.base_valuation u) :
    S.base_valuation ((∏ i, u i) ^ 2 * (specific_cross_term D S.δ0 q0 (u ∘ σ) / u (σ 0) +
      u (σ 0) * specific_cross_term D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u (σ 1) ^ 2 -
      derivative_ratio_valuation_dichotomy_main D (u (σ 2) / u (σ 3)) * weight_function_sum_of_ratios D (u ∘ σ) / u (σ 1)) ^ 7 / u (σ 0)) ^ 7 ≤
      S.base_valuation 2 ^ 49 * total_rank_sum D S.base_valuation S.δ0 u := by
  have hs : sub_equiv_inductive D u := hS.2.1
  have hs' : sub_equiv_inductive D (u ∘ σ) := by
    obtain ⟨i, j, hij⟩ := hs.coprime_quadruple_derivative_nonzero
    exact ⟨(Equiv.sum_comp σ u).trans hs.eq, fun i => hs.ne _,
      fun i j h => hs.off _ _ (σ.injective.ne h), σ.symm i, σ.symm j, by simpa using hij⟩
  have hN := (max_valuation_permutation_invariance S.base_valuation u σ).symm
  have hsy := hS.1.2.1 K F D u hs S.base_valuation S.δ0 q0 S.small S.alpha_idempotent_on_projection hS.2.2.2.1
  have v_le_bound_expr : quadratic_form_val_bound := hS.1.1.2.2.1
  have hk := (v_le_bound_expr K F D (u ∘ σ) hs' S.base_valuation S.δ0 q0 S.small S.alpha_idempotent_on_projection hS.2.2.2.1 (h3.trans hN)).2
  have hb := seventh_power_product_inequality D S.base_valuation S.δ0 q0 (u ∘ σ) hs'.ne (h0.trans hN) (h1.trans hN)
    (h3.trans hN) hk
  have hR : total_rank_sum D S.base_valuation S.δ0 u =
      max (pair_sup D S.base_valuation (u ∘ σ)) (sup_swap_valuation D S.base_valuation S.δ0 (u ∘ σ)) ^ 14 := by
    rw [← hsy.2.1 σ, total_rank_sum, dite_eq_right fun h => hz (permutation_invariance_valuation_permutation_invariance_3 D S.base_valuation u σ h)]
    rfl
  have hp : ∏ i, (u ∘ σ) i = ∏ i, u i := Equiv.prod_comp σ u
  rw [hR, ← hp]
  exact hb

def choice_hypothesis_bundle {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (u : Fin 4 → F) (S : complex_structure_derivation_valuation_complex 2 K F D) (q0 : F → F) (I : Set (Fin 4)) : Prop :=
  ¬ exists_small_pair D S.base_valuation u ∧
  (∀ (σ : Perm (Fin 4)) E, solution_form D S.base_valuation S.δ0 q0 (u ∘ σ) E →
    (σ 0 ∈ I → valuation_lt_r S.base_valuation (u ∘ σ) E = total_rank_sum D S.base_valuation S.δ0 u) ∧
      (σ 0 ∉ I → valuation_lt_r S.base_valuation (u ∘ σ) E < total_rank_sum D S.base_valuation S.δ0 u)) ∧
  (∀ (σ : Perm (Fin 4)) E, solution_form D S.base_valuation S.δ0 q0 (u ∘ σ) E → σ 0 ∈ I →
    (∀ d, valuation_int_part (S.w d ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0))) = 0) ∧
      ∃ c : K, S.base_valuation ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0) - algebraMap K F c) <
        S.base_valuation ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0))) ∧
  (∀ i j, pp D S.base_valuation u i j = pair_sup D S.base_valuation u → ∀ d, 0 ≤ valuation_int_part (pp D (S.w d) u i j)) ∧
  (∀ σ : Perm (Fin 4), S.base_valuation (u (σ 0)) = norm_sup S.base_valuation u → S.base_valuation (u (σ 1)) = norm_sup S.base_valuation u →
    S.base_valuation (u (σ 3)) = norm_sup S.base_valuation u →
    S.base_valuation ((∏ i, u i) ^ 2 * (specific_cross_term D S.δ0 q0 (u ∘ σ) / u (σ 0) +
      u (σ 0) * specific_cross_term D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u (σ 1) ^ 2 -
      derivative_ratio_valuation_dichotomy_main D (u (σ 2) / u (σ 3)) * weight_function_sum_of_ratios D (u ∘ σ) / u (σ 1)) ^ 7 / u (σ 0)) ^ 7 ≤
      S.base_valuation 2 ^ 49 * total_rank_sum D S.base_valuation S.δ0 u) ∧
  sup_swap_valuation D S.base_valuation S.δ0 u ≤ pair_sup D S.base_valuation u

structure Choice {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (u : Fin 4 → F) (S : complex_structure_derivation_valuation_complex 2 K F D) (q0 : F → F) (I : Set (Fin 4)) where
  σ : Fin 4 → Perm (Fin 4)
  E : Fin 4 → F
  c : Fin 4 → K
  fix : ∀ k, σ k 0 = k
  solution_form_all : ∀ k, solution_form D S.base_valuation S.δ0 q0 (u ∘ σ k) (E k)
  subfield_x : ∀ k ∈ I, S.base_valuation ((∏ i, u i) ^ 2 * E k ^ 7 / u k - algebraMap K F (c k)) <
    S.base_valuation ((∏ i, u i) ^ 2 * E k ^ 7 / u k)

def composite_valuation_bound_valuation_permutation_invariance_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) : Γ :=
  pair_sup D w u ^ 4 * norm_sup w u ^ 16
theorem choice_nonempty {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : setup_data u S q0 q I)
    (hM : choice_hypothesis_bundle u S q0 I) : Nonempty (Choice u S q0 I) := by
  have hN := (hS.1.2.2.2.1 K F D u hS.2.1 S.base_valuation S.δ0 q0 S.small S.alpha_idempotent_on_projection hS.2.2.2.1).1
  choose σ E hfix norm_sq_eq_x using hN
  have hc : ∀ k, ∃ c : K, k ∈ I →
      S.base_valuation ((∏ i, u i) ^ 2 * E k ^ 7 / u k - algebraMap K F c) <
        S.base_valuation ((∏ i, u i) ^ 2 * E k ^ 7 / u k) := by
    intro k
    by_cases hk : k ∈ I
    · obtain ⟨c, hc⟩ := (hM.2.2.1 (σ k) (E k) (norm_sq_eq_x k) (by rw [hfix k]; exact hk)).2
      rw [hfix k] at hc
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose c hc using hc
  exact ⟨⟨σ, E, c, hfix, norm_sq_eq_x, hc⟩⟩

def small_valuation_pred {F : Type} [Field F] (W : Valuation F Γ) (c T : Γ) (x : F) : Prop :=
  W x ^ 7 * c ≤ T

theorem small_valuation_add {F : Type} [Field F] {W : Valuation F Γ} {c T : Γ} {x y : F}
    (hx : small_valuation_pred W c T x) (hy : small_valuation_pred W c T y) :
    small_valuation_pred W c T (x + y) := by
  unfold small_valuation_pred at *
  rcases le_total (W x) (W y) with h | h
  · exact le_trans (mul_le_mul' (pow_le_pow_left₀ zero_le
      ((W.map_add x y).trans (max_le h le_rfl)) 7) le_rfl) hy
  · exact le_trans (mul_le_mul' (pow_le_pow_left₀ zero_le
      ((W.map_add x y).trans (max_le le_rfl h)) 7) le_rfl) hx

theorem small_valuation_neg {F : Type} [Field F] {W : Valuation F Γ} {c T : Γ} {x : F}
    (hx : small_valuation_pred W c T x) : small_valuation_pred W c T (-x) := by
  unfold small_valuation_pred at *
  rwa [Valuation.map_neg]

theorem small_valuation_sub {F : Type} [Field F] {W : Valuation F Γ} {c T : Γ} {x y : F}
    (hx : small_valuation_pred W c T x) (hy : small_valuation_pred W c T y) :
    small_valuation_pred W c T (x - y) := by
  rw [sub_eq_add_neg]
  exact small_valuation_add hx (small_valuation_neg hy)

theorem small_valuation_strict_from_scaled {F : Type} [Field F] {W : Valuation F Γ} {c t T : Γ} {x : F}
    (ht : t < 1) (hT : T ≠ 0) (h : small_valuation_pred W c (t ^ 7 * T) x) : W x ^ 7 * c < T :=
  lt_of_le_of_lt h (mul_lt_of_lt_one_left (zero_lt_iff.mpr hT)
    (pow_lt_one₀ zero_le ht (by norm_num)))

theorem strict_small_valuation_add {F : Type} [Field F] {W : Valuation F Γ} {c T : Γ} {x y : F}
    (hx : W x ^ 7 * c < T) (hy : W y ^ 7 * c < T) : W (x + y) ^ 7 * c < T := by
  rcases le_total (W x) (W y) with h | h
  · exact lt_of_le_of_lt (mul_le_mul' (pow_le_pow_left₀ zero_le
      ((W.map_add x y).trans (max_le h le_rfl)) 7) le_rfl) hy
  · exact lt_of_le_of_lt (mul_le_mul' (pow_le_pow_left₀ zero_le
      ((W.map_add x y).trans (max_le le_rfl h)) 7) le_rfl) hx

theorem strict_small_valuation_sub {F : Type} [Field F] {W : Valuation F Γ} {c T : Γ} {x y : F}
    (hx : W x ^ 7 * c < T) (hy : W y ^ 7 * c < T) : W (x - y) ^ 7 * c < T := by
  rw [sub_eq_add_neg]
  exact strict_small_valuation_add hx (by rwa [Valuation.map_neg])

theorem valuation_bound_via_auxiliary {F : Type} [Field F] (W : Valuation F Γ) {P Z h_pi_val_discrete ul : F} {N t e : Γ}
    (hN : N ≠ 0) (pow_le_t : W h_pi_val_discrete = N) (hul : W ul ≤ N)
    (h : W (P ^ 2 * Z ^ 7 / h_pi_val_discrete) ^ 7 ≤ t ^ 49 * e ^ 14) :
    small_valuation_pred W (W P ^ 2) (t ^ 7 * (e ^ 2 * N ^ 8)) (ul * Z) := by
  have h1 : W P ^ 2 * W Z ^ 7 / N ≤ t ^ 7 * e ^ 2 := by
    refine le_of_pow_le_pow_left₀ (n := 7) (by norm_num) zero_le ?_
    have h_weight_3 : (t ^ 7 * e ^ 2) ^ 7 = t ^ 49 * e ^ 14 := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
    rw [h_weight_3]
    rwa [map_div₀, map_mul, map_pow, map_pow, pow_le_t] at h
  have h2 : W P ^ 2 * W Z ^ 7 ≤ t ^ 7 * e ^ 2 * N :=
    (div_le_iff₀ (zero_lt_iff.mpr hN)).mp h1
  unfold small_valuation_pred
  calc W (ul * Z) ^ 7 * W P ^ 2 = W ul ^ 7 * (W P ^ 2 * W Z ^ 7) := by
        rw [map_mul, mul_pow, mul_assoc, mul_comm (W Z ^ 7)]
    _ ≤ N ^ 7 * (t ^ 7 * e ^ 2 * N) :=
        mul_le_mul' (pow_le_pow_left₀ zero_le hul 7) h2
    _ = t ^ 7 * (e ^ 2 * N ^ 8) := by rw [pow_succ N 7]; ac_rfl

theorem valuation_strict_bound_valuation_permutation_invariance_3 {F : Type} [Field F] (W : Valuation F Γ) {P Z h_pi_val_discrete ul : F} {N e : Γ}
    (hN : N ≠ 0) (he : e ≠ 0) (pow_le_t : W h_pi_val_discrete = N) (hul : W ul < N)
    (h : W (P ^ 2 * Z ^ 7 / h_pi_val_discrete) ^ 7 ≤ e ^ 14) :
    W (ul * Z) ^ 7 * W P ^ 2 < e ^ 2 * N ^ 8 := by
  have h1 : W P ^ 2 * W Z ^ 7 / N ≤ e ^ 2 := by
    refine le_of_pow_le_pow_left₀ (n := 7) (by norm_num) zero_le ?_
    rw [← pow_mul]
    rwa [map_div₀, map_mul, map_pow, map_pow, pow_le_t] at h
  have h2 : W P ^ 2 * W Z ^ 7 ≤ e ^ 2 * N := (div_le_iff₀ (zero_lt_iff.mpr hN)).mp h1
  calc W (ul * Z) ^ 7 * W P ^ 2 = W ul ^ 7 * (W P ^ 2 * W Z ^ 7) := by
        rw [map_mul, mul_pow, mul_assoc, mul_comm (W Z ^ 7)]
    _ ≤ W ul ^ 7 * (e ^ 2 * N) := mul_le_mul' le_rfl h2
    _ < N ^ 7 * (e ^ 2 * N) := mul_lt_mul_of_pos_right
        (pow_lt_pow_left₀ hul zero_le (by norm_num))
        (zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ he) hN))
    _ = e ^ 2 * N ^ 8 := by rw [pow_succ N 7]; ac_rfl

theorem gamma_product_inequality {t e N divisibility_constraints_full a b twisted_action_on_triple ub : Γ} (ha : twisted_action_on_triple * a ^ 7 ≤ e * N)
    (hb : ub * b ^ 7 ≤ e * N) (hPa : divisibility_constraints_full ≤ N ^ 3 * twisted_action_on_triple) (hPb : divisibility_constraints_full ≤ N ^ 3 * ub) :
    (t * a * b) ^ 7 * divisibility_constraints_full ^ 2 ≤ t ^ 7 * (e ^ 2 * N ^ 8) := by
  calc (t * a * b) ^ 7 * divisibility_constraints_full ^ 2 = t ^ 7 * (a ^ 7 * b ^ 7 * (divisibility_constraints_full * divisibility_constraints_full)) := by
        rw [mul_pow, mul_pow, pow_two]; ac_rfl
    _ ≤ t ^ 7 * (a ^ 7 * b ^ 7 * (N ^ 3 * twisted_action_on_triple * (N ^ 3 * ub))) := by gcongr
    _ = t ^ 7 * (N ^ 3 * N ^ 3 * ((twisted_action_on_triple * a ^ 7) * (ub * b ^ 7))) := by ac_rfl
    _ ≤ t ^ 7 * (N ^ 3 * N ^ 3 * ((e * N) * (e * N))) := by gcongr
    _ = t ^ 7 * (e ^ 2 * N ^ 8) := by
        rw [pow_two, show N ^ 8 = N ^ 3 * N ^ 3 * N * N by
          rw [← pow_add, ← pow_succ, ← pow_succ]]
        ac_rfl

theorem derivation_valuation_quotient_valuation_permutation_invariance_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    derivative_ratio_valuation_dichotomy_main D (x / y) = derivative_ratio_valuation_dichotomy_main D x - derivative_ratio_valuation_dichotomy_main D y := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem derivation_valuation_difference_existence {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (W : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (a : Fin 4)
    (ha : W (u a) = norm_sup W u) :
    ∃ A : Fin 4 → F, (∀ i j, derivative_ratio_valuation_dichotomy_main D (u i / u j) = A i - A j) ∧
      ∀ i, W (u i) * W (A i) ^ 7 ≤ pair_sup D W u * norm_sup W u := by
  refine ⟨fun i => derivative_ratio_valuation_dichotomy_main D (u i / u a), fun i j => ?_, fun i => ?_⟩
  · simp only [derivation_valuation_quotient_valuation_permutation_invariance_3 D (hu _) (hu _)]
    ring
  · have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D W u c.1 c.2)
      (Finset.mem_univ (i, a))
    change pp D W u i a ≤ pair_sup D W u at h
    have hN : norm_sup W u ≠ 0 := ha ▸ W.ne_zero_iff.mpr (hu a)
    rw [bounded_height_framework.valuation_dichotomy_main.pp, map_mul, map_mul, map_pow, ha,
      div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 2 hN))] at h
    have h' : (W (u i) * W (derivative_ratio_valuation_dichotomy_main D (u i / u a)) ^ 7) * norm_sup W u ≤
        (pair_sup D W u * norm_sup W u) * norm_sup W u := by
      calc _ = W (u i) * norm_sup W u * W (derivative_ratio_valuation_dichotomy_main D (u i / u a)) ^ 7 := by ac_rfl
        _ ≤ pair_sup D W u * norm_sup W u ^ 2 := h
        _ = _ := by rw [pow_two]; ac_rfl
    exact le_of_mul_le_mul_right h' (zero_lt_iff.mpr hN)

theorem product_valuation_bound_valuation_permutation_invariance_3 {F : Type} [Field F] (W : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) :
    W (∏ k, u k) ≤ norm_sup W u ^ 3 * W (u i) := by
  have hle : ∀ k, W (u k) ≤ norm_sup W u := fun k =>
    Finset.le_sup (f := fun k => W (u k)) (Finset.mem_univ k)
  rw [← Finset.mul_prod_erase Finset.univ u (Finset.mem_univ i), map_mul, map_prod, mul_comm]
  refine mul_le_mul' ?_ le_rfl
  calc _ ≤ norm_sup W u ^ (Finset.univ.erase i).card :=
        Finset.prod_le_pow_card _ _ _ fun k _ => hle k
    _ = _ := by rw [Finset.card_erase_of_mem (Finset.mem_univ i)]; simp

theorem derivation_discriminant_power {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {q0 : F → F} {I : Set (Fin 4)}
    (hM : choice_hypothesis_bundle u S q0 I) : total_rank_sum D S.base_valuation S.δ0 u = pair_sup D S.base_valuation u ^ 14 := by
  rw [bounded_height_framework.valuation_dichotomy_main.total_rank_sum, dite_eq_right_iff.mpr fun h => absurd h hM.1]
  exact congrArg (· ^ 14) (max_eq_left hM.2.2.2.2.2)

theorem non_degeneracy_permutation {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {w : Valuation F Γ} {u : Fin 4 → F} (hz : ¬ exists_small_pair D w u)
    (σ : Perm (Fin 4)) (i : Fin 3) : ¬ witt_congruence_pair D w (good_tuple_drop i (u ∘ σ)) := by
  intro hN
  apply hz
  apply permutation_invariance_valuation_permutation_invariance_3 D w u (σ * swap 1 i.succ)
  refine ⟨0, ?_⟩
  have e : good_tuple_drop 0 (u ∘ ⇑(σ * swap 1 i.succ)) = good_tuple_drop i (u ∘ σ) := by
    funext j
    simp [good_tuple_drop]
  rw [e, permutation_invariance_repeat]
  have h := hN.1
  rwa [show good_tuple_drop i (u ∘ σ) = u ∘ ⇑(σ * swap 1 i.succ) from rfl, permutation_invariance_repeat] at h

theorem valuation_bound_with_choice_valuation_permutation_invariance_3_2 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : setup_data u S q0 q I)
    (hz : ¬ exists_small_pair D S.base_valuation u) (C : Choice u S q0 I) (σ : Perm (Fin 4)) (k : Fin 4)
    (hk : σ 0 = k) (hb : S.base_valuation (u k) = norm_sup S.base_valuation u) :
    S.base_valuation ((∏ i, u i) ^ 2 * (C.E k - specific_cross_term D S.δ0 q0 (u ∘ σ) / u k) ^ 7 / u k) ^ 7 ≤
      S.base_valuation 2 ^ 49 * total_rank_sum D S.base_valuation S.δ0 u := by
  have hs : sub_equiv_inductive D u := hS.2.1
  have integrality_under_hasse_derivative_property : sub_equiv_inductive D (u ∘ C.σ k) := by
    obtain ⟨i, j, hij⟩ := hs.coprime_quadruple_derivative_nonzero
    exact ⟨(Equiv.sum_comp (C.σ k) u).trans hs.eq, fun i => hs.ne _,
      fun i j h => hs.off _ _ ((C.σ k).injective.ne h), (C.σ k).symm i, (C.σ k).symm j,
      by simpa using hij⟩
  have hN := (hS.1.2.2.2.1 K F D (u ∘ C.σ k) integrality_under_hasse_derivative_property S.base_valuation S.δ0 q0 S.small S.alpha_idempotent_on_projection
    hS.2.2.2.1).2 (C.E k) (C.solution_form_all k)
  have hρ : ((C.σ k)⁻¹ * σ) 0 = 0 := by
    rw [Perm.mul_apply, hk, Perm.inv_eq_iff_eq]
    exact (C.fix k).symm
  have boolean_component_weight : (u ∘ C.σ k) ∘ ⇑((C.σ k)⁻¹ * σ) = u ∘ σ := by
    funext i
    simp
  have hE : solution_form D S.base_valuation S.δ0 q0 ((u ∘ C.σ k) ∘ ⇑((C.σ k)⁻¹ * σ))
      (specific_cross_term D S.δ0 q0 (u ∘ σ) / u k) := by
    rw [boolean_component_weight]
    refine Or.inr ⟨non_degeneracy_permutation hz σ, Or.inl ⟨?_, ?_⟩⟩
    · rw [max_valuation_permutation_invariance]
      simpa [hk] using hb
    · simp [hk]
  have h := hN.2 _ _ hρ hE
  have hsy := hS.1.2.1 K F D u hs S.base_valuation S.δ0 q0 S.small S.alpha_idempotent_on_projection hS.2.2.2.1
  rw [hsy.2.1 (C.σ k)] at h
  unfold bounded_height_framework.valuation_dichotomy_main.valuation_lt_r at h
  simpa only [Function.comp_apply, Equiv.prod_comp, C.fix k] using h

theorem valuation_bound_choice_simplified {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {q0 : F → F}
    {I : Set (Fin 4)} (hM : choice_hypothesis_bundle u S q0 I) (C : Choice u S q0 I) (k : Fin 4) :
    S.base_valuation ((∏ i, u i) ^ 2 * C.E k ^ 7 / u k) ^ 7 ≤ pair_sup D S.base_valuation u ^ 14 := by
  have h := hM.2.1 (C.σ k) (C.E k) (C.solution_form_all k)
  have h' : valuation_lt_r S.base_valuation (u ∘ C.σ k) (C.E k) ≤ total_rank_sum D S.base_valuation S.δ0 u := by
    by_cases hk : C.σ k 0 ∈ I
    · exact (h.1 hk).le
    · exact (h.2 hk).le
  rw [derivation_discriminant_power hM] at h'
  unfold bounded_height_framework.valuation_dichotomy_main.valuation_lt_r at h'
  simpa only [Function.comp_apply, Equiv.prod_comp, C.fix k] using h'

theorem valuation_triple_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : setup_data u S q0 q I)
    (hM : choice_hypothesis_bundle u S q0 I) (C : Choice u S q0 I) {A : Fin 4 → F}
    (hA : ∀ i j, derivative_ratio_valuation_dichotomy_main D (u i / u j) = A i - A j) (σ : Perm (Fin 4)) (k l m j : Fin 4)
    (h0 : σ 0 = k) (h1 : σ 1 = l) (h2 : σ 2 = m) (h3 : σ 3 = j)
    (make_tuple : S.base_valuation (u k) = norm_sup S.base_valuation u) (interleaved_element_construction : S.base_valuation (u l) = norm_sup S.base_valuation u)
    (commutator_maps_B_to_L : S.base_valuation (u j) = norm_sup S.base_valuation u) :
    small_valuation_pred S.base_valuation (S.base_valuation (∏ i, u i) ^ 2)
      (S.base_valuation 2 ^ 7 * (pair_sup D S.base_valuation u ^ 2 * norm_sup S.base_valuation u ^ 8))
      (u l * C.E k + u k * C.E l - (A m - A j) * (A k - A l + A m - A j)) := by
  have hs : sub_equiv_inductive D u := hS.2.1
  have hN : norm_sup S.base_valuation u ≠ 0 := make_tuple ▸ S.base_valuation.ne_zero_iff.mpr (hs.ne k)
  have hR := derivation_discriminant_power hM
  have hle : ∀ i, S.base_valuation (u i) ≤ norm_sup S.base_valuation u := fun i =>
    Finset.le_sup (f := fun i => S.base_valuation (u i)) (Finset.mem_univ i)
  have hY := hM.2.2.2.2.1 σ (by rw [h0]; exact make_tuple) (by rw [h1]; exact interleaved_element_construction)
    (by rw [h3]; exact commutator_maps_B_to_L)
  have d1 := valuation_bound_with_choice_valuation_permutation_invariance_3_2 hS hM.1 C σ k h0 make_tuple
  have d2 := valuation_bound_with_choice_valuation_permutation_invariance_3_2 hS hM.1 C (σ * swap 0 1) l
    (by rw [Perm.mul_apply, swap_apply_left, h1]) interleaved_element_construction
  have hc : specific_cross_term D S.δ0 q0 (u ∘ ⇑(σ * swap 0 1 : Perm (Fin 4))) =
      specific_cross_term D S.δ0 q0 (u ∘ σ ∘ swap 0 1) := rfl
  rw [hR] at hY d1 d2
  rw [hc] at d2
  rw [h0, h1, h2, h3] at hY
  have hg : weight_function_sum_of_ratios D (u ∘ σ) = A k - A l + (A m - A j) := by
    simp only [weight_function_sum_of_ratios, Function.comp_apply, h0, h1, h2, h3, hA]
  have e : u l * C.E k + u k * C.E l - (A m - A j) * (A k - A l + A m - A j) =
      u l * (specific_cross_term D S.δ0 q0 (u ∘ σ) / u k + u k * specific_cross_term D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u l ^ 2 -
        derivative_ratio_valuation_dichotomy_main D (u m / u j) * weight_function_sum_of_ratios D (u ∘ σ) / u l) +
      u l * (C.E k - specific_cross_term D S.δ0 q0 (u ∘ σ) / u k) +
      u k * (C.E l - specific_cross_term D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u l) := by
    rw [hg, hA m j]
    have := hs.ne k
    have := hs.ne l
    field_simp
    ring
  rw [e]
  exact small_valuation_add (small_valuation_add
    (valuation_bound_via_auxiliary S.base_valuation hN make_tuple (hle l) hY) (valuation_bound_via_auxiliary S.base_valuation hN make_tuple (hle l) d1))
    (valuation_bound_via_auxiliary S.base_valuation hN interleaved_element_construction (hle k) d2)

theorem valuation_power_squaring {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (W : Valuation F Γ) (u : Fin 4 → F) {x : F}
    (h : W x ^ 7 * W (∏ i, u i) ^ 2 < pair_sup D W u ^ 2 * norm_sup W u ^ 8) :
    W x ^ 14 * W (∏ i, u i) ^ 4 < composite_valuation_bound_valuation_permutation_invariance_3 D W u := by
  have e1 : W x ^ 14 * W (∏ i, u i) ^ 4 = (W x ^ 7 * W (∏ i, u i) ^ 2) ^ 2 := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
  have e2 : composite_valuation_bound_valuation_permutation_invariance_3 D W u = (pair_sup D W u ^ 2 * norm_sup W u ^ 8) ^ 2 := by
    rw [composite_valuation_bound_valuation_permutation_invariance_3, mul_pow, ← pow_mul, ← pow_mul]
  rw [e1, e2]
  exact pow_lt_pow_left₀ h zero_le (by norm_num)

theorem valuation_sum_bound_valuation_permutation_invariance_3_2 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : setup_data u S q0 q I)
    (hM : choice_hypothesis_bundle u S q0 I) (C : Choice u S q0 I) :
    S.base_valuation (weight_function_sum_of_ratios D u ^ 2 + ∑ k ∈ Finset.univ.filter (fun k => S.base_valuation (u k) = norm_sup S.base_valuation u),
      u k * C.E k) ^ 14 * S.base_valuation (∏ i, u i) ^ 4 < composite_valuation_bound_valuation_permutation_invariance_3 D S.base_valuation u := by
  have hs : sub_equiv_inductive D u := hS.2.1
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => S.base_valuation (u k))
  have ha' : S.base_valuation (u a) = norm_sup S.base_valuation u := ha.symm
  obtain ⟨A, hA, prod_in_weight_submodule⟩ := derivation_valuation_difference_existence D S.base_valuation u hs.ne a ha'
  have hN : norm_sup S.base_valuation u ≠ 0 := ha' ▸ S.base_valuation.ne_zero_iff.mpr (hs.ne a)
  have hle : ∀ i, S.base_valuation (u i) ≤ norm_sup S.base_valuation u := fun i =>
    Finset.le_sup (f := fun i => S.base_valuation (u i)) (Finset.mem_univ i)
  have he : pair_sup D S.base_valuation u ≠ 0 := by
    obtain ⟨i, j, hij⟩ := hs.coprime_quadruple_derivative_nonzero
    have hom : derivative_ratio_valuation_dichotomy_main D (u i / u j) ≠ 0 := div_ne_zero hij (div_ne_zero (hs.ne i) (hs.ne j))
    have hpp : pp D S.base_valuation u i j ≠ 0 := by
      rw [bounded_height_framework.valuation_dichotomy_main.pp]
      exact div_ne_zero (S.base_valuation.ne_zero_iff.mpr (mul_ne_zero (mul_ne_zero (hs.ne i) (hs.ne j))
        (pow_ne_zero _ hom))) (pow_ne_zero _ hN)
    intro h0
    apply hpp
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.base_valuation u c.1 c.2)
      (Finset.mem_univ (i, j))
    change pp D S.base_valuation u i j ≤ pair_sup D S.base_valuation u at h
    rw [h0] at h
    exact le_antisymm h zero_le
  have hT : pair_sup D S.base_valuation u ^ 2 * norm_sup S.base_valuation u ^ 8 ≠ 0 := mul_ne_zero (pow_ne_zero _ he) (pow_ne_zero _ hN)
  have ht : S.base_valuation 2 < 1 := by simpa using S.small
  have hQ : ∀ i j, small_valuation_pred S.base_valuation (S.base_valuation (∏ i, u i) ^ 2)
      (S.base_valuation 2 ^ 7 * (pair_sup D S.base_valuation u ^ 2 * norm_sup S.base_valuation u ^ 8)) (2 * A i * A j) := fun i j => by
    unfold small_valuation_pred
    rw [map_mul, map_mul]
    exact gamma_product_inequality (prod_in_weight_submodule i) (prod_in_weight_submodule j) (product_valuation_bound_valuation_permutation_invariance_3 _ _ i) (product_valuation_bound_valuation_permutation_invariance_3 _ _ j)
  have h_length_bound_2 : weight_function_sum_of_ratios D u = A 0 - A 1 + (A 2 - A 3) := by
    simp only [weight_function_sum_of_ratios, hA]
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hs.eq
    rwa [Fin.sum_univ_four] at this
  apply valuation_power_squaring
  rw [h_length_bound_2]
  by_cases h4 : ∀ i, S.base_valuation (u i) = norm_sup S.base_valuation u
  · rw [Finset.filter_true_of_mem (fun i _ => h4 i), Fin.sum_univ_four]
    have p1 := valuation_triple_bound hS hM C hA 1 0 1 2 3 rfl rfl rfl rfl (h4 0) (h4 1) (h4 3)
    have p2 := valuation_triple_bound hS hM C hA (swap 1 2) 0 2 1 3 (by decide) (by decide)
      (by decide) (by decide) (h4 0) (h4 2) (h4 3)
    have two_pow_le_ack_three := valuation_triple_bound hS hM C hA (swap 1 3 * swap 2 3) 0 3 1 2 (by decide)
      (by decide) (by decide) (by decide) (h4 0) (h4 3) (h4 2)
    have pow_four_le_two_pow := valuation_triple_bound hS hM C hA (swap 0 1 * swap 1 2) 1 2 0 3 (by decide)
      (by decide) (by decide) (by decide) (h4 1) (h4 2) (h4 3)
    have primrec2_const_second := valuation_triple_bound hS hM C hA (swap 0 1 * swap 1 3 * swap 2 3) 1 3 0 2
      (by decide) (by decide) (by decide) (by decide) (h4 1) (h4 3) (h4 2)
    have hecke_Hv_satisfies_condition := valuation_triple_bound hS hM C hA (swap 0 2 * swap 1 3) 2 3 0 1 (by decide)
      (by decide) (by decide) (by decide) (h4 2) (h4 3) (h4 1)
    have key : (A 0 - A 1 + (A 2 - A 3)) ^ 2 +
        (u 0 * C.E 0 + u 1 * C.E 1 + u 2 * C.E 2 + u 3 * C.E 3) =
        (-(2 * A 0 * A 0) - 2 * A 0 * A 1 - 2 * A 0 * A 1 + 2 * A 0 * A 2 + 2 * A 0 * A 2
         + 2 * A 0 * A 3 + 2 * A 0 * A 3 - 2 * A 1 * A 1 + 2 * A 1 * A 2 + 2 * A 1 * A 2
         + 2 * A 1 * A 3 + 2 * A 1 * A 3 - 2 * A 2 * A 2 - 2 * A 2 * A 3 - 2 * A 2 * A 3
         - 2 * A 3 * A 3) - (
        (u 1 * C.E 0 + u 0 * C.E 1
          - (A 2 - A 3) * (A 0 - A 1 + A 2 - A 3)) +
        (u 2 * C.E 0 + u 0 * C.E 2
          - (A 1 - A 3) * (A 0 - A 2 + A 1 - A 3)) +
        (u 3 * C.E 0 + u 0 * C.E 3
          - (A 1 - A 2) * (A 0 - A 3 + A 1 - A 2)) +
        (u 2 * C.E 1 + u 1 * C.E 2
          - (A 0 - A 3) * (A 1 - A 2 + A 0 - A 3)) +
        (u 3 * C.E 1 + u 1 * C.E 3
          - (A 0 - A 2) * (A 1 - A 3 + A 0 - A 2)) +
        (u 3 * C.E 2 + u 2 * C.E 3
          - (A 0 - A 1) * (A 2 - A 3 + A 0 - A 1))) := by
      linear_combination (C.E 0 + C.E 1 + C.E 2 + C.E 3) * hsum
    rw [key]
    refine small_valuation_strict_from_scaled ht hT ?_
    repeat' (with_reducible (first
      | exact hQ _ _
      | assumption
      | apply small_valuation_add
      | apply small_valuation_sub
      | apply small_valuation_neg))
  · push Not at h4
    obtain ⟨m, hm⟩ := h4
    have hm' : S.base_valuation (u m) < norm_sup S.base_valuation u := lt_of_le_of_ne (hle m) hm
    set ρ : Perm (Fin 4) := swap 3 m with h_rho_def_2
    have rho_existence : ρ 3 = m := swap_apply_left 3 m
    have sigma_tendsto_at_top : ∀ i, i ≠ 3 → S.base_valuation (u (ρ i)) = norm_sup S.base_valuation u := fun i hi =>
      unique_max_valuation_element hS m (ρ i) (fun h => hi (ρ.injective (h ▸ rho_existence).symm)) hm'
    have index_three := sigma_tendsto_at_top 0 (by decide)
    have g23_has_valuation_one := sigma_tendsto_at_top 1 (by decide)
    have product_le_exponential := sigma_tendsto_at_top 2 (by decide)
    have m_ge_three : S.base_valuation (u (ρ 3)) < norm_sup S.base_valuation u := rho_existence ▸ hm'
    have hf : ∑ k ∈ Finset.univ.filter (fun k => S.base_valuation (u k) = norm_sup S.base_valuation u), u k * C.E k =
        u (ρ 0) * C.E (ρ 0) + u (ρ 1) * C.E (ρ 1) + u (ρ 2) * C.E (ρ 2) := by
      rw [Finset.sum_filter, ← Equiv.sum_comp ρ, Fin.sum_univ_four]
      simp only [index_three, g23_has_valuation_one, product_le_exponential, ite_true, m_ge_three.ne, ite_false, add_zero]
    rw [hf]
    have hsr : u (ρ 0) + u (ρ 1) + u (ρ 2) + u (ρ 3) = 0 := by
      have := Equiv.sum_comp ρ u
      rw [hs.eq] at this
      simpa only [Fin.sum_univ_four] using this
    have hG : A 0 ^ 2 + A 1 ^ 2 + A 2 ^ 2 + A 3 ^ 2 =
        A (ρ 0) ^ 2 + A (ρ 1) ^ 2 + A (ρ 2) ^ 2 + A (ρ 3) ^ 2 := by
      have := Equiv.sum_comp ρ (fun i => A i ^ 2)
      simp only [Fin.sum_univ_four] at this
      exact this.symm
    have p1 := valuation_triple_bound hS hM C hA (ρ * swap 2 3) (ρ 0) (ρ 1) (ρ 3) (ρ 2)
      (congrArg ρ (by decide : (swap 2 3 : Perm (Fin 4)) 0 = 0))
      (congrArg ρ (by decide : (swap 2 3 : Perm (Fin 4)) 1 = 1))
      (congrArg ρ (by decide : (swap 2 3 : Perm (Fin 4)) 2 = 3))
      (congrArg ρ (by decide : (swap 2 3 : Perm (Fin 4)) 3 = 2))
      index_three g23_has_valuation_one product_le_exponential
    have p2 := valuation_triple_bound hS hM C hA (ρ * (swap 1 2 * swap 2 3)) (ρ 0) (ρ 2) (ρ 3)
      (ρ 1)
      (congrArg ρ (by decide : (swap 1 2 * swap 2 3 : Perm (Fin 4)) 0 = 0))
      (congrArg ρ (by decide : (swap 1 2 * swap 2 3 : Perm (Fin 4)) 1 = 2))
      (congrArg ρ (by decide : (swap 1 2 * swap 2 3 : Perm (Fin 4)) 2 = 3))
      (congrArg ρ (by decide : (swap 1 2 * swap 2 3 : Perm (Fin 4)) 3 = 1))
      index_three product_le_exponential g23_has_valuation_one
    have two_pow_le_ack_three := valuation_triple_bound hS hM C hA (ρ * (swap 0 1 * swap 1 2 * swap 2 3)) (ρ 1)
      (ρ 2) (ρ 3) (ρ 0)
      (congrArg ρ (by decide : (swap 0 1 * swap 1 2 * swap 2 3 : Perm (Fin 4)) 0 = 1))
      (congrArg ρ (by decide : (swap 0 1 * swap 1 2 * swap 2 3 : Perm (Fin 4)) 1 = 2))
      (congrArg ρ (by decide : (swap 0 1 * swap 1 2 * swap 2 3 : Perm (Fin 4)) 2 = 3))
      (congrArg ρ (by decide : (swap 0 1 * swap 1 2 * swap 2 3 : Perm (Fin 4)) 3 = 0))
      g23_has_valuation_one product_le_exponential index_three
    have key : (A 0 - A 1 + (A 2 - A 3)) ^ 2 +
        (u (ρ 0) * C.E (ρ 0) + u (ρ 1) * C.E (ρ 1) + u (ρ 2) * C.E (ρ 2)) =
        ((-(2 * A 0 * A 1) + 2 * A 0 * A 2 - 2 * A 0 * A 3 - 2 * A 1 * A 2 + 2 * A 1 * A 3
          - 2 * A 2 * A 3) +
        (2 * A (ρ 0) * A (ρ 1) - 2 * A (ρ 1) * A (ρ 2) + 2 * A (ρ 1) * A (ρ 3)
          + 2 * A (ρ 2) * A (ρ 3)
         + 2 * A (ρ 2) * A (ρ 3) - 2 * A (ρ 3) * A (ρ 3)) - (
        (u (ρ 1) * C.E (ρ 0) + u (ρ 0) * C.E (ρ 1)
          - (A (ρ 3) - A (ρ 2)) * (A (ρ 0) - A (ρ 1) + A (ρ 3) - A (ρ 2))) +
        (u (ρ 2) * C.E (ρ 0) + u (ρ 0) * C.E (ρ 2)
          - (A (ρ 3) - A (ρ 1)) * (A (ρ 0) - A (ρ 2) + A (ρ 3) - A (ρ 1))) +
        (u (ρ 2) * C.E (ρ 1) + u (ρ 1) * C.E (ρ 2)
          - (A (ρ 3) - A (ρ 0)) * (A (ρ 1) - A (ρ 2) + A (ρ 3) - A (ρ 0))))) -
        (u (ρ 3) * C.E (ρ 0) + u (ρ 3) * C.E (ρ 1) + u (ρ 3) * C.E (ρ 2)) := by
      linear_combination hG + (C.E (ρ 0) + C.E (ρ 1) + C.E (ρ 2)) * hsr
    rw [key]
    refine strict_small_valuation_sub (small_valuation_strict_from_scaled ht hT ?_) ?_
    · repeat' (with_reducible (first
        | exact hQ _ _
        | assumption
        | apply small_valuation_add
        | apply small_valuation_sub
        | apply small_valuation_neg))
    · exact strict_small_valuation_add (strict_small_valuation_add
        (valuation_strict_bound_valuation_permutation_invariance_3 S.base_valuation hN he index_three m_ge_three (valuation_bound_choice_simplified hM C _))
        (valuation_strict_bound_valuation_permutation_invariance_3 S.base_valuation hN he g23_has_valuation_one m_ge_three (valuation_bound_choice_simplified hM C _)))
        (valuation_strict_bound_valuation_permutation_invariance_3 S.base_valuation hN he product_le_exponential m_ge_three (valuation_bound_choice_simplified hM C _))

theorem multiplicative_valuation_permutation_invariance_3_4 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : log_cubed_bound (a * b) = log_cubed_bound a + log_cubed_bound b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp only [log_cubed_bound, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.fst_add]

theorem multiplicative_valuation_permutation_invariance_3_5 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : valuation_int_part (a * b) = valuation_int_part a + valuation_int_part b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp only [valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add, neg_add]

theorem power_valuation_permutation_invariance_3_3 {a : Γ} (ha : a ≠ 0) (n : ℕ) : log_cubed_bound (a ^ n) = n * log_cubed_bound a := by
  induction n with
  | zero =>
    simp [log_cubed_bound]
    rfl
  | succ n ih =>
    rw [pow_succ, multiplicative_valuation_permutation_invariance_3_4 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem valuation_pow_valuation_permutation_invariance_3 {a : Γ} (ha : a ≠ 0) (n : ℕ) : valuation_int_part (a ^ n) = n * valuation_int_part a := by
  induction n with
  | zero =>
    simp [valuation_int_part]
    rfl
  | succ n ih =>
    rw [pow_succ, multiplicative_valuation_permutation_invariance_3_5 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem valuation_div_valuation_permutation_invariance_3 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : log_cubed_bound (a / b) = log_cubed_bound a - log_cubed_bound b := by
  have h := multiplicative_valuation_permutation_invariance_3_4 (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ a hb] at h
  linarith

theorem valuation_monotone_valuation_permutation_invariance_3 {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : log_cubed_bound a ≤ log_cubed_bound b := by
  have hb : b ≠ 0 := fun e => ha (le_antisymm (e ▸ h) zero_le)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [log_cubed_bound, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  have hxy : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := WithZero.coe_le_coe.mp h
  rcases (Prod.Lex.le_iff).mp hxy with h | ⟨h, _⟩
  · exact le_of_lt h
  · exact le_of_eq h

theorem valuation_strict_mono_same_order {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (ho : valuation_int_part a = valuation_int_part b) (h : a < b) :
    log_cubed_bound a < log_cubed_bound b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at ho ⊢
  have hxy : Multiplicative.toAdd x < Multiplicative.toAdd y := WithZero.coe_lt_coe.mp h
  rcases (Prod.Lex.lt_iff).mp hxy with h | ⟨_, h⟩
  · exact h
  · exact absurd ho (ne_of_lt h)

theorem valuation_lt_imp_lt {a b : Γ} (hb : b ≠ 0) (h : log_cubed_bound a < log_cubed_bound b) : a < b := by
  rcases lt_or_ge a b with h' | h'
  · exact h'
  · exact absurd (valuation_monotone_valuation_permutation_invariance_3 hb h') (not_le.mpr h)

theorem valuation_eq_of_val_sub_lt {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex p K F D) {x y : F} (h : S.base_valuation (x - y) < S.base_valuation x)
    (d : S.Dir) : S.w d x = S.w d y := by
  by_cases hxy : x - y = 0
  · rw [sub_eq_zero.mp hxy]
  have hx : x ≠ 0 := by
    rintro rfl
    simp at h
  have hl := valuation_strict_mono_same_order ((S.base_valuation).ne_zero_iff.mpr hxy) ((S.base_valuation).ne_zero_iff.mpr hx)
    (by rw [S.valuation_int_zero, S.valuation_int_zero]) h
  rw [← S.size d, ← S.size d] at hl
  have hlt : S.w d (x - y) < S.w d x := by
    rcases lt_or_ge (S.w d (x - y)) (S.w d x) with h' | h'
    · exact h'
    · exact absurd (valuation_monotone_valuation_permutation_invariance_3 ((S.w d).ne_zero_iff.mpr hx) h') (not_le.mpr hl)
  have e : y = x - (x - y) := by ring
  rw [e, Valuation.map_sub_eq_of_lt_left _ hlt]

theorem fin4_pair_partition_valuation_permutation_invariance_3 : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
    c ≠ d →
      ((((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) ∧ ((c = 2 ∧ d = 3) ∨ (c = 3 ∧ d = 2))) ∨
        (((a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)) ∧ ((c = 0 ∧ d = 1) ∨ (c = 1 ∧ d = 0)))) ∨
      ((((a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)) ∧ ((c = 1 ∧ d = 3) ∨ (c = 3 ∧ d = 1))) ∨
        (((a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1)) ∧ ((c = 0 ∧ d = 2) ∨ (c = 2 ∧ d = 0)))) ∨
      ((((a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0)) ∧ ((c = 2 ∧ d = 1) ∨ (c = 1 ∧ d = 2))) ∨
        (((a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2)) ∧ ((c = 0 ∧ d = 3) ∨ (c = 3 ∧ d = 0)))) := by
  intro a b c d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp

theorem fin4_exists_fourth (k l m : Fin 4) : ∃ n : Fin 4, n ≠ k ∧ n ≠ l ∧ n ≠ m := by
  have h : (({k, l, m} : Finset (Fin 4))ᶜ).Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl]
    have := Finset.card_le_three (a := k) (b := l) (c := m)
    simp only [Fintype.card_fin]
    omega
  obtain ⟨n, hn⟩ := h
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  exact ⟨n, hn⟩

theorem fin4_perm_extension_valuation_permutation_invariance_3_2 (k l m : Fin 4) (exists_compatible_beta : k ≠ l) (final_assembly_result : k ≠ m) (hlm : l ≠ m) :
    ∃ σ : Perm (Fin 4), σ 0 = k ∧ σ 1 = l ∧ σ 3 = m := by
  obtain ⟨n, hnk, hnl, hnm⟩ := fin4_exists_fourth k l m
  have hf : Function.Injective (![k, l, n, m] : Fin 4 → Fin 4) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hf), rfl, rfl, rfl⟩

theorem perm_valuation_reduction {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) :
    ∃ i : Fin 3, cross_pair_norm D w (u ∘ τ) = cross_pair_norm D w (good_tuple_drop i u) := by
  have t0 : good_tuple_drop 0 u = u := by
    funext x
    simp [good_tuple_drop]
  have t1 : ∀ j, good_tuple_drop 1 u j = u ((swap (1 : Fin 4) 2) j) := fun j => rfl
  have t2 : ∀ j, good_tuple_drop 2 u j = u ((swap (1 : Fin 4) 3) j) := fun j => rfl
  have e : ∀ v : Fin 4 → F, cross_pair_norm D w v = max (pp D w v 0 1) (pp D w v 2 3) := fun v => rfl
  have hτ : ∀ i j, i ≠ j → τ i ≠ τ j := fun i j h e => h (τ.injective e)
  have h := fin4_pair_partition_valuation_permutation_invariance_3 (τ 0) (τ 1) (τ 2) (τ 3) (hτ 0 1 (by decide)) (hτ 0 2 (by decide))
    (hτ 0 3 (by decide)) (hτ 1 2 (by decide)) (hτ 1 3 (by decide)) (hτ 2 3 (by decide))
  have s1 : (swap (1 : Fin 4) 2) 0 = 0 ∧ (swap (1 : Fin 4) 2) 1 = 2 ∧ (swap (1 : Fin 4) 2) 2 = 1 ∧
      (swap (1 : Fin 4) 2) 3 = 3 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [swap_apply_def]
  have s2 : (swap (1 : Fin 4) 3) 0 = 0 ∧ (swap (1 : Fin 4) 3) 1 = 3 ∧ (swap (1 : Fin 4) 3) 2 = 2 ∧
      (swap (1 : Fin 4) 3) 3 = 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [swap_apply_def]
  have perm_cond_apply : ∀ v : Fin 4 → F, ∀ a b c d : Fin 4, ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) →
      pp D w v a b = pp D w v c d := by
    rintro v a b c d (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact pp_symmetry_valuation_permutation_invariance_3 D w v _ _
  have n1 : cross_pair_norm D w (good_tuple_drop 1 u) = max (pp D w u 0 2) (pp D w u 1 3) := by
    rw [e, show good_tuple_drop 1 u = u ∘ swap (1 : Fin 4) 2 from rfl, pp_permutation_equivariance_valuation_permutation_invariance_3, pp_permutation_equivariance_valuation_permutation_invariance_3, s1.1, s1.2.1,
      s1.2.2.1, s1.2.2.2]
  have norm_of_two_eq_half : cross_pair_norm D w (good_tuple_drop 2 u) = max (pp D w u 0 3) (pp D w u 2 1) := by
    rw [e, show good_tuple_drop 2 u = u ∘ swap (1 : Fin 4) 3 from rfl, pp_permutation_equivariance_valuation_permutation_invariance_3, pp_permutation_equivariance_valuation_permutation_invariance_3, s2.1, s2.2.1,
      s2.2.2.1, s2.2.2.2]
  have n0 : cross_pair_norm D w (good_tuple_drop 0 u) = max (pp D w u 0 1) (pp D w u 2 3) := by
    rw [t0]
    rfl
  have twisted_coeval_term : cross_pair_norm D w (u ∘ τ) = max (pp D w u (τ 0) (τ 1)) (pp D w u (τ 2) (τ 3)) := by
    rw [e, pp_permutation_equivariance_valuation_permutation_invariance_3, pp_permutation_equivariance_valuation_permutation_invariance_3]
  rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact ⟨0, by rw [twisted_coeval_term, n0, perm_cond_apply u _ _ _ _ h1, perm_cond_apply u _ _ _ _ h2]⟩
  · exact ⟨0, by rw [twisted_coeval_term, n0, perm_cond_apply u _ _ _ _ h1, perm_cond_apply u _ _ _ _ h2, max_comm]⟩
  · exact ⟨1, by rw [twisted_coeval_term, n1, perm_cond_apply u _ _ _ _ h1, perm_cond_apply u _ _ _ _ h2]⟩
  · exact ⟨1, by rw [twisted_coeval_term, n1, perm_cond_apply u _ _ _ _ h1, perm_cond_apply u _ _ _ _ h2, max_comm]⟩
  · exact ⟨2, by rw [twisted_coeval_term, norm_of_two_eq_half, perm_cond_apply u _ _ _ _ h1, perm_cond_apply u _ _ _ _ h2]⟩
  · exact ⟨2, by rw [twisted_coeval_term, norm_of_two_eq_half, perm_cond_apply u _ _ _ _ h1, perm_cond_apply u _ _ _ _ h2, max_comm]⟩

theorem nonvanishing_perm_invariant {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hz : ¬ exists_small_pair D w u)
    (τ : Perm (Fin 4)) : ¬ witt_congruence_pair D w (u ∘ τ) := by
  rintro ⟨h, -⟩
  obtain ⟨i, hi⟩ := perm_valuation_reduction D w u τ
  rw [hi, permutation_invariance_repeat] at h
  exact hz ⟨i, h⟩

theorem nonvanishing_perm_subtuple {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hz : ¬ exists_small_pair D w u)
    (τ : Perm (Fin 4)) (i : Fin 3) : ¬ witt_congruence_pair D w (good_tuple_drop i (u ∘ τ)) :=
  nonvanishing_perm_invariant D w u hz (τ * swap 1 i.succ)

theorem valuation_product_ratio_bound_valuation_permutation_invariance_3_2 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex p K F D) {x y z t P o g e N : F}
    (hP : P = x * y * z * t) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (ht : t ≠ 0) (he : e ≠ 0)
    (hN : N ≠ 0) (hom : S.base_valuation (x * y * o ^ 7) ≤ S.base_valuation e * S.base_valuation N ^ 2)
    (hg : S.base_valuation g ^ 28 * S.base_valuation P ^ 4 < S.base_valuation e ^ 4 * S.base_valuation N ^ 16) (h_kappa_in_set : S.base_valuation z = S.base_valuation N) :
    S.base_valuation (P ^ 2 * (o * g / z) ^ 7 / t) < S.base_valuation (e ^ 2) := by
  have hpos : 0 < S.base_valuation (e ^ 2) := zero_lt_iff.mpr ((S.base_valuation).ne_zero_iff.mpr (pow_ne_zero _ he))
  by_cases ho : o = 0
  · simpa [ho] using hpos
  by_cases hg0 : g = 0
  · simpa [hg0] using hpos
  have hP0 : P ≠ 0 := by
    rw [hP]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hx hy) hz) ht
  have slice_by_bool : S.base_valuation x ≠ 0 := (S.base_valuation).ne_zero_iff.mpr hx
  have weight_value_nonzero_at : S.base_valuation y ≠ 0 := (S.base_valuation).ne_zero_iff.mpr hy
  have wz : S.base_valuation z ≠ 0 := (S.base_valuation).ne_zero_iff.mpr hz
  have wt : S.base_valuation t ≠ 0 := (S.base_valuation).ne_zero_iff.mpr ht
  have holds_quadratic_form_packing_bounds : S.base_valuation e ≠ 0 := (S.base_valuation).ne_zero_iff.mpr he
  have h_integrability : S.base_valuation N ≠ 0 := (S.base_valuation).ne_zero_iff.mpr hN
  have wo : S.base_valuation o ≠ 0 := (S.base_valuation).ne_zero_iff.mpr ho
  have valuation_bound_sum_T7 : S.base_valuation g ≠ 0 := (S.base_valuation).ne_zero_iff.mpr hg0
  have product_over_complement_vars : S.base_valuation P ≠ 0 := (S.base_valuation).ne_zero_iff.mpr hP0
  have h1 := valuation_monotone_valuation_permutation_invariance_3 (by simp [slice_by_bool, weight_value_nonzero_at, wo]) hom
  have h2 := valuation_strict_mono_same_order (by simp [valuation_bound_sum_T7, product_over_complement_vars]) (by simp [holds_quadratic_form_packing_bounds, h_integrability])
    (by rw [← map_pow, ← map_pow, ← map_mul, ← map_pow, ← map_pow, ← map_mul, S.valuation_int_zero, S.valuation_int_zero]) hg
  have h3 : log_cubed_bound (S.base_valuation P) = log_cubed_bound (S.base_valuation x) + log_cubed_bound (S.base_valuation y) + log_cubed_bound (S.base_valuation z) + log_cubed_bound (S.base_valuation t) := by
    rw [hP, map_mul, map_mul, map_mul, multiplicative_valuation_permutation_invariance_3_4 (by simp [slice_by_bool, weight_value_nonzero_at, wz]) wt,
      multiplicative_valuation_permutation_invariance_3_4 (by simp [slice_by_bool, weight_value_nonzero_at]) wz, multiplicative_valuation_permutation_invariance_3_4 slice_by_bool weight_value_nonzero_at]
  apply valuation_lt_imp_lt (by simp [holds_quadratic_form_packing_bounds])
  simp only [map_mul, map_div₀, map_pow] at h1 ⊢
  rw [h_kappa_in_set] at h3 ⊢
  simp (disch := simp [*]) only [multiplicative_valuation_permutation_invariance_3_4, power_valuation_permutation_invariance_3_3, valuation_div_valuation_permutation_invariance_3]
    at h1 h2 h3 ⊢
  push_cast at h1 h2 h3 ⊢
  linarith

theorem exists_nonzero_val_element {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex p K F D) {u : Fin 4 → F} (hs : sub_equiv_inductive D u) :
    ∃ e : F, e ≠ 0 ∧ pair_sup D S.base_valuation u = S.base_valuation e ∧ ∃ a, norm_sup S.base_valuation u = S.base_valuation (u a) := by
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => S.base_valuation (u k))
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D S.base_valuation u c.1 c.2)
  have hna : norm_sup S.base_valuation u = S.base_valuation (u a) := ha
  have hep : pair_sup D S.base_valuation u = S.base_valuation (u c.1 * u c.2 * derivative_ratio_valuation_dichotomy_main D (u c.1 / u c.2) ^ 7 / u a ^ 2) := by
    have e1 : pair_sup D S.base_valuation u = pp D S.base_valuation u c.1 c.2 := hc
    rw [e1, pp, hna, map_div₀, map_pow]
  refine ⟨_, ?_, hep, a, hna⟩
  intro h0
  obtain ⟨i, j, hij⟩ := hs.coprime_quadruple_derivative_nonzero
  have hle : pp D S.base_valuation u i j ≤ pair_sup D S.base_valuation u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.base_valuation u c.1 c.2) (Finset.mem_univ (i, j))
  rw [hep, h0, map_zero, le_zero_iff, pp, div_eq_zero_iff] at hle
  have hq : u i / u j ≠ 0 := div_ne_zero (hs.ne i) (hs.ne j)
  rcases hle with h | h
  · rw [(S.base_valuation).zero_iff] at h
    simp [derivative_ratio_valuation_dichotomy_main, hs.ne, hij, hq] at h
  · rw [hna, pow_eq_zero_iff (by norm_num), (S.base_valuation).zero_iff] at h
    exact hs.ne a h

theorem valuation_product_deriv_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (a b : Fin 4) :
    w (u a * u b * derivative_ratio_valuation_dichotomy_main D (u a / u b) ^ 7) ≤ pair_sup D w u * norm_sup w u ^ 2 := by
  have hle : pp D w u a b ≤ pair_sup D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (a, b))
  have hN : 0 < norm_sup w u ^ 2 := by
    refine pow_pos (lt_of_lt_of_le (zero_lt_iff.mpr (w.ne_zero_iff.mpr (hu a))) ?_) 2
    exact Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ a)
  rw [pp, div_le_iff₀ hN] at hle
  exact hle

theorem deriv_valuation_div {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : derivative_ratio_valuation_dichotomy_main D (x / y) = derivative_ratio_valuation_dichotomy_main D x - derivative_ratio_valuation_dichotomy_main D y := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem perm_decomposition {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (σ : Perm (Fin 4)) :
    weight_function_sum_of_ratios D (u ∘ σ) = weight_function_sum_of_ratios D u + 2 * derivative_ratio_valuation_dichotomy_main D (u (σ 0) / u 0) + 2 * derivative_ratio_valuation_dichotomy_main D (u (σ 2) / u 2) := by
  have hsum : ∑ i, derivative_ratio_valuation_dichotomy_main D (u (σ i)) = ∑ i, derivative_ratio_valuation_dichotomy_main D (u i) := Equiv.sum_comp σ (fun i => derivative_ratio_valuation_dichotomy_main D (u i))
  rw [Fin.sum_univ_four, Fin.sum_univ_four] at hsum
  simp only [weight_function_sum_of_ratios, Function.comp_apply]
  rw [deriv_valuation_div D (hu _) (hu _), deriv_valuation_div D (hu _) (hu _),
    deriv_valuation_div D (hu _) (hu _), deriv_valuation_div D (hu _) (hu _),
    deriv_valuation_div D (hu _) (hu _), deriv_valuation_div D (hu _) (hu _)]
  linear_combination (-1 : F) * hsum

theorem valuation_product_bound_valuation_permutation_invariance_3 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex p K F D) {a b c d o e N P : F}
    (hP : P = a * b * c * d) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0)
    (hN : N ≠ 0) (hom : S.base_valuation (a * b * o ^ 7) ≤ S.base_valuation e * S.base_valuation N ^ 2) (pow_le_house_pow : S.base_valuation c ≤ S.base_valuation N)
    (term_enosay : S.base_valuation d ≤ S.base_valuation N) (h2 : S.base_valuation 2 < 1) :
    S.base_valuation (2 * o) ^ 28 * S.base_valuation P ^ 4 < S.base_valuation (e ^ 4 * N ^ 16) := by
  have hpos : 0 < S.base_valuation (e ^ 4 * N ^ 16) :=
    zero_lt_iff.mpr ((S.base_valuation).ne_zero_iff.mpr (mul_ne_zero (pow_ne_zero _ he) (pow_ne_zero _ hN)))
  by_cases ho : 2 * o = 0
  · rw [ho, map_zero, zero_pow (by norm_num), zero_mul]
    exact hpos
  have h_pow_le_pow_6 : (2 : F) ≠ 0 := left_ne_zero_of_mul ho
  have ho' : o ≠ 0 := right_ne_zero_of_mul ho
  have hP0 : P ≠ 0 := by
    rw [hP]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc) hd
  have q_coeff_base : S.base_valuation a ≠ 0 := (S.base_valuation).ne_zero_iff.mpr ha
  have bound_n_H : S.base_valuation b ≠ 0 := (S.base_valuation).ne_zero_iff.mpr hb
  have omega_matrix_def : S.base_valuation c ≠ 0 := (S.base_valuation).ne_zero_iff.mpr hc
  have wd : S.base_valuation d ≠ 0 := (S.base_valuation).ne_zero_iff.mpr hd
  have holds_quadratic_form_packing_bounds : S.base_valuation e ≠ 0 := (S.base_valuation).ne_zero_iff.mpr he
  have h_integrability : S.base_valuation N ≠ 0 := (S.base_valuation).ne_zero_iff.mpr hN
  have wo : S.base_valuation o ≠ 0 := (S.base_valuation).ne_zero_iff.mpr ho'
  have between_points_inequality : S.base_valuation 2 ≠ 0 := (S.base_valuation).ne_zero_iff.mpr h_pow_le_pow_6
  have product_over_complement_vars : S.base_valuation P ≠ 0 := (S.base_valuation).ne_zero_iff.mpr hP0
  have h1 := valuation_monotone_valuation_permutation_invariance_3 (by simp [q_coeff_base, bound_n_H, wo]) hom
  have hc1 := valuation_monotone_valuation_permutation_invariance_3 omega_matrix_def pow_le_house_pow
  have moller_column_decomposition := valuation_monotone_valuation_permutation_invariance_3 wd term_enosay
  have h21 : log_cubed_bound (S.base_valuation 2) < 0 := by
    have := valuation_strict_mono_same_order between_points_inequality one_ne_zero (by rw [S.valuation_int_zero, ← map_one S.base_valuation, S.valuation_int_zero]) h2
    have l1 : log_cubed_bound (1 : Γ) = 0 := by
      simp [log_cubed_bound]
      rfl
    rwa [l1] at this
  have h3 : log_cubed_bound (S.base_valuation P) = log_cubed_bound (S.base_valuation a) + log_cubed_bound (S.base_valuation b) + log_cubed_bound (S.base_valuation c) + log_cubed_bound (S.base_valuation d) := by
    rw [hP, map_mul, map_mul, map_mul, multiplicative_valuation_permutation_invariance_3_4 (by simp [q_coeff_base, bound_n_H, omega_matrix_def]) wd,
      multiplicative_valuation_permutation_invariance_3_4 (by simp [q_coeff_base, bound_n_H]) omega_matrix_def, multiplicative_valuation_permutation_invariance_3_4 q_coeff_base bound_n_H]
  apply valuation_lt_imp_lt (by simp [holds_quadratic_form_packing_bounds, h_integrability])
  simp only [map_mul, map_pow] at h1 ⊢
  simp (disch := simp [*]) only [multiplicative_valuation_permutation_invariance_3_4, power_valuation_permutation_invariance_3_3] at h1 ⊢
  push_cast at h1 ⊢
  nlinarith

theorem valuation_sum_bound_valuation_permutation_invariance_3_3 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {c s : Γ}
    (hx : w x ^ 28 * c < s) (hy : w y ^ 28 * c < s) : w (x + y) ^ 28 * c < s := by
  rcases le_max_iff.mp (w.map_add x y) with h | h
  · exact lt_of_le_of_lt (mul_le_mul' (pow_le_pow_left' h 28) le_rfl) hx
  · exact lt_of_le_of_lt (mul_le_mul' (pow_le_pow_left' h 28) le_rfl) hy

theorem power_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (hz : ¬ exists_small_pair D w u) :
    pair_sup D w u ^ 14 ≤ total_rank_sum D w δ u := by
  unfold total_rank_sum
  simp only [hz, ↓reduceDIte]
  exact pow_le_pow_left' (le_max_left _ _) 14

theorem perm_valuation_inequality {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : setup_data u S q0 q I)
    (hg : S.base_valuation (weight_function_sum_of_ratios D u) ^ 28 * S.base_valuation (∏ i, u i) ^ 4 < composite_valuation_bound_valuation_permutation_invariance_3 D S.base_valuation u ∨ weight_function_sum_of_ratios D u = 0)
    (σ : Perm (Fin 4)) : S.base_valuation (weight_function_sum_of_ratios D (u ∘ σ)) ^ 28 * S.base_valuation (∏ i, u i) ^ 4 < composite_valuation_bound_valuation_permutation_invariance_3 D S.base_valuation u := by
  have hs := hS.2.1
  have hu := hs.ne
  obtain ⟨e, he, hep, a, hna⟩ := exists_nonzero_val_element S hs
  have h_span_scaled : composite_valuation_bound_valuation_permutation_invariance_3 D S.base_valuation u = S.base_valuation (e ^ 4 * u a ^ 16) := by
    rw [composite_valuation_bound_valuation_permutation_invariance_3, hep, hna, map_mul, map_pow, map_pow]
  have hpos : 0 < S.base_valuation (e ^ 4 * u a ^ 16) :=
    zero_lt_iff.mpr ((S.base_valuation).ne_zero_iff.mpr (mul_ne_zero (pow_ne_zero _ he) (pow_ne_zero _ (hu a))))
  have h2 : S.base_valuation (2 : F) < 1 := by simpa using S.small
  have le : ∀ k, S.base_valuation (u k) ≤ S.base_valuation (u a) := fun k =>
    hna ▸ Finset.le_sup (f := fun k => S.base_valuation (u k)) (Finset.mem_univ k)
  have two : ∀ b c : Fin 4,
      S.base_valuation (2 * derivative_ratio_valuation_dichotomy_main D (u b / u c)) ^ 28 * S.base_valuation (∏ i, u i) ^ 4 < composite_valuation_bound_valuation_permutation_invariance_3 D S.base_valuation u := by
    intro b c
    rw [h_span_scaled]
    by_cases hbc : b = c
    · subst hbc
      rw [div_self (hu b)]
      have : derivative_ratio_valuation_dichotomy_main D (1 : F) = 0 := by simp [derivative_ratio_valuation_dichotomy_main]
      rw [this, mul_zero, map_zero, zero_pow (by norm_num), zero_mul]
      exact hpos
    obtain ⟨m, hmb, unitary_inverse_product, -⟩ := fin4_exists_fourth b c b
    obtain ⟨τ, h0, h1, -⟩ := fin4_perm_extension_valuation_permutation_invariance_3_2 b c m hbc (Ne.symm hmb) (Ne.symm unitary_inverse_product)
    have hP : ∏ i, u i = u b * u c * u (τ 2) * u (τ 3) := by
      rw [← Equiv.prod_comp τ u, Fin.prod_univ_four, h0, h1]
    have hom := valuation_product_deriv_bound D S.base_valuation u hu b c
    rw [hep, hna] at hom
    exact valuation_product_bound_valuation_permutation_invariance_3 S hP (hu _) (hu _) (hu _) (hu _) he (hu a) hom (le _) (le _) h2
  rw [perm_decomposition D u hu σ]
  refine valuation_sum_bound_valuation_permutation_invariance_3_3 S.base_valuation (valuation_sum_bound_valuation_permutation_invariance_3_3 S.base_valuation ?_ (two _ _)) (two _ _)
  rcases hg with hg | hg
  · exact hg
  · rw [hg, map_zero, zero_pow (by norm_num), zero_mul, h_span_scaled]
    exact hpos

theorem equal_valuation_ratio_vanishes {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : setup_data u S q0 q I) (hM : choice_hypothesis_bundle u S q0 I)
    (aeval_homogeneous_scaling_span_integrality_transcendence : ∀ σ : Perm (Fin 4),
      S.base_valuation (weight_function_sum_of_ratios D (u ∘ σ)) ^ 28 * S.base_valuation (∏ i, u i) ^ 4 < composite_valuation_bound_valuation_permutation_invariance_3 D S.base_valuation u)
    {k l : Fin 4} (hk : k ∈ I) (transition_bound : S.base_valuation (u k) = norm_sup S.base_valuation u) (h_mem_cast : S.base_valuation (u l) = norm_sup S.base_valuation u)
    (exists_compatible_beta : k ≠ l) : l ∈ I ∧ ∀ d, valuation_int_part (S.w d (u k / u l)) = 0 := by
  have hs := hS.2.1
  have hu := hs.ne
  obtain ⟨hz, hB, hR, -, hK, -⟩ := hM
  obtain ⟨e, he, hep, a, hna⟩ := exists_nonzero_val_element S hs
  have le : ∀ j, S.base_valuation (u j) ≤ norm_sup S.base_valuation u := fun j =>
    Finset.le_sup (f := fun k => S.base_valuation (u k)) (Finset.mem_univ j)
  obtain ⟨m, main_conjunction_third_group_holds, hml, hmN⟩ : ∃ m, m ≠ k ∧ m ≠ l ∧ S.base_valuation (u m) = norm_sup S.base_valuation u := by
    obtain ⟨a, hak, implies_hecke_eigenvec_and_sl2_triple_3, -⟩ := fin4_exists_fourth k l k
    obtain ⟨b, h_dim_bound, hbl, hba⟩ := fin4_exists_fourth k l a
    by_cases ha : S.base_valuation (u a) = norm_sup S.base_valuation u
    · exact ⟨a, hak, implies_hecke_eigenvec_and_sl2_triple_3, ha⟩
    · exact ⟨b, h_dim_bound, hbl, unique_max_valuation_element hS a b (Ne.symm hba) (lt_of_le_of_ne (le a) ha)⟩
  obtain ⟨σ, h0, h1, h3⟩ := fin4_perm_extension_valuation_permutation_invariance_3_2 k l m exists_compatible_beta (Ne.symm main_conjunction_third_group_holds) (Ne.symm hml)
  set σ' : Perm (Fin 4) := σ * swap 0 1 with hσ'
  have etale_composed_etale : u ∘ ⇑σ' = u ∘ σ ∘ swap 0 1 := by
    rw [hσ', Perm.coe_mul]
  have k_nonneg : σ' 0 = l := by
    rw [hσ', Perm.mul_apply, swap_apply_left, h1]
  set P := ∏ i, u i with h_p_def
  have h_stabilizer_comap : ∀ τ : Perm (Fin 4), ∏ i, (u ∘ τ) i = P := fun τ => Equiv.prod_comp τ u
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hu i
  set char_zero_reduction_valuation := specific_cross_term D S.δ0 q0 (u ∘ σ) / u k with h_diophantine_result
  set weight_support_and_adic_conditions := specific_cross_term D S.δ0 q0 (u ∘ ⇑σ') / u l with h_eval_factor
  have h_solution_form_2 : solution_form D S.base_valuation S.δ0 q0 (u ∘ σ) char_zero_reduction_valuation := Or.inr ⟨nonvanishing_perm_subtuple D S.base_valuation u hz σ,
    Or.inl ⟨by rw [Function.comp_apply, h0, max_valuation_permutation_invariance, transition_bound], by rw [h_diophantine_result, Function.comp_apply, h0]⟩⟩
  have membership_equiv_congruence_level : solution_form D S.base_valuation S.δ0 q0 (u ∘ ⇑σ') weight_support_and_adic_conditions :=
    Or.inr ⟨nonvanishing_perm_subtuple D S.base_valuation u hz _,
      Or.inl ⟨by rw [Function.comp_apply, k_nonneg, max_valuation_permutation_invariance, h_mem_cast],
        by rw [h_eval_factor, Function.comp_apply, k_nonneg]⟩⟩
  set c := S.base_valuation (P ^ 2 / u k) with hc
  have hΦ : ∀ x : F, S.base_valuation (P ^ 2 * x ^ 7 / u k) = S.base_valuation x ^ 7 * c := by
    intro x
    rw [hc, ← map_pow, ← map_mul]
    congr 1
    ring
  have rank_sum_identity : (S.base_valuation char_zero_reduction_valuation ^ 7 * c) ^ 7 = total_rank_sum D S.base_valuation S.δ0 u := by
    have := (hB σ char_zero_reduction_valuation h_solution_form_2).1 (by rw [h0]; exact hk)
    rw [valuation_lt_r, h_stabilizer_comap, Function.comp_apply, h0, hΦ] at this
    exact this
  have h_matrix_eq := power_bound D S.base_valuation S.δ0 u hz
  have h_rank_sum_ne_zero_2 : total_rank_sum D S.base_valuation S.δ0 u ≠ 0 := by
    intro h0
    rw [h0, le_zero_iff, hep, ← map_pow, (S.base_valuation).zero_iff] at h_matrix_eq
    exact he (pow_eq_zero_iff (by norm_num) |>.mp h_matrix_eq)
  have sigma_im_bound := hK σ (by rw [h0, transition_bound]) (by rw [h1, h_mem_cast]) (by rw [h3, hmN])
  rw [h0, h1, h3] at sigma_im_bound
  set Y := derivative_ratio_valuation_dichotomy_main D (u (σ 2) / u m) * weight_function_sum_of_ratios D (u ∘ σ) / u l with hY
  set X := specific_cross_term D S.δ0 q0 (u ∘ σ) / u k + u k * specific_cross_term D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u l ^ 2 - Y
    with hX
  have h_witness_32 : (S.base_valuation X ^ 7 * c) ^ 7 < total_rank_sum D S.base_valuation S.δ0 u := by
    rw [← hΦ]
    refine lt_of_le_of_lt sigma_im_bound ?_
    have h2 : S.base_valuation (2 : F) < 1 := by simpa using S.small
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr h_rank_sum_ne_zero_2)
      (pow_lt_one₀ zero_le h2 (by norm_num))
  have h_kappa_prop : (S.base_valuation Y ^ 7 * c) ^ 7 < total_rank_sum D S.base_valuation S.δ0 u := by
    rw [← hΦ]
    have hPx : P = u (σ 2) * u m * u l * u k := by
      rw [← h_stabilizer_comap σ, Fin.prod_univ_four]
      simp only [Function.comp_apply, h0, h1, h3]
      ring
    have hom := valuation_product_deriv_bound D S.base_valuation u hu (σ 2) m
    rw [hep, hna] at hom
    have hg := aeval_homogeneous_scaling_span_integrality_transcendence σ
    rw [composite_valuation_bound_valuation_permutation_invariance_3, hep, hna] at hg
    have hb := valuation_product_ratio_bound_valuation_permutation_invariance_3_2 S (o := derivative_ratio_valuation_dichotomy_main D (u (σ 2) / u m)) (g := weight_function_sum_of_ratios D (u ∘ σ)) hPx
      (hu _) (hu _) (hu _) (hu _) he (hu a) hom hg (by rw [h_mem_cast, hna])
    refine lt_of_lt_of_le (pow_lt_pow_left₀ hb zero_le (by norm_num)) ?_
    rw [map_pow, ← pow_mul, ← hep]
    exact h_matrix_eq
  have morphism_evaluation_at_points : char_zero_reduction_valuation + u k / u l * weight_support_and_adic_conditions = X + Y := by
    rw [hX, h_diophantine_result, h_eval_factor, etale_composed_etale]
    field_simp
    ring
  have hmono : ∀ x y : F, S.base_valuation x ≤ S.base_valuation y → (S.base_valuation x ^ 7 * c) ^ 7 ≤ (S.base_valuation y ^ 7 * c) ^ 7 :=
    fun x y h => pow_le_pow_left' (mul_le_mul' (pow_le_pow_left' h 7) le_rfl) 7
  have h_combined_conditions : (S.base_valuation (char_zero_reduction_valuation + u k / u l * weight_support_and_adic_conditions) ^ 7 * c) ^ 7 < total_rank_sum D S.base_valuation S.δ0 u := by
    rw [morphism_evaluation_at_points]
    rcases le_max_iff.mp ((S.base_valuation).map_add X Y) with h | h
    · exact lt_of_le_of_lt (hmono _ _ h) h_witness_32
    · exact lt_of_le_of_lt (hmono _ _ h) h_kappa_prop
  have hlt : S.base_valuation (char_zero_reduction_valuation + u k / u l * weight_support_and_adic_conditions) < S.base_valuation char_zero_reduction_valuation := by
    by_contra independent_on_Z
    rw [not_lt] at independent_on_Z
    exact absurd (lt_of_le_of_lt (hmono _ _ independent_on_Z) h_combined_conditions) (by rw [rank_sum_identity]; exact lt_irrefl _)
  have h_val_ne_zero : char_zero_reduction_valuation ≠ 0 := by
    intro h
    rw [h, map_zero, zero_pow (by norm_num), zero_mul, zero_pow (by norm_num)] at rank_sum_identity
    exact h_rank_sum_ne_zero_2 rank_sum_identity.symm
  have hr1 : S.base_valuation (u k / u l) = 1 := by
    rw [map_div₀, transition_bound, h_mem_cast, div_self]
    rw [← transition_bound]
    exact (S.base_valuation).ne_zero_iff.mpr (hu k)
  have h_c_prime : S.base_valuation (u k / u l * weight_support_and_adic_conditions) = S.base_valuation char_zero_reduction_valuation := by
    have e1 : u k / u l * weight_support_and_adic_conditions = (char_zero_reduction_valuation + u k / u l * weight_support_and_adic_conditions) - char_zero_reduction_valuation := by ring
    rw [e1, Valuation.map_sub_eq_of_lt_right _ hlt]
  have h_kronecker_eq_6 : S.base_valuation weight_support_and_adic_conditions = S.base_valuation char_zero_reduction_valuation := by
    rw [← h_c_prime, map_mul, hr1, one_mul]
  have h_reversed_linear_poly : l ∈ I := by
    by_contra hl
    have := (hB _ weight_support_and_adic_conditions membership_equiv_congruence_level).2 (by rw [k_nonneg]; exact hl)
    rw [valuation_lt_r, h_stabilizer_comap, Function.comp_apply, k_nonneg] at this
    have e2 : S.base_valuation (P ^ 2 * weight_support_and_adic_conditions ^ 7 / u l) = S.base_valuation weight_support_and_adic_conditions ^ 7 * c := by
      rw [← hΦ, map_div₀, map_div₀, h_mem_cast, transition_bound]
    rw [e2, h_kronecker_eq_6, rank_sum_identity] at this
    exact lt_irrefl _ this
  refine ⟨h_reversed_linear_poly, fun d => ?_⟩
  have h_reduction_val := ((hR σ char_zero_reduction_valuation h_solution_form_2 (by rw [h0]; exact hk)).1 d)
  have dvr_valuation_sSup_characterization := ((hR _ weight_support_and_adic_conditions membership_equiv_congruence_level (by rw [k_nonneg]; exact h_reversed_linear_poly)).1 d)
  rw [h0] at h_reduction_val
  rw [k_nonneg] at dvr_valuation_sSup_characterization
  have pred_trace : S.w d char_zero_reduction_valuation = S.w d (-(u k / u l * weight_support_and_adic_conditions)) := by
    refine valuation_eq_of_val_sub_lt S ?_ d
    rw [sub_neg_eq_add]
    exact hlt
  have filtration_ne_zero : weight_support_and_adic_conditions ≠ 0 := by
    intro h
    rw [h, map_zero] at h_kronecker_eq_6
    exact h_val_ne_zero ((S.base_valuation).zero_iff.mp h_kronecker_eq_6.symm)
  have hr0 : u k / u l ≠ 0 := div_ne_zero (hu k) (hu l)
  have ratio_bilinear_derivation_difference : S.w d (P ^ 2 * char_zero_reduction_valuation ^ 7 / u k) =
      S.w d (u k / u l) ^ 6 * S.w d (P ^ 2 * weight_support_and_adic_conditions ^ 7 / u l) := by
    have bounded_rational_projection_from_linear_map : S.w d (P ^ 2 * char_zero_reduction_valuation ^ 7 / u k) = S.w d (P ^ 2 * (-(u k / u l * weight_support_and_adic_conditions)) ^ 7 / u k) := by
      rw [map_div₀, map_mul, map_pow (S.w d) char_zero_reduction_valuation, pred_trace, ← map_pow, ← map_mul, ← map_div₀]
    have bounded_height_and_index_main_implication : P ^ 2 * (-(u k / u l * weight_support_and_adic_conditions)) ^ 7 / u k =
        -((u k / u l) ^ 6 * (P ^ 2 * weight_support_and_adic_conditions ^ 7 / u l)) := by
      field_simp
    rw [bounded_rational_projection_from_linear_map, bounded_height_and_index_main_implication, Valuation.map_neg, map_mul, map_pow]
  have hQ : S.w d (P ^ 2 * weight_support_and_adic_conditions ^ 7 / u l) ≠ 0 :=
    (S.w d).ne_zero_iff.mpr (div_ne_zero (mul_ne_zero (pow_ne_zero _ hP0) (pow_ne_zero _ filtration_ne_zero))
      (hu l))
  have hrd : S.w d (u k / u l) ≠ 0 := (S.w d).ne_zero_iff.mpr hr0
  rw [ratio_bilinear_derivation_difference, multiplicative_valuation_permutation_invariance_3_5 (pow_ne_zero _ hrd) hQ, valuation_pow_valuation_permutation_invariance_3 hrd, dvr_valuation_sSup_characterization] at h_reduction_val
  push_cast at h_reduction_val
  linarith

theorem no_strictly_smaller_valuation_in_I {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : setup_data u S q0 q I) (hM : choice_hypothesis_bundle u S q0 I)
    (C : Choice u S q0 I)
    (aeval_homogeneous_scaling_span_integrality_transcendence : ∀ σ : Perm (Fin 4),
      S.base_valuation (weight_function_sum_of_ratios D (u ∘ σ)) ^ 28 * S.base_valuation (∏ i, u i) ^ 4 < composite_valuation_bound_valuation_permutation_invariance_3 D S.base_valuation u)
    {m : Fin 4} (hm : m ∈ I) (hmN : S.base_valuation (u m) < norm_sup S.base_valuation u) : False := by
  have hs := hS.2.1
  have hu := hs.ne
  obtain ⟨hz, hB, -, -, -, -⟩ := hM
  obtain ⟨e, he, hep, a, hna⟩ := exists_nonzero_val_element S hs
  set σ := C.σ m with hσ
  have h0 : σ 0 = m := C.fix m
  have hE : solution_form D S.base_valuation S.δ0 q0 (u ∘ σ) (C.E m) := C.solution_form_all m
  have norm_sq_eq_x := (hB σ (C.E m) hE).1 (by rw [h0]; exact hm)
  set P := ∏ i, u i with h_p_def
  have h_stabilizer_comap : ∀ τ : Perm (Fin 4), ∏ i, (u ∘ τ) i = P := fun τ => Equiv.prod_comp τ u
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hu i
  have h_matrix_eq := power_bound D S.base_valuation S.δ0 u hz
  have h_rank_sum_ne_zero_2 : total_rank_sum D S.base_valuation S.δ0 u ≠ 0 := by
    intro h0
    rw [h0, le_zero_iff, hep, ← map_pow, (S.base_valuation).zero_iff] at h_matrix_eq
    exact he (pow_eq_zero_iff (by norm_num) |>.mp h_matrix_eq)
  rcases hE with ⟨box_extension_bound, -⟩ | ⟨-, ⟨h_det_norm_lower_bound, -⟩ | ⟨-, h2, h3, q_exists⟩⟩
  · exact nonvanishing_perm_invariant D S.base_valuation u hz σ box_extension_bound
  · rw [Function.comp_apply, h0, max_valuation_permutation_invariance] at h_det_norm_lower_bound
    exact absurd h_det_norm_lower_bound (ne_of_lt hmN)
  simp only [Function.comp_apply, max_valuation_permutation_invariance, h0] at h2 h3 q_exists
  have padic_dense_result : σ 1 ≠ m := fun h => absurd (σ.injective (h.trans h0.symm)) (by decide)
  have h1 : S.base_valuation (u (σ 1)) = norm_sup S.base_valuation u := unique_max_valuation_element hS m (σ 1) (Ne.symm padic_dense_result) hmN
  set σ' : Perm (Fin 4) := σ * swap 0 2 with hσ'
  have etale_composed_etale : u ∘ ⇑σ' = u ∘ σ ∘ swap 0 2 := by
    rw [hσ', Perm.coe_mul]
  have k_nonneg : σ' 0 = σ 2 := by
    rw [hσ', Perm.mul_apply, swap_apply_left]
  set E' := specific_cross_term D S.δ0 q0 (u ∘ ⇑σ') / u (σ 2) with h_k_exists
  have is' : solution_form D S.base_valuation S.δ0 q0 (u ∘ ⇑σ') E' := Or.inr ⟨nonvanishing_perm_subtuple D S.base_valuation u hz σ',
    Or.inl ⟨by rw [Function.comp_apply, k_nonneg, max_valuation_permutation_invariance, h2], by rw [h_k_exists, Function.comp_apply, k_nonneg]⟩⟩
  have h_has_fderiv : valuation_lt_r S.base_valuation (u ∘ ⇑σ') E' ≤ total_rank_sum D S.base_valuation S.δ0 u := by
    by_cases hI' : σ' 0 ∈ I
    · exact le_of_eq ((hB σ' E' is').1 hI')
    · exact le_of_lt ((hB σ' E' is').2 hI')
  rw [valuation_lt_r, h_stabilizer_comap, Function.comp_apply, k_nonneg] at h_has_fderiv
  rw [valuation_lt_r, h_stabilizer_comap, Function.comp_apply, h0] at norm_sq_eq_x
  set c := S.base_valuation (P ^ 2 / u m) with hc
  have hΦ : ∀ x : F, S.base_valuation (P ^ 2 * x ^ 7 / u m) = S.base_valuation x ^ 7 * c := by
    intro x
    rw [hc, ← map_pow, ← map_mul]
    congr 1
    ring
  have hmono : ∀ x y : F, S.base_valuation x ≤ S.base_valuation y → (S.base_valuation x ^ 7 * c) ^ 7 ≤ (S.base_valuation y ^ 7 * c) ^ 7 :=
    fun x y h => pow_le_pow_left' (mul_le_mul' (pow_le_pow_left' h 7) le_rfl) 7
  have hu2 : u (σ 2) ≠ 0 := hu _
  have hum : u m ≠ 0 := hu m
  set T1 := u m / u (σ 2) * E' with analytic_approx
  set iterated_tower_bounds := derivative_ratio_valuation_dichotomy_main D (u (σ 1) / u (σ 3)) * weight_function_sum_of_ratios D (u ∘ σ) / u (σ 2) with iterated_tower_bounds_2
  have h_e_le_t : C.E m = T1 + iterated_tower_bounds := by
    have h_comp_swap : (u ∘ ⇑σ) ∘ ⇑(swap (0 : Fin 4) 2) = u ∘ ⇑σ' := by
      rw [hσ', Perm.coe_mul]
      rfl
    rw [q_exists, analytic_approx, iterated_tower_bounds_2, h_k_exists, h_comp_swap]
    field_simp
  have hr : S.base_valuation (u m / u (σ 2)) < 1 := by
    rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr ((S.base_valuation).ne_zero_iff.mpr (hu _))), h2]
    exact hmN
  have h_component_2 : (S.base_valuation T1 ^ 7 * c) ^ 7 < total_rank_sum D S.base_valuation S.δ0 u := by
    rw [← hΦ]
    have e1 : P ^ 2 * T1 ^ 7 / u m = (u m / u (σ 2)) ^ 6 * (P ^ 2 * E' ^ 7 / u (σ 2)) := by
      rw [analytic_approx]
      field_simp
    rw [e1, map_mul, mul_pow, map_pow, ← pow_mul]
    refine lt_of_le_of_lt (mul_le_mul' le_rfl h_has_fderiv) ?_
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr h_rank_sum_ne_zero_2) (pow_lt_one₀ zero_le hr (by norm_num))
  have rank_sum_bound_2 : (S.base_valuation iterated_tower_bounds ^ 7 * c) ^ 7 < total_rank_sum D S.base_valuation S.δ0 u := by
    rw [← hΦ]
    have hPx : P = u (σ 1) * u (σ 3) * u (σ 2) * u m := by
      rw [← h_stabilizer_comap σ, Fin.prod_univ_four]
      simp only [Function.comp_apply, h0]
      ring
    have hom := valuation_product_deriv_bound D S.base_valuation u hu (σ 1) (σ 3)
    rw [hep, hna] at hom
    have hg := aeval_homogeneous_scaling_span_integrality_transcendence σ
    rw [composite_valuation_bound_valuation_permutation_invariance_3, hep, hna] at hg
    have hb := valuation_product_ratio_bound_valuation_permutation_invariance_3_2 S (o := derivative_ratio_valuation_dichotomy_main D (u (σ 1) / u (σ 3))) (g := weight_function_sum_of_ratios D (u ∘ σ)) hPx
      (hu _) (hu _) (hu _) (hu _) he (hu a) hom hg (by rw [h2, hna])
    refine lt_of_lt_of_le (pow_lt_pow_left₀ hb zero_le (by norm_num)) ?_
    rw [map_pow, ← pow_mul, ← hep]
    exact h_matrix_eq
  have h_sum_elim_comp : (S.base_valuation (C.E m) ^ 7 * c) ^ 7 < total_rank_sum D S.base_valuation S.δ0 u := by
    rw [h_e_le_t]
    rcases le_max_iff.mp ((S.base_valuation).map_add T1 iterated_tower_bounds) with h | h
    · exact lt_of_le_of_lt (hmono _ _ h) h_component_2
    · exact lt_of_le_of_lt (hmono _ _ h) rank_sum_bound_2
  rw [hΦ] at norm_sq_eq_x
  rw [norm_sq_eq_x] at h_sum_elim_comp
  exact lt_irrefl _ h_sum_elim_comp

theorem main_contradiction_valuation_permutation_invariance_3 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : setup_data u S q0 q I)
    (hI : I.Nonempty) (hM : choice_hypothesis_bundle u S q0 I) (C : Choice u S q0 I)
    (hg : S.base_valuation (weight_function_sum_of_ratios D u) ^ 28 * S.base_valuation (∏ i, u i) ^ 4 < composite_valuation_bound_valuation_permutation_invariance_3 D S.base_valuation u ∨ weight_function_sum_of_ratios D u = 0) :
    False := by
  have hu := hS.2.1.ne
  have aeval_homogeneous_scaling_span_integrality_transcendence := perm_valuation_inequality hS hg
  have le : ∀ j, S.base_valuation (u j) ≤ norm_sup S.base_valuation u := fun j =>
    Finset.le_sup (f := fun k => S.base_valuation (u k)) (Finset.mem_univ j)
  by_cases hA : ∃ k ∈ I, S.base_valuation (u k) = norm_sup S.base_valuation u
  · obtain ⟨drop_first_var_aeval, transition_matrix_existence, h_transition⟩ := hA
    have allI : ∀ l, S.base_valuation (u l) = norm_sup S.base_valuation u → l ∈ I := fun l hl => by
      by_cases h : drop_first_var_aeval = l
      · exact h ▸ transition_matrix_existence
      · exact (equal_valuation_ratio_vanishes hS hM aeval_homogeneous_scaling_span_integrality_transcendence transition_matrix_existence h_transition hl h).1
    obtain ⟨i, j, hi, hc⟩ := hS.2.2.2.2.2.2.1
    have hpos : 0 < S.base_valuation (u i) := zero_lt_iff.mpr ((S.base_valuation).ne_zero_iff.mpr (hu i))
    by_cases hji : j = i
    · apply hc 1
      rw [hji, div_self (hu i), map_one, sub_self, map_zero]
      exact zero_lt_one
    by_cases hj : S.base_valuation (u j) = norm_sup S.base_valuation u
    · have hr := (equal_valuation_ratio_vanishes hS hM aeval_homogeneous_scaling_span_integrality_transcendence (allI j hj) hj hi hji).2
      have h1 : S.base_valuation (u j / u i) = 1 := by
        rw [map_div₀, hj, ← hi, div_self hpos.ne']
      have kernel_nonzero_3 : u j / u i ≠ 0 := div_ne_zero (hu j) (hu i)
      have hl : ∀ d, log_cubed_bound (S.w d (u j / u i)) ≤ 0 := fun d => by
        rw [S.size, h1]
        simp [log_cubed_bound]
        rfl
      obtain ⟨c, hc'⟩ := S.regular (u j / u i) fun d =>
        valuation_conditions_imply_le_one ((S.w d).ne_zero_iff.mpr kernel_nonzero_3) (hl d) (hr d)
      exact hc c hc'
    · apply hc 0
      rw [map_zero, sub_zero, map_div₀, div_lt_one₀ hpos, hi]
      exact lt_of_le_of_ne (le j) hj
  · push Not at hA
    obtain ⟨m, hm⟩ := hI
    exact no_strictly_smaller_valuation_in_I hS hM C aeval_homogeneous_scaling_span_integrality_transcendence hm (lt_of_le_of_ne (le m) (hA m hm))

theorem monotone_valuation_permutation_invariance_3_3 {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : log_cubed_bound a ≤ log_cubed_bound b := by
  have hb : b ≠ 0 := fun e => ha (le_antisymm (e ▸ h) zero_le)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [log_cubed_bound, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  have hxy : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := WithZero.coe_le_coe.mp h
  rcases (Prod.Lex.le_iff).mp hxy with h | ⟨h, _⟩
  · exact le_of_lt h
  · exact le_of_eq h

theorem antitone_valuation_permutation_invariance_3 {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) (hl : log_cubed_bound b ≤ log_cubed_bound a) : valuation_int_part b ≤ valuation_int_part a := by
  have hb : b ≠ 0 := fun e => ha (le_antisymm (e ▸ h) zero_le)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  have hxy : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := WithZero.coe_le_coe.mp h
  rcases (Prod.Lex.le_iff).mp hxy with h | ⟨_, h⟩
  · exact absurd h (not_lt.mpr hl)
  · exact neg_le_neg h

theorem additive_valuation_permutation_invariance_3 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : valuation_int_part (a * b) = valuation_int_part a + valuation_int_part b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp only [valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add, neg_add]

theorem finite_support_equality_from_inequality {ι : Type} (f g : ι → ℤ) (m : ℤ) (hf : {d | f d ≠ 0}.Finite)
    (hg : {d | g d ≠ 0}.Finite) (sf : ∑ᶠ d, f d = 0) (sg : ∑ᶠ d, g d = 0)
    (h : ∀ d, f d ≤ m * g d) (d : ι) : f d = m * g d := by
  set s : Finset ι := insert d (hf.toFinset ∪ hg.toFinset) with hs
  rw [finsum_eq_sum_of_support_subset f (s := s) (fun e he => by
    have : f e ≠ 0 := he
    simp [hs, this])] at sf
  rw [finsum_eq_sum_of_support_subset g (s := s) (fun e he => by
    have : g e ≠ 0 := he
    simp [hs, this])] at sg
  have hz : ∑ e ∈ s, (f e - m * g e) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sf, sg]
    simp
  have := (Finset.sum_eq_zero_iff_of_nonpos (fun e _ => sub_nonpos.mpr (h e))).mp hz d
    (Finset.mem_insert_self _ _)
  exact sub_eq_zero.mp this

theorem min_valuation_direction_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (u : Fin 4 → F) (hu : ∀ k, u k ≠ 0) {i : Fin 4}
    (hi : S.base_valuation (u i) = norm_sup S.base_valuation u) (d : S.Dir) : valuation_int_part (norm_sup (S.w d) u) ≤ valuation_int_part (S.w d (u i)) := by
  refine antitone_valuation_permutation_invariance_3 ((S.w d).ne_zero_iff.mpr (hu i))
    (Finset.le_sup (f := fun k => S.w d (u k)) (Finset.mem_univ i)) ?_
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => S.w d (u k))
  have hk' : norm_sup (S.w d) u = S.w d (u k) := hk
  rw [hk', S.size, S.size, hi]
  exact monotone_valuation_permutation_invariance_3_3 (S.base_valuation.ne_zero_iff.mpr (hu k))
    (Finset.le_sup (f := fun k => S.base_valuation (u k)) (Finset.mem_univ k))

theorem exists_direction_valuation_gap {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : setup_data u S q0 q I)
    {x : F} (_hx : x ≠ 0) (m : ℕ) (hm : 0 < m) :
    ∃ d, (m : ℤ) * valuation_int_part (norm_sup (S.w d) u) < valuation_int_part (S.w d x) := by
  have hu : ∀ k, u k ≠ 0 := hS.2.1.ne
  obtain ⟨i, j, hi, hc⟩ := hS.2.2.2.2.2.2.1
  have hpos : 0 < S.base_valuation (u i) := zero_lt_iff.mpr (S.base_valuation.ne_zero_iff.mpr (hu i))
  have hji : S.base_valuation (u j) ≤ norm_sup S.base_valuation u :=
    Finset.le_sup (f := fun k => S.base_valuation (u k)) (Finset.mem_univ j)
  have hle : S.base_valuation (u j / u i) ≤ 1 := by
    rw [map_div₀, div_le_one₀ hpos, hi]
    exact hji
  have hj : S.base_valuation (u j) = norm_sup S.base_valuation u := by
    refine le_antisymm hji ?_
    have h0 := hc 0
    rw [map_zero, sub_zero, map_div₀, div_lt_one₀ hpos, not_lt, hi] at h0
    exact h0
  obtain ⟨d, hd⟩ := derivation_existence_positive S hle hc
  by_contra kernel_nonzero_3
  simp only [not_exists, not_lt] at kernel_nonzero_3
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have key : ∀ k, S.base_valuation (u k) = norm_sup S.base_valuation u → valuation_int_part (S.w d x) = m * valuation_int_part (S.w d (u k)) := fun k hk =>
    finite_support_equality_from_inequality (fun e => valuation_int_part (S.w e x)) (fun e => valuation_int_part (S.w e (u k))) m (S.fin x)
      (S.fin (u k)) (S.sum x) (S.sum (u k))
      (fun e => (kernel_nonzero_3 e).trans (mul_le_mul_of_nonneg_left (min_valuation_direction_bound S u hu hk e) hm'.le)) d
  have hij : valuation_int_part (S.w d (u i)) = valuation_int_part (S.w d (u j)) :=
    mul_left_cancel₀ hm'.ne' ((key i hi).symm.trans (key j hj))
  have hmul := additive_valuation_permutation_invariance_3 ((S.w d).ne_zero_iff.mpr (div_ne_zero (hu j) (hu i)))
    ((S.w d).ne_zero_iff.mpr (hu i))
  rw [← map_mul, div_mul_cancel₀ _ (hu i)] at hmul
  omega

theorem strict_monotone_valuation_permutation_invariance_3 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : log_cubed_bound a < log_cubed_bound b) : a < b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [log_cubed_bound, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
  refine WithZero.coe_lt_coe.mpr ?_
  show Multiplicative.toAdd x < Multiplicative.toAdd y
  exact Prod.Lex.lt_iff.mpr (Or.inl h)

theorem equal_strict_ordering {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (hl : log_cubed_bound a = log_cubed_bound b)
    (h : valuation_int_part b < valuation_int_part a) : a < b :=
  lt_of_not_ge fun hba => (antitone_on_equal_log hb ha hl.symm hba).not_gt h

theorem strict_mono_val_order {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (ho : valuation_int_part a = valuation_int_part b)
    (h : a < b) : log_cubed_bound a < log_cubed_bound b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  have hxy : Multiplicative.toAdd x < Multiplicative.toAdd y := WithZero.coe_lt_coe.mp h
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at ho ⊢
  rcases Prod.Lex.lt_iff.mp hxy with h | ⟨_, h⟩
  · exact h
  · exact absurd ho (ne_of_lt h)

theorem derivation_val_order_strict_mono {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) {x y : F} (h : S.base_valuation x < S.base_valuation y) :
    S.w d x < S.w d y := by
  have hy : y ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact absurd h (not_lt.mpr zero_le)
  by_cases hx : x = 0
  · rw [hx, map_zero]
    exact zero_lt_iff.mpr ((S.w d).ne_zero_iff.mpr hy)
  refine strict_monotone_valuation_permutation_invariance_3 ((S.w d).ne_zero_iff.mpr hx) ((S.w d).ne_zero_iff.mpr hy) ?_
  rw [S.size, S.size]
  exact strict_mono_val_order (S.base_valuation.ne_zero_iff.mpr hx) (S.base_valuation.ne_zero_iff.mpr hy)
    (by rw [S.valuation_int_zero, S.valuation_int_zero]) h

theorem order_of_power {a : Γ} (ha : a ≠ 0) (n : ℕ) : valuation_int_part (a ^ n) = n * valuation_int_part a := by
  induction n with
  | zero =>
    have h := additive_valuation_permutation_invariance_3 (one_ne_zero : (1 : Γ) ≠ 0) one_ne_zero
    rw [one_mul] at h
    simp only [pow_zero, CharP.cast_eq_zero, zero_mul]
    omega
  | succ n ih =>
    rw [pow_succ, additive_valuation_permutation_invariance_3 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem seventh_power_injective {a b : Γ} (h : a ^ 7 = b ^ 7) : a = b :=
  le_antisymm ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h.le)
    ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h.ge)

theorem product_eq_square_implies_eq {x y e : Γ} (hx : x ≤ e) (hy : y ≤ e) (h : x * y = e ^ 2) :
    x = e := by
  by_contra kernel_nonzero_3
  have hlt : x < e := lt_of_le_of_ne hx kernel_nonzero_3
  rcases eq_or_ne y 0 with h0 | h0
  · rw [h0, mul_zero] at h
    have he : e = 0 := (pow_eq_zero_iff (by norm_num)).mp h.symm
    rw [he] at hx kernel_nonzero_3
    exact kernel_nonzero_3 (le_antisymm hx zero_le)
  · have h1 := (mul_lt_mul_of_pos_right hlt (zero_lt_iff.mpr h0)).trans_le (mul_le_mul_right hy e)
    rw [h, sq] at h1
    exact lt_irrefl _ h1

theorem valuation_product_bound_four {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    {i j : Fin 4} (hij : i ≠ j) : w (∏ k, u k) ≤ w (u i) * w (u j) * norm_sup w u ^ 2 := by
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
  rw [← Finset.mul_prod_erase Finset.univ u (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) u hj, map_mul, map_mul, map_prod,
    ← mul_assoc]
  refine mul_le_mul_right ?_ _
  have hc : ((Finset.univ.erase i).erase j).card = 2 := by
    rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp
  rw [← hc]
  exact Finset.prod_le_pow_card _ _ _ fun k _ =>
    Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ k)

theorem fin4_distinct_pair_existence_valuation_permutation_invariance_3 : ∀ k l : Fin 4, k ≠ l →
    ∃ a b, k ≠ a ∧ k ≠ b ∧ l ≠ a ∧ l ≠ b ∧ a ≠ b := by
  decide

theorem fin4_perm_extension_valuation_permutation_invariance_3_3 {k l a b : Fin 4} (h1 : k ≠ l) (h2 : k ≠ a) (h3 : k ≠ b)
    (h4 : l ≠ a) (h5 : l ≠ b) (reduction_coordinate_height_dichotomy : a ≠ b) :
    ∃ σ : Perm (Fin 4), σ 0 = k ∧ σ 1 = l ∧ σ 2 = a ∧ σ 3 = b := by
  have hinj : Function.Injective ![k, l, a, b] := by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp_all [eq_comm]
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj), rfl, rfl, rfl, rfl⟩

theorem nondegeneracy_permutation_invariant {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {w : Valuation F Γ} {u : Fin 4 → F} (hz : ¬ exists_small_pair D w u)
    (ρ : Perm (Fin 4)) : ¬ witt_congruence_pair D w (u ∘ ρ) := by
  intro h
  refine hz (permutation_invariance_valuation_permutation_invariance_3 D w u ρ ⟨0, ?_⟩)
  have e : good_tuple_drop 0 (u ∘ ρ) = u ∘ ρ := by
    funext x
    simp [good_tuple_drop]
  rw [e]
  exact h.1

theorem nonvanishing_under_condition_valuation_permutation_invariance_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (w : Valuation F Γ) {u : Fin 4 → F} (hs : sub_equiv_inductive D u) :
    pair_sup D w u ≠ 0 := by
  obtain ⟨i, j, hij⟩ := hs.coprime_quadruple_derivative_nonzero
  have hN : norm_sup w u ≠ 0 := by
    intro h
    have hle : w (u i) ≤ norm_sup w u := Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ i)
    rw [h] at hle
    exact (w.ne_zero_iff.mpr (hs.ne i)) (le_antisymm hle zero_le)
  have hq : u i / u j ≠ 0 := div_ne_zero (hs.ne i) (hs.ne j)
  have ho : derivative_ratio_valuation_dichotomy_main D (u i / u j) ≠ 0 := div_ne_zero hij hq
  have hp : pp D w u i j ≠ 0 := by
    rw [pp]
    refine div_ne_zero ?_ (pow_ne_zero _ hN)
    exact w.ne_zero_iff.mpr (mul_ne_zero (mul_ne_zero (hs.ne i) (hs.ne j)) (pow_ne_zero _ ho))
  have hle : pp D w u i j ≤ pair_sup D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  intro h
  rw [h] at hle
  exact hp (le_antisymm hle zero_le)

theorem order_equality_on_critical_indices {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : setup_data u S q0 q I)
    (hM : choice_hypothesis_bundle u S q0 I) (C : Choice u S q0 I)
    (hg : ¬ S.base_valuation (weight_function_sum_of_ratios D u) ^ 28 * S.base_valuation (∏ i, u i) ^ 4 < composite_valuation_bound_valuation_permutation_invariance_3 D S.base_valuation u)
    (hsq : S.base_valuation (weight_function_sum_of_ratios D u ^ 2 + ∑ k ∈ Finset.univ.filter (fun k => S.base_valuation (u k) = norm_sup S.base_valuation u),
      u k * C.E k) ^ 14 * S.base_valuation (∏ i, u i) ^ 4 < composite_valuation_bound_valuation_permutation_invariance_3 D S.base_valuation u)
    (d : S.Dir) (hd : 4 * valuation_int_part (norm_sup (S.w d) u) < valuation_int_part (S.w d ((∏ i, u i) * weight_function_sum_of_ratios D u ^ 7))) :
    ∀ k ∈ I, S.base_valuation (u k) = norm_sup S.base_valuation u → valuation_int_part (S.w d (u k)) = valuation_int_part (norm_sup (S.w d) u) := by
  intro k hk transition_bound
  by_contra kernel_nonzero_3
  have hs : sub_equiv_inductive D u := hS.2.1
  have hu : ∀ i, u i ≠ 0 := hs.ne
  obtain ⟨hz, hB, hR, hP, hK, left_kernel_of_one_minus_eps⟩ := hM
  have valuation_bound_submodule_2 : norm_sup S.base_valuation u ≠ 0 := by rw [← transition_bound]; exact S.base_valuation.ne_zero_iff.mpr (hu k)
  have h_intro_14 : 0 < norm_sup S.base_valuation u := zero_lt_iff.mpr valuation_bound_submodule_2
  have he0 : pair_sup D S.base_valuation u ≠ 0 := nonvanishing_under_condition_valuation_permutation_invariance_3 S.base_valuation hs
  have hP0 : (∏ i, u i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hu i
  have h_pair_right : S.base_valuation 2 < 1 := by
    have := S.small
    simpa using this
  have h_matrix_eq : total_rank_sum D S.base_valuation S.δ0 u = pair_sup D S.base_valuation u ^ 14 := by
    rw [total_rank_sum, dite_eq_right hz]
    exact congrArg (· ^ 14) (max_eq_left left_kernel_of_one_minus_eps)
  have h_diag_bound : weight_function_sum_of_ratios D u ≠ 0 := by
    intro h0
    apply hg
    rw [h0, map_zero, zero_pow (by norm_num), zero_mul, composite_valuation_bound_valuation_permutation_invariance_3]
    exact zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ he0) (pow_ne_zero _ valuation_bound_submodule_2))
  have h_g4_le_a : pair_sup D S.base_valuation u * norm_sup S.base_valuation u ^ 4 ≤ S.base_valuation ((∏ i, u i) * weight_function_sum_of_ratios D u ^ 7) := by
    have h := not_lt.mp hg
    rw [composite_valuation_bound_valuation_permutation_invariance_3] at h
    refine (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (4 : ℕ) ≠ 0)).mp ?_
    rw [map_mul, map_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
      mul_comm (S.base_valuation (∏ i, u i) ^ 4)]
    exact h
  have w_analytic_at : S.base_valuation ((∏ i, u i) * weight_function_sum_of_ratios D u ^ 7) ≤ pair_sup D S.base_valuation u * norm_sup S.base_valuation u ^ 4 := by
    by_contra hgt
    rw [not_le] at hgt
    have log_height_bound : ∀ k' ∈ Finset.univ.filter (fun k => S.base_valuation (u k) = norm_sup S.base_valuation u),
        S.base_valuation (u k' * C.E k') < S.base_valuation (weight_function_sum_of_ratios D u ^ 2) := by
      intro k' hk'
      rw [Finset.mem_filter] at hk'
      have norm_sq_eq_x : valuation_lt_r S.base_valuation (u ∘ C.σ k') (C.E k') ≤ total_rank_sum D S.base_valuation S.δ0 u := by
        by_cases h : C.σ k' 0 ∈ I
        · exact ((hB _ _ (C.solution_form_all k')).1 h).le
        · exact ((hB _ _ (C.solution_form_all k')).2 h).le
      simp only [valuation_lt_r, Function.comp_apply, C.fix, Equiv.prod_comp] at norm_sq_eq_x
      rw [h_matrix_eq] at norm_sq_eq_x
      have morphism_evaluation_at_points : S.base_valuation ((∏ i, u i) ^ 2 * C.E k' ^ 7 / u k') ≤ pair_sup D S.base_valuation u ^ 2 := by
        refine (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (7 : ℕ) ≠ 0)).mp ?_
        rw [← pow_mul]
        exact norm_sq_eq_x
      have e1 : (u k' * C.E k') ^ 7 * (∏ i, u i) ^ 2 =
          u k' ^ 8 * ((∏ i, u i) ^ 2 * C.E k' ^ 7 / u k') := by
        field_simp [hu k']
      have e2 : ((∏ i, u i) * weight_function_sum_of_ratios D u ^ 7) ^ 2 = (weight_function_sum_of_ratios D u ^ 2) ^ 7 * (∏ i, u i) ^ 2 := by ring
      have h1 : S.base_valuation ((u k' * C.E k') ^ 7 * (∏ i, u i) ^ 2) <
          S.base_valuation ((weight_function_sum_of_ratios D u ^ 2) ^ 7 * (∏ i, u i) ^ 2) := by
        rw [e1, ← e2, map_mul, map_pow S.base_valuation (u k') 8, map_pow S.base_valuation _ 2, hk'.2]
        calc norm_sup S.base_valuation u ^ 8 * S.base_valuation ((∏ i, u i) ^ 2 * C.E k' ^ 7 / u k')
            ≤ norm_sup S.base_valuation u ^ 8 * pair_sup D S.base_valuation u ^ 2 := mul_le_mul_right morphism_evaluation_at_points _
          _ = (pair_sup D S.base_valuation u * norm_sup S.base_valuation u ^ 4) ^ 2 := by
            rw [mul_pow, ← pow_mul]
            exact mul_comm _ _
          _ < _ := pow_lt_pow_left₀ hgt zero_le (by norm_num)
      rw [map_mul, map_mul] at h1
      have h2 := lt_of_mul_lt_mul_right' h1
      rw [map_pow S.base_valuation (u k' * C.E k') 7, map_pow S.base_valuation (weight_function_sum_of_ratios D u ^ 2) 7] at h2
      exact (pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h2
    have hsum := S.base_valuation.map_sum_lt (S.base_valuation.ne_zero_iff.mpr (pow_ne_zero 2 h_diag_bound)) log_height_bound
    have bound_add_diophantine_approximation_bounds_7 := S.base_valuation.map_add_eq_of_lt_left hsum
    rw [bound_add_diophantine_approximation_bounds_7, map_pow S.base_valuation (weight_function_sum_of_ratios D u) 2, ← pow_mul] at hsq
    exact hg hsq
  have hom : ∀ i j, S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ≤ S.base_valuation (weight_function_sum_of_ratios D u) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [div_self (hu i)]
      simp [derivative_ratio_valuation_dichotomy_main]
    by_contra hlt
    rw [not_le] at hlt
    have hpp : pp D S.base_valuation u i j ≤ pair_sup D S.base_valuation u :=
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.base_valuation u c.1 c.2) (Finset.mem_univ (i, j))
    rw [pp, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 2 valuation_bound_submodule_2))] at hpp
    have h_subset_span := valuation_product_bound_four S.base_valuation u hij
    have hc : S.base_valuation (u i) * S.base_valuation (u j) * norm_sup S.base_valuation u ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (S.base_valuation.ne_zero_iff.mpr (hu i)) (S.base_valuation.ne_zero_iff.mpr (hu j)))
        (pow_ne_zero 2 valuation_bound_submodule_2)
    have key : S.base_valuation (u i) * S.base_valuation (u j) * norm_sup S.base_valuation u ^ 2 * S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ^ 7 <
        S.base_valuation (u i) * S.base_valuation (u j) * norm_sup S.base_valuation u ^ 2 * S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ^ 7 := by
      calc _ = S.base_valuation (u i * u j * derivative_ratio_valuation_dichotomy_main D (u i / u j) ^ 7) * norm_sup S.base_valuation u ^ 2 := by
              rw [map_mul, map_mul, map_pow]
              ac_rfl
        _ ≤ pair_sup D S.base_valuation u * norm_sup S.base_valuation u ^ 2 * norm_sup S.base_valuation u ^ 2 := mul_le_mul_left hpp _
        _ = pair_sup D S.base_valuation u * norm_sup S.base_valuation u ^ 4 := by
              rw [mul_assoc, ← pow_add]
        _ ≤ S.base_valuation ((∏ i, u i) * weight_function_sum_of_ratios D u ^ 7) := h_g4_le_a
        _ = S.base_valuation (∏ i, u i) * S.base_valuation (weight_function_sum_of_ratios D u) ^ 7 := by rw [map_mul, map_pow]
        _ ≤ S.base_valuation (u i) * S.base_valuation (u j) * norm_sup S.base_valuation u ^ 2 * S.base_valuation (weight_function_sum_of_ratios D u) ^ 7 :=
              mul_le_mul_left h_subset_span _
        _ < _ := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt zero_le (by norm_num))
              (zero_lt_iff.mpr hc)
    exact lt_irrefl _ key
  obtain ⟨l, h_log_nonneg_7, h_last_bound⟩ := min_valuation_attained_valuation_permutation_invariance_3 S u hu d
  have hlt : valuation_int_part (S.w d (u l)) < valuation_int_part (S.w d (u k)) := by
    rw [← h_log_nonneg_7]
    exact lt_of_le_of_ne (min_valuation_direction_bound S u hu transition_bound d) (Ne.symm kernel_nonzero_3)
  have exists_compatible_beta : k ≠ l := by
    rintro rfl
    exact lt_irrefl _ hlt
  obtain ⟨a, b, hka, diophantine_approximation_property_holds_integral_extension_auto, hla, hlb, hab, h_b_le_n⟩ : ∃ a b, k ≠ a ∧ k ≠ b ∧ l ≠ a ∧ l ≠ b ∧
      a ≠ b ∧ S.base_valuation (u b) = norm_sup S.base_valuation u := by
    obtain ⟨a', b', h1, h2, h3, h4, h5⟩ := fin4_distinct_pair_existence_valuation_permutation_invariance_3 k l exists_compatible_beta
    by_cases h : S.base_valuation (u a') = norm_sup S.base_valuation u
    · exact ⟨b', a', h2, h1, h4, h3, Ne.symm h5, h⟩
    · exact ⟨a', b', h1, h2, h3, h4, h5, unique_max_valuation_element hS a' b' h5
        (lt_of_le_of_ne (Finset.le_sup (f := fun k => S.base_valuation (u k)) (Finset.mem_univ a')) h)⟩
  obtain ⟨σ, h0, h1, h2, h3⟩ := fin4_perm_extension_valuation_permutation_invariance_3_3 exists_compatible_beta hka diophantine_approximation_property_holds_integral_extension_auto hla hlb hab
  obtain ⟨τ, hτ⟩ : ∃ τ : Perm (Fin 4), τ = σ * swap (0 : Fin 4) 1 := ⟨_, rfl⟩
  have h_upper_unipotent_apply : τ 0 = l := by rw [hτ, Perm.mul_apply, swap_apply_left, h1]
  have hA : solution_form D S.base_valuation S.δ0 q0 (u ∘ σ) (specific_cross_term D S.δ0 q0 (u ∘ σ) / u k) := by
    refine Or.inr ⟨fun i => nondegeneracy_permutation_invariant hz (σ * swap 1 i.succ), Or.inl ⟨?_, ?_⟩⟩
    · rw [Function.comp_apply, h0, max_valuation_permutation_invariance]
      exact transition_bound
    · rw [Function.comp_apply, h0]
  have hB' : solution_form D S.base_valuation S.δ0 q0 (u ∘ ⇑τ)
      (specific_cross_term D S.δ0 q0 (u ∘ ⇑τ) / u l) := by
    refine Or.inr ⟨fun i => nondegeneracy_permutation_invariant hz (τ * swap 1 i.succ),
      Or.inl ⟨?_, ?_⟩⟩
    · rw [Function.comp_apply, h_upper_unipotent_apply, max_valuation_permutation_invariance]
      exact h_last_bound.symm
    · rw [Function.comp_apply, h_upper_unipotent_apply]
  have h_scalar_mul_bound := (hB σ _ hA).1 (by rw [h0]; exact hk)
  simp only [valuation_lt_r, Function.comp_apply, h0, Equiv.prod_comp] at h_scalar_mul_bound
  rw [h_matrix_eq] at h_scalar_mul_bound
  have jac_det_field : S.base_valuation ((∏ i, u i) ^ 2 * (specific_cross_term D S.δ0 q0 (u ∘ σ) / u k) ^ 7 / u k) =
      pair_sup D S.base_valuation u ^ 2 := by
    refine seventh_power_injective ?_
    rw [h_scalar_mul_bound, ← pow_mul]
  have valuation_int_part_zero_4 : valuation_int_part (S.w d ((∏ i, u i) ^ 2 * (specific_cross_term D S.δ0 q0 (u ∘ σ) / u k) ^ 7 / u k)) = 0 := by
    have := (hR σ _ hA (by rw [h0]; exact hk)).1 d
    simpa only [h0] using this
  have h_strict_bound : valuation_lt_r S.base_valuation (u ∘ ⇑τ) (specific_cross_term D S.δ0 q0 (u ∘ ⇑τ) / u l) ≤
      total_rank_sum D S.base_valuation S.δ0 u := by
    by_cases h : τ 0 ∈ I
    · exact ((hB _ _ hB').1 h).le
    · exact ((hB _ _ hB').2 h).le
  simp only [valuation_lt_r, Function.comp_apply, h_upper_unipotent_apply, Equiv.prod_comp] at h_strict_bound
  rw [h_matrix_eq] at h_strict_bound
  have hZ2 : S.base_valuation ((∏ i, u i) ^ 2 * (specific_cross_term D S.δ0 q0 (u ∘ ⇑τ) / u l) ^ 7 / u l) ≤
      pair_sup D S.base_valuation u ^ 2 := by
    refine (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (7 : ℕ) ≠ 0)).mp ?_
    rw [← pow_mul]
    exact h_strict_bound
  have delta_index_eq : S.base_valuation ((∏ i, u i) ^ 2 * (specific_cross_term D S.δ0 q0 (u ∘ ⇑τ) / u l) ^ 7 / u l) =
      pair_sup D S.base_valuation u ^ 2 → l ∈ I := by
    intro heq
    by_contra h_reversed_linear_poly
    have := (hB _ _ hB').2 (by rw [h_upper_unipotent_apply]; exact h_reversed_linear_poly)
    simp only [valuation_lt_r, Function.comp_apply, h_upper_unipotent_apply, Equiv.prod_comp] at this
    rw [heq, h_matrix_eq, ← pow_mul] at this
    exact lt_irrefl _ this
  have l_in_i : l ∈ I →
      valuation_int_part (S.w d ((∏ i, u i) ^ 2 * (specific_cross_term D S.δ0 q0 (u ∘ ⇑τ) / u l) ^ 7 / u l)) = 0 := by
    intro h_reversed_linear_poly
    have := (hR _ _ hB' (by rw [h_upper_unipotent_apply]; exact h_reversed_linear_poly)).1 d
    simpa only [h_upper_unipotent_apply] using this
  have sigma_im_bound := hK σ (by rw [h0]; exact transition_bound) (by rw [h1]; exact h_last_bound.symm) (by rw [h3]; exact h_b_le_n)
  have eB : specific_cross_term D S.δ0 q0 (u ∘ ⇑σ ∘ ⇑(swap (0 : Fin 4) 1)) =
      specific_cross_term D S.δ0 q0 (u ∘ ⇑τ) := by rw [hτ]; rfl
  rw [h0, h1, h2, h3, h_matrix_eq, eB] at sigma_im_bound
  have pow_le_t := hu k
  have hul := hu l
  have hua := hu a
  have select_local_pick_structure := hu b
  set P := ∏ i, u i with h_p_def
  set f1 := specific_cross_term D S.δ0 q0 (u ∘ σ) with hf1
  set f2 := specific_cross_term D S.δ0 q0 (u ∘ ⇑τ) with hf2
  set γ := weight_function_sum_of_ratios D u with h_gcd_def
  set witness_x := weight_function_sum_of_ratios D (u ∘ σ) with indicator_def
  set O := derivative_ratio_valuation_dichotomy_main D (u a / u b) with h_def_open_set
  have h_max_bound_4 : S.base_valuation (P ^ 2 * (f1 / u k + u k * f2 / u l ^ 2 - O * witness_x / u l) ^ 7 / u k) ≤
      S.base_valuation 2 ^ 7 * pair_sup D S.base_valuation u ^ 2 := by
    refine (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (7 : ℕ) ≠ 0)).mp ?_
    rw [mul_pow, ← pow_mul, ← pow_mul]
    exact sigma_im_bound
  have h_x_upper_bound : S.base_valuation (P ^ 2 * (f1 / u k + u k * f2 / u l ^ 2 - O * witness_x / u l) ^ 7 / u k) <
      S.base_valuation (P ^ 2 * (f1 / u k) ^ 7 / u k) := by
    rw [jac_det_field]
    exact h_max_bound_4.trans_lt (mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero 2 he0))
      (pow_lt_one₀ zero_le h_pair_right (by norm_num)))
  simp only [mul_div_right_comm _ _ (u k)] at h_x_upper_bound
  rw [map_mul, map_mul] at h_x_upper_bound
  have hX := lt_of_mul_lt_mul_left' h_x_upper_bound
  rw [map_pow S.base_valuation _ 7, map_pow S.base_valuation _ 7] at hX
  replace hX := (pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)).mp hX
  have log_height_nonneg_2 : S.base_valuation (u l * (f1 / u k + u k * f2 / u l ^ 2 - O * witness_x / u l)) <
      S.base_valuation (u l * (f1 / u k)) := by
    rw [map_mul, map_mul]
    exact mul_lt_mul_of_pos_left hX (zero_lt_iff.mpr (S.base_valuation.ne_zero_iff.mpr hul))
  have h_diff_at_2 := derivation_val_order_strict_mono S d log_height_nonneg_2
  have eT : u l * (f1 / u k) = u l * (f1 / u k + u k * f2 / u l ^ 2 - O * witness_x / u l) +
      -(u k * (f2 / u l)) + O * witness_x := by
    field_simp
    ring
  have log_sum_eq : derivative_ratio_valuation_dichotomy_main D (u k) + derivative_ratio_valuation_dichotomy_main D (u l) + derivative_ratio_valuation_dichotomy_main D (u a) + derivative_ratio_valuation_dichotomy_main D (u b) =
      derivative_ratio_valuation_dichotomy_main D (u 0) + derivative_ratio_valuation_dichotomy_main D (u 1) + derivative_ratio_valuation_dichotomy_main D (u 2) + derivative_ratio_valuation_dichotomy_main D (u 3) := by
    have := Equiv.sum_comp σ (fun i => derivative_ratio_valuation_dichotomy_main D (u i))
    rw [Fin.sum_univ_four, Fin.sum_univ_four, h0, h1, h2, h3] at this
    exact this
  have hγs : witness_x - γ = 2 * (derivative_ratio_valuation_dichotomy_main D (u k / u 0) + derivative_ratio_valuation_dichotomy_main D (u a / u 2)) := by
    rw [indicator_def, h_gcd_def]
    simp only [weight_function_sum_of_ratios, Function.comp_apply, h0, h1, h2, h3]
    rw [quotient_rule_valuation_permutation_invariance_3_2 D pow_le_t hul, quotient_rule_valuation_permutation_invariance_3_2 D hua select_local_pick_structure,
      quotient_rule_valuation_permutation_invariance_3_2 D (hu 0) (hu 1), quotient_rule_valuation_permutation_invariance_3_2 D (hu 2) (hu 3),
      quotient_rule_valuation_permutation_invariance_3_2 D pow_le_t (hu 0), quotient_rule_valuation_permutation_invariance_3_2 D hua (hu 2)]
    linear_combination (-1 : F) * log_sum_eq
  have ih_component : S.w d witness_x = S.w d γ := by
    have k_nonneg : S.base_valuation (witness_x - γ) < S.base_valuation γ := by
      rw [hγs, map_mul]
      calc S.base_valuation 2 * S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u k / u 0) + derivative_ratio_valuation_dichotomy_main D (u a / u 2)) ≤ S.base_valuation 2 * S.base_valuation γ :=
            mul_le_mul_right (S.base_valuation.map_add_le (hom k 0) (hom a 2)) _
        _ < S.base_valuation γ := mul_lt_of_lt_one_left (zero_lt_iff.mpr (S.base_valuation.ne_zero_iff.mpr h_diag_bound)) h_pair_right
    exact (S.w d).map_eq_of_sub_lt (derivation_val_order_strict_mono S d k_nonneg)
  have h_product_eq : P = u k * u l * u a * u b := by
    rw [h_p_def, ← Equiv.prod_comp σ u, Fin.prod_univ_four, h0, h1, h2, h3]
  have h_index_one_identity : (u l * (f1 / u k)) ^ 7 * (P ^ 2 / (u k * u l ^ 7)) =
      P ^ 2 * (f1 / u k) ^ 7 / u k := by
    field_simp
  have h_index_eq : (u k * (f2 / u l)) ^ 7 * (P ^ 2 / (u k * u l ^ 7)) =
      (u k / u l) ^ 6 * (P ^ 2 * (f2 / u l) ^ 7 / u l) := by
    field_simp
  have h_counting_eq_2 : (O * γ) ^ 7 * (P ^ 2 / (u k * u l ^ 7)) =
      u a * u b * O ^ 7 / u l ^ 2 * (P * γ ^ 7 / u l ^ 4) := by
    rw [h_product_eq]
    field_simp
  have hZne : P ^ 2 * (f1 / u k) ^ 7 / u k ≠ 0 := by
    intro k_nonneg
    rw [k_nonneg, map_zero] at jac_det_field
    exact pow_ne_zero 2 he0 jac_det_field.symm
  have zmod_two_2 : S.base_valuation (P * γ ^ 7 / u l ^ 4) ≤ pair_sup D S.base_valuation u := by
    rw [map_div₀, map_pow, ← h_last_bound, div_le_iff₀ (pow_pos h_intro_14 4)]
    exact w_analytic_at
  have h_kronecker_zero_2 : S.base_valuation (u a * u b * O ^ 7 / u l ^ 2) = pp D S.base_valuation u a b := by
    rw [pp, h_last_bound, map_div₀, map_pow S.base_valuation (u l) 2]
  have h_diag_zero : S.w d (u a * u b * O ^ 7 / u l ^ 2) = pp D (S.w d) u a b := by
    rw [pp, h_log_nonneg_7, map_div₀, map_pow (S.w d) (u l) 2]
  have h_pp_le_range : pp D S.base_valuation u a b ≤ pair_sup D S.base_valuation u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.base_valuation u c.1 c.2) (Finset.mem_univ (a, b))
  have h_log_height_nonneg_2 : S.base_valuation (u a * u b * O ^ 7 / u l ^ 2 * (P * γ ^ 7 / u l ^ 4)) ≤ pair_sup D S.base_valuation u ^ 2 := by
    rw [map_mul, h_kronecker_zero_2, sq]
    exact mul_le_mul' h_pp_le_range zmod_two_2
  have hQ : S.w d (u a * u b * O ^ 7 / u l ^ 2 * (P * γ ^ 7 / u l ^ 4)) <
      S.w d (P ^ 2 * (f1 / u k) ^ 7 / u k) := by
    rcases lt_or_eq_of_le h_log_height_nonneg_2 with hlt' | heq
    · rw [← jac_det_field] at hlt'
      exact derivation_val_order_strict_mono S d hlt'
    · have h_q_ne_bot : u a * u b * O ^ 7 / u l ^ 2 * (P * γ ^ 7 / u l ^ 4) ≠ 0 := by
        intro k_nonneg
        rw [k_nonneg, map_zero] at heq
        exact pow_ne_zero 2 he0 heq.symm
      obtain ⟨h_left_ne_zero, h_mul_ne_zero_4⟩ := mul_ne_zero_iff.mp h_q_ne_bot
      have h_pp_eq_range : pp D S.base_valuation u a b = pair_sup D S.base_valuation u := by
        rw [map_mul, h_kronecker_zero_2] at heq
        exact product_eq_square_implies_eq h_pp_le_range zmod_two_2 heq
      have hpd := hP a b h_pp_eq_range d
      have h_deg_le : P * γ ^ 7 ≠ 0 := mul_ne_zero hP0 (pow_ne_zero 7 h_diag_bound)
      have valuation_int_part_eq_2 : valuation_int_part (S.w d (P * γ ^ 7 / u l ^ 4)) =
          valuation_int_part (S.w d (P * γ ^ 7)) - 4 * valuation_int_part (S.w d (u l)) := by
        rw [map_div₀, quotient_rule_valuation_permutation_invariance_3_3 ((S.w d).ne_zero_iff.mpr h_deg_le)
          ((S.w d).ne_zero_iff.mpr (pow_ne_zero 4 hul)), map_pow,
          order_of_power ((S.w d).ne_zero_iff.mpr hul)]
        omega
      have h_val_pos_2 : 0 < valuation_int_part (S.w d (u a * u b * O ^ 7 / u l ^ 2 * (P * γ ^ 7 / u l ^ 4))) := by
        rw [map_mul, additive_valuation_permutation_invariance_3 ((S.w d).ne_zero_iff.mpr h_left_ne_zero)
          ((S.w d).ne_zero_iff.mpr h_mul_ne_zero_4), h_diag_zero, valuation_int_part_eq_2]
        rw [h_log_nonneg_7] at hd
        omega
      refine equal_strict_ordering ((S.w d).ne_zero_iff.mpr h_q_ne_bot)
        ((S.w d).ne_zero_iff.mpr hZne) ?_ (by rw [valuation_int_part_zero_4]; exact h_val_pos_2)
      rw [S.size, S.size, heq, jac_det_field]
  have implies_chain_step : S.w d (O * witness_x) < S.w d (u l * (f1 / u k)) := by
    have h7 : S.w d (O * witness_x) ^ 7 * S.w d (P ^ 2 / (u k * u l ^ 7)) <
        S.w d (u l * (f1 / u k)) ^ 7 * S.w d (P ^ 2 / (u k * u l ^ 7)) := by
      have ratio_bilinear_derivation_difference : S.w d (O * witness_x) = S.w d (O * γ) := by rw [map_mul, map_mul, ih_component]
      rw [ratio_bilinear_derivation_difference, ← map_pow, ← map_pow, ← map_mul, ← map_mul, h_counting_eq_2, h_index_one_identity]
      exact hQ
    exact (pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)).mp (lt_of_mul_lt_mul_right' h7)
  have iterated_tower_bounds_2 : S.w d (u l * (f1 / u k)) ≤ S.w d (u k * (f2 / u l)) := by
    by_contra hc
    rw [not_le] at hc
    have h3 := (S.w d).map_add_lt ((S.w d).map_add_lt h_diff_at_2
      (by rw [Valuation.map_neg]; exact hc)) implies_chain_step
    rw [← eT] at h3
    exact lt_irrefl _ h3
  have zero_le_w_mul_d : S.w d (P ^ 2 * (f1 / u k) ^ 7 / u k) ≤
      S.w d ((u k / u l) ^ 6 * (P ^ 2 * (f2 / u l) ^ 7 / u l)) := by
    rw [← h_index_one_identity, ← h_index_eq, map_mul, map_mul, map_pow, map_pow]
    exact mul_le_mul_left (pow_le_pow_left₀ zero_le iterated_tower_bounds_2 7) _
  have h_w_nonneg : S.base_valuation ((u k / u l) ^ 6 * (P ^ 2 * (f2 / u l) ^ 7 / u l)) =
      S.base_valuation (P ^ 2 * (f2 / u l) ^ 7 / u l) := by
    rw [map_mul, map_pow S.base_valuation (u k / u l) 6, map_div₀ S.base_valuation (u k) (u l), transition_bound, ← h_last_bound,
      div_self valuation_bound_submodule_2, one_pow, one_mul]
  have h_kronecker_bound_3 : S.base_valuation ((u k / u l) ^ 6 * (P ^ 2 * (f2 / u l) ^ 7 / u l)) ≤ pair_sup D S.base_valuation u ^ 2 := by
    rw [h_w_nonneg]
    exact hZ2
  rcases lt_or_eq_of_le h_kronecker_bound_3 with hlt' | heq
  · rw [← jac_det_field] at hlt'
    exact absurd zero_le_w_mul_d (not_le.mpr (derivation_val_order_strict_mono S d hlt'))
  · have h_sum_eq_4 : S.base_valuation (P ^ 2 * (f2 / u l) ^ 7 / u l) = pair_sup D S.base_valuation u ^ 2 := by
      rw [← h_w_nonneg]
      exact heq
    have h_reversed_linear_poly := delta_index_eq h_sum_eq_4
    have h_nonzero : P ^ 2 * (f2 / u l) ^ 7 / u l ≠ 0 := by
      intro k_nonneg
      rw [k_nonneg, map_zero] at h_sum_eq_4
      exact pow_ne_zero 2 he0 h_sum_eq_4.symm
    have h_ratio_ne_zero : u k / u l ≠ 0 := div_ne_zero pow_le_t hul
    have term_fvtxux : (u k / u l) ^ 6 * (P ^ 2 * (f2 / u l) ^ 7 / u l) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 6 h_ratio_ne_zero) h_nonzero
    have h_valuation_positive_2 : 0 < valuation_int_part (S.w d ((u k / u l) ^ 6 * (P ^ 2 * (f2 / u l) ^ 7 / u l))) := by
      rw [map_mul, additive_valuation_permutation_invariance_3 ((S.w d).ne_zero_iff.mpr (pow_ne_zero 6 h_ratio_ne_zero))
        ((S.w d).ne_zero_iff.mpr h_nonzero), l_in_i h_reversed_linear_poly, map_pow,
        order_of_power ((S.w d).ne_zero_iff.mpr h_ratio_ne_zero), map_div₀,
        quotient_rule_valuation_permutation_invariance_3_3 ((S.w d).ne_zero_iff.mpr pow_le_t) ((S.w d).ne_zero_iff.mpr hul)]
      omega
    exact absurd zero_le_w_mul_d (not_le.mpr (equal_strict_ordering ((S.w d).ne_zero_iff.mpr term_fvtxux)
      ((S.w d).ne_zero_iff.mpr hZne) (by rw [S.size, S.size, heq, jac_det_field])
      (by rw [valuation_int_part_zero_4]; exact h_valuation_positive_2)))

theorem order_characterizes_lt {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a < b ↔ log_cubed_bound a < log_cubed_bound b ∨ (log_cubed_bound a = log_cubed_bound b ∧ valuation_int_part b < valuation_int_part a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, WithZero.coe_lt_coe,
    neg_lt_neg_iff]
  exact Prod.Lex.lt_iff

theorem order_determines_element {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (hl : log_cubed_bound a = log_cubed_bound b)
    (ho : valuation_int_part a = valuation_int_part b) : a = b := by
  by_contra h
  rcases lt_or_gt_of_ne h with h | h
  · rcases (order_characterizes_lt ha hb).mp h with h | h
    · exact absurd hl (ne_of_lt h)
    · omega
  · rcases (order_characterizes_lt hb ha).mp h with h | h
    · exact absurd hl.symm (ne_of_lt h)
    · omega

theorem multiplicative_valuation_permutation_invariance_3_6 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : log_cubed_bound (a * b) = log_cubed_bound a + log_cubed_bound b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp only [log_cubed_bound, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.fst_add]

theorem order_of_one : log_cubed_bound (1 : Γ) = 0 ∧ valuation_int_part (1 : Γ) = 0 := by
  have e : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [e]
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_one]
  exact ⟨rfl, by simp [ofLex_zero]⟩

theorem quotient_valuation_permutation_invariance_3 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : log_cubed_bound (a / b) = log_cubed_bound a - log_cubed_bound b := by
  have h := multiplicative_valuation_permutation_invariance_3_6 (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ a hb] at h
  linarith

theorem valuation_of_pow {a : Γ} (ha : a ≠ 0) (n : ℕ) : log_cubed_bound (a ^ n) = n * log_cubed_bound a := by
  induction n with
  | zero => simp [order_of_one.1]
  | succ n ih =>
    rw [pow_succ, multiplicative_valuation_permutation_invariance_3_6 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem order_of_pow {a : Γ} (ha : a ≠ 0) (n : ℕ) : valuation_int_part (a ^ n) = n * valuation_int_part a := by
  induction n with
  | zero => simp [order_of_one.2]
  | succ n ih =>
    rw [pow_succ, additive_valuation_permutation_invariance_3 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

def integer_element (m : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex ((0 : ℝ), -m)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem integer_element_properties (m : ℤ) :
    integer_element m ≠ 0 ∧ log_cubed_bound (integer_element m) = 0 ∧ valuation_int_part (integer_element m) = m := by
  refine ⟨WithZero.coe_ne_zero, ?_, ?_⟩ <;>
    simp [integer_element, log_cubed_bound, valuation_int_part]

theorem integer_element_anti_monotone {m m' : ℤ} (h : m < m') : integer_element m' < integer_element m := by
  obtain ⟨a0, a1, a2⟩ := integer_element_properties m
  obtain ⟨index_three, g23_has_valuation_one, product_le_exponential⟩ := integer_element_properties m'
  exact (order_characterizes_lt index_three a0).mpr (Or.inr ⟨by rw [a1, g23_has_valuation_one], by rw [a2, product_le_exponential]; exact h⟩)

theorem integer_element_zero : integer_element 0 = 1 := by
  obtain ⟨a0, a1, a2⟩ := integer_element_properties 0
  exact order_determines_element a0 one_ne_zero (by rw [a1, order_of_one.1])
    (by rw [a2, order_of_one.2])

theorem integer_element_pow (m : ℤ) (n : ℕ) :
    integer_element m ^ n = integer_element (n * m) := by
  obtain ⟨a0, a1, a2⟩ := integer_element_properties m
  obtain ⟨index_three, g23_has_valuation_one, product_le_exponential⟩ := integer_element_properties (n * m)
  exact order_determines_element (pow_ne_zero _ a0) index_three
    (by rw [valuation_of_pow a0, a1, g23_has_valuation_one, mul_zero])
    (by rw [order_of_pow a0, a2, product_le_exponential])

theorem order_bound_by_integer {a : Γ} (ha : a ≠ 0) (hl : log_cubed_bound a = 0) {m : ℤ} (ho : m ≤ valuation_int_part a) :
    a ≤ integer_element m := by
  obtain ⟨index_three, g23_has_valuation_one, product_le_exponential⟩ := integer_element_properties m
  rcases ho.lt_or_eq with h | h
  · exact le_of_lt ((order_characterizes_lt ha index_three).mpr (Or.inr ⟨by rw [hl, g23_has_valuation_one], by rw [product_le_exponential]; exact h⟩))
  · exact le_of_eq (order_determines_element ha index_three (by rw [hl, g23_has_valuation_one]) (by rw [product_le_exponential, h]))

def is_neg_infinitesimal (a : Γ) : Prop := a = 0 ∨ log_cubed_bound a < 0

theorem is_neg_infinitesimal.neg_infinitesimal_lt_integer {a : Γ} (h : is_neg_infinitesimal a) (m : ℤ) :
    a < integer_element m := by
  obtain ⟨index_three, g23_has_valuation_one, -⟩ := integer_element_properties m
  rcases h with h | h
  · rw [h]
    exact zero_lt_iff.mpr index_three
  · by_cases ha : a = 0
    · rw [ha]
      exact zero_lt_iff.mpr index_three
    · exact (order_characterizes_lt ha index_three).mpr (Or.inl (by rw [g23_has_valuation_one]; exact h))

theorem is_neg_infinitesimal.neg_infinitesimal_le {a b : Γ} (h : is_neg_infinitesimal b) (hab : a ≤ b) :
    is_neg_infinitesimal a := by
  by_cases ha : a = 0
  · exact Or.inl ha
  right
  rcases h with h | h
  · exact absurd (le_antisymm (h ▸ hab) zero_le) ha
  · exact lt_of_le_of_lt (monotone_valuation_permutation_invariance_3_3 ha hab) h

theorem is_neg_infinitesimal.neg_infinitesimal_max {a b : Γ} (ha : is_neg_infinitesimal a)
    (hb : is_neg_infinitesimal b) :
    is_neg_infinitesimal (max a b) := by
  rcases le_total a b with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem is_neg_infinitesimal.neg_infinitesimal_lt_one {a : Γ} (h : is_neg_infinitesimal a) : a < 1 := by
  have := h.neg_infinitesimal_lt_integer 0
  rwa [integer_element_zero] at this

theorem is_neg_infinitesimal.neg_infinitesimal_mul {a b : Γ} (ha : is_neg_infinitesimal a) (hb : b ≤ 1) :
    is_neg_infinitesimal (a * b) :=
  ha.neg_infinitesimal_le (mul_le_of_le_one_right' hb)

theorem is_neg_infinitesimal.neg_infinitesimal_pow {a : Γ} (ha : is_neg_infinitesimal a) {n : ℕ}
    (hn : n ≠ 0) :
    is_neg_infinitesimal (a ^ n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [pow_succ]
  exact (ha.neg_infinitesimal_mul (pow_le_one' ha.neg_infinitesimal_lt_one.le k)).neg_infinitesimal_le
    (le_of_eq (mul_comm _ _))

theorem d_of_quotient_is_neg_infinitesimal {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex p K F D) (d : S.Dir) {x y : F} (hy : y ≠ 0)
    (h : S.base_valuation x < S.base_valuation y) : is_neg_infinitesimal (S.w d (x / y)) := by
  by_cases hx : x = 0
  · left
    simp [hx]
  right
  have hxy : x / y ≠ 0 := div_ne_zero hx hy
  rw [S.size]
  have h1 : S.base_valuation (x / y) < 1 := by
    rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr (S.base_valuation.ne_zero_iff.mpr hy))]
    exact h
  rcases (order_characterizes_lt (S.base_valuation.ne_zero_iff.mpr hxy) one_ne_zero).mp h1 with h | h
  · rwa [order_of_one.1] at h
  · rw [S.valuation_int_zero, order_of_one.2] at h
    exact absurd h.2 (lt_irrefl 0)

theorem valuation_of_algebra_map_lt_one_is_nonneg {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex p K F D) (d : S.Dir) (c : K)
    (h : S.w d (algebraMap K F c) < 1) : is_neg_infinitesimal (S.w d (algebraMap K F c)) := by
  by_cases hc : S.w d (algebraMap K F c) = 0
  · exact Or.inl hc
  right
  rcases (order_characterizes_lt hc one_ne_zero).mp h with h | h
  · rwa [order_of_one.1] at h
  · rw [S.const, order_of_one.2] at h
    exact absurd h.2 (lt_irrefl 0)

theorem lt_of_pow7_mul_lt {a b c : Γ} (_hc : c ≠ 0) (h : a ^ 7 * c < b ^ 7 * c) : a < b := by
  have h1 : a ^ 7 < b ^ 7 := by
    by_contra h2
    exact absurd h (not_lt.mpr (mul_le_mul_of_nonneg_right (not_lt.mp h2) zero_le))
  exact lt_of_pow_lt_pow_left₀ 7 zero_le h1

theorem le_of_pow7_mul_le {a b c : Γ} (hc : c ≠ 0) (h : a ^ 7 * c ≤ b ^ 7 * c) : a ≤ b := by
  by_contra h1
  exact absurd h (not_le.mpr (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (not_le.mp h1) zero_le
    (by norm_num)) (zero_lt_iff.mpr hc)))

theorem derivation_valuation_equality_and_nonzero {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : setup_data u S q0 q I) (hM : choice_hypothesis_bundle u S q0 I) :
    total_rank_sum D S.base_valuation S.δ0 u = pair_sup D S.base_valuation u ^ 14 ∧ pair_sup D S.base_valuation u ≠ 0 := by
  have hs : sub_equiv_inductive D u := hS.2.1
  have hsy := hS.1.2.1 K F D u hs S.base_valuation S.δ0 q0 S.small S.alpha_idempotent_on_projection hS.2.2.2.1
  have e : total_rank_sum D S.base_valuation S.δ0 u = pair_sup D S.base_valuation u ^ 14 := by
    rw [total_rank_sum, dif_neg hM.1]
    show max (pair_sup D S.base_valuation u) (sup_swap_valuation D S.base_valuation S.δ0 u) ^ 14 = _
    rw [max_eq_left hM.2.2.2.2.2]
  refine ⟨e, fun h0 => hsy.1 ?_⟩
  rw [e, h0, zero_pow (by norm_num)]

theorem valuation_bound_with_choice_valuation_permutation_invariance_3_3 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : setup_data u S q0 q I) (hM : choice_hypothesis_bundle u S q0 I)
    (C : Choice u S q0 I) (k : Fin 4) :
    (k ∈ I → S.base_valuation ((∏ i, u i) ^ 2 * C.E k ^ 7 / u k) = pair_sup D S.base_valuation u ^ 2) ∧
      (k ∉ I → S.base_valuation ((∏ i, u i) ^ 2 * C.E k ^ 7 / u k) < pair_sup D S.base_valuation u ^ 2) := by
  have hB := hM.2.1 (C.σ k) (C.E k) (C.solution_form_all k)
  have hp : ∏ i, (u ∘ C.σ k) i = ∏ i, u i := Equiv.prod_comp (C.σ k) u
  have e : valuation_lt_r S.base_valuation (u ∘ C.σ k) (C.E k) = S.base_valuation ((∏ i, u i) ^ 2 * C.E k ^ 7 / u k) ^ 7 := by
    rw [valuation_lt_r, hp]
    simp [C.fix k]
  have e2 : pair_sup D S.base_valuation u ^ 14 = (pair_sup D S.base_valuation u ^ 2) ^ 7 := by rw [← pow_mul]
  rw [e, (derivation_valuation_equality_and_nonzero hS hM).1, e2] at hB
  rw [C.fix k] at hB
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp (hB.1 hk)
  · exact lt_of_pow_lt_pow_left₀ 7 zero_le (hB.2 hk)

theorem existence_of_maximal_valuation_element {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : setup_data u S q0 q I) (hM : choice_hypothesis_bundle u S q0 I)
    (C : Choice u S q0 I)
    (hg : ¬ S.base_valuation (weight_function_sum_of_ratios D u) ^ 28 * S.base_valuation (∏ i, u i) ^ 4 < composite_valuation_bound_valuation_permutation_invariance_3 D S.base_valuation u)
    (hsq : S.base_valuation (weight_function_sum_of_ratios D u ^ 2 + ∑ k ∈ Finset.univ.filter (fun k => S.base_valuation (u k) = norm_sup S.base_valuation u),
      u k * C.E k) ^ 14 * S.base_valuation (∏ i, u i) ^ 4 < composite_valuation_bound_valuation_permutation_invariance_3 D S.base_valuation u) :
    ∃ drop_first_var_aeval ∈ I, S.base_valuation (u drop_first_var_aeval) = norm_sup S.base_valuation u ∧
      S.base_valuation (weight_function_sum_of_ratios D u ^ 2) = S.base_valuation (u drop_first_var_aeval * C.E drop_first_var_aeval) ∧
      S.base_valuation (weight_function_sum_of_ratios D u ^ 2 + ∑ k ∈ Finset.univ.filter (fun k => S.base_valuation (u k) = norm_sup S.base_valuation u),
        u k * C.E k) < S.base_valuation (u drop_first_var_aeval * C.E drop_first_var_aeval) ∧
      (∀ k, S.base_valuation (u k) = norm_sup S.base_valuation u → k ∉ I → S.base_valuation (u k * C.E k) < S.base_valuation (u drop_first_var_aeval * C.E drop_first_var_aeval)) ∧
      (∀ k ∈ I, S.base_valuation (u k) = norm_sup S.base_valuation u → S.base_valuation (u k * C.E k) = S.base_valuation (u drop_first_var_aeval * C.E drop_first_var_aeval)) ∧
      S.base_valuation (u drop_first_var_aeval * C.E drop_first_var_aeval) ^ 7 * S.base_valuation (∏ i, u i) ^ 2 = norm_sup S.base_valuation u ^ 8 * pair_sup D S.base_valuation u ^ 2 := by
  have hs : sub_equiv_inductive D u := hS.2.1
  set P := ∏ i, u i with hP
  set N := norm_sup S.base_valuation u with hN
  set e := pair_sup D S.base_valuation u with he
  set L := Finset.univ.filter (fun k => S.base_valuation (u k) = N) with hL
  set err := weight_function_sum_of_ratios D u ^ 2 + ∑ k ∈ L, u k * C.E k with h_sum_bound_2
  have hP0 : S.base_valuation P ≠ 0 := S.base_valuation.ne_zero_iff.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => hs.ne i)
  have hP2 : S.base_valuation P ^ 2 ≠ 0 := pow_ne_zero _ hP0
  have valuation_bound_submodule_2 : N ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (S.base_valuation.ne_zero_iff.mpr (hs.ne 0)))
    (Finset.le_sup (f := fun k => S.base_valuation (u k)) (Finset.mem_univ 0)))
  have h_pos_zero_two : ∀ k, S.base_valuation (u k) = N → S.base_valuation (u k * C.E k) ^ 7 * S.base_valuation P ^ 2 =
      N ^ 8 * S.base_valuation (P ^ 2 * C.E k ^ 7 / u k) := by
    intro k hk
    have e1 : (u k * C.E k) ^ 7 * P ^ 2 = u k ^ 8 * (P ^ 2 * C.E k ^ 7 / u k) := by
      have := hs.ne k
      field_simp
    rw [← map_pow, ← map_pow, ← map_mul, e1, map_mul, map_pow, hk]
  have hX := valuation_bound_with_choice_valuation_permutation_invariance_3_3 hS hM C
  have eval2_homogeneous_scaling_compatible_embedding_lifting : composite_valuation_bound_valuation_permutation_invariance_3 D S.base_valuation u = (N ^ 8 * e ^ 2) ^ 2 := by
    show e ^ 4 * N ^ 16 = (N ^ 8 * e ^ 2) ^ 2
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm]
  have h_sum_bound_6 : S.base_valuation err ^ 7 * S.base_valuation P ^ 2 < N ^ 8 * e ^ 2 := by
    have h := hsq
    rw [eval2_homogeneous_scaling_compatible_embedding_lifting] at h
    have ratio_bilinear_derivation_difference : S.base_valuation err ^ 14 * S.base_valuation P ^ 4 = (S.base_valuation err ^ 7 * S.base_valuation P ^ 2) ^ 2 := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
    rw [ratio_bilinear_derivation_difference] at h
    exact lt_of_pow_lt_pow_left₀ 2 zero_le h
  have h_length_bound_2 : N ^ 8 * e ^ 2 ≤ S.base_valuation (weight_function_sum_of_ratios D u ^ 2) ^ 7 * S.base_valuation P ^ 2 := by
    by_contra h
    apply hg
    rw [eval2_homogeneous_scaling_compatible_embedding_lifting]
    have ratio_bilinear_derivation_difference : S.base_valuation (weight_function_sum_of_ratios D u) ^ 28 * S.base_valuation P ^ 4 = (S.base_valuation (weight_function_sum_of_ratios D u ^ 2) ^ 7 * S.base_valuation P ^ 2) ^ 2 := by
      rw [map_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    rw [ratio_bilinear_derivation_difference]
    exact pow_lt_pow_left₀ (not_le.mp h) zero_le (by norm_num)
  have lead_index_eq : ∀ k ∈ I, S.base_valuation (u k) = N → S.base_valuation (u k * C.E k) ^ 7 * S.base_valuation P ^ 2 = N ^ 8 * e ^ 2 :=
    fun k hk hk' => by rw [h_pos_zero_two k hk', (hX k).1 hk]
  have h_delta_eq_n : ∀ k, S.base_valuation (u k) = N → k ∉ I →
      S.base_valuation (u k * C.E k) ^ 7 * S.base_valuation P ^ 2 < N ^ 8 * e ^ 2 := fun k hk' hk => by
    rw [h_pos_zero_two k hk']
    exact mul_lt_mul_of_pos_left ((hX k).2 hk) (zero_lt_iff.mpr (pow_ne_zero _ valuation_bound_submodule_2))
  have bounded_rational_projection_from_linear_map : weight_function_sum_of_ratios D u ^ 2 = err - ∑ k ∈ L, u k * C.E k := by rw [h_sum_bound_2]; ring
  have hex : ∃ drop_first_var_aeval ∈ I, S.base_valuation (u drop_first_var_aeval) = N := by
    by_contra hno
    push Not at hno
    have hlt : ∀ k ∈ L, S.base_valuation (u k * C.E k) < S.base_valuation (weight_function_sum_of_ratios D u ^ 2) := by
      intro k hk
      have hk' : S.base_valuation (u k) = N := (Finset.mem_filter.mp hk).2
      exact lt_of_pow7_mul_lt hP2 (lt_of_lt_of_le (h_delta_eq_n k hk' fun h => hno k h hk') h_length_bound_2)
    have valuation_product_bound : S.base_valuation err < S.base_valuation (weight_function_sum_of_ratios D u ^ 2) :=
      lt_of_pow7_mul_lt hP2 (lt_of_lt_of_le h_sum_bound_6 h_length_bound_2)
    have hsum : S.base_valuation (∑ k ∈ L, u k * C.E k) < S.base_valuation (weight_function_sum_of_ratios D u ^ 2) :=
      Valuation.map_sum_lt _ (ne_of_gt (lt_of_le_of_lt zero_le valuation_product_bound)) hlt
    have h5 := S.base_valuation.map_sub err (∑ k ∈ L, u k * C.E k)
    rw [← bounded_rational_projection_from_linear_map] at h5
    exact absurd (lt_of_le_of_lt h5 (max_lt valuation_product_bound hsum)) (lt_irrefl _)
  obtain ⟨drop_first_var_aeval, h_transition_matrix, transition_matrix_existence⟩ := hex
  have hA := lead_index_eq drop_first_var_aeval h_transition_matrix transition_matrix_existence
  have hAI : ∀ k ∈ I, S.base_valuation (u k) = N → S.base_valuation (u k * C.E k) = S.base_valuation (u drop_first_var_aeval * C.E drop_first_var_aeval) :=
    fun k hk hk' => le_antisymm (le_of_pow7_mul_le hP2 (by rw [lead_index_eq k hk hk', hA]))
      (le_of_pow7_mul_le hP2 (by rw [lead_index_eq k hk hk', hA]))
  have hAn : ∀ k, S.base_valuation (u k) = N → k ∉ I → S.base_valuation (u k * C.E k) < S.base_valuation (u drop_first_var_aeval * C.E drop_first_var_aeval) :=
    fun k hk' hk => lt_of_pow7_mul_lt hP2 (by rw [hA]; exact h_delta_eq_n k hk' hk)
  have h_delta_lt_3 : S.base_valuation err < S.base_valuation (u drop_first_var_aeval * C.E drop_first_var_aeval) :=
    lt_of_pow7_mul_lt hP2 (by rw [hA]; exact h_sum_bound_6)
  refine ⟨drop_first_var_aeval, h_transition_matrix, transition_matrix_existence, le_antisymm ?_ (le_of_pow7_mul_le hP2 (by rw [hA]; exact h_length_bound_2)),
    h_delta_lt_3, hAn, hAI, hA⟩
  rw [bounded_rational_projection_from_linear_map]
  refine S.base_valuation.map_sub_le h_delta_lt_3.le (Valuation.map_sum_le _ fun k hk => ?_)
  have hk' : S.base_valuation (u k) = N := (Finset.mem_filter.mp hk).2
  by_cases h_in_cone : k ∈ I
  · exact (hAI k h_in_cone hk').le
  · exact (hAn k hk' h_in_cone).le

theorem neg_condition_invariant_under_perm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hz : ¬ exists_small_pair D w u) (ρ : Perm (Fin 4)) :
    ¬ witt_congruence_pair D w (u ∘ ρ) := by
  intro h
  apply hz
  apply permutation_invariance_valuation_permutation_invariance_3 D w u ρ
  refine ⟨0, ?_⟩
  have e : good_tuple_drop 0 (u ∘ ρ) = u ∘ ρ := by
    funext x
    simp [good_tuple_drop]
  rw [e]
  exact h.1

theorem valuation_characterization_under_perm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F) (hz : ¬ exists_small_pair D w u) (ρ : Perm (Fin 4))
    (h0 : w (u (ρ 0)) = norm_sup w u) (E : F) :
    solution_form D w δ q (u ∘ ρ) E ↔ E = specific_cross_term D δ q (u ∘ ρ) / u (ρ 0) := by
  have hN : ∀ i : Fin 3, ¬ witt_congruence_pair D w (good_tuple_drop i (u ∘ ρ)) := fun i =>
    neg_condition_invariant_under_perm D w u hz (ρ * swap 1 i.succ)
  have k_nonneg : w ((u ∘ ρ) 0) = norm_sup w (u ∘ ρ) := by rw [max_valuation_permutation_invariance]; exact h0
  constructor
  · rintro (⟨hn, -⟩ | ⟨-, ⟨-, hE⟩ | ⟨hlt, -⟩⟩)
    · exact absurd hn (neg_condition_invariant_under_perm D w u hz ρ)
    · exact hE
    · exact absurd k_nonneg (ne_of_lt hlt)
  · intro hE
    exact Or.inr ⟨hN, Or.inl ⟨k_nonneg, hE⟩⟩

theorem condition_invariant_under_perm_valuation_permutation_invariance_3 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hs : sub_equiv_inductive D u) (σ : Perm (Fin 4)) : sub_equiv_inductive D (u ∘ σ) := by
  obtain ⟨i, j, hij⟩ := hs.coprime_quadruple_derivative_nonzero
  exact ⟨(Equiv.sum_comp σ u).trans hs.eq, fun i => hs.ne _,
    fun i j h => hs.off _ _ (σ.injective.ne h), σ.symm i, σ.symm j, by simpa using hij⟩

theorem valuation_difference_bound_valuation_permutation_invariance_3 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : setup_data u S q0 q I) (hM : choice_hypothesis_bundle u S q0 I)
    (ρ ρ' : Perm (Fin 4)) (hρ : ρ' 0 = ρ 0) (h0 : S.base_valuation (u (ρ 0)) = norm_sup S.base_valuation u) :
    S.base_valuation ((∏ i, u i) ^ 2 * (specific_cross_term D S.δ0 q0 (u ∘ ρ) / u (ρ 0) -
      specific_cross_term D S.δ0 q0 (u ∘ ρ') / u (ρ 0)) ^ 7 / u (ρ 0)) ^ 7 ≤
      S.base_valuation 2 ^ 49 * total_rank_sum D S.base_valuation S.δ0 u := by
  have hs : sub_equiv_inductive D u := hS.2.1
  have integrality_under_hasse_derivative_property := condition_invariant_under_perm_valuation_permutation_invariance_3 hs ρ
  have h_intro_7 := hS.1.2.2.2.1 K F D (u ∘ ρ) integrality_under_hasse_derivative_property S.base_valuation S.δ0 q0 S.small S.alpha_idempotent_on_projection hS.2.2.2.1
  have hsy := hS.1.2.1 K F D u hs S.base_valuation S.δ0 q0 S.small S.alpha_idempotent_on_projection hS.2.2.2.1
  have hE := (valuation_characterization_under_perm D S.base_valuation S.δ0 q0 u hM.1 ρ h0 _).mpr rfl
  have k_nonneg : S.base_valuation (u (ρ' 0)) = norm_sup S.base_valuation u := by rw [hρ]; exact h0
  have h_k_exists := (valuation_characterization_under_perm D S.base_valuation S.δ0 q0 u hM.1 ρ' k_nonneg _).mpr rfl
  have e : (u ∘ ρ) ∘ ⇑(ρ⁻¹ * ρ') = u ∘ ρ' := by
    funext x
    simp
  have hτ : (ρ⁻¹ * ρ') 0 = 0 := by
    simp [Perm.mul_apply, hρ]
  have h2 := (h_intro_7.2 _ hE).2 (ρ⁻¹ * ρ') _ hτ (by rw [e]; exact h_k_exists)
  rw [hsy.2.1 ρ, hρ] at h2
  have hp : ∏ i, (u ∘ ρ) i = ∏ i, u i := Equiv.prod_comp ρ u
  rw [valuation_lt_r, hp] at h2
  exact h2

theorem exists_perm_with_max_at_position3 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : setup_data u S q0 q I) {k l : Fin 4} (exists_compatible_beta : k ≠ l) :
    ∃ σ : Perm (Fin 4), σ 0 = k ∧ σ 1 = l ∧ S.base_valuation (u (σ 3)) = norm_sup S.base_valuation u := by
  have key : ∀ k l : Fin 4, k ≠ l →
      (swap 0 k * swap 1 (swap 0 k l)) 0 = k ∧ (swap 0 k * swap 1 (swap 0 k l)) 1 = l := by
    decide
  obtain ⟨a0, a1⟩ := key k l exists_compatible_beta
  set σ := swap 0 k * swap 1 (swap 0 k l)
  by_cases h3 : S.base_valuation (u (σ 3)) = norm_sup S.base_valuation u
  · exact ⟨σ, a0, a1, h3⟩
  · have s0 : (swap (2 : Fin 4) 3) 0 = 0 := by decide
    have s1 : (swap (2 : Fin 4) 3) 1 = 1 := by decide
    have index_three : (σ * swap (2 : Fin 4) 3) 0 = k := by rw [Perm.mul_apply, s0]; exact a0
    have g23_has_valuation_one : (σ * swap (2 : Fin 4) 3) 1 = l := by rw [Perm.mul_apply, s1]; exact a1
    refine ⟨σ * swap 2 3, index_three, g23_has_valuation_one, ?_⟩
    have hlt : S.base_valuation (u (σ 3)) < norm_sup S.base_valuation u :=
      lt_of_le_of_ne (Finset.le_sup (f := fun k => S.base_valuation (u k)) (Finset.mem_univ _)) h3
    have := unique_max_valuation_element hS (σ 3) (σ 2) (σ.injective.ne (by decide)) hlt
    simpa using this

theorem derivation_expression_under_perm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (σ : Perm (Fin 4)) :
    weight_function_sum_of_ratios D (u ∘ σ) = weight_function_sum_of_ratios D u + 2 * (derivative_ratio_valuation_dichotomy_main D (u (σ 0) / u 0) + derivative_ratio_valuation_dichotomy_main D (u (σ 2) / u 2)) := by
  have hsum : ∑ m, derivative_ratio_valuation_dichotomy_main D (u (σ m)) = ∑ m, derivative_ratio_valuation_dichotomy_main D (u m) := Equiv.sum_comp σ (fun m => derivative_ratio_valuation_dichotomy_main D (u m))
  rw [Fin.sum_univ_four, Fin.sum_univ_four] at hsum
  simp only [weight_function_sum_of_ratios, Function.comp_apply]
  rw [quotient_rule_valuation_permutation_invariance_3_2 D (hu (σ 0)) (hu (σ 1)), quotient_rule_valuation_permutation_invariance_3_2 D (hu (σ 2)) (hu (σ 3)),
    quotient_rule_valuation_permutation_invariance_3_2 D (hu 0) (hu 1), quotient_rule_valuation_permutation_invariance_3_2 D (hu 2) (hu 3),
    quotient_rule_valuation_permutation_invariance_3_2 D (hu (σ 0)) (hu 0), quotient_rule_valuation_permutation_invariance_3_2 D (hu (σ 2)) (hu 2)]
  linear_combination (-1 : F) * hsum

theorem valuation_product_inequality_under_perm {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : setup_data u S q0 q I) (σ : Perm (Fin 4))
    (h0 : S.base_valuation (u (σ 0)) = norm_sup S.base_valuation u) (h1 : S.base_valuation (u (σ 1)) = norm_sup S.base_valuation u) {a b : Fin 4}
    (hab : a ≠ b) : S.base_valuation (u (σ 2)) * S.base_valuation (u (σ 3)) ≤ S.base_valuation (u a) * S.base_valuation (u b) := by
  have hle : ∀ m, S.base_valuation (u m) ≤ norm_sup S.base_valuation u := fun m =>
    Finset.le_sup (f := fun k => S.base_valuation (u k)) (Finset.mem_univ m)
  have key : ∀ a b : Fin 4, a ≠ b → S.base_valuation (u b) < norm_sup S.base_valuation u →
      S.base_valuation (u (σ 2)) * S.base_valuation (u (σ 3)) ≤ S.base_valuation (u a) * S.base_valuation (u b) := by
    intro a b hab hb
    have ha : S.base_valuation (u a) = norm_sup S.base_valuation u := unique_max_valuation_element hS b a (Ne.symm hab) hb
    obtain ⟨m, rfl⟩ : ∃ m, σ m = b := ⟨σ.symm b, by simp⟩
    have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by fin_cases m <;> simp
    rcases hm with rfl | rfl | rfl | rfl
    · exact absurd h0 (ne_of_lt hb)
    · exact absurd h1 (ne_of_lt hb)
    · have h3 : S.base_valuation (u (σ 3)) = norm_sup S.base_valuation u :=
        unique_max_valuation_element hS (σ 2) (σ 3) (σ.injective.ne (by decide)) hb
      rw [h3, ha, mul_comm]
    · have h2 : S.base_valuation (u (σ 2)) = norm_sup S.base_valuation u :=
        unique_max_valuation_element hS (σ 3) (σ 2) (σ.injective.ne (by decide)) hb
      rw [h2, ha]
  by_cases hb : S.base_valuation (u b) = norm_sup S.base_valuation u
  · by_cases ha : S.base_valuation (u a) = norm_sup S.base_valuation u
    · rw [ha, hb]
      exact mul_le_mul' (hle _) (hle _)
    · have := key b a (Ne.symm hab) (lt_of_le_of_ne (hle a) ha)
      rwa [mul_comm (S.base_valuation (u b))] at this
  · exact key a b hab (lt_of_le_of_ne (hle b) hb)

theorem valuation_product_identity_valuation_permutation_invariance_3 {F : Type} [Field F] (w : Valuation F Γ) {P x y z : F} (hy : y ≠ 0)
    {N : Γ} (h_10 : w y = N) (h_kappa_in_set : w z = N) :
    w (z * x) ^ 7 * w P ^ 2 = N ^ 8 * w (P ^ 2 * x ^ 7 / y) := by
  have e : (z * x) ^ 7 * P ^ 2 = z ^ 7 * y * (P ^ 2 * x ^ 7 / y) := by
    field_simp
  rw [← map_pow, ← map_pow, ← map_mul, e, map_mul, map_mul, map_pow, h_10, h_kappa_in_set, ← pow_succ]

theorem pow7_le_implies_linear_bound {a t e : Γ} (h : a ^ 7 ≤ t ^ 49 * e ^ 14) : a ≤ t ^ 7 * e ^ 2 := by
  have h2 : t ^ 49 * e ^ 14 = (t ^ 7 * e ^ 2) ^ 7 := by rw [mul_pow, ← pow_mul, ← pow_mul]
  rw [h2] at h
  exact le_of_pow_le_pow_left₀ (by norm_num) zero_le h

theorem valuation_sum_bound_valuation_permutation_invariance_3_4 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {c B : Γ}
    (hx : w x ^ 7 * c ≤ B) (hy : w y ^ 7 * c ≤ B) : w (x + y) ^ 7 * c ≤ B := by
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le (w.map_add x y) 7)
    zero_le) ?_
  rcases le_total (w x) (w y) with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem valuation_ratio_product_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : setup_data u S q0 q I) (σ : Perm (Fin 4))
    (h0 : S.base_valuation (u (σ 0)) = norm_sup S.base_valuation u) (h1 : S.base_valuation (u (σ 1)) = norm_sup S.base_valuation u) (a b : Fin 4) :
    S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u (σ 2) / u (σ 3)) * derivative_ratio_valuation_dichotomy_main D (u a / u b)) ^ 7 * S.base_valuation (∏ m, u m) ^ 2 ≤
      norm_sup S.base_valuation u ^ 8 * pair_sup D S.base_valuation u ^ 2 := by
  have hs : sub_equiv_inductive D u := hS.2.1
  have hu := hs.ne
  by_cases hab : a = b
  · subst hab
    rw [div_self (hu a)]
    simp [derivative_ratio_valuation_dichotomy_main]
  set N := norm_sup S.base_valuation u
  set e := pair_sup D S.base_valuation u
  have valuation_bound_submodule_2 : N ≠ 0 := by
    rw [← h0]
    exact S.base_valuation.ne_zero_iff.mpr (hu _)
  have hpp : ∀ i j, S.base_valuation (u i) * S.base_valuation (u j) * S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ^ 7 ≤ e * N ^ 2 := by
    intro i j
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.base_valuation u c.1 c.2)
      (Finset.mem_univ (i, j))
    change pp D S.base_valuation u i j ≤ e at h
    rw [pp, map_mul, map_mul, map_pow, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ valuation_bound_submodule_2))] at h
    exact h
  have hP : S.base_valuation (∏ m, u m) = N * N * (S.base_valuation (u (σ 2)) * S.base_valuation (u (σ 3))) := by
    rw [← Equiv.prod_comp σ u, Fin.prod_univ_four, map_mul, map_mul, map_mul, h0, h1, mul_assoc]
  have hq := valuation_product_inequality_under_perm hS σ h0 h1 hab
  set a1 := S.base_valuation (u (σ 2)) * S.base_valuation (u (σ 3))
  set a2 := S.base_valuation (u a) * S.base_valuation (u b)
  have hA1 : a1 * S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u (σ 2) / u (σ 3))) ^ 7 ≤ e * N ^ 2 := hpp (σ 2) (σ 3)
  have hA2 : a2 * S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u a / u b)) ^ 7 ≤ e * N ^ 2 := hpp a b
  have e1 : S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u (σ 2) / u (σ 3)) * derivative_ratio_valuation_dichotomy_main D (u a / u b)) ^ 7 * S.base_valuation (∏ m, u m) ^ 2 =
      (a1 * S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u (σ 2) / u (σ 3))) ^ 7) * (a1 * S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u a / u b)) ^ 7) *
        (N ^ 2 * N ^ 2) := by
    rw [map_mul, mul_pow, hP]
    simp only [pow_two]
    ac_rfl
  rw [e1]
  calc (a1 * S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u (σ 2) / u (σ 3))) ^ 7) * (a1 * S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u a / u b)) ^ 7) *
        (N ^ 2 * N ^ 2) ≤ (a1 * S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u (σ 2) / u (σ 3))) ^ 7) *
        (a2 * S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u a / u b)) ^ 7) * (N ^ 2 * N ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hq zero_le) zero_le) zero_le
    _ ≤ (e * N ^ 2) * (e * N ^ 2) * (N ^ 2 * N ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul' hA1 hA2) zero_le
    _ = N ^ 8 * e ^ 2 := by
        simp only [pow_succ, pow_zero, one_mul]
        ac_rfl

theorem existence_decomposition_with_choice {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : setup_data u S q0 q I) (hM : choice_hypothesis_bundle u S q0 I)
    (C : Choice u S q0 I) {k l : Fin 4} (exists_compatible_beta : k ≠ l) (hk : S.base_valuation (u k) = norm_sup S.base_valuation u)
    (hl : S.base_valuation (u l) = norm_sup S.base_valuation u) :
    ∃ i j : Fin 4, (∏ m, u m) = u k * u l * u i * u j ∧
      (pp D S.base_valuation u i j = pair_sup D S.base_valuation u → ∀ d, 0 ≤ valuation_int_part (pp D (S.w d) u i j)) ∧
      S.base_valuation (u l * C.E k + u k * C.E l - derivative_ratio_valuation_dichotomy_main D (u i / u j) * weight_function_sum_of_ratios D u) ^ 7 *
        S.base_valuation (∏ m, u m) ^ 2 ≤ S.base_valuation 2 ^ 7 * (norm_sup S.base_valuation u ^ 8 * pair_sup D S.base_valuation u ^ 2) := by
  have hs : sub_equiv_inductive D u := hS.2.1
  have hu := hs.ne
  obtain ⟨σ, h0, h1, h3⟩ := exists_perm_with_max_at_position3 hS exists_compatible_beta
  have hR := (derivation_valuation_equality_and_nonzero hS hM).1
  have k_nonneg : S.base_valuation (u (σ 0)) = norm_sup S.base_valuation u := by rw [h0]; exact hk
  have h_coeff_eq_9 : S.base_valuation (u (σ 1)) = norm_sup S.base_valuation u := by rw [h1]; exact hl
  refine ⟨σ 2, σ 3, ?_, hM.2.2.2.1 _ _, ?_⟩
  · rw [← Equiv.prod_comp σ u, Fin.prod_univ_four, h0, h1]
  set N := norm_sup S.base_valuation u
  set e := pair_sup D S.base_valuation u
  set P := ∏ m, u m
  have desc_factor : C.E k = specific_cross_term D S.δ0 q0 (u ∘ C.σ k) / u k := by
    have := (valuation_characterization_under_perm D S.base_valuation S.δ0 q0 u hM.1 (C.σ k) (by rw [C.fix k]; exact hk)
      _).mp (C.solution_form_all k)
    rwa [C.fix k] at this
  have h_applied : C.E l = specific_cross_term D S.δ0 q0 (u ∘ C.σ l) / u l := by
    have := (valuation_characterization_under_perm D S.base_valuation S.δ0 q0 u hM.1 (C.σ l) (by rw [C.fix l]; exact hl)
      _).mp (C.solution_form_all l)
    rwa [C.fix l] at this
  have ack_monotone_add := valuation_difference_bound_valuation_permutation_invariance_3 hS hM (C.σ k) σ (by rw [h0, C.fix k])
    (by rw [C.fix k]; exact hk)
  rw [C.fix k, ← desc_factor, hR] at ack_monotone_add
  have al := valuation_difference_bound_valuation_permutation_invariance_3 hS hM (C.σ l) (σ * swap 0 1) (by simp [h1, C.fix l])
    (by rw [C.fix l]; exact hl)
  have d_n_times_sum_squared_plus_one : specific_cross_term D S.δ0 q0 (u ∘ ⇑(σ * swap (0 : Fin 4) 1)) = specific_cross_term D S.δ0 q0 (u ∘ σ ∘ swap 0 1) := rfl
  rw [C.fix l, ← h_applied, hR, d_n_times_sum_squared_plus_one] at al
  have hK : S.base_valuation (P ^ 2 * (specific_cross_term D S.δ0 q0 (u ∘ σ) / u k +
          u k * specific_cross_term D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u l ^ 2 -
          derivative_ratio_valuation_dichotomy_main D (u (σ 2) / u (σ 3)) * weight_function_sum_of_ratios D (u ∘ σ) / u l) ^ 7 / u k) ^ 7 ≤
        S.base_valuation 2 ^ 49 * e ^ 14 := by
    have := hM.2.2.2.2.1 σ k_nonneg h_coeff_eq_9 h3
    rwa [h0, h1, hR] at this
  have fin : ∀ {x y z : F}, y ≠ 0 → S.base_valuation y = N → S.base_valuation z = N →
      S.base_valuation (P ^ 2 * x ^ 7 / y) ^ 7 ≤ S.base_valuation 2 ^ 49 * e ^ 14 →
      S.base_valuation (z * x) ^ 7 * S.base_valuation P ^ 2 ≤ S.base_valuation 2 ^ 7 * (N ^ 8 * e ^ 2) := by
    intro x y z hy h_10 h_kappa_in_set h
    rw [valuation_product_identity_valuation_permutation_invariance_3 S.base_valuation hy h_10 h_kappa_in_set, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (pow7_le_implies_linear_bound h) zero_le
  have g23_has_valuation_one := fin (hu k) hk hl hK
  have product_le_exponential := fin (hu k) hk hl ack_monotone_add
  have card_le_two_pow_threshold := fin (hu l) hl hk al
  have two : ∀ a b : Fin 4, S.base_valuation (2 * (derivative_ratio_valuation_dichotomy_main D (u (σ 2) / u (σ 3)) * derivative_ratio_valuation_dichotomy_main D (u a / u b))) ^ 7 *
      S.base_valuation P ^ 2 ≤ S.base_valuation 2 ^ 7 * (N ^ 8 * e ^ 2) := by
    intro a b
    rw [map_mul, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (valuation_ratio_product_bound hS σ k_nonneg h_coeff_eq_9 a b) zero_le
  have complex_expression_le_bound := valuation_sum_bound_valuation_permutation_invariance_3_4 S.base_valuation (two (σ 0) 0) (two (σ 2) 2)
  have ident : u l * C.E k + u k * C.E l - derivative_ratio_valuation_dichotomy_main D (u (σ 2) / u (σ 3)) * weight_function_sum_of_ratios D u =
      u l * (specific_cross_term D S.δ0 q0 (u ∘ σ) / u k +
          u k * specific_cross_term D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u l ^ 2 -
          derivative_ratio_valuation_dichotomy_main D (u (σ 2) / u (σ 3)) * weight_function_sum_of_ratios D (u ∘ σ) / u l) +
        u l * (C.E k - specific_cross_term D S.δ0 q0 (u ∘ σ) / u k) +
        u k * (C.E l - specific_cross_term D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u l) +
        (2 * (derivative_ratio_valuation_dichotomy_main D (u (σ 2) / u (σ 3)) * derivative_ratio_valuation_dichotomy_main D (u (σ 0) / u 0)) +
          2 * (derivative_ratio_valuation_dichotomy_main D (u (σ 2) / u (σ 3)) * derivative_ratio_valuation_dichotomy_main D (u (σ 2) / u 2))) := by
    rw [derivation_expression_under_perm D u hu σ]
    have := hu k
    have := hu l
    field_simp
    ring
  rw [ident]
  exact valuation_sum_bound_valuation_permutation_invariance_3_4 S.base_valuation
    (valuation_sum_bound_valuation_permutation_invariance_3_4 S.base_valuation (valuation_sum_bound_valuation_permutation_invariance_3_4 S.base_valuation g23_has_valuation_one product_le_exponential) card_le_two_pow_threshold) complex_expression_le_bound

theorem valuation_sum_seventh_power_bound_valuation_permutation_invariance_3_2 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {B : Γ}
    (hx : w x ^ 7 ≤ B) (hy : w y ^ 7 ≤ B) : w (x + y) ^ 7 ≤ B := by
  refine le_trans (pow_le_pow_left₀ zero_le (w.map_add x y) 7) ?_
  rcases le_total (w x) (w y) with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem valuation_diff_seventh_power_bound {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {B : Γ}
    (hx : w x ^ 7 ≤ B) (hy : w y ^ 7 ≤ B) : w (x - y) ^ 7 ≤ B := by
  rw [sub_eq_add_neg]
  exact valuation_sum_seventh_power_bound_valuation_permutation_invariance_3_2 w hx (by rwa [Valuation.map_neg])

theorem valuation_finset_sum_seventh_power_bound {F ι : Type} [Field F] (w : Valuation F Γ) (s : Finset ι) (f : ι → F)
    {B : Γ} (h : ∀ i ∈ s, w (f i) ^ 7 ≤ B) : w (∑ i ∈ s, f i) ^ 7 ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact valuation_sum_seventh_power_bound_valuation_permutation_invariance_3_2 w (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem valuation_finset_sum_preservation_valuation_permutation_invariance_3 {F ι : Type} [Field F] (w : Valuation F Γ) (s : Finset ι)
    (f : ι → F) (h : ∀ i ∈ s, is_neg_infinitesimal (w (f i))) :
    is_neg_infinitesimal (w (∑ i ∈ s, f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [is_neg_infinitesimal]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ((h a (Finset.mem_insert_self a s)).neg_infinitesimal_max
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).neg_infinitesimal_le (w.map_add _ _)

theorem valuation_sum_predicate_preservation {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (hx : is_neg_infinitesimal (w x)) (hy : is_neg_infinitesimal (w y)) :
    is_neg_infinitesimal (w (x + y)) := (hx.neg_infinitesimal_max hy).neg_infinitesimal_le (w.map_add _ _)

theorem valuation_diff_predicate_preservation {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (hx : is_neg_infinitesimal (w x)) (hy : is_neg_infinitesimal (w y)) :
    is_neg_infinitesimal (w (x - y)) := (hx.neg_infinitesimal_max hy).neg_infinitesimal_le (w.map_sub _ _)

theorem valuation_nat_cast_le_one_valuation_permutation_invariance_3 {F : Type} [Field F] (w : Valuation F Γ) (m : ℕ) : w (m : F) ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    exact w.map_add_le ih (by rw [map_one])

theorem existence_decomposition_from_seventh_power {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex p K F D) (d : S.Dir) (h2 : is_neg_infinitesimal (S.w d 2))
    {a y intermediate_field_witness : F} {c : K} {n : ℤ} (hn : 0 < n) (ha : S.w d a = 1)
    (hc : S.w d (algebraMap K F c) = 1) (hδ : is_neg_infinitesimal (S.w d intermediate_field_witness))
    (hy : y ^ 7 = a * (algebraMap K F c + intermediate_field_witness))
    (hay : S.w d (a + y) ^ 7 ≤ integer_element n) :
    ∃ (κ : K) (η g r : F), a * y = algebraMap K F κ + η ^ 8 * g + r ∧ S.w d g ≤ 1 ∧
      S.w d η ^ 14 ≤ integer_element n ∧ is_neg_infinitesimal (S.w d r) := by
  set v := S.w d
  set C := algebraMap K F c with hC
  have valuation_compat_2 : C ≠ 0 := by
    intro h
    rw [h, map_zero] at hc
    exact zero_ne_one hc
  have h_lt_one : integer_element n < 1 := by
    rw [← integer_element_zero]
    exact integer_element_anti_monotone hn
  have hv1 : v (C + intermediate_field_witness) = 1 := by
    rw [add_comm, v.map_add_eq_of_lt_right (by rw [hc]; exact hδ.neg_infinitesimal_lt_one), hc]
  have hy1 : v y = 1 := by
    have h7 : v y ^ 7 = 1 ^ 7 := by rw [← map_pow, hy, map_mul, ha, hv1, one_pow, one_mul]
    exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp h7
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, map_zero] at hy1
    exact zero_ne_one hy1
  have nonzero_weight_existence_main_implication_chains_2 : y ^ 6 + C = (C * (a + y) + a * intermediate_field_witness) / y := by
    field_simp
    linear_combination hy
  have reduction_coordinate_height_dichotomy : v (y ^ 6 + C) ^ 7 ≤ integer_element n := by
    rw [nonzero_weight_existence_main_implication_chains_2, map_div₀, hy1, div_one]
    refine valuation_sum_seventh_power_bound_valuation_permutation_invariance_3_2 v ?_ ?_
    · rw [map_mul, hc, one_mul]
      exact hay
    · rw [map_mul, ha, one_mul]
      exact (hδ.neg_infinitesimal_pow (by norm_num)).neg_infinitesimal_lt_integer n |>.le
  obtain ⟨c', hc'⟩ := S.value d y (le_of_eq hy1)
  set cc := algebraMap K F c' with hcc
  set η := y - cc with hη
  have eta_le_one_2 : v η < 1 := hc'
  have h_smooth_restriction : v cc = 1 := by
    have : v (cc - y) < v y := by rw [v.map_sub_swap, hy1]; exact eta_le_one_2
    rw [v.map_eq_of_sub_lt this, hy1]
  have h_place_bound_6 : v cc ≤ 1 := le_of_eq h_smooth_restriction
  have h_bound_55 : v η ≤ 1 := le_of_lt eta_le_one_2
  have hyc : y = cc + η := by rw [hη]; ring
  have hQ : ∀ (m : ℕ) (i j : ℕ), v ((m : F) * cc ^ i * η ^ j) ≤ 1 := by
    intro m i j
    rw [map_mul, map_mul, map_pow, map_pow]
    exact mul_le_one' (mul_le_one' (valuation_nat_cast_le_one_valuation_permutation_invariance_3 v m) (pow_le_one' h_place_bound_6 i))
      (pow_le_one' h_bound_55 j)
  set T := cc ^ 4 * η ^ 2 + (cc ^ 2 * η ^ 4 + η ^ 6) with hT
  set Q := ((3 : ℕ) : F) * cc ^ 5 * η ^ 1 + ((7 : ℕ) : F) * cc ^ 4 * η ^ 2 +
    ((10 : ℕ) : F) * cc ^ 3 * η ^ 3 + ((7 : ℕ) : F) * cc ^ 2 * η ^ 4 +
    ((3 : ℕ) : F) * cc ^ 1 * η ^ 5 with q_zero_eq
  have h_q_plus_one_bound : v Q ≤ 1 := by
    refine v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le ?_ ?_) ?_) ?_) ?_ <;>
      exact hQ _ _ _
  have h_poly_decomp : y ^ 6 + C = (cc ^ 6 + C) + T + 2 * Q := by
    rw [hyc, hT, q_zero_eq]
    push_cast
    ring
  have iterated_tower_bounds_2 : v T = v η ^ 2 := by
    by_cases h_cc_nonzero : η = 0
    · rw [hT, h_cc_nonzero]
      simp
    have hpos : 0 < v η := zero_lt_iff.mpr (v.ne_zero_iff.mpr h_cc_nonzero)
    have hlt : v (cc ^ 2 * η ^ 4 + η ^ 6) < v (cc ^ 4 * η ^ 2) := by
      rw [map_mul, map_pow, map_pow, h_smooth_restriction, one_pow, one_mul]
      have h_diff_fourth_pow_bound : v (cc ^ 2 * η ^ 4 + η ^ 6) ≤ v η ^ 4 :=
        v.map_add_le (by rw [map_mul, map_pow, map_pow, h_smooth_restriction, one_pow, one_mul])
          (by rw [map_pow]; exact pow_le_pow_right_of_le_one' h_bound_55 (by norm_num))
      exact lt_of_le_of_lt h_diff_fourth_pow_bound (pow_lt_pow_right_of_lt_one₀ hpos eta_le_one_2 (by norm_num))
    rw [hT, v.map_add_eq_of_lt_left hlt, map_mul, map_pow, map_pow, h_smooth_restriction, one_pow, one_mul]
  have q_pow_ten_ge_two : is_neg_infinitesimal (v (2 * Q)) := by
    rw [map_mul]
    exact h2.neg_infinitesimal_mul h_q_plus_one_bound
  have from_membership : is_neg_infinitesimal (v (algebraMap K F (c' ^ 6 + c))) := by
    apply valuation_of_algebra_map_lt_one_is_nonneg S d
    have e1 : algebraMap K F (c' ^ 6 + c) = (y ^ 6 + C) - T - 2 * Q := by
      rw [h_poly_decomp, map_add, map_pow]
      ring
    rw [e1]
    refine lt_of_le_of_lt (v.map_sub _ _) (max_lt (lt_of_le_of_lt (v.map_sub _ _)
      (max_lt ?_ ?_)) q_pow_ten_ge_two.neg_infinitesimal_lt_one)
    · exact lt_of_pow_lt_pow_left₀ 7 zero_le (by rw [one_pow]; exact lt_of_le_of_lt reduction_coordinate_height_dichotomy h_lt_one)
    · rw [iterated_tower_bounds_2]
      exact pow_lt_one₀ zero_le eta_le_one_2 (by norm_num)
  have v_eta_pow : v η ^ 14 ≤ integer_element n := by
    have e1 : T = (y ^ 6 + C) - algebraMap K F (c' ^ 6 + c) - 2 * Q := by
      rw [h_poly_decomp, map_add, map_pow]
      ring
    have : v T ^ 7 ≤ integer_element n := by
      rw [e1]
      exact valuation_diff_seventh_power_bound v (valuation_diff_seventh_power_bound v reduction_coordinate_height_dichotomy
        ((from_membership.neg_infinitesimal_pow (by norm_num)).neg_infinitesimal_lt_integer n).le)
        ((q_pow_ten_ge_two.neg_infinitesimal_pow (by norm_num)).neg_infinitesimal_lt_integer n).le
    rw [iterated_tower_bounds_2, ← pow_mul] at this
    exact this
  set up_map_composition := ((4 : ℕ) : F) * cc ^ 7 * η ^ 1 + ((14 : ℕ) : F) * cc ^ 6 * η ^ 2 +
    ((28 : ℕ) : F) * cc ^ 5 * η ^ 3 + ((35 : ℕ) : F) * cc ^ 4 * η ^ 4 +
    ((28 : ℕ) : F) * cc ^ 3 * η ^ 5 + ((14 : ℕ) : F) * cc ^ 2 * η ^ 6 +
    ((4 : ℕ) : F) * cc ^ 1 * η ^ 7 with h_coefficient_eq_2
  have h_up_map_le_one : v up_map_composition ≤ 1 := by
    refine v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le
      (v.map_add_le ?_ ?_) ?_) ?_) ?_) ?_) ?_ <;> exact hQ _ _ _
  refine ⟨c' ^ 8 / c, η, C⁻¹, (2 * up_map_composition - a * intermediate_field_witness * y) / C, ?_, ?_, v_eta_pow, ?_⟩
  · have opaque_ten_hypothesis_implication_chain : y ^ 8 = cc ^ 8 + η ^ 8 + 2 * up_map_composition := by
      rw [hyc, h_coefficient_eq_2]
      push_cast
      ring
    have a_y_identity : a * y = (y ^ 8 - a * intermediate_field_witness * y) / C := by
      rw [eq_div_iff valuation_compat_2]
      linear_combination (-y) * hy
    rw [map_div₀, map_pow, a_y_identity, opaque_ten_hypothesis_implication_chain]
    ring
  · rw [map_inv₀, hc, inv_one]
  · rw [map_div₀, hc, div_one]
    refine valuation_diff_predicate_preservation v (by rw [map_mul]; exact h2.neg_infinitesimal_mul h_up_map_le_one) ?_
    rw [map_mul, map_mul, ha, hy1, one_mul, mul_one]
    exact hδ

theorem valuation_equality_from_weight_and_order {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex p K F D) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (d : S.Dir)
    {k : Fin 4} (hk : S.base_valuation (u k) = norm_sup S.base_valuation u) (ho : valuation_int_part (S.w d (u k)) = valuation_int_part (norm_sup (S.w d) u)) :
    S.w d (u k) = norm_sup (S.w d) u := by
  obtain ⟨a, ha, ha0⟩ := min_valuation_attained_valuation_permutation_invariance_3 S u hu d
  rw [ha] at ho ⊢
  refine order_determines_element ((S.w d).ne_zero_iff.mpr (hu k)) ((S.w d).ne_zero_iff.mpr (hu a))
    ?_ ho
  rw [S.size, S.size, hk, ha0]

theorem algebra_map_valuation_one_valuation_permutation_invariance_3 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex p K F D) (d : S.Dir) (c : K)
    (h : S.base_valuation (algebraMap K F c) = 1) : S.w d (algebraMap K F c) = 1 := by
  have h0 : algebraMap K F c ≠ 0 := by
    intro h'
    rw [h', map_zero] at h
    exact zero_ne_one h
  refine order_determines_element ((S.w d).ne_zero_iff.mpr h0) one_ne_zero ?_ ?_
  · rw [S.size, h]
  · rw [S.const, order_of_one.2]

theorem valuation_ratio_power_bound_valuation_permutation_invariance_3 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex p K F D) (d : S.Dir) {G U X : F} {e N : Γ} {n : ℤ}
    (he : e ≠ 0) (hN : N ≠ 0) (hG : S.base_valuation G = e * N ^ 4) (hU : S.base_valuation U = N) (hX : S.base_valuation X = e ^ 2)
    (h_log_height_bound_9 : valuation_int_part (S.w d G) = 4 * valuation_int_part (S.w d U) + n) (h_deriv_continuous : valuation_int_part (S.w d X) = 0) :
    S.w d (G ^ 2 / (U ^ 8 * X)) = integer_element (2 * n) := by
  have h_min_spec : G ≠ 0 := fun h => by
    rw [h, map_zero] at hG
    exact mul_ne_zero he (pow_ne_zero _ hN) hG.symm
  have h_bound_26 : U ≠ 0 := fun h => by rw [h, map_zero] at hU; exact hN hU.symm
  have h_log_height_nonneg_3 : X ≠ 0 := fun h => by rw [h, map_zero] at hX; exact pow_ne_zero _ he hX.symm
  have morphism_evaluation_at_points : G ^ 2 / (U ^ 8 * X) ≠ 0 := div_ne_zero (pow_ne_zero _ h_min_spec)
    (mul_ne_zero (pow_ne_zero _ h_bound_26) h_log_height_nonneg_3)
  obtain ⟨t0, t1, t2⟩ := integer_element_properties (2 * n)
  have kronecker_delta_eq_one_4 : S.base_valuation (G ^ 2 / (U ^ 8 * X)) = 1 := by
    rw [map_div₀, map_mul, map_pow, map_pow, hG, hU, hX,
      div_eq_one_iff_eq (mul_ne_zero (pow_ne_zero _ hN) (pow_ne_zero _ he)), mul_pow, ← pow_mul,
      mul_comm]
  have boolean_component_weight : ∀ x : F, x ≠ 0 → S.w d x ≠ 0 := fun x hx => (S.w d).ne_zero_iff.mpr hx
  refine order_determines_element (boolean_component_weight _ morphism_evaluation_at_points) t0 ?_ ?_
  · rw [S.size, kronecker_delta_eq_one_4, order_of_one.1, t1]
  · rw [t2, map_div₀, quotient_rule_valuation_permutation_invariance_3_3 (boolean_component_weight _ (pow_ne_zero _ h_min_spec))
      (boolean_component_weight _ (mul_ne_zero (pow_ne_zero _ h_bound_26) h_log_height_nonneg_3)), map_mul,
      additive_valuation_permutation_invariance_3 (boolean_component_weight _ (pow_ne_zero _ h_bound_26)) (boolean_component_weight _ h_log_height_nonneg_3), map_pow, map_pow,
      order_of_pow (boolean_component_weight _ h_min_spec), order_of_pow (boolean_component_weight _ h_bound_26), h_log_height_bound_9, h_deriv_continuous]
    push_cast
    ring

theorem valuation_product_ratio_bound_valuation_permutation_invariance_3_3 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex p K F D) (d : S.Dir) {Y H B X : F} {e : Γ} {n : ℤ}
    (he : e ≠ 0) (hY : S.base_valuation Y ≤ e) (h_diff_at_2 : S.base_valuation Y = e → 0 ≤ valuation_int_part (S.w d Y)) (hH : S.base_valuation H = e)
    (h_diff_on_ball_2 : valuation_int_part (S.w d H) = n) (hB : S.base_valuation B = 1) (h_l1_norm_height : S.w d B = 1) (hX : S.base_valuation X = e ^ 2)
    (h_deriv_continuous : valuation_int_part (S.w d X) = 0) : S.w d (Y * H * B / X) ≤ integer_element n := by
  by_cases log_height_nonneg_2 : Y = 0
  · rw [log_height_nonneg_2, zero_mul, zero_mul, zero_div, map_zero]
    exact zero_le
  have h_alg_indep_apply : H ≠ 0 := fun h => by rw [h, map_zero] at hH; exact he hH.symm
  have hB0 : B ≠ 0 := fun h => by rw [h, map_zero] at hB; exact zero_ne_one hB
  have h_log_height_nonneg_3 : X ≠ 0 := fun h => by rw [h, map_zero] at hX; exact pow_ne_zero _ he hX.symm
  have boolean_component_weight : ∀ x : F, x ≠ 0 → S.w d x ≠ 0 := fun x hx => (S.w d).ne_zero_iff.mpr hx
  have morphism_evaluation_at_points : Y * H * B / X ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero log_height_nonneg_2 h_alg_indep_apply) hB0) h_log_height_nonneg_3
  have kronecker_delta_eq_one_4 : S.base_valuation (Y * H * B / X) = S.base_valuation Y * e / e ^ 2 := by
    rw [map_div₀, map_mul, map_mul, hH, hB, hX, mul_one]
  have hle : S.base_valuation (Y * H * B / X) ≤ 1 := by
    rw [kronecker_delta_eq_one_4, div_le_one₀ (zero_lt_iff.mpr (pow_ne_zero _ he)), pow_two]
    exact mul_le_mul_of_nonneg_right hY zero_le
  rcases hle.lt_or_eq with hlt | heq
  · have := d_of_quotient_is_neg_infinitesimal S d one_ne_zero (x := Y * H * B / X) (by rwa [map_one])
    rw [div_one] at this
    exact (this.neg_infinitesimal_lt_integer n).le
  · have tau_im_bound : S.base_valuation Y = e := by
      rw [kronecker_delta_eq_one_4, div_eq_one_iff_eq (pow_ne_zero _ he), pow_two] at heq
      exact mul_right_cancel₀ he heq
    refine order_bound_by_integer (boolean_component_weight _ morphism_evaluation_at_points) (by rw [S.size, heq, order_of_one.1]) ?_
    rw [map_div₀, quotient_rule_valuation_permutation_invariance_3_3 (boolean_component_weight _ (mul_ne_zero (mul_ne_zero log_height_nonneg_2 h_alg_indep_apply) hB0)) (boolean_component_weight _ h_log_height_nonneg_3),
      map_mul, map_mul, additive_valuation_permutation_invariance_3 (mul_ne_zero (boolean_component_weight _ log_height_nonneg_2) (boolean_component_weight _ h_alg_indep_apply)) (boolean_component_weight _ hB0),
      additive_valuation_permutation_invariance_3 (boolean_component_weight _ log_height_nonneg_2) (boolean_component_weight _ h_alg_indep_apply), h_l1_norm_height, order_of_one.2, h_diff_on_ball_2, h_deriv_continuous]
    have := h_diff_at_2 tau_im_bound
    omega

theorem algebraic_identity_seventh_power {F : Type} [Field F] (ul h_pi_val_discrete submodule_reindex_membership comprehensive_algebraic_structure P cl pair_eliminate : F) (h1 : ul ≠ 0)
    (h2 : h_pi_val_discrete ≠ 0) (h4 : comprehensive_algebraic_structure ≠ 0) (h5 : P ≠ 0) (h7 : pair_eliminate ≠ 0) :
    (submodule_reindex_membership / comprehensive_algebraic_structure) ^ 7 = ul / h_pi_val_discrete * (cl / pair_eliminate + ((P ^ 2 * submodule_reindex_membership ^ 7 / ul - cl) * pair_eliminate -
      (P ^ 2 * comprehensive_algebraic_structure ^ 7 / h_pi_val_discrete - pair_eliminate) * cl) / ((P ^ 2 * comprehensive_algebraic_structure ^ 7 / h_pi_val_discrete) * pair_eliminate)) := by
  field_simp
  ring

theorem existence_decomposition_main_step {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : setup_data u S q0 q I) (hM : choice_hypothesis_bundle u S q0 I)
    (C : Choice u S q0 I) (d : S.Dir) {drop_first_var_aeval l : Fin 4} (h_transition_matrix : drop_first_var_aeval ∈ I)
    (transition_matrix_existence : S.base_valuation (u drop_first_var_aeval) = norm_sup S.base_valuation u) (h_reversed_linear_poly : l ∈ I) (h_mem_cast : S.base_valuation (u l) = norm_sup S.base_valuation u) (exists_compatible_beta : drop_first_var_aeval ≠ l)
    (h_pos_zero_two : S.base_valuation (u drop_first_var_aeval * C.E drop_first_var_aeval) ^ 7 * S.base_valuation (∏ i, u i) ^ 2 = norm_sup S.base_valuation u ^ 8 * pair_sup D S.base_valuation u ^ 2)
    (h_min_spec : S.base_valuation ((∏ i, u i) * weight_function_sum_of_ratios D u ^ 7) = pair_sup D S.base_valuation u * norm_sup S.base_valuation u ^ 4)
    (pairwise_disjoint_x : S.w d (u drop_first_var_aeval) = norm_sup (S.w d) u) {n : ℤ} (hn : 0 < n)
    (hnd : valuation_int_part (S.w d ((∏ i, u i) * weight_function_sum_of_ratios D u ^ 7)) = 4 * valuation_int_part (norm_sup (S.w d) u) + n)
    (h_w_eq_norm_sup_2 : S.w d (u l) = norm_sup (S.w d) u) :
    ∃ (κ : K) (η g r : F), u l * C.E l / (u drop_first_var_aeval * C.E drop_first_var_aeval) = algebraMap K F κ + η ^ 8 * g + r ∧
      S.w d g ≤ 1 ∧ S.w d η ^ 14 ≤ integer_element n ∧ is_neg_infinitesimal (S.w d r) := by
  have hs : sub_equiv_inductive D u := hS.2.1
  have hu := hs.ne
  obtain ⟨hR, he0⟩ := derivation_valuation_equality_and_nonzero hS hM
  have hX := valuation_bound_with_choice_valuation_permutation_invariance_3_3 hS hM C
  set P := ∏ i, u i with h_p_def
  set N := norm_sup S.base_valuation u with card_def_x
  set e := pair_sup D S.base_valuation u with euler_eval_def
  set state_type_bounded_approximation_arrays := norm_sup (S.w d) u with h_norm_sup_3
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hu i
  have valuation_bound_submodule_2 : N ≠ 0 := by rw [← transition_matrix_existence]; exact S.base_valuation.ne_zero_iff.mpr (hu drop_first_var_aeval)
  have h_prod_ne_zero : state_type_bounded_approximation_arrays ≠ 0 := by rw [← pairwise_disjoint_x]; exact (S.w d).ne_zero_iff.mpr (hu drop_first_var_aeval)
  have h_e_eq_zero : ∀ k ∈ I, C.E k ≠ 0 := by
    intro k hk h
    have := (hX k).1 hk
    rw [h, zero_pow (by norm_num), mul_zero, zero_div, map_zero] at this
    exact pow_ne_zero 2 he0 this.symm
  have four_k_eq : ∀ k ∈ I, P ^ 2 * C.E k ^ 7 / u k ≠ 0 := fun k hk =>
    div_ne_zero (mul_ne_zero (pow_ne_zero _ hP0) (pow_ne_zero _ (h_e_eq_zero k hk))) (hu k)
  set A := u drop_first_var_aeval * C.E drop_first_var_aeval with ha_def_2
  have h_poly_coeff_nonneg : A ≠ 0 := mul_ne_zero (hu drop_first_var_aeval) (h_e_eq_zero drop_first_var_aeval h_transition_matrix)
  have h_w_ne_zero : S.base_valuation A ≠ 0 := S.base_valuation.ne_zero_iff.mpr h_poly_coeff_nonneg
  have h_deriv_continuous : ∀ k ∈ I, valuation_int_part (S.w d (P ^ 2 * C.E k ^ 7 / u k)) = 0 := fun k hk => by
    have := (hM.2.2.1 (C.σ k) (C.E k) (C.solution_form_all k) (by rw [C.fix k]; exact hk)).1 d
    rwa [C.fix k] at this
  have h_size_param_nonneg : weight_function_sum_of_ratios D u ≠ 0 := by
    intro h
    rw [h, zero_pow (by norm_num), mul_zero, map_zero] at h_min_spec
    exact mul_ne_zero he0 (pow_ne_zero _ valuation_bound_submodule_2) h_min_spec.symm
  have h2s : S.base_valuation (2 : F) < 1 := by
    have := S.small
    simpa using this
  have h2 : is_neg_infinitesimal (S.w d 2) := by
    have := d_of_quotient_is_neg_infinitesimal S d one_ne_zero (x := (2 : F)) (by rwa [map_one])
    rwa [div_one] at this
  obtain ⟨i, j, H_product_rule, hpp, hb⟩ := existence_decomposition_with_choice hS hM C exists_compatible_beta transition_matrix_existence h_mem_cast
  set B := u l * C.E drop_first_var_aeval + u drop_first_var_aeval * C.E l with b_def
  have lin_diff_eq : S.base_valuation (B - derivative_ratio_valuation_dichotomy_main D (u i / u j) * weight_function_sum_of_ratios D u) < S.base_valuation A := by
    have h1 : S.base_valuation (B - derivative_ratio_valuation_dichotomy_main D (u i / u j) * weight_function_sum_of_ratios D u) ^ 7 * S.base_valuation P ^ 2 ≤
        (S.base_valuation 2 * S.base_valuation A) ^ 7 * S.base_valuation P ^ 2 := by
      rw [mul_pow, mul_assoc, h_pos_zero_two]
      exact hb
    exact lt_of_le_of_lt (le_of_pow7_mul_le (pow_ne_zero _ (S.base_valuation.ne_zero_iff.mpr hP0)) h1)
      (mul_lt_of_lt_one_left (zero_lt_iff.mpr h_w_ne_zero) h2s)
  have t1 := d_of_quotient_is_neg_infinitesimal S d h_poly_coeff_nonneg lin_diff_eq
  have hom : S.w d (derivative_ratio_valuation_dichotomy_main D (u i / u j) * weight_function_sum_of_ratios D u / A) ^ 7 ≤ integer_element n := by
    have lift_upper_half_plane : (derivative_ratio_valuation_dichotomy_main D (u i / u j) * weight_function_sum_of_ratios D u / A) ^ 7 =
        (u i * u j * derivative_ratio_valuation_dichotomy_main D (u i / u j) ^ 7 / u drop_first_var_aeval ^ 2) * (P * weight_function_sum_of_ratios D u ^ 7 / u drop_first_var_aeval ^ 4) *
          (u l / u drop_first_var_aeval) / (P ^ 2 * C.E drop_first_var_aeval ^ 7 / u drop_first_var_aeval) := by
      rw [ha_def_2, h_p_def, H_product_rule]
      have := hu i
      have := hu j
      have := hu l
      have := hu drop_first_var_aeval
      have := h_e_eq_zero drop_first_var_aeval h_transition_matrix
      field_simp
    rw [← map_pow, lift_upper_half_plane]
    refine valuation_product_ratio_bound_valuation_permutation_invariance_3_3 S d he0 ?_ ?_ ?_ ?_ ?_ ?_ ((hX drop_first_var_aeval).1 h_transition_matrix) (h_deriv_continuous drop_first_var_aeval h_transition_matrix)
    · have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.base_valuation u c.1 c.2)
        (Finset.mem_univ (i, j))
      change pp D S.base_valuation u i j ≤ e at h
      rw [pp] at h
      rw [map_div₀, map_pow, transition_matrix_existence]
      exact h
    · intro h
      have h' : pp D S.base_valuation u i j = e := by
        rw [pp]
        rw [map_div₀, map_pow, transition_matrix_existence] at h
        exact h
      have := hpp h' d
      rw [pp] at this
      rw [map_div₀, map_pow, pairwise_disjoint_x]
      exact this
    · rw [map_div₀, map_pow, h_min_spec, transition_matrix_existence, mul_div_cancel_right₀ _ (pow_ne_zero _ valuation_bound_submodule_2)]
    · rw [map_div₀, map_pow (S.w d) (u drop_first_var_aeval), quotient_rule_valuation_permutation_invariance_3_3 ((S.w d).ne_zero_iff.mpr (mul_ne_zero hP0
        (pow_ne_zero _ h_size_param_nonneg))) (pow_ne_zero _ ((S.w d).ne_zero_iff.mpr (hu drop_first_var_aeval))),
        order_of_pow ((S.w d).ne_zero_iff.mpr (hu drop_first_var_aeval)), hnd, pairwise_disjoint_x]
      push_cast
      ring
    · rw [map_div₀, h_mem_cast, transition_matrix_existence, div_self valuation_bound_submodule_2]
    · rw [map_div₀, h_w_eq_norm_sup_2, pairwise_disjoint_x, div_self h_prod_ne_zero]
  have hBA : S.w d (B / A) ^ 7 ≤ integer_element n := by
    have e1 : B / A = (B - derivative_ratio_valuation_dichotomy_main D (u i / u j) * weight_function_sum_of_ratios D u) / A + derivative_ratio_valuation_dichotomy_main D (u i / u j) * weight_function_sum_of_ratios D u / A := by
      ring
    rw [e1]
    exact valuation_sum_seventh_power_bound_valuation_permutation_invariance_3_2 _ ((t1.neg_infinitesimal_pow (by norm_num)).neg_infinitesimal_lt_integer n).le hom
  have h_aeval_eq_submodule : ∀ k ∈ I, S.base_valuation (algebraMap K F (C.c k)) = e ^ 2 := fun k hk => by
    rw [← (hX k).1 hk]
    refine S.base_valuation.map_eq_of_sub_lt ?_
    rw [S.base_valuation.map_sub_swap]
    exact C.subfield_x k hk
  have hc1 : S.base_valuation (algebraMap K F (C.c l / C.c drop_first_var_aeval)) = 1 := by
    rw [map_div₀, map_div₀, h_aeval_eq_submodule l h_reversed_linear_poly, h_aeval_eq_submodule drop_first_var_aeval h_transition_matrix, div_self (pow_ne_zero _ he0)]
  have hcd := algebra_map_valuation_one_valuation_permutation_invariance_3 S d _ hc1
  have hc0 : ∀ k ∈ I, algebraMap K F (C.c k) ≠ 0 := fun k hk h => by
    have := h_aeval_eq_submodule k hk
    rw [h, map_zero] at this
    exact pow_ne_zero 2 he0 this.symm
  set doubly_stoch_matrix_field := P ^ 2 * C.E l ^ 7 / u l with h_def_u_value
  set set_mapped_x := P ^ 2 * C.E drop_first_var_aeval ^ 7 / u drop_first_var_aeval with hp_def
  set cl := algebraMap K F (C.c l)
  set pair_eliminate := algebraMap K F (C.c drop_first_var_aeval)
  have hδ : is_neg_infinitesimal (S.w d (((doubly_stoch_matrix_field - cl) * pair_eliminate - (set_mapped_x - pair_eliminate) * cl) / (set_mapped_x * pair_eliminate))) := by
    refine d_of_quotient_is_neg_infinitesimal S d (mul_ne_zero (four_k_eq drop_first_var_aeval h_transition_matrix) (hc0 drop_first_var_aeval h_transition_matrix)) ?_
    rw [map_mul, (hX drop_first_var_aeval).1 h_transition_matrix, h_aeval_eq_submodule drop_first_var_aeval h_transition_matrix]
    refine lt_of_le_of_lt (S.base_valuation.map_sub _ _) (max_lt ?_ ?_)
    · rw [map_mul, h_aeval_eq_submodule drop_first_var_aeval h_transition_matrix]
      refine mul_lt_mul_of_pos_right ?_ (zero_lt_iff.mpr (pow_ne_zero _ he0))
      rw [← (hX l).1 h_reversed_linear_poly]
      exact C.subfield_x l h_reversed_linear_poly
    · rw [map_mul, h_aeval_eq_submodule l h_reversed_linear_poly]
      refine mul_lt_mul_of_pos_right ?_ (zero_lt_iff.mpr (pow_ne_zero _ he0))
      rw [← (hX drop_first_var_aeval).1 h_transition_matrix]
      exact C.subfield_x drop_first_var_aeval h_transition_matrix
  have h_w_applied := four_k_eq l h_reversed_linear_poly
  have drop_var_aeval := four_k_eq drop_first_var_aeval h_transition_matrix
  have h_sigma_on_closure := hc0 l h_reversed_linear_poly
  have h_eliminate := hc0 drop_first_var_aeval h_transition_matrix
  have hx_bound := h_e_eq_zero l h_reversed_linear_poly
  have winding_integral_nonneg := h_e_eq_zero drop_first_var_aeval h_transition_matrix
  have hul := hu l
  have pow_le_t := hu drop_first_var_aeval
  obtain ⟨κ, η, g, r, hr, hg1, hη, pred_trace⟩ := existence_decomposition_from_seventh_power S d h2 (a := u l / u drop_first_var_aeval)
    (y := C.E l / C.E drop_first_var_aeval) (intermediate_field_witness := ((doubly_stoch_matrix_field - cl) * pair_eliminate - (set_mapped_x - pair_eliminate) * cl) / (set_mapped_x * pair_eliminate))
    (c := C.c l / C.c drop_first_var_aeval) hn (by rw [map_div₀, h_w_eq_norm_sup_2, pairwise_disjoint_x, div_self h_prod_ne_zero]) hcd hδ
    (by
      rw [map_div₀]
      exact algebraic_identity_seventh_power _ _ _ _ _ _ _ hul pow_le_t winding_integral_nonneg hP0 h_eliminate)
    (by
      have e1 : u l / u drop_first_var_aeval + C.E l / C.E drop_first_var_aeval = B / A := by
        rw [b_def, ha_def_2]
        field_simp
      rw [e1]
      exact hBA)
  refine ⟨κ, η, g, r, ?_, hg1, hη, pred_trace⟩
  rw [← hr, ha_def_2]
  field_simp

theorem field_power_identity_valuation_permutation_invariance_3 {F : Type} [Field F] (g U E P : F) (hU : U ≠ 0) (hE : E ≠ 0)
    (hP : P ≠ 0) : (g ^ 2 / (U * E)) ^ 7 = (P * g ^ 7) ^ 2 / (U ^ 8 * (P ^ 2 * E ^ 7 / U)) := by
  field_simp

theorem derivation_valuation_contradiction_valuation_permutation_invariance_3 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : setup_data u S q0 q I)
    (hM : choice_hypothesis_bundle u S q0 I) (C : Choice u S q0 I)
    (hg : ¬ S.base_valuation (weight_function_sum_of_ratios D u) ^ 28 * S.base_valuation (∏ i, u i) ^ 4 < composite_valuation_bound_valuation_permutation_invariance_3 D S.base_valuation u)
    (hsq : S.base_valuation (weight_function_sum_of_ratios D u ^ 2 + ∑ k ∈ Finset.univ.filter (fun k => S.base_valuation (u k) = norm_sup S.base_valuation u),
      u k * C.E k) ^ 14 * S.base_valuation (∏ i, u i) ^ 4 < composite_valuation_bound_valuation_permutation_invariance_3 D S.base_valuation u)
    (d : S.Dir) (hd : 4 * valuation_int_part (norm_sup (S.w d) u) < valuation_int_part (S.w d ((∏ i, u i) * weight_function_sum_of_ratios D u ^ 7)))
    (hat : ∀ k ∈ I, S.base_valuation (u k) = norm_sup S.base_valuation u → valuation_int_part (S.w d (u k)) = valuation_int_part (norm_sup (S.w d) u)) :
    False := by
  have hs : sub_equiv_inductive D u := hS.2.1
  have hu := hs.ne
  obtain ⟨drop_first_var_aeval, h_transition_matrix, transition_matrix_existence, hgA, h_delta_lt_3, hAn, -, h_pos_zero_two⟩ := existence_of_maximal_valuation_element hS hM C hg hsq
  obtain ⟨-, he0⟩ := derivation_valuation_equality_and_nonzero hS hM
  have hX := valuation_bound_with_choice_valuation_permutation_invariance_3_3 hS hM C
  set P := ∏ i, u i with h_p_def
  set N := norm_sup S.base_valuation u with card_def_x
  set e := pair_sup D S.base_valuation u with euler_eval_def
  set state_type_bounded_approximation_arrays := norm_sup (S.w d) u with h_norm_sup_3
  set L := Finset.univ.filter (fun k => S.base_valuation (u k) = N) with hessian_def
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hu i
  have valuation_bound_submodule_2 : N ≠ 0 := by rw [← transition_matrix_existence]; exact S.base_valuation.ne_zero_iff.mpr (hu drop_first_var_aeval)
  have h_e_eq_zero : C.E drop_first_var_aeval ≠ 0 := by
    intro h
    have := (hX drop_first_var_aeval).1 h_transition_matrix
    rw [h, zero_pow (by norm_num), mul_zero, zero_div, map_zero] at this
    exact pow_ne_zero 2 he0 this.symm
  set A := u drop_first_var_aeval * C.E drop_first_var_aeval with ha_def_2
  have h_poly_coeff_nonneg : A ≠ 0 := mul_ne_zero (hu drop_first_var_aeval) h_e_eq_zero
  have h_min_spec : S.base_valuation (P * weight_function_sum_of_ratios D u ^ 7) = e * N ^ 4 := by
    have h1 : S.base_valuation (weight_function_sum_of_ratios D u) ^ 14 * S.base_valuation P ^ 2 = N ^ 8 * e ^ 2 := by
      rw [← h_pos_zero_two, ← hgA, map_pow, ← pow_mul]
    have h2 : S.base_valuation (P * weight_function_sum_of_ratios D u ^ 7) ^ 2 = (e * N ^ 4) ^ 2 := by
      rw [map_mul, map_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
        show (7 : ℕ) * 2 = 14 from rfl, show (4 : ℕ) * 2 = 8 from rfl, mul_comm (S.base_valuation P ^ 2), h1,
        mul_comm]
    exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp h2
  have pairwise_disjoint_x : S.w d (u drop_first_var_aeval) = state_type_bounded_approximation_arrays := valuation_equality_from_weight_and_order S u hu d transition_matrix_existence (hat drop_first_var_aeval h_transition_matrix transition_matrix_existence)
  have hunit : ∀ l ∈ I, S.base_valuation (u l) = N → S.w d (u l) = state_type_bounded_approximation_arrays := fun l hl h_mem_cast =>
    valuation_equality_from_weight_and_order S u hu d h_mem_cast (hat l hl h_mem_cast)
  set n := valuation_int_part (S.w d (P * weight_function_sum_of_ratios D u ^ 7)) - 4 * valuation_int_part state_type_bounded_approximation_arrays with h_degree_eq_4
  have hn : 0 < n := by omega
  have hnd : valuation_int_part (S.w d (P * weight_function_sum_of_ratios D u ^ 7)) = 4 * valuation_int_part state_type_bounded_approximation_arrays + n := by omega
  have diff_at_zero : valuation_int_part (S.w d (P ^ 2 * C.E drop_first_var_aeval ^ 7 / u drop_first_var_aeval)) = 0 := by
    have := (hM.2.2.1 (C.σ drop_first_var_aeval) (C.E drop_first_var_aeval) (C.solution_form_all drop_first_var_aeval) (by rw [C.fix drop_first_var_aeval]; exact h_transition_matrix)).1 d
    rwa [C.fix drop_first_var_aeval] at this
  have h_w_power_eq_integer : S.w d (weight_function_sum_of_ratios D u ^ 2 / A) ^ 7 = integer_element (2 * n) := by
    rw [← map_pow, ha_def_2, field_power_identity_valuation_permutation_invariance_3 _ _ _ _ (hu drop_first_var_aeval) h_e_eq_zero hP0]
    exact valuation_ratio_power_bound_valuation_permutation_invariance_3 S d he0 valuation_bound_submodule_2 h_min_spec transition_matrix_existence ((hX drop_first_var_aeval).1 h_transition_matrix) (by rw [pairwise_disjoint_x]; exact hnd) diff_at_zero
  have h_frobenius_defect_eq : ∀ l, ∃ (κ : K) (η g r : F), l ∈ I → S.base_valuation (u l) = N →
      u l * C.E l / A = algebraMap K F κ + η ^ 8 * g + r ∧ S.w d g ≤ 1 ∧
        S.w d η ^ 14 ≤ integer_element n ∧ is_neg_infinitesimal (S.w d r) := by
    intro l
    by_cases exists_compatible_beta : drop_first_var_aeval = l
    · refine ⟨1, 0, 0, 0, fun _ _ => ⟨?_, by simp, ?_, Or.inl (by simp)⟩⟩
      · rw [← exists_compatible_beta, div_self h_poly_coeff_nonneg]
        simp
      · rw [map_zero, zero_pow (by norm_num)]
        exact zero_le
    · by_cases hl : l ∈ I ∧ S.base_valuation (u l) = N
      · obtain ⟨κ, η, g, r, h⟩ := existence_decomposition_main_step hS hM C d h_transition_matrix transition_matrix_existence hl.1 hl.2 exists_compatible_beta h_pos_zero_two h_min_spec
          pairwise_disjoint_x hn hnd (hunit l hl.1 hl.2)
        exact ⟨κ, η, g, r, fun _ _ => h⟩
      · exact ⟨0, 0, 0, 0, fun h1 h2 => absurd ⟨h1, h2⟩ hl⟩
  choose κ η g r h_frobenius_defect_eq using h_frobenius_defect_eq
  set J := L.filter (fun k => k ∈ I) with def_j_eq
  set J' := L.filter (fun k => k ∉ I) with h_j_prime_def
  have hsplit : ∑ k ∈ L, u k * C.E k = ∑ k ∈ J, u k * C.E k + ∑ k ∈ J', u k * C.E k :=
    (Finset.sum_filter_add_sum_filter_not L _ _).symm
  have left_kernel_of_one_minus_eps : ∀ k ∈ J, k ∈ I ∧ S.base_valuation (u k) = N := fun k hk => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hk
    exact ⟨h2, (Finset.mem_filter.mp h1).2⟩
  have hJ' : ∀ k ∈ J', k ∉ I ∧ S.base_valuation (u k) = N := fun k hk => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hk
    exact ⟨h2, (Finset.mem_filter.mp h1).2⟩
  set err := weight_function_sum_of_ratios D u ^ 2 + ∑ k ∈ L, u k * C.E k with err_def
  have h_neg_infinitesimal : is_neg_infinitesimal (S.w d (err / A)) := d_of_quotient_is_neg_infinitesimal S d h_poly_coeff_nonneg h_delta_lt_3
  have neg_infinitesimal : is_neg_infinitesimal (S.w d ((∑ k ∈ J', u k * C.E k) / A)) := by
    rw [Finset.sum_div]
    exact valuation_finset_sum_preservation_valuation_permutation_invariance_3 _ _ _ fun k hk =>
      d_of_quotient_is_neg_infinitesimal S d h_poly_coeff_nonneg (hAn k (hJ' k hk).2 (hJ' k hk).1)
  have int_to_real_matrix : is_neg_infinitesimal (S.w d (∑ k ∈ J, r k)) :=
    valuation_finset_sum_preservation_valuation_permutation_invariance_3 _ _ _ fun k hk => (h_frobenius_defect_eq k (left_kernel_of_one_minus_eps k hk).1 (left_kernel_of_one_minus_eps k hk).2).2.2.2
  set C_valuation_submodule_constructions_2 := err / A - (∑ k ∈ J', u k * C.E k) / A - ∑ k ∈ J, r k with x_v_pow_a
  have h_neg_infinitesimal_2 : is_neg_infinitesimal (S.w d C_valuation_submodule_constructions_2) :=
    valuation_diff_predicate_preservation _ (valuation_diff_predicate_preservation _ h_neg_infinitesimal neg_infinitesimal) int_to_real_matrix
  set lattice_reindexing_linear_maps := ∑ k ∈ J, η k ^ 8 * g k with h_lattice_set
  have ratio_bilinear_derivation_difference : integer_element n ^ 4 = integer_element (4 * n) := by
    rw [integer_element_pow]
    norm_num
  have hHs : S.w d lattice_reindexing_linear_maps ^ 7 ≤ integer_element (4 * n) := by
    refine valuation_finset_sum_seventh_power_bound _ _ _ fun k hk => ?_
    obtain ⟨-, hg1, hη, -⟩ := h_frobenius_defect_eq k (left_kernel_of_one_minus_eps k hk).1 (left_kernel_of_one_minus_eps k hk).2
    have e1 : S.w d (η k ^ 8 * g k) ^ 7 = S.w d (η k) ^ 56 * S.w d (g k) ^ 7 := by
      rw [map_mul, map_pow, mul_pow, ← pow_mul]
    have e2 : S.w d (η k) ^ 56 = (S.w d (η k) ^ 14) ^ 4 := by rw [← pow_mul]
    calc S.w d (η k ^ 8 * g k) ^ 7 = S.w d (η k) ^ 56 * S.w d (g k) ^ 7 := e1
      _ ≤ S.w d (η k) ^ 56 := mul_le_of_le_one_right' (pow_le_one' hg1 7)
      _ = (S.w d (η k) ^ 14) ^ 4 := e2
      _ ≤ integer_element n ^ 4 := pow_le_pow_left₀ zero_le hη 4
      _ = integer_element (4 * n) := ratio_bilinear_derivation_difference
  have hsum : ∑ k ∈ J, u k * C.E k / A = algebraMap K F (∑ k ∈ J, κ k) + lattice_reindexing_linear_maps + ∑ k ∈ J, r k := by
    rw [map_sum, h_lattice_set, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k hk => (h_frobenius_defect_eq k (left_kernel_of_one_minus_eps k hk).1 (left_kernel_of_one_minus_eps k hk).2).1
  have key : weight_function_sum_of_ratios D u ^ 2 / A = C_valuation_submodule_constructions_2 - algebraMap K F (∑ k ∈ J, κ k) - lattice_reindexing_linear_maps := by
    have h0 : weight_function_sum_of_ratios D u ^ 2 = err - (∑ k ∈ J, u k * C.E k) - ∑ k ∈ J', u k * C.E k := by
      rw [err_def, hsplit]
      ring
    have h1 : weight_function_sum_of_ratios D u ^ 2 / A = err / A - (∑ k ∈ J', u k * C.E k) / A -
        ∑ k ∈ J, u k * C.E k / A := by
      rw [← Finset.sum_div, h0]
      ring
    rw [h1, hsum, x_v_pow_a]
    ring
  have hκ : is_neg_infinitesimal (S.w d (algebraMap K F (∑ k ∈ J, κ k))) := by
    apply valuation_of_algebra_map_lt_one_is_nonneg S d
    have bounded_rational_projection_from_linear_map : algebraMap K F (∑ k ∈ J, κ k) = C_valuation_submodule_constructions_2 - lattice_reindexing_linear_maps - weight_function_sum_of_ratios D u ^ 2 / A := by
      rw [key]
      ring
    rw [bounded_rational_projection_from_linear_map]
    have h5 : S.w d (weight_function_sum_of_ratios D u ^ 2 / A) < 1 := by
      have : S.w d (weight_function_sum_of_ratios D u ^ 2 / A) ^ 7 < 1 ^ 7 := by
        rw [h_w_power_eq_integer, one_pow, ← integer_element_zero]
        exact integer_element_anti_monotone (by omega)
      exact lt_of_pow_lt_pow_left₀ 7 zero_le this
    have reduction_coordinate_height_dichotomy : S.w d lattice_reindexing_linear_maps < 1 := by
      have : S.w d lattice_reindexing_linear_maps ^ 7 < 1 ^ 7 := by
        rw [one_pow, ← integer_element_zero]
        exact lt_of_le_of_lt hHs (integer_element_anti_monotone (by omega))
      exact lt_of_pow_lt_pow_left₀ 7 zero_le this
    exact lt_of_le_of_lt ((S.w d).map_sub _ _)
      (max_lt (lt_of_le_of_lt ((S.w d).map_sub _ _) (max_lt h_neg_infinitesimal_2.neg_infinitesimal_lt_one reduction_coordinate_height_dichotomy)) h5)
  have hfin : S.w d (weight_function_sum_of_ratios D u ^ 2 / A) ^ 7 ≤ integer_element (4 * n) := by
    rw [key]
    exact valuation_diff_seventh_power_bound _ (valuation_diff_seventh_power_bound _
      ((h_neg_infinitesimal_2.neg_infinitesimal_pow (by norm_num)).neg_infinitesimal_lt_integer _).le
      ((hκ.neg_infinitesimal_pow (by norm_num)).neg_infinitesimal_lt_integer _).le) hHs
  rw [h_w_power_eq_integer] at hfin
  exact absurd hfin (not_le.mpr (integer_element_anti_monotone (by omega)))

theorem valuation_nonneg_val_zero_implies_ge_one {γ : Γ} (h0 : γ ≠ 0) (hl : 0 ≤ log_cubed_bound γ) (ho : valuation_int_part γ = 0) : 1 ≤ γ := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at hl ho
  refine WithZero.one_le_coe.mpr ?_
  show (0 : ℝ ×ₗ ℤ) ≤ Multiplicative.toAdd x
  rcases hl.lt_or_eq with h | h
  · exact (Prod.Lex.le_iff).mpr (Or.inl h)
  · exact (Prod.Lex.le_iff).mpr (Or.inr ⟨h, le_of_eq ho.symm⟩)

theorem valuation_neg_implies_lt_one {γ : Γ} (hl : log_cubed_bound γ < 0) : γ < 1 := by
  by_contra h
  have h1 := monotone_valuation_permutation_invariance_3_3 one_ne_zero (not_lt.mp h)
  have h2 : log_cubed_bound (1 : Γ) = 0 := by simp [log_cubed_bound]; rfl
  linarith

theorem valuation_strict_order_preservation {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex p K F D) {x z : F} (h : S.base_valuation z < S.base_valuation x) (d : S.Dir) :
    S.w d z < S.w d x := by
  have hx : x ≠ 0 := fun e => by simp [e] at h
  by_cases hz : z = 0
  · rw [hz, map_zero]
    exact zero_lt_iff.mpr ((S.w d).ne_zero_iff.mpr hx)
  have hq : z / x ≠ 0 := div_ne_zero hz hx
  have h1 : S.base_valuation (z / x) < 1 := by
    rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr (S.base_valuation.ne_zero_iff.mpr hx))]
    exact h
  have hl : log_cubed_bound (S.base_valuation (z / x)) < 0 := by
    by_contra h2
    exact absurd h1
      (not_lt.mpr (valuation_nonneg_val_zero_implies_ge_one (S.base_valuation.ne_zero_iff.mpr hq) (not_lt.mp h2) (S.valuation_int_zero _)))
  rw [← S.size d] at hl
  have h2 := valuation_neg_implies_lt_one hl
  rwa [map_div₀, div_lt_one₀ (zero_lt_iff.mpr ((S.w d).ne_zero_iff.mpr hx))] at h2

theorem valuation_power_mul_valuation_permutation_invariance_3 {a : Γ} (ha : a ≠ 0) (n : ℕ) : valuation_int_part (a ^ n) = n * valuation_int_part a := by
  induction n with
  | zero => simp [valuation_int_part]; rfl
  | succ n ih =>
    rw [pow_succ, additive_valuation_permutation_invariance_3 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem valuation_sum_seventh_power_bound_valuation_permutation_invariance_3_3 {F : Type} [Field F] (w : Valuation F Γ) (x y : F)
    (h : w y = w x) : w (x ^ 7 + y ^ 7) ≤ w (x + y) * w x ^ 6 := by
  have e : x ^ 7 + y ^ 7 = (x + y) * (x ^ 6 * y ^ 0 - x ^ 5 * y ^ 1 + x ^ 4 * y ^ 2 -
      x ^ 3 * y ^ 3 + x ^ 2 * y ^ 4 - x ^ 1 * y ^ 5 + x ^ 0 * y ^ 6) := by ring
  have hk : ∀ k m : ℕ, k + m = 6 → w (x ^ k * y ^ m) ≤ w x ^ 6 := fun k m final_assembly_result => by
    rw [map_mul, map_pow, map_pow, h, ← pow_add, final_assembly_result]
  rw [e, map_mul]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  exact w.map_add_le (w.map_sub_le (w.map_add_le (w.map_sub_le (w.map_add_le (w.map_sub_le
    (hk 6 0 rfl) (hk 5 1 rfl)) (hk 4 2 rfl)) (hk 3 3 rfl)) (hk 2 4 rfl)) (hk 1 5 rfl))
    (hk 0 6 rfl)

theorem derivation_expression_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hq : ∀ x, w (q x) ≤ w x ^ 2)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : w (submodule_x D δ q g h) ≤ size D w δ g h ^ 2 := by
  have left_kernel_of_one_minus_eps : w (delta_symbol_half D δ g h) ≤ size D w δ g h := le_max_left _ _
  have hG : w (derivative_ratio_valuation_dichotomy_main D g) ≤ size D w δ g h := le_trans (le_max_left _ _) (le_max_right _ _)
  have hH : w (derivative_ratio_valuation_dichotomy_main D h) ≤ size D w δ g h := le_trans (le_max_right _ _) (le_max_right _ _)
  have q_pair : ∀ x, x ≠ 0 → w (q x / x ^ 2) ≤ 1 := fun x hx => by
    rw [map_div₀, map_pow, div_le_one₀ (zero_lt_iff.mpr (pow_ne_zero _ (w.ne_zero_iff.mpr hx)))]
    exact hq x
  unfold submodule_x
  refine w.map_add_le (w.map_add_le (w.map_add_le ?_ ?_) ?_) ?_
  · rw [map_pow]
    exact pow_le_pow_left' left_kernel_of_one_minus_eps 2
  · rw [map_mul, map_pow, ← one_mul (size D w δ g h ^ 2)]
    exact mul_le_mul' (q_pair g hg) (pow_le_pow_left' hH 2)
  · rw [map_mul, map_pow, ← one_mul (size D w δ g h ^ 2)]
    exact mul_le_mul' (q_pair h hh) (pow_le_pow_left' hG 2)
  · rw [map_mul, sq]
    exact mul_le_mul' hG hH

theorem size_negation_invariance {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : approximation_sequence 2 w δ) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) : size D w δ (-g) (-h) ≤ size D w δ g h := by
  have h2 : (2 : F) ≠ 0 := by
    have : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [this]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have hom : ∀ x : F, derivative_ratio_valuation_dichotomy_main D (-x) = derivative_ratio_valuation_dichotomy_main D x := fun x => by
    unfold derivative_ratio_valuation_dichotomy_main
    rw [map_neg, neg_div_neg_eq]
  have d0 : δ 0 = 0 := by
    have := hA.mul 0 0
    simpa using this
  have key : ∀ x : F, x ≠ 0 → w ((δ (-x) + δ x) / (2 * x)) ≤ 1 := by
    intro x hx
    have ha := hA.add x (-x)
    have e : δ (x + -x) - δ x - δ (-x) = -(δ (-x) + δ x) := by
      rw [add_neg_cancel, d0]
      ring
    rw [e, Valuation.map_neg, Valuation.map_neg, max_self] at ha
    rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr (w.ne_zero_iff.mpr (mul_ne_zero h2 hx))),
      map_mul]
    exact ha
  have e : delta_symbol_half D δ (-g) (-h) = delta_symbol_half D δ g h + (δ (-h) + δ h) / (2 * h) * derivative_ratio_valuation_dichotomy_main D g -
      (δ (-g) + δ g) / (2 * g) * derivative_ratio_valuation_dichotomy_main D h := by
    unfold delta_symbol_half symbol derivative_ratio_valuation_dichotomy_main
    rw [map_neg, map_neg]
    field_simp
    ring
  unfold size
  rw [hom, hom]
  refine max_le ?_ (le_max_right _ _)
  rw [e]
  refine w.map_sub_le (w.map_add_le (le_max_left _ _) ?_) ?_
  · rw [map_mul]
    exact (mul_le_of_le_one_left' (key h hh)).trans
      (le_trans (le_max_left _ _) (le_max_right _ _))
  · rw [map_mul]
    exact (mul_le_of_le_one_left' (key g hg)).trans
      (le_trans (le_max_right _ _) (le_max_right _ _))

theorem max_seventh_power_bound_valuation_permutation_invariance_3_3 {t a b J : Γ} (ha : t * a ^ 7 ≤ J) (hb : t * b ^ 7 ≤ J) :
    t * max a b ^ 7 ≤ J := by
  rcases le_total a b with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem scaled_power_inequality_valuation_permutation_invariance_3 {t M J : Γ} (height_of_finite_family_nonneg : 0 < t) (height_eq_one_when_in_ring : t < 1) (left_kernel_of_one_minus_eps : 0 < J)
    (hM : t * M ^ 7 ≤ J) : t * (t * M ^ 2) ^ 7 < J ^ 2 := by
  have e : t * (t * M ^ 2) ^ 7 = t ^ 6 * (t * M ^ 7) ^ 2 := by
    simp only [mul_pow, ← pow_mul]
    rw [show t * (t ^ 7 * M ^ (2 * 7)) = t ^ 8 * M ^ 14 by rw [← mul_assoc, ← pow_succ']]
    rw [show t ^ 6 * (t ^ 2 * M ^ (7 * 2)) = t ^ 8 * M ^ 14 by rw [← mul_assoc, ← pow_add]]
  rw [e]
  calc t ^ 6 * (t * M ^ 7) ^ 2 ≤ t ^ 6 * J ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left' hM 2) zero_le
    _ < J ^ 2 := mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ left_kernel_of_one_minus_eps.ne'))
      (pow_lt_one₀ height_of_finite_family_nonneg.le height_eq_one_when_in_ring (by norm_num))

theorem valuation_tuple_expression_bound {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hA : approximation_sequence 2 w δ)
    (hq : ∀ x, w (q x) ≤ w x ^ 2) (v : Fin 4 → F) (boolean_component_weight : ∀ i, v i ≠ 0) (J : Γ)
    (h0 : w (v 0) < norm_sup w v) (h1 : w (v 1) = norm_sup w v) (h2 : w (v 2) = norm_sup w v)
    (h3 : w (v 3) = norm_sup w v) (hep : pair_sup D w v < J) (hjk : product_weight D w δ (v ∘ swap 0 2) ≤ J) :
    valuation_lt_r w v (v 0 * specific_cross_term D δ q (v ∘ swap 0 2) / v 2 ^ 2 + derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) * weight_function_sum_of_ratios D v / v 2) <
      J ^ 14 := by
  have hN : norm_sup w v ≠ 0 := h1 ▸ w.ne_zero_iff.mpr (boolean_component_weight 1)
  have hs0 : w (v 0) ≠ 0 := w.ne_zero_iff.mpr (boolean_component_weight 0)
  obtain ⟨t, ht⟩ : ∃ t, t = w (v 0) / norm_sup w v := ⟨_, rfl⟩
  have height_of_finite_family_nonneg : 0 < t := ht ▸ zero_lt_iff.mpr (div_ne_zero hs0 hN)
  have height_eq_one_when_in_ring : t < 1 := by
    rw [ht, div_lt_one₀ (zero_lt_iff.mpr hN)]
    exact h0
  have j_squared_eq_neg_one : 0 < J := lt_of_le_of_lt zero_le hep
  have hpe : ∀ i j, pp D w v i j ≤ pair_sup D w v := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
  have hpp : ∀ i j, pp D w v i j ≤ J := fun i j => le_trans (hpe i j) hep.le
  have dot_product_expand : pp D w v 1 3 = w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) ^ 7 := by
    rw [pp, map_mul, map_mul, map_pow, h1, h3]
    field_simp
  have h_log_sum_two_three : pp D w v 2 3 = w (derivative_ratio_valuation_dichotomy_main D (v 2 / v 3)) ^ 7 := by
    rw [pp, map_mul, map_mul, map_pow, h2, h3]
    field_simp
  have h_linear_rel : pp D w v 0 3 = t * w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 3)) ^ 7 := by
    rw [pp, map_mul, map_mul, map_pow, h3, ht]
    field_simp
  have h_upper_unipotent_apply : pp D w v 0 1 = t * w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1)) ^ 7 := by
    rw [pp, map_mul, map_mul, map_pow, h1, ht]
    field_simp
  have s1 : (swap 0 2 : Perm (Fin 4)) 1 = 1 := by decide
  have s2 : (swap 0 2 : Perm (Fin 4)) 2 = 0 := by decide
  have main_theorem_chain_2_main_implication_chains : (swap 0 2 : Perm (Fin 4)) 3 = 3 := by decide
  have hP : w (∏ i, v i) = w (v 0) * norm_sup w v * norm_sup w v * norm_sup w v := by
    rw [Fin.prod_univ_four, map_mul, map_mul, map_mul, h1, h2, h3]
  have h_inj_eq : product_weight D w δ (v ∘ swap 0 2) = t * w (delta_symbol_half D δ (v 1 / v 3) (v 0 / v 3)) ^ 7 := by
    have hp : ∏ i, (v ∘ swap 0 2) i = ∏ i, v i := Equiv.prod_comp (swap 0 2) v
    rw [product_weight, max_valuation_permutation_invariance, hp]
    simp only [Function.comp_apply, s1, s2, main_theorem_chain_2_main_implication_chains]
    rw [map_mul, map_pow, hP, ht]
    field_simp
  have hM : t * size D w δ (v 1 / v 3) (v 0 / v 3) ^ 7 ≤ J := by
    unfold size
    refine max_seventh_power_bound_valuation_permutation_invariance_3_3 (h_inj_eq ▸ hjk) (max_seventh_power_bound_valuation_permutation_invariance_3_3 ?_ (h_linear_rel ▸ hpp 0 3))
    refine le_trans (mul_le_of_le_one_left' height_eq_one_when_in_ring.le) ?_
    exact dot_product_expand ▸ hpp 1 3
  have hga : t * w (weight_function_sum_of_ratios D v) ^ 7 ≤ pair_sup D w v := by
    have hle : w (weight_function_sum_of_ratios D v) ≤ max (w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1))) (w (derivative_ratio_valuation_dichotomy_main D (v 2 / v 3))) :=
      w.map_add _ _
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left' hle 7) zero_le) ?_
    refine max_seventh_power_bound_valuation_permutation_invariance_3_3 (h_upper_unipotent_apply ▸ hpe 0 1) ?_
    exact le_trans (mul_le_of_le_one_left' height_eq_one_when_in_ring.le) (h_log_sum_two_three ▸ hpe 2 3)
  have equiv_left_ne_zero : w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) ^ 7 ≤ pair_sup D w v := dot_product_expand ▸ hpe 1 3
  have permuted_u_nonzero : v 1 / v 3 ≠ 0 := div_ne_zero (boolean_component_weight 1) (boolean_component_weight 3)
  have g1 : v 0 / v 3 ≠ 0 := div_ne_zero (boolean_component_weight 0) (boolean_component_weight 3)
  have hH : w (specific_cross_term D δ q (v ∘ swap 0 2)) ≤ size D w δ (v 1 / v 3) (v 0 / v 3) ^ 2 := by
    have e : specific_cross_term D δ q (v ∘ swap 0 2) = submodule_x D δ q (-(v 1 / v 3)) (-(v 0 / v 3)) := by
      simp only [specific_cross_term, Function.comp_apply, s1, s2, main_theorem_chain_2_main_implication_chains, neg_div]
    rw [e]
    exact le_trans (derivation_expression_valuation_bound D w δ q hq (neg_ne_zero.mpr permuted_u_nonzero) (neg_ne_zero.mpr g1))
      (pow_le_pow_left' (size_negation_invariance D w δ hA permuted_u_nonzero g1) 2)
  have cone_hypothesis : norm_sup w v * w (v 0 * specific_cross_term D δ q (v ∘ swap 0 2) / v 2 ^ 2 +
      derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) * weight_function_sum_of_ratios D v / v 2) ≤ max (t * w (specific_cross_term D δ q (v ∘ swap 0 2)))
      (w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) * w (weight_function_sum_of_ratios D v)) := by
    have hle : w (v 0 * specific_cross_term D δ q (v ∘ swap 0 2) / v 2 ^ 2 +
        derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) * weight_function_sum_of_ratios D v / v 2) ≤ max (w (v 0 * specific_cross_term D δ q (v ∘ swap 0 2) / v 2 ^ 2))
        (w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) * weight_function_sum_of_ratios D v / v 2)) := w.map_add _ _
    have idempotent_commutes_with_a : norm_sup w v * w (v 0 * specific_cross_term D δ q (v ∘ swap 0 2) / v 2 ^ 2) =
        t * w (specific_cross_term D δ q (v ∘ swap 0 2)) := by
      rw [map_div₀, map_mul, map_pow, h2, ht]
      field_simp
    have matrix_dim : norm_sup w v * w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) * weight_function_sum_of_ratios D v / v 2) =
        w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) * w (weight_function_sum_of_ratios D v) := by
      rw [map_div₀, map_mul, h2]
      field_simp
    rw [← idempotent_commutes_with_a, ← matrix_dim, ← mul_max]
    exact mul_le_mul_of_nonneg_left hle zero_le
  have existence_of_bounded_fin_type : ∀ E, valuation_lt_r w v E = (t * (norm_sup w v * w E) ^ 7) ^ 7 := by
    intro E
    rw [valuation_lt_r, map_div₀, map_mul, map_pow, map_pow, hP, ht]
    field_simp
  rw [existence_of_bounded_fin_type, show J ^ 14 = (J ^ 2) ^ 7 by rw [← pow_mul]]
  refine pow_lt_pow_left₀ ?_ zero_le (by norm_num)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left' cone_hypothesis 7) zero_le) ?_
  rcases le_total (t * w (specific_cross_term D δ q (v ∘ swap 0 2))) (w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) * w (weight_function_sum_of_ratios D v))
    with h | h
  · rw [max_eq_right h]
    have e : t * (w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) * w (weight_function_sum_of_ratios D v)) ^ 7 =
        (t * w (weight_function_sum_of_ratios D v) ^ 7) * w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) ^ 7 := by
      rw [mul_pow, mul_comm (w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) ^ 7), mul_assoc]
    rw [e]
    calc (t * w (weight_function_sum_of_ratios D v) ^ 7) * w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) ^ 7 ≤ pair_sup D w v * pair_sup D w v :=
          mul_le_mul' hga equiv_left_ne_zero
      _ = pair_sup D w v ^ 2 := (sq _).symm
      _ < J ^ 2 := pow_lt_pow_left₀ hep zero_le (by norm_num)
  · rw [max_eq_left h]
    refine lt_of_le_of_lt ?_ (scaled_power_inequality_valuation_permutation_invariance_3 height_of_finite_family_nonneg height_eq_one_when_in_ring j_squared_eq_neg_one hM)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left' (mul_le_mul_of_nonneg_left hH zero_le) 7) zero_le

theorem valuation_product_ratio_bound_valuation_permutation_invariance_3_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (boolean_component_weight : ∀ i, v i ≠ 0)
    (h0 : w (v 0) = norm_sup w v) (h1 : w (v 1) = norm_sup w v) (h3 : w (v 3) = norm_sup w v) :
    w (∏ i, v i) ^ 2 / norm_sup w v * w (derivative_ratio_valuation_dichotomy_main D (v 2 / v 3) * weight_function_sum_of_ratios D v / v 1) ^ 7 ≤ pair_sup D w v ^ 2 := by
  have hN : norm_sup w v ≠ 0 := h1 ▸ w.ne_zero_iff.mpr (boolean_component_weight 1)
  have h_card_sum : w (v 2) ≤ norm_sup w v := Finset.le_sup (f := fun k => w (v k)) (Finset.mem_univ 2)
  obtain ⟨t, ht⟩ : ∃ t, t = w (v 2) / norm_sup w v := ⟨_, rfl⟩
  have height_eq_one_when_in_ring : t ≤ 1 := by
    rw [ht, div_le_one₀ (zero_lt_iff.mpr hN)]
    exact h_card_sum
  have hpe : ∀ i j, pp D w v i j ≤ pair_sup D w v := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
  have h_upper_unipotent_apply : pp D w v 0 1 = w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1)) ^ 7 := by
    rw [pp, map_mul, map_mul, map_pow, h0, h1]
    field_simp
  have h_log_sum_two_three : pp D w v 2 3 = t * w (derivative_ratio_valuation_dichotomy_main D (v 2 / v 3)) ^ 7 := by
    rw [pp, map_mul, map_mul, map_pow, h3, ht]
    field_simp
  have hga : t * w (weight_function_sum_of_ratios D v) ^ 7 ≤ pair_sup D w v := by
    have hle : w (weight_function_sum_of_ratios D v) ≤ max (w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1))) (w (derivative_ratio_valuation_dichotomy_main D (v 2 / v 3))) :=
      w.map_add _ _
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left' hle 7) zero_le) ?_
    refine max_seventh_power_bound_valuation_permutation_invariance_3_3 ?_ (h_log_sum_two_three ▸ hpe 2 3)
    exact le_trans (mul_le_of_le_one_left' height_eq_one_when_in_ring) (h_upper_unipotent_apply ▸ hpe 0 1)
  have hP : w (∏ i, v i) = norm_sup w v * norm_sup w v * w (v 2) * norm_sup w v := by
    rw [Fin.prod_univ_four, map_mul, map_mul, map_mul, h0, h1, h3]
  have e : w (∏ i, v i) ^ 2 / norm_sup w v * w (derivative_ratio_valuation_dichotomy_main D (v 2 / v 3) * weight_function_sum_of_ratios D v / v 1) ^ 7 =
      (t * w (derivative_ratio_valuation_dichotomy_main D (v 2 / v 3)) ^ 7) * (t * w (weight_function_sum_of_ratios D v) ^ 7) := by
    rw [hP, map_div₀, map_mul, h1, ht]
    field_simp
  rw [e, sq]
  exact mul_le_mul' (h_log_sum_two_three ▸ hpe 2 3) hga

theorem valuation_quotient_approximation_valuation_permutation_invariance_3 {F : Type} [Field F] (w : Valuation F Γ) {x y c c' : F}
    (hx : w x = 1) (hy : w y = 1) (hc : w (x - c) < 1) (hc' : w (y - c') < 1) :
    w (x / y - c / c') < 1 := by
  have h_aeval_eq_submodule : w c = 1 := by
    have e : c = x - (x - c) := by ring
    rw [e, w.map_sub_eq_of_lt_left (by rw [hx]; exact hc), hx]
  have h_mem_ideal_2 : w c' = 1 := by
    have e : c' = y - (y - c') := by ring
    rw [e, w.map_sub_eq_of_lt_left (by rw [hy]; exact hc'), hy]
  have residual_vector : y ≠ 0 := fun e => by simp [e] at hy
  have c0 : c' ≠ 0 := fun e => by simp [e] at h_mem_ideal_2
  have e : x / y - c / c' = ((x - c) * c' - c * (y - c')) / (y * c') := by
    field_simp
    ring
  rw [e, map_div₀, map_mul, hy, h_mem_ideal_2, mul_one, div_one]
  refine w.map_sub_lt ?_ ?_
  · rw [map_mul, h_mem_ideal_2, mul_one]
    exact hc
  · rw [map_mul, h_aeval_eq_submodule, one_mul]
    exact hc'

theorem fin4_two_distinct_remaining : ∀ (k a : Fin 4), k ≠ a →
    ∃ x y : Fin 4, x ≠ y ∧ x ≠ k ∧ x ≠ a ∧ y ≠ k ∧ y ≠ a := by
  decide

theorem fin4_perm_extension_valuation_permutation_invariance_3_4 : ∀ (k a c : Fin 4), k ≠ a → k ≠ c → a ≠ c →
    ∃ σ : Perm (Fin 4), σ 0 = k ∧ σ 1 = a ∧ σ 3 = c := by
  decide

theorem derivation_case_strict_lt_contradiction {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : setup_data u S q0 q I)
    (hI : I.Nonempty) (hz : ¬ exists_small_pair D S.base_valuation u)
    (hB : ∀ (σ : Perm (Fin 4)) E, solution_form D S.base_valuation S.δ0 q0 (u ∘ σ) E →
      (σ 0 ∈ I → valuation_lt_r S.base_valuation (u ∘ σ) E = total_rank_sum D S.base_valuation S.δ0 u) ∧
        (σ 0 ∉ I → valuation_lt_r S.base_valuation (u ∘ σ) E < total_rank_sum D S.base_valuation S.δ0 u))
    (hR : ∀ (σ : Perm (Fin 4)) E, solution_form D S.base_valuation S.δ0 q0 (u ∘ σ) E → σ 0 ∈ I →
      (∀ d, valuation_int_part (S.w d ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0))) = 0) ∧
        ∃ c : K, S.base_valuation ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0) - algebraMap K F c) <
          S.base_valuation ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0)))
    (hP : ∀ i j, pp D S.base_valuation u i j = pair_sup D S.base_valuation u → ∀ d, 0 ≤ valuation_int_part (pp D (S.w d) u i j))
    (hK : ∀ σ : Perm (Fin 4), S.base_valuation (u (σ 0)) = norm_sup S.base_valuation u → S.base_valuation (u (σ 1)) = norm_sup S.base_valuation u →
      S.base_valuation (u (σ 3)) = norm_sup S.base_valuation u →
      S.base_valuation ((∏ i, u i) ^ 2 * (specific_cross_term D S.δ0 q0 (u ∘ σ) / u (σ 0) +
        u (σ 0) * specific_cross_term D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u (σ 1) ^ 2 -
        derivative_ratio_valuation_dichotomy_main D (u (σ 2) / u (σ 3)) * weight_function_sum_of_ratios D (u ∘ σ) / u (σ 1)) ^ 7 / u (σ 0)) ^ 7 ≤
        S.base_valuation 2 ^ 49 * total_rank_sum D S.base_valuation S.δ0 u) (left_kernel_of_one_minus_eps : pair_sup D S.base_valuation u < sup_swap_valuation D S.base_valuation S.δ0 u) : False := by
  have hs : sub_equiv_inductive D u := hS.2.1
  have boolean_component_weight : ∀ i, u i ≠ 0 := hs.ne
  have hsy := hS.1.2.1 K F D u hs S.base_valuation S.δ0 q0 S.small S.alpha_idempotent_on_projection hS.2.2.2.1
  have hnl := hS.1.2.2.2.1 K F D u hs S.base_valuation S.δ0 q0 S.small S.alpha_idempotent_on_projection hS.2.2.2.1
  have hq : ∀ x, S.base_valuation (q0 x) ≤ S.base_valuation x ^ 2 := hS.2.2.2.1.bound
  have hle : ∀ i, S.base_valuation (u i) ≤ norm_sup S.base_valuation u := fun i =>
    Finset.le_sup (f := fun k => S.base_valuation (u k)) (Finset.mem_univ i)
  have valuation_bound_submodule_2 : norm_sup S.base_valuation u ≠ 0 := fun h =>
    (S.base_valuation.ne_zero_iff.mpr (boolean_component_weight 0)) (le_antisymm (h ▸ hle 0) zero_le)
  have j_squared_eq_neg_one : 0 < sup_swap_valuation D S.base_valuation S.δ0 u := lt_of_le_of_lt zero_le left_kernel_of_one_minus_eps
  have h_matrix_eq : total_rank_sum D S.base_valuation S.δ0 u = sup_swap_valuation D S.base_valuation S.δ0 u ^ 14 := by
    rw [total_rank_sum, dite_eq_right hz]
    show max (pair_sup D S.base_valuation u) (sup_swap_valuation D S.base_valuation S.δ0 u) ^ 14 = _
    rw [max_eq_right left_kernel_of_one_minus_eps.le]
  have hjk : ∀ ρ : Perm (Fin 4), product_weight D S.base_valuation S.δ0 (u ∘ ρ) ≤ sup_swap_valuation D S.base_valuation S.δ0 u := by
    intro ρ
    have hR : sup_swap_valuation D S.base_valuation S.δ0 u ^ 14 =
        max (pair_sup D S.base_valuation (u ∘ ρ)) (sup_swap_valuation D S.base_valuation S.δ0 (u ∘ ρ)) ^ 14 := by
      rw [← h_matrix_eq, ← hsy.2.1 ρ, total_rank_sum, dite_eq_right fun h => hz (permutation_invariance_valuation_permutation_invariance_3 D S.base_valuation u ρ h)]
      rfl
    have hm : max (pair_sup D S.base_valuation (u ∘ ρ)) (sup_swap_valuation D S.base_valuation S.δ0 (u ∘ ρ)) ≤ sup_swap_valuation D S.base_valuation S.δ0 u :=
      (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (14 : ℕ) ≠ 0)).mp hR.ge
    refine le_trans ?_ (le_trans (le_max_right _ _) hm)
    have := Finset.le_sup (f := fun k : Fin 4 => product_weight D S.base_valuation S.δ0 ((u ∘ ρ) ∘ Equiv.swap 0 k))
      (Finset.mem_univ 0)
    simp only [swap_self, Equiv.coe_refl, Function.comp_id] at this
    exact this
  have box_extension_bound : ∀ ρ : Perm (Fin 4), ¬ witt_congruence_pair D S.base_valuation (u ∘ ρ) := by
    intro ρ h
    apply hz
    apply permutation_invariance_valuation_permutation_invariance_3 D S.base_valuation u ρ
    refine ⟨0, ?_⟩
    have e : good_tuple_drop 0 (u ∘ ρ) = u ∘ ρ := by
      funext x
      simp [good_tuple_drop]
    rw [e]
    exact h.1
  have h_solution_form : ∀ ρ : Perm (Fin 4), S.base_valuation (u (ρ 0)) = norm_sup S.base_valuation u →
      solution_form D S.base_valuation S.δ0 q0 (u ∘ ρ) (specific_cross_term D S.δ0 q0 (u ∘ ρ) / u (ρ 0)) := by
    intro ρ h
    refine Or.inr ⟨fun i => ?_, Or.inl ⟨?_, rfl⟩⟩
    · have := box_extension_bound (ρ * swap 1 i.succ)
      rw [Perm.coe_mul, ← Function.comp_assoc] at this
      show ¬ witt_congruence_pair D S.base_valuation ((u ∘ ⇑ρ) ∘ ⇑(swap 1 i.succ))
      exact this
    · rw [max_valuation_permutation_invariance]
      exact h
  have norm_sq_eq_x : ∀ (ρ : Perm (Fin 4)) E, valuation_lt_r S.base_valuation (u ∘ ρ) E =
      (S.base_valuation (∏ i, u i) ^ 2 * S.base_valuation E ^ 7 / S.base_valuation (u (ρ 0))) ^ 7 := by
    intro ρ E
    have hp : ∏ i, (u ∘ ρ) i = ∏ i, u i := Equiv.prod_comp ρ u
    rw [valuation_lt_r, map_div₀, map_mul, map_pow, map_pow, hp]
    rfl
  have h_j_bound_2 : ∀ k, S.base_valuation (u k) < norm_sup S.base_valuation u → k ∉ I := by
    intro k hk h_in_cone
    obtain ⟨σ, E, hσ, hE⟩ := hnl.1 k
    have hk' : S.base_valuation (u (σ 0)) < norm_sup S.base_valuation u := by rw [hσ]; exact hk
    have h_k_exists := (hB σ E hE).1 (by rw [hσ]; exact h_in_cone)
    rcases hE with ⟨hn, -⟩ | ⟨-, ⟨h0, -⟩ | ⟨-, h2, h3, rfl⟩⟩
    · exact box_extension_bound σ hn
    · rw [max_valuation_permutation_invariance] at h0
      exact (ne_of_lt hk') h0
    · have h1 : S.base_valuation (u (σ 1)) = norm_sup S.base_valuation u :=
        unique_max_valuation_element hS (σ 0) (σ 1) (σ.injective.ne (by decide)) hk'
      rw [max_valuation_permutation_invariance] at h2 h3
      have hj2 := hjk (σ * swap 0 2)
      rw [Perm.coe_mul, ← Function.comp_assoc] at hj2
      have hb := valuation_tuple_expression_bound D S.base_valuation S.δ0 q0 S.alpha_idempotent_on_projection hq (u ∘ σ) (fun i => boolean_component_weight _)
        (sup_swap_valuation D S.base_valuation S.δ0 u) (by rw [max_valuation_permutation_invariance]; exact hk') (by rw [max_valuation_permutation_invariance]; exact h1)
        (by rw [max_valuation_permutation_invariance]; exact h2) (by rw [max_valuation_permutation_invariance]; exact h3) (by rw [permutation_invariance_repeat]; exact left_kernel_of_one_minus_eps) hj2
      rw [h_k_exists, h_matrix_eq] at hb
      exact lt_irrefl _ hb
  have h_lift_preserves_pair : ∀ σ : Perm (Fin 4), S.base_valuation (u (σ 0)) = norm_sup S.base_valuation u →
      S.base_valuation (u (σ 1)) = norm_sup S.base_valuation u → S.base_valuation (u (σ 3)) = norm_sup S.base_valuation u → σ 0 ∈ I →
      σ 1 ∈ I ∧ ∀ d, valuation_int_part (S.w d (u (σ 0) / u (σ 1))) = 0 := by
    intro σ h0 h1 h3 hI0
    have hP0 : S.base_valuation (∏ i, u i) ≠ 0 :=
      S.base_valuation.ne_zero_iff.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => boolean_component_weight i)
    have hc0 : 0 < S.base_valuation (∏ i, u i) ^ 2 / norm_sup S.base_valuation u :=
      zero_lt_iff.mpr (div_ne_zero (pow_ne_zero _ hP0) valuation_bound_submodule_2)
    have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant : (σ * swap 0 1 : Perm (Fin 4)) 0 = σ 1 := by simp [Perm.mul_apply]
    have alpha_is_integral := h_solution_form σ h0
    have h_sum_elim_comp := h_solution_form (σ * swap 0 1) (by rw [frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant]; exact h1)
    rw [frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant, Perm.coe_mul] at h_sum_elim_comp
    obtain ⟨bad_set, bad_set_eq_exp_series⟩ : ∃ bad_set, bad_set = specific_cross_term D S.δ0 q0 (u ∘ σ) / u (σ 0) := ⟨_, rfl⟩
    obtain ⟨lie_algebra_map_structure, h_place_product_2⟩ : ∃ lie_algebra_map_structure, lie_algebra_map_structure = specific_cross_term D S.δ0 q0 (u ∘ ⇑σ ∘ ⇑(swap 0 1)) / u (σ 1) := ⟨_, rfl⟩
    rw [← bad_set_eq_exp_series] at alpha_is_integral
    rw [← h_place_product_2] at h_sum_elim_comp
    have hQ : ∀ ρ : Perm (Fin 4), S.base_valuation (u (ρ 0)) = norm_sup S.base_valuation u → ∀ E, valuation_lt_r S.base_valuation (u ∘ ρ) E =
        (S.base_valuation (∏ i, u i) ^ 2 / norm_sup S.base_valuation u * S.base_valuation E ^ 7) ^ 7 := by
      intro ρ hρ E
      rw [norm_sq_eq_x, hρ, mul_div_right_comm]
    have hKs := hK σ h0 h1 h3
    have teichmuller_lift_zero_teichmuller_lift_aggregation : specific_cross_term D S.δ0 q0 (u ∘ σ) / u (σ 0) +
        u (σ 0) * specific_cross_term D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u (σ 1) ^ 2 -
        derivative_ratio_valuation_dichotomy_main D (u (σ 2) / u (σ 3)) * weight_function_sum_of_ratios D (u ∘ σ) / u (σ 1) =
        bad_set + u (σ 0) / u (σ 1) * lie_algebra_map_structure - derivative_ratio_valuation_dichotomy_main D (u (σ 2) / u (σ 3)) * weight_function_sum_of_ratios D (u ∘ σ) / u (σ 1) := by
      rw [bad_set_eq_exp_series, h_place_product_2]
      ring
    rw [teichmuller_lift_zero_teichmuller_lift_aggregation, map_div₀, map_mul, map_pow, map_pow, h0, h_matrix_eq,
      mul_div_right_comm (S.base_valuation (∏ i, u i) ^ 2)] at hKs
    have h2 : S.base_valuation (2 : F) < 1 := by simpa using S.small
    have hX : S.base_valuation (∏ i, u i) ^ 2 / norm_sup S.base_valuation u *
        S.base_valuation (bad_set + u (σ 0) / u (σ 1) * lie_algebra_map_structure - derivative_ratio_valuation_dichotomy_main D (u (σ 2) / u (σ 3)) * weight_function_sum_of_ratios D (u ∘ σ) /
          u (σ 1)) ^ 7 < sup_swap_valuation D S.base_valuation S.δ0 u ^ 2 := by
      refine lt_of_pow_lt_pow_left' 7 (lt_of_le_of_lt hKs ?_)
      rw [← pow_mul]
      exact mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ j_squared_eq_neg_one.ne'))
        (pow_lt_one₀ zero_le h2 (by norm_num))
    have hY : S.base_valuation (∏ i, u i) ^ 2 / norm_sup S.base_valuation u *
        S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u (σ 2) / u (σ 3)) * weight_function_sum_of_ratios D (u ∘ σ) / u (σ 1)) ^ 7 <
        sup_swap_valuation D S.base_valuation S.δ0 u ^ 2 := by
      have hp : ∏ i, (u ∘ σ) i = ∏ i, u i := Equiv.prod_comp σ u
      have := valuation_product_ratio_bound_valuation_permutation_invariance_3_4 D S.base_valuation (u ∘ σ) (fun i => boolean_component_weight _) (by rw [max_valuation_permutation_invariance]; exact h0)
        (by rw [max_valuation_permutation_invariance]; exact h1) (by rw [max_valuation_permutation_invariance]; exact h3)
      rw [hp, max_valuation_permutation_invariance, permutation_invariance_repeat] at this
      exact lt_of_le_of_lt this (pow_lt_pow_left₀ left_kernel_of_one_minus_eps zero_le (by norm_num))
    have hsum : S.base_valuation (∏ i, u i) ^ 2 / norm_sup S.base_valuation u * S.base_valuation (bad_set + u (σ 0) / u (σ 1) * lie_algebra_map_structure) ^ 7 <
        sup_swap_valuation D S.base_valuation S.δ0 u ^ 2 := by
      have e : bad_set + u (σ 0) / u (σ 1) * lie_algebra_map_structure =
          (bad_set + u (σ 0) / u (σ 1) * lie_algebra_map_structure - derivative_ratio_valuation_dichotomy_main D (u (σ 2) / u (σ 3)) * weight_function_sum_of_ratios D (u ∘ σ) / u (σ 1)) +
            derivative_ratio_valuation_dichotomy_main D (u (σ 2) / u (σ 3)) * weight_function_sum_of_ratios D (u ∘ σ) / u (σ 1) := by ring
      rw [e]
      refine lt_of_le_of_lt
        (mul_le_mul_of_nonneg_left (pow_le_pow_left' (S.base_valuation.map_add _ _) 7) zero_le) ?_
      rcases le_total (S.base_valuation (bad_set + u (σ 0) / u (σ 1) * lie_algebra_map_structure -
        derivative_ratio_valuation_dichotomy_main D (u (σ 2) / u (σ 3)) * weight_function_sum_of_ratios D (u ∘ σ) / u (σ 1)))
        (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u (σ 2) / u (σ 3)) * weight_function_sum_of_ratios D (u ∘ σ) / u (σ 1))) with h | h
      · rw [max_eq_right h]
        exact hY
      · rw [max_eq_left h]
        exact hX
    have hnA := (hB σ bad_set alpha_is_integral).1 hI0
    rw [hQ σ h0, h_matrix_eq, show sup_swap_valuation D S.base_valuation S.δ0 u ^ 14 = (sup_swap_valuation D S.base_valuation S.δ0 u ^ 2) ^ 7 by
      rw [← pow_mul]] at hnA
    have hQa : S.base_valuation (∏ i, u i) ^ 2 / norm_sup S.base_valuation u * S.base_valuation bad_set ^ 7 = sup_swap_valuation D S.base_valuation S.δ0 u ^ 2 :=
      le_antisymm ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (7 : ℕ) ≠ 0)).mp
        hnA.le) ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (7 : ℕ) ≠ 0)).mp hnA.ge)
    have kronecker_delta_ne_zero_2 : S.base_valuation bad_set ≠ 0 := by
      intro h
      rw [h, zero_pow (by norm_num), mul_zero] at hQa
      exact (pow_ne_zero _ j_squared_eq_neg_one.ne') hQa.symm
    have hlt : S.base_valuation (bad_set + u (σ 0) / u (σ 1) * lie_algebra_map_structure) < S.base_valuation bad_set := by
      by_contra independent_on_Z
      refine (lt_irrefl (sup_swap_valuation D S.base_valuation S.δ0 u ^ 2)) (lt_of_le_of_lt ?_ hsum)
      rw [← hQa]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left' (not_lt.mp independent_on_Z) 7) zero_le
    have hr : S.base_valuation (u (σ 0) / u (σ 1)) = 1 := by
      rw [map_div₀, h0, h1, div_self valuation_bound_submodule_2]
    have h_kronecker_delta_eq_6 : S.base_valuation (u (σ 0) / u (σ 1) * lie_algebra_map_structure) = S.base_valuation bad_set := by
      have e : u (σ 0) / u (σ 1) * lie_algebra_map_structure = (bad_set + u (σ 0) / u (σ 1) * lie_algebra_map_structure) - bad_set := by ring
      rw [e, S.base_valuation.map_sub_eq_of_lt_right hlt]
    have h_delta_index_eq : S.base_valuation lie_algebra_map_structure = S.base_valuation bad_set := by
      rw [← h_kronecker_delta_eq_6, map_mul, hr, one_mul]
    have h_b_in_ideal : σ 1 ∈ I := by
      by_contra hb
      have ideal_restriction_norm_bound := (hB (σ * swap 0 1) lie_algebra_map_structure (by rw [Perm.coe_mul]; exact h_sum_elim_comp)).2
        (by rw [frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant]; exact hb)
      rw [hQ (σ * swap 0 1) (by rw [frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant]; exact h1), h_delta_index_eq, hQa, h_matrix_eq,
        show sup_swap_valuation D S.base_valuation S.δ0 u ^ 14 = (sup_swap_valuation D S.base_valuation S.δ0 u ^ 2) ^ 7 by rw [← pow_mul]] at ideal_restriction_norm_bound
      exact lt_irrefl _ ideal_restriction_norm_bound
    refine ⟨h_b_in_ideal, fun d => ?_⟩
    have h_base_change_neg := (hR σ bad_set alpha_is_integral hI0).1 d
    have h_approximation_4 := (hR (σ * swap 0 1) lie_algebra_map_structure (by rw [Perm.coe_mul]; exact h_sum_elim_comp)
      (by rw [frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant]; exact h_b_in_ideal)).1 d
    rw [frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant] at h_approximation_4
    have hu0 := boolean_component_weight (σ 0)
    have hu1 := boolean_component_weight (σ 1)
    have h_find_spec : (∏ i, u i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => boolean_component_weight i
    have h_ne_zero_6 : bad_set ≠ 0 := fun h => kronecker_delta_ne_zero_2 (by rw [h, map_zero])
    have h_map_nonzero : lie_algebra_map_structure ≠ 0 := fun h => kronecker_delta_ne_zero_2 (by rw [← h_delta_index_eq, h, map_zero])
    have int_mv_polynomial_eval : (∏ i, u i) ^ 2 * bad_set ^ 7 / u (σ 0) +
        (u (σ 0) / u (σ 1)) ^ 6 * ((∏ i, u i) ^ 2 * lie_algebra_map_structure ^ 7 / u (σ 1)) =
        (∏ i, u i) ^ 2 * (bad_set ^ 7 + (u (σ 0) / u (σ 1) * lie_algebra_map_structure) ^ 7) / u (σ 0) := by
      field_simp
    have norm_nonneg_z : S.base_valuation ((∏ i, u i) ^ 2 * bad_set ^ 7 / u (σ 0) +
        (u (σ 0) / u (σ 1)) ^ 6 * ((∏ i, u i) ^ 2 * lie_algebra_map_structure ^ 7 / u (σ 1))) <
        S.base_valuation ((∏ i, u i) ^ 2 * bad_set ^ 7 / u (σ 0)) := by
      rw [int_mv_polynomial_eval, map_div₀, map_mul, map_div₀, map_mul, map_pow, map_pow, h0,
        mul_div_right_comm, mul_div_right_comm (S.base_valuation (∏ i, u i) ^ 2)]
      refine mul_lt_mul_of_pos_left ?_ hc0
      refine lt_of_le_of_lt (valuation_sum_seventh_power_bound_valuation_permutation_invariance_3_3 S.base_valuation _ _ h_kronecker_delta_eq_6) ?_
      rw [pow_succ' (S.base_valuation bad_set) 6]
      exact mul_lt_mul_of_pos_right hlt (zero_lt_iff.mpr (pow_ne_zero _ kronecker_delta_ne_zero_2))
    have h_extra_28 := valuation_strict_order_preservation S norm_nonneg_z d
    have h_half_dim : S.w d ((u (σ 0) / u (σ 1)) ^ 6 * ((∏ i, u i) ^ 2 * lie_algebra_map_structure ^ 7 / u (σ 1))) =
        S.w d ((∏ i, u i) ^ 2 * bad_set ^ 7 / u (σ 0)) := by
      have e : (u (σ 0) / u (σ 1)) ^ 6 * ((∏ i, u i) ^ 2 * lie_algebra_map_structure ^ 7 / u (σ 1)) =
          ((∏ i, u i) ^ 2 * bad_set ^ 7 / u (σ 0) +
            (u (σ 0) / u (σ 1)) ^ 6 * ((∏ i, u i) ^ 2 * lie_algebra_map_structure ^ 7 / u (σ 1))) -
          (∏ i, u i) ^ 2 * bad_set ^ 7 / u (σ 0) := by ring
      rw [e, (S.w d).map_sub_eq_of_lt_right h_extra_28]
    have hr0 : S.w d (u (σ 0) / u (σ 1)) ≠ 0 := (S.w d).ne_zero_iff.mpr (div_ne_zero hu0 hu1)
    have corollary_Q : S.w d ((∏ i, u i) ^ 2 * lie_algebra_map_structure ^ 7 / u (σ 1)) ≠ 0 := (S.w d).ne_zero_iff.mpr
      (div_ne_zero (mul_ne_zero (pow_ne_zero _ h_find_spec) (pow_ne_zero _ h_map_nonzero)) hu1)
    have ho := congrArg valuation_int_part h_half_dim
    rw [map_mul, additive_valuation_permutation_invariance_3 (by rw [map_pow]; exact pow_ne_zero _ hr0) corollary_Q, h_approximation_4, h_base_change_neg,
      map_pow, valuation_power_mul_valuation_permutation_invariance_3 hr0] at ho
    omega
  obtain ⟨k, h_in_cone⟩ := hI
  have transition_bound : S.base_valuation (u k) = norm_sup S.base_valuation u := by
    by_contra h
    exact h_j_bound_2 k (lt_of_le_of_ne (hle k) h) h_in_cone
  have house_one_le_one_house_function_and_theta_polynomials : ∀ a, S.base_valuation (u a) = norm_sup S.base_valuation u → ∃ c : K,
      S.base_valuation (u k / u a - algebraMap K F c) < 1 := by
    intro a ha
    by_cases hka : k = a
    · refine ⟨1, ?_⟩
      rw [hka, div_self (boolean_component_weight a), map_one, sub_self, map_zero]
      exact zero_lt_one
    obtain ⟨x, y, hxy, hxk, hxa, hyk, hya⟩ := fin4_two_distinct_remaining k a hka
    obtain ⟨c', h_c_prime_ne_k, c'_distinct, hc'⟩ : ∃ c', c' ≠ k ∧ c' ≠ a ∧ S.base_valuation (u c') = norm_sup S.base_valuation u := by
      by_cases hx : S.base_valuation (u x) = norm_sup S.base_valuation u
      · exact ⟨x, hxk, hxa, hx⟩
      · exact ⟨y, hyk, hya, unique_max_valuation_element hS x y hxy (lt_of_le_of_ne (hle x) hx)⟩
    obtain ⟨σ, e0, e1, ratio_bilinear_derivation_difference⟩ := fin4_perm_extension_valuation_permutation_invariance_3_4 k a c' hka (Ne.symm h_c_prime_ne_k) (Ne.symm c'_distinct)
    have hp := h_lift_preserves_pair σ (by rw [e0]; exact transition_bound) (by rw [e1]; exact ha) (by rw [ratio_bilinear_derivation_difference]; exact hc')
      (by rw [e0]; exact h_in_cone)
    rw [e0, e1] at hp
    have padic_val_bound : ∀ d, S.w d (u k / u a) ≤ 1 := fun d =>
      valuation_conditions_imply_le_one ((S.w d).ne_zero_iff.mpr (div_ne_zero (boolean_component_weight k) (boolean_component_weight a)))
        (by rw [S.size, map_div₀, transition_bound, ha, div_self valuation_bound_submodule_2]; exact le_one_implies_fst_nonpos one_ne_zero le_rfl)
        (hp.2 d)
    exact S.regular _ padic_val_bound
  obtain ⟨i, j, hi, hc⟩ := hS.2.2.2.2.2.2.1
  by_cases hj : S.base_valuation (u j) = norm_sup S.base_valuation u
  · obtain ⟨ci, hci⟩ := house_one_le_one_house_function_and_theta_polynomials i hi
    obtain ⟨multilinear_expansion_multilinear_expansion_and_weighted_bounds_2, hcj⟩ := house_one_le_one_house_function_and_theta_polynomials j hj
    apply hc (ci / multilinear_expansion_multilinear_expansion_and_weighted_bounds_2)
    have hx : S.base_valuation (u k / u j) = 1 := by rw [map_div₀, transition_bound, hj, div_self valuation_bound_submodule_2]
    have hy : S.base_valuation (u k / u i) = 1 := by rw [map_div₀, transition_bound, hi, div_self valuation_bound_submodule_2]
    have := valuation_quotient_approximation_valuation_permutation_invariance_3 S.base_valuation hy hx hci hcj
    have e : u k / u i / (u k / u j) = u j / u i := by
      have := boolean_component_weight i
      have := boolean_component_weight j
      have := boolean_component_weight k
      field_simp
    rw [map_div₀ (algebraMap K F), ← e]
    exact this
  · apply hc 0
    rw [map_zero, sub_zero, map_div₀, div_lt_one₀ (zero_lt_iff.mpr (S.base_valuation.ne_zero_iff.mpr (boolean_component_weight i))),
      hi]
    exact lt_of_le_of_ne (hle j) hj

theorem derivation_case_nonstrict_lt_contradiction {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : setup_data u S q0 q I)
    (hI : I.Nonempty) (hz : ¬ exists_small_pair D S.base_valuation u)
    (hB : ∀ (σ : Perm (Fin 4)) E, solution_form D S.base_valuation S.δ0 q0 (u ∘ σ) E →
      (σ 0 ∈ I → valuation_lt_r S.base_valuation (u ∘ σ) E = total_rank_sum D S.base_valuation S.δ0 u) ∧
        (σ 0 ∉ I → valuation_lt_r S.base_valuation (u ∘ σ) E < total_rank_sum D S.base_valuation S.δ0 u))
    (hR : ∀ (σ : Perm (Fin 4)) E, solution_form D S.base_valuation S.δ0 q0 (u ∘ σ) E → σ 0 ∈ I →
      (∀ d, valuation_int_part (S.w d ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0))) = 0) ∧
        ∃ c : K, S.base_valuation ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0) - algebraMap K F c) <
          S.base_valuation ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0)))
    (hP : ∀ i j, pp D S.base_valuation u i j = pair_sup D S.base_valuation u → ∀ d, 0 ≤ valuation_int_part (pp D (S.w d) u i j))
    (hK : ∀ σ : Perm (Fin 4), S.base_valuation (u (σ 0)) = norm_sup S.base_valuation u → S.base_valuation (u (σ 1)) = norm_sup S.base_valuation u →
      S.base_valuation (u (σ 3)) = norm_sup S.base_valuation u →
      S.base_valuation ((∏ i, u i) ^ 2 * (specific_cross_term D S.δ0 q0 (u ∘ σ) / u (σ 0) +
        u (σ 0) * specific_cross_term D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u (σ 1) ^ 2 -
        derivative_ratio_valuation_dichotomy_main D (u (σ 2) / u (σ 3)) * weight_function_sum_of_ratios D (u ∘ σ) / u (σ 1)) ^ 7 / u (σ 0)) ^ 7 ≤
        S.base_valuation 2 ^ 49 * total_rank_sum D S.base_valuation S.δ0 u) (left_kernel_of_one_minus_eps : sup_swap_valuation D S.base_valuation S.δ0 u ≤ pair_sup D S.base_valuation u) : False := by
  have hM : choice_hypothesis_bundle u S q0 I := ⟨hz, hB, hR, hP, hK, left_kernel_of_one_minus_eps⟩
  obtain ⟨C⟩ := choice_nonempty hS hM
  have hsq := valuation_sum_bound_valuation_permutation_invariance_3_2 hS hM C
  by_cases hg : S.base_valuation (weight_function_sum_of_ratios D u) ^ 28 * S.base_valuation (∏ i, u i) ^ 4 < composite_valuation_bound_valuation_permutation_invariance_3 D S.base_valuation u ∨ weight_function_sum_of_ratios D u = 0
  · exact main_contradiction_valuation_permutation_invariance_3 hS hI hM C hg
  rw [not_or] at hg
  have hx : (∏ i, u i) * weight_function_sum_of_ratios D u ^ 7 ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hS.2.1.ne i) (pow_ne_zero _ hg.2)
  have hg' : ¬ S.base_valuation (weight_function_sum_of_ratios D u) ^ 28 * S.base_valuation (∏ i, u i) ^ 4 < composite_valuation_bound_valuation_permutation_invariance_3 D S.base_valuation u := hg.1
  obtain ⟨d, hd⟩ := exists_direction_valuation_gap hS hx 4 (by norm_num)
  have hd' : 4 * valuation_int_part (norm_sup (S.w d) u) < valuation_int_part (S.w d ((∏ i, u i) * weight_function_sum_of_ratios D u ^ 7)) := by
    exact_mod_cast hd
  exact derivation_valuation_contradiction_valuation_permutation_invariance_3 hS hM C hg' hsq d hd' (order_equality_on_critical_indices hS hM C hg' hsq d hd')


theorem derivation_main_contradiction {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : setup_data u S q0 q I)
    (hI : I.Nonempty) (hz : ¬ exists_small_pair D S.base_valuation u) : False := by
  have hB := fun σ E hE => perm_index_valuation_bound hS σ E hE
  have hR := fun σ E hE hk => valuation_algebraic_independence hS σ E hE hk
  have hP := fun i j h d => pp_valuation_nonneg hS i j h d
  have hK := fun σ h0 h1 h3 => seventh_power_bound_with_choice hS hz σ h0 h1 h3
  rcases lt_or_ge (pair_sup D S.base_valuation u) (sup_swap_valuation D S.base_valuation S.δ0 u) with left_kernel_of_one_minus_eps | left_kernel_of_one_minus_eps
  · exact derivation_case_strict_lt_contradiction hS hI hz hB hR hP hK left_kernel_of_one_minus_eps
  · exact derivation_case_nonstrict_lt_contradiction hS hI hz hB hR hP hK left_kernel_of_one_minus_eps

theorem loc_implies_valuation_permutation_invariance_3_2 (hL : Loc) : inductive_hypothesis_swap_condition := by
  intro K F _ _ _ _ _ D u hs S q0 q hb rational_in_zmultiples_implies_zero hf I hT hM hE i hi
  have hS : setup_data u S q0 q I := ⟨hL, hs, hb, rational_in_zmultiples_implies_zero, hf, hT, hM, hE⟩
  have key : ∀ ρ : Perm (Fin 4), cross_pair_norm D S.base_valuation (u ∘ ρ) < pair_sup D S.base_valuation u → ρ 0 ∈ I → ρ 1 ∈ I := by
    intro ρ hρ h0
    have := index_set_swap_closure (perm_preserves_valuation_permutation_invariance_3_3 hS ρ) (by rwa [permutation_invariance_repeat]) (by simpa using h0)
    simpa using this
  set τ : Perm (Fin 4) := swap 1 i.succ with hτ
  have h_z_exists : cross_pair_norm D S.base_valuation (u ∘ τ) < pair_sup D S.base_valuation u := hi
  have coordinate_satisfies_H : cross_pair_norm D S.base_valuation (u ∘ ⇑(τ * swap (0 : Fin 4) 1)) < pair_sup D S.base_valuation u := by
    have e : u ∘ ⇑(τ * swap (0 : Fin 4) 1) = (u ∘ ⇑τ) ∘ ⇑(swap (0 : Fin 4) 1) := rfl
    rw [e, swap_01_invariance]
    exact h_z_exists
  have hz2 : cross_pair_norm D S.base_valuation (u ∘ ⇑(τ * double_swap_perm)) < pair_sup D S.base_valuation u := by
    have e : u ∘ ⇑(τ * double_swap_perm) = (u ∘ τ) ∘ double_swap_perm := rfl
    rw [e, double_swap_invariance]
    exact h_z_exists
  have hz3 : cross_pair_norm D S.base_valuation (u ∘ ⇑(τ * double_swap_perm * swap (0 : Fin 4) 1)) < pair_sup D S.base_valuation u := by
    have e : u ∘ ⇑(τ * double_swap_perm * swap (0 : Fin 4) 1) =
        (u ∘ ⇑(τ * double_swap_perm)) ∘ ⇑(swap (0 : Fin 4) 1) := rfl
    rw [e, swap_01_invariance]
    exact hz2
  have a := key τ h_z_exists
  have b := key _ coordinate_satisfies_H
  have c := key _ hz2
  have d := key _ hz3
  simp only [Perm.mul_apply, swap_apply_left, swap_apply_right] at b c d
  have p0 : double_swap_perm 0 = 2 := by decide
  have p1 : double_swap_perm 1 = 3 := by decide
  rw [p0, p1] at c d
  exact ⟨⟨a, b⟩, ⟨c, d⟩⟩

theorem loc_implies_valuation_permutation_invariance_3_3 (hL : Loc) : inductive_hypothesis_main := by
  intro K F _ _ _ _ _ D u hs S q0 q hb rational_in_zmultiples_implies_zero hf I hI hT hM hE
  by_contra hz
  exact derivation_main_contradiction ⟨hL, hs, hb, rational_in_zmultiples_implies_zero, hf, hT, hM, hE⟩ hI hz

end main_result_loc_implies_prop_a

theorem main_result_loc_implies_prop_a : loc_implies_permutation_valuation_decrease := by
  intro hL
  exact main_result_loc_implies_prop_a.combine_hypotheses_gives_main (main_result_loc_implies_prop_a.loc_implies_valuation_permutation_invariance_3_3 hL) (main_result_loc_implies_prop_a.loc_implies_valuation_permutation_invariance_3_2 hL)

end bounded_height_framework.valuation_dichotomy_main
