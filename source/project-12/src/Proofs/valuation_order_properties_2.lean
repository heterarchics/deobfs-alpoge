import Proofs.diophantine_valuation_bounds

noncomputable section

namespace bounded_height_framework.valuation_family_main_theorem

open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework IntermediateField

namespace valuation_equivalence_properties

theorem valuation_first_component (u : Multiplicative (ℝ ×ₗ ℤ)) :
    log_cubed_bound (u : Γ) = (ofLex (Multiplicative.toAdd u)).1 := by
  rw [log_cubed_bound, dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]

theorem valuation_of_lex_decomposition (u : Multiplicative (ℝ ×ₗ ℤ)) :
    valuation_int_part (u : Γ) = -(ofLex (Multiplicative.toAdd u)).2 := by
  rw [valuation_int_part, dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]

theorem first_component_multiplicative {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : log_cubed_bound (x * y) = log_cubed_bound x + log_cubed_bound y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul, valuation_first_component, valuation_first_component, valuation_first_component, toAdd_mul]
  rfl

theorem component_inv {x : Γ} (hx : x ≠ 0) : log_cubed_bound x⁻¹ = -log_cubed_bound x := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rw [← WithZero.coe_inv, valuation_first_component, valuation_first_component, toAdd_inv]
  rfl

theorem gamma_lt_via_norm {x y : Γ} (hy : y ≠ 0) (h : log_cubed_bound x < log_cubed_bound y) : x < y := by
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  by_cases hx : x = 0
  · rw [hx]; exact WithZero.zero_lt_coe v
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rw [valuation_first_component, valuation_first_component] at h
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, ← toLex_ofLex (Multiplicative.toAdd u),
    ← toLex_ofLex (Multiplicative.toAdd v), Prod.Lex.toLex_lt_toLex]
  exact Or.inl h

theorem valuation_monotone_valuation_equivalence_properties {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : log_cubed_bound x ≤ log_cubed_bound y := by
  have hy : y ≠ 0 := fun e => hx (le_antisymm (e ▸ h) zero_le)
  by_contra c
  exact absurd h (not_le.mpr (gamma_lt_via_norm hx (not_le.mp c)))

theorem valuation_max_valuation_equivalence_properties {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : log_cubed_bound (max x y) = max (log_cubed_bound x) (log_cubed_bound y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (valuation_monotone_valuation_equivalence_properties hx h)]
  · rw [max_eq_left h, max_eq_left (valuation_monotone_valuation_equivalence_properties hy h)]

theorem max_eq_zero_iff_x {x y : Γ} : max x y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    exact ⟨le_antisymm (h ▸ le_max_left x y) zero_le, le_antisymm (h ▸ le_max_right x y) zero_le⟩
  · rintro ⟨rfl, rfl⟩; exact max_self 0

def equiv_valuation_valuation_equivalence_properties (x y : Γ) : Prop := (x = 0 ↔ y = 0) ∧ log_cubed_bound x = log_cubed_bound y

theorem equiv_valuation_valuation_equivalence_properties.Le_refl (x : Γ) : equiv_valuation_valuation_equivalence_properties x x := ⟨Iff.rfl, rfl⟩

theorem equiv_valuation_valuation_equivalence_properties.symm {x y : Γ} (h : equiv_valuation_valuation_equivalence_properties x y) : equiv_valuation_valuation_equivalence_properties y x := ⟨h.1.symm, h.2.symm⟩

theorem equiv_valuation_valuation_equivalence_properties.trans {x y z : Γ} (h : equiv_valuation_valuation_equivalence_properties x y) (h' : equiv_valuation_valuation_equivalence_properties y z) : equiv_valuation_valuation_equivalence_properties x z :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

theorem equiv_valuation_valuation_equivalence_properties.mul {x y x' y' : Γ} (h : equiv_valuation_valuation_equivalence_properties x x') (h' : equiv_valuation_valuation_equivalence_properties y y') : equiv_valuation_valuation_equivalence_properties (x * y) (x' * y') := by
  refine ⟨by simp only [mul_eq_zero, h.1, h'.1], ?_⟩
  by_cases hx : x = 0
  · rw [hx, h.1.mp hx, zero_mul, zero_mul]
  by_cases hy : y = 0
  · rw [hy, h'.1.mp hy, mul_zero, mul_zero]
  rw [first_component_multiplicative hx hy, first_component_multiplicative (mt h.1.mpr hx) (mt h'.1.mpr hy), h.2, h'.2]

theorem equiv_valuation_valuation_equivalence_properties.mem_inv_x {x x' : Γ} (h : equiv_valuation_valuation_equivalence_properties x x') : equiv_valuation_valuation_equivalence_properties x⁻¹ x'⁻¹ := by
  refine ⟨by simp only [inv_eq_zero, h.1], ?_⟩
  by_cases hx : x = 0
  · rw [hx, h.1.mp hx, inv_zero]
  rw [component_inv hx, component_inv (mt h.1.mpr hx), h.2]

theorem equiv_valuation_valuation_equivalence_properties.log_level_div {x y x' y' : Γ} (h : equiv_valuation_valuation_equivalence_properties x x') (h' : equiv_valuation_valuation_equivalence_properties y y') : equiv_valuation_valuation_equivalence_properties (x / y) (x' / y') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; exact h.mul h'.mem_inv_x

theorem equiv_valuation_valuation_equivalence_properties.pow {x x' : Γ} (h : equiv_valuation_valuation_equivalence_properties x x') (n : ℕ) : equiv_valuation_valuation_equivalence_properties (x ^ n) (x' ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact equiv_valuation_valuation_equivalence_properties.Le_refl 1
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem equiv_valuation_valuation_equivalence_properties.max {x y x' y' : Γ} (h : equiv_valuation_valuation_equivalence_properties x x') (h' : equiv_valuation_valuation_equivalence_properties y y') : equiv_valuation_valuation_equivalence_properties (max x y) (max x' y') := by
  refine ⟨?_, ?_⟩
  · rw [max_eq_zero_iff_x, max_eq_zero_iff_x, h.1, h'.1]
  by_cases hx : x = 0
  · rw [hx, h.1.mp hx, max_eq_right zero_le, max_eq_right zero_le]; exact h'.2
  by_cases hy : y = 0
  · rw [hy, h'.1.mp hy, max_eq_left zero_le, max_eq_left zero_le]; exact h.2
  rw [valuation_max_valuation_equivalence_properties hx hy, valuation_max_valuation_equivalence_properties (mt h.1.mpr hx) (mt h'.1.mpr hy), h.2, h'.2]

theorem equiv_valuation_valuation_equivalence_properties.sup_2 {ι : Type*} (s : Finset ι) {f g : ι → Γ} (h : ∀ i ∈ s, equiv_valuation_valuation_equivalence_properties (f i) (g i)) :
    equiv_valuation_valuation_equivalence_properties (s.sup f) (s.sup g) := by
  induction s using Finset.cons_induction with
  | empty => exact equiv_valuation_valuation_equivalence_properties.Le_refl _
  | cons i s hi ih =>
    rw [Finset.sup_cons, Finset.sup_cons]
    exact (h i (Finset.mem_cons_self i s)).max (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

theorem valuation_max_eq_of_equiv {x y c : Γ} (h : equiv_valuation_valuation_equivalence_properties x y) : log_cubed_bound (max x c) = log_cubed_bound (max y c) := by
  have := (h.max (equiv_valuation_valuation_equivalence_properties.Le_refl c)).2
  exact this

theorem derivation_w_equiv {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (g : F) : equiv_valuation_valuation_equivalence_properties (S.w d g) (S.base_valuation g) :=
  ⟨by simp only [map_eq_zero], S.size d g⟩

theorem eq_of_val_and_v_eq {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h1 : log_cubed_bound x = log_cubed_bound y) (h2 : valuation_int_part x = valuation_int_part y) :
    x = y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [valuation_first_component, valuation_first_component] at h1
  rw [valuation_of_lex_decomposition, valuation_of_lex_decomposition, neg_inj] at h2
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext h1 h2

theorem derivation_w_two_eq {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) : S.w d 2 = S.base_valuation 2 := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  refine eq_of_val_and_v_eq (by simp [h2]) (by simp [h2]) (S.size d 2) ?_
  rw [S.valuation_int_zero]
  have := S.const d 2
  rwa [map_ofNat] at this

end valuation_equivalence_properties

namespace valuation_equivalence_properties

theorem second_component_multiplicative {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : valuation_int_part (x * y) = valuation_int_part x + valuation_int_part y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul, valuation_of_lex_decomposition, valuation_of_lex_decomposition, valuation_of_lex_decomposition, toAdd_mul]
  show -((ofLex (Multiplicative.toAdd u)).2 + (ofLex (Multiplicative.toAdd v)).2) = _
  ring

theorem log_valuation_inv {x : Γ} (hx : x ≠ 0) : valuation_int_part x⁻¹ = -valuation_int_part x := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rw [← WithZero.coe_inv, valuation_of_lex_decomposition, valuation_of_lex_decomposition, toAdd_inv]
  rfl

theorem valuation_strict_mono_under_equal_image {x y : Γ} (hx : x ≠ 0) (h0x : valuation_int_part x = 0) (pderiv_ne_zero : valuation_int_part y = 0) (h : x < y) :
    log_cubed_bound x < log_cubed_bound y := by
  have hy : y ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
  rcases lt_or_eq_of_le (valuation_monotone_valuation_equivalence_properties hx h.le) with h' | h'
  · exact h'
  · exact absurd (eq_of_val_and_v_eq hx hy h' (h0x.trans pderiv_ne_zero.symm)) h.ne

theorem lt_of_equiv_and_val_lt {x y x' y' : Γ} (hx : equiv_valuation_valuation_equivalence_properties x x') (hy : equiv_valuation_valuation_equivalence_properties y y') (hy0 : y ≠ 0)
    (h : log_cubed_bound x < log_cubed_bound y) : x' < y' :=
  gamma_lt_via_norm (mt hy.1.mpr hy0) (hx.2 ▸ hy.2 ▸ h)

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
  {w w' : Valuation F Γ} (hw : ∀ g, equiv_valuation_valuation_equivalence_properties (w g) (w' g)) (δ : F → F) (a : Fin 4 → F)
include hw

theorem equiv_2 : equiv_valuation_valuation_equivalence_properties (norm_sup w a) (norm_sup w' a) := equiv_valuation_valuation_equivalence_properties.sup_2 _ fun i _ => hw (a i)

theorem equiv_3 : equiv_valuation_valuation_equivalence_properties (pair_sup D w a) (pair_sup D w' a) :=
  (equiv_valuation_valuation_equivalence_properties.sup_2 _ fun _ _ => hw _).log_level_div ((equiv_2 hw a).pow 2)

theorem equiv_4 : equiv_valuation_valuation_equivalence_properties (cross_pair_norm D w a) (cross_pair_norm D w' a) :=
  ((hw _).max (hw _)).log_level_div ((equiv_2 hw a).pow 2)

theorem respects_equiv_valuation_equivalence_properties_2 : equiv_valuation_valuation_equivalence_properties (min_pair_ratio w a) (min_pair_ratio w' a) := by
  unfold min_pair_ratio
  refine equiv_valuation_valuation_equivalence_properties.log_level_div ?_ (equiv_2 hw a)
  have h1 := (hw (a 0)).max (hw (a 1))
  have h2 := (hw (a 2)).max (hw (a 3))
  refine ⟨?_, ?_⟩
  · rcases le_total (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) with h | h
    · rw [min_eq_left h]
      constructor
      · intro e; rw [h1.1.mp e]; exact min_eq_left zero_le
      · intro e
        rcases min_choice (max (w' (a 0)) (w' (a 1))) (max (w' (a 2)) (w' (a 3))) with m | m
        · rw [m] at e; exact h1.1.mpr e
        · rw [m] at e; exact le_antisymm (h.trans (le_of_eq (h2.1.mpr e))) zero_le
    · rw [min_eq_right h]
      constructor
      · intro e; rw [h2.1.mp e]; exact min_eq_right zero_le
      · intro e
        rcases min_choice (max (w' (a 0)) (w' (a 1))) (max (w' (a 2)) (w' (a 3))) with m | m
        · rw [m] at e; exact le_antisymm (h.trans (le_of_eq (h1.1.mpr e))) zero_le
        · rw [m] at e; exact h2.1.mpr e
  · by_cases e1 : max (w (a 0)) (w (a 1)) = 0
    · have h_finrank_sum_eq := h1.1.mp e1
      rw [e1, h_finrank_sum_eq, min_eq_left zero_le, min_eq_left zero_le]
    by_cases e2 : max (w (a 2)) (w (a 3)) = 0
    · have finrank_dual_sum := h2.1.mp e2
      rw [e2, finrank_dual_sum, min_eq_right zero_le, min_eq_right zero_le]
    have n1 := mt h1.1.mpr e1
    have norm_of_two_eq_half := mt h2.1.mpr e2
    rcases lt_trichotomy (log_cubed_bound (max (w (a 0)) (w (a 1)))) (log_cubed_bound (max (w (a 2)) (w (a 3)))) with
      l | l | l
    · rw [min_eq_left (gamma_lt_via_norm e2 l).le,
        min_eq_left (lt_of_equiv_and_val_lt h1 h2 e2 l).le, h1.2]
    · rcases le_total (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) with h | h <;>
      rcases le_total (max (w' (a 0)) (w' (a 1))) (max (w' (a 2)) (w' (a 3))) with h' | h' <;>
      simp only [min_eq_left, min_eq_right, h, h'] <;> linarith [h1.2, h2.2]
    · rw [min_eq_right (gamma_lt_via_norm e1 l).le,
        min_eq_right (lt_of_equiv_and_val_lt h2 h1 e1 l).le, h2.2]

theorem respects_equiv_3 : equiv_valuation_valuation_equivalence_properties (term_qmmesj w a) (term_qmmesj w' a) := ((hw _).max (hw _)).log_level_div (equiv_2 hw a)

theorem respects_equiv : equiv_valuation_valuation_equivalence_properties (term_ajacic w a) (term_ajacic w' a) := (hw _).log_level_div ((equiv_2 hw a).pow 8)

theorem respects_equiv_valuation_equivalence_properties_3 : equiv_valuation_valuation_equivalence_properties (def_valuation_family_main_theorem_6 D w a) (def_valuation_family_main_theorem_6 D w' a) := (hw _).log_level_div ((equiv_2 hw a).pow 2)

theorem respects_equiv_valuation_equivalence_properties_4 (k : Fin 4) : equiv_valuation_valuation_equivalence_properties (extended_model D w δ a k) (extended_model D w' δ a k) :=
  (hw _).log_level_div ((equiv_2 hw a).pow 3)

theorem respects_equiv_valuation_equivalence_properties_5 : equiv_valuation_valuation_equivalence_properties (def_valuation_family_main_theorem_8 D w δ a) (def_valuation_family_main_theorem_8 D w' δ a) := equiv_valuation_valuation_equivalence_properties.sup_2 _ fun k _ => respects_equiv_valuation_equivalence_properties_4 D hw δ a k

theorem respects_equiv_2 : equiv_valuation_valuation_equivalence_properties (term_hjnnub D w a) (term_hjnnub D w' a) :=
  (((equiv_3 D hw a).pow 4).mul ((respects_equiv hw a).pow 2)).log_level_div
    (((respects_equiv_3 hw a).pow 4).mul ((respects_equiv hw a).max ((hw 4).mul ((respects_equiv_3 hw a).pow 8))))

end
end valuation_equivalence_properties

namespace valuation_equivalence_properties

def le_bound_one_quarter {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) : Prop :=
  def_valuation_family_main_theorem_10 D w δ b ≤ (w 2 * (term_qmmesj w b * pair_sup D w b) ^ 2) ^ 2

theorem case_split_valuation_equivalence_properties {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) :
    conditional_bound_or_sup D w δ b = if le_bound_one_quarter D w δ b then cross_pair_norm D w b * pair_sup D w b else sup_of_transformed_values D w δ b := by
  unfold conditional_bound_or_sup; exact if_congr Iff.rfl rfl rfl

theorem zero_false_identity {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) : permuted_b a ζ (0, false) = a := by
  simp [permuted_b, conditional_swap, flat_case_split]

theorem is_cyclic_perm {F : Type} [Field F] (b : Fin 4 → F) (i : Fin 4) :
    swap_last_two b i = b ((![2, 3, 0, 1] : Fin 4 → Fin 4) i) := by
  fin_cases i <;> rfl

theorem perm_2301_involution (i : Fin 4) :
    (![2, 3, 0, 1] : Fin 4 → Fin 4) ((![2, 3, 0, 1] : Fin 4 → Fin 4) i) = i := by
  fin_cases i <;> rfl

theorem invariant_under_perm_3 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    norm_sup w (swap_last_two b) = norm_sup w b := by
  unfold norm_sup
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    simp only [is_cyclic_perm]
    exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ _)
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w (swap_last_two b i))
      (Finset.mem_univ ((![2, 3, 0, 1] : Fin 4 → Fin 4) i))
    simp only [is_cyclic_perm, perm_2301_involution] at this
    exact this

theorem perm_index_equiv {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b : Fin 4 → F) (i j : Fin 4) :
    pairwise_wronskian D (swap_last_two b) i j =
      pairwise_wronskian D b ((![2, 3, 0, 1] : Fin 4 → Fin 4) i) ((![2, 3, 0, 1] : Fin 4 → Fin 4) j) := by
  simp only [pairwise_wronskian, is_cyclic_perm]

theorem invariant_under_perm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) : pair_sup D w (swap_last_two b) = pair_sup D w b := by
  unfold pair_sup
  rw [invariant_under_perm_3]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun q _ => ?_
    simp only [perm_index_equiv]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2))
      (Finset.mem_univ (((![2, 3, 0, 1] : Fin 4 → Fin 4) q.1), (![2, 3, 0, 1] : Fin 4 → Fin 4) q.2))
  · refine Finset.sup_le fun q _ => ?_
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D (swap_last_two b) q.1 q.2))
      (Finset.mem_univ (((![2, 3, 0, 1] : Fin 4 → Fin 4) q.1), (![2, 3, 0, 1] : Fin 4 → Fin 4) q.2))
    simp only [perm_index_equiv, perm_2301_involution] at this
    exact this

theorem invariant_under_perm_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) : cross_pair_norm D w (swap_last_two b) = cross_pair_norm D w b := by
  unfold cross_pair_norm
  rw [invariant_under_perm_3, show pairwise_wronskian D (swap_last_two b) 0 1 = pairwise_wronskian D b 2 3 from rfl,
    show pairwise_wronskian D (swap_last_two b) 2 3 = pairwise_wronskian D b 0 1 from rfl, max_comm]

theorem derivation_product_invariance_under_swap {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) (s : Bool) :
    cross_pair_norm D w (conditional_swap s b) * pair_sup D w (conditional_swap s b) = cross_pair_norm D w b * pair_sup D w b := by
  cases s
  · rfl
  · show cross_pair_norm D w (swap_last_two b) * pair_sup D w (swap_last_two b) = _
    rw [invariant_under_perm_2, invariant_under_perm]

theorem derivation_product_equality_across_valuations {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (ζ : F) (d : S.Dir) (i : Fin 3) (s s0 : Bool) :
    equiv_valuation_valuation_equivalence_properties (cross_pair_norm D (S.w d) (permuted_b a ζ (i, s)) * pair_sup D (S.w d) (permuted_b a ζ (i, s)))
      (cross_pair_norm D S.base_valuation (permuted_b a ζ (i, s0)) * pair_sup D S.base_valuation (permuted_b a ζ (i, s0))) := by
  unfold permuted_b
  rw [derivation_product_invariance_under_swap, derivation_product_invariance_under_swap]
  exact (equiv_4 D (derivation_w_equiv S d) _).mul (equiv_3 D (derivation_w_equiv S d) _)

theorem index_shift_by_two_composition {F : Type} [Field F] (k : Fin 4) (b : Fin 4 → F) :
    four_permutations k (swap_last_two b) = four_permutations (k + 2) b := by
  fin_cases k <;> ext j <;> fin_cases j <;> rfl

theorem index_shift_by_two_symmetric {F : Type} [Field F] (k : Fin 4) (b : Fin 4 → F) :
    four_permutations k b = four_permutations (k + 2) (swap_last_two b) := by
  fin_cases k <;> ext j <;> fin_cases j <;> rfl

theorem sup_of_transformed_values_bool_independent {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (i : Fin 3) (s : Bool) :
    sup_of_transformed_values D w δ (permuted_b a ζ (i, s)) = sup_of_transformed_values D w δ (permuted_b a ζ (i, false)) := by
  cases s
  · rfl
  · show Finset.univ.sup (fun k => Le_one_valuation_le_one D w δ (four_permutations k (conditional_swap true (flat_case_split ζ i a)))) =
      Finset.univ.sup (fun k => Le_one_valuation_le_one D w δ (four_permutations k (conditional_swap false (flat_case_split ζ i a))))
    simp only [conditional_swap, ite_true, Bool.false_eq_true, ite_false]
    apply le_antisymm
    · refine Finset.sup_le fun k _ => ?_
      rw [index_shift_by_two_composition]
      exact Finset.le_sup (f := fun k => Le_one_valuation_le_one D w δ (four_permutations k (flat_case_split ζ i a))) (Finset.mem_univ _)
    · refine Finset.sup_le fun k _ => ?_
      rw [index_shift_by_two_symmetric]
      exact Finset.le_sup (f := fun k => Le_one_valuation_le_one D w δ (four_permutations k (swap_last_two (flat_case_split ζ i a))))
        (Finset.mem_univ _)

theorem valuation_of_8th_root_of_neg_one_is_one_valuation_equivalence_properties_2 {F : Type} [Field F] (w : Valuation F Γ) (ζ : F) (hζ : ζ ^ 8 = -1) :
    w ζ = 1 := by
  have z_sub_x_ne_zero : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with h | h | h
  · exact absurd z_sub_x_ne_zero (pow_lt_one₀ zero_le h (by norm_num)).ne
  · exact h
  · exact absurd z_sub_x_ne_zero (one_lt_pow₀ h (by norm_num)).ne'

theorem valuation_bound_transformed_component {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F)
    (hζ : w ζ = 1) (q : Fin 3 × Bool) (i : Fin 4) : w (permuted_b a ζ q i) ≤ norm_sup w a := by
  have hle : ∀ j, w (a j) ≤ norm_sup w a := fun j =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ j)
  obtain ⟨k, s⟩ := q
  fin_cases k <;> cases s <;> fin_cases i <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two, hζ, hle]

theorem strict_valuation_bound_first_two_components {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F)
    (hζ : w ζ = 1) (kernel_nonzero_3 : ∀ i, a i ≠ 0) (q : Fin 3 × Bool) (h : term_qmmesj w (permuted_b a ζ q) < 1) :
    w (permuted_b a ζ q 0) < norm_sup w a ∧ w (permuted_b a ζ q 1) < norm_sup w a := by
  have hb : norm_sup w (permuted_b a ζ q) ≤ norm_sup w a := Finset.sup_le fun i _ => valuation_bound_transformed_component w a ζ hζ q i
  have hM : 0 < norm_sup w a := lt_of_lt_of_le ((Valuation.pos_iff w).mpr (kernel_nonzero_3 0))
    (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 0))
  have h0 : w (permuted_b a ζ q 0) ≤ norm_sup w (permuted_b a ζ q) :=
    Finset.le_sup (f := fun i => w (permuted_b a ζ q i)) (Finset.mem_univ 0)
  have h1 : w (permuted_b a ζ q 1) ≤ norm_sup w (permuted_b a ζ q) :=
    Finset.le_sup (f := fun i => w (permuted_b a ζ q i)) (Finset.mem_univ 1)
  by_cases hz : norm_sup w (permuted_b a ζ q) = 0
  · rw [hz] at h0 h1
    exact ⟨lt_of_le_of_lt h0 hM, lt_of_le_of_lt h1 hM⟩
  have hp : 0 < norm_sup w (permuted_b a ζ q) := lt_of_le_of_ne zero_le (Ne.symm hz)
  have hm := (div_lt_one₀ hp).mp h
  exact ⟨lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hm) hb,
    lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hm) hb⟩

theorem valuation_power_eight_monotone {F : Type} [Field F] (w : Valuation F Γ) {x : F} {M : Γ} (h : w x < M) :
    w (x ^ 8) < M ^ 8 := by
  rw [map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)

theorem no_unique_smallest_valuation_component {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (hs : sub_equiv_inductive D a) (k : Fin 4)
    (h : ∀ j, j ≠ k → w (a j) < norm_sup w a) : False := by
  obtain ⟨drop_first_var_aeval, -, transition_matrix_existence⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (a i))
  have h_zero_ne_k : w (a drop_first_var_aeval) = norm_sup w a := transition_matrix_existence.symm
  have hk : drop_first_var_aeval = k := by
    by_contra c; exact absurd h_zero_ne_k (h drop_first_var_aeval c).ne
  subst hk
  have e := hs.eq
  have key : w (a drop_first_var_aeval ^ 8) < norm_sup w a ^ 8 := by
    fin_cases drop_first_var_aeval <;> dsimp only at h ⊢ <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at h ⊢
    · have : a 0 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 3 ^ 8 := by linear_combination e
      rw [this]
      exact Valuation.map_sub_lt w (Valuation.map_add_lt w (valuation_power_eight_monotone w (h 1 (by decide)))
        (valuation_power_eight_monotone w (h 2 (by decide)))) (valuation_power_eight_monotone           w (h 3 (by decide)))
    · have : a 1 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 2 ^ 8 := by linear_combination -e
      rw [this]
      exact Valuation.map_sub_lt w (Valuation.map_add_lt w (valuation_power_eight_monotone w (h 0 (by decide)))
        (valuation_power_eight_monotone w (h 3 (by decide)))) (valuation_power_eight_monotone           w (h 2 (by decide)))
    · have : a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 1 ^ 8 := by linear_combination -e
      rw [this]
      exact Valuation.map_sub_lt w (Valuation.map_add_lt w (valuation_power_eight_monotone w (h 0 (by decide)))
        (valuation_power_eight_monotone w (h 3 (by decide)))) (valuation_power_eight_monotone           w (h 1 (by decide)))
    · have : a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 0 ^ 8 := by linear_combination e
      rw [this]
      exact Valuation.map_sub_lt w (Valuation.map_add_lt w (valuation_power_eight_monotone w (h 1 (by decide)))
        (valuation_power_eight_monotone w (h 2 (by decide)))) (valuation_power_eight_monotone           w (h 0 (by decide)))
  rw [map_pow] at key
  rw [h_zero_ne_k] at key
  exact lt_irrefl _ key

theorem unique_small_transformed_vector_index {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hs : sub_equiv_inductive D a)
    (q q' : Fin 3 × Bool) (h : term_qmmesj w (permuted_b a ζ q) < 1) (h' : term_qmmesj w (permuted_b a ζ q') < 1) : q = q' := by
  have hw := valuation_of_8th_root_of_neg_one_is_one_valuation_equivalence_properties_2 w ζ hζ
  obtain ⟨h0, h1⟩ := strict_valuation_bound_first_two_components w a ζ hw hs.ne q h
  obtain ⟨k_nonneg, h_coeff_eq_9⟩ := strict_valuation_bound_first_two_components w a ζ hw hs.ne q' h'
  clear h h'
  obtain ⟨k, s⟩ := q
  obtain ⟨k', s'⟩ := q'
  fin_cases k <;> cases s <;> fin_cases k' <;> cases s' <;>
    simp [permuted_b, conditional_swap, flat_case_split, swap_last_two, hw] at h0 h1 k_nonneg h_coeff_eq_9 <;>
    try rfl
  all_goals first
    | (exfalso; refine no_unique_smallest_valuation_component w a hs 0 ?_; intro j hj
       fin_cases j <;> (try simp at hj ⊢) <;> assumption)
    | (exfalso; refine no_unique_smallest_valuation_component w a hs 1 ?_; intro j hj
       fin_cases j <;> (try simp at hj ⊢) <;> assumption)
    | (exfalso; refine no_unique_smallest_valuation_component w a hs 2 ?_; intro j hj
       fin_cases j <;> (try simp at hj ⊢) <;> assumption)
    | (exfalso; refine no_unique_smallest_valuation_component w a hs 3 ?_; intro j hj
       fin_cases j <;> (try simp at hj ⊢) <;> assumption)

theorem valuation_of_max_is_zero {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (b : Fin 4 → F) : valuation_int_part (norm_sup S.base_valuation b) = 0 := by
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.base_valuation (b i))
  show valuation_int_part (Finset.univ.sup fun i => S.base_valuation (b i)) = 0
  rw [hi]
  exact S.valuation_int_zero _

theorem valuation_of_nonzero_expression_is_zero {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (b : Fin 4 → F) (h0 : term_qmmesj S.base_valuation b ≠ 0) : valuation_int_part (term_qmmesj S.base_valuation b) = 0 := by
  have hN : norm_sup S.base_valuation b ≠ 0 := by
    intro e; apply h0; unfold term_qmmesj; rw [e, div_zero]
  have hM : max (S.base_valuation (b 0)) (S.base_valuation (b 1)) ≠ 0 := by
    intro e; apply h0; unfold term_qmmesj; rw [e, zero_div]
  have val_zero_2 : valuation_int_part (max (S.base_valuation (b 0)) (S.base_valuation (b 1))) = 0 := by
    rcases max_choice (S.base_valuation (b 0)) (S.base_valuation (b 1)) with e | e <;> rw [e] <;> exact S.valuation_int_zero _
  unfold term_qmmesj
  rw [div_eq_mul_inv, second_component_multiplicative hM (inv_ne_zero hN), log_valuation_inv hN, val_zero_2, valuation_of_max_is_zero S b]
  simp

theorem small_valuation_transfer_between_valuations {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (b : Fin 4 → F) (h : term_qmmesj S.base_valuation b < 1) : term_qmmesj (S.w d) b < 1 := by
  have hs : equiv_valuation_valuation_equivalence_properties (term_qmmesj (S.w d) b) (term_qmmesj S.base_valuation b) := respects_equiv_3 (fun g => derivation_w_equiv S d g) b
  by_cases h0 : term_qmmesj S.base_valuation b = 0
  · rw [hs.1.mpr h0]; exact zero_lt_one
  have h1 : valuation_int_part (1 : Γ) = 0 := by simpa using S.valuation_int_zero 1
  have hl := valuation_strict_mono_under_equal_image h0 (valuation_of_nonzero_expression_is_zero S b h0) h1 h
  exact lt_of_equiv_and_val_lt hs.symm (equiv_valuation_valuation_equivalence_properties.Le_refl 1) one_ne_zero hl

theorem derivation_expression_additive_split {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a y e : Fin 4 → F) (φ : F) (k : Fin 4) :
    three_by_three_determinant_minor D a (fun i => y i + φ * D (a i) + e i) k = three_by_three_determinant_minor D a y k + three_by_three_determinant_minor D a e k := by
  simp only [three_by_three_determinant_minor, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem derivation_expression_cofactor_expansion {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a e : Fin 4 → F) (k : Fin 4) :
    three_by_three_determinant_minor D a e k = e (k.succAbove 2) * pairwise_wronskian D a (k.succAbove 0) (k.succAbove 1) -
      e (k.succAbove 1) * pairwise_wronskian D a (k.succAbove 0) (k.succAbove 2) +
      e (k.succAbove 0) * pairwise_wronskian D a (k.succAbove 1) (k.succAbove 2) := by
  simp only [three_by_three_determinant_minor, pairwise_wronskian, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem derivation_valuation_bound_valuation_equivalence_properties {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a e : Fin 4 → F) (c : Γ) (k : Fin 4)
    (he : ∀ i, w (e i) ≤ c * w (a i)) :
    w (three_by_three_determinant_minor D a e k) ≤
      c * norm_sup w a * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D a q.1 q.2) := by
  rw [derivation_expression_cofactor_expansion]
  have hM : ∀ i s t, w (e i * pairwise_wronskian D a s t) ≤
      c * norm_sup w a * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D a q.1 q.2) := by
    intro i s t
    rw [map_mul]
    exact mul_le_mul' ((he i).trans (mul_le_mul_right
      (Finset.le_sup (f := fun j => w (a j)) (Finset.mem_univ i)) c))
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D a q.1 q.2)) (Finset.mem_univ (s, t)))
  exact Valuation.map_add_le _ (Valuation.map_sub_le _ (hM _ _ _) (hM _ _ _)) (hM _ _ _)

theorem dir_difference_valuation_bound_valuation_equivalence_properties {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (b : Fin 4 → F) (k : Fin 4) :
    S.base_valuation (scaled_cross_difference D (S.δ d) b k - scaled_cross_difference D S.δ0 b k) ≤ S.base_valuation 8 * (pair_sup D S.base_valuation b * norm_sup S.base_valuation b ^ 3) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have hφ' : ∀ i, S.base_valuation (S.δ d (b i) - S.δ0 (b i) - φ * D (b i)) ≤ S.base_valuation 2 * S.base_valuation (b i) := by
    intro i
    have := hφ (b i)
    rwa [Nat.cast_ofNat] at this
  have hcol : (S.δ d ∘ b) = fun i => (S.δ0 ∘ b) i + φ * D (b i) +
      (S.δ d (b i) - S.δ0 (b i) - φ * D (b i)) := by
    funext i; simp only [Function.comp]; ring
  have hdiff : scaled_cross_difference D (S.δ d) b k - scaled_cross_difference D S.δ0 b k =
      4 * three_by_three_determinant_minor D b (fun i => S.δ d (b i) - S.δ0 (b i) - φ * D (b i)) k := by
    unfold scaled_cross_difference; rw [hcol, derivation_expression_additive_split]; ring
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure := derivation_valuation_bound_valuation_equivalence_properties D S.base_valuation b (fun i => S.δ d (b i) - S.δ0 (b i) - φ * D (b i))
    (S.base_valuation 2) k hφ'
  have z_sub_x_ne_zero : S.base_valuation 8 = S.base_valuation 4 * S.base_valuation 2 := by rw [← map_mul]; norm_num
  rw [hdiff, map_mul, z_sub_x_ne_zero, mul_assoc]
  refine mul_le_mul_right (homogeneous_poly_eval_bound_galois_valuation_analytic_structure.trans ?_) _
  rw [mul_assoc]
  refine mul_le_mul_right ?_ _
  by_cases h0 : norm_sup S.base_valuation b = 0
  · simp [h0]
  · apply le_of_eq
    unfold pair_sup
    rw [show norm_sup S.base_valuation b ^ 3 = norm_sup S.base_valuation b ^ 2 * norm_sup S.base_valuation b from pow_succ _ 2, ← mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero 2 h0), mul_comm]

theorem sup_max_valuation_eq {ι : Type*} (s : Finset ι) (f g : ι → Γ) {c : Γ} (hc : c ≠ 0)
    (h : ∀ i ∈ s, log_cubed_bound (max (f i) c) = log_cubed_bound (max (g i) c)) :
    log_cubed_bound (max (s.sup f) c) = log_cubed_bound (max (s.sup g) c) := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons i s hi ih =>
    rw [Finset.sup_cons, Finset.sup_cons]
    have e : ∀ x y : Γ, max (x ⊔ y) c = max (max x c) (max y c) := fun x y =>
      sup_sup_distrib_right x y c
    have n : ∀ x : Γ, max x c ≠ 0 := fun x m => hc (max_eq_zero_iff_x.mp m).2
    rw [e, e, valuation_max_valuation_equivalence_properties (n _) (n _), valuation_max_valuation_equivalence_properties (n _) (n _), h i (Finset.mem_cons_self i s),
      ih fun j hj => h j (Finset.mem_cons_of_mem hj)]

theorem derivation_valuation_max_eq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w w' : Valuation F Γ) (δ δ' : F → F) (b : Fin 4 → F) {c : Γ} (hc : c ≠ 0)
    (h : ∀ k, log_cubed_bound (max (Le_one_valuation_le_one D w δ (four_permutations k b)) c) = log_cubed_bound (max (Le_one_valuation_le_one D w' δ' (four_permutations k b)) c)) :
    log_cubed_bound (max (sup_of_transformed_values D w δ b) c) = log_cubed_bound (max (sup_of_transformed_values D w' δ' b) c) :=
  sup_max_valuation_eq _ _ _ hc fun k _ => h k

theorem valuation_of_zero_eq {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (c : Fin 4 → F) : valuation_int_part (norm_sup S.base_valuation c) = 0 := by
  obtain ⟨j, -, e⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun i => S.base_valuation (c i)
  unfold norm_sup; rw [e]; exact S.valuation_int_zero _

theorem dir_valuation_min_transfer {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (c : Fin 4 → F) (i : Fin 4)
    (h : S.w d (c i) = norm_sup (S.w d) c) : S.base_valuation (c i) = norm_sup S.base_valuation c := by
  have hs := equiv_2 (derivation_w_equiv S d) c
  by_cases h0 : c i = 0
  · have e : norm_sup (S.w d) c = 0 := by rw [← h, h0, map_zero]
    rw [h0, map_zero, hs.1.mp e]
  have n0 : S.base_valuation (c i) ≠ 0 := (map_ne_zero _).mpr h0
  have h_norm_ne_zero_3 : norm_sup S.base_valuation c ≠ 0 := fun e =>
    n0 (le_antisymm (e ▸ Finset.le_sup (f := fun j => S.base_valuation (c j)) (Finset.mem_univ i)) zero_le)
  refine eq_of_val_and_v_eq n0 h_norm_ne_zero_3 ?_ ?_
  · rw [← S.size d, h]; exact hs.2
  · rw [S.valuation_int_zero, valuation_of_zero_eq]

theorem max_valuation_approx_eq {F : Type} [Field F] (v : Valuation F Γ) (x y : F) (r c : Γ)
    (h : r * v (x - y) ≤ c) : max (r * v x) c = max (r * v y) c := by
  have key : ∀ x y : F, r * v (x - y) ≤ c → max (r * v x) c ≤ max (r * v y) c := by
    intro x y h
    refine max_le ?_ (le_max_right _ _)
    have boolean_component_weight : v x ≤ max (v y) (v (x - y)) := by
      have e : x = y + (x - y) := by ring
      calc v x = v (y + (x - y)) := by rw [← e]
        _ ≤ max (v y) (v (x - y)) := v.map_add _ _
    rcases le_total (v y) (v (x - y)) with m | m
    · rw [max_eq_right m] at boolean_component_weight
      exact (mul_le_mul_right boolean_component_weight r).trans (h.trans (le_max_right _ _))
    · rw [max_eq_left m] at boolean_component_weight
      exact (mul_le_mul_right boolean_component_weight r).trans (le_max_left _ _)
  refine le_antisymm (key x y h) (key y x ?_)
  rwa [← Valuation.map_neg, neg_sub]

theorem max_valuation_strict_dominance {F : Type} [Field F] (v : Valuation F Γ) (x y : F) (r c : Γ)
    (h : v (x - y) < v y) : max (r * v x) c = max (r * v y) c := by
  rw [Valuation.map_eq_of_sub_lt v h]

theorem dir_valuation_max_eq_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (c : Fin 4 → F) (x0 : Γ) (phi_is_nonzero_2 phi_is_nonzero : F)
    (h : norm_sup S.base_valuation c * S.base_valuation (phi_is_nonzero_2 - phi_is_nonzero) ≤ x0) :
    log_cubed_bound (max (norm_sup (S.w d) c * S.w d phi_is_nonzero_2) x0) = log_cubed_bound (max (norm_sup S.base_valuation c * S.base_valuation phi_is_nonzero) x0) := by
  rw [valuation_max_eq_of_equiv ((equiv_2 (derivation_w_equiv S d) c).mul (derivation_w_equiv S d phi_is_nonzero_2)),
    max_valuation_approx_eq S.base_valuation phi_is_nonzero_2 phi_is_nonzero _ x0 h]

theorem dir_valuation_max_eq_case_analysis {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (c : Fin 4 → F) (x0 : Γ)
    (t0 : S.w d (c 0) = norm_sup (S.w d) c ↔ S.base_valuation (c 0) = norm_sup S.base_valuation c)
    (t2 : S.w d (c 2) = norm_sup (S.w d) c ↔ S.base_valuation (c 2) = norm_sup S.base_valuation c)
    (hA : S.base_valuation (c 0) = norm_sup S.base_valuation c → norm_sup S.base_valuation c * S.base_valuation (def_valuation_family_main_theorem_4 D (S.δ d) c - def_valuation_family_main_theorem_4 D S.δ0 c) ≤ x0)
    (hB : S.base_valuation (c 2) = norm_sup S.base_valuation c →
      norm_sup S.base_valuation c * S.base_valuation (def_valuation_family_main_theorem_5 D (S.δ d) c - def_valuation_family_main_theorem_5 D S.δ0 c) ≤ x0)
    (hB' : S.base_valuation (c 0) ≠ norm_sup S.base_valuation c → S.base_valuation (c 2) ≠ norm_sup S.base_valuation c →
      norm_sup S.base_valuation c * S.base_valuation (def_valuation_family_main_theorem_5 D (S.δ d) ![c 0, c 2, c 1, c 3] -
      def_valuation_family_main_theorem_5 D S.δ0 ![c 0, c 2, c 1, c 3]) ≤ x0) :
    log_cubed_bound (max (Le_one_valuation_le_one D (S.w d) (S.δ d) c) x0) = log_cubed_bound (max (Le_one_valuation_le_one D S.base_valuation S.δ0 c) x0) := by
  unfold Le_one_valuation_le_one
  by_cases e0 : S.base_valuation (c 0) = norm_sup S.base_valuation c
  · rw [if_pos e0, if_pos (t0.mpr e0)]; exact dir_valuation_max_eq_bound S d c x0 _ _ (hA e0)
  rw [if_neg e0, if_neg (mt t0.mp e0)]
  by_cases e2 : S.base_valuation (c 2) = norm_sup S.base_valuation c
  · rw [if_pos e2, if_pos (t2.mpr e2)]; exact dir_valuation_max_eq_bound S d c x0 _ _ (hB e2)
  rw [if_neg e2, if_neg (mt t2.mp e2)]
  exact dir_valuation_max_eq_bound S d c x0 _ _ (hB' e0 e2)

theorem max_mul_distrib_valuation_equivalence_properties (x y n : Γ) : max (x * n) (y * n) = max x y * n := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (mul_le_mul_left h n)]
  · rw [max_eq_left h, max_eq_left (mul_le_mul_left h n)]

theorem difference_of_squares_factorization {F : Type} [Field F] (x y : F) :
    x ^ 2 - y ^ 2 = (x - y) * ((x - y) + 2 * y) := by ring

theorem valuation_product_bound_valuation_equivalence_properties {F : Type} [Field F] (v : Valuation F Γ) (u m : F) (E M n : Γ)
    (hu : v u ≤ E * n ^ 3) (hm : v m = M * n ^ 3) :
    v (u * (u + 2 * m)) ≤ E * max E (v 2 * M) * (n ^ 3 * n ^ 3) := by
  have h2 : v (u + 2 * m) ≤ max E (v 2 * M) * n ^ 3 := by
    refine (v.map_add _ _).trans ?_
    rw [map_mul, hm, ← max_mul_distrib_valuation_equivalence_properties, ← mul_assoc]
    exact max_le_max hu le_rfl
  rw [map_mul]
  calc v u * v (u + 2 * m) ≤ (E * n ^ 3) * (max E (v 2 * M) * n ^ 3) :=
        mul_le_mul' hu h2
    _ = E * max E (v 2 * M) * (n ^ 3 * n ^ 3) := by
        simp only [mul_assoc, mul_comm, mul_left_comm]

theorem dir_valuation_bound_valuation_equivalence_properties_2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (c : Fin 4 → F) (h0 : S.base_valuation (c 0) = norm_sup S.base_valuation c) :
    norm_sup S.base_valuation c * S.base_valuation (def_valuation_family_main_theorem_4 D (S.δ d) c - def_valuation_family_main_theorem_4 D S.δ0 c) ≤
      S.base_valuation 8 * pair_sup D S.base_valuation c * max (S.base_valuation 8 * pair_sup D S.base_valuation c) (S.base_valuation 2 * extended_model D S.base_valuation S.δ0 c 0) := by
  by_cases hn : norm_sup S.base_valuation c = 0
  · rw [hn, zero_mul]; exact zero_le
  have e : def_valuation_family_main_theorem_4 D (S.δ d) c - def_valuation_family_main_theorem_4 D S.δ0 c =
      (scaled_cross_difference D (S.δ d) c 0 - scaled_cross_difference D S.δ0 c 0) *
        ((scaled_cross_difference D (S.δ d) c 0 - scaled_cross_difference D S.δ0 c 0) + 2 * scaled_cross_difference D S.δ0 c 0) / c 0 ^ 7 := by
    unfold def_valuation_family_main_theorem_4; rw [← difference_of_squares_factorization]; ring
  have hm : S.base_valuation (scaled_cross_difference D S.δ0 c 0) = extended_model D S.base_valuation S.δ0 c 0 * norm_sup S.base_valuation c ^ 3 := by
    unfold extended_model; rw [div_mul_cancel₀ _ (pow_ne_zero 3 hn)]
  have hu : S.base_valuation (scaled_cross_difference D (S.δ d) c 0 - scaled_cross_difference D S.δ0 c 0) ≤
      S.base_valuation 8 * pair_sup D S.base_valuation c * norm_sup S.base_valuation c ^ 3 := by
    rw [mul_assoc]; exact dir_difference_valuation_bound_valuation_equivalence_properties S d c 0
  have hp := valuation_product_bound_valuation_equivalence_properties S.base_valuation _ _ _ _ _ hu hm
  rw [e, map_div₀, map_pow, h0]
  have hpos : (0 : Γ) < norm_sup S.base_valuation c ^ 7 := pow_pos (zero_lt_iff.mpr hn) 7
  calc norm_sup S.base_valuation c * (S.base_valuation ((scaled_cross_difference D (S.δ d) c 0 - scaled_cross_difference D S.δ0 c 0) *
        ((scaled_cross_difference D (S.δ d) c 0 - scaled_cross_difference D S.δ0 c 0) + 2 * scaled_cross_difference D S.δ0 c 0)) / norm_sup S.base_valuation c ^ 7)
      ≤ norm_sup S.base_valuation c * (S.base_valuation 8 * pair_sup D S.base_valuation c *
          max (S.base_valuation 8 * pair_sup D S.base_valuation c) (S.base_valuation 2 * extended_model D S.base_valuation S.δ0 c 0) *
          (norm_sup S.base_valuation c ^ 3 * norm_sup S.base_valuation c ^ 3) / norm_sup S.base_valuation c ^ 7) := by
        refine mul_le_mul_right ?_ _
        exact div_le_div_of_nonneg_right hp (le_of_lt hpos)
    _ = _ := by
        have h_weight_3 : norm_sup S.base_valuation c ^ 7 = norm_sup S.base_valuation c * (norm_sup S.base_valuation c ^ 3 * norm_sup S.base_valuation c ^ 3) := by
          rw [← pow_add, ← pow_succ']
        rw [mul_div_assoc', div_eq_iff (ne_of_gt hpos), h_weight_3]
        ac_rfl

theorem dir_valuation_bound_valuation_equivalence_properties_3 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (c : Fin 4 → F) (h2 : S.base_valuation (c 2) = norm_sup S.base_valuation c) :
    norm_sup S.base_valuation c * S.base_valuation (def_valuation_family_main_theorem_5 D (S.δ d) c - def_valuation_family_main_theorem_5 D S.δ0 c) ≤
      S.base_valuation 8 * pair_sup D S.base_valuation c * max (S.base_valuation 8 * pair_sup D S.base_valuation c) (S.base_valuation 2 * extended_model D S.base_valuation S.δ0 c 2) := by
  by_cases hn : norm_sup S.base_valuation c = 0
  · rw [hn, zero_mul]; exact zero_le
  have e : def_valuation_family_main_theorem_5 D (S.δ d) c - def_valuation_family_main_theorem_5 D S.δ0 c = c 0 ^ 7 *
      ((scaled_cross_difference D (S.δ d) c 2 - scaled_cross_difference D S.δ0 c 2) *
        ((scaled_cross_difference D (S.δ d) c 2 - scaled_cross_difference D S.δ0 c 2) + 2 * scaled_cross_difference D S.δ0 c 2)) / c 2 ^ 14 := by
    unfold def_valuation_family_main_theorem_5; rw [← difference_of_squares_factorization]; ring
  have hm : S.base_valuation (scaled_cross_difference D S.δ0 c 2) = extended_model D S.base_valuation S.δ0 c 2 * norm_sup S.base_valuation c ^ 3 := by
    unfold extended_model; rw [div_mul_cancel₀ _ (pow_ne_zero 3 hn)]
  have hu : S.base_valuation (scaled_cross_difference D (S.δ d) c 2 - scaled_cross_difference D S.δ0 c 2) ≤
      S.base_valuation 8 * pair_sup D S.base_valuation c * norm_sup S.base_valuation c ^ 3 := by
    rw [mul_assoc]; exact dir_difference_valuation_bound_valuation_equivalence_properties S d c 2
  have hp := valuation_product_bound_valuation_equivalence_properties S.base_valuation _ _ _ _ _ hu hm
  have h0 : S.base_valuation (c 0) ≤ norm_sup S.base_valuation c :=
    Finset.le_sup (f := fun j => S.base_valuation (c j)) (Finset.mem_univ 0)
  rw [e, map_div₀, map_mul, map_pow, map_pow, h2]
  have hpos : (0 : Γ) < norm_sup S.base_valuation c ^ 14 := pow_pos (zero_lt_iff.mpr hn) 14
  calc norm_sup S.base_valuation c * (S.base_valuation (c 0) ^ 7 * S.base_valuation ((scaled_cross_difference D (S.δ d) c 2 - scaled_cross_difference D S.δ0 c 2) *
        ((scaled_cross_difference D (S.δ d) c 2 - scaled_cross_difference D S.δ0 c 2) + 2 * scaled_cross_difference D S.δ0 c 2)) / norm_sup S.base_valuation c ^ 14)
      ≤ norm_sup S.base_valuation c * (norm_sup S.base_valuation c ^ 7 * (S.base_valuation 8 * pair_sup D S.base_valuation c *
          max (S.base_valuation 8 * pair_sup D S.base_valuation c) (S.base_valuation 2 * extended_model D S.base_valuation S.δ0 c 2) *
          (norm_sup S.base_valuation c ^ 3 * norm_sup S.base_valuation c ^ 3)) / norm_sup S.base_valuation c ^ 14) := by
        refine mul_le_mul_right ?_ _
        exact div_le_div_of_nonneg_right (mul_le_mul' (pow_le_pow_left₀ zero_le h0 7) hp)
          (le_of_lt hpos)
    _ = _ := by
        have monomial_le_g : norm_sup S.base_valuation c ^ 14 =
            norm_sup S.base_valuation c * (norm_sup S.base_valuation c ^ 7 * (norm_sup S.base_valuation c ^ 3 * norm_sup S.base_valuation c ^ 3)) := by
          rw [← pow_add, ← pow_add, ← pow_succ']
        rw [mul_div_assoc', div_eq_iff (ne_of_gt hpos), monomial_le_g]
        ac_rfl

theorem fin4_sup_as_nested_max_valuation_equivalence_properties_2 (f : Fin 4 → Γ) :
    Finset.univ.sup f = max (f 0) (max (f 1) (max (f 2) (f 3))) := by
  simp [Fin.univ_succ, Finset.sup_insert]


theorem valuation_max_invariant_under_cyclic_shift {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) (k : Fin 4) :
    norm_sup w (four_permutations k c) = norm_sup w c := by
  fin_cases k <;> simp [four_permutations, swap_last_two, norm_sup, fin4_sup_as_nested_max_valuation_equivalence_properties_2] <;> ac_rfl


theorem max_valuation_attained_at_two_indices {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (k : Fin 4) (hk : w (a k) = norm_sup w a) :
    ∃ j, j ≠ k ∧ w (a j) = norm_sup w a := by
  by_contra hc
  push Not at hc
  have lt : ∀ j, j ≠ k → w (a j ^ 8) < norm_sup w a ^ 8 := fun j hj => by
    rw [map_pow]
    exact pow_lt_pow_left₀ (lt_of_le_of_ne (Finset.le_sup (f := fun i => w (a i))
      (Finset.mem_univ j)) (hc j hj)) zero_le (by norm_num)
  have top : w (a k ^ 8) = norm_sup w a ^ 8 := by rw [map_pow, hk]
  have key : ∀ x y t : F, w x < norm_sup w a ^ 8 → w y < norm_sup w a ^ 8 → w t < norm_sup w a ^ 8 →
      w (x + y - t) < norm_sup w a ^ 8 := fun x y t hx hy ht =>
    (w.map_sub _ _).trans_lt (max_lt ((w.map_add _ _).trans_lt (max_lt hx hy)) ht)
  have k_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  rcases k_cases with rfl | rfl | rfl | rfl
  · have e : a 0 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 3 ^ 8 := by linear_combination heq
    have := key _ _ _ (lt 1 (by decide)) (lt 2 (by decide)) (lt 3 (by decide))
    rw [← e, top] at this
    exact lt_irrefl _ this
  · have e : a 1 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 2 ^ 8 := by linear_combination -heq
    have := key _ _ _ (lt 0 (by decide)) (lt 3 (by decide)) (lt 2 (by decide))
    rw [← e, top] at this
    exact lt_irrefl _ this
  · have e : a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 1 ^ 8 := by linear_combination -heq
    have := key _ _ _ (lt 0 (by decide)) (lt 3 (by decide)) (lt 1 (by decide))
    rw [← e, top] at this
    exact lt_irrefl _ this
  · have e : a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 0 ^ 8 := by linear_combination heq
    have := key _ _ _ (lt 1 (by decide)) (lt 2 (by decide)) (lt 0 (by decide))
    rw [← e, top] at this
    exact lt_irrefl _ this


theorem max_valuation_exactly_two_indices {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (k l : Fin 4) (exists_compatible_beta : k ≠ l)
    (hs : ∀ m, m ≠ k → m ≠ l → w (a m) < norm_sup w a) :
    w (a k) = norm_sup w a ∧ w (a l) = norm_sup w a := by
  obtain ⟨t, -, ht⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (a i))
  have ht' : w (a t) = norm_sup w a := ht.symm
  obtain ⟨t', htt', ht''⟩ := max_valuation_attained_at_two_indices w a heq t ht'
  have mem : ∀ m, w (a m) = norm_sup w a → m = k ∨ m = l := fun m hm => by
    by_contra hc
    push Not at hc
    exact (hs m hc.1 hc.2).ne hm
  rcases mem t ht' with rfl | rfl <;> rcases mem t' ht'' with rfl | rfl
  · exact absurd rfl htt'
  · exact ⟨ht', ht''⟩
  · exact ⟨ht'', ht'⟩
  · exact absurd rfl htt'


theorem small_valuation_implies_strict_max {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (hb : b 0 ≠ 0)
    (h : term_qmmesj w b < 1) : w (b 0) < norm_sup w b ∧ w (b 1) < norm_sup w b := by
  have h0 : 0 < norm_sup w b := lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hb))
    (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0))
  rw [term_qmmesj, div_lt_one₀ h0] at h
  exact max_lt_iff.mp h


theorem derivation_valuation_max_equivalence {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hb : c 0 ≠ 0) (h : term_qmmesj S.base_valuation c < 1)
    (j : Fin 4) : S.w d (c j) = norm_sup (S.w d) c ↔ S.base_valuation (c j) = norm_sup S.base_valuation c := by
  have cls : ∀ v : Valuation F Γ, term_qmmesj v c < 1 →
      v (c 0) < norm_sup v c ∧ v (c 1) < norm_sup v c ∧ v (c 2) = norm_sup v c ∧ v (c 3) = norm_sup v c := by
    intro v boolean_component_weight
    obtain ⟨relative_measure_of_cell_submodule, l1⟩ := small_valuation_implies_strict_max v c hb boolean_component_weight
    obtain ⟨e2, ratio_bilinear_derivation_difference⟩ := max_valuation_exactly_two_indices v c heq 2 3 (by decide) fun m h2 h3 => by
      fin_cases m
      · exact relative_measure_of_cell_submodule
      · exact l1
      · exact absurd rfl h2
      · exact absurd rfl h3
    exact ⟨relative_measure_of_cell_submodule, l1, e2, ratio_bilinear_derivation_difference⟩
  obtain ⟨a0, a1, a2, a3⟩ := cls _ (small_valuation_transfer_between_valuations S d c h)
  obtain ⟨index_three, g23_has_valuation_one, product_le_exponential, card_le_two_pow_threshold⟩ := cls _ h
  fin_cases j
  · exact ⟨fun e => absurd e a0.ne, fun e => absurd e index_three.ne⟩
  · exact ⟨fun e => absurd e a1.ne, fun e => absurd e g23_has_valuation_one.ne⟩
  · exact ⟨fun _ => product_le_exponential, fun _ => a2⟩
  · exact ⟨fun _ => card_le_two_pow_threshold, fun _ => a3⟩

theorem derivation_valuation_max_equivalence_shifted {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hb : c 0 ≠ 0) (h : term_qmmesj S.base_valuation c < 1)
    (k i : Fin 4) :
    S.w d (four_permutations k c i) = norm_sup (S.w d) (four_permutations k c) ↔ S.base_valuation (four_permutations k c i) = norm_sup S.base_valuation (four_permutations k c) := by
  rw [valuation_max_invariant_under_cyclic_shift, valuation_max_invariant_under_cyclic_shift]
  have key := derivation_valuation_max_equivalence S d c heq hb h
  fin_cases k <;> fin_cases i <;>
    first | exact key 0 | exact key 1 | exact key 2 | exact key 3

theorem additive_in_error {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a y e : Fin 4 → F) (φ : F) (k : Fin 4) :
    three_by_three_determinant_minor D a (fun i => y i + φ * D (a i) + e i) k = three_by_three_determinant_minor D a y k + three_by_three_determinant_minor D a e k := by
  simp only [three_by_three_determinant_minor, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem expansion_in_error {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a e : Fin 4 → F) (k : Fin 4) :
    three_by_three_determinant_minor D a e k = e (k.succAbove 2) * pairwise_wronskian D a (k.succAbove 0) (k.succAbove 1) -
      e (k.succAbove 1) * pairwise_wronskian D a (k.succAbove 0) (k.succAbove 2) +
      e (k.succAbove 0) * pairwise_wronskian D a (k.succAbove 1) (k.succAbove 2) := by
  simp only [three_by_three_determinant_minor, pairwise_wronskian, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem valuation_bound_on_difference {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (b : Fin 4 → F) (k : Fin 4) :
    S.base_valuation (scaled_cross_difference D (S.δ d) b k - scaled_cross_difference D S.δ0 b k) ≤ S.base_valuation 8 * max (max
      (S.base_valuation (b (k.succAbove 2)) * S.base_valuation (pairwise_wronskian D b (k.succAbove 0) (k.succAbove 1)))
      (S.base_valuation (b (k.succAbove 1)) * S.base_valuation (pairwise_wronskian D b (k.succAbove 0) (k.succAbove 2))))
      (S.base_valuation (b (k.succAbove 0)) * S.base_valuation (pairwise_wronskian D b (k.succAbove 1) (k.succAbove 2))) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  set e : Fin 4 → F := fun i => S.δ d (b i) - S.δ0 (b i) - φ * D (b i) with he
  have hφ' : ∀ i, S.base_valuation (e i) ≤ S.base_valuation 2 * S.base_valuation (b i) := by
    intro i
    have := hφ (b i)
    rwa [Nat.cast_ofNat] at this
  have hcol : (S.δ d ∘ b) = fun i => (S.δ0 ∘ b) i + φ * D (b i) + e i := by
    funext i; simp only [Function.comp, he]; ring
  have hdiff : scaled_cross_difference D (S.δ d) b k - scaled_cross_difference D S.δ0 b k = 4 * three_by_three_determinant_minor D b e k := by
    unfold scaled_cross_difference; rw [hcol, additive_in_error]; ring
  have term : ∀ i s t, S.base_valuation (e i * pairwise_wronskian D b s t) ≤
      S.base_valuation 2 * (S.base_valuation (b i) * S.base_valuation (pairwise_wronskian D b s t)) := by
    intro i s t
    rw [map_mul, ← mul_assoc]
    exact mul_le_mul_left (hφ' i) _
  rw [hdiff, map_mul, expansion_in_error]
  have z_sub_x_ne_zero : S.base_valuation 8 = S.base_valuation 4 * S.base_valuation 2 := by rw [← map_mul]; norm_num
  rw [z_sub_x_ne_zero, mul_assoc]
  refine mul_le_mul_right ?_ _
  refine Valuation.map_add_le _ (Valuation.map_sub_le _ ?_ ?_) ?_
  · exact (term _ _ _).trans (mul_le_mul_right ((le_max_left _ _).trans (le_max_left _ _)) _)
  · exact (term _ _ _).trans (mul_le_mul_right ((le_max_right _ _).trans (le_max_left _ _)) _)
  · exact (term _ _ _).trans (mul_le_mul_right (le_max_right _ _) _)

namespace valuation_permutation_invariance

theorem max_coincidence_valuation_permutation_invariance_2_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (c : Fin 4 → F) (x0 : Γ)
    (phi_is_nonzero_2 phi_is_nonzero : F) (h : norm_sup S.base_valuation c * S.base_valuation (phi_is_nonzero_2 - phi_is_nonzero) ≤ x0 ∨ S.base_valuation (phi_is_nonzero_2 - phi_is_nonzero) < S.base_valuation phi_is_nonzero) :
    log_cubed_bound (max (norm_sup (S.w d) c * S.w d phi_is_nonzero_2) x0) = log_cubed_bound (max (norm_sup S.base_valuation c * S.base_valuation phi_is_nonzero) x0) := by
  rw [valuation_max_eq_of_equiv ((equiv_2 (derivation_w_equiv S d) c).mul (derivation_w_equiv S d phi_is_nonzero_2))]
  rcases h with h | h
  · rw [max_valuation_approx_eq S.base_valuation phi_is_nonzero_2 phi_is_nonzero _ x0 h]
  · rw [max_valuation_strict_dominance S.base_valuation phi_is_nonzero_2 phi_is_nonzero _ x0 h]

theorem max_coincidence_valuation_permutation_invariance_2_3 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (x0 : Γ)
    (hA : S.base_valuation (c 0) = norm_sup S.base_valuation c →
      norm_sup S.base_valuation c * S.base_valuation (def_valuation_family_main_theorem_4 D (S.δ d) c - def_valuation_family_main_theorem_4 D S.δ0 c) ≤ x0 ∨
        S.base_valuation (def_valuation_family_main_theorem_4 D (S.δ d) c - def_valuation_family_main_theorem_4 D S.δ0 c) < S.base_valuation (def_valuation_family_main_theorem_4 D S.δ0 c))
    (hB : S.base_valuation (c 2) = norm_sup S.base_valuation c →
      norm_sup S.base_valuation c * S.base_valuation (def_valuation_family_main_theorem_5 D (S.δ d) c - def_valuation_family_main_theorem_5 D S.δ0 c) ≤ x0 ∨
        S.base_valuation (def_valuation_family_main_theorem_5 D (S.δ d) c - def_valuation_family_main_theorem_5 D S.δ0 c) < S.base_valuation (def_valuation_family_main_theorem_5 D S.δ0 c))
    (hB' : S.base_valuation (c 1) = norm_sup S.base_valuation c → S.base_valuation (c 3) = norm_sup S.base_valuation c →
      norm_sup S.base_valuation c * S.base_valuation (def_valuation_family_main_theorem_5 D (S.δ d) ![c 0, c 2, c 1, c 3] -
          def_valuation_family_main_theorem_5 D S.δ0 ![c 0, c 2, c 1, c 3]) ≤ x0 ∨
        S.base_valuation (def_valuation_family_main_theorem_5 D (S.δ d) ![c 0, c 2, c 1, c 3] - def_valuation_family_main_theorem_5 D S.δ0 ![c 0, c 2, c 1, c 3]) <
          S.base_valuation (def_valuation_family_main_theorem_5 D S.δ0 ![c 0, c 2, c 1, c 3]))
    (coeff_valuation_bound : S.base_valuation (c 0) = norm_sup S.base_valuation c → S.base_valuation (c 2) = norm_sup S.base_valuation c →
      norm_sup S.base_valuation c * S.base_valuation (def_valuation_family_main_theorem_4 D S.δ0 c - def_valuation_family_main_theorem_5 D S.δ0 c) ≤ x0)
    (h_kronecker_delta_7 : S.base_valuation (c 0) = norm_sup S.base_valuation c → S.base_valuation (c 1) = norm_sup S.base_valuation c → S.base_valuation (c 3) = norm_sup S.base_valuation c →
      norm_sup S.base_valuation c * S.base_valuation (def_valuation_family_main_theorem_4 D S.δ0 c - def_valuation_family_main_theorem_5 D S.δ0 ![c 0, c 2, c 1, c 3]) ≤ x0)
    (h_kronecker : S.base_valuation (c 0) < norm_sup S.base_valuation c → S.base_valuation (c 1) = norm_sup S.base_valuation c → S.base_valuation (c 2) = norm_sup S.base_valuation c →
      S.base_valuation (c 3) = norm_sup S.base_valuation c →
      norm_sup S.base_valuation c * S.base_valuation (def_valuation_family_main_theorem_5 D S.δ0 c - def_valuation_family_main_theorem_5 D S.δ0 ![c 0, c 2, c 1, c 3]) ≤ x0) :
    log_cubed_bound (max (Le_one_valuation_le_one D (S.w d) (S.δ d) c) x0) = log_cubed_bound (max (Le_one_valuation_le_one D S.base_valuation S.δ0 c) x0) := by
  have weight_le_of_val_zero_le : ∀ v : Valuation F Γ, ∀ i, v (c i) ≤ norm_sup v c := fun v i =>
    Finset.le_sup (f := fun j => v (c j)) (Finset.mem_univ i)
  unfold Le_one_valuation_le_one
  by_cases d0 : S.w d (c 0) = norm_sup (S.w d) c
  · have a0 := dir_valuation_min_transfer S d c 0 d0
    rw [if_pos d0, if_pos a0]
    exact max_coincidence_valuation_permutation_invariance_2_2 S d c x0 _ _ (hA a0)
  rw [if_neg d0]
  by_cases d2 : S.w d (c 2) = norm_sup (S.w d) c
  · have a2 := dir_valuation_min_transfer S d c 2 d2
    rw [if_pos d2, max_coincidence_valuation_permutation_invariance_2_2 S d c x0 _ _ (hB a2)]
    by_cases a0 : S.base_valuation (c 0) = norm_sup S.base_valuation c
    · rw [if_pos a0, max_valuation_approx_eq S.base_valuation _ _ _ x0 (coeff_valuation_bound a0 a2)]
    · rw [if_neg a0, if_pos a2]
  rw [if_neg d2]
  obtain ⟨d1, d3⟩ := max_valuation_exactly_two_indices (S.w d) c heq 1 3 (by decide) fun m h1 h3 => by
    fin_cases m
    · exact lt_of_le_of_ne (weight_le_of_val_zero_le _ 0) d0
    · exact absurd rfl h1
    · exact lt_of_le_of_ne (weight_le_of_val_zero_le _ 2) d2
    · exact absurd rfl h3
  have a1 := dir_valuation_min_transfer S d c 1 d1
  have a3 := dir_valuation_min_transfer S d c 3 d3
  rw [max_coincidence_valuation_permutation_invariance_2_2 S d c x0 _ _ (hB' a1 a3)]
  by_cases a0 : S.base_valuation (c 0) = norm_sup S.base_valuation c
  · rw [if_pos a0, max_valuation_approx_eq S.base_valuation _ _ _ x0 (h_kronecker_delta_7 a0 a1 a3)]
  rw [if_neg a0]
  by_cases a2 : S.base_valuation (c 2) = norm_sup S.base_valuation c
  · rw [if_pos a2,
      max_valuation_approx_eq S.base_valuation _ _ _ x0 (h_kronecker (lt_of_le_of_ne (weight_le_of_val_zero_le _ 0) a0) a1 a2 a3)]
  rw [if_neg a2]

theorem finset_sup_surjective_invariant {ι : Type*} [Fintype ι] (σ : ι → ι) (hσ : Function.Surjective σ)
    (f : ι → Γ) : Finset.univ.sup (fun i => f (σ i)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun j _ => ?_
    obtain ⟨i, rfl⟩ := hσ j
    exact Finset.le_sup (f := fun i => f (σ i)) (Finset.mem_univ i)

theorem max_valuation_surjective_invariance {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (σ : Fin 4 → Fin 4)
    (hσ : Function.Surjective σ) :
    norm_sup w (c ∘ σ) = norm_sup w c ∧ pair_sup D w (c ∘ σ) = pair_sup D w c := by
  have h1 : norm_sup w (c ∘ σ) = norm_sup w c :=
    finset_sup_surjective_invariant σ hσ (fun i => w (c i))
  refine ⟨h1, ?_⟩
  unfold pair_sup
  rw [h1]
  congr 1
  have hs : Function.Surjective (fun q : Fin 4 × Fin 4 => (σ q.1, σ q.2)) := by
    intro q
    obtain ⟨i, hi⟩ := hσ q.1
    obtain ⟨j, hj⟩ := hσ q.2
    exact ⟨(i, j), by simp [hi, hj]⟩
  exact finset_sup_surjective_invariant _ hs (fun q => w (pairwise_wronskian D c q.1 q.2))

theorem surjective_invariance {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (σ : Fin 4 → Fin 4) (hσ : Function.Surjective σ)
    (hm : ∀ k, w (scaled_cross_difference D δ (c ∘ σ) k) = w (scaled_cross_difference D δ c (σ k))) :
    def_valuation_family_main_theorem_8 D w δ (c ∘ σ) = def_valuation_family_main_theorem_8 D w δ c := by
  unfold def_valuation_family_main_theorem_8
  have h1 := (max_valuation_surjective_invariance D w c σ hσ).1
  have : extended_model D w δ (c ∘ σ) = fun k => extended_model D w δ c (σ k) := by
    funext k
    simp only [extended_model, h1, hm]
  rw [this]
  exact finset_sup_surjective_invariant σ hσ (extended_model D w δ c)

theorem valuation_neg_invariant_valuation_permutation_invariance_2 {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (h : x = y ∨ x = -y) : w x = w y := by
  rcases h with h | h
  · rw [h]
  · rw [h, Valuation.map_neg]

theorem permutation_commute {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (σ : Fin 4 → Fin 4)
    (hσ : σ = ![1, 0, 3, 2] ∨ σ = ![2, 3, 0, 1] ∨ σ = ![3, 2, 1, 0] ∨ σ = ![0, 2, 1, 3])
    (k : Fin 4) : w (scaled_cross_difference D δ (c ∘ σ) k) = w (scaled_cross_difference D δ c (σ k)) := by
  apply valuation_neg_invariant_valuation_permutation_invariance_2
  apply mul_self_eq_mul_self_iff.1
  rcases hσ with rfl | rfl | rfl | rfl <;> fin_cases k <;>
    simp [scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three, Fin.succAbove, Function.comp,
      -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;>
    ring1

theorem permuted_vector_negation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    scaled_cross_difference D δ ![c 0, c 2, c 1, c 3] 0 = -scaled_cross_difference D δ c 0 := by
  simp [scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three, Fin.succAbove, Function.comp]
  ring
theorem permutation_invariance_of_valuation_quantities {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) :
    (∀ k, norm_sup w (four_permutations k c) = norm_sup w c ∧ pair_sup D w (four_permutations k c) = pair_sup D w c ∧
      def_valuation_family_main_theorem_8 D w δ (four_permutations k c) = def_valuation_family_main_theorem_8 D w δ c) ∧
    norm_sup w ![c 0, c 2, c 1, c 3] = norm_sup w c ∧ pair_sup D w ![c 0, c 2, c 1, c 3] = pair_sup D w c ∧
      def_valuation_family_main_theorem_8 D w δ ![c 0, c 2, c 1, c 3] = def_valuation_family_main_theorem_8 D w δ c ∧ def_valuation_family_main_theorem_4 D δ ![c 0, c 2, c 1, c 3] = def_valuation_family_main_theorem_4 D δ c := by
  have hK : ∀ k : Fin 4, ∃ σ : Fin 4 → Fin 4, four_permutations k c = c ∘ σ ∧
      (σ = ![1, 0, 3, 2] ∨ σ = ![2, 3, 0, 1] ∨ σ = ![3, 2, 1, 0] ∨ σ = ![0, 2, 1, 3]) ∨
      four_permutations k c = c := by
    intro k
    fin_cases k
    · exact ⟨id, Or.inr rfl⟩
    · exact ⟨![1, 0, 3, 2], Or.inl ⟨by funext i; fin_cases i <;> rfl, Or.inl rfl⟩⟩
    · exact ⟨![2, 3, 0, 1], Or.inl ⟨by funext i; fin_cases i <;> rfl, Or.inr (Or.inl rfl)⟩⟩
    · exact ⟨![3, 2, 1, 0], Or.inl ⟨by funext i; fin_cases i <;> rfl,
        Or.inr (Or.inr (Or.inl rfl))⟩⟩
  have hsurj : ∀ σ : Fin 4 → Fin 4,
      (σ = ![1, 0, 3, 2] ∨ σ = ![2, 3, 0, 1] ∨ σ = ![3, 2, 1, 0] ∨ σ = ![0, 2, 1, 3]) →
      Function.Surjective σ := by
    intro σ hσ
    rcases hσ with rfl | rfl | rfl | rfl <;> decide
  have cubic_diophantine_bound_for_helper_fn : ∀ σ : Fin 4 → Fin 4,
      (σ = ![1, 0, 3, 2] ∨ σ = ![2, 3, 0, 1] ∨ σ = ![3, 2, 1, 0] ∨ σ = ![0, 2, 1, 3]) →
      norm_sup w (c ∘ σ) = norm_sup w c ∧ pair_sup D w (c ∘ σ) = pair_sup D w c ∧ def_valuation_family_main_theorem_8 D w δ (c ∘ σ) = def_valuation_family_main_theorem_8 D w δ c :=
    fun σ hσ => ⟨(max_valuation_surjective_invariance D w c σ (hsurj σ hσ)).1,
      (max_valuation_surjective_invariance D w c σ (hsurj σ hσ)).2,
      surjective_invariance D w δ c σ (hsurj σ hσ) (permutation_commute D w δ c σ hσ)⟩
  have theta_series_eq : (![c 0, c 2, c 1, c 3] : Fin 4 → F) = c ∘ ![0, 2, 1, 3] := by
    funext i; fin_cases i <;> rfl
  have hS := cubic_diophantine_bound_for_helper_fn ![0, 2, 1, 3] (Or.inr (Or.inr (Or.inr rfl)))
  rw [← theta_series_eq] at hS
  refine ⟨fun k => ?_, hS.1, hS.2.1, hS.2.2, ?_⟩
  · obtain ⟨σ, ⟨h, hσ⟩ | h⟩ := hK k
    · rw [h]; exact cubic_diophantine_bound_for_helper_fn σ hσ
    · rw [h]; exact ⟨rfl, rfl, rfl⟩
  · unfold def_valuation_family_main_theorem_4
    rw [permuted_vector_negation]
    simp only [pairwise_wronskian, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring

theorem componentwise_bound_from_global_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (c : Fin 4 → F) (k : Fin 4) (x0 : Γ)
    (h : S.base_valuation 8 * pair_sup D S.base_valuation c * max (S.base_valuation 8 * pair_sup D S.base_valuation c) (S.base_valuation 2 * def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 c) ≤ x0) :
    S.base_valuation 8 * pair_sup D S.base_valuation c * max (S.base_valuation 8 * pair_sup D S.base_valuation c) (S.base_valuation 2 * extended_model D S.base_valuation S.δ0 c k) ≤ x0 := by
  refine le_trans ?_ h
  have hk : extended_model D S.base_valuation S.δ0 c k ≤ def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 c :=
    Finset.le_sup (f := extended_model D S.base_valuation S.δ0 c) (Finset.mem_univ k)
  gcongr


theorem valuation_bounds_for_permuted_differences {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (c : Fin 4 → F) (x0 : Γ)
    (h : S.base_valuation 8 * pair_sup D S.base_valuation c * max (S.base_valuation 8 * pair_sup D S.base_valuation c) (S.base_valuation 2 * def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 c) ≤ x0) :
    (S.base_valuation (c 0) = norm_sup S.base_valuation c → norm_sup S.base_valuation c * S.base_valuation (def_valuation_family_main_theorem_4 D (S.δ d) c - def_valuation_family_main_theorem_4 D S.δ0 c) ≤ x0) ∧
    (S.base_valuation (c 2) = norm_sup S.base_valuation c → norm_sup S.base_valuation c * S.base_valuation (def_valuation_family_main_theorem_5 D (S.δ d) c - def_valuation_family_main_theorem_5 D S.δ0 c) ≤ x0) ∧
    (S.base_valuation (c 1) = norm_sup S.base_valuation c → norm_sup S.base_valuation c * S.base_valuation (def_valuation_family_main_theorem_5 D (S.δ d) ![c 0, c 2, c 1, c 3] -
      def_valuation_family_main_theorem_5 D S.δ0 ![c 0, c 2, c 1, c 3]) ≤ x0) := by
  refine ⟨fun h0 => (dir_valuation_bound_valuation_equivalence_properties_2 S d c h0).trans (componentwise_bound_from_global_bound S c 0 x0 h),
    fun h2 => (dir_valuation_bound_valuation_equivalence_properties_3 S d c h2).trans (componentwise_bound_from_global_bound S c 2 x0 h), fun h1 => ?_⟩
  obtain ⟨-, hnA, hep, hjm, -⟩ := permutation_invariance_of_valuation_quantities D S.base_valuation S.δ0 c
  have h2' : S.base_valuation (![c 0, c 2, c 1, c 3] 2) = norm_sup S.base_valuation ![c 0, c 2, c 1, c 3] := by
    rw [hnA]; exact h1
  have hb := dir_valuation_bound_valuation_equivalence_properties_3 S d ![c 0, c 2, c 1, c 3] h2'
  rw [hnA, hep] at hb
  refine hb.trans (le_trans ?_ h)
  have hk : extended_model D S.base_valuation S.δ0 ![c 0, c 2, c 1, c 3] 2 ≤ def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 c := by
    rw [← hjm]; exact Finset.le_sup (f := extended_model D S.base_valuation S.δ0 _) (Finset.mem_univ 2)
  gcongr

theorem octic_power_identity {F : Type} [Field F] [CharZero F]
    (a0 a1 a2 a3 d0 d1 d2 d3 e0 e1 e2 ratio_bilinear_derivation_difference : F)
    (h0 : a0 ^ 8 + a3 ^ 8 = a1 ^ 8 + a2 ^ 8)
    (h1 : a0 ^ 7 * d0 + a3 ^ 7 * d3 = a1 ^ 7 * d1 + a2 ^ 7 * d2)
    {p_inverse_properties linear_relation intersection_preserves_invariants h_pp_nonneg h_pp_eq_e2 m0 max_val_second_pair H y K G : F}
    (perm_valuation_pair : p_inverse_properties = a0 * d1 - a1 * d0) (lin_rel_bound : linear_relation = a0 * d3 - a3 * d0)
    (ne_proof : intersection_preserves_invariants = a1 * d2 - a2 * d1) (h_extra_21 : h_pp_nonneg = a1 * d3 - a3 * d1)
    (h_prime_cases : h_pp_eq_e2 = a2 * d3 - a3 * d2)
    (hm0 : m0 = 4 * (ratio_bilinear_derivation_difference * intersection_preserves_invariants - e2 * h_pp_nonneg + e1 * h_pp_eq_e2))
    (exponential_inverse_for_level_two : max_val_second_pair = 4 * (ratio_bilinear_derivation_difference * p_inverse_properties - e1 * linear_relation + e0 * h_pp_nonneg))
    (hH : H = 4 * (a0 ^ 7 * e0 + a3 ^ 7 * ratio_bilinear_derivation_difference - a1 ^ 7 * e1 - a2 ^ 7 * e2) +
      (a0 ^ 4 + a3 ^ 4 - a1 ^ 4 - a2 ^ 4) ^ 2 / 2)
    (hy : y = (a0 ^ 4 - a1 ^ 4) * (a0 ^ 4 - a2 ^ 4) +
      (a0 ^ 4 + a3 ^ 4 - a1 ^ 4 - a2 ^ 4) * a3 ^ 4)
    (hK : K = (a0 ^ 8 - a1 ^ 8) * (a0 ^ 8 - a2 ^ 8))
    (hG : G = (a0 ^ 4 - a1 ^ 4) * (a0 ^ 4 - a2 ^ 4) *
      ((a0 ^ 4 + a3 ^ 4 - a1 ^ 4 - a2 ^ 4) * a3 ^ 4 - a0 ^ 4 * (a1 ^ 4 + a2 ^ 4)) + a3 ^ 8 * y) :
    (m0 ^ 2 + a1 * a2 * h_pp_nonneg * h_pp_eq_e2) * a2 ^ 14 -
        a0 ^ 7 * (a0 ^ 7 * max_val_second_pair ^ 2 + h_pp_nonneg * (a2 ^ 8 * a3 * p_inverse_properties + (a0 ^ 8 - a1 ^ 8) * a0 * h_pp_nonneg)) =
      2 * (a2 ^ 7 * m0 * (H - y) * h_pp_nonneg + H * y * h_pp_nonneg ^ 2 - (K + G) * h_pp_nonneg ^ 2) -
        H ^ 2 * h_pp_nonneg ^ 2 := by
  have r1 : a2 ^ 7 * m0 + a0 ^ 7 * max_val_second_pair = (H - y) * h_pp_nonneg := by
    subst perm_valuation_pair lin_rel_bound ne_proof h_extra_21 h_prime_cases hm0 exponential_inverse_for_level_two hH hy
    linear_combination (a1 * d3 / 2 - a3 * d1 / 2 + 4 * d1 * ratio_bilinear_derivation_difference - 4 * d3 * e1) * h0 +
      (-4 * a1 * ratio_bilinear_derivation_difference + 4 * a3 * e1) * h1
  have r2 : a1 * a2 ^ 15 * h_pp_eq_e2 - a0 ^ 7 * a2 ^ 8 * a3 * p_inverse_properties -
      a0 ^ 8 * (a0 ^ 8 - a1 ^ 8) * h_pp_nonneg = -K * h_pp_nonneg := by
    subst perm_valuation_pair h_extra_21 h_prime_cases hK
    linear_combination (-a1 * a2 ^ 8 * d3) * h0 + (a1 * a2 ^ 8 * a3) * h1
  have real_inequality_convexity : y ^ 2 = K + 2 * G := by
    subst hG hK hy
    linear_combination (-a3 ^ 8) * h0
  linear_combination (a2 ^ 7 * m0 - a0 ^ 7 * max_val_second_pair - (H - y) * h_pp_nonneg) * r1 + h_pp_nonneg * r2 +
    (-h_pp_nonneg ^ 2) * real_inequality_convexity

theorem valuation_bound_minus (hR : uniform_shift_bound_section_bundle_quotient) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : approximation_sequence 2 w δ) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (kernel_nonzero_3 : ∀ j, c j ≠ 0) (h0 : w (c 0) = norm_sup w c) (h2' : w (c 2) = norm_sup w c) :
    norm_sup w c * w (def_valuation_family_main_theorem_4 D δ c - def_valuation_family_main_theorem_5 D δ c) ≤ w 2 * max (pair_sup D w c) (def_valuation_family_main_theorem_8 D w δ c) ^ 2 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have valuation_bound_submodule_2 : norm_sup w c ≠ 0 := by rw [← h0]; exact (Valuation.ne_zero_iff w).mpr (kernel_nonzero_3 0)
  have h_pos_n : (0 : Γ) < norm_sup w c := zero_lt_iff.mpr valuation_bound_submodule_2
  have h21 : w 2 ≤ 1 := h2.le
  have hc : ∀ i, w (c i) ≤ norm_sup w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have hp : ∀ i j, w (pairwise_wronskian D c i j) ≤ max (pair_sup D w c) (def_valuation_family_main_theorem_8 D w δ c) * norm_sup w c ^ 2 := by
    intro i j
    have e : pair_sup D w c * norm_sup w c ^ 2 =
        Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D c q.1 q.2) := by
      unfold pair_sup; rw [div_mul_cancel₀ _ (pow_ne_zero 2 valuation_bound_submodule_2)]
    have h1 : w (pairwise_wronskian D c i j) ≤ pair_sup D w c * norm_sup w c ^ 2 := by
      rw [e]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D c q.1 q.2))
        (Finset.mem_univ (i, j))
    exact h1.trans (mul_le_mul' (le_max_left _ _) le_rfl)
  have hm : ∀ k, w (scaled_cross_difference D δ c k) ≤ max (pair_sup D w c) (def_valuation_family_main_theorem_8 D w δ c) * norm_sup w c ^ 3 := by
    intro k
    have h1 : extended_model D w δ c k ≤ def_valuation_family_main_theorem_8 D w δ c := Finset.le_sup (f := extended_model D w δ c) (Finset.mem_univ k)
    have e : w (scaled_cross_difference D δ c k) = extended_model D w δ c k * norm_sup w c ^ 3 := by
      unfold extended_model; rw [div_mul_cancel₀ _ (pow_ne_zero 3 valuation_bound_submodule_2)]
    rw [e]; exact mul_le_mul' (h1.trans (le_max_right _ _)) le_rfl
  have hD : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2) := by
    have e := congrArg D heq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat,
      Nat.reduceSub] at e
    linear_combination e / 8
  have hm0 : scaled_cross_difference D δ c 0 = 4 * (δ (c 3) * pairwise_wronskian D c 1 2 - δ (c 2) * pairwise_wronskian D c 1 3 +
      δ (c 1) * pairwise_wronskian D c 2 3) := by
    unfold scaled_cross_difference; rw [expansion_in_error]; rfl
  have exponential_inverse_for_level_two : scaled_cross_difference D δ c 2 = 4 * (δ (c 3) * pairwise_wronskian D c 0 1 - δ (c 1) * pairwise_wronskian D c 0 3 +
      δ (c 0) * pairwise_wronskian D c 1 3) := by
    unfold scaled_cross_difference; rw [expansion_in_error]; rfl
  obtain ⟨H, h_diff_on_ball_2⟩ : ∃ H : F, H = 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) -
      c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2 :=
    ⟨_, rfl⟩
  obtain ⟨y, h_directed⟩ : ∃ y : F, y = (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
      (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4 := ⟨_, rfl⟩
  obtain ⟨K', h_compact_covering⟩ : ∃ K' : F, K' = (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8) := ⟨_, rfl⟩
  obtain ⟨G, h_log_height_bound_9⟩ : ∃ G : F, G = (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) *
      ((c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4 - c 0 ^ 4 * (c 1 ^ 4 + c 2 ^ 4)) +
      c 3 ^ 8 * y := ⟨_, rfl⟩
  have key := octic_power_identity (c 0) (c 1) (c 2) (c 3) (D (c 0)) (D (c 1)) (D (c 2))
    (D (c 3)) (δ (c 0)) (δ (c 1)) (δ (c 2)) (δ (c 3)) heq hD (p_inverse_properties := pairwise_wronskian D c 0 1)
    (linear_relation := pairwise_wronskian D c 0 3) (intersection_preserves_invariants := pairwise_wronskian D c 1 2) (h_pp_nonneg := pairwise_wronskian D c 1 3) (h_pp_eq_e2 := pairwise_wronskian D c 2 3)
    rfl rfl rfl rfl rfl hm0 exponential_inverse_for_level_two h_diff_on_ball_2 h_directed h_compact_covering h_log_height_bound_9
  have h_second_component_9 : w H ≤ w 2 * norm_sup w c ^ 8 := by rw [h_diff_on_ball_2]; exact (hR K F w δ h2 hap).1 c heq
  have complex_expression_le_bound : ∀ i, w (c i ^ 4) ≤ norm_sup w c ^ 4 := fun i => by
    rw [map_pow]; exact pow_le_pow_left' (hc i) 4
  have h_bound_le_threshold : ∀ i, w (c i ^ 8) ≤ norm_sup w c ^ 8 := fun i => by
    rw [map_pow]; exact pow_le_pow_left' (hc i) 8
  have opaque_ten_hypothesis_implication_chain : norm_sup w c ^ 8 = norm_sup w c ^ 4 * norm_sup w c ^ 4 := by rw [← pow_add]
  have h_smul_four_a : norm_sup w c ^ 16 = norm_sup w c ^ 8 * norm_sup w c ^ 8 := by rw [← pow_add]
  have hS : w (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ≤ norm_sup w c ^ 4 :=
    w.map_sub_le (w.map_sub_le (w.map_add_le (complex_expression_le_bound 0) (complex_expression_le_bound 3)) (complex_expression_le_bound 1)) (complex_expression_le_bound 2)
  have hP : w (c 0 ^ 4 - c 1 ^ 4) ≤ norm_sup w c ^ 4 := w.map_sub_le (complex_expression_le_bound 0) (complex_expression_le_bound 1)
  have hQ : w (c 0 ^ 4 - c 2 ^ 4) ≤ norm_sup w c ^ 4 := w.map_sub_le (complex_expression_le_bound 0) (complex_expression_le_bound 2)
  have hPQ : w ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4)) ≤ norm_sup w c ^ 8 := by
    rw [map_mul, opaque_ten_hypothesis_implication_chain]; exact mul_le_mul' hP hQ
  have hyb : w y ≤ norm_sup w c ^ 8 := by
    rw [h_directed]
    refine w.map_add_le hPQ ?_
    rw [map_mul, opaque_ten_hypothesis_implication_chain]; exact mul_le_mul' hS (complex_expression_le_bound 3)
  have log_approx_bound : w K' ≤ norm_sup w c ^ 16 := by
    rw [h_compact_covering, map_mul, h_smul_four_a]
    exact mul_le_mul' (w.map_sub_le (h_bound_le_threshold 0) (h_bound_le_threshold 1)) (w.map_sub_le (h_bound_le_threshold 0) (h_bound_le_threshold 2))
  have approx_comap_prop : w G ≤ norm_sup w c ^ 16 := by
    rw [h_log_height_bound_9]
    refine w.map_add_le ?_ ?_
    · rw [map_mul, h_smul_four_a]
      refine mul_le_mul' hPQ ?_
      refine w.map_sub_le ?_ ?_
      · rw [map_mul, opaque_ten_hypothesis_implication_chain]; exact mul_le_mul' hS (complex_expression_le_bound 3)
      · rw [map_mul, opaque_ten_hypothesis_implication_chain]; exact mul_le_mul' (complex_expression_le_bound 0) (w.map_add_le (complex_expression_le_bound 1) (complex_expression_le_bound 2))
    · rw [map_mul, h_smul_four_a]; exact mul_le_mul' (h_bound_le_threshold 3) hyb
  have height_bound : w H ≤ norm_sup w c ^ 8 := h_second_component_9.trans (mul_le_of_le_one_left' h21)
  have h_elimination_bound : w (H - y) ≤ norm_sup w c ^ 8 := w.map_sub_le height_bound hyb
  have hKG : w (K' + G) ≤ norm_sup w c ^ 16 := w.map_add_le log_approx_bound approx_comap_prop
  have hU : w (c 2 ^ 7 * scaled_cross_difference D δ c 0) ≤
      norm_sup w c ^ 7 * (max (pair_sup D w c) (def_valuation_family_main_theorem_8 D w δ c) * norm_sup w c ^ 3) := by
    rw [map_mul, map_pow]; exact mul_le_mul' (pow_le_pow_left' (hc 2) 7) (hm 0)
  have hp2 : w (pairwise_wronskian D c 1 3 ^ 2) ≤ (max (pair_sup D w c) (def_valuation_family_main_theorem_8 D w δ c) * norm_sup w c ^ 2) ^ 2 := by
    rw [map_pow]; exact pow_le_pow_left' (hp 1 3) 2
  have hX : w (c 2 ^ 7 * scaled_cross_difference D δ c 0 * (H - y) * pairwise_wronskian D c 1 3 + H * y * pairwise_wronskian D c 1 3 ^ 2 -
      (K' + G) * pairwise_wronskian D c 1 3 ^ 2) ≤ max (pair_sup D w c) (def_valuation_family_main_theorem_8 D w δ c) ^ 2 * norm_sup w c ^ 20 := by
    refine w.map_sub_le (w.map_add_le ?_ ?_) ?_
    · rw [map_mul, map_mul]
      refine (mul_le_mul' (mul_le_mul' hU h_elimination_bound) (hp 1 3)).trans (le_of_eq ?_)
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · rw [map_mul, map_mul]
      refine (mul_le_mul' (mul_le_mul' height_bound hyb) hp2).trans (le_of_eq ?_)
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · rw [map_mul]
      refine (mul_le_mul' hKG hp2).trans (le_of_eq ?_)
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hT : w (2 * (c 2 ^ 7 * scaled_cross_difference D δ c 0 * (H - y) * pairwise_wronskian D c 1 3 + H * y * pairwise_wronskian D c 1 3 ^ 2 -
      (K' + G) * pairwise_wronskian D c 1 3 ^ 2) - H ^ 2 * pairwise_wronskian D c 1 3 ^ 2) ≤
      w 2 * (max (pair_sup D w c) (def_valuation_family_main_theorem_8 D w δ c) ^ 2 * norm_sup w c ^ 20) := by
    refine w.map_sub_le ?_ ?_
    · rw [map_mul]; exact mul_le_mul' le_rfl hX
    · rw [map_mul, map_pow]
      calc w H ^ 2 * w (pairwise_wronskian D c 1 3 ^ 2)
          ≤ (w 2 * norm_sup w c ^ 8) ^ 2 * (max (pair_sup D w c) (def_valuation_family_main_theorem_8 D w δ c) * norm_sup w c ^ 2) ^ 2 :=
            mul_le_mul' (pow_le_pow_left' h_second_component_9 2) hp2
        _ = w 2 * (w 2 * (max (pair_sup D w c) (def_valuation_family_main_theorem_8 D w δ c) ^ 2 * norm_sup w c ^ 20)) := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ w 2 * (max (pair_sup D w c) (def_valuation_family_main_theorem_8 D w δ c) ^ 2 * norm_sup w c ^ 20) :=
            mul_le_mul' le_rfl (mul_le_of_le_one_left' h21)
  have e1 : def_valuation_family_main_theorem_4 D δ c - def_valuation_family_main_theorem_5 D δ c = (2 * (c 2 ^ 7 * scaled_cross_difference D δ c 0 * (H - y) * pairwise_wronskian D c 1 3 +
      H * y * pairwise_wronskian D c 1 3 ^ 2 - (K' + G) * pairwise_wronskian D c 1 3 ^ 2) - H ^ 2 * pairwise_wronskian D c 1 3 ^ 2) /
      (c 0 ^ 7 * c 2 ^ 14) := by
    unfold def_valuation_family_main_theorem_4 def_valuation_family_main_theorem_5 diff_eighth_powers
    rw [div_sub_div _ _ (pow_ne_zero 7 (kernel_nonzero_3 0)) (pow_ne_zero 14 (kernel_nonzero_3 2)), key]
  rw [e1, map_div₀, map_mul, map_pow, map_pow, h0, h2', mul_div_assoc',
    div_le_iff₀ (mul_pos (pow_pos h_pos_n 7) (pow_pos h_pos_n 14))]
  calc norm_sup w c * w (2 * (c 2 ^ 7 * scaled_cross_difference D δ c 0 * (H - y) * pairwise_wronskian D c 1 3 +
        H * y * pairwise_wronskian D c 1 3 ^ 2 - (K' + G) * pairwise_wronskian D c 1 3 ^ 2) - H ^ 2 * pairwise_wronskian D c 1 3 ^ 2)
      ≤ norm_sup w c * (w 2 * (max (pair_sup D w c) (def_valuation_family_main_theorem_8 D w δ c) ^ 2 * norm_sup w c ^ 20)) :=
        mul_le_mul' le_rfl hT
    _ = w 2 * max (pair_sup D w c) (def_valuation_family_main_theorem_8 D w δ c) ^ 2 * (norm_sup w c ^ 7 * norm_sup w c ^ 14) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem ratio_identity_with_nonvanishing {F : Type} [Field F] (x0 x1 C0prime_lower_bound n0_cubed_le_n m1 max_val_second_pair H p_inverse_properties h_pp_nonneg_2 linear_relation h_pp_nonneg h_pp_eq_e2 : F)
    (h0 : x0 ≠ 0) (h1 : x1 ≠ 0) (h2 : C0prime_lower_bound ≠ 0) (h3 : n0_cubed_le_n ≠ 0)
    (r_nonneg : x0 ^ 7 * linear_relation = x1 ^ 7 * h_pp_nonneg + C0prime_lower_bound ^ 7 * h_pp_eq_e2)
    (h_q_plus_one_bound : x0 ^ 7 * n0_cubed_le_n * p_inverse_properties = x1 * C0prime_lower_bound ^ 7 * h_pp_eq_e2 - (x0 ^ 8 - x1 ^ 8) * h_pp_nonneg)
    (card_lower_bound : x0 ^ 7 * n0_cubed_le_n * h_pp_nonneg_2 = C0prime_lower_bound * x1 ^ 7 * h_pp_nonneg - (x0 ^ 8 - C0prime_lower_bound ^ 8) * h_pp_eq_e2)
    (hM : x1 ^ 7 * max_val_second_pair + C0prime_lower_bound ^ 7 * m1 = H * linear_relation) :
    (x0 ^ 7 * max_val_second_pair ^ 2 + h_pp_nonneg * (C0prime_lower_bound ^ 8 * n0_cubed_le_n * p_inverse_properties + (x0 ^ 8 - x1 ^ 8) * x0 * h_pp_nonneg)) / C0prime_lower_bound ^ 14 -
      (x0 ^ 7 * m1 ^ 2 + h_pp_eq_e2 * (x1 ^ 8 * n0_cubed_le_n * h_pp_nonneg_2 + (x0 ^ 8 - C0prime_lower_bound ^ 8) * x0 * h_pp_eq_e2)) / x1 ^ 14 =
      ((H ^ 2 - (x0 ^ 8 - x1 ^ 8) * (x0 ^ 8 - C0prime_lower_bound ^ 8)) * linear_relation * (C0prime_lower_bound ^ 7 * h_pp_eq_e2 - x1 ^ 7 * h_pp_nonneg) +
        2 * H * (max_val_second_pair * h_pp_nonneg * x1 ^ 14 - m1 * h_pp_eq_e2 * C0prime_lower_bound ^ 14)) / (x1 ^ 14 * C0prime_lower_bound ^ 14) := by
  have e1 : m1 = (H * linear_relation - x1 ^ 7 * max_val_second_pair) / C0prime_lower_bound ^ 7 := by
    field_simp
    linear_combination hM
  have h_linear_rel : linear_relation = (x1 ^ 7 * h_pp_nonneg + C0prime_lower_bound ^ 7 * h_pp_eq_e2) / x0 ^ 7 := by
    field_simp
    linear_combination r_nonneg
  have h_upper_unipotent_apply : p_inverse_properties = (x1 * C0prime_lower_bound ^ 7 * h_pp_eq_e2 - (x0 ^ 8 - x1 ^ 8) * h_pp_nonneg) / (x0 ^ 7 * n0_cubed_le_n) := by
    field_simp
    linear_combination h_q_plus_one_bound
  have h_linear_identity : h_pp_nonneg_2 = (C0prime_lower_bound * x1 ^ 7 * h_pp_nonneg - (x0 ^ 8 - C0prime_lower_bound ^ 8) * h_pp_eq_e2) / (x0 ^ 7 * n0_cubed_le_n) := by
    field_simp
    linear_combination card_lower_bound
  subst e1
  subst h_linear_rel
  subst h_upper_unipotent_apply
  subst h_linear_identity
  field_simp
  ring

theorem valuation_mul_le_product {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {a b : Γ}
    (hx : w x ≤ a) (hy : w y ≤ b) : w (x * y) ≤ a * b := by
  rw [map_mul]
  exact mul_le_mul' hx hy

theorem valuation_pow_le_pow_valuation_permutation_invariance_2 {F : Type} [Field F] (w : Valuation F Γ) {x : F} {a : Γ}
    (hx : w x ≤ a) (n : ℕ) : w (x ^ n) ≤ a ^ n := by
  rw [map_pow]
  exact pow_le_pow_left' hx n

theorem valuation_bound_permuted (hR : uniform_shift_bound_section_bundle_quotient) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : approximation_sequence 2 w δ) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (kernel_nonzero_3 : ∀ j, c j ≠ 0) (h0 : w (c 0) < norm_sup w c) (h1 : w (c 1) = norm_sup w c)
    (h2' : w (c 2) = norm_sup w c) :
    norm_sup w c * w (def_valuation_family_main_theorem_5 D δ c - def_valuation_family_main_theorem_5 D δ ![c 0, c 2, c 1, c 3]) ≤
      w 2 * max (pair_sup D w c) (def_valuation_family_main_theorem_8 D w δ c) ^ 2 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hN : norm_sup w c ≠ 0 := by rw [← h1]; exact (map_ne_zero w).mpr (kernel_nonzero_3 1)
  have h_two_pow_bound : w 2 ≤ 1 := h2.le
  have hci : ∀ i, w (c i) ≤ norm_sup w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have h_c_sq_bound : ∀ i, w (c i ^ 4) ≤ norm_sup w c ^ 4 := fun i => valuation_pow_le_pow_valuation_permutation_invariance_2 w (hci i) 4
  have intertwining_structured_decomposition_partition_3 : ∀ i j, w (pairwise_wronskian D c i j) ≤ max (pair_sup D w c) (def_valuation_family_main_theorem_8 D w δ c) * norm_sup w c ^ 2 := by
    intro i j
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D c q.1 q.2))
      (Finset.mem_univ (i, j))
    have e : pair_sup D w c * norm_sup w c ^ 2 =
        Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D c q.1 q.2) := by
      simp only [pair_sup]
      exact div_mul_cancel₀ _ (pow_ne_zero 2 hN)
    calc w (pairwise_wronskian D c i j) ≤ pair_sup D w c * norm_sup w c ^ 2 := by rw [e]; exact h
      _ ≤ _ := mul_le_mul' (le_max_left _ _) le_rfl
  have hmi : ∀ k, w (scaled_cross_difference D δ c k) ≤ max (pair_sup D w c) (def_valuation_family_main_theorem_8 D w δ c) * norm_sup w c ^ 3 := by
    intro k
    have h : extended_model D w δ c k ≤ def_valuation_family_main_theorem_8 D w δ c := Finset.le_sup (f := extended_model D w δ c) (Finset.mem_univ k)
    have e : extended_model D w δ c k * norm_sup w c ^ 3 = w (scaled_cross_difference D δ c k) := by
      simp only [extended_model]
      exact div_mul_cancel₀ _ (pow_ne_zero 3 hN)
    rw [← e]
    exact mul_le_mul' (h.trans (le_max_right _ _)) le_rfl
  have h_e_pow_le_poly : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2) := by
    have h := congrArg D heq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
    have z_sub_x_ne_zero : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ z_sub_x_ne_zero
    norm_num at h
    linear_combination h
  have r_nonneg : c 0 ^ 7 * pairwise_wronskian D c 0 3 = c 1 ^ 7 * pairwise_wronskian D c 1 3 + c 2 ^ 7 * pairwise_wronskian D c 2 3 := by
    simp only [pairwise_wronskian]
    linear_combination D (c 3) * heq - c 3 * h_e_pow_le_poly
  have h_q_plus_one_bound : c 0 ^ 7 * c 3 * pairwise_wronskian D c 0 1 =
      c 1 * c 2 ^ 7 * pairwise_wronskian D c 2 3 - (c 0 ^ 8 - c 1 ^ 8) * pairwise_wronskian D c 1 3 := by
    simp only [pairwise_wronskian]
    linear_combination (c 1 * D (c 3)) * heq - (c 1 * c 3) * h_e_pow_le_poly
  have card_lower_bound : c 0 ^ 7 * c 3 * pairwise_wronskian D c 0 2 =
      c 2 * c 1 ^ 7 * pairwise_wronskian D c 1 3 - (c 0 ^ 8 - c 2 ^ 8) * pairwise_wronskian D c 2 3 := by
    simp only [pairwise_wronskian]
    linear_combination (c 2 * D (c 3)) * heq - (c 2 * c 3) * h_e_pow_le_poly
  have hM : c 1 ^ 7 * scaled_cross_difference D δ c 2 + c 2 ^ 7 * scaled_cross_difference D δ c 1 =
      4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) *
        pairwise_wronskian D c 0 3 := by
    simp only [scaled_cross_difference, three_by_three_determinant_minor, pairwise_wronskian, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply]
    simp [Fin.succAbove, Fin.lt_def]
    linear_combination (4 * (D (c 0) * δ (c 3) - D (c 3) * δ (c 0))) * heq -
      (4 * (c 0 * δ (c 3) - c 3 * δ (c 0))) * h_e_pow_le_poly
  obtain ⟨H, hH⟩ : ∃ H : F, H =
      4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) :=
    ⟨_, rfl⟩
  rw [← hH] at hM
  have polynomial_evaluation_main_result := (hR K F w δ h2 hap).1 c heq
  rw [← hH] at polynomial_evaluation_main_result
  have key : def_valuation_family_main_theorem_5 D δ c - def_valuation_family_main_theorem_5 D δ ![c 0, c 2, c 1, c 3] =
      ((H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)) * pairwise_wronskian D c 0 3 *
          (c 2 ^ 7 * pairwise_wronskian D c 2 3 - c 1 ^ 7 * pairwise_wronskian D c 1 3) +
        2 * H * (scaled_cross_difference D δ c 2 * pairwise_wronskian D c 1 3 * c 1 ^ 14 - scaled_cross_difference D δ c 1 * pairwise_wronskian D c 2 3 * c 2 ^ 14)) /
        (c 1 ^ 14 * c 2 ^ 14) := by
    have e1 : def_valuation_family_main_theorem_5 D δ ![c 0, c 2, c 1, c 3] = (c 0 ^ 7 * scaled_cross_difference D δ c 1 ^ 2 + pairwise_wronskian D c 2 3 *
        (c 1 ^ 8 * c 3 * pairwise_wronskian D c 0 2 + (c 0 ^ 8 - c 2 ^ 8) * c 0 * pairwise_wronskian D c 2 3)) / c 1 ^ 14 := rfl
    have e2 : def_valuation_family_main_theorem_5 D δ c = (c 0 ^ 7 * scaled_cross_difference D δ c 2 ^ 2 + pairwise_wronskian D c 1 3 *
        (c 2 ^ 8 * c 3 * pairwise_wronskian D c 0 1 + (c 0 ^ 8 - c 1 ^ 8) * c 0 * pairwise_wronskian D c 1 3)) / c 2 ^ 14 := rfl
    rw [e1, e2]
    exact ratio_identity_with_nonvanishing (c 0) (c 1) (c 2) (c 3) (scaled_cross_difference D δ c 1) (scaled_cross_difference D δ c 2) H (pairwise_wronskian D c 0 1)
      (pairwise_wronskian D c 0 2) (pairwise_wronskian D c 0 3) (pairwise_wronskian D c 1 3) (pairwise_wronskian D c 2 3) (kernel_nonzero_3 0) (kernel_nonzero_3 1) (kernel_nonzero_3 2) (kernel_nonzero_3 3)
      r_nonneg h_q_plus_one_bound card_lower_bound hM
  rw [key, map_div₀, map_mul, map_pow, map_pow, h1, h2']
  have hY : (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2 = (c 0 ^ 4 - c 1 ^ 4) *
      (c 0 ^ 4 - c 2 ^ 4) + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4 := by
    rw [div_eq_iff two_ne_zero]
    linear_combination (-1 : F) * heq
  rw [hY] at polynomial_evaluation_main_result
  have het : H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8) =
      (H + ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
        (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4)) ^ 2 -
      2 * (H + ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
        (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4)) *
        ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
          (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4) +
      2 * ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) * (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) *
          c 3 ^ 4 + ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
          (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4) * (c 3 ^ 4) ^ 2 -
        (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) *
          (c 1 ^ 4 * (c 0 ^ 4 - c 2 ^ 4) + c 2 ^ 4 * (c 0 ^ 4 - c 1 ^ 4)) -
        2 * (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) * c 1 ^ 4 * c 2 ^ 4) := by
    linear_combination (-(c 3 ^ 4) ^ 2) * heq
  generalize h_det_nonzero : norm_sup w c = N at *
  generalize h_poly_ideal : max (pair_sup D w c) (def_valuation_family_main_theorem_8 D w δ c) = T at *
  generalize h_divides : c 0 ^ 4 - c 1 ^ 4 = P at *
  generalize hq_exists : c 0 ^ 4 - c 2 ^ 4 = Q at *
  generalize h_log_height_bound_9 : c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4 = G at *
  have hP : w P ≤ N ^ 4 := h_divides ▸ w.map_sub_le (h_c_sq_bound 0) (h_c_sq_bound 1)
  have hQ : w Q ≤ N ^ 4 := hq_exists ▸ w.map_sub_le (h_c_sq_bound 0) (h_c_sq_bound 2)
  have hG : w G ≤ N ^ 4 :=
    h_log_height_bound_9 ▸ w.map_sub_le (w.map_sub_le (w.map_add_le (h_c_sq_bound 0) (h_c_sq_bound 3)) (h_c_sq_bound 1)) (h_c_sq_bound 2)
  have h_kappa_prop : w (P * Q + G * c 3 ^ 4) ≤ N ^ 8 :=
    w.map_add_le ((valuation_mul_le_product w hP hQ).trans_eq (by rw [← pow_add]))
      ((valuation_mul_le_product w hG (h_c_sq_bound 3)).trans_eq (by rw [← pow_add]))
  generalize h_diff_at_2 : P * Q + G * c 3 ^ 4 = Y at *
  have hr : w (H + Y) ≤ w 2 * N ^ 8 := polynomial_evaluation_main_result
  have h_second_component_9 : w H ≤ N ^ 8 := by
    have e : H = (H + Y) - Y := by ring
    rw [e]
    exact w.map_sub_le (hr.trans (mul_le_of_le_one_left' h_two_pow_bound)) h_kappa_prop
  have morphism_evaluation_at_points : w (P * Q * G * c 3 ^ 4 + Y * (c 3 ^ 4) ^ 2 - P * Q * (c 1 ^ 4 * Q + c 2 ^ 4 * P) -
      2 * P * Q * c 1 ^ 4 * c 2 ^ 4) ≤ N ^ 16 := by
    have a1 : w (P * Q * G * c 3 ^ 4) ≤ N ^ 16 :=
      (valuation_mul_le_product w (valuation_mul_le_product w (valuation_mul_le_product w hP hQ) hG) (h_c_sq_bound 3)).trans_eq
        (by simp only [← pow_add])
    have a2 : w (Y * (c 3 ^ 4) ^ 2) ≤ N ^ 16 :=
      (valuation_mul_le_product w h_kappa_prop (valuation_pow_le_pow_valuation_permutation_invariance_2 w (h_c_sq_bound 3) 2)).trans_eq
        (by simp only [← pow_add, ← pow_mul])
    have a3 : w (P * Q * (c 1 ^ 4 * Q + c 2 ^ 4 * P)) ≤ N ^ 16 :=
      (valuation_mul_le_product w (valuation_mul_le_product w hP hQ)
        (w.map_add_le (valuation_mul_le_product w (h_c_sq_bound 1) hQ) (valuation_mul_le_product w (h_c_sq_bound 2) hP))).trans_eq
        (by simp only [← pow_add])
    have a_le_t_minus_invR_times_J_with_Q : w (2 * P * Q * c 1 ^ 4 * c 2 ^ 4) ≤ N ^ 16 :=
      (valuation_mul_le_product w (valuation_mul_le_product w (valuation_mul_le_product w
        (valuation_mul_le_product w h_two_pow_bound hP) hQ) (h_c_sq_bound 1)) (h_c_sq_bound 2)).trans_eq
        (by simp only [one_mul, ← pow_add])
    exact w.map_sub_le (w.map_sub_le (w.map_add_le a1 a2) a3) a_le_t_minus_invR_times_J_with_Q
  have h_disc_bound : w (H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)) ≤ w 2 * N ^ 16 := by
    rw [het]
    refine w.map_add_le (w.map_sub_le ?_ ?_) ?_
    · calc w ((H + Y) ^ 2) ≤ (w 2 * N ^ 8) ^ 2 := valuation_pow_le_pow_valuation_permutation_invariance_2 w hr 2
        _ = w 2 * (w 2 * N ^ 16) := by rw [mul_pow, pow_two (w 2), ← pow_mul, mul_assoc]
        _ ≤ w 2 * N ^ 16 := mul_le_mul' le_rfl (mul_le_of_le_one_left' h_two_pow_bound)
    · calc w (2 * (H + Y) * Y) ≤ w 2 * (w 2 * N ^ 8) * N ^ 8 :=
            valuation_mul_le_product w (valuation_mul_le_product w le_rfl hr) h_kappa_prop
        _ = w 2 * (w 2 * N ^ 16) := by rw [mul_assoc, mul_assoc, ← pow_add]
        _ ≤ w 2 * N ^ 16 := mul_le_mul' le_rfl (mul_le_of_le_one_left' h_two_pow_bound)
    · exact valuation_mul_le_product w le_rfl morphism_evaluation_at_points
  have hD : w ((H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)) * pairwise_wronskian D c 0 3 *
          (c 2 ^ 7 * pairwise_wronskian D c 2 3 - c 1 ^ 7 * pairwise_wronskian D c 1 3) +
        2 * H * (scaled_cross_difference D δ c 2 * pairwise_wronskian D c 1 3 * c 1 ^ 14 - scaled_cross_difference D δ c 1 * pairwise_wronskian D c 2 3 * c 2 ^ 14)) ≤
      w 2 * T ^ 2 * N ^ 27 := by
    refine w.map_add_le ?_ ?_
    · refine (valuation_mul_le_product w (valuation_mul_le_product w h_disc_bound (intertwining_structured_decomposition_partition_3 0 3))
        (w.map_sub_le (valuation_mul_le_product w (valuation_pow_le_pow_valuation_permutation_invariance_2 w (hci 2) 7) (intertwining_structured_decomposition_partition_3 2 3))
          (valuation_mul_le_product w (valuation_pow_le_pow_valuation_permutation_invariance_2 w (hci 1) 7) (intertwining_structured_decomposition_partition_3 1 3)))).trans_eq ?_
      rw [show (27 : ℕ) = 16 + 2 + 7 + 2 from rfl, pow_add, pow_add, pow_add, pow_two T]
      simp only [mul_assoc, mul_comm, mul_left_comm]
    · refine (valuation_mul_le_product w (valuation_mul_le_product w le_rfl h_second_component_9)
        (w.map_sub_le
          (valuation_mul_le_product w (valuation_mul_le_product w (hmi 2) (intertwining_structured_decomposition_partition_3 1 3))
            (valuation_pow_le_pow_valuation_permutation_invariance_2 w (hci 1) 14))
          (valuation_mul_le_product w (valuation_mul_le_product w (hmi 1) (intertwining_structured_decomposition_partition_3 2 3))
            (valuation_pow_le_pow_valuation_permutation_invariance_2 w (hci 2) 14)))).trans_eq ?_
      rw [show (27 : ℕ) = 8 + 3 + 2 + 14 from rfl, pow_add, pow_add, pow_add, pow_two T]
      simp only [mul_assoc, mul_comm, mul_left_comm]
  calc N * (w ((H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)) * pairwise_wronskian D c 0 3 *
          (c 2 ^ 7 * pairwise_wronskian D c 2 3 - c 1 ^ 7 * pairwise_wronskian D c 1 3) +
        2 * H * (scaled_cross_difference D δ c 2 * pairwise_wronskian D c 1 3 * c 1 ^ 14 - scaled_cross_difference D δ c 1 * pairwise_wronskian D c 2 3 * c 2 ^ 14)) /
        (N ^ 14 * N ^ 14)) ≤ N * (w 2 * T ^ 2 * N ^ 27 / (N ^ 14 * N ^ 14)) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul' le_rfl (mul_le_mul' hD le_rfl)
    _ = w 2 * T ^ 2 * (N ^ 27 * (N ^ 27)⁻¹) * (N * N⁻¹) := by
        rw [← pow_add, show 14 + 14 = 27 + 1 from rfl, pow_succ N 27, div_eq_mul_inv, mul_inv]
        simp only [mul_assoc, mul_comm, mul_left_comm]
    _ = w 2 * T ^ 2 := by
        rw [mul_inv_cancel₀ (pow_ne_zero _ hN), mul_inv_cancel₀ hN, mul_one, mul_one]

theorem quadratic_difference_identity {F : Type} [Field F] [CharZero F] (a b s ρ p eisenstein_series_bounds_2 tree_eval_degree_bound matrix_determinant_diophantine_approximation descent_approximation_framework : F)
    (hab : a + b = s * p) (hs : s = ρ - (eisenstein_series_bounds_2 + descent_approximation_framework - tree_eval_degree_bound - matrix_determinant_diophantine_approximation) ^ 2 / 2)
    (h1 : eisenstein_series_bounds_2 ^ 2 + descent_approximation_framework ^ 2 = tree_eval_degree_bound ^ 2 + matrix_determinant_diophantine_approximation ^ 2) :
    a ^ 2 - b ^ 2 + p * (p * (eisenstein_series_bounds_2 ^ 2 - tree_eval_degree_bound ^ 2) * (matrix_determinant_diophantine_approximation ^ 2 - eisenstein_series_bounds_2 ^ 2)) =
      2 * (a * p * ρ - a * p * ((eisenstein_series_bounds_2 - tree_eval_degree_bound) * (eisenstein_series_bounds_2 - matrix_determinant_diophantine_approximation) + (eisenstein_series_bounds_2 + descent_approximation_framework - tree_eval_degree_bound - matrix_determinant_diophantine_approximation) * descent_approximation_framework) +
        p ^ 2 * ρ * ((eisenstein_series_bounds_2 - tree_eval_degree_bound) * (eisenstein_series_bounds_2 - matrix_determinant_diophantine_approximation) + (eisenstein_series_bounds_2 + descent_approximation_framework - tree_eval_degree_bound - matrix_determinant_diophantine_approximation) * descent_approximation_framework) -
        p ^ 2 * ((eisenstein_series_bounds_2 - tree_eval_degree_bound) ^ 2 * (eisenstein_series_bounds_2 - matrix_determinant_diophantine_approximation) ^ 2 + (eisenstein_series_bounds_2 - tree_eval_degree_bound) * (eisenstein_series_bounds_2 - matrix_determinant_diophantine_approximation) * (eisenstein_series_bounds_2 + descent_approximation_framework - tree_eval_degree_bound - matrix_determinant_diophantine_approximation) * descent_approximation_framework +
          ((eisenstein_series_bounds_2 - tree_eval_degree_bound) * (eisenstein_series_bounds_2 - matrix_determinant_diophantine_approximation) + (eisenstein_series_bounds_2 + descent_approximation_framework - tree_eval_degree_bound - matrix_determinant_diophantine_approximation) * descent_approximation_framework) * descent_approximation_framework ^ 2 +
          (eisenstein_series_bounds_2 - tree_eval_degree_bound) * (eisenstein_series_bounds_2 - matrix_determinant_diophantine_approximation) * ((eisenstein_series_bounds_2 - tree_eval_degree_bound) * matrix_determinant_diophantine_approximation + (eisenstein_series_bounds_2 - matrix_determinant_diophantine_approximation) * tree_eval_degree_bound) +
          2 * (eisenstein_series_bounds_2 - tree_eval_degree_bound) * (eisenstein_series_bounds_2 - matrix_determinant_diophantine_approximation) * tree_eval_degree_bound * matrix_determinant_diophantine_approximation)) -
      p ^ 2 * ρ ^ 2 := by
  subst hs
  linear_combination (a - b - (ρ - (eisenstein_series_bounds_2 + descent_approximation_framework - tree_eval_degree_bound - matrix_determinant_diophantine_approximation) ^ 2 / 2) * p) * hab +
    (p * (4 * a - 4 * p * ρ + 3 * p * eisenstein_series_bounds_2 ^ 2 - 4 * p * eisenstein_series_bounds_2 * tree_eval_degree_bound - 4 * p * eisenstein_series_bounds_2 * matrix_determinant_diophantine_approximation +
      4 * p * eisenstein_series_bounds_2 * descent_approximation_framework + p * tree_eval_degree_bound ^ 2 + 4 * p * tree_eval_degree_bound * matrix_determinant_diophantine_approximation - 4 * p * tree_eval_degree_bound * descent_approximation_framework + p * matrix_determinant_diophantine_approximation ^ 2 -
      4 * p * matrix_determinant_diophantine_approximation * descent_approximation_framework + 7 * p * descent_approximation_framework ^ 2) / 4) * h1

theorem octic_valuation_main_identity {F : Type} [Field F] [CharZero F]
    (x0 x1 C0prime_lower_bound n0_cubed_le_n d0 d1 d2 d3 permuted_u_nonzero g1 g2 unit_valuation_of_u3 m0 max_val_second_pair ρ : F)
    (h1 : x0 ^ 8 + n0_cubed_le_n ^ 8 = x1 ^ 8 + C0prime_lower_bound ^ 8)
    (h2 : x0 ^ 7 * d0 + n0_cubed_le_n ^ 7 * d3 = x1 ^ 7 * d1 + C0prime_lower_bound ^ 7 * d2)
    (hm0 : m0 = 4 * (unit_valuation_of_u3 * (x1 * d2 - C0prime_lower_bound * d1) - g2 * (x1 * d3 - n0_cubed_le_n * d1) +
      g1 * (C0prime_lower_bound * d3 - n0_cubed_le_n * d2)))
    (exponential_inverse_for_level_two : max_val_second_pair = 4 * (unit_valuation_of_u3 * (x0 * d1 - x1 * d0) - g1 * (x0 * d3 - n0_cubed_le_n * d0) +
      permuted_u_nonzero * (x1 * d3 - n0_cubed_le_n * d1)))
    (hρ : ρ = 4 * (x0 ^ 7 * permuted_u_nonzero + n0_cubed_le_n ^ 7 * unit_valuation_of_u3 - x1 ^ 7 * g1 - C0prime_lower_bound ^ 7 * g2) +
      (x0 ^ 4 + n0_cubed_le_n ^ 4 - x1 ^ 4 - C0prime_lower_bound ^ 4) ^ 2 / 2) :
    C0prime_lower_bound ^ 14 * (m0 ^ 2 + x1 * C0prime_lower_bound * (x1 * d3 - n0_cubed_le_n * d1) * (C0prime_lower_bound * d3 - n0_cubed_le_n * d2)) -
      x0 ^ 7 * (x0 ^ 7 * max_val_second_pair ^ 2 + (x1 * d3 - n0_cubed_le_n * d1) * (C0prime_lower_bound ^ 8 * n0_cubed_le_n * (x0 * d1 - x1 * d0) +
        (x0 ^ 8 - x1 ^ 8) * x0 * (x1 * d3 - n0_cubed_le_n * d1))) =
      2 * ((C0prime_lower_bound ^ 7 * m0) * (x1 * d3 - n0_cubed_le_n * d1) * ρ - (C0prime_lower_bound ^ 7 * m0) * (x1 * d3 -
          n0_cubed_le_n * d1) * (((x0 ^ 4) - (x1 ^ 4)) * ((x0 ^ 4) - (C0prime_lower_bound ^ 4)) + ((x0 ^ 4) + (n0_cubed_le_n ^ 4) -
          (x1 ^ 4) - (C0prime_lower_bound ^ 4)) * (n0_cubed_le_n ^ 4)) +
        (x1 * d3 - n0_cubed_le_n * d1) ^ 2 * ρ * (((x0 ^ 4) - (x1 ^ 4)) * ((x0 ^ 4) - (C0prime_lower_bound ^ 4)) + ((x0 ^ 4) +
            (n0_cubed_le_n ^ 4) - (x1 ^ 4) - (C0prime_lower_bound ^ 4)) * (n0_cubed_le_n ^ 4)) -
        (x1 * d3 - n0_cubed_le_n * d1) ^ 2 * (((x0 ^ 4) - (x1 ^ 4)) ^ 2 * ((x0 ^ 4) - (C0prime_lower_bound ^ 4)) ^ 2 +
            ((x0 ^ 4) - (x1 ^ 4)) * ((x0 ^ 4) - (C0prime_lower_bound ^ 4)) * ((x0 ^ 4) + (n0_cubed_le_n ^ 4) - (x1 ^ 4) -
            (C0prime_lower_bound ^ 4)) * (n0_cubed_le_n ^ 4) +
          (((x0 ^ 4) - (x1 ^ 4)) * ((x0 ^ 4) - (C0prime_lower_bound ^ 4)) + ((x0 ^ 4) + (n0_cubed_le_n ^ 4) - (x1 ^ 4) -
              (C0prime_lower_bound ^ 4)) * (n0_cubed_le_n ^ 4)) * (n0_cubed_le_n ^ 4) ^ 2 +
          ((x0 ^ 4) - (x1 ^ 4)) * ((x0 ^ 4) - (C0prime_lower_bound ^ 4)) * (((x0 ^ 4) - (x1 ^ 4)) * (C0prime_lower_bound ^ 4) +
              ((x0 ^ 4) - (C0prime_lower_bound ^ 4)) * (x1 ^ 4)) +
          2 * ((x0 ^ 4) - (x1 ^ 4)) * ((x0 ^ 4) - (C0prime_lower_bound ^ 4)) * (x1 ^ 4) * (C0prime_lower_bound ^ 4))) -
      (x1 * d3 - n0_cubed_le_n * d1) ^ 2 * ρ ^ 2 := by
  have hab : C0prime_lower_bound ^ 7 * m0 + x0 ^ 7 * max_val_second_pair =
      4 * (x0 ^ 7 * permuted_u_nonzero + n0_cubed_le_n ^ 7 * unit_valuation_of_u3 - x1 ^ 7 * g1 - C0prime_lower_bound ^ 7 * g2) * (x1 * d3 - n0_cubed_le_n * d1) := by
    subst hm0 exponential_inverse_for_level_two
    linear_combination 4 * (g1 * n0_cubed_le_n - unit_valuation_of_u3 * x1) * h2 + 4 * (d1 * unit_valuation_of_u3 - d3 * g1) * h1
  have hq : x1 * C0prime_lower_bound ^ 15 * (C0prime_lower_bound * d3 - n0_cubed_le_n * d2) - x0 ^ 7 * C0prime_lower_bound ^ 8 * n0_cubed_le_n * (x0 * d1 - x1 * d0) -
      x0 ^ 8 * (x0 ^ 8 - x1 ^ 8) * (x1 * d3 - n0_cubed_le_n * d1) =
      (x1 * d3 - n0_cubed_le_n * d1) * (x0 ^ 8 - x1 ^ 8) * (C0prime_lower_bound ^ 8 - x0 ^ 8) := by
    linear_combination (x1 * C0prime_lower_bound ^ 8 * n0_cubed_le_n) * h2 - (d3 * x1 * C0prime_lower_bound ^ 8) * h1
  have h_coeff_eq_9 : (x0 ^ 4) ^ 2 + (n0_cubed_le_n ^ 4) ^ 2 = (x1 ^ 4) ^ 2 + (C0prime_lower_bound ^ 4) ^ 2 := by
    linear_combination h1
  have hs : 4 * (x0 ^ 7 * permuted_u_nonzero + n0_cubed_le_n ^ 7 * unit_valuation_of_u3 - x1 ^ 7 * g1 - C0prime_lower_bound ^ 7 * g2) =
      ρ - (x0 ^ 4 + n0_cubed_le_n ^ 4 - x1 ^ 4 - C0prime_lower_bound ^ 4) ^ 2 / 2 := by
    rw [hρ]; ring
  rw [← quadratic_difference_identity _ _ _ ρ _ _ _ _ _ hab hs h_coeff_eq_9]
  linear_combination (x1 * d3 - n0_cubed_le_n * d1) * hq

theorem valuation_sum_difference_bound_valuation_permutation_invariance_2 {F : Type} [Field F] (w : Valuation F Γ) (eisenstein_series_bounds_2 tree_eval_degree_bound matrix_determinant_diophantine_approximation descent_approximation_framework : F)
    (h : eisenstein_series_bounds_2 ^ 2 + descent_approximation_framework ^ 2 = tree_eval_degree_bound ^ 2 + matrix_determinant_diophantine_approximation ^ 2) (h0 : w eisenstein_series_bounds_2 ≤ 1) (h2 : w matrix_determinant_diophantine_approximation ≤ 1) (h3 : w descent_approximation_framework ≤ 1) :
    w (eisenstein_series_bounds_2 + descent_approximation_framework - tree_eval_degree_bound - matrix_determinant_diophantine_approximation) ≤ max (w (eisenstein_series_bounds_2 - tree_eval_degree_bound)) (w 2) := by
  have key : (eisenstein_series_bounds_2 + descent_approximation_framework - tree_eval_degree_bound - matrix_determinant_diophantine_approximation) ^ 2 =
      2 * ((eisenstein_series_bounds_2 - tree_eval_degree_bound) * (eisenstein_series_bounds_2 - matrix_determinant_diophantine_approximation) + (eisenstein_series_bounds_2 + descent_approximation_framework - tree_eval_degree_bound - matrix_determinant_diophantine_approximation) * descent_approximation_framework) := by
    linear_combination (-1 : F) * h
  by_contra hc
  push Not at hc
  have hpos : 0 < w (eisenstein_series_bounds_2 + descent_approximation_framework - tree_eval_degree_bound - matrix_determinant_diophantine_approximation) := lt_of_le_of_lt zero_le hc
  have hP : w (eisenstein_series_bounds_2 - tree_eval_degree_bound) < w (eisenstein_series_bounds_2 + descent_approximation_framework - tree_eval_degree_bound - matrix_determinant_diophantine_approximation) := lt_of_le_of_lt (le_max_left _ _) hc
  have hR : w (eisenstein_series_bounds_2 - matrix_determinant_diophantine_approximation) ≤ 1 := (w.map_sub _ _).trans (max_le h0 h2)
  have hS : w ((eisenstein_series_bounds_2 - tree_eval_degree_bound) * (eisenstein_series_bounds_2 - matrix_determinant_diophantine_approximation) + (eisenstein_series_bounds_2 + descent_approximation_framework - tree_eval_degree_bound - matrix_determinant_diophantine_approximation) * descent_approximation_framework) ≤
      w (eisenstein_series_bounds_2 + descent_approximation_framework - tree_eval_degree_bound - matrix_determinant_diophantine_approximation) := by
    refine (w.map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      exact (mul_le_mul' hP.le hR).trans (le_of_eq (mul_one _))
    · rw [map_mul]
      exact (mul_le_mul' le_rfl h3).trans (le_of_eq (mul_one _))
  have hm : w (eisenstein_series_bounds_2 + descent_approximation_framework - tree_eval_degree_bound - matrix_determinant_diophantine_approximation) * w (eisenstein_series_bounds_2 + descent_approximation_framework - tree_eval_degree_bound - matrix_determinant_diophantine_approximation) ≤
      w 2 * w (eisenstein_series_bounds_2 + descent_approximation_framework - tree_eval_degree_bound - matrix_determinant_diophantine_approximation) := by
    rw [← map_mul, ← pow_two, key, map_mul]
    exact mul_le_mul' le_rfl hS
  have h2_applied : w (eisenstein_series_bounds_2 + descent_approximation_framework - tree_eval_degree_bound - matrix_determinant_diophantine_approximation) ≤ w 2 := le_of_mul_le_mul_right hm hpos
  exact absurd (lt_of_le_of_lt (le_max_right _ _) hc) (not_lt.mpr h2_applied)

theorem equal_valuation_from_eighth_power_diff_valuation_permutation_invariance_2 {F : Type} [Field F] (w : Valuation F Γ) (u v : F) (n : Γ)
    (hm : max (w u) (w v) = n) (hl : w (u ^ 8 - v ^ 8) < n ^ 8) : w u = n ∧ w v = n := by
  rcases lt_trichotomy (w u) (w v) with h | h | h
  · exfalso
    have boolean_component_weight : w v = n := by rw [← hm, max_eq_right h.le]
    have e : w (u ^ 8 - v ^ 8) = n ^ 8 := by
      rw [Valuation.map_sub_eq_of_lt_right w (by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)), map_pow, boolean_component_weight]
    exact hl.ne e
  · have hu : w u = n := by rw [← hm, h, max_self]
    exact ⟨hu, h ▸ hu⟩
  · exfalso
    have hu : w u = n := by rw [← hm, max_eq_left h.le]
    have e : w (u ^ 8 - v ^ 8) = n ^ 8 := by
      rw [Valuation.map_sub_eq_of_lt_left w (by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)), map_pow, hu]
    exact hl.ne e

theorem valuation_mul_left_bound {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {M : Γ}
    (hx : w x ≤ M) (hy : w y ≤ 1) : w (x * y) ≤ M := by
  rw [map_mul]; exact (mul_le_mul' hx hy).trans (le_of_eq (mul_one M))

theorem valuation_mul_right_bound {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {M : Γ}
    (hx : w x ≤ 1) (hy : w y ≤ M) : w (x * y) ≤ M := by
  rw [mul_comm]; exact valuation_mul_left_bound w hy hx

theorem valuation_bound_large_expression {F : Type} [Field F] (w : Valuation F Γ) (a p ρ eisenstein_series_bounds_2 tree_eval_degree_bound matrix_determinant_diophantine_approximation descent_approximation_framework : F)
    (T M : Γ) (ha : w a ≤ T) (hp : w p ≤ T) (hρ : w ρ ≤ w 2) (h0 : w eisenstein_series_bounds_2 ≤ 1) (h1 : w tree_eval_degree_bound ≤ 1)
    (h2 : w matrix_determinant_diophantine_approximation ≤ 1) (h3 : w descent_approximation_framework ≤ 1) (hP : w (eisenstein_series_bounds_2 - tree_eval_degree_bound) ≤ M) (he : w (eisenstein_series_bounds_2 + descent_approximation_framework - tree_eval_degree_bound - matrix_determinant_diophantine_approximation) ≤ M)
    (two_dvd_m : w 2 ≤ M) (hM : M ≤ 1) :
    w (2 * (a * p * ρ - a * p * ((eisenstein_series_bounds_2 - tree_eval_degree_bound) * (eisenstein_series_bounds_2 - matrix_determinant_diophantine_approximation) + (eisenstein_series_bounds_2 + descent_approximation_framework - tree_eval_degree_bound - matrix_determinant_diophantine_approximation) * descent_approximation_framework) +
          p ^ 2 * ρ * ((eisenstein_series_bounds_2 - tree_eval_degree_bound) * (eisenstein_series_bounds_2 - matrix_determinant_diophantine_approximation) + (eisenstein_series_bounds_2 + descent_approximation_framework - tree_eval_degree_bound - matrix_determinant_diophantine_approximation) * descent_approximation_framework) -
          p ^ 2 * ((eisenstein_series_bounds_2 - tree_eval_degree_bound) ^ 2 * (eisenstein_series_bounds_2 - matrix_determinant_diophantine_approximation) ^ 2 + (eisenstein_series_bounds_2 - tree_eval_degree_bound) * (eisenstein_series_bounds_2 - matrix_determinant_diophantine_approximation) * (eisenstein_series_bounds_2 + descent_approximation_framework - tree_eval_degree_bound -
              matrix_determinant_diophantine_approximation) * descent_approximation_framework +
            ((eisenstein_series_bounds_2 - tree_eval_degree_bound) * (eisenstein_series_bounds_2 - matrix_determinant_diophantine_approximation) + (eisenstein_series_bounds_2 + descent_approximation_framework - tree_eval_degree_bound - matrix_determinant_diophantine_approximation) * descent_approximation_framework) * descent_approximation_framework ^ 2 +
            (eisenstein_series_bounds_2 - tree_eval_degree_bound) * (eisenstein_series_bounds_2 - matrix_determinant_diophantine_approximation) * ((eisenstein_series_bounds_2 - tree_eval_degree_bound) * matrix_determinant_diophantine_approximation + (eisenstein_series_bounds_2 - matrix_determinant_diophantine_approximation) * tree_eval_degree_bound) +
            2 * (eisenstein_series_bounds_2 - tree_eval_degree_bound) * (eisenstein_series_bounds_2 - matrix_determinant_diophantine_approximation) * tree_eval_degree_bound * matrix_determinant_diophantine_approximation)) -
        p ^ 2 * ρ ^ 2) ≤
      w 2 * T ^ 2 * M := by
  have h21 : w 2 ≤ 1 := two_dvd_m.trans hM
  have hP1 : w (eisenstein_series_bounds_2 - tree_eval_degree_bound) ≤ 1 := hP.trans hM
  have hR : w (eisenstein_series_bounds_2 - matrix_determinant_diophantine_approximation) ≤ 1 := (w.map_sub _ _).trans (max_le h0 h2)
  have he1 : w (eisenstein_series_bounds_2 + descent_approximation_framework - tree_eval_degree_bound - matrix_determinant_diophantine_approximation) ≤ 1 := he.trans hM
  have hPR : w ((eisenstein_series_bounds_2 - tree_eval_degree_bound) * (eisenstein_series_bounds_2 - matrix_determinant_diophantine_approximation)) ≤ M := valuation_mul_left_bound w hP hR
  have hS : w ((eisenstein_series_bounds_2 - tree_eval_degree_bound) * (eisenstein_series_bounds_2 - matrix_determinant_diophantine_approximation) + (eisenstein_series_bounds_2 + descent_approximation_framework - tree_eval_degree_bound - matrix_determinant_diophantine_approximation) * descent_approximation_framework) ≤ M :=
    (w.map_add _ _).trans (max_le hPR (valuation_mul_left_bound w he h3))
  have hS1 : w ((eisenstein_series_bounds_2 - tree_eval_degree_bound) * (eisenstein_series_bounds_2 - matrix_determinant_diophantine_approximation) + (eisenstein_series_bounds_2 + descent_approximation_framework - tree_eval_degree_bound - matrix_determinant_diophantine_approximation) * descent_approximation_framework) ≤ 1 := hS.trans hM
  have hsq : ∀ x : F, w x ≤ 1 → w (x ^ 2) ≤ 1 := fun x hx => by
    rw [map_pow]; exact pow_le_one₀ zero_le hx
  have hQ : w ((eisenstein_series_bounds_2 - tree_eval_degree_bound) ^ 2 * (eisenstein_series_bounds_2 - matrix_determinant_diophantine_approximation) ^ 2 + (eisenstein_series_bounds_2 - tree_eval_degree_bound) * (eisenstein_series_bounds_2 - matrix_determinant_diophantine_approximation) * (eisenstein_series_bounds_2 + descent_approximation_framework - tree_eval_degree_bound - matrix_determinant_diophantine_approximation) * descent_approximation_framework +
      ((eisenstein_series_bounds_2 - tree_eval_degree_bound) * (eisenstein_series_bounds_2 - matrix_determinant_diophantine_approximation) + (eisenstein_series_bounds_2 + descent_approximation_framework - tree_eval_degree_bound - matrix_determinant_diophantine_approximation) * descent_approximation_framework) * descent_approximation_framework ^ 2 +
      (eisenstein_series_bounds_2 - tree_eval_degree_bound) * (eisenstein_series_bounds_2 - matrix_determinant_diophantine_approximation) * ((eisenstein_series_bounds_2 - tree_eval_degree_bound) * matrix_determinant_diophantine_approximation + (eisenstein_series_bounds_2 - matrix_determinant_diophantine_approximation) * tree_eval_degree_bound) + 2 * (eisenstein_series_bounds_2 - tree_eval_degree_bound) * (eisenstein_series_bounds_2 -
                                  matrix_determinant_diophantine_approximation) * tree_eval_degree_bound * matrix_determinant_diophantine_approximation) ≤ M := by
    refine (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le
      ((w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le ?_ ?_)) ?_)) ?_)) ?_)
    · refine valuation_mul_left_bound w ?_ (hsq _ hR)
      rw [pow_two]; exact valuation_mul_left_bound w hP hP1
    · exact valuation_mul_left_bound w (valuation_mul_left_bound w hPR he1) h3
    · exact valuation_mul_left_bound w hS (hsq _ h3)
    · refine valuation_mul_left_bound w hPR ((w.map_add _ _).trans (max_le ?_ ?_))
      · rw [map_mul]; exact (mul_le_mul' hP1 h2).trans (le_of_eq (mul_one 1))
      · rw [map_mul]; exact (mul_le_mul' hR h1).trans (le_of_eq (mul_one 1))
    · refine valuation_mul_left_bound w (valuation_mul_left_bound w ?_ h1) h2
      rw [mul_assoc]; exact valuation_mul_right_bound w h21 hPR
  have hp2 : w (p ^ 2) ≤ T ^ 2 := by rw [map_pow]; exact pow_le_pow_left₀ zero_le hp 2
  have hap : w (a * p) ≤ T ^ 2 := by rw [map_mul, pow_two]; exact mul_le_mul' ha hp
  have commutator_in_r : w (a * p * ρ - a * p * ((eisenstein_series_bounds_2 - tree_eval_degree_bound) * (eisenstein_series_bounds_2 - matrix_determinant_diophantine_approximation) + (eisenstein_series_bounds_2 + descent_approximation_framework - tree_eval_degree_bound - matrix_determinant_diophantine_approximation) * descent_approximation_framework) +
      p ^ 2 * ρ * ((eisenstein_series_bounds_2 - tree_eval_degree_bound) * (eisenstein_series_bounds_2 - matrix_determinant_diophantine_approximation) + (eisenstein_series_bounds_2 + descent_approximation_framework - tree_eval_degree_bound - matrix_determinant_diophantine_approximation) * descent_approximation_framework) - p ^ 2 * ((eisenstein_series_bounds_2 -
      tree_eval_degree_bound) ^ 2 * (eisenstein_series_bounds_2 - matrix_determinant_diophantine_approximation) ^ 2 +
      (eisenstein_series_bounds_2 - tree_eval_degree_bound) * (eisenstein_series_bounds_2 - matrix_determinant_diophantine_approximation) * (eisenstein_series_bounds_2 + descent_approximation_framework - tree_eval_degree_bound - matrix_determinant_diophantine_approximation) * descent_approximation_framework + ((eisenstein_series_bounds_2 - tree_eval_degree_bound) * (eisenstein_series_bounds_2 - matrix_determinant_diophantine_approximation) + (eisenstein_series_bounds_2 + descent_approximation_framework - tree_eval_degree_bound -
                                  matrix_determinant_diophantine_approximation) * descent_approximation_framework) * descent_approximation_framework ^ 2 + (eisenstein_series_bounds_2 - tree_eval_degree_bound) * (eisenstein_series_bounds_2 - matrix_determinant_diophantine_approximation) * ((eisenstein_series_bounds_2 - tree_eval_degree_bound) * matrix_determinant_diophantine_approximation + (eisenstein_series_bounds_2 - matrix_determinant_diophantine_approximation) * tree_eval_degree_bound) +
      2 * (eisenstein_series_bounds_2 - tree_eval_degree_bound) * (eisenstein_series_bounds_2 - matrix_determinant_diophantine_approximation) * tree_eval_degree_bound * matrix_determinant_diophantine_approximation)) ≤ T ^ 2 * M := by
    refine (w.map_sub _ _).trans (max_le ((w.map_add _ _).trans (max_le
      ((w.map_sub _ _).trans (max_le ?_ ?_)) ?_)) ?_)
    · rw [map_mul]; exact mul_le_mul' hap (hρ.trans two_dvd_m)
    · rw [map_mul]; exact mul_le_mul' hap hS
    · rw [map_mul, map_mul]
      calc w (p ^ 2) * w ρ * w ((eisenstein_series_bounds_2 - tree_eval_degree_bound) * (eisenstein_series_bounds_2 - matrix_determinant_diophantine_approximation) + (eisenstein_series_bounds_2 + descent_approximation_framework - tree_eval_degree_bound -
          matrix_determinant_diophantine_approximation) * descent_approximation_framework) ≤ T ^ 2 * 1 * M := mul_le_mul' (mul_le_mul' hp2 (hρ.trans h21)) hS
        _ = T ^ 2 * M := by rw [mul_one]
    · rw [map_mul]; exact mul_le_mul' hp2 hQ
  refine (w.map_sub _ _).trans (max_le ?_ ?_)
  · rw [map_mul]
    calc w 2 * w _ ≤ w 2 * (T ^ 2 * M) := mul_le_mul' le_rfl commutator_in_r
      _ = w 2 * T ^ 2 * M := (mul_assoc _ _ _).symm
  · rw [map_mul, map_pow w ρ]
    calc w (p ^ 2) * w ρ ^ 2 ≤ T ^ 2 * (w 2 * M) := by
          refine mul_le_mul' hp2 ?_
          rw [pow_two]; exact mul_le_mul' hρ (hρ.trans two_dvd_m)
      _ = w 2 * T ^ 2 * M := by rw [mul_left_comm, mul_assoc]

theorem scaling_identity_large_expression {F : Type} [Field F] (u a p ρ eisenstein_series_bounds_2 tree_eval_degree_bound matrix_determinant_diophantine_approximation descent_approximation_framework : F) (hu : u ≠ 0) :
    2 * (a * p * ρ - a * p * ((eisenstein_series_bounds_2 - tree_eval_degree_bound) * (eisenstein_series_bounds_2 - matrix_determinant_diophantine_approximation) + (eisenstein_series_bounds_2 + descent_approximation_framework - tree_eval_degree_bound - matrix_determinant_diophantine_approximation) * descent_approximation_framework) +
        p ^ 2 * ρ * ((eisenstein_series_bounds_2 - tree_eval_degree_bound) * (eisenstein_series_bounds_2 - matrix_determinant_diophantine_approximation) + (eisenstein_series_bounds_2 + descent_approximation_framework - tree_eval_degree_bound - matrix_determinant_diophantine_approximation) * descent_approximation_framework) -
        p ^ 2 * ((eisenstein_series_bounds_2 - tree_eval_degree_bound) ^ 2 * (eisenstein_series_bounds_2 - matrix_determinant_diophantine_approximation) ^ 2 + (eisenstein_series_bounds_2 - tree_eval_degree_bound) * (eisenstein_series_bounds_2 - matrix_determinant_diophantine_approximation) * (eisenstein_series_bounds_2 + descent_approximation_framework - tree_eval_degree_bound - matrix_determinant_diophantine_approximation) * descent_approximation_framework +
          ((eisenstein_series_bounds_2 - tree_eval_degree_bound) * (eisenstein_series_bounds_2 - matrix_determinant_diophantine_approximation) + (eisenstein_series_bounds_2 + descent_approximation_framework - tree_eval_degree_bound - matrix_determinant_diophantine_approximation) * descent_approximation_framework) * descent_approximation_framework ^ 2 +
          (eisenstein_series_bounds_2 - tree_eval_degree_bound) * (eisenstein_series_bounds_2 - matrix_determinant_diophantine_approximation) * ((eisenstein_series_bounds_2 - tree_eval_degree_bound) * matrix_determinant_diophantine_approximation + (eisenstein_series_bounds_2 - matrix_determinant_diophantine_approximation) * tree_eval_degree_bound) +
          2 * (eisenstein_series_bounds_2 - tree_eval_degree_bound) * (eisenstein_series_bounds_2 - matrix_determinant_diophantine_approximation) * tree_eval_degree_bound * matrix_determinant_diophantine_approximation)) -
      p ^ 2 * ρ ^ 2 =
      u ^ 20 * (2 * ((a / u ^ 10) * (p / u ^ 2) * (ρ / u ^ 8) -
          (a / u ^ 10) * (p / u ^ 2) * (((eisenstein_series_bounds_2 / u ^ 4) - (tree_eval_degree_bound / u ^ 4)) * ((eisenstein_series_bounds_2 / u ^ 4) -
          (matrix_determinant_diophantine_approximation / u ^ 4)) + ((eisenstein_series_bounds_2 / u ^ 4) + (descent_approximation_framework / u ^ 4) - (tree_eval_degree_bound / u ^ 4) -
          (matrix_determinant_diophantine_approximation / u ^ 4)) * (descent_approximation_framework / u ^ 4)) +
          (p / u ^ 2) ^ 2 * (ρ / u ^ 8) * (((eisenstein_series_bounds_2 / u ^ 4) - (tree_eval_degree_bound / u ^ 4)) * ((eisenstein_series_bounds_2 / u ^ 4) -
              (matrix_determinant_diophantine_approximation / u ^ 4)) + ((eisenstein_series_bounds_2 / u ^ 4) + (descent_approximation_framework / u ^ 4) - (tree_eval_degree_bound / u ^ 4) -
              (matrix_determinant_diophantine_approximation / u ^ 4)) * (descent_approximation_framework / u ^ 4)) -
          (p / u ^ 2) ^ 2 * (((eisenstein_series_bounds_2 / u ^ 4) - (tree_eval_degree_bound / u ^ 4)) ^ 2 * ((eisenstein_series_bounds_2 / u ^ 4) - (matrix_determinant_diophantine_approximation / u ^ 4)) ^ 2 +
              ((eisenstein_series_bounds_2 / u ^ 4) - (tree_eval_degree_bound / u ^ 4)) * ((eisenstein_series_bounds_2 / u ^ 4) - (matrix_determinant_diophantine_approximation / u ^ 4)) * ((eisenstein_series_bounds_2 / u ^ 4) +
              (descent_approximation_framework / u ^ 4) - (tree_eval_degree_bound / u ^ 4) - (matrix_determinant_diophantine_approximation / u ^ 4)) * (descent_approximation_framework / u ^ 4) +
            (((eisenstein_series_bounds_2 / u ^ 4) - (tree_eval_degree_bound / u ^ 4)) * ((eisenstein_series_bounds_2 / u ^ 4) - (matrix_determinant_diophantine_approximation / u ^ 4)) + ((eisenstein_series_bounds_2 / u ^ 4) +
                (descent_approximation_framework / u ^ 4) - (tree_eval_degree_bound / u ^ 4) - (matrix_determinant_diophantine_approximation / u ^ 4)) * (descent_approximation_framework / u ^ 4)) * (descent_approximation_framework / u ^ 4) ^ 2 +
            ((eisenstein_series_bounds_2 / u ^ 4) - (tree_eval_degree_bound / u ^ 4)) * ((eisenstein_series_bounds_2 / u ^ 4) - (matrix_determinant_diophantine_approximation / u ^ 4)) * (((eisenstein_series_bounds_2 / u ^ 4) -
                (tree_eval_degree_bound / u ^ 4)) * (matrix_determinant_diophantine_approximation / u ^ 4) + ((eisenstein_series_bounds_2 / u ^ 4) - (matrix_determinant_diophantine_approximation / u ^ 4)) * (tree_eval_degree_bound / u ^ 4)) +
            2 * ((eisenstein_series_bounds_2 / u ^ 4) - (tree_eval_degree_bound / u ^ 4)) * ((eisenstein_series_bounds_2 / u ^ 4) -
                (matrix_determinant_diophantine_approximation / u ^ 4)) * (tree_eval_degree_bound / u ^ 4) * (matrix_determinant_diophantine_approximation / u ^ 4))) -
        (p / u ^ 2) ^ 2 * (ρ / u ^ 8) ^ 2) := by
  field_simp

theorem valuation_bound_permuted_difference (hR : uniform_shift_bound_section_bundle_quotient) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : approximation_sequence 2 w δ) (c : Fin 4 → F) (hs : sub_equiv_inductive D c) (hr : def_valuation_family_main_theorem_9 D w δ c) (he : ¬ term_qmmesj w c < 1) :
    (norm_sup w c * w (def_valuation_family_main_theorem_4 D δ c - def_valuation_family_main_theorem_5 D δ c)) ^ 2 ≤
      w 2 ^ 2 * max (term_hjnnub D w c) ((w 2 * pair_sup D w c ^ 2) ^ 2) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨heq, kernel_nonzero_3, -, -⟩ := hs
  have morphism_evaluation_at_points : term_qmmesj w (swap_last_two c) = 1 ∧ term_ajacic w c < 1 ∧ cross_pair_norm D w c < pair_sup D w c ∧ def_valuation_family_main_theorem_8 D w δ c < pair_sup D w c := by
    have h := hr
    unfold def_valuation_family_main_theorem_9 at h
    rwa [if_neg he] at h
  obtain ⟨hac, hnb, -, hjm⟩ := morphism_evaluation_at_points
  have hle : ∀ i, w (c i) ≤ norm_sup w c := fun i =>
    Finset.le_sup (f := fun j => w (c j)) (Finset.mem_univ i)
  have quadratic_form_real_part_nonnegativity : 0 < norm_sup w c :=
    lt_of_lt_of_le (zero_lt_iff.mpr ((map_ne_zero w).mpr (kernel_nonzero_3 0))) (hle 0)
  have hnz : norm_sup w c ≠ 0 := quadratic_form_real_part_nonnegativity.ne'
  have h_max_eq_sup : max (w (c 0)) (w (c 1)) = norm_sup w c := by
    refine le_antisymm (max_le (hle 0) (hle 1)) ?_
    by_contra h
    push Not at h
    exact he (by rw [term_qmmesj, div_lt_one₀ quadratic_form_real_part_nonnegativity]; exact h)
  have h_pow_le_6 : max (w (c 2)) (w (c 3)) = norm_sup w c := by
    have hA : norm_sup w (swap_last_two c) = norm_sup w c := valuation_max_invariant_under_cyclic_shift w c 2
    have e1 : term_qmmesj w (swap_last_two c) = max (w (c 2)) (w (c 3)) / norm_sup w c := by
      rw [term_qmmesj, hA]; rfl
    rw [e1, div_eq_one_iff_eq hnz] at hac
    exact hac
  have hbe : w (c 0 ^ 8 - c 1 ^ 8) < norm_sup w c ^ 8 := by
    have h := hnb
    unfold term_ajacic diff_eighth_powers at h
    rwa [div_lt_one₀ (pow_pos quadratic_form_real_part_nonnegativity 8)] at h
  obtain ⟨h0, h1⟩ := equal_valuation_from_eighth_power_diff_valuation_permutation_invariance_2 w _ _ _ h_max_eq_sup hbe
  have h_b_e_scaling : w (c 2 ^ 8 - c 3 ^ 8) < norm_sup w c ^ 8 := by
    have e : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * heq
    rwa [e]
  obtain ⟨h2', -⟩ := equal_valuation_from_eighth_power_diff_valuation_permutation_invariance_2 w _ _ _ h_pow_le_6 h_b_e_scaling
  have hd : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2) := by
    have z_sub_x_ne_zero := congrArg D heq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat,
      show 8 - 1 = 7 from rfl] at z_sub_x_ne_zero
    linear_combination (1 / 8 : F) * z_sub_x_ne_zero
  have hm0 : scaled_cross_difference D δ c 0 = 4 * (δ (c 3) * (c 1 * D (c 2) - c 2 * D (c 1)) -
      δ (c 2) * (c 1 * D (c 3) - c 3 * D (c 1)) + δ (c 1) * (c 2 * D (c 3) - c 3 * D (c 2))) := by
    rw [scaled_cross_difference, expansion_in_error]; rfl
  have exponential_inverse_for_level_two : scaled_cross_difference D δ c 2 = 4 * (δ (c 3) * (c 0 * D (c 1) - c 1 * D (c 0)) -
      δ (c 1) * (c 0 * D (c 3) - c 3 * D (c 0)) + δ (c 0) * (c 1 * D (c 3) - c 3 * D (c 1))) := by
    rw [scaled_cross_difference, expansion_in_error]; rfl
  obtain ⟨ρ, h_rho_cond⟩ : ∃ ρ : F, ρ = 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) -
      c 2 ^ 7 * δ (c 2)) + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2 := ⟨_, rfl⟩
  have hρ : w ρ ≤ w 2 * norm_sup w c ^ 8 := by rw [h_rho_cond]; exact (hR K F w δ h2 hap).1 c heq
  have hE := octic_valuation_main_identity (c 0) (c 1) (c 2) (c 3) (D (c 0)) (D (c 1)) (D (c 2)) (D (c 3))
    (δ (c 0)) (δ (c 1)) (δ (c 2)) (δ (c 3)) (scaled_cross_difference D δ c 0) (scaled_cross_difference D δ c 2) ρ heq hd hm0 exponential_inverse_for_level_two h_rho_cond
  have c0 : c 0 ≠ 0 := kernel_nonzero_3 0
  have c2 : c 2 ≠ 0 := kernel_nonzero_3 2
  have hdiff : def_valuation_family_main_theorem_4 D δ c - def_valuation_family_main_theorem_5 D δ c = (c 2 ^ 14 * (scaled_cross_difference D δ c 0 ^ 2 + c 1 * c 2 *
      (c 1 * D (c 3) - c 3 * D (c 1)) * (c 2 * D (c 3) - c 3 * D (c 2))) -
      c 0 ^ 7 * (c 0 ^ 7 * scaled_cross_difference D δ c 2 ^ 2 + (c 1 * D (c 3) - c 3 * D (c 1)) *
        (c 2 ^ 8 * c 3 * (c 0 * D (c 1) - c 1 * D (c 0)) +
          (c 0 ^ 8 - c 1 ^ 8) * c 0 * (c 1 * D (c 3) - c 3 * D (c 1))))) /
      (c 0 ^ 7 * c 2 ^ 14) := by
    unfold def_valuation_family_main_theorem_4 def_valuation_family_main_theorem_5 diff_eighth_powers pairwise_wronskian
    field_simp
  rw [hE, scaling_identity_large_expression (c 0) _ _ _ _ _ _ _ c0] at hdiff
  have hX : norm_sup w c * w (def_valuation_family_main_theorem_4 D δ c - def_valuation_family_main_theorem_5 D δ c) =
      w (2 * ((c 2 ^ 7 * scaled_cross_difference D δ c 0 / c 0 ^ 10) * ((c 1 * D (c 3) -
          c 3 * D (c 1)) / c 0 ^ 2) * (ρ / c 0 ^ 8) -
          (c 2 ^ 7 * scaled_cross_difference D δ c 0 / c 0 ^ 10) * ((c 1 * D (c 3) -
          c 3 * D (c 1)) / c 0 ^ 2) * ((((c 0 ^ 4) / c 0 ^ 4) -
          ((c 1 ^ 4) / c 0 ^ 4)) * (((c 0 ^ 4) / c 0 ^ 4) - ((c 2 ^ 4) / c 0 ^ 4)) +
          (((c 0 ^ 4) / c 0 ^ 4) + ((c 3 ^ 4) / c 0 ^ 4) - ((c 1 ^ 4) / c 0 ^ 4) -
          ((c 2 ^ 4) / c 0 ^ 4)) * ((c 3 ^ 4) / c 0 ^ 4)) +
          ((c 1 * D (c 3) -
              c 3 * D (c 1)) / c 0 ^ 2) ^ 2 * (ρ / c 0 ^ 8) * ((((c 0 ^ 4) / c 0 ^ 4) -
              ((c 1 ^ 4) / c 0 ^ 4)) * (((c 0 ^ 4) / c 0 ^ 4) - ((c 2 ^ 4) / c 0 ^ 4)) +
              (((c 0 ^ 4) / c 0 ^ 4) + ((c 3 ^ 4) / c 0 ^ 4) - ((c 1 ^ 4) / c 0 ^ 4) -
              ((c 2 ^ 4) / c 0 ^ 4)) * ((c 3 ^ 4) / c 0 ^ 4)) -
          ((c 1 * D (c 3) - c 3 * D (c 1)) / c 0 ^ 2) ^ 2 * ((((c 0 ^ 4) / c 0 ^ 4) -
              ((c 1 ^ 4) / c 0 ^ 4)) ^ 2 * (((c 0 ^ 4) / c 0 ^ 4) - ((c 2 ^ 4) / c 0 ^ 4)) ^ 2 +
              (((c 0 ^ 4) / c 0 ^ 4) - ((c 1 ^ 4) / c 0 ^ 4)) * (((c 0 ^ 4) / c 0 ^ 4) -
              ((c 2 ^ 4) / c 0 ^ 4)) * (((c 0 ^ 4) / c 0 ^ 4) + ((c 3 ^ 4) / c 0 ^ 4) -
              ((c 1 ^ 4) / c 0 ^ 4) - ((c 2 ^ 4) / c 0 ^ 4)) * ((c 3 ^ 4) / c 0 ^ 4) +
            ((((c 0 ^ 4) / c 0 ^ 4) - ((c 1 ^ 4) / c 0 ^ 4)) * (((c 0 ^ 4) / c 0 ^ 4) -
                ((c 2 ^ 4) / c 0 ^ 4)) + (((c 0 ^ 4) / c 0 ^ 4) + ((c 3 ^ 4) / c 0 ^ 4) -
                ((c 1 ^ 4) / c 0 ^ 4) -
                ((c 2 ^ 4) / c 0 ^ 4)) * ((c 3 ^ 4) / c 0 ^ 4)) * ((c 3 ^ 4) / c 0 ^ 4) ^ 2 +
            (((c 0 ^ 4) / c 0 ^ 4) - ((c 1 ^ 4) / c 0 ^ 4)) * (((c 0 ^ 4) / c 0 ^ 4) -
                ((c 2 ^ 4) / c 0 ^ 4)) * ((((c 0 ^ 4) / c 0 ^ 4) -
                ((c 1 ^ 4) / c 0 ^ 4)) * ((c 2 ^ 4) / c 0 ^ 4) + (((c 0 ^ 4) / c 0 ^ 4) -
                ((c 2 ^ 4) / c 0 ^ 4)) * ((c 1 ^ 4) / c 0 ^ 4)) +
            2 * (((c 0 ^ 4) / c 0 ^ 4) - ((c 1 ^ 4) / c 0 ^ 4)) * (((c 0 ^ 4) / c 0 ^ 4) -
                ((c 2 ^ 4) / c 0 ^ 4)) * ((c 1 ^ 4) / c 0 ^ 4) * ((c 2 ^ 4) / c 0 ^ 4))) -
        ((c 1 * D (c 3) - c 3 * D (c 1)) / c 0 ^ 2) ^ 2 * (ρ / c 0 ^ 8) ^ 2) := by
    rw [hdiff, map_div₀, map_mul, map_mul, map_pow, map_pow, map_pow, h0, h2']
    have e1 : norm_sup w c ^ 7 * norm_sup w c ^ 14 = norm_sup w c * norm_sup w c ^ 20 := by
      rw [← pow_add, ← pow_succ']
    rw [e1, mul_div_assoc', ← mul_assoc, mul_comm (norm_sup w c * norm_sup w c ^ 20), mul_div_assoc,
      div_self (mul_ne_zero hnz (pow_ne_zero _ hnz)), mul_one]
  have h_extra_21 : w (c 1 * D (c 3) - c 3 * D (c 1)) ≤ pair_sup D w c * norm_sup w c ^ 2 := by
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D c q.1 q.2))
      (Finset.mem_univ (1, 3))
    rw [pair_sup, div_mul_cancel₀ _ (pow_ne_zero 2 hnz)]
    exact h
  have hmi : w (scaled_cross_difference D δ c 0) ≤ pair_sup D w c * norm_sup w c ^ 3 := by
    have hmn : extended_model D w δ c 0 ≤ def_valuation_family_main_theorem_8 D w δ c := Finset.le_sup (f := extended_model D w δ c) (Finset.mem_univ 0)
    have e : w (scaled_cross_difference D δ c 0) = extended_model D w δ c 0 * norm_sup w c ^ 3 := by
      unfold extended_model; rw [div_mul_cancel₀ _ (pow_ne_zero 3 hnz)]
    rw [e]
    exact mul_le_mul' (hmn.trans hjm.le) le_rfl
  have ha' : w (c 2 ^ 7 * scaled_cross_difference D δ c 0 / c 0 ^ 10) ≤ pair_sup D w c := by
    rw [map_div₀, map_mul, map_pow, map_pow, h2', h0, div_le_iff₀ (pow_pos quadratic_form_real_part_nonnegativity 10)]
    calc norm_sup w c ^ 7 * w (scaled_cross_difference D δ c 0) ≤ norm_sup w c ^ 7 * (pair_sup D w c * norm_sup w c ^ 3) :=
          mul_le_mul' le_rfl hmi
      _ = pair_sup D w c * norm_sup w c ^ 10 := by rw [mul_left_comm, ← pow_add]
  have hp' : w ((c 1 * D (c 3) - c 3 * D (c 1)) / c 0 ^ 2) ≤ pair_sup D w c := by
    rw [map_div₀, map_pow, h0, div_le_iff₀ (pow_pos quadratic_form_real_part_nonnegativity 2)]; exact h_extra_21
  have h_one_le_rho : w (ρ / c 0 ^ 8) ≤ w 2 := by
    rw [map_div₀, map_pow, h0, div_le_iff₀ (pow_pos quadratic_form_real_part_nonnegativity 8)]; exact hρ
  have hW : ∀ i, w (c i ^ 4 / c 0 ^ 4) ≤ 1 := by
    intro i
    rw [map_div₀, map_pow, map_pow, h0, div_le_one₀ (pow_pos quadratic_form_real_part_nonnegativity 4)]
    exact pow_le_pow_left₀ zero_le (hle i) 4
  have implies_sum_bounds : w (c 1 ^ 4 / c 0 ^ 4) = 1 := by
    rw [map_div₀, map_pow, map_pow, h0, h1, div_self (pow_ne_zero 4 hnz)]
  have hsum : (c 0 ^ 4 / c 0 ^ 4) ^ 2 + (c 3 ^ 4 / c 0 ^ 4) ^ 2 =
      (c 1 ^ 4 / c 0 ^ 4) ^ 2 + (c 2 ^ 4 / c 0 ^ 4) ^ 2 := by
    have key : ∀ x : F, (x ^ 4 / c 0 ^ 4) ^ 2 = x ^ 8 / (c 0 ^ 4) ^ 2 := fun x => by
      rw [div_pow, ← pow_mul]
    rw [key, key, key, key, ← add_div, ← add_div, heq]
  have coroot_commutes_with_other_e := valuation_sum_difference_bound_valuation_permutation_invariance_2 w _ _ _ _ hsum (hW 0) (hW 2) (hW 3)
  have hB := valuation_bound_large_expression w _ _ _ _ _ _ _ (pair_sup D w c) (max (w (c 0 ^ 4 / c 0 ^ 4 -
      c 1 ^ 4 / c 0 ^ 4)) (w 2)) ha' hp' h_one_le_rho
    (hW 0) (hW 1) (hW 2) (hW 3) (le_max_left _ _) coroot_commutes_with_other_e (le_max_right _ _)
    (max_le ((w.map_sub _ _).trans (max_le (hW 0) (hW 1))) h2.le)
  rw [hX]
  have hem : term_qmmesj w c = 1 := by rw [term_qmmesj, h_max_eq_sup, div_self hnz]
  rcases le_or_gt (w (c 0 ^ 4 / c 0 ^ 4 - c 1 ^ 4 / c 0 ^ 4)) (w 2) with hc | hc
  · rw [max_eq_right hc] at hB
    refine (pow_le_pow_left₀ zero_le hB 2).trans ?_
    rw [mul_pow, mul_comm]
    exact mul_le_mul' le_rfl (le_max_right _ _)
  · rw [max_eq_left hc.le] at hB
    have hP0 : w (c 0 ^ 4 / c 0 ^ 4 - c 1 ^ 4 / c 0 ^ 4) ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hc)
    have hQ : w (c 0 ^ 4 / c 0 ^ 4 + c 1 ^ 4 / c 0 ^ 4) = w (c 0 ^ 4 / c 0 ^ 4 -
        c 1 ^ 4 / c 0 ^ 4) := by
      have e : c 0 ^ 4 / c 0 ^ 4 + c 1 ^ 4 / c 0 ^ 4 =
          (c 0 ^ 4 / c 0 ^ 4 - c 1 ^ 4 / c 0 ^ 4) + 2 * (c 1 ^ 4 / c 0 ^ 4) := by ring
      rw [e, Valuation.map_add_eq_of_lt_left]
      rw [map_mul, implies_sum_bounds, mul_one]; exact hc
    have counting_eq_div : term_ajacic w c = (w (c 0 ^ 4 / c 0 ^ 4 - c 1 ^ 4 / c 0 ^ 4)) ^ 2 := by
      unfold term_ajacic diff_eighth_powers
      have e : c 0 ^ 8 - c 1 ^ 8 = c 0 ^ 8 *
          ((c 0 ^ 4 / c 0 ^ 4 - c 1 ^ 4 / c 0 ^ 4) * (c 0 ^ 4 / c 0 ^ 4 + c 1 ^ 4 / c 0 ^ 4)) := by
        field_simp
        ring
      rw [e, map_mul, map_mul, hQ, map_pow, h0, mul_div_cancel_left₀ _ (pow_ne_zero 8 hnz),
        pow_two]
    have h4 : w 4 = w 2 ^ 2 := by rw [← map_pow]; norm_num
    have h_pow_pos : term_hjnnub D w c = pair_sup D w c ^ 4 * (w (c 0 ^ 4 / c 0 ^ 4 - c 1 ^ 4 / c 0 ^ 4)) ^ 2 := by
      unfold term_hjnnub
      rw [hem, counting_eq_div, one_pow, one_pow, one_mul, mul_one, h4,
        max_eq_left (pow_le_pow_left₀ zero_le hc.le 2), pow_two ((w (c 0 ^ 4 / c 0 ^ 4 -
            c 1 ^ 4 / c 0 ^ 4)) ^ 2), ← mul_assoc,
        mul_div_assoc, div_self (pow_ne_zero 2 hP0), mul_one]
    refine (pow_le_pow_left₀ zero_le hB 2).trans ?_
    rw [h_pow_pos, mul_pow, mul_pow, ← pow_mul, mul_assoc]
    exact mul_le_mul' le_rfl (le_max_left _ _)

theorem derived_identity_eighth_powers {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (hd : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2)) :
    c 0 ^ 7 * scaled_cross_difference D δ c 1 = c 1 ^ 7 * scaled_cross_difference D δ c 0 + 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) -
      c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) * pairwise_wronskian D c 2 3 := by
  have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant : (1 : Fin 4).succAbove 0 = 0 := rfl
  have h_block_one : (1 : Fin 4).succAbove 1 = 2 := rfl
  have h_off_diag_zero : (1 : Fin 4).succAbove 2 = 3 := rfl
  have block_matrix_product_first_entry : (0 : Fin 4).succAbove 0 = 1 := rfl
  have h_upper_unipotent_apply : (0 : Fin 4).succAbove 1 = 2 := rfl
  have h_linear_identity : (0 : Fin 4).succAbove 2 = 3 := rfl
  simp only [scaled_cross_difference, three_by_three_determinant_minor, pairwise_wronskian, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Function.comp,
    frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant, h_block_one, h_off_diag_zero, block_matrix_product_first_entry, h_upper_unipotent_apply, h_linear_identity]
  linear_combination (4 * (D (c 2) * δ (c 3) - D (c 3) * δ (c 2))) * heq +
    (4 * (c 3 * δ (c 2) - c 2 * δ (c 3))) * hd

theorem permuted_formula {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) :
    def_valuation_family_main_theorem_5 D δ ![c 0, c 2, c 1, c 3] = (c 0 ^ 7 * scaled_cross_difference D δ c 1 ^ 2 + pairwise_wronskian D c 2 3 *
      (c 1 ^ 8 * c 3 * pairwise_wronskian D c 0 2 + (c 0 ^ 8 - c 2 ^ 8) * c 0 * pairwise_wronskian D c 2 3)) / c 1 ^ 14 := by
  have frame_e2_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant : (2 : Fin 4).succAbove 0 = 0 := rfl
  have frame_e2_minus_e1_nonzero_frame_lambda_nonzero_and_j_invariant : (2 : Fin 4).succAbove 1 = 1 := rfl
  have block_two_two_one : (2 : Fin 4).succAbove 2 = 3 := rfl
  have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant : (1 : Fin 4).succAbove 0 = 0 := rfl
  have h_block_one : (1 : Fin 4).succAbove 1 = 2 := rfl
  have h_off_diag_zero : (1 : Fin 4).succAbove 2 = 3 := rfl
  simp only [def_valuation_family_main_theorem_5, diff_eighth_powers, scaled_cross_difference, three_by_three_determinant_minor, pairwise_wronskian, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons, Function.comp, frame_e2_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant, frame_e2_minus_e1_nonzero_frame_lambda_nonzero_and_j_invariant, block_two_two_one, frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant, h_block_one, h_off_diag_zero]

theorem difference_expanded {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (hd : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2))
    (h0 : c 0 ≠ 0) (h1 : c 1 ≠ 0) :
    c 0 ^ 7 * c 1 ^ 14 * (def_valuation_family_main_theorem_4 D δ c - def_valuation_family_main_theorem_5 D δ ![c 0, c 2, c 1, c 3]) =
      -(pairwise_wronskian D c 2 3 * (2 * c 1 ^ 7 * (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) -
        c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2))) * scaled_cross_difference D δ c 0 + pairwise_wronskian D c 2 3 *
        ((4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2))) ^ 2 +
          (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)))) := by
  have hm := derived_identity_eighth_powers D δ c heq hd
  rw [permuted_formula, def_valuation_family_main_theorem_4]
  set H := 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2))
  set m0 := scaled_cross_difference D δ c 0
  set m1 := scaled_cross_difference D δ c 1
  have hc : c 0 ^ 7 * c 1 ^ 14 * ((m0 ^ 2 + c 1 * c 2 * pairwise_wronskian D c 1 3 * pairwise_wronskian D c 2 3) / c 0 ^ 7 -
      (c 0 ^ 7 * m1 ^ 2 + pairwise_wronskian D c 2 3 * (c 1 ^ 8 * c 3 * pairwise_wronskian D c 0 2 +
        (c 0 ^ 8 - c 2 ^ 8) * c 0 * pairwise_wronskian D c 2 3)) / c 1 ^ 14) =
      c 1 ^ 14 * (m0 ^ 2 + c 1 * c 2 * pairwise_wronskian D c 1 3 * pairwise_wronskian D c 2 3) - c 0 ^ 7 *
      (c 0 ^ 7 * m1 ^ 2 + pairwise_wronskian D c 2 3 * (c 1 ^ 8 * c 3 * pairwise_wronskian D c 0 2 +
        (c 0 ^ 8 - c 2 ^ 8) * c 0 * pairwise_wronskian D c 2 3)) := by
    field_simp
  rw [hc]
  simp only [pairwise_wronskian] at hm ⊢
  linear_combination (-(c 0 ^ 7 * m1 + c 1 ^ 7 * m0 + H * (c 2 * D (c 3) - c 3 * D (c 2)))) * hm +
    (c 2 * D (c 3) - c 3 * D (c 2)) * c 1 ^ 8 * c 2 * c 3 * hd -
    (c 2 * D (c 3) - c 3 * D (c 2)) * c 1 ^ 8 * c 2 * D (c 3) * heq

theorem derivative_eighth_power_sum_consequence {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    (D : Derivation K F F) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2) := by
  have h := congrArg D heq
  simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h
  norm_num at h
  have z_sub_x_ne_zero : (8 : F) ≠ 0 := by norm_num
  apply mul_left_cancel₀ z_sub_x_ne_zero
  linear_combination h

theorem valuation_bound_H_and_quadratic {F : Type} [Field F] [CharZero F] (w : Valuation F Γ) (a b e d H : F)
    (heq : a ^ 2 + d ^ 2 = b ^ 2 + e ^ 2) (u Q : Γ) (ha : w a ≤ u) (hb : w b ≤ u) (he : w e ≤ u)
    (hd : w d ≤ u) (h2 : w 2 ≤ 1) (hPQ : w (a - b) ≤ Q) (q_pow_ten_ge_two : w 2 * u ≤ Q) (q_rewrite : Q ≤ u)
    (hrel : w (H + (a + d - b - e) ^ 2 / 2) ≤ w 2 * (u * u)) :
    w H ≤ Q * u ∧ w (H ^ 2 + (a ^ 2 - b ^ 2) * (a ^ 2 - e ^ 2)) ≤ w 2 * (Q * u * u * u) := by
  have hG : (a + d - b - e) ^ 2 / 2 = (a - b) * (a - e) + (a + d - b - e) * d := by
    linear_combination (-1 / 2 : F) * heq
  have implies_euclidean_plane : (a + d - b - e) ^ 2 = 2 * ((a + d - b - e) ^ 2 / 2) := by ring
  generalize (a + d - b - e) ^ 2 / 2 = G at hG implies_euclidean_plane hrel
  have surj_witness : w (a - b) ≤ u := Valuation.map_sub_le _ ha hb
  have h_galois_scaling : w (a - e) ≤ u := Valuation.map_sub_le _ ha he
  have trunc_error_bound : w (a + d - b - e) ≤ u :=
    Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_add_le _ ha hd) hb) he
  have h_adjoin_le_q : w (a + d - b - e) ≤ Q := by
    by_contra hlt
    push Not at hlt
    have hEpos : 0 < w (a + d - b - e) := lt_of_le_of_lt zero_le hlt
    have hGE : w G ≤ w (a + d - b - e) * u := by
      rw [hG]
      refine Valuation.map_add_le _ ?_ ?_
      · rw [map_mul]; exact mul_le_mul' (hPQ.trans hlt.le) h_galois_scaling
      · rw [map_mul]; exact mul_le_mul_right hd _
    have hsq : w (a + d - b - e) * w (a + d - b - e) ≤ w (a + d - b - e) * (w 2 * u) := by
      calc w (a + d - b - e) * w (a + d - b - e) = w 2 * w G := by
            rw [← map_mul, ← map_mul, ← sq, implies_euclidean_plane]
        _ ≤ w 2 * (w (a + d - b - e) * u) := mul_le_mul_right hGE _
        _ = w (a + d - b - e) * (w 2 * u) := mul_left_comm _ _ _
    exact absurd ((le_of_mul_le_mul_left hsq hEpos).trans q_pow_ten_ge_two) (not_le.mpr hlt)
  have canonical_in_open : w G ≤ Q * u := by
    rw [hG]
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul]; exact mul_le_mul' hPQ h_galois_scaling
    · rw [map_mul]; exact mul_le_mul' h_adjoin_le_q hd
  have h_quad_bound : w 2 * (u * u) ≤ Q * u := by
    rw [← mul_assoc]; exact mul_le_mul_left q_pow_ten_ge_two u
  have hH : w H ≤ Q * u := by
    have h' : H = (H + G) - G := by ring
    rw [h']; exact Valuation.map_sub_le _ (hrel.trans h_quad_bound) canonical_in_open
  refine ⟨hH, ?_⟩
  have hK : H ^ 2 + (a ^ 2 - b ^ 2) * (a ^ 2 - e ^ 2) = (H + G) * (H + G - 2 * G) +
      2 * ((a - b) * (a - b) * (a - e) * (a - e) + (a - b) * (a - e) * (a + d - b - e) * d +
        G * d * d + (a - b) * a * a * (a - e) * 2 -
          (a - b) * a * (a - e) * ((a - b) + (a - e))) := by
    linear_combination (G + (a - b) * (a - e) + (a + d - b - e) * d) * hG + d * d * implies_euclidean_plane
  rw [hK]
  have h_two_g_le_iter : w (2 * G) ≤ w 2 * (u * u) := by
    rw [map_mul]; exact mul_le_mul_right (canonical_in_open.trans (mul_le_mul_left q_rewrite u)) _
  have H_product_rule : w ((H + G) * (H + G - 2 * G)) ≤ w 2 * (Q * u * u * u) := by
    rw [map_mul]
    calc w (H + G) * w (H + G - 2 * G) ≤ (w 2 * (u * u)) * (w 2 * (u * u)) :=
          mul_le_mul' hrel (Valuation.map_sub_le _ hrel h_two_g_le_iter)
      _ = w 2 * (w 2 * u * u * u * u) := by ac_rfl
      _ ≤ w 2 * (Q * u * u * u) :=
          mul_le_mul_right (mul_le_mul_left (mul_le_mul_left (mul_le_mul_left q_pow_ten_ge_two u) u) u) _
  have log_approx_bound : w ((a - b) * (a - b) * (a - e) * (a - e) + (a - b) * (a - e) * (a + d - b - e) * d +
        G * d * d + (a - b) * a * a * (a - e) * 2 - (a - b) * a * (a - e) * ((a - b) + (a - e)))
      ≤ Q * u * u * u := by
    refine Valuation.map_sub_le _ (Valuation.map_add_le _ (Valuation.map_add_le _
      (Valuation.map_add_le _ ?_ ?_) ?_) ?_) ?_
    · simp only [map_mul]; exact mul_le_mul' (mul_le_mul' (mul_le_mul' hPQ surj_witness) h_galois_scaling) h_galois_scaling
    · simp only [map_mul]; exact mul_le_mul' (mul_le_mul' (mul_le_mul' hPQ h_galois_scaling) trunc_error_bound) hd
    · simp only [map_mul]; exact mul_le_mul' (mul_le_mul' canonical_in_open hd) hd
    · simp only [map_mul]
      calc w (a - b) * w a * w a * w (a - e) * w 2 ≤ Q * u * u * u * 1 :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' hPQ ha) ha) h_galois_scaling) h2
        _ = Q * u * u * u := mul_one _
    · simp only [map_mul]
      exact mul_le_mul' (mul_le_mul' (mul_le_mul' hPQ ha) h_galois_scaling) (Valuation.map_add_le _ surj_witness h_galois_scaling)
  refine Valuation.map_add_le _ H_product_rule ?_
  rw [map_mul]; exact mul_le_mul_right log_approx_bound _

theorem gamma_power_rearrangement_1 (a t q n : Γ) :
    a * n ^ 7 * (q * n ^ 4) * (t * n ^ 3) = a * t * q * n ^ 14 := by
  simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]

theorem gamma_power_rearrangement_2 (a t q n : Γ) :
    t * n ^ 2 * (a * (q * n ^ 4 * n ^ 4 * n ^ 4)) = a * t * q * n ^ 14 := by
  simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]

theorem gamma_power_rearrangement_3 (n x : Γ) : n ^ 16 * (n * x * n ^ 4) = n ^ 7 * n ^ 14 * x := by
  simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]

theorem gamma_power_rearrangement_4 (a t q n : Γ) :
    t * n ^ 2 * (a * t * q * n ^ 14) = n ^ 16 * (a * t * t * q) := by
  simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]

theorem gamma_square_rearrangement (a t n : Γ) :
    (a * t * t * (a * n ^ 4)) ^ 2 = a ^ 2 * (a * t ^ 2) ^ 2 * n ^ 8 := by
  simp only [pow_succ, pow_zero, one_mul, mul_pow, mul_assoc, mul_comm, mul_left_comm]

theorem gamma_substitution_identity (a t p b n : Γ) (h : b * n ^ 8 = p * p) :
    (a * t * t * p) ^ 2 = a ^ 2 * (t ^ 4 * b) * n ^ 8 := by
  rw [show a ^ 2 * (t ^ 4 * b) * n ^ 8 = a ^ 2 * t ^ 4 * (b * n ^ 8) by simp only [mul_assoc], h]
  simp only [pow_succ, pow_zero, one_mul, mul_pow, mul_assoc, mul_comm, mul_left_comm]

theorem gamma_split_a_squared (a n : Γ) : a * a * n ^ 8 = a * n ^ 4 * (a * n ^ 4) := by
  simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]

theorem valuation_bound_permuted_vector (hR : uniform_shift_bound_section_bundle_quotient) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : approximation_sequence 2 w δ) (c : Fin 4 → F) (hs : sub_equiv_inductive D c) (hr : def_valuation_family_main_theorem_9 D w δ c) (he : ¬ term_qmmesj w c < 1) :
    (norm_sup w c * w (def_valuation_family_main_theorem_4 D δ c - def_valuation_family_main_theorem_5 D δ ![c 0, c 2, c 1, c 3])) ^ 2 ≤
      w 2 ^ 2 * max (term_hjnnub D w c) ((w 2 * pair_sup D w c ^ 2) ^ 2) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have kernel_nonzero_3 := hs.ne
  have heq := hs.eq
  have hd := derivative_eighth_power_sum_consequence D c heq
  have hk := difference_expanded D δ c heq hd (kernel_nonzero_3 0) (kernel_nonzero_3 1)
  have hrel := (hR K F w δ h2 hap).1 c heq
  rw [def_valuation_family_main_theorem_9, if_neg he] at hr
  obtain ⟨-, hnb, -, hjm⟩ := hr
  have hle : ∀ i, w (c i) ≤ norm_sup w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have hpos : ∀ i, 0 < w (c i) := fun i => by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).mpr (kernel_nonzero_3 i)
  have quadratic_form_real_part_nonnegativity : 0 < norm_sup w c := (hpos 0).trans_le (hle 0)
  have hnk : ∀ k : ℕ, 0 < norm_sup w c ^ k := fun k => zero_lt_iff.mpr (pow_ne_zero k quadratic_form_real_part_nonnegativity.ne')
  have kron_delta_eq_one : term_qmmesj w c = 1 :=
    le_antisymm ((div_le_one₀ quadratic_form_real_part_nonnegativity).mpr (max_le (hle 0) (hle 1))) (not_lt.mp he)
  have hmax : max (w (c 0)) (w (c 1)) = norm_sup w c := (div_eq_one_iff_eq quadratic_form_real_part_nonnegativity.ne').mp kron_delta_eq_one
  have hbe : w (c 0 ^ 8 - c 1 ^ 8) < norm_sup w c ^ 8 := by
    have h := hnb
    rwa [term_ajacic, diff_eighth_powers, div_lt_one₀ (hnk 8)] at h
  have h_norm_lower : w (c 0) = norm_sup w c := by
    by_contra h
    have hlt : w (c 0) < norm_sup w c := lt_of_le_of_ne (hle 0) h
    have h1 : w (c 1) = norm_sup w c := by
      rcases max_choice (w (c 0)) (w (c 1)) with h' | h' <;> rw [h'] at hmax
      · exact absurd hmax h
      · exact hmax
    have z_sub_x_ne_zero : w (c 0 ^ 8 - c 1 ^ 8) = norm_sup w c ^ 8 := by
      rw [Valuation.map_sub_eq_of_lt_right, Valuation.map_pow, h1]
      rw [Valuation.map_pow, Valuation.map_pow, h1]
      exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    exact absurd z_sub_x_ne_zero hbe.ne
  have one_mem_n : w (c 1) = norm_sup w c := by
    by_contra h
    have hlt : w (c 1) < norm_sup w c := lt_of_le_of_ne (hle 1) h
    have z_sub_x_ne_zero : w (c 0 ^ 8 - c 1 ^ 8) = norm_sup w c ^ 8 := by
      rw [Valuation.map_sub_eq_of_lt_left, Valuation.map_pow, h_norm_lower]
      rw [Valuation.map_pow, Valuation.map_pow, h_norm_lower]
      exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    exact absurd z_sub_x_ne_zero hbe.ne
  have intertwining_structured_decomposition_partition_3 : ∀ i j, w (pairwise_wronskian D c i j) ≤ pair_sup D w c * norm_sup w c ^ 2 := by
    intro i j
    rw [pair_sup, div_mul_cancel₀ _ (hnk 2).ne']
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D c q.1 q.2)) (Finset.mem_univ (i, j))
  have hm0 : w (scaled_cross_difference D δ c 0) ≤ pair_sup D w c * norm_sup w c ^ 3 := by
    have h : extended_model D w δ c 0 ≤ pair_sup D w c :=
      (Finset.le_sup (f := extended_model D w δ c) (Finset.mem_univ 0)).trans hjm.le
    rwa [extended_model, div_le_iff₀ (hnk 3)] at h
  have h_two_pow_bound : w 2 ≤ 1 := h2.le
  have h_c_sq_bound : ∀ i, w (c i ^ 4) ≤ norm_sup w c ^ 4 := fun i => by
    rw [Valuation.map_pow]; exact pow_le_pow_left' (hle i) 4
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = max (w (c 0 ^ 4 - c 1 ^ 4)) (w 2 * norm_sup w c ^ 4) := ⟨_, rfl⟩
  have hPQ : w (c 0 ^ 4 - c 1 ^ 4) ≤ Q := hQ ▸ le_max_left _ _
  have q_pow_ten_ge_two : w 2 * norm_sup w c ^ 4 ≤ Q := hQ ▸ le_max_right _ _
  have q_rewrite : Q ≤ norm_sup w c ^ 4 := by
    rw [hQ]
    refine max_le (Valuation.map_sub_le _ (h_c_sq_bound 0) (h_c_sq_bound 1)) ?_
    calc w 2 * norm_sup w c ^ 4 ≤ 1 * norm_sup w c ^ 4 := mul_le_mul_left h_two_pow_bound _
      _ = norm_sup w c ^ 4 := one_mul _
  have h_alg_extension_eq : w (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) -
      c 2 ^ 7 * δ (c 2)) + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2) ≤
      w 2 * (norm_sup w c ^ 4 * norm_sup w c ^ 4) := by
    rw [← pow_add]; exact hrel
  obtain ⟨hH, hX⟩ := valuation_bound_H_and_quadratic w (c 0 ^ 4) (c 1 ^ 4) (c 2 ^ 4) (c 3 ^ 4) _
    (by linear_combination heq) _ _ (h_c_sq_bound 0) (h_c_sq_bound 1) (h_c_sq_bound 2) (h_c_sq_bound 3) h_two_pow_bound hPQ q_pow_ten_ge_two q_rewrite h_alg_extension_eq
  have h_place_height_2 : (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8) =
      ((c 0 ^ 4) ^ 2 - (c 1 ^ 4) ^ 2) * ((c 0 ^ 4) ^ 2 - (c 2 ^ 4) ^ 2) := by ring
  rw [h_place_height_2] at hk
  generalize 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) -
    c 2 ^ 7 * δ (c 2)) = H at hk hH hX
  obtain ⟨T, hT⟩ : ∃ T, T = pair_sup D w c := ⟨_, rfl⟩
  rw [← hT] at intertwining_structured_decomposition_partition_3 hm0
  have hA : w (2 * c 1 ^ 7 * H * scaled_cross_difference D δ c 0) ≤ w 2 * T * Q * norm_sup w c ^ 14 := by
    rw [map_mul, map_mul, map_mul, Valuation.map_pow, one_mem_n]
    calc w 2 * norm_sup w c ^ 7 * w H * w (scaled_cross_difference D δ c 0) ≤
          w 2 * norm_sup w c ^ 7 * (Q * norm_sup w c ^ 4) * (T * norm_sup w c ^ 3) :=
          mul_le_mul' (mul_le_mul_right hH _) hm0
      _ = w 2 * T * Q * norm_sup w c ^ 14 := gamma_power_rearrangement_1 _ _ _ _
  have hB : w (pairwise_wronskian D c 2 3 * (H ^ 2 + ((c 0 ^ 4) ^ 2 - (c 1 ^ 4) ^ 2) *
      ((c 0 ^ 4) ^ 2 - (c 2 ^ 4) ^ 2))) ≤ w 2 * T * Q * norm_sup w c ^ 14 := by
    rw [map_mul]
    calc _ ≤ T * norm_sup w c ^ 2 * (w 2 * (Q * norm_sup w c ^ 4 * norm_sup w c ^ 4 * norm_sup w c ^ 4)) :=
          mul_le_mul' (intertwining_structured_decomposition_partition_3 2 3) hX
      _ = w 2 * T * Q * norm_sup w c ^ 14 := gamma_power_rearrangement_2 _ _ _ _
  have hY : w (c 0 ^ 7 * c 1 ^ 14 * (def_valuation_family_main_theorem_4 D δ c - def_valuation_family_main_theorem_5 D δ ![c 0, c 2, c 1, c 3])) ≤
      T * norm_sup w c ^ 2 * (w 2 * T * Q * norm_sup w c ^ 14) := by
    rw [hk, Valuation.map_neg, map_mul]
    exact mul_le_mul' (intertwining_structured_decomposition_partition_3 2 3) (Valuation.map_add_le _ hA hB)
  rw [map_mul, map_mul, Valuation.map_pow, Valuation.map_pow, h_norm_lower, one_mem_n] at hY
  obtain ⟨x, hx⟩ : ∃ x, x = w (def_valuation_family_main_theorem_4 D δ c - def_valuation_family_main_theorem_5 D δ ![c 0, c 2, c 1, c 3]) := ⟨_, rfl⟩
  rw [← hx] at hY ⊢
  have hfin : norm_sup w c * x * norm_sup w c ^ 4 ≤ w 2 * T * T * Q := by
    refine le_of_mul_le_mul_left ?_ (hnk 16)
    calc norm_sup w c ^ 16 * (norm_sup w c * x * norm_sup w c ^ 4) = norm_sup w c ^ 7 * norm_sup w c ^ 14 * x :=
          gamma_power_rearrangement_3 _ _
      _ ≤ T * norm_sup w c ^ 2 * (w 2 * T * Q * norm_sup w c ^ 14) := hY
      _ = norm_sup w c ^ 16 * (w 2 * T * T * Q) := gamma_power_rearrangement_4 _ _ _ _
  have hsq : (norm_sup w c * x) ^ 2 * norm_sup w c ^ 8 ≤ (w 2 * T * T * Q) ^ 2 := by
    calc (norm_sup w c * x) ^ 2 * norm_sup w c ^ 8 = (norm_sup w c * x * norm_sup w c ^ 4) ^ 2 := by
          rw [mul_pow _ (norm_sup w c ^ 4), ← pow_mul]
      _ ≤ _ := pow_le_pow_left' hfin 2
  refine le_of_mul_le_mul_right (hsq.trans ?_) (hnk 8)
  rw [← hT]
  rcases le_or_gt (w (c 0 ^ 4 - c 1 ^ 4)) (w 2 * norm_sup w c ^ 4) with hc | hc
  · rw [hQ.trans (max_eq_right hc), gamma_square_rearrangement]
    exact mul_le_mul_left (mul_le_mul_right (le_max_right _ _) _) _
  · rw [hQ.trans (max_eq_left hc.le)]
    have c_lt_two_pow : w (2 * c 1 ^ 4) < w (c 0 ^ 4 - c 1 ^ 4) := by
      rw [map_mul, Valuation.map_pow, one_mem_n]; exact hc
    have rank_composition_eq : w (c 0 ^ 8 - c 1 ^ 8) = w (c 0 ^ 4 - c 1 ^ 4) * w (c 0 ^ 4 - c 1 ^ 4) := by
      rw [show c 0 ^ 8 - c 1 ^ 8 = (c 0 ^ 4 - c 1 ^ 4) * ((c 0 ^ 4 - c 1 ^ 4) + 2 * c 1 ^ 4) by
        ring, map_mul, w.map_add_eq_of_lt_left c_lt_two_pow]
    have counting_norm_eq : term_ajacic w c * norm_sup w c ^ 8 = w (c 0 ^ 4 - c 1 ^ 4) * w (c 0 ^ 4 - c 1 ^ 4) := by
      rw [term_ajacic, diff_eighth_powers, div_mul_cancel₀ _ (hnk 8).ne', rank_composition_eq]
    have hP0 : w (c 0 ^ 4 - c 1 ^ 4) ≠ 0 := (lt_of_le_of_lt zero_le hc).ne'
    have hnab_bound : term_ajacic w c ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at counting_norm_eq
      exact mul_ne_zero hP0 hP0 counting_norm_eq.symm
    have h4 : w (4 : F) = w 2 * w 2 := by rw [← map_mul]; norm_num
    have weight_le_count : w 4 ≤ term_ajacic w c := by
      rw [term_ajacic, diff_eighth_powers, le_div_iff₀ (hnk 8), h4, rank_composition_eq, gamma_split_a_squared]
      exact mul_le_mul' hc.le hc.le
    have h_pow_pos : term_hjnnub D w c = T ^ 4 * term_ajacic w c := by
      rw [term_hjnnub, kron_delta_eq_one, ← hT]
      simp only [one_pow, one_mul, mul_one]
      rw [max_eq_left weight_le_count, pow_two, ← mul_assoc, mul_div_cancel_right₀ _ hnab_bound]
    rw [gamma_substitution_identity _ _ _ _ _ counting_norm_eq, ← h_pow_pos]
    exact mul_le_mul_left (mul_le_mul_right (le_max_left _ _) _) _

theorem shift_index_valuation_permutation_invariance_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) : scaled_cross_difference D δ (swap_last_two c) 0 = scaled_cross_difference D δ c 2 := by
  unfold scaled_cross_difference
  congr 1
  simp [three_by_three_determinant_minor, swap_last_two, Matrix.det_fin_three, Fin.succAbove]
  ring

theorem norm_nonzero_when_c0_nonzero {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hb : c 0 ≠ 0) : norm_sup w c ≠ 0 :=
  (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hb))
    (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 0))).ne'

theorem valuation_bound_index2_difference {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (c : Fin 4 → F) (hb : c 0 ≠ 0) :
    S.base_valuation (scaled_cross_difference D (S.δ d) c 2 - scaled_cross_difference D S.δ0 c 2) ≤
      S.base_valuation 8 * max (def_valuation_family_main_theorem_6 D S.base_valuation c) (term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c) * norm_sup S.base_valuation c ^ 3 := by
  have hn := norm_nonzero_when_c0_nonzero S.base_valuation c hb
  have hle : ∀ i, S.base_valuation (c i) ≤ norm_sup S.base_valuation c := fun i =>
    Finset.le_sup (f := fun i => S.base_valuation (c i)) (Finset.mem_univ i)
  have intertwining_structured_decomposition_partition_3 : ∀ i j, S.base_valuation (pairwise_wronskian D c i j) ≤ pair_sup D S.base_valuation c * norm_sup S.base_valuation c ^ 2 := by
    intro i j
    unfold pair_sup; rw [div_mul_cancel₀ _ (pow_ne_zero 2 hn)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.base_valuation (pairwise_wronskian D c q.1 q.2))
      (Finset.mem_univ (i, j))
  have hpn : S.base_valuation (pairwise_wronskian D c 0 1) = def_valuation_family_main_theorem_6 D S.base_valuation c * norm_sup S.base_valuation c ^ 2 := by
    unfold def_valuation_family_main_theorem_6; rw [div_mul_cancel₀ _ (pow_ne_zero 2 hn)]
  have hem : max (S.base_valuation (c 0)) (S.base_valuation (c 1)) = term_qmmesj S.base_valuation c * norm_sup S.base_valuation c := by
    unfold term_qmmesj; rw [div_mul_cancel₀ _ hn]
  have ratio_bilinear_derivation_difference : norm_sup S.base_valuation c ^ 3 = norm_sup S.base_valuation c * norm_sup S.base_valuation c ^ 2 := pow_succ' (norm_sup S.base_valuation c) 2
  have small : ∀ i, i = 0 ∨ i = 1 → ∀ j l, S.base_valuation (c i) * S.base_valuation (pairwise_wronskian D c j l) ≤
      max (def_valuation_family_main_theorem_6 D S.base_valuation c) (term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c) * norm_sup S.base_valuation c ^ 3 := by
    intro i hi j l
    have hc : S.base_valuation (c i) ≤ term_qmmesj S.base_valuation c * norm_sup S.base_valuation c := by
      rw [← hem]
      rcases hi with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    calc S.base_valuation (c i) * S.base_valuation (pairwise_wronskian D c j l)
        ≤ (term_qmmesj S.base_valuation c * norm_sup S.base_valuation c) * (pair_sup D S.base_valuation c * norm_sup S.base_valuation c ^ 2) := mul_le_mul' hc (intertwining_structured_decomposition_partition_3 j l)
      _ = term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c * norm_sup S.base_valuation c ^ 3 := by rw [ratio_bilinear_derivation_difference]; ac_rfl
      _ ≤ _ := mul_le_mul_left (le_max_right _ _) _
  have sigma_tendsto_at_top : S.base_valuation (c 3) * S.base_valuation (pairwise_wronskian D c 0 1) ≤
      max (def_valuation_family_main_theorem_6 D S.base_valuation c) (term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c) * norm_sup S.base_valuation c ^ 3 := by
    calc S.base_valuation (c 3) * S.base_valuation (pairwise_wronskian D c 0 1) ≤ norm_sup S.base_valuation c * (def_valuation_family_main_theorem_6 D S.base_valuation c * norm_sup S.base_valuation c ^ 2) := by
          rw [hpn]; exact mul_le_mul_left (hle 3) _
      _ = def_valuation_family_main_theorem_6 D S.base_valuation c * norm_sup S.base_valuation c ^ 3 := by rw [ratio_bilinear_derivation_difference]; ac_rfl
      _ ≤ _ := mul_le_mul_left (le_max_left _ _) _
  have h := valuation_bound_on_difference S d c 2
  have s0 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have s1 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have s2 : (2 : Fin 4).succAbove 2 = 3 := rfl
  rw [s0, s1, s2] at h
  refine h.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_right
    (max_le (max_le sigma_tendsto_at_top (small 1 (Or.inr rfl) 0 3)) (small 0 (Or.inl rfl) 1 3)) _

theorem valuation_bound_difference_valuation_permutation_invariance_2_2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (c : Fin 4 → F) (E M : Γ) (h0 : S.base_valuation (c 0) = norm_sup S.base_valuation c)
    (hu : S.base_valuation (scaled_cross_difference D (S.δ d) c 0 - scaled_cross_difference D S.δ0 c 0) ≤ S.base_valuation 8 * E * norm_sup S.base_valuation c ^ 3)
    (hm : S.base_valuation (scaled_cross_difference D S.δ0 c 0) = M * norm_sup S.base_valuation c ^ 3) :
    norm_sup S.base_valuation c * S.base_valuation (def_valuation_family_main_theorem_4 D (S.δ d) c - def_valuation_family_main_theorem_4 D S.δ0 c) ≤
      S.base_valuation 8 * E * max (S.base_valuation 8 * E) (S.base_valuation 2 * M) := by
  by_cases hn : norm_sup S.base_valuation c = 0
  · rw [hn, zero_mul]; exact zero_le
  have e : def_valuation_family_main_theorem_4 D (S.δ d) c - def_valuation_family_main_theorem_4 D S.δ0 c =
      (scaled_cross_difference D (S.δ d) c 0 - scaled_cross_difference D S.δ0 c 0) *
        ((scaled_cross_difference D (S.δ d) c 0 - scaled_cross_difference D S.δ0 c 0) + 2 * scaled_cross_difference D S.δ0 c 0) / c 0 ^ 7 := by
    unfold def_valuation_family_main_theorem_4; rw [← difference_of_squares_factorization]; ring
  have hp := valuation_product_bound_valuation_equivalence_properties S.base_valuation _ _ _ _ _ hu hm
  rw [e, map_div₀, map_pow, h0]
  have hpos : (0 : Γ) < norm_sup S.base_valuation c ^ 7 := pow_pos (zero_lt_iff.mpr hn) 7
  calc norm_sup S.base_valuation c * (S.base_valuation ((scaled_cross_difference D (S.δ d) c 0 - scaled_cross_difference D S.δ0 c 0) *
        ((scaled_cross_difference D (S.δ d) c 0 - scaled_cross_difference D S.δ0 c 0) + 2 * scaled_cross_difference D S.δ0 c 0)) / norm_sup S.base_valuation c ^ 7)
      ≤ norm_sup S.base_valuation c * (S.base_valuation 8 * E * max (S.base_valuation 8 * E) (S.base_valuation 2 * M) *
          (norm_sup S.base_valuation c ^ 3 * norm_sup S.base_valuation c ^ 3) / norm_sup S.base_valuation c ^ 7) := by
        refine mul_le_mul_right ?_ _
        exact div_le_div_of_nonneg_right hp (le_of_lt hpos)
    _ = _ := by
        have h_weight_3 : norm_sup S.base_valuation c ^ 7 = norm_sup S.base_valuation c * (norm_sup S.base_valuation c ^ 3 * norm_sup S.base_valuation c ^ 3) := by
          rw [← pow_add, ← pow_succ']
        rw [mul_div_assoc', div_eq_iff (ne_of_gt hpos), h_weight_3]
        ac_rfl

theorem valuation_bound_difference_valuation_permutation_invariance_2_3 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (c : Fin 4 → F) (E : Γ) (h2 : S.base_valuation (c 2) = norm_sup S.base_valuation c)
    (hu : S.base_valuation (scaled_cross_difference D (S.δ d) c 2 - scaled_cross_difference D S.δ0 c 2) ≤ S.base_valuation 8 * E * norm_sup S.base_valuation c ^ 3) :
    norm_sup S.base_valuation c * S.base_valuation (def_valuation_family_main_theorem_5 D (S.δ d) c - def_valuation_family_main_theorem_5 D S.δ0 c) ≤
      S.base_valuation 8 * E * max (S.base_valuation 8 * E) (S.base_valuation 2 * extended_model D S.base_valuation S.δ0 c 2) := by
  by_cases hn : norm_sup S.base_valuation c = 0
  · rw [hn, zero_mul]; exact zero_le
  have e : def_valuation_family_main_theorem_5 D (S.δ d) c - def_valuation_family_main_theorem_5 D S.δ0 c = c 0 ^ 7 *
      ((scaled_cross_difference D (S.δ d) c 2 - scaled_cross_difference D S.δ0 c 2) *
        ((scaled_cross_difference D (S.δ d) c 2 - scaled_cross_difference D S.δ0 c 2) + 2 * scaled_cross_difference D S.δ0 c 2)) / c 2 ^ 14 := by
    unfold def_valuation_family_main_theorem_5; rw [← difference_of_squares_factorization]; ring
  have hm : S.base_valuation (scaled_cross_difference D S.δ0 c 2) = extended_model D S.base_valuation S.δ0 c 2 * norm_sup S.base_valuation c ^ 3 := by
    unfold extended_model; rw [div_mul_cancel₀ _ (pow_ne_zero 3 hn)]
  have hp := valuation_product_bound_valuation_equivalence_properties S.base_valuation _ _ _ _ _ hu hm
  have h0 : S.base_valuation (c 0) ≤ norm_sup S.base_valuation c :=
    Finset.le_sup (f := fun j => S.base_valuation (c j)) (Finset.mem_univ 0)
  rw [e, map_div₀, map_mul, map_pow, map_pow, h2]
  have hpos : (0 : Γ) < norm_sup S.base_valuation c ^ 14 := pow_pos (zero_lt_iff.mpr hn) 14
  calc norm_sup S.base_valuation c * (S.base_valuation (c 0) ^ 7 * S.base_valuation ((scaled_cross_difference D (S.δ d) c 2 - scaled_cross_difference D S.δ0 c 2) *
        ((scaled_cross_difference D (S.δ d) c 2 - scaled_cross_difference D S.δ0 c 2) + 2 * scaled_cross_difference D S.δ0 c 2)) / norm_sup S.base_valuation c ^ 14)
      ≤ norm_sup S.base_valuation c * (norm_sup S.base_valuation c ^ 7 * (S.base_valuation 8 * E *
          max (S.base_valuation 8 * E) (S.base_valuation 2 * extended_model D S.base_valuation S.δ0 c 2) *
          (norm_sup S.base_valuation c ^ 3 * norm_sup S.base_valuation c ^ 3)) / norm_sup S.base_valuation c ^ 14) := by
        refine mul_le_mul_right ?_ _
        exact div_le_div_of_nonneg_right (mul_le_mul' (pow_le_pow_left₀ zero_le h0 7) hp)
          (le_of_lt hpos)
    _ = _ := by
        have monomial_le_g : norm_sup S.base_valuation c ^ 14 =
            norm_sup S.base_valuation c * (norm_sup S.base_valuation c ^ 7 * (norm_sup S.base_valuation c ^ 3 * norm_sup S.base_valuation c ^ 3)) := by
          rw [← pow_add, ← pow_add, ← pow_succ']
        rw [mul_div_assoc', div_eq_iff (ne_of_gt hpos), monomial_le_g]
        ac_rfl

theorem eq_for_k0_or_k2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (c : Fin 4 → F) (hs : sub_equiv_inductive D c) (he : term_qmmesj S.base_valuation c < 1) (x0 : Γ)
    (h1 : S.base_valuation 64 * max (def_valuation_family_main_theorem_6 D S.base_valuation c) (term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c) ^ 2 ≤ x0)
    (h2 : S.base_valuation 16 * max (def_valuation_family_main_theorem_6 D S.base_valuation c) (term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c) * extended_model D S.base_valuation S.δ0 c 2 ≤ x0)
    (k : Fin 4) (hk : k = 0 ∨ k = 2) :
    log_cubed_bound (max (Le_one_valuation_le_one D (S.w d) (S.δ d) (four_permutations k c)) x0) =
      log_cubed_bound (max (Le_one_valuation_le_one D S.base_valuation S.δ0 (four_permutations k c)) x0) := by
  have hb := hs.ne 0
  have hn := norm_nonzero_when_c0_nonzero S.base_valuation c hb
  obtain ⟨relative_measure_of_cell_submodule, l1⟩ := small_valuation_implies_strict_max S.base_valuation c hb he
  obtain ⟨e2, ratio_bilinear_derivation_difference⟩ := max_valuation_exactly_two_indices S.base_valuation c hs.eq 2 3 (by decide) fun m h2 h3 => by
    fin_cases m
    · exact relative_measure_of_cell_submodule
    · exact l1
    · exact absurd rfl h2
    · exact absurd rfl h3
  have hu := valuation_bound_index2_difference S d c hb
  have t := derivation_valuation_max_equivalence_shifted S d c hs.eq hb he
  set E := max (def_valuation_family_main_theorem_6 D S.base_valuation c) (term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c) with hE
  have hfin : S.base_valuation 8 * E * max (S.base_valuation 8 * E) (S.base_valuation 2 * extended_model D S.base_valuation S.δ0 c 2) ≤ x0 := by
    have h_size_bound : S.base_valuation 64 = S.base_valuation 8 * S.base_valuation 8 := by rw [← map_mul]; norm_num
    have pow_k_eq_16 : S.base_valuation 16 = S.base_valuation 8 * S.base_valuation 2 := by rw [← map_mul]; norm_num
    rcases le_total (S.base_valuation 8 * E) (S.base_valuation 2 * extended_model D S.base_valuation S.δ0 c 2) with m | m
    · rw [max_eq_right m]; refine le_trans (le_of_eq ?_) h2; rw [pow_k_eq_16]; ac_rfl
    · rw [max_eq_left m]; refine le_trans (le_of_eq ?_) h1; rw [h_size_bound, pow_two]; ac_rfl
  rcases hk with rfl | rfl
  · have drop_first_var_aeval : four_permutations 0 c = c := rfl
    have t0 := t 0 0
    have t2 := t 0 2
    rw [drop_first_var_aeval] at t0 t2 ⊢
    refine dir_valuation_max_eq_case_analysis S d c x0 t0 t2 (fun h => absurd h relative_measure_of_cell_submodule.ne)
      (fun _ => (valuation_bound_difference_valuation_permutation_invariance_2_3 S d c E e2 hu).trans hfin) (fun _ h => absurd e2 h)
  · have product_le_c_m_sq_one_le_cm : four_permutations 2 c = swap_last_two c := rfl
    have t0 := t 2 0
    have t2 := t 2 2
    rw [product_le_c_m_sq_one_le_cm] at t0 t2 ⊢
    have nb : norm_sup S.base_valuation (swap_last_two c) = norm_sup S.base_valuation c := valuation_max_invariant_under_cyclic_shift S.base_valuation c 2
    have k_nonneg : S.base_valuation (swap_last_two c 0) = norm_sup S.base_valuation (swap_last_two c) := by rw [nb]; exact e2
    have hu' : S.base_valuation (scaled_cross_difference D (S.δ d) (swap_last_two c) 0 - scaled_cross_difference D S.δ0 (swap_last_two c) 0) ≤
        S.base_valuation 8 * E * norm_sup S.base_valuation (swap_last_two c) ^ 3 := by
      rw [shift_index_valuation_permutation_invariance_2, shift_index_valuation_permutation_invariance_2, nb]; exact hu
    have hm' : S.base_valuation (scaled_cross_difference D S.δ0 (swap_last_two c) 0) =
        extended_model D S.base_valuation S.δ0 c 2 * norm_sup S.base_valuation (swap_last_two c) ^ 3 := by
      rw [shift_index_valuation_permutation_invariance_2, nb]; unfold extended_model; rw [div_mul_cancel₀ _ (pow_ne_zero 3 hn)]
    refine dir_valuation_max_eq_case_analysis S d (swap_last_two c) x0 t0 t2
      (fun _ => (valuation_bound_difference_valuation_permutation_invariance_2_2 S d (swap_last_two c) E _ k_nonneg hu' hm').trans hfin)
      (fun h => absurd (h.trans nb) relative_measure_of_cell_submodule.ne) (fun h _ => absurd k_nonneg h)

theorem cube_eq_mul_square (n : Γ) : n ^ 3 = n * n ^ 2 := by rw [← pow_succ']

theorem product_bound_cubic_valuation_permutation_invariance_2 {x y A B X n : Γ} (hx : x ≤ A * n) (hy : y ≤ B * n ^ 2)
    (h : A * B ≤ X) : x * y ≤ X * n ^ 3 :=
  calc x * y ≤ A * n * (B * n ^ 2) := mul_le_mul' hx hy
    _ = A * B * n ^ 3 := by rw [cube_eq_mul_square]; ac_rfl
    _ ≤ X * n ^ 3 := mul_le_mul' h le_rfl

theorem strict_mono_square {a b : Γ} (h : a < b) : a * a < b * b :=
  lt_of_le_of_lt (mul_le_mul' le_rfl h.le)
    (mul_lt_mul_of_pos_right h (lt_of_le_of_lt zero_le h))

theorem E_lt_M_from_bounds {a E M x0 : Γ} (h3 : a * a * E ^ 4 ≤ x0 ^ 2) (h : x0 < a * E * M) :
    E < M := by
  by_contra hc
  push Not at hc
  have h' : x0 < a * E * E := h.trans_le (mul_le_mul' le_rfl hc)
  have hx := pow_lt_pow_left₀ h' zero_le two_ne_zero
  have e : (a * E * E) ^ 2 = a * a * E ^ 4 := by
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  rw [e] at hx
  exact lt_irrefl _ (h3.trans_lt hx)

theorem B_E_lt_mu_M_sq {a E M x0 mu r B : Γ} (h_mu_bound_2 : mu ≤ r)
    (h4 : a * a * r * B * E ^ 3 ≤ x0 ^ 2) (h : x0 < mu * (a * E * M)) : B * E < mu * M ^ 2 := by
  by_contra hc
  push Not at hc
  have hx := pow_lt_pow_left₀ h zero_le two_ne_zero
  have e : (mu * (a * E * M)) ^ 2 = a * a * E * E * mu * (mu * M ^ 2) := by
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have le : a * a * E * E * mu * (mu * M ^ 2) ≤ a * a * r * B * E ^ 3 :=
    calc a * a * E * E * mu * (mu * M ^ 2) ≤ a * a * E * E * mu * (B * E) :=
          mul_le_mul' le_rfl hc
      _ ≤ a * a * E * E * r * (B * E) := mul_le_mul' (mul_le_mul' le_rfl h_mu_bound_2) le_rfl
      _ = a * a * r * B * E ^ 3 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  rw [e] at hx
  exact lt_irrefl _ ((hx.trans_le le).trans_le h4)

theorem valuation_dichotomy_q_u_m_t {F : Type} [Field F] (v : Valuation F Γ) (h2 : v 2 ≤ 1)
    (q u m O t : F) (n E mu M x0 : Γ) (j : ℕ) (hn : n ≠ 0) (hq : v q = mu * n ^ j)
    (ht : v t = n ^ (j + 7)) (h_mu_bound_2 : mu ≤ 1) (hu : v u ≤ v 8 * E * n ^ 3)
    (hm : v m = M * n ^ 3) (h1 : v 64 * E ^ 2 ≤ x0)
    (hO : x0 < mu * (v 16 * E * M) → v O < v q * v m ^ 2) :
    n * v (q * (u * (u + 2 * m)) / t) ≤ x0 ∨
      v (q * (u * (u + 2 * m)) / t) < v ((q * m ^ 2 + O) / t) := by
  have hn3 : (0 : Γ) < n ^ 3 := pow_pos (zero_lt_iff.mpr hn) 3
  have htp : (0 : Γ) < v t := by rw [ht]; exact pow_pos (zero_lt_iff.mpr hn) _
  have h_v64_eq_v8_sq : v 64 = v 8 * v 8 := by rw [← map_mul]; norm_num
  have h_smul_four_a : v 16 = v 8 * v 2 := by rw [← map_mul]; norm_num
  have opaque_ten_hypothesis_implication_chain : v 8 = v 2 * v 4 := by rw [← map_mul]; norm_num
  by_cases hA : mu * (v 16 * E * M) ≤ x0
  · left
    have hp := valuation_product_bound_valuation_equivalence_properties v u m (v 8 * E) M n hu hm
    have hmax : mu * (v 8 * E * max (v 8 * E) (v 2 * M)) ≤ x0 := by
      rcases le_total (v 8 * E) (v 2 * M) with hl | hl
      · rw [max_eq_right hl]
        calc mu * (v 8 * E * (v 2 * M)) = mu * (v 16 * E * M) := by rw [h_smul_four_a]; ac_rfl
          _ ≤ x0 := hA
      · rw [max_eq_left hl]
        calc mu * (v 8 * E * (v 8 * E)) ≤ v 8 * E * (v 8 * E) :=
              mul_le_of_le_one_left zero_le h_mu_bound_2
          _ = v 64 * E ^ 2 := by rw [h_v64_eq_v8_sq, pow_two]; ac_rfl
          _ ≤ x0 := h1
    refine le_trans ?_ hmax
    rw [map_div₀, map_mul, hq, ht]
    have h_weight_3 : n ^ (j + 7) = n ^ j * (n * (n ^ 3 * n ^ 3)) := by
      rw [pow_add]; congr 1; rw [← pow_add, ← pow_succ']
    calc n * (mu * n ^ j * v (u * (u + 2 * m)) / n ^ (j + 7))
        ≤ n * (mu * n ^ j * (v 8 * E * max (v 8 * E) (v 2 * M) * (n ^ 3 * n ^ 3)) /
            n ^ (j + 7)) :=
          mul_le_mul' le_rfl ((div_le_div_iff_of_pos_right (ht ▸ htp)).mpr
            (mul_le_mul' le_rfl hp))
      _ = mu * (v 8 * E * max (v 8 * E) (v 2 * M)) := by
          rw [mul_div_assoc', div_eq_iff (ne_of_gt (ht ▸ htp)), h_weight_3]
          ac_rfl
  · right
    push Not at hA
    have h_comap_bound := hO hA
    have zero_character_bounded_denominator : v q ≠ 0 := fun e => by
      rw [e, zero_mul] at h_comap_bound
      exact absurd h_comap_bound (not_lt_of_ge zero_le)
    have v4_times_e_lt_m : v 4 * E < M := by
      have mu_eq_one : mu * (v 16 * E * M) ≤ v 16 * E * M := mul_le_of_le_one_left zero_le h_mu_bound_2
      have : v 16 * E * (v 4 * E) < v 16 * E * M := by
        calc v 16 * E * (v 4 * E) = v 64 * E ^ 2 := by
              rw [show v 64 = v 16 * v 4 by rw [← map_mul]; norm_num, pow_two]; ac_rfl
          _ ≤ x0 := h1
          _ < v 16 * E * M := hA.trans_le mu_eq_one
      exact lt_of_mul_lt_mul_left' this
    have hum : v u < v m := by
      calc v u ≤ v 8 * E * n ^ 3 := hu
        _ ≤ v 4 * E * n ^ 3 := by
            rw [opaque_ten_hypothesis_implication_chain, mul_assoc (v 2)]
            exact mul_le_mul' (mul_le_of_le_one_left zero_le h2) le_rfl
        _ < M * n ^ 3 := mul_lt_mul_of_pos_right v4_times_e_lt_m hn3
        _ = v m := hm.symm
    have hmp : (0 : Γ) < v m := lt_of_le_of_lt zero_le hum
    have module_hom : v (u + 2 * m) ≤ v m := by
      refine (v.map_add _ _).trans (max_le hum.le ?_)
      rw [map_mul]; exact mul_le_of_le_one_left zero_le h2
    have mem_o_iff_le_one : v O < v (q * m ^ 2) := by rw [map_mul, map_pow]; exact h_comap_bound
    have hlt : v (q * (u * (u + 2 * m))) < v (q * m ^ 2 + O) := by
      rw [v.map_add_eq_of_lt_left mem_o_iff_le_one, map_mul, map_mul, map_mul, map_pow, pow_two]
      refine mul_lt_mul_of_pos_left ?_ (zero_lt_iff.mpr zero_character_bounded_denominator)
      exact lt_of_le_of_lt (mul_le_mul' le_rfl module_hom) (mul_lt_mul_of_pos_right hum hmp)
    rw [map_div₀, map_div₀]
    exact (div_lt_div_iff_of_pos_right htp).mpr hlt

theorem eq_from_disjunction {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (c : Fin 4 → F) (x0 : Γ) (phi_is_nonzero_2 phi_is_nonzero : F)
    (h : norm_sup S.base_valuation c * S.base_valuation (phi_is_nonzero_2 - phi_is_nonzero) ≤ x0 ∨ S.base_valuation (phi_is_nonzero_2 - phi_is_nonzero) < S.base_valuation phi_is_nonzero) :
    log_cubed_bound (max (norm_sup (S.w d) c * S.w d phi_is_nonzero_2) x0) = log_cubed_bound (max (norm_sup S.base_valuation c * S.base_valuation phi_is_nonzero) x0) := by
  rcases h with h | h
  · exact dir_valuation_max_eq_bound S d c x0 _ _ h
  · rw [valuation_max_eq_of_equiv ((equiv_2 (derivation_w_equiv S d) c).mul (derivation_w_equiv S d phi_is_nonzero_2)),
      Valuation.map_eq_of_sub_lt S.base_valuation h]

theorem coefficient_valuation_ordering {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (c : Fin 4 → F) (hs : sub_equiv_inductive D c) (he : term_qmmesj w c < 1) :
    w (c 0) < norm_sup w c ∧ w (c 1) < norm_sup w c ∧ w (c 2) = norm_sup w c ∧ w (c 3) = norm_sup w c := by
  obtain ⟨relative_measure_of_cell_submodule, l1⟩ := small_valuation_implies_strict_max w c (hs.ne 0) he
  obtain ⟨e2, ratio_bilinear_derivation_difference⟩ := max_valuation_exactly_two_indices w c hs.eq 2 3 (by decide) fun m h2 h3 => by
    fin_cases m
    · exact relative_measure_of_cell_submodule
    · exact l1
    · exact absurd rfl h2
    · exact absurd rfl h3
  exact ⟨relative_measure_of_cell_submodule, l1, e2, ratio_bilinear_derivation_difference⟩

theorem valuation_bounds_all_coefficients {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (hn : norm_sup w c ≠ 0) :
    (∀ i, w (c i) ≤ 1 * norm_sup w c) ∧ w (c 0) ≤ term_qmmesj w c * norm_sup w c ∧ w (c 1) ≤ term_qmmesj w c * norm_sup w c ∧
    (∀ i j, w (pairwise_wronskian D c i j) ≤ pair_sup D w c * norm_sup w c ^ 2) ∧
    w (pairwise_wronskian D c 1 0) ≤ def_valuation_family_main_theorem_6 D w c * norm_sup w c ^ 2 := by
  have hm : max (w (c 0)) (w (c 1)) = term_qmmesj w c * norm_sup w c := by
    unfold term_qmmesj; rw [div_mul_cancel₀ _ hn]
  refine ⟨fun i => ?_, (le_max_left _ _).trans hm.le, (le_max_right _ _).trans hm.le,
    fun i j => ?_, ?_⟩
  · rw [one_mul]; exact Finset.le_sup (f := fun j => w (c j)) (Finset.mem_univ i)
  · unfold pair_sup; rw [div_mul_cancel₀ _ (pow_ne_zero 2 hn)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D c q.1 q.2))
      (Finset.mem_univ (i, j))
  · have e : pairwise_wronskian D c 1 0 = -pairwise_wronskian D c 0 1 := by unfold pairwise_wronskian; ring
    unfold def_valuation_family_main_theorem_6; rw [div_mul_cancel₀ _ (pow_ne_zero 2 hn), e, Valuation.map_neg]

theorem dichotomy_index1 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (c : Fin 4 → F) (hs : sub_equiv_inductive D c) (he : term_qmmesj S.base_valuation c < 1) (x0 : Γ)
    (h2 : S.base_valuation 2 < 1)
    (h1 : S.base_valuation 64 * max (def_valuation_family_main_theorem_6 D S.base_valuation c) (term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c) ^ 2 ≤ x0)
    (h4 : S.base_valuation 256 * term_qmmesj S.base_valuation c ^ 7 * pair_sup D S.base_valuation c *
      max (def_valuation_family_main_theorem_6 D S.base_valuation c) (term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c) ^ 3 ≤ x0 ^ 2) :
    norm_sup S.base_valuation (four_permutations 1 c) * S.base_valuation (def_valuation_family_main_theorem_5 D (S.δ d) (four_permutations 1 c) - def_valuation_family_main_theorem_5 D S.δ0 (four_permutations 1 c)) ≤ x0 ∨
      S.base_valuation (def_valuation_family_main_theorem_5 D (S.δ d) (four_permutations 1 c) - def_valuation_family_main_theorem_5 D S.δ0 (four_permutations 1 c)) <
        S.base_valuation (def_valuation_family_main_theorem_5 D S.δ0 (four_permutations 1 c)) := by
  obtain ⟨relative_measure_of_cell_submodule, -, -, ratio_bilinear_derivation_difference⟩ := coefficient_valuation_ordering S.base_valuation c hs he
  have hn : norm_sup S.base_valuation c ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le relative_measure_of_cell_submodule)
  obtain ⟨span_2, index_three, g23_has_valuation_one, bp, valuation_coeff_bound⟩ := valuation_bounds_all_coefficients D S.base_valuation c hn
  rw [valuation_max_invariant_under_cyclic_shift]
  obtain ⟨b, hb⟩ : ∃ b, b = four_permutations 1 c := ⟨_, rfl⟩
  rw [← hb]
  have drop_first_var_aeval : b 0 = c 1 := by rw [hb]; rfl
  have product_le_c_m_sq_both_le_m : b 1 = c 0 := by rw [hb]; rfl
  have product_le_c_m_sq_one_le_cm : b 2 = c 3 := by rw [hb]; rfl
  have product_le_c_m_sq_one_le_cm_sym : b 3 = c 2 := by rw [hb]; rfl
  have p_inverse_properties : pairwise_wronskian D b 0 1 = pairwise_wronskian D c 1 0 := by rw [hb]; rfl
  have linear_relation : pairwise_wronskian D b 0 3 = pairwise_wronskian D c 1 2 := by rw [hb]; rfl
  have h_pp_nonneg : pairwise_wronskian D b 1 3 = pairwise_wronskian D c 0 2 := by rw [hb]; rfl
  set n := norm_sup S.base_valuation c with hnd
  set E := max (def_valuation_family_main_theorem_6 D S.base_valuation c) (term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c) with hE
  have T1 : S.base_valuation (c 2) * S.base_valuation (pairwise_wronskian D c 1 0) ≤ E * n ^ 3 :=
    product_bound_cubic_valuation_permutation_invariance_2 (span_2 2) valuation_coeff_bound (by rw [one_mul]; exact le_max_left _ _)
  have iterated_tower_bounds : S.base_valuation (c 0) * S.base_valuation (pairwise_wronskian D c 1 2) ≤ E * n ^ 3 :=
    product_bound_cubic_valuation_permutation_invariance_2 index_three (bp 1 2) (le_max_right _ _)
  have approximation_hypotheses_valuation_definitions : S.base_valuation (c 1) * S.base_valuation (pairwise_wronskian D c 0 2) ≤ E * n ^ 3 :=
    product_bound_cubic_valuation_permutation_invariance_2 g23_has_valuation_one (bp 0 2) (le_max_right _ _)
  have hdm := valuation_bound_on_difference S d b 2
  have s0 : (2 : Fin 4).succAbove 0 = 0 := by decide
  have s1 : (2 : Fin 4).succAbove 1 = 1 := by decide
  have s2 : (2 : Fin 4).succAbove 2 = 3 := by decide
  rw [s0, s1, s2, product_le_c_m_sq_one_le_cm_sym, p_inverse_properties, product_le_c_m_sq_both_le_m, linear_relation, drop_first_var_aeval, h_pp_nonneg] at hdm
  have hu : S.base_valuation (scaled_cross_difference D (S.δ d) b 2 - scaled_cross_difference D S.δ0 b 2) ≤ S.base_valuation 8 * E * n ^ 3 := by
    rw [mul_assoc]
    exact hdm.trans (mul_le_mul' le_rfl (max_le (max_le T1 iterated_tower_bounds) approximation_hypotheses_valuation_definitions))
  have h_valuation_diff : def_valuation_family_main_theorem_5 D (S.δ d) b - def_valuation_family_main_theorem_5 D S.δ0 b = b 0 ^ 7 *
      ((scaled_cross_difference D (S.δ d) b 2 - scaled_cross_difference D S.δ0 b 2) *
        ((scaled_cross_difference D (S.δ d) b 2 - scaled_cross_difference D S.δ0 b 2) + 2 * scaled_cross_difference D S.δ0 b 2)) / b 2 ^ 14 := by
    unfold def_valuation_family_main_theorem_5; ring
  have injectivity_outside_I : def_valuation_family_main_theorem_5 D S.δ0 b = (b 0 ^ 7 * scaled_cross_difference D S.δ0 b 2 ^ 2 +
      pairwise_wronskian D b 1 3 * (b 2 ^ 8 * b 3 * pairwise_wronskian D b 0 1 + diff_eighth_powers b * b 0 * pairwise_wronskian D b 1 3)) / b 2 ^ 14 := rfl
  rw [h_valuation_diff, injectivity_outside_I]
  have hn3 : (0 : Γ) < n ^ 3 := pow_pos (zero_lt_iff.mpr hn) 3
  have kron_delta_eq_one : term_qmmesj S.base_valuation c ≤ 1 := he.le
  have delta_ratio_pow_bound : (S.base_valuation (c 1) / n) ^ 7 ≤ term_qmmesj S.base_valuation c ^ 7 :=
    pow_le_pow_left₀ zero_le ((div_le_iff₀ (zero_lt_iff.mpr hn)).mpr g23_has_valuation_one) 7
  have hq : S.base_valuation (b 0 ^ 7) = (S.base_valuation (c 1) / n) ^ 7 * n ^ 7 := by
    rw [map_pow, drop_first_var_aeval, div_pow, div_mul_cancel₀ _ (pow_ne_zero 7 hn)]
  have ht : S.base_valuation (b 2 ^ 14) = n ^ (7 + 7) := by
    show _ = n ^ 14
    rw [map_pow, product_le_c_m_sq_one_le_cm, ratio_bilinear_derivation_difference]
  have hm : S.base_valuation (scaled_cross_difference D S.δ0 b 2) = S.base_valuation (scaled_cross_difference D S.δ0 b 2) / n ^ 3 * n ^ 3 :=
    (div_mul_cancel₀ _ (pow_ne_zero 3 hn)).symm
  refine valuation_dichotomy_q_u_m_t S.base_valuation h2.le _ _ _ _ _ n E _ _ x0 7 hn hq ht
    (delta_ratio_pow_bound.trans (pow_le_one₀ zero_le kron_delta_eq_one)) hu hm h1 fun hx => ?_
  have kronecker_delta_mul : S.base_valuation 16 * S.base_valuation 16 = S.base_valuation 256 := by rw [← map_mul]; norm_num
  have h_a4_ne_zero : S.base_valuation 16 * S.base_valuation 16 * term_qmmesj S.base_valuation c ^ 7 * pair_sup D S.base_valuation c * E ^ 3 ≤ x0 ^ 2 := by
    rw [kronecker_delta_mul]; exact h4
  have hlt := B_E_lt_mu_M_sq delta_ratio_pow_bound h_a4_ne_zero hx
  have hbe : S.base_valuation (diff_eighth_powers b) ≤ n ^ 8 := by
    unfold diff_eighth_powers
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · rw [map_pow, drop_first_var_aeval]; exact pow_le_pow_left₀ zero_le ((span_2 _).trans (one_mul n).le) 8
    · rw [map_pow, product_le_c_m_sq_both_le_m]; exact pow_le_pow_left₀ zero_le ((span_2 _).trans (one_mul n).le) 8
  have hsum : S.base_valuation (b 2 ^ 8 * b 3 * pairwise_wronskian D b 0 1 + diff_eighth_powers b * b 0 * pairwise_wronskian D b 1 3) ≤
      n ^ 8 * (E * n ^ 3) := by
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul, map_mul, map_pow, product_le_c_m_sq_one_le_cm, ratio_bilinear_derivation_difference, product_le_c_m_sq_one_le_cm_sym, p_inverse_properties, mul_assoc]
      exact mul_le_mul' le_rfl T1
    · rw [map_mul, map_mul, drop_first_var_aeval, h_pp_nonneg, mul_assoc]
      exact mul_le_mul' hbe approximation_hypotheses_valuation_definitions
  have hP : S.base_valuation (pairwise_wronskian D b 1 3 * (b 2 ^ 8 * b 3 * pairwise_wronskian D b 0 1 + diff_eighth_powers b * b 0 * pairwise_wronskian D b 1 3)) ≤
      pair_sup D S.base_valuation c * E * n ^ 13 := by
    rw [map_mul]
    calc S.base_valuation (pairwise_wronskian D b 1 3) * S.base_valuation (b 2 ^ 8 * b 3 * pairwise_wronskian D b 0 1 + diff_eighth_powers b * b 0 * pairwise_wronskian D b 1 3)
        ≤ pair_sup D S.base_valuation c * n ^ 2 * (n ^ 8 * (E * n ^ 3)) :=
          mul_le_mul' (by rw [h_pp_nonneg]; exact bp 0 2) hsum
      _ = pair_sup D S.base_valuation c * E * n ^ 13 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  refine lt_of_le_of_lt hP ?_
  have e : S.base_valuation (b 0 ^ 7) * S.base_valuation (scaled_cross_difference D S.δ0 b 2) ^ 2 =
      (S.base_valuation (c 1) / n) ^ 7 * (S.base_valuation (scaled_cross_difference D S.δ0 b 2) / n ^ 3) ^ 2 * n ^ 13 := by
    rw [hq]
    conv_lhs => rw [hm]
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  rw [e]
  exact mul_lt_mul_of_pos_right hlt (pow_pos (zero_lt_iff.mpr hn) 13)

theorem derivation_shift_bound_or_valuation_drop {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (c : Fin 4 → F) (hs : sub_equiv_inductive D c)
    (he : term_qmmesj S.base_valuation c < 1) (x0 : Γ) (h2 : S.base_valuation 2 < 1)
    (h1 : S.base_valuation 64 * max (def_valuation_family_main_theorem_6 D S.base_valuation c) (term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c) ^ 2 ≤ x0)
    (h3 : S.base_valuation 256 * max (def_valuation_family_main_theorem_6 D S.base_valuation c) (term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c) ^ 4 ≤ x0 ^ 2) :
    norm_sup S.base_valuation (four_permutations 3 c) * S.base_valuation (def_valuation_family_main_theorem_4 D (S.δ d) (four_permutations 3 c) - def_valuation_family_main_theorem_4 D S.δ0 (four_permutations 3 c)) ≤ x0 ∨
      S.base_valuation (def_valuation_family_main_theorem_4 D (S.δ d) (four_permutations 3 c) - def_valuation_family_main_theorem_4 D S.δ0 (four_permutations 3 c)) <
        S.base_valuation (def_valuation_family_main_theorem_4 D S.δ0 (four_permutations 3 c)) := by
  obtain ⟨relative_measure_of_cell_submodule, -, -, ratio_bilinear_derivation_difference⟩ := coefficient_valuation_ordering S.base_valuation c hs he
  have hn : norm_sup S.base_valuation c ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le relative_measure_of_cell_submodule)
  obtain ⟨span_2, index_three, g23_has_valuation_one, bp, valuation_coeff_bound⟩ := valuation_bounds_all_coefficients D S.base_valuation c hn
  rw [valuation_max_invariant_under_cyclic_shift]
  obtain ⟨b, hb⟩ : ∃ b, b = four_permutations 3 c := ⟨_, rfl⟩
  rw [← hb]
  have drop_first_var_aeval : b 0 = c 3 := by rw [hb]; rfl
  have product_le_c_m_sq_both_le_m : b 1 = c 2 := by rw [hb]; rfl
  have product_le_c_m_sq_one_le_cm : b 2 = c 1 := by rw [hb]; rfl
  have product_le_c_m_sq_one_le_cm_sym : b 3 = c 0 := by rw [hb]; rfl
  have intersection_preserves_invariants : pairwise_wronskian D b 1 2 = pairwise_wronskian D c 2 1 := by rw [hb]; rfl
  have h_pp_nonneg : pairwise_wronskian D b 1 3 = pairwise_wronskian D c 2 0 := by rw [hb]; rfl
  have h_pp_eq_e2 : pairwise_wronskian D b 2 3 = pairwise_wronskian D c 1 0 := by rw [hb]; rfl
  set n := norm_sup S.base_valuation c with hnd
  set E := max (def_valuation_family_main_theorem_6 D S.base_valuation c) (term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c) with hE
  have T1 : S.base_valuation (c 2) * S.base_valuation (pairwise_wronskian D c 1 0) ≤ E * n ^ 3 :=
    product_bound_cubic_valuation_permutation_invariance_2 (span_2 2) valuation_coeff_bound (by rw [one_mul]; exact le_max_left _ _)
  have iterated_tower_bounds : S.base_valuation (c 0) * S.base_valuation (pairwise_wronskian D c 2 1) ≤ E * n ^ 3 :=
    product_bound_cubic_valuation_permutation_invariance_2 index_three (bp 2 1) (le_max_right _ _)
  have approximation_hypotheses_valuation_definitions : S.base_valuation (c 1) * S.base_valuation (pairwise_wronskian D c 2 0) ≤ E * n ^ 3 :=
    product_bound_cubic_valuation_permutation_invariance_2 g23_has_valuation_one (bp 2 0) (le_max_right _ _)
  have hdm := valuation_bound_on_difference S d b 0
  have s0 : (0 : Fin 4).succAbove 0 = 1 := by decide
  have s1 : (0 : Fin 4).succAbove 1 = 2 := by decide
  have s2 : (0 : Fin 4).succAbove 2 = 3 := by decide
  rw [s0, s1, s2, product_le_c_m_sq_one_le_cm_sym, intersection_preserves_invariants, product_le_c_m_sq_one_le_cm, h_pp_nonneg, product_le_c_m_sq_both_le_m, h_pp_eq_e2] at hdm
  have hu : S.base_valuation (scaled_cross_difference D (S.δ d) b 0 - scaled_cross_difference D S.δ0 b 0) ≤ S.base_valuation 8 * E * n ^ 3 := by
    rw [mul_assoc]
    exact hdm.trans (mul_le_mul' le_rfl (max_le (max_le iterated_tower_bounds approximation_hypotheses_valuation_definitions) T1))
  have h_valuation_diff : def_valuation_family_main_theorem_4 D (S.δ d) b - def_valuation_family_main_theorem_4 D S.δ0 b = 1 *
      ((scaled_cross_difference D (S.δ d) b 0 - scaled_cross_difference D S.δ0 b 0) *
        ((scaled_cross_difference D (S.δ d) b 0 - scaled_cross_difference D S.δ0 b 0) + 2 * scaled_cross_difference D S.δ0 b 0)) / b 0 ^ 7 := by
    unfold def_valuation_family_main_theorem_4; ring
  have injectivity_outside_I : def_valuation_family_main_theorem_4 D S.δ0 b = (1 * scaled_cross_difference D S.δ0 b 0 ^ 2 +
      b 1 * b 2 * pairwise_wronskian D b 1 3 * pairwise_wronskian D b 2 3) / b 0 ^ 7 := by
    unfold def_valuation_family_main_theorem_4; ring
  rw [h_valuation_diff, injectivity_outside_I]
  have hn3 : (0 : Γ) < n ^ 3 := pow_pos (zero_lt_iff.mpr hn) 3
  have hq : S.base_valuation (1 : F) = 1 * n ^ 0 := by rw [map_one, pow_zero, one_mul]
  have ht : S.base_valuation (b 0 ^ 7) = n ^ (0 + 7) := by
    show _ = n ^ 7
    rw [map_pow, drop_first_var_aeval, ratio_bilinear_derivation_difference]
  have hm : S.base_valuation (scaled_cross_difference D S.δ0 b 0) = S.base_valuation (scaled_cross_difference D S.δ0 b 0) / n ^ 3 * n ^ 3 :=
    (div_mul_cancel₀ _ (pow_ne_zero 3 hn)).symm
  refine valuation_dichotomy_q_u_m_t S.base_valuation h2.le _ _ _ _ _ n E 1 _ x0 0 hn hq ht le_rfl hu hm h1
    fun hx => ?_
  have kronecker_delta_mul : S.base_valuation 16 * S.base_valuation 16 = S.base_valuation 256 := by rw [← map_mul]; norm_num
  have h_g3_fixed : S.base_valuation 16 * S.base_valuation 16 * E ^ 4 ≤ x0 ^ 2 := by rw [kronecker_delta_mul]; exact h3
  have h_e_le_m := E_lt_M_from_bounds h_g3_fixed (by rwa [one_mul] at hx)
  have h_sym : E * n ^ 3 < S.base_valuation (scaled_cross_difference D S.δ0 b 0) / n ^ 3 * n ^ 3 :=
    mul_lt_mul_of_pos_right h_e_le_m hn3
  rw [← hm] at h_sym
  rw [map_one, one_mul, pow_two, map_mul, map_mul, map_mul, product_le_c_m_sq_both_le_m, product_le_c_m_sq_one_le_cm, h_pp_nonneg, h_pp_eq_e2]
  calc S.base_valuation (c 2) * S.base_valuation (c 1) * S.base_valuation (pairwise_wronskian D c 2 0) * S.base_valuation (pairwise_wronskian D c 1 0)
      = (S.base_valuation (c 2) * S.base_valuation (pairwise_wronskian D c 1 0)) * (S.base_valuation (c 1) * S.base_valuation (pairwise_wronskian D c 2 0)) := by ac_rfl
    _ ≤ (E * n ^ 3) * (E * n ^ 3) := mul_le_mul' T1 approximation_hypotheses_valuation_definitions
    _ < S.base_valuation (scaled_cross_difference D S.δ0 b 0) * S.base_valuation (scaled_cross_difference D S.δ0 b 0) := strict_mono_square h_sym

theorem valuation_rounding_equality_shifted {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (c : Fin 4 → F) (hs : sub_equiv_inductive D c) (he : term_qmmesj S.base_valuation c < 1) (x0 : Γ)
    (h1 : S.base_valuation 64 * max (def_valuation_family_main_theorem_6 D S.base_valuation c) (term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c) ^ 2 ≤ x0)
    (h3 : S.base_valuation 256 * max (def_valuation_family_main_theorem_6 D S.base_valuation c) (term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c) ^ 4 ≤ x0 ^ 2)
    (h4 : S.base_valuation 256 * term_qmmesj S.base_valuation c ^ 7 * pair_sup D S.base_valuation c *
      max (def_valuation_family_main_theorem_6 D S.base_valuation c) (term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c) ^ 3 ≤ x0 ^ 2)
    (k : Fin 4) (hk : k = 1 ∨ k = 3) :
    log_cubed_bound (max (Le_one_valuation_le_one D (S.w d) (S.δ d) (four_permutations k c)) x0) =
      log_cubed_bound (max (Le_one_valuation_le_one D S.base_valuation S.δ0 (four_permutations k c)) x0) := by
  have h2 : S.base_valuation 2 < 1 := by
    have := S.small
    rwa [Nat.cast_ofNat] at this
  obtain ⟨-, l1, -, ratio_bilinear_derivation_difference⟩ := coefficient_valuation_ordering S.base_valuation c hs he
  rcases hk with rfl | rfl
  · have t0 := derivation_valuation_max_equivalence_shifted S d c hs.eq (hs.ne 0) he 1 0
    have t2 := derivation_valuation_max_equivalence_shifted S d c hs.eq (hs.ne 0) he 1 2
    have n0 : ¬ S.base_valuation (four_permutations 1 c 0) = norm_sup S.base_valuation (four_permutations 1 c) := by
      rw [valuation_max_invariant_under_cyclic_shift]; exact l1.ne
    have y2 : S.base_valuation (four_permutations 1 c 2) = norm_sup S.base_valuation (four_permutations 1 c) := by
      rw [valuation_max_invariant_under_cyclic_shift]; exact ratio_bilinear_derivation_difference
    unfold Le_one_valuation_le_one
    rw [if_neg n0, if_neg (mt t0.mp n0), if_pos y2, if_pos (t2.mpr y2)]
    exact eq_from_disjunction S d _ x0 _ _ (dichotomy_index1 S d c hs he x0 h2 h1 h4)
  · have t0 := derivation_valuation_max_equivalence_shifted S d c hs.eq (hs.ne 0) he 3 0
    have residual_vector : S.base_valuation (four_permutations 3 c 0) = norm_sup S.base_valuation (four_permutations 3 c) := by
      rw [valuation_max_invariant_under_cyclic_shift]; exact ratio_bilinear_derivation_difference
    unfold Le_one_valuation_le_one
    rw [if_pos residual_vector, if_pos (t0.mpr residual_vector)]
    exact eq_from_disjunction S d _ x0 _ _ (derivation_shift_bound_or_valuation_drop S d c hs he x0 h2 h1 h3)

theorem valuation_eighth_power_max_forces_equal {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hm : max (w x) (w y) = N) (hb : w (x ^ 8 - y ^ 8) < N ^ 8) : w x = N ∧ w y = N := by
  rcases lt_trichotomy (w x) (w y) with h | h | h
  · have hy : w y = N := by rw [← hm, max_eq_right h.le]
    have z_sub_x_ne_zero : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right w z_sub_x_ne_zero, map_pow, hy] at hb
    exact absurd hb (lt_irrefl _)
  · have hx : w x = N := by rw [← hm, h, max_self]
    exact ⟨hx, h ▸ hx⟩
  · have hx : w x = N := by rw [← hm, max_eq_left h.le]
    have z_sub_x_ne_zero : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left w z_sub_x_ne_zero, map_pow, hx] at hb
    exact absurd hb (lt_irrefl _)

theorem gamma_square_le_mono (x y : Γ) (h : x ^ 2 ≤ y ^ 2) : x ≤ y :=
  not_lt.mp fun hlt => absurd h (not_le.mpr (pow_lt_pow_left₀ hlt zero_le two_ne_zero))

theorem derivation_commutator_valuation_symmetry {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (i j : Fin 4) : w (pairwise_wronskian D a j i) = w (pairwise_wronskian D a i j) := by
  rw [show pairwise_wronskian D a j i = -pairwise_wronskian D a i j by unfold pairwise_wronskian; ring, Valuation.map_neg]

theorem shift_preserves_sum_condition {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (c : Fin 4 → F) (hs : sub_equiv_inductive D c) (k : Fin 4) : sub_equiv_inductive D (four_permutations k c) := by
  obtain ⟨heq, kernel_nonzero_3, ⟨one_le_I1, three_le_two_pow_I1, one_le_Co_choice_cardinality_bounds_2⟩, hm⟩ := hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · fin_cases k <;> simp [four_permutations, swap_last_two] <;>
      first | linear_combination heq | linear_combination -heq
  · intro i; fin_cases k <;> fin_cases i <;> simp [four_permutations, swap_last_two, kernel_nonzero_3]
  · fin_cases k
    · exact ⟨one_le_I1, three_le_two_pow_I1, one_le_Co_choice_cardinality_bounds_2⟩
    · show c 1 ^ 8 ≠ c 0 ^ 8 ∧ c 1 ^ 8 ≠ c 3 ^ 8 ∧ c 1 ^ 8 + c 2 ^ 8 ≠ 0
      exact ⟨fun h => one_le_I1 h.symm, fun h => three_le_two_pow_I1 (by linear_combination heq + h),
        fun h => one_le_Co_choice_cardinality_bounds_2 (by linear_combination heq + h)⟩
    · show c 2 ^ 8 ≠ c 3 ^ 8 ∧ c 2 ^ 8 ≠ c 0 ^ 8 ∧ c 2 ^ 8 + c 1 ^ 8 ≠ 0
      exact ⟨fun h => one_le_I1 (by linear_combination heq + h), fun h => three_le_two_pow_I1 h.symm,
        fun h => one_le_Co_choice_cardinality_bounds_2 (by linear_combination heq + h)⟩
    · show c 3 ^ 8 ≠ c 2 ^ 8 ∧ c 3 ^ 8 ≠ c 1 ^ 8 ∧ c 3 ^ 8 + c 0 ^ 8 ≠ 0
      exact ⟨fun h => one_le_I1 (by linear_combination heq - h),
        fun h => three_le_two_pow_I1 (by linear_combination heq - h),
        fun h => one_le_Co_choice_cardinality_bounds_2 (by linear_combination h)⟩
  · intro i j hij
    fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [four_permutations, swap_last_two] at hij ⊢ <;>
      exact hm _ _ (by decide)

theorem valuation_shift_invariance_under_eighth_sum {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (k : Fin 4) :
    w (diff_eighth_powers (four_permutations k c)) = w (diff_eighth_powers c) := by
  fin_cases k
  · rfl
  · show w (c 1 ^ 8 - c 0 ^ 8) = w (c 0 ^ 8 - c 1 ^ 8)
    rw [show c 1 ^ 8 - c 0 ^ 8 = -(c 0 ^ 8 - c 1 ^ 8) by ring, Valuation.map_neg]
  · show w (c 2 ^ 8 - c 3 ^ 8) = w (c 0 ^ 8 - c 1 ^ 8)
    rw [show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 by linear_combination -heq]
  · show w (c 3 ^ 8 - c 2 ^ 8) = w (c 0 ^ 8 - c 1 ^ 8)
    rw [show c 3 ^ 8 - c 2 ^ 8 = -(c 0 ^ 8 - c 1 ^ 8) by linear_combination heq,
      Valuation.map_neg]

theorem derivation_order_shift_invariance {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (k : Fin 4) : cross_pair_norm D w (four_permutations k c) = cross_pair_norm D w c := by
  unfold cross_pair_norm
  rw [valuation_max_invariant_under_cyclic_shift]
  congr 1
  fin_cases k
  · rfl
  · show max (w (pairwise_wronskian D c 1 0)) (w (pairwise_wronskian D c 3 2)) = max (w (pairwise_wronskian D c 0 1)) (w (pairwise_wronskian D c 2 3))
    rw [derivation_commutator_valuation_symmetry D w c 0 1, derivation_commutator_valuation_symmetry D w c 2 3]
  · show max (w (pairwise_wronskian D c 2 3)) (w (pairwise_wronskian D c 0 1)) = max (w (pairwise_wronskian D c 0 1)) (w (pairwise_wronskian D c 2 3))
    exact max_comm _ _
  · show max (w (pairwise_wronskian D c 3 2)) (w (pairwise_wronskian D c 1 0)) = max (w (pairwise_wronskian D c 0 1)) (w (pairwise_wronskian D c 2 3))
    rw [derivation_commutator_valuation_symmetry D w c 2 3, derivation_commutator_valuation_symmetry D w c 0 1, max_comm]

theorem valuation_rounding_equality_shifted_no_error (hR : uniform_shift_bound_section_bundle_quotient) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (c : Fin 4 → F)
    (hs : sub_equiv_inductive D c) (hr : def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 c) (he : ¬ term_qmmesj S.base_valuation c < 1)
    (hnd : ¬ le_bound_one_quarter D S.base_valuation S.δ0 c) (X : Γ) (hX : def_valuation_family_main_theorem_10 D S.base_valuation S.δ0 c ≤ X ^ 2) (k : Fin 4) :
    log_cubed_bound (max (Le_one_valuation_le_one D (S.w d) (S.δ d) (four_permutations k c)) (S.base_valuation 2 * X)) =
      log_cubed_bound (max (Le_one_valuation_le_one D S.base_valuation S.δ0 (four_permutations k c)) (S.base_valuation 2 * X)) := by
  have h2 : S.base_valuation 2 < 1 := S.small
  have heq := hs.eq
  have hc0 : c 0 ≠ 0 := hs.ne 0
  have hle : ∀ i, S.base_valuation (c i) ≤ norm_sup S.base_valuation c := fun i =>
    Finset.le_sup (f := fun i => S.base_valuation (c i)) (Finset.mem_univ i)
  have hnpos : 0 < norm_sup S.base_valuation c :=
    lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hc0)) (hle 0)
  have hn : norm_sup S.base_valuation c ≠ 0 := hnpos.ne'
  have hr' := hr
  unfold def_valuation_family_main_theorem_9 at hr'
  rw [if_neg he] at hr'
  obtain ⟨norm_sup_smooth_eq, hnb, hnn, hjm⟩ := hr'
  have h_max_eq_sup : max (S.base_valuation (c 0)) (S.base_valuation (c 1)) = norm_sup S.base_valuation c := by
    refine le_antisymm (max_le (hle 0) (hle 1)) (not_lt.mp fun hlt => he ?_)
    unfold term_qmmesj; rw [div_lt_one₀ hnpos]; exact hlt
  have norm_sup_sq_pos : norm_sup S.base_valuation (swap_last_two c) = norm_sup S.base_valuation c := valuation_max_invariant_under_cyclic_shift S.base_valuation c 2
  have h_pow_le_6 : max (S.base_valuation (c 2)) (S.base_valuation (c 3)) = norm_sup S.base_valuation c := by
    unfold term_qmmesj at norm_sup_smooth_eq
    rw [norm_sup_sq_pos] at norm_sup_smooth_eq
    exact (div_eq_one_iff_eq hn).mp norm_sup_smooth_eq
  have h_nb : S.base_valuation (c 0 ^ 8 - c 1 ^ 8) < norm_sup S.base_valuation c ^ 8 := by
    unfold term_ajacic at hnb
    rw [div_lt_one₀ (pow_pos hnpos 8)] at hnb
    exact hnb
  obtain ⟨e0, e1⟩ := valuation_eighth_power_max_forces_equal S.base_valuation _ _ _ h_max_eq_sup h_nb
  have h_kr_delta_lt_norm : S.base_valuation (c 2 ^ 8 - c 3 ^ 8) < norm_sup S.base_valuation c ^ 8 := by
    rwa [show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 by linear_combination -heq]
  obtain ⟨e2, ratio_bilinear_derivation_difference⟩ := valuation_eighth_power_max_forces_equal S.base_valuation _ _ _ h_pow_le_6 h_kr_delta_lt_norm
  have cubic_diophantine_bound_for_helper_fn : ∀ i, S.base_valuation (c i) = norm_sup S.base_valuation c := by
    intro i; fin_cases i
    · exact e0
    · exact e1
    · exact e2
    · exact ratio_bilinear_derivation_difference
  have hem : term_qmmesj S.base_valuation c = 1 := by unfold term_qmmesj; rw [h_max_eq_sup, div_self hn]
  have h_intro_hypothesis : (S.base_valuation 2 * pair_sup D S.base_valuation c ^ 2) ^ 2 < X ^ 2 := by
    unfold le_bound_one_quarter at hnd
    rw [hem, one_mul] at hnd
    exact (not_le.mp hnd).trans_le hX
  have h_poly_range_eq : S.base_valuation 2 * pair_sup D S.base_valuation c ^ 2 ≤ X := gamma_square_le_mono _ _ h_intro_hypothesis.le
  have h_pow_pos : term_hjnnub D S.base_valuation c ≤ X ^ 2 := by
    refine le_trans ?_ hX
    unfold def_valuation_family_main_theorem_10
    exact (le_max_right _ _).trans (le_max_left _ _)
  have h_kronecker_le_2 : S.base_valuation 8 ≤ S.base_valuation 2 := by
    have e : S.base_valuation 8 = S.base_valuation 2 * (S.base_valuation 2 * S.base_valuation 2) := by
      rw [← map_mul, ← map_mul]; norm_num
    rw [e]
    exact mul_le_one' le_rfl (mul_le_one' h2.le h2.le)
  obtain ⟨h_last_6, h_obtain_var, h_ratio_lt_range_2⟩ := (permutation_invariance_of_valuation_quantities D S.base_valuation S.δ0 c).1 k
  have hnab_bound : norm_sup S.base_valuation (four_permutations k c) ≠ 0 := by rw [h_last_6]; exact hn
  have delta_index_bound_2 : ∀ i, S.base_valuation (four_permutations k c i) = norm_sup S.base_valuation (four_permutations k c) := by
    intro i
    rw [h_last_6]
    fin_cases k <;> fin_cases i <;> exact cubic_diophantine_bound_for_helper_fn _
  have emb : term_qmmesj S.base_valuation (four_permutations k c) = 1 := by
    unfold term_qmmesj; rw [delta_index_bound_2 0, delta_index_bound_2 1, max_self, div_self hnab_bound]
  have h_remainder_7 : ¬ term_qmmesj S.base_valuation (four_permutations k c) < 1 := by rw [emb]; exact lt_irrefl 1
  have h_delta_eq_one : term_qmmesj S.base_valuation (swap_last_two (four_permutations k c)) = 1 := by
    have hA : norm_sup S.base_valuation (swap_last_two (four_permutations k c)) = norm_sup S.base_valuation (four_permutations k c) :=
      valuation_max_invariant_under_cyclic_shift S.base_valuation (four_permutations k c) 2
    have hM : max (S.base_valuation (swap_last_two (four_permutations k c) 0)) (S.base_valuation (swap_last_two (four_permutations k c) 1)) =
        norm_sup S.base_valuation (four_permutations k c) := by
      show max (S.base_valuation (four_permutations k c 2)) (S.base_valuation (four_permutations k c 3)) = _
      rw [delta_index_bound_2 2, delta_index_bound_2 3, max_self]
    unfold term_qmmesj
    rw [hA, hM, div_self hnab_bound]
  have h_twisted_term : term_ajacic S.base_valuation (four_permutations k c) = term_ajacic S.base_valuation c := by
    unfold term_ajacic; rw [valuation_shift_invariance_under_eighth_sum S.base_valuation c heq k, h_last_6]
  have computable_bound_existence_established : def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (four_permutations k c) := by
    unfold def_valuation_family_main_theorem_9
    rw [if_neg h_remainder_7]
    refine ⟨h_delta_eq_one, h_twisted_term ▸ hnb, ?_, ?_⟩
    · rw [derivation_order_shift_invariance, h_obtain_var]; exact hnn
    · rw [h_ratio_lt_range_2, h_obtain_var]; exact hjm
  have posb : term_hjnnub D S.base_valuation (four_permutations k c) = term_hjnnub D S.base_valuation c := by
    unfold term_hjnnub; rw [h_obtain_var, h_twisted_term, emb, hem]
  have quadratic_form_bound_by_rank := shift_preserves_sum_condition c hs k
  have range_bdd_above : S.base_valuation 8 * pair_sup D S.base_valuation (four_permutations k c) *
      max (S.base_valuation 8 * pair_sup D S.base_valuation (four_permutations k c)) (S.base_valuation 2 * def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 (four_permutations k c)) ≤
      S.base_valuation 2 * X := by
    rw [h_obtain_var, h_ratio_lt_range_2]
    calc S.base_valuation 8 * pair_sup D S.base_valuation c * max (S.base_valuation 8 * pair_sup D S.base_valuation c) (S.base_valuation 2 * def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 c)
        ≤ S.base_valuation 8 * pair_sup D S.base_valuation c * (S.base_valuation 2 * pair_sup D S.base_valuation c) :=
          mul_le_mul' le_rfl (max_le (mul_le_mul' h_kronecker_le_2 le_rfl) (mul_le_mul' le_rfl hjm.le))
      _ = S.base_valuation 8 * (S.base_valuation 2 * pair_sup D S.base_valuation c ^ 2) := by rw [sq]; ac_rfl
      _ ≤ S.base_valuation 2 * X := mul_le_mul' h_kronecker_le_2 h_poly_range_eq
  obtain ⟨combined_param, tower_height_base, val_ext_adjoin_wit⟩ := valuation_bounds_for_permuted_differences S d (four_permutations k c) (S.base_valuation 2 * X) range_bdd_above
  have max_kronecker_bound : max (term_hjnnub D S.base_valuation (four_permutations k c)) ((S.base_valuation 2 * pair_sup D S.base_valuation (four_permutations k c) ^ 2) ^ 2) ≤
      X ^ 2 := by
    rw [posb, h_obtain_var]; exact max_le h_pow_pos h_intro_hypothesis.le
  have q_parameter : norm_sup S.base_valuation (four_permutations k c) *
      S.base_valuation (def_valuation_family_main_theorem_4 D S.δ0 (four_permutations k c) - def_valuation_family_main_theorem_5 D S.δ0 (four_permutations k c)) ≤ S.base_valuation 2 * X := by
    refine gamma_square_le_mono _ _ ((valuation_bound_permuted_difference hR D S.base_valuation S.δ0 h2 S.alpha_idempotent_on_projection _ quadratic_form_bound_by_rank computable_bound_existence_established h_remainder_7).trans ?_)
    rw [mul_pow (S.base_valuation 2) X]; exact mul_le_mul' le_rfl max_kronecker_bound
  have identity_germ : norm_sup S.base_valuation (four_permutations k c) * S.base_valuation (def_valuation_family_main_theorem_4 D S.δ0 (four_permutations k c) -
      def_valuation_family_main_theorem_5 D S.δ0 ![four_permutations k c 0, four_permutations k c 2, four_permutations k c 1, four_permutations k c 3]) ≤ S.base_valuation 2 * X := by
    refine gamma_square_le_mono _ _ ((valuation_bound_permuted_vector hR D S.base_valuation S.δ0 h2 S.alpha_idempotent_on_projection _ quadratic_form_bound_by_rank computable_bound_existence_established h_remainder_7).trans ?_)
    rw [mul_pow (S.base_valuation 2) X]; exact mul_le_mul' le_rfl max_kronecker_bound
  exact max_coincidence_valuation_permutation_invariance_2_3 S d (four_permutations k c) quadratic_form_bound_by_rank.eq (S.base_valuation 2 * X) (fun h => Or.inl (combined_param h))
    (fun h => Or.inl (tower_height_base h)) (fun h _ => Or.inl (val_ext_adjoin_wit h)) (fun _ _ => q_parameter) (fun _ _ _ => identity_germ)
    (fun h => absurd (delta_index_bound_2 0) h.ne)

theorem gamma_fourth_le_implies_square_le {M X : Γ} (h : M ^ 4 ≤ X ^ 2) : M ^ 2 ≤ X := by
  refine le_of_pow_le_pow_left₀ two_ne_zero zero_le ?_
  rw [← pow_mul]
  exact h

theorem shift_preserves_eighth_sum_and_nonzero {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {c : Fin 4 → F} (hs : sub_equiv_inductive D c) (k : Fin 4) :
    (four_permutations k c 0 ^ 8 + four_permutations k c 3 ^ 8 = four_permutations k c 1 ^ 8 + four_permutations k c 2 ^ 8) ∧
      ∀ j, four_permutations k c j ≠ 0 := by
  have e := hs.eq
  have n := hs.ne
  refine ⟨?_, fun j => ?_⟩
  · fin_cases k <;> simp [four_permutations, swap_last_two] <;>
    first | linear_combination e | linear_combination (-1 : F) * e
  · fin_cases k <;> fin_cases j <;> simp [four_permutations, swap_last_two, n]

theorem valuation_rounding_equality_shifted_bound (hR : uniform_shift_bound_section_bundle_quotient) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (c : Fin 4 → F)
    (hs : sub_equiv_inductive D c) (X : Γ) (hX : max (pair_sup D S.base_valuation c) (def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 c) ^ 4 ≤ X ^ 2) (k : Fin 4) :
    log_cubed_bound (max (Le_one_valuation_le_one D (S.w d) (S.δ d) (four_permutations k c)) (S.base_valuation 2 * X)) =
      log_cubed_bound (max (Le_one_valuation_le_one D S.base_valuation S.δ0 (four_permutations k c)) (S.base_valuation 2 * X)) := by
  obtain ⟨heq, kernel_nonzero_3⟩ := shift_preserves_eighth_sum_and_nonzero hs k
  set c' := four_permutations k c with hc'
  have hM := gamma_fourth_le_implies_square_le hX
  obtain ⟨hnA, hep, hjm⟩ := (permutation_invariance_of_valuation_quantities D S.base_valuation S.δ0 c).1 k
  obtain ⟨-, h_witness_2_2, sep, h_sep_bound, permutation_invariance_2⟩ := permutation_invariance_of_valuation_quantities D S.base_valuation S.δ0 c'
  rw [← hc'] at hnA hep hjm
  have h21 : S.base_valuation 2 ≤ 1 := by
    have := S.small
    rw [Nat.cast_ofNat] at this
    exact this.le
  have h_kronecker_le_2 : S.base_valuation 8 ≤ S.base_valuation 2 := by
    have opaque_ten_hypothesis_implication_chain : (8 : F) = 2 * (2 * 2) := by norm_num
    rw [opaque_ten_hypothesis_implication_chain, map_mul, map_mul]
    exact mul_le_of_le_one_right' (mul_le_one' h21 h21)
  have aeval_homogeneous_scaling_span_integrality_transcendence : S.base_valuation 2 < 1 := by
    have := S.small
    rwa [Nat.cast_ofNat] at this
  set M := max (pair_sup D S.base_valuation c) (def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 c) with matrix_def_proof
  have hbound : ∀ y : Γ, y ≤ S.base_valuation 2 * max (pair_sup D S.base_valuation c') (def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 c') ^ 2 →
      y ≤ S.base_valuation 2 * X := by
    intro y hy
    rw [hep, hjm] at hy
    exact hy.trans (mul_le_mul_right hM _)
  have hC : S.base_valuation 8 * pair_sup D S.base_valuation c' * max (S.base_valuation 8 * pair_sup D S.base_valuation c') (S.base_valuation 2 * def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 c') ≤
      S.base_valuation 2 * X := by
    rw [hep, hjm]
    have a1 : S.base_valuation 8 * pair_sup D S.base_valuation c ≤ M :=
      (mul_le_of_le_one_left' (h_kronecker_le_2.trans h21)).trans (le_max_left _ _)
    have a2 : max (S.base_valuation 8 * pair_sup D S.base_valuation c) (S.base_valuation 2 * def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 c) ≤ S.base_valuation 2 * M :=
      max_le ((mul_le_mul_left h_kronecker_le_2 _).trans (mul_le_mul_right (le_max_left _ _) _))
        (mul_le_mul_right (le_max_right _ _) _)
    calc S.base_valuation 8 * pair_sup D S.base_valuation c * max (S.base_valuation 8 * pair_sup D S.base_valuation c) (S.base_valuation 2 * def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 c)
        ≤ M * (S.base_valuation 2 * M) := mul_le_mul' a1 a2
      _ = S.base_valuation 2 * M ^ 2 := by rw [sq]; exact mul_left_comm _ _ _
      _ ≤ S.base_valuation 2 * X := mul_le_mul_right hM _
  obtain ⟨combined_param, tower_height_base, val_ext_adjoin_wit⟩ := valuation_bounds_for_permuted_differences S d c' _ hC
  have heq' : c' 0 ^ 8 + c' 3 ^ 8 = c' 2 ^ 8 + c' 1 ^ 8 := by rw [heq]; ring
  refine max_coincidence_valuation_permutation_invariance_2_3 S d c' heq _ (fun h => Or.inl (combined_param h)) (fun h => Or.inl (tower_height_base h))
    (fun h _ => Or.inl (val_ext_adjoin_wit h)) ?_ ?_ ?_
  · intro h0 h2
    exact hbound _ (valuation_bound_minus hR D S.base_valuation S.δ0 aeval_homogeneous_scaling_span_integrality_transcendence S.alpha_idempotent_on_projection c' heq kernel_nonzero_3 h0 h2)
  · intro h0 h1 _
    have := valuation_bound_minus hR D S.base_valuation S.δ0 aeval_homogeneous_scaling_span_integrality_transcendence S.alpha_idempotent_on_projection ![c' 0, c' 2, c' 1, c' 3]
      (by simpa using heq') (fun j => by fin_cases j <;> simp [kernel_nonzero_3])
      (by simpa [h_witness_2_2] using h0) (by simpa [h_witness_2_2] using h1)
    rw [h_witness_2_2, sep, h_sep_bound, permutation_invariance_2] at this
    exact hbound _ this
  · intro h0 h1 h2 _
    exact hbound _ (valuation_bound_permuted hR D S.base_valuation S.δ0 aeval_homogeneous_scaling_span_integrality_transcendence S.alpha_idempotent_on_projection c' heq kernel_nonzero_3 h0 h1 h2)

theorem gamma_eighth_power_one_implies_one {x : Γ} (h : x ^ 8 = 1) : x = 1 := by
  rcases lt_trichotomy x 1 with hl | hl | hg
  · exact absurd h (pow_lt_one₀ zero_le hl (by norm_num)).ne
  · exact hl
  · exact absurd h (one_lt_pow₀ hg (by norm_num)).ne'

theorem gamma_sq_le_mono_dup {x y : Γ} (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  by_contra hc
  exact (not_lt.mpr h) (pow_lt_pow_left₀ (not_le.mp hc) zero_le (by norm_num))

theorem gamma_sq_lt_mono {x y : Γ} (h : x ^ 2 < y ^ 2) : x < y := by
  by_contra hc
  exact (not_le.mpr h) (pow_le_pow_left₀ zero_le (not_lt.mp hc) 2)

theorem derivation_bilinear_form_permutation_invariance {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a b u : Fin 4 → F) (σ : Fin 4 → Fin 4) (hσ : ∀ i, ∃ j, σ j = i)
    (hu : ∀ i, w (u i) = 1) (hD : ∀ i, D (u i) = 0) (hb : ∀ i, b i = u i * a (σ i)) :
    pair_sup D w b = pair_sup D w a := by
  have intertwining_structured_decomposition_partition_3 : ∀ i j, w (pairwise_wronskian D b i j) = w (pairwise_wronskian D a (σ i) (σ j)) := by
    intro i j
    have e : pairwise_wronskian D b i j = u i * u j * pairwise_wronskian D a (σ i) (σ j) := by
      simp only [pairwise_wronskian, hb, Derivation.leibniz, hD, smul_eq_mul, mul_zero, add_zero]
      ring
    rw [e, map_mul, map_mul, hu, hu, one_mul, one_mul]
  have boolean_component_weight : ∀ i, w (b i) = w (a (σ i)) := by
    intro i
    rw [hb, map_mul, hu, one_mul]
  have hn : norm_sup w b = norm_sup w a := by
    unfold norm_sup
    apply le_antisymm
    · exact Finset.sup_le fun i _ => (boolean_component_weight i).le.trans
        (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ _))
    · refine Finset.sup_le fun i _ => ?_
      obtain ⟨j, rfl⟩ := hσ i
      exact (boolean_component_weight j).symm.le.trans (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ _))
  have hs : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2)) =
      Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D a q.1 q.2) := by
    apply le_antisymm
    · exact Finset.sup_le fun q _ => (intertwining_structured_decomposition_partition_3 q.1 q.2).le.trans
        (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D a q.1 q.2))
          (Finset.mem_univ (σ q.1, σ q.2)))
    · refine Finset.sup_le fun q _ => ?_
      obtain ⟨i, hi⟩ := hσ q.1
      obtain ⟨j, hj⟩ := hσ q.2
      have := intertwining_structured_decomposition_partition_3 i j
      rw [hi, hj] at this
      exact this.symm.le.trans (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2))
        (Finset.mem_univ (i, j)))
  unfold pair_sup
  rw [hn, hs]

theorem invariant_under_valuation_permutation_invariance_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hw : w ζ = 1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : pair_sup D w (permuted_b a ζ q) = pair_sup D w a := by
  have u1 : ∀ i : Fin 4, w ((fun _ : Fin 4 => (1 : F)) i) = 1 := fun _ => map_one w
  have d1 : ∀ i : Fin 4, D ((fun _ : Fin 4 => (1 : F)) i) = 0 :=
    fun _ => D.map_one_eq_zero
  have primrec_snd_unpair : ∀ i, w (![1, ζ, 1, ζ] i) = 1 := by
    intro i; fin_cases i <;> simp [hw]
  have d2 : ∀ i, D (![1, ζ, 1, ζ] i) = 0 := by
    intro i; fin_cases i <;> simp [hD]
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · exact derivation_bilinear_form_permutation_invariance D w a _ _ ![0, 1, 2, 3] (by decide) u1 d1
      (by intro i; fin_cases i <;> simp [permuted_b, conditional_swap, flat_case_split])
  · exact derivation_bilinear_form_permutation_invariance D w a _ _ ![2, 3, 0, 1] (by decide) u1 d1
      (by intro i; fin_cases i <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two])
  · exact derivation_bilinear_form_permutation_invariance D w a _ _ ![0, 2, 1, 3] (by decide) u1 d1
      (by intro i; fin_cases i <;> simp [permuted_b, conditional_swap, flat_case_split])
  · exact derivation_bilinear_form_permutation_invariance D w a _ _ ![1, 3, 0, 2] (by decide) u1 d1
      (by intro i; fin_cases i <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two])
  · exact derivation_bilinear_form_permutation_invariance D w a _ _ ![0, 3, 2, 1] (by decide) primrec_snd_unpair d2
      (by intro i; fin_cases i <;> simp [permuted_b, conditional_swap, flat_case_split])
  · exact derivation_bilinear_form_permutation_invariance D w a _ _ ![2, 1, 0, 3] (by decide) primrec_snd_unpair d2
      (by intro i; fin_cases i <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two])

theorem valuation_power_inequalities (t E m X e p : Γ) (ht : t ≤ 1) (h1 : t * E ^ 2 ≤ X)
    (h2 : t * (E * m) ≤ X) (he : e ≤ 1) (hp : e * p ≤ E) :
    t ^ 6 * E ^ 2 ≤ t * X ∧ t ^ 4 * E * m ≤ t * X ∧ t ^ 8 * E ^ 4 ≤ (t * X) ^ 2 ∧
      t ^ 8 * e ^ 7 * p * E ^ 3 ≤ (t * X) ^ 2 := by
  have mk_indexed_function : ∀ n : ℕ, t ^ n ≤ 1 := fun n => pow_le_one₀ zero_le ht
  have en : e ^ 6 ≤ 1 := pow_le_one₀ zero_le he
  have unit_valuation_of_u3 : t ^ 8 * E ^ 4 ≤ (t * X) ^ 2 := by
    calc t ^ 8 * E ^ 4 = t ^ 2 * (t ^ 4 * (t * E ^ 2) ^ 2) := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm]
      _ ≤ t ^ 2 * (1 * X ^ 2) :=
          mul_le_mul' le_rfl (mul_le_mul' (mk_indexed_function 4) (pow_le_pow_left₀ zero_le h1 2))
      _ = (t * X) ^ 2 := by rw [one_mul, mul_pow]
  refine ⟨?_, ?_, unit_valuation_of_u3, ?_⟩
  · calc t ^ 6 * E ^ 2 = t * (t ^ 4 * (t * E ^ 2)) := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm]
      _ ≤ t * (1 * X) := mul_le_mul' le_rfl (mul_le_mul' (mk_indexed_function 4) h1)
      _ = t * X := by rw [one_mul]
  · calc t ^ 4 * E * m = t * (t ^ 2 * (t * (E * m))) := by
          simp only [pow_succ, pow_zero, mul_assoc, mul_comm, mul_left_comm]
      _ ≤ t * (1 * X) := mul_le_mul' le_rfl (mul_le_mul' (mk_indexed_function 2) h2)
      _ = t * X := by rw [one_mul]
  · have h_weight_3 : e ^ 7 * p ≤ E := by
      calc e ^ 7 * p = e ^ 6 * (e * p) := by rw [pow_succ, mul_assoc]
        _ ≤ 1 * E := mul_le_mul' en hp
        _ = E := one_mul E
    calc t ^ 8 * e ^ 7 * p * E ^ 3 = t ^ 8 * (e ^ 7 * p) * E ^ 3 := by rw [mul_assoc (t ^ 8)]
      _ ≤ t ^ 8 * E * E ^ 3 := mul_le_mul' (mul_le_mul' le_rfl h_weight_3) le_rfl
      _ = t ^ 8 * E ^ 4 := by rw [mul_assoc, ← pow_succ']
      _ ≤ (t * X) ^ 2 := unit_valuation_of_u3

theorem valuation_bound_under {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a)
    (hX : case_split_max_value D S.base_valuation S.δ0 a (algebraMap K F z) ≤ X ^ 2) (q : Fin 3 × Bool)
    (he : term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1)
    (hq : (def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q) ∧
        case_split_max_value D S.base_valuation S.δ0 a (algebraMap K F z) = def_valuation_family_main_theorem_10 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q) ∧
        ¬ le_bound_one_quarter D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q)) ∨
      ¬ ∃ q', def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q')) :
    S.base_valuation 64 * max (def_valuation_family_main_theorem_6 D S.base_valuation (permuted_b a (algebraMap K F z) q))
        (term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) * pair_sup D S.base_valuation (permuted_b a (algebraMap K F z) q)) ^ 2 ≤
      S.base_valuation 2 * X ∧
    S.base_valuation 16 * max (def_valuation_family_main_theorem_6 D S.base_valuation (permuted_b a (algebraMap K F z) q))
        (term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) * pair_sup D S.base_valuation (permuted_b a (algebraMap K F z) q)) *
        extended_model D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q) 2 ≤ S.base_valuation 2 * X ∧
    S.base_valuation 256 * max (def_valuation_family_main_theorem_6 D S.base_valuation (permuted_b a (algebraMap K F z) q))
        (term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) * pair_sup D S.base_valuation (permuted_b a (algebraMap K F z) q)) ^ 4 ≤
      (S.base_valuation 2 * X) ^ 2 ∧
    S.base_valuation 256 * term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) ^ 7 * pair_sup D S.base_valuation (permuted_b a (algebraMap K F z) q) *
        max (def_valuation_family_main_theorem_6 D S.base_valuation (permuted_b a (algebraMap K F z) q))
          (term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) * pair_sup D S.base_valuation (permuted_b a (algebraMap K F z) q)) ^ 3 ≤
      (S.base_valuation 2 * X) ^ 2 := by
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hw1 : S.base_valuation (algebraMap K F z) = 1 :=
    gamma_eighth_power_one_implies_one (by rw [← map_pow, hζ, Valuation.map_neg, map_one])
  have hep := invariant_under_valuation_permutation_invariance_2 D S.base_valuation a (algebraMap K F z) hw1 (D.map_algebraMap z) q
  have ht : S.base_valuation 2 ≤ 1 := by
    have := S.small
    rw [Nat.cast_ofNat] at this
    exact this.le
  have h_size_bound : S.base_valuation 64 = S.base_valuation 2 ^ 6 := by rw [← map_pow]; norm_num
  have pow_k_eq_16 : S.base_valuation 16 = S.base_valuation 2 ^ 4 := by rw [← map_pow]; norm_num
  have mem_k : S.base_valuation 256 = S.base_valuation 2 ^ 8 := by rw [← map_pow]; norm_num
  set b := permuted_b a (algebraMap K F z) q with b_def_3
  have hpe : def_valuation_family_main_theorem_6 D S.base_valuation b ≤ pair_sup D S.base_valuation b := by
    unfold def_valuation_family_main_theorem_6 pair_sup
    simp only [div_eq_mul_inv]
    exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.base_valuation (pairwise_wronskian D b q.1 q.2))
      (Finset.mem_univ (0, 1))) le_rfl
  have core : S.base_valuation 2 * max (def_valuation_family_main_theorem_6 D S.base_valuation b) (term_qmmesj S.base_valuation b * pair_sup D S.base_valuation b) ^ 2 ≤ X ∧
      S.base_valuation 2 * (max (def_valuation_family_main_theorem_6 D S.base_valuation b) (term_qmmesj S.base_valuation b * pair_sup D S.base_valuation b) * extended_model D S.base_valuation S.δ0 b 2) ≤ X := by
    rcases hq with ⟨hr, hxi, hnd⟩ | hno
    · unfold def_valuation_family_main_theorem_9 at hr
      rw [if_pos he] at hr
      have hE : max (def_valuation_family_main_theorem_6 D S.base_valuation b) (term_qmmesj S.base_valuation b * pair_sup D S.base_valuation b) = term_qmmesj S.base_valuation b * pair_sup D S.base_valuation b :=
        max_eq_right hr.1.le
      unfold le_bound_one_quarter at hnd
      have hlt : S.base_valuation 2 * (term_qmmesj S.base_valuation b * pair_sup D S.base_valuation b) ^ 2 < X :=
        gamma_sq_lt_mono ((not_le.mp hnd).trans_le (by rw [← hxi]; exact hX))
      rw [hE]
      refine ⟨hlt.le, le_trans ?_ hlt.le⟩
      rw [sq]
      exact mul_le_mul' le_rfl (mul_le_mul' le_rfl hr.2.le)
    · have kernel_nonzero_3 : ∃ q', term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q') < 1 := ⟨q, he⟩
      unfold case_split_max_value at hX
      rw [dif_neg hno, dif_pos kernel_nonzero_3] at hX
      have hc : kernel_nonzero_3.choose = q := unique_small_transformed_vector_index S.base_valuation a _ hζ hs _ _ kernel_nonzero_3.choose_spec he
      rw [hc] at hX
      change max (def_valuation_family_main_theorem_6 D S.base_valuation b * pair_sup D S.base_valuation a) (extended_model D S.base_valuation S.δ0 b 2 ^ 2) ^ 2 ≤ X ^ 2 at hX
      have hM := gamma_sq_le_mono_dup hX
      rw [← hep] at hM
      have hnr : ¬ def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 b := fun h => hno ⟨q, h⟩
      unfold def_valuation_family_main_theorem_9 at hnr
      rw [if_pos he] at hnr
      have hsq : max (def_valuation_family_main_theorem_6 D S.base_valuation b) (term_qmmesj S.base_valuation b * pair_sup D S.base_valuation b) ^ 2 ≤ X := by
        rcases le_or_gt (term_qmmesj S.base_valuation b * pair_sup D S.base_valuation b) (def_valuation_family_main_theorem_6 D S.base_valuation b) with h | h
        · rw [max_eq_left h, sq]
          exact (mul_le_mul' le_rfl hpe).trans ((le_max_left _ _).trans hM)
        · have hm : term_qmmesj S.base_valuation b * pair_sup D S.base_valuation b ≤ extended_model D S.base_valuation S.δ0 b 2 :=
            not_lt.mp fun h' => hnr ⟨h, h'⟩
          rw [max_eq_right h.le]
          exact (pow_le_pow_left₀ zero_le hm 2).trans ((le_max_right _ _).trans hM)
      have hmn : extended_model D S.base_valuation S.δ0 b 2 ^ 2 ≤ X := (le_max_right _ _).trans hM
      refine ⟨(mul_le_mul' ht le_rfl).trans ((one_mul _).le.trans hsq), ?_⟩
      refine (mul_le_mul' ht le_rfl).trans ((one_mul _).le.trans ?_)
      rcases le_total (max (def_valuation_family_main_theorem_6 D S.base_valuation b) (term_qmmesj S.base_valuation b * pair_sup D S.base_valuation b)) (extended_model D S.base_valuation S.δ0 b 2)
        with h | h
      · exact (mul_le_mul' h le_rfl).trans ((sq _).symm.le.trans hmn)
      · exact (mul_le_mul' le_rfl h).trans ((sq _).symm.le.trans hsq)
  rw [h_size_bound, pow_k_eq_16, mem_k]
  exact valuation_power_inequalities _ _ _ _ _ _ ht core.1 core.2 he.le (le_max_right _ _)

end valuation_permutation_invariance


theorem max_invariance (hR : uniform_shift_bound_section_bundle_quotient) (hC : Choice) (hT : choice_nonvanishing) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a)
    (hB : height_bounded_by S a (algebraMap K F z) X) (d : S.Dir) (q : Fin 3 × Bool)
    (hq : (∃ s, def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) (q.1, s))) ∨
      ((¬ ∃ q', def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q')) ∧
        (term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1 ∨
          (q = (0, false) ∧ ∀ q', ¬ term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q') < 1))))
    (hnd : ∀ q', def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q') →
      ¬ le_bound_one_quarter D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q')) :
    log_cubed_bound (max (sup_of_transformed_values D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q)) (S.base_valuation 2 * X)) =
      log_cubed_bound (max (sup_of_transformed_values D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q)) (S.base_valuation 2 * X)) := by
  obtain ⟨i, t⟩ := q
  dsimp only at hq
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : S.base_valuation 2 < 1 := S.small
  have valuation_compat_2 := hC K F D S.base_valuation S.δ0 a (algebraMap K F z) h2 S.alpha_idempotent_on_projection hζ hs
  have hx0 : S.base_valuation 2 * X ≠ 0 := mul_ne_zero ((S.base_valuation.ne_zero_iff).mpr two_ne_zero) hB.1
  have key : ∀ c : Fin 4 → F, (∀ k, log_cubed_bound (max (Le_one_valuation_le_one D (S.w d) (S.δ d) (four_permutations k c)) (S.base_valuation 2 * X)) =
      log_cubed_bound (max (Le_one_valuation_le_one D S.base_valuation S.δ0 (four_permutations k c)) (S.base_valuation 2 * X))) →
      log_cubed_bound (max (sup_of_transformed_values D (S.w d) (S.δ d) c) (S.base_valuation 2 * X)) =
        log_cubed_bound (max (sup_of_transformed_values D S.base_valuation S.δ0 c) (S.base_valuation 2 * X)) :=
    fun c h => derivation_valuation_max_eq D _ _ _ _ c hx0 h
  have split : ∀ k : Fin 4, (k = 0 ∨ k = 2) ∨ (k = 1 ∨ k = 3) := by
    intro k; fin_cases k <;> simp
  have h_prod_pow_lt : ∀ q' : Fin 3 × Bool, term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q') < 1 →
      ((def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q') ∧
        case_split_max_value D S.base_valuation S.δ0 a (algebraMap K F z) = def_valuation_family_main_theorem_10 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q') ∧
        ¬ le_bound_one_quarter D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q')) ∨
      ¬ ∃ q'', def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q'')) →
      log_cubed_bound (max (sup_of_transformed_values D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q')) (S.base_valuation 2 * X)) =
        log_cubed_bound (max (sup_of_transformed_values D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q')) (S.base_valuation 2 * X)) := by
    intro q' he hc
    obtain ⟨l1, height_2_decomposition, height_2_forces_zero, decompose_height4_element⟩ := valuation_permutation_invariance.valuation_bound_under S a z X hz hs hB.2.2.1 q' he hc
    have eval2_homogeneous_scaling_compatible_embedding_lifting := (valuation_compat_2 q').1
    refine key _ fun k => ?_
    rcases split k with hk | hk
    · exact valuation_permutation_invariance.eq_for_k0_or_k2 S d _ eval2_homogeneous_scaling_compatible_embedding_lifting he _ l1 height_2_decomposition k hk
    · exact valuation_permutation_invariance.valuation_rounding_equality_shifted S d _ eval2_homogeneous_scaling_compatible_embedding_lifting he _ l1 height_2_forces_zero decompose_height4_element k hk
  rcases hq with ⟨s, hr⟩ | ⟨hno, he | ⟨zero_character_bounded_denominator, h_valuation_le_2⟩⟩
  · have hG : ∀ (w : Valuation F Γ) (δ : F → F), sup_of_transformed_values D w δ (permuted_b a (algebraMap K F z) (i, t)) =
        sup_of_transformed_values D w δ (permuted_b a (algebraMap K F z) (i, s)) := fun w δ => by
      rw [sup_of_transformed_values_bool_independent D w δ a _ i t, sup_of_transformed_values_bool_independent D w δ a _ i s]
    rw [hG, hG]
    have hxz := ((valuation_compat_2 (i, s)).2 hr).1
    have h_not_diff := hnd (i, s) hr
    by_cases he : term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) < 1
    · exact h_prod_pow_lt (i, s) he (Or.inl ⟨hr, hxz, h_not_diff⟩)
    · have hz2 : def_valuation_family_main_theorem_10 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) (i, s)) ≤ X ^ 2 := by
        rw [← hxz]; exact hB.2.2.1
      exact key _ fun k => valuation_permutation_invariance.valuation_rounding_equality_shifted_no_error hR S d _ (valuation_compat_2 (i, s)).1 hr he h_not_diff X hz2 k
  · exact h_prod_pow_lt (i, t) he (Or.inr hno)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ zero_character_bounded_denominator
    rw [zero_false_identity]
    have hx : case_split_max_value D S.base_valuation S.δ0 a (algebraMap K F z) =
        max (pair_sup D S.base_valuation a) (def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a) ^ 4 := by
      unfold case_split_max_value
      rw [dif_neg hno, dif_neg (fun ⟨q', h⟩ => h_valuation_le_2 q' h)]
    have four_a_sq_bound : max (pair_sup D S.base_valuation a) (def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a) ^ 4 ≤ X ^ 2 := by
      rw [← hx]; exact hB.2.2.1
    exact key _ fun k => valuation_permutation_invariance.valuation_rounding_equality_shifted_bound hR S d a hs X four_a_sq_bound k

theorem finset_sup_equiv_invariant {ι : Type*} [Fintype ι] (e : ι ≃ ι) (f : ι → Γ) :
    (Finset.univ.sup fun i => f (e i)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (e i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun j => f (e j)) (Finset.mem_univ (e.symm i))
    simpa using h

def cyclic_shift_perm : Equiv.Perm (Fin 4) := ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩

theorem as_perm_apply {F : Type} (b : Fin 4 → F) :
    swap_last_two b = fun i => b (cyclic_shift_perm i) := by
  funext i; fin_cases i <;> rfl

theorem involutive_valuation_equivalence_properties {F : Type} (b : Fin 4 → F) : swap_last_two (swap_last_two b) = b := by
  funext i; fin_cases i <;> rfl

theorem invariant_under_valuation_equivalence_properties {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    norm_sup w (swap_last_two b) = norm_sup w b := by
  rw [as_perm_apply]
  exact finset_sup_equiv_invariant cyclic_shift_perm (fun i => w (b i))

theorem invariant_under_valuation_equivalence_properties_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) :
    pair_sup D w (swap_last_two b) = pair_sup D w b := by
  unfold pair_sup
  rw [invariant_under_valuation_equivalence_properties, as_perm_apply]
  congr 1
  exact finset_sup_equiv_invariant (Equiv.prodCongr cyclic_shift_perm cyclic_shift_perm)
    (fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2))

theorem invariant_under_valuation_equivalence_properties_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) (s : Bool) :
    pair_sup D w (conditional_swap s b) = pair_sup D w b := by
  cases s
  · simp [conditional_swap]
  · simpa [conditional_swap] using invariant_under_valuation_equivalence_properties_2 D w b

theorem independent_of_bool {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (i : Fin 3) (t t' : Bool) :
    pair_sup D w (permuted_b a ζ (i, t)) = pair_sup D w (permuted_b a ζ (i, t')) :=
  (invariant_under_valuation_equivalence_properties_3 D w (flat_case_split ζ i a) t).trans (invariant_under_valuation_equivalence_properties_3 D w (flat_case_split ζ i a) t').symm

theorem bool_flip_is {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (i : Fin 3)
    (t t' : Bool) (h : t ≠ t') : permuted_b a ζ (i, t') = swap_last_two (permuted_b a ζ (i, t)) := by
  cases t <;> cases t' <;> simp_all [permuted_b, conditional_swap, involutive_valuation_equivalence_properties]

theorem le_one_valuation_equivalence_properties {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    term_qmmesj w b ≤ 1 := by
  unfold term_qmmesj
  refine div_le_one_of_le₀ (max_le ?_ ?_) zero_le
  · exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)
  · exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 1)

theorem nonzero_when_first_nonzero {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (h : b 0 ≠ 0) : norm_sup w b ≠ 0 := by
  have h1 : w (b 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr h
  have h2 : w (b 0) ≤ norm_sup w b := Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)
  exact fun e => h1 (le_antisymm (e ▸ h2) zero_le)

theorem nonzero_when_first_nonzero_2 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (h : b 0 ≠ 0) : term_qmmesj w b ≠ 0 := by
  unfold term_qmmesj
  refine div_ne_zero ?_ (nonzero_when_first_nonzero w b h)
  have h1 : w (b 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr h
  exact fun e => h1 (le_antisymm (e ▸ le_max_left _ _) zero_le)

theorem nonzero_under_conditions {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) (h : b 0 ≠ 0) (hp : pairwise_wronskian D b 0 1 ≠ 0) :
    pair_sup D w b ≠ 0 := by
  unfold pair_sup
  refine div_ne_zero ?_ (pow_ne_zero 2 (nonzero_when_first_nonzero w b h))
  have h1 : w (pairwise_wronskian D b 0 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr hp
  have h2 : w (pairwise_wronskian D b 0 1) ≤ Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2) :=
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2)) (Finset.mem_univ (0, 1))
  exact fun e => h1 (le_antisymm (e ▸ h2) zero_le)

theorem valuation_eq_implies_order_relation {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : log_cubed_bound x = log_cubed_bound y) : equiv_valuation_valuation_equivalence_properties x y :=
  ⟨iff_of_false hx hy, h⟩

theorem valuation_one_at_distinct_bools {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hs : sub_equiv_inductive D a)
    (i : Fin 3) (t t' : Bool) (h_norm_sq_nonneg : t ≠ t') (h : def_valuation_family_main_theorem_9 D w δ (permuted_b a ζ (i, t)))
    (h' : def_valuation_family_main_theorem_9 D w δ (permuted_b a ζ (i, t'))) : term_qmmesj w (permuted_b a ζ (i, t)) = 1 := by
  have fl : permuted_b a ζ (i, t') = swap_last_two (permuted_b a ζ (i, t)) := bool_flip_is a ζ i t t' h_norm_sq_nonneg
  by_cases hl : term_qmmesj w (permuted_b a ζ (i, t)) < 1
  · exfalso
    by_cases hl' : term_qmmesj w (permuted_b a ζ (i, t')) < 1
    · exact h_norm_sq_nonneg (congrArg Prod.snd (unique_small_transformed_vector_index w a ζ hζ hs (i, t) (i, t') hl hl'))
    · rw [def_valuation_family_main_theorem_9, if_neg hl', fl, involutive_valuation_equivalence_properties] at h'
      rw [h'.1] at hl
      exact lt_irrefl 1 hl
  · rw [def_valuation_family_main_theorem_9, if_neg hl, ← fl] at h
    rw [def_valuation_family_main_theorem_9, if_neg (by rw [h.1]; exact lt_irrefl 1), fl, involutive_valuation_equivalence_properties] at h'
    exact h'.1

theorem existence_equivalence_for (hC : Choice) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} (w : Valuation F Γ) (δ : F → F)
    (a : Fin 4 → F) (ζ : F) (h2 : w 2 < 1) (hap : approximation_sequence 2 w δ) (hζ : ζ ^ 8 = -1)
    (hs : sub_equiv_inductive D a) (i : Fin 3) (t : Bool) (h : def_valuation_family_main_theorem_9 D w δ (permuted_b a ζ (i, t))) :
    (∃ q, def_valuation_family_main_theorem_9 D w δ (permuted_b a ζ q) ∧ le_bound_one_quarter D w δ (permuted_b a ζ q)) ↔ le_bound_one_quarter D w δ (permuted_b a ζ (i, t)) := by
  have solution_bundle_eq := hC K F D w δ a ζ h2 hap hζ hs
  constructor
  · rintro ⟨⟨i', t'⟩, hr, hd⟩
    have hi : i' = i := ((solution_bundle_eq (i, t)).2 h).2.2 (i', t') hr
    rw [hi] at hr hd
    have hz : def_valuation_family_main_theorem_10 D w δ (permuted_b a ζ (i, t')) = def_valuation_family_main_theorem_10 D w δ (permuted_b a ζ (i, t)) :=
      ((solution_bundle_eq (i, t')).2 hr).1.symm.trans ((solution_bundle_eq (i, t)).2 h).1
    have hep : pair_sup D w (permuted_b a ζ (i, t')) = pair_sup D w (permuted_b a ζ (i, t)) := independent_of_bool D w a ζ i t' t
    have hem : term_qmmesj w (permuted_b a ζ (i, t')) = term_qmmesj w (permuted_b a ζ (i, t)) := by
      by_cases h_norm_sq_nonneg : t' = t
      · rw [h_norm_sq_nonneg]
      · rw [valuation_one_at_distinct_bools w δ a ζ hζ hs i t' t h_norm_sq_nonneg hr h,
          valuation_one_at_distinct_bools w δ a ζ hζ hs i t t' (Ne.symm h_norm_sq_nonneg) h hr]
    unfold le_bound_one_quarter at hd ⊢
    rwa [hz, hep, hem] at hd
  · exact fun hd => ⟨(i, t), h, hd⟩

theorem mul_zero_valuation_equivalence_properties {x y : Γ} (hx : valuation_int_part x = 0) (hy : valuation_int_part y = 0) : valuation_int_part (x * y) = 0 := by
  by_cases h1 : x = 0
  · rw [h1, zero_mul]; simp [valuation_int_part]
  by_cases h2 : y = 0
  · rw [h2, mul_zero]; simp [valuation_int_part]
  rw [second_component_multiplicative h1 h2, hx, hy, add_zero]

theorem inv_zero_valuation_equivalence_properties {x : Γ} (hx : valuation_int_part x = 0) : valuation_int_part x⁻¹ = 0 := by
  by_cases h1 : x = 0
  · rw [h1, inv_zero]; simp [valuation_int_part]
  rw [log_valuation_inv h1, hx, neg_zero]

theorem div_zero_valuation_equivalence_properties {x y : Γ} (hx : valuation_int_part x = 0) (hy : valuation_int_part y = 0) : valuation_int_part (x / y) = 0 := by
  rw [div_eq_mul_inv]; exact mul_zero_valuation_equivalence_properties hx (inv_zero_valuation_equivalence_properties hy)

theorem pow_zero_valuation_equivalence_properties {x : Γ} (hx : valuation_int_part x = 0) (n : ℕ) : valuation_int_part (x ^ n) = 0 := by
  induction n with
  | zero =>
    have h1 : (1 : Γ) ≠ 0 := one_ne_zero
    have := second_component_multiplicative h1 h1
    rw [mul_one] at this
    rw [pow_zero]; linarith
  | succ n ih => rw [pow_succ]; exact mul_zero_valuation_equivalence_properties ih hx

theorem max_zero_valuation_equivalence_properties {x y : Γ} (hx : valuation_int_part x = 0) (hy : valuation_int_part y = 0) : valuation_int_part (max x y) = 0 := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx

theorem finset_sup_zero_valuation_equivalence_properties {ι : Type*} (s : Finset ι) {f : ι → Γ} (h : ∀ i ∈ s, valuation_int_part (f i) = 0) :
    valuation_int_part (s.sup f) = 0 := by
  induction s using Finset.cons_induction with
  | empty => simp [valuation_int_part]
  | cons i s hi ih =>
    rw [Finset.sup_cons]
    exact max_zero_valuation_equivalence_properties (h i (Finset.mem_cons_self i s))
      (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

theorem nonzero_under_conditions_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) (h : b 0 ≠ 0) (hp : pairwise_wronskian D b 0 1 ≠ 0) :
    cross_pair_norm D w b ≠ 0 := by
  unfold cross_pair_norm
  refine div_ne_zero ?_ (pow_ne_zero 2 (nonzero_when_first_nonzero w b h))
  have h1 : w (pairwise_wronskian D b 0 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr hp
  exact fun e => h1 (le_antisymm (e ▸ le_max_left _ _) zero_le)

theorem valuation_eq_implies_exact_equality {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (b : Fin 4 → F) (hb : sub_equiv_inductive D b)
    (h : log_cubed_bound (def_valuation_family_main_theorem_10 D S.base_valuation S.δ0 b) = log_cubed_bound ((S.base_valuation 2 * (term_qmmesj S.base_valuation b * pair_sup D S.base_valuation b) ^ 2) ^ 2)) :
    def_valuation_family_main_theorem_10 D S.base_valuation S.δ0 b = (S.base_valuation 2 * (term_qmmesj S.base_valuation b * pair_sup D S.base_valuation b) ^ 2) ^ 2 := by
  have hw := S.valuation_int_zero
  have hA : valuation_int_part (norm_sup S.base_valuation b) = 0 := finset_sup_zero_valuation_equivalence_properties _ fun i _ => hw _
  have hnn : valuation_int_part (cross_pair_norm D S.base_valuation b) = 0 :=
    div_zero_valuation_equivalence_properties (max_zero_valuation_equivalence_properties (hw _) (hw _)) (pow_zero_valuation_equivalence_properties hA 2)
  have hep : valuation_int_part (pair_sup D S.base_valuation b) = 0 :=
    div_zero_valuation_equivalence_properties (finset_sup_zero_valuation_equivalence_properties _ fun i _ => hw _) (pow_zero_valuation_equivalence_properties hA 2)
  have hem : valuation_int_part (term_qmmesj S.base_valuation b) = 0 := div_zero_valuation_equivalence_properties (max_zero_valuation_equivalence_properties (hw _) (hw _)) hA
  have hnb : valuation_int_part (term_ajacic S.base_valuation b) = 0 := div_zero_valuation_equivalence_properties (hw _) (pow_zero_valuation_equivalence_properties hA 8)
  have hpos : valuation_int_part (term_hjnnub D S.base_valuation b) = 0 :=
    div_zero_valuation_equivalence_properties (mul_zero_valuation_equivalence_properties (pow_zero_valuation_equivalence_properties hep 4) (pow_zero_valuation_equivalence_properties hnb 2))
      (mul_zero_valuation_equivalence_properties (pow_zero_valuation_equivalence_properties hem 4)
        (max_zero_valuation_equivalence_properties hnb (mul_zero_valuation_equivalence_properties (hw _) (pow_zero_valuation_equivalence_properties hem 8))))
  have hz : valuation_int_part (def_valuation_family_main_theorem_10 D S.base_valuation S.δ0 b) = 0 := by
    unfold def_valuation_family_main_theorem_10
    refine max_zero_valuation_equivalence_properties (max_zero_valuation_equivalence_properties (pow_zero_valuation_equivalence_properties
      (mul_zero_valuation_equivalence_properties hnn hep) 2) hpos) ?_
    split_ifs
    · exact pow_zero_valuation_equivalence_properties (hw _) 2
    · simp [valuation_int_part]
  have hr : valuation_int_part ((S.base_valuation 2 * (term_qmmesj S.base_valuation b * pair_sup D S.base_valuation b) ^ 2) ^ 2) = 0 :=
    pow_zero_valuation_equivalence_properties (mul_zero_valuation_equivalence_properties (hw _) (pow_zero_valuation_equivalence_properties
      (mul_zero_valuation_equivalence_properties hem hep) 2)) 2
  have hp : pairwise_wronskian D b 0 1 ≠ 0 := hb.coprime_quadruple_derivative_nonzero 0 1 (by decide)
  have nz : def_valuation_family_main_theorem_10 D S.base_valuation S.δ0 b ≠ 0 := by
    have h1 : (cross_pair_norm D S.base_valuation b * pair_sup D S.base_valuation b) ^ 2 ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero (nonzero_under_conditions_2 D _ b (hb.ne 0) hp)
        (nonzero_under_conditions D _ b (hb.ne 0) hp))
    have h2 : (cross_pair_norm D S.base_valuation b * pair_sup D S.base_valuation b) ^ 2 ≤ def_valuation_family_main_theorem_10 D S.base_valuation S.δ0 b := by
      unfold def_valuation_family_main_theorem_10; exact le_max_of_le_left (le_max_left _ _)
    exact fun e => h1 (le_antisymm (e ▸ h2) zero_le)
  have galois_topology_filter : (S.base_valuation 2 * (term_qmmesj S.base_valuation b * pair_sup D S.base_valuation b) ^ 2) ^ 2 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero ((Valuation.ne_zero_iff _).mpr two_ne_zero)
      (pow_ne_zero _ (mul_ne_zero (nonzero_when_first_nonzero_2 _ b (hb.ne 0))
        (nonzero_under_conditions D _ b (hb.ne 0) hp))))
  exact eq_of_val_and_v_eq nz galois_topology_filter h (hz.trans hr.symm)

def inductive_hypothesis_max_valuation_equality : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (d : S.Dir) (q : Fin 3 × Bool) (t0 : Bool), uniform_shift_bound_section_bundle_quotient → Choice → choice_nonvanishing → z ^ 8 = -1 →
    sub_equiv_inductive D a → height_bounded_by S a (algebraMap K F z) X →
    def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) (q.1, t0)) →
    def_valuation_family_main_theorem_10 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) (q.1, t0)) =
      (S.base_valuation 2 * (term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) (q.1, t0)) *
        pair_sup D S.base_valuation (permuted_b a (algebraMap K F z) (q.1, t0))) ^ 2) ^ 2 →
    def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q) →
    ¬ le_bound_one_quarter D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q) →
    log_cubed_bound (def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q)) =
      log_cubed_bound ((S.w d 2 * (term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) q) *
        pair_sup D (S.w d) (permuted_b a (algebraMap K F z) q)) ^ 2) ^ 2) →
    log_cubed_bound (max (sup_of_transformed_values D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q)) (S.base_valuation 2 * X)) =
      log_cubed_bound (max (cross_pair_norm D (S.w d) (permuted_b a (algebraMap K F z) q) *
        pair_sup D (S.w d) (permuted_b a (algebraMap K F z) q)) (S.base_valuation 2 * X))

theorem max_valuation_equality_from_inductive_hypothesis (construction_bound : inductive_hypothesis_max_valuation_equality) (hR : uniform_shift_bound_section_bundle_quotient) (hC : Choice) (hT : choice_nonvanishing)
    {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (hB : height_bounded_by S a (algebraMap K F z) X) (d : S.Dir)
    (h0 : ∃ q, def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q))
    (bilinear_sum_eq : ¬ ((∃ q, def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q) ∧
        le_bound_one_quarter D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q)) ↔
      (∃ q, def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q) ∧
        le_bound_one_quarter D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q)))) :
    log_cubed_bound (max (case_split_companion_value D (S.w d) (S.δ d) a (algebraMap K F z)) (S.base_valuation 2 * X)) =
      log_cubed_bound (max (case_split_companion_value D S.base_valuation S.δ0 a (algebraMap K F z)) (S.base_valuation 2 * X)) := by
  set ζ := algebraMap K F z with h_zeta_def
  have hζ : ζ ^ 8 = -1 := by rw [h_zeta_def, ← map_pow, hz, map_neg, map_one]
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h_derivation_kernel : S.w d 2 < 1 := by rw [derivation_w_two_eq S d]; exact S.small
  have valuation_compat_2 := hC K F D S.base_valuation S.δ0 a ζ S.small S.alpha_idempotent_on_projection hζ hs
  have h_finrank_bound_2 := hC K F D (S.w d) (S.δ d) a ζ h_derivation_kernel (S.ap d) hζ hs
  have valuation_subring_integral_2 := hT K F D S a z X hz hs
  obtain ⟨⟨i0, t0⟩, zero_character_bounded_denominator⟩ := h0
  obtain ⟨s1, hs1⟩ := (valuation_subring_integral_2.2 d).2.2 i0 ⟨t0, zero_character_bounded_denominator⟩
  have e0 := ((valuation_compat_2 (i0, t0)).2 zero_character_bounded_denominator).2.1
  have exists_z_n_satisfying_condition := ((h_finrank_bound_2 (i0, s1)).2 hs1).2.1
  have x0 := ((valuation_compat_2 (i0, t0)).2 zero_character_bounded_denominator).1
  have x_divides_polynomial_minus_constant_term := ((h_finrank_bound_2 (i0, s1)).2 hs1).1
  rw [existence_equivalence_for hC S.base_valuation S.δ0 a ζ S.small S.alpha_idempotent_on_projection hζ hs i0 t0 zero_character_bounded_denominator,
    existence_equivalence_for hC (S.w d) (S.δ d) a ζ h_derivation_kernel (S.ap d) hζ hs i0 s1 hs1] at bilinear_sum_eq
  unfold le_bound_one_quarter at bilinear_sum_eq
  have h_sc_ne_zero : sub_equiv_inductive D (permuted_b a ζ (i0, t0)) := (valuation_compat_2 (i0, t0)).1
  have sub_equiv_inductive_3 : sub_equiv_inductive D (permuted_b a ζ (i0, s1)) := (h_finrank_bound_2 (i0, s1)).1
  have zmod_q_independence : log_cubed_bound (def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) (permuted_b a ζ (i0, s1))) =
      log_cubed_bound (def_valuation_family_main_theorem_10 D S.base_valuation S.δ0 (permuted_b a ζ (i0, t0))) := by
    rw [← x0, ← x_divides_polynomial_minus_constant_term]; exact (valuation_subring_integral_2.2 d).2.1
  have h_def_valuation_ne_zero : def_valuation_family_main_theorem_10 D S.base_valuation S.δ0 (permuted_b a ζ (i0, t0)) ≠ 0 := x0 ▸ valuation_subring_integral_2.1
  have valuation_family_nonzero : def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) (permuted_b a ζ (i0, s1)) ≠ 0 := x_divides_polynomial_minus_constant_term ▸ (valuation_subring_integral_2.2 d).1
  have sZ := valuation_eq_implies_order_relation valuation_family_nonzero h_def_valuation_ne_zero zmod_q_independence
  have lem : log_cubed_bound (term_qmmesj (S.w d) (permuted_b a ζ (i0, s1))) = log_cubed_bound (term_qmmesj S.base_valuation (permuted_b a ζ (i0, t0))) := by
    by_cases hst : s1 = t0
    · rw [hst]; exact (respects_equiv_3 (derivation_w_equiv S d) _).2
    · have bool_pair_coefficient_map : permuted_b a ζ (i0, s1) = swap_last_two (permuted_b a ζ (i0, t0)) :=
        bool_flip_is a ζ i0 t0 s1 (Ne.symm hst)
      have bool_pair_y_evaluation : permuted_b a ζ (i0, t0) = swap_last_two (permuted_b a ζ (i0, s1)) :=
        bool_flip_is a ζ i0 s1 t0 hst
      have key : term_qmmesj S.base_valuation (permuted_b a ζ (i0, t0)) = 1 ∧ term_qmmesj S.base_valuation (permuted_b a ζ (i0, s1)) = 1 := by
        by_cases hl : term_qmmesj S.base_valuation (permuted_b a ζ (i0, t0)) < 1
        · exfalso
          have h_log_nonneg_7 := small_valuation_transfer_between_valuations S d _ hl
          by_cases hl' : term_qmmesj (S.w d) (permuted_b a ζ (i0, s1)) < 1
          · exact hst (congrArg Prod.snd (unique_small_transformed_vector_index (S.w d) a ζ hζ hs (i0, s1) (i0, t0) hl' h_log_nonneg_7))
          · have r := hs1
            rw [def_valuation_family_main_theorem_9, if_neg hl', ← bool_pair_y_evaluation] at r
            rw [r.1] at h_log_nonneg_7
            exact lt_irrefl 1 h_log_nonneg_7
        · have r := zero_character_bounded_denominator
          rw [def_valuation_family_main_theorem_9, if_neg hl, ← bool_pair_coefficient_map] at r
          exact ⟨le_antisymm (le_one_valuation_equivalence_properties _ _) (not_lt.mp hl), r.1⟩
      rw [(respects_equiv_3 (derivation_w_equiv S d) _).2, key.1, key.2]
  have nat_pow_monotone_approximation_exponent_transfer : log_cubed_bound (pair_sup D (S.w d) (permuted_b a ζ (i0, s1))) = log_cubed_bound (pair_sup D S.base_valuation (permuted_b a ζ (i0, t0))) := by
    rw [(equiv_3 D (derivation_w_equiv S d) _).2, independent_of_bool D S.base_valuation a ζ i0 s1 t0]
  have bounded_approximation_holds_transfer_approximation := nonzero_when_first_nonzero_2 S.base_valuation _ (h_sc_ne_zero.ne 0)
  have h_def_eq_one_2 := nonzero_when_first_nonzero_2 (S.w d) _ (sub_equiv_inductive_3.ne 0)
  have h_val_bound_31 := nonzero_under_conditions D S.base_valuation _ (h_sc_ne_zero.ne 0) (h_sc_ne_zero.coprime_quadruple_derivative_nonzero 0 1 (by decide))
  have h_nonzero_under_cond := nonzero_under_conditions D (S.w d) _ (sub_equiv_inductive_3.ne 0) (sub_equiv_inductive_3.coprime_quadruple_derivative_nonzero 0 1 (by decide))
  have kronecker_norm_sup : S.base_valuation 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have s2 : equiv_valuation_valuation_equivalence_properties (S.w d 2) (S.base_valuation 2) := by rw [derivation_w_two_eq S d]; exact equiv_valuation_valuation_equivalence_properties.Le_refl _
  have norm_at_infty := (s2.mul (((valuation_eq_implies_order_relation h_def_eq_one_2 bounded_approximation_holds_transfer_approximation lem).mul
    (valuation_eq_implies_order_relation h_nonzero_under_cond h_val_bound_31 nat_pow_monotone_approximation_exponent_transfer)).pow 2)).pow 2
  have h_kronecker_ne_zero_5 : (S.base_valuation 2 * (term_qmmesj S.base_valuation (permuted_b a ζ (i0, t0)) * pair_sup D S.base_valuation (permuted_b a ζ (i0, t0))) ^ 2) ^ 2 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero kronecker_norm_sup (pow_ne_zero _ (mul_ne_zero bounded_approximation_holds_transfer_approximation h_val_bound_31)))
  have approximation_extension_with_vanishing : log_cubed_bound (def_valuation_family_main_theorem_10 D S.base_valuation S.δ0 (permuted_b a ζ (i0, t0))) =
      log_cubed_bound ((S.base_valuation 2 * (term_qmmesj S.base_valuation (permuted_b a ζ (i0, t0)) * pair_sup D S.base_valuation (permuted_b a ζ (i0, t0))) ^ 2) ^ 2) := by
    rcases lt_trichotomy (log_cubed_bound (def_valuation_family_main_theorem_10 D S.base_valuation S.δ0 (permuted_b a ζ (i0, t0))))
      (log_cubed_bound ((S.base_valuation 2 * (term_qmmesj S.base_valuation (permuted_b a ζ (i0, t0)) * pair_sup D S.base_valuation (permuted_b a ζ (i0, t0))) ^ 2) ^ 2)) with
      l | l | l
    · exact absurd (iff_of_true (gamma_lt_via_norm h_kronecker_ne_zero_5 l).le (lt_of_equiv_and_val_lt sZ.symm norm_at_infty.symm h_kronecker_ne_zero_5 l).le) bilinear_sum_eq
    · exact l
    · exact absurd (iff_of_false (not_le.mpr (gamma_lt_via_norm h_def_valuation_ne_zero l))
        (not_le.mpr (lt_of_equiv_and_val_lt norm_at_infty.symm sZ.symm h_def_valuation_ne_zero l))) bilinear_sum_eq
  have h_kronecker_bound_7 : log_cubed_bound (def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) (permuted_b a ζ (i0, s1))) =
      log_cubed_bound ((S.w d 2 * (term_qmmesj (S.w d) (permuted_b a ζ (i0, s1)) * pair_sup D (S.w d) (permuted_b a ζ (i0, s1))) ^ 2) ^ 2) := by
    rw [zmod_q_independence, approximation_extension_with_vanishing, norm_at_infty.2]
  have pair_zero_eq_encode_decode_state : log_cubed_bound (max (case_split_companion_value D S.base_valuation S.δ0 a ζ) (S.base_valuation 2 * X)) =
      log_cubed_bound (max (cross_pair_norm D S.base_valuation (permuted_b a ζ (i0, t0)) * pair_sup D S.base_valuation (permuted_b a ζ (i0, t0))) (S.base_valuation 2 * X)) := by
    rw [e0, case_split_valuation_equivalence_properties]
    split_ifs with hd
    · rfl
    · exact absurd (le_of_eq (valuation_eq_implies_exact_equality S _ h_sc_ne_zero approximation_extension_with_vanishing)) hd
  have fd : log_cubed_bound (max (case_split_companion_value D (S.w d) (S.δ d) a ζ) (S.base_valuation 2 * X)) =
      log_cubed_bound (max (cross_pair_norm D (S.w d) (permuted_b a ζ (i0, s1)) * pair_sup D (S.w d) (permuted_b a ζ (i0, s1))) (S.base_valuation 2 * X)) := by
    rw [exists_z_n_satisfying_condition, case_split_valuation_equivalence_properties]
    split_ifs with hd
    · rfl
    · exact construction_bound K F D S a z X d (i0, s1) t0 hR hC hT hz hs hB zero_character_bounded_denominator
        (valuation_eq_implies_exact_equality S _ h_sc_ne_zero approximation_extension_with_vanishing) hs1 hd h_kronecker_bound_7
  rw [fd, pair_zero_eq_encode_decode_state]
  exact valuation_max_eq_of_equiv (derivation_product_equality_across_valuations S a ζ d i0 s1 t0)

namespace derivation_valuation_bounds_2

def transformed_tuple_def {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : Fin 3 → F :=
  ![def_valuation_family_main_theorem_4 D δ b, def_valuation_family_main_theorem_5 D δ ![b 0, b 2, b 1, b 3], def_valuation_family_main_theorem_5 D δ b]

def good_tuple_conditions_derivation_valuation_bounds_4 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) : Prop :=
  sub_equiv_inductive D b ∧ (∀ i, w (b i) = norm_sup w b) ∧ term_ajacic w b ≤ w 4 ∧ cross_pair_norm D w b ≤ w 2 * pair_sup D w b ∧
    def_valuation_family_main_theorem_8 D w δ b ≤ w 2 * pair_sup D w b

theorem order_preserving_under_equiv {x y x' y' : Γ} (hx : equiv_valuation_valuation_equivalence_properties x x') (hy : equiv_valuation_valuation_equivalence_properties y y') (h0x : valuation_int_part x' = 0)
    (pderiv_ne_zero : valuation_int_part y' = 0) (h : x ≤ y) : x' ≤ y' := by
  by_cases hx0 : x = 0
  · rw [hx.1.mp hx0]; exact zero_le
  have hy0 : y ≠ 0 := fun e => hx0 (le_antisymm (e ▸ h) zero_le)
  have h_nonempty : x' ≠ 0 := mt hx.1.mpr hx0
  have h_valued_nonzero : y' ≠ 0 := mt hy.1.mpr hy0
  have l : log_cubed_bound x' ≤ log_cubed_bound y' := by rw [← hx.2, ← hy.2]; exact valuation_monotone_valuation_equivalence_properties hx0 h
  rcases lt_or_eq_of_le l with l | l
  · exact (gamma_lt_via_norm h_valued_nonzero l).le
  · exact (eq_of_val_and_v_eq h_nonempty h_valued_nonzero l (h0x.trans pderiv_ne_zero.symm)).le

theorem valuation_pow_mul_derivation_valuation_bounds_4 {x : Γ} (hx : x ≠ 0) (n : ℕ) : log_cubed_bound (x ^ n) = n * log_cubed_bound x := by
  induction n with
  | zero =>
    have h1 : (1 : Γ) ≠ 0 := one_ne_zero
    have := first_component_multiplicative h1 h1
    rw [mul_one] at this
    rw [pow_zero]; push_cast; linarith
  | succ n ih => rw [pow_succ, first_component_multiplicative (pow_ne_zero _ hx) hx, ih]; push_cast; ring

theorem valuation_div_sub_derivation_valuation_bounds_4 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : log_cubed_bound (x / y) = log_cubed_bound x - log_cubed_bound y := by
  rw [div_eq_mul_inv, first_component_multiplicative hx (inv_ne_zero hy), component_inv hy]; ring

theorem derivation_valuation_bound_eq {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (b : Fin 4 → F) (hs : sub_equiv_inductive D b)
    (h_hecke_relation_exists : log_cubed_bound (def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) b) =
      log_cubed_bound ((S.w d 2 * (term_qmmesj (S.w d) b * pair_sup D (S.w d) b) ^ 2) ^ 2)) :
    approximation_sequence 2 S.base_valuation (S.δ d) ∧ le_bound_one_quarter D S.base_valuation (S.δ d) b := by
  have hw := S.valuation_int_zero
  have small_norm_equiv := derivation_w_equiv S d
  have ap := S.ap d
  refine ⟨⟨fun g h => ?_, fun g h => ?_, ?_⟩, ?_⟩
  · exact order_preserving_under_equiv (small_norm_equiv _) ((small_norm_equiv _).mul ((small_norm_equiv g).max (small_norm_equiv h))) (hw _)
      (mul_zero_valuation_equivalence_properties (hw _) (max_zero_valuation_equivalence_properties (hw _) (hw _))) (ap.add g h)
  · exact order_preserving_under_equiv (small_norm_equiv _) ((small_norm_equiv _).mul ((small_norm_equiv g).mul (small_norm_equiv h))) (hw _)
      (mul_zero_valuation_equivalence_properties (hw _) (mul_zero_valuation_equivalence_properties (hw _) (hw _))) (ap.mul g h)
  · exact order_preserving_under_equiv (small_norm_equiv _) ((small_norm_equiv _).mul (small_norm_equiv _)) (hw _)
      (mul_zero_valuation_equivalence_properties (hw _) (hw _)) ap.prime
  have hp : pairwise_wronskian D b 0 1 ≠ 0 := hs.coprime_quadruple_derivative_nonzero 0 1 (by decide)
  have he : term_qmmesj S.base_valuation b ≠ 0 := nonzero_when_first_nonzero_2 _ b (hs.ne 0)
  have hpz : pair_sup D S.base_valuation b ≠ 0 := nonzero_under_conditions D _ b (hs.ne 0) hp
  have hnA : norm_sup S.base_valuation b ≠ 0 := nonzero_when_first_nonzero _ b (hs.ne 0)
  have hn : term_ajacic S.base_valuation b ≠ 0 :=
    div_ne_zero ((Valuation.ne_zero_iff _).mpr (sub_ne_zero.mpr hs.off.1)) (pow_ne_zero _ hnA)
  have exists_lift_with_decomposition : S.base_valuation 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have h2 : S.base_valuation 2 < 1 := by simpa using S.small
  have main_auxiliary_existence_polynomial_coefficient_bounds_approxima : log_cubed_bound (1 : Γ) = 0 := by
    have h1 : (1 : Γ) ≠ 0 := one_ne_zero
    have := first_component_multiplicative h1 h1
    rw [mul_one] at this; linarith
  have one_le_I1 : valuation_int_part (1 : Γ) = 0 := by simpa using hw 1
  have limit_commutator_implies_centralization : log_cubed_bound (S.base_valuation 2) < 0 := main_auxiliary_existence_polynomial_coefficient_bounds_approxima ▸ valuation_strict_mono_under_equal_image exists_lift_with_decomposition (hw _) one_le_I1 h2
  have torsion_setup_w_four_eq_zero : S.base_valuation 4 = S.base_valuation 2 * S.base_valuation 2 := by rw [← map_mul]; norm_num
  have h_lift_decomposition : S.base_valuation 4 ≠ 0 := torsion_setup_w_four_eq_zero ▸ mul_ne_zero exists_lift_with_decomposition exists_lift_with_decomposition
  have log_cubed_delta : log_cubed_bound (S.base_valuation 4) = 2 * log_cubed_bound (S.base_valuation 2) := by rw [torsion_setup_w_four_eq_zero, first_component_multiplicative exists_lift_with_decomposition exists_lift_with_decomposition]; ring
  have h_exp_nonneg : term_qmmesj S.base_valuation b ^ 8 ≠ 0 := pow_ne_zero _ he
  have hep : term_qmmesj S.base_valuation b * pair_sup D S.base_valuation b ≠ 0 := mul_ne_zero he hpz
  have norm_at_infty : equiv_valuation_valuation_equivalence_properties ((S.w d 2 * (term_qmmesj (S.w d) b * pair_sup D (S.w d) b) ^ 2) ^ 2)
      ((S.base_valuation 2 * (term_qmmesj S.base_valuation b * pair_sup D S.base_valuation b) ^ 2) ^ 2) :=
    ((small_norm_equiv 2).mul (((respects_equiv_3 small_norm_equiv b).mul (equiv_3 D small_norm_equiv b)).pow 2)).pow 2
  have galois_topology_filter : (S.base_valuation 2 * (term_qmmesj S.base_valuation b * pair_sup D S.base_valuation b) ^ 2) ^ 2 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero exists_lift_with_decomposition (pow_ne_zero _ hep))
  have kernel_nonzero_3 : log_cubed_bound (term_ajacic S.base_valuation b) ≠ log_cubed_bound (term_qmmesj S.base_valuation b ^ 8) := by
    intro e
    have h_max_ne_zero : max (term_ajacic S.base_valuation b) (S.base_valuation 4 * term_qmmesj S.base_valuation b ^ 8) ≠ 0 :=
      fun z => hn (le_antisymm (z ▸ le_max_left _ _) zero_le)
    have h_deriv_on_ratfunc : log_cubed_bound (max (term_ajacic S.base_valuation b) (S.base_valuation 4 * term_qmmesj S.base_valuation b ^ 8)) = log_cubed_bound (term_ajacic S.base_valuation b) := by
      rw [valuation_max_valuation_equivalence_properties hn (mul_ne_zero h_lift_decomposition h_exp_nonneg), first_component_multiplicative h_lift_decomposition h_exp_nonneg, log_cubed_delta, ← e]
      exact max_eq_left (by linarith)
    have delta_index_ne_zero : term_hjnnub D S.base_valuation b ≠ 0 :=
      div_ne_zero (mul_ne_zero (pow_ne_zero _ hpz) (pow_ne_zero _ hn))
        (mul_ne_zero (pow_ne_zero _ he) h_max_ne_zero)
    have linear_poly_t : log_cubed_bound (term_hjnnub D S.base_valuation b) = 4 * log_cubed_bound (term_qmmesj S.base_valuation b) + 4 * log_cubed_bound (pair_sup D S.base_valuation b) := by
      unfold term_hjnnub
      rw [valuation_div_sub_derivation_valuation_bounds_4 (mul_ne_zero (pow_ne_zero _ hpz) (pow_ne_zero _ hn))
          (mul_ne_zero (pow_ne_zero _ he) h_max_ne_zero),
        first_component_multiplicative (pow_ne_zero _ hpz) (pow_ne_zero _ hn), first_component_multiplicative (pow_ne_zero _ he) h_max_ne_zero, h_deriv_on_ratfunc,
        valuation_pow_mul_derivation_valuation_bounds_4 hpz, valuation_pow_mul_derivation_valuation_bounds_4 hn, valuation_pow_mul_derivation_valuation_bounds_4 he]
      rw [valuation_pow_mul_derivation_valuation_bounds_4 he] at e
      push_cast at e ⊢; linarith
    have lR : log_cubed_bound ((S.base_valuation 2 * (term_qmmesj S.base_valuation b * pair_sup D S.base_valuation b) ^ 2) ^ 2) =
        2 * log_cubed_bound (S.base_valuation 2) + 4 * log_cubed_bound (term_qmmesj S.base_valuation b) + 4 * log_cubed_bound (pair_sup D S.base_valuation b) := by
      rw [valuation_pow_mul_derivation_valuation_bounds_4 (mul_ne_zero exists_lift_with_decomposition (pow_ne_zero _ hep)),
        first_component_multiplicative exists_lift_with_decomposition (pow_ne_zero _ hep),
        valuation_pow_mul_derivation_valuation_bounds_4 hep, first_component_multiplicative he hpz]
      push_cast; ring
    have subtype_s_mem_T := respects_equiv_2 D small_norm_equiv b
    have h_divides : term_hjnnub D (S.w d) b ≤ def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) b := by
      unfold def_valuation_family_main_theorem_10; exact le_max_of_le_left (le_max_right _ _)
    have l := valuation_monotone_valuation_equivalence_properties (mt subtype_s_mem_T.1.mp delta_index_ne_zero) h_divides
    rw [subtype_s_mem_T.2, h_hecke_relation_exists, norm_at_infty.2, linear_poly_t, lR] at l
    linarith
  have hE : equiv_valuation_valuation_equivalence_properties (if term_ajacic (S.w d) b < term_qmmesj (S.w d) b ^ 8 then S.w d (def_valuation_family_main_theorem_3 D (S.δ d) b) ^ 2 else 0)
      (if term_ajacic S.base_valuation b < term_qmmesj S.base_valuation b ^ 8 then S.base_valuation (def_valuation_family_main_theorem_3 D (S.δ d) b) ^ 2 else 0) := by
    have snoc_extend := respects_equiv small_norm_equiv b
    have exists_r_remainder_identity := (respects_equiv_3 small_norm_equiv b).pow 8
    rcases lt_or_gt_of_ne kernel_nonzero_3 with l | l
    · rw [if_pos (lt_of_equiv_and_val_lt snoc_extend.symm exists_r_remainder_identity.symm h_exp_nonneg l), if_pos (gamma_lt_via_norm h_exp_nonneg l)]
      exact (small_norm_equiv _).pow 2
    · rw [if_neg (not_lt.mpr (lt_of_equiv_and_val_lt exists_r_remainder_identity.symm snoc_extend.symm hn l).le),
        if_neg (not_lt.mpr (gamma_lt_via_norm hn l).le)]
      exact equiv_valuation_valuation_equivalence_properties.Le_refl 0
  have sZ : equiv_valuation_valuation_equivalence_properties (def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) b) (def_valuation_family_main_theorem_10 D S.base_valuation (S.δ d) b) := by
    unfold def_valuation_family_main_theorem_10
    exact ((((equiv_4 D small_norm_equiv b).mul (equiv_3 D small_norm_equiv b)).pow 2).max (respects_equiv_2 D small_norm_equiv b)).max hE
  have hA : valuation_int_part (norm_sup S.base_valuation b) = 0 := finset_sup_zero_valuation_equivalence_properties _ fun i _ => hw _
  have hnn : valuation_int_part (cross_pair_norm D S.base_valuation b) = 0 :=
    div_zero_valuation_equivalence_properties (max_zero_valuation_equivalence_properties (hw _) (hw _)) (pow_zero_valuation_equivalence_properties hA 2)
  have h_pow_pos_2 : valuation_int_part (pair_sup D S.base_valuation b) = 0 :=
    div_zero_valuation_equivalence_properties (finset_sup_zero_valuation_equivalence_properties _ fun i _ => hw _) (pow_zero_valuation_equivalence_properties hA 2)
  have hem : valuation_int_part (term_qmmesj S.base_valuation b) = 0 := div_zero_valuation_equivalence_properties (max_zero_valuation_equivalence_properties (hw _) (hw _)) hA
  have hnb : valuation_int_part (term_ajacic S.base_valuation b) = 0 := div_zero_valuation_equivalence_properties (hw _) (pow_zero_valuation_equivalence_properties hA 8)
  have hpos : valuation_int_part (term_hjnnub D S.base_valuation b) = 0 :=
    div_zero_valuation_equivalence_properties (mul_zero_valuation_equivalence_properties (pow_zero_valuation_equivalence_properties h_pow_pos_2 4) (pow_zero_valuation_equivalence_properties hnb 2))
      (mul_zero_valuation_equivalence_properties (pow_zero_valuation_equivalence_properties hem 4)
        (max_zero_valuation_equivalence_properties hnb (mul_zero_valuation_equivalence_properties (hw _) (pow_zero_valuation_equivalence_properties hem 8))))
  have hz : valuation_int_part (def_valuation_family_main_theorem_10 D S.base_valuation (S.δ d) b) = 0 := by
    unfold def_valuation_family_main_theorem_10
    refine max_zero_valuation_equivalence_properties (max_zero_valuation_equivalence_properties (pow_zero_valuation_equivalence_properties
      (mul_zero_valuation_equivalence_properties hnn h_pow_pos_2) 2) hpos) ?_
    split_ifs
    · exact pow_zero_valuation_equivalence_properties (hw _) 2
    · simp [valuation_int_part]
  have hr : valuation_int_part ((S.base_valuation 2 * (term_qmmesj S.base_valuation b * pair_sup D S.base_valuation b) ^ 2) ^ 2) = 0 :=
    pow_zero_valuation_equivalence_properties (mul_zero_valuation_equivalence_properties (hw _) (pow_zero_valuation_equivalence_properties
      (mul_zero_valuation_equivalence_properties hem h_pow_pos_2) 2)) 2
  have nz : def_valuation_family_main_theorem_10 D S.base_valuation (S.δ d) b ≠ 0 := by
    have h1 : (cross_pair_norm D S.base_valuation b * pair_sup D S.base_valuation b) ^ 2 ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero (nonzero_under_conditions_2 D _ b (hs.ne 0) hp) hpz)
    have h3 : (cross_pair_norm D S.base_valuation b * pair_sup D S.base_valuation b) ^ 2 ≤ def_valuation_family_main_theorem_10 D S.base_valuation (S.δ d) b := by
      unfold def_valuation_family_main_theorem_10; exact le_max_of_le_left (le_max_left _ _)
    exact fun e => h1 (le_antisymm (e ▸ h3) zero_le)
  unfold le_bound_one_quarter
  exact le_of_eq (eq_of_val_and_v_eq nz galois_topology_filter (by rw [← sZ.2, h_hecke_relation_exists, norm_at_infty.2]) (hz.trans hr.symm))

theorem derivation_valuation_bound_eq_variant {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    [CharZero F] (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (b : Fin 4 → F) (hs : sub_equiv_inductive D b)
    (h_hecke_relation_exists : log_cubed_bound (def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) b) =
      log_cubed_bound ((S.w d 2 * (term_qmmesj (S.w d) b * pair_sup D (S.w d) b) ^ 2) ^ 2)) :
    approximation_sequence 2 S.base_valuation (S.δ d) ∧ le_bound_one_quarter D S.base_valuation (S.δ d) b :=
  derivation_valuation_bound_eq S d b hs h_hecke_relation_exists

theorem derivation_index_permutation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) (k : Fin 4) :
    three_by_three_determinant_minor D (swap_last_two b) (δ ∘ swap_last_two b) k = three_by_three_determinant_minor D b (δ ∘ b) (cyclic_shift_perm k) := by
  fin_cases k <;>
    simp [three_by_three_determinant_minor, Matrix.det_fin_three, swap_last_two, cyclic_shift_perm, Fin.succAbove] <;> ring

theorem valuation_derivation_invariant_under_perm {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) :
    def_valuation_family_main_theorem_8 D w δ (swap_last_two b) = def_valuation_family_main_theorem_8 D w δ b := by
  have h : extended_model D w δ (swap_last_two b) = fun k => extended_model D w δ b (cyclic_shift_perm k) := by
    funext k
    unfold extended_model scaled_cross_difference
    rw [invariant_under_valuation_equivalence_properties, derivation_index_permutation]
  unfold def_valuation_family_main_theorem_8
  rw [h]
  exact finset_sup_equiv_invariant cyclic_shift_perm (extended_model D w δ b)

theorem valuation_order_invariant_under_perm {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) : term_ajacic w (swap_last_two b) = term_ajacic w b := by
  have h : diff_eighth_powers (swap_last_two b) = diff_eighth_powers b := by
    show b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8
    linear_combination -hb
  unfold term_ajacic
  rw [invariant_under_valuation_equivalence_properties, h]

theorem derivation_valuation_order_invariant_under_perm {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) :
    cross_pair_norm D w (swap_last_two b) = cross_pair_norm D w b := by
  unfold cross_pair_norm
  rw [invariant_under_valuation_equivalence_properties, max_comm]
  rfl

theorem le_of_valuation_le_with_zero_invariant {x y : Γ} (hy : y ≠ 0) (hypothesis_2 : valuation_int_part x = 0) (h_y_ge_o : valuation_int_part y = 0)
    (h : log_cubed_bound x ≤ log_cubed_bound y) : x ≤ y := by
  by_cases hx : x = 0
  · rw [hx]; exact zero_le
  rcases h.lt_or_eq with l | l
  · exact (gamma_lt_via_norm hy l).le
  · exact (eq_of_val_and_v_eq hx hy l (hypothesis_2.trans h_y_ge_o.symm)).le

theorem derivation_valuation_dichotomy_derivation_valuation_bounds_4 (hC : Choice) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K)
    (d : S.Dir) (q : Fin 3 × Bool) (t0 : Bool) (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a)
    (h0 : def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) (q.1, t0)))
    (hd : def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q)) :
    (term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) = 1 ∧
                 def_valuation_family_main_theorem_9 D S.base_valuation (S.δ d) (permuted_b a (algebraMap K F z) q)) ∨
      (term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1 ∧
        def_valuation_family_main_theorem_6 D S.base_valuation (permuted_b a (algebraMap K F z) q) <
          term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) * pair_sup D S.base_valuation (permuted_b a (algebraMap K F z) q) ∧
        extended_model D S.base_valuation (S.δ d) (permuted_b a (algebraMap K F z) q) 2 ≤
          term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) * pair_sup D S.base_valuation (permuted_b a (algebraMap K F z) q)) := by
  set ζ := algebraMap K F z with h_zeta_def
  have hζ : ζ ^ 8 = -1 := by rw [h_zeta_def, ← map_pow, hz, map_neg, map_one]
  obtain ⟨i, t⟩ := q
  dsimp only at h0 ⊢
  have valuation_compat_2 := hC K F D S.base_valuation S.δ0 a ζ S.small S.alpha_idempotent_on_projection hζ hs
  have quadratic_form_bound_by_rank : sub_equiv_inductive D (permuted_b a ζ (i, t)) := (valuation_compat_2 (i, t)).1
  have h_eval_sum_ne_zero_2 : sub_equiv_inductive D (permuted_b a ζ (i, t0)) := (valuation_compat_2 (i, t0)).1
  have h_poly_coeff_nonneg : valuation_int_part (norm_sup S.base_valuation (permuted_b a ζ (i, t))) = 0 := finset_sup_zero_valuation_equivalence_properties _ fun j _ => S.valuation_int_zero _
  have bounded_approximation_holds_transfer_approximation := nonzero_when_first_nonzero_2 S.base_valuation _ (quadratic_form_bound_by_rank.ne 0)
  have h_val_bound_31 := nonzero_under_conditions D S.base_valuation _ (quadratic_form_bound_by_rank.ne 0) (quadratic_form_bound_by_rank.coprime_quadruple_derivative_nonzero 0 1 (by decide))
  have h_norm_ne_zero_3 := nonzero_when_first_nonzero S.base_valuation _ (quadratic_form_bound_by_rank.ne 0)
  by_cases hl : term_qmmesj S.base_valuation (permuted_b a ζ (i, t)) < 1
  · right
    have h_norm_sq_nonneg : t = t0 := by
      by_contra h_norm_sq_nonneg
      have fl : permuted_b a ζ (i, t0) = swap_last_two (permuted_b a ζ (i, t)) := bool_flip_is a ζ i t t0 h_norm_sq_nonneg
      by_cases h_last_bound : term_qmmesj S.base_valuation (permuted_b a ζ (i, t0)) < 1
      · exact h_norm_sq_nonneg (congrArg Prod.snd (unique_small_transformed_vector_index S.base_valuation a ζ hζ hs (i, t) (i, t0) hl h_last_bound))
      · have r := h0
        rw [def_valuation_family_main_theorem_9, if_neg h_last_bound, fl, involutive_valuation_equivalence_properties] at r
        rw [r.1] at hl
        exact lt_irrefl 1 hl
    subst h_norm_sq_nonneg
    have sum_three_permuted_u_equals_one := h0
    rw [def_valuation_family_main_theorem_9, if_pos hl] at sum_three_permuted_u_equals_one
    have h_log_nonneg_7 := small_valuation_transfer_between_valuations S d _ hl
    have reindex_multiset_element := hd
    rw [def_valuation_family_main_theorem_9, if_pos h_log_nonneg_7] at reindex_multiset_element
    refine ⟨hl, sum_three_permuted_u_equals_one.1, ?_⟩
    by_cases hm : extended_model D S.base_valuation (S.δ d) (permuted_b a ζ (i, t)) 2 = 0
    · rw [hm]; exact zero_le
    have char_coeff_map_range := respects_equiv_valuation_equivalence_properties_4 D (derivation_w_equiv S d) (S.δ d) (permuted_b a ζ (i, t)) 2
    have exists_r_remainder_identity := (respects_equiv_3 (derivation_w_equiv S d) (permuted_b a ζ (i, t))).mul
      (equiv_3 D (derivation_w_equiv S d) (permuted_b a ζ (i, t)))
    have h_half_dim : extended_model D (S.w d) (S.δ d) (permuted_b a ζ (i, t)) 2 ≠ 0 := mt char_coeff_map_range.1.mp hm
    have l := valuation_monotone_valuation_equivalence_properties h_half_dim reindex_multiset_element.2.le
    rw [char_coeff_map_range.2, exists_r_remainder_identity.2] at l
    exact le_of_valuation_le_with_zero_invariant (mul_ne_zero bounded_approximation_holds_transfer_approximation h_val_bound_31)
      (div_zero_valuation_equivalence_properties (S.valuation_int_zero _) (pow_zero_valuation_equivalence_properties h_poly_coeff_nonneg 3))
      (mul_zero_valuation_equivalence_properties (div_zero_valuation_equivalence_properties (max_zero_valuation_equivalence_properties (S.valuation_int_zero _) (S.valuation_int_zero _)) h_poly_coeff_nonneg)
        (div_zero_valuation_equivalence_properties (finset_sup_zero_valuation_equivalence_properties _ fun j _ => S.valuation_int_zero _) (pow_zero_valuation_equivalence_properties h_poly_coeff_nonneg 2)))
      l
  · left
    have he : term_qmmesj S.base_valuation (permuted_b a ζ (i, t)) = 1 := le_antisymm (le_one_valuation_equivalence_properties _ _) (not_lt.mp hl)
    refine ⟨he, ?_⟩
    have h_last_bound : ¬ term_qmmesj S.base_valuation (permuted_b a ζ (i, t0)) < 1 := by
      by_cases h_norm_sq_nonneg : t = t0
      · rw [← h_norm_sq_nonneg]; exact hl
      intro h_last_bound
      have fl : permuted_b a ζ (i, t0) = swap_last_two (permuted_b a ζ (i, t)) := bool_flip_is a ζ i t t0 h_norm_sq_nonneg
      have h_log_nonneg_7 := small_valuation_transfer_between_valuations S d _ h_last_bound
      by_cases hl' : term_qmmesj (S.w d) (permuted_b a ζ (i, t)) < 1
      · exact h_norm_sq_nonneg (congrArg Prod.snd (unique_small_transformed_vector_index (S.w d) a ζ hζ hs (i, t) (i, t0) hl' h_log_nonneg_7))
      · have r := hd
        rw [def_valuation_family_main_theorem_9, if_neg hl', ← fl] at r
        rw [r.1] at h_log_nonneg_7
        exact lt_irrefl 1 h_log_nonneg_7
    have sum_three_permuted_u_equals_one := h0
    rw [def_valuation_family_main_theorem_9, if_neg h_last_bound] at sum_three_permuted_u_equals_one
    have P : term_qmmesj S.base_valuation (swap_last_two (permuted_b a ζ (i, t))) = 1 ∧ term_ajacic S.base_valuation (permuted_b a ζ (i, t)) < 1 ∧
        cross_pair_norm D S.base_valuation (permuted_b a ζ (i, t)) < pair_sup D S.base_valuation (permuted_b a ζ (i, t)) ∧
        def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 (permuted_b a ζ (i, t)) < pair_sup D S.base_valuation (permuted_b a ζ (i, t)) := by
      by_cases h_norm_sq_nonneg : t = t0
      · rw [h_norm_sq_nonneg]; exact sum_three_permuted_u_equals_one
      have fl : permuted_b a ζ (i, t) = swap_last_two (permuted_b a ζ (i, t0)) :=
        bool_flip_is a ζ i t0 t (Ne.symm h_norm_sq_nonneg)
      rw [fl, involutive_valuation_equivalence_properties, valuation_order_invariant_under_perm _ _ h_eval_sum_ne_zero_2.eq, derivation_valuation_order_invariant_under_perm,
        invariant_under_valuation_equivalence_properties_2, valuation_derivation_invariant_under_perm]
      exact ⟨le_antisymm (le_one_valuation_equivalence_properties _ _) (not_lt.mp h_last_bound), sum_three_permuted_u_equals_one.2.1, sum_three_permuted_u_equals_one.2.2.1, sum_three_permuted_u_equals_one.2.2.2⟩
    rw [def_valuation_family_main_theorem_9, if_neg hl]
    refine ⟨P.1, P.2.1, P.2.2.1, ?_⟩
    have h_norm_pos_3 : 0 < norm_sup S.base_valuation (permuted_b a ζ (i, t)) ^ 3 :=
      lt_of_le_of_ne zero_le (Ne.symm (pow_ne_zero 3 h_norm_ne_zero_3))
    have hN : 0 < pair_sup D S.base_valuation (permuted_b a ζ (i, t)) * norm_sup S.base_valuation (permuted_b a ζ (i, t)) ^ 3 :=
      lt_of_le_of_ne zero_le (Ne.symm (mul_ne_zero h_val_bound_31 (pow_ne_zero 3 h_norm_ne_zero_3)))
    have z_sub_x_ne_zero : S.base_valuation 8 < 1 := by
      have e : (8 : F) = 2 ^ 3 := by norm_num
      rw [e, map_pow]
      exact pow_lt_one₀ zero_le S.small (by norm_num)
    unfold def_valuation_family_main_theorem_8
    refine (Finset.sup_lt_iff (lt_of_le_of_lt bot_le (lt_of_le_of_ne zero_le (Ne.symm h_val_bound_31)))).mpr
      fun k _ => ?_
    have transition_matrix_existence : extended_model D S.base_valuation S.δ0 (permuted_b a ζ (i, t)) k < pair_sup D S.base_valuation (permuted_b a ζ (i, t)) :=
      lt_of_le_of_lt (Finset.le_sup (f := extended_model D S.base_valuation S.δ0 (permuted_b a ζ (i, t))) (Finset.mem_univ k))
        P.2.2.2
    unfold extended_model at transition_matrix_existence ⊢
    rw [div_lt_iff₀ h_norm_pos_3] at transition_matrix_existence ⊢
    have hsplit : scaled_cross_difference D (S.δ d) (permuted_b a ζ (i, t)) k =
        (scaled_cross_difference D (S.δ d) (permuted_b a ζ (i, t)) k - scaled_cross_difference D S.δ0 (permuted_b a ζ (i, t)) k) +
          scaled_cross_difference D S.δ0 (permuted_b a ζ (i, t)) k := (sub_add_cancel _ _).symm
    rw [hsplit]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ transition_matrix_existence)
    exact lt_of_le_of_lt (dir_difference_valuation_bound_valuation_equivalence_properties S d _ k) (mul_lt_of_lt_one_left hN z_sub_x_ne_zero)

theorem valuation_eighth_power_bound_derivation_valuation_bounds_4 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {N : Γ}
    (hx : w x ≤ N) (hy : w y ≤ N) (hm : max (w x) (w y) = N)
    (hlt : w (x ^ 8 - y ^ 8) < N ^ 8) : w x = N ∧ w y = N := by
  rcases lt_or_eq_of_le hx with hx' | hx'
  · exfalso
    have hy' : w y = N := by
      rcases max_choice (w x) (w y) with h | h
      · rw [h] at hm; exact absurd hm (ne_of_lt hx')
      · rw [h] at hm; exact hm
    have hl : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow, hy']; exact pow_lt_pow_left₀ hx' zero_le (by norm_num)
    have he := Valuation.map_sub_eq_of_lt_right w hl
    rw [he, map_pow, hy'] at hlt
    exact lt_irrefl _ hlt
  · refine ⟨hx', ?_⟩
    rcases lt_or_eq_of_le hy with hy' | hy'
    · exfalso
      have hl : w (y ^ 8) < w (x ^ 8) := by
        rw [map_pow, map_pow, hx']; exact pow_lt_pow_left₀ hy' zero_le (by norm_num)
      have he := Valuation.map_sub_eq_of_lt_left w hl
      rw [he, map_pow, hx'] at hlt
      exact lt_irrefl _ hlt
    · exact hy'

theorem max_valuation_of_tuple {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    norm_sup w b = max (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp
  · have h : ∀ i, w (b i) ≤ norm_sup w b := fun i =>
      Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
    exact max_le (max_le (h 0) (h 1)) (max_le (h 2) (h 3))

theorem derivation_valuation_tuple_bounds {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hs : sub_equiv_inductive D b) (h_intro_hypothesis : le_bound_one_quarter D w δ b) :
    cross_pair_norm D w b ≤ w 2 * term_qmmesj w b ^ 2 * pair_sup D w b ∧ term_ajacic w b ≤ w 4 * term_qmmesj w b ^ 8 ∧
      (term_qmmesj w b < 1 → w (b 2) = norm_sup w b ∧ w (b 3) = norm_sup w b) ∧
      (term_qmmesj w b = 1 → term_qmmesj w (swap_last_two b) = 1 → term_ajacic w b < 1 → ∀ i, w (b i) = norm_sup w b) := by
  have hA : norm_sup w b ≠ 0 := nonzero_when_first_nonzero w b (hs.ne 0)
  have lt_max_right : 0 < norm_sup w b := lt_of_le_of_ne zero_le (Ne.symm hA)
  have hem : term_qmmesj w b ≠ 0 := nonzero_when_first_nonzero_2 w b (hs.ne 0)
  have hep : pair_sup D w b ≠ 0 := nonzero_under_conditions D w b (hs.ne 0) (hs.coprime_quadruple_derivative_nonzero 0 1 (by decide))
  have hbe : diff_eighth_powers b ≠ 0 := sub_ne_zero.mpr hs.off.1
  have hnb : term_ajacic w b ≠ 0 :=
    div_ne_zero ((Valuation.ne_zero_iff w).mpr hbe) (pow_ne_zero 8 hA)
  have hN := max_valuation_of_tuple w b
  have hle : ∀ i, w (b i) ≤ norm_sup w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have h_index_one_expand : diff_eighth_powers b = b 2 ^ 8 - b 3 ^ 8 := by
    unfold diff_eighth_powers; linear_combination hs.eq
  have h4 : w 4 = w 2 ^ 2 := by
    rw [← map_pow]; norm_num
  have coordinate_satisfies_H : (cross_pair_norm D w b * pair_sup D w b) ^ 2 ≤ def_valuation_family_main_theorem_10 D w δ b := by
    unfold def_valuation_family_main_theorem_10; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hz2 : term_hjnnub D w b ≤ def_valuation_family_main_theorem_10 D w δ b := by
    unfold def_valuation_family_main_theorem_10; exact le_trans (le_max_right _ _) (le_max_left _ _)
  unfold le_bound_one_quarter at h_intro_hypothesis
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : (cross_pair_norm D w b * pair_sup D w b) ^ 2 ≤ (w 2 * term_qmmesj w b ^ 2 * pair_sup D w b * pair_sup D w b) ^ 2 := by
      have e : (w 2 * (term_qmmesj w b * pair_sup D w b) ^ 2) ^ 2 =
          (w 2 * term_qmmesj w b ^ 2 * pair_sup D w b * pair_sup D w b) ^ 2 := by
        rw [mul_pow (term_qmmesj w b), pow_two (pair_sup D w b)]; simp only [mul_assoc]
      rw [← e]; exact le_trans coordinate_satisfies_H h_intro_hypothesis
    rw [pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero] at h1
    exact (mul_le_mul_iff_of_pos_right (lt_of_le_of_ne zero_le (Ne.symm hep))).mp h1
  · by_cases hc : w 4 * term_qmmesj w b ^ 8 ≤ term_ajacic w b
    · have hp := le_trans hz2 h_intro_hypothesis
      unfold term_hjnnub at hp
      rw [max_eq_left hc] at hp
      have hpos : 0 < term_qmmesj w b ^ 4 * term_ajacic w b :=
        lt_of_le_of_ne zero_le (Ne.symm (mul_ne_zero (pow_ne_zero 4 hem) hnb))
      rw [div_le_iff₀ hpos] at hp
      have hq : 0 < pair_sup D w b ^ 4 * term_ajacic w b :=
        lt_of_le_of_ne zero_le (Ne.symm (mul_ne_zero (pow_ne_zero 4 hep) hnb))
      refine (mul_le_mul_iff_of_pos_right hq).mp ?_
      have e1 : term_ajacic w b * (pair_sup D w b ^ 4 * term_ajacic w b) = pair_sup D w b ^ 4 * term_ajacic w b ^ 2 := by
        rw [mul_left_comm, ← pow_two]
      have e2 : w 4 * term_qmmesj w b ^ 8 * (pair_sup D w b ^ 4 * term_ajacic w b) =
          (w 2 * (term_qmmesj w b * pair_sup D w b) ^ 2) ^ 2 * (term_qmmesj w b ^ 4 * term_ajacic w b) := by
        have opaque_ten_hypothesis_implication_chain : term_qmmesj w b ^ 8 = term_qmmesj w b ^ 4 * term_qmmesj w b ^ 4 := by rw [← pow_add]
        rw [h4, opaque_ten_hypothesis_implication_chain]
        simp only [mul_pow, ← pow_mul, Nat.reduceMul, mul_comm, mul_left_comm, mul_assoc]
      rw [e1, e2]; exact hp
    · exact le_of_lt (not_le.mp hc)
  · intro h1
    unfold term_qmmesj at h1
    rw [div_lt_one₀ lt_max_right] at h1
    have hm : max (w (b 2)) (w (b 3)) = norm_sup w b := by
      rw [hN] at h1 ⊢
      rcases max_choice (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) with h | h
      · rw [h] at h1; exact absurd h1 (lt_irrefl _)
      · rw [h]
    have hlt : w (b 2 ^ 8 - b 3 ^ 8) < norm_sup w b ^ 8 := by
      rw [← h_index_one_expand]
      unfold diff_eighth_powers
      refine lt_of_le_of_lt (Valuation.map_sub w _ _) ?_
      rw [map_pow, map_pow]
      exact max_lt (pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_left _ _) h1) zero_le (by norm_num))
        (pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_right _ _) h1) zero_le (by norm_num))
    exact valuation_eighth_power_bound_derivation_valuation_bounds_4 w (hle 2) (hle 3) hm hlt
  · intro h1 h2 h3
    unfold term_qmmesj at h1 h2
    rw [div_eq_one_iff_eq hA] at h1
    rw [invariant_under_valuation_equivalence_properties, div_eq_one_iff_eq hA] at h2
    change max (w (b 2)) (w (b 3)) = norm_sup w b at h2
    unfold term_ajacic at h3
    rw [div_lt_one₀ (pow_pos lt_max_right 8)] at h3
    have p1 := valuation_eighth_power_bound_derivation_valuation_bounds_4 w (hle 0) (hle 1) h1 h3
    rw [h_index_one_expand] at h3
    have p2 := valuation_eighth_power_bound_derivation_valuation_bounds_4 w (hle 2) (hle 3) h2 h3
    intro i
    fin_cases i
    · exact p1.1
    · exact p1.2
    · exact p2.1
    · exact p2.2

def gamma_to_real_monoid_hom_derivation_valuation_bounds_4 : Γ →*₀ ℝ where
  toFun x := if x = 0 then 0 else Real.exp (log_cubed_bound x)
  map_zero' := if_pos rfl
  map_one' := by
    rw [if_neg one_ne_zero]
    have : log_cubed_bound (1 : Γ) = 0 := by
      rw [show (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) from rfl, valuation_first_component]; rfl
    rw [this, Real.exp_zero]
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    simp only [if_neg (mul_ne_zero hx hy), if_neg hx, if_neg hy, first_component_multiplicative hx hy, Real.exp_add]

theorem gamma_to_real_nonneg (x : Γ) : 0 ≤ gamma_to_real_monoid_hom_derivation_valuation_bounds_4 x := by
  show 0 ≤ (if x = 0 then 0 else Real.exp (log_cubed_bound x))
  split_ifs
  · exact le_rfl
  · exact (Real.exp_pos _).le

theorem log_pos_of_ne_zero {x : Γ} (hx : x ≠ 0) : 0 < gamma_to_real_monoid_hom_derivation_valuation_bounds_4 x := by
  show 0 < (if x = 0 then 0 else Real.exp (log_cubed_bound x))
  rw [if_neg hx]; exact Real.exp_pos _

theorem log_monotone_derivation_valuation_bounds_4 {x y : Γ} (h : x ≤ y) : gamma_to_real_monoid_hom_derivation_valuation_bounds_4 x ≤ gamma_to_real_monoid_hom_derivation_valuation_bounds_4 y := by
  by_cases hx : x = 0
  · rw [hx, map_zero]; exact gamma_to_real_nonneg y
  have hy : y ≠ 0 := fun e => hx (le_antisymm (e ▸ h) zero_le)
  show (if x = 0 then 0 else Real.exp (log_cubed_bound x)) ≤ (if y = 0 then 0 else Real.exp (log_cubed_bound y))
  rw [if_neg hx, if_neg hy]
  exact Real.exp_le_exp.mpr (valuation_monotone_valuation_equivalence_properties hx h)

theorem log_max_eq_max_log_derivation_valuation_bounds_4 (x y : Γ) :
    gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (max x y) = max (gamma_to_real_monoid_hom_derivation_valuation_bounds_4 x) (gamma_to_real_monoid_hom_derivation_valuation_bounds_4 y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (log_monotone_derivation_valuation_bounds_4 h)]
  · rw [max_eq_left h, max_eq_left (log_monotone_derivation_valuation_bounds_4 h)]

theorem log_le_imp_le_of_zero_val {x y : Γ} (hx : valuation_int_part x = 0) (hy : valuation_int_part y = 0)
    (h : gamma_to_real_monoid_hom_derivation_valuation_bounds_4 x ≤ gamma_to_real_monoid_hom_derivation_valuation_bounds_4 y) : x ≤ y := by
  by_cases hx0 : x = 0
  · rw [hx0]; exact zero_le
  by_cases hy0 : y = 0
  · exact absurd (h.trans_eq (by rw [hy0, map_zero])) (not_le.mpr (log_pos_of_ne_zero hx0))
  have h' : Real.exp (log_cubed_bound x) ≤ Real.exp (log_cubed_bound y) := by
    have e1 : gamma_to_real_monoid_hom_derivation_valuation_bounds_4 x = Real.exp (log_cubed_bound x) := if_neg hx0
    have e2 : gamma_to_real_monoid_hom_derivation_valuation_bounds_4 y = Real.exp (log_cubed_bound y) := if_neg hy0
    rw [← e1, ← e2]; exact h
  rcases lt_or_eq_of_le (Real.exp_le_exp.mp h') with hl | hl
  · exact (gamma_lt_via_norm hy0 hl).le
  · exact (eq_of_val_and_v_eq hx0 hy0 hl (hx.trans hy.symm)).le

theorem log_val_add_le_max {F : Type} [Field F] (w : Valuation F Γ) (x y : F) :
    gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (x + y)) ≤ max (gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w x)) (gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w y)) := by
  rw [← log_max_eq_max_log_derivation_valuation_bounds_4]; exact log_monotone_derivation_valuation_bounds_4 (Valuation.map_add _ _ _)

theorem log_val_sub_le_max {F : Type} [Field F] (w : Valuation F Γ) (x y : F) :
    gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (x - y)) ≤ max (gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w x)) (gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w y)) := by
  rw [← log_max_eq_max_log_derivation_valuation_bounds_4]; exact log_monotone_derivation_valuation_bounds_4 (Valuation.map_sub _ _ _)

theorem derivation_mul_error_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : approximation_sequence 2 w δ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ (x * y) / (x * y) - δ x / x - δ y / y) ≤ w 2 := by
  have e : δ (x * y) / (x * y) - δ x / x - δ y / y =
      (δ (x * y) - x * δ y - y * δ x) / (x * y) := by field_simp; ring
  have hw : w (x * y) ≠ 0 := (Valuation.ne_zero_iff _).mpr (mul_ne_zero hx hy)
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.mpr hw), map_mul]
  exact hap.mul x y

theorem derivation_pow_error_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : approximation_sequence 2 w δ) {x : F} (hx : x ≠ 0) (k : ℕ) :
    w (δ (x ^ k) / x ^ k - k * (δ x / x)) ≤ w 2 := by
  induction k with
  | zero =>
    have h := hap.mul 1 1
    simp only [mul_one, one_mul, map_one, pow_zero, div_one, Nat.cast_zero, zero_mul,
      sub_zero] at h ⊢
    have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
    rwa [e, Valuation.map_neg] at h
  | succ k ih =>
    have e : δ (x ^ (k + 1)) / x ^ (k + 1) - ((k + 1 : ℕ) : F) * (δ x / x) =
        (δ (x ^ k * x) / (x ^ k * x) - δ (x ^ k) / x ^ k - δ x / x) +
          (δ (x ^ k) / x ^ k - k * (δ x / x)) := by
      rw [← pow_succ]; push_cast; ring
    rw [e]
    exact Valuation.map_add_le _ (derivation_mul_error_bound w δ hap (pow_ne_zero k hx) hx) ih

theorem expansion_derivation_valuation_bounds_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) (h0 : b 0 ≠ 0) (h1 : b 1 ≠ 0)
    (h3 : b 3 ≠ 0) :
    scaled_cross_difference D δ b 2 = b 0 * b 1 * b 3 * (-(4 * symbol D δ (b 0 / b 1) (b 1 / b 3)) +
      4 * (pairwise_wronskian D b 1 0 / (b 0 * b 1) *
          (δ (b 1) / b 1 - δ (b 1 / b 3) / (b 1 / b 3) - δ (b 3) / b 3) -
        lam D b * (δ (b 0) / b 0 - δ (b 0 / b 1) / (b 0 / b 1) - δ (b 1) / b 1))) := by
  unfold scaled_cross_difference three_by_three_determinant_minor symbol lam pairwise_wronskian
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Function.comp_apply, Derivation.leibniz_div, smul_eq_mul]
  have s0 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have s1 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have s2 : (2 : Fin 4).succAbove 2 = 3 := rfl
  simp only [s0, s1, s2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  generalize δ (b 0 / b 1) = dA
  generalize δ (b 1 / b 3) = polynomial_hom_add_variable
  field_simp
  ring

theorem expansion_derivation_valuation_bounds_4_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) (h1 : b 1 ≠ 0)
    (h3 : b 3 ≠ 0) (h_9 : (2 : F) ≠ 0) (h_shift_bound : b 0 ^ 8 - b 1 ^ 8 ≠ 0) :
    def_valuation_family_main_theorem_3 D δ b = (b 1 / b 3) ^ 4 * lam D b * (b 0 / b 1) ^ 8 *
                                        (4 * symbol D δ (b 0 / b 1) (b 1 / b 3)) +
      (b 1 / b 3) ^ 4 * lam D b ^ 2 * ((b 0 / b 1) ^ 4 - 1 +
        (δ ((b 0 / b 1) ^ 8 - 1) / 2 - 4 * (b 0 / b 1) ^ 7 * δ (b 0 / b 1) - ((b 0 / b 1) ^ 4 - 1))
            +
        ((b 0 / b 1) ^ 8 - 1) * (δ ((b 1 / b 3) ^ 8 * ((b 0 / b 1) ^ 8 - 1)) /
            ((b 1 / b 3) ^ 8 * ((b 0 / b 1) ^ 8 - 1)) - 8 * (δ (b 1 / b 3) / (b 1 / b 3)) -
          δ ((b 0 / b 1) ^ 8 - 1) / ((b 0 / b 1) ^ 8 - 1)) / 2) := by
  have hX : (b 0 / b 1) ^ 8 - 1 ≠ 0 := by
    rw [div_pow, div_sub_one (pow_ne_zero 8 h1)]; exact div_ne_zero h_shift_bound (pow_ne_zero 8 h1)
  have hg : diff_eighth_powers b / b 3 ^ 8 = (b 1 / b 3) ^ 8 * ((b 0 / b 1) ^ 8 - 1) := by
    unfold diff_eighth_powers; field_simp
  have hbe : diff_eighth_powers b = b 3 ^ 8 * ((b 1 / b 3) ^ 8 * ((b 0 / b 1) ^ 8 - 1)) := by
    rw [← hg]; field_simp
  unfold def_valuation_family_main_theorem_3
  rw [hg, hbe]
  unfold symbol lam pairwise_wronskian
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_sub, Derivation.map_one_eq_zero,
    Derivation.leibniz_div, smul_eq_mul]
  generalize δ ((b 1 / b 3) ^ 8 * ((b 0 / b 1) ^ 8 - 1)) = dg
  generalize δ ((b 0 / b 1) ^ 8 - 1) = dX
  generalize δ (b 0 / b 1) = dA
  generalize δ (b 1 / b 3) = polynomial_hom_add_variable
  have hX' : (b 0 / b 1) ^ 8 - 1 = (b 0 ^ 8 - b 1 ^ 8) / b 1 ^ 8 := by field_simp
  rw [hX']
  simp only [nsmul_eq_mul, Nat.cast_ofNat, show 8 - 1 = 7 from rfl]
  field_simp
  ring

theorem sup_equals_31 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) (h2 : w 2 < 1)
    (specialized_chart_implication : ∀ g, valuation_int_part (w g) = 0) (hs : sub_equiv_inductive D b) (hb2 : w (b 2) = norm_sup w b) (h_growth_bound_5 : w (b 3) = norm_sup w b)
    (hnn : cross_pair_norm D w b ≤ w 2 * term_qmmesj w b ^ 2 * pair_sup D w b)
    (hm : gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (b 1)) = gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (b 0))) :
    (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2)) = w (pairwise_wronskian D b 3 1) := by
  have kernel_nonzero_3 := hs.ne
  have corollary_Q := kernel_nonzero_3 0
  have hb1 := kernel_nonzero_3 1
  have h_kernel_nonzero := kernel_nonzero_3 3
  have hw : ∀ {x : F}, x ≠ 0 → w x ≠ 0 := fun hx => (Valuation.ne_zero_iff _).mpr hx
  have hnon : ∀ x : Γ, 0 ≤ gamma_to_real_monoid_hom_derivation_valuation_bounds_4 x := gamma_to_real_nonneg
  have height_eq_one_when_in_ring : gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w 2) < 1 := by
    by_contra hc
    have h := log_le_imp_le_of_zero_val (specialized_chart_implication 1) (specialized_chart_implication 2) (by rw [map_one, map_one]; exact not_lt.mp hc)
    rw [map_one] at h
    exact absurd h2 (not_lt.mpr h)
  have height_of_finite_family_nonneg : 0 ≤ gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w 2) := hnon _
  have hn : 0 < gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (b 3)) := log_pos_of_ne_zero (hw h_kernel_nonzero)
  have hm0 : 0 < gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (b 0)) := log_pos_of_ne_zero (hw corollary_Q)
  have h_height_bound_9 : gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (b 0)) ≤ gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (b 3)) := by
    rw [h_growth_bound_5]
    exact log_monotone_derivation_valuation_bounds_4 (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0))

  have hanti : ∀ i j, gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (pairwise_wronskian D b j i)) = gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (pairwise_wronskian D b i j)) := by
    intro i j
    rw [show pairwise_wronskian D b j i = -pairwise_wronskian D b i j by unfold pairwise_wronskian; ring, Valuation.map_neg]
  have hdiag : ∀ i, pairwise_wronskian D b i i = 0 := fun i => by unfold pairwise_wronskian; ring
  have sup_norm_nonneg : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2)) ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr (hw (hs.coprime_quadruple_derivative_nonzero 0 1 (by decide))))
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2))
        (Finset.mem_univ (0, 1)))).ne'
  have h_matrix_identity := log_pos_of_ne_zero sup_norm_nonneg
  have h_max_bound_2 : max (gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (pairwise_wronskian D b 0 1))) (gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (pairwise_wronskian D b 2 3))) ≤
      gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w 2) * (gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (b 0)) / gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (b 3))) ^ 2 *
          gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2)) := by
    have h := log_monotone_derivation_valuation_bounds_4 hnn
    unfold cross_pair_norm term_qmmesj pair_sup at h
    rw [← h_growth_bound_5] at h
    simp only [map_div₀, map_mul, map_pow, log_max_eq_max_log_derivation_valuation_bounds_4, hm, max_self] at h
    rw [div_le_iff₀ (pow_pos hn 2)] at h
    refine h.trans (le_of_eq ?_)
    field_simp
  have h_growth_lower_bound : gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (b 0)) / gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (b 3)) ≤ 1 := div_le_one_of_le₀ h_height_bound_9
      hn.le
  have hmn0 : 0 < gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (b 0)) / gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (b 3)) := div_pos hm0 hn
  have perm_valuation_pair : gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (pairwise_wronskian D b 0 1)) ≤ gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w 2) * gamma_to_real_monoid_hom_derivation_valuation_bounds_4
      (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2)) := by
    refine (le_max_left _ _).trans (h_max_bound_2.trans ?_)
    have : (gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (b 0)) / gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (b 3))) ^ 2 ≤ 1 := pow_le_one₀ hmn0.le
        h_growth_lower_bound
    calc _ = gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w 2) * gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w
        (pairwise_wronskian D b q.1 q.2)) *
          (gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (b 0)) / gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (b 3))) ^ 2 := by ring
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg height_of_finite_family_nonneg h_matrix_identity.le) this
  have h_prime_cases : gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (pairwise_wronskian D b 2 3)) ≤ gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w 2) * gamma_to_real_monoid_hom_derivation_valuation_bounds_4
      (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2)) := by
    refine (le_max_right _ _).trans (h_max_bound_2.trans ?_)
    have : (gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (b 0)) / gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (b 3))) ^ 2 ≤ 1 := pow_le_one₀ hmn0.le
        h_growth_lower_bound
    calc _ = gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w 2) * gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w
        (pairwise_wronskian D b q.1 q.2)) *
          (gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (b 0)) / gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (b 3))) ^ 2 := by ring
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg height_of_finite_family_nonneg h_matrix_identity.le) this
  have gamma_ratio_bound : gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (b 3)) / gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (b 0)) * gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (pairwise_wronskian D
      b 0 1)) ≤
      gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w 2) * gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b
          q.1 q.2)) := by
    have h := (le_max_left _ _).trans h_max_bound_2
    have e : gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (b 3)) / gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (b 0)) * (gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w 2) *
        (gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (b 0)) / gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (b 3))) ^ 2 * gamma_to_real_monoid_hom_derivation_valuation_bounds_4
            (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2))) =
        gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w 2) * gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D
            b q.1 q.2)) * (gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (b 0)) / gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (b 3))) := by
      field_simp
    calc _ ≤ gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (b 3)) / gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (b 0)) * (gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w 2) *
          (gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (b 0)) / gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (b 3))) ^ 2 * gamma_to_real_monoid_hom_derivation_valuation_bounds_4
              (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2))) :=
          mul_le_mul_of_nonneg_left h (div_pos hn hm0).le
      _ = _ := e
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg height_of_finite_family_nonneg h_matrix_identity.le) h_growth_lower_bound
  have diff_lt_norm_pow : gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (b 2)) = gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (b 3)) := by rw [hb2, h_growth_bound_5]
  have h_pow_le_7 : gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (pairwise_wronskian D b 1 2)) ≤ max (gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (pairwise_wronskian D b 3 1)))
      (gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w 2) * gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D
      b q.1 q.2))) := by
    have e : pairwise_wronskian D b 1 2 = b 1 / b 3 * pairwise_wronskian D b 3 2 + b 2 / b 3 * pairwise_wronskian D b 1 3 := by
      unfold pairwise_wronskian; field_simp; ring
    have u := log_val_add_le_max w (b 1 / b 3 * pairwise_wronskian D b 3 2) (b 2 / b 3 * pairwise_wronskian D b 1 3)
    rw [← e] at u
    simp only [map_mul, map_div₀, hm, diff_lt_norm_pow, div_self hn.ne', one_mul] at u
    rw [hanti 2 3, hanti 3 1] at u
    refine u.trans (max_le ?_ (le_max_left _ _))
    refine le_max_of_le_right ((mul_le_of_le_one_left (hnon _) h_growth_lower_bound).trans h_prime_cases)
  have h_product_set_component : gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (pairwise_wronskian D b 0 3)) ≤ max (gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (pairwise_wronskian D b 3 1)))
      (gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w 2) * gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D
      b q.1 q.2))) := by
    have e : pairwise_wronskian D b 0 3 = b 0 / b 1 * pairwise_wronskian D b 1 3 + b 3 / b 1 * pairwise_wronskian D b 0 1 := by
      unfold pairwise_wronskian; field_simp; ring
    have u := log_val_add_le_max w (b 0 / b 1 * pairwise_wronskian D b 1 3) (b 3 / b 1 * pairwise_wronskian D b 0 1)
    rw [← e] at u
    simp only [map_mul, map_div₀, hm, div_self hm0.ne', one_mul] at u
    rw [hanti 3 1] at u
    exact u.trans (max_le (le_max_left _ _) (le_max_of_le_right gamma_ratio_bound))
  have h_in_lattice : gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (pairwise_wronskian D b 0 2)) ≤ max (gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (pairwise_wronskian D b 3 1)))
      (gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w 2) * gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D
      b q.1 q.2))) := by
    have e : pairwise_wronskian D b 0 2 = b 0 / b 1 * pairwise_wronskian D b 1 2 + b 2 / b 1 * pairwise_wronskian D b 0 1 := by
      unfold pairwise_wronskian; field_simp; ring
    have u := log_val_add_le_max w (b 0 / b 1 * pairwise_wronskian D b 1 2) (b 2 / b 1 * pairwise_wronskian D b 0 1)
    rw [← e] at u
    simp only [map_mul, map_div₀, hm, diff_lt_norm_pow, div_self hm0.ne', one_mul] at u
    exact u.trans (max_le h_pow_le_7 (le_max_of_le_right gamma_ratio_bound))
  have indicator_divisor_bounds : gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (pairwise_wronskian D b 0 1)) ≤ max (gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (pairwise_wronskian D b 3 1)))
      (gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w 2) * gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D
      b q.1 q.2))) :=
    le_max_of_le_right perm_valuation_pair
  have h_binom_double_le : gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (pairwise_wronskian D b 2 3)) ≤ max (gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (pairwise_wronskian D b 3 1)))
      (gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w 2) * gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D
      b q.1 q.2))) :=
    le_max_of_le_right h_prime_cases
  have h_v_diff_eq_m : gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (pairwise_wronskian D b 3 1)) ≤ max (gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (pairwise_wronskian D b 3 1)))
      (gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w 2) * gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D
      b q.1 q.2))) :=
    le_max_left _ _
  have hfin : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have key : ∀ i j : Fin 4,
      gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (pairwise_wronskian D b i j)) ≤ max (gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (pairwise_wronskian D b 3 1))) (gamma_to_real_monoid_hom_derivation_valuation_bounds_4
          (w 2) * gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2)))
          := by
    intro i j
    rcases hfin i with rfl | rfl | rfl | rfl <;> rcases hfin j with rfl | rfl | rfl | rfl
    all_goals first
      | (rw [hdiag, map_zero, map_zero]; exact le_max_of_le_left (hnon _))
      | assumption
      | (rw [hanti]; assumption)
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2))
  have h_subset_span : gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2)) ≤
      gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (pairwise_wronskian D b 3 1)) := by
    have h := key q.1 q.2
    rw [show w (pairwise_wronskian D b q.1 q.2) = (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2))
        from hq.symm] at h
    rcases le_max_iff.mp h with h | h
    · exact h
    · linarith [mul_lt_mul_of_pos_right height_eq_one_when_in_ring h_matrix_identity]
  exact
    le_antisymm (Finset.sup_le fun q _ => log_le_imp_le_of_zero_val (specialized_chart_implication _) (specialized_chart_implication _)
      ((log_monotone_derivation_valuation_bounds_4 (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2))
        (Finset.mem_univ q))).trans h_subset_span))
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2)) (Finset.mem_univ (3, 1)))

theorem eighth_root_val_bound (hR : uniform_shift_bound_section_bundle_quotient) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : approximation_sequence 2 w δ) (specialized_chart_implication : ∀ g, valuation_int_part (w g) = 0) (A : F) (valuation_eq_one_3 : gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w A) = 1)
    (valuation_bound_6 : gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (A ^ 8 - 1)) ≤ gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w 2) ^ 2) :
    gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (A ^ 4 - 1)) ≤ gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w 2) ∧
      gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (δ (A ^ 8 - 1) / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1))) ≤ gamma_to_real_monoid_hom_derivation_valuation_bounds_4
          (w 2) := by
  have hnon : ∀ x : Γ, 0 ≤ gamma_to_real_monoid_hom_derivation_valuation_bounds_4 x := gamma_to_real_nonneg
  have height_eq_one_when_in_ring : gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w 2) < 1 := by
    by_contra hc
    have h := log_le_imp_le_of_zero_val (specialized_chart_implication 1) (specialized_chart_implication 2) (by rw [map_one, map_one]; exact not_lt.mp hc)
    rw [map_one] at h
    exact absurd h2 (not_lt.mpr h)
  have height_of_finite_family_nonneg : 0 ≤ gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w 2) := hnon _
  have galois_descent_main_group_action_analytic_chart_data : gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w 4) = gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w 2) ^ 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul, map_mul, sq]
  have hA1 : w (A - 1) < 1 := by
    by_contra hc
    have ha : 1 ≤ gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (A - 1)) := by
      have h := log_monotone_derivation_valuation_bounds_4 (not_lt.mp hc); rwa [map_one] at h
    have u1 := log_val_sub_le_max w (A + 1) 2
    rw [show A + 1 - 2 = A - 1 by ring] at u1
    have p1 : 1 ≤ gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (A + 1)) := by
      rcases le_max_iff.mp u1 with h | h <;> linarith
    have primrec_snd_unpair := log_val_sub_le_max w (A ^ 2 + 1) (2 * A)
    rw [show A ^ 2 + 1 - 2 * A = (A - 1) ^ 2 by ring,
      map_pow, map_pow, map_mul, map_mul, valuation_eq_one_3, mul_one] at primrec_snd_unpair
    have p2 : 1 ≤ gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (A ^ 2 + 1)) := by
      rcases le_max_iff.mp primrec_snd_unpair with h | h <;> nlinarith
    have u4 := log_val_sub_le_max w (A ^ 4 + 1) (2 * A ^ 2)
    rw [show A ^ 4 + 1 - 2 * A ^ 2 =
        ((A - 1) * (A + 1)) ^ 2 by ring] at u4
    simp only [map_pow, map_mul, valuation_eq_one_3, one_pow, mul_one] at u4
    have pow_four_le_two_pow : 1 ≤ gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (A ^ 4 + 1)) := by
      have : 1 ≤ (gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (A - 1)) *
          gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (A + 1))) ^ 2 := one_le_pow₀ (one_le_mul_of_one_le_of_one_le ha p1)
      rcases le_max_iff.mp u4 with h | h <;> nlinarith
    have opaque_ten_hypothesis_implication_chain : A ^ 8 - 1 = (A - 1) * (A + 1) * (A ^ 2 + 1) *
        (A ^ 4 + 1) := by ring
    rw [opaque_ten_hypothesis_implication_chain, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul] at valuation_bound_6
    have q_bracket_bound := one_le_mul_of_one_le_of_one_le ha p1
    have pm_identity := one_le_mul_of_one_le_of_one_le q_bracket_bound p2
    have ev_negation_identity := one_le_mul_of_one_le_of_one_le pm_identity pow_four_le_two_pow
    nlinarith
  have lift_seq_eq_upper : gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (A - 1)) ≤ 1 := by
    have h := log_monotone_derivation_valuation_bounds_4 hA1.le; rwa [map_one] at h
  have s_w_eq_u : gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (A + 1)) ≤ 1 := by
    have u := log_val_add_le_max w (A - 1) 2
    rw [show A - 1 + 2 = A + 1 by ring] at u
    exact u.trans (max_le lift_seq_eq_upper height_eq_one_when_in_ring.le)
  have hy : gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (A ^ 4 - 1)) ≤ gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w 2) := by
    by_contra hc
    rw [not_le] at hc
    have u := log_val_sub_le_max w (A ^ 4 - 1 + 2) 2
    rw [show A ^ 4 - 1 + 2 - 2 = A ^ 4 - 1 by ring] at u
    have p := (le_max_iff.mp u).resolve_right (not_le.mpr hc)
    rw [show A ^ 8 - 1 = (A ^ 4 - 1) * (A ^ 4 - 1 + 2) by ring,
      map_mul, map_mul] at valuation_bound_6
    nlinarith
  have hE := (hR K F w δ h2 hap).2 A hA1
  have h_taylor_eq : gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (δ (A ^ 8 - 1) / 2 - 4 * A ^ 7 * δ A -
      (A ^ 4 - 1))) ≤ gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w 2) := by
    have h := log_monotone_derivation_valuation_bounds_4 hE
    rw [log_max_eq_max_log_derivation_valuation_bounds_4, log_max_eq_max_log_derivation_valuation_bounds_4, galois_descent_main_group_action_analytic_chart_data,
      show A ^ 2 - 1 = (A - 1) * (A + 1) by ring,
      map_mul, map_mul, map_mul, map_mul] at h
    refine h.trans (max_le ?_ (max_le ?_ ?_))
    · have := mul_le_one₀ lift_seq_eq_upper (hnon _) s_w_eq_u
      nlinarith [hnon (w 2)]
    · nlinarith
    · nlinarith
  exact ⟨hy, h_taylor_eq⟩

theorem derivation_pow8_mul_error_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : approximation_sequence 2 w δ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ (x ^ 8 * y) / (x ^ 8 * y) - 8 * (δ x / x) - δ y / y) ≤ w 2 := by
  have u := derivation_mul_error_bound w δ hap (pow_ne_zero 8 hx) hy
  have v := derivation_pow_error_bound w δ hap hx 8
  have e : δ (x ^ 8 * y) / (x ^ 8 * y) - 8 * (δ x / x) - δ y / y =
      (δ (x ^ 8 * y) / (x ^ 8 * y) - δ (x ^ 8) / x ^ 8 - δ y / y) +
        (δ (x ^ 8) / x ^ 8 - ((8 : ℕ) : F) * (δ x / x)) := by
    push_cast; ring
  rw [e]
  exact Valuation.map_add_le _ u v

theorem real_inequality_chain_derivation_valuation_bounds_4 {t m n p s perm_cond_apply r a p_inverse_properties e2 ratio_bilinear_derivation_difference Q : ℝ} (height_of_finite_family_nonneg : 0 < t) (height_eq_one_when_in_ring : t < 1)
    (hm : 0 < m) (hn : 0 < n) (hmn : m ≤ n) (hp : 0 < p) (hr : r ≤ t)
    (hpe : perm_cond_apply ≤ t * (m / n * (p / n ^ 2)) ^ 2)
    (morphism_evaluation_at_points : (m / n) ^ 4 * (p / (m * n)) * s ≤ max perm_cond_apply ((m / n) ^ 4 * (p / (m * n)) ^ 2 * r))
    (perm_valuation_pair : p_inverse_properties ≤ t * (m / n) ^ 2 * p) (ha : a = p_inverse_properties / (m * m)) (e2_intertwining : e2 ≤ t) (h_ratio_bound_3 : ratio_bilinear_derivation_difference ≤ t)
    (e2_nonneg : 0 ≤ e2) (eval_sum_nonneg : 0 ≤ ratio_bilinear_derivation_difference)
    (hQ : Q ≤ max s (t ^ 2 * max (a * ratio_bilinear_derivation_difference) (p / (m * n) * e2))) :
    m * m * n * Q / n ^ 3 ≤ t * (m / n) * (p / n ^ 2) := by
  have hl : 0 < p / (m * n) := by positivity
  have hμ : 0 < m / n := by positivity
  have e1 : t * (m / n * (p / n ^ 2)) ^ 2 = (m / n) ^ 4 * (p / (m * n)) * (t * (p / (m * n))) := by
    field_simp
  have hs' : s ≤ t * (p / (m * n)) := by
    have hpos : 0 < (m / n) ^ 4 * (p / (m * n)) := by positivity
    refine le_of_mul_le_mul_left (morphism_evaluation_at_points.trans (max_le (hpe.trans e1.le) ?_)) hpos
    have : (m / n) ^ 4 * (p / (m * n)) ^ 2 * r = (m / n) ^ 4 * (p / (m * n)) * (p / (m * n) * r) :=
        by
      ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hr hl.le)
      hpos.le
  have ha' : a ≤ t * (p / (m * n)) := by
    rw [ha, div_le_iff₀ (by positivity)]
    refine perm_valuation_pair.trans (le_of_sub_nonneg ?_)
    have e : t * (p / (m * n)) * (m * m) - t * (m / n) ^ 2 * p = t * p * m * (n - m) / n ^ 2 := by
      field_simp
    rw [e]
    have : 0 ≤ n - m := by linarith
    positivity
  have main_result_with_hypotheses_padic_matrix_lie_algebra : 0 ≤ t * (p / (m * n)) := by positivity
  have h1 : a * ratio_bilinear_derivation_difference ≤ t * (p / (m * n)) :=
    (mul_le_mul ha' h_ratio_bound_3 eval_sum_nonneg main_result_with_hypotheses_padic_matrix_lie_algebra).trans (mul_le_of_le_one_right main_result_with_hypotheses_padic_matrix_lie_algebra height_eq_one_when_in_ring.le)
  have h2 : p / (m * n) * e2 ≤ t * (p / (m * n)) := by
    rw [mul_comm t]; exact mul_le_mul_of_nonneg_left e2_intertwining hl.le
  have h3 : t ^ 2 ≤ 1 := by nlinarith
  have hQ' : Q ≤ t * (p / (m * n)) := by
    refine hQ.trans (max_le hs' ?_)
    calc t ^ 2 * max (a * ratio_bilinear_derivation_difference) (p / (m * n) * e2) ≤ 1 * (t * (p / (m * n))) :=
          mul_le_mul h3 (max_le h1 h2) (le_max_of_le_right (mul_nonneg hl.le e2_nonneg)) zero_le_one
      _ = _ := one_mul _
  calc m * m * n * Q / n ^ 3 ≤ m * m * n * (t * (p / (m * n))) / n ^ 3 := by gcongr
    _ = t * (m / n) * (p / n ^ 2) := by field_simp

theorem bound_derivation_valuation_bounds_4 (hR : uniform_shift_bound_section_bundle_quotient) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (b : Fin 4 → F) (h2 : w 2 < 1) (hap : approximation_sequence 2 w δ) (specialized_chart_implication : ∀ g, valuation_int_part (w g) = 0)
    (hs : sub_equiv_inductive D b) (hb2 : w (b 2) = norm_sup w b) (h_growth_bound_5 : w (b 3) = norm_sup w b) (h_intro_hypothesis : le_bound_one_quarter D w δ b) :
    extended_model D w δ b 2 ≤ w 2 * term_qmmesj w b * pair_sup D w b := by
  have kernel_nonzero_3 := hs.ne
  have corollary_Q := kernel_nonzero_3 0
  have hb1 := kernel_nonzero_3 1
  have kernel_nonzero := kernel_nonzero_3 2
  have h_kernel_nonzero := kernel_nonzero_3 3
  have h_9 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at h
  obtain ⟨hnn, hnb, -, -⟩ := derivation_valuation_tuple_bounds D w δ b hs h_intro_hypothesis
  have hw : ∀ {x : F}, x ≠ 0 → w x ≠ 0 := fun hx => (Valuation.ne_zero_iff _).mpr hx
  have hpos : ∀ {x : F}, x ≠ 0 → 0 < gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w x) :=
    fun hx => log_pos_of_ne_zero (hw hx)
  have hnon : ∀ x : Γ, 0 ≤ gamma_to_real_monoid_hom_derivation_valuation_bounds_4 x := gamma_to_real_nonneg
  have height_eq_one_when_in_ring : gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w 2) < 1 := by
    by_contra hc
    have h := log_le_imp_le_of_zero_val (specialized_chart_implication 1) (specialized_chart_implication 2) (by rw [map_one, map_one]; exact not_lt.mp hc)
    rw [map_one] at h
    exact absurd h2 (not_lt.mpr h)
  have height_of_finite_family_nonneg : 0 < gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w 2) := hpos h_9
  have galois_descent_main_group_action_analytic_chart_data : gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w 4) = gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w 2) ^ 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul, map_mul, sq]
  have hn : 0 < gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (b 3)) := hpos h_kernel_nonzero
  have hm0 : 0 < gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (b 0)) := hpos corollary_Q
  have hm1 : 0 < gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (b 1)) := hpos hb1
  have h_height_bound_9 : gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (b 0)) ≤ gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (b 3)) := by
    rw [h_growth_bound_5]
    exact log_monotone_derivation_valuation_bounds_4 (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0))
  have h_pow_ne_zero_3 : term_qmmesj w b ≠ 0 := nonzero_when_first_nonzero_2 w b corollary_Q
  have gamma_bound_ineq : gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (diff_eighth_powers b)) ≤ gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w 2) ^ 2 *
      max (gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (b 0))) (gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (b 1))) ^ 8 := by
    have h := log_monotone_derivation_valuation_bounds_4 hnb
    unfold term_ajacic term_qmmesj at h
    rw [← h_growth_bound_5] at h
    simp only [map_div₀, map_mul, map_pow, log_max_eq_max_log_derivation_valuation_bounds_4, galois_descent_main_group_action_analytic_chart_data] at h
    rw [div_pow, mul_div_assoc', div_le_div_iff_of_pos_right (pow_pos hn 8)] at h
    exact h
  have hm : gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (b 1)) = gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (b 0)) := by
    have e1 : b 1 ^ 8 = b 0 ^ 8 - diff_eighth_powers b := by unfold diff_eighth_powers; ring
    have e0 : b 0 ^ 8 = b 1 ^ 8 + diff_eighth_powers b := by unfold diff_eighth_powers; ring
    have u1 := log_val_sub_le_max w (b 0 ^ 8) (diff_eighth_powers b)
    have u0 := log_val_add_le_max w (b 1 ^ 8) (diff_eighth_powers b)
    rw [← e1] at u1
    rw [← e0] at u0
    simp only [map_pow] at u1 u0
    rcases lt_trichotomy (gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (b 0))) (gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (b 1))) with h | h | h
    · exfalso
      have p := pow_lt_pow_left₀ h hm0.le (by norm_num : (8 : ℕ) ≠ 0)
      have q := (le_max_iff.mp u1).resolve_left (not_le.mpr p)
      rw [max_eq_right h.le] at gamma_bound_ineq
      have : gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w 2) ^ 2 < 1 := by nlinarith
      nlinarith [pow_pos hm1 8]
    · exact h.symm
    · exfalso
      have p := pow_lt_pow_left₀ h hm1.le (by norm_num : (8 : ℕ) ≠ 0)
      have q := (le_max_iff.mp u0).resolve_left (not_le.mpr p)
      rw [max_eq_left h.le] at gamma_bound_ineq
      have : gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w 2) ^ 2 < 1 := by nlinarith
      nlinarith [pow_pos hm0 8]
  rw [hm, max_self] at gamma_bound_ineq

  have valuation_eq_one_3 : gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (b 0 / b 1)) = 1 := by
    rw [map_div₀, map_div₀, hm, div_self hm0.ne']
  have h_shift_bound : b 0 ^ 8 - b 1 ^ 8 ≠ 0 := sub_ne_zero.mpr hs.off.1
  have teichmuller_lift_zero_teichmuller_lift_aggregation : (b 0 / b 1) ^ 8 - 1 = diff_eighth_powers b / b 1 ^ 8 := by unfold diff_eighth_powers; field_simp
  have h_log_height_nonneg_3 : (b 0 / b 1) ^ 8 - 1 ≠ 0 := by
    rw [teichmuller_lift_zero_teichmuller_lift_aggregation]; exact div_ne_zero h_shift_bound (pow_ne_zero 8 hb1)
  have valuation_bound_6 : gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w ((b 0 / b 1) ^ 8 - 1)) ≤ gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w 2) ^ 2 := by
    rw [teichmuller_lift_zero_teichmuller_lift_aggregation, map_div₀, map_div₀, map_pow, map_pow, hm, div_le_iff₀ (pow_pos hm0 8)]
    exact gamma_bound_ineq
  obtain ⟨hy, h_taylor_eq⟩ := eighth_root_val_bound (K := K) hR w δ h2 hap specialized_chart_implication (b 0 / b 1) valuation_eq_one_3 valuation_bound_6
  have height_bound_with_discriminant_height_and_lattice_definitions : b 1 / b 3 ≠ 0 := div_ne_zero hb1 h_kernel_nonzero
  have he1 := derivation_pow8_mul_error_bound w δ hap height_bound_with_discriminant_height_and_lattice_definitions h_log_height_nonneg_3
  have e2_intertwining : w (δ (b 0) / b 0 - δ (b 0 / b 1) / (b 0 / b 1) - δ (b 1) / b 1) ≤ w 2 := by
    have u := derivation_mul_error_bound w δ hap (div_ne_zero corollary_Q hb1) hb1
    rwa [div_mul_cancel₀ _ hb1] at u
  have h_ratio_bound_3 : w (δ (b 1) / b 1 - δ (b 1 / b 3) / (b 1 / b 3) - δ (b 3) / b 3) ≤ w 2 := by
    have u := derivation_mul_error_bound w δ hap height_bound_with_discriminant_height_and_lattice_definitions h_kernel_nonzero
    rwa [div_mul_cancel₀ _ h_kernel_nonzero] at u

  have hsup := sup_equals_31 D w b h2 specialized_chart_implication hs hb2 h_growth_bound_5 hnn hm
  have h_instance_2 : 0 < gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (pairwise_wronskian D b 3 1)) := hpos (hs.coprime_quadruple_derivative_nonzero 3 1 (by decide))
  have hlt : term_ajacic w b < term_qmmesj w b ^ 8 := by
    by_contra hc
    have h := log_monotone_derivation_valuation_bounds_4 ((not_lt.mp hc).trans hnb)
    rw [map_mul, map_pow, galois_descent_main_group_action_analytic_chart_data] at h
    have hp := pow_pos (log_pos_of_ne_zero h_pow_ne_zero_3) 8
    have : gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w 2) ^ 2 < 1 := by nlinarith
    linarith [mul_lt_mul_of_pos_right this hp]
  unfold le_bound_one_quarter at h_intro_hypothesis
  have hz : w (def_valuation_family_main_theorem_3 D δ b) ^ 2 ≤ (w 2 * (term_qmmesj w b * pair_sup D w b) ^ 2) ^ 2 :=
    le_trans (by unfold def_valuation_family_main_theorem_10; rw [if_pos hlt]; exact le_max_right _ _) h_intro_hypothesis
  have hem : gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (term_qmmesj w b) = gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (b 0)) / gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (b 3)) :=
      by
    unfold term_qmmesj; rw [← h_growth_bound_5, map_div₀, log_max_eq_max_log_derivation_valuation_bounds_4, hm, max_self]
  have hep : gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (pair_sup D w b) = gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (pairwise_wronskian D b 3 1)) / gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w
      (b 3)) ^ 2 := by
    unfold pair_sup; rw [hsup, ← h_growth_bound_5, map_div₀, map_pow]
  have h_val_bound_28 : gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (def_valuation_family_main_theorem_3 D δ b)) ≤ gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w 2) * (gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (b
      0)) / gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (b 3)) *
      (gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (pairwise_wronskian D b 3 1)) / gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (b 3)) ^ 2)) ^ 2 := by
    have h := log_monotone_derivation_valuation_bounds_4 hz
    simp only [map_pow, map_mul, hem, hep] at h
    exact (pow_le_pow_iff_left₀ (hnon _) (mul_nonneg height_of_finite_family_nonneg.le (sq_nonneg _)) two_ne_zero).mp h
  have h_max_bound_2 : gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (pairwise_wronskian D b 0 1)) ≤ gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w 2) * (gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (b
      0)) / gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (b 3))) ^ 2 *
      gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (pairwise_wronskian D b 3 1)) := by
    have h := log_monotone_derivation_valuation_bounds_4 hnn
    unfold cross_pair_norm term_qmmesj pair_sup at h
    rw [hsup, ← h_growth_bound_5] at h
    simp only [map_div₀, map_mul, map_pow, log_max_eq_max_log_derivation_valuation_bounds_4, hm, max_self] at h
    rw [div_le_iff₀ (pow_pos hn 2)] at h
    refine (le_max_left _ _).trans (h.trans (le_of_eq ?_))
    field_simp
  have hL : gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (lam D b)) = gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (pairwise_wronskian D b 3 1)) / (gamma_to_real_monoid_hom_derivation_valuation_bounds_4
      (w (b 0)) * gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (b 3))) := by
    unfold lam; simp only [map_div₀, map_mul, hm]
  have hα : gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (pairwise_wronskian D b 1 0 / (b 0 * b 1))) =
      gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (pairwise_wronskian D b 0 1)) / (gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (b 0)) * gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (b 0)))
          := by
    rw [show pairwise_wronskian D b 1 0 = -pairwise_wronskian D b 0 1 by unfold pairwise_wronskian; ring]
    simp only [map_div₀, Valuation.map_neg, map_mul, hm]
  have h_encode_eq := log_monotone_derivation_valuation_bounds_4 he1
  have e2_exists := log_monotone_derivation_valuation_bounds_4 e2_intertwining
  have term_mbbugu := log_monotone_derivation_valuation_bounds_4 h_ratio_bound_3
  have hI2 := expansion_derivation_valuation_bounds_4_2 D δ b hb1 h_kernel_nonzero h_9 h_shift_bound
  have hI1 := expansion_derivation_valuation_bounds_4 D δ b corollary_Q hb1 h_kernel_nonzero
  generalize 4 * symbol D δ (b 0 / b 1) (b 1 / b 3) = algebraic_dependence_matroid_closure at hI1 hI2
  generalize δ ((b 0 / b 1) ^ 8 - 1) / 2 - 4 * (b 0 / b 1) ^ 7 * δ (b 0 / b 1) -
      ((b 0 / b 1) ^ 4 - 1) = E at hI2 h_taylor_eq
  generalize δ ((b 1 / b 3) ^ 8 * ((b 0 / b 1) ^ 8 - 1)) /
      ((b 1 / b 3) ^ 8 * ((b 0 / b 1) ^ 8 - 1)) - 8 * (δ (b 1 / b 3) / (b 1 / b 3)) -
      δ ((b 0 / b 1) ^ 8 - 1) / ((b 0 / b 1) ^ 8 - 1) = e1 at hI2 h_encode_eq
  generalize δ (b 0) / b 0 - δ (b 0 / b 1) / (b 0 / b 1) - δ (b 1) / b 1 = e2 at hI1 e2_exists
  generalize δ (b 1) / b 1 - δ (b 1 / b 3) / (b 1 / b 3) - δ (b 3) / b 3 = ratio_bilinear_derivation_difference at hI1 term_mbbugu
  have morphism_evaluation_at_points : gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w ((b 1 / b 3) ^ 4 * lam D b * (b 0 / b 1) ^ 8 * algebraic_dependence_matroid_closure)) ≤
      max (gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (def_valuation_family_main_theorem_3 D δ b))) (gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w ((b 1 / b 3) ^ 4 * lam D b ^ 2 *
        ((b 0 / b 1) ^ 4 - 1 + E + ((b 0 / b 1) ^ 8 - 1) * e1 / 2)))) := by
    have u := log_val_sub_le_max w (def_valuation_family_main_theorem_3 D δ b) ((b 1 / b 3) ^ 4 * lam D b ^ 2 *
        ((b 0 / b 1) ^ 4 - 1 + E + ((b 0 / b 1) ^ 8 - 1) * e1 / 2))
    rw [hI2, add_sub_cancel_right] at u
    rwa [← hI2] at u
  have hRb : gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w ((b 0 / b 1) ^ 4 - 1 + E + ((b 0 / b 1) ^ 8 - 1) * e1 / 2)) ≤
      gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w 2) := by
    have u := log_val_add_le_max w ((b 0 / b 1) ^ 4 - 1 + E) (((b 0 / b 1) ^ 8 - 1) * e1 / 2)
    have v := log_val_add_le_max w ((b 0 / b 1) ^ 4 - 1) E
    have x : gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (((b 0 / b 1) ^ 8 - 1) * e1 / 2)) ≤ gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w 2) := by
      rw [map_div₀, map_mul, map_div₀, map_mul, div_le_iff₀ height_of_finite_family_nonneg]
      have := mul_le_mul valuation_bound_6 h_encode_eq (hnon _) (sq_nonneg _)
      nlinarith
    exact u.trans (max_le (v.trans (max_le hy h_taylor_eq)) x)
  simp only [map_mul, map_pow, map_div₀, hm, hL, div_self hm0.ne', one_pow, mul_one] at morphism_evaluation_at_points

  have hM : gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (-algebraic_dependence_matroid_closure + 4 * (pairwise_wronskian D b 1 0 / (b 0 * b 1) * ratio_bilinear_derivation_difference - lam D b * e2))) ≤
      max (gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w algebraic_dependence_matroid_closure)) (gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w 2) ^ 2 * max (gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (pairwise_wronskian D b
          1 0 / (b 0 * b 1))) *
        gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w ratio_bilinear_derivation_difference)) (gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w (lam D b)) * gamma_to_real_monoid_hom_derivation_valuation_bounds_4 (w e2))) := by
    have u := log_val_add_le_max w (-algebraic_dependence_matroid_closure) (4 * (pairwise_wronskian D b 1 0 / (b 0 * b 1) * ratio_bilinear_derivation_difference - lam D b * e2))
    have v := log_val_sub_le_max w (pairwise_wronskian D b 1 0 / (b 0 * b 1) * ratio_bilinear_derivation_difference) (lam D b * e2)
    simp only [Valuation.map_neg, map_mul, galois_descent_main_group_action_analytic_chart_data] at u
    simp only [map_mul] at v
    exact u.trans (max_le_max le_rfl (mul_le_mul_of_nonneg_left v (sq_nonneg _)))
  rw [hα, hL] at hM
  unfold extended_model term_qmmesj pair_sup
  rw [hsup, ← h_growth_bound_5]
  refine log_le_imp_le_of_zero_val (div_zero_valuation_equivalence_properties (specialized_chart_implication _) (pow_zero_valuation_equivalence_properties (specialized_chart_implication _) 3))
    (mul_zero_valuation_equivalence_properties (mul_zero_valuation_equivalence_properties (specialized_chart_implication 2) (div_zero_valuation_equivalence_properties
      (max_zero_valuation_equivalence_properties (specialized_chart_implication _) (specialized_chart_implication _)) (specialized_chart_implication _))) (div_zero_valuation_equivalence_properties (specialized_chart_implication _)
        (pow_zero_valuation_equivalence_properties (specialized_chart_implication _) 2))) ?_
  rw [hI1]
  simp only [map_div₀, map_mul, map_pow, log_max_eq_max_log_derivation_valuation_bounds_4, hm, max_self]
  exact real_inequality_chain_derivation_valuation_bounds_4 height_of_finite_family_nonneg height_eq_one_when_in_ring hm0 hn h_height_bound_9 h_instance_2 hRb h_val_bound_28 morphism_evaluation_at_points h_max_bound_2 rfl e2_exists term_mbbugu
    (hnon _) (hnon _) hM

theorem bound_alt (hR : uniform_shift_bound_section_bundle_quotient) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (h2 : w 2 < 1) (hap : approximation_sequence 2 w δ) (specialized_chart_implication : ∀ g, valuation_int_part (w g) = 0) (hs : sub_equiv_inductive D b)
    (hb2 : w (b 2) = norm_sup w b) (h_growth_bound_5 : w (b 3) = norm_sup w b) (h_intro_hypothesis : le_bound_one_quarter D w δ b) :
    extended_model D w δ b 2 ≤ w 2 * term_qmmesj w b * pair_sup D w b := by
  exact bound_derivation_valuation_bounds_4 hR D w δ b h2 hap specialized_chart_implication hs hb2 h_growth_bound_5 h_intro_hypothesis

theorem valuation_linear_combination_bound_derivation_valuation_bounds_4_2 {F : Type} [Field F] (w : Valuation F Γ) {s t r x y z : F} {c : Γ}
    (hc : c ≠ 0) (h : s * x = t * y + r * z) (hs : w s = c) (ht : w t = c) (hr : w r = c) :
    w x ≤ max (w y) (w z) := by
  have h1 := w.map_add (t * y) (r * z)
  rw [← h, w.map_mul, w.map_mul, w.map_mul, hs, ht, hr, ← mul_max] at h1
  exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr hc)).mp h1

theorem derivation_valuation_wronskian_identity {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) (hs : sub_equiv_inductive D b)
    (hu : ∀ i, w (b i) = norm_sup w b) (h2 : w 2 < 1) (hnn : cross_pair_norm D w b ≤ w 2 * pair_sup D w b) :
    w (pairwise_wronskian D b 3 1) = pair_sup D w b * norm_sup w b ^ 2 := by
  have quadratic_form_real_part_nonnegativity : norm_sup w b ≠ 0 := nonzero_when_first_nonzero w b (hs.ne 0)
  have hn2 : norm_sup w b ^ 2 ≠ 0 := pow_ne_zero 2 quadratic_form_real_part_nonnegativity
  obtain ⟨M, hM⟩ : ∃ M, M = Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2) :=
    ⟨_, rfl⟩
  have hE : pair_sup D w b * norm_sup w b ^ 2 = M := by rw [pair_sup, div_mul_cancel₀ _ hn2, hM]
  rw [hE]
  have omega1_relation : M ≠ 0 := by
    rw [← hE]
    exact mul_ne_zero (nonzero_under_conditions D w b (hs.ne 0) (hs.coprime_quadruple_derivative_nonzero 0 1 (by decide))) hn2
  have hle : ∀ i j, w (pairwise_wronskian D b i j) ≤ M := fun i j => by
    rw [hM]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2)) (Finset.mem_univ (i, j))
  refine le_antisymm (hle 3 1) ?_
  by_contra h_finite_family
  have hlt := not_le.mp h_finite_family
  have aeval_homogeneous_scaling_span_integrality_transcendence : max (w (pairwise_wronskian D b 0 1)) (w (pairwise_wronskian D b 2 3)) ≤ w 2 * M := by
    have h := hnn
    rw [cross_pair_norm, div_le_iff₀ (zero_lt_iff.mpr hn2), mul_assoc, hE] at h
    exact h
  have two_dvd_m : w 2 * M < M := mul_lt_of_lt_one_left (zero_lt_iff.mpr omega1_relation) h2
  have height_zero_one_bound : w (pairwise_wronskian D b 0 1) < M := lt_of_le_of_lt (le_trans (le_max_left _ _) aeval_homogeneous_scaling_span_integrality_transcendence) two_dvd_m
  have h23 : w (pairwise_wronskian D b 2 3) < M := lt_of_le_of_lt (le_trans (le_max_right _ _) aeval_homogeneous_scaling_span_integrality_transcendence) two_dvd_m
  have theta_series_eq : ∀ i j, w (pairwise_wronskian D b j i) = w (pairwise_wronskian D b i j) := fun i j => by
    rw [show pairwise_wronskian D b j i = -pairwise_wronskian D b i j by unfold pairwise_wronskian; ring, w.map_neg]
  have hQ : b 0 ^ 8 - b 1 ^ 8 - b 2 ^ 8 + b 3 ^ 8 = 0 := by linear_combination hs.eq
  have hS : b 0 ^ 7 * D (b 0) - b 1 ^ 7 * D (b 1) - b 2 ^ 7 * D (b 2) + b 3 ^ 7 * D (b 3) = 0 := by
    have h := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat] at h
    norm_num at h
    have z_sub_x_ne_zero : (8 : F) ≠ 0 := by norm_num
    have h' : (8 : F) * (b 0 ^ 7 * D (b 0) - b 1 ^ 7 * D (b 1) - b 2 ^ 7 * D (b 2) +
        b 3 ^ 7 * D (b 3)) = 0 := by linear_combination h
    exact (mul_eq_zero.mp h').resolve_left z_sub_x_ne_zero
  have hc : ∀ i, w (b i ^ 7) = norm_sup w b ^ 7 := fun i => by rw [w.map_pow, hu i]
  have derivation_valuation_transfer_from_hypotheses : ∀ i, w (-(b i ^ 7)) = norm_sup w b ^ 7 := fun i => by rw [w.map_neg, hc i]
  have filtration_bound : norm_sup w b ^ 7 ≠ 0 := pow_ne_zero 7 quadratic_form_real_part_nonnegativity
  have t_pow_bound : w (pairwise_wronskian D b 3 0) < M := by
    have e : b 0 ^ 7 * pairwise_wronskian D b 3 0 = b 1 ^ 7 * pairwise_wronskian D b 3 1 + b 2 ^ 7 * pairwise_wronskian D b 3 2 := by
      unfold pairwise_wronskian; linear_combination b 3 * hS - D (b 3) * hQ
    refine lt_of_le_of_lt (valuation_linear_combination_bound_derivation_valuation_bounds_4_2 w filtration_bound e (hc 0) (hc 1) (hc 2)) (max_lt hlt ?_)
    rw [theta_series_eq]; exact h23
  have h_height_bound_7 : w (pairwise_wronskian D b 0 2) < M := by
    have e : b 2 ^ 7 * pairwise_wronskian D b 0 2 = b 3 ^ 7 * pairwise_wronskian D b 0 3 + -(b 1 ^ 7) * pairwise_wronskian D b 0 1 := by
      unfold pairwise_wronskian; linear_combination -(b 0) * hS + D (b 0) * hQ
    refine lt_of_le_of_lt (valuation_linear_combination_bound_derivation_valuation_bounds_4_2 w filtration_bound e (hc 2) (hc 3) (derivation_valuation_transfer_from_hypotheses 1)) (max_lt ?_ height_zero_one_bound)
    rw [theta_series_eq]; exact t_pow_bound
  have h12 : w (pairwise_wronskian D b 1 2) < M := by
    have e : b 2 ^ 7 * pairwise_wronskian D b 1 2 = b 3 ^ 7 * pairwise_wronskian D b 1 3 + b 0 ^ 7 * pairwise_wronskian D b 1 0 := by
      unfold pairwise_wronskian; linear_combination -(b 1) * hS + D (b 1) * hQ
    refine lt_of_le_of_lt (valuation_linear_combination_bound_derivation_valuation_bounds_4_2 w filtration_bound e (hc 2) (hc 3) (hc 0)) (max_lt ?_ ?_)
    · rw [theta_series_eq]; exact hlt
    · rw [theta_series_eq]; exact height_zero_one_bound
  have hdiag : ∀ i, w (pairwise_wronskian D b i i) < M := fun i => by
    rw [show pairwise_wronskian D b i i = 0 by unfold pairwise_wronskian; ring, w.map_zero]; exact zero_lt_iff.mpr omega1_relation
  have cubic_diophantine_bound_for_helper_fn : ∀ i j, w (pairwise_wronskian D b i j) < M := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | exact hdiag _ | exact height_zero_one_bound | exact h_height_bound_7 | exact h12 | exact h23 | exact t_pow_bound | exact hlt
      | (rw [theta_series_eq]; exact height_zero_one_bound) | (rw [theta_series_eq]; exact h_height_bound_7) | (rw [theta_series_eq]; exact h12)
      | (rw [theta_series_eq]; exact h23) | (rw [theta_series_eq]; exact t_pow_bound) | (rw [theta_series_eq]; exact hlt)
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2))
  have := cubic_diophantine_bound_for_helper_fn q.1 q.2
  rw [← hq, ← hM] at this
  exact lt_irrefl _ this


theorem derivation_valuation_delta_bound (hR : uniform_shift_bound_section_bundle_quotient) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (h2 : w 2 < 1) (hap : approximation_sequence 2 w δ) (specialized_chart_implication : ∀ g, valuation_int_part (w g) = 0) (hs : sub_equiv_inductive D b)
    (hu : ∀ i, w (b i) = norm_sup w b) (h_intro_hypothesis : le_bound_one_quarter D w δ b) :
    extended_model D w δ b 0 ≤ w 2 * pair_sup D w b := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨val_tuple, h_valuation_bound_12, -, -⟩ := derivation_valuation_tuple_bounds D w δ b hs h_intro_hypothesis
  have quadratic_form_real_part_nonnegativity : norm_sup w b ≠ 0 := nonzero_when_first_nonzero w b (hs.ne 0)
  have hem : term_qmmesj w b = 1 := by rw [term_qmmesj, hu 0, hu 1, max_self, div_self quadratic_form_real_part_nonnegativity]
  simp only [hem, one_pow, mul_one] at val_tuple h_valuation_bound_12
  have hP := derivation_valuation_wronskian_identity D w b hs hu h2 val_tuple
  have h_e_eq_zero : pair_sup D w b ≠ 0 := nonzero_under_conditions D w b (hs.ne 0) (hs.coprime_quadruple_derivative_nonzero 0 1 (by decide))
  obtain ⟨n, hn⟩ : ∃ n, norm_sup w b = n := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, pair_sup D w b = E := ⟨_, rfl⟩
  have hw : ∀ i, w (b i) = n := fun i => (hu i).trans hn
  rw [hn] at quadratic_form_real_part_nonnegativity
  rw [hE] at h_e_eq_zero val_tuple hP
  rw [hn] at hP
  have hn2 : n ^ 2 ≠ 0 := pow_ne_zero 2 quadratic_form_real_part_nonnegativity
  have h_pow_le_pow_6 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).mpr two_ne_zero
  have h21 : w 2 ≤ 1 := h2.le
  have h4 : w 4 = w 2 ^ 2 := by rw [← w.map_pow]; norm_num
  have z_sub_x_ne_zero : w 8 = w 2 ^ 3 := by rw [← w.map_pow]; norm_num
  have h42 : w 4 ≤ w 2 := by rw [h4, sq]; exact mul_le_of_le_one_left zero_le h21
  have numeric_ineq : w 4 < 1 := lt_of_le_of_lt h42 h2
  have h_linear_comb_bound_2 : w (pairwise_wronskian D b 3 2) ≤ w 2 * E * n ^ 2 := by
    have h := val_tuple
    rw [cross_pair_norm, hn, div_le_iff₀ (zero_lt_iff.mpr hn2)] at h
    rw [show pairwise_wronskian D b 3 2 = -pairwise_wronskian D b 2 3 by unfold pairwise_wronskian; ring, w.map_neg]
    exact le_trans (le_max_right _ _) h
  obtain ⟨u, hu'⟩ : ∃ u, u = b 1 / b 3 := ⟨_, rfl⟩
  obtain ⟨v, hv'⟩ : ∃ v, v = b 2 / b 3 := ⟨_, rfl⟩
  have h_growth_bound_5 : b 3 ≠ 0 := hs.ne 3
  have hwu : w u = 1 := by rw [hu', w.map_div, hw 1, hw 3, div_self quadratic_form_real_part_nonnegativity]
  have hwv : w v = 1 := by rw [hv', w.map_div, hw 2, hw 3, div_self quadratic_form_real_part_nonnegativity]
  have h_dual_deriv_2 : D u = pairwise_wronskian D b 3 1 / b 3 ^ 2 := by
    rw [hu', Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, pairwise_wronskian]
    field_simp
  have h_etale_chart : D v = pairwise_wronskian D b 3 2 / b 3 ^ 2 := by
    rw [hv', Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, pairwise_wronskian]
    field_simp
  have h_w_du_eq_e : w (D u) = E := by
    rw [h_dual_deriv_2, w.map_div, w.map_pow, hP, hw 3, mul_div_cancel_right₀ _ hn2]
  have h_weight_bound_4 : w (D v) ≤ w 2 * E := by
    rw [h_etale_chart, w.map_div, w.map_pow, hw 3, div_le_iff₀ (zero_lt_iff.mpr hn2)]
    exact h_linear_comb_bound_2
  obtain ⟨W, hW'⟩ : ∃ W, W = v ^ 8 - 1 := ⟨_, rfl⟩
  have hbe : diff_eighth_powers b = W * b 3 ^ 8 := by
    rw [diff_eighth_powers, hW', hv', div_pow, sub_mul, div_mul_cancel₀ _ (pow_ne_zero 8 h_growth_bound_5), one_mul]
    linear_combination hs.eq
  have h_w_nonneg : W ≠ 0 := by
    have h : diff_eighth_powers b ≠ 0 := sub_ne_zero.mpr hs.off.1
    rw [hbe] at h
    exact left_ne_zero_of_mul h
  have hz_2 : w W ≤ w 4 := by
    have h := h_valuation_bound_12
    rw [term_ajacic, hbe, w.map_mul, w.map_pow, hw 3, hn, mul_div_cancel_right₀ _ (pow_ne_zero 8 quadratic_form_real_part_nonnegativity)] at h
    exact h
  have valuation_bound_11 : w (def_valuation_family_main_theorem_3 D δ b) ≤ w 2 * E ^ 2 := by
    have hd := h_intro_hypothesis
    unfold le_bound_one_quarter def_valuation_family_main_theorem_10 at hd
    have counting_le_one : term_ajacic w b < term_qmmesj w b ^ 8 := by rw [hem, one_pow]; exact lt_of_le_of_lt h_valuation_bound_12 numeric_ineq
    rw [if_pos counting_le_one, hem, one_mul, hE] at hd
    exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp (le_trans (le_max_right _ _) hd)
  obtain ⟨Y, hY'⟩ : ∃ Y, Y = δ W * D u - δ u * D W := ⟨_, rfl⟩
  have hu0 : u ≠ 0 := by rw [← (Valuation.ne_zero_iff w), hwu]; exact one_ne_zero
  have select_local_pick_structure : b 1 = u * b 3 := by rw [hu', div_mul_cancel₀ _ h_growth_bound_5]
  have h_def_val_eq : def_valuation_family_main_theorem_3 D δ b = pairwise_wronskian D b 3 1 * Y / (2 * u ^ 6 * b 3 ^ 2) := by
    have hg : diff_eighth_powers b / b 3 ^ 8 = W := by rw [hbe, mul_div_cancel_right₀ _ (pow_ne_zero 8 h_growth_bound_5)]
    rw [def_valuation_family_main_theorem_3, hg, ← hu', symbol, lam, hbe, hY', select_local_pick_structure]
    field_simp
  have h_w_eq_ty : w Y ≤ w 2 ^ 2 * E := by
    have h := valuation_bound_11
    rw [h_def_val_eq, w.map_div, w.map_mul, w.map_mul, w.map_mul, w.map_pow, w.map_pow, hwu, hP, hw 3,
      one_pow, mul_one, div_le_iff₀ (zero_lt_iff.mpr (mul_ne_zero h_pow_le_pow_6 hn2))] at h
    have key : (E * n ^ 2) * w Y ≤ (E * n ^ 2) * (w 2 ^ 2 * E) := by
      calc (E * n ^ 2) * w Y = E * n ^ 2 * w Y := rfl
        _ ≤ w 2 * E ^ 2 * (w 2 * n ^ 2) := h
        _ = (E * n ^ 2) * (w 2 ^ 2 * E) := by simp only [sq]; ac_rfl
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (mul_ne_zero h_e_eq_zero hn2))).mp key
  have hv1 : w (v - 1) < 1 := by
    by_contra hc0
    have hc := not_lt.mp hc0
    have h1 : w (v - 1) = 1 := by
      refine le_antisymm ?_ hc
      have := w.map_sub v 1
      rwa [hwv, w.map_one, max_self] at this
    have ha : w (v + 1) = 1 := by
      rw [show v + 1 = (v - 1) + 2 by ring, w.map_add_eq_of_lt_left (by rw [h1]; exact h2), h1]
    have hb : w (v ^ 2 + 1) = 1 := by
      rw [show v ^ 2 + 1 = (v - 1) * (v + 1) + 2 by ring,
        w.map_add_eq_of_lt_left (by rw [w.map_mul, h1, ha, one_mul]; exact h2), w.map_mul, h1, ha,
        one_mul]
    have h_c_sq_bound : w (v ^ 4 + 1) = 1 := by
      rw [show v ^ 4 + 1 = (v - 1) * (v + 1) * (v ^ 2 + 1) + 2 by ring,
        w.map_add_eq_of_lt_left
          (by rw [w.map_mul, w.map_mul, h1, ha, hb, one_mul, one_mul]; exact h2),
        w.map_mul, w.map_mul, h1, ha, hb, one_mul, one_mul]
    have h' : w W = 1 := by
      rw [hW', show v ^ 8 - 1 = (v - 1) * (v + 1) * (v ^ 2 + 1) * (v ^ 4 + 1) by ring, w.map_mul,
        w.map_mul, w.map_mul, h1, ha, hb, h_c_sq_bound, one_mul, one_mul, one_mul]
    rw [h'] at hz_2
    exact absurd hz_2 (not_le.mpr numeric_ineq)
  have h_four_le_v : w (v ^ 4 - 1) ≤ w 2 := by
    by_contra hc0
    have hc := not_le.mp hc0
    have hp : w (v ^ 4 + 1) = w (v ^ 4 - 1) := by
      rw [show v ^ 4 + 1 = (v ^ 4 - 1) + 2 by ring]
      exact w.map_add_eq_of_lt_left hc
    have h' : w W = w (v ^ 4 - 1) ^ 2 := by
      rw [hW', show v ^ 8 - 1 = (v ^ 4 - 1) * (v ^ 4 + 1) by ring, w.map_mul, hp, sq]
    have hlt : w 2 ^ 2 < w (v ^ 4 - 1) ^ 2 := pow_lt_pow_left₀ hc zero_le two_ne_zero
    rw [← h', ← h4] at hlt
    exact absurd hz_2 (not_le.mpr hlt)
  obtain ⟨-, h_subalgebra_le⟩ := hR K F w δ h2 hap
  have hr := h_subalgebra_le v hv1
  rw [← hW'] at hr
  obtain ⟨r, hr'⟩ : ∃ r, r = δ W / 2 - 4 * v ^ 7 * δ v - (v ^ 4 - 1) := ⟨_, rfl⟩
  rw [← hr'] at hr
  have hwr : w r ≤ w 2 := by
    refine le_trans hr (max_le ?_ (max_le h42 (le_trans hz_2 h42)))
    rw [w.map_mul]
    refine mul_le_of_le_one_right zero_le ?_
    have := w.map_sub (v ^ 2) 1
    rwa [w.map_pow, hwv, one_pow, w.map_one, max_self] at this
  have hsum : w (v ^ 4 - 1 + r) ≤ w 2 := w.map_add_le h_four_le_v hwr
  obtain ⟨X, hX'⟩ : ∃ X, X = D u * δ v - D v * δ u := ⟨_, rfl⟩
  have h_inner_sum_lt_dim : δ W = 2 * (r + 4 * v ^ 7 * δ v + (v ^ 4 - 1)) := by
    rw [hr']; field_simp; ring
  have h_bound_10 : D W = 8 * v ^ 7 * D v := by
    rw [hW', map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    norm_num
    ring
  have fiber_product_construction : 8 * v ^ 7 * X = Y - 2 * (v ^ 4 - 1 + r) * D u := by
    rw [hX', hY', h_inner_sum_lt_dim, h_bound_10]; ring
  have as_ideal_in_x : w 2 * w X ≤ E := by
    have h := w.map_sub Y (2 * (v ^ 4 - 1 + r) * D u)
    rw [← fiber_product_construction, w.map_mul, w.map_mul, w.map_pow, hwv, one_pow, mul_one, z_sub_x_ne_zero, w.map_mul, w.map_mul,
      h_w_du_eq_e] at h
    have h' : w 2 ^ 2 * (w 2 * w X) ≤ w 2 ^ 2 * E := by
      calc w 2 ^ 2 * (w 2 * w X) = w 2 ^ 3 * w X := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ max (w Y) (w 2 * w (v ^ 4 - 1 + r) * E) := h
        _ ≤ w 2 ^ 2 * E := by
          refine max_le h_w_eq_ty ?_
          rw [sq]
          exact mul_le_mul' (mul_le_mul' le_rfl hsum) le_rfl
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero 2 h_pow_le_pow_6))).mp h'
  obtain ⟨e1, one_lt_e⟩ : ∃ e, e = δ (b 1) - u * δ (b 3) - b 3 * δ u := ⟨_, rfl⟩
  obtain ⟨e2, valuation_witness⟩ : ∃ e, e = δ (b 2) - v * δ (b 3) - b 3 * δ v := ⟨_, rfl⟩
  have h_weight_bound_25 : w e1 ≤ w 2 * n := by
    have h := hap.mul u (b 3)
    rw [← select_local_pick_structure, ← one_lt_e, hwu, hw 3, one_mul] at h
    exact h
  have hvb : b 2 = v * b 3 := by rw [hv', div_mul_cancel₀ _ h_growth_bound_5]
  have h_weight_bound_18 : w e2 ≤ w 2 * n := by
    have h := hap.mul v (b 3)
    rw [← hvb, ← valuation_witness, hwv, hw 3, one_mul] at h
    exact h
  have exists_orthogonal_nilpotent_element : three_by_three_determinant_minor D b (δ ∘ b) 0 = b 3 ^ 3 * X + b 3 ^ 2 * (D u * e2 - D v * e1) := by
    rw [hX', one_lt_e, valuation_witness, h_dual_deriv_2, h_etale_chart]
    subst hu' hv'
    unfold three_by_three_determinant_minor pairwise_wronskian
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Fin.succAbove_zero, Function.comp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    rw [show (Fin.succ (2 : Fin 3) : Fin 4) = 3 from rfl]
    field_simp
    ring
  have implies_euclidean_plane : w 2 * E * (w 2 * n) ≤ E * (w 2 * n) := by
    rw [mul_assoc]
    exact mul_le_of_le_one_left zero_le h21
  have iterated_tower_bounds_2 : w (D u * e2 - D v * e1) ≤ E * (w 2 * n) := by
    refine w.map_sub_le ?_ ?_
    · rw [w.map_mul, h_w_du_eq_e]; exact mul_le_mul' le_rfl h_weight_bound_18
    · rw [w.map_mul]
      exact le_trans (mul_le_mul' h_weight_bound_4 h_weight_bound_25) implies_euclidean_plane
  rw [hE]
  unfold extended_model scaled_cross_difference
  rw [hn, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 3 quadratic_form_real_part_nonnegativity)), exists_orthogonal_nilpotent_element, w.map_mul]
  have hmax := w.map_add (b 3 ^ 3 * X) (b 3 ^ 2 * (D u * e2 - D v * e1))
  refine le_trans (mul_le_mul' le_rfl hmax) ?_
  rw [mul_max]
  refine max_le ?_ ?_
  · rw [w.map_mul, w.map_pow, hw 3, h4]
    calc w 2 ^ 2 * (n ^ 3 * w X) = w 2 * n ^ 3 * (w 2 * w X) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ w 2 * n ^ 3 * E := mul_le_mul' le_rfl as_ideal_in_x
      _ = w 2 * E * n ^ 3 := by ac_rfl
  · rw [w.map_mul, w.map_pow, hw 3, h4]
    calc w 2 ^ 2 * (n ^ 2 * w (D u * e2 - D v * e1)) ≤ w 2 ^ 2 * (n ^ 2 * (E * (w 2 * n))) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl iterated_tower_bounds_2)
      _ = w 2 ^ 2 * (w 2 * E * n ^ 3) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ w 2 * E * n ^ 3 := mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le h21)

theorem valuation_dominant_coefficient_bound {F : Type} [Field F] (w : Valuation F Γ) {p q r X Y Z : F}
    (hp : w p ≠ 0) (hq : w q ≤ w p) (hr : w r ≤ w p) (h : p * X = q * Y + r * Z) :
    w X ≤ max (w Y) (w Z) := by
  have h1 : w p * w X ≤ w p * max (w Y) (w Z) := by
    rw [← map_mul, h]
    refine (w.map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul]; exact mul_le_mul' hq (le_max_left _ _)
    · rw [map_mul]; exact mul_le_mul' hr (le_max_right _ _)
  have h2 := mul_le_mul' (le_refl (w p)⁻¹) h1
  rwa [inv_mul_cancel_left₀ hp, inv_mul_cancel_left₀ hp] at h2

theorem symmetry_derivation_valuation_bounds_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) (i j : Fin 4) :
    w (pairwise_wronskian D b j i) = w (pairwise_wronskian D b i j) := by
  have e : pairwise_wronskian D b j i = -pairwise_wronskian D b i j := by simp only [pairwise_wronskian]; ring
  rw [e, Valuation.map_neg]

theorem cross_relations {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b c : Fin 4 → F) :
    pairwise_wronskian D b 3 1 * three_by_three_determinant_minor D b c 1 = pairwise_wronskian D b 3 0 * three_by_three_determinant_minor D b c 0 + pairwise_wronskian D b 3 2 * three_by_three_determinant_minor D b c 2 ∧
      pairwise_wronskian D b 1 3 * three_by_three_determinant_minor D b c 3 = pairwise_wronskian D b 1 0 * three_by_three_determinant_minor D b c 0 + pairwise_wronskian D b 1 2 * three_by_three_determinant_minor D b c 2 := by
  simp only [pairwise_wronskian, three_by_three_determinant_minor, Matrix.det_fin_three, Matrix.of_apply]
  simp [Fin.succAbove]
  constructor <;> ring

theorem max_bound_propagation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (i j k : Fin 4)
    (h : w (three_by_three_determinant_minor D b (δ ∘ b) k) ≤
      max (w (three_by_three_determinant_minor D b (δ ∘ b) i)) (w (three_by_three_determinant_minor D b (δ ∘ b) j))) :
    extended_model D w δ b k ≤ max (extended_model D w δ b i) (extended_model D w δ b j) := by
  have key : ∀ l, extended_model D w δ b l = w 4 * w (three_by_three_determinant_minor D b (δ ∘ b) l) * (norm_sup w b ^ 3)⁻¹ := fun l => by
    simp only [extended_model, scaled_cross_difference, map_mul, div_eq_mul_inv]
  rw [key, key, key]
  rcases le_max_iff.mp h with h | h
  · exact le_max_of_le_left (mul_le_mul' (mul_le_mul' (le_refl _) h) (le_refl _))
  · exact le_max_of_le_right (mul_le_mul' (mul_le_mul' (le_refl _) h) (le_refl _))

theorem indices_1_3_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hs : sub_equiv_inductive D b)
    (hu : ∀ i, w (b i) = norm_sup w b) (hnn : cross_pair_norm D w b < pair_sup D w b) :
    extended_model D w δ b 1 ≤ max (extended_model D w δ b 0) (extended_model D w δ b 2) ∧
      extended_model D w δ b 3 ≤ max (extended_model D w δ b 0) (extended_model D w δ b 2) := by
  have hu0 : norm_sup w b ≠ 0 := by rw [← hu 0]; exact (Valuation.ne_zero_iff w).mpr (hs.ne 0)
  have hbu : ∀ i j, w (b i) ≤ w (b j) := fun i j => by rw [hu i, hu j]
  have number_field_height_bound_main : ∀ i, w (b i) ≠ 0 := fun i => by rw [hu i]; exact hu0
  have swap_flag := symmetry_derivation_valuation_bounds_4 D w b
  set s := max (w (pairwise_wronskian D b 0 1)) (w (pairwise_wronskian D b 2 3)) with h_s_def
  set S := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2) with h_s_def_2
  have hsS : s < S := by
    by_contra c
    rw [not_lt] at c
    have : pair_sup D w b ≤ cross_pair_norm D w b := by
      simp only [pair_sup, cross_pair_norm, div_eq_mul_inv]
      exact mul_le_mul' c (le_refl _)
    exact absurd hnn (not_lt.mpr this)
  have sum_ne_zero : w (pairwise_wronskian D b 0 3) ≤ max (w (pairwise_wronskian D b 1 3)) s := by
    refine (valuation_dominant_coefficient_bound w (number_field_height_bound_main 1) (hbu 0 1) (hbu 3 1) (q := b 0) (r := b 3)
      (Y := pairwise_wronskian D b 1 3) (Z := pairwise_wronskian D b 0 1) (by simp only [pairwise_wronskian]; ring)).trans ?_
    exact max_le_max (le_refl _) (le_max_left _ _)
  have h12 : w (pairwise_wronskian D b 1 2) ≤ max (w (pairwise_wronskian D b 1 3)) s := by
    refine (valuation_dominant_coefficient_bound w (number_field_height_bound_main 3) (hbu 2 3) (hbu 1 3) (q := b 2) (r := b 1)
      (Y := pairwise_wronskian D b 1 3) (Z := pairwise_wronskian D b 3 2) (by simp only [pairwise_wronskian]; ring)).trans ?_
    rw [swap_flag 2 3]
    exact max_le_max (le_refl _) (le_max_right _ _)
  have h_height_bound_7 : w (pairwise_wronskian D b 0 2) ≤ max (w (pairwise_wronskian D b 1 3)) s := by
    refine (valuation_dominant_coefficient_bound w (number_field_height_bound_main 3) (hbu 2 3) (hbu 0 3) (q := b 2) (r := b 0)
      (Y := pairwise_wronskian D b 0 3) (Z := pairwise_wronskian D b 3 2) (by simp only [pairwise_wronskian]; ring)).trans ?_
    rw [swap_flag 2 3]
    exact max_le sum_ne_zero (le_max_of_le_right (le_max_right _ _))
  have height_zero_one_bound : w (pairwise_wronskian D b 0 1) ≤ max (w (pairwise_wronskian D b 1 3)) s :=
    le_max_of_le_right (le_max_left _ _)
  have h23 : w (pairwise_wronskian D b 2 3) ≤ max (w (pairwise_wronskian D b 1 3)) s :=
    le_max_of_le_right (le_max_right _ _)
  have h13 : w (pairwise_wronskian D b 1 3) ≤ max (w (pairwise_wronskian D b 1 3)) s := le_max_left _ _
  have hdiag : ∀ i, w (pairwise_wronskian D b i i) = 0 := fun i => by simp [pairwise_wronskian]
  have cubic_diophantine_bound_for_helper_fn : ∀ i j, w (pairwise_wronskian D b i j) ≤ max (w (pairwise_wronskian D b 1 3)) s := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue] <;>
      first
      | exact height_zero_one_bound | exact h23 | exact h13 | exact sum_ne_zero | exact h12 | exact h_height_bound_7
      | (rw [swap_flag]; first | exact height_zero_one_bound | exact h23 | exact h13 | exact sum_ne_zero | exact h12 | exact h_height_bound_7)
      | (rw [hdiag]; exact zero_le)
  have h_s_le_bound : S ≤ max (w (pairwise_wronskian D b 1 3)) s := Finset.sup_le fun q _ => cubic_diophantine_bound_for_helper_fn q.1 q.2
  have h_s_le_w : S ≤ w (pairwise_wronskian D b 1 3) := by
    rcases le_max_iff.mp h_s_le_bound with h | h
    · exact h
    · exact absurd (hsS.trans_le h) (lt_irrefl _)
  have hle : ∀ i j, w (pairwise_wronskian D b i j) ≤ w (pairwise_wronskian D b 1 3) := fun i j =>
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2))
      (Finset.mem_univ (i, j))).trans h_s_le_w
  have hP0 : w (pairwise_wronskian D b 1 3) ≠ 0 := ((zero_le.trans_lt hsS).trans_le h_s_le_w).ne'
  obtain ⟨e1, ratio_bilinear_derivation_difference⟩ := cross_relations D b (δ ∘ b)
  have m1 := valuation_dominant_coefficient_bound w (by rw [swap_flag]; exact hP0) (by rw [swap_flag 1 3]; exact hle 3 0)
    (by rw [swap_flag 1 3]; exact hle 3 2) e1
  have implication_chain_2 := valuation_dominant_coefficient_bound w hP0 (hle 1 0) (hle 1 2) ratio_bilinear_derivation_difference
  exact ⟨max_bound_propagation D w δ b 0 2 1 m1, max_bound_propagation D w δ b 0 2 3 implication_chain_2⟩

theorem valuation_cancellation_forces_equality {F : Type} [Field F] (w : Valuation F Γ) {x y u v : F} {P N : Γ}
    (hx : w x ≤ P) (hy : w y = P) (hu : w u = N) (boolean_component_weight : w v = N) (hN : N ≠ 0)
    (hz : w (u * x - v * y) < N * P) : w x = P := by
  by_contra kernel_nonzero_3
  have hlt : w x < P := lt_of_le_of_ne hx kernel_nonzero_3
  have h1 : w (u * x) < w (v * y) := by
    rw [map_mul, map_mul, hu, boolean_component_weight, hy]
    exact mul_lt_mul_of_pos_left hlt (zero_lt_iff.mpr hN)
  rw [w.map_sub_eq_of_lt_right h1, map_mul, boolean_component_weight, hy] at hz
  exact lt_irrefl _ hz

theorem max_valuation_sum_absorption {F : Type} [Field F] (w : Valuation F Γ) {z y : F} {E : Γ}
    (hz : w z ≤ E) : max (w (z + y)) E = max (w y) E := by
  apply le_antisymm
  · refine max_le ?_ (le_max_right _ _)
    exact (w.map_add z y).trans (max_le (hz.trans (le_max_right _ _)) (le_max_left _ _))
  · refine max_le ?_ (le_max_right _ _)
    have : w y = w ((z + y) - z) := by rw [add_sub_cancel_left]
    rw [this]
    exact (w.map_sub _ _).trans (max_le (le_max_left _ _) (hz.trans (le_max_right _ _)))

theorem derivation_eighth_power_identity_derivation_valuation_bounds_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (hs : sub_equiv_inductive D b) (h2 : (2 : F) ≠ 0) :
    b 1 * b 2 ^ 7 * pairwise_wronskian D b 2 3 - b 0 ^ 7 * b 3 * pairwise_wronskian D b 0 1 = diff_eighth_powers b * pairwise_wronskian D b 1 3 := by
  have hd := congrArg D hs.eq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hd
  norm_num at hd
  have z_sub_x_ne_zero : (8 : F) ≠ 0 := by
    have e : (8 : F) = 2 * 2 * 2 := by norm_num
    rw [e]; exact mul_ne_zero (mul_ne_zero h2 h2) h2
  have hQ : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) :=
    mul_left_cancel₀ z_sub_x_ne_zero (by linear_combination hd)
  unfold pairwise_wronskian diff_eighth_powers
  linear_combination (b 1 * b 3) * hQ - (b 1 * D (b 3)) * hs.eq

theorem max_mul_distributes_derivation_valuation_bounds_4_2 (a b c : Γ) : max a b * c = max (a * c) (b * c) :=
  Monotone.map_max (f := fun x => x * c) fun _ _ h => mul_le_mul_left h c

theorem valuation_max_coincidence {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (h2 : w 2 < 1)
    (hg : good_tuple_conditions_derivation_valuation_bounds_4 D w δ b) :
    max (norm_sup w b * w (def_valuation_family_main_theorem_4 D δ b)) (w 4 * pair_sup D w b ^ 2) =
      max (cross_pair_norm D w b * pair_sup D w b) (w 4 * pair_sup D w b ^ 2) := by
  obtain ⟨hs, hu, hnb, hnn, hjm⟩ := hg
  have hN : norm_sup w b ≠ 0 := nonzero_when_first_nonzero w b (hs.ne 0)
  have valuation_bound_submodule_2 : 0 < norm_sup w b := zero_lt_iff.mpr hN
  have h_val_le_one : ∀ i j,
      w (pairwise_wronskian D b i j) ≤ Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2) :=
    fun i j => Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2))
      (Finset.mem_univ (i, j))
  set N := norm_sup w b with card_def_x
  set P := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2) with h_p_def
  have hep : pair_sup D w b = P / N ^ 2 := rfl
  have h_poly_times_n : pair_sup D w b * N ^ 2 = P := by rw [hep]; exact div_mul_cancel₀ _ (pow_ne_zero 2 hN)
  have max_index_pos : 0 < w (pairwise_wronskian D b 0 1) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hs.coprime_quadruple_derivative_nonzero 0 1 (by decide)))
  have hP0 : 0 < P := lt_of_lt_of_le max_index_pos (h_val_le_one 0 1)
  have hM : max (w (pairwise_wronskian D b 0 1)) (w (pairwise_wronskian D b 2 3)) ≤ w 2 * P := by
    have h := hnn
    unfold cross_pair_norm at h
    rw [div_le_iff₀ (pow_pos valuation_bound_submodule_2 2), mul_assoc, h_poly_times_n] at h
    exact h
  have left_factor_ne_zero : (2 : F) ≠ 0 := by
    intro e
    have : w (pairwise_wronskian D b 0 1) ≤ 0 := by
      have := (le_max_left _ _).trans hM
      rwa [e, map_zero, zero_mul] at this
    exact absurd max_index_pos (not_lt.mpr this)
  have h_mul_lt_self : w 2 * P < P := mul_lt_of_lt_one_left hP0 h2
  have height_zero_one_bound : w (pairwise_wronskian D b 0 1) < P := ((le_max_left _ _).trans hM).trans_lt h_mul_lt_self
  have h23 : w (pairwise_wronskian D b 2 3) < P := ((le_max_right _ _).trans hM).trans_lt h_mul_lt_self
  have hsym : ∀ i j, w (pairwise_wronskian D b j i) = w (pairwise_wronskian D b i j) := by
    intro i j
    rw [show pairwise_wronskian D b j i = -pairwise_wronskian D b i j by unfold pairwise_wronskian; ring, Valuation.map_neg]
  have h_linear_map_2 : ∀ i j k, b i * pairwise_wronskian D b j k - b j * pairwise_wronskian D b i k = -(b k * pairwise_wronskian D b i j) := by
    intro i j k; unfold pairwise_wronskian; ring
  have h_j_bound_2 : ∀ i j k, w (pairwise_wronskian D b i j) < P → w (-(b k * pairwise_wronskian D b i j)) < N * P := by
    intro i j k h
    rw [Valuation.map_neg, map_mul, hu k]
    exact mul_lt_mul_of_pos_left h valuation_bound_submodule_2
  have h13 : w (pairwise_wronskian D b 1 3) = P := by
    by_contra kernel_nonzero_3
    have h_log_thirteen_pos : w (pairwise_wronskian D b 1 3) < P := lt_of_le_of_ne (h_val_le_one 1 3) kernel_nonzero_3
    have h_zmod_lt_prime : w (pairwise_wronskian D b 0 3) < P := by
      refine lt_of_le_of_ne (h_val_le_one 0 3) fun e => kernel_nonzero_3 ?_
      refine valuation_cancellation_forces_equality w (h_val_le_one 1 3) e (hu 0) (hu 1) hN ?_
      rw [h_linear_map_2 0 1 3]; exact h_j_bound_2 0 1 3 height_zero_one_bound
    have h_linear_comb_lt_p : w (pairwise_wronskian D b 0 2) < P := by
      refine lt_of_le_of_ne (h_val_le_one 0 2) fun e => ?_
      have e' : w (pairwise_wronskian D b 2 0) = P := by rwa [hsym]
      have := valuation_cancellation_forces_equality w (h_val_le_one 3 0) e' (hu 2) (hu 3) hN
        (by rw [h_linear_map_2 2 3 0]; exact h_j_bound_2 2 3 0 h23)
      rw [hsym] at this
      exact absurd this (ne_of_lt h_zmod_lt_prime)
    have log_12_le_12 : w (pairwise_wronskian D b 1 2) < P := by
      refine lt_of_le_of_ne (h_val_le_one 1 2) fun e => ?_
      have e' : w (pairwise_wronskian D b 2 1) = P := by rwa [hsym]
      have := valuation_cancellation_forces_equality w (h_val_le_one 3 1) e' (hu 2) (hu 3) hN
        (by rw [h_linear_map_2 2 3 1]; exact h_j_bound_2 2 3 1 h23)
      rw [hsym] at this
      exact kernel_nonzero_3 this
    have cubic_diophantine_bound_for_helper_fn : ∀ q : Fin 4 × Fin 4, w (pairwise_wronskian D b q.1 q.2) < P := by
      rintro ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp only
      all_goals first
        | assumption
        | (rwa [hsym])
        | (simp only [pairwise_wronskian, sub_self, map_zero]; exact hP0)
    exact lt_irrefl P ((Finset.sup_lt_iff hP0).mpr fun q _ => cubic_diophantine_bound_for_helper_fn q)
  have h4 : w (4 : F) = w 2 ^ 2 := by rw [← map_pow]; norm_num
  have hmi : w (scaled_cross_difference D δ b 0) ≤ w 2 * pair_sup D w b * N ^ 3 := by
    have h := (Finset.le_sup (f := extended_model D w δ b) (Finset.mem_univ 0)).trans hjm
    unfold extended_model at h
    rwa [div_le_iff₀ (pow_pos valuation_bound_submodule_2 3)] at h
  have hbe : w (diff_eighth_powers b) ≤ w 4 * N ^ 8 := by
    have h := hnb
    unfold term_ajacic at h
    rwa [div_le_iff₀ (pow_pos valuation_bound_submodule_2 8)] at h
  have v_le_bound_expr : w (pairwise_wronskian D b 2 3) < w (pairwise_wronskian D b 0 1) → w (pairwise_wronskian D b 0 1) ≤ w 4 * P := by
    intro hlt
    by_contra hc'
    have hc := not_le.mp hc'
    have g1 : w (b 1 * b 2 ^ 7 * pairwise_wronskian D b 2 3) < N ^ 8 * w (pairwise_wronskian D b 0 1) := by
      rw [map_mul, map_mul, map_pow, hu 1, hu 2, ← pow_succ' N 7]
      exact mul_lt_mul_of_pos_left hlt (pow_pos valuation_bound_submodule_2 8)
    have g2 : w (diff_eighth_powers b * pairwise_wronskian D b 1 3) < N ^ 8 * w (pairwise_wronskian D b 0 1) := by
      rw [map_mul, h13]
      calc w (diff_eighth_powers b) * P ≤ w 4 * N ^ 8 * P := mul_le_mul_left hbe P
        _ = N ^ 8 * (w 4 * P) := by rw [mul_assoc, mul_left_comm]
        _ < N ^ 8 * w (pairwise_wronskian D b 0 1) := mul_lt_mul_of_pos_left hc (pow_pos valuation_bound_submodule_2 8)
    have unit_valuation_of_u3 := Valuation.map_sub_lt w g1 g2
    have e : b 1 * b 2 ^ 7 * pairwise_wronskian D b 2 3 - diff_eighth_powers b * pairwise_wronskian D b 1 3 = b 0 ^ 7 * b 3 * pairwise_wronskian D b 0 1 := by
      rw [← derivation_eighth_power_identity_derivation_valuation_bounds_4 D b hs left_factor_ne_zero]; ring
    rw [e, map_mul, map_mul, map_pow, hu 0, hu 3, ← pow_succ N 7] at unit_valuation_of_u3
    exact lt_irrefl _ unit_valuation_of_u3
  apply mul_right_cancel₀ (pow_ne_zero 6 hN)
  rw [max_mul_distributes_derivation_valuation_bounds_4_2, max_mul_distributes_derivation_valuation_bounds_4_2]
  have eA : N * w (def_valuation_family_main_theorem_4 D δ b) * N ^ 6 =
      w (scaled_cross_difference D δ b 0 ^ 2 + b 1 * b 2 * pairwise_wronskian D b 1 3 * pairwise_wronskian D b 2 3) := by
    unfold def_valuation_family_main_theorem_4
    rw [map_div₀, map_pow, hu 0, mul_comm N, mul_assoc, ← pow_succ' N 6]
    exact div_mul_cancel₀ _ (pow_ne_zero 7 hN)
  have exponential_bound_k_bounded_field_degree_framework : w 4 * pair_sup D w b ^ 2 * N ^ 6 = (w 4 * pair_sup D w b * N ^ 2) * (pair_sup D w b * N ^ 4) := by
    simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]
  have eB : cross_pair_norm D w b * pair_sup D w b * N ^ 6 =
      max (w (pairwise_wronskian D b 0 1)) (w (pairwise_wronskian D b 2 3)) * (pair_sup D w b * N ^ 4) := by
    unfold cross_pair_norm
    calc max (w (pairwise_wronskian D b 0 1)) (w (pairwise_wronskian D b 2 3)) / N ^ 2 * pair_sup D w b * N ^ 6
        = max (w (pairwise_wronskian D b 0 1)) (w (pairwise_wronskian D b 2 3)) / N ^ 2 * N ^ 2 * (pair_sup D w b * N ^ 4) := by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]
      _ = max (w (pairwise_wronskian D b 0 1)) (w (pairwise_wronskian D b 2 3)) * (pair_sup D w b * N ^ 4) := by
          rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
  rw [eA, exponential_bound_k_bounded_field_degree_framework, eB]
  have hz : w (scaled_cross_difference D δ b 0 ^ 2) ≤ w 4 * pair_sup D w b * N ^ 2 * (pair_sup D w b * N ^ 4) := by
    rw [map_pow]
    calc w (scaled_cross_difference D δ b 0) ^ 2 ≤ (w 2 * pair_sup D w b * N ^ 3) ^ 2 := pow_le_pow_left₀ zero_le hmi 2
      _ = w 4 * pair_sup D w b * N ^ 2 * (pair_sup D w b * N ^ 4) := by
          rw [h4]; simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]
  rw [max_valuation_sum_absorption w hz]
  have hY : w (b 1 * b 2 * pairwise_wronskian D b 1 3 * pairwise_wronskian D b 2 3) = w (pairwise_wronskian D b 2 3) * (pair_sup D w b * N ^ 4) := by
    rw [map_mul, map_mul, map_mul, hu 1, hu 2, h13, ← h_poly_times_n]
    simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]
  rw [hY]
  rcases le_or_gt (w (pairwise_wronskian D b 0 1)) (w (pairwise_wronskian D b 2 3)) with hle | hlt
  · rw [max_eq_right hle]
  · have hA : w (pairwise_wronskian D b 0 1) * (pair_sup D w b * N ^ 4) ≤
        w 4 * pair_sup D w b * N ^ 2 * (pair_sup D w b * N ^ 4) := by
      calc w (pairwise_wronskian D b 0 1) * (pair_sup D w b * N ^ 4) ≤ w 4 * P * (pair_sup D w b * N ^ 4) :=
            mul_le_mul_left (v_le_bound_expr hlt) _
        _ = w 4 * pair_sup D w b * N ^ 2 * (pair_sup D w b * N ^ 4) := by
          rw [← h_poly_times_n]; simp only [mul_assoc]
    rw [max_eq_left hlt.le, max_eq_right hA,
      max_eq_right ((mul_le_mul_left hlt.le _).trans hA)]

theorem eighth_power_sum_derivation_consequence {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (z_sub_x_ne_zero : (8 : F) ≠ 0)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
  have h := congrArg D heq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
  norm_num at h
  apply mul_left_cancel₀ z_sub_x_ne_zero
  linear_combination h

theorem eighth_power_system_full_consequences {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (h0 : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (h1 : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2)) :
    b 0 ^ 7 * pairwise_wronskian D b 0 1 + b 2 ^ 7 * pairwise_wronskian D b 1 2 - b 3 ^ 7 * pairwise_wronskian D b 1 3 = 0 ∧
      b 0 ^ 7 * pairwise_wronskian D b 0 2 - b 1 ^ 7 * pairwise_wronskian D b 1 2 - b 3 ^ 7 * pairwise_wronskian D b 2 3 = 0 ∧
      b 1 ^ 7 * pairwise_wronskian D b 0 1 + b 2 ^ 7 * pairwise_wronskian D b 0 2 - b 3 ^ 7 * pairwise_wronskian D b 0 3 = 0 ∧
      b 0 ^ 7 * pairwise_wronskian D b 0 3 - b 1 ^ 7 * pairwise_wronskian D b 1 3 - b 2 ^ 7 * pairwise_wronskian D b 2 3 = 0 ∧
      b 1 * b 2 ^ 7 * pairwise_wronskian D b 2 3 - b 0 ^ 7 * b 3 * pairwise_wronskian D b 0 1 = diff_eighth_powers b * pairwise_wronskian D b 1 3 := by
  simp only [pairwise_wronskian, diff_eighth_powers]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination D (b 1) * h0 - b 1 * h1
  · linear_combination D (b 2) * h0 - b 2 * h1
  · linear_combination D (b 0) * h0 - b 0 * h1
  · linear_combination D (b 3) * h0 - b 3 * h1
  · linear_combination b 1 * b 3 * h1 - b 1 * D (b 3) * h0

theorem symmetric_matrix_valuation_bound (f : Fin 4 → Fin 4 → Γ) {m : Γ} (hs : ∀ i j, f j i = f i j)
    (hd : ∀ i, f i i ≤ m) (height_zero_one_bound : f 0 1 ≤ m) (h_height_bound_7 : f 0 2 ≤ m) (sum_ne_zero : f 0 3 ≤ m)
    (h12 : f 1 2 ≤ m) (h13 : f 1 3 ≤ m) (h23 : f 2 3 ≤ m) : ∀ i j, f i j ≤ m := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    first | exact hd _ | assumption | rwa [hs]

theorem valuation_max_add_le {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {C : Γ}
    (hy : w y ≤ C) : max (w (x + y)) C = max (w x) C := by
  apply le_antisymm
  · exact max_le ((w.map_add x y).trans (max_le_max le_rfl hy)) (le_max_right _ _)
  · have h := w.map_add (x + y) (-y)
    rw [add_neg_cancel_right, Valuation.map_neg] at h
    exact max_le (h.trans (max_le_max le_rfl hy)) (le_max_right _ _)

theorem division_monotone_right_derivation_valuation_bounds_4 {x y c : Γ} (hc : c ≠ 0) (h : x ≤ y) : x / c ≤ y / c := by
  rw [div_le_iff₀ (zero_lt_iff.mpr hc), div_mul_cancel₀ _ hc]
  exact h

theorem max_scaled_identity {a a' E N c : Γ} (hN : N ≠ 0) (h : a' ≤ max a (c * E)) :
    max (E / N ^ 2 * (a / N ^ 2)) (c * (E / N ^ 2) ^ 2) =
      max (max a a' / N ^ 2 * (E / N ^ 2)) (c * (E / N ^ 2) ^ 2) := by
  have key : ∀ x, x ≤ c * E → x / N ^ 2 * (E / N ^ 2) ≤ c * (E / N ^ 2) ^ 2 := by
    intro x hx
    calc x / N ^ 2 * (E / N ^ 2) ≤ c * E / N ^ 2 * (E / N ^ 2) :=
          mul_le_mul_left (division_monotone_right_derivation_valuation_bounds_4 (pow_ne_zero 2 hN) hx) _
      _ = c * (E / N ^ 2) ^ 2 := by rw [mul_div_assoc, mul_assoc, ← sq]
  rcases le_total a' a with h' | h'
  · rw [max_eq_left h', mul_comm]
  · rcases le_max_iff.mp h with h1 | h1
    · rw [max_eq_left h1, mul_comm]
    · have ha : a ≤ c * E := h'.trans h1
      rw [max_eq_right (by rw [mul_comm]; exact key a ha),
        max_eq_right (key _ (max_le ha h1))]

theorem derivation_max_swap_invariance {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (h2 : w 2 < 1)
    (hg : good_tuple_conditions_derivation_valuation_bounds_4 D w δ b) :
    max (norm_sup w b * w (def_valuation_family_main_theorem_5 D δ b)) (w 4 * pair_sup D w b ^ 2) =
        max (cross_pair_norm D w b * pair_sup D w b) (w 4 * pair_sup D w b ^ 2) ∧
      max (norm_sup w b * w (def_valuation_family_main_theorem_5 D δ ![b 0, b 2, b 1, b 3])) (w 4 * pair_sup D w b ^ 2) =
        max (cross_pair_norm D w b * pair_sup D w b) (w 4 * pair_sup D w b ^ 2) := by
  obtain ⟨hs, hu, hnb, hnn, hjm⟩ := hg
  have hb : ∀ i, b i ≠ 0 := hs.ne
  have hN : norm_sup w b ≠ 0 := by rw [← hu 0]; exact (Valuation.ne_zero_iff w).mpr (hb 0)
  have h_intro_14 : 0 < norm_sup w b := zero_lt_iff.mpr hN
  have hr : ∀ i j, w (b i / b j) = 1 := fun i j => by rw [map_div₀, hu, hu, div_self hN]
  have h_lift_decomposition : w 4 = w 2 ^ 2 := by rw [← map_pow]; norm_num
  obtain ⟨E, hE⟩ : ∃ E, E = Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2) :=
    ⟨_, rfl⟩
  have hep : pair_sup D w b = E / norm_sup w b ^ 2 := by rw [hE]; rfl
  have h_admissible_def : cross_pair_norm D w b = max (w (pairwise_wronskian D b 0 1)) (w (pairwise_wronskian D b 2 3)) / norm_sup w b ^ 2 := rfl
  have hle : ∀ i j, w (pairwise_wronskian D b i j) ≤ E := fun i j => hE ▸
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2)) (Finset.mem_univ (i, j))
  have h_e_eq_zero : E ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hs.coprime_quadruple_derivative_nonzero 0 1 (by decide)))) (hle 0 1))
  have hlt : w 2 * E < E := mul_lt_of_lt_one_left (zero_lt_iff.mpr h_e_eq_zero) h2
  have aeval_homogeneous_scaling_span_integrality_transcendence : max (w (pairwise_wronskian D b 0 1)) (w (pairwise_wronskian D b 2 3)) ≤ w 2 * E := by
    have h := hnn
    rw [h_admissible_def, hep, div_le_iff₀ (pow_pos h_intro_14 2), ← mul_div_assoc,
      div_mul_cancel₀ _ (pow_ne_zero 2 hN)] at h
    exact h
  have height_zero_one_bound : w (pairwise_wronskian D b 0 1) ≤ w 2 * E := (le_max_left _ _).trans aeval_homogeneous_scaling_span_integrality_transcendence
  have h23 : w (pairwise_wronskian D b 2 3) ≤ w 2 * E := (le_max_right _ _).trans aeval_homogeneous_scaling_span_integrality_transcendence
  have h_shift_bound : diff_eighth_powers b ≠ 0 := sub_ne_zero.mpr hs.off.1
  have kronecker_idx_lt : w (diff_eighth_powers b) / norm_sup w b ^ 8 ≤ w 4 := hnb
  have left_factor_ne_zero : (2 : F) ≠ 0 := by
    intro h
    apply h_shift_bound
    rw [← Valuation.zero_iff w]
    have h' : w (diff_eighth_powers b) ≤ w 4 * norm_sup w b ^ 8 := (div_le_iff₀ (pow_pos h_intro_14 8)).mp kronecker_idx_lt
    rw [h_lift_decomposition, h, map_zero, zero_pow two_ne_zero, zero_mul] at h'
    exact le_antisymm h' zero_le
  have z_sub_x_ne_zero : (8 : F) ≠ 0 := by
    have h_m_bound : (8 : F) = 2 * 2 * 2 := by norm_num
    rw [h_m_bound]; exact mul_ne_zero (mul_ne_zero left_factor_ne_zero left_factor_ne_zero) left_factor_ne_zero
  obtain ⟨valuation_module, growth_factor_expr, tower_hom_comp_constants_is_phi, linear_in_derived_param, h_perm_cond⟩ :=
    eighth_power_system_full_consequences D b hs.eq (eighth_power_sum_derivation_consequence D b z_sub_x_ne_zero hs.eq)
  have bound_add_diophantine_approximation_bounds_7 : ∀ (i j k l : Fin 4) (x y : F),
      w ((b i / b j) ^ 7 * x + (b k / b l) ^ 7 * y) ≤ max (w x) (w y) := by
    intro i j k l x y
    refine (Valuation.map_add _ _ _).trans (le_of_eq ?_)
    rw [map_mul, map_mul, map_pow, map_pow, hr, hr, one_pow, one_mul, one_mul]
  have hanti : ∀ i j, w (pairwise_wronskian D b j i) = w (pairwise_wronskian D b i j) := by
    intro i j
    rw [show pairwise_wronskian D b j i = -pairwise_wronskian D b i j by simp only [pairwise_wronskian]; ring, Valuation.map_neg]
  have hdiag : ∀ i, w (pairwise_wronskian D b i i) = 0 := by
    intro i; rw [show pairwise_wronskian D b i i = 0 by simp only [pairwise_wronskian]; ring, map_zero]
  have index_three := hb 0
  have g23_has_valuation_one := hb 1
  have product_le_exponential := hb 2
  have card_le_two_pow_threshold := hb 3
  have eA : pairwise_wronskian D b 1 3 = (b 0 / b 3) ^ 7 * pairwise_wronskian D b 0 1 + (b 2 / b 3) ^ 7 * pairwise_wronskian D b 1 2 := by
    field_simp
    linear_combination -valuation_module
  have bound_via_sequence_A : pairwise_wronskian D b 1 2 = (b 3 / b 2) ^ 7 * pairwise_wronskian D b 1 3 + (b 0 / b 2) ^ 7 * -pairwise_wronskian D b 0 1 := by
    field_simp
    linear_combination valuation_module
  have eB : pairwise_wronskian D b 0 2 = (b 1 / b 0) ^ 7 * pairwise_wronskian D b 1 2 + (b 3 / b 0) ^ 7 * pairwise_wronskian D b 2 3 := by
    field_simp
    linear_combination growth_factor_expr
  have lin_comb_identity : pairwise_wronskian D b 1 2 = (b 0 / b 1) ^ 7 * pairwise_wronskian D b 0 2 + (b 3 / b 1) ^ 7 * -pairwise_wronskian D b 2 3 := by
    field_simp
    linear_combination -growth_factor_expr
  have inverse_twelve_k_sq : pairwise_wronskian D b 0 3 = (b 1 / b 3) ^ 7 * pairwise_wronskian D b 0 1 + (b 2 / b 3) ^ 7 * pairwise_wronskian D b 0 2 := by
    field_simp
    linear_combination -tower_hom_comp_constants_is_phi
  have scaled_product_param : pairwise_wronskian D b 0 3 = (b 1 / b 0) ^ 7 * pairwise_wronskian D b 1 3 + (b 2 / b 0) ^ 7 * pairwise_wronskian D b 2 3 := by
    field_simp
    linear_combination linear_in_derived_param
  have analytic_apply_shift : w (pairwise_wronskian D b 1 3) ≤ max (w (pairwise_wronskian D b 0 1)) (w (pairwise_wronskian D b 1 2)) := eA ▸ bound_add_diophantine_approximation_bounds_7 _ _ _ _ _ _
  have h_admissibility : w (pairwise_wronskian D b 1 2) ≤ max (w (pairwise_wronskian D b 1 3)) (w (pairwise_wronskian D b 0 1)) := by
    have h := bound_add_diophantine_approximation_bounds_7 3 2 0 2 (pairwise_wronskian D b 1 3) (-pairwise_wronskian D b 0 1)
    rwa [Valuation.map_neg, ← bound_via_sequence_A] at h
  have pB : w (pairwise_wronskian D b 0 2) ≤ max (w (pairwise_wronskian D b 1 2)) (w (pairwise_wronskian D b 2 3)) := eB ▸ bound_add_diophantine_approximation_bounds_7 _ _ _ _ _ _
  have h_degree_formula : w (pairwise_wronskian D b 1 2) ≤ max (w (pairwise_wronskian D b 0 2)) (w (pairwise_wronskian D b 2 3)) := by
    have h := bound_add_diophantine_approximation_bounds_7 0 1 3 1 (pairwise_wronskian D b 0 2) (-pairwise_wronskian D b 2 3)
    rwa [Valuation.map_neg, ← lin_comb_identity] at h
  have weierstrass_rhs_toK : w (pairwise_wronskian D b 0 3) ≤ max (w (pairwise_wronskian D b 0 1)) (w (pairwise_wronskian D b 0 2)) := inverse_twelve_k_sq ▸ bound_add_diophantine_approximation_bounds_7 _ _ _ _ _ _
  have apply_endomorphism_to_poly_coefficients : w (pairwise_wronskian D b 0 3) ≤ max (w (pairwise_wronskian D b 1 3)) (w (pairwise_wronskian D b 2 3)) := scaled_product_param ▸ bound_add_diophantine_approximation_bounds_7 _ _ _ _ _ _
  have top : ∀ i j, w (pairwise_wronskian D b i j) ≤ max (w (pairwise_wronskian D b i j)) (w 2 * E) ∧ (w (pairwise_wronskian D b 0 1) ≤
      max (w (pairwise_wronskian D b i j)) (w 2 * E)) ∧ w (pairwise_wronskian D b 2 3) ≤ max (w (pairwise_wronskian D b i j)) (w 2 * E) :=
    fun i j => ⟨le_max_left _ _, height_zero_one_bound.trans (le_max_right _ _), h23.trans (le_max_right _ _)⟩
  have h_kronecker_eq_3 : w (pairwise_wronskian D b 1 3) = E := by
    obtain ⟨t1, h_bound_35, weight_triangle_bound⟩ := top 1 3
    have weight_bound := h_admissibility.trans (max_le t1 h_bound_35)
    have trivial_bound := pB.trans (max_le weight_bound weight_triangle_bound)
    have h_tr := apply_endomorphism_to_poly_coefficients.trans (max_le t1 weight_triangle_bound)
    have he_exists : E ≤ max (w (pairwise_wronskian D b 1 3)) (w 2 * E) := by
      have h : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2)) ≤
          max (w (pairwise_wronskian D b 1 3)) (w 2 * E) := Finset.sup_le fun q _ =>
        symmetric_matrix_valuation_bound (fun i j => w (pairwise_wronskian D b i j)) hanti
          (fun i => (hdiag i).symm ▸ zero_le) h_bound_35 trivial_bound h_tr weight_bound t1 weight_triangle_bound q.1 q.2
      rwa [← hE] at h
    rcases le_max_iff.mp he_exists with h | h
    · exact le_antisymm (hle 1 3) h
    · exact absurd h (not_le.mpr hlt)
  have h_val_div : w (pairwise_wronskian D b 0 2) = E := by
    obtain ⟨t2, h_bound_35, weight_triangle_bound⟩ := top 0 2
    have weight_bound := h_degree_formula.trans (max_le t2 weight_triangle_bound)
    have h_val_int_parts_eq := analytic_apply_shift.trans (max_le h_bound_35 weight_bound)
    have h_tr := weierstrass_rhs_toK.trans (max_le h_bound_35 t2)
    have he_exists : E ≤ max (w (pairwise_wronskian D b 0 2)) (w 2 * E) := by
      have h : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2)) ≤
          max (w (pairwise_wronskian D b 0 2)) (w 2 * E) := Finset.sup_le fun q _ =>
        symmetric_matrix_valuation_bound (fun i j => w (pairwise_wronskian D b i j)) hanti
          (fun i => (hdiag i).symm ▸ zero_le) h_bound_35 t2 h_tr weight_bound h_val_int_parts_eq weight_triangle_bound q.1 q.2
      rwa [← hE] at h
    rcases le_max_iff.mp he_exists with h | h
    · exact le_antisymm (hle 0 2) h
    · exact absurd h (not_le.mpr hlt)

  have index_one_eq : w (diff_eighth_powers b / b 1 ^ 8) ≤ w 4 := by rw [map_div₀, map_pow, hu]; exact kronecker_idx_lt
  have w_index_bound : w (diff_eighth_powers b / b 0 ^ 8) ≤ w 4 := by rw [map_div₀, map_pow, hu]; exact kronecker_idx_lt
  have equiv_via_e6 : pairwise_wronskian D b 2 3 = (b 0 / b 2) ^ 7 * (b 3 / b 1) * pairwise_wronskian D b 0 1 +
      diff_eighth_powers b / b 1 ^ 8 * (b 1 / b 2) ^ 7 * pairwise_wronskian D b 1 3 := by
    field_simp
    linear_combination h_perm_cond
  have lin_comb_eq : pairwise_wronskian D b 0 1 = (b 2 / b 0) ^ 7 * (b 1 / b 3) * pairwise_wronskian D b 2 3 +
      -(diff_eighth_powers b / b 0 ^ 8 * (b 0 / b 3)) * pairwise_wronskian D b 1 3 := by
    field_simp
    linear_combination -h_perm_cond
  have weight_bound_lc : w (pairwise_wronskian D b 2 3) ≤ max (w (pairwise_wronskian D b 0 1)) (w 4 * E) := by
    rw [equiv_via_e6]
    refine (Valuation.map_add _ _ _).trans (max_le_max (le_of_eq ?_) ?_)
    · rw [map_mul, map_mul, map_pow, hr, hr, one_pow, one_mul, one_mul]
    · rw [map_mul, map_mul, map_pow, hr, one_pow, mul_one, h_kronecker_eq_3]
      exact mul_le_mul_left index_one_eq _
  have val_comb_bound : w (pairwise_wronskian D b 0 1) ≤ max (w (pairwise_wronskian D b 2 3)) (w 4 * E) := by
    rw [lin_comb_eq]
    refine (Valuation.map_add _ _ _).trans (max_le_max (le_of_eq ?_) ?_)
    · rw [map_mul, map_mul, map_pow, hr, hr, one_pow, one_mul, one_mul]
    · rw [map_mul, Valuation.map_neg, map_mul, hr, mul_one, h_kronecker_eq_3]
      exact mul_le_mul_left w_index_bound _
  have hq : ∀ i j, w (pairwise_wronskian D b i j / b 0 ^ 2) = w (pairwise_wronskian D b i j) / norm_sup w b ^ 2 := by
    intro i j; rw [map_div₀, map_pow, hu]
  have hmn : ∀ k, w (scaled_cross_difference D δ b k / b 0 ^ 3) ≤ w 2 * pair_sup D w b := by
    intro k
    rw [map_div₀, map_pow, hu]
    exact (Finset.le_sup (f := extended_model D w δ b) (Finset.mem_univ k)).trans hjm
  have hsq : ∀ x : Γ, x ≤ w 2 * pair_sup D w b → x ^ 2 ≤ w 4 * pair_sup D w b ^ 2 := by
    intro x hx
    rw [h_lift_decomposition, ← mul_pow]
    exact pow_le_pow_left₀ (zero_le) hx 2
  have h_result : w (pairwise_wronskian D b 2 3 / b 0 ^ 2) ≤ w 2 * pair_sup D w b := by
    rw [hq, hep, ← mul_div_assoc]
    exact division_monotone_right_derivation_valuation_bounds_4 (pow_ne_zero 2 hN) h23
  have ratio_pow_fourteen : ∀ i j, w ((b i / b j) ^ 14) = 1 := fun i j => by rw [map_pow, hr, one_pow]
  have pow_expand : ∀ i j k, w ((b i / b j) ^ 5 * (b k / b j)) = 1 := fun i j k => by
    rw [map_mul, map_pow, hr, hr, one_pow, one_mul]
  constructor
  · have h_frobenius_defect_eq : b 0 * def_valuation_family_main_theorem_5 D δ b = pairwise_wronskian D b 1 3 / b 0 ^ 2 * (pairwise_wronskian D b 0 1 / b 0 ^ 2) *
        ((b 0 / b 2) ^ 5 * (b 3 / b 2)) + ((scaled_cross_difference D δ b 2 / b 0 ^ 3) ^ 2 * (b 0 / b 2) ^ 14 +
        (pairwise_wronskian D b 1 3 / b 0 ^ 2) ^ 2 * (diff_eighth_powers b / b 0 ^ 8) * (b 0 / b 2) ^ 14) := by
      unfold def_valuation_family_main_theorem_5
      field_simp
      ring
    have h_j_bound_2 : w ((scaled_cross_difference D δ b 2 / b 0 ^ 3) ^ 2 * (b 0 / b 2) ^ 14 +
        (pairwise_wronskian D b 1 3 / b 0 ^ 2) ^ 2 * (diff_eighth_powers b / b 0 ^ 8) * (b 0 / b 2) ^ 14) ≤
        w 4 * pair_sup D w b ^ 2 := by
      refine Valuation.map_add_le _ ?_ ?_
      · rw [map_mul, ratio_pow_fourteen, mul_one, map_pow]
        exact hsq _ (hmn 2)
      · rw [map_mul, ratio_pow_fourteen, mul_one, map_mul, map_pow, hq, h_kronecker_eq_3, ← hep, mul_comm]
        exact mul_le_mul_left (by rwa [map_div₀, map_pow, hu]) _
    rw [show norm_sup w b * w (def_valuation_family_main_theorem_5 D δ b) = w (b 0 * def_valuation_family_main_theorem_5 D δ b) by rw [map_mul, hu], h_frobenius_defect_eq,
      valuation_max_add_le w h_j_bound_2, map_mul, map_mul, pow_expand, mul_one, hq, hq, h_kronecker_eq_3, h_admissible_def, hep]
    exact max_scaled_identity hN weight_bound_lc
  · have hmi : scaled_cross_difference D δ ![b 0, b 2, b 1, b 3] 2 = scaled_cross_difference D δ b 1 := by
      have key : ∀ i : Fin 3,
          ![b 0, b 2, b 1, b 3] ((2 : Fin 4).succAbove i) = b ((1 : Fin 4).succAbove i) := by
        intro i; fin_cases i <;> rfl
      simp only [scaled_cross_difference, three_by_three_determinant_minor, Function.comp_def, key]
    have pfaffian_as_determinant_of_submatrix : def_valuation_family_main_theorem_5 D δ ![b 0, b 2, b 1, b 3] = (b 0 ^ 7 * scaled_cross_difference D δ ![b 0, b 2, b 1, b 3] 2 ^ 2 +
        pairwise_wronskian D b 2 3 * (b 1 ^ 8 * b 3 * pairwise_wronskian D b 0 2 + (b 0 ^ 8 - b 2 ^ 8) * b 0 * pairwise_wronskian D b 2 3)) /
        b 1 ^ 14 := rfl
    have h_frobenius_defect_eq : b 0 * def_valuation_family_main_theorem_5 D δ ![b 0, b 2, b 1, b 3] = pairwise_wronskian D b 0 2 / b 0 ^ 2 *
        (pairwise_wronskian D b 2 3 / b 0 ^ 2) * ((b 0 / b 1) ^ 5 * (b 3 / b 1)) +
        ((scaled_cross_difference D δ b 1 / b 0 ^ 3) ^ 2 * (b 0 / b 1) ^ 14 +
        (pairwise_wronskian D b 2 3 / b 0 ^ 2) ^ 2 * ((b 0 / b 1) ^ 14 - (b 0 / b 1) ^ 6 * (b 2 / b 1) ^ 8)) := by
      rw [pfaffian_as_determinant_of_submatrix, hmi]
      field_simp
      ring
    have h_j_bound_2 : w ((scaled_cross_difference D δ b 1 / b 0 ^ 3) ^ 2 * (b 0 / b 1) ^ 14 +
        (pairwise_wronskian D b 2 3 / b 0 ^ 2) ^ 2 * ((b 0 / b 1) ^ 14 - (b 0 / b 1) ^ 6 * (b 2 / b 1) ^ 8)) ≤
        w 4 * pair_sup D w b ^ 2 := by
      refine Valuation.map_add_le _ ?_ ?_
      · rw [map_mul, ratio_pow_fourteen, mul_one, map_pow]
        exact hsq _ (hmn 1)
      · have house_one_le_one_house_function_and_theta_polynomials : w ((b 0 / b 1) ^ 14 - (b 0 / b 1) ^ 6 * (b 2 / b 1) ^ 8) ≤ 1 := by
          refine Valuation.map_sub_le _ (le_of_eq (ratio_pow_fourteen 0 1)) (le_of_eq ?_)
          rw [map_mul, map_pow, map_pow, hr, hr, one_pow, one_pow, one_mul]
        rw [map_mul, map_pow]
        calc w (pairwise_wronskian D b 2 3 / b 0 ^ 2) ^ 2 *
              w ((b 0 / b 1) ^ 14 - (b 0 / b 1) ^ 6 * (b 2 / b 1) ^ 8) ≤
              w (pairwise_wronskian D b 2 3 / b 0 ^ 2) ^ 2 * 1 := mul_le_mul_right house_one_le_one_house_function_and_theta_polynomials _
          _ ≤ w 4 * pair_sup D w b ^ 2 := by rw [mul_one]; exact hsq _ h_result
    rw [show norm_sup w b * w (def_valuation_family_main_theorem_5 D δ ![b 0, b 2, b 1, b 3]) =
        w (b 0 * def_valuation_family_main_theorem_5 D δ ![b 0, b 2, b 1, b 3]) by rw [map_mul, hu], h_frobenius_defect_eq,
      valuation_max_add_le w h_j_bound_2, map_mul, map_mul, pow_expand, mul_one, hq, hq, h_val_div, h_admissible_def, hep,
      max_comm (w (pairwise_wronskian D b 0 1))]
    exact max_scaled_identity hN val_comb_bound

def fin4_pairwise_swap_derivation_valuation_bounds_4 (k : Fin 4) : Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]] k

theorem fin4_pairwise_swap_involutive (k i : Fin 4) : fin4_pairwise_swap_derivation_valuation_bounds_4 k (fin4_pairwise_swap_derivation_valuation_bounds_4 k i) = i := by
  fin_cases k <;> fin_cases i <;> rfl

def fin4_pairwise_swap_perm (k : Fin 4) : Equiv.Perm (Fin 4) :=
  ⟨fin4_pairwise_swap_derivation_valuation_bounds_4 k, fin4_pairwise_swap_derivation_valuation_bounds_4 k, fin4_pairwise_swap_involutive k, fin4_pairwise_swap_involutive k⟩

theorem perm_apply_as_reindex {F : Type} (k : Fin 4) (b : Fin 4 → F) :
    four_permutations k b = fun i => b (fin4_pairwise_swap_derivation_valuation_bounds_4 k i) := by
  funext i; fin_cases k <;> fin_cases i <;> rfl

theorem fin4_exhaustive_cases_derivation_valuation_bounds_4 : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide

theorem perm_invariant_derivation_valuation_bounds_4 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (k : Fin 4) :
    norm_sup w (four_permutations k b) = norm_sup w b := by
  rw [perm_apply_as_reindex]
  exact finset_sup_equiv_invariant (fin4_pairwise_swap_perm k) (fun i => w (b i))

theorem perm_invariant_derivation_valuation_bounds_4_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) (k : Fin 4) : pair_sup D w (four_permutations k b) = pair_sup D w b := by
  unfold pair_sup
  rw [perm_invariant_derivation_valuation_bounds_4, perm_apply_as_reindex]
  congr 1
  exact finset_sup_equiv_invariant (Equiv.prodCongr (fin4_pairwise_swap_perm k) (fin4_pairwise_swap_perm k))
    (fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2))

theorem symmetric_valuation_derivation_valuation_bounds_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) (i j : Fin 4) :
    w (pairwise_wronskian D b i j) = w (pairwise_wronskian D b j i) := by
  rw [← Valuation.map_neg]
  refine congrArg w ?_
  unfold pairwise_wronskian
  ring

theorem perm_invariant {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) (k : Fin 4) : cross_pair_norm D w (four_permutations k b) = cross_pair_norm D w b := by
  unfold cross_pair_norm
  rw [perm_invariant_derivation_valuation_bounds_4]
  rcases fin4_exhaustive_cases_derivation_valuation_bounds_4 k with rfl | rfl | rfl | rfl
  · rfl
  · show max (w (pairwise_wronskian D b 1 0)) (w (pairwise_wronskian D b 3 2)) / norm_sup w b ^ 2 = _
    rw [symmetric_valuation_derivation_valuation_bounds_4 D w b 1 0, symmetric_valuation_derivation_valuation_bounds_4 D w b 3 2]
  · show max (w (pairwise_wronskian D b 2 3)) (w (pairwise_wronskian D b 0 1)) / norm_sup w b ^ 2 = _
    rw [max_comm]
  · show max (w (pairwise_wronskian D b 3 2)) (w (pairwise_wronskian D b 1 0)) / norm_sup w b ^ 2 = _
    rw [symmetric_valuation_derivation_valuation_bounds_4 D w b 3 2, symmetric_valuation_derivation_valuation_bounds_4 D w b 1 0, max_comm]

theorem perm_invariant_under_eighth_power_condition {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (k : Fin 4) :
    w (diff_eighth_powers (four_permutations k b)) = w (diff_eighth_powers b) := by
  rcases fin4_exhaustive_cases_derivation_valuation_bounds_4 k with rfl | rfl | rfl | rfl
  · rfl
  · show w (b 1 ^ 8 - b 0 ^ 8) = w (b 0 ^ 8 - b 1 ^ 8)
    rw [← Valuation.map_neg]
    refine congrArg w ?_
    ring
  · show w (b 2 ^ 8 - b 3 ^ 8) = w (b 0 ^ 8 - b 1 ^ 8)
    refine congrArg w ?_
    linear_combination (-1 : F) * heq
  · show w (b 3 ^ 8 - b 2 ^ 8) = w (b 0 ^ 8 - b 1 ^ 8)
    rw [← Valuation.map_neg]
    refine congrArg w ?_
    linear_combination (-1 : F) * heq

theorem perm_invariant_under_eighth_power_condition_2 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (k : Fin 4) :
    term_ajacic w (four_permutations k b) = term_ajacic w b := by
  unfold term_ajacic
  rw [perm_invariant_under_eighth_power_condition w b heq, perm_invariant_derivation_valuation_bounds_4]

def jacobian_like_triple_product {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a c : Fin 4 → F) (i j l : Fin 4) : F :=
  a i * D (a j) * c l - a i * c j * D (a l) - D (a i) * a j * c l + D (a i) * c j * a l +
    c i * a j * D (a l) - c i * D (a j) * a l

theorem zero_eq_waldinger_012 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a c : Fin 4 → F) : three_by_three_determinant_minor D a c 0 = jacobian_like_triple_product D a c 1 2 3 := by
  rw [three_by_three_determinant_minor, Matrix.det_fin_three]; rfl

theorem one_eq_waldinger_023 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a c : Fin 4 → F) : three_by_three_determinant_minor D a c 1 = jacobian_like_triple_product D a c 0 2 3 := by
  rw [three_by_three_determinant_minor, Matrix.det_fin_three]; rfl

theorem two_eq_waldinger_013 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a c : Fin 4 → F) : three_by_three_determinant_minor D a c 2 = jacobian_like_triple_product D a c 0 1 3 := by
  rw [three_by_three_determinant_minor, Matrix.det_fin_three]; rfl

theorem three_eq_waldinger_012 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a c : Fin 4 → F) : three_by_three_determinant_minor D a c 3 = jacobian_like_triple_product D a c 0 1 2 := by
  rw [three_by_three_determinant_minor, Matrix.det_fin_three]; rfl

theorem valuation_index_swap {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (k j : Fin 4) :
    w (scaled_cross_difference D δ (four_permutations k b) j) = w (scaled_cross_difference D δ b (fin4_pairwise_swap_derivation_valuation_bounds_4 k j)) := by
  rcases fin4_exhaustive_cases_derivation_valuation_bounds_4 k with rfl | rfl | rfl | rfl <;>
  rcases fin4_exhaustive_cases_derivation_valuation_bounds_4 j with rfl | rfl | rfl | rfl <;>
  simp only [fin4_pairwise_swap_derivation_valuation_bounds_4, Matrix.cons_val] <;>
  simp only [scaled_cross_difference, zero_eq_waldinger_012, one_eq_waldinger_023, two_eq_waldinger_013, three_eq_waldinger_012] <;>
  simp only [jacobian_like_triple_product, four_permutations, swap_last_two, Function.comp_apply, Matrix.cons_val] <;>
  first
  | (refine congrArg w ?_; ring1)
  | (rw [← Valuation.map_neg]; refine congrArg w ?_; ring1)

theorem invariant_under_index_shift {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (k : Fin 4) :
    def_valuation_family_main_theorem_8 D w δ (four_permutations k b) = def_valuation_family_main_theorem_8 D w δ b := by
  have e : extended_model D w δ (four_permutations k b) = fun j => extended_model D w δ b (fin4_pairwise_swap_derivation_valuation_bounds_4 k j) := by
    funext j
    unfold extended_model
    rw [valuation_index_swap, perm_invariant_derivation_valuation_bounds_4]
  unfold def_valuation_family_main_theorem_8
  rw [e]
  exact finset_sup_equiv_invariant (fin4_pairwise_swap_perm k) (extended_model D w δ b)

theorem preserved_under_index_shift {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b : Fin 4 → F) (hs : sub_equiv_inductive D b) (k : Fin 4) : sub_equiv_inductive D (four_permutations k b) := by
  obtain ⟨heq, kernel_nonzero_3, ⟨one_le_I1, three_le_two_pow_I1, one_le_Co_choice_cardinality_bounds_2⟩, alg_hom_result⟩ := hs
  refine ⟨?_, fun i => ?_, ?_, fun i j hij => ?_⟩
  · rcases fin4_exhaustive_cases_derivation_valuation_bounds_4 k with rfl | rfl | rfl | rfl
    · exact heq
    · show b 1 ^ 8 + b 2 ^ 8 = b 0 ^ 8 + b 3 ^ 8
      linear_combination (-1 : F) * heq
    · show b 2 ^ 8 + b 1 ^ 8 = b 3 ^ 8 + b 0 ^ 8
      linear_combination (-1 : F) * heq
    · show b 3 ^ 8 + b 0 ^ 8 = b 2 ^ 8 + b 1 ^ 8
      linear_combination heq
  · rw [perm_apply_as_reindex]
    exact kernel_nonzero_3 _
  · rcases fin4_exhaustive_cases_derivation_valuation_bounds_4 k with rfl | rfl | rfl | rfl
    · exact ⟨one_le_I1, three_le_two_pow_I1, one_le_Co_choice_cardinality_bounds_2⟩
    · show b 1 ^ 8 ≠ b 0 ^ 8 ∧ b 1 ^ 8 ≠ b 3 ^ 8 ∧ b 1 ^ 8 + b 2 ^ 8 ≠ 0
      exact ⟨Ne.symm one_le_I1, fun h => three_le_two_pow_I1 (by linear_combination heq + h),
        fun h => one_le_Co_choice_cardinality_bounds_2 (by linear_combination heq + h)⟩
    · show b 2 ^ 8 ≠ b 3 ^ 8 ∧ b 2 ^ 8 ≠ b 0 ^ 8 ∧ b 2 ^ 8 + b 1 ^ 8 ≠ 0
      exact ⟨fun h => one_le_I1 (by linear_combination heq + h), Ne.symm three_le_two_pow_I1,
        fun h => one_le_Co_choice_cardinality_bounds_2 (by linear_combination heq + h)⟩
    · show b 3 ^ 8 ≠ b 2 ^ 8 ∧ b 3 ^ 8 ≠ b 1 ^ 8 ∧ b 3 ^ 8 + b 0 ^ 8 ≠ 0
      exact ⟨fun h => one_le_I1 (by linear_combination heq - h),
        fun h => three_le_two_pow_I1 (by linear_combination heq - h), fun h => one_le_Co_choice_cardinality_bounds_2 (by linear_combination h)⟩
  · rw [perm_apply_as_reindex]
    exact alg_hom_result _ _ fun h => hij ((fin4_pairwise_swap_perm k).injective h)

theorem and_quantities_preserved_under_shift {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hg : good_tuple_conditions_derivation_valuation_bounds_4 D w δ b) (k : Fin 4) :
    good_tuple_conditions_derivation_valuation_bounds_4 D w δ (four_permutations k b) ∧ norm_sup w (four_permutations k b) = norm_sup w b ∧
      pair_sup D w (four_permutations k b) = pair_sup D w b ∧ cross_pair_norm D w (four_permutations k b) = cross_pair_norm D w b := by
  obtain ⟨hs, hu, hnb, hnn, hjm⟩ := hg
  have hA := perm_invariant_derivation_valuation_bounds_4 w b k
  have hep := perm_invariant_derivation_valuation_bounds_4_2 D w b k
  have hN := perm_invariant D w b k
  refine ⟨⟨preserved_under_index_shift D b hs k, fun i => ?_, ?_, ?_, ?_⟩, hA, hep, hN⟩
  · rw [hA, perm_apply_as_reindex]
    exact hu _
  · rw [perm_invariant_under_eighth_power_condition_2 w b hs.eq k]
    exact hnb
  · rw [hN, hep]
    exact hnn
  · rw [invariant_under_index_shift, hep]
    exact hjm

theorem linear_relations_from_power_identities {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F)
    (hb : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hc : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2))
    (E : F)
    (hE : E = b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) - b 2 ^ 7 * δ (b 2)) :
    (-b 2 ^ 7) * scaled_cross_difference D δ b 0 = b 0 ^ 7 * scaled_cross_difference D δ b 2 - 4 * E * pairwise_wronskian D b 1 3 ∧
      -((-b 2 ^ 7) * scaled_cross_difference D δ b 1) = (-b 1 ^ 7) * scaled_cross_difference D δ b 2 + 4 * E * pairwise_wronskian D b 0 3 ∧
      -((-b 2 ^ 7) * scaled_cross_difference D δ b 3) = b 3 ^ 7 * scaled_cross_difference D δ b 2 - 4 * E * pairwise_wronskian D b 0 1 := by
  subst hE
  simp only [scaled_cross_difference, three_by_three_determinant_minor, pairwise_wronskian, Matrix.det_fin_three, Matrix.of_apply, Function.comp]
  simp [Fin.succAbove, Fin.lt_def]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (-4 * (D (b 1) * δ (b 3) - D (b 3) * δ (b 1))) * hb +
      (4 * (b 1 * δ (b 3) - b 3 * δ (b 1))) * hc
  · linear_combination (4 * (D (b 0) * δ (b 3) - D (b 3) * δ (b 0))) * hb +
      (-4 * (b 0 * δ (b 3) - b 3 * δ (b 0))) * hc
  · linear_combination (-4 * (D (b 0) * δ (b 1) - D (b 1) * δ (b 0))) * hb +
      (4 * (b 0 * δ (b 1) - b 1 * δ (b 0))) * hc

theorem valuation_bound_from_quadratic_product {F : Type} [Field F] (w : Valuation F Γ) (x c : F) (R : Γ)
    (hc : w c ≤ w 2 * R) (he : w (x * (x + c)) ≤ w 4 * R ^ 2) : w x ≤ w 2 * R := by
  by_contra h
  replace h := lt_of_not_ge h
  have h1 : w (x + c) = w x := Valuation.map_add_eq_of_lt_left w (lt_of_le_of_lt hc h)
  have h4 : w (4 : F) * R ^ 2 = (w 2 * R) ^ 2 := by
    rw [mul_pow, ← map_pow]; norm_num
  rw [map_mul, h1, h4, ← pow_two] at he
  exact absurd he (not_le.mpr (pow_lt_pow_left₀ h zero_le two_ne_zero))

theorem b2_valuation_equals_min_under_small_condition {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (b : Fin 4 → F) (hs : sub_equiv_inductive D b) (hem : term_qmmesj w b < 1) :
    w (b 2) = norm_sup w b := by
  have valuation_bound_submodule_2 : norm_sup w b ≠ 0 := nonzero_when_first_nonzero w b (hs.ne 0)
  have hle : ∀ i, w (b i) ≤ norm_sup w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have height_zero_one_bound : max (w (b 0)) (w (b 1)) < norm_sup w b := by
    unfold term_qmmesj at hem
    rwa [div_lt_one₀ (zero_lt_iff.mpr valuation_bound_submodule_2)] at hem
  by_contra h2
  have h2' : w (b 2) < norm_sup w b := lt_of_le_of_ne (hle 2) h2
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty fun i => w (b i)
  have hi' : norm_sup w b = w (b i) := hi
  have h3 : w (b 3) = norm_sup w b := by
    fin_cases i
    · exact absurd (hi' ▸ le_max_left _ _ : norm_sup w b ≤ _) (not_le.mpr height_zero_one_bound)
    · exact absurd (hi' ▸ le_max_right _ _ : norm_sup w b ≤ _) (not_le.mpr height_zero_one_bound)
    · exact absurd hi'.symm (ne_of_lt h2')
    · exact hi'.symm
  have heq : b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8 - b 0 ^ 8 := by linear_combination hs.eq
  have hlt : ∀ j, w (b j) < norm_sup w b → w (b j ^ 8) < norm_sup w b ^ 8 := fun j hj => by
    rw [map_pow]; exact pow_lt_pow_left₀ hj zero_le (by norm_num)
  have hA : w (b 1 ^ 8 + b 2 ^ 8 - b 0 ^ 8) < norm_sup w b ^ 8 :=
    lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt (lt_of_le_of_lt (Valuation.map_add w _ _)
      (max_lt (hlt 1 (lt_of_le_of_lt (le_max_right _ _) height_zero_one_bound)) (hlt 2 h2')))
      (hlt 0 (lt_of_le_of_lt (le_max_left _ _) height_zero_one_bound)))
  rw [← heq, map_pow, h3] at hA
  exact lt_irrefl _ hA

theorem valuation_bound_derivation_valuation_bounds_4 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hs : sub_equiv_inductive D b) (h_intro_hypothesis : le_bound_one_quarter D w δ b) :
    w (diff_eighth_powers b) ≤ w 4 * norm_sup w b ^ 8 := by
  have hp : pairwise_wronskian D b 0 1 ≠ 0 := hs.coprime_quadruple_derivative_nonzero 0 1 (by decide)
  have valuation_bound_submodule_2 : norm_sup w b ≠ 0 := nonzero_when_first_nonzero w b (hs.ne 0)
  have omega1_relation : term_qmmesj w b ≠ 0 := nonzero_when_first_nonzero_2 w b (hs.ne 0)
  have valuation_subring_integral_2 : pair_sup D w b ≠ 0 := nonzero_under_conditions D w b (hs.ne 0) hp
  have hM1 : term_qmmesj w b ≤ 1 := le_one_valuation_equivalence_properties w b
  have hpos : term_hjnnub D w b ≤ (w 2 * (term_qmmesj w b * pair_sup D w b) ^ 2) ^ 2 :=
    le_trans (le_max_of_le_left (le_max_right _ _)) h_intro_hypothesis
  have hnb : term_ajacic w b ≤ w 4 * term_qmmesj w b ^ 8 := by
    by_contra hc
    replace hc := lt_of_not_ge hc
    have hnab_bound : term_ajacic w b ≠ 0 := ne_zero_of_lt hc
    unfold term_hjnnub at hpos
    rw [max_eq_left (le_of_lt hc)] at hpos
    have hd : 0 < term_qmmesj w b ^ 4 * term_ajacic w b :=
      zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ omega1_relation) hnab_bound)
    rw [div_le_iff₀ hd] at hpos
    have e1 : pair_sup D w b ^ 4 * term_ajacic w b ^ 2 = term_ajacic w b * (pair_sup D w b ^ 4 * term_ajacic w b) := by
      rw [pow_two]; ac_rfl
    have e2 : (w 2 * (term_qmmesj w b * pair_sup D w b) ^ 2) ^ 2 * (term_qmmesj w b ^ 4 * term_ajacic w b) =
        (w 4 * term_qmmesj w b ^ 8) * (pair_sup D w b ^ 4 * term_ajacic w b) := by
      have : w (4 : F) = w 2 ^ 2 := by rw [← map_pow]; norm_num
      rw [this]
      simp only [mul_pow, ← pow_mul]
      rw [show term_qmmesj w b ^ 8 = term_qmmesj w b ^ 4 * term_qmmesj w b ^ 4 by rw [← pow_add]]
      simp only [mul_comm, mul_left_comm, mul_assoc]
    rw [e1, e2] at hpos
    have hq : 0 < pair_sup D w b ^ 4 * term_ajacic w b :=
      zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ valuation_subring_integral_2) hnab_bound)
    exact absurd ((mul_le_mul_iff_left₀ hq).mp hpos) (not_le.mpr hc)
  have h_nb : term_ajacic w b ≤ w 4 :=
    le_trans hnb (mul_le_of_le_one_right' (pow_le_one₀ zero_le hM1))
  unfold term_ajacic at h_nb
  rwa [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ valuation_bound_submodule_2))] at h_nb

theorem valuation_max_bound_implies_m_bound {F : Type} [Field F] (w : Valuation F Γ) (N T : Γ) (m max_val_second_pair u v e p : F)
    (hN : N ≠ 0) (h2 : w 2 < 1) (hu : w u = N ^ 7) (boolean_component_weight : w v ≤ N ^ 7) (exponential_inverse_for_level_two : w max_val_second_pair ≤ T * N ^ 3)
    (he : w e ≤ w 2 * N ^ 8) (hp : w p ≤ T * N ^ 2)
    (h : w (u * m) ≤ max (w (v * max_val_second_pair)) (w (e * p))) : w m ≤ T * N ^ 3 := by
  rw [map_mul, map_mul, map_mul, hu] at h
  have h1 : w v * w max_val_second_pair ≤ N ^ 7 * (T * N ^ 3) := mul_le_mul' boolean_component_weight exponential_inverse_for_level_two
  have h3 : w e * w p ≤ N ^ 7 * (T * N ^ 3) :=
    calc w e * w p ≤ (w 2 * N ^ 8) * (T * N ^ 2) := mul_le_mul' he hp
      _ ≤ N ^ 8 * (T * N ^ 2) := mul_le_mul' (mul_le_of_le_one_left' h2.le) le_rfl
      _ = N ^ 7 * (T * N ^ 3) := by
        rw [show N ^ 8 = N ^ 7 * N by rw [pow_succ], show N ^ 3 = N ^ 2 * N by rw [pow_succ]]
        ac_rfl
  exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero 7 hN))).mp
    (le_trans h (max_le h1 h3))

theorem bounded_by_2 (hR : uniform_shift_bound_section_bundle_quotient) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (h2 : w 2 < 1) (hap : approximation_sequence 2 w δ) (specialized_chart_implication : ∀ g, valuation_int_part (w g) = 0) (hs : sub_equiv_inductive D b)
    (hem : term_qmmesj w b < 1) (hpn : def_valuation_family_main_theorem_6 D w b < term_qmmesj w b * pair_sup D w b)
    (hmn : extended_model D w δ b 2 ≤ term_qmmesj w b * pair_sup D w b) (h_intro_hypothesis : le_bound_one_quarter D w δ b) :
    def_valuation_family_main_theorem_8 D w δ b ≤ pair_sup D w b := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have valuation_bound_submodule_2 : norm_sup w b ≠ 0 := nonzero_when_first_nonzero w b (hs.ne 0)
  have h_scaled_bound_5 : 0 < norm_sup w b ^ 3 := zero_lt_iff.mpr (pow_ne_zero 3 valuation_bound_submodule_2)
  have hle : ∀ i, w (b i) ≤ norm_sup w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have hb2 : w (b 2) = norm_sup w b := b2_valuation_equals_min_under_small_condition w b hs hem
  have hbe := valuation_bound_derivation_valuation_bounds_4 w δ b hs h_intro_hypothesis
  have hsq : ∀ i, w (2 * b i ^ 4) ≤ w 2 * norm_sup w b ^ 4 := fun i => by
    rw [map_mul, map_pow]; exact mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (hle i) 4)
  have z_sub_x_ne_zero : w 4 * (norm_sup w b ^ 4) ^ 2 = w 4 * norm_sup w b ^ 8 := by rw [← pow_mul]
  have hy : w (b 0 ^ 4 - b 1 ^ 4) ≤ w 2 * norm_sup w b ^ 4 :=
    valuation_bound_from_quadratic_product w _ (2 * b 1 ^ 4) _ (hsq 1) (by
      rw [z_sub_x_ne_zero, show (b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 1 ^ 4 + 2 * b 1 ^ 4) = diff_eighth_powers b by
        unfold diff_eighth_powers; ring]
      exact hbe)
  have hz : w (b 2 ^ 4 - b 3 ^ 4) ≤ w 2 * norm_sup w b ^ 4 :=
    valuation_bound_from_quadratic_product w _ (2 * b 3 ^ 4) _ (hsq 3) (by
      rw [z_sub_x_ne_zero, show (b 2 ^ 4 - b 3 ^ 4) * (b 2 ^ 4 - b 3 ^ 4 + 2 * b 3 ^ 4) = diff_eighth_powers b by
        unfold diff_eighth_powers; linear_combination (-1 : F) * hs.eq]
      exact hbe)
  have hQ : w (b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ≤ w 2 * norm_sup w b ^ 4 := by
    rw [show b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4 = (b 0 ^ 4 - b 1 ^ 4) - (b 2 ^ 4 - b 3 ^ 4) by
      ring]
    exact le_trans (Valuation.map_sub w _ _) (max_le hy hz)
  have exists_lift_with_decomposition : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff w).mpr two_ne_zero
  have card_lower_bound : w ((b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ^ 2 / 2) ≤ w 2 * norm_sup w b ^ 8 := by
    rw [map_div₀, map_pow, div_le_iff₀ (zero_lt_iff.mpr exists_lift_with_decomposition)]
    calc _ ≤ (w 2 * norm_sup w b ^ 4) ^ 2 := pow_le_pow_left₀ zero_le hQ 2
      _ = w 2 * norm_sup w b ^ 8 * w 2 := by
        rw [show norm_sup w b ^ 8 = (norm_sup w b ^ 4) ^ 2 by rw [← pow_mul], mul_pow, pow_two, pow_two]
        ac_rfl
  have polynomial_evaluation_main_result := (hR K F w δ h2 hap).1 b hs.eq
  have v4_times_e_lt_m : w (4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) -
      b 2 ^ 7 * δ (b 2))) ≤ w 2 * norm_sup w b ^ 8 := by
    rw [← add_sub_cancel_right (4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) -
      b 2 ^ 7 * δ (b 2))) ((b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ^ 2 / 2)]
    exact le_trans (Valuation.map_sub w _ _) (max_le polynomial_evaluation_main_result card_lower_bound)
  have hc : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
    have hd := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat,
      Nat.reduceSub] at hd
    linear_combination (1 / 8 : F) * hd
  obtain ⟨c0, c1, matrix_divisibility_implies_subspace_preservation⟩ := linear_relations_from_power_identities D δ b hs.eq hc _ rfl
  have hP : ∀ k l, w (pairwise_wronskian D b k l) ≤ pair_sup D w b * norm_sup w b ^ 2 := fun k l => by
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2))
      (Finset.mem_univ (k, l))
    unfold pair_sup; rw [div_mul_cancel₀ _ (pow_ne_zero 2 valuation_bound_submodule_2)]; exact this
  have exponential_inverse_for_level_two : w (scaled_cross_difference D δ b 2) ≤ pair_sup D w b * norm_sup w b ^ 3 := by
    have := le_trans hmn (mul_le_of_le_one_left' (le_one_valuation_equivalence_properties w b))
    unfold extended_model at this; rwa [div_le_iff₀ h_scaled_bound_5] at this
  have hu : w (-b 2 ^ 7) = norm_sup w b ^ 7 := by rw [Valuation.map_neg, map_pow, hb2]
  have boolean_component_weight : ∀ i, w (b i ^ 7) ≤ norm_sup w b ^ 7 := fun i => by
    rw [map_pow]; exact pow_le_pow_left₀ zero_le (hle i) 7
  have pair_zero_eq_encode_decode_state : w (scaled_cross_difference D δ b 0) ≤ pair_sup D w b * norm_sup w b ^ 3 :=
    valuation_max_bound_implies_m_bound w _ _ _ _ _ _ _ _ valuation_bound_submodule_2 h2 hu (boolean_component_weight 0) exponential_inverse_for_level_two v4_times_e_lt_m (hP 1 3)
      (by rw [c0]; exact Valuation.map_sub w _ _)
  have f1 : w (scaled_cross_difference D δ b 1) ≤ pair_sup D w b * norm_sup w b ^ 3 :=
    valuation_max_bound_implies_m_bound w _ _ _ _ _ _ _ _ valuation_bound_submodule_2 h2 hu (by rw [Valuation.map_neg]; exact boolean_component_weight 1) exponential_inverse_for_level_two
      v4_times_e_lt_m (hP 0 3) (by rw [← Valuation.map_neg w (-b 2 ^ 7 * scaled_cross_difference D δ b 1), c1]
                                   exact Valuation.map_add w _ _)
  have parametric_hypotheses_imply_cardinality_bound : w (scaled_cross_difference D δ b 3) ≤ pair_sup D w b * norm_sup w b ^ 3 :=
    valuation_max_bound_implies_m_bound w _ _ _ _ _ _ _ _ valuation_bound_submodule_2 h2 hu (boolean_component_weight 3) exponential_inverse_for_level_two v4_times_e_lt_m (hP 0 1)
      (by rw [← Valuation.map_neg w (-b 2 ^ 7 * scaled_cross_difference D δ b 3), matrix_divisibility_implies_subspace_preservation]; exact Valuation.map_sub w _ _)
  have h_m_le_j : ∀ j, extended_model D w δ b j ≤ pair_sup D w b := by
    intro j
    have hj : w (scaled_cross_difference D δ b j) ≤ pair_sup D w b * norm_sup w b ^ 3 := by
      fin_cases j
      · exact pair_zero_eq_encode_decode_state
      · exact f1
      · exact exponential_inverse_for_level_two
      · exact parametric_hypotheses_imply_cardinality_bound
    unfold extended_model; rw [div_le_iff₀ h_scaled_bound_5]; exact hj
  exact Finset.sup_le fun j _ => h_m_le_j j

theorem max_valuation_addition_perturbation {F : Type} [Field F] (w : Valuation F Γ) (y e : F) {c : Γ}
    (he : w e ≤ c) : max (w (y + e)) c = max (w y) c := by
  apply le_antisymm
  · exact max_le ((w.map_add y e).trans (max_le_max le_rfl he)) (le_max_right _ _)
  · refine max_le ?_ (le_max_right _ _)
    have h := w.map_sub (y + e) e
    rw [add_sub_cancel_right] at h
    exact h.trans (max_le_max le_rfl he)

theorem max_mul_distributes_derivation_valuation_bounds_4_3 (x y k : Γ) : max x y * k = max (x * k) (y * k) :=
  Monotone.map_max (f := fun z : Γ => z * k) fun _ _ h => mul_le_mul_left h k

theorem mul_lt_of_lt_one_right_2 {x c : Γ} (hx : x < 1) (hc : c ≠ 0) : x * c < c := by
  by_contra h
  rw [not_lt] at h
  have h2 := mul_le_mul_left h c⁻¹
  rw [mul_inv_cancel_right₀ hc, mul_inv_cancel₀ hc] at h2
  exact absurd hx (not_lt.mpr h2)

theorem le_of_mul_le_mul_left_2 {a x y : Γ} (ha : a ≠ 0) (h : a * x ≤ a * y) : x ≤ y := by
  have h2 := mul_le_mul_right h a⁻¹
  rwa [inv_mul_cancel_left₀ ha, inv_mul_cancel_left₀ ha] at h2

theorem valuation_linear_combination_bound_derivation_valuation_bounds_4_3 {F : Type} [Field F] (w : Valuation F Γ) {p q r X Y Z : F}
    {A B : Γ} (hp : w p ≠ 0) (h : p * X = q * Y + r * Z) (hq : w q * w Y ≤ w p * A)
    (hr : w r * w Z ≤ w p * B) : w X ≤ max A B := by
  refine le_of_mul_le_mul_left_2 hp ?_
  rw [← map_mul, h, show w p * max A B = max (w p * A) (w p * B) from
    Monotone.map_max (f := fun z : Γ => w p * z) fun _ _ hz => mul_le_mul_right hz _]
  refine (w.map_add _ _).trans (max_le_max ?_ ?_)
  · rw [map_mul]; exact hq
  · rw [map_mul]; exact hr

theorem derivation_symmetric_valuation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) (i j : Fin 4) :
    w (pairwise_wronskian D b j i) = w (pairwise_wronskian D b i j) := by
  have e : pairwise_wronskian D b j i = -pairwise_wronskian D b i j := by simp only [pairwise_wronskian]; ring
  rw [e, Valuation.map_neg]

theorem max_valuation_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) {E P N : Γ}
    (hN : N ≠ 0) (hE : E ≤ 1) (h2 : w (a 2) = N) (h3 : w (a 3) = N) (h0 : w (a 0) ≤ E * N)
    (hmi : w (scaled_cross_difference D δ a 2) ≤ w 2 * E * P * N ^ 3) (hbe : w (diff_eighth_powers a) ≤ w 2 * w 2 * E ^ 8 * N ^ 8)
    (h13 : w (pairwise_wronskian D a 1 3) = P * N ^ 2) :
    max (w (def_valuation_family_main_theorem_5 D δ a) * N ^ 14) (w 2 * w 2 * E ^ 2 * P ^ 2 * N ^ 13) =
      max (w (pairwise_wronskian D a 0 1) * P * N ^ 11) (w 2 * w 2 * E ^ 2 * P ^ 2 * N ^ 13) := by
  have hnum : w (def_valuation_family_main_theorem_5 D δ a) * N ^ 14 = w (a 0 ^ 7 * scaled_cross_difference D δ a 2 ^ 2 +
      pairwise_wronskian D a 1 3 * (a 2 ^ 8 * a 3 * pairwise_wronskian D a 0 1 + diff_eighth_powers a * a 0 * pairwise_wronskian D a 1 3)) := by
    rw [def_valuation_family_main_theorem_5, map_div₀, map_pow, h2, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  have hsplit : a 0 ^ 7 * scaled_cross_difference D δ a 2 ^ 2 +
      pairwise_wronskian D a 1 3 * (a 2 ^ 8 * a 3 * pairwise_wronskian D a 0 1 + diff_eighth_powers a * a 0 * pairwise_wronskian D a 1 3) =
      pairwise_wronskian D a 1 3 * (a 2 ^ 8 * a 3 * pairwise_wronskian D a 0 1) +
        (a 0 ^ 7 * scaled_cross_difference D δ a 2 ^ 2 + diff_eighth_powers a * a 0 * pairwise_wronskian D a 1 3 ^ 2) := by ring
  have log_bound : w (pairwise_wronskian D a 1 3 * (a 2 ^ 8 * a 3 * pairwise_wronskian D a 0 1)) =
      w (pairwise_wronskian D a 0 1) * P * N ^ 11 := by
    simp only [map_mul, map_pow, h13, h2, h3]
    simp only [mul_pow, pow_succ, pow_zero, one_mul]
    ac_rfl
  have c_plus_8_le_c : E ^ 9 ≤ E ^ 2 := pow_le_pow_right_of_le_one' hE (by norm_num)
  have weight_product_bound : w (a 0 ^ 7 * scaled_cross_difference D δ a 2 ^ 2) ≤ w 2 * w 2 * E ^ 2 * P ^ 2 * N ^ 13 := by
    rw [map_mul, map_pow, map_pow]
    calc w (a 0) ^ 7 * w (scaled_cross_difference D δ a 2) ^ 2 ≤ (E * N) ^ 7 * (w 2 * E * P * N ^ 3) ^ 2 :=
          mul_le_mul' (pow_le_pow_left' h0 7) (pow_le_pow_left' hmi 2)
      _ = w 2 * w 2 * P ^ 2 * N ^ 13 * E ^ 9 := by
          simp only [mul_pow, pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ w 2 * w 2 * P ^ 2 * N ^ 13 * E ^ 2 := mul_le_mul_right c_plus_8_le_c _
      _ = _ := by simp only [mul_pow, pow_succ, pow_zero, one_mul]; ac_rfl
  have valuation_product_bound : w (diff_eighth_powers a * a 0 * pairwise_wronskian D a 1 3 ^ 2) ≤ w 2 * w 2 * E ^ 2 * P ^ 2 * N ^ 13 := by
    rw [map_mul, map_mul, map_pow, h13]
    calc w (diff_eighth_powers a) * w (a 0) * (P * N ^ 2) ^ 2 ≤
          w 2 * w 2 * E ^ 8 * N ^ 8 * (E * N) * (P * N ^ 2) ^ 2 :=
          mul_le_mul_left (mul_le_mul' hbe h0) _
      _ = w 2 * w 2 * P ^ 2 * N ^ 13 * E ^ 9 := by
          simp only [mul_pow, pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ w 2 * w 2 * P ^ 2 * N ^ 13 * E ^ 2 := mul_le_mul_right c_plus_8_le_c _
      _ = _ := by simp only [mul_pow, pow_succ, pow_zero, one_mul]; ac_rfl
  rw [hnum, hsplit, max_valuation_addition_perturbation w _ _ ((w.map_add _ _).trans (max_le weight_product_bound valuation_product_bound)),
    log_bound]

theorem max_valuation_equality_under_hypotheses (hR : uniform_shift_bound_section_bundle_quotient) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (h2 : w 2 < 1) (hap : approximation_sequence 2 w δ) (specialized_chart_implication : ∀ g, valuation_int_part (w g) = 0) (hs : sub_equiv_inductive D b)
    (hem : term_qmmesj w b < 1) (hpn : def_valuation_family_main_theorem_6 D w b < term_qmmesj w b * pair_sup D w b)
    (hmn : extended_model D w δ b 2 ≤ w 2 * term_qmmesj w b * pair_sup D w b) (hjm : def_valuation_family_main_theorem_8 D w δ b ≤ pair_sup D w b)
    (hnn : cross_pair_norm D w b ≤ w 2 * term_qmmesj w b ^ 2 * pair_sup D w b) (hnb : term_ajacic w b ≤ w 4 * term_qmmesj w b ^ 8)
    (hb2 : w (b 2) = norm_sup w b) (h_growth_bound_5 : w (b 3) = norm_sup w b) (h_intro_hypothesis : le_bound_one_quarter D w δ b) :
    max (max (norm_sup w b * w (def_valuation_family_main_theorem_5 D δ b)) (norm_sup w b * w (def_valuation_family_main_theorem_5 D δ (four_permutations 1 b))))
        (w 4 * (term_qmmesj w b * pair_sup D w b) ^ 2) =
      max (cross_pair_norm D w b * pair_sup D w b) (w 4 * (term_qmmesj w b * pair_sup D w b) ^ 2) := by
  classical
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have corollary_Q : b 0 ≠ 0 := hs.ne 0
  have hN : norm_sup w b ≠ 0 := nonzero_when_first_nonzero w b corollary_Q
  have h_e_eq_zero : term_qmmesj w b ≠ 0 := nonzero_when_first_nonzero_2 w b corollary_Q
  have h_lift_decomposition : w 4 = w 2 * w 2 := by rw [← map_mul]; norm_num
  have hm : max (w (b 0)) (w (b 1)) = term_qmmesj w b * norm_sup w b := by
    rw [term_qmmesj, div_mul_cancel₀ _ hN]
  have ht : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2)) =
      pair_sup D w b * norm_sup w b ^ 2 := by
    rw [pair_sup, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  have quad_eq_three_q : max (w (pairwise_wronskian D b 0 1)) (w (pairwise_wronskian D b 2 3)) = cross_pair_norm D w b * norm_sup w b ^ 2 := by
    rw [cross_pair_norm, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  have h_sigma_eq : ∀ k, w (scaled_cross_difference D δ b k) = extended_model D w δ b k * norm_sup w b ^ 3 := fun k => by
    rw [extended_model, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  have kronecker_idx_lt : w (diff_eighth_powers b) = term_ajacic w b * norm_sup w b ^ 8 := by
    rw [term_ajacic, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  have h_model_le_range : ∀ k, extended_model D w δ b k ≤ pair_sup D w b := fun k =>
    (Finset.le_sup (f := extended_model D w δ b) (Finset.mem_univ k)).trans hjm
  refine mul_right_cancel₀ (pow_ne_zero 13 hN) ?_
  have monomial_le_g : ∀ x, norm_sup w b * x * norm_sup w b ^ 13 = x * norm_sup w b ^ 14 := fun x => by
    rw [show norm_sup w b ^ 14 = norm_sup w b ^ 13 * norm_sup w b from pow_succ _ _]; ac_rfl
  have e_map_i_idempotent : w 4 * (term_qmmesj w b * pair_sup D w b) ^ 2 * norm_sup w b ^ 13 =
      w 2 * w 2 * term_qmmesj w b ^ 2 * pair_sup D w b ^ 2 * norm_sup w b ^ 13 := by
    rw [h_lift_decomposition, mul_pow]; simp only [mul_comm, mul_assoc, mul_left_comm]
  have def_valuation_family_main_theorem_3 : cross_pair_norm D w b * pair_sup D w b * norm_sup w b ^ 13 =
      max (w (pairwise_wronskian D b 0 1) * pair_sup D w b * norm_sup w b ^ 11) (w (pairwise_wronskian D b 2 3) * pair_sup D w b * norm_sup w b ^ 11) := by
    rw [show norm_sup w b ^ 13 = norm_sup w b ^ 2 * norm_sup w b ^ 11 by rw [← pow_add],
      show cross_pair_norm D w b * pair_sup D w b * (norm_sup w b ^ 2 * norm_sup w b ^ 11) =
        cross_pair_norm D w b * norm_sup w b ^ 2 * pair_sup D w b * norm_sup w b ^ 11 by ac_rfl,
      ← quad_eq_three_q, max_mul_distributes_derivation_valuation_bounds_4_3, max_mul_distributes_derivation_valuation_bounds_4_3]
  rw [max_mul_distributes_derivation_valuation_bounds_4_3, max_mul_distributes_derivation_valuation_bounds_4_3, max_mul_distributes_derivation_valuation_bounds_4_3, monomial_le_g, monomial_le_g, e_map_i_idempotent, def_valuation_family_main_theorem_3]
  clear monomial_le_g e_map_i_idempotent def_valuation_family_main_theorem_3 h_intro_hypothesis hpn
  generalize norm_sup w b = N at *
  generalize term_qmmesj w b = E at *
  generalize pair_sup D w b = P at *
  have hE : E ≤ 1 := hem.le
  have h_nonneg_7 : E * N ≠ 0 := mul_ne_zero h_e_eq_zero hN
  have swap_flag := derivation_symmetric_valuation D w b
  have intertwining_structured_decomposition_partition_3 : ∀ i j, w (pairwise_wronskian D b i j) ≤ P * N ^ 2 := fun i j =>
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2))
      (Finset.mem_univ (i, j))).trans ht.le
  have h_fst_sq_le_prod_sq : w (scaled_cross_difference D δ b 2) ≤ w 2 * E * P * N ^ 3 := by
    rw [h_sigma_eq]; exact mul_le_mul_left hmn _
  have h_sigma_fst_bound : ∀ k, w (scaled_cross_difference D δ b k) ≤ P * N ^ 3 := fun k => by
    rw [h_sigma_eq]; exact mul_le_mul_left (h_model_le_range k) _
  have perm_valuation_pair : w (pairwise_wronskian D b 0 1) ≤ w 2 * E ^ 2 * P * N ^ 2 :=
    (le_max_left _ _).trans (quad_eq_three_q.le.trans (mul_le_mul_left hnn _))
  have h_prime_cases : w (pairwise_wronskian D b 2 3) ≤ w 2 * E ^ 2 * P * N ^ 2 :=
    (le_max_right _ _).trans (quad_eq_three_q.le.trans (mul_le_mul_left hnn _))
  have hbe : w (diff_eighth_powers b) ≤ w 2 * w 2 * E ^ 8 * N ^ 8 := by
    rw [kronecker_idx_lt, ← h_lift_decomposition]; exact mul_le_mul_left hnb _
  have hlt : w (diff_eighth_powers b) < (E * N) ^ 8 := by
    refine hbe.trans_lt ?_
    rw [show w 2 * w 2 * E ^ 8 * N ^ 8 = w 2 * w 2 * (E * N) ^ 8 by rw [mul_pow]; ac_rfl]
    exact mul_lt_of_lt_one_right_2 (mul_lt_one' h2 h2) (pow_ne_zero 8 h_nonneg_7)
  have h_place_height_2 : w (b 0) = w (b 1) := by
    by_contra kernel_nonzero_3
    rcases lt_or_gt_of_ne kernel_nonzero_3 with l | l
    · have e : w (diff_eighth_powers b) = w (b 1) ^ 8 := by
        rw [diff_eighth_powers, Valuation.map_sub_eq_of_lt_right, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ l zero_le (by norm_num)
      rw [e, ← hm, max_eq_right l.le] at hlt
      exact lt_irrefl _ hlt
    · have e : w (diff_eighth_powers b) = w (b 0) ^ 8 := by
        rw [diff_eighth_powers, Valuation.map_sub_eq_of_lt_left, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ l zero_le (by norm_num)
      rw [e, ← hm, max_eq_left l.le] at hlt
      exact lt_irrefl _ hlt
  have h_valuation_eq_one_2 : w (b 0) = E * N := by rw [← hm, ← h_place_height_2, max_self]
  have h_w_b1_eq : w (b 1) = E * N := by rw [← h_place_height_2, h_valuation_eq_one_2]
  have valuation_subring_integral_2 : P * N ^ 2 ≠ 0 := fun h0 =>
    ((Valuation.ne_zero_iff w).mpr (hs.coprime_quadruple_derivative_nonzero 0 1 (by decide)))
      (le_antisymm ((intertwining_structured_decomposition_partition_3 0 1).trans h0.le) zero_le)
  have threshold_2 : w 2 * E * P * N ^ 2 < P * N ^ 2 := by
    have := mul_lt_of_lt_one_right_2 (mul_lt_one_of_lt_of_le h2 hE) valuation_subring_integral_2
    simpa only [mul_assoc] using this
  have implies_euclidean_plane : w 2 * E ^ 2 * P * N ^ 2 ≤ w 2 * E * P * N ^ 2 := by
    calc w 2 * E ^ 2 * P * N ^ 2 = w 2 * E * P * N ^ 2 * E := by rw [pow_two]; ac_rfl
      _ ≤ w 2 * E * P * N ^ 2 * 1 := mul_le_mul_right hE _
      _ = _ := mul_one _
  have h_int_rat_pair : N * w (pairwise_wronskian D b 0 1) ≤ E * N * (w 2 * E * P * N ^ 2) :=
    (mul_le_mul_right perm_valuation_pair N).trans (le_of_eq (by rw [pow_two]; ac_rfl))
  have pow_sq_le_pow_cube : E * N * w (pairwise_wronskian D b 2 3) ≤ N * (w 2 * E * P * N ^ 2) := by
    calc E * N * w (pairwise_wronskian D b 2 3) ≤ E * (N * (w 2 * E * P * N ^ 2)) := by
          rw [mul_assoc]; exact mul_le_mul_right (mul_le_mul_right (h_prime_cases.trans implies_euclidean_plane) _) _
      _ ≤ 1 * (N * (w 2 * E * P * N ^ 2)) := mul_le_mul_left hE _
      _ = _ := one_mul _
  have kernel_nonzero : w (b 2) ≠ 0 := by rw [hb2]; exact hN
  have h_kernel_nonzero : w (b 3) ≠ 0 := by rw [h_growth_bound_5]; exact hN
  have h_b1_ne_zero : w (b 1) ≠ 0 := by rw [h_w_b1_eq]; exact h_nonneg_7
  have h_w_b0_ne_zero : w (b 0) ≠ 0 := by rw [h_valuation_eq_one_2]; exact h_nonneg_7
  have h12 : w (pairwise_wronskian D b 1 2) ≤ max (w (pairwise_wronskian D b 1 3)) (w 2 * E * P * N ^ 2) :=
    valuation_linear_combination_bound_derivation_valuation_bounds_4_3 w h_kernel_nonzero (q := b 2) (r := b 1) (Y := pairwise_wronskian D b 1 3) (Z := pairwise_wronskian D b 3 2)
      (by simp only [pairwise_wronskian]; ring) (by rw [hb2, h_growth_bound_5]) (by rw [h_w_b1_eq, h_growth_bound_5, swap_flag]; exact pow_sq_le_pow_cube)
  have h_height_bound_7 : w (pairwise_wronskian D b 0 2) ≤ max (w (pairwise_wronskian D b 1 3)) (w 2 * E * P * N ^ 2) := by
    refine (valuation_linear_combination_bound_derivation_valuation_bounds_4_3 w h_b1_ne_zero (q := b 2) (r := b 0) (Y := pairwise_wronskian D b 0 1)
      (Z := pairwise_wronskian D b 1 2) (A := w 2 * E * P * N ^ 2)
      (B := max (w (pairwise_wronskian D b 1 3)) (w 2 * E * P * N ^ 2)) (by simp only [pairwise_wronskian]; ring)
      (by rw [hb2, h_w_b1_eq]; exact h_int_rat_pair)
      (by rw [h_valuation_eq_one_2, h_w_b1_eq]; exact mul_le_mul_right h12 _)).trans ?_
    exact max_le (le_max_right _ _) le_rfl
  have sum_ne_zero : w (pairwise_wronskian D b 0 3) ≤ max (w (pairwise_wronskian D b 1 3)) (w 2 * E * P * N ^ 2) := by
    refine (valuation_linear_combination_bound_derivation_valuation_bounds_4_3 w h_b1_ne_zero (q := b 3) (r := b 0) (Y := pairwise_wronskian D b 0 1)
      (Z := pairwise_wronskian D b 1 3) (A := w 2 * E * P * N ^ 2) (B := w (pairwise_wronskian D b 1 3))
      (by simp only [pairwise_wronskian]; ring) (by rw [h_growth_bound_5, h_w_b1_eq]; exact h_int_rat_pair)
      (by rw [h_valuation_eq_one_2, h_w_b1_eq])).trans ?_
    exact max_le (le_max_right _ _) (le_max_left _ _)
  have height_zero_one_bound : w (pairwise_wronskian D b 0 1) ≤ max (w (pairwise_wronskian D b 1 3)) (w 2 * E * P * N ^ 2) :=
    le_max_of_le_right (perm_valuation_pair.trans implies_euclidean_plane)
  have h23 : w (pairwise_wronskian D b 2 3) ≤ max (w (pairwise_wronskian D b 1 3)) (w 2 * E * P * N ^ 2) :=
    le_max_of_le_right (h_prime_cases.trans implies_euclidean_plane)
  have h13 : w (pairwise_wronskian D b 1 3) ≤ max (w (pairwise_wronskian D b 1 3)) (w 2 * E * P * N ^ 2) := le_max_left _ _
  have hdiag : ∀ i, w (pairwise_wronskian D b i i) = 0 := fun i => by simp [pairwise_wronskian]
  have cubic_diophantine_bound_for_helper_fn : ∀ i j, w (pairwise_wronskian D b i j) ≤ max (w (pairwise_wronskian D b 1 3)) (w 2 * E * P * N ^ 2) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue] <;>
      first
      | exact height_zero_one_bound | exact h23 | exact h13 | exact sum_ne_zero | exact h12 | exact h_height_bound_7
      | (rw [swap_flag]; first | exact height_zero_one_bound | exact h23 | exact h13 | exact sum_ne_zero | exact h12 | exact h_height_bound_7)
      | (rw [hdiag]; exact zero_le)
  have h_t_upper_bound : P * N ^ 2 ≤ max (w (pairwise_wronskian D b 1 3)) (w 2 * E * P * N ^ 2) := by
    rw [← ht]; exact Finset.sup_le fun q _ => cubic_diophantine_bound_for_helper_fn q.1 q.2
  have h_linear_comb_eq : w (pairwise_wronskian D b 1 3) = P * N ^ 2 := by
    refine le_antisymm (intertwining_structured_decomposition_partition_3 1 3) ?_
    rcases le_max_iff.mp h_t_upper_bound with h | h
    · exact h
    · exact absurd (threshold_2.trans_le h) (lt_irrefl _)
  have h_renaming_exists_3 : w (pairwise_wronskian D b 1 2) ≤ max (w 2 * E * P * N ^ 2) (w (pairwise_wronskian D b 0 2)) :=
    valuation_linear_combination_bound_derivation_valuation_bounds_4_3 w h_w_b0_ne_zero (q := b 2) (r := b 1) (Y := pairwise_wronskian D b 1 0) (Z := pairwise_wronskian D b 0 2)
      (by simp only [pairwise_wronskian]; ring) (by rw [hb2, h_valuation_eq_one_2, swap_flag]; exact h_int_rat_pair) (by rw [h_w_b1_eq, h_valuation_eq_one_2])
  have tale_specialization_property : w (pairwise_wronskian D b 1 3) ≤ max (max (w 2 * E * P * N ^ 2) (w (pairwise_wronskian D b 0 2)))
      (w 2 * E * P * N ^ 2) :=
    valuation_linear_combination_bound_derivation_valuation_bounds_4_3 w kernel_nonzero (q := b 3) (r := b 1) (Y := pairwise_wronskian D b 1 2) (Z := pairwise_wronskian D b 2 3)
      (by simp only [pairwise_wronskian]; ring) (by rw [h_growth_bound_5, hb2]; exact mul_le_mul_right h_renaming_exists_3 _)
      (by rw [h_w_b1_eq, hb2]; exact pow_sq_le_pow_cube)
  have h_exact : w (pairwise_wronskian D b 0 2) = P * N ^ 2 := by
    refine le_antisymm (intertwining_structured_decomposition_partition_3 0 2) ?_
    have hT : P * N ^ 2 ≤ max (w (pairwise_wronskian D b 0 2)) (w 2 * E * P * N ^ 2) := by
      rw [← h_linear_comb_eq]
      exact tale_specialization_property.trans (max_le (max_le (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _))
    rcases le_max_iff.mp hT with h | h
    · exact h
    · exact absurd (threshold_2.trans_le h) (lt_irrefl _)
  have hmid : pairwise_wronskian D b 1 3 * scaled_cross_difference D δ b 3 = pairwise_wronskian D b 1 0 * scaled_cross_difference D δ b 0 + pairwise_wronskian D b 1 2 * scaled_cross_difference D δ b 2 := by
    simp only [pairwise_wronskian, scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three, Matrix.of_apply]
    simp [Fin.succAbove]
    ring
  have h_witness4 : w (scaled_cross_difference D δ b 3) ≤ w 2 * E * P * N ^ 3 := by
    have hq : w (pairwise_wronskian D b 1 0) * w (scaled_cross_difference D δ b 0) ≤ w (pairwise_wronskian D b 1 3) * (w 2 * E * P * N ^ 3) := by
      rw [swap_flag, h_linear_comb_eq]
      calc w (pairwise_wronskian D b 0 1) * w (scaled_cross_difference D δ b 0) ≤ w 2 * E ^ 2 * P * N ^ 2 * (P * N ^ 3) :=
            mul_le_mul' perm_valuation_pair (h_sigma_fst_bound 0)
        _ = P * N ^ 2 * (w 2 * E * P * N ^ 3) * E := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ P * N ^ 2 * (w 2 * E * P * N ^ 3) * 1 := mul_le_mul_right hE _
        _ = _ := mul_one _
    have hr : w (pairwise_wronskian D b 1 2) * w (scaled_cross_difference D δ b 2) ≤ w (pairwise_wronskian D b 1 3) * (w 2 * E * P * N ^ 3) := by
      rw [h_linear_comb_eq]; exact mul_le_mul' (intertwining_structured_decomposition_partition_3 1 2) h_fst_sq_le_prod_sq
    have := valuation_linear_combination_bound_derivation_valuation_bounds_4_3 w (by rw [h_linear_comb_eq]; exact valuation_subring_integral_2) hmid hq hr
    rwa [max_self] at this
  have hkmi : scaled_cross_difference D δ (four_permutations 1 b) 2 = -scaled_cross_difference D δ b 3 := by
    simp only [scaled_cross_difference, three_by_three_determinant_minor, four_permutations, Matrix.det_fin_three, Matrix.of_apply]
    simp [Fin.succAbove]
    ring
  have index_neg_perm : diff_eighth_powers (four_permutations 1 b) = -diff_eighth_powers b := by
    simp only [diff_eighth_powers]
    show b 1 ^ 8 - b 0 ^ 8 = -(b 0 ^ 8 - b 1 ^ 8)
    ring
  have lin_comb_perm_eq : pairwise_wronskian D (four_permutations 1 b) 1 3 = pairwise_wronskian D b 0 2 := by simp only [pairwise_wronskian]; rfl
  have h_linear_comb_swap : pairwise_wronskian D (four_permutations 1 b) 0 1 = pairwise_wronskian D b 1 0 := by simp only [pairwise_wronskian]; rfl
  have hA := max_valuation_identity D w δ b hN hE hb2 h_growth_bound_5 h_valuation_eq_one_2.le h_fst_sq_le_prod_sq hbe h_linear_comb_eq
  have hB := max_valuation_identity D w δ (four_permutations 1 b) hN hE (h_growth_bound_5 : w (four_permutations 1 b 2) = N)
    (hb2 : w (four_permutations 1 b 3) = N) (h_w_b1_eq.le : w (four_permutations 1 b 0) ≤ E * N)
    (by rw [hkmi, Valuation.map_neg]; exact h_witness4) (by rw [index_neg_perm, Valuation.map_neg]; exact hbe)
    (by rw [lin_comb_perm_eq]; exact h_exact)
  rw [h_linear_comb_swap, swap_flag] at hB
  have hd : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
    have z_sub_x_ne_zero := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      show (8 - 1 : ℕ) = 7 from rfl] at z_sub_x_ne_zero
    have eight_ne_zero : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ eight_ne_zero
    linear_combination z_sub_x_ne_zero
  have fiber_product_construction : b 2 ^ 8 * b 0 * b 1 * pairwise_wronskian D b 2 3 =
      b 0 ^ 8 * b 2 * b 3 * pairwise_wronskian D b 0 1 + diff_eighth_powers b * b 0 * b 2 * pairwise_wronskian D b 1 3 := by
    simp only [diff_eighth_powers, pairwise_wronskian]
    linear_combination (b 0 * b 1 * b 2 * b 3) * hd - (b 0 * b 1 * b 2 * D (b 3)) * hs.eq
  have hz : w (pairwise_wronskian D b 2 3) ≤ max (w (pairwise_wronskian D b 0 1)) (w 2 * w 2 * E ^ 2 * P * N ^ 2) := by
    have hpz : w (b 2 ^ 8 * b 0 * b 1) ≠ 0 := by
      simp only [map_mul, map_pow]
      rw [hb2, h_valuation_eq_one_2, h_w_b1_eq]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hN) h_nonneg_7) h_nonneg_7
    refine valuation_linear_combination_bound_derivation_valuation_bounds_4_3 w hpz fiber_product_construction ?_ ?_
    · simp only [map_mul, map_pow]
      rw [h_valuation_eq_one_2, h_w_b1_eq, hb2, h_growth_bound_5]
      refine mul_le_mul_left ?_ _
      calc (E * N) ^ 8 * N * N = N ^ 8 * (E * N) * (E * N) * E ^ 6 := by
            simp only [mul_pow, pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ N ^ 8 * (E * N) * (E * N) * 1 := mul_le_mul_right (pow_le_one' hE 6) _
        _ = _ := mul_one _
    · simp only [map_mul, map_pow]
      rw [h_valuation_eq_one_2, hb2, h_w_b1_eq, h_linear_comb_eq]
      calc w (diff_eighth_powers b) * (E * N) * N * (P * N ^ 2) ≤
            w 2 * w 2 * E ^ 8 * N ^ 8 * (E * N) * N * (P * N ^ 2) :=
            mul_le_mul_left (mul_le_mul_left (mul_le_mul_left hbe _) _) _
        _ = N ^ 8 * (E * N) * (E * N) * (w 2 * w 2 * E ^ 2 * P * N ^ 2) * E ^ 5 := by
            simp only [mul_pow, pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ N ^ 8 * (E * N) * (E * N) * (w 2 * w 2 * E ^ 2 * P * N ^ 2) * 1 :=
            mul_le_mul_right (pow_le_one' hE 5) _
        _ = _ := mul_one _
  have morphism_evaluation_at_points : w (pairwise_wronskian D b 2 3) * P * N ^ 11 ≤
      max (w (pairwise_wronskian D b 0 1) * P * N ^ 11) (w 2 * w 2 * E ^ 2 * P ^ 2 * N ^ 13) := by
    refine (mul_le_mul_left (mul_le_mul_left hz _) _).trans (le_of_eq ?_)
    rw [max_mul_distributes_derivation_valuation_bounds_4_3, max_mul_distributes_derivation_valuation_bounds_4_3]
    congr 1
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hdist : ∀ x y z : Γ, max (max x y) z = max (max x z) (max y z) := fun x y z =>
    le_antisymm
      (max_le (max_le (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_right (le_max_left _ _)))
        (le_max_of_le_left (le_max_right _ _)))
      (max_le (max_le (le_max_of_le_left (le_max_left _ _)) (le_max_right _ _))
        (max_le (le_max_of_le_left (le_max_right _ _)) (le_max_right _ _)))
  rw [hdist, hA, hB, max_self]
  apply le_antisymm
  · exact max_le (le_max_of_le_left (le_max_left _ _)) (le_max_right _ _)
  · exact max_le (max_le (le_max_left _ _) morphism_evaluation_at_points) (le_max_right _ _)

theorem valuation_add_le_derivation_valuation_bounds_4 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {Z : Γ}
    (hx : w x ≤ Z) (hy : w y ≤ Z) : w (x + y) ≤ Z :=
  (Valuation.map_add w x y).trans (max_le hx hy)

theorem valuation_quadratic_bound_derivation_valuation_bounds_4 {F : Type} [Field F] (w : Valuation F Γ) {x c : F} {B : Γ}
    (hc : w c ≤ B) (he : w (x * (x + 2 * c)) ≤ w 4 * B ^ 2) : w x ≤ w 2 * B := by
  by_contra h
  rw [not_le] at h
  have c_lt_two_pow : w (2 * c) < w x := by
    rw [map_mul]; exact lt_of_le_of_lt (mul_le_mul' le_rfl hc) h
  have hy : w (x + 2 * c) = w x := Valuation.map_add_eq_of_lt_left w c_lt_two_pow
  have h4 : w (4 : F) = w 2 ^ 2 := by rw [← map_pow]; norm_num
  rw [map_mul, hy, h4, ← mul_pow, ← sq] at he
  exact absurd he (not_le.mpr (pow_lt_pow_left₀ h zero_le (by norm_num)))

theorem div_pow_inequality {A N Y : Γ} (n : ℕ) (hA : A ≠ 0) (h : N ≤ Y * A ^ n) :
    A * (N / A ^ (n + 1)) ≤ Y := by
  have hp : (0 : Γ) < A ^ (n + 1) := pow_pos (zero_lt_iff.mpr hA) _
  rw [← mul_div_assoc, div_le_iff₀ hp, pow_succ, mul_comm A N, ← mul_assoc]
  exact mul_le_mul' h le_rfl

theorem le_of_mul_le_mul_left_gamma {x y c : Γ} (hc : c ≠ 0) (h : c * x ≤ c * y) : x ≤ y := by
  have := mul_le_mul' (le_refl c⁻¹) h
  rwa [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hc, one_mul, one_mul] at this

theorem valuation_first_two_lt_max {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (corollary_Q : b 0 ≠ 0) (h : term_qmmesj w b < 1) : w (b 0) < norm_sup w b ∧ w (b 1) < norm_sup w b := by
  have hle : ∀ i, w (b i) ≤ norm_sup w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have hn : norm_sup w b ≠ 0 := nonzero_when_first_nonzero w b corollary_Q
  constructor
  · refine lt_of_le_of_ne (hle 0) fun e => ?_
    have : term_qmmesj w b = 1 := by
      unfold term_qmmesj; rw [max_eq_left ((hle 1).trans e.symm.le), e, div_self hn]
    exact lt_irrefl _ (this ▸ h)
  · refine lt_of_le_of_ne (hle 1) fun e => ?_
    have : term_qmmesj w b = 1 := by
      unfold term_qmmesj; rw [max_eq_right ((hle 0).trans e.symm.le), e, div_self hn]
    exact lt_irrefl _ (this ▸ h)

theorem derivation_term_valuation_bound_derivation_valuation_bounds_4 (hR : uniform_shift_bound_section_bundle_quotient) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (b : Fin 4 → F) (h2 : w 2 < 1) (hap : approximation_sequence 2 w δ) (hs : sub_equiv_inductive D b)
    (hpn : def_valuation_family_main_theorem_6 D w b < term_qmmesj w b * pair_sup D w b) (hmn : extended_model D w δ b 2 ≤ w 2 * term_qmmesj w b * pair_sup D w b)
    (hnb : term_ajacic w b ≤ w 4 * term_qmmesj w b ^ 8) (hb2 : w (b 2) = norm_sup w b) (h_growth_bound_5 : w (b 3) = norm_sup w b) :
    w (scaled_cross_difference D δ b 3) ≤ w 2 * term_qmmesj w b * pair_sup D w b * norm_sup w b ^ 3 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hA : norm_sup w b ≠ 0 := nonzero_when_first_nonzero w b (hs.ne 0)
  have hp : ∀ n : ℕ, (0 : Γ) < norm_sup w b ^ n := fun n => pow_pos (zero_lt_iff.mpr hA) n
  have hle : ∀ i, w (b i) ≤ norm_sup w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have kron_delta_eq_one := le_one_valuation_equivalence_properties w b
  have h_pow_le_pow_6 : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff w).mpr two_ne_zero
  have hbe : w (diff_eighth_powers b) ≤ w 4 * norm_sup w b ^ 8 := by
    have h := hnb
    unfold term_ajacic at h
    refine ((div_le_iff₀ (hp 8)).mp h).trans (mul_le_mul' ?_ le_rfl)
    exact mul_le_of_le_one_right' (pow_le_one' kron_delta_eq_one 8)
  have intertwining_structured_decomposition_partition_3 : w (pairwise_wronskian D b 0 1) ≤ term_qmmesj w b * pair_sup D w b * norm_sup w b ^ 2 := by
    have h := hpn.le
    unfold def_valuation_family_main_theorem_6 at h
    exact (div_le_iff₀ (hp 2)).mp h
  have exponential_inverse_for_level_two : w (scaled_cross_difference D δ b 2) ≤ w 2 * term_qmmesj w b * pair_sup D w b * norm_sup w b ^ 3 := by
    have h := hmn
    unfold extended_model at h
    exact (div_le_iff₀ (hp 3)).mp h
  have hD : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
    have h := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
    norm_num at h
    linear_combination h / 8
  have fiber_product_construction : b 2 ^ 7 * scaled_cross_difference D δ b 3 = b 3 ^ 7 * scaled_cross_difference D δ b 2 -
      4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) - b 2 ^ 7 * δ (b 2)) *
        pairwise_wronskian D b 0 1 := by
    simp only [scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three, pairwise_wronskian, Fin.succAbove, Matrix.of_apply,
      Function.comp_apply]
    simp
    linear_combination (4 * (δ (b 0) * D (b 1) - δ (b 1) * D (b 0))) * hs.eq +
      (4 * (b 0 * δ (b 1) - b 1 * δ (b 0))) * hD
  have hI := (hR K F w δ h2 hap).1 b hs.eq
  have hB : ∀ i, w (b i ^ 4) ≤ norm_sup w b ^ 4 := fun i => by
    rw [map_pow]; exact pow_le_pow_left' (hle i) 4
  have h_val_bound_2 : w 4 * norm_sup w b ^ 8 = w 4 * (norm_sup w b ^ 4) ^ 2 := by rw [← pow_mul]
  have e1 : w (b 0 ^ 4 - b 1 ^ 4) ≤ w 2 * norm_sup w b ^ 4 := by
    refine valuation_quadratic_bound_derivation_valuation_bounds_4 w (hB 1) ?_
    have e : (b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 1 ^ 4 + 2 * b 1 ^ 4) = diff_eighth_powers b := by
      unfold diff_eighth_powers; ring
    rw [e, ← h_val_bound_2]; exact hbe
  have e2 : w (b 3 ^ 4 - b 2 ^ 4) ≤ w 2 * norm_sup w b ^ 4 := by
    refine valuation_quadratic_bound_derivation_valuation_bounds_4 w (hB 2) ?_
    have e : (b 3 ^ 4 - b 2 ^ 4) * (b 3 ^ 4 - b 2 ^ 4 + 2 * b 2 ^ 4) = -diff_eighth_powers b := by
      unfold diff_eighth_powers; linear_combination hs.eq
    rw [e, Valuation.map_neg, ← h_val_bound_2]; exact hbe
  have h_matroid_closure : w (b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ≤ w 2 * norm_sup w b ^ 4 := by
    have e : b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4 =
        (b 0 ^ 4 - b 1 ^ 4) + (b 3 ^ 4 - b 2 ^ 4) := by ring
    rw [e]; exact valuation_add_le_derivation_valuation_bounds_4 w e1 e2
  have hsq : w ((b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ^ 2 / 2) ≤ w 2 * norm_sup w b ^ 8 := by
    rw [map_div₀, map_pow, div_le_iff₀ (zero_lt_iff.mpr h_pow_le_pow_6)]
    calc _ ≤ (w 2 * norm_sup w b ^ 4) ^ 2 := pow_le_pow_left' h_matroid_closure 2
      _ = w 2 * norm_sup w b ^ 8 * w 2 := by
        simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
  have h_complexity_bound : w (4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) -
      b 2 ^ 7 * δ (b 2))) ≤ w 2 * norm_sup w b ^ 8 := by
    rw [← add_sub_cancel_right (4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) -
      b 1 ^ 7 * δ (b 1) - b 2 ^ 7 * δ (b 2))) ((b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ^ 2 / 2)]
    exact (Valuation.map_sub w _ _).trans (max_le hI hsq)
  have h_pow_norm : w (b 2 ^ 7) = norm_sup w b ^ 7 := by rw [map_pow, hb2]
  apply le_of_mul_le_mul_left_gamma (pow_ne_zero 7 hA)
  rw [← h_pow_norm, ← map_mul, fiber_product_construction]
  refine (Valuation.map_sub w _ _).trans (max_le ?_ ?_)
  · rw [map_mul, map_pow, h_growth_bound_5, h_pow_norm]
    exact mul_le_mul' le_rfl exponential_inverse_for_level_two
  · rw [map_mul, h_pow_norm]
    calc _ ≤ w 2 * norm_sup w b ^ 8 * (term_qmmesj w b * pair_sup D w b * norm_sup w b ^ 2) := mul_le_mul' h_complexity_bound intertwining_structured_decomposition_partition_3
      _ = _ := by simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]

theorem derivation_shifted_valuation_bound (hR : uniform_shift_bound_section_bundle_quotient) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (h2 : w 2 < 1) (hap : approximation_sequence 2 w δ) (specialized_chart_implication : ∀ g, valuation_int_part (w g) = 0) (hs : sub_equiv_inductive D b)
    (hem : term_qmmesj w b < 1) (hpn : def_valuation_family_main_theorem_6 D w b < term_qmmesj w b * pair_sup D w b)
    (hmn : extended_model D w δ b 2 ≤ w 2 * term_qmmesj w b * pair_sup D w b) (hjm : def_valuation_family_main_theorem_8 D w δ b ≤ pair_sup D w b)
    (hnn : cross_pair_norm D w b ≤ w 2 * term_qmmesj w b ^ 2 * pair_sup D w b) (hnb : term_ajacic w b ≤ w 4 * term_qmmesj w b ^ 8)
    (hb2 : w (b 2) = norm_sup w b) (h_growth_bound_5 : w (b 3) = norm_sup w b) (h_intro_hypothesis : le_bound_one_quarter D w δ b)
    (k : Fin 4) (hk : k = 2 ∨ k = 3) (c : Fin 3) (hc : w (four_permutations k b (Fin.castSucc c)) = norm_sup w b) :
    norm_sup w b * w (transformed_tuple_def D δ (four_permutations k b) c) ≤
      max (cross_pair_norm D w b * pair_sup D w b) (w 4 * (term_qmmesj w b * pair_sup D w b) ^ 2) := by
  have hA : norm_sup w b ≠ 0 := nonzero_when_first_nonzero w b (hs.ne 0)
  have hp : ∀ n : ℕ, (0 : Γ) < norm_sup w b ^ n := fun n => pow_pos (zero_lt_iff.mpr hA) n
  have hle : ∀ i, w (b i) ≤ norm_sup w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have h4 : w (4 : F) = w 2 ^ 2 := by rw [← map_pow]; norm_num
  have m_ge_three := derivation_term_valuation_bound_derivation_valuation_bounds_4 hR D w δ b h2 hap hs hpn hmn hnb hb2 h_growth_bound_5
  have exponential_inverse_for_level_two : w (scaled_cross_difference D δ b 2) ≤ w 2 * term_qmmesj w b * pair_sup D w b * norm_sup w b ^ 3 := by
    have h := hmn
    unfold extended_model at h
    exact (div_le_iff₀ (hp 3)).mp h
  have hpe : ∀ i j, w (pairwise_wronskian D b i j) ≤ pair_sup D w b * norm_sup w b ^ 2 := fun i j => by
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2))
      (Finset.mem_univ (i, j))
    refine h.trans (le_of_eq ?_)
    unfold pair_sup
    exact (div_mul_cancel₀ _ (pow_ne_zero 2 hA)).symm
  have linear_comb_bound : w (pairwise_wronskian D b 0 1) ≤ cross_pair_norm D w b * norm_sup w b ^ 2 := by
    unfold cross_pair_norm
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hA)]
    exact le_max_left _ _
  have h_linear_comb_weight : w (pairwise_wronskian D b 1 0) ≤ cross_pair_norm D w b * norm_sup w b ^ 2 := by
    have e : pairwise_wronskian D b 1 0 = -pairwise_wronskian D b 0 1 := by unfold pairwise_wronskian; ring
    rw [e, Valuation.map_neg]; exact linear_comb_bound
  have analytic_approx : ∀ x : F, w x ≤ w 2 * term_qmmesj w b * pair_sup D w b * norm_sup w b ^ 3 →
      w (x ^ 2) ≤ max (cross_pair_norm D w b * pair_sup D w b) (w 4 * (term_qmmesj w b * pair_sup D w b) ^ 2) * norm_sup w b ^ 6 := by
    intro x hx
    rw [map_pow]
    calc w x ^ 2 ≤ (w 2 * term_qmmesj w b * pair_sup D w b * norm_sup w b ^ 3) ^ 2 := pow_le_pow_left' hx 2
      _ = w 4 * (term_qmmesj w b * pair_sup D w b) ^ 2 * norm_sup w b ^ 6 := by
        rw [h4]; simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
      _ ≤ _ := mul_le_mul' (le_max_right _ _) le_rfl
  have iterated_tower_bounds_2 : ∀ u v p q : F, w u ≤ norm_sup w b → w v ≤ norm_sup w b → w p ≤ pair_sup D w b * norm_sup w b ^ 2 →
      w q ≤ cross_pair_norm D w b * norm_sup w b ^ 2 → w (u * v * p * q) ≤
        max (cross_pair_norm D w b * pair_sup D w b) (w 4 * (term_qmmesj w b * pair_sup D w b) ^ 2) * norm_sup w b ^ 6 := by
    intro u v p q hu boolean_component_weight hp' hq
    rw [map_mul, map_mul, map_mul]
    calc _ ≤ norm_sup w b * norm_sup w b * (pair_sup D w b * norm_sup w b ^ 2) * (cross_pair_norm D w b * norm_sup w b ^ 2) :=
          mul_le_mul' (mul_le_mul' (mul_le_mul' hu boolean_component_weight) hp') hq
      _ = cross_pair_norm D w b * pair_sup D w b * norm_sup w b ^ 6 := by
        simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
      _ ≤ _ := mul_le_mul' (le_max_left _ _) le_rfl
  have implies_chain_step : ∀ s u p : F, w s ≤ norm_sup w b ^ 8 → w u ≤ norm_sup w b → w p ≤ pair_sup D w b * norm_sup w b ^ 2 →
      w (s * u * p) ≤ pair_sup D w b * norm_sup w b ^ 11 := by
    intro s u p hs' hu hp'
    rw [map_mul, map_mul]
    calc _ ≤ norm_sup w b ^ 8 * norm_sup w b * (pair_sup D w b * norm_sup w b ^ 2) :=
          mul_le_mul' (mul_le_mul' hs' hu) hp'
      _ = _ := by simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
  have entropy_lower_bound : ∀ i, w (b i ^ 8) ≤ norm_sup w b ^ 8 := fun i => by
    rw [map_pow]; exact pow_le_pow_left' (hle i) 8
  have h_d8_ge_one : ∀ i j, w (b i ^ 8 - b j ^ 8) ≤ norm_sup w b ^ 8 := fun i j =>
    (Valuation.map_sub w _ _).trans (max_le (entropy_lower_bound i) (entropy_lower_bound j))
  have hB : ∀ (x q t : F) (i : Fin 4), w (b i) = norm_sup w b → w (x ^ 2) ≤
      max (cross_pair_norm D w b * pair_sup D w b) (w 4 * (term_qmmesj w b * pair_sup D w b) ^ 2) * norm_sup w b ^ 6 →
      w q ≤ cross_pair_norm D w b * norm_sup w b ^ 2 → w t ≤ pair_sup D w b * norm_sup w b ^ 11 →
      w (b i ^ 7 * x ^ 2 + q * t) ≤
        max (cross_pair_norm D w b * pair_sup D w b) (w 4 * (term_qmmesj w b * pair_sup D w b) ^ 2) * norm_sup w b ^ 13 := by
    intro x q t i hi hx hq ht
    refine valuation_add_le_derivation_valuation_bounds_4 w ?_ ?_
    · rw [map_mul, map_pow, hi]
      calc _ ≤ norm_sup w b ^ 7 * (max (cross_pair_norm D w b * pair_sup D w b) (w 4 * (term_qmmesj w b * pair_sup D w b) ^ 2) *
            norm_sup w b ^ 6) := mul_le_mul' le_rfl hx
        _ = _ := by simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
    · rw [map_mul]
      calc _ ≤ cross_pair_norm D w b * norm_sup w b ^ 2 * (pair_sup D w b * norm_sup w b ^ 11) := mul_le_mul' hq ht
        _ = cross_pair_norm D w b * pair_sup D w b * norm_sup w b ^ 13 := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
        _ ≤ _ := mul_le_mul' (le_max_left _ _) le_rfl
  obtain ⟨relative_measure_of_cell_submodule, l1⟩ := valuation_first_two_lt_max w b (hs.ne 0) hem
  have hc3 : c = 0 ∨ c = 1 ∨ c = 2 := (by decide : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2) c
  rcases hk with rfl | rfl <;> rcases hc3 with rfl | rfl | rfl
  · have e : transformed_tuple_def D δ (four_permutations 2 b) 0 =
        (scaled_cross_difference D δ b 2 ^ 2 + b 3 * b 0 * pairwise_wronskian D b 3 1 * pairwise_wronskian D b 0 1) / b 2 ^ 7 := by
      simp only [transformed_tuple_def, four_permutations, swap_last_two, def_valuation_family_main_theorem_4, scaled_cross_difference, three_by_three_determinant_minor, pairwise_wronskian, Matrix.det_fin_three,
        Fin.succAbove, Matrix.of_apply, Function.comp_apply]
      simp
      ring
    rw [e, map_div₀, map_pow, hb2]
    exact div_pow_inequality 6 hA (valuation_add_le_derivation_valuation_bounds_4 w (analytic_approx _ exponential_inverse_for_level_two)
      (iterated_tower_bounds_2 _ _ _ _ (hle 3) (hle 0) (hpe 3 1) linear_comb_bound))
  · have e : transformed_tuple_def D δ (four_permutations 2 b) 1 =
        (b 2 ^ 7 * scaled_cross_difference D δ b 3 ^ 2 + pairwise_wronskian D b 0 1 * (b 3 ^ 8 * b 1 * pairwise_wronskian D b 2 0 +
          (b 2 ^ 8 - b 0 ^ 8) * b 2 * pairwise_wronskian D b 0 1)) / b 3 ^ 14 := by
      simp only [transformed_tuple_def, four_permutations, swap_last_two, def_valuation_family_main_theorem_5, diff_eighth_powers, scaled_cross_difference, three_by_three_determinant_minor, pairwise_wronskian, Matrix.det_fin_three,
        Fin.succAbove, Matrix.of_apply, Function.comp_apply]
      simp
      ring
    rw [e, map_div₀, map_pow, h_growth_bound_5]
    exact div_pow_inequality 13 hA (hB _ _ _ 2 hb2 (analytic_approx _ m_ge_three) linear_comb_bound
      (valuation_add_le_derivation_valuation_bounds_4 w (implies_chain_step _ _ _ (entropy_lower_bound 3) (hle 1) (hpe 2 0))
        (implies_chain_step _ _ _ (h_d8_ge_one 2 0) (hle 2) (hpe 0 1))))
  · exfalso
    have h := hc
    simp [four_permutations, swap_last_two] at h
    exact absurd h (ne_of_lt relative_measure_of_cell_submodule)
  · have e : transformed_tuple_def D δ (four_permutations 3 b) 0 =
        (scaled_cross_difference D δ b 3 ^ 2 + b 2 * b 1 * pairwise_wronskian D b 2 0 * pairwise_wronskian D b 1 0) / b 3 ^ 7 := by
      simp only [transformed_tuple_def, four_permutations, def_valuation_family_main_theorem_4, scaled_cross_difference, three_by_three_determinant_minor, pairwise_wronskian, Matrix.det_fin_three,
        Fin.succAbove, Matrix.of_apply, Function.comp_apply]
      simp
      ring
    rw [e, map_div₀, map_pow, h_growth_bound_5]
    exact div_pow_inequality 6 hA (valuation_add_le_derivation_valuation_bounds_4 w (analytic_approx _ m_ge_three)
      (iterated_tower_bounds_2 _ _ _ _ (hle 2) (hle 1) (hpe 2 0) h_linear_comb_weight))
  · have e : transformed_tuple_def D δ (four_permutations 3 b) 1 =
        (b 3 ^ 7 * scaled_cross_difference D δ b 2 ^ 2 + pairwise_wronskian D b 1 0 * (b 2 ^ 8 * b 0 * pairwise_wronskian D b 3 1 +
          (b 3 ^ 8 - b 1 ^ 8) * b 3 * pairwise_wronskian D b 1 0)) / b 2 ^ 14 := by
      simp only [transformed_tuple_def, four_permutations, def_valuation_family_main_theorem_5, diff_eighth_powers, scaled_cross_difference, three_by_three_determinant_minor, pairwise_wronskian, Matrix.det_fin_three,
        Fin.succAbove, Matrix.of_apply, Function.comp_apply]
      simp
      ring
    rw [e, map_div₀, map_pow, hb2]
    exact div_pow_inequality 13 hA (hB _ _ _ 3 h_growth_bound_5 (analytic_approx _ exponential_inverse_for_level_two) h_linear_comb_weight
      (valuation_add_le_derivation_valuation_bounds_4 w (implies_chain_step _ _ _ (entropy_lower_bound 2) (hle 0) (hpe 3 1))
        (implies_chain_step _ _ _ (h_d8_ge_one 3 1) (hle 3) (hpe 1 0))))
  · exfalso
    have h := hc
    simp [four_permutations] at h
    exact absurd h (ne_of_lt l1)

def swap_01_23_perm : Equiv.Perm (Fin 4) := ⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩

def reverse_0123_perm : Equiv.Perm (Fin 4) := ⟨![3, 2, 1, 0], ![3, 2, 1, 0], by decide, by decide⟩

theorem invariant_under_shift {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (k : Fin 4) : norm_sup w (four_permutations k b) = norm_sup w b := by
  fin_cases k
  · rfl
  · show norm_sup w (four_permutations 1 b) = norm_sup w b
    have e : four_permutations 1 b = fun i => b (swap_01_23_perm i) := by funext i; fin_cases i <;> rfl
    rw [e]; exact finset_sup_equiv_invariant swap_01_23_perm (fun i => w (b i))
  · show norm_sup w (swap_last_two b) = norm_sup w b
    exact invariant_under_valuation_equivalence_properties w b
  · show norm_sup w (four_permutations 3 b) = norm_sup w b
    have e : four_permutations 3 b = fun i => b (reverse_0123_perm i) := by funext i; fin_cases i <;> rfl
    rw [e]; exact finset_sup_equiv_invariant reverse_0123_perm (fun i => w (b i))

theorem index_zero_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) : transformed_tuple_def D δ b 0 = def_valuation_family_main_theorem_4 D δ b :=
  rfl

theorem index_one_eq_permuted {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) :
    transformed_tuple_def D δ b 1 = def_valuation_family_main_theorem_5 D δ ![b 0, b 2, b 1, b 3] :=
  rfl

theorem index_two_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) : transformed_tuple_def D δ b 2 = def_valuation_family_main_theorem_5 D δ b :=
  rfl

theorem fin_three_exhaustive_cases : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2 := by decide

theorem pow_eight_strict_mono {x y : Γ} (h : x < y) : x ^ 8 < y ^ 8 := by
  exact pow_lt_pow_left₀ h zero_le (by norm_num)

theorem valuation_factorization_under_sum_eight {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (hb : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    ∃ c : Fin 3, w (b (Fin.castSucc c)) = norm_sup w b ∧
      Le_one_valuation_le_one D w δ b = norm_sup w b * w (transformed_tuple_def D δ b c) := by
  have hle : ∀ i, w (b i) ≤ norm_sup w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  by_cases h0 : w (b 0) = norm_sup w b
  · exact ⟨0, h0, by rw [Le_one_valuation_le_one, if_pos h0]; rfl⟩
  by_cases h2 : w (b 2) = norm_sup w b
  · exact ⟨2, h2, by rw [Le_one_valuation_le_one, if_neg h0, if_pos h2]; rfl⟩
  refine ⟨1, ?_, by rw [Le_one_valuation_le_one, if_neg h0, if_neg h2]; rfl⟩
  show w (b 1) = norm_sup w b
  by_contra h1
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (b i))
  have relative_measure_of_cell_submodule := lt_of_le_of_ne (hle 0) h0
  have l1 := lt_of_le_of_ne (hle 1) h1
  have height_2_decomposition := lt_of_le_of_ne (hle 2) h2
  have h3 : w (b 3) = norm_sup w b := by
    fin_cases i
    · exact absurd hi.symm h0
    · exact absurd hi.symm h1
    · exact absurd hi.symm h2
    · exact hi.symm
  have e : b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8 - b 0 ^ 8 := by rw [← hb]; ring
  have hlt : ∀ j, w (b j) < norm_sup w b → w (b j ^ 8) < norm_sup w b ^ 8 := fun j hj => by
    rw [map_pow]; exact pow_eight_strict_mono hj
  have : w (b 3 ^ 8) < norm_sup w b ^ 8 := by
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (lt_of_le_of_lt
      (Valuation.map_add _ _ _) (max_lt (hlt 1 l1) (hlt 2 height_2_decomposition))) (hlt 0 relative_measure_of_cell_submodule))
  rw [map_pow, h3] at this
  exact lt_irrefl _ this

theorem valuation_equality_from_nonvanishing {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (b : Fin 4 → F) (i : Fin 4)
    (hb : ∀ j, b j ≠ 0) (h : S.w d (b i) = norm_sup (S.w d) b) : S.base_valuation (b i) = norm_sup S.base_valuation b := by
  have hA : valuation_int_part (norm_sup S.base_valuation b) = 0 := finset_sup_zero_valuation_equivalence_properties _ fun j _ => S.valuation_int_zero _
  have n1 : S.base_valuation (b i) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hb i)
  have norm_of_two_eq_half : norm_sup S.base_valuation b ≠ 0 := nonzero_when_first_nonzero S.base_valuation b (hb 0)
  refine eq_of_val_and_v_eq n1 norm_of_two_eq_half ?_ (by rw [S.valuation_int_zero, hA])
  rw [← S.size d, h]; exact (equiv_2 (derivation_w_equiv S d) b).2

theorem valuation_lt_max_under_ratio_bound {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (corollary_Q : b 0 ≠ 0) (h : term_qmmesj w b < 1) : w (b 0) < norm_sup w b ∧ w (b 1) < norm_sup w b := by
  have hle : ∀ i, w (b i) ≤ norm_sup w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have hn : norm_sup w b ≠ 0 := nonzero_when_first_nonzero w b corollary_Q
  constructor
  · refine lt_of_le_of_ne (hle 0) fun e => ?_
    have : term_qmmesj w b = 1 := by
      unfold term_qmmesj; rw [max_eq_left ((hle 1).trans e.symm.le), e, div_self hn]
    exact lt_irrefl _ (this ▸ h)
  · refine lt_of_le_of_ne (hle 1) fun e => ?_
    have : term_qmmesj w b = 1 := by
      unfold term_qmmesj; rw [max_eq_right ((hle 0).trans e.symm.le), e, div_self hn]
    exact lt_irrefl _ (this ▸ h)

theorem le_of_le_derivation_valuation_bounds_4 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h0x : valuation_int_part x = 0) (pderiv_ne_zero : valuation_int_part y = 0)
    (h : log_cubed_bound x ≤ log_cubed_bound y) : x ≤ y := by
  rcases lt_or_eq_of_le h with h | h
  · exact (gamma_lt_via_norm hy h).le
  · exact (eq_of_val_and_v_eq hx hy h (h0x.trans pderiv_ne_zero.symm)).le

theorem max_congruence_under_dominating {A B E C : Γ} (h : max A E = max B E) (hc : E ≤ C) :
    max A C = max B C :=
  calc max A C = max (max A E) C := by rw [max_assoc, max_eq_right hc]
    _ = max (max B E) C := by rw [h]
    _ = max B C := by rw [max_assoc, max_eq_right hc]

theorem sup_max_congruence (f : Fin 4 → Γ) {Y E : Γ} (h : ∀ k, max (f k) E = max Y E) :
    max (Finset.univ.sup f) E = max Y E := by
  apply le_antisymm
  · refine max_le (Finset.sup_le fun k _ => ?_) (le_max_right _ _)
    rw [← h k]; exact le_max_left _ _
  · rw [← h 0]; exact max_le_max (Finset.le_sup (Finset.mem_univ 0)) le_rfl

theorem sup_max_congruence_partial (f : Fin 4 → Γ) {Y E : Γ} (h : max (max (f 0) (f 1)) E = max Y E)
    (h2 : f 2 ≤ max Y E) (h3 : f 3 ≤ max Y E) : max (Finset.univ.sup f) E = max Y E := by
  apply le_antisymm
  · refine max_le (Finset.sup_le fun k _ => ?_) (le_max_right _ _)
    fin_cases k
    · rw [← h]; exact le_max_of_le_left (le_max_left _ _)
    · rw [← h]; exact le_max_of_le_left (le_max_right _ _)
    · exact h2
    · exact h3
  · rw [← h]
    exact max_le_max (max_le (Finset.le_sup (Finset.mem_univ 0))
      (Finset.le_sup (Finset.mem_univ 1))) le_rfl

theorem max_equality_main (hR : uniform_shift_bound_section_bundle_quotient) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir)
    (b : Fin 4 → F) (X : Γ) (quadratic_form_bound_by_rank : sub_equiv_inductive D b) (hX : valuation_int_part X = 0) (h_log_height_nonneg_3 : X ≠ 0)
    (h_weight_eq_7 : def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) b ≤ X ^ 2) (norm_nonneg_z : def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) b ≠ 0)
    (h_hecke_relation_exists : log_cubed_bound (def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) b) =
      log_cubed_bound ((S.w d 2 * (term_qmmesj (S.w d) b * pair_sup D (S.w d) b) ^ 2) ^ 2))
    (p_j_eq_two_false : (term_qmmesj S.base_valuation b = 1 ∧ def_valuation_family_main_theorem_9 D S.base_valuation (S.δ d) b) ∨
      (term_qmmesj S.base_valuation b < 1 ∧ def_valuation_family_main_theorem_6 D S.base_valuation b < term_qmmesj S.base_valuation b * pair_sup D S.base_valuation b ∧
        extended_model D S.base_valuation (S.δ d) b 2 ≤ term_qmmesj S.base_valuation b * pair_sup D S.base_valuation b)) :
    log_cubed_bound (max (sup_of_transformed_values D (S.w d) (S.δ d) b) (S.base_valuation 2 * X)) =
      log_cubed_bound (max (cross_pair_norm D (S.w d) b * pair_sup D (S.w d) b) (S.base_valuation 2 * X)) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨h_ap_nonneg, h_third_component_3⟩ := derivation_valuation_bound_eq_variant S d b quadratic_form_bound_by_rank h_hecke_relation_exists
  have stability_witness : ∀ k : Fin 4,
      four_permutations k b 0 ^ 8 + four_permutations k b 3 ^ 8 = four_permutations k b 1 ^ 8 + four_permutations k b 2 ^ 8 := by
    intro k; have e := quadratic_form_bound_by_rank.eq
    fin_cases k
    · exact e
    · show b 1 ^ 8 + b 2 ^ 8 = b 0 ^ 8 + b 3 ^ 8; exact e.symm
    · show b 2 ^ 8 + b 1 ^ 8 = b 3 ^ 8 + b 0 ^ 8; linear_combination (-1 : F) * e
    · show b 3 ^ 8 + b 0 ^ 8 = b 2 ^ 8 + b 1 ^ 8; linear_combination e
  have k_ne_m : ∀ k j, four_permutations k b j ≠ 0 := by
    intro k j
    fin_cases k <;> fin_cases j <;>
      first | exact quadratic_form_bound_by_rank.ne 0 | exact quadratic_form_bound_by_rank.ne 1 | exact quadratic_form_bound_by_rank.ne 2 | exact quadratic_form_bound_by_rank.ne 3
  choose c h_s_c_ne_zero hcf using fun k => valuation_factorization_under_sum_eight D (S.w d) (S.δ d) (four_permutations k b) (stability_witness k)
  have h_valuation_ne_zero : ∀ k, S.base_valuation (four_permutations k b (Fin.castSucc (c k))) = norm_sup S.base_valuation (four_permutations k b) := fun k =>
    valuation_equality_from_nonvanishing S d (four_permutations k b) _ (k_ne_m k) (h_s_c_ne_zero k)
  have sV : equiv_valuation_valuation_equivalence_properties (sup_of_transformed_values D (S.w d) (S.δ d) b) (Finset.univ.sup fun k =>
      norm_sup S.base_valuation (four_permutations k b) * S.base_valuation (transformed_tuple_def D (S.δ d) (four_permutations k b) (c k))) := by
    unfold sup_of_transformed_values
    refine equiv_valuation_valuation_equivalence_properties.sup_2 _ fun k _ => ?_
    rw [hcf k]
    exact (equiv_2 (derivation_w_equiv S d) _).mul (derivation_w_equiv S d _)
  have hp : pairwise_wronskian D b 0 1 ≠ 0 := quadratic_form_bound_by_rank.coprime_quadruple_derivative_nonzero 0 1 (by decide)
  have h_delta_two_ne_zero : S.base_valuation 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have bounded_approximation_holds_transfer_approximation := nonzero_when_first_nonzero_2 S.base_valuation b (quadratic_form_bound_by_rank.ne 0)
  have h_val_bound_31 := nonzero_under_conditions D S.base_valuation b (quadratic_form_bound_by_rank.ne 0) hp
  obtain ⟨pair_relation_def, r_nonneg⟩ : ∃ pair_relation_def, pair_relation_def = S.base_valuation 2 * (term_qmmesj S.base_valuation b * pair_sup D S.base_valuation b) ^ 2 := ⟨_, rfl⟩
  have h_pair_ne_zero : pair_relation_def ≠ 0 := r_nonneg ▸ mul_ne_zero h_delta_two_ne_zero (pow_ne_zero _ (mul_ne_zero bounded_approximation_holds_transfer_approximation h_val_bound_31))
  have hA : valuation_int_part (norm_sup S.base_valuation b) = 0 := finset_sup_zero_valuation_equivalence_properties _ fun i _ => S.valuation_int_zero _
  have val_int_zero_2 : valuation_int_part (pair_sup D S.base_valuation b) = 0 :=
    div_zero_valuation_equivalence_properties (finset_sup_zero_valuation_equivalence_properties _ fun i _ => S.valuation_int_zero _) (pow_zero_valuation_equivalence_properties hA 2)
  have h_valuation_zero_6 : valuation_int_part (term_qmmesj S.base_valuation b) = 0 := div_zero_valuation_equivalence_properties (max_zero_valuation_equivalence_properties (S.valuation_int_zero _) (S.valuation_int_zero _)) hA
  have valuation_zero_3 : valuation_int_part pair_relation_def = 0 := r_nonneg ▸ mul_zero_valuation_equivalence_properties (S.valuation_int_zero _)
    (pow_zero_valuation_equivalence_properties (mul_zero_valuation_equivalence_properties h_valuation_zero_6 val_int_zero_2) 2)
  have norm_at_infty : equiv_valuation_valuation_equivalence_properties (S.w d 2 * (term_qmmesj (S.w d) b * pair_sup D (S.w d) b) ^ 2) pair_relation_def := by
    rw [r_nonneg, derivation_w_two_eq S d]
    exact (equiv_valuation_valuation_equivalence_properties.Le_refl _).mul (((respects_equiv_3 (derivation_w_equiv S d) b).mul (equiv_3 D (derivation_w_equiv S d) b)).pow 2)
  have l1 : log_cubed_bound (pair_relation_def ^ 2) ≤ log_cubed_bound (X ^ 2) := by
    rw [← (norm_at_infty.pow 2).2, ← h_hecke_relation_exists]; exact valuation_monotone_valuation_equivalence_properties norm_nonneg_z h_weight_eq_7
  have height_2_decomposition : log_cubed_bound pair_relation_def ≤ log_cubed_bound X := by
    rw [sq, sq, first_component_multiplicative h_pair_ne_zero h_pair_ne_zero, first_component_multiplicative h_log_height_nonneg_3 h_log_height_nonneg_3] at l1; linarith
  have galois_root_ge_one : pair_relation_def ≤ X := le_of_le_derivation_valuation_bounds_4 h_pair_ne_zero h_log_height_nonneg_3 valuation_zero_3 hX height_2_decomposition
  have h_eval_ne_prob : S.base_valuation 4 * (term_qmmesj S.base_valuation b * pair_sup D S.base_valuation b) ^ 2 ≤ S.base_valuation 2 * X := by
    have bounded_rational_projection_from_linear_map : S.base_valuation 4 = S.base_valuation 2 * S.base_valuation 2 := by rw [← map_mul]; norm_num
    rw [bounded_rational_projection_from_linear_map, mul_assoc, ← r_nonneg]
    exact mul_le_mul' le_rfl galois_root_ge_one
  have hV : max (Finset.univ.sup fun k =>
      norm_sup S.base_valuation (four_permutations k b) * S.base_valuation (transformed_tuple_def D (S.δ d) (four_permutations k b) (c k)))
        (S.base_valuation 4 * (term_qmmesj S.base_valuation b * pair_sup D S.base_valuation b) ^ 2) =
      max (cross_pair_norm D S.base_valuation b * pair_sup D S.base_valuation b) (S.base_valuation 4 * (term_qmmesj S.base_valuation b * pair_sup D S.base_valuation b) ^ 2) := by
    rcases p_j_eq_two_false with ⟨kron_delta_eq_one, delta_bound_hypothesis⟩ | ⟨hem, hpn, hmn⟩
    ·
      have hr := delta_bound_hypothesis
      rw [def_valuation_family_main_theorem_9, if_neg (by rw [kron_delta_eq_one]; exact lt_irrefl 1)] at hr
      obtain ⟨kronecker_eq_one, hnb, hnn, -⟩ := hr
      obtain ⟨val_tuple, h_valuation_bound_12, -, hunit⟩ := derivation_valuation_tuple_bounds D S.base_valuation (S.δ d) b quadratic_form_bound_by_rank h_third_component_3
      have hu := hunit kron_delta_eq_one kronecker_eq_one hnb
      rw [kron_delta_eq_one, one_pow, mul_one] at val_tuple h_valuation_bound_12
      have hD := bound_alt hR D S.base_valuation (S.δ d) b S.small h_ap_nonneg S.valuation_int_zero quadratic_form_bound_by_rank (hu 2) (hu 3) h_third_component_3
      rw [kron_delta_eq_one, mul_one] at hD
      have hE := derivation_valuation_delta_bound hR D S.base_valuation (S.δ d) b S.small h_ap_nonneg S.valuation_int_zero quadratic_form_bound_by_rank hu h_third_component_3
      have hF := indices_1_3_bound D S.base_valuation (S.δ d) b quadratic_form_bound_by_rank hu hnn
      have hm : max (extended_model D S.base_valuation (S.δ d) b 0) (extended_model D S.base_valuation (S.δ d) b 2) ≤
          S.base_valuation 2 * pair_sup D S.base_valuation b := max_le hE hD
      have hjm : def_valuation_family_main_theorem_8 D S.base_valuation (S.δ d) b ≤ S.base_valuation 2 * pair_sup D S.base_valuation b := by
        unfold def_valuation_family_main_theorem_8
        refine Finset.sup_le fun k _ => ?_
        fin_cases k
        · exact hE
        · exact hF.1.trans hm
        · exact hD
        · exact hF.2.trans hm
      have hg : good_tuple_conditions_derivation_valuation_bounds_4 D S.base_valuation (S.δ d) b := ⟨quadratic_form_bound_by_rank, hu, h_valuation_bound_12, val_tuple, hjm⟩
      rw [kron_delta_eq_one, one_mul]
      refine sup_max_congruence _ fun k => ?_
      obtain ⟨hg', -, h_valuation, hnn'⟩ := and_quantities_preserved_under_shift D S.base_valuation (S.δ d) b hg k
      have hG := valuation_max_coincidence D S.base_valuation (S.δ d) (four_permutations k b) S.small hg'
      have hH := derivation_max_swap_invariance D S.base_valuation (S.δ d) (four_permutations k b) S.small hg'
      rw [h_valuation, hnn'] at hG hH
      rcases fin_three_exhaustive_cases (c k) with h | h | h <;> rw [h]
      · rw [index_zero_eq]; exact hG
      · rw [index_one_eq_permuted]; exact hH.2
      · rw [index_two_eq]; exact hH.1
    ·
      obtain ⟨val_tuple, h_valuation_bound_12, h23, -⟩ := derivation_valuation_tuple_bounds D S.base_valuation (S.δ d) b quadratic_form_bound_by_rank h_third_component_3
      obtain ⟨hb2, h_growth_bound_5⟩ := h23 hem
      have h_shift_two := bound_alt hR D S.base_valuation (S.δ d) b S.small h_ap_nonneg S.valuation_int_zero quadratic_form_bound_by_rank hb2 h_growth_bound_5 h_third_component_3
      have hjm := bounded_by_2 hR D S.base_valuation (S.δ d) b S.small h_ap_nonneg S.valuation_int_zero quadratic_form_bound_by_rank hem hpn hmn h_third_component_3
      have hK := max_valuation_equality_under_hypotheses hR D S.base_valuation (S.δ d) b S.small h_ap_nonneg S.valuation_int_zero quadratic_form_bound_by_rank hem hpn h_shift_two hjm
        val_tuple h_valuation_bound_12 hb2 h_growth_bound_5 h_third_component_3
      obtain ⟨relative_measure_of_cell_submodule, l1⟩ := valuation_lt_max_under_ratio_bound S.base_valuation b (quadratic_form_bound_by_rank.ne 0) hem
      have hc0 : c 0 = 2 := by
        have v := h_valuation_ne_zero 0
        rcases fin_three_exhaustive_cases (c 0) with h | h | h
        · rw [h] at v; exact absurd v (ne_of_lt relative_measure_of_cell_submodule)
        · rw [h] at v; exact absurd v (ne_of_lt l1)
        · exact h
      have hc1 : c 1 = 2 := by
        have v := h_valuation_ne_zero 1
        rw [invariant_under_shift] at v
        rcases fin_three_exhaustive_cases (c 1) with h | h | h
        · rw [h] at v; exact absurd v (ne_of_lt l1)
        · rw [h] at v; exact absurd v (ne_of_lt relative_measure_of_cell_submodule)
        · exact h
      have hL : ∀ k, k = 2 ∨ k = 3 →
          norm_sup S.base_valuation (four_permutations k b) * S.base_valuation (transformed_tuple_def D (S.δ d) (four_permutations k b) (c k)) ≤
            max (cross_pair_norm D S.base_valuation b * pair_sup D S.base_valuation b) (S.base_valuation 4 * (term_qmmesj S.base_valuation b * pair_sup D S.base_valuation b) ^ 2) := by
        intro k hk
        have v := h_valuation_ne_zero k
        rw [invariant_under_shift] at v ⊢
        exact derivation_shifted_valuation_bound hR D S.base_valuation (S.δ d) b S.small h_ap_nonneg S.valuation_int_zero quadratic_form_bound_by_rank hem hpn h_shift_two hjm val_tuple
          h_valuation_bound_12 hb2 h_growth_bound_5 h_third_component_3 k hk (c k) v
      refine sup_max_congruence_partial _ ?_ (hL 2 (Or.inl rfl)) (hL 3 (Or.inr rfl))
      show max (max (norm_sup S.base_valuation (four_permutations 0 b) * S.base_valuation (transformed_tuple_def D (S.δ d) (four_permutations 0 b) (c 0)))
        (norm_sup S.base_valuation (four_permutations 1 b) * S.base_valuation (transformed_tuple_def D (S.δ d) (four_permutations 1 b) (c 1)))) _ = _
      rw [hc0, hc1, index_two_eq, index_two_eq, invariant_under_shift,
        invariant_under_shift]
      exact hK
  rw [valuation_max_eq_of_equiv sV,
    valuation_max_eq_of_equiv ((equiv_4 D (derivation_w_equiv S d) b).mul (equiv_3 D (derivation_w_equiv S d) b)),
    max_congruence_under_dominating hV h_eval_ne_prob]

theorem inductive_hypothesis_max_valuation_equality_holds : inductive_hypothesis_max_valuation_equality := by
  intro K F _ _ _ _ _ D S a z X d q t0 hR hC hT hz hs hB h0 _ hd _ h_hecke_relation_exists
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_derivation_kernel : S.w d 2 < 1 := by rw [derivation_w_two_eq S d]; exact S.small
  have h_finrank_bound_2 := hC K F D (S.w d) (S.δ d) a (algebraMap K F z) h_derivation_kernel (S.ap d) hζ hs
  have valuation_subring_integral_2 := hT K F D S a z X hz hs
  have hx := ((h_finrank_bound_2 q).2 hd).1
  refine max_equality_main hR S d _ X (h_finrank_bound_2 q).1 hB.2.1 hB.1 ?_ ?_ h_hecke_relation_exists
    (derivation_valuation_dichotomy_derivation_valuation_bounds_4 hC S a z d q t0 hz hs h0 hd)
  · rw [← hx]; exact hB.2.2.2 d
  · rw [← hx]; exact (valuation_subring_integral_2.2 d).1

end derivation_valuation_bounds_2


theorem max_equality_with_root_neg_one (hR : uniform_shift_bound_section_bundle_quotient) (hC : Choice) (hT : choice_nonvanishing) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a)
    (hB : height_bounded_by S a (algebraMap K F z) X) (d : S.Dir)
    (h0 : ∃ q, def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q))
    (bilinear_sum_eq : ¬ ((∃ q, def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q) ∧
        le_bound_one_quarter D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q)) ↔
      (∃ q, def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q) ∧
        le_bound_one_quarter D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q)))) :
    log_cubed_bound (max (case_split_companion_value D (S.w d) (S.δ d) a (algebraMap K F z)) (S.base_valuation 2 * X)) =
      log_cubed_bound (max (case_split_companion_value D S.base_valuation S.δ0 a (algebraMap K F z)) (S.base_valuation 2 * X)) := by
  exact max_valuation_equality_from_inductive_hypothesis derivation_valuation_bounds_2.inductive_hypothesis_max_valuation_equality_holds hR hC hT S a z X hz hs hB d h0 bilinear_sum_eq

def fin4_permutation_table (q : Fin 3 × Bool) : Fin 4 → Fin 4 :=
  if q.1 = 0 then (if q.2 then ![2, 3, 0, 1] else ![0, 1, 2, 3])
  else if q.1 = 1 then (if q.2 then ![1, 3, 0, 2] else ![0, 2, 1, 3])
  else (if q.2 then ![2, 1, 0, 3] else ![0, 3, 2, 1])

def zeta_correction_factor {F : Type} [Field F] (ζ : F) (q : Fin 3 × Bool) (j : Fin 4) : F :=
  if q.1 = 2 ∧ (j = 1 ∨ j = 3) then ζ else 1

theorem transformed_entry_decomposition {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool)
    (j : Fin 4) : permuted_b a ζ q j = zeta_correction_factor ζ q j * a (fin4_permutation_table q j) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;> fin_cases j <;>
    simp [permuted_b, conditional_swap, flat_case_split, swap_last_two, zeta_correction_factor, fin4_permutation_table]

theorem perm_index_surjective : ∀ (q : Fin 3 × Bool) (i : Fin 4), ∃ j, fin4_permutation_table q j = i := by
  decide

theorem valuation_of_8th_root_neg_one {F : Type} [Field F] (w : Valuation F Γ) {ζ : F} (hζ : ζ ^ 8 = -1) :
    w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← w.map_pow, hζ, w.map_neg, w.map_one]
  rcases lt_trichotomy (w ζ) 1 with h1 | h1 | h1
  · exact absurd h (pow_lt_one₀ zero_le h1 (by norm_num)).ne
  · exact h1
  · exact absurd h (one_lt_pow₀ h1 (by norm_num)).ne'

theorem valuation_preserved_under_transform {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) {ζ : F}
    (hζ : ζ ^ 8 = -1) (q : Fin 3 × Bool) (j : Fin 4) :
    w (permuted_b a ζ q j) = w (a (fin4_permutation_table q j)) := by
  have hc : w (zeta_correction_factor ζ q j) = 1 := by
    unfold zeta_correction_factor; split_ifs
    · exact valuation_of_8th_root_neg_one w hζ
    · exact w.map_one
  rw [transformed_entry_decomposition, w.map_mul, hc, one_mul]

theorem norm_preserved_under_transform {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) {ζ : F}
    (hζ : ζ ^ 8 = -1) (q : Fin 3 × Bool) : norm_sup w (permuted_b a ζ q) = norm_sup w a := by
  unfold norm_sup
  apply le_antisymm
  · refine Finset.sup_le fun j _ => ?_
    rw [valuation_preserved_under_transform w a hζ]
    exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ _)
  · refine Finset.sup_le fun i _ => ?_
    obtain ⟨j, rfl⟩ := perm_index_surjective q i
    rw [← valuation_preserved_under_transform w a hζ]
    exact Finset.le_sup (f := fun j => w (permuted_b a ζ q j)) (Finset.mem_univ j)

theorem derivation_of_transformed_matrix {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a : Fin 4 → F) {ζ : F} (hD : D ζ = 0) (q : Fin 3 × Bool) (i j : Fin 4) :
    pairwise_wronskian D (permuted_b a ζ q) i j =
      zeta_correction_factor ζ q i * zeta_correction_factor ζ q j * pairwise_wronskian D a (fin4_permutation_table q i) (fin4_permutation_table q j) := by
  have hc : ∀ k, D (zeta_correction_factor ζ q k) = 0 := by
    intro k; unfold zeta_correction_factor; split_ifs
    · exact hD
    · exact D.map_one_eq_zero
  simp only [pairwise_wronskian, transformed_entry_decomposition, D.leibniz, hc, smul_eq_mul]
  ring

theorem derivation_valuation_preserved_under_transform {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) {ζ : F} (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : pair_sup D w (permuted_b a ζ q) = pair_sup D w a := by
  have h1 : ∀ k, w (zeta_correction_factor ζ q k) = 1 := by
    intro k; unfold zeta_correction_factor; split_ifs
    · exact valuation_of_8th_root_neg_one w hζ
    · exact w.map_one
  have boolean_component_weight : ∀ i j, w (pairwise_wronskian D (permuted_b a ζ q) i j) =
      w (pairwise_wronskian D a (fin4_permutation_table q i) (fin4_permutation_table q j)) := by
    intro i j
    rw [derivation_of_transformed_matrix D a hD, w.map_mul, w.map_mul, h1, h1, one_mul, one_mul]
  unfold pair_sup
  rw [norm_preserved_under_transform w a hζ]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun p _ => ?_
    rw [boolean_component_weight]
    exact Finset.le_sup (f := fun p : Fin 4 × Fin 4 => w (pairwise_wronskian D a p.1 p.2))
      (Finset.mem_univ (fin4_permutation_table q p.1, fin4_permutation_table q p.2))
  · refine Finset.sup_le fun p _ => ?_
    obtain ⟨i, hi⟩ := perm_index_surjective q p.1
    obtain ⟨j, hj⟩ := perm_index_surjective q p.2
    have : w (pairwise_wronskian D a p.1 p.2) = w (pairwise_wronskian D (permuted_b a ζ q) i j) := by rw [boolean_component_weight, hi, hj]
    rw [this]
    exact Finset.le_sup (f := fun p : Fin 4 × Fin 4 => w (pairwise_wronskian D (permuted_b a ζ q) p.1 p.2))
      (Finset.mem_univ (i, j))

theorem transformed_entry_nonzero {F : Type} [Field F] (a : Fin 4 → F) {ζ : F} (hζ : ζ ^ 8 = -1)
    (ha : ∀ i, a i ≠ 0) (q : Fin 3 × Bool) (j : Fin 4) : permuted_b a ζ q j ≠ 0 := by
  rw [transformed_entry_decomposition]
  refine mul_ne_zero ?_ (ha _)
  unfold zeta_correction_factor; split_ifs
  · rintro rfl; norm_num at hζ
  · exact one_ne_zero

theorem norm_positive_when_first_nonzero {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : b 0 ≠ 0) : 0 < norm_sup w b :=
  lt_of_lt_of_le (zero_lt_iff.mpr ((w.ne_zero_iff).mpr hb))
    (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0))

theorem bounded_by_one_valuation_equivalence_properties {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : b 0 ≠ 0) : term_qmmesj w b ≤ 1 := by
  unfold term_qmmesj
  rw [div_le_one₀ (norm_positive_when_first_nonzero w b hb)]
  exact max_le (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0))
    (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 1))

theorem nonzero_x {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : b 0 ≠ 0) : term_qmmesj w b ≠ 0 := by
  unfold term_qmmesj
  refine div_ne_zero ?_ (norm_positive_when_first_nonzero w b hb).ne'
  exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((w.ne_zero_iff).mpr hb)) (le_max_left _ _))

theorem nonzero_under_condition_valuation_equivalence_properties {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (hs : sub_equiv_inductive D a) : pair_sup D w a ≠ 0 := by
  unfold pair_sup
  refine div_ne_zero ?_ (pow_ne_zero 2 (norm_positive_when_first_nonzero w a (hs.ne 0)).ne')
  refine ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((w.ne_zero_iff).mpr
    (hs.coprime_quadruple_derivative_nonzero 0 1 (by decide)))) ?_)
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D a q.1 q.2)) (Finset.mem_univ (0, 1))

theorem equals_one_under_max_condition {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : b 0 ≠ 0) (hm : max (w (b 0)) (w (b 1)) = norm_sup w b)
    (hl : w (b 0) < norm_sup w b ∨ w (b 1) < norm_sup w b) : term_ajacic w b = 1 := by
  have hn := (norm_positive_when_first_nonzero w b hb).ne'
  unfold term_ajacic diff_eighth_powers
  rw [div_eq_one_iff_eq (pow_ne_zero 8 hn)]
  rcases hl with hl | hl
  · have h1 : w (b 1) = norm_sup w b := by
      rcases le_total (w (b 0)) (w (b 1)) with h | h
      · rwa [max_eq_right h] at hm
      · rw [max_eq_left h] at hm; exact absurd hm hl.ne
    rw [w.map_sub_eq_of_lt_right, w.map_pow, h1]
    rw [w.map_pow, w.map_pow, h1]
    exact pow_lt_pow_left₀ hl zero_le (by norm_num)
  · have h0 : w (b 0) = norm_sup w b := by
      rcases le_total (w (b 0)) (w (b 1)) with h | h
      · rw [max_eq_right h] at hm; exact absurd hm hl.ne
      · rwa [max_eq_left h] at hm
    rw [w.map_sub_eq_of_lt_left, w.map_pow, h0]
    rw [w.map_pow, w.map_pow, h0]
    exact pow_lt_pow_left₀ hl zero_le (by norm_num)

theorem negation_index_identity {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (i : Fin 3)
    (s : Bool) : swap_last_two (permuted_b a ζ (i, !s)) = permuted_b a ζ (i, s) := by
  funext j
  cases s <;> fin_cases j <;> simp [permuted_b, conditional_swap, swap_last_two]

theorem distinct_indices_share_permutation_image : ∀ q c : Fin 3 × Bool, q ≠ c → q ≠ (c.1, !c.2) →
    ∃ j j' : Fin 4, (j = 0 ∨ j = 1) ∧ (j' = 0 ∨ j' = 1) ∧
      fin4_permutation_table q j = fin4_permutation_table c j' := by
  decide

theorem valuation_one_eq_zero_valuation_equivalence_properties : log_cubed_bound (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, valuation_first_component]; rfl

theorem direction_index_uniqueness {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) {ζ : F} (hζ : ζ ^ 8 = -1) (hs : sub_equiv_inductive D a) (d : S.Dir)
    (c q : Fin 3 × Bool) (hc : term_qmmesj S.base_valuation (permuted_b a ζ c) < 1)
    (hq : def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a ζ q)) : q = c := by
  have hcd : term_qmmesj (S.w d) (permuted_b a ζ c) < 1 := small_valuation_transfer_between_valuations S d _ hc
  by_cases h : term_qmmesj (S.w d) (permuted_b a ζ q) < 1
  · exact unique_small_transformed_vector_index (S.w d) a ζ hζ hs q c h hcd
  exfalso
  unfold def_valuation_family_main_theorem_9 at hq
  rw [if_neg h] at hq
  obtain ⟨hx, hnb, -, -⟩ := hq
  by_cases e : q = (c.1, !c.2)
  · rw [e, negation_index_identity] at hx
    exact absurd hx hcd.ne
  by_cases e' : q = c
  · exact h (e' ▸ hcd)
  obtain ⟨j, j', hj0, hj'0, hj⟩ := distinct_indices_share_permutation_image q c e' e
  have corollary_Q : permuted_b a ζ q 0 ≠ 0 := transformed_entry_nonzero a hζ hs.ne q 0
  have hc0 : permuted_b a ζ c 0 ≠ 0 := transformed_entry_nonzero a hζ hs.ne c 0
  have kron_delta_eq_one : term_qmmesj (S.w d) (permuted_b a ζ q) = 1 :=
    le_antisymm (bounded_by_one_valuation_equivalence_properties _ _ corollary_Q) (not_lt.mp h)
  have hnd := (norm_positive_when_first_nonzero (S.w d) _ corollary_Q).ne'
  have hm : max (S.w d (permuted_b a ζ q 0)) (S.w d (permuted_b a ζ q 1)) = norm_sup (S.w d) (permuted_b a ζ q) :=
    (div_eq_one_iff_eq hnd).mp kron_delta_eq_one
  have h_j_bound_2 : S.base_valuation (permuted_b a ζ c j') < norm_sup S.base_valuation (permuted_b a ζ c) := by
    have hcc := hc
    unfold term_qmmesj at hcc
    rw [div_lt_one₀ (norm_positive_when_first_nonzero _ _ hc0)] at hcc
    rcases hj'0 with rfl | rfl
    · exact lt_of_le_of_lt (le_max_left _ _) hcc
    · exact lt_of_le_of_lt (le_max_right _ _) hcc
  obtain ⟨k, -, hk⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.base_valuation (a i))
  have hk' : norm_sup S.base_valuation a = S.base_valuation (a k) := hk
  rw [norm_preserved_under_transform S.base_valuation a hζ, hk'] at h_j_bound_2
  have e1 : log_cubed_bound (norm_sup (S.w d) a) = log_cubed_bound (norm_sup S.base_valuation a) := (equiv_2 (fun g => derivation_w_equiv S d g) a).2
  have hlt : log_cubed_bound (S.w d (permuted_b a ζ q j)) < log_cubed_bound (norm_sup (S.w d) (permuted_b a ζ q)) := by
    rw [S.size d, valuation_preserved_under_transform S.base_valuation a hζ q j, hj, ← valuation_preserved_under_transform S.base_valuation a hζ c j',
      norm_preserved_under_transform (S.w d) a hζ q, e1, hk']
    exact valuation_strict_mono_under_equal_image ((S.base_valuation.ne_zero_iff).mpr (transformed_entry_nonzero a hζ hs.ne c j')) (S.valuation_int_zero _)
      (S.valuation_int_zero _) h_j_bound_2
  have hlt' : S.w d (permuted_b a ζ q j) < norm_sup (S.w d) (permuted_b a ζ q) := gamma_lt_via_norm hnd hlt
  have h1 := equals_one_under_max_condition (S.w d) _ corollary_Q hm
    (by rcases hj0 with rfl | rfl; exacts [Or.inl hlt', Or.inr hlt'])
  exact absurd h1 hnb.ne

theorem no_vanishing_under_height_bound (hC : Choice) (hT : choice_nonvanishing) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (d : S.Dir)
    (q : Fin 3 × Bool) (hq : def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q))
    (ideal_restriction_norm_bound : (term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) * pair_sup D S.base_valuation a) ^ 4 ≤
      case_split_max_value D S.base_valuation S.δ0 a (algebraMap K F z)) :
    ¬ le_bound_one_quarter D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q) := by
  intro h_intro_hypothesis
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h_derivation_kernel : S.w d 2 < 1 := by rw [derivation_w_two_eq S d]; exact S.small
  have h_finrank_bound_2 := hC K F D (S.w d) (S.δ d) a (algebraMap K F z) h_derivation_kernel (S.ap d) hζ hs
  have x_divides_polynomial_minus_constant_term := ((h_finrank_bound_2 q).2 hq).1
  obtain ⟨-, h_poly_ideal⟩ := hT K F D S a z X hz hs
  obtain ⟨hxd, hlg, -⟩ := h_poly_ideal d
  have hw : ∀ g, equiv_valuation_valuation_equivalence_properties (S.w d g) (S.base_valuation g) := fun g => derivation_w_equiv S d g
  have corollary_Q := transformed_entry_nonzero a hζ hs.ne q 0
  have hR := ((hw 2).mul (((respects_equiv_3 hw (permuted_b a (algebraMap K F z) q)).mul
    (equiv_3 D hw (permuted_b a (algebraMap K F z) q))).pow 2)).pow 2
  rw [derivation_valuation_preserved_under_transform D S.base_valuation a hζ hD q] at hR
  have h2 : S.base_valuation 2 ≠ 0 := (S.base_valuation.ne_zero_iff).mpr two_ne_zero
  have hL : (term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) * pair_sup D S.base_valuation a) ^ 4 ≠ 0 :=
    pow_ne_zero 4 (mul_ne_zero (nonzero_x S.base_valuation _ corollary_Q) (nonzero_under_condition_valuation_equivalence_properties S.base_valuation a hs))
  have inverse_complexity_factor : (S.base_valuation 2 * (term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) * pair_sup D S.base_valuation a) ^ 2) ^ 2 =
      (S.base_valuation 2 * S.base_valuation 2) * (term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) * pair_sup D S.base_valuation a) ^ 4 := by
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have l1 : log_cubed_bound (case_split_max_value D S.base_valuation S.δ0 a (algebraMap K F z)) ≤
      log_cubed_bound ((S.base_valuation 2 * (term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) * pair_sup D S.base_valuation a) ^ 2) ^ 2) := by
    rw [← hlg, x_divides_polynomial_minus_constant_term, ← hR.2]
    exact valuation_monotone_valuation_equivalence_properties (by rw [← x_divides_polynomial_minus_constant_term]; exact hxd) h_intro_hypothesis
  have height_2_decomposition := valuation_monotone_valuation_equivalence_properties hL ideal_restriction_norm_bound
  rw [inverse_complexity_factor, first_component_multiplicative (mul_ne_zero h2 h2) hL, first_component_multiplicative h2 h2] at l1
  have height_2_forces_zero : log_cubed_bound (S.base_valuation 2) < 0 := by
    have := valuation_strict_mono_under_equal_image h2 (S.valuation_int_zero 2) (S.valuation_int_zero 1) (by rw [S.base_valuation.map_one]; exact S.small)
    rwa [S.base_valuation.map_one, valuation_one_eq_zero_valuation_equivalence_properties] at this
  linarith

theorem invariant_under_swap_12 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) : def_valuation_family_main_theorem_4 D δ ![c 0, c 2, c 1, c 3] = def_valuation_family_main_theorem_4 D δ c := by
  simp [def_valuation_family_main_theorem_4, scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three, pairwise_wronskian, Fin.succAbove]
  ring

theorem algebraic_identity_eighth_powers_valuation_equivalence_properties {F : Type} [Field F] (x0 x1 C0prime_lower_bound n0_cubed_le_n m1 max_val_second_pair H p_inverse_properties h_pp_nonneg_2 linear_relation h_pp_nonneg h_pp_eq_e2 : F)
    (h0 : x0 ≠ 0) (h1 : x1 ≠ 0) (h2 : C0prime_lower_bound ≠ 0) (h3 : n0_cubed_le_n ≠ 0)
    (r_nonneg : x0 ^ 7 * linear_relation = x1 ^ 7 * h_pp_nonneg + C0prime_lower_bound ^ 7 * h_pp_eq_e2)
    (h_q_plus_one_bound : x0 ^ 7 * n0_cubed_le_n * p_inverse_properties = x1 * C0prime_lower_bound ^ 7 * h_pp_eq_e2 - (x0 ^ 8 - x1 ^ 8) * h_pp_nonneg)
    (card_lower_bound : x0 ^ 7 * n0_cubed_le_n * h_pp_nonneg_2 = C0prime_lower_bound * x1 ^ 7 * h_pp_nonneg - (x0 ^ 8 - C0prime_lower_bound ^ 8) * h_pp_eq_e2)
    (hM : x1 ^ 7 * max_val_second_pair + C0prime_lower_bound ^ 7 * m1 = H * linear_relation) :
    (x0 ^ 7 * max_val_second_pair ^ 2 + h_pp_nonneg * (C0prime_lower_bound ^ 8 * n0_cubed_le_n * p_inverse_properties + (x0 ^ 8 - x1 ^ 8) * x0 * h_pp_nonneg)) / C0prime_lower_bound ^ 14 -
      (x0 ^ 7 * m1 ^ 2 + h_pp_eq_e2 * (x1 ^ 8 * n0_cubed_le_n * h_pp_nonneg_2 + (x0 ^ 8 - C0prime_lower_bound ^ 8) * x0 * h_pp_eq_e2)) / x1 ^ 14 =
      ((H ^ 2 - (x0 ^ 8 - x1 ^ 8) * (x0 ^ 8 - C0prime_lower_bound ^ 8)) * linear_relation * (C0prime_lower_bound ^ 7 * h_pp_eq_e2 - x1 ^ 7 * h_pp_nonneg) +
        2 * H * (max_val_second_pair * h_pp_nonneg * x1 ^ 14 - m1 * h_pp_eq_e2 * C0prime_lower_bound ^ 14)) / (x1 ^ 14 * C0prime_lower_bound ^ 14) := by
  have e1 : m1 = (H * linear_relation - x1 ^ 7 * max_val_second_pair) / C0prime_lower_bound ^ 7 := by
    field_simp
    linear_combination hM
  have h_linear_rel : linear_relation = (x1 ^ 7 * h_pp_nonneg + C0prime_lower_bound ^ 7 * h_pp_eq_e2) / x0 ^ 7 := by
    field_simp
    linear_combination r_nonneg
  have h_upper_unipotent_apply : p_inverse_properties = (x1 * C0prime_lower_bound ^ 7 * h_pp_eq_e2 - (x0 ^ 8 - x1 ^ 8) * h_pp_nonneg) / (x0 ^ 7 * n0_cubed_le_n) := by
    field_simp
    linear_combination h_q_plus_one_bound
  have h_linear_identity : h_pp_nonneg_2 = (C0prime_lower_bound * x1 ^ 7 * h_pp_nonneg - (x0 ^ 8 - C0prime_lower_bound ^ 8) * h_pp_eq_e2) / (x0 ^ 7 * n0_cubed_le_n) := by
    field_simp
    linear_combination card_lower_bound
  subst e1
  subst h_linear_rel
  subst h_upper_unipotent_apply
  subst h_linear_identity
  field_simp
  ring

theorem valuation_mul_le_mul_valuation_equivalence_properties {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {a b : Γ}
    (hx : w x ≤ a) (hy : w y ≤ b) : w (x * y) ≤ a * b := by
  rw [map_mul]
  exact mul_le_mul' hx hy

theorem valuation_pow_le_pow_valuation_equivalence_properties {F : Type} [Field F] (w : Valuation F Γ) {x : F} {a : Γ}
    (hx : w x ≤ a) (n : ℕ) : w (x ^ n) ≤ a ^ n := by
  rw [map_pow]
  exact pow_le_pow_left' hx n

theorem swap_difference_valuation_bound (hR : uniform_shift_bound_section_bundle_quotient) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : approximation_sequence 2 w δ) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (kernel_nonzero_3 : ∀ j, c j ≠ 0) (h0 : w (c 0) < norm_sup w c) (h1 : w (c 1) = norm_sup w c)
    (h2' : w (c 2) = norm_sup w c) :
    norm_sup w c * w (def_valuation_family_main_theorem_5 D δ c - def_valuation_family_main_theorem_5 D δ ![c 0, c 2, c 1, c 3]) ≤
      w 2 * max (pair_sup D w c) (def_valuation_family_main_theorem_8 D w δ c) ^ 2 := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hN : norm_sup w c ≠ 0 := by rw [← h1]; exact (map_ne_zero w).mpr (kernel_nonzero_3 1)
  have h_two_pow_bound : w 2 ≤ 1 := h2.le
  have hci : ∀ i, w (c i) ≤ norm_sup w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have h_c_sq_bound : ∀ i, w (c i ^ 4) ≤ norm_sup w c ^ 4 := fun i => valuation_pow_le_pow_valuation_equivalence_properties w (hci i) 4
  have intertwining_structured_decomposition_partition_3 : ∀ i j, w (pairwise_wronskian D c i j) ≤ max (pair_sup D w c) (def_valuation_family_main_theorem_8 D w δ c) * norm_sup w c ^ 2 := by
    intro i j
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D c q.1 q.2))
      (Finset.mem_univ (i, j))
    have e : pair_sup D w c * norm_sup w c ^ 2 =
        Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D c q.1 q.2) := by
      simp only [pair_sup]
      exact div_mul_cancel₀ _ (pow_ne_zero 2 hN)
    calc w (pairwise_wronskian D c i j) ≤ pair_sup D w c * norm_sup w c ^ 2 := by rw [e]; exact h
      _ ≤ _ := mul_le_mul' (le_max_left _ _) le_rfl
  have hmi : ∀ k, w (scaled_cross_difference D δ c k) ≤ max (pair_sup D w c) (def_valuation_family_main_theorem_8 D w δ c) * norm_sup w c ^ 3 := by
    intro k
    have h : extended_model D w δ c k ≤ def_valuation_family_main_theorem_8 D w δ c := Finset.le_sup (f := extended_model D w δ c) (Finset.mem_univ k)
    have e : extended_model D w δ c k * norm_sup w c ^ 3 = w (scaled_cross_difference D δ c k) := by
      simp only [extended_model]
      exact div_mul_cancel₀ _ (pow_ne_zero 3 hN)
    rw [← e]
    exact mul_le_mul' (h.trans (le_max_right _ _)) le_rfl
  have h_e_pow_le_poly : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2) := by
    have h := congrArg D heq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
    have z_sub_x_ne_zero : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ z_sub_x_ne_zero
    norm_num at h
    linear_combination h
  have r_nonneg : c 0 ^ 7 * pairwise_wronskian D c 0 3 = c 1 ^ 7 * pairwise_wronskian D c 1 3 + c 2 ^ 7 * pairwise_wronskian D c 2 3 := by
    simp only [pairwise_wronskian]
    linear_combination D (c 3) * heq - c 3 * h_e_pow_le_poly
  have h_q_plus_one_bound : c 0 ^ 7 * c 3 * pairwise_wronskian D c 0 1 =
      c 1 * c 2 ^ 7 * pairwise_wronskian D c 2 3 - (c 0 ^ 8 - c 1 ^ 8) * pairwise_wronskian D c 1 3 := by
    simp only [pairwise_wronskian]
    linear_combination (c 1 * D (c 3)) * heq - (c 1 * c 3) * h_e_pow_le_poly
  have card_lower_bound : c 0 ^ 7 * c 3 * pairwise_wronskian D c 0 2 =
      c 2 * c 1 ^ 7 * pairwise_wronskian D c 1 3 - (c 0 ^ 8 - c 2 ^ 8) * pairwise_wronskian D c 2 3 := by
    simp only [pairwise_wronskian]
    linear_combination (c 2 * D (c 3)) * heq - (c 2 * c 3) * h_e_pow_le_poly
  have hM : c 1 ^ 7 * scaled_cross_difference D δ c 2 + c 2 ^ 7 * scaled_cross_difference D δ c 1 =
      4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) *
        pairwise_wronskian D c 0 3 := by
    simp only [scaled_cross_difference, three_by_three_determinant_minor, pairwise_wronskian, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply]
    simp [Fin.succAbove, Fin.lt_def]
    linear_combination (4 * (D (c 0) * δ (c 3) - D (c 3) * δ (c 0))) * heq -
      (4 * (c 0 * δ (c 3) - c 3 * δ (c 0))) * h_e_pow_le_poly
  obtain ⟨H, hH⟩ : ∃ H : F, H =
      4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) :=
    ⟨_, rfl⟩
  rw [← hH] at hM
  have polynomial_evaluation_main_result := (hR K F w δ h2 hap).1 c heq
  rw [← hH] at polynomial_evaluation_main_result
  have key : def_valuation_family_main_theorem_5 D δ c - def_valuation_family_main_theorem_5 D δ ![c 0, c 2, c 1, c 3] =
      ((H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)) * pairwise_wronskian D c 0 3 *
          (c 2 ^ 7 * pairwise_wronskian D c 2 3 - c 1 ^ 7 * pairwise_wronskian D c 1 3) +
        2 * H * (scaled_cross_difference D δ c 2 * pairwise_wronskian D c 1 3 * c 1 ^ 14 - scaled_cross_difference D δ c 1 * pairwise_wronskian D c 2 3 * c 2 ^ 14)) /
        (c 1 ^ 14 * c 2 ^ 14) := by
    have e1 : def_valuation_family_main_theorem_5 D δ ![c 0, c 2, c 1, c 3] = (c 0 ^ 7 * scaled_cross_difference D δ c 1 ^ 2 + pairwise_wronskian D c 2 3 *
        (c 1 ^ 8 * c 3 * pairwise_wronskian D c 0 2 + (c 0 ^ 8 - c 2 ^ 8) * c 0 * pairwise_wronskian D c 2 3)) / c 1 ^ 14 := rfl
    have e2 : def_valuation_family_main_theorem_5 D δ c = (c 0 ^ 7 * scaled_cross_difference D δ c 2 ^ 2 + pairwise_wronskian D c 1 3 *
        (c 2 ^ 8 * c 3 * pairwise_wronskian D c 0 1 + (c 0 ^ 8 - c 1 ^ 8) * c 0 * pairwise_wronskian D c 1 3)) / c 2 ^ 14 := rfl
    rw [e1, e2]
    exact algebraic_identity_eighth_powers_valuation_equivalence_properties (c 0) (c 1) (c 2) (c 3) (scaled_cross_difference D δ c 1) (scaled_cross_difference D δ c 2) H (pairwise_wronskian D c 0 1)
      (pairwise_wronskian D c 0 2) (pairwise_wronskian D c 0 3) (pairwise_wronskian D c 1 3) (pairwise_wronskian D c 2 3) (kernel_nonzero_3 0) (kernel_nonzero_3 1) (kernel_nonzero_3 2) (kernel_nonzero_3 3)
      r_nonneg h_q_plus_one_bound card_lower_bound hM
  rw [key, map_div₀, map_mul, map_pow, map_pow, h1, h2']
  have hY : (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2 = (c 0 ^ 4 - c 1 ^ 4) *
      (c 0 ^ 4 - c 2 ^ 4) + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4 := by
    rw [div_eq_iff two_ne_zero]
    linear_combination (-1 : F) * heq
  rw [hY] at polynomial_evaluation_main_result
  have het : H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8) =
      (H + ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
        (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4)) ^ 2 -
      2 * (H + ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
        (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4)) *
        ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
          (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4) +
      2 * ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) * (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) *
          c 3 ^ 4 + ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
          (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4) * (c 3 ^ 4) ^ 2 -
        (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) *
          (c 1 ^ 4 * (c 0 ^ 4 - c 2 ^ 4) + c 2 ^ 4 * (c 0 ^ 4 - c 1 ^ 4)) -
        2 * (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) * c 1 ^ 4 * c 2 ^ 4) := by
    linear_combination (-(c 3 ^ 4) ^ 2) * heq
  generalize h_det_nonzero : norm_sup w c = N at *
  generalize h_poly_ideal : max (pair_sup D w c) (def_valuation_family_main_theorem_8 D w δ c) = T at *
  generalize h_divides : c 0 ^ 4 - c 1 ^ 4 = P at *
  generalize hq_exists : c 0 ^ 4 - c 2 ^ 4 = Q at *
  generalize h_log_height_bound_9 : c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4 = G at *
  have hP : w P ≤ N ^ 4 := h_divides ▸ w.map_sub_le (h_c_sq_bound 0) (h_c_sq_bound 1)
  have hQ : w Q ≤ N ^ 4 := hq_exists ▸ w.map_sub_le (h_c_sq_bound 0) (h_c_sq_bound 2)
  have hG : w G ≤ N ^ 4 :=
    h_log_height_bound_9 ▸ w.map_sub_le (w.map_sub_le (w.map_add_le (h_c_sq_bound 0) (h_c_sq_bound 3)) (h_c_sq_bound 1)) (h_c_sq_bound 2)
  have h_kappa_prop : w (P * Q + G * c 3 ^ 4) ≤ N ^ 8 :=
    w.map_add_le ((valuation_mul_le_mul_valuation_equivalence_properties w hP hQ).trans_eq (by rw [← pow_add]))
      ((valuation_mul_le_mul_valuation_equivalence_properties w hG (h_c_sq_bound 3)).trans_eq (by rw [← pow_add]))
  generalize h_diff_at_2 : P * Q + G * c 3 ^ 4 = Y at *
  have hr : w (H + Y) ≤ w 2 * N ^ 8 := polynomial_evaluation_main_result
  have h_second_component_9 : w H ≤ N ^ 8 := by
    have e : H = (H + Y) - Y := by ring
    rw [e]
    exact w.map_sub_le (hr.trans (mul_le_of_le_one_left' h_two_pow_bound)) h_kappa_prop
  have morphism_evaluation_at_points : w (P * Q * G * c 3 ^ 4 + Y * (c 3 ^ 4) ^ 2 - P * Q * (c 1 ^ 4 * Q + c 2 ^ 4 * P) -
      2 * P * Q * c 1 ^ 4 * c 2 ^ 4) ≤ N ^ 16 := by
    have a1 : w (P * Q * G * c 3 ^ 4) ≤ N ^ 16 :=
      (valuation_mul_le_mul_valuation_equivalence_properties w (valuation_mul_le_mul_valuation_equivalence_properties w (valuation_mul_le_mul_valuation_equivalence_properties w hP hQ) hG) (h_c_sq_bound 3)).trans_eq
        (by simp only [← pow_add])
    have a2 : w (Y * (c 3 ^ 4) ^ 2) ≤ N ^ 16 :=
      (valuation_mul_le_mul_valuation_equivalence_properties w h_kappa_prop (valuation_pow_le_pow_valuation_equivalence_properties w (h_c_sq_bound 3) 2)).trans_eq
        (by simp only [← pow_add, ← pow_mul])
    have a3 : w (P * Q * (c 1 ^ 4 * Q + c 2 ^ 4 * P)) ≤ N ^ 16 :=
      (valuation_mul_le_mul_valuation_equivalence_properties w (valuation_mul_le_mul_valuation_equivalence_properties w hP hQ)
        (w.map_add_le (valuation_mul_le_mul_valuation_equivalence_properties w (h_c_sq_bound 1) hQ) (valuation_mul_le_mul_valuation_equivalence_properties w (h_c_sq_bound 2) hP))).trans_eq
        (by simp only [← pow_add])
    have a_le_t_minus_invR_times_J_with_Q : w (2 * P * Q * c 1 ^ 4 * c 2 ^ 4) ≤ N ^ 16 :=
      (valuation_mul_le_mul_valuation_equivalence_properties w (valuation_mul_le_mul_valuation_equivalence_properties w (valuation_mul_le_mul_valuation_equivalence_properties w
        (valuation_mul_le_mul_valuation_equivalence_properties w h_two_pow_bound hP) hQ) (h_c_sq_bound 1)) (h_c_sq_bound 2)).trans_eq
        (by simp only [one_mul, ← pow_add])
    exact w.map_sub_le (w.map_sub_le (w.map_add_le a1 a2) a3) a_le_t_minus_invR_times_J_with_Q
  have h_disc_bound : w (H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)) ≤ w 2 * N ^ 16 := by
    rw [het]
    refine w.map_add_le (w.map_sub_le ?_ ?_) ?_
    · calc w ((H + Y) ^ 2) ≤ (w 2 * N ^ 8) ^ 2 := valuation_pow_le_pow_valuation_equivalence_properties w hr 2
        _ = w 2 * (w 2 * N ^ 16) := by rw [mul_pow, pow_two (w 2), ← pow_mul, mul_assoc]
        _ ≤ w 2 * N ^ 16 := mul_le_mul' le_rfl (mul_le_of_le_one_left' h_two_pow_bound)
    · calc w (2 * (H + Y) * Y) ≤ w 2 * (w 2 * N ^ 8) * N ^ 8 :=
            valuation_mul_le_mul_valuation_equivalence_properties w (valuation_mul_le_mul_valuation_equivalence_properties w le_rfl hr) h_kappa_prop
        _ = w 2 * (w 2 * N ^ 16) := by rw [mul_assoc, mul_assoc, ← pow_add]
        _ ≤ w 2 * N ^ 16 := mul_le_mul' le_rfl (mul_le_of_le_one_left' h_two_pow_bound)
    · exact valuation_mul_le_mul_valuation_equivalence_properties w le_rfl morphism_evaluation_at_points
  have hD : w ((H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)) * pairwise_wronskian D c 0 3 *
          (c 2 ^ 7 * pairwise_wronskian D c 2 3 - c 1 ^ 7 * pairwise_wronskian D c 1 3) +
        2 * H * (scaled_cross_difference D δ c 2 * pairwise_wronskian D c 1 3 * c 1 ^ 14 - scaled_cross_difference D δ c 1 * pairwise_wronskian D c 2 3 * c 2 ^ 14)) ≤
      w 2 * T ^ 2 * N ^ 27 := by
    refine w.map_add_le ?_ ?_
    · refine (valuation_mul_le_mul_valuation_equivalence_properties w (valuation_mul_le_mul_valuation_equivalence_properties w h_disc_bound (intertwining_structured_decomposition_partition_3 0 3))
        (w.map_sub_le (valuation_mul_le_mul_valuation_equivalence_properties w (valuation_pow_le_pow_valuation_equivalence_properties w (hci 2) 7) (intertwining_structured_decomposition_partition_3 2 3))
          (valuation_mul_le_mul_valuation_equivalence_properties w (valuation_pow_le_pow_valuation_equivalence_properties w (hci 1) 7) (intertwining_structured_decomposition_partition_3 1 3)))).trans_eq ?_
      rw [show (27 : ℕ) = 16 + 2 + 7 + 2 from rfl, pow_add, pow_add, pow_add, pow_two T]
      simp only [mul_assoc, mul_comm, mul_left_comm]
    · refine (valuation_mul_le_mul_valuation_equivalence_properties w (valuation_mul_le_mul_valuation_equivalence_properties w le_rfl h_second_component_9)
        (w.map_sub_le
          (valuation_mul_le_mul_valuation_equivalence_properties w (valuation_mul_le_mul_valuation_equivalence_properties w (hmi 2) (intertwining_structured_decomposition_partition_3 1 3))
            (valuation_pow_le_pow_valuation_equivalence_properties w (hci 1) 14))
          (valuation_mul_le_mul_valuation_equivalence_properties w (valuation_mul_le_mul_valuation_equivalence_properties w (hmi 1) (intertwining_structured_decomposition_partition_3 2 3))
            (valuation_pow_le_pow_valuation_equivalence_properties w (hci 2) 14)))).trans_eq ?_
      rw [show (27 : ℕ) = 8 + 3 + 2 + 14 from rfl, pow_add, pow_add, pow_add, pow_two T]
      simp only [mul_assoc, mul_comm, mul_left_comm]
  calc N * (w ((H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)) * pairwise_wronskian D c 0 3 *
          (c 2 ^ 7 * pairwise_wronskian D c 2 3 - c 1 ^ 7 * pairwise_wronskian D c 1 3) +
        2 * H * (scaled_cross_difference D δ c 2 * pairwise_wronskian D c 1 3 * c 1 ^ 14 - scaled_cross_difference D δ c 1 * pairwise_wronskian D c 2 3 * c 2 ^ 14)) /
        (N ^ 14 * N ^ 14)) ≤ N * (w 2 * T ^ 2 * N ^ 27 / (N ^ 14 * N ^ 14)) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul' le_rfl (mul_le_mul' hD le_rfl)
    _ = w 2 * T ^ 2 * (N ^ 27 * (N ^ 27)⁻¹) * (N * N⁻¹) := by
        rw [← pow_add, show 14 + 14 = 27 + 1 from rfl, pow_succ N 27, div_eq_mul_inv, mul_inv]
        simp only [mul_assoc, mul_comm, mul_left_comm]
    _ = w 2 * T ^ 2 := by
        rw [mul_inv_cancel₀ (pow_ne_zero _ hN), mul_inv_cancel₀ hN, mul_one, mul_one]

theorem valuation_max_achieved_by_c2 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (h0 : w (c 0) ≠ norm_sup w c)
    (h1 : w (c 1) ≠ norm_sup w c) : w (c 2) = norm_sup w c := by
  by_contra h2
  have hle : ∀ j, w (c j) ≤ norm_sup w c := fun j =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ j)
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty (fun i => w (c i))
  have hi' : norm_sup w c = w (c i) := hi
  have h3 : w (c 3) = norm_sup w c := by
    fin_cases i
    · exact absurd hi'.symm h0
    · exact absurd hi'.symm h1
    · exact absurd hi'.symm h2
    · exact hi'.symm
  have hlt : ∀ j, w (c j) ≠ norm_sup w c → w (c j) ^ 8 < norm_sup w c ^ 8 := fun j hj =>
    pow_lt_pow_left₀ (lt_of_le_of_ne (hle j) hj) zero_le (by norm_num)
  have hL : w (c 0 ^ 8 + c 3 ^ 8) = norm_sup w c ^ 8 := by
    rw [Valuation.map_add_eq_of_lt_right, map_pow, h3]
    rw [map_pow, map_pow, h3]
    exact hlt 0 h0
  have hR : w (c 1 ^ 8 + c 2 ^ 8) < norm_sup w c ^ 8 := by
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
    · rw [map_pow]; exact hlt 1 h1
    · rw [map_pow]; exact hlt 2 h2
  rw [heq] at hL
  exact absurd hL (ne_of_lt hR)

theorem expansion_valuation_equivalence_properties {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) :
    scaled_cross_difference D δ a 0 = 4 * (a 1 * D (a 2) * δ (a 3) - a 1 * δ (a 2) * D (a 3) - D (a 1) * a 2 * δ (a 3)
      + D (a 1) * δ (a 2) * a 3 + δ (a 1) * a 2 * D (a 3) - δ (a 1) * D (a 2) * a 3) := by
  simp only [scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three, Matrix.of_apply, Function.comp]
  simp [Fin.succAbove]

theorem delta_valuation_bounds {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : approximation_sequence 2 w δ) : δ 0 = 0 ∧ w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  have h0 : δ 0 = 0 := by
    have h := hap.mul 0 0
    simpa using h
  have h1 : w (δ 1) ≤ w 2 := by
    have h := hap.mul 1 1
    simpa using h
  have hm := hap.add 1 (-1)
  simp only [Nat.cast_ofNat, add_neg_cancel, h0, w.map_one, w.map_neg, max_self, mul_one] at hm
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  refine ⟨h0, h1, ?_⟩
  rw [e]
  exact w.map_sub_le (by rwa [w.map_neg]) h1

theorem zeta_minus_one_valuation_lt_one {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {ζ : F}
    (hζ : ζ ^ 8 = -1) : w (ζ - 1) < 1 := by
  have hw := valuation_of_8th_root_neg_one w hζ
  have sq : ∀ y : F, w (y ^ 2) < 1 → w y < 1 := by
    intro y hy
    rw [w.map_pow] at hy
    by_contra hc
    exact absurd hy (not_lt.mpr (one_le_pow₀ (not_lt.mp hc)))
  have w_lt_one_at_zeta : ∀ n : ℕ, w (2 * ζ ^ n) < 1 := by
    intro n
    rw [w.map_mul, w.map_pow, hw, one_pow, mul_one]
    exact h2
  have a_le_t_minus_invR_times_J_with_Q : w (ζ ^ 4 + 1) < 1 := by
    apply sq
    have : (ζ ^ 4 + 1) ^ 2 = 2 * ζ ^ 4 := by linear_combination hζ
    rw [this]
    exact w_lt_one_at_zeta 4
  have a2 : w (ζ ^ 2 + 1) < 1 := by
    apply sq
    have : (ζ ^ 2 + 1) ^ 2 = (ζ ^ 4 + 1) + 2 * ζ ^ 2 := by ring
    rw [this]
    exact w.map_add_lt a_le_t_minus_invR_times_J_with_Q (w_lt_one_at_zeta 2)
  have a1 : w (ζ + 1) < 1 := by
    apply sq
    have : (ζ + 1) ^ 2 = (ζ ^ 2 + 1) + 2 * ζ ^ 1 := by ring
    rw [this]
    exact w.map_add_lt a2 (w_lt_one_at_zeta 1)
  have : ζ - 1 = (ζ + 1) + -(2 * ζ ^ 0) := by ring
  rw [this]
  exact w.map_add_lt a1 (by rw [w.map_neg]; exact w_lt_one_at_zeta 0)

theorem four_zeta_delta_zeta_bound (hR : uniform_shift_bound_section_bundle_quotient) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : approximation_sequence 2 w δ) {ζ : F} (hζ : ζ ^ 8 = -1) : w (4 * ζ * δ ζ - ζ ^ 6) ≤ w 2 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hw := valuation_of_8th_root_neg_one w hζ
  have left_factor_ne_zero : (2 : F) ≠ 0 := two_ne_zero
  have exists_lift_with_decomposition : w 2 ≠ 0 := (w.ne_zero_iff).mpr left_factor_ne_zero
  have h_two_pow_bound : w 2 ≤ 1 := h2.le
  obtain ⟨-, -, hm1⟩ := delta_valuation_bounds w δ hap
  have hB := (hR K F w δ h2 hap).2 ζ (zeta_minus_one_valuation_lt_one w h2 hζ)
  have opaque_ten_hypothesis_implication_chain : ζ ^ 8 - 1 = -2 := by rw [hζ]; norm_num
  rw [opaque_ten_hypothesis_implication_chain] at hB
  have hmax : max (w (2 * (ζ ^ 2 - 1))) (max (w 4) (w (-2))) ≤ w 2 := by
    refine max_le ?_ (max_le ?_ ?_)
    · rw [w.map_mul]
      have : w (ζ ^ 2 - 1) ≤ 1 :=
        w.map_sub_le (by rw [w.map_pow, hw, one_pow]) (by rw [w.map_one])
      calc w 2 * w (ζ ^ 2 - 1) ≤ w 2 * 1 := mul_le_mul' le_rfl this
        _ = w 2 := mul_one _
    · have : (4 : F) = 2 * 2 := by norm_num
      rw [this, w.map_mul]
      calc w 2 * w 2 ≤ w 2 * 1 := mul_le_mul' le_rfl h_two_pow_bound
        _ = w 2 := mul_one _
    · rw [w.map_neg]
  have hA := le_trans hB hmax
  have hmul := hap.mul (-1) 2
  have hpr := hap.prime
  simp only [Nat.cast_ofNat] at hmul hpr
  rw [w.map_neg, w.map_one, one_mul] at hmul
  have hsum : w (δ (-2) + 2) ≤ w 2 * w 2 := by
    have e : δ (-2) + 2 = (δ (-1 * 2) - -1 * δ 2 - 2 * δ (-1)) - (δ 2 - 2) + 2 * δ (-1) := by
      rw [show (-1 : F) * 2 = -2 by norm_num]
      ring
    rw [e]
    refine w.map_add_le (w.map_sub_le hmul hpr) ?_
    rw [w.map_mul]
    exact mul_le_mul' le_rfl hm1
  have half_r_s_eq : w ((δ (-2) + 2) / 2) ≤ w 2 := by
    rw [w.map_div, div_le_iff₀ (zero_lt_iff.mpr exists_lift_with_decomposition)]
    exact hsum
  have key : w (4 * ζ ^ 7 * δ ζ + ζ ^ 4) ≤ w 2 := by
    have e : 4 * ζ ^ 7 * δ ζ + ζ ^ 4 =
        (δ (-2) + 2) / 2 - (δ (-2) / 2 - 4 * ζ ^ 7 * δ ζ - (ζ ^ 4 - 1)) := by
      rw [add_div, div_self left_factor_ne_zero]
      ring
    rw [e]
    exact w.map_sub_le half_r_s_eq hA
  have nonzero_weight_existence_main_implication_chains_2 : ζ ^ 6 * (4 * ζ * δ ζ - ζ ^ 6) = 4 * ζ ^ 7 * δ ζ + ζ ^ 4 := by
    linear_combination (-ζ ^ 4) * hζ
  rw [← nonzero_weight_existence_main_implication_chains_2, w.map_mul, w.map_pow, hw, one_pow, one_mul] at key
  exact key

theorem complex_expression_valuation_bound {F : Type} [Field F] (w : Valuation F Γ) (N Q : Γ) (h2 : w 2 < 1)
    (z t M c1 c2 h_pp_nonneg h_pp_eq_e2 w_val_3 h_elem e1 ratio_bilinear_derivation_difference : F) (hz : w z = 1) (ht : w (t - z ^ 6) ≤ w 2)
    (hc1 : w c1 ≤ N) (norm_inv_two_complex_le_one : w c2 ≤ N) (h13 : w h_pp_nonneg ≤ Q * N ^ 2) (h23 : w h_pp_eq_e2 ≤ Q * N ^ 2)
    (h21 : w w_val_3 ≤ Q * N ^ 2) (h32 : w h_elem ≤ Q * N ^ 2) (hM : w M ≤ Q * N ^ 3)
    (he1 : w e1 ≤ w 2 * N) (h_ratio_bound_3 : w ratio_bilinear_derivation_difference ≤ w 2 * N) :
    w ((4 * z * (ratio_bilinear_derivation_difference * w_val_3 + e1 * h_elem)) *
        (2 * (-(z ^ 2 * M) - t * (c2 * h_pp_nonneg)) + 4 * z * (ratio_bilinear_derivation_difference * w_val_3 + e1 * h_elem)) +
      2 * z ^ 2 * t * M * (c2 * h_pp_nonneg) + (t - z ^ 6) * (t - z ^ 6 + 2 * z ^ 6) * (c2 * h_pp_nonneg) ^ 2 -
      2 * z ^ 4 * c1 * c2 * h_pp_nonneg * h_pp_eq_e2) ≤ w 2 * (Q ^ 2 * N ^ 6) := by
  have h_two_pow_bound : w 2 ≤ 1 := h2.le
  have h4 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, w.map_mul]
    exact mul_le_one' h_two_pow_bound h_two_pow_bound
  have h_zeta_nonzero : w (z ^ 6) = 1 := by rw [w.map_pow, hz, one_pow]
  have h_div_le_self_2 : w t ≤ 1 := by
    have : t = (t - z ^ 6) + z ^ 6 := by ring
    rw [this]
    exact w.map_add_le (ht.trans h_two_pow_bound) h_zeta_nonzero.le
  have implies_euclidean_plane : w (t - z ^ 6 + 2 * z ^ 6) ≤ 1 :=
    w.map_add_le (ht.trans h_two_pow_bound) (by rw [w.map_mul, h_zeta_nonzero, mul_one]; exact h_two_pow_bound)
  have hP : w (c2 * h_pp_nonneg) ≤ Q * N ^ 3 := by
    rw [w.map_mul]
    calc w c2 * w h_pp_nonneg ≤ N * (Q * N ^ 2) := mul_le_mul' norm_inv_two_complex_le_one h13
      _ = Q * N ^ 3 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hR : w (4 * z * (ratio_bilinear_derivation_difference * w_val_3 + e1 * h_elem)) ≤ w 2 * (Q * N ^ 3) := by
    have hs : w (ratio_bilinear_derivation_difference * w_val_3 + e1 * h_elem) ≤ w 2 * (Q * N ^ 3) := by
      apply w.map_add_le
      · rw [w.map_mul]
        calc w ratio_bilinear_derivation_difference * w w_val_3 ≤ (w 2 * N) * (Q * N ^ 2) := mul_le_mul' h_ratio_bound_3 h21
          _ = w 2 * (Q * N ^ 3) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      · rw [w.map_mul]
        calc w e1 * w h_elem ≤ (w 2 * N) * (Q * N ^ 2) := mul_le_mul' he1 h32
          _ = w 2 * (Q * N ^ 3) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    rw [w.map_mul, w.map_mul, hz, mul_one]
    calc w 4 * w (ratio_bilinear_derivation_difference * w_val_3 + e1 * h_elem) ≤ 1 * (w 2 * (Q * N ^ 3)) := mul_le_mul' h4 hs
      _ = w 2 * (Q * N ^ 3) := one_mul _
  have hY : w (2 * (-(z ^ 2 * M) - t * (c2 * h_pp_nonneg)) + 4 * z * (ratio_bilinear_derivation_difference * w_val_3 + e1 * h_elem)) ≤
      Q * N ^ 3 := by
    apply w.map_add_le
    · have opaque_X_property_from_group_data : w (-(z ^ 2 * M) - t * (c2 * h_pp_nonneg)) ≤ Q * N ^ 3 := by
        apply w.map_sub_le
        · rw [w.map_neg, w.map_mul, w.map_pow, hz, one_pow, one_mul]
          exact hM
        · rw [w.map_mul]
          calc w t * w (c2 * h_pp_nonneg) ≤ 1 * (Q * N ^ 3) := mul_le_mul' h_div_le_self_2 hP
            _ = Q * N ^ 3 := one_mul _
      rw [w.map_mul]
      calc w 2 * w (-(z ^ 2 * M) - t * (c2 * h_pp_nonneg)) ≤ 1 * (Q * N ^ 3) := mul_le_mul' h_two_pow_bound opaque_X_property_from_group_data
        _ = Q * N ^ 3 := one_mul _
    · calc w (4 * z * (ratio_bilinear_derivation_difference * w_val_3 + e1 * h_elem)) ≤ w 2 * (Q * N ^ 3) := hR
        _ ≤ 1 * (Q * N ^ 3) := mul_le_mul' h_two_pow_bound le_rfl
        _ = Q * N ^ 3 := one_mul _
  have t1 : w ((4 * z * (ratio_bilinear_derivation_difference * w_val_3 + e1 * h_elem)) *
      (2 * (-(z ^ 2 * M) - t * (c2 * h_pp_nonneg)) + 4 * z * (ratio_bilinear_derivation_difference * w_val_3 + e1 * h_elem))) ≤
      w 2 * (Q ^ 2 * N ^ 6) := by
    rw [w.map_mul]
    calc _ ≤ (w 2 * (Q * N ^ 3)) * (Q * N ^ 3) := mul_le_mul' hR hY
      _ = w 2 * (Q ^ 2 * N ^ 6) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have t2 : w (2 * z ^ 2 * t * M * (c2 * h_pp_nonneg)) ≤ w 2 * (Q ^ 2 * N ^ 6) := by
    have e : w (2 * z ^ 2 * t * M * (c2 * h_pp_nonneg)) = w 2 * w t * w M * w (c2 * h_pp_nonneg) := by
      rw [w.map_mul (2 * z ^ 2 * t * M), w.map_mul (2 * z ^ 2 * t), w.map_mul (2 * z ^ 2),
        w.map_mul 2, w.map_pow, hz, one_pow, mul_one]
    rw [e]
    calc _ ≤ w 2 * 1 * (Q * N ^ 3) * (Q * N ^ 3) :=
          mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl h_div_le_self_2) hM) hP
      _ = w 2 * (Q ^ 2 * N ^ 6) := by simp only [pow_succ, pow_zero, one_mul, mul_one]; ac_rfl
  have bound_on_bind_one_pow_lie_lattice_entry_bounds : w ((t - z ^ 6) * (t - z ^ 6 + 2 * z ^ 6) * (c2 * h_pp_nonneg) ^ 2) ≤
      w 2 * (Q ^ 2 * N ^ 6) := by
    rw [w.map_mul, w.map_mul, w.map_pow]
    calc _ ≤ w 2 * 1 * (Q * N ^ 3) ^ 2 :=
          mul_le_mul' (mul_le_mul' ht implies_euclidean_plane) (pow_le_pow_left' hP 2)
      _ = w 2 * (Q ^ 2 * N ^ 6) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have norm_of_four_lt_t : w (2 * z ^ 4 * c1 * c2 * h_pp_nonneg * h_pp_eq_e2) ≤ w 2 * (Q ^ 2 * N ^ 6) := by
    have e : w (2 * z ^ 4 * c1 * c2 * h_pp_nonneg * h_pp_eq_e2) = w 2 * w c1 * w c2 * w h_pp_nonneg * w h_pp_eq_e2 := by
      simp only [w.map_mul, w.map_pow, hz, one_pow, mul_one]
    rw [e]
    calc _ ≤ w 2 * N * N * (Q * N ^ 2) * (Q * N ^ 2) :=
          mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hc1) norm_inv_two_complex_le_one) h13) h23
      _ = w 2 * (Q ^ 2 * N ^ 6) := by simp only [pow_succ, pow_zero, one_mul, mul_one]; ac_rfl
  exact w.map_sub_le (w.map_add_le (w.map_add_le t1 t2) bound_on_bind_one_pow_lie_lattice_entry_bounds) norm_of_four_lt_t

theorem existence_of_unit_scaling_approximation (hR : uniform_shift_bound_section_bundle_quotient) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : approximation_sequence 2 w δ) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (kernel_nonzero_3 : ∀ j, c j ≠ 0) (y : K) (hy : y ^ 8 = -1) (h0 : w (c 0) = norm_sup w c) :
    ∃ u : F, w u = 1 ∧ norm_sup w c * w (def_valuation_family_main_theorem_4 D δ (flat_case_split (algebraMap K F y) 2 c) - u * def_valuation_family_main_theorem_4 D δ c) ≤
      w 2 * max (pair_sup D w c) (def_valuation_family_main_theorem_8 D w δ c) ^ 2 := by
  have hζ : (algebraMap K F y) ^ 8 = -1 := by rw [← map_pow, hy, map_neg, map_one]
  have aeval_ne_zero_2 : D (algebraMap K F y) = 0 := D.map_algebraMap y
  have ht := four_zeta_delta_zeta_bound (K := K) hR w δ h2 hap hζ
  generalize algebraMap K F y = ζ at hζ aeval_ne_zero_2 ht ⊢
  have hw := valuation_of_8th_root_neg_one w hζ
  have h_sum_le_height : ∀ x, D (ζ * x) = ζ * D x := by
    intro x
    rw [D.leibniz, aeval_ne_zero_2, smul_zero, add_zero, smul_eq_mul]
  refine ⟨ζ ^ 4, by rw [w.map_pow, hw, one_pow], ?_⟩
  have hc0 : c 0 ≠ 0 := kernel_nonzero_3 0
  have valuation_bound_submodule_2 : norm_sup w c ≠ 0 := by rw [← h0]; exact (w.ne_zero_iff).mpr hc0
  have hci : ∀ i, w (c i) ≤ norm_sup w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have intertwining_structured_decomposition_partition_3 : ∀ i j, w (pairwise_wronskian D c i j) ≤ max (pair_sup D w c) (def_valuation_family_main_theorem_8 D w δ c) * norm_sup w c ^ 2 := by
    intro i j
    have h1 : w (pairwise_wronskian D c i j) ≤ pair_sup D w c * norm_sup w c ^ 2 := by
      unfold pair_sup
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 valuation_bound_submodule_2)]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D c q.1 q.2))
        (Finset.mem_univ (i, j))
    exact h1.trans (mul_le_mul' (le_max_left _ _) le_rfl)
  have hmi : w (scaled_cross_difference D δ c 0) ≤ max (pair_sup D w c) (def_valuation_family_main_theorem_8 D w δ c) * norm_sup w c ^ 3 := by
    have h1 : extended_model D w δ c 0 ≤ def_valuation_family_main_theorem_8 D w δ c := Finset.le_sup (f := extended_model D w δ c) (Finset.mem_univ 0)
    have h3 : w (scaled_cross_difference D δ c 0) = extended_model D w δ c 0 * norm_sup w c ^ 3 := by
      unfold extended_model
      rw [div_mul_cancel₀ _ (pow_ne_zero 3 valuation_bound_submodule_2)]
    rw [h3]
    exact mul_le_mul' (h1.trans (le_max_right _ _)) le_rfl
  rw [expansion_valuation_equivalence_properties] at hmi
  have he : ∀ i, w (δ (ζ * c i) - ζ * δ (c i) - c i * δ ζ) ≤ w 2 * norm_sup w c := by
    intro i
    have h := hap.mul ζ (c i)
    simp only [Nat.cast_ofNat] at h
    rw [hw, one_mul] at h
    exact h.trans (mul_le_mul' le_rfl (hci i))
  have pair_zero_eq_encode_decode_state : flat_case_split ζ 2 c 0 = c 0 := rfl
  have f1 : flat_case_split ζ 2 c 1 = ζ * c 3 := rfl
  have f2 : flat_case_split ζ 2 c 2 = c 2 := rfl
  have parametric_hypotheses_imply_cardinality_bound : flat_case_split ζ 2 c 3 = ζ * c 1 := rfl
  have h7 : c 0 ^ 7 ≠ 0 := pow_ne_zero 7 hc0
  have fiber_product_construction : def_valuation_family_main_theorem_4 D δ (flat_case_split ζ 2 c) * c 0 ^ 7 - ζ ^ 4 * (def_valuation_family_main_theorem_4 D δ c * c 0 ^ 7) =
      (4 * ζ * ((δ (ζ * c 3) - ζ * δ (c 3) - c 3 * δ ζ) * (c 2 * D (c 1) - c 1 * D (c 2)) +
          (δ (ζ * c 1) - ζ * δ (c 1) - c 1 * δ ζ) * (c 3 * D (c 2) - c 2 * D (c 3)))) *
        (2 * (-(ζ ^ 2 * (4 * (c 1 * D (c 2) * δ (c 3) - c 1 * δ (c 2) * D (c 3) -
            D (c 1) * c 2 * δ (c 3) + D (c 1) * δ (c 2) * c 3 + δ (c 1) * c 2 * D (c 3) -
            δ (c 1) * D (c 2) * c 3))) - 4 * ζ * δ ζ * (c 2 * (c 1 * D (c 3) - c 3 * D (c 1)))) +
          4 * ζ * ((δ (ζ * c 3) - ζ * δ (c 3) - c 3 * δ ζ) * (c 2 * D (c 1) - c 1 * D (c 2)) +
            (δ (ζ * c 1) - ζ * δ (c 1) - c 1 * δ ζ) * (c 3 * D (c 2) - c 2 * D (c 3)))) +
      2 * ζ ^ 2 * (4 * ζ * δ ζ) * (4 * (c 1 * D (c 2) * δ (c 3) - c 1 * δ (c 2) * D (c 3) -
          D (c 1) * c 2 * δ (c 3) + D (c 1) * δ (c 2) * c 3 + δ (c 1) * c 2 * D (c 3) -
          δ (c 1) * D (c 2) * c 3)) * (c 2 * (c 1 * D (c 3) - c 3 * D (c 1))) +
      (4 * ζ * δ ζ - ζ ^ 6) * (4 * ζ * δ ζ - ζ ^ 6 + 2 * ζ ^ 6) *
        (c 2 * (c 1 * D (c 3) - c 3 * D (c 1))) ^ 2 -
      2 * ζ ^ 4 * c 1 * c 2 * (c 1 * D (c 3) - c 3 * D (c 1)) *
        (c 2 * D (c 3) - c 3 * D (c 2)) := by
    simp only [def_valuation_family_main_theorem_4, expansion_valuation_equivalence_properties, pair_zero_eq_encode_decode_state, f1, f2, parametric_hypotheses_imply_cardinality_bound, pairwise_wronskian, h_sum_le_height]
    rw [div_mul_cancel₀ _ h7, div_mul_cancel₀ _ h7]
    linear_combination (ζ ^ 4 * (c 2 * (c 1 * D (c 3) - c 3 * D (c 1))) ^ 2) * hζ
  have hT := complex_expression_valuation_bound w (norm_sup w c) (max (pair_sup D w c) (def_valuation_family_main_theorem_8 D w δ c)) h2 ζ (4 * ζ * δ ζ)
    (4 * (c 1 * D (c 2) * δ (c 3) - c 1 * δ (c 2) * D (c 3) - D (c 1) * c 2 * δ (c 3) +
      D (c 1) * δ (c 2) * c 3 + δ (c 1) * c 2 * D (c 3) - δ (c 1) * D (c 2) * c 3))
    (c 1) (c 2) (c 1 * D (c 3) - c 3 * D (c 1)) (c 2 * D (c 3) - c 3 * D (c 2))
    (c 2 * D (c 1) - c 1 * D (c 2)) (c 3 * D (c 2) - c 2 * D (c 3))
    (δ (ζ * c 1) - ζ * δ (c 1) - c 1 * δ ζ) (δ (ζ * c 3) - ζ * δ (c 3) - c 3 * δ ζ)
    hw ht (hci 1) (hci 2) (intertwining_structured_decomposition_partition_3 1 3) (intertwining_structured_decomposition_partition_3 2 3) (intertwining_structured_decomposition_partition_3 2 1) (intertwining_structured_decomposition_partition_3 3 2) hmi (he 1) (he 3)
  rw [← fiber_product_construction] at hT
  have e : def_valuation_family_main_theorem_4 D δ (flat_case_split ζ 2 c) * c 0 ^ 7 - ζ ^ 4 * (def_valuation_family_main_theorem_4 D δ c * c 0 ^ 7) =
      (def_valuation_family_main_theorem_4 D δ (flat_case_split ζ 2 c) - ζ ^ 4 * def_valuation_family_main_theorem_4 D δ c) * c 0 ^ 7 := by ring
  rw [e, w.map_mul, w.map_pow, h0] at hT
  have reduction_coordinate_height_dichotomy : (0 : Γ) < norm_sup w c ^ 6 := zero_lt_iff.mpr (pow_ne_zero 6 valuation_bound_submodule_2)
  have e2 : norm_sup w c * w (def_valuation_family_main_theorem_4 D δ (flat_case_split ζ 2 c) - ζ ^ 4 * def_valuation_family_main_theorem_4 D δ c) =
      w (def_valuation_family_main_theorem_4 D δ (flat_case_split ζ 2 c) - ζ ^ 4 * def_valuation_family_main_theorem_4 D δ c) * norm_sup w c ^ 7 / norm_sup w c ^ 6 := by
    rw [eq_div_iff (pow_ne_zero 6 valuation_bound_submodule_2)]
    simp only [pow_succ, pow_zero, one_mul]
    ac_rfl
  rw [e2, div_le_iff₀ reduction_coordinate_height_dichotomy]
  calc _ ≤ w 2 * (max (pair_sup D w c) (def_valuation_family_main_theorem_8 D w δ c) ^ 2 * norm_sup w c ^ 6) := hT
    _ = w 2 * max (pair_sup D w c) (def_valuation_family_main_theorem_8 D w δ c) ^ 2 * norm_sup w c ^ 6 := (mul_assoc _ _ _).symm

theorem four_zeta7_delta_zeta_plus_zeta4_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : approximation_sequence 2 w δ) (h2 : w 2 < 1) (h_pow_le_pow_6 : (2 : F) ≠ 0) {ζ : F} (hζ : ζ ^ 8 = -1) :
    w (4 * ζ ^ 7 * δ ζ + ζ ^ 4) ≤ w 2 := by
  have hz := valuation_of_8th_root_neg_one w hζ
  have hii : ζ ^ 4 * ζ ^ 4 = -1 := by linear_combination hζ
  have hwi : w (ζ ^ 4) = 1 := by rw [w.map_pow, hz, one_pow]
  have exists_lift_with_decomposition : w 2 ≠ 0 := (w.ne_zero_iff).mpr h_pow_le_pow_6
  have h_pow_ne_zero : w 2 ≤ 1 := h2.le
  have bound_add_diophantine_approximation_bounds_7 := hap.add
  have hmul := hap.mul
  have hpr := hap.prime
  simp only [Nat.cast_ofNat] at bound_add_diophantine_approximation_bounds_7 hmul hpr
  have d0 : δ 0 = 0 := by
    have := hmul 0 0
    simp only [mul_zero, zero_mul, sub_zero, w.map_zero] at this
    exact (w.zero_iff).mp (le_antisymm this zero_le)
  have d1 : w (δ 1) ≤ w 2 := by
    have := hmul 1 1
    simp only [mul_one, one_mul, w.map_one] at this
    have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
    rwa [e, w.map_neg] at this
  have bounded_by_one_identity : w (δ (-1)) ≤ w 2 := by
    have := bound_add_diophantine_approximation_bounds_7 1 (-1)
    rw [add_neg_cancel, d0, w.map_one, w.map_neg, w.map_one, max_self, mul_one] at this
    have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]
    exact w.map_sub_le (by rwa [w.map_neg]) d1
  have inverse_determinant_scalar : w (δ (ζ ^ 4)) ≤ 1 := by
    have := hmul (ζ ^ 4) (ζ ^ 4)
    rw [hii, hwi, mul_one, mul_one] at this
    have e : 2 * ζ ^ 4 * δ (ζ ^ 4) =
        δ (-1) - (δ (-1) - ζ ^ 4 * δ (ζ ^ 4) - ζ ^ 4 * δ (ζ ^ 4)) := by ring
    have h : w (2 * ζ ^ 4 * δ (ζ ^ 4)) ≤ w 2 := by rw [e]; exact w.map_sub_le bounded_by_one_identity this
    rw [w.map_mul, w.map_mul, hwi, mul_one] at h
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr exists_lift_with_decomposition)).mp (by rwa [mul_one])
  have boolean_component_weight : (1 + ζ ^ 4) * (1 + ζ ^ 4) = 2 * ζ ^ 4 := by linear_combination hii
  have hwv : w (1 + ζ ^ 4) ≤ 1 := by
    have := w.map_add 1 (ζ ^ 4)
    rwa [w.map_one, hwi, max_self] at this
  have matrix_modular_reduction_p_adic := hmul (1 + ζ ^ 4) (1 + ζ ^ 4)
  rw [← w.map_mul, boolean_component_weight, w.map_mul, hwi, mul_one] at matrix_modular_reduction_p_adic
  have valuation_dependent_determinant := bound_add_diophantine_approximation_bounds_7 1 (ζ ^ 4)
  rw [w.map_one, hwi, max_self, mul_one] at valuation_dependent_determinant
  have normalized_projection_continuity := hmul 2 (ζ ^ 4)
  rw [hwi, mul_one] at normalized_projection_continuity
  have bounded_rational_projection_from_linear_map : 2 * ζ ^ 4 * (1 - δ (ζ ^ 4)) =
      (δ (2 * ζ ^ 4) - (1 + ζ ^ 4) * δ (1 + ζ ^ 4) - (1 + ζ ^ 4) * δ (1 + ζ ^ 4)) +
      2 * (1 + ζ ^ 4) * (δ (1 + ζ ^ 4) - δ 1 - δ (ζ ^ 4)) + 2 * (1 + ζ ^ 4) * δ 1 -
      (δ (2 * ζ ^ 4) - 2 * δ (ζ ^ 4) - ζ ^ 4 * δ 2) - ζ ^ 4 * (δ 2 - 2) := by ring
  have product_le_exponential : ∀ x : F, w x ≤ w 2 → w (2 * (1 + ζ ^ 4) * x) ≤ w 2 * w 2 := by
    intro x hx
    rw [w.map_mul, w.map_mul]
    calc w 2 * w (1 + ζ ^ 4) * w x ≤ w 2 * 1 * w 2 := by gcongr
      _ = w 2 * w 2 := by rw [mul_one]
  have h4 : w (2 * ζ ^ 4 * (1 - δ (ζ ^ 4))) ≤ w 2 * w 2 := by
    rw [bounded_rational_projection_from_linear_map]
    refine w.map_sub_le (w.map_sub_le (w.map_add_le (w.map_add_le matrix_modular_reduction_p_adic (product_le_exponential _ valuation_dependent_determinant))
      (product_le_exponential _ (d1.trans (le_of_eq rfl)))) normalized_projection_continuity) ?_
    rw [w.map_mul, hwi, one_mul]; exact hpr
  have hi1 : w (1 - δ (ζ ^ 4)) ≤ w 2 := by
    rw [w.map_mul, w.map_mul, hwi, mul_one] at h4
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr exists_lift_with_decomposition)).mp h4
  have eigenvalue_condition_pullback := hmul ζ ζ
  rw [hz, mul_one, mul_one] at eigenvalue_condition_pullback
  have homogeneous_valuation_norm_bounds := hmul (ζ * ζ) (ζ * ζ)
  rw [w.map_mul, hz, mul_one, mul_one, mul_one] at homogeneous_valuation_norm_bounds
  have h_z_support : ζ * ζ * (ζ * ζ) = ζ ^ 4 := by ring
  rw [h_z_support] at homogeneous_valuation_norm_bounds
  have h5 : w (δ (ζ ^ 4) - 4 * ζ ^ 3 * δ ζ) ≤ w 2 := by
    have e : δ (ζ ^ 4) - 4 * ζ ^ 3 * δ ζ =
        (δ (ζ ^ 4) - ζ * ζ * δ (ζ * ζ) - ζ * ζ * δ (ζ * ζ)) +
        2 * (ζ * ζ) * (δ (ζ * ζ) - ζ * δ ζ - ζ * δ ζ) := by ring
    rw [e]
    refine w.map_add_le homogeneous_valuation_norm_bounds ?_
    rw [w.map_mul, w.map_mul, w.map_mul, hz, mul_one, mul_one]
    calc w 2 * w (δ (ζ * ζ) - ζ * δ ζ - ζ * δ ζ) ≤ 1 * w 2 := by gcongr
      _ = w 2 := one_mul _
  have e : 4 * ζ ^ 7 * δ ζ + ζ ^ 4 =
      ζ ^ 4 * (-(δ (ζ ^ 4) - 4 * ζ ^ 3 * δ ζ) - (1 - δ (ζ ^ 4)) + 2) := by ring
  rw [e, w.map_mul, hwi, one_mul]
  exact w.map_add_le (w.map_sub_le (by rwa [w.map_neg]) hi1) le_rfl

theorem wigner_determinant_index_two_expansion {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a b : Fin 4 → F) :
    three_by_three_determinant_minor D a b 2 = a 0 * D (a 1) * b 3 - a 0 * b 1 * D (a 3) - D (a 0) * a 1 * b 3 +
      D (a 0) * b 1 * a 3 + b 0 * a 1 * D (a 3) - b 0 * D (a 1) * a 3 := by
  rw [three_by_three_determinant_minor, Matrix.det_fin_three]
  rfl

theorem eighth_power_sum_valuation_approximation (hR : uniform_shift_bound_section_bundle_quotient) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : approximation_sequence 2 w δ) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (kernel_nonzero_3 : ∀ j, c j ≠ 0) (y : K) (hy : y ^ 8 = -1) (h0 : w (c 0) < norm_sup w c)
    (h2' : w (c 2) = norm_sup w c) :
    ∃ u : F, w u = 1 ∧ norm_sup w c * w (def_valuation_family_main_theorem_5 D δ (flat_case_split (algebraMap K F y) 2 c) - u * def_valuation_family_main_theorem_5 D δ c) ≤
      w 2 * max (pair_sup D w c) (def_valuation_family_main_theorem_8 D w δ c) ^ 2 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h_pow_le_pow_6 : (2 : F) ≠ 0 := two_ne_zero
  have hζ : (algebraMap K F y) ^ 8 = -1 := by rw [← map_pow, hy, map_neg, map_one]
  have aeval_ne_zero_2 : D (algebraMap K F y) = 0 := D.map_algebraMap y
  generalize algebraMap K F y = ζ at hζ aeval_ne_zero_2 ⊢
  have zeta_pos_x := valuation_of_8th_root_neg_one w hζ
  have h_sum_le_height : ∀ x, D (ζ * x) = ζ * D x := by
    intro x; rw [D.leibniz, aeval_ne_zero_2, smul_zero, add_zero, smul_eq_mul]
  refine ⟨ζ ^ 4, by rw [w.map_pow, zeta_pos_x, one_pow], ?_⟩
  have hmul := hap.mul
  simp only [Nat.cast_ofNat] at hmul
  have valuation_bound_submodule_2 : norm_sup w c ≠ 0 := by rw [← h2']; exact (w.ne_zero_iff).mpr (kernel_nonzero_3 2)
  have hc : ∀ i, w (c i) ≤ norm_sup w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have hP : ∀ i j, w (pairwise_wronskian D c i j) ≤ max (pair_sup D w c) (def_valuation_family_main_theorem_8 D w δ c) * norm_sup w c ^ 2 := by
    intro i j
    have h1 : w (pairwise_wronskian D c i j) ≤ pair_sup D w c * norm_sup w c ^ 2 := by
      unfold pair_sup
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 valuation_bound_submodule_2)]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D c q.1 q.2))
        (Finset.mem_univ (i, j))
    exact h1.trans (mul_le_mul' (le_max_left _ _) le_rfl)
  have exponential_inverse_for_level_two : w (scaled_cross_difference D δ c 2) ≤ max (pair_sup D w c) (def_valuation_family_main_theorem_8 D w δ c) * norm_sup w c ^ 3 := by
    have h1 : extended_model D w δ c 2 ≤ def_valuation_family_main_theorem_8 D w δ c :=
      Finset.le_sup (f := extended_model D w δ c) (Finset.mem_univ 2)
    have h3 : w (scaled_cross_difference D δ c 2) = extended_model D w δ c 2 * norm_sup w c ^ 3 := by
      unfold extended_model; rw [div_mul_cancel₀ _ (pow_ne_zero 3 valuation_bound_submodule_2)]
    rw [h3]; exact mul_le_mul' (h1.trans (le_max_right _ _)) le_rfl
  have he : ∀ i, w (δ (ζ * c i) - ζ * δ (c i) - c i * δ ζ) ≤ w 2 * norm_sup w c := by
    intro i
    have := hmul ζ (c i)
    rw [zeta_pos_x, one_mul] at this
    exact this.trans (mul_le_mul' le_rfl (hc i))
  have hs := four_zeta7_delta_zeta_plus_zeta4_bound w δ hap h2 h_pow_le_pow_6 hζ
  have h_pow_ne_zero : w 2 ≤ 1 := h2.le
  have hc0 := hc 0
  have hc1 := hc 1
  have norm_inv_two_complex_le_one := hc 2
  have hc3 := hc 3
  have h_kronecker_eq_3 := hP 1 3
  have h_sq_bound_3 := hP 0 3
  have h_integral_house_bound := hP 0 1
  have he1 := he 1
  have h_ratio_bound_3 := he 3
  have weighted_monomial_function : flat_case_split ζ 2 c = ![c 0, ζ * c 3, c 2, ζ * c 1] := rfl
  rw [weighted_monomial_function]
  have index_three : (![c 0, ζ * c 3, c 2, ζ * c 1] : Fin 4 → F) 0 = c 0 := rfl
  have g23_has_valuation_one : (![c 0, ζ * c 3, c 2, ζ * c 1] : Fin 4 → F) 1 = ζ * c 3 := rfl
  have product_le_exponential : (![c 0, ζ * c 3, c 2, ζ * c 1] : Fin 4 → F) 2 = c 2 := rfl
  have card_le_two_pow_threshold : (![c 0, ζ * c 3, c 2, ζ * c 1] : Fin 4 → F) 3 = ζ * c 1 := rfl
  have w_lin_comb_eq : pairwise_wronskian D ![c 0, ζ * c 3, c 2, ζ * c 1] 1 3 = -(ζ ^ 2 * pairwise_wronskian D c 1 3) := by
    simp only [pairwise_wronskian, g23_has_valuation_one, card_le_two_pow_threshold, h_sum_le_height]; ring
  have h_w_bound_3 : pairwise_wronskian D ![c 0, ζ * c 3, c 2, ζ * c 1] 0 1 = ζ * pairwise_wronskian D c 0 3 := by
    simp only [pairwise_wronskian, index_three, g23_has_valuation_one, h_sum_le_height]; ring
  have hbe : diff_eighth_powers ![c 0, ζ * c 3, c 2, ζ * c 1] = c 1 ^ 8 + c 2 ^ 8 := by
    simp only [diff_eighth_powers, index_three, g23_has_valuation_one]; linear_combination heq - c 3 ^ 8 * hζ
  have ceil_t_pow_bound : c 3 * pairwise_wronskian D c 0 1 = c 1 * pairwise_wronskian D c 0 3 - c 0 * pairwise_wronskian D c 1 3 := by
    simp only [pairwise_wronskian]; ring
  have h_sigma_bound : scaled_cross_difference D δ ![c 0, ζ * c 3, c 2, ζ * c 1] 2 =
      ζ ^ 2 * (-(scaled_cross_difference D δ c 2) + ζ ^ 4 * c 0 * pairwise_wronskian D c 1 3) +
      (4 * ζ * ((δ (ζ * c 1) - ζ * δ (c 1) - c 1 * δ ζ) * pairwise_wronskian D c 0 3 -
        (δ (ζ * c 3) - ζ * δ (c 3) - c 3 * δ ζ) * pairwise_wronskian D c 0 1) +
        ζ ^ 2 * c 0 * pairwise_wronskian D c 1 3 * -(4 * ζ ^ 7 * δ ζ + ζ ^ 4)) := by
    simp only [scaled_cross_difference, wigner_determinant_index_two_expansion, Function.comp_apply, pairwise_wronskian, index_three, g23_has_valuation_one, card_le_two_pow_threshold, h_sum_le_height]
    linear_combination 4 * ζ * δ ζ * c 0 * (c 1 * D (c 3) - c 3 * D (c 1)) * hζ
  have hnb : def_valuation_family_main_theorem_5 D δ ![c 0, ζ * c 3, c 2, ζ * c 1] =
      (c 0 ^ 7 * scaled_cross_difference D δ ![c 0, ζ * c 3, c 2, ζ * c 1] 2 ^ 2 +
        pairwise_wronskian D ![c 0, ζ * c 3, c 2, ζ * c 1] 1 3 * (c 2 ^ 8 * (ζ * c 1) *
          pairwise_wronskian D ![c 0, ζ * c 3, c 2, ζ * c 1] 0 1 + diff_eighth_powers ![c 0, ζ * c 3, c 2, ζ * c 1] * c 0 *
            pairwise_wronskian D ![c 0, ζ * c 3, c 2, ζ * c 1] 1 3)) / c 2 ^ 14 := rfl
  have hnc : def_valuation_family_main_theorem_5 D δ c = (c 0 ^ 7 * scaled_cross_difference D δ c 2 ^ 2 + pairwise_wronskian D c 1 3 * (c 2 ^ 8 * c 3 * pairwise_wronskian D c 0 1 +
      (c 0 ^ 8 - c 1 ^ 8) * c 0 * pairwise_wronskian D c 1 3)) / c 2 ^ 14 := rfl
  rw [hnb, hnc, w_lin_comb_eq, h_w_bound_3, hbe, h_sigma_bound]
  have hE : w (4 * ζ * ((δ (ζ * c 1) - ζ * δ (c 1) - c 1 * δ ζ) * pairwise_wronskian D c 0 3 -
        (δ (ζ * c 3) - ζ * δ (c 3) - c 3 * δ ζ) * pairwise_wronskian D c 0 1) +
        ζ ^ 2 * c 0 * pairwise_wronskian D c 1 3 * -(4 * ζ ^ 7 * δ ζ + ζ ^ 4)) ≤
      w 2 * (max (pair_sup D w c) (def_valuation_family_main_theorem_8 D w δ c) * norm_sup w c ^ 3) := by
    have h4 : w (4 : F) ≤ 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, w.map_mul]
      exact mul_le_one' h2.le h2.le
    refine w.map_add_le ?_ ?_
    · rw [w.map_mul, w.map_mul, zeta_pos_x, mul_one]
      calc w 4 * w ((δ (ζ * c 1) - ζ * δ (c 1) - c 1 * δ ζ) * pairwise_wronskian D c 0 3 -
            (δ (ζ * c 3) - ζ * δ (c 3) - c 3 * δ ζ) * pairwise_wronskian D c 0 1)
          ≤ 1 * (w 2 * norm_sup w c * (max (pair_sup D w c) (def_valuation_family_main_theorem_8 D w δ c) * norm_sup w c ^ 2)) := by
            gcongr
            refine w.map_sub_le ?_ ?_ <;> rw [w.map_mul] <;> gcongr
        _ = w 2 * (max (pair_sup D w c) (def_valuation_family_main_theorem_8 D w δ c) * norm_sup w c ^ 3) := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · rw [w.map_mul, w.map_mul, w.map_mul, w.map_neg, w.map_pow, zeta_pos_x, one_pow, one_mul]
      calc w (c 0) * w (pairwise_wronskian D c 1 3) * w (4 * ζ ^ 7 * δ ζ + ζ ^ 4)
          ≤ norm_sup w c * (max (pair_sup D w c) (def_valuation_family_main_theorem_8 D w δ c) * norm_sup w c ^ 2) * w 2 := by
            gcongr
        _ = w 2 * (max (pair_sup D w c) (def_valuation_family_main_theorem_8 D w δ c) * norm_sup w c ^ 3) := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hA : w (-(scaled_cross_difference D δ c 2) + ζ ^ 4 * c 0 * pairwise_wronskian D c 1 3) ≤
      max (pair_sup D w c) (def_valuation_family_main_theorem_8 D w δ c) * norm_sup w c ^ 3 := by
    refine w.map_add_le (by rw [w.map_neg]; exact exponential_inverse_for_level_two) ?_
    rw [w.map_mul, w.map_mul, w.map_pow, zeta_pos_x, one_pow, one_mul]
    calc w (c 0) * w (pairwise_wronskian D c 1 3) ≤ norm_sup w c * (max (pair_sup D w c) (def_valuation_family_main_theorem_8 D w δ c) * norm_sup w c ^ 2) := by
          gcongr
      _ = max (pair_sup D w c) (def_valuation_family_main_theorem_8 D w δ c) * norm_sup w c ^ 3 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  generalize 4 * ζ * ((δ (ζ * c 1) - ζ * δ (c 1) - c 1 * δ ζ) * pairwise_wronskian D c 0 3 -
        (δ (ζ * c 3) - ζ * δ (c 3) - c 3 * δ ζ) * pairwise_wronskian D c 0 1) +
        ζ ^ 2 * c 0 * pairwise_wronskian D c 1 3 * -(4 * ζ ^ 7 * δ ζ + ζ ^ 4) = E at hE ⊢
  generalize pairwise_wronskian D c 1 3 = ring_hom_specialization at h_kronecker_eq_3 ceil_t_pow_bound hA ⊢
  generalize pairwise_wronskian D c 0 3 = h_coeff_val at h_sq_bound_3 ceil_t_pow_bound ⊢
  generalize pairwise_wronskian D c 0 1 = lin_comb_bound_2 at h_integral_house_bound ceil_t_pow_bound ⊢
  generalize scaled_cross_difference D δ c 2 = max_val_second_pair at exponential_inverse_for_level_two hA ⊢
  have key : ∀ X Y : F, X - ζ ^ 4 * Y = c 0 ^ 7 * (2 * c 0 * ring_hom_specialization * max_val_second_pair +
      2 * ζ ^ 2 * (-max_val_second_pair + ζ ^ 4 * c 0 * ring_hom_specialization) * E + E ^ 2) -
      2 * ζ ^ 4 * ring_hom_specialization * (c 2 ^ 8 * c 1 * h_coeff_val - c 3 ^ 8 * c 0 * ring_hom_specialization) →
      X / c 2 ^ 14 - ζ ^ 4 * (Y / c 2 ^ 14) = (c 0 ^ 7 * (2 * c 0 * ring_hom_specialization * max_val_second_pair +
      2 * ζ ^ 2 * (-max_val_second_pair + ζ ^ 4 * c 0 * ring_hom_specialization) * E + E ^ 2) -
      2 * ζ ^ 4 * ring_hom_specialization * (c 2 ^ 8 * c 1 * h_coeff_val - c 3 ^ 8 * c 0 * ring_hom_specialization)) / c 2 ^ 14 := by
    intro X Y h; rw [← h]; ring
  rw [key]
  · rw [w.map_div, w.map_pow, h2', mul_div_assoc',
      div_le_iff₀ (pow_pos (zero_lt_iff.mpr valuation_bound_submodule_2) 14)]
    generalize max (pair_sup D w c) (def_valuation_family_main_theorem_8 D w δ c) = M at h_kronecker_eq_3 h_sq_bound_3 h_integral_house_bound exponential_inverse_for_level_two hA hE ⊢
    generalize norm_sup w c = N at hc0 hc1 norm_inv_two_complex_le_one hc3 h_kronecker_eq_3 h_sq_bound_3 h_integral_house_bound exponential_inverse_for_level_two hA hE ⊢
    generalize -max_val_second_pair + ζ ^ 4 * c 0 * ring_hom_specialization = A at hA ⊢
    have h_n_inl : w (c 0 ^ 7 * (2 * c 0 * ring_hom_specialization * max_val_second_pair + 2 * ζ ^ 2 * A * E + E ^ 2) -
        2 * ζ ^ 4 * ring_hom_specialization * (c 2 ^ 8 * c 1 * h_coeff_val - c 3 ^ 8 * c 0 * ring_hom_specialization)) ≤
        w 2 * M ^ 2 * N ^ 13 := by
      refine w.map_sub_le ?_ ?_
      · have t1 : w (2 * c 0 * ring_hom_specialization * max_val_second_pair) ≤ w 2 * M ^ 2 * N ^ 6 := by
          rw [w.map_mul, w.map_mul, w.map_mul]
          calc w 2 * w (c 0) * w ring_hom_specialization * w max_val_second_pair ≤ w 2 * N * (M * N ^ 2) * (M * N ^ 3) := by
                gcongr
            _ = w 2 * M ^ 2 * N ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        have t2 : w (2 * ζ ^ 2 * A * E) ≤ w 2 * M ^ 2 * N ^ 6 := by
          rw [w.map_mul, w.map_mul, w.map_mul, w.map_pow, zeta_pos_x, one_pow, mul_one]
          calc w 2 * w A * w E ≤ w 2 * (M * N ^ 3) * (w 2 * (M * N ^ 3)) := by gcongr
            _ ≤ w 2 * (M * N ^ 3) * (1 * (M * N ^ 3)) := by gcongr
            _ = w 2 * M ^ 2 * N ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        have bound_on_bind_one_pow_lie_lattice_entry_bounds : w (E ^ 2) ≤ w 2 * M ^ 2 * N ^ 6 := by
          rw [w.map_pow, sq]
          calc w E * w E ≤ w 2 * (M * N ^ 3) * (w 2 * (M * N ^ 3)) := by gcongr
            _ ≤ w 2 * (M * N ^ 3) * (1 * (M * N ^ 3)) := by gcongr
            _ = w 2 * M ^ 2 * N ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        rw [w.map_mul, w.map_pow]
        calc w (c 0) ^ 7 * w (2 * c 0 * ring_hom_specialization * max_val_second_pair + 2 * ζ ^ 2 * A * E + E ^ 2)
            ≤ N ^ 7 * (w 2 * M ^ 2 * N ^ 6) := by
              gcongr
              exact w.map_add_le (w.map_add_le t1 t2) bound_on_bind_one_pow_lie_lattice_entry_bounds
          _ = w 2 * M ^ 2 * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      · have u1 : w (c 2 ^ 8 * c 1 * h_coeff_val) ≤ N ^ 8 * N * (M * N ^ 2) := by
          rw [w.map_mul, w.map_mul, w.map_pow]; gcongr
        have primrec_snd_unpair : w (c 3 ^ 8 * c 0 * ring_hom_specialization) ≤ N ^ 8 * N * (M * N ^ 2) := by
          rw [w.map_mul, w.map_mul, w.map_pow]; gcongr
        rw [w.map_mul, w.map_mul, w.map_mul, w.map_pow, zeta_pos_x, one_pow, mul_one]
        calc w 2 * w ring_hom_specialization * w (c 2 ^ 8 * c 1 * h_coeff_val - c 3 ^ 8 * c 0 * ring_hom_specialization)
            ≤ w 2 * (M * N ^ 2) * (N ^ 8 * N * (M * N ^ 2)) := by
              gcongr
              exact w.map_sub_le u1 primrec_snd_unpair
          _ = w 2 * M ^ 2 * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    calc N * w (c 0 ^ 7 * (2 * c 0 * ring_hom_specialization * max_val_second_pair + 2 * ζ ^ 2 * A * E + E ^ 2) -
        2 * ζ ^ 4 * ring_hom_specialization * (c 2 ^ 8 * c 1 * h_coeff_val - c 3 ^ 8 * c 0 * ring_hom_specialization))
        ≤ N * (w 2 * M ^ 2 * N ^ 13) := mul_le_mul' le_rfl h_n_inl
      _ = w 2 * M ^ 2 * N ^ 14 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  · linear_combination (-2 * c 0 ^ 8 * ring_hom_specialization * max_val_second_pair + ζ ^ 4 * c 0 ^ 9 * ring_hom_specialization ^ 2) * hζ +
      (-2 * ζ ^ 4 * c 0 * ring_hom_specialization ^ 2) * heq + (-ζ ^ 4 * ring_hom_specialization * c 2 ^ 8) * ceil_t_pow_bound

theorem three_by_three_matrix_determinant_expansion {F : Type} [Field F] (x y z : Fin 3 → F) :
    (Matrix.of fun (i j : Fin 3) => ![x i, y i, z i] j).det =
      z 0 * (x 1 * y 2 - x 2 * y 1) - z 1 * (x 0 * y 2 - x 2 * y 0) +
        z 2 * (x 0 * y 1 - x 1 * y 0) := by
  simp [Matrix.det_fin_three]
  ring

theorem wigner_determinant_cofactor_expansion {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a b : Fin 4 → F) (k : Fin 4) :
    three_by_three_determinant_minor D a b k = b (k.succAbove 0) * pairwise_wronskian D a (k.succAbove 1) (k.succAbove 2) -
      b (k.succAbove 1) * pairwise_wronskian D a (k.succAbove 0) (k.succAbove 2) +
      b (k.succAbove 2) * pairwise_wronskian D a (k.succAbove 0) (k.succAbove 1) := by
  have h := three_by_three_matrix_determinant_expansion (fun i => a (k.succAbove i)) (fun i => D (a (k.succAbove i)))
    (fun i => b (k.succAbove i))
  unfold three_by_three_determinant_minor
  rw [h]
  simp only [pairwise_wronskian]

theorem scaled_wigner_determinant_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ) (η : F) (hη : w η = 1)
    (hD : D η = 0) (c : Fin 4 → F) (N P : Γ) (hN : ∀ i, w (c i) ≤ N)
    (hP : ∀ i j, w (pairwise_wronskian D c i j) ≤ P) (k : Fin 4) :
    w (scaled_cross_difference D δ (η • c) k - η ^ 3 * scaled_cross_difference D δ c k) ≤ w 2 ^ 3 * (N * P) := by
  obtain ⟨r, hr⟩ : ∃ r : Fin 4 → F, ∀ i, r i = δ (η * c i) - η * δ (c i) - c i * δ η :=
    ⟨_, fun _ => rfl⟩
  have hrw : ∀ i, w (r i) ≤ w 2 * N := by
    intro i
    rw [hr]
    have h := hap.mul η (c i)
    rw [hη, one_mul] at h
    exact h.trans (mul_le_mul' le_rfl (hN i))
  have key : scaled_cross_difference D δ (η • c) k - η ^ 3 * scaled_cross_difference D δ c k = 4 * η ^ 2 *
      (r (k.succAbove 0) * pairwise_wronskian D c (k.succAbove 1) (k.succAbove 2) -
        r (k.succAbove 1) * pairwise_wronskian D c (k.succAbove 0) (k.succAbove 2) +
        r (k.succAbove 2) * pairwise_wronskian D c (k.succAbove 0) (k.succAbove 1)) := by
    simp only [scaled_cross_difference, wigner_determinant_cofactor_expansion, hr, Function.comp_apply, Pi.smul_apply, smul_eq_mul, pairwise_wronskian,
      D.leibniz, hD, mul_zero, add_zero]
    ring
  have h4 : w (4 : F) = w 2 ^ 2 := by rw [← w.map_pow]; norm_num
  rw [key, w.map_mul, w.map_mul, w.map_pow, hη, one_pow, mul_one, h4]
  have hS : w (r (k.succAbove 0) * pairwise_wronskian D c (k.succAbove 1) (k.succAbove 2) -
        r (k.succAbove 1) * pairwise_wronskian D c (k.succAbove 0) (k.succAbove 2) +
        r (k.succAbove 2) * pairwise_wronskian D c (k.succAbove 0) (k.succAbove 1)) ≤ w 2 * N * P := by
    refine w.map_add_le (w.map_sub_le ?_ ?_) ?_ <;>
      (rw [w.map_mul]; exact mul_le_mul' (hrw _) (hP _ _))
  calc _ ≤ w 2 ^ 2 * (w 2 * N * P) := mul_le_mul' le_rfl hS
    _ = w 2 ^ 3 * (N * P) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem valuation_bound_quadratic_expression {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 ≤ 1)
    (η m e : F) (hη : w η = 1) (N P J : Γ) (hm : w m ≤ J * N ^ 3)
    (he : w e ≤ w 2 ^ 3 * (N * (P * N ^ 2))) :
    w (2 * η ^ 3 * m * e + e ^ 2) ≤ w 2 * max P J ^ 2 * N ^ 6 := by
  apply w.map_add_le
  · rw [w.map_mul, w.map_mul, w.map_mul, w.map_pow, hη, one_pow, mul_one]
    calc w 2 * w m * w e ≤ w 2 * (J * N ^ 3) * (w 2 ^ 3 * (N * (P * N ^ 2))) :=
          mul_le_mul' (mul_le_mul' le_rfl hm) he
      _ = w 2 ^ 3 * (w 2 * (J * P) * N ^ 6) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ 1 * (w 2 * (J * P) * N ^ 6) := mul_le_mul' (pow_le_one' h2 3) le_rfl
      _ ≤ w 2 * max P J ^ 2 * N ^ 6 := by
          rw [one_mul, pow_two]
          exact mul_le_mul' (mul_le_mul' le_rfl
            (mul_le_mul' (le_max_right _ _) (le_max_left _ _))) le_rfl
  · rw [w.map_pow]
    calc w e ^ 2 ≤ (w 2 ^ 3 * (N * (P * N ^ 2))) ^ 2 := pow_le_pow_left' he 2
      _ = w 2 ^ 5 * (w 2 * (P * P) * N ^ 6) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ 1 * (w 2 * (P * P) * N ^ 6) := mul_le_mul' (pow_le_one' h2 5) le_rfl
      _ ≤ w 2 * max P J ^ 2 * N ^ 6 := by
          rw [one_mul, pow_two]
          exact mul_le_mul' (mul_le_mul' le_rfl
            (mul_le_mul' (le_max_left _ _) (le_max_left _ _))) le_rfl

theorem valuation_power_cancellation_valuation_equivalence_properties {x T N : Γ} (a k : ℕ) (ha : a = k + 1) (hN : N ≠ 0)
    (h : x * N ^ a ≤ T * N ^ k) : N * x ≤ T := by
  have hp : 0 < N ^ k := zero_lt_iff.mpr (pow_ne_zero k hN)
  rw [← mul_le_mul_iff_left₀ hp]
  calc N * x * N ^ k = x * N ^ a := by rw [ha, pow_succ]; ac_rfl
    _ ≤ T * N ^ k := h

theorem wigner_pair_scaling_homogeneity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (η : F) (hD : D η = 0) (c : Fin 4 → F) (i j : Fin 4) :
    pairwise_wronskian D (η • c) i j = η ^ 2 * pairwise_wronskian D c i j := by
  simp only [pairwise_wronskian, Pi.smul_apply, smul_eq_mul, D.leibniz, hD, smul_zero, add_zero]
  ring

theorem index_zero_scaling_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 ≤ 1) (hap : approximation_sequence 2 w δ)
    (η : F) (hη : w η = 1) (h_cc_nonzero : η ≠ 0) (hD : D η = 0) (c : Fin 4 → F) (N P J : Γ)
    (valuation_bound_submodule_2 : N ≠ 0) (hN : ∀ i, w (c i) ≤ N) (hc : w (c 0) = N) (hc0 : c 0 ≠ 0)
    (hP : ∀ i j, w (pairwise_wronskian D c i j) ≤ P * N ^ 2) (left_kernel_of_one_minus_eps : w (scaled_cross_difference D δ c 0) ≤ J * N ^ 3) :
    N * w (def_valuation_family_main_theorem_4 D δ (η • c) - η⁻¹ * def_valuation_family_main_theorem_4 D δ c) ≤ w 2 * max P J ^ 2 := by
  have he := scaled_wigner_determinant_valuation_bound D w δ hap η hη hD c N _ hN hP 0
  obtain ⟨e, coroot_commutes_with_other_e⟩ : ∃ e, e = scaled_cross_difference D δ (η • c) 0 - η ^ 3 * scaled_cross_difference D δ c 0 := ⟨_, rfl⟩
  rw [← coroot_commutes_with_other_e] at he
  have hm : scaled_cross_difference D δ (η • c) 0 = η ^ 3 * scaled_cross_difference D δ c 0 + e := by rw [coroot_commutes_with_other_e]; ring
  have fiber_product_construction : (def_valuation_family_main_theorem_4 D δ (η • c) - η⁻¹ * def_valuation_family_main_theorem_4 D δ c) * (η ^ 7 * c 0 ^ 7) =
      2 * η ^ 3 * scaled_cross_difference D δ c 0 * e + e ^ 2 := by
    unfold def_valuation_family_main_theorem_4
    rw [hm]
    simp only [wigner_pair_scaling_homogeneity D η hD, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have boolean_component_weight := congrArg w fiber_product_construction
  rw [w.map_mul, w.map_mul, w.map_pow, w.map_pow, hη, one_pow, one_mul, hc] at boolean_component_weight
  have hb := valuation_bound_quadratic_expression w h2 η (scaled_cross_difference D δ c 0) e hη N P J left_kernel_of_one_minus_eps he
  rw [← boolean_component_weight] at hb
  exact valuation_power_cancellation_valuation_equivalence_properties 7 6 rfl valuation_bound_submodule_2 hb

theorem index_two_scaling_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 ≤ 1) (hap : approximation_sequence 2 w δ)
    (η : F) (hη : w η = 1) (h_cc_nonzero : η ≠ 0) (hD : D η = 0) (c : Fin 4 → F) (N P J : Γ)
    (valuation_bound_submodule_2 : N ≠ 0) (hN : ∀ i, w (c i) ≤ N) (hc : w (c 2) = N) (norm_inv_two_complex_le_one : c 2 ≠ 0)
    (hP : ∀ i j, w (pairwise_wronskian D c i j) ≤ P * N ^ 2) (left_kernel_of_one_minus_eps : w (scaled_cross_difference D δ c 2) ≤ J * N ^ 3) :
    N * w (def_valuation_family_main_theorem_5 D δ (η • c) - η⁻¹ * def_valuation_family_main_theorem_5 D δ c) ≤ w 2 * max P J ^ 2 := by
  have he := scaled_wigner_determinant_valuation_bound D w δ hap η hη hD c N _ hN hP 2
  obtain ⟨e, coroot_commutes_with_other_e⟩ : ∃ e, e = scaled_cross_difference D δ (η • c) 2 - η ^ 3 * scaled_cross_difference D δ c 2 := ⟨_, rfl⟩
  rw [← coroot_commutes_with_other_e] at he
  have hm : scaled_cross_difference D δ (η • c) 2 = η ^ 3 * scaled_cross_difference D δ c 2 + e := by rw [coroot_commutes_with_other_e]; ring
  have fiber_product_construction : (def_valuation_family_main_theorem_5 D δ (η • c) - η⁻¹ * def_valuation_family_main_theorem_5 D δ c) * (η ^ 7 * c 2 ^ 14) =
      c 0 ^ 7 * (2 * η ^ 3 * scaled_cross_difference D δ c 2 * e + e ^ 2) := by
    unfold def_valuation_family_main_theorem_5 diff_eighth_powers
    rw [hm]
    simp only [wigner_pair_scaling_homogeneity D η hD, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have boolean_component_weight := congrArg w fiber_product_construction
  rw [w.map_mul, w.map_mul, w.map_mul, w.map_pow, w.map_pow, w.map_pow, hη, one_pow, one_mul,
    hc] at boolean_component_weight
  have hb := valuation_bound_quadratic_expression w h2 η (scaled_cross_difference D δ c 2) e hη N P J left_kernel_of_one_minus_eps he
  have hb' : w (c 0) ^ 7 * w (2 * η ^ 3 * scaled_cross_difference D δ c 2 * e + e ^ 2) ≤
      w 2 * max P J ^ 2 * N ^ 13 :=
    calc _ ≤ N ^ 7 * (w 2 * max P J ^ 2 * N ^ 6) := mul_le_mul' (pow_le_pow_left' (hN 0) 7) hb
      _ = w 2 * max P J ^ 2 * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  rw [← boolean_component_weight] at hb'
  exact valuation_power_cancellation_valuation_equivalence_properties 14 13 rfl valuation_bound_submodule_2 hb'

theorem valuation_max_approximation_identity {F : Type} [Field F] (w : Valuation F Γ) (N E : Γ) (x y u : F)
    (hu : w u = 1) (h : N * w (x - u * y) ≤ E) : max (N * w x) E = max (N * w y) E := by
  have hy : w (u * y) = w y := by rw [w.map_mul, hu, one_mul]
  rcases le_or_gt (N * w x) E with hx | hx
  · rcases le_or_gt (N * w y) E with hy' | hy'
    · rw [max_eq_right hx, max_eq_right hy']
    · have hlt : w (x - u * y) < w (u * y) := by
        by_contra hc
        push_neg at hc
        rw [hy] at hc
        exact absurd (le_trans (mul_le_mul' le_rfl hc) h) (not_le.mpr hy')
      have := w.map_eq_of_sub_lt (x := u * y) (y := x) hlt
      rw [this, hy] at hx
      exact absurd hx (not_le.mpr hy')
  · have hlt : w (u * y - x) < w x := by
      rw [w.map_sub_swap]
      by_contra hc
      push_neg at hc
      exact absurd (le_trans (mul_le_mul' le_rfl hc) h) (not_le.mpr hx)
    have := w.map_eq_of_sub_lt hlt
    rw [hy] at this
    rw [this]

theorem wigner_max_invariance_under_scaling {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : approximation_sequence 2 w δ) (b : Fin 4 → F)
    (kernel_nonzero_3 : ∀ j, b j ≠ 0) (y : K) (hy : y ^ 8 = -1)
    (h1 : w (b 0) ≠ norm_sup w b → w (b 2) ≠ norm_sup w b → w (b 1) = norm_sup w b) :
    max (Le_one_valuation_le_one D w δ (algebraMap K F y • b)) (w 2 * max (pair_sup D w b) (def_valuation_family_main_theorem_8 D w δ b) ^ 2) =
      max (Le_one_valuation_le_one D w δ b) (w 2 * max (pair_sup D w b) (def_valuation_family_main_theorem_8 D w δ b) ^ 2) := by
  have h_divisor_bound : algebraMap K F y ^ 8 = -1 := by rw [← map_pow, hy, map_neg, map_one]
  have hη : w (algebraMap K F y) = 1 := valuation_of_8th_root_neg_one w h_divisor_bound
  have h_cc_nonzero : algebraMap K F y ≠ 0 := fun h => by
    rw [h, w.map_zero] at hη; exact zero_ne_one hη
  have hD : D (algebraMap K F y) = 0 := D.map_algebraMap y
  have hu : w (algebraMap K F y)⁻¹ = 1 := by rw [w.map_inv, hη, inv_one]
  have h2' : w 2 ≤ 1 := h2.le
  have hw : ∀ i, w ((algebraMap K F y • b) i) = w (b i) := fun i => by
    rw [Pi.smul_apply, smul_eq_mul, w.map_mul, hη, one_mul]
  have hnA : norm_sup w (algebraMap K F y • b) = norm_sup w b := by simp only [norm_sup, hw]
  have valuation_bound_submodule_2 : norm_sup w b ≠ 0 := (norm_positive_when_first_nonzero w b (kernel_nonzero_3 0)).ne'
  have hN : ∀ i, w (b i) ≤ norm_sup w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have hP : ∀ i j, w (pairwise_wronskian D b i j) ≤ pair_sup D w b * norm_sup w b ^ 2 := by
    intro i j
    rw [pair_sup, div_mul_cancel₀ _ (pow_ne_zero 2 valuation_bound_submodule_2)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2))
      (Finset.mem_univ (i, j))
  have left_kernel_of_one_minus_eps : ∀ k, w (scaled_cross_difference D δ b k) ≤ def_valuation_family_main_theorem_8 D w δ b * norm_sup w b ^ 3 := by
    intro k
    have h := Finset.le_sup (f := extended_model D w δ b) (Finset.mem_univ k)
    have e : w (scaled_cross_difference D δ b k) = extended_model D w δ b k * norm_sup w b ^ 3 := by
      rw [extended_model, div_mul_cancel₀ _ (pow_ne_zero 3 valuation_bound_submodule_2)]
    rw [e]
    exact mul_le_mul' h le_rfl
  unfold Le_one_valuation_le_one
  rw [hnA, hw 0, hw 2]
  by_cases h0 : w (b 0) = norm_sup w b
  · rw [if_pos h0, if_pos h0]
    exact valuation_max_approximation_identity w _ _ _ _ _ hu
      (index_zero_scaling_valuation_bound D w δ h2' hap _ hη h_cc_nonzero hD b _ _ _ valuation_bound_submodule_2 hN h0 (kernel_nonzero_3 0) hP (left_kernel_of_one_minus_eps 0))
  · rw [if_neg h0, if_neg h0]
    by_cases norm_inv_two_complex_le_one : w (b 2) = norm_sup w b
    · rw [if_pos norm_inv_two_complex_le_one, if_pos norm_inv_two_complex_le_one]
      exact valuation_max_approximation_identity w _ _ _ _ _ hu
        (index_two_scaling_valuation_bound D w δ h2' hap _ hη h_cc_nonzero hD b _ _ _ valuation_bound_submodule_2 hN norm_inv_two_complex_le_one (kernel_nonzero_3 2) hP (left_kernel_of_one_minus_eps 2))
    · rw [if_neg norm_inv_two_complex_le_one, if_neg norm_inv_two_complex_le_one]
      have hb1 := h1 h0 norm_inv_two_complex_le_one
      have hs : ![(algebraMap K F y • b) 0, (algebraMap K F y • b) 2,
          (algebraMap K F y • b) 1, (algebraMap K F y • b) 3] =
          algebraMap K F y • ![b 0, b 2, b 1, b 3] := by
        funext i
        fin_cases i <;> rfl
      rw [hs]
      have hs' : ∀ i, ![b 0, b 2, b 1, b 3] i = b (![0, 2, 1, 3] i) := by
        intro i
        fin_cases i <;> rfl
      have hsN : ∀ i, w (![b 0, b 2, b 1, b 3] i) ≤ norm_sup w b := fun i => by
        rw [hs']; exact hN _
      have hsP : ∀ i j, w (pairwise_wronskian D ![b 0, b 2, b 1, b 3] i j) ≤ pair_sup D w b * norm_sup w b ^ 2 := by
        intro i j
        simp only [pairwise_wronskian, hs']
        exact hP _ _
      have aeval_homogeneous_scaling_span_integrality_transcendence : scaled_cross_difference D δ ![b 0, b 2, b 1, b 3] 2 = scaled_cross_difference D δ b 1 := by
        simp only [scaled_cross_difference, wigner_determinant_cofactor_expansion]
        rfl
      exact valuation_max_approximation_identity w _ _ _ _ _ hu
        (index_two_scaling_valuation_bound D w δ h2' hap _ hη h_cc_nonzero hD _ _ _ _ valuation_bound_submodule_2 hsN hb1 (kernel_nonzero_3 1) hsP
          (aeval_homogeneous_scaling_span_integrality_transcendence ▸ left_kernel_of_one_minus_eps 1))

theorem wigner_max_invariance_eighth_power_sum {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : approximation_sequence 2 w δ) (b : Fin 4 → F)
    (kernel_nonzero_3 : ∀ j, b j ≠ 0) (y : K) (hy : y ^ 8 = -1)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    max (Le_one_valuation_le_one D w δ (algebraMap K F y • b)) (w 2 * max (pair_sup D w b) (def_valuation_family_main_theorem_8 D w δ b) ^ 2) =
      max (Le_one_valuation_le_one D w δ b) (w 2 * max (pair_sup D w b) (def_valuation_family_main_theorem_8 D w δ b) ^ 2) := by
  refine wigner_max_invariance_under_scaling D w δ h2 hap b kernel_nonzero_3 y hy fun h0 norm_inv_two_complex_le_one => ?_
  have hs' : ∀ i, ![b 0, b 2, b 1, b 3] i = b (![0, 2, 1, 3] i) := by
    intro i
    fin_cases i <;> rfl
  have hsA : norm_sup w ![b 0, b 2, b 1, b 3] = norm_sup w b := by
    apply le_antisymm
    · exact Finset.sup_le fun i _ => by
        rw [hs']
        exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ _)
    · refine Finset.sup_le fun i _ => ?_
      have h := fun j => Finset.le_sup (f := fun i => w (![b 0, b 2, b 1, b 3] i))
        (Finset.mem_univ j)
      fin_cases i
      · exact h 0
      · exact h 2
      · exact h 1
      · exact h 3
  have hq : ![b 0, b 2, b 1, b 3] 0 ^ 8 + ![b 0, b 2, b 1, b 3] 3 ^ 8 =
      ![b 0, b 2, b 1, b 3] 1 ^ 8 + ![b 0, b 2, b 1, b 3] 2 ^ 8 := by
    show b 0 ^ 8 + b 3 ^ 8 = b 2 ^ 8 + b 1 ^ 8
    rw [heq]
    ring
  have hc := valuation_max_achieved_by_c2 w ![b 0, b 2, b 1, b 3] hq (by rw [hsA]; exact h0)
    (by rw [hsA]; exact norm_inv_two_complex_le_one)
  rw [hsA] at hc
  exact hc

theorem wigner_max_invariance_eighth_power_sum_variant {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : approximation_sequence 2 w δ) (b : Fin 4 → F)
    (kernel_nonzero_3 : ∀ j, b j ≠ 0) (y : K) (hy : y ^ 8 = -1)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    max (Le_one_valuation_le_one D w δ (algebraMap K F y • b)) (w 2 * max (pair_sup D w b) (def_valuation_family_main_theorem_8 D w δ b) ^ 2) =
      max (Le_one_valuation_le_one D w δ b) (w 2 * max (pair_sup D w b) (def_valuation_family_main_theorem_8 D w δ b) ^ 2) :=
  wigner_max_invariance_eighth_power_sum D w δ h2 hap b kernel_nonzero_3 y hy heq

theorem sup_invariance_under_bijection {ι κ : Type} [Fintype ι] [Fintype κ] (f : ι → Γ) (g : κ → Γ)
    (h1 : ∀ i, ∃ j, f i = g j) (h2 : ∀ j, ∃ i, g j = f i) :
    Finset.univ.sup f = Finset.univ.sup g := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    obtain ⟨j, hj⟩ := h1 i
    rw [hj]
    exact Finset.le_sup (Finset.mem_univ j)
  · refine Finset.sup_le fun j _ => ?_
    obtain ⟨i, hi⟩ := h2 j
    rw [hi]
    exact Finset.le_sup (Finset.mem_univ i)

theorem wigner_quantities_invariant_under_reindexing {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c c' : Fin 4 → F)
    (p : Fin 4 → Fin 4) (hp : Function.Surjective p) (hc : ∀ i, c' i = c (p i))
    (hm : ∀ k, w (scaled_cross_difference D δ c' k) = w (scaled_cross_difference D δ c (p k))) :
    norm_sup w c' = norm_sup w c ∧ pair_sup D w c' = pair_sup D w c ∧ def_valuation_family_main_theorem_8 D w δ c' = def_valuation_family_main_theorem_8 D w δ c := by
  have hN : norm_sup w c' = norm_sup w c := by
    unfold norm_sup
    exact sup_invariance_under_bijection _ _ (fun i => ⟨p i, by rw [hc]⟩)
      (fun j => by obtain ⟨i, rfl⟩ := hp j; exact ⟨i, by rw [hc]⟩)
  refine ⟨hN, ?_, ?_⟩
  · unfold pair_sup
    rw [hN]
    congr 1
    exact sup_invariance_under_bijection _ _ (fun q => ⟨(p q.1, p q.2), by simp only [pairwise_wronskian, hc]⟩)
      (fun q => by
        obtain ⟨i, hi⟩ := hp q.1
        obtain ⟨j, hj⟩ := hp q.2
        exact ⟨(i, j), by simp only [pairwise_wronskian, hc, hi, hj]⟩)
  · unfold def_valuation_family_main_theorem_8
    exact sup_invariance_under_bijection _ _ (fun k => ⟨p k, by simp only [extended_model, hm, hN]⟩)
      (fun k => by obtain ⟨i, rfl⟩ := hp k; exact ⟨i, by simp only [extended_model, hm, hN]⟩)

theorem permutation_invariance_of_three_valuation_quantities {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) :
    (∀ k, norm_sup w (four_permutations k c) = norm_sup w c ∧ pair_sup D w (four_permutations k c) = pair_sup D w c ∧
      def_valuation_family_main_theorem_8 D w δ (four_permutations k c) = def_valuation_family_main_theorem_8 D w δ c) ∧
    (norm_sup w ![c 0, c 2, c 1, c 3] = norm_sup w c ∧ pair_sup D w ![c 0, c 2, c 1, c 3] = pair_sup D w c ∧
      def_valuation_family_main_theorem_8 D w δ ![c 0, c 2, c 1, c 3] = def_valuation_family_main_theorem_8 D w δ c) := by
  refine ⟨fun k => ?_, ?_⟩
  · fin_cases k
    · exact ⟨rfl, rfl, rfl⟩
    · refine wigner_quantities_invariant_under_reindexing D w δ c _ ![1, 0, 3, 2] (by decide)
        (fun i => by fin_cases i <;> rfl) (fun k => ?_)
      fin_cases k <;> first
        | (congr 1; done)
        | (congr 1; rw [scaled_cross_difference, scaled_cross_difference]; congr 1
           simp [three_by_three_determinant_minor, four_permutations, swap_last_two, Matrix.det_fin_three, Fin.succAbove, Fin.lt_def,
             -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring1)
        | (rw [← Valuation.map_neg]; congr 1; rw [scaled_cross_difference, scaled_cross_difference, ← mul_neg]; congr 1
           simp [three_by_three_determinant_minor, four_permutations, swap_last_two, Matrix.det_fin_three, Fin.succAbove, Fin.lt_def,
             -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring1)
    · refine wigner_quantities_invariant_under_reindexing D w δ c _ ![2, 3, 0, 1] (by decide)
        (fun i => by fin_cases i <;> rfl) (fun k => ?_)
      fin_cases k <;> first
        | (congr 1; done)
        | (congr 1; rw [scaled_cross_difference, scaled_cross_difference]; congr 1
           simp [three_by_three_determinant_minor, four_permutations, swap_last_two, Matrix.det_fin_three, Fin.succAbove, Fin.lt_def,
             -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring1)
        | (rw [← Valuation.map_neg]; congr 1; rw [scaled_cross_difference, scaled_cross_difference, ← mul_neg]; congr 1
           simp [minor, four_permutations, swap_last_two, Matrix.det_fin_three, Fin.succAbove, Fin.lt_def,
             -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring1)
    · refine wigner_quantities_invariant_under_reindexing D w δ c _ ![3, 2, 1, 0] (by decide)
        (fun i => by fin_cases i <;> rfl) (fun k => ?_)
      fin_cases k <;> first
        | (congr 1; done)
        | (congr 1; rw [scaled_cross_difference, scaled_cross_difference]; congr 1
           simp [three_by_three_determinant_minor, four_permutations, swap_last_two, Matrix.det_fin_three, Fin.succAbove, Fin.lt_def,
             -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring1)
        | (rw [← Valuation.map_neg]; congr 1; rw [scaled_cross_difference, scaled_cross_difference, ← mul_neg]; congr 1
           simp [three_by_three_determinant_minor, four_permutations, swap_last_two, Matrix.det_fin_three, Fin.succAbove, Fin.lt_def,
             -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring1)
  · refine wigner_quantities_invariant_under_reindexing D w δ c _ ![0, 2, 1, 3] (by decide)
      (fun i => by fin_cases i <;> rfl) (fun k => ?_)
    fin_cases k <;> first
      | (congr 1; done)
      | (congr 1; rw [scaled_cross_difference, scaled_cross_difference]; congr 1
         simp [three_by_three_determinant_minor, Matrix.det_fin_three, Fin.succAbove, Fin.lt_def, -mul_eq_mul_left_iff,
         -mul_eq_mul_right_iff] <;> ring1)
      | (rw [← Valuation.map_neg]; congr 1; rw [scaled_cross_difference, scaled_cross_difference, ← mul_neg]; congr 1
         simp [three_by_three_determinant_minor, Matrix.det_fin_three, Fin.succAbove, Fin.lt_def, -mul_eq_mul_left_iff,
         -mul_eq_mul_right_iff] <;> ring1)

theorem valuation_square_lt_one_implies_lt_one {F : Type} [Field F] (w : Valuation F Γ) {x : F} (h : w (x ^ 2) < 1) :
    w x < 1 := by
  by_contra hc
  push Not at hc
  exact absurd h (not_lt.mpr (by rw [w.map_pow]; exact one_le_pow₀ hc))

theorem valuation_zeta_minus_one_lt_one {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {ζ : F}
    (hζ : ζ ^ 8 = -1) : w (ζ - 1) < 1 := by
  have h1 := valuation_of_8th_root_neg_one w hζ
  have e2 : ∀ n : ℕ, w (2 * ζ ^ n) < 1 := fun n => by
    rw [w.map_mul, w.map_pow, h1, one_pow, mul_one]; exact h2
  have a_le_t_minus_invR_times_J_with_Q : w (ζ ^ 4 + 1) < 1 := valuation_square_lt_one_implies_lt_one w (by
    have e : (ζ ^ 4 + 1) ^ 2 = 2 * ζ ^ 4 := by linear_combination hζ
    rw [e]; exact e2 4)
  have a2 : w (ζ ^ 2 + 1) < 1 := valuation_square_lt_one_implies_lt_one w (by
    have e : (ζ ^ 2 + 1) ^ 2 = (ζ ^ 4 + 1) + 2 * ζ ^ 2 := by ring
    rw [e]; exact w.map_add_lt a_le_t_minus_invR_times_J_with_Q (e2 2))
  exact valuation_square_lt_one_implies_lt_one w (by
    have e : (ζ - 1) ^ 2 = (ζ ^ 2 + 1) - 2 * ζ ^ 1 := by ring
    rw [e]; exact w.map_sub_lt a2 (e2 1))

theorem valuation_delta_neg_two_le_two {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : approximation_sequence 2 w δ) : w (δ (-2)) ≤ w 2 := by
  have hm1 : w (-1 : F) = 1 := by rw [w.map_neg, w.map_one]
  have blocks_eq : w 2 * w 2 ≤ w 2 := mul_le_of_le_one_left' h2.le
  have a1 := hap.mul 1 1
  have a2 := hap.mul (-1) (-1)
  have a3 := hap.mul (-1) 2
  have a_le_t_minus_invR_times_J_with_Q := hap.prime
  simp only [Nat.cast_ofNat, w.map_one, hm1, mul_one] at a1 a2 a3 a_le_t_minus_invR_times_J_with_Q
  rw [one_mul] at a3
  have e : δ (-2) = (δ ((-1) * 2) - (-1) * δ 2 - 2 * δ (-1)) - (δ 2 - 2) - 2 +
      (δ ((-1) * (-1)) - (-1) * δ (-1) - (-1) * δ (-1)) + (δ 1 - 1 * δ 1 - 1 * δ 1) := by
    rw [show ((-1 : F) * 2) = -2 by norm_num, show ((-1 : F) * (-1)) = 1 by norm_num]
    ring
  rw [e]
  refine w.map_add_le (w.map_add_le (w.map_sub_le (w.map_sub_le (a3.trans blocks_eq)
    (a_le_t_minus_invR_times_J_with_Q.trans blocks_eq)) le_rfl) a2) a1

theorem valuation_four_delta_zeta_le_one (hR : uniform_shift_bound_section_bundle_quotient) (K : Type) {F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : approximation_sequence 2 w δ) {ζ : F} (hζ : ζ ^ 8 = -1) : w (4 * δ ζ) ≤ 1 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h1 := valuation_of_8th_root_neg_one w hζ
  have exists_lift_with_decomposition : w 2 ≠ 0 := (w.ne_zero_iff).mpr two_ne_zero
  have valuation_compat := (hR K F w δ h2 hap).2 ζ (valuation_zeta_minus_one_lt_one w h2 hζ)
  rw [hζ, show (-1 : F) - 1 = -2 by norm_num] at valuation_compat
  have hA : w (δ (-2) / 2) ≤ 1 := by
    rw [w.map_div, div_le_one₀ (zero_lt_iff.mpr exists_lift_with_decomposition)]; exact valuation_delta_neg_two_le_two w δ h2 hap
  have hB : w (ζ ^ 4 - 1) ≤ 1 :=
    w.map_sub_le (by rw [w.map_pow, h1, one_pow]) (by rw [w.map_one])
  have spectrum_map_comp : w (2 * (ζ ^ 2 - 1)) ≤ 1 := by
    rw [w.map_mul]
    exact mul_le_one' h2.le (w.map_sub_le (by rw [w.map_pow, h1, one_pow]) (by rw [w.map_one]))
  have implication_chain : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, w.map_mul]; exact mul_le_one' h2.le h2.le
  have valuation_bound_8 : w (-2 : F) ≤ 1 := by rw [w.map_neg]; exact h2.le
  have hC := valuation_compat.trans (max_le spectrum_map_comp (max_le implication_chain valuation_bound_8))
  have e : 4 * ζ ^ 7 * δ ζ =
      δ (-2) / 2 - (ζ ^ 4 - 1) - (δ (-2) / 2 - 4 * ζ ^ 7 * δ ζ - (ζ ^ 4 - 1)) := by ring
  have h7 : w (4 * ζ ^ 7 * δ ζ) = w (4 * δ ζ) := by
    rw [show 4 * ζ ^ 7 * δ ζ = ζ ^ 7 * (4 * δ ζ) by ring, w.map_mul, w.map_pow, h1, one_pow,
      one_mul]
  rw [← h7, e]
  exact w.map_sub_le (w.map_sub_le hA hB) hC

theorem valuation_four_delta_product_le_x {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : approximation_sequence 2 w δ) {ζ : F} (hζ : ζ ^ 8 = -1) (h4 : w (4 * δ ζ) ≤ 1) (x : F) :
    w (4 * (δ (ζ * x) - ζ * δ x)) ≤ w x := by
  have h1 := valuation_of_8th_root_neg_one w hζ
  have hm := hap.mul ζ x
  simp only [Nat.cast_ofNat, h1, one_mul] at hm
  have h_lift_decomposition : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, w.map_mul]; exact mul_le_one' h2.le h2.le
  have e : 4 * (δ (ζ * x) - ζ * δ x) =
      x * (4 * δ ζ) + 4 * (δ (ζ * x) - ζ * δ x - x * δ ζ) := by ring
  rw [e]
  refine w.map_add_le ?_ ?_
  · rw [w.map_mul]; exact mul_le_of_le_one_right' h4
  · rw [w.map_mul]
    calc w 4 * w (δ (ζ * x) - ζ * δ x - x * δ ζ) ≤ 1 * (w 2 * w x) := mul_le_mul' h_lift_decomposition hm
      _ ≤ w x := by rw [one_mul]; exact mul_le_of_le_one_left' h2.le

theorem valuation_linear_combination_bound_valuation_equivalence_properties {F : Type} [Field F] (w : Valuation F Γ) {u X A P B Q : F} {N M : Γ}
    (hu : w u = 1) (hA : w A ≤ N) (hP : w P ≤ M) (hB : w B ≤ N) (hQ : w Q ≤ M) :
    w (u * X + A * P + B * Q) ≤ max (w X) (N * M) := by
  refine w.map_add_le (w.map_add_le ?_ ?_) ?_
  · rw [w.map_mul, hu, one_mul]; exact le_max_left _ _
  · rw [w.map_mul]; exact (mul_le_mul' hA hP).trans (le_max_right _ _)
  · rw [w.map_mul]; exact (mul_le_mul' hB hQ).trans (le_max_right _ _)

theorem existence_of_index_with_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (kernel_nonzero_3 : c 0 ≠ 0) {ζ : F} (hζ : ζ ^ 8 = -1)
    (hD : D ζ = 0) (hg : ∀ x, w (4 * (δ (ζ * x) - ζ * δ x)) ≤ w x) (k : Fin 4) :
    ∃ k', w (scaled_cross_difference D δ (flat_case_split ζ 2 c) k) ≤
      max (w (scaled_cross_difference D δ c k')) (norm_sup w c * (pair_sup D w c * norm_sup w c ^ 2)) := by
  have h1 := valuation_of_8th_root_neg_one w hζ
  have intertwining_structured_decomposition_partition_3 : ∀ i j, w (pairwise_wronskian D c i j) ≤ pair_sup D w c * norm_sup w c ^ 2 := by
    intro i j
    have hN2 : norm_sup w c ^ 2 ≠ 0 := pow_ne_zero 2 (norm_positive_when_first_nonzero w c kernel_nonzero_3).ne'
    unfold pair_sup
    rw [div_mul_cancel₀ _ hN2]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D c q.1 q.2)) (Finset.mem_univ (i, j))
  have hz : ∀ i j, w (ζ * pairwise_wronskian D c i j) ≤ pair_sup D w c * norm_sup w c ^ 2 := fun i j => by
    rw [w.map_mul, h1, one_mul]; exact intertwining_structured_decomposition_partition_3 i j
  have h_z_eq_neg_sum : ∀ i j, w (-(ζ * pairwise_wronskian D c i j)) ≤ pair_sup D w c * norm_sup w c ^ 2 := fun i j => by
    rw [w.map_neg]; exact hz i j
  have hn : ∀ i j, w (-pairwise_wronskian D c i j) ≤ pair_sup D w c * norm_sup w c ^ 2 := fun i j => by
    rw [w.map_neg]; exact intertwining_structured_decomposition_partition_3 i j
  have hG : ∀ i, w (4 * (δ (ζ * c i) - ζ * δ (c i))) ≤ norm_sup w c := fun i =>
    (hg (c i)).trans (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i))
  have h0 : w (0 : F) ≤ norm_sup w c := by rw [w.map_zero]; exact zero_le
  have h_val_bound_25 : w (0 : F) ≤ pair_sup D w c * norm_sup w c ^ 2 := by rw [w.map_zero]; exact zero_le
  have hu1 : w (-ζ) = 1 := by rw [w.map_neg, h1]
  have hu2 : w (-ζ ^ 2) = 1 := by rw [w.map_neg, w.map_pow, h1, one_pow]
  have hL : ∀ x, D (ζ * x) = ζ * D x := fun x => by
    rw [D.leibniz, hD, smul_zero, add_zero, smul_eq_mul]
  fin_cases k
  · refine ⟨0, ?_⟩
    have e : scaled_cross_difference D δ (flat_case_split ζ 2 c) 0 = (-ζ ^ 2) * scaled_cross_difference D δ c 0 +
        (4 * (δ (ζ * c 3) - ζ * δ (c 3))) * (ζ * pairwise_wronskian D c 2 1) +
        (4 * (δ (ζ * c 1) - ζ * δ (c 1))) * (ζ * pairwise_wronskian D c 3 2) := by
      simp [scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three, flat_case_split, pairwise_wronskian, hL, Fin.succAbove]
      ring
    exact (congrArg w e).le.trans (valuation_linear_combination_bound_valuation_equivalence_properties w hu2 (hG 3) (hz 2 1) (hG 1) (hz 3 2))
  · refine ⟨3, ?_⟩
    have e : scaled_cross_difference D δ (flat_case_split ζ 2 c) 1 = (-ζ) * scaled_cross_difference D δ c 3 +
        (4 * (δ (ζ * c 1) - ζ * δ (c 1))) * pairwise_wronskian D c 0 2 + 0 * 0 := by
      simp [scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three, flat_case_split, pairwise_wronskian, hL, Fin.succAbove]
      ring
    exact (congrArg w e).le.trans (valuation_linear_combination_bound_valuation_equivalence_properties w hu1 (hG 1) (intertwining_structured_decomposition_partition_3 0 2) h0 h_val_bound_25)
  · refine ⟨2, ?_⟩
    have e : scaled_cross_difference D δ (flat_case_split ζ 2 c) 2 = (-ζ ^ 2) * scaled_cross_difference D δ c 2 +
        (4 * (δ (ζ * c 3) - ζ * δ (c 3))) * (-(ζ * pairwise_wronskian D c 0 1)) +
        (4 * (δ (ζ * c 1) - ζ * δ (c 1))) * (ζ * pairwise_wronskian D c 0 3) := by
      simp [scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three, flat_case_split, pairwise_wronskian, hL, Fin.succAbove]
      ring
    exact (congrArg w e).le.trans (valuation_linear_combination_bound_valuation_equivalence_properties w hu2 (hG 3) (h_z_eq_neg_sum 0 1) (hG 1) (hz 0 3))
  · refine ⟨1, ?_⟩
    have e : scaled_cross_difference D δ (flat_case_split ζ 2 c) 3 = (-ζ) * scaled_cross_difference D δ c 1 +
        (4 * (δ (ζ * c 3) - ζ * δ (c 3))) * (-pairwise_wronskian D c 0 2) + 0 * 0 := by
      simp [scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three, flat_case_split, pairwise_wronskian, hL, Fin.succAbove]
      ring
    exact (congrArg w e).le.trans (valuation_linear_combination_bound_valuation_equivalence_properties w hu1 (hG 3) (hn 0 2) h0 h_val_bound_25)

theorem norm_and_bound_invariance_under_scalar_mult (hR : uniform_shift_bound_section_bundle_quotient) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : approximation_sequence 2 w δ) (c : Fin 4 → F) (kernel_nonzero_3 : ∀ j, c j ≠ 0) (y : K) (hy : y ^ 8 = -1) :
    norm_sup w (flat_case_split (algebraMap K F y) 2 c) = norm_sup w c ∧
      max (pair_sup D w (flat_case_split (algebraMap K F y) 2 c)) (def_valuation_family_main_theorem_8 D w δ (flat_case_split (algebraMap K F y) 2 c)) ≤
        max (pair_sup D w c) (def_valuation_family_main_theorem_8 D w δ c) := by
  have hζ : (algebraMap K F y) ^ 8 = -1 := by rw [← map_pow, hy, map_neg, map_one]
  have hD : D (algebraMap K F y) = 0 := D.map_algebraMap y
  have hch : flat_case_split (algebraMap K F y) 2 c = permuted_b c (algebraMap K F y) (2, false) := by
    simp [permuted_b, conditional_swap]
  have hN : norm_sup w (flat_case_split (algebraMap K F y) 2 c) = norm_sup w c := by
    rw [hch]; exact norm_preserved_under_transform w c hζ (2, false)
  refine ⟨hN, ?_⟩
  rw [hch, derivation_valuation_preserved_under_transform D w c hζ hD, ← hch]
  refine max_le (le_max_left _ _) (Finset.sup_le fun k _ => ?_)
  have h4 := valuation_four_delta_zeta_le_one hR K w δ h2 hap hζ
  have hpos := norm_positive_when_first_nonzero w c (kernel_nonzero_3 0)
  have hp3 : 0 < norm_sup w c ^ 3 := zero_lt_iff.mpr (pow_ne_zero 3 hpos.ne')
  obtain ⟨k', hk⟩ :=
    existence_of_index_with_valuation_bound D w δ c (kernel_nonzero_3 0) hζ hD (valuation_four_delta_product_le_x w δ h2 hap hζ h4) k
  unfold extended_model
  rw [hN, div_le_iff₀ hp3]
  refine hk.trans (max_le ?_ ?_)
  · have hj : extended_model D w δ c k' ≤ def_valuation_family_main_theorem_8 D w δ c := Finset.le_sup (f := extended_model D w δ c) (Finset.mem_univ k')
    unfold extended_model at hj
    rw [div_le_iff₀ hp3] at hj
    exact hj.trans (mul_le_mul' (le_max_right _ _) le_rfl)
  · have ratio_bilinear_derivation_difference : norm_sup w c * (pair_sup D w c * norm_sup w c ^ 2) = pair_sup D w c * norm_sup w c ^ 3 := by
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    rw [ratio_bilinear_derivation_difference]; exact mul_le_mul' (le_max_left _ _) le_rfl

theorem valuation_eighth_power_sum_balance {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hx : w x ≤ N) (hy : w y ≤ N) (h : w (x ^ 8 + y ^ 8) < N ^ 8) : (w x = N ↔ w y = N) := by
  constructor
  · intro h_alpha_coord_eq
    by_contra h_10
    have hlt : w (y ^ 8) < w (x ^ 8) := by
      rw [w.map_pow, w.map_pow, h_alpha_coord_eq]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne hy h_10) zero_le (by norm_num)
    rw [w.map_add_eq_of_lt_left hlt, w.map_pow, h_alpha_coord_eq] at h
    exact lt_irrefl _ h
  · intro h_10
    by_contra h_alpha_coord_eq
    have hlt : w (x ^ 8) < w (y ^ 8) := by
      rw [w.map_pow, w.map_pow, h_10]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne hx h_alpha_coord_eq) zero_le (by norm_num)
    rw [w.map_add_eq_of_lt_right hlt, w.map_pow, h_10] at h
    exact lt_irrefl _ h

theorem valuation_of_transformed_element_lt_one {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) {ζ : F}
    (hζ : ζ ^ 8 = -1) (ha : ∀ i, a i ≠ 0) (q : Fin 3 × Bool)
    (h0 : w (a (fin4_permutation_table q 0)) < norm_sup w a) (h1 : w (a (fin4_permutation_table q 1)) < norm_sup w a) :
    term_qmmesj w (permuted_b a ζ q) < 1 := by
  unfold term_qmmesj
  rw [div_lt_one₀ (norm_positive_when_first_nonzero w _ (transformed_entry_nonzero a hζ ha q 0)), max_lt_iff,
    valuation_preserved_under_transform w a hζ, valuation_preserved_under_transform w a hζ, norm_preserved_under_transform w a hζ]
  exact ⟨h0, h1⟩

theorem polynomial_identity_for_transformed_eighth_power_element {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (a : Fin 4 → F) {ζ : F} (hζ : ζ ^ 8 = -1) (hs : sub_equiv_inductive D a) (s : Bool) :
    diff_eighth_powers (permuted_b a ζ (2, s)) = a 0 ^ 8 + a 3 ^ 8 := by
  cases s
  · simp [permuted_b, conditional_swap, flat_case_split, diff_eighth_powers]
    linear_combination (-(a 3 ^ 8)) * hζ
  · simp [permuted_b, conditional_swap, flat_case_split, swap_last_two, diff_eighth_powers]
    linear_combination (-(a 1 ^ 8)) * hζ - hs.eq

theorem not_both_transformed_entries_below_norm {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hs : sub_equiv_inductive D a)
    (s : Bool) (hq : def_valuation_family_main_theorem_9 D w δ (permuted_b a ζ (2, s))) (k : Fin 4) :
    ¬ (w (four_permutations k a 0) ≠ norm_sup w a ∧ w (four_permutations k a 2) ≠ norm_sup w a) := by
  have hle : ∀ i, w (a i) ≤ norm_sup w a := fun i =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  obtain ⟨drop_first_var_aeval, -, hk⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (a i))
  have hk' : norm_sup w a = w (a drop_first_var_aeval) := hk
  have key : ¬ (w (a 0) ≠ norm_sup w a ∧ w (a 2) ≠ norm_sup w a) ∧
      ¬ (w (a 1) ≠ norm_sup w a ∧ w (a 3) ≠ norm_sup w a) := by
    unfold def_valuation_family_main_theorem_9 at hq
    split_ifs at hq with hem
    · have kernel_nonzero_3 : ∀ c : Fin 3 × Bool, c ≠ (2, s) → ¬ term_qmmesj w (permuted_b a ζ c) < 1 :=
        fun c hc h => hc (unique_small_transformed_vector_index w a ζ hζ hs c (2, s) h hem)
      constructor
      · rintro ⟨h0, h2⟩
        exact kernel_nonzero_3 (1, false) (by cases s <;> decide)
          (valuation_of_transformed_element_lt_one w a hζ hs.ne (1, false) (lt_of_le_of_ne (hle 0) h0)
            (lt_of_le_of_ne (hle 2) h2))
      · rintro ⟨h1, h3⟩
        exact kernel_nonzero_3 (1, true) (by cases s <;> decide)
          (valuation_of_transformed_element_lt_one w a hζ hs.ne (1, true) (lt_of_le_of_ne (hle 1) h1)
            (lt_of_le_of_ne (hle 3) h3))
    · obtain ⟨-, hnb, -, -⟩ := hq
      have hpos := norm_positive_when_first_nonzero w _ (transformed_entry_nonzero a hζ hs.ne (2, s) 0)
      unfold term_ajacic at hnb
      rw [div_lt_one₀ (pow_pos hpos 8), polynomial_identity_for_transformed_eighth_power_element a hζ hs s,
        norm_preserved_under_transform w a hζ] at hnb
      have h_nb : w (a 1 ^ 8 + a 2 ^ 8) < norm_sup w a ^ 8 := by rw [← hs.eq]; exact hnb
      have h_linear_rel := valuation_eighth_power_sum_balance w _ _ _ (hle 0) (hle 3) hnb
      have h_off_diag_zero := valuation_eighth_power_sum_balance w _ _ _ (hle 1) (hle 2) h_nb
      have cubic_diophantine_bound_for_helper_fn : ¬ (w (a 0) ≠ norm_sup w a ∧ w (a 1) ≠ norm_sup w a ∧ w (a 2) ≠ norm_sup w a ∧
          w (a 3) ≠ norm_sup w a) := by
        rintro ⟨h0, h1, h2, h3⟩
        fin_cases drop_first_var_aeval
        · exact h0 hk'.symm
        · exact h1 hk'.symm
        · exact h2 hk'.symm
        · exact h3 hk'.symm
      constructor
      · rintro ⟨h0, h2⟩
        exact cubic_diophantine_bound_for_helper_fn ⟨h0, fun h => h2 (h_off_diag_zero.mp h), h2, fun h => h0 (h_linear_rel.mpr h)⟩
      · rintro ⟨h1, h3⟩
        exact cubic_diophantine_bound_for_helper_fn ⟨fun h => h3 (h_linear_rel.mp h), h1, fun h => h1 (h_off_diag_zero.mpr h), h3⟩
  rintro ⟨hA, hB⟩
  fin_cases k
  · exact key.1 ⟨by simpa [four_permutations] using hA, by simpa [four_permutations] using hB⟩
  · exact key.2 ⟨by simpa [four_permutations] using hA, by simpa [four_permutations] using hB⟩
  · exact key.1 ⟨by simpa [four_permutations, swap_last_two] using hB, by simpa [four_permutations, swap_last_two] using hA⟩
  · exact key.2 ⟨by simpa [four_permutations] using hB, by simpa [four_permutations] using hA⟩

theorem max_valuation_equality_via_approximation {F : Type} [Field F] (w : Valuation F Γ) (N E : Γ) (x y u : F)
    (hu : w u = 1) (h : N * w (x - u * y) ≤ E) : max (N * w x) E = max (N * w y) E := by
  have hy : w (u * y) = w y := by rw [w.map_mul, hu, one_mul]
  rcases le_or_gt (N * w x) E with hx | hx
  · rcases le_or_gt (N * w y) E with hy' | hy'
    · rw [max_eq_right hx, max_eq_right hy']
    · have hlt : w (x - u * y) < w (u * y) := by
        by_contra hc
        push_neg at hc
        rw [hy] at hc
        exact absurd (le_trans (mul_le_mul' le_rfl hc) h) (not_le.mpr hy')
      have := w.map_eq_of_sub_lt (x := u * y) (y := x) hlt
      rw [this, hy] at hx
      exact absurd hx (not_le.mpr hy')
  · have hlt : w (u * y - x) < w x := by
      rw [w.map_sub_swap]
      by_contra hc
      push_neg at hc
      exact absurd (le_trans (mul_le_mul' le_rfl hc) h) (not_le.mpr hx)
    have := w.map_eq_of_sub_lt hlt
    rw [hy] at this
    rw [this]

theorem max_monotone_substitution {x y E E' : Γ} (h : max x E' = max y E') (hE : E' ≤ E) :
    max x E = max y E := by
  have e : ∀ t : Γ, max t E = max (max t E') E := fun t => by rw [max_assoc, max_eq_right hE]
  rw [e x, h, ← e y]

theorem sup_equality_via_bijective_reindexing (f g : Fin 4 → Γ) (π : Fin 4 → Fin 4) (hπ : Function.Bijective π)
    (E : Γ) (h : ∀ k, max (f k) E = max (g (π k)) E) :
    max (Finset.univ.sup f) E = max (Finset.univ.sup g) E := by
  apply le_antisymm
  · refine max_le (Finset.sup_le fun k _ => ?_) (le_max_right _ _)
    calc f k ≤ max (f k) E := le_max_left _ _
      _ = max (g (π k)) E := h k
      _ ≤ _ := max_le_max (Finset.le_sup (f := g) (Finset.mem_univ _)) le_rfl
  · refine max_le (Finset.sup_le fun j _ => ?_) (le_max_right _ _)
    obtain ⟨k, rfl⟩ := hπ.2 j
    calc g (π k) ≤ max (g (π k)) E := le_max_left _ _
      _ = max (f k) E := (h k).symm
      _ ≤ _ := max_le_max (Finset.le_sup (f := f) (Finset.mem_univ _)) le_rfl

theorem max_val_eq_of_max_eq {x y E c : Γ} (h : max x E = max y E) (hc : c ≠ 0) (hE : log_cubed_bound E ≤ log_cubed_bound c) :
    log_cubed_bound (max x c) = log_cubed_bound (max y c) := by
  have key : ∀ t : Γ, t ≤ E → log_cubed_bound (max t c) = log_cubed_bound c := fun t ht => by
    by_cases height_of_finite_family_nonneg : t = 0
    · rw [height_of_finite_family_nonneg, max_eq_right zero_le]
    · rw [valuation_max_valuation_equivalence_properties height_of_finite_family_nonneg hc]
      exact max_eq_right (le_trans (valuation_monotone_valuation_equivalence_properties height_of_finite_family_nonneg ht) hE)
  rcases le_total x E with hx | hx
  · have hy : y ≤ E := by
      have := le_max_left y E
      rwa [← h, max_eq_right hx] at this
    rw [key x hx, key y hy]
  · rcases le_total y E with hy | hy
    · have hx' : x ≤ E := by
        have := le_max_left x E
        rwa [h, max_eq_right hy] at this
      rw [key x hx', key y hy]
    · rw [max_eq_left hx, max_eq_left hy] at h
      rw [h]

theorem dft8_preserves_eighth_power_sum {F : Type} [Field F] (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (k : Fin 4) :
    four_permutations k a 0 ^ 8 + four_permutations k a 3 ^ 8 = four_permutations k a 1 ^ 8 + four_permutations k a 2 ^ 8 := by
  fin_cases k <;> simp [four_permutations, swap_last_two] <;>
    first | linear_combination heq | linear_combination -heq

theorem dft_nonzero_of_nonzero {F : Type} [Field F] (a : Fin 4 → F) (kernel_nonzero_3 : ∀ j, a j ≠ 0)
    (k j : Fin 4) : four_permutations k a j ≠ 0 := by
  fin_cases k <;> fin_cases j <;> simp [four_permutations, swap_last_two, kernel_nonzero_3]

theorem permute_swap_12 {F : Type} [Field F] (ζ : F) (c : Fin 4 → F) :
    flat_case_split ζ 1 c = ![c 0, c 2, c 1, c 3] := by
  simp [flat_case_split]

theorem dft_commutes_with_permute_1 {F : Type} [Field F] (ζ : F) (a : Fin 4 → F) (k : Fin 4) :
    four_permutations k (flat_case_split ζ 1 a) = flat_case_split ζ 1 (four_permutations (![0, 2, 1, 3] k) a) := by
  fin_cases k <;> funext j <;> fin_cases j <;> simp [four_permutations, flat_case_split, swap_last_two]

theorem dft_permute_2_interaction {F : Type} [Field F] (ζ : F) (hζ : ζ ≠ 0) (a : Fin 4 → F) :
    four_permutations 0 (flat_case_split ζ 2 a) = flat_case_split ζ 2 (four_permutations 0 a) ∧
    four_permutations 1 (flat_case_split ζ 2 a) = ζ • flat_case_split ζ⁻¹ 2 (four_permutations 3 a) ∧
    four_permutations 2 (flat_case_split ζ 2 a) = flat_case_split ζ 2 (four_permutations 2 a) ∧
    four_permutations 3 (flat_case_split ζ 2 a) = ζ • flat_case_split ζ⁻¹ 2 (four_permutations 1 a) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext j <;> fin_cases j <;>
    simp [four_permutations, flat_case_split, swap_last_two, hζ]

theorem vec4_cons_eq_id {F : Type} (c : Fin 4 → F) : ![c 0, c 1, c 2, c 3] = c := by
  funext j; fin_cases j <;> rfl

theorem valuation_bound_permute_1 (hR : uniform_shift_bound_section_bundle_quotient) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hap : approximation_sequence 2 w δ) (ζ : F) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (kernel_nonzero_3 : ∀ j, c j ≠ 0) :
    max (Le_one_valuation_le_one D w δ (flat_case_split ζ 1 c)) (w 2 * max (pair_sup D w c) (def_valuation_family_main_theorem_8 D w δ c) ^ 2) =
      max (Le_one_valuation_le_one D w δ c) (w 2 * max (pair_sup D w c) (def_valuation_family_main_theorem_8 D w δ c) ^ 2) := by
  rw [permute_swap_12]
  have hnA := (permutation_invariance_of_three_valuation_quantities D w δ c).2.1
  unfold Le_one_valuation_le_one
  rw [hnA]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, vec4_cons_eq_id]
  by_cases h0 : w (c 0) = norm_sup w c
  · rw [if_pos h0, if_pos h0, invariant_under_swap_12]
  · rw [if_neg h0, if_neg h0]
    by_cases h1 : w (c 1) = norm_sup w c
    · rw [if_pos h1]
      by_cases c_lt_two_pow : w (c 2) = norm_sup w c
      · rw [if_pos c_lt_two_pow]
        have hb := swap_difference_valuation_bound hR D w δ h2 hap c heq kernel_nonzero_3
          (lt_of_le_of_ne (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 0)) h0) h1 c_lt_two_pow
        refine max_valuation_equality_via_approximation w _ _ _ _ 1 w.map_one ?_
        rw [one_mul, w.map_sub_swap]
        exact hb
      · rw [if_neg c_lt_two_pow]
    · rw [if_neg h1, if_pos (valuation_max_achieved_by_c2 w c heq h0 h1)]

theorem valuation_bound_permute_2 (hR : uniform_shift_bound_section_bundle_quotient) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hap : approximation_sequence 2 w δ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (kernel_nonzero_3 : ∀ j, c j ≠ 0) (y : K)
    (hy : y ^ 8 = -1) (hx : ¬ (w (c 0) ≠ norm_sup w c ∧ w (c 2) ≠ norm_sup w c)) :
    max (Le_one_valuation_le_one D w δ (flat_case_split (algebraMap K F y) 2 c)) (w 2 * max (pair_sup D w c) (def_valuation_family_main_theorem_8 D w δ c) ^ 2) =
      max (Le_one_valuation_le_one D w δ c) (w 2 * max (pair_sup D w c) (def_valuation_family_main_theorem_8 D w δ c) ^ 2) := by
  obtain ⟨hnA, -⟩ := norm_and_bound_invariance_under_scalar_mult hR D w δ h2 hap c kernel_nonzero_3 y hy
  have corollary_Q : flat_case_split (algebraMap K F y) 2 c 0 = c 0 := by simp [flat_case_split]
  have hb2 : flat_case_split (algebraMap K F y) 2 c 2 = c 2 := by simp [flat_case_split]
  unfold Le_one_valuation_le_one
  rw [hnA, corollary_Q, hb2]
  by_cases h0 : w (c 0) = norm_sup w c
  · rw [if_pos h0, if_pos h0]
    obtain ⟨u, hu, hb⟩ := existence_of_unit_scaling_approximation hR D w δ h2 hap c heq kernel_nonzero_3 y hy h0
    exact max_valuation_equality_via_approximation w _ _ _ _ u hu hb
  · have c_lt_two_pow : w (c 2) = norm_sup w c := by
      by_contra h
      exact hx ⟨h0, h⟩
    rw [if_neg h0, if_neg h0, if_pos c_lt_two_pow, if_pos c_lt_two_pow]
    obtain ⟨u, hu, hb⟩ := eighth_power_sum_valuation_approximation hR D w δ h2 hap c heq kernel_nonzero_3 y hy
      (lt_of_le_of_ne (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 0)) h0) c_lt_two_pow
    exact max_valuation_equality_via_approximation w _ _ _ _ u hu hb

theorem valuation_bound_scaled_permute_2 (hR : uniform_shift_bound_section_bundle_quotient) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hap : approximation_sequence 2 w δ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (kernel_nonzero_3 : ∀ j, c j ≠ 0) (y y' : K)
    (hy : y ^ 8 = -1) (hy' : y' ^ 8 = -1) (hx : ¬ (w (c 0) ≠ norm_sup w c ∧ w (c 2) ≠ norm_sup w c)) :
    max (Le_one_valuation_le_one D w δ (algebraMap K F y' • flat_case_split (algebraMap K F y) 2 c))
        (w 2 * max (pair_sup D w c) (def_valuation_family_main_theorem_8 D w δ c) ^ 2) =
      max (Le_one_valuation_le_one D w δ c) (w 2 * max (pair_sup D w c) (def_valuation_family_main_theorem_8 D w δ c) ^ 2) := by
  have b_ne_zero_x : ∀ j, flat_case_split (algebraMap K F y) 2 c j ≠ 0 := by
    have hy0 : algebraMap K F y ≠ 0 := by
      intro h0
      have : y = 0 := (algebraMap K F).injective (by rw [h0, map_zero])
      rw [this] at hy
      norm_num at hy
    intro j
    fin_cases j <;> simp [flat_case_split, kernel_nonzero_3, hy0]
  have rank_composition_eq : flat_case_split (algebraMap K F y) 2 c 0 ^ 8 + flat_case_split (algebraMap K F y) 2 c 3 ^ 8 =
      flat_case_split (algebraMap K F y) 2 c 1 ^ 8 + flat_case_split (algebraMap K F y) 2 c 2 ^ 8 := by
    have h_pow_eq_k : algebraMap K F y ^ 8 = -1 := by rw [← map_pow, hy, map_neg, map_one]
    have e0 : flat_case_split (algebraMap K F y) 2 c 0 = c 0 := by simp [flat_case_split]
    have e1 : flat_case_split (algebraMap K F y) 2 c 1 = algebraMap K F y * c 3 := by simp [flat_case_split]
    have e2 : flat_case_split (algebraMap K F y) 2 c 2 = c 2 := by simp [flat_case_split]
    have ratio_bilinear_derivation_difference : flat_case_split (algebraMap K F y) 2 c 3 = algebraMap K F y * c 1 := by simp [flat_case_split]
    rw [e0, e1, e2, ratio_bilinear_derivation_difference]
    linear_combination heq + (c 1 ^ 8 - c 3 ^ 8) * h_pow_eq_k
  have hF := wigner_max_invariance_eighth_power_sum_variant D w δ h2 hap _ b_ne_zero_x y' hy' rank_composition_eq
  have hle := (norm_and_bound_invariance_under_scalar_mult hR D w δ h2 hap c kernel_nonzero_3 y hy).2
  have hF' := max_monotone_substitution hF (mul_le_mul' le_rfl (pow_le_pow_left' hle 2))
  rw [hF']
  exact valuation_bound_permute_2 hR D w δ h2 hap c heq kernel_nonzero_3 y hy hx

theorem wronskian_expansion_valuation_equivalence_properties {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a e : Fin 4 → F) (k : Fin 4) :
    three_by_three_determinant_minor D a e k = e (k.succAbove 0) * pairwise_wronskian D a (k.succAbove 1) (k.succAbove 2) -
      e (k.succAbove 1) * pairwise_wronskian D a (k.succAbove 0) (k.succAbove 2) +
      e (k.succAbove 2) * pairwise_wronskian D a (k.succAbove 0) (k.succAbove 1) := by
  unfold three_by_three_determinant_minor pairwise_wronskian
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

theorem wronskian_subtraction {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a b b' : Fin 4 → F) (φ : F) (k : Fin 4) :
    three_by_three_determinant_minor D a b k - three_by_three_determinant_minor D a b' k = three_by_three_determinant_minor D a (fun i => b i - b' i - φ * D (a i)) k := by
  rw [wronskian_expansion_valuation_equivalence_properties, wronskian_expansion_valuation_equivalence_properties, wronskian_expansion_valuation_equivalence_properties]
  unfold pairwise_wronskian
  ring

theorem wronskian_valuation_bound_valuation_equivalence_properties {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a e : Fin 4 → F) (C : Γ)
    (he : ∀ i, w (e i) ≤ C) (k : Fin 4) :
    w (three_by_three_determinant_minor D a e k) ≤ C * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D a q.1 q.2) := by
  rw [wronskian_expansion_valuation_equivalence_properties]
  have hp : ∀ i j, w (pairwise_wronskian D a i j) ≤
      Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D a q.1 q.2) := fun i j =>
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D a q.1 q.2)) (Finset.mem_univ (i, j))
  have ht : ∀ i j l, w (e i * pairwise_wronskian D a j l) ≤
      C * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D a q.1 q.2) := fun i j l => by
    rw [w.map_mul]
    exact mul_le_mul' (he i) (hp j l)
  exact w.map_add_le (w.map_sub_le (ht _ _ _) (ht _ _ _)) (ht _ _ _)

theorem max_val_eq_of_sub_small {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (E : Γ)
    (h : w (x - y) ≤ E) : max (w x) E = max (w y) E := by
  rcases le_or_gt (w x) E with hx | hx
  · have hy : w y ≤ E := by
      have e : y = x - (x - y) := by ring
      rw [e]
      exact w.map_sub_le hx h
    rw [max_eq_right hx, max_eq_right hy]
  · have hlt : w (y - x) < w x := by
      rw [w.map_sub_swap]
      exact lt_of_le_of_lt h hx
    rw [w.map_eq_of_sub_lt hlt]

theorem max_div_distributes (x y N : Γ) : max x y / N = max (x / N) (y / N) := by
  have hm : ∀ s t : Γ, s ≤ t → s / N ≤ t / N := fun s t h => by
    simp only [div_eq_mul_inv]
    exact mul_le_mul' h le_rfl
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (hm x y h)]
  · rw [max_eq_left h, max_eq_left (hm y x h)]

theorem delta_approximation_invariance {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ δ' : F → F) (a : Fin 4 → F) (φ : F) (C : Γ)
    (hC : C ≤ 1) (h4 : w 4 ≤ 1) (hnA : norm_sup w a ≠ 0)
    (hφ : ∀ i, w (δ' (a i) - δ (a i) - φ * D (a i)) ≤ C * w (a i)) (k : Fin 4) :
    max (extended_model D w δ' a k) (pair_sup D w a) = max (extended_model D w δ a k) (pair_sup D w a) := by
  have he : ∀ i, w ((δ' ∘ a) i - (δ ∘ a) i - φ * D (a i)) ≤ norm_sup w a := fun i => by
    refine le_trans (hφ i) ?_
    calc C * w (a i) ≤ 1 * norm_sup w a :=
          mul_le_mul' hC (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i))
      _ = norm_sup w a := one_mul _
  have hb : w (scaled_cross_difference D δ' a k - scaled_cross_difference D δ a k) ≤ pair_sup D w a * norm_sup w a ^ 3 := by
    have e1 : scaled_cross_difference D δ' a k - scaled_cross_difference D δ a k =
        4 * three_by_three_determinant_minor D a (fun i => (δ' ∘ a) i - (δ ∘ a) i - φ * D (a i)) k := by
      unfold scaled_cross_difference
      rw [← wronskian_subtraction D a (δ' ∘ a) (δ ∘ a) φ k]
      ring
    have e2 : pair_sup D w a * norm_sup w a ^ 3 =
        norm_sup w a * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D a q.1 q.2) := by
      unfold pair_sup
      rw [show norm_sup w a ^ 3 = norm_sup w a ^ 2 * norm_sup w a from pow_succ _ 2, ← mul_assoc,
        div_mul_cancel₀ _ (pow_ne_zero 2 hnA), mul_comm]
    rw [e1, e2, w.map_mul]
    calc w 4 * w (three_by_three_determinant_minor D a (fun i => (δ' ∘ a) i - (δ ∘ a) i - φ * D (a i)) k) ≤
          1 * (norm_sup w a * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D a q.1 q.2)) :=
        mul_le_mul' h4 (wronskian_valuation_bound_valuation_equivalence_properties D w a _ _ he k)
      _ = _ := one_mul _
  have hc := max_val_eq_of_sub_small w _ _ _ hb
  have hN : norm_sup w a ^ 3 ≠ 0 := pow_ne_zero 3 hnA
  unfold extended_model
  calc max (w (scaled_cross_difference D δ' a k) / norm_sup w a ^ 3) (pair_sup D w a) =
        max (w (scaled_cross_difference D δ' a k) / norm_sup w a ^ 3) (pair_sup D w a * norm_sup w a ^ 3 / norm_sup w a ^ 3) := by
        rw [mul_div_cancel_right₀ _ hN]
    _ = max (w (scaled_cross_difference D δ' a k)) (pair_sup D w a * norm_sup w a ^ 3) / norm_sup w a ^ 3 :=
        (max_div_distributes _ _ _).symm
    _ = max (w (scaled_cross_difference D δ a k)) (pair_sup D w a * norm_sup w a ^ 3) / norm_sup w a ^ 3 := by rw [hc]
    _ = max (w (scaled_cross_difference D δ a k) / norm_sup w a ^ 3) (pair_sup D w a * norm_sup w a ^ 3 / norm_sup w a ^ 3) :=
        max_div_distributes _ _ _
    _ = _ := by rw [mul_div_cancel_right₀ _ hN]

theorem valuation_max_invariance_under_direction_step {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (hs : sub_equiv_inductive D a) (d : S.Dir) :
    log_cubed_bound (max (pair_sup D (S.w d) a) (def_valuation_family_main_theorem_8 D (S.w d) (S.δ d) a)) =
      log_cubed_bound (max (pair_sup D S.base_valuation a) (def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a)) := by
  have hw : ∀ g, equiv_valuation_valuation_equivalence_properties (S.w d g) (S.base_valuation g) := fun g => derivation_w_equiv S d g
  have s1 := (equiv_3 D hw a).max (respects_equiv_valuation_equivalence_properties_5 D hw (S.δ d) a)
  rw [s1.2]
  congr 1
  obtain ⟨φ, hφ⟩ := S.compat d
  have h2 : S.base_valuation 2 < 1 := S.small
  have h4 : S.base_valuation 4 ≤ 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, S.base_valuation.map_mul]
    exact mul_le_one' h2.le h2.le
  have hnA : norm_sup S.base_valuation a ≠ 0 := by
    intro h
    have h0 : S.base_valuation (a 0) ≤ norm_sup S.base_valuation a :=
      Finset.le_sup (f := fun i => S.base_valuation (a i)) (Finset.mem_univ 0)
    rw [h] at h0
    exact hs.ne 0 ((map_eq_zero _).mp (le_antisymm h0 zero_le))
  have key : ∀ k, max (extended_model D S.base_valuation (S.δ d) a k) (pair_sup D S.base_valuation a) =
      max (extended_model D S.base_valuation S.δ0 a k) (pair_sup D S.base_valuation a) := fun k =>
    delta_approximation_invariance D S.base_valuation S.δ0 (S.δ d) a φ _ S.small.le h4 hnA (fun i => hφ (a i)) k
  unfold def_valuation_family_main_theorem_8
  rw [max_comm, max_comm (pair_sup D S.base_valuation a)]
  exact sup_equality_via_bijective_reindexing _ _ id Function.bijective_id _ key

theorem valuation_max_invariance_with_root_of_unity (hR : uniform_shift_bound_section_bundle_quotient) (hC : Choice) (hT : choice_nonvanishing) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a)
    (hB : height_bounded_by S a (algebraMap K F z) X) (d : S.Dir)
    (h0 : ¬ ∃ q, def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q))
    (m0 : ∀ q, ¬ term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1) (i : Fin 3) (hi : i ≠ 0) (s : Bool)
    (hq : def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (i, s)))
    (nd : ¬ le_bound_one_quarter D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (i, s))) :
    log_cubed_bound (max (sup_of_transformed_values D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (i, false))) (S.base_valuation 2 * X)) =
      log_cubed_bound (max (sup_of_transformed_values D (S.w d) (S.δ d) a) (S.base_valuation 2 * X)) := by
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h_derivation_kernel : S.w d 2 < 1 := by rw [derivation_w_two_eq S d]; exact S.small
  have ap_result := S.ap d
  have heq := hs.eq
  have kernel_nonzero_3 := hs.ne
  have norm_nonneg_z : algebraMap K F z ≠ 0 := by
    intro h
    rw [h] at hζ
    norm_num at hζ
  have hG : ∀ k, S.w d 2 * max (pair_sup D (S.w d) (four_permutations k a)) (def_valuation_family_main_theorem_8 D (S.w d) (S.δ d) (four_permutations k a)) ^ 2
      = S.w d 2 * max (pair_sup D (S.w d) a) (def_valuation_family_main_theorem_8 D (S.w d) (S.δ d) a) ^ 2 := fun k => by
    obtain ⟨-, e1, e2⟩ := (permutation_invariance_of_three_valuation_quantities D (S.w d) (S.δ d) a).1 k
    rw [e1, e2]
  have hch : permuted_b a (algebraMap K F z) (i, false) = flat_case_split (algebraMap K F z) i a := by
    simp [permuted_b, conditional_swap]
  have key : max (sup_of_transformed_values D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (i, false)))
      (S.w d 2 * max (pair_sup D (S.w d) a) (def_valuation_family_main_theorem_8 D (S.w d) (S.δ d) a) ^ 2) =
      max (sup_of_transformed_values D (S.w d) (S.δ d) a)
      (S.w d 2 * max (pair_sup D (S.w d) a) (def_valuation_family_main_theorem_8 D (S.w d) (S.δ d) a) ^ 2) := by
    unfold sup_of_transformed_values
    rw [hch]
    have hi' : i = 1 ∨ i = 2 := by fin_cases i <;> simp_all
    rcases hi' with rfl | rfl
    · refine sup_equality_via_bijective_reindexing _ _ ![0, 2, 1, 3] (by decide) _ fun k => ?_
      show max (Le_one_valuation_le_one D (S.w d) (S.δ d) (four_permutations k (flat_case_split (algebraMap K F z) 1 a))) _ =
        max (Le_one_valuation_le_one D (S.w d) (S.δ d) (four_permutations (![0, 2, 1, 3] k) a)) _
      rw [dft_commutes_with_permute_1, ← hG (![0, 2, 1, 3] k)]
      exact valuation_bound_permute_1 hR D _ _ h_derivation_kernel ap_result _ _ (dft8_preserves_eighth_power_sum a heq _)
        (dft_nonzero_of_nonzero a kernel_nonzero_3 _)
    · have hx : ∀ k, ¬ (S.w d (four_permutations k a 0) ≠ norm_sup (S.w d) (four_permutations k a) ∧
          S.w d (four_permutations k a 2) ≠ norm_sup (S.w d) (four_permutations k a)) := fun k => by
        rw [((permutation_invariance_of_three_valuation_quantities D (S.w d) (S.δ d) a).1 k).1]
        exact not_both_transformed_entries_below_norm (S.w d) (S.δ d) a _ hζ hs s hq k
      obtain ⟨drop_first_var_aeval, product_le_c_m_sq_both_le_m, product_le_c_m_sq_one_le_cm, product_le_c_m_sq_one_le_cm_sym⟩ := dft_permute_2_interaction _ norm_nonneg_z a
      have hzi : (algebraMap K F z)⁻¹ = algebraMap K F z⁻¹ := (map_inv₀ _ _).symm
      have h_inv_pow_eq : z⁻¹ ^ 8 = -1 := by rw [inv_pow, hz]; norm_num
      have eval2_hom_from_base := fun k => dft8_preserves_eighth_power_sum a heq k
      have noetherian_implies_factorization_opaque := fun k => dft_nonzero_of_nonzero a kernel_nonzero_3 k
      refine sup_equality_via_bijective_reindexing _ _ ![0, 3, 2, 1] (by decide) _ fun k => ?_
      fin_cases k
      · show max (Le_one_valuation_le_one D (S.w d) (S.δ d) (four_permutations 0 (flat_case_split (algebraMap K F z) 2 a))) _ =
          max (Le_one_valuation_le_one D (S.w d) (S.δ d) (four_permutations 0 a)) _
        rw [drop_first_var_aeval, ← hG 0]
        exact valuation_bound_permute_2 hR D _ _ h_derivation_kernel ap_result _ (eval2_hom_from_base 0) (noetherian_implies_factorization_opaque 0) z hz (hx 0)
      · show max (Le_one_valuation_le_one D (S.w d) (S.δ d) (four_permutations 1 (flat_case_split (algebraMap K F z) 2 a))) _ =
          max (Le_one_valuation_le_one D (S.w d) (S.δ d) (four_permutations 3 a)) _
        rw [product_le_c_m_sq_both_le_m, hzi, ← hG 3]
        exact valuation_bound_scaled_permute_2 hR D _ _ h_derivation_kernel ap_result _ (eval2_hom_from_base 3) (noetherian_implies_factorization_opaque 3) z⁻¹ z h_inv_pow_eq hz (hx 3)
      · show max (Le_one_valuation_le_one D (S.w d) (S.δ d) (four_permutations 2 (flat_case_split (algebraMap K F z) 2 a))) _ =
          max (Le_one_valuation_le_one D (S.w d) (S.δ d) (four_permutations 2 a)) _
        rw [product_le_c_m_sq_one_le_cm, ← hG 2]
        exact valuation_bound_permute_2 hR D _ _ h_derivation_kernel ap_result _ (eval2_hom_from_base 2) (noetherian_implies_factorization_opaque 2) z hz (hx 2)
      · show max (Le_one_valuation_le_one D (S.w d) (S.δ d) (four_permutations 3 (flat_case_split (algebraMap K F z) 2 a))) _ =
          max (Le_one_valuation_le_one D (S.w d) (S.δ d) (four_permutations 1 a)) _
        rw [product_le_c_m_sq_one_le_cm_sym, hzi, ← hG 1]
        exact valuation_bound_scaled_permute_2 hR D _ _ h_derivation_kernel ap_result _ (eval2_hom_from_base 1) (noetherian_implies_factorization_opaque 1) z⁻¹ z h_inv_pow_eq hz (hx 1)
  have h_pow_le_pow_6 : S.base_valuation 2 ≠ 0 := (S.base_valuation.ne_zero_iff).mpr two_ne_zero
  have hc : S.base_valuation 2 * X ≠ 0 := mul_ne_zero h_pow_le_pow_6 hB.1
  refine max_val_eq_of_max_eq key hc ?_
  have omega1_relation : max (pair_sup D S.base_valuation a) (def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (nonzero_under_condition_valuation_equivalence_properties S.base_valuation a hs)) (le_max_left _ _))
  have h_det_eq : max (pair_sup D (S.w d) a) (def_valuation_family_main_theorem_8 D (S.w d) (S.δ d) a) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (nonzero_under_condition_valuation_equivalence_properties (S.w d) a hs)) (le_max_left _ _))
  have x0 : case_split_max_value D S.base_valuation S.δ0 a (algebraMap K F z) =
      max (pair_sup D S.base_valuation a) (def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a) ^ 4 := by
    unfold case_split_max_value
    rw [dif_neg h0, dif_neg (fun h => m0 h.choose h.choose_spec)]
  have max_sq_le_x : max (pair_sup D S.base_valuation a) (def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a) ^ 2 ≤ X := by
    by_contra hlt
    push_neg at hlt
    have h4 := hB.2.2.1
    rw [x0] at h4
    have := pow_lt_pow_left₀ hlt zero_le (by norm_num : (2 : ℕ) ≠ 0)
    rw [← pow_mul] at this
    exact absurd h4 (not_le.mpr this)
  have h_log_cubed_mul : ∀ t : Γ, t ≠ 0 → log_cubed_bound (t ^ 2) = 2 * log_cubed_bound t := fun t ht => by
    rw [pow_two, first_component_multiplicative ht ht]; ring
  rw [derivation_w_two_eq S d, first_component_multiplicative h_pow_le_pow_6 (pow_ne_zero 2 h_det_eq), first_component_multiplicative h_pow_le_pow_6 hB.1, h_log_cubed_mul _ h_det_eq,
    valuation_max_invariance_under_direction_step S a hs d, ← h_log_cubed_mul _ omega1_relation]
  linarith [valuation_monotone_valuation_equivalence_properties (pow_ne_zero 2 omega1_relation) max_sq_le_x]

theorem valuation_max_invariance_root_of_unity_existence (hR : uniform_shift_bound_section_bundle_quotient) (hC : Choice) (hT : choice_nonvanishing) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a)
    (hB : height_bounded_by S a (algebraMap K F z) X) (d : S.Dir)
    (h0 : ¬ ∃ q, def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q))
    (hd : ∃ q, def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q)) :
    log_cubed_bound (max (case_split_companion_value D (S.w d) (S.δ d) a (algebraMap K F z)) (S.base_valuation 2 * X)) =
      log_cubed_bound (max (case_split_companion_value D S.base_valuation S.δ0 a (algebraMap K F z)) (S.base_valuation 2 * X)) := by
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h_derivation_kernel : S.w d 2 < 1 := by rw [derivation_w_two_eq S d]; exact S.small
  have h_finrank_bound_2 := hC K F D (S.w d) (S.δ d) a (algebraMap K F z) h_derivation_kernel (S.ap d) hζ hs
  obtain ⟨⟨i, s⟩, hq⟩ := hd
  have scaled_product_param := ((h_finrank_bound_2 (i, s)).2 hq).2.1
  have corollary_Q := transformed_entry_nonzero a hζ hs.ne (i, s) 0
  have hem := bounded_by_one_valuation_equivalence_properties S.base_valuation _ corollary_Q
  by_cases M0 : ∃ q, term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1
  · have valuation_index_unique : (i, s) = M0.choose := direction_index_uniqueness S a hζ hs d _ _ M0.choose_spec hq
    have hc : term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) < 1 := valuation_index_unique ▸ M0.choose_spec
    have x0 : case_split_max_value D S.base_valuation S.δ0 a (algebraMap K F z) =
        max (def_valuation_family_main_theorem_6 D S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) * pair_sup D S.base_valuation a)
          (extended_model D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) (i, s)) 2 ^ 2) ^ 2 := by
      unfold case_split_max_value; rw [dif_neg h0, dif_pos M0, ← valuation_index_unique]
    have nR : ¬ def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) (i, s)) := fun r => h0 ⟨_, r⟩
    unfold def_valuation_family_main_theorem_9 at nR
    rw [if_pos hc, derivation_valuation_preserved_under_transform D S.base_valuation a hζ hD] at nR
    have ideal_restriction_norm_bound : (term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) * pair_sup D S.base_valuation a) ^ 4 ≤
        case_split_max_value D S.base_valuation S.δ0 a (algebraMap K F z) := by
      rw [x0]
      by_cases hp : def_valuation_family_main_theorem_6 D S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) <
          term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) * pair_sup D S.base_valuation a
      · have hm := not_lt.mp (fun h => nR ⟨hp, h⟩)
        calc (term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) * pair_sup D S.base_valuation a) ^ 4
            = ((term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) * pair_sup D S.base_valuation a) ^ 2) ^ 2 := by
              simp only [pow_succ, pow_zero, one_mul]; ac_rfl
          _ ≤ (extended_model D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) (i, s)) 2 ^ 2) ^ 2 :=
            pow_le_pow_left' (pow_le_pow_left' hm 2) 2
          _ ≤ _ := pow_le_pow_left' (le_max_right _ _) 2
      · have hp' := not_lt.mp hp
        calc (term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) * pair_sup D S.base_valuation a) ^ 4
            = term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) ^ 2 *
              (term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) * pair_sup D S.base_valuation a * pair_sup D S.base_valuation a) ^ 2 := by
              simp only [pow_succ, pow_zero, one_mul]; ac_rfl
          _ ≤ (term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) * pair_sup D S.base_valuation a * pair_sup D S.base_valuation a) ^ 2 :=
            mul_le_of_le_one_left' (pow_le_one' hem 2)
          _ ≤ (def_valuation_family_main_theorem_6 D S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) * pair_sup D S.base_valuation a) ^ 2 :=
            pow_le_pow_left' (mul_le_mul' hp' le_rfl) 2
          _ ≤ _ := pow_le_pow_left' (le_max_left _ _) 2
    have nd := no_vanishing_under_height_bound hC hT S a z X hz hs d (i, s) hq ideal_restriction_norm_bound
    have e0 : case_split_companion_value D S.base_valuation S.δ0 a (algebraMap K F z) =
        sup_of_transformed_values D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) (i, s)) := by
      unfold case_split_companion_value; rw [dif_neg h0, dif_pos M0, ← valuation_index_unique]
    rw [scaled_product_param, case_split_valuation_equivalence_properties, if_neg nd, e0]
    exact max_invariance hR hC hT S a z X hz hs hB d (i, s) (Or.inr ⟨h0, Or.inl hc⟩)
      (fun q r _ => h0 ⟨q, r⟩)
  · have x0 : case_split_max_value D S.base_valuation S.δ0 a (algebraMap K F z) =
        max (pair_sup D S.base_valuation a) (def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a) ^ 4 := by
      unfold case_split_max_value; rw [dif_neg h0, dif_neg M0]
    have ideal_restriction_norm_bound : (term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) * pair_sup D S.base_valuation a) ^ 4 ≤
        case_split_max_value D S.base_valuation S.δ0 a (algebraMap K F z) := by
      rw [x0]
      calc (term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) (i, s)) * pair_sup D S.base_valuation a) ^ 4 ≤ pair_sup D S.base_valuation a ^ 4 :=
            pow_le_pow_left' (mul_le_of_le_one_left' hem) 4
        _ ≤ _ := pow_le_pow_left' (le_max_left _ _) 4
    have nd := no_vanishing_under_height_bound hC hT S a z X hz hs d (i, s) hq ideal_restriction_norm_bound
    have e0 : case_split_companion_value D S.base_valuation S.δ0 a (algebraMap K F z) = sup_of_transformed_values D S.base_valuation S.δ0 a := by
      unfold case_split_companion_value; rw [dif_neg h0, dif_neg M0]
    have B := max_invariance hR hC hT S a z X hz hs hB d (0, false)
      (Or.inr ⟨h0, Or.inr ⟨rfl, fun q h => M0 ⟨q, h⟩⟩⟩) (fun q r _ => h0 ⟨q, r⟩)
    rw [zero_false_identity] at B
    rw [scaled_product_param, case_split_valuation_equivalence_properties, if_neg nd, e0, sup_of_transformed_values_bool_independent D (S.w d) (S.δ d) a _ i s, ← B]
    by_cases hi : i = 0
    · subst hi; rw [zero_false_identity]
    · exact valuation_max_invariance_with_root_of_unity hR hC hT S a z X hz hs hB d h0 (fun q h => M0 ⟨q, h⟩) i hi s hq nd

theorem fin4_sup_as_nested_max_valuation_equivalence_properties_3 (f : Fin 4 → Γ) :
    Finset.univ.sup f = max (f 0) (max (f 1) (max (f 2) (f 3))) := by
  simp [Fin.univ_succ, Finset.sup_insert]

theorem valuation_min_invariant_under_swap_12 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    norm_sup w ![c 0, c 2, c 1, c 3] = norm_sup w c := by
  simp only [norm_sup, fin4_sup_as_nested_max_valuation_equivalence_properties_3]
  simp
  rw [max_left_comm (w (c 2))]

theorem valuation_min_invariant_under_cyclic_shift {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) (k : Fin 4) :
    norm_sup w (four_permutations k c) = norm_sup w c := by
  fin_cases k <;> simp [four_permutations, swap_last_two, norm_sup, fin4_sup_as_nested_max_valuation_equivalence_properties_3] <;> ac_rfl

theorem derivation_quantity_invariant_under_swap_12 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) : def_valuation_family_main_theorem_4 D δ ![c 0, c 2, c 1, c 3] = def_valuation_family_main_theorem_4 D δ c := by
  simp only [def_valuation_family_main_theorem_4, scaled_cross_difference, three_by_three_determinant_minor, pairwise_wronskian, Matrix.det_fin_three]
  simp [Fin.succAbove]
  ring

theorem derivation_valuation_quantity_invariant_under_swap_12 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (h : w (c 1) = norm_sup w c ↔ w (c 2) ≠ norm_sup w c) :
    Le_one_valuation_le_one D w δ ![c 0, c 2, c 1, c 3] = Le_one_valuation_le_one D w δ c := by
  have hs : (![(![c 0, c 2, c 1, c 3] : Fin 4 → F) 0, (![c 0, c 2, c 1, c 3] : Fin 4 → F) 2,
      (![c 0, c 2, c 1, c 3] : Fin 4 → F) 1,
      (![c 0, c 2, c 1, c 3] : Fin 4 → F) 3] : Fin 4 → F) = c := by
    funext i; fin_cases i <;> rfl
  unfold Le_one_valuation_le_one
  have x0 : (![c 0, c 2, c 1, c 3] : Fin 4 → F) 0 = c 0 := rfl
  have C0prime_lower_bound : (![c 0, c 2, c 1, c 3] : Fin 4 → F) 2 = c 1 := rfl
  rw [hs, valuation_min_invariant_under_swap_12, derivation_quantity_invariant_under_swap_12, x0, C0prime_lower_bound]
  by_cases h0 : w (c 0) = norm_sup w c
  · simp only [h0, ite_true]
  · by_cases h1 : w (c 1) = norm_sup w c
    · have h2 := h.mp h1
      simp only [h0, h1, h2, ite_false, ite_true]
    · have h2 : w (c 2) = norm_sup w c := by
        by_contra h2; exact h1 (h.mpr h2)
      simp only [h0, h1, h2, ite_false, ite_true]

theorem derivation_valuation_quantity_invariant_under_double_swap {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F)
    (h12 : w (a 1) = norm_sup w a ↔ w (a 2) ≠ norm_sup w a)
    (sum_ne_zero : w (a 0) = norm_sup w a ↔ w (a 3) ≠ norm_sup w a) :
    sup_of_transformed_values D w δ ![a 0, a 2, a 1, a 3] = sup_of_transformed_values D w δ a := by
  have swap_flag : ∀ k k' : Fin 4, four_permutations k ![a 0, a 2, a 1, a 3] = four_permutations k' a →
      Le_one_valuation_le_one D w δ (four_permutations k ![a 0, a 2, a 1, a 3]) = Le_one_valuation_le_one D w δ (four_permutations k' a) := by
    intro k k' e; rw [e]
  have e0 : four_permutations 0 ![a 0, a 2, a 1, a 3] = ![(four_permutations 0 a) 0, (four_permutations 0 a) 2, (four_permutations 0 a) 1,
      (four_permutations 0 a) 3] := by funext i; fin_cases i <;> rfl
  have e1 : four_permutations 1 ![a 0, a 2, a 1, a 3] = ![(four_permutations 2 a) 0, (four_permutations 2 a) 2, (four_permutations 2 a) 1,
      (four_permutations 2 a) 3] := by funext i; fin_cases i <;> rfl
  have e2 : four_permutations 2 ![a 0, a 2, a 1, a 3] = ![(four_permutations 1 a) 0, (four_permutations 1 a) 2, (four_permutations 1 a) 1,
      (four_permutations 1 a) 3] := by funext i; fin_cases i <;> rfl
  have ratio_bilinear_derivation_difference : four_permutations 3 ![a 0, a 2, a 1, a 3] = ![(four_permutations 3 a) 0, (four_permutations 3 a) 2, (four_permutations 3 a) 1,
      (four_permutations 3 a) 3] := by funext i; fin_cases i <;> rfl
  have g : ∀ k : Fin 4,
      (w (four_permutations k a 1) = norm_sup w (four_permutations k a) ↔ w (four_permutations k a 2) ≠ norm_sup w (four_permutations k a)) := by
    intro k
    rw [valuation_min_invariant_under_cyclic_shift]
    fin_cases k <;> simp only [four_permutations, swap_last_two] <;> simp only [Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
    · exact h12
    · exact sum_ne_zero
    · constructor
      · intro e e'; exact (sum_ne_zero.mp e') e
      · intro e; by_contra e'; exact e (sum_ne_zero.mpr e')
    · constructor
      · intro e e'; exact (h12.mp e') e
      · intro e; by_contra e'; exact e (h12.mpr e')
  unfold sup_of_transformed_values
  rw [fin4_sup_as_nested_max_valuation_equivalence_properties_3, fin4_sup_as_nested_max_valuation_equivalence_properties_3, e0, e1, e2, ratio_bilinear_derivation_difference, derivation_valuation_quantity_invariant_under_swap_12 D w δ _ (g 0),
    derivation_valuation_quantity_invariant_under_swap_12 D w δ _ (g 2), derivation_valuation_quantity_invariant_under_swap_12 D w δ _ (g 1),
    derivation_valuation_quantity_invariant_under_swap_12 D w δ _ (g 3)]
  rw [max_left_comm (Le_one_valuation_le_one D w δ (four_permutations 2 a))]

theorem min_valuation_attained_twice_under_eighth_power_identity {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (k : Fin 4) (hk : w (a k) = norm_sup w a) :
    ∃ j, j ≠ k ∧ w (a j) = norm_sup w a := by
  by_contra hc
  push Not at hc
  have lt : ∀ j, j ≠ k → w (a j ^ 8) < norm_sup w a ^ 8 := fun j hj => by
    rw [map_pow]
    exact pow_lt_pow_left₀ (lt_of_le_of_ne (Finset.le_sup (f := fun i => w (a i))
      (Finset.mem_univ j)) (hc j hj)) zero_le (by norm_num)
  have top : w (a k ^ 8) = norm_sup w a ^ 8 := by rw [map_pow, hk]
  have key : ∀ x y t : F, w x < norm_sup w a ^ 8 → w y < norm_sup w a ^ 8 → w t < norm_sup w a ^ 8 →
      w (x + y - t) < norm_sup w a ^ 8 := fun x y t hx hy ht =>
    (w.map_sub _ _).trans_lt (max_lt ((w.map_add _ _).trans_lt (max_lt hx hy)) ht)
  have k_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  rcases k_cases with rfl | rfl | rfl | rfl
  · have e : a 0 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 3 ^ 8 := by linear_combination heq
    have := key _ _ _ (lt 1 (by decide)) (lt 2 (by decide)) (lt 3 (by decide))
    rw [← e, top] at this
    exact lt_irrefl _ this
  · have e : a 1 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 2 ^ 8 := by linear_combination -heq
    have := key _ _ _ (lt 0 (by decide)) (lt 3 (by decide)) (lt 2 (by decide))
    rw [← e, top] at this
    exact lt_irrefl _ this
  · have e : a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 1 ^ 8 := by linear_combination -heq
    have := key _ _ _ (lt 0 (by decide)) (lt 3 (by decide)) (lt 1 (by decide))
    rw [← e, top] at this
    exact lt_irrefl _ this
  · have e : a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 0 ^ 8 := by linear_combination heq
    have := key _ _ _ (lt 1 (by decide)) (lt 2 (by decide)) (lt 0 (by decide))
    rw [← e, top] at this
    exact lt_irrefl _ this

theorem min_valuation_unique_pair_under_eighth_power_identity {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (k l : Fin 4) (exists_compatible_beta : k ≠ l)
    (hs : ∀ m, m ≠ k → m ≠ l → w (a m) < norm_sup w a) :
    w (a k) = norm_sup w a ∧ w (a l) = norm_sup w a := by
  obtain ⟨t, -, ht⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (a i))
  have ht' : w (a t) = norm_sup w a := ht.symm
  obtain ⟨t', htt', ht''⟩ := min_valuation_attained_twice_under_eighth_power_identity w a heq t ht'
  have mem : ∀ m, w (a m) = norm_sup w a → m = k ∨ m = l := fun m hm => by
    by_contra hc
    push Not at hc
    exact (hs m hc.1 hc.2).ne hm
  rcases mem t ht' with rfl | rfl <;> rcases mem t' ht'' with rfl | rfl
  · exact absurd rfl htt'
  · exact ⟨ht', ht''⟩
  · exact ⟨ht'', ht'⟩
  · exact absurd rfl htt'

theorem small_valuation_implies_strict_min_bound {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (hb : b 0 ≠ 0)
    (h : term_qmmesj w b < 1) : w (b 0) < norm_sup w b ∧ w (b 1) < norm_sup w b := by
  have h0 : 0 < norm_sup w b := lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hb))
    (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0))
  rw [term_qmmesj, div_lt_one₀ h0] at h
  exact max_lt_iff.mp h

theorem derivation_quantity_invariance_under_small_valuation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hs : sub_equiv_inductive D a) (s : Bool)
    (hq : term_qmmesj w (permuted_b a ζ (1, s)) < 1) :
    sup_of_transformed_values D w δ (permuted_b a ζ (1, false)) = sup_of_transformed_values D w δ a := by
  have hc : permuted_b a ζ (1, false) = ![a 0, a 2, a 1, a 3] := rfl
  rw [hc]
  have heq := hs.eq
  cases s
  · rw [hc] at hq
    obtain ⟨p0, p2⟩ := small_valuation_implies_strict_min_bound w ![a 0, a 2, a 1, a 3] (hs.ne 0) hq
    rw [valuation_min_invariant_under_swap_12] at p0 p2
    have h_nonvanishing_6 : w (a 0) < norm_sup w a := p0
    have p2' : w (a 2) < norm_sup w a := p2
    obtain ⟨g23_has_valuation_one, card_le_two_pow_threshold⟩ := min_valuation_unique_pair_under_eighth_power_identity w a heq 1 3 (by decide) (fun m h1 h3 => by
      fin_cases m
      · exact h_nonvanishing_6
      · exact absurd rfl h1
      · exact p2'
      · exact absurd rfl h3)
    exact derivation_valuation_quantity_invariant_under_double_swap D w δ a ⟨fun _ => p2'.ne, fun _ => g23_has_valuation_one⟩
      ⟨fun e => absurd e h_nonvanishing_6.ne, fun e => absurd card_le_two_pow_threshold e⟩
  · have hc' : permuted_b a ζ (1, true) = swap_last_two ![a 0, a 2, a 1, a 3] := rfl
    rw [hc'] at hq
    have hn : norm_sup w (swap_last_two ![a 0, a 2, a 1, a 3]) = norm_sup w a := by
      rw [show swap_last_two ![a 0, a 2, a 1, a 3] = four_permutations 2 ![a 0, a 2, a 1, a 3] from rfl,
        valuation_min_invariant_under_cyclic_shift, valuation_min_invariant_under_swap_12]
    obtain ⟨p1, two_pow_le_ack_three⟩ := small_valuation_implies_strict_min_bound w (swap_last_two ![a 0, a 2, a 1, a 3]) (hs.ne 1) hq
    rw [hn] at p1 two_pow_le_ack_three
    have p1' : w (a 1) < norm_sup w a := p1
    have weakly_constructible_eta : w (a 3) < norm_sup w a := two_pow_le_ack_three
    obtain ⟨index_three, product_le_exponential⟩ := min_valuation_unique_pair_under_eighth_power_identity w a heq 0 2 (by decide) (fun m h0 h2 => by
      fin_cases m
      · exact absurd rfl h0
      · exact p1'
      · exact absurd rfl h2
      · exact weakly_constructible_eta)
    exact derivation_valuation_quantity_invariant_under_double_swap D w δ a ⟨fun e => absurd e p1'.ne, fun e => absurd product_le_exponential e⟩
      ⟨fun _ => weakly_constructible_eta.ne, fun _ => index_three⟩

theorem valuation_max_sup_extension (u v : Fin 4 → Γ) (c : Γ) (hc : c ≠ 0)
    (h : ∀ k, log_cubed_bound (max (u k) c) = log_cubed_bound (max (v k) c)) :
    log_cubed_bound (max (Finset.univ.sup u) c) = log_cubed_bound (max (Finset.univ.sup v) c) := by
  have ne : ∀ x : Γ, max x c ≠ 0 := fun x e => hc (max_eq_zero_iff_x.mp e).2
  have f : ∀ x y : Γ, log_cubed_bound (max (max x y) c) = max (log_cubed_bound (max x c)) (log_cubed_bound (max y c)) := fun x y => by
    rw [← valuation_max_valuation_equivalence_properties (ne x) (ne y), max_max_max_comm, max_self]
  rw [fin4_sup_as_nested_max_valuation_equivalence_properties_3, fin4_sup_as_nested_max_valuation_equivalence_properties_3, f, f, f, f, f, f, h 0, h 1, h 2, h 3]

theorem valuation_of_natural_number_le_one_valuation_equivalence_properties {F : Type} [Field F] (w : Valuation F Γ) (n : ℕ) :
    w (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ]; exact w.map_add_le ih (le_of_eq w.map_one)

theorem valuation_of_nat_times_root_of_unity_power_le_one {F : Type} [Field F] (w : Valuation F Γ) {ζ : F} (hζ : w ζ = 1)
    (c k : ℕ) : w ((c : F) * ζ ^ k) ≤ 1 := by
  rw [w.map_mul, w.map_pow, hζ, one_pow, mul_one]
  exact valuation_of_natural_number_le_one_valuation_equivalence_properties w c

theorem valuation_of_8th_root_of_minus_one_is_one_valuation_equivalence_properties {F : Type} [Field F] (w : Valuation F Γ) {ζ : F} (hζ : ζ ^ 8 = -1) :
    w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← w.map_pow, hζ, w.map_neg, w.map_one]
  exact (pow_eq_one_iff_of_nonneg zero_le (by norm_num)).mp h

theorem valuation_of_zeta_minus_one_lt_one {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {ζ : F}
    (hζ : ζ ^ 8 = -1) : w (ζ - 1) < 1 := by
  have hw := valuation_of_8th_root_of_minus_one_is_one_valuation_equivalence_properties w hζ
  have e : (ζ - 1) ^ 8 = 2 * (((14 : ℕ) : F) * ζ ^ 6 + ((35 : ℕ) : F) * ζ ^ 4 +
      ((14 : ℕ) : F) * ζ ^ 2 - (((4 : ℕ) : F) * ζ ^ 7 + ((28 : ℕ) : F) * ζ ^ 5 +
      ((28 : ℕ) : F) * ζ ^ 3 + ((4 : ℕ) : F) * ζ ^ 1)) := by
    push_cast; linear_combination hζ
  have hy : w (((14 : ℕ) : F) * ζ ^ 6 + ((35 : ℕ) : F) * ζ ^ 4 +
      ((14 : ℕ) : F) * ζ ^ 2 - (((4 : ℕ) : F) * ζ ^ 7 + ((28 : ℕ) : F) * ζ ^ 5 +
      ((28 : ℕ) : F) * ζ ^ 3 + ((4 : ℕ) : F) * ζ ^ 1)) ≤ 1 := by
    have t := valuation_of_nat_times_root_of_unity_power_le_one w hw
    exact w.map_sub_le (w.map_add_le (w.map_add_le (t _ _) (t _ _)) (t _ _))
      (w.map_add_le (w.map_add_le (w.map_add_le (t _ _) (t _ _)) (t _ _)) (t _ _))
  have z_sub_x_ne_zero : w (ζ - 1) ^ 8 < 1 := by
    rw [← w.map_pow, e, w.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hy) h2
  exact (pow_lt_one_iff_of_nonneg zero_le (by norm_num)).mp z_sub_x_ne_zero

theorem valuation_bound_four_delta_zeta_minus_zeta_five (hR : uniform_shift_bound_section_bundle_quotient) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : approximation_sequence 2 w δ) (ζ : F)
    (hζ : ζ ^ 8 = -1) : w (4 * δ ζ - ζ ^ 5) ≤ w 2 := by
  have hw := valuation_of_8th_root_of_minus_one_is_one_valuation_equivalence_properties w hζ
  have hrel := (hR K F w δ h2 hA).2 ζ (valuation_of_zeta_minus_one_lt_one w h2 hζ)
  have z_sub_x_ne_zero : ζ ^ 8 - 1 = -2 := by rw [hζ]; norm_num
  rw [z_sub_x_ne_zero] at hrel
  have h21 : w 2 ≤ 1 := h2.le
  have hr1 : w (2 * (ζ ^ 2 - 1)) ≤ w 2 := by
    rw [w.map_mul]
    refine mul_le_of_le_one_right' (w.map_sub_le ?_ (le_of_eq w.map_one))
    rw [w.map_pow, hw, one_pow]
  have norm_inv_two_real_le_one : w 4 ≤ w 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, w.map_mul]
    exact mul_le_of_le_one_right' h21
  have hE : w (δ (-2) / 2 - 4 * ζ ^ 7 * δ ζ - (ζ ^ 4 - 1)) ≤ w 2 := by
    refine le_trans hrel (max_le hr1 (max_le norm_inv_two_real_le_one ?_))
    rw [w.map_neg]
  have h0 : δ 0 = 0 := by
    have := hA.add 0 0
    rw [add_zero, map_zero, max_self, mul_zero, le_zero_iff, Valuation.zero_iff, sub_self,
      zero_sub, neg_eq_zero] at this
    exact this
  have hp := hA.prime
  have bound_add_diophantine_approximation_bounds_7 := hA.add 2 (-2)
  simp only [Nat.cast_ofNat] at hp bound_add_diophantine_approximation_bounds_7
  rw [add_neg_cancel, h0, w.map_neg, max_self] at bound_add_diophantine_approximation_bounds_7
  have he : w (δ (-2) + 2) ≤ w 2 * w 2 := by
    have : δ (-2) + 2 = -(0 - δ 2 - δ (-2)) - (δ 2 - 2) := by ring
    rw [this]
    exact w.map_sub_le (by rw [w.map_neg]; exact bound_add_diophantine_approximation_bounds_7) hp
  have left_factor_ne_zero : w (2 : F) ≠ 0 := by
    rw [Valuation.ne_zero_iff, ← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero _).mpr two_ne_zero
  have e2_intertwining : w ((δ (-2) + 2) / 2) ≤ w 2 := by
    rw [map_div₀]
    calc w (δ (-2) + 2) / w 2 ≤ w 2 * w 2 / w 2 := by
          rw [div_eq_mul_inv, div_eq_mul_inv]; gcongr
      _ = w 2 := by rw [mul_div_assoc, div_self left_factor_ne_zero, mul_one]
  have h_9 : (2 : F) ≠ 0 := fun e => left_factor_ne_zero (by rw [e, map_zero])
  have key : 4 * δ ζ - ζ ^ 5 = ζ * ((δ (-2) / 2 - 4 * ζ ^ 7 * δ ζ - (ζ ^ 4 - 1)) -
      (δ (-2) + 2) / 2) := by
    linear_combination (4 * δ ζ) * hζ + ζ * inv_mul_cancel₀ h_9
  rw [key, w.map_mul, hw, one_mul]
  exact w.map_sub_le hE e2_intertwining

theorem log_cubed_bound_multiplicative_on_powers {x : Γ} (hx : x ≠ 0) (n : ℕ) : log_cubed_bound (x ^ n) = n * log_cubed_bound x := by
  induction n with
  | zero =>
    rw [pow_zero, ← WithZero.coe_one, valuation_first_component]
    simp
  | succ n ih =>
    rw [pow_succ, first_component_multiplicative (pow_ne_zero n hx) hx, ih]
    push_cast
    ring

theorem max_valuation_nonzero_and_log_cubed_bound_upper_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1)
    (hs : sub_equiv_inductive D a) (hB : height_bounded_by S a (algebraMap K F z) X) (d : S.Dir)
    (h0 : ¬ ∃ q, def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q))
    (m0 : ∀ q, ¬ term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1) :
    max (pair_sup D (S.w d) a) (def_valuation_family_main_theorem_8 D (S.w d) (S.δ d) a) ≠ 0 ∧
      2 * log_cubed_bound (max (pair_sup D (S.w d) a) (def_valuation_family_main_theorem_8 D (S.w d) (S.δ d) a)) ≤ log_cubed_bound X := by
  have hw : ∀ g, equiv_valuation_valuation_equivalence_properties (S.w d g) (S.base_valuation g) := derivation_w_equiv S d
  have hnA : norm_sup S.base_valuation a ≠ 0 := by
    intro e
    have h := Finset.le_sup (f := fun i => S.base_valuation (a i)) (Finset.mem_univ 0)
    have h' : S.base_valuation (a 0) ≤ norm_sup S.base_valuation a := h
    rw [e] at h'
    exact (Valuation.ne_zero_iff _).mpr (hs.ne 0) (le_antisymm h' zero_le)
  have hep : pair_sup D S.base_valuation a ≠ 0 := by
    unfold pair_sup
    refine div_ne_zero ?_ (pow_ne_zero 2 hnA)
    intro e
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.base_valuation (pairwise_wronskian D a q.1 q.2))
      (Finset.mem_univ ((0 : Fin 4), (1 : Fin 4)))
    rw [e] at h
    exact (Valuation.ne_zero_iff _).mpr (hs.coprime_quadruple_derivative_nonzero 0 1 (by decide)) (le_antisymm h zero_le)
  have z_sub_x_ne_zero : S.base_valuation 8 ≤ 1 := by
    have h2 : S.base_valuation 2 < 1 := by simpa using S.small
    rw [show (8 : F) = 2 ^ 3 by norm_num, map_pow]
    exact pow_le_one₀ zero_le h2.le
  have hmn : ∀ k, extended_model D S.base_valuation (S.δ d) a k ≤ max (pair_sup D S.base_valuation a) (def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a) := by
    intro k
    have hH := dir_difference_valuation_bound_valuation_equivalence_properties S d a k
    have h1 : S.base_valuation (scaled_cross_difference D (S.δ d) a k) ≤
        max (pair_sup D S.base_valuation a) (def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a) * norm_sup S.base_valuation a ^ 3 := by
      have e : scaled_cross_difference D (S.δ d) a k = (scaled_cross_difference D (S.δ d) a k - scaled_cross_difference D S.δ0 a k) + scaled_cross_difference D S.δ0 a k := by ring
      rw [e]
      refine (S.base_valuation.map_add _ _).trans (max_le ?_ ?_)
      · refine hH.trans ?_
        rw [← mul_assoc]
        refine mul_le_mul_left ?_ _
        calc S.base_valuation 8 * pair_sup D S.base_valuation a ≤ 1 * pair_sup D S.base_valuation a := mul_le_mul_left z_sub_x_ne_zero _
          _ = pair_sup D S.base_valuation a := one_mul _
          _ ≤ max (pair_sup D S.base_valuation a) (def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a) := le_max_left _ _
      · have h3 : S.base_valuation (scaled_cross_difference D S.δ0 a k) = extended_model D S.base_valuation S.δ0 a k * norm_sup S.base_valuation a ^ 3 := by
          rw [extended_model, div_mul_cancel₀ _ (pow_ne_zero 3 hnA)]
        rw [h3]
        refine mul_le_mul_left ?_ _
        exact (Finset.le_sup (f := extended_model D S.base_valuation S.δ0 a) (Finset.mem_univ k)).trans
          (le_max_right _ _)
    rw [extended_model, div_eq_mul_inv]
    calc S.base_valuation (scaled_cross_difference D (S.δ d) a k) * (norm_sup S.base_valuation a ^ 3)⁻¹ ≤
        max (pair_sup D S.base_valuation a) (def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a) * norm_sup S.base_valuation a ^ 3 * (norm_sup S.base_valuation a ^ 3)⁻¹ :=
          mul_le_mul_left h1 _
      _ = max (pair_sup D S.base_valuation a) (def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a) :=
          mul_inv_cancel_right₀ (pow_ne_zero 3 hnA) _
  have hjm : def_valuation_family_main_theorem_8 D S.base_valuation (S.δ d) a ≤ max (pair_sup D S.base_valuation a) (def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a) :=
    Finset.sup_le fun k _ => hmn k
  have im_eq_neg_c_sq : equiv_valuation_valuation_equivalence_properties (max (pair_sup D (S.w d) a) (def_valuation_family_main_theorem_8 D (S.w d) (S.δ d) a))
      (max (pair_sup D S.base_valuation a) (def_valuation_family_main_theorem_8 D S.base_valuation (S.δ d) a)) :=
    (equiv_3 D hw a).max (respects_equiv_valuation_equivalence_properties_5 D hw (S.δ d) a)
  have hM' : max (pair_sup D S.base_valuation a) (def_valuation_family_main_theorem_8 D S.base_valuation (S.δ d) a) ≠ 0 := fun e => hep (max_eq_zero_iff_x.mp e).1
  have hle : max (pair_sup D S.base_valuation a) (def_valuation_family_main_theorem_8 D S.base_valuation (S.δ d) a) ≤ max (pair_sup D S.base_valuation a) (def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a) :=
    max_le (le_max_left _ _) hjm
  refine ⟨mt im_eq_neg_c_sq.1.mp hM', ?_⟩
  rw [im_eq_neg_c_sq.2]
  have l1 := valuation_monotone_valuation_equivalence_properties hM' hle
  have omega1_relation : max (pair_sup D S.base_valuation a) (def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a) ≠ 0 := fun e => hep (max_eq_zero_iff_x.mp e).1
  have hx : case_split_max_value D S.base_valuation S.δ0 a (algebraMap K F z) =
      max (pair_sup D S.base_valuation a) (def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a) ^ 4 := by
    rw [case_split_max_value, dif_neg h0, dif_neg (fun ⟨q, hq⟩ => m0 q hq)]
  have height_2_decomposition := valuation_monotone_valuation_equivalence_properties (pow_ne_zero 4 omega1_relation) (hx ▸ hB.2.2.1)
  rw [log_cubed_bound_multiplicative_on_powers omega1_relation, log_cubed_bound_multiplicative_on_powers hB.1] at height_2_decomposition
  push_cast at height_2_decomposition
  linarith

theorem finset_sup_invariant_under_equiv {ι : Type*} [Fintype ι] (e : ι ≃ ι) (f : ι → Γ) :
    Finset.univ.sup (fun i => f (e i)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (e i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => f (e i)) (Finset.mem_univ (e.symm i))
    simpa using h

theorem shift_by_two_on_fin_four {F : Type} (c : Fin 4 → F) : swap_last_two c = fun i => c (i + 2) := by
  funext i; fin_cases i <;> rfl

theorem shift_by_two_index {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) (k : Fin 4) : scaled_cross_difference D δ (swap_last_two c) k = scaled_cross_difference D δ c (k + 2) := by
  unfold scaled_cross_difference
  congr 1
  fin_cases k <;> simp only [three_by_three_determinant_minor, Matrix.det_fin_three] <;>
    simp [swap_last_two, Fin.succAbove] <;> ring

theorem shift_by_two_index_2 {F : Type} (c : Fin 4 → F) (k : Fin 4) :
    four_permutations k (swap_last_two c) = four_permutations (k + 2) c := by
  fin_cases k <;> funext i <;> fin_cases i <;> rfl

theorem shift_by_two_invariance_of_three_valuation_quantities {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) :
    pair_sup D w (swap_last_two c) = pair_sup D w c ∧ def_valuation_family_main_theorem_8 D w δ (swap_last_two c) = def_valuation_family_main_theorem_8 D w δ c ∧
      sup_of_transformed_values D w δ (swap_last_two c) = sup_of_transformed_values D w δ c := by
  have hA : norm_sup w (swap_last_two c) = norm_sup w c := valuation_min_invariant_under_cyclic_shift w c 2
  refine ⟨?_, ?_, ?_⟩
  · unfold pair_sup
    rw [hA, shift_by_two_on_fin_four]
    exact congrArg (· / norm_sup w c ^ 2) (finset_sup_invariant_under_equiv
      ((Equiv.addRight (2 : Fin 4)).prodCongr (Equiv.addRight (2 : Fin 4)))
      (fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D c q.1 q.2)))
  · have hm : extended_model D w δ (swap_last_two c) = fun k => extended_model D w δ c (k + 2) := by
      funext k; simp only [extended_model, hA, shift_by_two_index]
    unfold def_valuation_family_main_theorem_8
    rw [hm]
    exact finset_sup_invariant_under_equiv (Equiv.addRight (2 : Fin 4)) (extended_model D w δ c)
  · unfold sup_of_transformed_values
    simp only [shift_by_two_index_2]
    exact finset_sup_invariant_under_equiv (Equiv.addRight (2 : Fin 4)) (fun k => Le_one_valuation_le_one D w δ (four_permutations k c))

theorem shifted_tuple_identities {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (ζ : F) (aeval_ne_zero_2 : D ζ = 0) (a : Fin 4 → F) :
    scaled_cross_difference D δ (flat_case_split ζ 2 a) 0 + ζ ^ 2 * (scaled_cross_difference D δ a 0 + ζ ^ 4 * (a 3 * pairwise_wronskian D a 1 2 + a 1 * pairwise_wronskian D a 2 3))
        = -ζ * ((4 * δ ζ - ζ ^ 5) * a 3) * pairwise_wronskian D a 1 2 + -ζ * ((4 * δ ζ - ζ ^ 5) * a 1) * pairwise_wronskian D a 2 3
          + -ζ * (4 * (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ)) * pairwise_wronskian D a 1 2
          + -ζ * (4 * (δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ)) * pairwise_wronskian D a 2 3 ∧
      scaled_cross_difference D δ (flat_case_split ζ 2 a) 1 + ζ * (scaled_cross_difference D δ a 3 - ζ ^ 4 * (a 1 * pairwise_wronskian D a 0 2))
        = 1 * ((4 * δ ζ - ζ ^ 5) * a 1) * pairwise_wronskian D a 0 2
          + 1 * (4 * (δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ)) * pairwise_wronskian D a 0 2 ∧
      scaled_cross_difference D δ (flat_case_split ζ 2 a) 2 + ζ ^ 2 * (scaled_cross_difference D δ a 2 - ζ ^ 4 * (a 1 * pairwise_wronskian D a 0 3 - a 3 * pairwise_wronskian D a 0 1))
        = ζ * ((4 * δ ζ - ζ ^ 5) * a 1) * pairwise_wronskian D a 0 3 + -ζ * ((4 * δ ζ - ζ ^ 5) * a 3) * pairwise_wronskian D a 0 1
          + ζ * (4 * (δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ)) * pairwise_wronskian D a 0 3
          + -ζ * (4 * (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ)) * pairwise_wronskian D a 0 1 ∧
      scaled_cross_difference D δ (flat_case_split ζ 2 a) 3 + ζ * (scaled_cross_difference D δ a 1 + ζ ^ 4 * (a 3 * pairwise_wronskian D a 0 2))
        = -1 * ((4 * δ ζ - ζ ^ 5) * a 3) * pairwise_wronskian D a 0 2
          + -1 * (4 * (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ)) * pairwise_wronskian D a 0 2 := by
  simp only [scaled_cross_difference, three_by_three_determinant_minor, pairwise_wronskian, Matrix.det_fin_three, flat_case_split]
  simp [Fin.succAbove, aeval_ne_zero_2]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem valuation_bound_on_shifted_tuple_expressions {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : approximation_sequence 2 w δ) (ζ : F)
    (hζ : ζ ^ 8 = -1) (aeval_ne_zero_2 : D ζ = 0) (delta_root_bound : w (4 * δ ζ - ζ ^ 5) ≤ w 2) (a : Fin 4 → F)
    (kernel_nonzero_3 : ∀ i, a i ≠ 0) :
    w (scaled_cross_difference D δ (flat_case_split ζ 2 a) 0 + ζ ^ 2 * (scaled_cross_difference D δ a 0 + ζ ^ 4 * (a 3 * pairwise_wronskian D a 1 2 + a 1 * pairwise_wronskian D a 2 3)))
        ≤ w 2 * (pair_sup D w a * norm_sup w a ^ 3) ∧
      w (scaled_cross_difference D δ (flat_case_split ζ 2 a) 1 + ζ * (scaled_cross_difference D δ a 3 - ζ ^ 4 * (a 1 * pairwise_wronskian D a 0 2)))
        ≤ w 2 * (pair_sup D w a * norm_sup w a ^ 3) ∧
      w (scaled_cross_difference D δ (flat_case_split ζ 2 a) 2 + ζ ^ 2 * (scaled_cross_difference D δ a 2 - ζ ^ 4 * (a 1 * pairwise_wronskian D a 0 3 - a 3 * pairwise_wronskian D a 0 1)))
        ≤ w 2 * (pair_sup D w a * norm_sup w a ^ 3) ∧
      w (scaled_cross_difference D δ (flat_case_split ζ 2 a) 3 + ζ * (scaled_cross_difference D δ a 1 + ζ ^ 4 * (a 3 * pairwise_wronskian D a 0 2)))
        ≤ w 2 * (pair_sup D w a * norm_sup w a ^ 3) := by
  have hnA : norm_sup w a ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (kernel_nonzero_3 0)))
    (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 0)))
  have hai : ∀ i, w (a i) ≤ norm_sup w a := fun i =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  have intertwining_structured_decomposition_partition_3 : ∀ i j, w (pairwise_wronskian D a i j) ≤ pair_sup D w a * norm_sup w a ^ 2 := fun i j => by
    rw [pair_sup, div_mul_cancel₀ _ (pow_ne_zero 2 hnA)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have hz : w ζ = 1 := by
    have z_sub_x_ne_zero : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
    rcases lt_trichotomy (w ζ) 1 with h | h | h
    · exact absurd z_sub_x_ne_zero (pow_lt_one₀ zero_le h (by norm_num)).ne
    · exact h
    · exact absurd z_sub_x_ne_zero (one_lt_pow₀ h (by norm_num)).ne'
  have h2' : w (2 : F) ≤ 1 := h2.le
  have h4 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact (mul_le_mul' h2' h2').trans (by rw [one_mul])
  have hE : ∀ i, w (4 * (δ (ζ * a i) - ζ * δ (a i) - a i * δ ζ)) ≤ w 2 * norm_sup w a := fun i => by
    have := hA.mul ζ (a i)
    rw [Nat.cast_ofNat, hz, one_mul] at this
    rw [map_mul]
    exact (mul_le_mul' h4 (this.trans (mul_le_mul' le_rfl (hai i)))).trans (by rw [one_mul])
  have hη : ∀ i, w ((4 * δ ζ - ζ ^ 5) * a i) ≤ w 2 * norm_sup w a := fun i => by
    rw [map_mul]; exact mul_le_mul' delta_root_bound (hai i)
  have term : ∀ c x i j, w c ≤ 1 → w x ≤ w 2 * norm_sup w a →
      w (c * x * pairwise_wronskian D a i j) ≤ w 2 * (pair_sup D w a * norm_sup w a ^ 3) := fun c x i j hc hx => by
    rw [map_mul, map_mul]
    refine (mul_le_mul' (mul_le_mul' hc hx) (intertwining_structured_decomposition_partition_3 i j)).trans (le_of_eq ?_)
    rw [one_mul, show norm_sup w a ^ 3 = norm_sup w a ^ 2 * norm_sup w a from pow_succ _ 2]
    ac_rfl
  have wz : w ζ ≤ 1 := hz.le
  have lie_algebra_result : w (-ζ) ≤ 1 := by rw [Valuation.map_neg]; exact wz
  have period_matrix_col0 : w (1 : F) ≤ 1 := by rw [map_one]
  have val_neg_le_one : w (-1 : F) ≤ 1 := by rw [Valuation.map_neg, map_one]
  obtain ⟨e0, e1, e2, ratio_bilinear_derivation_difference⟩ := shifted_tuple_identities D δ ζ aeval_ne_zero_2 a
  rw [e0, e1, e2, ratio_bilinear_derivation_difference]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact w.map_add_le (w.map_add_le (w.map_add_le (term _ _ _ _ lie_algebra_result (hη 3))
      (term _ _ _ _ lie_algebra_result (hη 1))) (term _ _ _ _ lie_algebra_result (hE 3))) (term _ _ _ _ lie_algebra_result (hE 1))
  · exact w.map_add_le (term _ _ _ _ period_matrix_col0 (hη 1)) (term _ _ _ _ period_matrix_col0 (hE 1))
  · exact w.map_add_le (w.map_add_le (w.map_add_le (term _ _ _ _ wz (hη 1))
      (term _ _ _ _ lie_algebra_result (hη 3))) (term _ _ _ _ wz (hE 1))) (term _ _ _ _ lie_algebra_result (hE 3))
  · exact w.map_add_le (term _ _ _ _ val_neg_le_one (hη 3)) (term _ _ _ _ val_neg_le_one (hE 3))

theorem valuation_of_8th_root_of_minus_one_is_one_v2 {F : Type} [Field F] (w : Valuation F Γ) (ζ : F) (hζ : ζ ^ 8 = -1) :
    w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with l | l | l
  · exact absurd h (pow_lt_one₀ zero_le l (by norm_num)).ne
  · exact l
  · exact absurd h (one_lt_pow₀ l (by norm_num)).ne'

theorem max_valuation_approximation_lemma {F : Type} [Field F] (w : Valuation F Γ) (N E : Γ) (x y u : F)
    (hu : w u = 1) (h : N * w (x - u * y) ≤ E) : max (N * w x) E = max (N * w y) E := by
  have hy : w (u * y) = w y := by rw [map_mul, hu, one_mul]
  have hx := w.map_add (x - u * y) (u * y)
  rw [sub_add_cancel] at hx
  have hy' := w.map_sub x (x - u * y)
  rw [sub_sub_cancel, hy] at hy'
  apply le_antisymm
  · refine max_le ?_ (le_max_right _ _)
    rcases le_total (w (x - u * y)) (w (u * y)) with l | l
    · rw [max_eq_right l, hy] at hx
      exact (mul_le_mul_right hx N).trans (le_max_left _ _)
    · rw [max_eq_left l] at hx
      exact ((mul_le_mul_right hx N).trans h).trans (le_max_right _ _)
  · refine max_le ?_ (le_max_right _ _)
    rcases le_total (w x) (w (x - u * y)) with l | l
    · rw [max_eq_right l] at hy'
      exact ((mul_le_mul_right hy' N).trans h).trans (le_max_right _ _)
    · rw [max_eq_left l] at hy'
      exact (mul_le_mul_right hy' N).trans (le_max_left _ _)

theorem permuted_tuple_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (ζ : F) (a : Fin 4 → F) :
    scaled_cross_difference D δ ![a 2, ζ * a 1, a 0, ζ * a 3] 0 = scaled_cross_difference D δ (flat_case_split ζ 2 a) 2 := by
  simp only [scaled_cross_difference, three_by_three_determinant_minor]
  congr 1
  simp only [Matrix.det_fin_three]
  simp [Fin.succAbove, flat_case_split]
  ring

theorem swap_tuple_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) : scaled_cross_difference D δ ![a 2, a 3, a 0, a 1] 0 = scaled_cross_difference D δ a 2 := by
  simp only [scaled_cross_difference, three_by_three_determinant_minor]
  congr 1
  simp only [Matrix.det_fin_three]
  simp [Fin.succAbove]
  ring

theorem valuation_eq_index2_shifted_vs_base {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : approximation_sequence 2 w δ)
    (ζ : F) (hζ : ζ ^ 8 = -1) (aeval_ne_zero_2 : D ζ = 0) (delta_root_bound : w (4 * δ ζ - ζ ^ 5) ≤ w 2)
    (a : Fin 4 → F) (hs : sub_equiv_inductive D a) (hq : term_qmmesj w (flat_case_split ζ 2 a) < 1) :
    log_cubed_bound (max (Le_one_valuation_le_one D w δ (four_permutations 2 (flat_case_split ζ 2 a))) (w 2 * max (pair_sup D w a) (def_valuation_family_main_theorem_8 D w δ a) ^ 2)) =
      log_cubed_bound (max (Le_one_valuation_le_one D w δ (four_permutations 2 a)) (w 2 * max (pair_sup D w a) (def_valuation_family_main_theorem_8 D w δ a) ^ 2)) := by
  have hz := valuation_of_8th_root_of_minus_one_is_one_v2 w ζ hζ
  have h_z_support : w (ζ ^ 4) = 1 := by rw [map_pow, hz, one_pow]
  have hb : flat_case_split ζ 2 a = ![a 0, ζ * a 3, a 2, ζ * a 1] := rfl
  have hnb : norm_sup w (flat_case_split ζ 2 a) = norm_sup w a := by
    rw [hb]; simp only [norm_sup, fin4_sup_as_nested_max_valuation_equivalence_properties_3]; simp [hz]; ac_rfl
  obtain ⟨relative_measure_of_cell_submodule, height_2_forces_zero⟩ := small_valuation_implies_strict_min_bound w (flat_case_split ζ 2 a) (hs.ne 0) hq
  rw [hnb] at relative_measure_of_cell_submodule height_2_forces_zero
  have h_l_exists_2 : w (a 0) < norm_sup w a := relative_measure_of_cell_submodule
  have hp_result : w (a 3) < norm_sup w a := by
    have e : w ((flat_case_split ζ 2 a) 1) = w (a 3) := by rw [hb]; simp [hz]
    rwa [e] at height_2_forces_zero
  obtain ⟨e1, e2⟩ := min_valuation_unique_pair_under_eighth_power_identity w a hs.eq 1 2 (by decide) (fun m h1 h2 => by
    fin_cases m
    · exact h_l_exists_2
    · exact absurd rfl h1
    · exact absurd rfl h2
    · exact hp_result)
  have valuation_bound_submodule_2 : norm_sup w a ≠ 0 := by rw [← e1]; exact (Valuation.ne_zero_iff w).mpr (hs.ne 1)
  have hc : four_permutations 2 (flat_case_split ζ 2 a) = ![a 2, ζ * a 1, a 0, ζ * a 3] := by
    funext i; fin_cases i <;> rfl
  have hc' : four_permutations 2 a = ![a 2, a 3, a 0, a 1] := by funext i; fin_cases i <;> rfl
  have hnc : norm_sup w (four_permutations 2 (flat_case_split ζ 2 a)) = norm_sup w a := by rw [valuation_min_invariant_under_cyclic_shift, hnb]
  have nonunit_shift_result : norm_sup w (four_permutations 2 a) = norm_sup w a := valuation_min_invariant_under_cyclic_shift w a 2
  have hu1 : Le_one_valuation_le_one D w δ (four_permutations 2 (flat_case_split ζ 2 a)) = norm_sup w a * w (def_valuation_family_main_theorem_4 D δ (four_permutations 2 (flat_case_split ζ 2 a))) := by
    unfold Le_one_valuation_le_one; rw [hnc, if_pos]; rw [hc]; exact e2
  have unit_factorization_cond : Le_one_valuation_le_one D w δ (four_permutations 2 a) = norm_sup w a * w (def_valuation_family_main_theorem_4 D δ (four_permutations 2 a)) := by
    unfold Le_one_valuation_le_one; rw [nonunit_shift_result, if_pos]; rw [hc']; exact e2
  have ha : ∀ i, w (a i) ≤ norm_sup w a := fun i => Finset.le_sup (f := fun i => w (a i))
    (Finset.mem_univ i)
  have intertwining_structured_decomposition_partition_3 : ∀ i j, w (pairwise_wronskian D a i j) ≤ pair_sup D w a * norm_sup w a ^ 2 := fun i j => by
    unfold pair_sup; rw [div_mul_cancel₀ _ (pow_ne_zero 2 valuation_bound_submodule_2)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D a q.1 q.2)) (Finset.mem_univ (i, j))
  have hmi : ∀ k, w (scaled_cross_difference D δ a k) ≤ def_valuation_family_main_theorem_8 D w δ a * norm_sup w a ^ 3 := fun k => by
    have h1 : extended_model D w δ a k ≤ def_valuation_family_main_theorem_8 D w δ a := Finset.le_sup (f := extended_model D w δ a) (Finset.mem_univ k)
    calc w (scaled_cross_difference D δ a k) = extended_model D w δ a k * norm_sup w a ^ 3 := by
          rw [extended_model, div_mul_cancel₀ _ (pow_ne_zero 3 valuation_bound_submodule_2)]
      _ ≤ _ := mul_le_mul_left h1 _
  obtain ⟨M, hM⟩ : ∃ M, M = max (pair_sup D w a) (def_valuation_family_main_theorem_8 D w δ a) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = M * norm_sup w a ^ 3 := ⟨_, rfl⟩
  have measurable_g : w (scaled_cross_difference D δ a 2) ≤ G :=
    (hmi 2).trans (by rw [hG, hM]; exact mul_le_mul_left (le_max_right _ _) _)
  have point_map_eval : ∀ i j l, w (a i * pairwise_wronskian D a j l) ≤ G := fun i j l => by
    rw [map_mul]
    calc w (a i) * w (pairwise_wronskian D a j l) ≤ norm_sup w a * (pair_sup D w a * norm_sup w a ^ 2) := mul_le_mul' (ha i) (intertwining_structured_decomposition_partition_3 j l)
      _ = pair_sup D w a * norm_sup w a ^ 3 := by
          rw [show norm_sup w a ^ 3 = norm_sup w a * norm_sup w a ^ 2 from pow_succ' _ 2]; ac_rfl
      _ ≤ G := by rw [hG, hM]; exact mul_le_mul_left (le_max_left _ _) _
  obtain ⟨-, -, valuation_descend, -⟩ := valuation_bound_on_shifted_tuple_expressions D w δ h2 hA ζ hζ aeval_ne_zero_2 delta_root_bound a hs.ne
  obtain ⟨m, hm⟩ : ∃ m, m = scaled_cross_difference D δ a 2 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = a 1 * pairwise_wronskian D a 0 3 - a 3 * pairwise_wronskian D a 0 1 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = scaled_cross_difference D δ (flat_case_split ζ 2 a) 2 + ζ ^ 2 * (m - ζ ^ 4 * Q) := ⟨_, rfl⟩
  rw [← hm, ← hQ, ← he] at valuation_descend
  rw [← hm] at measurable_g
  have const_fn_bound : w e ≤ w 2 * G := valuation_descend.trans (mul_le_mul_right (by
    rw [hG, hM]; exact mul_le_mul_left (le_max_left _ _) _) _)
  have h_g_le_g' : w e ≤ G := const_fn_bound.trans (mul_le_of_le_one_left' h2.le)
  have canonical_in_open : w Q ≤ G := by rw [hQ]; exact Valuation.map_sub_le w (point_map_eval 1 0 3) (point_map_eval 3 0 1)
  obtain ⟨X, hX⟩ : ∃ X, X = -(ζ ^ 2 * (m - ζ ^ 4 * Q)) := ⟨_, rfl⟩
  have hGX : w X ≤ G := by
    rw [hX, Valuation.map_neg, map_mul, map_pow, hz, one_pow, one_mul]
    exact Valuation.map_sub_le w measurable_g (by rw [map_mul, h_z_support, one_mul]; exact canonical_in_open)
  have h_degree_bound_13 : a 1 * pairwise_wronskian D a 0 3 - a 3 * pairwise_wronskian D a 0 1 = a 0 * pairwise_wronskian D a 1 3 := by simp only [pairwise_wronskian]; ring
  have hp1 : pairwise_wronskian D ![a 2, ζ * a 1, a 0, ζ * a 3] 1 3 = ζ ^ 2 * pairwise_wronskian D a 1 3 := by
    simp [pairwise_wronskian, aeval_ne_zero_2]; ring
  have hp2 : pairwise_wronskian D ![a 2, ζ * a 1, a 0, ζ * a 3] 2 3 = ζ * pairwise_wronskian D a 0 3 := by
    simp [pairwise_wronskian, aeval_ne_zero_2]; ring
  have hp3 : pairwise_wronskian D ![a 2, a 3, a 0, a 1] 1 3 = -pairwise_wronskian D a 1 3 := by simp [pairwise_wronskian]
  have nonneg_eight_m0 : pairwise_wronskian D ![a 2, a 3, a 0, a 1] 2 3 = pairwise_wronskian D a 0 1 := by simp [pairwise_wronskian]
  have hb2 : scaled_cross_difference D δ (flat_case_split ζ 2 a) 2 = e + X := by rw [he, hX]; ring
  have hA1 : def_valuation_family_main_theorem_4 D δ (four_permutations 2 (flat_case_split ζ 2 a)) =
      ((e + X) ^ 2 + ζ * a 1 * a 0 * (ζ ^ 2 * pairwise_wronskian D a 1 3) * (ζ * pairwise_wronskian D a 0 3)) / a 2 ^ 7 := by
    rw [hc]; unfold def_valuation_family_main_theorem_4; rw [permuted_tuple_identity, hb2, hp1, hp2]; rfl
  have hA2 : def_valuation_family_main_theorem_4 D δ (four_permutations 2 a) =
      (m ^ 2 + a 3 * a 0 * (-pairwise_wronskian D a 1 3) * pairwise_wronskian D a 0 1) / a 2 ^ 7 := by
    rw [hc']; unfold def_valuation_family_main_theorem_4; rw [swap_tuple_identity, ← hm, hp3, nonneg_eight_m0]; rfl
  obtain ⟨T, hT⟩ : ∃ T, T = 2 * (m * (a 0 * pairwise_wronskian D a 1 3) +
      ζ ^ 4 * ((a 0 * pairwise_wronskian D a 1 3) * (a 3 * pairwise_wronskian D a 0 1)) + X * e) + e ^ 2 := ⟨_, rfl⟩
  have h7 : a 2 ^ 7 ≠ 0 := pow_ne_zero 7 (hs.ne 2)
  have hdiff : (def_valuation_family_main_theorem_4 D δ (four_permutations 2 (flat_case_split ζ 2 a)) - ζ ^ 4 * def_valuation_family_main_theorem_4 D δ (four_permutations 2 a)) * a 2 ^ 7 = T := by
    rw [hA1, hA2, sub_mul, div_mul_cancel₀ _ h7, mul_assoc (ζ ^ 4), div_mul_cancel₀ _ h7]
    rw [hT, hX, hQ]
    linear_combination (-2 * m * (a 1 * pairwise_wronskian D a 0 3 - a 3 * pairwise_wronskian D a 0 1) +
      ζ ^ 4 * (a 1 * pairwise_wronskian D a 0 3 - a 3 * pairwise_wronskian D a 0 1) ^ 2) * hζ +
      (2 * m - ζ ^ 4 * (a 1 * pairwise_wronskian D a 0 3 - a 3 * pairwise_wronskian D a 0 1)) * h_degree_bound_13
  have subordinate_pair_2 : w T ≤ w 2 * (G * G) := by
    rw [hT]
    refine Valuation.map_add_le w ?_ ?_
    · rw [map_mul]
      refine mul_le_mul_right ?_ _
      refine Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_
      · rw [map_mul]; exact mul_le_mul' measurable_g (point_map_eval 0 1 3)
      · rw [map_mul, h_z_support, one_mul, map_mul]; exact mul_le_mul' (point_map_eval 0 1 3) (point_map_eval 3 0 1)
      · rw [map_mul]; exact mul_le_mul' hGX h_g_le_g'
    · rw [map_pow, pow_two, ← mul_assoc]; exact mul_le_mul' const_fn_bound h_g_le_g'
  have v_le_bound_expr : norm_sup w a * w (def_valuation_family_main_theorem_4 D δ (four_permutations 2 (flat_case_split ζ 2 a)) - ζ ^ 4 * def_valuation_family_main_theorem_4 D δ (four_permutations 2 a)) ≤
      w 2 * M ^ 2 := by
    have pos : 0 < norm_sup w a ^ 6 := zero_lt_iff.mpr (pow_ne_zero 6 valuation_bound_submodule_2)
    rw [← mul_le_mul_iff_left₀ pos]
    calc norm_sup w a * w (def_valuation_family_main_theorem_4 D δ (four_permutations 2 (flat_case_split ζ 2 a)) - ζ ^ 4 * def_valuation_family_main_theorem_4 D δ (four_permutations 2 a)) * norm_sup w a ^ 6
        = w T := by
          rw [← hdiff, map_mul, map_pow, e2,
            show norm_sup w a ^ 7 = norm_sup w a ^ 6 * norm_sup w a from pow_succ _ 6]
          ac_rfl
      _ ≤ w 2 * (G * G) := subordinate_pair_2
      _ = w 2 * M ^ 2 * norm_sup w a ^ 6 := by
          rw [hG, pow_two, show norm_sup w a ^ 6 = norm_sup w a ^ 3 * norm_sup w a ^ 3 by rw [← pow_add]]; ac_rfl
  rw [hu1, unit_factorization_cond, ← hM, max_valuation_approximation_lemma w _ _ _ _ _ h_z_support v_le_bound_expr]

theorem valuation_of_8th_root_of_neg_one_is_one_valuation_equivalence_properties_3 {F : Type} [Field F] (w : Valuation F Γ) (ζ : F) (hζ : ζ ^ 8 = -1) :
    w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with l | e | g
  · exact absurd h (pow_lt_one₀ zero_le l (by norm_num)).ne
  · exact e
  · exact absurd h (one_lt_pow₀ g (by norm_num)).ne'

theorem max_valuation_coincidence {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (s t : Γ)
    (h : s * w (x - y) ≤ t) : max (s * w x) t = max (s * w y) t := by
  have key : ∀ u v : F, s * w (u - v) ≤ t → max (s * w u) t ≤ max (s * w v) t := by
    intro u v huv
    refine max_le ?_ (le_max_right _ _)
    have hu : w u ≤ max (w v) (w (u - v)) := by
      have e : u = v + (u - v) := by ring
      calc w u = w (v + (u - v)) := congrArg w e
        _ ≤ _ := w.map_add _ _
    rcases le_max_iff.mp hu with l | l
    · exact (mul_le_mul' le_rfl l).trans (le_max_left _ _)
    · exact ((mul_le_mul' le_rfl l).trans huv).trans (le_max_right _ _)
  exact le_antisymm (key x y h) (key y x (by rw [Valuation.map_sub_swap]; exact h))

theorem shift_negation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) :
    scaled_cross_difference D δ (four_permutations 3 b) 0 = -scaled_cross_difference D δ b 3 ∧ scaled_cross_difference D δ (four_permutations 1 b) 0 = -scaled_cross_difference D δ b 1 := by
  constructor <;> simp [scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three, four_permutations, Fin.succAbove] <;> ring

theorem expansion_identity_valuation_equivalence_properties {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (ζ : F) (hζ : ζ ^ 8 = -1) (aeval_ne_zero_2 : D ζ = 0) (a : Fin 4 → F) (ha : a 1 ≠ 0)
    (hz : ζ ≠ 0) :
    (def_valuation_family_main_theorem_4 D δ (four_permutations 3 (flat_case_split ζ 2 a)) - ζ ^ 3 * def_valuation_family_main_theorem_4 D δ (four_permutations 1 a)) * (ζ ^ 7 * a 1 ^ 7) =
      (scaled_cross_difference D δ (flat_case_split ζ 2 a) 3 + ζ * (scaled_cross_difference D δ a 1 + ζ ^ 4 * (a 3 * pairwise_wronskian D a 0 2))) ^ 2 -
        2 * (scaled_cross_difference D δ (flat_case_split ζ 2 a) 3 + ζ * (scaled_cross_difference D δ a 1 + ζ ^ 4 * (a 3 * pairwise_wronskian D a 0 2))) *
          (ζ * scaled_cross_difference D δ a 1 + ζ ^ 5 * (a 3 * pairwise_wronskian D a 0 2)) +
        2 * ζ ^ 2 * scaled_cross_difference D δ a 1 ^ 2 + 2 * ζ ^ 6 * scaled_cross_difference D δ a 1 * (a 3 * pairwise_wronskian D a 0 2) := by
  obtain ⟨h3, -⟩ := shift_negation D δ (flat_case_split ζ 2 a)
  obtain ⟨-, h1⟩ := shift_negation D δ a
  have e1 : def_valuation_family_main_theorem_4 D δ (four_permutations 3 (flat_case_split ζ 2 a)) * (ζ ^ 7 * a 1 ^ 7) =
      scaled_cross_difference D δ (flat_case_split ζ 2 a) 3 ^ 2 + ζ ^ 2 * (a 2 * a 3 * pairwise_wronskian D a 0 2 * pairwise_wronskian D a 0 3) := by
    rw [def_valuation_family_main_theorem_4, h3]
    have c0 : four_permutations 3 (flat_case_split ζ 2 a) 0 = ζ * a 1 := rfl
    have c1 : four_permutations 3 (flat_case_split ζ 2 a) 1 = a 2 := rfl
    have c2 : four_permutations 3 (flat_case_split ζ 2 a) 2 = ζ * a 3 := rfl
    have matrix_divisibility_implies_subspace_preservation : four_permutations 3 (flat_case_split ζ 2 a) 3 = a 0 := rfl
    simp only [pairwise_wronskian, c0, c1, c2, matrix_divisibility_implies_subspace_preservation, Derivation.leibniz, aeval_ne_zero_2, smul_eq_mul, mul_zero, add_zero]
    rw [show ζ ^ 7 * a 1 ^ 7 = (ζ * a 1) ^ 7 by ring,
      div_mul_cancel₀ _ (pow_ne_zero _ (mul_ne_zero hz ha))]
    ring
  have e2 : def_valuation_family_main_theorem_4 D δ (four_permutations 1 a) * a 1 ^ 7 =
      scaled_cross_difference D δ a 1 ^ 2 - a 0 * a 3 * pairwise_wronskian D a 0 2 * pairwise_wronskian D a 2 3 := by
    rw [def_valuation_family_main_theorem_4, h1]
    have c0 : four_permutations 1 a 0 = a 1 := rfl
    have c1 : four_permutations 1 a 1 = a 0 := rfl
    have c2 : four_permutations 1 a 2 = a 3 := rfl
    have matrix_divisibility_implies_subspace_preservation : four_permutations 1 a 3 = a 2 := rfl
    simp only [pairwise_wronskian, c0, c1, c2, matrix_divisibility_implies_subspace_preservation]
    rw [div_mul_cancel₀ _ (pow_ne_zero _ ha)]
    ring
  simp only [pairwise_wronskian] at e1 e2 ⊢
  linear_combination e1 - ζ ^ 10 * e2 +
    (ζ ^ 2 * (a 3 * (a 0 * D (a 2) - a 2 * D (a 0)) * (a 0 * (a 2 * D (a 3) - a 3 * D (a 2)) +
      a 3 * (a 0 * D (a 2) - a 2 * D (a 0))) - scaled_cross_difference D δ a 1 ^ 2)) * hζ

theorem valuation_eq_index3_shifted_vs_base {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : approximation_sequence 2 w δ)
    (ζ : F) (hζ : ζ ^ 8 = -1) (aeval_ne_zero_2 : D ζ = 0) (delta_root_bound : w (4 * δ ζ - ζ ^ 5) ≤ w 2)
    (a : Fin 4 → F) (hs : sub_equiv_inductive D a) (hq : term_qmmesj w (flat_case_split ζ 2 a) < 1) :
    log_cubed_bound (max (Le_one_valuation_le_one D w δ (four_permutations 3 (flat_case_split ζ 2 a))) (w 2 * max (pair_sup D w a) (def_valuation_family_main_theorem_8 D w δ a) ^ 2)) =
      log_cubed_bound (max (Le_one_valuation_le_one D w δ (four_permutations 1 a)) (w 2 * max (pair_sup D w a) (def_valuation_family_main_theorem_8 D w δ a) ^ 2)) := by
  have kernel_nonzero_3 := hs.ne
  have valuation_of_8th_root_of_minus_one_is_one_valuation_monotone_map_and_property_z := valuation_of_8th_root_of_neg_one_is_one_valuation_equivalence_properties_3 w ζ hζ
  have hz : ζ ≠ 0 := fun e => by rw [e, map_zero] at valuation_of_8th_root_of_minus_one_is_one_valuation_monotone_map_and_property_z; exact zero_ne_one valuation_of_8th_root_of_minus_one_is_one_valuation_monotone_map_and_property_z
  have hpos : 0 < norm_sup w a := lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (kernel_nonzero_3 0)))
    (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 0))
  have hN : norm_sup w a ≠ 0 := hpos.ne'
  have h_last_6 : norm_sup w (flat_case_split ζ 2 a) = norm_sup w a := by
    simp only [norm_sup, fin4_sup_as_nested_max_valuation_equivalence_properties_3]
    simp [flat_case_split, valuation_of_8th_root_of_minus_one_is_one_valuation_monotone_map_and_property_z]
    ac_rfl
  obtain ⟨p0, p1⟩ := small_valuation_implies_strict_min_bound w (flat_case_split ζ 2 a) (kernel_nonzero_3 0) hq
  rw [h_last_6] at p0 p1
  have h_nonvanishing_6 : w (a 0) < norm_sup w a := p0
  have weakly_constructible_eta : w (a 3) < norm_sup w a := by
    have e : flat_case_split ζ 2 a 1 = ζ * a 3 := rfl
    rwa [e, map_mul, valuation_of_8th_root_of_minus_one_is_one_valuation_monotone_map_and_property_z, one_mul] at p1
  obtain ⟨g23_has_valuation_one, -⟩ := min_valuation_unique_pair_under_eighth_power_identity w a hs.eq 1 2 (by decide) (fun m h1 h2 => by
      fin_cases m
      · exact h_nonvanishing_6
      · exact absurd rfl h1
      · exact absurd rfl h2
      · exact weakly_constructible_eta)
  have c0 : w (four_permutations 3 (flat_case_split ζ 2 a) 0) = norm_sup w a := by
    show w (ζ * a 1) = norm_sup w a
    rw [map_mul, valuation_of_8th_root_of_minus_one_is_one_valuation_monotone_map_and_property_z, one_mul, g23_has_valuation_one]
  have n1 : Le_one_valuation_le_one D w δ (four_permutations 3 (flat_case_split ζ 2 a)) = norm_sup w a * w (def_valuation_family_main_theorem_4 D δ (four_permutations 3 (flat_case_split ζ 2 a))) := by
    rw [Le_one_valuation_le_one, valuation_min_invariant_under_cyclic_shift, h_last_6, if_pos c0]
  have norm_of_two_eq_half : Le_one_valuation_le_one D w δ (four_permutations 1 a) = norm_sup w a * w (def_valuation_family_main_theorem_4 D δ (four_permutations 1 a)) := by
    rw [Le_one_valuation_le_one, valuation_min_invariant_under_cyclic_shift, if_pos (show w (four_permutations 1 a 0) = norm_sup w a from g23_has_valuation_one)]
  rw [n1, norm_of_two_eq_half]
  congr 1
  set M := max (pair_sup D w a) (def_valuation_family_main_theorem_8 D w δ a) with hM
  have hm : w (scaled_cross_difference D δ a 1) ≤ M * norm_sup w a ^ 3 := by
    calc w (scaled_cross_difference D δ a 1) = extended_model D w δ a 1 * norm_sup w a ^ 3 := (div_mul_cancel₀ _ (pow_ne_zero _ hN)).symm
      _ ≤ M * norm_sup w a ^ 3 := mul_le_mul' ((Finset.le_sup (f := extended_model D w δ a)
          (Finset.mem_univ 1)).trans (le_max_right _ _)) le_rfl
  have hp : w (a 3 * pairwise_wronskian D a 0 2) ≤ M * norm_sup w a ^ 3 := by
    have intertwining_structured_decomposition_partition_3 : w (pairwise_wronskian D a 0 2) ≤ pair_sup D w a * norm_sup w a ^ 2 := by
      rw [pair_sup, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D a q.1 q.2))
        (Finset.mem_univ (0, 2))
    calc w (a 3 * pairwise_wronskian D a 0 2) = w (a 3) * w (pairwise_wronskian D a 0 2) := map_mul _ _ _
      _ ≤ norm_sup w a * (pair_sup D w a * norm_sup w a ^ 2) :=
          mul_le_mul' (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 3)) intertwining_structured_decomposition_partition_3
      _ = pair_sup D w a * norm_sup w a ^ 3 := by
          rw [show norm_sup w a ^ 3 = norm_sup w a ^ 2 * norm_sup w a from pow_succ _ 2]; ac_rfl
      _ ≤ M * norm_sup w a ^ 3 := mul_le_mul' (le_max_left _ _) le_rfl
  set Q := M * norm_sup w a ^ 3 with hQ
  have hE : w (scaled_cross_difference D δ (flat_case_split ζ 2 a) 3 + ζ * (scaled_cross_difference D δ a 1 + ζ ^ 4 * (a 3 * pairwise_wronskian D a 0 2))) ≤
      w 2 * Q :=
    (valuation_bound_on_shifted_tuple_expressions D w δ h2 hA ζ hζ aeval_ne_zero_2 delta_root_bound a kernel_nonzero_3).2.2.2.trans
      (mul_le_mul' le_rfl (mul_le_mul' (le_max_left _ _) le_rfl))
  have h_adjoin_le_q : w (scaled_cross_difference D δ (flat_case_split ζ 2 a) 3 + ζ * (scaled_cross_difference D δ a 1 + ζ ^ 4 * (a 3 * pairwise_wronskian D a 0 2))) ≤ Q :=
    hE.trans (by simpa using mul_le_mul' h2.le (le_refl Q))
  have hS : w (ζ * scaled_cross_difference D δ a 1 + ζ ^ 5 * (a 3 * pairwise_wronskian D a 0 2)) ≤ Q :=
    Valuation.map_add_le _ (by rw [map_mul, valuation_of_8th_root_of_minus_one_is_one_valuation_monotone_map_and_property_z, one_mul]; exact hm)
      (by rw [map_mul, map_pow, valuation_of_8th_root_of_minus_one_is_one_valuation_monotone_map_and_property_z, one_pow, one_mul]; exact hp)
  have hR : w ((scaled_cross_difference D δ (flat_case_split ζ 2 a) 3 + ζ * (scaled_cross_difference D δ a 1 + ζ ^ 4 * (a 3 * pairwise_wronskian D a 0 2))) ^ 2 -
        2 * (scaled_cross_difference D δ (flat_case_split ζ 2 a) 3 + ζ * (scaled_cross_difference D δ a 1 + ζ ^ 4 * (a 3 * pairwise_wronskian D a 0 2))) *
          (ζ * scaled_cross_difference D δ a 1 + ζ ^ 5 * (a 3 * pairwise_wronskian D a 0 2)) +
        2 * ζ ^ 2 * scaled_cross_difference D δ a 1 ^ 2 + 2 * ζ ^ 6 * scaled_cross_difference D δ a 1 * (a 3 * pairwise_wronskian D a 0 2)) ≤
      w 2 * Q ^ 2 := by
    refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_sub_le _ ?_ ?_) ?_) ?_
    · rw [map_pow, sq]
      calc _ ≤ (w 2 * Q) * Q := mul_le_mul' hE h_adjoin_le_q
        _ = w 2 * Q ^ 2 := by rw [sq, mul_assoc]
    · rw [map_mul, map_mul]
      calc _ ≤ w 2 * Q * Q := mul_le_mul' (mul_le_mul' le_rfl h_adjoin_le_q) hS
        _ = w 2 * Q ^ 2 := by rw [sq, mul_assoc]
    · rw [map_mul, map_mul, map_pow, map_pow, valuation_of_8th_root_of_minus_one_is_one_valuation_monotone_map_and_property_z, one_pow, mul_one, sq]
      calc _ ≤ w 2 * (Q * Q) := mul_le_mul' le_rfl (mul_le_mul' hm hm)
        _ = w 2 * Q ^ 2 := by rw [sq]
    · rw [map_mul, map_mul, map_mul, map_pow, valuation_of_8th_root_of_minus_one_is_one_valuation_monotone_map_and_property_z, one_pow, mul_one]
      calc _ ≤ w 2 * Q * Q := mul_le_mul' (mul_le_mul' le_rfl hm) hp
        _ = w 2 * Q ^ 2 := by rw [sq, mul_assoc]
  have h7 : w (def_valuation_family_main_theorem_4 D δ (four_permutations 3 (flat_case_split ζ 2 a)) - ζ ^ 3 * def_valuation_family_main_theorem_4 D δ (four_permutations 1 a)) * norm_sup w a ^ 7 ≤
      w 2 * Q ^ 2 := by
    have e := congrArg w (expansion_identity_valuation_equivalence_properties D δ ζ hζ aeval_ne_zero_2 a (kernel_nonzero_3 1) hz)
    rw [map_mul, map_mul, map_pow, map_pow, valuation_of_8th_root_of_minus_one_is_one_valuation_monotone_map_and_property_z, one_pow, one_mul, g23_has_valuation_one] at e
    rw [e]
    exact hR
  have key : norm_sup w a * w (def_valuation_family_main_theorem_4 D δ (four_permutations 3 (flat_case_split ζ 2 a)) - ζ ^ 3 * def_valuation_family_main_theorem_4 D δ (four_permutations 1 a)) ≤
      w 2 * M ^ 2 := by
    refine le_of_mul_le_mul_right (a := norm_sup w a ^ 6) ?_ (pow_pos hpos 6)
    calc _ = w (def_valuation_family_main_theorem_4 D δ (four_permutations 3 (flat_case_split ζ 2 a)) - ζ ^ 3 * def_valuation_family_main_theorem_4 D δ (four_permutations 1 a)) * norm_sup w a ^ 7 := by
          rw [show norm_sup w a ^ 7 = norm_sup w a * norm_sup w a ^ 6 by rw [← pow_succ']]; ac_rfl
      _ ≤ w 2 * Q ^ 2 := h7
      _ = w 2 * M ^ 2 * norm_sup w a ^ 6 := by
          rw [hQ, mul_pow, ← pow_mul, mul_assoc]
  rw [max_valuation_coincidence w _ _ _ _ key, map_mul, map_pow, valuation_of_8th_root_of_minus_one_is_one_valuation_monotone_map_and_property_z, one_pow, one_mul]

theorem polynomial_identity_z8_neg1 {F : Type} [Field F] (x0 x1 C0prime_lower_bound n0_cubed_le_n z ring_hom_specialization h_coeff_val lin_comb_bound_2 m e : F)
    (hz : z ^ 8 = -1) (heq : x0 ^ 8 + n0_cubed_le_n ^ 8 = x1 ^ 8 + C0prime_lower_bound ^ 8)
    (hp : x0 * ring_hom_specialization - x1 * h_coeff_val + n0_cubed_le_n * lin_comb_bound_2 = 0) :
    x0 ^ 7 * (e - z ^ 2 * (m - z ^ 4 * (x1 * h_coeff_val - n0_cubed_le_n * lin_comb_bound_2))) ^ 2 +
        -(z ^ 2 * ring_hom_specialization) * (C0prime_lower_bound ^ 8 * (z * x1) * (z * h_coeff_val) +
          (x0 ^ 8 - (z * n0_cubed_le_n) ^ 8) * x0 * -(z ^ 2 * ring_hom_specialization)) -
      z ^ 4 * (x0 ^ 7 * m ^ 2 + ring_hom_specialization * (C0prime_lower_bound ^ 8 * n0_cubed_le_n * lin_comb_bound_2 + (x0 ^ 8 - x1 ^ 8) * x0 * ring_hom_specialization)) =
    2 * (x0 ^ 8 * m * ring_hom_specialization - z ^ 4 * x1 * C0prime_lower_bound ^ 8 * ring_hom_specialization * h_coeff_val + z ^ 4 * x0 * n0_cubed_le_n ^ 8 * ring_hom_specialization ^ 2) +
      x0 ^ 7 * e * (e - 2 * z ^ 2 * (m - z ^ 4 * x0 * ring_hom_specialization)) := by
  linear_combination
    (x0 * (lin_comb_bound_2 ^ 2 * x0 ^ 6 * n0_cubed_le_n ^ 2 * z ^ 4 - 2 * lin_comb_bound_2 * h_coeff_val * x0 ^ 6 * x1 * n0_cubed_le_n * z ^ 4 +
      2 * lin_comb_bound_2 * m * x0 ^ 6 * n0_cubed_le_n + h_coeff_val ^ 2 * x0 ^ 6 * x1 ^ 2 * z ^ 4 - 2 * h_coeff_val * m * x0 ^ 6 * x1 -
      ring_hom_specialization ^ 2 * n0_cubed_le_n ^ 8 * z ^ 4)) * hz +
    (-(ring_hom_specialization ^ 2 * x0 * z ^ 4)) * heq +
    (-(lin_comb_bound_2 * x0 ^ 7 * n0_cubed_le_n * z ^ 4) + h_coeff_val * x0 ^ 7 * x1 * z ^ 4 + ring_hom_specialization * x0 ^ 8 * z ^ 4 -
      ring_hom_specialization * C0prime_lower_bound ^ 8 * z ^ 4 - 2 * e * x0 ^ 7 * z ^ 6 - 2 * m * x0 ^ 7) * hp

theorem max_valuation_coincidence_renamed {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N E : Γ)
    (h : N * w (x - y) ≤ E) : max (N * w x) E = max (N * w y) E := by
  have k : ∀ u v : F, N * w (u - v) ≤ E → max (N * w u) E ≤ max (N * w v) E := by
    intro u v huv
    refine max_le ?_ (le_max_right _ _)
    have hu : w u ≤ max (w v) (w (u - v)) := by
      have := w.map_add v (u - v)
      rwa [add_sub_cancel] at this
    rcases le_max_iff.mp hu with l | l
    · exact (mul_le_mul_right l N).trans (le_max_left _ _)
    · exact ((mul_le_mul_right l N).trans huv).trans (le_max_right _ _)
  refine le_antisymm (k x y h) (k y x ?_)
  rwa [Valuation.map_sub_swap]

theorem valuation_of_8th_root_of_neg_one_is_one_v2 {F : Type} [Field F] (w : Valuation F Γ) (ζ : F) (hζ : ζ ^ 8 = -1) :
    w ζ = 1 := by
  have z_sub_x_ne_zero : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with l | l | l
  · exact absurd z_sub_x_ne_zero (ne_of_lt (pow_lt_one₀ zero_le l (by norm_num)))
  · exact l
  · exact absurd z_sub_x_ne_zero (ne_of_gt (one_lt_pow₀ l (by norm_num)))

theorem valuation_eq_index0_shifted_vs_base {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : approximation_sequence 2 w δ)
    (ζ : F) (hζ : ζ ^ 8 = -1) (aeval_ne_zero_2 : D ζ = 0) (delta_root_bound : w (4 * δ ζ - ζ ^ 5) ≤ w 2)
    (a : Fin 4 → F) (hs : sub_equiv_inductive D a) (hq : term_qmmesj w (flat_case_split ζ 2 a) < 1) :
    log_cubed_bound (max (Le_one_valuation_le_one D w δ (four_permutations 0 (flat_case_split ζ 2 a))) (w 2 * max (pair_sup D w a) (def_valuation_family_main_theorem_8 D w δ a) ^ 2)) =
      log_cubed_bound (max (Le_one_valuation_le_one D w δ (four_permutations 0 a)) (w 2 * max (pair_sup D w a) (def_valuation_family_main_theorem_8 D w δ a) ^ 2)) := by
  have hwz := valuation_of_8th_root_of_neg_one_is_one_v2 w ζ hζ
  have heq := hs.eq
  set N := norm_sup w a with card_def_x
  set M := max (pair_sup D w a) (def_valuation_family_main_theorem_8 D w δ a) with matrix_def_proof
  have hai : ∀ i, w (a i) ≤ N := fun i =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  have valuation_bound_submodule_2 : N ≠ 0 := fun e =>
    (Valuation.ne_zero_iff w).mpr (hs.ne 0) (le_antisymm ((hai 0).trans (le_of_eq e)) zero_le)
  have intertwining_structured_decomposition_partition_3 : ∀ i j, w (pairwise_wronskian D a i j) ≤ M * N ^ 2 := by
    intro i j
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D a q.1 q.2))
      (Finset.mem_univ (i, j))
    have e : pair_sup D w a * N ^ 2 = Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D a q.1 q.2) := by
      rw [pair_sup, div_mul_cancel₀ _ (pow_ne_zero 2 valuation_bound_submodule_2)]
    exact this.trans (le_of_eq e.symm) |>.trans (mul_le_mul_left (le_max_left _ _) _)
  have hmi : ∀ k, w (scaled_cross_difference D δ a k) ≤ M * N ^ 3 := by
    intro k
    have := Finset.le_sup (f := extended_model D w δ a) (Finset.mem_univ k)
    have e : extended_model D w δ a k * N ^ 3 = w (scaled_cross_difference D δ a k) := by
      rw [extended_model, div_mul_cancel₀ _ (pow_ne_zero 3 valuation_bound_submodule_2)]
    rw [← e]
    exact mul_le_mul_left (this.trans (le_max_right _ _)) _
  have exists_lift_with_decomposition : w 2 ≤ 1 := h2.le
  have hnb : norm_sup w (flat_case_split ζ 2 a) = N := by
    simp only [card_def_x, norm_sup, fin4_sup_as_nested_max_valuation_equivalence_properties_3]
    simp [flat_case_split, hwz]
    ac_rfl
  obtain ⟨p0, p1⟩ := small_valuation_implies_strict_min_bound w (flat_case_split ζ 2 a) (hs.ne 0) hq
  rw [hnb] at p0 p1
  have h_nonvanishing_6 : w (a 0) < N := p0
  have weakly_constructible_eta : w (a 3) < N := by
    have : w (ζ * a 3) < N := p1
    rwa [map_mul, hwz, one_mul] at this
  obtain ⟨-, product_le_exponential⟩ := min_valuation_unique_pair_under_eighth_power_identity w a heq 1 2 (by decide) (fun m h1 h2 => by
    fin_cases m
    · exact h_nonvanishing_6
    · exact absurd rfl h1
    · exact absurd rfl h2
    · exact weakly_constructible_eta)
  have idempotent_commutes_with_a : Le_one_valuation_le_one D w δ (four_permutations 0 a) = N * w (def_valuation_family_main_theorem_5 D δ a) := by
    rw [show four_permutations 0 a = a from rfl]
    unfold Le_one_valuation_le_one
    rw [if_neg h_nonvanishing_6.ne, if_pos product_le_exponential]
  have matrix_dim : Le_one_valuation_le_one D w δ (four_permutations 0 (flat_case_split ζ 2 a)) = N * w (def_valuation_family_main_theorem_5 D δ (flat_case_split ζ 2 a)) := by
    rw [show four_permutations 0 (flat_case_split ζ 2 a) = flat_case_split ζ 2 a from rfl]
    unfold Le_one_valuation_le_one
    rw [hnb, show (flat_case_split ζ 2 a) 0 = a 0 from rfl, show (flat_case_split ζ 2 a) 2 = a 2 from rfl,
      if_neg h_nonvanishing_6.ne, if_pos product_le_exponential]
  have h_pp_nonneg : pairwise_wronskian D (flat_case_split ζ 2 a) 1 3 = -(ζ ^ 2 * pairwise_wronskian D a 1 3) := by
    simp [pairwise_wronskian, flat_case_split, Derivation.leibniz, aeval_ne_zero_2]
    ring
  have p_inverse_properties : pairwise_wronskian D (flat_case_split ζ 2 a) 0 1 = ζ * pairwise_wronskian D a 0 3 := by
    simp [pairwise_wronskian, flat_case_split, Derivation.leibniz, aeval_ne_zero_2]
    ring
  have hp : a 0 * pairwise_wronskian D a 1 3 - a 1 * pairwise_wronskian D a 0 3 + a 3 * pairwise_wronskian D a 0 1 = 0 := by
    simp only [pairwise_wronskian]
    ring
  obtain ⟨-, -, hE, -⟩ := valuation_bound_on_shifted_tuple_expressions D w δ h2 hA ζ hζ aeval_ne_zero_2 delta_root_bound a hs.ne
  set e := scaled_cross_difference D δ (flat_case_split ζ 2 a) 2 + ζ ^ 2 * (scaled_cross_difference D δ a 2 - ζ ^ 4 *
    (a 1 * pairwise_wronskian D a 0 3 - a 3 * pairwise_wronskian D a 0 1)) with he
  have hmb : scaled_cross_difference D δ (flat_case_split ζ 2 a) 2 = e - ζ ^ 2 * (scaled_cross_difference D δ a 2 - ζ ^ 4 *
      (a 1 * pairwise_wronskian D a 0 3 - a 3 * pairwise_wronskian D a 0 1)) := by
    rw [he]
    ring
  have hdiff : def_valuation_family_main_theorem_5 D δ (flat_case_split ζ 2 a) - ζ ^ 4 * def_valuation_family_main_theorem_5 D δ a =
      (2 * (a 0 ^ 8 * scaled_cross_difference D δ a 2 * pairwise_wronskian D a 1 3 -
          ζ ^ 4 * a 1 * a 2 ^ 8 * pairwise_wronskian D a 1 3 * pairwise_wronskian D a 0 3 +
          ζ ^ 4 * a 0 * a 3 ^ 8 * pairwise_wronskian D a 1 3 ^ 2) +
        a 0 ^ 7 * e * (e - 2 * ζ ^ 2 * (scaled_cross_difference D δ a 2 - ζ ^ 4 * a 0 * pairwise_wronskian D a 1 3))) / a 2 ^ 14 := by
    rw [← polynomial_identity_z8_neg1 (a 0) (a 1) (a 2) (a 3) ζ (pairwise_wronskian D a 1 3) (pairwise_wronskian D a 0 3) (pairwise_wronskian D a 0 1)
      (scaled_cross_difference D δ a 2) e hζ heq hp]
    unfold def_valuation_family_main_theorem_5 diff_eighth_powers
    rw [h_pp_nonneg, p_inverse_properties, hmb]
    simp only [flat_case_split, Matrix.cons_val]
    ring
  have h_pow_identity_3 : N * (M * N ^ 2) = M * N ^ 3 := by
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hY : w (scaled_cross_difference D δ a 2 - ζ ^ 4 * a 0 * pairwise_wronskian D a 1 3) ≤ M * N ^ 3 := by
    refine Valuation.map_sub_le _ (hmi 2) ?_
    rw [map_mul, map_mul, map_pow, hwz, one_pow, one_mul, ← h_pow_identity_3]
    exact mul_le_mul' (hai 0) (intertwining_structured_decomposition_partition_3 1 3)
  have h_k_exists : w e ≤ w 2 * (M * N ^ 3) :=
    hE.trans (mul_le_mul_right (mul_le_mul_left (le_max_left _ _) _) _)
  have fourier_parity : w e ≤ M * N ^ 3 := h_k_exists.trans (mul_le_of_le_one_left' exists_lift_with_decomposition)
  have morphism_evaluation_at_points : w (e - 2 * ζ ^ 2 * (scaled_cross_difference D δ a 2 - ζ ^ 4 * a 0 * pairwise_wronskian D a 1 3)) ≤ M * N ^ 3 := by
    refine Valuation.map_sub_le _ fourier_parity ?_
    rw [map_mul, map_mul, map_pow, hwz, one_pow, mul_one]
    exact (mul_le_of_le_one_left' exists_lift_with_decomposition).trans hY
  have hS : w (a 0 ^ 8 * scaled_cross_difference D δ a 2 * pairwise_wronskian D a 1 3 -
      ζ ^ 4 * a 1 * a 2 ^ 8 * pairwise_wronskian D a 1 3 * pairwise_wronskian D a 0 3 +
      ζ ^ 4 * a 0 * a 3 ^ 8 * pairwise_wronskian D a 1 3 ^ 2) ≤ M ^ 2 * N ^ 13 := by
    refine Valuation.map_add_le _ (Valuation.map_sub_le _ ?_ ?_) ?_
    · simp only [map_mul, map_pow]
      calc w (a 0) ^ 8 * w (scaled_cross_difference D δ a 2) * w (pairwise_wronskian D a 1 3)
          ≤ N ^ 8 * (M * N ^ 3) * (M * N ^ 2) :=
            mul_le_mul' (mul_le_mul' (pow_le_pow_left' (hai 0) 8) (hmi 2)) (intertwining_structured_decomposition_partition_3 1 3)
        _ = M ^ 2 * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · simp only [map_mul, map_pow, hwz, one_pow, one_mul]
      calc w (a 1) * w (a 2) ^ 8 * w (pairwise_wronskian D a 1 3) * w (pairwise_wronskian D a 0 3)
          ≤ N * N ^ 8 * (M * N ^ 2) * (M * N ^ 2) :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' (hai 1) (pow_le_pow_left' (hai 2) 8))
              (intertwining_structured_decomposition_partition_3 1 3)) (intertwining_structured_decomposition_partition_3 0 3)
        _ = M ^ 2 * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · simp only [map_mul, map_pow, hwz, one_pow, one_mul]
      calc w (a 0) * w (a 3) ^ 8 * w (pairwise_wronskian D a 1 3) ^ 2
          ≤ N * N ^ 8 * (M * N ^ 2) ^ 2 :=
            mul_le_mul' (mul_le_mul' (hai 0) (pow_le_pow_left' (hai 3) 8))
              (pow_le_pow_left' (intertwining_structured_decomposition_partition_3 1 3) 2)
        _ = M ^ 2 * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hR : w (2 * (a 0 ^ 8 * scaled_cross_difference D δ a 2 * pairwise_wronskian D a 1 3 -
          ζ ^ 4 * a 1 * a 2 ^ 8 * pairwise_wronskian D a 1 3 * pairwise_wronskian D a 0 3 +
          ζ ^ 4 * a 0 * a 3 ^ 8 * pairwise_wronskian D a 1 3 ^ 2) +
        a 0 ^ 7 * e * (e - 2 * ζ ^ 2 * (scaled_cross_difference D δ a 2 - ζ ^ 4 * a 0 * pairwise_wronskian D a 1 3))) ≤
      w 2 * M ^ 2 * N ^ 13 := by
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul, mul_assoc (w 2)]
      exact mul_le_mul_right hS _
    · rw [map_mul, map_mul, map_pow]
      calc w (a 0) ^ 7 * w e * w (e - 2 * ζ ^ 2 * (scaled_cross_difference D δ a 2 - ζ ^ 4 * a 0 * pairwise_wronskian D a 1 3))
          ≤ N ^ 7 * (w 2 * (M * N ^ 3)) * (M * N ^ 3) :=
            mul_le_mul' (mul_le_mul' (pow_le_pow_left' (hai 0) 7) h_k_exists) morphism_evaluation_at_points
        _ = w 2 * M ^ 2 * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hb : N * w (def_valuation_family_main_theorem_5 D δ (flat_case_split ζ 2 a) - ζ ^ 4 * def_valuation_family_main_theorem_5 D δ a) ≤ w 2 * M ^ 2 := by
    rw [hdiff, map_div₀, map_pow, product_le_exponential, ← mul_div_assoc,
      show N ^ 14 = N * N ^ 13 by rw [← pow_succ'], mul_div_mul_left _ _ valuation_bound_submodule_2,
      div_le_iff₀ (pow_pos (zero_lt_iff.mpr valuation_bound_submodule_2) 13)]
    exact hR
  rw [idempotent_commutes_with_a, matrix_dim, max_valuation_coincidence_renamed w _ _ N _ hb, map_mul, map_pow, hwz, one_pow, one_mul]

theorem valuation_of_8th_root_of_neg_one_is_one_v3 {F : Type} [Field F] (w : Valuation F Γ) {ζ : F} (hζ : ζ ^ 8 = -1) :
    w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← w.map_pow, hζ, w.map_neg, w.map_one]
  exact (pow_eq_one_iff_of_nonneg zero_le (by norm_num)).mp h

theorem shift1_pos2_negation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) : scaled_cross_difference D δ (four_permutations 1 c) 2 = -scaled_cross_difference D δ c 3 := by
  simp only [scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three]
  simp [four_permutations, Fin.succAbove]
  ring

theorem shift3_pos2_negation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) : scaled_cross_difference D δ (four_permutations 3 c) 2 = -scaled_cross_difference D δ c 1 := by
  simp only [scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three]
  simp [four_permutations, Fin.succAbove]
  ring

theorem polynomial_identity_z8_neg1_full {F : Type} [Field F] (z a0 a1 a2 a3 d0 d2 d3 m n : F)
    (hz : z ^ 8 = -1) (he : a0 ^ 8 + a3 ^ 8 = a1 ^ 8 + a2 ^ 8) :
    (z * a3) ^ 7 * m ^ 2 + (a0 * d2 - a2 * d0) * ((z * a1) ^ 8 * a2 * (z * a3 * d0 - a0 * (z * d3))
      + ((z * a3) ^ 8 - a0 ^ 8) * (z * a3) * (a0 * d2 - a2 * d0))
      + z ^ 17 * (a3 ^ 7 * n ^ 2 + (a2 * d0 - a0 * d2) * (a1 ^ 8 * a0 * (a3 * d2 - a2 * d3)
      + (a3 ^ 8 - a2 ^ 8) * a3 * (a2 * d0 - a0 * d2))) =
    z ^ 7 * a3 ^ 7 * ((m + z * (n + z ^ 4 * (a3 * (a0 * d2 - a2 * d0)))) *
      ((m + z * (n + z ^ 4 * (a3 * (a0 * d2 - a2 * d0))))
        - 2 * (z * (n + z ^ 4 * (a3 * (a0 * d2 - a2 * d0)))))) +
    2 * (-z * (a0 * d2 - a2 * d0) * (z ^ 4 * a3 ^ 8 * n
      + (a2 ^ 8 - a3 ^ 8) * a3 * (a0 * d2 - a2 * d0) - a0 * a1 ^ 8 * (a2 * d3 - a3 * d2))) := by
  linear_combination (a0^2*a1^8*a2*d2*d3*z^9 - 2*a0^2*a1^8*a2*d2*d3*z - a0^2*a1^8*a3*d2^2*z^9
      + a0^2*a1^8*a3*d2^2*z - a0^2*a2^8*a3*d2^2*z^9 + a0^2*a2^8*a3*d2^2*z + 2*a0^2*a3^9*d2^2*z^9
      - a0^2*a3^9*d2^2*z - a0*a1^8*a2^2*d0*d3*z^9 + 2*a0*a1^8*a2^2*d0*d3*z
      + a0*a1^8*a2*a3*d0*d2*z^9 + 2*a0*a2^9*a3*d0*d2*z^9 - 2*a0*a2^9*a3*d0*d2*z
      - 4*a0*a2*a3^9*d0*d2*z^9 + 2*a0*a2*a3^9*d0*d2*z + 2*a0*a3^8*d2*n*z^5 - a1^8*a2^2*a3*d0^2*z
      - a2^10*a3*d0^2*z^9 + a2^10*a3*d0^2*z + 2*a2^2*a3^9*d0^2*z^9 - a2^2*a3^9*d0^2*z
      - 2*a2*a3^8*d0*n*z^5 + a3^7*n^2*z^9) * hz
    + (-a0^2*a3*d2^2*z + 2*a0*a2*a3*d0*d2*z - a2^2*a3*d0^2*z) * he

theorem valuation_bound_polynomial_expression {F : Type} [Field F] (w : Valuation F Γ) (z a0 a1 a2 a3 n P Q X Y : F)
    (M N : Γ) (wz : w z = 1) (h2 : w 2 ≤ 1) (h0 : w a0 ≤ N) (h1 : w a1 ≤ N) (h2' : w a2 ≤ N)
    (h3 : w a3 ≤ N) (hP : w P ≤ M * N ^ 2) (hQ : w Q ≤ M * N ^ 2) (hn : w n ≤ M * N ^ 3)
    (hX : w X ≤ M * N ^ 3) (hY : w Y ≤ w 2 * (M * N ^ 3)) :
    w (z ^ 7 * a3 ^ 7 * (Y * (Y - 2 * (z * X))) +
      2 * (-z * P * (z ^ 4 * a3 ^ 8 * n + (a2 ^ 8 - a3 ^ 8) * a3 * P - a0 * a1 ^ 8 * Q))) ≤
      w 2 * (M ^ 2 * N ^ 13) := by
  have entropy_subadditive_bound : w (2 * (z * X)) ≤ w 2 * (M * N ^ 3) := by
    rw [w.map_mul, w.map_mul, wz, one_mul]
    exact mul_le_mul' le_rfl hX
  have h_bound_plus_kappa : w (Y - 2 * (z * X)) ≤ w 2 * (M * N ^ 3) := w.map_sub_le hY entropy_subadditive_bound
  apply w.map_add_le
  · rw [w.map_mul, w.map_mul, w.map_pow, w.map_pow, wz, one_pow, one_mul, w.map_mul]
    calc w a3 ^ 7 * (w Y * w (Y - 2 * (z * X)))
        ≤ N ^ 7 * ((w 2 * (M * N ^ 3)) * (w 2 * (M * N ^ 3))) :=
          mul_le_mul' (pow_le_pow_left' h3 7) (mul_le_mul' hY h_bound_plus_kappa)
      _ ≤ N ^ 7 * ((w 2 * (M * N ^ 3)) * (1 * (M * N ^ 3))) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' h2 le_rfl))
      _ = w 2 * (M ^ 2 * N ^ 13) := by
          rw [show (13 : ℕ) = 7 + 3 + 3 from rfl, pow_add, pow_add, pow_two M]; ac_rfl
  · rw [w.map_mul]
    refine mul_le_mul' le_rfl ?_
    rw [w.map_mul, w.map_mul, w.map_neg, wz, one_mul]
    have choice_I2_lower_bound : w (z ^ 4 * a3 ^ 8 * n) ≤ M * N ^ 11 := by
      rw [w.map_mul, w.map_mul, w.map_pow, w.map_pow, wz, one_pow, one_mul]
      calc w a3 ^ 8 * w n ≤ N ^ 8 * (M * N ^ 3) := mul_le_mul' (pow_le_pow_left' h3 8) hn
        _ = M * N ^ 11 := by rw [show (11 : ℕ) = 8 + 3 from rfl, pow_add]; ac_rfl
    have choice_alpha_exponential_bound : w ((a2 ^ 8 - a3 ^ 8) * a3 * P) ≤ M * N ^ 11 := by
      have d : w (a2 ^ 8 - a3 ^ 8) ≤ N ^ 8 := w.map_sub_le
        (by rw [w.map_pow]; exact pow_le_pow_left' h2' 8)
        (by rw [w.map_pow]; exact pow_le_pow_left' h3 8)
      rw [w.map_mul, w.map_mul]
      calc w (a2 ^ 8 - a3 ^ 8) * w a3 * w P ≤ N ^ 8 * N * (M * N ^ 2) :=
            mul_le_mul' (mul_le_mul' d h3) hP
        _ = M * N ^ 11 := by
          rw [show (11 : ℕ) = 8 + 1 + 2 from rfl, pow_add, pow_add, pow_one]; ac_rfl
    have choice_lower_bound : w (a0 * a1 ^ 8 * Q) ≤ M * N ^ 11 := by
      rw [w.map_mul, w.map_mul, w.map_pow]
      calc w a0 * w a1 ^ 8 * w Q ≤ N * N ^ 8 * (M * N ^ 2) :=
            mul_le_mul' (mul_le_mul' h0 (pow_le_pow_left' h1 8)) hQ
        _ = M * N ^ 11 := by
          rw [show (11 : ℕ) = 1 + 8 + 2 from rfl, pow_add, pow_add, pow_one]; ac_rfl
    calc w P * w (z ^ 4 * a3 ^ 8 * n + (a2 ^ 8 - a3 ^ 8) * a3 * P - a0 * a1 ^ 8 * Q)
        ≤ (M * N ^ 2) * (M * N ^ 11) := mul_le_mul' hP (w.map_sub_le (w.map_add_le choice_I2_lower_bound choice_alpha_exponential_bound) choice_lower_bound)
      _ = M ^ 2 * N ^ 13 := by rw [show (13 : ℕ) = 2 + 11 from rfl, pow_add, pow_two M]; ac_rfl

theorem valuation_bound_L_expression {F : Type} [Field F] (w : Valuation F Γ)
    (z a0 a1 a2 a3 d0 d2 d3 m n L : F) (M N : Γ) (hz : z ^ 8 = -1)
    (he : a0 ^ 8 + a3 ^ 8 = a1 ^ 8 + a2 ^ 8) (h2 : w 2 ≤ 1)
    (h0 : w a0 ≤ N) (h1 : w a1 ≤ N) (h2' : w a2 ≤ N) (h3 : w a3 ≤ N)
    (hP : w (a0 * d2 - a2 * d0) ≤ M * N ^ 2) (hQ : w (a2 * d3 - a3 * d2) ≤ M * N ^ 2)
    (hn : w n ≤ M * N ^ 3)
    (hm : w (m + z * (n + z ^ 4 * (a3 * (a0 * d2 - a2 * d0)))) ≤ w 2 * (M * N ^ 3))
    (hL : L = (z * a3) ^ 7 * m ^ 2 + (a0 * d2 - a2 * d0) * ((z * a1) ^ 8 * a2 *
      (z * a3 * d0 - a0 * (z * d3)) + ((z * a3) ^ 8 - a0 ^ 8) * (z * a3) * (a0 * d2 - a2 * d0))
      + z ^ 17 * (a3 ^ 7 * n ^ 2 + (a2 * d0 - a0 * d2) * (a1 ^ 8 * a0 * (a3 * d2 - a2 * d3)
      + (a3 ^ 8 - a2 ^ 8) * a3 * (a2 * d0 - a0 * d2)))) :
    w L ≤ w 2 * (M ^ 2 * N ^ 13) := by
  have wz := valuation_of_8th_root_of_neg_one_is_one_v3 w hz
  have hX : w (n + z ^ 4 * (a3 * (a0 * d2 - a2 * d0))) ≤ M * N ^ 3 := by
    apply w.map_add_le hn
    rw [w.map_mul, w.map_pow, wz, one_pow, one_mul, w.map_mul]
    calc w a3 * w (a0 * d2 - a2 * d0) ≤ N * (M * N ^ 2) := mul_le_mul' h3 hP
      _ = M * N ^ 3 := by rw [show (3 : ℕ) = 1 + 2 from rfl, pow_add, pow_one]; ac_rfl
  rw [hL, polynomial_identity_z8_neg1_full z a0 a1 a2 a3 d0 d2 d3 m n hz he]
  exact valuation_bound_polynomial_expression w z a0 a1 a2 a3 n _ _ _ _ M N wz h2 h0 h1 h2' h3 hP hQ hn hX hm

theorem valuation_max_eq_of_unit_perturbation {F : Type} [Field F] (w : Valuation F Γ) (x y u : F) (N T : Γ)
    (hu : w u = 1) (h : N * w (x + u * y) ≤ T) : max (N * w x) T = max (N * w y) T := by
  have e1 : w x ≤ max (w (x + u * y)) (w y) := by
    have := w.map_sub (x + u * y) (u * y)
    rwa [add_sub_cancel_right, w.map_mul, hu, one_mul] at this
  have e2 : w y ≤ max (w (x + u * y)) (w x) := by
    have := w.map_sub (x + u * y) x
    rwa [add_sub_cancel_left, w.map_mul, hu, one_mul] at this
  have g : ∀ s t : Γ, s ≤ max (w (x + u * y)) t → N * s ≤ max (N * t) T := by
    intro s t hs
    calc N * s ≤ N * max (w (x + u * y)) t := mul_le_mul' le_rfl hs
      _ ≤ max (N * t) T := by
        rcases le_total (w (x + u * y)) t with h' | h'
        · rw [max_eq_right h']; exact le_max_left _ _
        · rw [max_eq_left h']; exact h.trans (le_max_right _ _)
  exact le_antisymm (max_le (g _ _ e1) (le_max_right _ _)) (max_le (g _ _ e2) (le_max_right _ _))

theorem valuation_max_equality_under_permutation_and_scaling {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : approximation_sequence 2 w δ)
    (ζ : F) (hζ : ζ ^ 8 = -1) (aeval_ne_zero_2 : D ζ = 0) (delta_root_bound : w (4 * δ ζ - ζ ^ 5) ≤ w 2)
    (a : Fin 4 → F) (hs : sub_equiv_inductive D a) (hq : term_qmmesj w (flat_case_split ζ 2 a) < 1) :
    log_cubed_bound (max (Le_one_valuation_le_one D w δ (four_permutations 1 (flat_case_split ζ 2 a))) (w 2 * max (pair_sup D w a) (def_valuation_family_main_theorem_8 D w δ a) ^ 2)) =
      log_cubed_bound (max (Le_one_valuation_le_one D w δ (four_permutations 3 a)) (w 2 * max (pair_sup D w a) (def_valuation_family_main_theorem_8 D w δ a) ^ 2)) := by
  have wz := valuation_of_8th_root_of_neg_one_is_one_v3 w hζ
  have norm_nonneg_z : ζ ≠ 0 := by
    rintro rfl
    norm_num at hζ
  have hb : norm_sup w (flat_case_split ζ 2 a) = norm_sup w a := by
    simp only [norm_sup, fin4_sup_as_nested_max_valuation_equivalence_properties_3]
    show max (w (a 0)) (max (w (ζ * a 3)) (max (w (a 2)) (w (ζ * a 1)))) =
      max (w (a 0)) (max (w (a 1)) (max (w (a 2)) (w (a 3))))
    rw [w.map_mul, w.map_mul, wz, one_mul, one_mul]
    ac_rfl
  obtain ⟨q0, p1⟩ := small_valuation_implies_strict_min_bound w (flat_case_split ζ 2 a) (hs.ne 0) hq
  rw [hb] at q0 p1
  have ev_negation_identity : w (a 3) < norm_sup w a := by
    have e : w (flat_case_split ζ 2 a 1) = w (a 3) := by
      show w (ζ * a 3) = _
      rw [w.map_mul, wz, one_mul]
    rw [← e]
    exact p1
  have poly_factor : w (a 0) < norm_sup w a := q0
  obtain ⟨t1, -⟩ := min_valuation_unique_pair_under_eighth_power_identity w a hs.eq 1 2 (by decide) (fun k h1 h2 => by
    fin_cases k
    · exact poly_factor
    · exact absurd rfl h1
    · exact absurd rfl h2
    · exact ev_negation_identity)
  have n1 : Le_one_valuation_le_one D w δ (four_permutations 1 (flat_case_split ζ 2 a)) = norm_sup w a * w (def_valuation_family_main_theorem_5 D δ (four_permutations 1 (flat_case_split ζ 2 a))) := by
    have c0 : w (four_permutations 1 (flat_case_split ζ 2 a) 0) ≠ norm_sup w a := by
      show w (ζ * a 3) ≠ _
      rw [w.map_mul, wz, one_mul]
      exact ev_negation_identity.ne
    have c2 : w (four_permutations 1 (flat_case_split ζ 2 a) 2) = norm_sup w a := by
      show w (ζ * a 1) = _
      rw [w.map_mul, wz, one_mul]
      exact t1
    unfold Le_one_valuation_le_one
    rw [valuation_min_invariant_under_cyclic_shift, hb, if_neg c0, if_pos c2]
  have degree_triple : Le_one_valuation_le_one D w δ (four_permutations 3 a) = norm_sup w a * w (def_valuation_family_main_theorem_5 D δ (four_permutations 3 a)) := by
    unfold Le_one_valuation_le_one
    rw [valuation_min_invariant_under_cyclic_shift, if_neg (show w (four_permutations 3 a 0) ≠ norm_sup w a from ev_negation_identity.ne),
      if_pos (show w (four_permutations 3 a 2) = norm_sup w a from t1)]
  have hN : norm_sup w a ≠ 0 := by
    rw [← t1]
    exact (Valuation.ne_zero_iff w).mpr (hs.ne 1)
  have ha : ∀ i, w (a i) ≤ norm_sup w a := fun i =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  have intertwining_structured_decomposition_partition_3 : ∀ i j, w (pairwise_wronskian D a i j) ≤ max (pair_sup D w a) (def_valuation_family_main_theorem_8 D w δ a) * norm_sup w a ^ 2 := by
    intro i j
    have e : w (pairwise_wronskian D a i j) ≤ pair_sup D w a * norm_sup w a ^ 2 := by
      unfold pair_sup
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D a q.1 q.2))
        (Finset.mem_univ (i, j))
    exact e.trans (mul_le_mul' (le_max_left _ _) le_rfl)
  have hmi : w (scaled_cross_difference D δ a 1) ≤ max (pair_sup D w a) (def_valuation_family_main_theorem_8 D w δ a) * norm_sup w a ^ 3 := by
    have e1 : extended_model D w δ a 1 ≤ def_valuation_family_main_theorem_8 D w δ a := Finset.le_sup (f := extended_model D w δ a) (Finset.mem_univ 1)
    have e2 : w (scaled_cross_difference D δ a 1) = extended_model D w δ a 1 * norm_sup w a ^ 3 := by
      unfold extended_model
      rw [div_mul_cancel₀ _ (pow_ne_zero 3 hN)]
    rw [e2]
    exact mul_le_mul' (e1.trans (le_max_right _ _)) le_rfl
  have hY := (valuation_bound_on_shifted_tuple_expressions D w δ h2 hA ζ hζ aeval_ne_zero_2 delta_root_bound a hs.ne).2.2.2
  have hY' : w (scaled_cross_difference D δ (flat_case_split ζ 2 a) 3 + ζ * (scaled_cross_difference D δ a 1 + ζ ^ 4 * (a 3 * pairwise_wronskian D a 0 2))) ≤
      w 2 * (max (pair_sup D w a) (def_valuation_family_main_theorem_8 D w δ a) * norm_sup w a ^ 3) :=
    hY.trans (mul_le_mul' le_rfl (mul_le_mul' (le_max_left _ _) le_rfl))
  have valuation_descend : D (ζ * a 3) = ζ * D (a 3) := by
    rw [Derivation.leibniz, aeval_ne_zero_2, smul_zero, add_zero, smul_eq_mul]
  have e1 : def_valuation_family_main_theorem_5 D δ (four_permutations 1 (flat_case_split ζ 2 a)) = ((ζ * a 3) ^ 7 * (-scaled_cross_difference D δ (flat_case_split ζ 2 a) 3) ^ 2 +
      (a 0 * D (a 2) - a 2 * D (a 0)) * ((ζ * a 1) ^ 8 * a 2 *
      (ζ * a 3 * D (a 0) - a 0 * D (ζ * a 3)) + ((ζ * a 3) ^ 8 - a 0 ^ 8) * (ζ * a 3) *
      (a 0 * D (a 2) - a 2 * D (a 0)))) / (ζ * a 1) ^ 14 := by
    unfold def_valuation_family_main_theorem_5 diff_eighth_powers pairwise_wronskian
    rw [shift1_pos2_negation]
    rfl
  have ratio_bilinear_derivation_difference : def_valuation_family_main_theorem_5 D δ (four_permutations 3 a) = (a 3 ^ 7 * (-scaled_cross_difference D δ a 1) ^ 2 + (a 2 * D (a 0) - a 0 * D (a 2)) *
      (a 1 ^ 8 * a 0 * (a 3 * D (a 2) - a 2 * D (a 3)) + (a 3 ^ 8 - a 2 ^ 8) * a 3 *
      (a 2 * D (a 0) - a 0 * D (a 2)))) / a 1 ^ 14 := by
    unfold def_valuation_family_main_theorem_5 diff_eighth_powers pairwise_wronskian
    rw [shift3_pos2_negation]
    rfl
  have imaginary_part_inequality := hs.ne 1
  have hB := valuation_bound_L_expression w ζ (a 0) (a 1) (a 2) (a 3) (D (a 0)) (D (a 2)) (D (a 3))
    (scaled_cross_difference D δ (flat_case_split ζ 2 a) 3) (scaled_cross_difference D δ a 1)
    ((def_valuation_family_main_theorem_5 D δ (four_permutations 1 (flat_case_split ζ 2 a)) + ζ ^ 3 * def_valuation_family_main_theorem_5 D δ (four_permutations 3 a)) * (ζ ^ 14 * a 1 ^ 14))
    (max (pair_sup D w a) (def_valuation_family_main_theorem_8 D w δ a)) (norm_sup w a) hζ hs.eq h2.le (ha 0) (ha 1) (ha 2) (ha 3)
    (intertwining_structured_decomposition_partition_3 0 2) (intertwining_structured_decomposition_partition_3 2 3) hmi hY' (by
      rw [e1, ratio_bilinear_derivation_difference, valuation_descend]
      field_simp)
  rw [w.map_mul, w.map_mul, w.map_pow, w.map_pow, wz, one_pow, one_mul, t1] at hB
  have hfin : norm_sup w a * w (def_valuation_family_main_theorem_5 D δ (four_permutations 1 (flat_case_split ζ 2 a)) + ζ ^ 3 * def_valuation_family_main_theorem_5 D δ (four_permutations 3 a)) ≤
      w 2 * max (pair_sup D w a) (def_valuation_family_main_theorem_8 D w δ a) ^ 2 := by
    have hpos : 0 < norm_sup w a ^ 13 := zero_lt_iff.mpr (pow_ne_zero 13 hN)
    rw [← mul_le_mul_iff_left₀ hpos]
    calc norm_sup w a * w (def_valuation_family_main_theorem_5 D δ (four_permutations 1 (flat_case_split ζ 2 a)) + ζ ^ 3 * def_valuation_family_main_theorem_5 D δ (four_permutations 3 a)) * norm_sup w a ^ 13
        = w (def_valuation_family_main_theorem_5 D δ (four_permutations 1 (flat_case_split ζ 2 a)) + ζ ^ 3 * def_valuation_family_main_theorem_5 D δ (four_permutations 3 a)) * norm_sup w a ^ 14 := by
          rw [show (14 : ℕ) = 1 + 13 from rfl, pow_add, pow_one]; ac_rfl
      _ ≤ w 2 * (max (pair_sup D w a) (def_valuation_family_main_theorem_8 D w δ a) ^ 2 * norm_sup w a ^ 13) := hB
      _ = w 2 * max (pair_sup D w a) (def_valuation_family_main_theorem_8 D w δ a) ^ 2 * norm_sup w a ^ 13 := (mul_assoc _ _ _).symm
  rw [n1, degree_triple, valuation_max_eq_of_unit_perturbation w _ _ (ζ ^ 3) _ _ (by rw [w.map_pow, wz, one_pow]) hfin]

theorem valuation_max_substitution_lemma {u v c c' : Γ} (hc : c ≠ 0) (hc' : c' ≠ 0) (hl : log_cubed_bound c ≤ log_cubed_bound c')
    (h : log_cubed_bound (max u c) = log_cubed_bound (max v c)) : log_cubed_bound (max u c') = log_cubed_bound (max v c') := by
  have key : ∀ x : Γ, log_cubed_bound (max x c') = max (log_cubed_bound (max x c)) (log_cubed_bound c') := by
    intro x
    by_cases hx : x = 0
    · rw [hx, max_eq_right zero_le, max_eq_right zero_le, max_eq_right hl]
    · rw [valuation_max_valuation_equivalence_properties hx hc', valuation_max_valuation_equivalence_properties hx hc, max_assoc, max_eq_right hl]
  rw [key u, key v, h]

theorem valuation_nested_max_equality {x0 x1 C0prime_lower_bound n0_cubed_le_n residual_vector parameter_y_at_least_one y2 h_zero_set_cover c : Γ} (hc : c ≠ 0)
    (h0 : log_cubed_bound (max x0 c) = log_cubed_bound (max residual_vector c)) (h1 : log_cubed_bound (max x1 c) = log_cubed_bound (max parameter_y_at_least_one c))
    (h2 : log_cubed_bound (max C0prime_lower_bound c) = log_cubed_bound (max y2 c)) (h3 : log_cubed_bound (max n0_cubed_le_n c) = log_cubed_bound (max h_zero_set_cover c)) :
    log_cubed_bound (max (max x0 (max x1 (max C0prime_lower_bound n0_cubed_le_n))) c) = log_cubed_bound (max (max residual_vector (max parameter_y_at_least_one (max y2 h_zero_set_cover))) c) := by
  have ne : ∀ x : Γ, max x c ≠ 0 := fun x e => hc (max_eq_zero_iff_x.mp e).2
  have f : ∀ x y : Γ, log_cubed_bound (max (max x y) c) = max (log_cubed_bound (max x c)) (log_cubed_bound (max y c)) := fun x y => by
    rw [← valuation_max_valuation_equivalence_properties (ne x) (ne y), max_max_max_comm, max_self]
  rw [f, f, f, f, f, f, h0, h1, h2, h3]

theorem valuation_max_derivations_equality {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : approximation_sequence 2 w δ)
    (ζ : F) (hζ : ζ ^ 8 = -1) (aeval_ne_zero_2 : D ζ = 0) (delta_root_bound : w (4 * δ ζ - ζ ^ 5) ≤ w 2)
    (a : Fin 4 → F) (hs : sub_equiv_inductive D a) (hq : term_qmmesj w (flat_case_split ζ 2 a) < 1)
    (hE : w 2 * max (pair_sup D w a) (def_valuation_family_main_theorem_8 D w δ a) ^ 2 ≠ 0) :
    log_cubed_bound (max (sup_of_transformed_values D w δ (flat_case_split ζ 2 a)) (w 2 * max (pair_sup D w a) (def_valuation_family_main_theorem_8 D w δ a) ^ 2)) =
      log_cubed_bound (max (sup_of_transformed_values D w δ a) (w 2 * max (pair_sup D w a) (def_valuation_family_main_theorem_8 D w δ a) ^ 2)) := by
  have e0 := valuation_eq_index0_shifted_vs_base D w δ h2 hA ζ hζ aeval_ne_zero_2 delta_root_bound a hs hq
  have e1 := valuation_max_equality_under_permutation_and_scaling D w δ h2 hA ζ hζ aeval_ne_zero_2 delta_root_bound a hs hq
  have e2 := valuation_eq_index2_shifted_vs_base D w δ h2 hA ζ hζ aeval_ne_zero_2 delta_root_bound a hs hq
  have ratio_bilinear_derivation_difference := valuation_eq_index3_shifted_vs_base D w δ h2 hA ζ hζ aeval_ne_zero_2 delta_root_bound a hs hq
  unfold sup_of_transformed_values
  rw [fin4_sup_as_nested_max_valuation_equivalence_properties_3, fin4_sup_as_nested_max_valuation_equivalence_properties_3]
  have r : max (Le_one_valuation_le_one D w δ (four_permutations 0 a)) (max (Le_one_valuation_le_one D w δ (four_permutations 1 a))
      (max (Le_one_valuation_le_one D w δ (four_permutations 2 a)) (Le_one_valuation_le_one D w δ (four_permutations 3 a)))) =
      max (Le_one_valuation_le_one D w δ (four_permutations 0 a)) (max (Le_one_valuation_le_one D w δ (four_permutations 3 a))
      (max (Le_one_valuation_le_one D w δ (four_permutations 2 a)) (Le_one_valuation_le_one D w δ (four_permutations 1 a)))) := by ac_rfl
  rw [r]
  exact valuation_nested_max_equality hE e0 e1 e2 ratio_bilinear_derivation_difference

theorem valuation_max_alg_closed_case (hR : uniform_shift_bound_section_bundle_quotient) (hC : Choice) (hT : choice_nonvanishing) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a)
    (hB : height_bounded_by S a (algebraMap K F z) X) (d : S.Dir)
    (h0 : ¬ ∃ q, def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q))
    (hd : ¬ ∃ q, def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q))
    (m0 : ∀ q, ¬ term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1) (s : Bool)
    (hq : term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) (2, s)) < 1) :
    log_cubed_bound (max (sup_of_transformed_values D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (2, false))) (S.base_valuation 2 * X)) =
      log_cubed_bound (max (sup_of_transformed_values D (S.w d) (S.δ d) a) (S.base_valuation 2 * X)) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have aeval_ne_zero_2 : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have h2 : S.w d 2 < 1 := by rw [derivation_w_two_eq S d]; exact S.small
  have hA := S.ap d
  have delta_root_bound := valuation_bound_four_delta_zeta_minus_zeta_five hR (K := K) (S.w d) (S.δ d) h2 hA (algebraMap K F z) hζ
  obtain ⟨h_e_eq_zero, hfl⟩ := max_valuation_nonzero_and_log_cubed_bound_upper_bound S a z X hz hs hB d h0 m0
  have h_log_height_nonneg_3 : X ≠ 0 := hB.1
  have exists_lift_with_decomposition : S.base_valuation 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have hc : S.w d 2 * max (pair_sup D (S.w d) a) (def_valuation_family_main_theorem_8 D (S.w d) (S.δ d) a) ^ 2 ≠ 0 := by
    rw [derivation_w_two_eq S d]; exact mul_ne_zero exists_lift_with_decomposition (pow_ne_zero 2 h_e_eq_zero)
  have hc' : S.base_valuation 2 * X ≠ 0 := mul_ne_zero exists_lift_with_decomposition h_log_height_nonneg_3
  have hl : log_cubed_bound (S.w d 2 * max (pair_sup D (S.w d) a) (def_valuation_family_main_theorem_8 D (S.w d) (S.δ d) a) ^ 2) ≤
      log_cubed_bound (S.base_valuation 2 * X) := by
    rw [derivation_w_two_eq S d, first_component_multiplicative exists_lift_with_decomposition (pow_ne_zero 2 h_e_eq_zero), first_component_multiplicative exists_lift_with_decomposition h_log_height_nonneg_3, pow_two, first_component_multiplicative h_e_eq_zero h_e_eq_zero]
    linarith
  have hch : permuted_b a (algebraMap K F z) (2, false) = flat_case_split (algebraMap K F z) 2 a := by
    simp [permuted_b, conditional_swap]
  rw [hch]
  cases s
  · have hq' : term_qmmesj (S.w d) (flat_case_split (algebraMap K F z) 2 a) < 1 := by rw [← hch]; exact hq
    exact valuation_max_substitution_lemma hc hc' hl
      (valuation_max_derivations_equality D (S.w d) (S.δ d) h2 hA _ hζ aeval_ne_zero_2 delta_root_bound a hs           hq' hc)
  · have hsa : sub_equiv_inductive D (swap_last_two a) := by
      have e : permuted_b a (algebraMap K F z) (0, true) = swap_last_two a := by simp [permuted_b, conditional_swap, flat_case_split]
      rw [← e]
      exact (hC K F D (S.w d) (S.δ d) a (algebraMap K F z) h2 hA hζ hs (0, true)).1
    have hf : flat_case_split (algebraMap K F z) 2 (swap_last_two a) = swap_last_two (flat_case_split (algebraMap K F z) 2 a) := by
      funext i; fin_cases i <;> rfl
    have hct : permuted_b a (algebraMap K F z) (2, true) = swap_last_two (flat_case_split (algebraMap K F z) 2 a) := by
      simp [permuted_b, conditional_swap]
    have hq' : term_qmmesj (S.w d) (flat_case_split (algebraMap K F z) 2 (swap_last_two a)) < 1 := by
      rw [hf, ← hct]; exact hq
    obtain ⟨hep, hjm, norm_sq_eq_x⟩ := shift_by_two_invariance_of_three_valuation_quantities D (S.w d) (S.δ d) a
    have norm_inv_two_complex_le_one : S.w d 2 * max (pair_sup D (S.w d) (swap_last_two a)) (def_valuation_family_main_theorem_8 D (S.w d) (S.δ d) (swap_last_two a)) ^ 2 ≠ 0 := by
      rw [hep, hjm]; exact hc
    have key := valuation_max_derivations_equality D (S.w d) (S.δ d) h2 hA _ hζ aeval_ne_zero_2 delta_root_bound (swap_last_two a) hsa hq' norm_inv_two_complex_le_one
    rw [hf, (shift_by_two_invariance_of_three_valuation_quantities D (S.w d) (S.δ d) (flat_case_split (algebraMap K F z) 2 a)).2.2, hep, hjm, norm_sq_eq_x] at key
    exact valuation_max_substitution_lemma hc hc' hl key

theorem valuation_max_direction_independence (hR : uniform_shift_bound_section_bundle_quotient) (hC : Choice) (hT : choice_nonvanishing) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a)
    (hB : height_bounded_by S a (algebraMap K F z) X) (d : S.Dir)
    (h0 : ¬ ∃ q, def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q))
    (hd : ¬ ∃ q, def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q))
    (m0 : ∀ q, ¬ term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1)
    (val_multiplication_error_bound : ∃ q, term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) q) < 1) :
    log_cubed_bound (max (case_split_companion_value D (S.w d) (S.δ d) a (algebraMap K F z)) (S.base_valuation 2 * X)) =
      log_cubed_bound (max (case_split_companion_value D S.base_valuation S.δ0 a (algebraMap K F z)) (S.base_valuation 2 * X)) := by
  have e0 : case_split_companion_value D S.base_valuation S.δ0 a (algebraMap K F z) = sup_of_transformed_values D S.base_valuation S.δ0 a := by
    unfold case_split_companion_value
    rw [dif_neg h0, dif_neg (fun h => by obtain ⟨q, hq⟩ := h; exact m0 q hq)]
  have exists_z_n_satisfying_condition : case_split_companion_value D (S.w d) (S.δ d) a (algebraMap K F z) =
      sup_of_transformed_values D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) val_multiplication_error_bound.choose) := by
    unfold case_split_companion_value
    rw [dif_neg hd, dif_pos val_multiplication_error_bound]
  have hB0 := max_invariance hR hC hT S a z X hz hs hB d (0, false)
    (Or.inr ⟨h0, Or.inr ⟨rfl, m0⟩⟩) (fun q r _ => h0 ⟨q, r⟩)
  rw [zero_false_identity] at hB0
  rw [e0, exists_z_n_satisfying_condition, ← hB0]
  have hq := val_multiplication_error_bound.choose_spec
  generalize val_multiplication_error_bound.choose = q at hq ⊢
  obtain ⟨i, s⟩ := q
  rw [sup_of_transformed_values_bool_independent D (S.w d) (S.δ d) a _ i s]
  have fin_sum_trichotomy : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases fin_sum_trichotomy with rfl | rfl | rfl
  · rw [zero_false_identity]
  · rw [derivation_quantity_invariance_under_small_valuation D (S.w d) (S.δ d) a _ hs s hq]
  · exact valuation_max_alg_closed_case hR hC hT S a z X hz hs hB d h0 hd m0 s hq

end valuation_equivalence_properties

theorem valuation_equivalence_properties : valuation_family_structure choice_max_order_preservation := by
  intro hR hC hT K F _ _ _ _ _ D S a z X hz hs hB d
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h_derivation_kernel : S.w d 2 < 1 := by rw [valuation_equivalence_properties.derivation_w_two_eq S d]; exact S.small
  have valuation_compat_2 := hC K F D S.base_valuation S.δ0 a (algebraMap K F z) S.small S.alpha_idempotent_on_projection hζ hs
  have h_finrank_bound_2 := hC K F D (S.w d) (S.δ d) a (algebraMap K F z) h_derivation_kernel (S.ap d) hζ hs
  have h_poly_ideal := ((hT K F D S a z X hz hs).2 d).2.2
  by_cases pair_relation_def : ∃ q, def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q)
  · obtain ⟨⟨i0, t0⟩, zero_character_bounded_denominator⟩ := pair_relation_def
    obtain ⟨s1, hs1⟩ := h_poly_ideal i0 ⟨t0, zero_character_bounded_denominator⟩
    have e0 := ((valuation_compat_2 (i0, t0)).2 zero_character_bounded_denominator).2.1
    have exists_z_n_satisfying_condition := ((h_finrank_bound_2 (i0, s1)).2 hs1).2.1
    by_cases norm_quotient_bound : ∃ q, def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q) ∧
        valuation_equivalence_properties.le_bound_one_quarter D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q)
    · by_cases diophantine_approx_class : ∃ q, def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q) ∧
          valuation_equivalence_properties.le_bound_one_quarter D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q)
      · obtain ⟨⟨choice_I2_lower_bound, t1⟩, r1, d1⟩ := norm_quotient_bound
        obtain ⟨⟨choice_alpha_exponential_bound, t2⟩, r2, d2⟩ := diophantine_approx_class
        have f1 : choice_I2_lower_bound = i0 := ((valuation_compat_2 (i0, t0)).2 zero_character_bounded_denominator).2.2 (choice_I2_lower_bound, t1) r1
        have f2 : choice_alpha_exponential_bound = i0 := ((h_finrank_bound_2 (i0, s1)).2 hs1).2.2 (choice_alpha_exponential_bound, t2) r2
        rw [((valuation_compat_2 (choice_I2_lower_bound, t1)).2 r1).2.1, ((h_finrank_bound_2 (choice_alpha_exponential_bound, t2)).2 r2).2.1, valuation_equivalence_properties.case_split_valuation_equivalence_properties,
          valuation_equivalence_properties.case_split_valuation_equivalence_properties, if_pos d1, if_pos d2, f1, f2]
        exact valuation_equivalence_properties.valuation_max_eq_of_equiv (valuation_equivalence_properties.derivation_product_equality_across_valuations S a _ d i0 t2 t1)
      · exact valuation_equivalence_properties.max_equality_with_root_neg_one hR hC hT S a z X hz hs hB d ⟨(i0, t0), zero_character_bounded_denominator⟩
          (fun h => diophantine_approx_class (h.mp norm_quotient_bound))
    · by_cases diophantine_approx_class : ∃ q, def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q) ∧
          valuation_equivalence_properties.le_bound_one_quarter D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q)
      · exact valuation_equivalence_properties.max_equality_with_root_neg_one hR hC hT S a z X hz hs hB d ⟨(i0, t0), zero_character_bounded_denominator⟩
          (fun h => norm_quotient_bound (h.mpr diophantine_approx_class))
      · have n0 : ¬ valuation_equivalence_properties.le_bound_one_quarter D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) (i0, t0)) :=
          fun h => norm_quotient_bound ⟨_, zero_character_bounded_denominator, h⟩
        have nd : ¬ valuation_equivalence_properties.le_bound_one_quarter D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (i0, s1)) :=
          fun h => diophantine_approx_class ⟨_, hs1, h⟩
        rw [e0, exists_z_n_satisfying_condition, valuation_equivalence_properties.case_split_valuation_equivalence_properties, valuation_equivalence_properties.case_split_valuation_equivalence_properties, if_neg n0, if_neg nd,
          valuation_equivalence_properties.sup_of_transformed_values_bool_independent D (S.w d) (S.δ d) a _ i0 s1,
          valuation_equivalence_properties.sup_of_transformed_values_bool_independent D S.base_valuation S.δ0 a _ i0 t0]
        exact valuation_equivalence_properties.max_invariance hR hC hT S a z X hz hs hB d (i0, false)
          (Or.inl ⟨t0, zero_character_bounded_denominator⟩) (fun q r h => norm_quotient_bound ⟨q, r, h⟩)
  · by_cases modular_function_space : ∃ q, def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q)
    · exact valuation_equivalence_properties.valuation_max_invariance_root_of_unity_existence hR hC hT S a z X hz hs hB d pair_relation_def modular_function_space
    · have e0 : case_split_companion_value D S.base_valuation S.δ0 a (algebraMap K F z) =
          if h : ∃ q, term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1 then
            sup_of_transformed_values D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) h.choose) else sup_of_transformed_values D S.base_valuation S.δ0 a := by
        unfold case_split_companion_value; rw [dif_neg pair_relation_def]
      have exists_z_n_satisfying_condition : case_split_companion_value D (S.w d) (S.δ d) a (algebraMap K F z) =
          if h : ∃ q, term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) q) < 1 then
            sup_of_transformed_values D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) h.choose) else sup_of_transformed_values D (S.w d) (S.δ d) a := by
        unfold case_split_companion_value; rw [dif_neg modular_function_space]
      by_cases M0 : ∃ q, term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1
      · have valuation_integral_closure_galois : ∃ q, term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) q) < 1 :=
          ⟨M0.choose, valuation_equivalence_properties.small_valuation_transfer_between_valuations S d _ M0.choose_spec⟩
        have valuation_index_unique : valuation_integral_closure_galois.choose = M0.choose :=
          valuation_equivalence_properties.unique_small_transformed_vector_index (S.w d) a _ hζ hs _ _ valuation_integral_closure_galois.choose_spec
            (valuation_equivalence_properties.small_valuation_transfer_between_valuations S d _ M0.choose_spec)
        rw [e0, exists_z_n_satisfying_condition, dif_pos M0, dif_pos valuation_integral_closure_galois, valuation_index_unique]
        exact valuation_equivalence_properties.max_invariance hR hC hT S a z X hz hs hB d M0.choose
          (Or.inr ⟨pair_relation_def, Or.inl M0.choose_spec⟩) (fun q r _ => pair_relation_def ⟨q, r⟩)
      · by_cases valuation_integral_closure_galois : ∃ q, term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) q) < 1
        · exact valuation_equivalence_properties.valuation_max_direction_independence hR hC hT S a z X hz hs hB d pair_relation_def modular_function_space
            (fun q h => M0 ⟨q, h⟩) valuation_integral_closure_galois
        · rw [e0, exists_z_n_satisfying_condition, dif_neg M0, dif_neg valuation_integral_closure_galois]
          have := valuation_equivalence_properties.max_invariance hR hC hT S a z X hz hs hB d (0, false)
            (Or.inr ⟨pair_relation_def, Or.inr ⟨rfl, fun q h => M0 ⟨q, h⟩⟩⟩) (fun q r _ => pair_relation_def ⟨q, r⟩)
          rwa [valuation_equivalence_properties.zero_false_identity] at this

end bounded_height_framework.valuation_family_main_theorem
