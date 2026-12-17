import Proofs.polynomial_valuation_dichotomy

noncomputable section

namespace bounded_height_framework.valuation_dichotomy_main

open bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework Polynomial Equiv
open Classical

namespace valuation_monotone_map_permutation

theorem valuation_sum_le_max {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (x y : F) :
    valuation_lt_r w u (x + y) ≤ max (valuation_lt_r w u x) (valuation_lt_r w u y) := by
  have key : ∀ a b : F, w a ≤ w b → valuation_lt_r w u a ≤ valuation_lt_r w u b := by
    intro a b h
    simp only [valuation_lt_r, map_pow, map_div₀, map_mul]
    gcongr
    all_goals exact zero_le
  rcases le_total (w x) (w y) with h | h
  · exact (key _ _ ((w.map_add x y).trans (max_le h le_rfl))).trans (le_max_right _ _)
  · exact (key _ _ ((w.map_add x y).trans (max_le le_rfl h))).trans (le_max_left _ _)

def lex_to_real_component : ℝ ×ₗ ℤ →+ ℝ ×ₗ ℤ where
  toFun x := toLex ((ofLex x).1, 0)
  map_zero' := rfl
  map_add' x y := by
    apply ofLex.injective
    ext <;> simp

theorem lex_to_real_component_apply (x : ℝ ×ₗ ℤ) : lex_to_real_component x = toLex ((ofLex x).1, 0) := rfl

def valuation_monotone_map : Γ →*₀ Γ := WithZero.map' (AddMonoidHom.toMultiplicative lex_to_real_component)

theorem valuation_monotone_map_is_monotone : Monotone valuation_monotone_map := by
  intro x y h
  induction x using WithZero.recZeroCoe with
  | zero => simp
  | coe a =>
    induction y using WithZero.recZeroCoe with
    | zero => exact absurd h (by simp)
    | coe b =>
      rw [valuation_monotone_map, WithZero.map'_coe, WithZero.map'_coe, WithZero.coe_le_coe]
      rw [WithZero.coe_le_coe] at h
      have h' : Multiplicative.toAdd a ≤ Multiplicative.toAdd b := h
      show lex_to_real_component (Multiplicative.toAdd a) ≤ lex_to_real_component (Multiplicative.toAdd b)
      rw [Prod.Lex.le_iff] at h' ⊢
      simp only [lex_to_real_component_apply, ofLex_toLex]
      rcases h' with h' | ⟨h', -⟩
      · exact Or.inl h'
      · exact Or.inr ⟨h', le_rfl⟩

theorem valuation_map_injective_valuation_monotone_map_permutation (x y : Γ) (h0 : x = 0 ↔ y = 0) (hl : log_cubed_bound x = log_cubed_bound y) (ho : valuation_int_part y = 0) :
    valuation_monotone_map x = y := by
  induction x using WithZero.recZeroCoe with
  | zero => rw [map_zero]; exact (h0.mp rfl).symm
  | coe a =>
    induction y using WithZero.recZeroCoe with
    | zero => exact absurd (h0.mpr rfl) (by simp)
    | coe b =>
      rw [valuation_monotone_map, WithZero.map'_coe, WithZero.coe_inj]
      simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe,
        neg_eq_zero] at hl ho
      apply Multiplicative.toAdd.injective
      apply ofLex.injective
      show ofLex (lex_to_real_component (Multiplicative.toAdd a)) = ofLex (Multiplicative.toAdd b)
      rw [lex_to_real_component_apply, ofLex_toLex]
      ext
      · exact hl
      · exact ho.symm

theorem derivation_valuation_compatibility {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (g : F) : valuation_monotone_map (S.w d g) = S.base_valuation g :=
  valuation_map_injective_valuation_monotone_map_permutation _ _ (by simp) (S.size d g) (S.valuation_int_zero g)

theorem derivation_valuation_transfer_valuation_monotone_map_permutation {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D)
    (d : S.Dir) (v : Fin 4 → F) : witt_congruence_pair D S.base_valuation v → witt_congruence_pair D (S.w d) v := by
  have boolean_component_weight : ∀ g, valuation_monotone_map (S.w d g) = S.base_valuation g := derivation_valuation_compatibility S d
  have hm : Monotone valuation_monotone_map := valuation_monotone_map_is_monotone
  have hA : valuation_monotone_map (norm_sup (S.w d) v) = norm_sup S.base_valuation v := by
    unfold norm_sup
    rw [Finset.apply_sup_eq_sup_comp_of_linearOrder _ hm (map_zero _)]
    simp only [Function.comp_def, boolean_component_weight]
  have hp : ∀ i j, valuation_monotone_map (bounded_height_framework.valuation_dichotomy_main.pp D (S.w d) v i j) =
      bounded_height_framework.valuation_dichotomy_main.pp D S.base_valuation v i j := by
    intro i j
    simp only [bounded_height_framework.valuation_dichotomy_main.pp, map_div₀, map_pow, boolean_component_weight, hA]
  have he : valuation_monotone_map (bounded_height_framework.valuation_dichotomy_main.pair_sup D (S.w d) v) = bounded_height_framework.valuation_dichotomy_main.pair_sup D S.base_valuation v := by
    unfold bounded_height_framework.valuation_dichotomy_main.pair_sup
    rw [Finset.apply_sup_eq_sup_comp_of_linearOrder _ hm (map_zero _)]
    simp only [Function.comp_def, hp]
  have hn : valuation_monotone_map (bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D (S.w d) v) = bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D S.base_valuation v := by
    simp only [bounded_height_framework.valuation_dichotomy_main.cross_pair_norm, hm.map_max, hp]
  have lt : ∀ a b : Γ, valuation_monotone_map a < valuation_monotone_map b → a < b :=
    fun a b h => lt_of_not_ge fun h' => h.not_ge (hm h')
  rintro ⟨h1, h2, h3⟩
  refine ⟨lt _ _ ?_, lt _ _ ?_, lt _ _ ?_⟩
  · rw [hn, he]; exact h1
  · rw [boolean_component_weight, boolean_component_weight]; exact h2
  · rw [boolean_component_weight, boolean_component_weight]; exact h3

theorem value_group_decomposition_valuation_monotone_map_permutation (γ : Γ) (hγ : γ ≠ 0) :
    ∃ x : Multiplicative (ℝ ×ₗ ℤ), γ = (x : Γ) ∧ log_cubed_bound γ = (ofLex (Multiplicative.toAdd x)).1 ∧
      valuation_int_part γ = -(ofLex (Multiplicative.toAdd x)).2 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  refine ⟨x, rfl, ?_, ?_⟩
  · simp [log_cubed_bound, WithZero.coe_ne_zero]
  · simp [valuation_int_part, WithZero.coe_ne_zero]

theorem valuation_component_monotone {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h : γ ≤ δ) : log_cubed_bound γ ≤ log_cubed_bound δ := by
  obtain ⟨x, rfl, hx, -⟩ := value_group_decomposition_valuation_monotone_map_permutation γ hγ
  obtain ⟨y, rfl, hy, -⟩ := value_group_decomposition_valuation_monotone_map_permutation δ hδ
  rw [hx, hy]
  have h1 : x ≤ y := WithZero.coe_le_coe.mp h
  have h2 : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := Multiplicative.toAdd_le.mpr h1
  rcases Prod.Lex.le_iff.mp h2 with h3 | ⟨h3, -⟩
  · exact h3.le
  · exact h3.le

theorem valuation_component_order_reflects {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h : log_cubed_bound γ ≤ log_cubed_bound δ)
    (h_key_determines_gamma : valuation_int_part γ = 0) (h_val_int_delta : valuation_int_part δ = 0) : γ ≤ δ := by
  obtain ⟨x, rfl, hx, hxo⟩ := value_group_decomposition_valuation_monotone_map_permutation γ hγ
  obtain ⟨y, rfl, hy, hyo⟩ := value_group_decomposition_valuation_monotone_map_permutation δ hδ
  rw [hx, hy] at h
  rw [hxo] at h_key_determines_gamma
  rw [hyo] at h_val_int_delta
  apply WithZero.coe_le_coe.mpr
  apply Multiplicative.toAdd_le.mp
  apply Prod.Lex.le_iff.mpr
  rcases h.lt_or_eq with h3 | h3
  · exact Or.inl h3
  · exact Or.inr ⟨h3, by omega⟩

theorem valuation_w_preserves_min_under_condition {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D)
    (d : S.Dir) (v : Fin 4 → F) (i : Fin 4) : S.w d (v i) = norm_sup (S.w d) v → S.base_valuation (v i) = norm_sup S.base_valuation v := by
  intro h
  apply le_antisymm
  · exact Finset.le_sup (f := fun j => S.base_valuation (v j)) (Finset.mem_univ i)
  · apply Finset.sup_le
    intro j _
    have hj : S.w d (v j) ≤ norm_sup (S.w d) v :=
      Finset.le_sup (f := fun j => S.w d (v j)) (Finset.mem_univ j)
    rw [← h] at hj
    by_cases h_j_bound : v j = 0
    · simp [h_j_bound]
    have tendsto_v : v i ≠ 0 := by
      intro h0
      apply h_j_bound
      rw [h0, map_zero] at hj
      exact (S.w d).zero_iff.mp (le_antisymm hj zero_le)
    have hdj : S.w d (v j) ≠ 0 := (S.w d).ne_zero_iff.mpr h_j_bound
    have hdi : S.w d (v i) ≠ 0 := (S.w d).ne_zero_iff.mpr tendsto_v
    have hl := valuation_component_monotone hdj hdi hj
    rw [S.size, S.size] at hl
    exact valuation_component_order_reflects ((S.base_valuation).ne_zero_iff.mpr h_j_bound) ((S.base_valuation).ne_zero_iff.mpr tendsto_v) hl
      (S.valuation_int_zero _) (S.valuation_int_zero _)

theorem valuation_min_permutation_invariant {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (τ : Perm (Fin 4)) : norm_sup w (u ∘ τ) = norm_sup w u := by
  unfold norm_sup
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (τ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ τ) i)) (Finset.mem_univ (τ.symm i))
    simpa using this

theorem pp_permutation_reindexing {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ τ) i j = pp D w u (τ i) (τ j) := by
  simp only [pp, valuation_min_permutation_invariant, Function.comp]

theorem permutation_invariance_valuation_monotone_map_permutation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) :
    bounded_height_framework.valuation_dichotomy_main.pair_sup D w (u ∘ τ) = bounded_height_framework.valuation_dichotomy_main.pair_sup D w u := by
  unfold bounded_height_framework.valuation_dichotomy_main.pair_sup
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [pp_permutation_reindexing]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (τ c.1, τ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ τ) c.1 c.2)
      (Finset.mem_univ (τ.symm c.1, τ.symm c.2))
    simpa [pp_permutation_reindexing] using this

theorem derivation_inverse_negation_valuation_monotone_map_permutation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : derivative_ratio_valuation_dichotomy_main D x⁻¹ = -derivative_ratio_valuation_dichotomy_main D x := by
  by_cases hx : x = 0
  · simp [derivative_ratio_valuation_dichotomy_main, hx]
  · simp only [derivative_ratio_valuation_dichotomy_main, Derivation.leibniz_inv, smul_eq_mul]
    field_simp

theorem pp_symmetric_valuation_monotone_map_permutation_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold pp
  rw [show u j / u i = (u i / u j)⁻¹ by rw [inv_div], derivation_inverse_negation_valuation_monotone_map_permutation,
    Odd.neg_pow (by decide), mul_neg, Valuation.map_neg, mul_comm (u j) (u i)]

theorem fin4_swap_characterization (a b c : Fin 4) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) :
    (b = swap 1 a 2 ∧ c = swap 1 a 3) ∨ (b = swap 1 a 3 ∧ c = swap 1 a 2) := by
  revert a b c
  decide

theorem invariant_under_fixing_zero_perm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) (hτ : τ 0 = 0) :
    exists_small_pair D w (u ∘ τ) → exists_small_pair D w u := by
  rintro ⟨i, hi⟩
  set ρ : Perm (Fin 4) := (swap 1 i.succ).trans τ with h_rho_def_2
  have hρ : good_tuple_drop i (u ∘ τ) = u ∘ ρ := by
    ext k; simp [good_tuple_drop, ρ]
  have h_delta_bound_4 : ρ 0 = 0 := by
    simp only [h_rho_def_2, Equiv.trans_apply]
    rw [swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm, hτ]
  have kernel_nonzero_3 : ∀ a b : Fin 4, a ≠ b → ρ a ≠ ρ b := fun a b h e => h (ρ.injective e)
  have h1 : ρ 1 ≠ 0 := h_delta_bound_4 ▸ kernel_nonzero_3 1 0 (by decide)
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, j.succ = ρ 1 := ⟨(ρ 1).pred h1, Fin.succ_pred _ _⟩
  refine ⟨j, ?_⟩
  rw [hρ, permutation_invariance_valuation_monotone_map_permutation] at hi
  have e1 : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w (u ∘ ρ) = max (pp D w u 0 (ρ 1)) (pp D w u (ρ 2) (ρ 3)) := by
    simp only [bounded_height_framework.valuation_dichotomy_main.cross_pair_norm, pp_permutation_reindexing, h_delta_bound_4]
  have e2 : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w (good_tuple_drop j u) =
      max (pp D w u 0 (ρ 1)) (pp D w u (swap 1 (ρ 1) 2) (swap 1 (ρ 1) 3)) := by
    have : good_tuple_drop j u = u ∘ (swap 1 j.succ : Perm (Fin 4)) := rfl
    rw [this]
    simp only [bounded_height_framework.valuation_dichotomy_main.cross_pair_norm, pp_permutation_reindexing, hj]
    rw [swap_apply_of_ne_of_ne (by decide) (hj ▸ Fin.succ_ne_zero j).symm, swap_apply_left]
  have ratio_bilinear_derivation_difference : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w (good_tuple_drop j u) = bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w (u ∘ ρ) := by
    rw [e1, e2]
    rcases fin4_swap_characterization (ρ 1) (ρ 2) (ρ 3) h1 (h_delta_bound_4 ▸ kernel_nonzero_3 2 0 (by decide))
      (h_delta_bound_4 ▸ kernel_nonzero_3 3 0 (by decide)) (kernel_nonzero_3 1 2 (by decide)) (kernel_nonzero_3 1 3 (by decide))
      (kernel_nonzero_3 2 3 (by decide)) with ⟨hb, hc⟩ | ⟨hb, hc⟩
    · rw [hb, hc]
    · rw [hb, hc, pp_symmetric_valuation_monotone_map_permutation_2 D w u (swap 1 (ρ 1) 3)]
  rw [ratio_bilinear_derivation_difference]
  exact hi

theorem valuation_bound_on_valuation_monotone_map_permutation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hδ : approximation_sequence 2 w δ) (two : (2 : F) ≠ 0)
    (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (delta_symbol_half D δ (-x) (-y)) ≤ max (w (delta_symbol_half D δ x y)) (max (w (derivative_ratio_valuation_dichotomy_main D x)) (w (derivative_ratio_valuation_dichotomy_main D y))) := by
  have h2 : w 2 ≠ 0 := by simpa using two
  have h_delta_nonneg : δ 0 = 0 := by
    have := hδ.add 0 0
    simpa using this
  have hneg : ∀ z : F, w (δ (-z) + δ z) ≤ w 2 * w z := by
    intro z
    have := hδ.add z (-z)
    rw [add_neg_cancel, h_delta_nonneg, Valuation.map_neg, max_self, ← Valuation.map_neg] at this
    simpa [add_comm] using this
  set e1 := δ (-x) + δ x with he1
  set e2 := δ (-y) + δ y with e2_intertwining
  have key : delta_symbol_half D δ (-x) (-y) = delta_symbol_half D δ x y + ((e2 / y) * derivative_ratio_valuation_dichotomy_main D x - (e1 / x) * derivative_ratio_valuation_dichotomy_main D y) / 2 := by
    have a1 : δ (-x) = e1 - δ x := by rw [he1]; ring
    have a2 : δ (-y) = e2 - δ y := by rw [e2_intertwining]; ring
    simp only [delta_symbol_half, symbol, derivative_ratio_valuation_dichotomy_main, map_neg, a1, a2]
    field_simp
    ring
  have b : ∀ (e z t : F), z ≠ 0 → w e ≤ w 2 * w z → w (e / z * t) ≤ w 2 * w t := by
    intro e z t hz he
    have hz' : w z ≠ 0 := by simpa using hz
    rw [map_mul, Valuation.map_div, div_eq_mul_inv]
    calc w e * (w z)⁻¹ * w t ≤ w 2 * w z * (w z)⁻¹ * w t := by gcongr
      _ = w 2 * w t := by rw [mul_assoc (w 2), mul_inv_cancel₀ hz', mul_one]
  rw [key]
  refine (Valuation.map_add _ _ _).trans (max_le_max le_rfl ?_)
  rw [Valuation.map_div, div_le_iff₀ (zero_lt_iff.mpr h2)]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · calc _ ≤ w 2 * w (derivative_ratio_valuation_dichotomy_main D x) := b _ _ _ hy (hneg y)
      _ ≤ _ := by rw [mul_comm]; gcongr; exact le_max_left _ _
  · calc _ ≤ w 2 * w (derivative_ratio_valuation_dichotomy_main D y) := b _ _ _ hx (hneg x)
      _ ≤ _ := by rw [mul_comm]; gcongr; exact le_max_right _ _

theorem main_valuation_inequality_valuation_monotone_map_permutation_2 (hA : polynomial_data_structure) (hS : nonzero_symmetric_valuation) (hN : permutation_existence_and_bound) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, alg_indep_data_algebraic_independence_bounding S t) (zero_character_bounded_denominator : q_add_mul_structure S.base_valuation S.δ0 q0) (hq : ∀ d, q_add_mul_structure (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : (∀ i, ¬ witt_congruence_pair D (S.w d) (good_tuple_drop i (u ∘ σ)))) (h2 : (S.w d) ((u ∘ σ) 0) = norm_sup (S.w d) (u ∘ σ))
    (h_coeff_eq_9 : (∀ i, ¬ witt_congruence_pair D S.base_valuation (good_tuple_drop i (u ∘ σ)))) (h2' : S.base_valuation ((u ∘ σ) 0) = norm_sup S.base_valuation (u ∘ σ))
    (hz : ¬ exists_small_pair D S.base_valuation u) :
    valuation_lt_r S.base_valuation u ((specific_cross_term D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) - (specific_cross_term D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0)) ≤ S.base_valuation 2 ^ 49 * total_rank_sum D S.base_valuation S.δ0 u := by
  have h2 : S.base_valuation 2 < 1 := by simpa using S.small
  have two : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero : (2 : K) ≠ 0)
    rw [map_ofNat, map_zero] at h
    exact h
  have h_im_bound := hS K F D u hu S.base_valuation S.δ0 q0 h2 S.alpha_idempotent_on_projection zero_character_bounded_denominator
  have norm_times_unit : norm_sup S.base_valuation (u ∘ σ) = norm_sup S.base_valuation u := valuation_min_permutation_invariant _ _ _
  have evaluation_degree_bound_weighted_homogeneity_evaluation_integral : ¬ exists_small_pair D S.base_valuation (u ∘ σ) := fun h => hz (invariant_under_fixing_zero_perm D S.base_valuation u σ hσ h)
  have h_matrix_eq : bounded_height_framework.valuation_dichotomy_main.total_rank_sum D S.base_valuation S.δ0 u = (max (bounded_height_framework.valuation_dichotomy_main.pair_sup D S.base_valuation (u ∘ σ))
      (Finset.univ.sup fun k => product_weight D S.base_valuation S.δ0 ((u ∘ σ) ∘ swap 0 k))) ^ 14 := by
    rw [← h_im_bound.2.1 σ]
    simp only [bounded_height_framework.valuation_dichotomy_main.total_rank_sum, evaluation_degree_bound_weighted_homogeneity_evaluation_integral, ↓reduceDIte]
  set v := u ∘ σ with boolean_component_weight
  set M := max (bounded_height_framework.valuation_dichotomy_main.pair_sup D S.base_valuation v) (Finset.univ.sup fun k => product_weight D S.base_valuation S.δ0 (v ∘ swap 0 k))
    with hM
  set w := S.base_valuation with hw
  set N := norm_sup w u with hN
  have h_v_ne_zero_2 : ∀ i, v i ≠ 0 := fun i => hu.ne (σ i)
  have cons_le_sum_pairs : v 0 = u 0 := by simp [boolean_component_weight, hσ]
  have hw0 : w (v 0) = N := h2'.trans norm_times_unit
  have valuation_bound_submodule_2 : N ≠ 0 := by rw [← hw0]; simpa using h_v_ne_zero_2 0
  have h_pos_n : 0 < N := zero_lt_iff.mpr valuation_bound_submodule_2
  have hle : ∀ i, w (v i) ≤ N := fun i =>
    norm_times_unit ▸ Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have H_product_rule : ∏ i, u i = ∏ i, v i := (Equiv.prod_comp σ u).symm
  set P := w (∏ i, v i) with hP
  have h_fourth_chosen : P = N * w (v 1) * w (v 2) * w (v 3) := by
    rw [hP, Fin.prod_univ_four, map_mul, map_mul, map_mul, hw0]
  set x := v 1 / v 3 with hx
  set y := v 2 / v 3 with hy
  have hx0 : x ≠ 0 := div_ne_zero (h_v_ne_zero_2 1) (h_v_ne_zero_2 3)
  have hy0 : y ≠ 0 := div_ne_zero (h_v_ne_zero_2 2) (h_v_ne_zero_2 3)
  set s := max (w (delta_symbol_half D S.δ0 x y)) (max (w (derivative_ratio_valuation_dichotomy_main D x)) (w (derivative_ratio_valuation_dichotomy_main D y))) with hs
  have coordinate_growth_bound : P * w (delta_symbol_half D S.δ0 x y) ^ 7 / N ^ 4 ≤ M := by
    have e : product_weight D w S.δ0 v = P * w (delta_symbol_half D S.δ0 x y) ^ 7 / N ^ 4 := by
      simp only [product_weight, map_mul, map_pow, norm_times_unit, hP, hx, hy]
    rw [← e]
    refine le_trans ?_ (le_max_right _ _)
    have := Finset.le_sup (f := fun k => product_weight D w S.δ0 (v ∘ swap 0 k)) (Finset.mem_univ 0)
    simpa using this
  have tom : ∀ a b : Fin 4, (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) →
      P * w (derivative_ratio_valuation_dichotomy_main D (v a / v 3)) ^ 7 / N ^ 4 ≤ M := by
    intro a b hab
    have hep : pp D w v a 3 ≤ M := by
      refine le_trans ?_ (le_max_left _ _)
      exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (a, 3))
    refine le_trans ?_ hep
    have pp_expand : pp D w v a 3 = w (v a) * w (v 3) * w (derivative_ratio_valuation_dichotomy_main D (v a / v 3)) ^ 7 / N ^ 2 := by
      simp only [pp, map_mul, map_pow, norm_times_unit]
    rw [pp_expand, h_fourth_chosen]
    have e : N * w (v 1) * w (v 2) * w (v 3) = N * w (v a) * w (v b) * w (v 3) := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · rw [mul_assoc N, mul_comm (w (v 1)), ← mul_assoc N]
    rw [e]
    have e2 : N * w (v a) * w (v b) * w (v 3) * w (derivative_ratio_valuation_dichotomy_main D (v a / v 3)) ^ 7 / N ^ 4 =
        w (v a) * w (v 3) * w (derivative_ratio_valuation_dichotomy_main D (v a / v 3)) ^ 7 / N ^ 2 * (w (v b) / N) := by
      field_simp
    rw [e2]
    calc _ ≤ w (v a) * w (v 3) * w (derivative_ratio_valuation_dichotomy_main D (v a / v 3)) ^ 7 / N ^ 2 * 1 := by
          gcongr
          exact (div_le_iff₀ h_pos_n).2 (by simpa using hle b)
      _ = _ := mul_one _
  have commutator_defect_with_ab : P * w (derivative_ratio_valuation_dichotomy_main D x) ^ 7 / N ^ 4 ≤ M := tom 1 2 (Or.inl ⟨rfl, rfl⟩)
  have ty : P * w (derivative_ratio_valuation_dichotomy_main D y) ^ 7 / N ^ 4 ≤ M := tom 2 1 (Or.inr ⟨rfl, rfl⟩)
  have s_component : P * s ^ 7 / N ^ 4 ≤ M := by
    have hc : s = w (delta_symbol_half D S.δ0 x y) ∨ s = w (derivative_ratio_valuation_dichotomy_main D x) ∨ s = w (derivative_ratio_valuation_dichotomy_main D y) := by
      rcases max_choice (w (delta_symbol_half D S.δ0 x y)) (max (w (derivative_ratio_valuation_dichotomy_main D x)) (w (derivative_ratio_valuation_dichotomy_main D y))) with h | h
      · exact Or.inl (hs.trans h)
      · rcases max_choice (w (derivative_ratio_valuation_dichotomy_main D x)) (w (derivative_ratio_valuation_dichotomy_main D y)) with h' | h'
        · exact Or.inr (Or.inl ((hs.trans h).trans h'))
        · exact Or.inr (Or.inr ((hs.trans h).trans h'))
    rcases hc with e | e | e <;> rw [e] <;> assumption
  have log_height_upper_bound_height_bounds_and_monotonicity : size D w S.δ0 (-v 1 / v 3) (-v 2 / v 3) ≤ s := by
    have h_neg_symmetry_2 : ∀ z : F, derivative_ratio_valuation_dichotomy_main D (-z) = derivative_ratio_valuation_dichotomy_main D z := fun z => by simp [derivative_ratio_valuation_dichotomy_main, neg_div_neg_eq]
    rw [neg_div, neg_div]
    unfold size
    rw [h_neg_symmetry_2, h_neg_symmetry_2]
    exact max_le (valuation_bound_on_valuation_monotone_map_permutation D w S.δ0 (by simpa using S.alpha_idempotent_on_projection) two x y hx0 hy0)
      (max_le (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _)))
  have hU := hA.2.2.2 K F D u hu S q0 q hB zero_character_bounded_denominator hq d (-v 1 / v 3) (-v 2 / v 3)
    (div_ne_zero (neg_ne_zero.mpr (h_v_ne_zero_2 1)) (h_v_ne_zero_2 3))
    (div_ne_zero (neg_ne_zero.mpr (h_v_ne_zero_2 2)) (h_v_ne_zero_2 3))
  have hXY : w (specific_cross_term D S.δ0 q0 v - specific_cross_term D (S.δ d) (q d) v) ≤ w 2 * s ^ 2 := by
    rw [Valuation.map_sub_swap]
    exact hU.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le log_height_upper_bound_height_bounds_and_monotonicity 2))
  rw [h_matrix_eq]
  unfold valuation_lt_r
  rw [← sub_div, cons_le_sum_pairs, H_product_rule]
  have ratio_bilinear_derivation_difference : w ((∏ i, v i) ^ 2 * ((specific_cross_term D S.δ0 q0 v - specific_cross_term D (S.δ d) (q d) v) / u 0) ^ 7 / u 0) =
      P ^ 2 * w (specific_cross_term D S.δ0 q0 v - specific_cross_term D (S.δ d) (q d) v) ^ 7 / N ^ 8 := by
    rw [← cons_le_sum_pairs]
    simp only [map_mul, map_pow, Valuation.map_div, hw0, hP]
    field_simp
  rw [ratio_bilinear_derivation_difference]
  have bounded_rational_projection_from_linear_map : P ^ 2 * (w 2 * s ^ 2) ^ 7 / N ^ 8 = w 2 ^ 7 * (P * s ^ 7 / N ^ 4) ^ 2 := by
    field_simp
  calc (P ^ 2 * w (specific_cross_term D S.δ0 q0 v - specific_cross_term D (S.δ d) (q d) v) ^ 7 / N ^ 8) ^ 7
      ≤ (P ^ 2 * (w 2 * s ^ 2) ^ 7 / N ^ 8) ^ 7 :=
        pow_le_pow_left₀ zero_le (div_le_div_of_nonneg_right
          (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hXY 7)) zero_le) 7
    _ = w 2 ^ 49 * (P * s ^ 7 / N ^ 4) ^ 14 := by rw [bounded_rational_projection_from_linear_map, mul_pow, ← pow_mul, ← pow_mul]
    _ ≤ w 2 ^ 49 * M ^ 14 := mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le s_component 14)

theorem derivation_multiplicativity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : derivative_ratio_valuation_dichotomy_main D (g * h) = derivative_ratio_valuation_dichotomy_main D g + derivative_ratio_valuation_dichotomy_main D h := by
  simp only [derivative_ratio_valuation_dichotomy_main, Derivation.leibniz, smul_eq_mul]
  field_simp
  ring

theorem derivation_negation_invariance_valuation_monotone_map_permutation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : derivative_ratio_valuation_dichotomy_main D (-g) = derivative_ratio_valuation_dichotomy_main D g := by
  simp only [derivative_ratio_valuation_dichotomy_main, Derivation.map_neg, neg_div_neg_eq]

theorem valuation_quotient_symmetry {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    w (derivative_ratio_valuation_dichotomy_main D (b / a)) = w (derivative_ratio_valuation_dichotomy_main D (a / b)) := by
  have e := derivation_multiplicativity D (div_ne_zero ha hb) (div_ne_zero hb ha)
  rw [show a / b * (b / a) = 1 by field_simp] at e
  have e1 : derivative_ratio_valuation_dichotomy_main D (1 : F) = 0 := by simp [derivative_ratio_valuation_dichotomy_main]
  rw [e1] at e
  have : derivative_ratio_valuation_dichotomy_main D (b / a) = - derivative_ratio_valuation_dichotomy_main D (a / b) := by linear_combination -e
  rw [this, Valuation.map_neg]

theorem derivation_quotient_decomposition {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y z : F} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    derivative_ratio_valuation_dichotomy_main D (x / y) = derivative_ratio_valuation_dichotomy_main D (x / z) - derivative_ratio_valuation_dichotomy_main D (y / z) := by
  have e := derivation_multiplicativity D (div_ne_zero hx hy) (div_ne_zero hy hz)
  rw [show x / y * (y / z) = x / z by field_simp] at e
  rw [e]; ring

theorem valuation_average_bound {F : Type} [Field F] (w : Valuation F Γ) (h2 : (2 : F) ≠ 0)
    (a b c d : F) (ha : w a ≤ w 2) (hb : w b ≤ w 2) :
    w ((a * c + b * d) / 2) ≤ max (w c) (w d) := by
  have exists_lift_with_decomposition : 0 < w 2 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h2)
  rw [map_div₀, div_le_iff₀ exists_lift_with_decomposition]
  refine (Valuation.map_add w _ _).trans (max_le ?_ ?_)
  · rw [Valuation.map_mul, mul_comm]
    exact mul_le_mul' (le_max_left _ _) ha
  · rw [Valuation.map_mul, mul_comm]
    exact mul_le_mul' (le_max_right _ _) hb

theorem delta_zero_is_zero_valuation_monotone_map_permutation {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : approximation_sequence 2 w δ) : δ 0 = 0 := by
  have h := hap.add 0 0
  simp only [add_zero, map_zero, max_self, mul_zero, le_zero_iff, Valuation.zero_iff] at h
  linear_combination -h

theorem valuation_delta_neg_plus_pos_div {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : approximation_sequence 2 w δ) {A : F} (hA : A ≠ 0) : w ((δ (-A) + δ A) / A) ≤ w 2 := by
  have h := hap.add A (-A)
  rw [add_neg_cancel, delta_zero_is_zero_valuation_monotone_map_permutation w δ hap, Valuation.map_neg, max_self,
    Nat.cast_ofNat] at h
  have hA' : 0 < w A := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hA)
  rw [map_div₀, div_le_iff₀ hA']
  rw [show (0 : F) - δ A - δ (-A) = -(δ (-A) + δ A) by ring, Valuation.map_neg] at h
  exact h

theorem valuation_bilinear_form_neg_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ) (h2 : (2 : F) ≠ 0) {A B : F}
    (hA : A ≠ 0) (hB : B ≠ 0) :
    w (delta_symbol_half D δ (-A) (-B)) ≤ max (w (delta_symbol_half D δ A B)) (max (w (derivative_ratio_valuation_dichotomy_main D A)) (w (derivative_ratio_valuation_dichotomy_main D B))) := by
  have key : delta_symbol_half D δ (-A) (-B) = delta_symbol_half D δ A B +
      ((-((δ (-A) + δ A) / A)) * derivative_ratio_valuation_dichotomy_main D B + ((δ (-B) + δ B) / B) * derivative_ratio_valuation_dichotomy_main D A) / 2 := by
    simp only [delta_symbol_half, symbol, derivative_ratio_valuation_dichotomy_main, Derivation.map_neg]
    field_simp
    ring
  rw [key]
  refine (Valuation.map_add w _ _).trans (max_le_max le_rfl ?_)
  refine (valuation_average_bound w h2 _ _ _ _ ?_ (valuation_delta_neg_plus_pos_div w δ hap hB)).trans ?_
  · rw [Valuation.map_neg]; exact valuation_delta_neg_plus_pos_div w δ hap hA
  · rw [max_comm]

theorem bilinear_form_antisymmetry_valuation_monotone_map_permutation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (A B : F) : delta_symbol_half D δ B A = - delta_symbol_half D δ A B := by
  simp only [delta_symbol_half, symbol]
  ring

theorem valuation_quotient_bilinear_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ) (h2 : (2 : F) ≠ 0)
    {A B : F} (hA : A ≠ 0) (hB : B ≠ 0) :
    w (delta_symbol_half D δ (A / B) B⁻¹ + delta_symbol_half D δ A B) ≤ max (w (derivative_ratio_valuation_dichotomy_main D B)) (w (derivative_ratio_valuation_dichotomy_main D (A / B))) := by
  have key : delta_symbol_half D δ (A / B) B⁻¹ + delta_symbol_half D δ A B =
      (((δ A - A / B * δ B - B * δ (A / B)) / A) * derivative_ratio_valuation_dichotomy_main D B +
        (-(B * δ B⁻¹ + B⁻¹ * δ B)) * derivative_ratio_valuation_dichotomy_main D (A / B)) / 2 := by
    simp only [delta_symbol_half, symbol, derivative_ratio_valuation_dichotomy_main, Derivation.leibniz_div, Derivation.leibniz_inv, smul_eq_mul]
    field_simp
    ring
  rw [key]
  have hA' : 0 < w A := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hA)
  refine valuation_average_bound w h2 _ _ _ _ ?_ ?_
  · have h := hap.mul (A / B) B
    rw [div_mul_cancel₀ A hB, Nat.cast_ofNat, ← Valuation.map_mul, div_mul_cancel₀ A hB] at h
    rw [map_div₀, div_le_iff₀ hA']
    exact h
  · have h := hap.mul B B⁻¹
    rw [mul_inv_cancel₀ hB, Nat.cast_ofNat, ← Valuation.map_mul, mul_inv_cancel₀ hB,
      Valuation.map_one, mul_one] at h
    have h1 := hap.mul 1 1
    rw [mul_one, Nat.cast_ofNat, Valuation.map_one, mul_one, mul_one, one_mul] at h1
    rw [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at h1
    rw [Valuation.map_neg, show B * δ B⁻¹ + B⁻¹ * δ B = δ 1 - (δ 1 - B * δ B⁻¹ - B⁻¹ * δ B) by ring]
    exact (Valuation.map_sub w _ _).trans (max_le h1 h)

theorem valuation_triple_ratio_bilinear_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ) (h2 : (2 : F) ≠ 0)
    {x y z : F} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    w (delta_symbol_half D δ (x / y) (z / y)) ≤
      max (w (delta_symbol_half D δ (x / z) (y / z))) (max (w (derivative_ratio_valuation_dichotomy_main D (y / z))) (w (derivative_ratio_valuation_dichotomy_main D (x / y)))) := by
  have h := valuation_quotient_bilinear_bound D w δ hap h2 (div_ne_zero hx hz) (div_ne_zero hy hz)
  rw [show x / z / (y / z) = x / y by field_simp, inv_div] at h
  rw [show delta_symbol_half D δ (x / y) (z / y) = (delta_symbol_half D δ (x / y) (z / y) + delta_symbol_half D δ (x / z) (y / z)) -
    delta_symbol_half D δ (x / z) (y / z) by ring]
  refine (Valuation.map_sub w _ _).trans ?_
  rw [max_comm]
  exact max_le_max le_rfl h

theorem fin4_three_distinct_nonzero_permutations : ∀ a b c : Fin 4, a ≠ 0 → b ≠ 0 → c ≠ 0 → a ≠ b → a ≠ c → b ≠ c →
    (a = 1 ∧ b = 2 ∧ c = 3) ∨ (a = 2 ∧ b = 1 ∧ c = 3) ∨ (a = 1 ∧ b = 3 ∧ c = 2) ∨
    (a = 3 ∧ b = 1 ∧ c = 2) ∨ (a = 2 ∧ b = 3 ∧ c = 1) ∨ (a = 3 ∧ b = 2 ∧ c = 1) := by
  intro a b c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp

theorem valuation_permuted_bilinear_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ) (h2 : (2 : F) ≠ 0)
    (t : Fin 4 → F) (kernel_nonzero_3 : ∀ i, t i ≠ 0) (a b c : Fin 4)
    (habc : (a = 1 ∧ b = 2 ∧ c = 3) ∨ (a = 2 ∧ b = 1 ∧ c = 3) ∨ (a = 1 ∧ b = 3 ∧ c = 2) ∨
      (a = 3 ∧ b = 1 ∧ c = 2) ∨ (a = 2 ∧ b = 3 ∧ c = 1) ∨ (a = 3 ∧ b = 2 ∧ c = 1)) :
    size D w δ (-t a / t c) (-t b / t c) ≤ max (w (delta_symbol_half D δ (t 1 / t 3) (t 2 / t 3)))
      (max (max (w (derivative_ratio_valuation_dichotomy_main D (t 1 / t 2))) (w (derivative_ratio_valuation_dichotomy_main D (t 1 / t 3)))) (w (derivative_ratio_valuation_dichotomy_main D (t 2 / t 3)))) := by
  have hn := valuation_bilinear_form_neg_bound D w δ hap h2 (div_ne_zero (kernel_nonzero_3 a) (kernel_nonzero_3 c))
    (div_ne_zero (kernel_nonzero_3 b) (kernel_nonzero_3 c))
  have hs : size D w δ (-t a / t c) (-t b / t c) ≤ max (w (delta_symbol_half D δ (t a / t c) (t b / t c)))
      (max (w (derivative_ratio_valuation_dichotomy_main D (t a / t c))) (w (derivative_ratio_valuation_dichotomy_main D (t b / t c)))) := by
    unfold size
    rw [neg_div, neg_div, derivation_negation_invariance_valuation_monotone_map_permutation, derivation_negation_invariance_valuation_monotone_map_permutation]
    exact max_le hn (le_max_right _ _)
  refine hs.trans ?_
  have symmetry_instance_2 := valuation_quotient_symmetry D w (kernel_nonzero_3 1) (kernel_nonzero_3 2)
  have h_lt_p := valuation_quotient_symmetry D w (kernel_nonzero_3 1) (kernel_nonzero_3 3)
  have h_linear_comb_lt := valuation_quotient_symmetry D w (kernel_nonzero_3 2) (kernel_nonzero_3 3)
  have s := fun i j => congrArg w (bilinear_form_antisymmetry_valuation_monotone_map_permutation D δ (t i / t 3) (t j / t 3))
  have s2 := fun i j => congrArg w (bilinear_form_antisymmetry_valuation_monotone_map_permutation D δ (t i / t 2) (t j / t 2))
  have s1 := fun i j => congrArg w (bilinear_form_antisymmetry_valuation_monotone_map_permutation D δ (t i / t 1) (t j / t 1))
  have h_bilinear := valuation_triple_ratio_bilinear_bound D w δ hap h2 (kernel_nonzero_3 1) (kernel_nonzero_3 2) (kernel_nonzero_3 3)
  have bilinear_bound := valuation_triple_ratio_bilinear_bound D w δ hap h2 (kernel_nonzero_3 2) (kernel_nonzero_3 1) (kernel_nonzero_3 3)
  simp only [Valuation.map_neg] at s s2 s1
  rcases habc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · (try simp only [max_le_iff]); (repeat' apply And.intro)
    all_goals simp only [le_max_iff, le_refl, true_or, or_true]
  · rw [s 1 2]
    (try simp only [max_le_iff]); (repeat' apply And.intro)
    all_goals simp only [le_max_iff, le_refl, true_or, or_true]
  · rw [h_linear_comb_lt]
    refine max_le (h_bilinear.trans ?_) ?_
    all_goals
      (try simp only [max_le_iff]); (repeat' apply And.intro)
      all_goals simp only [le_max_iff, le_refl, true_or, or_true]
  · rw [s2 1 3, h_linear_comb_lt]
    refine max_le (h_bilinear.trans ?_) ?_
    all_goals
      (try simp only [max_le_iff]); (repeat' apply And.intro)
      all_goals simp only [le_max_iff, le_refl, true_or, or_true]
  · rw [s 1 2] at bilinear_bound
    rw [symmetry_instance_2] at bilinear_bound
    rw [symmetry_instance_2, h_lt_p]
    refine max_le (bilinear_bound.trans ?_) ?_
    all_goals
      (try simp only [max_le_iff]); (repeat' apply And.intro)
      all_goals simp only [le_max_iff, le_refl, true_or, or_true]
  · rw [s 1 2] at bilinear_bound
    rw [symmetry_instance_2] at bilinear_bound
    rw [s1 2 3, symmetry_instance_2, h_lt_p]
    refine max_le (bilinear_bound.trans ?_) ?_
    all_goals
      (try simp only [max_le_iff]); (repeat' apply And.intro)
      all_goals simp only [le_max_iff, le_refl, true_or, or_true]

theorem min_valuation_perm_invariant_valuation_monotone_map_permutation {F : Type} [Field F] (w : Valuation F Γ) (t : Fin 4 → F)
    (π : Equiv.Perm (Fin 4)) : norm_sup w (t ∘ π) = norm_sup w t := by
  unfold norm_sup
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (t i)) (Finset.mem_univ (π i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((t ∘ π) i)) (Finset.mem_univ (π.symm i))
    simpa using this

theorem pp_perm_compose_eq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (t : Fin 4 → F) (π : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pp D w (t ∘ π) i j = pp D w t (π i) (π j) := by
  unfold pp
  rw [min_valuation_perm_invariant_valuation_monotone_map_permutation]
  rfl

theorem perm_invariant_valuation_monotone_map_permutation_2_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (t : Fin 4 → F) (π : Equiv.Perm (Fin 4)) :
    bounded_height_framework.valuation_dichotomy_main.pair_sup D w (t ∘ π) = bounded_height_framework.valuation_dichotomy_main.pair_sup D w t := by
  unfold bounded_height_framework.valuation_dichotomy_main.pair_sup
  simp only [pp_perm_compose_eq]
  apply le_antisymm
  · exact Finset.sup_le fun c _ => Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w t c.1 c.2)
      (Finset.mem_univ (π c.1, π c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w t (π c.1) (π c.2))
      (Finset.mem_univ (π.symm c.1, π.symm c.2))
    simpa using this

theorem pp_symmetry_valuation_monotone_map_permutation_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (t : Fin 4 → F) {i j : Fin 4} (hi : t i ≠ 0) (hj : t j ≠ 0) :
    pp D w t i j = pp D w t j i := by
  unfold pp
  rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_mul,
    Valuation.map_mul, Valuation.map_pow, valuation_quotient_symmetry D w hj hi, mul_comm (w (t i))]

theorem partial_swap_invariant {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (t : Fin 4 → F) (hs : ∑ i, t i = 0) (kernel_nonzero_3 : ∀ i, t i ≠ 0)
    (π : Equiv.Perm (Fin 4)) (h0 : π 0 = 0) (h1 : π 1 = 1)
    (h23 : (π 2 = 2 ∧ π 3 = 3) ∨ (π 2 = 3 ∧ π 3 = 2)) : witt_congruence_pair D w t → witt_congruence_pair D w (t ∘ π) := by
  rintro ⟨hn, hb1, h_growth_bound_5⟩
  have hnn : cross_pair_norm D w (t ∘ π) = cross_pair_norm D w t := by
    unfold cross_pair_norm
    rw [pp_perm_compose_eq, pp_perm_compose_eq, h0, h1]
    rcases h23 with ⟨e2, ratio_bilinear_derivation_difference⟩ | ⟨e2, ratio_bilinear_derivation_difference⟩
    · rw [e2, ratio_bilinear_derivation_difference]
    · rw [e2, ratio_bilinear_derivation_difference, pp_symmetry_valuation_monotone_map_permutation_2 D w t (kernel_nonzero_3 3) (kernel_nonzero_3 2)]
  refine ⟨?_, ?_, ?_⟩
  · rw [hnn, perm_invariant_valuation_monotone_map_permutation_2_2]; exact hn
  · simp only [Function.comp_apply, h0, h1]; exact hb1
  · simp only [Function.comp_apply, h0, h1]
    rcases h23 with ⟨_, ratio_bilinear_derivation_difference⟩ | ⟨_, ratio_bilinear_derivation_difference⟩
    · rw [ratio_bilinear_derivation_difference]; exact h_growth_bound_5
    · rw [ratio_bilinear_derivation_difference]
      rw [Fin.sum_univ_four] at hs
      have e : t 2 = -((t 0 + t 1) + t 3) := by linear_combination hs
      rw [e, Valuation.map_neg, Valuation.map_add_eq_of_lt_right w h_growth_bound_5]
      exact h_growth_bound_5

theorem valuation_sum_ratio_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (t : Fin 4 → F) (hs : ∑ i, t i = 0) (kernel_nonzero_3 : ∀ i, t i ≠ 0)
    (h0 : w (t 0) = norm_sup w t) (box_extension_bound : ¬ witt_congruence_pair D w t) (h_z_eq_neg_sum : cross_pair_norm D w t < bounded_height_framework.valuation_dichotomy_main.pair_sup D w t) :
    min_pair_ratio w t ≤ w (t 0 + t 1) / norm_sup w t ∧ min_pair_ratio w t ≠ 0 := by
  have pos : ∀ i, 0 < w (t i) := fun i => (Valuation.pos_iff w).2 (kernel_nonzero_3 i)
  have hn : 0 < norm_sup w t := h0 ▸ pos 0
  have le : ∀ i, w (t i) ≤ norm_sup w t := fun i =>
    Finset.le_sup (f := fun i => w (t i)) (Finset.mem_univ i)
  unfold min_pair_ratio
  refine ⟨?_, div_ne_zero ?_ hn.ne'⟩
  · apply div_le_div_of_nonneg_right _ zero_le
    have hc : w (t 1) ≤ w (t 0 + t 1) ∨ w (t 3) ≤ w (t 0 + t 1) := by
      by_contra hc
      simp only [not_or, not_le] at hc
      exact box_extension_bound ⟨h_z_eq_neg_sum, hc.1, hc.2⟩
    rcases hc with hc | hc
    · refine (min_le_left _ _).trans ((max_le (le 0) (le 1)).trans ?_)
      rw [← h0]
      have e : t 0 = (t 0 + t 1) - t 1 := by ring
      rw [e]
      exact (Valuation.map_sub w _ _).trans (max_le le_rfl hc) |>.trans_eq (by rw [← e])
    · refine (min_le_right _ _).trans (max_le ?_ hc)
      rw [Fin.sum_univ_four] at hs
      have e : t 2 = -((t 0 + t 1) + t 3) := by linear_combination hs
      rw [e, Valuation.map_neg]
      exact (Valuation.map_add w _ _).trans (max_le le_rfl hc)
  · exact (lt_min (lt_max_of_lt_left (pos 0)) (lt_max_of_lt_left (pos 2))).ne'

theorem product_ratio_power_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (t : Fin 4 → F) (X : F) (hs : ∑ i, t i = 0)
    (kernel_nonzero_3 : ∀ i, t i ≠ 0) (h0 : w (t 0) = norm_sup w t) (box_extension_bound : ¬ witt_congruence_pair D w t)
    (h_z_eq_neg_sum : cross_pair_norm D w t < bounded_height_framework.valuation_dichotomy_main.pair_sup D w t)
    (hX : w X ≤ w 2 * max (w (delta_symbol_half D δ (t 1 / t 3) (t 2 / t 3)))
      (max (max (w (derivative_ratio_valuation_dichotomy_main D (t 1 / t 2))) (w (derivative_ratio_valuation_dichotomy_main D (t 1 / t 3)))) (w (derivative_ratio_valuation_dichotomy_main D (t 2 / t 3)))) ^ 2) :
    w ((∏ i, t i) ^ 2 * (X / t 0) ^ 7 / t 0) ^ 7 ≤ w 2 ^ 49 * bounded_height_framework.valuation_dichotomy_main.key_bound D w δ t := by
  have hT : t 0 ≠ 0 := kernel_nonzero_3 0
  have hn : 0 < w (t 0) := (Valuation.pos_iff w).2 hT
  have le : ∀ i, w (t i) ≤ w (t 0) := fun i =>
    (Finset.le_sup (f := fun i => w (t i)) (Finset.mem_univ i)).trans_eq h0.symm
  have gen : ∀ f : F, w X ≤ w 2 * w f ^ 2 →
      w ((∏ i, t i) ^ 2 * (f ^ 2 / t 0) ^ 7 / t 0) ^ 7 ≤ bounded_height_framework.valuation_dichotomy_main.key_bound D w δ t →
      w ((∏ i, t i) ^ 2 * (X / t 0) ^ 7 / t 0) ^ 7 ≤ w 2 ^ 49 * bounded_height_framework.valuation_dichotomy_main.key_bound D w δ t := by
    intro f hf hz
    have e : w ((∏ i, t i) ^ 2 * (X / t 0) ^ 7 / t 0) ≤
        w (2 ^ 7 * ((∏ i, t i) ^ 2 * (f ^ 2 / t 0) ^ 7 / t 0)) := by
      rw [show (2 : F) ^ 7 * ((∏ i, t i) ^ 2 * (f ^ 2 / t 0) ^ 7 / t 0) =
        (∏ i, t i) ^ 2 * (2 * f ^ 2 / t 0) ^ 7 / t 0 by ring]
      simp only [map_mul, map_div₀, map_pow]
      gcongr
    calc _ ≤ w (2 ^ 7 * ((∏ i, t i) ^ 2 * (f ^ 2 / t 0) ^ 7 / t 0)) ^ 7 :=
          pow_le_pow_left₀ zero_le e 7
      _ = w 2 ^ 49 * w ((∏ i, t i) ^ 2 * (f ^ 2 / t 0) ^ 7 / t 0) ^ 7 := by
          rw [map_mul, map_pow, mul_pow, ← pow_mul]
      _ ≤ _ := mul_le_mul' le_rfl hz
  obtain ⟨eval2_homogeneous_scaling_compatible_embedding_lifting, h_sc_ne_zero⟩ := valuation_sum_ratio_bound D w t hs kernel_nonzero_3 h0 box_extension_bound h_z_eq_neg_sum
  have h_coeff_pow_pos : 0 < min_pair_ratio w t ^ 5 := pow_pos (zero_lt_iff.2 h_sc_ne_zero) 5
  have quotient_eval_jacobian_determinant : (bounded_height_framework.valuation_dichotomy_main.pair_sup D w t * cross_pair_norm D w t) ^ 7 ≤ bounded_height_framework.valuation_dichotomy_main.key_bound D w δ t := by
    unfold bounded_height_framework.valuation_dichotomy_main.key_bound; exact le_max_of_le_left (le_max_left _ _)
  have quadratic_form_lattice_bounds : ((w (t 0 + t 1) / norm_sup w t) ^ 7 * bounded_height_framework.valuation_dichotomy_main.pair_sup D w t ^ 2 / min_pair_ratio w t ^ 5) ^ 7 ≤
      bounded_height_framework.valuation_dichotomy_main.key_bound D w δ t := by
    unfold bounded_height_framework.valuation_dichotomy_main.key_bound; exact le_max_of_le_left (le_max_right _ _)
  have coefficient_exponential_growth_bounds : bounded_height_framework.valuation_dichotomy_main.case_bound D w δ t ^ 14 ≤ bounded_height_framework.valuation_dichotomy_main.key_bound D w δ t := by
    unfold bounded_height_framework.valuation_dichotomy_main.key_bound; exact le_max_of_le_right (le_max_right _ _)
  have A2 : bounded_height_framework.valuation_dichotomy_main.pair_sup D w t ^ 2 * min_pair_ratio w t ^ 2 ≤
      (w (t 0 + t 1) / norm_sup w t) ^ 7 * bounded_height_framework.valuation_dichotomy_main.pair_sup D w t ^ 2 / min_pair_ratio w t ^ 5 := by
    rw [le_div_iff₀ h_coeff_pow_pos]
    calc bounded_height_framework.valuation_dichotomy_main.pair_sup D w t ^ 2 * min_pair_ratio w t ^ 2 * min_pair_ratio w t ^ 5
        = bounded_height_framework.valuation_dichotomy_main.pair_sup D w t ^ 2 * min_pair_ratio w t ^ 7 := by rw [mul_assoc, ← pow_add]
      _ ≤ bounded_height_framework.valuation_dichotomy_main.pair_sup D w t ^ 2 * (w (t 0 + t 1) / norm_sup w t) ^ 7 :=
          mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le eval2_homogeneous_scaling_compatible_embedding_lifting 7)
      _ = _ := mul_comm _ _
  have h_weight_identity : ∀ i j, pp D w t i j = w (t i * t j * derivative_ratio_valuation_dichotomy_main D (t i / t j) ^ 7 / t 0 ^ 2) := by
    intro i j
    unfold pp
    rw [← h0, map_div₀, map_pow]
  have hpp : ∀ i j, w (t i * t j * derivative_ratio_valuation_dichotomy_main D (t i / t j) ^ 7 / t 0 ^ 2) ≤ bounded_height_framework.valuation_dichotomy_main.pair_sup D w t := by
    intro i j
    rw [← h_weight_identity]
    unfold bounded_height_framework.valuation_dichotomy_main.pair_sup
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w t c.1 c.2) (Finset.mem_univ (i, j))
  have h_ratio_bound_4 : ∀ i, i = 2 ∨ i = 3 → w (t i) / w (t 0) ≤ min_pair_ratio w t := by
    intro i hi
    unfold min_pair_ratio
    rw [← h0]
    refine div_le_div_of_nonneg_right (le_min ((le i).trans (le_max_left _ _)) ?_) zero_le
    rcases hi with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have cross : ∀ i j k, i ≠ 0 → (k = 2 ∨ k = 3) →
      (∏ i, t i) ^ 2 * (derivative_ratio_valuation_dichotomy_main D (t i / t j) ^ 2 / t 0) ^ 7 / t 0 =
        (t i * t j * derivative_ratio_valuation_dichotomy_main D (t i / t j) ^ 7 / t 0 ^ 2) ^ 2 * (t k / t 0) ^ 2 →
      w ((∏ i, t i) ^ 2 * (derivative_ratio_valuation_dichotomy_main D (t i / t j) ^ 2 / t 0) ^ 7 / t 0) ^ 7 ≤
        bounded_height_framework.valuation_dichotomy_main.key_bound D w δ t := by
    intro i j k _ hk e
    refine le_trans ?_ quadratic_form_lattice_bounds
    apply pow_le_pow_left₀ zero_le _ 7
    rw [e, map_mul, map_pow, map_pow, map_div₀ w (t k)]
    exact (mul_le_mul' (pow_le_pow_left₀ zero_le (hpp i j) 2)
      (pow_le_pow_left₀ zero_le (h_ratio_bound_4 k hk) 2)).trans A2
  rcases max_choice (w (delta_symbol_half D δ (t 1 / t 3) (t 2 / t 3)))
    (max (max (w (derivative_ratio_valuation_dichotomy_main D (t 1 / t 2))) (w (derivative_ratio_valuation_dichotomy_main D (t 1 / t 3)))) (w (derivative_ratio_valuation_dichotomy_main D (t 2 / t 3))))
    with hm | hm <;> rw [hm] at hX
  · refine gen _ hX (le_trans (le_of_eq ?_) coefficient_exponential_growth_bounds)
    unfold bounded_height_framework.valuation_dichotomy_main.case_bound at ⊢
    simp only [box_extension_bound, h0, ↓reduceIte]
    unfold product_weight
    rw [← h0, show (∏ i, t i) ^ 2 * (delta_symbol_half D δ (t 1 / t 3) (t 2 / t 3) ^ 2 / t 0) ^ 7 / t 0 =
      ((∏ i, t i) * delta_symbol_half D δ (t 1 / t 3) (t 2 / t 3) ^ 7 / t 0 ^ 4) ^ 2 by field_simp]
    simp only [map_pow, map_div₀, map_mul, ← pow_mul, Nat.reduceMul]
  rcases max_choice (max (w (derivative_ratio_valuation_dichotomy_main D (t 1 / t 2))) (w (derivative_ratio_valuation_dichotomy_main D (t 1 / t 3)))) (w (derivative_ratio_valuation_dichotomy_main D (t 2 / t 3)))
    with exponential_inverse_for_level_two | exponential_inverse_for_level_two <;> rw [exponential_inverse_for_level_two] at hX
  · rcases max_choice (w (derivative_ratio_valuation_dichotomy_main D (t 1 / t 2))) (w (derivative_ratio_valuation_dichotomy_main D (t 1 / t 3))) with m_ge_three | m_ge_three <;>
      rw [m_ge_three] at hX
    · refine gen _ hX (cross 1 2 3 (by decide) (Or.inr rfl) ?_)
      rw [Fin.prod_univ_four]; field_simp
    · refine gen _ hX (cross 1 3 2 (by decide) (Or.inl rfl) ?_)
      rw [Fin.prod_univ_four]; field_simp
  · refine gen _ hX (le_trans ?_ quotient_eval_jacobian_determinant)
    apply pow_le_pow_left₀ zero_le _ 7
    rw [show (∏ i, t i) ^ 2 * (derivative_ratio_valuation_dichotomy_main D (t 2 / t 3) ^ 2 / t 0) ^ 7 / t 0 =
      (t 2 * t 3 * derivative_ratio_valuation_dichotomy_main D (t 2 / t 3) ^ 7 / t 0 ^ 2) ^ 2 * (t 1 / t 0) ^ 2 by
        rw [Fin.prod_univ_four]; field_simp]
    rw [map_mul, map_pow, map_pow, map_div₀ w (t 1)]
    have h1 : (w (t 1) / w (t 0)) ^ 2 ≤ 1 := pow_le_one₀ zero_le ((div_le_one₀ hn).2 (le 1))
    have hnn : w (t 2 * t 3 * derivative_ratio_valuation_dichotomy_main D (t 2 / t 3) ^ 7 / t 0 ^ 2) ≤ cross_pair_norm D w t := by
      rw [← h_weight_identity]
      unfold cross_pair_norm
      exact le_max_right _ _
    calc _ ≤ w (t 2 * t 3 * derivative_ratio_valuation_dichotomy_main D (t 2 / t 3) ^ 7 / t 0 ^ 2) ^ 2 * 1 := mul_le_mul' le_rfl h1
      _ = w (t 2 * t 3 * derivative_ratio_valuation_dichotomy_main D (t 2 / t 3) ^ 7 / t 0 ^ 2) *
          w (t 2 * t 3 * derivative_ratio_valuation_dichotomy_main D (t 2 / t 3) ^ 7 / t 0 ^ 2) := by rw [mul_one, sq]
      _ ≤ _ := mul_le_mul' (hpp 2 3) hnn

theorem main_valuation_difference_bound (hA : polynomial_data_structure) (hS : nonzero_symmetric_valuation) (hN : permutation_existence_and_bound) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, alg_indep_data_algebraic_independence_bounding S t) (zero_character_bounded_denominator : q_add_mul_structure S.base_valuation S.δ0 q0) (hq : ∀ d, q_add_mul_structure (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : (∀ i, ¬ witt_congruence_pair D (S.w d) (good_tuple_drop i (u ∘ σ)))) (h2 : (S.w d) ((u ∘ σ) 0) = norm_sup (S.w d) (u ∘ σ))
    (h_coeff_eq_9 : (∀ i, ¬ witt_congruence_pair D S.base_valuation (good_tuple_drop i (u ∘ σ)))) (h2' : S.base_valuation ((u ∘ σ) 0) = norm_sup S.base_valuation (u ∘ σ))
    (hz : exists_small_pair D S.base_valuation u) :
    valuation_lt_r S.base_valuation u ((specific_cross_term D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) - (specific_cross_term D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0)) ≤ S.base_valuation 2 ^ 49 * total_rank_sum D S.base_valuation S.δ0 u := by
  have h_9 : (2 : F) ≠ 0 := by
    have e : (algebraMap K F) 2 = 2 := map_ofNat _ 2
    rw [← e]
    exact (map_ne_zero (algebraMap K F)).2 two_ne_zero
  have hap := S.alpha_idempotent_on_projection
  unfold bounded_height_framework.valuation_dichotomy_main.total_rank_sum
  rw [dite_cond_eq_true (eq_true hz)]
  obtain ⟨t, ht⟩ : ∃ t, t = good_tuple_drop hz.choose u := ⟨_, rfl⟩
  have hspec : cross_pair_norm D S.base_valuation t < bounded_height_framework.valuation_dichotomy_main.pair_sup D S.base_valuation u := ht ▸ hz.choose_spec
  rw [← ht]
  set τ := Equiv.swap (1 : Fin 4) hz.choose.succ with hτ
  have htu : t = u ∘ τ := ht
  have g_nonzero_tau : τ 0 = 0 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero hz.choose).symm
  have height_of_finite_family_nonneg : t 0 = u 0 := by rw [htu, Function.comp_apply, g_nonzero_tau]
  have H_product_rule : ∏ i, t i = ∏ i, u i := by rw [htu]; exact Equiv.prod_comp τ u
  have hsum : ∑ i, t i = 0 := by
    rw [htu]
    exact (Equiv.sum_comp τ u).trans hu.eq
  have htne : ∀ j, t j ≠ 0 := fun j => by rw [htu]; exact hu.ne _
  have h0t : S.base_valuation (t 0) = norm_sup S.base_valuation t := by
    rw [htu, min_valuation_perm_invariant_valuation_monotone_map_permutation, Function.comp_apply, g_nonzero_tau]
    simpa [hσ, min_valuation_perm_invariant_valuation_monotone_map_permutation] using h2'
  have h_z_eq_neg_sum : cross_pair_norm D S.base_valuation t < bounded_height_framework.valuation_dichotomy_main.pair_sup D S.base_valuation t := by
    rw [htu, perm_invariant_valuation_monotone_map_permutation_2_2]
    rw [htu] at hspec
    exact hspec
  set ρ := σ.trans τ with hρ
  have boolean_component_weight : u ∘ σ = t ∘ ρ := by
    funext k
    simp [htu, hρ, hτ, Equiv.swap_apply_self]
  have h_delta_bound_4 : ρ 0 = 0 := by simp [hρ, hσ, g_nonzero_tau]
  have hinj : ∀ a b : Fin 4, a ≠ b → ρ a ≠ ρ b := fun a b h e => h (ρ.injective e)
  have hcases := fin4_three_distinct_nonzero_permutations (ρ 1) (ρ 2) (ρ 3)
    (fun e => absurd (h_delta_bound_4.trans e.symm) (hinj 0 1 (by decide)))
    (fun e => absurd (h_delta_bound_4.trans e.symm) (hinj 0 2 (by decide)))
    (fun e => absurd (h_delta_bound_4.trans e.symm) (hinj 0 3 (by decide)))
    (hinj 1 2 (by decide)) (hinj 1 3 (by decide)) (hinj 2 3 (by decide))
  have box_extension_bound : ¬ witt_congruence_pair D S.base_valuation t := by
    intro hN
    have key : ∀ j : Fin 3, (ρ (Equiv.swap 1 j.succ 1) = 1) →
        ((ρ (Equiv.swap 1 j.succ 2) = 2 ∧ ρ (Equiv.swap 1 j.succ 3) = 3) ∨
          (ρ (Equiv.swap 1 j.succ 2) = 3 ∧ ρ (Equiv.swap 1 j.succ 3) = 2)) → False := by
      intro j e1 h_log_sum_two_three
      apply h_coeff_eq_9 j
      have e : good_tuple_drop j (u ∘ σ) = t ∘ ((Equiv.swap 1 j.succ).trans ρ) := by
        rw [boolean_component_weight]; rfl
      rw [e]
      refine partial_swap_invariant D S.base_valuation t hsum htne _ ?_ e1 h_log_sum_two_three hN
      show ρ (Equiv.swap 1 j.succ 0) = 0
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero j).symm, h_delta_bound_4]
    rcases hcases with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
    · exact key 0 (by simpa using a) (Or.inl ⟨by simpa using b, by simpa using c⟩)
    · exact key 1 (by simpa [Equiv.swap_apply_left] using b)
        (Or.inl ⟨by simpa [Equiv.swap_apply_right] using a,
          by simpa [Equiv.swap_apply_of_ne_of_ne] using c⟩)
    · exact key 0 (by simpa using a) (Or.inr ⟨by simpa using b, by simpa using c⟩)
    · exact key 1 (by simpa [Equiv.swap_apply_left] using b)
        (Or.inr ⟨by simpa [Equiv.swap_apply_right] using a,
          by simpa [Equiv.swap_apply_of_ne_of_ne] using c⟩)
    · exact key 2 (by simpa [Equiv.swap_apply_left] using c)
        (Or.inr ⟨by simpa [Equiv.swap_apply_of_ne_of_ne] using b,
          by simpa [Equiv.swap_apply_right] using a⟩)
    · exact key 2 (by simpa [Equiv.swap_apply_left] using c)
        (Or.inl ⟨by simpa [Equiv.swap_apply_of_ne_of_ne] using b,
          by simpa [Equiv.swap_apply_right] using a⟩)
  have hsize := valuation_permuted_bilinear_bound D S.base_valuation S.δ0 hap h_9 t htne (ρ 1) (ρ 2) (ρ 3) hcases
  have hg : -(u ∘ σ) 1 / (u ∘ σ) 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 (hu.ne _)) (hu.ne _)
  have hh' : -(u ∘ σ) 2 / (u ∘ σ) 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 (hu.ne _)) (hu.ne _)
  have hU := hA.2.2.2 K F D u hu S q0 q hB zero_character_bounded_denominator hq d _ _ hg hh'
  have hX : S.base_valuation (specific_cross_term D S.δ0 q0 (u ∘ σ) - specific_cross_term D (S.δ d) (q d) (u ∘ σ)) ≤ S.base_valuation 2 *
      max (S.base_valuation (delta_symbol_half D S.δ0 (t 1 / t 3) (t 2 / t 3))) (max (max (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (t 1 / t 2)))
        (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (t 1 / t 3)))) (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (t 2 / t 3)))) ^ 2 := by
    unfold specific_cross_term
    rw [Valuation.map_sub_swap]
    refine hU.trans ?_
    rw [boolean_component_weight]
    gcongr
    exact hsize
  have hs := product_ratio_power_valuation_bound D S.base_valuation S.δ0 t _ hsum htne h0t box_extension_bound h_z_eq_neg_sum hX
  rw [H_product_rule, height_of_finite_family_nonneg] at hs
  have e : (u ∘ σ) 0 = u 0 := by simp [hσ]
  unfold valuation_lt_r
  rw [e, ← sub_div]
  exact hs

theorem min_valuation_perm_invariant_fin4 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (τ : Perm (Fin 4)) : norm_sup w (a ∘ τ) = norm_sup w a := by
  unfold norm_sup
  apply le_antisymm
  · exact Finset.sup_le fun i _ =>
      Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ (τ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((a ∘ τ) i)) (Finset.mem_univ (τ.symm i))
    simpa using this

theorem log_deriv_quotient_antisym {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    derivative_ratio_valuation_dichotomy_main D (b / a) = -derivative_ratio_valuation_dichotomy_main D (a / b) := by
  have hx : a / b ≠ 0 := div_ne_zero ha hb
  have hy : b / a ≠ 0 := div_ne_zero hb ha
  have hxy : a / b * (b / a) = 1 := by field_simp
  have h := D.leibniz (a / b) (b / a)
  rw [hxy, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
  unfold derivative_ratio_valuation_dichotomy_main
  generalize a / b = x at *
  generalize b / a = y at *
  calc D y / y = x * D y := by rw [div_eq_iff hy]; linear_combination (-D y) * hxy
    _ = -(y * D x) := by linear_combination -h
    _ = -(D x / x) := by rw [neg_inj, eq_div_iff hx]; linear_combination (D x) * hxy

theorem pp_symmetry_valuation_monotone_map_permutation_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (i j : Fin 4) : pp D w a i j = pp D w a j i := by
  unfold pp
  rw [log_deriv_quotient_antisym D (a i) (a j) (ha i) (ha j), Odd.neg_pow (by decide), mul_neg,
    Valuation.map_neg, mul_comm (a j) (a i)]

theorem pp_perm_composition {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (τ : Perm (Fin 4))
    (i j : Fin 4) : pp D w (a ∘ τ) i j = pp D w a (τ i) (τ j) := by
  simp only [pp, Function.comp_apply, min_valuation_perm_invariant_fin4]

theorem perm_invariant_valuation_monotone_map_permutation_3_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (τ : Perm (Fin 4)) :
    bounded_height_framework.valuation_dichotomy_main.pair_sup D w (a ∘ τ) = bounded_height_framework.valuation_dichotomy_main.pair_sup D w a := by
  unfold bounded_height_framework.valuation_dichotomy_main.pair_sup
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [pp_perm_composition]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w a c.1 c.2)
      (Finset.mem_univ (τ c.1, τ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (a ∘ τ) c.1 c.2)
      (Finset.mem_univ (τ.symm c.1, τ.symm c.2))
    simpa [pp_perm_composition] using this

theorem swap_vector_case_analysis :
    ∀ a b c : Fin 4, a ≠ 0 → b ≠ 0 → c ≠ 0 → a ≠ b → a ≠ c → b ≠ c →
    ∀ i : Fin 3,
      ((![0, a, b, c] (swap 1 i.succ 0) = swap 1 (0 : Fin 3).succ 0 ∧
        ![0, a, b, c] (swap 1 i.succ 1) = swap 1 (0 : Fin 3).succ 1) ∧
      ((![0, a, b, c] (swap 1 i.succ 2) = swap 1 (0 : Fin 3).succ 2 ∧
        ![0, a, b, c] (swap 1 i.succ 3) = swap 1 (0 : Fin 3).succ 3) ∨
       (![0, a, b, c] (swap 1 i.succ 2) = swap 1 (0 : Fin 3).succ 3 ∧
        ![0, a, b, c] (swap 1 i.succ 3) = swap 1 (0 : Fin 3).succ 2))) ∨
      ((![0, a, b, c] (swap 1 i.succ 0) = swap 1 (1 : Fin 3).succ 0 ∧
        ![0, a, b, c] (swap 1 i.succ 1) = swap 1 (1 : Fin 3).succ 1) ∧
      ((![0, a, b, c] (swap 1 i.succ 2) = swap 1 (1 : Fin 3).succ 2 ∧
        ![0, a, b, c] (swap 1 i.succ 3) = swap 1 (1 : Fin 3).succ 3) ∨
       (![0, a, b, c] (swap 1 i.succ 2) = swap 1 (1 : Fin 3).succ 3 ∧
        ![0, a, b, c] (swap 1 i.succ 3) = swap 1 (1 : Fin 3).succ 2))) ∨
      ((![0, a, b, c] (swap 1 i.succ 0) = swap 1 (2 : Fin 3).succ 0 ∧
        ![0, a, b, c] (swap 1 i.succ 1) = swap 1 (2 : Fin 3).succ 1) ∧
      ((![0, a, b, c] (swap 1 i.succ 2) = swap 1 (2 : Fin 3).succ 2 ∧
        ![0, a, b, c] (swap 1 i.succ 3) = swap 1 (2 : Fin 3).succ 3) ∨
       (![0, a, b, c] (swap 1 i.succ 2) = swap 1 (2 : Fin 3).succ 3 ∧
        ![0, a, b, c] (swap 1 i.succ 3) = swap 1 (2 : Fin 3).succ 2))) := by
  decide

theorem nondegenerate_preserved_under_perm {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu0 : ∀ i, u i ≠ 0)
    (σ : Perm (Fin 4)) (hσ : σ 0 = 0) (hz : ¬ exists_small_pair D w u) : ¬ exists_small_pair D w (u ∘ σ) := by
  rintro ⟨i, hi⟩
  apply hz
  have h_sigma_lower_bound_2 : ∀ k, σ k = ![0, σ 1, σ 2, σ 3] k := by
    intro k; fin_cases k <;> simp [hσ]
  have kernel_nonzero_3 : ∀ k, k ≠ 0 → σ k ≠ 0 := fun k hk h => hk (σ.injective (h.trans hσ.symm))
  have hdi : ∀ k l : Fin 4, k ≠ l → σ k ≠ σ l := fun k l exists_compatible_beta h => exists_compatible_beta (σ.injective h)
  rw [perm_invariant_valuation_monotone_map_permutation_3_3] at hi
  have key := swap_vector_case_analysis (σ 1) (σ 2) (σ 3) (kernel_nonzero_3 1 (by decide)) (kernel_nonzero_3 2 (by decide))
    (kernel_nonzero_3 3 (by decide)) (hdi 1 2 (by decide)) (hdi 1 3 (by decide)) (hdi 2 3 (by decide)) i
  simp only [← h_sigma_lower_bound_2] at key
  rcases key with ⟨⟨e0, e1⟩, he⟩ | ⟨⟨e0, e1⟩, he⟩ | ⟨⟨e0, e1⟩, he⟩ <;>
  [refine ⟨0, lt_of_eq_of_lt ?_ hi⟩; refine ⟨1, lt_of_eq_of_lt ?_ hi⟩;
    refine ⟨2, lt_of_eq_of_lt ?_ hi⟩] <;>
  · simp only [bounded_height_framework.valuation_dichotomy_main.cross_pair_norm, good_tuple_drop]
    rw [pp_perm_composition D w (u ∘ σ), pp_perm_composition D w (u ∘ σ),
      pp_perm_composition D w u σ, pp_perm_composition D w u σ, pp_perm_composition D w u,
      pp_perm_composition D w u]
    rw [e0, e1]
    rcases he with ⟨e2, ratio_bilinear_derivation_difference⟩ | ⟨e2, ratio_bilinear_derivation_difference⟩
    · rw [e2, ratio_bilinear_derivation_difference]
    · rw [e2, ratio_bilinear_derivation_difference]
      congr 1
      exact pp_symmetry_valuation_monotone_map_permutation_3 D w u hu0 _ _

theorem size_neg_argument_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hδ : approximation_sequence 2 w δ) (a b : F)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    size D w δ (-a) (-b) ≤ max (w (delta_symbol_half D δ a b)) (max (w (derivative_ratio_valuation_dichotomy_main D a)) (w (derivative_ratio_valuation_dichotomy_main D b))) := by
  have hom : ∀ x : F, derivative_ratio_valuation_dichotomy_main D (-x) = derivative_ratio_valuation_dichotomy_main D x := fun x => by simp [derivative_ratio_valuation_dichotomy_main, neg_div_neg_eq]
  have h0 : δ 0 = 0 := by
    have := hδ.mul 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at this
    exact (Valuation.zero_iff w).1 (le_antisymm this zero_le)
  have he : ∀ x : F, x ≠ 0 → w ((δ (-x) + δ x) / x) ≤ w 2 := fun x hx => by
    have := hδ.add x (-x)
    rw [add_neg_cancel, h0, Valuation.map_neg, max_self] at this
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hx))]
    have e : δ (-x) + δ x = -(0 - δ x - δ (-x)) := by ring
    rwa [e, Valuation.map_neg]
  unfold size
  rw [hom, hom]
  refine max_le ?_ (le_max_right _ _)
  by_cases h2 : (2 : F) = 0
  · simp [delta_symbol_half, h2]
  have key : delta_symbol_half D δ (-a) (-b) = delta_symbol_half D δ a b +
      ((δ (-b) + δ b) / b * derivative_ratio_valuation_dichotomy_main D a - (δ (-a) + δ a) / a * derivative_ratio_valuation_dichotomy_main D b) / 2 := by
    simp only [delta_symbol_half, symbol, derivative_ratio_valuation_dichotomy_main, map_neg]
    field_simp
    ring
  rw [key]
  refine (Valuation.map_add w _ _).trans (max_le_max le_rfl ?_)
  have exists_lift_with_decomposition : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 h2
  rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 exists_lift_with_decomposition)]
  refine (Valuation.map_sub w _ _).trans (max_le ?_ ?_)
  · rw [map_mul]
    calc _ ≤ w 2 * w (derivative_ratio_valuation_dichotomy_main D a) := by gcongr; exact he b hb
      _ ≤ _ := by rw [mul_comm]; gcongr;  exact le_max_left _ _
  · rw [map_mul]
    calc _ ≤ w 2 * w (derivative_ratio_valuation_dichotomy_main D b) := by gcongr; exact he a ha
      _ ≤ _ := by rw [mul_comm]; gcongr;  exact le_max_right _ _

theorem main_valuation_inequality_valuation_monotone_map_permutation_3 (hA : polynomial_data_structure) (hS : nonzero_symmetric_valuation) (hN : permutation_existence_and_bound) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, alg_indep_data_algebraic_independence_bounding S t) (zero_character_bounded_denominator : q_add_mul_structure S.base_valuation S.δ0 q0) (hq : ∀ d, q_add_mul_structure (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : (∀ i, ¬ witt_congruence_pair D (S.w d) (good_tuple_drop i (u ∘ σ)))) (h0 : (S.w d) ((u ∘ σ) 0) < norm_sup (S.w d) (u ∘ σ)) (h2 : (S.w d) ((u ∘ σ) 2) = norm_sup (S.w d) (u ∘ σ)) (h3 : (S.w d) ((u ∘ σ) 3) = norm_sup (S.w d) (u ∘ σ))
    (h_coeff_eq_9 : (∀ i, ¬ witt_congruence_pair D S.base_valuation (good_tuple_drop i (u ∘ σ)))) (k_nonneg : S.base_valuation ((u ∘ σ) 0) < norm_sup S.base_valuation (u ∘ σ)) (h2' : S.base_valuation ((u ∘ σ) 2) = norm_sup S.base_valuation (u ∘ σ)) (h_g3_fixed : S.base_valuation ((u ∘ σ) 3) = norm_sup S.base_valuation (u ∘ σ))
    (hz : ¬ exists_small_pair D S.base_valuation u) :
    valuation_lt_r S.base_valuation u (((u ∘ σ) 0 * specific_cross_term D S.δ0 q0 ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
      derivative_ratio_valuation_dichotomy_main D ((u ∘ σ) 1 / (u ∘ σ) 3) * weight_function_sum_of_ratios D (u ∘ σ) / (u ∘ σ) 2) -
      ((u ∘ σ) 0 * specific_cross_term D (S.δ d) (q d) ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
      derivative_ratio_valuation_dichotomy_main D ((u ∘ σ) 1 / (u ∘ σ) 3) * weight_function_sum_of_ratios D (u ∘ σ) / (u ∘ σ) 2)) ≤ S.base_valuation 2 ^ 49 * total_rank_sum D S.base_valuation S.δ0 u := by
  have h2 : S.base_valuation 2 < 1 := by simpa using S.small
  have kernel_nonzero_3 : ∀ i, u i ≠ 0 := hu.ne
  have cons_le_sum_pairs : (u ∘ σ) 0 = u 0 := by simp [hσ]
  have h_val_nonzero : S.base_valuation ((u ∘ σ) 0) = S.base_valuation (u 0) := by rw [cons_le_sum_pairs]
  have hN : norm_sup S.base_valuation (u ∘ σ) = norm_sup S.base_valuation u := min_valuation_perm_invariant_fin4 _ _ _
  rw [hN] at k_nonneg h2' h_g3_fixed
  have h_poly_coeff_nonneg : S.base_valuation (u 0) ≠ 0 := (Valuation.ne_zero_iff _).2 (kernel_nonzero_3 0)
  have valuation_bound_submodule_2 : norm_sup S.base_valuation u ≠ 0 := by rw [← h_g3_fixed]; exact (Valuation.ne_zero_iff _).2 (kernel_nonzero_3 _)
  have hAN : S.base_valuation (u 0) ≤ norm_sup S.base_valuation u := by rw [← h_val_nonzero]; exact k_nonneg.le
  have hV1 : S.base_valuation ((u ∘ σ) 1) ≤ norm_sup S.base_valuation u := by
    rw [← hN]; exact Finset.le_sup (f := fun i => S.base_valuation ((u ∘ σ) i)) (Finset.mem_univ 1)
  have hx1 : (u ∘ σ) 1 / (u ∘ σ) 3 ≠ 0 := div_ne_zero (kernel_nonzero_3 _) (kernel_nonzero_3 _)
  have hx0 : (u ∘ σ) 0 / (u ∘ σ) 3 ≠ 0 := div_ne_zero (kernel_nonzero_3 _) (kernel_nonzero_3 _)
  have c1 : ((u ∘ σ) ∘ Equiv.swap 0 2) 1 = (u ∘ σ) 1 := by
    simp [swap_apply_of_ne_of_ne]
  have c2 : ((u ∘ σ) ∘ Equiv.swap 0 2) 2 = (u ∘ σ) 0 := by simp
  have matrix_divisibility_implies_subspace_preservation : ((u ∘ σ) ∘ Equiv.swap 0 2) 3 = (u ∘ σ) 3 := by
    simp [swap_apply_of_ne_of_ne]
  have h_shifted_eval : ∀ δ qq : F → F, specific_cross_term D δ qq ((u ∘ σ) ∘ Equiv.swap 0 2) =
      submodule_x D δ qq (-((u ∘ σ) 1 / (u ∘ σ) 3)) (-((u ∘ σ) 0 / (u ∘ σ) 3)) := by
    intro δ qq
    simp only [specific_cross_term]
    rw [c1, c2, matrix_divisibility_implies_subspace_preservation, neg_div, neg_div]
  have hU := hA.2.2.2 K F D u hu S q0 q hB zero_character_bounded_denominator hq d (-((u ∘ σ) 1 / (u ∘ σ) 3))
    (-((u ∘ σ) 0 / (u ∘ σ) 3)) (neg_ne_zero.2 hx1) (neg_ne_zero.2 hx0)
  have log_height_upper_bound_height_bounds_and_monotonicity := size_neg_argument_bound D S.base_valuation S.δ0 S.alpha_idempotent_on_projection _ _ hx1 hx0
  rw [h_shifted_eval, h_shifted_eval]
  have e : ∀ X Y C : F,
      ((u ∘ σ) 0 * X / (u ∘ σ) 2 ^ 2 + C) - ((u ∘ σ) 0 * Y / (u ∘ σ) 2 ^ 2 + C)
      = (u ∘ σ) 0 * (-(Y - X)) / (u ∘ σ) 2 ^ 2 := by intros; ring
  rw [e]
  have h_matrix_eq : total_rank_sum D S.base_valuation S.δ0 u = total_rank_sum D S.base_valuation S.δ0 (u ∘ σ) :=
    ((hS K F D u hu S.base_valuation S.δ0 q0 h2 S.alpha_idempotent_on_projection zero_character_bounded_denominator).2.1 σ).symm
  have evaluation_degree_bound_weighted_homogeneity_evaluation_integral := nondegenerate_preserved_under_perm D S.base_valuation u kernel_nonzero_3 σ hσ hz
  rw [h_matrix_eq]
  unfold bounded_height_framework.valuation_dichotomy_main.total_rank_sum
  simp only [evaluation_degree_bound_weighted_homogeneity_evaluation_integral, ↓reduceDIte]
  have H_product_rule : ∏ i, u i = ∏ i, (u ∘ σ) i := (Equiv.prod_comp σ u).symm
  have hP : S.base_valuation (∏ i, u i) = S.base_valuation (u 0) * S.base_valuation ((u ∘ σ) 1) * norm_sup S.base_valuation u * norm_sup S.base_valuation u := by
    rw [H_product_rule, map_prod]
    simp only [Fin.prod_univ_four]
    rw [h_val_nonzero, h2', h_g3_fixed]
  have hjk : product_weight D S.base_valuation S.δ0 ((u ∘ σ) ∘ Equiv.swap 0 2) = S.base_valuation (∏ i, u i) *
      S.base_valuation (delta_symbol_half D S.δ0 ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 0 / (u ∘ σ) 3)) ^ 7 /
      norm_sup S.base_valuation u ^ 4 := by
    unfold product_weight
    have hp2 : ∏ i, ((u ∘ σ) ∘ Equiv.swap 0 2) i = ∏ i, u i :=
      (Equiv.prod_comp _ _).trans (Equiv.prod_comp _ _)
    rw [hp2, min_valuation_perm_invariant_fin4, hN, map_mul, map_pow, c1, c2, matrix_divisibility_implies_subspace_preservation]
  have h_delta_product_bound : pp D S.base_valuation (u ∘ σ) 1 3 = S.base_valuation ((u ∘ σ) 1) * norm_sup S.base_valuation u *
      S.base_valuation (derivative_ratio_valuation_dichotomy_main D ((u ∘ σ) 1 / (u ∘ σ) 3)) ^ 7 / norm_sup S.base_valuation u ^ 2 := by
    unfold pp
    rw [map_mul, map_mul, map_pow, h_g3_fixed, hN]
  have h_kronecker_zero_2 : pp D S.base_valuation (u ∘ σ) 0 3 = S.base_valuation (u 0) * norm_sup S.base_valuation u *
      S.base_valuation (derivative_ratio_valuation_dichotomy_main D ((u ∘ σ) 0 / (u ∘ σ) 3)) ^ 7 / norm_sup S.base_valuation u ^ 2 := by
    unfold pp
    rw [map_mul, map_mul, map_pow, h_g3_fixed, hN, h_val_nonzero]
  unfold valuation_lt_r
  simp only [map_pow, map_mul, map_div₀, Valuation.map_neg]
  rw [h_val_nonzero, h2']
  set M := max (bounded_height_framework.valuation_dichotomy_main.pair_sup D S.base_valuation (u ∘ σ))
    (Finset.univ.sup fun k => product_weight D S.base_valuation S.δ0 ((u ∘ σ) ∘ Equiv.swap 0 k)) with hM
  set A := S.base_valuation (u 0) with hA'
  set N := norm_sup S.base_valuation u with hN'
  set P := S.base_valuation (∏ i, u i) with hP'
  set s := size D S.base_valuation S.δ0 (-((u ∘ σ) 1 / (u ∘ σ) 3)) (-((u ∘ σ) 0 / (u ∘ σ) 3))
    with hs'
  set eval_subst_valuation := S.base_valuation ((u ∘ σ) 1) with hV1'
  have h_pos_n : (0 : Γ) < N := zero_lt_iff.2 valuation_bound_submodule_2
  have h_div_le_one_2 : A / N ≤ 1 := (div_le_one₀ h_pos_n).2 hAN
  have eval_div_le_one : eval_subst_valuation / N ≤ 1 := (div_le_one₀ h_pos_n).2 hV1
  have hK : P * A ^ 3 * s ^ 7 / N ^ 7 ≤ M := by
    rcases le_max_iff.1 log_height_upper_bound_height_bounds_and_monotonicity with hs | hs
    · calc P * A ^ 3 * s ^ 7 / N ^ 7
          ≤ P * A ^ 3 * S.base_valuation (delta_symbol_half D S.δ0 ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 0 / (u ∘ σ) 3)) ^ 7
            / N ^ 7 := by
            gcongr; all_goals exact zero_le
        _ = (P * S.base_valuation (delta_symbol_half D S.δ0 ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 0 / (u ∘ σ) 3)) ^ 7 / N ^ 4)
            * (A / N) ^ 3 := by field_simp
        _ ≤ P * S.base_valuation (delta_symbol_half D S.δ0 ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 0 / (u ∘ σ) 3)) ^ 7 / N ^ 4 :=
            mul_le_of_le_one_right' (pow_le_one₀ zero_le h_div_le_one_2)
        _ = product_weight D S.base_valuation S.δ0 ((u ∘ σ) ∘ Equiv.swap 0 2) := hjk.symm
        _ ≤ M := le_max_of_le_right (Finset.le_sup
            (f := fun k => product_weight D S.base_valuation S.δ0 ((u ∘ σ) ∘ Equiv.swap 0 k)) (Finset.mem_univ 2))
    rcases le_max_iff.1 hs with hs | hs
    · calc P * A ^ 3 * s ^ 7 / N ^ 7
          ≤ P * A ^ 3 * S.base_valuation (derivative_ratio_valuation_dichotomy_main D ((u ∘ σ) 1 / (u ∘ σ) 3)) ^ 7 / N ^ 7 := by
            gcongr; all_goals exact zero_le
        _ = (eval_subst_valuation * N * S.base_valuation (derivative_ratio_valuation_dichotomy_main D ((u ∘ σ) 1 / (u ∘ σ) 3)) ^ 7 / N ^ 2) * (A / N) ^ 4 := by
            rw [hP]; field_simp
        _ ≤ eval_subst_valuation * N * S.base_valuation (derivative_ratio_valuation_dichotomy_main D ((u ∘ σ) 1 / (u ∘ σ) 3)) ^ 7 / N ^ 2 :=
            mul_le_of_le_one_right' (pow_le_one₀ zero_le h_div_le_one_2)
        _ = pp D S.base_valuation (u ∘ σ) 1 3 := h_delta_product_bound.symm
        _ ≤ M := le_max_of_le_left (Finset.le_sup
            (f := fun c : Fin 4 × Fin 4 => pp D S.base_valuation (u ∘ σ) c.1 c.2) (Finset.mem_univ (1, 3)))
    · calc P * A ^ 3 * s ^ 7 / N ^ 7
          ≤ P * A ^ 3 * S.base_valuation (derivative_ratio_valuation_dichotomy_main D ((u ∘ σ) 0 / (u ∘ σ) 3)) ^ 7 / N ^ 7 := by
            gcongr; all_goals exact zero_le
        _ = (A * N * S.base_valuation (derivative_ratio_valuation_dichotomy_main D ((u ∘ σ) 0 / (u ∘ σ) 3)) ^ 7 / N ^ 2) *
            ((A / N) ^ 3 * (eval_subst_valuation / N)) := by
            rw [hP]; field_simp
        _ ≤ A * N * S.base_valuation (derivative_ratio_valuation_dichotomy_main D ((u ∘ σ) 0 / (u ∘ σ) 3)) ^ 7 / N ^ 2 :=
            mul_le_of_le_one_right' (mul_le_one' (pow_le_one₀ zero_le h_div_le_one_2) eval_div_le_one)
        _ = pp D S.base_valuation (u ∘ σ) 0 3 := h_kronecker_zero_2.symm
        _ ≤ M := le_max_of_le_left (Finset.le_sup
            (f := fun c : Fin 4 × Fin 4 => pp D S.base_valuation (u ∘ σ) c.1 c.2) (Finset.mem_univ (0, 3)))
  calc (P ^ 2 * (A * S.base_valuation (submodule_x D (S.δ d) (q d) (-((u ∘ σ) 1 / (u ∘ σ) 3))
          (-((u ∘ σ) 0 / (u ∘ σ) 3)) - submodule_x D S.δ0 q0 (-((u ∘ σ) 1 / (u ∘ σ) 3))
          (-((u ∘ σ) 0 / (u ∘ σ) 3))) / N ^ 2) ^ 7 / A) ^ 7
      ≤ (P ^ 2 * (A * (S.base_valuation 2 * s ^ 2) / N ^ 2) ^ 7 / A) ^ 7 := by
            gcongr; all_goals exact zero_le
    _ = (S.base_valuation 2 ^ 7 * (P * A ^ 3 * s ^ 7 / N ^ 7) ^ 2) ^ 7 := by
        congr 1; field_simp
    _ ≤ (S.base_valuation 2 ^ 7 * M ^ 2) ^ 7 := by gcongr
    _ = S.base_valuation 2 ^ 49 * M ^ 14 := by rw [mul_pow, ← pow_mul, ← pow_mul]

theorem perm_invariant_valuation_monotone_map_permutation_2 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (π : Perm (Fin 4)) : norm_sup w (a ∘ π) = norm_sup w a := by
  unfold norm_sup
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ (π i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((a ∘ π) i)) (Finset.mem_univ (π.symm i))
    simpa using h

theorem pp_perm_reindex_valuation_monotone_map_permutation_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (π : Perm (Fin 4)) (i j : Fin 4) :
    bounded_height_framework.valuation_dichotomy_main.pp D w (a ∘ π) i j = bounded_height_framework.valuation_dichotomy_main.pp D w a (π i) (π j) := by
  unfold bounded_height_framework.valuation_dichotomy_main.pp
  rw [perm_invariant_valuation_monotone_map_permutation_2]
  rfl

theorem perm_invariant_v2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (π : Perm (Fin 4)) :
    bounded_height_framework.valuation_dichotomy_main.pair_sup D w (a ∘ π) = bounded_height_framework.valuation_dichotomy_main.pair_sup D w a := by
  unfold bounded_height_framework.valuation_dichotomy_main.pair_sup
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [pp_perm_reindex_valuation_monotone_map_permutation_2]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => bounded_height_framework.valuation_dichotomy_main.pp D w a c.1 c.2)
      (Finset.mem_univ (π c.1, π c.2))
  · refine Finset.sup_le fun c _ => ?_
    have e : bounded_height_framework.valuation_dichotomy_main.pp D w a c.1 c.2 =
        bounded_height_framework.valuation_dichotomy_main.pp D w (a ∘ π) (π.symm c.1) (π.symm c.2) := by
      rw [pp_perm_reindex_valuation_monotone_map_permutation_2, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [e]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => bounded_height_framework.valuation_dichotomy_main.pp D w (a ∘ π) c.1 c.2)
      (Finset.mem_univ (π.symm c.1, π.symm c.2))

theorem log_deriv_inverse_negation_valuation_monotone_map_permutation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) (hg : g ≠ 0) : derivative_ratio_valuation_dichotomy_main D g⁻¹ = -derivative_ratio_valuation_dichotomy_main D g := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem log_deriv_neg_invariant {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : derivative_ratio_valuation_dichotomy_main D (-g) = derivative_ratio_valuation_dichotomy_main D g := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [map_neg, neg_div_neg_eq]

theorem pp_symmetry_v2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (i j : Fin 4) :
    bounded_height_framework.valuation_dichotomy_main.pp D w a i j = bounded_height_framework.valuation_dichotomy_main.pp D w a j i := by
  unfold bounded_height_framework.valuation_dichotomy_main.pp
  have e : a j / a i = (a i / a j)⁻¹ := (inv_div _ _).symm
  rw [e, log_deriv_inverse_negation_valuation_monotone_map_permutation D _ (div_ne_zero (ha i) (ha j)), Odd.neg_pow (by decide), mul_neg,
    Valuation.map_neg, mul_comm (a j) (a i)]

theorem perm_invariant_valuation_monotone_map_permutation_2_3 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {a : Fin 4 → F} (h : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D a) (π : Perm (Fin 4)) : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D (a ∘ π) :=
  ⟨by rw [← h.eq]; exact Equiv.sum_comp π a, fun i => h.ne _,
    fun i j hij => h.off _ _ (π.injective.ne hij),
    by obtain ⟨i, j, hij⟩ := h.coprime_quadruple_derivative_nonzero; exact ⟨π.symm i, π.symm j, by simpa using hij⟩⟩

theorem pair_max_trichotomy (P : Fin 4 → Fin 4 → Γ) (hP : ∀ i j, P i j = P j i)
    (ρ : Perm (Fin 4)) (h0 : ρ 0 = 0) (E : Γ) (h : max (P (ρ 0) (ρ 1)) (P (ρ 2) (ρ 3)) < E) :
    max (P 0 1) (P 2 3) < E ∨ max (P 2 0) (P 1 3) < E ∨ max (P 0 3) (P 2 1) < E := by
  have d1 : ρ 1 ≠ 0 := by rw [← h0]; exact ρ.injective.ne (by decide)
  have d2 : ρ 2 ≠ 0 := by rw [← h0]; exact ρ.injective.ne (by decide)
  have d3 : ρ 3 ≠ 0 := by rw [← h0]; exact ρ.injective.ne (by decide)
  have measurable_pair_projections : ρ 1 ≠ ρ 2 := ρ.injective.ne (by decide)
  have h_measurable_proj : ρ 1 ≠ ρ 3 := ρ.injective.ne (by decide)
  have not_in_lattice : ρ 2 ≠ ρ 3 := ρ.injective.ne (by decide)
  rw [h0, max_lt_iff] at h
  obtain ⟨ha, hb⟩ := h
  simp only [max_lt_iff]
  generalize ρ 1 = x at *
  generalize ρ 2 = y at *
  generalize ρ 3 = z at *
  fin_cases x <;> fin_cases y <;> fin_cases z <;>
    simp_all [hP 1 0, hP 2 0, hP 3 2, hP 3 1, hP 2 1]

theorem delta_zero_one_neg_one_bound {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : approximation_sequence 2 w δ) : δ 0 = 0 ∧ w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  have h0 : δ 0 = 0 := by
    have h := hδ.add 0 0
    simp only [add_zero, map_zero, max_self, mul_zero, sub_self, zero_sub,
      Valuation.map_neg] at h
    exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)
  have h1 : w (δ 1) ≤ w 2 := by
    have h := hδ.mul 1 1
    simp only [mul_one, one_mul, map_one, sub_self, zero_sub, Valuation.map_neg,
      Nat.cast_ofNat] at h
    exact h
  refine ⟨h0, h1, ?_⟩
  have h := hδ.add 1 (-1)
  simp only [add_neg_cancel, h0, map_one, Valuation.map_neg, max_self, mul_one, zero_sub,
    Nat.cast_ofNat] at h
  have e : δ (-1) = -(-δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ h1)
  rw [Valuation.map_neg]
  exact h

theorem delta_neg_a_plus_delta_a_bound {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : approximation_sequence 2 w δ) (a : F) : w (δ (-a) + δ a) ≤ w 2 * w a := by
  have hm := (delta_zero_one_neg_one_bound hδ).2.2
  have h : w (δ (-a) + δ a - a * δ (-1)) ≤ w 2 * w a := by
    have h' := hδ.mul (-1) a
    simp only [neg_one_mul, Valuation.map_neg, map_one, one_mul, sub_neg_eq_add,
      Nat.cast_ofNat] at h'
    exact h'
  have e : δ (-a) + δ a = (δ (-a) + δ a - a * δ (-1)) + a * δ (-1) := by ring
  rw [e]
  refine (Valuation.map_add _ _ _).trans (max_le h ?_)
  rw [Valuation.map_mul, mul_comm]
  exact mul_le_mul_left hm _

theorem inverse_delta_product_bound {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : approximation_sequence 2 w δ) (a : F) (ha : a ≠ 0) : w (a⁻¹ * δ a + a * δ a⁻¹) ≤ w 2 := by
  have h1 := (delta_zero_one_neg_one_bound hδ).2.1
  have hw : w a ≠ 0 := (Valuation.ne_zero_iff w).2 ha
  have h : w (δ 1 - a⁻¹ * δ a - a * δ a⁻¹) ≤ w 2 := by
    have h' := hδ.mul a⁻¹ a
    simp only [inv_mul_cancel₀ ha, map_inv₀, inv_mul_cancel₀ hw, mul_one, Nat.cast_ofNat] at h'
    exact h'
  have e : a⁻¹ * δ a + a * δ a⁻¹ = δ 1 - (δ 1 - a⁻¹ * δ a - a * δ a⁻¹) := by ring
  rw [e]
  exact (Valuation.map_sub _ _ _).trans (max_le h1 h)

theorem delta_quotient_correction_bound {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : approximation_sequence 2 w δ) (a b : F) (ha : a ≠ 0) :
    w (δ b - b / a * δ a - a * δ (b / a)) ≤ w 2 * w b := by
  have h' := hδ.mul (b / a) a
  rw [← Valuation.map_mul, div_mul_cancel₀ b ha] at h'
  simp only [Nat.cast_ofNat] at h'
  exact h'

theorem antisymmetry_valuation_monotone_map_permutation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : delta_symbol_half D δ g h = -delta_symbol_half D δ h g := by
  unfold delta_symbol_half symbol
  ring

theorem neg_swap_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : approximation_sequence 2 w δ) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (h2 : (2 : F) ≠ 0) :
    w (delta_symbol_half D δ (-a) (-b) - delta_symbol_half D δ a b) ≤ max (w (derivative_ratio_valuation_dichotomy_main D a)) (w (derivative_ratio_valuation_dichotomy_main D b)) := by
  have hwa : w a ≠ 0 := (Valuation.ne_zero_iff w).2 ha
  have hwb : w b ≠ 0 := (Valuation.ne_zero_iff w).2 hb
  have exists_lift_with_decomposition : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 h2
  have e1 : w ((δ (-a) + δ a) / a) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 hwa)]; exact delta_neg_a_plus_delta_a_bound hδ a
  have e2 : w ((δ (-b) + δ b) / b) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 hwb)]; exact delta_neg_a_plus_delta_a_bound hδ b
  have key : delta_symbol_half D δ (-a) (-b) - delta_symbol_half D δ a b =
      ((δ (-b) + δ b) / b * derivative_ratio_valuation_dichotomy_main D a - (δ (-a) + δ a) / a * derivative_ratio_valuation_dichotomy_main D b) / 2 := by
    unfold delta_symbol_half symbol derivative_ratio_valuation_dichotomy_main
    simp only [map_neg]
    field_simp
    ring
  rw [key, map_div₀, div_le_iff₀ (zero_lt_iff.2 exists_lift_with_decomposition)]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [map_mul, mul_comm (max _ _)]; exact mul_le_mul' e2 (le_max_left _ _)
  · rw [map_mul, mul_comm (max _ _)]; exact mul_le_mul' e1 (le_max_right _ _)

theorem inverse_quotient_bound_valuation_monotone_map_permutation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : approximation_sequence 2 w δ) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (h2 : (2 : F) ≠ 0) :
    w (delta_symbol_half D δ a⁻¹ (b / a) + delta_symbol_half D δ a b) ≤ max (w (derivative_ratio_valuation_dichotomy_main D a)) (w (derivative_ratio_valuation_dichotomy_main D b)) := by
  have hwb : w b ≠ 0 := (Valuation.ne_zero_iff w).2 hb
  have exists_lift_with_decomposition : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 h2
  have e1 := inverse_delta_product_bound hδ a ha
  have e2 : w ((δ b - b / a * δ a - a * δ (b / a)) / b) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 hwb)]; exact delta_quotient_correction_bound hδ a b ha
  have key : delta_symbol_half D δ a⁻¹ (b / a) + delta_symbol_half D δ a b =
      ((a⁻¹ * δ a + a * δ a⁻¹) * (derivative_ratio_valuation_dichotomy_main D b - derivative_ratio_valuation_dichotomy_main D a) -
        (δ b - b / a * δ a - a * δ (b / a)) / b * derivative_ratio_valuation_dichotomy_main D a) / 2 := by
    unfold delta_symbol_half symbol derivative_ratio_valuation_dichotomy_main
    rw [Derivation.leibniz_inv, Derivation.leibniz_div]
    simp only [smul_eq_mul]
    generalize δ (b / a) = t1
    generalize δ a⁻¹ = t2
    field_simp
    ring
  rw [key, map_div₀, div_le_iff₀ (zero_lt_iff.2 exists_lift_with_decomposition)]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [map_mul, mul_comm (max _ _)]
    exact mul_le_mul' e1 ((Valuation.map_sub _ _ _).trans (max_comm _ _).le)
  · rw [map_mul, mul_comm (max _ _)]; exact mul_le_mul' e2 (le_max_left _ _)

theorem division_monotone_right_valuation_monotone_map_permutation_2 {x y n : Γ} (h : x ≤ y) : x / n ≤ y / n := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _

theorem valuation_triple_product_simplify {F : Type} [Field F] (w : Valuation F Γ) (a1 a2 a3 Z : F)
    (h2 : a2 ≠ 0) (h32 : w a3 = w a2) : w (a1 * a3 * Z) / w a2 ^ 2 = w (a1 / a2) * w Z := by
  have hw : w a2 ≠ 0 := (Valuation.ne_zero_iff w).2 h2
  rw [← map_pow, ← map_div₀, show a1 * a3 * Z / a2 ^ 2 = a1 / a2 * (a3 / a2) * Z by
    ring, map_mul, map_mul, map_div₀ w a3 a2, h32, div_self hw, mul_one]

theorem valuation_quintuple_product_simplify {F : Type} [Field F] (w : Valuation F Γ) (a0 a1 a2 a3 Z : F)
    (h2 : a2 ≠ 0) (h32 : w a3 = w a2) :
    w (a0 * a1 * a2 * a3 * Z) / w a2 ^ 4 = w (a0 / a2) * w (a1 / a2) * w Z := by
  have hw : w a2 ≠ 0 := (Valuation.ne_zero_iff w).2 h2
  rw [← map_pow, ← map_div₀, show a0 * a1 * a2 * a3 * Z / a2 ^ 4 =
    a0 / a2 * (a1 / a2) * (a3 / a2) * Z by field_simp, map_mul, map_mul, map_mul,
    map_div₀ w a3 a2, h32, div_self hw, mul_one]

theorem product_formula_valuation_monotone_map_permutation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (a0 a1 a2 a3 : F)
    (hb : ∏ i, b i = a0 * a1 * a2 * a3) (hn : norm_sup w b = w a2) (h2 : a2 ≠ 0) (h32 : w a3 = w a2) :
    product_weight D w δ b = w (a0 / a2) * w (a1 / a2) * w (delta_symbol_half D δ (b 1 / b 3) (b 2 / b 3)) ^ 7 := by
  unfold product_weight
  rw [hb, hn, valuation_quintuple_product_simplify w _ _ _ _ _ h2 h32, map_pow]

theorem is_perm_composition_valuation_monotone_map_permutation {F : Type} (b : Fin 4 → F) :
    swap_last_two b = b ∘ ⇑((Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))) := by
  funext k
  fin_cases k <;> rfl

theorem combined_valuation_inequality_pair {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) :
    ((w (a 0 + a 1) / norm_sup w a) ^ 7 * bounded_height_framework.valuation_dichotomy_main.pair_sup D w a ^ 2 / min_pair_ratio w a ^ 5) ^ 7 ≤
      bounded_height_framework.valuation_dichotomy_main.key_bound D w δ a ∧ bounded_height_framework.valuation_dichotomy_main.case_bound D w δ a ^ 14 ≤ bounded_height_framework.valuation_dichotomy_main.key_bound D w δ a := by
  unfold bounded_height_framework.valuation_dichotomy_main.key_bound
  exact ⟨le_max_of_le_left (le_max_right _ _), le_max_of_le_right (le_max_right _ _)⟩

theorem abstract_valuation_power_bound (sum_three_permuted_u_equals_one r1 μ β E A B is_special_element_def J R : Γ) (hμ : μ ≠ 0)
    (h0 : sum_three_permuted_u_equals_one ≤ 1) (h1 : r1 ≤ 1) (h_zero_ne_mu : sum_three_permuted_u_equals_one ≤ μ) (one_le_inv_2 : r1 ≤ μ) (hβ : μ ≤ β)
    (hA : r1 * A ^ 7 ≤ E) (hB : sum_three_permuted_u_equals_one * B ^ 7 ≤ E) (left_kernel_of_one_minus_eps : J ≤ max is_special_element_def (max A B))
    (hR1 : (β ^ 7 * E ^ 2 / μ ^ 5) ^ 7 ≤ R) (valuation_compat : (sum_three_permuted_u_equals_one * r1 * is_special_element_def ^ 7) ^ 14 ≤ R) :
    (sum_three_permuted_u_equals_one ^ 8 * r1 ^ 2 * max J (max A B) ^ 14) ^ 7 ≤ R := by
  have hp : ∀ x : Γ, (x ^ 7) ^ 2 = x ^ 14 := fun x => by rw [← pow_mul]
  have z_sub_x_ne_zero : sum_three_permuted_u_equals_one ^ 8 ≤ sum_three_permuted_u_equals_one ^ 2 := by
    rw [show sum_three_permuted_u_equals_one ^ 8 = sum_three_permuted_u_equals_one ^ 2 * sum_three_permuted_u_equals_one ^ 6 by rw [← pow_add]]
    exact mul_le_of_le_one_right' (pow_le_one' h0 6)
  have morphism_evaluation_at_points : max J (max A B) ≤ max is_special_element_def (max A B) := max_le left_kernel_of_one_minus_eps (le_max_right _ _)
  have h_mu_bound_2 : μ ^ 2 * E ^ 2 ≤ β ^ 7 * E ^ 2 / μ ^ 5 := by
    rw [le_div_iff₀ (zero_lt_iff.2 (pow_ne_zero 5 hμ)), mul_right_comm, ← pow_add]
    exact mul_le_mul_left (pow_le_pow_left' hβ 7) _
  have key : sum_three_permuted_u_equals_one ^ 8 * r1 ^ 2 * max J (max A B) ^ 14 ≤
      max (β ^ 7 * E ^ 2 / μ ^ 5) ((sum_three_permuted_u_equals_one * r1 * is_special_element_def ^ 7) ^ 2) := by
    refine (mul_le_mul_right (pow_le_pow_left' morphism_evaluation_at_points 14) _).trans ?_
    rcases max_choice is_special_element_def (max A B) with h | h <;> rw [h]
    · refine le_max_of_le_right ?_
      rw [mul_pow, mul_pow, hp]
      exact mul_le_mul_left (mul_le_mul_left z_sub_x_ne_zero _) _
    · refine le_max_of_le_left (le_trans ?_ h_mu_bound_2)
      rcases max_choice A B with h' | h' <;> rw [h']
      · calc sum_three_permuted_u_equals_one ^ 8 * r1 ^ 2 * A ^ 14 = sum_three_permuted_u_equals_one ^ 8 * (r1 * A ^ 7) ^ 2 := by
              rw [mul_assoc, mul_pow, hp]
          _ ≤ μ ^ 2 * E ^ 2 :=
              mul_le_mul' (z_sub_x_ne_zero.trans (pow_le_pow_left' h_zero_ne_mu 2)) (pow_le_pow_left' hA 2)
      · calc sum_three_permuted_u_equals_one ^ 8 * r1 ^ 2 * B ^ 14 = (sum_three_permuted_u_equals_one ^ 6 * r1 ^ 2) * (sum_three_permuted_u_equals_one * B ^ 7) ^ 2 := by
              rw [mul_pow, hp, show sum_three_permuted_u_equals_one ^ 8 = sum_three_permuted_u_equals_one ^ 6 * sum_three_permuted_u_equals_one ^ 2 by rw [← pow_add]]; ac_rfl
          _ ≤ μ ^ 2 * E ^ 2 := by
              refine mul_le_mul' ?_ (pow_le_pow_left' hB 2)
              exact (mul_le_of_le_one_left' (pow_le_one' h0 6)).trans (pow_le_pow_left' one_le_inv_2 2)
  rcases max_choice (β ^ 7 * E ^ 2 / μ ^ 5) ((sum_three_permuted_u_equals_one * r1 * is_special_element_def ^ 7) ^ 2) with h | h <;> rw [h] at key
  · exact (pow_le_pow_left' key 7).trans hR1
  · calc _ ≤ ((sum_three_permuted_u_equals_one * r1 * is_special_element_def ^ 7) ^ 2) ^ 7 := pow_le_pow_left' key 7
      _ = (sum_three_permuted_u_equals_one * r1 * is_special_element_def ^ 7) ^ 14 := by rw [← pow_mul]
      _ ≤ R := valuation_compat

theorem main_valuation_bound_with_substitution {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (v a : Fin 4 → F) (R is_special_element_def J : Γ)
    (boolean_component_weight : ∀ i, v i ≠ 0) (h_norm_lower : w (v 0) ≤ w (v 2)) (one_mem_n : w (v 1) ≤ w (v 2))
    (h_arith_eq : w (v 3) = w (v 2)) (hna : norm_sup w a = w (v 2))
    (hep : bounded_height_framework.valuation_dichotomy_main.pair_sup D w a = bounded_height_framework.valuation_dichotomy_main.pair_sup D w v) (norm_sq_le_bound : norm_sup w v = w (v 2))
    (hm0 : w (v 0) ≤ min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))))
    (hm1 : w (v 1) ≤ min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))))
    (hbe : min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) ≤ w (a 0 + a 1))
    (hjs : bounded_height_framework.valuation_dichotomy_main.case_bound D w δ a = w (v 0 / v 2) * w (v 1 / v 2) * is_special_element_def ^ 7)
    (left_kernel_of_one_minus_eps : J ≤ max is_special_element_def (max (w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3))) (w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 3)))))
    (hR : R = bounded_height_framework.valuation_dichotomy_main.key_bound D w δ a) :
    (w (v 0 / v 2) ^ 8 * w (v 1 / v 2) ^ 2 *
      max J (max (w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3))) (w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 3)))) ^ 14) ^ 7 ≤ R := by
  have hnz : w (v 2) ≠ 0 := (Valuation.ne_zero_iff w).2 (boolean_component_weight 2)
  have h_convolution_2 : min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) ≠ 0 := by
    intro h; rw [h] at hm0
    exact (Valuation.ne_zero_iff w).2 (boolean_component_weight 0) (le_antisymm hm0 zero_le)
  have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio w a = min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) / w (v 2) := by
    rw [min_pair_ratio, hna]
  have hr0 : w (v 0 / v 2) = w (v 0) / w (v 2) := map_div₀ _ _ _
  have hr1 : w (v 1 / v 2) = w (v 1) / w (v 2) := map_div₀ _ _ _
  have h_pp_rewrite : bounded_height_framework.valuation_dichotomy_main.pp D w v 1 3 = w (v 1 / v 2) * w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) ^ 7 := by
    unfold bounded_height_framework.valuation_dichotomy_main.pp; rw [norm_sq_le_bound, valuation_triple_product_simplify w _ _ _ _ (boolean_component_weight 2) h_arith_eq, map_pow]
  have h_pp_expand : bounded_height_framework.valuation_dichotomy_main.pp D w v 0 3 = w (v 0 / v 2) * w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 3)) ^ 7 := by
    unfold bounded_height_framework.valuation_dichotomy_main.pp; rw [norm_sq_le_bound, valuation_triple_product_simplify w _ _ _ _ (boolean_component_weight 2) h_arith_eq, map_pow]
  have hE : ∀ i j, bounded_height_framework.valuation_dichotomy_main.pp D w v i j ≤ bounded_height_framework.valuation_dichotomy_main.pair_sup D w a := fun i j => by
    rw [hep]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => bounded_height_framework.valuation_dichotomy_main.pp D w v c.1 c.2)
      (Finset.mem_univ (i, j))
  have hz := combined_valuation_inequality_pair D w δ a
  refine abstract_valuation_power_bound _ _ (min_pair_ratio w a) (w (a 0 + a 1) / norm_sup w a) (bounded_height_framework.valuation_dichotomy_main.pair_sup D w a) _ _ is_special_element_def J R
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ left_kernel_of_one_minus_eps ?_ ?_
  · rw [eval2_homogeneous_scaling_compatible_embedding_lifting]; exact div_ne_zero h_convolution_2 hnz
  · rw [hr0, div_le_iff₀ (zero_lt_iff.2 hnz), one_mul]; exact h_norm_lower
  · rw [hr1, div_le_iff₀ (zero_lt_iff.2 hnz), one_mul]; exact one_mem_n
  · rw [hr0, eval2_homogeneous_scaling_compatible_embedding_lifting]; exact division_monotone_right_valuation_monotone_map_permutation_2 hm0
  · rw [hr1, eval2_homogeneous_scaling_compatible_embedding_lifting]; exact division_monotone_right_valuation_monotone_map_permutation_2 hm1
  · rw [eval2_homogeneous_scaling_compatible_embedding_lifting, hna]; exact division_monotone_right_valuation_monotone_map_permutation_2 hbe
  · rw [← h_pp_rewrite]; exact hE 1 3
  · rw [← h_pp_expand]; exact hE 0 3
  · rw [hR]; exact hz.1
  · rw [hR, ← hjs]; exact hz.2

theorem zero_difference_valuation_bound (hA : polynomial_data_structure) (hS : nonzero_symmetric_valuation) (hN : permutation_existence_and_bound) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, alg_indep_data_algebraic_independence_bounding S t) (zero_character_bounded_denominator : q_add_mul_structure S.base_valuation S.δ0 q0) (hq : ∀ d, q_add_mul_structure (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : (∀ i, ¬ witt_congruence_pair D (S.w d) (good_tuple_drop i (u ∘ σ)))) (h0 : (S.w d) ((u ∘ σ) 0) < norm_sup (S.w d) (u ∘ σ)) (h2 : (S.w d) ((u ∘ σ) 2) = norm_sup (S.w d) (u ∘ σ)) (h3 : (S.w d) ((u ∘ σ) 3) = norm_sup (S.w d) (u ∘ σ))
    (h_coeff_eq_9 : (∀ i, ¬ witt_congruence_pair D S.base_valuation (good_tuple_drop i (u ∘ σ)))) (k_nonneg : S.base_valuation ((u ∘ σ) 0) < norm_sup S.base_valuation (u ∘ σ)) (h2' : S.base_valuation ((u ∘ σ) 2) = norm_sup S.base_valuation (u ∘ σ)) (h_g3_fixed : S.base_valuation ((u ∘ σ) 3) = norm_sup S.base_valuation (u ∘ σ))
    (hz : exists_small_pair D S.base_valuation u) :
    valuation_lt_r S.base_valuation u (((u ∘ σ) 0 * specific_cross_term D S.δ0 q0 ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
      derivative_ratio_valuation_dichotomy_main D ((u ∘ σ) 1 / (u ∘ σ) 3) * weight_function_sum_of_ratios D (u ∘ σ) / (u ∘ σ) 2) -
      ((u ∘ σ) 0 * specific_cross_term D (S.δ d) (q d) ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
      derivative_ratio_valuation_dichotomy_main D ((u ∘ σ) 1 / (u ∘ σ) 3) * weight_function_sum_of_ratios D (u ∘ σ) / (u ∘ σ) 2)) ≤ S.base_valuation 2 ^ 49 * total_rank_sum D S.base_valuation S.δ0 u := by
  have aeval_homogeneous_scaling_span_integrality_transcendence : S.base_valuation 2 < 1 := by simpa using S.small
  have boolean_component_weight : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D (u ∘ σ) := perm_invariant_valuation_monotone_map_permutation_2_3 hu σ
  have h_kronecker_delta_3 := (hS K F D u hu S.base_valuation S.δ0 q0 aeval_homogeneous_scaling_span_integrality_transcendence S.alpha_idempotent_on_projection zero_character_bounded_denominator).2.1
  have total_rank_sum_eq : total_rank_sum D S.base_valuation S.δ0 (u ∘ σ) = total_rank_sum D S.base_valuation S.δ0 u := h_kronecker_delta_3 σ
  have h_matrix_eq : ∀ τ : Perm (Fin 4), total_rank_sum D S.base_valuation S.δ0 ((u ∘ σ) ∘ τ) = total_rank_sum D S.base_valuation S.δ0 u :=
    fun τ => h_kronecker_delta_3 (τ.trans σ)
  have h_poly_range_eq_5 : bounded_height_framework.valuation_dichotomy_main.pair_sup D S.base_valuation u = bounded_height_framework.valuation_dichotomy_main.pair_sup D S.base_valuation (u ∘ σ) :=
    (perm_invariant_v2 D S.base_valuation u σ).symm
  have H_product_rule : ∏ i, u i = (u ∘ σ) 0 * (u ∘ σ) 1 * (u ∘ σ) 2 * (u ∘ σ) 3 := by
    rw [← Equiv.prod_comp σ u]; exact Fin.prod_univ_four _
  have hu0 : u 0 = (u ∘ σ) 0 := by simp [hσ]
  obtain ⟨i, hi⟩ := hz
  have h_int_exists : good_tuple_drop i u = (u ∘ σ) ∘ ⇑((Equiv.swap 1 i.succ).trans σ.symm) := by
    funext x; simp [good_tuple_drop]
  rw [h_int_exists, h_poly_range_eq_5] at hi
  unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm at hi
  simp only [pp_perm_reindex_valuation_monotone_map_permutation_2 D S.base_valuation (u ∘ σ) ((Equiv.swap 1 i.succ).trans σ.symm)] at hi
  have h_delta_bound_4 : ((Equiv.swap 1 i.succ).trans σ.symm) 0 = 0 := by
    rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm,
      Equiv.symm_apply_eq, hσ]
  have hcases := pair_max_trichotomy (bounded_height_framework.valuation_dichotomy_main.pp D S.base_valuation (u ∘ σ))
    (pp_symmetry_v2 D S.base_valuation (u ∘ σ) boolean_component_weight.ne) _ h_delta_bound_4 _ hi
  clear hi h_int_exists h_delta_bound_4
  generalize u ∘ σ = v at *
  have kernel_nonzero_3 := boolean_component_weight.ne
  have h_9 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]; exact (_root_.map_ne_zero _).2 two_ne_zero
  have norm_sq_le_bound : norm_sup S.base_valuation v = S.base_valuation (v 2) := h2'.symm
  have h_arith_eq : S.base_valuation (v 3) = S.base_valuation (v 2) := h_g3_fixed.trans h2'.symm
  have hnz : S.base_valuation (v 2) ≠ 0 := (Valuation.ne_zero_iff _).2 (kernel_nonzero_3 2)
  have hle : ∀ k, S.base_valuation (v k) ≤ S.base_valuation (v 2) := fun k => by
    rw [← norm_sq_le_bound]; exact Finset.le_sup (f := fun i => S.base_valuation (v i)) (Finset.mem_univ k)
  have hx0 : S.base_valuation (v 0) < S.base_valuation (v 2) := by rw [← norm_sq_le_bound]; exact k_nonneg
  have s1 : (Equiv.swap (0 : Fin 4) 2) 1 = 1 := by decide
  have s2 : (Equiv.swap (0 : Fin 4) 2) 2 = 0 := by decide
  have main_theorem_chain_2_main_implication_chains : (Equiv.swap (0 : Fin 4) 2) 3 = 3 := by decide
  have hhf : ∀ δ qq, specific_cross_term D δ qq (v ∘ Equiv.swap 0 2) =
      submodule_x D δ qq (-(v 1 / v 3)) (-(v 0 / v 3)) := by
    intro δ qq; simp only [specific_cross_term, Function.comp_apply, s1, s2, main_theorem_chain_2_main_implication_chains, neg_div]
  have v1_div_v3_ne_zero : v 1 / v 3 ≠ 0 := div_ne_zero (kernel_nonzero_3 1) (kernel_nonzero_3 3)
  have h_div_nonzero : v 0 / v 3 ≠ 0 := div_ne_zero (kernel_nonzero_3 0) (kernel_nonzero_3 3)
  have neg_log_finite_place := hA.2.2.2 K F D u hu S q0 q hB zero_character_bounded_denominator hq d (-(v 1 / v 3)) (-(v 0 / v 3))
    (neg_ne_zero.2 v1_div_v3_ne_zero) (neg_ne_zero.2 h_div_nonzero)
  rw [hhf, hhf]
  generalize submodule_x D S.δ0 q0 (-(v 1 / v 3)) (-(v 0 / v 3)) = H0 at neg_log_finite_place ⊢
  generalize submodule_x D (S.δ d) (q d) (-(v 1 / v 3)) (-(v 0 / v 3)) = spectral_sl2_analytic at neg_log_finite_place ⊢
  generalize derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) * weight_function_sum_of_ratios D v / v 2 = c
  have log_height_upper_bound_height_bounds_and_monotonicity : size D S.base_valuation S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3)) =
      max (S.base_valuation (delta_symbol_half D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3))))
        (max (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3))) (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (v 0 / v 3)))) := by
    simp only [size, log_deriv_neg_invariant]
  have hY : S.base_valuation (H0 - spectral_sl2_analytic) ≤ S.base_valuation 2 * (max (S.base_valuation (delta_symbol_half D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3))))
      (max (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3))) (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (v 0 / v 3))))) ^ 2 := by
    rw [Valuation.map_sub_swap, ← log_height_upper_bound_height_bounds_and_monotonicity]; exact neg_log_finite_place
  obtain ⟨Z, morphism_evaluation_at_points⟩ : ∃ Z, Z = max (S.base_valuation (delta_symbol_half D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3))))
      (max (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3))) (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (v 0 / v 3)))) := ⟨_, rfl⟩
  rw [← morphism_evaluation_at_points] at hY
  have hX : (∏ i, u i) ^ 2 * ((v 0 * H0 / v 2 ^ 2 + c) - (v 0 * spectral_sl2_analytic / v 2 ^ 2 + c)) ^ 7 / u 0 =
      (v 0 / v 2) ^ 8 * (v 1 / v 2) ^ 2 * (v 3 / v 2) ^ 2 * (H0 - spectral_sl2_analytic) ^ 7 := by
    have := kernel_nonzero_3 0; have := kernel_nonzero_3 1; have := kernel_nonzero_3 2; have := kernel_nonzero_3 3
    rw [H_product_rule, hu0, show (v 0 * H0 / v 2 ^ 2 + c) - (v 0 * spectral_sl2_analytic / v 2 ^ 2 + c) =
      v 0 * (H0 - spectral_sl2_analytic) / v 2 ^ 2 by ring]
    field_simp
  have div_pow_anti_le : S.base_valuation (v 3 / v 2) = 1 := by rw [map_div₀, h_arith_eq, div_self hnz]
  have norm_sq_eq_x : valuation_lt_r S.base_valuation u ((v 0 * H0 / v 2 ^ 2 + c) - (v 0 * spectral_sl2_analytic / v 2 ^ 2 + c)) ≤
      S.base_valuation 2 ^ 49 * (S.base_valuation (v 0 / v 2) ^ 8 * S.base_valuation (v 1 / v 2) ^ 2 * Z ^ 14) ^ 7 := by
    unfold valuation_lt_r
    rw [hX, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, div_pow_anti_le, one_pow,
      mul_one]
    calc _ ≤ (S.base_valuation (v 0 / v 2) ^ 8 * S.base_valuation (v 1 / v 2) ^ 2 * (S.base_valuation 2 * Z ^ 2) ^ 7) ^ 7 := by
          gcongr
      _ = _ := by simp only [mul_pow, ← pow_mul, Nat.reduceMul]; ac_rfl
  refine norm_sq_eq_x.trans (mul_le_mul_right ?_ _)
  rw [morphism_evaluation_at_points]
  have coeff_neg_zero : S.base_valuation (delta_symbol_half D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3))) ≤
      max (S.base_valuation (delta_symbol_half D S.δ0 (v 1 / v 3) (v 0 / v 3)))
        (max (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3))) (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (v 0 / v 3)))) := by
    have e := neg_swap_bound D S.alpha_idempotent_on_projection (v 1 / v 3) (v 0 / v 3) v1_div_v3_ne_zero h_div_nonzero h_9
    rw [show delta_symbol_half D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3)) =
      (delta_symbol_half D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3)) - delta_symbol_half D S.δ0 (v 1 / v 3) (v 0 / v 3)) +
        delta_symbol_half D S.δ0 (v 1 / v 3) (v 0 / v 3) by ring]
    exact (Valuation.map_add _ _ _).trans (max_le (e.trans (le_max_right _ _)) (le_max_left _ _))
  rcases hcases with hc | hc | hc
  ·
    have h_last_intro_2 : ¬ bounded_height_framework.valuation_dichotomy_main.witt_congruence_pair D S.base_valuation v := by
      have h := h_coeff_eq_9 0
      rwa [show good_tuple_drop 0 v = v by funext x; simp [good_tuple_drop]] at h
    have hnn : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D S.base_valuation v < bounded_height_framework.valuation_dichotomy_main.pair_sup D S.base_valuation v := hc
    have hR := (hS K F D v boolean_component_weight S.base_valuation S.δ0 q0 aeval_homogeneous_scaling_span_integrality_transcendence S.alpha_idempotent_on_projection zero_character_bounded_denominator).2.2 hnn
    have hjs : bounded_height_framework.valuation_dichotomy_main.case_bound D S.base_valuation S.δ0 v = S.base_valuation (v 0 / v 2) * S.base_valuation (v 1 / v 2) *
        S.base_valuation (delta_symbol_half D S.δ0 (v 3 / v 1) (v 0 / v 1)) ^ 7 := by
      rw [bounded_height_framework.valuation_dichotomy_main.case_bound, if_neg h_last_intro_2, if_neg (ne_of_lt k_nonneg),
        product_formula_valuation_monotone_map_permutation D S.base_valuation S.δ0 (swap_last_two v) (v 0) (v 1) (v 2) (v 3) ?_ ?_ (kernel_nonzero_3 2) h_arith_eq]
      · rfl
      · rw [Fin.prod_univ_four]; show v 2 * v 3 * v 0 * v 1 = _; ring
      · rw [is_perm_composition_valuation_monotone_map_permutation, perm_invariant_valuation_monotone_map_permutation_2, norm_sq_le_bound]
    have left_kernel_of_one_minus_eps : S.base_valuation (delta_symbol_half D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3))) ≤
        max (S.base_valuation (delta_symbol_half D S.δ0 (v 3 / v 1) (v 0 / v 1)))
          (max (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3))) (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (v 0 / v 3)))) := by
      have e := inverse_quotient_bound_valuation_monotone_map_permutation D S.alpha_idempotent_on_projection (v 1 / v 3) (v 0 / v 3) v1_div_v3_ne_zero h_div_nonzero h_9
      have e1 : (v 1 / v 3)⁻¹ = v 3 / v 1 := inv_div _ _
      have e2 : v 0 / v 3 / (v 1 / v 3) = v 0 / v 1 := by
        rw [div_div_div_cancel_right₀ (kernel_nonzero_3 3)]
      rw [e1, e2] at e
      refine coeff_neg_zero.trans (max_le ?_ (le_max_right _ _))
      rw [show delta_symbol_half D S.δ0 (v 1 / v 3) (v 0 / v 3) =
        (delta_symbol_half D S.δ0 (v 3 / v 1) (v 0 / v 1) + delta_symbol_half D S.δ0 (v 1 / v 3) (v 0 / v 3)) -
          delta_symbol_half D S.δ0 (v 3 / v 1) (v 0 / v 1) by ring]
      refine (Valuation.map_sub _ _ _).trans (max_le (e.trans (le_max_right _ _)) (le_max_left _ _))
    have hbe : min (max (S.base_valuation (v 0)) (S.base_valuation (v 1))) (max (S.base_valuation (v 2)) (S.base_valuation (v 3))) ≤
        S.base_valuation (v 0 + v 1) := by
      refine (min_le_left _ _).trans ?_
      have hN : ¬ (S.base_valuation (v 0 + v 1) < S.base_valuation (v 1) ∧ S.base_valuation (v 0 + v 1) < S.base_valuation (v 3)) :=
        fun h => h_last_intro_2 (by unfold bounded_height_framework.valuation_dichotomy_main.witt_congruence_pair; exact ⟨hnn, h⟩)
      rcases not_and_or.1 hN with h | h
      · rw [not_lt] at h
        refine max_le ?_ h
        have e : v 0 = (v 0 + v 1) - v 1 := by ring
        exact (congrArg S.base_valuation e).trans_le ((Valuation.map_sub _ _ _).trans (max_le le_rfl h))
      · rw [not_lt, h_arith_eq] at h
        exact max_le ((hle 0).trans h) ((hle 1).trans h)
    rw [← total_rank_sum_eq, hR]
    exact main_valuation_bound_with_substitution D S.base_valuation S.δ0 v v _ _ _ kernel_nonzero_3 hx0.le (hle 1) h_arith_eq norm_sq_le_bound rfl norm_sq_le_bound
      (le_min (le_max_left _ _) ((hle 0).trans (le_max_left _ _)))
      (le_min (le_max_right _ _) ((hle 1).trans (le_max_left _ _))) hbe hjs left_kernel_of_one_minus_eps rfl
  ·
    obtain ⟨τ, t0, t1, t2, bound_on_bind_one_pow_lie_lattice_entry_bounds⟩ : ∃ τ : Perm (Fin 4), τ 0 = 2 ∧ τ 1 = 0 ∧ τ 2 = 1 ∧ τ 3 = 3 :=
      ⟨Equiv.swap 0 2 * Equiv.swap 1 2, by decide, by decide, by decide, by decide⟩
    have a0 : (v ∘ τ) 0 = v 2 := by simp [t0]
    have a1 : (v ∘ τ) 1 = v 0 := by simp [t1]
    have a2 : (v ∘ τ) 2 = v 1 := by simp [t2]
    have a3 : (v ∘ τ) 3 = v 3 := by simp [bound_on_bind_one_pow_lie_lattice_entry_bounds]
    have hnn : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D S.base_valuation (v ∘ τ) < bounded_height_framework.valuation_dichotomy_main.pair_sup D S.base_valuation (v ∘ τ) := by
      unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm
      rw [pp_perm_reindex_valuation_monotone_map_permutation_2, pp_perm_reindex_valuation_monotone_map_permutation_2, perm_invariant_v2, t0, t1, t2, bound_on_bind_one_pow_lie_lattice_entry_bounds]; exact hc
    have hR := (hS K F D (v ∘ τ) (perm_invariant_valuation_monotone_map_permutation_2_3 boolean_component_weight τ) S.base_valuation S.δ0 q0 aeval_homogeneous_scaling_span_integrality_transcendence S.alpha_idempotent_on_projection zero_character_bounded_denominator).2.2 hnn
    have hsum : S.base_valuation ((v ∘ τ) 0 + (v ∘ τ) 1) = S.base_valuation (v 2) := by
      rw [a0, a1]; exact Valuation.map_add_eq_of_lt_left S.base_valuation hx0
    have h_last_intro_2 : ¬ bounded_height_framework.valuation_dichotomy_main.witt_congruence_pair D S.base_valuation (v ∘ τ) := by
      intro hN
      unfold bounded_height_framework.valuation_dichotomy_main.witt_congruence_pair at hN
      have h := hN.2.1
      rw [hsum, a1] at h
      exact absurd h (not_lt.2 hx0.le)
    have hna : norm_sup S.base_valuation (v ∘ τ) = S.base_valuation (v 2) := by rw [perm_invariant_valuation_monotone_map_permutation_2, norm_sq_le_bound]
    have hjs : bounded_height_framework.valuation_dichotomy_main.case_bound D S.base_valuation S.δ0 (v ∘ τ) = S.base_valuation (v 0 / v 2) * S.base_valuation (v 1 / v 2) *
        S.base_valuation (delta_symbol_half D S.δ0 (v 0 / v 3) (v 1 / v 3)) ^ 7 := by
      rw [bounded_height_framework.valuation_dichotomy_main.case_bound, if_neg h_last_intro_2, if_pos (by rw [a0, hna]),
        product_formula_valuation_monotone_map_permutation D S.base_valuation S.δ0 (v ∘ τ) (v 0) (v 1) (v 2) (v 3) ?_ hna (kernel_nonzero_3 2) h_arith_eq, a1, a2, a3]
      rw [show ∏ i, (v ∘ τ) i = ∏ i, v (τ i) from rfl, Equiv.prod_comp τ v, Fin.prod_univ_four]
    have left_kernel_of_one_minus_eps : S.base_valuation (delta_symbol_half D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3))) ≤
        max (S.base_valuation (delta_symbol_half D S.δ0 (v 0 / v 3) (v 1 / v 3)))
          (max (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3))) (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (v 0 / v 3)))) := by
      rwa [antisymmetry_valuation_monotone_map_permutation D S.δ0 (v 0 / v 3), Valuation.map_neg]
    rw [← h_matrix_eq τ, hR]
    refine main_valuation_bound_with_substitution D S.base_valuation S.δ0 v (v ∘ τ) _ _ _ kernel_nonzero_3 hx0.le (hle 1) h_arith_eq hna
      (perm_invariant_v2 D S.base_valuation v τ) norm_sq_le_bound ?_ ?_ ?_ hjs left_kernel_of_one_minus_eps rfl
    · rw [a0, a1, a2, a3]
      exact le_min (le_max_right _ _) ((hle 0).trans (h_arith_eq ▸ le_max_right _ _))
    · rw [a0, a1, a2, a3]
      exact le_min ((hle 1).trans (le_max_left _ _)) (le_max_left _ _)
    · rw [hsum, a0, a1]
      exact (min_le_left _ _).trans (max_le le_rfl (hle 0))
  ·
    obtain ⟨τ, t0, t1, t2, bound_on_bind_one_pow_lie_lattice_entry_bounds⟩ : ∃ τ : Perm (Fin 4), τ 0 = 0 ∧ τ 1 = 3 ∧ τ 2 = 2 ∧ τ 3 = 1 :=
      ⟨Equiv.swap 1 3, by decide, by decide, by decide, by decide⟩
    have a0 : (v ∘ τ) 0 = v 0 := by simp [t0]
    have a1 : (v ∘ τ) 1 = v 3 := by simp [t1]
    have a2 : (v ∘ τ) 2 = v 2 := by simp [t2]
    have a3 : (v ∘ τ) 3 = v 1 := by simp [bound_on_bind_one_pow_lie_lattice_entry_bounds]
    have hnn : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D S.base_valuation (v ∘ τ) < bounded_height_framework.valuation_dichotomy_main.pair_sup D S.base_valuation (v ∘ τ) := by
      unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm
      rw [pp_perm_reindex_valuation_monotone_map_permutation_2, pp_perm_reindex_valuation_monotone_map_permutation_2, perm_invariant_v2, t0, t1, t2, bound_on_bind_one_pow_lie_lattice_entry_bounds]; exact hc
    have hR := (hS K F D (v ∘ τ) (perm_invariant_valuation_monotone_map_permutation_2_3 boolean_component_weight τ) S.base_valuation S.δ0 q0 aeval_homogeneous_scaling_span_integrality_transcendence S.alpha_idempotent_on_projection zero_character_bounded_denominator).2.2 hnn
    have hsum : S.base_valuation ((v ∘ τ) 0 + (v ∘ τ) 1) = S.base_valuation (v 2) := by
      rw [a0, a1, Valuation.map_add_eq_of_lt_right S.base_valuation
        (show S.base_valuation (v 0) < S.base_valuation (v 3) by rw [h_arith_eq]; exact hx0), h_arith_eq]
    have h_last_intro_2 : ¬ bounded_height_framework.valuation_dichotomy_main.witt_congruence_pair D S.base_valuation (v ∘ τ) := by
      intro hN
      unfold bounded_height_framework.valuation_dichotomy_main.witt_congruence_pair at hN
      have h := hN.2.1
      rw [hsum, a1, h_arith_eq] at h
      exact lt_irrefl _ h
    have hna : norm_sup S.base_valuation (v ∘ τ) = S.base_valuation (v 2) := by rw [perm_invariant_valuation_monotone_map_permutation_2, norm_sq_le_bound]
    have hjs : bounded_height_framework.valuation_dichotomy_main.case_bound D S.base_valuation S.δ0 (v ∘ τ) = S.base_valuation (v 0 / v 2) * S.base_valuation (v 1 / v 2) *
        S.base_valuation (delta_symbol_half D S.δ0 (v 1 / v 3) (v 0 / v 3)) ^ 7 := by
      rw [bounded_height_framework.valuation_dichotomy_main.case_bound, if_neg h_last_intro_2, if_neg (by rw [a0, hna]; exact ne_of_lt hx0),
        product_formula_valuation_monotone_map_permutation D S.base_valuation S.δ0 (swap_last_two (v ∘ τ)) (v 0) (v 1) (v 2) (v 3) ?_ ?_ (kernel_nonzero_3 2) h_arith_eq]
      · show _ * _ * S.base_valuation (delta_symbol_half D S.δ0 ((v ∘ τ) 3 / (v ∘ τ) 1) ((v ∘ τ) 0 / (v ∘ τ) 1)) ^ 7 = _
        rw [a0, a1, a3]
      · rw [Fin.prod_univ_four]
        show (v ∘ τ) 2 * (v ∘ τ) 3 * (v ∘ τ) 0 * (v ∘ τ) 1 = _
        rw [a0, a1, a2, a3]; ring
      · rw [is_perm_composition_valuation_monotone_map_permutation, perm_invariant_valuation_monotone_map_permutation_2, hna]
    rw [← h_matrix_eq τ, hR]
    refine main_valuation_bound_with_substitution D S.base_valuation S.δ0 v (v ∘ τ) _ _ _ kernel_nonzero_3 hx0.le (hle 1) h_arith_eq hna
      (perm_invariant_v2 D S.base_valuation v τ) norm_sq_le_bound ?_ ?_ ?_ hjs (coeff_neg_zero) rfl
    · rw [a0, a1, a2, a3]
      exact le_min (le_max_left _ _) ((hle 0).trans (le_max_left _ _))
    · rw [a0, a1, a2, a3]
      exact le_min ((hle 1).trans (h_arith_eq ▸ le_max_right _ _)) (le_max_right _ _)
    · rw [hsum, a0, a1, h_arith_eq]
      exact (min_le_left _ _).trans (max_le (hle 0) le_rfl)

theorem norm_invariant_under_perm {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (τ : Perm (Fin 4)) : norm_sup w (u ∘ τ) = norm_sup w u := by
  unfold norm_sup
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (τ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ τ) i)) (Finset.mem_univ (τ.symm i))
    simpa using this

theorem pp_perm_reindex_valuation_monotone_map_permutation_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ τ) i j = pp D w u (τ i) (τ j) := by
  simp only [pp, norm_invariant_under_perm, Function.comp]

theorem perm_invariant_valuation_monotone_map_permutation_4_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) :
    bounded_height_framework.valuation_dichotomy_main.pair_sup D w (u ∘ τ) = bounded_height_framework.valuation_dichotomy_main.pair_sup D w u := by
  unfold bounded_height_framework.valuation_dichotomy_main.pair_sup
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [pp_perm_reindex_valuation_monotone_map_permutation_3]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (τ c.1, τ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ τ) c.1 c.2)
      (Finset.mem_univ (τ.symm c.1, τ.symm c.2))
    simpa [pp_perm_reindex_valuation_monotone_map_permutation_3] using this

theorem log_deriv_inverse {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : derivative_ratio_valuation_dichotomy_main D x⁻¹ = -derivative_ratio_valuation_dichotomy_main D x := by
  by_cases hx : x = 0
  · simp [derivative_ratio_valuation_dichotomy_main, hx]
  · simp only [derivative_ratio_valuation_dichotomy_main, Derivation.leibniz_inv, smul_eq_mul]
    field_simp

theorem pp_symmetric_valuation_monotone_map_permutation_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold pp
  rw [show u j / u i = (u i / u j)⁻¹ by rw [inv_div], log_deriv_inverse,
    Odd.neg_pow (by decide), mul_neg, Valuation.map_neg, mul_comm (u j) (u i)]

theorem fin4_swap_classification (a b c : Fin 4) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) :
    (b = swap 1 a 2 ∧ c = swap 1 a 3) ∨ (b = swap 1 a 3 ∧ c = swap 1 a 2) := by
  revert a b c
  decide

theorem preserved_under_fixing_perm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) (hτ : τ 0 = 0) :
    exists_small_pair D w (u ∘ τ) → exists_small_pair D w u := by
  rintro ⟨i, hi⟩
  set ρ : Perm (Fin 4) := (swap 1 i.succ).trans τ with h_rho_def_2
  have hρ : good_tuple_drop i (u ∘ τ) = u ∘ ρ := by
    ext k; simp [good_tuple_drop, ρ]
  have h_delta_bound_4 : ρ 0 = 0 := by
    simp only [h_rho_def_2, Equiv.trans_apply]
    rw [swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm, hτ]
  have kernel_nonzero_3 : ∀ a b : Fin 4, a ≠ b → ρ a ≠ ρ b := fun a b h e => h (ρ.injective e)
  have h1 : ρ 1 ≠ 0 := h_delta_bound_4 ▸ kernel_nonzero_3 1 0 (by decide)
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, j.succ = ρ 1 := ⟨(ρ 1).pred h1, Fin.succ_pred _ _⟩
  refine ⟨j, ?_⟩
  rw [hρ, perm_invariant_valuation_monotone_map_permutation_4_2] at hi
  have e1 : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w (u ∘ ρ) = max (pp D w u 0 (ρ 1)) (pp D w u (ρ 2) (ρ 3)) := by
    simp only [bounded_height_framework.valuation_dichotomy_main.cross_pair_norm, pp_perm_reindex_valuation_monotone_map_permutation_3, h_delta_bound_4]
  have e2 : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w (good_tuple_drop j u) =
      max (pp D w u 0 (ρ 1)) (pp D w u (swap 1 (ρ 1) 2) (swap 1 (ρ 1) 3)) := by
    have : good_tuple_drop j u = u ∘ (swap 1 j.succ : Perm (Fin 4)) := rfl
    rw [this]
    simp only [bounded_height_framework.valuation_dichotomy_main.cross_pair_norm, pp_perm_reindex_valuation_monotone_map_permutation_3, hj]
    rw [swap_apply_of_ne_of_ne (by decide) (hj ▸ Fin.succ_ne_zero j).symm, swap_apply_left]
  have ratio_bilinear_derivation_difference : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w (good_tuple_drop j u) = bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w (u ∘ ρ) := by
    rw [e1, e2]
    rcases fin4_swap_classification (ρ 1) (ρ 2) (ρ 3) h1 (h_delta_bound_4 ▸ kernel_nonzero_3 2 0 (by decide))
      (h_delta_bound_4 ▸ kernel_nonzero_3 3 0 (by decide)) (kernel_nonzero_3 1 2 (by decide)) (kernel_nonzero_3 1 3 (by decide))
      (kernel_nonzero_3 2 3 (by decide)) with ⟨hb, hc⟩ | ⟨hb, hc⟩
    · rw [hb, hc]
    · rw [hb, hc, pp_symmetric_valuation_monotone_map_permutation_3 D w u (swap 1 (ρ 1) 3)]
  rw [ratio_bilinear_derivation_difference]
  exact hi

theorem neg_valuation_bound_valuation_monotone_map_permutation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hδ : approximation_sequence 2 w δ) (two : (2 : F) ≠ 0)
    (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (delta_symbol_half D δ (-x) (-y)) ≤ max (w (delta_symbol_half D δ x y)) (max (w (derivative_ratio_valuation_dichotomy_main D x)) (w (derivative_ratio_valuation_dichotomy_main D y))) := by
  have h2 : w 2 ≠ 0 := by simpa using two
  have h_delta_nonneg : δ 0 = 0 := by
    have := hδ.add 0 0
    simpa using this
  have hneg : ∀ z : F, w (δ (-z) + δ z) ≤ w 2 * w z := by
    intro z
    have := hδ.add z (-z)
    rw [add_neg_cancel, h_delta_nonneg, Valuation.map_neg, max_self, ← Valuation.map_neg] at this
    simpa [add_comm] using this
  set e1 := δ (-x) + δ x with he1
  set e2 := δ (-y) + δ y with e2_intertwining
  have key : delta_symbol_half D δ (-x) (-y) = delta_symbol_half D δ x y + ((e2 / y) * derivative_ratio_valuation_dichotomy_main D x - (e1 / x) * derivative_ratio_valuation_dichotomy_main D y) / 2 := by
    have a1 : δ (-x) = e1 - δ x := by rw [he1]; ring
    have a2 : δ (-y) = e2 - δ y := by rw [e2_intertwining]; ring
    simp only [delta_symbol_half, symbol, derivative_ratio_valuation_dichotomy_main, map_neg, a1, a2]
    field_simp
    ring
  have b : ∀ (e z t : F), z ≠ 0 → w e ≤ w 2 * w z → w (e / z * t) ≤ w 2 * w t := by
    intro e z t hz he
    have hz' : w z ≠ 0 := by simpa using hz
    rw [map_mul, Valuation.map_div, div_eq_mul_inv]
    calc w e * (w z)⁻¹ * w t ≤ w 2 * w z * (w z)⁻¹ * w t := by gcongr
      _ = w 2 * w t := by rw [mul_assoc (w 2), mul_inv_cancel₀ hz', mul_one]
  rw [key]
  refine (Valuation.map_add _ _ _).trans (max_le_max le_rfl ?_)
  rw [Valuation.map_div, div_le_iff₀ (zero_lt_iff.mpr h2)]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · calc _ ≤ w 2 * w (derivative_ratio_valuation_dichotomy_main D x) := b _ _ _ hy (hneg y)
      _ ≤ _ := by rw [mul_comm]; gcongr; exact le_max_left _ _
  · calc _ ≤ w 2 * w (derivative_ratio_valuation_dichotomy_main D y) := b _ _ _ hx (hneg x)
      _ ≤ _ := by rw [mul_comm]; gcongr; exact le_max_right _ _

theorem perm_invariant_valuation_monotone_map_permutation_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (π : Perm (Fin 4)) : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D (u ∘ π) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp π u
  ne i := hu.ne (π i)
  off i j hij := hu.off (π i) (π j) (π.injective.ne hij)
  coprime_quadruple_derivative_nonzero := by
    obtain ⟨i, j, h⟩ := hu.coprime_quadruple_derivative_nonzero
    exact ⟨π.symm i, π.symm j, by simpa using h⟩

theorem symmetric_valuation_monotone_map_permutation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g h : F) : submodule_x D δ q g h = submodule_x D δ q h g := by
  unfold submodule_x delta_symbol_half symbol
  ring

theorem antisymmetric_valuation_monotone_map_permutation_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : delta_symbol_half D δ g h = -delta_symbol_half D δ h g := by
  unfold delta_symbol_half symbol
  ring

theorem log_deriv_quotient_valuation_monotone_map_permutation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    derivative_ratio_valuation_dichotomy_main D (x / y) = derivative_ratio_valuation_dichotomy_main D x - derivative_ratio_valuation_dichotomy_main D y := by
  simp only [derivative_ratio_valuation_dichotomy_main, div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, smul_eq_mul]
  field_simp
  ring

theorem valuation_bound_valuation_monotone_map_permutation_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hq : ∀ g, w (q g) ≤ w g ^ 2)
    (g h : F) : w (submodule_x D δ q g h) ≤ size D w δ g h ^ 2 := by
  have hr : ∀ z : F, w (q z / z ^ 2) ≤ 1 := by
    intro z
    by_cases hz : z = 0
    · simp [hz]
    · have hz' : 0 < w z ^ 2 := by
        have : w z ≠ 0 := by simpa using hz
        exact pow_pos (zero_lt_iff.mpr this) 2
      rw [Valuation.map_div, map_pow, div_le_iff₀ hz', one_mul]
      exact hq z
  have sj : w (delta_symbol_half D δ g h) ≤ size D w δ g h := le_max_left _ _
  have sg : w (derivative_ratio_valuation_dichotomy_main D g) ≤ size D w δ g h := le_max_of_le_right (le_max_left _ _)
  have sh : w (derivative_ratio_valuation_dichotomy_main D h) ≤ size D w δ g h := le_max_of_le_right (le_max_right _ _)
  have t1 : w (delta_symbol_half D δ g h ^ 2) ≤ size D w δ g h ^ 2 := by
    rw [map_pow]; exact pow_le_pow_left₀ zero_le sj 2
  have t2 : ∀ a b : F, w (derivative_ratio_valuation_dichotomy_main D b) ≤ size D w δ g h →
      w (q a / a ^ 2 * derivative_ratio_valuation_dichotomy_main D b ^ 2) ≤ size D w δ g h ^ 2 := by
    intro a b hb
    rw [map_mul, map_pow]
    calc _ ≤ 1 * size D w δ g h ^ 2 := mul_le_mul' (hr a) (pow_le_pow_left₀ zero_le hb 2)
      _ = _ := one_mul _
  have norm_of_four_lt_t : w (derivative_ratio_valuation_dichotomy_main D g * derivative_ratio_valuation_dichotomy_main D h) ≤ size D w δ g h ^ 2 := by
    rw [map_mul, sq]; exact mul_le_mul' sg sh
  unfold submodule_x
  refine (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans
    (max_le ((Valuation.map_add _ _ _).trans (max_le t1 (t2 g h sh))) (t2 h g sg))) norm_of_four_lt_t)


theorem main_valuation_estimate_valuation_monotone_map_permutation (hA : polynomial_data_structure) (hS : nonzero_symmetric_valuation) (hN : permutation_existence_and_bound) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, alg_indep_data_algebraic_independence_bounding S t) (zero_character_bounded_denominator : q_add_mul_structure S.base_valuation S.δ0 q0) (hq : ∀ d, q_add_mul_structure (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : (∀ i, ¬ witt_congruence_pair D (S.w d) (good_tuple_drop i (u ∘ σ)))) (h0 : (S.w d) ((u ∘ σ) 0) < norm_sup (S.w d) (u ∘ σ)) (h2 : (S.w d) ((u ∘ σ) 2) = norm_sup (S.w d) (u ∘ σ)) (h3 : (S.w d) ((u ∘ σ) 3) = norm_sup (S.w d) (u ∘ σ))
    (h_coeff_eq_9 : (∀ i, ¬ witt_congruence_pair D S.base_valuation (good_tuple_drop i (u ∘ σ)))) (k_nonneg : S.base_valuation ((u ∘ σ) 0) = norm_sup S.base_valuation (u ∘ σ)) (h2' : S.base_valuation ((u ∘ σ) 2) = norm_sup S.base_valuation (u ∘ σ)) (h_g3_fixed : S.base_valuation ((u ∘ σ) 3) = norm_sup S.base_valuation (u ∘ σ))
    (hz : ¬ exists_small_pair D S.base_valuation u) :
    valuation_lt_r S.base_valuation u ((specific_cross_term D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) -
      ((u ∘ σ) 0 * specific_cross_term D (S.δ d) (q d) ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
      derivative_ratio_valuation_dichotomy_main D ((u ∘ σ) 1 / (u ∘ σ) 3) * weight_function_sum_of_ratios D (u ∘ σ) / (u ∘ σ) 2)) ≤ S.base_valuation 2 ^ 49 * total_rank_sum D S.base_valuation S.δ0 u := by
  have h2 : S.base_valuation 2 < 1 := by simpa using S.small
  have two : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero : (2 : K) ≠ 0)
    rw [map_ofNat, map_zero] at h
    exact h
  have h_im_bound := hS K F D u hu S.base_valuation S.δ0 q0 h2 S.alpha_idempotent_on_projection zero_character_bounded_denominator
  have norm_times_unit : norm_sup S.base_valuation (u ∘ σ) = norm_sup S.base_valuation u := norm_invariant_under_perm _ _ _
  have evaluation_degree_bound_weighted_homogeneity_evaluation_integral : ¬ exists_small_pair D S.base_valuation (u ∘ σ) := fun h => hz (preserved_under_fixing_perm D S.base_valuation u σ hσ h)
  have h_matrix_eq : bounded_height_framework.valuation_dichotomy_main.total_rank_sum D S.base_valuation S.δ0 u = (max (bounded_height_framework.valuation_dichotomy_main.pair_sup D S.base_valuation (u ∘ σ))
      (Finset.univ.sup fun k => product_weight D S.base_valuation S.δ0 ((u ∘ σ) ∘ swap 0 k))) ^ 14 := by
    rw [← h_im_bound.2.1 σ]
    simp only [bounded_height_framework.valuation_dichotomy_main.total_rank_sum, evaluation_degree_bound_weighted_homogeneity_evaluation_integral, ↓reduceDIte]
  set τ : Perm (Fin 4) := (swap 0 2).trans ((swap 0 1).trans σ) with hτ
  have h_witness_36 : norm_sup S.base_valuation (u ∘ τ) = norm_sup S.base_valuation u := norm_invariant_under_perm _ _ _
  set v := u ∘ σ with boolean_component_weight
  have c0 : (u ∘ τ) 0 = v 2 := by simp [hτ, boolean_component_weight, swap_apply_def]
  have c1 : (u ∘ τ) 1 = v 0 := by simp [hτ, boolean_component_weight, swap_apply_def]
  have c2 : (u ∘ τ) 2 = v 1 := by simp [hτ, boolean_component_weight, swap_apply_def]
  have matrix_divisibility_implies_subspace_preservation : (u ∘ τ) 3 = v 3 := by simp [hτ, boolean_component_weight, swap_apply_def]
  set w := S.base_valuation with hw
  set N := norm_sup w u with hN
  have h_v_ne_zero_2 : ∀ i, v i ≠ 0 := fun i => hu.ne (σ i)
  have cons_le_sum_pairs : v 0 = u 0 := by simp [boolean_component_weight, hσ]
  have hw0 : w (v 0) = N := k_nonneg.trans norm_times_unit
  have exists_lift_with_decomposition : w (v 2) = N := h2'.trans norm_times_unit
  have h_decomp_5 : w (v 3) = N := h_g3_fixed.trans norm_times_unit
  have valuation_bound_submodule_2 : N ≠ 0 := by rw [← hw0]; simpa using h_v_ne_zero_2 0
  have h_pos_n : 0 < N := zero_lt_iff.mpr valuation_bound_submodule_2
  have hle : ∀ i, w (v i) ≤ N := fun i =>
    norm_times_unit ▸ Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have H_product_rule : ∏ i, u i = ∏ i, v i := (Equiv.prod_comp σ u).symm
  set P := w (∏ i, v i) with hP
  have delta_two_bound_valuation_quadratic_form_bounds_2 : P = N * w (v 1) * N * N := by
    rw [hP, Fin.prod_univ_four, map_mul, map_mul, map_mul, hw0, exists_lift_with_decomposition, h_decomp_5]
  have ha0 : v 1 / v 3 ≠ 0 := div_ne_zero (h_v_ne_zero_2 1) (h_v_ne_zero_2 3)
  have corollary_Q : v 0 / v 3 ≠ 0 := div_ne_zero (h_v_ne_zero_2 0) (h_v_ne_zero_2 3)
  set s := max (max (w (delta_symbol_half D S.δ0 (v 1 / v 3) (v 0 / v 3))) (w (delta_symbol_half D S.δ0 (v 1 / v 3) (v 2 / v 3))))
    (max (w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3))) (max (w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 3))) (w (derivative_ratio_valuation_dichotomy_main D (v 2 / v 3))))) with hs
  set M := max (bounded_height_framework.valuation_dichotomy_main.pair_sup D w v) (Finset.univ.sup fun k => product_weight D w S.δ0 (v ∘ swap 0 k))
    with hM
  have pair_element_le_s : w (delta_symbol_half D S.δ0 (v 1 / v 3) (v 0 / v 3)) ≤ s := le_max_of_le_left (le_max_left _ _)
  have w_pair_le_s : w (delta_symbol_half D S.δ0 (v 1 / v 3) (v 2 / v 3)) ≤ s := le_max_of_le_left (le_max_right _ _)
  have property_B_monotone_in_R : w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) ≤ s := le_max_of_le_right (le_max_left _ _)
  have valuation_sub_le_valuation_derivation_core : w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 3)) ≤ s := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have sc : w (derivative_ratio_valuation_dichotomy_main D (v 2 / v 3)) ≤ s := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have h_div_le_one_3 : w (v 1) / N ≤ 1 := (div_le_iff₀ h_pos_n).2 (by simpa using hle 1)
  have exists_unit_in_O_generating_full_adjoin : ∀ i j, pp D w v i j ≤ M := fun i j => le_trans
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j)))
    (le_max_left _ _)
  have ta : P * w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) ^ 7 / N ^ 4 ≤ M := by
    have e : pp D w v 1 3 = P * w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) ^ 7 / N ^ 4 := by
      simp only [pp, map_mul, map_pow, norm_times_unit, h_decomp_5, delta_two_bound_valuation_quadratic_form_bounds_2]
      field_simp
    exact e ▸ exists_unit_in_O_generating_full_adjoin 1 3
  have eta_T_extended : ∀ i : Fin 4, w (v i) = N → P * w (derivative_ratio_valuation_dichotomy_main D (v i / v 3)) ^ 7 / N ^ 4 ≤ M := by
    intro i hi
    have e : P * w (derivative_ratio_valuation_dichotomy_main D (v i / v 3)) ^ 7 / N ^ 4 = pp D w v i 3 * (w (v 1) / N) := by
      simp only [pp, map_mul, map_pow, norm_times_unit, h_decomp_5, hi, delta_two_bound_valuation_quadratic_form_bounds_2]
      field_simp
    rw [e]
    calc _ ≤ pp D w v i 3 * 1 := mul_le_mul' le_rfl h_div_le_one_3
      _ ≤ M := by rw [mul_one]; exact exists_unit_in_O_generating_full_adjoin i 3
  have tb := eta_T_extended 0 hw0
  have matrix_product_identity_implication := eta_T_extended 2 exists_lift_with_decomposition
  have s1 : (swap 0 2 : Perm (Fin 4)) 1 = 1 := by decide
  have s2 : (swap 0 2 : Perm (Fin 4)) 2 = 0 := by decide
  have main_theorem_chain_2_main_implication_chains : (swap 0 2 : Perm (Fin 4)) 3 = 3 := by decide
  have power_bound_2 : P * w (delta_symbol_half D S.δ0 (v 1 / v 3) (v 0 / v 3)) ^ 7 / N ^ 4 ≤ M := by
    have e : product_weight D w S.δ0 (v ∘ swap 0 2) =
        P * w (delta_symbol_half D S.δ0 (v 1 / v 3) (v 0 / v 3)) ^ 7 / N ^ 4 := by
      simp only [product_weight, map_mul, map_pow, norm_invariant_under_perm, norm_times_unit, Function.comp_apply, s1, s2, main_theorem_chain_2_main_implication_chains,
        Equiv.prod_comp, hP]
    rw [← e]
    refine le_trans ?_ (le_max_right _ _)
    exact Finset.le_sup (f := fun k => product_weight D w S.δ0 (v ∘ swap 0 k)) (Finset.mem_univ 2)
  have h_bound_m : P * w (delta_symbol_half D S.δ0 (v 1 / v 3) (v 2 / v 3)) ^ 7 / N ^ 4 ≤ M := by
    have e : product_weight D w S.δ0 v = P * w (delta_symbol_half D S.δ0 (v 1 / v 3) (v 2 / v 3)) ^ 7 / N ^ 4 := by
      simp only [product_weight, map_mul, map_pow, norm_times_unit, hP]
    rw [← e]
    refine le_trans ?_ (le_max_right _ _)
    have := Finset.le_sup (f := fun k => product_weight D w S.δ0 (v ∘ swap 0 k)) (Finset.mem_univ 0)
    simpa using this
  have hmax : ∀ x y : Γ, P * x ^ 7 / N ^ 4 ≤ M → P * y ^ 7 / N ^ 4 ≤ M →
      P * (max x y) ^ 7 / N ^ 4 ≤ M := by
    intro x y hx hy
    rcases max_choice x y with h | h <;> rw [h] <;> assumption
  have s_component : P * s ^ 7 / N ^ 4 ≤ M :=
    hmax _ _ (hmax _ _ power_bound_2 h_bound_m) (hmax _ _ ta (hmax _ _ tb matrix_product_identity_implication))
  have h_neg_symmetry_2 : ∀ z : F, derivative_ratio_valuation_dichotomy_main D (-z) = derivative_ratio_valuation_dichotomy_main D z := fun z => by simp [derivative_ratio_valuation_dichotomy_main, neg_div_neg_eq]
  have h_size_bound_15 : size D w S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3)) ≤ s := by
    unfold size
    rw [h_neg_symmetry_2, h_neg_symmetry_2]
    exact max_le ((neg_valuation_bound_valuation_monotone_map_permutation D w S.δ0 (by simpa using S.alpha_idempotent_on_projection) two _ _ ha0 corollary_Q).trans
      (max_le pair_element_le_s (max_le property_B_monotone_in_R valuation_sub_le_valuation_derivation_core))) (max_le property_B_monotone_in_R valuation_sub_le_valuation_derivation_core)
  have h_factor_nonzero : ∀ δ q, specific_cross_term D δ q v = submodule_x D δ q (-(v 1 / v 3)) (-(v 2 / v 3)) := by
    intro δ q
    simp only [specific_cross_term, neg_div]
  have h_bounded_poly : ∀ δ q, specific_cross_term D δ q (v ∘ swap 0 2) = submodule_x D δ q (-(v 1 / v 3)) (-(v 0 / v 3)) := by
    intro δ q
    simp only [specific_cross_term, Function.comp_apply, s1, s2, main_theorem_chain_2_main_implication_chains, neg_div]
  have hU := hA.2.2.2 K F D u hu S q0 q hB zero_character_bounded_denominator hq d (-(v 1 / v 3)) (-(v 0 / v 3))
    (neg_ne_zero.mpr ha0) (neg_ne_zero.mpr corollary_Q)
  have h_l1_norm_height : w (specific_cross_term D (S.δ d) (q d) (v ∘ swap 0 2) - specific_cross_term D S.δ0 q0 (v ∘ swap 0 2)) ≤ w 2 * s ^ 2 := by
    rw [h_bounded_poly, h_bounded_poly]
    exact hU.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h_size_bound_15 2))
  have hB0 : w (specific_cross_term D S.δ0 q0 (v ∘ swap 0 2)) ≤ s ^ 2 := by
    rw [h_bounded_poly]
    exact (valuation_bound_valuation_monotone_map_permutation_2 D w S.δ0 q0 zero_character_bounded_denominator.bound _ _).trans (pow_le_pow_left₀ zero_le h_size_bound_15 2)
  have t1 : ((swap 0 1 : Perm (Fin 4))) 1 = 0 := by decide
  have t2 : ((swap 0 1 : Perm (Fin 4))) 2 = 2 := by decide
  have bound_on_bind_one_pow_lie_lattice_entry_bounds : ((swap 0 1 : Perm (Fin 4))) 3 = 3 := by decide
  have threshold_k : specific_cross_term D S.δ0 q0 (u ∘ τ) = specific_cross_term D S.δ0 q0 (v ∘ swap 0 2) := by
    rw [h_bounded_poly]
    unfold specific_cross_term
    rw [c1, c2, matrix_divisibility_implies_subspace_preservation, neg_div, neg_div]
    exact symmetric_valuation_monotone_map_permutation D _ _ _ _
  have beta_r_times_V_b1_eq_M1_c_minus_a : specific_cross_term D S.δ0 q0 ((u ∘ τ) ∘ swap 0 1) = specific_cross_term D S.δ0 q0 v := by
    rw [h_factor_nonzero]
    unfold specific_cross_term
    simp only [Function.comp_apply, t1, t2, bound_on_bind_one_pow_lie_lattice_entry_bounds]
    rw [← Function.comp_apply (f := u) (g := τ), ← Function.comp_apply (f := u) (g := τ),
      ← Function.comp_apply (f := u) (g := τ), c0, c2, matrix_divisibility_implies_subspace_preservation, neg_div, neg_div]
    exact symmetric_valuation_monotone_map_permutation D _ _ _ _
  have hK := hA.2.2.1 K F D (u ∘ τ) (perm_invariant_valuation_monotone_map_permutation_3 D u hu τ) w S.δ0 q0 h2 S.alpha_idempotent_on_projection zero_character_bounded_denominator
  have h_eval_eq_sup : w ((u ∘ τ) 3) = norm_sup w (u ∘ τ) := by rw [matrix_divisibility_implies_subspace_preservation, h_witness_36, h_decomp_5]
  have hK' := (hK h_eval_eq_sup).2
  rw [threshold_k, beta_r_times_V_b1_eq_M1_c_minus_a, c0, c1, c2, matrix_divisibility_implies_subspace_preservation] at hK'
  have h_size_bound_12 : size D w S.δ0 (v 0 / v 3) (v 1 / v 3) ≤ s := by
    unfold size
    rw [antisymmetric_valuation_monotone_map_permutation_2, Valuation.map_neg]
    exact max_le pair_element_le_s (max_le valuation_sub_le_valuation_derivation_core property_B_monotone_in_R)
  have size_bound_2 : size D w S.δ0 (v 2 / v 3) (v 1 / v 3) ≤ s := by
    unfold size
    rw [antisymmetric_valuation_monotone_map_permutation_2, Valuation.map_neg]
    exact max_le w_pair_le_s (max_le sc property_B_monotone_in_R)
  have hKs : max (max (w (v 0) * size D w S.δ0 (v 0 / v 3) (v 1 / v 3))
      (w (v 2) * size D w S.δ0 (v 2 / v 3) (v 1 / v 3))) (w (v 3 * derivative_ratio_valuation_dichotomy_main D (v 1 / v 3))) ≤ N * s := by
    refine max_le (max_le ?_ ?_) ?_
    · rw [hw0]; exact mul_le_mul' le_rfl h_size_bound_12
    · rw [exists_lift_with_decomposition]; exact mul_le_mul' le_rfl size_bound_2
    · rw [map_mul, h_decomp_5]; exact mul_le_mul' le_rfl property_B_monotone_in_R
  have log_approx_bound := hK'.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hKs 2))
  have hG : weight_function_sum_of_ratios D (u ∘ τ) - weight_function_sum_of_ratios D v = 2 * (derivative_ratio_valuation_dichotomy_main D (v 1) - derivative_ratio_valuation_dichotomy_main D (v 0)) := by
    unfold weight_function_sum_of_ratios
    rw [c0, c1, c2, matrix_divisibility_implies_subspace_preservation, log_deriv_quotient_valuation_monotone_map_permutation D _ _ (h_v_ne_zero_2 2) (h_v_ne_zero_2 0),
      log_deriv_quotient_valuation_monotone_map_permutation D _ _ (h_v_ne_zero_2 1) (h_v_ne_zero_2 3), log_deriv_quotient_valuation_monotone_map_permutation D _ _ (h_v_ne_zero_2 0) (h_v_ne_zero_2 1),
      log_deriv_quotient_valuation_monotone_map_permutation D _ _ (h_v_ne_zero_2 2) (h_v_ne_zero_2 3)]
    ring
  have hL : w (derivative_ratio_valuation_dichotomy_main D (v 1) - derivative_ratio_valuation_dichotomy_main D (v 0)) ≤ s := by
    have e : derivative_ratio_valuation_dichotomy_main D (v 1) - derivative_ratio_valuation_dichotomy_main D (v 0) = derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) - derivative_ratio_valuation_dichotomy_main D (v 0 / v 3) := by
      rw [log_deriv_quotient_valuation_monotone_map_permutation D _ _ (h_v_ne_zero_2 1) (h_v_ne_zero_2 3), log_deriv_quotient_valuation_monotone_map_permutation D _ _ (h_v_ne_zero_2 0) (h_v_ne_zero_2 3)]
      ring
    rw [e]
    exact (Valuation.map_sub _ _ _).trans (max_le property_B_monotone_in_R valuation_sub_le_valuation_derivation_core)
  have final : ∀ Y : F, w Y ≤ w 2 * s ^ 2 / N → valuation_lt_r w u Y ≤ w 2 ^ 49 * bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w S.δ0 u := by
    intro Y hY
    rw [h_matrix_eq]
    unfold valuation_lt_r
    rw [H_product_rule, ← cons_le_sum_pairs]
    have ratio_bilinear_derivation_difference : w ((∏ i, v i) ^ 2 * Y ^ 7 / v 0) = P ^ 2 * w Y ^ 7 / N := by
      simp only [map_mul, map_pow, Valuation.map_div, hw0, hP]
    rw [ratio_bilinear_derivation_difference]
    have bounded_rational_projection_from_linear_map : P ^ 2 * (w 2 * s ^ 2 / N) ^ 7 / N = w 2 ^ 7 * (P * s ^ 7 / N ^ 4) ^ 2 := by
      field_simp
    calc (P ^ 2 * w Y ^ 7 / N) ^ 7 ≤ (P ^ 2 * (w 2 * s ^ 2 / N) ^ 7 / N) ^ 7 :=
          pow_le_pow_left₀ zero_le (div_le_div_of_nonneg_right
            (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hY 7)) zero_le) 7
      _ = w 2 ^ 49 * (P * s ^ 7 / N ^ 4) ^ 14 := by rw [bounded_rational_projection_from_linear_map, mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ w 2 ^ 49 * M ^ 14 := mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le s_component 14)
  refine final _ ?_
  have fiber_product_construction : specific_cross_term D S.δ0 q0 v / v 0 - (v 0 * specific_cross_term D (S.δ d) (q d) (v ∘ swap 0 2) / v 2 ^ 2 +
      derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) * weight_function_sum_of_ratios D v / v 2) =
      (v 0 ^ 2 * specific_cross_term D S.δ0 q0 (v ∘ swap 0 2) + v 2 ^ 2 * specific_cross_term D S.δ0 q0 v -
        v 2 * v 0 * derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) * weight_function_sum_of_ratios D (u ∘ τ)) / (v 0 * v 2 ^ 2) -
      (specific_cross_term D (S.δ d) (q d) (v ∘ swap 0 2) - specific_cross_term D S.δ0 q0 (v ∘ swap 0 2)) * v 0 / v 2 ^ 2 -
      2 * v 0 * specific_cross_term D S.δ0 q0 (v ∘ swap 0 2) / v 2 ^ 2 +
      derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) * (weight_function_sum_of_ratios D (u ∘ τ) - weight_function_sum_of_ratios D v) / v 2 := by
    have := h_v_ne_zero_2 0
    have := h_v_ne_zero_2 2
    field_simp
    ring
  rw [fiber_product_construction]
  have product_le_c_m_sq_both_le_m : w ((v 0 ^ 2 * specific_cross_term D S.δ0 q0 (v ∘ swap 0 2) + v 2 ^ 2 * specific_cross_term D S.δ0 q0 v -
      v 2 * v 0 * derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) * weight_function_sum_of_ratios D (u ∘ τ)) / (v 0 * v 2 ^ 2)) ≤ w 2 * s ^ 2 / N := by
    rw [Valuation.map_div, map_mul, map_pow, hw0, exists_lift_with_decomposition]
    calc _ ≤ w 2 * (N * s) ^ 2 / (N * N ^ 2) := div_le_div_of_nonneg_right log_approx_bound zero_le
      _ = _ := by field_simp
  have product_le_c_m_sq_one_le_cm : w ((specific_cross_term D (S.δ d) (q d) (v ∘ swap 0 2) - specific_cross_term D S.δ0 q0 (v ∘ swap 0 2)) * v 0 / v 2 ^ 2)
      ≤ w 2 * s ^ 2 / N := by
    rw [Valuation.map_div, map_mul, map_pow, hw0, exists_lift_with_decomposition]
    calc _ ≤ w 2 * s ^ 2 * N / N ^ 2 := div_le_div_of_nonneg_right (mul_le_mul' h_l1_norm_height le_rfl) zero_le
      _ = _ := by field_simp
  have product_le_c_m_sq_one_le_cm_sym : w (2 * v 0 * specific_cross_term D S.δ0 q0 (v ∘ swap 0 2) / v 2 ^ 2) ≤ w 2 * s ^ 2 / N := by
    rw [Valuation.map_div, map_mul, map_mul, map_pow, hw0, exists_lift_with_decomposition]
    calc _ ≤ w 2 * N * s ^ 2 / N ^ 2 := div_le_div_of_nonneg_right (mul_le_mul' le_rfl hB0) zero_le
      _ = _ := by field_simp
  have scaled_product_le_c_m_sq_c_le_one : w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) * (weight_function_sum_of_ratios D (u ∘ τ) - weight_function_sum_of_ratios D v) / v 2) ≤ w 2 * s ^ 2 / N := by
    rw [hG, Valuation.map_div, map_mul, map_mul, exists_lift_with_decomposition]
    calc _ ≤ s * (w 2 * s) / N :=
          div_le_div_of_nonneg_right (mul_le_mul' property_B_monotone_in_R (mul_le_mul' le_rfl hL)) zero_le
      _ = _ := by field_simp
  exact (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_sub _ _ _).trans
    (max_le ((Valuation.map_sub _ _ _).trans (max_le product_le_c_m_sq_both_le_m product_le_c_m_sq_one_le_cm)) product_le_c_m_sq_one_le_cm_sym)) scaled_product_le_c_m_sq_c_le_one)

theorem log_deriv_quotient_v2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    derivative_ratio_valuation_dichotomy_main D (x / y) = derivative_ratio_valuation_dichotomy_main D x - derivative_ratio_valuation_dichotomy_main D y := by
  obtain ⟨z, rfl⟩ : ∃ z, x = z * y := ⟨x / y, by field_simp⟩
  have hz : z ≠ 0 := by rintro rfl; simp at hx
  rw [mul_div_cancel_right₀ z hy]
  unfold derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem log_deriv_neg_valuation_monotone_map_permutation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : derivative_ratio_valuation_dichotomy_main D (-x) = derivative_ratio_valuation_dichotomy_main D x := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [map_neg, neg_div_neg_eq]

theorem symm_valuation_monotone_map_permutation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g h : F) : submodule_x D δ q g h = submodule_x D δ q h g := by
  unfold submodule_x delta_symbol_half symbol
  ring

theorem antisymm_valuation_monotone_map_permutation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : delta_symbol_half D δ h g = -delta_symbol_half D δ g h := by
  unfold delta_symbol_half symbol
  ring

theorem neg_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hδ : approximation_sequence 2 w δ)
    (h2 : w 2 ≠ 0) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    w (delta_symbol_half D δ (-x) (-y)) ≤ max (w (delta_symbol_half D δ x y)) (max (w (derivative_ratio_valuation_dichotomy_main D x)) (w (derivative_ratio_valuation_dichotomy_main D y))) := by
  have h0 : δ 0 = 0 := by
    have h := hδ.add 0 0
    rw [add_zero, map_zero, max_self, mul_zero] at h
    have h' := (Valuation.zero_iff w).mp (le_antisymm h zero_le)
    linear_combination -h'
  have hex : ∀ g : F, g ≠ 0 → w ((δ (-g) + δ g) / (2 * g)) ≤ 1 := by
    intro g hg
    have h := hδ.add g (-g)
    rw [add_neg_cancel, h0, Valuation.map_neg, max_self] at h
    have hw : 0 < w 2 * w g :=
      lt_of_le_of_ne zero_le (Ne.symm (mul_ne_zero h2 ((Valuation.ne_zero_iff w).mpr hg)))
    rw [map_div₀, map_mul, div_le_one₀ hw]
    calc w (δ (-g) + δ g) = w (0 - δ g - δ (-g)) := by
          rw [← Valuation.map_neg]; congr 1; ring
      _ ≤ _ := by simpa using h
  have fiber_product_construction : delta_symbol_half D δ (-x) (-y) = delta_symbol_half D δ x y - (δ (-x) + δ x) / (2 * x) * derivative_ratio_valuation_dichotomy_main D y +
      (δ (-y) + δ y) / (2 * y) * derivative_ratio_valuation_dichotomy_main D x := by
    unfold delta_symbol_half symbol derivative_ratio_valuation_dichotomy_main
    rw [map_neg D x, map_neg D y]
    field_simp
    ring
  rw [fiber_product_construction]
  refine (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_sub _ _ _).trans
    (max_le (le_max_left _ _) ?_)) ?_)
  · rw [map_mul]
    exact (mul_le_of_le_one_left' (hex x hx)).trans (le_max_of_le_right (le_max_right _ _))
  · rw [map_mul]
    exact (mul_le_of_le_one_left' (hex y hy)).trans (le_max_of_le_right (le_max_left _ _))

theorem sq_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hq : ∀ g, w (q g) ≤ w g ^ 2)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : w (submodule_x D δ q g h) ≤ size D w δ g h ^ 2 := by
  have integral_valued_implies_bounded_denominator : ∀ x : F, x ≠ 0 → w (q x / x ^ 2) ≤ 1 := fun x hx => by
    rw [map_div₀, map_pow, div_le_one₀ (lt_of_le_of_ne zero_le
      (Ne.symm (pow_ne_zero 2 ((Valuation.ne_zero_iff w).mpr hx))))]
    exact hq x
  have a1 : w (delta_symbol_half D δ g h) ≤ size D w δ g h := le_max_left _ _
  have a2 : w (derivative_ratio_valuation_dichotomy_main D g) ≤ size D w δ g h := le_max_of_le_right (le_max_left _ _)
  have a3 : w (derivative_ratio_valuation_dichotomy_main D h) ≤ size D w δ g h := le_max_of_le_right (le_max_right _ _)
  unfold submodule_x
  refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_
  · rw [map_pow]; exact pow_le_pow_left₀ zero_le a1 2
  · rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left' (integral_valued_implies_bounded_denominator g hg)).trans (pow_le_pow_left₀ zero_le a3 2)
  · rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left' (integral_valued_implies_bounded_denominator h hh)).trans (pow_le_pow_left₀ zero_le a2 2)
  · rw [map_mul, sq]; exact mul_le_mul' a2 a3

theorem perm_invariant_valuation_monotone_map_permutation_3_2 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (π : Perm (Fin 4)) : norm_sup w (u ∘ π) = norm_sup w u := by
  unfold norm_sup
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (π i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ π) i)) (Finset.mem_univ (π.symm i))
    simpa using this

theorem pp_perm_reindex_valuation_monotone_map_permutation_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (π : Perm (Fin 4))
    (i j : Fin 4) : pp D w (u ∘ π) i j = pp D w u (π i) (π j) := by
  unfold pp
  rw [perm_invariant_valuation_monotone_map_permutation_3_2]
  rfl

theorem perm_invariant_valuation_monotone_map_permutation_5 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (π : Perm (Fin 4)) :
    pair_sup D w (u ∘ π) = pair_sup D w u := by
  unfold bounded_height_framework.valuation_dichotomy_main.pair_sup
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [pp_perm_reindex_valuation_monotone_map_permutation_4]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (π c.1, π c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ π) c.1 c.2)
      (Finset.mem_univ (π.symm c.1, π.symm c.2))
    simpa [pp_perm_reindex_valuation_monotone_map_permutation_4] using this

theorem pp_symm_valuation_monotone_map_permutation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (i j : Fin 4) : pp D w u i j = pp D w u j i := by
  unfold pp
  rw [log_deriv_quotient_v2 D (hu i) (hu j), log_deriv_quotient_v2 D (hu j) (hu i),
    show u j * u i * (derivative_ratio_valuation_dichotomy_main D (u j) - derivative_ratio_valuation_dichotomy_main D (u i)) ^ 7 =
      -(u i * u j * (derivative_ratio_valuation_dichotomy_main D (u i) - derivative_ratio_valuation_dichotomy_main D (u j)) ^ 7) by ring, Valuation.map_neg]

theorem perm_invariant_valuation_monotone_map_permutation_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {u : Fin 4 → F} (hu : sub_equiv_inductive D u) (π : Perm (Fin 4)) :
    sub_equiv_inductive D (u ∘ π) where
  eq := (Equiv.sum_comp π u).trans hu.eq
  ne i := hu.ne _
  off i j h := hu.off _ _ (π.injective.ne h)
  coprime_quadruple_derivative_nonzero := by
    obtain ⟨i, j, h⟩ := hu.coprime_quadruple_derivative_nonzero
    exact ⟨π.symm i, π.symm j, by simpa using h⟩

theorem pp_pairing_decomposition {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (boolean_component_weight : ∀ i, v i ≠ 0)
    (ρ : Perm (Fin 4)) (hρ : ρ 0 = 0) (X : Γ) (h : cross_pair_norm D w (v ∘ ρ) < X) :
    (pp D w v 0 1 < X ∧ pp D w v 2 3 < X) ∨ (pp D w v 0 2 < X ∧ pp D w v 1 3 < X) ∨
      (pp D w v 0 3 < X ∧ pp D w v 1 2 < X) := by
  unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm at h
  rw [max_lt_iff, pp_perm_reindex_valuation_monotone_map_permutation_4, pp_perm_reindex_valuation_monotone_map_permutation_4, hρ] at h
  have key : ∀ x y z : Fin 4, x ≠ 0 → y ≠ 0 → z ≠ 0 → x ≠ y → x ≠ z → y ≠ z →
      (x = 1 ∧ (y = 2 ∧ z = 3 ∨ y = 3 ∧ z = 2)) ∨ (x = 2 ∧ (y = 1 ∧ z = 3 ∨ y = 3 ∧ z = 1)) ∨
      (x = 3 ∧ (y = 1 ∧ z = 2 ∨ y = 2 ∧ z = 1)) := by
    intro x y z; fin_cases x <;> fin_cases y <;> fin_cases z <;> simp
  have hi : ∀ a b : Fin 4, a ≠ b → ρ a ≠ ρ b := fun a b hab => ρ.injective.ne hab
  have n0 : ∀ a : Fin 4, a ≠ 0 → ρ a ≠ 0 := fun a ha => by rw [← hρ]; exact hi a 0 ha
  have s := pp_symm_valuation_monotone_map_permutation D w v boolean_component_weight
  rcases key (ρ 1) (ρ 2) (ρ 3) (n0 1 (by simp)) (n0 2 (by simp)) (n0 3 (by simp))
    (hi 1 2 (by simp)) (hi 1 3 (by simp)) (hi 2 3 (by simp)) with
    ⟨e1, ⟨e2, ratio_bilinear_derivation_difference⟩ | ⟨e2, ratio_bilinear_derivation_difference⟩⟩ | ⟨e1, ⟨e2, ratio_bilinear_derivation_difference⟩ | ⟨e2, ratio_bilinear_derivation_difference⟩⟩ | ⟨e1, ⟨e2, ratio_bilinear_derivation_difference⟩ | ⟨e2, ratio_bilinear_derivation_difference⟩⟩ <;>
    rw [e1, e2, ratio_bilinear_derivation_difference] at h
  · exact Or.inl h
  · exact Or.inl ⟨h.1, by rw [s]; exact h.2⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inl ⟨h.1, by rw [s]; exact h.2⟩)
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inr ⟨h.1, by rw [s]; exact h.2⟩)

theorem pow14_bound (hS : nonzero_symmetric_valuation) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (b : Fin 4 → F) (hb : sub_equiv_inductive D b)
    (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1) (hδ : approximation_sequence 2 w δ) (hq : q_add_mul_structure w δ q)
    (hz : cross_pair_norm D w b < pair_sup D w b) (h0 : w (b 0) = norm_sup w b) (height_zero_one_bound : w (b 0 + b 1) = norm_sup w b)
    (h23 : max (w (b 2)) (w (b 3)) = norm_sup w b) :
    pair_sup D w b ^ 14 ≤ total_rank_sum D w δ b ∧ product_weight D w δ b ^ 14 ≤ total_rank_sum D w δ b := by
  have kernel_nonzero_3 : norm_sup w b ≠ 0 := by rw [← h0]; exact (Valuation.ne_zero_iff w).mpr (hb.ne 0)
  have h1 : w (b 1) ≤ norm_sup w b := Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 1)
  have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio w b = 1 := by
    unfold min_pair_ratio; rw [h0, max_eq_left h1, h23, min_self, div_self kernel_nonzero_3]
  have box_extension_bound : ¬ witt_congruence_pair D w b := fun h => absurd h.2.1 (by rw [height_zero_one_bound]; exact not_lt.mpr h1)
  have hjs : bounded_height_framework.valuation_dichotomy_main.case_bound D w δ b = product_weight D w δ b := by
    unfold bounded_height_framework.valuation_dichotomy_main.case_bound; rw [if_neg box_extension_bound, if_pos h0]
  rw [(hS K F D b hb w δ q h2 hδ hq).2.2 hz]
  unfold bounded_height_framework.valuation_dichotomy_main.key_bound
  rw [hjs, eval2_homogeneous_scaling_compatible_embedding_lifting, height_zero_one_bound, div_self kernel_nonzero_3]
  simp only [one_pow, one_mul, div_one]
  constructor
  · refine le_max_of_le_left (le_max_of_le_right (le_of_eq ?_))
    rw [← pow_mul]
  · exact le_max_of_le_right (le_max_right _ _)

theorem product_valuation_bound_valuation_monotone_map_permutation {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (cons_le_sum_pairs : v 0 ≠ 0) (T : Γ) (hT : w (v 0) = T) (i j : Fin 4) (e c : F) (R : Γ)
    (H_product_rule : (∏ k, v k) ^ 2 = (v i * v j) ^ 2 * v 0 ^ 4 * c) (hc : w c ≤ 1)
    (hR : (w (v i * v j * e ^ 7) / T ^ 2) ^ 14 ≤ R) :
    (w (∏ k, v k) ^ 2 * (w e ^ 2 / T) ^ 7 / T) ^ 7 ≤ R := by
  rw [← hT] at hR ⊢
  have h1 : w (∏ k, v k) ^ 2 * (w e ^ 2 / w (v 0)) ^ 7 / w (v 0) =
      (w (v i * v j * e ^ 7) / w (v 0) ^ 2) ^ 2 * w c := by
    have : (∏ k, v k) ^ 2 * (e ^ 2 / v 0) ^ 7 / v 0 = (v i * v j * e ^ 7 / v 0 ^ 2) ^ 2 * c := by
      rw [H_product_rule]; field_simp; try ring
    simpa only [map_mul, map_pow, map_div₀] using congrArg w this
  rw [h1]
  refine le_trans ?_ hR
  rw [show (14 : ℕ) = 2 * 7 from rfl, pow_mul]
  exact pow_le_pow_left₀ zero_le (mul_le_of_le_one_right' hc) 7

theorem product_valuation_bound_simplified {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (cons_le_sum_pairs : v 0 ≠ 0) (T : Γ) (hT : w (v 0) = T) (e : F) (R : Γ)
    (hR : (w ((∏ k, v k) * e ^ 7) / T ^ 4) ^ 14 ≤ R) :
    (w (∏ k, v k) ^ 2 * (w e ^ 2 / T) ^ 7 / T) ^ 7 ≤ R := by
  rw [← hT] at hR ⊢
  have h1 : w (∏ k, v k) ^ 2 * (w e ^ 2 / w (v 0)) ^ 7 / w (v 0) =
      (w ((∏ k, v k) * e ^ 7) / w (v 0) ^ 4) ^ 2 := by
    have : (∏ k, v k) ^ 2 * (e ^ 2 / v 0) ^ 7 / v 0 = ((∏ k, v k) * e ^ 7 / v 0 ^ 4) ^ 2 := by
      field_simp; try ring
    simpa only [map_mul, map_pow, map_div₀] using congrArg w this
  rw [h1, ← pow_mul]
  exact hR

theorem valuation_bound_monotone_valuation_monotone_map_permutation (W T R a b : Γ) (hab : a ≤ b)
    (hb : (W ^ 2 * (b ^ 2 / T) ^ 7 / T) ^ 7 ≤ R) : (W ^ 2 * (a ^ 2 / T) ^ 7 / T) ^ 7 ≤ R := by
  refine le_trans ?_ hb
  refine pow_le_pow_left₀ zero_le (div_le_div_of_nonneg_right (mul_le_mul_right
    (pow_le_pow_left₀ zero_le (div_le_div_of_nonneg_right (pow_le_pow_left₀ zero_le hab 2)
    zero_le) 7) _) zero_le) 7

theorem valuation_bound_max (W T R a b : Γ) (ha : (W ^ 2 * (a ^ 2 / T) ^ 7 / T) ^ 7 ≤ R)
    (hb : (W ^ 2 * (b ^ 2 / T) ^ 7 / T) ^ 7 ≤ R) :
    (W ^ 2 * (max a b ^ 2 / T) ^ 7 / T) ^ 7 ≤ R := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; exact hb
  · rw [max_eq_left h]; exact ha

theorem valuation_bound_valuation_monotone_map_permutation_3 (hA : polynomial_data_structure) (hS : nonzero_symmetric_valuation) (hN : permutation_existence_and_bound) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, alg_indep_data_algebraic_independence_bounding S t) (zero_character_bounded_denominator : q_add_mul_structure S.base_valuation S.δ0 q0) (hq : ∀ d, q_add_mul_structure (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : (∀ i, ¬ witt_congruence_pair D (S.w d) (good_tuple_drop i (u ∘ σ)))) (h0 : (S.w d) ((u ∘ σ) 0) < norm_sup (S.w d) (u ∘ σ)) (h2 : (S.w d) ((u ∘ σ) 2) = norm_sup (S.w d) (u ∘ σ)) (h3 : (S.w d) ((u ∘ σ) 3) = norm_sup (S.w d) (u ∘ σ))
    (h_coeff_eq_9 : (∀ i, ¬ witt_congruence_pair D S.base_valuation (good_tuple_drop i (u ∘ σ)))) (k_nonneg : S.base_valuation ((u ∘ σ) 0) = norm_sup S.base_valuation (u ∘ σ)) (h2' : S.base_valuation ((u ∘ σ) 2) = norm_sup S.base_valuation (u ∘ σ)) (h_g3_fixed : S.base_valuation ((u ∘ σ) 3) = norm_sup S.base_valuation (u ∘ σ))
    (hz : exists_small_pair D S.base_valuation u) :
    valuation_lt_r S.base_valuation u ((specific_cross_term D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) -
      ((u ∘ σ) 0 * specific_cross_term D (S.δ d) (q d) ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
      derivative_ratio_valuation_dichotomy_main D ((u ∘ σ) 1 / (u ∘ σ) 3) * weight_function_sum_of_ratios D (u ∘ σ) / (u ∘ σ) 2)) ≤ S.base_valuation 2 ^ 49 * total_rank_sum D S.base_valuation S.δ0 u := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have exists_lift_with_decomposition : S.base_valuation 2 < 1 := by simpa using S.small
  have left_factor_ne_zero : S.base_valuation 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have boolean_component_weight : sub_equiv_inductive D (u ∘ σ) := perm_invariant_valuation_monotone_map_permutation_4 D hu σ
  have cover_by_balls := hS K F D u hu S.base_valuation S.δ0 q0 exists_lift_with_decomposition S.alpha_idempotent_on_projection zero_character_bounded_denominator
  have total_rank_sum_eq : total_rank_sum D S.base_valuation S.δ0 (u ∘ σ) = total_rank_sum D S.base_valuation S.δ0 u := cover_by_balls.2.1 σ
  have poly_range_eq_3 : pair_sup D S.base_valuation (u ∘ σ) = pair_sup D S.base_valuation u := perm_invariant_valuation_monotone_map_permutation_5 D S.base_valuation u σ
  have norm_sq_eq_x : ∀ E, valuation_lt_r S.base_valuation u E =
      (S.base_valuation (∏ i, (u ∘ σ) i) ^ 2 * S.base_valuation E ^ 7 / S.base_valuation ((u ∘ σ) 0)) ^ 7 := by
    intro E
    have hp : ∏ i, (u ∘ σ) i = ∏ i, u i := Equiv.prod_comp σ u
    have h0 : (u ∘ σ) 0 = u 0 := by simp [hσ]
    unfold valuation_lt_r
    rw [hp, h0, map_div₀, map_mul, map_pow, map_pow]
  have h_valuation_le_x_sq : ∃ ρ : Perm (Fin 4), ρ 0 = 0 ∧ cross_pair_norm D S.base_valuation ((u ∘ σ) ∘ ρ) < pair_sup D S.base_valuation (u ∘ σ) := by
    obtain ⟨i, hi⟩ := hz
    refine ⟨σ.symm * Equiv.swap 1 i.succ, ?_, ?_⟩
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by simp)
        (Fin.succ_ne_zero i).symm, Equiv.symm_apply_eq, hσ]
    · have e : (u ∘ σ) ∘ ⇑(σ.symm * Equiv.swap 1 i.succ) = good_tuple_drop i u := by
        funext j; simp [good_tuple_drop]
      rw [e, poly_range_eq_3]; exact hi
  rw [norm_sq_eq_x, ← total_rank_sum_eq]
  clear norm_sq_eq_x total_rank_sum_eq poly_range_eq_3 hz
  set v := u ∘ σ with h_val_lt_one_12
  clear_value v
  have h_v_ne_zero_2 := boolean_component_weight.ne
  have h_span_eq_germ_submodule := hS K F D v boolean_component_weight S.base_valuation S.δ0 q0 exists_lift_with_decomposition S.alpha_idempotent_on_projection zero_character_bounded_denominator
  have h_swap_eval : Equiv.swap (0 : Fin 4) 2 1 = 1 := by
    simp only [Equiv.swap_apply_def]; try simp
  have opaque_main_result_with_many_hypotheses_antisymmetric_forms_and : Equiv.swap (0 : Fin 4) 2 2 = 0 := by
    simp only [Equiv.swap_apply_def]; try simp
  have double_swap_eval : Equiv.swap (0 : Fin 4) 2 3 = 3 := by
    simp only [Equiv.swap_apply_def]; try simp
  have h_sqrt_nonneg : Equiv.swap (0 : Fin 4) 2 0 = 2 := by
    simp only [Equiv.swap_apply_def]; try simp
  simp only [specific_cross_term, weight_function_sum_of_ratios, Function.comp_apply, h_swap_eval, opaque_main_result_with_many_hypotheses_antisymmetric_forms_and, double_swap_eval]
  set T := norm_sup S.base_valuation v with hT
  have type_nonempty : T ≠ 0 := by rw [← k_nonneg]; exact (Valuation.ne_zero_iff _).mpr (h_v_ne_zero_2 0)
  have h_t_pos_2 : 0 < T := lt_of_le_of_ne zero_le (Ne.symm type_nonempty)
  have hv1 : S.base_valuation (v 1) ≤ T := Finset.le_sup (f := fun i => S.base_valuation (v i)) (Finset.mem_univ 1)
  have hsum : v 0 + v 1 + v 2 + v 3 = 0 := by have := boolean_component_weight.eq; rwa [Fin.sum_univ_four] at this
  set π : Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 0 2 with hπ
  have p0 : π 0 = 2 := by rw [hπ]; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; try simp
  have p1 : π 1 = 0 := by rw [hπ]; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; try simp
  have p2 : π 2 = 1 := by rw [hπ]; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; try simp
  have two_pow_le_ack_three : π 3 = 3 := by rw [hπ]; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; try simp
  have ha : sub_equiv_inductive D (v ∘ π) := perm_invariant_valuation_monotone_map_permutation_4 D boolean_component_weight π
  have analytic_equiv_property_implication : S.base_valuation ((v ∘ π) 3) = norm_sup S.base_valuation (v ∘ π) := by
    rw [perm_invariant_valuation_monotone_map_permutation_3_2, Function.comp_apply, two_pow_le_ack_three]; exact h_g3_fixed
  have h_swap_zero_one : Equiv.swap (0 : Fin 4) 1 0 = 1 := by
    simp only [Equiv.swap_apply_def]; try simp
  have swap_zero_one : Equiv.swap (0 : Fin 4) 1 1 = 0 := by
    simp only [Equiv.swap_apply_def]; try simp
  have h_swap_eq : Equiv.swap (0 : Fin 4) 1 2 = 2 := by
    simp only [Equiv.swap_apply_def]; try simp
  have h_swap_eq_2 : Equiv.swap (0 : Fin 4) 1 3 = 3 := by
    simp only [Equiv.swap_apply_def]; try simp
  obtain ⟨hK0, hK1⟩ := hA.2.2.1 K F D (v ∘ π) ha S.base_valuation S.δ0 q0 exists_lift_with_decomposition S.alpha_idempotent_on_projection zero_character_bounded_denominator analytic_equiv_property_implication
  simp only [specific_cross_term, weight_function_sum_of_ratios, Function.comp_apply, p0, p1, p2, two_pow_le_ack_three, h_swap_zero_one, swap_zero_one, h_swap_eq, h_swap_eq_2] at hK0 hK1
  rw [symm_valuation_monotone_map_permutation D S.δ0 q0 (-v 0 / v 3),
    symm_valuation_monotone_map_permutation D S.δ0 q0 (-v 2 / v 3)] at hK1
  have h_cubic_bound_5 : -v 1 / v 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (h_v_ne_zero_2 1)) (h_v_ne_zero_2 3)
  have p0_ne_p3 : -v 0 / v 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (h_v_ne_zero_2 0)) (h_v_ne_zero_2 3)
  have hU := hA.2.2.2 K F D u hu S q0 q hB zero_character_bounded_denominator hq d (-v 1 / v 3) (-v 0 / v 3) h_cubic_bound_5 p0_ne_p3
  have hBs := sq_bound D S.base_valuation S.δ0 q0 zero_character_bounded_denominator.bound h_cubic_bound_5 p0_ne_p3
  have fiber_product_construction : submodule_x D S.δ0 q0 (-v 1 / v 3) (-v 2 / v 3) / v 0 -
      (v 0 * submodule_x D (S.δ d) (q d) (-v 1 / v 3) (-v 0 / v 3) / v 2 ^ 2 +
        derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) * (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1) + derivative_ratio_valuation_dichotomy_main D (v 2 / v 3)) / v 2) =
      (v 0 ^ 2 * submodule_x D S.δ0 q0 (-v 1 / v 3) (-v 0 / v 3) +
          v 2 ^ 2 * submodule_x D S.δ0 q0 (-v 1 / v 3) (-v 2 / v 3) -
          v 2 * v 0 * derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) * (derivative_ratio_valuation_dichotomy_main D (v 2 / v 0) + derivative_ratio_valuation_dichotomy_main D (v 1 / v 3))) /
        (v 0 * v 2 ^ 2) -
      v 0 * (submodule_x D (S.δ d) (q d) (-v 1 / v 3) (-v 0 / v 3) -
        submodule_x D S.δ0 q0 (-v 1 / v 3) (-v 0 / v 3)) / v 2 ^ 2 -
      2 * (v 0 * submodule_x D S.δ0 q0 (-v 1 / v 3) (-v 0 / v 3) / v 2 ^ 2) +
      2 * (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) * derivative_ratio_valuation_dichotomy_main D (v 1 / v 0) / v 2) := by
    have cons_le_sum_pairs := h_v_ne_zero_2 0
    have h_one := h_v_ne_zero_2 1
    have global_presentation_existence_conjecture_trivial := h_v_ne_zero_2 2
    have h_projection := h_v_ne_zero_2 3
    rw [log_deriv_quotient_v2 D (h_v_ne_zero_2 1) (h_v_ne_zero_2 3), log_deriv_quotient_v2 D (h_v_ne_zero_2 0) (h_v_ne_zero_2 1),
      log_deriv_quotient_v2 D (h_v_ne_zero_2 2) (h_v_ne_zero_2 3), log_deriv_quotient_v2 D (h_v_ne_zero_2 2) (h_v_ne_zero_2 0),
      log_deriv_quotient_v2 D (h_v_ne_zero_2 1) (h_v_ne_zero_2 0)]
    field_simp
    ring
  rw [fiber_product_construction, k_nonneg]
  set s1 := size D S.base_valuation S.δ0 (v 0 / v 3) (v 1 / v 3) with hs1
  set s2 := size D S.base_valuation S.δ0 (v 2 / v 3) (v 1 / v 3) with pfaffian_as_determinant_of_submatrix
  set algebra_tower_analytic_eval := size D S.base_valuation S.δ0 (-v 1 / v 3) (-v 0 / v 3) with h_pow_le_pow_three
  set Y := max (max s1 s2) (max algebra_tower_analytic_eval (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (v 1 / v 0)))) with hY
  have h_linear_sum_pos : S.base_valuation (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) ≤ s1 := le_max_of_le_right (le_max_right _ _)
  have h_kronecker_bound_5 : S.base_valuation (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) ≤ Y := h_linear_sum_pos.trans (le_max_of_le_left (le_max_left _ _))
  have h_eval_le_y : algebra_tower_analytic_eval ≤ Y := le_max_of_le_right (le_max_left _ _)
  have h_delta_bound_16 : S.base_valuation (derivative_ratio_valuation_dichotomy_main D (v 1 / v 0)) ≤ Y := le_max_of_le_right (le_max_right _ _)
  have hG : S.base_valuation ((v 0 ^ 2 * submodule_x D S.δ0 q0 (-v 1 / v 3) (-v 0 / v 3) +
          v 2 ^ 2 * submodule_x D S.δ0 q0 (-v 1 / v 3) (-v 2 / v 3) -
          v 2 * v 0 * derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) * (derivative_ratio_valuation_dichotomy_main D (v 2 / v 0) + derivative_ratio_valuation_dichotomy_main D (v 1 / v 3))) /
        (v 0 * v 2 ^ 2) -
      v 0 * (submodule_x D (S.δ d) (q d) (-v 1 / v 3) (-v 0 / v 3) -
        submodule_x D S.δ0 q0 (-v 1 / v 3) (-v 0 / v 3)) / v 2 ^ 2 -
      2 * (v 0 * submodule_x D S.δ0 q0 (-v 1 / v 3) (-v 0 / v 3) / v 2 ^ 2) +
      2 * (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) * derivative_ratio_valuation_dichotomy_main D (v 1 / v 0) / v 2)) ≤ S.base_valuation 2 * (Y ^ 2 / T) := by
    refine Valuation.map_add_le _ (Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_) ?_
    · have hM : max (max (S.base_valuation (v 0) * s1) (S.base_valuation (v 2) * s2))
          (S.base_valuation (v 3 * derivative_ratio_valuation_dichotomy_main D (v 1 / v 3))) ≤ T * Y := by
        rw [map_mul, k_nonneg, h2', h_g3_fixed]
        refine max_le (max_le ?_ ?_) ?_
        · exact mul_le_mul_right (le_max_of_le_left (le_max_left _ _)) T
        · exact mul_le_mul_right (le_max_of_le_left (le_max_right _ _)) T
        · exact mul_le_mul_right h_kronecker_bound_5 T
      rw [map_div₀, map_mul, map_pow, k_nonneg, h2']
      calc _ ≤ S.base_valuation 2 * (T * Y) ^ 2 / (T * T ^ 2) :=
            div_le_div_of_nonneg_right (hK1.trans (mul_le_mul_right
              (pow_le_pow_left₀ zero_le hM 2) _)) zero_le
        _ = S.base_valuation 2 * (Y ^ 2 / T) := by field_simp; try ring
    · rw [map_div₀, map_mul, map_pow, k_nonneg, h2']
      calc _ ≤ T * (S.base_valuation 2 * Y ^ 2) / T ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_right (hU.trans (mul_le_mul_right
              (pow_le_pow_left₀ zero_le h_eval_le_y 2) _)) T) zero_le
        _ = S.base_valuation 2 * (Y ^ 2 / T) := by field_simp; try ring
    · rw [map_mul, map_div₀, map_mul, map_pow, k_nonneg, h2']
      calc _ ≤ S.base_valuation 2 * (T * Y ^ 2 / T ^ 2) :=
            mul_le_mul_right (div_le_div_of_nonneg_right (mul_le_mul_right
              (hBs.trans (pow_le_pow_left₀ zero_le h_eval_le_y 2)) T) zero_le) _
        _ = S.base_valuation 2 * (Y ^ 2 / T) := by field_simp; try ring
    · rw [map_mul, map_div₀, map_mul, h2']
      calc _ ≤ S.base_valuation 2 * (Y * Y / T) :=
            mul_le_mul_right (div_le_div_of_nonneg_right (mul_le_mul' h_kronecker_bound_5 h_delta_bound_16) zero_le) _
        _ = S.base_valuation 2 * (Y ^ 2 / T) := by rw [sq]
  refine le_trans (pow_le_pow_left₀ zero_le (div_le_div_of_nonneg_right
    (mul_le_mul_right (pow_le_pow_left₀ zero_le hG 7) _) zero_le) 7) ?_
  have h_power_shift_3 : (S.base_valuation (∏ i, v i) ^ 2 * (S.base_valuation 2 * (Y ^ 2 / T)) ^ 7 / T) ^ 7 =
      S.base_valuation 2 ^ 49 * (S.base_valuation (∏ i, v i) ^ 2 * (Y ^ 2 / T) ^ 7 / T) ^ 7 := by field_simp; try ring
  rw [h_power_shift_3]
  refine mul_le_mul_right ?_ _
  set analytic_function_properties := delta_symbol_half D S.δ0 (v 0 / v 3) (v 1 / v 3) with hJ1
  set majorant_and_smoothness := delta_symbol_half D S.δ0 (v 2 / v 3) (v 1 / v 3) with hJ2
  have hpp := pp_symm_valuation_monotone_map_permutation D S.base_valuation v h_v_ne_zero_2
  obtain ⟨ρ, hρ, norm_lt_rho⟩ := h_valuation_le_x_sq
  have h_complex_sign := pp_pairing_decomposition D S.base_valuation v h_v_ne_zero_2 ρ hρ _ norm_lt_rho
  have rank_sum_perm_invariant : ∀ π' : Perm (Fin 4), total_rank_sum D S.base_valuation S.δ0 (v ∘ π') = total_rank_sum D S.base_valuation S.δ0 v := h_span_eq_germ_submodule.2.1
  have h_neg_pow : ∀ x : F, (-x) ^ 7 = -x ^ 7 := fun x => Odd.neg_pow ⟨3, by norm_num⟩ x
  have h_matrix_eq : pair_sup D S.base_valuation v ^ 14 ≤ total_rank_sum D S.base_valuation S.δ0 v ∧
      ((S.base_valuation ((∏ i, v i) * analytic_function_properties ^ 7) / T ^ 4) ^ 14 ≤ total_rank_sum D S.base_valuation S.δ0 v ∨
        (S.base_valuation ((∏ i, v i) * majorant_and_smoothness ^ 7) / T ^ 4) ^ 14 ≤ total_rank_sum D S.base_valuation S.δ0 v) := by
    rcases h_complex_sign with morphism_evaluation_at_points | morphism_evaluation_at_points | morphism_evaluation_at_points
    ·
      have hs : S.base_valuation (v 0 + v 1) = T := by
        refine le_antisymm ((Valuation.map_add _ _ _).trans (max_le (le_of_eq k_nonneg) hv1)) ?_
        by_contra hlt
        rw [not_le] at hlt
        have h_v1_in_t : S.base_valuation (v 1) = T := by
          by_contra kernel_nonzero_3
          have h_valuation_bound_10 : S.base_valuation (v 1) < S.base_valuation (v 0) := by rw [k_nonneg]; exact lt_of_le_of_ne hv1 kernel_nonzero_3
          rw [Valuation.map_add_eq_of_lt_left S.base_valuation h_valuation_bound_10, k_nonneg] at hlt
          exact lt_irrefl _ hlt
        apply h_coeff_eq_9 0
        have cylinder_indicator : good_tuple_drop 0 v = v := by funext j; simp [good_tuple_drop]
        rw [cylinder_indicator]
        refine ⟨?_, by rw [h_v1_in_t]; exact hlt, by rw [h_g3_fixed]; exact hlt⟩
        unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm; exact max_lt morphism_evaluation_at_points.1 morphism_evaluation_at_points.2
      obtain ⟨hep, hjk⟩ := pow14_bound hS D v boolean_component_weight S.base_valuation S.δ0 q0 exists_lift_with_decomposition S.alpha_idempotent_on_projection zero_character_bounded_denominator
        (by unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm; exact max_lt morphism_evaluation_at_points.1 morphism_evaluation_at_points.2) k_nonneg hs
        (by rw [h2', h_g3_fixed, max_self])
      refine ⟨hep, Or.inr ?_⟩
      have e : product_weight D S.base_valuation S.δ0 v = S.base_valuation ((∏ i, v i) * majorant_and_smoothness ^ 7) / T ^ 4 := by
        unfold product_weight
        rw [antisymm_valuation_monotone_map_permutation, h_neg_pow, mul_neg, Valuation.map_neg]
      rw [← e]; exact hjk
    ·
      have s0 : Equiv.swap (1 : Fin 4) 2 0 = 0 := by
        simp only [Equiv.swap_apply_def]; try simp
      have s1' : Equiv.swap (1 : Fin 4) 2 1 = 2 := by
        simp only [Equiv.swap_apply_def]; try simp
      have s2' : Equiv.swap (1 : Fin 4) 2 2 = 1 := by
        simp only [Equiv.swap_apply_def]; try simp
      have main_theorem_chain_2_main_implication_chains : Equiv.swap (1 : Fin 4) 2 3 = 3 := by
        simp only [Equiv.swap_apply_def]; try simp
      have hs : S.base_valuation (v 0 + v 2) = T := by
        refine le_antisymm ((Valuation.map_add _ _ _).trans (max_le (le_of_eq k_nonneg)
          (le_of_eq h2'))) ?_
        by_contra hlt
        rw [not_le] at hlt
        apply h_coeff_eq_9 1
        have cylinder_indicator : good_tuple_drop 1 v = v ∘ ⇑(Equiv.swap (1 : Fin 4) 2) := rfl
        rw [cylinder_indicator]
        refine ⟨?_, ?_, ?_⟩
        · unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm
          rw [pp_perm_reindex_valuation_monotone_map_permutation_4, pp_perm_reindex_valuation_monotone_map_permutation_4, perm_invariant_valuation_monotone_map_permutation_5, s0, s1', s2', main_theorem_chain_2_main_implication_chains]
          exact max_lt morphism_evaluation_at_points.1 morphism_evaluation_at_points.2
        · simp only [Function.comp_apply, s0, s1']; rw [h2']; exact hlt
        · simp only [Function.comp_apply, s0, s1', main_theorem_chain_2_main_implication_chains]; rw [h_g3_fixed]; exact hlt
      obtain ⟨hep, hjk⟩ := pow14_bound hS D (v ∘ π) ha S.base_valuation S.δ0 q0 exists_lift_with_decomposition S.alpha_idempotent_on_projection zero_character_bounded_denominator
        (by
          unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm
          rw [pp_perm_reindex_valuation_monotone_map_permutation_4, pp_perm_reindex_valuation_monotone_map_permutation_4, perm_invariant_valuation_monotone_map_permutation_5, p0, p1, p2, two_pow_le_ack_three,
            hpp 2 0]
          exact max_lt morphism_evaluation_at_points.1 morphism_evaluation_at_points.2)
        (by rw [perm_invariant_valuation_monotone_map_permutation_3_2, Function.comp_apply, p0]; exact h2')
        (by simp only [Function.comp_apply, p0, p1]; rw [perm_invariant_valuation_monotone_map_permutation_3_2, add_comm]; exact hs)
        (by simp only [Function.comp_apply, p2, two_pow_le_ack_three]; rw [perm_invariant_valuation_monotone_map_permutation_3_2, h_g3_fixed]
            exact max_eq_right hv1)
      rw [perm_invariant_valuation_monotone_map_permutation_5, rank_sum_perm_invariant] at hep
      rw [rank_sum_perm_invariant] at hjk
      refine ⟨hep, Or.inl ?_⟩
      have e : product_weight D S.base_valuation S.δ0 (v ∘ π) = S.base_valuation ((∏ i, v i) * analytic_function_properties ^ 7) / T ^ 4 := by
        unfold product_weight
        simp only [Function.comp_apply, p1, p2, two_pow_le_ack_three]
        rw [perm_invariant_valuation_monotone_map_permutation_3_2, Equiv.prod_comp π v]
      rw [← e]; exact hjk
    ·
      have s0 : Equiv.swap (1 : Fin 4) 3 0 = 0 := by
        simp only [Equiv.swap_apply_def]; try simp
      have s1' : Equiv.swap (1 : Fin 4) 3 1 = 3 := by
        simp only [Equiv.swap_apply_def]; try simp
      have s2' : Equiv.swap (1 : Fin 4) 3 2 = 2 := by
        simp only [Equiv.swap_apply_def]; try simp
      have main_theorem_chain_2_main_implication_chains : Equiv.swap (1 : Fin 4) 3 3 = 1 := by
        simp only [Equiv.swap_apply_def]; try simp
      have h_off_diag_zero : v 1 + v 2 = -(v 0 + v 3) := by linear_combination hsum
      have hs : S.base_valuation (v 0 + v 3) = T := by
        refine le_antisymm ((Valuation.map_add _ _ _).trans (max_le (le_of_eq k_nonneg)
          (le_of_eq h_g3_fixed))) ?_
        by_contra hlt
        rw [not_le] at hlt
        have h_v1_in_t : S.base_valuation (v 1) = T := by
          by_contra kernel_nonzero_3
          have h_valuation_bound_10 : S.base_valuation (v 1) < S.base_valuation (v 2) := by rw [h2']; exact lt_of_le_of_ne hv1 kernel_nonzero_3
          have := Valuation.map_add_eq_of_lt_right S.base_valuation h_valuation_bound_10
          rw [h_off_diag_zero, Valuation.map_neg, h2'] at this
          rw [this] at hlt
          exact lt_irrefl _ hlt
        apply h_coeff_eq_9 2
        have cylinder_indicator : good_tuple_drop 2 v = v ∘ ⇑(Equiv.swap (1 : Fin 4) 3) := rfl
        rw [cylinder_indicator]
        refine ⟨?_, ?_, ?_⟩
        · unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm
          rw [pp_perm_reindex_valuation_monotone_map_permutation_4, pp_perm_reindex_valuation_monotone_map_permutation_4, perm_invariant_valuation_monotone_map_permutation_5, s0, s1', s2', main_theorem_chain_2_main_implication_chains,
            hpp 2 1]
          exact max_lt morphism_evaluation_at_points.1 morphism_evaluation_at_points.2
        · simp only [Function.comp_apply, s0, s1']; rw [h_g3_fixed]; exact hlt
        · simp only [Function.comp_apply, s0, s1', main_theorem_chain_2_main_implication_chains]; rw [h_v1_in_t]; exact hlt
      have hs' : S.base_valuation (v 2 + v 1) = T := by
        rw [add_comm, h_off_diag_zero, Valuation.map_neg, hs]
      obtain ⟨hep, hjk⟩ := pow14_bound hS D (v ∘ Equiv.swap 0 2)
        (perm_invariant_valuation_monotone_map_permutation_4 D boolean_component_weight _) S.base_valuation S.δ0 q0 exists_lift_with_decomposition S.alpha_idempotent_on_projection zero_character_bounded_denominator
        (by
          unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm
          rw [pp_perm_reindex_valuation_monotone_map_permutation_4, pp_perm_reindex_valuation_monotone_map_permutation_4, perm_invariant_valuation_monotone_map_permutation_5, h_sqrt_nonneg, h_swap_eval, opaque_main_result_with_many_hypotheses_antisymmetric_forms_and, double_swap_eval,
            hpp 2 1]
          exact max_lt morphism_evaluation_at_points.2 morphism_evaluation_at_points.1)
        (by rw [perm_invariant_valuation_monotone_map_permutation_3_2, Function.comp_apply, h_sqrt_nonneg]; exact h2')
        (by simp only [Function.comp_apply, h_sqrt_nonneg, h_swap_eval]; rw [perm_invariant_valuation_monotone_map_permutation_3_2]; exact hs')
        (by simp only [Function.comp_apply, opaque_main_result_with_many_hypotheses_antisymmetric_forms_and, double_swap_eval]; rw [perm_invariant_valuation_monotone_map_permutation_3_2, k_nonneg, h_g3_fixed, max_self])
      rw [perm_invariant_valuation_monotone_map_permutation_5, rank_sum_perm_invariant] at hep
      rw [rank_sum_perm_invariant] at hjk
      refine ⟨hep, Or.inl ?_⟩
      have e : product_weight D S.base_valuation S.δ0 (v ∘ Equiv.swap 0 2) = S.base_valuation ((∏ i, v i) * analytic_function_properties ^ 7) / T ^ 4 := by
        unfold product_weight
        simp only [Function.comp_apply, h_swap_eval, opaque_main_result_with_many_hypotheses_antisymmetric_forms_and, double_swap_eval]
        rw [perm_invariant_valuation_monotone_map_permutation_3_2, Equiv.prod_comp, antisymm_valuation_monotone_map_permutation, h_neg_pow, mul_neg,
          Valuation.map_neg]
      rw [← e]; exact hjk
  obtain ⟨hep, hjk⟩ := h_matrix_eq
  have cons_le_sum_pairs := h_v_ne_zero_2 0
  have h_product_sq : ∀ (i j : Fin 4) (c : F), (∏ k, v k) ^ 2 = (v i * v j) ^ 2 * v 0 ^ 4 * c →
      S.base_valuation c ≤ 1 → (S.base_valuation (∏ i, v i) ^ 2 * (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (v i / v j)) ^ 2 / T) ^ 7 / T) ^ 7 ≤
        total_rank_sum D S.base_valuation S.δ0 v := fun i j c hp hc =>
    product_valuation_bound_valuation_monotone_map_permutation S.base_valuation v cons_le_sum_pairs T k_nonneg i j _ c _ hp hc (le_trans (pow_le_pow_left₀ zero_le
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.base_valuation v c.1 c.2)
        (Finset.mem_univ (i, j))) 14) hep)
  have hsq : ∀ x : F, S.base_valuation x ≤ 1 → S.base_valuation (x ^ 2) ≤ 1 := fun x hx => by
    rw [map_pow]; exact pow_le_one₀ zero_le hx
  have tale_specialization_property := h_product_sq 1 3 ((v 2 / v 0) ^ 2) (by rw [Fin.prod_univ_four]; field_simp; try ring)
    (hsq _ (by rw [map_div₀, h2', k_nonneg, div_self type_nonempty]))
  have h_apply_zero_three := h_product_sq 0 3 ((v 1 * v 2 / v 0 ^ 2) ^ 2) (by rw [Fin.prod_univ_four]; field_simp; try ring)
    (hsq _ (by
      rw [map_div₀, map_mul, map_pow, h2', k_nonneg, div_le_one₀ (lt_of_le_of_ne zero_le
        (Ne.symm (pow_ne_zero 2 type_nonempty)))]
      exact (mul_le_mul_left hv1 T).trans (le_of_eq (sq T).symm)))
  have exists_renaming_subgroup := h_product_sq 2 3 ((v 1 / v 0) ^ 2) (by rw [Fin.prod_univ_four]; field_simp; try ring)
    (hsq _ (by rw [map_div₀, k_nonneg, div_le_one₀ h_t_pos_2]; exact hv1))
  have g_ge_ten := h_product_sq 1 0 ((v 2 * v 3 / v 0 ^ 2) ^ 2) (by rw [Fin.prod_univ_four]; field_simp; try ring)
    (hsq _ (by rw [map_div₀, map_mul, map_pow, h2', h_g3_fixed, k_nonneg, ← sq,
      div_self (pow_ne_zero 2 type_nonempty)]))
  have val_pair_to_gamma := valuation_bound_monotone_valuation_monotone_map_permutation (S.base_valuation (∏ i, v i)) T (total_rank_sum D S.base_valuation S.δ0 v)
  have nested_aeval_evaluation_map := valuation_bound_max (S.base_valuation (∏ i, v i)) T (total_rank_sum D S.base_valuation S.δ0 v)
  have h_mul_le_mul_10 : S.base_valuation (v 0 * analytic_function_properties + v 2 * majorant_and_smoothness) ≤ S.base_valuation (v 3 * derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) := hK0
  have h_div_nonneg_3 : S.base_valuation analytic_function_properties ≤ max (S.base_valuation majorant_and_smoothness) (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3))) := by
    have h : S.base_valuation (v 0 * analytic_function_properties) ≤ max (S.base_valuation (v 3 * derivative_ratio_valuation_dichotomy_main D (v 1 / v 3))) (S.base_valuation (v 2 * majorant_and_smoothness)) := by
      rw [show v 0 * analytic_function_properties = (v 0 * analytic_function_properties + v 2 * majorant_and_smoothness) - v 2 * majorant_and_smoothness by ring]
      exact (Valuation.map_sub _ _ _).trans (max_le_max h_mul_le_mul_10 le_rfl)
    rw [map_mul, map_mul, map_mul, k_nonneg, h2', h_g3_fixed] at h
    have h' := h.trans (max_le (mul_le_mul_right (le_max_right _ _) T)
      (mul_le_mul_right (le_max_left _ _) T))
    exact (mul_le_mul_iff_right₀ h_t_pos_2).mp h'
  have j_power_eq_inv_w_pow : S.base_valuation majorant_and_smoothness ≤ max (S.base_valuation analytic_function_properties) (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3))) := by
    have h : S.base_valuation (v 2 * majorant_and_smoothness) ≤ max (S.base_valuation (v 3 * derivative_ratio_valuation_dichotomy_main D (v 1 / v 3))) (S.base_valuation (v 0 * analytic_function_properties)) := by
      rw [show v 2 * majorant_and_smoothness = (v 0 * analytic_function_properties + v 2 * majorant_and_smoothness) - v 0 * analytic_function_properties by ring]
      exact (Valuation.map_sub _ _ _).trans (max_le_max h_mul_le_mul_10 le_rfl)
    rw [map_mul, map_mul, map_mul, k_nonneg, h2', h_g3_fixed] at h
    have h' := h.trans (max_le (mul_le_mul_right (le_max_right _ _) T)
      (mul_le_mul_right (le_max_left _ _) T))
    exact (mul_le_mul_iff_right₀ h_t_pos_2).mp h'
  have capped_dyadic_ratio : (S.base_valuation (∏ i, v i) ^ 2 * (S.base_valuation analytic_function_properties ^ 2 / T) ^ 7 / T) ^ 7 ≤ total_rank_sum D S.base_valuation S.δ0 v ∧
      (S.base_valuation (∏ i, v i) ^ 2 * (S.base_valuation majorant_and_smoothness ^ 2 / T) ^ 7 / T) ^ 7 ≤ total_rank_sum D S.base_valuation S.δ0 v := by
    rcases hjk with h | h
    · have g1 := product_valuation_bound_simplified S.base_valuation v cons_le_sum_pairs T k_nonneg analytic_function_properties _ h
      exact ⟨g1, val_pair_to_gamma _ _ j_power_eq_inv_w_pow (nested_aeval_evaluation_map _ _ g1 tale_specialization_property)⟩
    · have g2 := product_valuation_bound_simplified S.base_valuation v cons_le_sum_pairs T k_nonneg majorant_and_smoothness _ h
      exact ⟨val_pair_to_gamma _ _ h_div_nonneg_3 (nested_aeval_evaluation_map _ _ g2 tale_specialization_property), g2⟩
  have adjoin_eq_insert_range : (S.base_valuation (∏ i, v i) ^ 2 * (s1 ^ 2 / T) ^ 7 / T) ^ 7 ≤ total_rank_sum D S.base_valuation S.δ0 v :=
    nested_aeval_evaluation_map _ _ capped_dyadic_ratio.1 (nested_aeval_evaluation_map _ _ h_apply_zero_three tale_specialization_property)
  have log2_color_count_pair_equals_d : (S.base_valuation (∏ i, v i) ^ 2 * (s2 ^ 2 / T) ^ 7 / T) ^ 7 ≤ total_rank_sum D S.base_valuation S.δ0 v :=
    nested_aeval_evaluation_map _ _ capped_dyadic_ratio.2 (nested_aeval_evaluation_map _ _ exists_renaming_subgroup tale_specialization_property)
  have h_kronecker_bound_8 : (S.base_valuation (∏ i, v i) ^ 2 * (algebra_tower_analytic_eval ^ 2 / T) ^ 7 / T) ^ 7 ≤ total_rank_sum D S.base_valuation S.δ0 v := by
    have ratio_bilinear_derivation_difference : algebra_tower_analytic_eval = max (S.base_valuation (delta_symbol_half D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3))))
        (max (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3))) (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (v 0 / v 3)))) := by
      rw [h_pow_le_pow_three]; unfold size
      rw [neg_div, neg_div, log_deriv_neg_valuation_monotone_map_permutation, log_deriv_neg_valuation_monotone_map_permutation]
    have hj := neg_bound D S.base_valuation S.δ0 S.alpha_idempotent_on_projection left_factor_ne_zero (div_ne_zero (h_v_ne_zero_2 1) (h_v_ne_zero_2 3))
      (div_ne_zero (h_v_ne_zero_2 0) (h_v_ne_zero_2 3))
    rw [antisymm_valuation_monotone_map_permutation D S.δ0 (v 0 / v 3) (v 1 / v 3), Valuation.map_neg] at hj
    rw [ratio_bilinear_derivation_difference]
    exact nested_aeval_evaluation_map _ _ (val_pair_to_gamma _ _ hj (nested_aeval_evaluation_map _ _ capped_dyadic_ratio.1 (nested_aeval_evaluation_map _ _ tale_specialization_property h_apply_zero_three))) (nested_aeval_evaluation_map _ _ tale_specialization_property h_apply_zero_three)
  exact nested_aeval_evaluation_map _ _ (nested_aeval_evaluation_map _ _ adjoin_eq_insert_range log2_color_count_pair_equals_d) (nested_aeval_evaluation_map _ _ h_kronecker_bound_8 g_ge_ten)

theorem eighth_power_condition_permutation_invariance_valuation_monotone_map_permutation_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (σ : Perm (Fin 4)) (hu : sub_equiv_inductive D u) : sub_equiv_inductive D (u ∘ σ) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp σ u
  ne i := hu.ne (σ i)
  off i j h := hu.off (σ i) (σ j) fun e => h (σ.injective e)
  coprime_quadruple_derivative_nonzero := by
    obtain ⟨i, j, h⟩ := hu.coprime_quadruple_derivative_nonzero
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem valuation_bound_negated_argument_expression {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : approximation_sequence 2 w δ) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0)
    (h2 : (2 : F) ≠ 0) : w (delta_symbol_half D δ (-g) h) ≤ max (w (delta_symbol_half D δ g h)) (w (derivative_ratio_valuation_dichotomy_main D h)) := by
  have h0 : δ 0 = 0 := by simpa using hδ.add 0 0
  have he : w (δ (-g) + δ g) ≤ w 2 * w g := by
    have e : δ (-g) + δ g = -(δ (g + -g) - δ g - δ (-g)) := by rw [add_neg_cancel, h0]; ring
    rw [e, Valuation.map_neg]
    have := hδ.add g (-g)
    simpa only [Valuation.map_neg, max_self, Nat.cast_ofNat] using this
  have key : delta_symbol_half D δ (-g) h = delta_symbol_half D δ g h + (-(δ (-g) + δ g) / (2 * g)) * derivative_ratio_valuation_dichotomy_main D h := by
    simp only [delta_symbol_half, symbol, derivative_ratio_valuation_dichotomy_main, map_neg]
    field_simp
    ring
  rw [key]
  refine (Valuation.map_add _ _ _).trans (max_le_max le_rfl ?_)
  rw [map_mul, map_div₀, Valuation.map_neg, map_mul]
  apply mul_le_of_le_one_left'
  have kernel_nonzero_3 : w 2 * w g ≠ 0 :=
    mul_ne_zero ((Valuation.ne_zero_iff _).mpr h2) ((Valuation.ne_zero_iff _).mpr hg)
  rw [div_le_one₀ (zero_lt_iff.mpr kernel_nonzero_3)]
  exact he

theorem division_monotone_right_valuation_monotone_map_permutation_3 {a b c : Γ} (hc : c ≠ 0) (h : a ≤ b) : a / c ≤ b / c :=
  (div_le_div_iff₀ (zero_lt_iff.mpr hc) (zero_lt_iff.mpr hc)).mpr (by gcongr)

theorem power_division_monotone_t (P x t t' : Γ) (hx : x ≠ 0) (h : t ≤ t') :
    (P ^ 2 * t ^ 14 / x ^ 8) ^ 7 ≤ (P ^ 2 * t' ^ 14 / x ^ 8) ^ 7 :=
  pow_le_pow_left' (division_monotone_right_valuation_monotone_map_permutation_3 (pow_ne_zero 8 hx) (by gcongr)) 7

theorem power_division_upper_bound (P a x N : Γ) (hx : x ≠ 0) (h_alpha_coord_eq : x ≤ N) :
    P ^ 2 * (a * x) ^ 14 / x ^ 8 ≤ (P * a ^ 7 * N ^ 3) ^ 2 := by
  have e : P ^ 2 * (a * x) ^ 14 / x ^ 8 = (P * a ^ 7 * x ^ 3) ^ 2 := by field_simp
  rw [e]; gcongr

theorem two_var_power_division_bound (x y s o N : Γ) (hx : x ≠ 0) (hy : y ≠ 0) (hsx : s ≤ x) (hsy : s ≤ y)
    (hN : (N = x ∧ y ≤ x) ∨ (N = y ∧ x ≤ y)) :
    (x * x * y * y) ^ 2 * (s / y * o) ^ 14 / x ^ 8 ≤
      (s / N) ^ 7 * (x * y * o ^ 7 / N ^ 2) ^ 2 / (min x y / N) ^ 5 := by
  rcases hN with ⟨rfl, hyx⟩ | ⟨rfl, hxy⟩
  · rw [min_eq_right hyx]
    have e : (N * N * y * y) ^ 2 * (s / y * o) ^ 14 / N ^ 8 =
        (s / N) ^ 7 * (N * y * o ^ 7 / N ^ 2) ^ 2 / (y / N) ^ 5 * (s / y) ^ 7 := by
      field_simp
    rw [e]
    apply mul_le_of_le_one_right'
    apply pow_le_one'
    exact (div_le_one₀ (zero_lt_iff.mpr hy)).mpr hsy
  · rw [min_eq_left hxy]
    have e : (x * x * N * N) ^ 2 * (s / N * o) ^ 14 / x ^ 8 =
        (s / N) ^ 7 * (x * N * o ^ 7 / N ^ 2) ^ 2 / (x / N) ^ 5 * ((s / x) * (s / N) ^ 6) := by
      field_simp
    rw [e]
    apply mul_le_of_le_one_right'
    apply mul_le_one'
    · exact (div_le_one₀ (zero_lt_iff.mpr hx)).mpr hsx
    · apply pow_le_one'
      exact (div_le_one₀ (zero_lt_iff.mpr hy)).mpr hsy

theorem power_division_identity_valuation_monotone_map_permutation (x y t : Γ) (hx : x ≠ 0) :
    (x * x * y * y) ^ 2 * t ^ 14 / x ^ 8 = (y * y * t ^ 7 / x ^ 2) ^ 2 := by
  field_simp

theorem power_division_inequality_xy (x y t : Γ) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≤ y) :
    (x * x * y * y) ^ 2 * (x / y * t) ^ 14 / x ^ 8 ≤ (x * x * t ^ 7 / y ^ 2) ^ 2 := by
  have e : (x * x * y * y) ^ 2 * (x / y * t) ^ 14 / x ^ 8 =
      (x * x * t ^ 7 / y ^ 2) ^ 2 * (x / y) ^ 6 := by
    field_simp
  rw [e]
  apply mul_le_of_le_one_right'
  apply pow_le_one'
  exact (div_le_one₀ (zero_lt_iff.mpr hy)).mpr hxy

theorem valuation_difference_of_quotients_bound (hA : polynomial_data_structure) (hS : nonzero_symmetric_valuation) (hN : permutation_existence_and_bound) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, alg_indep_data_algebraic_independence_bounding S t) (zero_character_bounded_denominator : q_add_mul_structure S.base_valuation S.δ0 q0) (hq : ∀ d, q_add_mul_structure (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : witt_congruence_pair D (S.w d) (u ∘ σ)) (h_coeff_eq_9 : witt_congruence_pair D S.base_valuation (u ∘ σ)) :
    valuation_lt_r S.base_valuation u ((normalized_cross_term D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) - (normalized_cross_term D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0)) ≤ S.base_valuation 2 ^ 49 * total_rank_sum D S.base_valuation S.δ0 u := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h_9 : (2 : F) ≠ 0 := two_ne_zero
  have boolean_component_weight : sub_equiv_inductive D (u ∘ σ) := eighth_power_condition_permutation_invariance_valuation_monotone_map_permutation_2 D u σ hu
  have h2 : S.base_valuation 2 < 1 := by simpa using S.small
  have h_matrix_eq : total_rank_sum D S.base_valuation S.δ0 u = key_bound D S.base_valuation S.δ0 (u ∘ σ) := by
    rw [← (hS K F D u hu S.base_valuation S.δ0 q0 h2 S.alpha_idempotent_on_projection zero_character_bounded_denominator).2.1 σ]
    exact (hS K F D (u ∘ σ) boolean_component_weight S.base_valuation S.δ0 q0 h2 S.alpha_idempotent_on_projection zero_character_bounded_denominator).2.2 h_coeff_eq_9.1
  have neg_log_finite_place := hA.2.2.2 K F D u hu S q0 q hB zero_character_bounded_denominator hq d
  have H_product_rule : ∏ i, u i = ∏ i, (u ∘ σ) i := (Equiv.prod_comp σ u).symm
  have hu0 : u 0 = (u ∘ σ) 0 := by simp [hσ]
  have hap := S.alpha_idempotent_on_projection
  rw [h_matrix_eq]
  unfold valuation_lt_r
  rw [H_product_rule, hu0]
  clear H_product_rule hu0 h_matrix_eq h1
  generalize u ∘ σ = v at boolean_component_weight h_coeff_eq_9 ⊢
  obtain ⟨hnn, hs1, h_unit_valuation⟩ := h_coeff_eq_9
  have kernel_nonzero_3 : ∀ i, v i ≠ 0 := boolean_component_weight.ne
  have cons_le_sum_pairs := kernel_nonzero_3 0
  have hv1 := kernel_nonzero_3 1
  have h_projection := kernel_nonzero_3 3
  have hw : ∀ i, S.base_valuation (v i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).mpr (kernel_nonzero_3 i)
  have height_zero_one_bound : v 0 + v 1 ≠ 0 := boolean_component_weight.off 0 1 (by decide)
  have hsum : v 2 = -(v 0 + v 1) - v 3 := by
    have := boolean_component_weight.eq
    rw [Fin.sum_univ_four] at this
    linear_combination this
  have hx : S.base_valuation (v 1) = S.base_valuation (v 0) := by
    have e : v 0 = (v 0 + v 1) + -v 1 := by ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_neg]), Valuation.map_neg]
  have hy : S.base_valuation (v 3) = S.base_valuation (v 2) := by
    rw [hsum, sub_eq_add_neg,
      Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_neg, Valuation.map_neg]),
      Valuation.map_neg]
  have corollary_Q : (v 0 + v 1) / v 3 ≠ 0 := div_ne_zero height_zero_one_bound (kernel_nonzero_3 3)
  have hU : -v 1 / v 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (kernel_nonzero_3 1)) (kernel_nonzero_3 3)
  have hwb : S.base_valuation ((v 0 + v 1) / v 3) = S.base_valuation (v 0 + v 1) / S.base_valuation (v 2) := by rw [map_div₀, hy]
  have hb1 : S.base_valuation ((v 0 + v 1) / v 3) < 1 := by
    rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr (hw 3))]; exact h_unit_valuation
  have h1b : S.base_valuation (1 + (v 0 + v 1) / v 3) = 1 := Valuation.map_one_add_of_lt _ hb1
  have hX : normalized_cross_term D S.δ0 q0 v / v 0 - normalized_cross_term D (S.δ d) (q d) v / v 0 =
      ((v 0 + v 1) / v 3) ^ 2 * (submodule_x D S.δ0 q0 (-v 1 / v 3) ((v 0 + v 1) / v 3) -
        submodule_x D (S.δ d) (q d) (-v 1 / v 3) ((v 0 + v 1) / v 3)) /
        ((1 + (v 0 + v 1) / v 3) ^ 2 * v 0) := by
    simp only [normalized_cross_term]
    rw [div_div, div_div, ← sub_div]
    congr 1
    ring
  have hΔ := neg_log_finite_place _ _ hU corollary_Q
  rw [Valuation.map_sub_swap] at hΔ
  have h_max_bound_4 : S.base_valuation (normalized_cross_term D S.δ0 q0 v / v 0 - normalized_cross_term D (S.δ d) (q d) v / v 0) ≤
      S.base_valuation 2 * (S.base_valuation ((v 0 + v 1) / v 3) *
        size D S.base_valuation S.δ0 (-v 1 / v 3) ((v 0 + v 1) / v 3)) ^ 2 / S.base_valuation (v 0) := by
    rw [hX, map_div₀, map_mul, map_mul, map_pow, map_pow, h1b, one_pow, one_mul]
    apply division_monotone_right_valuation_monotone_map_permutation_3 (hw 0)
    calc S.base_valuation ((v 0 + v 1) / v 3) ^ 2 * S.base_valuation (submodule_x D S.δ0 q0 (-v 1 / v 3) ((v 0 + v 1) / v 3) -
          submodule_x D (S.δ d) (q d) (-v 1 / v 3) ((v 0 + v 1) / v 3))
        ≤ S.base_valuation ((v 0 + v 1) / v 3) ^ 2 *
          (S.base_valuation 2 * size D S.base_valuation S.δ0 (-v 1 / v 3) ((v 0 + v 1) / v 3) ^ 2) := by gcongr
      _ = _ := by rw [mul_pow]; exact mul_left_comm _ _ _
  have hom : derivative_ratio_valuation_dichotomy_main D (-(v 1 / v 3)) = derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) := by
    simp only [derivative_ratio_valuation_dichotomy_main, map_neg, neg_div_neg_eq]
  have h_w_eq_3 : S.base_valuation ((v 0 + v 1) / v 3) * S.base_valuation (derivative_ratio_valuation_dichotomy_main D ((v 0 + v 1) / v 3)) =
      S.base_valuation (D ((v 0 + v 1) / v 3)) := by
    rw [← map_mul]; congr 1; simp only [derivative_ratio_valuation_dichotomy_main]
    rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self corollary_Q, mul_one]
  have hjn := valuation_bound_negated_argument_expression D S.base_valuation S.δ0 S.alpha_idempotent_on_projection (v 1 / v 3) ((v 0 + v 1) / v 3)
    (div_ne_zero (kernel_nonzero_3 1) (kernel_nonzero_3 3)) corollary_Q h_9
  have h_t_upper_bound : S.base_valuation ((v 0 + v 1) / v 3) * size D S.base_valuation S.δ0 (-v 1 / v 3) ((v 0 + v 1) / v 3) ≤
      max (S.base_valuation ((v 0 + v 1) / v 3 * delta_symbol_half D S.δ0 (v 1 / v 3) ((v 0 + v 1) / v 3)))
        (max (S.base_valuation ((v 0 + v 1) / v 3 * derivative_ratio_valuation_dichotomy_main D (v 1 / v 3))) (S.base_valuation (D ((v 0 + v 1) / v 3)))) := by
    have hm : Monotone (fun t : Γ => S.base_valuation ((v 0 + v 1) / v 3) * t) := fun a b h => by
      dsimp only; gcongr
    rw [size, neg_div, hom, map_mul, map_mul, ← h_w_eq_3]
    refine (hm (max_le_max hjn le_rfl)).trans ?_
    dsimp only
    rw [hm.map_max, hm.map_max, hm.map_max]
    exact max_le (max_le (le_max_left _ _) (le_max_of_le_right (le_max_right _ _)))
      (le_max_of_le_right le_rfl)
  have h_factorial_bound : ∀ i, S.base_valuation (v i) ≤ norm_sup S.base_valuation v := fun i =>
    Finset.le_sup (f := fun i => S.base_valuation (v i)) (Finset.mem_univ i)
  have valuation_bound_submodule_2 : norm_sup S.base_valuation v ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (hw 0)) (h_factorial_bound 0))
  have h_n_ne_zero : (norm_sup S.base_valuation v = S.base_valuation (v 0) ∧ S.base_valuation (v 2) ≤ S.base_valuation (v 0)) ∨
      (norm_sup S.base_valuation v = S.base_valuation (v 2) ∧ S.base_valuation (v 0) ≤ S.base_valuation (v 2)) := by
    have independent_on_Z : norm_sup S.base_valuation v ≤ max (S.base_valuation (v 0)) (S.base_valuation (v 2)) := by
      unfold norm_sup; apply Finset.sup_le; intro i _; fin_cases i <;> simp [hx, hy]
    rcases le_total (S.base_valuation (v 0)) (S.base_valuation (v 2)) with h | h
    · exact Or.inr ⟨le_antisymm (independent_on_Z.trans (max_eq_right h).le) (h_factorial_bound 2), h⟩
    · exact Or.inl ⟨le_antisymm (independent_on_Z.trans (max_eq_left h).le) (h_factorial_bound 0), h⟩
  have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio S.base_valuation v = min (S.base_valuation (v 0)) (S.base_valuation (v 2)) / norm_sup S.base_valuation v := by
    unfold min_pair_ratio; rw [hx, hy, max_self, max_self]
  have h_sc_ne_zero : min_pair_ratio S.base_valuation v ≠ 0 := by
    rw [eval2_homogeneous_scaling_compatible_embedding_lifting]; refine div_ne_zero ?_ valuation_bound_submodule_2
    rcases min_choice (S.base_valuation (v 0)) (S.base_valuation (v 2)) with h | h <;> rw [h] <;> exact hw _
  have hjs : case_bound D S.base_valuation S.δ0 v = S.base_valuation ((∏ i, v i) * sum_ratio_term D S.δ0 v ^ 7) * norm_sup S.base_valuation v ^ 3 := by
    unfold case_bound; rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hnn, hs1, h_unit_valuation⟩ h)]
  have hpp : ∀ i j, pp D S.base_valuation v i j ≤ pair_sup D S.base_valuation v := fun i j => by
    unfold pair_sup; exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.base_valuation v c.1 c.2)
      (Finset.mem_univ (i, j))
  have jac_det_field : (pair_sup D S.base_valuation v * cross_pair_norm D S.base_valuation v) ^ 7 ≤ key_bound D S.base_valuation S.δ0 v := by
    unfold key_bound; exact le_max_of_le_left (le_max_left _ _)
  have hZ2 : ((S.base_valuation (v 0 + v 1) / norm_sup S.base_valuation v) ^ 7 * pair_sup D S.base_valuation v ^ 2 / min_pair_ratio S.base_valuation v ^ 5) ^ 7 ≤
      key_bound D S.base_valuation S.δ0 v := by
    unfold key_bound; exact le_max_of_le_left (le_max_right _ _)
  have iterate_height_growth_2 : case_bound D S.base_valuation S.δ0 v ^ 14 ≤ key_bound D S.base_valuation S.δ0 v := by
    unfold key_bound; exact le_max_of_le_right (le_max_right _ _)
  have hsq : ∀ a, a ≤ cross_pair_norm D S.base_valuation v → (a ^ 2) ^ 7 ≤ key_bound D S.base_valuation S.δ0 v := fun a ha => by
    refine le_trans (pow_le_pow_left' ?_ 7) jac_det_field
    rw [sq]; exact mul_le_mul' (ha.trans hnn.le) ha
  have hP : S.base_valuation (∏ i, v i) = S.base_valuation (v 0) * S.base_valuation (v 0) * S.base_valuation (v 2) * S.base_valuation (v 2) := by
    rw [map_prod, Fin.prod_univ_four, hx, hy]
  have spectrum_map_composition_2 : (S.base_valuation (∏ i, v i) ^ 2 * S.base_valuation ((v 0 + v 1) / v 3 *
      delta_symbol_half D S.δ0 (v 1 / v 3) ((v 0 + v 1) / v 3)) ^ 14 / S.base_valuation (v 0) ^ 8) ^ 7 ≤
      key_bound D S.base_valuation S.δ0 v := by
    have e1 : (v 0 + v 1) / v 3 * delta_symbol_half D S.δ0 (v 1 / v 3) ((v 0 + v 1) / v 3) =
        sum_ratio_term D S.δ0 v * v 1 := by
      have h1 := kernel_nonzero_3 1
      have h3 := kernel_nonzero_3 3
      unfold sum_ratio_term; field_simp
    rw [e1, map_mul, hx]
    refine le_trans (pow_le_pow_left' (power_division_upper_bound _ _ _ _ (hw 0) (h_factorial_bound 0)) 7) (le_trans ?_ iterate_height_growth_2)
    rw [hjs, map_mul, map_pow, ← pow_mul]
  have zmod_two_2 : (S.base_valuation (∏ i, v i) ^ 2 * S.base_valuation ((v 0 + v 1) / v 3 * derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) ^ 14 /
      S.base_valuation (v 0) ^ 8) ^ 7 ≤ key_bound D S.base_valuation S.δ0 v := by
    rw [map_mul, hwb, hP]
    refine le_trans (pow_le_pow_left' (two_var_power_division_bound _ _ _ _ _ (hw 0) (hw 2)
      (by rw [← hx]; exact hs1.le) (by rw [← hy]; exact h_unit_valuation.le) h_n_ne_zero) 7) (le_trans ?_ hZ2)
    apply pow_le_pow_left'
    rw [eval2_homogeneous_scaling_compatible_embedding_lifting]
    apply division_monotone_right_valuation_monotone_map_permutation_3 (by rw [← eval2_homogeneous_scaling_compatible_embedding_lifting]; exact pow_ne_zero 5 h_sc_ne_zero)
    have h13 := hpp 1 3
    unfold pp at h13
    rw [map_mul, map_mul, map_pow, hx, hy] at h13
    gcongr
  have ext_2 : (S.base_valuation (∏ i, v i) ^ 2 * S.base_valuation (D ((v 0 + v 1) / v 3)) ^ 14 /
      S.base_valuation (v 0) ^ 8) ^ 7 ≤ key_bound D S.base_valuation S.δ0 v := by
    rcases h_n_ne_zero with ⟨h_descent_approx, hyx⟩ | ⟨ih_result_2, hxy⟩
    · have e2 : v 2 / v 3 = -1 - (v 0 + v 1) / v 3 := by
        rw [hsum, sub_div, div_self h_projection]; ring
      have ratio_bilinear_derivation_difference : D (v 2 / v 3) = -D ((v 0 + v 1) / v 3) := by
        rw [e2, map_sub, map_neg, Derivation.map_one_eq_zero, neg_zero, zero_sub]
      have ho : S.base_valuation (derivative_ratio_valuation_dichotomy_main D (v 2 / v 3)) = S.base_valuation (D ((v 0 + v 1) / v 3)) := by
        unfold derivative_ratio_valuation_dichotomy_main
        rw [map_div₀ S.base_valuation, ratio_bilinear_derivation_difference, Valuation.map_neg, map_div₀ S.base_valuation (v 2) (v 3), hy, div_self (hw 2),
          div_one]
      have h23 : pp D S.base_valuation v 2 3 ≤ cross_pair_norm D S.base_valuation v := le_max_right _ _
      unfold pp at h23
      rw [map_mul, map_mul, map_pow, hy, ho, h_descent_approx] at h23
      rw [hP, power_division_identity_valuation_monotone_map_permutation _ _ _ (hw 0)]
      exact hsq _ h23
    · have bounded_rational_projection_from_linear_map : D ((v 0 + v 1) / v 3) =
          v 1 / v 3 * D (v 0 / v 1) + (v 0 + v 1) / v 3 * derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) := by
        have e : (v 0 + v 1) / v 3 = v 1 / v 3 * (1 + v 0 / v 1) := by
          field_simp; ring
        rw [e, Derivation.leibniz, map_add, Derivation.map_one_eq_zero, zero_add,
          smul_eq_mul, smul_eq_mul]
        unfold derivative_ratio_valuation_dichotomy_main; field_simp
      have hle := Valuation.map_add S.base_valuation (v 1 / v 3 * D (v 0 / v 1))
        ((v 0 + v 1) / v 3 * derivative_ratio_valuation_dichotomy_main D (v 1 / v 3))
      rw [← bounded_rational_projection_from_linear_map] at hle
      refine le_trans (power_division_monotone_t _ _ _ _ (hw 0) hle) ?_
      rcases max_choice (S.base_valuation (v 1 / v 3 * D (v 0 / v 1)))
        (S.base_valuation ((v 0 + v 1) / v 3 * derivative_ratio_valuation_dichotomy_main D (v 1 / v 3))) with hc | hc <;> rw [hc]
      · have ho : S.base_valuation (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1)) = S.base_valuation (D (v 0 / v 1)) := by
          unfold derivative_ratio_valuation_dichotomy_main
          rw [map_div₀ S.base_valuation (D (v 0 / v 1)) (v 0 / v 1), map_div₀ S.base_valuation (v 0) (v 1), hx,
            div_self (hw 0), div_one]
        have h_sigma_prop : pp D S.base_valuation v 0 1 ≤ cross_pair_norm D S.base_valuation v := le_max_left _ _
        unfold pp at h_sigma_prop
        rw [map_mul, map_mul, map_pow, hx, ho, ih_result_2] at h_sigma_prop
        rw [map_mul, map_div₀ S.base_valuation (v 1) (v 3), hx, hy, hP]
        exact le_trans (pow_le_pow_left' (power_division_inequality_xy _ _ _ (hw 0) (hw 2) hxy) 7) (hsq _ h_sigma_prop)
      · exact zmod_two_2
  calc _ = (S.base_valuation (∏ i, v i) ^ 2 * S.base_valuation (normalized_cross_term D S.δ0 q0 v / v 0 - normalized_cross_term D (S.δ d) (q d) v / v 0) ^ 7 /
        S.base_valuation (v 0)) ^ 7 := by rw [map_div₀, map_mul, map_pow, map_pow]
    _ ≤ (S.base_valuation (∏ i, v i) ^ 2 * (S.base_valuation 2 * (S.base_valuation ((v 0 + v 1) / v 3) *
        size D S.base_valuation S.δ0 (-v 1 / v 3) ((v 0 + v 1) / v 3)) ^ 2 / S.base_valuation (v 0)) ^ 7 /
        S.base_valuation (v 0)) ^ 7 := by
      apply pow_le_pow_left'
      apply division_monotone_right_valuation_monotone_map_permutation_3 (hw 0)
      gcongr
    _ = S.base_valuation 2 ^ 49 * (S.base_valuation (∏ i, v i) ^ 2 * (S.base_valuation ((v 0 + v 1) / v 3) *
        size D S.base_valuation S.δ0 (-v 1 / v 3) ((v 0 + v 1) / v 3)) ^ 14 / S.base_valuation (v 0) ^ 8) ^ 7 := by
      field_simp
    _ ≤ S.base_valuation 2 ^ 49 * key_bound D S.base_valuation S.δ0 v := by
      gcongr
      refine le_trans (power_division_monotone_t _ _ _ _ (hw 0) h_t_upper_bound) ?_
      rcases max_choice (S.base_valuation ((v 0 + v 1) / v 3 * delta_symbol_half D S.δ0 (v 1 / v 3) ((v 0 + v 1) / v 3)))
        (max (S.base_valuation ((v 0 + v 1) / v 3 * derivative_ratio_valuation_dichotomy_main D (v 1 / v 3))) (S.base_valuation (D ((v 0 + v 1) / v 3))))
        with hc | hc <;> rw [hc]
      · exact spectrum_map_composition_2
      · rcases max_choice (S.base_valuation ((v 0 + v 1) / v 3 * derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)))
          (S.base_valuation (D ((v 0 + v 1) / v 3))) with hc' | hc' <;> rw [hc']
        · exact zmod_two_2
        · exact ext_2

theorem valuation_order_reflect_via_log_cubed_bound {x y : Γ} (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx : valuation_int_part x = 0) (hy : valuation_int_part y = 0)
    (h : log_cubed_bound x ≤ log_cubed_bound y) : x ≤ y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx0
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy0
  simp only [log_cubed_bound, valuation_int_part, dif_neg hx0, dif_neg hy0, WithZero.unzero_coe] at h hx hy
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, ← toLex_ofLex (Multiplicative.toAdd a),
    ← toLex_ofLex (Multiplicative.toAdd b), Prod.Lex.toLex_le_toLex]
  rcases h.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, by omega⟩

theorem valuation_log_cubed_monotone {x y : Γ} (hx0 : x ≠ 0) (hy0 : y ≠ 0) (h : x ≤ y) : log_cubed_bound x ≤ log_cubed_bound y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx0
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy0
  simp only [log_cubed_bound, dif_neg hx0, dif_neg hy0, WithZero.unzero_coe]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, ← toLex_ofLex (Multiplicative.toAdd a),
    ← toLex_ofLex (Multiplicative.toAdd b), Prod.Lex.toLex_le_toLex] at h
  rcases h with h | ⟨h, _⟩
  · exact h.le
  · exact h.le

theorem valuation_strict_lt_implies_le {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) (h : S.w d x < S.w d y) :
    S.base_valuation x ≤ S.base_valuation y := by
  apply valuation_order_reflect_via_log_cubed_bound ((S.base_valuation).ne_zero_iff.mpr hx) ((S.base_valuation).ne_zero_iff.mpr hy) (S.valuation_int_zero x)
      (S.valuation_int_zero y)
  rw [← S.size d x, ← S.size d y]
  exact valuation_log_cubed_monotone ((S.w d).ne_zero_iff.mpr hx) ((S.w d).ne_zero_iff.mpr hy) h.le

theorem valuation_eq_implies_eq {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) (h : S.w d x = S.w d y) :
    S.base_valuation x = S.base_valuation y := by
  have hx0 := (S.base_valuation).ne_zero_iff.mpr hx
  have hy0 := (S.base_valuation).ne_zero_iff.mpr hy
  have hl : log_cubed_bound (S.base_valuation x) = log_cubed_bound (S.base_valuation y) := by rw [← S.size d x, ← S.size d y, h]
  exact le_antisymm (valuation_order_reflect_via_log_cubed_bound hx0 hy0 (S.valuation_int_zero x) (S.valuation_int_zero y) hl.le)
    (valuation_order_reflect_via_log_cubed_bound hy0 hx0 (S.valuation_int_zero y) (S.valuation_int_zero x) hl.ge)

theorem eighth_power_condition_permutation_invariance_valuation_monotone_map_permutation_3 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : sub_equiv_inductive D u) (σ : Perm (Fin 4)) : sub_equiv_inductive D (u ∘ σ) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp σ u
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (fun h => hij (σ.injective h))
  coprime_quadruple_derivative_nonzero := by
    obtain ⟨i, j, h⟩ := hu.coprime_quadruple_derivative_nonzero
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem valuation_sum_equality_conditions {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) {v : Fin 4 → F} (boolean_component_weight : sub_equiv_inductive D v) (h : witt_congruence_pair D (S.w d) v) :
    S.base_valuation (v 0 + v 1) ≤ S.base_valuation (v 3) ∧ S.base_valuation (v 2) = S.base_valuation (v 3) ∧ S.base_valuation (v 0) = S.base_valuation (v 1) := by
  obtain ⟨_, height_zero_one_bound, sum_ne_zero⟩ := h
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using boolean_component_weight.eq
  have h_sigma_prop : v 0 + v 1 ≠ 0 := boolean_component_weight.off 0 1 (by decide)
  refine ⟨valuation_strict_lt_implies_le S d h_sigma_prop (boolean_component_weight.ne 3) sum_ne_zero, ?_, ?_⟩
  · apply valuation_eq_implies_eq S d (boolean_component_weight.ne 2) (boolean_component_weight.ne 3)
    have e : v 2 = -(v 0 + v 1) - v 3 := by linear_combination hs
    rw [e, (S.w d).map_sub_eq_of_lt_right (by rwa [Valuation.map_neg])]
  · apply valuation_eq_implies_eq S d (boolean_component_weight.ne 0) (boolean_component_weight.ne 1)
    have e : v 0 = (v 0 + v 1) - v 1 := by ring
    rw [e, (S.w d).map_sub_eq_of_lt_right height_zero_one_bound]

theorem valuation_le_implies_le {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) {x y : F} (h : S.w d x ≤ S.w d y) : S.base_valuation x ≤ S.base_valuation y := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · exfalso; rw [hy, Valuation.map_zero] at h
    exact hx ((S.w d).zero_iff.mp (le_antisymm h zero_le'))
  apply valuation_order_reflect_via_log_cubed_bound ((S.base_valuation).ne_zero_iff.mpr hx) ((S.base_valuation).ne_zero_iff.mpr hy) (S.valuation_int_zero x)
      (S.valuation_int_zero y)
  rw [← S.size d x, ← S.size d y]
  exact valuation_log_cubed_monotone ((S.w d).ne_zero_iff.mpr hx) ((S.w d).ne_zero_iff.mpr hy) h

theorem valuation_bound_delta_one_and_neg_one {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} (ap : approximation_sequence 2
    w δ) :
    w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  have h1 := ap.mul 1 1
  have h0 := ap.add 0 0
  have hm := ap.add 1 (-1)
  simp only [Nat.cast_ofNat, mul_one, one_mul, map_one, add_zero, map_zero, max_self, mul_zero]
      at h1 h0 hm
  have e1 : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
  rw [e1, Valuation.map_neg] at h1
  have e0 : δ 0 - δ 0 - δ 0 = -δ 0 := by ring
  rw [e0, Valuation.map_neg] at h0
  have moller_character_formula : δ 0 = 0 := (w.zero_iff).mp (le_antisymm h0 zero_le')
  refine ⟨h1, ?_⟩
  have e : δ (-1) = -(δ (1 + -1) - δ 1 - δ (-1)) - δ 1 := by
    rw [add_neg_cancel, moller_character_formula]; ring
  rw [e]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ h1)
  rw [Valuation.map_neg]
  simpa [Valuation.map_neg] using hm

theorem antisymmetric_valuation_monotone_map_permutation_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) : delta_symbol_half D δ g h = -delta_symbol_half D δ h g := by
  unfold delta_symbol_half symbol; ring

theorem product_leibniz_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (ap : approximation_sequence 2 w δ) (h2 : (2 : F) ≠ 0) {g g' h : F} (hg : g ≠ 0)
    (hg' : g' ≠ 0) (hh : h ≠ 0) :
    w (delta_symbol_half D δ (g * g') h - delta_symbol_half D δ g h - delta_symbol_half D δ g' h) ≤ w (derivative_ratio_valuation_dichotomy_main D h) := by
  have e : delta_symbol_half D δ (g * g') h - delta_symbol_half D δ g h - delta_symbol_half D δ g' h =
      (δ (g * g') - g * δ g' - g' * δ g) / (g * g') * derivative_ratio_valuation_dichotomy_main D h / 2 := by
    unfold delta_symbol_half symbol derivative_ratio_valuation_dichotomy_main
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
    field_simp
    ring
  have hm := ap.mul g g'
  simp only [Nat.cast_ofNat] at hm
  have exists_lift_with_decomposition : (0 : Γ) < w 2 := zero_lt_iff.mpr ((w.ne_zero_iff).mpr h2)
  have h_weight_eq_4 : (0 : Γ) < w (g * g') := zero_lt_iff.mpr ((w.ne_zero_iff).mpr (mul_ne_zero hg hg'))
  rw [e, Valuation.map_div, Valuation.map_mul, Valuation.map_div, div_le_iff₀ exists_lift_with_decomposition,
    div_mul_eq_mul_div, div_le_iff₀ h_weight_eq_4, Valuation.map_mul]
  calc w (δ (g * g') - g * δ g' - g' * δ g) * w (derivative_ratio_valuation_dichotomy_main D h) ≤ w 2 * (w g * w g') * w (derivative_ratio_valuation_dichotomy_main D h) := by
        gcongr
    _ = _ := by ac_rfl

theorem unit_bound_valuation_monotone_map_permutation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (ap : approximation_sequence 2 w δ) (h2 : (2 : F) ≠ 0) (h : F) :
    w (delta_symbol_half D δ 1 h) ≤ w (derivative_ratio_valuation_dichotomy_main D h) ∧ w (delta_symbol_half D δ (-1) h) ≤ w (derivative_ratio_valuation_dichotomy_main D h) := by
  have exists_lift_with_decomposition : (0 : Γ) < w 2 := zero_lt_iff.mpr ((w.ne_zero_iff).mpr h2)
  obtain ⟨h1, hm1⟩ := valuation_bound_delta_one_and_neg_one ap
  have e1 : delta_symbol_half D δ 1 h = δ 1 * derivative_ratio_valuation_dichotomy_main D h / 2 := by
    unfold delta_symbol_half symbol derivative_ratio_valuation_dichotomy_main; rw [Derivation.map_one_eq_zero]; ring
  have em : delta_symbol_half D δ (-1) h = -(δ (-1) * derivative_ratio_valuation_dichotomy_main D h / 2) := by
    unfold delta_symbol_half symbol derivative_ratio_valuation_dichotomy_main; rw [map_neg, Derivation.map_one_eq_zero]; ring
  rw [e1, em, Valuation.map_neg, Valuation.map_div, Valuation.map_mul, Valuation.map_div,
    Valuation.map_mul]
  constructor
  · rw [div_le_iff₀ exists_lift_with_decomposition]
    calc w (δ 1) * w (derivative_ratio_valuation_dichotomy_main D h) ≤ w 2 * w (derivative_ratio_valuation_dichotomy_main D h) := by gcongr
      _ = _ := by ac_rfl
  · rw [div_le_iff₀ exists_lift_with_decomposition]
    calc w (δ (-1)) * w (derivative_ratio_valuation_dichotomy_main D h) ≤ w 2 * w (derivative_ratio_valuation_dichotomy_main D h) := by gcongr
      _ = _ := by ac_rfl

theorem neg_eq_valuation_monotone_map_permutation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) :
    derivative_ratio_valuation_dichotomy_main D (-x) = derivative_ratio_valuation_dichotomy_main D x := by
  unfold derivative_ratio_valuation_dichotomy_main; rw [map_neg, neg_div_neg_eq]

theorem neg_product_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (ap : approximation_sequence 2 w δ) (h2 : (2 : F) ≠ 0) {x y : F} (hx : x ≠ 0)
    (hy : y ≠ 0) : w (delta_symbol_half D δ (-x) (-y) - delta_symbol_half D δ x y) ≤ max (w (derivative_ratio_valuation_dichotomy_main D x)) (w (derivative_ratio_valuation_dichotomy_main D y)) := by
  have hny : -y ≠ 0 := neg_ne_zero.mpr hy
  have a1 := product_leibniz_bound D ap h2 (neg_ne_zero.mpr one_ne_zero) hx hny
  have a2 := (unit_bound_valuation_monotone_map_permutation D ap h2 (-y)).2
  have a3 := product_leibniz_bound D ap h2 (neg_ne_zero.mpr one_ne_zero) hy hx
  have a_le_t_minus_invR_times_J_with_Q := (unit_bound_valuation_monotone_map_permutation D ap h2 x).2
  rw [neg_eq_valuation_monotone_map_permutation] at a1 a2
  have e : delta_symbol_half D δ (-x) (-y) - delta_symbol_half D δ x y = (delta_symbol_half D δ (-1 * x) (-y) - delta_symbol_half D δ (-1) (-y) - delta_symbol_half D δ x
      (-y)) +
      delta_symbol_half D δ (-1) (-y) - (delta_symbol_half D δ (-1 * y) x - delta_symbol_half D δ (-1) x - delta_symbol_half D δ y x) - delta_symbol_half D δ (-1) x := by
    rw [antisymmetric_valuation_monotone_map_permutation_3 D δ x (-y), antisymmetric_valuation_monotone_map_permutation_3 D δ x y]
    simp only [neg_one_mul]; ring
  rw [e]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ (a_le_t_minus_invR_times_J_with_Q.trans (le_max_left _ _)))
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ (a3.trans (le_max_left _ _)))
  refine (Valuation.map_add _ _ _).trans (max_le ?_ (a2.trans (le_max_right _ _)))
  exact a1.trans (le_max_right _ _)

theorem inverse_identity_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (ap : approximation_sequence 2 w δ) (h2 : (2 : F) ≠ 0) {x y : F} (hx : x ≠ 0)
    (hy : y ≠ 0) : w (delta_symbol_half D δ x⁻¹ (y * x⁻¹) + delta_symbol_half D δ x y) ≤ max (w (derivative_ratio_valuation_dichotomy_main D x)) (w (derivative_ratio_valuation_dichotomy_main D (y * x⁻¹)))
        := by
  have hxi : x⁻¹ ≠ 0 := inv_ne_zero hx
  have hz : y * x⁻¹ ≠ 0 := mul_ne_zero hy hxi
  have a1 := product_leibniz_bound D ap h2 hx hxi hz
  have a2 := (unit_bound_valuation_monotone_map_permutation D ap h2 (y * x⁻¹)).1
  have a3 := product_leibniz_bound D ap h2 hy hxi hx
  have a_le_t_minus_invR_times_J_with_Q := product_leibniz_bound D ap h2 hx hxi hx
  have ackermann_bound_by_A := (unit_bound_valuation_monotone_map_permutation D ap h2 x).1
  rw [mul_inv_cancel₀ hx] at a1 a_le_t_minus_invR_times_J_with_Q
  have hs : delta_symbol_half D δ x x = 0 := by unfold delta_symbol_half symbol; ring
  have e : delta_symbol_half D δ x⁻¹ (y * x⁻¹) + delta_symbol_half D δ x y = -(delta_symbol_half D δ 1 (y * x⁻¹) - delta_symbol_half D δ x (y * x⁻¹) - delta_symbol_half D δ
      x⁻¹ (y * x⁻¹))
      + delta_symbol_half D δ 1 (y * x⁻¹) + (delta_symbol_half D δ (y * x⁻¹) x - delta_symbol_half D δ y x - delta_symbol_half D δ x⁻¹ x)
      - (delta_symbol_half D δ 1 x - delta_symbol_half D δ x x - delta_symbol_half D δ x⁻¹ x) + delta_symbol_half D δ 1 x := by
    rw [antisymmetric_valuation_monotone_map_permutation_3 D δ x (y * x⁻¹), antisymmetric_valuation_monotone_map_permutation_3 D δ x y, hs]; ring
  rw [e]
  refine (Valuation.map_add _ _ _).trans (max_le ?_ (ackermann_bound_by_A.trans (le_max_left _ _)))
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ (a_le_t_minus_invR_times_J_with_Q.trans (le_max_left _ _)))
  refine (Valuation.map_add _ _ _).trans (max_le ?_ (a3.trans (le_max_left _ _)))
  refine (Valuation.map_add _ _ _).trans (max_le ?_ (a2.trans (le_max_right _ _)))
  rw [Valuation.map_neg]; exact a1.trans (le_max_right _ _)

theorem delta_difference_valuation_bound_valuation_monotone_map_permutation {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (h2 : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    S.base_valuation (delta_symbol_half D (S.δ d) g h - delta_symbol_half D S.δ0 g h) ≤ max (S.base_valuation (derivative_ratio_valuation_dichotomy_main D g)) (S.base_valuation (derivative_ratio_valuation_dichotomy_main D h)) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have eg := hφ g
  have algebra_extension_property_valuation_approximation_main := hφ h
  simp only [Nat.cast_ofNat] at eg algebra_extension_property_valuation_approximation_main
  have e : delta_symbol_half D (S.δ d) g h - delta_symbol_half D S.δ0 g h =
      (S.δ d g - S.δ0 g - φ * D g) / g * derivative_ratio_valuation_dichotomy_main D h / 2 - (S.δ d h - S.δ0 h - φ * D h) / h * derivative_ratio_valuation_dichotomy_main D g /
          2 := by
    unfold delta_symbol_half symbol derivative_ratio_valuation_dichotomy_main; field_simp; ring
  have exists_lift_with_decomposition : (0 : Γ) < S.base_valuation 2 := zero_lt_iff.mpr ((S.base_valuation.ne_zero_iff).mpr h2)
  have h_weight_eq_4 : (0 : Γ) < S.base_valuation g := zero_lt_iff.mpr ((S.base_valuation.ne_zero_iff).mpr hg)
  have linear_map_diff : (0 : Γ) < S.base_valuation h := zero_lt_iff.mpr ((S.base_valuation.ne_zero_iff).mpr hh)
  rw [e]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · refine le_trans ?_ (le_max_right _ _)
    rw [Valuation.map_div, Valuation.map_mul, Valuation.map_div, div_le_iff₀ exists_lift_with_decomposition,
        div_mul_eq_mul_div,
      div_le_iff₀ h_weight_eq_4]
    calc S.base_valuation (S.δ d g - S.δ0 g - φ * D g) * S.base_valuation (derivative_ratio_valuation_dichotomy_main D h) ≤ S.base_valuation 2 * S.base_valuation g * S.base_valuation (derivative_ratio_valuation_dichotomy_main D h) :=
        by gcongr
      _ = _ := by ac_rfl
  · refine le_trans ?_ (le_max_left _ _)
    rw [Valuation.map_div, Valuation.map_mul, Valuation.map_div, div_le_iff₀ exists_lift_with_decomposition,
        div_mul_eq_mul_div,
      div_le_iff₀ linear_map_diff]
    calc S.base_valuation (S.δ d h - S.δ0 h - φ * D h) * S.base_valuation (derivative_ratio_valuation_dichotomy_main D g) ≤ S.base_valuation 2 * S.base_valuation h * S.base_valuation (derivative_ratio_valuation_dichotomy_main D g) :=
        by gcongr
      _ = _ := by ac_rfl

theorem minus_bound_valuation_monotone_map_permutation (hA : polynomial_data_structure) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D) (q0 :
        F → F)
    (q : S.Dir → F → F) (hB : ∃ t, alg_indep_data_algebraic_independence_bounding S t) (zero_character_bounded_denominator : q_add_mul_structure S.base_valuation S.δ0 q0)
    (hq : ∀ d, q_add_mul_structure (S.w d) (S.δ d) (q d)) (d : S.Dir) (v : Fin 4 → F) (boolean_component_weight : sub_equiv_inductive D v)
    (hn : witt_congruence_pair D (S.w d) v) (h_9 : (2 : F) ≠ 0) :
    S.base_valuation (specific_cross_term D S.δ0 q0 v - normalized_cross_term D (S.δ d) (q d) v) ≤
      S.base_valuation 2 * size D S.base_valuation S.δ0 (-v 1 / v 3) (-v 2 / v 3) ^ 2 := by
  have box_extension_bound := valuation_sum_equality_conditions S d boolean_component_weight hn
  set b := (v 0 + v 1) / v 3 with b_def_3
  set U := -v 1 / v 3 with hU
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using boolean_component_weight.eq
  have h3 := boolean_component_weight.ne 3
  have e1 : -v 2 / v 3 = 1 + b := by
    rw [b_def_3]; field_simp; linear_combination -hs
  have h_bound_26 : U ≠ 0 := by rw [hU]; exact div_ne_zero (neg_ne_zero.mpr (boolean_component_weight.ne 1)) h3
  have corollary_Q : b ≠ 0 := div_ne_zero (boolean_component_weight.off 0 1 (by decide)) h3
  have h_one_add_b_ne_zero : (1 + b) ≠ 0 := by rw [← e1]; exact div_ne_zero (neg_ne_zero.mpr (boolean_component_weight.ne 2)) h3
  obtain ⟨_, height_zero_one_bound, sum_ne_zero⟩ := hn
  have weight_pos_x : (0 : Γ) < S.w d (v 3) := zero_lt_iff.mpr (((S.w d).ne_zero_iff).mpr h3)
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : S.w d b ≤ 1 := by
    rw [b_def_3, Valuation.map_div, div_le_iff₀ weight_pos_x, one_mul]; exact sum_ne_zero.le
  have h_w_sum_lt_norm : S.w d (v 2) = S.w d (v 3) := by
    have e : v 2 = -(v 0 + v 1) - v 3 := by linear_combination hs
    rw [e, (S.w d).map_sub_eq_of_lt_right (by rwa [Valuation.map_neg])]
  have s_w_d_one_plus_b : S.w d (1 + b) = 1 := by
    rw [← e1, Valuation.map_div, Valuation.map_neg, h_w_sum_lt_norm, div_self weight_pos_x.ne']
  have h1b : S.base_valuation (1 + b) = 1 := by
    have h_delta_nonzero : S.base_valuation (v 3) ≠ 0 := (S.base_valuation.ne_zero_iff).mpr h3
    rw [← e1, Valuation.map_div, Valuation.map_neg, box_extension_bound.2.1, div_self h_delta_nonzero]
  have h2 : S.base_valuation 2 < 1 := by simpa using S.small
  have h_derivation_kernel : S.w d 2 < 1 := by
    by_contra hc
    rw [not_lt] at hc
    have := valuation_le_implies_le S d (x := 1) (y := 2) (by rwa [Valuation.map_one])
    rw [Valuation.map_one] at this
    exact absurd h2 (not_lt.mpr this)
  have hL := (hA.2.1 K F D u hu (S.w d) (S.δ d) (q d) h_derivation_kernel (S.ap d) (hq d) U b U h_bound_26 corollary_Q
      h_bound_26).2.2.2 homogeneous_poly_eval_bound_galois_valuation_analytic_structure s_w_d_one_plus_b
  have neg_log_finite_place := hA.2.2.2 K F D u hu S q0 q hB zero_character_bounded_denominator hq d U (1 + b) h_bound_26 h_one_add_b_ne_zero
  rw [e1]
  set s := size D S.base_valuation S.δ0 U (1 + b) with h_sigma_over_sqrt_m
  have h_sum_le_l : S.base_valuation (derivative_ratio_valuation_dichotomy_main D U) ≤ s := le_max_of_le_right (le_max_left _ _)
  set N := (1 + b) ^ 2 * submodule_x D (S.δ d) (q d) U (1 + b) - b ^ 2 * submodule_x D (S.δ d) (q d) U b -
    b * derivative_ratio_valuation_dichotomy_main D U * (derivative_ratio_valuation_dichotomy_main D b - derivative_ratio_valuation_dichotomy_main D U) with card_def_x
  have hN : S.base_valuation N ≤ S.base_valuation 2 * s ^ 2 := by
    by_cases hM : S.w d (delta_symbol_half D (S.δ d) U (1 + b)) ≤ S.w d (derivative_ratio_valuation_dichotomy_main D U)
    · rw [max_eq_right hM] at hL
      have ht := valuation_le_implies_le S d (x := N) (y := 2 * derivative_ratio_valuation_dichotomy_main D U * derivative_ratio_valuation_dichotomy_main D U)
        (by rw [Valuation.map_mul, Valuation.map_mul]; exact hL)
      rw [Valuation.map_mul, Valuation.map_mul, mul_assoc] at ht
      refine ht.trans ?_
      rw [sq]; gcongr
    · rw [max_eq_left (not_le.mp hM).le] at hL
      have ht := valuation_le_implies_le S d (x := N) (y := 2 * delta_symbol_half D (S.δ d) U (1 + b) * derivative_ratio_valuation_dichotomy_main D U)
        (by rw [Valuation.map_mul, Valuation.map_mul]; exact hL)
      rw [Valuation.map_mul, Valuation.map_mul, mul_assoc] at ht
      refine ht.trans ?_
      have hj : S.base_valuation (delta_symbol_half D (S.δ d) U (1 + b)) ≤ s := by
        have e : delta_symbol_half D (S.δ d) U (1 + b) = (delta_symbol_half D (S.δ d) U (1 + b) - delta_symbol_half D S.δ0 U (1 + b)) + delta_symbol_half D
            S.δ0 U (1 + b) := by
          ring
        rw [e]
        refine (Valuation.map_add _ _ _).trans (max_le ?_ (le_max_left _ _))
        exact (delta_difference_valuation_bound_valuation_monotone_map_permutation S d h_9 h_bound_26 h_one_add_b_ne_zero).trans (le_max_right _ _)
      rw [sq]; gcongr
  have key : specific_cross_term D S.δ0 q0 v - normalized_cross_term D (S.δ d) (q d) v =
      -(submodule_x D (S.δ d) (q d) U (1 + b) - submodule_x D S.δ0 q0 U (1 + b)) + N / (1 + b) ^ 2 := by
    have h_place_product : specific_cross_term D S.δ0 q0 v = submodule_x D S.δ0 q0 U (1 + b) := by unfold specific_cross_term; rw [e1]
    have cross_term_eq : normalized_cross_term D (S.δ d) (q d) v =
        (b ^ 2 * submodule_x D (S.δ d) (q d) U b + b * derivative_ratio_valuation_dichotomy_main D U * (derivative_ratio_valuation_dichotomy_main D b - derivative_ratio_valuation_dichotomy_main D U)) / (1 + b) ^ 2 := rfl
    rw [h_place_product, cross_term_eq, card_def_x]; field_simp; ring
  rw [key]
  refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
  · rw [Valuation.map_neg]; exact neg_log_finite_place
  · rw [Valuation.map_div, map_pow, h1b, one_pow, div_one]; exact hN

theorem permutation_invariant_valuation_monotone_map_permutation {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) (τ : Perm
    (Fin 4)) :
    norm_sup w (v ∘ τ) = norm_sup w v := by
  unfold norm_sup
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ (τ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((v ∘ τ) i)) (Finset.mem_univ (τ.symm i))
    simpa using this

theorem permutation_invariant_valuation_monotone_map_permutation_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (τ : Perm (Fin 4)) : pair_sup D w (v ∘ τ) = pair_sup D w v := by
  unfold pair_sup pp
  rw [permutation_invariant_valuation_monotone_map_permutation]
  apply le_antisymm
  · exact Finset.sup_le fun c _ => Finset.le_sup
      (f := fun c : Fin 4 × Fin 4 => w (v c.1 * v c.2 * derivative_ratio_valuation_dichotomy_main D (v c.1 / v c.2) ^ 7) / norm_sup w v ^ 2)
      (Finset.mem_univ (τ c.1, τ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup
      (f := fun c : Fin 4 × Fin 4 => w ((v ∘ τ) c.1 * (v ∘ τ) c.2 * derivative_ratio_valuation_dichotomy_main D ((v ∘ τ) c.1 / (v ∘ τ)
          c.2) ^ 7) /
        norm_sup w v ^ 2) (Finset.mem_univ (τ.symm c.1, τ.symm c.2))
    simpa using this

theorem valuation_product_ratio_identity_valuation_monotone_map_permutation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) {v : Fin 4 → F} (boolean_component_weight : ∀ i, v i ≠ 0) (h0 : w (v 0) = norm_sup w v) (i j k : Fin 4)
    (hp : (∏ i, v i) = v 0 * v i * v j * v k) :
    w ((∏ i, v i) ^ 2 * derivative_ratio_valuation_dichotomy_main D (v i / v j) ^ 14 / v 0 ^ 8) = pp D w v i j ^ 2 * w (v k / v 0) ^ 2
        := by
  unfold pp
  rw [← h0, hp]
  have h_val_bound_25 := boolean_component_weight 0
  have e : (v 0 * v i * v j * v k) ^ 2 * derivative_ratio_valuation_dichotomy_main D (v i / v j) ^ 14 / v 0 ^ 8 =
      (v i * v j * derivative_ratio_valuation_dichotomy_main D (v i / v j) ^ 7 / v 0 ^ 2) ^ 2 * (v k / v 0) ^ 2 := by
    field_simp
  rw [e]
  simp only [map_mul, map_pow, map_div₀]

theorem valuation_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) {v : Fin 4 → F} (boolean_component_weight : ∀ i, v i ≠ 0) (h0 : w (v 0) = norm_sup w v) :
    w ((∏ i, v i) ^ 2 * delta_symbol_half D δ (v 1 / v 3) (v 2 / v 3) ^ 14 / v 0 ^ 8) = product_weight D w δ v ^ 2 := by
  unfold product_weight
  rw [← h0]
  have h_val_bound_25 := boolean_component_weight 0
  have e : (∏ i, v i) ^ 2 * delta_symbol_half D δ (v 1 / v 3) (v 2 / v 3) ^ 14 / v 0 ^ 8 =
      ((∏ i, v i) * delta_symbol_half D δ (v 1 / v 3) (v 2 / v 3) ^ 7 / v 0 ^ 4) ^ 2 := by
    field_simp
  rw [e]
  simp only [map_mul, map_pow, map_div₀]

theorem permutation_equality (hS : nonzero_symmetric_valuation) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1)
    (ap : approximation_sequence 2 w δ) (fr : q_add_mul_structure w δ q) {v : Fin 4 → F} (boolean_component_weight : sub_equiv_inductive D v) (τ : Perm (Fin 4))
    (hz : cross_pair_norm D w (v ∘ τ) < pair_sup D w v) : total_rank_sum D w δ v = key_bound D w δ (v ∘ τ) := by
  rw [← (hS K F D v boolean_component_weight w δ q h2 ap fr).2.1 τ]
  exact (hS K F D (v ∘ τ) (eighth_power_condition_permutation_invariance_valuation_monotone_map_permutation_3 boolean_component_weight τ) w δ q h2 ap fr).2.2 (by rwa [permutation_invariant_valuation_monotone_map_permutation_2])

theorem eq_valuation_monotone_map_permutation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (t : Fin 4 → F) (hn : ¬ witt_congruence_pair D w t) (h0 : w (t 0) = norm_sup w t) :
    case_bound D w δ t = product_weight D w δ t := by
  unfold case_bound; rw [if_neg hn, if_pos h0]

theorem valuation_ratio_power_identity {F : Type} [Field F] (w : Valuation F Γ) (t : Fin 4 → F) (e : Γ)
    (height_zero_one_bound : w (t 0 + t 1) = norm_sup w t) (eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio w t = 1) (hA : norm_sup w t ≠ 0) :
    ((w (t 0 + t 1) / norm_sup w t) ^ 7 * e ^ 2 / min_pair_ratio w t ^ 5) ^ 7 = e ^ 14 := by
  rw [height_zero_one_bound, div_self hA, eval2_homogeneous_scaling_compatible_embedding_lifting]; simp only [one_pow, one_mul, div_one]; rw [← pow_mul]

theorem valuation_power_bound_with_valuation_condition {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (t : Fin 4 → F) :
    case_bound D w δ t ^ 14 ≤ key_bound D w δ t ∧ (w (t 0 + t 1) = norm_sup w t → min_pair_ratio w t = 1 → norm_sup w t ≠ 0 →
      pair_sup D w t ^ 14 ≤ key_bound D w δ t) := by
  refine ⟨le_max_of_le_right (le_max_right _ _), fun height_zero_one_bound eval2_homogeneous_scaling_compatible_embedding_lifting hA => ?_⟩
  unfold key_bound
  rw [valuation_ratio_power_identity w t _ height_zero_one_bound eval2_homogeneous_scaling_compatible_embedding_lifting hA]
  exact le_max_of_le_left (le_max_right _ _)

theorem valuation_seventh_power_le_fourteenth {y e : Γ} (h : y ≤ e ^ 2) : y ^ 7 ≤ e ^ 14 :=
  (pow_le_pow_left' h 7).trans_eq (by rw [← pow_mul])

theorem valuation_monotone_z_power {F : Type} [Field F] (w : Valuation F Γ) (P a : F) {z z' : F}
    (h : w z ≤ w z') : w (P ^ 2 * z ^ 14 / a ^ 8) ≤ w (P ^ 2 * z' ^ 14 / a ^ 8) := by
  simp only [map_div₀, map_mul, map_pow]
  gcongr
  all_goals exact zero_le'

theorem main_valuation_triple_bound (hS : nonzero_symmetric_valuation) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1)
    (ap : approximation_sequence 2 w δ) (fr : q_add_mul_structure w δ q) {v : Fin 4 → F} (boolean_component_weight : sub_equiv_inductive D v) (h_9 : (2 : F) ≠ 0)
    (h0 : w (v 0) = norm_sup w v) (height_zero_one_bound : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3))
    (hb : w (v 0 + v 1) ≤ w (v 3)) (cubic_diophantine_bound_for_helper_fn : ∀ i, ¬ witt_congruence_pair D w (good_tuple_drop i v)) :
    w ((∏ i, v i) ^ 2 * derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) ^ 14 / v 0 ^ 8) ^ 7 ≤ total_rank_sum D w δ v ∧
    w ((∏ i, v i) ^ 2 * derivative_ratio_valuation_dichotomy_main D (v 2 / v 3) ^ 14 / v 0 ^ 8) ^ 7 ≤ total_rank_sum D w δ v ∧
    w ((∏ i, v i) ^ 2 * delta_symbol_half D δ (v 1 / v 3) (v 2 / v 3) ^ 14 / v 0 ^ 8) ^ 7 ≤ total_rank_sum D w δ v := by
  have kernel_nonzero_3 := boolean_component_weight.ne
  have nonneg_eight_m0 : (∏ i, v i) = v 0 * v 1 * v 2 * v 3 := Fin.prod_univ_four _
  have h_lift_3 := valuation_product_ratio_identity_valuation_monotone_map_permutation D w kernel_nonzero_3 h0 1 3 2 (by rw [nonneg_eight_m0]; ring)
  have h_iterate_lt := valuation_product_ratio_identity_valuation_monotone_map_permutation D w kernel_nonzero_3 h0 2 3 1 (by rw [nonneg_eight_m0]; ring)
  have valuation_ratio_id := valuation_product_ratio_identity_valuation_monotone_map_permutation D w kernel_nonzero_3 h0 2 1 3 (by rw [nonneg_eight_m0]; ring)
  have h_eval_split := valuation_identity D w δ kernel_nonzero_3 h0
  have h_poly_coeff_nonneg : w (v 0) ≠ 0 := (w.ne_zero_iff).mpr (kernel_nonzero_3 0)
  have hle : ∀ i, w (v i) ≤ w (v 0) := fun i => h0 ▸ Finset.le_sup (f := fun i => w (v i))
      (Finset.mem_univ i)
  have hr : ∀ i, w (v i / v 0) ≤ 1 := fun i => by
    rw [Valuation.map_div, div_le_iff₀ (zero_lt_iff.mpr h_poly_coeff_nonneg), one_mul]; exact hle i
  have hr1 : w (v 1 / v 0) = 1 := by rw [Valuation.map_div, ← height_zero_one_bound, div_self h_poly_coeff_nonneg]
  have hpp : ∀ i j, pp D w v i j ≤ pair_sup D w v := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
  have x_le_x_cubed : pp D w v 1 3 ^ 2 * w (v 2 / v 0) ^ 2 ≤ pair_sup D w v ^ 2 := by
    calc pp D w v 1 3 ^ 2 * w (v 2 / v 0) ^ 2 ≤ pair_sup D w v ^ 2 * 1 ^ 2 := by
          gcongr
          · exact hpp 1 3
          · exact hr 2
      _ = _ := by rw [one_pow, mul_one]
  have x_sq_le_cube : pp D w v 2 3 ^ 2 * w (v 1 / v 0) ^ 2 ≤ pair_sup D w v ^ 2 := by
    rw [hr1, one_pow, mul_one]; gcongr; exact hpp 2 3
  have iterate_bound_3 : pp D w v 2 1 ^ 2 * w (v 3 / v 0) ^ 2 ≤ pair_sup D w v ^ 2 := by
    calc pp D w v 2 1 ^ 2 * w (v 3 / v 0) ^ 2 ≤ pair_sup D w v ^ 2 * 1 ^ 2 := by
          gcongr
          · exact hpp 2 1
          · exact hr 3
      _ = _ := by rw [one_pow, mul_one]

  have h_weight_pow_eq : ∀ t : Fin 4 → F, (product_weight D w δ t ^ 2) ^ 7 = product_weight D w δ t ^ 14 := fun t => by rw [←
      pow_mul]
  have h_kronecker_ne_zero_2 : w (v 2 / v 0) = w (v 3 / v 0) := by rw [Valuation.map_div, Valuation.map_div, h23]
  have hρ : w (v 3 / v 0) ≠ 0 := (w.ne_zero_iff).mpr (div_ne_zero (kernel_nonzero_3 3) (kernel_nonzero_3 0))
  rw [h_lift_3, h_iterate_lt]
  by_cases hz : exists_small_pair D w v
  swap
  · have hR : total_rank_sum D w δ v =
        max (pair_sup D w v) (Finset.univ.sup fun k => product_weight D w δ (v ∘ Equiv.swap 0 k)) ^ 14 := by
      unfold total_rank_sum; rw [dif_neg hz]
    rw [hR, h_eval_split, h_weight_pow_eq]
    have hjk : product_weight D w δ v ≤ Finset.univ.sup fun k => product_weight D w δ (v ∘ Equiv.swap 0 k) := by
      have := Finset.le_sup (f := fun k => product_weight D w δ (v ∘ Equiv.swap 0 k)) (Finset.mem_univ 0)
      simpa [Equiv.swap_self] using this
    refine ⟨valuation_seventh_power_le_fourteenth (x_le_x_cubed.trans ?_), valuation_seventh_power_le_fourteenth (x_sq_le_cube.trans ?_), ?_⟩
    · gcongr; exact le_max_left _ _
    · gcongr; exact le_max_left _ _
    · gcongr; exact hjk.trans (le_max_right _ _)
  obtain ⟨i, hi⟩ := hz
  fin_cases i
  ·
    have ht : good_tuple_drop 0 v = v := by funext j; simp [good_tuple_drop]
    change cross_pair_norm D w (good_tuple_drop 0 v) < pair_sup D w v at hi
    rw [ht] at hi
    have quadratic_form_real_part_nonnegativity := cubic_diophantine_bound_for_helper_fn 0
    rw [ht] at quadratic_form_real_part_nonnegativity
    rw [(hS K F D v boolean_component_weight w δ q h2 ap fr).2.2 hi, h_eval_split, h_weight_pow_eq]
    have he : w (v 0 + v 1) = w (v 3) :=
      le_antisymm hb (not_lt.mp fun hlt => quadratic_form_real_part_nonnegativity ⟨hi, lt_of_lt_of_le hlt ((hle 3).trans height_zero_one_bound.le), hlt⟩)
    have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio w v = w (v 3 / v 0) := by
      unfold min_pair_ratio
      rw [← height_zero_one_bound, max_self, h23, max_self, min_eq_right (hle 3), ← h0, Valuation.map_div]
    have iterated_tower_bounds_2 : (w (v 3 / v 0) ^ 2 * pair_sup D w v ^ 2) ^ 7 ≤ key_bound D w δ v := by
      calc (w (v 3 / v 0) ^ 2 * pair_sup D w v ^ 2) ^ 7 =
            ((w (v 0 + v 1) / norm_sup w v) ^ 7 * pair_sup D w v ^ 2 / min_pair_ratio w v ^ 5) ^ 7 := by
            rw [he, eval2_homogeneous_scaling_compatible_embedding_lifting, ← h0, ← Valuation.map_div]
            congr 1
            symm
            rw [div_eq_iff (pow_ne_zero 5 hρ), mul_right_comm, ← pow_add]
        _ ≤ key_bound D w δ v := by unfold key_bound; exact le_max_of_le_left (le_max_right _ _)
    refine ⟨(pow_le_pow_left' ?_ 7).trans iterated_tower_bounds_2, ?_, ?_⟩
    · rw [h_kronecker_ne_zero_2, mul_comm]; gcongr; exact hpp 1 3
    · refine le_trans ?_ ((le_max_left _ _).trans (le_max_left _ _ : _ ≤ key_bound D w δ v))
      rw [hr1, one_pow, mul_one, sq]
      exact pow_le_pow_left' (mul_le_mul' (hpp 2 3) (le_max_right _ _)) 7
    · have h := (valuation_power_bound_with_valuation_condition D w δ v).1
      rwa [eq_valuation_monotone_map_permutation D w δ v quadratic_form_real_part_nonnegativity h0] at h
  ·
    change cross_pair_norm D w (good_tuple_drop 1 v) < pair_sup D w v at hi
    have hR := permutation_equality hS D w δ q h2 ap fr boolean_component_weight (Equiv.swap 1 (Fin.succ 1)) hi
    change total_rank_sum D w δ v = key_bound D w δ (good_tuple_drop 1 v) at hR
    have hnt := cubic_diophantine_bound_for_helper_fn 1
    set t := good_tuple_drop 1 v with t_def
    have t0 : t 0 = v 0 := by simp [t_def, good_tuple_drop, Equiv.swap_apply_of_ne_of_ne]
    have t1 : t 1 = v 2 := by simp [t_def, good_tuple_drop]
    have t2 : t 2 = v 1 := by simp [t_def, good_tuple_drop]
    have bound_on_bind_one_pow_lie_lattice_entry_bounds : t 3 = v 3 := by simp [t_def, good_tuple_drop, Equiv.swap_apply_of_ne_of_ne]
    have hnA : norm_sup w t = norm_sup w v := permutation_invariant_valuation_monotone_map_permutation w v _
    have h_poly_range_eq_3 : pair_sup D w t = pair_sup D w v := permutation_invariant_valuation_monotone_map_permutation_2 D w v _
    have is_match_at : cross_pair_norm D w t < pair_sup D w t := by rw [h_poly_range_eq_3]; exact hi
    have he : w (t 0 + t 1) = norm_sup w t := by
      rw [t0, t1, hnA, ← h0]
      rcases (hle 2).lt_or_eq with hlt | heq
      · exact w.map_add_eq_of_lt_left hlt
      · refine le_antisymm ((w.map_add _ _).trans (max_le le_rfl (hle 2))) ?_
        by_contra hc
        rw [not_le] at hc
        refine hnt ⟨is_match_at, ?_, ?_⟩
        · rw [t0, t1, heq]; exact hc
        · rw [t0, t1, bound_on_bind_one_pow_lie_lattice_entry_bounds, ← h23, heq]; exact hc
    have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio w t = 1 := by
      unfold min_pair_ratio
      rw [t0, t1, t2, bound_on_bind_one_pow_lie_lattice_entry_bounds, hnA, ← h0, ← height_zero_one_bound, max_eq_left (hle 2), max_eq_left (hle 3), min_self,
          div_self h_poly_coeff_nonneg]
    have hT := (valuation_power_bound_with_valuation_condition D w δ t).2 he eval2_homogeneous_scaling_compatible_embedding_lifting (by rw [hnA, ← h0]; exact h_poly_coeff_nonneg)
    rw [h_poly_range_eq_3] at hT
    have existence_special_eigenvector : (∏ i, t i) = ∏ i, v i := by
      simp only [t_def, good_tuple_drop, Function.comp]; exact Equiv.prod_comp _ v
    have hjk : product_weight D w δ t = product_weight D w δ v := by
      unfold product_weight
      rw [hnA, existence_special_eigenvector, t1, t2, bound_on_bind_one_pow_lie_lattice_entry_bounds, antisymmetric_valuation_monotone_map_permutation_3 D δ (v 2 / v 3), Odd.neg_pow (by decide),
          mul_neg,
        Valuation.map_neg]
    have hjs := (valuation_power_bound_with_valuation_condition D w δ t).1
    rw [eq_valuation_monotone_map_permutation D w δ t hnt (by rw [t0, hnA, h0]), hjk] at hjs
    rw [hR, h_eval_split, h_weight_pow_eq]
    exact ⟨(valuation_seventh_power_le_fourteenth x_le_x_cubed).trans hT, (valuation_seventh_power_le_fourteenth x_sq_le_cube).trans hT, hjs⟩
  ·
    change cross_pair_norm D w (good_tuple_drop 2 v) < pair_sup D w v at hi
    have hR := permutation_equality hS D w δ q h2 ap fr boolean_component_weight (Equiv.swap 1 (Fin.succ 2)) hi
    change total_rank_sum D w δ v = key_bound D w δ (good_tuple_drop 2 v) at hR
    have hnt := cubic_diophantine_bound_for_helper_fn 2
    set t := good_tuple_drop 2 v with t_def
    have t0 : t 0 = v 0 := by simp [t_def, good_tuple_drop, Equiv.swap_apply_of_ne_of_ne]
    have t1 : t 1 = v 3 := by simp [t_def, good_tuple_drop]
    have t2 : t 2 = v 2 := by simp [t_def, good_tuple_drop, Equiv.swap_apply_of_ne_of_ne]
    have bound_on_bind_one_pow_lie_lattice_entry_bounds : t 3 = v 1 := by simp [t_def, good_tuple_drop]
    have hnA : norm_sup w t = norm_sup w v := permutation_invariant_valuation_monotone_map_permutation w v _
    have h_poly_range_eq_3 : pair_sup D w t = pair_sup D w v := permutation_invariant_valuation_monotone_map_permutation_2 D w v _
    have is_match_at : cross_pair_norm D w t < pair_sup D w t := by rw [h_poly_range_eq_3]; exact hi
    have he : w (t 0 + t 1) = norm_sup w t := by
      rw [t0, t1, hnA, ← h0]
      rcases (hle 3).lt_or_eq with hlt | heq
      · exact w.map_add_eq_of_lt_left hlt
      · refine le_antisymm ((w.map_add _ _).trans (max_le le_rfl (hle 3))) ?_
        by_contra hc
        rw [not_le] at hc
        refine hnt ⟨is_match_at, ?_, ?_⟩
        · rw [t0, t1, heq]; exact hc
        · rw [t0, t1, bound_on_bind_one_pow_lie_lattice_entry_bounds, ← height_zero_one_bound]; exact hc
    have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio w t = 1 := by
      unfold min_pair_ratio
      rw [t0, t1, t2, bound_on_bind_one_pow_lie_lattice_entry_bounds, hnA, ← h0, ← height_zero_one_bound, max_eq_left (hle 3), max_eq_right (hle 2), min_self,
          div_self h_poly_coeff_nonneg]
    have hT := (valuation_power_bound_with_valuation_condition D w δ t).2 he eval2_homogeneous_scaling_compatible_embedding_lifting (by rw [hnA, ← h0]; exact h_poly_coeff_nonneg)
    rw [h_poly_range_eq_3] at hT
    have existence_special_eigenvector : (∏ i, t i) = ∏ i, v i := by
      simp only [t_def, good_tuple_drop, Function.comp]; exact Equiv.prod_comp _ v
    have hjs := (valuation_power_bound_with_valuation_condition D w δ t).1
    rw [eq_valuation_monotone_map_permutation D w δ t hnt (by rw [t0, hnA, h0])] at hjs
    have h_aeval_ne_zero := valuation_identity D w δ (v := t)
      (fun i => by simp only [t_def, good_tuple_drop, Function.comp]; exact kernel_nonzero_3 _)
      (by rw [t0, hnA, h0])
    rw [existence_special_eigenvector, t0, t1, t2, bound_on_bind_one_pow_lie_lattice_entry_bounds] at h_aeval_ne_zero
    have hx : v 1 / v 3 ≠ 0 := div_ne_zero (kernel_nonzero_3 1) (kernel_nonzero_3 3)
    have hy : v 2 / v 3 ≠ 0 := div_ne_zero (kernel_nonzero_3 2) (kernel_nonzero_3 3)
    have hinv := inverse_identity_bound D ap h_9 hx hy
    have e1 : (v 1 / v 3)⁻¹ = v 3 / v 1 := inv_div _ _
    have e2 : v 2 / v 3 * (v 3 / v 1) = v 2 / v 1 := by
      have := kernel_nonzero_3 3; field_simp
    rw [e1, e2] at hinv
    have h_degree_bound : w (delta_symbol_half D δ (v 1 / v 3) (v 2 / v 3)) ≤
        max (w (delta_symbol_half D δ (v 3 / v 1) (v 2 / v 1))) (max (w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3))) (w (derivative_ratio_valuation_dichotomy_main D (v 2 / v
            1)))) := by
      have e : delta_symbol_half D δ (v 1 / v 3) (v 2 / v 3) =
          (delta_symbol_half D δ (v 3 / v 1) (v 2 / v 1) + delta_symbol_half D δ (v 1 / v 3) (v 2 / v 3)) - delta_symbol_half D δ (v 3 / v 1)
                             (v 2 / v 1) := by
        ring
      rw [e]
      exact (w.map_sub _ _).trans (max_le (hinv.trans (le_max_right _ _)) (le_max_left _ _))
    rw [hR]
    refine ⟨(valuation_seventh_power_le_fourteenth x_le_x_cubed).trans hT, (valuation_seventh_power_le_fourteenth x_sq_le_cube).trans hT, ?_⟩
    rcases le_max_iff.mp h_degree_bound with h | h
    · refine (pow_le_pow_left' (valuation_monotone_z_power w _ _ h) 7).trans ?_
      rw [h_aeval_ne_zero, h_weight_pow_eq]; exact hjs
    rcases le_max_iff.mp h with h | h
    · refine (pow_le_pow_left' (valuation_monotone_z_power w _ _ h) 7).trans ?_
      rw [h_lift_3]; exact (valuation_seventh_power_le_fourteenth x_le_x_cubed).trans hT
    · refine (pow_le_pow_left' (valuation_monotone_z_power w _ _ h) 7).trans ?_
      rw [valuation_ratio_id]; exact (valuation_seventh_power_le_fourteenth iterate_bound_3).trans hT

theorem valuation_X_bound_via_z {F : Type} [Field F] (w : Valuation F Γ) {X z P a : F} (ha : a ≠ 0)
    (h : w X ≤ w 2 * w z ^ 2) :
    w (P ^ 2 * (X / a) ^ 7 / a) ≤ w 2 ^ 7 * w (P ^ 2 * z ^ 14 / a ^ 8) := by
  have e : P ^ 2 * (X / a) ^ 7 / a = P ^ 2 * X ^ 7 / a ^ 8 := by field_simp
  rw [e]
  simp only [map_div₀, map_mul, map_pow]
  calc w P ^ 2 * w X ^ 7 / w a ^ 8 ≤ w P ^ 2 * (w 2 * w z ^ 2) ^ 7 / w a ^ 8 := by
        gcongr
        all_goals exact zero_le'
    _ = w 2 ^ 7 * (w P ^ 2 * w z ^ 14 / w a ^ 8) := by
        rw [mul_pow, ← pow_mul, show 2 * 7 = 14 from rfl, mul_div_assoc, mul_div_assoc,
            mul_div_assoc,
          mul_left_comm]

theorem permutation_valuation_difference_bound (hA : polynomial_data_structure) (hS : nonzero_symmetric_valuation) (hN : permutation_existence_and_bound) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, alg_indep_data_algebraic_independence_bounding S t) (zero_character_bounded_denominator : q_add_mul_structure S.base_valuation S.δ0 q0) (hq : ∀ d, q_add_mul_structure (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : witt_congruence_pair D (S.w d) (u ∘ σ)) (h_coeff_eq_9 : ¬ witt_congruence_pair D S.base_valuation (u ∘ σ)) (cubic_diophantine_bound_for_helper_fn : (∀ i, ¬ witt_congruence_pair D S.base_valuation (good_tuple_drop i (u ∘ σ))))
    (k_nonneg : S.base_valuation ((u ∘ σ) 0) = norm_sup S.base_valuation (u ∘ σ)) :
    valuation_lt_r S.base_valuation u ((specific_cross_term D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) - (normalized_cross_term D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0)) ≤ S.base_valuation 2 ^ 49 * total_rank_sum D S.base_valuation S.δ0 u := by
  have boolean_component_weight := eighth_power_condition_permutation_invariance_valuation_monotone_map_permutation_3 hu σ
  have h_9 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    intro h0; apply h; rw [map_ofNat, map_zero]; exact h0
  have h2 : S.base_valuation 2 < 1 := by simpa using S.small
  have box_extension_bound := valuation_sum_equality_conditions S d boolean_component_weight h1
  have construction_bound := minus_bound_valuation_monotone_map_permutation hA D u hu S q0 q hB zero_character_bounded_denominator hq d (u ∘ σ) boolean_component_weight h1 h_9
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure := main_valuation_triple_bound hS D S.base_valuation S.δ0 q0 h2 S.alpha_idempotent_on_projection zero_character_bounded_denominator boolean_component_weight h_9 k_nonneg box_extension_bound.2.2 box_extension_bound.2.1
      box_extension_bound.1 cubic_diophantine_bound_for_helper_fn
  have h_matrix_eq : total_rank_sum D S.base_valuation S.δ0 u = total_rank_sum D S.base_valuation S.δ0 (u ∘ σ) :=
    ((hS K F D u hu S.base_valuation S.δ0 q0 h2 S.alpha_idempotent_on_projection zero_character_bounded_denominator).2.1 σ).symm
  set v := u ∘ σ with v_def_x
  have kernel_nonzero_3 := boolean_component_weight.ne
  have hx : v 1 / v 3 ≠ 0 := div_ne_zero (kernel_nonzero_3 1) (kernel_nonzero_3 3)
  have hy : v 2 / v 3 ≠ 0 := div_ne_zero (kernel_nonzero_3 2) (kernel_nonzero_3 3)
  have log_height_upper_bound_height_bounds_and_monotonicity : size D S.base_valuation S.δ0 (-v 1 / v 3) (-v 2 / v 3) ≤
      max (S.base_valuation (delta_symbol_half D S.δ0 (v 1 / v 3) (v 2 / v 3))) (max (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3))) (S.base_valuation (derivative_ratio_valuation_dichotomy_main D
          (v 2 / v 3)))) := by
    unfold size
    rw [neg_div, neg_div, neg_eq_valuation_monotone_map_permutation, neg_eq_valuation_monotone_map_permutation]
    refine max_le ?_ (le_max_right _ _)
    have hj := neg_product_bound D S.alpha_idempotent_on_projection h_9 hx hy
    have e : delta_symbol_half D S.δ0 (-(v 1 / v 3)) (-(v 2 / v 3)) =
        (delta_symbol_half D S.δ0 (-(v 1 / v 3)) (-(v 2 / v 3)) - delta_symbol_half D S.δ0 (v 1 / v 3) (v 2 / v 3)) +
          delta_symbol_half D S.δ0 (v 1 / v 3) (v 2 / v 3) := by ring
    rw [e]
    exact (S.base_valuation.map_add _ _).trans (max_le (hj.trans (le_max_right _ _)) (le_max_left _ _))
  have hpu : (∏ i, u i) = ∏ i, v i := (Equiv.prod_comp σ u).symm
  have hu0 : u 0 = v 0 := by rw [v_def_x, Function.comp, hσ]
  have hfin : ∀ z : F, size D S.base_valuation S.δ0 (-v 1 / v 3) (-v 2 / v 3) ≤ S.base_valuation z →
      S.base_valuation ((∏ i, v i) ^ 2 * z ^ 14 / v 0 ^ 8) ^ 7 ≤ total_rank_sum D S.base_valuation S.δ0 v →
      valuation_lt_r S.base_valuation u ((specific_cross_term D S.δ0 q0 v / v 0) - (normalized_cross_term D (S.δ d) (q d) v / v 0)) ≤
        S.base_valuation 2 ^ 49 * total_rank_sum D S.base_valuation S.δ0 u := by
    intro z hz hG
    unfold valuation_lt_r
    rw [hpu, hu0, ← sub_div, h_matrix_eq]
    have hX : S.base_valuation (specific_cross_term D S.δ0 q0 v - normalized_cross_term D (S.δ d) (q d) v) ≤ S.base_valuation 2 * S.base_valuation z ^ 2 :=
      construction_bound.trans (by gcongr)
    calc S.base_valuation ((∏ i, v i) ^ 2 * ((specific_cross_term D S.δ0 q0 v - normalized_cross_term D (S.δ d) (q d) v) / v 0) ^ 7 / v 0) ^ 7
        ≤ (S.base_valuation 2 ^ 7 * S.base_valuation ((∏ i, v i) ^ 2 * z ^ 14 / v 0 ^ 8)) ^ 7 :=
          pow_le_pow_left' (valuation_X_bound_via_z S.base_valuation (kernel_nonzero_3 0) hX) 7
      _ = S.base_valuation 2 ^ 49 * S.base_valuation ((∏ i, v i) ^ 2 * z ^ 14 / v 0 ^ 8) ^ 7 := by rw [mul_pow, ← pow_mul]
      _ ≤ S.base_valuation 2 ^ 49 * total_rank_sum D S.base_valuation S.δ0 v := by gcongr
  rcases le_max_iff.mp log_height_upper_bound_height_bounds_and_monotonicity with h | h
  · exact hfin _ h homogeneous_poly_eval_bound_galois_valuation_analytic_structure.2.2
  rcases le_max_iff.mp h with h | h
  · exact hfin _ h homogeneous_poly_eval_bound_galois_valuation_analytic_structure.1
  · exact hfin _ h homogeneous_poly_eval_bound_galois_valuation_analytic_structure.2.1

namespace bilinear_derivation_expressions

def lie_adjugation_intertwining {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ q : F → F) (v : Fin 4 → F) : F :=
  v 0 * specific_cross_term D δ q (v ∘ Equiv.swap 0 2) / v 2 ^ 2 + derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) * weight_function_sum_of_ratios D v / v 2

def P {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (v : Fin 4 → F) : Γ :=
  max (w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) * max (w (v 0) / w (v 3) * w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3))) (w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1))))
    (w (v 0) / w (v 3) * max (w (delta_symbol_half D δ (v 1 / v 3) (v 0 / v 1))) (max (w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1))) (w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)))) ^ 2)

def B {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F)
    (v : Fin 4 → F) : Γ :=
  max (max (w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) * w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1))) (w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) * w (derivative_ratio_valuation_dichotomy_main D (v 2 / v 3))))
    (max (w (v 0) / w (v 3) * max (w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1))) (w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3))) ^ 2) (w (v 3 * lie_adjugation_intertwining D δ q v)))

def map_quadruple_to_restricted_triple_inr {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ q : F → F) (v : Fin 4 → F) : F :=
  submodule_x D δ q (-v 1 / v 3) (-v 0 / v 3) - 2 * derivative_ratio_valuation_dichotomy_main D (-v 1 / v 3) ^ 2 - submodule_x D δ q (-v 1 / v 3) (1 + -(v 0 + v 1) / v 1)

def e2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ q : F → F) (v : Fin 4 → F) : F :=
  (1 + -(v 0 + v 1) / v 1) ^ 2 * submodule_x D δ q (-v 1 / v 3) (1 + -(v 0 + v 1) / v 1) -
    (-(v 0 + v 1) / v 1) ^ 2 * submodule_x D δ q (-v 1 / v 3) (-(v 0 + v 1) / v 1) -
    -(v 0 + v 1) / v 1 * derivative_ratio_valuation_dichotomy_main D (-v 1 / v 3) * (derivative_ratio_valuation_dichotomy_main D (-(v 0 + v 1) / v 1) - derivative_ratio_valuation_dichotomy_main D (-v 1 / v 3))

def ratio_bilinear_derivation_difference {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ q : F → F) (v : Fin 4 → F) : F :=
  submodule_x D δ q (-v 1 / v 3) ((v 0 + v 1) / v 3) - submodule_x D δ q (-v 1 / v 3) (-(v 0 + v 1) / v 1) - derivative_ratio_valuation_dichotomy_main D (-v 1 / v 3) ^ 2

def main_result_special_solution {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (v : Fin 4 → F) : F :=
  2 * derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) * (-v 1 / v 3 * derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) - (1 + (v 0 + v 1) / v 3) * derivative_ratio_valuation_dichotomy_main D (v 0 / v 1))

theorem permutation_preserves {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F}
    (hu : sub_equiv_inductive D u) (σ : Perm (Fin 4)) : sub_equiv_inductive D (u ∘ σ) where
  eq := by simpa [Function.comp] using (Equiv.sum_comp σ u).trans hu.eq
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  coprime_quadruple_derivative_nonzero := by
    obtain ⟨i, j, h⟩ := hu.coprime_quadruple_derivative_nonzero
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem valuation_invariant_under_permutation {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (E : F) : valuation_lt_r w (u ∘ σ) E = valuation_lt_r w u E := by
  unfold valuation_lt_r
  rw [show (∏ i, (u ∘ σ) i) = ∏ i, u i from Equiv.prod_comp σ u]
  simp [hσ]

theorem valuation_one_plus_ratio_eq_one {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) (hs : ∑ i, v i = 0)
    (h3 : v 3 ≠ 0) (h23 : w (v 2) = w (v 3)) : w (1 + (v 0 + v 1) / v 3) = 1 := by
  have hs' : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using hs
  have e : 1 + (v 0 + v 1) / v 3 = -(v 2 / v 3) := by
    field_simp
    linear_combination hs'
  rw [e, Valuation.map_neg, map_div₀, h23, div_self]
  exact (Valuation.ne_zero_iff w).2 h3

theorem valuation_mul_div_le_of_le {F : Type} [Field F] (w : Valuation F Γ) (X Y c : F) (hc : c ≠ 0)
    (hX : w X ≤ w c) : w (X * Y / c) ≤ w Y := by
  rw [map_div₀, map_mul, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hc)),
    mul_comm (w Y)]
  gcongr

theorem additive_map_zero_one_neg_one_bounds {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : approximation_sequence 2 w δ) : δ 0 = 0 ∧ w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  have hm := hap.mul
  have ha := hap.add
  simp only [Nat.cast_ofNat] at hm ha
  have h0 : δ 0 = 0 := by
    have := hm 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at this
    exact (Valuation.zero_iff w).1 (le_antisymm this zero_le)
  have h1 : w (δ 1) ≤ w 2 := by
    have := hm 1 1
    simp only [mul_one, one_mul, map_one] at this
    have e : δ 1 = -(δ 1 - δ 1 - δ 1) := by ring
    rw [e, Valuation.map_neg]
    exact this
  refine ⟨h0, h1, ?_⟩
  have := ha 1 (-1)
  simp only [add_neg_cancel, h0, map_one, Valuation.map_neg, max_self, mul_one] at this
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ h1)
  rw [Valuation.map_neg]
  exact this

theorem derivation_delta_valuation_properties {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ)
    (δ : F → F) (h2 : w 2 < 1) (hap : approximation_sequence 2 w δ) :
    (∀ g h : F, g ≠ 0 → h ≠ 0 → w (delta_symbol_half D δ (-g) h - delta_symbol_half D δ g h) ≤ w (derivative_ratio_valuation_dichotomy_main D h)) ∧
    (∀ g g' h : F, g ≠ 0 → g' ≠ 0 → h ≠ 0 → w (delta_symbol_half D δ (g * g') h - delta_symbol_half D δ g h - delta_symbol_half D δ g' h) ≤ w (derivative_ratio_valuation_dichotomy_main D h)) ∧
    (∀ g h : F, g ≠ 0 → 1 + g ≠ 0 → h ≠ 0 → w g ≤ 1 →
      w ((1 + g) * delta_symbol_half D δ (1 + g) h - g * delta_symbol_half D δ g h) ≤ w (derivative_ratio_valuation_dichotomy_main D h)) ∧
    (∀ g h : F, delta_symbol_half D δ g h = -delta_symbol_half D δ h g) := by
  obtain ⟨_, h1, hm1⟩ := additive_map_zero_one_neg_one_bounds w δ hap
  have hm := hap.mul
  have ha := hap.add
  simp only [Nat.cast_ofNat] at hm ha
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g h hg hh
    by_cases h_section_relation : (2 : F) = 0
    · simp [delta_symbol_half, h_section_relation]
    have e : delta_symbol_half D δ (-g) h - delta_symbol_half D δ g h = -(δ (-g) + δ g) * derivative_ratio_valuation_dichotomy_main D h / (2 * g) := by
      unfold delta_symbol_half symbol derivative_ratio_valuation_dichotomy_main
      rw [map_neg]
      field_simp
      ring
    rw [e]
    refine valuation_mul_div_le_of_le w _ _ _ (mul_ne_zero h_section_relation hg) ?_
    have e2 : -(δ (-g) + δ g) = -((δ (-1 * g) - -1 * δ g - g * δ (-1)) + g * δ (-1)) := by
      rw [neg_one_mul]
      ring
    rw [e2, Valuation.map_neg, map_mul]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · exact (hm (-1) g).trans_eq (by simp)
    · rw [map_mul, mul_comm]
      gcongr
  · intro g g' h hg hg' hh
    by_cases h_section_relation : (2 : F) = 0
    · simp [delta_symbol_half, h_section_relation]
    have e : delta_symbol_half D δ (g * g') h - delta_symbol_half D δ g h - delta_symbol_half D δ g' h =
        (δ (g * g') - g * δ g' - g' * δ g) * derivative_ratio_valuation_dichotomy_main D h / (2 * g * g') := by
      unfold delta_symbol_half symbol derivative_ratio_valuation_dichotomy_main
      simp only [Derivation.leibniz, smul_eq_mul]
      field_simp
      ring
    rw [e]
    refine valuation_mul_div_le_of_le w _ _ _ (mul_ne_zero (mul_ne_zero h_section_relation hg) hg') ?_
    rw [map_mul, map_mul, mul_assoc]
    exact hm g g'
  · intro g h hg hg1 hh h_weight_eq_4
    by_cases h_section_relation : (2 : F) = 0
    · simp [delta_symbol_half, h_section_relation]
    have e : (1 + g) * delta_symbol_half D δ (1 + g) h - g * delta_symbol_half D δ g h = (δ (1 + g) - δ g) * derivative_ratio_valuation_dichotomy_main D h / 2 := by
      unfold delta_symbol_half symbol derivative_ratio_valuation_dichotomy_main
      simp only [map_add, Derivation.map_one_eq_zero, zero_add]
      field_simp
      ring
    rw [e]
    refine valuation_mul_div_le_of_le w _ _ _ h_section_relation ?_
    have e2 : δ (1 + g) - δ g = (δ (1 + g) - δ 1 - δ g) + δ 1 := by ring
    rw [e2]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ h1)
    have := ha 1 g
    rw [map_one, max_eq_left h_weight_eq_4, mul_one] at this
    exact this
  · intro g h
    unfold delta_symbol_half symbol
    ring

theorem gamma_eq_of_invariants (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) (hl : log_cubed_bound a = log_cubed_bound b) (h_base_change_neg : valuation_int_part a = 0)
    (h_approximation_4 : valuation_int_part b = 0) : a = b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl h_base_change_neg h_approximation_4
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl (by omega)

theorem dir_component_valuation_equality {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D)
    (d : S.Dir) (v : Fin 4 → F) (boolean_component_weight : ∀ i, v i ≠ 0) (h1 : witt_congruence_pair D (S.w d) v) : S.base_valuation (v 0) = S.base_valuation (v 1) := by
  unfold witt_congruence_pair at h1
  have hd : S.w d (v 0) = S.w d (v 1) := by
    by_contra kernel_nonzero_3
    have h := h1.2.1
    rw [Valuation.map_add_of_distinct_val (S.w d) kernel_nonzero_3] at h
    exact absurd h (not_lt.2 (le_max_right _ _))
  apply gamma_eq_of_invariants
  · exact (Valuation.ne_zero_iff _).2 (boolean_component_weight 0)
  · exact (Valuation.ne_zero_iff _).2 (boolean_component_weight 1)
  · rw [← S.size d, ← S.size d, hd]
  · exact S.valuation_int_zero _
  · exact S.valuation_int_zero _

theorem log_deriv_quotient_bilinear_derivation_expressions {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    derivative_ratio_valuation_dichotomy_main D (x / y) = D x / x - D y / y := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [D.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem four_tuple_algebraic_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ q : F → F)
    (v : Fin 4 → F) (boolean_component_weight : sub_equiv_inductive D v) :
    v 3 * (lie_adjugation_intertwining D δ q v - normalized_cross_term D δ q v / v 0) * (1 + (v 0 + v 1) / v 3) ^ 2 =
      main_result_special_solution D v + -v 0 / v 1 * (-v 1 / v 3) * map_quadruple_to_restricted_triple_inr D δ q v + -v 1 / v 3 * e2 D δ q v / (-v 0 / v 1) -
        (-(v 0 + v 1) / v 1) ^ 2 * (-v 1 / v 3) * ratio_bilinear_derivation_difference D δ q v / (-v 0 / v 1) := by
  obtain ⟨heq, kernel_nonzero_3, hoff, -⟩ := boolean_component_weight
  have h0 := kernel_nonzero_3 0
  have h1 := kernel_nonzero_3 1
  have h2 := kernel_nonzero_3 2
  have h3 := kernel_nonzero_3 3
  have height_zero_one_bound : v 0 + v 1 ≠ 0 := hoff 0 1 (by decide)
  have hs : v 2 = -(v 0 + v 1 + v 3) := by
    rw [Fin.sum_univ_four] at heq
    linear_combination heq
  unfold lie_adjugation_intertwining specific_cross_term normalized_cross_term weight_function_sum_of_ratios map_quadruple_to_restricted_triple_inr e2 ratio_bilinear_derivation_difference main_result_special_solution
  simp only [Function.comp_apply, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 4) ≠ 0) (by decide : (1 : Fin 4) ≠ 2),
    Equiv.swap_apply_of_ne_of_ne (by decide : (3 : Fin 4) ≠ 0) (by decide : (3 : Fin 4) ≠ 2)]
  generalize submodule_x D δ q (-v 1 / v 3) (-v 0 / v 3) = f1
  generalize submodule_x D δ q (-v 1 / v 3) (1 + -(v 0 + v 1) / v 1) = f2
  generalize submodule_x D δ q (-v 1 / v 3) (-(v 0 + v 1) / v 1) = parametric_hypotheses_imply_cardinality_bound
  generalize submodule_x D δ q (-v 1 / v 3) ((v 0 + v 1) / v 3) = pair_four_eq_and
  rw [log_deriv_quotient_bilinear_derivation_expressions D h1 h3, log_deriv_quotient_bilinear_derivation_expressions D (neg_ne_zero.2 h1) h3,
    log_deriv_quotient_bilinear_derivation_expressions D h0 h1, log_deriv_quotient_bilinear_derivation_expressions D h2 h3, log_deriv_quotient_bilinear_derivation_expressions D height_zero_one_bound h3,
    log_deriv_quotient_bilinear_derivation_expressions D (neg_ne_zero.2 height_zero_one_bound) h1]
  have b_sum_ne_zero : v 0 + v 1 + v 3 ≠ 0 := by
    intro h
    exact h2 (by rw [hs, h, neg_zero])
  rw [hs]
  simp only [map_neg, map_add]
  generalize D (v 0) = d0
  generalize D (v 1) = d1
  generalize D (v 3) = d3
  generalize v 0 = a at *
  generalize v 1 = b at *
  generalize v 3 = c at *
  have hbc : c + (a + b) ≠ 0 := by rwa [add_comm]
  field_simp
  ring

theorem symmetric_bilinear_derivation_expressions {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (g h : F) : submodule_x D δ q g h = submodule_x D δ q h g := by
  unfold submodule_x delta_symbol_half symbol
  ring

theorem neg_bilinear_derivation_expressions {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : derivative_ratio_valuation_dichotomy_main D (-g) = derivative_ratio_valuation_dichotomy_main D g := by
  simp [derivative_ratio_valuation_dichotomy_main, neg_div_neg_eq]

theorem mul_bilinear_derivation_expressions {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g g' : F) (hg : g ≠ 0) (hg' : g' ≠ 0) : derivative_ratio_valuation_dichotomy_main D (g * g') = derivative_ratio_valuation_dichotomy_main D g + derivative_ratio_valuation_dichotomy_main D g' := by
  simp only [derivative_ratio_valuation_dichotomy_main, Derivation.leibniz, smul_eq_mul]
  field_simp
  ring

theorem valuation_sum_four_le {F : Type} [Field F] (w : Valuation F Γ) (a b c d : F) (m : Γ)
    (ha : w a ≤ m) (hb : w b ≤ m) (hc : w c ≤ m) (hd : w d ≤ m) : w (a + b + c + d) ≤ m :=
  (w.map_add _ _).trans (max_le ((w.map_add _ _).trans
    (max_le ((w.map_add _ _).trans (max_le ha hb)) hc)) hd)

theorem neg_one_bound_bilinear_derivation_expressions {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : approximation_sequence 2 w δ)
    (U : F) (hU : U ≠ 0) : w (delta_symbol_half D δ (-1) U) ≤ w (derivative_ratio_valuation_dichotomy_main D U) := by
  have left_kernel_of_one_minus_eps := (derivation_delta_valuation_properties D w δ h2 hap).1 1 U one_ne_zero hU
  have e : delta_symbol_half D δ 1 U = δ 1 / 2 * derivative_ratio_valuation_dichotomy_main D U := by
    simp only [delta_symbol_half, symbol, derivative_ratio_valuation_dichotomy_main, Derivation.map_one_eq_zero]
    ring
  have h1 : w (δ 1) ≤ w 2 := by
    have := hap.mul 1 1
    simp only [mul_one, one_mul, map_one, Nat.cast_ofNat] at this
    rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at this
  have h3 : w (delta_symbol_half D δ 1 U) ≤ w (derivative_ratio_valuation_dichotomy_main D U) := by
    rw [e, map_mul, map_div₀]
    calc w (δ 1) / w 2 * w (derivative_ratio_valuation_dichotomy_main D U) ≤ 1 * w (derivative_ratio_valuation_dichotomy_main D U) := by
          gcongr
          exact div_le_one_of_le₀ h1 zero_le
      _ = w (derivative_ratio_valuation_dichotomy_main D U) := one_mul _
  calc w (delta_symbol_half D δ (-1) U) = w ((delta_symbol_half D δ (-1) U - delta_symbol_half D δ 1 U) + delta_symbol_half D δ 1 U) := by ring_nf
    _ ≤ max _ _ := w.map_add _ _
    _ ≤ w (derivative_ratio_valuation_dichotomy_main D U) := max_le left_kernel_of_one_minus_eps h3

theorem valuation_bound_bilinear_derivation_expressions (hL : entropy_admissibility) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (boolean_component_weight : sub_equiv_inductive D v) (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1)
    (hap : approximation_sequence 2 w δ) (hq : q_add_mul_structure w δ q)
    (height_zero_one_bound : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3)) (sum_ne_zero : w (v 0) < w (v 3)) :
    w (-v 0 / v 1 * (-v 1 / v 3) * map_quadruple_to_restricted_triple_inr D δ q v) ≤ w 2 * P D w δ v := by
  have hl := hL K F D v boolean_component_weight w δ q h2 hap hq
  have left_kernel_of_one_minus_eps := derivation_delta_valuation_properties D w δ h2 hap
  have h0 := boolean_component_weight.ne 0
  have h1 := boolean_component_weight.ne 1
  have h3 := boolean_component_weight.ne 3
  have hU : -v 1 / v 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 h1) h3
  have hA : -v 0 / v 1 ≠ 0 := div_ne_zero (neg_ne_zero.2 h0) h1
  have hAU : -v 0 / v 1 * (-v 1 / v 3) ≠ 0 := mul_ne_zero hA hU
  have eA : 1 + -(v 0 + v 1) / v 1 = -v 0 / v 1 := by
    field_simp
    ring
  have eB : -v 0 / v 3 = -1 * (-v 0 / v 1 * (-v 1 / v 3)) := by
    field_simp
  have hcU : derivative_ratio_valuation_dichotomy_main D (-v 1 / v 3) = derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) := by
    rw [neg_div, neg_bilinear_derivation_expressions]
  have hermitian_matrix_eq : derivative_ratio_valuation_dichotomy_main D (-v 0 / v 1) = derivative_ratio_valuation_dichotomy_main D (v 0 / v 1) := by
    rw [neg_div, neg_bilinear_derivation_expressions]
  obtain ⟨M, hM⟩ : ∃ M : Γ, M = max (w (delta_symbol_half D δ (v 1 / v 3) (v 0 / v 1)))
      (max (w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1))) (w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)))) := ⟨_, rfl⟩
  have conjunction_of_hyp : w (derivative_ratio_valuation_dichotomy_main D (-v 1 / v 3)) ≤ M := by
    rw [hcU, hM]
    exact le_max_of_le_right (le_max_right _ _)
  have h_extra_13 : w (derivative_ratio_valuation_dichotomy_main D (-v 0 / v 1)) ≤ M := by
    rw [hermitian_matrix_eq, hM]
    exact le_max_of_le_right (le_max_left _ _)
  have h_j_invariant : w (delta_symbol_half D δ (v 1 / v 3) (v 0 / v 1)) ≤ M := by
    rw [hM]
    exact le_max_left _ _
  have h_w_bound_5 : w (delta_symbol_half D δ (-v 0 / v 1) (-v 1 / v 3)) ≤ M := by
    have s1 := left_kernel_of_one_minus_eps.1 (v 1 / v 3) (-v 0 / v 1) (div_ne_zero h1 h3) hA
    have s2 := left_kernel_of_one_minus_eps.1 (v 0 / v 1) (v 1 / v 3) (div_ne_zero h0 h1) (div_ne_zero h1 h3)
    have s2' : w (delta_symbol_half D δ (-v 0 / v 1) (v 1 / v 3) - delta_symbol_half D δ (v 0 / v 1) (v 1 / v 3)) ≤ M := by
      rw [neg_div]
      refine s2.trans ?_
      rw [hM]
      exact le_max_of_le_right (le_max_right _ _)
    have s1' : w (delta_symbol_half D δ (-v 1 / v 3) (-v 0 / v 1) - delta_symbol_half D δ (v 1 / v 3) (-v 0 / v 1)) ≤ M := by
      rw [neg_div (v 3) (v 1)]
      exact s1.trans h_extra_13
    rw [left_kernel_of_one_minus_eps.2.2.2, Valuation.map_neg]
    calc w (delta_symbol_half D δ (-v 1 / v 3) (-v 0 / v 1))
        = w ((delta_symbol_half D δ (-v 1 / v 3) (-v 0 / v 1) - delta_symbol_half D δ (v 1 / v 3) (-v 0 / v 1)) +
            delta_symbol_half D δ (v 1 / v 3) (-v 0 / v 1)) := by rw [sub_add_cancel]
      _ ≤ max _ _ := w.map_add _ _
      _ ≤ M := by
        refine max_le s1' ?_
        rw [left_kernel_of_one_minus_eps.2.2.2, Valuation.map_neg]
        calc w (delta_symbol_half D δ (-v 0 / v 1) (v 1 / v 3))
            = w ((delta_symbol_half D δ (-v 0 / v 1) (v 1 / v 3) - delta_symbol_half D δ (v 0 / v 1) (v 1 / v 3)) +
                delta_symbol_half D δ (v 0 / v 1) (v 1 / v 3)) := by rw [sub_add_cancel]
          _ ≤ max _ _ := w.map_add _ _
          _ ≤ M := by
            refine max_le s2' ?_
            rw [left_kernel_of_one_minus_eps.2.2.2, Valuation.map_neg]
            exact h_j_invariant
  have hom1 : derivative_ratio_valuation_dichotomy_main D (-1 : F) = 0 := by simp [derivative_ratio_valuation_dichotomy_main]
  have u_le_u_sq : delta_symbol_half D δ (-v 1 / v 3) (-v 1 / v 3) = 0 := by simp [delta_symbol_half, symbol]
  have hs1 : size D w δ (-1) (-v 1 / v 3) ≤ M := by
    unfold size
    rw [hom1, map_zero]
    exact max_le ((neg_one_bound_bilinear_derivation_expressions D w δ h2 hap _ hU).trans conjunction_of_hyp) (max_le zero_le conjunction_of_hyp)
  have pfaffian_as_determinant_of_submatrix : size D w δ (-v 0 / v 1) (-v 1 / v 3) ≤ M :=
    max_le h_w_bound_5 (max_le h_extra_13 conjunction_of_hyp)
  have h_unit_valuation : size D w δ (-v 0 / v 1 * (-v 1 / v 3)) (-v 1 / v 3) ≤ M := by
    unfold size
    have t := left_kernel_of_one_minus_eps.2.1 (-v 0 / v 1) (-v 1 / v 3) (-v 1 / v 3) hA hU hU
    rw [u_le_u_sq, sub_zero] at t
    refine max_le ?_ (max_le ?_ conjunction_of_hyp)
    · calc w (delta_symbol_half D δ (-v 0 / v 1 * (-v 1 / v 3)) (-v 1 / v 3))
          = w ((delta_symbol_half D δ (-v 0 / v 1 * (-v 1 / v 3)) (-v 1 / v 3) -
                delta_symbol_half D δ (-v 0 / v 1) (-v 1 / v 3)) +
              delta_symbol_half D δ (-v 0 / v 1) (-v 1 / v 3)) := by rw [sub_add_cancel]
        _ ≤ max _ _ := w.map_add _ _
        _ ≤ M := max_le (t.trans conjunction_of_hyp) h_w_bound_5
    · rw [mul_bilinear_derivation_expressions D _ _ hA hU]
      exact (w.map_add _ _).trans (max_le h_extra_13 conjunction_of_hyp)
  have h_matroid_closure : size D w δ (-v 1 / v 3) (-v 1 / v 3) ≤ M := by
    unfold size
    rw [u_le_u_sq, map_zero]
    exact max_le zero_le (max_le conjunction_of_hyp conjunction_of_hyp)
  have T1 := (hl (-1) (-v 1 / v 3) (-v 0 / v 1 * (-v 1 / v 3)) (neg_ne_zero.2 one_ne_zero) hU hAU).1
  have iterated_tower_bounds := (hl (-v 0 / v 1) (-v 1 / v 3) (-v 1 / v 3) hA hU hU).1
  have h_second_component_8 := (hl 1 (-v 1 / v 3) 1 one_ne_zero hU one_ne_zero).2
  have mono : ∀ a : Γ, a ≤ M → w 2 * a ^ 2 ≤ w 2 * M ^ 2 :=
    fun a ha => mul_le_mul_right (pow_le_pow_left' ha 2) _
  have he1 : map_quadruple_to_restricted_triple_inr D δ q v =
      (submodule_x D δ q (-1 * (-v 0 / v 1 * (-v 1 / v 3))) (-v 1 / v 3) - submodule_x D δ q (-1) (-v 1 / v 3) -
          submodule_x D δ q (-v 0 / v 1 * (-v 1 / v 3)) (-v 1 / v 3)) +
        (submodule_x D δ q (-v 0 / v 1 * (-v 1 / v 3)) (-v 1 / v 3) -
          submodule_x D δ q (-v 0 / v 1) (-v 1 / v 3) -
          submodule_x D δ q (-v 1 / v 3) (-v 1 / v 3)) +
        (submodule_x D δ q (-1) (-v 1 / v 3) - derivative_ratio_valuation_dichotomy_main D (-v 1 / v 3) ^ 2) +
        (submodule_x D δ q (-v 1 / v 3) (-v 1 / v 3) - derivative_ratio_valuation_dichotomy_main D (-v 1 / v 3) ^ 2) := by
    unfold map_quadruple_to_restricted_triple_inr
    rw [eA, eB, symmetric_bilinear_derivation_expressions D δ q (-v 1 / v 3) (-1 * (-v 0 / v 1 * (-v 1 / v 3))),
      symmetric_bilinear_derivation_expressions D δ q (-v 1 / v 3) (-v 0 / v 1)]
    ring
  have he : w (map_quadruple_to_restricted_triple_inr D δ q v) ≤ w 2 * M ^ 2 := by
    rw [he1]
    exact valuation_sum_four_le w _ _ _ _ _ (T1.trans (mono _ (max_le hs1 h_unit_valuation)))
      (iterated_tower_bounds.trans (mono _ (max_le pfaffian_as_determinant_of_submatrix h_matroid_closure))) (h_second_component_8.1.trans (mono _ conjunction_of_hyp)) (h_second_component_8.2.1.trans (mono _ conjunction_of_hyp))
  have hρ : w (-v 0 / v 1 * (-v 1 / v 3)) = w (v 0) / w (v 3) := by
    rw [map_mul, map_div₀, map_div₀, Valuation.map_neg, Valuation.map_neg, height_zero_one_bound,
      div_self ((Valuation.ne_zero_iff w).2 h1), one_mul]
  rw [Valuation.map_mul w (-v 0 / v 1 * (-v 1 / v 3)), hρ]
  unfold P
  rw [← hM]
  calc w (v 0) / w (v 3) * w (map_quadruple_to_restricted_triple_inr D δ q v) ≤ w (v 0) / w (v 3) * (w 2 * M ^ 2) :=
        mul_le_mul_right he _
    _ = w 2 * (w (v 0) / w (v 3) * M ^ 2) := mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_right (le_max_right _ _) _

theorem neg_duplicate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : derivative_ratio_valuation_dichotomy_main D (-g) = derivative_ratio_valuation_dichotomy_main D g := by
  simp [derivative_ratio_valuation_dichotomy_main, neg_div_neg_eq]

theorem neg_neg_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : approximation_sequence 2 w δ) (g h : F) (hg : g ≠ 0)
    (hh : h ≠ 0) :
    w (delta_symbol_half D δ (-g) (-h)) ≤ max (w (delta_symbol_half D δ g h)) (max (w (derivative_ratio_valuation_dichotomy_main D g)) (w (derivative_ratio_valuation_dichotomy_main D h))) := by
  obtain ⟨hJs, -, -, a_sq_le_j⟩ := derivation_delta_valuation_properties D w δ h2 hap
  have e1 := hJs g (-h) hg (neg_ne_zero.2 hh)
  have e2 := hJs h g hh hg
  rw [neg_duplicate] at e1
  have hsplit : delta_symbol_half D δ (-g) (-h) = (delta_symbol_half D δ (-g) (-h) - delta_symbol_half D δ g (-h))
      + (-(delta_symbol_half D δ (-h) g - delta_symbol_half D δ h g)) + delta_symbol_half D δ g h := by
    linear_combination a_sq_le_j g (-h) - a_sq_le_j g h
  rw [hsplit]
  refine (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le ?_ ?_)) (le_max_left _ _))
  · exact e1.trans ((le_max_right _ _).trans (le_max_right _ _))
  · rw [Valuation.map_neg]
    exact e2.trans ((le_max_left _ _).trans (le_max_right _ _))

theorem and_e2_valuation_bounds (hL : entropy_admissibility) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (boolean_component_weight : sub_equiv_inductive D v) (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1)
    (hap : approximation_sequence 2 w δ) (hq : q_add_mul_structure w δ q)
    (height_zero_one_bound : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3)) (sum_ne_zero : w (v 0) < w (v 3)) :
    w (main_result_special_solution D v) ≤ w 2 * P D w δ v ∧ w (-v 1 / v 3 * e2 D δ q v / (-v 0 / v 1)) ≤ w 2 * P D w δ v := by
  have kernel_nonzero_3 := boolean_component_weight.ne
  have hv1 : v 1 ≠ 0 := kernel_nonzero_3 1
  have h_coeff_eq_9 : v 1 / v 3 ≠ 0 := div_ne_zero (kernel_nonzero_3 1) (kernel_nonzero_3 3)
  have k_nonneg : v 0 / v 1 ≠ 0 := div_ne_zero (kernel_nonzero_3 0) (kernel_nonzero_3 1)
  have hw1 : w (v 1) ≠ 0 := (Valuation.ne_zero_iff w).2 (kernel_nonzero_3 1)
  have hU : w (-v 1 / v 3) = w (v 0) / w (v 3) := by rw [map_div₀, Valuation.map_neg, ← height_zero_one_bound]
  have hA1 : w (v 0 / v 1) = 1 := by rw [map_div₀, height_zero_one_bound, div_self hw1]
  have hA : w (-v 0 / v 1) = 1 := by rw [neg_div, Valuation.map_neg, hA1]
  have hunit := valuation_one_plus_ratio_eq_one w v boolean_component_weight.eq (kernel_nonzero_3 3) h23
  have h_p_def : P D w δ v = max (w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) *
      max (w (v 0) / w (v 3) * w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3))) (w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1))))
      (w (v 0) / w (v 3) * max (w (delta_symbol_half D δ (v 1 / v 3) (v 0 / v 1)))
        (max (w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1))) (w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)))) ^ 2) := rfl
  constructor
  · unfold main_result_special_solution
    rw [map_mul, map_mul, mul_assoc]
    refine mul_le_mul_right ?_ _
    have hx : w (-v 1 / v 3 * derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) = w (v 0) / w (v 3) * w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) := by
      rw [map_mul, hU]
    have hy : w ((1 + (v 0 + v 1) / v 3) * derivative_ratio_valuation_dichotomy_main D (v 0 / v 1)) = w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1)) := by
      rw [map_mul, hunit, one_mul]
    have hsub : w (-v 1 / v 3 * derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) - (1 + (v 0 + v 1) / v 3) * derivative_ratio_valuation_dichotomy_main D (v 0 / v 1)) ≤
        max (w (v 0) / w (v 3) * w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3))) (w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1))) :=
      (w.map_sub _ _).trans (le_of_eq (by rw [hx, hy]))
    refine (mul_le_mul_right hsub _).trans ?_
    rw [h_p_def]
    exact le_max_left _ _
  · have hg : -v 1 / v 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 (kernel_nonzero_3 1)) (kernel_nonzero_3 3)
    have hh : -(v 0 + v 1) / v 1 ≠ 0 :=
      div_ne_zero (neg_ne_zero.2 (boolean_component_weight.off 0 1 (by decide))) (kernel_nonzero_3 1)
    have house_one_le_one_house_function_and_theta_polynomials : 1 + -(v 0 + v 1) / v 1 = -(v 0 / v 1) := by
      field_simp
      ring
    have third_component : w (-(v 0 + v 1) / v 1) ≤ 1 := by
      rw [show -(v 0 + v 1) / v 1 = -(v 0 / v 1) - 1 by field_simp; ring]
      refine (w.map_sub _ _).trans (max_le ?_ ?_)
      · rw [Valuation.map_neg, hA1]
      · rw [map_one]
    have hS := (hL K F D v boolean_component_weight w δ q h2 hap hq (-v 1 / v 3) (-(v 0 + v 1) / v 1) (-v 1 / v 3)
      hg hh hg).2.2.2 third_component (by rw [house_one_le_one_house_function_and_theta_polynomials, Valuation.map_neg, hA1])
    have hS' : w (e2 D δ q v) ≤ w 2 * max (w (delta_symbol_half D δ (-v 1 / v 3) (1 + -(v 0 + v 1) / v 1)))
        (w (derivative_ratio_valuation_dichotomy_main D (-v 1 / v 3))) * w (derivative_ratio_valuation_dichotomy_main D (-v 1 / v 3)) := hS
    rw [house_one_le_one_house_function_and_theta_polynomials, neg_div, neg_duplicate] at hS'
    have left_kernel_of_one_minus_eps := neg_neg_bound D w δ h2 hap (v 1 / v 3) (v 0 / v 1) h_coeff_eq_9 k_nonneg
    have complex_sign_to_zmod2 : w (-v 1 / v 3 * e2 D δ q v / (-v 0 / v 1)) =
        w (v 0) / w (v 3) * w (e2 D δ q v) := by
      rw [map_div₀, map_mul, hU, hA, div_one]
    have hM1 : max (w (delta_symbol_half D δ (-(v 1 / v 3)) (-(v 0 / v 1)))) (w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3))) ≤
        max (w (delta_symbol_half D δ (v 1 / v 3) (v 0 / v 1)))
          (max (w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1))) (w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)))) :=
      max_le (left_kernel_of_one_minus_eps.trans (max_le (le_max_left _ _)
        (max_le ((le_max_right _ _).trans (le_max_right _ _))
          ((le_max_left _ _).trans (le_max_right _ _)))))
        ((le_max_right _ _).trans (le_max_right _ _))
    have hM2 : w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) ≤
        max (w (delta_symbol_half D δ (v 1 / v 3) (v 0 / v 1)))
          (max (w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1))) (w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)))) :=
      (le_max_right _ _).trans (le_max_right _ _)
    rw [complex_sign_to_zmod2, h_p_def]
    refine (mul_le_mul_right (hS'.trans (mul_le_mul' (mul_le_mul_right hM1 _) hM2)) _).trans ?_
    refine le_of_eq_of_le ?_ (mul_le_mul_right (le_max_right _ _) _)
    rw [sq]
    ac_rfl

theorem bilinear_derivation_symmetry {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g h : F) : submodule_x D δ q g h = submodule_x D δ q h g := by
  unfold submodule_x delta_symbol_half symbol
  ring

theorem derivation_negation_invariance_bilinear_derivation_expressions {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : derivative_ratio_valuation_dichotomy_main D (-g) = derivative_ratio_valuation_dichotomy_main D g := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [map_neg, neg_div_neg_eq]

theorem valuation_triangle_subtraction_bilinear_derivation_expressions {F : Type} [Field F] (w : Valuation F Γ) (a b : F) :
    w a ≤ max (w (a - b)) (w b) := by
  simpa using w.map_add (a - b) b

theorem mul_max_distributivity (a b c X : Γ) (hb : a * b ≤ X) (hc : a * c ≤ X) :
    a * max b c ≤ X := by
  rcases max_choice b c with e | e <;> rw [e] <;> assumption

theorem commutator_valuation_bound_bilinear_derivation_expressions (hL : entropy_admissibility) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (v : Fin 4 → F) (boolean_component_weight : sub_equiv_inductive D v)
    (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1) (hap : approximation_sequence 2 w δ) (hq : q_add_mul_structure w δ q)
    (g U : F) (hg : g ≠ 0) (hU : U ≠ 0) :
    w (submodule_x D δ q U (g * U) - submodule_x D δ q U g - derivative_ratio_valuation_dichotomy_main D U ^ 2) ≤
      w 2 * max (size D w δ g U) (w (derivative_ratio_valuation_dichotomy_main D U)) ^ 2 := by
  obtain ⟨c1, -, matrix_divisibility_implies_subspace_preservation, -⟩ := hL K F D v boolean_component_weight w δ q h2 hap hq g U U hg hU hU
  have u_le_u_sq : size D w δ U U = w (derivative_ratio_valuation_dichotomy_main D U) := by
    simp only [size, delta_symbol_half, symbol, sub_self, zero_div, map_zero, max_self]
    exact max_eq_right zero_le
  rw [u_le_u_sq] at c1
  have e : submodule_x D δ q U (g * U) - submodule_x D δ q U g - derivative_ratio_valuation_dichotomy_main D U ^ 2 =
      (submodule_x D δ q (g * U) U - submodule_x D δ q g U - submodule_x D δ q U U) +
        (submodule_x D δ q U U - derivative_ratio_valuation_dichotomy_main D U ^ 2) := by
    rw [bilinear_derivation_symmetry D δ q U (g * U), bilinear_derivation_symmetry D δ q U g]
    ring
  rw [e]
  refine (Valuation.map_add w _ _).trans (max_le c1 (matrix_divisibility_implies_subspace_preservation.trans ?_))
  gcongr
  exact le_max_right _ _

theorem valuation_bound_with_equal_valuations (hL : entropy_admissibility) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (boolean_component_weight : sub_equiv_inductive D v) (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1)
    (hap : approximation_sequence 2 w δ) (hq : q_add_mul_structure w δ q)
    (height_zero_one_bound : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3)) (sum_ne_zero : w (v 0) < w (v 3)) :
    w ((-(v 0 + v 1) / v 1) ^ 2 * (-v 1 / v 3) * ratio_bilinear_derivation_difference D δ q v / (-v 0 / v 1)) ≤ w 2 * P D w δ v := by
  have n0 := boolean_component_weight.ne 0
  have n1 := boolean_component_weight.ne 1
  have degree_triple := boolean_component_weight.ne 3
  have h_u0_u1_ne_zero : v 0 + v 1 ≠ 0 := boolean_component_weight.off 0 1 (by decide)
  obtain ⟨analytic_function_properties, -, modular_form_estimates, conjecture_main⟩ := derivation_delta_valuation_properties D w δ h2 hap
  have hb : (v 0 + v 1) / v 3 = (-(v 0 + v 1) / v 1) * (-v 1 / v 3) := by
    field_simp
  have hA1 : 1 + -(v 0 + v 1) / v 1 = -v 0 / v 1 := by
    field_simp
    ring
  have x_minus_base : -(v 0 + v 1) / v 1 = -v 0 / v 1 - 1 := by
    field_simp
    ring
  have lie_subalgebra_construction : -(v 0 + v 1) / v 1 ≠ 0 := div_ne_zero (neg_ne_zero.2 h_u0_u1_ne_zero) n1
  have norm_sup : -v 0 / v 1 ≠ 0 := div_ne_zero (neg_ne_zero.2 n0) n1
  have base_u_squared : -v 1 / v 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 n1) degree_triple
  have h_bound : v 0 / v 1 ≠ 0 := div_ne_zero n0 n1
  have h_cubic_bound_5 : v 1 / v 3 ≠ 0 := div_ne_zero n1 degree_triple
  have period_matrix_col0 : w (v 1) ≠ 0 := (Valuation.ne_zero_iff w).2 n1
  have h_spec_map_eq : w (-v 0 / v 1) = 1 := by
    rw [map_div₀, Valuation.map_neg, height_zero_one_bound, div_self period_matrix_col0]
  have tail_zero_implies_bounded : w (-v 1 / v 3) = w (v 0) / w (v 3) := by
    rw [map_div₀, Valuation.map_neg, height_zero_one_bound]
  have one_point_to_flag : w (-(v 0 + v 1) / v 1) ≤ 1 := by
    rw [x_minus_base]
    refine (Valuation.map_sub w _ _).trans ?_
    rw [h_spec_map_eq, map_one, max_self]
  have h_proj_symmetry : derivative_ratio_valuation_dichotomy_main D (-v 1 / v 3) = derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) := by
    rw [neg_div, derivation_negation_invariance_bilinear_derivation_expressions]
  have h_sym_projection : derivative_ratio_valuation_dichotomy_main D (-v 0 / v 1) = derivative_ratio_valuation_dichotomy_main D (v 0 / v 1) := by
    rw [neg_div, derivation_negation_invariance_bilinear_derivation_expressions]
  have h_weight_bound_31 : w (delta_symbol_half D δ (-v 0 / v 1) (-v 1 / v 3)) ≤ max (w (delta_symbol_half D δ (v 1 / v 3) (v 0 / v 1)))
      (max (w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1))) (w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)))) := by
    rw [conjecture_main, Valuation.map_neg, neg_div, neg_div]
    have a1 := analytic_function_properties (v 1 / v 3) (-(v 0 / v 1)) h_cubic_bound_5 (neg_ne_zero.2 h_bound)
    have a2 := analytic_function_properties (v 0 / v 1) (v 1 / v 3) h_bound h_cubic_bound_5
    rw [derivation_negation_invariance_bilinear_derivation_expressions] at a1
    have g23_has_valuation_one : w (delta_symbol_half D δ (v 1 / v 3) (-(v 0 / v 1))) = w (delta_symbol_half D δ (-(v 0 / v 1)) (v 1 / v 3)) := by
      rw [conjecture_main, Valuation.map_neg]
    have product_le_exponential : w (delta_symbol_half D δ (v 0 / v 1) (v 1 / v 3)) = w (delta_symbol_half D δ (v 1 / v 3) (v 0 / v 1)) := by
      rw [conjecture_main, Valuation.map_neg]
    refine (valuation_triangle_subtraction_bilinear_derivation_expressions w _ (delta_symbol_half D δ (v 1 / v 3) (-(v 0 / v 1)))).trans (max_le ?_ ?_)
    · exact a1.trans (le_max_of_le_right (le_max_left _ _))
    · rw [g23_has_valuation_one]
      refine (valuation_triangle_subtraction_bilinear_derivation_expressions w _ (delta_symbol_half D δ (v 0 / v 1) (v 1 / v 3))).trans (max_le ?_ ?_)
      · exact a2.trans (le_max_of_le_right (le_max_right _ _))
      · rw [product_le_exponential]
        exact le_max_left _ _
  have alg_struct : w (-(v 0 + v 1) / v 1) * w (derivative_ratio_valuation_dichotomy_main D (-v 1 / v 3)) ≤
      max (w (delta_symbol_half D δ (v 1 / v 3) (v 0 / v 1)))
        (max (w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1))) (w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)))) := by
    rw [h_proj_symmetry]
    exact (mul_le_of_le_one_left' one_point_to_flag).trans (le_max_of_le_right (le_max_right _ _))
  have uniform_zero_bound : w (-(v 0 + v 1) / v 1) * w (derivative_ratio_valuation_dichotomy_main D (-(v 0 + v 1) / v 1)) ≤
      max (w (delta_symbol_half D δ (v 1 / v 3) (v 0 / v 1)))
        (max (w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1))) (w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)))) := by
    have e : -(v 0 + v 1) / v 1 * derivative_ratio_valuation_dichotomy_main D (-(v 0 + v 1) / v 1) = -v 0 / v 1 * derivative_ratio_valuation_dichotomy_main D (-v 0 / v 1) := by
      unfold derivative_ratio_valuation_dichotomy_main
      rw [mul_div_cancel₀ _ lie_subalgebra_construction, mul_div_cancel₀ _ norm_sup, x_minus_base, map_sub, Derivation.map_one_eq_zero,
        sub_zero]
    rw [← map_mul, e, map_mul, h_spec_map_eq, one_mul, h_sym_projection]
    exact le_max_of_le_right (le_max_left _ _)
  have mul_decompose_succ : w (-(v 0 + v 1) / v 1) * w (delta_symbol_half D δ (-(v 0 + v 1) / v 1) (-v 1 / v 3)) ≤
      max (w (delta_symbol_half D δ (v 1 / v 3) (v 0 / v 1)))
        (max (w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1))) (w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)))) := by
    have t := modular_form_estimates (-(v 0 + v 1) / v 1) (-v 1 / v 3) lie_subalgebra_construction (by rw [hA1]; exact norm_sup) base_u_squared one_point_to_flag
    rw [hA1, h_proj_symmetry] at t
    rw [← map_mul]
    refine (valuation_triangle_subtraction_bilinear_derivation_expressions w _ (-v 0 / v 1 * delta_symbol_half D δ (-v 0 / v 1) (-v 1 / v 3))).trans
      (max_le ?_ ?_)
    · rw [← Valuation.map_neg, neg_sub]
      exact t.trans (le_max_of_le_right (le_max_right _ _))
    · rw [map_mul, h_spec_map_eq, one_mul]
      exact h_weight_bound_31
  have cod_restrict_ring_hom : w (-(v 0 + v 1) / v 1) * max (size D w δ (-(v 0 + v 1) / v 1) (-v 1 / v 3))
      (w (derivative_ratio_valuation_dichotomy_main D (-v 1 / v 3))) ≤
      max (w (delta_symbol_half D δ (v 1 / v 3) (v 0 / v 1)))
        (max (w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1))) (w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)))) := by
    refine mul_max_distributivity _ _ _ _ ?_ alg_struct
    exact mul_max_distributivity _ _ _ _ mul_decompose_succ (mul_max_distributivity _ _ _ _ uniform_zero_bound alg_struct)
  have E := commutator_valuation_bound_bilinear_derivation_expressions hL D v boolean_component_weight w δ q h2 hap hq _ _ lie_subalgebra_construction base_u_squared
  unfold ratio_bilinear_derivation_difference
  rw [hb, map_div₀, h_spec_map_eq, div_one, map_mul, map_mul, map_pow, tail_zero_implies_bounded]
  calc w (-(v 0 + v 1) / v 1) ^ 2 * (w (v 0) / w (v 3)) *
        w (submodule_x D δ q (-v 1 / v 3) (-(v 0 + v 1) / v 1 * (-v 1 / v 3)) -
          submodule_x D δ q (-v 1 / v 3) (-(v 0 + v 1) / v 1) - derivative_ratio_valuation_dichotomy_main D (-v 1 / v 3) ^ 2)
      ≤ w (-(v 0 + v 1) / v 1) ^ 2 * (w (v 0) / w (v 3)) *
        (w 2 * max (size D w δ (-(v 0 + v 1) / v 1) (-v 1 / v 3)) (w (derivative_ratio_valuation_dichotomy_main D (-v 1 / v 3))) ^ 2) := by
        gcongr
    _ = w 2 * (w (v 0) / w (v 3) * (w (-(v 0 + v 1) / v 1) *
        max (size D w δ (-(v 0 + v 1) / v 1) (-v 1 / v 3)) (w (derivative_ratio_valuation_dichotomy_main D (-v 1 / v 3)))) ^ 2) := by
        rw [mul_pow]
        ac_rfl
    _ ≤ w 2 * (w (v 0) / w (v 3) * max (w (delta_symbol_half D δ (v 1 / v 3) (v 0 / v 1)))
        (max (w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1))) (w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)))) ^ 2) := by
        gcongr
    _ ≤ w 2 * P D w δ v := by
        gcongr
        exact le_max_right _ _

theorem valuation_le_max_sub {F : Type} [Field F] (w : Valuation F Γ) (a c : F) :
    w a ≤ max (w c) (w (a - c)) := by
  have := w.map_add c (a - c)
  rwa [add_sub_cancel] at this

theorem coordinate_projection_negation_invariance {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : derivative_ratio_valuation_dichotomy_main D (-g) = derivative_ratio_valuation_dichotomy_main D g := by
  simp only [derivative_ratio_valuation_dichotomy_main, map_neg, neg_div_neg_eq]

theorem multiplicative_bilinear_derivation_expressions {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g g' : F) (hg : g ≠ 0) (hg' : g' ≠ 0) : derivative_ratio_valuation_dichotomy_main D (g * g') = derivative_ratio_valuation_dichotomy_main D g + derivative_ratio_valuation_dichotomy_main D g' := by
  simp only [derivative_ratio_valuation_dichotomy_main, Derivation.leibniz, smul_eq_mul]
  field_simp
  ring

theorem antisymmetric_commutator_diagonal_zero {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g : F) (h4 : ∀ g h : F, delta_symbol_half D δ g h = -delta_symbol_half D δ h g) : delta_symbol_half D δ g g = 0 := by
  by_cases h : (2 : F) = 0
  · simp [delta_symbol_half, h]
  · have e := h4 g g
    have : 2 * delta_symbol_half D δ g g = 0 := by linear_combination e
    exact (mul_eq_zero.1 this).resolve_left h

theorem size_bound_with_unit_valuation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : approximation_sequence 2 w δ) (x y : F) (hx : x ≠ 0)
    (hy : y ≠ 0) (hy1 : -y - 1 ≠ 0) (hwy : w y = 1) :
    w (-y - 1) * size D w δ (-x) ((-y - 1) * -x) ≤
      max (w (delta_symbol_half D δ x y)) (max (w (derivative_ratio_valuation_dichotomy_main D y)) (w (derivative_ratio_valuation_dichotomy_main D x))) := by
  obtain ⟨analytic_function_properties, majorant_and_smoothness, modular_form_estimates, conjecture_main⟩ := derivation_delta_valuation_properties D w δ h2 hap
  have hU : -x ≠ 0 := neg_ne_zero.2 hx
  have hA : -y ≠ 0 := neg_ne_zero.2 hy
  have norm_le_one_2 : w (-y - 1) ≤ 1 := by
    refine (w.map_sub _ _).trans (max_le ?_ ?_)
    · rw [Valuation.map_neg, hwy]
    · rw [w.map_one]
  set M := max (w (delta_symbol_half D δ x y)) (max (w (derivative_ratio_valuation_dichotomy_main D y)) (w (derivative_ratio_valuation_dichotomy_main D x))) with hM
  have param_bound_2 : w (derivative_ratio_valuation_dichotomy_main D (-x)) ≤ M := by
    rw [coordinate_projection_negation_invariance]; exact le_max_of_le_right (le_max_right _ _)
  have combined_param : w (derivative_ratio_valuation_dichotomy_main D (-y)) ≤ M := by
    rw [coordinate_projection_negation_invariance]; exact le_max_of_le_right (le_max_left _ _)
  have hcU : w (-y - 1) * w (derivative_ratio_valuation_dichotomy_main D (-x)) ≤ M := (mul_le_of_le_one_left' norm_le_one_2).trans param_bound_2
  have delta_ratio_over_lam : w (delta_symbol_half D δ (-y) (-x)) ≤ M := by
    have e1 : delta_symbol_half D δ (-y) (-x) = -delta_symbol_half D δ (-x) (-y) := conjecture_main _ _
    have product_le_c_m_sq_both_le_m := analytic_function_properties x (-y) hx hA
    have product_le_c_m_sq_one_le_cm := analytic_function_properties y x hy hx
    have e2 : delta_symbol_half D δ x (-y) = -delta_symbol_half D δ (-y) x := conjecture_main _ _
    have ratio_bilinear_derivation_difference : delta_symbol_half D δ y x = -delta_symbol_half D δ x y := conjecture_main _ _
    rw [e1, Valuation.map_neg]
    refine (valuation_le_max_sub w _ (delta_symbol_half D δ x (-y))).trans (max_le ?_ (product_le_c_m_sq_both_le_m.trans combined_param))
    rw [e2, Valuation.map_neg]
    refine (valuation_le_max_sub w _ (delta_symbol_half D δ y x)).trans (max_le ?_ (product_le_c_m_sq_one_le_cm.trans ?_))
    · rw [ratio_bilinear_derivation_difference, Valuation.map_neg]; exact le_max_left _ _
    · exact le_max_of_le_right (le_max_right _ _)
  have sh : w ((-y - 1) * delta_symbol_half D δ (-y - 1) (-x)) ≤ M := by
    have k := modular_form_estimates (-y - 1) (-x) hy1 (by rw [show 1 + (-y - 1) = -y by ring]; exact hA) hU norm_le_one_2
    rw [show 1 + (-y - 1) = -y by ring] at k
    refine (valuation_le_max_sub w _ (-y * delta_symbol_half D δ (-y) (-x))).trans (max_le ?_ ?_)
    · rw [w.map_mul, Valuation.map_neg, hwy, one_mul]; exact delta_ratio_over_lam
    · rw [Valuation.map_sub_swap]; exact k.trans param_bound_2
  have hj : w (-y - 1) * w (delta_symbol_half D δ (-x) ((-y - 1) * -x)) ≤ M := by
    rw [← w.map_mul, conjecture_main, mul_neg, Valuation.map_neg]
    have k := majorant_and_smoothness (-y - 1) (-x) (-x) hy1 hU hU
    rw [antisymmetric_commutator_diagonal_zero D δ (-x) conjecture_main, sub_zero] at k
    refine (valuation_le_max_sub w _ ((-y - 1) * delta_symbol_half D δ (-y - 1) (-x))).trans (max_le sh ?_)
    rw [← mul_sub, w.map_mul]
    exact (mul_le_mul' le_rfl k).trans hcU
  have hb : w (-y - 1) * w (derivative_ratio_valuation_dichotomy_main D ((-y - 1) * -x)) ≤ M := by
    rw [← w.map_mul, multiplicative_bilinear_derivation_expressions D _ _ hy1 hU, mul_add]
    refine w.map_add_le ?_ (by rw [w.map_mul]; exact hcU)
    have e : (-y - 1) * derivative_ratio_valuation_dichotomy_main D (-y - 1) = -y * derivative_ratio_valuation_dichotomy_main D (-y) := by
      simp only [derivative_ratio_valuation_dichotomy_main, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
      field_simp
    rw [e, w.map_mul, Valuation.map_neg, hwy, one_mul]
    exact combined_param
  unfold size
  rw [mul_max, mul_max]
  exact max_le hj (max_le hcU hb)

theorem valuation_bound_structured (hA : polynomial_data_structure) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (boolean_component_weight : sub_equiv_inductive D v) (S : complex_structure_derivation_valuation_complex 2 K F D) (q0 : F → F) (q : S.Dir → F → F)
    (hB : ∃ t, alg_indep_data_algebraic_independence_bounding S t) (zero_character_bounded_denominator : q_add_mul_structure S.base_valuation S.δ0 q0) (hq : ∀ d, q_add_mul_structure (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (height_zero_one_bound : S.base_valuation (v 0) = S.base_valuation (v 1)) (h23 : S.base_valuation (v 2) = S.base_valuation (v 3)) (sum_ne_zero : S.base_valuation (v 0) < S.base_valuation (v 3)) :
    S.base_valuation (v 3 * (normalized_cross_term D S.δ0 q0 v / v 0 - normalized_cross_term D (S.δ d) (q d) v / v 0)) ≤ S.base_valuation 2 * P D S.base_valuation S.δ0 v := by
  have n0 := boolean_component_weight.ne 0
  have n1 := boolean_component_weight.ne 1
  have degree_triple := boolean_component_weight.ne 3
  have h_u0_u1_ne_zero : v 0 + v 1 ≠ 0 := boolean_component_weight.off 0 1 (by decide)
  have h2 : S.base_valuation 2 < 1 := by simpa using S.small
  have hap : approximation_sequence 2 S.base_valuation S.δ0 := S.alpha_idempotent_on_projection
  have h_bound_26 : -v 1 / v 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 n1) degree_triple
  have corollary_Q : (v 0 + v 1) / v 3 ≠ 0 := div_ne_zero h_u0_u1_ne_zero degree_triple
  have huniq := hA.2.2.2 K F D v boolean_component_weight S q0 q hB zero_character_bounded_denominator hq d (-v 1 / v 3) ((v 0 + v 1) / v 3) h_bound_26 corollary_Q
  have hunit : S.base_valuation (1 + (v 0 + v 1) / v 3) = 1 := valuation_one_plus_ratio_eq_one S.base_valuation v boolean_component_weight.eq degree_triple h23
  have e1 : v 3 * (normalized_cross_term D S.δ0 q0 v / v 0 - normalized_cross_term D (S.δ d) (q d) v / v 0) =
      v 3 / v 0 * ((v 0 + v 1) / v 3) ^ 2 *
        (submodule_x D S.δ0 q0 (-v 1 / v 3) ((v 0 + v 1) / v 3) -
          submodule_x D (S.δ d) (q d) (-v 1 / v 3) ((v 0 + v 1) / v 3)) / (1 + (v 0 + v 1) / v 3) ^ 2 := by
    simp only [normalized_cross_term]
    ring
  have e2 : v 3 / v 0 * ((v 0 + v 1) / v 3) ^ 2 =
      v 1 / v 0 * (v 1 / v 3) * (-(v 0 + v 1) / v 1) ^ 2 := by
    field_simp
  have hy : v 0 / v 1 ≠ 0 := div_ne_zero n0 n1
  have hx : v 1 / v 3 ≠ 0 := div_ne_zero n1 degree_triple
  have algebra_extension_property_valuation_approximation_main : -(v 0 + v 1) / v 1 = -(v 0 / v 1) - 1 := by field_simp; ring
  have nat_equiv_unit_finsupp : -v 1 / v 3 = -(v 1 / v 3) := neg_div _ _
  have matrix_dim : (v 0 + v 1) / v 3 = (-(v 0 / v 1) - 1) * -(v 1 / v 3) := by field_simp; ring
  have hy1 : -(v 0 / v 1) - 1 ≠ 0 := by rw [← algebra_extension_property_valuation_approximation_main]; exact div_ne_zero (neg_ne_zero.2 h_u0_u1_ne_zero) n1
  have hwy : S.base_valuation (v 0 / v 1) = 1 := by
    rw [map_div₀, height_zero_one_bound, div_self ((Valuation.ne_zero_iff _).2 n1)]
  have log_height_upper_bound_height_bounds_and_monotonicity := size_bound_with_unit_valuation D S.base_valuation S.δ0 h2 hap (v 1 / v 3) (v 0 / v 1) hx hy hy1 hwy
  rw [← matrix_dim, ← algebra_extension_property_valuation_approximation_main, ← nat_equiv_unit_finsupp] at log_height_upper_bound_height_bounds_and_monotonicity
  rw [e1, e2, map_div₀, map_pow, hunit, one_pow, div_one, map_mul, map_mul, map_mul, map_pow]
  have r1 : S.base_valuation (v 1 / v 0) = 1 := by
    rw [map_div₀, height_zero_one_bound, div_self ((Valuation.ne_zero_iff _).2 n1)]
  have r2 : S.base_valuation (v 1 / v 3) = S.base_valuation (v 0) / S.base_valuation (v 3) := by rw [map_div₀, height_zero_one_bound]
  rw [r1, r2, one_mul, Valuation.map_sub_swap]
  set M := max (S.base_valuation (delta_symbol_half D S.δ0 (v 1 / v 3) (v 0 / v 1)))
    (max (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1))) (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)))) with hM
  set ρ := S.base_valuation (v 0) / S.base_valuation (v 3)
  set hw := S.base_valuation (-(v 0 + v 1) / v 1)
  set sz := size D S.base_valuation S.δ0 (-v 1 / v 3) ((v 0 + v 1) / v 3)
  calc ρ * hw ^ 2 * S.base_valuation (submodule_x D (S.δ d) (q d) (-v 1 / v 3) ((v 0 + v 1) / v 3) -
          submodule_x D S.δ0 q0 (-v 1 / v 3) ((v 0 + v 1) / v 3))
      ≤ ρ * hw ^ 2 * (S.base_valuation 2 * sz ^ 2) := mul_le_mul' le_rfl huniq
    _ = S.base_valuation 2 * (ρ * (hw * sz) * (hw * sz)) := by rw [sq, sq]; ac_rfl
    _ ≤ S.base_valuation 2 * (ρ * M * M) := mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' le_rfl log_height_upper_bound_height_bounds_and_monotonicity) log_height_upper_bound_height_bounds_and_monotonicity)
    _ = S.base_valuation 2 * (ρ * M ^ 2) := by rw [sq, mul_assoc]
    _ ≤ S.base_valuation 2 * P D S.base_valuation S.δ0 v := mul_le_mul' le_rfl (le_max_right _ _)

theorem coordinate_projection_negation_invariance_alt {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : derivative_ratio_valuation_dichotomy_main D (-x) = derivative_ratio_valuation_dichotomy_main D x := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [map_neg, neg_div_neg_eq]

theorem product_rule_bilinear_derivation_expressions {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    derivative_ratio_valuation_dichotomy_main D (x * y) = derivative_ratio_valuation_dichotomy_main D x + derivative_ratio_valuation_dichotomy_main D y := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem commutator_diagonal_vanishes {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : F) : delta_symbol_half D δ g g = 0 := by
  simp [delta_symbol_half, symbol]

theorem mul_max_eq_max_mul (a b c : Γ) : a * max b c = max (a * b) (a * c) := by
  rcases le_total b c with h | h
  · rw [max_eq_right h, max_eq_right (mul_le_mul_right h a)]
  · rw [max_eq_left h, max_eq_left (mul_le_mul_right h a)]

theorem max_sq_eq_max_sq (a b : Γ) : max a b ^ 2 = max (a ^ 2) (b ^ 2) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (pow_le_pow_left' h 2)]
  · rw [max_eq_left h, max_eq_left (pow_le_pow_left' h 2)]

theorem valuation_bound_neg_g1 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : approximation_sequence 2 w δ) (permuted_u_nonzero g1 : F)
    (hg0 : permuted_u_nonzero ≠ 0) (hg1 : g1 ≠ 0) :
    w (delta_symbol_half D δ g1 permuted_u_nonzero) ≤
      max (w (delta_symbol_half D δ (-g1) (-(permuted_u_nonzero * g1)))) (max (w (derivative_ratio_valuation_dichotomy_main D permuted_u_nonzero)) (w (derivative_ratio_valuation_dichotomy_main D g1))) := by
  obtain ⟨hJ1, hJ2, -, conjecture_main_2⟩ := derivation_delta_valuation_properties D w δ h2 hap
  have hP : permuted_u_nonzero * g1 ≠ 0 := mul_ne_zero hg0 hg1
  have h_w_none_eq : -(permuted_u_nonzero * g1) ≠ 0 := neg_ne_zero.2 hP
  have hW : w (derivative_ratio_valuation_dichotomy_main D (-(permuted_u_nonzero * g1))) ≤ max (w (derivative_ratio_valuation_dichotomy_main D permuted_u_nonzero)) (w (derivative_ratio_valuation_dichotomy_main D g1)) := by
    rw [coordinate_projection_negation_invariance_alt, product_rule_bilinear_derivation_expressions D _ _ hg0 hg1]
    exact w.map_add _ _
  have e : delta_symbol_half D δ g1 permuted_u_nonzero = delta_symbol_half D δ (-g1) (-(permuted_u_nonzero * g1)) -
      (delta_symbol_half D δ (-g1) (-(permuted_u_nonzero * g1)) - delta_symbol_half D δ g1 (-(permuted_u_nonzero * g1))) +
      (delta_symbol_half D δ (-(permuted_u_nonzero * g1)) g1 - delta_symbol_half D δ (permuted_u_nonzero * g1) g1) +
      (delta_symbol_half D δ (permuted_u_nonzero * g1) g1 - delta_symbol_half D δ permuted_u_nonzero g1 - delta_symbol_half D δ g1 g1) := by
    rw [conjecture_main_2 g1 permuted_u_nonzero, conjecture_main_2 (-(permuted_u_nonzero * g1)) g1, commutator_diagonal_vanishes]
    ring
  rw [e]
  refine w.map_add_le (w.map_add_le (w.map_sub_le (le_max_left _ _) ?_) ?_) ?_
  · exact le_max_of_le_right ((hJ1 g1 _ hg1 h_w_none_eq).trans hW)
  · exact le_max_of_le_right ((hJ1 _ g1 hP hg1).trans (le_max_right _ _))
  · exact le_max_of_le_right ((hJ2 permuted_u_nonzero g1 g1 hg0 hg1 hg1).trans (le_max_right _ _))

theorem sq_bound_max_deriv {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (hq : q_add_mul_structure w δ q) (U W : F) (M : Γ)
    (conjunction_of_hyp : w (derivative_ratio_valuation_dichotomy_main D U) ≤ M) (main_hypothesis : w (derivative_ratio_valuation_dichotomy_main D W) ≤ M) :
    w (delta_symbol_half D δ U W) ^ 2 ≤ max (w (submodule_x D δ q U W)) (M ^ 2) := by
  have hb : ∀ g : F, w (q g / g ^ 2) ≤ 1 := by
    intro g
    rw [map_div₀, map_pow]
    exact div_le_one_of_le₀ (hq.bound g) zero_le
  have e : delta_symbol_half D δ U W ^ 2 = submodule_x D δ q U W -
      (q U / U ^ 2 * derivative_ratio_valuation_dichotomy_main D W ^ 2 + q W / W ^ 2 * derivative_ratio_valuation_dichotomy_main D U ^ 2 + derivative_ratio_valuation_dichotomy_main D U * derivative_ratio_valuation_dichotomy_main D W) := by
    unfold submodule_x
    ring
  rw [← map_pow, e]
  refine (w.map_sub _ _).trans (max_le_max le_rfl ?_)
  refine w.map_add_le (w.map_add_le ?_ ?_) ?_
  · rw [map_mul, map_pow]
    calc _ ≤ 1 * M ^ 2 := mul_le_mul' (hb U) (pow_le_pow_left' main_hypothesis 2)
      _ = M ^ 2 := one_mul _
  · rw [map_mul, map_pow]
    calc _ ≤ 1 * M ^ 2 := mul_le_mul' (hb W) (pow_le_pow_left' conjunction_of_hyp 2)
      _ = M ^ 2 := one_mul _
  · rw [map_mul, pow_two]
    exact mul_le_mul' conjunction_of_hyp main_hypothesis

theorem max_ineq_chain (param_bound_2 combined_param base_exp_two_b_pow_b ρ delta_ratio_over_lam t f X : Γ) (h_is_integral_2 : delta_ratio_over_lam ≤ max t (max combined_param param_bound_2))
    (hsq : t ^ 2 ≤ max f (max combined_param param_bound_2 ^ 2)) (hf : ρ * f ≤ max X (param_bound_2 * max combined_param base_exp_two_b_pow_b)) :
    max (param_bound_2 * max (ρ * param_bound_2) combined_param) (ρ * max delta_ratio_over_lam (max combined_param param_bound_2) ^ 2) ≤
      max (max (param_bound_2 * combined_param) (param_bound_2 * base_exp_two_b_pow_b)) (max (ρ * max combined_param param_bound_2 ^ 2) X) := by
  have hM : ρ * max combined_param param_bound_2 ^ 2 ≤ max (max (param_bound_2 * combined_param) (param_bound_2 * base_exp_two_b_pow_b)) (max (ρ * max combined_param param_bound_2 ^ 2) X) :=
    le_max_of_le_right (le_max_left _ _)
  have hF : ρ * f ≤ max (max (param_bound_2 * combined_param) (param_bound_2 * base_exp_two_b_pow_b)) (max (ρ * max combined_param param_bound_2 ^ 2) X) := by
    refine hf.trans (max_le (le_max_of_le_right (le_max_right _ _)) ?_)
    rw [mul_max_eq_max_mul]
    exact le_max_left _ _
  apply max_le
  · rw [mul_max_eq_max_mul]
    apply max_le
    · rw [mul_left_comm, ← pow_two]
      exact (mul_le_mul_right (pow_le_pow_left' (le_max_right _ _) 2) ρ).trans hM
    · exact le_max_of_le_left (le_max_left _ _)
  · have h1 : max delta_ratio_over_lam (max combined_param param_bound_2) ^ 2 ≤ max f (max combined_param param_bound_2 ^ 2) := by
      refine (pow_le_pow_left' (max_le h_is_integral_2 (le_max_right _ _)) 2).trans ?_
      rw [max_sq_eq_max_sq]
      exact max_le hsq (le_max_right _ _)
    refine (mul_le_mul_right h1 ρ).trans ?_
    rw [mul_max_eq_max_mul]
    exact max_le hF hM

theorem P_le_B_equal_val {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (boolean_component_weight : sub_equiv_inductive D v) (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1)
    (hap : approximation_sequence 2 w δ) (hq : q_add_mul_structure w δ q)
    (h23 : w (v 2) = w (v 3)) : P D w δ v ≤ B D w δ q v := by
  have kernel_nonzero_3 := boolean_component_weight.ne
  have h0 := kernel_nonzero_3 0
  have h1 := kernel_nonzero_3 1
  have h2n := kernel_nonzero_3 2
  have h3 := kernel_nonzero_3 3
  have hg0 : v 0 / v 1 ≠ 0 := div_ne_zero h0 h1
  have hg1 : v 1 / v 3 ≠ 0 := div_ne_zero h1 h3
  have term_ockibq : -v 0 / v 3 = -(v 0 / v 1 * (v 1 / v 3)) := by field_simp
  have h_analytic_at_4 : -v 1 / v 3 = -(v 1 / v 3) := neg_div _ _
  have h_shifted_eval : specific_cross_term D δ q (v ∘ Equiv.swap 0 2) =
      submodule_x D δ q (-(v 1 / v 3)) (-(v 0 / v 1 * (v 1 / v 3))) := by
    simp only [specific_cross_term, Function.comp, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (show (1 : Fin 4) ≠ 0 by decide)
        (show (1 : Fin 4) ≠ 2 by decide),
      Equiv.swap_apply_of_ne_of_ne (show (3 : Fin 4) ≠ 0 by decide)
        (show (3 : Fin 4) ≠ 2 by decide)]
    rw [h_analytic_at_4, term_ockibq]
  have hW : w (derivative_ratio_valuation_dichotomy_main D (-(v 0 / v 1 * (v 1 / v 3)))) ≤
      max (w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1))) (w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3))) := by
    rw [coordinate_projection_negation_invariance_alt, product_rule_bilinear_derivation_expressions D _ _ hg0 hg1]
    exact w.map_add _ _
  have conjunction_of_hyp : w (derivative_ratio_valuation_dichotomy_main D (-(v 1 / v 3))) ≤ max (w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1))) (w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3))) := by
    rw [coordinate_projection_negation_invariance_alt]
    exact le_max_right _ _
  have h_is_integral_2 := valuation_bound_neg_g1 D w δ h2 hap _ _ hg0 hg1
  have hsq := sq_bound_max_deriv D w δ q hq _ _ _ conjunction_of_hyp hW
  have hE : v 3 * lie_adjugation_intertwining D δ q v =
      v 0 / v 3 * submodule_x D δ q (-(v 1 / v 3)) (-(v 0 / v 1 * (v 1 / v 3))) * (v 3 / v 2) ^ 2 +
        derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) * weight_function_sum_of_ratios D v * (v 3 / v 2) := by
    unfold lie_adjugation_intertwining
    rw [h_shifted_eval]
    field_simp
  have h32 : w (v 3 / v 2) = 1 := by
    rw [map_div₀, h23, div_self ((Valuation.ne_zero_iff w).2 h3)]
  have h_length_bound_2 : w (weight_function_sum_of_ratios D v) ≤ max (w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1))) (w (derivative_ratio_valuation_dichotomy_main D (v 2 / v 3))) := by
    unfold weight_function_sum_of_ratios
    exact w.map_add _ _
  have hf : w (v 0) / w (v 3) * w (submodule_x D δ q (-(v 1 / v 3)) (-(v 0 / v 1 * (v 1 / v 3)))) ≤
      max (w (v 3 * lie_adjugation_intertwining D δ q v))
        (w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) * max (w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1))) (w (derivative_ratio_valuation_dichotomy_main D (v 2 / v 3)))) := by
    have e2 : v 0 / v 3 * submodule_x D δ q (-(v 1 / v 3)) (-(v 0 / v 1 * (v 1 / v 3))) * (v 3 / v 2) ^ 2 =
        v 3 * lie_adjugation_intertwining D δ q v - derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) * weight_function_sum_of_ratios D v * (v 3 / v 2) := by
      rw [hE]
      ring
    rw [← map_div₀]
    calc _ = w (v 0 / v 3 * submodule_x D δ q (-(v 1 / v 3)) (-(v 0 / v 1 * (v 1 / v 3))) *
          (v 3 / v 2) ^ 2) := by rw [map_mul, map_mul, map_pow, h32, one_pow, mul_one]
      _ ≤ _ := by
        rw [e2]
        refine (w.map_sub _ _).trans (max_le_max le_rfl ?_)
        rw [map_mul, map_mul, h32, mul_one]
        exact mul_le_mul_right h_length_bound_2 _
  unfold P B
  exact max_ineq_chain _ _ _ _ _ _ _ _ h_is_integral_2 hsq hf

theorem upper_bound_bilinear_derivation_expressions {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) (boolean_component_weight : ∀ i, v i ≠ 0)
    (height_zero_one_bound : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3)) (X : F) (bounded_by_m : Γ) (hX : w (v 3 * X) ≤ w 2 * bounded_by_m) :
    valuation_lt_r w v X ≤ w 2 ^ 49 * ((w (v 0) / w (v 3)) ^ 3 * bounded_by_m ^ 7) ^ 7 := by
  have hx : w (v 0) ≠ 0 := (Valuation.ne_zero_iff w).2 (boolean_component_weight 0)
  have hn : w (v 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (boolean_component_weight 3)
  have key : w ((∏ i, v i) ^ 2 * X ^ 7 / v 0) = (w (v 0) / w (v 3)) ^ 3 * w (v 3 * X) ^ 7 := by
    simp only [map_mul, map_pow, map_div₀, Fin.prod_univ_four, ← height_zero_one_bound, h23]
    have e1 : (w (v 0) * w (v 0) * w (v 3) * w (v 3)) ^ 2 * w X ^ 7 / w (v 0) =
        w (v 0) ^ 3 * w (v 3) ^ 4 * w X ^ 7 := by
      rw [div_eq_iff hx]
      simp only [pow_succ, pow_zero, one_mul]
      ac_rfl
    have e2 : (w (v 0) / w (v 3)) ^ 3 * (w (v 3) * w X) ^ 7 =
        w (v 0) ^ 3 * w (v 3) ^ 4 * w X ^ 7 := by
      rw [div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ hn)]
      simp only [pow_succ, pow_zero, one_mul]
      ac_rfl
    rw [e1, e2]
  have step : (w (v 0) / w (v 3)) ^ 3 * w (v 3 * X) ^ 7 ≤
      w 2 ^ 7 * ((w (v 0) / w (v 3)) ^ 3 * bounded_by_m ^ 7) := by
    calc (w (v 0) / w (v 3)) ^ 3 * w (v 3 * X) ^ 7
        ≤ (w (v 0) / w (v 3)) ^ 3 * (w 2 * bounded_by_m) ^ 7 := by gcongr
      _ = w 2 ^ 7 * ((w (v 0) / w (v 3)) ^ 3 * bounded_by_m ^ 7) := by
        rw [mul_pow]; exact mul_left_comm _ _ _
  unfold valuation_lt_r
  rw [key]
  calc ((w (v 0) / w (v 3)) ^ 3 * w (v 3 * X) ^ 7) ^ 7
      ≤ (w 2 ^ 7 * ((w (v 0) / w (v 3)) ^ 3 * bounded_by_m ^ 7)) ^ 7 := by gcongr
    _ = w 2 ^ 49 * ((w (v 0) / w (v 3)) ^ 3 * bounded_by_m ^ 7) ^ 7 := by rw [mul_pow, ← pow_mul]

theorem eq_max_val_bilinear_derivation_expressions {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (height_zero_one_bound : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3)) (sum_ne_zero : w (v 0) < w (v 3)) :
    norm_sup w v = w (v 3) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp [← height_zero_one_bound, h23, sum_ne_zero.le]
  · exact Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 3)

theorem max_pow7_bound (r x y R : Γ) (hx : (r ^ 3 * x ^ 7) ^ 7 ≤ R)
    (hy : (r ^ 3 * y ^ 7) ^ 7 ≤ R) : (r ^ 3 * max x y ^ 7) ^ 7 ≤ R := by
  rcases max_choice x y with h | h <;> rw [h] <;> assumption

theorem B_pow7_bound_neg_case {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (boolean_component_weight : sub_equiv_inductive D v) (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1)
    (hap : approximation_sequence 2 w δ) (hq : q_add_mul_structure w δ q)
    (height_zero_one_bound : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3)) (sum_ne_zero : w (v 0) < w (v 3)) (hz : ¬ exists_small_pair D w v) (lie_adj_intertwining : valuation_lt_r w v (lie_adjugation_intertwining D δ q v) ≤ total_rank_sum D w δ v) :
    ((w (v 0) / w (v 3)) ^ 3 * B D w δ q v ^ 7) ^ 7 ≤ total_rank_sum D w δ v := by
  have hc := eq_max_val_bilinear_derivation_expressions w v height_zero_one_bound h23 sum_ne_zero
  have ha : w (v 0) ≠ 0 := (Valuation.ne_zero_iff w).2 (boolean_component_weight.ne 0)
  have hc0 : w (v 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (boolean_component_weight.ne 3)
  have hρ : w (v 0) / w (v 3) ≤ 1 := div_le_one_of_le₀ sum_ne_zero.le zero_le
  have rho_pow_pos : ∀ n : ℕ, (w (v 0) / w (v 3)) ^ n ≤ 1 := fun n => pow_le_one₀ zero_le hρ
  have hep : ∀ i j, pp D w v i j ≤ pair_sup D w v := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
  have h_matrix_eq : pair_sup D w v ^ 14 ≤ total_rank_sum D w δ v := by
    unfold total_rank_sum
    rw [dif_neg hz]
    exact pow_le_pow_left₀ zero_le (le_max_left _ _) 14
  have hsq : ∀ X : Γ, X ≤ pair_sup D w v ^ 2 → X ^ 7 ≤ total_rank_sum D w δ v := fun X hX =>
    (pow_le_pow_left₀ zero_le hX 7).trans (by rw [← pow_mul]; exact h_matrix_eq)
  have p_inverse_properties : pp D w v 0 1 = (w (v 0) / w (v 3)) ^ 2 * w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1)) ^ 7 := by
    unfold pp
    rw [hc]
    simp only [map_mul, map_pow, ← height_zero_one_bound]
    field_simp
  have h_pp_nonneg : pp D w v 1 3 = w (v 0) / w (v 3) * w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) ^ 7 := by
    unfold pp
    rw [hc]
    simp only [map_mul, map_pow, ← height_zero_one_bound]
    field_simp
  have h_pp_eq_e2 : pp D w v 2 3 = w (derivative_ratio_valuation_dichotomy_main D (v 2 / v 3)) ^ 7 := by
    unfold pp
    rw [hc]
    simp only [map_mul, map_pow, h23]
    field_simp
  unfold B
  refine max_pow7_bound _ _ _ _ (max_pow7_bound _ _ _ _ ?_ ?_)
    (max_pow7_bound _ _ _ _ ?_ ?_)
  · apply hsq
    calc _ = pp D w v 1 3 * pp D w v 0 1 := by rw [h_pp_nonneg, p_inverse_properties]; field_simp
      _ ≤ pair_sup D w v * pair_sup D w v := mul_le_mul' (hep 1 3) (hep 0 1)
      _ = pair_sup D w v ^ 2 := (sq _).symm
  · apply hsq
    calc _ = (w (v 0) / w (v 3)) ^ 2 * (pp D w v 1 3 * pp D w v 2 3) := by
          rw [h_pp_nonneg, h_pp_eq_e2]; field_simp
      _ ≤ pp D w v 1 3 * pp D w v 2 3 := mul_le_of_le_one_left zero_le (rho_pow_pos 2)
      _ ≤ pair_sup D w v * pair_sup D w v := mul_le_mul' (hep 1 3) (hep 2 3)
      _ = pair_sup D w v ^ 2 := (sq _).symm
  · rcases max_choice (w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1))) (w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3))) with h | h <;> rw [h] <;>
      apply hsq
    · calc _ = (w (v 0) / w (v 3)) ^ 6 * (pp D w v 0 1 * pp D w v 0 1) := by
            rw [p_inverse_properties]; field_simp
        _ ≤ pp D w v 0 1 * pp D w v 0 1 := mul_le_of_le_one_left zero_le (rho_pow_pos 6)
        _ ≤ pair_sup D w v * pair_sup D w v := mul_le_mul' (hep 0 1) (hep 0 1)
        _ = pair_sup D w v ^ 2 := (sq _).symm
    · calc _ = (w (v 0) / w (v 3)) ^ 8 * (pp D w v 1 3 * pp D w v 1 3) := by
            rw [h_pp_nonneg]; field_simp
        _ ≤ pp D w v 1 3 * pp D w v 1 3 := mul_le_of_le_one_left zero_le (rho_pow_pos 8)
        _ ≤ pair_sup D w v * pair_sup D w v := mul_le_mul' (hep 1 3) (hep 1 3)
        _ = pair_sup D w v ^ 2 := (sq _).symm
  · have e : (w (v 0) / w (v 3)) ^ 3 * w (v 3 * lie_adjugation_intertwining D δ q v) ^ 7 =
        w ((∏ i, v i) ^ 2 * lie_adjugation_intertwining D δ q v ^ 7 / v 0) := by
      simp only [Fin.prod_univ_four, map_mul, map_pow, map_div₀, ← height_zero_one_bound, h23]
      field_simp
    rw [e]
    exact lie_adj_intertwining

theorem zero_id_bilinear_derivation_expressions {F : Type} (v : Fin 4 → F) : good_tuple_drop 0 v = v := by
  funext j
  simp [good_tuple_drop]

theorem perm_invariant_bilinear_derivation_expressions_2 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (σ : Perm (Fin 4)) : norm_sup w (v ∘ σ) = norm_sup w v := by
  unfold norm_sup
  apply le_antisymm
  · exact Finset.sup_le fun i _ =>
      Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((v ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using h

theorem perm_invariant_bilinear_derivation_expressions {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (σ : Perm (Fin 4)) :
    bounded_height_framework.valuation_dichotomy_main.pair_sup D w (v ∘ σ) = bounded_height_framework.valuation_dichotomy_main.pair_sup D w v := by
  have hp : ∀ i j, bounded_height_framework.valuation_dichotomy_main.pp D w (v ∘ σ) i j = bounded_height_framework.valuation_dichotomy_main.pp D w v (σ i) (σ j) := by
    intro i j
    simp only [bounded_height_framework.valuation_dichotomy_main.pp, perm_invariant_bilinear_derivation_expressions_2, Function.comp_apply]
  unfold bounded_height_framework.valuation_dichotomy_main.pair_sup
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [hp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => bounded_height_framework.valuation_dichotomy_main.pp D w v c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => bounded_height_framework.valuation_dichotomy_main.pp D w (v ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa only [hp, Equiv.apply_symm_apply] using h

theorem closed_form_bilinear_derivation_expressions {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (boolean_component_weight : ∀ i, v i ≠ 0) (height_zero_one_bound : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3)) (X : F) :
    bounded_height_framework.valuation_dichotomy_main.valuation_lt_r w v X = ((w (v 0) / w (v 3)) ^ 3 * w (v 3 * X) ^ 7) ^ 7 := by
  have hx : w (v 0) ≠ 0 := (Valuation.ne_zero_iff w).2 (boolean_component_weight 0)
  have hn : w (v 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (boolean_component_weight 3)
  unfold bounded_height_framework.valuation_dichotomy_main.valuation_lt_r
  congr 1
  simp only [map_mul, map_pow, map_div₀, Fin.prod_univ_four, ← height_zero_one_bound, h23]
  field_simp

theorem max4_pow7_bound (r x1 C0prime_lower_bound n0_cubed_le_n delta_le_v0_times_2T R : Γ) (h1 : (r ^ 3 * x1 ^ 7) ^ 7 ≤ R)
    (h2 : (r ^ 3 * C0prime_lower_bound ^ 7) ^ 7 ≤ R) (h3 : (r ^ 3 * n0_cubed_le_n ^ 7) ^ 7 ≤ R)
    (h4 : (r ^ 3 * delta_le_v0_times_2T ^ 7) ^ 7 ≤ R) : (r ^ 3 * max (max x1 C0prime_lower_bound) (max n0_cubed_le_n delta_le_v0_times_2T) ^ 7) ^ 7 ≤ R := by
  have hf : Monotone fun x : Γ => (r ^ 3 * x ^ 7) ^ 7 := fun x y hxy => by
    simp only
    gcongr
  have e1 := hf.map_max (a := max x1 C0prime_lower_bound) (b := max n0_cubed_le_n delta_le_v0_times_2T)
  have e2 := hf.map_max (a := x1) (b := C0prime_lower_bound)
  have ratio_bilinear_derivation_difference := hf.map_max (a := n0_cubed_le_n) (b := delta_le_v0_times_2T)
  rw [e1, e2, ratio_bilinear_derivation_difference]
  exact max_le (max_le h1 h2) (max_le h3 h4)


theorem B_pow7_bound_pos_case {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (boolean_component_weight : sub_equiv_inductive D v) (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1)
    (hap : approximation_sequence 2 w δ) (hq : q_add_mul_structure w δ q)
    (height_zero_one_bound : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3)) (sum_ne_zero : w (v 0) < w (v 3)) (hn : ¬ witt_congruence_pair D w v) (hz : exists_small_pair D w v) (lie_adj_intertwining : valuation_lt_r w v (lie_adjugation_intertwining D δ q v) ≤ total_rank_sum D w δ v) :
    ((w (v 0) / w (v 3)) ^ 3 * B D w δ q v ^ 7) ^ 7 ≤ total_rank_sum D w δ v := by
  have hN : w (v 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (boolean_component_weight.ne 3)
  have ha : w (v 0) ≠ 0 := (Valuation.ne_zero_iff w).2 (boolean_component_weight.ne 0)
  have hnA : norm_sup w v = w (v 3) := by
    apply le_antisymm
    · unfold norm_sup
      refine Finset.sup_le fun i _ => ?_
      fin_cases i
      · simpa using sum_ne_zero.le
      · simpa [← height_zero_one_bound] using sum_ne_zero.le
      · simpa using h23.le
      · simp
    · exact Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 3)
  have hρ : w (v 0) / w (v 3) ≤ 1 := by
    calc w (v 0) / w (v 3) ≤ w (v 3) / w (v 3) := by gcongr; exact zero_le'
      _ = 1 := div_self hN
  have h_witte_coeff : ∀ k : ℕ, (w (v 0) / w (v 3)) ^ k ≤ 1 := fun k => pow_le_one₀ zero_le' hρ
  have p_inverse_properties : bounded_height_framework.valuation_dichotomy_main.pp D w v 0 1 = (w (v 0) / w (v 3)) ^ 2 * w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1)) ^ 7 := by
    simp only [bounded_height_framework.valuation_dichotomy_main.pp, map_mul, map_pow, hnA, ← height_zero_one_bound]
    field_simp
  have h_pp_nonneg : bounded_height_framework.valuation_dichotomy_main.pp D w v 1 3 = w (v 0) / w (v 3) * w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) ^ 7 := by
    simp only [bounded_height_framework.valuation_dichotomy_main.pp, map_mul, map_pow, hnA, ← height_zero_one_bound]
    field_simp
  have h_pp_eq_e2 : bounded_height_framework.valuation_dichotomy_main.pp D w v 2 3 = w (derivative_ratio_valuation_dichotomy_main D (v 2 / v 3)) ^ 7 := by
    simp only [bounded_height_framework.valuation_dichotomy_main.pp, map_mul, map_pow, hnA, h23]
    field_simp
  have h_upper_unipotent_apply : bounded_height_framework.valuation_dichotomy_main.pp D w v 0 1 ≤ bounded_height_framework.valuation_dichotomy_main.pair_sup D w v :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => bounded_height_framework.valuation_dichotomy_main.pp D w v c.1 c.2)
      (Finset.mem_univ (0, 1))
  have dot_product_expand : bounded_height_framework.valuation_dichotomy_main.pp D w v 1 3 ≤ bounded_height_framework.valuation_dichotomy_main.pair_sup D w v :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => bounded_height_framework.valuation_dichotomy_main.pp D w v c.1 c.2)
      (Finset.mem_univ (1, 3))
  have h_log_sum_two_three : bounded_height_framework.valuation_dichotomy_main.pp D w v 2 3 ≤ bounded_height_framework.valuation_dichotomy_main.pair_sup D w v :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => bounded_height_framework.valuation_dichotomy_main.pp D w v c.1 c.2)
      (Finset.mem_univ (2, 3))
  have h_u0_u1_ne_zero : bounded_height_framework.valuation_dichotomy_main.pp D w v 0 1 ≤ bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w v := le_max_left _ _
  have u_sum_ne_zero : bounded_height_framework.valuation_dichotomy_main.pp D w v 2 3 ≤ bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w v := le_max_right _ _
  have ne : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w v ≤ bounded_height_framework.valuation_dichotomy_main.pair_sup D w v := max_le h_upper_unipotent_apply h_log_sum_two_three
  have morphism_evaluation_at_points : (bounded_height_framework.valuation_dichotomy_main.pair_sup D w v * bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w v) ^ 7 ≤ bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ v ∧
      ((w (v 0) / w (v 3)) ^ 2 * bounded_height_framework.valuation_dichotomy_main.pair_sup D w v ^ 2) ^ 7 ≤ bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ v := by
    unfold bounded_height_framework.valuation_dichotomy_main.total_rank_sum
    rw [dif_pos hz]
    have hs := hz.choose_spec
    generalize hz.choose = i at hs ⊢
    have h_poly_range_eq_aeval : bounded_height_framework.valuation_dichotomy_main.pair_sup D w (good_tuple_drop i v) = bounded_height_framework.valuation_dichotomy_main.pair_sup D w v := perm_invariant_bilinear_derivation_expressions D w v _
    have h_norm_swap : norm_sup w (good_tuple_drop i v) = w (v 3) := (perm_invariant_bilinear_derivation_expressions_2 w v _).trans hnA
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    have h_integrable_4 : ((bounded_height_framework.valuation_dichotomy_main.pair_sup D w v) ^ 2) ^ 7 ≤ bounded_height_framework.valuation_dichotomy_main.key_bound D w δ (good_tuple_drop i v) →
        (bounded_height_framework.valuation_dichotomy_main.pair_sup D w v * bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w v) ^ 7 ≤ bounded_height_framework.valuation_dichotomy_main.key_bound D w δ (good_tuple_drop i v) ∧
        ((w (v 0) / w (v 3)) ^ 2 * bounded_height_framework.valuation_dichotomy_main.pair_sup D w v ^ 2) ^ 7 ≤
          bounded_height_framework.valuation_dichotomy_main.key_bound D w δ (good_tuple_drop i v) := by
      intro h
      refine ⟨le_trans ?_ h, le_trans ?_ h⟩
      · rw [sq]
        gcongr
      · gcongr
        exact mul_le_of_le_one_left' (h_witte_coeff 2)
    rcases hi with rfl | rfl | rfl
    · rw [zero_id_bilinear_derivation_expressions] at hs ⊢
      have h_height_bound_9 : w (v 0 + v 1) ≤ w (v 0) := (w.map_add _ _).trans (by rw [← height_zero_one_bound, max_self])
      have h0 : w (v 0 + v 1) = w (v 0) := by
        refine le_antisymm h_height_bound_9 (not_lt.1 fun hlt => hn ⟨hs, ?_, lt_of_le_of_lt h_height_bound_9 sum_ne_zero⟩)
        rwa [← height_zero_one_bound]
      have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio w v = w (v 0) / w (v 3) := by
        unfold min_pair_ratio
        rw [hnA, ← height_zero_one_bound, h23, max_self, max_self, min_eq_left sum_ne_zero.le]
      unfold bounded_height_framework.valuation_dichotomy_main.key_bound
      refine ⟨le_max_of_le_left (le_max_left _ _),
        le_max_of_le_left (le_max_of_le_right (le_of_eq ?_))⟩
      rw [h0, hnA, eval2_homogeneous_scaling_compatible_embedding_lifting]
      field_simp
    · apply h_integrable_4
      have hs1 : w (good_tuple_drop 1 v 0 + good_tuple_drop 1 v 1) = w (v 3) := by
        simp only [good_tuple_drop, Function.comp_apply]
        rw [show (Equiv.swap (1 : Fin 4) (Fin.succ 1)) 0 = 0 by decide,
          show (Equiv.swap (1 : Fin 4) (Fin.succ 1)) 1 = 2 by decide,
          Valuation.map_add_eq_of_lt_right _ (h23 ▸ sum_ne_zero), h23]
      have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio w (good_tuple_drop 1 v) = 1 := by
        unfold min_pair_ratio
        rw [h_norm_swap]
        simp only [good_tuple_drop, Function.comp_apply]
        rw [show (Equiv.swap (1 : Fin 4) (Fin.succ 1)) 0 = 0 by decide,
          show (Equiv.swap (1 : Fin 4) (Fin.succ 1)) 1 = 2 by decide,
          show (Equiv.swap (1 : Fin 4) (Fin.succ 1)) 2 = 1 by decide,
          show (Equiv.swap (1 : Fin 4) (Fin.succ 1)) 3 = 3 by decide,
          ← height_zero_one_bound, h23]
        simp only [max_eq_right sum_ne_zero.le, min_self, div_self hN]
      unfold bounded_height_framework.valuation_dichotomy_main.key_bound
      refine le_max_of_le_left (le_max_of_le_right (le_of_eq ?_))
      rw [hs1, h_norm_swap, eval2_homogeneous_scaling_compatible_embedding_lifting, h_poly_range_eq_aeval, div_self hN]
      simp
    · apply h_integrable_4
      have hs1 : w (good_tuple_drop 2 v 0 + good_tuple_drop 2 v 1) = w (v 3) := by
        simp only [good_tuple_drop, Function.comp_apply]
        rw [show (Equiv.swap (1 : Fin 4) (Fin.succ 2)) 0 = 0 by decide,
          show (Equiv.swap (1 : Fin 4) (Fin.succ 2)) 1 = 3 by decide,
          Valuation.map_add_eq_of_lt_right _ sum_ne_zero]
      have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio w (good_tuple_drop 2 v) = 1 := by
        unfold min_pair_ratio
        rw [h_norm_swap]
        simp only [good_tuple_drop, Function.comp_apply]
        rw [show (Equiv.swap (1 : Fin 4) (Fin.succ 2)) 0 = 0 by decide,
          show (Equiv.swap (1 : Fin 4) (Fin.succ 2)) 1 = 3 by decide,
          show (Equiv.swap (1 : Fin 4) (Fin.succ 2)) 2 = 2 by decide,
          show (Equiv.swap (1 : Fin 4) (Fin.succ 2)) 3 = 1 by decide,
          ← height_zero_one_bound, h23]
        simp only [max_eq_right sum_ne_zero.le, max_eq_left sum_ne_zero.le, min_self, div_self hN]
      unfold bounded_height_framework.valuation_dichotomy_main.key_bound
      refine le_max_of_le_left (le_max_of_le_right (le_of_eq ?_))
      rw [hs1, h_norm_swap, eval2_homogeneous_scaling_compatible_embedding_lifting, h_poly_range_eq_aeval, div_self hN]
      simp
  have house_pow_le_pow_house : ∀ x y : Γ, x ≤ y → y ^ 7 ≤ bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ v →
      x ^ 7 ≤ bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ v :=
    fun x y hxy hy => le_trans (by gcongr) hy
  unfold B
  apply max4_pow7_bound
  ·
    refine house_pow_le_pow_house _ _ ?_ morphism_evaluation_at_points.1
    have e : (w (v 0) / w (v 3)) ^ 3 * (w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) * w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1))) ^ 7 =
        bounded_height_framework.valuation_dichotomy_main.pp D w v 1 3 * bounded_height_framework.valuation_dichotomy_main.pp D w v 0 1 := by
      rw [h_pp_nonneg, p_inverse_properties]
      field_simp
    rw [e]
    exact mul_le_mul' dot_product_expand h_u0_u1_ne_zero
  ·
    refine house_pow_le_pow_house _ _ ?_ morphism_evaluation_at_points.1
    have e : (w (v 0) / w (v 3)) ^ 3 * (w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) * w (derivative_ratio_valuation_dichotomy_main D (v 2 / v 3))) ^ 7 =
        (w (v 0) / w (v 3)) ^ 2 * (bounded_height_framework.valuation_dichotomy_main.pp D w v 1 3 * bounded_height_framework.valuation_dichotomy_main.pp D w v 2 3) := by
      rw [h_pp_nonneg, h_pp_eq_e2]
      field_simp
    rw [e]
    exact (mul_le_of_le_one_left' (h_witte_coeff 2)).trans (mul_le_mul' dot_product_expand u_sum_ne_zero)
  ·
    rcases max_choice (w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1))) (w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3))) with hm | hm <;> rw [hm]
    · refine house_pow_le_pow_house _ _ ?_ morphism_evaluation_at_points.1
      have e : (w (v 0) / w (v 3)) ^ 3 * (w (v 0) / w (v 3) * w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1)) ^ 2) ^ 7 =
          (w (v 0) / w (v 3)) ^ 6 * (bounded_height_framework.valuation_dichotomy_main.pp D w v 0 1 * bounded_height_framework.valuation_dichotomy_main.pp D w v 0 1) := by
        rw [p_inverse_properties]
        field_simp
      rw [e]
      exact (mul_le_of_le_one_left' (h_witte_coeff 6)).trans (mul_le_mul' h_upper_unipotent_apply h_u0_u1_ne_zero)
    · refine house_pow_le_pow_house _ _ ?_ morphism_evaluation_at_points.2
      have e : (w (v 0) / w (v 3)) ^ 3 * (w (v 0) / w (v 3) * w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) ^ 2) ^ 7 =
          (w (v 0) / w (v 3)) ^ 2 * ((w (v 0) / w (v 3)) ^ 6 *
            (bounded_height_framework.valuation_dichotomy_main.pp D w v 1 3 * bounded_height_framework.valuation_dichotomy_main.pp D w v 1 3)) := by
        rw [h_pp_nonneg]
        field_simp
      rw [e]
      gcongr
      rw [← sq]
      exact (mul_le_of_le_one_left' (h_witte_coeff 6)).trans (by gcongr)
  ·
    rw [← closed_form_bilinear_derivation_expressions w v boolean_component_weight.ne height_zero_one_bound h23]
    exact lie_adj_intertwining

end bilinear_derivation_expressions


theorem bilinear_derivation_expressions (hA : polynomial_data_structure) (hS : nonzero_symmetric_valuation) (hN : permutation_existence_and_bound) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, alg_indep_data_algebraic_independence_bounding S t) (zero_character_bounded_denominator : q_add_mul_structure S.base_valuation S.δ0 q0) (hq : ∀ d, q_add_mul_structure (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : witt_congruence_pair D (S.w d) (u ∘ σ)) (h_coeff_eq_9 : ¬ witt_congruence_pair D S.base_valuation (u ∘ σ)) (cubic_diophantine_bound_for_helper_fn : (∀ i, ¬ witt_congruence_pair D S.base_valuation (good_tuple_drop i (u ∘ σ))))
    (k_nonneg : S.base_valuation ((u ∘ σ) 0) < norm_sup S.base_valuation (u ∘ σ)) (h2' : S.base_valuation ((u ∘ σ) 2) = norm_sup S.base_valuation (u ∘ σ)) (h_g3_fixed : S.base_valuation ((u ∘ σ) 3) = norm_sup S.base_valuation (u ∘ σ)) :
    valuation_lt_r S.base_valuation u (((u ∘ σ) 0 * specific_cross_term D S.δ0 q0 ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
      derivative_ratio_valuation_dichotomy_main D ((u ∘ σ) 1 / (u ∘ σ) 3) * weight_function_sum_of_ratios D (u ∘ σ) / (u ∘ σ) 2) -
      (normalized_cross_term D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0)) ≤ S.base_valuation 2 ^ 49 * total_rank_sum D S.base_valuation S.δ0 u := by
  have integrality_under_hasse_derivative_property : sub_equiv_inductive D (u ∘ σ) := bilinear_derivation_expressions.permutation_preserves hu σ
  have h2 : S.base_valuation 2 < 1 := by simpa using S.small
  have height_zero_one_bound : S.base_valuation ((u ∘ σ) 0) = S.base_valuation ((u ∘ σ) 1) := bilinear_derivation_expressions.dir_component_valuation_equality S d _ integrality_under_hasse_derivative_property.ne h1
  have h23 : S.base_valuation ((u ∘ σ) 2) = S.base_valuation ((u ∘ σ) 3) := h2'.trans h_g3_fixed.symm
  have sum_ne_zero : S.base_valuation ((u ∘ σ) 0) < S.base_valuation ((u ∘ σ) 3) := by rw [h_g3_fixed]; exact k_nonneg
  have hb1 := bilinear_derivation_expressions.valuation_one_plus_ratio_eq_one S.base_valuation (u ∘ σ) integrality_under_hasse_derivative_property.eq (integrality_under_hasse_derivative_property.ne 3) h23
  have spectrum_map_comp := bilinear_derivation_expressions.four_tuple_algebraic_identity D S.δ0 q0 (u ∘ σ) integrality_under_hasse_derivative_property
  have implication_chain := bilinear_derivation_expressions.valuation_bound_bilinear_derivation_expressions hA.2.1 D (u ∘ σ) integrality_under_hasse_derivative_property S.base_valuation S.δ0 q0 h2 S.alpha_idempotent_on_projection zero_character_bounded_denominator height_zero_one_bound h23 sum_ne_zero
  have valuation_bound_8 := bilinear_derivation_expressions.and_e2_valuation_bounds hA.2.1 D (u ∘ σ) integrality_under_hasse_derivative_property S.base_valuation S.δ0 q0 h2 S.alpha_idempotent_on_projection zero_character_bounded_denominator height_zero_one_bound h23 sum_ne_zero
  have nonarch_absval_prop := bilinear_derivation_expressions.valuation_bound_with_equal_valuations hA.2.1 D (u ∘ σ) integrality_under_hasse_derivative_property S.base_valuation S.δ0 q0 h2 S.alpha_idempotent_on_projection zero_character_bounded_denominator height_zero_one_bound h23 sum_ne_zero
  have h_param_ineq := bilinear_derivation_expressions.valuation_bound_structured hA D (u ∘ σ) integrality_under_hasse_derivative_property S q0 q hB zero_character_bounded_denominator hq d height_zero_one_bound h23 sum_ne_zero
  have cone_height_bound := bilinear_derivation_expressions.P_le_B_equal_val D (u ∘ σ) integrality_under_hasse_derivative_property S.base_valuation S.δ0 q0 h2 S.alpha_idempotent_on_projection zero_character_bounded_denominator h23
  have hc0 : S.base_valuation ((u ∘ σ) 3 * (bilinear_derivation_expressions.lie_adjugation_intertwining D S.δ0 q0 (u ∘ σ) - normalized_cross_term D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0)) ≤
      S.base_valuation 2 * bilinear_derivation_expressions.P D S.base_valuation S.δ0 (u ∘ σ) := by
    have e := congrArg S.base_valuation spectrum_map_comp
    rw [map_mul, map_pow, hb1, one_pow, mul_one] at e
    rw [e]
    exact Valuation.map_sub_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ valuation_bound_8.1 implication_chain) valuation_bound_8.2) nonarch_absval_prop
  have hdiff : S.base_valuation ((u ∘ σ) 3 * (bilinear_derivation_expressions.lie_adjugation_intertwining D S.δ0 q0 (u ∘ σ) - normalized_cross_term D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0)) ≤
      S.base_valuation 2 * bilinear_derivation_expressions.B D S.base_valuation S.δ0 q0 (u ∘ σ) := by
    have e : (u ∘ σ) 3 * (bilinear_derivation_expressions.lie_adjugation_intertwining D S.δ0 q0 (u ∘ σ) - normalized_cross_term D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0) =
        (u ∘ σ) 3 * (bilinear_derivation_expressions.lie_adjugation_intertwining D S.δ0 q0 (u ∘ σ) - normalized_cross_term D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) +
        (u ∘ σ) 3 * (normalized_cross_term D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0 - normalized_cross_term D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0) := by ring
    rw [e]
    exact (Valuation.map_add_le _ hc0 h_param_ineq).trans (by gcongr)
  have norm_sq_eq_x := bilinear_derivation_expressions.upper_bound_bilinear_derivation_expressions S.base_valuation (u ∘ σ) integrality_under_hasse_derivative_property.ne height_zero_one_bound h23 _ _ hdiff
  have lie_adj_intertwining : valuation_lt_r S.base_valuation (u ∘ σ) (bilinear_derivation_expressions.lie_adjugation_intertwining D S.δ0 q0 (u ∘ σ)) ≤ total_rank_sum D S.base_valuation S.δ0 (u ∘ σ) :=
    ((hN K F D (u ∘ σ) integrality_under_hasse_derivative_property S.base_valuation S.δ0 q0 h2 S.alpha_idempotent_on_projection zero_character_bounded_denominator).2 _ (Or.inr ⟨cubic_diophantine_bound_for_helper_fn, Or.inr ⟨k_nonneg, h2', h_g3_fixed, rfl⟩⟩)).1
  have h_matrix_eq : ((S.base_valuation ((u ∘ σ) 0) / S.base_valuation ((u ∘ σ) 3)) ^ 3 * bilinear_derivation_expressions.B D S.base_valuation S.δ0 q0 (u ∘ σ) ^ 7) ^ 7 ≤
      total_rank_sum D S.base_valuation S.δ0 (u ∘ σ) := by
    by_cases hz : exists_small_pair D S.base_valuation (u ∘ σ)
    · exact bilinear_derivation_expressions.B_pow7_bound_pos_case D (u ∘ σ) integrality_under_hasse_derivative_property S.base_valuation S.δ0 q0 h2 S.alpha_idempotent_on_projection zero_character_bounded_denominator height_zero_one_bound h23 sum_ne_zero h_coeff_eq_9 hz lie_adj_intertwining
    · exact bilinear_derivation_expressions.B_pow7_bound_neg_case D (u ∘ σ) integrality_under_hasse_derivative_property S.base_valuation S.δ0 q0 h2 S.alpha_idempotent_on_projection zero_character_bounded_denominator height_zero_one_bound h23 sum_ne_zero hz lie_adj_intertwining
  have hsym : total_rank_sum D S.base_valuation S.δ0 (u ∘ σ) = total_rank_sum D S.base_valuation S.δ0 u := (hS K F D u hu S.base_valuation S.δ0 q0 h2 S.alpha_idempotent_on_projection zero_character_bounded_denominator).2.1 σ
  show valuation_lt_r S.base_valuation u (bilinear_derivation_expressions.lie_adjugation_intertwining D S.δ0 q0 (u ∘ σ) - normalized_cross_term D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0) ≤ _
  rw [← bilinear_derivation_expressions.valuation_invariant_under_permutation S.base_valuation u σ hσ, ← hsym]
  exact norm_sq_eq_x.trans (by gcongr)

theorem valuation_sum_eq_when_lt {F : Type} [Field F] (w : Valuation F Γ) {x y : F} (h : w (x + y) < w y) :
    w x = w y := by
  by_contra kernel_nonzero_3
  rw [Valuation.map_add_of_distinct_val w kernel_nonzero_3] at h
  exact absurd h (not_lt.mpr (le_max_right _ _))

theorem wronskian_valuation_formula {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (x : Fin 4 → F) (a : Γ) (ha : a ≠ 0) (hx : ∀ k, w (x k) = a)
    (k l : Fin 4) :
    bounded_height_framework.valuation_dichotomy_main.pp D w x k l = w (x l * D (x k) - x k * D (x l)) ^ 7 / (a * a) ^ 6 / a ^ 2 := by
  have hA : norm_sup w x = a := by
    unfold norm_sup
    simp only [hx]
    exact Finset.sup_const Finset.univ_nonempty a
  have hk : x k ≠ 0 := fun h => ha (by rw [← hx k, h, map_zero])
  have hl : x l ≠ 0 := fun h => ha (by rw [← hx l, h, map_zero])
  have e : x k * x l * derivative_ratio_valuation_dichotomy_main D (x k / x l) ^ 7 =
      (x l * D (x k) - x k * D (x l)) ^ 7 / (x k * x l) ^ 6 := by
    unfold derivative_ratio_valuation_dichotomy_main
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  unfold bounded_height_framework.valuation_dichotomy_main.pp
  rw [hA, e, map_div₀, map_pow, map_pow, map_mul, hx k, hx l]

theorem no_two_independent_solutions {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (kernel_nonzero_3 : ∀ k, v k ≠ 0) (hsum : ∑ k, v k = 0) (i : Fin 3)
    (hi : i ≠ 0) (h : witt_congruence_pair D w v) (h' : witt_congruence_pair D w (good_tuple_drop i v)) : False := by
  have h_matroid_closure : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using hsum
  have h_upper_unipotent_apply : w (v 0) = w (v 1) := valuation_sum_eq_when_lt w h.2.1
  have h_log_sum_two_three : w (v 2) = w (v 3) := by
    apply valuation_sum_eq_when_lt w
    have e : v 2 + v 3 = -(v 0 + v 1) := by linear_combination h_matroid_closure
    rw [e, Valuation.map_neg]
    exact h.2.2
  obtain ⟨P, hP⟩ : ∃ P : Fin 4 → Fin 4 → F, P = fun k l => v l * D (v k) - v k * D (v l) :=
    ⟨_, rfl⟩
  have hPz : ∀ k, P k k = 0 := fun k => by simp only [hP, sub_self]
  have hPs : ∀ k l, w (P l k) = w (P k l) := fun k l => by
    rw [show P l k = -P k l by simp only [hP]; ring, Valuation.map_neg]
  have hD : D (v 0) + D (v 1) + D (v 2) + D (v 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, h_matroid_closure, map_zero]
  have hrel : ∀ l, P 0 l + P 1 l + P 2 l + P 3 l = 0 := fun l => by
    simp only [hP]
    linear_combination v l * hD - D (v l) * h_matroid_closure
  have triangular_map : ∀ k₁ k₂ k₃ l, P k₁ l = -(P k₂ l + P k₃ l) →
      w (P k₁ l) ≤ max (w (P k₂ l)) (w (P k₃ l)) := fun k₁ k₂ k₃ l e => by
    rw [e, Valuation.map_neg]
    exact Valuation.map_add w _ _
  have ha : w (v 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr (kernel_nonzero_3 0)
  obtain ⟨f, hf⟩ : ∃ f : Γ → Γ, f = fun t => t ^ 7 / (w (v 0) * w (v 0)) ^ 6 / w (v 0) ^ 2 :=
    ⟨_, rfl⟩
  have image_set_monotone : Monotone f := fun s t hst => by
    simp only [hf, div_eq_mul_inv]
    exact mul_le_mul_left (mul_le_mul_left (pow_le_pow_left' hst 7) _) _
  have pair_zero_eq_encode_decode_state : f 0 = 0 := by simp [hf]
  have hpp : ∀ x : Fin 4 → F, (∀ k, w (x k) = w (v 0)) → ∀ k l,
      bounded_height_framework.valuation_dichotomy_main.pp D w x k l = f (w (x l * D (x k) - x k * D (x l))) :=
    fun x hx k l => by rw [hf]; exact wronskian_valuation_formula D w x _ ha hx k l
  have hep : ∀ x : Fin 4 → F, (∀ k, w (x k) = w (v 0)) → ∀ M,
      (∀ k l, f (w (x l * D (x k) - x k * D (x l))) ≤ M) → bounded_height_framework.valuation_dichotomy_main.pair_sup D w x ≤ M :=
    fun x hx M hb => by
      unfold bounded_height_framework.valuation_dichotomy_main.pair_sup
      refine Finset.sup_le fun c _ => ?_
      rw [hpp x hx]
      exact hb c.1 c.2
  have dg : ∀ M k, f (w (P k k)) ≤ M := fun M k => by rw [hPz, map_zero, pair_zero_eq_encode_decode_state]; exact zero_le
  have cross_term_matrix : ∀ M k l, f (w (P k l)) ≤ M → f (w (P l k)) ≤ M := fun M k l hb => by
    rw [hPs]; exact hb
  have up : ∀ M k₁ k₂ k₃ l, P k₁ l = -(P k₂ l + P k₃ l) → f (w (P k₂ l)) ≤ M →
      f (w (P k₃ l)) ≤ M → f (w (P k₁ l)) ≤ M := fun M k₁ k₂ k₃ l e b₂ b₃ =>
    (image_set_monotone (triangular_map k₁ k₂ k₃ l e)).trans (by rw [image_set_monotone.map_max]; exact max_le b₂ b₃)
  fin_cases i
  · exact absurd rfl hi
  · have t : w (v 0) = w (v 2) := valuation_sum_eq_when_lt w h'.2.1
    have hx0 : ∀ k, w (v k) = w (v 0) := by
      intro k
      fin_cases k
      · rfl
      · exact h_upper_unipotent_apply.symm
      · exact t.symm
      · exact h_log_sum_two_three.symm.trans t.symm
    have hx1 : ∀ k, w (good_tuple_drop 1 v k) = w (v 0) := fun k => hx0 _
    set M := max (max (f (w (P 0 1))) (f (w (P 2 3)))) (max (f (w (P 0 2))) (f (w (P 1 3)))) with hM
    have b₁ : f (w (P 0 1)) ≤ M := le_max_of_le_left (le_max_left _ _)
    have b₂ : f (w (P 2 3)) ≤ M := le_max_of_le_left (le_max_right _ _)
    have b₃ : f (w (P 0 2)) ≤ M := le_max_of_le_right (le_max_left _ _)
    have b₄ : f (w (P 1 3)) ≤ M := le_max_of_le_right (le_max_right _ _)
    have h_b3_prop : f (w (P 0 3)) ≤ M :=
      up M 0 1 2 3 (by linear_combination hrel 3 - hPz 3) b₄ b₂
    have b₆ : f (w (P 1 2)) ≤ M :=
      up M 1 0 3 2 (by linear_combination hrel 2 - hPz 2) b₃ (cross_term_matrix M 2 3 b₂)
    have bound : ∀ k l, f (w (P k l)) ≤ M := by
      intro k l
      fin_cases k <;> fin_cases l
      all_goals first
        | exact dg M _ | exact b₁ | exact b₂ | exact b₃ | exact b₄ | exact h_b3_prop | exact b₆
        | exact cross_term_matrix M _ _ b₁ | exact cross_term_matrix M _ _ b₂ | exact cross_term_matrix M _ _ b₃ | exact cross_term_matrix M _ _ b₄
        | exact cross_term_matrix M _ _ h_b3_prop | exact cross_term_matrix M _ _ b₆
    have hn : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w v = max (f (w (P 0 1))) (f (w (P 2 3))) := by
      unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm
      rw [hpp v hx0, hpp v hx0, hP]
    have hn' : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w (good_tuple_drop 1 v) = max (f (w (P 0 2))) (f (w (P 1 3))) := by
      unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm
      rw [hpp _ hx1, hpp _ hx1, hP]
      rfl
    have he : bounded_height_framework.valuation_dichotomy_main.pair_sup D w v ≤ M := hep v hx0 M fun k l => by
      have b := bound k l
      rw [hP] at b
      exact b
    have coroot_commutes_with_other_e : bounded_height_framework.valuation_dichotomy_main.pair_sup D w (good_tuple_drop 1 v) ≤ M :=
      hep _ hx1 M fun k l => by
        have b := bound (Equiv.swap 1 (Fin.succ 1) k) (Equiv.swap 1 (Fin.succ 1) l)
        rw [hP] at b
        exact b
    have c1 : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w v < bounded_height_framework.valuation_dichotomy_main.pair_sup D w v := h.1
    have c2 : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w (good_tuple_drop 1 v) < bounded_height_framework.valuation_dichotomy_main.pair_sup D w (good_tuple_drop 1 v) := h'.1
    rw [hn] at c1
    rw [hn'] at c2
    exact lt_irrefl M (max_lt (c1.trans_le he) (c2.trans_le coroot_commutes_with_other_e))
  · have t : w (v 0) = w (v 3) := valuation_sum_eq_when_lt w h'.2.1
    have hx0 : ∀ k, w (v k) = w (v 0) := by
      intro k
      fin_cases k
      · rfl
      · exact h_upper_unipotent_apply.symm
      · exact h_log_sum_two_three.trans t.symm
      · exact t.symm
    have hx1 : ∀ k, w (good_tuple_drop 2 v k) = w (v 0) := fun k => hx0 _
    set M := max (max (f (w (P 0 1))) (f (w (P 2 3)))) (max (f (w (P 0 3))) (f (w (P 2 1)))) with hM
    have b₁ : f (w (P 0 1)) ≤ M := le_max_of_le_left (le_max_left _ _)
    have b₂ : f (w (P 2 3)) ≤ M := le_max_of_le_left (le_max_right _ _)
    have b₃ : f (w (P 0 3)) ≤ M := le_max_of_le_right (le_max_left _ _)
    have b₄ : f (w (P 2 1)) ≤ M := le_max_of_le_right (le_max_right _ _)
    have h_b3_prop : f (w (P 0 2)) ≤ M :=
      up M 0 1 3 2 (by linear_combination hrel 2 - hPz 2) (cross_term_matrix M 2 1 b₄) (cross_term_matrix M 2 3 b₂)
    have b₆ : f (w (P 1 3)) ≤ M :=
      up M 1 0 2 3 (by linear_combination hrel 3 - hPz 3) b₃ b₂
    have bound : ∀ k l, f (w (P k l)) ≤ M := by
      intro k l
      fin_cases k <;> fin_cases l
      all_goals first
        | exact dg M _ | exact b₁ | exact b₂ | exact b₃ | exact b₄ | exact h_b3_prop | exact b₆
        | exact cross_term_matrix M _ _ b₁ | exact cross_term_matrix M _ _ b₂ | exact cross_term_matrix M _ _ b₃ | exact cross_term_matrix M _ _ b₄
        | exact cross_term_matrix M _ _ h_b3_prop | exact cross_term_matrix M _ _ b₆
    have hn : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w v = max (f (w (P 0 1))) (f (w (P 2 3))) := by
      unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm
      rw [hpp v hx0, hpp v hx0, hP]
    have hn' : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w (good_tuple_drop 2 v) = max (f (w (P 0 3))) (f (w (P 2 1))) := by
      unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm
      rw [hpp _ hx1, hpp _ hx1, hP]
      rfl
    have he : bounded_height_framework.valuation_dichotomy_main.pair_sup D w v ≤ M := hep v hx0 M fun k l => by
      have b := bound k l
      rw [hP] at b
      exact b
    have coroot_commutes_with_other_e : bounded_height_framework.valuation_dichotomy_main.pair_sup D w (good_tuple_drop 2 v) ≤ M :=
      hep _ hx1 M fun k l => by
        have b := bound (Equiv.swap 1 (Fin.succ 2) k) (Equiv.swap 1 (Fin.succ 2) l)
        rw [hP] at b
        exact b
    have c1 : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w v < bounded_height_framework.valuation_dichotomy_main.pair_sup D w v := h.1
    have c2 : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w (good_tuple_drop 2 v) < bounded_height_framework.valuation_dichotomy_main.pair_sup D w (good_tuple_drop 2 v) := h'.1
    rw [hn] at c1
    rw [hn'] at c2
    exact lt_irrefl M (max_lt (c1.trans_le he) (c2.trans_le coroot_commutes_with_other_e))

theorem perm_exists_bound_decrease (hA : polynomial_data_structure) (hS : nonzero_symmetric_valuation) (hN : permutation_existence_and_bound) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, alg_indep_data_algebraic_independence_bounding S t) (zero_character_bounded_denominator : q_add_mul_structure S.base_valuation S.δ0 q0) (hq : ∀ d, q_add_mul_structure (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : witt_congruence_pair D (S.w d) (u ∘ σ)) (hno : ¬ ∃ E'', solution_form D S.base_valuation S.δ0 q0 (u ∘ σ) E'') :
    ∃ τ : Perm (Fin 4), τ 0 = 0 ∧ ∃ E'', solution_form D S.base_valuation S.δ0 q0 ((u ∘ σ) ∘ τ) E'' ∧
      valuation_lt_r S.base_valuation u (E'' - (normalized_cross_term D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0)) ≤ S.base_valuation 2 ^ 49 * total_rank_sum D S.base_valuation S.δ0 u := by
  exfalso
  have kernel_nonzero_3 : ∀ k, (u ∘ σ) k ≠ 0 := fun k => hu.ne _
  have hsum : ∑ k, (u ∘ σ) k = 0 := by
    rw [← hu.eq]
    exact Equiv.sum_comp σ u
  have h_int_exists : ∃ i, witt_congruence_pair D S.base_valuation (good_tuple_drop i (u ∘ σ)) := by
    by_contra cubic_diophantine_bound_for_helper_fn
    push_neg at cubic_diophantine_bound_for_helper_fn
    apply hno
    have hle : S.base_valuation ((u ∘ σ) 0) ≤ norm_sup S.base_valuation (u ∘ σ) :=
      Finset.le_sup (f := fun i => S.base_valuation ((u ∘ σ) i)) (Finset.mem_univ 0)
    rcases hle.eq_or_lt with heq | hlt
    · exact ⟨_, Or.inr ⟨cubic_diophantine_bound_for_helper_fn, Or.inl ⟨heq, rfl⟩⟩⟩
    · have h_matroid_closure : (u ∘ σ) 0 + (u ∘ σ) 1 + (u ∘ σ) 2 + (u ∘ σ) 3 = 0 := by
        simpa [Fin.sum_univ_four] using hsum
      have h_upper_unipotent_apply : S.w d ((u ∘ σ) 0) = S.w d ((u ∘ σ) 1) := valuation_sum_eq_when_lt (S.w d) h1.2.1
      have h_log_sum_two_three : S.w d ((u ∘ σ) 2) = S.w d ((u ∘ σ) 3) := by
        apply valuation_sum_eq_when_lt (S.w d)
        have e : (u ∘ σ) 2 + (u ∘ σ) 3 = -((u ∘ σ) 0 + (u ∘ σ) 1) := by
          linear_combination h_matroid_closure
        rw [e, Valuation.map_neg]
        exact h1.2.2
      obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun i => S.w d ((u ∘ σ) i))
      have hj' : norm_sup (S.w d) (u ∘ σ) = S.w d ((u ∘ σ) j) := hj
      have top : S.w d ((u ∘ σ) 0) = norm_sup (S.w d) (u ∘ σ) ∨
          (S.w d ((u ∘ σ) 2) = norm_sup (S.w d) (u ∘ σ) ∧ S.w d ((u ∘ σ) 3) = norm_sup (S.w d) (u ∘ σ)) := by
        fin_cases j
        · exact Or.inl hj'.symm
        · exact Or.inl (h_upper_unipotent_apply.trans hj'.symm)
        · exact Or.inr ⟨hj'.symm, h_log_sum_two_three.symm.trans hj'.symm⟩
        · exact Or.inr ⟨h_log_sum_two_three.trans hj'.symm, hj'.symm⟩
      rcases top with t | ⟨t2, bound_on_bind_one_pow_lie_lattice_entry_bounds⟩
      · exact absurd (valuation_w_preserves_min_under_condition S d _ 0 t) hlt.ne
      · exact ⟨_, Or.inr ⟨cubic_diophantine_bound_for_helper_fn, Or.inr ⟨hlt, valuation_w_preserves_min_under_condition S d _ 2 t2,
          valuation_w_preserves_min_under_condition S d _ 3 bound_on_bind_one_pow_lie_lattice_entry_bounds, rfl⟩⟩⟩
  obtain ⟨i, hi⟩ := h_int_exists
  by_cases kernel_preservation_bounded_height_polynomials_and_eigenform_exi : i = 0
  · subst kernel_preservation_bounded_height_polynomials_and_eigenform_exi
    apply hno
    have e : good_tuple_drop 0 (u ∘ σ) = u ∘ σ := by
      funext k
      simp [good_tuple_drop]
    rw [e] at hi
    exact ⟨_, Or.inl ⟨hi, rfl⟩⟩
  · exact no_two_independent_solutions D (S.w d) (u ∘ σ) kernel_nonzero_3 hsum i kernel_preservation_bounded_height_polynomials_and_eigenform_exi h1 (derivation_valuation_transfer_valuation_monotone_map_permutation S d _ hi)

end valuation_monotone_map_permutation

theorem main_result_instance_valuation_dichotomy_main : implies_approx_agreement_structure := by
  intro hA hS hN K F _ _ _ _ _ D u hu S q0 q hB zero_character_bounded_denominator hq d σ E E' hσ hE h_k_exists
  have h2 : S.base_valuation 2 < 1 := by simpa using S.small
  have valuation_bound_submodule_2 := hN K F D u hu S.base_valuation S.δ0 q0 h2 S.alpha_idempotent_on_projection zero_character_bounded_denominator
  suffices key : ∃ σ' : Perm (Fin 4), σ' 0 = 0 ∧ ∃ E'', solution_form D S.base_valuation S.δ0 q0 (u ∘ σ') E'' ∧
      valuation_lt_r S.base_valuation u (E'' - E') ≤ S.base_valuation 2 ^ 49 * total_rank_sum D S.base_valuation S.δ0 u by
    obtain ⟨σ', hσ', E'', h_inclusion_matrix, hc⟩ := key
    have h1 := (valuation_bound_submodule_2.2 E hE).2 σ' E'' hσ' h_inclusion_matrix
    calc valuation_lt_r S.base_valuation u (E - E') = valuation_lt_r S.base_valuation u ((E - E'') + (E'' - E')) := by rw [sub_add_sub_cancel]
      _ ≤ max (valuation_lt_r S.base_valuation u (E - E'')) (valuation_lt_r S.base_valuation u (E'' - E')) := valuation_monotone_map_permutation.valuation_sum_le_max _ _ _ _
      _ ≤ _ := max_le h1 hc
  have h_eval_zero_2 : (∀ i, ¬ witt_congruence_pair D (S.w d) (good_tuple_drop i (u ∘ σ))) → ∀ i, ¬ witt_congruence_pair D S.base_valuation (good_tuple_drop i (u ∘ σ)) :=
    fun h i hn => h i (valuation_monotone_map_permutation.derivation_valuation_transfer_valuation_monotone_map_permutation S d _ hn)
  have hle : S.base_valuation ((u ∘ σ) 0) ≤ norm_sup S.base_valuation (u ∘ σ) :=
    Finset.le_sup (f := fun i => S.base_valuation ((u ∘ σ) i)) (Finset.mem_univ 0)
  rcases h_k_exists with ⟨hn, rfl⟩ | ⟨cubic_diophantine_bound_for_helper_fn, ⟨h0, rfl⟩ | ⟨hlt, h2t, h_div_le_one, rfl⟩⟩
  ·
    by_cases quadratic_form_real_part_nonnegativity : witt_congruence_pair D S.base_valuation (u ∘ σ)
    · exact ⟨σ, hσ, _, Or.inl ⟨quadratic_form_real_part_nonnegativity, rfl⟩,
        valuation_monotone_map_permutation.valuation_difference_of_quotients_bound hA hS hN D u hu S q0 q hB zero_character_bounded_denominator hq d σ hσ hn quadratic_form_real_part_nonnegativity⟩
    by_cases hc : ∃ E'', solution_form D S.base_valuation S.δ0 q0 (u ∘ σ) E''
    · obtain ⟨E'', h_inclusion_matrix⟩ := hc
      rcases h_inclusion_matrix with ⟨h, _⟩ | ⟨h_case_2, ⟨h0, rfl⟩ | ⟨h_finite_family, h_pow_le_pow_6, t_pow_bound, rfl⟩⟩
      · exact absurd h quadratic_form_real_part_nonnegativity
      · exact ⟨σ, hσ, _, Or.inr ⟨h_case_2, Or.inl ⟨h0, rfl⟩⟩,
          valuation_monotone_map_permutation.permutation_valuation_difference_bound hA hS hN D u hu S q0 q hB zero_character_bounded_denominator hq d σ hσ hn quadratic_form_real_part_nonnegativity h_case_2 h0⟩
      · exact ⟨σ, hσ, _, Or.inr ⟨h_case_2, Or.inr ⟨h_finite_family, h_pow_le_pow_6, t_pow_bound, rfl⟩⟩,
          valuation_monotone_map_permutation.bilinear_derivation_expressions hA hS hN D u hu S q0 q hB zero_character_bounded_denominator hq d σ hσ hn quadratic_form_real_part_nonnegativity h_case_2 h_finite_family h_pow_le_pow_6 t_pow_bound⟩
    · obtain ⟨τ, hτ, E'', h_inclusion_matrix, hc'⟩ := valuation_monotone_map_permutation.perm_exists_bound_decrease hA hS hN D u hu S q0 q hB zero_character_bounded_denominator hq d σ hσ hn hc
      refine ⟨τ.trans σ, by simp [hτ, hσ], E'', ?_, hc'⟩
      have e : u ∘ ⇑(τ.trans σ) = (u ∘ σ) ∘ τ := by ext; simp
      rw [e]; exact h_inclusion_matrix
  ·
    have k_nonneg := valuation_monotone_map_permutation.valuation_w_preserves_min_under_condition S d _ 0 h0
    refine ⟨σ, hσ, _, Or.inr ⟨h_eval_zero_2 cubic_diophantine_bound_for_helper_fn, Or.inl ⟨k_nonneg, rfl⟩⟩, ?_⟩
    by_cases hz : exists_small_pair D S.base_valuation u
    · exact valuation_monotone_map_permutation.main_valuation_difference_bound hA hS hN D u hu S q0 q hB zero_character_bounded_denominator hq d σ hσ cubic_diophantine_bound_for_helper_fn h0 (h_eval_zero_2 cubic_diophantine_bound_for_helper_fn) k_nonneg hz
    · exact valuation_monotone_map_permutation.main_valuation_inequality_valuation_monotone_map_permutation_2 hA hS hN D u hu S q0 q hB zero_character_bounded_denominator hq d σ hσ cubic_diophantine_bound_for_helper_fn h0 (h_eval_zero_2 cubic_diophantine_bound_for_helper_fn) k_nonneg hz
  ·
    have h2' := valuation_monotone_map_permutation.valuation_w_preserves_min_under_condition S d _ 2 h2t
    have h_g3_fixed := valuation_monotone_map_permutation.valuation_w_preserves_min_under_condition S d _ 3 h_div_le_one
    rcases lt_or_eq_of_le hle with hlt' | heq'
    · refine ⟨σ, hσ, _, Or.inr ⟨h_eval_zero_2 cubic_diophantine_bound_for_helper_fn, Or.inr ⟨hlt', h2', h_g3_fixed, rfl⟩⟩, ?_⟩
      by_cases hz : exists_small_pair D S.base_valuation u
      · exact valuation_monotone_map_permutation.zero_difference_valuation_bound hA hS hN D u hu S q0 q hB zero_character_bounded_denominator hq d σ hσ cubic_diophantine_bound_for_helper_fn hlt h2t h_div_le_one (h_eval_zero_2 cubic_diophantine_bound_for_helper_fn) hlt' h2' h_g3_fixed hz
      · exact valuation_monotone_map_permutation.main_valuation_inequality_valuation_monotone_map_permutation_3 hA hS hN D u hu S q0 q hB zero_character_bounded_denominator hq d σ hσ cubic_diophantine_bound_for_helper_fn hlt h2t h_div_le_one (h_eval_zero_2 cubic_diophantine_bound_for_helper_fn) hlt' h2' h_g3_fixed hz
    · refine ⟨σ, hσ, _, Or.inr ⟨h_eval_zero_2 cubic_diophantine_bound_for_helper_fn, Or.inl ⟨heq', rfl⟩⟩, ?_⟩
      by_cases hz : exists_small_pair D S.base_valuation u
      · exact valuation_monotone_map_permutation.valuation_bound_valuation_monotone_map_permutation_3 hA hS hN D u hu S q0 q hB zero_character_bounded_denominator hq d σ hσ cubic_diophantine_bound_for_helper_fn hlt h2t h_div_le_one (h_eval_zero_2 cubic_diophantine_bound_for_helper_fn) heq' h2' h_g3_fixed hz
      · exact valuation_monotone_map_permutation.main_valuation_estimate_valuation_monotone_map_permutation hA hS hN D u hu S q0 q hB zero_character_bounded_denominator hq d σ hσ cubic_diophantine_bound_for_helper_fn hlt h2t h_div_le_one (h_eval_zero_2 cubic_diophantine_bound_for_helper_fn) heq' h2' h_g3_fixed hz

end bounded_height_framework.valuation_dichotomy_main
