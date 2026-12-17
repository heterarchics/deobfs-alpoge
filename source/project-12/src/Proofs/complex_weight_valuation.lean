import Proofs.flat_lower_bound_main
set_option maxHeartbeats 1000000

noncomputable section

namespace bounded_height_framework.valuation_family_main_theorem

open bounded_height_framework.valuation_derivation_framework
open Classical bounded_height_framework.derivation_valuation_complex

namespace gamma_injectivity_weight_vanishing

theorem gamma_injective_from_two_maps {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : log_cubed_bound γ = log_cubed_bound γ')
    (ho : valuation_int_part γ = valuation_int_part γ') : γ = γ' := by
  rw [← WithZero.coe_unzero h, ← WithZero.coe_unzero h']
  congr 1
  unfold log_cubed_bound at hl
  unfold valuation_int_part at ho
  simp only [h, h', ↓reduceDIte] at hl ho
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl (neg_inj.mp ho)

theorem derivation_weight_eq {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) : S.w d 2 = S.base_valuation 2 := by
  by_cases h2 : (2 : F) = 0
  · rw [h2, map_zero, map_zero]
  · apply gamma_injective_from_two_maps ((Valuation.ne_zero_iff _).mpr h2) ((Valuation.ne_zero_iff _).mpr h2)
    · exact S.size d 2
    · rw [S.valuation_int_zero]
      have h := S.const d 2
      rwa [map_ofNat] at h

theorem weight_vanishes_at_order_two {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) : valuation_int_part (S.w d 2) = 0 := by
  rw [derivation_weight_eq, S.valuation_int_zero]

theorem two_in_signed_eighth_power_image {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (δ : F → F) (a : Fin 4 → F) (ζ : F) : (2 : F) ∈ closure_set D δ a ζ := by
  have h0 : 0 < (test_list D δ a ζ).length := by simp [test_list]
  refine ⟨fun i => if i = ⟨0, h0⟩ then 1 else 0, ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs <;> simp
  · rw [Fintype.prod_eq_single ⟨0, h0⟩ (fun i hi => by simp [hi])]
    simp [test_list]

theorem weight_constant_across_edges {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (a : Fin 4 → F) (ζ : F) (B : Set F) (C : Complex 2 K F D B fun δ => closure_set D δ a ζ)
    {e e' : Σ x, (C.S x).Dir} (he : C.Edge e e') : (C.S e'.1).base_valuation 2 = (C.S e.1).base_valuation 2 := by
  obtain ⟨-, len, -, hg⟩ := C.edge e e' he
  obtain ⟨-, hlg, -⟩ := hg 2 (two_in_signed_eighth_power_image _ a ζ)
  rw [← derivation_weight_eq (C.S e'.1) e'.2, ← derivation_weight_eq (C.S e.1) e.2]
  by_cases h2 : (2 : F) = 0
  · rw [h2, map_zero, map_zero]
  · apply gamma_injective_from_two_maps ((Valuation.ne_zero_iff _).mpr h2) ((Valuation.ne_zero_iff _).mpr h2)
    · rw [hlg, weight_vanishes_at_order_two, Int.cast_zero, mul_zero, sub_zero]
    · rw [weight_vanishes_at_order_two, weight_vanishes_at_order_two]

theorem weight_constant_across_complex {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (a : Fin 4 → F) (ζ : F) (B : Set F) (C : Complex 2 K F D B fun δ => closure_set D δ a ζ) (x : C.V) :
    (C.S x).base_valuation 2 = (C.S C.root).base_valuation 2 := by
  induction C.conn x with
  | refl => rfl
  | tail _ hyz ih =>
    obtain ⟨d, d', he⟩ := hyz
    rw [← ih]
    exact weight_constant_across_edges a ζ B C he

theorem of_multiplicative_gamma (m : Multiplicative (ℝ ×ₗ ℤ)) :
    valuation_int_part (m : Γ) = -(ofLex (Multiplicative.toAdd m)).2 := by
  simp [valuation_int_part]

theorem mul_vanishing (x y : Γ) (hx : valuation_int_part x = 0) (hy : valuation_int_part y = 0) : valuation_int_part (x * y) = 0 := by
  induction x using WithZero.recZeroCoe with
  | zero => simp [valuation_int_part]
  | coe m =>
    induction y using WithZero.recZeroCoe with
    | zero => simp [valuation_int_part]
    | coe n =>
      rw [← WithZero.coe_mul, of_multiplicative_gamma]
      rw [of_multiplicative_gamma] at hx hy
      simp only [toAdd_mul, ofLex_add, Prod.snd_add]
      omega

theorem inv_vanishing (x : Γ) (hx : valuation_int_part x = 0) : valuation_int_part x⁻¹ = 0 := by
  induction x using WithZero.recZeroCoe with
  | zero => simp [valuation_int_part]
  | coe m =>
    rw [← WithZero.coe_inv, of_multiplicative_gamma]
    rw [of_multiplicative_gamma] at hx
    simp only [toAdd_inv, ofLex_neg, Prod.snd_neg]
    omega

theorem vanishing_under_valuation {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ j, valuation_int_part (w (b j)) = 0) : valuation_int_part (term_qmmesj w b) = 0 := by
  unfold term_qmmesj norm_sup
  rw [div_eq_mul_inv]
  apply mul_vanishing
  · rcases max_choice (w (b 0)) (w (b 1)) with h | h <;> rw [h] <;> exact hb _
  · apply inv_vanishing
    obtain ⟨i, -, hi⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (b i)
    rw [hi]
    exact hb i

theorem vanishing_under_valuation_2 {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (a : Fin 4 → F) (z : K) (hz : valuation_int_part (w (algebraMap K F z)) = 0) (ha : ∀ j, valuation_int_part (w (a j)) = 0)
    (q : Fin 3 × Bool) (j : Fin 4) : valuation_int_part (w (permuted_b a (algebraMap K F z) q j)) = 0 := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;> fin_cases j <;>
    simp [permuted_b, conditional_swap, flat_case_split, swap_last_two, map_mul] <;>
    first | exact ha _ | exact mul_vanishing _ _ hz (ha _)

theorem edge_extension_from_nonvanishing (hF : choice_nonneg_valuation) (hE : choice_nonneg_extended) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F) (z : K) (B : Set F)
    (C : Complex 2 K F D B fun δ => closure_set D δ a (algebraMap K F z)) (hz : z ^ 8 = -1) (ha : sub_equiv_inductive D a)
    (hm : max_valuation_uniform K a) (hB : le_base D a ⊆ B) (x : C.V) (q : Fin 3 × Bool) (d : (C.S x).Dir)
    (hd : valuation_int_part (term_qmmesj ((C.S x).w d) (permuted_b a (algebraMap K F z) q)) ≠ 0) :
    ∃ e', C.Edge ⟨x, d⟩ e' := by
  rcases C.kinds x d with h | h | ⟨n, hn, h⟩
  · exact h
  · exfalso
    apply hd
    have h0 := (hF K F D (C.S x) a z 0 hz ha d B hB h).2.2
    apply vanishing_under_valuation
    apply vanishing_under_valuation_2
    · exact (C.S x).const d z
    · intro j
      exact h0 (a j) ⟨j, j, Or.inl rfl⟩
  · exfalso
    apply hd
    exact ((hE K F D (C.S x) a z 0 hz ha hm d n hn h).2.2.2 q).1

theorem valuation_of_root_of_minus_one_gamma_injectivity_weight_vanishing {F : Type} [Field F] (v : Valuation F Γ) (x : F) (hx : x ^ 8 = -1) :
    v x = 1 := by
  have h : v x ^ 8 = 1 := by rw [← map_pow, hx, Valuation.map_neg, map_one]
  exact (pow_eq_one_iff_of_nonneg zero_le (by norm_num)).mp h

theorem max_valuation_perm_invariant_gamma_injectivity_weight_vanishing {F : Type} [Field F] (v : Valuation F Γ) (a b : Fin 4 → F)
    (π : Equiv.Perm (Fin 4)) (hb : ∀ k, v (b k) = v (a (π k))) : norm_sup v b = norm_sup v a := by
  unfold norm_sup
  rw [show (fun i => v (b i)) = (fun i => v (a i)) ∘ π from funext hb]
  conv_rhs => rw [← Finset.map_univ_equiv π, Finset.sup_map]
  rfl

theorem max_valuation_preserved_by_unit_scaling {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (a b : Fin 4 → F) (π : Equiv.Perm (Fin 4)) (u : Fin 4 → K)
    (hu : ∀ k, S.base_valuation (algebraMap K F (u k)) = 1) (hb : ∀ k, b k = algebraMap K F (u k) * a (π k))
    (alg_hom_result : row_op_closed_property S a) : row_op_closed_property S b := by
  have boolean_component_weight : ∀ k, S.base_valuation (b k) = S.base_valuation (a (π k)) := fun k => by rw [hb, map_mul, hu, one_mul]
  have hu0 : ∀ k, algebraMap K F (u k) ≠ 0 := fun k h => by
    have := hu k
    rw [h, map_zero] at this
    exact zero_ne_one this
  obtain ⟨i, j, hi, hj⟩ := alg_hom_result
  refine ⟨π.symm i, π.symm j, ?_, ?_⟩
  · rw [boolean_component_weight, Equiv.apply_symm_apply, hi, max_valuation_perm_invariant_gamma_injectivity_weight_vanishing _ _ _ π boolean_component_weight]
  intro c hc
  apply hj (c * u (π.symm i) / u (π.symm j))
  have key : a j / a i - algebraMap K F (c * u (π.symm i) / u (π.symm j)) =
      algebraMap K F (u (π.symm i) / u (π.symm j)) *
        (b (π.symm j) / b (π.symm i) - algebraMap K F c) := by
    rw [hb (π.symm j), hb (π.symm i), Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      mul_div_mul_comm]
    have h1 := hu0 (π.symm i)
    have h2 := hu0 (π.symm j)
    generalize a j / a i = r
    simp only [map_div₀, map_mul]
    field_simp
  rw [key, Valuation.map_mul, map_div₀, Valuation.map_div, hu, hu, div_one, one_mul]
  exact hc

theorem max_valuation_achieved_at_distinct_indices {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (ha : sub_equiv_inductive D a) (alg_hom_result : row_op_closed_property S a)
    (k l : Fin 4) (exists_compatible_beta : k ≠ l) : max (S.base_valuation (a k)) (S.base_valuation (a l)) = norm_sup S.base_valuation a := by
  set w := S.base_valuation with hw
  have hle : ∀ m, w (a m) ≤ norm_sup w a := fun m =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ m)
  have valuation_bound_submodule_2 : norm_sup w a ≠ 0 := by
    intro h
    have := hle 0
    rw [h, le_zero_iff, Valuation.zero_iff] at this
    exact ha.ne 0 this
  obtain ⟨i, j, hi, hj⟩ := alg_hom_result
  have hai : a i ≠ 0 := fun h => by rw [h, Valuation.map_zero] at hi; exact valuation_bound_submodule_2 hi.symm
  have hwi : 0 < w (a i) := by rw [hi]; exact zero_lt_iff.mpr valuation_bound_submodule_2
  have hj0 : w (a j) = norm_sup w a := by
    by_contra h
    apply hj 0
    rw [map_zero, sub_zero, Valuation.map_div, div_lt_one₀ hwi, hi]
    exact lt_of_le_of_ne (hle j) h
  have hij : i ≠ j := by
    rintro rfl
    apply hj 1
    rw [div_self hai, map_one, sub_self, Valuation.map_zero]
    exact zero_lt_one
  by_contra kernel_nonzero_3
  have hlt : max (w (a k)) (w (a l)) < norm_sup w a := lt_of_le_of_ne (max_le (hle k) (hle l)) kernel_nonzero_3
  have hk : w (a k) < norm_sup w a := lt_of_le_of_lt (le_max_left _ _) hlt
  have hl : w (a l) < norm_sup w a := lt_of_le_of_lt (le_max_right _ _) hlt
  have hki : k ≠ i := fun h => by rw [h, hi] at hk; exact lt_irrefl _ hk
  have hkj : k ≠ j := fun h => by rw [h, hj0] at hk; exact lt_irrefl _ hk
  have hli : l ≠ i := fun h => by rw [h, hi] at hl; exact lt_irrefl _ hl
  have hlj : l ≠ j := fun h => by rw [h, hj0] at hl; exact lt_irrefl _ hl
  have h_prod_bound : ∀ m, m ≠ i → m ≠ j → w (a m) < norm_sup w a := by
    intro m hmi h_m_le_j
    have h4 : ∀ i j k l m : Fin 4, k ≠ l → i ≠ j → k ≠ i → k ≠ j → l ≠ i → l ≠ j → m ≠ i →
        m ≠ j → m = k ∨ m = l := by decide
    have : m = k ∨ m = l := h4 i j k l m exists_compatible_beta hij hki hkj hli hlj hmi h_m_le_j
    rcases this with rfl | rfl
    · exact hk
    · exact hl
  let s : Fin 4 → K := ![1, -1, -1, 1]
  have hss : ∀ m, s m * s m = 1 := by intro m; fin_cases m <;> simp [s]
  have integrality_under_hasse_derivative_property : ∀ m, w (algebraMap K F (s m)) = 1 := by
    intro m; fin_cases m <;> simp [s]
  let f : Fin 4 → F := fun m => algebraMap K F (s m) * (a m / a i) ^ 8
  have hsum : ∑ m, f m = 0 := by
    have h0 : ∑ m, algebraMap K F (s m) * a m ^ 8 = 0 := by
      simp only [Fin.sum_univ_four, s]
      simp
      linear_combination ha.eq
    have : ∑ m, f m = (∑ m, algebraMap K F (s m) * a m ^ 8) / a i ^ 8 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [f]
      rw [div_pow, mul_div_assoc]
    rw [this, h0, zero_div]
  have h_j_bound_2 : w (∑ m ∈ (Finset.univ.erase i).erase j, f m) < 1 := by
    apply Valuation.map_sum_lt _ one_ne_zero
    intro m hm
    have h_m_le_j := Finset.ne_of_mem_erase hm
    have hmi := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)
    simp only [f]
    rw [Valuation.map_mul, integrality_under_hasse_derivative_property, one_mul, Valuation.map_pow, Valuation.map_div]
    apply pow_lt_one₀ zero_le _ (by norm_num)
    rw [div_lt_one₀ hwi, hi]
    exact h_prod_bound m hmi h_m_le_j
  have hsplit : f i + (f j + ∑ m ∈ (Finset.univ.erase i).erase j, f m) = 0 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    exact hsum
  set r := a j / a i with hr
  have hfi : f i = algebraMap K F (s i) := by simp only [f]; rw [div_self hai, one_pow, mul_one]
  have htop : w (r ^ 8 + algebraMap K F (s i * s j)) < 1 := by
    have e : r ^ 8 + algebraMap K F (s i * s j) =
        -(algebraMap K F (s j) * ∑ m ∈ (Finset.univ.erase i).erase j, f m) := by
      have hj2 : algebraMap K F (s j) * algebraMap K F (s j) = 1 := by
        rw [← map_mul, hss, map_one]
      rw [hfi] at hsplit
      simp only [f] at hsplit
      rw [map_mul]
      linear_combination (algebraMap K F (s j)) * hsplit - r ^ 8 * hj2
    rw [e, Valuation.map_neg, Valuation.map_mul, integrality_under_hasse_derivative_property, one_mul]
    exact h_j_bound_2
  let P : Polynomial K := Polynomial.X ^ 8 + Polynomial.C (s i * s j)
  have hP : P.Monic := Polynomial.monic_X_pow_add_C _ (by norm_num)
  have hPs : P = (P.roots.map fun x => Polynomial.X - Polynomial.C x).prod :=
    (IsAlgClosed.splits P).eq_prod_roots_of_monic hP
  have homogeneous_form_eval_diophantine_approximation_main_2 : Polynomial.aeval r P = ((P.roots.map fun x => r - algebraMap K F x)).prod := by
    conv_lhs => rw [hPs]
    rw [map_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun x _ => ?_
    simp
  have h_eventually_in_u : Polynomial.aeval r P = r ^ 8 + algebraMap K F (s i * s j) := by simp [P]
  have independent_on_Z : 1 ≤ w (Polynomial.aeval r P) := by
    rw [homogeneous_form_eval_diophantine_approximation_main_2, map_multiset_prod, Multiset.map_map]
    apply Multiset.one_le_prod_map
    intro x _
    exact not_lt.mp (hj x)
  rw [h_eventually_in_u] at independent_on_Z
  exact absurd htop (not_lt.mpr independent_on_Z)

theorem scaled_tuple_preserves_predicate_and_valuation {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (ha : sub_equiv_inductive D a)
    (q : Fin 3 × Bool) (alg_hom_result : row_op_closed_property S a) :
    row_op_closed_property S (permuted_b a (algebraMap K F z) q) ∧ min_pair_ratio S.base_valuation (permuted_b a (algebraMap K F z) q) = 1 := by
  have hζ : S.base_valuation (algebraMap K F z) = 1 :=
    valuation_of_root_of_minus_one_gamma_injectivity_weight_vanishing _ _ (by rw [← map_pow, hz, map_neg, map_one])
  obtain ⟨π, u, hu, hb⟩ : ∃ (π : Equiv.Perm (Fin 4)) (u : Fin 4 → K),
      (∀ k, S.base_valuation (algebraMap K F (u k)) = 1) ∧
        ∀ k, permuted_b a (algebraMap K F z) q k = algebraMap K F (u k) * a (π k) := by
    obtain ⟨i, s⟩ := q
    fin_cases i <;> cases s
    · exact ⟨1, 1, fun k => by simp, fun k => by simp [permuted_b, conditional_swap, flat_case_split]⟩
    · exact ⟨⟨![2, 3, 0, 1], ![2, 3, 0, 1], (by decide : ∀ x : Fin 4, _),
        (by decide : ∀ x : Fin 4, _)⟩, 1, fun k => by simp,
        fun k => by fin_cases k <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]⟩
    · exact ⟨⟨![0, 2, 1, 3], ![0, 2, 1, 3], (by decide : ∀ x : Fin 4, _),
        (by decide : ∀ x : Fin 4, _)⟩, 1, fun k => by simp,
        fun k => by fin_cases k <;> simp [permuted_b, conditional_swap, flat_case_split]⟩
    · exact ⟨⟨![1, 3, 0, 2], ![2, 0, 3, 1], (by decide : ∀ x : Fin 4, _),
        (by decide : ∀ x : Fin 4, _)⟩, 1, fun k => by simp,
        fun k => by fin_cases k <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]⟩
    · exact ⟨⟨![0, 3, 2, 1], ![0, 3, 2, 1], (by decide : ∀ x : Fin 4, _),
        (by decide : ∀ x : Fin 4, _)⟩, ![1, z, 1, z], fun k => by fin_cases k <;> simp [hζ],
        fun k => by fin_cases k <;> simp [permuted_b, conditional_swap, flat_case_split]⟩
    · exact ⟨⟨![2, 1, 0, 3], ![2, 1, 0, 3], (by decide : ∀ x : Fin 4, _),
        (by decide : ∀ x : Fin 4, _)⟩, ![1, z, 1, z], fun k => by fin_cases k <;> simp [hζ],
        fun k => by fin_cases k <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]⟩
  refine ⟨max_valuation_preserved_by_unit_scaling S a _ π u hu hb alg_hom_result, ?_⟩
  have boolean_component_weight : ∀ k, S.base_valuation (permuted_b a (algebraMap K F z) q k) = S.base_valuation (a (π k)) := fun k => by
    rw [hb, map_mul, hu, one_mul]
  have hN : norm_sup S.base_valuation a ≠ 0 := by
    intro h
    have := Finset.le_sup (f := fun i => S.base_valuation (a i)) (Finset.mem_univ 0)
    change S.base_valuation (a 0) ≤ norm_sup S.base_valuation a at this
    rw [h, le_zero_iff, Valuation.zero_iff] at this
    exact ha.ne 0 this
  unfold min_pair_ratio
  simp only [boolean_component_weight]
  rw [max_valuation_perm_invariant_gamma_injectivity_weight_vanishing _ _ _ π boolean_component_weight,
    max_valuation_achieved_at_distinct_indices S a ha alg_hom_result _ _ (π.injective.ne (by decide)),
    max_valuation_achieved_at_distinct_indices S a ha alg_hom_result _ _ (π.injective.ne (by decide)), min_self, div_self hN]

theorem max_valuation_fin4_explicit {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) :
    norm_sup w a = max (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ _)

theorem equal_valuation_from_small_difference {F : Type} [Field F] (w : Valuation F Γ) (g h : F) (M : Γ)
    (hM : max (w g) (w h) = M) (hlt : w (g ^ 8 - h ^ 8) < M ^ 8) : w g = w h := by
  by_contra kernel_nonzero_3
  rcases lt_or_gt_of_ne kernel_nonzero_3 with h1 | h1
  · have z_sub_x_ne_zero : w (g ^ 8) < w (h ^ 8) := by
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ h1 zero_le (by norm_num)
    rw [w.map_sub_eq_of_lt_right z_sub_x_ne_zero, map_pow, ← hM, max_eq_right h1.le] at hlt
    exact lt_irrefl _ hlt
  · have z_sub_x_ne_zero : w (h ^ 8) < w (g ^ 8) := by
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ h1 zero_le (by norm_num)
    rw [w.map_sub_eq_of_lt_left z_sub_x_ne_zero, map_pow, ← hM, max_eq_left h1.le] at hlt
    exact lt_irrefl _ hlt

theorem valuation_pattern_under_flatness {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (b : Fin 4 → F) (X L : Γ) (hb : sub_equiv_inductive D b) (hF : Flat S b X) (hS : valuation_level_and_approximation S b L)
    (hem : term_qmmesj S.base_valuation b < 1) (hN : ¬ witt_congruence_pair S.base_valuation b) (hX : X = S.base_valuation 2 * term_qmmesj S.base_valuation b ^ 4 * L ^ 2) :
    S.base_valuation (b 0) = S.base_valuation (b 1) ∧ S.base_valuation (b 2) = norm_sup S.base_valuation b ∧ S.base_valuation (b 3) = norm_sup S.base_valuation b ∧
      S.base_valuation (pairwise_wronskian D b 0 1) ≤ S.base_valuation 4 * term_qmmesj S.base_valuation b ^ 2 * pair_sup D S.base_valuation b * norm_sup S.base_valuation b ^ 2 := by
  have hA := max_valuation_fin4_explicit S.base_valuation b
  have kernel_nonzero_3 : ∀ i, S.base_valuation (b i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (hb.ne i)
  have h_poly_coeff_nonneg : 0 < norm_sup S.base_valuation b :=
    lt_of_lt_of_le (zero_lt_iff.2 (kernel_nonzero_3 0)) (by rw [hA]; exact le_max_of_le_left (le_max_left _ _))
  have omega1_relation : 0 < max (S.base_valuation (b 0)) (S.base_valuation (b 1)) :=
    lt_of_lt_of_le (zero_lt_iff.2 (kernel_nonzero_3 0)) (le_max_left _ _)
  have h_delta_def : term_qmmesj S.base_valuation b = max (S.base_valuation (b 0)) (S.base_valuation (b 1)) / norm_sup S.base_valuation b := rfl
  have h_in_z_a : max (S.base_valuation (b 0)) (S.base_valuation (b 1)) < norm_sup S.base_valuation b := by
    have h := hem
    rwa [h_delta_def, div_lt_iff₀ h_poly_coeff_nonneg, one_mul] at h
  have pow_two_le_three : max (S.base_valuation (b 2)) (S.base_valuation (b 3)) = norm_sup S.base_valuation b := by
    rcases le_max_iff.1 (le_of_eq hA) with h | h
    · exact absurd h (not_le.2 h_in_z_a)
    · exact le_antisymm (by rw [hA]; exact le_max_right _ _) h
  have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio S.base_valuation b = term_qmmesj S.base_valuation b := by
    unfold min_pair_ratio
    rw [pow_two_le_three, min_eq_left h_in_z_a.le, h_delta_def]
  have he0 : term_qmmesj S.base_valuation b ≠ 0 := div_ne_zero omega1_relation.ne' h_poly_coeff_nonneg.ne'
  have lin_comb_nonzero_2 : S.base_valuation (pairwise_wronskian D b 0 1) ≠ 0 := (Valuation.ne_zero_iff _).2 (hb.coprime_quadruple_derivative_nonzero 0 1 (by decide))
  have h_pow_pos_2 : pair_sup D S.base_valuation b ≠ 0 := by
    unfold pair_sup
    refine div_ne_zero (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 lin_comb_nonzero_2) ?_)) (pow_ne_zero _ h_poly_coeff_nonneg.ne')
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.base_valuation (pairwise_wronskian D b q.1 q.2))
      (Finset.mem_univ (0, 1))
  have hp : pair_sup D S.base_valuation b = L * term_qmmesj S.base_valuation b := by
    have h := hS.1
    unfold transition_coefficient_ratio at h
    rw [eval2_homogeneous_scaling_compatible_embedding_lifting] at h
    exact (div_eq_iff he0).1 h
  have hXe : X = S.base_valuation 2 * (term_qmmesj S.base_valuation b * pair_sup D S.base_valuation b) ^ 2 := by
    rw [hX, hp]
    simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]
  have h4 : S.base_valuation 4 = S.base_valuation 2 * S.base_valuation 2 := by
    rw [← map_mul]
    norm_num
  have exists_lift_with_decomposition : S.base_valuation 2 < 1 := by simpa using S.small
  obtain ⟨-, -, ⟨⟨s, h_bound_32, hz2, h_kappa_in_set⟩, -⟩, -⟩ := hF
  cases s with
  | true =>
    exfalso
    have hac : swap_last_two (swap_last_two b) = b := by
      funext i
      fin_cases i <;> rfl
    have h_kronecker_delta_eq_one_2 : term_qmmesj S.base_valuation (swap_last_two b) = 1 := by
      unfold term_qmmesj
      have norm_sup_eq_2 : norm_sup S.base_valuation (swap_last_two b) = norm_sup S.base_valuation b := by
        rw [max_valuation_fin4_explicit, hA]
        simp [swap_last_two, max_comm]
      rw [norm_sup_eq_2]
      simp only [swap_last_two]
      simp [pow_two_le_three, h_poly_coeff_nonneg.ne']
    unfold conditional_swap def_valuation_family_main_theorem_9 at h_bound_32
    simp only [ite_true, h_kronecker_delta_eq_one_2, lt_irrefl, ite_false] at h_bound_32
    rw [hac] at h_bound_32
    exact absurd h_bound_32.1 (ne_of_lt hem)
  | false =>
    have quadratic_form_bound_by_rank : conditional_swap false b = b := rfl
    rw [quadratic_form_bound_by_rank] at h_bound_32 hz2 h_kappa_in_set
    have hbe : S.base_valuation (diff_eighth_powers b) ≤ max (S.base_valuation (b 0)) (S.base_valuation (b 1)) ^ 8 := by
      unfold diff_eighth_powers
      refine Valuation.map_sub_le _ ?_ ?_ <;> rw [map_pow] <;>
        exact pow_le_pow_left₀ zero_le (by simp) 8
    have hQ : 0 < pair_sup D S.base_valuation b ^ 4 * term_qmmesj S.base_valuation b ^ 4 :=
      zero_lt_iff.2 (mul_ne_zero (pow_ne_zero _ h_pow_pos_2) (pow_ne_zero _ he0))
    have hnb : term_ajacic S.base_valuation b ≠ term_qmmesj S.base_valuation b ^ 8 := by
      intro h
      have hmax : max (term_ajacic S.base_valuation b) (S.base_valuation 4 * term_qmmesj S.base_valuation b ^ 8) = term_qmmesj S.base_valuation b ^ 8 := by
        rw [h]
        refine max_eq_left (mul_le_of_le_one_left zero_le ?_)
        rw [h4]
        exact mul_le_one' exists_lift_with_decomposition.le exists_lift_with_decomposition.le
      have hpos : term_hjnnub D S.base_valuation b = pair_sup D S.base_valuation b ^ 4 * term_qmmesj S.base_valuation b ^ 4 := by
        unfold term_hjnnub
        rw [hmax, h, div_eq_iff (mul_ne_zero (pow_ne_zero _ he0) (pow_ne_zero _ he0))]
        simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]
      have hle : term_hjnnub D S.base_valuation b ≤ X ^ 2 := by
        rw [← hz2]
        unfold def_valuation_family_main_theorem_10
        exact le_max_of_le_left (le_max_right _ _)
      have hX2 : X ^ 2 = S.base_valuation 2 * (S.base_valuation 2 * (pair_sup D S.base_valuation b ^ 4 * term_qmmesj S.base_valuation b ^ 4)) := by
        rw [hXe]
        simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]
      rw [hpos, hX2] at hle
      have h1 := mul_lt_of_lt_one_left hQ exists_lift_with_decomposition
      have h2 := mul_le_of_le_one_left (zero_le (a := S.base_valuation 2 * (pair_sup D S.base_valuation b ^ 4 * term_qmmesj S.base_valuation b ^ 4)))
        exists_lift_with_decomposition.le
      exact absurd (hle.trans h2) (not_le.2 h1)
    have hlt : S.base_valuation (diff_eighth_powers b) < max (S.base_valuation (b 0)) (S.base_valuation (b 1)) ^ 8 := by
      refine lt_of_le_of_ne hbe fun h => hnb ?_
      unfold term_ajacic
      rw [h, h_delta_def, div_pow]
    have height_zero_one_bound : S.base_valuation (b 0) = S.base_valuation (b 1) := equal_valuation_from_small_difference S.base_valuation (b 0) (b 1) _ rfl hlt
    have h_pow_identity : diff_eighth_powers b = b 2 ^ 8 - b 3 ^ 8 := by
      unfold diff_eighth_powers
      linear_combination hb.eq
    have kronecker_delta_bound_4 : S.base_valuation (b 2 ^ 8 - b 3 ^ 8) < norm_sup S.base_valuation b ^ 8 := by
      rw [← h_pow_identity]
      exact hlt.trans (pow_lt_pow_left₀ h_in_z_a zero_le (by norm_num))
    have h23 : S.base_valuation (b 2) = S.base_valuation (b 3) := equal_valuation_from_small_difference S.base_valuation (b 2) (b 3) _ pow_two_le_three kronecker_delta_bound_4
    have h2 : S.base_valuation (b 2) = norm_sup S.base_valuation b := by rw [← pow_two_le_three, ← h23, max_self]
    refine ⟨height_zero_one_bound, h2, h23 ▸ h2, ?_⟩
    have h_kronecker_bound_4 : cross_pair_norm D S.base_valuation b * pair_sup D S.base_valuation b ≤ S.base_valuation 2 * X := by
      unfold conditional_bound_or_sup at h_kappa_in_set
      split_ifs at h_kappa_in_set with hc
      · exact h_kappa_in_set
      · exact absurd (by rw [hz2, hXe]) hc
    have hnn : cross_pair_norm D S.base_valuation b ≤ S.base_valuation 4 * term_qmmesj S.base_valuation b ^ 2 * pair_sup D S.base_valuation b := by
      refine le_of_mul_le_mul_right (h_kronecker_bound_4.trans (le_of_eq ?_)) (zero_lt_iff.2 h_pow_pos_2)
      rw [hXe, h4]
      simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]
    have hA2 : 0 < norm_sup S.base_valuation b ^ 2 := pow_pos h_poly_coeff_nonneg 2
    have intertwining_structured_decomposition_partition_3 : S.base_valuation (pairwise_wronskian D b 0 1) ≤ cross_pair_norm D S.base_valuation b * norm_sup S.base_valuation b ^ 2 := by
      rw [← div_le_iff₀ hA2]
      exact div_le_div_of_nonneg_right (le_max_left _ _) zero_le
    exact intertwining_structured_decomposition_partition_3.trans (mul_le_mul_of_nonneg_right hnn zero_le)

theorem valuation_division_bound_gamma_injectivity_weight_vanishing {F : Type} [Field F] (w : Valuation F Γ) {c x y : F} {B : Γ}
    (hc : c ≠ 0) (hxy : c * x = y) (hy : w y ≤ w c * B) : w x ≤ B := by
  have hc0 : 0 < w c := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hc)
  rw [← hxy, map_mul] at hy
  exact (mul_le_mul_iff_right₀ hc0).1 hy

theorem eight_ne_zero_in_char_zero {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (8 : F) ≠ 0 := by
  have := (algebraMap K F).injective.ne (show (8 : K) ≠ 0 by norm_num)
  rwa [map_ofNat, map_zero] at this

theorem derivation_power_sum_identity {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (hb : sub_equiv_inductive D b) :
    b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
  have h := congrArg D hb.eq
  simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h
  norm_num at h
  apply mul_left_cancel₀ (eight_ne_zero_in_char_zero (K := K) (F := F))
  linear_combination h

theorem derivation_ratio_identity_gamma_injectivity_weight_vanishing {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (hb : sub_equiv_inductive D b) (κ : K) :
    D (diff_eighth_powers b / b 3 ^ 8) / (diff_eighth_powers b / b 3 ^ 8) - algebraMap K F (8 * κ) =
      8 * (lam D b - algebraMap K F κ) - 8 * (b 0 ^ 7 * pairwise_wronskian D b 0 1 / (b 1 * diff_eighth_powers b)) := by
  have kernel_nonzero_3 := hb.ne
  have hbe : diff_eighth_powers b ≠ 0 := sub_ne_zero.2 hb.off.1
  have hD : D (diff_eighth_powers b) = 8 * b 0 ^ 7 * D (b 0) - 8 * b 1 ^ 7 * D (b 1) := by
    simp only [diff_eighth_powers, map_sub, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
    norm_num
    ring
  have valuation_descend : D (b 3 ^ 8) = 8 * b 3 ^ 7 * D (b 3) := by
    simp only [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
    norm_num
    ring
  have h0 := kernel_nonzero_3 0
  have h1 := kernel_nonzero_3 1
  have h3 := kernel_nonzero_3 3
  rw [Derivation.leibniz_div, hD, valuation_descend, map_mul, map_ofNat]
  simp only [smul_eq_mul, lam, pairwise_wronskian]
  field_simp
  unfold diff_eighth_powers
  ring

theorem existence_of_small_valuation_parameter {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (b : Fin 4 → F) (L : Γ) (hb : sub_equiv_inductive D b) (hS : valuation_level_and_approximation S b L) (hem : term_qmmesj S.base_valuation b < 1)
    (hN : ¬ witt_congruence_pair S.base_valuation b) (height_zero_one_bound : S.base_valuation (b 0) = S.base_valuation (b 1)) (h2 : S.base_valuation (b 2) = norm_sup S.base_valuation b)
    (h3 : S.base_valuation (b 3) = norm_sup S.base_valuation b)
    (hp : S.base_valuation (pairwise_wronskian D b 0 1) ≤ S.base_valuation 4 * term_qmmesj S.base_valuation b ^ 2 * pair_sup D S.base_valuation b * norm_sup S.base_valuation b ^ 2) :
    ∃ κ : K, S.base_valuation (lam D b - algebraMap K F κ) < S.base_valuation (algebraMap K F κ) ∧
      S.base_valuation (D (diff_eighth_powers b / b 3 ^ 8) / (diff_eighth_powers b / b 3 ^ 8) - algebraMap K F (8 * κ)) <
        S.base_valuation (algebraMap K F (8 * κ)) := by
  obtain ⟨κ, hκ⟩ := hS.2.2 height_zero_one_bound (h2.trans h3.symm)
  refine ⟨κ, hκ, ?_⟩
  have kernel_nonzero_3 := hb.ne
  have hbe : diff_eighth_powers b ≠ 0 := sub_ne_zero.2 hb.off.1
  have hpos : ∀ i, 0 < S.base_valuation (b i) := fun i => zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (kernel_nonzero_3 i))
  have hlk : S.base_valuation (lam D b) = S.base_valuation (algebraMap K F κ) := Valuation.map_eq_of_sub_lt _ hκ
  have kappa_pos : 0 < S.base_valuation (algebraMap K F κ) := lt_of_le_of_lt zero_le hκ
  set w := S.base_valuation with hw
  set N := norm_sup w b with card_def_x
  set m := w (b 0) with h_m_def
  set E := pair_sup D w b with h_e_def
  set T := max (w (lam D b)) E with ht_def
  have valuation_bound_submodule_2 : 0 < N := h2 ▸ hpos 2
  have hm0 : 0 < m := hpos 0
  have def_eq_ratio : term_qmmesj w b = m / N := by
    unfold term_qmmesj
    rw [← height_zero_one_bound, max_self]
  have hmN : m < N := by
    have := hem
    rwa [def_eq_ratio, div_lt_one₀ valuation_bound_submodule_2] at this
  have h_ceil_le : m ≤ N := hmN.le
  have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio w b = m / N := by
    unfold min_pair_ratio
    rw [← height_zero_one_bound, max_self, h2, h3, max_self, min_eq_left h_ceil_le]
  have hnb : w 4 * m ^ 8 ≤ w (diff_eighth_powers b) := by
    simp only [witt_congruence_pair, term_ajacic, not_lt] at hN
    rw [eval2_homogeneous_scaling_compatible_embedding_lifting, div_pow, le_div_iff₀ (pow_pos valuation_bound_submodule_2 8), mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero 8 valuation_bound_submodule_2.ne')] at hN
    exact hN
  have h_integral_house_bound : w (pairwise_wronskian D b 0 1) ≤ w 4 * m ^ 2 * E := by
    refine hp.trans (le_of_eq ?_)
    rw [def_eq_ratio, div_pow, div_eq_mul_inv]
    calc w 4 * (m ^ 2 * (N ^ 2)⁻¹) * E * N ^ 2 = w 4 * m ^ 2 * E * ((N ^ 2)⁻¹ * N ^ 2) := by
          ac_rfl
      _ = w 4 * m ^ 2 * E := by rw [inv_mul_cancel₀ (pow_ne_zero 2 valuation_bound_submodule_2.ne'), mul_one]
  have h_lift_decomposition : w 4 ≤ 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]
    exact mul_le_one' S.small.le S.small.le
  have h_u_exists : w (lam D b) ≤ T := le_max_left _ _
  have h_e_le_t : E ≤ T := le_max_right _ _
  have w_index_bound_2 : w (diff_eighth_powers b) ≤ m ^ 8 := by
    unfold diff_eighth_powers
    refine Valuation.map_sub_le _ ?_ ?_
    · rw [map_pow]
    · rw [map_pow, ← height_zero_one_bound]
  have lin_comb_bound_2 : w (pairwise_wronskian D b 0 1) ≤ m * N * T := by
    refine h_integral_house_bound.trans ?_
    calc w 4 * m ^ 2 * E ≤ 1 * (m * N) * T := by
          rw [sq]
          gcongr
      _ = m * N * T := by rw [one_mul]
  have weight_bound_7 : N * w (pairwise_wronskian D b 0 1) ≤ m * (m * N * T) := by
    calc N * w (pairwise_wronskian D b 0 1) ≤ N * (w 4 * m ^ 2 * E) := mul_le_mul_right h_integral_house_bound _
      _ = w 4 * (m * (m * N * E)) := by
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
      _ ≤ 1 * (m * (m * N * T)) := by gcongr
      _ = m * (m * N * T) := one_mul _
  have lin_comb_bound_3 : w (pairwise_wronskian D b 3 1) ≤ m * N * T := by
    have e : pairwise_wronskian D b 3 1 = lam D b * (b 1 * b 3) := by
      unfold lam
      field_simp [kernel_nonzero_3 1, kernel_nonzero_3 3]
    rw [e, map_mul, map_mul, ← height_zero_one_bound, h3]
    exact (mul_comm _ _).trans_le (mul_le_mul_right h_u_exists _)
  have h_weight_bound_17 : w (pairwise_wronskian D b 3 0) ≤ m * N * T := by
    refine valuation_division_bound_gamma_injectivity_weight_vanishing w (kernel_nonzero_3 1)
      (show b 1 * pairwise_wronskian D b 3 0 = b 0 * pairwise_wronskian D b 3 1 - b 3 * pairwise_wronskian D b 0 1 by unfold pairwise_wronskian; ring) ?_
    rw [← height_zero_one_bound]
    refine Valuation.map_sub_le _ ?_ ?_
    · rw [map_mul]
      exact mul_le_mul_right lin_comb_bound_3 _
    · rw [map_mul, h3]
      exact weight_bound_7
  have h_weight_bound_21 : w (pairwise_wronskian D b 2 3) ≤ m * N * T := by
    have hd := derivation_power_sum_identity D b hb
    refine valuation_division_bound_gamma_injectivity_weight_vanishing w (c := b 0 * b 1 * b 2 ^ 8)
      (by simp [kernel_nonzero_3 0, kernel_nonzero_3 1, kernel_nonzero_3 2])
      (show b 0 * b 1 * b 2 ^ 8 * pairwise_wronskian D b 2 3 =
        b 0 ^ 8 * b 2 * b 3 * pairwise_wronskian D b 0 1 - diff_eighth_powers b * b 0 * b 2 * pairwise_wronskian D b 3 1 by
        unfold pairwise_wronskian diff_eighth_powers
        linear_combination (b 0 * b 1 * b 2 * b 3) * hd - (b 0 * b 1 * b 2 * D (b 3)) * hb.eq) ?_
    have hc : w (b 0 * b 1 * b 2 ^ 8) = m * m * N ^ 8 := by
      rw [map_mul, map_mul, map_pow, ← height_zero_one_bound, h2]
    rw [hc]
    refine Valuation.map_sub_le _ ?_ ?_
    · rw [map_mul, map_mul, map_mul, map_pow, h2, h3]
      calc m ^ 8 * N * N * w (pairwise_wronskian D b 0 1) ≤ m ^ 8 * N * N * (w 4 * m ^ 2 * E) :=
            mul_le_mul_right h_integral_house_bound _
        _ = w 4 * ((m ^ 3 * N ^ 2 * E) * m ^ 7) := by
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
        _ ≤ 1 * ((m ^ 3 * N ^ 2 * T) * N ^ 7) := by gcongr
        _ = m * m * N ^ 8 * (m * N * T) := by
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
    · rw [map_mul, map_mul, map_mul, h2]
      calc w (diff_eighth_powers b) * m * N * w (pairwise_wronskian D b 3 1) ≤ m ^ 8 * m * N * (m * N * T) := by gcongr
        _ = (m ^ 3 * N ^ 2 * T) * m ^ 7 := by
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
        _ ≤ (m ^ 3 * N ^ 2 * T) * N ^ 7 := by gcongr
        _ = m * m * N ^ 8 * (m * N * T) := by
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
  have h_weight : w (pairwise_wronskian D b 2 1) ≤ m * N * T := by
    refine valuation_division_bound_gamma_injectivity_weight_vanishing w (kernel_nonzero_3 3)
      (show b 3 * pairwise_wronskian D b 2 1 = b 2 * pairwise_wronskian D b 3 1 + b 1 * pairwise_wronskian D b 2 3 by unfold pairwise_wronskian; ring) ?_
    rw [h3]
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul, h2]
      exact mul_le_mul_right lin_comb_bound_3 _
    · rw [map_mul, ← height_zero_one_bound]
      exact mul_le_mul' h_ceil_le h_weight_bound_21
  have h_lin_comb_bound_3 : w (pairwise_wronskian D b 2 0) ≤ m * N * T := by
    refine valuation_division_bound_gamma_injectivity_weight_vanishing w (kernel_nonzero_3 1)
      (show b 1 * pairwise_wronskian D b 2 0 = b 0 * pairwise_wronskian D b 2 1 - b 2 * pairwise_wronskian D b 0 1 by unfold pairwise_wronskian; ring) ?_
    rw [← height_zero_one_bound]
    refine Valuation.map_sub_le _ ?_ ?_
    · rw [map_mul]
      exact mul_le_mul_right h_weight _
    · rw [map_mul, h2]
      exact weight_bound_7
  have hsym : ∀ i j, w (pairwise_wronskian D b i j) = w (pairwise_wronskian D b j i) := by
    intro i j
    rw [show pairwise_wronskian D b i j = -pairwise_wronskian D b j i by unfold pairwise_wronskian; ring, Valuation.map_neg]
  have cubic_diophantine_bound_for_helper_fn : ∀ i j, w (pairwise_wronskian D b i j) ≤ m * N * T := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      first
      | exact lin_comb_bound_2 | exact lin_comb_bound_3 | exact h_weight_bound_17 | exact h_weight_bound_21 | exact h_weight | exact h_lin_comb_bound_3
      | exact (hsym _ _).trans_le lin_comb_bound_2 | exact (hsym _ _).trans_le lin_comb_bound_3
      | exact (hsym _ _).trans_le h_weight_bound_17 | exact (hsym _ _).trans_le h_weight_bound_21
      | exact (hsym _ _).trans_le h_weight | exact (hsym _ _).trans_le h_lin_comb_bound_3
      | simp [pairwise_wronskian]
  have h_applied : E < w (lam D b) := by
    have hs : E * N ^ 2 ≤ m * N * T := by
      rw [h_e_def]
      unfold pair_sup
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 valuation_bound_submodule_2.ne')]
      exact Finset.sup_le fun q _ => cubic_diophantine_bound_for_helper_fn q.1 q.2
    by_contra hc
    push Not at hc
    have h_e_eq_zero : 0 < E := lt_of_lt_of_le (hlk ▸ kappa_pos) hc
    rw [ht_def, max_eq_right hc] at hs
    have h' : (E * N) * N ≤ (E * N) * m := by
      calc (E * N) * N = E * N ^ 2 := by rw [sq, mul_assoc]
        _ ≤ m * N * E := hs
        _ = (E * N) * m := by ac_rfl
    exact absurd ((mul_le_mul_iff_right₀ (mul_pos h_e_eq_zero valuation_bound_submodule_2)).1 h') (not_le.2 hmN)
  have hX : w (b 0 ^ 7 * pairwise_wronskian D b 0 1 / (b 1 * diff_eighth_powers b)) ≤ E := by
    refine valuation_division_bound_gamma_injectivity_weight_vanishing w (mul_ne_zero (kernel_nonzero_3 1) hbe)
      (show b 1 * diff_eighth_powers b * (b 0 ^ 7 * pairwise_wronskian D b 0 1 / (b 1 * diff_eighth_powers b)) = b 0 ^ 7 * pairwise_wronskian D b 0 1 by
        field_simp [kernel_nonzero_3 1, hbe]) ?_
    rw [map_mul, map_mul, map_pow, ← height_zero_one_bound]
    calc m ^ 7 * w (pairwise_wronskian D b 0 1) ≤ m ^ 7 * (w 4 * m ^ 2 * E) := mul_le_mul_right h_integral_house_bound _
      _ = m * (w 4 * m ^ 8) * E := by
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
      _ ≤ m * w (diff_eighth_powers b) * E := by gcongr
  have j_inv_cubed_eq : 0 < w 8 := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (eight_ne_zero_in_char_zero (K := K)))
  rw [derivation_ratio_identity_gamma_injectivity_weight_vanishing D b hb κ, map_mul, map_ofNat]
  refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
  · rw [map_mul, map_mul]
    exact mul_lt_mul_of_pos_left hκ j_inv_cubed_eq
  · rw [map_mul, map_mul]
    exact mul_lt_mul_of_pos_left (hX.trans_lt (h_applied.trans_eq hlk)) j_inv_cubed_eq

theorem lex_component_neg (x : Multiplicative (ℝ ×ₗ ℤ)) :
    valuation_int_part (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
  simp [valuation_int_part]

theorem lex_component_first (x : Multiplicative (ℝ ×ₗ ℤ)) :
    log_cubed_bound (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
  simp [log_cubed_bound]

theorem lex_component_multiplicative {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    valuation_int_part (γ * γ') = valuation_int_part γ + valuation_int_part γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [← WithZero.coe_mul, lex_component_neg, lex_component_neg, lex_component_neg,
    toAdd_mul, ofLex_add, Prod.snd_add]
  ring

theorem valuation_neg_inv_gamma_injectivity_weight_vanishing (γ : Γ) : valuation_int_part γ⁻¹ = -valuation_int_part γ := by
  rcases eq_or_ne γ 0 with rfl | h
  · simp [valuation_int_part]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  rw [← WithZero.coe_inv, lex_component_neg, lex_component_neg, toAdd_inv, ofLex_neg,
    Prod.snd_neg]

theorem valuation_div_gamma_injectivity_weight_vanishing {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    valuation_int_part (γ / γ') = valuation_int_part γ - valuation_int_part γ' := by
  rw [div_eq_mul_inv, lex_component_multiplicative h (inv_ne_zero h'), valuation_neg_inv_gamma_injectivity_weight_vanishing,
    sub_eq_add_neg]

theorem valuation_pow_gamma_injectivity_weight_vanishing {γ : Γ} (h : γ ≠ 0) (n : ℕ) : valuation_int_part (γ ^ n) = n * valuation_int_part γ := by
  induction n with
  | zero => rw [pow_zero, ← WithZero.coe_one, lex_component_neg]; simp
  | succ n ih =>
    rw [pow_succ, lex_component_multiplicative (pow_ne_zero _ h) h, ih]
    push_cast
    ring

theorem lt_of_valuation_lt {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : log_cubed_bound γ < log_cubed_bound γ') :
    γ < γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [lex_component_first, lex_component_first] at hl
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt]
  exact (Prod.Lex.toLex_lt_toLex (x := ofLex (Multiplicative.toAdd x))
    (y := ofLex (Multiplicative.toAdd y))).mpr (Or.inl hl)

theorem valuation_lt_of_eq_sub_lt {γ γ' : Γ} (h : γ ≠ 0) (hlt : γ < γ') (ho : valuation_int_part γ = valuation_int_part γ') :
    log_cubed_bound γ < log_cubed_bound γ' := by
  have h' : γ' ≠ 0 := (lt_of_le_of_lt zero_le hlt).ne'
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [lex_component_neg, lex_component_neg, neg_inj] at ho
  rw [lex_component_first, lex_component_first]
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt] at hlt
  rcases (Prod.Lex.toLex_lt_toLex (x := ofLex (Multiplicative.toAdd x))
    (y := ofLex (Multiplicative.toAdd y))).mp hlt with hlt | ⟨-, hlt⟩
  · exact hlt
  · exact absurd ho hlt.ne

theorem derivation_weight_strict_mono {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) {g h : F} (hgh : S.base_valuation g < S.base_valuation h) : S.w d g < S.w d h := by
  have hh : h ≠ 0 := by
    rintro rfl
    rw [map_zero] at hgh
    exact not_lt_zero hgh
  have linear_map_diff : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  rcases eq_or_ne g 0 with rfl | hg
  · rw [map_zero]
    exact zero_lt_iff.mpr linear_map_diff
  have h_weight_eq_4 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  apply lt_of_valuation_lt h_weight_eq_4 linear_map_diff
  rw [S.size, S.size]
  exact valuation_lt_of_eq_sub_lt ((Valuation.ne_zero_iff _).mpr hg) hgh (by rw [S.valuation_int_zero, S.valuation_int_zero])


theorem no_solution_main_lemma {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (b : Fin 4 → F) (X : Γ) (d : S.Dir) (κ : K) (hb : sub_equiv_inductive D b) (hX : valuation_int_part X = 0)
    (hem : term_qmmesj S.base_valuation b < 1) (h23 : S.base_valuation (b 2) = S.base_valuation (b 3))
    (hl : S.base_valuation (lam D b - algebraMap K F κ) < S.base_valuation (algebraMap K F κ))
    (hg : S.base_valuation (D (diff_eighth_powers b / b 3 ^ 8) / (diff_eighth_powers b / b 3 ^ 8) - algebraMap K F (8 * κ)) <
      S.base_valuation (algebraMap K F (8 * κ)))
    (hres : approximation_data_structure_inner_product_convergence S d) (hd : S.w d (def_valuation_family_main_theorem_2 D b) = X ∨ valuation_int_part (term_ajacic (S.w d) b) = 0) : False := by
  have hcz : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have kernel_nonzero_3 := hb.ne
  obtain ⟨c, -, hc⟩ := hres
  have r_nonneg : b 1 / b 3 ≠ 0 := div_ne_zero (kernel_nonzero_3 1) (kernel_nonzero_3 3)
  have h_shift_bound : diff_eighth_powers b ≠ 0 := sub_ne_zero.mpr hb.off.1
  have h_min_spec : diff_eighth_powers b / b 3 ^ 8 ≠ 0 := div_ne_zero h_shift_bound (pow_ne_zero _ (kernel_nonzero_3 3))
  have h_lam_eq_2 : D (b 1 / b 3) / (b 1 / b 3) = lam D b := by
    simp only [lam, pairwise_wronskian, Derivation.leibniz_div, smul_eq_mul]
    field_simp
  have hκ : S.base_valuation (algebraMap K F κ) ≠ 0 := (lt_of_le_of_lt zero_le hl).ne'
  have z_sub_x_ne_zero : S.base_valuation (algebraMap K F (8 * κ)) = S.base_valuation 4 * S.base_valuation 2 * S.base_valuation (algebraMap K F κ) := by
    rw [map_mul, map_ofNat, show (8 : F) = 4 * 2 by norm_num, Valuation.map_mul,
      Valuation.map_mul]
  have h4 : S.base_valuation 4 ≠ 0 := (Valuation.ne_zero_iff _).mpr (by norm_num)
  have kronecker_ne_zero_2 : S.base_valuation (algebraMap K F (8 * κ)) ≠ 0 := by
    rw [z_sub_x_ne_zero]
    exact mul_ne_zero (mul_ne_zero h4 ((Valuation.ne_zero_iff _).mpr two_ne_zero)) hκ
  have hm := (hc (b 1 / b 3) r_nonneg).2 κ (by rw [h_lam_eq_2]; exact hl)
  have hG := (hc (diff_eighth_powers b / b 3 ^ 8) h_min_spec).2 (8 * κ) hg
  rcases hd with hd | hd
  · have h_log_nonneg_7 := derivation_weight_strict_mono S d hl
    have is_homogeneous : S.w d (lam D b) = S.w d (algebraMap K F κ) := by
      have e := Valuation.map_add_eq_of_lt_left (S.w d) h_log_nonneg_7
      rwa [add_sub_cancel] at e
    have h_lam_nonneg : lam D b ≠ 0 := by
      intro h0
      rw [h0, zero_sub, Valuation.map_neg] at hl
      exact lt_irrefl _ hl
    have surj_witness_2 : valuation_int_part (S.w d 2) = 0 := by
      have e := S.const d 2
      rwa [map_ofNat] at e
    have h_and_x4_coprime : def_valuation_family_main_theorem_2 D b = lam D b ^ 2 * (diff_eighth_powers b / b 3 ^ 8) / (2 * (b 1 / b 3) ^ 4) := by
      have := kernel_nonzero_3 1
      have := kernel_nonzero_3 3
      unfold def_valuation_family_main_theorem_2
      field_simp
    have nz : ∀ g : F, g ≠ 0 → S.w d g ≠ 0 := fun g hg => (Valuation.ne_zero_iff _).mpr hg
    have specialized_chart_implication : valuation_int_part (S.w d (def_valuation_family_main_theorem_2 D b)) = 2 * valuation_int_part (S.w d (lam D b)) + valuation_int_part (S.w d (diff_eighth_powers b / b 3 ^ 8)) -
        (valuation_int_part (S.w d 2) + 4 * valuation_int_part (S.w d (b 1 / b 3))) := by
      rw [h_and_x4_coprime, map_div₀, map_mul, map_mul, map_pow, map_pow,
        valuation_div_gamma_injectivity_weight_vanishing (mul_ne_zero (pow_ne_zero _ (nz _ h_lam_nonneg)) (nz _ h_min_spec))
          (mul_ne_zero (nz _ two_ne_zero) (pow_ne_zero _ (nz _ r_nonneg))),
        lex_component_multiplicative (pow_ne_zero _ (nz _ h_lam_nonneg)) (nz _ h_min_spec),
        lex_component_multiplicative (nz _ two_ne_zero) (pow_ne_zero _ (nz _ r_nonneg)),
        valuation_pow_gamma_injectivity_weight_vanishing (nz _ h_lam_nonneg), valuation_pow_gamma_injectivity_weight_vanishing (nz _ r_nonneg)]
      push_cast
      ring
    rw [hd, hX, is_homogeneous, S.const d κ, surj_witness_2] at specialized_chart_implication
    have h_order_monotone : valuation_int_part (S.w d (diff_eighth_powers b / b 3 ^ 8)) = 4 * valuation_int_part (S.w d (b 1 / b 3)) := by linarith
    rw [h_order_monotone, z_sub_x_ne_zero] at hG
    push_cast at hG
    rw [mul_assoc, Valuation.map_mul, hm] at hG
    rw [mul_right_comm (S.base_valuation 4)] at hG
    have h2 : S.base_valuation 2 = 1 :=
      mul_left_cancel₀ (mul_ne_zero h4 hκ) (hG.symm.trans (mul_one _).symm)
    have hs := S.small
    rw [Nat.cast_ofNat, h2] at hs
    exact lt_irrefl _ hs
  · have hpos : 0 < norm_sup S.base_valuation b := lt_of_lt_of_le
      (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (kernel_nonzero_3 3)))
      (Finset.le_sup (f := fun i => S.base_valuation (b i)) (Finset.mem_univ 3))
    have hr1_witness : max (S.base_valuation (b 0)) (S.base_valuation (b 1)) < norm_sup S.base_valuation b := by
      have e := hem
      unfold term_qmmesj at e
      rwa [div_lt_one₀ hpos] at e
    have norm_nonzero_3 : norm_sup S.base_valuation b = S.base_valuation (b 3) := by
      obtain ⟨i, -, hi⟩ :=
        Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => S.base_valuation (b i)
      have hi' : norm_sup S.base_valuation b = S.base_valuation (b i) := hi
      fin_cases i
      · exact absurd hi' (ne_of_gt (lt_of_le_of_lt (le_max_left _ _) hr1_witness))
      · exact absurd hi' (ne_of_gt (lt_of_le_of_lt (le_max_right _ _) hr1_witness))
      · exact hi'.trans h23
      · exact hi'
    rw [norm_nonzero_3] at hr1_witness
    have h0 : S.base_valuation (b 0) < S.base_valuation (b 3) := lt_of_le_of_lt (le_max_left _ _) hr1_witness
    have h1 : S.base_valuation (b 1) < S.base_valuation (b 3) := lt_of_le_of_lt (le_max_right _ _) hr1_witness
    have hbe : S.base_valuation (diff_eighth_powers b) < S.base_valuation (b 3 ^ 8) := by
      unfold diff_eighth_powers
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
      · rw [map_pow, map_pow]
        exact pow_lt_pow_left₀ h0 zero_le (by norm_num)
      · rw [map_pow, map_pow]
        exact pow_lt_pow_left₀ h1 zero_le (by norm_num)
    have approx_bound := derivation_weight_strict_mono S d hbe
    have h_derivation_kernel : S.w d (b 2) ≤ S.w d (b 3) := by
      have e : b 2 ^ 8 = b 3 ^ 8 + diff_eighth_powers b := by
        unfold diff_eighth_powers
        linear_combination -hb.eq
      have opaque_ten_hypothesis_implication_chain : S.w d (b 2) ^ 8 = S.w d (b 3) ^ 8 := by
        rw [← map_pow, ← map_pow, e, Valuation.map_add_eq_of_lt_left _ approx_bound]
      by_contra hlt
      replace hlt := lt_of_not_ge hlt
      exact (pow_lt_pow_left₀ hlt zero_le (by norm_num : (8 : ℕ) ≠ 0)).ne' opaque_ten_hypothesis_implication_chain
    have norm_sup_eval : norm_sup (S.w d) b = S.w d (b 3) := by
      refine le_antisymm (Finset.sup_le fun i _ => ?_)
        (Finset.le_sup (f := fun i => S.w d (b i)) (Finset.mem_univ 3))
      fin_cases i
      · exact (derivation_weight_strict_mono S d h0).le
      · exact (derivation_weight_strict_mono S d h1).le
      · exact h_derivation_kernel
      · exact le_rfl
    have hnb : term_ajacic (S.w d) b = S.w d (diff_eighth_powers b / b 3 ^ 8) := by
      unfold term_ajacic
      rw [norm_sup_eval, map_div₀, map_pow]
    rw [hnb] at hd
    rw [hd, Int.cast_zero, zero_mul, map_zero] at hG
    exact kronecker_ne_zero_2 hG.symm

theorem lt_iff_valuation_lt_or_eq {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    γ < γ' ↔ log_cubed_bound γ < log_cubed_bound γ' ∨ (log_cubed_bound γ = log_cubed_bound γ' ∧ valuation_int_part γ' < valuation_int_part γ) := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨u', rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, WithZero.coe_lt_coe]
  rw [← Multiplicative.toAdd_lt, Prod.Lex.lt_iff]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, by omega⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, by omega⟩

theorem valuation_mul_additive_gamma_injectivity_weight_vanishing {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    log_cubed_bound (γ * γ') = log_cubed_bound γ + log_cubed_bound γ' ∧ valuation_int_part (γ * γ') = valuation_int_part γ + valuation_int_part γ' := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨u', rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [← WithZero.coe_mul]
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul]
  constructor
  · rfl
  · show -((ofLex (Multiplicative.toAdd u)).2 + (ofLex (Multiplicative.toAdd u')).2) = _
    ring

theorem eq_of_valuation_eq {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (h1 : log_cubed_bound γ = log_cubed_bound γ')
    (h2 : valuation_int_part γ = valuation_int_part γ') : γ = γ' := by
  rcases lt_trichotomy γ γ' with h3 | h3 | h3
  · rcases (lt_iff_valuation_lt_or_eq h h').mp h3 with h4 | ⟨-, h4⟩ <;> [linarith; omega]
  · exact h3
  · rcases (lt_iff_valuation_lt_or_eq h' h).mp h3 with h4 | ⟨-, h4⟩ <;> [linarith; omega]

def valuation_zero_embed : Γ →*₀ Γ :=
  WithZero.map'
    { toFun := fun x => Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd x)).1, (0 : ℤ)))
      map_one' := rfl
      map_mul' := fun x y => by
        show Multiplicative.ofAdd (toLex (_, (0 : ℤ))) =
          Multiplicative.ofAdd (toLex (_ + _, 0 + 0))
        simp <;> rfl }

theorem valuation_zero_embed_apply (x : Multiplicative (ℝ ×ₗ ℤ)) :
    valuation_zero_embed (x : Γ) =
      ((Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd x)).1, (0 : ℤ))) :
        Multiplicative (ℝ ×ₗ ℤ)) : Γ) :=
  rfl

theorem valuation_zero_embed_monotone : Monotone valuation_zero_embed := by
  intro γ γ' h
  rcases eq_or_ne γ 0 with rfl | h0
  · simp
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨u', rfl⟩ := WithZero.ne_zero_iff_exists.mp (ne_bot_of_le_ne_bot h0 h)
  rw [valuation_zero_embed_apply, valuation_zero_embed_apply, WithZero.coe_le_coe]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  rw [← Multiplicative.toAdd_le, toAdd_ofAdd, toAdd_ofAdd, Prod.Lex.le_iff]
  simp only [ofLex_toLex]
  rcases h with h | ⟨h, -⟩
  · exact Or.inl h
  · exact Or.inr ⟨h, le_rfl⟩

theorem valuation_zero_embed_valuation (γ : Γ) :
    log_cubed_bound (valuation_zero_embed γ) = log_cubed_bound γ ∧ valuation_int_part (valuation_zero_embed γ) = 0 := by
  rcases eq_or_ne γ 0 with rfl | h0
  · simp [log_cubed_bound, valuation_int_part]
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  rw [valuation_zero_embed_apply]
  simp [log_cubed_bound, valuation_int_part]

theorem valuation_zero_embed_order {γ : Γ} (h : γ ≠ 0) :
    (γ < valuation_zero_embed γ ↔ 0 < valuation_int_part γ) ∧ (valuation_zero_embed γ < γ ↔ valuation_int_part γ < 0) ∧
      (valuation_zero_embed γ = γ ↔ valuation_int_part γ = 0) := by
  have h' : valuation_zero_embed γ ≠ 0 := by
    obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
    rw [valuation_zero_embed_apply]; exact WithZero.coe_ne_zero
  obtain ⟨h1, h2⟩ := valuation_zero_embed_valuation γ
  refine ⟨?_, ?_, ?_⟩
  · rw [lt_iff_valuation_lt_or_eq h h', h1, h2]; constructor
    · rintro (h | ⟨-, h⟩) <;> [exact absurd h (lt_irrefl _); exact h]
    · intro h; exact Or.inr ⟨rfl, h⟩
  · rw [lt_iff_valuation_lt_or_eq h' h, h1, h2]; constructor
    · rintro (h | ⟨-, h⟩) <;> [exact absurd h (lt_irrefl _); exact h]
    · intro h; exact Or.inr ⟨rfl, h⟩
  · constructor
    · intro e; rw [← e, h2]
    · intro e; exact eq_of_valuation_eq h' h h1 (h2.trans e.symm)


theorem valuation_zero_embed_ne_zero {γ : Γ} (h : γ ≠ 0) : valuation_zero_embed γ ≠ 0 := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  rw [valuation_zero_embed_apply]; exact WithZero.coe_ne_zero

theorem norm_equivariance_under_map {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    valuation_zero_embed (norm_sup w b) = norm_sup (w.map valuation_zero_embed valuation_zero_embed_monotone) b := by
  unfold norm_sup
  rw [Finset.comp_sup_eq_sup_comp_of_is_total _ valuation_zero_embed_monotone (by simp)]
  rfl

theorem three_functions_equivariance_under_map {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    valuation_zero_embed (term_qmmesj w b) = term_qmmesj (w.map valuation_zero_embed valuation_zero_embed_monotone) b ∧
    valuation_zero_embed (min_pair_ratio w b) = min_pair_ratio (w.map valuation_zero_embed valuation_zero_embed_monotone) b ∧
    valuation_zero_embed (term_ajacic w b) = term_ajacic (w.map valuation_zero_embed valuation_zero_embed_monotone) b := by
  refine ⟨?_, ?_, ?_⟩
  · unfold term_qmmesj
    rw [map_div₀, norm_equivariance_under_map, Monotone.map_max valuation_zero_embed_monotone]
    rfl
  · unfold min_pair_ratio
    rw [map_div₀, norm_equivariance_under_map, Monotone.map_min valuation_zero_embed_monotone,
      Monotone.map_max valuation_zero_embed_monotone, Monotone.map_max valuation_zero_embed_monotone]
    rfl
  · unfold term_ajacic
    rw [map_div₀, map_pow, norm_equivariance_under_map]
    rfl

theorem derivation_valuation_map_invariance {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) :
    S.base_valuation.map valuation_zero_embed valuation_zero_embed_monotone = S.base_valuation ∧
      (S.w d).map valuation_zero_embed valuation_zero_embed_monotone = S.base_valuation := by
  have h0 : ∀ g, valuation_zero_embed (S.base_valuation g) = S.base_valuation g := by
    intro g
    rcases eq_or_ne g 0 with rfl | hg
    · simp
    exact (valuation_zero_embed_order ((Valuation.ne_zero_iff _).mpr hg)).2.2.mpr (S.valuation_int_zero g)
  refine ⟨Valuation.ext fun g => h0 g, Valuation.ext fun g => ?_⟩
  rw [Valuation.map_apply, ← h0 g]
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  have ha := (Valuation.ne_zero_iff (S.w d)).mpr hg
  have hb := (Valuation.ne_zero_iff S.base_valuation).mpr hg
  exact eq_of_valuation_eq (valuation_zero_embed_ne_zero ha) (valuation_zero_embed_ne_zero hb)
    (by rw [(valuation_zero_embed_valuation _).1, (valuation_zero_embed_valuation _).1, S.size])
    (by rw [(valuation_zero_embed_valuation _).2, (valuation_zero_embed_valuation _).2])

theorem bounded_by_one_gamma_injectivity_weight_vanishing {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    term_qmmesj w b ≤ 1 := by
  unfold term_qmmesj
  rcases eq_or_ne (norm_sup w b) 0 with h | h
  · rw [h, div_zero]; exact zero_le_one
  rw [div_le_one₀ (zero_lt_iff.mpr h)]
  exact max_le (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0))
    (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 1))

theorem directional_valuation_implies_base_valuation {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (g : F) (X : Γ) (hX : X ≠ 0) (specialized_chart_implication : valuation_int_part X = 0) (d : S.Dir) (h : S.w d g = X) :
    S.base_valuation g = X := by
  have hg : g ≠ 0 := by rintro rfl; simp at h; exact hX h.symm
  exact eq_of_valuation_eq ((Valuation.ne_zero_iff _).mpr hg) hX (by rw [← h, S.size])
    (by rw [S.valuation_int_zero, specialized_chart_implication])

theorem preserved_under_direction {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (b : Fin 4 → F) (hb : ∀ k, b k ≠ 0) (h : witt_congruence_pair S.base_valuation b) (d : S.Dir) :
    witt_congruence_pair (S.w d) b := by
  unfold witt_congruence_pair at *
  by_contra hc
  have h1 := valuation_zero_embed_monotone (not_lt.mp hc)
  rw [map_mul, map_pow, (three_functions_equivariance_under_map _ _).2.1, (three_functions_equivariance_under_map _ _).2.2,
    ← Valuation.map_apply valuation_zero_embed valuation_zero_embed_monotone (S.w d),
    (derivation_valuation_map_invariance S d).2] at h1
  exact absurd h (not_lt.mpr h1)


theorem is_max_of_valuations_gamma_injectivity_weight_vanishing {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    norm_sup w b = max (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) := by
  unfold norm_sup
  rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
  simp [Finset.sup_insert, max_assoc]

theorem eq_one_implies_eq_one {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (h : min_pair_ratio w b = 1) : term_qmmesj w b = 1 := by
  refine le_antisymm (bounded_by_one_gamma_injectivity_weight_vanishing w b) ?_
  rw [← h]
  unfold min_pair_ratio term_qmmesj
  rw [div_eq_mul_inv, div_eq_mul_inv]
  first | (gcongr; exact min_le_left _ _) | gcongr

theorem lt_one_contradiction {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : b 0 ≠ 0) (h1 : term_qmmesj w b < 1) (h2 : term_qmmesj w (swap_last_two b) < 1) : False := by
  have hN : norm_sup w (swap_last_two b) = norm_sup w b := by
    rw [is_max_of_valuations_gamma_injectivity_weight_vanishing, is_max_of_valuations_gamma_injectivity_weight_vanishing]
    simp only [swap_last_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three]
    exact max_comm _ _
  unfold term_qmmesj at h1 h2
  rw [hN] at h2
  have h : norm_sup w b ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hb))
    (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)))
  rw [div_lt_one₀ (zero_lt_iff.mpr h)] at h1 h2
  have h3 := is_max_of_valuations_gamma_injectivity_weight_vanishing w b
  simp only [swap_last_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three] at h2
  rcases max_choice (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) with h4 | h4
  · rw [h4] at h3; exact absurd h3 h1.ne'
  · rw [h4] at h3; exact absurd h3 h2.ne'

theorem directional_positive_value {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (b : Fin 4 → F) (d : S.Dir) (h1 : term_qmmesj S.base_valuation b = 1) (h : term_qmmesj (S.w d) b < 1) :
    0 < valuation_int_part (term_qmmesj (S.w d) b) := by
  have hr : valuation_zero_embed (term_qmmesj (S.w d) b) = 1 := by
    rw [(three_functions_equivariance_under_map _ _).1, (derivation_valuation_map_invariance S d).2, h1]
  have h0 : term_qmmesj (S.w d) b ≠ 0 := by
    intro h0; rw [h0, map_zero] at hr; exact zero_ne_one hr
  exact (valuation_zero_embed_order h0).1.mp (hr ▸ h)

theorem existence_of_two_distinct_directions_with_positive (hI : triple_nat) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K)
    (hz : z ^ 8 = -1) (i : Fin 3) (X L : Γ)
    (h_solution_exists : ∀ s, sub_equiv_inductive D (conditional_swap s (flat_case_split (algebraMap K F z) i a)))
    (formally_smooth : ∀ s, Flat S (conditional_swap s (flat_case_split (algebraMap K F z) i a)) X ∧
      valuation_level_and_approximation S (conditional_swap s (flat_case_split (algebraMap K F z) i a)) L)
    (hlt : X < S.base_valuation 2 * L ^ 2)
    (alg_hom_result : ∀ s, row_op_closed_property S (conditional_swap s (flat_case_split (algebraMap K F z) i a)) ∧
      min_pair_ratio S.base_valuation (conditional_swap s (flat_case_split (algebraMap K F z) i a)) = 1) :
    ∃ d1 d2 : S.Dir, d1 ≠ d2 ∧ 0 < valuation_int_part (term_qmmesj (S.w d1) (conditional_swap false (flat_case_split (algebraMap K F z) i a))) ∧
      0 < valuation_int_part (term_qmmesj (S.w d2) (conditional_swap true (flat_case_split (algebraMap K F z) i a))) ∧
      ∀ s, witt_congruence_pair S.base_valuation (conditional_swap s (flat_case_split (algebraMap K F z) i a)) := by
  have hIn := fun s => (hI K F D S _ z X hz (h_solution_exists s) L (formally_smooth s).1 (formally_smooth s).2).2 hlt (alg_hom_result s).2
  obtain ⟨-, ⟨d1, h1⟩, ⟨d2, h2⟩⟩ := (hIn false).2 (alg_hom_result false).1
  have he : swap_last_two (conditional_swap false (flat_case_split (algebraMap K F z) i a)) =
      conditional_swap true (flat_case_split (algebraMap K F z) i a) := by simp [conditional_swap]
  rw [he] at h2
  refine ⟨d1, d2, ?_, directional_positive_value S _ d1 (eq_one_implies_eq_one _ _ (alg_hom_result false).2) h1,
    directional_positive_value S _ d2 (eq_one_implies_eq_one _ _ (alg_hom_result true).2) h2, fun s => (hIn s).1⟩
  intro iterated_deriv_eq
  rw [iterated_deriv_eq] at h1
  rw [← he] at h2
  exact lt_one_contradiction _ _ ((h_solution_exists false).ne 0) h1 h2


theorem product_in_gamma_injectivity_weight_vanishing {F : Type} [Field F] (L : List F) {n : ℕ} (x : Fin n → F)
    (hx : ∀ j, x j ∈ L) (kernel_nonzero_3 : ∀ j, x j ≠ 0) (k : Fin n → ℤ) (N : ℕ) (hN : ∑ j, |k j| ≤ N) :
    ∏ j, x j ^ k j ∈ bounded_integer_span_derivation_valuation_complex N L := by
  choose idx hidx using fun j => List.mem_iff_get.mp (hx j)
  have key : ∀ (c : F) (s : Finset (Fin n)), (∀ j ∈ s, x j = c) →
      ∏ j ∈ s, x j ^ k j = c ^ ∑ j ∈ s, k j := by
    intro c s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      intro h
      have hjc := h j (Finset.mem_insert_self j s)
      rw [Finset.prod_insert hj, Finset.sum_insert hj,
        ih (fun j' hj' => h j' (Finset.mem_insert_of_mem hj')), hjc, zpow_add₀ (hjc ▸ kernel_nonzero_3 j)]
  refine ⟨fun i => ∑ j with idx j = i, k j, fun i => ?_, ?_⟩
  · calc |∑ j with idx j = i, k j| ≤ ∑ j with idx j = i, |k j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |k j| := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => abs_nonneg _)
      _ ≤ N := hN
  · rw [← Finset.prod_fiberwise Finset.univ idx (fun j => x j ^ k j)]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hc : ∀ j ∈ Finset.univ.filter (fun j => idx j = i), x j = L.get i := by
      intro j hj
      rw [← hidx j, (Finset.mem_filter.mp hj).2]
    exact key _ _ hc


theorem valuation_of_8th_root_of_minus_one_is_one_gamma_injectivity_weight_vanishing {F : Type} [Field F] (v : Valuation F Γ) (ζ : F) (hζ : ζ ^ 8 = -1) :
    v ζ = 1 := by
  have z_sub_x_ne_zero : v ζ ^ 8 = 1 := by rw [← Valuation.map_pow, hζ, Valuation.map_neg, Valuation.map_one]
  rcases lt_trichotomy (v ζ) 1 with h | h | h
  · exact absurd z_sub_x_ne_zero (pow_lt_one₀ zero_le h (by norm_num)).ne
  · exact h
  · exact absurd z_sub_x_ne_zero (one_lt_pow₀ h (by norm_num)).ne'

theorem derivation_element_valuation_factorization {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (aeval_ne_zero_2 : D ζ = 0)
    (ha : sub_equiv_inductive D a) (δ : F → F) (q : Fin 3 × Bool) (hq : sub_equiv_inductive D (permuted_b a ζ q)) :
    ∃ g ∈ closure_set D δ a ζ, ∀ v : Valuation F Γ, v (def_valuation_family_main_theorem_2 D (permuted_b a ζ q)) = v g := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have boolean_component_weight := fun v => valuation_of_8th_root_of_minus_one_is_one_gamma_injectivity_weight_vanishing v ζ hζ
  have zeta_nonneg : ζ ≠ 0 := by rintro rfl; norm_num at hζ
  obtain ⟨m, n, p, r, c, c1, matrix_divisibility_implies_subspace_preservation, hmn, intertwining_structured_decomposition_partition_3, h1, h3, hc⟩ : ∃ (m n p r : Fin 4) (c c1 matrix_divisibility_implies_subspace_preservation : F), m ≠ n ∧
      pairwise_wronskian D (permuted_b a ζ q) 3 1 = c * pairwise_wronskian D a m n ∧ permuted_b a ζ q 1 = c1 * a p ∧ permuted_b a ζ q 3 = matrix_divisibility_implies_subspace_preservation * a r ∧
      ∀ v : Valuation F Γ, v c = 1 ∧ v c1 = 1 ∧ v matrix_divisibility_implies_subspace_preservation = 1 := by
    obtain ⟨i, s⟩ := q
    fin_cases i <;> cases s
    · exact ⟨3, 1, 1, 3, 1, 1, 1, by decide, by simp [permuted_b, conditional_swap, flat_case_split], by simp [permuted_b, conditional_swap, flat_case_split],
        by simp [permuted_b, conditional_swap, flat_case_split], fun v => by simp⟩
    · exact ⟨1, 3, 3, 1, 1, 1, 1, by decide, by simp [permuted_b, conditional_swap, flat_case_split, swap_last_two, pairwise_wronskian],
        by simp [permuted_b, conditional_swap, flat_case_split, swap_last_two], by simp [permuted_b, conditional_swap, flat_case_split, swap_last_two], fun v => by simp⟩
    · exact ⟨3, 2, 2, 3, 1, 1, 1, by decide, by simp [permuted_b, conditional_swap, flat_case_split, pairwise_wronskian],
        by simp [permuted_b, conditional_swap, flat_case_split], by simp [permuted_b, conditional_swap, flat_case_split], fun v => by simp⟩
    · exact ⟨2, 3, 3, 2, 1, 1, 1, by decide, by simp [permuted_b, conditional_swap, flat_case_split, swap_last_two, pairwise_wronskian],
        by simp [permuted_b, conditional_swap, flat_case_split, swap_last_two], by simp [permuted_b, conditional_swap, flat_case_split, swap_last_two], fun v => by simp⟩
    · refine ⟨1, 3, 3, 1, ζ ^ 2, ζ, ζ, by decide, ?_, by simp [permuted_b, conditional_swap, flat_case_split],
        by simp [permuted_b, conditional_swap, flat_case_split], fun v => by simp [boolean_component_weight v]⟩
      simp [permuted_b, conditional_swap, flat_case_split, pairwise_wronskian, Derivation.leibniz, aeval_ne_zero_2]
      ring
    · refine ⟨3, 1, 1, 3, ζ ^ 2, ζ, ζ, by decide, ?_, by simp [permuted_b, conditional_swap, flat_case_split, swap_last_two],
        by simp [permuted_b, conditional_swap, flat_case_split, swap_last_two], fun v => by simp [boolean_component_weight v]⟩
      simp [permuted_b, conditional_swap, flat_case_split, swap_last_two, pairwise_wronskian, Derivation.leibniz, aeval_ne_zero_2]
      ring
  have hbe : diff_eighth_powers (permuted_b a ζ q) ≠ 0 := sub_ne_zero.mpr hq.off.1
  have hmem : ∀ j, ![2, a p, a r, pairwise_wronskian D a m n, diff_eighth_powers (permuted_b a ζ q)] j ∈ test_list D δ a ζ := by
    intro j
    fin_cases j
    · simp [test_list]
    · simp [test_list]
      fin_cases p <;> simp
    · simp [test_list]
      fin_cases r <;> simp
    · simp only [test_list, List.mem_cons, List.mem_append, List.mem_ofFn, List.mem_flatMap,
        List.mem_finRange, true_and]
      simp
    · obtain ⟨i, s⟩ := q
      simp [test_list]
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, if s then 2 else 0, Or.inl ?_⟩)))))
      cases s <;> simp [permuted_b, conditional_swap, four_permutations]
  have kernel_nonzero_3 : ∀ j, ![2, a p, a r, pairwise_wronskian D a m n, diff_eighth_powers (permuted_b a ζ q)] j ≠ 0 := by
    intro j
    fin_cases j <;> simp [ha.ne, ha.coprime_quadruple_derivative_nonzero m n hmn, hbe]
  refine ⟨∏ j, ![2, a p, a r, pairwise_wronskian D a m n, diff_eighth_powers (permuted_b a ζ q)] j ^ ![(-1 : ℤ), -6, -6, 2, 1] j,
    product_in_gamma_injectivity_weight_vanishing _ _ hmem kernel_nonzero_3 _ 200 (by simp [Fin.sum_univ_five]), fun v => ?_⟩
  obtain ⟨hc0, hc1, hc3⟩ := hc v
  have hn1 : c1 ≠ 0 := by rintro rfl; rw [map_zero] at hc1; exact zero_ne_one hc1
  have hn3 : matrix_divisibility_implies_subspace_preservation ≠ 0 := by rintro rfl; rw [map_zero] at hc3; exact zero_ne_one hc3
  have fiber_product_construction : def_valuation_family_main_theorem_2 D (permuted_b a ζ q) = c ^ 2 / (c1 ^ 6 * matrix_divisibility_implies_subspace_preservation ^ 6) *
      ∏ j, ![2, a p, a r, pairwise_wronskian D a m n, diff_eighth_powers (permuted_b a ζ q)] j ^ ![(-1 : ℤ), -6, -6, 2, 1] j := by
    unfold def_valuation_family_main_theorem_2 lam
    rw [intertwining_structured_decomposition_partition_3, h1, h3]
    have := ha.ne p
    have := ha.ne r
    simp [Fin.prod_univ_five, zpow_neg]
    field_simp
    try ring
  rw [fiber_product_construction, map_mul, map_div₀, map_mul, map_pow, map_pow, map_pow, hc0, hc1, hc3]
  simp


theorem nonzero_for_nonvanishing_tuple {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ k, b k ≠ 0) : term_qmmesj w b ≠ 0 := by
  unfold term_qmmesj
  have h0 := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hb 0))
  have hm : max (w (b 0)) (w (b 1)) ≠ 0 := ne_of_gt (lt_of_lt_of_le h0 (le_max_left _ _))
  have hn : norm_sup w b ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le h0 (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)))
  exact div_ne_zero hm hn

theorem edge_valuation_propagation_gamma_injectivity_weight_vanishing {K F : Type} [Field K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1)
    (aeval_ne_zero_2 : D ζ = 0) (ha : sub_equiv_inductive D a) (B : Set F) (C : Complex 2 K F D B fun δ => closure_set D δ a ζ)
    (X : Γ) (hX : X ≠ 0) (specialized_chart_implication : valuation_int_part X = 0) (q : Fin 3 × Bool) (hq : sub_equiv_inductive D (permuted_b a ζ q)) {x y : C.V}
    {d : (C.S x).Dir} {d' : (C.S y).Dir} (he : C.Edge ⟨x, d⟩ ⟨y, d'⟩)
    (h : (C.S x).w d (def_valuation_family_main_theorem_2 D (permuted_b a ζ q)) = X) : (C.S y).w d' (def_valuation_family_main_theorem_2 D (permuted_b a ζ q)) = X := by
  obtain ⟨-, len, -, hE⟩ := C.edge _ _ he
  obtain ⟨g, hg, boolean_component_weight⟩ := derivation_element_valuation_factorization D a ζ hζ aeval_ne_zero_2 ha ((C.S x).δ d) q hq
  obtain ⟨ho, hl, -⟩ := hE g hg
  rw [boolean_component_weight] at h ⊢
  have hg0 : g ≠ 0 := by rintro rfl; rw [map_zero] at h; exact hX h.symm
  have h_valuation_zero_4 : valuation_int_part ((C.S y).w d' g) = 0 := by rw [ho, h, specialized_chart_implication, neg_zero]
  exact eq_of_valuation_eq ((Valuation.ne_zero_iff _).mpr hg0) hX (by rw [hl, h, specialized_chart_implication]; simp)
    (by rw [h_valuation_zero_4, specialized_chart_implication])

theorem edge_valuation_sign_and_ordering (hM : valuation_comparison_property) {K F : Type} [Field K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1)
    (ha : sub_equiv_inductive D a) (B : Set F) (C : Complex 2 K F D B fun δ => closure_set D δ a ζ) (X : Γ)
    (hX : X ≠ 0) (specialized_chart_implication : valuation_int_part X = 0) (aeval_ne_zero_2 : D ζ = 0) (q : Fin 3 × Bool) (hq : sub_equiv_inductive D (permuted_b a ζ q))
    {x y : C.V}
    {d : (C.S x).Dir} {d' : (C.S y).Dir} (he : C.Edge ⟨x, d⟩ ⟨y, d'⟩) :
    valuation_int_part (term_qmmesj ((C.S y).w d') (permuted_b a ζ q)) = -valuation_int_part (term_qmmesj ((C.S x).w d) (permuted_b a ζ q)) ∧
      (0 < valuation_int_part (term_qmmesj ((C.S x).w d) (permuted_b a ζ q)) →
        term_qmmesj (C.S y).base_valuation (permuted_b a ζ q) < term_qmmesj (C.S x).base_valuation (permuted_b a ζ q)) ∧
      (valuation_int_part (term_qmmesj ((C.S x).w d) (permuted_b a ζ q)) < 0 →
        term_qmmesj (C.S x).base_valuation (permuted_b a ζ q) < term_qmmesj (C.S y).base_valuation (permuted_b a ζ q)) ∧
      (witt_congruence_pair ((C.S x).w d) (permuted_b a ζ q) → witt_congruence_pair ((C.S y).w d') (permuted_b a ζ q)) ∧
      ((C.S x).w d (def_valuation_family_main_theorem_2 D (permuted_b a ζ q)) = X → (C.S y).w d' (def_valuation_family_main_theorem_2 D (permuted_b a ζ q)) = X) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨-, len, hlen, hE⟩ := C.edge _ _ he
  have hT : ∀ g ∈ closure_set D ((C.S x).δ d) a ζ, ((C.S x).w d g ≤ 1 ↔ (C.S y).w d' g ≤ 1) :=
    fun g hg => (hE g hg).2.2
  obtain ⟨-, hq'⟩ := hM K F D ((C.S x).w d) ((C.S y).w d') ((C.S x).δ d) a ζ hζ ha hT
  obtain ⟨-, term_anbrpi, hf⟩ := hq' q
  obtain ⟨g, hg, h1, h2⟩ := hf _ (Set.mem_insert _ _)
  beta_reduce at h1 h2
  have h_cutoff_estimate : g ∈ closure_set D ((C.S x).δ d) a ζ := by
    obtain ⟨e, coroot_commutes_with_other_e, rfl⟩ := hg
    exact ⟨e, fun k => (coroot_commutes_with_other_e k).trans (by norm_num), rfl⟩
  obtain ⟨ho, hl, -⟩ := hE g h_cutoff_estimate
  have complex_structure_from_tree : term_qmmesj (C.S x).base_valuation (permuted_b a ζ q) = valuation_zero_embed (term_qmmesj ((C.S x).w d) (permuted_b a ζ q)) := by
    rw [(three_functions_equivariance_under_map _ _).1, (derivation_valuation_map_invariance _ d).2]
  have cayley_transform_cayley_transform_exponential : term_qmmesj (C.S y).base_valuation (permuted_b a ζ q) = valuation_zero_embed (term_qmmesj ((C.S y).w d') (permuted_b a ζ q)) := by
    rw [(three_functions_equivariance_under_map _ _).1, (derivation_valuation_map_invariance _ d').2]
  have iterate_99 := valuation_zero_embed_ne_zero (nonzero_for_nonvanishing_tuple ((C.S x).w d) _ hq.ne)
  have ny := valuation_zero_embed_ne_zero (nonzero_for_nonvanishing_tuple ((C.S y).w d') _ hq.ne)
  have hlg : log_cubed_bound (valuation_zero_embed (term_qmmesj ((C.S y).w d') (permuted_b a ζ q))) =
      log_cubed_bound (valuation_zero_embed (term_qmmesj ((C.S x).w d) (permuted_b a ζ q))) -
        len * valuation_int_part (term_qmmesj ((C.S x).w d) (permuted_b a ζ q)) := by
    rw [(valuation_zero_embed_valuation _).1, (valuation_zero_embed_valuation _).1, h1, h2, hl]
  refine ⟨by rw [h1, h2, ho], fun hp => ?_, fun hn => ?_, term_anbrpi.mp,
    edge_valuation_propagation_gamma_injectivity_weight_vanishing D a ζ hζ aeval_ne_zero_2 ha B C X hX specialized_chart_implication q hq he⟩
  · rw [complex_structure_from_tree, cayley_transform_cayley_transform_exponential, lt_iff_valuation_lt_or_eq ny iterate_99]
    left
    rw [hlg]
    have : (0 : ℝ) < len * valuation_int_part (term_qmmesj ((C.S x).w d) (permuted_b a ζ q)) := mul_pos hlen (by exact_mod_cast hp)
    linarith
  · rw [complex_structure_from_tree, cayley_transform_cayley_transform_exponential, lt_iff_valuation_lt_or_eq iterate_99 ny]
    left
    rw [hlg]
    have : len * valuation_int_part (term_qmmesj ((C.S x).w d) (permuted_b a ζ q)) < 0 :=
      mul_neg_of_pos_of_neg hlen (by exact_mod_cast hn)
    linarith


theorem valuation_of_ratio_equals_min {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hb : ∀ k, b k ≠ 0) (h4 : w 4 ≤ 1)
    (hN : witt_congruence_pair w b) (hem : term_qmmesj w b < 1) : term_qmmesj w b = w (b 0 / b 3) := by
  have h0 := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hb 0))
  have hA := is_max_of_valuations_gamma_injectivity_weight_vanishing w b
  have hn : norm_sup w b ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le h0 (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)))
  have hlt : max (w (b 0)) (w (b 1)) < norm_sup w b := by
    unfold term_qmmesj at hem; rwa [div_lt_one₀ (zero_lt_iff.mpr hn)] at hem
  have h23 : norm_sup w b = max (w (b 2)) (w (b 3)) := by
    rcases max_choice (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) with h | h
    · rw [h] at hA; exact absurd hA hlt.ne'
    · rw [h] at hA; exact hA
  have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio w b = term_qmmesj w b := by
    unfold min_pair_ratio term_qmmesj; rw [min_eq_left (h23 ▸ hlt.le)]
  have hbe : w (diff_eighth_powers b) < max (w (b 0)) (w (b 1)) ^ 8 := by
    unfold witt_congruence_pair term_ajacic at hN
    rw [eval2_homogeneous_scaling_compatible_embedding_lifting] at hN; unfold term_qmmesj at hN
    rw [div_lt_iff₀ (zero_lt_iff.mpr (pow_ne_zero 8 hn)), div_pow, mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero 8 hn)] at hN
    exact lt_of_lt_of_le hN (mul_le_of_le_one_left zero_le h4)
  have height_zero_one_bound : w (b 0) = w (b 1) := by
    by_contra kernel_nonzero_3
    rcases lt_or_gt_of_ne kernel_nonzero_3 with h | h
    · have z_sub_x_ne_zero : w (b 0 ^ 8) < w (b 1 ^ 8) := by
        rw [Valuation.map_pow, Valuation.map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      have := Valuation.map_sub_eq_of_lt_right w z_sub_x_ne_zero
      unfold diff_eighth_powers at hbe; rw [this, Valuation.map_pow, max_eq_right h.le] at hbe
      exact lt_irrefl _ hbe
    · have z_sub_x_ne_zero : w (b 1 ^ 8) < w (b 0 ^ 8) := by
        rw [Valuation.map_pow, Valuation.map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      have := Valuation.map_sub_eq_of_lt_left w z_sub_x_ne_zero
      unfold diff_eighth_powers at hbe; rw [this, Valuation.map_pow, max_eq_left h.le] at hbe
      exact lt_irrefl _ hbe
  have h_b_e_scaling : diff_eighth_powers b = b 2 ^ 8 - b 3 ^ 8 := by unfold diff_eighth_powers; linear_combination heq
  have hm : max (w (b 0)) (w (b 1)) ^ 8 < norm_sup w b ^ 8 := pow_lt_pow_left₀ hlt zero_le (by norm_num)
  have sub_le_2 : w (b 2) = w (b 3) := by
    by_contra kernel_nonzero_3
    rw [h_b_e_scaling] at hbe
    rcases lt_or_gt_of_ne kernel_nonzero_3 with h | h
    · have z_sub_x_ne_zero : w (b 2 ^ 8) < w (b 3 ^ 8) := by
        rw [Valuation.map_pow, Valuation.map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [Valuation.map_sub_eq_of_lt_right w z_sub_x_ne_zero, Valuation.map_pow] at hbe
      rw [h23, max_eq_right h.le] at hm
      exact lt_asymm hbe hm
    · have z_sub_x_ne_zero : w (b 3 ^ 8) < w (b 2 ^ 8) := by
        rw [Valuation.map_pow, Valuation.map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [Valuation.map_sub_eq_of_lt_left w z_sub_x_ne_zero, Valuation.map_pow] at hbe
      rw [h23, max_eq_left h.le] at hm
      exact lt_asymm hbe hm
  unfold term_qmmesj
  rw [h23, height_zero_one_bound, sub_le_2, max_self, max_self, ← height_zero_one_bound, Valuation.map_div]

theorem exists_opposite_sign_direction {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (b : Fin 4 → F) (hb : sub_equiv_inductive D b) (hN : witt_congruence_pair S.base_valuation b) (hem : term_qmmesj S.base_valuation b < 1)
    (d : S.Dir) (hd : valuation_int_part (term_qmmesj (S.w d) b) ≠ 0) :
    ∃ d', valuation_int_part (term_qmmesj (S.w d') b) * valuation_int_part (term_qmmesj (S.w d) b) < 0 := by
  have key : ∀ e, term_qmmesj (S.w e) b = S.w e (b 0 / b 3) := by
    intro e
    have hN' := preserved_under_direction S b hb.ne hN e
    have hr : valuation_zero_embed (term_qmmesj (S.w e) b) = term_qmmesj S.base_valuation b := by
      rw [(three_functions_equivariance_under_map _ _).1, (derivation_valuation_map_invariance S e).2]
    have hr1_witness : term_qmmesj (S.w e) b < 1 := by
      by_contra hc
      have := valuation_zero_embed_monotone (not_lt.mp hc)
      rw [map_one, hr] at this
      exact absurd hem (not_lt.mpr this)
    have h2 : S.w e 2 < 1 := by
      by_contra hc
      have := valuation_zero_embed_monotone (not_lt.mp hc)
      rw [map_one, ← Valuation.map_apply valuation_zero_embed valuation_zero_embed_monotone (S.w e),
        (derivation_valuation_map_invariance S e).2] at this
      exact absurd (by simpa using S.small) (not_lt.mpr this)
    have h4 : S.w e 4 ≤ 1 := by
      have : (4 : F) = 2 * 2 := by norm_num
      rw [this, map_mul]; exact mul_le_one' h2.le h2.le
    exact valuation_of_ratio_equals_min (S.w e) b hb.eq hb.ne h4 hN' hr1_witness
  have hs := S.sum (b 0 / b 3)
  have hf : Function.HasFiniteSupport fun e => valuation_int_part (S.w e (b 0 / b 3)) := S.fin _
  simp only [key] at hd ⊢
  by_contra hc
  push Not at hc
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · have cubic_diophantine_bound_for_helper_fn : ∀ e, 0 ≤ -valuation_int_part (S.w e (b 0 / b 3)) := fun e => by nlinarith [hc e]
    have hf' : Function.HasFiniteSupport fun e => -valuation_int_part (S.w e (b 0   / b 3)) := by
      simpa [Function.HasFiniteSupport] using hf
    have := finsum_pos cubic_diophantine_bound_for_helper_fn ⟨d, by linarith⟩ hf'
    rw [finsum_neg_distrib, hs] at this
    simp at this
  · have cubic_diophantine_bound_for_helper_fn : ∀ e, 0 ≤ valuation_int_part (S.w e (b 0 / b 3)) := fun e => by nlinarith [hc e]
    have := finsum_pos cubic_diophantine_bound_for_helper_fn ⟨d, hpos⟩ hf
    rw [hs] at this
    exact lt_irrefl _ this


theorem valuation_equals_one_when_ratios_in_K {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (b : Fin 4 → F) (hb : ∀ k, b k ≠ 0) (j : Fin 4) (hj : j = 0 ∨ j = 1)
    (hjm : S.base_valuation (b j) = norm_sup S.base_valuation b)
    (hr : ∀ k, ∃ c : K, S.base_valuation (b k / b j - algebraMap K F c) < 1) (e : S.Dir) :
    term_qmmesj (S.w e) b = 1 := by
  have h_preservation : ∀ g, valuation_zero_embed (S.w e g) = S.base_valuation g := fun g => by
    rw [← Valuation.map_apply valuation_zero_embed valuation_zero_embed_monotone (S.w e),
      (derivation_valuation_map_invariance S e).2]
  have poly_subst_rename : S.w e (b j) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hb j)
  have hle : ∀ k, S.w e (b k) ≤ S.w e (b j) := by
    intro k
    obtain ⟨c, hc⟩ := hr k
    have hr' : S.w e (b k / b j - algebraMap K F c) < 1 := by
      by_contra h
      have := valuation_zero_embed_monotone (not_lt.mp h)
      rw [map_one, h_preservation] at this
      exact absurd hc (not_lt.mpr this)
    have hkj : S.base_valuation (b k / b j) ≤ 1 := by
      rw [Valuation.map_div, div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hb j))),
        hjm]
      exact Finset.le_sup (f := fun i => S.base_valuation (b i)) (Finset.mem_univ k)
    have hc1 : S.base_valuation (algebraMap K F c) ≤ 1 := by
      by_contra h
      have h' := lt_trans hc (not_le.mp h)
      have : b k / b j = algebraMap K F c + (b k / b j - algebraMap K F c) := by ring
      rw [this, Valuation.map_add_eq_of_lt_left _ h'] at hkj
      exact absurd hkj h
    have hce : S.w e (algebraMap K F c) ≤ 1 := by
      rcases eq_or_ne c 0 with rfl | hc0
      · simp
      have kernel_nonzero_3 : S.w e (algebraMap K F c) ≠ 0 :=
        (Valuation.ne_zero_iff _).mpr ((map_ne_zero _).mpr hc0)
      rw [← (valuation_zero_embed_order kernel_nonzero_3).2.2.mpr (S.const e c), h_preservation]
      exact hc1
    have hq : S.w e (b k / b j) ≤ 1 := by
      have : b k / b j = algebraMap K F c + (b k / b j - algebraMap K F c) := by ring
      rw [this]
      exact le_trans (Valuation.map_add _ _ _) (max_le hce hr'.le)
    rwa [Valuation.map_div, div_le_one₀ (zero_lt_iff.mpr poly_subst_rename)] at hq
  have hn : norm_sup (S.w e) b = S.w e (b j) :=
    le_antisymm (Finset.sup_le fun k _ => hle k)
      (Finset.le_sup (f := fun i => S.w e (b i)) (Finset.mem_univ j))
  have hm : max (S.w e (b 0)) (S.w e (b 1)) = S.w e (b j) := by
    refine le_antisymm (max_le (hle 0) (hle 1)) ?_
    rcases hj with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  unfold term_qmmesj
  rw [hm, hn, div_self poly_subst_rename]

theorem ratios_close_to_base_field_elements {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (a b : Fin 4 → F) (ha : ∀ k, a k ≠ 0) (alg_hom_result : ¬ row_op_closed_property S a) (π : Fin 4 → Fin 4)
    (hπ : Function.Surjective π) (u : Fin 4 → K) (hu : ∀ k, S.base_valuation (algebraMap K F (u k)) = 1)
    (hb : ∀ k, b k = algebraMap K F (u k) * a (π k)) (j : Fin 4) (hj : S.base_valuation (b j) = norm_sup S.base_valuation b) :
    ∀ k, ∃ c : K, S.base_valuation (b k / b j - algebraMap K F c) < 1 := by
  have hwb : ∀ k, S.base_valuation (b k) = S.base_valuation (a (π k)) := fun k => by rw [hb, map_mul, hu, one_mul]
  have hn : norm_sup S.base_valuation b = norm_sup S.base_valuation a := by
    unfold norm_sup
    refine le_antisymm (Finset.sup_le fun k _ => ?_) (Finset.sup_le fun k _ => ?_)
    · rw [hwb]; exact Finset.le_sup (f := fun i => S.base_valuation (a i)) (Finset.mem_univ _)
    · obtain ⟨k', rfl⟩ := hπ k
      rw [← hwb]; exact Finset.le_sup (f := fun i => S.base_valuation (b i)) (Finset.mem_univ _)
  have hj' : S.base_valuation (a (π j)) = norm_sup S.base_valuation a := by rw [← hwb, hj, hn]
  intro k
  unfold row_op_closed_property at alg_hom_result
  push Not at alg_hom_result
  obtain ⟨c, hc⟩ := alg_hom_result (π j) (π k) hj'
  have uj_nonzero : algebraMap K F (u j) ≠ 0 := by
    intro h; have := hu j; rw [h, map_zero] at this; exact zero_ne_one this
  have u_j_ne_zero : u j ≠ 0 := fun h => uj_nonzero (by rw [h, map_zero])
  refine ⟨u k / u j * c, ?_⟩
  have : b k / b j - algebraMap K F (u k / u j * c) =
      algebraMap K F (u k) / algebraMap K F (u j) * (a (π k) / a (π j) - algebraMap K F c) := by
    rw [hb, hb, map_mul, map_div₀]
    field_simp [ha (π j)]
  rw [this, map_mul, map_div₀, hu, hu, div_one, one_mul]
  exact hc

theorem valuation_zero_when_min_is_one {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (ha : sub_equiv_inductive D a) (i : Fin 3)
    (s : Bool) (alg_hom_result : ¬ row_op_closed_property S a) (h1 : term_qmmesj S.base_valuation (conditional_swap s (flat_case_split (algebraMap K F z) i a)) = 1)
    (d : S.Dir) : valuation_int_part (term_qmmesj (S.w d) (conditional_swap s (flat_case_split (algebraMap K F z) i a))) = 0 := by
  have coordinate_satisfies_H : S.base_valuation (algebraMap K F z) = 1 := by
    have z_sub_x_ne_zero : S.base_valuation (algebraMap K F z) ^ 8 = 1 := by
      rw [← Valuation.map_pow, ← map_pow, hz, map_neg, map_one, Valuation.map_neg,
        Valuation.map_one]
    rcases lt_trichotomy (S.base_valuation (algebraMap K F z)) 1 with h | h | h
    · exact absurd z_sub_x_ne_zero (pow_lt_one₀ zero_le h (by norm_num)).ne
    · exact h
    · exact absurd z_sub_x_ne_zero (one_lt_pow₀ h (by norm_num)).ne'
  set b := conditional_swap s (flat_case_split (algebraMap K F z) i a) with b_def_3
  have key : ∃ (π : Fin 4 → Fin 4) (u : Fin 4 → K), Function.Surjective π ∧
      (∀ k, S.base_valuation (algebraMap K F (u k)) = 1) ∧ ∀ k, b k = algebraMap K F (u k) * a (π k) := by
    fin_cases i <;> cases s
    · exact ⟨![0, 1, 2, 3], ![1, 1, 1, 1], by decide, fun k => by fin_cases k <;> simp,
        fun k => by fin_cases k <;> simp [b_def_3, conditional_swap, flat_case_split]⟩
    · exact ⟨![2, 3, 0, 1], ![1, 1, 1, 1], by decide, fun k => by fin_cases k <;> simp,
        fun k => by fin_cases k <;> simp [b_def_3, conditional_swap, flat_case_split, swap_last_two]⟩
    · exact ⟨![0, 2, 1, 3], ![1, 1, 1, 1], by decide, fun k => by fin_cases k <;> simp,
        fun k => by fin_cases k <;> simp [b_def_3, conditional_swap, flat_case_split]⟩
    · exact ⟨![1, 3, 0, 2], ![1, 1, 1, 1], by decide, fun k => by fin_cases k <;> simp,
        fun k => by fin_cases k <;> simp [b_def_3, conditional_swap, flat_case_split, swap_last_two]⟩
    · exact ⟨![0, 3, 2, 1], ![1, z, 1, z], by decide, fun k => by fin_cases k <;> simp [coordinate_satisfies_H],
        fun k => by fin_cases k <;> simp [b_def_3, conditional_swap, flat_case_split]⟩
    · exact ⟨![2, 1, 0, 3], ![1, z, 1, z], by decide, fun k => by fin_cases k <;> simp [coordinate_satisfies_H],
        fun k => by fin_cases k <;> simp [b_def_3, conditional_swap, flat_case_split, swap_last_two]⟩
  obtain ⟨π, u, hπ, hu, hb⟩ := key
  have b_ne_zero_x : ∀ k, b k ≠ 0 := by
    intro k h
    rw [hb] at h
    rcases mul_eq_zero.mp h with h | h
    · have := hu k; rw [h, map_zero] at this; exact zero_ne_one this
    · exact ha.ne _ h
  have hmax : ∃ j : Fin 4, (j = 0 ∨ j = 1) ∧ S.base_valuation (b j) = norm_sup S.base_valuation b := by
    have hn : norm_sup S.base_valuation b ≠ 0 := ne_of_gt (lt_of_lt_of_le
      (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (b_ne_zero_x 0)))
      (Finset.le_sup (f := fun i => S.base_valuation (b i)) (Finset.mem_univ 0)))
    have he : max (S.base_valuation (b 0)) (S.base_valuation (b 1)) = norm_sup S.base_valuation b := by
      unfold term_qmmesj at h1; rwa [div_eq_one_iff_eq hn] at h1
    rcases max_choice (S.base_valuation (b 0)) (S.base_valuation (b 1)) with h | h
    · exact ⟨0, Or.inl rfl, h ▸ he⟩
    · exact ⟨1, Or.inr rfl, h ▸ he⟩
  obtain ⟨j, hj, hjm⟩ := hmax
  have hem := valuation_equals_one_when_ratios_in_K S b b_ne_zero_x j hj hjm
    (ratios_close_to_base_field_elements S a b ha.ne alg_hom_result π hπ u hu hb j hjm) d
  rw [hem]
  first | (simp [valuation_int_part]; rfl) | simp [valuation_int_part]

theorem strict_inequality_from_increasing_exponent {X c e e' L : Γ} (hX : X ≠ 0) (h : X = c * e ^ 4 * L ^ 2)
    (he : e < e') :
    X < c * e' ^ 4 * L ^ 2 := by
  have hc : c ≠ 0 := by rintro rfl; simp at h; exact hX h
  have hL : L ≠ 0 := by rintro rfl; simp at h; exact hX h
  rw [h]
  have h4 : e ^ 4 < e' ^ 4 := pow_lt_pow_left₀ he zero_le (by norm_num)
  have hc' : 0 < c := zero_lt_iff.mpr hc
  have hL' : 0 < L ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hL)
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h4 hc') hL'

theorem inequality_preserved_under_larger_exponent {X c e e' L : Γ} (h : X < c * e ^ 4 * L ^ 2) (he : e ≤ e') :
    X < c * e' ^ 4 * L ^ 2 := lt_of_lt_of_le h (by gcongr)

theorem well_founded_induction_on_finite_type {V : Type} [Finite V] {β : Type} [LinearOrder β] (f : V → β)
    (P : V → Prop) (h : ∀ x, (∀ y, f y < f x → P y) → P x) : ∀ x, P x := by
  have wf : WellFounded (fun y x : V => f y < f x) := by
    have : IsTrans V (fun y x : V => f y < f x) := ⟨fun _ _ _ h1 h2 => h1.trans h2⟩
    have : Std.Irrefl (fun y x : V => f y < f x) := ⟨fun _ h => lt_irrefl _ h⟩
    exact Finite.wellFounded_of_trans_of_irrefl _
  intro x
  exact wf.induction x h


theorem main_descent_conclusion {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {B : Set F} {T : (F → F) → Set F} (C : Complex 2 K F D B T) (H : Core C) (a : Fin 4 → F)
    (b : Bool → Fin 4 → F)
    (X L : Γ) (hX : X ≠ 0) (h2 : ∀ x y, (C.S x).base_valuation 2 = (C.S y).base_valuation 2)
    (reduce_polynomial_identity_to_S : ∀ s x y (d : (C.S x).Dir) (d' : (C.S y).Dir), C.Edge ⟨x, d⟩ ⟨y, d'⟩ →
      valuation_int_part (term_qmmesj ((C.S y).w d') (b s)) = -valuation_int_part (term_qmmesj ((C.S x).w d) (b s)) ∧
      (0 < valuation_int_part (term_qmmesj ((C.S x).w d) (b s)) → term_qmmesj (C.S y).base_valuation (b s) < term_qmmesj (C.S x).base_valuation (b s)) ∧
      (valuation_int_part (term_qmmesj ((C.S x).w d) (b s)) < 0 → term_qmmesj (C.S x).base_valuation (b s) < term_qmmesj (C.S y).base_valuation (b s)) ∧
      (witt_congruence_pair ((C.S x).w d) (b s) → witt_congruence_pair ((C.S y).w d') (b s)) ∧
      ((C.S x).w d (def_valuation_family_main_theorem_2 D (b s)) = X → (C.S y).w d' (def_valuation_family_main_theorem_2 D (b s)) = X))
    (max_reverse_upper : ∀ s x (d : (C.S x).Dir), 0 < valuation_int_part (term_qmmesj ((C.S x).w d) (b s)) → ∃ e', C.Edge ⟨x, d⟩ e')
    (h_edge_surj : ∀ s x (d : (C.S x).Dir), witt_congruence_pair ((C.S x).w d) (b s) → valuation_int_part (term_qmmesj ((C.S x).w d) (b s)) < 0 →
      ∃ e', C.Edge ⟨x, d⟩ e')
    (box_extension_bound : ∀ s x, witt_congruence_pair (C.S x).base_valuation (b s) → ∀ d, witt_congruence_pair ((C.S x).w d) (b s))
    (h_int_exists : ∀ s x, witt_congruence_pair (C.S x).base_valuation (b s) → term_qmmesj (C.S x).base_valuation (b s) < 1 → ∀ d,
      valuation_int_part (term_qmmesj ((C.S x).w d) (b s)) ≠ 0 →
        ∃ d', valuation_int_part (term_qmmesj ((C.S x).w d') (b s)) * valuation_int_part (term_qmmesj ((C.S x).w d) (b s)) < 0)
    (h_row_op_prop : ∀ s x, ¬ row_op_closed_property (C.S x) a → term_qmmesj (C.S x).base_valuation (b s) = 1 →
      ∀ d, valuation_int_part (term_qmmesj ((C.S x).w d) (b s)) = 0)
    (hle : ∀ s x, term_qmmesj (C.S x).base_valuation (b s) ≤ 1)
    (h_b_eq_diff : ∀ s x d0, term_qmmesj (C.S x).base_valuation (b s) < 1 → ¬ witt_congruence_pair (C.S x).base_valuation (b s) →
      witt_congruence_pair ((C.S x).w d0) (b s) →
      X = (C.S x).base_valuation 2 * term_qmmesj (C.S x).base_valuation (b s) ^ 4 * L ^ 2 ∧
      ((∃ d, (witt_congruence_pair ((C.S x).w d) (b s) ∧ valuation_int_part (term_qmmesj ((C.S x).w d) (b s)) < 0) ∧
          (C.S x).w d (def_valuation_family_main_theorem_2 D (b s)) = X) ∨
        ∃ d d', d ≠ d' ∧ (witt_congruence_pair ((C.S x).w d) (b s) ∧ valuation_int_part (term_qmmesj ((C.S x).w d) (b s)) < 0) ∧
          (witt_congruence_pair ((C.S x).w d') (b s) ∧ valuation_int_part (term_qmmesj ((C.S x).w d') (b s)) < 0)))
    (h_congruence_pair_cond : ∀ s x, witt_congruence_pair (C.S x).base_valuation (b s) →
      (C.S x).base_valuation (def_valuation_family_main_theorem_2 D (b s)) < X ∨ ∀ d, (C.S x).w d (def_valuation_family_main_theorem_2 D (b s)) = X)
    (h_exp_inequality : ∀ s x, row_op_closed_property (C.S x) a → (C.S x).base_valuation (def_valuation_family_main_theorem_2 D (b s)) < X)
    (hw0 : ∀ s x d, (C.S x).w d (def_valuation_family_main_theorem_2 D (b s)) = X → (C.S x).base_valuation (def_valuation_family_main_theorem_2 D (b s)) = X)
    (hsplit : ∀ x, row_op_closed_property (C.S x) a → ∃ d1 d2 : (C.S x).Dir, d1 ≠ d2 ∧
      0 < valuation_int_part (term_qmmesj ((C.S x).w d1) (b false)) ∧
      0 < valuation_int_part (term_qmmesj ((C.S x).w d2) (b true)) ∧ ∀ s, witt_congruence_pair (C.S x).base_valuation (b s))
    (norm_bound_exp : ∃ x, row_op_closed_property (C.S x) a) :
    ∃ x s, ∃ d0 : (C.S x).Dir, term_qmmesj (C.S x).base_valuation (b s) < 1 ∧ ¬ witt_congruence_pair (C.S x).base_valuation (b s) ∧
      witt_congruence_pair ((C.S x).w d0) (b s) ∧ ∀ d, dir_nonzero_neg_cond (C.S x) (b s) d → approximation_data_structure_inner_product_convergence (C.S x) d := by
  have hfin : Finite C.V := C.finite
  have h_and_x4_coprime : ∀ s x, (∃ d, 0 < valuation_int_part (term_qmmesj ((C.S x).w d) (b s)) ∧ witt_congruence_pair ((C.S x).w d) (b s) ∧
      (C.S x).w d (def_valuation_family_main_theorem_2 D (b s)) = X) →
      X < (C.S x).base_valuation 2 * term_qmmesj (C.S x).base_valuation (b s) ^ 4 * L ^ 2 → False := by
    intro s
    refine well_founded_induction_on_finite_type (fun x => OrderDual.toDual (term_qmmesj (C.S x).base_valuation (b s))) _ ?_
    rintro x IH ⟨d, hd, hN, h_deriv_continuous⟩ hlt
    have hw := hw0 s x d h_deriv_continuous
    rcases (hle s x).lt_or_eq with hem | hem
    · by_cases valuation_bound_submodule_2 : witt_congruence_pair (C.S x).base_valuation (b s)
      · rcases h_congruence_pair_cond s x valuation_bound_submodule_2 with h | h
        · exact absurd hw h.ne
        · obtain ⟨d', hd'⟩ := h_int_exists s x valuation_bound_submodule_2 hem d hd.ne'
          have hneg : valuation_int_part (term_qmmesj ((C.S x).w d') (b s)) < 0 := by
            by_contra hc; have := not_lt.mp hc; nlinarith
          obtain ⟨e', coroot_commutes_with_other_e⟩ := h_edge_surj s x d' (box_extension_bound s x valuation_bound_submodule_2 d') hneg
          obtain ⟨specialized_chart_implication, -, bound_monotone_exponent, hNe, hXe⟩ := reduce_polynomial_identity_to_S s x e'.1 d' e'.2 coroot_commutes_with_other_e
          exact IH e'.1 (OrderDual.toDual_lt_toDual.mpr (bound_monotone_exponent hneg))
            ⟨e'.2, by rw [specialized_chart_implication]; omega, hNe (box_extension_bound s x valuation_bound_submodule_2 d'), hXe (h d')⟩
            (inequality_preserved_under_larger_exponent (h2 e'.1 x ▸ hlt) (bound_monotone_exponent hneg).le)
      · have := (h_b_eq_diff s x d hem valuation_bound_submodule_2 hN).1
        exact lt_irrefl _ (this ▸ hlt)
    · by_cases alg_hom_result : row_op_closed_property (C.S x) a
      · exact absurd hw (h_exp_inequality s x alg_hom_result).ne
      · have := h_row_op_prop s x alg_hom_result hem d
        omega
  have bilinear_form_action_on_basis : ∀ s y, ¬ H.core y → term_qmmesj (C.S y).base_valuation (b s) < 1 → valuation_int_part (term_qmmesj ((C.S y).w (H.up y)) (b s)) < 0 →
      witt_congruence_pair ((C.S y).w (H.up y)) (b s) → ∃ r, ¬ H.core r ∧ H.height r ≤ H.height y ∧
      term_qmmesj (C.S r).base_valuation (b s) < 1 ∧ ¬ witt_congruence_pair (C.S r).base_valuation (b s) ∧ ∃ d0, witt_congruence_pair ((C.S r).w d0) (b s) := by
    intro s
    refine well_founded_induction_on_finite_type H.height _ ?_
    intro y IH hc hem hu h_nu_in_lattice
    by_cases valuation_bound_submodule_2 : witt_congruence_pair (C.S y).base_valuation (b s)
    · obtain ⟨d, hd⟩ := h_int_exists s y valuation_bound_submodule_2 hem (H.up y) hu.ne
      have hpos : 0 < valuation_int_part (term_qmmesj ((C.S y).w d) (b s)) := by
        by_contra h; have := not_lt.mp h; nlinarith
      obtain ⟨e', coroot_commutes_with_other_e⟩ := max_reverse_upper s y d hpos
      rcases H.side _ _ coroot_commutes_with_other_e with ⟨hc', hu', hh⟩ | ⟨-, hdu⟩ | ⟨h_smul_eq, -⟩
      · obtain ⟨specialized_chart_implication, hdn, -, hNe, -⟩ := reduce_polynomial_identity_to_S s y e'.1 d e'.2 coroot_commutes_with_other_e
        rw [hu'] at specialized_chart_implication hNe
        obtain ⟨r, hr1, norm_inv_two_real_le_one, h_cubic_identity⟩ := IH e'.1 hh hc' ((hdn hpos).trans hem) (by rw [specialized_chart_implication]; omega)
          (hNe (box_extension_bound s y valuation_bound_submodule_2 d))
        exact ⟨r, hr1, norm_inv_two_real_le_one.trans hh.le, h_cubic_identity⟩
      · have h_scalar_mul : d = H.up y := hdu
        rw [h_scalar_mul] at hpos; omega
      · exact absurd h_smul_eq hc
    · exact ⟨y, hc, le_rfl, hem, valuation_bound_submodule_2, _, h_nu_in_lattice⟩
  have main_theorem_assembly_3 : ∀ s y, ¬ H.core y → 0 < valuation_int_part (term_qmmesj ((C.S y).w (H.up y)) (b s)) →
      witt_congruence_pair ((C.S y).w (H.up y)) (b s) →
      X < (C.S y).base_valuation 2 * term_qmmesj (C.S y).base_valuation (b s) ^ 4 * L ^ 2 →
      ∃ m, ¬ H.core m ∧ H.height m ≤ H.height y ∧ row_op_closed_property (C.S m) a := by
    intro s
    refine well_founded_induction_on_finite_type H.height _ ?_
    intro y IH hc hu h_nu_in_lattice hlt
    rcases (hle s y).lt_or_eq with hem | hem
    · by_cases valuation_bound_submodule_2 : witt_congruence_pair (C.S y).base_valuation (b s)
      · obtain ⟨d, hd⟩ := h_int_exists s y valuation_bound_submodule_2 hem (H.up y) hu.ne'
        have hneg : valuation_int_part (term_qmmesj ((C.S y).w d) (b s)) < 0 := by
          by_contra h; have := not_lt.mp h; nlinarith
        obtain ⟨e', coroot_commutes_with_other_e⟩ := h_edge_surj s y d (box_extension_bound s y valuation_bound_submodule_2 d) hneg
        rcases H.side _ _ coroot_commutes_with_other_e with ⟨hc', hu', hh⟩ | ⟨-, hdu⟩ | ⟨h_smul_eq, -⟩
        · obtain ⟨specialized_chart_implication, -, bound_monotone_exponent, hNe, -⟩ := reduce_polynomial_identity_to_S s y e'.1 d e'.2 coroot_commutes_with_other_e
          rw [hu'] at specialized_chart_implication hNe
          obtain ⟨m, hm1, exponential_inverse_for_level_two, m_ge_three⟩ := IH e'.1 hh hc' (by rw [specialized_chart_implication]; omega) (hNe (box_extension_bound s y valuation_bound_submodule_2 d))
            (inequality_preserved_under_larger_exponent (h2 e'.1 y ▸ hlt) (bound_monotone_exponent hneg).le)
          exact ⟨m, hm1, exponential_inverse_for_level_two.trans hh.le, m_ge_three⟩
        · have h_scalar_mul : d = H.up y := hdu
          rw [h_scalar_mul] at hneg; omega
        · exact absurd h_smul_eq hc
      · have := (h_b_eq_diff s y _ hem valuation_bound_submodule_2 h_nu_in_lattice).1
        exact absurd (this ▸ hlt) (lt_irrefl _)
    · by_cases alg_hom_result : row_op_closed_property (C.S y) a
      · exact ⟨y, hc, le_rfl, alg_hom_result⟩
      · have := h_row_op_prop s y alg_hom_result hem (H.up y)
        omega
  have h_witt_congruence : ∀ s r d0, term_qmmesj (C.S r).base_valuation (b s) < 1 → ¬ witt_congruence_pair (C.S r).base_valuation (b s) →
      witt_congruence_pair ((C.S r).w d0) (b s) →
      X = (C.S r).base_valuation 2 * term_qmmesj (C.S r).base_valuation (b s) ^ 4 * L ^ 2 ∧
      ∃ d d', d ≠ d' ∧ (witt_congruence_pair ((C.S r).w d) (b s) ∧ valuation_int_part (term_qmmesj ((C.S r).w d) (b s)) < 0) ∧
        (witt_congruence_pair ((C.S r).w d') (b s) ∧ valuation_int_part (term_qmmesj ((C.S r).w d') (b s)) < 0) := by
    intro s r d0 hem valuation_bound_submodule_2 hN
    obtain ⟨hXe, h | h⟩ := h_b_eq_diff s r d0 hem valuation_bound_submodule_2 hN
    · obtain ⟨d, ⟨h_det_nonzero, hneg⟩, h_deriv_continuous⟩ := h
      obtain ⟨e', coroot_commutes_with_other_e⟩ := h_edge_surj s r d h_det_nonzero hneg
      obtain ⟨specialized_chart_implication, -, bound_monotone_exponent, hNe, poly_id_reduction⟩ := reduce_polynomial_identity_to_S s r e'.1 d e'.2 coroot_commutes_with_other_e
      exact (h_and_x4_coprime s e'.1 ⟨e'.2, by rw [specialized_chart_implication]; omega, hNe h_det_nonzero, poly_id_reduction h_deriv_continuous⟩
        (h2 e'.1 r ▸ strict_inequality_from_increasing_exponent hX hXe (bound_monotone_exponent hneg))).elim
    · exact ⟨hXe, h⟩
  have size_bound_5 : ∀ s r (d : (C.S r).Dir) (e' : Σ x, (C.S x).Dir),
      X = (C.S r).base_valuation 2 * term_qmmesj (C.S r).base_valuation (b s) ^ 4 * L ^ 2 → witt_congruence_pair ((C.S r).w d) (b s) →
      valuation_int_part (term_qmmesj ((C.S r).w d) (b s)) < 0 → C.Edge ⟨r, d⟩ e' → ¬ H.core e'.1 → e'.2 = H.up e'.1 →
      ∃ m, ¬ H.core m ∧ H.height m ≤ H.height e'.1 ∧ row_op_closed_property (C.S m) a := by
    intro s r d e' hXe h_det_nonzero hneg coroot_commutes_with_other_e hc' hu'
    obtain ⟨specialized_chart_implication, -, bound_monotone_exponent, hNe, -⟩ := reduce_polynomial_identity_to_S s r e'.1 d e'.2 coroot_commutes_with_other_e
    rw [hu'] at specialized_chart_implication hNe
    exact main_theorem_assembly_3 s e'.1 hc' (by rw [specialized_chart_implication]; omega) (hNe h_det_nonzero)
      (h2 e'.1 r ▸ strict_inequality_from_increasing_exponent hX hXe (bound_monotone_exponent hneg))
  have hrd : ∀ s r d0, ¬ H.core r → term_qmmesj (C.S r).base_valuation (b s) < 1 → ¬ witt_congruence_pair (C.S r).base_valuation (b s) →
      witt_congruence_pair ((C.S r).w d0) (b s) → ∃ m, ¬ H.core m ∧ H.height m < H.height r ∧ row_op_closed_property (C.S m) a := by
    intro s r d0 hc hem valuation_bound_submodule_2 hN
    obtain ⟨hXe, d, d', iterated_deriv_eq, ⟨h_det_nonzero, hd⟩, ⟨upper_block_eq, hd'⟩⟩ := h_witt_congruence s r d0 hem valuation_bound_submodule_2 hN
    have key : ∀ generator_difference : (C.S r).Dir, generator_difference ≠ H.up r → witt_congruence_pair ((C.S r).w generator_difference) (b s) →
        valuation_int_part (term_qmmesj ((C.S r).w generator_difference) (b s)) < 0 →
        ∃ m, ¬ H.core m ∧ H.height m < H.height r ∧ row_op_closed_property (C.S m) a := by
      intro generator_difference kernel_nonzero_3 h_n_inl hn
      obtain ⟨e', coroot_commutes_with_other_e⟩ := h_edge_surj s r generator_difference h_n_inl hn
      rcases H.side _ _ coroot_commutes_with_other_e with ⟨hc', hu', hh⟩ | ⟨-, hdu⟩ | ⟨h_smul_eq, -⟩
      · obtain ⟨m, hm1, exponential_inverse_for_level_two, m_ge_three⟩ := size_bound_5 s r generator_difference e' hXe h_n_inl hn coroot_commutes_with_other_e hc' hu'
        exact ⟨m, hm1, lt_of_le_of_lt exponential_inverse_for_level_two hh, m_ge_three⟩
      · exact absurd hdu kernel_nonzero_3
      · exact absurd h_smul_eq hc
    by_cases h : d = H.up r
    · exact key d' (fun h' => iterated_deriv_eq (h.trans h'.symm)) upper_block_eq hd'
    · exact key d h h_det_nonzero hd
  have hno : ∀ x, ¬ H.core x → ¬ row_op_closed_property (C.S x) a := by
    refine well_founded_induction_on_finite_type H.height _ ?_
    intro x IH hc alg_hom_result
    obtain ⟨d1, d2, iterated_deriv_eq, hp1, hp2, hN⟩ := hsplit x alg_hom_result
    have key : ∀ s (d : (C.S x).Dir), d ≠ H.up x → 0 < valuation_int_part (term_qmmesj ((C.S x).w d) (b s)) → False := by
      intro s d kernel_nonzero_3 hpos
      obtain ⟨e', coroot_commutes_with_other_e⟩ := max_reverse_upper s x d hpos
      rcases H.side _ _ coroot_commutes_with_other_e with ⟨hc', hu', hh⟩ | ⟨-, hdu⟩ | ⟨h_smul_eq, -⟩
      · obtain ⟨specialized_chart_implication, hdn, -, hNe, -⟩ := reduce_polynomial_identity_to_S s x e'.1 d e'.2 coroot_commutes_with_other_e
        rw [hu'] at specialized_chart_implication hNe
        obtain ⟨r, hr1, norm_inv_two_real_le_one, h_cubic_identity, h_r_le_r_pow4, d0, h_log_height_le⟩ :=
          bilinear_form_action_on_basis s e'.1 hc' (lt_of_lt_of_le (hdn hpos) (hle s x))
          (by rw [specialized_chart_implication]; omega) (hNe (box_extension_bound s x (hN s) d))
        obtain ⟨m, hm1, exponential_inverse_for_level_two, m_ge_three⟩ := hrd s r d0 hr1 h_cubic_identity h_r_le_r_pow4 h_log_height_le
        exact IH m ((lt_of_lt_of_le exponential_inverse_for_level_two norm_inv_two_real_le_one).trans hh) hm1 m_ge_three
      · exact kernel_nonzero_3 hdu
      · exact hc h_smul_eq
    by_cases h : d1 = H.up x
    · exact key true d2 (fun h' => iterated_deriv_eq (h.trans h'.symm)) hp2
    · exact key false d1 h hp1
  have hrc : ∀ s r d0, term_qmmesj (C.S r).base_valuation (b s) < 1 → ¬ witt_congruence_pair (C.S r).base_valuation (b s) →
      witt_congruence_pair ((C.S r).w d0) (b s) →
      H.core r := by
    intro s r d0 hem valuation_bound_submodule_2 hN
    by_contra hc
    obtain ⟨m, hm1, -, m_ge_three⟩ := hrd s r d0 hc hem valuation_bound_submodule_2 hN
    exact hno m hm1 m_ge_three
  have bilinear_form_sub_left : ∀ s x (d : (C.S x).Dir), H.core x → 0 < valuation_int_part (term_qmmesj ((C.S x).w d) (b s)) →
      witt_congruence_pair ((C.S x).w d) (b s) → term_qmmesj (C.S x).base_valuation (b s) ≤ 1 → ∃ y, H.core y ∧
      term_qmmesj (C.S y).base_valuation (b s) < term_qmmesj (C.S x).base_valuation (b s) ∧ ∃ d', valuation_int_part (term_qmmesj ((C.S y).w d') (b s)) < 0 ∧
      witt_congruence_pair ((C.S y).w d') (b s) := by
    intro s x d hcx hpos h_det_nonzero padic_val_bound
    obtain ⟨e', coroot_commutes_with_other_e⟩ := max_reverse_upper s x d hpos
    obtain ⟨specialized_chart_implication, hdn, -, hNe, -⟩ := reduce_polynomial_identity_to_S s x e'.1 d e'.2 coroot_commutes_with_other_e
    rcases H.side _ _ coroot_commutes_with_other_e with ⟨hc', hu', hh⟩ | ⟨h_mul_eq_r, -⟩ | ⟨-, h_smul_eq, -⟩
    · rw [hu'] at specialized_chart_implication hNe
      obtain ⟨r, hr1, -, h_cubic_identity, h_r_le_r_pow4, d0, h_log_height_le⟩ := bilinear_form_action_on_basis s e'.1 hc' (lt_of_lt_of_le (hdn hpos) padic_val_bound)
        (by rw [specialized_chart_implication]; omega) (hNe h_det_nonzero)
      exact absurd (hrc s r d0 h_cubic_identity h_r_le_r_pow4 h_log_height_le) hr1
    · exact absurd hcx h_mul_eq_r
    · exact ⟨e'.1, h_smul_eq, hdn hpos, e'.2, by rw [specialized_chart_implication]; omega, hNe h_det_nonzero⟩
  have hcf : ∀ s x, H.core x → term_qmmesj (C.S x).base_valuation (b s) < 1 → (∃ d', valuation_int_part (term_qmmesj ((C.S x).w d') (b s)) < 0 ∧
      witt_congruence_pair ((C.S x).w d') (b s)) → ∃ y, ∃ d0 : (C.S y).Dir, term_qmmesj (C.S y).base_valuation (b s) < 1 ∧
      ¬ witt_congruence_pair (C.S y).base_valuation (b s) ∧ witt_congruence_pair ((C.S y).w d0) (b s) ∧
      ∀ d, dir_nonzero_neg_cond (C.S y) (b s) d → approximation_data_structure_inner_product_convergence (C.S y) d := by
    intro s
    refine well_founded_induction_on_finite_type (fun x => term_qmmesj (C.S x).base_valuation (b s)) _ ?_
    rintro x IH hcx hem ⟨d', hd', upper_block_eq⟩
    by_cases valuation_bound_submodule_2 : witt_congruence_pair (C.S x).base_valuation (b s)
    · obtain ⟨d, hd⟩ := h_int_exists s x valuation_bound_submodule_2 hem d' hd'.ne
      have hpos : 0 < valuation_int_part (term_qmmesj ((C.S x).w d) (b s)) := by
        by_contra h; have := not_lt.mp h; nlinarith
      obtain ⟨y, h_smul_eq, hlt, hy⟩ := bilinear_form_sub_left s x d hcx hpos (box_extension_bound s x valuation_bound_submodule_2 d) hem.le
      exact IH y hlt h_smul_eq (hlt.trans hem) hy
    · refine ⟨x, d', hem, valuation_bound_submodule_2, upper_block_eq, fun d hg => ?_⟩
      have hg' : witt_congruence_pair ((C.S x).w d) (b s) ∧ valuation_int_part (term_qmmesj ((C.S x).w d) (b s)) < 0 := hg
      obtain ⟨hXe, -⟩ := h_witt_congruence s x d' hem valuation_bound_submodule_2 upper_block_eq
      obtain ⟨e', coroot_commutes_with_other_e⟩ := h_edge_surj s x d hg'.1 hg'.2
      rcases H.side _ _ coroot_commutes_with_other_e with ⟨hc', hu', -⟩ | ⟨h_mul_eq_r, -⟩ | ⟨-, -, hres, -⟩
      · obtain ⟨m, hm1, -, m_ge_three⟩ := size_bound_5 s x d e' hXe hg'.1 hg'.2 coroot_commutes_with_other_e hc' hu'
        exact absurd m_ge_three (hno m hm1)
      · exact absurd hcx h_mul_eq_r
      · exact hres
  obtain ⟨x0, hx0⟩ := norm_bound_exp
  have hc0 : H.core x0 := by_contra fun h => hno x0 h hx0
  obtain ⟨d1, -, -, hp1, -, hN⟩ := hsplit x0 hx0
  obtain ⟨y, h_smul_eq, hlt, hy⟩ := bilinear_form_sub_left false x0 d1 hc0 hp1 (box_extension_bound false x0 (hN false) d1) (hle false x0)
  obtain ⟨r, hr⟩ := hcf false y h_smul_eq (lt_of_lt_of_le hlt (hle false x0)) hy
  exact ⟨r, false, hr⟩

theorem descent_with_root_of_minus_one (hC : Choice) (hF : choice_nonneg_valuation) (hE : choice_nonneg_extended) (hM : valuation_comparison_property) (hL : top_predicate_with_square_condition)
    (hI : triple_nat) (hS : complex_witness_predicate) (hR : outer_case_with_solution_equality) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F) (z : K) (B : Set F)
    (C : Complex 2 K F D B fun δ => closure_set D δ a (algebraMap K F z)) (hz : z ^ 8 = -1) (ha : sub_equiv_inductive D a)
    (hm : max_valuation_uniform K a) (hB : le_base D a ⊆ B) (H : Core C) (X L : Γ) (i : Fin 3)
    (formally_smooth : ∀ x s, Flat (C.S x) (conditional_swap s (flat_case_split (algebraMap K F z) i a)) X ∧
      valuation_level_and_approximation (C.S x) (conditional_swap s (flat_case_split (algebraMap K F z) i a)) L)
    (hlt : ∀ x, X < (C.S x).base_valuation 2 * L ^ 2)
    (h_edge_surj : ∀ x s (d : (C.S x).Dir), dir_nonzero_neg_cond (C.S x) (conditional_swap s (flat_case_split (algebraMap K F z) i a)) d →
      ∃ e', C.Edge ⟨x, d⟩ e')
    (alg_hom_result : ∀ x s, row_op_closed_property (C.S x) a → row_op_closed_property (C.S x) (conditional_swap s (flat_case_split (algebraMap K F z) i a)) ∧
      min_pair_ratio (C.S x).base_valuation (conditional_swap s (flat_case_split (algebraMap K F z) i a)) = 1) :
    ∃ x s, ∃ d0 : (C.S x).Dir, term_qmmesj (C.S x).base_valuation (conditional_swap s (flat_case_split (algebraMap K F z) i a)) < 1 ∧
      ¬ witt_congruence_pair (C.S x).base_valuation (conditional_swap s (flat_case_split (algebraMap K F z) i a)) ∧
      witt_congruence_pair ((C.S x).w d0) (conditional_swap s (flat_case_split (algebraMap K F z) i a)) ∧
      ∀ d, dir_nonzero_neg_cond (C.S x) (conditional_swap s (flat_case_split (algebraMap K F z) i a)) d → approximation_data_structure_inner_product_convergence (C.S x) d := by
  have z_upper_bound : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_solution_exists : ∀ s, sub_equiv_inductive D (conditional_swap s (flat_case_split (algebraMap K F z) i a)) := fun s =>
    ((hC K F D (C.S C.root).base_valuation (C.S C.root).δ0 a (algebraMap K F z)
      (by simpa using (C.S C.root).small) (C.S C.root).alpha_idempotent_on_projection z_upper_bound ha) (i, s)).1
  have hX : X ≠ 0 := (formally_smooth C.root false).1.1
  have specialized_chart_implication : valuation_int_part X = 0 := (formally_smooth C.root false).1.2.1
  have hIn := fun x s => hI K F D (C.S x) _ z X hz (h_solution_exists s) L (formally_smooth x s).1 (formally_smooth x s).2
  obtain ⟨norm_bound_exp, -⟩ := hL K F D a z B C hz ha hm hB H
  refine main_descent_conclusion C H a (fun s => conditional_swap s (flat_case_split (algebraMap K F z) i a)) X L hX
    (fun x y => (weight_constant_across_complex a _ B C x).trans (weight_constant_across_complex a _ B C y).symm)
    (fun s x y d d' he => edge_valuation_sign_and_ordering hM D a _ z_upper_bound ha B C X hX specialized_chart_implication
      (D.map_algebraMap z) (i, s) (h_solution_exists s) he)
    (fun s x d hd => edge_extension_from_nonvanishing hF hE D a z B C hz ha hm hB x (i, s) d hd.ne')
    (fun s x d h1 h2 => h_edge_surj x s d ⟨h1, h2⟩)
    (fun s x h d => preserved_under_direction (C.S x) _ (h_solution_exists s).ne h d)
    (fun s x hN hem d hd => exists_opposite_sign_direction (C.S x) _ (h_solution_exists s) hN hem d hd)
    (fun s x alg_hom_result h1 d => valuation_zero_when_min_is_one (C.S x) a z hz ha i s alg_hom_result h1 d)
    (fun s x => bounded_by_one_gamma_injectivity_weight_vanishing _ _) ?_
    (fun s x hN => (hIn x s).1 hN)
    (fun s x h => (((hIn x s).2 (hlt x) (alg_hom_result x s h).2).2 (alg_hom_result x s h).1).1)
    (fun s x d h => directional_valuation_implies_base_valuation (C.S x) _ X hX specialized_chart_implication d h)
    (fun x h => existence_of_two_distinct_directions_with_positive hI (C.S x) a z hz i X L h_solution_exists (formally_smooth x) (hlt x)
      (fun s => alg_hom_result x s h)) norm_bound_exp
  intro s x d0 hem hN valuation_bound_submodule_2
  obtain ⟨h1, h2 | ⟨h3, -⟩⟩ := hR K F D (C.S x) _ z X hz (h_solution_exists s) L d0 (formally_smooth x s).1 (formally_smooth x s).2 hem
    hN valuation_bound_submodule_2
  · exact ⟨h1, Or.inl h2⟩
  · exact ⟨h1, Or.inr h3⟩

end gamma_injectivity_weight_vanishing

open gamma_injectivity_weight_vanishing in
theorem main_implication_result_valuation_family_main_theorem : main_implication_prop := by
  intro hC hF hE hM hL hI hS hR K F _ _ _ _ _ D a z B C hz ha hm hB H X i L formally_smooth x
  have z_upper_bound : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_solution_exists : ∀ s, sub_equiv_inductive D (conditional_swap s (flat_case_split (algebraMap K F z) i a)) := fun s =>
    ((hC K F D (C.S C.root).base_valuation (C.S C.root).δ0 a (algebraMap K F z)
      (by simpa using (C.S C.root).small) (C.S C.root).alpha_idempotent_on_projection z_upper_bound ha) (i, s)).1
  have h_flat_cycle : ∀ y s, Flat (C.S y) (conditional_swap s (flat_case_split (algebraMap K F z) i a)) X ∧
      valuation_level_and_approximation (C.S y) (conditional_swap s (flat_case_split (algebraMap K F z) i a)) L := by
    intro y s
    cases s
    · simpa [conditional_swap] using formally_smooth y
    · have h0 : sub_equiv_inductive D (flat_case_split (algebraMap K F z) i a) := by simpa [conditional_swap] using h_solution_exists false
      simpa [conditional_swap] using hS K F D (C.S y) (flat_case_split (algebraMap K F z) i a) z X hz h0 L (formally_smooth y).1 (formally_smooth y).2
  by_contra hx
  have hlt : ∀ y, X < (C.S y).base_valuation 2 * L ^ 2 := by
    intro y
    rw [weight_constant_across_complex a _ B C y, ← weight_constant_across_complex a _ B C x]
    exact not_le.mp hx
  obtain ⟨y, s, d0, hem, hN, valuation_bound_submodule_2, hres⟩ := descent_with_root_of_minus_one hC hF hE hM hL hI hS hR D a z B C hz ha hm
    hB H X L i h_flat_cycle hlt (fun y s d hd => edge_extension_from_nonvanishing hF hE D a z B C hz ha hm hB y (i, s) d hd.2.ne)
    (fun y s alg_hom_result => scaled_tuple_preserves_predicate_and_valuation (C.S y) a z hz ha (i, s) alg_hom_result)
  obtain ⟨h_last_mul_zero, commutator_in_r⟩ := hR K F D (C.S y) _ z X hz (h_solution_exists s) L d0 (h_flat_cycle y s).1 (h_flat_cycle y s).2 hem hN valuation_bound_submodule_2
  obtain ⟨height_zero_one_bound, h2, h3, hp⟩ := valuation_pattern_under_flatness (C.S y) _ X L (h_solution_exists s) (h_flat_cycle y s).1 (h_flat_cycle y s).2 hem hN h_last_mul_zero
  obtain ⟨κ, hl, hg⟩ := existence_of_small_valuation_parameter (C.S y) _ L (h_solution_exists s) (h_flat_cycle y s).2 hem hN height_zero_one_bound h2 h3 hp
  have specialized_chart_implication : valuation_int_part X = 0 := (h_flat_cycle y s).1.2.1
  rcases commutator_in_r with ⟨d, hgd, hd⟩ | ⟨⟨d, -, -, hgd, -⟩, hnb⟩
  · exact no_solution_main_lemma (C.S y) _ X d κ (h_solution_exists s) specialized_chart_implication hem (h2.trans h3.symm) hl hg (hres d hgd) (Or.inl hd)
  · exact no_solution_main_lemma (C.S y) _ X d κ (h_solution_exists s) specialized_chart_implication hem (h2.trans h3.symm) hl hg (hres d hgd)
      (Or.inr (hnb d))

end bounded_height_framework.valuation_family_main_theorem
