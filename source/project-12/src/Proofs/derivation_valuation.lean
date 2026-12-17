import Proofs.valuation_derivation_core

noncomputable section
namespace bounded_height_framework.valuation_derivation_core
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework

theorem derivation_valuation_eq_base {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (e : S.Dir)
    {g : F} (h : valuation_int_part (S.w e g) = 0) : S.w e g = S.base_valuation g := by
  rcases eq_or_ne g 0 with rfl | permuted_u_nonzero
  · simp
  · have g23_has_valuation_one := (S.w e).ne_zero_iff.2 permuted_u_nonzero
    have product_le_exponential := S.base_valuation.ne_zero_iff.2 permuted_u_nonzero
    exact le_antisymm ((lex_order_le_iff_lex_order_valuation_injectivity g23_has_valuation_one product_le_exponential).2 (Or.inr ⟨S.size _ _, by rw [h, S.valuation_int_zero]⟩))
      ((lex_order_le_iff_lex_order_valuation_injectivity product_le_exponential g23_has_valuation_one).2 (Or.inr ⟨(S.size _ _).symm, by rw [h, S.valuation_int_zero]⟩))

theorem existence_of_vanishing_valuation_element : h_permutation_agree.valuation_structure_valuation_core_properties := by
  rintro K F _ _ _ _ _ D S G quaternion_complex_linear_matrix ⟨d0⟩
  by_contra h
  have option_condition : ∀ d, ∃ g ∈ G, valuation_int_part (S.w d g) ≠ 0 := fun d => by_contra fun b =>
    h ⟨d, fun g hg => by_contra fun z => b ⟨g, hg, z⟩⟩
  haveI : Finite S.Dir := Set.finite_univ_iff.1 ((G.finite_toSet.biUnion fun g _ => S.fin g).subset fun d _ => by
    obtain ⟨g, hg, b⟩ := option_condition d
    exact Set.mem_biUnion hg b)
  haveI := Fintype.ofFinite S.Dir
  have cc : ∀ d (c : K), S.w d (algebraMap K F c) = S.base_valuation (algebraMap K F c) := fun d c => derivation_valuation_eq_base S d (S.const d c)
  have implies_E : ∀ f, S.base_valuation f = 1 → S.w d0 f ≠ 1 → ∃ d, 1 < S.w d f := fun f f1 f2 => by_contra fun b => by
    obtain ⟨c, hc⟩ := S.regular f fun d => le_of_not_gt fun z => b ⟨d, z⟩
    have c1 : S.w d0 (algebraMap K F c) = 1 := by
      rw [cc, ← f1]; exact S.base_valuation.map_eq_of_sub_lt (by rwa [Valuation.map_sub_swap, f1])
    exact f2 (((S.w d0).map_eq_of_sub_lt ((lt_one_implies_w_lt_one S d0 hc).trans_eq c1.symm)).trans c1)
  obtain ⟨r, r1, r2⟩ : ∃ r, S.base_valuation r = 1 ∧ S.w d0 r ≠ 1 := by
    obtain ⟨g, hg, b⟩ := option_condition d0
    obtain ⟨c, hc⟩ := S.scale g
    have c0 : S.base_valuation (algebraMap K F c) ≠ 0 := hc ▸ S.base_valuation.ne_zero_iff.2 fun z => quaternion_complex_linear_matrix (z ▸ hg)
    refine ⟨g / algebraMap K F c, by rw [map_div₀, hc, div_self c0], fun z => b ?_⟩
    rw [map_div₀, div_eq_one_iff_eq ((cc d0 c).trans_ne c0)] at z
    rw [z, S.const]
  obtain ⟨d1, h1⟩ := implies_E r r1 r2
  obtain ⟨d2, h2⟩ := implies_E r⁻¹ (by rw [map_inv₀, r1, inv_one]) (by rw [map_inv₀]; exact fun z => r2 (inv_eq_one.1 z))
  rw [map_inv₀] at h2
  replace h2 : S.w d2 r ≤ 1 := le_of_not_gt fun z => h2.not_ge (inv_le_one_of_one_le₀ z.le)
  obtain ⟨c, c1, matrix_divisibility_implies_subspace_preservation⟩ : ∃ c : S.Dir → K, (∀ d e, S.w e (algebraMap K F (c d)) ≤ 1) ∧
      ∀ d, S.w d r ≤ 1 → S.w d (r - algebraMap K F (c d)) < 1 := by
    have : ∀ d, ∃ c : K, S.base_valuation (algebraMap K F c) ≤ 1 ∧ (S.w d r ≤ 1 → S.w d (r - algebraMap K F c) < 1) := fun d => by
      by_cases b : S.w d r ≤ 1
      · obtain ⟨c, hc⟩ := S.value d r b
        refine ⟨c, ?_, fun _ => hc⟩
        have := (S.w d).map_sub_le b hc.le
        rwa [sub_sub_cancel, cc] at this
      · exact ⟨0, by simp, fun z => (b z).elim⟩
    choose c a1 a2 using this
    exact ⟨c, fun d e => (cc e _).trans_le (a1 d), a2⟩
  obtain ⟨P, lo, hi⟩ : ∃ P, (∀ d, S.w d r ≤ 1 → S.w d P < 1) ∧ ∀ d, 1 < S.w d r → 1 < S.w d P := by
    refine ⟨∏ e, (r - algebraMap K F (c e)), fun d b => ?_, fun d b => ?_⟩ <;>
      rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ d)]
    · exact mul_lt_one_of_lt_of_le (matrix_divisibility_implies_subspace_preservation d b) (Finset.prod_le_one' fun e _ => (S.w d).map_sub_le b (c1 e d))
    · have : ∀ e, 1 < S.w d (r - algebraMap K F (c e)) := fun e =>
        b.trans_eq ((S.w d).map_sub_eq_of_lt_left ((c1 e d).trans_lt b)).symm
      exact (this d).trans_le (le_mul_of_one_le_right' (Finset.one_le_prod' fun e _ => (this e).le))
  have lo' : ∀ d, S.w d r ≤ 1 → S.w d (1 + P)⁻¹ = 1 := fun d b => by
    rw [map_inv₀, (S.w d).map_one_add_of_lt (lo d b), inv_one]
  have hi' : ∀ d, 1 < S.w d r → S.w d (1 + P)⁻¹ < 1 := fun d b => by
    rw [map_inv₀, (S.w d).map_add_eq_of_lt_right ((map_one _).trans_lt (hi d b))]
    exact inv_lt_one_of_one_lt₀ (hi d b)
  obtain ⟨k, hk⟩ := S.regular (1 + P)⁻¹ fun d => (le_or_gt (S.w d r) 1).elim (fun b => (lo' d b).le) fun b => (hi' d b).le
  have g23_has_valuation_one := (S.w d1).map_sub_lt (hi' d1 h1) (lt_one_implies_w_lt_one S d1 hk)
  rw [sub_sub_cancel, cc, ← cc d2] at g23_has_valuation_one
  have product_le_exponential := (S.w d2).map_add_lt (lt_one_implies_w_lt_one S d2 hk) g23_has_valuation_one
  rw [sub_add_cancel, lo' d2 h2] at product_le_exponential
  exact product_le_exponential.false

theorem max_valuation_equals_global_max {F : Type} [Field F] {w : Valuation F Γ} {a : Fin 4 → F} {ζ : F} (iota_pow_eight : ζ ^ 8 = -1)
    (implies_E : ∀ q, ¬ valuation_family_main_theorem.term_qmmesj w (valuation_family_main_theorem.permuted_b a ζ q) < 1) (i j : Fin 4) (h : i ≠ j) : max (w (a i)) (w (a j)) = norm_sup w a := by
  have wz : ∀ x, w (ζ * x) = w x := fun x => by
    rw [map_mul, (pow_eq_one_iff_of_nonneg zero_le' (by norm_num : 8 ≠ 0)).1 (show w ζ ^ 8 = 1 by
      rw [← map_pow, iota_pow_eight, Valuation.map_neg, map_one]), one_mul]
  have key : ∀ i j, (∀ k, w (a k) ≤ max (w (a i)) (w (a j))) → max (w (a i)) (w (a j)) = norm_sup w a ∧
      max (w (a j)) (w (a i)) = norm_sup w a := fun i j b => by
    obtain ⟨k, hk⟩ := max_valuation_attained_valuation_derivation_core_3 w a
    have := le_antisymm (max_le (each_entry_le_max_valuation w a i) (each_entry_le_max_valuation w a j)) (hk ▸ b k)
    exact ⟨this, (max_comm _ _).trans this⟩
  have four : ∀ {P : Fin 4 → Prop}, P 0 → P 1 → P 2 → P 3 → ∀ i, P i := fun a b c d i => by
    fin_cases i
    exacts [a, b, c, d]
  have g := fun q => valuation_coefficient_bound_valuation_derivation_core (implies_E q)
  have h_triple_restrict := key 0 1 (g (0, false))
  have h_triangle_ineq_2 := key 2 3 (four (g (0, true) 2) (g (0, true) 3) (g (0, true) 0) (g (0, true) 1))
  have triangle_ineq_cyclic := key 0 2 (four (g (1, false) 0) (g (1, false) 2) (g (1, false) 1) (g (1, false) 3))
  have h_growth_bound_3 := key 1 3 (four (g (1, true) 2) (g (1, true) 0) (g (1, true) 3) (g (1, true) 1))
  have g23_has_valuation_one : w (ζ * a 1) ≤ max (w (a 0)) (w (ζ * a 3)) := g (2, false) 3
  have product_le_exponential : w (a 2) ≤ max (w (a 0)) (w (ζ * a 3)) := g (2, false) 2
  have card_le_two_pow_threshold : w (a 0) ≤ max (w (a 2)) (w (ζ * a 1)) := g (2, true) 2
  have complex_expression_le_bound : w (ζ * a 3) ≤ max (w (a 2)) (w (ζ * a 1)) := g (2, true) 3
  simp only [wz] at g23_has_valuation_one product_le_exponential card_le_two_pow_threshold complex_expression_le_bound
  have degree_zero_fn := key 0 3 (four (le_max_left _ _) g23_has_valuation_one product_le_exponential (le_max_right _ _))
  have h_quotient_mul_zero_2 := key 2 1 (four card_le_two_pow_threshold (le_max_right _ _) (le_max_left _ _) complex_expression_le_bound)
  revert i j
  exact four (four (fun h => (h rfl).elim) (fun _ => h_triple_restrict.1) (fun _ => triangle_ineq_cyclic.1) fun _ => degree_zero_fn.1)
    (four (fun _ => h_triple_restrict.2) (fun h => (h rfl).elim) (fun _ => h_quotient_mul_zero_2.2) fun _ => h_growth_bound_3.1)
    (four (fun _ => triangle_ineq_cyclic.2) (fun _ => h_quotient_mul_zero_2.1) (fun h => (h rfl).elim) fun _ => h_triangle_ineq_2.1)
    (four (fun _ => degree_zero_fn.2) (fun _ => h_growth_bound_3.2) (fun _ => h_triangle_ineq_2.2) fun h => (h rfl).elim)

theorem combined_hypotheses_imply_scalar_existence (p1 : h_permutation_agree.valuation_subring_matrix_transfer) (p2 : h_permutation_agree.lie_adjoint_and_bilinear_forms) : h_permutation_agree.main_prop_valuation_derivation_core_5 := by
  rintro K F _ _ _ _ _ _ D S a ζ X drop_first_var_aeval h2 hζ hs - hN hd hO hk
  haveI : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  have iota_pow_eight : algebraMap K F ζ ^ 8 = -1 := by rw [← map_pow, hζ, map_neg, map_one]
  rcases eq_or_ne (algebraMap K F drop_first_var_aeval) 0 with algebra_map_ne_zero | algebra_map_ne_zero
  · exact ⟨0, rfl, by simp, by simp, fun i j _ _ => by simp [algebra_map_ne_zero], fun d i j _ _ => by simp [algebra_map_ne_zero]⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : Fin 4 → F, ∀ i j, la D a i j / algebraMap K F drop_first_var_aeval = θ j - θ i :=
    ⟨fun i => D (a i) / (a i * algebraMap K F drop_first_var_aeval), fun i j => by
      have := hs.ne i; have := hs.ne j
      rw [la, pairwise_wronskian]; field_simp⟩
  have up : ∀ d i, S.w d (a i) = norm_sup (S.w d) a → S.base_valuation (a i) = norm_sup S.base_valuation a := fun d i h => by
    obtain ⟨k, hk⟩ := max_valuation_attained_valuation_derivation_core_3 S.base_valuation a
    exact le_antisymm (each_entry_le_max_valuation _ _ _) (hk ▸ w_monotone_in_direction S d (h ▸ each_entry_le_max_valuation _ _ _))
  have P := fun d => p1 K F D _ _ a _ X (lt_one_implies_w_lt_one S d two_has_norm_lt_one) iota_pow_eight hs (hO d)
  have h_weight_split_bound : ∀ d m, S.w d (a m) ≠ norm_sup (S.w d) a → ∀ i, i ≠ m → S.w d (a i) = norm_sup (S.w d) a := fun d m h i hi => by
    have := max_valuation_equals_global_max iota_pow_eight (P d).1 i m hi
    rcases max_choice (S.w d (a i)) (S.w d (a m)) with b | b
    · exact b.symm.trans this
    · exact (h (b.symm.trans this)).elim
  have le : ∀ d i j, S.w d (a i) = norm_sup (S.w d) a → S.w d (a j) = norm_sup (S.w d) a → S.w d (θ j - θ i) ≤ 1 :=
    fun d i j hi hj => by
      have b := (P d).2
      rw [← hk, ← derivation_valuation_eq_base S d (S.const d drop_first_var_aeval), pow_le_pow_iff_left₀ zero_le' zero_le' two_ne_zero] at b
      rw [← hθ, map_div₀, div_le_one₀ (zero_lt_iff.2 ((S.w d).ne_zero_iff.2 algebra_map_ne_zero)), la, map_div₀, map_mul, hi, hj,
        ← pow_two]
      refine le_trans ?_ b
      rw [pair_sup, div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (pairwise_wronskian D a q.1 q.2))
        (Finset.mem_univ (i, j))) le_rfl
  have reg : ∀ f, (∀ d, S.w d f ≤ 1) → ∃ c : K, ‖c‖ ≤ 1 ∧ S.base_valuation (f - algebraMap K F c) < 1 := fun f h => by
    obtain ⟨c, hc⟩ := S.regular f h
    obtain ⟨d⟩ := hd
    have := S.base_valuation.map_sub_le ((w_monotone_in_direction S (h := 1) d ((h d).trans (map_one _).ge)).trans (map_one _).le) hc.le
    rw [sub_sub_cancel] at this
    exact ⟨c, by simpa using (hN c 1).1 (by simpa using this), hc⟩
  have fin : ∀ (b : Fin 4) (x y : K), ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → (∀ i, S.base_valuation (a i) = norm_sup S.base_valuation a →
      S.base_valuation (θ i - θ b - algebraMap K F (![x + y, x, y, 0] i - ![x + y, x, y, 0] b)) < 1) →
      ∃ sc_nnreal : Fin 4 → K, sc_nnreal 3 = 0 ∧ sc_nnreal 0 = sc_nnreal 1 + sc_nnreal 2 ∧ (∀ i, ‖sc_nnreal i‖ ≤ 1) ∧ valuation_bound_condition_valuation_derivation_core D a drop_first_var_aeval sc_nnreal S.base_valuation ∧
        ∀ d, valuation_bound_condition_valuation_derivation_core D a drop_first_var_aeval sc_nnreal (S.w d) := fun b x y hx hy h => by
    have s0 : valuation_bound_condition_valuation_derivation_core D a drop_first_var_aeval ![x + y, x, y, 0] S.base_valuation := fun i j hi hj => by
      rw [hθ]
      convert S.base_valuation.map_sub_lt (h j hj) (h i hi) using 2
      simp only [map_sub]; ring
    refine ⟨_, rfl, rfl, fun i => ?_, s0, fun d i j hi hj => lt_one_implies_w_lt_one S d (s0 i j (up d i hi) (up d j hj))⟩
    fin_cases i
    exacts [(IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy), hx, hy, norm_zero.trans_le zero_le_one]
  have norm_sub_le_max : ∀ {x y : K}, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x - y‖ ≤ 1 := fun hx hy => by
    rw [sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx (by rwa [norm_neg]))
  have m_theorem : ∀ m, S.base_valuation (a m) ≠ norm_sup S.base_valuation a → ∀ i j, i ≠ m → j ≠ m →
      ∃ c : K, ‖c‖ ≤ 1 ∧ S.base_valuation (θ j - θ i - algebraMap K F c) < 1 := fun m h i j hi hj =>
    reg _ fun d => le d i j (h_weight_split_bound d m (fun z => h (up d m z)) i hi) (h_weight_split_bound d m (fun z => h (up d m z)) j hj)
  have four : ∀ {P : Fin 4 → Prop}, P 0 → P 1 → P 2 → P 3 → ∀ i, P i := fun a b c d i => by
    fin_cases i
    exacts [a, b, c, d]
  by_cases h0 : S.base_valuation (a 0) = norm_sup S.base_valuation a
  swap
  · obtain ⟨x, hx, e1⟩ := m_theorem 0 h0 3 1 (by decide) (by decide)
    obtain ⟨y, hy, e2⟩ := m_theorem 0 h0 3 2 (by decide) (by decide)
    exact fin 3 x y hx hy (four (fun z => (h0 z).elim) (fun _ => by simpa using e1) (fun _ => by simpa using e2)
      fun _ => by simp)
  by_cases h1 : S.base_valuation (a 1) = norm_sup S.base_valuation a
  swap
  · obtain ⟨x, hx, e1⟩ := m_theorem 1 h1 3 0 (by decide) (by decide)
    obtain ⟨y, hy, e2⟩ := m_theorem 1 h1 3 2 (by decide) (by decide)
    exact fin 3 (x - y) y (norm_sub_le_max hx hy) hy (four (fun _ => by simpa using e1) (fun z => (h1 z).elim)
      (fun _ => by simpa using e2) fun _ => by simp)
  by_cases h2' : S.base_valuation (a 2) = norm_sup S.base_valuation a
  swap
  · obtain ⟨x, hx, e1⟩ := m_theorem 2 h2' 3 0 (by decide) (by decide)
    obtain ⟨y, hy, e2⟩ := m_theorem 2 h2' 3 1 (by decide) (by decide)
    exact fin 3 y (x - y) hy (norm_sub_le_max hx hy) (four (fun _ => by simpa using e1) (fun _ => by simpa using e2)
      (fun z => (h2' z).elim) fun _ => by simp)
  by_cases h3 : S.base_valuation (a 3) = norm_sup S.base_valuation a
  swap
  · obtain ⟨x, hx, e1⟩ := m_theorem 3 h3 0 2 (by decide) (by decide)
    obtain ⟨y, hy, e2⟩ := m_theorem 3 h3 0 1 (by decide) (by decide)
    refine fin 0 (-x) (-y) (by rwa [norm_neg]) (by rwa [norm_neg]) (four (fun _ => by simp) (fun _ => ?_) (fun _ => ?_)
      fun z => (h3 z).elim)
    · exact (congrArg (fun c => S.base_valuation (θ 1 - θ 0 - algebraMap K F c)) (show -x - (-x + -y) = y by ring)).trans_lt e2
    · exact (congrArg (fun c => S.base_valuation (θ 2 - θ 0 - algebraMap K F c)) (show -y - (-x + -y) = x by ring)).trans_lt e1
  have ga : S.base_valuation (θ 1 - θ 0 + (θ 3 - θ 2)) < 1 := by
    obtain ⟨e, he⟩ := existence_of_vanishing_valuation_element K F D S (Finset.univ.image a) (by simpa using hs.ne) hd
    have al : ∀ i, S.w e (a i) = norm_sup (S.w e) a := fun i => by
      obtain ⟨k, hk⟩ := max_valuation_attained_valuation_derivation_core_3 (S.w e) a
      rw [← hk, derivation_valuation_eq_base S e (he (a i) (by simp)), derivation_valuation_eq_base S e (he (a k) (by simp)),
        four (P := fun i => S.base_valuation (a i) = norm_sup S.base_valuation a) h0 h1 h2' h3 i,
        four (P := fun i => S.base_valuation (a i) = norm_sup S.base_valuation a) h0 h1 h2' h3 k]
    have b := (p2 K F D _ _ a _ X (lt_one_implies_w_lt_one S e two_has_norm_lt_one) iota_pow_eight hs (hO e) al).2.2
    rw [← hk, ← derivation_valuation_eq_base S e (S.const e drop_first_var_aeval), ← map_pow, ← map_mul] at b
    replace b := w_monotone_in_direction S e b
    have q := zero_lt_iff.2 (S.base_valuation.ne_zero_iff.2 (pow_ne_zero 2 algebra_map_ne_zero))
    rw [map_mul, ← div_le_iff₀ q, ← map_div₀, ← div_pow, add_div, hθ, hθ, map_pow] at b
    exact (pow_lt_one_iff_of_nonneg zero_le' two_ne_zero).1 (b.trans_lt two_has_norm_lt_one)
  have both : ∀ d, S.w d (θ 1 - θ 3) ≤ 1 ∧ S.w d (θ 2 - θ 3) ≤ 1 := fun d => by
    have g := (lt_one_implies_w_lt_one S d ga).le
    have h_binom_double_le : S.w d (θ 1 - θ 0) ≤ 1 → S.w d (θ 2 - θ 3) ≤ 1 := fun z =>
      (congrArg (S.w d) (by ring)).trans_le ((S.w d).map_sub_le z g)
    by_cases card_le_two_pow_threshold : S.w d (a 3) = norm_sup (S.w d) a
    swap
    · have o := h_weight_split_bound d 3 card_le_two_pow_threshold
      have := h_binom_double_le (le d 0 1 (o 0 (by decide)) (o 1 (by decide)))
      exact ⟨(congrArg (S.w d) (by ring)).trans_le
        ((S.w d).map_add_le (le d 2 1 (o 2 (by decide)) (o 1 (by decide))) this), this⟩
    by_cases product_le_exponential : S.w d (a 2) = norm_sup (S.w d) a
    swap
    · have o := h_weight_split_bound d 2 product_le_exponential
      exact ⟨le d 3 1 card_le_two_pow_threshold (o 1 (by decide)), h_binom_double_le (le d 0 1 (o 0 (by decide)) (o 1 (by decide)))⟩
    refine ⟨?_, le d 3 2 card_le_two_pow_threshold product_le_exponential⟩
    by_cases g23_has_valuation_one : S.w d (a 1) = norm_sup (S.w d) a
    · exact le d 3 1 card_le_two_pow_threshold g23_has_valuation_one
    · exact (congrArg (S.w d) (by ring)).trans_le ((S.w d).map_add_le
        ((S.w d).map_add_le g (le d 3 0 card_le_two_pow_threshold (h_weight_split_bound d 1 g23_has_valuation_one 0 (by decide)))) (le d 3 2 card_le_two_pow_threshold product_le_exponential))
  obtain ⟨x, hx, e1⟩ := reg _ fun d => (both d).1
  obtain ⟨y, hy, e2⟩ := reg _ fun d => (both d).2
  refine fin 3 x y hx hy (four (fun _ => ?_) (fun _ => by simpa using e1) (fun _ => by simpa using e2) fun _ => by simp)
  have parameter_y_at_least_one : S.base_valuation (algebraMap K F y) ≤ 1 := by simpa using (hN y 1).2 (by simpa using hy)
  refine (congrArg S.base_valuation ?_).trans_lt (S.base_valuation.map_sub_lt (S.base_valuation.map_sub_lt (S.base_valuation.map_sub_lt e1 e2) ga) (norm_mul_lt_one two_has_norm_lt_one parameter_y_at_least_one))
  show θ 0 - θ 3 - algebraMap K F (x + y - 0) = _
  rw [sub_zero, map_add]; ring

end bounded_height_framework.valuation_derivation_core
