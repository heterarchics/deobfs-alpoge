import Proofs.ideal_rank_axioms
set_option autoImplicit false

namespace analytic_box_measure_dynamics.finite_basis_and_prime_ideal_tools
open MvPolynomial Filter Topology Classical analytic_box_measure_dynamics.A

theorem matrix_selector {K V I : Type} [Field K] [AddCommGroup V] [Module K V] [Finite I] (v : I → V) : ∃ (ρ : ℕ) (a : Fin ρ → I),
    LinearIndependent K (v ∘ a) ∧ Submodule.span K (Set.range (v ∘ a)) = Submodule.span K (Set.range v) ∧
      Module.finrank K (Submodule.span K (Set.range v)) = ρ := by
  obtain ⟨κ, a, i, s, l⟩ := exists_linearIndependent' K v
  have := Finite.of_injective a i
  have := Fintype.ofFinite κ
  exact ⟨_, a ∘ (Fintype.equivFin κ).symm, l.comp _ (Equiv.injective _), by
    rw [← s, ← Function.comp_assoc, (Equiv.surjective _).range_comp], by rw [← s, finrank_span_eq_card l]⟩

theorem conv {ε : ℝ} (e0 : 0 < ε) (e1 : ε ≤ 1) (r : ℕ) : (1 + ε) ^ r ≤ 1 + (2 ^ r - 1) * ε := by
  induction r with
  | zero => simp
  | succ r ih =>
    have : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ one_le_two
    rw [pow_succ, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right ih (show 0 ≤ 1 + ε by linarith), mul_nonneg (mul_nonneg (sub_nonneg.2 this) e0.le) (sub_nonneg.2 e1)]

theorem asymptotic_growth_comparison {f g : ℕ → ℝ} {R δ ε : ℝ} {r : ℕ} (cross_ratio_field : 0 < R) (d0 : 0 < δ) (e0 : 0 < ε) (e1 : ε ≤ 1)
    (hf : Tendsto (fun e : ℕ => f e * R / e ^ r) atTop (𝓝 δ)) (hg : Tendsto (fun e : ℕ => g e * R / e ^ r) atTop (𝓝 δ)) :
    ∀ᶠ e : ℕ in atTop, ∀ n : ℕ, (n : ℝ) ≤ ε * e → g (n + e) ≤ (1 + 2 ^ r * ε) * f e := by
  have c := conv e0 e1 r
  have a0 : 0 < (1 + ε) ^ r := by positivity
  generalize hA : 1 + 2 ^ r * ε = A
  have l : (1 + ε) ^ r < A := by linarith
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hg.const_mul ((1 + ε) ^ r)).eventually
    (gt_mem_nhds (show (1 + ε) ^ r * δ < ((1 + ε) ^ r + A) / 2 * δ by nlinarith)))
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0, (hf.const_mul A).eventually
    (lt_mem_nhds (show ((1 + ε) ^ r + A) / 2 * δ < A * δ by nlinarith))] with e a b x n m
  have y := hN (n + e) (a.trans (Nat.le_add_left _ _))
  have z : ((n + e : ℕ) : ℝ) ^ r ≤ (1 + ε) ^ r * e ^ r := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by push_cast; linarith) r
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)] at y
  rw [← mul_div_assoc, lt_div_iff₀ (by positivity)] at x
  have w := y.trans_le (mul_le_mul_of_nonneg_left z (mul_nonneg (by linarith) d0.le))
  refine le_of_mul_le_mul_left (a := (1 + ε) ^ r * R) ?_ (by positivity)
  nlinarith [mul_lt_mul_of_pos_left x a0]

theorem height_aeval_T {f : ℕ → ℕ} {δ : ℝ} {r : ℕ} (h : Tendsto (fun e : ℕ => (f e : ℝ) * r.factorial / e ^ r) atTop (𝓝 δ)) :
    ∃ c : ℕ, ∀ e, f e ≤ c * (e + 1) ^ r := by
  obtain ⟨M, hM⟩ := h.bddAbove_range
  refine ⟨⌈M⌉₊ + f 0, fun e => ?_⟩
  obtain rfl | e0 := e.eq_zero_or_pos
  · simp
  have a := (div_le_iff₀ (by positivity)).1 ((hM ⟨e, rfl⟩).trans (Nat.le_ceil M))
  have b : f e * r.factorial ≤ ⌈M⌉₊ * e ^ r := by exact_mod_cast a
  exact (Nat.le_mul_of_pos_right _ r.factorial_pos).trans (b.trans (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_left e.le_succ r)))

theorem house_pow_le_pow_house (h : height_axiom_system_complex_height_admissible_measure) (A : admissible_data_complex_height_admissible_measure) {κ : Type} [Fintype κ] {x : κ → ℂ} (x0 : x ≠ 0) (e : ℕ) :
    (fun k : Fin e → κ => ∏ i, x (k i)) ≠ 0 ∧ A.h (fun k : Fin e → κ => ∏ i, x (k i)) ≤ e * A.h x := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 x0
  have n : ∀ e : ℕ, (fun k : Fin e → κ => ∏ i, x (k i)) ≠ 0 := fun e => Function.ne_iff.2 ⟨fun _ => j, Finset.prod_ne_zero_iff.2 fun _ _ => hj⟩
  refine ⟨n e, ?_⟩
  induction e with
  | zero => exact ((h A κ _ (x ^ 0) (Function.ne_iff.2 ⟨j, by simp⟩)).2.2.2.2.2.1 _ (n 0)
      (Set.range_subset_iff.2 fun _ => .inr ⟨j, by simp⟩)).trans_eq ((h A κ κ x x0).2.2.2.1 0)
  | succ e ih =>
    have a := (h A κ _ x x0).2.2.2.2.1 _ (n e)
    have b := (h A _ _ (fun k : κ × (Fin e → κ) => x k.1 * ∏ i, x (k.2 i)) (Function.ne_iff.2 ⟨(j, fun _ => j),
      mul_ne_zero hj (Finset.prod_ne_zero_iff.2 fun _ _ => hj)⟩)).2.2.2.2.2.1 _ (n (e + 1))
      (Set.range_subset_iff.2 fun k => .inr ⟨(k 0, Fin.tail k), (Fin.prod_univ_succ fun i => x (k i)).symm⟩)
    push_cast
    linarith

theorem coeff_invert_map {ι : Type} {p : Ideal (place_type_measure_minkowski_constructions ι)} {b : rational_submodule p} (h : b.FG) : ∃ (n : ℕ) (t : Fin n → place_type_measure_minkowski_constructions ι), card_product_bound_T p t = b := by
  obtain ⟨n, t, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 h
  choose u hu using fun i => Ideal.Quotient.mk_surjective (t i)
  exact ⟨n, u, by rw [card_product_bound_T, _root_.funext hu]⟩

theorem scaled_y0 {ι : Type} (p : Ideal (place_type_measure_minkowski_constructions ι)) [p.IsPrime] :
    reduction_valuation_roth.witt_ideal ℂ (fun i => algebraMap (place_type_measure_minkowski_constructions ι ⧸ p) (FractionRing (place_type_measure_minkowski_constructions ι ⧸ p)) (Ideal.Quotient.mk p (X i))) = p := Ideal.ext fun g => by
  have e : aeval (fun i => algebraMap (place_type_measure_minkowski_constructions ι ⧸ p) (FractionRing (place_type_measure_minkowski_constructions ι ⧸ p)) (Ideal.Quotient.mk p (X i))) =
      (IsScalarTower.toAlgHom ℂ _ _).comp (Ideal.Quotient.mkₐ ℂ p) := algHom_ext fun i => aeval_X _ i
  show aeval _ g = 0 ↔ _
  rw [e]
  exact (map_eq_zero_iff _ (IsFractionRing.injective (place_type_measure_minkowski_constructions ι ⧸ p) _)).trans Ideal.Quotient.eq_zero_iff_mem

theorem not_all_in_prime_ideal (sub : height_bound_via_algebraic_map_derivation_approximation_framework) {ι κ : Type} [Finite κ] {p : Ideal (place_type_measure_minkowski_constructions ι)} (hp : p.IsPrime) {s : κ → place_type_measure_minkowski_constructions ι} (h : growth_param_conditions p s) : ∃ k, s k ∉ p := by
  by_contra! H
  obtain ⟨m, g, N, g_at_base, theta_nonvanishing_bound, -, l⟩ := h
  rw [((sub ι p hp ⊥ ⊥ ⊥).2.2.2.2.2.2.2 κ κ s s).2.1.2 H, pow_succ, Submodule.mul_bot, Submodule.bot_mul] at l
  obtain ⟨x, a, x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot theta_nonvanishing_bound
  exact mul_ne_zero (mul_ne_zero g_at_base one_ne_zero) x0 (l (Submodule.mul_mem_mul (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self g)
    (Submodule.subset_span ⟨none, rfl⟩)) a))

theorem basis_repr_decomposition (prime_ideal_axiom_properties_hold : axiom_prime_ideal_properties) (sub : height_bound_via_algebraic_map_derivation_approximation_framework) (sigma_tendsto_at_top : omitted_set_continuity) (atom_2 : valuation_existence_and_minimality_complex_height_admissible_measure) (h0 : height_axiom_system_complex_height_admissible_measure) (ht : number_theoretic_transfer) : axiom_height_growth_bound := by
  intro ι _ p r v A κ _ s sc_iterate_predicate
  have hp := v.1
  have S := (sub ι p hp ⊥ ⊥ ⊥).2.2.2.2.2.2.2
  obtain ⟨k₀, hk⟩ := not_all_in_prime_ideal sub hp sc_iterate_predicate
  obtain ⟨δ, d0, b₀, f₀, hb⟩ := (atom_2 ι p r v).1 κ s sc_iterate_predicate
  have fb : (b₀ ⊔ card_product_bound_T p s).FG := f₀.sup (S κ κ s s).1
  obtain ⟨n, t, e⟩ := coeff_invert_map fb
  obtain ⟨j₀, hj⟩ : ∃ j, t j ∉ p := not_forall.1 fun H => hk ((S κ κ s s).2.1.1
    (le_bot_iff.1 (le_sup_right.trans (e.symm.trans ((S _ κ t s).2.1.2 H)).le)) k₀)
  have power_sum_product_bound : ∀ e : ℕ, card_product_bound_T p (fun k : Fin e → κ => ∏ i, s (k i)) = card_product_bound_T p s ^ e := fun e => by
    simpa using (S κ κ s s).2.2.2 (Fin e) (fun _ => κ) fun _ => s
  have perm_cond_apply : ∀ (e : ℕ) y, ev (fun k : Fin e → κ => ∏ i, s (k i)) y = fun k => ∏ i, ev s y (k i) := fun e y => _root_.funext fun k => _root_.map_prod _ _ _
  obtain ⟨m, hm⟩ := ((sigma_tendsto_at_top ι p r v).2 κ _ _ s (scaled_y0 p) ⟨k₀, hk⟩).2.1 sc_iterate_predicate _ fb
  obtain ⟨c₁, h₁⟩ := ht A ι _ _ p t (fun k : Fin (m + 1) → κ => ∏ i, s (k i)) hp ⟨j₀, hj⟩ (by rwa [e, power_sum_product_bound])
  obtain ⟨g, g_at_base, hg⟩ := (((prime_ideal_axiom_properties_hold ι p).1 hp).2.2 _).1.1 h₁
  choose ρ a li pointwise_eq_of_set_family fr using fun e : ℕ => matrix_selector (K := ℂ) fun k : (Fin e → κ) × Fin n => Ideal.Quotient.mk p ((∏ i, s (k.1 i)) * t k.2)
  have sq : ∀ d : ℕ, card_product_bound_T p (fun k : (Fin d → κ) × Fin n => (∏ i, s (k.1 i)) * t k.2) = card_product_bound_T p s ^ d * (b₀ ⊔ card_product_bound_T p s) := fun d => by
    rw [← power_sum_product_bound, ← e]
    exact (S _ _ (fun k : Fin d → κ => ∏ i, s (k i)) t).2.2.1
  replace pointwise_eq_of_set_family : ∀ d, card_product_bound_T p (fun i => (∏ j, s ((a d i).1 j)) * t (a d i).2) = card_product_bound_T p s ^ d * (b₀ ⊔ card_product_bound_T p s) := fun d => (pointwise_eq_of_set_family d).trans (sq d)
  replace fr : ∀ d, Module.finrank ℂ ↥(card_product_bound_T p s ^ d * (b₀ ⊔ card_product_bound_T p s)) = ρ d := fun d => sq d ▸ fr d
  have fin_measurable := hb _ fb le_sup_left
  simp only [fr] at fin_measurable
  obtain ⟨c₂, h₂⟩ := height_aeval_T fin_measurable
  refine ⟨c₂ + (m + 1) + ⌈c₁⌉₊, g * s k₀, ρ, fun d i => (∏ j, s ((a d i).1 j)) * t (a d i).2, fun x => (hp.mem_or_mem x).elim g_at_base hk,
    fun d => ⟨Fin.pos_iff_nonempty.2 (not_isEmpty_iff.1 fun H => ?_), (h₂ d).trans (Nat.mul_le_mul_right _ (by omega)), fun w hw => ?_,
      fun y my z => ?_⟩, fun B u hu ε he => ?_⟩
  · refine (hp.mem_or_mem ((S _ κ _ s).2.1.1 ((sq d).trans ((pointwise_eq_of_set_family d).symm.trans ((S _ κ _ s).2.1.2 H.elim))) (fun _ => k₀, j₀))).elim
      (fun x => ?_) hj
    obtain ⟨_, -, x⟩ := Ideal.IsPrime.prod_mem_iff.1 x
    exact hk x
  · refine _root_.funext (Fintype.linearIndependent_iff.1 (li d) w ?_)
    have := (Ideal.Quotient.eq_zero_iff_mem.2 (((prime_ideal_axiom_properties_hold ι p).1 hp).2.1 _ hw) : Ideal.Quotient.mkₐ ℂ p _ = 0)
    rw [map_sum] at this
    exact this
  · rw [map_mul] at z
    have s0 : ev s y ≠ 0 := Function.ne_iff.2 ⟨k₀, right_ne_zero_of_mul z⟩
    refine ⟨s0, fun x => ?_⟩
    have q : ∀ i, ev (fun i => (∏ j, s ((a d i).1 j)) * t (a d i).2) y i = (∏ j, ev s y ((a d i).1 j)) * ev t y (a d i).2 := fun i => by
      simp only [ev, map_mul, _root_.map_prod]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 x
    rw [q] at hi
    have u₁ := (h0 A.toadmissible_data_complex_height_admissible_measure _ _ _ (house_pow_le_pow_house h0 A.toadmissible_data_complex_height_admissible_measure s0 d).1).2.2.2.2.1 (ev t y) (Function.ne_iff.2 ⟨_, right_ne_zero_of_mul hi⟩)
    have sum_problem_instance_parameters := (h0 A.toadmissible_data_complex_height_admissible_measure _ _ (fun k : (Fin d → κ) × Fin n => (∏ j, ev s y (k.1 j)) * ev t y k.2) (Function.ne_iff.2 ⟨a d i, hi⟩)).2.2.2.2.2.1 _ x
      (Set.range_subset_iff.2 fun i => .inr ⟨a d i, (q i).symm⟩)
    have u₃ : A.h (ev t y) ≤ _ := hg y my (left_ne_zero_of_mul z)
    rw [perm_cond_apply] at u₃
    have u₄ := (house_pow_le_pow_house h0 A.toadmissible_data_complex_height_admissible_measure s0 d).2
    have u₅ := (house_pow_le_pow_house h0 A.toadmissible_data_complex_height_admissible_measure s0 (m + 1)).2
    have u₆ := mul_nonneg (show (0 : ℝ) ≤ c₂ + ⌈c₁⌉₊ by positivity) (h0 A.toadmissible_data_complex_height_admissible_measure κ κ _ s0).2.1
    have c_le_ceil := Nat.le_ceil c₁
    have c2_m_nonneg : (0 : ℝ) ≤ c₂ + (m + 1) := by positivity
    push_cast at u₅ ⊢
    linarith
  · obtain ⟨N, -, fN, hN⟩ := (sub ι p hp B _ ⊥).2.2.2.2.2.2.1 hu
    have f₂ := f₀.sup (fb.mul fN)
    filter_upwards [asymptotic_growth_comparison (Nat.cast_pos.2 r.factorial_pos) (Nat.cast_pos.2 d0) he.1 he.2 fin_measurable (hb _ f₂ le_sup_left)] with d x j l
    refine le_trans (Nat.cast_le.2 ?_) (x (u * j) (by exact_mod_cast l))
    have := Module.Finite.iff_fg.2 (((S κ κ s s).1.pow (u * j + d)).mul f₂)
    rw [pointwise_eq_of_set_family]
    refine (hN j _ (((S κ κ s s).1.pow d).mul fb) ((S κ κ s s).1.pow u)).trans (Submodule.finrank_mono ?_)
    rw [← pow_mul, ← mul_assoc, ← pow_add, mul_assoc]
    exact mul_le_mul_right le_sup_right _

theorem main_implication_2_trivial : theorem_main_implication_2_complex_height_admissible_measure := by
  intro sub nn trivial_implication_homogeneous_dimension_and_transcendence ι _ p r v
  have hp := v.1
  have le : ∀ L L' : rational_submodule p, L'.FG → A.Sub L L' → ∃ N : rational_submodule p, N.FG ∧ ∀ E b : rational_submodule p, E.FG → b.FG → E * N ≤ b → ∀ e : ℕ,
      (Module.finrank ℂ ↥(L ^ e * E) : ℝ) * r.factorial / e ^ r ≤ Module.finrank ℂ ↥(L' ^ e * b) * r.factorial / e ^ r := fun L L' f h => by
    obtain ⟨N, -, fN, hN⟩ := (sub ι p hp L L' ⊥).2.2.2.2.2.2.1 h
    refine ⟨N, fN, fun E b lift_to_zmod_p_pow fb l e => ?_⟩
    have := Module.Finite.iff_fg.2 ((f.pow e).mul fb)
    have := (hN e E lift_to_zmod_p_pow f).trans (Submodule.finrank_mono ((mul_assoc _ _ _).trans_le (mul_le_mul_right l _)))
    gcongr
  have eqv : ∀ (L L' : rational_submodule p) δ, L.FG → L'.FG → asymptotic_growth_condition L r δ → A.Sub L L' → A.Sub L' L → asymptotic_growth_condition L' r δ := fun L L' δ f f' ⟨d0, b₀, f₀, hb⟩ h h' => by
    obtain ⟨N, fN, hN⟩ := le L L' f' h
    obtain ⟨N', norm_le_2, hN'⟩ := le L' L f h'
    exact ⟨d0, b₀ * N, f₀.mul fN, fun b fb l => (hb _ f₀ le_rfl).squeeze (hb _ (f₀.sup (fb.mul norm_le_2)) le_sup_left) (hN _ _ f₀ fb l)
      (hN' _ _ fb (f₀.sup (fb.mul norm_le_2)) le_sup_right)⟩
  refine ⟨fun κ _ s sc_iterate_predicate => ?_, fun L L' δ f f' h => ⟨fun a a0 => ⟨Nat.mul_pos (pow_pos a0 r) h.1, h.2.imp fun b₀ hb => ⟨hb.1, fun b fb l => ?_⟩⟩,
    eqv L L' δ f f' h, fun δ' ⟨_, b', h_eq_13, hb'⟩ u => ?_⟩⟩
  · obtain ⟨ζ, -, n, hn⟩ := nn ι p r v κ s 0 (not_all_in_prime_ideal sub hp sc_iterate_predicate)
    have S := (sub ι p hp ⊥ ⊥ ⊥).2.2.2.2.2.2.2
    have u := (sub ι p hp _ _ ⊥).2.2.2.2.2.1 n (S κ κ s s).1 hn
    obtain ⟨δ, h, -⟩ := trivial_implication_homogeneous_dimension_and_transcendence ι p r v _ (sc_iterate_predicate.imp fun m w => (sub ι p hp _ _ _).2.1 w ((sub ι p hp _ _ ⊥).2.2.2.1 u _))
    refine ⟨δ, eqv _ _ δ (S _ κ _ s).1 (S κ κ s s).1 h ((sub ι p hp _ _ ⊥).1 (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => ?_))) u⟩
    rw [map_sum]
    exact (card_product_bound_T p s).sum_mem fun k _ => (card_product_bound_T p s).smul_mem _ (Submodule.subset_span ⟨k, rfl⟩)
  · push_cast
    refine (((hb.2 b fb l).comp (tendsto_id.const_mul_atTop' a0)).const_mul _).congr fun e => ?_
    rw [← pow_mul, Function.comp, id, Nat.cast_mul, mul_pow, ← mul_div_assoc, mul_div_mul_left _ _ (by positivity)]
  · obtain ⟨N, fN, hN⟩ := le L L' f' u
    obtain ⟨b₀, f₀, hb⟩ := h.2
    exact Nat.cast_le.1 (le_of_tendsto_of_tendsto' (hb _ f₀ le_rfl) (hb' _ (h_eq_13.sup (f₀.mul fN)) le_sup_left)
      (hN _ _ f₀ (h_eq_13.sup (f₀.mul fN)) le_sup_right))
end analytic_box_measure_dynamics.finite_basis_and_prime_ideal_tools
