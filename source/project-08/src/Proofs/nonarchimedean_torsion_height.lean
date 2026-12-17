module
public import Proofs.weierstrass_height_bounds_2

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module WeierstrassCurve
open scoped Classical

private lemma nonarchimedean_nat_absval_le_one {K : Type} [Field K] {v : AbsoluteValue K ℝ}
    (boolean_component_weight : IsNonarchimedean v) (n : ℕ) : v (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (boolean_component_weight _ _).trans (max_le ih (by simp))

private lemma nonarchimedean_sum_eq_max {K : Type} [Field K] {v : AbsoluteValue K ℝ}
    (boolean_component_weight : IsNonarchimedean v) {a b : K} (h : v b < v a) : v (a + b) = v a := by
  refine le_antisymm ((boolean_component_weight a b).trans (max_le le_rfl h.le)) ?_
  have h1 := boolean_component_weight (a + b) (-b)
  rw [add_neg_cancel_right, AbsoluteValue.map_neg] at h1
  rcases le_max_iff.mp h1 with h2 | h2
  · exact h2
  · exact absurd h2 (not_le.mpr h)

private lemma base_change_commutes_with_torsion_point {F K : Type} [Field F] [Field K] [Algebra F K] (j : F) :
    (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_3 j).baseChange K = weierstrass_curve_from_j_invariant_valuation_height_bounds_5_3 (algebraMap F K j) := by
  ext <;> simp [weierstrass_curve_from_j_invariant_valuation_height_bounds_5_3, WeierstrassCurve.baseChange, map_div₀, map_ofNat]

private lemma torsion_point_valuation_inverse {K : Type} [Field K] {v : AbsoluteValue K ℝ}
    (boolean_component_weight : IsNonarchimedean v) {t : K} (ht : 1 < v t) :
    minimal_model_condition v (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_3 t) ∧ v (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_3 t).b₈ = (v t)⁻¹ := by
  have hd : v (t - 1728) = v t := by
    rw [sub_eq_add_neg]
    refine nonarchimedean_sum_eq_max boolean_component_weight ?_
    rw [AbsoluteValue.map_neg]
    exact lt_of_le_of_lt (by exact_mod_cast nonarchimedean_nat_absval_le_one boolean_component_weight 1728) ht
  have hvt : 0 < v t := one_pos.trans ht
  have moller_character_formula : t - 1728 ≠ 0 := by
    intro h
    rw [h, map_zero] at hd
    exact hvt.ne hd
  have hd' : v (t - 1728 + 1296) = v t := by
    rw [nonarchimedean_sum_eq_max boolean_component_weight, hd]
    rw [hd]
    exact lt_of_le_of_lt (by exact_mod_cast nonarchimedean_nat_absval_le_one boolean_component_weight 1296) ht
  have coeff_integrality : (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_3 t).b₈ = -(t - 1728 + 1296) / (t - 1728) ^ 2 := by
    simp only [weierstrass_curve_from_j_invariant_valuation_height_bounds_5_3, WeierstrassCurve.b₈]
    field_simp
    ring
  have h_b8_inv : v (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_3 t).b₈ = (v t)⁻¹ := by
    rw [coeff_integrality, map_div₀, AbsoluteValue.map_neg, map_pow, hd', hd]
    field_simp
  have h_ineq_72 : v (72 : K) ≤ 1 := by exact_mod_cast nonarchimedean_nat_absval_le_one boolean_component_weight 72
  have h4 : v (4 : K) ≤ 1 := by exact_mod_cast nonarchimedean_nat_absval_le_one boolean_component_weight 4
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, h_b8_inv⟩
  · simp [weierstrass_curve_from_j_invariant_valuation_height_bounds_5_3, WeierstrassCurve.b₂]
  · have : (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_3 t).b₄ = -72 / (t - 1728) := by
      simp only [weierstrass_curve_from_j_invariant_valuation_height_bounds_5_3, WeierstrassCurve.b₄]
      ring
    rw [this, map_div₀, AbsoluteValue.map_neg, hd, h_b8_inv, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr hvt.le) h_ineq_72
  · have : (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_3 t).b₆ = -4 / (t - 1728) := by
      simp only [weierstrass_curve_from_j_invariant_valuation_height_bounds_5_3, WeierstrassCurve.b₆]
      ring
    rw [this, map_div₀, AbsoluteValue.map_neg, hd, h_b8_inv, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr hvt.le) h4
  · rw [h_b8_inv]
    exact inv_lt_one_of_one_lt₀ ht
  · intro h
    rw [h, map_zero] at h_b8_inv
    exact (inv_pos.mpr hvt).ne h_b8_inv

private lemma height_invariant_under_galois_valuation_height_bounds_5 {F : Type} [Field F] (W : WeierstrassCurve F)
    (v : AbsoluteValue (AlgebraicClosure F) ℝ) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (hσ : ∀ x, v (σ x) = v x) (Q : weierstrass_points_algebraic_closure W) :
    local_height_point v (W.baseChange (AlgebraicClosure F)) (galois_action_on_weierstrass_points W σ Q) =
      local_height_point v (W.baseChange (AlgebraicClosure F)) Q := by
  cases Q with
  | zero => rfl
  | some x y h =>
    simp only [local_height_point, galois_action_on_weierstrass_points, Affine.Point.map_some, Affine.Point.xRep_some]
    simp [hσ]

private lemma height_negation_invariant {K : Type} [Field K] (v : AbsoluteValue K ℝ)
    (W : WeierstrassCurve K) {s : ℤ} (hs : s = 1 ∨ s = -1) (P : W.toAffine.Point) :
    local_height_point v W (s • P) = local_height_point v W P := by
  rcases hs with rfl | rfl
  · rw [one_smul]
  · simp [local_height_point]

private lemma linear_map_scalar_classification {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (G : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p)) (u : Fin 2 → ZMod p)
    (h : ∀ a, (∃ c : ZMod p, G a - a = c • u) ∨ ∃ c : ZMod p, G a + a = c • u) :
    ∃ s : ZMod p, (s = 1 ∨ s = -1) ∧ ∀ a, ∃ c : ZMod p, G a = s • a + c • u := by
  set S := Submodule.span (ZMod p) {u}
  have hmem : ∀ x, x ∈ S ↔ ∃ c : ZMod p, x = c • u := fun x => by
    rw [Submodule.mem_span_singleton]
    exact ⟨fun ⟨c, hc⟩ => ⟨c, hc.symm⟩, fun ⟨c, hc⟩ => ⟨c, hc.symm⟩⟩
  have h' : ∀ a, G a - a ∈ S ∨ G a + a ∈ S := fun a => by
    rcases h a with hc | hc
    · exact Or.inl ((hmem _).2 hc)
    · exact Or.inr ((hmem _).2 hc)
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have product_in_ideal_level_two : ∀ x, (2 : ZMod p) • x ∈ S → x ∈ S := fun x hx => by
    have := S.smul_mem (2 : ZMod p)⁻¹ hx
    rwa [smul_smul, inv_mul_cancel₀ h2, one_smul] at this
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, a₀ ∉ S := by
    by_contra cubic_diophantine_bound_for_helper_fn
    push Not at cubic_diophantine_bound_for_helper_fn
    obtain ⟨c₀, h₀⟩ := (hmem _).1 (cubic_diophantine_bound_for_helper_fn (Pi.single 0 1))
    obtain ⟨c₁, h₁⟩ := (hmem _).1 (cubic_diophantine_bound_for_helper_fn (Pi.single 1 1))
    have block_matrix_product_first_entry := congrFun h₀ 0
    have h_upper_unipotent_apply := congrFun h₀ 1
    have h_block_one := congrFun h₁ 1
    simp only [Pi.single_eq_same, Pi.smul_apply, smul_eq_mul] at block_matrix_product_first_entry h_upper_unipotent_apply h_block_one
    rw [Pi.single_eq_of_ne (by decide)] at h_upper_unipotent_apply
    have hc₀ : c₀ ≠ 0 := by
      rintro rfl
      simp at block_matrix_product_first_entry
    have hu1 : u 1 = 0 := (mul_eq_zero.mp h_upper_unipotent_apply.symm).resolve_left hc₀
    rw [hu1, mul_zero] at h_block_one
    exact one_ne_zero h_block_one
  have h_unipotent_radical_subgroup : G u ∈ S := by
    rcases h' u with hu | hu
    · have := S.add_mem hu (Submodule.mem_span_singleton_self u)
      rwa [sub_add_cancel] at this
    · have := S.sub_mem hu (Submodule.mem_span_singleton_self u)
      rwa [add_sub_cancel_right] at this
  have h_log_height_5 : ∀ x ∈ S, G x ∈ S := fun x hx => by
    obtain ⟨c, rfl⟩ := (hmem _).1 hx
    rw [show G (c • u) = c • G u from ZMod.map_smul G c u]
    exact S.smul_mem c h_unipotent_radical_subgroup
  rcases h' a₀ with h0 | h0
  · refine ⟨1, Or.inl rfl, fun a => ?_⟩
    suffices hs : G a - a ∈ S by
      obtain ⟨c, hc⟩ := (hmem _).1 hs
      exact ⟨c, by rw [one_smul, ← hc]; abel⟩
    by_cases ha : a ∈ S
    · exact S.sub_mem (h_log_height_5 a ha) ha
    rcases h' a with h1 | h1
    · exact h1
    exfalso
    rcases h' (a + a₀) with h3 | h3
    · apply ha
      apply product_in_ideal_level_two
      have : (2 : ZMod p) • a = (G a + a) + (G a₀ - a₀) - (G (a + a₀) - (a + a₀)) := by
        rw [map_add]
        module
      rw [this]
      exact S.sub_mem (S.add_mem h1 h0) h3
    · apply ha₀
      apply product_in_ideal_level_two
      have : (2 : ZMod p) • a₀ = (G (a + a₀) + (a + a₀)) - (G a + a) - (G a₀ - a₀) := by
        rw [map_add]
        module
      rw [this]
      exact S.sub_mem (S.sub_mem h3 h1) h0
  · refine ⟨-1, Or.inr rfl, fun a => ?_⟩
    suffices hs : G a + a ∈ S by
      obtain ⟨c, hc⟩ := (hmem _).1 hs
      exact ⟨c, by rw [neg_one_smul, ← hc]; abel⟩
    by_cases ha : a ∈ S
    · exact S.add_mem (h_log_height_5 a ha) ha
    rcases h' a with h1 | h1
    swap
    · exact h1
    exfalso
    rcases h' (a + a₀) with h3 | h3
    · apply ha₀
      apply product_in_ideal_level_two
      have : (2 : ZMod p) • a₀ = (G a - a) + (G a₀ + a₀) - (G (a + a₀) - (a + a₀)) := by
        rw [map_add]
        module
      rw [this]
      exact S.sub_mem (S.add_mem h1 h0) h3
    · apply ha
      apply product_in_ideal_level_two
      have : (2 : ZMod p) • a = (G (a + a₀) + (a + a₀)) - (G a - a) - (G a₀ + a₀) := by
        rw [map_add]
        module
      rw [this]
      exact S.sub_mem (S.sub_mem h3 h1) h0

private lemma zmod_char_p_smul_zero {p : ℕ} [Fact p.Prime] (a : Fin 2 → ZMod p) : p • a = 0 := by
  ext i
  simp [nsmul_eq_mul]

private lemma p_torsion_subgroup_image_equality {F : Type} [Field F] {W : WeierstrassCurve F}
    {p : ℕ} [Fact p.Prime] {e e₀ : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure W}
    (he₀ : full_p_torsion_embedding W p e₀)
    (he : full_p_torsion_embedding W p e) :
    (Finset.univ.erase 0).image e₀ = (Finset.univ.erase 0).image e := by
  have key : ∀ e' : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure W, full_p_torsion_embedding W p e' →
      ∀ T, T ∈ (Finset.univ.erase 0).image e' ↔ T ≠ 0 ∧ p • T = 0 := by
    intro e' coroot_commutes_with_other_e T
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨fun h => ha (coroot_commutes_with_other_e.1 (by rw [h, map_zero])), ?_⟩
      rw [← map_nsmul, zmod_char_p_smul_zero, map_zero]
    · rintro ⟨hT, hpT⟩
      obtain ⟨a, rfl⟩ := coroot_commutes_with_other_e.2 T hpT
      exact ⟨a, fun h => hT (by rw [h, map_zero]), rfl⟩
  ext T
  rw [key e₀ he₀, key e he]

private lemma product_over_torsion_points_invariant {F : Type} [Field F] {W : WeierstrassCurve F}
    {p : ℕ} [Fact p.Prime] {e e₀ : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure W}
    (he₀ : full_p_torsion_embedding W p e₀)
    (he : full_p_torsion_embedding W p e) (f : weierstrass_points_algebraic_closure W → AlgebraicClosure F) :
    ∏ a ∈ Finset.univ.erase 0, f (e₀ a) = ∏ a ∈ Finset.univ.erase 0, f (e a) := by
  rw [← Finset.prod_image (f := f) (g := e₀) (by intro x _ y _ hxy; exact he₀.1 hxy),
    ← Finset.prod_image (f := f) (g := e) (by intro x _ y _ hxy; exact he.1 hxy),
    p_torsion_subgroup_image_equality he₀ he]

private lemma height_one_spectrum_abs_norm_gt_one {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) :
    (1 : ℝ) < Ideal.absNorm w.asIdeal := by
  have h0 : Ideal.absNorm w.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact w.ne_bot
  have h1 : Ideal.absNorm w.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]
    exact w.isPrime.ne_top
  exact_mod_cast (show 1 < Ideal.absNorm w.asIdeal by omega)

theorem main_theorem_p_torsion_galois_bound : main_theorem_part_one_valuation_height_bounds_5 := by
  intro point_bound h_galois_factorization h_extra_28 h_intro_46 h_intro_34 h_equivariant_perm F _ _ W p _ w e hΔ p_ge_five hwp he degree_bound_eq_2
  obtain ⟨v, D, h_denominator_one⟩ := point_bound F w
  obtain ⟨hna, -, h_boolean_weight, obtain_fourth, -⟩ := id h_denominator_one
  have hp : p.Prime := Fact.out
  have hp0 : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h_deficiency_pos : 0 < local_deficiency w (p : F) := by
    have h0 : w.valuation F (p : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr hp0
    have h1 : WithZero.log (w.valuation F (p : F)) <
        WithZero.log (1 : WithZero (Multiplicative ℤ)) :=
      (WithZero.log_lt_log h0 one_ne_zero).mpr hwp
    simp only [WithZero.log_one] at h1
    simp only [local_deficiency]
    omega
  have hP : (25 : ℤ) ≤ (p : ℤ) ^ 2 := by
    have : (5 : ℤ) ≤ p := by exact_mod_cast p_ge_five
    nlinarith
  have h_j_bound_result : local_deficiency w (j_invariant_variant W) < 0 := by
    by_contra h
    push Not at h
    nlinarith
  have hj0 : j_invariant_variant W ≠ 0 := by
    intro h
    rw [h] at h_j_bound_result
    simp [local_deficiency] at h_j_bound_result
  set q : ℝ := (Ideal.absNorm w.asIdeal : ℝ) with h_def_q
  have hq : 1 < q := height_one_spectrum_abs_norm_gt_one w
  have h_j_bound : v (algebraMap F _ (j_invariant_variant W)) = q ^ (-local_deficiency w (j_invariant_variant W)) := h_boolean_weight _ hj0
  have h_j_inv_gt_one : 1 < v (algebraMap F _ (j_invariant_variant W)) := by
    rw [h_j_bound]
    exact one_lt_zpow₀ hq (by omega)
  have hvp : v (p : AlgebraicClosure F) = q ^ (-local_deficiency w (p : F)) := by
    rw [← map_natCast (algebraMap F (AlgebraicClosure F))]
    exact h_boolean_weight _ hp0
  have h_lt_one : v (p : AlgebraicClosure F) < 1 := by
    rw [hvp]
    exact zpow_lt_one_of_neg₀ hq (by omega)
  have h_j_not_1728 : j_invariant_variant W ≠ 1728 := by
    intro h
    have h1 := nonarchimedean_nat_absval_le_one hna 1728
    rw [h, map_ofNat] at h_j_inv_gt_one
    push_cast at h1
    linarith
  obtain ⟨-, -, φ, h_phi_nonzero_2, h_phi_exists_2⟩ := h_extra_28 F W hΔ hj0 h_j_not_1728
  have extended_node_to_base : minimal_model_condition v ((weierstrass_curve_from_j_invariant_valuation_height_bounds_5_3 (j_invariant_variant W)).baseChange (AlgebraicClosure F)) ∧
      v ((weierstrass_curve_from_j_invariant_valuation_height_bounds_5_3 (j_invariant_variant W)).baseChange (AlgebraicClosure F)).b₈ =
        (v (algebraMap F _ (j_invariant_variant W)))⁻¹ := by
    rw [base_change_commutes_with_torsion_point]
    exact torsion_point_valuation_inverse hna h_j_inv_gt_one
  set e' : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_3 (j_invariant_variant W)) :=
    φ.toAddMonoidHom.comp e with comp_eq_x
  have coroot_commutes_with_other_e : Function.Injective e' := φ.injective.comp he.1
  have h_order_eq : ∀ a, a ≠ 0 → addOrderOf (e a) = p := fun a ha => by
    rw [addOrderOf_injective e he.1 a]
    exact addOrderOf_eq_prime (zmod_char_p_smul_zero a) ha
  have h_ratio_in_oval : ∀ a, a ≠ 0 →
      (∀ c : ZMod p,
        local_height_point v ((weierstrass_curve_from_j_invariant_valuation_height_bounds_5_3 (j_invariant_variant W)).baseChange (AlgebraicClosure F)) (e' (c • a)) = 1) →
      v (algebraMap F _ (j_invariant_variant W)) ^ (p - 1) ≤
        v (division_polynomial_product (W.baseChange (AlgebraicClosure F)) p (e a)) := by
    intro a ha hpos
    have add_order_eq_n : addOrderOf (e' a) = p := by
      rw [addOrderOf_injective e' coroot_commutes_with_other_e a]
      exact addOrderOf_eq_prime (zmod_char_p_smul_zero a) ha
    have h := h_intro_34 (AlgebraicClosure F) v
      ((weierstrass_curve_from_j_invariant_valuation_height_bounds_5_3 (j_invariant_variant W)).baseChange (AlgebraicClosure F)) p (e' a) hna
      extended_node_to_base.1 hp p_ge_five h_lt_one add_order_eq_n (fun k => by
        rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p)]
        exact hpos _)
    rw [h_phi_exists_2 p (e a) (h_order_eq a ha)]
    rw [extended_node_to_base.2, inv_pow] at h
    have h_diag_im_lower_bound : 0 < v (algebraMap F _ (j_invariant_variant W)) ^ (p - 1) := by positivity
    rw [le_mul_inv_iff₀ h_diag_im_lower_bound, one_mul] at h
    exact h
  rcases h_intro_46 (AlgebraicClosure F) v ((weierstrass_curve_from_j_invariant_valuation_height_bounds_5_3 (j_invariant_variant W)).baseChange (AlgebraicClosure F)) p e'
    hna extended_node_to_base.1
    (by omega) coroot_commutes_with_other_e with cubic_diophantine_bound_for_helper_fn | ⟨u, hu, has_deriv_at_smul_single, h_c_prime⟩
  · exfalso
    obtain ⟨e₀, he₀, H_product_rule⟩ := h_equivariant_perm F W p hΔ (by omega)
    rw [product_over_torsion_points_invariant he₀ he] at H_product_rule
    have boolean_component_weight := congrArg v H_product_rule
    rw [map_one, map_mul, map_pow, map_prod] at boolean_component_weight
    have hb : ∀ a ∈ Finset.univ.erase (0 : Fin 2 → ZMod p),
        v (algebraMap F _ (j_invariant_variant W)) ^ (p - 1) ≤
          v (division_polynomial_product (W.baseChange (AlgebraicClosure F)) p (e a)) :=
      fun a ha => h_ratio_in_oval a (Finset.ne_of_mem_erase ha) (fun c => cubic_diophantine_bound_for_helper_fn _)
    have hle := Finset.prod_le_prod₀ (fun a _ => by positivity) hb
    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fun, ZMod.card, Fintype.card_fin] at hle
    have h_card_sum_2 := mul_le_mul_of_nonneg_left hle
      (by positivity : (0 : ℝ) ≤ v (p : AlgebraicClosure F) ^ (12 * (p - 1)))
    rw [boolean_component_weight, hvp, h_j_bound, ← pow_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul,
      ← zpow_add₀ (by positivity)] at h_card_sum_2
    have exp_nilpotent_intertiner : 0 < -local_deficiency w (p : F) * ((12 * (p - 1) : ℕ) : ℤ) +
        -local_deficiency w (j_invariant_variant W) * (((p - 1) * (p ^ 2 - 1) : ℕ) : ℤ) := by
      have h1 : 1 ≤ p := by omega
      have h2 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (by omega)
      push_cast [Nat.cast_sub h1, Nat.cast_sub h2]
      have h3 : (0 : ℤ) < (p : ℤ) - 1 := by
        have : (5 : ℤ) ≤ p := by exact_mod_cast p_ge_five
        omega
      nlinarith
    exact absurd h_card_sum_2 (not_le.mpr (one_lt_zpow₀ hq exp_nilpotent_intertiner))
  · refine ⟨v, D, u, h_denominator_one, hu, h_ratio_in_oval u hu has_deriv_at_smul_single, ?_,
      fun ζ hζ => h_galois_factorization F w p v D ζ hp h_denominator_one hwp hζ⟩
    intro σ hσ
    have h_supported_2 := obtain_fourth σ hσ
    obtain ⟨s, hs, phi_comp_i_eq_s⟩ := h_phi_nonzero_2 σ
    have h_g_d_c : ∀ a, ∃ b, e b = galois_action_on_weierstrass_points W σ (e a) := fun a => by
      obtain ⟨b, hb⟩ := he.2 (galois_action_on_weierstrass_points W σ (e a)) (by
        rw [← map_nsmul, ← map_nsmul, zmod_char_p_smul_zero, map_zero, map_zero])
      exact ⟨b, hb⟩
    choose g hg using h_g_d_c
    let G : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) :=
      { toFun := g
        map_zero' := he.1 (by rw [hg, map_zero, map_zero])
        map_add' := fun a b => he.1 (by rw [map_add, hg, hg, hg, map_add, map_add]) }
    have hpos : ∀ a,
        local_height_point v ((weierstrass_curve_from_j_invariant_valuation_height_bounds_5_3 (j_invariant_variant W)).baseChange (AlgebraicClosure F)) (e' (g a)) =
        local_height_point v ((weierstrass_curve_from_j_invariant_valuation_height_bounds_5_3 (j_invariant_variant W)).baseChange (AlgebraicClosure F)) (e' a) := fun a => by
      change local_height_point _ _ (φ (e (g a))) = local_height_point _ _ (φ (e a))
      rw [hg, phi_comp_i_eq_s, height_negation_invariant _ _ hs, height_invariant_under_galois_valuation_height_bounds_5 (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_3 (j_invariant_variant W)) v σ h_supported_2]
    obtain ⟨s', hs', hG⟩ := linear_map_scalar_classification (by omega) G u (fun a => h_c_prime (g a) a (hpos a))
    refine ⟨s', hs', fun a => ?_⟩
    obtain ⟨c, hc⟩ := hG a
    exact ⟨c, by rw [← hg]; exact congrArg e hc⟩

end valuation_height_bounds_4
