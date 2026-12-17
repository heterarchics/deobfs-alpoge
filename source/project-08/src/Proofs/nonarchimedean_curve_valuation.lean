module

public import Proofs.weierstrass_valuation_chord

@[expose] public section

namespace valuation_height_bounds_4

open WeierstrassCurve WeierstrassCurve.Affine Finset

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}

private lemma nonarch_val_eq_max_when_lt (boolean_component_weight : IsNonarchimedean v) {a b : K} (h : v b < v a) :
    v (a + b) = v a :=
  boolean_component_weight.add_eq_left_of_lt v.map_neg h

private lemma nonarch_val_sum_lt_bound (boolean_component_weight : IsNonarchimedean v) {a b : K} {c : ℝ} (ha : v a < c)
    (hb : v b < c) : v (a + b) < c :=
  (boolean_component_weight a b).trans_lt (max_lt ha hb)

private lemma nonarch_val_nat_le_one (boolean_component_weight : IsNonarchimedean v) (n : ℕ) : v (n : K) ≤ 1 :=
  boolean_component_weight.apply_natCast_le_one (by simp) (by simp)

private lemma nonarch_val_nat_mul_le (boolean_component_weight : IsNonarchimedean v) (n : ℕ) (a : K) : v (n * a) ≤ v a := by
  rw [map_mul]
  exact mul_le_of_le_one_left (v.nonneg a) (nonarch_val_nat_le_one boolean_component_weight n)

private lemma weierstrass_delta_eq_b8_val (boolean_component_weight : IsNonarchimedean v) {W : WeierstrassCurve K} (hW : minimal_model_condition v W) :
    v W.Δ = v W.b₈ := by
  obtain ⟨h₂, h₄, h₆, h₈, hb⟩ := hW
  have hβ : 0 < v W.b₈ := v.pos hb
  have e : W.Δ = -(W.b₂ ^ 2 * W.b₈) + ((9 : ℕ) * (W.b₂ * W.b₄ * W.b₆) +
      -((8 : ℕ) * W.b₄ ^ 3) + -((27 : ℕ) * W.b₆ ^ 2)) := by
    rw [Δ]
    push_cast
    ring
  have h4 : v W.b₄ ^ 2 < v W.b₈ := by nlinarith [v.nonneg W.b₄]
  have reduction_coordinate_height_dichotomy : v W.b₆ ^ 2 < v W.b₈ := by nlinarith [v.nonneg W.b₆]
  rw [e, nonarch_val_eq_max_when_lt boolean_component_weight] <;> simp only [v.map_neg, map_mul, map_pow, h₂, one_pow, one_mul]
  refine nonarch_val_sum_lt_bound boolean_component_weight (nonarch_val_sum_lt_bound boolean_component_weight ((nonarch_val_nat_mul_le boolean_component_weight _ _).trans_lt ?_) ?_) ?_
  · rw [map_mul, map_mul, h₂, one_mul]
    nlinarith [v.nonneg W.b₄, v.nonneg W.b₆]
  · rw [v.map_neg]
    refine (nonarch_val_nat_mul_le boolean_component_weight _ _).trans_lt ?_
    rw [map_pow]
    nlinarith [v.nonneg W.b₄]
  · rw [v.map_neg]
    refine (nonarch_val_nat_mul_le boolean_component_weight _ _).trans_lt ?_
    rwa [map_pow]

private lemma weierstrass_x4_val_mid_range (boolean_component_weight : IsNonarchimedean v) {W : WeierstrassCurve K}
    (hW : minimal_model_condition v W) {x : K} (hlo : √(v W.b₈) < v x) (hhi : v x < 1) :
    v (weierstrass_cubic_polynomial W x) = v x ^ 2 := by
  obtain ⟨h₂, h₄, h₆, h₈, hb⟩ := hW
  have hx : 0 < v x := (Real.sqrt_nonneg _).trans_lt hlo
  have hsq : v W.b₈ < v x ^ 2 := by
    have := pow_lt_pow_left₀ hlo (Real.sqrt_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt (v.nonneg _)] at this
  have e : weierstrass_cubic_polynomial W x = W.b₂ * x ^ 2 + ((4 : ℕ) * x ^ 3 + (2 : ℕ) * (W.b₄ * x) + W.b₆) := by
    unfold weierstrass_cubic_polynomial
    push_cast
    ring
  rw [e, nonarch_val_eq_max_when_lt boolean_component_weight] <;> simp only [map_mul, map_pow, h₂, one_mul]
  refine nonarch_val_sum_lt_bound boolean_component_weight (nonarch_val_sum_lt_bound boolean_component_weight ((nonarch_val_nat_mul_le boolean_component_weight _ _).trans_lt ?_)
    ((nonarch_val_nat_mul_le boolean_component_weight _ _).trans_lt ?_)) (h₆.trans_lt hsq)
  · rw [map_pow]
    nlinarith [pow_pos hx 2]
  · rw [map_mul]
    nlinarith [v.nonneg W.b₄]

private lemma weierstrass_x4_val_high_range (boolean_component_weight : IsNonarchimedean v) {W : WeierstrassCurve K}
    (hW : minimal_model_condition v W) {x : K} (hx : 1 ≤ v x) :
    v (x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) = v x ^ 4 := by
  obtain ⟨h₂, h₄, h₆, h₈, hb⟩ := hW
  have h1 : 1 ≤ v x ^ 2 := one_le_pow₀ hx
  have e : x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈ =
      x ^ 4 + (-(W.b₄ * x ^ 2) + -((2 : ℕ) * (W.b₆ * x)) + -W.b₈) := by
    push_cast
    ring
  rw [e, nonarch_val_eq_max_when_lt boolean_component_weight] <;> simp only [map_pow]
  refine nonarch_val_sum_lt_bound boolean_component_weight (nonarch_val_sum_lt_bound boolean_component_weight ?_ ?_) ?_ <;> rw [v.map_neg]
  · rw [map_mul, map_pow]
    nlinarith [v.nonneg W.b₄]
  · refine (nonarch_val_nat_mul_le boolean_component_weight _ _).trans_lt ?_
    rw [map_mul]
    nlinarith [v.nonneg W.b₆]
  · nlinarith

private lemma weierstrass_point_doubling_val_product [DecidableEq K] (boolean_component_weight : IsNonarchimedean v)
    {W : WeierstrassCurve K} (hW : minimal_model_condition v W) {P : W.toAffine.Point} (hP : P ≠ 0)
    (two_p_ne_zero : P + P ≠ 0) (hx : 1 ≤ v (P.xRep 0)) :
    v (weierstrass_cubic_polynomial W (P.xRep 0)) * v ((P + P).xRep 0) = v (P.xRep 0) ^ 4 := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h =>
    have hy : y ≠ W.toAffine.negY x y := fun hy ↦ two_p_ne_zero (Point.add_self_of_Y_eq hy)
    have hψ : weierstrass_cubic_polynomial W x ≠ 0 := (den_duplication_eq_zero_iff h.1).not.mpr hy
    simp only [Point.xRep_add_self_of_Y_ne h hy, Point.xRep_some, Matrix.cons_val_zero] at hx ⊢
    rw [← weierstrass_x4_val_high_range boolean_component_weight hW hx, ← map_mul]
    congr 1
    exact mul_div_cancel₀ _ hψ

private lemma weierstrass_torsion_one_implies_val_ge_one {W : WeierstrassCurve K} (hW : minimal_model_condition v W)
    {P : W.toAffine.Point} (h : local_height_point v W P = 1) : 1 ≤ v (P.xRep 0) := by
  have hs : √(v W.b₈) < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using hW.2.2.2.1)
  by_contra hlt
  rw [not_le] at hlt
  have : local_height_point v W P < 1 := max_lt (min_lt_of_left_lt hlt) hs
  exact this.ne h

private lemma weierstrass_mid_range_x_val_eq_height {W : WeierstrassCurve K} {P : W.toAffine.Point}
    (hlo : √(v W.b₈) < local_height_point v W P) (hhi : local_height_point v W P < 1) :
    v (P.xRep 0) = local_height_point v W P := by
  unfold local_height_point at hlo hhi ⊢
  rw [max_eq_left (le_of_lt (lt_max_iff.mp hlo |>.resolve_right (lt_irrefl _)))] at hhi ⊢
  rw [min_eq_left (by by_contra h; rw [min_eq_right (not_le.mp h).le] at hhi; exact hhi.false)]

private lemma double_mod_p_in_range {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) {k : ℕ} (hk : k ∈ Ico 1 p) :
    2 * k % p ∈ Ico 1 p := by
  rw [mem_Ico] at hk ⊢
  refine ⟨Nat.pos_of_ne_zero fun h ↦ ?_, Nat.mod_lt _ hp.pos⟩
  rcases (Nat.Prime.dvd_mul hp).mp (Nat.dvd_of_mod_eq_zero h) with h2 | hk'
  · exact absurd (Nat.le_of_dvd two_pos h2) (by omega)
  · exact absurd (Nat.le_of_dvd (by omega) hk') (by omega)

private lemma double_mod_p_injective {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    Set.InjOn (fun k ↦ 2 * k % p) (Ico 1 p) := by
  intro a ha b hb hab
  simp only [coe_Ico, Set.mem_Ico] at ha hb
  have hc : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).mpr (by omega)
  have := Nat.ModEq.cancel_left_of_coprime hc hab
  rwa [Nat.ModEq, Nat.mod_eq_of_lt ha.2, Nat.mod_eq_of_lt hb.2] at this

private lemma prod_reindex_double_mod_p {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (g : ℕ → ℝ) :
    ∏ k ∈ Ico 1 p, g (2 * k % p) = ∏ k ∈ Ico 1 p, g k := by
  rw [← prod_image (double_mod_p_injective hp hp3)]
  congr 1
  refine eq_of_subset_of_card_le (fun j hj ↦ ?_) (card_image_of_injOn (double_mod_p_injective hp hp3)).ge
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
  exact double_mod_p_in_range hp hp3 hk

theorem local_height_to_torsion_bound : local_height_and_multiplicative_bound_imply_torsion_height := by
  intro h_intro_61 h_intro_var_44 K _ v W boolean_component_weight hW p T hp hp3 hT
  classical
  set β := v W.b₈
  have beta_ne_zero : 0 < β := v.pos hW.2.2.2.2
  have one_le_exp_beta : β < 1 := hW.2.2.2.1
  have hs1 : √β ≤ 1 := Real.sqrt_le_one.mpr one_le_exp_beta.le
  set f : ℕ → ℝ := fun k ↦ local_height_point v W (k • T) with hf
  have nonzero_neq_implies_zero : f 0 = 1 := by simp [hf, local_height_point, hW.2.2.2.1.le]
  have f_p : f p = 1 := by simp [hf, ← hT, addOrderOf_nsmul_eq_zero, local_height_point, hW.2.2.2.1.le]
  have f_k_bounds : ∀ k, √β ≤ f k ∧ f k ≤ 1 := fun k ↦
    ⟨le_max_right _ _, max_le (min_le_right _ _) hs1⟩
  have multiset_pair_eq : ∀ k, ({f (k + 2), f k} : Multiset ℝ) =
      {min (f (k + 1)) (f 1) / max (f (k + 1)) (f 1),
        max (f (k + 1) * f 1) (β / (f (k + 1) * f 1))} := by
    intro k
    have h := h_intro_61 K v W boolean_component_weight hW ((k + 1) • T) T (f (k + 1)) (f 1) rfl (by simp [hf])
    rw [succ_nsmul T k, add_sub_cancel_right, ← succ_nsmul, ← succ_nsmul] at h
    exact h
  have scalar_t_nonzero : ∀ k ∈ Ico 1 p, k • T ≠ 0 := fun k hk ↦
    nsmul_ne_zero_of_lt_addOrderOf (by have := (mem_Ico.mp hk).1; omega) (hT ▸ (mem_Ico.mp hk).2)
  have hΔ : v W.Δ = β := weierstrass_delta_eq_b8_val boolean_component_weight hW
  have h_ratio_in_oval : v (division_polynomial_product W p T) =
      (∏ k ∈ Ico 1 p, v (weierstrass_cubic_polynomial W ((k • T).xRep 0))) ^ 2 / β ^ (p - 1) := by
    rw [division_polynomial_product, map_div₀, map_pow, map_pow, map_prod, hΔ]
  rcases h_intro_var_44 β p f beta_ne_zero one_le_exp_beta hp hp3 nonzero_neq_implies_zero f_p f_k_bounds multiset_pair_eq with cubic_diophantine_bound_for_helper_fn | ⟨opaque_X_property_from_group_data, H_product_rule⟩
  · left
    set g : ℕ → ℝ := fun k ↦ v ((k • T).xRep 0)
    have hg : ∀ k ∈ Ico 1 p, 1 ≤ g k := fun k _ ↦ weierstrass_torsion_one_implies_val_ge_one hW (cubic_diophantine_bound_for_helper_fn k)
    have key : ∀ k ∈ Ico 1 p,
        v (weierstrass_cubic_polynomial W ((k • T).xRep 0)) * g (2 * k % p) = g k ^ 4 := by
      intro k hk
      have h2 : k • T + k • T = (2 * k % p) • T := by
        rw [← add_nsmul, ← two_mul, ← hT, mod_addOrderOf_nsmul]
      have := weierstrass_point_doubling_val_product boolean_component_weight hW (scalar_t_nonzero k hk)
        (h2 ▸ scalar_t_nonzero _ (double_mod_p_in_range hp hp3 hk)) (hg k hk)
      rwa [h2] at this
    have H_product_rule := prod_congr rfl key
    rw [prod_mul_distrib, prod_pow, prod_reindex_double_mod_p hp hp3] at H_product_rule
    set M := ∏ k ∈ Ico 1 p, g k
    have hM : 1 ≤ M := one_le_prod₀ hg
    have hD : 1 ≤ ∏ k ∈ Ico 1 p, v (weierstrass_cubic_polynomial W ((k • T).xRep 0)) := by
      have hD' : ∏ k ∈ Ico 1 p, v (weierstrass_cubic_polynomial W ((k • T).xRep 0)) = M ^ 3 := by
        refine mul_right_cancel₀ (by positivity : M ≠ 0) ?_
        rw [H_product_rule]
        ring
      rw [hD']
      exact one_le_pow₀ hM
    rw [h_ratio_in_oval, div_mul_cancel₀ _ (by positivity)]
    exact one_le_pow₀ hD
  · right
    have hψ : ∀ k ∈ Ico 1 p, v (weierstrass_cubic_polynomial W ((k • T).xRep 0)) = f k ^ 2 := by
      intro k hk
      obtain ⟨hlo, hhi⟩ := opaque_X_property_from_group_data k hk
      have hx := weierstrass_mid_range_x_val_eq_height hlo hhi
      rw [weierstrass_x4_val_mid_range boolean_component_weight hW (hx ▸ hlo) (hx ▸ hhi), hx]
    have exp_nilpotent_intertiner : p ^ 2 - 1 = p * (p - 1) + (p - 1) := by
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      simp only [add_tsub_cancel_right]
      ring_nf
      omega
    rw [h_ratio_in_oval, prod_congr rfl hψ, prod_pow, div_pow, ← pow_mul, ← pow_mul,
      show 2 * (2 * p) = 4 * p by ring, H_product_rule, div_eq_iff (by positivity), ← pow_mul, ← pow_add,
      exp_nilpotent_intertiner, mul_comm (p - 1) p, add_comm]

end valuation_height_bounds_4
