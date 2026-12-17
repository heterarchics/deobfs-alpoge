import Proofs.germ_height_bound

noncomputable section
namespace bounded_height_framework_2.V.height_bound_roth_theorem
open NumberField Module bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.distance_completeness
open diophantine_approximation_height_bounds (is_scalar_tower_map)

namespace iterated_exp_bounds

private theorem bounded_algebraic_dependence_degree_monotone {e e' : ℕ} {σ F : Type} [CommRing F] {t : σ → F} (h : e ≤ e')
    (ht : has_small_degree_annihilator e t) : has_small_degree_annihilator e' t := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := ht
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem monotone_iterated_exp_bounds_3 {e e' : ℕ → ℕ → ℕ} {err err' : ℕ → ℕ → ℝ → ℝ} (h : main_estimate_valuation_wronskian_derivation_main e err)
    (he : ∀ g d, e g d ≤ e' g d) (h_sum_bound_4 : ∀ g d L, 1 ≤ d → 0 ≤ L → err g d L ≤ err' g d L) :
    main_estimate_valuation_wronskian_derivation_main e' err' := by
  intro g k _ _ V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F _ _ _ P hP
  rcases h g k V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F P hP with hx | hb
  · exact Or.inl (bounded_algebraic_dependence_degree_monotone (he _ _) hx)
  · refine Or.inr fun c T D hh hc hD =>
      (hb c T D hh hc hD).trans (add_le_add le_rfl (h_sum_bound_4 _ _ _ ?_ ?_))
    · exact Module.finrank_pos
    · apply Real.log_nonneg
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private theorem error_bound_monotonicity_iterated_exp_bounds {e e' : ℕ → ℕ → ℕ → ℕ} {err err' : ℕ → ℕ → ℕ → ℝ → ℝ} (h : diophantine_approximation_bound_height_bound_roth_theorem e err)
    (he : ∀ g j d, e g j d ≤ e' g j d) (h_sum_bound_4 : ∀ g j d L, 1 ≤ d → 0 ≤ L → err g j d L ≤ err' g j d L) :
    diophantine_approximation_bound_height_bound_roth_theorem e' err' := by
  intro g j k _ _ V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F _ _ _ P hP
  rcases h g j k V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F P hP with hx | hb
  · exact Or.inl (bounded_algebraic_dependence_degree_monotone (he _ _ _) hx)
  · refine Or.inr fun c T D hh hc hD =>
      (hb c T D hh hc hD).trans (add_le_add le_rfl (h_sum_bound_4 _ _ _ _ ?_ ?_))
    · exact Module.finrank_pos
    · apply Real.log_nonneg
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private theorem nat_le_two_pow_algebraic_independence_bounding (n : ℕ) : n ≤ 2 ^ n := (Nat.lt_two_pow_self (n := n)).le

private theorem sum_two_pows_le_two_pow_sum {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    2 ^ x + 2 ^ y ≤ 2 ^ (x + y) := by
  have h1 : 2 ≤ 2 ^ x := by simpa using Nat.pow_le_pow_right (show 0 < 2 by norm_num) hx
  have h2 : 2 ≤ 2 ^ y := by simpa using Nat.pow_le_pow_right (show 0 < 2 by norm_num) hy
  rw [pow_add]
  nlinarith

private theorem n_le_opaque_fn : ∀ (h x : ℕ), x ≤ is_scalar_tower_map h x
  | 0, _ => le_rfl
  | h + 1, x => (n_le_opaque_fn h x).trans (nat_le_two_pow_algebraic_independence_bounding _)

private theorem f_h_monotone : ∀ (h : ℕ) {x y : ℕ}, x ≤ y → is_scalar_tower_map h x ≤ is_scalar_tower_map h y
  | 0, _, _, hxy => hxy
  | h + 1, _, _, hxy => Nat.pow_le_pow_right (by norm_num) (f_h_monotone h hxy)

private theorem iterated_exp_superadditive :
    ∀ (h : ℕ) {x y : ℕ}, 1 ≤ x → 1 ≤ y → is_scalar_tower_map h x + is_scalar_tower_map h y ≤ is_scalar_tower_map h (x + y)
  | 0, _, _, _, _ => le_rfl
  | h + 1, x, y, hx, hy =>
    (sum_two_pows_le_two_pow_sum (hx.trans (n_le_opaque_fn h x)) (hy.trans (n_le_opaque_fn h y))).trans
      (Nat.pow_le_pow_right (by norm_num) (iterated_exp_superadditive h hx hy))

private theorem iterated_exp_supermultiplicative (h : ℕ) {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    is_scalar_tower_map (h + 1) x * is_scalar_tower_map (h + 1) y ≤ is_scalar_tower_map (h + 1) (x + y) := by
  change 2 ^ is_scalar_tower_map h x * 2 ^ is_scalar_tower_map h y ≤ 2 ^ is_scalar_tower_map h (x + y)
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by norm_num) (iterated_exp_superadditive h hx hy)

private theorem iterated_exp_succ_unfold (h x : ℕ) : is_scalar_tower_map (h + 1) x = is_scalar_tower_map h (2 ^ x) := by
  induction h with
  | zero => rfl
  | succ h ih => exact congrArg (2 ^ ·) ih

private theorem iterated_exp_level5_eq_level4 (x : ℕ) : is_scalar_tower_map 5 x = is_scalar_tower_map 4 (2 ^ x) := iterated_exp_succ_unfold 4 x

private theorem opaque_fn_positive (g k : ℕ) : 1 ≤ threshold_power g k := by
  have : 0 < threshold_power g k := by unfold threshold_power; positivity
  omega

private theorem sum_squared_bound {g b : ℕ} (h : g ≤ b) :
    10 ^ 4 * (b + 1) ^ 3 + threshold_power g 5 + threshold_power g 4 + 2 * b + 160 ≤ 2 * 10 ^ 15 * (b + 1) ^ 5 := by
  unfold threshold_power
  have hq : 1000 * (g + 1) ≤ 1000 * (b + 1) := by omega
  have hb : b ≤ b + 1 := by omega
  have hp : 1 ≤ b + 1 := by omega
  generalize b + 1 = p at hq hb hp ⊢
  have h5 : (1000 * (g + 1)) ^ 5 ≤ 1000 ^ 5 * p ^ 5 := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left hq 5
  have h4 : (1000 * (g + 1)) ^ 4 ≤ 1000 ^ 4 * p ^ 4 := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left hq 4
  have h_iterate_product_bound : p ^ 4 ≤ p ^ 5 := Nat.pow_le_pow_right hp (by norm_num)
  have h_iterate_product_bound_2 : p ^ 3 ≤ p ^ 5 := Nat.pow_le_pow_right hp (by norm_num)
  have h_pow_le_3 : p ≤ p ^ 5 := by simpa using Nat.pow_le_pow_right hp (show 1 ≤ 5 by norm_num)
  nlinarith

private theorem iterated_exp_log_decomposition_bound {z z' x y j n : ℕ} (hz : 1 ≤ z) (hz' : 1 ≤ z') (he : z + z' = Nat.log 2 (j + 1) * x + y)
    (h : x + y ≤ n) : is_scalar_tower_map 4 z + is_scalar_tower_map 4 z' ≤ is_scalar_tower_map 3 ((j + 2) ^ n) := by
  have hl : 2 ^ Nat.log 2 (j + 1) ≤ j + 2 := (Nat.pow_log_le_self 2 (by omega)).trans (by omega)
  refine (iterated_exp_superadditive 4 hz hz').trans ?_
  rw [he, iterated_exp_succ_unfold 3]
  refine f_h_monotone 3 (le_trans ?_ (Nat.pow_le_pow_right (by omega) h))
  rw [pow_add, pow_add, pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hl _) (Nat.pow_le_pow_left (by omega) _)

private theorem iterated_exp_product_log_bound {u c e y j : ℕ} (he : 1 ≤ e) (h : u + (c + 2) + e ≤ y) :
    is_scalar_tower_map 4 (2 ^ u * (2 ^ c + (Nat.log 2 (j + 1) + 1) + 1)) + is_scalar_tower_map 4 e ≤ is_scalar_tower_map 3 ((j + 2) ^ 2 ^ y) := by
  refine iterated_exp_log_decomposition_bound (x := 2 ^ u) (y := 2 ^ u * (2 ^ c + 2) + e) (Nat.one_le_iff_ne_zero.mpr (by positivity)) he
    (by ring) ?_
  have h1 : 2 ^ u + 2 ^ u * (2 ^ c + 2) ≤ 2 ^ (u + (c + 2)) := by
    have : 0 < 2 ^ c := by positivity
    rw [pow_add, pow_add]
    nlinarith [Nat.zero_le (2 ^ u), Nat.mul_le_mul_left (2 ^ u) this]
  calc _ ≤ 2 ^ (u + (c + 2)) + 2 ^ e := by
        have := nat_le_two_pow_algebraic_independence_bounding e
        omega
    _ ≤ 2 ^ (u + (c + 2) + e) := sum_two_pows_le_two_pow_sum (by omega) he
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) h

private theorem combined_bound_inequality (g j d : ℕ) :
    error_schedule_ab (g + d) (exponent_parameter g j) + (d + 1) * is_scalar_tower_map 4 (threshold_power g 4) ≤ tower_degree_parameter (g + d) j := by
  have h4 := opaque_fn_positive g 4
  have hm : (d + 1) * is_scalar_tower_map 4 (threshold_power g 4) ≤ is_scalar_tower_map 4 (d + 1 + threshold_power g 4) :=
    (Nat.mul_le_mul_right _ (n_le_opaque_fn 4 (d + 1))).trans (iterated_exp_supermultiplicative 3 (by omega) h4)
  have hs := sum_squared_bound (show g ≤ g + d by omega)
  rw [error_schedule_ab, exponent_parameter, tower_degree_parameter]
  generalize 10 ^ 4 * (g + d + 1) ^ 3 = u at hs ⊢
  generalize 2 * 10 ^ 15 * (g + d + 1) ^ 5 = y at hs ⊢
  generalize threshold_power g 5 = c at hs ⊢
  generalize threshold_power g 4 = e at hs h4 hm ⊢
  exact (Nat.add_le_add_left hm _).trans (iterated_exp_product_log_bound (by omega) (by omega))

private theorem opaque_fn_monotone_bound {b j : ℕ} (h : j ≤ b) : tower_degree_parameter b j ≤ threshold_function_def b := by
  have hs : j + 2 + 2 * 10 ^ 15 * (b + 1) ^ 5 ≤ 10 ^ 16 * (b + 1) ^ 5 := by
    have : b + 1 ≤ (b + 1) ^ 5 := Nat.le_self_pow (by norm_num) _
    generalize (b + 1) ^ 5 = q at this ⊢
    omega
  rw [tower_degree_parameter, threshold_function_def]
  generalize 2 * 10 ^ 15 * (b + 1) ^ 5 = y at hs ⊢
  generalize 10 ^ 16 * (b + 1) ^ 5 = z at hs ⊢
  rw [iterated_exp_level5_eq_level4, iterated_exp_succ_unfold 3]
  refine f_h_monotone 3 ((Nat.pow_le_pow_left (nat_le_two_pow_algebraic_independence_bounding _) _).trans ?_)
  rw [← pow_mul]
  refine Nat.pow_le_pow_right (by norm_num) ((Nat.mul_le_mul_right _ (nat_le_two_pow_algebraic_independence_bounding _)).trans ?_)
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by norm_num) hs

private theorem iterated_exp_level3_le_level4 (g : ℕ) : is_scalar_tower_map 3 (threshold_power g 3) ≤ is_scalar_tower_map 4 (threshold_power g 4) := by
  have h : threshold_power g 3 ≤ threshold_power g 4 := by
    unfold threshold_power
    exact Nat.pow_le_pow_right (by positivity) (by norm_num)
  exact (f_h_monotone 3 h).trans (nat_le_two_pow_algebraic_independence_bounding _)

private theorem nat_arith_bound_with_real_lift {A B C E d : ℕ} (hB : B ≤ C) (h : A + (d + 1) * C ≤ E) :
    A + B ≤ E ∧ ∀ L : ℝ, L + A + ((d * C : ℕ) : ℝ) ≤ L + E := by
  rw [add_mul, one_mul] at h
  refine ⟨by omega, fun L => ?_⟩
  have h' : ((A + d * C : ℕ) : ℝ) ≤ (E : ℝ) := Nat.cast_le.2 (by omega)
  rw [Nat.cast_add] at h'
  linarith

end iterated_exp_bounds

open iterated_exp_bounds in
theorem arith_bound_instance : iterated_exp_bounds := by
  intro hAD h_d_in_adjoin hBC
  have h : explicit_diophantine_bound_height_bound_roth_theorem_2 :=
    error_bound_monotonicity_iterated_exp_bounds (hAD (fun n β d => error_schedule_ab (n + d) β) (fun n β d L => L + error_schedule_ab (n + d) β) h_d_in_adjoin)
      (fun g j d => (nat_arith_bound_with_real_lift (iterated_exp_level3_le_level4 g) (combined_bound_inequality g j d)).1)
      fun g j d L _ _ => (nat_arith_bound_with_real_lift (iterated_exp_level3_le_level4 g) (combined_bound_inequality g j d)).2 L
  refine ⟨h, monotone_iterated_exp_bounds_3 h.diophantine_bound_diagonal_specialization (fun g d => ?_) fun g d _ _ _ =>
    add_le_add le_rfl (Nat.cast_le.2 (opaque_fn_monotone_bound (Nat.le_add_right g d))), hBC⟩
  rw [shifted_bound_function_algebraic_independence_bounding]
  exact opaque_fn_monotone_bound (Nat.le_add_right g d)

end bounded_height_framework_2.V.height_bound_roth_theorem
