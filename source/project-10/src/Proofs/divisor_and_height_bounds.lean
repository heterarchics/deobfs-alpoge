module
public import Proofs.l_function_height_bounds_2
public import Proofs.weierstrass_height_bound_2
public import Proofs.weierstrass_transform
public import Proofs.l_function_height_bounds

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private theorem divisor_count_le_two_sqrt_n (n : ℕ) :
    (n.divisors.card : ℝ) ≤ 2 * √(n : ℝ) := by
  have hsub : n.divisors ⊆ Finset.Icc 1 n.sqrt ∪ (Finset.Icc 1 n.sqrt).image (n / ·) := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    obtain ⟨⟨e, he⟩, hn⟩ := hd
    have moller_character_formula : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; exact hn (by simpa using he))
    have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; exact hn (by simpa using he))
    rcases Nat.le_sqrt_of_eq_mul he with h | h
    · exact Finset.mem_union_left _ (Finset.mem_Icc.2 ⟨moller_character_formula, h⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨e, Finset.mem_Icc.2 ⟨he0, h⟩, ?_⟩)
      rw [he, Nat.mul_div_cancel _ he0]
  have hcard : n.divisors.card ≤ 2 * n.sqrt := by
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_image_le (s := Finset.Icc 1 n.sqrt) (f := (n / ·))
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at h1 h2
    omega
  calc (n.divisors.card : ℝ) ≤ ((2 * n.sqrt : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ 2 * √(n : ℝ) := by
      push_cast
      exact mul_le_mul_of_nonneg_left Real.nat_sqrt_le_real_sqrt (by norm_num)

private theorem ls_series_term_bound (a : ℕ → ℤ) (ha : divisor_bound_coefficients a) {s : ℂ}
    (hs : 4 ≤ s.re) (n : ℕ) :
    ‖LSeries.term (fun n => (a n : ℂ)) s n‖ ≤ 2 / ((n : ℝ) ^ 3) := by
  rw [LSeries.norm_term_eq]
  split_ifs with hn
  · subst hn; simp
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
    have quadratic_form_real_part_nonnegativity : (0 : ℝ) < n := by linarith
    have h1 : ‖(a n : ℂ)‖ ≤ 2 * n := by
      rw [Complex.norm_intCast]
      calc |(a n : ℝ)| ≤ n.divisors.card * √(n : ℝ) := ha n
        _ ≤ 2 * √(n : ℝ) * √(n : ℝ) := by
          gcongr; exact divisor_count_le_two_sqrt_n   n
        _ = 2 * n := by rw [mul_assoc, Real.mul_self_sqrt quadratic_form_real_part_nonnegativity.le]
    have h2 : (n : ℝ) ^ (4 : ℝ) ≤ (n : ℝ) ^ s.re := Real.rpow_le_rpow_of_exponent_le hn1 hs
    have h3 : (n : ℝ) ^ (4 : ℝ) = (n : ℝ) ^ (4 : ℕ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc ‖(a n : ℂ)‖ * (n : ℝ) ^ 3 ≤ 2 * n * n ^ 3 := by gcongr
      _ = 2 * (n : ℝ) ^ (4 : ℝ) := by rw [h3]; ring
      _ ≤ 2 * (n : ℝ) ^ s.re := by gcongr

private theorem sum_two_over_n_cubed_le_half : ∑' n : ℕ, 2 / (((n : ℝ) + 2) ^ 3) ≤ 1 / 2 := by
  have key : ∀ N : ℕ, ∑ i ∈ Finset.range N, 2 / (((i : ℝ) + 2) ^ 3) ≤
      1 / 2 - 1 / (((N : ℝ) + 1) * ((N : ℝ) + 2)) := by
    intro N
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have hx : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      have he : 1 / (((N : ℝ) + 1) * ((N : ℝ) + 2)) - 1 / (((N : ℝ) + 2) * ((N : ℝ) + 3)) =
          2 / (((N : ℝ) + 1) * ((N : ℝ) + 2) * ((N : ℝ) + 3)) := by
        field_simp; ring
      have hb : 2 / (((N : ℝ) + 2) ^ 3) ≤ 2 / (((N : ℝ) + 1) * ((N : ℝ) + 2) * ((N : ℝ) + 3)) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        nlinarith
      have hc : 1 / ((((N + 1 : ℕ) : ℝ) + 1) * (((N + 1 : ℕ) : ℝ) + 2)) =
          1 / (((N : ℝ) + 2) * ((N : ℝ) + 3)) := by
        push_cast; ring_nf
      rw [hc]
      linarith
  exact Real.tsum_le_of_sum_range_le (fun n => by positivity)
    fun N => (key N).trans (sub_le_self _ (by positivity))

private theorem G_minus_one_bound (a : ℕ → ℤ) (G : ℂ → ℂ) (h1 : a 1 = 1) (ha : divisor_bound_coefficients a)
    (hG : analytic_continuation_of_lseries a G) (s : ℂ) (hs : 4 ≤ s.re) : ‖G s - 1‖ ≤ 1 / 2 := by
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℂ, T = LSeries.term (fun n => (a n : ℂ)) s := ⟨_, rfl⟩
  have hb : ∀ n : ℕ, ‖T (n + 2)‖ ≤ 2 / (((n : ℝ) + 2) ^ 3) := fun n => by
    have := ls_series_term_bound a ha hs (n + 2)
    rw [hT]; push_cast at this; exact this
  have hsum : Summable fun n : ℕ => 2 / (((n : ℝ) + 2) ^ 3) := by
    have h := (summable_nat_add_iff 2).2 ((Real.summable_one_div_nat_pow (p := 3)).2 (by norm_num))
    refine (h.mul_left 2).congr fun n => ?_
    push_cast; ring
  have h_mul_le_12 : Summable fun n => ‖T (n + 2)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hsum
  have hT' : Summable T := (summable_nat_add_iff 2).1 (Summable.of_norm h_mul_le_12)
  have h_q_2 : G s = 1 + ∑' n, T (n + 2) := by
    rw [hG.2 s (by linarith), LSeries, ← hT, ← hT'.sum_add_tsum_nat_add 2]
    simp [Finset.sum_range_succ, hT, h1]
  rw [h_q_2, add_sub_cancel_left]
  calc ‖∑' n, T (n + 2)‖ ≤ ∑' n, ‖T (n + 2)‖ := norm_tsum_le_tsum_norm h_mul_le_12
    _ ≤ ∑' n : ℕ, 2 / (((n : ℝ) + 2) ^ 3) := h_mul_le_12.tsum_le_tsum hb hsum
    _ ≤ 1 / 2 := sum_two_over_n_cubed_le_half

private theorem iterated_derivative_bound_valuation_height_bounds_5_3 (hconv : iterated_derivative_bound_valuation_height_bounds_5_4)
    (h_eventually_le_log : vertical_strip_growth_bound) (h_log_height_6 : derivative_bound_via_growth_valuation_height_bounds_5_3) {M : ℕ} (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ)
    (G : ℂ → ℂ) (r : ℕ) (B : ℝ) (hM : 1 ≤ M) (hf : coeffs_match_qexpansion f a) (h1 : a 1 = 1)
    (ha : divisor_bound_coefficients a) (hG : analytic_continuation_of_lseries a G) (hB : derivative_bound_case f G r B) :
    ‖iteratedDeriv r G 1‖ ≤ B := by
  rcases hB with ⟨hfe, rfl⟩ | ⟨hnz, n, rfl⟩
  · exact hconv r M f a G hM hf ha hG hfe
  · have omega1_relation : (0 : ℝ) < M := by exact_mod_cast hM
    have nonvanishing_log_representation : 0 ≤ log (M : ℝ) := log_nonneg (by exact_mod_cast hM)
    have h := h_log_height_6 r n G (log M) nonvanishing_log_representation hG.1 hnz (G_minus_one_bound a G h1 ha hG)
      (h_eventually_le_log M f a G hM hf ha hG)
    have he : exp (log (M : ℝ) / ((n  : ℝ) + 1)) = (M : ℝ) ^ (1 / ((n : ℝ) + 1)) := by
      rw [rpow_def_of_pos omega1_relation, mul_one_div]
    rwa [he] at h

private theorem weierstrass_height_lower_bound {ε K : ℝ} (hε : 0 < ε)
    (h_frac_lt_five : ε < 1 / 5) (hK : 1 ≤ K) (h_abc_inequality : abc_inequality ε K) (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (exists_orthogonal_nilpotent_element : minimal_discriminant W) :
    1 ≤ 3 * height_bound_expression_valuation_height_bounds_5 ε K (curve_radical_bound W) * real_archimedean_height_factor (W.map (Int.castRingHom ℝ)) := by
  set X : ℝ := max (|(W.c₄ : ℝ)| ^ 3) (|(W.c₆ : ℝ)| ^ 2) with h_ratio_quantity_eq
  have h_curve_max_norm : curve_invariant_max_norm (W.map (Int.castRingHom ℂ)) = X := by
    simp [h_ratio_quantity_eq, curve_invariant_max_norm, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆,
      Complex.norm_intCast]
  have h_inv_aeval_in_r : (W.map (Int.castRingHom ℝ)).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ, eq_intCast]
    exact_mod_cast hΔ
  have hR := height_lower_bound_c4_c6_result _ h_inv_aeval_in_r
  have hXR : max (|(W.map (Int.castRingHom ℝ)).c₄| ^ 3) ((W.map (Int.castRingHom ℝ)).c₆ ^ 2) =
      X := by
    simp [h_ratio_quantity_eq, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, sq_abs]
  have hX1 : 0 < X := by
    rcases eq_or_ne (W.c₄ : ℝ) 0 with h4 | h4
    · have reduction_coordinate_height_dichotomy : (W.c₆ : ℝ) ≠ 0 := by
        intro reduction_coordinate_height_dichotomy
        have hrel : (1728 : ℝ) * W.Δ = (W.c₄ : ℝ) ^ 3 - (W.c₆ : ℝ) ^ 2 := by
          exact_mod_cast W.c_relation
        rw [h4, reduction_coordinate_height_dichotomy] at hrel
        exact hΔ (by exact_mod_cast (show (W.Δ : ℝ) = 0 by linarith))
      exact lt_max_of_lt_right (pow_pos (abs_pos.2 reduction_coordinate_height_dichotomy) 2)
    · exact lt_max_of_lt_left (pow_pos (abs_pos.2 h4) 3)
  have hp : 0 < X ^ (1 / 12 : ℝ) := rpow_pos_of_pos hX1 _
  have hle : X ^ (1 / 12 : ℝ) ≤ height_bound_expression_valuation_height_bounds_5 ε K (curve_radical_bound W) := by
    rw [← h_curve_max_norm]
    exact main_result_height_power_bound ε K hε h_frac_lt_five hK h_abc_inequality W hΔ exists_orthogonal_nilpotent_element
  rw [hXR, rpow_neg hX1.le] at hR
  have house_one_le_one_house_function_and_theta_polynomials : 1 ≤ height_bound_expression_valuation_height_bounds_5 ε K (curve_radical_bound W) * (X ^ (1 / 12 : ℝ))⁻¹ := by
    rw [← div_eq_mul_inv, one_le_div hp]
    exact hle
  calc (1 : ℝ) ≤ height_bound_expression_valuation_height_bounds_5 ε K (curve_radical_bound W) * (X ^ (1 / 12 : ℝ))⁻¹ := house_one_le_one_house_function_and_theta_polynomials
    _ = 3 * height_bound_expression_valuation_height_bounds_5 ε K (curve_radical_bound W) * (1 / 3 * (X ^ (1 / 12 : ℝ))⁻¹) := by ring
    _ ≤ 3 * height_bound_expression_valuation_height_bounds_5 ε K (curve_radical_bound W) * real_archimedean_height_factor (W.map (Int.castRingHom ℝ)) :=
        mul_le_mul_of_nonneg_left hR (by linarith [hp.trans_le hle])

private theorem torsion_bound_by_finset_card (W : WeierstrassCurve ℚ) {A B : ℤ}
    (e : W.toAffine.Point ≃+ elliptic_curve_points_type A B) (N : ℕ)
    (hN : ∀ s : Finset (elliptic_curve_points_type A B), (∀ P ∈ s, IsOfFinAddOrder P) → s.card ≤ N) :
    torsion_cardinality W ≤ N := by
  unfold torsion_cardinality
  by_cases hfin : Finite (AddCommGroup.torsion W.toAffine.Point)
  · obtain ⟨_⟩ := nonempty_fintype (AddCommGroup.torsion W.toAffine.Point)
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    have hinj : Function.Injective
        (fun x : AddCommGroup.torsion W.toAffine.Point => e (x : W.toAffine.Point)) :=
      e.injective.comp Subtype.val_injective
    rw [← Finset.card_image_of_injective _ hinj]
    apply hN
    intro P hP
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hP
    obtain ⟨n, hn, hx⟩ := (x.2 : IsOfFinAddOrder (x : W.toAffine.Point)).exists_nsmul_eq_zero
    exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, hn, by rw [← map_nsmul, hx, map_zero]⟩
  · have : Infinite (AddCommGroup.torsion W.toAffine.Point) := not_finite_iff_infinite.1 hfin
    rw [Nat.card_eq_zero_of_infinite]
    exact Nat.zero_le _

section Pairing

variable {G : Type*} [AddCommGroup G] {h : G → ℝ}

private lemma quadratic_form_zero_at_zero_valuation_height_bounds_5_2
    (embed_extended_into_augmented : ∀ x y : G, h (x + y) + h (x - y) = 2 * h x + 2 * h y) : h 0 = 0 := by
  have := embed_extended_into_augmented 0 0
  simp only [add_zero, sub_zero] at this
  linarith

private lemma quadratic_form_three_variable_identity
    (embed_extended_into_augmented : ∀ x y : G, h (x + y) + h (x - y) = 2 * h x + 2 * h y) (x y z : G) :
    h (x + y + z) = h (x + y) + h (y + z) + h (x + z) - h x - h y - h z := by
  have p2 := embed_extended_into_augmented (x + y) z
  have two_pow_le_ack_three := embed_extended_into_augmented (x + z) y
  have pow_four_le_two_pow := embed_extended_into_augmented x (y - z)
  have primrec2_const_second := embed_extended_into_augmented y z
  rw [show x + z + y = x + y + z by abel, show x + z - y = x - y + z by abel] at two_pow_le_ack_three
  rw [show x + (y - z) = x + y - z by abel, show x - (y - z) = x - y + z by abel] at pow_four_le_two_pow
  linarith

private lemma quadratic_form_linear_combination_shift
    (embed_extended_into_augmented : ∀ x y : G, h (x + y) + h (x - y) = 2 * h x + 2 * h y) {k : ℕ} (v : Fin k → ℤ)
    (P : Fin k → G) (z : G) :
    h ((∑ i, v i • P i) + z) - h (∑ i, v i • P i) - h z =
      ∑ i, (v i : ℝ) * (h (P i + z) - h (P i) - h z) := by
  let φ : G →+ ℝ := AddMonoidHom.mk' (fun x => h (x + z) - h x - h z) fun x y => by
    have := quadratic_form_three_variable_identity embed_extended_into_augmented x y z
    linarith
  have := map_sum φ (fun i => v i • P i) Finset.univ
  simp only [map_zsmul, zsmul_eq_mul] at this
  exact this

private lemma quadratic_form_bilinear_expansion
    (embed_extended_into_augmented : ∀ x y : G, h (x + y) + h (x - y) = 2 * h x + 2 * h y) {k : ℕ} (v : Fin k → ℤ)
    (P : Fin k → G) :
    h (∑ i, v i • P i) =
      ∑ i, ∑ j, (h (P i + P j) - h (P i) - h (P j)) / 2 * (v i : ℝ) * (v j : ℝ) := by
  have h0 := quadratic_form_zero_at_zero_valuation_height_bounds_5_2 embed_extended_into_augmented
  have main_implication_2 := embed_extended_into_augmented (∑ i, v i • P i) (∑ i, v i • P i)
  rw [sub_self, h0] at main_implication_2
  have e1 := quadratic_form_linear_combination_shift embed_extended_into_augmented v P (∑ i, v i • P i)
  have e2 : ∀ i, h (P i + ∑ i, v i • P i) - h (P i) - h (∑ i, v i • P i) =
      ∑ j, (v j : ℝ) * (h (P j + P i) - h (P j) - h (P i)) := by
    intro i
    have := quadratic_form_linear_combination_shift embed_extended_into_augmented v P (P i)
    rw [add_comm (P i)]
    linarith
  have vec_dot_prop : 2 * h (∑ i, v i • P i) =
      ∑ i, ∑ j, (h (P i + P j) - h (P i) - h (P j)) * (v i : ℝ) * (v j : ℝ) := by
    rw [show 2 * h (∑ i, v i • P i) = h ((∑ i, v i • P i) + ∑ i, v i • P i) -
      h (∑ i, v i • P i) - h (∑ i, v i • P i) by linarith, e1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [e2 i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [add_comm (P j) (P i)]
    ring
  have half_r_s_eq : ∑ i, ∑ j, (h (P i + P j) - h (P i) - h (P j)) / 2 * (v i : ℝ) * (v j : ℝ) =
      (∑ i, ∑ j, (h (P i + P j) - h (P i) - h (P j)) * (v i : ℝ) * (v j : ℝ)) / 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [half_r_s_eq]
  linarith

end Pairing

private lemma product_lower_bound_by_min_valuation_height_bounds_5 {k : ℕ} (a : Fin k → ℝ) {μ : ℝ} (hμ : 0 ≤ μ)
    (ha : ∀ l, μ ≤ a l) (l : Fin k) : a l * μ ^ (k - 1) ≤ ∏ m, a m := by
  rw [← Finset.mul_prod_erase Finset.univ a (Finset.mem_univ l)]
  have hcard : (Finset.univ.erase l).card = k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, Fintype.card_fin]
  refine mul_le_mul_of_nonneg_left ?_ (hμ.trans (ha l))
  rw [← hcard, ← Finset.prod_const]
  gcongr with m hm
  all_goals first | exact hμ | exact ha _

private lemma nonzero_combination_not_torsion {G : Type*} [AddCommGroup G] {k : ℕ} {P : Fin k → G}
    (hP : LinearIndependent ℤ P) {v : Fin k → ℤ} (boolean_component_weight : v ≠ 0) :
    ¬ IsOfFinAddOrder (∑ i, v i • P i) := by
  intro ht
  obtain ⟨n, hn, hnx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ht
  have hsum : ∑ i, ((n : ℤ) * v i) • P i = 0 := by
    simp_rw [mul_smul, ← Finset.smul_sum, natCast_zsmul]
    exact hnx
  have house_zero_eq_zero_house_function_and_theta_polynomials := Fintype.linearIndependent_iff.mp hP _ hsum
  refine boolean_component_weight (funext fun i => ?_)
  rcases mul_eq_zero.mp (house_zero_eq_zero_house_function_and_theta_polynomials i) with h | h
  · exact absurd h (by exact_mod_cast hn.ne')
  · exact h

private lemma power_inequality_triangular (k : ℕ) : (4 / 3 : ℝ) ^ (k * (k - 1) / 2) ≤ (4 / 3) ^ (k * k) :=
  pow_le_pow_right₀ (by norm_num)
    ((Nat.div_le_self _ _).trans (Nat.mul_le_mul_left k (Nat.sub_le k 1)))

private theorem point_height_and_basis_bound {c : ℝ} (hc : 0 < c)
    (h_bound_24 : ∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 → no_high_power_divisibility A B → ∀ P : elliptic_curve_points_type A B,
      ¬ IsOfFinAddOrder P → c * log_height_bound_valuation_height_bounds_5_3 A B ≤ canonical_height_valuation_height_bounds_5_3 P)
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (exists_orthogonal_nilpotent_element : minimal_discriminant W) {k : ℕ}
    (P : Fin k → (W.baseChange ℚ).toAffine.Point) (hP : LinearIndependent ℤ P) :
    1 ≤ (4 / 3 : ℝ) ^ (k * k) * (2 / c) ^ k * height_pairing_determinant (W.baseChange ℚ) P ∧
      ∃ Q : Fin k → (W.baseChange ℚ).toAffine.Point,
        Submodule.span ℤ (Set.range Q) = Submodule.span ℤ (Set.range P) ∧ ∀ i,
          naive_height_limit (W.baseChange ℚ) (Q i) ≤
            (4 / 3) ^ (k * k) * (2 / c) ^ (k - 1) * height_pairing_determinant (W.baseChange ℚ) P := by
  obtain ⟨A₀, B₀, e, hdisc, h_main_bound_2, -, h_log_height_sum⟩ :=
    main_result_43 weierstrass_bounded_sixth_power_divisor height_axioms_bundle_assembled.1 W hΔ exists_orthogonal_nilpotent_element
  have embed_extended_into_augmented := height_axioms_bundle_assembled.2.2.1
  have h_forall_xy : ∀ x y,
      naive_height_limit (W.baseChange ℚ) (x + y) + naive_height_limit (W.baseChange ℚ) (x - y) =
      2 * naive_height_limit (W.baseChange ℚ) x + 2 * naive_height_limit (W.baseChange ℚ) y := by
    intro x y
    simp only [h_log_height_sum, map_add, map_sub]
    exact embed_extended_into_augmented A₀ B₀ hdisc (e x) (e y)
  have hμ₀ : 0 < c / 2 := half_pos hc
  have hsize : log 2 ≤ log_height_bound_valuation_height_bounds_5_3 A₀ B₀ := by
    unfold log_height_bound_valuation_height_bounds_5_3
    exact log_le_log two_pos (le_max_right _ _)
  have hμ : c / 2 ≤ c * log_height_bound_valuation_height_bounds_5_3 A₀ B₀ := by
    have := Real.log_two_gt_d9
    nlinarith
  have nonzero_v_property : ∀ v : Fin k → ℤ, v ≠ 0 →
      c * log_height_bound_valuation_height_bounds_5_3 A₀ B₀ ≤ naive_height_limit (W.baseChange ℚ) (∑ i, v i • P i) := by
    intro v boolean_component_weight
    rw [h_log_height_sum]
    refine h_bound_24 A₀ B₀ hdisc h_main_bound_2 _ fun ht => nonzero_combination_not_torsion hP boolean_component_weight ?_
    have ht' : IsOfFinAddOrder (e (∑ i, v i • P i)) := ht
    exact (Function.Injective.isOfFinAddOrder_iff (f := e.toAddMonoidHom) e.injective).mp ht'
  let homogeneous_approximation : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j =>
    (naive_height_limit (W.baseChange ℚ) (P i + P j) - naive_height_limit (W.baseChange ℚ) (P i) -
      naive_height_limit (W.baseChange ℚ) (P j)) / 2
  have group_convolution_form : ∀ v : Fin k → ℤ, ∑ i, ∑ j, homogeneous_approximation i j * (v i : ℝ) * (v j : ℝ) =
      naive_height_limit (W.baseChange ℚ) (∑ i, v i • P i) := by
    intro v
    rw [quadratic_form_bilinear_expansion h_forall_xy v P]
    rfl
  have hsymm : homogeneous_approximation.IsSymm := by
    ext i j
    simp only [homogeneous_approximation, Matrix.transpose_apply, Matrix.of_apply, add_comm (P i) (P j)]
    ring
  obtain ⟨U, hU⟩ := reduction_positive_definite_matrix_result k homogeneous_approximation (c * log_height_bound_valuation_height_bounds_5_3 A₀ B₀) hsymm (hμ₀.trans_le hμ)
    fun v boolean_component_weight => (nonzero_v_property v boolean_component_weight).trans_eq (group_convolution_form v).symm
  let Q : Fin k → (W.baseChange ℚ).toAffine.Point := fun l =>
    ∑ i, (U : Matrix (Fin k) (Fin k) ℤ) l i • P i
  have height_bound_bilinear : ∀ l, (fun i => (U : Matrix (Fin k) (Fin k) ℤ) l i) ≠ 0 := by
    intro l hl
    have hz : ∀ i, (U : Matrix (Fin k) (Fin k) ℤ) l i = 0 := fun i => congrFun hl i
    have h1 : ((U : Matrix (Fin k) (Fin k) ℤ) *
        ((U⁻¹ : GL (Fin k) ℤ) : Matrix (Fin k) (Fin k) ℤ)) l l = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply_eq]
    rw [Matrix.mul_apply] at h1
    simp [hz] at h1
  have hQ : ∀ l, c / 2 ≤ naive_height_limit (W.baseChange ℚ) (Q l) :=
    fun l => hμ.trans (nonzero_v_property _ (height_bound_bilinear l))
  have h_poly_nonzero : ∏ m, naive_height_limit (W.baseChange ℚ) (Q m) ≤
      (4 / 3 : ℝ) ^ (k * (k - 1) / 2) * homogeneous_approximation.det :=
    (Finset.prod_congr rfl fun m _ => (group_convolution_form _).symm).trans_le hU
  have ideal_restriction_norm_bound : (c / 2) ^ k ≤ (4 / 3 : ℝ) ^ (k * (k - 1) / 2) * homogeneous_approximation.det := by
    have := Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : Fin k => c / 2)
      (fun _ _ => hμ₀.le) (fun l _ => hQ l)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
    exact this.trans h_poly_nonzero
  have det_bound_divisibility : 0 ≤ homogeneous_approximation.det := by
    have h1 : 0 < (4 / 3 : ℝ) ^ (k * (k - 1) / 2) * homogeneous_approximation.det := (pow_pos hμ₀ k).trans_le ideal_restriction_norm_bound
    exact (pos_of_mul_pos_right h1 (by positivity)).le
  have hreg : height_pairing_determinant (W.baseChange ℚ) P = homogeneous_approximation.det := rfl
  have hinv : ∀ j : ℕ, (c / 2) ^ j * (2 / c) ^ j = 1 := by
    intro j
    rw [← mul_pow, show c / 2 * (2 / c) = 1 by field_simp, one_pow]
  have h_rk_apply : ∀ i,
      P i = ∑ l, ((U⁻¹ : GL (Fin k) ℤ) : Matrix (Fin k) (Fin k) ℤ) i l • Q l := by
    intro i
    have h_derivations_extended : ∀ m, ∑ l, ((U⁻¹ : GL (Fin k) ℤ) : Matrix (Fin k) (Fin k) ℤ) i l *
        (U : Matrix (Fin k) (Fin k) ℤ) l m = if i = m then 1 else 0 := by
      intro m
      rw [← Matrix.mul_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_apply]
    simp only [Q, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, h_derivations_extended, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  refine ⟨?_, Q, le_antisymm ?_ ?_, fun l => ?_⟩
  · rw [hreg]
    calc (1 : ℝ) = (c / 2) ^ k * (2 / c) ^ k := (hinv k).symm
      _ ≤ (4 / 3 : ℝ) ^ (k * (k - 1) / 2) * homogeneous_approximation.det * (2 / c) ^ k :=
          mul_le_mul_of_nonneg_right ideal_restriction_norm_bound (by positivity)
      _ ≤ (4 / 3 : ℝ) ^ (k * k) * homogeneous_approximation.det * (2 / c) ^ k :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (power_inequality_triangular k) det_bound_divisibility)
            (by positivity)
      _ = (4 / 3 : ℝ) ^ (k * k) * (2 / c) ^ k * homogeneous_approximation.det := by ring
  · rw [Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [h_rk_apply i]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  · have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ naive_height_limit (W.baseChange ℚ) (Q l) := hμ₀.le.trans (hQ l)
    have reduce_polynomial_identity_to_S : naive_height_limit (W.baseChange ℚ) (Q l) * (c / 2) ^ (k - 1) ≤
        (4 / 3 : ℝ) ^ (k * (k - 1) / 2) * homogeneous_approximation.det :=
      (product_lower_bound_by_min_valuation_height_bounds_5 (fun m => naive_height_limit (W.baseChange ℚ) (Q m)) hμ₀.le hQ l).trans
        h_poly_nonzero
    rw [hreg]
    calc naive_height_limit (W.baseChange ℚ) (Q l)
        = naive_height_limit (W.baseChange ℚ) (Q l) * (c / 2) ^ (k - 1) * (2 / c) ^ (k - 1) := by
          rw [mul_assoc, hinv, mul_one]
      _ ≤ (4 / 3 : ℝ) ^ (k * (k - 1) / 2) * homogeneous_approximation.det * (2 / c) ^ (k - 1) :=
          mul_le_mul_of_nonneg_right reduce_polynomial_identity_to_S (by positivity)
      _ ≤ (4 / 3 : ℝ) ^ (k * k) * homogeneous_approximation.det * (2 / c) ^ (k - 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (power_inequality_triangular k) det_bound_divisibility)
            (by positivity)
      _ = (4 / 3 : ℝ) ^ (k * k) * (2 / c) ^ (k - 1) * homogeneous_approximation.det := by ring

theorem rank_height_bound_from_hypotheses (hconv : iterated_derivative_bound_valuation_height_bounds_5_4) (h_eventually_le_log : vertical_strip_growth_bound) (h_log_height_6 : derivative_bound_via_growth_valuation_height_bounds_5_3) :
    rank_and_height_bound := by
  intro ε K c t hε h_frac_lt_five hK h_abc_inequality hc h_bound_24 bound_helper W L M f G r k B h_sequence_prop hG hB P hP
  obtain ⟨hΔ, exists_orthogonal_nilpotent_element, -, hM, hf⟩ := h_sequence_prop
  have hE := main_result_56 W hΔ exists_orthogonal_nilpotent_element
  have commute_bound := iterated_derivative_bound_valuation_height_bounds_5_3 hconv h_eventually_le_log h_log_height_6 f _ G r B hM hf
    hE.2.1 (main_result_c_2 W _ hE) hG hB
  obtain ⟨A₀, B₀, e, hdisc, -, -, -⟩ :=
    main_result_43 weierstrass_bounded_sixth_power_divisor height_axioms_bundle_assembled.1 W hΔ exists_orthogonal_nilpotent_element
  have hT : torsion_cardinality (W.baseChange ℚ) ≤ t := torsion_bound_by_finset_card _ e t (bound_helper A₀ B₀ hdisc)
  have sym_implies := weierstrass_height_lower_bound hε h_frac_lt_five hK h_abc_inequality W hΔ exists_orthogonal_nilpotent_element
  obtain ⟨hreg, Q, h_deformation, hQ⟩ := point_height_and_basis_bound hc h_bound_24 W hΔ exists_orthogonal_nilpotent_element P hP
  refine ⟨?_, Q, h_deformation, hQ⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans commute_bound
  have h2 : (torsion_cardinality (W.baseChange ℚ) : ℝ) ^ 2 ≤ (t : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hT) 2
  have hx : 0 ≤ B * (t : ℝ) ^ 2 := by positivity
  calc ‖iteratedDeriv r G 1‖ * (torsion_cardinality (W.baseChange ℚ) : ℝ) ^ 2 ≤ B * (t : ℝ) ^ 2 :=
        mul_le_mul commute_bound h2 (by positivity) hB0
    _ ≤ B * (t : ℝ) ^ 2 * ((3 * height_bound_expression_valuation_height_bounds_5 ε K (curve_radical_bound W) *
          real_archimedean_height_factor (W.map (Int.castRingHom ℝ))) *
          ((4 / 3 : ℝ) ^ (k * k) * (2 / c) ^ k * height_pairing_determinant (W.baseChange ℚ) P)) :=
        le_mul_of_one_le_right hx (one_le_mul_of_one_le_of_one_le sym_implies hreg)
    _ = _ := by ring

end valuation_height_bounds_4
