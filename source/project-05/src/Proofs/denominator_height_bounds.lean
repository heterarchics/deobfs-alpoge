module
public import Proofs.sextic_lift_chain

@[expose] public section

namespace valuation_height_bounds_4.algebraic_height_bounds

open Polynomial bounded_height_framework.V.algebraic_independence_bounding

private theorem mul_pow_le_pow {K c m n : ℕ} (hK : 2 ≤ K) (hmn : m ≤ n) (hc : c ≤ 2 ^ (n - m)) :
    c * K ^ m ≤ K ^ n := by
  rw [← Nat.sub_add_cancel hmn, pow_add]
  exact Nat.mul_le_mul_right _ (hc.trans (Nat.pow_le_pow_left hK _))

private theorem denominator_bound_pow {K : ℕ} (hK : 1 ≤ K) (e : ℕ) : prop_rational_bounded_by_g (K ^ e) 0 :=
  ⟨by simp, by simpa using Nat.one_le_pow e K hK⟩

private theorem denominator_bound_abs {g : ℕ} {q : ℚ} (h : prop_rational_bounded_by_g g q) : prop_rational_bounded_by_g g |q| := by
  rcases abs_choice q with hq | hq <;> rw [hq]
  exacts [h, h.tag_negate]

private theorem denominator_bound_sum {ι : Type*} {K a : ℕ} (hK : 2 ≤ K) (s : Finset ι) {f : ι → ℚ}
    (hf : ∀ i ∈ s, prop_rational_bounded_by_g (K ^ a) (f i)) :
    prop_rational_bounded_by_g (K ^ ((a + 1) * s.card)) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [prop_rational_bounded_by_g]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    refine ((hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))).mono ?_
    calc 2 * K ^ a * K ^ ((a + 1) * s.card) ≤ K * K ^ a * K ^ ((a + 1) * s.card) := by gcongr
      _ = K ^ ((a + 1) * (s.card + 1)) := by ring

private theorem denominator_bound_poly_mul {K a b n e : ℕ} (hK : 2 ≤ K) {p q : ℚ[X]}
    (hp : ∀ k, prop_rational_bounded_by_g (K ^ a) (p.coeff k)) (hq : ∀ k, prop_rational_bounded_by_g (K ^ b) (q.coeff k))
    (hn : p.natDegree + q.natDegree ≤ n) (he : (a + b + 1) * (n + 1) ≤ e) (k : ℕ) :
    prop_rational_bounded_by_g (K ^ e) ((p * q).coeff k) := by
  by_cases hk : k ≤ n
  · rw [coeff_mul]
    have hs := denominator_bound_sum (a := a + b) hK (Finset.HasAntidiagonal.antidiagonal k)
      (f := fun x => p.coeff x.1 * q.coeff x.2)
      fun x _ => by simpa [pow_add] using (hp x.1).mul (hq x.2)
    rw [Finset.Nat.card_antidiagonal] at hs
    exact hs.mono (Nat.pow_le_pow_right (by omega)
      ((Nat.mul_le_mul_left _ (by omega)).trans he))
  · rw [coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt (by omega))]
    exact denominator_bound_pow (by omega) e

private def complex_coord_from_norms (q₀ q₁ : ℚ) : ℚ × ℚ :=
  ((q₀ ^ 2 - q₁ ^ 2 + 1) / 2, q₀ ^ 2 - ((q₀ ^ 2 - q₁ ^ 2 + 1) / 2) ^ 2)

private theorem coord_from_norms_correct {u : ℂ} {q₀ q₁ : ℚ} (h₀ : ‖u‖ = q₀) (h₁ : ‖u - 1‖ = q₁) :
    ((complex_coord_from_norms q₀ q₁).1 : ℝ) = u.re ∧ ((complex_coord_from_norms q₀ q₁).2 : ℝ) = u.im ^ 2 := by
  have e₀ := Complex.sq_norm u
  have e₁ := Complex.sq_norm (u - 1)
  rw [h₀, Complex.normSq_apply] at e₀
  rw [h₁, Complex.normSq_apply] at e₁
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero] at e₁
  have hasFDeriv_re_of_hasDerivAt : ((q₀ : ℝ) ^ 2 - (q₁ : ℝ) ^ 2 + 1) / 2 = u.re := by linear_combination (e₀ - e₁) / 2
  simp only [complex_coord_from_norms]
  push_cast
  exact ⟨hasFDeriv_re_of_hasDerivAt, by linear_combination e₀ - (((q₀ : ℝ) ^ 2 - (q₁ : ℝ) ^ 2 + 1) / 2 + u.re) * hasFDeriv_re_of_hasDerivAt⟩

private theorem preserves_height_bound_algebraic_height_bounds_2 {K : ℕ} (hK : 2 ≤ K) {q₀ q₁ : ℚ} (h₀ : prop_rational_bounded_by_g K q₀)
    (h₁ : prop_rational_bounded_by_g K q₁) :
    prop_rational_bounded_by_g (K ^ 8) (complex_coord_from_norms q₀ q₁).1 ∧ prop_rational_bounded_by_g (K ^ 19) (complex_coord_from_norms q₀ q₁).2 := by
  have two : prop_rational_bounded_by_g 2 (2 : ℚ) := ⟨by norm_num, by norm_num⟩
  have one : prop_rational_bounded_by_g 1 (1 : ℚ) := ⟨by norm_num, by norm_num⟩
  have ha : prop_rational_bounded_by_g (K ^ 8) ((q₀ ^ 2 - q₁ ^ 2 + 1) / 2) :=
    ((((h₀.pow 2).sub_2 (h₁.pow 2)).add one).div_mem_set two).mono <| by
      calc 2 * (2 * K ^ 2 * K ^ 2) * 1 * 2 = 8 * K ^ 4 := by ring
        _ ≤ K ^ 8 := mul_pow_le_pow hK (by norm_num) (by norm_num)
  refine ⟨ha, ((h₀.pow 2).sub_2 (ha.pow 2)).mono ?_⟩
  calc 2 * K ^ 2 * (K ^ 8) ^ 2 = 2 * K ^ 18 := by ring
    _ ≤ K ^ 19 := mul_pow_le_pow hK (by norm_num) (by     norm_num)

private noncomputable def quadratic_poly_from_pair (p : ℚ × ℚ) : ℚ[X] := (X - C p.1) ^ 2 + C p.2

private theorem quadratic_poly_monic_quadratic_field_height_bounds (p : ℚ × ℚ) : (quadratic_poly_from_pair p).Monic := by
  unfold quadratic_poly_from_pair
  monicity!

private theorem quadratic_poly_nat_degree_quadratic_field_height_bounds (p : ℚ × ℚ) : (quadratic_poly_from_pair p).natDegree = 2 := by
  unfold quadratic_poly_from_pair
  compute_degree!

private theorem quadratic_poly_irreducible {p : ℚ × ℚ} (hp : 0 < p.2) :
    Irreducible (quadratic_poly_from_pair p) := by
  refine irreducible_of_degree_le_three_of_not_isRoot (by simp [quadratic_poly_nat_degree_quadratic_field_height_bounds]) ?_
  intro x hx
  have : (x - p.1) ^ 2 + p.2 = 0 := by simpa [quadratic_poly_from_pair] using hx
  nlinarith [sq_nonneg (x - p.1)]

private theorem quadratic_poly_from_pair_injective : Function.Injective quadratic_poly_from_pair := by
  intro p q h
  have hp := congrArg (eval p.1) h
  have hq := congrArg (eval q.1) h
  simp only [quadratic_poly_from_pair, eval_add, eval_pow, eval_sub, eval_X, eval_C] at hp hq
  have h₁ : (p.1 - q.1) ^ 2 = 0 := by linear_combination (hq - hp) / 2
  exact Prod.ext (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h₁))
    (by linear_combination hp + h₁)

private theorem polynomial_coeff_height_bound {K : ℕ} (hK : 2 ≤ K) {p : ℚ × ℚ}
    (ha : prop_rational_bounded_by_g (K ^ 8) p.1) (hc : prop_rational_bounded_by_g (K ^ 19) p.2) (k : ℕ) :
    prop_rational_bounded_by_g (K ^ 36) ((quadratic_poly_from_pair p).coeff k) := by
  obtain ⟨d, hd⟩ : ∃ d, d = p.1 ^ 2 + p.2 := ⟨_, rfl⟩
  have h : quadratic_poly_from_pair p = X ^ 2 + C (-(2 * p.1)) * X + C d := by
    simp only [quadratic_poly_from_pair, hd, map_add, map_neg, map_mul, map_pow, map_ofNat]
    ring
  have h1 : 1 ≤ K ^ 36 := Nat.one_le_pow _ _ (by omega)
  have two : prop_rational_bounded_by_g 2 (2 : ℚ) := ⟨by norm_num, by norm_num⟩
  rcases k with _ | _ | _ | k <;> simp only [h, coeff_add, coeff_X_pow, coeff_C_mul_X, coeff_C]
    <;> norm_num
  · rw [hd]
    refine ((ha.pow 2).add hc).mono ?_
    calc 2 * (K ^ 8) ^ 2 * K ^ 19 = 2 * K ^ 35 := by ring
      _ ≤ K ^ 36 := mul_pow_le_pow hK (by norm_num) (by      norm_num)
  · exact (two.mul ha).tag_negate.mono (mul_pow_le_pow hK (by norm_num) (by norm_num))
  · exact ⟨by simpa using h1, by simpa using h1⟩
  · exact denominator_bound_pow (by omega) 36

private theorem mem_pair_or_conjugate {z z₀ : ℂ} (hasFDeriv_re_of_hasDerivAt : z.re = z₀.re)
    (hasFDeriv_im_of_hasDerivAt : z.im ^ 2 = z₀.im ^ 2) : z ∈ ({z₀, (starRingEnd ℂ) z₀} : Finset ℂ) := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hasFDeriv_im_of_hasDerivAt with h | h
  · exact Finset.mem_insert.2 (Or.inl (Complex.ext hasFDeriv_re_of_hasDerivAt h))
  · exact Finset.mem_insert_of_mem (Finset.mem_singleton.2 (Complex.ext (by simpa using hasFDeriv_re_of_hasDerivAt)
      (by simpa using h)))

theorem nonreal_to_real_lift_chain_proof : nonreal_to_real_lift_chain := by
  classical
  intro G G' hL h_subgroup g S hS h0 h1 w hw w_in_s z h_witness_3 h_im_lower_bound
  have hK : 2 ≤ G^[2] g := le_trans (by norm_num) (hL.1.thousand_le_double_iterate g)
  have key : ∀ j, ∃ p : ℚ × ℚ, (prop_rational_bounded_by_g (G^[2] g ^ 8) p.1 ∧ prop_rational_bounded_by_g (G^[2] g ^ 19) p.2) ∧
      (p.1 : ℝ) = (w j).re ∧ (p.2 : ℝ) = (w j).im ^ 2 := by
    intro j
    obtain ⟨q₀, hb₀, hq₀⟩ := ((w_in_s j).2.2.1).mono (hL.1.le_iterate_self 2 g)
    obtain ⟨q₁, hb₁, hq₁⟩ := ((w_in_s j).2.2.2).mono (hL.1.le_iterate_self 2 g)
    rw [Complex.dist_eq, sub_zero] at hq₀
    rw [Complex.dist_eq] at hq₁
    exact ⟨complex_coord_from_norms q₀ q₁, preserves_height_bound_algebraic_height_bounds_2 hK hb₀ hb₁, coord_from_norms_correct hq₀ hq₁⟩
  choose P hPb diophantine_approximation_property_main_result h_diophantine_approx using key
  have last_component_2 : ∀ p ∈ Finset.univ.image P, (Finset.univ.filter (P · = p)).card ≤ 2 := by
    intro p hp
    obtain ⟨j₀, -, rfl⟩ := Finset.mem_image.1 hp
    refine (Finset.card_le_card_of_injOn w (t := {w j₀, (starRingEnd ℂ) (w j₀)}) ?_
      hw.injOn).trans Finset.card_le_two
    intro j hj
    have hj' : P j = P j₀ := (Finset.mem_filter.1 hj).2
    exact mem_pair_or_conjugate (by rw [← diophantine_approximation_property_main_result, ← diophantine_approximation_property_main_result, hj'])
      (by rw [← h_diophantine_approx, ← h_diophantine_approx, hj'])
  have h3 : 3 ≤ (Finset.univ.image P).card := by
    have := Finset.card_le_mul_card_image Finset.univ 2 last_component_2
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  obtain ⟨V, h_mem_nhds_2, h_tsum_eq⟩ := Finset.exists_subset_card_eq h3
  have v_dvd_p : ∀ p ∈ V, ∃ j, P j = p := fun p hp ↦ by
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (h_mem_nhds_2 hp)
    exact ⟨j, hj⟩
  have hirr : ∀ p ∈ V, Irreducible (quadratic_poly_from_pair p) := by
    intro p hp
    obtain ⟨j, rfl⟩ := v_dvd_p p hp
    refine quadratic_poly_irreducible ?_
    have : (0 : ℝ) < ((P j).2 : ℝ) := by
      rw [h_diophantine_approx]
      exact lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 (w_in_s j).2.1).symm
    exact_mod_cast this
  have hcoeff : ∀ p ∈ V, ∀ k, prop_rational_bounded_by_g (G^[2] g ^ 36) ((quadratic_poly_from_pair p).coeff k) := by
    intro p hp
    obtain ⟨j, rfl⟩ := v_dvd_p p hp
    exact polynomial_coeff_height_bound hK (hPb j).1 (hPb j).2
  set f := ∏ p ∈ V, quadratic_poly_from_pair p with hf
  have hsep : f.Separable := by
    refine separable_prod' (fun p hp q _ kernel_nonzero ↦ ?_) fun p hp ↦ (hirr p hp).separable
    refine (hirr p hp).coprime_iff_not_dvd.2 fun hd ↦ kernel_nonzero (quadratic_poly_from_pair_injective ?_)
    refine (eq_of_monic_of_dvd_of_natDegree_le (quadratic_poly_monic_quadratic_field_height_bounds p)
      (quadratic_poly_monic_quadratic_field_height_bounds q) hd ?_).symm
    rw [quadratic_poly_nat_degree_quadratic_field_height_bounds, quadratic_poly_nat_degree_quadratic_field_height_bounds]
  have total_coeff_degree : f.natDegree = 6 := by
    rw [hf, natDegree_prod_of_monic _ _ fun p _ ↦ quadratic_poly_monic_quadratic_field_height_bounds p]
    simp [quadratic_poly_nat_degree_quadratic_field_height_bounds, h_tsum_eq]
  have h_height_bounded : ∀ k, prop_rational_bounded_by_g (G^[2] g ^ 2814) (f.coeff k) := by
    obtain ⟨p₁, p₂, p₃, h₁₂, h₁₃, h₂₃, rfl⟩ := Finset.card_eq_three.1 h_tsum_eq
    have hmem : p₁ ∈ ({p₁, p₂, p₃} : Finset _) ∧ p₂ ∈ ({p₁, p₂, p₃} : Finset _) ∧
        p₃ ∈ ({p₁, p₂, p₃} : Finset _) := by simp
    rw [hf, Finset.prod_insert (by simp [h₁₂, h₁₃]), Finset.prod_insert (by simp [h₂₃]),
      Finset.prod_singleton]
    refine denominator_bound_poly_mul (n := 6) hK (hcoeff _ hmem.1)
      (denominator_bound_poly_mul (n := 4) (e := 365) hK (hcoeff _ hmem.2.1) (hcoeff _ hmem.2.2)
        (by simp [quadratic_poly_nat_degree_quadratic_field_height_bounds]) (by norm_num)) ?_ (by norm_num)
    rw [quadratic_poly_nat_degree_quadratic_field_height_bounds]
    have := natDegree_mul_le (p := quadratic_poly_from_pair p₂) (q := quadratic_poly_from_pair p₃)
    rw [quadratic_poly_nat_degree_quadratic_field_height_bounds, quadratic_poly_nat_degree_quadratic_field_height_bounds] at this
    omega
  obtain ⟨q₀, hq₀⟩ := hS z h_witness_3 0 h0
  obtain ⟨q₁, hq₁⟩ := hS z h_witness_3 1 h1
  rw [sub_zero] at hq₀
  set x := (complex_coord_from_norms q₀ q₁).1
  have hxre : (x : ℝ) = z.re := (coord_from_norms_correct hq₀ hq₁).1
  have hsq : IsSquare (f.eval x) := by
    rw [hf, eval_prod]
    refine Finset.prod_induction _ IsSquare (fun _ _ ↦ IsSquare.mul) IsSquare.one fun p hp ↦ ?_
    obtain ⟨j, rfl⟩ := v_dvd_p p hp
    obtain ⟨t, ht⟩ := hS z h_witness_3 (w j) (w_in_s j).1
    refine ⟨t, ?_⟩
    have e := Complex.sq_norm (z - w j)
    rw [ht, Complex.normSq_apply] at e
    simp only [Complex.sub_re, Complex.sub_im, h_im_lower_bound] at e
    apply Rat.cast_injective (α := ℝ)
    simp only [quadratic_poly_from_pair, eval_add, eval_pow, eval_sub, eval_X, eval_C]
    push_cast
    rw [hxre, diophantine_approximation_property_main_result, h_diophantine_approx]
    linear_combination -e
  obtain ⟨y, hy⟩ := hsq
  have hxb := h_subgroup _ f hsep total_coeff_degree h_height_bounded x y (by rw [hy, sq])
  have hz : z = ((x : ℝ) : ℂ) := Complex.ext (by simp [hxre]) (by simp [h_im_lower_bound])
  have h_pos_zero_two : G (G^[2] g ^ 2814) ≤ G^[5] g :=
    hL.1.iterate_bound_apply_g (hL.1.two_pow_q_le_C (hL.1.lift_iterate_monotone (by norm_num) le_rfl)
      (le_trans (by norm_num) (hL.1.billion_le_triple_iterate g)))
  have tag_bound : 2 * G (G^[2] g ^ 2814) * 1 ≤ G^[6] g := by
    rw [mul_one]
    exact hL.1.entropy_subadditive (hL.1.up (le_trans (by norm_num) (hL.1.thousand_le_double_iterate g)) (by norm_num)) h_pos_zero_two
  refine ⟨⟨|x|, (denominator_bound_abs hxb).mono (hL.le h_pos_zero_two (by norm_num)), ?_⟩,
    ⟨|x - 1|, (denominator_bound_abs (hxb.sub_2 (⟨by norm_num, by norm_num⟩ : prop_rational_bounded_by_g 1 1))).mono
      (hL.le tag_bound (by norm_num)), ?_⟩⟩
  · rw [hz, Complex.dist_eq, sub_zero, Complex.norm_real, Real.norm_eq_abs]
    push_cast
    rfl
  · rw [hz, Complex.dist_eq, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    push_cast
    rfl

end valuation_height_bounds_4.algebraic_height_bounds
