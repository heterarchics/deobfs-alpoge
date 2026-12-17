module
public import Proofs.elliptic_curve_height_2

public section

namespace valuation_height_bounds_4

open MvPolynomial Finset

private noncomputable def split_pair_valuation_height_bounds_5 (d e : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 e + Finsupp.single 1 (d - e)

private lemma split_pair_zero_component (d e : ℕ) : split_pair_valuation_height_bounds_5 d e 0 = e := by
  simp [split_pair_valuation_height_bounds_5]

private lemma split_pair_one_component (d e : ℕ) : split_pair_valuation_height_bounds_5 d e 1 = d - e := by
  simp [split_pair_valuation_height_bounds_5]

private lemma split_pair_surjective {d : ℕ} {m : Fin 2 →₀ ℕ} (hm : m.degree = d) :
    m 0 < d + 1 ∧ m = split_pair_valuation_height_bounds_5 d (m 0) := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hm
  refine ⟨by omega, ?_⟩
  ext i
  fin_cases i
  · simp [split_pair_zero_component]
  · simp only [Fin.mk_one, split_pair_one_component]
    omega

private lemma homogeneous_eval_expansion_valuation_height_bounds_5 {f : MvPolynomial (Fin 2) ℚ} {d : ℕ} (hf : f.IsHomogeneous d)
    (w : Fin 2 → ℚ) :
    eval w f =
      ∑ e ∈ range (d + 1), f.coeff (split_pair_valuation_height_bounds_5 d e) * (w 0 ^ e * w 1 ^ (d - e)) := by
  have hinj : Set.InjOn (split_pair_valuation_height_bounds_5 d) (range (d + 1)) := by
    intro a _ b _ h
    simpa [split_pair_zero_component] using DFunLike.congr_fun h 0
  have hsub : f.support ⊆ (range (d + 1)).image (split_pair_valuation_height_bounds_5 d) := by
    intro m hm
    have total_coeff_degree : m.degree = d := by
      by_contra hd
      exact (mem_support_iff.mp hm) (hf.coeff_eq_zero hd)
    obtain ⟨h0, hm0⟩ := split_pair_surjective total_coeff_degree
    exact mem_image.2 ⟨m 0, mem_range.2 h0, hm0.symm⟩
  rw [eval_eq', sum_subset hsub fun m _ hm => by simp [notMem_support_iff.mp hm], sum_image hinj]
  refine sum_congr rfl fun e _ => ?_
  simp [Fin.prod_univ_two, split_pair_zero_component, split_pair_one_component]

private lemma coeffs_zero_implies_poly_zero {f : MvPolynomial (Fin 2) ℚ} {d : ℕ}
    (hf : f.IsHomogeneous d) (hc : ∀ e < d + 1, f.coeff (split_pair_valuation_height_bounds_5 d e) = 0) : f = 0 := by
  by_contra rational_in_zmultiples_implies_zero
  obtain ⟨m, hm⟩ := ne_zero_iff.mp rational_in_zmultiples_implies_zero
  have total_coeff_degree : m.degree = d := by
    by_contra hd
    exact hm (hf.coeff_eq_zero hd)
  obtain ⟨h0, hm0⟩ := split_pair_surjective total_coeff_degree
  exact hm (by rw [hm0]; exact hc _ h0)

private lemma vanishing_at_distinct_points_implies_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : MvPolynomial (Fin 2) ℚ} {d : ℕ} (hf : f.IsHomogeneous d) (w : ι → Fin 2 → ℚ)
    (hcard : Fintype.card ι = d + 1) (hw : ∀ b, w b ≠ 0)
    (log_height_div : ∀ b b', b ≠ b' → w b 0 * w b' 1 ≠ w b' 0 * w b 1)
    (house_zero_eq_zero_house_function_and_theta_polynomials : ∀ b, eval (w b) f = 0) : f = 0 := by
  set c : ℕ → ℚ := fun e => f.coeff (split_pair_valuation_height_bounds_5 d e) with hc
  set p : Polynomial ℚ := ∑ e ∈ range (d + 1), Polynomial.C (c e) * Polynomial.X ^ e with hp
  have hpc : ∀ m, p.coeff m = if m < d + 1 then c m else 0 := by
    intro m
    simp [hp, Polynomial.finsetSum_coeff]
  have hpe : ∀ b, w b 1 ≠ 0 → w b 1 ^ d * p.eval (w b 0 / w b 1) = 0 := by
    intro b hb
    rw [← house_zero_eq_zero_house_function_and_theta_polynomials b, homogeneous_eval_expansion_valuation_height_bounds_5 hf, hp, Polynomial.eval_finsetSum, mul_sum]
    refine sum_congr rfl fun e he => ?_
    have hle : e ≤ d := Nat.lt_succ_iff.mp (mem_range.mp he)
    have house_pow_le_pow_house : w b 1 ^ d = w b 1 ^ (d - e) * w b 1 ^ e := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      house_pow_le_pow_house, div_pow, hc]
    field_simp
  have hp0 : p = 0 := by
    set S := univ.filter fun b => w b 1 ≠ 0 with hS
    have hinj : Set.InjOn (fun b => w b 0 / w b 1) S := by
      intro b hb b' hb' h
      by_contra kernel_nonzero
      simp only [hS, mem_coe, mem_filter, mem_univ, true_and] at hb hb'
      exact log_height_div b b' kernel_nonzero ((div_eq_div_iff hb hb').mp h)
    refine Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero
      (S.image fun b => w b 0 / w b 1) ?_ ?_
    · rw [card_image_of_injOn hinj]
      by_cases cubic_diophantine_bound_for_helper_fn : ∀ b, w b 1 ≠ 0
      · have cover_by_balls_2 : S = univ := filter_true_of_mem fun b _ => cubic_diophantine_bound_for_helper_fn b
        rw [cover_by_balls_2, card_univ, hcard, Polynomial.degree_lt_iff_coeff_zero]
        intro m hm
        rw [hpc, ite_eq_right_iff]
        omega
      · simp only [not_forall, not_not] at cubic_diophantine_bound_for_helper_fn
        obtain ⟨b₀, hb₀⟩ := cubic_diophantine_bound_for_helper_fn
        have hx : w b₀ 0 ≠ 0 := by
          intro h0
          apply hw b₀
          ext i
          fin_cases i <;> simp [h0, hb₀]
        have hcd : c d = 0 := by
          have h := house_zero_eq_zero_house_function_and_theta_polynomials b₀
          rw [homogeneous_eval_expansion_valuation_height_bounds_5 hf, sum_eq_single d] at h
          · simpa [hb₀, hx, hc] using h
          · intro e he kernel_nonzero
            have : d - e ≠ 0 := by
              have := mem_range.mp he
              omega
            simp [hb₀, this]
          · intro h
            simp at h
        have hsub : univ.erase b₀ ⊆ S := by
          intro b hb
          simp only [hS, mem_filter, mem_univ, true_and]
          intro h1
          exact log_height_div b b₀ (ne_of_mem_erase hb) (by simp [h1, hb₀])
        have h_card_sum_3 : d ≤ S.card := by
          have := card_le_card hsub
          rw [card_erase_of_mem (mem_univ _), card_univ, hcard] at this
          omega
        refine lt_of_lt_of_le (b := (d : WithBot ℕ)) ?_ (WithBot.coe_le_coe.mpr h_card_sum_3)
        rw [Polynomial.degree_lt_iff_coeff_zero]
        intro m hm
        rw [hpc]
        split_ifs with h
        · rw [show m = d by omega]
          exact hcd
        · rfl
    · intro x hx
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
      have hb1 : w b 1 ≠ 0 := (mem_filter.mp hb).2
      exact (mul_eq_zero.mp (hpe b hb1)).resolve_left (pow_ne_zero _ hb1)
  refine coeffs_zero_implies_poly_zero hf fun e he => ?_
  have h := congrArg (fun q => Polynomial.coeff q e) hp0
  simp only [hpc, he, ite_true, Polynomial.coeff_zero] at h
  exact h

private lemma homogeneous_degree_rewrite_root_height_bounds_3 {p : MvPolynomial (Fin 2) ℤ} {m n : ℕ} (h : p.IsHomogeneous m)
    (hmn : m = n) : p.IsHomogeneous n :=
  hmn ▸ h

private lemma int_cast_is_homogeneous_zero (z : ℤ) : (z : MvPolynomial (Fin 2) ℤ).IsHomogeneous 0 := by
  convert isHomogeneous_C (Fin 2) z using 1
  simp

private lemma is_homogeneous_power_four (A B : ℤ) (i : ℕ) (c : Fin 2) :
    (iterated_duplication_polynomials A B i c).IsHomogeneous (4 ^ i) := by
  induction i generalizing c with
  | zero => fin_cases c <;> simpa [iterated_duplication_polynomials] using isHomogeneous_X ℤ _
  | succ i ih =>
    have hU := ih 0
    have hV := ih 1
    have h2 := int_cast_is_homogeneous_zero 2
    have h4 := int_cast_is_homogeneous_zero 4
    have z_sub_x_ne_zero := int_cast_is_homogeneous_zero 8
    have hA := int_cast_is_homogeneous_zero A
    have hB := int_cast_is_homogeneous_zero B
    push_cast at h2 h4 z_sub_x_ne_zero
    fin_cases c
    · show (duplication_map A B (iterated_duplication_polynomials A B i) 0).IsHomogeneous _
      simp only [duplication_map, Matrix.cons_val_zero]
      refine ((((homogeneous_degree_rewrite_root_height_bounds_3 (n := 4 ^ (i + 1)) (hU.pow 4) ?_).sub
        (homogeneous_degree_rewrite_root_height_bounds_3 (n := 4 ^ (i + 1)) (((h2.mul hA).mul (hU.pow 2)).mul (hV.pow 2))
          ?_)).sub
        (homogeneous_degree_rewrite_root_height_bounds_3 (n := 4 ^ (i + 1)) (((z_sub_x_ne_zero.mul hB).mul hU).mul (hV.pow 3)) ?_)).add
        (homogeneous_degree_rewrite_root_height_bounds_3 (n := 4 ^ (i + 1)) ((hA.pow 2).mul (hV.pow 4)) ?_)) <;> ring
    · show (duplication_map A B (iterated_duplication_polynomials A B i) 1).IsHomogeneous _
      simp only [duplication_map, Matrix.cons_val_one, Matrix.cons_val_zero]
      refine homogeneous_degree_rewrite_root_height_bounds_3 (n := 4 ^ (i + 1)) ((h4.mul hV).mul
        (((homogeneous_degree_rewrite_root_height_bounds_3 (n := 3 * 4 ^ i) (hU.pow 3) ?_).add
          (homogeneous_degree_rewrite_root_height_bounds_3 (n := 3 * 4 ^ i) ((hA.mul hU).mul (hV.pow 2)) ?_)).add
          (homogeneous_degree_rewrite_root_height_bounds_3 (n := 3 * 4 ^ i) (hB.mul (hV.pow 3)) ?_))) ?_ <;> ring

private lemma sum_three_times_pow_four (j : ℕ) : ∑ i ∈ range j, 3 * 4 ^ i = 4 ^ j - 1 := by
  induction j with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, pow_succ]
    have := Nat.one_le_pow n 4 (by norm_num)
    omega

private lemma is_homogeneous_degree_four_pow_minus_one (A B : ℤ) (j : ℕ) (a : Fin j → Fin 4) :
    (height_basis_product A B j a).IsHomogeneous (4 ^ j - 1) := by
  have h3 : ∀ i : Fin j, 4 ^ (i : ℕ) * (a i : ℕ) + 4 ^ (i : ℕ) * (3 - (a i : ℕ)) =
      3 * 4 ^ (i : ℕ) := by
    intro i
    have := (a i).isLt
    rw [← mul_add, Nat.add_sub_cancel' (by omega), mul_comm]
  have hsum : ∑ i : Fin j, (4 ^ (i : ℕ) * (a i : ℕ) + 4 ^ (i : ℕ) * (3 - (a i : ℕ))) =
      4 ^ j - 1 := by
    rw [sum_congr rfl fun i _ => h3 i, Fin.sum_univ_eq_sum_range (fun i => 3 * 4 ^ i) j,
      sum_three_times_pow_four]
  rw [← hsum]
  exact IsHomogeneous.prod _ _ _ fun i _ =>
    ((is_homogeneous_power_four A B i 0).pow _).mul ((is_homogeneous_power_four A B i 1).pow _)

private lemma eval_int_cast_commutes_valuation_height_bounds_5 (x : Fin 2 → ℤ) (p : MvPolynomial (Fin 2) ℤ) :
    ((eval x p : ℤ) : ℚ) = eval (fun i => (x i : ℚ)) (map (Int.castRingHom ℚ) p) := by
  rw [eval_map, ← eq_intCast (Int.castRingHom ℚ), eval, coe_eval₂Hom, eval₂_comp_left,
    RingHom.comp_id]
  rfl

theorem linear_independence_implies_nonsingular_main : linear_independence_implies_nonsingular := by
  intro h_ae_linear A B hAB j v boolean_component_weight log_height_div det_bound_divisibility
  set M := evaluation_matrix_valuation_height_bounds_5 A B j v with hM
  have hdet' : (M.map (Int.castRingHom ℚ)).det = 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, det_bound_divisibility, map_zero]
  obtain ⟨lam, is_homogeneous_2, discrete_gaussian_lattice⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet'
  set s : (Fin j → Fin 4) → MvPolynomial (Fin 2) ℚ :=
    fun a => map (Int.castRingHom ℚ) (height_basis_product A B j a) with hs
  have rational_in_zmultiples_implies_zero : ∑ a, lam a • s a ≠ 0 := by
    intro h
    apply is_homogeneous_2
    funext a
    exact Fintype.linearIndependent_iff.mp (h_ae_linear A B hAB j) lam h a
  have hfh : (∑ a, lam a • s a).IsHomogeneous (4 ^ j - 1) := by
    refine IsHomogeneous.sum _ _ _ fun a _ => ?_
    rw [smul_eq_C_mul]
    exact ((is_homogeneous_degree_four_pow_minus_one A B j a).map _).C_mul _
  refine rational_in_zmultiples_implies_zero (vanishing_at_distinct_points_implies_zero hfh (fun b i => (v b i : ℚ)) ?_ ?_ ?_ ?_)
  · have := Nat.one_le_pow j 4 (by norm_num)
    simp only [Fintype.card_fun, Fintype.card_fin]
    omega
  · intro b h
    apply boolean_component_weight b
    funext i
    simpa using congrFun h i
  · intro b b' kernel_nonzero h
    exact log_height_div b b' kernel_nonzero (by exact_mod_cast h)
  · intro b
    have h := congrFun discrete_gaussian_lattice b
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, hM, evaluation_matrix_valuation_height_bounds_5, Matrix.of_apply,
      Pi.zero_apply, eq_intCast, eval_int_cast_commutes_valuation_height_bounds_5] at h
    simpa [map_sum, smul_eval, hs] using h

end valuation_height_bounds_4
