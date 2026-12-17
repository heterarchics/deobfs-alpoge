module
public import Proofs.sextic_lift_chain

@[expose] public section

namespace valuation_height_bounds_4.algebraic_height_bounds

open bounded_height_framework.V.algebraic_independence_bounding

variable {G : ℕ → ℕ} {g i : ℕ} {x y : ℚ}

private theorem membership_preserved_under_iteration (hG : good_function_structure_probabilistic_independence_bounds G) (hx : prop_rational_bounded_by_g (G^[i] g) x) {j : ℕ} (hij : i ≤ j) :
    prop_rational_bounded_by_g (G^[j] g) x :=
  hx.mono (hG.lift_iterate_monotone hij le_rfl)

private theorem membership_closed_under_mul (hG : good_function_structure_probabilistic_independence_bounds G) (hx : prop_rational_bounded_by_g (G^[i] g) x)
    (hy : prop_rational_bounded_by_g (G^[i] g) y) : prop_rational_bounded_by_g (G^[i + 1] g) (x * y) :=
  (hx.mul hy).mono (hG.entropy_subadditive le_rfl le_rfl)

private theorem membership_closed_under_sq (hG : good_function_structure_probabilistic_independence_bounds G) (hx : prop_rational_bounded_by_g (G^[i] g) x) :
    prop_rational_bounded_by_g (G^[i + 1] g) (x ^ 2) := by
  rw [sq]
  exact membership_closed_under_mul hG hx hx

private theorem membership_closed_under_div (hG : good_function_structure_probabilistic_independence_bounds G) (hx : prop_rational_bounded_by_g (G^[i] g) x)
    (hy : prop_rational_bounded_by_g (G^[i] g) y) : prop_rational_bounded_by_g (G^[i + 1] g) (x / y) :=
  (hx.div_mem_set hy).mono (hG.entropy_subadditive le_rfl le_rfl)

private theorem iterate_g_add_closure (hG : good_function_structure_probabilistic_independence_bounds G) (hx : prop_rational_bounded_by_g (G^[i] g) x)
    (hy : prop_rational_bounded_by_g (G^[i] g) y) : prop_rational_bounded_by_g (G^[i + 2] g) (x + y) := by
  refine (hx.add hy).mono ?_
  have h := hG.c_plus_8_le_C (hG.entropy_subadditive (i := i) (b := g) (x := G^[i] g) (y := G^[i] g) le_rfl le_rfl)
    (hG.entropy_subadditive (i := i) (b := g) (x := G^[i] g) (y := G^[i] g) le_rfl le_rfl)
  rw [mul_assoc, two_mul]
  exact h

private theorem iterate_g_sub_closure (hG : good_function_structure_probabilistic_independence_bounds G) (hx : prop_rational_bounded_by_g (G^[i] g) x)
    (hy : prop_rational_bounded_by_g (G^[i] g) y) : prop_rational_bounded_by_g (G^[i + 2] g) (x - y) := by
  rw [sub_eq_add_neg]
  exact iterate_g_add_closure hG hx hy.tag_negate

private theorem iterate_g_small_nats_in_closure (hG : good_function_structure_probabilistic_independence_bounds G) {n : ℕ} (hn : n ≤ 999) :
    prop_rational_bounded_by_g (G^[2] g) n :=
  (prop_rational_bounded_by_g.natCast n).mono ((by omega : n + 1 ≤ 1000).trans (hG.thousand_le_double_iterate g))

private theorem complex_dist_squared_formula (p q : ℂ) : dist p q ^ 2 = (p.re - q.re) ^ 2 + (p.im - q.im) ^ 2 := by
  rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

private theorem complex_dist_product_identity (u₀ u₁ z o : ℂ) :
    (2 * dist u₀ u₁ ^ 2 * (dist z u₀ ^ 2 + dist o u₀ ^ 2 - dist z o ^ 2) -
        (dist z u₀ ^ 2 + dist u₀ u₁ ^ 2 - dist z u₁ ^ 2) *
          (dist o u₀ ^ 2 + dist u₀ u₁ ^ 2 - dist o u₁ ^ 2)) ^ 2 =
      (4 * dist z u₀ ^ 2 * dist u₀ u₁ ^ 2 - (dist z u₀ ^ 2 + dist u₀ u₁ ^ 2 - dist z u₁ ^ 2) ^ 2) *
        (4 * dist o u₀ ^ 2 * dist u₀ u₁ ^ 2 -
          (dist o u₀ ^ 2 + dist u₀ u₁ ^ 2 - dist o u₁ ^ 2) ^ 2) := by
  simp only [complex_dist_squared_formula]
  ring

theorem distance_lift_prop_holds : distance_lift_prop := by
  rintro G G' hGG' g u₀ u₁ z o kernel_nonzero ⟨e, he, hde⟩ ⟨a, ha, hda⟩ ⟨c, hc, hdc⟩ ⟨b, hb, hdb⟩
    ⟨d, hd, iterated_deriv_eq⟩ ⟨t, hdt⟩
  have hG := hGG'.1
  have he0 : e ≠ 0 := by
    rintro rfl
    exact kernel_nonzero (dist_eq_zero.1 (by exact_mod_cast hde))
  set A := a ^ 2 + e ^ 2 - c ^ 2 with hA
  set B := b ^ 2 + e ^ 2 - d ^ 2 with hB
  set P := (4 * a ^ 2 * e ^ 2 - A ^ 2) * (4 * b ^ 2 * e ^ 2 - B ^ 2) with hP
  set Q := 2 * e ^ 2 * (a ^ 2 + b ^ 2 - t ^ 2) - A * B with hQ
  have hQP : Q ^ 2 = P := by
    have h := complex_dist_product_identity u₀ u₁ z o
    rw [hde, hda, hdc, hdb, iterated_deriv_eq, hdt] at h
    exact_mod_cast h
  have ht : t ^ 2 = a ^ 2 + b ^ 2 - (A * B + Q) / (2 * e ^ 2) := by
    rw [hQ]
    field_simp
    ring
  have hsq {x : ℚ} (hx : prop_rational_bounded_by_g g x) : prop_rational_bounded_by_g (G^[1] g) (x ^ 2) :=
    membership_closed_under_sq (i := 0) hG hx
  have ideal_to_etale : prop_rational_bounded_by_g (G^[5] g) A :=
    iterate_g_sub_closure hG (iterate_g_add_closure hG (hsq ha) (hsq he))
      (membership_preserved_under_iteration hG (hsq hc) (by norm_num))
  have chain_link : prop_rational_bounded_by_g (G^[5] g) B :=
    iterate_g_sub_closure hG (iterate_g_add_closure hG (hsq hb) (hsq he))
      (membership_preserved_under_iteration hG (hsq hd) (by norm_num))
  have h4 : prop_rational_bounded_by_g (G^[5] g) 4 :=
    membership_preserved_under_iteration hG (iterate_g_small_nats_in_closure (n := 4) hG (by norm_num)) (by norm_num)
  have hfac {x X : ℚ} (hx : prop_rational_bounded_by_g g x) (hX : prop_rational_bounded_by_g (G^[5] g) X) :
      prop_rational_bounded_by_g (G^[8] g) (4 * x ^ 2 * e ^ 2 - X ^ 2) := by
    rw [mul_assoc]
    exact iterate_g_sub_closure hG (membership_closed_under_mul hG h4
      (membership_preserved_under_iteration hG (membership_closed_under_mul hG (hsq hx) (hsq he)) (by norm_num))) (membership_closed_under_sq hG hX)
  have h_degree_bound_35 : prop_rational_bounded_by_g (G^[9] g) Q := by
    refine prop_rational_bounded_by_g.sqrt_mem_set ?_
    rw [hQP, hP]
    exact membership_closed_under_mul hG (hfac ha ideal_to_etale) (hfac hb chain_link)
  have hnum : prop_rational_bounded_by_g (G^[11] g) (A * B + Q) :=
    iterate_g_add_closure hG (membership_preserved_under_iteration hG (membership_closed_under_mul hG ideal_to_etale chain_link) (by norm_num)) h_degree_bound_35
  have hden : prop_rational_bounded_by_g (G^[11] g) (2 * e ^ 2) := by
    refine membership_preserved_under_iteration hG (membership_closed_under_mul hG (iterate_g_small_nats_in_closure (n := 2) hG (by norm_num))
      (membership_preserved_under_iteration hG (hsq he) (by norm_num))) (by norm_num)
  have h_one_le_pow_10 : prop_rational_bounded_by_g (G^[14] g) t := by
    refine prop_rational_bounded_by_g.sqrt_mem_set ?_
    rw [ht]
    exact iterate_g_sub_closure hG (membership_preserved_under_iteration hG (iterate_g_add_closure hG (hsq ha) (hsq hb)) (by norm_num))
      (membership_closed_under_div hG hnum hden)
  exact ⟨t, h_one_le_pow_10.mono (hGG'.le le_rfl (by norm_num)), hdt⟩

end valuation_height_bounds_4.algebraic_height_bounds
