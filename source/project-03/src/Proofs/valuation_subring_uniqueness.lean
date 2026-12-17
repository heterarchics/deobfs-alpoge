module

public import Proofs.derivation_valuation_tower_bound

@[expose] public section

noncomputable section

open Polynomial

namespace bounded_height_framework.gaussian_theta_transformations

variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]

private theorem valuation_subring_comap_le_one (W : ValuationSubring Ω) (a : F) :
    W.valuation (algebraMap F Ω a) ≤ 1 ↔ a ∈ W.comap (algebraMap F Ω) := by
  rw [ValuationSubring.valuation_le_one_iff, ValuationSubring.mem_comap]

private theorem valuation_lt_one_iff_mem_ideal_algebraic_height_bounds_5 (W : ValuationSubring Ω) (a : F) :
    W.valuation (algebraMap F Ω a) < 1 ↔ (W.comap (algebraMap F Ω)).valuation a < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff,
    ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or,
    ValuationSubring.mem_comap, map_inv₀, map_eq_zero]

private theorem valuation_product_less_than_one (W : ValuationSubring Ω) {a b : Ω}
    (ha : W.valuation a < 1) (hb : W.valuation b ≤ 1) : W.valuation (a * b) < 1 := by
  rw [map_mul]
  calc W.valuation a * W.valuation b ≤ W.valuation a * 1 := by gcongr
    _ = W.valuation a := mul_one _
    _ < 1 := ha

private theorem exists_monic_poly_vanishing_at_aeval (A : ValuationSubring F) {x : Ω} (hx : x ≠ 0)
    (P Q : F[X]) (hP : ∀ k, P.coeff k ∈ A) (hQ : ∀ k, Q.coeff k ∈ A)
    (h : aeval x P = aeval x⁻¹ Q) :
    ∃ p : F[X], p.Monic ∧ (∀ k, p.coeff k ∈ A) ∧ aeval (aeval x P) p = 0 := by
  classical
  let _ : Algebra A Ω := ((algebraMap F Ω).comp A.subtype).toAlgebra
  have aeval_scaling_homogeneous_norm_and_integral_dependence : ∀ (r : A) (z : Ω), r • z = algebraMap F Ω r * z := fun r z => Algebra.smul_def r z
  set d := P.natDegree + Q.natDegree
  let N : Submodule A Ω := Submodule.span A ↑((Finset.range (d + 1)).image (x ^ ·))
  have hgen : ∀ k ≤ d, x ^ k ∈ N := fun k hk =>
    Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image.2
      ⟨k, Finset.mem_range.2 (Nat.lt_succ_of_le hk), rfl⟩))
  have log_height_bound_2 : ∀ c : F, c ∈ A → ∀ k ≤ d, algebraMap F Ω c * x ^ k ∈ N := by
    intro c hc k hk
    have := N.smul_mem (⟨c, hc⟩ : A) (hgen k hk)
    rwa [aeval_scaling_homogeneous_norm_and_integral_dependence] at this
  have hstab : ∀ n ∈ N, aeval x P • n ∈ N := by
    intro n hn
    rw [smul_eq_mul]
    induction hn using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
      have hk' := Finset.mem_range.1 hk
      by_cases nat_degree_le_k : Q.natDegree ≤ k
      · rw [h, aeval_eq_sum_range, Finset.sum_mul]
        refine N.sum_mem fun m hm => ?_
        have hm' := Finset.mem_range.1 hm
        have house_pow_le_pow_house : x⁻¹ ^ m * x ^ k = x ^ (k - m) := by
          rw [← pow_sub_mul_pow x (show m ≤ k by omega), inv_pow, mul_comm (x ^ (k - m)),
            ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hx), one_mul]
        rw [Algebra.smul_def, mul_assoc, house_pow_le_pow_house]
        exact log_height_bound_2 _ (hQ m) _ (by omega)
      · rw [aeval_eq_sum_range, Finset.sum_mul]
        refine N.sum_mem fun m hm => ?_
        have hm' := Finset.mem_range.1 hm
        rw [Algebra.smul_def, mul_assoc, ← pow_add]
        exact log_height_bound_2 _ (hP m) _ (by omega)
    | zero => rw [mul_zero]; exact N.zero_mem
    | add a b _ _ ha hb => rw [mul_add]; exact N.add_mem ha hb
    | smul r a _ ha =>
      rw [aeval_scaling_homogeneous_norm_and_integral_dependence, mul_left_comm, ← aeval_scaling_homogeneous_norm_and_integral_dependence]
      exact N.smul_mem r ha
  have hN : N ≠ ⊥ := by
    intro hbot
    have h1 : x ^ 0 ∈ N := hgen 0 (Nat.zero_le _)
    rw [hbot, Submodule.mem_bot, pow_zero] at h1
    exact one_ne_zero h1
  obtain ⟨p, pm_intertwining, hp⟩ := isIntegral_of_smul_mem_submodule N hN ⟨_, rfl⟩ (aeval x P) hstab
  refine ⟨p.map A.subtype, pm_intertwining.map _, fun k => ?_, ?_⟩
  · rw [coeff_map]; exact (p.coeff k).2
  · rw [aeval_def, eval₂_map]
    exact hp

private theorem valuation_subring_order_from_comap (W₁ W₂ : ValuationSubring Ω) (sym_implies : Algebra.IsAlgebraic F Ω)
    (hc : W₁.comap (algebraMap F Ω) = W₂.comap (algebraMap F Ω))
    (hS : ∀ (p : F[X]) (y : Ω), p.Monic → (∀ i, p.coeff i ∈ W₁.comap (algebraMap F Ω)) →
      aeval y p = 0 → W₁.valuation y < 1 → W₂.valuation (1 + y) < 1 → False) :
    W₁ ≤ W₂ := by
  classical
  intro x hx1
  by_contra hx2
  have hx0 : x ≠ 0 := by rintro rfl; exact hx2 W₂.zero_mem
  obtain ⟨p, hp0, hpx⟩ := sym_implies.isAlgebraic x
  set A := W₁.comap (algebraMap F Ω)
  set v := A.valuation
  have hsupp : p.support.Nonempty := Polynomial.nonempty_support_iff.2 hp0
  obtain ⟨j₀, sieve_bound, h_max_image_2⟩ := p.support.exists_max_image (fun j => v (p.coeff j)) hsupp
  set S := p.support.filter (fun j => v (p.coeff j) = v (p.coeff j₀))
  have nonempty_set : S.Nonempty := ⟨j₀, Finset.mem_filter.2 ⟨sieve_bound, rfl⟩⟩
  set i := S.max' nonempty_set
  have hiS : i ∈ S := S.max'_mem nonempty_set
  have mem_support_2 : i ∈ p.support := (Finset.mem_filter.1 hiS).1
  have h_coeff_val_eq : v (p.coeff i) = v (p.coeff j₀) := (Finset.mem_filter.1 hiS).2
  set c := p.coeff i
  have hc0 : c ≠ 0 := Polynomial.mem_support_iff.1 mem_support_2
  have hvc : 0 < v c := v.pos_iff.2 hc0
  have hle : ∀ j, v (p.coeff j) ≤ v c := by
    intro j
    by_cases hj : j ∈ p.support
    · rw [h_coeff_val_eq]; exact h_max_image_2 j hj
    · rw [Polynomial.notMem_support_iff.1 hj, map_zero]; exact zero_le
  have hlt : ∀ j, i < j → v (p.coeff j) < v c := by
    intro j hij
    refine lt_of_le_of_ne (hle j) fun heq => ?_
    have hj : j ∈ p.support := by
      rw [Polynomial.mem_support_iff]
      intro h0
      rw [h0, map_zero] at heq
      exact hvc.ne heq
    have h_mem_filter_7 : j ∈ S := Finset.mem_filter.2 ⟨hj, heq.trans h_coeff_val_eq⟩
    exact absurd (S.le_max' j h_mem_filter_7) (not_le.2 hij)
  set a : ℕ → F := fun j => p.coeff j / c with ha_def
  have ha_mem : ∀ j, a j ∈ A := by
    intro j
    rw [← ValuationSubring.valuation_le_one_iff, ha_def, map_div₀]
    exact (div_le_one₀ hvc).2 (hle j)
  have ha_lt : ∀ j, i < j → v (a j) < 1 := by
    intro j hij
    rw [ha_def, map_div₀]
    exact (div_lt_one₀ hvc).2 (hlt j hij)
  have hca : ∀ j, algebraMap F Ω c * algebraMap F Ω (a j) = algebraMap F Ω (p.coeff j) := by
    intro j
    rw [← map_mul, ha_def, mul_div_cancel₀ _ hc0]
  set n := p.natDegree
  set T := Finset.range (n + 1)
  have opaque_X_property_from_group_data : i ≤ n := le_natDegree_of_mem_supp i mem_support_2
  set P : F[X] := ∑ j ∈ T.filter (fun j => i < j), monomial (j - i) (a j) with h_p_def_4
  set L : F[X] := ∑ j ∈ T.filter (fun j => j < i), monomial (i - j) (a j) with hessian_def
  have hPx : aeval x P = ∑ j ∈ T.filter (fun j => i < j), algebraMap F Ω (a j) * x ^ (j - i) := by
    rw [h_p_def_4, map_sum]
    simp only [aeval_monomial]
  have l_x_prime_eq : aeval x⁻¹ L = ∑ j ∈ T.filter (fun j => j < i),
      algebraMap F Ω (a j) * x⁻¹ ^ (i - j) := by
    rw [hessian_def, map_sum]
    simp only [aeval_monomial]
  have hsplit : ∀ f : ℕ → Ω, ∑ j ∈ T, f j =
      f i + ∑ j ∈ T.filter (fun j => i < j), f j + ∑ j ∈ T.filter (fun j => j < i), f j := by
    intro f
    rw [← Finset.sum_filter_add_sum_filter_not T (fun j => j < i),
      ← Finset.sum_filter_add_sum_filter_not (T.filter (fun j => ¬ j < i)) (fun j => i < j)]
    have h1 : (T.filter (fun j => ¬ j < i)).filter (fun j => i < j) =
        T.filter (fun j => i < j) := by
      ext j; simp only [Finset.mem_filter]; constructor
      · rintro ⟨⟨h, _⟩, h'⟩; exact ⟨h, h'⟩
      · rintro ⟨h, h'⟩; exact ⟨⟨h, by omega⟩, h'⟩
    have h2 : (T.filter (fun j => ¬ j < i)).filter (fun j => ¬ i < j) = {i} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_singleton, T, Finset.mem_range]
      constructor
      · rintro ⟨⟨_, h⟩, h'⟩; omega
      · rintro rfl; exact ⟨⟨by omega, by omega⟩, by omega⟩
    rw [h1, h2, Finset.sum_singleton]
    ring
  have hrel : 1 + aeval x P + aeval x⁻¹ L = 0 := by
    have kernel_nonzero : x ^ i * algebraMap F Ω c ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hx0) ((_root_.map_ne_zero _).2 hc0)
    refine (mul_eq_zero.1 ?_).resolve_left kernel_nonzero
    have hsum : aeval x p = ∑ j ∈ T, algebraMap F Ω (p.coeff j) * x ^ j := by
      rw [aeval_eq_sum_range]
      simp only [Algebra.smul_def, T, n]
    rw [hpx, hsplit] at hsum
    rw [hPx, l_x_prime_eq, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, hsum]
    congr 1
    · congr 1
      · rw [mul_one, mul_comm]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hij := (Finset.mem_filter.1 hj).2
        have house_pow_le_pow_house : x ^ i * x ^ (j - i) = x ^ j := by
          rw [← pow_add]; congr 1; omega
        linear_combination (algebraMap F Ω c * algebraMap F Ω (a j)) * house_pow_le_pow_house + x ^ j * hca j
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hij := (Finset.mem_filter.1 hj).2
      have house_pow_le_pow_house : x ^ i * x⁻¹ ^ (i - j) = x ^ j := by
        rw [← pow_sub_mul_pow x hij.le, mul_comm (x ^ (i - j)), mul_assoc, ← mul_pow,
          mul_inv_cancel₀ hx0, one_pow, mul_one]
      linear_combination (algebraMap F Ω c * algebraMap F Ω (a j)) * house_pow_le_pow_house + x ^ j * hca j
  have hy1 : W₁.valuation (aeval x P) < 1 := by
    rw [hPx]
    refine Valuation.map_sum_lt _ one_ne_zero fun j hj => ?_
    refine valuation_product_less_than_one W₁ ((valuation_lt_one_iff_mem_ideal_algebraic_height_bounds_5 W₁ _).2
      (ha_lt j (Finset.mem_filter.1 hj).2)) ?_
    rw [map_pow]
    exact pow_le_one' ((ValuationSubring.valuation_le_one_iff _ _).2 hx1) _
  have inv_in_set : W₂.valuation x⁻¹ < 1 := by
    rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, inv_inv]
    exact Or.inr hx2
  have hy2 : W₂.valuation (1 + aeval x P) < 1 := by
    rw [show 1 + aeval x P = -aeval x⁻¹ L by linear_combination hrel, Valuation.map_neg, l_x_prime_eq]
    refine Valuation.map_sum_lt _ one_ne_zero fun j hj => ?_
    have hij := (Finset.mem_filter.1 hj).2
    rw [mul_comm]
    refine valuation_product_less_than_one W₂ ?_ ((valuation_subring_comap_le_one W₂ _).2 (hc ▸ ha_mem j))
    rw [map_pow]
    exact pow_lt_one₀ zero_le inv_in_set (by omega)
  have hQ : aeval x P = aeval x⁻¹ (-1 - L) := by
    rw [map_sub, map_neg, map_one]; linear_combination hrel
  have coeff_in_a_2 : ∀ k, P.coeff k ∈ A := by
    intro k
    rw [h_p_def_4, finsetSum_coeff]
    refine sum_mem fun j _ => ?_
    rw [coeff_monomial]
    split_ifs
    · exact ha_mem j
    · exact A.zero_mem
  have coeff_in_a : ∀ k, (-1 - L).coeff k ∈ A := by
    intro k
    have h1 : (1 : F[X]).coeff k ∈ A := by
      rw [coeff_one]
      split_ifs
      · exact A.one_mem
      · exact A.zero_mem
    have hL : L.coeff k ∈ A := by
      rw [hessian_def, finsetSum_coeff]
      refine sum_mem fun j _ => ?_
      rw [coeff_monomial]
      split_ifs
      · exact ha_mem j
      · exact A.zero_mem
    rw [coeff_sub, coeff_neg]
    exact sub_mem (neg_mem h1) hL
  obtain ⟨q, hqm, h_coeff_bounded, hq⟩ := exists_monic_poly_vanishing_at_aeval A hx0 P _ coeff_in_a_2 coeff_in_a hQ
  exact hS q _ hqm h_coeff_bounded hq hy1 hy2

theorem contradiction_implies_uniqueness_instance : contradiction_implies_uniqueness := by
  intro hS F Ω _ _ _ sym_implies W₁ W₂ hH hc
  exact le_antisymm (valuation_subring_order_from_comap W₁ W₂ sym_implies hc (hS F Ω W₁ W₂ hH hc))
    (valuation_subring_order_from_comap W₂ W₁ sym_implies hc.symm (hS F Ω W₂ W₁ (hc ▸ hH) hc.symm))

end bounded_height_framework.gaussian_theta_transformations
