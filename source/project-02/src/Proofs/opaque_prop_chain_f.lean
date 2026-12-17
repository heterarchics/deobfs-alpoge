import Proofs.bounded_height_approximation
import Proofs.measurable_partial_sums

noncomputable section

namespace bounded_height_framework.algebraic_independence_bounding

open scheme_height_bounds scheme_height_bounds.main_approximation_theorem
open Module reduced_basis_valuation NumberField special_subvariety_dynamical_conjectures Polynomial Val
open scoped NNReal Classical

theorem implies_opaque_prop_chain_f : implication_chain_f_transcendence_main_implications_3 := by
  intro pl deg_lex_monomial_order ⟨c₁, t₁, hc₁⟩ ⟨c₂, t₂, hc₂⟩
  refine ⟨fun p => c₂ (p.1, p.2.2) * (∑ s ∈ Finset.range (p.2.1 + 1), c₁ (p.1, s) + 1), .real_mul (by fun_prop)
    ((finite_sum_measurable.real_sum_measurable (f := fun q : (ℕ × ℕ × ℕ) × ℕ => c₁ (q.1.1, q.2)) (by fun_prop) (by fun_prop)).real_add
      (.const _)), fun d N₀ J => ?_⟩
  obtain ⟨A, eA, hA, hce⟩ := hc₂ d J
  choose Cb inverse_twelve_k_sq range_bdd_above ht_result using fun s => hc₁ d s
  have hS : 0 ≤ ∑ s ∈ Finset.range (N₀ + 1), Cb s := Finset.sum_nonneg fun s _ => range_bdd_above s
  refine ⟨A * (∑ s ∈ Finset.range (N₀ + 1), Cb s + 1), by simp only [eA, inverse_twelve_k_sq], by positivity, ?_⟩
  clear eA inverse_twelve_k_sq hc₁ hc₂
  intro F K _ _ _ _ _ _ n C hd P X s r g n₀ n₁ b u η B e R no_w_ne_one hmo hgen hg h₀ h₁ hodd log_height_rational_bound lin_form_lower_bnd hR
  obtain ⟨S₀, h_regulator_bound, h_product_bound_7⟩ := ht_result s F hd b no_w_ne_one.points
  have hν : ∀ l, ∃ κ : has_int_sieve_bilinear_intersection_axioms_2 g J, R l < 2 * g - 2 → good_generators_with_m_condition C X g l κ.ν κ.m ∧ κ.genus_slope_function ≤ R l := fun l =>
    (hR l).elim (fun h => ⟨0, fun h' => (h'.not_ge h).elim⟩) fun ⟨κ, h⟩ => ⟨κ, fun _ => h⟩
  choose ν hν using hν
  obtain ⟨c, q, ⟨hq, hq', hc⟩, h_analytic_at_7⟩ := hce F K n C hd P X s r N₀ g n₀ n₁ b u η B e
    (S₀.filter fun l => R l < 2 * g - 2 ∧ l N₀.factorial = 1) ν no_w_ne_one hmo hgen hg h₀ h₁ hodd log_height_rational_bound lin_form_lower_bnd
    fun l hl => ⟨(Finset.mem_filter.1 hl).2.2, (hν l (Finset.mem_filter.1 hl).2.1).1⟩
  have hh : A * (B + ∑ l ∈ S₀.filter fun l => R l < 2 * g - 2 ∧ l N₀.factorial = 1, index_shift_fn l + safe_pair_index F + 1) ≤
      A * (∑ s ∈ Finset.range (N₀ + 1), Cb s + 1) * (B + ht b + safe_pair_index F + 1) := by
    have corollary_Q : 0 ≤ ht b := (pl.part.1 _ _ b b fun j => .inr (.inr ⟨j, rfl⟩)).1
    have hL := (pl.plain F).2.2.2.1
    have hB : 0 ≤ B := by obtain ⟨κ, _, h, _⟩ := lin_form_lower_bnd; simpa using h ∅
    have parameter_y_at_least_one : Cb s ≤ ∑ s ∈ Finset.range (N₀ + 1), Cb s :=
      Finset.single_le_sum (fun s _ => range_bdd_above s) (Finset.mem_range.2 (by have := no_w_ne_one.le; omega))
    have y2 := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset
      (fun l => R l < 2 * g - 2 ∧ l N₀.factorial = 1) S₀) fun l _ _ => (P.finite_place_val_positive l).le).trans h_regulator_bound
    have h_zero_set_cover : Cb s * (ht b + 1) ≤ (∑ s ∈ Finset.range (N₀ + 1), Cb s) * (B + ht b + safe_pair_index F + 1) :=
      mul_le_mul parameter_y_at_least_one (by linarith) (by positivity) hS
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hA
  refine ⟨c, q, ⟨hq, hq'.trans hh, fun k w hw => ⟨(hc k w hw).1, fun i => ((hc k w hw).2 i).trans hh⟩⟩, ?_⟩
  clear hh hc hq' hce ht_result
  intro v l t frame_derivative_formula ht e
  have ha : weighted_homogeneous_support_condition v l := ⟨frame_derivative_formula, t, ht, e⟩
  have hχ : (0 : ℝ) ≤ 2 * g - 2 := by
    have : (2 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  obtain ⟨-, p1, p2⟩ := deg_lex_monomial_order.pole v s r b u
  obtain ⟨p2, two_pow_le_ack_three⟩ := p2 frame_derivative_formula _ (P.prime l).ne_zero (hmo.fin v frame_derivative_formula _ (P.prime l) (ha.val_lt_one_of_val_lt_one (P.lt l)))
  have hn := P.finite_place_val_positive l
  have hr := P.weight_nonneg_at_finite_place l
  have valuation_bound_submodule_2 : 0 < l (N₀.factorial : F) := FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 N₀.factorial_ne_zero)
  have hN1 : l (N₀.factorial : F) ≤ 1 := (ha.entry_le_one _).1 (by simpa using nonarchimedean_absval_nat_le_one frame_derivative_formula N₀.factorial)
  have hN := Real.log_nonpos valuation_bound_submodule_2.le hN1
  have r_nonneg : 0 ≤ R l * index_shift_fn l := mul_nonneg ((hR l).elim hχ.trans fun ⟨κ, _, h⟩ => le_trans (add_nonneg
    (mul_nonneg hχ (sub_nonneg.2 κ.kappa_alpha_le_one)) (mul_nonneg zero_le_three κ.kappa_z_nonneg)) h) hn.le
  have e1 : v (up (P.π l / P.p l)) = Real.exp (t * P.restricted_degree l) := by
    rw [e, minkowski_data.restricted_degree, Real.rpow_def_of_pos (by rw [map_div₀]; exact div_pos (P.to_nat_primrec l) (P.prime_pos l)), mul_comm]
  have all : sup_det_log_bound v b u 1 ≤ t * (P.restricted_degree l + index_shift_fn l) := by
    refine p1 _ (by positivity) fun a π => ?_
    have e2 : v (P.p l) = Real.exp (-(t * (P.restricted_degree l + index_shift_fn l))) := by
      have := e (P.p l)
      rw [Real.rpow_def_of_pos (P.prime_pos l), up, map_natCast (algebraMap F dual_algebraic_closure_Q)] at this
      rw [this, P.valuation_ratio_of_places]; congr 1; ring
    have := two_pow_le_ack_three a π
    rw [map_mul, e2, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one] at this
    exact this
  have all' := mul_le_mul_of_nonneg_left (p2.trans all) hχ
  have derivation_pair_in_closure := mul_nonneg ht.le (mul_nonneg hχ (neg_nonneg.2 hN))
  have total_scale := mul_nonneg ht.le r_nonneg
  by_cases c1 : R l < 2 * g - 2
  swap
  · have := not_lt.1 c1
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this hn.le) ht.le
    exact .inl (by nlinarith)
  by_cases c2 : l (N₀.factorial : F) = 1
  swap
  · have h1 := Real.log_le_log valuation_bound_submodule_2 (P.top l _ (hN1.lt_of_ne c2))
    rw [P.size, Real.log_exp] at h1
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hχ) ht.le
    exact .inl (by nlinarith)
  by_cases matrix_divisibility_implies_subspace_preservation : l ∈ S₀
  swap
  · have h1 := h_product_bound_7 l matrix_divisibility_implies_subspace_preservation v ha
    have h2 := deg_lex_monomial_order.unit F P s r b u η v l no_w_ne_one.points hmo ha h1
    have h3 : sup_det_log_bound v b u r ≤ t * P.restricted_degree l := p2.trans (p1 _ (by positivity) fun a π => by
      by_cases hπ : π.1 = π.2
      · simp [conditional_on_K_parameters, hπ, (Real.exp_pos _).le]
      · rw [conditional_on_K_parameters, map_div₀, h1.2 _ _ hπ, div_one, ← e1, sub_eq_add_neg]
        exact (frame_derivative_formula _ _).trans (max_le (h2 a _) (by rw [v.map_neg]; exact h2 a _)))
    have := mul_le_mul_of_nonneg_left h3 hχ
    exact .inl (by nlinarith)
  obtain ⟨h1, h2⟩ := h_analytic_at_7 l (Finset.mem_filter.2 ⟨matrix_divisibility_implies_subspace_preservation, c1, c2⟩)
  obtain ⟨h3, h_g3_fixed⟩ := h2 v ha ⟨0, by omega⟩
  rw [e1, Real.log_exp] at h3
  refine .inr ⟨ha.val_eq_one_of_val_eq_one c2, _, ν l, _, by positivity, h3, h_g3_fixed, ?_⟩
  have h4 : power_ring_hom v (up q) = t * index_shift_fn l := by
    rw [power_ring_hom, e, h1, P.size, Real.log_rpow (Real.exp_pos _), Real.log_exp, mul_neg, neg_neg]
    exact max_eq_right (by positivity)
  have h5 := mul_le_mul_of_nonneg_right (hν l c1).2 (mul_pos ht hn).le
  have reduction_coordinate_height_dichotomy := mul_nonneg (sub_nonneg.2 (ν l).kappa_alpha_le_one) (mul_pos ht hn).le
  have h7 := mul_le_mul_of_nonneg_left p2 hχ
  have z_sub_x_ne_zero : max (t * P.restricted_degree l) (sup_det_log_bound v b u 1 - (ν l).α * (t * index_shift_fn l)) ≤ t * P.restricted_degree l + (1 - (ν l).α) * (t * index_shift_fn l) :=
    max_le (by linarith) (by linarith)
  have h_sub_ne_zero := mul_le_mul_of_nonneg_left z_sub_x_ne_zero hχ
  rw [has_int_sieve_bilinear_intersection_axioms_2.genus_slope_function] at h5
  rw [h4]
  linarith

end bounded_height_framework.algebraic_independence_bounding
