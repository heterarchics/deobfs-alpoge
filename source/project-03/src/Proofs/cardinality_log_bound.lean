module
public import Proofs.product_entropy_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds
open Finset Real
open scoped Classical

private theorem monotone_lower_bound_via_spaced_set {m : ℤ → ℝ} (hm : Monotone m) {lo ρ : ℝ}
    (lo_le_m : ∀ l, lo ≤ m l) (hρ : 0 < ρ) (G : Finset ℤ) (hG : ∀ l ∈ G, m l ≤ ρ * m (l + 5))
    (homogeneous_submodule_as_span : ∀ x ∈ G, ∀ y ∈ G, x < y → x + 5 ≤ y) :
    ∀ b, (∀ x ∈ G, x + 5 ≤ b) → lo * (1 / ρ) ^ #G ≤ m b := by
  induction G using Finset.induction_on_max with
  | empty => intro b _; simpa using lo_le_m b
  | insert a s map_4 ih =>
    intro b hb
    have has_deriv_at_from_fderiv_nonvanishing_interpolation : a ∉ s := fun h => lt_irrefl a (map_4 a h)
    rw [Finset.card_insert_of_notMem has_deriv_at_from_fderiv_nonvanishing_interpolation, pow_succ, ← mul_assoc]
    have h1 : lo * (1 / ρ) ^ #s ≤ m a := by
      refine ih (fun l hl => hG l (Finset.mem_insert_of_mem hl))
        (fun x hx y hy => homogeneous_submodule_as_span x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)) a
        (fun x hx => homogeneous_submodule_as_span x (Finset.mem_insert_of_mem hx) a (Finset.mem_insert_self a s) (map_4 x hx))
    have h2 : m a ≤ ρ * m (a + 5) := hG a (Finset.mem_insert_self a s)
    have h3 : m (a + 5) ≤ m b := hm (hb a (Finset.mem_insert_self a s))
    have h4 : m a * (1 / ρ) ≤ m (a + 5) := by
      rw [mul_one_div, div_le_iff₀ hρ]; linarith
    calc lo * (1 / ρ) ^ #s * (1 / ρ) ≤ m a * (1 / ρ) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ m b := h4.trans h3

private theorem cardinality_log_bound_entropy_axioms_and_sumset_bounds {m : ℤ → ℝ} (hm : Monotone m) {lo hi ρ : ℝ} (hlo : 0 < lo)
    (lo_le_m : ∀ l, lo ≤ m l) (h_upper_bound : ∀ l, m l ≤ hi) (hρ : 0 < ρ) (F : Finset ℤ)
    (hF : ∀ l ∈ F, m l ≤ ρ * m (l + 5)) : (#F : ℝ) * Real.log (1 / ρ) ≤ 5 * Real.log (hi / lo) := by
  have hhi : 0 < hi := hlo.trans_le ((lo_le_m 0).trans (h_upper_bound 0))
  have intermediate_claim : ∀ r : ℤ, (#(F.filter fun l => l % 5 = r) : ℝ) * Real.log (1 / ρ) ≤ Real.log (hi / lo) := by
    intro r
    set G := F.filter fun l => l % 5 = r
    obtain ⟨M, hM⟩ := G.bddAbove
    have key := monotone_lower_bound_via_spaced_set hm lo_le_m hρ G
      (fun l hl => hF l (Finset.mem_filter.1 hl).1)
      (fun x hx y hy hxy => by
        have := (Finset.mem_filter.1 hx).2
        have := (Finset.mem_filter.1 hy).2
        omega)
      (M + 5) (fun x hx => by have := hM hx; omega)
    have hle : lo * (1 / ρ) ^ #G ≤ hi := key.trans (h_upper_bound _)
    have hpos : 0 < lo * (1 / ρ) ^ #G := by positivity
    have := Real.log_le_log hpos hle
    rw [Real.log_mul hlo.ne' (by positivity), Real.log_pow] at this
    rw [Real.log_div hhi.ne' hlo.ne']
    linarith
  have hcard : #F = ∑ r ∈ Finset.Ico (0 : ℤ) 5, #(F.filter fun l => l % 5 = r) :=
    Finset.card_eq_sum_card_fiberwise fun l _ => by
      simp only [Finset.coe_Ico, Set.mem_Ico]; omega
  rw [hcard, Nat.cast_sum, Finset.sum_mul]
  calc ∑ r ∈ Finset.Ico (0 : ℤ) 5, (#(F.filter fun l => l % 5 = r) : ℝ) * Real.log (1 / ρ)
      ≤ ∑ _r ∈ Finset.Ico (0 : ℤ) 5, Real.log (hi / lo) := Finset.sum_le_sum fun r _ => intermediate_claim r
    _ = 5 * Real.log (hi / lo) := by simp

private theorem clog_strictly_less_at_half {d d' : ℝ} (hd' : 0 < d') (h : d' ≤ d / 2) :
    Int.clog 2 d' < Int.clog 2 d := by
  have h2 : (1 : ℕ) < 2 := by norm_num
  have hd : d ≤ ((2 : ℕ) : ℝ) ^ Int.clog 2 d := Int.self_le_zpow_clog h2 d
  have : d' ≤ ((2 : ℕ) : ℝ) ^ (Int.clog 2 d - 1) := by
    rw [zpow_sub_one₀ (by norm_num)]
    push_cast at hd ⊢
    linarith
  have := (Int.le_zpow_iff_clog_le h2 hd').mp this
  omega

private theorem floor_capped_at_five_approximates {t : ℝ} (h0 : 0 ≤ t) (reduction_coordinate_height_dichotomy : t ≤ 6) :
    ((min ⌊t⌋₊ 5 : ℕ) : ℝ) ≤ t ∧ t ≤ ((min ⌊t⌋₊ 5 : ℕ) : ℝ) + 1 := by
  have hf : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le h0
  have hf' : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
  rcases le_total ⌊t⌋₊ 5 with h | h
  · rw [min_eq_left h]; exact ⟨hf, hf'.le⟩
  · rw [min_eq_right h]
    have : (5 : ℝ) ≤ ⌊t⌋₊ := by exact_mod_cast h
    push_cast
    constructor <;> linarith

private theorem same_capped_floor_implies_close {δ u v w₀ : ℝ} (hδ : 0 < δ) (h1 : 0 ≤ (u - w₀) * 6 / δ)
    (h2 : (u - w₀) * 6 / δ ≤ 6) (h3 : 0 ≤ (v - w₀) * 6 / δ) (h4 : (v - w₀) * 6 / δ ≤ 6)
    (he : min ⌊(u - w₀) * 6 / δ⌋₊ 5 = min ⌊(v - w₀) * 6 / δ⌋₊ 5) : (u - v) ^ 2 ≤ δ ^ 2 / 36 := by
  obtain ⟨a1, a2⟩ := floor_capped_at_five_approximates h1 h2
  obtain ⟨exponential_size_bound, product_le_exponential⟩ := floor_capped_at_five_approximates h3 h4
  rw [he] at a1 a2
  have ceiling_quotient_formula : (u - w₀) * 6 / δ - (v - w₀) * 6 / δ = (u - v) * 6 / δ := by ring
  have degree_formula_local_embedding_approximation : |(u - v) * 6 / δ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [abs_div, abs_mul, abs_of_pos hδ, abs_of_pos (by norm_num : (0 : ℝ) < 6), div_le_one hδ] at degree_formula_local_embedding_approximation
  have pair_four_eq_neg_2 : 0 ≤ |u - v| := abs_nonneg _
  rw [← sq_abs]
  nlinarith

private theorem cardinality_bound_via_clog_separation (S : Finset ℂ) (D : ℝ) (hD : 0 ≤ D)
    (hS : ∀ a ∈ S, (#((S.erase a).image fun b => Int.clog 2 ‖a - b‖) : ℝ) ≤ D) : (#S : ℝ) ≤ 36 ^ D := by
  induction hn : #S using Nat.strong_induction_on generalizing S D with
  | _ n ih =>
  subst hn
  rcases le_or_gt #S 1 with h1 | h1
  · calc (#S : ℝ) ≤ 1 := by exact_mod_cast h1
      _ ≤ 36 ^ D := Real.one_le_rpow (by norm_num) hD
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h1
  obtain ⟨scaled_rational_vector_pair, hpq, hmax⟩ :=
    Finset.exists_max_image (S ×ˢ S) (fun z => ‖z.1 - z.2‖) ⟨(x, y), mem_product.mpr ⟨hx, hy⟩⟩
  have hp : scaled_rational_vector_pair.1 ∈ S := (mem_product.mp hpq).1
  have hq : scaled_rational_vector_pair.2 ∈ S := (mem_product.mp hpq).2
  set δ := ‖scaled_rational_vector_pair.1 - scaled_rational_vector_pair.2‖ with hδ
  have hle : ∀ a ∈ S, ∀ b ∈ S, ‖a - b‖ ≤ δ := fun a ha b hb => hmax (a, b) (mem_product.mpr ⟨ha, hb⟩)
  have h_delta_2 : 0 < δ := lt_of_lt_of_le (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) (hle x hx y hy)
  have tail_span : ∀ a ∈ S, ∃ b ∈ S, b ≠ a ∧ δ / 2 ≤ ‖a - b‖ := by
    intro a ha
    have distance_triangle_ineq : δ ≤ ‖a - scaled_rational_vector_pair.1‖ + ‖a - scaled_rational_vector_pair.2‖ := by
      calc δ = ‖(a - scaled_rational_vector_pair.2) - (a - scaled_rational_vector_pair.1)‖ := by rw [hδ]; congr 1; ring
        _ ≤ ‖a - scaled_rational_vector_pair.2‖ + ‖a - scaled_rational_vector_pair.1‖ := norm_sub_le _ _
        _ = _ := add_comm _ _
    by_cases h : δ / 2 ≤ ‖a - scaled_rational_vector_pair.1‖
    · refine ⟨scaled_rational_vector_pair.1, hp, ?_, h⟩
      intro he
      rw [he, sub_self, norm_zero] at h
      linarith
    · refine ⟨scaled_rational_vector_pair.2, hq, ?_, by linarith⟩
      intro he
      rw [he, sub_self, norm_zero, add_zero] at distance_triangle_ineq
      linarith
  have hD1 : 0 ≤ D - 1 := by
    obtain ⟨b, hb, hba, -⟩ := tail_span x hx
    have h3 : 1 ≤ #((S.erase x).image fun b => Int.clog 2 ‖x - b‖) :=
      card_pos.mpr ⟨_, mem_image.mpr ⟨b, mem_erase.mpr ⟨hba, hb⟩, rfl⟩⟩
    have h4 := hS x hx
    have h5 : (1 : ℝ) ≤ (#((S.erase x).image fun b => Int.clog 2 ‖x - b‖) : ℝ) := by exact_mod_cast h3
    linarith
  obtain ⟨x₀, h_x_in_slice, hx₀⟩ := Finset.exists_min_image S (fun z => z.re) ⟨x, hx⟩
  obtain ⟨y₀, h_y_in_preimage, hy₀⟩ := Finset.exists_min_image S (fun z => z.im) ⟨x, hx⟩
  set cell : ℂ → ℕ × ℕ :=
    fun z => (min ⌊(z.re - x₀.re) * 6 / δ⌋₊ 5, min ⌊(z.im - y₀.im) * 6 / δ⌋₊ 5) with hcell
  have hasFDeriv_re_of_hasDerivAt : ∀ a ∈ S, 0 ≤ (a.re - x₀.re) * 6 / δ ∧ (a.re - x₀.re) * 6 / δ ≤ 6 := by
    intro a ha
    have h0 : 0 ≤ a.re - x₀.re := sub_nonneg.mpr (hx₀ a ha)
    have h1 : a.re - x₀.re ≤ δ := by
      have := Complex.abs_re_le_norm (a - x₀)
      rw [Complex.sub_re] at this
      linarith [le_abs_self (a.re - x₀.re), hle a ha x₀ h_x_in_slice]
    exact ⟨by positivity, by rw [div_le_iff₀ h_delta_2]; linarith⟩
  have hasFDeriv_im_of_hasDerivAt : ∀ a ∈ S, 0 ≤ (a.im - y₀.im) * 6 / δ ∧ (a.im - y₀.im) * 6 / δ ≤ 6 := by
    intro a ha
    have h0 : 0 ≤ a.im - y₀.im := sub_nonneg.mpr (hy₀ a ha)
    have h1 : a.im - y₀.im ≤ δ := by
      have := Complex.abs_im_le_norm (a - y₀)
      rw [Complex.sub_im] at this
      linarith [le_abs_self (a.im - y₀.im), hle a ha y₀ h_y_in_preimage]
    exact ⟨by positivity, by rw [div_le_iff₀ h_delta_2]; linarith⟩
  have h_c_prime : ∀ a ∈ S, ∀ b ∈ S, cell a = cell b → ‖a - b‖ ≤ δ / 4 := by
    intro a ha b hb he
    simp only [hcell, Prod.mk.injEq] at he
    have hr := same_capped_floor_implies_close h_delta_2 (hasFDeriv_re_of_hasDerivAt a ha).1 (hasFDeriv_re_of_hasDerivAt a ha).2 (hasFDeriv_re_of_hasDerivAt b hb).1 (hasFDeriv_re_of_hasDerivAt b hb).2 he.1
    have hi := same_capped_floor_implies_close h_delta_2 (hasFDeriv_im_of_hasDerivAt a ha).1 (hasFDeriv_im_of_hasDerivAt a ha).2 (hasFDeriv_im_of_hasDerivAt b hb).1 (hasFDeriv_im_of_hasDerivAt b hb).2 he.2
    have hn : ‖a - b‖ ^ 2 = (a.re - b.re) ^ 2 + (a.im - b.im) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring
    rw [← not_lt]
    intro hc
    nlinarith [norm_nonneg (a - b)]
  have reduce_polynomial_identity_to_S : ∀ c, ∀ a ∈ S.filter (fun z => cell z = c),
      (#(((S.filter (fun z => cell z = c)).erase a).image fun b => Int.clog 2 ‖a - b‖) : ℝ) ≤ D - 1 := by
    intro c a h_13
    have ha : a ∈ S := (mem_filter.mp h_13).1
    obtain ⟨b, hb, hba, h_integrable_4⟩ := tail_span a ha
    have h_monomial_exists : Int.clog 2 ‖a - b‖ ∈ (S.erase a).image fun b => Int.clog 2 ‖a - b‖ :=
      mem_image.mpr ⟨b, mem_erase.mpr ⟨hba, hb⟩, rfl⟩
    have hsub : (((S.filter (fun z => cell z = c)).erase a).image fun b => Int.clog 2 ‖a - b‖) ⊆
        ((S.erase a).image fun b => Int.clog 2 ‖a - b‖).erase (Int.clog 2 ‖a - b‖) := by
      intro k hk
      obtain ⟨a', ha', rfl⟩ := mem_image.mp hk
      obtain ⟨h_mem_erase, h_erase_mem⟩ := mem_erase.mp ha'
      obtain ⟨h_a_not_in_c, h_bound_55⟩ := mem_filter.mp h_erase_mem
      refine mem_erase.mpr ⟨?_, mem_image.mpr ⟨a', mem_erase.mpr ⟨h_mem_erase, h_a_not_in_c⟩, rfl⟩⟩
      have hpos : 0 < ‖a - a'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm h_mem_erase))
      have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ‖a - a'‖ ≤ δ / 4 := h_c_prime a ha a' h_a_not_in_c ((mem_filter.mp h_13).2.trans h_bound_55.symm)
      exact (clog_strictly_less_at_half hpos (by linarith)).ne
    have h1 := card_le_card hsub
    rw [card_erase_of_mem h_monomial_exists] at h1
    have h2 := hS a ha
    have h3 : 1 ≤ #((S.erase a).image fun b => Int.clog 2 ‖a - b‖) := card_pos.mpr ⟨_, h_monomial_exists⟩
    have h4 : (#(((S.filter (fun z => cell z = c)).erase a).image fun b => Int.clog 2 ‖a - b‖) : ℝ) ≤
        (#((S.erase a).image fun b => Int.clog 2 ‖a - b‖) : ℝ) - 1 := by
      rw [← Nat.cast_one, ← Nat.cast_sub h3]; exact_mod_cast h1
    linarith
  have h_cell_count_bound : ∀ c, (#(S.filter (fun z => cell z = c)) : ℝ) ≤ 36 ^ (D - 1) := by
    intro c
    have hlt : #(S.filter (fun z => cell z = c)) < #S := by
      apply card_lt_card
      rw [Finset.filter_ssubset]
      by_cases h : cell scaled_rational_vector_pair.1 = c
      · refine ⟨scaled_rational_vector_pair.2, hq, fun h' => ?_⟩
        have := h_c_prime scaled_rational_vector_pair.1 hp scaled_rational_vector_pair.2 hq (h.trans h'.symm)
        linarith
      · exact ⟨scaled_rational_vector_pair.1, hp, h⟩
    exact ih _ hlt _ (D - 1) hD1 (reduce_polynomial_identity_to_S c) rfl
  have hmaps : Set.MapsTo cell ↑S ↑(range 6 ×ˢ range 6) := by
    intro z _
    rw [mem_coe, mem_product, mem_range, mem_range]
    exact ⟨(min_le_right _ _).trans_lt (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  rw [card_eq_sum_card_fiberwise hmaps]
  push_cast
  calc ∑ c ∈ range 6 ×ˢ range 6, (#(S.filter (fun z => cell z = c)) : ℝ)
      ≤ ∑ _c ∈ range 6 ×ˢ range 6, (36 : ℝ) ^ (D - 1) := sum_le_sum fun c _ => h_cell_count_bound c
    _ = 36 ^ D := by
      rw [sum_const, card_product, card_range, nsmul_eq_mul, Real.rpow_sub_one (by norm_num : (36 : ℝ) ≠ 0)]
      push_cast
      ring

private theorem disjoint_balls_sum_bound {X : Finset ℂ} {ν : ℂ → ℝ} (hν : ∀ y ∈ X, 0 ≤ ν y) {x x' : ℂ} {r R : ℝ}
    (h₁ : 2 * r < ‖x - x'‖) (h₂ : ‖x - x'‖ + r ≤ R) :
    (∑ y ∈ X with ‖y - x‖ ≤ r, ν y) + (∑ y ∈ X with ‖y - x'‖ ≤ r, ν y) ≤ ∑ y ∈ X with ‖y - x‖ ≤ R, ν y := by
  rw [← Finset.sum_union]
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro y hy
      simp only [Finset.mem_union, Finset.mem_filter] at hy ⊢
      rcases hy with ⟨h_dist, hy⟩ | ⟨h_dist, hy⟩
      · exact ⟨h_dist, by linarith [norm_nonneg (x - x')]⟩
      · refine ⟨h_dist, ?_⟩
        calc ‖y - x‖ = ‖(y - x') + (x' - x)‖ := by congr 1; ring
          _ ≤ ‖y - x'‖ + ‖x' - x‖ := norm_add_le _ _
          _ ≤ R := by rw [norm_sub_rev x' x]; linarith
    · intro y hy _
      exact hν y (Finset.mem_filter.1 hy).1
  · rw [Finset.disjoint_left]
    intro y hy hy'
    simp only [Finset.mem_filter] at hy hy'
    have : ‖x - x'‖ ≤ ‖y - x'‖ + ‖y - x‖ := by
      calc ‖x - x'‖ = ‖(y - x') - (y - x)‖ := by congr 1; ring
        _ ≤ ‖y - x'‖ + ‖y - x‖ := norm_sub_le _ _
    linarith [hy.2, hy'.2]

private theorem pigeonhole_theta_split {θ As dominates_level_3 dominates_level dominates_level_2 term_index_type h_cartan_matrix schanuel_style_algebraicity h_theta_prop : ℝ} (hθ : 0 < θ) (h_theta_4 : θ < 1 / 4)
    (hAs : 0 ≤ As) (h_nonneg_bound : 0 ≤ dominates_level_3) (hBs : 0 ≤ term_index_type) (h_rat_expansion : 0 ≤ h_cartan_matrix) (hA : As + dominates_level_3 ≤ dominates_level) (hA' : As + dominates_level_3 ≤ dominates_level_2)
    (hB : term_index_type + h_cartan_matrix ≤ schanuel_style_algebraicity) (hB' : term_index_type + h_cartan_matrix ≤ h_theta_prop) (ha : (1 - θ) * dominates_level < As ∨ (1 - θ) * schanuel_style_algebraicity < term_index_type)
    (ha' : (1 - θ) * dominates_level_2 < dominates_level_3 ∨ (1 - θ) * h_theta_prop < h_cartan_matrix) : As < 2 * θ * dominates_level ∨ term_index_type < 2 * θ * schanuel_style_algebraicity := by
  have h_theta_le_bound : 0 < 1 - θ := by linarith
  rcases ha with ha | ha <;> rcases ha' with ha' | ha'
  · exfalso
    have e₁ : (1 - θ) * (As + dominates_level_3) ≤ (1 - θ) * dominates_level := mul_le_mul_of_nonneg_left hA h_theta_le_bound.le
    have e₂ : (1 - θ) * (As + dominates_level_3) ≤ (1 - θ) * dominates_level_2 := mul_le_mul_of_nonneg_left hA' h_theta_le_bound.le
    have e₃ : θ * (As + dominates_level_3) ≤ (As + dominates_level_3) / 4 := by nlinarith
    nlinarith
  · right
    have h_mul_eq_one_2 : 0 ≤ h_theta_prop := by linarith
    have e₁ : term_index_type < θ * h_theta_prop := by linarith
    have e₂ : θ * h_theta_prop ≤ h_theta_prop / 4 := by nlinarith
    have e₃ : h_theta_prop < 2 * schanuel_style_algebraicity := by linarith
    have e₄ : θ * h_theta_prop < θ * (2 * schanuel_style_algebraicity) := mul_lt_mul_of_pos_left e₃ hθ
    linarith
  · left
    have h_nonneg_25 : 0 ≤ dominates_level_2 := by linarith
    have e₁ : As < θ * dominates_level_2 := by linarith
    have e₂ : θ * dominates_level_2 ≤ dominates_level_2 / 4 := by nlinarith
    have e₃ : dominates_level_2 < 2 * dominates_level := by linarith
    have e₄ : θ * dominates_level_2 < θ * (2 * dominates_level) := mul_lt_mul_of_pos_left e₃ hθ
    linarith
  · exfalso
    have e₁ : (1 - θ) * (term_index_type + h_cartan_matrix) ≤ (1 - θ) * schanuel_style_algebraicity := mul_le_mul_of_nonneg_left hB h_theta_le_bound.le
    have e₂ : (1 - θ) * (term_index_type + h_cartan_matrix) ≤ (1 - θ) * h_theta_prop := mul_le_mul_of_nonneg_left hB' h_theta_le_bound.le
    have e₃ : θ * (term_index_type + h_cartan_matrix) ≤ (term_index_type + h_cartan_matrix) / 4 := by nlinarith
    nlinarith

private theorem dyadic_ball_mass_monotone_bounded {X : Finset ℂ} {ν : ℂ → ℝ} {lo : ℝ} (hlo : 0 < lo) (hν : ∀ y ∈ X, lo ≤ ν y)
    (hs : ∑ y ∈ X, ν y ≤ 1) {x : ℂ} (hx : x ∈ X) (k : ℤ) :
    Monotone (fun l : ℤ => ∑ y ∈ X with ‖y - x‖ ≤ (2 : ℝ) ^ (l + k), ν y) ∧
    (∀ l : ℤ, lo ≤ ∑ y ∈ X with ‖y - x‖ ≤ (2 : ℝ) ^ (l + k), ν y) ∧
    (∀ l : ℤ, ∑ y ∈ X with ‖y - x‖ ≤ (2 : ℝ) ^ (l + k), ν y ≤ 1) := by
  have h0 : ∀ y ∈ X, 0 ≤ ν y := fun y hy => hlo.le.trans (hν y hy)
  refine ⟨fun l l' hll => ?_, fun l => ?_, fun l => ?_⟩
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro y hy
      simp only [Finset.mem_filter] at hy ⊢
      exact ⟨hy.1, hy.2.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))⟩
    · intro y hy _
      exact h0 y (Finset.mem_filter.1 hy).1
  · calc lo ≤ ν x := hν x hx
      _ ≤ _ := Finset.single_le_sum (f := ν) (fun y hy => h0 y (Finset.mem_filter.1 hy).1)
          (Finset.mem_filter.2 ⟨hx, by simp only [sub_self, norm_zero]; positivity⟩)
  · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun y hy _ => h0 y hy)).trans hs

private theorem ncard_theta_log_bound {X : Finset ℂ} {ν : ℂ → ℝ} {θ lo : ℝ} (h_theta_4 : θ < 1)
    (hlo : 0 < lo) (hν : ∀ y ∈ X, lo ≤ ν y) (hs : ∑ y ∈ X, ν y ≤ 1) {x : ℂ} (hx : x ∈ X) :
    ((good_scale_set X ν θ x).ncard : ℝ) * θ ≤ 5 * Real.log (1 / lo) := by
  obtain ⟨hmono, lo_le_m, h_upper_bound⟩ := dyadic_ball_mass_monotone_bounded hlo hν hs hx 0
  have h_lo_le_one : lo ≤ 1 := (lo_le_m 0).trans (h_upper_bound 0)
  have nonvanishing_log_representation : 0 ≤ Real.log (1 / lo) := Real.log_nonneg (by rw [le_div_iff₀ hlo]; linarith)
  by_cases hfin : (good_scale_set X ν θ x).Finite
  · rw [Set.ncard_eq_toFinset_card _ hfin]
    have key := cardinality_log_bound_entropy_axioms_and_sumset_bounds hmono hlo lo_le_m h_upper_bound (ρ := 1 - θ) (by linarith)
      hfin.toFinset (fun l hl => by
        rw [Set.Finite.mem_toFinset] at hl
        simp only [good_scale_set, Set.mem_ofPred_eq] at hl
        simpa only [add_zero] using hl)
    have h_theta_log_bound : θ ≤ Real.log (1 / (1 - θ)) := by
      rw [one_div, Real.log_inv]
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 - θ by linarith)]
    calc (#hfin.toFinset : ℝ) * θ ≤ #hfin.toFinset * Real.log (1 / (1 - θ)) :=
          mul_le_mul_of_nonneg_left h_theta_log_bound (Nat.cast_nonneg _)
      _ ≤ 5 * Real.log (1 / lo) := key
  · rw [Set.Infinite.ncard hfin]
    simp only [Nat.cast_zero, zero_mul]
    positivity

theorem good_scale_cardinality_bound_holds : good_scale_cardinality_bound := by
  intro θ N X₁ X₂ ν₁ ν₂ hθ h_theta_4 hN hν₁ hν₂ hs₁ hs₂
  have valuation_bound_submodule_2 : (0 : ℝ) < N := by exact_mod_cast hN
  have h_inv_n_pos : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  have h_inv_sq_pos : (0 : ℝ) < 1 / (N : ℝ) ^ 2 := by positivity
  have last_component_5 : Real.log (1 / (1 / (N : ℝ))) = Real.log N := by rw [one_div_one_div]
  have h_clear_denom : Real.log (1 / (1 / (N : ℝ) ^ 2)) = 2 * Real.log N := by
    rw [one_div_one_div, Real.log_pow]; norm_num
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_⟩
  · have := ncard_theta_log_bound (θ := θ) (by linarith) h_inv_n_pos hν₁ hs₁ hx
    rw [last_component_5] at this
    rw [le_div_iff₀ hθ]
    linarith
  · have := ncard_theta_log_bound (θ := θ) (by linarith) h_inv_sq_pos hν₂ hs₂ hx
    rw [h_clear_denom] at this
    rw [le_div_iff₀ hθ]
    linarith
  intro σ c hc
  have hc0 : 0 < ‖c‖ := norm_pos_iff.2 hc
  have hj : ⌊Real.logb 2 ‖c‖⌋ = Int.log 2 ‖c‖ := by exact_mod_cast Real.floor_logb_natCast (b := 2) hc0.le
  set j := ⌊Real.logb 2 ‖c‖⌋ with h_j_def_2
  have hcj : (2 : ℝ) ^ j ≤ ‖c‖ := by
    rw [hj]; exact_mod_cast Int.zpow_log_le_self (b := 2) (by norm_num) hc0
  have norm_lt_bound : ‖c‖ < 2 * (2 : ℝ) ^ j := by
    have := Int.lt_zpow_succ_log_self (R := ℝ) (b := 2) (by norm_num) ‖c‖
    push_cast at this
    rw [zpow_add₀ two_ne_zero, zpow_one] at this
    rw [hj]
    linarith
  have hL : 0 < Real.log (1 / (2 * θ)) :=
    Real.log_pos (by rw [lt_div_iff₀ (by linarith)]; linarith)
  have hD : 0 ≤ 15 * Real.log N / Real.log (1 / (2 * θ)) :=
    div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hN))) hL.le
  apply cardinality_bound_via_clog_separation _ _ hD
  intro a ha
  obtain ⟨ha₁, ha₂, ht_result⟩ : σ - a ∈ X₁ ∧ a * c ∈ X₂ ∧
      j ∉ Set.image2 (· - ·) (good_scale_set X₂ ν₂ θ (a * c)) (good_scale_set X₁ ν₁ θ (σ - a)) := by
    simp only [Finset.mem_filter, Finset.mem_image] at ha
    obtain ⟨⟨y, hy, rfl⟩, h₂, h₃⟩ := ha
    exact ⟨by simpa using hy, h₂, h₃⟩
  obtain ⟨mono₁, lo₁, hi₁⟩ := dyadic_ball_mass_monotone_bounded h_inv_n_pos hν₁ hs₁ ha₁ (-2)
  obtain ⟨mono₂, lo₂, hi₂⟩ := dyadic_ball_mass_monotone_bounded h_inv_sq_pos hν₂ hs₂ ha₂ (j + -2)
  have h_n1_l_nonneg : ∀ y ∈ X₁, 0 ≤ ν₁ y := fun y hy => h_inv_n_pos.le.trans (hν₁ y hy)
  have h_nonneg_product_5 : ∀ y ∈ X₂, 0 ≤ ν₂ y := fun y hy => h_inv_sq_pos.le.trans (hν₂ y hy)
  set S := ((X₁.image (σ - ·)).filter fun a => a * c ∈ X₂ ∧
    j ∉ Set.image2 (· - ·) (good_scale_set X₂ ν₂ θ (a * c)) (good_scale_set X₁ ν₁ θ (σ - a))) with hS
  let m₁ : ℤ → ℝ := fun l => ∑ y ∈ X₁ with ‖y - (σ - a)‖ ≤ (2 : ℝ) ^ (l + -2), ν₁ y
  let m₂ : ℤ → ℝ := fun l => ∑ y ∈ X₂ with ‖y - a * c‖ ≤ (2 : ℝ) ^ (l + (j + -2)), ν₂ y
  set L := (S.erase a).image fun b => Int.clog 2 ‖a - b‖ with hessian_def
  have hsub : L ⊆ L.filter (fun k => m₁ k < 2 * θ * m₁ (k + 5)) ∪ L.filter (fun k => m₂ k < 2 * θ * m₂ (k + 5)) := by
    intro k hk
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hk
    obtain ⟨hba, h_lin_indep_4⟩ := Finset.mem_erase.1 hb
    obtain ⟨hb₁, hb₂, h_sigma_minus_b⟩ : σ - b ∈ X₁ ∧ b * c ∈ X₂ ∧
        j ∉ Set.image2 (· - ·) (good_scale_set X₂ ν₂ θ (b * c)) (good_scale_set X₁ ν₁ θ (σ - b)) := by
      simp only [hS, Finset.mem_filter, Finset.mem_image] at h_lin_indep_4
      obtain ⟨⟨y, hy, rfl⟩, h₂, h₃⟩ := h_lin_indep_4
      exact ⟨by simpa using hy, h₂, h₃⟩
    have hd : 0 < ‖a - b‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hba))
    set k := Int.clog 2 ‖a - b‖ with k_def
    set l := k + -2 with h_l_eq
    have hu : (0 : ℝ) < 2 ^ l := zpow_pos two_pos l
    have boolean_component_weight : (0 : ℝ) < 2 ^ j := zpow_pos two_pos j
    have bound_monotone_exponent : ‖a - b‖ ≤ 4 * (2 : ℝ) ^ l := by
      have := Int.self_le_zpow_clog (R := ℝ) (b := 2) (by norm_num) ‖a - b‖
      push_cast at this
      rw [← k_def, show k = l + 2 by omega, zpow_add₀ two_ne_zero] at this
      linarith
    have ideal_restriction_norm_bound : 2 * (2 : ℝ) ^ l < ‖a - b‖ := by
      have := Int.zpow_pred_clog_lt_self (R := ℝ) (b := 2) (by norm_num) hd
      push_cast at this
      rw [← k_def, show k - 1 = l + 1 by omega, zpow_add₀ two_ne_zero, zpow_one] at this
      linarith
    have p₅ : (2 : ℝ) ^ (l + 5) = 32 * 2 ^ l := by rw [zpow_add₀ two_ne_zero]; norm_num; ring
    have pj : (2 : ℝ) ^ (l + j) = 2 ^ l * 2 ^ j := zpow_add₀ two_ne_zero l j
    have h_pow_split : (2 : ℝ) ^ (l + j + 5) = 32 * (2 ^ l * 2 ^ j) := by
      rw [zpow_add₀ two_ne_zero, pj]; norm_num; ring
    have norm_sup : ‖(σ - a) - (σ - b)‖ = ‖a - b‖ := by
      rw [show (σ - a) - (σ - b) = b - a by ring, norm_sub_rev]
    have norm_diff_eq : ‖(σ - b) - (σ - a)‖ = ‖a - b‖ := by rw [show (σ - b) - (σ - a) = a - b by ring]
    have exponential_growth_bounds_4 : ‖a * c - b * c‖ = ‖a - b‖ * ‖c‖ := by rw [← sub_mul, norm_mul]
    have norm_sub_mul_eq : ‖b * c - a * c‖ = ‖a - b‖ * ‖c‖ := by rw [← sub_mul, norm_mul, norm_sub_rev]
    have r₁ : 2 * (2 : ℝ) ^ l < ‖a - b‖ := ideal_restriction_norm_bound
    have r₂ : ‖a - b‖ + (2 : ℝ) ^ l ≤ 2 ^ (l + 5) := by rw [p₅]; linarith
    have r₃ : 2 * (2 : ℝ) ^ (l + j) < ‖a - b‖ * ‖c‖ := by
      rw [pj]; nlinarith [mul_le_mul_of_nonneg_left hcj hd.le]
    have r₄ : ‖a - b‖ * ‖c‖ + (2 : ℝ) ^ (l + j) ≤ 2 ^ (l + j + 5) := by
      rw [pj, h_pow_split]
      have : ‖a - b‖ * ‖c‖ ≤ 4 * 2 ^ l * ‖c‖ := mul_le_mul_of_nonneg_right bound_monotone_exponent hc0.le
      nlinarith
    have hA := disjoint_balls_sum_bound h_n1_l_nonneg (x := σ - a) (x' := σ - b) (norm_sup ▸ r₁) (norm_sup ▸ r₂)
    have hA' := disjoint_balls_sum_bound h_n1_l_nonneg (x := σ - b) (x' := σ - a) (norm_diff_eq ▸ r₁) (norm_diff_eq ▸ r₂)
    have hB := disjoint_balls_sum_bound h_nonneg_product_5 (x := a * c) (x' := b * c) (exponential_growth_bounds_4 ▸ r₃) (exponential_growth_bounds_4 ▸ r₄)
    have hB' := disjoint_balls_sum_bound h_nonneg_product_5 (x := b * c) (x' := a * c) (norm_sub_mul_eq ▸ r₃) (norm_sub_mul_eq ▸ r₄)
    have h_sum_lt : (1 - θ) * (∑ y ∈ X₁ with ‖y - (σ - a)‖ ≤ (2 : ℝ) ^ (l + 5), ν₁ y) <
          ∑ y ∈ X₁ with ‖y - (σ - a)‖ ≤ (2 : ℝ) ^ l, ν₁ y ∨
        (1 - θ) * (∑ y ∈ X₂ with ‖y - a * c‖ ≤ (2 : ℝ) ^ (l + j + 5), ν₂ y) <
          ∑ y ∈ X₂ with ‖y - a * c‖ ≤ (2 : ℝ) ^ (l + j), ν₂ y := by
      by_contra hcon
      push Not at hcon
      exact ht_result ⟨l + j, hcon.2, l, hcon.1, by simp⟩
    have typeB : (1 - θ) * (∑ y ∈ X₁ with ‖y - (σ - b)‖ ≤ (2 : ℝ) ^ (l + 5), ν₁ y) <
          ∑ y ∈ X₁ with ‖y - (σ - b)‖ ≤ (2 : ℝ) ^ l, ν₁ y ∨
        (1 - θ) * (∑ y ∈ X₂ with ‖y - b * c‖ ≤ (2 : ℝ) ^ (l + j + 5), ν₂ y) <
          ∑ y ∈ X₂ with ‖y - b * c‖ ≤ (2 : ℝ) ^ (l + j), ν₂ y := by
      by_contra hcon
      push Not at hcon
      exact h_sigma_minus_b ⟨l + j, hcon.2, l, hcon.1, by simp⟩
    have nn : ∀ (X : Finset ℂ) (ν : ℂ → ℝ) (p : ℂ → Prop) [DecidablePred p], (∀ y ∈ X, 0 ≤ ν y) →
        0 ≤ ∑ y ∈ X with p y, ν y := fun X ν p _ h =>
      Finset.sum_nonneg fun y hy => h y (Finset.mem_filter.1 hy).1
    rcases pigeonhole_theta_split hθ h_theta_4 (nn _ _ _ h_n1_l_nonneg) (nn _ _ _ h_n1_l_nonneg) (nn _ _ _ h_nonneg_product_5) (nn _ _ _ h_nonneg_product_5)
      hA (by linarith) hB (by linarith) h_sum_lt typeB with h | h
    · refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hk, ?_⟩)
      simp only [m₁]
      rw [show k + 5 + -2 = l + 5 by omega]
      exact h
    · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hk, ?_⟩)
      simp only [m₂]
      rw [show k + 5 + (j + -2) = l + j + 5 by omega, show k + (j + -2) = l + j by omega]
      exact h
  have c₁ := cardinality_log_bound_entropy_axioms_and_sumset_bounds mono₁ h_inv_n_pos lo₁ hi₁ (ρ := 2 * θ) (by linarith)
    (L.filter (fun k => m₁ k < 2 * θ * m₁ (k + 5))) (fun k hk => (Finset.mem_filter.1 hk).2.le)
  have c₂ := cardinality_log_bound_entropy_axioms_and_sumset_bounds mono₂ h_inv_sq_pos lo₂ hi₂ (ρ := 2 * θ) (by linarith)
    (L.filter (fun k => m₂ k < 2 * θ * m₂ (k + 5))) (fun k hk => (Finset.mem_filter.1 hk).2.le)
  rw [last_component_5] at c₁
  rw [h_clear_denom] at c₂
  have hcard : (#L : ℝ) ≤ #(L.filter (fun k => m₁ k < 2 * θ * m₁ (k + 5))) +
      #(L.filter (fun k => m₂ k < 2 * θ * m₂ (k + 5))) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [le_div_iff₀ hL]
  nlinarith

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds
