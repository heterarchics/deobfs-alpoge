module

public import Proofs.piecewise_integral_average
public import Proofs.harmonic_sum_bound

@[expose] public section

namespace spectral_character_approximation.bump_function_integral_bounds.approximation_variation_error

open MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

namespace essential_variation_estimates

theorem evariation_on_sub_le_add (g h : ℝ → ℝ) (s : Set ℝ) :
    eVariationOn (fun u => g u - h u) s ≤ eVariationOn g s + eVariationOn h s := by
  refine iSup_le fun p => ?_
  calc _ ≤ ∑ i ∈ Finset.range p.1, (edist (g (p.2.1 (i + 1))) (g (p.2.1 i)) +
        edist (h (p.2.1 (i + 1))) (h (p.2.1 i))) :=
        Finset.sum_le_sum fun i _ => by
          rw [edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg]
          exact ENNReal.ofReal_le_ofReal (dist_sub_sub_le _ _ _ _)
    _ = _ := Finset.sum_add_distrib
    _ ≤ _ := add_le_add (eVariationOn.sum_le p.2.2.1 p.2.2.2) (eVariationOn.sum_le p.2.2.1 p.2.2.2)

theorem evariation_on_lipschitz_bound {h : ℝ → ℝ} {a b K : ℝ} (hK : 0 ≤ K)
    (hl : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |h x - h y| ≤ K * |x - y|) :
    eVariationOn h (Set.Icc a b) ≤ ENNReal.ofReal (K * (b - a)) := by
  have hL : LipschitzOnWith (Real.toNNReal K) h (Set.Icc a b) :=
    LipschitzOnWith.of_dist_le' fun x hx y hy => by
      simpa only [Real.dist_eq] using hl x hx y hy
  have h1 := hL.comp_eVariationOn_le (g := id) (s := Set.Icc a b) (Set.mapsTo_id _)
  have h2 : eVariationOn id (Set.Icc a b) = ENNReal.ofReal (b - a) := by
    simpa only [Set.univ_inter] using eVariationOn_id (s := Set.univ) (Set.mem_univ a) (Set.mem_univ b)
  rw [h2, Function.comp_id] at h1
  refine h1.trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul hK]
  rfl

theorem evariation_on_eventually_constant {g : ℝ → ℝ} {a b k : ℝ} (hab : a ≤ b)
    (hg : ∀ x, a ≤ x → x < b → g x = k) :
    eVariationOn g (Set.Icc a b) ≤ ENNReal.ofReal |g b - k| := by
  rcases eq_or_lt_of_le hab with rfl | hab'
  · rw [Set.Icc_self, eVariationOn.subsingleton _ Set.subsingleton_singleton]
    exact bot_le
  have ga : g a = k := hg a le_rfl hab'
  have key : ∀ x ∈ Set.Icc a b, x < b → g x = k := fun x hx hxb => hg x hx.1 hxb
  rcases le_total k (g b) with h | h
  · have hm : MonotoneOn g (Set.Icc a b) := by
      intro x hx y hy hxy
      rcases eq_or_lt_of_le hy.2 with rfl | hyb
      · rcases eq_or_lt_of_le hx.2 with rfl | hxb
        · exact le_rfl
        · rw [key x hx hxb]
          exact h
      · rw [key x hx (lt_of_le_of_lt hxy hyb), key y hy hyb]
    have h1 := hm.eVariationOn_eq (s := Set.Icc a b) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
    rw [Set.inter_self] at h1
    rw [h1, ga]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  · have hm : MonotoneOn (fun x => -g x) (Set.Icc a b) := by
      intro x hx y hy hxy
      rcases eq_or_lt_of_le hy.2 with rfl | hyb
      · rcases eq_or_lt_of_le hx.2 with rfl | hxb
        · exact le_rfl
        · simp only [key x hx hxb]
          exact neg_le_neg h
      · simp only [key x hx (lt_of_le_of_lt hxy hyb), key y hy hyb, le_refl]
    have h1 := hm.eVariationOn_eq (s := Set.Icc a b) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
    rw [Set.inter_self] at h1
    have h2 := evariation_on_sub_le_add (fun _ => (0 : ℝ)) (fun x => -g x) (Set.Icc a b)
    simp only [zero_sub, neg_neg] at h2
    rw [eVariationOn.constant_on (f := fun _ : ℝ => (0 : ℝ)) (s := Set.Icc a b)
      (Set.subsingleton_of_forall_eq 0 (by rintro _ ⟨x, -, rfl⟩; rfl)),
      zero_add, h1, ga] at h2
    refine h2.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_sub_comm]
    exact le_of_eq_of_le (by ring) (le_abs_self _)

theorem evariation_on_partition_subadditivity (g : ℝ → ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) (n : ℕ) :
    eVariationOn g (Set.Icc 0 ((n : ℝ) * Δ)) ≤
      ∑ r ∈ Finset.range n, eVariationOn g (Set.Icc ((r : ℝ) * Δ) (((r : ℝ) + 1) * Δ)) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul, Set.Icc_self, eVariationOn.subsingleton _ Set.subsingleton_singleton]
    exact bot_le
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h := eVariationOn.Icc_add_Icc g (s := Set.univ) (a := 0) (b := (n : ℝ) * Δ)
      (c := ((n : ℝ) + 1) * Δ) (by positivity) (by nlinarith) (Set.mem_univ _)
    simp only [Set.univ_inter] at h
    push_cast
    rw [← h]
    exact add_le_add ih le_rfl

end essential_variation_estimates

open essential_variation_estimates in
theorem approximation_error_variation_bound {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 T Δ : ℝ} {R : ℕ}
    (hu0 : 1 ≤ u0) (h_ne_zero_right : 0 < Δ) (abs_disc_ge_one : Δ ≤ 1) (hRT : (R : ℝ) * Δ ≤ T)
    (hTR : T ≤ ((R : ℝ) + 2) * Δ) (τ : G) :
    eVariationOn (fun u => piecewise_integral_average γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u) (Set.Icc 0 T) ≤
      ENNReal.ofReal (20 * (1 + |γ|) * (1 + logarithmic_main_term u0 T)) := by
  have h_u0_pos : 0 < u0 := by linarith
  have l_pos : 0 ≤ 2 + |γ| := by positivity
  have r_nonneg : (0 : ℝ) ≤ R * Δ := by positivity
  have valuation_subring_integral : 0 ≤ T := le_trans r_nonneg hRT
  have omega1_relation : 0 ≤ logarithmic_main_term u0 T := by
    unfold logarithmic_main_term
    refine mul_nonneg h_u0_pos.le (Real.log_nonneg ?_)
    have : 0 ≤ T / u0 := div_nonneg valuation_subring_integral h_u0_pos.le
    linarith
  have hb1 : ∀ a : ℝ, 0 ≤ a → u0 / (u0 + a) ≤ 1 := fun a ha =>
    (div_le_one (by linarith)).2 (by linarith)
  have corollary_Q : ∀ a : ℝ, 0 ≤ a → 0 ≤ u0 / (u0 + a) := fun a ha => div_nonneg h_u0_pos.le (by linarith)
  have h_intro_43 : ∀ z : ℝ, (R : ℝ) * Δ ≤ z → piecewise_integral_average γ ψ u0 T Δ R τ z = 0 := by
    intro z hz
    refine house_bound_transfer.piecewise_zero_outside_range γ ψ u0 T Δ R τ fun r hr h => ?_
    have : (r : ℝ) + 1 ≤ R := by exact_mod_cast hr
    nlinarith [h.2]
  have hlip : ∀ a c : ℝ, 0 ≤ a → c ≤ T → ∀ x ∈ Set.Icc a c, ∀ y ∈ Set.Icc a c,
      |target γ ψ u0 T τ x - target γ ψ u0 T τ y| ≤ (2 + |γ|) * (u0 / (u0 + a)) * |x - y| :=
    fun a c ha hc x hx y hy =>
      house_bound_transfer.target_function_lipschitz_bound hψ hu0 ha hx.1 (hx.2.trans hc) hy.1 (hy.2.trans hc) τ
  have h_prod_bound : eVariationOn (fun u => piecewise_integral_average γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u)
      (Set.Icc ((R : ℝ) * Δ) T) ≤ ENNReal.ofReal ((2 + |γ|) * 2) := by
    refine (evariation_on_lipschitz_bound l_pos fun x hx y hy => ?_).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by nlinarith) l_pos))
    rw [h_intro_43 x hx.1, h_intro_43 y hy.1, show (0 : ℝ) - target γ ψ u0 T τ x - (0 - target γ ψ u0 T τ y) =
      -(target γ ψ u0 T τ x - target γ ψ u0 T τ y) by ring, abs_neg]
    refine (hlip _ _ r_nonneg le_rfl x hx y hy).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right l_pos (hb1 _ r_nonneg)) (abs_nonneg _)
  have h_delta_bound_9 : ∀ r : ℕ, ((r : ℝ) + 1) * Δ ≤ T →
      eVariationOn (target γ ψ u0 T τ) (Set.Icc ((r : ℝ) * Δ) (((r : ℝ) + 1) * Δ)) ≤
        ENNReal.ofReal ((2 + |γ|) * (Δ * (u0 / (u0 + r * Δ)))) := by
    intro r hr
    have h := evariation_on_lipschitz_bound
      (mul_nonneg l_pos (corollary_Q ((r : ℝ) * Δ) (by positivity)))
      (hlip ((r : ℝ) * Δ) (((r : ℝ) + 1) * Δ) (by positivity) hr)
    refine h.trans (le_of_eq ?_)
    congr 1
    ring
  have hcell : ∀ r : ℕ, r + 1 < R →
      eVariationOn (fun u => piecewise_integral_average γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u)
        (Set.Icc ((r : ℝ) * Δ) (((r : ℝ) + 1) * Δ)) ≤
        ENNReal.ofReal (3 * (2 + |γ|) * (Δ * (u0 / (u0 + r * Δ)))) := by
    intro r hr
    have norm_inv_two_real_le_one : (r : ℝ) + 1 + 1 ≤ R := by exact_mod_cast hr
    have hr1 : ((r : ℝ) + 1 + 1) * Δ ≤ T := le_trans (by nlinarith) hRT
    have hr0 : ((r : ℝ) + 1) * Δ ≤ T := le_trans (by nlinarith) hr1
    have hab : (r : ℝ) * Δ ≤ ((r : ℝ) + 1) * Δ := by nlinarith
    have main_result_assembled_ultrametric_germ_davenport : u0 / (u0 + ((r : ℝ) + 1) * Δ) ≤ u0 / (u0 + r * Δ) :=
      div_le_div_of_nonneg_left h_u0_pos.le (by positivity) (by nlinarith)
    have hS1 : eVariationOn (piecewise_integral_average γ ψ u0 T Δ R τ) (Set.Icc ((r : ℝ) * Δ) (((r : ℝ) + 1) * Δ)) ≤
        ENNReal.ofReal (2 * (2 + |γ|) * (Δ * (u0 / (u0 + r * Δ)))) := by
      refine (evariation_on_eventually_constant hab fun x hx1 hx2 =>
        house_bound_transfer.piecewise_avg_equals_integral_over_delta γ ψ u0 T h_ne_zero_right (by omega : r < R) τ hx1 hx2).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have map_r_eq_s := house_bound_transfer.piecewise_avg_equals_integral_over_delta γ ψ u0 T h_ne_zero_right hr τ (u := ((r : ℝ) + 1) * Δ)
        (by push_cast; exact le_rfl) (by push_cast; nlinarith)
      have h1 := house_bound_transfer.integral_avg_approximates_target (γ := γ) hψ hu0 h_ne_zero_right (r := r + 1) (by push_cast; exact hr1) τ
        (u := ((r : ℝ) + 1) * Δ) (by push_cast; exact le_rfl) (by push_cast; nlinarith)
      have h2 := house_bound_transfer.integral_avg_approximates_target (γ := γ) hψ hu0 h_ne_zero_right (r := r) hr0 τ (u := ((r : ℝ) + 1) * Δ)
        hab le_rfl
      push_cast at map_r_eq_s h1
      rw [map_r_eq_s]
      have h3 := abs_sub_le
        ((∫ v in ((r : ℝ) + 1) * Δ..((r : ℝ) + 1 + 1) * Δ, target γ ψ u0 T τ v) / Δ)
        (target γ ψ u0 T τ (((r : ℝ) + 1) * Δ))
        ((∫ v in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ v) / Δ)
      rw [abs_sub_comm (target γ ψ u0 T τ (((r : ℝ) + 1) * Δ))] at h3
      have h4 := mul_le_mul_of_nonneg_left main_result_assembled_ultrametric_germ_davenport (mul_nonneg l_pos h_ne_zero_right.le)
      nlinarith
    refine (evariation_on_sub_le_add _ _ _).trans ?_
    refine (add_le_add hS1 (h_delta_bound_9 r hr0)).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add (by have := corollary_Q (r * Δ) (by positivity); positivity)
      (by have := corollary_Q (r * Δ) (by positivity); positivity)]
    congr 1
    ring
  have hlast : ∀ n : ℕ, R = n + 1 →
      eVariationOn (fun u => piecewise_integral_average γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u)
        (Set.Icc ((n : ℝ) * Δ) (((n : ℝ) + 1) * Δ)) ≤ ENNReal.ofReal (2 + (2 + |γ|)) := by
    intro n hn
    have h_integrally_closed : (R : ℝ) = n + 1 := by rw [hn]; push_cast; ring
    have quadratic_form_real_part_nonnegativity : ((n : ℝ) + 1) * Δ ≤ T := by rw [← h_integrally_closed]; exact hRT
    have hab : (n : ℝ) * Δ ≤ ((n : ℝ) + 1) * Δ := by nlinarith
    have hS1 : eVariationOn (piecewise_integral_average γ ψ u0 T Δ R τ) (Set.Icc ((n : ℝ) * Δ) (((n : ℝ) + 1) * Δ)) ≤
        ENNReal.ofReal 2 := by
      refine (evariation_on_eventually_constant hab fun x hx1 hx2 =>
        house_bound_transfer.piecewise_avg_equals_integral_over_delta γ ψ u0 T h_ne_zero_right (by omega : n < R) τ hx1 hx2).trans
        (ENNReal.ofReal_le_ofReal ?_)
      rw [h_intro_43 _ (by rw [h_integrally_closed]), zero_sub, abs_neg]
      obtain ⟨hc0, norm_inv_two_complex_le_one⟩ := house_bound_transfer.integral_avg_bounded_by_two (γ := γ) hψ h_u0_pos T h_ne_zero_right n τ
      rw [abs_of_nonneg hc0]
      exact norm_inv_two_complex_le_one
    refine (evariation_on_sub_le_add _ _ _).trans ?_
    refine (add_le_add hS1 ((h_delta_bound_9 n quadratic_form_real_part_nonnegativity).trans (ENNReal.ofReal_le_ofReal ?_))).trans
      (le_of_eq (ENNReal.ofReal_add (by norm_num) l_pos).symm)
    have := hb1 (n * Δ) (by positivity)
    have := corollary_Q (n * Δ) (by positivity)
    have : Δ * (u0 / (u0 + n * Δ)) ≤ 1 := by nlinarith
    nlinarith
  have h_sum_eq_2 : ∑ r ∈ Finset.range R, Δ * (u0 / (u0 + r * Δ)) ≤ Δ + logarithmic_main_term u0 T :=
    harmonic_sum_bound h_u0_pos h_ne_zero_right valuation_subring_integral (by nlinarith)
  have first_map_eq : eVariationOn (fun u => piecewise_integral_average γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u)
      (Set.Icc 0 ((R : ℝ) * Δ)) ≤
        ENNReal.ofReal (3 * (2 + |γ|) * (Δ + logarithmic_main_term u0 T) + (2 + (2 + |γ|))) := by
    rcases Nat.eq_zero_or_eq_succ_pred R with hR | hR
    · rw [hR, Nat.cast_zero, zero_mul, Set.Icc_self,
        eVariationOn.subsingleton _ Set.subsingleton_singleton]
      exact bot_le
    set n := R.pred with h_degree_eq_4
    have h_integrally_closed : (R : ℝ) = n + 1 := by rw [hR]; push_cast; ring
    have hsplit := eVariationOn.Icc_add_Icc
      (fun u => piecewise_integral_average γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u) (s := Set.univ) (a := 0)
      (b := (n : ℝ) * Δ) (c := ((n : ℝ) + 1) * Δ) (by positivity) (by nlinarith) (Set.mem_univ _)
    simp only [Set.univ_inter] at hsplit
    rw [h_integrally_closed, ← hsplit]
    have h_unit_submodule_prod : eVariationOn (fun u => piecewise_integral_average γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u)
        (Set.Icc 0 ((n : ℝ) * Δ)) ≤
          ENNReal.ofReal (∑ r ∈ Finset.range n, 3 * (2 + |γ|) * (Δ * (u0 / (u0 + r * Δ)))) := by
      refine (evariation_on_partition_subadditivity _ h_ne_zero_right.le n).trans ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun r _ => by
        have := corollary_Q (r * Δ) (by positivity); positivity]
      exact Finset.sum_le_sum fun r hr => hcell r (by rw [Finset.mem_range] at hr; omega)
    have hsum' : ∑ r ∈ Finset.range n, 3 * (2 + |γ|) * (Δ * (u0 / (u0 + r * Δ))) ≤
        3 * (2 + |γ|) * (Δ + logarithmic_main_term u0 T) := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ h_sum_eq_2) (by positivity)
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega)) ?_
      intro r _ _
      have := corollary_Q (r * Δ) (by positivity)
      positivity
    refine (add_le_add (h_unit_submodule_prod.trans (ENNReal.ofReal_le_ofReal hsum')) (hlast n hR)).trans
      (le_of_eq (ENNReal.ofReal_add (by positivity) (by positivity)).symm)
  have hsplit := eVariationOn.Icc_add_Icc
    (fun u => piecewise_integral_average γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u) (s := Set.univ) (a := 0)
    (b := (R : ℝ) * Δ) (c := T) r_nonneg hRT (Set.mem_univ _)
  simp only [Set.univ_inter] at hsplit
  rw [← hsplit]
  refine (add_le_add first_map_eq h_prod_bound).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hg0 := abs_nonneg γ
  nlinarith [mul_nonneg hg0 omega1_relation]

end spectral_character_approximation.bump_function_integral_bounds.approximation_variation_error
