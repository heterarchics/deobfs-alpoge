import Proofs.valuation_chart_existence
import Proofs.valuation_order_reduction

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.valuation_chart_existence

open Module
open scoped NNReal Classical

theorem valuation_log_expansion {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {b : Valuation Ω ℝ≥0} (w : Valuation F ℝ≥0)
    (hw : ∀ e, w (algebraMap Ω F e) = b e) {e : Ω} (he : e ≠ 0) {x u : F} (hx : x ≠ 0) (hu : w u = 1) (k : ℤ)
    (m : Ω →₀ ℤ) (h : ∀ ξ ∈ m.support, x - algebraMap Ω F ξ ≠ 0) :
    neg_log (w (e • (x ^ k * m.prod (fun ξ j => (x - algebraMap Ω F ξ) ^ j) * u))) =
      neg_log (b e) + k * neg_log (w x) + ∑ ξ ∈ m.support, m ξ * neg_log (w (x - algebraMap Ω F ξ)) := by
  have nz : ∀ {f : F}, f ≠ 0 → w f ≠ 0 := fun h => (map_ne_zero w).mpr h
  have A : ∀ s ⊆ m.support, neg_log (w (∏ ξ ∈ s, (x - algebraMap Ω F ξ) ^ m ξ)) =
      ∑ ξ ∈ s, m ξ * neg_log (w (x - algebraMap Ω F ξ)) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp [valuation_one_eq_zero_reduced_basis_valuation]
    | insert ξ s hξ ih =>
      have hs' := (Finset.subset_insert ξ s).trans hs
      rw [Finset.prod_insert hξ, Finset.sum_insert hξ, map_mul,
        log_mul_nonneg (nz (zpow_ne_zero _ (h ξ (hs (Finset.mem_insert_self ξ s)))))
          (nz (Finset.prod_ne_zero_iff.mpr fun η hη => zpow_ne_zero _ (h η (hs' hη)))), ih hs', map_zpow₀, valuation_mul_pow]
  have p0 := nz (Finset.prod_ne_zero_iff.mpr fun η hη => zpow_ne_zero (m η) (h η hη))
  rw [Algebra.smul_def, map_mul, map_mul, map_mul, hu, mul_one, hw, Finsupp.prod,
    log_mul_nonneg ((map_ne_zero b).mpr he) (mul_ne_zero (nz (zpow_ne_zero _ hx)) p0), log_mul_nonneg (nz (zpow_ne_zero _ hx)) p0,
    A _ subset_rfl, map_zpow₀, valuation_mul_pow, add_assoc]

theorem nonneg_valuation_iff_le_one {a : ℝ≥0} (ha : a ≠ 0) : a ≤ 1 ↔ 0 ≤ neg_log a := by rw [← valuation_antitone_reduced_basis_valuation_3 one_ne_zero ha, valuation_one_eq_zero_reduced_basis_valuation]

theorem valuation_strict_bound_from_setup_and_skeleton : setup_skeleton_implies_valuation_strict_bound := by
  intro G K L Ω F _ _ _ _ _ _ t hB X b S M hM β hβ c μ hc hμ w hw hO hlt a reg h1 h2
  have hC := G.def_X
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have nz : ∀ (v : Valuation F ℝ≥0) {f : F}, f ≠ 0 → v f ≠ 0 := fun v _ h => (map_ne_zero v).mpr h
  obtain ⟨-, nat_cast_le_X_pow, h_nat_cast_le, -⟩ := K.coord L Ω F t hB X b S M hM β
  have cl := (K.clear L Ω F t hB X b S M hM β).1
  have x0 : M.par β ≠ 0 := fun h => by simp [h] at h_nat_cast_le
  have tuple_x := (zero_le.trans_lt (hc.2 hβ)).ne'
  have c0 : c ≠ 0 := (map_ne_zero _).mp tuple_x
  rw [nonneg_valuation_iff_le_one (nz _ ha)] at h1 h2 ⊢
  obtain ⟨e, k, m, u, he, -, hm, hu, idempotent_commutes_with_a, ho⟩ := K.factor L Ω F t hB X b S M hM β a ha
  have d0 : ∀ ξ ∈ m.support, M.par β - algebraMap Ω F ξ ≠ 0 := fun ξ hξ h => by simpa [h] using (cl ξ (hm ξ hξ)).1
  have h_val_quotient_eq := hμ.1.val_quotient_sub_eq_max c0 0
  rw [map_zero, sub_zero, map_zero, max_eq_left zero_le] at h_val_quotient_eq
  rw [idempotent_commutes_with_a, valuation_log_expansion _ hμ.1.val_eq_b_on_algebra_map he x0 (hu.one_val_eq_one hC μ hμ.2) k m d0, h_val_quotient_eq] at h1
  rw [idempotent_commutes_with_a, valuation_log_expansion _ (hM.ext β.1) he x0 (hu.2 β (.inl rfl)).1 k m d0, h_nat_cast_le, valuation_one_eq_zero_reduced_basis_valuation,
    Finset.sum_eq_zero fun ξ hξ => by rw [(cl ξ (hm ξ hξ)).1, valuation_one_eq_zero_reduced_basis_valuation, mul_zero]] at h2
  rw [idempotent_commutes_with_a, valuation_log_expansion _ hw he x0 (hu.one_val_eq_one hC w hO) k m d0]
  have poly_f := (valuation_pos_iff_lt_one_reduced_basis_valuation tuple_x).mpr hc.1
  have p0 := (nonneg_valuation_iff_le_one (nz w x0)).mp (hO _ (hM.par β).1)
  have p1 := (valuation_antitone_reduced_basis_valuation_3 (nz w x0) tuple_x).mpr hlt.le
  have key : neg_log (w (M.par β)) * ∑ ξ ∈ m.support, m ξ * neg_log (μ (M.par β - algebraMap Ω F ξ)) ≤
      neg_log (b.1 c) * ∑ ξ ∈ m.support, m ξ * neg_log (w (M.par β - algebraMap Ω F ξ)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun ξ hξ => ?_
    rw [hμ.1.val_quotient_sub_eq_max c0]
    rcases le_or_gt (b.1 ξ) (b.1 c) with h | h
    · rw [max_eq_left h, w.map_sub_eq_of_lt_left ((hw ξ).trans_lt (h.trans_lt hlt))]
      exact le_of_eq (by ring)
    · obtain ⟨y, ⟨hy, rfl⟩, -⟩ := nat_cast_le_X_pow ξ (hm ξ hξ)
      have m0 : (0 : ℝ) ≤ m (y.val (M.par β)) := by exact_mod_cast ho y hy ▸ (reg y hy h).resolve_left ha
      have h_fin_map := (zero_le.trans_lt h).ne'
      have q0 := (valuation_pos_iff_lt_one_reduced_basis_valuation h_fin_map).mpr (hm _ hξ).1
      have q_bracket_bound := (valuation_antitone_reduced_basis_valuation_3 h_fin_map tuple_x).mpr h.le
      rw [max_eq_right h.le, mul_left_comm, mul_left_comm (neg_log (b.1 c))]
      refine mul_le_mul_of_nonneg_left ?_ m0
      rcases le_max_iff.mp (w.map_sub (M.par β) (algebraMap Ω F (y.val (M.par β)))) with h3 | h3
      · have := (valuation_antitone_reduced_basis_valuation_3 (nz w x0) (nz w (d0 _ hξ))).mpr h3
        nlinarith
      · have := (valuation_antitone_reduced_basis_valuation_3 h_fin_map (nz w (d0 _ hξ))).mpr (hw _ ▸ h3)
        nlinarith
  refine nonneg_of_mul_nonneg_right (a := neg_log (b.1 c)) ?_ poly_f
  nlinarith [mul_nonneg p0 h1, mul_nonneg (sub_nonneg.mpr p1) h2]

end bounded_height_framework.reduced_basis_valuation.valuation_chart_existence
