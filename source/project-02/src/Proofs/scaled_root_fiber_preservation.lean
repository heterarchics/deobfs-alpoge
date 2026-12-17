import Proofs.monic_poly_decomposition

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
open integral_covering_and_lifting

variable {k d : ℕ} {κ : ℂ}

theorem scale_roots_transform (κ : ℂ) (u : integral_data k d) : pad_with_N (u.loc_scale κ).2 = (pad_with_N u.2).scaleRoots (κ ^ k) := by
  ext n
  rw [coeff_scaleRoots, interp_poly_degree]
  simp only [pad_with_N, integral_data.loc_scale, coeff_add, finsetSum_coeff, coeff_C_mul_X_pow, coeff_X_pow, add_mul, Finset.sum_mul]
  refine congrArg₂ _ ?_ (Finset.sum_congr rfl fun i _ => ?_) <;> split_ifs with h
  · simp [h]
  · simp
  · rw [h, pow_mul, mul_comm]
  · simp

theorem transformed_poly_scale_roots (κ : ℂ) (u : integral_data k d) (T : ℂ) (hk : 0 < k) :
    (u.loc_scale κ).F (κ ^ k * T) = (u.F T).scaleRoots (κ ^ (k + 1)) := by
  ext n
  rw [coeff_scaleRoots, transformed_poly_degree hk]
  simp only [integral_data.F, integral_data.loc_scale, coeff_add, coeff_sub, finsetSum_coeff, coeff_C_mul_X_pow, coeff_X_pow, coeff_C,
    add_mul, sub_mul, Finset.sum_mul]
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) (Finset.sum_congr rfl fun p _ => ?_) <;> split_ifs with h
  · simp [h]
  · simp
  · rw [h, Nat.sub_zero]
    ring
  · simp
  · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le p.2.le
    obtain ⟨e', coroot_commutes_with_other_e⟩ := Nat.exists_eq_add_of_le p.1.2.2.le
    have hsub : k - p.1.2 = e' := by omega
    have exp_nilpotent_intertiner : (k + 1) * e' = e + k * p.1.1 := by nlinarith
    rw [h, hsub, Nat.sub_eq_of_eq_add' he, ← pow_mul, exp_nilpotent_intertiner]
    ring
  · simp

theorem scale_roots_separable_iff_root_continuity_and_factorization {p : ℂ[X]} {c : ℂ} (hc : c ≠ 0) : (p.scaleRoots c).Separable ↔ p.Separable := by
  rcases eq_or_ne p 0 with rfl | hp
  · rw [zero_scaleRoots]
  · rw [← nodup_roots_iff_of_splits hp (IsAlgClosed.splits p),
      ← nodup_roots_iff_of_splits (scaleRoots_ne_zero hp c) (IsAlgClosed.splits _), roots_scaleRoots p hc.isUnit,
      Multiset.nodup_map_iff_of_injective (mul_right_injective₀ hc)]

private theorem connected_components_card_preserved (hκ : κ ≠ 0) (hk : 0 < k) (u : integral_data k d) (β : ℂ) (r : ℝ) :
    Nat.card (ConnectedComponents ((u.loc_scale κ).def_X (ball (κ ^ k * β) (‖κ ^ k‖ * r) \ {κ ^ k * β}))) =
      Nat.card (ConnectedComponents (u.def_X (ball β r \ {β}))) := by
  have hk₁ := pow_ne_zero k hκ
  have hk₂ := pow_ne_zero (k + 1) hκ
  have e : u.def_X (ball β r \ {β}) ≃ₜ (u.loc_scale κ).def_X (ball (κ ^ k * β) (‖κ ^ k‖ * r) \ {κ ^ k * β}) := by
    refine ((Homeomorph.mulLeft₀ _ hk₁).prodCongr (Homeomorph.mulLeft₀ _ hk₂)).subtype fun z => ?_
    change _ ∧ _ ∧ _ ↔ (κ ^ k * z.1 ∈ _) ∧ ((u.loc_scale κ).F (κ ^ k * z.1)).Separable ∧
      ((u.loc_scale κ).F (κ ^ k * z.1)).IsRoot (κ ^ (k + 1) * z.2)
    rw [transformed_poly_scale_roots κ u _ hk, scale_roots_separable_iff_root_continuity_and_factorization hk₂, IsRoot.def, IsRoot.def, scaleRoots_eval_mul,
      mul_eq_zero_iff_left (pow_ne_zero _ hk₂)]
    simp only [Set.mem_sdiff, mem_ball, mem_singleton_iff, dist_eq_norm, ← mul_sub, norm_mul,
      mul_lt_mul_iff_right₀ (norm_pos_iff.2 hk₁), mul_right_inj' hk₁]
  refine (Nat.card_congr (e.isQuotientMap.isCoinducing.connectedComponentsHomeomorph fun y => ?_).toEquiv).symm
  exact e.isConnected_preimage.2 isConnected_singleton

theorem iff_preserved_discriminant_fiber_algebra_2 (hκ : κ ≠ 0) (hk : 0 < k) (u : integral_data k d) (β : ℂ) (n : ℕ) :
    (u.loc_scale κ).local_component_count (κ ^ k * β) n ↔ u.local_component_count β n := by
  have hc : 0 < ‖κ ^ k‖ := norm_pos_iff.2 (pow_ne_zero k hκ)
  refine ⟨fun h => (eventually_nhdsGT_zero_mul_left hc h).mono fun r hr => ?_,
    fun h => (eventually_nhdsGT_zero_mul_left (inv_pos.2 hc) h).mono fun r hr => ?_⟩
  · rw [← connected_components_card_preserved hκ hk, hr]
  · rw [← connected_components_card_preserved hκ hk, mul_inv_cancel_left₀ hc.ne'] at hr
    exact hr

theorem iff_preserved_discriminant_fiber_algebra_3 (hκ : κ ≠ 0) (hk : 0 < k) (u : integral_data k d) : (u.loc_scale κ).sub_equiv_mapped_inductive ↔ u.sub_equiv_mapped_inductive := by
  have hk' := pow_ne_zero k hκ
  refine (mul_left_surjective₀ hk').forall.trans (forall_congr' fun β => exists_congr fun n => ?_)
  rw [iff_preserved_discriminant_fiber_algebra_2 hκ hk, scale_roots_transform, rootMultiplicity_scaleRoots _ hk'.isUnit.isRegular.left]

end bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
