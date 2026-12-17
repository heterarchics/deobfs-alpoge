module
public import Proofs.weierstrass_isogeny_lattice

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane Function.Periodic
open scoped MatrixGroups
theorem q_series_absolutely_convergent {n : ℕ} (hn : 0 < n) {β : ℕ → ℂ} {F : ℍ → ℂ}
    (h : ∀ τ : ℍ, HasSum (fun k => β k * qParam n τ ^ k) (F τ)) (τ : ℍ) :
    Summable fun k => ‖β k * qParam n τ ^ k‖ := by
  obtain ⟨τ', hc⟩ : ∃ τ' : ℍ, (τ' : ℂ) = (τ : ℂ) / 2 :=
    ⟨UpperHalfPlane.mk ((τ : ℂ) / 2) (by simpa using div_pos τ.im_pos two_pos), rfl⟩
  set w := qParam n (τ' : ℂ) with h_w_def_2
  have hw : qParam n (τ : ℂ) = w ^ 2 := by
    rw [h_w_def_2, qParam, qParam, hc, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hw1 : ‖w‖ < 1 := norm_qParam_lt_one (Nat.cast_pos.mpr hn) τ'.2
  have ht : Filter.Tendsto (fun k => ‖β k * w ^ k‖) Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp (h τ').summable.tendsto_atTop_zero
  refine Summable.of_norm_bounded_eventually_nat
    (summable_geometric_of_lt_one (norm_nonneg w) hw1) ?_
  filter_upwards [ht.eventually (gt_mem_nhds one_pos)] with k hk
  have hsplit : β k * (w ^ 2) ^ k = (β k * w ^ k) * w ^ k := by ring
  rw [norm_norm, hw, hsplit, norm_mul, norm_pow]
  exact mul_le_of_le_one_left (by positivity) hk.le

theorem product_of_q_series {n : ℕ} (hn : 0 < n) {β γ : ℕ → ℂ} {F G : ℍ → ℂ}
    (hF : ∀ τ : ℍ, HasSum (fun k => β k * qParam n τ ^ k) (F τ))
    (hG : ∀ τ : ℍ, HasSum (fun k => γ k * qParam n τ ^ k) (G τ)) (τ : ℍ) :
    HasSum (fun k => (∑ nat_log_eval ∈ Finset.HasAntidiagonal.antidiagonal k, β nat_log_eval.1 * γ nat_log_eval.2) *
      qParam n τ ^ k)
      (F τ * G τ) := by
  have hf := q_series_absolutely_convergent hn hF τ
  have hg := q_series_absolutely_convergent hn hG τ
  have log_height_bound_2 : (fun k => ∑ nat_log_eval ∈ Finset.HasAntidiagonal.antidiagonal k,
      β nat_log_eval.1 * qParam n τ ^ nat_log_eval.1 * (γ nat_log_eval.2 * qParam n τ ^ nat_log_eval.2)) = fun k =>
      (∑ nat_log_eval ∈ Finset.HasAntidiagonal.antidiagonal k, β nat_log_eval.1 * γ nat_log_eval.2) * qParam n τ ^ k := by
    funext k
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun nat_log_eval hij => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    rw [← hij, pow_add]
    ring
  have hs := (summable_norm_sum_mul_antidiagonal_of_summable_norm hf hg).of_norm
  have he := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg
  rw [(hF τ).tsum_eq, (hG τ).tsum_eq] at he
  rw [log_height_bound_2] at hs he
  rw [he]
  exact hs.hasSum

end valuation_height_bounds_4
