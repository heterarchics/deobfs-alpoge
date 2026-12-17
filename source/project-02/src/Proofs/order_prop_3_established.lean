import Proofs.valuation_size_bounds
import Proofs.continuous_reciprocal_bound

noncomputable section

namespace bounded_height_framework.definable_field_height_frame.valuation_implication_chain

open reduced_basis_valuation IntermediateField Module Set
open scoped NNReal Classical

theorem order_prop_3_established : order_prop_3_order_weight_and_properties_3 := by
  intro G _ C valuation_subring_integrality_condition_def r l X w P hP N hN c hc he
  have co := w.toconvex_cone_data
  let S : Set ℝ := {x | ∃ A ∈ C, ∃ k : ℕ, 0 < k ∧ k • (P - N) - A ∈ valuation_subring_integrality_condition_def ∧ x = l A A / k ^ (r + 1)}
  have hb : BddAbove S := ⟨l P P, by
    rintro _ ⟨A, hA, k, hk, h, rfl⟩
    have h1 : k • P - A ∈ valuation_subring_integrality_condition_def := by convert co.add_closed _ h _ (co.convex_set_nat_smul_mem_all (co.sub hN) k) using 1; module
    have h2 := w.mono A hA _ (co.convex_set_nat_smul_mem hP hk) A hA _ (co.convex_set_nat_smul_mem hP hk) h1 h1
    rwa [w.hom P hP P hP k k hk hk, ← pow_succ, ← div_le_iff₀' (by positivity)] at h2⟩
  have hX : l X X / c ^ (r + 1) ∈ S := ⟨X, w.mem, c, hc, he, rfl⟩
  have h0 : 0 < sSup S := (div_pos (w.pos X w.mem X w.mem) (by positivity)).trans_le (le_csSup hb hX)
  refine ⟨sSup S, h0, fun η hη => ?_, fun A hA B hB k hk h => ?_⟩
  · obtain ⟨_, ⟨A, hA, k, hk, h, rfl⟩, h1⟩ := exists_lt_of_lt_csSup ⟨_, hX⟩ (sub_lt_self (sSup S) hη)
    exact ⟨A, hA, k, hk, h, (le_div_iff₀ (by positivity)).1 h1.le⟩
  by_contra! frame_derivative_formula
  obtain ⟨θ, h1, h2⟩ := exists_between frame_derivative_formula
  obtain ⟨n₀, h3⟩ := bounded_antitone_limit.limit_of_bounded_antitone (f := fun x => sSup S * (k + c * x) ^ (r + 1)) (by fun_prop) (θ := θ) (by simpa)
  obtain ⟨n, hn, -, A', hA', h4, h5⟩ := w.atom_2 A hA B hB θ (le_trans (by positivity) h1.le) h2 n₀
  obtain ⟨reduction_coordinate_height_dichotomy, h7⟩ := h3 n hn
  have z_sub_x_ne_zero := le_csSup hb ⟨A', hA', n * k + c, by omega,
    by convert co.add_closed _ (co.add_closed _ (co.convex_set_nat_smul_mem_all h n) _ he) _ h4 using 1; module, rfl⟩
  have h_sub_ne_zero : (k + c * (n : ℝ)⁻¹) = (n * k + c) / n := by field_simp
  rw [h_sub_ne_zero, div_pow, ← mul_div_assoc, div_lt_iff₀ (pow_pos reduction_coordinate_height_dichotomy _)] at h7
  rw [div_le_iff₀ (by positivity)] at z_sub_x_ne_zero
  push_cast at z_sub_x_ne_zero
  linarith

end bounded_height_framework.definable_field_height_frame.valuation_implication_chain
