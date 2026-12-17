import Proofs.valuation_finitary_sum_properties

namespace bounded_height_framework.reduced_basis_valuation.counting_bound_axioms

open Module Polynomial IntermediateField
open scoped NNReal Classical

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem partial_fraction_decomposition_valuation_residue_field_approximation_3 (x : F) {a a' : Ω} (h : a' - a ≠ 0) (e : Ω) :
    x - algebraMap Ω F e =
      algebraMap Ω F (a' - a) * (affine_ratio_map x a a' - algebraMap Ω F ((e - a) / (a' - a))) := by
  have h' : algebraMap Ω F (a' - a) ≠ 0 := (_root_.map_ne_zero _).2 h
  rw [affine_ratio_map, map_div₀ (algebraMap Ω F) (e - a), mul_sub, mul_div_cancel₀ _ h', mul_div_cancel₀ _ h',
    map_sub]
  ring

theorem formula_valuation_residue_field_approximation (x : F) {a a' : Ω} (h : a' - a ≠ 0) (p : Ω × Ω → Ω) (π : Ω × Ω) :
    cross_ratio_term x p π = algebraMap Ω F ((π.2 - π.1) / (a' - a)) /
      (affine_ratio_map x a a' - algebraMap Ω F ((p π - a) / (a' - a))) := by
  rw [cross_ratio_term, partial_fraction_decomposition_valuation_residue_field_approximation_3 x h, map_div₀ (algebraMap Ω F) (π.2 - π.1), div_div]

theorem valuation_max_bound_valuation_residue_field_approximation {b : Valuation Ω ℝ≥0} {u v : Ω} (hu : b u = 1) (h : 1 ≤ b (u - v)) :
    b (u - v) = max 1 (b v) := by
  apply le_antisymm
  · have h1 := b.map_sub u v
    rwa [hu] at h1
  · refine max_le h ?_
    have h1 := b.map_sub u (u - v)
    rw [sub_sub_cancel, hu] at h1
    exact h1.trans (max_le h le_rfl)
theorem off_diagonal_sum_valuation_bound_hypotheses_inhabited : off_diagonal_sum_valuation_bound_hypotheses := by
  intro hPL h_g_in_i all_evals_vanish L Ω F _ _ _ _ _ b hb x B p w hp π₀ hπ₀ hz
  obtain ⟨hmem, -, kernel_nonzero⟩ := Finset.mem_offDiag.1 hπ₀
  have hδ : π₀.2 - π₀.1 ≠ 0 := sub_ne_zero.2 (Ne.symm kernel_nonzero)
  have b_diff_ne_zero : b (π₀.2 - π₀.1) ≠ 0 := (Valuation.ne_zero_iff b).2 hδ
  have hw : ∀ c, w (algebraMap Ω F c) = b c := fun c => (hz c).1
  have hwz : ∀ c, w (affine_ratio_map x π₀.1 π₀.2 - algebraMap Ω F c) = max 1 (b c) := fun c => (hz c).2
  have hwx : ∀ e, w (x - algebraMap Ω F e) =
      b (π₀.2 - π₀.1) * max 1 (b ((e - π₀.1) / (π₀.2 - π₀.1))) := by
    intro e
    rw [partial_fraction_decomposition_valuation_residue_field_approximation_3 x hδ e, map_mul, hw, hwz]
  have hle : ∀ π ∈ B.offDiag, w (cross_ratio_term x p π) ≤ 1 := by
    intro π hπ
    rw [cross_ratio_term, map_div₀, hw, hwx]
    refine div_le_one_of_le₀ ?_ (by positivity)
    calc b (π.2 - π.1) ≤ b (p π - π₀.1) := hp.off π hπ _ hmem
      _ = b (π₀.2 - π₀.1) * b ((p π - π₀.1) / (π₀.2 - π₀.1)) := by
        rw [map_div₀, mul_div_cancel₀ _ b_diff_ne_zero]
      _ ≤ _ := by gcongr; exact le_max_right _ _
  refine ⟨hle, ?_⟩
  rw [(h_g_in_i L Ω F b hb w _).1 hw]
  refine ⟨Valuation.map_sum_le w hle, fun l hl => ?_⟩
  obtain ⟨e, he⟩ : ∃ e : Ω × Ω → Ω, ∀ π, e π = (p π - π₀.1) / (π₀.2 - π₀.1) := ⟨_, fun _ => rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : Ω × Ω → Ω, ∀ π, c π = (π.2 - π.1) / (π₀.2 - π₀.1) := ⟨_, fun _ => rfl⟩
  set z := affine_ratio_map x π₀.1 π₀.2 with z_def
  set s := B.offDiag with h_sigma_over_sqrt_m
  have hnc : ∀ d : Ω, z ≠ algebraMap Ω F d := ((h_g_in_i L Ω F b hb w z).2 hz).2.2.1
  have h_bound_31 : ∀ π, z - algebraMap Ω F (e π) ≠ 0 := fun π => sub_ne_zero.2 (hnc _)
  have hpr : ∀ π, cross_ratio_term x p π = algebraMap Ω F (c π) / (z - algebraMap Ω F (e π)) := by
    intro π; rw [he, hc]; exact formula_valuation_residue_field_approximation x hδ p π
  obtain ⟨Q, hQ⟩ : ∃ Q : Polynomial Ω, Q = ∑ π ∈ s, C (c π) * ∏ π' ∈ s.erase π, (X - C (e π')) -
      C (algebraMap L Ω l) * ∏ π ∈ s, (X - C (e π)) := ⟨_, rfl⟩
  have h_aeval_zero_24 : aeval z Q = (∏ π ∈ s, (z - algebraMap Ω F (e π))) *
      (∑ π ∈ s, cross_ratio_term x p π - card_le_pow_self Ω l) := by
    simp only [hQ, map_sub, map_sum, map_mul, map_prod, aeval_C, aeval_X]
    rw [mul_sub, Finset.mul_sum, mul_comm (∏ π ∈ s, (z - algebraMap Ω F (e π)))]
    congr 1
    refine Finset.sum_congr rfl fun π hπ => ?_
    rw [hpr, ← Finset.mul_prod_erase s _ hπ]
    field_simp [h_bound_31 π]
  have h_witness_93 : w (∏ π ∈ s, (z - algebraMap Ω F (e π))) = ∏ π ∈ s, max 1 (b (e π)) := by
    rw [map_prod]; exact Finset.prod_congr rfl fun π _ => hwz _
  have hgn : gauss_valuation_poly b Q = (∏ π ∈ s, max 1 (b (e π))) * w (∑ π ∈ s, cross_ratio_term x p π - card_le_pow_self Ω l) := by
    rw [← ((all_evals_vanish L Ω F b hb w z hz).1 Q), h_aeval_zero_24, map_mul, h_witness_93]
  have heval : Q.eval (e π₀) = c π₀ * ∏ π' ∈ s.erase π₀, (e π₀ - e π') := by
    simp only [hQ, eval_sub, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_X]
    rw [Finset.prod_eq_zero (f := fun π => e π₀ - e π) hπ₀ (sub_self _), mul_zero, sub_zero,
      Finset.sum_eq_single π₀]
    · intro π _ hne'
      rw [Finset.prod_eq_zero (f := fun π => e π₀ - e π) (Finset.mem_erase.2 ⟨Ne.symm hne', hπ₀⟩)
        (sub_self _), mul_zero]
    · intro h; exact absurd hπ₀ h
  have h_shift_bound : b (e π₀) = 1 := by
    rw [he, map_div₀, hp.valuation_pair_lex_order π₀ hπ₀, div_self b_diff_ne_zero]
  have h_quarter_nonneg : b (c π₀) = 1 := by
    rw [hc, div_self hδ, map_one]
  have h_integrable_9 : ∀ π' ∈ s.erase π₀, b (e π₀ - e π') = max 1 (b (e π')) := by
    intro π' hπ'
    obtain ⟨hne', fin_cast_proof⟩ := Finset.mem_erase.1 hπ'
    refine valuation_max_bound_valuation_residue_field_approximation h_shift_bound ?_
    rw [he, he, ← sub_div, sub_sub_sub_cancel_right, map_div₀, one_le_div₀ (pos_iff_ne_zero.2 b_diff_ne_zero)]
    exact hp.tail_span π₀ hπ₀ π' fin_cast_proof (Ne.symm hne')
  have h_b_ne_zero_2 : b (Q.eval (e π₀)) = ∏ π ∈ s, max 1 (b (e π)) := by
    rw [heval, map_mul, h_quarter_nonneg, one_mul, map_prod, Finset.prod_congr rfl h_integrable_9,
      ← Finset.mul_prod_erase s (fun π => max 1 (b (e π))) hπ₀, h_shift_bound, max_self, one_mul]
  have hpos : 0 < ∏ π ∈ s, max 1 (b (e π)) :=
    Finset.prod_pos fun π _ => lt_max_of_lt_left one_pos
  have hK := (hPL L Ω b hb).eval Q (e π₀) h_shift_bound.le
  rw [h_b_ne_zero_2, hgn] at hK
  exact absurd (hK.trans_lt (mul_lt_of_lt_one_right hpos hl)) (lt_irrefl _)

end bounded_height_framework.reduced_basis_valuation.counting_bound_axioms
