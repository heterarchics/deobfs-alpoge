import Proofs.valuation_reduction_bounds
import Proofs.valuation_order_reduction

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.modular_action_structure

open Module
open scoped NNReal Classical

theorem lift_spec_morphism : lift_from_setup_hypotheses := by
  intro G h_cond_3 h_span_ideal hF L Ω F _ _ _ _ _ _ t hB X b S M hM β y hy
  have hC := G.def_X
  have hV := hM.tocompatible_valuation_axioms
  obtain ⟨-, -, x1, C0prime_lower_bound⟩ := h_cond_3 L Ω F t hB X b S M hM β
  have c_in_o := M.alg_map_mem_valuation_ideal hC hV β (b.b_algebraMap_le_one (β.2.val y))
  suffices h : ∃ a ∈ M.computable_with_exp_bound β, M.red β.1 a = y - algebraMap L _ (β.2.val y) ∧ (β ∈ S.count_in_N → M.v (S.H_dominates_image β).1 a < 1) by
    obtain ⟨a, a1, a2, a3⟩ := h
    refine ⟨_, (M.ring hC β).add_mem a1 c_in_o, ?_, fun hβ => ?_⟩
    · rw [hV.cast_zmod_add _ _ _ a1.2.1 c_in_o.2.1, a2, hV.extend_valuation_algebra_map, sub_add_cancel]
    · rw [hV.cast_zmod_add _ _ _ a1.2.2 c_in_o.2.2, (hV.extend_valuation_zero _ _ a1.2.2).mpr (a3 hβ), hV.extend_valuation_algebra_map, zero_add]
  have h1 := β.2.val_reduction_step hC hy
  generalize y - algebraMap L _ (β.2.val y) = y' at h1
  rcases eq_or_ne y' 0 with rfl | residual_vector
  · exact ⟨0, (M.ring hC β).zero_mem, hV.red_zero_eq_zero _, fun _ => by simp⟩
  obtain ⟨f, hf, rfl⟩ := hV.reduced_surjective β.1 y'
  have f1 := (hV.red_ne_zero_iff_val_eq_one hf).mpr residual_vector
  obtain ⟨e, k, m, u, he, -, hm, hu, idempotent_commutes_with_a, -⟩ := hF L Ω F t hB X b S M hM β f fun h => by simp [h] at f1
  have cl := fun ξ hξ => (h_span_ideal L Ω F t hB X b S M hM β).1 ξ (hm ξ hξ)
  have poly_f := (hV.red_ne_zero_iff_val_eq_one x1.le).mp x1
  obtain ⟨p1, j, p2⟩ : M.v β.1 (m.prod fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) = 1 ∧
      ∃ j : ℤ, M.red β.1 (m.prod fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) = M.red β.1 (M.par β) ^ j :=
    Finset.prod_induction _ (fun g => M.v β.1 g = 1 ∧ ∃ j : ℤ, M.red β.1 g = M.red β.1 (M.par β) ^ j)
      (fun g g' ⟨h1, j, h2⟩ ⟨h3, j', h4⟩ => ⟨by rw [map_mul, h1, h3, one_mul], j + j', by
        rw [hV.cast_zmod_mul _ _ _ h1.le h3.le, h2, h4, zpow_add₀ poly_f]⟩) ⟨map_one _, 0, by rw [hV.red_one_eq_one, zpow_zero]⟩
      fun ξ hξ => ⟨by rw [map_zpow₀, (cl ξ hξ).1, one_zpow], m ξ, by rw [hV.valuation_pow_unit (cl ξ hξ).1, (cl ξ hξ).2.1]⟩
  generalize (m.prod fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) = p at *
  obtain ⟨u1, primrec_snd_unpair⟩ := hu.2 β (.inl rfl)
  have S_k : ∀ i : ℤ, M.v β.1 (M.par β ^ i) = 1 := fun i => by rw [map_zpow₀, x1, one_zpow]
  have be : b.1 e = 1 := by rwa [idempotent_commutes_with_a, hV.val_smul_valuation_order_reduction, map_mul, map_mul, S_k, p1, u1, mul_one, mul_one, mul_one] at f1
  have e1 : M.red β.1 f = M.red β.1 (e • (M.par β ^ (k + j) * u)) := by
    have h0 := (hV.ext β.1 e).trans be
    have h2 := hV.val_mul_le_one (S_k k).le p1.le
    rw [idempotent_commutes_with_a, Algebra.smul_def, Algebra.smul_def, hV.cast_zmod_mul _ _ _ h0.le (hV.val_mul_le_one h2 u1.le),
      hV.cast_zmod_mul _ _ _ h0.le (hV.val_mul_le_one (S_k _).le u1.le), hV.cast_zmod_mul _ _ _ h2 u1.le,
      hV.cast_zmod_mul _ _ _ (S_k _).le u1.le, hV.cast_zmod_mul _ _ _ (S_k k).le p1.le, p2, hV.valuation_pow_unit x1, hV.valuation_pow_unit x1,
      zpow_add₀ poly_f]
  obtain ⟨l, relative_measure_of_cell_submodule, -, hl⟩ := hV.reduction_scaling_existence (G.combined_axioms.mean L Ω t hB) be (hV.val_mul_le_one (S_k (k + j)).le u1.le)
  have h2 := h1.resolve_left residual_vector
  rw [e1, hl, β.2.valuation_algebra_map_smul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.trivial_on_base relative_measure_of_cell_submodule, hV.cast_zmod_mul _ _ _ (S_k _).le u1.le, hV.valuation_pow_unit x1,
    hC.valuation_log_index_multiplicative_height_valuation_decompositio _ _ _ _ _ (zpow_ne_zero _ poly_f) (β.2.principal_congruent_one_implies_nonzero hC primrec_snd_unpair), β.2.valuation_int_pow_scales hC.valuation_log_index_multiplicative_height_valuation_decompositio poly_f,
    (hM.par β).2.1, β.2.principal_congruent_one_implies_val_zero hC primrec_snd_unpair] at h2
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k + j by omega)
  rw [hn, zpow_natCast] at e1
  refine ⟨_, ?_, e1.symm, fun hβ => ?_⟩
  · rw [Algebra.smul_def]
    exact (M.ring hC β).mul_mem (M.alg_map_mem_valuation_ideal hC hV β be.le)
      ((M.ring hC β).mul_mem (M.valuation_ideal_pow_mem hC β (hM.par β).1 n) hu.one_relation_implies_mem)
  · rw [hV.val_smul_valuation_order_reduction, be, map_mul, hu.one_relation_implies_val_one, one_mul, mul_one, map_pow, pow_lt_one_iff (by omega)]
    exact (valuation_pos_iff_lt_one_reduced_basis_valuation ((map_ne_zero (M.v (S.H_dominates_image β).1)).mpr fun h => by simp [h] at x1)).mp (C0prime_lower_bound hβ).1

end bounded_height_framework.reduced_basis_valuation.modular_action_structure
