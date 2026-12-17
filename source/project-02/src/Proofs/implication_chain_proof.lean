import Proofs.valuation_chart_existence
import Proofs.valuation_order_reduction

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.valuation_chart_existence

open Module
open scoped NNReal Classical

theorem implication_chain : setup_skeleton_adjoin_separation_implies_chart_existence := by
  intro G K hL hI L Ω F _ _ _ _ _ _ t hB X b S M hM β hβ c hc
  have hC := G.def_X
  have hR := G.combined_axioms.mean L Ω t hB
  have cp := zero_le.trans_lt (hc.2 hβ)
  have c0 : c ≠ 0 := (map_ne_zero _).mp cp.ne'
  have cF : algebraMap Ω F c ≠ 0 := (map_ne_zero _).mpr c0
  obtain ⟨m, hm, -⟩ := K.middle L Ω F t hB X b S M hM β c c0 hc
  obtain ⟨R, V, hW, hz⟩ := (G.val_ev_dominated_by_const L Ω F t hB b m _ hm.1).2.2.2
  obtain ⟨i⟩ := R.pos
  obtain ⟨rfl, derivation_pair_in_closure⟩ := hz i
  have total_scale := (hW.frame i).2
  rw [derivation_pair_in_closure] at total_scale
  let E := IntermediateField.adjoin L {(R.X i).x}
  let A : Submonoid F :=
    { carrier := {a | ∃ e : Ω, V.v i (e • a) = 1 ∧ V.red i (e • a) ∈ E}
      one_mem' := ⟨1, by simp, by rw [one_smul, hW.red_one_eq_one]; exact one_mem E⟩
      mul_mem' := fun ⟨e, h1, h2⟩ ⟨e', h3, h4⟩ => ⟨e * e', by rw [← smul_mul_smul_comm, map_mul, h1, h3, one_mul], by
        rw [← smul_mul_smul_comm, hW.cast_zmod_mul _ _ _ h1.le h3.le]
        exact mul_mem h2 h4⟩ }
  have zp : ∀ a ∈ A, ∀ j : ℤ, a ^ j ∈ A := by
    rintro a ⟨e, h1, h2⟩ j
    have e1 : e ^ j • a ^ j = (e • a) ^ j := by rw [Algebra.smul_def, Algebra.smul_def, mul_zpow, map_zpow₀]
    exact ⟨e ^ j, by rw [e1, map_zpow₀, h1, one_zpow], by rw [e1, hW.valuation_pow_unit h1]; exact zpow_mem h2 j⟩
  have of_target : ∀ (e : Ω) a, V.v i (e • a - 1) < 1 → a ∈ A := fun e a h =>
    have h1 := valuation_one_near_one.valuation_one_near_one_implies_val_one _ h
    ⟨e, h1, by rw [(hW.cast_zmod_eq_iff_dvd h1.le (map_one _).le).mpr h, hW.red_one_eq_one]; exact one_mem E⟩
  have lin : ∀ ξ, M.par β - algebraMap Ω F ξ ∈ A := fun ξ => by
    rcases le_or_gt (b.1 (ξ / c)) 1 with h | h
    · obtain ⟨l, hl⟩ := hR.residue b _ h
      have e1 : c⁻¹ • (M.par β - algebraMap Ω F ξ) = M.par β / algebraMap Ω F c - algebraMap Ω F (ξ / c) := by
        rw [Algebra.smul_def, map_inv₀, map_div₀]
        field_simp
      refine ⟨c⁻¹, by rw [e1, (hm.1 _).2, max_eq_left h], ?_⟩
      rw [e1, hW.red_sub hm.1.unit_determinant.le ((hW.ext i _).le.trans h), total_scale, hW.red_algebraMap_omega (b.b_algebraMap_le_one l) hl]
      exact sub_mem (IntermediateField.mem_adjoin_simple_self L _) (E.algebraMap_mem l)
    · have h_k_witness : algebraMap Ω F ξ ≠ 0 := (map_ne_zero _).mpr fun e => by simp [e] at h
      refine of_target (-ξ⁻¹) _ ?_
      rw [show (-ξ⁻¹) • (M.par β - algebraMap Ω F ξ) - 1 = (-(ξ / c)⁻¹) •     (M.par β / algebraMap Ω F c) by
        simp only [Algebra.smul_def, map_neg, map_inv₀, map_div₀]
        field_simp
        ring, hW.val_smul_valuation_order_reduction, hm.1.unit_determinant, mul_one, Valuation.map_neg, map_inv₀]
      exact inv_lt_one_of_one_lt₀ h
  obtain ⟨pt, existence_special_eigenvector⟩ := hL L (R.K i) (R.X i).x (eq_top_iff.mpr fun y _ => by
    obtain ⟨f, hf, rfl⟩ := hW.reduced_surjective i y
    rcases hf.eq_or_lt with h | h
    swap
    · exact (hW.extend_valuation_zero i f hf).mpr h ▸ zero_mem _
    obtain ⟨e, k, n, u, he, -, -, hu, idempotent_commutes_with_a, -⟩ := K.factor L Ω F t hB X b S M hM β f fun e => by simp [e] at h
    have u1 := (hI L Ω F t hB X b S M hM β c _ c0 hc hm).1 u hu.one_relation_implies_mem
    rw [β.2.val_one_eq hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx (c := 1) (by simpa using (hu.2 β (.inl rfl)).2),
      map_one, map_one] at u1
    obtain ⟨d, h1, h2⟩ : f ∈ A := by
      rw [idempotent_commutes_with_a, Algebra.smul_def]
      exact A.mul_mem (of_target e⁻¹ _ (by simp [Algebra.smul_def, he])) (A.mul_mem (A.mul_mem
        (zp _ (by simpa using lin 0) k) (A.prod_mem fun ξ _ => zp _ (lin ξ) _)) (of_target 1 u (by rwa [one_smul])))
    obtain ⟨l, relative_measure_of_cell_submodule, -, hl⟩ := hW.reduction_scaling_existence hR (e := d) (by rwa [hW.val_smul_valuation_order_reduction, h, mul_one] at h1) hf
    simpa [hl, relative_measure_of_cell_submodule] using mul_mem (E.algebraMap_mem l⁻¹) h2)
  choose! r hr using hR.residue b
  refine ⟨⟨R.K i, R.X i, pt, existence_special_eigenvector, V.v i, V.red i, V.z i, fun x => if b.1 c < b.1 (x.val (M.par β)) then none
    else some (r (x.val (M.par β) / c))⟩, hc, hm, ⟨fun _ => hW.ext i, fun _ _ _ => rfl, fun _ => hW.cast_zmod_add i,
      fun _ => hW.cast_zmod_mul i, fun _ => hW.extend_valuation_algebra_map i, fun _ => hW.extend_valuation_zero i, fun _ => hW.reduced_surjective i,
      fun _ => hW.frame i⟩, derivation_pair_in_closure, fun x _ => by simp, fun x _ l => ?_⟩
  dsimp only
  split_ifs with h
  · refine iff_of_false id fun h1 => ?_
    have := b.1.map_add_le h1.le (b.b_algebraMap_le_one l)
    rw [sub_add_cancel, map_div₀, div_le_one₀ cp] at this
    exact this.not_gt h
  · have h1 := hr (x.val (M.par β) / c) (by rw [map_div₀, div_le_one₀ cp]; exact not_lt.mp h)
    refine ⟨fun e => Option.some.inj e ▸ h1, fun h2 => congrArg some (not_not.mp fun e => ?_)⟩
    have := b.1.map_sub_lt h2 h1
    rw [sub_sub_sub_cancel_left, ← map_sub, b.b_algebraMap_ne_zero (sub_ne_zero.mpr e)] at this
    exact lt_irrefl _ this

end bounded_height_framework.reduced_basis_valuation.valuation_chart_existence
