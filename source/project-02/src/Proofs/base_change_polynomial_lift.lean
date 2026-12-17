import Proofs.base_change_admissible

noncomputable section

open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.divisor_data

private theorem map_preserves_order_and_leading_coeff_valuation_base_change {K M : Type} [Field K] [Field M] (φ : K →+* M) (x : K⸨X⸩) :
    (x.map φ).order = x.order ∧ (x.map φ).leadingCoeff = φ x.leadingCoeff := by
  by_cases hx : x = 0
  · subst hx
    have h0 : (0 : K⸨X⸩).map φ = 0 := by ext; simp
    simp [h0]
  have hc : ∀ m, (x.map φ).coeff m = φ (x.coeff m) := fun _ => rfl
  have kernel_nonzero : x.map φ ≠ 0 := by
    intro h
    apply hx
    ext m
    have hm := congrArg (fun y => HahnSeries.coeff y m) h
    simpa [hc] using hm
  have add_order_eq_n : (x.map φ).order = x.order := by
    apply le_antisymm
    · apply HahnSeries.order_le_of_coeff_ne_zero
      rw [hc]
      exact (map_ne_zero φ).2 (mt HahnSeries.coeff_order_eq_zero.1 hx)
    · apply HahnSeries.order_le_of_coeff_ne_zero
      intro h
      apply mt HahnSeries.coeff_order_eq_zero.1 kernel_nonzero
      rw [hc, h, map_zero]
  refine ⟨add_order_eq_n, ?_⟩
  rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, add_order_eq_n, hc]

private theorem linear_combination_finsupp_swap {L E A A' M : Type} [Field L] [Field E] [Algebra L E] [AddCommGroup A']
    [Module L A'] [AddCommGroup M] [Module E M] (j : A → A') (d : A' → A →₀ L)
    (hd : ∀ a, ((d a).sum fun b l => l • j b) = a) (T : A' →+ M) (hT : ∀ (l : L) x, T (l • x) = algebraMap L E l • T x)
    (c : A' →₀ E) :
    ((Finsupp.linearCombination E (fun a => (d a).mapRange (algebraMap L E) (map_zero _)) c).sum
      fun b e => e • T (j b)) = c.sum fun a e => e • T a := by
  rw [← Finsupp.linearCombination_apply, ← Finsupp.linearCombination_apply]
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | single a e =>
    rw [Finsupp.linearCombination_single, map_smul, Finsupp.linearCombination_single]
    congr 1
    rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp)]
    conv_rhs => rw [← hd a]
    rw [map_finsuppSum]
    simp [hT]

theorem lift_embedding_through_base_change_instance : lift_embedding_through_base_change := by
  intro F L E _ _ _ _ _ _ _ g n A A' j χ χ' v ι' μ hj hχ hdisc
  obtain ⟨hcoe, h_deformation⟩ := hj
  have upper_half_eq : ∀ c : F, j (algebraMap F A c) = algebraMap L A' (algebraMap F L c) := by
    intro c
    apply Subtype.ext
    rw [hcoe]
    simp only [Subalgebra.coe_algebraMap, HahnSeries.algebraMap_apply']
    ext m
    by_cases h : m = 0 <;> simp [h]
  let ι : A →ₐ[F] E⸨X⸩ := AlgHom.mk ((ι' : A' →+* E⸨X⸩).comp j) (fun c => by
    change ι' (j (algebraMap F A c)) = _
    rw [upper_half_eq, AlgHom.commutes]
    simp [HahnSeries.algebraMap_apply', ← IsScalarTower.algebraMap_apply])
  have hι : ∀ f, ι f = ι' (j f) := fun _ => rfl
  have hrep : ∀ a : A', ∃ d : A →₀ L, (d.sum fun b l => l • j b) = a := fun a =>
    Finsupp.mem_span_range_iff_exists_finsupp.1 (h_deformation ▸ Submodule.mem_top)
  choose d hd using hrep
  obtain ⟨hμ, add_order_eq_n, hk⟩ := hdisc
  refine ⟨ι, hμ, fun f => ?_, fun k hk' => ?_⟩
  · obtain ⟨h1, h2⟩ := add_order_eq_n (j f)
    obtain ⟨one_le_I1, three_le_two_pow_I1⟩ := map_preserves_order_and_leading_coeff_valuation_base_change (algebraMap F L) f.1
    rw [hcoe] at h1 h2
    exact ⟨by rw [hι, h1, one_le_I1], by rw [hι, h2, one_le_I1, three_le_two_pow_I1, ← IsScalarTower.algebraMap_apply]⟩
  · obtain ⟨c, f, hf, ho, hl, frame_derivative_formula, hc⟩ := hk k hk'
    refine ⟨Finsupp.linearCombination E (fun a => (d a).mapRange (algebraMap L E) (map_zero _)) c, f, ?_, ho, hl,
      frame_derivative_formula, fun i => ?_⟩
    · rw [hf]
      refine (linear_combination_finsupp_swap j d hd (ι' : A' →+* E⸨X⸩).toAddMonoidHom (fun l x => ?_) c).symm
      change ι' (l • x) = algebraMap L E l • ι' x
      rw [Algebra.smul_def, map_mul, AlgHom.commutes, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
        HahnSeries.ofPowerSeries_C, HahnSeries.C_mul_eq_smul]
    · have h := linear_combination_finsupp_swap j d hd ((algebraMap L E : L →+* E).toAddMonoidHom.comp
        (χ' i : A' →+* L).toAddMonoidHom) (fun l x => by simp [Algebra.smul_def]) c
      simp only [AddMonoidHom.comp_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, RingHom.coe_coe,
        smul_eq_mul] at h
      simp only [hχ]
      rw [h]
      exact hc i

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.divisor_data
