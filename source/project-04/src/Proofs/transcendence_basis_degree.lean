import Proofs.derivations_tau_algebraicity
import Proofs.unit_independent_property_p
import Proofs.transcendence_basis_fg_2
set_option autoImplicit false

noncomputable section
namespace transcendence_main_conjectures.jacobian_transcendence.C
open derivation_approximation_framework Module Submodule Set MvPowerSeries TensorProduct
variable {k F K : Type} [Field k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K] [IsScalarTower k F K] {q : ℕ}

theorem fg_scalar_tower_transfer (h : field_extension_finitely_generated k K) {z : Fin q → F} (hz : IsTranscendenceBasis k z) : field_extension_finitely_generated k F := by
  let A := IntermediateField.adjoin k (range z)
  have := hz.isAlgebraic_field
  have : Module.Finite A (algebraicClosure A K).toSubalgebra := derivation_approximation_framework.wronskian_resultant_transcendence_invariance.fg_top_implies_finite_algebraic_closure (field_extension_finitely_generated.top A h)
  have : Module.Finite A F := .of_injective ((IsScalarTower.toAlgHom A F K).codRestrict (algebraicClosure A K).toSubalgebra fun x =>
    mem_algebraicClosure_iff.2 (Algebra.IsAlgebraic.isAlgebraic x).algebraMap).toLinearMap fun a b e => (algebraMap F K).injective (congrArg Subtype.val e)
  have : Algebra.EssFiniteType k A := IntermediateField.essFiniteType_iff.2 (IntermediateField.fg_adjoin_of_finite (finite_range z))
  exact IntermediateField.fg_top_iff.2 (.comp k A F)
theorem encard_cover_bound (τ : F →ₐ[k] MvPowerSeries (Fin q) F) (c0 : ∀ f, constantCoeff (τ f) = f) {V : Submodule k K} (fg : V.FG) {M : ℕ}
    (z : ∀ n (u : Fin n → K) (c : Fin n → F), linear_combination_tau τ u c = 0 → ∑ i, u i ⊗ₜ[k] c i = 0) (h : ∀ s ∈ poly_degree_bound_structure τ (V : Set K), s ≠ 0 → s.order ≤ M) :
    finrank k V ≤ (M + 1) ^ q * rank_in_subset F (V : Set K) := by
  classical
  have : FiniteDimensional k V := Module.Finite.iff_fg.2 fg
  have : FiniteDimensional F (span F (V : Set K)) := by
    obtain ⟨T, rfl⟩ := fg
    rw [span_span_of_tower]
    infer_instance
  obtain ⟨u, m, li⟩ : ∃ u : Fin (finrank k V) → K, (∀ i, u i ∈ V) ∧ LinearIndependent k u :=
    ⟨fun i => finBasis k V i, fun i => (finBasis k V i).2, (finBasis k V).linearIndependent.map' V.subtype V.ker_subtype⟩
  have := weighted_order_power_series.up (F := F) (Γ := DegLex (Fin q →₀ ℕ)) (fun γ => AddMonoidHom.mk' (fun c => coeff (ofDegLex γ) (linear_combination_tau τ u c)) fun a b => by
      simp only [linear_combination_tau, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]) (span F (V : Set K)) (fun γ c => ?_) (fun γ f c a => ?_) (fun c a => ?_)
    (Finset.univ.image fun a : Fin q → Fin (M + 1) => toDegLex (Finsupp.equivFunOnFinite.symm fun i => (a i : ℕ))) ⊤ fun c _ γ a b => ?_
  · rw [finrank_top, finrank_fin_fun] at this
    exact this.trans (Nat.mul_le_mul_right _ (Finset.card_image_le.trans_eq (by simp)))
  · simp only [AddMonoidHom.mk'_apply, linear_combination_tau, map_sum, coeff_C_mul, coeff_map]
    exact sum_mem fun i _ => by rw [mul_comm, ← Algebra.smul_def]; exact smul_mem _ _ (subset_span (m i))
  · have e : linear_combination_tau τ u (f • c) = MvPowerSeries.map (algebraMap F K) (τ f) * linear_combination_tau τ u c := by
      simp only [linear_combination_tau, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_left_comm]
    show coeff _ (linear_combination_tau τ u (f • c)) = f • coeff _ (linear_combination_tau τ u c)
    rw [e, coeff_mul, Finset.sum_eq_single (0, ofDegLex γ) (fun p s n => ?_) fun n => (n (by simp)).elim, coeff_map, coeff_zero_eq_constantCoeff_apply, c0, Algebra.smul_def]
    replace s := Finset.HasAntidiagonal.mem_antidiagonal.1 s
    refine mul_eq_zero_of_right _ (a (toDegLex p.2) (Finsupp.DegLex.lt_iff.2 (.inl ?_)))
    rw [← s, map_add]
    exact Nat.lt_add_of_pos_left (Nat.pos_of_ne_zero fun e => n (Prod.ext ((Finsupp.degree_eq_zero_iff _).1 e) (by rw [← s, (Finsupp.degree_eq_zero_iff _).1 e, zero_add])))
  · refine funext (Fintype.linearIndependent_iff.1 (Module.Flat.linearIndependent_one_tmul (S := F) li) c ?_)
    simpa [smul_tmul'] using congrArg (TensorProduct.comm k K F) (z _ u c (MvPowerSeries.ext fun γ => a (toDegLex γ)))
  have d : (ofDegLex γ).degree ≤ M := not_lt.1 fun l => by
    have := (nat_le_order (n := M + 1) fun d s => by_contra fun n => s.not_ge (l.trans_le (Finsupp.DegLex.monotone_degree (b (toDegLex d) n)))).trans
      (h _ ⟨_, u, c, range_subset_iff.2 m, rfl⟩ fun e => a ((congrArg (coeff _) e).trans (map_zero _)))
    exact M.not_succ_le_self (by exact_mod_cast this)
  exact Finset.mem_image.2 ⟨fun i => ⟨ofDegLex γ i, Nat.lt_succ_of_le ((Finsupp.le_degree i _).trans d)⟩, Finset.mem_univ _, congrArg toDegLex (Finsupp.equivFunOnFinite_symm_coe _)⟩
end transcendence_main_conjectures.jacobian_transcendence.C
