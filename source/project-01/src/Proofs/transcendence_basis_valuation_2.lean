import Proofs.dvr_valuation_integrality_bounds
set_option autoImplicit false

open derivation_approximation_framework Set IntermediateField
namespace ideal_saturation_main_theorems.K

namespace transcendence_basis_valuation_finiteness
variable {k K σ : Type} [Field k] [Field K] [Algebra k K]

theorem valuation_log_sup (F : IntermediateField k K) {x : K} (h : Transcendental F x) : ∃ O : ValuationSubring K, (F : Set K) ⊆ O ∧ x ∉ O := by
  by_contra! c
  have m : x ∈ (integralClosure (Subring.closure (F.toSubfield.toSubring : Set K)) K).toSubring := by
    rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
    exact fun V => c V.1 V.2
  rw [Subring.closure_eq] at m
  exact h (IsIntegral.isAlgebraic (R := F) m)

theorem transcendence_basis_index_has_ordering [Fintype σ] [DecidableEq σ] {u : σ → K} (h : IsTranscendenceBasis k u) (i : σ) : ∃ O, transcendence_basis_special_element k O u i := by
  have t : Transcendental (adjoin k (u '' {i}ᶜ)) (u i) := IntermediateField.transcendental_adjoin_iff.2 (h.1.transcendental_adjoin fun m => m rfl)
  obtain ⟨O, s, n⟩ := valuation_log_sup _ (x := (u i)⁻¹) fun a => t (IsAlgebraic.inv_iff.1 a)
  refine ⟨O, h, not_le.1 fun l => n ((O.valuation_le_one_iff _).1 (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ l)), fun P p v => ?_⟩
  have m : MvPolynomial.aeval u P ∈ adjoin k (u '' {i}ᶜ) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    exact sum_mem fun d ex_mem_degree_sum => mul_mem (IntermediateField.algebraMap_mem _ _) (prod_mem fun j three_p_pow_j_pos => pow_mem (subset_adjoin k (u '' {i}ᶜ)
      (mem_image_of_mem u fun e => v ((MvPolynomial.mem_vars i).2 ⟨d, ex_mem_degree_sum, mem_singleton_iff.1 e ▸ three_p_pow_j_pos⟩))) _)
  have z : MvPolynomial.aeval u P ≠ 0 := fun e => p (h.1.eq_zero_of_aeval_eq_zero P e)
  have l := (O.valuation_le_one_iff _).2 (s (inv_mem m))
  rw [map_inv₀, inv_le_one₀ (O.valuation.pos_iff.2 z)] at l
  exact le_antisymm ((O.valuation_le_one_iff _).2 (s m)) l

theorem fin (fg : field_extension_finitely_generated k K) {u : σ → K} (h : IsTranscendenceBasis k u) : Finite σ := by
  obtain ⟨S, e⟩ := fg
  have : Algebra.IsAlgebraic (Algebra.adjoin k (S : Set K)) K := IntermediateField.isAlgebraic_adjoin_iff_top.1
    ⟨fun z => isAlgebraic_algebraMap (⟨z, e.ge mem_top⟩ : adjoin k (S : Set K))⟩
  exact Cardinal.lt_aleph0_iff_finite.1 ((h.cardinalMk_eq_trdeg.trans_le (Algebra.IsAlgebraic.trdeg_le_cardinalMk k (S : Set K))).trans_lt
    S.finite_toSet.lt_aleph0)

end transcendence_basis_valuation_finiteness

open transcendence_basis_valuation_finiteness in
theorem opaque_composition_theorem_derivation_valuation_framework : k_data_bundle_structure → derivation_extension_lattice_reduction → algebraic_independence_valuation_condition := by
  intro o fl k K _ _ _ _ p m τ π fg ind fr I
  classical
  by_contra c
  have choice_I2_lower_bound : AlgebraicIndependent k fun a : Option (Fin p) => a.elim (π I)⁻¹ τ := AlgebraicIndependent.option_iff.2
    ⟨ind, IntermediateField.transcendental_adjoin_iff.1 fun a => c (IsAlgebraic.inv_iff.1 a)⟩
  obtain ⟨t, s, tb⟩ := exists_isTranscendenceBasis_superset (R := k) choice_I2_lower_bound.to_subtype_range
  have := fin fg tb
  have := Fintype.ofFinite t
  obtain ⟨e, he⟩ : ∃ e : Option (Fin p) → t, ∀ a, (e a : K) = a.elim (π I)⁻¹ τ := ⟨fun a => ⟨_, s ⟨a, rfl⟩⟩, fun _ => rfl⟩
  have inj : ∀ a b, e a = e b ↔ a = b := fun a b => ⟨fun h => choice_I2_lower_bound.injective ((he a).symm.trans ((congrArg Subtype.val h).trans (he b))), congrArg e⟩
  obtain ⟨O, d⟩ := transcendence_basis_index_has_ordering tb (e none)
  obtain ⟨D, G_composition, -⟩ := (o.main_result_6_2 k K fg _ _ tb).1
  obtain ⟨⟨-, fiber_over_set⟩, -, ⟨ϖ, hϖ⟩, -⟩ := o.valuation_extension_property_instance k K fg _ O _ _ d
  have l := unified_hypotheses_bundle.index_type_constructor (fr O fiber_over_set) (fun s => D (e (some (I s)))) (fun _ => 1) (fun s z _ => by
    simpa [inj] using (fl k K fg _ O _ _ D ϖ d G_composition hϖ (e (some (I s))) z).1) 0
  have du : ∀ a b, D (e (some a)) (τ b) = if a = b then 1 else 0 := fun a b => by simpa [inj, he] using G_composition.dual (e (some a)) (e (some b))
  have v : rel_prod_x π (fun s a => D (e (some (I s))) (τ a)) = π I := by
    simp only [du, rel_prod_x]
    rw [Finset.sum_eq_single I (fun J _ n => ?_) fun n => absurd (Finset.mem_univ I) n]
    · simp
    · obtain ⟨s, n⟩ := Function.ne_iff.1 n
      rw [Finset.prod_eq_zero (Finset.mem_univ s) (if_neg n.symm), mul_zero]
  rw [v, Finset.prod_const_one, mul_one, show derivation_frame_existence.one_2 τ 0 = 1 from rfl, one_mul, ← O.valuation_le_one_iff] at l
  have z := choice_I2_lower_bound.ne_zero none
  have w := d.2.1
  rw [he, Option.elim_none, map_inv₀, inv_lt_one₀ (O.valuation.pos_iff.2 fun h => z (by simp [h]))] at w
  exact w.not_ge l

end ideal_saturation_main_theorems.K
