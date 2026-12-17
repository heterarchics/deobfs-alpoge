import Proofs.valuation_det_bounds_2
import Proofs.subring_power_series
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace canonical_height_and_annihilator_conjectures.growth_param_conditions
open height_chain_conjectures MvPolynomial Module IntermediateField Filter reduction_valuation_roth E291425 ENNReal
noncomputable section
variable {ν : ℕ}

theorem evaluation_2 {L : Type} [Field L] [IsAlgClosed L] [CharZero L] (κ : Subfield L) {s b₀ : ℕ} (Φ : Fin (ν + 1) → embedding_data_multivariate_system_framework L ν)
    (hom : ∀ a, (Φ a).IsHomogeneous s) (hc : ∀ a α, (Φ a).coeff α ∈ κ) (A : Fin (ν + 1) → Fin (ν + 1) → embedding_data_multivariate_system_framework L ν)
    (h : ∀ c, X c ^ b₀ = ∑ i, A c i * Φ i) (x : finsupp_zmod_p L ν) (x0 : x 0 = 1) (hx : AlgebraicIndependent κ fun a : Fin ν => x a.succ)
    (K j : ℕ) (hj : 0 < j) (hK : 2 * (j + ν) ≤ K) :
    ∃ (D : Fin ν → Derivation κ (adjoin κ (Set.range fun a : Fin ν => x a.succ)) (adjoin κ (Set.range fun a : Fin ν => x a.succ)))
      (U : Finset (Fin ν → adjoin κ (Set.range fun a : Fin ν => x a.succ))),
      (∀ a b, D a ⟨x b.succ, subset_adjoin _ _ ⟨b, rfl⟩⟩ = if a = b then 1 else 0) ∧ (∀ u ∈ U, normalized_jacobian_ratio D u ≠ 0) ∧
      ∀ (O : ValuationSubring L) (e : O.ValueGroup), (∀ q : ℚ, (q : L) ∈ O) → 1 ≤ e → (∀ a, ValuationDivisibilityCondition O (Φ a) e) →
        (∀ a b, ValuationDivisibilityCondition O (A a b) e) → ∃ u ∈ U, (∀ b, O.valuation (u b : L) = 1) ∧ ∃ ξ β, uniformizer_structure O Φ K (j + ν) (e ^ 2) ξ β ∧
          O.valuation β * value_group_of_family O x ^ s = value_group_of_family O (fun a => eval x (Φ a)) ∧ 1 ≤ O.valuation (linearized_coefficient_matrix ξ).det ^ (j * j) * e ^ (2 * ν * j) *
            (O.valuation (normalized_jacobian_ratio D u).1 * value_group_of_family O x ^ (ν + 1)) ^ ((j + 2 * ν) * (j + ν)) := by
  obtain ⟨y, hy⟩ : ∃ y : Fin ν → adjoin κ (Set.range fun a : Fin ν => x a.succ),
    y = fun b => ⟨x b.succ, subset_adjoin _ _ ⟨b, rfl⟩⟩ := ⟨_, rfl⟩
  have tb : IsTranscendenceBasis κ y := by
    refine (AlgebraicIndependent.of_comp (val _) (hy ▸ hx)).isTranscendenceBasis_iff_isAlgebraic.2
      ((IntermediateField.isAlgebraic_adjoin_iff_top ..).1 ⟨fun g => isAlgebraic_algebraMap (⟨g, ?_⟩ : adjoin κ (Set.range y))⟩)
    obtain ⟨g', h1, h2⟩ := (adjoin_le_iff (T := (adjoin κ (Set.range y)).map (val _))).2
      (Set.range_subset_iff.2 fun b => ⟨y b, subset_adjoin _ _ ⟨b, rfl⟩, by rw [hy]; rfl⟩) g.2
    exact Subtype.ext h2 ▸ h1
  obtain ⟨D, hD⟩ := exists_map_global tb
  choose Ψ hΨ using fun a => (mem_range_map_iff_coeffs_subset (f := algebraMap κ L) (x := Φ a)).2 fun c h =>
    (mem_coeffs_iff.1 h).elim fun α e => ⟨⟨_, hc a α⟩, e.2.symm⟩
  obtain ⟨x', hx'⟩ : ∃ x', x' = (Fin.cons 1 y : Fin (ν + 1) → _) := ⟨_, rfl⟩
  have e1 : ∀ a, (x' a : L) = x a := hx' ▸ hy ▸ Fin.cases x0.symm fun _ => rfl
  obtain ⟨U, h1, h2⟩ := valuation_subring_power_series_existence tb hD _ (Set.finite_range fun p : Fin (ν + 1) × Fin (ν + 1) × Fin (ν + 1) =>
    aeval (fun a => x' a / x' p.1) (Ψ p.2.1) / aeval (fun a => x' a / x' p.1) (Ψ p.2.2)) K j hj x' hx'
  refine ⟨D, U, by simpa only [hy] using hD, h1, fun O e hO he g1 g2 => ?_⟩
  obtain ⟨c, -, hc'⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun a => O.valuation (x a)
  obtain ⟨b, -, hb⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun a => O.valuation (eval x (Φ a))
  change value_group_of_family O x = _ at hc'
  change value_group_of_family O (fun a => eval x (Φ a)) = _ at hb
  have c0 : x c ≠ 0 := fun e => by simpa [hc', e, x0] using ultrafilter_limit_structure_reduction_valuation_roth.valuation_le_sup_valuation O x 0
  have index_three : eval x (Φ b) ≠ 0 := fun e => by
    have : ∀ a, eval x (Φ a) = 0 := fun a => by simpa [hb, e] using ultrafilter_limit_structure_reduction_valuation_roth.valuation_le_sup_valuation O (fun a => eval x (Φ a)) a
    simpa [this, x0] using congrArg (eval x) (h 0)
  have e2 : ∀ a, ((aeval (fun a => x' a / x' c) (Ψ a) : adjoin κ _) : L) = (x c)⁻¹ ^ s * eval x (Φ a) := fun a => by
    refine (comp_aeval_apply _ (val _) _).trans (.trans ?_ (E291425.aeval_smul_homogeneous_valuation_ring_hom_properties_8 (hom a) (x c)⁻¹ x))
    rw [← hΨ, aeval_map_algebraMap]
    exact congrArg (aeval · _) (funext fun i => by simp [e1, div_eq_inv_mul])
  have eq : (O.comap (algebraMap (adjoin κ (Set.range fun a : Fin ν => x a.succ)) L)).valuation.IsEquiv
      (O.valuation.comap (algebraMap _ L)) := Valuation.isEquiv_iff_val_le_one.2
    ((ValuationSubring.valuation_le_one_iff _ _).trans (O.valuation_le_one_iff _).symm)
  have adjugate_times_eval : ∀ p q : L, O.valuation p ≤ O.valuation q → p / q ∈ O := fun p q l =>
    (O.valuation_le_one_iff _).1 ((map_div₀ _ _ _).trans_le (div_le_one_of_le₀ l zero_le))
  obtain ⟨u, hu, u1, T, t1, t2, bound_on_bind_one_pow_height_bound_parameters, symplectic_action_implies_matrix_en, height_decrease_and_nor_bound_conclusion⟩ := h2 (O.comap (algebraMap _ L)) (fun q => by simpa using hO q) c fun a => by
    simpa [e1] using adjugate_times_eval _ _ ((ultrafilter_limit_structure_reduction_valuation_roth.valuation_le_sup_valuation O x a).trans_eq hc')
  let T' := (MvPowerSeries.map (σ := Fin ν) (algebraMap _ L)).comp T
  have phi_preserves_sum_condition : ∀ a, aeval (fun a => T' (x' a / x' c)) (Φ a) = T' (aeval (fun a => x' a / x' c) (Ψ a)) := fun a => by
    rw [← hΨ]
    refine RingHom.congr_fun (?_ : (aeval fun a => T' (x' a / x' c)).toRingHom.comp (MvPolynomial.map (algebraMap κ L)) =
      T'.comp (aeval fun a => x' a / x' c).toRingHom) _
    exact ringHom_ext (fun r => by simp [T', t1]; rfl) fun i => by simp
  have n0 : aeval (fun a => x' a / x' c) (Ψ b) ≠ 0 := fun e => mul_ne_zero (pow_ne_zero _ (inv_ne_zero c0)) index_three
    ((e2 b).symm.trans (congrArg Subtype.val e))
  have bounded_rational_projection_from_linear_map : algebraMap _ L (linearized_coefficient_matrix fun a => T (x' a / x' c)).det = (linearized_coefficient_matrix fun a => T' (x' a / x' c)).det :=
    (RingHom.map_det _ _).trans (congrArg _ (Matrix.ext fun a i => by refine Fin.cases ?_ (fun i => ?_) i <;> rfl))
  rw [← map_pow, ← map_pow, ← map_mul, eq.one_le_iff_one_le, Valuation.comap_apply] at height_decrease_and_nor_bound_conclusion
  simp only [map_mul, map_pow, bounded_rational_projection_from_linear_map, IntermediateField.algebraMap_apply, e1, ← hc'] at height_decrease_and_nor_bound_conclusion
  obtain ⟨ξ, d1, d2⟩ := determinant_valuation_factorization O Φ A h e he g1 g2 (fun a => T' (x' a / x' c)) (fun a => T'
    (aeval (fun a => x' a / x' c) (Ψ a) / aeval (fun a => x' a / x' c) (Ψ b))) c b
    (by rw [div_self fun e => c0 ((e1 c).symm.trans (congrArg Subtype.val e)), map_one])
    (fun a => by rw [phi_preserves_sum_condition, phi_preserves_sum_condition, ← map_mul, mul_div_cancel₀ _ n0]) (fun a => ⟨fun α hα => eq.le_one_iff_le_one.1 (bound_on_bind_one_pow_height_bound_parameters a α hα),
      fun α hα => eq.le_one_iff_le_one.1 (symplectic_action_implies_matrix_en _ ⟨(c, a, b), rfl⟩ (by
        refine (ValuationSubring.mem_comap).2 ?_
        rw [map_div₀]
        refine adjugate_times_eval _ _ ?_
        simp only [IntermediateField.algebraMap_apply, e2, map_mul, ← hb]
        exact mul_le_mul_right (ultrafilter_limit_structure_reduction_valuation_roth.valuation_le_sup_valuation O (fun a => eval x (Φ a)) a) _) α hα)⟩)
    (fun e => by simp [e, hj.ne'] at height_decrease_and_nor_bound_conclusion) hj hK
  refine ⟨u, hu, fun b => eq.eq_one_iff_eq_one.1 (u1 b), ξ, _, d1, ?_, (one_le_pow_of_one_le' height_decrease_and_nor_bound_conclusion (j + ν)).trans_eq ?_⟩
  · rw [phi_preserves_sum_condition, show (T' _).coeff 0 = _ from (congrArg Subtype.val (t2 _)).trans (e2 b), hc', hb, ← map_pow, ← map_mul,
      mul_right_comm, ← mul_pow, inv_mul_cancel₀ c0, one_pow, one_mul]
  · rw [mul_pow, pow_right_comm, d2, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]

end
end canonical_height_and_annihilator_conjectures.growth_param_conditions
