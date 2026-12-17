module
public import Proofs.hensel_embedding_extension

@[expose] public section

noncomputable section

namespace valuation_height_bounds_3.quadratic_field_height_bounds

open Polynomial IntermediateField valuation_height_bounds_3.heights_valuations_kahler

private theorem eval_commutes_with_algebra_map_quadratic_field_height_bounds {k K E : Type} [Field k] [Field K] [Algebra k K] [Field E]
    [Algebra k E] [Algebra K E] [IsScalarTower k K E] (φ : k[X][X]) (t y : K) :
    algebraMap K E (eval_poly_at_pair φ t y) = eval_poly_at_pair φ (algebraMap K E t) (algebraMap K E y) := by
  unfold eval_poly_at_pair
  rw [hom_eval₂]
  congr 1
  exact RingHom.ext fun p => (aeval_algebraMap_apply E t p).symm

private theorem span_cancellation_by_unit {k E : Type} [Field k] [Field E] [Algebra k E] {t b c : E}
    {s : Set E} (hc : c ∈ k⟮t⟯) (hc0 : c ≠ 0) (hb : c * b ∈ Submodule.span k⟮t⟯ s) :
    b ∈ Submodule.span k⟮t⟯ s := by
  have := Submodule.smul_mem _ ((⟨c, hc⟩ : k⟮t⟯)⁻¹) hb
  rwa [Algebra.smul_def, map_inv₀, IntermediateField.algebraMap_apply, inv_mul_cancel_left₀ hc0]
    at this

theorem is_quadratic_field_height_bounds : main_implication_chain_three_quadratic_field_height_bounds := by
  intro h_deformation hint hgen n k K E _ _ _ _ _ _ _ _ G φ t y r hG h_gap_strict phi_coeff_eq_2 hr norm_inv_two_real_le_one
  obtain ⟨pred_trace, homogeneous_submodule_as_span⟩ := h_deformation k K E G t y _ r n hG h_gap_strict.1 hr norm_inv_two_real_le_one
  set t' := algebraMap K E t
  set y' := algebraMap K E y
  set ℓ := aeval t' G.leadingCoeff
  have h_min_spec : G ≠ 0 := ne_zero_of_natDegree_gt hG.natDegree_pos
  have hℓ : ℓ ≠ 0 := fun h => pred_trace ⟨_, leadingCoeff_ne_zero.2 h_min_spec, h⟩
  have ht : t' ≠ 0 := fun h => pred_trace (by rw [h]; exact isAlgebraic_zero)
  have h_l_mem : ℓ ∈ k⟮t'⟯ := by
    have : ℓ = algebraMap k⟮t'⟯ E (aeval (AdjoinSimple.gen k t') G.leadingCoeff) := by
      rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
    rw [this]
    exact Subtype.mem _
  have bounded_integral_power_and_root : eval_poly_at_pair G t' y' = 0 := by
    rw [← eval_commutes_with_algebra_map_quadratic_field_height_bounds, show eval_poly_at_pair G t y = 0 from hG.root, map_zero]
  rw [eval_commutes_with_algebra_map_quadratic_field_height_bounds] at norm_inv_two_real_le_one
  have h := hgen k E t' (Fin n × Fin 2)
    (fun p => (ℓ * y') ^ (p.1 : ℕ) * (ℓ ^ n * r) ^ (p.2 : ℕ)) (2 * n ^ 2) pred_trace
    (eq_top_iff.2 <| homogeneous_submodule_as_span ▸ Submodule.span_le.2 ?_)
    (fun p => (hint k E G φ t' y' r n p.1 p.2 ht h_min_spec h_gap_strict phi_coeff_eq_2 bounded_integral_power_and_root norm_inv_two_real_le_one p.1.2 p.2.2).1)
    (fun p => (hint k E G φ t' y' r n p.1 p.2 ht h_min_spec h_gap_strict phi_coeff_eq_2 bounded_integral_power_and_root norm_inv_two_real_le_one p.1.2 p.2.2).2)
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
    exact h.trans_eq (by ring)
  · rintro _ ⟨p, rfl⟩
    refine span_cancellation_by_unit (pow_mem h_l_mem ((p.1 : ℕ) + n * p.2))
      (pow_ne_zero _ hℓ) (Submodule.subset_span ⟨p, ?_⟩)
    simp only [mul_pow, pow_add, pow_mul]
    ring

end valuation_height_bounds_3.quadratic_field_height_bounds
