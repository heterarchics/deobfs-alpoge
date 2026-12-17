import Proofs.irreducibility_framework
import Proofs.analytic_norm_vanishing
import Proofs.analytic_growth_bounds

set_option autoImplicit false
namespace ideal_saturation_main_theorems
open Filter Topology derivation_frame_existence Matrix

theorem auxiliary_data_implies_weight_bound : auxiliary_data_spectral_sl2_analytic → triviality_implies_triviality → proliferation_implies_weight_bound := by
  intro _ co A J J' _ _ _ _ σ p j ρ u u' θ ϑ ν τ δ G G' P W f g S L case_split_complex_function hτ
  have g_at_base : ∀ φ : A →ₐ[ℂ] ℂ, φ g ≠ 0 := fun φ => (case_split_complex_function.map φ).ne_zero
  refine ⟨fun φ => mul_pos (L.gram φ (g_at_base φ)).1 (by positivity), fun U Φ V o and_of_pred hV => ?_⟩
  have val_compatibility := (co p ℂ A J J' U Φ o and_of_pred).2 σ G G' P S.base S.top S.patch
  have fd : ∀ y ∈ U, ∀ v x, fderiv ℂ (fun w => Φ w x) y v = ∑ i, (v ᵥ* V y) i * Φ y (δ i x) := fun y hy v x => by
    conv_lhs => rw [pi_eq_sum_univ' v]
    simp only [map_sum, map_smul, (hV y hy).2, smul_eq_mul, vecMul, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have t1 : ∀ y ∈ U, ∀ (n : ℕ) (v : Fin n → Fin p → ℂ), iterate_system ϑ (fun w => span_2 (Φ w : A →+* ℂ) G') (fun w => P.span_2 (Φ w : A →+* ℂ)) y v =
      iterate_bounded_function_transfer ϑ δ G' P (Φ y) fun i => v i ᵥ* V y := fun y hy n v =>
    congrArg (ϑ (span_2 (Φ y : A →+* ℂ) G') (P.span_2 (Φ y : A →+* ℂ)) n)
      (funext fun i => ((co p ℂ A J' J' U Φ o and_of_pred).1 _ _ _ _ _ G' S.top).2.2 p δ (v i ᵥ* V y) y (v i) (fd y hy (v i)))
  have t2 : ∀ y ∈ U, ∀ v i, fderiv ℂ (fun w => Φ w (τ i)) y v = (v ᵥ* V y) i := fun y hy v i => by
    rw [fd y hy]
    simp [hτ, apply_ite (Φ y)]
  have c_prime_is_valid := S.iter.c_prime_is_valid p U _ _ _ val_compatibility
  have last := S.iter.last p U _ _ _ val_compatibility
  generalize (fun w => span_2 (Φ w : A →+* ℂ) G') = H at t1 c_prime_is_valid last
  generalize (fun w => P.span_2 (Φ w : A →+* ℂ)) = R at t1 c_prime_is_valid last
  obtain ⟨product_triple_homomorphism, -, I, hI⟩ := L.pos
  have key : ∀ z ∈ U, ∃ (v : Fin ρ → Fin j → Fin p → ℂ) (h : (Fin p → ℂ) → ℂ), AnalyticAt ℂ h z ∧ h z ≠ 0 ∧
      ∀ y ∈ U, gram_determinant_derivation_frame_existence (fun a => iterate_system ϑ H R y (v a)) = ‖h y‖ ^ 2 * W (Φ y) := fun z hz => by
    refine ⟨fun a i => Pi.single (I (a, i)) 1 ᵥ* (V z)⁻¹, fun y => ∑ I' : Fin ρ × Fin j → Fin p, Φ y (f I') *
      ∏ s, fderiv ℂ (fun w => Φ w (τ (I' s))) y (Pi.single (I s) 1 ᵥ* (V z)⁻¹), ?_, ?_, fun y hy => ?_⟩
    · exact Finset.analyticAt_fun_sum _ fun I' _ => (and_of_pred _ z hz).mul (Finset.analyticAt_fun_prod _ fun s _ =>
        ((ContinuousLinearMap.apply ℂ ℂ (Pi.single (I s) 1 ᵥ* (V z)⁻¹ : Fin p → ℂ)).analyticAt _).comp (and_of_pred (τ (I' s)) z hz).fderiv)
    · simp only [t2 z hz, vecMul_vecMul, nonsing_inv_mul _ (hV z hz).1.isUnit, vecMul_one]
      rw [analytic_growth_bounds.indicator_expansion (fun I' => Φ z (f I')) I, hI]
      exact g_at_base _
    · simp only [t2 y hy, t1 y hy]
      exact ((L.gram (Φ y) (g_at_base _)).2 fun s => (Pi.single (I s) 1 ᵥ* (V z)⁻¹) ᵥ* V y).symm.trans (mul_comm _ _)
  refine ⟨fun z hz => ContinuousAt.continuousWithinAt (ContinuousAt.mul ?_ ((continuousAt_const.add
    (tendsto_finsetSum _ fun i _ => (and_of_pred (τ i) z hz).continuousAt.norm.pow 2)).pow ρ)), fun y hy => ?_⟩
  · obtain ⟨v, h, ha, h0, e⟩ := key z hz
    obtain ⟨m, T, c, -, q⟩ := c_prime_is_valid z hz
    choose η h_eta_ne_one choose_property_2 using fun a => q j (v a)
    refine ((analytic_growth_bounds.matrix_content c (x := fun y a => iterate_system ϑ H R y (v a)) (fun a => (h_eta_ne_one a).continuousAt) choose_property_2).div (ha.continuousAt.norm.pow 2)
      (pow_ne_zero 2 (norm_ne_zero_iff.2 h0))).congr ?_
    filter_upwards [o.mem_nhds hz, ha.continuousAt.eventually_ne h0] with y hy n
    exact (congrArg (· / ‖h y‖ ^ 2) (e y hy)).trans (mul_div_cancel_left₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 n)))
  obtain ⟨c, c0, hc⟩ := analytic_growth_bounds.local_growth_bound_nonsingular_jacobian (s := fun w i => Φ w (τ i)) (fun i => and_of_pred (τ i) y hy) fun v e =>
    eq_zero_of_vecMul_eq_zero (hV y hy).1 (funext fun i => (t2 y hy v i).symm.trans (e i))
  refine ⟨ρ * c, mul_pos (Nat.cast_pos.2 product_triple_homomorphism) c0, ?_⟩
  filter_upwards [hc, o.mem_nhds hy] with z h1 hz w
  obtain ⟨h', a', n', s'⟩ := h1 w
  obtain ⟨v, h, ha, h0, e⟩ := key z hz
  have l : AnalyticAt ℂ (fun t : ℂ => z + t • w) 0 := by fun_prop
  have z0 : z + (0 : ℂ) • w = z := by rw [zero_smul, add_zero]
  have s1 : local_lower_bound_via_analytic (fun t => W (Φ (z + t • w))) 0 0 := analytic_coordinate_subalgebra.isomorphic_extension_criterion (last z hz j ρ v (fun a v₀ => (t1 z hz _ _).trans (L.last _ _)) (by
    rw [e z hz]; exact mul_pos (pow_pos (norm_pos_iff.2 h0) 2) (L.gram _ (g_at_base _)).1) w) (h := fun t => h (z + t • w))
    (AnalyticAt.comp_of_eq ha l z0) (by simpa only [z0] using h0) ((l.continuousAt.eventually (o.mem_nhds (z0.symm ▸ hz : z + (0 : ℂ) • w ∈ U))).mono fun t ht => e _ ht) le_rfl
  have s2 := analytic_growth_bounds.mul s1 (analytic_growth_bounds.pow (analytic_coordinate_subalgebra.isomorphic_extension_criterion s' a' n' (W := fun t => 1 + ∑ i, ‖Φ (z + t • w) (τ i)‖ ^ 2) (.of_forall fun _ => rfl) le_rfl) ρ)
  rwa [zero_add, ← mul_assoc] at s2

end ideal_saturation_main_theorems
