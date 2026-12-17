module
public import Proofs.trivial_index_gluing
public import Proofs.power_series_algebraic_independence

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open NumberField Height Module MvPolynomial derivations_and_power_series_independence

theorem gluing_data_structure_derivation_height_main.multivariate_power_series_root_separation {k : Type} [Field k] {r : ℕ} {w_type : Type}
    {ρ : w_type → MvPolynomial (Fin (r + 1)) k} (ω : gluing_data_structure_derivation_height_main ρ) {F : Type} [Field F] [CharZero F]
    [Algebra k F] (z : Fin (r + 1) → F) (o : Fin (r + 1)) (h_cross_block : z o = 1) (hΛ : ω.Λ o = ∅) {ι : Type} [Fintype ι]
    (T : Finset ι) (poly_ring : ι → MvPolynomial ι ℤ) (x : ι → F)
    (hx : bounded_height_framework.V.algebraic_independence_bounding.jacobian_nondegeneracy_algebraic_independence_bounding T poly_ring x) (witt_index_inr_inr_inr_inl : Fin (r + 1) → ι) (n_dim : ι) (hxc : ∀ l, x (witt_index_inr_inr_inr_inl l) = z l)
    (hcov : ∀ i, i = n_dim ∨ ∃ l, i = witt_index_inr_inr_inr_inl l) (w : ι → MvPowerSeries T F)
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (h_w_mem_t : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (poly_ring i) = 0) (wt_eq_prod_formula : w n_dim = algebraMap F (MvPowerSeries T F) (x n_dim))
    (hwo : w (witt_index_inr_inr_inr_inl o) = 1) (norm_rho_w_lt : ∀ i, aeval (fun l => w (witt_index_inr_inr_inr_inl l)) (ρ i) = 0) {c d : ℕ} (hd : 0 < d)
    (C : Fin c ⊕ Fin d ≃ T) (param_bound_2 : Fin d → T → MvPowerSeries T F)
    (hcU : ∀ j t, formally_rational_at_point x w (param_bound_2 j t))
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (phi_zero : ∀ f, MvPowerSeries.constantCoeff (Φ f) =
      algebraMap F (AlgebraicClosure F) (MvPowerSeries.constantCoeff f))
    (phi_in_coset : ∀ j f, MvPowerSeries.pderiv j (Φ f) = Φ (∑ t, param_bound_2 j t * MvPowerSeries.pderiv t f))
    (Q : Fin c → MvPowerSeries T F) (hQ : ∀ i, formally_rational_at_point x w (Q i))
    (h_pow_le_2 : ∀ i j, ∑ t, param_bound_2 j t * MvPowerSeries.pderiv t (Q i) = 0)
    (q_pow_mu_nonneg : MvPowerSeries.constantCoeff
      (Matrix.of fun i j => MvPowerSeries.pderiv (C (.inl j)) (Q i)).det ≠ 0)
    (P : Fin d → Fin ω.g)
    (hP : ∀ i j, ∑ t, param_bound_2 j t * pderiv_eval_matrix_entry ω.trivial_index_instantiation o w witt_index_inr_inr_inr_inl (P i) t = if i = j then 1 else 0)
    (hκ : ∀ i j a,
      ∑ t, param_bound_2 i t * MvPowerSeries.pderiv t (∑ t', param_bound_2 j t' * pderiv_eval_matrix_entry ω.trivial_index_instantiation o w witt_index_inr_inr_inr_inl a t') = 0) :
    ω.schneider_transcendence_height fun l => algebraMap F (AlgebraicClosure F) (z l) := by
  classical
  obtain ⟨ψ, hψ⟩ := existence_of_compatible_algebra_homomorphism hw0 witt_index_inr_inr_inr_inl n_dim hcov wt_eq_prod_formula Φ phi_zero
  obtain ⟨Θ, hΘ⟩ := derivation_extension_from_power_series hx hw0 h_w_mem_t hw witt_index_inr_inr_inr_inl param_bound_2 hcU Φ phi_in_coset ψ hψ
  have h_deformation := derivation_span_theorem ω.trivial_index_instantiation o hx hw0 h_w_mem_t hw witt_index_inr_inr_inr_inl C param_bound_2 hcU Φ phi_zero phi_in_coset ψ hψ
    Θ hΘ Q hQ h_pow_le_2 q_pow_mu_nonneg P hP
  have h_lift_preserves_pair := kaehler_differential_lift_compatibility ω.trivial_index_instantiation o hx hw0 h_w_mem_t hw witt_index_inr_inr_inr_inl param_bound_2 hcU Φ ψ Θ hΘ
  let v : Fin ω.g → KaehlerDifferential (AlgebraicClosure F) (intermediate_field_adjoin_images Φ w witt_index_inr_inr_inr_inl) := fun a =>
    ∑ l, aeval (fun l => ψ ⟨w (witt_index_inr_inr_inr_inl l), valuation_on_variables (witt_index_inr_inr_inr_inl l)⟩)
        (map (algebraMap k (AlgebraicClosure F)) (ω.trivial_index_instantiation.c a o l)) •
      KaehlerDifferential.D (AlgebraicClosure F) (intermediate_field_adjoin_images Φ w witt_index_inr_inr_inr_inl)
        (ψ ⟨w (witt_index_inr_inr_inr_inl l), valuation_on_variables (witt_index_inr_inr_inr_inl l)⟩)
  have hδ : ∀ i j, (Θ j).liftKaehlerDifferential (v (P i)) = if i = j then 1 else 0 := by
    intro i j
    rw [h_lift_preserves_pair]
    split_ifs with hij
    · rw [← map_one ψ]
      congr 1
      exact Subtype.ext ((hP i j).trans (by simp [hij]))
    · rw [← map_zero ψ]
      congr 1
      exact Subtype.ext ((hP i j).trans (by simp [hij]))
  have hinj := derivations_span_injective_kahler Θ h_deformation
  have hfin := kahler_dim_eq_d Θ h_deformation (fun i => v (P i)) hδ
  have hconst : ∀ a j, (LinearMap.pi fun j => (Θ j).liftKaehlerDifferential) (v a) j ∈
      Set.range (algebraMap (AlgebraicClosure F) (intermediate_field_adjoin_images Φ w witt_index_inr_inr_inr_inl)) := by
    intro a j
    rw [LinearMap.pi_apply, h_lift_preserves_pair, pderiv_algebra_map_constant_coefficient witt_index_inr_inr_inr_inl param_bound_2 Φ phi_zero phi_in_coset ψ hψ
      ⟨_, sum_product_convergence (hcU j) fun t => single_term_satisfies_predicate ω.trivial_index_instantiation o hx hw0 h_w_mem_t hw witt_index_inr_inr_inr_inl a t⟩
      fun i => hκ i j a]
    exact ⟨_, rfl⟩
  have homogeneous_submodule_as_span := finrank_from_injective_coordinate_map (E := AlgebraicClosure F) _ hinj v hconst P
    (fun i j => by rw [LinearMap.pi_apply]; exact hδ i j)
  refine ⟨o, intermediate_field_adjoin_images Φ w witt_index_inr_inr_inr_inl, inferInstance, inferInstance,
    fun l => ψ ⟨w (witt_index_inr_inr_inr_inl l), valuation_on_variables (witt_index_inr_inr_inr_inl l)⟩, hΛ, by simp [h_cross_block],
    psi_maps_unit_to_one witt_index_inr_inr_inr_inl o hwo Φ ψ, adjoin_of_psi_images_is_top witt_index_inr_inr_inr_inl Φ ψ hψ,
    aeval_psi_images_vanishes witt_index_inr_inr_inr_inl norm_rho_w_lt Φ ψ, fun G hG => ?_,
    by rw [hfin]; exact hd, homogeneous_submodule_as_span.trans hfin.symm⟩
  exact eval_zero_from_aeval_zero hw0 witt_index_inr_inr_inr_inl z o h_cross_block hxc Φ phi_zero ψ hψ G hG

end valuation_height_bounds_4.derivation_height_main
