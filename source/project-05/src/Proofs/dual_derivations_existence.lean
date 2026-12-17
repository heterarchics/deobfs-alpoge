module
public import Proofs.derivations_jacobian_property
public import Proofs.nonsingular_submatrix
public import Proofs.derivation_matrix_identity

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivations_and_power_series_independence
open NumberField Height Module MvPolynomial

theorem existence_of_dual_derivations_derivations_and_power_series_independence {k : Type} [Field k] [NumberField k] {r : ℕ} {w_type : Type}
    {ρ : w_type → MvPolynomial (Fin (r + 1)) k} (ω : gluing_data ρ) (o : Fin (r + 1)) (Z : number_field_data_structure_derivations_and_power_series_independence k r)
    {F : Type} [Field F] [Algebra k F] {ι : Type} [Fintype ι] (T : Finset ι)
    (poly_ring : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : bounded_height_framework.V.algebraic_independence_bounding.jacobian_nondegeneracy_algebraic_independence_bounding T poly_ring x)
    (w : ι → MvPowerSeries T F) (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (h_w_mem_t : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (poly_ring i) = 0) (witt_index_inr_inr_inr_inl : Fin (r + 1) → ι)
    (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (ν : Fin Z.n ≃ T)
    (h_z_eq_eval : ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y))
    (I₀ : Fin Z.n → Fin ω.g)
    (group_convolution_form : ∀ a s, e (Z.submodule_x ω a (Z.D s)) = algebraMap _ _ (pderiv_eval_matrix_entry ω o w witt_index_inr_inr_inr_inl a (ν s)))
    (h_ratio_in_oval : ∀ I, e (Z.ratio_def ω I₀ I) = algebraMap _ _ (jacobian_ratio ω o w witt_index_inr_inr_inr_inl ν I₀ I))
    (h₀ : MvPowerSeries.constantCoeff (jacobian_determinant_derivations_and_power_series_independence ω o w witt_index_inr_inr_inr_inl ν I₀) ≠ 0) {c d : ℕ}
    (R : Fin c → Fin Z.n → Fin ω.g) (C : Fin c ⊕ Fin d ≃ Fin Z.n)
    (existence_of_differentiable_determinant_function : ∀ δ : Derivation ℚ Z.K Z.K, (∀ i, δ (Z.ratio_def ω I₀ (R i)) = 0) →
      ∀ I, δ (Z.ratio_def ω I₀ I) = 0)
    (hμ : MvPowerSeries.constantCoeff (Matrix.of fun i j =>
      MvPowerSeries.pderiv (ν (C (.inl j))) (jacobian_ratio ω o w witt_index_inr_inr_inr_inl ν I₀ (R i))).det ≠ 0) :
    ∃ (P : Fin d → Fin ω.g) (V : Fin d → Derivation ℚ Z.K Z.K)
      (param_bound_2 : Fin d → T → MvPowerSeries T F),
      (∀ j t, formally_rational_at_point x w (param_bound_2 j t)) ∧
      (∀ j (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
        e (V j y) = algebraMap _ _ (∑ t, param_bound_2 j t * MvPowerSeries.pderiv t Y)) ∧
      (∀ j I, V j (Z.ratio_def ω I₀ I) = 0) ∧
      ∀ i j, Z.submodule_x ω (P i) (V j) = if i = j then 1 else 0 := by
  classical
  obtain ⟨V', color_branch_selection, h_s_c_ne_zero, hV', h_forall_j_a, h_vanishes_3, hδ⟩ := existence_of_derivations_with_jacobian_property ω o Z T poly_ring x hx w hw0 h_w_mem_t hw
    witt_index_inr_inr_inr_inl e ν h_z_eq_eval I₀ group_convolution_form h_ratio_in_oval h₀ R C existence_of_differentiable_determinant_function hμ
  obtain ⟨P, hP⟩ := exists_nonsingular_eval_matrix
    (fun a t => MvPowerSeries.constantCoeff (pderiv_eval_matrix_entry ω o w witt_index_inr_inr_inr_inl a t)) I₀ ν
    (by rw [jacobian_determinant_derivations_and_power_series_independence, RingHom.map_det] at h₀; exact h₀) C
    (fun j t => MvPowerSeries.constantCoeff (color_branch_selection j t)) (fun j j' => by rw [hδ]; split_ifs <;> simp)
  refine ⟨P, derivation_matrix_identity_derivations_and_power_series_independence ω o Z T poly_ring x hx w hw0 h_w_mem_t hw witt_index_inr_inr_inr_inl e I₀ V' color_branch_selection h_s_c_ne_zero hV' h_forall_j_a
    h_vanishes_3 P ?_⟩
  rw [RingHom.map_det]
  convert hP using 2
  ext i j
  simp [map_sum]

end valuation_height_bounds_4.derivations_and_power_series_independence
