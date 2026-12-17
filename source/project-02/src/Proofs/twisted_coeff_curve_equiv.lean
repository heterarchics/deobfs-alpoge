import Proofs.shift_compat_discriminant

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
open integral_covering_and_lifting

variable {g k d : ℕ}

def twisted_coeff (Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩) (μ : ℂ) (k : ℕ) (y : ℂ⸨X⸩) (j : Fin k) : ℂ :=
  μ ^ k * (Φ y).coeff (-((j : ℕ) : ℤ))

theorem alg_equiv_smul (Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩) (c : ℂ) (y : ℂ⸨X⸩) : Φ (c • y) = c • Φ y := by
  rw [← algebra_map_mul_hahn_series_eq_smul, map_mul, AlgEquiv.commutes, algebra_map_mul_hahn_series_eq_smul]

def equiv_of_related_curves {C C' : step_function_structure_matrix_step_filtration_foundations ℂ g} {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h : C.matroid_isomorphism C' μ Φ) : C.ring ≃ₐ[ℂ] C'.ring :=
  (Φ.subalgebraMap C.ring).trans (Subalgebra.equivOfEq _ _ h.2)

theorem shift_coeff_relation (cl : conjecture_bundle_reduced_basis_valuation) {C C' : step_function_structure_matrix_step_filtration_foundations ℂ g} (hC' : C'.good_hypotheses) {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩}
    (h : C.matroid_isomorphism C' μ Φ) {φ : C.ring} (hφ : leading_term_at_k k φ.1) : ∃ φ' : C'.ring,
      φ'.1 = shift C' k (twisted_coeff Φ μ k φ.1) ∧ equiv_of_related_curves h φ = (μ : ℂ)⁻¹ ^ k • φ' := by
  refine ⟨(μ : ℂ) ^ k • equiv_of_related_curves h φ, ?_,
    by rw [smul_smul, ← mul_pow, inv_mul_cancel₀ μ.ne_zero, one_pow, one_smul]⟩
  have frame_derivative_formula : ((μ : ℂ) ^ k • equiv_of_related_curves h φ : C'.ring).1 = (μ : ℂ) ^ k • Φ φ.1 := subalgebra_smul_coe_hahn_series _ _
  obtain ⟨h₁, h₂⟩ := h.1 (-k) φ.1 hφ.2
  have h₃ := (cl g ℂ C' hC').2.1 _ ((μ : ℂ) ^ k • equiv_of_related_curves h φ).2 k (frame_derivative_formula ▸ pole_bound_property.smul _ h₁)
  rw [h₃, frame_derivative_formula, Finset.sum_range_succ, Finset.sum_range, add_comm, HahnSeries.coeff_smul, h₂, hφ.1]
  simp [shift, twisted_coeff]

theorem integrally_closed_invariant {C C' : step_function_structure_matrix_step_filtration_foundations ℂ g} {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h : C.matroid_isomorphism C' μ Φ) :
    IsIntegrallyClosed C.ring ↔ IsIntegrallyClosed C'.ring := by
  have e := (equiv_of_related_curves h).toRingEquiv
  exact ⟨fun _ => .of_equiv e, fun _ => .of_equiv e.symm⟩

theorem shift_compatibility_discriminant_fiber_algebra.smoothness_transfer_discriminant_fiber_algebra (cl : conjecture_bundle_reduced_basis_valuation) (sc : laurent_series_twist) {C C' : step_function_structure_matrix_step_filtration_foundations ℂ g} (hC : C.good_hypotheses) (hC' : C'.good_hypotheses)
    {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h : C.matroid_isomorphism C' μ Φ) (hk : 0 < k) (hg : 2 * g ≤ k) {a : Fin k → ℂ}
    {a' : Fin (k + 1) → ℂ} {u : integral_data k d} (hu : shift_compatibility_discriminant_fiber_algebra C' (twisted_coeff Φ μ k (shift C k a))
      (twisted_coeff Φ μ (k + 1) (shift C (k + 1) a')) u) : shift_compatibility_discriminant_fiber_algebra C a a' (u.loc_scale (μ : ℂ)⁻¹) := by
  intro φ f hφ hf
  have h_max_ideal_prop : leading_term_at_k k φ.1 := hφ ▸ (cl.existence_shifted_curve hC hg a).elim fun _ h => h.1 ▸ h.2
  have hfm : leading_term_at_k (k + 1) f.1 := hf ▸ (cl.existence_shifted_curve hC (hg.trans k.le_succ) a').elim fun _ h => h.1 ▸ h.2
  obtain ⟨φ', hφ', h_phi_compat⟩ := shift_coeff_relation cl hC' h h_max_ideal_prop
  obtain ⟨f', hf', eval_shifted⟩ := shift_coeff_relation cl hC' h hfm
  exact (sc k d _ u (inv_ne_zero μ.ne_zero) hk).2.2 _ _ (equiv_of_related_curves h) φ f φ' f' h_max_ideal_prop hfm h_phi_compat eval_shifted
    (hu φ' f' (hφ ▸ hφ') (hf ▸ hf'))

theorem twisted_coeff_continuous {O : Set ℂ} {C : ℂ → step_function_structure_matrix_step_filtration_foundations ℂ g} {Φ : ℂ → ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} {μ : ℂ → ℂ}
    (hΦ : ∀ j l, ContinuousOn (fun s => (Φ s ((C s).f j)).coeff l) O) (hμ : ContinuousOn μ O) (a : Fin k → ℂ)
    (j : Fin k) : ContinuousOn (fun s => twisted_coeff (Φ s) (μ s) k (shift (C s) k a) j) O := by
  simp only [twisted_coeff, shift, map_add, map_sum, alg_equiv_smul, HahnSeries.coeff_add, HahnSeries.coeff_sum,
    HahnSeries.coeff_smul]
  exact (hμ.pow k).mul ((hΦ _ _).add (continuousOn_finsetSum _ fun i _ => (hΦ i _).const_smul (a i)))

end bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
