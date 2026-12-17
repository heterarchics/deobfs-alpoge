module
public import Proofs.bounded_kernel_lift_degree

@[expose] public section

noncomputable section

namespace bounded_height_framework.bounded_integral_presentation

open MvPolynomial Matrix

private theorem matrix_vec_mul_map_equiv {k σ μ ι : Type} [Field k] [Fintype ι]
    (φ : MvPolynomial σ k ≃ₐ[k] MvPolynomial σ k) (B : Matrix μ ι (MvPolynomial σ k))
    (x : ι → MvPolynomial σ k) (m : μ) : (B.map φ *ᵥ fun i => φ (x i)) m = φ ((B *ᵥ x) m) := by
  simp [Matrix.mulVec, dotProduct, map_sum]

theorem bounded_kernel_lift_property.total_degree_preservation {k σ μ ι : Type} [Field k] [Fintype ι] {A : Matrix μ ι (MvPolynomial σ k)} {β : ℕ}
    (ψ : MvPolynomial σ k ≃ₐ[k] MvPolynomial σ k) (hψ : ∀ Q, (ψ Q).totalDegree = Q.totalDegree)
    (h : bounded_kernel_lift_property (A.map ψ) β) : bounded_kernel_lift_property A β := by
  have hsymm : ∀ Q, (ψ.symm Q).totalDegree = Q.totalDegree := fun Q => by
    simpa using (hψ (ψ.symm Q)).symm
  have h_rk_apply : (A.map ψ).map ψ.symm = A := by
    ext i j
    simp
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun x hx => ?_, fun x e he => ?_⟩
  · have hx' : A.map ψ *ᵥ (fun i => ψ (x i)) = 0 := by
      funext m
      rw [matrix_vec_mul_map_equiv, hx]
      simp
    have pullback_pos_def_instance : ∀ v ∈ Submodule.span (MvPolynomial σ k)
        {v | A.map ψ *ᵥ v = 0 ∧ ∀ i, (v i).totalDegree ≤ β},
        (fun i => ψ.symm (v i)) ∈
          Submodule.span (MvPolynomial σ k) {v | A *ᵥ v = 0 ∧ ∀ i, (v i).totalDegree ≤ β} := by
      intro v boolean_component_weight
      induction boolean_component_weight using Submodule.span_induction with
      | mem v boolean_component_weight =>
        obtain ⟨hv1, global_presentation_existence_conjecture_trivial⟩ := boolean_component_weight
        apply Submodule.subset_span
        refine ⟨?_, fun i => (hsymm _).trans_le (global_presentation_existence_conjecture_trivial i)⟩
        funext m
        rw [← h_rk_apply, matrix_vec_mul_map_equiv, hv1]
        simp
      | zero =>
        convert Submodule.zero_mem _ using 1
        funext i
        simp
      | add v w _ _ boolean_component_weight hw =>
        convert Submodule.add_mem _ boolean_component_weight hw using 1
        funext i
        simp
      | smul a v _ boolean_component_weight =>
        convert Submodule.smul_mem _ (ψ.symm a) boolean_component_weight using 1
        funext i
        simp
    simpa using pullback_pos_def_instance _ (h1 _ hx')
  · have coroot_commutes_with_other_e : ∀ m, ((A.map ψ *ᵥ fun i => ψ (x i)) m).totalDegree ≤ e := by
      intro m
      rw [matrix_vec_mul_map_equiv, hψ]
      exact he m
    obtain ⟨x', h_x_prime_exists, h_x_exists_3⟩ := h2 _ e coroot_commutes_with_other_e
    refine ⟨fun i => ψ.symm (x' i), ?_, fun i => (hsymm _).trans_le (h_x_exists_3 i)⟩
    funext m
    conv_lhs => rw [← h_rk_apply]
    rw [matrix_vec_mul_map_equiv, h_x_prime_exists, matrix_vec_mul_map_equiv]
    simp

end bounded_height_framework.bounded_integral_presentation
