import Proofs.pigeonhole_stabilized_subgroup

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra
open Matrix Complex matrix_quadratic_form_bounds Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

namespace N
theorem lt_def_2 (b : frobenius_lift_theta_axioms_bundle) {M : ℕ} (M0 : 0 < M) {𝒯 : Finset (Finset (separating_model_data g M))} (graded_alg_hom_iterated : main_structural_conditions_theta_series_lie_algebra g r M 𝒯) {W : Set (triplet_structure (g + r))}
    (hW : W ⊆ extended_siegel_domain g r) (g₁ r₁ : ℕ) : ∃ (M' δ : ℕ) (β : Type) (_ : Fintype β), 0 < M' ∧ ∀ s ∈ extended_siegel_domain g₁ r₁,
      ∃ f : β → MvPolynomial (coefficient_sum_type (g₁ + g) (r₁ + r) M') ℂ, (∀ k, (f k).totalDegree ≤ δ) ∧
        (∀ T ∈ W, ∀ k, eval (co M' (combine_integrals s T)) (f k) = 0) ∧ ∀ s' ∈ extended_siegel_domain g₁ r₁, ∀ T ∈ extended_siegel_domain g r,
          (∀ k, eval (co M' (combine_integrals s' T)) (f k) = 0) → (∃ γ : multiplicative_submultiplicative (g₁ + r₁), multiplicative_action_instance γ.1 s = s') ∧
            ∀ P k, P.IsHomogeneous k → (∀ T ∈ W, eval (co M T) P = 0) → eval (co M T) P = 0 := by
  obtain ⟨M₁, m0, h⟩ := b.base_data_prop g₁
  obtain ⟨c₁, h_main_conditions, hg⟩ := h (M * M₁) (Nat.mul_pos M0 m0) (dvd_mul_left _ _)
  have apply_bound := b.ps_val_galois g₁ r₁ _ _ _ hg
  obtain ⟨π₁, π₂, e, trace_zero_sl2_subalgebra⟩ := (b.hB1 g r).2 g₁ r₁ (M * M₁)
  have : Nonempty (coefficient_sum_type (g₁ + g) (r₁ + r) (M * M₁)) := ⟨(none, fun _ => ⟨0, Nat.mul_pos M0 m0⟩)⟩
  choose! κ hκ using fun (k₁ : coefficient_sum_type g₁ r₁ (M * M₁)) (k : coefficient_sum_type g r M) (h : k₁.1 = none ∨ k.1 = none) => show ∃ k',
      ∀ s ∈ extended_siegel_domain g₁ r₁, ∀ T ∈ extended_siegel_domain g r, co (M * M₁) (combine_integrals s T) k' = co (M * M₁) s k₁ * co M T k from
    (trace_zero_sl2_subalgebra k₁ (k.1, fun i => ⟨k.2 i * M₁, Nat.mul_lt_mul_of_pos_right (k.2 i).2 m0⟩) h).imp fun k' a s hs T hT => by
      rw [e s hs T hT, a.1, a.2]
      simp [co, mul_div_mul_right _ _ (Nat.cast_ne_zero.2 m0.ne' : (M₁ : ℚ) ≠ 0)]
  obtain ⟨Ps, p1, p2⟩ := finite_homogeneous_polynomial_vanishing (co M) W
  obtain ⟨δ, hδ⟩ := Finite.exists_le fun P : Ps => P.1.totalDegree
  have q : ∀ c s, s ∈ extended_siegel_domain g₁ r₁ → ∀ T ∈ extended_siegel_domain g r, ∀ P : Ps, ∃ n : ℕ, eval (co (M * M₁) (combine_integrals s T)) (rename (κ (none, c)) P.1) =
      co (M * M₁) s (none, c) ^ n * eval (co M T) P.1 := fun c s hs T hT P => (p1 _ P.2).1.imp fun n h => by
    rw [eval_rename, ← hom_preserves_smul h]
    exact congrArg (eval · _) (funext fun k => hκ _ _ (.inl rfl) s hs T hT)
  refine ⟨M * M₁, δ + 1, separating_model_data g₁ (M * M₁) × Ps ⊕ separating_model_data g M × coefficient_sum_type g₁ r₁ (M * M₁) × coefficient_sum_type g₁ r₁ (M * M₁), inferInstance,
    Nat.mul_pos M0 m0, fun s hs => ⟨Sum.elim (fun k => rename (κ (none, k.1)) k.2.1) fun k =>
      C (co _ s k.2.2) * X (κ k.2.1 (none, k.1)) - C (co _ s k.2.1) * X (κ k.2.2 (none, k.1)), Sum.rec (fun k =>
        (totalDegree_rename_le _ _).trans ((hδ _).trans le_self_add)) fun k => (((isHomogeneous_X ℂ _).C_mul _).sub
          ((isHomogeneous_X ℂ _).C_mul _)).totalDegree_le.trans le_add_self, fun T hT => Sum.rec (fun k =>
      (q k.1 s hs T (hW hT) k.2).elim fun n h => h.trans (by rw [(p1 _ k.2.2).2 T hT, mul_zero])) fun k => by
        simp [hκ _ (none, k.1) (.inr rfl) s hs T (hW hT), mul_left_comm], fun s' hs' T hT h => ?_⟩⟩
  obtain ⟨⟨c, h1⟩, ⟨c', h2⟩, c'', h3⟩ := And.intro ((apply_bound.off s hs).2 none) (And.intro ((apply_bound.off s' hs').2 none)
    ((graded_alg_hom_iterated.off T hT).2 none))
  have h4 : ∀ k, co (M * M₁) s' k = co _ s' (none, c) / co _ s (none, c) * co _ s k := fun k => by
    have := h (.inr (c'', k, (none, c)))
    simp only [Sum.elim_inr, map_sub, map_mul, eval_C, eval_X, hκ _ (none, c'') (.inr rfl) s' hs' T hT] at this
    field_simp
    exact mul_right_cancel₀ h3 (by linear_combination this)
  exact ⟨(apply_bound.sep s hs s' hs' ⟨_, left_ne_zero_of_mul (h4 _ ▸ h2), funext h4⟩).imp fun γ a => a.2.symm, p2 _ fun P hP =>
    (q c' s' hs' T hT ⟨P, hP⟩).elim fun n a => (mul_eq_zero.1 (a.symm.trans (h (.inl (c', ⟨P, hP⟩))))).resolve_left
      (pow_ne_zero _ h2)⟩

end N
end theta_series_lie_algebra
