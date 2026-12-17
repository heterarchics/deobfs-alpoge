import Proofs.bounded_integral_coefficients
import Proofs.gl_lift_degree_bounds

set_option autoImplicit false
noncomputable section
open MvPolynomial Module
namespace derivation_frame_existence
theorem gl_lift_degree_bounds.map_commutes_with_homogeneous_extraction {n d : ℕ} {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : bounded_multi_indices n d → A) : map f (degree_bounded_polynomial x) = degree_bounded_polynomial fun α => f (x α) := by
  simp only [degree_bounded_polynomial, map_sum, map_monomial]
theorem gl_lift_degree_bounds.hom {n d : ℕ} {A : Type} [CommRing A] (x : bounded_multi_indices n d → A) : (degree_bounded_polynomial x).IsHomogeneous d :=
  IsHomogeneous.sum _ _ _ fun α _ => isHomogeneous_monomial _ (gl_lift_degree_bounds.degree_2.1 α.2)
theorem gl_lift_degree_bounds.computable_binary_composition_computable_function_closure_5 (pointwise_subset_of_family_eq : subst_operational_identities) {n d : ℕ} {K Ω F L : Type} [Field K] [Field Ω] [Field F] [Field L] (j : K →+* Ω) (f : F →+* L) (x : bounded_multi_indices n d → K) (y : bounded_multi_indices n d → F) (g : GL (Fin n) Ω)
    (A : Subring Ω) (ψ : A →+* L) (m1 : ∀ a b, g.val a b ∈ A) (rho_inv_mul_eq_one : ∀ a b, (g⁻¹).val a b ∈ A) (h : ∀ α, ∃ m : j (x α) ∈ A, ψ ⟨_, m⟩ = f (y α)) :
    ∃ (G : GL (Fin n) L) (z : subexponential_growth_ultrafilter_limit_independence n → A), ∀ α, (z α : Ω) = (subst g.val (map j (degree_bounded_polynomial x))).coeff α ∧ (subst G.val (map f (degree_bounded_polynomial y))).coeff α = ψ (z α) ∧ (α ∉ bounded_multi_indices n d → z α = 0) := by
  obtain ⟨G, hG⟩ := gl_lift_degree_bounds.r_log_bound A g m1 rho_inv_mul_eq_one
  choose m hm using h
  have e1 := ((pointwise_subset_of_family_eq n A (degree_bounded_polynomial fun α => ⟨_, m α⟩)).2.2.2.2.2.1 _ A.subtype).1 G.val
  have e2 := ((pointwise_subset_of_family_eq n A (degree_bounded_polynomial fun α => ⟨_, m α⟩)).2.2.2.2.2.1 _ ψ).1 G.val
  rw [hG, gl_lift_degree_bounds.map_commutes_with_homogeneous_extraction] at e1
  rw [gl_lift_degree_bounds.map_commutes_with_homogeneous_extraction, funext hm] at e2
  have phi_preserves_sum_condition : (Matrix.GeneralLinearGroup.map ψ G).val = G.val.map ψ := rfl
  refine ⟨Matrix.GeneralLinearGroup.map ψ G, fun α => (subst G.val (degree_bounded_polynomial fun α => (⟨_, m α⟩ : A))).coeff α, fun α => ⟨?_, ?_, fun a => ?_⟩⟩
  · rw [gl_lift_degree_bounds.map_commutes_with_homogeneous_extraction]
    exact (coeff_map A.subtype _ α).symm.trans (congrArg (·.coeff α) e1)
  · rw [phi_preserves_sum_condition, gl_lift_degree_bounds.map_commutes_with_homogeneous_extraction, ← e2, coeff_map]
  · exact ((pointwise_subset_of_family_eq n A _).2.2.1 G.val d (gl_lift_degree_bounds.hom _)).coeff_eq_zero (mt gl_lift_degree_bounds.degree_2.2 a)
theorem gl_lift_degree_bounds.up {L : Type} [Field L] {H H' : ℝ} {x : L} (h : size_bound_class H x) (l : H ≤ H') : size_bound_class H' x :=
  ⟨h.1.imp fun _ b => ⟨b.1, b.2.1.trans l, b.2.2⟩, fun ι => (h.2 ι).trans l⟩
theorem gl_lift_degree_bounds.zero_2 {L : Type} [Field L] : size_bound_class (1 : ℕ) (0 : L) :=
  ⟨⟨1, one_pos, le_rfl, by rw [mul_zero]; exact isIntegral_zero⟩, fun ι => by rw [map_zero, norm_zero]; exact Nat.cast_nonneg _⟩
theorem valuation_subring_germ_compat : subst_operational_identities → ultraproduct_transfer_framework → height_bound_properties_derivation_frame_existence → algebraic_dependence_height_bound_derivation_frame_existence → bivariate_eval_subalgebra := by
  intro pointwise_subset_of_family_eq sp sh sr n d p K _ _ x τ g Q u₀ w gen hw hQ
  obtain ⟨u, r₀, u0, h⟩ := sp K (AlgebraicClosure K) (bounded_multi_indices n d) (Fin p ⊕ (Fin n × Fin n) ⊕ (Fin n × Fin n) ⊕ bounded_multi_indices n d) x
    (Sum.elim (fun a => algebraMap K _ (τ a)) (Sum.elim (fun q => g.val q.1 q.2) (Sum.elim (fun q => (g⁻¹).val q.1 q.2) fun α => algebraMap K _ (aeval τ (Q α).leadingCoeff)⁻¹))) gen
  generalize algebraMap K (AlgebraicClosure K) = j at hQ h
  refine ⟨u, u0, fun r => ?_⟩
  choose c hc using fun α => sr p (r * r₀) (Q α)
  refine ⟨r * r₀ + 1 + ∑ α ∈ bounded_multi_indices n d, c α, fun F _ _ y H hr H1 hy n0 sz => ?_⟩
  rw [map_mul] at n0
  obtain ⟨L, _, _, _, A, ψ, fr, image_in_domain, hP⟩ := h F y hy (left_ne_zero_of_mul n0)
  have fL : finrank ℚ L ≤ r * r₀ := by
    rw [← finrank_mul_finrank ℚ F L, hr]
    exact Nat.mul_le_mul_left _ fr
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Prod.forall, Subtype.forall] at image_in_domain
  obtain ⟨G, z, hz⟩ := gl_lift_degree_bounds.computable_binary_composition_computable_function_closure_5 pointwise_subset_of_family_eq j (algebraMap F L) x y g A ψ image_in_domain.2.1 image_in_domain.2.2.1 fun α => by
    have := hP (X α)
    rwa [aeval_X, aeval_X] at this
  refine ⟨L, inferInstance, inferInstance, inferInstance, G, fL.trans ((Nat.le_succ _).trans (Nat.le_add_right _ _)), fun α => ?_⟩
  rw [(hz α).2.1]
  by_cases a : α ∈ bounded_multi_indices n d
  · have k := gl_lift_degree_bounds.index_type_constructor j (algebraMap F L) ψ hw (right_ne_zero_of_mul n0) image_in_domain.1 hP (z α) (hQ α).1 (image_in_domain.2.2.2 α a) (by
      rw [(hz α).1]
      exact (hQ α).2)
    exact gl_lift_degree_bounds.up (hc α L (fun i => algebraMap F L (aeval y (w i) / aeval y u₀)) (ψ (z α)) H fL H1 (fun i => ((sh F _).2.2 L H).1.2 (sz i)) k.1 k.2)
      (gl_lift_degree_bounds.mono H1 ((Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) a).trans (Nat.le_add_left _ (r * r₀ + 1))))
  · rw [(hz α).2.2 a, map_zero]
    exact gl_lift_degree_bounds.up gl_lift_degree_bounds.zero_2 (gl_lift_degree_bounds.one_2 H1 ((Nat.le_add_left 1 (r * r₀)).trans (Nat.le_add_right _ (∑ α ∈ bounded_multi_indices n d, c α))))
end derivation_frame_existence
