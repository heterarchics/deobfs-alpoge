import Proofs.analytic_ideal_saturation
import Proofs.homogeneous_valuation_transfer

set_option autoImplicit false
noncomputable section
open MvPolynomial Module
namespace ideal_saturation_main_theorems
theorem axiom_equivariance.map_commutes_with_homogeneous_extraction {s n d : ℕ} {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : column_degree_d_exponent_finset s n d → A) : map f (reconstruct_from_coefficients_ideal_saturation_main_theorems x) = reconstruct_from_coefficients_ideal_saturation_main_theorems fun α => f (x α) := by
  simp only [reconstruct_from_coefficients_ideal_saturation_main_theorems, map_sum, map_monomial]
theorem axiom_equivariance.computable_binary_composition_computable_function_closure_5 (pointwise_subset_of_family_eq : polynomial_action_properties) {s n d : ℕ} {K Ω F L : Type} [Field K] [Field Ω] [Field F] [Field L] (j : K →+* Ω) (f : F →+* L) (x : column_degree_d_exponent_finset s n d → K) (y : column_degree_d_exponent_finset s n d → F) (g : GL (Fin n) Ω)
    (A : Subring Ω) (ψ : A →+* L) (m1 : ∀ a b, g.val a b ∈ A) (rho_inv_mul_eq_one : ∀ a b, (g⁻¹).val a b ∈ A) (h : ∀ α, ∃ m : j (x α) ∈ A, ψ ⟨_, m⟩ = f (y α)) :
    ∃ (G : GL (Fin n) L) (z : (tree_node_tree_pullback_submodule s n →₀ ℕ) → A), ∀ α, (z α : Ω) = (matrix_substitution_polynomial g.val (map j (reconstruct_from_coefficients_ideal_saturation_main_theorems x))).coeff α ∧ (matrix_substitution_polynomial G.val (map f (reconstruct_from_coefficients_ideal_saturation_main_theorems y))).coeff α = ψ (z α) ∧ (α ∉ column_degree_d_exponent_finset s n d → z α = 0) := by
  obtain ⟨G, hG⟩ := derivation_frame_existence.gl_lift_degree_bounds.r_log_bound A g m1 rho_inv_mul_eq_one
  choose m hm using h
  obtain ⟨v, ratio_le_sum_cross⟩ : ∃ v : column_degree_d_exponent_finset s n d → A, ∀ α, v α = ⟨_, m α⟩ := ⟨_, fun _ => rfl⟩
  have a1 : map A.subtype (reconstruct_from_coefficients_ideal_saturation_main_theorems v) = map j (reconstruct_from_coefficients_ideal_saturation_main_theorems x) := by
    rw [axiom_equivariance.map_commutes_with_homogeneous_extraction A.subtype v, axiom_equivariance.map_commutes_with_homogeneous_extraction j x]
    exact congrArg reconstruct_from_coefficients_ideal_saturation_main_theorems (funext fun α => congrArg Subtype.val (ratio_le_sum_cross α))
  have a2 : map ψ (reconstruct_from_coefficients_ideal_saturation_main_theorems v) = map f (reconstruct_from_coefficients_ideal_saturation_main_theorems y) := by
    rw [axiom_equivariance.map_commutes_with_homogeneous_extraction ψ v, axiom_equivariance.map_commutes_with_homogeneous_extraction f y]
    exact congrArg reconstruct_from_coefficients_ideal_saturation_main_theorems (funext fun α => (congrArg ψ (ratio_le_sum_cross α)).trans (hm α))
  have e1 := ((pointwise_subset_of_family_eq s n A (reconstruct_from_coefficients_ideal_saturation_main_theorems v)).2.2.2.2.2.1 _ A.subtype).1 G.val
  have e2 := ((pointwise_subset_of_family_eq s n A (reconstruct_from_coefficients_ideal_saturation_main_theorems v)).2.2.2.2.2.1 _ ψ).1 G.val
  have bounded_rational_projection_from_linear_map : (matrix_substitution_polynomial G.val (reconstruct_from_coefficients_ideal_saturation_main_theorems v)).support ⊆ column_degree_d_exponent_finset s n d := ((pointwise_subset_of_family_eq s n A (reconstruct_from_coefficients_ideal_saturation_main_theorems v)).2.2.2.1 d ((pointwise_subset_of_family_eq s n A 0).2.2.2.2.1 d v).1).1 G.val
  obtain ⟨G', phi_preserves_sum_condition⟩ : ∃ G' : GL (Fin n) L, G.val.map ψ = G'.val := ⟨Matrix.GeneralLinearGroup.map ψ G, rfl⟩
  rw [hG, a1] at e1
  rw [phi_preserves_sum_condition, a2] at e2
  generalize matrix_substitution_polynomial G.val (reconstruct_from_coefficients_ideal_saturation_main_theorems v) = P at e1 e2 bounded_rational_projection_from_linear_map
  refine ⟨G', fun α => P.coeff α, fun α => ?_⟩
  rw [← e1, ← e2]
  exact ⟨(coeff_map A.subtype P α).symm, coeff_map ψ P α, fun a => notMem_support_iff.1 fun q => a (bounded_rational_projection_from_linear_map q)⟩
attribute [local irreducible] column_degree_d_exponent_finset matrix_substitution_polynomial reconstruct_from_coefficients_ideal_saturation_main_theorems in
theorem valuation_subring_germ_compat : polynomial_action_properties → derivation_frame_existence.ultraproduct_transfer_framework → derivation_frame_existence.height_bound_properties_derivation_frame_existence → derivation_frame_existence.algebraic_dependence_height_bound_derivation_frame_existence → bivariate_eval_subalgebra := by
  intro pointwise_subset_of_family_eq sp sh sr s n d p K _ _ x τ g Q u₀ w gen hw hQ
  obtain ⟨u, r₀, u0, h⟩ := sp K (AlgebraicClosure K) (column_degree_d_exponent_finset s n d) (Fin p ⊕ (Fin n × Fin n) ⊕ (Fin n × Fin n) ⊕ column_degree_d_exponent_finset s n d) x
    (Sum.elim (fun a => algebraMap K _ (τ a)) (Sum.elim (fun q => g.val q.1 q.2) (Sum.elim (fun q => (g⁻¹).val q.1 q.2) fun α => algebraMap K _ (aeval τ (Q α).leadingCoeff)⁻¹))) gen
  refine ⟨u, u0, fun r => ?_⟩
  choose c hc using fun α => sr p (r * r₀) (Q α)
  refine ⟨r * r₀ + 1 + ∑ α ∈ column_degree_d_exponent_finset s n d, c α, fun F _ _ y H hr H1 hy n0 sz => ?_⟩
  rw [map_mul] at n0
  obtain ⟨L, _, _, _, A, ψ, fr, image_in_domain, hP⟩ := h F y hy (left_ne_zero_of_mul n0)
  have fL : finrank ℚ L ≤ r * r₀ := by
    rw [← finrank_mul_finrank ℚ F L, hr]
    exact Nat.mul_le_mul_left _ fr
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Prod.forall, Subtype.forall] at image_in_domain
  obtain ⟨G, z, hz⟩ := axiom_equivariance.computable_binary_composition_computable_function_closure_5 pointwise_subset_of_family_eq (algebraMap K (AlgebraicClosure K)) (algebraMap F L) x y g A ψ image_in_domain.2.1 image_in_domain.2.2.1 fun α => by
    have := hP (X α)
    rwa [aeval_X, aeval_X] at this
  refine ⟨L, inferInstance, inferInstance, inferInstance, G, fL.trans ((Nat.le_succ _).trans (Nat.le_add_right _ _)), fun α => ?_⟩
  rw [(hz α).2.1]
  by_cases a : α ∈ column_degree_d_exponent_finset s n d
  · have k := derivation_frame_existence.gl_lift_degree_bounds.index_type_constructor (algebraMap K (AlgebraicClosure K)) (algebraMap F L) ψ hw (right_ne_zero_of_mul n0) image_in_domain.1 hP (z α) (hQ α).1 (image_in_domain.2.2.2 α a) (by
      rw [(hz α).1]
      exact (hQ α).2)
    exact derivation_frame_existence.gl_lift_degree_bounds.up (hc α L (fun i => algebraMap F L (aeval y (w i) / aeval y u₀)) (ψ (z α)) H fL H1 (fun i => ((sh F _).2.2 L H).1.2 (sz i)) k.1 k.2)
      (derivation_frame_existence.gl_lift_degree_bounds.mono H1 ((Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) a).trans (Nat.le_add_left _ (r * r₀ + 1))))
  · rw [(hz α).2.2 a, map_zero]
    exact derivation_frame_existence.gl_lift_degree_bounds.up derivation_frame_existence.gl_lift_degree_bounds.zero_2 (derivation_frame_existence.gl_lift_degree_bounds.one_2 H1 ((Nat.le_add_left 1 (r * r₀)).trans (Nat.le_add_right _ (∑ α ∈ column_degree_d_exponent_finset s n d, c α))))
end ideal_saturation_main_theorems
