module
public import Proofs.diophantine_approx_bounds_2
public import Proofs.witt_filtration_frobenius

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

theorem eval_coeff_vanishing_mod_p {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι : Type} {n : ℕ}
    (z : ι → ℤ) (ρ : MvPolynomial ι ℤ) (hρ : eval z ρ = 0) {i : ℕ} (hi : i < n) :
    ev K (fun _ : ι => n) (int_to_witt_vector p K z) ((aeval (teichm_ller_lift p (fun _ : ι => n) K) ρ).coeff i) = 0 := by
  set φ : computable_with_exp_bound K (fun _ : ι => n) →+* K := (ev K (fun _ : ι => n) (int_to_witt_vector p K z)).toRingHom with hφ
  set T : WittVector p (computable_with_exp_bound K fun _ : ι => n) →+* TruncatedWittVector p n K :=
    (WittVector.truncate (p := p) n).comp (WittVector.map φ) with hT
  have huni : ∀ l, T (teichm_ller_lift p (fun _ : ι => n) K l) = WittVector.truncate (p := p) n (int_to_witt_vector p K z l) := by
    intro l
    apply TruncatedWittVector.ext
    intro j
    simp only [hT, RingHom.comp_apply, WittVector.coeff_truncate, WittVector.map_coeff, teichm_ller_lift,
      WittVector.coeff_mk, dif_pos j.isLt, hφ, ev]
    exact aeval_X _ _
  have key : T (aeval (teichm_ller_lift p (fun _ : ι => n) K) ρ) = 0 := by
    rw [frobenius_twist_weight_rename.ring_hom_commutes_with_aeval_gaussian_theta_transformations, funext huni, ← frobenius_twist_weight_rename.ring_hom_commutes_with_aeval_gaussian_theta_transformations, frobenius_twist_weight_rename.aeval_witt_eval, hρ, Int.cast_zero,
      map_zero]
  have hc := congrArg (TruncatedWittVector.coeff (⟨i, hi⟩ : Fin n)) key
  simp only [hT, RingHom.comp_apply, WittVector.coeff_truncate, WittVector.map_coeff, hφ,
    AlgHom.coe_toRingHom, TruncatedWittVector.coeff_zero] at hc
  exact hc

theorem alg_hom_preserves_vanishing_diophantine_approximation_bounds_3 {p : ℕ} {K S : Type} [CommRing K] [CommRing S] [Algebra K S] {ι : Type}
    {dep : ι → ℕ} {A : Type} [CommRing A] [Algebra K A] (φ : A →ₐ[K] S) (f : tree_node_tree_pullback_submodule dep → A) (hf : ∀ v, φ (f v) = 0)
    (Q : computable_with_exp_bound K dep) (hQ : Q ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K 1 1) : φ (aeval f Q) = 0 := by
  have h0 : Q.coeff 0 = 0 := by
    by_contra h
    have hmem : (0 : grid_index_type dep) ∈ (Q.support : Set (grid_index_type dep)) := by simpa [MvPolynomial.mem_support_iff] using h
    have := ((mem_restrictSupport_iff K).1 hQ) hmem
    simp only [Set.mem_setOf_eq, field_extension_degree, map_zero] at this
    exact absurd this (by norm_num)
  rw [comp_aeval_apply, show (fun v => φ (f v)) = 0 from funext hf, aeval_zero]
  exact (congrArg (algebraMap K S) h0).trans (map_zero _)

theorem evaluation_vanishing_restatement : evaluation_vanishing_proposition := by
  intro p _ n k R F z P _ hz hP
  set φ := ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) z) with hφ
  have h0 : evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k (map_homogeneous_poly p n R F) ≤ LinearMap.ker φ.toLinearMap := by
    rintro _ ⟨Q, hQ, rfl⟩
    rw [LinearMap.mem_ker]
    exact alg_hom_preserves_vanishing_diophantine_approximation_bounds_3 φ _
      (fun v => eval_coeff_vanishing_mod_p z _ (hz v.1.1) v.2) Q (Submodule.mem_inf.1 hQ).1
  have hle : evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k (map_homogeneous_poly p n R F) *
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k ≤ LinearMap.ker φ.toLinearMap := by
    refine Submodule.mul_le.2 fun a ha b _ => ?_
    have ha' := h0 ha
    rw [LinearMap.mem_ker] at ha' ⊢
    simp only [AlgHom.toLinearMap_apply] at ha' ⊢
    rw [map_mul, ha', zero_mul]
  have := hle hP
  rwa [LinearMap.mem_ker] at this

end bounded_height_framework.diophantine_approximation_bounds_2
