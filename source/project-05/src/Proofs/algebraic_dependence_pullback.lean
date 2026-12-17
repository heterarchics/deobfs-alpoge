module
public import Proofs.valuation_height_bound_2
import Proofs.mv_polynomial_l1_norm_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.derivation_basis_and_linear_systems
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

theorem aeval_ring_hom_commute_polynomial_size_bounds {σ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (w : σ → A)
    (H : MvPolynomial σ ℤ) : aeval (fun i => φ (w i)) H = φ (aeval w H) := by
  simp only [aeval_def]
  rw [eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

theorem algebraic_dependence_injective_pullback {τ A B : Type} [CommRing A] [CommRing B] {φ : A →+* B}
    (hφ : Function.Injective φ) {y : τ → A} {x : A} {g : ℕ} (h : bounded_dependence_with_constant g (fun t => φ (y t)) (φ x)) :
    bounded_dependence_with_constant g y x := by
  obtain ⟨H, h_alg_indep_apply, h_second_component_16, hH⟩ := h
  refine ⟨H, h_alg_indep_apply, h_second_component_16, hφ ?_⟩
  rw [map_zero, ← aeval_ring_hom_commute_polynomial_size_bounds, ← hH]
  refine congrArg (fun v => aeval v H) (funext fun o => ?_)
  cases o <;> rfl

theorem approx_bound_unit_implies {τ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {x : A} {g : ℕ}
    (h : bounded_algebraic_dependence g fun _ : Unit => x) (y : τ → B) : bounded_dependence_with_constant g y (φ x) := by
  obtain ⟨H, h_alg_indep_apply, h_second_component_16, hH⟩ := h
  refine ⟨rename (fun _ => none) H, fun h0 => h_alg_indep_apply (rename_injective _ (fun _ _ _ => rfl)
    (h0.trans (map_zero _).symm)), h_second_component_16.rename _, ?_⟩
  rw [aeval_rename]
  have h1 := aeval_ring_hom_commute_polynomial_size_bounds φ (fun _ : Unit => x) H
  rw [hH, map_zero] at h1
  exact h1

theorem singleton_element {τ K : Type} [CommRing K] (y : τ → K) (i : τ) : bounded_dependence_with_constant 2 y (y i) := by
  refine ⟨X none - X (some i), fun h => ?_, (poly_variable_degree_bound _).sub_2 (poly_variable_degree_bound _), by simp⟩
  have h1 := congrArg (MvPolynomial.eval fun o : Option τ => if o = none then (1 : ℤ) else 0) h
  simp at h1

theorem invariant_under_equiv_aeval_homogeneous_invariance {τ τ' K : Type} [CommRing K] (e : τ ≃ τ') {y : τ' → K} {a : K} {g : ℕ}
    (h : bounded_dependence_with_constant g y a) : bounded_dependence_with_constant g (y ∘ e) a := by
  obtain ⟨H, h_alg_indep_apply, h_second_component_16, hH⟩ := h
  refine ⟨rename (Option.map e.symm) H, fun h0 => h_alg_indep_apply ?_, h_second_component_16.rename _, ?_⟩
  · exact rename_injective _ (Option.map_injective e.symm.injective) (h0.trans (map_zero _).symm)
  · rw [aeval_rename]
    refine (congrArg (fun v => aeval v H) ?_).trans hH
    funext o
    cases o <;> simp

theorem adjoin_full_if_image_adjoin_full {F L E ι : Type} [Field F] [Field L] [Field E] [Algebra F L] [Algebra F E]
    (v : L →ₐ[F] E) (x : ι → L) (h : ∀ y, v y ∈ IntermediateField.adjoin F (Set.range fun i => v (x i))) :
    IntermediateField.adjoin F (Set.range x) = ⊤ := by
  rw [eq_top_iff]
  intro y _
  have hy : v y ∈ (IntermediateField.adjoin F (Set.range x)).map v := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    exact h y
  obtain ⟨z, hz, hzy⟩ := (IntermediateField.mem_map _).1 hy
  rwa [v.toRingHom.injective hzy] at hz

end valuation_height_bounds_4.derivation_height_main.derivation_basis_and_linear_systems
