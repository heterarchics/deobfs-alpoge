module
public import Proofs.schwarz_lemma_wronskian_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.adjugate_derivation_axiom_system
open bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

namespace alg_closure_valuation_transfer

private theorem aeval_commutes_with_ring_hom_ring_homomorphism_commutes_with_key_constructions {σ K L : Type} [CommRing K] [CommRing L] (f : K →+* L) (v : σ → K)
    (P : MvPolynomial σ ℤ) : MvPolynomial.aeval (f ∘ v) P = f (MvPolynomial.aeval v P) := by
  have h := congrArg (fun ψ => ψ P) (MvPolynomial.comp_aeval (R := ℤ) v f.toIntAlgHom)
  change MvPolynomial.aeval (fun i => f (v i)) P = _
  simpa using h.symm

theorem interpolation_ring_hom_equiv {τ K L : Type} [CommRing K] [CommRing L] (f : K →+* L) (hf : Function.Injective f)
    (g : ℕ) (y : τ → K) (x : K) : bounded_dependence_with_constant g (f ∘ y) (f x) ↔ bounded_dependence_with_constant g y x := by
  have boolean_component_weight : (fun o : Option τ => o.elim (f x) (f ∘ y)) = f ∘ fun o : Option τ => o.elim x y := by
    funext o; cases o <;> rfl
  unfold bounded_dependence_with_constant has_small_degree_annihilator
  simp only [boolean_component_weight, aeval_commutes_with_ring_hom_ring_homomorphism_commutes_with_key_constructions, map_eq_zero_iff f hf]

theorem jacobian_commutes_with_ring_hom {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] {s : ℕ} (f : K →+* L)
    (D : Fin s → Derivation ℚ K K) (D' : Fin s → Derivation ℚ L L) (hD : ∀ a u, D' a (f u) = f (D a u))
    (u : Fin s → K) : wronskian_determinant_diophantine_approximation_framework_2_2 D' (f ∘ u) = f (wronskian_determinant_diophantine_approximation_framework_2_2 D u) := by
  unfold wronskian_determinant_diophantine_approximation_framework_2_2
  rw [RingHom.map_det]
  congr 1
  ext a i
  simp [hD, map_div₀]

theorem derivation_wronskian_ratio_commutes_with_ring_hom {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] {s : ℕ} (f : K →+* L)
    (D : Fin s → Derivation ℚ K K) (D' : Fin s → Derivation ℚ L L) (hD : ∀ a u, D' a (f u) = f (D a u))
    (τ : Fin s → K) (b : Fin s) (u : K) : derivation_wronskian_ratio_adjugate_derivation_axiom_system D' (f ∘ τ) b (f u) = f (derivation_wronskian_ratio_adjugate_derivation_axiom_system D τ b u) := by
  unfold derivation_wronskian_ratio_adjugate_derivation_axiom_system
  rw [map_div₀, ← jacobian_commutes_with_ring_hom f D D' hD, ← jacobian_commutes_with_ring_hom f D D' hD, Function.comp_update]

end alg_closure_valuation_transfer

open alg_closure_valuation_transfer in
theorem opaque_instance_adjugate_derivation_axiom_system : axiom_b_implication := by
  intro hlift G hbound E g s γ _ c D τ b hc hτ O hO strict hgen x hx hxs
  let ι := algebraMap E.K (AlgebraicClosure E.K)
  let φ : E.K →ₐ[ℚ] AlgebraicClosure E.K := (Algebra.ofId E.K (AlgebraicClosure E.K)).restrictScalars ℚ
  have hι : Function.Injective ι := ι.injective
  let E' : alg_indep_data_algebraic_independence_bounding := ⟨AlgebraicClosure E.K, E.τ, ι ∘ E.y, E.indep.map' (f := φ) hι⟩
  have : IsAlgClosed E'.K := inferInstanceAs (IsAlgClosed (AlgebraicClosure E.K))
  choose D' hD' using fun a => hlift E.K (D a)
  have h_gen_map_commute : gen (ι ∘ c) = (gen c).map φ := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    rfl
  have hmem : ∀ z : gen c, ι z ∈ gen (ι ∘ c) := fun z => by
    rw [h_gen_map_commute]
    exact (IntermediateField.mem_map _).2 ⟨z, z.2, rfl⟩
  let ψ : gen c →+* gen (ι ∘ c) := (ι.comp (algebraMap (gen c) E.K)).codRestrict (gen (ι ∘ c)) hmem
  have hψ : Function.Injective ψ := fun z w h => Subtype.ext (hι (congrArg Subtype.val h))
  have halg : IsAlgebraic (gen (ι ∘ c)) (ι x) := hx.ringHom_of_comp_eq ψ ι hψ (by ext z; rfl)
  have weighted_monomial_function : E'.good_tuple_structure_truncated_gauge_approximation g (ι ∘ c) := ⟨hc.1, hc.2.1, fun l => (interpolation_ring_hom_equiv ι hι g E.y (c l)).2 (hc.2.2 l)⟩
  have det_ratio_eq : wronskian_determinant_diophantine_approximation_framework_2_2 D' (ι ∘ τ) ≠ 0 := by
    rw [jacobian_commutes_with_ring_hom ι D D' hD']
    exact (map_ne_zero ι).2 hτ
  have h_j_bound_2 : ∀ f ∈ gen (ι ∘ c), bounded_dependence_with_constant (G g) E'.y f →
      valuation_integrality_condition_adjugate_derivation_axiom_system O strict (derivation_wronskian_ratio_adjugate_derivation_axiom_system D' (ι ∘ τ) b f) f := by
    intro f hf bilinear_form_sub_left
    rw [h_gen_map_commute] at hf
    obtain ⟨f₀, hf₀, rfl⟩ := (IntermediateField.mem_map _).1 hf
    change bounded_dependence_with_constant _ (ι ∘ E.y) (ι f₀) at bilinear_form_sub_left
    change valuation_integrality_condition_adjugate_derivation_axiom_system O strict (derivation_wronskian_ratio_adjugate_derivation_axiom_system D' (ι ∘ τ) b (ι f₀)) (ι f₀)
    rw [derivation_wronskian_ratio_commutes_with_ring_hom ι D D' hD']
    exact hgen f₀ hf₀ ((interpolation_ring_hom_equiv ι hι _ E.y f₀).1 bilinear_form_sub_left)
  have key := hbound E' O g s γ (ι ∘ c) D' (ι ∘ τ) b hO weighted_monomial_function det_ratio_eq strict h_j_bound_2 (ι x) halg
    ((interpolation_ring_hom_equiv ι hι g E.y x).2 hxs)
  rwa [derivation_wronskian_ratio_commutes_with_ring_hom ι D D' hD'] at key

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.adjugate_derivation_axiom_system
