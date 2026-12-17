import Proofs.derivations_transcendence
import Proofs.transcendental_relative_rank
import Proofs.transcendence_degree_ideal
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace reduction_valuation_roth
open MvPolynomial IntermediateField Filter E291425 ENNReal
noncomputable section
variable {S : graded_system dual_algebraic_closure_Q} {Ω : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω]
namespace differential_structure
variable (T : differential_structure S Ω) {u n m : ℕ}
theorem iterate_commutes_with_alg_hom_tower_derivations {K L : Type} [Field K] [Field L] [Algebra dual_algebraic_closure_Q K] [Algebra dual_algebraic_closure_Q L] (φ : K →ₐ[dual_algebraic_closure_Q] L) (J : ℕ)
    (y : S.ι → K) : S.primrec_fst_of_tuple^[J] (φ ∘ y) = φ ∘ S.primrec_fst_of_tuple^[J] y := by
  induction J with
  | zero => rfl
  | succ J ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact funext fun i => (comp_aeval_apply _ φ _).symm
theorem iterate_shift_identity (u J : ℕ) : S.primrec_fst_of_tuple^[J] (T.w (u + J)) = T.w u := by
  induction J with
  | zero => rfl
  | succ J ih => rw [Function.iterate_succ_apply, ← add_assoc, T.app, ih]
theorem combined_iterate_and_witness {M L : Type} [Field M] [Field L] [Algebra dual_algebraic_closure_Q M] [Algebra dual_algebraic_closure_Q L] (v : M →ₐ[dual_algebraic_closure_Q] Ω) (φ : M →ₐ[dual_algebraic_closure_Q] L)
    {J : ℕ} (y y₀ : S.ι → M) (h1 : v ∘ y = T.w (u + J)) (h0 : v ∘ y₀ = T.w u) :
    S.is_pull_family (φ ∘ y) ∧ S.primrec_fst_of_tuple^[J] (φ ∘ y) = φ ∘ y₀ := by
  constructor
  · intro P hP
    have h : aeval (v ∘ y) P = 0 := by rw [h1]; exact T.on (u + J) hP
    have : aeval y P = 0 := (map_eq_zero v).1 ((comp_aeval_apply y v P).trans h)
    exact (comp_aeval_apply y φ P).symm.trans (by rw [this, map_zero])
  · rw [iterate_commutes_with_alg_hom_tower_derivations]
    congr 1
    refine Function.Injective.comp_left (g := v) v.injective ?_
    show v ∘ _ = v ∘ _
    rw [← iterate_commutes_with_alg_hom_tower_derivations, h1, h0, T.iterate_shift_identity]
theorem relative_finite_rank_bounds (u J : ℕ) : (T.is_real_differentiable u).relfinrank (T.is_real_differentiable (u + J)) = S.d ^ J * (T.Φ u).relfinrank (T.Φ (u + J)) ∧
    0 < (T.is_real_differentiable u).relfinrank (T.is_real_differentiable (u + J)) ∧ (T.is_real_differentiable u).relfinrank (T.is_real_differentiable (u + J)) ≤ S.d ^ (J * S.n) := by
  have h0 : ∀ u, T.s u 0 ≠ 0 := fun u h => by simpa [h] using T.dual u 0 0
  have hle := T.T_monotone_tower_derivations (Nat.le_add_right u J)
  constructor
  · have hc : T.s u 0 / T.s (u + J) 0 ^ (S.d ^ J) ∈ T.Φ (u + J) := by
      have := T.weight_scales_by_degree_power (u := u) (g := T.s u 0) (e := 1) (by simp [divisibility_by_s_power, h0]) J
      rw [divisibility_by_s_power, mul_one] at this
      exact_mod_cast this
    have := reduction_valuation_roth.J.rel_finrank_intermediate_field (T.phi_monotone_le (Nat.le_add_right u J)) (T.tower_transcendental_degree_constant u) (T.tower_transcendental_degree_constant _) _ (T.transcendental_and_sup_eq (u + J)).1 _ hc
      (div_ne_zero (h0 u) (pow_ne_zero _ (h0 _))) (S.d ^ J) (pow_pos (by have := S.two_le; omega) J)
    rwa [div_mul_cancel₀ _ (pow_ne_zero _ (h0 _)), (T.transcendental_and_sup_eq u).2, (T.transcendental_and_sup_eq _).2] at this
  · haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap dual_algebraic_closure_Q Ω).injective
    have e : extendScalars hle = adjoin (T.is_real_differentiable u) (Set.range (T.w (u + J))) := by
      refine le_antisymm (show T.is_real_differentiable (u + J) ≤ (adjoin (T.is_real_differentiable u) (Set.range (T.w (u + J)))).restrictScalars dual_algebraic_closure_Q from
        adjoin_le_iff.2 ?_) (adjoin_le_iff.2 fun x hx => subset_adjoin dual_algebraic_closure_Q _ (.inl hx))
      rintro x (hx | hx)
      · exact subset_adjoin (T.is_real_differentiable u) _ hx
      · exact (adjoin (T.is_real_differentiable u) (Set.range (T.w (u + J)))).algebraMap_mem ⟨x, subset_adjoin dual_algebraic_closure_Q _ (.inr hx)⟩
    rw [relfinrank_eq_finrank_of_le hle, e]
    let z : S.ι → AlgebraicClosure Ω := fun i => algebraMap Ω _ (T.w u i)
    refine (reduction_valuation_roth.J.defect_le_self_pairing (T.w (u + J)) (fun i => ?_) _ (S.fiber_of_relation_finite J z) fun φ => ?_).imp_right
      (·.trans (S.preimage_under_shift_ncard_bound J z))
    · exact (IsAlgebraic.tower_top_of_subalgebra_le (B := (T.is_real_differentiable u).toSubalgebra)
        (Algebra.adjoin_le (by rintro _ ⟨a, rfl⟩; exact T.s_mem_T u a))
        (IsIntegral.isAlgebraic ((T.int_independent_of_index _ u _).1 (T.integer_scaling_existence (u + J) i)))).isIntegral (K := T.is_real_differentiable u)
    · exact (T.combined_iterate_and_witness ((adjoin (T.is_real_differentiable u) (Set.range (T.w (u + J)))).val.restrictScalars dual_algebraic_closure_Q) (φ.restrictScalars dual_algebraic_closure_Q)
        (fun i => ⟨T.w (u + J) i, subset_adjoin _ _ ⟨i, rfl⟩⟩)
        (fun i => algebraMap (T.is_real_differentiable u) _ ⟨T.w u i, subset_adjoin dual_algebraic_closure_Q _ (.inl ⟨i, rfl⟩)⟩) rfl rfl).imp_right
        (·.trans (funext fun i => φ.commutes _))
end differential_structure
end
end reduction_valuation_roth
