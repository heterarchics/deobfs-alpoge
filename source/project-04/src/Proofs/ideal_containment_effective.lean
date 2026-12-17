import Proofs.empty_module_15
import Proofs.ideal_valuation_degree_bounds
set_option autoImplicit false
set_option linter.unusedVariables false
open MvPolynomial IntermediateField reduction_valuation_roth E291425 bounded_ackermann_dependence_framework bounded_polynomial_systems.algebraic_independence_bounding
open Fintype (card)
open scoped ENNReal Classical
noncomputable section
namespace effective_complexity_bounds.K

theorem ideal_membership_field_extension_effective_bounds_proofs {k L σ : Type} [Field k] [Field L] [Algebra k L] (J : Ideal (MvPolynomial σ k))
    (P : MvPolynomial σ k) (h : map (algebraMap k L) P ∈ Ideal.span (map (algebraMap k L) '' (J : Set (MvPolynomial σ k)))) :
    P ∈ J := by
  obtain ⟨l, hl⟩ := (Algebra.linearMap k L).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap k L).injective)
  have hl' : ∀ c : k, l (algebraMap k L c) = c := fun c => LinearMap.congr_fun hl c
  obtain ⟨r, hr⟩ : ∃ r : MvPolynomial σ L → MvPolynomial σ k, ∀ f m, (r f).coeff m = l (f.coeff m) := by
    refine ⟨fun f => ∑ m ∈ f.support, monomial m (l (f.coeff m)), fun f m => ?_⟩
    simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq']
    split_ifs with hm
    · rfl
    · rw [notMem_support_iff.1 hm, map_zero]
  have bound_add_diophantine_approximation_bounds_7 : ∀ f f', r (f + f') = r f + r f' := fun f f' => MvPolynomial.ext _ _ fun m => by
    simp [hr]
  have hmul : ∀ a Q, r (a * map (algebraMap k L) Q) = r a * Q := fun a Q => MvPolynomial.ext _ _ fun m => by
    rw [hr, coeff_mul, coeff_mul, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [coeff_map, hr, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  have key : ∀ f ∈ Ideal.span (map (algebraMap k L) '' (J : Set (MvPolynomial σ k))), ∀ a, r (a * f) ∈ J := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨Q, hQ, rfl⟩ := hf
      intro a
      rw [hmul]; exact J.mul_mem_left _ hQ
    | zero =>
      intro a
      have := hmul a 0
      rw [map_zero, mul_zero (r a)] at this
      rw [this]; exact J.zero_mem
    | add f f' _ _ h1 h2 => intro a; rw [mul_add, bound_add_diophantine_approximation_bounds_7]; exact J.add_mem (h1 a) (h2 a)
    | smul b f _ h1 => intro a; rw [smul_eq_mul, ← mul_assoc]; exact h1 _
  have e : r (1 * map (algebraMap k L) P) = P := MvPolynomial.ext _ _ fun m => by rw [hr, one_mul, coeff_map, hl']
  exact e ▸ key _ h 1

theorem effective_vanishing_implies_prime_containment (hI : effective_vanishing_ideal) (hB : height_reduction_statement) : property_closed_under_supremum := by
  intro K σ κ _ _ _ _ g hg S z hS hz
  obtain ⟨L, _, _, hL, _, _, hU, -⟩ := hB dual_algebraic_closure_Q K
  let f : K →ₐ[dual_algebraic_closure_Q] L := IsScalarTower.toAlgHom dual_algebraic_closure_Q K L
  have hf : ∀ P : MvPolynomial σ dual_algebraic_closure_Q, aeval (f ∘ z) P = 0 → aeval z P = 0 := fun P h => by
    rw [show aeval (f ∘ z) P = f (aeval z P) from (comp_aeval_apply z f P).symm] at h
    exact (map_eq_zero_iff f f.injective).1 h
  have hD : set_closed_under_vanishing_equivalence (g + 1) {x : Empty ⊕ σ → L | cost_structure g (x ∘ Sum.inr) z} := by
    intro x x' s hx
    refine cost_structure.trans (fun P p => ?_) hx
    have := s (rename Sum.inr P) ((p.mono (Nat.le_succ g)).multi_poly_index_map (by omega) Sum.inr_injective)
    rw [aeval_rename, aeval_rename] at this
    exact this.symm
  obtain ⟨-, h1⟩ := (hI L σ Empty (g + 1) (by simp; omega) hL).1 _ Empty.elim hU hD
  have hp : (RingHom.ker (aeval (R := L) (f ∘ z))).IsPrime := RingHom.ker_isPrime _
  obtain ⟨q, hq, hqz⟩ := Ideal.exists_minimalPrimes_le (J := RingHom.ker (aeval (R := L) (f ∘ z)))
    (I := vanishingIdeal L {x : σ → L | Sum.elim Empty.elim x ∈ {x : Empty ⊕ σ → L | cost_structure g (x ∘ Sum.inr) z}})
    fun P hP => (mem_vanishingIdeal_iff.1 hP) (f ∘ z) (cost_structure.map f z).symm
  have h_deformation := (h1 q (Set.mem_insert_of_mem _ hq)).2 inferInstance
  have hqp : q.IsPrime := hq.1.1
  have hle : q.comap (map (algebraMap dual_algebraic_closure_Q L)) ≤ witt_ideal dual_algebraic_closure_Q z := fun P hP => by
    have h := RingHom.mem_ker.1 (hqz hP)
    rw [aeval_map_algebraMap] at h
    exact hf P h
  refine ⟨q.comap (map (algebraMap dual_algebraic_closure_Q L)), Ideal.comap_isPrime _ _, ?_, hle, fun z' hz' => hS z z' (fun P p => ⟨fun h => ?_, fun h => ?_⟩) hz⟩
  · refine ideal_generated_by_bounded_degree_elements_effective_complexity_bounds.mono (g := U 15 (g + 1)) ?_ (lie_ideal_dimension_bounds (b := 1) (le_trans (by omega) (U_succ_lower_bound 0 g)))
    refine le_antisymm (fun P hP => ideal_membership_field_extension_effective_bounds_proofs (L := L) _ P ?_) (Ideal.span_le.2 fun _ p => p.1)
    refine Ideal.span_mono ?_ (h_deformation.le hP)
    rintro _ ⟨hm, Q, hQ, rfl⟩
    exact ⟨Q, Ideal.subset_span ⟨hm, hQ⟩, rfl⟩
  · refine hz'.1 (hq.1.2 (mem_vanishingIdeal_iff.2 fun x hx => ?_))
    rw [aeval_map_algebraMap]
    exact (hx P p).2 h
  · exact hle (hz'.2 P p h)

end effective_complexity_bounds.K
