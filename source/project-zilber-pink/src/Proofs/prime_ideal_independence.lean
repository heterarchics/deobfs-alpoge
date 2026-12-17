module
public import Proofs.gaussian_theta_ideals

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial

private lemma alg_indep_adjoin_zero {ι : Type} {P Q : Ideal (MvPolynomial ι ℂ)} (hPQ : P ≤ Q)
    {n : ℕ} (w : Fin n → MvPolynomial ι ℂ ⧸ P)
    (boolean_component_weight : AlgebraicIndependent ℂ (Ideal.Quotient.factorₐ ℂ hPQ ∘ w))
    (s : Algebra.adjoin ℂ (Set.range w)) (hs : Ideal.Quotient.factorₐ ℂ hPQ (s : _) = 0) :
    s = 0 := by
  obtain ⟨f, hf⟩ : (s : MvPolynomial ι ℂ ⧸ P) ∈ (aeval (R := ℂ) w).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]
    exact s.2
  have rational_in_zmultiples_implies_zero : aeval (Ideal.Quotient.factorₐ ℂ hPQ ∘ w) f = 0 := by
    change aeval (fun i => Ideal.Quotient.factorₐ ℂ hPQ (w i)) f = 0
    rw [← MvPolynomial.comp_aeval_apply, ← hs, ← hf]
    rfl
  have : f = 0 := by
    rw [algebraicIndependent_iff_injective_aeval] at boolean_component_weight
    exact boolean_component_weight (by rw [rational_in_zmultiples_implies_zero, map_zero])
  apply Subtype.ext
  rw [← hf, this, map_zero]
  rfl

theorem prime_ideal_equality_from_independence_gaussian_theta_transformations_3 : prime_ideal_equality_from_independence_gaussian_theta_transformations_2 := by
  intro ι _ P Q n hP _ hPQ ⟨v, boolean_component_weight⟩ hP1
  by_contra kernel_nonzero
  obtain ⟨q, h_mem_3, neg_j_tau_product⟩ : ∃ q ∈ Q, q ∉ P := SetLike.exists_of_lt (lt_of_le_of_ne hPQ kernel_nonzero)
  choose a ha using fun j => Ideal.Quotient.mk_surjective (I := Q) (v j)
  set w : Fin n → MvPolynomial ι ℂ ⧸ P := fun j => Ideal.Quotient.mk P (a j)
  have hφw : Ideal.Quotient.factorₐ ℂ hPQ ∘ w = v := funext fun j => ha j
  have hw : AlgebraicIndependent ℂ w :=
    AlgebraicIndependent.of_comp (Ideal.Quotient.factorₐ ℂ hPQ) (hφw ▸ boolean_component_weight)
  have halg : IsAlgebraic (Algebra.adjoin ℂ (Set.range w)) (Ideal.Quotient.mk P q) := by
    by_contra pred_trace
    have h_alg_independent_2 := (hw.option_iff_transcendental _).mpr pred_trace
    exact hP1 _ (h_alg_independent_2.comp (finSuccEquiv n) (finSuccEquiv n).injective)
  have h_measure_bound : Ideal.Quotient.mk P q ≠ 0 := by
    rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  have hmem : Ideal.Quotient.mk P q ∈ RingHom.ker (Ideal.Quotient.factorₐ ℂ hPQ) := by
    rw [RingHom.mem_ker]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h_mem_3
  apply Ideal.under_ne_bot_of_algebraic_mem h_measure_bound hmem halg
  rw [eq_bot_iff]
  intro s hs
  rw [Ideal.mem_bot]
  exact alg_indep_adjoin_zero hPQ w (hφw ▸ boolean_component_weight) s hs

end bounded_height_framework.gaussian_theta_transformations
