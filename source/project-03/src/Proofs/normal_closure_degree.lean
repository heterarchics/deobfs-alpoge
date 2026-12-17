import Proofs.galois_stabilizer_p_adic

namespace galois_stabilizer_arithmetic.padic_norm_roots_of_unity

open NumberField Module IntermediateField

theorem normal_closure_degree_bound_padic_norm_bounds_and_embeddings (k : Type) [Field k] [NumberField k] :
    finrank ℚ (normalClosure ℚ k algebraic_closure_Q_galois_stabilizer_arithmetic) ≤ finrank ℚ k ^ finrank ℚ k := by
  classical
  have key : ∀ s : Finset (k →ₐ[ℚ] algebraic_closure_Q_galois_stabilizer_arithmetic),
      finrank ℚ (⨆ f ∈ s, f.fieldRange : intermediate_field_Q_galois_stabilizer_arithmetic) ≤ finrank ℚ k ^ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [show (⨆ f ∈ (∅ : Finset (k →ₐ[ℚ] algebraic_closure_Q_galois_stabilizer_arithmetic)), f.fieldRange : intermediate_field_Q_galois_stabilizer_arithmetic) = ⊥ by simp]
      simp
    | insert f s hf ih =>
      rw [Finset.iSup_insert, Finset.card_insert_of_notMem hf, pow_succ']
      refine (finrank_sup_le _ _).trans (Nat.mul_le_mul (le_of_eq ?_) ih)
      exact (AlgEquiv.ofInjectiveField f).toLinearEquiv.finrank_eq.symm
  have := key Finset.univ
  rw [Finset.card_univ, AlgHom.card] at this
  rwa [show normalClosure ℚ k algebraic_closure_Q_galois_stabilizer_arithmetic = ⨆ f ∈ (Finset.univ : Finset (k →ₐ[ℚ] algebraic_closure_Q_galois_stabilizer_arithmetic)), f.fieldRange by
    simp [normalClosure_def]]

end galois_stabilizer_arithmetic.padic_norm_roots_of_unity
