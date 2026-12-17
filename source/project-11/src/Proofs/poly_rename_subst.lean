import Proofs.bad_set_cardinality_bound

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.matrix_word_data
open bounded_height_framework MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding witt_vector_height_assembly.step_finite_decomposition

private theorem degree_preserved_under_rename_bounded_height_main_theorem {σ τ : Type} {f : σ → τ}
    (hf : Function.Injective f) {g : ℕ}
    {P : MvPolynomial σ ℤ} (h : main_estimates_and_descent g P) : main_estimates_and_descent g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simpa only [coeff_rename_mapDomain f hf] using h.2

private theorem subst_rename_commute_bounded_height_main_theorem {σ γ γ' : Type} {r : ℕ} (c : γ → ℚ) (c' : γ' → ℚ)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    height_bound_framework_3.recursive_height_bound_chain.subst (Sum.elim c c') (rename (Sum.map Sum.inl (Sum.inl : σ → σ ⊕ Fin r))
        P) =
      rename Sum.inl (height_bound_framework_3.recursive_height_bound_chain.subst c P) := by
  simp only [height_bound_framework_3.recursive_height_bound_chain.subst, aeval_rename]
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => rcases i with k | l <;> simp [hp]

private theorem subst_rename_inl_identity {ι γ γ' : Type} (c : γ → ℚ) (c' : γ' → ℚ)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    height_bound_framework_3.recursive_height_bound_chain.subst (Sum.elim c c') (rename (Sum.map Sum.inl id) P) =
        height_bound_framework_3.recursive_height_bound_chain.subst c P := by
  have h : (Sum.elim (fun k => C (Sum.elim c c' k)) X ∘ Sum.map Sum.inl id : γ ⊕ ι →
      MvPolynomial ι ℚ) = Sum.elim (fun k => C (c k)) X := by
    funext i
    rcases i with k | l <;> rfl
  simp only [height_bound_framework_3.recursive_height_bound_chain.subst, aeval_rename, h]

private theorem subst_then_aeval_eq_eval {γ ι : Type} (c : γ → ℚ) (x : ι → ℚ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (height_bound_framework_3.recursive_height_bound_chain.subst c P) = mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x P := by
  have h : ((aeval x).toRingHom.comp (aeval (Sum.elim (fun k => C (c k)) X)).toRingHom :
      MvPolynomial (γ ⊕ ι) ℤ →+* ℚ) = mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [mv_polynomial_eval_hom_multivariate_polynomial_homogeneous]
    · rintro (k | l) <;> simp [mv_polynomial_eval_hom_multivariate_polynomial_homogeneous]
  exact RingHom.congr_fun h P

private theorem pderiv_rename_inl_is_zero {σ ν : Type} (Q : MvPolynomial σ ℚ) (j : ν) :
    pderiv (Sum.inr j : σ ⊕ ν) (rename Sum.inl Q) = 0 := by
  classical
  apply pderiv_eq_zero_of_notMem_vars
  intro h
  obtain ⟨k, -, hk⟩ := Finset.mem_image.1 (vars_rename _ _ h)
  exact Sum.inl_ne_inr hk

theorem lattice_solution_property_result : lattice_solution_property := by
  intro σ γ' _ _ r g 𝓛 c' x V A hS hA
  classical
  have hF : ∀ l, height_bound_framework_3.recursive_height_bound_chain.subst (Sum.elim 𝓛.c c') (extended_polynomial_rename 𝓛 γ' (.inl l)) =
      rename Sum.inl (height_bound_framework_3.recursive_height_bound_chain.subst 𝓛.c (𝓛.R l)) :=
    fun l => subst_rename_commute_bounded_height_main_theorem 𝓛.c c' (𝓛.R l)
  have hG : ∀ i, height_bound_framework_3.recursive_height_bound_chain.subst (Sum.elim 𝓛.c c') (extended_polynomial_rename 𝓛 γ' (.inr i)) =
      height_bound_framework_3.recursive_height_bound_chain.subst 𝓛.c (𝓛.ρ i) :=
    fun i => subst_rename_inl_identity 𝓛.c c' (𝓛.ρ i)
  have hT : ∀ l, Sum.inl l ∈ Finset.univ.map (𝓛.e.trans (Function.Embedding.inl (β := Fin r))) ↔
      l ∈ Finset.univ.map 𝓛.e := by
    intro l; simp [Finset.mem_map]
  have hT' : ∀ i, Sum.inr i ∉ Finset.univ.map
      (𝓛.e.trans (Function.Embedding.inl (β := Fin r))) := by
    intro i; simp [Finset.mem_map]
  refine ⟨?_, ?_, ?_⟩
  · rintro (l | i)
    · exact degree_preserved_under_rename_bounded_height_main_theorem (Sum.map_injective.2 ⟨Sum.inl_injective, Sum.inl_injective⟩)
          (hS.2.1 l)
    · exact degree_preserved_under_rename_bounded_height_main_theorem (Sum.map_injective.2
          ⟨Sum.inl_injective, Function.injective_id⟩)
        (hS.2.2 i)
  · rintro (l | i) hi <;> dsimp only
    · rw [hF, aeval_rename]
      exact hA.etale.1 l fun h => hi ((hT l).2 h)
    · rw [hG, subst_then_aeval_eq_eval]
      exact hA.zero i
  · intro v boolean_component_weight hsum
    have h1 : v ∘ Sum.inl = 0 := by
      apply hA.etale.2
      · intro l hl
        exact boolean_component_weight _ ((hT l).2 hl)
      · intro l hl
        dsimp only
        have := hsum (.inl l) fun h => hl ((hT l).1 h)
        dsimp only at this
        rw [hF, Fintype.sum_sum_type] at this
        simpa [pderiv_rename Sum.inl_injective, aeval_rename, pderiv_rename_inl_is_zero] using this
    have h2 : v ∘ Sum.inr = 0 := by
      have det_bound_divisibility := hA.h_det_ne_zero_2
      rw [jacobian_matrix_outside_set, AlgHom.map_det] at det_bound_divisibility
      by_contra kernel_nonzero
      refine det_bound_divisibility (Matrix.exists_mulVec_eq_zero_iff.1 ⟨_, kernel_nonzero, ?_⟩)
      funext i
      have := hsum (.inr i) (hT' i)
      dsimp only at this
      rw [hG, Fintype.sum_sum_type] at this
      simpa [Matrix.mulVec, dotProduct, mul_comm, show ∀ l, v (.inl l) = 0 from congrFun h1]
          using this
    funext l
    rcases l with l | j
    · exact congrFun h1 l
    · exact congrFun h2 j

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.matrix_word_data
