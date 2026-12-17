import Proofs.solution_lifting_property

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main.auxiliary_polynomial_system_height_bound_transcendence
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.four_distinct_indices
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst)
open bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.matrix_word_data
variable {F : Type} [Field F]

private theorem ball_containment_preserved_under_rename {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {g : ℕ}
    {P : MvPolynomial σ ℤ} (h : main_estimates_and_descent g P) : main_estimates_and_descent g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simpa only [coeff_rename_mapDomain f hf] using h.2

private theorem subst_rename_sum_elim_commute_height_bound_main_4 {σ γ γ' : Type} {r : ℕ} (c : γ → F) (c' : γ' → F)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    subst (Sum.elim c c') (rename (Sum.map Sum.inl (Sum.inl : σ → σ ⊕ Fin r)) P) =
      rename Sum.inl (subst c P) := by
  simp only [subst, aeval_rename]
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => rcases i with k | l <;> simp [hp]

private theorem subst_rename_sum_map_inl_id {ι γ γ' : Type} (c : γ → F) (c' : γ' → F) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    subst (Sum.elim c c') (rename (Sum.map Sum.inl id) P) = subst c P := by
  have h : (Sum.elim (fun k => C (Sum.elim c c' k)) X ∘ Sum.map Sum.inl id : γ ⊕ ι → MvPolynomial ι F) =
      Sum.elim (fun k => C (c k)) X := by
    funext i
    rcases i with k | l <;> rfl
  simp only [subst, aeval_rename, h]

private theorem subst_then_aeval_equals_custom_eval {γ ι : Type} (c : γ → F) (x : ι → F) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (subst c P) = ring_hom_from_pq c x P := by
  have h : ((aeval x).toRingHom.comp (aeval (Sum.elim (fun k => C (c k)) X)).toRingHom :
      MvPolynomial (γ ⊕ ι) ℤ →+* F) = ring_hom_from_pq c x := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [ring_hom_from_pq]
    · rintro (k | l) <;> simp [ring_hom_from_pq]
  exact RingHom.congr_fun h P

private theorem pderiv_rename_inl_is_zero {σ ν : Type} (Q : MvPolynomial σ F) (j : ν) :
    pderiv (Sum.inr j : σ ⊕ ν) (rename Sum.inl Q) = 0 := by
  classical
  apply pderiv_eq_zero_of_notMem_vars
  intro h
  obtain ⟨k, -, hk⟩ := Finset.mem_image.1 (vars_rename _ _ h)
  exact Sum.inl_ne_inr hk

theorem tower_specialization_property_holds_height_bound_main_4 : no_common_zero_property := by
  intro σ γ' _ _ r g 𝓛 F _ c₀
    c' x V A hS hA
  classical
  have hF : ∀ l, subst (Sum.elim c₀ c') (extended_polynomial_rename 𝓛 γ' (.inl l)) = rename Sum.inl (subst c₀ (𝓛.R l)) :=
    fun l => subst_rename_sum_elim_commute_height_bound_main_4 c₀ c' (𝓛.R l)
  have hG : ∀ i, subst (Sum.elim c₀ c') (extended_polynomial_rename 𝓛 γ' (.inr i)) = subst c₀ (𝓛.ρ i) :=
    fun i => subst_rename_sum_map_inl_id c₀ c' (𝓛.ρ i)
  have hT : ∀ l, Sum.inl l ∈ Finset.univ.map (𝓛.e.trans (Function.Embedding.inl (β := Fin r))) ↔ l ∈ Finset.univ.map 𝓛.e := by
    intro l; simp [Finset.mem_map]
  have hT' : ∀ i, Sum.inr i ∉ Finset.univ.map (𝓛.e.trans (Function.Embedding.inl (β := Fin r))) := by
    intro i; simp [Finset.mem_map]
  refine ⟨?_, ?_, ?_⟩
  · rintro (l | i)
    · exact ball_containment_preserved_under_rename (Sum.map_injective.2 ⟨Sum.inl_injective, Sum.inl_injective⟩) (hS.2.1 l)
    · exact ball_containment_preserved_under_rename (Sum.map_injective.2 ⟨Sum.inl_injective, Function.injective_id⟩)
        (hS.2.2 i)
  · rintro (l | i) hi <;> dsimp only
    · rw [hF, aeval_rename]
      exact hA.etale.1 l fun h => hi ((hT l).2 h)
    · rw [hG, subst_then_aeval_equals_custom_eval]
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
      have det_bound_divisibility := hA.h_det_ne_zero_12
      rw [wit_jacobian_determinant, AlgHom.map_det] at det_bound_divisibility
      by_contra kernel_nonzero
      refine det_bound_divisibility (Matrix.exists_mulVec_eq_zero_iff.1 ⟨_, kernel_nonzero, ?_⟩)
      funext i
      have := hsum (.inr i) (hT' i)
      dsimp only at this
      rw [hG, Fintype.sum_sum_type] at this
      simpa [Matrix.mulVec, dotProduct, mul_comm, show ∀ l, v (.inl l) = 0 from congrFun h1] using this
    funext l
    rcases l with l | j
    · exact congrFun h1 l
    · exact congrFun h2 j

end bounded_height_framework.field_jacobian_criterion_main.auxiliary_polynomial_system_height_bound_transcendence
