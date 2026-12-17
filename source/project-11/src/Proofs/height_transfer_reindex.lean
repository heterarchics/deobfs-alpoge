import Proofs.bad_set_cardinality_bound

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.matrix_word_data
open bounded_height_framework MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding witt_vector_height_assembly.step_finite_decomposition witt_vector_height_assembly.hensel_lift_transcendence
open Fintype (card)

namespace evaluation_consistency

private theorem eval_split_vars_eq_aeval {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x P = aeval (Sum.elim c x) P := by
  rw [aeval_def]
  rfl

private def sum_type_reassoc {κ γ' ι Ψ : Type} : κ ⊕ (ι ⊕ Ψ) → ((κ ⊕ γ') ⊕ ι) ⊕ Ψ :=
  Sum.elim (fun k => .inl (.inl (.inl k))) (Sum.elim (fun l => .inl (.inr l)) .inr)

private theorem schmidt_height_transfer (hB : polynomial_l1_norm_height) (hIQ : denominator_clearing_height) {κ γ' ι Ψ Φ S : Type}
    [Fintype Ψ]
    [CommRing S] (F e : ℕ) (supported_by_K_only : κ → ℚ) (c' : γ' → ℚ) (x : ι → ℚ) (cS : κ ⊕ γ' → S) (q : Φ → ℚ)
        (v : Φ → S)
    (co : ι → Φ) (sym : Ψ → Φ) (num den : Ψ → MvPolynomial ((κ ⊕ γ') ⊕ ι) ℤ) (h_q_comp_co : q ∘ co = x)
    (hsym : ∀ f, main_estimates_and_descent e (num f) ∧ main_estimates_and_descent e (den f) ∧ mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (Sum.elim supported_by_K_only c') x (den f) ≠
        0 ∧
      mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (Sum.elim supported_by_K_only c') x (den f) * q (sym f) = mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (Sum.elim supported_by_K_only c') x (num
          f))
    (hunit : ∀ f, IsUnit (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous cS (v ∘ co) (den f)) ∧
      v (sym f) * mv_polynomial_eval_hom_multivariate_polynomial_homogeneous cS (v ∘ co) (den f) = mv_polynomial_eval_hom_multivariate_polynomial_homogeneous cS (v ∘ co) (num f))
    (h_cubic_bound_3 : ∀ h, main_estimates_and_descent (2 * (F + 1) * (card Ψ * e + 1)) h → mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (Sum.elim supported_by_K_only c') x h =
        0 →
      mv_polynomial_eval_hom_multivariate_polynomial_homogeneous cS (v ∘ co) h = 0) :
    algebraic_specialization_preservation F (Sum.elim supported_by_K_only (q ∘ Sum.elim co sym))
        (Sum.elim (cS ∘ Sum.inl) (v ∘ Sum.elim co sym)) := by
  have key := hIQ hB F e ((κ ⊕ γ') ⊕ ι) Ψ ℚ S (Sum.elim (Sum.elim supported_by_K_only c') x)
      (Sum.elim cS (v ∘ co)) num den
    (q ∘ sym) (v ∘ sym) (fun f => ⟨(hsym f).1, (hsym f).2.1⟩)
    (fun f => by
      rw [← eval_split_vars_eq_aeval, ← eval_split_vars_eq_aeval]
      exact ⟨(hsym f).2.2.1, (hsym f).2.2.2⟩)
    (fun f => by
      rw [← eval_split_vars_eq_aeval, ← eval_split_vars_eq_aeval, mul_comm]
      exact hunit f)
    (fun h hb h0 => by
      rw [← eval_split_vars_eq_aeval] at h0 ⊢
      exact h_cubic_bound_3 h hb h0)
  have hy : Sum.elim (Sum.elim (Sum.elim supported_by_K_only c') x) (q ∘ sym) ∘ sum_type_reassoc =
      Sum.elim supported_by_K_only (q ∘ Sum.elim co sym) := by
    funext u
    rcases u with k | l | f
    · rfl
    · exact (congrFun h_q_comp_co l).symm
    · rfl
  have hw : Sum.elim (Sum.elim cS (v ∘ co)) (v ∘ sym) ∘ sum_type_reassoc =
      Sum.elim (cS ∘ Sum.inl) (v ∘ Sum.elim co sym) := by
    funext u
    rcases u with k | l | f <;> rfl
  intro h hb h0
  have hb' : main_estimates_and_descent F (rename (sum_type_reassoc (γ' := γ')) h) :=
    (hB (κ ⊕ (ι ⊕ Ψ)) (((κ ⊕ γ') ⊕ ι) ⊕ Ψ) F F h 0).2.2.2.2.2.2.2.2.2.1 hb _
  have := key _ hb' (by rw [aeval_rename, hy]; exact h0)
  rwa [aeval_rename, hw] at this

private theorem name_x_elim_identity (hB : polynomial_l1_norm_height) {σ Φ ψ Ψ S : Type} [Fintype σ] [DecidableEq σ]
    [CommRing S]
    {s r r' δ g W D l' : ℕ} {𝓛 : system_data σ r} {𝒩 : auxiliary_structure_hensel_lift_main_2 σ s 𝓛.s r r' Φ ψ} {x : σ ⊕ Fin r → ℚ}
    {V : Matrix σ (σ ⊕ Fin r) ℚ} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ}
    {ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ}
    {q : Φ → ℚ} {co : σ ⊕ Fin r → Φ} {sym : Ψ → Φ} {c : 𝓛.γ → S} {v : Φ → S}
    (h_good_regime : solution_structure_bounded_height_main_theorem 𝓛 𝒩 δ g W D l' x V A ν q (Sum.elim co sym)) (h_q_comp_co : q ∘ co = x)
    (h_cubic_bound_3 : algebraic_specialization_preservation (combined_degree_bound_height_bound_main_4 (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ Sum.elim co sym))
      (Sum.elim c (v ∘ Sum.elim co sym))) (l : σ ⊕ Fin r) : (𝒩.name.x l).elim 0 v = v (co l) := by
  let F := combined_degree_bound_height_bound_main_4 (card σ + r) g W D l'
  have hF : 2 ≤ F := by simp only [F, combined_degree_bound_height_bound_main_4]; omega
  have mono : ∀ (P : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ) (a b : ℕ), a ≤ b → main_estimates_and_descent a P →
      main_estimates_and_descent b P :=
    fun P a b => (hB _ Empty a b P 0).1
  have hX : ∀ i : 𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ), main_estimates_and_descent 1 (X i : MvPolynomial _ ℤ) :=
      (hB _ Empty 0 0 0 0).2.2.1
  have hx : (𝒩.name.x l).elim 0 q = x l := congrFun (congrArg matrix_data_bundle.x h_good_regime.names) l
  have q_ne_zero_2 : q (co l) = x l := congrFun h_q_comp_co l
  cases hn : 𝒩.name.x l with
  | none =>
    rw [hn] at hx
    have h0 : aeval (Sum.elim 𝓛.c (q ∘ Sum.elim co sym))
        (X (.inr (.inl l)) : MvPolynomial (𝓛.γ ⊕ _) ℤ) = 0 := by
      rw [aeval_X]
      exact q_ne_zero_2.trans hx.symm
    have := h_cubic_bound_3 _ (mono _ 1 F (by omega) (hX _)) h0
    rw [aeval_X] at this
    exact this.symm
  | some φ =>
    rw [hn] at hx
    obtain ⟨p, hp⟩ := h_good_regime.named (.inl l) φ hn
    subst hp
    let P : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ := X (.inr p) - X (.inr (.inl l))
    have hb : main_estimates_and_descent F P := by
      let Y : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ := X (.inr (.inl l))
      let Z : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ := X (.inr p)
      have hneg : main_estimates_and_descent 1 (-Y) := (hB (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) Empty 1 1 Y 0).2.2.2.2.1 (hX _)
      have bound_add_diophantine_approximation_bounds_7 : main_estimates_and_descent 2 (Z + -Y) :=
        (hB (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) Empty 1 1 Z (-Y)).2.2.2.2.2.1 (hX _) hneg
      have hP : P = Z + -Y := sub_eq_add_neg _ _
      rw [hP]
      exact mono _ 2 F hF bound_add_diophantine_approximation_bounds_7
    have h0 : aeval (Sum.elim 𝓛.c (q ∘ Sum.elim co sym)) P = 0 := by
      simp only [P, map_sub, aeval_X]
      exact sub_eq_zero.mpr (hx.trans q_ne_zero_2.symm)
    have := h_cubic_bound_3 P hb h0
    simp only [P, map_sub, aeval_X] at this
    exact sub_eq_zero.mp this

end evaluation_consistency

open evaluation_consistency in
theorem hypothesis_chain_two_holds : evaluation_consistency := by
  intro hB hIQ hE hC h_module_ext hN σ γ' γ Φ ψ Ψ _ _ _ s r r' δ g e W D l' 𝓛 𝒩 𝓜 I c' valuation_ratio_of_bases x V A ν q num den
      co sym hM
    h_q_comp_co h_good_regime hsym S _ c T Θ v hI hP hT hunit h_cubic_bound_3
  have eval_consistency := schmidt_height_transfer hB hIQ (combined_degree_bound_height_bound_main_4 (card σ + r) g W D l') e 𝓛.c c' x
      (c ∘ valuation_ratio_of_bases) q v co sym num den
    h_q_comp_co hsym hunit h_cubic_bound_3
  have hu : ∀ φ, IsUnit (v φ) := fun φ =>
    IsUnit.of_mul_eq_one _ ((hM S c T Θ v hI hP.1 hP.2.1 hP.2.2).2.1 φ)
  have hT' : ∀ i, (𝒩.name.map fun o => o.elim 0 v).x (.inl (𝓛.e i)) = T i := fun i =>
    (name_x_elim_identity hB h_good_regime h_q_comp_co eval_consistency (.inl (𝓛.e i))).trans (hT i)
  exact ⟨hE hB σ Φ ψ _ S s r r' δ g W D l' 𝓛 𝒩 x V A ν q _ (c ∘ valuation_ratio_of_bases ∘ Sum.inl) T v h_good_regime eval_consistency hu hT',
    hC hB σ Φ ψ _ S s r r' δ g W D l' 𝓛 𝒩 x V A ν q _ (c ∘ valuation_ratio_of_bases ∘ Sum.inl) v h_good_regime eval_consistency hu,
    h_module_ext hB hN σ Φ ψ _ S s r r' δ g W D l' 𝓛 𝒩 x V A ν q _ (c ∘ valuation_ratio_of_bases ∘ Sum.inl) v h_good_regime eval_consistency hu⟩

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.matrix_word_data
