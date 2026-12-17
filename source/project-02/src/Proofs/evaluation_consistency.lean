module
public import Proofs.bad_set_height_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.matrix_word_data
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.four_distinct_indices bounded_height_framework.One
open Fintype (card)

namespace evaluation_consistency_2

private theorem aeval_eq_eval_subst {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : ring_hom_from_pq c x P = aeval (Sum.elim c x) P := by
  rw [aeval_def]
  rfl

private def sum_type_reassoc {κ γ' ι Ψ : Type} : κ ⊕ (ι ⊕ Ψ) → ((κ ⊕ γ') ⊕ ι) ⊕ Ψ :=
  Sum.elim (fun k => .inl (.inl (.inl k))) (Sum.elim (fun l => .inl (.inr l)) .inr)

private theorem rational_function_extension_evaluation_consistency (hB : polynomial_l1_norm_height) (hIQ : denominator_clearing_height) {κ γ' ι Ψ Φ S : Type} [Fintype Ψ]
    [CommRing S] (F e : ℕ) (sigma_embedding_t_component : κ → ℚ) (c' : γ' → ℚ) (x : ι → ℚ) (cS : κ ⊕ γ' → S) (q : Φ → ℚ) (v : Φ → S)
    (co : ι → Φ) (sym : Ψ → Φ) (num den : Ψ → MvPolynomial ((κ ⊕ γ') ⊕ ι) ℤ) (h_q_comp_co : q ∘ co = x)
    (hsym : ∀ f, bounded_height_number_field_structure e (num f) ∧ bounded_height_number_field_structure e (den f) ∧ ring_hom_from_pq (Sum.elim sigma_embedding_t_component c') x (den f) ≠ 0 ∧
      ring_hom_from_pq (Sum.elim sigma_embedding_t_component c') x (den f) * q (sym f) = ring_hom_from_pq (Sum.elim sigma_embedding_t_component c') x (num f))
    (hunit : ∀ f, IsUnit (ring_hom_from_pq cS (v ∘ co) (den f)) ∧
      v (sym f) * ring_hom_from_pq cS (v ∘ co) (den f) = ring_hom_from_pq cS (v ∘ co) (num f))
    (h_cubic_bound_6 : ∀ h, bounded_height_number_field_structure (2 * (F + 1) * (card Ψ * e + 1)) h → ring_hom_from_pq (Sum.elim sigma_embedding_t_component c') x h = 0 →
      ring_hom_from_pq cS (v ∘ co) h = 0) :
    algebraic_specialization_preservation F (Sum.elim sigma_embedding_t_component (q ∘ Sum.elim co sym)) (Sum.elim (cS ∘ Sum.inl) (v ∘ Sum.elim co sym)) := by
  have key := hIQ hB F e ((κ ⊕ γ') ⊕ ι) Ψ ℚ S (Sum.elim (Sum.elim sigma_embedding_t_component c') x) (Sum.elim cS (v ∘ co)) num den
    (q ∘ sym) (v ∘ sym) (fun f => ⟨(hsym f).1, (hsym f).2.1⟩)
    (fun f => by
      rw [← aeval_eq_eval_subst, ← aeval_eq_eval_subst]
      exact ⟨(hsym f).2.2.1, (hsym f).2.2.2⟩)
    (fun f => by
      rw [← aeval_eq_eval_subst, ← aeval_eq_eval_subst, mul_comm]
      exact hunit f)
    (fun h hb h0 => by
      rw [← aeval_eq_eval_subst] at h0 ⊢
      exact h_cubic_bound_6 h hb h0)
  have hy : Sum.elim (Sum.elim (Sum.elim sigma_embedding_t_component c') x) (q ∘ sym) ∘ sum_type_reassoc = Sum.elim sigma_embedding_t_component (q ∘ Sum.elim co sym) := by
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
  have hb' : bounded_height_number_field_structure F (rename (sum_type_reassoc (γ' := γ')) h) :=
    (hB (κ ⊕ (ι ⊕ Ψ)) (((κ ⊕ γ') ⊕ ι) ⊕ Ψ) F F h 0).2.2.2.2.2.2.2.2.2.1 hb _
  have := key _ hb' (by rw [aeval_rename, hy]; exact h0)
  rwa [aeval_rename, hw] at this

private theorem evaluation_consistency (hB : polynomial_l1_norm_height) {σ Φ ψ Ψ S : Type} [Fintype σ] [DecidableEq σ] [CommRing S]
    {s r r' δ g W D l' : ℕ} {𝓛 : number_field_data_structure_derivations_and_power_series_independence σ r} {𝒩 : auxiliary_structure_hensel_lift_main_2 σ s 𝓛.s r r' Φ ψ} {x : σ ⊕ Fin r → ℚ}
    {V : Matrix σ (σ ⊕ Fin r) ℚ} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ} {ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ}
    {q : Φ → ℚ} {co : σ ⊕ Fin r → Φ} {sym : Ψ → Φ} {c : 𝓛.γ → S} {v : Φ → S}
    (h_good_regime : lifting_data_height_bound_main_4 𝓛 𝒩 δ g W D l' x V A ν q (Sum.elim co sym)) (h_q_comp_co : q ∘ co = x)
    (h_cubic_bound_6 : algebraic_specialization_preservation (combined_degree_bound_height_bound_main_4 (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ Sum.elim co sym))
      (Sum.elim c (v ∘ Sum.elim co sym))) (l : σ ⊕ Fin r) : (𝒩.name.x l).elim 0 v = v (co l) := by
  let F := combined_degree_bound_height_bound_main_4 (card σ + r) g W D l'
  have hF : 2 ≤ F := by simp only [F, combined_degree_bound_height_bound_main_4]; omega
  have mono : ∀ (P : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ) (a b : ℕ), a ≤ b → bounded_height_number_field_structure a P → bounded_height_number_field_structure b P :=
    fun P a b => (hB _ Empty a b P 0).1
  have hX : ∀ i : 𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ), bounded_height_number_field_structure 1 (X i : MvPolynomial _ ℤ) := (hB _ Empty 0 0 0 0).2.2.1
  have hx : (𝒩.name.x l).elim 0 q = x l := congrFun (congrArg matrix_data_bundle.x h_good_regime.names) l
  have q_ne_zero_2 : q (co l) = x l := congrFun h_q_comp_co l
  cases hn : 𝒩.name.x l with
  | none =>
    rw [hn] at hx
    have h0 : aeval (Sum.elim 𝓛.c (q ∘ Sum.elim co sym)) (X (.inr (.inl l)) : MvPolynomial (𝓛.γ ⊕ _) ℤ) = 0 := by
      rw [aeval_X]
      exact q_ne_zero_2.trans hx.symm
    have := h_cubic_bound_6 _ (mono _ 1 F (by omega) (hX _)) h0
    rw [aeval_X] at this
    exact this.symm
  | some φ =>
    rw [hn] at hx
    obtain ⟨p, hp⟩ := h_good_regime.named (.inl l) φ hn
    subst hp
    let P : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ := X (.inr p) - X (.inr (.inl l))
    have hb : bounded_height_number_field_structure F P := by
      let Y : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ := X (.inr (.inl l))
      let Z : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ := X (.inr p)
      have hneg : bounded_height_number_field_structure 1 (-Y) := (hB (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) Empty 1 1 Y 0).2.2.2.2.1 (hX _)
      have bound_add_diophantine_approximation_bounds_7 : bounded_height_number_field_structure 2 (Z + -Y) :=
        (hB (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) Empty 1 1 Z (-Y)).2.2.2.2.2.1 (hX _) hneg
      have hP : P = Z + -Y := sub_eq_add_neg _ _
      rw [hP]
      exact mono _ 2 F hF bound_add_diophantine_approximation_bounds_7
    have h0 : aeval (Sum.elim 𝓛.c (q ∘ Sum.elim co sym)) P = 0 := by
      simp only [P, map_sub, aeval_X]
      exact sub_eq_zero.mpr (hx.trans q_ne_zero_2.symm)
    have := h_cubic_bound_6 P hb h0
    simp only [P, map_sub, aeval_X] at this
    exact sub_eq_zero.mp this

end evaluation_consistency_2

open evaluation_consistency_2 in
theorem main_result_module : evaluation_consistency_2 := by
  intro hB hIQ hE hC h_module_ext hN σ γ' γ Φ ψ Ψ _ _ _ s r r' δ g e W D l' 𝓛 𝒩 𝓜 I c' valuation_ratio_of_bases x V A ν q num den co sym hM
    h_q_comp_co h_good_regime hsym S _ c T Θ v hI hP hT hunit h_cubic_bound_6
  have eval_consistency := rational_function_extension_evaluation_consistency hB hIQ (combined_degree_bound_height_bound_main_4 (card σ + r) g W D l') e 𝓛.c c' x (c ∘ valuation_ratio_of_bases) q v co sym num den
    h_q_comp_co hsym hunit h_cubic_bound_6
  have hu : ∀ φ, IsUnit (v φ) := fun φ =>
    IsUnit.of_mul_eq_one _ ((hM S c T Θ v hI hP.1 hP.2.1 hP.2.2).2.1 φ)
  have hT' : ∀ i, (𝒩.name.map fun o => o.elim 0 v).x (.inl (𝓛.e i)) = T i := fun i =>
    (evaluation_consistency hB h_good_regime h_q_comp_co eval_consistency (.inl (𝓛.e i))).trans (hT i)
  exact ⟨hE hB σ Φ ψ _ S s r r' δ g W D l' 𝓛 𝒩 x V A ν q _ (c ∘ valuation_ratio_of_bases ∘ Sum.inl) T v h_good_regime eval_consistency hu hT',
    hC hB σ Φ ψ _ S s r r' δ g W D l' 𝓛 𝒩 x V A ν q _ (c ∘ valuation_ratio_of_bases ∘ Sum.inl) v h_good_regime eval_consistency hu,
    h_module_ext hB hN σ Φ ψ _ S s r r' δ g W D l' 𝓛 𝒩 x V A ν q _ (c ∘ valuation_ratio_of_bases ∘ Sum.inl) v h_good_regime eval_consistency hu⟩

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.matrix_word_data
