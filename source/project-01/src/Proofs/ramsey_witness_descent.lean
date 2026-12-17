import Proofs.number_field_height_bound_3

noncomputable section
namespace bounded_height_framework_2.diophantine_approximation_bounds.additive_point_functor.number_field_height_bound
open MvPolynomial bounded_height_framework_2.V bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.four_distinct_indices
open Fintype (card)

namespace witness_descent_evaluation

theorem witness_descends_to_base {F Ω ι : Type} [Field F] [Field Ω] [Algebra F Ω] {e : ℕ} {t : ι → F}
    (h : has_small_degree_annihilator e (algebraMap F Ω ∘ t)) : has_small_degree_annihilator e t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  refine ⟨H, hH, hb, (algebraMap F Ω).injective ?_⟩
  rw [map_zero, ← aeval_algebraMap_apply]
  exact hz

theorem eval_rename_inl_iff {γ β ι κ Ω : Type} [Field Ω] (Y : κ → MvPolynomial (γ ⊕ ι) ℤ) (c : γ ⊕ β → Ω) :
    option_elimination_reduction.fiber_nonempty_noether_lemma_and_nullstellensatz (fun i => rename (Sum.map Sum.inl id) (Y i)) c ↔ option_elimination_reduction.fiber_nonempty_noether_lemma_and_nullstellensatz Y (c ∘ Sum.inl) := by
  unfold option_elimination_reduction.fiber_nonempty_noether_lemma_and_nullstellensatz
  simp only [aeval_rename, Sum.elim_comp_map, Function.comp_id]

end witness_descent_evaluation

open witness_descent_evaluation in
theorem ramsey_type_conclusion_proof : witness_descent_evaluation := by
  intro hT a G G' reduce_polynomial_identity_to_S h_dim_bound_6 h_moment_condition F γ σ ι κ _ _ _ _ _ _ _ s r g e 𝒮 ρ c ϑ x Y ha h_intro_115 complex_sign_to_zmod2 hreg hypothesis_name hι h_kappa_prop hW
  have hG : ∀ b, b + 2 ≤ G b := bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.iterate_growth_bounds_3.g_lower_bound_linear reduce_polynomial_identity_to_S.1
  have h2 : G (G g) ≤ G (G (G g)) := (Nat.le_add_right _ 2).trans (hG _)
  obtain ⟨κ', _, V', h_v_prime, hV'⟩ := h_moment_condition γ σ s r (G g) 𝒮 ρ e ha h_intro_115
  have h_card_sum_2 : card (γ ⊕ Bool) ≤ G (G (G g)) := by
    have := h_intro_115.1
    simp only [Fintype.card_sum, Fintype.card_bool]
    have := hG (G g)
    omega
  have hT' := hT σ (γ ⊕ Bool) ι κ κ' (G (G (G g))) (G (G (G g))) V'
    (fun i => rename (Sum.map Sum.inl id) (Y i)) h_card_sum_2 hι
    (fun i => polynomial_l1_norm_height.poly_degree_monotone_algebraic_independence_bounding h2 (h_v_prime i))
    (fun i => polynomial_l1_norm_height.height_rename_height_degree_bounds_2 (h_kappa_prop i) _) (by
      intro Ω _ _ _ t' c' hind hV
      have hc' : (Sum.elim (c' ∘ Sum.inl) fun b => cond b (c' (.inr true)) (c' (.inr false))) = c' := by
        funext k
        rcases k with k | b
        · rfl
        · cases b <;> rfl
      obtain ⟨hvalid, h_level_bounds, co_intertwining⟩ := (hV' Ω t' (c' ∘ Sum.inl) (c' (.inr true))).1
        ⟨c' (.inr false), by rw [hc']; exact hV⟩
      obtain ⟨z, q, t₀, h_total_degree_bound_6, hw⟩ := h_dim_bound_6 γ σ Ω s r (G g) 𝒮 ρ e (c' ∘ Sum.inl) (t' ∘ e) (c' (.inr true))
        ha h_intro_115 hvalid h_level_bounds (by rw [co_intertwining]; exact hind)
      exact (eval_rename_inl_iff Y c').2 (hW Ω (c' ∘ Sum.inl) z q t₀ h_total_degree_bound_6 hw))
  obtain ⟨y₀, hy₀⟩ := (hV' F (x ∘ Sum.inl) c ϑ).2 ⟨complex_sign_to_zmod2, hreg, by
    show 𝒮.coeff_in_W_of_sum_mem c (fun i => x (.inl (e i))) ϑ ∘ Sum.inl = x ∘ Sum.inl
    rw [hypothesis_name]⟩
  suffices h : ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra F Ω],
      has_small_degree_annihilator (2 ^ G' g) (x ∘ Sum.inl) ∨ option_elimination_reduction.fiber_nonempty_noether_lemma_and_nullstellensatz Y (algebraMap F Ω ∘ c) from
    h (AlgebraicClosure F)
  intro Ω _ _ _ _
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ i, aeval (Sum.elim (algebraMap F Ω ∘ (x ∘ Sum.inl))
      (algebraMap F Ω ∘ Sum.elim c fun b => cond b ϑ y₀)) (V' i) = 0 := by
    intro i
    rw [← Sum.comp_elim, aeval_algebraMap_apply, hy₀ i, map_zero]
  rcases hT' Ω _ _ house_zero_eq_zero_house_function_and_theta_polynomials with h_extra_49 | h_solution_exists
  · have hF := witness_descends_to_base h_extra_49
    have hle := bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.iterate_growth_bounds_3.triple_iterate_bound_by_grassmann reduce_polynomial_identity_to_S g
    exact Or.inl (bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.iterate_growth_bounds_3.bounded_algebraic_dependence_degree_monotone hle hF)
  · have hY := (eval_rename_inl_iff Y _).1 h_solution_exists
    rw [Function.comp_assoc, Sum.elim_comp_inl] at hY
    exact Or.inr hY

end bounded_height_framework_2.diophantine_approximation_bounds.additive_point_functor.number_field_height_bound
