import Proofs.field_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace main_theorem_18

theorem valuation_rank_lower_bound (hPl : ramification_filtration) {k L : Type} [Field k] [PerfectField k] [Field L]
    [Algebra k L]
    (h1 : transcendental_extension_field_extension_valuation k L) (Q : ValuationSubring L) (hQ : Over k Q) (τ : L) (h0 : τ ≠ 0)
    (hlt : Q.valuation τ < 1) : 1 ≤ valuation_rank_field_extension_valuation k Q τ := by
  obtain ⟨-, -, -, hW⟩ := hPl k L h1
  obtain ⟨-, hb⟩ := hW Q hQ
  obtain ⟨hτ, hfd⟩ := hb τ
  have h1b : (1 : L) ∈ valuation_ideal_span k Q 1 := ((hb 1).1 1).2 le_rfl
  have := hfd h0
  unfold valuation_rank_field_extension_valuation
  refine Module.finrank_pos_iff_exists_ne_zero.2 ⟨Submodule.Quotient.mk ⟨1, h1b⟩, ?_⟩
  rw [Ne, Submodule.Quotient.mk_eq_zero, Submodule.submoduleOf, Submodule.mem_comap,
    Submodule.subtype_apply, hτ, map_one]
  exact not_le.2 hlt

end main_theorem_18

theorem main_theorem_18 : prop_l_field_extension_valuation := by
  intro hPl const_fn_bound _ measurable_g q_exists h_sigma_eval_sub M Γ ψ hψ
  classical
  have hA : ∀ Q : ValuationSubring Γ.L, ∃ A : Subalgebra M.O M.K,
      Over M.residue_field_field_extension_valuation Q → good_chart_condition Γ Q A := by
    intro Q
    by_cases h : Over M.residue_field_field_extension_valuation Q
    · obtain ⟨A, hA⟩ := measurable_g M Γ Q h
      exact ⟨A, fun _ => hA⟩
    · exact ⟨⊥, fun h' => (h h').elim⟩
  choose A hA using hA
  have ht : ∀ Q : ValuationSubring Γ.L, ∃ t : Γ.V, Over M.residue_field_field_extension_valuation Q →
      pole_order_condition ψ (A Q) t.1 ∧ Γ.V.valuation t.1 = 1 := by
    intro Q
    by_cases h : Over M.residue_field_field_extension_valuation Q
    · obtain ⟨⟨t, all_t_in_e⟩, cubic_diophantine_bound_for_helper_fn⟩ := q_exists M Γ Q (A Q) ψ (hA Q h) hψ
      have h1 := (cubic_diophantine_bound_for_helper_fn t all_t_in_e).1
      exact ⟨⟨t, (Γ.V.valuation_le_one_iff t).1 h1.le⟩, fun _ => ⟨all_t_in_e, h1⟩⟩
    · exact ⟨1, fun h' => (h h').elim⟩
  choose t ht using ht
  have kernel_nonzero : ∀ Q, Over M.residue_field_field_extension_valuation Q → Γ.ρ (t Q) ≠ 0 := by
    intro Q hQ
    have hu : IsUnit (t Q) := (Γ.V.valuation_eq_one_iff (t Q)).2 (ht Q hQ).2
    exact (hu.map Γ.ρ).ne_zero
  have hmem : ∀ Q, Over M.residue_field_field_extension_valuation Q → Γ.ρ (t Q) ∈ Q := by
    intro Q hQ
    have h := (hA Q hQ).image
    have : Γ.ρ (t Q) ∈ Γ.ρ '' {f : Γ.V | f.1 ∈ A Q} := ⟨t Q, (ht Q hQ).1.1, rfl⟩
    rw [h] at this
    exact this
  have h1 := (const_fn_bound M Γ).2.1
  set T : Set (ValuationSubring Γ.L) :=
    {Q | Over M.residue_field_field_extension_valuation Q ∧ Q.valuation (Γ.ρ (t Q)) < 1} with ht_def
  have hbound : ∀ s : Finset (ValuationSubring Γ.L), (s : Set _) ⊆ T →
      s.card ≤ Module.finrank (IntermediateField.adjoin M.F {ψ}) M.K := by
    intro s hs
    have hinj : Function.Injective fun i : s => A i.1 := by
      intro i j hij
      apply Subtype.ext
      apply SetLike.coe_injective
      rw [← (hA i.1 (hs i.2).1).image, ← (hA j.1 (hs j.2).1).image]
      simp only at hij
      rw [hij]
    have hD := h_sigma_eval_sub M s (fun _ => Γ) (fun i => i.1) (fun i => A i.1) ψ
      (fun i => hA i.1 (hs i.2).1) hinj hψ (fun i => t i.1) (fun i => (ht i.1 (hs i.2).1).1)
    refine le_trans ?_ hD
    calc s.card = ∑ _i : s, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ =>
        main_theorem_18.valuation_rank_lower_bound              hPl h1 i.1 (hs i.2).1 _ (kernel_nonzero _ (hs i.2).1) (hs i.2).2
  have hfin : T.Finite := by
    by_contra hinf
    obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf
      (Module.finrank (IntermediateField.adjoin M.F {ψ}) M.K + 1)
    have := hbound s hs
    omega
  refine ⟨⟨A, t, hfin.toFinset, fun Q hQ => ⟨hA Q hQ, (ht Q hQ).1⟩, ?_, ?_⟩⟩
  · intro Q hQ
    exact ((Set.Finite.mem_toFinset hfin).1 hQ).1
  · intro Q hQ
    refine ⟨kernel_nonzero Q hQ, hmem Q hQ, ?_⟩
    rw [Set.Finite.mem_toFinset]
    exact ⟨fun h => ⟨hQ, h⟩, fun h => h.2⟩

end bounded_height_framework.smooth_proper_integral_curve
