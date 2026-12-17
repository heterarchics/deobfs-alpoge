import Proofs.snoc_linear_decomposition

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.valuation_rank_and_snoc_bounds

open IntermediateField Module
open scoped NNReal

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup V] [Module Ω V]

theorem ultrametric_condition_preserved_under_truncation {N : finite_intermediate_fields L t} {ν : ring_hom_data L t → V → ℝ≥0} {n : ℕ} {e : Fin (n + 1) → V}
    (h : number_field_p_adic_transfer N ν e) : number_field_p_adic_transfer N ν (fun i => e i.castSucc) := by
  intro γ b b' hm a
  have h1 := h γ b b' hm (Fin.snoc a 0)
  simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, map_zero, zero_smul,
    add_zero] at h1
  exact h1

theorem equivalent_valuations_agree_on_field {N : finite_intermediate_fields L t} {b b' : ring_hom_data L t} (h : ring_hom_data.equivalent_characters N b b') :
    b.stdBasis_x N = b'.stdBasis_x N := by
  unfold ring_hom_data.stdBasis_x
  congr 1
  ext s
  constructor
  · rintro ⟨hs, w, hw, hl⟩
    exact ⟨hs, w, hw, by rw [← h w hw]; exact hl⟩
  · rintro ⟨hs, w, hw, hl⟩
    exact ⟨hs, w, hw, by rw [h w hw]; exact hl⟩

theorem main_existence_bound_with_valuation_control (h_valuation_norm_2 : valuation_lattice_structure_implication) (hC : conjecture_bundle_reduced_basis_valuation) (hS : norm_downward_closed) (hB : norm_on_span_of_independent) (hb : transcendental_extension_setup L t)
    (hM : integral_valuation_structure L t) (N : finite_intermediate_fields L t) (ν : ring_hom_data L t → V → ℝ≥0) {n : ℕ} (e : Fin (n + 1) → V)
    (he : LinearIndependent Ω e) (hr : number_field_p_adic_transfer N ν e) (ha : admissible_norm ν (.span Ω (Set.range e)))
    (h1 : ∀ b j, ν b (e j) ≤ 1) :
    ∃ D : divisor_data L N.1, 0 ≤ D.degree_2 ∧
      (D.degree_2 : ℝ) ≤ finrank L⟮t⟯ N.1 * (volume_of_submodule ν (.span Ω (Set.range e)) -
        volume_of_submodule ν (.span Ω (Set.range fun i : Fin n => e i.castSucc))) ∧
      ∀ x : N.1, (∃ y : Fin n → Ω, ∀ b, ν b (∑ i, y i • e i.castSucc + (x : Ω) • e (Fin.last n)) ≤ 1) →
        x ∈ bounded_element_submodule L D := by
  classical
  set e' : Fin n → V := fun i => e i.castSucc with h_e_prime_2
  obtain ⟨h_hom_bound, π, hsurj, h_c_prime_3, add_order_eq_n, hsum, -⟩ := hM.nonempty_extension_existence_valuation_ideal_multiplicative_properties N
  have := h_hom_bound
  have hloc : ∀ b : ring_hom_data L t, ∃ β : ℝ≥0, 0 < β ∧ 0 < atom_2 Ω (ν b) e' ∧
      atom_2 Ω (ν b) e = atom_2 Ω (ν b) e' * β ∧
      (∀ (a : Fin n → Ω) (y : Ω), β * b.1 y ≤ ν b (∑ i, a i • e' i + y • e (Fin.last n))) ∧
      ∃ a : Fin n → Ω, ν b (∑ i, a i • e' i + e (Fin.last n)) = β := fun b =>
    last_vector_decomposition_and_minimization (h_valuation_norm_2 Ω V V b.1).sub (h_valuation_norm_2 Ω V V b.1).det_divided_formula e he (ha.1 b)
  choose β prime_factor_result h_v_pos_2 hvol ideal_restriction_norm_bound h_base_case_2 using hloc
  have mod_range_le_2 : ∀ b b', ring_hom_data.equivalent_characters N b b' → β b ≤ β b' := by
    intro b b' hs
    obtain ⟨γ, hγ⟩ := hM.conj N b b' hs
    obtain ⟨a, ha'⟩ := h_base_case_2 b'
    have h2 := hr γ b b' hγ (Fin.snoc a 1)
    have h4 : ∑ i, γ ((Fin.snoc a 1 : Fin (n + 1) → Ω) i) • e i =
        ∑ i, γ (a i) • e' i + (1 : Ω) • e (Fin.last n) := by
      rw [Fin.sum_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last, h_e_prime_2]
    rw [snoc_linear_combination_split, h4, one_smul] at h2
    have h5 := ideal_restriction_norm_bound b (fun i => γ (a i)) 1
    rw [map_one, mul_one, one_smul] at h5
    rw [← ha', h2]
    exact h5
  have beta_eq_sum : ∀ b b', ring_hom_data.equivalent_characters N b b' → β b = β b' := fun b b' hs =>
    le_antisymm (mod_range_le_2 b b' hs) (mod_range_le_2 b' b fun a ha => (hs a ha).symm)
  have one_le_exp_beta : ∀ b, β b ≤ 1 := by
    intro b
    have h := ideal_restriction_norm_bound b 0 1
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add, one_smul, map_one,
      mul_one] at h
    exact h.trans (h1 b _)
  have h_log_cubed_nonneg_2 : ∀ b, 0 ≤ neg_log (β b) := fun b => by
    rw [← valuation_one_eq_zero_reduced_basis_valuation]
    exact valuation_antitone_reduced_basis_valuation_2 (prime_factor_result b) (one_le_exp_beta b)
  have hκ : ∀ b, neg_log (β b) = neg_log (atom_2 Ω (ν b) e) - neg_log (atom_2 Ω (ν b) e') := by
    intro b
    rw [hvol b, log_mul_nonneg (h_v_pos_2 b).ne' (prime_factor_result b).ne']
    ring
  have hle : Submodule.span Ω (Set.range e') ≤ Submodule.span Ω (Set.range e) :=
    Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i.castSucc, rfl⟩)
  have ha' : admissible_norm ν (Submodule.span Ω (Set.range e')) := hS L Ω t hb V V V ν _ _ ha hle
  have coroot_commutes_with_other_e : LinearIndependent Ω e' := he.comp Fin.castSucc (Fin.castSucc_injective n)
  have hBe := hB L Ω t hb V V V ν (n + 1) e ha he
  have h_b_apply := hB L Ω t hb V V V ν n e' ha' coroot_commutes_with_other_e
  have h_valuation_prop_3 : finite_dg_structure fun b => neg_log (β b) := by
    rw [funext hκ]
    exact finite_dg_structure.map₂ hM.both (fun x y => x - y) (by simp) hBe.1 h_b_apply.1
  have h_sieve_weight : step_mean (fun b => neg_log (β b)) =
      volume_of_submodule ν (Submodule.span Ω (Set.range e)) - volume_of_submodule ν (Submodule.span Ω (Set.range e')) := by
    rw [funext hκ, hBe.2.1, h_b_apply.2.1]
    exact hM.integral_axioms_2.sub_2 hM.both hBe.1 h_b_apply.1
  set conditional_selector := Function.surjInv hsurj with h_selector
  have h_poly_eval : ∀ P, π (conditional_selector P) = P := Function.surjInv_eq hsurj
  set h_const_choice : valuation_subring_data_reduced_basis_valuation L N.1 → ℝ := fun P => neg_log (β (conditional_selector P)) / (conditional_selector P).stdBasis_x N with h_log_cubed_bound_2
  have hfin : (Function.support h_const_choice).Finite := by
    obtain ⟨-, implies_hecke_eigenvec_and_sl2_triple_3⟩ := h_valuation_prop_3
    obtain ⟨s, hs⟩ := hM.finite N _ implies_hecke_eigenvec_and_sl2_triple_3
    refine (s.image π).finite_toSet.subset fun P hP => ?_
    have kernel_nonzero : neg_log (β (conditional_selector P)) ≠ 0 := fun h0 => hP (by simp [h_log_cubed_bound_2, h0])
    rcases hs (conditional_selector P) with h0 | ⟨b', hb', quadratic_form_bound_by_rank⟩
    · exact absurd h0 kernel_nonzero
    · simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
      exact ⟨b', hb', ((h_c_prime_3 _ _).2 quadratic_form_bound_by_rank).symm.trans (h_poly_eval P)⟩
  set ψ : valuation_subring_data_reduced_basis_valuation L N.1 →₀ ℝ := Finsupp.ofSupportFinite h_const_choice hfin with h_cod_restrict
  have hψ : ∀ P, ψ P = neg_log (β (conditional_selector P)) / (conditional_selector P).stdBasis_x N := fun P => rfl
  have hu : ∀ b : ring_hom_data L t, 0 < b.stdBasis_x N := fun b => (hM.pair_AD_satisfies N b).1
  have h_psi_nonneg : ∀ P, 0 ≤ ψ P := fun P => by
    rw [hψ]
    exact div_nonneg (h_log_cubed_nonneg_2 _) (hu _).le
  have last_component_3 : ∀ b, neg_log (β b) = ψ (π b) * b.stdBasis_x N := by
    intro b
    have hs' : ring_hom_data.equivalent_characters N (conditional_selector (π b)) b := (h_c_prime_3 _ _).1 (h_poly_eval (π b))
    rw [hψ, beta_eq_sum _ _ hs', equivalent_valuations_agree_on_field hs', div_mul_cancel₀ _ (hu b).ne']
  have h_sum_eq_9 : ψ.sum (fun _ x => x) = finrank L⟮t⟯ N.1 *
      (volume_of_submodule ν (Submodule.span Ω (Set.range e)) - volume_of_submodule ν (Submodule.span Ω (Set.range e'))) := by
    have h := (hsum ψ).2
    have hf : (fun b => ψ (π b) * b.stdBasis_x N) = fun b => neg_log (β b) := funext fun b => (last_component_3 b).symm
    have := N.2
    have hF : (0 : ℝ) < finrank L⟮t⟯ N.1 := by exact_mod_cast Module.finrank_pos
    rw [hf, h_sieve_weight] at h
    rw [h]
    field_simp
  set D : divisor_data L N.1 := Finsupp.mapRange (fun x : ℝ => ⌊x⌋) Int.floor_zero ψ with hd_def
  refine ⟨D, ?_, ?_, ?_⟩
  · unfold divisor_data.degree_2
    rw [hd_def, Finsupp.sum_mapRange_index (fun _ => rfl)]
    exact Finset.sum_nonneg fun P _ => Int.floor_nonneg.mpr (h_psi_nonneg P)
  · unfold divisor_data.degree_2
    rw [hd_def, Finsupp.sum_mapRange_index (fun _ => rfl), ← h_sum_eq_9]
    unfold Finsupp.sum
    push_cast
    exact Finset.sum_le_sum fun P _ => Int.floor_le _
  · rintro x ⟨y, hy⟩
    rw [hC.valuation_ring_membership L N.1 D x]
    intro P
    simp only [hd_def, Finsupp.mapRange_apply]
    by_cases hx : x = 0
    · exact Or.inl hx
    right
    have hxb : 0 < (conditional_selector P).1 (x : Ω) := (Valuation.pos_iff _).mpr (by simpa using hx)
    have hlb := (ideal_restriction_norm_bound (conditional_selector P) y x).trans (hy (conditional_selector P))
    have h0 : 0 ≤ neg_log (β (conditional_selector P)) + neg_log ((conditional_selector P).1 (x : Ω)) := by
      rw [← log_mul_nonneg (prime_factor_result _).ne' hxb.ne', ← valuation_one_eq_zero_reduced_basis_valuation]
      exact valuation_antitone_reduced_basis_valuation_2 (mul_pos (prime_factor_result _) hxb) hlb
    have ho := add_order_eq_n (conditional_selector P) x
    rw [h_poly_eval P] at ho
    rw [ho] at h0
    rw [neg_le, Int.le_floor]
    push_cast
    rw [hψ, le_div_iff₀ (hu _)]
    linarith

end bounded_height_framework.reduced_basis_valuation.valuation_rank_and_snoc_bounds
