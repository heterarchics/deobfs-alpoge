import Proofs.diophantine_approximation_conditions
noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding
open MvPolynomial V.extended_scheme_height_properties computable_polynomial_axioms_and_schanuel Encodable
open scoped Classical

namespace monotonicity_and_nonexistence

theorem nat_pair_monotone {a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') : Nat.pair a b ≤ Nat.pair a' b' := by
  refine le_trans (b := Nat.pair a' b) ?_ ?_
  · rcases ha.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (Nat.pair_lt_pair_left b h).le
  · rcases hb.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (Nat.pair_lt_pair_right a' h).le

theorem phi_monotone_at_Z (group_action_orbit_separation : integral_dependence_axioms) {r m n N N' : ℕ} {x : ℕ → ℂ} (h : N ≤ N') (hp : nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 r x m n N) :
    nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 r x m n N' := by
  obtain ⟨f, hf, hb⟩ := hp
  exact ⟨f, hf, fun i hi j hj l hl => (hb i hi j hj l hl).imp_right (group_action_orbit_separation.mono h)⟩

theorem not_from_subfield_bound (tower_monotone_upper : model_theory_axioms) (box_bound_combined : approximation_implies_height_inequality) (prop_at_zero_p_adic_approximation_main_3 : infinite_place_bounds) {E : List signed_nat_list} {r n N : ℕ}
    (H : ∀ (L : Subfield ℂ) (τ : ℂ), reduced_basis_valuation.transcendental_extension_setup L τ → ∀ x, Proj E r x → consistency_structure r x →
      logarithmic_supremum L τ (fun i : Fin r => x (2 * i + 1)) ≤ logarithmic_supremum L τ fun i : Fin r => x (2 * i)) : ¬existence_with_nonvanishing E r n N := by
  rintro ⟨γ, p, -, ⟨t0, height_of_finite_family_nonneg⟩, cubic_diophantine_bound_for_helper_fn⟩
  obtain ⟨τ, -, hτ⟩ := tower_monotone_upper.avoid ℕ γ ∅ Set.countable_empty
  have kernel_nonzero : p.val (cons_nat τ γ) ≠ 0 := fun h0 => hτ ((tower_monotone_upper.relation γ τ).2 ⟨p, h0, t0, height_of_finite_family_nonneg⟩)
  obtain ⟨x, hpx, rank_subset_le, hnx⟩ := cubic_diophantine_bound_for_helper_fn τ kernel_nonzero
  obtain ⟨L, hB, hγ⟩ := prop_at_zero_p_adic_approximation_main_3 γ τ hτ
  have e : (fun i => algebraMap L ℂ (⟨γ i, hγ i⟩ : L)) = γ := funext fun i => rfl
  have h_dioph_approx_cond : diophantine_approximation_condition_transcendence_main_implications r x n N (fun i => algebraMap L ℂ (⟨γ i, hγ i⟩ : L)) τ := by
    rw [e]
    exact hnx
  exact absurd (H L τ hB x hpx rank_subset_le) (not_le.2 (box_bound_combined L ℂ τ hB r n N x _ rank_subset_le h_dioph_approx_cond))

end monotonicity_and_nonexistence

open monotonicity_and_nonexistence in
theorem main_conjecture_seven_holds : main_conjecture_7_implication := by
  intro T tower_monotone_upper SL C good_parameters_condition group_action_orbit_separation box_bound_combined prop_at_zero_p_adic_approximation_main_3 class_zero_characterization Ei
  let S : (List signed_nat_list × ℕ × ℕ) × ℕ → (ℕ → ℂ) → Prop := fun q x => ¬Proj q.1.1 q.1.2.1 x ∨ ¬consistency_structure q.1.2.1 x ∨
    nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 q.1.2.1 x q.1.2.2 (Nat.unpair q.2).1 (Nat.unpair q.2).2 ∨
      existence_with_nonvanishing q.1.1 q.1.2.1 (Nat.unpair q.2).1 (Nat.unpair q.2).2
  have pE : Primrec fun q : (List signed_nat_list × ℕ × ℕ) × ℕ => q.1.1 := Primrec.fst.comp Primrec.fst
  have pr : Primrec fun q : (List signed_nat_list × ℕ × ℕ) × ℕ => q.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have pm : Primrec fun q : (List signed_nat_list × ℕ × ℕ) × ℕ => q.1.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have sum_of_coefficients : Primrec fun q : (List signed_nat_list × ℕ × ℕ) × ℕ => (Nat.unpair q.2).1 :=
    Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
  have transform_neg_I_smul_composition : Primrec fun q : (List signed_nat_list × ℕ × ℕ) × ℕ => (Nat.unpair q.2).2 :=
    Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
  have frame_derivative_formula : Computable fun p : ((List signed_nat_list × ℕ × ℕ) × ℕ) × ℕ => p.2 := Computable.snd
  have h1 : arithmetically_definable_computable_polynomial_axioms_and_schanuel fun (q : (List signed_nat_list × ℕ × ℕ) × ℕ) x => Proj q.1.1 q.1.2.1 x :=
    T.arith_def_axioms.comp class_zero_characterization.proj (v := fun p : ((List signed_nat_list × ℕ × ℕ) × ℕ) × ℕ => p.2) (f := fun q : (List signed_nat_list × ℕ × ℕ) × ℕ => (q.1.1, q.1.2.1)) (Primrec.pair pE pr).to_comp frame_derivative_formula
  have h2 : arithmetically_definable_computable_polynomial_axioms_and_schanuel fun (q : (List signed_nat_list × ℕ × ℕ) × ℕ) x => consistency_structure q.1.2.1 x :=
    T.arith_def_axioms.comp class_zero_characterization.restrict_theta_to_j (v := fun p : ((List signed_nat_list × ℕ × ℕ) × ℕ) × ℕ => p.2) (f := fun q : (List signed_nat_list × ℕ × ℕ) × ℕ => q.1.2.1) pr.to_comp frame_derivative_formula
  have h3 : arithmetically_definable_computable_polynomial_axioms_and_schanuel fun (q : (List signed_nat_list × ℕ × ℕ) × ℕ) x =>
      nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 q.1.2.1 x q.1.2.2 (Nat.unpair q.2).1 (Nat.unpair q.2).2 :=
    T.arith_def_axioms.comp class_zero_characterization.pos (v := fun p : ((List signed_nat_list × ℕ × ℕ) × ℕ) × ℕ => p.2) (f := fun q : (List signed_nat_list × ℕ × ℕ) × ℕ =>
      (q.1.2.1, q.1.2.2, (Nat.unpair q.2).1, (Nat.unpair q.2).2))
      (Primrec.pair pr (Primrec.pair pm (Primrec.pair sum_of_coefficients transform_neg_I_smul_composition))).to_comp frame_derivative_formula
  have h4 : arithmetically_definable_computable_polynomial_axioms_and_schanuel fun (q : (List signed_nat_list × ℕ × ℕ) × ℕ) (_ : ℕ → ℂ) =>
      existence_with_nonvanishing q.1.1 q.1.2.1 (Nat.unpair q.2).1 (Nat.unpair q.2).2 :=
    T.arith_def_axioms.comp class_zero_characterization.h_arith_definable (v := fun p : ((List signed_nat_list × ℕ × ℕ) × ℕ) × ℕ => p.2) (f := fun q : (List signed_nat_list × ℕ × ℕ) × ℕ =>
      (q.1.1, q.1.2.1, (Nat.unpair q.2).1, (Nat.unpair q.2).2))
      (Primrec.pair pE (Primrec.pair pr (Primrec.pair sum_of_coefficients transform_neg_I_smul_composition))).to_comp frame_derivative_formula
  have hS : arithmetically_definable_computable_polynomial_axioms_and_schanuel S :=
    T.arith_def_axioms.or (C _ _ h1) (T.arith_def_axioms.or (C _ _ h2) (T.arith_def_axioms.or h3 h4))
  have h_sum_bound_11 : ∀ a x, ∃ c, S (a, c) x := by
    intro a x
    by_cases hp : Proj a.1 a.2.1 x
    · by_cases hl : consistency_structure a.2.1 x
      · obtain ⟨n, N, h⟩ := Ei a.1 a.2.1 a.2.2 x hp hl
        refine ⟨Nat.pair n N, Or.inr (Or.inr ?_)⟩
        simp only [Nat.unpair_pair]
        exact h
      · exact ⟨0, Or.inr (Or.inl hl)⟩
    · exact ⟨0, Or.inl hp⟩
  obtain ⟨valuation_bound_submodule, valuation_bound_submodule_2, good_param_result⟩ := good_parameters_condition (List signed_nat_list × ℕ × ℕ) S hS h_sum_bound_11
  let height_bound_implications : ℕ → ℕ := fun k => ((decode₂ (List signed_nat_list × ℕ × ℕ) k).map valuation_bound_submodule).getD 0
  have hN1 : Computable height_bound_implications :=
    Computable.option_getD (Computable.option_map Primrec.decode₂.to_comp (valuation_bound_submodule_2.comp Computable.snd).to₂)
      (Computable.const 0)
  let G : ℕ → ℕ := fun b => Nat.pair b (Nat.pair b b)
  have hG : Computable G :=
    (Primrec₂.natPair.comp Primrec.id (Primrec₂.natPair.comp Primrec.id Primrec.id)).to_comp
  let W : ℕ → ℕ := fun b => ∑ i ∈ Finset.range (G b + 1), height_bound_implications i
  have hW : Computable W := (partial_sum_computable hN1).comp hG
  have hbound : ∀ (E : List signed_nat_list) (r m : ℕ), valuation_bound_submodule (E, r, m) ≤ W (encode E + r + m) := by
    intro E r m
    have hk : encode (E, r, m) ≤ G (encode E + r + m) := by
      simp only [Encodable.encode_prod_val, Encodable.encode_nat, G]
      exact nat_pair_monotone (by omega) (nat_pair_monotone (by omega) (by omega))
    have h1 : height_bound_implications (encode (E, r, m)) = valuation_bound_submodule (E, r, m) := by
      show ((decode₂ (List signed_nat_list × ℕ × ℕ) (encode (E, r, m))).map valuation_bound_submodule).getD 0 = valuation_bound_submodule (E, r, m)
      rw [Encodable.encodek₂]
      rfl
    rw [← h1]
    exact Finset.single_le_sum (f := height_bound_implications) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  refine ⟨W, admissible_growth.computable_nat_implies hW, fun E r m H x hp hl => ?_⟩
  obtain ⟨c, hc, hs⟩ := good_param_result (E, r, m) x
  rcases hs with h | h | h | h
  · exact absurd hp h
  · exact absurd hl h
  · exact ⟨(Nat.unpair c).1, phi_monotone_at_Z group_action_orbit_separation ((Nat.unpair_right_le c).trans (hc.trans (hbound E r m))) h⟩
  · exact absurd h (not_from_subfield_bound tower_monotone_upper box_bound_combined prop_at_zero_p_adic_approximation_main_3 H)

end bounded_height_framework.algebraic_independence_bounding
