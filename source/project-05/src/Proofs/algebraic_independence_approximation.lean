module
public import Proofs.alg_independence_transfer_2
public import Proofs.specialization_transcendence_basis
public import Proofs.valuation_specialization
public import Proofs.derivation_extension_kernel
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding valuation_specialization_and_algebraic_independence

namespace valuation_specialization_and_algebraic_independence

theorem aeval_nonzero_transfer {β K : Type} [Field K] [CharZero K] {y : β → K} (hy : AlgebraicIndependent ℚ y)
    {f : MvPolynomial β ℤ} (hf : f ≠ 0) : aeval y f ≠ 0 := by
  intro h
  have h' : aeval y (MvPolynomial.map (algebraMap ℤ ℚ) f) = 0 := by rw [aeval_map_algebraMap]; exact h
  exact hf (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int
    ((hy.eq_zero_of_aeval_eq_zero _ h').trans (map_zero _).symm))

theorem approximant_is_algebraic {β K : Type} [Field K] [CharZero K] {y : β → K} {a : K} {n : ℕ}
    (hy : AlgebraicIndependent ℚ y) (h : bounded_dependence_with_constant n y a) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range y)) a := by
  obtain ⟨H, h_alg_indep_apply, -, hz⟩ := h
  have hnot : ¬ AlgebraicIndependent ℚ (fun o : Option β => o.elim a y) := fun hi =>
    aeval_nonzero_transfer hi h_alg_indep_apply hz
  rw [hy.option_iff_transcendental, Transcendental, not_not] at hnot
  exact IntermediateField.isAlgebraic_adjoin_iff.2 hnot

theorem ghost_is_polynomial_aeval {β idx_type_2 E Ω : Type} [Field E] [CharZero E] [Field Ω] [CharZero Ω] [Algebra E Ω] (W : idx_type_2 → Ω)
    (p : idx_type_2 → E) (e : β → idx_type_2) (y : β → Ω) (q : β → E) (hy : ∀ b, y b = W (e b)) (hq : ∀ b, q b = p (e b))
    (hind : AlgebraicIndependent ℚ y) {a : Ω} {n N : ℕ} (hnN : n ≤ N)
    (pred_trace : ∀ h : MvPolynomial idx_type_2 ℤ, bounded_height_number_field_structure N h → aeval W h ≠ 0 → aeval p h ≠ 0) (ha : bounded_dependence_with_constant n y a) :
    ∃ P : Polynomial (MvPolynomial β E), P.eval₂ (aeval y).toRingHom a = 0 ∧ aeval q P.leadingCoeff ≠ 0 := by
  obtain ⟨H, h_alg_indep_apply, h_second_component_16, h_coeff_degree_3⟩ := ha
  set transcendence_degree_inequalities := optionEquivLeft ℤ β H
  refine ⟨transcendence_degree_inequalities.map (MvPolynomial.map (Int.castRingHom E)), (eval_optionEquivLeft_aeval H a y).trans h_coeff_degree_3, ?_⟩
  have hinj : Function.Injective (MvPolynomial.map (Int.castRingHom E) : MvPolynomial β ℤ →+* MvPolynomial β E) :=
    MvPolynomial.map_injective _ (Int.cast_injective)
  rw [Polynomial.leadingCoeff_map_of_injective hinj, ← algebraMap_int_eq, aeval_map_algebraMap]
  have lead_coeff_ne_zero : transcendence_degree_inequalities.leadingCoeff ≠ 0 := fun h =>
    h_alg_indep_apply ((optionEquivLeft ℤ β).injective ((Polynomial.leadingCoeff_eq_zero.1 h).trans (map_zero _).symm))
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_alg_independent, -⟩ := bounded_poly_closure_properties_holds β idx_type_2 n N 0 0
  have hb : bounded_height_number_field_structure n transcendence_degree_inequalities.leadingCoeff := (h_alg_independent H h_second_component_16).2 _
  have h_b_le_n : bounded_height_number_field_structure N transcendence_degree_inequalities.leadingCoeff := (bounded_poly_closure_properties_holds β idx_type_2 n N transcendence_degree_inequalities.leadingCoeff 0).1 hnN hb
  obtain ⟨-, -, -, -, -, -, -, -, -, h_aeval_eq_12, -⟩ := bounded_poly_closure_properties_holds β idx_type_2 N N transcendence_degree_inequalities.leadingCoeff transcendence_degree_inequalities.leadingCoeff
  have term_tkwrsm : W ∘ e = y := funext fun b => (hy b).symm
  have hpe : p ∘ e = q := funext fun b => (hq b).symm
  have h1 := pred_trace (rename e transcendence_degree_inequalities.leadingCoeff) (h_aeval_eq_12 h_b_le_n e) (by
    rw [aeval_rename, term_tkwrsm]; exact aeval_nonzero_transfer hind lead_coeff_ne_zero)
  rwa [aeval_rename, hpe] at h1

theorem height_restrict_to_inl {α β K : Type} [CommRing K] {y₁ : α → K} {y₂ : β → K} {a : K} {n : ℕ}
    (h : bounded_dependence_with_constant n y₁ a) : bounded_dependence_with_constant n (Sum.elim y₁ y₂) a := by
  obtain ⟨H, h_alg_indep_apply, hb, hz⟩ := h
  obtain ⟨-, -, -, -, -, -, -, -, -, h_aeval_eq_12, -⟩ := bounded_poly_closure_properties_holds (Option α) (Option (α ⊕ β)) n n H H
  refine ⟨rename (Option.map Sum.inl) H, fun h0 => h_alg_indep_apply (rename_injective _ (Option.map_injective Sum.inl_injective)
    (by rw [h0, map_zero])), h_aeval_eq_12 hb _, ?_⟩
  have e : (fun o : Option (α ⊕ β) => o.elim a (Sum.elim y₁ y₂)) ∘ Option.map Sum.inl =
      fun o : Option α => o.elim a y₁ := by
    funext o; cases o <;> rfl
  rw [aeval_rename, e]
  exact hz

theorem derivation_formula_via_partial_derivatives_valuation_specialization_and_algebraic_independence {β L : Type} [Field L] [CharZero L] [Fintype β] [DecidableEq β] (D : Derivation ℚ L L)
    (P : MvPolynomial (Option β) ℤ) (a : L) (y : β → L) (b : β) (hD : ∀ s, D (y s) = if s = b then 1 else 0)
    (hP : aeval (fun o : Option β => o.elim a y) P = 0)
    (h0 : aeval (fun o : Option β => o.elim a y) (pderiv none P) ≠ 0) :
    D a = -aeval (fun o : Option β => o.elim a y) (pderiv (some b) P) /
      aeval (fun o : Option β => o.elim a y) (pderiv none P) := by
  have h := derivation_extension_and_kernel_structure.module_end_int_poly_commute (D.restrictScalars ℤ) (fun o : Option β => o.elim a y) P
  rw [hP, map_zero, Fintype.sum_option] at h
  simp only [Option.elim_none, Option.elim_some, Derivation.restrictScalars_apply, hD, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  rw [eq_div_iff h0]
  linear_combination (-1 : L) * h

end valuation_specialization_and_algebraic_independence

theorem main_result_2 : valuation_specialization_and_algebraic_independence := by
  intro G G' hG h_left_kernel_2 hL g γ ι E _ _ _ _ _ _ _ c x hcard
  classical
  obtain ⟨⟨-, -, h_intro_ctx, -, h_extra_param, -, h_invariant_2, -⟩, -⟩ := h_left_kernel_2
  obtain ⟨hlt, -, -, is_match_at, -⟩ := growth_hierarchy_axioms_holds G hG
  obtain ⟨m₀, Ω, _, _, _, W', T', hgm, measurable_g, homogeneous_submodule_as_span, h_t_upper, log_height_upper_bound_height_bounds_and_monotonicity, pred_trace⟩ :=
    hL g (γ ⊕ ι) E (Sum.elim c x) (by rw [Fintype.card_sum]; omega)
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap E Ω).injective
  have h_ceil_le : ∀ k ≤ 48, G^[k] (G (m₀ + 1)) ≤ G^[50] m₀ := by
    intro k hk
    have e1 : G^[k] (G (m₀ + 1)) = G^[k + 1] (m₀ + 1) := (Function.iterate_succ_apply G k (m₀ + 1)).symm
    have e2 : G^[k + 1] (G m₀) = G^[k + 2] m₀ := (Function.iterate_succ_apply G (k + 1) m₀).symm
    rw [e1]
    calc G^[k + 1] (m₀ + 1) ≤ G^[k + 1] (G m₀) := is_match_at _ _ _ _ le_rfl (hlt m₀)
      _ = G^[k + 2] m₀ := e2
      _ ≤ G^[50] m₀ := is_match_at _ _ _ _ (by omega) le_rfl
  have h_kernel_membership : g ≤ G (m₀ + 1) := le_trans hgm (le_trans (Nat.le_succ m₀) (hlt (m₀ + 1)).le)
  obtain ⟨N, hN⟩ : ∃ N, G^[50] m₀ = N := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, G (m₀ + 1) = m := ⟨_, rfl⟩
  rw [hN] at measurable_g pred_trace h_ceil_le
  rw [hm] at h_ceil_le h_kernel_membership
  have hmN : ∀ k ≤ 48, G^[k] m ≤ N := h_ceil_le
  have hmm : ∀ k, m ≤ G^[k] m := fun k => is_match_at 0 k m m (Nat.zero_le k) le_rfl
  have h_two_g_le_iter : ∀ b, 2 * b ≤ G b := fun b => le_trans
    (le_trans (by nlinarith) (Nat.pow_le_pow_right (by omega : 0 < b + 2) (by omega : 2 ≤ b + 2))) (hG.2 b)
  have h_g_bound_5 : 2 * G m ≤ N := le_trans (h_two_g_le_iter (G m)) (hmN 2 (by omega))
  obtain ⟨U, T, h_zmod2, h_wronskian_pair, h_wronskian_injective⟩ := exists_wronskian_pair_injective (fun j => W' (.inl j)) (fun i => W' (.inr i))
  set v' : U ⊕ T → Ω := Sum.elim (fun u : U => W' (.inl u)) fun t : T => W' (.inr t) with hv'
  let e : U ⊕ T → γ ⊕ ι := Sum.elim (fun u => .inl u) fun t => .inr t
  have h_valuation_bound_12 : ∀ s, v' s = W' (e s) := by rintro (s | s) <;> rfl
  have h_theta_transformations : AlgebraicIndependent E v' := h_zmod2.extendScalars E
  have hvU : AlgebraicIndependent ℚ (fun u : U => W' (.inl u)) := h_zmod2.comp Sum.inl Sum.inl_injective
  have h_card_eq_3 : U.card ≤ Fintype.card γ := Finset.card_le_univ U
  have finrank_eq_card_x : T.card ≤ Fintype.card ι := Finset.card_le_univ T
  have card_bound_9 : T'.card ≤ Fintype.card γ + Fintype.card ι := by
    have := Finset.card_le_univ T'; rwa [Fintype.card_sum] at this
  let B : alg_indep_data_algebraic_independence_bounding := { K := Ω, τ := T', y := fun t => W' t, indep := h_t_upper.1.restrictScalars (algebraMap ℚ E).injective }
  have h_bounded_dependence_24 : ∀ j, bounded_dependence_with_constant m (fun u : U => W' (.inl u)) (W' (.inl j)) := by
    intro j
    rw [← hm]
    refine h_intro_ctx B (m₀ + 1) (Option U) (fun o => o.elim (W' (.inl j)) fun u : U => W' (.inl u)) ⟨?_, ?_, ?_⟩ ?_
    · show Fintype.card T' ≤ m₀ + 1
      rw [Fintype.card_coe]; omega
    · rw [Fintype.card_option, Fintype.card_coe]; omega
    · rintro (_ | u) <;> exact evaluation_divisibility_monotone (Nat.le_succ _) (log_height_upper_bound_height_bounds_and_monotonicity _)
    · rw [hvU.option_iff_transcendental, Transcendental, not_not]; exact h_wronskian_pair j
  have bounded_dependence_7 : ∀ i, bounded_dependence_with_constant m v' (W' i) := by
    rintro (j | i)
    · exact height_restrict_to_inl (h_bounded_dependence_24 j)
    · rw [← hm]
      refine h_intro_ctx B (m₀ + 1) (Option (U ⊕ T)) (fun o => o.elim (W' (.inr i)) v') ⟨?_, ?_, ?_⟩ ?_
      · show Fintype.card T' ≤ m₀ + 1
        rw [Fintype.card_coe]; omega
      · rw [Fintype.card_option, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]; omega
      · rintro (_ | s)
        · exact evaluation_divisibility_monotone (Nat.le_succ _) (log_height_upper_bound_height_bounds_and_monotonicity _)
        · show bounded_dependence_with_constant (m₀ + 1) (fun t : T' => W' t) (v' s)
          rw [h_valuation_bound_12]; exact evaluation_divisibility_monotone (Nat.le_succ _) (log_height_upper_bound_height_bounds_and_monotonicity _)
      · rw [h_zmod2.option_iff_transcendental, Transcendental, not_not]; exact h_wronskian_injective i
  have hinl : ∀ j, ∃ P : Polynomial (MvPolynomial U E),
      P.eval₂ (aeval fun u : U => W' (.inl u)).toRingHom (W' (.inl j)) = 0 ∧
        aeval (fun u : U => c u) P.leadingCoeff ≠ 0 := fun j =>
    ghost_is_polynomial_aeval W' (Sum.elim c x) (fun u : U => .inl u) _ _ (fun _ => rfl) (fun _ => rfl) hvU (hmN 0 (by omega))
      pred_trace (h_bounded_dependence_24 j)
  have hinr : ∀ i, ∃ P : Polynomial (MvPolynomial (U ⊕ T) E),
      P.eval₂ (aeval v').toRingHom (W' (.inr i)) = 0 ∧
        aeval (Sum.elim (fun u : U => c u) fun t : T => x t) P.leadingCoeff ≠ 0 := fun i =>
    ghost_is_polynomial_aeval W' (Sum.elim c x) e v' _ h_valuation_bound_12 (by rintro (s | s) <;> rfl) h_zmod2 (hmN 0 (by omega)) pred_trace (bounded_dependence_7 (.inr i))
  obtain ⟨K₀, _, _, poly_family, h_bound_77, hadj, basis_ext_prop, h_transcendence_ext⟩ := existence_transcendence_basis_extension W' c x U T h_theta_transformations homogeneous_submodule_as_span hinl hinr
  have : CharZero K₀ := charZero_of_injective_algebraMap (algebraMap E K₀).injective
  set w : γ ⊕ ι → K₀ := Sum.elim (fun j => algebraMap E K₀ (c j)) poly_family with hw
  let F := gen W'
  let W : γ ⊕ ι → F := fun i => ⟨W' i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  have applied : ∀ f : MvPolynomial (γ ⊕ ι) ℤ, algebraMap F Ω (aeval W f) = aeval W' f := fun f =>
    (aeval_ring_hom_commute_polynomial_size_bounds (algebraMap F Ω) W f).symm
  have h_w_nonneg : ∀ f : MvPolynomial (γ ⊕ ι) ℤ, aeval W f ≠ 0 → aeval W' f ≠ 0 := fun f hf h0 =>
    hf ((algebraMap F Ω).injective ((applied f).trans (h0.trans (map_zero _).symm)))
  have hgen : gen W = ⊤ := by
    have is_unit_preserved_under_ring_map : (gen W).map F.val = F := by
      show (IntermediateField.adjoin ℚ (Set.range W)).map F.val = IntermediateField.adjoin ℚ (Set.range W')
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      rfl
    rw [← IntermediateField.comap_map F.val (gen W), is_unit_preserved_under_ring_map]
    exact eq_top_iff.2 fun y _ => y.2
  set v : U ⊕ T → F := Sum.elim (fun j : U => W (.inl j)) fun t : T => W (.inr t) with v_def_2
  have h_mul_self_sqrt : algebraMap F Ω ∘ v = v' := by funext s; rcases s with s | s <;> rfl
  have boolean_component_weight : AlgebraicIndependent ℚ v :=
    AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom ℚ F Ω) (by
      have hc : ⇑(IsScalarTower.toAlgHom ℚ F Ω) ∘ v = v' := by
        funext s; rcases s with s | s <;> rfl
      rw [hc]; exact h_zmod2)
  have h_alg_indep_inl : AlgebraicIndependent ℚ (fun u : U => W (.inl u)) := boolean_component_weight.comp Sum.inl Sum.inl_injective
  have hsize : ∀ i, bounded_dependence_with_constant m v (W i) := fun i =>
    algebraic_dependence_injective_pullback (algebraMap F Ω) (algebraMap F Ω).injective (by rw [h_mul_self_sqrt]; exact bounded_dependence_7 i)
  have h_bounded_dep_21 : ∀ j, bounded_dependence_with_constant m (fun u : U => W (.inl u)) (W (.inl j)) := fun j =>
    algebraic_dependence_injective_pullback (algebraMap F Ω) (algebraMap F Ω).injective (h_bounded_dependence_24 j)
  choose D hD using fun t : T => derivation_extension_and_kernel_structure.derivation_extends_on_alg_indep (E := ℚ) (C := F) (K := F) boolean_component_weight
    (Sum.elim (fun _ : U => (0 : F)) fun t' : T => if t = t' then 1 else 0)
  choose D₀ h_eventually_2 using fun t : T => derivation_extension_and_kernel_structure.derivation_extends_on_alg_indep (E := E) (C := K₀) (K := K₀) basis_ext_prop.1
    (fun t' : T => if t = t' then (1 : K₀) else 0)
  have h_forall_fin_4 : ∀ t j, D t (W (.inl j)) = 0 := by
    intro t j
    refine derivation_extension_and_kernel_structure.derivation_vanishes_on_adjoin_algebraic_derivation_extension_and_kernel_structure (D t) (S := Set.range fun u : U => W (.inl u)) ?_
      (approximant_is_algebraic h_alg_indep_inl (h_bounded_dep_21 j))
    rintro _ ⟨u, rfl⟩
    exact hD t (.inl u)
  have hspec : structure_equivalence_under_substitution W w := by
    intro f hf
    have h1 : aeval W' (MvPolynomial.map (algebraMap ℤ E) f) = 0 := by
      rw [aeval_map_algebraMap, ← applied, hf, map_zero]
    have h2 := h_bound_77 _ h1
    rwa [aeval_map_algebraMap] at h2
  obtain ⟨z, h_witness_84, h_fixed_point⟩ := chart_hom_existence W w hspec
  have hnz : ∀ h : MvPolynomial (γ ⊕ ι) ℤ, bounded_height_number_field_structure N h → aeval W h ≠ 0 → aeval w h ≠ 0 := fun h hb hW hw0 =>
    pred_trace h hb (h_w_nonneg h hW) (algebraic_dependence_transfer_valuation_specialization_and_algebraic_independence c poly_family x h_transcendence_ext h hw0)
  have h_witness_85 : ∀ i, W i ∈ z.A ∧ z.val (W i) = w i := by
    intro i
    have := h_witness_84 (X i) 1 (by simp)
    simpa using this
  have hquot : ∀ (a : F) (p q : MvPolynomial (γ ⊕ ι) ℤ), bounded_height_number_field_structure N p → bounded_height_number_field_structure N q → aeval W q ≠ 0 →
      aeval W q * a = aeval W p → a ∈ z.A ∧ (a ≠ 0 → z.val a ≠ 0) := by
    intro a p q hp hq zero_character_bounded_denominator hqa
    have ha : a = aeval W p / aeval W q := by rw [eq_div_iff zero_character_bounded_denominator, mul_comm]; exact hqa
    obtain ⟨hmem, complex_sign_to_zmod2⟩ := h_witness_84 p q (hnz q hq zero_character_bounded_denominator)
    refine ⟨by rw [ha]; exact hmem, fun ha0 => ?_⟩
    have hp0 : aeval W p ≠ 0 := fun h0 => ha0 (by rw [ha, h0, zero_div])
    rw [ha, complex_sign_to_zmod2]
    exact div_ne_zero (hnz p hp hp0) (hnz q hq zero_character_bounded_denominator)
  let B' : alg_indep_data_algebraic_independence_bounding := { K := F, τ := U ⊕ T, y := v, indep := boolean_component_weight }
  have h_b_le_n : ∀ k ≤ 48, ∀ h : MvPolynomial (γ ⊕ ι) ℤ, bounded_height_number_field_structure (G^[k] m) h → bounded_height_number_field_structure N h := fun k hk h hb =>
    (bounded_poly_closure_properties_holds _ Unit _ _ h h).1 (hmN k hk) hb
  have h_step : ∀ t i, D t (W i) ∈ z.A ∧ z.val (D t (W i)) = D₀ t (w i) := by
    intro t i
    obtain ⟨P, hPb, hP, h0⟩ := h_invariant_2 B' m (W i) (hsize i)
    let block_index_injection : Option (U ⊕ T) → γ ⊕ ι := fun o => o.elim i e
    have h_aeval_eq_12 : ∀ {L : Type} [CommRing L] (Z : γ ⊕ ι → L) (Q : MvPolynomial (Option (U ⊕ T)) ℤ),
        aeval Z (rename block_index_injection Q) = aeval (fun o : Option (U ⊕ T) => o.elim (Z i) fun s => Z (e s)) Q := by
      intro L _ Z Q
      have hc : Z ∘ block_index_injection = fun o : Option (U ⊕ T) => o.elim (Z i) fun s => Z (e s) := by
        funext o; cases o <;> rfl
      rw [aeval_rename, hc]
    have hyv : (fun o : Option (U ⊕ T) => o.elim (W i) v) = fun o => o.elim (W i) fun s => W (e s) := by
      funext o; rcases o with _ | s | s <;> rfl
    have hP' : aeval (fun o : Option (U ⊕ T) => o.elim (W i) fun s => W (e s)) P = 0 := by rw [← hyv]; exact hP
    have k_nonneg : aeval (fun o : Option (U ⊕ T) => o.elim (W i) fun s => W (e s)) (pderiv none P) ≠ 0 := by
      rw [← hyv]; exact h0
    have hb2 : ∀ o, bounded_height_number_field_structure N (rename block_index_injection (pderiv o P)) := by
      intro o
      obtain ⟨-, -, -, -, -, -, -, -, hpd, -⟩ := bounded_poly_closure_properties_holds (Option (U ⊕ T)) (γ ⊕ ι) (G m) (G m) P P
      obtain ⟨hmono, -, -, -, -, -, -, -, -, h_conj_witness, -⟩ :=
        bounded_poly_closure_properties_holds (Option (U ⊕ T)) (γ ⊕ ι) N N (pderiv o P) (pderiv o P)
      exact h_conj_witness ((bounded_poly_closure_properties_holds (Option (U ⊕ T)) Unit (2 * G m) N (pderiv o P) 0).1 h_g_bound_5 (hpd hPb o)) block_index_injection
    have h_finrank_le_3 := derivation_formula_via_partial_derivatives_valuation_specialization_and_algebraic_independence (D t) P (W i) (fun s => W (e s)) (.inr t) (by
      rintro (u | t')
      · show D t (v (.inl u)) = _
        rw [hD t (.inl u)]
        simp
      · refine (hD t (.inr t')).trans ?_
        exact if_congr ⟨fun h => by rw [h], fun h => (Sum.inr_injective h).symm⟩ rfl rfl) hP' k_nonneg
    have hB0 : aeval W (rename block_index_injection (pderiv none P)) ≠ 0 := by rw [h_aeval_eq_12]; exact k_nonneg
    have h_bound_14 : D t (W i) = aeval W (-rename block_index_injection (pderiv (some (.inr t)) P)) / aeval W (rename block_index_injection (pderiv none P)) := by
      rw [h_finrank_le_3, map_neg, h_aeval_eq_12, h_aeval_eq_12]
    obtain ⟨hmem, complex_sign_to_zmod2⟩ := h_witness_84 _ _ (hnz _ (hb2 none) hB0)
    refine ⟨by rw [h_bound_14]; exact hmem, ?_⟩
    have hP0 : aeval (fun o : Option (U ⊕ T) => o.elim (w i) fun s => w (e s)) P = 0 := by
      rw [← h_aeval_eq_12]; exact hspec _ (by rw [h_aeval_eq_12]; exact hP')
    have h_val_bound_13 : aeval (fun o : Option (U ⊕ T) => o.elim (w i) fun s => w (e s)) (pderiv none P) ≠ 0 := by
      rw [← h_aeval_eq_12]; exact hnz _ (hb2 none) hB0
    have hK0 := derivation_formula_via_partial_derivatives_valuation_specialization_and_algebraic_independence ((D₀ t).restrictScalars ℚ) P (w i) (fun s => w (e s)) (.inr t) (by
      rintro (u | t')
      · show D₀ t (algebraMap E K₀ (c u)) = _
        rw [Derivation.map_algebraMap]
        simp
      · refine (h_eventually_2 t t').trans ?_
        exact if_congr ⟨fun h => by rw [h], fun h => (Sum.inr_injective h).symm⟩ rfl rfl) hP0 h_val_bound_13
    rw [h_bound_14, complex_sign_to_zmod2]
    rw [Derivation.restrictScalars_apply] at hK0
    rw [hK0, map_neg, h_aeval_eq_12, h_aeval_eq_12]
  refine ⟨m, F, K₀, inferInstance, inferInstance, inferInstance, inferInstance, W, U, T, poly_family, D, D₀, z, ?_⟩
  refine ⟨h_kernel_membership, ?_, hgen, boolean_component_weight, hsize, fun t => ⟨h_forall_fin_4 t, fun t' => hD t (.inr t')⟩, ?_, ?_, hadj, basis_ext_prop, h_transcendence_ext,
    fun j => (h_witness_85 (.inl j)).2, fun l => (h_witness_85 (.inr l)).2, fun t a ha => h_fixed_point (D t) ((D₀ t).restrictScalars ℚ)
      (fun i => h_step t i) a ha, ?_⟩
  · calc G^[30] m ≤ N := hmN 30 (by omega)
      _ ≤ G' g := measurable_g
  · intro f hf
    have h1 : aeval W' (MvPolynomial.map (algebraMap ℤ E) f) = 0 := by
      rw [aeval_map_algebraMap, ← applied, hf, map_zero]
    have h2 := homogeneous_submodule_as_span _ h1
    rwa [aeval_map_algebraMap] at h2
  · intro h hb hW
    exact pred_trace h (h_b_le_n 30 (by omega) h hb) (h_w_nonneg h hW)
  · intro a ha
    obtain ⟨p, q, hp, hq, zero_character_bounded_denominator, hqa⟩ := h_extra_param B' (G^[25] m) (γ ⊕ ι) W a
      ⟨by show Fintype.card (U ⊕ T) ≤ _; rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
          exact le_trans (by omega) (le_trans h_kernel_membership (hmm 25)),
        by rw [Fintype.card_sum]; exact le_trans (by omega) (le_trans h_kernel_membership (hmm 25)),
        fun l => evaluation_divisibility_monotone (hmm 25) (hsize l)⟩ ha (by rw [hgen]; exact IntermediateField.mem_top)
    have h_g_iterate_2 : G (G^[25] m) = G^[26] m := (Function.iterate_succ_apply' G 25 m).symm
    rw [h_g_iterate_2] at hp hq
    exact hquot a p q (h_b_le_n 26 (by omega) p hp) (h_b_le_n 26 (by omega) q hq) zero_character_bounded_denominator hqa

end valuation_height_bounds_4.derivation_height_main
