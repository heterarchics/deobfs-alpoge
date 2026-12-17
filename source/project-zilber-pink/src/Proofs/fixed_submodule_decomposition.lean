module
public import Proofs.quotient_seminorm_projection
public import Proofs.antisymmetric_measure

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

theorem intermediate_value_vanishing {Λ : Type*} [valued_complete_lattice Λ] (x : step_function_structure_entropy_decomposition_determinant Λ) (a b : ℝ) (hab : a < b) :
    ∃ c ∈ Set.Ioo a b, x.measure_m_equals_opaque_constant {c} = 0 := by
  have kernel_nonzero : MeasureTheory.volume (Set.Ioo a b) ≠ 0 := by
    rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.2 (sub_pos.2 hab)).ne'
  obtain ⟨c, hc, hc'⟩ := MeasureTheory.Measure.exists_mem_of_measure_ne_zero_of_ae kernel_nonzero
    (MeasureTheory.ae_restrict_of_ae (step_function_structure_entropy_decomposition_determinant.dual_step_coupling_integrals.atom_measure_vanishes_almost_everywhere x))
  exact ⟨c, hc, hc'⟩

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

def is_fixed_submodule (S : h.W.M.Sub Unit) : Prop := ∀ g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant, (h.W.act.hom g).app Unit S = S

structure is_fixed_decomposition (k : ℕ) (A : Fin k → h.W.M.Sub Unit) : Prop where
  fixed : ∀ j, h.is_fixed_submodule (A j)
  ne_bot : ∀ j, A j ≠ ⊥
  sum : ∀ T : h.W.M.Sub Unit, ∑ j, finite_strict_complete_distance.theta_log_map (T ⊓ A j) = finite_strict_complete_distance.theta_log_map T
  disjoint_spans_preserved : ∀ i j, i ≠ j → A i ⊓ A j = ⊥
  atom : ∀ S, h.is_fixed_submodule S → ∀ j, A j ⊓ S = ⊥ ∨ A j ⊓ S = A j

theorem action_preserves_top_bot (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) :
    (h.W.act.hom g).app Unit ⊤ = ⊤ ∧ (h.W.act.hom g).app Unit ⊥ = ⊥ := by
  have e : ∀ a, (h.W.act.hom g).app Unit ((0 : h.W.M.F).step a) = (0 : h.W.M.F).step a := fun a => by
    rw [← admissible_structure_entropy_decomposition_determinant.step_commutes_with_group_action_admissible_group_action, admissible_structure_entropy_decomposition_determinant.action_fixes_zero]
  have e0 := e 0
  have e1 := e 1
  rw [step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset, if_pos le_rfl] at e0
  rw [step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset, if_neg (by norm_num)] at e1
  exact ⟨e0, e1⟩

theorem action_compat_embedding (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (S : h.W.M.Sub Unit) :
    g • (step_function_structure_entropy_decomposition_determinant.lift_equiv S : h.W.M.F) = step_function_structure_entropy_decomposition_determinant.lift_equiv ((h.W.act.hom g).app Unit S) := by
  obtain ⟨ht, hb⟩ := h.action_preserves_top_bot g
  apply step_function_structure_entropy_decomposition_determinant.ext
  funext a
  rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, admissible_structure_entropy_decomposition_determinant.step_commutes_with_group_action_admissible_group_action]
  by_cases h0 : a ≤ 0
  · rw [step_function_structure_entropy_decomposition_determinant.step_eq_top_when_a_nonpos _ h0, step_function_structure_entropy_decomposition_determinant.step_eq_top_when_a_nonpos _ h0, ht]
  · by_cases h1 : a ≤ 1
    · rw [step_function_structure_entropy_decomposition_determinant.step_eq_self_when_a_in_zero_one _ (lt_of_not_ge h0) h1, step_function_structure_entropy_decomposition_determinant.step_eq_self_when_a_in_zero_one _ (lt_of_not_ge h0) h1]
    · rw [step_function_structure_entropy_decomposition_determinant.step_eq_bot_when_a_gt_one _ (lt_of_not_ge h1), step_function_structure_entropy_decomposition_determinant.step_eq_bot_when_a_gt_one _ (lt_of_not_ge h1), hb]

theorem is_principal_iff_irreducible (S : h.W.M.Sub Unit) : h.is_fixed_submodule S ↔ global_stabilizer (step_function_structure_entropy_decomposition_determinant.lift_equiv S : h.W.M.F) := by
  constructor
  · intro hS g
    rw [h.action_compat_embedding, hS g]
  · intro hS g
    have e := congrArg (fun y : h.W.M.F => y.step 1) ((h.action_compat_embedding g S).symm.trans (hS g))
    simpa only [step_function_structure_entropy_decomposition_determinant.step_eq_self_when_a_in_zero_one _ one_pos le_rfl] using e

theorem step_preserves_principal (p : h.W.M.F) (hp : global_stabilizer p) (a : ℝ) : h.is_fixed_submodule (p.step a) := fun g => by
  rw [← admissible_structure_entropy_decomposition_determinant.step_commutes_with_group_action_admissible_group_action, ← admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, hp g]

theorem inf_principal_is_principal {S T : h.W.M.Sub Unit} (hS : h.is_fixed_submodule S) (hT : h.is_fixed_submodule T) :
    h.is_fixed_submodule (S ⊓ T) := fun g => by
  have k : finite_strict_complete_distance.preserves_length (h.W.act.hom g) := h.W.log_bound_invariant g
  have e := k.phi_app_iInf (ι := Unit) (fun b : Bool => cond b S T)
  rw [iInf_bool_eq, iInf_bool_eq] at e
  simpa [hS g, hT g] using e

theorem weight_of_top_is_one : finite_strict_complete_distance.theta_log_map (⊤ : h.W.M.Sub Unit) = 1 := by
  rw [finite_strict_complete_distance.rank_top_formula, h.W.mass, Fintype.card_unit]; norm_num

theorem weight_nonneg_field_ext_galois_submodule (S : h.W.M.Sub Unit) : 0 ≤ finite_strict_complete_distance.theta_log_map S := by
  have := finite_strict_complete_distance.val_strictMono_x.monotone (bot_le : (⊥ : h.W.M.Sub Unit) ≤ S)
  rwa [finite_strict_complete_distance.rank_bot_zero] at this

theorem weight_pos_nontrivial (S : h.W.M.Sub Unit) (h0 : S ≠ ⊥) : 0 < finite_strict_complete_distance.theta_log_map S := by
  have := finite_strict_complete_distance.val_strictMono_x (bot_lt_iff_ne_bot.2 h0)
  rwa [finite_strict_complete_distance.rank_bot_zero] at this

theorem weight_pair_nonneg (S : h.W.M.Sub Unit) (y : h.W.M.F) (hy : ∀ a ≤ 0, y.step a = ⊤) :
    0 ≤ fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv S) y := by
  rw [step_function_structure_entropy_decomposition_determinant.inner_product_step_of_set]
  apply MeasureTheory.integral_nonneg
  intro a
  simp only [Pi.zero_apply]
  by_cases ha : a ≤ 0
  · simp only [hy a ha, inf_top_eq, if_pos ha, sub_self, le_refl]
  · rw [if_neg ha, sub_zero, finite_strict_complete_distance.val_unfold]
    exact h.weight_nonneg_field_ext_galois_submodule _

theorem weight_lower_bound_field_ext_galois_submodule (S : h.W.M.Sub Unit) (hS : h.is_fixed_submodule S) (h0 : S ≠ ⊥) :
    1 / (Fintype.card h.D : ℝ) ≤ finite_strict_complete_distance.theta_log_map S := by
  have hp : global_stabilizer (step_function_structure_entropy_decomposition_determinant.lift_equiv S : h.W.M.F) := (h.is_principal_iff_irreducible S).1 hS
  have e := h.sum_factorization_field_ext_galois_submodule_3 (step_function_structure_entropy_decomposition_determinant.lift_equiv S) hp (step_function_structure_entropy_decomposition_determinant.lift_equiv S)
  rw [finsum_eq_sum_of_fintype, step_function_structure_entropy_decomposition_determinant.step_mean_eq_val, finite_strict_complete_distance.val_unfold] at e
  have hnn : ∀ σ ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), 0 ≤ fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv S) (h.galois_action_on_W σ (step_function_structure_entropy_decomposition_determinant.lift_equiv S)) :=
    fun σ _ => h.weight_pair_nonneg S _ fun a ha => by
      rw [galois_action_on_W, step_function_structure_entropy_decomposition_determinant.map_step_eq_apply, step_function_structure_entropy_decomposition_determinant.step_eq_top_when_a_nonpos _ ha]; exact h.galois_action_preserves_top σ
  have h1 : fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv S) (h.galois_action_on_W 1 (step_function_structure_entropy_decomposition_determinant.lift_equiv S)) = finite_strict_complete_distance.theta_log_map S := by
    rw [(h.galois_action_is_group_action 1 1 _).2, step_function_structure_entropy_decomposition_determinant.pairing_of_L_eq_inf_val, inf_idem, finite_strict_complete_distance.val_unfold]
  have hle := Finset.single_le_sum hnn (Finset.mem_univ (1 : L ≃ₐ[ℚ] L))
  rw [h1, e] at hle
  have hpos := h.weight_pos_nontrivial S h0
  have h2 : 1 ≤ (Fintype.card h.D : ℝ) * finite_strict_complete_distance.theta_log_map S := by
    by_contra hc
    push_neg at hc
    nlinarith
  have hc : (0 : ℝ) < Fintype.card h.D := by
    by_contra hc
    push_neg at hc
    nlinarith
  exact (div_le_iff₀' hc).2 h2

theorem principal_complement_exists (S : h.W.M.Sub Unit) (hS : h.is_fixed_submodule S) :
    ∃ S', h.is_fixed_submodule S' ∧ S ⊓ S' = ⊥ ∧ ∀ T : h.W.M.Sub Unit, T = (T ⊓ S) ⊔ (T ⊓ S') := by
  have hp : global_stabilizer (step_function_structure_entropy_decomposition_determinant.lift_equiv S : h.W.M.F) := (h.is_principal_iff_irreducible S).1 hS
  obtain ⟨p', hp', h_le_two_s_minus_t, hsum⟩ := h.existence_of_dual_element _ hp
  obtain ⟨a, ⟨ha0, imaginary_part_inequality⟩, hla⟩ := intermediate_value_vanishing (step_function_structure_entropy_decomposition_determinant.lift_equiv S : h.W.M.F) 0 1 one_pos
  have reduce_polynomial_identity_to_S : (step_function_structure_entropy_decomposition_determinant.lift_equiv S : h.W.M.F).step a = S := step_function_structure_entropy_decomposition_determinant.step_eq_self_when_a_in_zero_one _ ha0 imaginary_part_inequality.le
  refine ⟨p'.step (-a), h.step_preserves_principal p' hp' _, ?_, fun T => ?_⟩
  · have hc := h_le_two_s_minus_t.is_compl hla
    rw [reduce_polynomial_identity_to_S] at hc
    exact hc.inf_eq_bot
  · have hk : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (step_function_structure_entropy_decomposition_determinant.lift_equiv S) p' T := hsum (step_function_structure_entropy_decomposition_determinant.lift_equiv T)
    have e := (h_le_two_s_minus_t.equality_characterization T).1 hk a hla
    rwa [reduce_polynomial_identity_to_S] at e


def orthogonal_family_def (k : ℕ) (A : Fin k → h.W.M.Sub Unit) : Prop :=
  (∀ j, h.is_fixed_submodule (A j)) ∧ (∀ j, A j ≠ ⊥) ∧ (∀ T : h.W.M.Sub Unit, ∑ j, finite_strict_complete_distance.theta_log_map (T ⊓ A j) = finite_strict_complete_distance.theta_log_map T) ∧
    ∀ i j, i ≠ j → A i ⊓ A j = ⊥

theorem orthogonal_family_card_bound {k : ℕ} {A : Fin k → h.W.M.Sub Unit} (hA : h.orthogonal_family_def k A) : k ≤ Fintype.card h.D := by
  obtain ⟨hf, hb, hs, -⟩ := hA
  have e := hs ⊤
  simp only [top_inf_eq] at e
  rw [h.weight_of_top_is_one] at e
  have hle : ∑ _j : Fin k, (1 / (Fintype.card h.D : ℝ)) ≤ ∑ j, finite_strict_complete_distance.theta_log_map (A j) :=
    Finset.sum_le_sum fun j _ => h.weight_lower_bound_field_ext_galois_submodule _ (hf j) (hb j)
  rw [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  have hd : (0 : ℝ) < Fintype.card h.D := by exact_mod_cast Fintype.card_pos_iff.2 h.b.index_nonempty
  rw [mul_one_div, div_le_one hd] at hle
  exact_mod_cast hle

theorem orthogonal_family_extend {k : ℕ} {A : Fin k → h.W.M.Sub Unit} (hA : h.orthogonal_family_def k A) (j : Fin k)
    (S : h.W.M.Sub Unit) (hS : h.is_fixed_submodule S) (h1 : A j ⊓ S ≠ ⊥) (h2 : A j ⊓ S ≠ A j) :
    ∃ B : Fin (k + 1) → h.W.M.Sub Unit, h.orthogonal_family_def (k + 1) B := by
  classical
  obtain ⟨hf, hb, hs, hd⟩ := hA
  obtain ⟨S', hS', h_eq_6, hsplit⟩ := h.principal_complement_exists S hS
  have hle : ∀ i, Function.update A j (A j ⊓ S) i ≤ A i := fun i => by
    by_cases hi : i = j
    · subst hi; rw [Function.update_self]; exact inf_le_left
    · rw [Function.update_of_ne hi]
  have hlg : ∀ T : h.W.M.Sub Unit,
      finite_strict_complete_distance.theta_log_map (T ⊓ A j) = finite_strict_complete_distance.theta_log_map (T ⊓ (A j ⊓ S)) + finite_strict_complete_distance.theta_log_map (T ⊓ (A j ⊓ S')) := by
    intro T
    have e := hsplit (T ⊓ A j)
    have hbot : (T ⊓ A j ⊓ S) ⊓ (T ⊓ A j ⊓ S') = ⊥ :=
      eq_bot_iff.2 (le_trans (inf_le_inf inf_le_right inf_le_right) h_eq_6.le)
    have m := finite_strict_complete_distance.rank_modular_law_matroid_filtration_valuation (T ⊓ A j ⊓ S) (T ⊓ A j ⊓ S')
    rw [← e, hbot, finite_strict_complete_distance.rank_bot_zero, add_zero] at m
    rw [m, inf_assoc, inf_assoc]
  have key : ∀ i, (A j ⊓ S') ⊓ Function.update A j (A j ⊓ S) i = ⊥ := by
    intro i
    by_cases hi : i = j
    · subst hi
      rw [Function.update_self]
      refine eq_bot_iff.2 (le_trans (inf_le_inf inf_le_right inf_le_right) ?_)
      rw [inf_comm]; exact h_eq_6.le
    · exact eq_bot_iff.2 (le_trans (inf_le_inf inf_le_left (hle i)) (hd j i (Ne.symm hi)).le)
  refine ⟨Fin.cons (A j ⊓ S') (Function.update A j (A j ⊓ S)), ?_, ?_, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa only [Fin.cons_zero] using h.inf_principal_is_principal (hf j) hS'
    · simp only [Fin.cons_succ]
      by_cases hi : i = j
      · subst hi; rw [Function.update_self]; exact h.inf_principal_is_principal (hf i) hS
      · rw [Function.update_of_ne hi]; exact hf i
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.cons_zero]
      intro e
      have e' := hsplit (A j)
      rw [e, sup_bot_eq] at e'
      exact h2 e'.symm
    · simp only [Fin.cons_succ]
      by_cases hi : i = j
      · subst hi; rw [Function.update_self]; exact h1
      · rw [Function.update_of_ne hi]; exact hb i
  · intro T
    have e1 : ∑ i, finite_strict_complete_distance.theta_log_map (T ⊓ Function.update A j (A j ⊓ S) i) =
        finite_strict_complete_distance.theta_log_map (T ⊓ (A j ⊓ S)) + ∑ i ∈ Finset.univ.erase j, finite_strict_complete_distance.theta_log_map (T ⊓ A i) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    have e2 := hs T
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hlg T] at e2
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [e1]
    linarith
  · intro i i' hii'
    induction i using Fin.cases with
    | zero =>
      induction i' using Fin.cases with
      | zero => exact absurd rfl hii'
      | succ i' => simpa only [Fin.cons_zero, Fin.cons_succ] using key i'
    | succ i =>
      induction i' using Fin.cases with
      | zero => simpa only [Fin.cons_zero, Fin.cons_succ, inf_comm] using key i
      | succ i' =>
        simp only [Fin.cons_succ]
        have kernel_nonzero : i ≠ i' := fun e => hii' (by rw [e])
        exact eq_bot_iff.2 (le_trans (inf_le_inf (hle i) (hle i')) (hd i i' kernel_nonzero).le)

theorem maximal_orthogonal_family_exists : ∃ k ≤ Fintype.card h.D, ∃ A : Fin k → h.W.M.Sub Unit, h.is_fixed_decomposition k A := by
  classical
  have hd : 1 ≤ Fintype.card h.D := Fintype.card_pos_iff.2 h.b.index_nonempty
  have hP1 : ∃ A : Fin 1 → h.W.M.Sub Unit, h.orthogonal_family_def 1 A := by
    refine ⟨fun _ => ⊤, fun _ g => (h.action_preserves_top_bot g).1, fun _ e => ?_, fun T => by simp, ?_⟩
    · have e0 : (⊤ : h.W.M.Sub Unit) = ⊥ := e
      have e' := h.weight_of_top_is_one
      rw [e0, finite_strict_complete_distance.rank_bot_zero] at e'
      norm_num at e'
    · intro i j hij
      exact absurd (Subsingleton.elim i j) hij
  obtain ⟨A, hA⟩ := Nat.findGreatest_spec (P := fun k => ∃ A : Fin k → h.W.M.Sub Unit, h.orthogonal_family_def k A) hd hP1
  refine ⟨_, Nat.findGreatest_le _, A, ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2, fun S hS j => ?_⟩⟩
  by_contra hc
  push_neg at hc
  obtain ⟨B, hB⟩ := h.orthogonal_family_extend hA j S hS hc.1 hc.2
  have := Nat.le_findGreatest (P := fun k => ∃ A : Fin k → h.W.M.Sub Unit, h.orthogonal_family_def k A)
    (h.orthogonal_family_card_bound hB) ⟨B, hB⟩
  omega

theorem step_vanishes_on_complete_family {k : ℕ} {A : Fin k → h.W.M.Sub Unit} (hA : h.is_fixed_decomposition k A) (q : h.W.M.F) (hq : global_stabilizer q)
    (h0 : ∀ j, fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv (A j)) q = 0) (a : ℝ) (ha : 0 < a) : q.step a = ⊥ := by
  have third_component_7 : ∀ j, q.step a ⊓ A j = ⊥ := by
    intro j
    rw [inf_comm]
    rcases hA.atom _ (h.step_preserves_principal q hq a) j with e | e
    · exact e
    · exfalso
      have h_single_le_sum : A j ≤ q.step a := by rw [← e]; exact inf_le_right
      have hpos := h.weight_pos_nontrivial _ (hA.ne_bot j)
      have hint := step_function_structure_entropy_decomposition_determinant.lattice_meet_integrable (A j) q
      have hic : MeasureTheory.Integrable ((Set.Ioc 0 a).indicator fun _ => finite_strict_complete_distance.theta_log_map (A j)) :=
        (MeasureTheory.integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).integrable_indicator
          measurableSet_Ioc
      have hmono : ∫ b, (Set.Ioc 0 a).indicator (fun _ => finite_strict_complete_distance.theta_log_map (A j)) b ≤
          ∫ b, (val (A j ⊓ q.step b) - if b ≤ 0 then val (A j) else 0) := by
        refine MeasureTheory.integral_mono hic hint fun b => ?_
        simp only [Set.indicator_apply, Set.mem_Ioc]
        by_cases hb : b ≤ a
        · have hm : A j ⊓ q.step b = A j := inf_eq_left.2 (h_single_le_sum.trans (q.anti hb))
          rw [hm]
          by_cases corollary_Q : b ≤ 0
          · rw [if_pos corollary_Q, if_neg (fun hh => absurd hh.1 (not_lt.2 corollary_Q)), sub_self]
          · rw [if_neg corollary_Q, if_pos ⟨lt_of_not_ge corollary_Q, hb⟩, sub_zero, finite_strict_complete_distance.val_unfold]
        · have corollary_Q : ¬ b ≤ 0 := fun hh => hb (hh.trans ha.le)
          rw [if_neg (fun hh => hb hh.2), if_neg corollary_Q, sub_zero, finite_strict_complete_distance.val_unfold]
          exact h.weight_nonneg_field_ext_galois_submodule _
      rw [MeasureTheory.integral_indicator_const _ measurableSet_Ioc, ← step_function_structure_entropy_decomposition_determinant.inner_product_step_of_set, h0 j,
        MeasureTheory.measureReal_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal ha.le, smul_eq_mul] at hmono
      nlinarith
  have e := hA.sum (q.step a)
  simp only [third_component_7, finite_strict_complete_distance.rank_bot_zero, Finset.sum_const_zero] at e
  by_contra kernel_nonzero
  exact (h.weight_pos_nontrivial _ kernel_nonzero).ne e

theorem complete_family_separates {k : ℕ} {A : Fin k → h.W.M.Sub Unit} (hA : h.is_fixed_decomposition k A) (p : h.W.M.F) (hp : global_stabilizer p)
    (h0 : ∀ j, fin_sum_inclusion p (step_function_structure_entropy_decomposition_determinant.lift_equiv (A j)) = 0) : p = 0 := by
  obtain ⟨p', hp', h_le_two_s_minus_t, hsum⟩ := h.existence_of_dual_element p hp
  have k_nonneg : ∀ j, fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv (A j)) p = 0 := fun j => by rw [hermitian_trace_form_symmetric]; exact h0 j
  have h1 : ∀ j, fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv (A j)) p' = 0 := fun j => by linarith [hsum (step_function_structure_entropy_decomposition_determinant.lift_equiv (A j)), k_nonneg j]
  have hpos := h.step_vanishes_on_complete_family hA p hp k_nonneg
  have h_diag_im_lower_bound := h.step_vanishes_on_complete_family hA p' hp' h1
  have hneg : ∀ a < 0, p.step a = ⊤ := by
    intro a ha
    obtain ⟨c, ⟨hac, hc0⟩, hlc⟩ := intermediate_value_vanishing p a 0 ha
    have hc := h_le_two_s_minus_t.is_compl hlc
    rw [h_diag_im_lower_bound (-c) (by linarith)] at hc
    have htop : p.step c = ⊤ := by simpa using hc.sup_eq_top
    exact top_le_iff.1 (by rw [← htop]; exact p.anti hac.le)
  apply step_function_structure_entropy_decomposition_determinant.ext
  funext a
  rw [step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset]
  split_ifs with ha
  · rcases ha.lt_or_eq with ha | ha
    · exact hneg a ha
    · rw [ha, p.left 0]
      exact le_antisymm le_top (le_iInf₂ fun b hb => (hneg b hb).ge)
  · exact hpos a (lt_of_not_ge ha)

theorem coordinate_eval_additivity_and_bound {k : ℕ} {A : Fin k → h.W.M.Sub Unit} (hA : h.is_fixed_decomposition k A) (x y : h.W.M.F) :
    (is_nonpositive_on_special_set x ↔ ∀ j, fin_sum_inclusion x (step_function_structure_entropy_decomposition_determinant.lift_equiv (A j)) = 0) ∧
      (∀ j, fin_sum_inclusion (x ⊞₂ y) (step_function_structure_entropy_decomposition_determinant.lift_equiv (A j)) = fin_sum_inclusion x (step_function_structure_entropy_decomposition_determinant.lift_equiv (A j)) + fin_sum_inclusion y (step_function_structure_entropy_decomposition_determinant.lift_equiv (A j))) ∧
      ∀ j, |fin_sum_inclusion x (step_function_structure_entropy_decomposition_determinant.lift_equiv (A j))| ≤ p_adic_norm_formula (proj_onto_set x) := by
  have hfix : ∀ j, global_stabilizer (step_function_structure_entropy_decomposition_determinant.lift_equiv (A j) : h.W.M.F) := fun j => (h.is_principal_iff_irreducible _).1 (hA.fixed j)
  have hpr : global_stabilizer (proj_onto_set x) := (h.quotient_map_is_additive_and_homogeneous x x 0 1).1
  refine ⟨⟨fun hx j => (h.zero_iff_projection_zero x).1 hx _ (hfix j), fun hx => (h.zero_iff_projection_zero x).2 fun p hp => ?_⟩,
    fun j => (h.bilinear_additivity_and_isometry _ (hfix j) x y).1, fun j => ?_⟩
  · have hz : proj_onto_set x = 0 := h.complete_family_separates hA (proj_onto_set x) hpr fun j => by
      rw [← h.quotient_map_preserves_seminorm_on_positive x _ (hfix j)]; exact hx j
    rw [h.quotient_map_preserves_seminorm_on_positive x p hp, hz, hermitian_trace_form_symmetric, inner_zero_right_normed_cone_structure_3]
  · rw [h.quotient_map_preserves_seminorm_on_positive x _ (hfix j)]
    have hn : p_adic_norm_formula (step_function_structure_entropy_decomposition_determinant.lift_equiv (A j) : h.W.M.F) ≤ 1 := by
      have e : p_adic_norm_formula (step_function_structure_entropy_decomposition_determinant.lift_equiv (A j) : h.W.M.F) ^ 2 ≤ 1 := by
        rw [← norm_sq_eq_sq_norm, step_function_structure_entropy_decomposition_determinant.pairing_of_L_eq_inf_val, inf_idem, finite_strict_complete_distance.val_unfold, ← h.weight_of_top_is_one]
        exact finite_strict_complete_distance.val_strictMono_x.monotone le_top
      nlinarith [norm_nonneg_normed_cone_structure_3 (step_function_structure_entropy_decomposition_determinant.lift_equiv (A j) : h.W.M.F)]
    calc |fin_sum_inclusion (proj_onto_set x) (step_function_structure_entropy_decomposition_determinant.lift_equiv (A j))| ≤ p_adic_norm_formula (proj_onto_set x) * p_adic_norm_formula (step_function_structure_entropy_decomposition_determinant.lift_equiv (A j) : h.W.M.F) := inner_le_norm_mul_norm_normed_cone_structure_3 _ _
      _ ≤ p_adic_norm_formula (proj_onto_set x) * 1 := mul_le_mul_of_nonneg_left hn (norm_nonneg_normed_cone_structure_3 _)
      _ = p_adic_norm_formula (proj_onto_set x) := mul_one _

end Ext

end additive_combinatorics_sieve.Field
