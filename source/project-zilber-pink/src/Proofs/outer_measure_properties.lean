module

public import Proofs.zmod_approximation_equidistribution

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds
open normed_smul_metric_space

variable {Γ Δ Θ : Type}

theorem density_nonneg_equidistribution_zeta_properties_3 (A : saturation_set → Prop) : 0 ≤ probability_x A := measureReal_nonneg
theorem density_monotone_equidistribution_zeta_properties_3 {A B : saturation_set → Prop} (h : ∀ ω, A ω → B ω) : probability_x A ≤ probability_x B := measureReal_mono h
theorem probability_congr {A B : saturation_set → Prop} (h : ∀ ω, A ω ↔ B ω) : probability_x A = probability_x B :=
  congrArg probability_x (funext fun ω => propext (h ω))
theorem prob_of_false {A : saturation_set → Prop} (h : ∀ ω, ¬A ω) : probability_x A = 0 := by simp [probability_x, h]
theorem measure_subadditivity_union {A B C : saturation_set → Prop} {b c : ℝ} (hb : probability_x B ≤ b) (hc : probability_x C ≤ c)
    (h : ∀ ω, ¬B ω → ¬C ω → ¬A ω) : probability_x A ≤ b + c :=
  calc probability_x A ≤ probability_x fun ω => B ω ∨ C ω :=
        density_monotone_equidistribution_zeta_properties_3 fun ω hA => or_iff_not_imp_left.2 fun hB => not_not.1 fun hC => h ω hB hC hA
    _ ≤ probability_x B + probability_x C := measureReal_union_le _ _
    _ ≤ b + c := add_le_add hb hc
theorem outer_measure_subadditive_zmod_encode_decode {B C : saturation_set → Prop} {b c : ℝ} (hb : probability_x B ≤ b) (hc : probability_x C ≤ c) :
    probability_x (fun ω => B ω ∨ C ω) ≤ b + c :=
  measure_subadditivity_union hb hc fun _ hB hC h => h.elim hB hC
theorem outer_measure_neq_symm (Z Z' : saturation_set → Γ) : probability_x (fun ω => Z ω ≠ Z' ω) = probability_x fun ω => Z' ω ≠ Z ω :=
  probability_congr fun _ => ne_comm

macro "main_implication_chain_3_holds_equivalence_block_matrix_properties" : tactic =>
  `(tactic| (intro ω ω' h
             simp only [pair_height_add, coprimality_of_Z_up, inv_apply_2, real_span_lie, Prod.mk.injEq, Nat.cast_inj] at h ⊢
             simp [h]))
theorem Z_independent_of_itself (Z : saturation_set → Γ) : measurable_wrt Z Z := fun _ _ e => e
theorem array_satisfies_property_with_shift (Z : saturation_set → Γ) (Z' : saturation_set → Δ) : measurable_wrt Z (pair_height_add Z Z') := fun _ _ e => (Prod.mk.inj e).1
theorem Z_satisfies_property_with_shift (Z : saturation_set → Γ) (Z' : saturation_set → Δ) : measurable_wrt Z' (pair_height_add Z Z') :=
  fun _ _ e => (Prod.mk.inj e).2
theorem measurable_transitivity {Z : saturation_set → Γ} {Z' : saturation_set → Δ} {Z'' : saturation_set → Θ} (h : measurable_wrt Z Z')
    (h' : measurable_wrt Z' Z'') : measurable_wrt Z Z'' := fun ω ω' e => h ω ω' (h' ω ω' e)
theorem indep_pair_transitivity {Z : saturation_set → Γ} {Z' : saturation_set → Δ} {Z'' : saturation_set → Θ} (h : measurable_wrt Z Z'')
    (h' : measurable_wrt Z' Z'') : measurable_wrt (pair_height_add Z Z') Z'' := fun ω ω' e => Prod.ext (h ω ω' e) (h' ω ω' e)
theorem nonzero_additive_map_some_homogeneous_component [Nonempty Γ] {f : saturation_set → Γ} {Z : saturation_set → Δ} (h : measurable_wrt f Z) :
    ∃ κ : Δ → Γ, ∀ ω, f ω = κ (Z ω) :=
  ⟨Function.extend Z f fun _ => Classical.arbitrary Γ,
    fun ω => (Function.FactorsThrough.extend_apply h _ ω).symm⟩
theorem zmod_lift_measurable {q : ℕ} [NeZero q] (X : saturation_set → ZMod q) : measurable_wrt X (inv_apply_2 X) :=
  fun _ _ e => ZMod.val_injective q (Nat.cast_inj.1 e)

theorem indep_of_measurable_right {Z : saturation_set → Γ} {Z' : saturation_set → Δ} {Y : saturation_set → Θ} (h : Indep Z Z') (hY : measurable_wrt Y Z) :
    Indep Y Z' := h.mono hY (Z_independent_of_itself Z')
theorem indep_of_measurable_left {Z : saturation_set → Γ} {Z' : saturation_set → Δ} {Y : saturation_set → Θ} (h : Indep Z Z') (hY : measurable_wrt Y Z') :
    Indep Z Y := (indep_of_measurable_right h.symm hY).symm
theorem indep_pair_swap_sieve_projection_bounds {Z₁ : saturation_set → Γ} {Z₂ : saturation_set → Δ} {Z₃ : saturation_set → Θ} (h : Indep Z₁ (pair_height_add Z₂ Z₃))
    (h' : Indep Z₂ Z₃) : Indep Z₃ (pair_height_add Z₁ Z₂) := (h.shift_associativity h').1.symm
theorem lin_indep_pair_nonzero [Fintype Γ] [Fintype Δ] {E : saturation_set → Γ} {E' : saturation_set → Δ} (h : proper_analytic_action_data E) (h' : proper_analytic_action_data E')
    (hi : Indep E E') : proper_analytic_action_data (pair_height_add E E') := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h, h', hi⟩
theorem shift [Fintype Γ] [AddCommGroup Γ] {E f : saturation_set → Γ} {Z : saturation_set → Δ} (hE : proper_analytic_action_data E)
    (h : Indep E Z) (hf : measurable_wrt f Z) :
    proper_analytic_action_data (fun ω => E ω + f ω) ∧ Indep (fun ω => E ω + f ω) Z := by
  obtain ⟨κ, hκ⟩ := nonzero_additive_map_some_homogeneous_component hf
  simpa only [Equiv.coe_addRight, ← hκ] using h.apply_equiv_x hE fun z => Equiv.addRight (κ z)
theorem sub_preserves_uniform_and_independence [Fintype Γ] [AddCommGroup Γ] {E f : saturation_set → Γ} {Z : saturation_set → Δ} (hE : proper_analytic_action_data E)
    (h : Indep E Z) (hf : measurable_wrt f Z) :
    proper_analytic_action_data (fun ω => E ω - f ω) ∧ Indep (fun ω => E ω - f ω) Z := by
  simpa only [sub_eq_add_neg] using
    shift hE h (f := fun ω => -f ω) fun ω ω' e => congrArg Neg.neg (hf ω ω' e)
theorem zmod_scaled_shift_preserves_uniform_and_independence {q : ℕ} [NeZero q] {X : saturation_set → ZMod q} {V : saturation_set → ℤ} {Z : saturation_set → Δ} (hX : proper_analytic_action_data X)
    (h : Indep X Z) (hV : measurable_wrt V Z) : proper_analytic_action_data (coprimality_of_Z_up X V) ∧ Indep (coprimality_of_Z_up X V) Z :=
  shift hX h (f := fun ω => (V ω : ZMod q)) fun ω ω' e => congrArg _ (hV ω ω' e)
theorem independent_implies [Fintype Γ] {E E' : saturation_set → Γ} (h : proper_analytic_action_data E) (h' : proper_analytic_action_data E') :
    vector_disagreement_negligible E E' := fun c => (h.2 c).trans (h'.2 c).symm
theorem indep_triple_condition {A : saturation_set → Γ} {B : saturation_set → Δ} {E : saturation_set → Θ} (h : Indep B A)
    (hE : measurable_wrt E A) : conditionally_independent A (pair_height_add B E) E := by
  have h_applied_3 : Loc E := h.2.1.pair_relation_base hE
  refine ⟨h.2.1, h.1.pair_height_add h_applied_3, h_applied_3, fun c ⟨b, e'⟩ e => ?_⟩
  by_cases he : e' = e
  · rw [he]
    have h₁ : probability_x (fun ω => B ω = b ∧ A ω = c ∧ E ω = e) =
        probability_x (fun ω => B ω = b) * probability_x fun ω => A ω = c ∧ E ω = e :=
      independent_family_measure.indep_prob_mul (h.mono (Z_independent_of_itself B) (indep_pair_transitivity (Z_independent_of_itself A) hE))
        (· = b) fun x => x.1 = c ∧ x.2 = e
    have h₂ := (h.mono (Z_independent_of_itself B) hE).2.2 b e
    have l : probability_x (fun ω => A ω = c ∧ pair_height_add B E ω = (b, e) ∧ E ω = e) =
        probability_x fun ω => B ω = b ∧ A ω = c ∧ E ω = e :=
      probability_congr fun ω => by simp only [pair_height_add, Prod.mk.injEq]; tauto
    have r : probability_x (fun ω => pair_height_add B E ω = (b, e) ∧ E ω = e) = probability_x fun ω => B ω = b ∧ E ω = e :=
      probability_congr fun ω => by simp only [pair_height_add, Prod.mk.injEq]; tauto
    rw [l, r, h₁, h₂]
    ring
  · have z₁ : probability_x (fun ω => A ω = c ∧ pair_height_add B E ω = (b, e') ∧ E ω = e) = 0 :=
      prob_of_false fun ω hω => he ((congrArg Prod.snd hω.2.1).symm.trans hω.2.2)
    have z₂ : probability_x (fun ω => pair_height_add B E ω = (b, e') ∧ E ω = e) = 0 :=
      prob_of_false fun ω hω => he ((congrArg Prod.snd hω.1).symm.trans hω.2)
    rw [z₁, z₂, zero_mul, mul_zero]
theorem exists_uniform_disagreeing [Fintype Γ] {A : saturation_set → Δ} {B : saturation_set → Θ} {V E₀ : saturation_set → Γ} (h : Indep A B)
    (hV : measurable_wrt V A) (h₀ : proper_analytic_action_data E₀) : ∃ E : saturation_set → Γ, proper_analytic_action_data E ∧ Indep (pair_height_add E A) B ∧
      probability_x (fun ω => E ω ≠ V ω) ≤ probability_x fun ω => E₀ ω ≠ V ω := by
  obtain ⟨I, hI⟩ := h.1.pair_height_add h.2.1
  obtain ⟨I₀, hI₀⟩ := h₀.1
  have hc : Indep E₀ fun _ : saturation_set => () :=
    indep_of_disjoint_index_sets hI₀ (I' := ∅) (fun _ _ _ => rfl) (Finset.disjoint_empty_right _)
  obtain ⟨E, U, hU, hE, -, hle, hf⟩ := independent_extension_with_bound (h.1.pair_relation_base hV) h₀ hc I
  have hAB : Indep (coordinate_projection_probabilistic_independence_bounds U) (pair_height_add A B) :=
    indep_of_disjoint_index_sets (independent_family_measure.depends_on_projection U) hI hU.symm
  refine ⟨E, hE, (hAB.shift_associativity h).1.mono (fun ω ω' e => ?_) (Z_independent_of_itself B), hle⟩
  have e₂ : A ω = A ω' := congrArg Prod.snd e
  exact Prod.ext (hf ω ω' (Prod.ext (Prod.ext rfl (hV ω ω' e₂)) (congrArg Prod.fst e))) e₂

theorem zmod_lift_roundtrip_sieve_projection_bounds {q : ℕ} [NeZero q] (X : saturation_set → ZMod q) (ω : saturation_set) :
    ((inv_apply_2 X ω : ℤ) : ZMod q) = X ω := by simp [inv_apply_2]
theorem zmod_lift_nonneg {q : ℕ} (X : saturation_set → ZMod q) (ω : saturation_set) : (0 : ℝ) ≤ (inv_apply_2 X ω : ℝ) := by
  unfold inv_apply_2; positivity
theorem zmod_lift_le_q {q : ℕ} [NeZero q] (X : saturation_set → ZMod q) (ω : saturation_set) : (inv_apply_2 X ω : ℝ) ≤ q := by
  unfold inv_apply_2; exact_mod_cast (ZMod.val_lt (X ω)).le
theorem zmod_lift_abs_le_q {q : ℕ} [NeZero q] (X : saturation_set → ZMod q) (ω : saturation_set) : |(inv_apply_2 X ω : ℝ)| ≤ q :=
  (abs_of_nonneg (zmod_lift_nonneg X ω)).trans_le (zmod_lift_le_q X ω)

end entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds
