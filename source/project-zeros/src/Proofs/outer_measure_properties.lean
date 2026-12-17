module

public import Proofs.zmod_approximation_equidistribution

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds
open normed_smul_metric_space

variable {Γ Δ Θ : Type}

theorem nonneg_modular_update_probability (A : product_finite_type → Prop) : 0 ≤ probability_x A := measureReal_nonneg
theorem entropy_monotone_in_event {A B : product_finite_type → Prop} (h : ∀ ω, A ω → B ω) : probability_x A ≤ probability_x B := measureReal_mono h
theorem probability_congr {A B : product_finite_type → Prop} (h : ∀ ω, A ω ↔ B ω) : probability_x A = probability_x B :=
  congrArg probability_x (funext fun ω => propext (h ω))
theorem prob_of_false {A : product_finite_type → Prop} (h : ∀ ω, ¬A ω) : probability_x A = 0 := by simp [probability_x, h]
theorem measure_subadditivity_union {A B C : product_finite_type → Prop} {b c : ℝ} (hb : probability_x B ≤ b) (hc : probability_x C ≤ c)
    (h : ∀ ω, ¬B ω → ¬C ω → ¬A ω) : probability_x A ≤ b + c :=
  calc probability_x A ≤ probability_x fun ω => B ω ∨ C ω :=
        entropy_monotone_in_event fun ω hA => or_iff_not_imp_left.2 fun hB => not_not.1 fun hC => h ω hB hC hA
    _ ≤ probability_x B + probability_x C := measureReal_union_le _ _
    _ ≤ b + c := add_le_add hb hc
theorem density_subadditive_union {B C : product_finite_type → Prop} {b c : ℝ} (hb : probability_x B ≤ b) (hc : probability_x C ≤ c) :
    probability_x (fun ω => B ω ∨ C ω) ≤ b + c :=
  measure_subadditivity_union hb hc fun _ hB hC h => h.elim hB hC
theorem outer_measure_neq_symm (Z Z' : product_finite_type → Γ) : probability_x (fun ω => Z ω ≠ Z' ω) = probability_x fun ω => Z' ω ≠ Z ω :=
  probability_congr fun _ => ne_comm

macro "main_implication_chain_3_holds_equivalence_block_matrix_properti" : tactic =>
  `(tactic| (intro ω ω' h
             simp only [shifted_pair, shift_label, lift_vec_to_O, slice_by_fixed_q, Prod.mk.injEq, Nat.cast_inj] at h ⊢
             simp [h]))
theorem indep_self (Z : product_finite_type → Γ) : measurable_wrt Z Z := fun _ _ e => e
theorem indep_left (Z : product_finite_type → Γ) (Z' : product_finite_type → Δ) : measurable_wrt Z (shifted_pair Z Z') := fun _ _ e => (Prod.mk.inj e).1
theorem indep_right (Z : product_finite_type → Γ) (Z' : product_finite_type → Δ) : measurable_wrt Z' (shifted_pair Z Z') :=
  fun _ _ e => (Prod.mk.inj e).2
theorem relation_transitivity_componentwise_independence_bounds {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} {Z'' : product_finite_type → Θ} (h : measurable_wrt Z Z')
    (h' : measurable_wrt Z' Z'') : measurable_wrt Z Z'' := fun ω ω' e => h ω ω' (h' ω ω' e)
theorem weak_dependence_of_pair {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} {Z'' : product_finite_type → Θ} (h : measurable_wrt Z Z'')
    (h' : measurable_wrt Z' Z'') : measurable_wrt (shifted_pair Z Z') Z'' := fun ω ω' e => Prod.ext (h ω ω' e) (h' ω ω' e)
theorem measurable_factorization_sieve_projection_bounds_3 [Nonempty Γ] {f : product_finite_type → Γ} {Z : product_finite_type → Δ} (h : measurable_wrt f Z) :
    ∃ κ : Δ → Γ, ∀ ω, f ω = κ (Z ω) :=
  ⟨Function.extend Z f fun _ => Classical.arbitrary Γ,
    fun ω => (Function.FactorsThrough.extend_apply h _ ω).symm⟩
theorem zmod_lift_measurable {q : ℕ} [NeZero q] (X : product_finite_type → ZMod q) : measurable_wrt X (lift_vec_to_O X) :=
  fun _ _ e => ZMod.val_injective q (Nat.cast_inj.1 e)

theorem indep_of_measurable_right {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} {Y : product_finite_type → Θ} (h : Indep Z Z') (hY : measurable_wrt Y Z) :
    Indep Y Z' := h.mono hY (indep_self Z')
theorem indep_of_measurable_left {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} {Y : product_finite_type → Θ} (h : Indep Z Z') (hY : measurable_wrt Y Z') :
    Indep Z Y := (indep_of_measurable_right h.symm hY).symm
theorem indep_pair_swap_sieve_projection_bounds {Z₁ : product_finite_type → Γ} {Z₂ : product_finite_type → Δ} {Z₃ : product_finite_type → Θ} (h : Indep Z₁ (shifted_pair Z₂ Z₃))
    (h' : Indep Z₂ Z₃) : Indep Z₃ (shifted_pair Z₁ Z₂) := (h.associativity_x h').1.symm
theorem indep_pair_uniform [Fintype Γ] [Fintype Δ] {E : product_finite_type → Γ} {E' : product_finite_type → Δ} (h : uniform_random_variable E) (h' : uniform_random_variable E')
    (hi : Indep E E') : uniform_random_variable (shifted_pair E E') := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h, h', hi⟩
theorem shift [Fintype Γ] [AddCommGroup Γ] {E f : product_finite_type → Γ} {Z : product_finite_type → Δ} (hE : uniform_random_variable E)
    (h : Indep E Z) (hf : measurable_wrt f Z) :
    uniform_random_variable (fun ω => E ω + f ω) ∧ Indep (fun ω => E ω + f ω) Z := by
  obtain ⟨κ, hκ⟩ := measurable_factorization_sieve_projection_bounds_3 hf
  simpa only [Equiv.coe_addRight, ← hκ] using h.rel_update hE fun z => Equiv.addRight (κ z)
theorem sub_preserves_uniform_and_independence [Fintype Γ] [AddCommGroup Γ] {E f : product_finite_type → Γ} {Z : product_finite_type → Δ} (hE : uniform_random_variable E)
    (h : Indep E Z) (hf : measurable_wrt f Z) :
    uniform_random_variable (fun ω => E ω - f ω) ∧ Indep (fun ω => E ω - f ω) Z := by
  simpa only [sub_eq_add_neg] using
    shift hE h (f := fun ω => -f ω) fun ω ω' e => congrArg Neg.neg (hf ω ω' e)
theorem zmod_scaled_shift_preserves_uniform_and_independence {q : ℕ} [NeZero q] {X : product_finite_type → ZMod q} {V : product_finite_type → ℤ} {Z : product_finite_type → Δ} (hX : uniform_random_variable X)
    (h : Indep X Z) (hV : measurable_wrt V Z) : uniform_random_variable (shift_label X V) ∧ Indep (shift_label X V) Z :=
  shift hX h (f := fun ω => (V ω : ZMod q)) fun ω ω' e => congrArg _ (hV ω ω' e)
theorem independent_implies_2 [Fintype Γ] {E E' : product_finite_type → Γ} (h : uniform_random_variable E) (h' : uniform_random_variable E') :
    vector_disagreement_negligible E E' := fun c => (h.2 c).trans (h'.2 c).symm
theorem indep_triple_condition {A : product_finite_type → Γ} {B : product_finite_type → Δ} {E : product_finite_type → Θ} (h : Indep B A)
    (hE : measurable_wrt E A) : conditionally_independent A (shifted_pair B E) E := by
  have h_applied_2 : Loc E := h.2.1.pair_relation_base hE
  refine ⟨h.2.1, h.1.shifted_pair h_applied_2, h_applied_2, fun c ⟨b, e'⟩ e => ?_⟩
  by_cases he : e' = e
  · rw [he]
    have h₁ : probability_x (fun ω => B ω = b ∧ A ω = c ∧ E ω = e) =
        probability_x (fun ω => B ω = b) * probability_x fun ω => A ω = c ∧ E ω = e :=
      independent_family_measure.indep_prob_mul (h.mono (indep_self B) (weak_dependence_of_pair (indep_self A) hE))
        (· = b) fun x => x.1 = c ∧ x.2 = e
    have h₂ := (h.mono (indep_self B) hE).2.2 b e
    have l : probability_x (fun ω => A ω = c ∧ shifted_pair B E ω = (b, e) ∧ E ω = e) =
        probability_x fun ω => B ω = b ∧ A ω = c ∧ E ω = e :=
      probability_congr fun ω => by simp only [shifted_pair, Prod.mk.injEq]; tauto
    have r : probability_x (fun ω => shifted_pair B E ω = (b, e) ∧ E ω = e) = probability_x fun ω => B ω = b ∧ E ω = e :=
      probability_congr fun ω => by simp only [shifted_pair, Prod.mk.injEq]; tauto
    rw [l, r, h₁, h₂]
    ring
  · have z₁ : probability_x (fun ω => A ω = c ∧ shifted_pair B E ω = (b, e') ∧ E ω = e) = 0 :=
      prob_of_false fun ω hω => he ((congrArg Prod.snd hω.2.1).symm.trans hω.2.2)
    have z₂ : probability_x (fun ω => shifted_pair B E ω = (b, e') ∧ E ω = e) = 0 :=
      prob_of_false fun ω hω => he ((congrArg Prod.snd hω.1).symm.trans hω.2)
    rw [z₁, z₂, zero_mul, mul_zero]
theorem exists_uniform_disagreeing [Fintype Γ] {A : product_finite_type → Δ} {B : product_finite_type → Θ} {V E₀ : product_finite_type → Γ} (h : Indep A B)
    (hV : measurable_wrt V A) (h₀ : uniform_random_variable E₀) : ∃ E : product_finite_type → Γ, uniform_random_variable E ∧ Indep (shifted_pair E A) B ∧
      probability_x (fun ω => E ω ≠ V ω) ≤ probability_x fun ω => E₀ ω ≠ V ω := by
  obtain ⟨I, hI⟩ := h.1.shifted_pair h.2.1
  obtain ⟨I₀, hI₀⟩ := h₀.1
  have hc : Indep E₀ fun _ : product_finite_type => () :=
    indep_of_disjoint_index_sets hI₀ (I' := ∅) (fun _ _ _ => rfl) (Finset.disjoint_empty_right _)
  obtain ⟨E, U, hU, hE, -, hle, hf⟩ := independent_extension_with_bound (h.1.pair_relation_base hV) h₀ hc I
  have hAB : Indep (coordinate_projection_probabilistic_independence_bounds U) (shifted_pair A B) :=
    indep_of_disjoint_index_sets (independent_family_measure.depends_on_projection U) hI hU.symm
  refine ⟨E, hE, (hAB.associativity_x h).1.mono (fun ω ω' e => ?_) (indep_self B), hle⟩
  have e₂ : A ω = A ω' := congrArg Prod.snd e
  exact Prod.ext (hf ω ω' (Prod.ext (Prod.ext rfl (hV ω ω' e₂)) (congrArg Prod.fst e))) e₂

theorem zmod_lift_roundtrip_sieve_projection_bounds {q : ℕ} [NeZero q] (X : product_finite_type → ZMod q) (ω : product_finite_type) :
    ((lift_vec_to_O X ω : ℤ) : ZMod q) = X ω := by simp [lift_vec_to_O]
theorem zmod_lift_nonneg {q : ℕ} (X : product_finite_type → ZMod q) (ω : product_finite_type) : (0 : ℝ) ≤ (lift_vec_to_O X ω : ℝ) := by
  unfold lift_vec_to_O; positivity
theorem zmod_lift_le_q {q : ℕ} [NeZero q] (X : product_finite_type → ZMod q) (ω : product_finite_type) : (lift_vec_to_O X ω : ℝ) ≤ q := by
  unfold lift_vec_to_O; exact_mod_cast (ZMod.val_lt (X ω)).le
theorem zmod_lift_abs_le_q {q : ℕ} [NeZero q] (X : product_finite_type → ZMod q) (ω : product_finite_type) : |(lift_vec_to_O X ω : ℝ)| ≤ q :=
  (abs_of_nonneg (zmod_lift_nonneg X ω)).trans_le (zmod_lift_le_q X ω)

end entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds
