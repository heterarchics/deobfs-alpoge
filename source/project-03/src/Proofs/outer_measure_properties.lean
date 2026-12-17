module

public import Proofs.local_approximation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds
open normed_smul_metric_space

variable {Γ Δ Θ : Type}

theorem density_nonneg_equidistribution_zeta_properties_2 (A : product_finite_type → Prop) : 0 ≤ probability_x A := measureReal_nonneg
theorem prob_mono_modular_update_probability {A B : product_finite_type → Prop} (h : ∀ ω, A ω → B ω) : probability_x A ≤ probability_x B := measureReal_mono h
theorem prob_congr_modular_update_probability_2 {A B : product_finite_type → Prop} (h : ∀ ω, A ω ↔ B ω) : probability_x A = probability_x B := congrArg probability_x (funext fun ω => propext (h ω))
theorem prob_empty {A : product_finite_type → Prop} (h : ∀ ω, ¬A ω) : probability_x A = 0 := by
  rw [probability_x, show {ω | A ω} = ∅ from Set.eq_empty_of_forall_notMem h, measureReal_empty]
theorem prob_union_bound_modular_update_probability_2 {A B C : product_finite_type → Prop} {b c : ℝ} (hb : probability_x B ≤ b) (hc : probability_x C ≤ c) (h : ∀ ω, ¬B ω → ¬C ω → ¬A ω) :
    probability_x A ≤ b + c :=
  calc probability_x A ≤ probability_x fun ω => B ω ∨ C ω := prob_mono_modular_update_probability fun ω hA => by_contra fun hn => h ω (hn ∘ .inl) (hn ∘ .inr) hA
    _ ≤ probability_x B + probability_x C := measureReal_union_le {ω | B ω} {ω | C ω}
    _ ≤ b + c := add_le_add hb hc
theorem outer_measure_union_bound_sieve_projection_bounds_2 {B C : product_finite_type → Prop} {b c : ℝ} (hb : probability_x B ≤ b) (hc : probability_x C ≤ c) : probability_x (fun ω => B ω ∨ C ω) ≤ b + c :=
  prob_union_bound_modular_update_probability_2 hb hc fun _ hB hC => not_or.2 ⟨hB, hC⟩
theorem outer_measure_neq_symmetric (Z Z' : product_finite_type → Γ) : probability_x (fun ω => Z ω ≠ Z' ω) = probability_x fun ω => Z' ω ≠ Z ω := prob_congr_modular_update_probability_2 fun _ => ne_comm

macro "main_implication_chain_3_holds_equivalence_block_matrix_properti" : tactic =>
  `(tactic| (intro ω ω' h; simp only [computable_pair_computable_function_closure_5_2, shift_label, zmod_to_int_lift, int_to_zmod_reduction, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h]))

theorem measurable_self (Z : product_finite_type → Γ) : measurable_wrt Z Z := fun _ _ h => h
theorem relation_left_projection (Z : product_finite_type → Γ) (Z' : product_finite_type → Δ) : measurable_wrt Z (computable_pair_computable_function_closure_5_2 Z Z') := fun _ _ h => congrArg Prod.fst h
theorem relation_right_projection (Z : product_finite_type → Γ) (Z' : product_finite_type → Δ) : measurable_wrt Z' (computable_pair_computable_function_closure_5_2 Z Z') := fun _ _ h => congrArg Prod.snd h
theorem measurable_wrt_trans {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} {Z'' : product_finite_type → Θ} (h : measurable_wrt Z Z') (h' : measurable_wrt Z' Z'') : measurable_wrt Z Z'' :=
  fun ω ω' e => h ω ω' (h' ω ω' e)
theorem indep_pair_projection {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} {Z'' : product_finite_type → Θ} (h : measurable_wrt Z Z'') (h' : measurable_wrt Z' Z'') :
    measurable_wrt (computable_pair_computable_function_closure_5_2 Z Z') Z'' := fun ω ω' e => Prod.ext (h ω ω' e) (h' ω ω' e)
theorem measurable_factorization_sieve_projection_bounds_2 [Nonempty Γ] {f : product_finite_type → Γ} {Z : product_finite_type → Δ} (h : measurable_wrt f Z) : ∃ κ : Δ → Γ, ∀ ω, f ω = κ (Z ω) :=
  ⟨Function.extend Z f fun _ => Classical.arbitrary Γ, fun ω => (Function.FactorsThrough.extend_apply
    (fun a b e => h a b e) _ ω).symm⟩
theorem measurable_wrt_mod_reduction {q : ℕ} [NeZero q] (X : product_finite_type → ZMod q) : measurable_wrt X (zmod_to_int_lift X) := fun _ _ h =>
  ZMod.val_injective q (Nat.cast_injective (R := ℤ) h)

theorem indep_trans_left {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} {Y : product_finite_type → Θ} (h : Indep Z Z') (hY : measurable_wrt Y Z) : Indep Y Z' :=
  h.mono hY (measurable_self _)
theorem indep_trans_right {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} {Y : product_finite_type → Θ} (h : Indep Z Z') (hY : measurable_wrt Y Z') : Indep Z Y :=
  h.mono (measurable_self _) hY
theorem indep_join_swap {Z₁ : product_finite_type → Γ} {Z₂ : product_finite_type → Δ} {Z₃ : product_finite_type → Θ} (h : Indep Z₁ (computable_pair_computable_function_closure_5_2 Z₂ Z₃)) (h' : Indep Z₂ Z₃) :
    Indep Z₃ (computable_pair_computable_function_closure_5_2 Z₁ Z₂) := (h.shift_assoc h').1.symm
theorem indep_pair_join_finite [Fintype Γ] [Fintype Δ] {E : product_finite_type → Γ} {E' : product_finite_type → Δ} (h : uniform_random_variable E) (h' : uniform_random_variable E') (hi : Indep E E') :
    uniform_random_variable (computable_pair_computable_function_closure_5_2 E E') := indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨h, h', hi⟩
theorem shift [Fintype Γ] [AddCommGroup Γ] {E f : product_finite_type → Γ} {Z : product_finite_type → Δ} (hE : uniform_random_variable E) (h : Indep E Z)
    (hf : measurable_wrt f Z) : uniform_random_variable (fun ω => E ω + f ω) ∧ Indep (fun ω => E ω + f ω) Z := by
  obtain ⟨κ, hκ⟩ := measurable_factorization_sieve_projection_bounds_2 hf
  simpa only [Equiv.coe_addRight, ← hκ] using h.eval_succ_poly hE fun z => Equiv.addRight (κ z)
theorem neg_shift_preserves_independence [Fintype Γ] [AddCommGroup Γ] {E f : product_finite_type → Γ} {Z : product_finite_type → Δ} (hE : uniform_random_variable E) (h : Indep E Z)
    (hf : measurable_wrt f Z) : uniform_random_variable (fun ω => E ω - f ω) ∧ Indep (fun ω => E ω - f ω) Z := by
  simpa only [sub_eq_add_neg] using shift (f := fun ω => -f ω) hE h fun ω ω' e => congrArg Neg.neg (hf ω ω' e)
theorem mod_shift_preserves_independence {q : ℕ} [NeZero q] {X : product_finite_type → ZMod q} {V : product_finite_type → ℤ} {Z : product_finite_type → Δ} (hX : uniform_random_variable X) (h : Indep X Z)
    (hV : measurable_wrt V Z) : uniform_random_variable (shift_label X V) ∧ Indep (shift_label X V) Z :=
  shift hX h fun ω ω' e => congrArg Int.cast (hV ω ω' e)
theorem sigma_finite_independence_unique [Fintype Γ] {E E' : product_finite_type → Γ} (h : uniform_random_variable E) (h' : uniform_random_variable E') : vector_disagreement_negligible E E' :=
  fun c => (h.2 c).trans (h'.2 c).symm
theorem indep_preserves_equidistribution_under_shift {A : product_finite_type → Γ} {B : product_finite_type → Δ} {E : product_finite_type → Θ} (h : Indep B A) (hE : measurable_wrt E A) :
    conditionally_independent A (computable_pair_computable_function_closure_5_2 B E) E := by
  have lE := h.2.1.pair_is_dependent hE
  refine ⟨h.2.1, h.1.computable_pair_computable_function_closure_5_2 lE, lE, fun c ⟨b, e'⟩ e => ?_⟩
  rcases eq_or_ne e' e with rfl | kernel_nonzero
  · have h₁ := (indep_trans_right h (indep_pair_projection (measurable_self A) hE)).2.2 b (c, e')
    have h₂ := (indep_trans_right h hE).2.2 b e'
    simp only [computable_pair_computable_function_closure_5_2, Prod.mk.injEq] at h₁ ⊢
    rw [prob_congr_modular_update_probability_2 (B := fun ω => B ω = b ∧ A ω = c ∧ E ω = e') (by tauto), h₁,
      prob_congr_modular_update_probability_2 (A := fun ω => (B ω = b ∧ E ω = e') ∧ E ω = e') (B := fun ω => B ω = b ∧ E ω = e') (by tauto), h₂]
    ring
  · simp only [computable_pair_computable_function_closure_5_2, Prod.mk.injEq]
    rw [prob_empty (A := fun ω => A ω = c ∧ (B ω = b ∧ E ω = e') ∧ E ω = e) fun ω h => kernel_nonzero (h.2.1.2.symm.trans h.2.2),
      prob_empty (A := fun ω => (B ω = b ∧ E ω = e') ∧ E ω = e) fun ω h => kernel_nonzero (h.1.2.symm.trans h.2)]
    ring

theorem exists_equidistributed_sequence_minimizing_disagreement [Fintype Γ] {A : product_finite_type → Δ} {B : product_finite_type → Θ} {V E₀ : product_finite_type → Γ} (h : Indep A B) (hV : measurable_wrt V A)
    (h₀ : uniform_random_variable E₀) : ∃ E : product_finite_type → Γ, uniform_random_variable E ∧ Indep (computable_pair_computable_function_closure_5_2 E A) B ∧
      probability_x (fun ω => E ω ≠ V ω) ≤ probability_x fun ω => E₀ ω ≠ V ω := by
  obtain ⟨I, hI⟩ := h.1.computable_pair_computable_function_closure_5_2 h.2.1
  have triv : Indep E₀ fun _ => () := ⟨h₀.1, ⟨∅, fun _ _ _ => rfl⟩, fun c z => by simp [probability_x]⟩
  obtain ⟨E, U, hU, hE, -, hpr, hf⟩ := extend_independent_field (h.1.pair_is_dependent hV) h₀ triv I
  have hT : Indep (coordinate_projection_probabilistic_independence_bounds U) (computable_pair_computable_function_closure_5_2 A B) :=
    indep_of_disjoint_supports_probabilistic_independence_bounds (I := U) (fun ω ω' e => funext fun n => e n n.2) hI hU.symm
  refine ⟨E, hE, indep_trans_left (hT.shift_assoc h).1 (indep_pair_projection (measurable_wrt_trans hf ?_) (relation_right_projection _ _)), hpr⟩
  exact indep_pair_projection (indep_pair_projection (fun _ _ _ => rfl) (measurable_wrt_trans hV (relation_right_projection _ _))) (relation_left_projection _ _)

theorem int_lift_rounds_back_mod_q {q : ℕ} [NeZero q] (X : product_finite_type → ZMod q) (ω : product_finite_type) : ((zmod_to_int_lift X ω : ℤ) : ZMod q) = X ω := by simp [zmod_to_int_lift]
theorem int_lift_nonneg {q : ℕ} (X : product_finite_type → ZMod q) (ω : product_finite_type) : (0 : ℝ) ≤ (zmod_to_int_lift X ω : ℝ) := by simp [zmod_to_int_lift]
theorem int_lift_le_q {q : ℕ} [NeZero q] (X : product_finite_type → ZMod q) (ω : product_finite_type) : (zmod_to_int_lift X ω : ℝ) ≤ q := by
  rw [zmod_to_int_lift, Int.cast_natCast]
  exact_mod_cast (ZMod.val_lt (X ω)).le
theorem int_lift_abs_le_q {q : ℕ} [NeZero q] (X : product_finite_type → ZMod q) (ω : product_finite_type) : |(zmod_to_int_lift X ω : ℝ)| ≤ q := by
  rw [abs_of_nonneg (int_lift_nonneg X ω)]
  exact int_lift_le_q X ω

end entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds
