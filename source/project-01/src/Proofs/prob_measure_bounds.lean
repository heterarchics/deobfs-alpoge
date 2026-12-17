module

public import Proofs.empty_module_30

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability

variable {Γ Δ Θ : Type}

theorem density_nonneg_equidistribution_zeta_properties_2 (A : product_finite_type → Prop) : 0 ≤ probability_x A := measureReal_nonneg
theorem measure_le_one (A : product_finite_type → Prop) : probability_x A ≤ 1 := measureReal_le_one
theorem prob_mono_modular_update_probability {A B : product_finite_type → Prop} (h : ∀ ω, A ω → B ω) : probability_x A ≤ probability_x B := measureReal_mono h
theorem prob_congr_modular_update_probability_2 {A B : product_finite_type → Prop} (h : ∀ ω, A ω ↔ B ω) : probability_x A = probability_x B := congrArg probability_x (funext fun ω => propext (h ω))
theorem prob_empty {A : product_finite_type → Prop} (h : ∀ ω, ¬A ω) : probability_x A = 0 := by
  rw [probability_x, show {ω | A ω} = ∅ from Set.eq_empty_of_forall_notMem h, measureReal_empty]
theorem prob_univ : probability_x (fun _ => True) = 1 := by simp [probability_x]
theorem prob_compl_anti_mono {A B : product_finite_type → Prop} {τ : ℝ} (hB : probability_x (fun ω => ¬B ω) ≤ τ) (h : ∀ ω, B ω → A ω) :
    probability_x (fun ω => ¬A ω) ≤ τ := (prob_mono_modular_update_probability fun ω => mt (h ω)).trans hB
theorem prob_union_bound_modular_update_probability_2 {A B C : product_finite_type → Prop} (h : ∀ ω, ¬B ω → ¬C ω → ¬A ω) : probability_x A ≤ probability_x B + probability_x C :=
  calc probability_x A ≤ probability_x fun ω => B ω ∨ C ω := prob_mono_modular_update_probability fun ω hA => by_contra fun hn => h ω (hn ∘ .inl) (hn ∘ .inr) hA
    _ ≤ probability_x B + probability_x C := measureReal_union_le {ω | B ω} {ω | C ω}
theorem prob_map_one_sided (Z Z' : product_finite_type → Γ) (P : Γ → Prop) :
    probability_x (fun ω => P (Z ω)) ≤ probability_x (fun ω => P (Z' ω)) + probability_x fun ω => Z ω ≠ Z' ω :=
  prob_union_bound_modular_update_probability_2 fun _ h h' => not_not.1 h' ▸ h
theorem prob_map_two_sided (Z Z' : product_finite_type → Γ) (P : Γ → Prop) :
    |probability_x (fun ω => P (Z ω)) - probability_x fun ω => P (Z' ω)| ≤ probability_x fun ω => Z ω ≠ Z' ω := by
  have h := prob_map_one_sided Z' Z P
  rw [prob_congr_modular_update_probability_2 (A := fun ω => Z' ω ≠ Z ω) fun _ => ne_comm] at h
  exact abs_sub_le_iff.2 ⟨by linarith [prob_map_one_sided Z Z' P], by linarith⟩

theorem loc_pair_fst_snd {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : Loc Z) (h' : Loc Z') (f : Γ → Δ → Θ) :
    Loc fun ω => f (Z ω) (Z' ω) := (h.computable_pair_computable_function_closure_5_2 h').comp fun c => f c.1 c.2
theorem loc_const (c : Γ) : Loc fun _ : product_finite_type => c := ⟨∅, fun _ _ _ => rfl⟩
theorem local_predicate_measurable {A : product_finite_type → Prop} (h : Loc A) : MeasurableSet {ω | A ω} := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨g, rfl⟩ := dependsOn_iff_exists_comp.1 hI
  exact (Measurable.of_eval fun n => measurable_pi_apply n.1) (MeasurableSet.of_discrete (s := {x | g x}))
theorem prob_partition (A : product_finite_type → Prop) {B : product_finite_type → Prop} (hB : Loc B) :
    probability_x A = probability_x (fun ω => A ω ∧ B ω) + probability_x fun ω => A ω ∧ ¬B ω :=
  (measureReal_inter_add_sdiff (s := {ω | A ω}) (local_predicate_measurable hB)).symm
theorem prob_decomposition_by_local_variable {A : product_finite_type → Prop} {W : product_finite_type → Γ} (hA : Loc A) (hW : Loc W) {s : Finset Γ} (hs : ∀ ω, W ω ∈ s) :
    probability_x A = ∑ w ∈ s, probability_x fun ω => A ω ∧ W ω = w := by
  have e : {ω | A ω} = ⋃ w ∈ s, {ω | A ω ∧ W ω = w} := by
    ext ω
    simp [hs ω]
  rw [probability_x, e, measureReal_biUnion_finset]
  · rfl
  · exact fun w _ w' _ kernel_nonzero => Set.disjoint_left.2 fun ω h h' => kernel_nonzero (h.2.symm.trans h'.2)
  · exact fun w _ => local_predicate_measurable (loc_pair_fst_snd hA hW fun a b => a ∧ b = w)
theorem loc_finite_support {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : Loc Z) (h' : Loc Z') :
    ∃ I : Finset pair_index_type_entropy_decomposition_determinant, DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant) ∧ DependsOn Z' (I : Set pair_index_type_entropy_decomposition_determinant) :=
  let ⟨I, hI⟩ := h.computable_pair_computable_function_closure_5_2 h'
  ⟨I, fun _ _ e => congrArg Prod.fst (hI e), fun _ _ e => congrArg Prod.snd (hI e)⟩

theorem local_variable_independent_of_trivial {Z : product_finite_type → Γ} (h : Loc Z) : Indep Z fun _ => () :=
  ⟨h, loc_const _, fun _ _ => by simp [probability_x]⟩
theorem indep_trans_left {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} {Y : product_finite_type → Θ} (h : Indep Z Z') (hY : measurable_wrt Y Z) : Indep Y Z' :=
  h.mono hY fun _ _ e => e
theorem indep_trans_right {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} {Y : product_finite_type → Θ} (h : Indep Z Z') (hY : measurable_wrt Y Z') : Indep Z Y :=
  h.mono (fun _ _ e => e) hY
theorem indep_event_factorization {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : Indep Z Z') (P : Γ → Prop) (z : Δ) :
    probability_x (fun ω => P (Z ω) ∧ Z' ω = z) = probability_x (fun ω => P (Z ω)) * probability_x fun ω => Z' ω = z := by
  simpa using (indep_trans_left h (Y := fun ω => P (Z ω)) fun _ _ e => congrArg P e).2.2 True z
theorem indep_uniform_averaging [Fintype Γ] {E : product_finite_type → Γ} {Z : product_finite_type → Δ} (hE : proper_analytic_action_data E) (h : Indep E Z) (P : Δ → Γ → Prop) :
    probability_x (fun ω => P (Z ω) (E ω)) = 𝔼 c, probability_x fun ω => P (Z ω) c := by
  rw [prob_decomposition_by_local_variable (loc_pair_fst_snd h.2.1 h.1 P) h.1 fun ω => Finset.mem_univ (E ω), Fintype.expect_eq_sum_div_card,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [prob_congr_modular_update_probability_2 (B := fun ω => P (Z ω) c ∧ E ω = c) fun ω => and_congr_left fun e => by rw [e],
    indep_event_factorization h.symm (P · c) c, hE.2, mul_one_div]
open Classical in
theorem uniform_indicator_expectation [Fintype Γ] {E : product_finite_type → Γ} (hE : proper_analytic_action_data E) (P : Γ → Prop) :
    probability_x (fun ω => P (E ω)) = 𝔼 c, if P c then (1 : ℝ) else 0 := by
  rw [indep_uniform_averaging hE (local_variable_independent_of_trivial hE.1) fun _ c => P c]
  refine Finset.expect_congr rfl fun c _ => ?_
  by_cases hc : P c <;> simp [probability_x, hc]
open Classical in
theorem indep_uniform_cardinality_bound [Fintype Γ] {E : product_finite_type → Γ} {Z : product_finite_type → Δ} (hE : proper_analytic_action_data E) (h : Indep E Z) (P : Δ → Γ → Prop)
    {m : ℝ} (hm : ∀ ω, ((Finset.univ.filter (P (Z ω))).card : ℝ) ≤ m) :
    probability_x (fun ω => P (Z ω) (E ω)) ≤ m / Fintype.card Γ := by
  have hs : ∀ ω, Z ω ∈ h.2.1.delta_bounded_finite_range.toFinset := fun ω => by simp
  have house_one_le_one_house_function_and_theta_polynomials := prob_decomposition_by_local_variable (loc_const True) h.2.1 hs
  rw [prob_univ] at house_one_le_one_house_function_and_theta_polynomials
  rw [prob_decomposition_by_local_variable (loc_pair_fst_snd h.2.1 h.1 P) h.2.1 hs, ← mul_one (m / _), house_one_le_one_house_function_and_theta_polynomials, Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz => ?_
  obtain ⟨omega_singleton, rfl⟩ : z ∈ Set.range Z := by simpa using hz
  rw [prob_congr_modular_update_probability_2 (B := fun ω => P (Z omega_singleton) (E ω) ∧ Z ω = Z omega_singleton) fun ω => and_congr_left fun e => by rw [e],
    indep_event_factorization h, uniform_indicator_expectation hE, Fintype.expect_eq_sum_div_card, Finset.sum_boole]
  simp only [true_and]
  gcongr
  · exact density_nonneg_equidistribution_zeta_properties_2 _
  · exact hm omega_singleton

open Classical in
theorem coupling_existence_from_joint_proximity {Z : product_finite_type → Δ} {V V' : product_finite_type → Γ} (morphism_evaluation_at_points : Loc Z) (hV : Loc V) (hV' : Loc V') {τ : ℝ}
    (h : ∀ A : Set (Δ × Γ), probability_x (fun ω => (Z ω, V ω) ∈ A) - probability_x (fun ω => (Z ω, V' ω) ∈ A) ≤ τ) :
    ∃ k : equiv_relabeling_as_monodromy_matrix, loc_rename k Z = Z ∧ probability_x (fun ω => loc_rename k V' ω ≠ V ω) ≤ τ := by
  obtain ⟨I, hI, hI'⟩ := loc_finite_support (morphism_evaluation_at_points.computable_pair_computable_function_closure_5_2 hV) (morphism_evaluation_at_points.computable_pair_computable_function_closure_5_2 hV')
  obtain ⟨g, -, hg⟩ := approximate_renaming hI hI' h
  obtain ⟨good, cone_satisfaction_2⟩ : ∃ good : product_finite_type → Prop, good = fun ω => loc_rename g (computable_pair_computable_function_closure_5_2 Z V) ω = computable_pair_computable_function_closure_5_2 Z V' ω := ⟨_, rfl⟩
  have loc_good : Loc good := cone_satisfaction_2 ▸ loc_pair_fst_snd ((morphism_evaluation_at_points.computable_pair_computable_function_closure_5_2 hV).loc_rename g) (morphism_evaluation_at_points.computable_pair_computable_function_closure_5_2 hV') Eq
  set good_prop : product_finite_type → Prop := loc_rename g⁻¹ good
  have h_loc_reindexed_2 : Loc good_prop := loc_good.loc_rename g⁻¹
  have move : ∀ P : Δ × Γ → Prop, probability_x (fun ω => P (Z ω, V' ω) ∧ good ω) = probability_x fun ω => P (Z ω, V ω) ∧ good_prop ω := by
    intro P
    rw [← measure_invariant_under_reindexing g⁻¹ (loc_pair_fst_snd (morphism_evaluation_at_points.computable_pair_computable_function_closure_5_2 hV') loc_good fun c b => P c ∧ b)]
    refine prob_congr_modular_update_probability_2 fun ω => and_congr_left fun e => ?_
    have e' : computable_pair_computable_function_closure_5_2 Z V (g.1.symm (g.1 ω)) = computable_pair_computable_function_closure_5_2 Z V' (g.1 ω) := by
      rw [cone_satisfaction_2] at e
      exact e
    rw [Equiv.symm_apply_apply] at e'
    exact (iff_of_eq (congrArg P e')).symm
  have law : vector_disagreement_negligible (fun ω => (Z ω, if good ω then some (V' ω) else none))
      fun ω => (Z ω, if good_prop ω then some (V ω) else none) := by
    rintro ⟨z, _ | c⟩
    · have h₁ := prob_partition (fun ω => Z ω = z) loc_good
      have h₂ := prob_partition (fun ω => Z ω = z) h_loc_reindexed_2
      have h₃ := move fun c => c.1 = z
      simp only [Prod.mk.injEq, ite_eq_right_iff, reduceCtorEq, imp_false]
      linarith
    · simpa [and_assoc, and_comm, and_left_comm] using move fun c' => c' = (z, c)
  obtain ⟨k, hk⟩ := conj' (loc_pair_fst_snd (morphism_evaluation_at_points.computable_pair_computable_function_closure_5_2 hV') loc_good fun c b => (c.1, if b then some c.2 else none))
    (loc_pair_fst_snd (morphism_evaluation_at_points.computable_pair_computable_function_closure_5_2 hV) h_loc_reindexed_2 fun c b => (c.1, if b then some c.2 else none)) law
  refine ⟨k, funext fun ω => congrArg Prod.fst (congrFun hk ω), ?_⟩
  have ht_result : probability_x (fun ω => ¬good_prop ω) ≤ τ := (measure_invariant_under_reindexing g⁻¹ (loc_good.comp Not)).trans_le (cone_satisfaction_2 ▸ hg)
  refine prob_compl_anti_mono ht_result fun ω hω => ?_
  have e := congrArg Prod.snd (congrFun hk ω)
  simp only [Function.comp, ite_eq_left (show good_prop ω from hω), Option.ite_none_right_eq_some, Option.some.injEq] at e
  exact e.2

theorem exists_factorization_local_maps [Fintype Γ] [Nonempty Γ] {Z : product_finite_type → Δ} {V : product_finite_type → Γ} (morphism_evaluation_at_points : Loc Z) (hV : Loc V) {τ : ℝ}
    (h : ∀ A : Set (Δ × Γ), probability_x (fun ω => (Z ω, V ω) ∈ A) ≤ (𝔼 c : Γ, probability_x fun ω => (Z ω, c) ∈ A) + τ) :
    ∃ E : product_finite_type → Γ, proper_analytic_action_data E ∧ Indep E Z ∧ probability_x (fun ω => E ω ≠ V ω) ≤ τ := by
  obtain ⟨E, hE, hi⟩ := integer_module_rank_bound Γ morphism_evaluation_at_points
  obtain ⟨k, hk, hτ⟩ := coupling_existence_from_joint_proximity morphism_evaluation_at_points hV hE.1 (τ := τ) fun A => by
    rw [indep_uniform_averaging hE hi fun z c => (z, c) ∈ A]
    linarith [h A]
  exact ⟨loc_rename k E, hE.loc_rename k, hk ▸ hi.loc_rename k, hτ⟩

theorem independent_swap_bound [Fintype Γ] [Nonempty Γ] {L L' : product_finite_type → Δ} {V E : product_finite_type → Γ} (hL : Loc L) (hV : Loc V)
    (hE : proper_analytic_action_data E) (hi : Indep E L') : ∃ E' : product_finite_type → Γ, proper_analytic_action_data E' ∧ Indep E' L ∧
      probability_x (fun ω => E' ω ≠ V ω) ≤ probability_x (fun ω => E ω ≠ V ω) + 2 * probability_x fun ω => L ω ≠ L' ω := by
  refine exists_factorization_local_maps hL hV fun A => ?_
  have h₁ : probability_x (fun ω => (L ω, V ω) ∈ A) ≤ probability_x (fun ω => (L' ω, V ω) ∈ A) + probability_x fun ω => L ω ≠ L' ω :=
    prob_union_bound_modular_update_probability_2 fun _ h h' => not_not.1 h' ▸ h
  have h₂ : probability_x (fun ω => (L' ω, V ω) ∈ A) ≤ probability_x (fun ω => (L' ω, E ω) ∈ A) + probability_x fun ω => E ω ≠ V ω :=
    prob_union_bound_modular_update_probability_2 fun _ h h' => not_not.1 h' ▸ h
  have h₃ : (𝔼 c : Γ, probability_x fun ω => (L' ω, c) ∈ A) ≤
      𝔼 c : Γ, ((probability_x fun ω => (L ω, c) ∈ A) + probability_x fun ω => L ω ≠ L' ω) :=
    Finset.expect_le_expect fun c _ => prob_union_bound_modular_update_probability_2 fun _ h h' => not_not.1 h' ▸ h
  rw [Finset.expect_add_distrib, Fintype.expect_const] at h₃
  rw [indep_uniform_averaging hE hi fun z c => (z, c) ∈ A] at h₂
  linarith

theorem extend_independent_field [Fintype Γ] {Z : product_finite_type → Δ} {V E₀ : product_finite_type → Γ} (hV : Loc V) (h₀ : proper_analytic_action_data E₀) (hi : Indep E₀ Z)
    (I : Finset pair_index_type_entropy_decomposition_determinant) : ∃ (E : product_finite_type → Γ) (U : Finset pair_index_type_entropy_decomposition_determinant), Disjoint I U ∧ proper_analytic_action_data E ∧ Indep E Z ∧
      probability_x (fun ω => E ω ≠ V ω) ≤ probability_x (fun ω => E₀ ω ≠ V ω) ∧ measurable_wrt E (computable_pair_computable_function_closure_5_2 (computable_pair_computable_function_closure_5_2 Z V) (prime_homogeneity_conjecture U)) := by
  have hW := hi.2.1.computable_pair_computable_function_closure_5_2 hV
  have hc : conditionally_independent (computable_pair_computable_function_closure_5_2 Z V) E₀ (computable_pair_computable_function_closure_5_2 Z V) := by
    refine ⟨hW, h₀.1, hW, fun c z e => ?_⟩
    rcases eq_or_ne c e with rfl | kernel_nonzero
    · rw [prob_congr_modular_update_probability_2 (B := fun ω => E₀ ω = z ∧ computable_pair_computable_function_closure_5_2 Z V ω = c) (by tauto), mul_comm]
      simp only [and_self]
    · rw [prob_empty fun ω h => kernel_nonzero (h.1.symm.trans h.2.2),
        prob_empty (A := fun ω => computable_pair_computable_function_closure_5_2 Z V ω = c ∧ computable_pair_computable_function_closure_5_2 Z V ω = e) fun ω h => kernel_nonzero (h.1.symm.trans h.2),
        zero_mul, zero_mul]
  obtain ⟨I', hI'⟩ := hW
  obtain ⟨g, U, hU, hg, hf⟩ := hc.exists_equiv_of_measurable (fun _ _ e => e) (I := I ∪ I') (hI'.mono (by simp))
  have morphism_evaluation_at_points : loc_rename g Z = Z := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  have h_v_extra : loc_rename g V = V := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  refine ⟨loc_rename g E₀, U, hU.mono_left Finset.subset_union_left, h₀.loc_rename g, morphism_evaluation_at_points ▸ hi.loc_rename g, ?_, hf⟩
  rw [← measure_invariant_under_reindexing g (loc_pair_fst_snd h₀.1 hV Ne)]
  exact prob_mono_modular_update_probability fun ω h e => h (e.trans (congrFun h_v_extra ω))

end entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability
