module

public import Proofs.reindex_depends_on

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
variable {Γ Δ Θ : Type}

theorem image_preserves_automorphic_data (I : Finset pair_index_type_entropy_decomposition_determinant) : proper_analytic_action_data (prime_homogeneity_conjecture I) := by
  refine ⟨independent_family_measure.reindex_is_local I, fun c => ?_⟩
  rw [← independent_family_measure.perm_map_uniform I c, map_measureReal_apply (independent_family_measure.perm_measurable I) MeasurableSet.of_discrete]
  rfl

theorem proper_analytic_action_data.loc_rename [Fintype Γ] {E : product_finite_type → Γ} (h : proper_analytic_action_data E) (g : equiv_relabeling_as_monodromy_matrix) : proper_analytic_action_data (loc_rename g E) :=
  ⟨h.1.loc_rename g, fun c => (measure_invariant_under_reindexing g (h.1.comp (· = c))).trans (h.2 c)⟩

theorem proper_analytic_action_data.comp [Fintype Γ] [Fintype Δ] {E : product_finite_type → Γ} (h : proper_analytic_action_data E) {f : Γ → Δ} (hf : padic_max_norm_attainment f) :
    proper_analytic_action_data (f ∘ E) := by
  classical
  refine ⟨h.1.comp f, fun c => (independent_family_measure.uniform_variable_measure_eq_counting h (f · = c)).trans ?_⟩
  have hΓ : (Fintype.card Γ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨E 0⟩).ne'
  have hΔ : (Fintype.card Δ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨c⟩).ne'
  rw [holomorphic_function.probability_x, div_eq_div_iff hΓ hΔ, one_mul, ← hf c, Nat.cast_mul, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem equiv_preserves_independence_probabilistic_independence_bounds [Fintype Γ] [Fintype Δ] (e : Γ ≃ Δ) : padic_max_norm_attainment e := fun c => by
  have : Unique {a // e a = c} :=
    ⟨⟨⟨e.symm c, e.apply_symm_apply c⟩⟩, fun a => Subtype.ext (e.eq_symm_apply.2 a.2)⟩
  rw [Nat.card_unique, one_mul, Fintype.card_congr e]

theorem surj_hom_preserves_independence [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] [AddCommGroup Δ] (f : Γ →+ Δ)
    (hf : Function.Surjective f) : padic_max_norm_attainment f := fun c => by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.card_univ (α := Γ),
    Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ) fun _ _ => Finset.mem_univ _,
    Finset.sum_congr rfl fun c' _ => AddMonoidHom.card_fiber_eq_of_mem_range f (hf c') (hf c),
    Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

namespace independent_family_measure
theorem measurable_comp_equiv [Fintype Γ] [Fintype Δ] {E : product_finite_type → Γ} (h : proper_analytic_action_data E) (e : Γ ≃ Δ) : proper_analytic_action_data fun ω => e (E ω) :=
  h.comp (equiv_preserves_independence_probabilistic_independence_bounds e)

theorem indep_events_factor_probability {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : Indep Z Z') (P : Γ → Prop) (Q : Δ → Prop) :
    probability_x (fun ω => P (Z ω) ∧ Q (Z' ω)) = probability_x (fun ω => P (Z ω)) * probability_x fun ω => Q (Z' ω) := by
  classical
  obtain ⟨s, hs⟩ := local_variable_finite_range h.1
  obtain ⟨t, ht⟩ := local_variable_finite_range h.2.1
  rw [renaming_invariance_of_count (h.1.computable_pair_computable_function_closure_5_2 h.2.1) (fun x => P x.1 ∧ Q x.2) (s := s ×ˢ t) fun ω => Finset.mem_product.2 ⟨hs ω, ht ω⟩,
    renaming_invariance_of_count h.1 P hs, renaming_invariance_of_count h.2.1 Q ht, Finset.sum_mul_sum, ← Finset.sum_product', ← Finset.filter_product]
  refine Finset.sum_congr (by congr) fun x _ => ?_
  rw [← h.2.2]
  exact prob_congr_modular_update_probability_2 fun ω => Prod.ext_iff

theorem measurable_self (Z : product_finite_type → Γ) : measurable_wrt Z Z := fun _ _ e => e
theorem relation_left_projection (Z : product_finite_type → Γ) (Z' : product_finite_type → Δ) : measurable_wrt Z (computable_pair_computable_function_closure_5_2 Z Z') := fun _ _ e => congrArg Prod.fst e
theorem relation_right_projection (Z : product_finite_type → Γ) (Z' : product_finite_type → Δ) : measurable_wrt Z' (computable_pair_computable_function_closure_5_2 Z Z') := fun _ _ e => congrArg Prod.snd e

theorem indep_of_pair_fst [Fintype Γ] [Fintype Δ] {E : product_finite_type → Γ} {E' : product_finite_type → Δ} (h : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E E')) : proper_analytic_action_data E := by
  refine ⟨h.1.pair_is_dependent (relation_left_projection E E'), fun c => ?_⟩
  have hΔ : (Fintype.card Δ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨E' 0⟩).ne'
  rw [← probability_fiber_decomposition (h.1.pair_is_dependent (relation_right_projection E E')) (A := fun ω => E ω = c) (h.1.comp (·.1 = c)) (s := Finset.univ)
    fun _ _ => Finset.mem_univ _,
    Finset.sum_congr rfl fun z _ => (prob_congr_modular_update_probability_2 fun ω => and_comm.trans Prod.ext_iff.symm).trans (h.2 (c, z)),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul, mul_one_div,
    div_mul_cancel_right₀ hΔ, one_div]

theorem indep_of_pair_snd [Fintype Γ] [Fintype Δ] {E : product_finite_type → Γ} {E' : product_finite_type → Δ} (h : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E E')) : proper_analytic_action_data E' :=
  indep_of_pair_fst (measurable_comp_equiv h (Equiv.prodComm Γ Δ))
end independent_family_measure

theorem indep_pair_iff_probabilistic_independence_bounds_2 [Fintype Γ] [Fintype Δ] {E : product_finite_type → Γ} {E' : product_finite_type → Δ} :
    proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E E') ↔ proper_analytic_action_data E ∧ proper_analytic_action_data E' ∧ Indep E E' := by
  have card : (1 : ℝ) / Fintype.card (Γ × Δ) = 1 / Fintype.card Γ * (1 / Fintype.card Δ) := by
    rw [Fintype.card_prod, Nat.cast_mul, one_div_mul_one_div]
  constructor
  · intro h
    have h₁ := independent_family_measure.indep_of_pair_fst h
    have h₂ := independent_family_measure.indep_of_pair_snd h
    refine ⟨h₁, h₂, h₁.1, h₂.1, fun c z => ?_⟩
    rw [h₁.2, h₂.2, ← card, ← h.2 (c, z)]
    exact independent_family_measure.prob_congr_modular_update_probability_2 fun ω => (Prod.mk_inj).symm
  · rintro ⟨h₁, h₂, h⟩
    refine ⟨h₁.1.computable_pair_computable_function_closure_5_2 h₂.1, fun c => ?_⟩
    rw [card, ← h₁.2 c.1, ← h₂.2 c.2, ← h.2.2]
    exact independent_family_measure.prob_congr_modular_update_probability_2 fun ω => Prod.ext_iff

theorem indep_pi_family_iff {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    {E : ∀ α, product_finite_type → Γ α} : proper_analytic_action_data (fun ω α => E α ω) ↔ (∀ α, proper_analytic_action_data (E α)) ∧ mutually_independent E := by
  have card : (1 : ℝ) / Fintype.card (∀ α, Γ α) = ∏ α, (1 : ℝ) / Fintype.card (Γ α) := by simp
  constructor
  · intro h
    have h₁ : ∀ α, proper_analytic_action_data (E α) := fun α => independent_family_measure.indep_of_pair_fst (independent_family_measure.measurable_comp_equiv h (Equiv.piSplitAt α Γ))
    refine ⟨h₁, fun α => (h₁ α).1, fun c => ?_⟩
    rw [Finset.prod_congr rfl fun α _ => (h₁ α).2 (c α), ← card, ← h.2 c]
    exact independent_family_measure.prob_congr_modular_update_probability_2 fun ω => funext_iff.symm
  · rintro ⟨h₁, h⟩
    refine ⟨Loc.Sub_prod h.1, fun c => ?_⟩
    rw [card, ← Finset.prod_congr rfl fun α _ => (h₁ α).2 (c α), ← h.2]
    exact independent_family_measure.prob_congr_modular_update_probability_2 fun ω => funext_iff

theorem Indep.symm {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : Indep Z Z') : Indep Z' Z :=
  ⟨h.2.1, h.1, fun z c => by rw [mul_comm, ← h.2.2]; exact independent_family_measure.prob_congr_modular_update_probability_2 fun ω => and_comm⟩

theorem Indep.loc_rename {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : Indep Z Z') (g : equiv_relabeling_as_monodromy_matrix) : Indep (loc_rename g Z) (loc_rename g Z') := by
  refine ⟨h.1.loc_rename g, h.2.1.loc_rename g, fun c z => ?_⟩
  have e := measure_invariant_under_reindexing g ((h.1.computable_pair_computable_function_closure_5_2 h.2.1).comp fun x => x.1 = c ∧ x.2 = z)
  have e₁ := measure_invariant_under_reindexing g (h.1.comp (· = c))
  have e₂ := measure_invariant_under_reindexing g (h.2.1.comp (· = z))
  exact e.trans ((h.2.2 c z).trans (congrArg₂ (· * ·) e₁ e₂).symm)

theorem Indep.mono {Γ' Δ' : Type} {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} {Y : product_finite_type → Γ'} {Y' : product_finite_type → Δ'} (h : Indep Z Z')
    (hY : measurable_wrt Y Z) (hY' : measurable_wrt Y' Z') : Indep Y Y' := by
  refine ⟨h.1.pair_is_dependent hY, h.2.1.pair_is_dependent hY', fun c z => ?_⟩
  obtain ⟨P, hP⟩ := independent_family_measure.measurable_set_factors_through_independent_family_measure_2 (Z := Z) (A := fun ω => Y ω = c) fun ω ω' e => congrArg (· = c) (hY ω ω' e)
  obtain ⟨Q, hQ⟩ := independent_family_measure.measurable_set_factors_through_independent_family_measure_2 (Z := Z') (A := fun ω => Y' ω = z) fun ω ω' e => congrArg (· = z) (hY' ω ω' e)
  rw [hP, hQ, ← independent_family_measure.indep_events_factor_probability h]
  exact independent_family_measure.prob_congr_modular_update_probability_2 fun ω => by rw [congrFun hP ω, congrFun hQ ω]

theorem indep_of_disjoint_supports_probabilistic_independence_bounds {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} {I I' : Finset pair_index_type_entropy_decomposition_determinant} (h : DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant))
    (h' : DependsOn Z' (I' : Set pair_index_type_entropy_decomposition_determinant)) (hd : Disjoint I I') : Indep Z Z' :=
  ⟨⟨I, h⟩, ⟨I', h'⟩, fun c z => independent_family_measure.measure_independent_events (independent_family_measure.depends_on_composition h (independent_family_measure.relation_composition_right Z (· = c)))
    (independent_family_measure.depends_on_composition h' (independent_family_measure.relation_composition_right Z' (· = z))) hd⟩

theorem Indep.shift_assoc {Z₁ : product_finite_type → Γ} {Z₂ : product_finite_type → Δ} {Z₃ : product_finite_type → Θ} (h : Indep Z₁ (computable_pair_computable_function_closure_5_2 Z₂ Z₃)) (h' : Indep Z₂ Z₃) :
    Indep (computable_pair_computable_function_closure_5_2 Z₁ Z₂) Z₃ ∧ Indep Z₂ (computable_pair_computable_function_closure_5_2 Z₁ Z₃) := by
  have all : ∀ a b c, probability_x (fun ω => Z₁ ω = a ∧ computable_pair_computable_function_closure_5_2 Z₂ Z₃ ω = (b, c)) =
      probability_x (fun ω => Z₁ ω = a) * (probability_x (fun ω => Z₂ ω = b) * probability_x fun ω => Z₃ ω = c) := fun a b c => by
    rw [h.2.2, ← h'.2.2]
    exact congrArg _ (independent_family_measure.prob_congr_modular_update_probability_2 fun ω => Prod.ext_iff)
  have h₂ := h.mono (independent_family_measure.measurable_self Z₁) (independent_family_measure.relation_left_projection Z₂ Z₃)
  have h₃ := h.mono (independent_family_measure.measurable_self Z₁) (independent_family_measure.relation_right_projection Z₂ Z₃)
  refine ⟨⟨h.1.computable_pair_computable_function_closure_5_2 h'.1, h'.2.1, fun ⟨a, b⟩ c => ?_⟩, h'.1, h.1.computable_pair_computable_function_closure_5_2 h'.2.1, fun b ⟨a, c⟩ => ?_⟩
  · simp only [Prod.mk.injEq] at all ⊢
    rw [h₂.2.2, mul_assoc, ← all]
    exact independent_family_measure.prob_congr_modular_update_probability_2 fun ω => and_assoc
  · simp only [Prod.mk.injEq] at all ⊢
    rw [h₃.2.2, mul_left_comm, ← all]
    exact independent_family_measure.prob_congr_modular_update_probability_2 fun ω => and_left_comm

theorem Indep.shear_map [Fintype Γ] {E : product_finite_type → Γ} {Z : product_finite_type → Δ} (hE : proper_analytic_action_data E) (h : Indep E Z) (e : Δ → Γ ≃ Γ) :
    proper_analytic_action_data (fun ω => e (Z ω) (E ω)) ∧ Indep (fun ω => e (Z ω) (E ω)) Z := by
  have loc : Loc fun ω => e (Z ω) (E ω) := (h.1.computable_pair_computable_function_closure_5_2 h.2.1).comp fun x => e x.2 x.1
  have encoding_function : ∀ c z, probability_x (fun ω => e (Z ω) (E ω) = c ∧ Z ω = z) = 1 / Fintype.card Γ * probability_x fun ω => Z ω = z := by
    intro c z
    rw [← hE.2 ((e z).symm c), ← h.2.2]
    exact independent_family_measure.prob_congr_modular_update_probability_2 fun ω => and_congr_left fun hz => by rw [hz, Equiv.eq_symm_apply]
  have bool_generator : proper_analytic_action_data fun ω => e (Z ω) (E ω) := by
    refine ⟨loc, fun c => ?_⟩
    obtain ⟨s, hs⟩ := independent_family_measure.local_variable_finite_range h.2.1
    rw [← independent_family_measure.probability_fiber_decomposition h.2.1 (A := fun ω => e (Z ω) (E ω) = c) (loc.comp (· = c)) fun ω _ => hs ω,
      Finset.sum_congr rfl fun z _ => (independent_family_measure.prob_congr_modular_update_probability_2 fun ω => and_comm).trans (encoding_function c z),
      ← Finset.mul_sum, independent_family_measure.card_sum_equals_one h.2.1 hs, mul_one]
  exact ⟨bool_generator, loc, h.2.1, fun c z => by rw [encoding_function, bool_generator.2]⟩

namespace independent_family_measure
theorem independent_families_are_independent {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, product_finite_type → Γ α} {I : σ → Finset pair_index_type_entropy_decomposition_determinant}
    (h : ∀ α, DependsOn (Z α) (I α : Set pair_index_type_entropy_decomposition_determinant)) (hd : Pairwise fun α β => Disjoint (I α) (I β)) : mutually_independent Z := by
  classical
  refine ⟨fun α => ⟨I α, h α⟩, fun c => ?_⟩
  have key : ∀ s : Finset σ, probability_x (fun ω => ∀ α ∈ s, Z α ω = c α) = ∏ α ∈ s, probability_x fun ω => Z α ω = c α := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using measure_of_true fun _ => trivial
    | insert α s hα ih =>
      have dep : DependsOn (fun ω => ∀ β ∈ s, Z β ω = c β) ((s.biUnion I : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) :=
        fun ω ω' e => propext (forall₂_congr fun β hβ => by
          rw [h β fun n hn => e n (Finset.mem_biUnion.2 ⟨β, hβ, hn⟩)])
      rw [Finset.prod_insert hα, ← ih, ← measure_independent_events (depends_on_composition (h α) (relation_composition_right _ (· = c α))) dep
        ((Finset.disjoint_biUnion_right ..).2 fun β hβ => hd fun e => hα (e ▸ hβ))]
      exact prob_congr_modular_update_probability_2 fun ω => Finset.forall_mem_insert ..
  simpa using key Finset.univ

theorem local_transform_preserves_independence {Z : product_finite_type → Γ} (h : Loc Z) (g : equiv_relabeling_as_monodromy_matrix) : vector_disagreement_negligible (loc_rename g Z) Z := fun c => measure_invariant_under_reindexing g (h.comp (· = c))

theorem sigma_finite_independence_unique [Fintype Γ] {E E' : product_finite_type → Γ} (h : proper_analytic_action_data E) (h' : proper_analytic_action_data E') : vector_disagreement_negligible E E' :=
  fun c => (h.2 c).trans (h'.2 c).symm

theorem independent_pair_equivalence {Z Y : product_finite_type → Γ} {Z' Y' : product_finite_type → Δ} (h : Indep Z Z') (h' : Indep Y Y') (l : vector_disagreement_negligible Z Y)
    (l' : vector_disagreement_negligible Z' Y') : vector_disagreement_negligible (computable_pair_computable_function_closure_5_2 Z Z') (computable_pair_computable_function_closure_5_2 Y Y') := fun ⟨c, z⟩ => by
  simp only [Prod.mk.injEq]
  rw [h.2.2, h'.2.2, l, l']
end independent_family_measure

end entropy_decomposition_determinant.probabilistic_independence_bounds
