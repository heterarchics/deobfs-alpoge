module

public import Proofs.coordinate_dependence_reindex

@[expose] public section

open MeasureTheory

namespace entropy_decomposition_determinant.probabilistic_independence_bounds

variable {Γ Δ Θ : Type}

theorem indep_finset_family (I : Finset pair_index_type_entropy_decomposition_determinant) : uniform_random_variable (coordinate_projection_probabilistic_independence_bounds I) := ⟨independent_family_measure.reindex_is_local I, fun c => by
  rw [← independent_family_measure.uniform_measure_point_mass I c, MeasureTheory.map_measureReal_apply
    (independent_family_measure.uniform_measure_on_finite_set_is_measurable I) (measurableSet_singleton c)]; rfl⟩

theorem uniform_random_variable.loc_action [Fintype Γ] {E : product_finite_type → Γ} (h : uniform_random_variable E) (g : equiv_relabeling_as_monodromy_matrix) : uniform_random_variable (loc_action g E) :=
  ⟨Loc.loc_action h.1 g, fun c => h.2 c ▸ prob_action_invariant g (Loc.comp h.1 (· = c))⟩

theorem uniform_random_variable.comp [Fintype Γ] [Fintype Δ] {E : product_finite_type → Γ} (h : uniform_random_variable E) {f : Γ → Δ} (hf : uniform_fiber_cardinality f) :
    uniform_random_variable (f ∘ E) := by
  classical
  refine ⟨Loc.comp h.1 f, fun c => ?_⟩
  have hc : (Nat.card {a // f a = c} : ℝ) * Fintype.card Δ = Fintype.card Γ := mod_cast hf c
  have : Nonempty Γ := ⟨E (Classical.arbitrary product_finite_type)⟩; have : Nonempty Δ := ⟨c⟩
  rw [Function.comp_def, independent_family_measure.loc_expectation_finite_sum h.1 (f · = c) (s := .univ) (by simp)]
  simp [h.2, Nat.card_eq_fintype_card, Fintype.card_subtype] at hc ⊢
  field_simp; linarith

theorem equiv_is_valid [Fintype Γ] [Fintype Δ] (e : Γ ≃ Δ) : uniform_fiber_cardinality e := fun c => by
  simp [Nat.card_eq_fintype_card, Fintype.card_congr e, ← e.eq_symm_apply]

theorem surjective_add_hom_is_measurable [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] [AddCommGroup Δ] (f : Γ →+ Δ)
    (hf : Function.Surjective f) : uniform_fiber_cardinality f := fun c => by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.card_univ (α := Γ),
    Finset.card_eq_sum_card_fiberwise (f := f) (s := .univ) (t := .univ) (by simp),
    Finset.sum_congr rfl fun d _ => AddMonoidHom.card_fiber_eq_of_mem_range f (hf d) (hf c)]
  simp [mul_comm]

namespace independent_family_measure

theorem indep_equiv_map [Fintype Γ] [Fintype Δ] {E : product_finite_type → Γ} (h : uniform_random_variable E) (e : Γ ≃ Δ) :
    uniform_random_variable fun ω => e (E ω) := uniform_random_variable.comp h (equiv_is_valid e)

theorem indep_prob_mul {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : Indep Z Z') (P : Γ → Prop) (Q : Δ → Prop) :
    probability_x (fun ω => P (Z ω) ∧ Q (Z' ω)) = probability_x (fun ω => P (Z ω)) * probability_x fun ω => Q (Z' ω) := by
  classical
  obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := And.intro (local_variable_finite_range h.1) (local_variable_finite_range h.2.1)
  change (probability_x fun ω => P (shifted_pair Z Z' ω).1 ∧ Q (shifted_pair Z Z' ω).2) = _
  rw [loc_expectation_finite_sum (Loc.shifted_pair h.1 h.2.1) (fun x => P x.1 ∧ Q x.2) (s := s ×ˢ t)
    (fun ω => Finset.mem_product.2 ⟨hs ω, ht ω⟩), loc_expectation_finite_sum h.1 P hs, loc_expectation_finite_sum h.2.1 Q ht,
    Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_congr (by ext; simp [and_and_and_comm]) fun x _ => ?_
  rw [← h.2.2]; exact probability_congr fun ω => Prod.ext_iff

theorem indep_self (Z : product_finite_type → Γ) : measurable_wrt Z Z := fun _ _ h => h

theorem indep_left (Z : product_finite_type → Γ) (Z' : product_finite_type → Δ) : measurable_wrt Z (shifted_pair Z Z') :=
  fun _ _ h => congrArg Prod.fst h

theorem indep_right (Z : product_finite_type → Γ) (Z' : product_finite_type → Δ) : measurable_wrt Z' (shifted_pair Z Z') :=
  fun _ _ h => congrArg Prod.snd h

theorem indep_fst [Fintype Γ] [Fintype Δ] {E : product_finite_type → Γ} {E' : product_finite_type → Δ} (h : uniform_random_variable (shifted_pair E E')) :
    uniform_random_variable E := uniform_random_variable.comp h (f := Prod.fst) fun c => by
  rw [Nat.card_congr (⟨fun a => a.1.2, fun d => ⟨(c, d), rfl⟩, by rintro ⟨⟨_, _⟩, rfl⟩; rfl,
    fun _ => rfl⟩ : {a : Γ × Δ // a.1 = c} ≃ Δ), Nat.card_eq_fintype_card, Fintype.card_prod,
    mul_comm]

theorem pair_independent_snd [Fintype Γ] [Fintype Δ] {E : product_finite_type → Γ} {E' : product_finite_type → Δ} (h : uniform_random_variable (shifted_pair E E')) :
    uniform_random_variable E' := indep_fst (E' := E) (indep_equiv_map h (Equiv.prodComm Γ Δ))

end independent_family_measure

theorem indep_pair_iff_probabilistic_independence_bounds_3 [Fintype Γ] [Fintype Δ] {E : product_finite_type → Γ} {E' : product_finite_type → Δ} :
    uniform_random_variable (shifted_pair E E') ↔ uniform_random_variable E ∧ uniform_random_variable E' ∧ Indep E E' := by
  have hcard : (1 : ℝ) / Fintype.card (Γ × Δ) = 1 / Fintype.card Γ * (1 / Fintype.card Δ) := by
    rw [Fintype.card_prod, Nat.cast_mul, one_div_mul_one_div]
  have det_ne_eventually (c : Γ) (z : Δ) : (probability_x fun ω => shifted_pair E E' ω = (c, z)) =
      probability_x fun ω => E ω = c ∧ E' ω = z := independent_family_measure.probability_congr fun _ => Prod.ext_iff
  refine ⟨fun h => ?_, fun ⟨h₁, h₂, _, _, hind⟩ => ⟨Loc.shifted_pair h₁.1 h₂.1, fun a => ?_⟩⟩
  · obtain ⟨h₁, h₂⟩ := And.intro (independent_family_measure.indep_fst h) (independent_family_measure.pair_independent_snd h)
    exact ⟨h₁, h₂, h₁.1, h₂.1, fun c z => by rw [← det_ne_eventually, h.2 (c, z), h₁.2 c, h₂.2 z, hcard]⟩
  · rw [det_ne_eventually, hind a.1 a.2, h₁.2, h₂.2, hcard]

theorem indep_pi_iff {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    {E : ∀ α, product_finite_type → Γ α} : uniform_random_variable (fun ω α => E α ω) ↔ (∀ α, uniform_random_variable (E α)) ∧ mutually_independent E := by
  have det_ne_eventually (c : (α : σ) → Γ α) : (probability_x fun ω => (fun α => E α ω) = c) =
      probability_x fun ω => ∀ α, E α ω = c α := independent_family_measure.probability_congr fun _ => funext_iff
  have hcard : (1 : ℝ) / Fintype.card ((α : σ) → Γ α) = ∏ α, (1 : ℝ) / Fintype.card (Γ α) := by
    rw [Fintype.card_pi, Nat.cast_prod, Finset.prod_div_distrib, Finset.prod_const_one]
  refine ⟨fun h => ?_, fun ⟨hE, _, hind⟩ => ⟨Loc.iInf_mem_x fun α => (hE α).1, fun c => ?_⟩⟩
  · have hE : ∀ α, uniform_random_variable (E α) := fun α =>
      independent_family_measure.indep_fst (E' := fun ω (j : {j // j ≠ α}) => E j ω)
        (independent_family_measure.indep_equiv_map h (Equiv.piSplitAt α Γ))
    refine ⟨hE, fun α => (hE α).1, fun c => ?_⟩
    rw [← det_ne_eventually, h.2 c, hcard]
    exact Finset.prod_congr rfl fun α _ => ((hE α).2 (c α)).symm
  · rw [det_ne_eventually, hind c, hcard]
    exact Finset.prod_congr rfl fun α _ => (hE α).2 (c α)

theorem Indep.symm {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : Indep Z Z') : Indep Z' Z :=
  ⟨h.2.1, h.1, fun z c => by rw [independent_family_measure.probability_congr fun _ => and_comm, h.2.2 c z, mul_comm]⟩

theorem Indep.loc_action {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : Indep Z Z') (g : equiv_relabeling_as_monodromy_matrix) :
    Indep (loc_action g Z) (loc_action g Z') :=
  ⟨Loc.loc_action h.1 g, Loc.loc_action h.2.1 g, fun c z => (prob_action_invariant g (Loc.comp (Loc.shifted_pair h.1 h.2.1) fun a =>
    a.1 = c ∧ a.2 = z)).trans ((h.2.2 c z).trans (congrArg₂ (· * ·)
      (prob_action_invariant g (Loc.comp h.1 (· = c))).symm (prob_action_invariant g (Loc.comp h.2.1 (· = z))).symm))⟩

theorem Indep.mono {Γ' Δ' : Type} {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} {Y : product_finite_type → Γ'} {Y' : product_finite_type → Δ'}
    (h : Indep Z Z') (hY : measurable_wrt Y Z) (hY' : measurable_wrt Y' Z') : Indep Y Y' := by
  refine ⟨Loc.pair_relation_base h.1 hY, Loc.pair_relation_base h.2.1 hY', fun c z => ?_⟩
  obtain ⟨P, hP⟩ := independent_family_measure.measurable_set_factors_through_independent_family_measure_3 (A := (Y · = c)) fun ω ω' hω =>
    congrArg (· = c) (hY ω ω' hω)
  obtain ⟨Q, hQ⟩ := independent_family_measure.measurable_set_factors_through_independent_family_measure_3 (A := (Y' · = z)) fun ω ω' hω =>
    congrArg (· = z) (hY' ω ω' hω)
  rw [hP, hQ, ← independent_family_measure.indep_prob_mul h P Q]
  exact independent_family_measure.probability_congr fun ω => by rw [congrFun hP ω, congrFun hQ ω]

theorem indep_of_disjoint_index_sets {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} {I I' : Finset pair_index_type_entropy_decomposition_determinant}
    (h : DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant)) (h' : DependsOn Z' (I' : Set pair_index_type_entropy_decomposition_determinant)) (hd : Disjoint I I') :
    Indep Z Z' := ⟨⟨I, h⟩, ⟨I', h'⟩, fun c z => independent_family_measure.independent_events_factor
    (independent_family_measure.depends_on_rename h (independent_family_measure.loc_composed_measurable Z (· = c)))
    (independent_family_measure.depends_on_rename h' (independent_family_measure.loc_composed_measurable Z' (· = z))) hd⟩

theorem Indep.associativity_x {Z₁ : product_finite_type → Γ} {Z₂ : product_finite_type → Δ} {Z₃ : product_finite_type → Θ} (h : Indep Z₁ (shifted_pair Z₂ Z₃))
    (h' : Indep Z₂ Z₃) : Indep (shifted_pair Z₁ Z₂) Z₃ ∧ Indep Z₂ (shifted_pair Z₁ Z₃) := by
  have e₁ := fun a b c => h.2.2 a (b, c)
  have e₂ := (Indep.mono h (independent_family_measure.indep_self Z₁) (independent_family_measure.indep_left Z₂ Z₃)).2.2
  have e₃ := (Indep.mono h (independent_family_measure.indep_self Z₁) (independent_family_measure.indep_right Z₂ Z₃)).2.2
  simp only [shifted_pair, Prod.mk.injEq] at e₁ e₂ e₃
  refine ⟨⟨Loc.shifted_pair h.1 h'.1, h'.2.1, fun ⟨a, b⟩ c => ?_⟩,
    ⟨h'.1, Loc.shifted_pair h.1 h'.2.1, fun b ⟨a, c⟩ => ?_⟩⟩ <;>
    simp only [shifted_pair, Prod.mk.injEq]
  · rw [e₂, mul_assoc, ← h'.2.2 b c, ← e₁]; exact independent_family_measure.probability_congr fun _ => and_assoc
  · rw [e₃, mul_left_comm, ← h'.2.2 b c, ← e₁]
    exact independent_family_measure.probability_congr fun _ => and_left_comm

theorem Indep.rel_update [Fintype Γ] {E : product_finite_type → Γ} {Z : product_finite_type → Δ} (hE : uniform_random_variable E) (h : Indep E Z)
    (e : Δ → Γ ≃ Γ) : uniform_random_variable (fun ω => e (Z ω) (E ω)) ∧ Indep (fun ω => e (Z ω) (E ω)) Z := by
  have hF : Loc fun ω => e (Z ω) (E ω) := Loc.comp (Loc.shifted_pair hE.1 h.2.1) fun p => e p.2 p.1
  have meet : ∀ c z, (probability_x fun ω => e (Z ω) (E ω) = c ∧ Z ω = z) =
      1 / Fintype.card Γ * probability_x fun ω => Z ω = z := fun c z => by
    rw [← hE.2 ((e z).symm c), ← h.2.2]
    exact independent_family_measure.probability_congr fun ω => and_congr_left fun hz => by
      rw [hz, Equiv.eq_symm_apply]
  obtain ⟨s, hs⟩ := independent_family_measure.local_variable_finite_range h.2.1
  have unit_interval_measure : ∀ c, (probability_x fun ω => e (Z ω) (E ω) = c) = 1 / Fintype.card Γ := fun c => by
    rw [← independent_family_measure.loc_partition_probability (A := fun ω => e (Z ω) (E ω) = c) h.2.1 (Loc.comp hF (· = c))
      fun ω _ => hs ω, Finset.sum_congr rfl fun z _ => (independent_family_measure.probability_congr fun _ =>
        and_comm).trans (meet c z), ← Finset.mul_sum, independent_family_measure.prob_sums_to_one h.2.1 hs, mul_one]
  exact ⟨⟨hF, unit_interval_measure⟩, hF, h.2.1, fun c z => by rw [meet c z, unit_interval_measure]⟩

namespace independent_family_measure

private theorem prod_formula {σ : Type} {A : σ → product_finite_type → Prop} {I : σ → Finset pair_index_type_entropy_decomposition_determinant}
    (h : ∀ α, DependsOn (A α) (I α : Set pair_index_type_entropy_decomposition_determinant)) (hd : Pairwise fun α β => Disjoint (I α) (I β))
    (s : Finset σ) : probability_x (fun ω => ∀ α ∈ s, A α ω) = ∏ α ∈ s, probability_x (A α) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using probability_of_true_event (A := fun _ => True) fun _ => trivial
  | insert a s ha ih =>
    have hs : DependsOn (fun ω => ∀ α ∈ s, A α ω) ((s.biUnion I : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) :=
      fun x y hxy => propext (forall₂_congr fun α hα => Iff.of_eq ((h α) fun i hi =>
        hxy i (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨α, hα, hi⟩))))
    rw [Finset.prod_insert ha, ← ih, ← independent_events_factor (h a) hs
      ((Finset.disjoint_biUnion_right _ _ _).2 fun b hb => hd fun e => ha (e ▸ hb))]
    exact probability_congr fun ω => by simp

theorem mutually_indep_of_disjoint_supports {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, product_finite_type → Γ α}
    {I : σ → Finset pair_index_type_entropy_decomposition_determinant} (h : ∀ α, DependsOn (Z α) (I α : Set pair_index_type_entropy_decomposition_determinant))
    (hd : Pairwise fun α β => Disjoint (I α) (I β)) : mutually_independent Z :=
  ⟨fun α => ⟨I α, h α⟩, fun c => (probability_congr fun _ => by simp).trans (prod_formula
    (A := fun α ω => Z α ω = c α) (fun α => depends_on_rename (h α) (loc_composed_measurable (Z α) (· = c α)))
    hd _)⟩

theorem loc_implies_measurable_transform {Z : product_finite_type → Γ} (h : Loc Z) (g : equiv_relabeling_as_monodromy_matrix) : vector_disagreement_negligible (loc_action g Z) Z :=
  fun c => prob_action_invariant g (Loc.comp h (· = c))

theorem independent_implies_2 [Fintype Γ] {E E' : product_finite_type → Γ} (h : uniform_random_variable E) (h' : uniform_random_variable E') :
    vector_disagreement_negligible E E' := fun c => (h.2 c).trans (h'.2 c).symm

theorem measurable_pair_preservation {Z Y : product_finite_type → Γ} {Z' Y' : product_finite_type → Δ} (h : Indep Z Z') (h' : Indep Y Y')
    (l : vector_disagreement_negligible Z Y) (l' : vector_disagreement_negligible Z' Y') : vector_disagreement_negligible (shifted_pair Z Z') (shifted_pair Y Y') := fun ⟨a, b⟩ => by
  simp only [shifted_pair, Prod.mk.injEq]; rw [h.2.2 a b, h'.2.2 a b, l a, l' b]

end independent_family_measure

end entropy_decomposition_determinant.probabilistic_independence_bounds
