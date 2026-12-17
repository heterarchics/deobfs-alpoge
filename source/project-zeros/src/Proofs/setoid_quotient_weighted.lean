module

public import Proofs.fiber_weight_partition

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.setoid_quotient_action
open Flat (eval_subst_valuation)
variable {Ω P : Type} [Fintype Ω] [Fintype P] [DecidableEq P] (G : Flat) (w : Ω → ℚ)
  (y : P → euclidean_plane) {κ : P → Setoid Ω} {σ : Setoid Ω}

omit [Fintype Ω] in
private theorem quotient_mk_coerce_eq {s : Setoid Ω} (h : s ≤ σ) (x : Ω) :
    Quotient.mk σ (Quotient.mk s x).out = Quotient.mk σ x :=
  Quotient.sound (h (Quotient.mk_out x))

open Classical in
private theorem weighted_sum_decomposition_setoid_quotient_action {S : Finset P} (hS : S.Nonempty) (h : ∀ u ∈ S, κ u ≤ σ) (q : P)
    (z : ∀ p, Quotient (κ p) × Quotient σ) :
    conditional_labeling_weight S q (fun _ a => Quotient.mk σ a.out) (fiber_weight_sum w fun p => Quotient.mk (κ p)) z =
      ∑ x, if ∀ p, (z p).1 = Quotient.mk (κ p) x ∧ (p = q → (z p).2 = Quotient.mk σ x)
        then w x else 0 := by
  obtain ⟨o, ho⟩ := hS
  simp only [conditional_labeling_weight, fiber_weight_sum]
  split_ifs with hA
  · refine sum_congr rfl fun x _ => ite_congruence ⟨fun hx p => ⟨hx p, fun hp => ?_⟩, fun hx p => (hx p).1⟩
    subst hp
    rw [← hA o ho, hx o, quotient_mk_coerce_eq (h o ho)]
  · refine (sum_eq_zero fun x _ => ite_eq_right fun hx => hA fun u hu => ?_).symm
    rw [(hx u).1, quotient_mk_coerce_eq (h u hu), (hx q).2 rfl]

omit [Fintype P] in
theorem g_on_subtype_eq_y_sum {S : Finset P} (hS : S.Nonempty) : (G.g fun v : S => y v) = lub_value y S := by
  haveI := hS.to_subtype
  exact (G.flat_mean_sup_projection_equals_g _).trans (diameter_of_image_eq_subtype y S)

omit [Fintype Ω] [Fintype P] in
private theorem meet_le_sigma {N : Finset P} {u : P} (h : u ∉ N → κ u ≤ σ) :
    meet_respects_action κ N σ u ≤ σ := by
  by_cases hN : u ∈ N
  · rw [meet_refine_on_finset_mem κ σ hN]; exact inf_le_right
  · rw [meet_refine_on_finset_not_mem κ σ hN]; exact h hN

private theorem singleton_meet_weighted_bound {S : Finset P} (hS : S.Nonempty) (h : ∀ u ∈ S, κ u ≤ σ) (q : P) :
    flat_evaluation G w y (meet_respects_action κ {q} σ) ≤ flat_evaluation G w y κ + (lub_value y (insert q S) - lub_value y S) * function_from_p σ := by
  classical
  have key := valuation_class_entropy_decomposition_determinant_3.coloring_entropy_bound_general G.tovaluation_class_entropy_decomposition_determinant_3 (fiber_weight_sum w fun p => Quotient.mk (κ p)) y S hS
    (fun p (a : Quotient (κ p)) => Quotient.mk σ a.out) (fun x hx u hu v boolean_component_weight => by
      obtain ⟨x₀, hx₀⟩ := nonzero_fiber_weight_implies_nonempty_fiber hx
      simp only [hx₀, quotient_mk_coerce_eq (h u hu), quotient_mk_coerce_eq (h v boolean_component_weight)]) q
  rw [g_on_subtype_eq_y_sum G y (insert_nonempty q S), g_on_subtype_eq_y_sum G y hS, Fintype.card_eq_nat_card] at key
  refine (G.lift_to_power (approximation_data_structure_inner_product_convergence.sub' (fun p a => (Quotient.mk (κ p) a.out, Quotient.mk σ a.out))
    fun z => ?_) y).trans key
  refine Eq.trans ?_ (weighted_sum_decomposition_setoid_quotient_action w hS h q _).symm
  refine sum_congr rfl fun x _ => ite_congruence (forall_congr' fun p => ?_)
  rw [Quotient.eq_mk_iff_out, Quotient.eq, Quotient.eq]
  generalize (z p).out = a
  by_cases hp : p = q
  · subst hp
    rw [meet_refine_on_finset_mem κ σ (mem_singleton_self p)]
    exact Setoid.inf_iff_and.trans (by simp)
  · rw [meet_refine_on_finset_not_mem κ σ (by simpa using hp)]
    exact (and_iff_left fun hq => (hp hq).elim).symm

theorem general_meet_weighted_bound {S : Finset P} (hS : S.Nonempty) (h : ∀ u ∈ S, κ u ≤ σ) (N : Finset P) :
    flat_evaluation G w y (meet_respects_action κ N σ) ≤ flat_evaluation G w y κ + (lub_value y (N ∪ S) - lub_value y S) * function_from_p σ := by
  induction N using Finset.induction_on with
  | empty => simp [meet_refine_empty_finset]
  | insert q N hq ih =>
    have step := singleton_meet_weighted_bound G w y (κ := meet_respects_action κ N σ) (hS.mono subset_union_right)
      (fun u hu => meet_le_sigma fun hN => h u ((mem_union.1 hu).resolve_left hN)) q
    rw [← meet_refine_insert_decompose, ← insert_union] at step
    linarith

variable {Γ : Type} [Group Γ] [MulAction Γ Ω]

def setoid_respects_action (Γ : Type) [Group Γ] [MulAction Γ Ω] (s : Setoid Ω) : Prop :=
  ∀ (g : Γ) x x', s x x' → s (g • x) (g • x')

def setoid_irreducible (Γ : Type) [Group Γ] [MulAction Γ Ω] (s : Setoid Ω) : Prop :=
  ∀ x x', ∃ g : Γ, s (g • x) x'

omit [Fintype Ω] in
theorem top_setoid_transitive_under_group : setoid_respects_action Γ (⊤ : Setoid Ω) := fun _ _ _ _ => trivial

omit [Fintype Ω] [Fintype P] in
theorem setoid_respects_action.meet_respects_action (h : ∀ p, setoid_respects_action Γ (κ p)) (hσ : setoid_respects_action Γ σ) (N : Finset P) (p : P) :
    setoid_respects_action Γ (meet_respects_action κ N σ p) := by
  unfold setoid_quotient_action.meet_respects_action
  split_ifs
  · exact fun g x x' hx => Setoid.inf_iff_and.2
      ⟨h p g x x' (Setoid.inf_iff_and.1 hx).1, hσ g x x' (Setoid.inf_iff_and.1 hx).2⟩
  · exact h p

omit [Fintype Ω] in
theorem setoid_irreducible.mono {s s' : Setoid Ω} (h : setoid_irreducible Γ s) (hs : s ≤ s') : setoid_irreducible Γ s' :=
  fun x x' => let ⟨g, hg⟩ := h x x'; ⟨g, hs hg⟩

@[reducible] def setoid_respects_action.quotient_mul_action_instance_setoid_quotient_action {s : Setoid Ω} (h : setoid_respects_action Γ s) : MulAction Γ (Quotient s) where
  smul g := Quotient.map (g • ·) (h g)
  one_smul a := Quotient.inductionOn a fun x => congrArg (Quotient.mk s) (one_smul Γ x)
  mul_smul g g' a := Quotient.inductionOn a fun x => congrArg (Quotient.mk s) (mul_smul g g' x)

def setoid_respects_action.equiv_index {s : Setoid Ω} (h : setoid_respects_action Γ s) : Γ →* Equiv.Perm (Quotient s) :=
  letI := h.quotient_mul_action_instance_setoid_quotient_action
  MulAction.toPermHom Γ (Quotient s)

omit [Fintype Ω] in
theorem setoid_respects_action.quotient_perm_hom_mk_apply {s : Setoid Ω} (h : setoid_respects_action Γ s) (g : Γ) (x : Ω) :
    h.equiv_index g (Quotient.mk s x) = Quotient.mk s (g • x) := rfl

variable {w}

private theorem singleton_meet_lower_bound_full (hw : ∀ (g : Γ) x, w (g • x) = w x) (h0 : w ≠ 0)
    (hκ : ∀ p, setoid_respects_action Γ (κ p)) (hsep : ∀ x x', (∀ p, κ p x x') → x = x') (hσ : setoid_respects_action Γ σ)
    (hσ' : setoid_irreducible Γ σ) {S : Finset P} (hS : ∀ p ∉ S, κ p = ⊤) {u : P} (hu : u ∈ S) (h : κ u ≤ σ)
    (q : P) :
    flat_evaluation G w y κ + (lub_value y (insert q S) - lub_value y S) * function_from_p σ ≤ flat_evaluation G w y (meet_respects_action κ {q} σ) := by
  classical
  letI := hσ.quotient_mul_action_instance_setoid_quotient_action
  haveI : MulAction.IsPretransitive Γ (Quotient σ) :=
    ⟨fun a b => Quotient.inductionOn₂ a b fun x x' =>
      let ⟨g, hg⟩ := hσ' x x'; ⟨g, Quotient.sound hg⟩⟩
  have hg := flat_function_value_inequality G (fun p => (hκ p).equiv_index) (fiber_weight_sum w fun p => Quotient.mk (κ p))
    (injective_fiber_weight_nonzero h0 fun x x' hx => hsep x x' fun p => Quotient.exact (hx p)) (fun g x => by
    unfold fiber_weight_sum
    rw [← Equiv.sum_comp (MulAction.toPerm g)]
    refine sum_congr rfl fun x' _ => ?_
    simp only [MulAction.toPerm_apply, hw, ← setoid_respects_action.quotient_perm_hom_mk_apply (hκ _), EmbeddingLike.apply_eq_iff_eq]
    exact ite_congruence Iff.rfl) S (fun v boolean_component_weight x a => by
    rw [Function.update_eq_self_iff.2 (Quotient.inductionOn₂ (motive := (· = ·)) a (x v) fun b c =>
      Quotient.sound (Setoid.eq_top_iff.1 (hS v boolean_component_weight) b c))]) hu
    (fun p (a : Quotient (κ p)) => Quotient.mk σ a.out) (fun g x => Quotient.inductionOn x fun b =>
      (quotient_mk_coerce_eq h (g • b)).trans (congrArg (g • ·) (quotient_mk_coerce_eq h b)).symm) y q
  rw [diameter_of_image_eq_subtype, diameter_of_image_eq_subtype, Fintype.card_eq_nat_card] at hg
  refine hg.trans (G.lift_to_power (fiber_weight_satisfies_partition_property w _ (fun p (z : Quotient (κ p) × Quotient σ) x =>
    z.1 = Quotient.mk (κ p) x ∧ (p = q → z.2 = Quotient.mk σ x)) (fun p z x x' e hz => ?_)
    fun z => (weighted_sum_decomposition_setoid_quotient_action w (singleton_nonempty u)
      (fun v boolean_component_weight => by rw [mem_singleton.1 boolean_component_weight]; exact h) q z).trans
        (sum_congr rfl fun _ _ => ite_congruence Iff.rfl)) y)
  have hl := Quotient.exact e
  refine ⟨hz.1.trans (Quotient.sound (meet_refine_le_original κ {q} σ p hl)), fun hp => (hz.2 hp).trans ?_⟩
  rw [meet_refine_on_finset_mem κ σ (mem_singleton.2 hp)] at hl
  exact Quotient.sound (Setoid.inf_iff_and.1 hl).2

theorem general_meet_lower_bound_full (hw : ∀ (g : Γ) x, w (g • x) = w x) (h0 : w ≠ 0)
    (hκ : ∀ p, setoid_respects_action Γ (κ p)) (hsep : ∀ x x', (∀ p, κ p x x') → x = x') (hσ : setoid_respects_action Γ σ)
    (hσ' : setoid_irreducible Γ σ) {S : Finset P} (hS : ∀ p ∉ S, κ p = ⊤) {u : P} (hu : u ∈ S) (h : κ u ≤ σ)
    (N : Finset P) :
    flat_evaluation G w y κ + (lub_value y (N ∪ S) - lub_value y S) * function_from_p σ ≤ flat_evaluation G w y (meet_respects_action κ N σ) := by
  induction N using Finset.induction_on with
  | empty => simp [meet_refine_empty_finset]
  | insert q N hq ih =>
    have step := singleton_meet_lower_bound_full G y hw h0 (setoid_respects_action.meet_respects_action hκ hσ N) (fun x x' hx =>
      hsep x x' fun p => meet_refine_le_original κ N σ p (hx p)) hσ hσ' (S := N ∪ S) (fun p hp => by
        rw [mem_union, not_or] at hp; rw [meet_refine_on_finset_not_mem κ σ hp.1, hS p hp.2])
      (mem_union_right N hu) (meet_le_sigma fun _ => h) q
    rw [← meet_refine_insert_decompose, ← insert_union] at step
    linarith

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.setoid_quotient_action
