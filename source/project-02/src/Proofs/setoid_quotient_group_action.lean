module

public import Proofs.germ_weighted_count

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.setoid_quotient_action
open Flat (eval_subst_valuation)
variable {Ω P : Type} [Fintype Ω] [Fintype P] [DecidableEq P] (G : Flat) (w : Ω → ℚ) (y : P → euclidean_plane)
  {κ : P → Setoid Ω} {σ : Setoid Ω}

omit [Fintype Ω] in
private theorem quotient_mk_coarser_eq {s : Setoid Ω} (h : s ≤ σ) (x : Ω) :
    Quotient.mk σ (Quotient.mk s x).out = Quotient.mk σ x :=
  Quotient.sound (h (Quotient.mk_out (s := s) x))

open Classical in
private theorem fiber_sum_decomposition_setoid_quotient_action {S : Finset P} (hS : S.Nonempty) (h : ∀ u ∈ S, κ u ≤ σ) (q : P)
    (z : ∀ p, Quotient (κ p) × Quotient σ) :
    conditional_rational_weight_indexed_norm_entropy_fiber S q (fun _ a => Quotient.mk σ a.out) (germ_weighted_count w fun p => Quotient.mk (κ p)) z =
      ∑ x, if ∀ p, (z p).1 = Quotient.mk (κ p) x ∧ (p = q → (z p).2 = Quotient.mk σ x) then w x else 0 := by
  simp only [conditional_rational_weight_indexed_norm_entropy_fiber, germ_weighted_count]
  rw [← sum_const_zero (s := (univ : Finset Ω)), ← sum_ite_irrel]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_const_zero, ← ite_and]
  obtain ⟨o, ho⟩ := hS
  refine ite_congr_of_iff_setoid_quotient_action ⟨fun hz p => ⟨hz.2 p, ?_⟩, fun hz => ⟨fun u hu => ?_, fun p => (hz p).1⟩⟩
  · rw [(hz u).1, (hz q).2 rfl, quotient_mk_coarser_eq (h u hu)]
  · rintro rfl
    rw [← hz.1 o ho, hz.2 o, quotient_mk_coarser_eq (h o ho)]

omit [Fintype P] in
theorem product_over_subtype_eq {S : Finset P} (hS : S.Nonempty) : (G.g fun v : S => y v) = atom_2 y S := by
  have := hS.coe_sort
  rw [G.f_g_eq, diameter_of_image_eq_subtype]

private theorem single_insert_bound {S : Finset P} (hS : S.Nonempty) (h : ∀ u ∈ S, κ u ≤ σ) (q : P) :
    flat_evaluation G w y (setoid_refine_at κ {q} σ) ≤ flat_evaluation G w y κ + (atom_2 y (insert q S) - atom_2 y S) * function_from_p σ := by
  classical
  have tell := G.valuation_bound_indicator_vs_T (germ_weighted_count w fun p => Quotient.mk (κ p)) y S hS (fun _ a => Quotient.mk σ a.out)
    (fun z hz u hu v frame_derivative_formula => by
      obtain ⟨x, hx⟩ := germ_weighted_count_nonzero_implies_fiber_nonempty hz
      rw [hx u, hx v, quotient_mk_coarser_eq (h u hu), quotient_mk_coarser_eq (h v frame_derivative_formula)]) q
  rw [product_over_subtype_eq G y hS, product_over_subtype_eq G y (insert_nonempty q S), ← Nat.card_eq_fintype_card] at tell
  refine le_trans (G.residue_map_abbrev (approximation_data_structure_inner_product_convergence.sub' (fun p (a : Quotient (setoid_refine_at κ {q} σ p)) =>
    (Quotient.mk (κ p) a.out, Quotient.mk σ a.out)) fun z => Eq.symm ?_) y) tell
  refine (fiber_sum_decomposition_setoid_quotient_action w hS h q _).trans (sum_congr rfl fun x _ => ite_congr_of_iff_setoid_quotient_action (forall_congr' fun p => ?_))
  have hz : z p = Quotient.mk _ x ↔ setoid_refine_at κ {q} σ p (z p).out x := Quotient.eq_mk_iff_out
  dsimp only
  rw [hz, Quotient.eq, Quotient.eq]
  generalize (z p).out = x'
  by_cases hp : p = q
  · rw [setoid_refine_at_mem κ σ (mem_singleton.2 hp)]
    exact and_congr_right fun _ => imp_iff_right hp
  · rw [setoid_refine_at_not_mem κ σ (notMem_singleton.2 hp)]
    simp [hp]

theorem finset_union_bound {S : Finset P} (hS : S.Nonempty) (h : ∀ u ∈ S, κ u ≤ σ) (N : Finset P) :
    flat_evaluation G w y (setoid_refine_at κ N σ) ≤ flat_evaluation G w y κ + (atom_2 y (N ∪ S) - atom_2 y S) * function_from_p σ := by
  induction N using Finset.induction_on with
  | empty => simp [setoid_refine_at_empty]
  | insert q N _ ih =>
    have step := single_insert_bound G w y (κ := setoid_refine_at κ N σ) (σ := σ) (hS.mono (subset_union_right (s₁ := N)))
      (fun u hu => (mem_union.1 hu).elim (fun hN => by simp [setoid_refine_at, hN]) fun hu => (setoid_refine_at_le ..).trans (h u hu)) q
    rw [setoid_refine_at_insert, insert_union]
    linarith

variable {Γ : Type} [Group Γ] [MulAction Γ Ω]

def setoid_group_action_compatible (Γ : Type) [Group Γ] [MulAction Γ Ω] (s : Setoid Ω) : Prop := ∀ (g : Γ) x x', s x x' → s (g • x) (g • x')

def setoid_transitive_under_group (Γ : Type) [Group Γ] [MulAction Γ Ω] (s : Setoid Ω) : Prop := ∀ x x', ∃ g : Γ, s (g • x) x'

omit [Fintype Ω] in
theorem top_setoid_transitive_under_group : setoid_group_action_compatible Γ (⊤ : Setoid Ω) := fun _ _ _ _ => trivial

omit [Fintype Ω] in
theorem setoid_group_action_compatible.combine_2 {s s' : Setoid Ω} (h : setoid_group_action_compatible Γ s) (h' : setoid_group_action_compatible Γ s') : setoid_group_action_compatible Γ (s ⊓ s') :=
  fun g x x' hx => ⟨h g x x' hx.1, h' g x x' hx.2⟩

omit [Fintype Ω] [Fintype P] in
theorem setoid_group_action_compatible.setoid_refine_at (h : ∀ p, setoid_group_action_compatible Γ (κ p)) (hσ : setoid_group_action_compatible Γ σ) (N : Finset P) (p : P) : setoid_group_action_compatible Γ (setoid_refine_at κ N σ p) := by
  unfold setoid_quotient_action.setoid_refine_at
  split_ifs
  exacts [(h p).combine_2 hσ, h p]

omit [Fintype Ω] in
theorem setoid_transitive_under_group.mono {s s' : Setoid Ω} (h : setoid_transitive_under_group Γ s) (hs : s ≤ s') : setoid_transitive_under_group Γ s' :=
  fun x x' => (h x x').imp fun _ hg => hs hg

@[reducible] def setoid_group_action_compatible.group_action_transfer_submodule_embedding_lattice {s : Setoid Ω} (h : setoid_group_action_compatible Γ s) : MulAction Γ (Quotient s) where
  smul g := Quotient.map (g • ·) (h g)
  one_smul a := Quotient.inductionOn a fun x => congrArg (Quotient.mk s) (one_smul Γ x)
  mul_smul g g' a := Quotient.inductionOn a fun x => congrArg (Quotient.mk s) (mul_smul g g' x)

def setoid_group_action_compatible.bounded_equiv {s : Setoid Ω} (h : setoid_group_action_compatible Γ s) : Γ →* Equiv.Perm (Quotient s) :=
  letI := h.group_action_transfer_submodule_embedding_lattice
  MulAction.toPermHom Γ (Quotient s)

omit [Fintype Ω] in
theorem setoid_group_action_compatible.quotient_perm_hom_mk_apply {s : Setoid Ω} (h : setoid_group_action_compatible Γ s) (g : Γ) (x : Ω) :
    h.bounded_equiv g (Quotient.mk s x) = Quotient.mk s (g • x) := rfl

variable {w}

private theorem single_element_refinement_bound (hw : ∀ (g : Γ) x, w (g • x) = w x) (h0 : w ≠ 0) (hκ : ∀ p, setoid_group_action_compatible Γ (κ p))
    (hsep : ∀ x x', (∀ p, κ p x x') → x = x') (hσ : setoid_group_action_compatible Γ σ) (hσ' : setoid_transitive_under_group Γ σ) {S : Finset P}
    (hS : ∀ p ∉ S, κ p = ⊤) {u : P} (hu : u ∈ S) (h : κ u ≤ σ) (q : P) :
    flat_evaluation G w y κ + (atom_2 y (insert q S) - atom_2 y S) * function_from_p σ ≤ flat_evaluation G w y (setoid_refine_at κ {q} σ) := by
  classical
  let := hσ.group_action_transfer_submodule_embedding_lattice
  have : MulAction.IsPretransitive Γ (Quotient σ) := ⟨fun a b => Quotient.inductionOn₂ a b fun x x' =>
    (hσ' x x').imp fun _ hg => Quotient.sound hg⟩
  have key := flat_val_inequality_with_log_card G (I := Quotient σ) (fun p => (hκ p).bounded_equiv) (germ_weighted_count w fun p => Quotient.mk (κ p))
    (germ_weighted_count_nonzero h0 fun x x' hx => hsep x x' fun p => Quotient.exact (hx p)) (fun g z => ?_) S (fun p hp z a => ?_)
    hu (fun _ a => Quotient.mk σ a.out) (fun g a => ?_) y q
  · rw [diameter_of_image_eq_subtype, diameter_of_image_eq_subtype, ← Nat.card_eq_fintype_card] at key
    refine key.trans (G.residue_map_abbrev (germ_weighted_count_fiber_decomposition w _ (fun p (z : Quotient (κ p) × Quotient σ) x =>
      z.1 = Quotient.mk (κ p) x ∧ (p = q → z.2 = Quotient.mk σ x)) (fun p z x x' hx hz => ?_) fun z => ?_) y)
    · have hx' := Quotient.exact hx
      refine ⟨hz.1.trans (Quotient.sound (setoid_refine_at_le κ {q} σ p hx')), fun hp => (hz.2 hp).trans (Quotient.sound ?_)⟩
      have hle : setoid_refine_at κ {q} σ p ≤ σ := by simp [setoid_refine_at, hp]
      exact hle hx'
    · rw [fiber_sum_decomposition_setoid_quotient_action w (singleton_nonempty u) (by simpa using h)]
      exact sum_congr rfl fun x _ => ite_congr_of_iff_setoid_quotient_action Iff.rfl
  · rw [germ_weighted_count, germ_weighted_count, ← Equiv.sum_comp (MulAction.toPerm g)]
    refine sum_congr rfl fun x _ => ?_
    rw [MulAction.toPerm_apply, hw]
    exact ite_congr_of_iff_setoid_quotient_action (forall_congr' fun p => by rw [← (hκ p).quotient_perm_hom_mk_apply, Equiv.apply_eq_iff_eq])
  · congr 1
    refine Function.update_eq_self_iff.2 (Quotient.inductionOn₂ a (z p) fun x x' => Quotient.sound ?_)
    rw [hS p hp]
    trivial
  · induction a using Quotient.inductionOn
    rw [(hκ u).quotient_perm_hom_mk_apply, quotient_mk_coarser_eq h, quotient_mk_coarser_eq h]
    rfl

theorem finite_set_refinement_bound (hw : ∀ (g : Γ) x, w (g • x) = w x) (h0 : w ≠ 0) (hκ : ∀ p, setoid_group_action_compatible Γ (κ p))
    (hsep : ∀ x x', (∀ p, κ p x x') → x = x') (hσ : setoid_group_action_compatible Γ σ) (hσ' : setoid_transitive_under_group Γ σ) {S : Finset P}
    (hS : ∀ p ∉ S, κ p = ⊤) {u : P} (hu : u ∈ S) (h : κ u ≤ σ) (N : Finset P) :
    flat_evaluation G w y κ + (atom_2 y (N ∪ S) - atom_2 y S) * function_from_p σ ≤ flat_evaluation G w y (setoid_refine_at κ N σ) := by
  induction N using Finset.induction_on with
  | empty => simp [setoid_refine_at_empty]
  | insert q N _ ih =>
    have step := single_element_refinement_bound G y (κ := setoid_refine_at κ N σ) hw h0 (setoid_group_action_compatible.setoid_refine_at hκ hσ N)
      (fun x x' hx => hsep x x' fun p => setoid_refine_at_le κ N σ p (hx p)) hσ hσ' (S := N ∪ S)
      (fun p hp => by rw [mem_union, not_or] at hp; simp [setoid_refine_at, hp.1, hS p hp.2])
      (mem_union_right _ hu) ((setoid_refine_at_le ..).trans h) q
    rw [setoid_refine_at_insert, insert_union]
    linarith

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.setoid_quotient_action
