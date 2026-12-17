module

public import Proofs.empty_module_17

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace distance_structure_entropy_decomposition_determinant
variable {R : Type} [CommRing R] (M : distance_structure_entropy_decomposition_determinant.{u} R) {ι : Type} [Fintype ι]

theorem rel_sup_sup_le (A A' B B' : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) : M.rel (A ⊔ B) (A' ⊔ B') ≤ M.rel A A' + M.rel B B' := by
  refine (M.rel_triangle_inequality_modular_lattice_metric_3 _ (A' ⊔ B) _).trans (add_le_add (M.rel_join_le _ _ _) ?_)
  rw [sup_comm A' B, sup_comm A' B']
  exact M.rel_join_le _ _ _

theorem rel_inf_inf_le (A A' B B' : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) : M.rel (A ⊓ B) (A' ⊓ B') ≤ M.rel A A' + M.rel B B' := by
  refine (M.rel_triangle_inequality_modular_lattice_metric_3 _ (A' ⊓ B) _).trans (add_le_add (M.rel_meet_le _ _ _) ?_)
  rw [inf_comm A' B, inf_comm A' B']
  exact M.rel_meet_le _ _ _

theorem height_equality_via_matrix_invertibility {A A' B B' : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (hA : A ≤ A') (hB : B' ≤ B) : M.rel A B ≤ M.rel A' B' :=
  (M.rel_mono_left_modular_lattice_metric_2 hA B).trans (M.rel_antimono_right A' hB)

theorem rel_bound_via_sup_inf {P P' Q X : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (hX : X ≤ P ⊔ Q) (hP : P' ≤ P) :
    M.rel X P' ≤ M.rel P P' + M.rel ((X ⊔ P') ⊓ Q) P' := by
  have morphism_evaluation_at_points : X ⊔ P' ≤ P ⊔ Q := sup_le hX (hP.trans le_sup_left)
  refine (M.rel_mono_left_modular_lattice_metric_2 le_sup_left P').trans
    ((M.rel_triangle_inequality_modular_lattice_metric_3 (X ⊔ P') ((X ⊔ P') ⊓ (P' ⊔ Q)) P').trans (add_le_add ?_ ?_))
  · rw [M.rel_inf_eq_rel]
    exact (M.rel_mono_left_modular_lattice_metric_2 morphism_evaluation_at_points _).trans (M.rel_join_le _ _ _)
  · rw [inf_comm, sup_inf_assoc_of_le Q le_sup_right, M.rel_join_left, inf_comm]

theorem antitone_rel_approximation_submodule_relation_properties_2 {P : ℝ → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (hP : Antitone P) {s t : ℝ} (hst : s < t)
    (hfin : M.rel (P s) (P t) ≠ ∞) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ u v, s ≤ u ∧ u < v ∧ v ≤ t ∧ M.rel (P u) (P v) ≤ ε := by
  by_contra! hcon
  set p : ℕ → ℝ := fun n => t - (t - s) / (n + 1) with hp
  have hmono : StrictMono p := strictMono_nat_of_lt_succ fun n => by
    simp only [hp]
    gcongr
    linarith
  have hp0 : p 0 = s := by simp [hp]
  have hs : ∀ n, s ≤ p n := fun n => hp0 ▸ hmono.monotone n.zero_le
  have ht : ∀ n, p n ≤ t := fun n => sub_le_self _ (div_nonneg (by linarith) (by positivity))
  have hsum : ∀ n : ℕ, n * ε ≤ M.rel (P s) (P (p n)) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have hn := hmono n.lt_succ_self
      rw [M.rel_add (hP hn.le) (hP (hs n)), Nat.cast_succ, add_mul, one_mul]
      exact add_le_add ih (hcon _ _ (hs n) hn (ht _)).le
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt hε.ne' hfin
  exact hn.not_ge ((hsum n).trans (M.rel_antimono_right _ (hP (ht n))))

def witt_congruence_pair {α : Type} (l : Filter α) (A B : α → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) : Prop :=
  Tendsto (fun x => M.rel (A x) (B x)) l (𝓝 0)

namespace witt_congruence_pair
variable {M} {α : Type} {l : Filter α} {A A' B B' C : α → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι}

theorem rel_tendsto_zero_of_domination {f : α → ℝ≥0∞} (hf : Tendsto f l (𝓝 0)) (h : ∀ᶠ x in l, M.rel (A x) (B x) ≤ f x) :
    M.witt_congruence_pair l A B :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hf (.of_forall fun _ => zero_le) h

theorem weight_dominate (h : ∀ᶠ x in l, A x ≤ B x) : M.witt_congruence_pair l A B :=
  rel_tendsto_zero_of_domination tendsto_const_nhds (h.mono fun _ hx => (M.rel_eq_zero_of_le_modular_lattice_metric hx).le)

theorem trans (h : M.witt_congruence_pair l A B) (h' : M.witt_congruence_pair l B C) : M.witt_congruence_pair l A C :=
  rel_tendsto_zero_of_domination (by simpa using Tendsto.add h h') (.of_forall fun _ => M.rel_triangle_inequality_modular_lattice_metric_3 _ _ _)

theorem mono (h : M.witt_congruence_pair l A' B') (hA : ∀ᶠ x in l, A x ≤ A' x) (hB : ∀ᶠ x in l, B' x ≤ B x) : M.witt_congruence_pair l A B :=
  ((weight_dominate hA).trans h).trans (weight_dominate hB)

theorem sup_2 (h : M.witt_congruence_pair l A A') (h' : M.witt_congruence_pair l B B') : M.witt_congruence_pair l (fun x => A x ⊔ B x) fun x => A' x ⊔ B' x :=
  rel_tendsto_zero_of_domination (by simpa using Tendsto.add h h') (.of_forall fun _ => M.rel_sup_sup_le _ _ _ _)

theorem combine_x (h : M.witt_congruence_pair l A A') (h' : M.witt_congruence_pair l B B') : M.witt_congruence_pair l (fun x => A x ⊓ B x) fun x => A' x ⊓ B' x :=
  rel_tendsto_zero_of_domination (by simpa using Tendsto.add h h') (.of_forall fun _ => M.rel_inf_inf_le _ _ _ _)

theorem deg_submodular_inequality (h : M.witt_congruence_pair l A C) (h' : M.witt_congruence_pair l B C) : M.witt_congruence_pair l (fun x => A x ⊔ B x) C := by
  simpa only [sup_idem] using h.sup_2 h'

theorem rel_tendsto_zero_inf_right (h : M.witt_congruence_pair l A B) (h' : M.witt_congruence_pair l A C) : M.witt_congruence_pair l A fun x => B x ⊓ C x := by
  simpa only [inf_idem] using h.combine_x h'

theorem rel_tendsto_zero_finset_sup {J : Type*} {s : Finset J} {F : J → α → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (h : ∀ j ∈ s, M.witt_congruence_pair l (F j) C) :
    M.witt_congruence_pair l (fun x => s.sup fun j => F j x) C := by
  classical
  induction s using Finset.induction_on with
  | empty => exact weight_dominate (.of_forall fun _ => bot_le)
  | insert j s _ ih =>
    simpa only [Finset.sup_insert] using
      (h j (Finset.mem_insert_self j s)).deg_submodular_inequality (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem finset_inf_preserves_limit {J : Type*} {s : Finset J} {F : J → α → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (h : ∀ j ∈ s, M.witt_congruence_pair l A (F j)) :
    M.witt_congruence_pair l A fun x => s.inf fun j => F j x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact weight_dominate (.of_forall fun _ => le_top)
  | insert j s _ ih =>
    simpa only [Finset.inf_insert] using
      (h j (Finset.mem_insert_self j s)).rel_tendsto_zero_inf_right (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem rel_eq_zero_of_constant_limit [l.NeBot] {X Y : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (h : M.witt_congruence_pair l (fun _ => X) fun _ => Y) : M.rel X Y = 0 :=
  tendsto_nhds_unique tendsto_const_nhds h
end witt_congruence_pair
end distance_structure_entropy_decomposition_determinant

namespace strict_complete_distance
variable {R : Type} [CommRing R] (M : strict_complete_distance.{u} R) {ι : Type} [Fintype ι] {A B : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι}

theorem le_of_rel_le_all_eps (h : ∀ ε > (0 : ℝ≥0∞), M.rel A B ≤ ε) : A ≤ B :=
  M.strict (le_zero_iff.1 (le_of_forall_gt_imp_ge_of_dense h))

theorem le_of_tendsto_const {α : Type} {l : Filter α} [l.NeBot] (h : M.todistance_structure_entropy_decomposition_determinant.witt_congruence_pair l (fun _ => A) fun _ => B) : A ≤ B :=
  M.strict h.rel_eq_zero_of_constant_limit
end strict_complete_distance

end entropy_decomposition_determinant
