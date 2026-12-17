module

public import Proofs.empty_module_8

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace distance_structure_entropy_decomposition_determinant
variable {R : Type} [CommRing R] (M : distance_structure_entropy_decomposition_determinant.{u} R) {ι : Type} [Fintype ι]

theorem rel_sup_add_le (A A' B B' : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) :
    M.rel (A ⊔ B) (A' ⊔ B') ≤ M.rel A A' + M.rel B B' :=
  (M.rel_triangle_ineq _ (A' ⊔ B) _).trans <| add_le_add (M.rel_join_contract A A' B) <| by
    simpa only [sup_comm A'] using M.rel_join_contract B B' A'

theorem rel_inf_add_le (A A' B B' : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) :
    M.rel (A ⊓ B) (A' ⊓ B') ≤ M.rel A A' + M.rel B B' :=
  (M.rel_triangle_ineq _ (A' ⊓ B) _).trans <| add_le_add (M.rel_meet_contract A A' B) <| by
    simpa only [inf_comm A'] using M.rel_meet_contract B B' A'

theorem equivalence_preserves_inequality {A A' B B' : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (hA : A ≤ A') (hB : B' ≤ B) : M.rel A B ≤ M.rel A' B' :=
  (M.rel_monotone_left hA B).trans (M.rel_antitone_right_submodule_relation_properties A' hB)

theorem rel_modular_inequality_submodule_relation_properties_3 {P P' Q X : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (hX : X ≤ P ⊔ Q) (hP : P' ≤ P) :
    M.rel X P' ≤ M.rel P P' + M.rel ((X ⊔ P') ⊓ Q) P' := by
  have h : X ⊓ ((X ⊔ P') ⊓ Q ⊔ P') = X ⊓ (P' ⊔ Q) := by
    rw [inf_sup_assoc_of_le _ le_sup_right, ← inf_assoc, inf_sup_self, sup_comm]
  rw [← M.rel_sup_right_eq_submodule_relation_properties ((X ⊔ P') ⊓ Q) P']
  exact (M.rel_triangle_ineq _ _ _).trans <| add_le_add ((M.rel_meet_congr h).trans_le <|
    (M.rel_monotone_left hX _).trans (M.rel_join_contract P P' Q)) le_rfl

theorem antitone_rel_approximation_submodule_relation_properties_3 {P : ℝ → M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (hP : Antitone P) {s t : ℝ} (hst : s < t)
    (hfin : M.rel (P s) (P t) ≠ ∞) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ u v, s ≤ u ∧ u < v ∧ v ≤ t ∧ M.rel (P u) (P v) ≤ ε := by
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt hε.ne' hfin
  by_contra! hcon
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by rintro rfl; simp at hn))
  set d := (t - s) / n
  have hd : 0 < d := div_pos (sub_pos.2 hst) quadratic_form_real_part_nonnegativity
  have hnd : n * d = t - s := mul_div_cancel₀ _ quadratic_form_real_part_nonnegativity.ne'
  have key : ∀ k : ℕ, k ≤ n → k * ε ≤ M.rel (P s) (P (s + k * d)) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : ((k : ℝ) + 1) * d ≤ n * d := by gcongr; exact_mod_cast hk
      have h2 : s ≤ s + k * d := le_add_of_nonneg_right (by positivity)
      push_cast
      rw [M.rel_add (hP (by linarith)) (hP h2), add_mul, one_mul]
      exact add_le_add (ih (by omega)) (hcon _ _ h2 (by linarith) (by linarith)).le
  exact not_le.2 hn (by simpa [hnd] using key n le_rfl)

def corner_distance_structure {α : Type} (l : Filter α) (A B : α → M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) : Prop :=
  Tendsto (fun x => M.rel (A x) (B x)) l (𝓝 0)

namespace corner_distance_structure
variable {M} {α : Type} {l : Filter α} {A A' B B' C : α → M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι}

theorem rel_tendsto_zero_imp_converges {f : α → ℝ≥0∞} (hf : Tendsto f l (𝓝 0))
    (h : ∀ᶠ x in l, M.rel (A x) (B x) ≤ f x) : M.corner_distance_structure l A B :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hf
    (.of_forall fun _ => zero_le) h

theorem monotone_first (h : ∀ᶠ x in l, A x ≤ B x) : M.corner_distance_structure l A B :=
  rel_tendsto_zero_imp_converges tendsto_const_nhds (h.mono fun _ hx => (M.rel_zero_of_le hx).le)

theorem trans (h : M.corner_distance_structure l A B) (h' : M.corner_distance_structure l B C) : M.corner_distance_structure l A C :=
  rel_tendsto_zero_imp_converges (by simpa using h.add h') (.of_forall fun _ => M.rel_triangle_ineq _ _ _)

theorem mono (h : M.corner_distance_structure l A' B') (hA : ∀ᶠ x in l, A x ≤ A' x) (hB : ∀ᶠ x in l, B' x ≤ B x) :
    M.corner_distance_structure l A B :=
  rel_tendsto_zero_imp_converges h ((hA.and hB).mono fun _ hx => M.equivalence_preserves_inequality hx.1 hx.2)

theorem sup_2 (h : M.corner_distance_structure l A A') (h' : M.corner_distance_structure l B B') :
    M.corner_distance_structure l (fun x => A x ⊔ B x) fun x => A' x ⊔ B' x :=
  rel_tendsto_zero_imp_converges (by simpa using h.add h') (.of_forall fun _ => M.rel_sup_add_le _ _ _ _)

theorem inf_2 (h : M.corner_distance_structure l A A') (h' : M.corner_distance_structure l B B') :
    M.corner_distance_structure l (fun x => A x ⊓ B x) fun x => A' x ⊓ B' x :=
  rel_tendsto_zero_imp_converges (by simpa using h.add h') (.of_forall fun _ => M.rel_inf_add_le _ _ _ _)

theorem sup_subspace_bound (h : M.corner_distance_structure l A C) (h' : M.corner_distance_structure l B C) : M.corner_distance_structure l (fun x => A x ⊔ B x) C := by
  simpa only [sup_idem] using corner_distance_structure.sup_2 h h'

theorem converges_inf_left (h : M.corner_distance_structure l A B) (h' : M.corner_distance_structure l A C) : M.corner_distance_structure l A fun x => B x ⊓ C x := by
  simpa only [inf_idem] using corner_distance_structure.inf_2 h h'

theorem converges_finset_sup {J : Type*} {s : Finset J} {F : J → α → M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι}
    (h : ∀ j ∈ s, M.corner_distance_structure l (F j) C) : M.corner_distance_structure l (fun x => s.sup fun j => F j x) C := by
  classical
  induction s using Finset.induction_on with
  | empty => exact monotone_first (.of_forall fun _ => by simp)
  | insert j s hj ih => simpa using (h j (by simp)).sup_subspace_bound (ih fun i hi => h i (by simp [hi]))

theorem converges_finset_inf {J : Type*} {s : Finset J} {F : J → α → M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι}
    (h : ∀ j ∈ s, M.corner_distance_structure l A (F j)) : M.corner_distance_structure l A fun x => s.inf fun j => F j x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact monotone_first (.of_forall fun _ => by simp)
  | insert j s hj ih => simpa using (h j (by simp)).converges_inf_left (ih fun i hi => h i (by simp [hi]))

theorem rel_eq_module_rel_iff [l.NeBot] {X Y : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (h : M.corner_distance_structure l (fun _ => X) fun _ => Y) :
    M.rel X Y = 0 :=
  tendsto_const_nhds_iff.mp h
end corner_distance_structure
end distance_structure_entropy_decomposition_determinant

namespace strict_complete_distance
variable {R : Type} [CommRing R] (M : strict_complete_distance.{u} R) {ι : Type} [Fintype ι] {A B : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι}

theorem rel_le_all_eps_imp_le (h : ∀ ε > (0 : ℝ≥0∞), M.rel A B ≤ ε) : A ≤ B :=
  M.strict (nonpos_iff_eq_zero.1 (le_of_forall_gt_imp_ge_of_dense h))

theorem converges_const_imp_le {α : Type} {l : Filter α} [l.NeBot]
    (h : M.todistance_structure_entropy_decomposition_determinant.corner_distance_structure l (fun _ => A) fun _ => B) : A ≤ B :=
  M.strict (distance_structure_entropy_decomposition_determinant.corner_distance_structure.rel_eq_module_rel_iff h)
end strict_complete_distance

end entropy_decomposition_determinant
