module

public import Proofs.submodule_relation_properties
public import Proofs.coupling_measure_completeness
import Proofs.submodule_pow_relations

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

structure norm_structure_entropy_decomposition_determinant (R : Type) [CommRing R] extends strict_complete_distance.{u} R where
  o : tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit
  L : ∀ (ι : Type) [Fintype ι], Sublattice (tomatroid_structure_entropy_decomposition_determinant_2.Sub ι)
  T_o_in_C_unit : ∀ ι [Fintype ι], o.pow ι ∈ L ι
  fin : ∀ {ι} [Fintype ι], ∀ A ∈ L ι, rel A (o.pow ι) ≠ ∞ ∧ rel (o.pow ι) A ≠ ∞
  inf_image_preserves_Q : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ A ∈ L ι, ∀ B ∈ L κ, A ⊓ B.reindex_T t ∈ L ι
  map_sup_mem : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ A ∈ L ι, ∀ B ∈ L κ, A.map t ⊔ B ∈ L κ
  map_mem' : ∀ {ι κ} [Fintype ι] [Fintype κ] [DecidableEq κ] (t : Matrix κ ι R) (s : Matrix ι κ R), t * s = 1 →
    (∀ A ∈ L ι, A.map t ∈ L κ) ∧ ∀ A ∈ L ι, A.reindex_T s ∈ L κ
  sum_submodule_mem : ∀ {ι κ} [Fintype ι] [Fintype κ], ∀ A ∈ L ι, ∀ B ∈ L κ, A.Sub_sum B ∈ L (ι ⊕ κ)
  closed : ∀ {ι} [Fintype ι] (A : ℕ → tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) (B), (∀ n, A n ∈ L ι) →
    Tendsto (fun n => rel (A n) B + rel B (A n)) atTop (𝓝 0) → B ∈ L ι
  shift : ℝ → ∀ (ι : Type) [Fintype ι], L ι ≃o L ι
  shift_add : ∀ s t ι [Fintype ι] A, shift (s + t) ι A = shift s ι (shift t ι A)
  rel_shift_invariant : ∀ s ι [Fintype ι] (A B : L ι), rel (shift s ι A).1 (shift s ι B).1 = rel A.1 B.1
  shift_bound : ∀ s ι [Fintype ι], 0 ≤ s → o.pow ι ≤ (shift s ι ⟨_, T_o_in_C_unit ι⟩).1 ∧
    rel (shift s ι ⟨_, T_o_in_C_unit ι⟩).1 (o.pow ι) = ENNReal.ofReal (s * Fintype.card ι)
  shift_commutes_with_ring_map : ∀ s {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : L ι) (B : L κ),
    (shift s κ ⟨_, map_sup_mem t A.1 A.2 B.1 B.2⟩).1 = (shift s ι A).1.map t ⊔ (shift s κ B).1
  norm_bound : ∀ s {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : L ι) (B : L κ),
    (shift s ι ⟨_, inf_image_preserves_Q t A.1 A.2 B.1 B.2⟩).1 = (shift s ι A).1 ⊓ (shift s κ B).1.reindex_T t
  det_mul_swap : ∀ r {ι κ} [Fintype ι] [Fintype κ] [DecidableEq κ] (t : Matrix κ ι R) (s : Matrix ι κ R)
    (h : t * s = 1) (A : L ι), (shift r κ ⟨_, (map_mem' t s h).1 A.1 A.2⟩).1 = (shift r ι A).1.map t ∧
      (shift r κ ⟨_, (map_mem' t s h).2 A.1 A.2⟩).1 = (shift r ι A).1.reindex_T s
  norm_mul_2 : ∀ r {ι κ} [Fintype ι] [Fintype κ] (A : L ι) (B : L κ),
    (shift r (ι ⊕ κ) ⟨_, sum_submodule_mem A.1 A.2 B.1 B.2⟩).1 = (shift r ι A).1.Sub_sum (shift r κ B).1

namespace norm_structure_entropy_decomposition_determinant
variable {R : Type} [CommRing R] (N : norm_structure_entropy_decomposition_determinant.{u} R) (ι : Type) [Fintype ι]
def atom_2 {ι : Type} [Fintype ι] (A : N.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) : ℝ :=
  (N.rel A (N.o.pow ι)).toReal - (N.rel (N.o.pow ι) A).toReal
section Basic
variable {N ι} {A B : N.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι}
private theorem rel_finite_on_lattice (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) : N.rel A B ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(N.fin A hA).1, (N.fin B hB).2⟩) (N.rel_triangle_inequality_modular_lattice_metric_3 A _ B)
private theorem distance_difference_via_common_lower_bound {D : N.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) (hD : D ∈ N.L ι) (h : D ≤ A)
    (h' : D ≤ B) : (N.rel A B).toReal - (N.rel B A).toReal = (N.rel A D).toReal - (N.rel B D).toReal := by
  have hAB := (N.L ι).inf_mem hA hB
  have e := N.rel_add (le_inf h h') inf_le_left
  have e' := N.rel_add (le_inf h h') inf_le_right
  rw [N.rel_inf_eq_rel] at e
  rw [show N.rel B (A ⊓ B) = N.rel B A by rw [inf_comm, N.rel_inf_eq_rel]] at e'
  rw [e, e', ENNReal.toReal_add (rel_finite_on_lattice hA hB) (rel_finite_on_lattice hAB hD), ENNReal.toReal_add (rel_finite_on_lattice hB hA) (rel_finite_on_lattice hAB hD)]
  ring
private theorem signed_distance_difference_formula (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) :
    N.atom_2 A - N.atom_2 B = (N.rel A B).toReal - (N.rel B A).toReal := by
  have ho := N.T_o_in_C_unit ι
  have hD := (N.L ι).inf_mem ((N.L ι).inf_mem hA hB) ho
  have lambda_slope : A ⊓ B ⊓ N.o.pow ι ≤ A := inf_le_left.trans inf_le_left
  have h_lin_indep_4 : A ⊓ B ⊓ N.o.pow ι ≤ B := inf_le_left.trans inf_le_right
  rw [atom_2, atom_2, distance_difference_via_common_lower_bound hA ho hD lambda_slope inf_le_right, distance_difference_via_common_lower_bound hB ho hD h_lin_indep_4 inf_le_right, distance_difference_via_common_lower_bound hA hB hD lambda_slope h_lin_indep_4]
  ring
private theorem signed_distance_difference_when_ordered (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) (h : B ≤ A) :
    N.atom_2 A - N.atom_2 B = (N.rel A B).toReal := by
  rw [signed_distance_difference_formula hA hB, N.rel_eq_zero_of_le_modular_lattice_metric h, ENNReal.toReal_zero, sub_zero]
private theorem rel_eq_ofReal_rank_diff (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) (h : B ≤ A) :
    N.rel A B = ENNReal.ofReal (N.atom_2 A - N.atom_2 B) := by
  rw [signed_distance_difference_when_ordered hA hB h, ENNReal.ofReal_toReal (rel_finite_on_lattice hA hB)]
private theorem shift_zero_is_id (A : N.L ι) : N.shift 0 ι A = A :=
  (N.shift 0 ι).injective (by rw [← N.shift_add, add_zero])
private theorem shift_rank_decomposition (s : ℝ) (A : N.L ι) :
    N.atom_2 (N.shift s ι A).1 = N.atom_2 A.1 + N.atom_2 (N.shift s ι ⟨_, N.T_o_in_C_unit ι⟩).1 := by
  have h := signed_distance_difference_formula (N.shift s ι A).2 (N.shift s ι ⟨_, N.T_o_in_C_unit ι⟩).2
  rw [N.rel_shift_invariant, N.rel_shift_invariant] at h
  rw [atom_2.eq_1 N A.1, ← h, sub_add_cancel]
private theorem shift_rank_additive_nonneg {s : ℝ} (hs : 0 ≤ s) (A : N.L ι) :
    N.atom_2 (N.shift s ι A).1 = N.atom_2 A.1 + s * Fintype.card ι := by
  obtain ⟨h, h'⟩ := N.shift_bound s ι hs
  rw [shift_rank_decomposition, atom_2.eq_1 N (N.shift s ι _).1, h', N.rel_eq_zero_of_le_modular_lattice_metric h, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_zero, sub_zero]
end Basic
variable {N ι} in
theorem rank_modular_eq (A B : N.L ι) : N.atom_2 (A ⊔ B).1 + N.atom_2 (A ⊓ B).1 = N.atom_2 A.1 + N.atom_2 B.1 := by
  have h := signed_distance_difference_when_ordered (A ⊔ B).2 B.2 le_sup_right
  have h' := signed_distance_difference_when_ordered A.2 (A ⊓ B).2 inf_le_left
  rw [Sublattice.coe_sup, N.todistance_structure_entropy_decomposition_determinant.rel_sup_right] at h
  rw [Sublattice.coe_inf, N.rel_inf_eq_rel] at h'
  rw [Sublattice.coe_sup, Sublattice.coe_inf]
  linarith
theorem rank_strictMono_x : StrictMono fun A : N.L ι => N.atom_2 A.1 := fun A B h => by
  have := ENNReal.toReal_pos (fun e => h.not_ge (N.strict e)) (rel_finite_on_lattice B.2 A.2)
  rwa [← signed_distance_difference_when_ordered B.2 A.2 h.le, sub_pos] at this
theorem monotone_seq_has_sup_lattice_rank_shift (a : ℕ → N.L ι) (h : Monotone a) (hb : BddAbove (Set.range fun n => N.atom_2 (a n).1)) :
    ∃ b : N.L ι, (∀ n, a n ≤ b) ∧ Tendsto (fun n => N.atom_2 (a n).1) atTop (𝓝 (N.atom_2 b.1)) := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨B, h₀, hB⟩ := N.complete.up (fun n => (a n).1) h <|
    ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C - N.atom_2 (a 0).1)) <| iSup_le fun n => by
      rw [rel_eq_ofReal_rank_diff (a n).2 (a 0).2 (h n.zero_le)]
      exact ENNReal.ofReal_le_ofReal (sub_le_sub_right (hC ⟨n, rfl⟩) _)
  have mem : B ∈ N.L ι := N.closed _ B (fun n => (a n).2) (by simpa only [h₀, zero_add] using hB)
  refine ⟨⟨B, mem⟩, fun n => N.strict (h₀ n), ?_⟩
  have lim := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hB).const_sub (N.atom_2 B)
  rw [ENNReal.toReal_zero, sub_zero] at lim
  refine lim.congr fun n => ?_
  rw [Function.comp_apply, ← signed_distance_difference_when_ordered mem (a n).2 (N.strict (h₀ n)), sub_sub_cancel]
theorem antitone_seq_has_inf_lattice_rank_shift (a : ℕ → N.L ι) (h : Antitone a) (hb : BddBelow (Set.range fun n => N.atom_2 (a n).1)) :
    ∃ b : N.L ι, (∀ n, b ≤ a n) ∧ Tendsto (fun n => N.atom_2 (a n).1) atTop (𝓝 (N.atom_2 b.1)) := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨B, h₀, hB⟩ := N.complete.down (fun n => (a n).1) h <|
    ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := N.atom_2 (a 0).1 - C)) <| iSup_le fun n => by
      rw [rel_eq_ofReal_rank_diff (a 0).2 (a n).2 (h n.zero_le)]
      exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (hC ⟨n, rfl⟩) _)
  have mem : B ∈ N.L ι := N.closed _ B (fun n => (a n).2) (by simpa only [h₀, add_zero] using hB)
  refine ⟨⟨B, mem⟩, fun n => N.strict (h₀ n), ?_⟩
  have lim := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hB).const_add (N.atom_2 B)
  rw [ENNReal.toReal_zero, add_zero] at lim
  refine lim.congr fun n => ?_
  rw [Function.comp_apply, ← signed_distance_difference_when_ordered (a n).2 mem (N.strict (h₀ n)), add_sub_cancel]
theorem shift_weight_add (s : ℝ) (A : N.L ι) : N.atom_2 (N.shift s ι A).1 = N.atom_2 A.1 + s * Fintype.card ι := by
  rcases le_total 0 s with hs | hs
  · exact shift_rank_additive_nonneg hs A
  · have h := shift_rank_additive_nonneg (neg_nonneg.2 hs) (N.shift s ι A)
    rw [← N.shift_add, neg_add_cancel, shift_zero_is_id] at h
    linarith
theorem rank_of_zero_is_zero : N.atom_2 (N.o.pow ι) = 0 := sub_self _
instance : shifted_valued_lattice (N.L ι) where
  val A := N.atom_2 A.1
  val_add_lattice := rank_modular_eq
  strict := N.rank_strictMono_x ι
  up := N.monotone_seq_has_sup_lattice_rank_shift ι
  down := N.antitone_seq_has_inf_lattice_rank_shift ι
  rank := Fintype.card ι
  shift s := N.shift s ι
  shift_add s t := N.shift_add s t ι
  val_filter_pad_mult := N.shift_weight_add ι
  base := ⟨_, N.T_o_in_C_unit ι⟩
  valuation_upper_bound_weighted_sum_evaluation := N.rank_of_zero_is_zero ι
  shift_ge_base s hs := (N.shift_bound s ι hs).1
abbrev X := shift_admissible_point (N.L Unit)
section Laws
variable {N ι} {κ : Type} [Fintype κ]
theorem rank_relation_finite (A B : N.L ι) : N.rel A.1 B.1 ≠ ∞ := rel_finite_on_lattice A.2 B.2
theorem rel_eq_ofReal (A B : N.L ι) : N.rel A.1 B.1 = ENNReal.ofReal (valued_lattice.rel A B) := by
  rw [← N.rel_inf_eq_rel]
  exact rel_eq_ofReal_rank_diff A.2 (A ⊓ B).2 inf_le_left
theorem rank_diff_eq_rel_toReal_diff (A B : N.L ι) : N.atom_2 A.1 - N.atom_2 B.1 = (N.rel A.1 B.1).toReal - (N.rel B.1 A.1).toReal :=
  signed_distance_difference_formula A.2 B.2
private theorem sub_module_map_eq_inf {μ : Type} [Fintype μ] [DecidableEq ι] {j : Matrix ι μ R} {p : Matrix κ ι R}
    {r : Matrix μ ι R} {s : Matrix ι κ R} (h₃ : j * r + s * p = 1) (h₄ : p * j = 0) (X : N.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) :
    (X.reindex_T j).map j = X ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T p ⊥ := by
  refine matroid_structure_entropy_decomposition_determinant_2.Sub.ext fun x => ⟨?_, fun ⟨hx, hp⟩ => ?_⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_comap.2 (matroid_structure_entropy_decomposition_determinant_2.Sub.mem_submodule_bot_iff.2 (by rw [matrix_apply_mul, h₄, mulVec_zero_2]))⟩
  · have e : base_tag_true N.W j (base_tag_true N.W r x) = x := by
      have := mulVec_one_x (R := R) x
      rwa [← h₃, mulVec_add_2, mulVec_mul_assoc, mulVec_mul_assoc, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_submodule_bot_iff.1 (matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_comap.1 hp), map_zero, add_zero] at this
    exact ⟨base_tag_true N.W r x, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_comap.2 (e.symm ▸ hx), e⟩
theorem degree_of_right_inverse {μ : Type} [Fintype μ] [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] (j : Matrix ι μ R)
    (p : Matrix κ ι R) (r : Matrix μ ι R) (s : Matrix ι κ R) (h₁ : r * j = 1) (h₂ : p * s = 1)
    (h₃ : j * r + s * p = 1) (h₄ : p * j = 0) {A : N.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (hA : A ∈ N.L ι) :
    N.atom_2 A = N.atom_2 (A.reindex_T j) + N.atom_2 (A.map p) := by
  have hj := (N.map_mem' r j h₁).2
  have hp := (N.map_mem' p s h₂).1
  have h_lub_diff : ∀ X ∈ N.L ι, ∀ D ∈ N.L ι, D ≤ X → N.atom_2 X - N.atom_2 D =
      N.atom_2 (X.map p) - N.atom_2 (D.map p) + (N.atom_2 (X.reindex_T j) - N.atom_2 (D.reindex_T j)) := fun X hX D hD h => by
    rw [signed_distance_difference_when_ordered hX hD h, signed_distance_difference_when_ordered (hp X hX) (hp D hD) (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_mono p h),
      signed_distance_difference_when_ordered (hj X hX) (hj D hD) (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_mono j h),
      ← ENNReal.toReal_add (rel_finite_on_lattice (hp X hX) (hp D hD)) (rel_finite_on_lattice (hj X hX) (hj D hD)),
      ← N.todistance_structure_entropy_decomposition_determinant.rel_map_adjunction j, sub_module_map_eq_inf h₃ h₄, ← N.todistance_structure_entropy_decomposition_determinant.rel_decomposition_submodule_relation_properties p h]
  have hD := (N.L ι).inf_mem hA (N.T_o_in_C_unit ι)
  have e := h_lub_diff A hA _ hD inf_le_left
  have e' := h_lub_diff _ (N.T_o_in_C_unit ι) _ hD inf_le_right
  rw [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_map_eq h₂, matroid_structure_entropy_decomposition_determinant_2.Sub.pow_map_inverse_matrix h₁, rank_of_zero_is_zero, rank_of_zero_is_zero, rank_of_zero_is_zero] at e'
  linarith
omit [Fintype ι] in
private theorem permutation_matrix_inverse [DecidableEq ι] (e : κ ≃ ι) : if_then_pick R e.symm * if_then_pick R e = 1 := by
  rw [reindex_mul_reindex, e.self_comp_symm, reindex_id_eq_one]
private theorem perm_preserves_feasible_set (e : κ ≃ ι) {X : N.tomatroid_structure_entropy_decomposition_determinant_2.Sub κ} (hX : X ∈ N.L κ) : X.reindex_T (if_then_pick R e) ∈ N.L ι := by
  classical
  exact (N.map_mem' _ _ (permutation_matrix_inverse e)).2 X hX
private theorem shift_commutes_with_permutation (s : ℝ) (e : κ ≃ ι) (X : N.L κ) :
    (N.shift s ι ⟨_, perm_preserves_feasible_set e X.2⟩).1 = (N.shift s κ X).1.reindex_T (if_then_pick R e) := by
  classical
  exact (N.det_mul_swap s _ _ (permutation_matrix_inverse e) X).2
private def sum_sigma_equiv_prod_option (ι J : Type) : (ι × J) ⊕ ι ≃ ι × Option J where
  toFun := Sum.elim (fun p => (p.1, some p.2)) fun i => (i, none)
  invFun p := p.2.elim (.inr p.1) fun j => .inl (p.1, j)
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro ⟨_, _ | _⟩ <;> rfl
theorem pi_feasible_set {J : Type} [Fintype J] {A : J → N.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (h : ∀ j, A j ∈ N.L ι) :
    matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod A ∈ N.L (ι × J) := by
  revert A
  refine Fintype.induction_empty_option
    (P := fun J _ => ∀ {A : J → N.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι}, (∀ j, A j ∈ N.L ι) → matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod A ∈ N.L (ι × J)) ?_ ?_ ?_ J
  · intro α β _ e ih A h
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    convert perm_preserves_feasible_set ((Equiv.refl ι).prodCongr e) (ih fun a => h (e a)) using 1
    refine matroid_structure_entropy_decomposition_determinant_2.Sub.ext fun x => ?_
    rw [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_of_linearMap_mem, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_iSup, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_iSup]
    exact e.surjective.forall
  · intro A _
    rw [matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_eq_of_isEmpty (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod A) (N.o.pow _)]
    exact N.T_o_in_C_unit _
  · intro α _ ih A h
    convert perm_preserves_feasible_set (sum_sigma_equiv_prod_option ι α) (N.sum_submodule_mem _ (ih fun a => h (some a)) _ (h none)) using 1
    refine matroid_structure_entropy_decomposition_determinant_2.Sub.ext fun x => ?_
    rw [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_of_linearMap_mem, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_sup, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_iSup, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_iSup, Option.forall, and_comm]
    rfl
private theorem pow_permutation_trivial (e : κ ≃ ι) (U : N.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit) : (U.pow κ).reindex_T (if_then_pick R e) = U.pow ι := by
  classical
  exact matroid_structure_entropy_decomposition_determinant_2.Sub.pow_map_inverse_matrix (permutation_matrix_inverse e) U
private theorem shift_pow_commutes (A : N.L Unit) : ∃ h : A.1.pow ι ∈ N.L ι,
    ∀ s, (N.shift s ι ⟨A.1.pow ι, h⟩).1 = (N.shift s Unit A).1.pow ι := by
  have equiv : ∀ {α β : Type} [Fintype α] [Fintype β] (_ : α ≃ β),
      (∃ h : A.1.pow α ∈ N.L α, ∀ s, (N.shift s α ⟨A.1.pow α, h⟩).1 = (N.shift s Unit A).1.pow α) →
      ∃ h : A.1.pow β ∈ N.L β, ∀ s, (N.shift s β ⟨A.1.pow β, h⟩).1 = (N.shift s Unit A).1.pow β := by
    rintro α β _ _ e ⟨h, hs⟩
    refine ⟨pow_permutation_trivial e A.1 ▸ perm_preserves_feasible_set e h, fun s => ?_⟩
    have := shift_commutes_with_permutation s e ⟨_, h⟩
    simpa only [hs, pow_permutation_trivial] using this
  refine Fintype.induction_empty_option (P := fun ι _ => ∃ h : A.1.pow ι ∈ N.L ι,
    ∀ s, (N.shift s ι ⟨A.1.pow ι, h⟩).1 = (N.shift s Unit A).1.pow ι) ?_ ?_ ?_ ι
  · intro α β _ e ih
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    exact equiv e ih
  · refine ⟨?_, fun s => matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_eq_of_isEmpty _ _⟩
    rw [matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_eq_of_isEmpty (A.1.pow _) (N.o.pow _)]
    exact N.T_o_in_C_unit _
  · rintro α _ ⟨h, hs⟩
    refine equiv (Equiv.optionEquivSumPUnit.{0} α).symm ?_
    have e : ∀ U : N.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit, U.pow (α ⊕ Unit) = (U.pow α).Sub_sum U := fun U => by
      rw [matroid_structure_entropy_decomposition_determinant_2.Sub.pow_add_sub, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_unit_eq_id]
    refine ⟨e A.1 ▸ N.sum_submodule_mem _ h _ A.2, fun s => ?_⟩
    have := N.norm_mul_2 s ⟨_, h⟩ A
    simpa only [hs, e] using this
theorem graded_algebra_pow {A : N.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit} (h : A ∈ N.L Unit) : A.pow ι ∈ N.L ι := (shift_pow_commutes ⟨A, h⟩).1
end Laws
end norm_structure_entropy_decomposition_determinant

end entropy_decomposition_determinant
