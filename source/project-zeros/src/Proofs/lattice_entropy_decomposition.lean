module

public import Proofs.submodule_relation_cauchy
public import Proofs.convex_combination_entropy
import Proofs.pow_submodule_relation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

structure admissible_lattice_structure_entropy_decomposition_determinant_3 (R : Type) [CommRing R] extends strict_complete_distance.{u} R where
  o : tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit
  L : ∀ (ι : Type) [Fintype ι], Sublattice (tomatroid_structure_entropy_decomposition_determinant_4.Sub ι)
  o_in_C_unit : ∀ ι [Fintype ι], o.pow ι ∈ L ι
  fin : ∀ {ι} [Fintype ι], ∀ A ∈ L ι, rel A (o.pow ι) ≠ ∞ ∧ rel (o.pow ι) A ≠ ∞
  Q_preserved_under_inf_preimage : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ A ∈ L ι, ∀ B ∈ L κ,
    A ⊓ B.preimage_2 t ∈ L ι
  map_sup_mem : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ A ∈ L ι, ∀ B ∈ L κ,
    A.map t ⊔ B ∈ L κ
  map_mem' : ∀ {ι κ} [Fintype ι] [Fintype κ] [DecidableEq κ] (t : Matrix κ ι R) (s : Matrix ι κ R),
    t * s = 1 → (∀ A ∈ L ι, A.map t ∈ L κ) ∧ ∀ A ∈ L ι, A.preimage_2 s ∈ L κ
  sum_submodule_mem : ∀ {ι κ} [Fintype ι] [Fintype κ], ∀ A ∈ L ι, ∀ B ∈ L κ, A.sum_submodule B ∈ L (ι ⊕ κ)
  closed : ∀ {ι} [Fintype ι] (A : ℕ → tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) (B), (∀ n, A n ∈ L ι) →
    Tendsto (fun n => rel (A n) B + rel B (A n)) atTop (𝓝 0) → B ∈ L ι
  shift : ℝ → ∀ (ι : Type) [Fintype ι], L ι ≃o L ι
  shift_add : ∀ s t ι [Fintype ι] A, shift (s + t) ι A = shift s ι (shift t ι A)
  rel_shift_invariant : ∀ s ι [Fintype ι] (A B : L ι), rel (shift s ι A).1 (shift s ι B).1 = rel A.1 B.1
  shift_bound : ∀ s ι [Fintype ι], 0 ≤ s → o.pow ι ≤ (shift s ι ⟨_, o_in_C_unit ι⟩).1 ∧
    rel (shift s ι ⟨_, o_in_C_unit ι⟩).1 (o.pow ι) = ENNReal.ofReal (s * Fintype.card ι)
  shift_commutes_with_ring_map : ∀ s {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : L ι) (B : L κ),
    (shift s κ ⟨_, map_sup_mem t A.1 A.2 B.1 B.2⟩).1 = (shift s ι A).1.map t ⊔ (shift s κ B).1
  norm_bound : ∀ s {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : L ι) (B : L κ),
    (shift s ι ⟨_, Q_preserved_under_inf_preimage t A.1 A.2 B.1 B.2⟩).1 = (shift s ι A).1 ⊓ (shift s κ B).1.preimage_2 t
  det_mul_swap : ∀ r {ι κ} [Fintype ι] [Fintype κ] [DecidableEq κ] (t : Matrix κ ι R)
    (s : Matrix ι κ R) (h : t * s = 1) (A : L ι),
    (shift r κ ⟨_, (map_mem' t s h).1 A.1 A.2⟩).1 = (shift r ι A).1.map t ∧
      (shift r κ ⟨_, (map_mem' t s h).2 A.1 A.2⟩).1 = (shift r ι A).1.preimage_2 s
  norm_mul_2 : ∀ r {ι κ} [Fintype ι] [Fintype κ] (A : L ι) (B : L κ),
    (shift r (ι ⊕ κ) ⟨_, sum_submodule_mem A.1 A.2 B.1 B.2⟩).1 = (shift r ι A).1.sum_submodule (shift r κ B).1

namespace admissible_lattice_structure_entropy_decomposition_determinant_3
variable {R : Type} [CommRing R] (N : admissible_lattice_structure_entropy_decomposition_determinant_3.{u} R) (ι : Type) [Fintype ι]
def lub_value {ι : Type} [Fintype ι] (A : N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) : ℝ :=
  (N.rel A (N.o.pow ι)).toReal - (N.rel (N.o.pow ι) A).toReal

theorem rank_zero_eq_zero : N.lub_value (N.o.pow ι) = 0 := sub_self _
section Basic
variable {N ι} {A B : N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι}

private theorem rel_ne_infinity_lattice_rank_shift_3 (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) : N.rel A B ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(N.fin A hA).1, (N.fin B hB).2⟩)
    (N.rel_triangle_ineq A (N.o.pow ι) B)

private theorem rel_difference_identity {D : N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (hA : A ∈ N.L ι) (hB : B ∈ N.L ι)
    (hD : D ∈ N.L ι) (h : D ≤ A) (h' : D ≤ B) :
    (N.rel A B).toReal - (N.rel B A).toReal = (N.rel A D).toReal - (N.rel B D).toReal := by
  have hI : A ⊓ B ∈ N.L ι := (N.L ι).infClosed hA hB
  have e1 := N.rel_add (le_inf h h') (inf_le_left : A ⊓ B ≤ A)
  have e2 := N.rel_add (le_inf h h') (inf_le_right : A ⊓ B ≤ B)
  rw [N.rel_inf_eq_rel] at e1
  rw [show N.rel B (A ⊓ B) = N.rel B A by rw [inf_comm]; exact N.rel_inf_eq_rel B A] at e2
  rw [e1, e2, ENNReal.toReal_add (rel_ne_infinity_lattice_rank_shift_3 hA hB) (rel_ne_infinity_lattice_rank_shift_3 hI hD),
    ENNReal.toReal_add (rel_ne_infinity_lattice_rank_shift_3 hB hA) (rel_ne_infinity_lattice_rank_shift_3 hI hD)]
  ring

private theorem height_diff_eq_rel_diff (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) :
    N.lub_value A - N.lub_value B = (N.rel A B).toReal - (N.rel B A).toReal := by
  have hO := N.o_in_C_unit ι
  have hD : A ⊓ B ⊓ N.o.pow ι ∈ N.L ι := (N.L ι).infClosed ((N.L ι).infClosed hA hB) hO
  unfold lub_value
  linarith [rel_difference_identity hA hO hD (inf_le_left.trans inf_le_left) inf_le_right,
    rel_difference_identity hB hO hD (inf_le_left.trans inf_le_right) inf_le_right,
    rel_difference_identity hA hB hD (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right)]

private theorem height_diff_eq_rel_when_le (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) (h : B ≤ A) :
    N.lub_value A - N.lub_value B = (N.rel A B).toReal := by
  rw [height_diff_eq_rel_diff hA hB, N.rel_zero_of_le h, ENNReal.toReal_zero, sub_zero]

private theorem rel_eq_ofReal_height_diff (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) (h : B ≤ A) :
    N.rel A B = ENNReal.ofReal (N.lub_value A - N.lub_value B) := by
  rw [height_diff_eq_rel_when_le hA hB h, ENNReal.ofReal_toReal (rel_ne_infinity_lattice_rank_shift_3 hA hB)]

private theorem shift_zero_eq_id_lattice_rank_shift_3 (A : N.L ι) : N.shift 0 ι A = A :=
  (N.shift 0 ι).injective (by rw [← N.shift_add, add_zero])

private theorem height_shift_nonneg {s : ℝ} (hs : 0 ≤ s) (A : N.L ι) :
    N.lub_value (N.shift s ι A).1 = N.lub_value A.1 + s * Fintype.card ι := by
  obtain ⟨hle, hrel⟩ := N.shift_bound s ι hs
  have h := height_diff_eq_rel_when_le (N.shift s ι ⟨_, N.o_in_C_unit ι⟩).2 (N.o_in_C_unit ι) hle
  rw [hrel, ENNReal.toReal_ofReal (by positivity)] at h
  have h1 := height_diff_eq_rel_diff (N.shift s ι A).2 (N.shift s ι ⟨_, N.o_in_C_unit ι⟩).2
  rw [N.rel_shift_invariant, N.rel_shift_invariant, ← height_diff_eq_rel_diff A.2 (N.o_in_C_unit ι)] at h1
  linarith [rank_zero_eq_zero N ι]
end Basic

variable {N ι} in
theorem height_modular_law (A B : N.L ι) :
    N.lub_value (A ⊔ B).1 + N.lub_value (A ⊓ B).1 = N.lub_value A.1 + N.lub_value B.1 := by
  have h1 := height_diff_eq_rel_when_le (A ⊔ B).2 A.2 (le_sup_left : A ≤ A ⊔ B)
  have h2 := height_diff_eq_rel_when_le B.2 (A ⊓ B).2 (inf_le_right : A ⊓ B ≤ B)
  erw [N.rel_sup_left_eq, ← N.rel_inf_eq_rel B.1, inf_comm] at h1
  linarith [h1.trans h2.symm]

theorem height_strictMono_x : StrictMono fun A : N.L ι => N.lub_value A.1 := by
  intro A B hAB
  have := ENNReal.toReal_pos (fun h0 => hAB.not_ge (N.strict h0)) (rel_ne_infinity_lattice_rank_shift_3 B.2 A.2)
  dsimp only
  linarith [height_diff_eq_rel_when_le B.2 A.2 hAB.le]

theorem exists_sup_of_monotone_bddAbove (a : ℕ → N.L ι) (h : Monotone a)
    (hb : BddAbove (Set.range fun n => N.lub_value (a n).1)) :
    ∃ b : N.L ι, (∀ n, a n ≤ b) ∧ Tendsto (fun n => N.lub_value (a n).1) atTop (𝓝 (N.lub_value b.1)) := by
  obtain ⟨C, hC⟩ := hb
  have hsup : (⨆ n, N.rel (a n).1 (a 0).1) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C - N.lub_value (a 0).1)) (iSup_le fun n =>
      (rel_eq_ofReal_height_diff (a n).2 (a 0).2 (h n.zero_le)).trans_le
        (ENNReal.ofReal_le_ofReal (by linarith [hC ⟨n, rfl⟩])))
  obtain ⟨B, hB1, etale_lifting_3⟩ := N.complete.up (fun n => (a n).1) h hsup
  have h_alg_indep_basis : B ∈ N.L ι := N.closed _ B (fun n => (a n).2) (by simpa [hB1] using etale_lifting_3)
  refine ⟨⟨B, h_alg_indep_basis⟩, fun n => N.strict (hB1 n), ?_⟩
  convert (tendsto_const_nhds (x := N.lub_value B)).sub
    ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp etale_lifting_3) using 2
  · simp [← height_diff_eq_rel_when_le h_alg_indep_basis (a _).2 (N.strict (hB1 _))]
  · simp

theorem exists_inf_of_antitone_bddBelow (a : ℕ → N.L ι) (h : Antitone a)
    (hb : BddBelow (Set.range fun n => N.lub_value (a n).1)) :
    ∃ b : N.L ι, (∀ n, b ≤ a n) ∧ Tendsto (fun n => N.lub_value (a n).1) atTop (𝓝 (N.lub_value b.1)) := by
  obtain ⟨C, hC⟩ := hb
  have hsup : (⨆ n, N.rel (a 0).1 (a n).1) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := N.lub_value (a 0).1 - C)) (iSup_le fun n =>
      (rel_eq_ofReal_height_diff (a 0).2 (a n).2 (h n.zero_le)).trans_le
        (ENNReal.ofReal_le_ofReal (by linarith [hC ⟨n, rfl⟩])))
  obtain ⟨B, hB1, etale_lifting_3⟩ := N.complete.down (fun n => (a n).1) h hsup
  have h_alg_indep_basis : B ∈ N.L ι := N.closed _ B (fun n => (a n).2) (by simpa [hB1] using etale_lifting_3)
  refine ⟨⟨B, h_alg_indep_basis⟩, fun n => N.strict (hB1 n), ?_⟩
  convert (tendsto_const_nhds (x := N.lub_value B)).add
    ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp etale_lifting_3) using 2
  · simp [← height_diff_eq_rel_when_le (a _).2 h_alg_indep_basis (N.strict (hB1 _))]
  · simp

theorem height_shift_all_s (s : ℝ) (A : N.L ι) :
    N.lub_value (N.shift s ι A).1 = N.lub_value A.1 + s * Fintype.card ι := by
  rcases le_or_gt 0 s with hs | hs
  · exact height_shift_nonneg hs A
  · have h := height_shift_nonneg (neg_nonneg.2 hs.le) (N.shift s ι A)
    rw [← N.shift_add, neg_add_cancel, shift_zero_eq_id_lattice_rank_shift_3] at h
    linarith

instance : shifted_valued_lattice (N.L ι) where
  val A := N.lub_value A.1
  val_add_modular := height_modular_law
  strict := height_strictMono_x N ι
  up := exists_sup_of_monotone_bddAbove N ι
  down := exists_inf_of_antitone_bddBelow N ι
  rank := Fintype.card ι
  shift s := N.shift s ι
  shift_add s t := N.shift_add s t ι
  val_filter_pad_mult := height_shift_all_s N ι
  base := ⟨_, N.o_in_C_unit ι⟩
  val_bound_with_log_card := rank_zero_eq_zero N ι
  shift_ge_base s hs := (N.shift_bound s ι hs).1

abbrev X := filtration_data_field_galois_approximation (N.L Unit)
section Laws
variable {N ι} {κ : Type} [Fintype κ]

theorem rel_C_L_finite (A B : N.L ι) : N.rel A.1 B.1 ≠ ∞ := rel_ne_infinity_lattice_rank_shift_3 A.2 B.2

theorem rel_eq_ofReal_rel (A B : N.L ι) : N.rel A.1 B.1 = ENNReal.ofReal (valued_lattice.rel A B) :=
  (N.rel_inf_eq_rel A.1 B.1).symm.trans (rel_eq_ofReal_height_diff A.2 (A ⊓ B).2 inf_le_left)

theorem height_diff_eq_rel_diff_unfolded (A B : N.L ι) :
    N.lub_value A.1 - N.lub_value B.1 = (N.rel A.1 B.1).toReal - (N.rel B.1 A.1).toReal := height_diff_eq_rel_diff A.2 B.2

private theorem complement_map_eq_inf {μ : Type} [Fintype μ] [DecidableEq ι] {j : Matrix ι μ R}
    {p : Matrix κ ι R} {r : Matrix μ ι R} {s : Matrix ι κ R} (h₃ : j * r + s * p = 1)
    (h₄ : p * j = 0) (X : N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) : (X.preimage_2 j).map j = X ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 p ⊥ := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.comap_map_of_le_pow, inf_comm]
  congr 1
  refine le_antisymm ?_ (matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.2 fun x hx => ?_)
  · rw [matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose, h₄, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_zero_eq_top]
  · have hp : base_tag_true N.W p x = 0 := by simpa using matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x.1 hx
    refine matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.2 ⟨base_tag_true N.W r x, by simp, ?_⟩
    simpa [matrix_vec_mul_add, tensor_action_mul, hp] using   congrArg (fun t => base_tag_true N.W t x) h₃

private theorem pow_map_eq_of_right_inverse [DecidableEq κ] {p : Matrix κ ι R} {s : Matrix ι κ R}
    (h : p * s = 1) (U : N.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit) : (U.pow ι).map p = U.pow κ := by
  refine le_antisymm (matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.2 fun y hy => ?_) ?_
  · obtain ⟨x, hx, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.1 hy
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_pow] at hx ⊢
    refine fun k => ?_
    convert Submodule.sum_mem (t := Finset.univ) _ fun i _ => Submodule.smul_mem _ (p k i) (hx i)
      using 1
    funext u
    simp [mulVec_apply_x, Finset.sum_apply]
  · calc U.pow κ = ((U.pow κ).map s).map p := by rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, h, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self]
      _ ≤ (U.pow ι).map p :=
        matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono p (matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2.2 (matroid_structure_entropy_decomposition_determinant_4.Sub.pow_map_eq_pow_of_mul_eq_one h U).ge)

theorem degree_right_inverse_formula {μ : Type} [Fintype μ] [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]
    (j : Matrix ι μ R) (p : Matrix κ ι R) (r : Matrix μ ι R) (s : Matrix ι κ R) (h₁ : r * j = 1)
    (h₂ : p * s = 1) (h₃ : j * r + s * p = 1) (h₄ : p * j = 0) {A : N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι}
    (hA : A ∈ N.L ι) : N.lub_value A = N.lub_value (A.preimage_2 j) + N.lub_value (A.map p) := by
  have hO := N.o_in_C_unit ι
  have hD : A ⊓ N.o.pow ι ∈ N.L ι := (N.L ι).infClosed hA hO
  have hj : ∀ {X}, X ∈ N.L ι → X.preimage_2 j ∈ N.L μ := fun hX => (N.map_mem' r j h₁).2 _ hX
  have hp : ∀ {X}, X ∈ N.L ι → X.map p ∈ N.L κ := fun hX => (N.map_mem' p s h₂).1 _ hX
  have key : ∀ {X}, X ∈ N.L ι → A ⊓ N.o.pow ι ≤ X → (N.rel X (A ⊓ N.o.pow ι)).toReal =
      (N.lub_value (X.map p) - N.lub_value ((A ⊓ N.o.pow ι).map p)) +
        (N.lub_value (X.preimage_2 j) - N.lub_value ((A ⊓ N.o.pow ι).preimage_2 j)) := by
    intro X hX hle
    rw [height_diff_eq_rel_when_le (hp hX) (hp hD) (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono p hle),
      height_diff_eq_rel_when_le (hj hX) (hj hD) (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_mono j hle),
      ← ENNReal.toReal_add (rel_ne_infinity_lattice_rank_shift_3 (hp hX) (hp hD)) (rel_ne_infinity_lattice_rank_shift_3 (hj hX) (hj hD)),
      N.rel_decomposition_map p hle, ← complement_map_eq_inf h₃ h₄, N.rel_map_commutation j]
  have valuation_bound_8 := key hO inf_le_right
  rw [pow_map_eq_of_right_inverse h₂, matroid_structure_entropy_decomposition_determinant_4.Sub.pow_map_eq_pow_of_mul_eq_one h₁, rank_zero_eq_zero, rank_zero_eq_zero] at valuation_bound_8
  linarith [rank_zero_eq_zero N ι, key hA inf_le_left,
    (height_diff_eq_rel_diff hA hO).trans (rel_difference_identity hA hO hD inf_le_left inf_le_right)]

private theorem complement_preserves_L (e : κ ≃ ι) {X : N.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ} (hX : X ∈ N.L κ) :
    X.preimage_2 (ite_choice R e) ∈ N.L ι := by
  classical
  exact (N.map_mem' (ite_choice R e.symm) (ite_choice R e)
    (by rw [diagonal_matrix_mul, Equiv.self_comp_symm, diagonal_matrix_id])).2 X hX

private theorem pi_mem_L_equiv_index {J J' : Type} [Fintype J] [Fintype J'] (e : J ≃ J')
    (h : ∀ A : J → N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι, (∀ j, A j ∈ N.L ι) → matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x A ∈ N.L (ι × J))
    (A : J' → N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) (hA : ∀ j, A j ∈ N.L ι) : matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x A ∈ N.L (ι × J') := by
  convert complement_preserves_L ((Equiv.refl ι).prodCongr e) (h (A ∘ e) fun j => hA (e j)) using 1
  ext x
  simp [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup, Function.comp_def, e.forall_congr_left]

private theorem pi_mem_L_option {J : Type} [Fintype J]
    (h : ∀ A : J → N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι, (∀ j, A j ∈ N.L ι) → matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x A ∈ N.L (ι × J))
    (A : Option J → N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) (hA : ∀ j, A j ∈ N.L ι) :
    matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x A ∈ N.L (ι × Option J) := by
  convert complement_preserves_L (((Equiv.refl ι).prodCongr (Equiv.optionEquivSumPUnit.{0} J)).trans
    ((Equiv.prodSumDistrib ι J PUnit).trans ((Equiv.refl _).sumCongr (Equiv.prodPUnit ι)))).symm
    (N.sum_submodule_mem _ (h (A ∘ some) fun j => hA _) _ (hA none)) using 1
  ext x
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_of_linearMap_mem, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_sup, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup]
  simp [Option.forall, and_comm]

theorem iInf_comap_mem_D {J : Type} [Fintype J] {A : J → N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (h : ∀ j, A j ∈ N.L ι) :
    matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x A ∈ N.L (ι × J) := by
  refine Fintype.induction_empty_option (P := fun J [Fintype J] => ∀ A : J → N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι,
    (∀ j, A j ∈ N.L ι) → matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x A ∈ N.L (ι × J)) ?_ ?_ (fun _ => pi_mem_L_option) J A h
  · intro α β _ e h
    let := Fintype.ofEquiv β e.symm
    exact pi_mem_L_equiv_index e h
  · intro A _
    convert N.o_in_C_unit (ι × PEmpty) using 1
    ext x
    simp [Subsingleton.elim x 0, zero_mem]

theorem pow_mem_closed {A : N.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit} (h : A ∈ N.L Unit) : A.pow ι ∈ N.L ι := by
  convert complement_preserves_L (Equiv.punitProd ι) (iInf_comap_mem_D (J := ι) fun _ => h) using 1
  ext x
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_pow, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_of_linearMap_mem, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup]
  rfl
end Laws
end admissible_lattice_structure_entropy_decomposition_determinant_3

end entropy_decomposition_determinant
