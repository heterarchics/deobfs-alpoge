module

public import Proofs.empty_module_placeholder_2

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace diophantine_sieve_existence
universe u

section group_action_on_matroid
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι κ μ : Type}

theorem mulVec_apply_x [Fintype ι] (t : Matrix κ ι R) (x : ι → W) (k : κ) : base_tag_true W t x k = ∑ i, t k i • x i := rfl

theorem mulVec_mul_assoc [Fintype ι] [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) (x : ι → W) :
    base_tag_true W (s * t) x = base_tag_true W s (base_tag_true W t x) := by
  funext m
  simp only [mulVec_apply_x, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

theorem mulVec_one_x [Fintype ι] [DecidableEq ι] (x : ι → W) : base_tag_true W (1 : Matrix ι ι R) x = x := by
  funext i
  simp [mulVec_apply_x, Matrix.one_apply]

theorem mulVec_add_2 [Fintype ι] (s t : Matrix κ ι R) (x : ι → W) : base_tag_true W (s + t) x = base_tag_true W s x + base_tag_true W t x := by
  funext k
  simp [mulVec_apply_x, add_smul, Finset.sum_add_distrib]

theorem mulVec_zero_2 [Fintype ι] (x : ι → W) : base_tag_true W (0 : Matrix κ ι R) x = 0 := by
  funext k
  simp [mulVec_apply_x]

end group_action_on_matroid

def toColMatrix {R ι : Type} (v : ι → R) : Matrix ι Unit R := fun i _ => v i

theorem mul_toColMatrix_eq_toColMatrix_mulVec {R ι κ : Type} [CommRing R] [Fintype ι] (t : Matrix κ ι R) (v : ι → R) :
    t * toColMatrix v = toColMatrix (t.mulVec v) := rfl

section Sub
variable {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_2.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] in
theorem sub_ext_of_mem_iff {A B : M.Sub ι} (h : ∀ x, x ∈ A.1 ↔ x ∈ B.1) : A = B := Subtype.ext (Submodule.ext h)
theorem submodule_sup_mem_iff {A B : M.Sub ι} {x : ι → M.W} : x ∈ (A ⊔ B).1 ↔ ∃ y ∈ A.1, ∃ z ∈ B.1, y + z = x :=
  Submodule.mem_sup
theorem mem_sub_comap {t : Matrix κ ι R} {B : M.Sub κ} {x : ι → M.W} :
    x ∈ (B.reindex_T t).1 ↔ base_tag_true M.W t x ∈ B.1 := Iff.rfl
theorem mem_sub_pow {U : M.Sub Unit} {x : ι → M.W} : x ∈ (U.pow ι).1 ↔ ∀ i, (fun _ => x i) ∈ U.1 := by
  simp only [matroid_structure_entropy_decomposition_determinant_2.Sub.pow, Submodule.mem_iInf, Submodule.mem_comap]
  rfl

theorem top_pow_eq_top_matrix_split_and_selection_2 : (⊤ : M.Sub Unit).pow ι = ⊤ := top_le_iff.1 fun _ _ => mem_sub_pow.2 fun _ => trivial

theorem sub_map_map (s : Matrix μ κ R) (t : Matrix κ ι R) (A : M.Sub ι) : (A.map t).map s = A.map (s * t) := by
  refine sub_ext_of_mem_iff fun z => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, mulVec_mul_assoc s t x⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, (mulVec_mul_assoc s t x).symm⟩

theorem sub_map_one [DecidableEq ι] (A : M.Sub ι) : A.map (1 : Matrix ι ι R) = A := by
  refine sub_ext_of_mem_iff fun z => ⟨?_, fun hz => ⟨z, hz, mulVec_one_x z⟩⟩
  rintro ⟨x, hx, rfl⟩
  rwa [mulVec_one_x]

theorem sub_comap_one [DecidableEq ι] (A : M.Sub ι) : A.reindex_T (1 : Matrix ι ι R) = A :=
  sub_ext_of_mem_iff fun z => by rw [mem_sub_comap, mulVec_one_x]

theorem sub_comap_top (t : Matrix κ ι R) : (⊤ : M.Sub κ).reindex_T t = ⊤ := top_le_iff.1 fun _ _ => trivial

theorem pow_mem_of_mem_pow {U : M.Sub Unit} (t : Matrix κ ι R) {x : ι → M.W} (hx : x ∈ (U.pow ι).1) :
    base_tag_true M.W t x ∈ (U.pow κ).1 := by
  refine mem_sub_pow.2 fun k => ?_
  have : (fun _ : Unit => base_tag_true M.W t x k) = ∑ i, t k i • fun _ : Unit => x i := by
    funext _
    simp [mulVec_apply_x]
  rw [this]
  exact U.1.sum_mem fun i _ => U.1.smul_mem _ (mem_sub_pow.1 hx i)

theorem mem_pow_unit_iff {U : M.Sub Unit} {x : Unit → M.W} : x ∈ (U.pow Unit).1 ↔ x ∈ U.1 :=
  mem_sub_pow.trans ⟨fun h => h (), fun h _ => h⟩

theorem scalar_mul_mem_pow {U : M.Sub Unit} (v : ι → R) {x : Unit → M.W} (hx : x ∈ U.1) :
    base_tag_true M.W (toColMatrix v) x ∈ (U.pow ι).1 := pow_mem_of_mem_pow _ (mem_pow_unit_iff.2 hx)

end Sub

structure matrix_split_data {R ι κ : Type} [CommRing R] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (s : Matrix κ ι R) (r : Matrix ι κ R) (c : ι → R) (d : Matrix Unit ι R) : Prop where
  core_K_indexed : s * r = 1
  h_col_matrix_zero : s * toColMatrix c = 0
  rational_linear_map_integrality : r * s + toColMatrix c * d = 1

namespace matrix_split_data
variable {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_2.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {s : Matrix κ ι R} {r : Matrix ι κ R} {c : ι → R} {d : Matrix Unit ι R}

theorem cast_degree {R' : Type} [CommRing R'] (f : R →+* R') (h : matrix_split_data s r c d) :
    matrix_split_data (s.map f) (r.map f) (fun i => f (c i)) (d.map f) where
  core_K_indexed := by rw [← Matrix.map_mul, h.core_K_indexed, Matrix.map_one _ f.map_zero f.map_one]
  h_col_matrix_zero := by
    have : toColMatrix (fun i => f (c i)) = (toColMatrix c).map f := rfl
    rw [this, ← Matrix.map_mul, h.h_col_matrix_zero, Matrix.map_zero _ f.map_zero]
  rational_linear_map_integrality := by
    have : toColMatrix (fun i => f (c i)) = (toColMatrix c).map f := rfl
    rw [this, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ f.map_add, h.rational_linear_map_integrality,
      Matrix.map_one _ f.map_zero f.map_one]

theorem split_left_inverse_matrix_split_properties (h : matrix_split_data s r c d) (y : κ → M.W) : base_tag_true M.W s (base_tag_true M.W r y) = y := by
  rw [← mulVec_mul_assoc, h.core_K_indexed, mulVec_one_x]

theorem scalar_c_annihilates (h : matrix_split_data s r c d) (z : Unit → M.W) : base_tag_true M.W s (base_tag_true M.W (toColMatrix c) z) = 0 := by
  rw [← mulVec_mul_assoc, h.h_col_matrix_zero, mulVec_zero_2]

theorem split_kernel_recovery (h : matrix_split_data s r c d) {x : ι → M.W} (hx : base_tag_true M.W s x = 0) :
    base_tag_true M.W (toColMatrix c) (base_tag_true M.W d x) = x := by
  have := mulVec_add_2 (r * s) (toColMatrix c * d) x
  rw [h.rational_linear_map_integrality, mulVec_one_x, mulVec_mul_assoc, mulVec_mul_assoc, hx, map_zero, zero_add] at this
  exact this.symm

variable (U : M.Sub Unit)

theorem sub_map_comap (h : matrix_split_data s r c d) {Y : M.Sub κ} (hY : Y ≤ U.pow κ) : (U.pow ι ⊓ Y.reindex_T s).map s = Y := by
  refine sub_ext_of_mem_iff fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact hx.2
  · refine ⟨base_tag_true M.W r y, ⟨pow_mem_of_mem_pow r (hY hy), ?_⟩, h.split_left_inverse_matrix_split_properties y⟩
    exact mem_sub_comap.2 ((h.split_left_inverse_matrix_split_properties y).symm ▸ hy)

theorem inf_sup_comul_shift (h : matrix_split_data s r c d) (B : M.Sub κ) (u : κ → R) :
    U.pow ι ⊓ (B ⊔ U.mod_index u).reindex_T s = (U.pow ι ⊓ B.reindex_T s) ⊔ U.mod_index (r.mulVec u) := by
  have hs : ∀ z, base_tag_true M.W s (base_tag_true M.W (toColMatrix (r.mulVec u)) z) = base_tag_true M.W (toColMatrix u) z := fun z => by
    rw [← mul_toColMatrix_eq_toColMatrix_mulVec, mulVec_mul_assoc, h.split_left_inverse_matrix_split_properties]
  refine sub_ext_of_mem_iff fun x => ⟨?_, fun hx => ?_⟩
  · rintro ⟨hx, hx'⟩
    obtain ⟨b, hb, _, ⟨z, hz, rfl⟩, hsum⟩ := submodule_sup_mem_iff.1 (mem_sub_comap.1 hx')
    refine submodule_sup_mem_iff.2 ⟨x - base_tag_true M.W (toColMatrix (r.mulVec u)) z, ⟨?_, ?_⟩, _, ⟨z, hz, rfl⟩, sub_add_cancel _ _⟩
    · exact Submodule.sub_mem _ hx (scalar_mul_mem_pow _ hz)
    · change base_tag_true M.W s _ ∈ B.1
      rw [map_sub, hs, ← hsum]
      exact (add_sub_cancel_right b _).symm ▸ hb
  · obtain ⟨y, ⟨hy, hy'⟩, _, ⟨z, hz, rfl⟩, rfl⟩ := submodule_sup_mem_iff.1 hx
    refine ⟨Submodule.add_mem _ hy (scalar_mul_mem_pow _ hz), ?_⟩
    change base_tag_true M.W s _ ∈ (B ⊔ U.mod_index u).1
    rw [map_add]
    exact submodule_sup_mem_iff.2 ⟨_, hy', _, ⟨z, hz, (hs z).symm⟩, rfl⟩

theorem sub_comap_map (h : matrix_split_data s r c d) {Z : M.Sub ι} (morphism_evaluation_at_points : Z ≤ U.pow ι) :
    U.pow ι ⊓ (Z.map s).reindex_T s = Z ⊔ U.mod_index c := by
  refine sub_ext_of_mem_iff fun x => ⟨?_, fun hx => ?_⟩
  · rintro ⟨hx, z, hz, log_height_upper_bound_height_bounds_and_monotonicity⟩
    have existence_of_differentiable_determinant_function : base_tag_true M.W s (x - z) = 0 := by rw [map_sub, log_height_upper_bound_height_bounds_and_monotonicity, sub_self]
    have hd : base_tag_true M.W d (x - z) ∈ U.1 := mem_pow_unit_iff.1 (pow_mem_of_mem_pow d (Submodule.sub_mem _ hx (morphism_evaluation_at_points hz)))
    exact submodule_sup_mem_iff.2 ⟨z, hz, x - z, ⟨_, hd, h.split_kernel_recovery existence_of_differentiable_determinant_function⟩, add_sub_cancel _ _⟩
  · obtain ⟨z, hz, _, ⟨w, hw, rfl⟩, rfl⟩ := submodule_sup_mem_iff.1 hx
    refine ⟨Submodule.add_mem _ (morphism_evaluation_at_points hz) (scalar_mul_mem_pow _ hw), z, hz, ?_⟩
    have := h.scalar_c_annihilates (M := M) w
    rw [map_add]
    exact (add_zero _).symm.trans (congrArg _ this.symm)

end matrix_split_data

section Rel
variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {s : Matrix κ ι R} {r : Matrix ι κ R} {c : ι → R} {d : Matrix Unit ι R}

theorem rel_sup_additivity (M : distance_structure_entropy_decomposition_determinant.{u} R) (A B : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) : M.rel (A ⊔ B) B = M.rel A B := by
  have := M.rel_map (1 : Matrix ι ι R) A B
  rwa [sub_map_one, sub_comap_one] at this

theorem matrix_split_data.rel_inf_comul_eq_rel (h : matrix_split_data s r c d) (M : distance_structure_entropy_decomposition_determinant.{u} R) (U : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit) {Y : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub κ}
    (hY : Y ≤ U.pow κ) (B : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub κ) :
    M.rel (U.pow ι ⊓ Y.reindex_T s) (U.pow ι ⊓ B.reindex_T s) = M.rel Y B := by
  have h1 := M.rel_map s (U.pow ι ⊓ Y.reindex_T s) B
  rw [h.sub_map_comap U hY, rel_sup_additivity] at h1
  rw [h1, ← M.rel_inf_eq_rel, ← M.rel_inf_eq_rel _ (B.reindex_T s), ← inf_inf_distrib_left, inf_assoc]

theorem matrix_split_data.comul_rank_add_one (h : matrix_split_data s r c d) (M : finite_strict_complete_distance.{u} R) (hc : Fintype.card ι = Fintype.card κ + 1)
    (T : M.Sub κ) : finite_strict_complete_distance.log_cubed_bound (M := M) (T.reindex_T s) = finite_strict_complete_distance.log_cubed_bound T + M.top_val := by
  have key : ∀ T : M.Sub κ, finite_strict_complete_distance.log_cubed_bound (M := M) (T.reindex_T s) =
      finite_strict_complete_distance.log_cubed_bound T + finite_strict_complete_distance.log_cubed_bound (M := M) (matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T s (⊥ : M.Sub κ)) := fun T => by
    have height_invariance_under_field_embedding := h.sub_map_comap (⊤ : M.Sub Unit) (Y := T) (le_top.trans top_pow_eq_top_matrix_split_and_selection_2.ge)
    rw [top_pow_eq_top_matrix_split_and_selection_2, top_inf_eq] at height_invariance_under_field_embedding
    have existence_of_differentiable_determinant_function : T.reindex_T s ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T s ⊥ = matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T s ⊥ :=
      inf_eq_right.2 fun x hx => (bot_le : ⊥ ≤ T) hx
    rw [finite_strict_complete_distance.entropy_map_add_comap s (T.reindex_T s), height_invariance_under_field_embedding, existence_of_differentiable_determinant_function]
  have htop := key ⊤
  rw [sub_comap_top, finite_strict_complete_distance.val_top_formula, finite_strict_complete_distance.val_top_formula, hc] at htop
  rw [key T]
  push_cast at htop
  linarith

end Rel

end diophantine_sieve_existence
end entropy_decomposition_determinant
