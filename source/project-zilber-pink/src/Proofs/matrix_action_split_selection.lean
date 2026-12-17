module
public import Proofs.empty_module_placeholder_3

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace diophantine_sieve_existence
universe u

section group_action_on_matroid
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι κ μ : Type}

theorem mulVec_apply_x [Fintype ι] (t : Matrix κ ι R) (x : ι → W) (k : κ) : multiplicative_action_instance W t x k = ∑ i, t k i • x i := rfl

theorem action_composition_group_action_height_bounds_2 [Fintype ι] [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) (x : ι → W) :
    multiplicative_action_instance W (s * t) x = multiplicative_action_instance W s (multiplicative_action_instance W t x) := entropy_decomposition_determinant.action_composition_group_action_height_bounds_2 s t x

theorem gl_rep_one [Fintype ι] [DecidableEq ι] (x : ι → W) : multiplicative_action_instance W (1 : Matrix ι ι R) x = x := entropy_decomposition_determinant.gl_rep_one x

theorem matrix_vec_mul_add [Fintype ι] (s t : Matrix κ ι R) (x : ι → W) : multiplicative_action_instance W (s + t) x = multiplicative_action_instance W s x + multiplicative_action_instance W t x := entropy_decomposition_determinant.matrix_vec_mul_add s t x

theorem graded_map_preserves_zero [Fintype ι] (x : ι → W) : multiplicative_action_instance W (0 : Matrix κ ι R) x = 0 := entropy_decomposition_determinant.graded_map_preserves_zero x

end group_action_on_matroid

def toColMatrix {R ι : Type} (v : ι → R) : Matrix ι Unit R := fun i _ => v i

theorem matrix_mul_col_eq {R ι κ : Type} [CommRing R] [Fintype ι] (t : Matrix κ ι R) (v : ι → R) :
    t * toColMatrix v = toColMatrix (t.mulVec v) := by ext i j; simp [toColMatrix, Matrix.mul_apply, Matrix.mulVec, dotProduct]

section Sub
variable {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] in
theorem submodule_extensionality {A B : M.Sub ι} (h : ∀ x, x ∈ A.1 ↔ x ∈ B.1) : A = B := Subtype.ext (Submodule.ext h)
theorem sub_sup_mem_iff {A B : M.Sub ι} {x : ι → M.W} : x ∈ (A ⊔ B).1 ↔ ∃ y ∈ A.1, ∃ z ∈ B.1, y + z = x := Submodule.mem_sup
theorem mem_preimage_iff_x {t : Matrix κ ι R} {B : M.Sub κ} {x : ι → M.W} :
    x ∈ (B.preimage_2 t).1 ↔ multiplicative_action_instance M.W t x ∈ B.1 := Iff.rfl
theorem mem_sub_pow {U : M.Sub Unit} {x : ι → M.W} : x ∈ (U.pow ι).1 ↔ ∀ i, (fun _ => x i) ∈ U.1 := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_pow

theorem top_pow_eq_top_matrix_split_and_selection_3 : (⊤ : M.Sub Unit).pow ι = ⊤ := matroid_structure_entropy_decomposition_determinant_4.Sub.pow_top_eq_top_submodule_rank_relation_3

theorem sub_map_map_comp (s : Matrix μ κ R) (t : Matrix κ ι R) (A : M.Sub ι) : (A.map t).map s = A.map (s * t) := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp s t A

theorem map_one_eq_self [DecidableEq ι] (A : M.Sub ι) : A.map (1 : Matrix ι ι R) = A := matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self A

theorem sub_comap_one_eq_self_matrix_split_and_selection [DecidableEq ι] (A : M.Sub ι) : A.preimage_2 (1 : Matrix ι ι R) = A := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_one_eq_self_matrix_split_and_selection A

theorem sub_comap_top (t : Matrix κ ι R) : (⊤ : M.Sub κ).preimage_2 t = ⊤ := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_top t

theorem preserves_pow {U : M.Sub Unit} (t : Matrix κ ι R) {x : ι → M.W} (hx : x ∈ (U.pow ι).1) :
    multiplicative_action_instance M.W t x ∈ (U.pow κ).1 := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_pow] at hx ⊢
  intro k
  have e : (fun _ : Unit => multiplicative_action_instance M.W t x k) = ∑ i, t k i • fun _ : Unit => x i := by funext u; simp [entropy_decomposition_determinant.mulVec_apply_x, Finset.sum_apply]
  rw [e]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hx i)

theorem pow_unit_iff {U : M.Sub Unit} {x : Unit → M.W} : x ∈ (U.pow Unit).1 ↔ x ∈ U.1 := by rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_pow]; exact ⟨fun hx => hx (), fun hx _ => hx⟩

theorem col_vec_preserves_pow {U : M.Sub Unit} (v : ι → R) {x : Unit → M.W} (hx : x ∈ U.1) :
    multiplicative_action_instance M.W (toColMatrix v) x ∈ (U.pow ι).1 := preserves_pow (toColMatrix v) (pow_unit_iff.2 hx)

end Sub

structure matrix_split_data {R ι κ : Type} [CommRing R] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (s : Matrix κ ι R) (r : Matrix ι κ R) (c : ι → R) (d : Matrix Unit ι R) : Prop where
  finite_selection_bound : s * r = 1
  h_col_matrix_zero : s * toColMatrix c = 0
  implies_cohomological_bound_hypotheses_3 : r * s + toColMatrix c * d = 1

namespace matrix_split_data
variable {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {s : Matrix κ ι R} {r : Matrix ι κ R} {c : ι → R} {d : Matrix Unit ι R}

theorem bounded_of_le {R' : Type} [CommRing R'] (f : R →+* R') (h : matrix_split_data s r c d) :
    matrix_split_data (s.map f) (r.map f) (fun i => f (c i)) (d.map f) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Matrix.map_mul, h.finite_selection_bound, Matrix.map_one _ f.map_zero f.map_one]
  · change s.map f * (toColMatrix c).map f = 0
    rw [← Matrix.map_mul, h.h_col_matrix_zero, Matrix.map_zero _ f.map_zero]
  · change r.map f * s.map f + (toColMatrix c).map f * d.map f = 1
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ f.map_add, h.implies_cohomological_bound_hypotheses_3,
      Matrix.map_one _ f.map_zero f.map_one]

theorem left_inverse_matrix_split_properties (h : matrix_split_data s r c d) (y : κ → M.W) : multiplicative_action_instance M.W s (multiplicative_action_instance M.W r y) = y := by rw [← entropy_decomposition_determinant.action_composition_group_action_height_bounds_2, h.finite_selection_bound, entropy_decomposition_determinant.gl_rep_one]

theorem col_vec_annihilated (h : matrix_split_data s r c d) (z : Unit → M.W) : multiplicative_action_instance M.W s (multiplicative_action_instance M.W (toColMatrix c) z) = 0 := by rw [← entropy_decomposition_determinant.action_composition_group_action_height_bounds_2, h.h_col_matrix_zero, entropy_decomposition_determinant.graded_map_preserves_zero]

theorem comap_comp_map_eq_id (h : matrix_split_data s r c d) {x : ι → M.W} (hx : multiplicative_action_instance M.W s x = 0) :
    multiplicative_action_instance M.W (toColMatrix c) (multiplicative_action_instance M.W d x) = x := by
  have e := congrArg (fun t : Matrix ι ι R => multiplicative_action_instance M.W t x) h.implies_cohomological_bound_hypotheses_3
  simpa only [entropy_decomposition_determinant.matrix_vec_mul_add, entropy_decomposition_determinant.action_composition_group_action_height_bounds_2, entropy_decomposition_determinant.gl_rep_one, hx, map_zero, zero_add] using e

variable (U : M.Sub Unit)

theorem comap_map_of_le_pow (h : matrix_split_data s r c d) {Y : M.Sub κ} (hY : Y ≤ U.pow κ) : (U.pow ι ⊓ Y.preimage_2 s).map s = Y := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_inf_comap_eq]
  exact inf_eq_right.2 fun y hy => ⟨multiplicative_action_instance M.W r y, preserves_pow r (hY hy), h.left_inverse_matrix_split_properties y⟩

theorem comap_distrib_over_sup (h : matrix_split_data s r c d) (B : M.Sub κ) (u : κ → R) :
    U.pow ι ⊓ (B ⊔ U.vec_single_of_vanishing u).preimage_2 s = (U.pow ι ⊓ B.preimage_2 s) ⊔ U.vec_single_of_vanishing (r.mulVec u) := by
  have boolean_component_weight : ∀ (v : ι → R) (w : M.W), (fun i => v i • w) = multiplicative_action_instance M.W (toColMatrix v) (fun _ : Unit => w) := by intro v w; funext i; simp [entropy_decomposition_determinant.mulVec_apply_x, toColMatrix]
  have hs : ∀ w : M.W, multiplicative_action_instance M.W s (fun i => r.mulVec u i • w) = fun k => u k • w := by
    intro w
    have hu : (fun k => u k • w) = multiplicative_action_instance M.W (toColMatrix u) (fun _ : Unit => w) := by funext k; simp [entropy_decomposition_determinant.mulVec_apply_x, toColMatrix]
    rw [boolean_component_weight (r.mulVec u) w, hu, ← entropy_decomposition_determinant.action_composition_group_action_height_bounds_2, matrix_mul_col_eq, Matrix.mulVec_mulVec, h.finite_selection_bound, Matrix.one_mulVec]
  apply le_antisymm
  · intro x hx
    have hx' : x ∈ (U.pow ι).1 ⊓ ((B ⊔ U.vec_single_of_vanishing u).preimage_2 s).1 := hx
    obtain ⟨hxU, hxs⟩ := Submodule.mem_inf.1 hx'
    obtain ⟨b, hb, z, hz, hbz⟩ := Submodule.mem_sup.1 (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x.1 hxs)
    obtain ⟨w, hw, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_smul_map_unit.1 hz
    have hcol : (fun i => r.mulVec u i • w) ∈ (U.pow ι).1 := by
      rw [boolean_component_weight]
      exact col_vec_preserves_pow _ hw
    refine Submodule.mem_sup.2 ⟨x - fun i => r.mulVec u i • w, ?_, _, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_smul_map_unit.2 ⟨w, hw, rfl⟩, sub_add_cancel _ _⟩
    refine Submodule.mem_inf.2 ⟨sub_mem hxU hcol, ?_⟩
    show multiplicative_action_instance M.W s (x - fun i => r.mulVec u i • w) ∈ B.1
    rw [map_sub, hs, ← hbz, add_sub_cancel_right]
    exact hb
  · refine sup_le (inf_le_inf_left _ (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_mono s le_sup_left)) ?_
    intro x hx
    obtain ⟨w, hw, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_smul_map_unit.1 hx
    refine Submodule.mem_inf.2 ⟨?_, ?_⟩
    · rw [boolean_component_weight]
      exact col_vec_preserves_pow _ hw
    · show multiplicative_action_instance M.W s (fun i => r.mulVec u i • w) ∈ (B ⊔ U.vec_single_of_vanishing u).1
      rw [hs]
      exact Submodule.mem_sup_right (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_smul_map_unit.2 ⟨w, hw, rfl⟩)

theorem sub_comap_map_eq (h : matrix_split_data s r c d) {Z : M.Sub ι} (one_point_weighted_sum_probabilistic_independence_bounds : Z ≤ U.pow ι) :
    U.pow ι ⊓ (Z.map s).preimage_2 s = Z ⊔ U.vec_single_of_vanishing c := by
  apply le_antisymm
  · intro x hx
    have hx' : x ∈ (U.pow ι).1 ⊓ ((Z.map s).preimage_2 s).1 := hx
    obtain ⟨hxU, hxs⟩ := Submodule.mem_inf.1 hx'
    obtain ⟨z, hz, hzx⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.1 (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x.1 hxs)
    have h_mem_u : z ∈ (U.pow ι).1 := one_point_weighted_sum_probabilistic_independence_bounds hz
    have hk : multiplicative_action_instance M.W s (x - z) = 0 := by rw [map_sub, hzx, sub_self]
    have hd : multiplicative_action_instance M.W d (x - z) ∈ U.1 := pow_unit_iff.1 (preserves_pow d (sub_mem hxU h_mem_u))
    have hcol : x - z ∈ (U.vec_single_of_vanishing c).1 := ⟨_, hd, h.comap_comp_map_eq_id hk⟩
    exact Submodule.mem_sup.2 ⟨z, hz, x - z, hcol, add_sub_cancel _ _⟩
  · refine sup_le (le_inf one_point_weighted_sum_probabilistic_independence_bounds (matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2.1 le_rfl)) ?_
    intro x hx
    obtain ⟨w, hw, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.1 hx
    refine Submodule.mem_inf.2 ⟨col_vec_preserves_pow c hw, ?_⟩
    show multiplicative_action_instance M.W s (multiplicative_action_instance M.W (toColMatrix c) w) ∈ (Z.map s).1
    rw [h.col_vec_annihilated]
    exact zero_mem _

end matrix_split_data

section Rel
variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {s : Matrix κ ι R} {r : Matrix ι κ R} {c : ι → R} {d : Matrix Unit ι R}

theorem rel_sup_trans (M : distance_structure_entropy_decomposition_determinant.{u} R) (A B : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) : M.rel (A ⊔ B) B = M.rel A B := by
  classical
  have e := M.rel_map (1 : Matrix ι ι R) A B
  rwa [matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_one_eq_self_matrix_split_and_selection] at e

theorem matrix_split_data.rel_preserved_under_comap (h : matrix_split_data s r c d) (M : distance_structure_entropy_decomposition_determinant.{u} R) (U : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit) {Y : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ}
    (hY : Y ≤ U.pow κ) (B : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ) :
    M.rel (U.pow ι ⊓ Y.preimage_2 s) (U.pow ι ⊓ B.preimage_2 s) = M.rel Y B := by
  have hP : U.pow ι ⊓ Y.preimage_2 s ≤ U.pow ι := inf_le_left
  calc M.rel (U.pow ι ⊓ Y.preimage_2 s) (U.pow ι ⊓ B.preimage_2 s)
      = M.rel (U.pow ι ⊓ Y.preimage_2 s) ((U.pow ι ⊓ Y.preimage_2 s) ⊓ (U.pow ι ⊓ B.preimage_2 s)) :=
        (M.rel_inf_eq_rel _ _).symm
    _ = M.rel (U.pow ι ⊓ Y.preimage_2 s) ((U.pow ι ⊓ Y.preimage_2 s) ⊓ B.preimage_2 s) := by
        rw [← inf_assoc, inf_eq_left.2 hP]
    _ = M.rel (U.pow ι ⊓ Y.preimage_2 s) (B.preimage_2 s) := M.rel_inf_eq_rel _ _
    _ = M.rel ((U.pow ι ⊓ Y.preimage_2 s).map s ⊔ B) B := (M.rel_map s _ _).symm
    _ = M.rel Y B := by rw [h.comap_map_of_le_pow U hY, rel_sup_trans]

theorem matrix_split_data.rank_complement_identity (h : matrix_split_data s r c d) (M : finite_strict_complete_distance.{u} R) (hc : Fintype.card ι = Fintype.card κ + 1)
    (T : M.Sub κ) : finite_strict_complete_distance.theta_log_map (M := M) (T.preimage_2 s) = finite_strict_complete_distance.theta_log_map T + M.lift_sum_formula := by
  have hsurj : (⊤ : M.Sub ι).map s = ⊤ := by
    have e := h.comap_map_of_le_pow (⊤ : M.Sub Unit) (Y := ⊤) (by simp)
    rwa [top_pow_eq_top_matrix_split_and_selection_3, sub_comap_top, inf_top_eq] at e
  have existence_of_differentiable_determinant_function : finite_strict_complete_distance.theta_log_map (M := M) ((⊥ : M.Sub κ).preimage_2 s) = M.lift_sum_formula := by
    have e := finite_strict_complete_distance.rank_map_decomposition (M := M) s (⊤ : M.Sub ι)
    rw [hsurj, top_inf_eq, finite_strict_complete_distance.rank_top_formula, finite_strict_complete_distance.rank_top_formula, hc] at e
    push_cast at e
    linear_combination -e
  have e := finite_strict_complete_distance.rank_map_decomposition (M := M) s (T.preimage_2 s)
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.comap_map_of_le_pow, hsurj, top_inf_eq, inf_eq_right.2 (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_mono s bot_le), existence_of_differentiable_determinant_function] at e
  exact e

end Rel

end diophantine_sieve_existence
end entropy_decomposition_determinant
