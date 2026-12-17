module

public import Proofs.indexed_norm_tag_height
import Proofs.matrix_norm_bounds_2
import Proofs.interval_sublattice_map
import Proofs.submodule_lattice_continuity
import Proofs.lattice_bound_monotonicity

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber

namespace norm_structure_indexed_norm_entropy_fiber
variable {C R : Type} [Preorder C] [Preorder R] (r : norm_structure_indexed_norm_entropy_fiber C R)
  {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']

theorem sum_option_equiv (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ) (e : ι' ≃ ι) (f : κ' ≃ κ) :
    r.N (b ∘ f) (a ∘ e) (m.submatrix f e) = r.N b a m := submodule_lattice_relation.sum_option_equiv r b a m e f
theorem norm_finite_matrix_bound (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ) :
    (r.N b a m : ℝ) ≤ ∑ k, ∑ i, r.one_2 (b k) (a i) := submodule_lattice_relation.norm_finite_matrix_bound r b a m
theorem ultrafilter_limit_exists_rmk_norm_duality {S : Type} (𝒰 : Ultrafilter S) (r : S → norm_structure_indexed_norm_entropy_fiber C R)
    (h : ∀ b a, ∃ B : ℝ, ∀ᶠ σ in (𝒰 : Filter S), (r σ).one_2 b a ≤ B) :
    ∃ r' : norm_structure_indexed_norm_entropy_fiber C R, ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ),
      Tendsto (fun σ => (r σ).N b a m) 𝒰 (𝓝 (r'.N b a m)) := submodule_lattice_relation.ultrafilter_limit_exists_rmk_norm_duality 𝒰 r h
end norm_structure_indexed_norm_entropy_fiber

theorem norm_structure_indexed_norm_entropy_fiber.good_shift_structure.swap_2 {C R : Type} {r : finite_gen_and_algebraic_trivial C R} (h : r.good_shift_structure) : r.swap_2.good_shift_structure := by
  have tag_up_neg_swap : ∀ {T ι : Type} (c : ℝ) (a : ι → Tag T), Tag.int_neg_primrec ∘ Tag.up c ∘ a = Tag.up (-c) ∘ Tag.int_neg_primrec ∘ a :=
    fun c a => funext fun i => Tag.ext rfl (neg_add _ _)
  refine ⟨fun b a m c => ?_, fun b a m c => ?_⟩
  · rw [r.rmk_dual_spec, r.rmk_dual_spec, tag_up_neg_swap, h.row, neg_neg]
  · rw [r.rmk_dual_spec, r.rmk_dual_spec, tag_up_neg_swap, h.col]

section len
variable (M : strict_complete_distance.{0} ℚ) {ι : Type} [Fintype ι]

structure algebraic_cocycle_data (A B : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit) where
  N : finite_strict_complete_distance.{0} ℚ
  read : ∀ (ι : Type) [Fintype ι], M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι →o N.Sub ι
  surj : ∀ (ι : Type) [Fintype ι] (S : N.Sub ι), ∃ S', B.pow ι ≤ S' ∧ S' ≤ A.pow ι ∧ read ι S' = S
  read_preserves_rel : ∀ (ι : Type) [Fintype ι] (S T : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι), B.pow ι ≤ S → S ≤ A.pow ι → B.pow ι ≤ T → T ≤ A.pow ι →
    N.rel (read ι S) (read ι T) = M.rel S T
  read_pow_is_top : ∀ (ι : Type) [Fintype ι], read ι (A.pow ι) = ⊤
  read_pow_eq_bot : ∀ (ι : Type) [Fintype ι], read ι (B.pow ι) = ⊥
  h_pow_squeeze : ∀ (ι : Type) [Fintype ι] (S T : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι), B.pow ι ≤ S → S ≤ A.pow ι → B.pow ι ≤ T → T ≤ A.pow ι →
    read ι (S ⊔ T) = read ι S ⊔ read ι T
  read_preserves_meet : ∀ (ι : Type) [Fintype ι] (S T : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι), B.pow ι ≤ S → S ≤ A.pow ι → B.pow ι ≤ T → T ≤ A.pow ι →
    read ι (S ⊓ T) = read ι S ⊓ read ι T
  pow_le_bound : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (S : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι), B.pow ι ≤ S →
    S ≤ A.pow ι → read κ (S.map t ⊔ B.pow κ) = (read ι S).map t
  bound_condition : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (T : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub κ), B.pow κ ≤ T →
    T ≤ A.pow κ → read ι (A.pow ι ⊓ T.reindex_T t) = (read κ T).reindex_T t

open submodule_lattice_relation in
theorem exists_sup_shift (A B : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit) (h : B ≤ A) (hfin : M.rel A B ≠ ∞) : Nonempty (algebraic_cocycle_data M A B) :=
  ⟨{ N := M.c_smul_formula A B h hfin
     read ι _ := mv_to_adjoin h hfin ι
     surj _ _ S := ⟨gen_set_at_j S, closure_ge_b_pow S, closure_le_a_pow S, submodule_section_retraction_left_inverse S⟩
     read_preserves_rel _ _ S T hS hS' hT hT' := by rw [sub_to_ambient_preserves_rel, ambient_sub_to_interval_roundtrip hS hS', ambient_sub_to_interval_roundtrip hT hT']
     read_pow_is_top _ _ := submodule_section_retraction_right_inverse closure_top_eq_a_pow
     read_pow_eq_bot _ _ := submodule_section_retraction_right_inverse bot_sub_eq_pow_succ
     h_pow_squeeze _ _ S T hS hS' hT hT' := submodule_section_retraction_right_inverse (by rw [lift_sub_sup, ambient_sub_to_interval_roundtrip hS hS', ambient_sub_to_interval_roundtrip hT hT'])
     read_preserves_meet _ _ S T hS hS' hT hT' := submodule_section_retraction_right_inverse (by rw [lift_sub_inf, ambient_sub_to_interval_roundtrip hS hS', ambient_sub_to_interval_roundtrip hT hT'])
     pow_le_bound t S hS hS' := submodule_section_retraction_right_inverse (by rw [closure_map_matrix, ambient_sub_to_interval_roundtrip hS hS'])
     bound_condition t T hT hT' := submodule_section_retraction_right_inverse (by rw [closure_comap_matrix, ambient_sub_to_interval_roundtrip hT hT', inf_comm]) }⟩
end len

namespace relation_data_indexed_norm_entropy_fiber
variable {C R : Type} [Preorder C] [Preorder R] {r r' : norm_structure_indexed_norm_entropy_fiber C R} (ρ : relation_data_indexed_norm_entropy_fiber r)
  {ι κ μ ν infinite_place_coefficient_data : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] [Fintype infinite_place_coefficient_data]

theorem rel_high_low_eq (a : ι → C) (b : κ → R) : ρ.M.rel (ρ.high a) (ρ.low b) = ENNReal.ofReal (r.ones_matrix b a) :=
  (submodule_lattice_relation.rel_high_low_eq ρ a b).trans ENNReal.ofReal_coe_nnreal.symm
theorem rel_U_K_eq (a : C) (b : R) : ρ.M.rel (ρ.U a) (ρ.K b) = ENNReal.ofReal (r.one_2 b a) :=
  (submodule_lattice_relation.rel_U_K_eq ρ a b).trans ENNReal.ofReal_coe_nnreal.symm
theorem relation_structure.rel_scaled_via_approx {ρ : relation_data_indexed_norm_entropy_fiber r} {ρ' : relation_data_indexed_norm_entropy_fiber r'} {b₀ : infinite_place_coefficient_data → R} {c : ℝ≥0}
    (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ),
      r'.N b a m = c * r.N b a m) {A B : ρ.Sub ι} {A' B' : ρ'.Sub ι}
    (hA : relation_structure ρ ρ' b₀ ι A A') (hB : relation_structure ρ ρ' b₀ ι B B') : ρ'.M.rel A' B' = c * ρ.M.rel A B :=
  submodule_lattice_relation.rel_scales_by_constant_submodule_lattice_relation hN hA hB
end relation_data_indexed_norm_entropy_fiber

namespace relation_data_indexed_norm_entropy_fiber
variable {C R : Type} {r r' : finite_gen_and_algebraic_trivial C R} (ρ : relation_data_indexed_norm_entropy_fiber r) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem U_monotone_in_u {u u₀ : C} (h : r.rmk_monotone_in_element u u₀) (c : ℝ) (b : κ → Tag R) :
    ρ.U ⟨u, c⟩ ≤ ρ.U ⟨u₀, c⟩ ⊔ ρ.low b := submodule_lattice_relation.U_monotone_in_u ρ h c b
theorem K_monotone_in_t {τ t₀ : R} (h : r.monotone_in_tau τ t₀) (c : ℝ) (a : ι → Tag C) :
    ρ.K ⟨t₀, c⟩ ⊓ ρ.high a ≤ ρ.K ⟨τ, c⟩ := submodule_lattice_relation.K_monotone_in_t ρ h c a
theorem is_glb_fiber_count_bounds (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) :
    IsGLB {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} (ρ.step_indicator_diff_orthogonal_pair_lattice_steps k₀ γ c b) := submodule_lattice_relation.is_glb_fiber_count_bounds ρ k₀ γ c b
theorem finite_approximation_fiber_count_bounds (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ Y : Finset ℝ, (∀ y ∈ Y, 0 ≤ y) ∧
    ρ.M.rel (Y.inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.step_indicator_diff_orthogonal_pair_lattice_steps k₀ γ c b) ≤ ε := submodule_lattice_relation.finite_approximation_fiber_count_bounds ρ k₀ γ c b hε
theorem monotone_fiber_count_bounds (k₀ : Tag R) (γ : ℝ → C) {c c' b b' : ℝ} (hc : c ≤ c') (hb : b' ≤ b) :
    ρ.step_indicator_diff_orthogonal_pair_lattice_steps k₀ γ c b ≤ ρ.step_indicator_diff_orthogonal_pair_lattice_steps k₀ γ c' b' := submodule_lattice_relation.monotone_fiber_count_bounds ρ k₀ γ hc hb
theorem glb_limit_from_below (h : r.good_shift_structure) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) :
    IsGLB {A | ∃ b' < b, A = ρ.step_indicator_diff_orthogonal_pair_lattice_steps k₀ γ c b'} (ρ.step_indicator_diff_orthogonal_pair_lattice_steps k₀ γ c b) := submodule_lattice_relation.glb_limit_from_below ρ k₀ γ c b h
theorem rel_eq_2 (ρ' : relation_data_indexed_norm_entropy_fiber r') (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) :
    relation_structure ρ ρ' (fun _ : Unit => k₀) Unit (ρ.step_indicator_diff_orthogonal_pair_lattice_steps k₀ γ c b) (ρ'.step_indicator_diff_orthogonal_pair_lattice_steps k₀ γ c b) := submodule_lattice_relation.rel_eq_2 ρ k₀ γ c b ρ'
end relation_data_indexed_norm_entropy_fiber
end entropy_decomposition_determinant.indexed_norm_entropy_fiber
