module

public import Proofs.indexed_norm_entropy_tag
import Proofs.matrix_norm_bounds
import Proofs.submodule_lattice_comap
import Proofs.submodule_closure_continuity
import Proofs.tagged_family_bounds

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber

namespace matrix_norm_structure_indexed_norm_entropy_fiber
variable {C R : Type} [Preorder C] [Preorder R] (r : matrix_norm_structure_indexed_norm_entropy_fiber C R)
  {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']

theorem equiv_reindex (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ) (e : ι' ≃ ι) (f : κ' ≃ κ) :
    r.N (b ∘ f) (a ∘ e) (m.submatrix f e) = r.N b a m :=
  submodule_lattice_relation.equiv_reindex r b a m e f
theorem norm_total_sum_bound (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ) :
    (r.N b a m : ℝ) ≤ ∑ k, ∑ i, r.stab_one (b k) (a i) :=
  submodule_lattice_relation.norm_total_sum_bound r b a m
theorem ultrafilter_limit_of_bounded_family {S : Type} (𝒰 : Ultrafilter S) (r : S → matrix_norm_structure_indexed_norm_entropy_fiber C R)
    (h : ∀ b a, ∃ B : ℝ, ∀ᶠ σ in (𝒰 : Filter S), (r σ).stab_one b a ≤ B) :
    ∃ r' : matrix_norm_structure_indexed_norm_entropy_fiber C R, ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C)
      (m : Matrix κ ι ℚ), Tendsto (fun σ => (r σ).N b a m) 𝒰 (𝓝 (r'.N b a m)) :=
  submodule_lattice_relation.ultrafilter_limit_of_bounded_family 𝒰 r h
end matrix_norm_structure_indexed_norm_entropy_fiber

theorem matrix_norm_structure_indexed_norm_entropy_fiber.rmk_exp_scaling.rmk_dual {C R : Type} {r : tagged_rmk C R} (h : r.rmk_exp_scaling) : r.rmk_dual.rmk_exp_scaling := by
  have n {D E : Type} (c : ℝ) (f : D → Tag E) :
      Tag.tag_negate ∘ (Tag.up c ∘ f) = Tag.up (-c) ∘ (Tag.tag_negate ∘ f) :=
    funext fun i => Tag.ext rfl (show -((f i).h + c) = -(f i).h + -c by ring)
  constructor <;> intros <;> simp only [matrix_norm_structure_indexed_norm_entropy_fiber.rmk_dual_spec, n]
  · rw [h.row, neg_neg]
  · rw [h.col]

section len
variable (M : strict_complete_distance.{0} ℚ) {ι : Type} [Fintype ι]

structure bounded_lattice_hom_structure (A B : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit) where
  N : finite_strict_complete_distance.{0} ℚ
  read : ∀ (ι : Type) [Fintype ι], M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι →o N.Sub ι
  surj : ∀ (ι : Type) [Fintype ι] (S : N.Sub ι), ∃ S', B.pow ι ≤ S' ∧ S' ≤ A.pow ι ∧ read ι S' = S
  read_rel_eq_M_rel : ∀ (ι : Type) [Fintype ι] (S T : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι), B.pow ι ≤ S → S ≤ A.pow ι →
    B.pow ι ≤ T → T ≤ A.pow ι → N.rel (read ι S) (read ι T) = M.rel S T
  read_pow_is_top : ∀ (ι : Type) [Fintype ι], read ι (A.pow ι) = ⊤
  read_pow_eq_bot : ∀ (ι : Type) [Fintype ι], read ι (B.pow ι) = ⊥
  h_pow_squeeze : ∀ (ι : Type) [Fintype ι] (S T : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι), B.pow ι ≤ S → S ≤ A.pow ι →
    B.pow ι ≤ T → T ≤ A.pow ι → read ι (S ⊔ T) = read ι S ⊔ read ι T
  read_inf_distributes : ∀ (ι : Type) [Fintype ι] (S T : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι), B.pow ι ≤ S → S ≤ A.pow ι →
    B.pow ι ≤ T → T ≤ A.pow ι → read ι (S ⊓ T) = read ι S ⊓ read ι T
  pow_le_bound_2 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (S : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι),
    B.pow ι ≤ S → S ≤ A.pow ι → read κ (S.map t ⊔ B.pow κ) = (read ι S).map t
  bound_condition : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (T : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ),
    B.pow κ ≤ T → T ≤ A.pow κ → read ι (A.pow ι ⊓ T.preimage_2 t) = (read κ T).preimage_2 t

open submodule_lattice_relation in
theorem exists_b_join (A B : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit) (h : B ≤ A) (hfin : M.rel A B ≠ ∞) :
    Nonempty (bounded_lattice_hom_structure M A B) :=
  ⟨{ N := M.quotient_submodule A B h hfin, read := for_large_Z_power h hfin
     surj := fun _ _ S => ⟨gen_set_at_j S, b_pow_le S, val_le_pow_upper S, roundtrip_sub_to_interval S⟩
     read_rel_eq_M_rel := fun _ _ S T h₁ h₂ h₃ h₄ => by rw [interval_sub_rel_preserved, roundtrip_interval_to_sub h₁ h₂, roundtrip_interval_to_sub h₃ h₄]
     read_pow_is_top := fun _ _ => interval_sub_inverse_unique maps_top
     read_pow_eq_bot := fun _ _ => interval_sub_inverse_unique maps_bot
     h_pow_squeeze := fun _ _ S T h₁ h₂ h₃ h₄ => interval_sub_inverse_unique <| by
       rw [lift_sub_sup, roundtrip_interval_to_sub h₁ h₂, roundtrip_interval_to_sub h₃ h₄]
     read_inf_distributes := fun _ _ S T h₁ h₂ h₃ h₄ => interval_sub_inverse_unique <| by
       rw [lift_sub_inf, roundtrip_interval_to_sub h₁ h₂, roundtrip_interval_to_sub h₃ h₄]
     pow_le_bound_2 := fun t S h₁ h₂ => interval_sub_inverse_unique <| by rw [map_matrix_interval_module_maps, roundtrip_interval_to_sub h₁ h₂]
     bound_condition := fun t T h₁ h₂ => interval_sub_inverse_unique <| by rw [closure_comap_matrix_inf_upper_bound, roundtrip_interval_to_sub h₁ h₂, inf_comm] }⟩
end len

namespace relation_data_indexed_norm_entropy_fiber
variable {C R : Type} [Preorder C] [Preorder R] {r r' : matrix_norm_structure_indexed_norm_entropy_fiber C R} (ρ : relation_data_indexed_norm_entropy_fiber r)
  {ι κ μ ν infinite_place_coefficient_data : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] [Fintype infinite_place_coefficient_data]

theorem rel_high_low_eq_n (a : ι → C) (b : κ → R) :
    ρ.M.rel (ρ.high a) (ρ.low b) = ENNReal.ofReal (r.ones_matrix b a) := by
  rw [submodule_lattice_relation.rel_high_low_eq_n, matrix_norm_structure_indexed_norm_entropy_fiber.ones_matrix, ENNReal.ofReal_coe_nnreal]
theorem rel_U_K_eq_n (a : C) (b : R) : ρ.M.rel (ρ.U a) (ρ.K b) = ENNReal.ofReal (r.stab_one b a) := by
  rw [submodule_lattice_relation.rel_U_K_eq_n, matrix_norm_structure_indexed_norm_entropy_fiber.stab_one, ENNReal.ofReal_coe_nnreal]
theorem submodule_correspondence.rel_scaled_via_approx {ρ : relation_data_indexed_norm_entropy_fiber r} {ρ' : relation_data_indexed_norm_entropy_fiber r'} {b₀ : infinite_place_coefficient_data → R} {c : ℝ≥0}
    (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ),
      r'.N b a m = c * r.N b a m) {A B : ρ.Sub ι} {A' B' : ρ'.Sub ι}
    (hA : submodule_correspondence ρ ρ' b₀ ι A A') (hB : submodule_correspondence ρ ρ' b₀ ι B B') : ρ'.M.rel A' B' = c * ρ.M.rel A B :=
  submodule_lattice_relation.relation_scaling hN hA hB
end relation_data_indexed_norm_entropy_fiber

namespace relation_data_indexed_norm_entropy_fiber
variable {C R : Type} {r r' : tagged_rmk C R} (ρ : relation_data_indexed_norm_entropy_fiber r) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem U_bound_via_relation {u u₀ : C} (h : r.column_monotone_in_tag u u₀) (c : ℝ) (b : κ → Tag R) :
    ρ.U ⟨u, c⟩ ≤ ρ.U ⟨u₀, c⟩ ⊔ ρ.low b :=
  submodule_lattice_relation.U_bound_via_relation ρ h c b
theorem K_bound_via_relation {τ t₀ : R} (h : r.row_monotone_in_tag τ t₀) (c : ℝ) (a : ι → Tag C) :
    ρ.K ⟨t₀, c⟩ ⊓ ρ.high a ≤ ρ.K ⟨τ, c⟩ :=
  submodule_lattice_relation.K_bound_via_relation ρ h c a
theorem glb_characterization_of (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) :
    IsGLB {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} (ρ.step_indicator_diff_orthogonal_pair_lattice_steps k₀ γ c b) :=
  submodule_lattice_relation.glb_characterization_of ρ k₀ γ c b
theorem approximation_of_by_finite_inf (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ Y : Finset ℝ, (∀ y ∈ Y, 0 ≤ y) ∧
      ρ.M.rel (Y.inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.step_indicator_diff_orthogonal_pair_lattice_steps k₀ γ c b) ≤ ε :=
  submodule_lattice_relation.approximation_of_by_finite_inf ρ k₀ γ c b hε
theorem monotonicity_of_fiber_count_bounds (k₀ : Tag R) (γ : ℝ → C) {c c' b b' : ℝ} (hc : c ≤ c') (hb : b' ≤ b) :
    ρ.step_indicator_diff_orthogonal_pair_lattice_steps k₀ γ c b ≤ ρ.step_indicator_diff_orthogonal_pair_lattice_steps k₀ γ c' b' :=
  submodule_lattice_relation.monotonicity_of_fiber_count_bounds ρ k₀ γ hc hb
theorem glb_of_strictly_smaller_b (h : r.rmk_exp_scaling) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) :
    IsGLB {A | ∃ b' < b, A = ρ.step_indicator_diff_orthogonal_pair_lattice_steps k₀ γ c b'} (ρ.step_indicator_diff_orthogonal_pair_lattice_steps k₀ γ c b) :=
  submodule_lattice_relation.glb_of_strictly_smaller_b ρ k₀ γ c b h
theorem compatibility_of_under_morphism (ρ' : relation_data_indexed_norm_entropy_fiber r') (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) :
    submodule_correspondence ρ ρ' (fun _ : Unit => k₀) Unit (ρ.step_indicator_diff_orthogonal_pair_lattice_steps k₀ γ c b) (ρ'.step_indicator_diff_orthogonal_pair_lattice_steps k₀ γ c b) :=
  submodule_lattice_relation.compatibility_of_under_morphism ρ k₀ γ c b ρ'
end relation_data_indexed_norm_entropy_fiber
end entropy_decomposition_determinant.indexed_norm_entropy_fiber
