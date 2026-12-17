module

public import Proofs.submodule_lattice_operations_2

@[expose] public section

open Matrix
noncomputable section
namespace entropy_decomposition_determinant
universe u
variable {K : Type} [Field K] {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

private lemma matrix_eq_of_mulVec_eq_entropy_decomposition_determinant {m n : Type} [Fintype n] {A B : Matrix m n K}
    (h : ∀ x, A *ᵥ x = B *ᵥ x) : A = B := by
  classical
  exact Matrix.ext_of_mulVec_single fun i => h _

theorem matrix_exists_inner_inverse_entropy_decomposition_determinant_3 (t : Matrix μ κ K) : ∃ b : Matrix κ μ K, t * b * t = t := by
  classical
  set f := Matrix.mulVecLin t
  obtain ⟨g₁, hg₁⟩ :=
    f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨g₂, hg₂⟩ :=
    f.range.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  refine ⟨LinearMap.toMatrix' (g₁ ∘ₗ g₂), matrix_eq_of_mulVec_eq_entropy_decomposition_determinant fun x => ?_⟩
  have e : g₂ (f x) = f.rangeRestrict x := LinearMap.congr_fun hg₂ (f.rangeRestrict x)
  simp [← Matrix.mulVec_mulVec]
  exact e ▸ congrArg Subtype.val (LinearMap.congr_fun hg₁ _)

theorem splitting_lemma_surjective_hom [DecidableEq κ] {s : Matrix κ ι K} {t : Matrix μ κ K}
    (h : ∀ x, t *ᵥ x = 0 → ∃ y, s *ᵥ y = x) :
    ∃ (a : Matrix ι κ K) (b : Matrix κ μ K), s * a + b * t = 1 := by
  obtain ⟨a, ha⟩ := matrix_exists_inner_inverse_entropy_decomposition_determinant_3 s
  obtain ⟨b, hb⟩ := matrix_exists_inner_inverse_entropy_decomposition_determinant_3 t
  refine ⟨a * (1 - b * t), b, eq_sub_iff_add_eq.mp (matrix_eq_of_mulVec_eq_entropy_decomposition_determinant fun x => ?_)⟩
  obtain ⟨y, hy⟩ := h ((1 - b * t) *ᵥ x) (by
    simp [Matrix.mulVec_mulVec, Matrix.mul_sub, ← Matrix.mul_assoc, hb])
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hy]
  simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ha]

namespace matroid_structure_entropy_decomposition_determinant_4.Sub
variable {M : matroid_structure_entropy_decomposition_determinant_4.{u} K}

theorem sub_module_image_of_kernel_splitting {s : Matrix κ ι K} {t : Matrix μ κ K} (h₀ : t * s = 0)
    (h : ∀ x, t *ᵥ x = 0 → ∃ y, s *ᵥ y = x) : preimage_2 t (⊥ : M.Sub μ) = map s ⊤ := by
  classical
  obtain ⟨a, b, hab⟩ := splitting_lemma_surjective_hom h
  ext x
  simp
  refine ⟨fun hx => ⟨multiplicative_action_instance M.W a x, ?_⟩, by rintro ⟨y, rfl⟩; rw [witt_matrix_action_mul, h₀, graded_map_preserves_zero]⟩
  rw [witt_matrix_action_mul, eq_sub_of_add_eq hab, matrix_vec_mul_sub, gl_rep_one, action_composition_group_action_height_bounds_2, hx, map_zero, sub_zero]

theorem sub_module_kernel_trivial_of_injective {t : Matrix μ κ K} (h : ∀ x, t *ᵥ x = 0 → x = 0) :
    preimage_2 t (⊥ : M.Sub μ) = ⊥ := by
  rw [sub_module_image_of_kernel_splitting (s := (0 : Matrix κ κ K)) (Matrix.mul_zero t)
    fun x hx => ⟨0, by rw [h x hx, Matrix.zero_mulVec]⟩, sub_map_zero_eq_bot]

theorem sub_module_image_top_of_surjective {s : Matrix κ ι K} (h : Function.Surjective s.mulVec) :
    map s (⊤ : M.Sub ι) = ⊤ := by
  rw [← sub_module_image_of_kernel_splitting (t := (0 : Matrix κ κ K)) (Matrix.zero_mul s) fun x _ => h x,
    sub_comap_zero_eq_top]

end matroid_structure_entropy_decomposition_determinant_4.Sub
end entropy_decomposition_determinant
