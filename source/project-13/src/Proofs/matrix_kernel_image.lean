module

public import Proofs.submodule_lattice_ops

@[expose] public section

open Matrix
noncomputable section
namespace entropy_decomposition_determinant
universe u
variable {K : Type} [Field K] {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem matrix_exists_inner_inverse_entropy_decomposition_determinant_2 (t : Matrix μ κ K) : ∃ b : Matrix κ μ K, t * b * t = t := by
  classical
  obtain ⟨g, hg⟩ := t.mulVecLin.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  obtain ⟨g', hg'⟩ := g.exists_extend
  refine ⟨LinearMap.toMatrix' g', Matrix.toLin'.injective (LinearMap.ext fun x => ?_)⟩
  have h₁ := congrArg Subtype.val (LinearMap.congr_fun hg (t.mulVecLin.rangeRestrict x))
  have h₂ := LinearMap.congr_fun hg' (t.mulVecLin.rangeRestrict x)
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
  exact (congrArg t.mulVecLin h₂).trans h₁

theorem exists_of_x [DecidableEq κ] {s : Matrix κ ι K} {t : Matrix μ κ K}
    (h : ∀ x, t *ᵥ x = 0 → ∃ y, s *ᵥ y = x) : ∃ (a : Matrix ι κ K) (b : Matrix κ μ K), s * a + b * t = 1 := by
  obtain ⟨b, hb⟩ := matrix_exists_inner_inverse_entropy_decomposition_determinant_2 t
  have h₀ : t * (1 - b * t) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hb, sub_self]
  choose a ha using fun j => h (fun i => (1 - b * t : Matrix κ κ K) i j) (funext fun m => congrFun₂ h₀ m j)
  refine ⟨Matrix.of fun i j => a j i, b, eq_sub_iff_add_eq.1 ?_⟩
  ext i j
  exact congrFun (ha j) i

namespace matroid_structure_entropy_decomposition_determinant_2.Sub
variable {M : matroid_structure_entropy_decomposition_determinant_2.{u} K}

theorem kernel_eq_image_of_complement {s : Matrix κ ι K} {t : Matrix μ κ K} (h₀ : t * s = 0)
    (h : ∀ x, t *ᵥ x = 0 → ∃ y, s *ᵥ y = x) : reindex_T t (⊥ : M.Sub μ) = map s ⊤ := by
  classical
  obtain ⟨a, b, hab⟩ := exists_of_x h
  refine le_antisymm (fun x hx => ?_) ?_
  · have hx' : base_tag_true M.W t x = 0 := hx
    have := mulVec_one_x (R := K) x
    rw [← hab, mulVec_add_2, mulVec_mul_assoc, mulVec_mul_assoc, hx', map_zero, add_zero] at this
    exact ⟨_, trivial, this⟩
  · rintro _ ⟨y, -, rfl⟩
    change base_tag_true M.W t (base_tag_true M.W s y) = 0
    rw [matrix_apply_mul, h₀, mulVec_zero_2]

theorem injective_matrix_trivial_kernel {t : Matrix μ κ K} (h : ∀ x, t *ᵥ x = 0 → x = 0) : reindex_T t (⊥ : M.Sub μ) = ⊥ := by
  rw [kernel_eq_image_of_complement (s := (0 : Matrix κ Unit K)) (Matrix.mul_zero t) fun x hx => ⟨0, by simp [h x hx]⟩,
    sub_map_zero]

theorem surjective_matrix_full_image {s : Matrix κ ι K} (h : Function.Surjective s.mulVec) : map s (⊤ : M.Sub ι) = ⊤ := by
  rw [← kernel_eq_image_of_complement (t := (0 : Matrix Unit κ K)) (Matrix.zero_mul s) fun x _ => h x, sub_comap_zero]

end matroid_structure_entropy_decomposition_determinant_2.Sub
end entropy_decomposition_determinant
