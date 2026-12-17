import Proofs.minkowski_lattice_reduction

noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski
open NumberField NumberField.mixedEmbedding Module
open scoped Classical

variable (F : Type) [Field F] [NumberField F]

abbrev lp2_product_mixed_space := WithLp 2 (euclidean.mixedSpace F × euclidean.mixedSpace F)

def shear_map (x : mixedSpace F) (ε : ℝ) : F × F →+ lp2_product_mixed_space F where
  toFun p := WithLp.toLp 2 ((euclidean.toMixed F).symm (ε • mixedEmbedding F p.1),
    (euclidean.toMixed F).symm (ε⁻¹ • (mixedEmbedding F p.2 + x * mixedEmbedding F p.1)))
  map_zero' := by simp
  map_add' p q := by
    rw [← WithLp.toLp_add]
    congr 1
    ext1
    · simp [smul_add]
    · simp only [Prod.fst_add, Prod.snd_add, map_add, mul_add, smul_add, Prod.snd_add]
      abel

def mixed_space_inner_product_algebraic_number_theory_minkowski_2 (u v : mixedSpace F) : ℝ :=
  ∑ w : {w : InfinitePlace F // w.IsReal}, u.1 w * v.1 w + ∑ w : {w : InfinitePlace F // w.IsComplex}, 2 * (u.2 w * v.2 w).re

end bounded_height_framework_2.algebraic_number_theory_minkowski
