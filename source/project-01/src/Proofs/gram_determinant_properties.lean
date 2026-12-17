import Proofs.derivation_quadratic_form
import Proofs.gram_determinant_bound_2

open scoped ComplexOrder

namespace derivation_frame_existence

theorem gram_determinant_properties_holds : gram_determinant_properties := fun _ _ _ _ x => ⟨(Complex.nonneg_iff.1 (Matrix.posSemidef_gram ℂ x).det_nonneg).1,
  fun h => (Complex.pos_iff.1 (Matrix.posDef_gram_iff_linearIndependent.2 h).det_pos).1,
  fun g => (congrArg Complex.re (inductive_hypothesis.subst_scalar_commute x g)).trans (Complex.re_ofReal_mul _ _), fun _ h => (Complex.re_le_norm _).trans (inductive_hypothesis.bound x h)⟩

end derivation_frame_existence
