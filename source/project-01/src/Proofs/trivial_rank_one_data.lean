module
public import Proofs.add_monoid_algebra_resultant

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.hahn_series_homogeneous

open MvPolynomial

variable (B : Type*) [CommRing B]

def trivial_rank_one_data : graded_complex (Fin 1) B where
  rank j := if j ≤ 1 then 1 else 0
  twist j _ := j
  diff j := Matrix.of fun _ _ => if j = 0 then X 0 else 0
  homogeneous j k l h := by
    by_cases hj : j = 0
    · subst hj
      exact ⟨1, by simp, by simpa using isHomogeneous_X B (0 : Fin 1)⟩
    · exact absurd (by simp [hj]) h
  diff_mul_diff j := Matrix.ext fun k l => by
    simp only [Matrix.mul_apply, Matrix.of_apply]
    simp

theorem trivial_rank_one_diff_nonzero [Nontrivial B] :
    (trivial_rank_one_data B).diff 0 ≠ 0 := by
  intro h
  have := congrFun (congrFun h ⟨0, by simp [trivial_rank_one_data]⟩)
    ⟨0, by simp [trivial_rank_one_data]⟩
  simp [trivial_rank_one_data, X_ne_zero] at this

def single_neg_one_at_zero_def : Finset (Fin 1) → Unit → add_monoid_algebra_int_indexed (Fin 1) B :=
  fun J _ => if J = {0} then AddMonoidAlgebra.single (fun _ => -1) 1 else 0

theorem single_neg_one_satisfies_properties [Nontrivial B] :
    uniform_card_and_degree 1 (single_neg_one_at_zero_def B) ∧ single_neg_one_at_zero_def B {0} () ≠ 0 := by
  refine ⟨⟨fun J left_kernel_of_one_minus_eps => ?_, fun J l a ha i hi => ?_⟩, by simp [single_neg_one_at_zero_def]⟩
  · by_contra hc
    exact left_kernel_of_one_minus_eps (funext fun _ => by simp [single_neg_one_at_zero_def, show J ≠ {0} from
      fun h => hc (by simp [h])])
  · have left_kernel_of_one_minus_eps : J = {0} := by
      by_contra left_kernel_of_one_minus_eps
      simp [single_neg_one_at_zero_def, left_kernel_of_one_minus_eps] at ha
    exact absurd (by fin_cases i; simp [left_kernel_of_one_minus_eps]) hi

end bounded_height_framework_2.gaussian_theta_transformations.hahn_series_homogeneous
