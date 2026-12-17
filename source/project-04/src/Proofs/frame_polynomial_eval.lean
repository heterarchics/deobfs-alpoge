import Proofs.scheme_ideal_approximation

noncomputable section

open MvPolynomial

namespace bounded_height_framework.main_multivariable_approximation.frame_polynomial_evaluation

open bounded_height_framework.main_multivariable_approximation

inductive extended_variable_index (n M : ℕ) : Type
  | frame (a : Fin (n + 1)) (i : Fin (M + 1))
  | coord (j : Fin n)
  | zeta
  | term_ankmde
  | holds_for_tag_elim
  deriving DecidableEq, Fintype

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n M : ℕ}

def eval_extended_variable (x : Fin (M + 1) → K) (ξ : Fin n → K) (D : Fin n → Derivation k K K) (ζ v : K) :
    extended_variable_index n M → K
  | .frame a i => derivation_extension_main_multivariable_approximation x D a i
  | .coord j => ξ j
  | .zeta => ζ
  | .term_ankmde => ζ⁻¹
  | .holds_for_tag_elim => v⁻¹

variable (k) in
def frame_polynomial_frame_polynomial_evaluation (α : Fin (n + 1) → Fin (M + 1)) : MvPolynomial (extended_variable_index n M) k :=
  reindexed_matrix_det (fun a i => X (extended_variable_index.frame a i)) α

def coefficient_frame_polynomial (c : Fin (M + 1) → (Fin (n + 1) → Fin (M + 1)) → k) : MvPolynomial (extended_variable_index n M) k :=
  swap_properties (fun i α => C (c i α)) (fun i => X (extended_variable_index.frame 0 i)) fun a i => X (extended_variable_index.frame a i)

variable (k) in
def frame_polynomials : Fin (n + 1) → MvPolynomial (extended_variable_index n M) k :=
  Fin.cons 1 fun j => X (extended_variable_index.coord j)

variable {A : Type} [CommRing A] [Algebra k A]

theorem aeval_evaluation_frame_polynomial_evaluation_2 (w : extended_variable_index n M → A) (α : Fin (n + 1) → Fin (M + 1)) :
    aeval w (frame_polynomial_frame_polynomial_evaluation k α) = reindexed_matrix_det (fun a i => w (extended_variable_index.frame a i)) α := by
  simp only [frame_polynomial_frame_polynomial_evaluation, reindexed_matrix_det, AlgHom.map_det]
  congr 1
  ext a b
  simp [AlgHom.mapMatrix_apply]

theorem aeval_evaluation_frame_polynomial_evaluation_3 (w : extended_variable_index n M → A) (c : Fin (M + 1) → (Fin (n + 1) → Fin (M + 1)) → k) :
    aeval w (coefficient_frame_polynomial c) =
      swap_properties (fun i α => algebraMap k A (c i α)) (fun i => w (extended_variable_index.frame 0 i)) fun a i => w
          (extended_variable_index.frame a i) := by
  simp only [coefficient_frame_polynomial, swap_properties, map_sum, map_mul, aeval_C, aeval_X]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ => ?_
  rw [show reindexed_matrix_det (fun a i => (X (extended_variable_index.frame a i) : MvPolynomial (extended_variable_index n M) k)) α = frame_polynomial_frame_polynomial_evaluation k
      α from rfl,
    aeval_evaluation_frame_polynomial_evaluation_2]

theorem aeval_cons_coord_identity (w : extended_variable_index n M → A) (i : Fin (n + 1)) :
    aeval w (frame_polynomials k i) = (Fin.cons 1 fun j => w (extended_variable_index.coord j) : Fin (n + 1) → A) i := by
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [frame_polynomials]

end bounded_height_framework.main_multivariable_approximation.frame_polynomial_evaluation
