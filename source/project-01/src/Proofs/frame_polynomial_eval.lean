import Proofs.scheme_ideal_approximation

noncomputable section

open MvPolynomial

namespace bounded_height_framework_2.main_multivariable_approximation.frame_polynomial_evaluation

open bounded_height_framework_2.main_multivariable_approximation

inductive extended_variable_index (n M : ℕ) : Type
  | frame (a : Fin (n + 1)) (i : Fin (M + 1))
  | coord (j : Fin n)
  | zeta
  | term_yigxeu
  | holds_for_tag_elim
  deriving DecidableEq, Fintype

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n M : ℕ}

def eval_extended_variable (x : Fin (M + 1) → K) (ξ : Fin n → K) (D : Fin n → Derivation k K K) (ζ v : K) :
    extended_variable_index n M → K
  | .frame a i => derivation_extension_main_multivariable_approximation x D a i
  | .coord j => ξ j
  | .zeta => ζ
  | .term_yigxeu => ζ⁻¹
  | .holds_for_tag_elim => v⁻¹

variable (k) in
def determinant_matrix_poly (α : Fin (n + 1) → Fin (M + 1)) : MvPolynomial (extended_variable_index n M) k :=
  det_update_col_def (fun a i => X (extended_variable_index.frame a i)) α

def linear_entry_poly (c : Fin (M + 1) → (Fin (n + 1) → Fin (M + 1)) → k) : MvPolynomial (extended_variable_index n M) k :=
  swap_properties (fun i α => C (c i α)) (fun i => X (extended_variable_index.frame 0 i)) fun a i => X (extended_variable_index.frame a i)

variable (k) in
def frame_polynomials : Fin (n + 1) → MvPolynomial (extended_variable_index n M) k :=
  Fin.cons 1 fun j => X (extended_variable_index.coord j)

variable {A : Type} [CommRing A] [Algebra k A]

theorem aeval_determinant_eq (w : extended_variable_index n M → A) (α : Fin (n + 1) → Fin (M + 1)) :
    aeval w (determinant_matrix_poly k α) = det_update_col_def (fun a i => w (extended_variable_index.frame a i)) α := by
  simp only [determinant_matrix_poly, det_update_col_def, AlgHom.map_det]
  congr 1
  ext a b
  simp [AlgHom.mapMatrix_apply]

theorem cone_relation_eval_eq (w : extended_variable_index n M → A) (c : Fin (M + 1) → (Fin (n + 1) → Fin (M + 1)) → k) :
    aeval w (linear_entry_poly c) =
      swap_properties (fun i α => algebraMap k A (c i α)) (fun i => w (extended_variable_index.frame 0 i)) fun a i => w
          (extended_variable_index.frame a i) := by
  simp only [linear_entry_poly, swap_properties, map_sum, map_mul, aeval_C, aeval_X]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ => ?_
  rw [show det_update_col_def (fun a i => (X (extended_variable_index.frame a i) : MvPolynomial (extended_variable_index n M) k)) α = determinant_matrix_poly k
      α from rfl,
    aeval_determinant_eq]

theorem aeval_cons_coord_identity (w : extended_variable_index n M → A) (i : Fin (n + 1)) :
    aeval w (frame_polynomials k i) = (Fin.cons 1 fun j => w (extended_variable_index.coord j) : Fin (n + 1) → A) i := by
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [frame_polynomials]

end bounded_height_framework_2.main_multivariable_approximation.frame_polynomial_evaluation
