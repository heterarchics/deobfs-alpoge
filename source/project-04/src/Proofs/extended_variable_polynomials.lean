import Proofs.cone_existence_chain

noncomputable section

open MvPolynomial

namespace bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain.frame_polynomial_evaluation

inductive extended_variable_index (n M R : ℕ) : Type
  | frame (a : Fin (n + 1)) (i : Fin (M + 1))
  | coord (j : Fin n)
  | lift (j : Fin n) (r : Fin R)
  | zeta
  | term_ankmde
  | holds_for_tag_elim
  | eval_var_x
  deriving DecidableEq, Fintype

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n M R P : ℕ}

def eval_extended_variable (x : Fin (M + 1) → K) (ξ : Fin n → K) (D : Fin n → Derivation k K K)
    (c : Fin n → Fin R → K) (ζ v m : K) : extended_variable_index n M R → K
  | .frame a i => derivation_extension_main_multivariable_approximation x D a i
  | .coord j => ξ j
  | .lift j r => c j r
  | .zeta => ζ
  | .term_ankmde => ζ⁻¹
  | .holds_for_tag_elim => v⁻¹
  | .eval_var_x => m⁻¹

def lift_polynomial_system_bilinear_form_and_weight_bound (θ : Fin R → Fin P → MvPolynomial (Fin (M + 1)) k)
    (u : Fin P → MvPolynomial (Fin (M + 1)) k) :
    Fin (n + 1) → Fin P → MvPolynomial (extended_variable_index n M R) k :=
  Fin.cons (fun a => rename (extended_variable_index.frame 0) (u a)) fun j a =>
    ∑ r, X (extended_variable_index.lift j r) * rename (extended_variable_index.frame 0) (θ r a)

variable (k) in
def frame_polynomials : Fin (n + 1) → MvPolynomial (extended_variable_index n M R) k :=
  Fin.cons 1 fun j => X (extended_variable_index.coord j)

theorem ring_hom_commutes_with_determinant {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {r N : ℕ}
    (V : Fin r → Fin N → A) (α : Fin r → Fin N) :
    f (reindexed_matrix_det V α) = reindexed_matrix_det (fun a b => f (V a b)) α := by
  simp only [reindexed_matrix_det, RingHom.map_det]
  congr 1

theorem ring_hom_commutes_with_bilinear_form_and_weight_bound {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {r N Q : ℕ}
    (l : Fin N → (Fin r → Fin Q) → A) (y : Fin N → A) (V : Fin r → Fin Q → A) :
    f (swap_properties l y V) = swap_properties (fun i α => f (l i α)) (fun i => f (y i)) fun a b => f (V a b) := by
  simp only [swap_properties, map_sum, map_mul, ring_hom_commutes_with_determinant]

variable {A : Type} [CommRing A] [Algebra k A]

theorem aeval_commutes_with_determinant {ι : Type} (w : ι → A) {r N : ℕ} (V : Fin r → Fin N → MvPolynomial ι k)
    (α : Fin r → Fin N) : aeval w (reindexed_matrix_det V α) = reindexed_matrix_det (fun a b => aeval w (V a b)) α :=
  ring_hom_commutes_with_determinant (aeval w).toRingHom V α

theorem aeval_commutes_with_bilinear_form_and_weight_bound {ι : Type} (w : ι → A) {r N Q : ℕ}
    (l : Fin N → (Fin r → Fin Q) → MvPolynomial ι k)
    (y : Fin N → MvPolynomial ι k) (V : Fin r → Fin Q → MvPolynomial ι k) :
    aeval w (swap_properties l y V) =
      swap_properties (fun i α => aeval w (l i α)) (fun i => aeval w (y i)) fun a b => aeval w (V a b) :=
  ring_hom_commutes_with_bilinear_form_and_weight_bound (aeval w).toRingHom l y V

theorem aeval_lift_decomposition (w : extended_variable_index n M R → A) (θ : Fin R → Fin P → MvPolynomial (Fin (M + 1)) k)
    (u : Fin P → MvPolynomial (Fin (M + 1)) k) :
    (fun b a => aeval w (lift_polynomial_system_bilinear_form_and_weight_bound θ u b a)) =
      Fin.cons (fun a => aeval (fun i => w (.frame 0 i)) (u a)) fun j a =>
        ∑ r, w (.lift j r) * aeval (fun i => w (.frame 0 i)) (θ r a) := by
  funext b a
  cases b using Fin.cases with
  | zero => simp [lift_polynomial_system_bilinear_form_and_weight_bound, aeval_rename, Function.comp_def]
  | succ j => simp [lift_polynomial_system_bilinear_form_and_weight_bound, aeval_rename, Function.comp_def]

theorem aeval_cons_coord_identity (w : extended_variable_index n M R → A) (i : Fin (n + 1)) :
    aeval w (frame_polynomials k i) = (Fin.cons 1 fun j => w (extended_variable_index.coord j) : Fin (n + 1) → A) i := by
  cases i using Fin.cases with
  | zero => simp [frame_polynomials]
  | succ j => simp [frame_polynomials]

theorem eval_map_eq_aeval_algebraic_evaluation_inductive_step [Algebra k ℂ] {N : ℕ} (y : complex_vector_main_multivariable_approximation N) (G : MvPolynomial (Fin N) k) :
    eval y (map (algebraMap k ℂ) G) = aeval y G := by
  rw [eval_map, aeval_def]

end bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain.frame_polynomial_evaluation
