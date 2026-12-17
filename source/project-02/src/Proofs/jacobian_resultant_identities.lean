import Proofs.derivation_presentation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data




namespace is_proved

open MvPolynomial

theorem chain_property {A B M ι : Type} [CommRing A] [CommRing B] [Algebra A B] [AddCommGroup M]
    [Module A M] [Module B M] [IsScalarTower A B M] [Fintype ι] [DecidableEq ι]
    (d : Derivation A B M) (x : ι → B) (p : MvPolynomial ι A) :
    d (aeval x p) = ∑ j, aeval x (pderiv j p) • d (x j) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_smul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, pderiv_X, smul_eq_mul, map_add,
      add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
    simp [Pi.single_apply]

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {n : ℕ}
  (P : Algebra.Presentation A B (Fin (n + 1)) (Fin n))

def evaluation_coefficient (q : MvPolynomial (Fin (n + 1)) A) : Matrix (Fin (n + 1)) (Fin (n + 1)) B :=
  (Matrix.of fun i j => pderiv j (Fin.cons (α := fun _ => _) q P.relation i)).map (aeval P.val)

theorem resultant_equals_jacobian_det (q : MvPolynomial (Fin (n + 1)) A) :
    aeval P.val (jacobian_determinant_field_extension_valuation P.relation q) = (evaluation_coefficient P q).det := by
  rw [jacobian_determinant_field_extension_valuation]
  exact RingHom.map_det (aeval (R := A) P.val).toRingHom _

theorem jacobian_row0_independent (p q : MvPolynomial (Fin (n + 1)) A) (v : Fin (n + 1) → B) :
    (evaluation_coefficient P p).updateRow 0 v = (evaluation_coefficient P q).updateRow 0 v := by
  ext i j
  refine Fin.cases ?_ (fun k => ?_) i <;> simp [Matrix.updateRow_apply, evaluation_coefficient]

theorem submatrix_adjugate_row (p q : MvPolynomial (Fin (n + 1)) A) (k : Fin (n + 1)) :
    (evaluation_coefficient P p).adjugate k 0 = (evaluation_coefficient P q).adjugate k 0 := by
  rw [Matrix.adjugate_apply, Matrix.adjugate_apply, jacobian_row0_independent]

variable {M : Type} [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]

theorem row (d : Derivation A B M) (p : MvPolynomial (Fin (n + 1)) A) (i : Fin (n + 1)) :
    ∑ k, evaluation_coefficient P p i k • d (P.val k) = if i = 0 then d (aeval P.val p) else 0 := by
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [evaluation_coefficient, Matrix.map_apply, Matrix.of_apply, Fin.cons_zero, ite_true]
    rw [chain_property]
  · simp only [evaluation_coefficient, Matrix.map_apply, Matrix.of_apply, Fin.cons_succ, Fin.succ_ne_zero,
      ite_false]
    rw [← chain_property, P.aeval_val_relation, map_zero]

theorem frame_K_nonzero (d : Derivation A B M) (p : MvPolynomial (Fin (n + 1)) A) (j : Fin (n + 1)) :
    (evaluation_coefficient P p).det • d (P.val j) = (evaluation_coefficient P p).adjugate j 0 • d (aeval P.val p) := by
  have h : ∀ k, ((evaluation_coefficient P p).adjugate * evaluation_coefficient P p) j k = ((evaluation_coefficient P p).det • (1 : Matrix _ _ B)) j k := by
    intro k
    rw [Matrix.adjugate_mul]
  calc (evaluation_coefficient P p).det • d (P.val j)
      = ∑ k, ((evaluation_coefficient P p).det • (1 : Matrix _ _ B)) j k • d (P.val k) := by
        simp [Matrix.one_apply]
    _ = ∑ k, ∑ i, ((evaluation_coefficient P p).adjugate j i * evaluation_coefficient P p i k) • d (P.val k) := by
        simp only [← h, Matrix.mul_apply, Finset.sum_smul]
    _ = ∑ i, (evaluation_coefficient P p).adjugate j i • ∑ k, evaluation_coefficient P p i k • d (P.val k) := by
        rw [Finset.sum_comm]
        simp [Finset.smul_sum, mul_smul]
    _ = _ := by simp [row]

end is_proved

theorem lift_preserves_bounded_linear_system_solvability : lift_preserves_prop_f_bounded_complexity_framework_2 := by
  intro _ A B _ _ _ δ ⟨n, P, hP⟩ M _ _ _ _ d u f
  classical
  obtain ⟨p, rfl⟩ := P.aeval_val_surjective u
  obtain ⟨q, rfl⟩ := P.aeval_val_surjective f
  rw [hP, hP, is_proved.resultant_equals_jacobian_det, is_proved.resultant_equals_jacobian_det, is_proved.chain_property d P.val q, Finset.smul_sum,
    Matrix.det_eq_sum_mul_adjugate_row (is_proved.evaluation_coefficient P q) 0, Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_comm, is_proved.frame_K_nonzero, is_proved.submatrix_adjugate_row P q p, ← mul_smul]
  simp [is_proved.evaluation_coefficient]

end bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data
