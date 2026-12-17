import Proofs.transcendence_height_bounds_3
import Proofs.fast_growing_iterate_bounds
import Proofs.poly_coefficient_norms

noncomputable section

namespace bounded_height_framework.transcendence_height_bounds

open MvPolynomial NumberField V.algebraic_independence_bounding

section
variable {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

theorem poly_degree_monotone_algebraic_independence_bounding (h : g ≤ g') (hP : main_estimates_and_descent g P) : main_estimates_and_descent g' P := (bounded_poly_closure_properties_holds σ σ g g' P P).1 h hP

theorem poly_variable_degree_bound (i : σ) : main_estimates_and_descent 1 (X i : MvPolynomial σ ℤ) := (bounded_poly_closure_properties_holds σ Unit 1 1 0 0).2.2.1 i

theorem constant_one_genericity : main_estimates_and_descent g (1 : MvPolynomial σ ℤ) := by
  simpa using (bounded_poly_closure_properties_holds σ Unit g 0 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])

theorem height_mul_algebraic_independence_bounding (hP : main_estimates_and_descent g P) (hQ : main_estimates_and_descent g' Q) : main_estimates_and_descent (g + g') (P * Q) :=
  (bounded_poly_closure_properties_holds σ Unit g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem height_pow_algebraic_independence_bounding (hP : main_estimates_and_descent g P) (k : ℕ) : main_estimates_and_descent (k * g) (P ^ k) :=
  (bounded_poly_closure_properties_holds σ Unit g g P 0).2.2.2.2.2.2.2.1 hP k

theorem height_rename_algebraic_independence_bounding {τ : Type} (hP : main_estimates_and_descent g P) (f : σ → τ) : main_estimates_and_descent g (rename f P) :=
  (bounded_poly_closure_properties_holds σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

theorem eval_vanishes_monotone {R : Type} [CommRing R] {t : σ → R} (h : g ≤ g') : bounded_algebraic_dependence g t → bounded_algebraic_dependence g' t :=
  Exists.imp fun _ p => ⟨p.1, poly_degree_monotone_algebraic_independence_bounding h p.2.1, p.2.2⟩

theorem evaluation_divisibility_monotone {R : Type} [CommRing R] {t : σ → R} {a : R} (h : g ≤ g') : bounded_dependence_with_constant g t a → bounded_dependence_with_constant g' t a :=
  eval_vanishes_monotone h

end

variable {M r N g g' : ℕ} {B : Fin r → MvPolynomial (Fin (M + 1)) ℤ} {e : Fin r → ℕ}
  {p : Fin N → MvPolynomial (Fin (M + 1)) ℤ}

theorem bounded_degree_polynomial_system.pow (h : bounded_degree_polynomial_system g B e p) (j : ℕ) (hg : g ≤ g') (hj : j * g ≤ g') : bounded_degree_polynomial_system g' B e fun i => p i ^ j :=
  ⟨h.1.trans hg, fun l => ⟨(h.2.1 l).1, poly_degree_monotone_algebraic_independence_bounding hg (h.2.1 l).2⟩, fun i => poly_degree_monotone_algebraic_independence_bounding hj (height_pow_algebraic_independence_bounding (h.2.2 i) j)⟩

theorem height_discriminant_lower_bound {F : Type} [Field F] [NumberField F] (y : Fin (M + 1) → F) :
    0 ≤ fiber_card B e y + Real.log |(discr F : ℝ)| :=
  add_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _)
    ((Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm)

theorem logHeight_aeval_pow {F : Type} [Field F] [NumberField F] (y : Fin (M + 1) → F) (j : ℕ) :
    Height.logHeight (fun i => aeval y (p i ^ j)) = j * Height.logHeight fun i => aeval y (p i) := by
  rw [← Height.logHeight_pow]
  congr 1
  funext i
  simp

namespace transcendence_data_transcendence_height_bounds_2

variable (X : transcendence_data_transcendence_height_bounds_2 M)

abbrev cone_mk : alg_indep_data_algebraic_independence_bounding := ⟨X.K, Fin X.n, X.x ∘ X.T, X.basis.1⟩

theorem pair_size_bound : X.n ≤ M + 1 := by simpa using Fintype.card_le_of_injective _ X.basis.1.injective.of_comp

theorem x_T_nonzero (i : Fin X.n) : X.x (X.T i) ≠ 0 := X.basis.1.ne_zero i

theorem product_inverse : X.max_det_abs (X.x ∘ X.T) = (∏ i, X.x (X.T i))⁻¹ := by
  rw [max_det_abs, ← Finset.prod_inv_distrib, ← Matrix.det_diagonal]
  congr 1
  ext i j
  by_cases h : i = j
  · simp [X.dual, h]
  · simp [X.dual, h, Ne.symm h]

variable {X}

theorem size_bound_class.mono (h : X.size_bound_class g) (hg : g ≤ g') : X.size_bound_class g' := fun b => evaluation_divisibility_monotone hg (h b)

theorem bounded_degree_polynomial_family.pow {m k : ℕ} {f : X.K} (h : X.bounded_degree_polynomial_family B m k f) (j : ℕ) :
    X.bounded_degree_polynomial_family B (m * j) (k * j) (f ^ j) := fun O b a c d => (h O b a c d).imp fun u hu =>
  ⟨hu.1, by rw [pow_mul, pow_mul, ← mul_pow, ← div_pow]; exact pow_mem hu.2.1 j, hu.2.2⟩

end transcendence_data_transcendence_height_bounds_2

end bounded_height_framework.transcendence_height_bounds
