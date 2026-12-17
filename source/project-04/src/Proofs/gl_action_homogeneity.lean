import Proofs.homogeneous_bivariate_eval

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace height_comparison_framework
namespace M
open Polynomial height_comparison_framework.compatible_valuation_family_structure Filter Topology Height
open scoped Classical

variable {K : Type} [Field K] {de : ℕ}

theorem linear_substitution_is_homogeneous (M : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) :
    (matrix_row_to_linear_form M i).IsHomogeneous 1 := by
  unfold matrix_row_to_linear_form
  exact MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => MvPolynomial.isHomogeneous_C_mul_X _ _

theorem bind_preserves_homogeneity_diophantine_approximation_main_2 (M : Matrix (Fin 2) (Fin 2) K) {P : MvPolynomial (Fin 2) K}
    (hP : P.IsHomogeneous de) : (MvPolynomial.bind₁ (matrix_row_to_linear_form M) P).IsHomogeneous de := by
  have := hP.aeval (matrix_row_to_linear_form M) (linear_substitution_is_homogeneous M)
  rwa [one_mul] at this

theorem gl_action_components_homogeneous (u : GL (Fin 2) K) (f : coprime_homogeneous_pair K de) (i : Fin 2) :
    (linear_substitution_of_pair u f.F f.G i).IsHomogeneous de :=
  ((bind_preserves_homogeneity_diophantine_approximation_main_2 _ f.is_homogeneous_3).C_mul _).add ((bind_preserves_homogeneity_diophantine_approximation_main_2 _ f.is_homogeneous_2).C_mul _)

theorem aeval_bind_eq_mulvec_aeval {Ω : Type*} [CommRing Ω] [Algebra K Ω] (M : Matrix (Fin 2) (Fin 2) K)
    (P : MvPolynomial (Fin 2) K) (v : Fin 2 → Ω) :
    MvPolynomial.aeval v (MvPolynomial.bind₁ (matrix_row_to_linear_form M) P) =
      MvPolynomial.aeval (((algebraMap K Ω).mapMatrix M).mulVec v) P := by
  have hw : (fun i => MvPolynomial.aeval v (matrix_row_to_linear_form M i)) =
      ((algebraMap K Ω).mapMatrix M).mulVec v := by
    funext i
    simp [matrix_row_to_linear_form, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [MvPolynomial.aeval_bind₁, hw]

theorem eval_bind_eq_mulvec_eval (M : Matrix (Fin 2) (Fin 2) K) (P : MvPolynomial (Fin 2) K)
    (w : Fin 2 → K) :
    MvPolynomial.eval w (MvPolynomial.bind₁ (matrix_row_to_linear_form M) P) = MvPolynomial.eval (M.mulVec w) P := by
  have hw : (fun i => MvPolynomial.eval₂Hom (RingHom.id K) w (matrix_row_to_linear_form M i)) = M.mulVec w := by
    funext i
    simp [matrix_row_to_linear_form, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  change MvPolynomial.eval₂Hom (RingHom.id K) w (MvPolynomial.bind₁ (matrix_row_to_linear_form M) P) =
    MvPolynomial.eval₂Hom (RingHom.id K) (M.mulVec w) P
  rw [MvPolynomial.eval₂Hom_bind₁, hw]

theorem eval_gl_action_formula (u : GL (Fin 2) K) (f : coprime_homogeneous_pair K de) (w : Fin 2 → K) (i : Fin 2) :
    MvPolynomial.eval w (linear_substitution_of_pair u f.F f.G i) =
      (u : Matrix (Fin 2) (Fin 2) K).mulVec
        (f.base_tag_true (((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).mulVec w)) i := by
  simp [linear_substitution_of_pair, eval_bind_eq_mulvec_eval, coprime_homogeneous_pair.base_tag_true, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem aeval_gl_action_formula (u : GL (Fin 2) K) (f : coprime_homogeneous_pair K de) (v : Fin 2 → AlgebraicClosure K)
    (i : Fin 2) :
    MvPolynomial.aeval v (linear_substitution_of_pair u f.F f.G i) =
      ((algebraMap K (AlgebraicClosure K)).mapMatrix (u : Matrix (Fin 2) (Fin 2) K)).mulVec
        ![MvPolynomial.aeval (((algebraMap K (AlgebraicClosure K)).mapMatrix
            ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)).mulVec v) f.F,
          MvPolynomial.aeval (((algebraMap K (AlgebraicClosure K)).mapMatrix
            ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)).mulVec v) f.G] i := by
  rw [linear_substitution_of_pair, map_add, map_mul, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_C,
    aeval_bind_eq_mulvec_aeval, aeval_bind_eq_mulvec_aeval]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem sl2z_action_preserves_nonzero {Ω : Type*} [Field Ω] (A B : Matrix (Fin 2) (Fin 2) Ω) (h : B * A = 1)
    (z : Fin 2 → Ω) (hz : z ≠ 0) : A.mulVec z ≠ 0 := by
  intro h0
  apply hz
  rw [← Matrix.one_mulVec z, ← h, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]

theorem invertible_matrix_mulvec_component_nonzero {Ω : Type*} [Field Ω] (A B : Matrix (Fin 2) (Fin 2) Ω) (h : B * A = 1)
    (z : Fin 2 → Ω) (hz : z ≠ 0) : A.mulVec z 0 ≠ 0 ∨ A.mulVec z 1 ≠ 0 := by
  by_contra hc
  simp only [not_or, ne_eq, not_not] at hc
  apply sl2z_action_preserves_nonzero A B h z hz
  funext i
  fin_cases i
  · simpa using hc.1
  · simpa using hc.2

theorem gl_action_nonvanishing (u : GL (Fin 2) K) (f : coprime_homogeneous_pair K de) (v : Fin 2 → AlgebraicClosure K)
    (fatou_component : v ≠ 0) : MvPolynomial.aeval v (linear_substitution_of_pair u f.F f.G 0) ≠ 0 ∨
      MvPolynomial.aeval v (linear_substitution_of_pair u f.F f.G 1) ≠ 0 := by
  rw [aeval_gl_action_formula, aeval_gl_action_formula]
  apply invertible_matrix_mulvec_component_nonzero _ ((algebraMap K (AlgebraicClosure K)).mapMatrix
    ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)) (by rw [← map_mul, Units.inv_mul, map_one])
  intro h0
  have hw := sl2z_action_preserves_nonzero ((algebraMap K (AlgebraicClosure K)).mapMatrix
    ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K))
    ((algebraMap K (AlgebraicClosure K)).mapMatrix (u : Matrix (Fin 2) (Fin 2) K))
    (by rw [← map_mul, Units.mul_inv, map_one]) v fatou_component
  rcases f.lie_module_property _ hw with h | h
  · exact h (by simpa using congrFun h0 0)
  · exact h (by simpa using congrFun h0 1)

def conj (f : coprime_homogeneous_pair K de) (u : GL (Fin 2) K) : coprime_homogeneous_pair K de where
  F := linear_substitution_of_pair u f.F f.G 0
  G := linear_substitution_of_pair u f.F f.G 1
  is_homogeneous_3 := gl_action_components_homogeneous u f 0
  is_homogeneous_2 := gl_action_components_homogeneous u f 1
  lie_module_property v fatou_component := gl_action_nonvanishing u f v fatou_component

theorem conjugate_apply_x (f : coprime_homogeneous_pair K de) (u : GL (Fin 2) K) (w : Fin 2 → K) :
    (conj f u).base_tag_true w = (u : Matrix (Fin 2) (Fin 2) K).mulVec
      (f.base_tag_true (((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).mulVec w)) := by
  funext i
  fin_cases i
  · exact eval_gl_action_formula u f w 0
  · exact eval_gl_action_formula u f w 1

theorem conj_action_equivariance (f : coprime_homogeneous_pair K de) (u : GL (Fin 2) K) (v : Fin 2 → K) :
    (conj f u).base_tag_true ((u : Matrix (Fin 2) (Fin 2) K).mulVec v) =
      (u : Matrix (Fin 2) (Fin 2) K).mulVec (f.base_tag_true v) := by
  rw [conjugate_apply_x, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]

theorem conj_iterate_equivariance (f : coprime_homogeneous_pair K de) (u : GL (Fin 2) K) (v : Fin 2 → K) (n : ℕ) :
    (conj f u).base_tag_true^[n] ((u : Matrix (Fin 2) (Fin 2) K).mulVec v) =
      (u : Matrix (Fin 2) (Fin 2) K).mulVec (f.base_tag_true^[n] v) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, conj_action_equivariance, ← Function.iterate_succ_apply' f.base_tag_true]

theorem conj_witt_vector_invariance [Infinite K] (f : coprime_homogeneous_pair K de) (u u' : GL (Fin 2) K) :
    linear_substitution_of_pair u' (conj f u).F (conj f u).G = linear_substitution_of_pair (u' * u) f.F f.G := by
  funext i
  apply MvPolynomial.funext
  intro w
  rw [eval_gl_action_formula u' (conj f u) w i, eval_gl_action_formula (u' * u) f w i]
  simp only [conjugate_apply_x, Matrix.mulVec_mulVec, mul_inv_rev, Units.val_mul]

section NF
variable [NumberField K]

theorem conj_preserves_size (f : coprime_homogeneous_pair K de) (u : GL (Fin 2) K) : size (conj f u) = size f := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hi : (⨅ w : GL (Fin 2) K, log_height_of_coefficients de (linear_substitution_of_pair w (conj f u).F (conj f u).G)) =
      ⨅ w : GL (Fin 2) K, log_height_of_coefficients de (linear_substitution_of_pair w f.F f.G) := by
    simp_rw [conj_witt_vector_invariance]
    exact (Equiv.mulRight u).iInf_comp (g := fun w => log_height_of_coefficients de (linear_substitution_of_pair w f.F f.G))
  unfold size
  rw [hi]

theorem conj_formula (f : coprime_homogeneous_pair K de) (u : GL (Fin 2) K) :
    S_bound (conj f u) = Module.finrank ℚ K + log_height_of_coefficients de (linear_substitution_of_pair u f.F f.G) := by
  have : (![(conj f u).F, (conj f u).G] : Fin 2 → MvPolynomial (Fin 2) K) = linear_substitution_of_pair u f.F f.G := by
    funext i; fin_cases i <;> rfl
  unfold S_bound
  rw [this]

theorem logHeight_mulVec_bound (A : Matrix (Fin 2) (Fin 2) K) (x : Fin 2 → K) :
    logHeight (A.mulVec x) ≤ (totalWeight K : ℝ) * Real.log (Nat.card (Fin 2)) +
      logHeight (fun p : Fin 2 × Fin 2 => A p.1 p.2) + logHeight x :=
  logHeight_linearMap_apply_le (fun p : Fin 2 × Fin 2 => A p.1 p.2) x

theorem invertible_matrix_logHeight_bounded_distortion (A B : Matrix (Fin 2) (Fin 2) K) (hBA : B * A = 1) :
    ∃ C : ℝ, ∀ x : Fin 2 → K, |logHeight (A.mulVec x) - logHeight x| ≤ C := by
  refine ⟨(totalWeight K : ℝ) * Real.log (Nat.card (Fin 2)) +
    logHeight (fun p : Fin 2 × Fin 2 => A p.1 p.2) +
    logHeight (fun p : Fin 2 × Fin 2 => B p.1 p.2), fun x => ?_⟩
  have h1 := logHeight_mulVec_bound A x
  have h2 := logHeight_mulVec_bound B (A.mulVec x)
  rw [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec] at h2
  have n1 := logHeight_nonneg (fun p : Fin 2 × Fin 2 => A p.1 p.2)
  have shift_two := logHeight_nonneg (fun p : Fin 2 × Fin 2 => B p.1 p.2)
  rw [abs_sub_le_iff]
  constructor <;> linarith

end NF

theorem main_result_from_hypothesis_diophantine_approximation_main_2 (hM3 : compatible_valuation_family_structure.limit_height_properties) : compatible_valuation_family_structure.valuation_integral_closure_convergence := by
  intro de hde K _ _ f u
  refine ⟨conj f u, conj_formula f u, conj_preserves_size f u, fun v => ⟨conj_action_equivariance f u v, fun cons_le_sum_pairs => ?_⟩⟩
  obtain ⟨C, -, hC⟩ := hM3 de hde
  have ht := (hC K f v cons_le_sum_pairs).1
  obtain ⟨B, hB⟩ := invertible_matrix_logHeight_bounded_distortion (u : Matrix (Fin 2) (Fin 2) K)
    ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) (Units.inv_mul u)
  have h_one_lt_de : (1 : ℝ) < de := by
    have : 1 < de := by omega
    exact_mod_cast this
  have house_pow_le_pow_house : Tendsto (fun n : ℕ => (de : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt h_one_lt_de
  have h0 : Tendsto (fun n : ℕ =>
      logHeight ((u : Matrix (Fin 2) (Fin 2) K).mulVec (f.base_tag_true^[n] v)) / (de : ℝ) ^ n -
        logHeight (f.base_tag_true^[n] v) / (de : ℝ) ^ n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) ((tendsto_const_nhds : Tendsto (fun _ : ℕ => B) atTop (𝓝 B)).div_atTop house_pow_le_pow_house)
    have hp : (0 : ℝ) < (de : ℝ) ^ n := pow_pos (by linarith) n
    rw [← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos hp]
    exact div_le_div_of_nonneg_right (hB _) hp.le
  have h2 := ht.add h0
  rw [add_zero] at h2
  have h3 : Tendsto (fun n : ℕ => logHeight ((conj f u).base_tag_true^[n]
      ((u : Matrix (Fin 2) (Fin 2) K).mulVec v)) / (de : ℝ) ^ n) atTop (𝓝 (fatou_component f v)) := by
    refine h2.congr (fun n => ?_)
    rw [conj_iterate_equivariance]
    ring
  exact h3.limUnder_eq

theorem matrix_prop_instance : compatible_valuation_family_structure.galois_analytic_division_framework → compatible_valuation_family_structure.limit_height_properties → compatible_valuation_family_structure.valuation_integral_closure_convergence := fun _ h => main_result_from_hypothesis_diophantine_approximation_main_2 h

end M
end height_comparison_framework
