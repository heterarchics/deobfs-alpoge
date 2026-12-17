import Proofs.bessel_inequality_setup
import Proofs.derivations_transcendence
import Proofs.root_ratio_coefficient_bounds

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.smoothness_elimination_density.H
open MvPolynomial W V K
open algebraic_closure_elimination (combined_structural_conditions_analytic_coordinate_subalgebra)
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C)

section
open Polynomial
theorem coeff_le_eval_one_nonneg {P : ℂ[X]} {c : ℝ} (h : ∀ z, ‖z‖ = 1 → ‖P.eval z‖ ≤ c) (m : ℕ) : ‖P.coeff m‖ ≤ c := by
  obtain ⟨N, n1, shift_two⟩ : ∃ N, P.natDegree < N ∧ m < N := ⟨P.natDegree + m + 1, by omega, by omega⟩
  have w := Complex.isPrimitiveRoot_exp N (by omega)
  generalize Complex.exp _ = ω at w
  have w_of_EE_identity := w.norm'_eq_one (by omega)
  have e : ∑ k : Fin N, P.eval (ω ^ (k : ℕ)) * (ω ^ m)⁻¹ ^ (k : ℕ) = P.coeff m * N := by
    simp only [eval_eq_sum_range' n1, Finset.sum_mul, mul_assoc, pow_right_comm ω (_ : Fin N), ← mul_pow]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun i u => by rw [← Finset.mul_sum, matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.form_preservation_diophantine.multidim_character_sum w (Finset.mem_range.1 u) shift_two]]
    simp [shift_two]
  have := (congrArg norm e).ge.trans ((norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ c fun k _ => by
    simpa [w_of_EE_identity] using h (ω ^ (k : ℕ)) (by simp [w_of_EE_identity])))
  rw [norm_mul, Complex.norm_natCast, Finset.card_fin, nsmul_eq_mul'] at this
  exact le_of_mul_le_mul_right this (Nat.cast_pos.2 (by omega))
variable {T : ℂ[X]} (h0 : T.coeff 0 ≠ 0) {f : ℂ} {Q : ℕ}
include h0
theorem eval_zero_implies_nonzero (h : T.eval f = 0) : f ≠ 0 := fun e => h0 ((coeff_zero_eq_eval_zero T).trans (e ▸ h))
theorem reversed_projection (hQ : T.natDegree ≤ Q) (h : T.eval f = 0) (s : ℂ) :
    (s / f) ^ Q + ∑ i : Fin Q, T.coeff (Q - i) * s ^ (Q - i) / T.coeff 0 * (s / f) ^ (i : ℕ) = 0 := by
  have f_i_nonzero := eval_zero_implies_nonzero h0 h
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hQ), ← Finset.sum_flip, Finset.sum_range_succ, Finset.sum_range, Nat.sub_self] at h
  rw [← mul_zero ((s / f) ^ Q / T.coeff 0), ← h, mul_add, Finset.mul_sum, add_comm]
  refine congrArg₂ _ (Finset.sum_congr rfl fun i _ => ?_) (by field_simp)
  obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le i.2.le
  generalize (i : ℕ) = n at e
  subst e
  rw [Nat.add_sub_cancel_left, pow_add, div_pow s f k]
  field_simp
theorem Z_satisfies_relation (f : ℂ) (m : ℕ) : T.coeff m * f ^ m / T.coeff 0 = (T.roots.map fun r => 1 - Polynomial.C (f / r) * Polynomial.X).prod.coeff m := by
  rw [div_eq_iff h0, ← comp_C_mul_X_coeff, ← coeff_mul_C]
  refine congrArg (Polynomial.coeff · m) (Polynomial.funext fun z => ?_)
  have e := (IsAlgClosed.splits T).eval_eq_prod_roots
  rw [eval_comp, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_X,
    coeff_zero_eq_eval_zero, e, e, eval_multiset_prod, Multiset.map_map, mul_left_comm, ← Multiset.prod_map_mul]
  refine congrArg (_ * Multiset.prod ·) (Multiset.map_congr rfl fun r u => ?_)
  have := eval_zero_implies_nonzero h0 (isRoot_of_mem_roots u)
  simp only [Function.comp, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, eval_one]
  field_simp
  ring
theorem coeff_in_subring_polynomial_coefficient_bounds_approximation {O : Subring ℂ} (h : ∀ r ∈ T.roots, f / r ∈ O) (m : ℕ) : T.coeff m * f ^ m / T.coeff 0 ∈ O := by
  obtain ⟨c, e⟩ := (lifts_iff_coeff_lifts (f := O.subtype) _).1 (multiset_prod_mem _ (Multiset.forall_mem_map_iff.2 fun r u =>
    (mem_lifts (1 - Polynomial.C (f / r) * Polynomial.X)).2 ⟨1 - Polynomial.C ⟨_, h r u⟩ * Polynomial.X, by simp⟩)) m
  rw [Z_satisfies_relation h0, ← e]
  exact c.2
theorem singleton_entropy_lift_bound (hQ : T.natDegree ≤ Q) (φ : ℂ ≃+* ℂ) (h : ∀ r ∈ T.roots, ‖φ (f / r)‖ ≤ 1) (m : ℕ) :
    ‖φ (T.coeff m * f ^ m / T.coeff 0)‖ ≤ 2 ^ Q := by
  rw [Z_satisfies_relation h0]
  refine (congrArg norm (Polynomial.coeff_map φ.toRingHom m)).ge.trans (coeff_le_eval_one_nonneg (fun z u => ?_) m)
  refine le_trans ?_ (pow_le_pow_right₀ one_le_two ((card_roots' T).trans hQ))
  generalize T.roots = s at h
  induction s using Multiset.induction_on with
  | empty => simp
  | cons r s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.map_mul, Polynomial.eval_mul, norm_mul, Multiset.card_cons, pow_succ']
    refine mul_le_mul ?_ (ih fun r u => h r (Multiset.mem_cons_of_mem u)) (norm_nonneg _) zero_le_two
    have := norm_sub_le 1 (φ (f / r) * z)
    rw [norm_mul, u, norm_one] at this
    simpa using this.trans (show _ ≤ (2 : ℝ) by linarith [h r (Multiset.mem_cons_self r s)])
end

variable {κ κ' : Type} [Fintype κ] [Fintype κ'] {B B' : ℝ} {Q Q' n n' e : ℕ} {f g : MvPolynomial κ combined_structural_conditions_analytic_coordinate_subalgebra} {x : κ → ℂ} {a : ℂ}
theorem exp_poly_monotone (h : B ≤ B') (h' : Q ≤ Q') (v : κ → ℂ) : Real.exp B * (1 + ‖v‖) ^ Q ≤ Real.exp B' * (1 + ‖v‖) ^ Q' := by
  gcongr
  exact le_add_of_nonneg_right (norm_nonneg v)
theorem spectral_gap_data.le (h : spectral_gap_data B Q f) (l : B ≤ B') (l' : Q ≤ Q') : spectral_gap_data B' Q' f := ⟨h.1.trans l', fun σ v => (h.2 σ v).trans (exp_poly_monotone l l' v)⟩
theorem bounded_height_algebraic_element.le (h : bounded_height_algebraic_element B Q a x) (l : B ≤ B') (l' : Q ≤ Q') : bounded_height_algebraic_element B' Q' a x :=
  h.imp fun _ u => ⟨u.1, u.2.1, fun σ v t k => (u.2.2 σ v t k).trans (exp_poly_monotone l l' v)⟩
omit [Fintype κ] in
theorem transform_preserves_nonvanishing_and_bounds_height (h : triangular_group_structure Q x a) (l : Q ≤ Q') : triangular_group_structure Q' x a :=
  h.imp fun _ u => ⟨u.1, u.2.1.trans l, fun m => ⟨(u.2.2.1 m).1.trans l, (u.2.2.1 m).2⟩, u.2.2.2⟩
theorem coeff_in_algebraic_closure (c : combined_structural_conditions_analytic_coordinate_subalgebra) : (c : ℂ) ∈ algebraic_closure_Q_in_C := mem_algebraicClosure_iff'.2 (IsIntegral.tower_top c.2)
omit [Fintype κ] in
theorem bounded_polynomial_root_bound {P : Polynomial (MvPolynomial κ combined_structural_conditions_analytic_coordinate_subalgebra)} (h0 : P.map (int_weight_to_lie x) ≠ 0) (h1 : P.natDegree ≤ Q) (h2 : ∀ m, (P.coeff m).totalDegree ≤ Q)
    (h3 : (P.map (int_weight_to_lie x)).eval a = 0) : triangular_group_structure Q x a :=
  (submodule_span_and_algebraicity.theta3_eq_iff_orbit _ _ _).2 ⟨_, h0, Polynomial.natDegree_map_le.trans h1, fun m => by
    have := submodule_span_and_algebraicity.eval_in_V_pow x Q (map combined_structural_conditions_analytic_coordinate_subalgebra.subtype (P.coeff m)) ((Finset.sup_mono (support_map_subset _ _)).trans (h2 m)) fun μ =>
      coeff_map combined_structural_conditions_analytic_coordinate_subalgebra.subtype _ μ ▸ coeff_in_algebraic_closure _
    rwa [eval_map, ← coe_eval₂Hom, ← Polynomial.coeff_map] at this, h3⟩
theorem spectral_gap_data.mul (h : spectral_gap_data B Q f) (h' : spectral_gap_data B' Q' g) : spectral_gap_data (B + B') (Q + Q') (f * g) :=
  ⟨(totalDegree_mul f g).trans (add_le_add h.1 h'.1), fun σ v => by
    rw [map_mul, norm_mul, Real.exp_add, pow_add, mul_mul_mul_comm]
    exact mul_le_mul (h.2 σ v) (h'.2 σ v) (norm_nonneg _) (by positivity)⟩
theorem linear_factor_bounded (i : κ) (c : Fin 2) : spectral_gap_data 0 1 (X i - ((c : ℕ) : MvPolynomial κ combined_structural_conditions_analytic_coordinate_subalgebra)) :=
  ⟨(totalDegree_sub_C_le _ ((c : ℕ) : combined_structural_conditions_analytic_coordinate_subalgebra)).trans (totalDegree_X i).le, fun σ v => by
    have : ((c : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ c.2
    simpa using (norm_sub_le (v i) (c : ℕ)).trans (by rw [Complex.norm_natCast]; linarith [norm_le_pi_norm v i] : _ ≤ 1 + ‖v‖)⟩
theorem spectral_gap_data.project_all (h : spectral_gap_data B Q f) (j : κ → κ') : spectral_gap_data B Q (rename j f) := ⟨(totalDegree_rename_le j f).trans h.1, fun σ v => by
  rw [eval₂Hom_rename]
  refine (h.2 σ _).trans ?_
  have : ‖v ∘ j‖ ≤ ‖v‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun i => norm_le_pi_norm v (j i)
  gcongr⟩
variable (B Q n f) in
def scaled_bounded_def : Prop := spectral_gap_data (n * B) (n * Q) f
theorem scaled_bounded_def.mul (h : scaled_bounded_def B Q n f) (h' : scaled_bounded_def B Q n' g) : scaled_bounded_def B Q (n + n') (f * g) := by
  rw [scaled_bounded_def, Nat.cast_add, add_mul, add_mul]; exact spectral_gap_data.mul h h'
theorem scaled_bounded_prod {ι : Type} (s : Finset ι) {F : ι → MvPolynomial κ combined_structural_conditions_analytic_coordinate_subalgebra} (h : ∀ i, scaled_bounded_def B Q n (F i)) : scaled_bounded_def B Q (n * s.card) (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | insert i s u ih => rw [Finset.prod_insert u, Finset.card_insert_of_notMem u, mul_comm (F i)]; exact ih.mul (h i)
theorem scaled_bounded_def.pow (h : scaled_bounded_def B Q n f) (m : ℕ) : scaled_bounded_def B Q (n * m) (f ^ m) := by simpa using scaled_bounded_prod (Finset.range m) fun _ => h
theorem scaled_bounded_def.le (h : scaled_bounded_def B Q n f) (b : 0 ≤ B) (l : n ≤ n') : scaled_bounded_def B Q n' f := spectral_gap_data.le h (by gcongr) (by gcongr)
omit [Fintype κ] [Fintype κ'] in
theorem algebraic_substitution_degree_bound {R : Type} [CommRing R] {g : κ → MvPolynomial κ' R} (h : ∀ i, (g i).totalDegree ≤ 1) (q : MvPolynomial κ R) :
    (aeval g q).totalDegree ≤ q.totalDegree := by
  rw [aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun μ u => (totalDegree_mul _ _).trans (((congrArg (· + _) (totalDegree_C _)).trans
    (zero_add _)).trans_le ((totalDegree_finset_prod _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans (le_totalDegree u))))
  exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ (h i)).trans_eq (mul_one _))
def coprimality_of_Z_up (j : Fin e) (q : MvPolynomial (Fin e) combined_structural_conditions_analytic_coordinate_subalgebra) : Polynomial (MvPolynomial (Fin e) combined_structural_conditions_analytic_coordinate_subalgebra) :=
  optionEquivLeft combined_structural_conditions_analytic_coordinate_subalgebra _ (aeval (fun i => X (some i) + (Pi.single j (X none) : Fin e → _) i) q)
variable {j : Fin e} {q : MvPolynomial (Fin e) combined_structural_conditions_analytic_coordinate_subalgebra}
theorem variable_substitution_eval (χ : combined_structural_conditions_analytic_coordinate_subalgebra →+* ℂ) (v : Fin e → ℂ) (z : ℂ) : ((coprimality_of_Z_up j q).map (eval₂Hom χ v)).eval z = eval₂Hom χ (v + Pi.single j z) q := by
  rw [coprimality_of_Z_up, derivations_and_chain_rules.opt, eval_map, ← coe_eval₂Hom, map_aeval]
  exact eval₂Hom_congr (RingHom.ext fun c => by simp) (funext fun i => by by_cases h : i = j <;> simp [h]) rfl
theorem variable_substitution_constant_coeff (χ : combined_structural_conditions_analytic_coordinate_subalgebra →+* ℂ) (v : Fin e → ℂ) : ((coprimality_of_Z_up j q).map (eval₂Hom χ v)).coeff 0 = eval₂Hom χ v q := by
  rw [Polynomial.coeff_zero_eq_eval_zero, variable_substitution_eval, Pi.single_zero, add_zero]
theorem variable_substitution_degree_bound : (coprimality_of_Z_up j q).natDegree ≤ q.totalDegree ∧ ∀ m, ((coprimality_of_Z_up j q).coeff m).totalDegree ≤ q.totalDegree :=
  have := algebraic_substitution_degree_bound (g := fun i => X (some i) + (Pi.single j (X none) : Fin e → _) i) (fun i => (totalDegree_add _ _).trans
    (by by_cases h : i = j <;> simp [h])) q
  ⟨(natDegree_optionEquivLeft _ _).trans_le ((degreeOf_le_totalDegree _ _).trans this),
    fun m => (totalDegree_coeff_optionEquivLeft_le _ _ _ m).trans this⟩
theorem spectral_gap_data.coprimality_of_Z_up (h : spectral_gap_data B Q q) (m : ℕ) : spectral_gap_data (B + Q) Q ((coprimality_of_Z_up j q).coeff m) := ⟨(variable_substitution_degree_bound.2 m).trans h.1, fun σ v => by
  rw [← Polynomial.coeff_map]
  refine coeff_le_eval_one_nonneg (fun z u => (congrArg norm (variable_substitution_eval _ v z)).trans_le ((h.2 σ _).trans ?_)) m
  have := norm_add_le v (Pi.single j z)
  rw [Pi.norm_single, u] at this
  rw [Real.exp_add, mul_assoc, ← Real.exp_one_pow, ← mul_pow]
  gcongr
  nlinarith [Real.add_one_le_exp 1, norm_nonneg v]⟩

end almost_complex_lattice_automorphic.smoothness_elimination_density.H
