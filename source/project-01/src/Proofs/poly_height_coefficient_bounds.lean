module
public import Proofs.resultant_discriminant_integral
public import Proofs.poly_coefficient_norms
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.bounded_integral_presentation
open MvPolynomial bounded_height_framework_2.V.primcodable_structure

namespace height_bounds_and_integral_closure

section Bounded
variable {σ : Type}

theorem monotone_in_degree_ball_containment_algebraic_dependence {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : bounded_height_number_field_conditions g P) : bounded_height_number_field_conditions g' P :=
  (bounded_poly_closure_properties_holds σ σ g g' P P).1 h hP

theorem coeff_bound_zero_coefficient_bound_shift (g : ℕ) : bounded_height_number_field_conditions g (0 : MvPolynomial σ ℤ) := (bounded_poly_closure_properties_holds σ σ g g 0 0).2.1

theorem coeff_bound_variable_coefficient_bound_shift (i : σ) : bounded_height_number_field_conditions 1 (X i : MvPolynomial σ ℤ) := (bounded_poly_closure_properties_holds σ σ 0 0 0 0).2.2.1 i

theorem height_C_polynomial_l1_norm_height {g : ℕ} (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) : bounded_height_number_field_conditions g (C m : MvPolynomial σ ℤ) :=
  (bounded_poly_closure_properties_holds σ σ g g 0 0).2.2.2.1 m hm

theorem coeff_bound_mul_coefficient_bound_shift {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : bounded_height_number_field_conditions g P) (hQ : bounded_height_number_field_conditions g' Q) :
    bounded_height_number_field_conditions (g + g') (P * Q) := (bounded_poly_closure_properties_holds σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem pow_ball_containment_algebraic_dependence {g : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_conditions g P) (k : ℕ) : bounded_height_number_field_conditions (k * g) (P ^ k) :=
  (bounded_poly_closure_properties_holds σ σ g g P P).2.2.2.2.2.2.2.1 hP k

theorem height_matrix_det_bound {τ : Type} [Fintype τ] [DecidableEq τ] {g : ℕ} (M : Matrix τ τ (MvPolynomial σ ℤ))
    (h : ∀ i j, bounded_height_number_field_conditions g (M i j)) : bounded_height_number_field_conditions (Fintype.card τ * (g + Fintype.card τ)) M.det :=
  (bounded_poly_closure_properties_holds σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

theorem gheight_option_bound {g : ℕ} (R : MvPolynomial (Option σ) ℤ)
    (h : bounded_univariate_poly_of_mv g (optionEquivLeft ℤ σ R)) : bounded_height_number_field_conditions (2 * g + 1) R :=
  (bounded_poly_closure_properties_holds σ σ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 R h

theorem aeval_option_decomp {K : Type} [CommRing K] (y : σ → K) (x : K) (R : MvPolynomial (Option σ) ℤ) :
    aeval (fun o : Option σ => o.elim x y) R = (optionEquivLeft ℤ σ R).eval₂ (aeval (R := ℤ) y).toRingHom x := by
  induction R using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, optionEquivLeft_C, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem root_height_from_monic_poly {K : Type} [CommRing K] {g : ℕ} (y : σ → K)
    (q : Polynomial (MvPolynomial σ ℤ)) (hq : q.Monic) (hb : bounded_univariate_poly_of_mv g q) {x : K}
    (hx : q.eval₂ (aeval (R := ℤ) y).toRingHom x = 0) : bounded_dependence_with_constant (2 * g + 1) y x :=
  ⟨(optionEquivLeft ℤ σ).symm q, by simpa using hq.ne_zero,
    gheight_option_bound _ (by simpa using hb), by rw [aeval_option_decomp, AlgEquiv.apply_symm_apply]; exact hx⟩

theorem height_monotone_height_bounds_and_integral_closure {K : Type} [CommRing K] {y : σ → K} {x : K} {a b : ℕ} (h : a ≤ b)
    (hx : bounded_dependence_with_constant a y x) : bounded_dependence_with_constant b y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, monotone_in_degree_ball_containment_algebraic_dependence h hb, he⟩

end Bounded

theorem sylvester_entry_structure {R : Type} [Semiring R] (f h : Polynomial R) (m n : ℕ) (i j : Fin (m + n)) :
    Polynomial.sylvester f h m n i j = 0 ∨ (∃ k, Polynomial.sylvester f h m n i j = f.coeff k) ∨
      ∃ k, Polynomial.sylvester f h m n i j = h.coeff k := by
  induction j using Fin.addCases with
  | left j =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs
    · exact Or.inr (Or.inr ⟨_, rfl⟩)
    · exact Or.inl rfl
  | right j =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    · exact Or.inr (Or.inl ⟨_, rfl⟩)
    · exact Or.inl rfl

end height_bounds_and_integral_closure

open height_bounds_and_integral_closure

variable {E : alg_indep_data_algebraic_independence_bounding} {ι : Type} {w : ι → E.K} {g : ℕ}

namespace cone_data_transcendence_cone_existence
variable (M : cone_data_transcendence_cone_existence g w)

theorem resultant_height_bound_resultant_integral_basis : bounded_height_number_field_conditions (8 * g ^ 2) M.field_sum_sq_bound := by
  classical
  have hn : M.minimal.natDegree ≤ g := M.size.2.2.2.2.2.1.1
  have hc : ∀ k, bounded_height_number_field_conditions g (M.minimal.coeff k) := M.size.2.2.2.2.2.1.2
  have hentry : ∀ i j, bounded_height_number_field_conditions (2 * g) (Polynomial.sylvester M.minimal (Polynomial.derivative M.minimal)
      M.minimal.natDegree (M.minimal.natDegree - 1) i j) := by
    intro i j
    rcases sylvester_entry_structure M.minimal (Polynomial.derivative M.minimal) _ _ i j with h | ⟨k, h⟩ | ⟨k, h⟩ <;> rw [h]
    · exact coeff_bound_zero_coefficient_bound_shift _
    · exact monotone_in_degree_ball_containment_algebraic_dependence (by omega) (hc k)
    · rw [Polynomial.coeff_derivative]
      by_cases hk : k + 1 ≤ M.minimal.natDegree
      · have hcast : ((k : MvPolynomial (Fin M.dim) ℤ) + 1) = C ((k + 1 : ℕ) : ℤ) := by
          rw [map_natCast, Nat.cast_succ]
        rw [hcast, two_mul]
        refine coeff_bound_mul_coefficient_bound_shift (hc _) (height_C_polynomial_l1_norm_height _ ?_)
        rw [Int.natAbs_natCast]
        exact (hk.trans hn).trans Nat.lt_two_pow_self.le
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
        exact coeff_bound_zero_coefficient_bound_shift _
  have det_bound_divisibility := height_matrix_det_bound _ hentry
  rw [Fintype.card_fin] at det_bound_divisibility
  refine monotone_in_degree_ball_containment_algebraic_dependence ?_ det_bound_divisibility
  calc (M.minimal.natDegree + (M.minimal.natDegree - 1)) * (2 * g + (M.minimal.natDegree + (M.minimal.natDegree - 1)))
      ≤ (2 * g) * (2 * g + 2 * g) := Nat.mul_le_mul (by omega) (by omega)
    _ = 8 * g ^ 2 := by ring

theorem specific_element_height : bounded_dependence_with_constant (2 * g + 1) M.eval_basis M.eval_prim :=
  root_height_from_monic_poly _ M.minimal M.minimal_monic M.size.2.2.2.2.2.1
    ((M.eval_mem_iff_zero M.minimal M.prim).mp ((M.poly_height_bound _).mpr dvd_rfl))

theorem scaled_element_height (l : ι) : bounded_dependence_with_constant (2 * g + 1) M.eval_basis ((M.lead : E.K) * w l) := by
  refine root_height_from_monic_poly _ (M.eqn l) (M.h_eqn_monic l) (M.size.2.2.2.2.1 l).1 ?_
  have := (M.eval_mem_iff_zero (M.eqn l) _).mp (M.eval_in_ideal_2 l)
  simpa [nsmul_eq_mul] using this

variable (G : ℕ → ℕ)

theorem filtration_power_membership (hR : size_bound_class.number_field_p_adic_transfer G) {i : ℕ} (hi : i ≤ 2 * g + 1) :
    bounded_dependence_with_constant (G (2 * g + 1)) M.eval_basis (M.eval_prim ^ i) := by
  have hq : bounded_rational_expression (2 * g + 1) (fun _ : Unit => M.eval_prim) (M.eval_prim ^ i) := by
    refine ⟨X () ^ i, 1, monotone_in_degree_ball_containment_algebraic_dependence (by simpa using hi) (pow_ball_containment_algebraic_dependence (coeff_bound_variable_coefficient_bound_shift ()) i), ?_, by simp,
      by simp only [map_one, one_mul, map_pow, aeval_X]⟩
    rw [← C_1]
    exact height_C_polynomial_l1_norm_height 1 Nat.one_le_two_pow
  exact (hR M.indep_data (2 * g + 1) Unit).1 (fun _ => M.eval_prim) _ (fun _ => M.specific_element_height) hq

theorem filtration_triple_composition_membership (hA : size_bound_class.inverse_and_integer_relation_preservation G) (hG : good_basis_data G) (l : ι) :
    bounded_dependence_with_constant (G (G (G (2 * g + 1)))) M.eval_basis (w l) := by
  have h1 := M.scaled_element_height l
  have hlead : bounded_dependence_with_constant (G (2 * g + 1)) M.eval_basis ((M.lead : ℤ) : E.K) :=
    (hA M.indep_data (2 * g + 1) _ _ h1 h1).2.2.2.2.2 M.lead (by
      rw [Int.natAbs_natCast]; exact (M.size.2.1.trans (by omega)).trans Nat.lt_two_pow_self.le)
  have hinv := (hA M.indep_data (G (2 * g + 1)) _ _ hlead hlead).2.2.2.1
  have h_coeff_eq_13 := height_monotone_height_bounds_and_integral_closure ((hG.B_lt_C _).le.trans (hG.B_lt_C _).le) h1
  have H_product_rule := (hA M.indep_data (G (G (2 * g + 1))) _ _ hinv h_coeff_eq_13).2.1
  have kernel_nonzero : ((M.lead : ℤ) : E.K) ≠ 0 := by exact_mod_cast M.h_lead_pos.ne'
  have heq : ((M.lead : ℤ) : E.K)⁻¹ * ((M.lead : E.K) * w l) = w l := by
    rw [Int.cast_natCast] at kernel_nonzero ⊢; rw [← mul_assoc, inv_mul_cancel₀ kernel_nonzero, one_mul]
  have h2 : bounded_dependence_with_constant (G (G (G (2 * g + 1)))) M.eval_basis (((M.lead : ℤ) : E.K)⁻¹ * ((M.lead : E.K) * w l)) :=
    H_product_rule
  rwa [heq] at h2

end cone_data_transcendence_cone_existence
end bounded_height_framework_2.bounded_integral_presentation
