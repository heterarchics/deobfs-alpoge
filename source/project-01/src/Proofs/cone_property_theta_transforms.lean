module
public import Proofs.modular_inverse_coprime
import Proofs.complex_poly_evaluation
import Proofs.analytic_poly_eval
import Proofs.gaussian_summability_theta_3
import Proofs.analytic_zero_set_measure

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial MeasureTheory Filter complex_poly_evaluation

variable {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L] {i : L →+* ℂ}
  {F : Type} [Field F] [Algebra L F] {ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F}

private theorem specialization_cone_property (hτ : symmetric_positive_definite_complex_matrix τ) (hρ : kernel_equals_evaluation_ideal L i τ M F ρ) :
    torsion_valuation_setup i τ ρ where
  cone := hρ
  differentiable c := differentiableOn_univ.1 (theta_function_analytic_on_univ g M τ hτ c).differentiableOn
  non_vanishing_cond Q hQ :=
    lindemann_weierstrass_zero_set_and_aeval theta_function_analytic_on_univ zero_set_of_analytic_function_is_null g M τ hτ L i Q hQ

private theorem mv_polynomial_analytic_on_univ (hτ : symmetric_positive_definite_complex_matrix τ) (P : MvPolynomial (derivation_rank_kernel_structure g M) L) :
    AnalyticOnNhd ℂ (poly_eval_complex i τ P) Set.univ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h : poly_eval_complex i τ (C a : MvPolynomial (derivation_rank_kernel_structure g M) L) = fun _ => i a :=
      funext fun z => poly_eval_const a z
    rw [h]
    exact analyticOnNhd_const
  | add p q hp hq =>
    have h : poly_eval_complex i τ (p + q) = fun z => poly_eval_complex i τ p z + poly_eval_complex i τ q z :=
      funext fun z => poly_eval_add p q z
    rw [h]
    exact fun z hz => (hp z hz).add (hq z hz)
  | mul_X p c hp =>
    have h : poly_eval_complex i τ (p * X c) = fun z => poly_eval_complex i τ p z * theta_series_with_shift_gaussian_theta_transformations_3 M τ z c := by
      funext z
      rw [poly_eval_mul]
      simp [poly_eval_complex, twisted_polynomial_eval]
    rw [h]
    exact fun z hz => (hp z hz).mul (theta_function_analytic_on_univ g M τ hτ c z hz)

private theorem eventually_root_preserved {hM : 0 < M} (hS : torsion_valuation_setup i τ ρ)
    (k : intermediate_field_from_ratio hM ρ) (p : Polynomial L) (hp : Polynomial.aeval k p = 0) :
    ∀ᶠ z in cozero_open_filter g, Polynomial.eval (field_elem_eval i τ k z) (p.map i) = 0 := by
  set n := p.natDegree + 1
  have log_height_bound_2 : ∀ᶠ z in cozero_open_filter g, ∀ j ∈ Finset.range n,
      field_elem_eval i τ (p.coeff j • k ^ j) z = i (p.coeff j) * field_elem_eval i τ k z ^ j := by
    refine (eventually_all_finset _).2 fun j _ => ?_
    filter_upwards [field_elem_eval_mul hS (algebraMap L (intermediate_field_from_ratio hM ρ) (p.coeff j)) (k ^ j),
      field_elem_eval_algebra_map hS (p.coeff j), eval_pow_complex_poly_evaluation hS k j] with z h1 h2 h3
    rw [Algebra.smul_def, h1, h2, h3]
  filter_upwards [log_height_bound_2, field_elem_eval_finset_sum hS (Finset.range n) (fun j => p.coeff j • k ^ j),
    field_elem_eval_algebra_map hS (0 : L)] with z hz hsum house_zero_eq_zero_house_function_and_theta_polynomials
  have hk : ∑ j ∈ Finset.range n, p.coeff j • k ^ j = algebraMap L (intermediate_field_from_ratio hM ρ) 0 := by
    rw [map_zero, ← hp, Polynomial.aeval_eq_sum_range]
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_map_le))]
  rw [hk, house_zero_eq_zero_house_function_and_theta_polynomials, Finset.sum_congr rfl hz] at hsum
  rw [map_zero] at hsum
  simpa [Polynomial.coeff_map] using hsum.symm

theorem modular_inverse_implies_coprime_gaussian_theta_transformations_3 : modular_inverse_implies_coprime_gaussian_theta_transformations_2 := by
  intro g M hM hC τ hτ L _ _ i y hy h_ih_result_6 hζ F _ _ ρ hρ k hk
  have hS : torsion_valuation_setup i τ ρ := specialization_cone_property hτ hρ
  have existence_of_differentiable_determinant_function : RingHom.ker ρ = evaluation_ideal_gaussian_theta_transformations_4 L i τ M (Equiv.refl _) (fun _ => 1) := by
    rw [show RingHom.ker ρ = extended_vanishing_ideal L i τ M from hρ]
    simp [extended_vanishing_ideal, evaluation_ideal_gaussian_theta_transformations_4]
  refine hC τ hτ L i y hy hζ h_ih_result_6 F ρ hρ i τ (Equiv.refl _) (fun _ => 1) hτ (fun _ => norm_one)
    existence_of_differentiable_determinant_function k ?_
  obtain ⟨p, hp0, hpk⟩ := hk
  obtain ⟨P, Q, hQ, choose_spec_2⟩ := field_element_as_fraction k
  have bounded_integral_power_and_root := eventually_root_preserved hS k p hpk
  have log_height_division_bound := rational_function_eval_eq hS hQ choose_spec_2
  have hpi : p.map i ≠ 0 := (Polynomial.map_ne_zero_iff i.injective).2 hp0
  have analytic_on_univ := mv_polynomial_analytic_on_univ (i := i) hτ P
  have h_analytic_eval := mv_polynomial_analytic_on_univ (i := i) hτ Q
  set S := (p.map i).roots.toFinset
  have hex : ∃ c ∈ S, ∀ z, poly_eval_complex i τ P z = c * poly_eval_complex i τ Q z := by
    by_contra kernel_nonzero
    push Not at kernel_nonzero
    have h_ideal_membership_6 : ∀ c ∈ S,
        volume {z | poly_eval_complex i τ P z - c * poly_eval_complex i τ Q z = 0} = 0 := fun c hc =>
      zero_set_of_analytic_function_is_null g _ (fun z hz => (analytic_on_univ z hz).sub (analyticAt_const.mul (h_analytic_eval z hz)))
        (let ⟨z, hz⟩ := kernel_nonzero c hc; ⟨z, sub_ne_zero.2 hz⟩)
    set U := ⋃ c ∈ S, {z | poly_eval_complex i τ P z - c * poly_eval_complex i τ Q z = 0}
    have cubic_diophantine_bound_for_helper_fn : ∀ᵐ z, z ∈ U := by
      filter_upwards [cozero_filter_ae (bounded_integral_power_and_root.and log_height_division_bound)] with z hz
      obtain ⟨coordinate_satisfies_H, hz2, hz3⟩ := hz
      refine Set.mem_biUnion (x := field_elem_eval i τ k z) ?_ ?_
      · exact Multiset.mem_toFinset.2 ((Polynomial.mem_roots hpi).2 coordinate_satisfies_H)
      · change poly_eval_complex i τ P z - alg_hom_eval_complex i τ ρ (k : F) z * poly_eval_complex i τ Q z = 0
        rw [hz3, div_mul_cancel₀ _ hz2, sub_self]
    have hU : volume U = 0 := (measure_biUnion_null_iff S.countable_toSet).2 h_ideal_membership_6
    rw [ae_iff] at cubic_diophantine_bound_for_helper_fn
    have h0 : volume (Set.univ : Set (Fin g → ℂ)) = 0 :=
      measure_mono_null (fun z _ => em (z ∈ U)) (measure_union_null hU cubic_diophantine_bound_for_helper_fn)
    exact isOpen_univ.measure_ne_zero volume Set.univ_nonempty h0
  obtain ⟨c, -, hc⟩ := hex
  refine ⟨c, ?_⟩
  filter_upwards [cozero_filter_ae log_height_division_bound] with z hz
  obtain ⟨coordinate_satisfies_H, hz2⟩ := hz
  change alg_hom_eval_complex i τ ρ (k : F) z = c
  rw [hz2, hc z, mul_div_cancel_right₀ _ coordinate_satisfies_H]

end bounded_height_framework_2.gaussian_theta_transformations
