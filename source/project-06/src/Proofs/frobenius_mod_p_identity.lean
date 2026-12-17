module
public import Proofs.teichmuller_modular_poly
public import Proofs.multivariate_poly_identity_mod_p
public import Proofs.sl2z_action_mod_p

@[expose] public section
namespace valuation_height_bounds_3

open UpperHalfPlane
open scoped MatrixGroups

private theorem theorem_nonzero_linear_combination_mod_p (hE : existence_of_beta_sequence_valuation_height_bounds_5) (k : Fin 3) (p : ℕ) [Fact p.Prime]
    {v : Fin 2 → ZMod p} (boolean_component_weight : v ≠ 0) :
    growth_with_coefficients_in_subgroup p (teichmuller_ring p).toAddSubgroup fun τ => scaled_eisenstein_series_component k p v τ := by
  obtain ⟨β, hβ, h⟩ := hE k p v boolean_component_weight
  exact ⟨p, β, hβ, h⟩

private theorem theorem_distinct_prime_nonzero_mod_p {p l : ℕ} [Fact p.Prime] (hl : l.Prime) (ring_equiv_mul_div_identity : l ≠ p) :
    (l : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  exact ring_equiv_mul_div_identity ((Nat.prime_dvd_prime_iff_eq Fact.out hl).1 h).symm

private theorem theorem_matrix_vector_nonzero_mod_p {p l : ℕ} [Fact p.Prime] (hl : l.Prime) (ring_equiv_mul_div_identity : l ≠ p)
    {a : Fin 2 → ZMod p} (ha : a ≠ 0) :
    ((congruence_matrix_family l none).map ((↑) : ℤ → ZMod p)).mulVec a ≠ 0 := by
  intro h
  apply ha
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [congruence_matrix_family, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  have hl' := theorem_distinct_prime_nonzero_mod_p (p := p) hl ring_equiv_mul_div_identity
  funext i
  fin_cases i
  · simpa [hl'] using h0
  · simpa using h1

private theorem theorem_polynomial_identity_mod_p (hE : existence_of_beta_sequence_valuation_height_bounds_5) (k : Fin 3) (p l : ℕ)
    [Fact p.Prime] (hl : l.Prime) (ring_equiv_mul_div_identity : l ≠ p) :
    all_coeffs_qexp_in_subgroup p (teichmuller_ring p).toAddSubgroup fun τ =>
      MvPolynomial.X none - ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0),
          MvPolynomial.X (some a) * MvPolynomial.C (scaled_eisenstein_series_component k p
            (((congruence_matrix_family l none).map ((↑) : ℤ → ZMod p)).mulVec a) (farey_transform l none τ)) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  refine (variable_polynomial_has_qexp_in_subgroup _).sub_2 (all_coeffs_qexp_in_subgroup.eval_finset_sum_valuation_height_bounds_5 _ fun a ha => ?_)
  have ha : a ≠ 0 := (Finset.mem_filter.1 ha).2
  exact all_coeffs_qexp_in_subgroup.mul hp (fun x hx y hy => (teichmuller_ring p).mul_mem hx hy)
    (variable_polynomial_has_qexp_in_subgroup _) (constant_polynomial_preserves_qexp_subgroup ((theorem_nonzero_linear_combination_mod_p hE k p
      (theorem_matrix_vector_nonzero_mod_p hl ring_equiv_mul_div_identity ha)).scaling_preserves_modular_form hl.pos))

private theorem frobenius_polynomial_identity (hE : existence_of_beta_sequence_valuation_height_bounds_5) (k : Fin 3) (p l : ℕ)
    [Fact p.Prime] (hl : l.Prime) (ring_equiv_mul_div_identity : l ≠ p) :
    all_coeffs_qexp_in_subgroup p (teichmuller_ring p).toAddSubgroup fun τ =>
      MvPolynomial.X none ^ l - ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0),
          MvPolynomial.X (some a) ^ l * MvPolynomial.C (scaled_eisenstein_series_component k p ((l : ZMod p) • a) τ) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  refine ((variable_polynomial_has_qexp_in_subgroup _).pow hp l).sub_2 (all_coeffs_qexp_in_subgroup.eval_finset_sum_valuation_height_bounds_5 _ fun a ha => ?_)
  have ha : a ≠ 0 := (Finset.mem_filter.1 ha).2
  exact all_coeffs_qexp_in_subgroup.mul hp (fun x hx y hy => (teichmuller_ring p).mul_mem hx hy)
    ((variable_polynomial_has_qexp_in_subgroup _).pow hp l)
    (constant_polynomial_preserves_qexp_subgroup (theorem_nonzero_linear_combination_mod_p hE k p
      (smul_ne_zero (theorem_distinct_prime_nonzero_mod_p hl ring_equiv_mul_div_identity) ha)))

private theorem frobenius_polynomial_consequence (hW : theta_modular_covariance) (hE : existence_of_beta_sequence_valuation_height_bounds_5) (hG : galois_compatibility_of_beta_valuation_height_bounds_5)
    (k : Fin 3) (p l : ℕ) [Fact p.Prime] (hl : l.Prime) (ring_equiv_mul_div_identity : l ≠ p) :
    all_coeffs_qexp_in_subgroup p (scalar_mul_add_subgroup (teichmuller_ring p) l) fun τ => modular_polynomial_product k p l τ := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hI : ∀ x ∈ teichmuller_ring p, ∀ y ∈ scalar_mul_add_subgroup (teichmuller_ring p) l,
      x * y ∈ scalar_mul_add_subgroup (teichmuller_ring p) l := fun x hx y hy => mul_mem_l_th_power_set hx hy
  have key := ((multivariate_polynomial_identity_mod_p hE hG k p l hl ring_equiv_mul_div_identity).mul' hp hI
    (frobenius_polynomial_identity hE k p l hl ring_equiv_mul_div_identity)).add
    ((theorem_polynomial_identity_mod_p hE k p l hl ring_equiv_mul_div_identity).mul hp hI
      (modular_polynomial_construction hW hE hG k p l hl ring_equiv_mul_div_identity))
  convert key using 2 with τ
  simp only [modular_polynomial_product, Fintype.prod_option, scaled_eisenstein_series_component]
  ring

theorem main_modular_representation_result (hW : theta_modular_covariance) (hE : existence_of_beta_sequence_valuation_height_bounds_5) (hG : galois_compatibility_of_beta_valuation_height_bounds_5) :
    sl2z_action_and_coefficient_expansion := by
  intro k p l _ hl h_log_bound_25
  have ring_equiv_mul_div_identity : l ≠ p := by
    rintro rfl
    exact h_log_bound_25 (dvd_mul_left l 6)
  refine ⟨mvPolynomial_rename_under_sl2z hW k p l hl, fun m g => ?_⟩
  have det_bound_divisibility : (g.1.map ((↑) : ℤ → ZMod p)).det ≠ 0 := by
    rw [show (g.1.map ((↑) : ℤ → ZMod p)).det = 1 from
      (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g).2]
    exact one_ne_zero
  have hinj : Function.Injective
      (Option.map ((g.1.map ((↑) : ℤ → ZMod p)).mulVec ·)) :=
    Option.map_injective (Matrix.mulVec_injective_of_det_ne_zero det_bound_divisibility)
  have h := (frobenius_polynomial_consequence hW hE hG k p l hl ring_equiv_mul_div_identity).rename hinj m
  obtain ⟨A, β, hβ, exp_nilpotent_intertiner⟩ := h
  refine ⟨A, β, fun n => hβ n, ?_⟩
  simpa only [mvPolynomial_rename_under_sl2z hW k p l hl] using exp_nilpotent_intertiner

end valuation_height_bounds_3
