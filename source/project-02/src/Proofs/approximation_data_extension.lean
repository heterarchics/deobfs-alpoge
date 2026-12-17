module
public import Proofs.variable_index_expansion
public import Proofs.algebraic_group_decomposition

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivations_and_power_series_independence
open NumberField Height Module MvPolynomial

namespace algebraic_independence_bounding
open bounded_height_framework.V.algebraic_independence_bounding

variable {r : ℕ} {B : Finset (Fin (r + 1))}

def eval_scaled_polynomial_at_ratios {k : Type} [Field k] (θ : k) (qs : MvPolynomial (Option (Fin (r + 1))) ℤ) (e : ℕ)
    {F : Type} [Field F] [Algebra k F] (z : Fin (r + 1) → F) (o : Fin (r + 1)) :
    variable_index_type_extension_existence_and_growth_bounds r B → F :=
  quotient_mk_xb_eq_one_and_sigma_vanishes (algebraMap k F θ) (fun l => z l / z o) e
    (aeval (fun l => z l / z o) (eval_poly_ring_hom θ qs))

structure approximation_data_structure_extension_existence_and_growth_bounds (G : ℕ → ℕ) {k : Type} [Field k] [NumberField k] (θ : k) {ι : Type}
    (ρ : ι → MvPolynomial (Fin (r + 1)) k) (μ : MvPolynomial Unit ℤ)
    (qs : MvPolynomial (Option (Fin (r + 1))) ℤ) (e : ℕ) {F : Type} [Field F] [Algebra k F]
    (z : Fin (r + 1) → F) (o : Fin (r + 1)) (B : Finset (Fin (r + 1))) (m₀ : ℕ) : Type 1 where
  Z : number_field_data_structure_derivations_and_power_series_independence k r
  order_unfold : Z.o = o
  T : Finset (variable_index_type_extension_existence_and_growth_bounds r B)
  poly_ring : variable_index_type_extension_existence_and_growth_bounds r B → MvPolynomial (variable_index_type_extension_existence_and_growth_bounds r B) ℤ
  m : ℕ
  kappa_m_bounded : m ≤ (bound_via_function (iterate_sixteen G))^[Fintype.card (variable_index_type_extension_existence_and_growth_bounds r B)] m₀
  main_hypothesis_basic_bounds : m₀ ≤ m
  t_subset_vars : T ⊆ linear_vars_excluding o
  keep : ∀ i ∉ linear_vars_excluding o, poly_ring i = system_polynomials_extension_existence_and_growth_bounds μ qs e o i
  etale : jacobian_nondegeneracy_algebraic_independence_bounding T poly_ring (eval_scaled_polynomial_at_ratios θ qs e z o)
  bounded : ∀ i ∉ T, bounded_height_number_field_structure m (poly_ring i)
  not_bounded_dependence : ¬ bounded_algebraic_dependence (iterate_sixteen G m) fun t : T => eval_scaled_polynomial_at_ratios (B := B) θ qs e z o t.1
  w : variable_index_type_extension_existence_and_growth_bounds r B → Z.K
  w_eq_zeta : ∀ l, w (variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image l) = Z.ξ l
  sq_norm_eq : w variable_index_type_extension_existence_and_growth_bounds.root_element = algebraMap k Z.K θ
  spec : zero_preserving_map w (eval_scaled_polynomial_at_ratios θ qs e z o)
  rel : ∀ i ∉ T, aeval w (poly_ring i) = 0
  indep : AlgebraicIndependent ℚ fun t : T => w t
  free : Fin Z.n ≃ T
  dual : ∀ s t, Z.D s (w (free t)) = if s = t then 1 else 0
  size : ∀ i, bounded_dependence_with_constant (G m) (fun t : T => w t) (w i)
  eqns : ∀ i, aeval Z.ξ (ρ i) = 0
  points : ∀ 𝒢 : Finset Z.K, Field.uniform_measure_bound (G^[12] m) (fun t : T => w t) 𝒢 →
    ∃ φ : bounded_height_framework.V.pointed_stalk_hom Z.K F,
      Z.valuation_compatibility_condition_derivation_basis_and_jacobian 𝒢 z φ ∧ ∀ i, w i ∈ φ.A ∧ φ.val (w i) = eval_scaled_polynomial_at_ratios θ qs e z o i

section Relations
variable {G : ℕ → ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {μ : MvPolynomial Unit ℤ}
  {qs : MvPolynomial (Option (Fin (r + 1))) ℤ} {e : ℕ} {F : Type} [Field F] [Algebra k F]
  {z : Fin (r + 1) → F} {o : Fin (r + 1)} {m₀ : ℕ} (group_action_orbit_separation : approximation_data_structure_extension_existence_and_growth_bounds G θ ρ μ qs e z o B m₀)

theorem approximation_data_structure_extension_existence_and_growth_bounds.relation_vanishes_at_non_special_index {i : variable_index_type_extension_existence_and_growth_bounds r B} (hi : i ∉ linear_vars_excluding o) :
    aeval group_action_orbit_separation.w (system_polynomials_extension_existence_and_growth_bounds μ qs e o i) = 0 := by
  rw [← group_action_orbit_separation.keep i hi]
  exact group_action_orbit_separation.rel i fun h => hi (group_action_orbit_separation.t_subset_vars h)

theorem approximation_data_structure_extension_existence_and_growth_bounds.shift_multiplication_identity (l : Fin (r + 1)) (b : B) :
    group_action_orbit_separation.w (variable_index_type_extension_existence_and_growth_bounds.derivation_quotient_rule_derivation_quotient_extension l b) * group_action_orbit_separation.Z.ξ b = group_action_orbit_separation.Z.ξ l := by
  have h := group_action_orbit_separation.relation_vanishes_at_non_special_index (i := variable_index_type_extension_existence_and_growth_bounds.derivation_quotient_rule_derivation_quotient_extension l b)
    (by simp [linear_vars_excluding, variable_index_type_extension_existence_and_growth_bounds.derivation_quotient_rule_derivation_quotient_extension, variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image])
  simp only [system_polynomials_extension_existence_and_growth_bounds, variable_index_type_extension_existence_and_growth_bounds.derivation_quotient_rule_derivation_quotient_extension, map_sub, map_mul, aeval_X] at h
  rw [← group_action_orbit_separation.w_eq_zeta, ← group_action_orbit_separation.w_eq_zeta]
  exact sub_eq_zero.mp h

theorem approximation_data_structure_extension_existence_and_growth_bounds.shift_additive_identity (l : Fin (r + 1)) (b : B) :
    group_action_orbit_separation.w (variable_index_type_extension_existence_and_growth_bounds.shift l b) = 1 + group_action_orbit_separation.w (variable_index_type_extension_existence_and_growth_bounds.derivation_quotient_rule_derivation_quotient_extension l b) := by
  have h := group_action_orbit_separation.relation_vanishes_at_non_special_index (i := variable_index_type_extension_existence_and_growth_bounds.shift l b)
    (by simp [linear_vars_excluding, variable_index_type_extension_existence_and_growth_bounds.shift, variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image])
  simp only [system_polynomials_extension_existence_and_growth_bounds, variable_index_type_extension_existence_and_growth_bounds.shift, map_sub, map_one, aeval_X] at h
  rw [sub_sub, sub_eq_zero] at h
  exact h

theorem approximation_data_structure_extension_existence_and_growth_bounds.power_evaluation_identity (b : B) :
    group_action_orbit_separation.w (variable_index_type_extension_existence_and_growth_bounds.variable_index_exponent b) * group_action_orbit_separation.Z.ξ b ^ e = aeval group_action_orbit_separation.Z.ξ (eval_poly_ring_hom θ qs) := by
  have h := group_action_orbit_separation.relation_vanishes_at_non_special_index (i := variable_index_type_extension_existence_and_growth_bounds.variable_index_exponent b)
    (by simp [linear_vars_excluding, variable_index_type_extension_existence_and_growth_bounds.variable_index_exponent, variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image])
  simp only [system_polynomials_extension_existence_and_growth_bounds, variable_index_type_extension_existence_and_growth_bounds.variable_index_exponent, map_sub, map_mul, map_pow, aeval_X] at h
  rw [sub_eq_zero, aeval_rename_commutes_extension_existence_and_growth_bounds, group_action_orbit_separation.sq_norm_eq] at h
  simp only [group_action_orbit_separation.w_eq_zeta] at h
  rw [aeval_option_map]
  exact h

theorem approximation_data_structure_extension_existence_and_growth_bounds.special_coordinate_equals_one : group_action_orbit_separation.Z.ξ o = 1 :=
  (congrArg group_action_orbit_separation.Z.ξ group_action_orbit_separation.order_unfold).symm.trans group_action_orbit_separation.Z.one

theorem approximation_data_structure_extension_existence_and_growth_bounds.xi_nonzero (b : B) : group_action_orbit_separation.Z.ξ b ≠ 0 := by
  have h := group_action_orbit_separation.shift_multiplication_identity o b
  rw [group_action_orbit_separation.special_coordinate_equals_one] at h
  exact right_ne_zero_of_mul_eq_one h

theorem approximation_data_structure_extension_existence_and_growth_bounds.card_fintype_le_r : Fintype.card group_action_orbit_separation.T ≤ r := by
  rw [Fintype.card_coe]
  refine (Finset.card_le_card group_action_orbit_separation.t_subset_vars).trans (Finset.card_image_le.trans ?_)
  simp

theorem approximation_data_structure_extension_existence_and_growth_bounds.n_le_g : group_action_orbit_separation.Z.n ≤ r := by
  have h := Fintype.card_congr group_action_orbit_separation.free
  rw [Fintype.card_fin] at h
  exact h ▸ group_action_orbit_separation.card_fintype_le_r

end Relations

end algebraic_independence_bounding

end valuation_height_bounds_3.derivations_and_power_series_independence
