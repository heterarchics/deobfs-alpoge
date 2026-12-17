import Proofs.witt_vector_convergence
import Proofs.teichmuller_product_witt
import Proofs.periodic_norm_bound

open Filter
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open bounded_height_framework.algebraic_number_theory_minkowski entropy_decomposition_determinant entropy_decomposition_determinant.normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller entropy_decomposition_determinant.module_map_teichmuller.equivariant_zeta_structure
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow)

variable {p : ℕ} [Fact p.Prime]

private theorem valuation_shift_identity_witt_vector_fundamentals (D e : ℕ) (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : inverse_iterate_frobenius (D + e) t ^ p ^ e = inverse_iterate_frobenius D t := by
  apply (iterateFrobeniusEquiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p D).injective
  conv_rhs => rw [inverse_iterate_frobenius, RingEquiv.apply_symm_apply,
    ← (iterateFrobeniusEquiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p (D + e)).apply_symm_apply t]
  simp only [inverse_iterate_frobenius, iterateFrobeniusEquiv_apply, iterateFrobenius_def, ← pow_mul, ← pow_add, add_comm e D]

private theorem valuation_shift_additive (D e : ℕ) (a : ℝ) :
    floor_scaled_power_filtration_pair_tov_chain p (D + e) (a + 1 / (p : ℝ) ^ D) = floor_scaled_power_filtration_pair_tov_chain p (D + e) a + ((p ^ e : ℕ) : ℤ) := by
  have hq : (p : ℝ) ^ D ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  unfold floor_scaled_power_filtration_pair_tov_chain
  rw [← Int.floor_add_natCast]
  congr 1
  rw [pow_add]
  push_cast
  field_simp

private def unit_approximation_property {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (N : filtration_pair M) (p D : ℕ) (u : (weighted_family M)ˣ) : Prop :=
  ∃ φ : ℝ → Kˣ, countably_valued_measurable φ ∧ approx_condition_B p D φ ∧ u.1 = N.over_of_apply fun a => (φ a : K)

section Periodic
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {N : filtration_pair M} {D : ℕ}

omit [Fact p.Prime] in
private theorem unit_approximation_property.analytic_family_inv {u : (weighted_family M)ˣ} (h : unit_approximation_property N p D u) : unit_approximation_property N p D u⁻¹ := by
  obtain ⟨φ, hs, hper, hu⟩ := h
  refine ⟨fun a => (φ a)⁻¹, hs.map _, fun a => by simp only [hper a], Units.inv_eq_of_mul_eq_one_right ?_⟩
  beta_reduce
  rw [hu, filtration_pair.over_of_apply, filtration_pair.over_of_apply, ← simple_func_integral_mul (hs.map Units.val) (hs.map fun x : Kˣ => ((x⁻¹ : Kˣ) : K)),
    ← simple_func_integral_one (C := N.canonical_chain)]
  congr 1
  funext a
  simp

omit [Fact p.Prime] in
private theorem unit_approximation_property.of_target {u : (weighted_family M)ˣ} (h : unit_approximation_property N p D u) {c : ℝ} {y : M.F} (hy : N.bounded_lattice_approximation p D c y) :
    witt_congruence_pair (units_to_order_iso u • y) y (c / (p : ℝ) ^ D) := by
  obtain ⟨φ, hs, hper, hu⟩ := h
  obtain ⟨ψ, hs', h_periodic, hu'⟩ := unit_approximation_property.analytic_family_inv ⟨φ, hs, hper, hu⟩
  refine unit_action_iff_pair.2 ⟨?_, ?_⟩
  · rw [hu]
    exact hy _ (hs.map _) fun a => by simp only [hper a]
  · rw [hu']
    exact hy _ (hs'.map _) fun a => by simp only [h_periodic a]
end Periodic

section evaluation_continuity_factorization
variable {m : ℕ} {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ)

private theorem tor_inv_mul_tor_pow_eq_cocycle (D e : ℕ) (s : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) :
    unit_approximation_property (X.coordinate_cell 0) p D (((X.coordinate_cell 0).tor p D (s ^ p ^ e))⁻¹ * (X.coordinate_cell 0).tor p (D + e) s) := by
  refine ⟨fun a => s ^ (floor_scaled_power_filtration_pair_tov_chain p (D + e) a - ((p ^ e : ℕ) : ℤ) * floor_scaled_power_filtration_pair_tov_chain p D a),
    ((countably_valued_measurable.simple_func_int_valued (measurable_id.mul_const _).floor).map₂ (countably_valued_measurable.simple_func_int_valued (measurable_id.mul_const _).floor)
      fun k k' : ℤ => s ^ (k - ((p ^ e : ℕ) : ℤ) * k')), fun a => ?_, ?_⟩
  · have h0 := valuation_shift_additive (p := p) D 0 a
    rw [add_zero, pow_zero, Nat.cast_one] at h0
    simp only
    rw [valuation_shift_additive, h0]
    congr 1
    ring
  · rw [Units.val_mul, ← map_inv, filtration_pair.tor_coe, filtration_pair.tor_coe, filtration_pair.over_of_apply, filtration_pair.over_of_apply, ← simple_func_integral_mul]
    · congr 1
      funext a
      simp only [Pi.mul_apply]
      rw [← Units.val_zpow_eq_zpow_val, ← Units.val_zpow_eq_zpow_val, ← Units.val_mul]
      congr 1
      rw [inv_zpow', ← zpow_natCast, ← zpow_mul, ← zpow_add]
      congr 1
      push_cast
      ring
    · exact (countably_valued_measurable.simple_func_int_valued (measurable_id.mul_const _).floor).map _
    · exact (countably_valued_measurable.simple_func_int_valued (measurable_id.mul_const _).floor).map _

private theorem exists_cocycle_conjugation (D e : ℕ) (w : finsupp_zmod_p_pow p m) (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : ∃ u : (weighted_family Ω)ˣ, unit_approximation_property (X.coordinate_cell 0) p D u ∧
    X.indicator_nnreal_module_map_teichmuller 0 w (D + e) (inverse_iterate_frobenius (D + e) t) = units_to_order_iso u⁻¹ * X.indicator_nnreal_module_map_teichmuller 0 w D (inverse_iterate_frobenius D t) * units_to_order_iso u := by
  by_cases ht : inverse_iterate_frobenius (D + e) t = 0
  · have ht' : inverse_iterate_frobenius D t = 0 := by rw [← valuation_shift_identity_witt_vector_fundamentals D e, ht, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
    refine ⟨1, ⟨fun _ => 1, countably_valued_measurable.const _, fun _ => rfl, ?_⟩, ?_⟩
    · simp only [Units.val_one]
      exact (simple_func_integral_one (C := (X.coordinate_cell 0).canonical_chain)).symm
    · rw [ht, ht', conjugation_element_zero_t, conjugation_element_zero_t, inv_one, map_one, one_mul, one_mul]
  · set s := Units.mk0 _ ht
    have hr : inverse_iterate_frobenius D t ≠ 0 := by
      rw [← valuation_shift_identity_witt_vector_fundamentals D e]
      exact pow_ne_zero _ ht
    have hrs : Units.mk0 _ hr = s ^ p ^ e := Units.ext (by simp [s, valuation_shift_identity_witt_vector_fundamentals])
    refine ⟨_, tor_inv_mul_tor_pow_eq_cocycle X D e s, ?_⟩
    simp only [equivariant_zeta_structure.indicator_nnreal_module_map_teichmuller, ht, hr, ↓reduceDIte, hrs, map_mul, map_inv]
    group
    rfl

private theorem prod_decomposition_cons (D : ℕ) (l : finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :
    X.power_2 D (witt_vector_word_truncate D (l :: u)) = X.indicator_nnreal_module_map_teichmuller 0 l.1 D (inverse_iterate_frobenius D l.2) • X.power_2 D (witt_vector_word_truncate D u) := by
  simp only [power_2, prod_X_over_list, witt_vector_word_truncate, List.map_cons, List.prod_cons, mul_smul]

private theorem exists_limit_x (u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :
    ∃ c : ℝ, ∀ᶠ D in atTop, (X.coordinate_cell 0).bounded_lattice_approximation p D c (X.power_2 D (witt_vector_word_truncate D u)) := by
  obtain ⟨c, hc⟩ := X.cofinite_transfer_yields_uniform_bound (u.map fun l => (l.1, fun k : ℕ => inverse_iterate_frobenius k l.2))
  refine ⟨c, hc.mono fun D hD => ?_⟩
  have e : X.bilinear_form_mod_p (u.map fun l => (l.1, fun k : ℕ => inverse_iterate_frobenius k l.2)) D D = X.power_2 D (witt_vector_word_truncate D u) := by
    simp only [bilinear_form_mod_p, indexed_weighted_list_type.at, witt_vector_word_truncate, List.map_map]
    rfl
  exact e ▸ hD D

private theorem holds_witt_vector_fundamentals : witt_vector_word_cauchy X := by
  intro u
  induction u with
  | nil =>
    refine ⟨0, Eventually.of_forall fun D D' _ => ?_⟩
    rw [zero_div]
    exact witt_congruence_pair.Le_refl _ le_rfl
  | cons l u ih =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨c₁, h₁⟩ := exists_limit_x X u
    obtain ⟨c₂, h₂⟩ := exists_limit_x X (l :: u)
    refine ⟨c₂ + 3 * (c₁ + 3 * C), ?_⟩
    filter_upwards [hC, h₁, h₂] with D hC h₁ h₂ D' hD'
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hD'
    obtain ⟨v, boolean_component_weight, hg⟩ := exists_cocycle_conjugation X D e l.1 l.2
    rw [prod_decomposition_cons] at h₂ ⊢
    rw [prod_decomposition_cons, hg, mul_smul, mul_smul]
    have hxy := hC (D + e) hD'
    have n₁ := (boolean_component_weight.of_target (h₁.of_target hxy)).trans hxy.symm
    have n₃ : witt_congruence_pair (X.indicator_nnreal_module_map_teichmuller 0 l.1 D (inverse_iterate_frobenius D l.2) • units_to_order_iso v • X.power_2 (D + e) (witt_vector_word_truncate (D + e) u))
        (X.indicator_nnreal_module_map_teichmuller 0 l.1 D (inverse_iterate_frobenius D l.2) • X.power_2 D (witt_vector_word_truncate D u)) ((c₁ + 3 * C) / (p : ℝ) ^ D) :=
      (n₁.smul _).mono (le_of_eq (by ring))
    have n₄ := boolean_component_weight.analytic_family_inv.of_target (h₂.of_target n₃.symm)
    exact (n₃.symm.trans n₄.symm).mono (le_of_eq (by ring))
end evaluation_continuity_factorization

theorem property_beta_holds : witt_vector_word_cauchy_property := fun _ _ _ _ _ X _ => holds_witt_vector_fundamentals X

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
