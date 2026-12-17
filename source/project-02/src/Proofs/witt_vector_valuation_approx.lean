import Proofs.integral_closure_kernel

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.derivation_valuation_approximation
open valuation_derivation_degree.V IsLocalRing Polynomial IntermediateField Module valuation_approximation_integral_closure
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [transcendence_cone_data K L] {R : Subring K}
  {f z : L} {G : K[X][Y]} (E : monic_kernel_generator_structure f z R G)
include E

theorem punctured_nhdb_image_power : aevalAeval f z G = 0 := (E.ker G).2 dvd_rfl

theorem derivation_quotient_rule_derivation_quotient_extension {p : K[X][Y]} (hp : p ∈ subring_polynomial_lift R) (h : aevalAeval f z p = 0) : ∃ q ∈ subring_polynomial_lift R, p = G * q := by
  obtain ⟨q, rfl⟩ := (E.ker p).1 h
  exact ⟨q, xi_ratio_in_extended_set E.mem E.monic hp, rfl⟩

theorem derivative_G_nonzero_derivation_valuation_approximation (hf : Transcendental K f) : aevalAeval f z (derivative G) ≠ 0 := fun e => by
  have := transcendental_finite_dimensional_valuation_derivation_degree hf
  have n : G.natDegree ≠ 0 := E.degree ▸ finrank_pos.ne'
  exact n (derivative_eq_zero.1
    (eq_zero_of_dvd_of_natDegree_lt ((E.ker _).1 e) (natDegree_derivative_lt n)))

theorem G_generates_ideal : monic_kernel_generator_structure f z ⊤ G := ⟨mem_subring_polynomial_lift_iff.2 fun _ _ => trivial, E.monic, E.degree, E.ker, E.top⟩

section
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) (hA : ∀ y ∈ gen R {f, z}, v y ≤ 1)
  {s w r : L} {a c : K}
include hA

omit E in
theorem small {x : L} (h : v x < 1) {p : K[X][Y]} (hp : p ∈ subring_polynomial_lift R) : v (x * aevalAeval f z p) < 1 := by
  rw [map_mul]; exact mul_lt_one_of_lt_of_le h (hA _ (val_poly_in_subring hp))

theorem valuation_aeval_vG_equals_one (hs : s ∈ gen R {f, z}) (hw : w ∈ gen R {f, z}) (ha : a ∈ R) (hc : c ∈ R) (u : v s = 1)
    (h1 : v (f - algebraMap K L a) < 1) (h2 : v (z - algebraMap K L c) < 1)
    (e : s * (f - algebraMap K L a) = (z - algebraMap K L c) * w) : v (aevalAeval f z (derivative_monomial_map G)) = 1 := by
  replace hs := exists_scalar_in_valuation_submodule hs
  obtain ⟨s, hs, rfl⟩ := hs
  replace hw := exists_scalar_in_valuation_submodule hw
  obtain ⟨w, hw, rfl⟩ := hw
  obtain ⟨q, hq, k⟩ := derivation_quotient_rule_derivation_quotient_extension E (sub_mem (mul_mem hs (sub_mem proj_X_in_away_one (constant_polynomial_integral ha)))
    (mul_mem (sub_mem polynomial_Y_integral (constant_polynomial_integral hc)) hw))
    (by simpa only [map_sub, map_mul, aevalAeval_C, aevalAeval_Y, aeval_X, aeval_C, sub_eq_zero] using e)
  replace k := congrArg (fun p => aevalAeval f z (derivative_monomial_map p)) k
  simp only [partial_derivative_sub_valuation_approximation_integral_closure, partial_derivative_mul_valuation_approximation_integral_closure, partial_derivative_const_valuation_approximation_integral_closure, partial_derivative_Y, map_sub, map_mul, map_add, aevalAeval_C, aevalAeval_Y, aeval_X, aeval_C,
    derivative_X, derivative_C, map_one, map_zero, punctured_nhdb_image_power E] at k
  refine (hA _ (val_poly_in_subring (partial_derivative_preserves_lifted_subring E.mem))).antisymm (not_lt.1 fun l => u.not_lt ?_)
  convert v.map_add_lt (v.map_sub_lt (small v hA l hq) (small v hA h1 (partial_derivative_preserves_lifted_subring hs))) (small v hA h2 (partial_derivative_preserves_lifted_subring hw)) using 2
  linear_combination k

theorem valuation_derivative_G_equals_one (hs : s ∈ gen R {f, z}) (hw : w ∈ gen R {f, z}) (ha : a ∈ R) (hc : c ∈ R) (u : v s = 1)
    (h1 : v (f - algebraMap K L a) < 1) (h2 : v (z - algebraMap K L c) < 1)
    (e : s * (z - algebraMap K L c) = (f - algebraMap K L a) * w) : v (aevalAeval f z (derivative G)) = 1 := by
  replace hs := exists_scalar_in_valuation_submodule hs
  obtain ⟨s, hs, rfl⟩ := hs
  replace hw := exists_scalar_in_valuation_submodule hw
  obtain ⟨w, hw, rfl⟩ := hw
  obtain ⟨q, hq, k⟩ := derivation_quotient_rule_derivation_quotient_extension E (sub_mem (mul_mem hs (sub_mem polynomial_Y_integral (constant_polynomial_integral hc)))
    (mul_mem (sub_mem proj_X_in_away_one (constant_polynomial_integral ha)) hw))
    (by simpa only [map_sub, map_mul, aevalAeval_C, aevalAeval_Y, aeval_X, aeval_C, sub_eq_zero] using e)
  replace k := congrArg (fun p => aevalAeval f z (derivative p)) k
  simp only [derivative_mul, map_sub, map_mul, map_add, aevalAeval_C, aevalAeval_Y, aeval_X, aeval_C,
    derivative_X, derivative_C, map_one, map_zero, punctured_nhdb_image_power E] at k
  refine (hA _ (val_poly_in_subring (derivative_preserves_lifted_subring E.mem))).antisymm (not_lt.1 fun l => u.not_lt ?_)
  convert v.map_add_lt (v.map_sub_lt (small v hA l hq) (small v hA h2 (derivative_preserves_lifted_subring hs))) (small v hA h1 (derivative_preserves_lifted_subring hw)) using 2
  linear_combination k

theorem valuation_second_derivative_G_equals_one (hs : s ∈ gen R {f, z}) (hw : w ∈ gen R {f, z}) (hr : r ∈ gen R {f, z}) (ha : a ∈ R) (hc : c ∈ R)
    (u : v (2 * s) = 1) (h1 : v (f - algebraMap K L a) < 1) (h2 : v z < 1) (h3 : v (algebraMap K L c) < 1)
    (e : s * z * z = (f - algebraMap K L a) * w + algebraMap K L c * r) (h4 : v (aevalAeval f z (derivative G)) < 1) :
    v (aevalAeval f z (derivative (derivative G))) = 1 := by
  replace hs := exists_scalar_in_valuation_submodule hs
  obtain ⟨s, hs, rfl⟩ := hs
  replace hw := exists_scalar_in_valuation_submodule hw
  obtain ⟨w, hw, rfl⟩ := hw
  replace hr := exists_scalar_in_valuation_submodule hr
  obtain ⟨r, hr, rfl⟩ := hr
  obtain ⟨q, hq, k⟩ := derivation_quotient_rule_derivation_quotient_extension E (sub_mem (mul_mem (mul_mem hs polynomial_Y_integral) polynomial_Y_integral)
    (add_mem (mul_mem (sub_mem proj_X_in_away_one (constant_polynomial_integral ha)) hw) (mul_mem (constant_polynomial_integral hc) hr)))
    (by simpa only [map_sub, map_mul, map_add, aevalAeval_C, aevalAeval_Y, aeval_X, aeval_C, sub_eq_zero] using e)
  replace k := congrArg (fun p => aevalAeval f z (derivative (derivative p))) k
  simp only [derivative_mul, map_sub, map_mul, map_add, aevalAeval_C, aevalAeval_Y, aeval_X, aeval_C,
    derivative_X, derivative_C, derivative_one, map_one, map_zero, punctured_nhdb_image_power E] at k
  refine (hA _ (val_poly_in_subring (derivative_preserves_lifted_subring (derivative_preserves_lifted_subring E.mem)))).antisymm (not_lt.1 fun l => u.not_lt ?_)
  convert v.map_sub_lt (v.map_add_lt (v.map_add_lt (small v hA l hq) (small v hA h4 (add_mem (derivative_preserves_lifted_subring hq) (derivative_preserves_lifted_subring hq))))
    (v.map_add_lt (small v hA h1 (derivative_preserves_lifted_subring (derivative_preserves_lifted_subring hw))) (small v hA h3 (derivative_preserves_lifted_subring (derivative_preserves_lifted_subring hr)))))
    (small v hA h2 (add_mem (mul_mem (derivative_preserves_lifted_subring (derivative_preserves_lifted_subring hs)) polynomial_Y_integral) (nsmul_mem (derivative_preserves_lifted_subring hs) 4))) using 2
  simp only [map_add, map_mul, map_natCast, aevalAeval_Y, nsmul_eq_mul]
  push_cast
  linear_combination k

end

theorem lifted_polynomial (hf : Transcendental K f) (d : Derivation K L L) (P : place_type_measure_minkowski_constructions K L) (h1 : P.1 f ≤ 1) (h2 : P.1 z ≤ 1)
    (h : ∀ x, P.1 x ≤ 1 → ∃ s ∈ gen (⊤ : Subring K) {f, z}, P.1 s = 1 ∧ s * x ∈ gen (⊤ : Subring K) {f, z}) :
    P.1 (d f / aevalAeval f z (derivative G)) = P.1 (d P.u) := by
  replace E := G_generates_ideal E
  have hA : ∀ y ∈ gen (⊤ : Subring K) {f, z}, P.1 y ≤ 1 := (gen_le_iff (C := P.1.valuationSubring.toSubring)).2
    ⟨fun a _ => valuation_unit_bound_valuation_derivation_degree P a, by rintro _ (rfl | rfl); exacts [h1, h2]⟩
  have n := derivative_G_nonzero_derivation_valuation_approximation E hf
  have k := chain_property (f := f) (z := z) d G
  rw [punctured_nhdb_image_power E, map_zero] at k
  set θ := d f / aevalAeval f z (derivative G)
  have e1 : d f = aevalAeval f z (derivative G) * θ := (mul_div_cancel₀ _ n).symm
  have e2 : d z = -(aevalAeval f z (derivative_monomial_map G) * θ) := mul_left_cancel₀ n (by rw [e1] at k; linear_combination -k)
  have le (y) (hy : y ∈ gen (⊤ : Subring K) {f, z}) : P.1 (d y) ≤ P.1 θ := by
    obtain ⟨p, hp, rfl⟩ := exists_scalar_in_valuation_submodule hy
    have : d (aevalAeval f z p) = aevalAeval f z (derivative_monomial_map p * derivative G - derivative p * derivative_monomial_map G) * θ := by
      rw [chain_property, e1, e2, map_sub, map_mul, map_mul]; ring
    rw [this, map_mul]
    exact mul_le_of_le_one_left' (hA _ (val_poly_in_subring (mem_subring_polynomial_lift_iff.2 fun _ _ => trivial)))
  refine le_antisymm ?_ ?_
  · have t1 := P.valuation_sub_algebra_map_lt_one h1
    have t2 := P.valuation_sub_algebra_map_lt_one h2
    have t0 : f - algebraMap K L (P.ev f) ≠ 0 := fun e => transcendental_iff_not_in_range.1 hf ⟨_, (sub_eq_zero.1 e).symm⟩
    rcases le_total (P.1 (z - algebraMap K L (P.ev z))) (P.1 (f - algebraMap K L (P.ev f))) with l | l
    · obtain ⟨s, s1, s2, main_theorem_chain_2_main_implication_chains⟩ := h (_ / _) ((map_div₀ _ _ _).trans_le (div_le_one_of_le₀ l zero_le))
      have := derivation_val_bound_by_generator d P h1
      rwa [e1, map_mul, valuation_derivative_G_equals_one E P.1 hA s1 main_theorem_chain_2_main_implication_chains trivial trivial s2 t1 t2 (by field_simp), one_mul] at this
    · have t0 : z - algebraMap K L (P.ev z) ≠ 0 := fun e => t0 (by simpa [e] using l)
      obtain ⟨s, s1, s2, main_theorem_chain_2_main_implication_chains⟩ := h (_ / _) ((map_div₀ _ _ _).trans_le (div_le_one_of_le₀ l zero_le))
      have := derivation_val_bound_by_generator d P h2
      rwa [e2, Valuation.map_neg, map_mul, valuation_aeval_vG_equals_one E P.1 hA s1 main_theorem_chain_2_main_implication_chains trivial trivial s2 t1 t2 (by field_simp),
        one_mul] at this
  · obtain ⟨s, s1, s2, main_theorem_chain_2_main_implication_chains⟩ := h P.u (valuation_unit_strictly_less_than_one P).le
    have : s * d P.u = d (s * P.u) - P.u * d s := by simp
    rw [show P.1 (d P.u) = P.1 (s * d P.u) by rw [map_mul, s2, one_mul], this]
    refine P.1.map_sub_le (le _ main_theorem_chain_2_main_implication_chains) ?_
    rw [map_mul]
    exact (mul_le_of_le_one_left' (valuation_unit_strictly_less_than_one P).le).trans (le _ s1)

omit E in
theorem height_one_valuation_one {d : Derivation K L L} (hd : d ≠ 0) (P : place_type_measure_minkowski_constructions K L) {y : L} (h : P.1 y < 1) :
    P.to_fin_conversion y = 1 ↔ P.1 (d y) = P.1 (d P.u) := by
  refine ⟨fun e => (derivation_of_unit_nonzero_val hd P e).2, fun e => ?_⟩
  have l := valuation_division_by_unit_bound P h
  have n : 0 < P.1 (d P.u) := by simpa [zero_lt_iff] using (derivation_of_unit_nonzero_val hd P P.valuation_uniformizer_properties.2.1).1
  obtain ⟨w, rfl⟩ : ∃ w, y = P.u * w := ⟨_, (mul_div_cancel₀ _ (valuation_unit_nonzero_valuation_derivation_degree_3 P)).symm⟩
  rw [mul_div_cancel_left₀ _ (valuation_unit_nonzero_valuation_derivation_degree_3 P)] at l
  rcases l.eq_or_lt with l' | l'
  · rw [place_type_measure_minkowski_constructions.to_fin_conversion, map_mul, l', mul_one]; exact P.valuation_uniformizer_properties.2.1
  · refine (e.not_lt ?_).elim
    rw [d.leibniz, smul_eq_mul, smul_eq_mul]
    refine P.1.map_add_lt ?_ ?_ <;> rw [map_mul]
    · exact (mul_le_mul_right (derivation_val_bound_by_generator d P l) _).trans_lt (mul_lt_of_lt_one_left n (valuation_unit_strictly_less_than_one P))
    · exact mul_lt_of_lt_one_left n l'

end bounded_height_framework.filter_structure_shift_lift_convexity.derivation_valuation_approximation
