import Proofs.valuation_axiom_hierarchy

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_integral_closure
open valuation_derivation_degree.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [Field L] [Algebra K L] {R : Subring K} {f z : L} {p q G : K[X][Y]}

def subring_polynomial_lift (R : Subring K) : Subring K[X][Y] := (mapRingHom (mapRingHom R.subtype)).range

theorem mem_subring_polynomial_lift_iff : p ∈ subring_polynomial_lift R ↔ ∀ i j, (p.coeff i).coeff j ∈ R := by
  refine (lifts_iff_coeff_lifts (f := mapRingHom R.subtype) p).trans (forall_congr' fun i => ?_)
  refine (lifts_iff_coeff_lifts (f := R.subtype) (p.coeff i)).trans (forall_congr' fun j => ?_)
  simp

theorem formal_derivative_coefficient (n : ℕ) : (derivative_monomial_map p).coeff n = derivative (p.coeff n) := by
  rw [derivative_monomial_map, coeff_sum, Polynomial.sum, Finset.sum_eq_single n]
  · simp
  · intro m _ h; simp [coeff_monomial, h]
  · intro h; simp [notMem_support_iff.1 h]

theorem partial_derivative_add_valuation_approximation_integral_closure : derivative_monomial_map (p + q) = derivative_monomial_map p + derivative_monomial_map q := by ext1; simp [formal_derivative_coefficient]

theorem partial_derivative_sub_valuation_approximation_integral_closure : derivative_monomial_map (p - q) = derivative_monomial_map p - derivative_monomial_map q := by ext1; simp [formal_derivative_coefficient]

theorem partial_derivative_mul_valuation_approximation_integral_closure : derivative_monomial_map (p * q) = derivative_monomial_map p * q + p * derivative_monomial_map q := by
  ext1; simp [formal_derivative_coefficient, coeff_mul, Finset.sum_add_distrib]

theorem partial_derivative_const_valuation_approximation_integral_closure (a : K[X]) : derivative_monomial_map (C a) = C (derivative a) := by
  ext1 n; rw [formal_derivative_coefficient, coeff_C, coeff_C]; split_ifs <;> simp

theorem partial_derivative_Y : derivative_monomial_map (Y : K[X][Y]) = 0 := by
  ext1 n; rw [formal_derivative_coefficient, coeff_X]; split_ifs <;> simp

theorem partial_derivative_commutes_with_derivative : derivative (derivative_monomial_map p) = derivative_monomial_map (derivative p) := by
  ext1 n; simp [formal_derivative_coefficient, coeff_derivative]

theorem partial_derivative_preserves_lifted_subring (h : p ∈ subring_polynomial_lift R) : derivative_monomial_map p ∈ subring_polynomial_lift R := mem_subring_polynomial_lift_iff.2 fun i j => by
  rw [formal_derivative_coefficient, coeff_derivative]
  exact mul_mem (mem_subring_polynomial_lift_iff.1 h _ _) (add_mem (natCast_mem _ _) (one_mem _))

theorem derivative_preserves_lifted_subring (h : p ∈ subring_polynomial_lift R) : derivative p ∈ subring_polynomial_lift R := by
  obtain ⟨q, rfl⟩ := h
  exact ⟨derivative q, by simp⟩

theorem mu_in_valuation_subring (h : p ∈ subring_polynomial_lift R) : h_and_x4_coprime p ∈ subring_polynomial_lift R :=
  sub_mem (mul_mem (partial_derivative_preserves_lifted_subring (partial_derivative_preserves_lifted_subring h)) (derivative_preserves_lifted_subring (derivative_preserves_lifted_subring h))) (pow_mem (partial_derivative_preserves_lifted_subring (derivative_preserves_lifted_subring h)) _)

theorem constant_polynomial_integral {a : K} (h : a ∈ R) : (C (C a) : K[X][Y]) ∈ subring_polynomial_lift R := ⟨C (C ⟨a, h⟩), by simp⟩

theorem proj_X_in_away_one : (C X : K[X][Y]) ∈ subring_polynomial_lift R := ⟨C X, by simp⟩

theorem polynomial_Y_integral : (Y : K[X][Y]) ∈ subring_polynomial_lift R := ⟨Y, by simp⟩

theorem xi_ratio_in_extended_set (hG : G ∈ subring_polynomial_lift R) (m : G.Monic) (h : G * q ∈ subring_polynomial_lift R) : q ∈ subring_polynomial_lift R := by
  obtain ⟨G', rfl⟩ := hG
  obtain ⟨p', e⟩ := h
  have m' : G'.Monic := (map_injective _ R.subtype_injective).monic_map_iff.2 m
  refine ⟨p' /ₘ G', ?_⟩
  simp only [coe_mapRingHom] at e m ⊢
  rw [map_divByMonic _ m', e, mul_divByMonic_cancel_left _ m]

theorem val_poly_in_subring (h : p ∈ subring_polynomial_lift R) : aevalAeval f z p ∈ gen R {f, z} := by
  obtain ⟨q, rfl⟩ := h
  induction q using Polynomial.induction_on with
  | C a =>
    induction a using Polynomial.induction_on with
    | C a => simpa using algebra_map_mem_gen a.2
    | add a b ha hb => simpa using add_mem ha hb
    | monomial n a ih => simpa using mul_mem (algebra_map_mem_gen a.2) (pow_mem (mem_gen_of_mem_set (by simp)) _)
  | add a b ha hb => simpa using add_mem ha hb
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, map_mul]
    exact mul_mem ih (mem_gen_of_mem_set (by simp))

theorem exists_scalar_in_valuation_submodule {y : L} (h : y ∈ gen R {f, z}) : ∃ p ∈ subring_polynomial_lift R, aevalAeval f z p = y := by
  refine (gen_le_iff (C := (subring_polynomial_lift R).map (aevalAeval f z : K[X][Y] →ₐ[K] L).toRingHom)).2 ⟨fun a ha => ?_, ?_⟩ h
  · exact ⟨_, constant_polynomial_integral ha, by simp⟩
  · rintro _ (rfl | rfl)
    · exact ⟨_, proj_X_in_away_one, by simp⟩
    · exact ⟨_, polynomial_Y_integral, by simp⟩

theorem chain_property (d : Derivation K L L) (p : K[X][Y]) :
    d (aevalAeval f z p) = aevalAeval f z (derivative_monomial_map p) * d f + aevalAeval f z (derivative p) * d z := by
  induction p using Polynomial.induction_on with
  | C a => simp [partial_derivative_const_valuation_approximation_integral_closure]
  | add a b ha hb => simp only [map_add, partial_derivative_add_valuation_approximation_integral_closure, ha, hb]; ring
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, d.leibniz, ih, partial_derivative_mul_valuation_approximation_integral_closure (q := Y), derivative_mul (g := Y), partial_derivative_Y]
    simp only [map_add, map_mul, aevalAeval_Y, smul_eq_mul, derivative_X, map_one, map_zero]
    ring

end bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_integral_closure
