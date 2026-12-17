module

public import Proofs.power_values_separable_poly
public import Proofs.polynomial_squarefree_decomp
public import Proofs.squarefree_divisibility
public import Proofs.square_product_condition
public import Proofs.separable_discriminant

@[expose] public section

namespace valuation_height_bounds_4.algebraic_height_bounds

open Polynomial bounded_height_framework.V.algebraic_independence_bounding

private theorem divisibility_preserved_under_mul {c a b m : ℤ} (h : squarefree_divisibility_condition c m) :
    squarefree_divisibility_condition (c * a * b) m := fun p hp pm_intertwining_2 h_dvd_discr =>
  h p hp pm_intertwining_2 fun hpc => h_dvd_discr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpc _) _)

private theorem separable_comp_linear_separable {K : Type*} [Field K] {g : K[X]} (hg : g.Separable)
    (a : K) {b : K} (hb : b ≠ 0) : (g.comp (C a + C b * X)).Separable := by
  rw [Polynomial.Separable, derivative_comp]
  have h : IsCoprime (g.comp (C a + C b * X)) ((derivative g).comp (C a + C b * X)) :=
    IsCoprime.map hg (compRingHom (C a + C b * X))
  have hu : IsUnit (derivative (C a + C b * X)) := by simpa using hb
  exact ((isCoprime_mul_unit_left_left hu _ _).2 h.symm).symm

private theorem lift_preserves_property_algebraic_height_bounds_2 {G G' : ℕ → ℕ} (hG : Lift G G') (h_defect_zero : nonvanishing_condition_algebraic_height_bounds_2 G) :
    no_rational_square_values_mod_M_algebraic_height_bounds_2 G' := by
  intro r hr f bilinear_form_sub_left hfd hsq
  have h_iso : G r ≤ G' r := hG.le (i := 1) (by simp) (by norm_num)
  have r_in_j : r < G' r := (hG.1.lower_tail_sup r).trans_le h_iso
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by
    rintro rfl
    rw [natDegree_zero] at hfd
    omega
  obtain ⟨c, s, g, hc, hs, hg, rfl⟩ := diophantine_square_bounded_propositions.polynomial_squarefree_decomposition_holds f rational_in_zmultiples_implies_zero
  have hc0 : c ≠ 0 := hc.ne_zero
  have hu : (c : ℚ) * s ^ 2 ≠ 0 := mul_ne_zero (by exact_mod_cast hc0) (pow_ne_zero _ hs)
  have hgd : g.natDegree = r := by
    rwa [natDegree_C_mul hu, natDegree_map_eq_of_injective (RingHom.injective_int _)] at hfd
  have hgs : (g.map (Int.castRingHom ℚ)).Separable := bilinear_form_sub_left.of_mul_right
  have quotient_height (n : ℕ) (hn : n < G' r) : IsSquare (c * g.eval (n : ℤ)) := by
    obtain ⟨y, hy⟩ := hsq n hn
    rw [← Rat.isSquare_intCast_iff]
    refine ⟨y / s, ?_⟩
    rw [eval_mul, eval_C, ← Int.cast_natCast, eval_intCast_map, eq_intCast] at hy
    push_cast
    field_simp
    linear_combination hy
  have h_basis_ext : c ∣ (r.factorial : ℤ) :=
    diophantine_square_bounded_propositions.squarefree_divisibility_bound_holds r (G' r) c g hc hg hgd.le r_in_j quotient_height
  refine h_defect_zero r g c hg (by omega) hgd.le
    (diophantine_square_bounded_propositions.separable_implies_nonzero_discriminant g (by omega) hgs) hc0 h_basis_ext fun i hi => ?_
  by_cases hgi : g.eval (i : ℤ) = 0
  · exact Or.inl hgi
  · exact Or.inr (divisibility_preserved_under_mul
      (diophantine_square_bounded_propositions.square_product_condition_result c _ hgi (quotient_height i (by omega))))

theorem consequence_pair_3_holds : consequence_pair_3 := by
  intro G G' hG h_defect_zero
  have hsq := lift_preserves_property_algebraic_height_bounds_2 hG h_defect_zero
  refine ⟨hsq, fun g hg total_coeff_degree a b hb complex_sign_to_zmod2 => hsq 3 (by norm_num) _ (separable_comp_linear_separable hg a hb)
    ?_ fun i hi => by simpa [eval_comp] using complex_sign_to_zmod2 i hi⟩
  rw [natDegree_comp, total_coeff_degree, mul_eq_left₀ (by norm_num)]
  compute_degree!

end valuation_height_bounds_4.algebraic_height_bounds
