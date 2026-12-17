module
public import Proofs.algebraic_height_bounds_4

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.algebraic_height_bounds

open NumberField Module Polynomial diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding

private def auxiliary_mv_polynomial (B : ℕ) (v : Fin (B + 1) → Finset.Icc (-(B : ℤ)) B) : ℤ[X] :=
  ∑ i : Fin (B + 1), C ((v i : ℤ)) * X ^ (i : ℕ)

private theorem bounded_poly_nat_degree_le_B (B : ℕ) (v : Fin (B + 1) → Finset.Icc (-(B : ℤ)) B) :
    (auxiliary_mv_polynomial B v).natDegree ≤ B :=
  natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp i.2)

private theorem bounded_poly_surjective {B : ℕ} {f : ℤ[X]} (hf : int_poly_bounded_by B f) :
    ∃ v, auxiliary_mv_polynomial B v = f := by
  obtain ⟨total_coeff_degree, hcoeff⟩ := hf
  refine ⟨fun i => ⟨f.coeff i, Finset.mem_Icc.mpr (abs_le.mp (hcoeff i))⟩, ?_⟩
  rw [auxiliary_mv_polynomial]
  conv_rhs =>
    rw [as_sum_range' f (B + 1) (Nat.lt_succ_of_le total_coeff_degree)]
    simp only [← C_mul_X_pow_eq_monomial]
  exact Fin.sum_univ_eq_sum_range (fun i => C (f.coeff i) * X ^ i) (B + 1)

private theorem bounded_coefficient_count_algebraic_height_bounds_2 (B : ℕ) :
    Fintype.card (Fin (B + 1) → Finset.Icc (-(B : ℤ)) B) = (2 * B + 1) ^ (B + 1) := by
  rw [Fintype.card_fun, Fintype.card_coe, Int.card_Icc, Fintype.card_fin]
  congr 1
  omega

private theorem root_of_mapped_minpoly {F : Type} [Field F] [NumberField F] {x : F} {f : ℤ[X]}
    {c : ℚ} (hc : c ≠ 0) (hf : f.map (Int.castRingHom ℚ) = C c * minpoly ℚ x) :
    x ∈ (f.map (Int.castRingHom F)).roots := by
  have exists_orthogonal_nilpotent_element : minpoly ℚ x ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral x)
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by
    rintro rfl
    exact mul_ne_zero (C_ne_zero.mpr hc) exists_orthogonal_nilpotent_element (by simpa using hf.symm)
  rw [mem_roots ((Polynomial.map_ne_zero_iff Int.cast_injective).mpr rational_in_zmultiples_implies_zero), IsRoot,
    ← algebraMap_int_eq, eval_map_algebraMap, ← aeval_map_algebraMap ℚ, algebraMap_int_eq, hf]
  simp

theorem lift_implies_bounded_height_count_corollary : bounded_polynomial_height := by
  classical
  intro G G' hL hM g F _ _ hF
  have hG := hL.1
  set B := G g
  set T : Finset F := Finset.univ.biUnion fun v =>
    ((auxiliary_mv_polynomial B v).map (Int.castRingHom F)).roots.toFinset
  have hsub : {x : F | ht x ≤ g} ⊆ T := by
    intro x hx
    obtain ⟨f, c, hc, hfB, hf⟩ := hM g F x hF (by exact_mod_cast hx)
    obtain ⟨v, rfl⟩ := bounded_poly_surjective hfB
    exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v,
      Multiset.mem_toFinset.mpr (root_of_mapped_minpoly hc hf)⟩
  have hT : T.card ≤ (2 * B + 1) ^ (B + 1) * B := by
    refine Finset.card_biUnion_le.trans ?_
    rw [← bounded_coefficient_count_algebraic_height_bounds_2, ← smul_eq_mul, ← Finset.card_univ]
    refine Finset.sum_le_card_nsmul _ _ _ fun v _ => ?_
    exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
      (natDegree_map_le.trans (bounded_poly_nat_degree_le_B B v)))
  have hB : B ≤ G^[1] g := hG.iterate_bound_apply_g (i := 0) le_rfl
  have h₂ : 2 ≤ G^[1] g := le_trans (Nat.le_add_left 2 g) (hG.grows_at_least_b_plus_two g)
  have h_entropy_subadd : 2 * B ≤ G^[2] g := hG.entropy_subadditive h₂ hB
  have h₁ : 1 ≤ G^[2] g := hG.up (i := 1) (by omega) (by norm_num)
  have hbase : 2 * B + 1 ≤ G^[3] g := hG.c_plus_8_le_C h_entropy_subadd h₁
  have exp_nilpotent_intertiner : B + 1 ≤ G^[3] g := hG.c_plus_8_le_C (hG.up hB (by norm_num)) h₁
  have house_pow_le_pow_house : (2 * B + 1) ^ (B + 1) ≤ G^[4] g := hG.two_pow_q_le_C hbase exp_nilpotent_intertiner
  have hN : (2 * B + 1) ^ (B + 1) * B ≤ G' g :=
    hL.le (hG.entropy_subadditive house_pow_le_pow_house (hG.up hB (by norm_num))) (by norm_num)
  calc {x : F | ht x ≤ g}.encard ≤ (T : Set F).encard := Set.encard_le_encard hsub
    _ = T.card := Set.encard_coe_eq_coe_finsetCard T
    _ ≤ G' g := by exact_mod_cast hT.trans hN

end valuation_height_bounds_4.algebraic_height_bounds
