module
public import Proofs.bivariate_bijection

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.diophantine_approximation_and_lattice_counting
open MvPolynomial bounded_height_framework.valid_construction.hilbert_irreducibility_main

private theorem aeval_degree_bound_diophantine_approximation_and_lattice_counting (L : Fin 2 → lie_adjoint_and_bilinear_forms) (hL : ∀ i, (L i).totalDegree ≤ 1)
    (g : lie_adjoint_and_bilinear_forms) : (aeval L g).totalDegree ≤ g.totalDegree := by
  conv_lhs => rw [g.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans ?_ (le_totalDegree hm)
  refine Finset.sum_le_sum fun i _ => ?_
  refine (totalDegree_pow _ _).trans ?_
  simpa using Nat.mul_le_mul_left (m i) (hL i)

private def eval_succ_poly (a b : ℚ) : lie_adjoint_and_bilinear_forms →ₐ[ℚ] lie_adjoint_and_bilinear_forms := aeval ![C a⁻¹ * (X 0 + C b * X 1), X 1]

private def affine_map_forward (a b : ℚ) : lie_adjoint_and_bilinear_forms →ₐ[ℚ] lie_adjoint_and_bilinear_forms := aeval ![C a * X 0 - C b * X 1, X 1]

private theorem affine_map_inverse_is_left_inverse {a b : ℚ} (ha : a ≠ 0) :
    (affine_map_forward a b).comp (eval_succ_poly a b) = AlgHom.id ℚ lie_adjoint_and_bilinear_forms := by
  refine MvPolynomial.algHom_ext fun i => ?_
  fin_cases i
  · simp [eval_succ_poly, affine_map_forward, ← C_mul, ← mul_assoc, ha]
  · simp [eval_succ_poly, affine_map_forward]

private theorem affine_map_inverse_is_right_inverse {a b : ℚ} (ha : a ≠ 0) :
    (eval_succ_poly a b).comp (affine_map_forward a b) = AlgHom.id ℚ lie_adjoint_and_bilinear_forms := by
  refine MvPolynomial.algHom_ext fun i => ?_
  fin_cases i
  · simp [eval_succ_poly, affine_map_forward]
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ ha, C_1, one_mul]
    ring
  · simp [eval_succ_poly, affine_map_forward]

private theorem affine_map_components_degree_le_one (a b : ℚ) (i : Fin 2) :
    (![C a * X 0 - C b * X 1, X 1] i : lie_adjoint_and_bilinear_forms).totalDegree ≤ 1 := by
  fin_cases i
  · exact (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans (by simp))
      ((totalDegree_mul _ _).trans (by simp)))
  · simp

theorem conditional_dichotomy_degree_at_least_three : conditional_degree_ge3_dichotomy := by
  intro hT hM f q hq total_coeff_degree
  set a : ℚ := (q.num : ℚ) with a_norm_sq
  set b : ℚ := (q.den : ℚ) with b_def_2
  have ha : 0 < a := by rw [a_norm_sq]; exact_mod_cast Rat.num_pos.mpr hq
  have hb : 0 < b := by rw [b_def_2]; exact_mod_cast q.den_pos
  have alg_closed_map : q = a / b := (Rat.num_div_den q).symm
  let σ : lie_adjoint_and_bilinear_forms ≃ₐ[ℚ] lie_adjoint_and_bilinear_forms := AlgEquiv.ofAlgHom (eval_succ_poly a b) (affine_map_forward a b)
    (affine_map_inverse_is_right_inverse ha.ne') (affine_map_inverse_is_left_inverse ha.ne')
  have intertwining_structured_decomposition_partition_3 : ∀ z, half_module σ z = (a⁻¹ * (z.1 + b * z.2), z.2) := by
    intro z
    simp [σ, half_module, ev, eval_succ_poly]
  have h0 : half_module σ 0 = 0 := by rw [intertwining_structured_decomposition_partition_3]; simp
  have hpre : half_module σ ⁻¹' rational_line_region q = gowers_sphere_energy_bounds := by
    ext z
    simp only [Set.mem_preimage, intertwining_structured_decomposition_partition_3, rational_line_region, gowers_sphere_energy_bounds, Set.mem_ofPred_eq]
    have key : ((z.2 : ℝ) ≤ (q : ℝ) * ((a⁻¹ * (z.1 + b * z.2) : ℚ) : ℝ)) ↔ 0 ≤ z.1 := by
      rw [← Rat.cast_mul, Rat.cast_le, alg_closed_map]
      have e : a / b * (a⁻¹ * (z.1 + b * z.2)) = z.1 / b + z.2 := by
        field_simp
      rw [e, le_add_iff_nonneg_left]
      exact ⟨fun h => by simpa [hb.ne'] using mul_nonneg h hb.le, fun h => div_nonneg h hb.le⟩
    rw [key]
    tauto
  have hsurj : Function.Surjective (half_module σ) := (hT σ f gowers_sphere_energy_bounds h0).2.1.2
  have h_zero_locus_prop : half_module σ '' gowers_sphere_energy_bounds = rational_line_region q := by rw [← hpre, Set.image_preimage_eq _ hsurj]
  have hint : ∀ z : ℤ × ℤ, ∃ w : ℤ × ℤ,
      half_module σ ((w.1 : ℚ), (w.2 : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ)) := by
    intro z
    refine ⟨(q.num * z.1 - q.den * z.2, z.2), ?_⟩
    rw [intertwining_structured_decomposition_partition_3]
    ext
    · simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, a_norm_sq, b_def_2]
      field_simp
      ring
    · rfl
  have h_deriv_degree_le : 3 ≤ (σ f).totalDegree := by
    refine total_coeff_degree.trans ?_
    calc f.totalDegree = (affine_map_forward a b (eval_succ_poly a b f)).totalDegree := by
          rw [← AlgHom.comp_apply, affine_map_inverse_is_left_inverse ha.ne', AlgHom.id_apply]
      _ ≤ (eval_succ_poly a b f).totalDegree :=
          aeval_degree_bound_diophantine_approximation_and_lattice_counting _ (affine_map_components_degree_le_one a b) _
  rcases hM (σ f) h_deriv_degree_le with h | h
  · left
    rw [← h_zero_locus_prop]
    exact (hT σ f gowers_sphere_energy_bounds h0).2.2.2.2.2.2 hint h
  · right
    exact (hT σ f (rational_line_region q) h0).2.2.2.2.2.1 (by rwa [hpre])

end bounded_height_framework.valid_construction.diophantine_approximation_and_lattice_counting
