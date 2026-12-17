import Proofs.lattice_number_field_bound
import Proofs.block_diagonal_complexity
import Proofs.height_integer_relations
import Proofs.computable_height_bound_6

namespace matrix_quadratic_forms_2

open Matrix NumberField Module discriminant_bound_number_field galois_stabilizer_arithmetic lattice_reindexing_linear_maps lattice_reindexing_linear_maps.finite_cover_structure generic_point_structure

theorem lattice_mem_iff_integer_combination_matrix_quadratic_forms {h : ℕ} (Ω : Matrix (Fin h) (Fin h) ℂ) (v) :
    v ∈ lattice_from_period_matrix_abelian_variety_classification (block_diagonal_submatrix_matrix_quadratic_forms_2 Ω) ↔ ∃ m : _ → ℤ, v = block_diagonal_matrix_expansion Ω *ᵥ fun i => (m i : ℂ) := by
  let s : Fin (h * 4) ≃ Fin h × Fin 4 := finProdFinEquiv.symm
  let c := (s.sumCongr s).trans (Equiv.sumProdDistrib _ _ _).symm
  have e : fromCols (block_diagonal_submatrix_matrix_quadratic_forms_2 Ω) 1 = (block_diagonal_matrix_expansion Ω).submatrix id c := by
    ext a b
    obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective a
    rcases b with b | b <;> obtain ⟨⟨j, l⟩, rfl⟩ := finProdFinEquiv.surjective b <;>
      simp [c, s, block_diagonal_submatrix_matrix_quadratic_forms_2, fin_mul_four_equiv_sigma, block_diagonal_matrix_expansion, blockDiagonal_apply, blockDiagonal'_apply, one_apply, ← ite_and,
        and_comm, -finProdFinEquiv_symm_apply]
  refine (c.arrowCongr (Equiv.refl ℤ)).exists_congr fun m => ?_
  change (fromCols (block_diagonal_submatrix_matrix_quadratic_forms_2 Ω) 1 *ᵥ fun i => (m i : ℂ)) = v ↔ _
  rw [e, submatrix_mulVec_equiv, eq_comm]
  rfl

theorem number_field_approximation_bound_matrix_quadratic_forms {n b M : ℕ} (hM : M ≠ 0) (z_sub_x_ne_zero : 8 ∣ M) (hn : n ≤ b) (hb : M ≤ b) :
    bounded_dim_predicate n fun {g} Λ => ∀ (W : Matrix (Fin g) (Fin g) ℂ) (T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)),
      ring_automorphism_lifting.K.symmetric_positive_definite_imaginary W → (∀ z, z ∈ lattice_from_period_matrix_abelian_variety_classification W ↔ T z ∈ Λ) → ∃ (L : field_structure_def) (_ : NumberField L) (z : theta_data_structure g M L), z.Ω = W ∧
        finrank ℚ L ≤ power_tower_base b ∧
          Real.log |(discr L : ℝ)| ≤ (discriminant_log_bound_coefficient (power_tower_base b) * (n * n.factorial + n + 1) : ℕ) := by
  rintro K _ A σ U t u hK hA good x W T hW lattice_span
  obtain ⟨S, out, size⟩ := finite_split_primes_bound K n
  obtain ⟨e, ε, _, _, X, ρ, k, rfl, -, q⟩ := existence_of_abelian_variety_with_torsion (A := embed_real_vector A) (g := galois_stabilizer_spec.dim A) (u := u)
    (N := LinearMap.toMatrix' T.toLinearMap) rfl ⟨x.1, x.2, x.3, x.4⟩ hW
    (by rw [LinearMap.det_toMatrix']; exact T.isUnit_det'.ne_zero) one_ne_zero
    (fun z o => ((lattice_span z).2 (by rwa [LinearMap.toMatrix'_mulVec] at o)).imp fun _ => Eq.symm)
    fun a => by rw [one_smul, LinearMap.toMatrix'_mulVec]; exact (lattice_span _).1 ⟨a, rfl⟩
  obtain ⟨L, _, y, e, deg, field_sum_sq_bound⟩ := number_field_extension_with_discriminant_bound (hK.1.trans hn) (hA.trans hn) hM hb z_sub_x_ne_zero
    (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (k.unit_is_type_fn one_ne_zero q) (by omega) one_ne_zero
    (by omega) fun _ => k.torus_section one_ne_zero q
  exact ⟨L, inferInstance, y, e, deg, field_sum_sq_bound.trans (discriminant_inequality_bound hK size).2⟩

theorem main_result_matrix_quadratic_forms_5 (h : complexity_prop) : computable_lattice_number_field_bound := by
  obtain ⟨H, hH, h⟩ := h
  have := iterated_bound_fn_is_computable
  refine ⟨fun s => iterated_bound_fn (H s + s) * (H s * (H s).factorial + H s + 1), by fun_prop,
    fun n M hM z_sub_x_ne_zero K _ A σ U t u hK hA good x => ?_⟩
  obtain ⟨Ω, factor, k⟩ := h (n + M) K A σ U t u ⟨hK.1.trans le_self_add, hK.2.trans le_self_add⟩
    (hA.trans le_self_add) (fun w E c => good w E (by omega)) x
  obtain ⟨Λ, p, T, hT⟩ := k _ (number_field_approximation_bound_matrix_quadratic_forms (b := H (n + M) + (n + M)) hM z_sub_x_ne_zero le_self_add (by omega))
  refine ⟨Ω, factor, fun W ⟨hW, N, hN, lattice_span⟩ => ?_⟩
  obtain ⟨L, _, z, e, deg, field_sum_sq_bound⟩ := p W ((N.toLinearEquiv' (N.invertibleOfIsUnitDet hN.isUnit)).trans T.symm)
    hW fun z => by
      rw [lattice_span, ← lattice_mem_iff_integer_combination_matrix_quadratic_forms, ← hT, LinearEquiv.trans_apply, T.apply_symm_apply]
      rfl
  exact ⟨L, inferInstance, z, e, (deg.trans (Nat.le_add_right _ _)).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)),
    field_sum_sq_bound.trans (Nat.cast_le.2 (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))⟩

end matrix_quadratic_forms_2
