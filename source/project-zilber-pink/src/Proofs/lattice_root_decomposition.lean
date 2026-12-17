import Proofs.matrix_divisibility_bounds

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace diophantine_approximation_bounds_7.E
open Matrix almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L automorphic_transfer_framework fast_growing_bounds_algebraic.K fast_growing_bounds_algebraic.tower_exp_and_integral_bounds Filter
open automorphic_transfer_framework.S hiding alternating_form_hyperbolic_basis hermitian_complex_structure
open fast_growing_bounds_algebraic (growth_param_conditions A vanishing_ideal_cone_geometry coordinate_integrality derivation_basis_structure to_lex_ordering theta_series_sum_theta_series_lie_algebra)
variable {s : Sc} {n m g r i j l R : ℕ} {D : theta_structure_torus_fourier_theta_series n}

theorem exists_good_lattice_and_roots [u : bounded_by_s_class s D.L 0] [algebraic_element ℚ s D.w 0] : ∃ (m : ℕ) (L' : structure_alt_jac m), ∃ α β, weight_split_data D L' α β ∧ bounded_by_s_class s L' 60 ∧ algebraic_element ℚ s α 60 := by
  have := u.dim
  obtain ⟨M, _, hM⟩ : ∃ M : Matrix (Fin n × Fin n) (Fin n) ℚ, algebraic_element ℚ s M 11 ∧ ∀ x, M *ᵥ x = 0 ↔ poly_p D ℚ * ad D.L ℚ x = 0 :=
    ⟨of fun p k => (poly_p D ℚ * (D.L.c k).map (Int.cast : ℤ → ℚ)) p.1 p.2, ⟨cons_bit s _⟩, fun x => by
      simp [funext_iff, ← Matrix.ext_iff, ad, Matrix.mul_sum, Matrix.sum_apply, mulVec, dotProduct, mul_comm (x _)]⟩
  obtain ⟨m, l, p, d, a⟩ := row_at_label M
  have : sc_reaches_class s m 0 := ⟨l.trans (count_in_set s _ 0)⟩
  have : algebraic_element ℚ s (M.submatrix p id) 11 := ⟨cons_bit s _⟩
  replace a := fun x => (a x).trans (hM x)
  generalize M.submatrix p id = α at *
  obtain ⟨β, _, b⟩ : ∃ β : Matrix (Fin n) (Fin m) ℚ, algebraic_element ℚ s β 22 ∧ α * β = 1 :=
    have : algebraic_element ℚ s (α * αᵀ) 13 := ⟨cons_bit s _⟩
    ⟨αᵀ * (α * αᵀ)⁻¹, ⟨cons_bit s _⟩, by rw [← Matrix.mul_assoc, mul_nonsing_inv _ d]⟩
  choose c hc using fun i j k => den holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality (property_z_monotone_in_R s 31 (q := (α * ad D.L ℚ (β *ᵥ Pi.single i 1) * β) j k))
  have triangular_action_conditions : ((s.tower_10_pow_100 31).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have : algebraic_element ℚ s ((s.tower_10_pow_100 31).factorial : ℚ) 33 := inferInstance
  generalize ((s.tower_10_pow_100 31).factorial : ℚ) = N at *
  have b' : (N⁻¹ • α) * (N • β) = 1 := by rw [Matrix.smul_mul, Matrix.mul_smul, inv_smul_smul₀ triangular_action_conditions, b]
  have a' : ∀ x, (N⁻¹ • α) *ᵥ x = 0 ↔ _ := fun x => by rw [smul_mulVec, smul_eq_zero_iff_right (inv_ne_zero triangular_action_conditions), a]
  obtain ⟨L', q⟩ := adjoint_matrix_factorization (L := D.L) b' (fun x y h => by
    rw [a'] at h ⊢
    rw [ad_antisymmetry_lie_algebra_adjoint_properties, mul_sub, ← mul_assoc, ← mul_assoc, h, ← ad_right_idempotent, mul_assoc _ _ (ad _ _ y), h]; simp) (fun i => of (c i)) fun i => by
      rw [smul_mulVec, ad_smul_linear_bilinear_symplectic_bounds, Matrix.smul_mul, Matrix.mul_smul α, inv_smul_smul₀ triangular_action_conditions, Matrix.mul_smul]
      exact Matrix.ext (hc i)
  refine ⟨m, L', _, poly_p D ℚ * (N • β), ⟨by rw [← Matrix.mul_assoc, coefficient_zero_on_inr fun x => (a' x).2, b'], by rw [← Matrix.mul_assoc, is_idempotent], a', q⟩,
    ⟨count_in_set s _ _, fun i j k => bounded_integer_abs_le_R holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality ?_⟩, ⟨cons_bit s _⟩⟩
  have := property_z_monotone_in_R s 60 (q := (N⁻¹ • α * ad D.L ℚ ((N • β) *ᵥ Pi.single i 1) * N • β) j k)
  rw [q, mulVec_mulVec, Matrix.mul_assoc, b', one_mulVec, Matrix.mul_one] at this
  simpa [ad, Pi.single_apply] using this
variable (B : growth_param_conditions R) [u : bounded_by_s_class (sc_from_ack_two B) D.L 0] [algebraic_element ℚ (sc_from_ack_two B) D.w 0] {y : vec_2 n ℝ} (h : is_admissible_sub D y)
include h
theorem implies_real_condition {L' : structure_alt_jac m} {α β} (a : weight_split_data D L' α β) [algebraic_element ℚ (sc_from_ack_two B) α 0] [algebraic_element ℝ (sc_from_ack_two B) (map_int_poly_to_rat ℝ α *ᵥ y) 0] : coordinate_integrality ℝ (A 60 R) y := by
  have := u.dim
  have := holds_free_lattice_evaluation.opaque_prop_two_as_bounded_equivalence_instance_two.sc_from_ack_two B
  have d : ∃ k ≤ 50, class_bounded_equivalence theta_series_sum_theta_series_lie_algebra (sc_from_ack_two B) (fun _ (p : vec_2 n ℝ × Unit) => is_admissible_sub D p.1 ∧ map_int_poly_to_rat ℝ α *ᵥ p.1 = map_int_poly_to_rat ℝ α *ᵥ y) k := by
    unfold automorphic_transfer_framework.is_admissible_sub
    refine ⟨_, ?_, inferInstance⟩
    decide
  obtain ⟨k, l, d⟩ := d
  have : sc_reaches_class (sc_from_ack_two B) (to_lex_ordering ℝ (vec_2 n ℝ)) 55 := ⟨count_in_set _ _ _⟩
  refine (leaf_2 holds_free_lattice_evaluation.tensor_ranking_instance_2_holds holds_free_lattice_evaluation.bounded_field_operations_property_holds B (d.comp _ _ _ (h' := pair_well_formed d.c)).up ⟨h, rfl⟩ ?_).al
  have f : ∀ x, Continuous fun z => (1 + ad D.L ℝ (z - x) ^ 2).det := fun x => (continuous_const.add
    (((ad_linear_map_simultaneous_diagonalization_lie D.L ℝ).continuous_of_finiteDimensional.comp (continuous_sub_right x)).pow 2)).matrix_det
  obtain ⟨t, -, c, e⟩ := TopologicalSpace.countable_cover_nhdsWithin (f := fun x => {x})
    (s := {z | is_admissible_sub D z ∧ map_int_poly_to_rat ℝ α *ᵥ z = map_int_poly_to_rat ℝ α *ᵥ y}) fun x m => eventually_nhdsWithin_iff.2
      (((f x).continuousAt.eventually_ne (y := 0) (by simp [ad_zero_simultaneous_diagonalization_lie])).mono fun z o m' => by
      have q : map_int_poly_to_rat ℝ α *ᵥ (z - x) = 0 := by rw [mulVec_sub, m.2, m'.2, sub_self]
      have e : ad D.L ℝ (z - x) = 0 := ((isUnit_iff_isUnit_det _).2 o.isUnit).mul_left_eq_zero.1 (by
        linear_combination (norm := noncomm_ring) a.uniform_ball m'.1 m.1 q)
      exact sub_eq_zero.1 (a.cast_vec_int_to_rat h (sub_mem (S := Submodule ℝ _) m'.1.1 m.1.1) q (by simp [ad_trace_bilinear_form, e]) (by simp [ad_trace_bilinear_form, e])))
  exact c.mono (e.trans (Set.biUnion_of_singleton t).le)
theorem integer_vector_existence_bijection_instance [algebraic_element ℝ (sc_from_ack_two B) y 0] : ∃ r ≤ n + 1, ∃ χ : Fin r → vec_2 n ℚ, (∀ j, S.hermitian_complex_structure D y (bounded_of_le ℝ (χ j))) ∧ good_element_structure_valuation_integral_closure_convergence D χ ∧ coordinate_integrality ℚ (A 45 R) χ := by
  have := u.dim
  have := holds_free_lattice_evaluation.opaque_prop_two_as_bounded_equivalence_instance_two.sc_from_ack_two B
  obtain w | w := perturbation_weight h
  · exact ⟨0, Nat.zero_le _, isEmptyElim, isEmptyElim, .inl ⟨rfl, w⟩, fun j => j.1.elim0⟩
  obtain ⟨χ, c, p⟩ := holds_free_lattice_evaluation.cocycle_ray_open (Fin n) _ (S.hermitian_complex_structure D y) ((sc_from_ack_two B).f_preserves_bound 30) (count_in_set _ _ _) (predicate_approximation_truncation (sc_from_ack_two B) 30 (S := fun _ χ =>
    ∀ v ∈ to_onnf_abbrev D.L D.w ℝ 1, v ≠ 0 → 0 < χ ⬝ᵥ ad D.L ℝ v *ᵥ ad D.L ℝ y *ᵥ v))
    ⟨_, mem_interior_iff_mem_nhds.2 (predicate_local_constancy fun u q => (h.2.2.1.choose_spec u q).2)⟩
  rw [show A 5 ((sc_from_ack_two B).tower_10_pow_100 30) = (sc_from_ack_two B).tower_10_pow_100 35 from A_composition_law_bounded_growth_height_transcendence 5 30 R] at c p
  have : algebraic_element ℚ (sc_from_ack_two B) χ 35 := ⟨fun y => c y.1⟩
  have triangular_action_conditions : 0 < (sc_from_ack_two B).tower_10_pow_100 35 := P.iterate_R_ge_two ((sc_from_ack_two B).f_preserves_bound _)
  have : sc_reaches_class (sc_from_ack_two B) ((sc_from_ack_two B).tower_10_pow_100 35) 35 := inferInstance
  generalize (sc_from_ack_two B).tower_10_pow_100 35 = N at *
  refine ⟨n + 1, le_rfl, Fin.cons χ fun i => χ + ((N : ℚ)⁻¹ * 4⁻¹) • Pi.single i 1, Fin.cases (p _ ((dist_self _).trans_le (by positivity)))
    fun i => p _ ((dist_pi_le_iff (by positivity)).2 fun j => ?a), .inr ⟨n.succ_ne_zero, w, N, fun i => ⟨i.succ, 0, fun x => ?b⟩⟩,
    fun ⟨j, z⟩ => Fin.cases (property_z_monotone_in_R (sc_from_ack_two B) 45 (q := χ z.1)) (fun i => property_z_monotone_in_R (sc_from_ack_two B) 45 (q := (χ + ((N : ℚ)⁻¹ * 4⁻¹) • Pi.single i 1 : vec_2 n ℚ) z.1)) j⟩
  case a =>
    by_cases e : j = i <;> simp [automorphic_transfer_framework.bounded_of_le, e]
    exact mul_le_of_le_one_right (by positivity) (by norm_num)
  · simp only [Fin.cons_succ, Fin.cons_zero, add_dotProduct, smul_dotProduct, single_dotProduct, smul_eq_mul]
    field_simp; ring
end diophantine_approximation_bounds_7.E
