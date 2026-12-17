import Proofs.symplectic_block_matrix
import Proofs.denominator_clearing_lattice
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.derivation_eval_structure
open Matrix Complex matrix_quadratic_form_bounds NumberField
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (vector_field_and_frame_conditions minimal_height_height_bounds_and_theta_series_approximation polynomial_data_structure scaling_factor_existence automorphic_data_structure_automorphic_equivariance_bounds lie_algebra_approximation_property exists_nontrivial_section_with_bound bounded_by_X floor_power_bound_existence descent_with_degree_bound_height_bounds_and_theta_series_approximation quotient_ker_one_minus_sigma_mod_range symmetric_submodule ht p_adic_condition inner_derivation_mod valuation_ring_contraction family_of_points pairwise_comparison_bound flat_instance_indexed_norm_entropy_fiber divisibility_and_valuation_minimization toroidal_decomposition_data algebraic_structure_data_centralizer_adjoin_approximation mod_p_map)
open theta_series_lie_algebra.lie_algebra_height_and_submodule (triangular_group_structure extract_witness_from_existential_bounded_field_degree_framework Ext main_conjugation_result universal_product_expansion_holds prime_ideal_divisibility_tools theta_value_rationality_bound character_exponential_field_bound)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation.G (matrix_map_K_to_C map_mem_extension linear_map_preserves_extension mem_extension_iff_map mem_extension_implies_mem commutator_preserves_extension lie_subalgebra_of_predicate ad_real_span_closure normalizer_iff_bracket_in_subalgebra indicator_vec imag_det_def pp good_data)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

theorem exists_denominator_bound_for_rational_matrix {m n : Type} [Fintype m] [Fintype n] (α : Matrix m n ℚ) : ∃ q, is_clearable_by_scaling q α :=
  ⟨∏ p : m × n, (α p.1 p.2).den, membership_char_q_scaled.2 ⟨Finset.prod_pos fun _ _ => Rat.den_pos _, fun i j => by
    obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem (fun p : m × n => (α p.1 p.2).den) (Finset.mem_univ (i, j))
    exact ⟨c * (α i j).num, by rw [e]; push_cast; rw [← Rat.den_mul_eq_num]; ring⟩⟩⟩
theorem is_clearable_by_scaling.add {m n : Type} {D : ℕ} {α β : Matrix m n ℚ} (h : is_clearable_by_scaling D α) (h' : is_clearable_by_scaling D β) : is_clearable_by_scaling D (α + β) := by
  simpa using h.sub_2 h'.neg_2
theorem is_clearable_by_scaling.make_tuple {a b : ℕ} {p q : theta_series_lie_algebra.is_product_function g r ℚ} (h : is_clearable_by_scaling a p) (h' : is_clearable_by_scaling b q) : is_clearable_by_scaling (a * b) (bilinear_form_from_column ℚ p q) :=
  (((h'.transpose_2.mul denominator_clearing_ones_matrix).mul h).divisibility_lift_from_elements (Nat.mul_pos h.1 h'.1) ⟨1, by ring⟩).sub_2
    (((h.transpose_2.mul denominator_clearing_ones_matrix).mul h').divisibility_lift_from_elements (Nat.mul_pos h.1 h'.1) ⟨1, by ring⟩)
theorem is_clearable_by_scaling.trace {a : ℕ} {Y : neighborhood_structure r ℚ} (h : is_clearable_by_scaling a Y) (χ : neighborhood_structure r ℤ) :
    ∃ z : ℤ, (z : ℚ) = a * (χ.map (Int.cast : ℤ → ℚ) * Y).trace := by
  obtain ⟨-, A, e⟩ := h
  refine ⟨(χ * A).trace, (trace_map_compat (Int.castRingHom ℚ) χ A).trans ?_⟩
  erw [e]
  rw [Matrix.mul_smul, trace_smul]; rfl
theorem tensor_product_base_change {K : Type} [Field K] [CharZero K] (p q : theta_series_lie_algebra.is_product_function g r ℚ) : matrix_map_K_to_C K (bilinear_form_from_column ℚ p q) = bilinear_form_from_column K (matrix_map_K_to_C K p) (matrix_map_K_to_C K q) :=
  bilinear_form_map_compat (Rat.castHom K) p q

theorem main_approximation_theorem_structure_compatibility_and_submodule_decomposition (E : Ext) {σ : ℂ ≃+* ℂ} {T T' : triplet_structure (g + r)} {u} (mm : compatible_isomorphism_structure σ T T' u) {𝔨 B L} (t : principal_element_conditions 𝔨 B L)
    (ad : theta_series_lie_algebra.good_sequence_properties (mk true 𝔨 B L) T) {D : ℕ} {P P' : Matrix (fin_g_coproduct g × Fin r) (fin_g_coproduct g × Fin r) ℤ} (pp : P * P = (D : ℤ) • P)
    (hB : ∀ w, w ∈ B ↔ symplectic_structure D P w) (hP : ∀ N : ℕ, 0 < N → number_theoretic_transfer.p_adic_valuation_bound_spectral_decomposition_core N (extract_witness_from_existential_bounded_field_degree_framework (Fin r) (submatrix_top_left_sum_type (u N)) * P - P' * extract_witness_from_existential_bounded_field_degree_framework (Fin r) (submatrix_top_left_sum_type (u N))))
    (zero_pos_def : 0 < D) : (∀ χ : neighborhood_structure r ℤ, (∀ S ∈ L, (χ.map (Int.cast : ℤ → ℚ) * S).trace = 0) → ∀ x y, symplectic_structure D P' x → symplectic_structure D P' y →
      (χ.map (Int.cast : ℤ → ℚ) * bilinear_form_from_column ℚ x y).trace = 0) ∧ ∀ (c : ℤ) v X, submodule_of_sub (c : ℚ) 0 v X ∈ combined_lie_algebra ⊥ T' → ∀ N : ℕ, 0 < N →
      ∃ (b z : theta_series_lie_algebra.is_product_function g r ℚ) (n : neighborhood_structure r ℚ), is_clearable_by_scaling 1 b ∧ is_clearable_by_scaling 1 z ∧ is_clearable_by_scaling 1 n ∧
        (D : ℚ) • (v - (c : ℚ) • b) - cauchy_approximation (P'.map (Int.castRingHom ℚ)) (v - (c : ℚ) • b) = (N : ℚ) • z ∧ ∀ χ : neighborhood_structure r ℤ,
        (∀ S ∈ L, (χ.map (Int.cast : ℤ → ℚ) * S).trace = 0) →
          ∃ s : ℤ, (χ.map (Int.cast : ℤ → ℚ) * (X + bilinear_form_from_column ℚ v b - (c : ℚ) • n)).trace = (N : ℚ) * (s : ℚ) := by
  have k := trace_divisibility_and_approximation E mm t ad pp hB hP
  let ψ := Int.castRingHom ℚ
  refine ⟨fun χ h x y hx hy => ?_, fun c v X h N triangular_action_conditions => ?_⟩
  · obtain ⟨a, a0, x', ex⟩ := exists_denominator_bound_for_rational_matrix x
    obtain ⟨b, index_three, y', eval_mv_poly_map⟩ := exists_denominator_bound_for_rational_matrix y
    have z : ψ (χ * symplectic_form_pair (cauchy_approximation P' x') (cauchy_approximation P' y')).trace = 0 :=
      rational_divisible_by_all_naturals_is_zero fun N triangular_action_conditions => ((k N triangular_action_conditions).1 χ h x' y').imp fun s e => by rw [e]; simp
    rw [trace_map_compat, bilinear_form_map_compat, vec_mat_map_ring_hom, vec_mat_map_ring_hom, show x'.map ψ = _ from ex, show y'.map ψ = _ from eval_mv_poly_map, map_smul, map_smul,
      eigenvalue_condition_iff.1 hx, eigenvalue_condition_iff.1 hy] at z
    change (_ * bilinear_form_from_column ℚ _ _).trace = 0 at z
    simp only [map_smul, LinearMap.smul_apply, Matrix.mul_smul, trace_smul, smul_eq_zero, Nat.cast_eq_zero, a0.ne', index_three.ne',
      zero_pos_def.ne', false_or] at z
    exact z
  obtain ⟨a, ha⟩ := exists_denominator_bound_for_rational_matrix v
  obtain ⟨a', ha'⟩ := exists_denominator_bound_for_rational_matrix X
  obtain ⟨q0, V, eval_at_point_derivation_wronskian_galois_invariance⟩ := ha.up ha'.1
  obtain ⟨-, X', teichmuller_lift_zero_teichmuller_lift_aggregation⟩ := ha'.divisibility_lift_from_elements q0 (dvd_mul_left _ _)
  generalize a * a' = q at q0 eval_at_point_derivation_wronskian_galois_invariance teichmuller_lift_zero_teichmuller_lift_aggregation
  replace eval_at_point_derivation_wronskian_galois_invariance : V.map ψ = _ := eval_at_point_derivation_wronskian_galois_invariance
  replace teichmuller_lift_zero_teichmuller_lift_aggregation : X'.map ψ = _ := teichmuller_lift_zero_teichmuller_lift_aggregation
  have q_bracket_bound : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 q0.ne'
  have qc : ψ (q * c) = q * c := by simp
  obtain ⟨-, b, n, k⟩ := k (q * N) (Nat.mul_pos q0 triangular_action_conditions)
  obtain ⟨matrix_right_inverse, matrix_left_inverse⟩ := k (q * c) V X' (by
    have := (combined_lie_algebra ⊥ T').smul_mem (q : ℚ) h
    rw [tuple_smul _ _ _ _ _ E.weight_div_mul_left.1, smul_zero] at this
    rwa [show omega_is_good (reindex_symplectic_extension _ V X') = submodule_of_sub _ 0 _ _ from triple_operation_map_compat ψ _ V X', eval_at_point_derivation_wronskian_galois_invariance, teichmuller_lift_zero_teichmuller_lift_aggregation, qc])
  choose z hz using matrix_right_inverse
  refine ⟨b.map ψ, (of z).map ψ, n.map ψ, is_clearable_by_scaling.int _, is_clearable_by_scaling.int _, is_clearable_by_scaling.int _, smul_right_injective _ q_bracket_bound ?_,
    fun χ h => (matrix_left_inverse χ h).imp fun s e => mul_left_cancel₀ q_bracket_bound ?_⟩
  · have := congrArg (·.map ψ) (show _ = ((q * N : ℕ) : ℤ) • of z from Matrix.ext hz)
    have e1 : (V - ((q : ℤ) * c) • b).map ψ = (q : ℚ) • (v - (c : ℚ) • b.map ψ) := by
      rw [Matrix.map_sub _ (map_sub ψ), sub_smul_map_commute, eval_at_point_derivation_wronskian_galois_invariance, qc, smul_sub, smul_smul]
    clear * - this e1
    beta_reduce at this
    rwa [Matrix.map_sub _ (map_sub ψ), sub_smul_map_commute, vec_mat_map_ring_hom, e1, sub_smul_map_commute, map_natCast, map_natCast, map_smul, smul_comm,
      ← smul_sub, Nat.cast_mul, mul_smul] at this
  · have := congrArg ψ e
    clear * - this eval_at_point_derivation_wronskian_galois_invariance teichmuller_lift_zero_teichmuller_lift_aggregation qc
    rw [trace_map_compat, Matrix.map_sub _ (map_sub ψ), Matrix.map_add _ (map_add ψ), sub_smul_map_commute, bilinear_form_map_compat, eval_at_point_derivation_wronskian_galois_invariance, teichmuller_lift_zero_teichmuller_lift_aggregation, qc] at this
    change (_ * (_ + bilinear_form_from_column ℚ _ _ - _)).trace = _ at this
    rw [map_smul, LinearMap.smul_apply, mul_smul, ← smul_add, ← smul_sub, Matrix.mul_smul, trace_smul] at this
    exact this.trans (by simp [mul_assoc])

theorem tensor_product_algebraic_identity {b v w z b₁ v₁ : theta_series_lie_algebra.is_product_function g r ℚ} {x y : ℚ} (h : b = w - x • y • z + b₁) (e : v - v₁ = w) (S n : neighborhood_structure r ℚ) :
    S + bilinear_form_from_column ℚ v w = (S + bilinear_form_from_column ℚ v b - n) + (n + x • bilinear_form_from_column ℚ (y • v) z - bilinear_form_from_column ℚ w b₁) - bilinear_form_from_column ℚ v₁ b₁ := by
  rw [h, ← e]
  simp only [map_add, map_sub, map_smul, LinearMap.smul_apply, LinearMap.sub_apply]
  abel
theorem quadratic_form_decomposition_identity {p w v₁ : theta_series_lie_algebra.is_product_function g r ℚ} {s X c : neighborhood_structure r ℚ} {v : theta_series_lie_algebra.is_product_function g r ℝ} (e : -p - v₁ = w)
    (teichmuller_lift_zero_teichmuller_lift_aggregation : -((2 : ℚ) • s) + bilinear_form_from_column ℚ (-p) w = X) : real_cast_bound_at_level (map_to_real_x (-c) + (2 : ℝ)⁻¹ • bilinear_form_from_column ℝ (matrix_map_K_to_C ℝ (-w)) v) =
      real_cast_bound_at_level (map_to_real_x s + (2 : ℝ)⁻¹ • make_tuple (map_to_real_x p) v) + real_cast_bound_at_level (matrix_map_K_to_C ℝ ((2 : ℚ)⁻¹ • X - c) + (2 : ℝ)⁻¹ • bilinear_form_from_column ℝ (matrix_map_K_to_C ℝ v₁) (v + matrix_map_K_to_C ℝ (-w))) := by
  have star_pair_index : ∀ {m n : Type} (a : Matrix m n ℚ), matrix_map_K_to_C ℝ (-a) = -matrix_map_K_to_C ℝ a := fun a => by ext; simp
  rw [real_cast_bound_at_level, real_cast_bound_at_level, real_cast_bound_at_level, ← Matrix.map_add _ ofReal_add, ← teichmuller_lift_zero_teichmuller_lift_aggregation, show v₁ = -p - w by rw [← e]; abel]
  congr 1
  change matrix_map_K_to_C ℝ _ + _ = matrix_map_K_to_C ℝ s + _ • bilinear_form_from_column ℝ (matrix_map_K_to_C ℝ p) _ + _
  simp only [height_bounds_and_theta_series_approximation.G.map_sub_matrix_lie_subalgebra_constructions_and_rational_maps, height_bounds_and_theta_series_approximation.G.map_add_matrix, height_bounds_and_theta_series_approximation.G.map_smul_matrix, tensor_product_base_change, star_pair_index, map_add, map_sub, map_neg, LinearMap.sub_apply,
    LinearMap.neg_apply, bracket_self_zero_bounded_integer_lifts_and_rational_submodules, Rat.cast_inv, Rat.cast_ofNat]
  module

theorem opaque_main_result_4 : auxiliary_theorem_from_core := by
  intro E hO hR hS hK g r
  obtain ⟨c_in_o, hO⟩ := hO r
  obtain ⟨nat_matrix_to_real, hR⟩ := hR g r
  obtain ⟨cS, hS⟩ := hS g r
  have bound_iterated := number_theoretic_transfer.height_bound_thue_siegel.rho_structure.identity_is_polynomial_growth.pow nat_matrix_to_real
  have k_leq_R_bound := ((number_theoretic_transfer.height_bound_thue_siegel.rho_structure.const 2).mul (number_theoretic_transfer.height_bound_thue_siegel.rho_structure.identity_is_polynomial_growth.pow c_in_o)).mul (bound_iterated.mul bound_iterated)
  obtain ⟨c, hc⟩ := ((((number_theoretic_transfer.height_bound_thue_siegel.rho_structure.const 2).mul k_leq_R_bound).mul k_leq_R_bound).add ((bound_iterated.add (number_theoretic_transfer.height_bound_thue_siegel.rho_structure.const 2)).pow cS)).add number_theoretic_transfer.height_bound_thue_siegel.rho_structure.identity_is_polynomial_growth
  clear bound_iterated k_leq_R_bound
  refine ⟨c, fun σ T T' u Y 𝔨 B L mm t ad => ?_⟩
  replace hc := hc (Y + 2) (by omega)
  beta_reduce at hc
  obtain ⟨m1, -, -, -, transfer_integral_closure, galois_analytic_div, stabilizer_axioms⟩ := E.weight_div_mul_left
  obtain ⟨D₀, χ, h_chi_prop_3, h_disc_bound, hχ, ho⟩ := hO L Y t.1.2.1 t.2.2.2
  obtain ⟨D, P, analytic_box_measure_dynamics, pj, hB⟩ := hR (delta_i T) mm.src.2 B Y t.2.2.1 fun w h => linear_map_preserves_extension (U := 𝔨.toSubmodule)
    (mulRightLinearMap _ ℝ (map_to_real_x w)) _ (fun a x => by
      have := map_mem_extension (K := ℝ) (t.1.2.2.1 a x w h)
      rwa [height_bounds_and_theta_series_approximation.G.matrix_cast_mul] at this) _ (((stabilizer_axioms g r T mm.src).2.1 _ _ _ t.1).1.1 ad).1.2.2
  obtain ⟨P', pj', hP⟩ := hK g r σ _ _ _ D P mm.pure pj
  obtain ⟨γ, h_finite_sub, B', mem_A_j_div_mem_A_j, st, s1, s2, hB'⟩ := hS (delta_i T') mm.tgt.2 D P' pj'
  obtain ⟨integer_matrix_one, k⟩ := main_approximation_theorem_structure_compatibility_and_submodule_decomposition E mm t.1 ad pj.2.1 hB hP pj.1
  clear hO hR hS hK hP hB
  have D1 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 pj.1.ne'
  have D2 : (D₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h_chi_prop_3.ne'
  have hq : ∀ X : neighborhood_structure r ℚ, X.IsSymm → (D₀ : ℚ) • X - (of fun i j => ((χ i j).map (Int.cast : ℤ → ℚ) * X).trace) ∈ L :=
    fun X x => mem_extension_implies_mem (K := ℚ) (ho ℚ X x)
  have closure_under_ops_3 : ∀ X : neighborhood_structure r ℚ, X.IsSymm → (∀ i j, ((χ i j).map (Int.cast : ℤ → ℚ) * X).trace = 0) → X ∈ L := fun X x h => by
    have := hq X x
    rwa [show (of fun i j => ((χ i j).map (Int.cast : ℤ → ℚ) * X).trace) = 0 from Matrix.ext h, sub_zero,
      Submodule.smul_mem_iff _ D2] at this
  have witt_trunc_lift : ∀ a b : theta_series_lie_algebra.is_product_function g r ℚ, (bilinear_form_from_column ℚ a b).IsSymm := fun a b => ((m1 g r).1 ℚ 0 0 0 0 0 a b 0 0).2.2.2.1
  have bL : ∀ a b, symplectic_structure D P' a → symplectic_structure D P' b → bilinear_form_from_column ℚ a b ∈ L := fun a b x y =>
    closure_under_ops_3 _ (witt_trunc_lift a b) fun i j => integer_matrix_one _ (hχ i j).2.2.2 a b x y
  obtain ⟨pr, r1, r2, minimum_exponential_sum_implies_zero_derivative⟩ : ∃ pr : theta_series_lie_algebra.is_product_function g r ℚ →ₗ[ℚ] theta_series_lie_algebra.is_product_function g r ℚ, (∀ w, symplectic_structure D P' (pr w)) ∧
      (∀ w, cauchy_approximation (P'.map (Int.castRingHom ℚ)) w = (D : ℚ) • pr w) ∧ ∀ w, is_clearable_by_scaling 1 w → is_clearable_by_scaling D (pr w) :=
    ⟨(D : ℚ)⁻¹ • cauchy_approximation (P'.map (Int.castRingHom ℚ)), fun w => by
      rw [LinearMap.smul_apply, ← map_smul]; exact idempotent_matrix_eigenvalue pj'.2.1 _, fun w => (smul_inv_smul₀ D1 _).symm,
      fun w ⟨_, W, e⟩ => ⟨pj.1, cauchy_approximation P' W, by
        rw [Nat.cast_one, one_smul] at e
        rw [LinearMap.smul_apply, smul_inv_smul₀ D1, ← e]; exact vec_mat_map_ring_hom (Int.castRingHom ℚ) P' W⟩⟩
  obtain ⟨p, s, hs, hw⟩ := (stabilizer_axioms g r T' mm.tgt).1
  obtain ⟨n₁, -, v1, decomposition_with_commuting_factors⟩ := spiece_action_decomposition E (one_mem _) p hs mm.tgt
  have matrix_conjugate := (galois_analytic_div g r _ (block_matrix_property E (one_mem _) p hs)).2.2.1 ⊥ T' mm.tgt
  rw [show toR (1 : matrix_over g ℚ) = 1 from height_bounds_and_theta_series_approximation.G.map_one_matrix_lie_subalgebra_constructions_and_rational_maps, Matrix.one_mul] at v1 decomposition_with_commuting_factors
  generalize mobius_transform_matrix_quadratic_form_bounds (six_zero_instance 1 p s) T' = T₁ at hw n₁ v1 decomposition_with_commuting_factors matrix_conjugate
  have a₁ := ((transfer_integral_closure g r).2.2 T₁ n₁).1
  obtain ⟨t₁, le₁, e₁, -⟩ := (stabilizer_axioms g r T₁ n₁).2.2.1 _ a₁.2.1 (LieSubalgebra.le_normalizer _ hw)
  obtain ⟨-, boolean_component_weight, hss⟩ := ((stabilizer_axioms g r T₁ n₁).2.1 _ _ _ t₁).1.1 (by rw [← e₁ hw]; exact a₁)
  have mem : ∀ (c : ℤ) v X, submodule_of_sub (c : ℚ) 0 (v + (c : ℚ) • p) (X + bilinear_form_from_column ℚ p v + (2 * c : ℚ) • s) ∈ theta_series_lie_algebra.minimal_sub_object T₁ →
      submodule_of_sub (c : ℚ) 0 v X ∈ combined_lie_algebra ⊥ T' := fun c v X h => (matrix_conjugate _).2 (by
    rw [conjugation_transform_law E (one_mem _) p hs c height_bounds_and_theta_series_approximation.G.zero_is_central]
    simpa [bilinear_map_equality, combined_lie_algebra] using le_sup_left (b := pair_well_formed g ⊥) h)
  have h_prob_indep_16 : poly_q_is (theta_series_lie_algebra.minimal_sub_object T₁) ≤ B'.comap (mulLeftLinearMap _ ℚ (omega_is_good γ.1)) := fun v h => (hB' v).2 (eigenvalue_condition_iff.2
    (sub_eq_zero.1 (Matrix.ext fun i j => rational_divisible_by_all_naturals_is_zero fun N triangular_action_conditions => by
      obtain ⟨b, z, n, -, hz, -, e, -⟩ := k 0 v (-bilinear_form_from_column ℚ p v) (mem _ _ _ (by
        simpa using le₁ ((mk_false_characterization E t₁).2 ⟨0, zero_mem _, v, h, 0, zero_mem _, rfl⟩))) N triangular_action_conditions
      obtain ⟨x, hx⟩ := (membership_char_q_scaled.1 hz).2 i j
      simp only [Int.cast_zero, zero_smul, sub_zero] at e
      exact ⟨x, by rw [e, hx]; simp⟩)).symm)
  have lL : p_ne_two_jet_integral_uniqueness (theta_series_lie_algebra.minimal_sub_object T₁) ≤ L := fun S h => closure_under_ops_3 S (t₁.2.1 S h) fun i j => rational_divisible_by_all_naturals_is_zero fun N triangular_action_conditions => by
    obtain ⟨b, z, n, -, -, -, -, e⟩ := k 0 0 S (mem _ _ _ (by
      simpa using le₁ ((mk_false_characterization E t₁).2 ⟨0, zero_mem _, 0, zero_mem _, S, h, rfl⟩))) N triangular_action_conditions
    simpa using e _ (hχ i j).2.2.2
  have g_at_base := k 1 (-p) (-((2 : ℚ) • s)) (mem _ _ _ (by simpa [bracket_self_zero_bounded_integer_lifts_and_rational_submodules, central_element] using hw))
  simp only [Int.cast_one, one_smul, r2, ← smul_sub] at g_at_base
  obtain ⟨w, embed_torsion⟩ : ∃ w, -p - pr (-p) = w := ⟨_, rfl⟩
  have bound_n_H : ∀ b z (N : ℕ), (D : ℚ) • (-p - b - pr (-p - b)) = (N : ℚ) • z → b = w - (D : ℚ)⁻¹ • (N : ℚ) • z + pr b :=
    fun b z N e => by rw [← e, inv_smul_smul₀ D1, ← embed_torsion, map_sub]; abel
  have downward_map : is_clearable_by_scaling D w := by
    obtain ⟨b, z, -, hb, hz, -, e, -⟩ := g_at_base 1 one_pos
    have := ((hb.divisibility_lift_from_elements pj.1 (one_dvd _)).sub_2 (minimum_exponential_sum_implies_zero_derivative b hb)).add ((hz.bounded_div_instance pj.1).divisibility_lift_from_elements pj.1 (by simp))
    nth_rewrite 1 [bound_n_H b z 1 e] at this
    simpa using this
  have avg_det := Nat.mul_pos pj.1 pj.1
  obtain ⟨X, teichmuller_lift_zero_teichmuller_lift_aggregation⟩ : ∃ X, -((2 : ℚ) • s) + bilinear_form_from_column ℚ (-p) w = X := ⟨_, rfl⟩
  have approximation_step_ten : X.IsSymm := teichmuller_lift_zero_teichmuller_lift_aggregation ▸ (hs.smul _).neg.add (witt_trunc_lift _ _)
  obtain ⟨Ω, eΩ⟩ : ∃ Ω, (of fun i j => ((χ i j).map (Int.cast : ℤ → ℚ) * X).trace) = Ω := ⟨_, rfl⟩
  have h_clearable_scaling : is_clearable_by_scaling (D * D) Ω := eΩ ▸ membership_char_q_scaled.2 ⟨avg_det, fun i j => by
    obtain ⟨q, q0, V, eval_at_point_derivation_wronskian_galois_invariance⟩ := exists_denominator_bound_for_rational_matrix (-p)
    obtain ⟨b, z, n, hb, hz, hn, e, e'⟩ := g_at_base q q0
    obtain ⟨x, hx⟩ := e' _ (hχ i j).2.2.2
    obtain ⟨y, hy⟩ := (((hn.divisibility_lift_from_elements avg_det (one_dvd _)).add ((((is_clearable_by_scaling.int V).make_tuple hz).bounded_div_instance pj.1).divisibility_lift_from_elements avg_det (by simp))).sub_2
      (downward_map.make_tuple (minimum_exponential_sum_implies_zero_derivative b hb))).trace (χ i j)
    have : X = (-((2 : ℚ) • s) + bilinear_form_from_column ℚ (-p) b - n) + (n + (D : ℚ)⁻¹ • bilinear_form_from_column ℚ (V.map Int.cast) z - bilinear_form_from_column ℚ w (pr b)) -
        bilinear_form_from_column ℚ (pr (-p)) (pr b) := by
      rw [← teichmuller_lift_zero_teichmuller_lift_aggregation, eval_at_point_derivation_wronskian_galois_invariance]
      exact tensor_product_algebraic_identity (bound_n_H b z q e) embed_torsion _ _
    refine ⟨(D * D : ℕ) * (q * x) + y, ?_⟩
    rw [of_apply, this, Matrix.mul_sub, Matrix.mul_add, trace_sub, trace_add, hx, integer_matrix_one _ (hχ i j).2.2.2 _ _ (r1 _) (r1 _),
      sub_zero, mul_add, ← hy]
    push_cast
    rfl⟩
  obtain ⟨c₀, sc, col_dot_symm, e_map_i_idempotent⟩ : ∃ c₀ : neighborhood_structure r ℚ, c₀.IsSymm ∧ is_clearable_by_scaling (2 * D₀ * (D * D)) c₀ ∧ (2 : ℚ)⁻¹ • X - c₀ ∈ L := by
    refine ⟨((2 * D₀ : ℕ) : ℚ)⁻¹ • Ω, IsSymm.smul (eΩ ▸ IsSymm.ext fun i j => by rw [of_apply, of_apply, (hχ i j).2.1]) _,
      h_clearable_scaling.bounded_div_instance (by omega), ?_⟩
    have := L.smul_mem ((2 * D₀ : ℕ) : ℚ)⁻¹ (hq X approximation_step_ten)
    rwa [eΩ, smul_sub, smul_smul, show ((2 * D₀ : ℕ) : ℚ)⁻¹ * D₀ = 2⁻¹ by push_cast; field_simp] at this
  have h_gamma_bound_2 := ((E.fr.hL2 g).2.1 γ).1
  have h_symplectic_mem := SymplecticGroup.mem_iff'.1 h_gamma_bound_2
  have three_way_shifted_sum : principal_element_conditions h_finite_sub B' L := ⟨mem_A_j_div_mem_A_j.2.1, t.1.2.1, st, fun a x b y => by
    rw [← mul_nonsing_inv_cancel_left _ a (SymplecticGroup.symplectic_det h_gamma_bound_2)] at x ⊢
    rw [← mul_nonsing_inv_cancel_left _ b (SymplecticGroup.symplectic_det h_gamma_bound_2)] at y ⊢
    change symplectic_form_pair _ _ ∈ L
    rw [bilinear_form_scaled_by_congruence (h_symplectic_mem.trans (one_smul ℚ _).symm), one_smul]
    exact bL _ _ ((hB' _).1 x) ((hB' _).1 y)⟩
  obtain ⟨n₂, t2, v2, semisimple_ad_reach_zero⟩ := spiece_action_decomposition E h_gamma_bound_2 (omega_is_good γ.1 * -w) sc.neg mm.tgt
  have y0_in_domain_X : abs_ev T' + matrix_map_K_to_C ℝ (-w) ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ (B'.comap (mulLeftLinearMap _ ℚ (omega_is_good γ.1))) := by
    have := add_mem (monotone_bounded_integer_lifts_and_rational_submodules h_prob_indep_16 boolean_component_weight) (map_mem_extension (A := pr (-p)) ((hB' _).2 (r1 _)))
    rwa [v1, add_assoc, show map_to_real_x p = matrix_map_K_to_C ℝ p from rfl, ← height_bounds_and_theta_series_approximation.G.map_add_matrix, show p + pr (-p) = -w by rw [← embed_torsion]; abel] at this
  have q_bracket_bound : map_to_real_x (omega_is_good γ.1 * -w) = toR (omega_is_good γ.1) * matrix_map_K_to_C ℝ (-w) := height_bounds_and_theta_series_approximation.G.matrix_cast_mul _ _
  have up : (D + 2) ^ cS ≤ (Y + 2) ^ c := le_trans (by gcongr) ((Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans hc))
  refine ⟨_, _, h_finite_sub, B', block_matrix_property E h_gamma_bound_2 _ sc.neg, denominator_clearing_block_matrix ((is_clearable_by_scaling.int γ.1).divisibility_lift_from_elements col_dot_symm.1 (one_dvd _))
    (((is_clearable_by_scaling.int γ.1).mul downward_map.neg_2).divisibility_lift_from_elements col_dot_symm.1 ⟨2 * D₀ * D, by ring⟩) col_dot_symm.neg_2,
    le_trans (by gcongr) ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hc)),
    ⟨three_way_shifted_sum, bound_matrix_monotone s1 up, bound_matrix_monotone s2 up, bound_matrix_monotone t.2.2.2 (by omega)⟩, ((stabilizer_axioms g r _ n₂).2.1 _ _ _ three_way_shifted_sum).1.2
      ⟨by rw [t2, ← (E.fr.hL2 g).1]; exact mem_A_j_div_mem_A_j, ?_, ?_⟩⟩
  · rw [v2, q_bracket_bound, ← Matrix.mul_add]
    exact linear_map_preserves_extension (mulLeftLinearMap _ ℝ (toR (omega_is_good γ.1))) _ (fun a x => by
      have := map_mem_extension (K := ℝ) (U := B') (A := omega_is_good γ.1 * a) x
      rwa [height_bounds_and_theta_series_approximation.G.matrix_cast_mul] at this) _ y0_in_domain_X
  · have bound_iterated : bilinear_form_from_column ℝ (matrix_map_K_to_C ℝ (pr (-p))) (abs_ev T' + matrix_map_K_to_C ℝ (-w)) ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ L := linear_map_preserves_extension (bilinear_form_from_column ℝ _) _
      (fun a x => tensor_product_base_change (K := ℝ) _ a ▸ map_mem_extension (bL _ a (r1 _) ((hB' a).1 x))) _ y0_in_domain_X
    have k_leq_R_bound := add_mem (monotone_bounded_integer_lifts_and_rational_submodules lL hss) (height_bounds_and_theta_series_approximation.G.real_matrix_lifts_to_complex.2 (add_mem (map_mem_extension (K := ℝ) e_map_i_idempotent) (Submodule.smul_mem _ (2 : ℝ)⁻¹ bound_iterated)))
    have card_le_two_pow_T : make_tuple (toR (omega_is_good γ.1) * matrix_map_K_to_C ℝ (-w)) (toR (omega_is_good γ.1) * abs_ev T') = bilinear_form_from_column ℝ (matrix_map_K_to_C ℝ (-w)) (abs_ev T') :=
      (bilinear_form_scaled_by_congruence (k := 1) (by
        have := congrArg (matrix_map_K_to_C ℝ) h_symplectic_mem
        rw [height_bounds_and_theta_series_approximation.G.matrix_cast_mul, height_bounds_and_theta_series_approximation.G.matrix_cast_mul, height_bounds_and_theta_series_approximation.G.map_all_ones_matrix] at this
        exact this.trans (one_smul _ _).symm) _ _).trans (one_smul _ _)
    rwa [semisimple_ad_reach_zero, q_bracket_bound, card_le_two_pow_T, quadratic_form_decomposition_identity embed_torsion teichmuller_lift_zero_teichmuller_lift_aggregation, ← add_assoc, ← decomposition_with_commuting_factors]
end theta_series_lie_algebra.derivation_eval_structure
