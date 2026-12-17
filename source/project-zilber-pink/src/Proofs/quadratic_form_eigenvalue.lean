import Proofs.parametrized_independent_family
import Proofs.hecke_eigenvector_construction
import Proofs.adjugate_matrix_idempotent
import Proofs.rational_span_characterization
import Proofs.lie_algebra_entry_bound

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.analytic_diophantine_approximation.algebraic_structure_lift
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic Matrix Complex Finset
open matrix_quadratic_form_bounds (int_matrix_to_real_matrix_quadratic_form_bounds)

theorem pi_single_one_degree_bound : congruence_entry_bound := fun n R Q U χ χ' g l d b w w' i j => by
  have p : (0 : ℝ) < R := Nat.cast_pos.2 (lt_of_lt_of_le (by decide) g)
  obtain ⟨C, c, H⟩ := matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.matrix_entry_bound_pair (κ := Fin n) matrix_quadratic_form_bounds.condition_implies_tau_property_matrix_quadratic_form_bounds (c := 1 / R) (by positivity) (approximation_growth_bounds.growth_param_conditions.E g 1)
    (by rw [Fintype.card_sum, Fintype.card_fin]; exact approximation_growth_bounds.le_one_of_le_enum g ((approximation_growth_bounds.Le.add (.le_of_le_R l) (.le_of_le_R l) : approximation_growth_bounds.Le 1 R _).mono))
    (by rw [one_div, inv_inv]; exact approximation_growth_bounds.le_R_implies_le_E_real 1 le_rfl)
  have m : ∀ A : sq_matrix n ℤ, int_matrix_to_real_matrix_quadratic_form_bounds (U.det • A) = (U.det : ℝ) • int_matrix_to_real_matrix_quadratic_form_bounds A := fun A => Matrix.ext fun _ _ => Int.cast_mul _ _
  have o : int_matrix_to_real_matrix_quadratic_form_bounds (1 : sq_matrix n ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  have t : ∀ A B : sq_matrix n ℤ, int_matrix_to_real_matrix_quadratic_form_bounds A * int_matrix_to_real_matrix_quadratic_form_bounds B = int_matrix_to_real_matrix_quadratic_form_bounds (A * B) := fun A B => (Matrix.map_mul (f := Int.castRingHom ℝ)).symm
  have b' : |(U.det : ℝ)| ≤ R := by exact_mod_cast b
  have := H _ Q χ' χ (U.det • U) U.adjugate (2 * (R * R * R)) w' w (by positivity)
    (by rw [mul_assoc, t, mul_adjugate, m, m, o, transpose_mul, w.1.eq, transpose_smul, mul_smul_comm, smul_mul_assoc, mul_one]) (by
      rw [m, mul_smul_comm, t, adjugate_mul, m, o, trace_smul, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, smul_eq_mul,
        ← mul_assoc _ _ (n : ℝ), ← abs_mul_abs_self (U.det : ℝ)]
      gcongr) i j
  rw [approximation_growth_bounds.E_add_cancel] at c
  have a := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.E_geq_R_monotone_lower_bound 6 R)
  have y : approximation_growth_bounds.E 6 R * (2 * (R * R * R)) ≤ A 1 R := (approximation_growth_bounds.approximate_function g ((approximation_growth_bounds.Le.le_of_le_R le_rfl).mul (approximation_growth_bounds.Le.mul .rational_num_bound
    (((a 0).mul (a _)).mul (a _)))).mono).trans (single_finsupp_probabilistic_independence_bounds g (by unfold growth_param_conditions at g; nlinarith))
  have z : |(U.det • U) i j| ≤ (approximation_growth_bounds.E 6 R * (2 * (R * R * R)) : ℕ) := by
    exact_mod_cast this.trans (mul_le_mul_of_nonneg_right c (by positivity))
  rw [Matrix.smul_apply, smul_eq_mul, abs_mul] at z
  exact (le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs d)).trans (z.trans (Int.ofNat_le.2 y))

variable {D : data_bundle_almost_complex_lattice_automorphic} {x x' y h f : vec_2 D.n ℝ}
theorem quadratic_form_matrix_repr (y w : vec_2 D.n ℝ) : prime_power_vanishing D y (unit_conjugate w) = w ⬝ᵥ D.real_quadratic_operator y *ᵥ w := by
  rw [prime_power_vanishing, ← mat_vec_mul_commutes_real_embedding]; simp [unit_conjugate, dotProduct]
theorem module_map_preserves_step_bound (x : vec_2 D.n ℝ) : ∃ C : ℝ, ∀ v, prime_power_vanishing D x v ≤ C * ‖v‖ ^ 2 := by
  refine ⟨∑ i, ∑ j, ‖(D.real_quadratic_operator x).map ofReal i j‖, fun v => (re_le_norm _).trans ((norm_sum_le _ _).trans ?_)⟩
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [norm_mul, Pi.star_apply, norm_star, sq, mul_comm, ← mul_assoc, sum_mul]
  exact mul_le_mul ((norm_sum_le _ _).trans (sum_le_sum fun j _ => (norm_mul _ _).trans_le
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (norm_nonneg _)))) (norm_le_pi_norm v i) (norm_nonneg _) (by positivity)
theorem pair_height_add (m : y ∈ special_mu_set D.L) (u w : vec_2 D.n ℝ) : 2 * (w ⬝ᵥ transpose_relation D.L ℝ *ᵥ u) ≤ u ⬝ᵥ D.real_quadratic_operator y *ᵥ u + w ⬝ᵥ D.real_quadratic_operator y *ᵥ w := by
  have p : 0 ≤ (u + left_mult_conjugation D.L y *ᵥ w) ⬝ᵥ D.real_quadratic_operator y *ᵥ (u + left_mult_conjugation D.L y *ᵥ w) := m.2.posSemidef.dotProduct_mulVec_nonneg _
  have s : ∀ a b, a ⬝ᵥ D.real_quadratic_operator y *ᵥ b = b ⬝ᵥ D.real_quadratic_operator y *ᵥ a := fun a b => by
    rw [dotProduct_mulVec, ← mulVec_transpose, show (D.real_quadratic_operator y)ᵀ = D.real_quadratic_operator y from m.2.1, dotProduct_comm]
  have e : ∀ v, D.real_quadratic_operator y *ᵥ v = -(transpose_relation D.L ℝ *ᵥ left_mult_conjugation D.L y *ᵥ v) := fun v => by rw [mulVec_mulVec, ← neg_mulVec]; rfl
  rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, s (_ *ᵥ w) u, e (_ *ᵥ w), mulVec_mulVec w, left_mult_involution m.1, one_mulVec,
    dotProduct_neg, dotProduct_neg, dot_product_symmetry u, dot_product_symmetry (_ *ᵥ w)] at p
  rw [e w, dotProduct_neg]
  linarith
section
variable {ι : Type} {r : ι → vec_2 D.n ℝ} {s t u : ι} (e : r u = r s + r t)
  (hr : ∀ s t u, ad D.L ℝ (r s) *ᵥ r t = 0 ∧ ad D.L ℝ (r s) * ad D.L ℝ (r t) * ad D.L ℝ (r u) = 0)
include hr e
theorem relation_transitivity_scaled {w : ℂ} (hx : x ∈ D.X) (p : D.structure_morphism_data (w • unit_conjugate (r t)) x x') (q : D.structure_morphism_data (w • unit_conjugate (r s)) x' y) : D.structure_morphism_data (w • unit_conjugate (r u)) x y := by
  obtain ⟨A1, -, coeff_map_ideal_image⟩ := eventual_algebraicity_holds D
  have m : ∀ a, ad D.L ℂ (w • unit_conjugate a) = w • ofRealHom.mapMatrix (ad D.L ℝ a) := fun a => by rw [ad_smul_linear_bilinear_symplectic_bounds, ad_complex_lifts_real]; rfl
  have z : ∀ s t u, ad D.L ℂ (w • unit_conjugate (r s)) * ad D.L ℂ (w • unit_conjugate (r t)) * ad D.L ℂ (w • unit_conjugate (r u)) = 0 := fun s t u => by
    simp only [m, smul_mul_assoc, mul_smul_comm, ← map_mul, (hr _ _ _).2, map_zero, smul_zero]
  have k : Commute (ad D.L ℂ (w • unit_conjugate (r s))) (ad D.L ℂ (w • unit_conjugate (r t))) := by
    rw [m, m]
    exact ((Commute.map (sub_eq_zero.1 (by rw [← ad_antisymmetry_lie_algebra_adjoint_properties, (hr s t s).1, ad_zero_simultaneous_diagonalization_lie])) _).smul_left _).smul_right _
  have := (((coeff_map_ideal_image x hx).2.2.2 _ x' (A1 _ ((pow_three' _).trans (z t t t))) p).2.1 _ y (A1 _ ((pow_three' _).trans (z s s s)))).1 q
  rwa [show D.e2 (w • unit_conjugate (r s)) * D.e2 (w • unit_conjugate (r t)) = D.e2 (w • unit_conjugate (r u)) from (truncated_expansion_additive k (z _ _ _) (z _ _ _)).symm.trans
    (congrArg truncated_expansion (by rw [e, m, m, m, ad_additive_adjoint_structure_constants, map_add, smul_add]))] at this
theorem sum_le_pow_succ (p : transcendence_setup_transcendence_approximation_main (r s)) (q : transcendence_setup_transcendence_approximation_main (r t)) : transcendence_setup_transcendence_approximation_main (r u) := fun w a x b =>
  let ⟨_, c⟩ := q w a x b; (p w a _ c.1).imp fun _ => relation_transitivity_scaled e hr b c
theorem mem_open_map_mul (g_at_base : eventually_good_tower_exists) (matrix_right_inverse : adjoin_range_T) (s1 : zero_block_matrix) (p : transcendence_setup_transcendence_approximation_main (r s)) (q : transcendence_setup_transcendence_approximation_main (r t)) (T : principal_element_conditions (r u) h f) : ad D.L ℝ h *ᵥ r s = (2 : ℝ) • r s := by
  refine ad_h_eigenvalue_two T fun l hl w o => ?_
  by_contra z
  obtain ⟨_, G⟩ := g_at_base D
  obtain ⟨b, G, -⟩ := G.exists
  have x0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨C, c⟩ := module_map_preserves_step_bound D.y₀
  obtain ⟨R, hR⟩ := exists_nat_ge (max (max (b : ℝ) (b * C)) (max ‖r u‖ (max ‖h‖ ‖f‖)))
  simp only [max_le_iff, Nat.cast_le] at hR
  obtain ⟨B, e_base_sequence, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ iterated_power_tower_bounded_height_finiteness 4 R * ‖w‖ ^ 2 = B := ⟨_, by positivity, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ, μ * (w ⬝ᵥ transpose_relation D.L ℝ *ᵥ r s) = B + 1 := ⟨_, div_mul_cancel₀ _ z⟩
  obtain ⟨τ, h_intro_56, hτ⟩ : ∃ τ : ℝ, 0 < τ ∧ μ ^ 2 * A 1 b + B + 1 = τ := ⟨_, by positivity, rfl⟩
  have im : 0 ≤ (I * τ).im := by simpa using h_intro_56.le
  obtain ⟨x', a1⟩ := q _ im _ x0
  obtain ⟨y, a2⟩ := p _ im _ a1.1
  have my := connectedComponentIn_subset _ _ a2.1
  have bound_iterated := (matrix_right_inverse D b _ G ((pow_three' _).trans (hr s s s).2) p τ h_intro_56.le _ a1.1 y a2).2
  have k_leq_R_bound := s1 D R _ h f y τ (le_trans G.submatrix_2.1 hR.1.1) ⟨G.submatrix_2.2.1.trans hR.1.1, fun i j k => (G.submatrix_2.2.2 i j k).trans (Int.ofNat_le.2 hR.1.1)⟩
    my T hR.2.1 hR.2.2.1 hR.2.2.2 h_intro_56.le (fun v => ((matrix_right_inverse D b _ G T.1 (sum_le_pow_succ e hr p q) τ h_intro_56.le _ x0 y (relation_transitivity_scaled e hr x0 a1 a2)).1 v).trans
      ((mul_le_mul_of_nonneg_left (c v) b.cast_nonneg).trans ((mul_assoc _ _ _).ge.trans
        (mul_le_mul_of_nonneg_right hR.1.2 (sq_nonneg _))))) l w o
  have card_le_two_pow_T := pair_height_add my ((τ * μ) • r s) w
  rw [quadratic_form_matrix_repr] at bound_iterated k_leq_R_bound
  have block_matrix_assembly := (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (show 1 ≤ 1 + τ by linarith) hl)
    (my.2.posSemidef.dotProduct_mulVec_nonneg w)).trans k_leq_R_bound
  rw [_root_.zpow_neg_one, mul_inv_le_iff₀ (by positivity), hB] at block_matrix_assembly
  simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at card_le_two_pow_T
  rw [mul_assoc τ, hμ] at card_le_two_pow_T
  have le_two_pow_T : w ⬝ᵥ D.real_quadratic_operator y *ᵥ w ≤ B * (1 + τ) := block_matrix_assembly
  nlinarith [mul_le_mul_of_nonneg_left bound_iterated (sq_nonneg μ), mul_nonneg e_base_sequence h_intro_56.le]
end

theorem specialized_vector {h w : vec_2 D.n ℚ} {l : ℤ} : eigenvector_condition_analytic_diophantine_approximation (int_to_rat_coe h) l (int_to_rat_coe w) ↔ ad D.L ℚ h *ᵥ w = (l : ℚ) • w := by
  rw [eigenvector_condition_analytic_diophantine_approximation, ad_real_mulVec_coe, funext_iff, funext_iff]
  simp only [int_to_rat_coe, Pi.smul_apply, smul_eq_mul]
  norm_cast
theorem so3_basis (g_at_base : eventually_good_tower_exists) (matrix_right_inverse : adjoin_range_T) (s1 : zero_block_matrix) : rational_basis_decomposition := fun D R a N g s coordinate_cell p => by
  have q0 : map_to_real_x (0 : sq_matrix D.n ℚ) = 0 := Matrix.map_zero _ Rat.cast_zero
  have c0 : int_to_rat_coe (0 : vec_2 D.n ℚ) = 0 := funext fun _ => Rat.cast_zero
  have diagonal_torus_element_root_group_frobenius : ∀ s t u : Finset (Fin a), ad D.L ℚ (∑ j ∈ s, N j) * ad D.L ℚ (∑ j ∈ t, N j) * ad D.L ℚ (∑ j ∈ u, N j) = 0 :=
    fun s t u => by simp only [ad_finset_sum, sum_mul, mul_sum, (coordinate_cell.2.2 _ _ _).2, sum_const_zero]
  have hr : ∀ s t u : Finset (Fin a), ad D.L ℝ (int_to_rat_coe (∑ j ∈ s, N j)) *ᵥ int_to_rat_coe (∑ j ∈ t, N j) = 0 ∧
      ad D.L ℝ (int_to_rat_coe (∑ j ∈ s, N j)) * ad D.L ℝ (int_to_rat_coe (∑ j ∈ t, N j)) * ad D.L ℝ (int_to_rat_coe (∑ j ∈ u, N j)) = 0 := fun s t u =>
    ⟨by simp only [ad_real_mulVec_coe, ad_finset_sum, sum_mulVec, mulVec_sum, fun i j => (coordinate_cell.2.2 i j i).1, sum_const_zero, c0],
      by simp only [ad_real_commutes_with_coe, ← rat_det_mul, diagonal_torus_element_root_group_frobenius, q0]⟩
  have embed_to_r_vector : ∀ t : Finset (Fin a), transcendence_setup_transcendence_approximation_main (int_to_rat_coe (∑ j ∈ t, N j)) := fun t => by
    induction t using Finset.cons_induction with
    | empty =>
      refine fun w _ x m => ⟨x, m, ?_⟩
      rw [sum_empty, c0, show unit_conjugate (0 : vec_2 D.n ℝ) = 0 from rfl, smul_zero, e2, ad_zero_simultaneous_diagonalization_lie]
      simp
    | cons k t m ih =>
      have := sum_le_pow_succ (s := {k}) (t := t) (u := cons k t m) (by rw [sum_cons, sum_singleton, coe_add_2]) hr (by rw [sum_singleton]; exact p k) ih
      exact this
  have period_domain_implies_product_expansion : ∀ (u : Finset (Fin a)) h f, irreducible_triple_structure (∑ j ∈ u, N j) h f → ∀ t ⊆ u, eigenvector_condition_analytic_diophantine_approximation (int_to_rat_coe h) 2 (int_to_rat_coe (∑ j ∈ t, N j)) := fun u h f T t m => by
    have := mem_open_map_mul (u := u) (s := t) (t := u \ t) (h := int_to_rat_coe h) (f := int_to_rat_coe f) (by rw [← coe_add_2, add_comm, sum_sdiff m]) hr g_at_base matrix_right_inverse s1 (embed_to_r_vector _) (embed_to_r_vector _)
      ⟨(pow_three' _).trans (hr u u u).2, by rw [ad_real_mulVec_coe, T.2.1], by simpa only [eigenvector_condition_analytic_diophantine_approximation, Int.cast_ofNat] using (specialized_vector (l := 2)).2 T.2.2.1,
        by simpa only [eigenvector_condition_analytic_diophantine_approximation, Int.cast_neg, Int.cast_ofNat, neg_smul] using (specialized_vector (l := -2)).2 (T.2.2.2.trans (neg_smul _ _).symm)⟩
    simpa only [eigenvector_condition_analytic_diophantine_approximation, Int.cast_ofNat] using this
  obtain ⟨h, f, P, l, h1, h2, h3, h4, H⟩ := integrality_transfer_through_injective_map g s coordinate_cell.1 (e := fun k => ∑ j ∈ Iic k, N j) (fun k i => by
    rw [Finset.sum_apply]
    exact B.bounded_at_level.approximate_function (k := 0) g ⟨_, B.theorem_height_additivity _ fun j => rational_predicate_implication (coordinate_cell.2.1 j i), ((approximation_growth_bounds.Le.le_of_le_R (j := 0) le_rfl).add (.le_of_le_R le_rfl)).pow
      (.le_of_le_R ((card_le_univ _).trans ((Fintype.card_fin a).trans_le coordinate_cell.1)))⟩) (fun k => (pow_three' _).trans (diagonal_torus_element_root_group_frobenius _ _ _))
    fun k h f T j m => specialized_vector.1 (period_domain_implies_product_expansion _ h f T _ (Iic_subset_Iic.2 m))
  exact ⟨h, f, P, l, h1, h2, h3, h4, fun k => ⟨(H k).1, fun j m => by
    simpa only [sum_singleton] using period_domain_implies_product_expansion _ _ _ (H k).1 {j} (by simpa using m),
    fun j => specialized_vector.2 (((H k).2.1 j).trans (zero_smul ℚ _).symm), fun i => ⟨specialized_vector.2 ((H k).2.2 i).1, ((H k).2.2 i).2⟩⟩⟩

end fast_growing_bounds_algebraic.analytic_diophantine_approximation.algebraic_structure_lift
