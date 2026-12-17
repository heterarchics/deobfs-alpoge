import Proofs.parametrized_independent_family
import Proofs.norm_bounds_approximation

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.analytic_diophantine_approximation.nilpotent_adjoint_growth_bounds
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L Matrix Finset
open Complex (I ofReal)
variable {n a X k k' : ℕ}
variable {D : data_bundle_almost_complex_lattice_automorphic} {N : Fin a → vec_2 D.n ℚ} {R : ℕ} {x y y' w : vec_2 D.n ℝ}

theorem ad_compat_cast (z : V a) : ad D.L ℂ (cone_vector N z) = ∑ j, z j • (Rat.castHom ℂ).mapMatrix (ad D.L ℚ (N j)) := by
  simp only [cone_vector, ad_finset_sum, ad_smul_linear_bilinear_symplectic_bounds]
  refine sum_congr rfl fun j _ => congrArg _ (Matrix.ext fun p q => ?_)
  simp [ad, unit_conjugate, int_to_rat_coe, Matrix.sum_apply]
theorem sum_bounded_by_next_growth (h : nilpotent_triple_condition R N) (z z' h_inductive_2 : V a) : ad D.L ℂ (cone_vector N z) * ad D.L ℂ (cone_vector N z') * ad D.L ℂ (cone_vector N h_inductive_2) = 0 := by
  simp only [ad_compat_cast, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, ← map_mul, (h.2.2 _ _ _).2, map_zero, smul_zero, sum_const_zero]
theorem add (h : nilpotent_triple_condition R N) (z z' : V a) : D.e2 (cone_vector N (z + z')) = D.e2 (cone_vector N z) * D.e2 (cone_vector N z') := by
  have k : Commute (ad D.L ℂ (cone_vector N z)) (ad D.L ℂ (cone_vector N z')) := by
    rw [ad_compat_cast, ad_compat_cast]
    refine Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => ((Commute.map ?_ _).smul_left _).smul_right _
    exact sub_eq_zero.1 (by rw [← ad_antisymmetry_lie_algebra_adjoint_properties, (h.2.2 i j i).1, ad_zero_simultaneous_diagonalization_lie])
  show truncated_expansion _ = truncated_expansion _ * truncated_expansion _
  rw [← truncated_expansion_additive k (sum_bounded_by_next_growth h _ _ _) (sum_bounded_by_next_growth h _ _ _)]
  simp only [ad_compat_cast, Pi.add_apply, add_smul, sum_add_distrib]
theorem swap_sum_components (h : nilpotent_triple_condition R N) (hx : x ∈ D.X) {z z' : V a} (t : D.structure_morphism_data (cone_vector N z) x y) : D.structure_morphism_data (cone_vector N z') y y' ↔ D.structure_morphism_data (cone_vector N (z' + z)) x y' := by
  have property_N := fun z => (eventual_algebraicity_holds D).1 (cone_vector N z) ((pow_three' _).trans (sum_bounded_by_next_growth h z z z))
  have := (((eventual_algebraicity_holds D).2.2 x hx).2.2.2 _ y (property_N z) t).2.1 _ y' (property_N z')
  rwa [← add h] at this
theorem ad_trace_zero (hx : x ∈ D.X) : D.structure_morphism_data (cone_vector N 0) x x := ⟨hx, by simp [cone_vector, e2, ad_zero_simultaneous_diagonalization_lie]⟩
theorem ex (h : nilpotent_triple_condition R N) (embed_to_r_vector : ∀ j, transcendence_setup_transcendence_approximation_main (int_to_rat_coe (N j))) (hx : x ∈ D.X) (z : V a) (i : ∀ j, 0 ≤ (z j).im) : ∃ y, D.structure_morphism_data (cone_vector N z) x y := by
  rw [← univ_sum_single z]
  refine Finset.induction_on univ ⟨x, ad_trace_zero hx⟩ fun j s u ⟨y, t⟩ => ?_
  obtain ⟨y', t'⟩ := embed_to_r_vector j _ (i j) y t.1
  exact ⟨y', sum_insert (f := fun j => Pi.single j (z j)) u ▸ (swap_sum_components h hx t).1 (by simpa [cone_vector, Pi.single_apply] using t')⟩
theorem gamma_in_level3_implies (c : ℂ) (r : Fin a → ℝ) : (cone_vector N fun j => c * r j) = c • unit_conjugate (U (int_to_rat_coe ∘ N) r) := funext fun i => by
  simp [cone_vector, U, unit_conjugate, mul_sum, mul_assoc]
theorem unit_l_adic_element {r : Fin a → ℝ} : flow_relation (int_to_rat_coe ∘ N) r x y ↔ D.structure_morphism_data (cone_vector N fun j => I * r j) x y := by rw [gamma_in_level3_implies, flow_relation]
theorem module_map_preserves_step_bound (l : D.n ≤ X) (h : shift_le_out X k (D.real_quadratic_operator y)) (v : vec_2 D.n ℂ) : prime_power_vanishing D y v ≤ (X : ℝ) ^ (k + 2) * ‖v‖ ^ 2 := by
  have s : ∀ (f : Fin D.n → ℂ) (c : ℝ), 0 ≤ c → (∀ i, ‖f i‖ ≤ c) → ‖∑ i, f i‖ ≤ X * c := fun f c c0 u =>
    (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ c fun i _ => u i).trans (by simp; gcongr))
  refine (Complex.re_le_norm _).trans ((s _ (‖v‖ * (X * (X ^ k * ‖v‖))) (by positivity) fun i => ?_).trans_eq (by ring))
  rw [norm_mul, Pi.star_apply, norm_star]
  refine mul_le_mul (norm_le_pi_norm v i) (s _ _ (by positivity) fun j => ?_) (norm_nonneg _) (norm_nonneg _)
  rw [norm_mul]
  exact mul_le_mul ((Complex.norm_real _).trans_le (h i j)) (norm_le_pi_norm v j) (norm_nonneg _) (by positivity)
theorem quadratic_form_matrix_repr : prime_power_vanishing D y (unit_conjugate w) = w ⬝ᵥ D.real_quadratic_operator y *ᵥ w := by rw [prime_power_vanishing, ← mat_vec_mul_commutes_real_embedding]; simp [dotProduct, unit_conjugate]
theorem global_lift_condition (matrix_right_inverse : adjoin_range_T) (s1 : zero_block_matrix) (g : main_structure_unitary_approximation_setup D R) (r : R ≤ X) {e h f : vec_2 D.n ℝ} (real_commutation_property : principal_element_conditions e h f) (proj_omega_action : transcendence_setup_transcendence_approximation_main e) (n1 : ‖e‖ ≤ X) (shift_two : ‖h‖ ≤ X)
    (degree_triple : ‖f‖ ≤ X) (hx : x ∈ D.X) (m : shift_le_out X 5 (D.real_quadratic_operator x)) {t : ℝ} (t0 : 0 ≤ t) (tr : D.structure_morphism_data (I • unit_conjugate (t • e)) x y) {c : ℤ} (specialized_vector : eigenvector_condition_analytic_diophantine_approximation h c w)
    (square_cubic_bound : vector_bounded_by_power X 1 w) : (w ⬝ᵥ D.real_quadratic_operator y *ᵥ w) * (1 + t) ^ c ≤ iterated_power_tower_bounded_height_finiteness 6 X := by
  rw [show I • unit_conjugate (t • e) = (I * t) • unit_conjugate e from funext fun i => by simp [unit_conjugate, mul_assoc]] at tr
  have b : growth_param_conditions X := le_trans g.submatrix_2.1 r
  have bound_512C_sq_le_C0 : X ≤ X ^ 8 := (pow_one X).symm.trans_le (conditional_select b (by decide))
  have bound_256C_sq_x_beta_le_C0prime : (X : ℝ) ≤ (X ^ 8 : ℕ) := Nat.cast_le.2 bound_512C_sq_le_C0
  have le_two_pow_T := iterate_extensive 5 X
  have nb : iterated_power_tower_bounded_height_finiteness 4 (X ^ 8) * X ^ 2 ≤ iterated_power_tower_bounded_height_finiteness 6 X := ((Nat.mul_le_mul ((monotone_in_second_arg_approximation_data_main 4 (power_eight_le_two_pow b)).trans_eq (map_additivity_witt_vector_filtration_construction 4 1 X).symm)
    (Nat.pow_le_pow_left le_two_pow_T 2)).trans_eq (pow_succ' ..).symm).trans ((conditional_select (le_trans b le_two_pow_T) (by decide)).trans (power_eight_le_two_pow (le_trans b le_two_pow_T)))
  rw [← quadratic_form_matrix_repr]
  refine (s1 D _ _ _ _ _ t (le_trans b bound_512C_sq_le_C0) (opaque_D_monotone_in_second_arg g.submatrix_2.2 (r.trans bound_512C_sq_le_C0)) (X_mem_domain_of_L tr.1) real_commutation_property (n1.trans bound_256C_sq_x_beta_le_C0prime) (shift_two.trans bound_256C_sq_x_beta_le_C0prime) (degree_triple.trans bound_256C_sq_x_beta_le_C0prime) t0
    (fun v => ((matrix_right_inverse D R _ g real_commutation_property.1 proj_omega_action t t0 _ hx _ tr).1 v).trans ((mul_le_mul_of_nonneg_left (module_map_preserves_step_bound (g.submatrix_2.2.1.trans r) m v) R.cast_nonneg).trans
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 r) (by positivity)).trans_eq (by push_cast; ring)))) _ _ specialized_vector).trans
    (le_trans ?_ (Nat.cast_le.2 nb))
  rw [Nat.cast_mul, Nat.cast_pow]
  gcongr
  exact (pi_norm_le_iff_of_nonneg X.cast_nonneg).2 fun r => (square_cubic_bound r).trans_eq (pow_one _)
theorem three_way_shifted_sum {e h f : vec_2 D.n ℚ} (t : principal_element_conditions e h f) : principal_element_conditions (int_to_rat_coe e) (int_to_rat_coe h) (int_to_rat_coe f) :=
  ⟨trace_nilpotency_bound t.1, by rw [ad_real_mulVec_coe, t.2.1], by rw [ad_real_mulVec_coe, t.2.2.1]; ext; simp [int_to_rat_coe], by rw [ad_real_mulVec_coe, t.2.2.2]; ext; simp [int_to_rat_coe]⟩
theorem antitone_relation_membership (matrix_right_inverse : adjoin_range_T) (s1 : zero_block_matrix) (hg : group_action_analytic_chart_data) (sl : rational_basis_decomposition) (g : main_structure_unitary_approximation_setup D R) (coordinate_cell : nilpotent_triple_condition R N) (embed_to_r_vector : ∀ j, transcendence_setup_transcendence_approximation_main (int_to_rat_coe (N j)))
    {t : Fin a → ℝ} (analytic : Antitone t) (t0 : ∀ j, 0 ≤ t j) (hx : x ∈ D.X) (neg_twice_imag_part : ‖x‖ ≤ R) (tr : D.structure_morphism_data (cone_vector N fun j => I * t j) x y) :
    point_satisfies_conditions (A 3 R) y := by
  obtain ⟨h, f, P, l, sh, sf, d, sp, H⟩ := sl D R a N g.submatrix_2.1 g.submatrix_2.2 coordinate_cell embed_to_r_vector
  have r : R < A 1 R := lt_ack_right 6 R
  have minimum_exponential_sum_implies_zero_derivative : ack 6 (A 1 R) ≤ A 3 R := (lt_ack_right 6 _).le
  generalize A 1 R = X at *
  have b : growth_param_conditions X := le_trans g.submatrix_2.1 r.le
  have b' : 65536 ≤ X := b
  have submatrix_2 : choice_admissibility D.L X := opaque_D_monotone_in_second_arg g.submatrix_2.2 r.le
  have n := submatrix_2.1
  have r' : (R : ℝ) + 1 ≤ X := by exact_mod_cast r
  have c0_prime_bound : (X : ℝ) ^ 2 ≤ iterated_power_tower_bounded_height_finiteness 2 X := p_ne_two_jet_integral_uniqueness b (by nlinarith)
  have x1 : (X : ℝ) + 1 ≤ iterated_power_tower_bounded_height_finiteness 2 X := by nlinarith [iterate_R_ge_two b]
  have bp : shift_le_out X 1 (matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds P) := fun i j => integer_cast_bound_at_level (sp i j)
  have proj_omega_action : ∀ k, transcendence_setup_transcendence_approximation_main (U (int_to_rat_coe ∘ N) (prod_pow_units k)) := fun k w i x hx => gamma_in_level3_implies w (prod_pow_units k) ▸ ex coordinate_cell embed_to_r_vector hx _ fun j => by
    rw [prod_pow_units]; split_ifs <;> simpa using i
  have real_commutation_property : ∀ k, principal_element_conditions (U (int_to_rat_coe ∘ N) (prod_pow_units k)) (int_to_rat_coe (h k)) (int_to_rat_coe (f k)) := fun k => exists_derivative_operator N k ▸ three_way_shifted_sum (H k).1
  have specialized_vector : ∀ m i, eigenvector_condition_analytic_diophantine_approximation (int_to_rat_coe (h m)) (l m i) ((matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds P)ᵀ i) := fun m i => by
    convert ((H m).2.2.2 i).1 using 1; ext; simp [int_to_rat_coe, cast_vec_int_to_rat, matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds]
  have x0 := iterate_extensive 2 X
  have s : cartan_matrix_condition (iterated_power_tower_bounded_height_finiteness 2 X) (int_to_rat_coe ∘ N) (fun k => int_to_rat_coe (h k)) (matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds P) (matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds P)⁻¹ fun i k => l k i :=
    ⟨le_trans b x0, opaque_D_monotone_in_second_arg submatrix_2 x0, mul_nonsing_inv _ (by rw [dot_product_eval]; exact (Int.cast_ne_zero.2 d).isUnit), specialized_vector, fun i k j => ((H k).2.2.2 i).2 j,
      fun k => (H k).2.1, ⟨bp.up (p_ne_two_jet_integral_uniqueness b (by nlinarith)), (bp.action_preserves_membership b n d).up (p_ne_two_jet_integral_uniqueness b (by nlinarith)),
      (inverse_matrix_boundedness b submatrix_2).up (p_ne_two_jet_integral_uniqueness b (by nlinarith)),
      fun k => (evaluation_norm_bound (sh k)).trans x1⟩, fun x hx r => ⟨fun height_zero_real => (ex coordinate_cell embed_to_r_vector hx (fun j => I * r j) fun j => by simpa using height_zero_real j).imp
        fun _ t => unit_l_adic_element.2 t, fun y t r' y' => by simpa only [unit_l_adic_element, Pi.add_def, Complex.ofReal_add, mul_add] using swap_sum_components coordinate_cell hx (unit_l_adic_element.1 t)⟩,
      fun Y c k x hx m t t0 y tr i => have c' : (iterated_power_tower_bounded_height_finiteness 2 X : ℝ) ≤ Y := Nat.cast_le.2 c
        le_of_eq_of_le (by rw [q, Matrix.mul_assoc]; rfl) (global_lift_condition matrix_right_inverse s1 g (r.le.trans (x0.trans c)) (real_commutation_property k) (proj_omega_action k) ((nonunit_iff_valuation_lt_one (coordinate_cell.1.trans r.le) (fun j => (evaluation_norm_bound (coordinate_cell.2.1 j)).trans r') k).trans (c0_prime_bound.trans c'))
         
          (((evaluation_norm_bound (sh k)).trans x1).trans c') (((evaluation_norm_bound (sf k)).trans x1).trans c') hx m t0 (by rwa [flow_relation, U_linearity] at tr) (specialized_vector k i)
            fun r => bp.up ((p_ne_two_jet_integral_uniqueness b (by nlinarith)).trans c') r i),
      fun k => hg D _ _ _ (real_commutation_property k) (proj_omega_action k)⟩
  have v := s.all hx ((trace_of_triple_product b submatrix_2 bp (neg_twice_imag_part.trans (by linarith))).up (p_ne_two_jet_integral_uniqueness b (by nlinarith))) (mono_order analytic t0) (fun k c => dif_neg (by omega))
    a 0 (zero_add a) y (unit_l_adic_element.2 (by simpa using tr))
  refine ⟨tr.1, P, d, fun i j => (sp i j).trans (Nat.cast_le.2 ((lt_ack_right 6 X).le.trans minimum_exponential_sum_implies_zero_derivative)), (s.up (iterate_extensive _ _)).fin v ?_⟩
  rw [← map_additivity_witt_vector_filtration_construction, ← map_additivity_witt_vector_filtration_construction]
  exact (partial_sum_bound_by_A (by have := coordinate_cell.1; omega)).trans minimum_exponential_sum_implies_zero_derivative
theorem jet_universe_contains_special_set (matrix_right_inverse : adjoin_range_T) (s1 : zero_block_matrix) (hg : group_action_analytic_chart_data) (sl : rational_basis_decomposition) : spectral_data_statement := fun D R a N g coordinate_cell embed_to_r_vector t t0 x hx neg_twice_imag_part y tr =>
  antitone_relation_membership (N := N ∘ Tuple.sort (-t)) matrix_right_inverse s1 hg sl g ⟨coordinate_cell.1, fun _ => coordinate_cell.2.1 _, fun _ _ _ => coordinate_cell.2.2 _ _ _⟩ (fun _ => embed_to_r_vector _)
    (t := t ∘ Tuple.sort (-t)) (fun _ _ e => neg_le_neg_iff.1 (Tuple.monotone_sort (-t) e)) (fun _ => t0 _) hx neg_twice_imag_part
    (by rw [cone_vector] at tr ⊢; rwa [← Equiv.sum_comp (Tuple.sort (-t))] at tr)

end fast_growing_bounds_algebraic.analytic_diophantine_approximation.nilpotent_adjoint_growth_bounds
