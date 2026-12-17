import Proofs.vanishing_bound_witnesses
import Proofs.set_independence_hierarchy
import Proofs.poly_approximation_bounds
import Proofs.archimedean_height_extension
import Proofs.fixed_set_eigenspace

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.independence_nonvanishing_properties
open MvPolynomial scaled_convexity_bound
open matrix_quadratic_form_bounds.F
theorem factorial_plus_linear_bound (e : ℕ) : fast_growing_bounds_algebraic.galois_descent_iterated_bounds.polynomial_vanishing_bound_witness_extraction e (e.factorial + 3 * e + 4) := by
  refine fun A 𝓕 Z π f w κ δ G I d p hπ ind hf n => by_contra fun c => ?_
  push Not at c
  have m0 := G.mul _ _ _ hf _ (hπ 0)
  have n0 : ∃ y ∈ Z, (f * fun y => π y 0) y ≠ 0 := by_contra fun q => by
    push Not at q
    exact X_ne_zero (0 : Fin (e + 1)) (ind 1 _ (isHomogeneous_X _ _) fun y m => by simpa using integral_domain_on_Z.nz I hf n _ _ (hπ 0) q y m)
  obtain ⟨T, hT⟩ : ∃ T, T = w + κ + δ + 2 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = e.factorial * δ * (2 * ((κ + w) * w) + 1) ^ e + 1 := ⟨_, rfl⟩
  have bound_iterated : M ≤ T ^ (e.factorial + 3 * e + 1) := by
    have t1 : e.factorial < T ^ e.factorial := Nat.lt_pow_self (by omega)
    have t2 : 2 * ((κ + w) * w) + 1 ≤ T ^ 3 := by
      have : (κ + w) * w ≤ T * T := Nat.mul_le_mul (by omega) (by omega)
      have : 3 * (T * T) ≤ T * (T * T) := Nat.mul_le_mul_right _ (by omega)
      have : 0 < T * T := Nat.mul_pos (by omega) (by omega)
      rw [pow_three]; omega
    rw [hM, pow_succ, pow_add, pow_mul, mul_right_comm (T ^ _)]
    exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul'' t1 (by omega)) (Nat.pow_le_pow_left t2 _) (Nat.pow_pos (Nat.pow_pos (by omega)))
  have := m_le_mprime (error_bound_for_injective_evaluation (k := M * (κ + w) * w) (b := (M + e).choose e) G m0 (integral_domain_on_Z.nz I m0 n0) (Set.sep_subset Z fun y => f y = 0)
    (fun y m => by simp [m.2]) p M fun j hj => ?_) (d _)
  · have u := Nat.pow_succ_le_ascFactorial (M + 1) e
    rw [Nat.ascFactorial_eq_factorial_mul_choose] at u
    have v : (M * (κ + w) * w + M * (κ + w) * w + 1) ^ e ≤ (2 * ((κ + w) * w) + 1) ^ e * (M + 1) ^ e := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left (by nlinarith [Nat.zero_le ((κ + w) * w), Nat.zero_le M]) _
    have x : M * (M + 1) ^ e ≤ (M - 1) * (M + 1) ^ e := calc
      _ ≤ e.factorial * (M * (M + e).choose e) := by rw [mul_left_comm]; exact Nat.mul_le_mul_left _ u
      _ ≤ e.factorial * (δ * _) := Nat.mul_le_mul_left _ (this.trans (Nat.mul_le_mul_left _ v))
      _ = _ := by rw [← mul_assoc, ← mul_assoc]; congr 1; omega
    have := Nat.le_of_mul_le_mul_right x (by positivity)
    omega
  rw [show j * (κ + w) * w + M * (κ + w) * w = w * ((j + M) * (κ + w)) + 0 by ring]
  refine downward_closed_x (filtration_combination_bound G (π := fun i y => π y i) hπ (g := fun _ : Fin 1 => fun _ => 1) (fun _ => G.ring_hom_agreement_on_vanishing_elements 1) fun a q z => ?_) ?_
  · refine funext fun i => by_contra fun r => ?_
    obtain ⟨y, m, u, v⟩ := c _ (a i) (calc
      _ ≤ T * M * T := Nat.mul_le_mul (by nlinarith) (by omega)
      _ ≤ T * T ^ (e.factorial + 3 * e + 1) * T := by gcongr
      _ = T ^ (e.factorial + 3 * e + 3) := by ring
      _ ≤ _ := hT ▸ Nat.pow_le_pow_right (by omega) (by omega)) r (q i)
    exact v (by simpa [ev, Subsingleton.elim i 0] using z y ⟨m, u⟩)
  · rw [one_mul]
    exact Nat.choose_le_choose _ (Nat.add_le_add_right (le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))) _)
end almost_complex_lattice_automorphic.lie_adjugation_intertwining.independence_nonvanishing_properties
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.contraction_like_map
open MvPolynomial hiding funext
open Finset Filter Topology
theorem linear_bound_conjunction (e : ℕ) : True ∧ fast_growing_bounds_algebraic.galois_descent_iterated_bounds.perturbed_evaluation_nonvanishing_witness_extraction e (2 * e + 3) := ⟨trivial, fun κ x P h1 h2 h3 => by_contra fun p0 => by
  classical
  obtain ⟨f, hf⟩ := not_forall.1 (mt (det_vanishes_iff_linear_dependence fun (μ : P.support) (ν : Fin e → Fin (κ + 1)) =>
    ∏ i, ((ν i : ℕ) : ℂ) ^ μ.1 i).1 fun ⟨c, c0, z⟩ => c0 (funext fun μ => by
      have := vanishing_set_decay_bound (P := ∑ μ : P.support, monomial μ.1 (c μ)) (totalDegree_finsetSum_le fun μ _ =>
        (totalDegree_monomial_le _ _).trans ((le_totalDegree μ.2).trans h2)) fun ν => by
          simpa [eval_monomial, Finsupp.prod_fintype] using congrFun z ν
      simpa [coeff_sum, coeff_monomial, Subtype.val_inj] using congrArg (·.coeff μ.1) this))
  have z := (det_vanishes_iff_linear_dependence fun (μ : P.support) ν => ∏ i, x ν i ^ μ.1 i).2 ⟨fun μ => P.coeff μ, fun w =>
    (support_nonempty.2 p0).elim fun μ a => mem_support_iff.1 a (congrFun w ⟨μ, a⟩), funext fun ν =>
      (Finset.sum_apply _ _ _).trans ((sum_coe_sort P.support fun μ => P.coeff μ * ∏ i, x ν i ^ μ i).trans
        ((eval_eq' _ _).symm.trans (h3 ν)))⟩ f
  have l : 1 ≤ ‖(Matrix.of fun j μ : P.support => ∏ i, ((f j i : ℕ) : ℂ) ^ μ.1 i).det‖ := by
    have c : (Matrix.of fun j μ : P.support => ∏ i, ((f j i : ℕ) : ℂ) ^ μ.1 i).det =
        ((Matrix.of fun j μ : P.support => ∏ i, ((f j i : ℕ) : ℤ) ^ μ.1 i).det : ℤ) :=
      Eq.trans (congrArg _ (Matrix.ext fun _ _ => by simp)) ((Int.castRingHom ℂ).map_det _).symm
    rw [c] at hf ⊢
    rw [Complex.norm_intCast]
    exact Int.cast_one.symm.trans_le ((Int.cast_le.2 (Int.one_le_abs (Int.cast_ne_zero.1 hf))).trans_eq Int.cast_abs)
  have h_radius_3 : Real.exp (-((κ : ℝ) + 2) ^ (2 * e + 3)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have b : ∀ ν i, approx_pair_polynomial_approximation_bounds_2 (κ + 1) (Real.exp (-((κ : ℝ) + 2) ^ (2 * e + 3))) 1 (x ν i) (ν i : ℕ) := fun ν i => by
    have : ‖((ν i : ℕ) : ℂ)‖ ≤ κ := (Complex.norm_natCast _).trans_le (Nat.cast_le.2 (ν i).is_le)
    rw [approx_pair_polynomial_approximation_bounds_2, pow_one, Nat.cast_one, one_mul]
    exact ⟨(norm_le_insert' _ _).trans (add_le_add this ((h1 ν i).trans h_radius_3)), this.trans (le_add_of_nonneg_right zero_le_one),
      (h1 ν i).trans (le_mul_of_one_le_left (Real.exp_pos _).le (le_add_of_nonneg_left κ.cast_nonneg))⟩
  rw [← norm_neg, ← zero_sub, ← z, Matrix.det_apply', Matrix.det_apply', ← sum_sub_distrib] at l
  replace l := l.trans ((norm_sum_le _ _).trans (sum_le_card_nsmul _ _ _ fun s _ => le_of_eq_of_le (by
    rw [← mul_sub, norm_mul]
    rcases Int.units_eq_one_or s.sign with w | w <;> simp [w])
    (approx_pair_polynomial_approximation_bounds_2.height_prod_le univ fun μ : P.support => approx_pair_polynomial_approximation_bounds_2.height_prod_le univ fun i => (b (f (s μ)) i).pow (μ.1 i)).2.2))
  have N := (support_card_le_bound h2).trans (Nat.pow_le_pow_left (κ + 1).le_succ _)
  have n := sum_le_card_nsmul univ _ κ fun (μ : P.support) _ => norm_le_total_norm h2 μ.2
  rw [card_univ, Fintype.card_coe, smul_eq_mul] at n
  rw [card_univ, Fintype.card_perm, Fintype.card_coe, nsmul_eq_mul, ← mul_assoc, Real.exp_neg, ← div_eq_mul_inv,
    one_le_div (Real.exp_pos _)] at l
  rw [Fintype.card_fin] at N
  generalize P.support.card = M, ∑ μ : P.support, ∑ i, μ.1 i = k at l n N
  have := two_pow_le_V_pow ((κ + 2) ^ (2 * e + 3))
  rw [Nat.cast_pow (κ + 2), Nat.cast_add, Nat.cast_ofNat] at this
  replace l : 2 ^ (κ + 2) ^ (2 * e + 3) ≤ M.factorial * (k * (κ + 1) ^ k) := by exact_mod_cast this.trans l
  replace l := l.trans (Nat.mul_le_mul (M.factorial_le_pow.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le M))
    (Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left Nat.lt_two_pow_self.le k)))
  rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, Nat.pow_le_pow_iff_right one_lt_two, pow_add, pow_mul', sq] at l
  have p : 1 ≤ (κ + 1).succ ^ e := Nat.one_le_pow _ _ (Nat.succ_pos _)
  change _ ≤ (κ + 2) ^ e at p N
  generalize (κ + 2) ^ e = A at *
  have a1 := Nat.mul_le_mul N N
  have a2 := Nat.mul_le_mul_left (κ + 2) (n.trans (Nat.mul_le_mul_right κ (N.trans (Nat.le_mul_self A))))
  have a3 := Nat.mul_le_mul p p
  generalize A * A = A' at *
  nlinarith [Nat.zero_le (A' * κ), Nat.zero_le (A' * κ ^ 2), Nat.zero_le (A' * κ ^ 3)]⟩
theorem shifted_linear_bound (e : ℕ) : True ∧ fast_growing_bounds_algebraic.galois_descent_iterated_bounds.limit_polynomial_integral_coefficient_witness_extraction e (e + 4) := ⟨trivial, fun A l φ u a κ B P h1 h2 p0 h3 _ h4 h5 => by
  obtain ⟨ν, hν⟩ := not_forall.1 (mt (vanishing_set_decay_bound h3) p0)
  obtain ⟨G, ev, co⟩ := mv_poly_decomposition P fun i => ν (some i)
  have germ_at_zero : G ≠ 0 := fun w => hν (by
    rw [show (fun o => ((ν o : ℕ) : ℂ)) = fun o => o.elim ((ν none : ℕ) : ℂ) ((1 : ℂ) • fun i => ((ν (some i) : ℕ) : ℂ)) from
      funext fun o => by cases o <;> simp, ← ev, w, Polynomial.eval₂_zero])
  have height_of_evaluation : Tendsto (fun s : ℂ => s • fun i => ((ν (some i) : ℕ) : ℂ)) (𝓝 0) (l.map u) :=
    ((continuous_id.smul continuous_const).tendsto' (0 : ℂ) 0 (zero_smul ℂ _)).mono_right h2
  obtain ⟨k, kappa_injective, matrix_right_inverse⟩ := bivariate_poly_limiting_root_coefficient germ_at_zero (a := a) fun p c => by
    filter_upwards [height_of_evaluation (image_mem_map ((h1.eventually c).and h5))] with s w
    obtain ⟨y, one_le_y_x, y2⟩ := w
    exact ⟨φ y, one_le_y_x.1, by rw [ev, ← show u y = s • _ from y2]; exact one_le_y_x.2⟩
  refine ⟨_, Polynomial.leadingCoeff_ne_zero.2 kappa_injective, fun b c => (root_integral_coeff_bound
    (B := P.support.card * (Real.exp B * ((κ + 1) ^ κ : ℕ))) kappa_injective matrix_right_inverse (fun j => ?_) b c).imp_right fun w s => (w s).trans ?_⟩
  · obtain ⟨T, t, w⟩ := co k j
    rw [w]
    refine ⟨IsIntegral.sum _ fun μ _ => (h4 μ).1.mul (isIntegral_natCast _), fun s => ?_⟩
    rw [map_sum]
    refine ((norm_sum_le _ _).trans (sum_le_card_nsmul _ _ (Real.exp B * ((κ + 1) ^ κ : ℕ)) fun μ m => ?_)).trans
      ((nsmul_eq_mul _ _).trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_card t)) (by positivity)))
    rw [_root_.map_mul, map_natCast, norm_mul, Complex.norm_natCast]
    refine mul_le_mul ((h4 μ).2 s) (Nat.cast_le.2 ?_) (Nat.cast_nonneg _) (Real.exp_pos B).le
    have := norm_le_total_norm h3 (t m)
    rw [Fintype.sum_option] at this
    refine le_trans ?_ (Nat.pow_le_pow_right κ.succ_pos ((Nat.le_add_left _ _).trans this))
    rw [← prod_pow_eq_pow_sum]
    exact prod_le_prod' fun i _ => Nat.pow_le_pow_left (ν (some i)).2.le _
  have N := support_card_le_bound h3
  rw [Fintype.card_option, Fintype.card_fin] at N
  have := (Nat.cast_le.2 (exponential_bound_inequality_polynomial_approximation_bounds_2 N)).trans (two_pow_le_V_pow ((κ + 2) ^ (e + 4)))
  rw [Nat.cast_pow (κ + 2), Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at this
  rw [Real.exp_add, mul_left_comm _ (Real.exp B), mul_left_comm _ (Real.exp B)]
  exact mul_le_mul_of_nonneg_left this (Real.exp_pos B).le⟩
end almost_complex_lattice_automorphic.lie_adjugation_intertwining.contraction_like_map
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.contraction_like_map
open NumberField Height Finset
open Module (finrank)
open scoped IntermediateField
theorem r_plus_two_bound (r : ℕ) : True ∧ fast_growing_bounds_algebraic.galois_descent_iterated_bounds.common_denominator_bound_witness_extraction r (r + 2) := ⟨trivial, fun k x B f e_base_sequence h => by
  have : NumberField k := { to_finiteDimensional := f }
  have a : ∀ i, mulHeight₁ (⟨x i, (h i).1⟩ : k) ≤ Real.exp (finrank ℚ k * B) := fun i => by
    obtain ⟨d, d0, c⟩ := (h i).2
    have := IntermediateField.adjoin.finiteDimensional (K := k) (c d (.inl rfl)).1.tower_top
    have := NumberField.of_module_finite k k⟮d⟯
    rw [Real.exp_nat_mul]
    exact weight_entry_bound (algebraMap k⟮d⟯ ℂ) (d := IntermediateField.AdjoinSimple.gen k d) (fun w => d0 (congrArg Subtype.val w)) c
  choose s s0 s1 s2 using fun i => exists_nat_le_mulHeight₁ (⟨x i, (h i).1⟩ : k)
  have zero_pos_def : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have b : ∀ t : ℕ, t ≤ 2 ^ r → t * (finrank ℚ k * B) ≤ (finrank ℚ k + B + 2) ^ (r + 2) := fun t c => by
    rw [pow_add]
    exact mul_le_mul ((show (t : ℝ) ≤ 2 ^ r by exact_mod_cast c).trans (pow_le_pow_left₀ zero_le_two (by linarith) r))
      (by nlinarith [mul_nonneg zero_pos_def e_base_sequence]) (by positivity) (by positivity)
  refine ⟨∏ i, s i, prod_pos fun i _ => Nat.pos_of_ne_zero (s0 i), ?_, fun i => ⟨?_, fun σ => ?_⟩⟩
  · rw [Nat.cast_prod, Real.log_prod fun i _ => Nat.cast_ne_zero.2 (s0 i)]
    refine (sum_le_card_nsmul _ _ _ fun i _ => (Real.log_le_iff_le_exp (Nat.cast_pos.2 (Nat.pos_of_ne_zero (s0 i)))).2
      ((s1 i).trans (a i))).trans ?_
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact b r Nat.lt_two_pow_self.le
  · have := map_isIntegral_int (algebraMap k ℂ) (s2 i)
    rw [map_mul, map_natCast] at this
    rw [← prod_erase_mul _ _ (mem_univ i), Nat.cast_mul, mul_assoc]
    exact (isIntegral_natCast _).mul this
  · exact (norm_le_mulHeight_one (σ.toRingHom.comp (algebraMap k ℂ)) ⟨x i, (h i).1⟩).trans ((a i).trans (Real.exp_le_exp.2
      (by simpa only [Nat.cast_one, one_mul] using b 1 Nat.one_le_two_pow)))⟩
end almost_complex_lattice_automorphic.lie_adjugation_intertwining.contraction_like_map
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.etale_subring_valuation
open MvPolynomial hiding funext
open Matrix Complex almost_complex_lattice_automorphic.Z.OpSubgroupStructure almost_complex_lattice_automorphic.galois_descent_framework.K
open almost_complex_lattice_automorphic.transfer_structure_congruence (set_antitone_in_M action_inv_right congruent_mod_N_iff_map_zmod)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (image_density_property)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P (action_composition_group_action_height_bounds_2 gl_rep_one)
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure)
open almost_complex_lattice_automorphic.galois_descent_framework (fiber_set_bounded_dependence_structure)
open almost_complex_lattice_automorphic.W (embedding_data_automorphic_transfer_framework)
open almost_complex_lattice_automorphic.H (map_submodule_by_linear)
open matrix_quadratic_form_bounds.F (theta_specialization)
theorem quadratic_factorial_bound (cn : image_density_property) (ch : group_action_analytic_solution.domain_topology_conditions) (fin2_to_int_embedding : base_case_zero_polys) (ad : independence_union_theorem) (dg : cocycle_vanishing) (ind : interpolation_property) (mul_e2_eq_self : divisibility_base_property) (al : master_axioms) (le_H_plus_one_times_pi : F.gram_matrix_determinant)
    (unit_shift_lemma : matrix_quadratic_form_bounds.F.base_case_prop) (p2 : matrix_quadratic_form_bounds.F.lie_adjoint_and_bilinear_forms) (n s : ℕ) :
    fast_growing_bounds_algebraic.galois_descent_iterated_bounds.uniform_vanishing_bound_witness_extraction n s (n * n * s + n + (n.factorial + 2 * n + (1 + n ^ 2 + 3 * n ^ 2))) := by
  refine fun D w r z Δ N M m x δ nn E M0 dvd_map h inj => ?_
  classical
  obtain ⟨c, -⟩ := ch D
  have block_matrix_type := (dvd_mul_right 3 _).trans dvd_map
  obtain ⟨-, -, -, w_is_grade_zero, wd⟩ := E.pos
  obtain ⟨_, θ, 𝒯, b⟩ := mul_e2_eq_self D M M0 block_matrix_type
  obtain ⟨K, G⟩ := existence_of_k_zero_for_base b
  have I := fun i j => equiv_bounded_iff ((h i).2 j).2.1.2.1.isUnit ((h i).2 j).1.1 ((h i).2 j).1.2
  choose A A' a1 a2 using fun i j => ((h i).2 j).2.1.2.2
  replace a1 : ∀ i j, matrix_int_cast _ (A i j) = N • δ i j := fun i j => (a1 i j).trans (Nat.cast_smul_eq_nsmul _ _ _)
  replace a2 : ∀ i j, N • (δ i j)⁻¹ ∈ matrix_Z_def D.n := fun i j => ⟨_, (a2 i j).trans (Nat.cast_smul_eq_nsmul _ _ _)⟩
  have l : ∀ i j, ∀ γ ∈ D.tag_of M, ∃ β ∈ D.tag_of 3, δ i j * int_vec_to_rat γ = int_vec_to_rat β * δ i j := fun i j γ g => by
    obtain ⟨S, s1, s2⟩ := galois_image_membership (I i j) ⟨_, a1 i j⟩ (a2 i j) dvd_map (unit_in_set_implies_coprime g)
    obtain ⟨β, bound_iterated, k_leq_R_bound⟩ := lift_to_set_member (unit_mul_closed (unit_mul_closed (I i j) (group_element_gives_hom g)) (inv_unit_closed (I i j))) s1 s2
    exact ⟨β, bound_iterated, by rw [k_leq_R_bound, nonsing_inv_mul_cancel_right _ _ (det_unit_of (I i j))]⟩
  have am := fun i => fixed_point_in_special_set (I i) (h i).1 fun j => ((h i).2 j).2.2
  have max_bound_bounded_arithmetic_instances_3_2 := fun i => maximal_special_set_exists (I i) (l i) al unit_shift_lemma p2 M0 block_matrix_type b (h i).1 fun j => ((h i).2 j).2.2
  have good_dim := fun i => (al D M _ θ 𝒯 M0 block_matrix_type b _ _ (L.strong_implies_weak_condition (am i))).2
  obtain ⟨t1, t2⟩ := al D M _ θ 𝒯 M0 block_matrix_type b ⊤ D.y₀ ⟨matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V, fun _ _ _ _ => trivial, fun _ _ => L.mem_real_span_top⟩
  rw [show jet_universe_contains_special_set (D.tag_of M) (D.shifted_set ⊤ D.y₀) = D.X from Set.Subset.antisymm (by rintro _ ⟨γ, g, y, n, rfl⟩; exact scaled_sum_in_lattice g n.1)
    fun y n => element_in_closure ⟨n, L.mem_real_span_top⟩] at t1 t2
  have de : D.product_height ⊤ D.y₀ = W.derivation_as_end D := by rw [data_bundle_almost_complex_lattice_automorphic.product_height, inf_eq_right.2 fun _ _ => L.mem_real_span_top]; rfl
  have auxiliary_existence_result : ∀ i e, cyclic_vector_property_cartan_subalgebra_spectral (F_S_inverse D (D.tag_of M)) (⋃₀ {W | matrix_quadratic_form_bounds.F.dim D.X (theta_specialization θ) W = e ∧ Maximal (fun W => matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D.X (theta_specialization θ) W ∧ W ⊆ definable_by_bounded_degree_polynomials (δ i)) W})
      e (Δ * M ^ D.n ^ 2 * ((w + w) * w + 1) ^ D.product_height ⊤ D.y₀ ^ 2) := fun i e => by
    obtain ⟨T, u, v⟩ := special_set_as_common_zeros (I i) (l i) cn c E block_matrix_type
    rw [← v, ← t2]
    refine fin2_to_int_embedding _ _ _ θ 𝒯 _ K G _ T _ w _ e t1 (fun k f a => by_contra fun n => ?_) u (by omega) w_is_grade_zero fun y n => ?_
    · refine (E.dim M k _ f M0 a (Fintype.linearIndependent_iff.2 fun t e => congrFun (by_contra fun t0 => n ⟨t, t0, fun y m =>
        (Finset.sum_apply (⟨y, m⟩ : D.X) Finset.univ fun i => t i • fun y : D.X => f i y).symm.trans (congrFun e _)⟩))).not_gt ?_
      rw [t2, de]
      exact Nat.lt_succ_self _
    · obtain ⟨a, a0⟩ := Function.ne_iff.1 fun e : z y = 0 => (E.uniform_bound_product_norm y n).elim fun a h => h.1 (by rw [e, dotProduct_zero])
      exact ⟨_, subset_reverses_with_subgroup_order (set_antitone_in_M block_matrix_type) (E.theta_specialization a), a0⟩
  choose d C _ d1 d2 _ using fun i => auxiliary_diophantine_approximation_main dg ind le_H_plus_one_times_pi E ⟨M0, block_matrix_type, le_rfl, set_antitone_in_M block_matrix_type⟩ (L.strong_implies_weak_condition (am i)) fun k =>
    separates_monotone (auxiliary_existence_result i _ k) subset_rfl (fun y n => ⟨_, ⟨good_dim i, max_bound_bounded_arithmetic_instances_3_2 i⟩, element_in_closure n⟩) le_rfl
  refine ⟨d, ?_, fun i => ⟨am i, d1 i⟩⟩
  haveI : NeZero M := ⟨M0.ne'⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = Δ + M + 2 := ⟨_, rfl⟩
  have p1 : ∀ t a e e', t ≤ Y ^ a → e ≤ e' → t ^ e ≤ Y ^ (a * e') := fun t a e e' u v =>
    (Nat.pow_le_pow_left u e).trans ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ v)))
  have p2 : ∀ t, t < Y ^ t := fun t => Nat.lt_pow_self (by omega)
  have two_pow_le_ack_three : ∀ e e', e ≤ e' → M ^ e ≤ Y ^ e' := fun e e' v => (p1 M 1 e e' (by rw [pow_one]; omega) v).trans_eq (by rw [one_mul])
  rw [← hY, ← Finset.sum_fiberwise Finset.univ fun i => ((fun j a b => (A i j a b : ZMod M), ⟨D.product_height (fixed_point_subgroup (δ i)) (x i),
    Nat.lt_succ_of_le (dimension_monotone_in_submodule.trans nn)⟩) : (Fin s → Fin D.n → Fin D.n → ZMod M) × Fin (n + 1)), pow_add]
  refine (Finset.sum_le_card_nsmul _ _ _ fun q _ => ?_).trans (Nat.mul_le_mul_right _ ?_)
  swap
  · simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul, pow_add]
    exact Nat.mul_le_mul (two_pow_le_ack_three _ _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul nn nn))) (p2 n)
  refine (Finset.eq_empty_or_nonempty _).elim (fun e => (congrArg (∑ i ∈ ·, d i) e).trans_le (Nat.zero_le _)) fun ⟨i₀, m₀⟩ => ?_
  obtain rfl := (Finset.mem_filter.1 m₀).2
  have zeta_eval_triple : ∀ i i', (fun j a b => (A i j a b : ZMod M)) = (fun j a b => (A i' j a b : ZMod M)) → definable_by_bounded_degree_polynomials (δ i') ⊆ definable_by_bounded_degree_polynomials (δ i) :=
    fun i i' e => special_set_monotone fun j => by
      obtain ⟨S, s1, s2⟩ := congruent_mod_integer_matrix_subring.1 (transfer_structure_congruence.approx_cong_of_dvd dvd_map (congruent_mod_N_iff_map_zmod.2 (congrFun e j)))
      have c' : δ i j = δ i' j + (3 * N) • S := rat_matrix_smul_cancel ((h i).2 j).2.1.1 (by
        rw [← a1, s2, a1, smul_add, smul_smul]; congr 2; ring)
      obtain ⟨β, bound_iterated, k_leq_R_bound⟩ := lift_to_set_member (M := 3) (unit_mul_closed (I i j) (inv_unit_closed (I i' j))) (mul_mem s1 (a2 i' j)) (by
        rw [c', add_mul, mul_nonsing_inv _ (det_unit_of (I i' j)), smul_mul_assoc, mul_smul_comm, smul_smul])
      exact ⟨β, bound_iterated, by rw [k_leq_R_bound, nonsing_inv_mul_cancel_right _ _ (det_unit_of (I i' j))]⟩
  have k : ∀ i, _ → D.product_height (fixed_point_subgroup (δ i)) (x i) = D.product_height (fixed_point_subgroup (δ i₀)) (x i₀) ∧ definable_by_bounded_degree_polynomials (δ i) = definable_by_bounded_degree_polynomials (δ i₀) := fun i (u : _ = _ ∧ _) =>
    ⟨u.2, (zeta_eval_triple _ _ u.1.symm).antisymm (zeta_eval_triple _ _ u.1)⟩
  refine (six_zero_instance (w := w) (C := C) ad G _ (fun i u => ?_) (auxiliary_existence_result i₀ (D.product_height (fixed_point_subgroup (δ i₀)) (x i₀)))
    (W := fun i => jet_universe_contains_special_set (D.tag_of M) (D.shifted_set (fixed_point_subgroup (δ i)) (x i)))).trans ?_
  · obtain ⟨e1, e2⟩ := k i ((Prod.ext_iff.1 (Finset.mem_filter.1 u).2).imp_right (congrArg Fin.val))
    refine ⟨(max_bound_bounded_arithmetic_instances_3_2 i).1.1, Set.subset_sUnion_of_mem ⟨(good_dim i).trans e1, e2 ▸ max_bound_bounded_arithmetic_instances_3_2 i⟩, fun j v le => inj (le.antisymm ((max_bound_bounded_arithmetic_instances_3_2 i).2
      ⟨(max_bound_bounded_arithmetic_instances_3_2 j).1.1, (max_bound_bounded_arithmetic_instances_3_2 j).1.2.trans ((k j ((Prod.ext_iff.1 (Finset.mem_filter.1 v).2).imp_right
        (congrArg Fin.val))).2.trans e2.symm).le⟩ le)), fun t => ?_⟩
    rw [← e1]
    exact (d2 i t).imp fun f a => ⟨a.1, fun t b => a.2 t fun y n => b y (element_in_closure n)⟩
  · have lift_map_x : w + 2 ≤ Y := by omega
    have q := fun t => Nat.pow_le_pow_left lift_map_x t
    rw [pow_add, pow_add, pow_add,  pow_add, pow_one]
    exact Nat.mul_le_mul (Nat.mul_le_mul ((Nat.factorial_le (dimension_monotone_in_submodule.trans nn)).trans (p2 _).le)
      (p1 _ 2 _ _ (le_trans (by     nlinarith) (q 2)) (dimension_monotone_in_submodule.trans nn))) (Nat.mul_le_mul (Nat.mul_le_mul (by omega)
        (two_pow_le_ack_three _ _ (Nat.pow_le_pow_left nn 2))) (p1 _ 3 _ _ (le_trans (by nlinarith [Nat.zero_le (w ^ 3)]) (q 3))
          (Nat.pow_le_pow_left      (dimension_monotone_in_submodule.trans nn) 2)))
theorem general_property_under_hypotheses (cn : image_density_property) (ch : group_action_analytic_solution.domain_topology_conditions) (fin2_to_int_embedding : base_case_zero_polys) (ad : independence_union_theorem) (dg : cocycle_vanishing) (ind : interpolation_property) (mul_e2_eq_self : divisibility_base_property) (al : master_axioms) (le_H_plus_one_times_pi : F.gram_matrix_determinant)
    (unit_shift_lemma : matrix_quadratic_form_bounds.F.base_case_prop) (p2 : matrix_quadratic_form_bounds.F.lie_adjoint_and_bilinear_forms) : fast_growing_bounds_algebraic.galois_descent_iterated_bounds.h_injectivity_bound := fun e =>
  ⟨independence_nonvanishing_properties.factorial_plus_linear_bound e, (contraction_like_map.linear_bound_conjunction e).2, (contraction_like_map.shifted_linear_bound e).2, (contraction_like_map.r_plus_two_bound e).2, quadratic_factorial_bound cn ch fin2_to_int_embedding ad dg ind mul_e2_eq_self al le_H_plus_one_times_pi unit_shift_lemma p2 e⟩
end almost_complex_lattice_automorphic.lie_adjugation_intertwining.etale_subring_valuation
