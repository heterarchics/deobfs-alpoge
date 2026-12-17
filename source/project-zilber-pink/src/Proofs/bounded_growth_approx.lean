import Proofs.eigenvector_like_matrix_prop
import Proofs.analytic_map_equivalence

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.analytic_diophantine_approximation.analytic_approximation_on_closed_ball
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.group_action_analytic_chart_data.rho_structure Matrix Complex Metric Function
open almost_complex_lattice_automorphic.N (is_good_transform is_fixed_point_condition)
open almost_complex_lattice_automorphic.N.matrix_regularity_and_sqrt (matrix_entrywise_polynomial_growth_bound is_polynomial_function_analytic_geometry_and_lie_algebra analytic_at_subalgebra_matrix_regularity_and_sqrt map_finset_sum_matrix)

def algebraic_group_decomposition {X : Type} (S : Set X) (b : X → ℝ) (h : ∀ z ∈ S, 2 ≤ b z) : Subalgebra ℂ (X → ℂ) where
  carrier := {f | ∃ k : ℕ, ∀ z ∈ S, ‖f z‖ ≤ b z ^ k}
  mul_mem' := fun ⟨k, a⟩ ⟨l, c⟩ => ⟨k + l, fun z u => (norm_mul _ _).trans_le
    ((mul_le_mul (a z u) (c z u) (norm_nonneg _) ((norm_nonneg _).trans (a z u))).trans_eq (pow_add _ _ _).symm)⟩
  add_mem' := fun ⟨k, a⟩ ⟨l, c⟩ => ⟨k + l + 1, fun z u =>
    have p := one_le_two.trans (h z u)
    (norm_add_le _ _).trans ((add_le_add ((a z u).trans (pow_le_pow_right₀ p le_self_add)) ((c z u).trans
      (pow_le_pow_right₀ p le_add_self))).trans ((mul_two _).ge.trans ((mul_le_mul_of_nonneg_left (h z u)
        (pow_nonneg (zero_le_one.trans p) _)).trans_eq (pow_succ _ _).symm)))⟩
  algebraMap_mem' t := (pow_unbounded_of_one_lt ‖t‖ one_lt_two).imp fun k a z u => a.le.trans (pow_le_pow_left₀ zero_le_two (h z u) k)
theorem truncated_composition_in_kernel {a : ℕ} {Y : Type} [Zero Y] {m : V a → Y} (p : ∀ z ∈ full_partition_conditions (3 / 4) a, ∀ j, m (z + Pi.single j 1) = m z) {z} (u : z ∈ full_partition_conditions (3 / 4) a) :
    ∃ z' : V a, (∀ j, (z' j).im = (z j).im ∧ |(z' j).re| ≤ 1) ∧ m z' = m z := by
  have perm_cond_apply : ∀ j, Periodic ((full_partition_conditions (3 / 4) a).indicator m) (Pi.single j 1) := fun j z => by
    have e : z + Pi.single j 1 ∈ full_partition_conditions (3 / 4) a ↔ z ∈ full_partition_conditions (3 / 4) a := forall_congr' fun l => by
      rw [Pi.add_apply, Pi.single_apply]; split_ifs <;> simp
    by_cases h : z ∈ full_partition_conditions (3 / 4) a
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (e.2 h), p z h]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt e.1 h)]
  have conditional_select := Finset.sum_induction (s := Finset.univ) (fun j => (-round (z j).re) • (Pi.single j 1 : V a)) (Periodic _)
    (fun _ _ => Periodic.add_period) (periodic_with_period_zero _) (fun j _ => (perm_cond_apply j).zsmul _) z
  rw [show z + _ = fun j => z j - round (z j).re from funext fun j => by simp [Finset.sum_apply, Pi.single_apply, sub_eq_add_neg],
    Set.indicator_of_mem u, Set.indicator_of_mem (show _ ∈ full_partition_conditions (3 / 4) a from fun j => by simpa using u j)] at conditional_select
  exact ⟨_, fun j => ⟨by simp, by simpa using (abs_sub_round (z j).re).trans (by norm_num : (1 / 2 : ℝ) ≤ 1)⟩, conditional_select⟩

theorem hypothesis_bundle_implies_main_approximation_bound (H : good_element_structure_graded_factorization_step) : main_approximation_bound_analytic_diophantine_approximation := by
  intro D M R R' a q y T N G G' S₀ S₁ to_transfer_data affine_transform b nil eT product_height fl
  have c0 : ∀ j, ad D.L ℂ (unit_conjugate (int_to_rat_coe (N j))) = (Rat.castHom ℂ).mapMatrix (ad D.L ℚ (N j)) := fun j =>
    (congrArg (ad D.L ℂ) (funext fun _ => ofReal_ratCast _)).trans (transcendence_degree.map_ad_map D.L (Rat.castHom ℂ) (N j)).symm
  have power_p_minus_one_in_closure : ∀ u v w, ad D.L ℂ (cone_vector N u) * ad D.L ℂ (cone_vector N v) * ad D.L ℂ (cone_vector N w) = 0 := fun u v w => by
    simp only [cone_vector, L.ad_finset_sum, L.ad_smul_linear_bilinear_symplectic_bounds, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, c0, ← map_mul, (nil.2.2 _ _ _).2, map_zero,
      smul_zero, Finset.sum_const_zero]
  have log2_color_count : ∀ j ζ, cone_vector N (Pi.single j ζ) = ζ • unit_conjugate (int_to_rat_coe (N j)) := fun j ζ => by simp [cone_vector, Pi.single_apply]
  have minimum_exponential_sum_implies_zero_derivative : ∀ Z u, unit_conjugate Z = cone_vector N u → ad D.L ℝ Z ^ 3 = 0 := fun Z u e => Matrix.map_injective ofReal_injective
    (show ofRealHom.mapMatrix _ = ofRealHom.mapMatrix _ by
      rw [map_zero, map_pow, pow_three', show ofRealHom.mapMatrix _ = _ from (L.ad_complex_lifts_real Z).symm, e, power_p_minus_one_in_closure])
  obtain ⟨g, eg⟩ : ∃ g : V a → sq_matrix D.n ℂ, ∀ u, D.e2 (cone_vector N u) = g u := ⟨_, fun _ => rfl⟩
  have ga : ∀ u v X, g u * (g v * X) = g (u + v) * X := fun u v X => by
    rw [← eg, ← eg, ← eg, ← mul_assoc, ← e2_additive_for_commuting_nilpotents ?_ (power_p_minus_one_in_closure _ _ _) (power_p_minus_one_in_closure _ _ _)]
    · simp only [cone_vector, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    simp only [cone_vector, L.ad_finset_sum, L.ad_smul_linear_bilinear_symplectic_bounds, c0]
    exact Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => ((Commute.map (sub_eq_zero.1 ((L.ad_antisymmetry_lie_algebra_adjoint_properties _ _).symm.trans
      ((congrArg _ (nil.2.2 i j i).1).trans L.ad_zero_simultaneous_diagonalization_lie))) _).smul_left _).smul_right _
  have g_at_base : g 0 = 1 := by rw [← eg, ← e2_of_zero (D := D)]; simp [cone_vector]
  have property_N : ∀ u, is_good_transform D (g u) := fun u => eg u ▸ (H.property_N D).1 _ ((pow_three' _).trans (power_p_minus_one_in_closure _ _ _))
  have growth_subalgebra : ∀ 𝓡 : Subalgebra ℂ (V a → ℂ), (∀ j, (· j) ∈ 𝓡) → (∀ i k, (G · i k) ∈ 𝓡) → ∀ u, matrix_entrywise_polynomial_growth_bound 𝓡 fun z => g u * (g (-z) * (G z * S₁)) :=
    fun 𝓡 h h' u => (matrix_entrywise_polynomial_growth_bound.const _).mul (matrix_entrywise_polynomial_growth_bound.mul (by simp only [← eg]; exact (is_polynomial_function_analytic_geometry_and_lie_algebra.cluster_set_def (is_polynomial_function_analytic_geometry_and_lie_algebra.neg_2 h) _).e2)
      fun i k => map_finset_sum_matrix (h' i) fun l => 𝓡.algebraMap_mem (S₁ l k))
  obtain ⟨m, m1, double_poly_map, ad_J_is_idempotent_cubed⟩ : ∃ m : V a → sq_matrix D.n ℂ, (∀ z ∈ full_partition_conditions (3 / 4) a, ∀ j, m (z + Pi.single j 1) = m z) ∧ (∀ z ∈ full_partition_conditions (3 / 4) a,
      (∀ u, matrix_entrywise_polynomial_growth_bound (analytic_at_subalgebra_matrix_regularity_and_sqrt z) fun z => g u * m z) ∧ m z * D.filter_add_step D.y₀ = m z ∧ multiplicative_submultiplicative (g z * m z) (y z)) ∧ ∀ u, ∃ k : ℕ, ∀ z ∈ full_partition_conditions (3 / 4) a,
        (∀ j, |(z j).re| ≤ 1) → ∀ i j, ‖(g u * m z) i j‖ ≤ Real.exp (1 + ∑ j, ((z j).im + 1)) ^ k := by
    refine ⟨fun z => g (-z) * (G z * S₁), fun z u j => ?_, fun z u => ⟨growth_subalgebra _ (fun j => analyticAt_pi_iff.1 analyticAt_id j) fun i k =>
      (product_height.analytic i k).1 z u, by rw [mul_assoc, Matrix.mul_assoc, (fl z u).1], ?_⟩, fun u => ?_⟩
    · beta_reduce
      rw [((product_height.affine_transform z u).2 j).1, eT, ← one_smul ℂ (unit_conjugate _), ← log2_color_count, eg, Matrix.mul_assoc, ga, neg_add, neg_add_cancel_right]
    · have hy := affine_transform.2.1 (show z ∈ full_partition_conditions 1 a from fun j => lt_trans (by norm_num) (u j))
      choose c hc using fun j => ((fl z u).2.1 (D.filter_add_step (y z) *ᵥ Pi.single j 1)).1 (by rw [mulVec_mulVec, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.p_composition_eq_inter hy])
      rw [ga, add_neg_cancel, g_at_base, one_mul]
      exact ⟨hy, ext_iff_mulVec.2 fun v => (mulVec_mulVec _ _ _).symm.trans (((fl z u).2.1 _).2 ⟨v, rfl⟩), of fun i j => c j i,
        Matrix.ext fun i j => (congrFun (hc j) i).trans (by simp)⟩
    have s0 : ∀ z ∈ full_partition_conditions (3 / 4) a, ∀ j ∈ Finset.univ, 0 ≤ (z j).im + 1 := fun z u j _ => by linarith [u j]
    have s1 : ∀ z ∈ {z ∈ full_partition_conditions (3 / 4) a | ∀ j, |(z j).re| ≤ 1}, 2 ≤ Real.exp (1 + ∑ j, ((z j).im + 1)) := fun z u =>
      le_trans (by linarith [Finset.sum_nonneg (s0 z u.1)]) (Real.add_one_le_exp _)
    choose k hk using growth_subalgebra (algebraic_group_decomposition _ _ s1) (fun j => ⟨1, fun z u => (norm_le_abs_re_add_abs_im _).trans (le_trans (by
      have := Finset.single_le_sum (s0 z u.1) (Finset.mem_univ j)
      linarith [u.2 j, show |(z j).im| ≤ 1 + ∑ j, ((z j).im + 1) from abs_le.2 ⟨by linarith [u.1 j], by linarith⟩])
        ((Real.add_one_le_exp _).trans_eq (pow_one _).symm))⟩) (fun i l => ⟨R' + R', fun z u => (product_height.to_onnf_abbrev z u.1 u.2 i l).1.trans (by
      rw [pow_add, Real.exp_nat_mul]
      exact mul_le_mul (le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two (s1 z u) _))
        (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (le_add_of_nonneg_left zero_le_one)) _) (by positivity) (by positivity))⟩) u
    exact ⟨Finset.univ.sup (uncurry k), fun z v w i j => (hk i j z ⟨v, w⟩).trans (pow_le_pow_right₀ (one_le_two.trans (s1 z ⟨v, w⟩))
      (Finset.le_sup (f := uncurry k) (Finset.mem_univ (i, j))))⟩
  clear growth_subalgebra fl product_height eT G G' S₀ S₁
  have up : ∀ z ∈ full_partition_conditions (3 / 4) a, ∀ j, ∀ ζ ∈ bounded_rational_matrix_shadowing_orbit_matrix_bounds, update z j ζ ∈ full_partition_conditions (3 / 4) a := fun z u j ζ v =>
    (forall_update_iff z fun _ w => -(3 / 4) < w.im).2 ⟨v, fun l _ => u l⟩
  have st : ∀ (S : Finset (Fin a)) j, j ∉ S → (∀ z ∈ full_partition_conditions (3 / 4) a, ∃ x, multiplicative_submultiplicative (g (S.piecewise 0 z) * m z) x) → ∀ z ∈ full_partition_conditions (3 / 4) a,
      transcendence_setup_transcendence_approximation_main (int_to_rat_coe (N j)) ∧ ∃ β : ℂ → vec_2 D.n ℝ, Set.MapsTo β q_expansion_image_ball D.X ∧ AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) q_expansion_image_ball ∧
        ∀ ζ ∈ bounded_rational_matrix_shadowing_orbit_matrix_bounds, multiplicative_submultiplicative (g ((insert j S).piecewise 0 z) * m (update z j ζ)) (β (Periodic.qParam 1 ζ)) := fun S j n h z u => by
    obtain ⟨k, hk⟩ := ad_J_is_idempotent_cubed ((insert j S).piecewise 0 z)
    refine analytic_parametrization_bound H (minimum_exponential_sum_implies_zero_derivative _ _ ((one_smul ℂ _).symm.trans (log2_color_count j 1).symm)) (k := k)
      (C := Real.exp (2 + ∑ l ∈ Finset.univ \ {j}, ((z l).im + 1)) ^ k) (fun ζ v => ⟨fun i l => ?_, ?_,
        by rw [mul_assoc, (double_poly_map _ (up z u j ζ v)).2.1], ?_⟩) fun ζ v i l => ?_
    · exact (AnalyticAt.differentiableAt ((double_poly_map _ (up z u j ζ v)).1 _ i l)).comp ζ (hasDerivAt_update z j ζ).differentiableAt
    · rw [← m1 _ (up z u j ζ v) j, show update z j (ζ + 1) = update z j ζ + Pi.single j 1 from funext fun l => by
        by_cases c : l = j <;> simp [c]]
    · rw [← log2_color_count, eg, ga, show Pi.single j ζ + _ = S.piecewise 0 (update z j ζ) from funext fun l => by
        by_cases c : l = j <;> by_cases d : l ∈ S <;> simp [c, d, n]]
      exact h _ (up z u j ζ v)
    · have w := up z u j ζ (lt_trans (by norm_num) v)
      obtain ⟨z', e1, e2⟩ := truncated_composition_in_kernel m1 w
      rw [← e2, Real.exp_nat_mul, ← mul_pow, ← Real.exp_add]
      refine (hk z' (fun l => (w l).trans_eq (e1 l).1.symm) (fun l => (e1 l).2) i l).trans_eq (congrArg (Real.exp · ^ k) ?_)
      simp only [(e1 _).1, apply_update (fun _ (w : ℂ) => w.im + 1), Finset.sum_update_of_mem (Finset.mem_univ j)]
      ring
  have cs : ∀ S : Finset (Fin a), ∀ z ∈ full_partition_conditions (3 / 4) a, ∃ x, multiplicative_submultiplicative (g (S.piecewise 0 z) * m z) x := fun S => S.induction_on
    (fun z u => ⟨y z, by rw [Finset.piecewise_empty]; exact (double_poly_map z u).2.2⟩) fun j S n h z u => (st S j n h z u).2.elim fun β w =>
      ⟨_, by simpa only [update_eq_self] using w.2.2 _ (u j)⟩
  have al := fun j => st _ j (Finset.notMem_erase j Finset.univ) (cs _)
  have c1 := cs Finset.univ
  have i_e_anticommutation : ∀ (j : Fin a) (z : V a), (insert j (Finset.univ.erase j)).piecewise (0 : V a) z = (0 : V a) := fun j z => funext fun l =>
    Finset.piecewise_eq_of_mem _ _ _ (Finset.subset_insert_iff.2 subset_rfl (Finset.mem_univ l))
  simp only [i_e_anticommutation, Finset.piecewise_univ, g_at_base, one_mul] at al c1
  choose! x hx using c1
  have h0 : ∀ z : V a, (∀ j, 0 ≤ (z j).im) → z ∈ full_partition_conditions (3 / 4) a := fun z u j => lt_of_lt_of_le (by norm_num) (u j)
  refine ⟨fun j => (al j 0 (h0 0 fun _ => le_rfl)).1, fun z u => ?_⟩
  let s : V a := fun j => (z j).re
  have ch : ∀ S : Finset (Fin a), almost_complex_lattice_automorphic.H.Eqv D ((2 ^ R * 2 ^ R) ^ S.card) (x s) (x (S.piecewise z s)) := fun S => S.induction_on
    (by rw [Finset.piecewise_empty, Finset.card_empty, pow_zero]; exact equiv_refl_derivation_property_equivalence) fun j S n h => by
      have p : ∀ l, 0 ≤ (S.piecewise z s l).im := fun l => S.piecewise_cases (p := fun w : ℂ => 0 ≤ w.im) z s (u l).2 le_rfl
      obtain ⟨β, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := (al j _ (h0 _ p)).2
      have l : ball (0 : ℂ) 2 ⊆ q_expansion_image_ball := ball_subset_ball (le_trans (by linarith [Real.two_le_pi]) (Real.add_one_le_exp _))
      have k : ∀ ζ : ℂ, 0 ≤ ζ.im → x (update (S.piecewise z s) j ζ) = β (Periodic.qParam 1 ζ) ∧ ‖Periodic.qParam 1 ζ - 0‖ ≤ 2 / 2 := fun ζ v =>
        have w : ζ ∈ bounded_rational_matrix_shadowing_orbit_matrix_bounds := lt_of_lt_of_le (by norm_num) v
        ⟨(card_le_two_pow_T ζ w).eq H (hx _ (up _ (h0 _ p) j ζ w)), by simpa [Periodic.qParam] using (Q_leq_hom_subgroup (w := 0)).2 v⟩
      rw [Finset.card_insert_of_notMem n, pow_succ, Finset.piecewise_insert, (k _ (u j).2).1]
      refine equiv_trans_mul (by positivity) (by positivity) h ?_
      rw [← update_eq_self j (S.piecewise z s), (k _ (p j)).1]
      exact iterate_R_ge_two to_transfer_data two_pos (bound_iterated.mono_left l) (k_leq_R_bound.mono l) (k _ (p j)).2 (k _ (u j).2).2
  have c2 := ch Finset.univ
  rw [Finset.piecewise_univ, Finset.card_univ, Fintype.card_fin] at c2
  have eZ : unit_conjugate (∑ j, (z j).re • int_to_rat_coe (N j)) = cone_vector N s := funext fun i => by simp [cone_vector, unit_conjugate, s, Finset.sum_apply]
  have t := fun w v => (hx w v).transpose_2 (property_N s) (eg s ▸ eZ ▸ exp_action_on_X H (minimum_exponential_sum_implies_zero_derivative _ _ eZ) (hx w v).1)
  have abs_le_one_cases := equiv_invariant_under_linear_map (L.exp_ad_preserves_data_structure D (∑ j, (z j).re • int_to_rat_coe (N j))).1 c2
  have us := h0 s fun _ => le_rfl
  have frobenius_good_unit_preserved := h0 z fun j => (u j).2
  rw [(double_poly_map s us).2.2.eq H (t s us)] at abs_le_one_cases
  have ln : Set.MapsTo (fun ζ : ℂ => ζ • s) (ball (1 / 2) 1) (full_partition_conditions 1 a) := fun ζ v j => by
    have : |ζ.im| < 1 := by simpa using (abs_im_le_norm _).trans_lt (mem_ball_iff_norm.1 v)
    simpa [s] using neg_lt_of_abs_lt ((abs_mul ζ.im (z j).re).trans_lt (mul_lt_one_of_nonneg_of_lt_one_left (abs_nonneg _) this (u j).1))
  have main_result_step_three := iterate_R_ge_two to_transfer_data (β := fun ζ => y (ζ • s)) (t := 0) (t' := 1) one_pos (affine_transform.2.1.comp ln) (fun ζ v =>
    (affine_transform.2.2.1 _ (ln v)).comp (f := fun ζ : ℂ => ζ • s) (analyticAt_id.smul analyticAt_const)) (by norm_num) (by norm_num)
  rw [zero_smul, one_smul] at main_result_step_three
  have r : 4 ≤ R := le_trans (by norm_num) to_transfer_data.submatrix_2.1
  have o : (1 : ℝ) ≤ 2 ^ R * 2 ^ R := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_pow₀ one_le_two)
  refine ⟨_, (t z frobenius_good_unit_preserved).1, (p_adic_norm_formula to_transfer_data.submatrix_2.2 (by omega) (double_poly_map 0 (h0 0 fun _ => le_rfl)).2.2.1 (t z frobenius_good_unit_preserved).1 b (one_le_mul_of_one_le_of_one_le o
    (one_le_pow₀ o)) (equiv_trans_mul (by positivity) (by positivity) main_result_step_three abs_le_one_cases)).trans (le_trans (mul_le_mul_of_nonneg_right ((pow_succ' _ _).ge.trans
      (pow_le_pow_right₀ o (Nat.succ_le_succ nil.1))) (by positivity)) (by exact_mod_cast rational_num_bound r)), (t z frobenius_good_unit_preserved).to (eg _ ▸ property_N _) ?_⟩
  rw [eg, ga, show _ + s = z from funext fun j => (add_comm _ _).trans ((congrArg _ (mul_comm _ _)).trans (re_add_im (z j)))]
  exact (double_poly_map z frobenius_good_unit_preserved).2.2
end fast_growing_bounds_algebraic.analytic_diophantine_approximation.analytic_approximation_on_closed_ball
