import Proofs.bounded_point_height
import Proofs.diophantine_approximation_bounds_4
import Proofs.trace_bilinear_form_lifts
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace theta_series_lie_algebra.pade_approximation_main
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
open approximation_growth_bounds (E growth_param_conditions Le)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {m n m' n' : Type} {X Y : ℕ}
def matrix_submatrix_linear_map (e : m' → m) (f : n' → n) : Matrix m n ℚ →ₗ[ℚ] Matrix m' n' ℚ :=
  ⟨⟨fun A => A.submatrix e f, fun _ _ => rfl⟩, fun _ _ => rfl⟩
theorem bounded_rational_matrix_lie_algebra_height_and_submodule.main_result_step_one [Fintype n] {A : Matrix n n ℚ} (h : bounded_rational_matrix_lie_algebra_height_and_submodule X A) : ∃ z : ℤ, |z| ≤ (Fintype.card n * X : ℕ) ∧ (z : ℚ) = A.trace := by
  obtain ⟨B, b, rfl⟩ := h
  exact ⟨B.trace, (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (X : ℤ) fun i _ => b i i).trans
    (le_of_eq (by rw [Finset.card_univ, nsmul_eq_mul, Nat.cast_mul]))), by simp [trace]⟩
theorem bilinear_form_orthogonal_bound [DecidableEq m] [DecidableEq n] {U : Submodule ℚ (Matrix m n ℚ)} (h : bounded_rational_submodule U X)
    (β : LinearMap.BilinForm ℚ (Matrix m n ℚ)) (hβ : ∀ x, bounded_rational_matrix_lie_algebra_height_and_submodule X x → derivation_frame_existence Y (β x)) : bezout_coprime_data (β.orthogonal U) Y :=
  ⟨β '' {x ∈ U | bounded_rational_matrix_lie_algebra_height_and_submodule X x}, by rintro _ ⟨x, hx, rfl⟩; exact hβ x hx.2, fun y => ⟨by
    rintro hy _ ⟨x, hx, rfl⟩; exact hy x hx.1, fun hy x hx => by
    have := push (s := {0}) h (LinearMap.flip β y) (fun B b m => hy _ ⟨_, ⟨m, B, b, rfl⟩, rfl⟩) x hx
    rwa [Submodule.span_zero_singleton, Submodule.mem_bot] at this⟩⟩
end
theorem centralizer_submodule_bound {Y : ℕ} {t : matrix_over g ℚ} (h : bounded_rational_matrix_lie_algebra_height_and_submodule Y t) {𝔷 : Lie g} (z : ∀ A, A ∈ 𝔷 ↔ A * t = t * A) :
    bezout_coprime_data 𝔷.toSubmodule (Fintype.card (fin_g_coproduct g) * (1 * Y) + Fintype.card (fin_g_coproduct g) * (Y * 1)) :=
  ⟨Set.range fun p : fin_g_coproduct g × fin_g_coproduct g => entryLinearMap ℚ ℚ p.1 p.2 ∘ₗ (LinearMap.mulRight ℚ t - LinearMap.mulLeft ℚ t), by
    rintro _ ⟨p, rfl⟩
    exact bounded_integer_lift_iff_entrywise.2 fun a b => bounded_integer_lift_iff_entrywise.1 (((bounded_integer_lift_single a b).mul h).sub_2 (h.mul (bounded_integer_lift_single a b))) p.1 p.2,
  fun x => (z x).trans (sub_eq_zero.symm.trans ⟨by rintro hx _ ⟨p, rfl⟩; exact congrFun (congrFun hx p.1) p.2,
    fun hx => Matrix.ext fun a b => hx _ ⟨(a, b), rfl⟩⟩)⟩
theorem lie_algebra_projection_bounds (m1 : seminorm_axioms) {𝔮 : Lie (g + r)} (hp : ∀ A ∈ 𝔮, is_block_upper_triangular A) (hw : central_element g r ∈ 𝔮) {X : ℕ}
    (h : bounded_rational_submodule 𝔮.toSubmodule X) : bounded_rational_submodule (zeta_eval_pair 𝔮).toSubmodule X ∧ bounded_rational_submodule (poly_q_is 𝔮) X ∧ bounded_rational_submodule (p_ne_two_jet_integral_uniqueness 𝔮) X := by
  have e0 : ∀ c a v S, matrix_submatrix_linear_map (fun i => g_inverse_lipschitz g r (.inl i)) (fun i => g_inverse_lipschitz g r (.inl i)) (submodule_of_sub c a v S) = a :=
    fun c a v S => by ext i j; change submodule_of_sub c a v S (g_inverse_lipschitz g r _) (g_inverse_lipschitz g r _) = _; rw [submodule_of_sub, fromBlocks_decomp]; rfl
  have e1 : ∀ c a v S, matrix_submatrix_linear_map (fun i => g_inverse_lipschitz g r (.inl i)) (fun i => g_inverse_lipschitz g r (.inr (.inr i))) (submodule_of_sub c a v S) = v :=
    fun c a v S => by ext i j; change submodule_of_sub c a v S (g_inverse_lipschitz g r _) (g_inverse_lipschitz g r _) = _; rw [submodule_of_sub, fromBlocks_decomp]; rfl
  have e2 : ∀ c a v S, matrix_submatrix_linear_map (fun i => g_inverse_lipschitz g r (.inr (.inl i))) (fun i => g_inverse_lipschitz g r (.inr (.inr i))) (submodule_of_sub c a v S) = S :=
    fun c a v S => by ext i j; change submodule_of_sub c a v S (g_inverse_lipschitz g r _) (g_inverse_lipschitz g r _) = _; rw [submodule_of_sub, fromBlocks_decomp]; rfl
  have k : ∀ A ∈ 𝔮, ∃ c, ∃ a ∈ zeta_eval_pair 𝔮, ∃ v ∈ poly_q_is 𝔮, ∃ S ∈ p_ne_two_jet_integral_uniqueness 𝔮, A = submodule_of_sub c a v S := fun A hA => by
    obtain ⟨c, a, v, S, -, -, rfl⟩ := (iff_decomposition m1).1 (hp A hA)
    obtain ⟨h0, h1, h2⟩ := adjusted_value m1 hp (𝔮.le_normalizer hw) hA
    refine ⟨c, a, (diagonal_component_membership m1 hp).2 (Set.mem_of_eq_of_mem ?_ (𝔮.sub_mem h0 (𝔮.smul_mem c hw))), v, h1, S, h2, rfl⟩
    change tuple_to_linear_map ℚ m1 (0, a, 0, 0) = tuple_to_linear_map ℚ m1 (c, a, 0, 0) - c • tuple_to_linear_map ℚ m1 (1, 0, 0, 0)
    rw [← map_smul, ← map_sub]; congr 1; simp
  refine ⟨fun a ha => ?_, fun a ha => ?_, fun a ha => ?_⟩
  · rw [← e0 0 a 0 0]
    refine push h _ (fun B b m => ?_) _ ((diagonal_component_membership m1 hp).1 ha)
    refine ⟨?_, bounded_rational_matrix_lie_algebra_height_and_submodule.sub' _ _ ⟨B, b, rfl⟩⟩
    obtain ⟨c, a, ha, v, -, S, -, e⟩ := k _ m
    rwa [e, e0]
  · rw [← e1 0 0 a 0]
    refine push h _ (fun B b m => ?_) _ ((vector_component_membership m1).1 ha)
    refine ⟨?_, bounded_rational_matrix_lie_algebra_height_and_submodule.sub' _ _ ⟨B, b, rfl⟩⟩
    obtain ⟨c, a, -, v, ha, S, -, e⟩ := k _ m
    rwa [e, e1]
  · rw [← e2 0 0 0 a]
    refine push h _ (fun B b m => ?_) _ ((symmetric_component_membership m1).1 ha)
    refine ⟨?_, bounded_rational_matrix_lie_algebra_height_and_submodule.sub' _ _ ⟨B, b, rfl⟩⟩
    obtain ⟨c, a, -, v, -, S, ha, e⟩ := k _ m
    rwa [e, e2]
def commuting_element_property (𝔫 : Lie g) (t : matrix_over g ℚ) : Prop := ∀ τ, matrix_quadratic_form_bounds.compatible_tau_lie 𝔫 τ → ∃ τ' ∈ matrix_quadratic_form_bounds.shifted_set 𝔫 τ, cast_to_complex τ' * toR t = toR t * cast_to_complex τ' ∧
  ∀ A ∈ 𝔫, A * t = t * A → cast_to_complex τ' * toR A = toR A * cast_to_complex τ'
theorem bounded_commuting_element_existence (le_H_plus_one_times_pi : gram_matrix_determinant) (t1 : gaussian_sum_period_domain.analytic_diophantine_approximation) (g R : ℕ) (d1 : Fintype.card (fin_g_coproduct g) ≤ R) (d2 : Fintype.card (fin_g_coproduct g × fin_g_coproduct g) ≤ R) :
    ∃ f, transcendental_witness 18 R f ∧ ∀ (𝔫 : Lie g) X, bounded_rational_submodule 𝔫.toSubmodule X → ∃ t ∈ 𝔫, bounded_rational_matrix_lie_algebra_height_and_submodule (f X) t ∧ commuting_element_property 𝔫 t := by
  have k := poly_growth_bound_fintype_card_alt R (fin_g_coproduct g × fin_g_coproduct g)
  have n := transcendental_witness.const R (Fintype.card (fin_g_coproduct g))
  refine ⟨_, (k.comp (k.add (k.comp ((k.comp (n.mul (n.mul ((transcendental_witness.const R 1).mul (transcendental_witness.identity_is_polynomial_growth R))))).add
    (transcendental_witness.const R 1))))).mono, fun 𝔫 X h => ?_⟩
  let β : LinearMap.BilinForm ℚ (matrix_over g ℚ) := (LinearMap.mul ℚ (matrix_over g ℚ)).flip.compr₂ (traceLinearMap _ ℚ ℚ)
  have s1 := bounded_dual_implies_rational_submodule (bilinear_form_orthogonal_bound h β fun x hx => bounded_integer_lift_iff_entrywise.2 fun i j => ((bounded_integer_lift_single i j).mul hx).main_result_step_one)
  have hW : ∀ y, y ∈ β.orthogonal 𝔫.toSubmodule ↔ ∀ x ∈ 𝔫, (y * x).trace = 0 := fun _ => Iff.rfl
  generalize β.orthogonal 𝔫.toSubmodule = W at s1 hW
  beta_reduce
  generalize bound_composed (fin_g_coproduct g × fin_g_coproduct g) (Fintype.card (fin_g_coproduct g) * _) = Y at s1 ⊢
  have s2 : bounded_rational_submodule (W ⊔ Submodule.span ℚ {J (Fin g) ℚ}) (Y + 1) := sup_le
    (s1.trans (Submodule.span_mono fun A h => ⟨Submodule.mem_sup_left h.1, bounded_rational_matrix_lie_algebra_height_and_submodule.mono h.2 (Nat.le_succ Y)⟩))
    (Submodule.span_mono (Set.singleton_subset_iff.2 ⟨Submodule.mem_sup_right (Submodule.mem_span_singleton_self _),
      base_case_zero_power.mono (Nat.le_add_left 1 Y)⟩))
  have cancellation_mod_three := bounded_dual_implies_rational_submodule ((rational_submodule_has_bounded_dual h).good_map_inter (rational_submodule_has_bounded_dual s2))
  generalize bound_composed (fin_g_coproduct g × fin_g_coproduct g) (bound_composed (fin_g_coproduct g × fin_g_coproduct g) X + _) = Z at cancellation_mod_three ⊢
  have pair_element : omega_is_good (J (Fin g) ℤ) = J (Fin g) ℚ := integral_span_base_change ℚ
  by_cases c : ∃ x ∈ 𝔫.toSubmodule ⊓ (W ⊔ Submodule.span ℚ {J (Fin g) ℚ}), bounded_rational_matrix_lie_algebra_height_and_submodule Z x ∧ x ∉ W
  · obtain ⟨_, ⟨x1, c0_prime_bound⟩, ⟨B, b, rfl⟩, n0_times_c0_cubed_bound⟩ := c
    obtain ⟨w, hw, _, hy, e⟩ := Submodule.mem_sup.1 c0_prime_bound
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    have a0 : a.num ≠ 0 := Rat.num_ne_zero.2 (by rintro rfl; exact n0_times_c0_cubed_bound (by rwa [← e, zero_smul, add_zero]))
    have e1 : omega_is_good ((a.num * a.den) • B) = ((a.num : ℚ) * a.den) • B.map (Int.cast : ℤ → ℚ) := by
      ext i j; simp only [omega_is_good, map_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; rfl
    refine ⟨_, x1, ⟨B, b, rfl⟩, fun τ hτ => ?_⟩
    obtain ⟨τ', h4, h5⟩ := t1 g 𝔫 τ (a.num.natAbs * a.num.natAbs) ((a.num * a.den) • B) hτ
      (Nat.mul_pos (Int.natAbs_pos.2 a0) (Int.natAbs_pos.2 a0))
      (e1 ▸ 𝔫.smul_mem _ x1) ((hW _).1 (by
        rw [e1, ← e, pair_element, ← Int.cast_natCast, Int.natAbs_mul_self, smul_add, smul_smul, mul_assoc, mul_comm _ a,
          Rat.mul_den_eq_num, Int.cast_mul, sub_add_cancel_right]
        exact W.neg_mem (W.smul_mem _ hw)))
    have reduction_coordinate_height_dichotomy : ∀ A ∈ 𝔫, A * B.map (Int.cast : ℤ → ℚ) = B.map (Int.cast : ℤ → ℚ) * A → cast_to_complex τ' * toR A = toR A * cast_to_complex τ' :=
      fun A hA h => h5.2 A hA (by rw [e1, mul_smul_comm, smul_mul_assoc, h])
    exact ⟨τ', h4, reduction_coordinate_height_dichotomy _ x1 rfl, reduction_coordinate_height_dichotomy⟩
  · refine ⟨0, zero_mem _, bounded_integer_lift_zero, fun τ hτ => ?_⟩
    obtain ⟨N, hN, h1⟩ := (le_H_plus_one_times_pi g 𝔫 τ hτ).2.2.1
    obtain ⟨t, h2, h3⟩ := h1 (J (Fin g) ℤ)
    have h4 := (hW _).2 h3
    have h5 : omega_is_good t ∈ W := (cancellation_mod_three.trans (Submodule.span_le.2 fun x hx => not_not.1 fun n => c ⟨x, hx.1, hx.2, n⟩))
      ⟨h2, Submodule.mem_sup.2 ⟨_, W.neg_mem h4, _, Submodule.mem_span_singleton.2 ⟨(N : ℚ), rfl⟩, by
        rw [pair_element, neg_sub, sub_add_cancel]⟩⟩
    have z : omega_is_good (0 : matrix_over g ℤ) = 0 := Matrix.map_zero _ Int.cast_zero
    obtain ⟨τ', reduction_coordinate_height_dichotomy, h7⟩ := t1 g 𝔫 τ N 0 hτ hN (z ▸ zero_mem _) ((hW _).1 (by
      rw [z, sub_zero]; exact sub_add_cancel ((N : ℚ) • omega_is_good (J (Fin g) ℤ)) (omega_is_good t) ▸ W.add_mem h4 h5))
    have z_sub_x_ne_zero : ∀ A ∈ 𝔫, A * 0 = 0 * A → cast_to_complex τ' * toR A = toR A * cast_to_complex τ' := fun A hA h => h7.2 A hA (by rwa [z])
    exact ⟨τ', reduction_coordinate_height_dichotomy, z_sub_x_ne_zero _ (zero_mem _) rfl, z_sub_x_ne_zero⟩
theorem lie_algebra_decomposition_main (l1 : inverse_sq_list) (choice_cp_log_q_bound : analytic_coordinate_subalgebra) (m1 : seminorm_axioms) (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) (transfer_integral_closure : orbit_stabilizer_axioms) (stabilizer_axioms : stabilizer_classification_axioms) (pair_descent : orbit_topology_axioms) {𝔮 𝔟 : Lie (g + r)}
    {T : triplet_structure (g + r)} (hA : good_sequence_properties 𝔮 T) (hw : central_element g r ∈ 𝔮) (h1 : 𝔟 ≤ 𝔮) (h2 : 𝔮 ≤ 𝔟.normalizer)
    {t : matrix_over g ℚ} (ht : commuting_element_property (zeta_eval_pair 𝔟) t) (L : Sub r) (hL : L = p_ne_two_jet_integral_uniqueness 𝔮) : ∃ 𝔷 : Lie g, (∀ A, A ∈ 𝔷 ↔ A * t = t * A) ∧
      principal_element_conditions (zeta_eval_pair 𝔮 ⊓ 𝔷) (poly_q_is 𝔮 ⊓ (alternating_bilinear_form_siegel_parabolic_covering g r ℚ).orthogonal (poly_q_is 𝔟)) L ∧
      lie_algebra_extension_property 𝔮 𝔟 (mk true (zeta_eval_pair 𝔮 ⊓ 𝔷) (poly_q_is 𝔮 ⊓ (alternating_bilinear_form_siegel_parabolic_covering g r ℚ).orthogonal (poly_q_is 𝔟)) L) (L ⊓ p_ne_two_jet_integral_uniqueness 𝔟) := by
  have of_symm_c := hA.2.1
  have pb : ∀ A ∈ 𝔟, is_block_upper_triangular A := fun A h => of_symm_c A (h1 h)
  obtain ⟨diagonal_torus_element_root_group_frobenius, -, eq, -⟩ := (stabilizer_axioms g r T hA.1).2.2.1 𝔮 of_symm_c (𝔮.le_normalizer hw)
  replace eq := eq hw
  have nb : ∀ T, good_sequence_properties 𝔮 T → compatible_tau_lie 𝔟 T := fun T h =>
    (((transfer_integral_closure g r).2.2 T h.1).2.2.2.1 𝔟 pb).2 ((((transfer_integral_closure g r).2.2 T h.1).2.1 𝔮 h.2.2).trans h2)
  have gb : ∀ T, good_sequence_properties 𝔮 T → (matrix_quadratic_form_bounds.compatible_tau_lie (zeta_eval_pair 𝔟) (delta_i T) ∧ ∀ b ∈ poly_q_is 𝔟, cast_to_complex (delta_i T) * map_to_real_x b ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ (poly_q_is 𝔟)) ∧ _ := fun T h =>
    have a := (stabilizer_axioms g r T h.1).2.2.1 𝔟 pb (h2 hw)
    have b := ((stabilizer_axioms g r T h.1).2.1 _ _ _ a.1).2.1 (a.2.2.2 (nb T h)).1
    ⟨⟨b.1, fun x hx => (b.2.1 x hx).1⟩, (a.2.2.2 (nb T h)).2.1⟩
  have cp := is_compl_via_orthogonal l1 hA.1.2 (gb T hA).1.2
  have weight_le_of_val_zero_le : zeta_eval_pair 𝔟 ≤ zeta_eval_pair 𝔮 := fun _ h => (diagonal_component_membership m1 of_symm_c).2 (h1 ((diagonal_component_membership m1 pb).1 h))
  have r_le_f_r : poly_q_is 𝔟 ≤ poly_q_is 𝔮 := fun _ h => (vector_component_membership m1).2 (h1 ((vector_component_membership m1).1 h))
  have phi_le_psi_of_neg_shift : p_ne_two_jet_integral_uniqueness 𝔟 ≤ p_ne_two_jet_integral_uniqueness 𝔮 := fun _ h => (symmetric_component_membership m1).2 (h1 ((symmetric_component_membership m1).1 h))
  have L2 := hL.le
  have pade_approximation_main : p_ne_two_jet_integral_uniqueness 𝔮 ≤ L ⊔ p_ne_two_jet_integral_uniqueness 𝔟 := hL.ge.trans le_sup_left
  have analytic_coordinate_subalgebra := fun x hx y hy => hL.ge (diagonal_torus_element_root_group_frobenius.2.2.2 x hx y hy)
  obtain ⟨𝔷, integer_matrix_one, total_scale⟩ := (choice_cp_log_q_bound g).2.2.2.1 {t}
  simp only [Set.forall_mem_singleton] at integer_matrix_one total_scale
  have tr : principal_element_conditions (zeta_eval_pair 𝔮 ⊓ 𝔷) (poly_q_is 𝔮 ⊓ (alternating_bilinear_form_siegel_parabolic_covering g r ℚ).orthogonal (poly_q_is 𝔟)) L := ⟨fun a h => diagonal_torus_element_root_group_frobenius.1 a h.1, fun S h => diagonal_torus_element_root_group_frobenius.2.1 S (L2 h),
    fun a ha v boolean_component_weight => ⟨diagonal_torus_element_root_group_frobenius.2.2.1 a ha.1 v boolean_component_weight.1, fun x hx => by
      have h4 := (𝔟.mem_normalizer_iff _).1 (h2 ((diagonal_component_membership m1 of_symm_c).1 ha.1)) _ ((vector_component_membership m1).1 hx)
      rw [bracket_formula _ _ _ _ _ _ m1 (diagonal_torus_element_root_group_frobenius.1 a ha.1) zero_is_central] at h4
      have h5 := (adjusted_value m1 pb (h2 hw) h4).2.1
      simp only [Matrix.mul_zero, smul_zero, sub_zero, add_zero, zero_smul] at h5
      exact (trace_bilinear_form_adjoint (diagonal_torus_element_root_group_frobenius.1 a ha.1) x v).trans (neg_eq_zero.2 (boolean_component_weight.2 _ h5))⟩, fun x hx y hy => analytic_coordinate_subalgebra x hx.1 y hy.1⟩
  obtain ⟨hm, e0, e1, e2⟩ := (m1 g r).2.2.2 true _ _ _ tr
  have le : mk true (zeta_eval_pair 𝔮 ⊓ 𝔷) (poly_q_is 𝔮 ⊓ (alternating_bilinear_form_siegel_parabolic_covering g r ℚ).orthogonal (poly_q_is 𝔟)) L ≤ 𝔮 := fun A hA => by
    obtain ⟨c, hc, a, ha, v, boolean_component_weight, S, hS, e⟩ := (hm A).1 hA
    exact eq.ge ((((m1 g r).2.2.2 true _ _ _ diagonal_torus_element_root_group_frobenius).1 A).2 ⟨c, hc, a, ha.1, v, boolean_component_weight.1, S, L2 hS, e⟩)
  have hw' := element_in_normalizer_bounded_integer_lifts_and_rational_submodules m1 tr true
  have block_sign_matrix := fun T h => ((stabilizer_axioms g r T h).2.1 _ _ _ tr).1.2
  clear hm
  refine ⟨𝔷, integer_matrix_one, tr, ?_⟩
  generalize mk true (zeta_eval_pair 𝔮 ⊓ 𝔷) (poly_q_is 𝔮 ⊓ (alternating_bilinear_form_siegel_parabolic_covering g r ℚ).orthogonal (poly_q_is 𝔟)) L = h_lie_subalgebra at *
  refine ⟨⟨h1, h2, le, fun A hA => ?_⟩, fun T h => ?_⟩
  · obtain ⟨S, hS, rfl⟩ := ((m1 g r).2.2.1 _ A).1 hA
    exact ⟨(symmetric_component_membership m1).1 (e2.ge hS.1), (symmetric_component_membership m1).1 hS.2⟩
  obtain ⟨a0, a1, a2⟩ := ((stabilizer_axioms g r T h.1).2.1 _ _ _ diagonal_torus_element_root_group_frobenius).1.1 (eq ▸ h :)
  obtain ⟨τ', bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := ht _ (gb T h).1.1
  obtain ⟨x, hx, v', hv', ev⟩ := Submodule.mem_sup.1 (scalar_extend_sup ℝ (A := poly_q_is 𝔟) (B := poly_q_is 𝔮 ⊓ (alternating_bilinear_form_siegel_parabolic_covering g r ℚ).orthogonal (poly_q_is 𝔟))
    (by rw [inf_comm, ← sup_inf_assoc_of_le _ r_le_f_r, cp.sup_eq_top, top_inf_eq]) a1)
  obtain ⟨s', hs', y, hy, twisted_eval_hom⟩ := Submodule.mem_sup.1 (scalar_extend_sup ℂ pade_approximation_main a2)
  obtain ⟨c1, c2, abs_le_one_cases, main_result_step_three, -⟩ := (ad_J_is_idempotent_cubed g r).2.1 τ' bound_iterated.1 v' s' (symm_from_span_membership ℂ tr.2.1 _ hs')
  have d1 : good_sequence_properties h_lie_subalgebra (scaled_y0 τ' v' s') := block_sign_matrix _ c1 (by
    rw [c2, abs_le_one_cases, main_result_step_three]
    refine ⟨⟨bound_iterated.1, tr.1, ?_⟩, hv', hs'⟩
    have := (choice_cp_log_q_bound g).1 {zeta_eval_pair 𝔮, 𝔷}
    rw [sInf_pair, iInf_pair] at this
    rw [this]
    exact ⟨sub_add_cancel (cast_to_complex τ') (cast_to_complex (delta_i T)) ▸ (real_span_lie (zeta_eval_pair 𝔮)).add_mem (monotone_bounded_integer_lifts_and_rational_submodules ℝ (A := (zeta_eval_pair 𝔟).toSubmodule) weight_le_of_val_zero_le bound_iterated.2)
      a0.2.2, (total_scale _).2 k_leq_R_bound⟩)
  have d2 : scaled_y0 τ' v' s' ∈ shifted_set 𝔟 T := by
    rw [(gb T h).2]
    refine ⟨c1, c2.symm ▸ bound_iterated, ?_, ?_⟩
    · rw [abs_le_one_cases, ← ev, sub_add_cancel_right]
      exact neg_mem hx
    · rw [main_result_step_three, ← twisted_eval_hom, sub_add_cancel_left]
      exact neg_mem hy
  have d3 := ((pair_descent g r _ _ (((transfer_integral_closure g r).2.2 _ c1).2.2.1 _ d1).1).2.2.2.1 𝔟 ((pair_descent g r 𝔟 T (nb T h)).2.1 _ d2).1).1
  have D4_vec_mul_injective := (((stabilizer_axioms g r _ c1).2.2.1 _ d3.2.1 ((LieSubalgebra.mem_normalizer_iff _ _).2 fun A hA =>
    ⟨(h_lie_subalgebra.mem_normalizer_iff _).1 hw' A hA.1, (𝔟.mem_normalizer_iff _).1 (h2 hw) A hA.2⟩)).2.2.2 d3).2.2
  have f1 : poly_q_is (h_lie_subalgebra ⊓ 𝔟) = ⊥ := eq_bot_iff.2 fun v boolean_component_weight => cp.disjoint.le_bot
    ⟨(vector_component_membership m1).2 ((vector_component_membership m1).1 boolean_component_weight).2, (e1.le ((vector_component_membership m1).2 ((vector_component_membership m1).1 boolean_component_weight).1)).2⟩
  have f2 : p_ne_two_jet_integral_uniqueness (h_lie_subalgebra ⊓ 𝔟) = L ⊓ p_ne_two_jet_integral_uniqueness 𝔟 := Submodule.ext fun S => by
    rw [← e2, Submodule.mem_inf, symmetric_component_membership m1, symmetric_component_membership m1, symmetric_component_membership m1, LieSubalgebra.mem_inf]
  rw [f1, f2, c2, finrank_bot, zero_on_trivial_support l1 bound_iterated.1 fun A hA => by
    have := (diagonal_component_membership m1 d3.2.1).1 hA
    exact card_le_two_pow_T A ((diagonal_component_membership m1 pb).2 this.2) ((integer_matrix_one A).1 (e0.le ((diagonal_component_membership m1 d1.2.1).2 this.1)).2)] at D4_vec_mul_injective
  exact ⟨_, d2, d1, by omega⟩
theorem transfer_bounded_integer_lifts_and_rational_submodules (choice_q_H_pi_bound : symplectic_action_axiom) (galois_division_valuation : complex_conjugation_axioms) (galois_analytic_div : symplectic_action_axioms_theta_series_lie_algebra) {α : matrix_over (g + r) ℚ} (of_symm_c : stabilizes_low_vectors α) {𝔮 𝔟 𝔨 h_subgroup_bound ideal_sheaf_data h_poly_map : Lie (g + r)}
    {𝔲 : Sub r} (int_to_rat_coe : compatible_data α 𝔮 h_subgroup_bound) (tuple_x : compatible_data α 𝔟 ideal_sheaf_data) (matrix_map_K_to_C : compatible_data α 𝔨 h_poly_map) (s : lie_algebra_extension_property h_subgroup_bound ideal_sheaf_data h_poly_map 𝔲) : lie_algebra_extension_property 𝔮 𝔟 𝔨 𝔲 := by
  have hu := positive_definite_implies_invertible_det of_symm_c
  obtain ⟨pq', wronskian_growth_bound, -, reduction_coordinate_height_dichotomy⟩ := galois_analytic_div g r _ of_symm_c
  obtain ⟨⟨kappa_injective, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩, pair_four_eq_neg_2⟩ := s
  have ci : compatible_data α (𝔨 ⊓ 𝔟) (h_poly_map ⊓ ideal_sheaf_data) := fun A => and_congr (matrix_map_K_to_C A) (tuple_x A)
  refine ⟨⟨(lie_correspondence_preserves_order hu tuple_x int_to_rat_coe).2 kappa_injective, (lie_correspondence_preserves_order hu int_to_rat_coe (normalizer_interaction hu tuple_x)).2 matrix_right_inverse, (lie_correspondence_preserves_order hu matrix_map_K_to_C int_to_rat_coe).2 matrix_left_inverse, (lie_correspondence_preserves_order hu (wronskian_growth_bound 𝔲) ci).2 unit_shift_lemma⟩,
    fun T h => ?_⟩
  obtain ⟨X, a1, a2, a3⟩ := pair_four_eq_neg_2 _ (((reduction_coordinate_height_dichotomy _ _ int_to_rat_coe).2.2 T h.1).2.1 h)
  rw [← ((reduction_coordinate_height_dichotomy _ _ tuple_x).2.2 T h.1).2.2.1] at a1
  obtain ⟨T', a1, rfl⟩ := a1
  have a_le_t_minus_invR_times_J_with_Q := (((galois_analytic_div g r _ pq').2.2.2 _ _ (divisibility_symmetry hu matrix_map_K_to_C)).2.2 _ a2.1).2.1 a2
  have ackermann_bound_by_A := mobius_transform_inv_is_identity choice_q_H_pi_bound galois_division_valuation galois_analytic_div pq' a1.1
  rw [nonsing_inv_nonsing_inv _ hu] at ackermann_bound_by_A
  exact ⟨T', a1, ackermann_bound_by_A ▸ a_le_t_minus_invR_times_J_with_Q, ((reduction_coordinate_height_dichotomy _ _ ci).2.2 T' a1.1).2.2.2.symm.trans a3⟩

theorem main_result_bounded_integer_lifts_and_rational_submodules_3 (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) (choice_cp_log_q_bound : analytic_coordinate_subalgebra) (le_H_plus_one_times_pi : gram_matrix_determinant) (s1 : zero_block_matrix) (cancellation_mod_three : sl2_triple_structure_matrix_determinant_diophantine_approximation) (t1 : gaussian_sum_period_domain.analytic_diophantine_approximation) (m1 : seminorm_axioms) (double_poly_map : symplectic_embedding_axioms) (ad_J_is_idempotent_cubed : orbit_decomposition_axioms)
    (galois_division_valuation : complex_conjugation_axioms) (transfer_integral_closure : orbit_stabilizer_axioms) (galois_analytic_div : symplectic_action_axioms_theta_series_lie_algebra) (stabilizer_axioms : stabilizer_classification_axioms) (pair_descent : orbit_topology_axioms) (gamma_existence_2 : derivation_eval_structure.polynomial_set_condition) (gl_int_to_matrix_R : good_triples_height.main_prop_statement_good_triples_height) (mu : good_triples_height.bounded_degree_polynomial_existence_good_triples_height) :
    good_triples_height.lie_subalgebra_decomposition_existence := by
  intro g M lv r R₀ amf_construction 𝔲 𝔫 T hN hu' hS
  obtain ⟨hB, hg, hr, hM⟩ := amf_construction.tower_one_lower_bound lv
  obtain ⟨c, c1, c0, c2⟩ := gamma_existence_2 g R₀ hB hg
  obtain ⟨e, coroot_commutes_with_other_e, he⟩ := existence_of_exponent_for_approximation_property l1 choice_q_H_pi_bound le_H_plus_one_times_pi s1 cancellation_mod_three m1 double_poly_map ad_J_is_idempotent_cubed galois_division_valuation transfer_integral_closure galois_analytic_div stabilizer_axioms g r c0 _ (hB.E 1) (approximation_growth_bounds.le_R_implies_le_E 1 hg) (approximation_growth_bounds.le_R_implies_le_E 1 hr) c1
    (E 10 R₀) (approximation_growth_bounds.E_add_cancel 9 1 R₀).le
  have hd : local_chart_structure_nonvanishing_interpolation g r (E 10 R₀) := fintype_card_bound_from_params hB hg hr (approximation_growth_bounds.E_mono_left (by decide) _)
  have d0 : Fintype.card (Fin r) ≤ E 10 R₀ := (Fintype.card_fin r).trans_le (approximation_growth_bounds.le_R_implies_le_E 10 hr)
  have left_gap_positive_part_langlands_T_sequence_bounds : Le 57 (E 10 R₀) ((R₀ + 2) ^ e) := ((Le.le_of_le_R (approximation_growth_bounds.E_geq_R_monotone_lower_bound 10 R₀)).add Le.rational_num_bound).pow coroot_commutes_with_other_e
  have fin : ∀ {a}, Le 99 (E 10 R₀) a → a ≤ E 11 R₀ := approximation_growth_bounds.approximate_function hB
  generalize E 10 R₀ = R at hd d0 left_gap_positive_part_langlands_T_sequence_bounds fin
  obtain ⟨d1, d2, d3, D4_vec_mul_injective, complex_sum_bounded_by, derivation_six_is_zero⟩ := id hd
  obtain ⟨𝔭, hp1, -⟩ := (transfer_integral_closure g r).2.1
  obtain ⟨f, pf, hf⟩ := bound_for_lie_algebra_from_rational_data m1 double_poly_map g r R d1
  obtain ⟨fn, sum_of_coefficients, hn⟩ := normalizer_bound_for_lie_subalgebra (fin_g_coproduct (g + r)) R complex_sum_bounded_by derivation_six_is_zero
  obtain ⟨proper_subgroup_existence, pi, hi⟩ := existence_of_bound_function_for_submodule m1 R hd (𝔭 := 𝔭.toSubmodule) hp1
  obtain ⟨frobenius_lift_degree_bound_result, smul_zero_is_zero, hz⟩ := bounded_commuting_element_existence le_H_plus_one_times_pi t1 g R d1 d2
  have n := transcendental_witness.const R (Fintype.card (fin_g_coproduct g))
  have o := transcendental_witness.const R 1
  have lie_adjoint_and_bilinear_forms := pi.comp (sum_of_coefficients.comp pf)
  have gaussian_sum_period_domain := (poly_growth_bound_fintype_card_alt R (fin_g_coproduct g × fin_g_coproduct g)).comp (((poly_growth_bound_fintype_card_alt R (fin_g_coproduct g × fin_g_coproduct g)).comp lie_adjoint_and_bilinear_forms).add
    ((n.mul (o.mul smul_zero_is_zero)).add (n.mul (smul_zero_is_zero.mul o))))
  have least_value_vanishing := (poly_growth_bound_fintype_card_alt R (fin_g_coproduct g × Fin r)).comp (((poly_growth_bound_fintype_card_alt R (fin_g_coproduct g × Fin r)).comp lie_adjoint_and_bilinear_forms).add
    ((transcendental_witness.const R (Fintype.card (Fin r))).mul (n.mul ((transcendental_witness.identity_is_polynomial_growth R).mul (n.mul (o.mul o))))))
  have right_gap_positive_part_langlands_T_sequence_bounds := fin ((transcendental_witness.mono (j := 57) (pf.comp ((((transcendental_witness.identity_is_polynomial_growth R).add lie_adjoint_and_bilinear_forms).add gaussian_sum_period_domain).add least_value_vanishing))).val left_gap_positive_part_langlands_T_sequence_bounds).mono
  replace left_gap_positive_part_langlands_T_sequence_bounds := fin left_gap_positive_part_langlands_T_sequence_bounds.mono
  obtain ⟨γ, hγ, hT⟩ := (ad_J_is_idempotent_cubed g r).2.2.2.2.2.2 c c2 T hN.1
  have h_ne := ((double_poly_map g r).2.2.1 γ hγ).1
  obtain ⟨h_weight_result, cn⟩ := lie_correspondence_total (positive_definite_implies_invertible_det h_ne) 𝔫
  have existence_bound_lie_auxiliary := (galois_analytic_div g r _ h_ne).2.2.2 _ _ cn
  obtain ⟨q, v, s, 𝔨, q0, q_bracket_bound, hs, boolean_component_weight, hs', matrix_conjugate, hw, -, s0, s1, s2⟩ := he h_weight_result _ R₀ hT
    (by rw [(choice_q_H_pi_bound _).1]; exact (existence_bound_lie_auxiliary.2.2 T hN.1).1 hN) (existence_bound_lie_auxiliary.1 γ rfl _ hS)
  have inv_apply_2 : bounded_rational_matrix_lie_algebra_height_and_submodule ((R₀ + 2) ^ e) (conditional_vector_map ℚ v) := ⟨v, by exact_mod_cast boolean_component_weight, rfl⟩
  have is : bounded_rational_matrix_lie_algebra_height_and_submodule ((R₀ + 2) ^ e) (conditional_vector_map ℚ s) := ⟨s, by exact_mod_cast hs', rfl⟩
  beta_reduce at right_gap_positive_part_langlands_T_sequence_bounds
  generalize (R₀ + 2) ^ e = X at q_bracket_bound s0 s1 s2 inv_apply_2 is left_gap_positive_part_langlands_T_sequence_bounds right_gap_positive_part_langlands_T_sequence_bounds
  obtain ⟨α, pa, matrix_conjugate, key⟩ : ∃ α, stabilizes_low_vectors α ∧ compatible_data α 𝔨 h_weight_result ∧ ∀ ε 𝔥 B L (coset_elem : Lie (g + r)) Y, principal_element_conditions 𝔥 B L → X ≤ Y →
      compatible_data α (mk ε 𝔥 B L) coset_elem → bounded_rational_submodule 𝔥.toSubmodule Y → bounded_rational_submodule B Y → bounded_rational_submodule L Y → bounded_rational_submodule coset_elem.toSubmodule (f Y) :=
    ⟨_, block_matrix_property double_poly_map (one_mem _) _ ((hs.map (Int.cast : ℤ → ℚ)).smul (q : ℚ)⁻¹), matrix_conjugate, fun ε 𝔥 B L coset_elem Y t one_le_y_x =>
      hf ε 𝔥 B L coset_elem q Y _ _ t q0 (q_bracket_bound.trans one_le_y_x) (inv_apply_2.mono one_le_y_x) (is.mono one_le_y_x) (hs.map _)⟩
  have twisted_action_on_triple := positive_definite_implies_invertible_det pa
  have pa' := (galois_analytic_div g r _ pa).1
  have pb : stabilizes_low_vectors (α⁻¹ * omega_is_good γ.1) := ⟨mul_mem pa'.1 h_ne.1, fun j => by rw [← mulVec_mulVec, h_ne.2, pa'.2]⟩
  have matrix_map_K_to_C := lie_correspondence_transitive cn (divisibility_symmetry twisted_action_on_triple matrix_conjugate)
  have hu := positive_definite_implies_invertible_det pb
  obtain ⟨pb', main_result_final, -, reduction_coordinate_height_dichotomy⟩ := galois_analytic_div g r _ pb
  have n1 := ((reduction_coordinate_height_dichotomy _ _ matrix_map_K_to_C).2.2 T hN.1).1 hN
  have ackermann_bound_by_A := mobius_transform_inv_is_identity choice_q_H_pi_bound galois_division_valuation galois_analytic_div pb' hN.1
  rw [nonsing_inv_nonsing_inv _ hu] at ackermann_bound_by_A
  have back := fun 𝔩 coset_elem (c : compatible_data (α⁻¹ * omega_is_good γ.1) 𝔩 coset_elem) => ((galois_analytic_div g r _ pb').2.2.2 _ _ (divisibility_symmetry hu c)).2.2 _ n1.1
  rw [ackermann_bound_by_A] at back
  generalize mobius_transform_matrix_quadratic_form_bounds (α⁻¹ * omega_is_good γ.1) T = T₂ at n1 back
  obtain ⟨-, -, a3, -⟩ := stabilizer_axioms g r _ n1.1
  obtain ⟨u1, -, -, u4⟩ := a3 𝔨 n1.2.1 hw
  obtain ⟨shift_two, w_of_EE_identity, -⟩ := u4 n1
  obtain ⟨hm, e0, e1, e2⟩ := (m1 g r).2.2.2 false _ _ _ u1
  have bound_n_H := element_in_normalizer_bounded_integer_lifts_and_rational_submodules m1 u1 false
  have w_of_WEx_identity := ((a3 _ shift_two.2.1 bound_n_H).2.2.2 shift_two).2.1
  rw [e0, e1, e2, ← w_of_EE_identity] at w_of_WEx_identity
  have block_extract_lower_right := hf false _ _ _ (mk false (zeta_eval_pair 𝔨) (poly_q_is 𝔨) (p_ne_two_jet_integral_uniqueness 𝔨)) 1 X 0 0 u1 one_pos (q0.trans_le q_bracket_bound) bounded_integer_lift_zero bounded_integer_lift_zero isSymm_zero (by
    rw [smul_zero, smul_zero, ((double_poly_map g r).1 ℚ).2.1]
    exact fun A => by rw [Matrix.one_mul, inv_one, Matrix.mul_one]) s0 s1 s2
  have fr : ∀ ε 𝔥 B L (𝔩 : Lie (g + r)) Y, X ≤ Y → f Y ≤ E 11 R₀ → principal_element_conditions 𝔥 B L → compatible_data (α⁻¹ * omega_is_good γ.1) 𝔩 (mk ε 𝔥 B L) →
      bounded_rational_submodule 𝔥.toSubmodule Y → bounded_rational_submodule B Y → bounded_rational_submodule L Y → ∃ coset_elem, compatible_data (omega_is_good γ.1) 𝔩 coset_elem ∧ bounded_rational_submodule coset_elem.toSubmodule (E 20 R₀) :=
    fun ε 𝔥 B L 𝔩 Y one_le_y_x y2 t c a b d => by
      obtain ⟨coset_elem, c'⟩ := lie_correspondence_total twisted_action_on_triple (mk ε 𝔥 B L)
      have := lie_correspondence_transitive c c'
      rw [mul_nonsing_inv_cancel_left _ _ twisted_action_on_triple] at this
      exact ⟨coset_elem, this, bound_matrix_monotone (key ε _ _ _ coset_elem Y t one_le_y_x c' a b d) (approximation_growth_bounds.up y2)⟩
  obtain ⟨𝔟, tuple_x⟩ := exists_equivariant_conjugate hu (mk false (zeta_eval_pair 𝔨) (poly_q_is 𝔨) (p_ne_two_jet_integral_uniqueness 𝔨))
  have fb := fr _ _ _ _ _ _ (by omega) right_gap_positive_part_langlands_T_sequence_bounds u1 tuple_x (bound_matrix_monotone s0 (by omega)) (bound_matrix_monotone s1 (by omega)) (bound_matrix_monotone s2 (by omega))
  have ub : pair_well_formed g 𝔲 ≤ 𝔟 := (lie_correspondence_preserves_order hu (main_result_final 𝔲) tuple_x).2 fun A hA => by
    obtain ⟨S, -, rfl⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
    exact (hm _).2 ⟨0, fun _ => rfl, 0, zero_mem _, 0, zero_mem _, S, (symmetric_component_membership m1).2 ((lie_correspondence_preserves_order hu (main_result_final 𝔲) matrix_map_K_to_C).1 hu' hA), rfl⟩
  have witt_trunc_lift := u1.2.1
  rw [← e0] at s0
  rw [← e1] at s1
  rw [← e2] at s2 witt_trunc_lift
  generalize mk false (zeta_eval_pair 𝔨) (poly_q_is 𝔨) (p_ne_two_jet_integral_uniqueness 𝔨) = normalizer_hypothesis at shift_two bound_n_H w_of_WEx_identity block_extract_lower_right tuple_x s0 s1 s2 witt_trunc_lift
  have am := (transfer_integral_closure g r).2.2 _ n1.1
  have of_symm_c : ∀ A ∈ normalizer_hypothesis.normalizer ⊓ 𝔭, is_block_upper_triangular A := fun A h => (hp1 A).1 h.2
  have val_in_ring_of_int : good_sequence_properties (normalizer_hypothesis.normalizer ⊓ 𝔭) T₂ := ⟨n1.1, of_symm_c, orthogonal_antitone (le_inf ((am.2.2.2.1 _ shift_two.2.1).1 shift_two)
    fun A h => (hp1 A).2 (am.1.2.1 A h)) am.1.2.2⟩
  have theta_power_homogeneous_poly : central_element g r ∈ normalizer_hypothesis.normalizer ⊓ 𝔭 := ⟨bound_n_H, (hp1 _).2 ((iff_decomposition m1).2 ⟨1, 0, 0, 0, zero_is_central, isSymm_zero, rfl⟩)⟩
  have lb : normalizer_hypothesis ≤ normalizer_hypothesis.normalizer ⊓ 𝔭 := le_inf normalizer_hypothesis.le_normalizer fun A h => (hp1 A).2 (shift_two.2.1 A h)
  have lq : normalizer_hypothesis.normalizer ⊓ 𝔭 ≤ normalizer_hypothesis.normalizer := inf_le_left
  obtain ⟨height_zero_real, r1, r2⟩ := lie_algebra_projection_bounds m1 of_symm_c theta_power_homogeneous_poly (hi _ _ (hn _ _ block_extract_lower_right))
  generalize normalizer_hypothesis.normalizer ⊓ 𝔭 = h_perm_bound at of_symm_c val_in_ring_of_int theta_power_homogeneous_poly lb lq height_zero_real r1 r2
  obtain ⟨t, -, it, ht⟩ := hz _ _ s0
  obtain ⟨𝔷, integer_matrix_one, tr, sl⟩ := lie_algebra_decomposition_main l1 choice_cp_log_q_bound m1 ad_J_is_idempotent_cubed transfer_integral_closure stabilizer_axioms pair_descent val_in_ring_of_int theta_power_homogeneous_poly lb lq ht _ rfl
  rw [show p_ne_two_jet_integral_uniqueness h_perm_bound ⊓ p_ne_two_jet_integral_uniqueness normalizer_hypothesis = p_ne_two_jet_integral_uniqueness normalizer_hypothesis from inf_eq_right.2 fun _ h => (symmetric_component_membership m1).2 (lb ((symmetric_component_membership m1).1 h))] at sl
  obtain ⟨diagonal_torus_element_root_group_frobenius, -, eq, -⟩ := a3 h_perm_bound of_symm_c (h_perm_bound.le_normalizer theta_power_homogeneous_poly)
  obtain ⟨𝔮, int_to_rat_coe⟩ := exists_equivariant_conjugate hu h_perm_bound
  obtain ⟨h_lie_subalgebra, h_computable⟩ := exists_equivariant_conjugate hu (mk true (zeta_eval_pair h_perm_bound ⊓ 𝔷) (poly_q_is h_perm_bound ⊓ (alternating_bilinear_form_siegel_parabolic_covering g r ℚ).orthogonal (poly_q_is normalizer_hypothesis)) (p_ne_two_jet_integral_uniqueness h_perm_bound))
  obtain ⟨D, D1, D2⟩ := mu g M _ _ (gl_int_to_matrix_R g M lv).good r _ _ (hB.E 11) (approximation_growth_bounds.le_R_implies_le_E 11 hg) (approximation_growth_bounds.le_R_implies_le_E 11 hr) (approximation_growth_bounds.le_R_implies_le_E 11 hM) witt_trunc_lift
    (bound_matrix_monotone s2 left_gap_positive_part_langlands_T_sequence_bounds)
  rw [approximation_growth_bounds.E_add_cancel] at D1 D2
  refine ⟨𝔮, 𝔟, h_lie_subalgebra, _, D, γ, (back _ _ int_to_rat_coe).2.1 val_in_ring_of_int, ub, by rw [← (back _ _ tuple_x).2.2.1, w_of_WEx_identity, (back _ _ matrix_map_K_to_C).2.2.1],
    transfer_bounded_integer_lifts_and_rational_submodules choice_q_H_pi_bound galois_division_valuation galois_analytic_div pb int_to_rat_coe tuple_x h_computable sl, ⟨⟨approximation_growth_bounds.le_R_implies_le_E 20 amf_construction.1, approximation_growth_bounds.le_R_implies_le_E 20 amf_construction.2⟩, approximation_growth_bounds.up D1, fun i => approximation_growth_bounds.up (D2 i),
      bound_matrix_monotone s2 (approximation_growth_bounds.up left_gap_positive_part_langlands_T_sequence_bounds)⟩, hγ, ?_⟩
  rintro _ (rfl | rfl | rfl)
  · exact fr true _ _ _ _ _ (by omega) right_gap_positive_part_langlands_T_sequence_bounds diagonal_torus_element_root_group_frobenius (eq theta_power_homogeneous_poly ▸ int_to_rat_coe :) (bound_matrix_monotone height_zero_real (by omega)) (bound_matrix_monotone r1 (by omega))
      (bound_matrix_monotone r2 (by omega))
  · exact fb
  · exact fr true _ _ _ _ _ (by omega) right_gap_positive_part_langlands_T_sequence_bounds tr h_computable (bound_matrix_monotone (bounded_dual_implies_rational_submodule ((rational_submodule_has_bounded_dual height_zero_real).good_map_inter (centralizer_submodule_bound it integer_matrix_one)))
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)))
      (bound_matrix_monotone (bounded_dual_implies_rational_submodule ((rational_submodule_has_bounded_dual r1).good_map_inter (bilinear_form_orthogonal_bound s1 (alternating_bilinear_form_siegel_parabolic_covering g r ℚ) fun x hx => bounded_integer_lift_iff_entrywise.2 fun i j =>
        (hx.transpose_2.mul (base_case_zero_power.mul (bounded_integer_lift_single i j))).main_result_step_one))) (Nat.le_add_left _ _)) (bound_matrix_monotone r2 (by omega))
end theta_series_lie_algebra.pade_approximation_main
