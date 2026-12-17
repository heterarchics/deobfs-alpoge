import Proofs.norm_bound_approximation
import Proofs.bordered_det_interpolation
import Proofs.group_action_transform
import Proofs.dirichlet_approximation_bound

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.G.I
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U Filter Topology
open W (height_growth_structure p_adic_norm_formula irreducibility_and_nonzero)
open NormedSpace (exp)
open N.special_point_condition (iterate_f_bound witt_vector_twist witt_index_inl)
open scoped N.special_point_condition
open H (small_nats_distinct_mod_p_private weight_positive_phragmen_lindelof_decay membership_implies_condition)
open P (vector_x group_action_preserves_subset zero_mem_V)
open smoothness_elimination_density.K (bounded_fn_mul power_of_bounded_function_q_submodule_and_formal_series bounded_fn_smul bounded_fn_sum bounded_fn_prod bound_monotone_in_modulus)
variable {D : data_bundle_almost_complex_lattice_automorphic} {M k : ℕ}
theorem ext_galois_basis (mul_e2_eq_self : divisibility_base_property) (ir : D.irreducible_set_property D.X) (M0 : 0 < M) (block_matrix_type : 3 ∣ M) (k : ℕ) : ∃ (r : ℕ) (z : vec_2 D.n ℝ → Fin r → ℂ),
    LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧ Span D D.X (D.symplectic_change_of_basis M k) z := by
  obtain ⟨μ, a, -, hs, hi⟩ := exists_linearIndependent' ℂ fun (f : {f // D.symplectic_change_of_basis M k f}) (y : D.X) => f.1 y
  obtain ⟨r, θ, _, B⟩ := mul_e2_eq_self D M M0 block_matrix_type
  obtain ⟨_ | j, ring_int_embedding, hj⟩ := B.full
  · cases ring_int_embedding
  have : Finite μ := (isEmpty_or_nonempty μ).elim (fun _ => inferInstance) fun ⟨i₀⟩ => by
    choose Q bad_prime_condition matrix_auxiliary_linear_relation_existence using fun i => (hj k _).1 (add_one_mul j k ▸ bounded_fn_mul (power_of_bounded_function_q_submodule_and_formal_series (a i₀).2 j) (a i).2)
    refine LinearIndependent.finite (R := ℂ) (f := fun i => (⟨Q i, (MvPolynomial.mem_restrictTotalDegree _ _ _).2 (bad_prime_condition i).totalDegree_le⟩ :
      MvPolynomial.restrictTotalDegree (Fin r) ℂ k)) (linearIndependent_iff'.2 fun s g e => linearIndependent_iff'.1 hi s g ?_)
    refine (ir _ _ (a i₀).2.1.1 (bounded_fn_sum s fun i _ => bounded_fn_smul (g i) (a i).2).1.1 fun y m => ?_).elim (fun z => absurd
      (funext fun y : D.X => z y.1 y.2) (hi.ne_zero i₀)) fun z => funext fun y => (Finset.sum_apply _ _ _).trans (z y.1 y.2)
    have := congrArg (fun P => MvPolynomial.eval (θ y) P.1) e
    simp only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul, map_sum, MvPolynomial.smul_eval, ← matrix_auxiliary_linear_relation_existence _ y m, mul_left_comm (g _),
      ← Finset.mul_sum, ZeroMemClass.coe_zero, map_zero] at this
    exact mul_eq_zero.2 ((mul_eq_zero.1 this).imp_left eq_zero_of_pow_eq_zero)
  let e := (Finite.equivFin μ).symm
  refine ⟨_, fun y i => (a (e i)).1 y, hi.comp e e.injective, fun i => (a _).2, fun f m => ?_⟩
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (e.surjective.range_comp _ ▸ hs.ge (Submodule.subset_span ⟨⟨f, m⟩, rfl⟩))
  exact ⟨b, fun y q => (congrFun hb ⟨y, q⟩).symm.trans (Finset.sum_apply _ _ _)⟩

theorem conclusion_from_hypotheses_matrix_norm_approximation (mul_e2_eq_self : divisibility_base_property) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) (property_downward : descent_approximation_framework.joint_property_prop) (nu : ackermann_growth_bounds_3) (scalar_mul_preserves_valuation : bounded_rational_solution_existence_bounded_complex_field_properties) (monic_polynomial_eval : decomposition_existence_matrix_determinant_diophantine_approximation) (unit_valuation_one_implies_isometry : spectral_decomposition_property_matrix_determinant_diophantine_approximation) (up : level_raising_bound) (star_pair_index : spanning_set_property) :
    matrix_determinant_diophantine_approximation.existence_of_spanning_family_with_growth_bound := fun n => by
  obtain ⟨c₂, k, kappa_injective, block_index_injection⟩ := x_eps_minus_p_factors property_downward nu scalar_mul_preserves_valuation unit_valuation_one_implies_isometry (P.dirichlet_series_approximation_from_filtration small_nats_distinct_mod_p_private matrix_entry_bound_conjTranspose) n
  obtain ⟨c₁, monic_polynomial_eval⟩ := (monic_polynomial_eval n).choose_spec 1 n
  refine ⟨(1 + c₁ * c₂) * n ^ 2 + k, fun D X l sp dX M M0 block_matrix_type => ?_⟩
  obtain ⟨𝒯, -, monic_polynomial_eval⟩ := monic_polynomial_eval D X l sp dX l
  obtain ⟨Φ, block_index_injection⟩ := block_index_injection D l sp
  obtain ⟨M', hM⟩ : ∃ M', M' = M * ((X + 2) ^ c₁) ^ c₂ := ⟨_, rfl⟩
  have good_point_struct : 0 < M' := hM ▸ by positivity
  have M2 : M ∣ M' := ⟨_, hM⟩
  obtain ⟨r, z, gamma_in_level3_implies, integer_matrix_one, total_scale⟩ := ext_galois_basis (D := D) mul_e2_eq_self ((Set.sep_eq_self_iff_mem_true.2 fun _ _ => mem_real_span_top : D.shifted_set ⊤ D.y₀ = D.X) ▸
    (le_H_plus_one_times_pi D ⊤ _ ⟨zero_mem_V, fun _ _ _ _ => trivial, fun _ _ => mem_real_span_top⟩).2.2.2.2.2.2.2.1) good_point_struct (block_matrix_type.trans M2) k
  choose A hA using fun (γ : D.tag_of 3) i => total_scale _ (((P.chart_existence_implies_algebra_closure small_nats_distinct_mod_p_private matrix_entry_bound_conjTranspose field_property_instance D).2.2 γ k _ (membership_implies_condition γ.2)).2.1 _ (integer_matrix_one i))
  have ring_int_embedding := fun (γ : D.tag_of 3) y (m : y ∈ D.X) => pow_ne_zero k (vector_x small_nats_distinct_mod_p_private (membership_implies_condition γ.2) m).1
  replace hA : ∀ γ : D.tag_of 3, ∀ y ∈ D.X, z (multiplicative_action_instance γ.1 y) = D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ k • of (A γ) *ᵥ z y := fun γ y m => funext fun i =>
    ((div_eq_iff (ring_int_embedding γ y m)).1 (hA γ i y m)).trans (mul_comm _ _)
  have un : ∀ (γ : D.tag_of 3) (B : sq_matrix r ℂ), (∀ y ∈ D.X, z (multiplicative_action_instance γ.1 y) = D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ k • B *ᵥ z y) → of (A γ) = B :=
    fun γ B h => Matrix.ext fun i => Fintype.linearIndependent_iffₛ.1 gamma_in_level3_implies _ _ (funext fun y => by
      rw [Finset.sum_apply, Finset.sum_apply]
      exact congrFun (smul_right_injective _ (ring_int_embedding γ y.1 y.2) ((hA γ y.1 y.2).symm.trans (h y.1 y.2))) i)
  have u1 : ∀ γ : D.tag_of 3, γ.1 ∈ D.tag_of M' → of (A γ) = 1 := fun γ a => un γ 1 fun y m => by
    rw [one_mulVec]
    exact funext fun i => (integer_matrix_one i).2 γ a y m
  obtain ⟨ψ, hψ⟩ : ∃ ψ : D.tag_of 3 →* (sq_matrix r ℂ)ˣ, ∀ γ, (ψ γ).1 = of (A γ) := ⟨MonoidHom.toHomUnits ⟨⟨fun γ => of (A γ), u1 1 (one_mem _)⟩,
    fun γ δ => un _ _ fun y m => by
      rw [Subgroup.coe_mul, ← Y.witt_matrix_action_mul, hA γ _ (group_action_preserves_subset (membership_implies_condition δ.2) m), hA δ y m, B.mul_bound_bounded_arithmetic_instances_2, (vector_x small_nats_distinct_mod_p_private (membership_implies_condition δ.2) m).2.1, mul_pow,
        mulVec_smul, smul_smul, mulVec_mulVec]⟩, fun _ => rfl⟩
  have : NeZero M' := ⟨good_point_struct.ne'⟩
  have v2 := Subgroup.index_dvd_of_le (H := ((GeneralLinearGroup.map (Int.castRingHom (ZMod M'))).comp (D.tag_of 3).subtype).ker)
    (K := ψ.ker) fun γ a => Units.ext ((hψ γ).trans (u1 γ (Subgroup.subset_closure ⟨membership_implies_condition γ.2, fun i j =>
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun (congrFun ((Matrix.map_one _ Int.cast_zero Int.cast_one).trans
        (congrArg Units.val a).symm) i) j)⟩)))
  rw [Subgroup.index_ker, Subgroup.index_ker] at v2
  have := Nat.finite_of_card_ne_zero (ne_zero_of_dvd_ne_zero Nat.card_pos.ne' v2)
  have := Fintype.ofFinite ψ.range
  replace v2 := Nat.card_eq_fintype_card.ge.trans ((Nat.le_of_dvd Nat.card_pos v2).trans ((Nat.card_le_card_of_injective
    (β := Fin D.n → Fin D.n → ZMod M') (fun g => g.1.1) fun _ _ h => Subtype.ext (Units.ext h)).trans_eq
      (show _ = M' ^ D.n ^ 2 by simp [← pow_mul, sq])))
  obtain ⟨s, C₃, star_pair_index⟩ := star_pair_index r ψ.range (fun g => g.1.1) fun g => ((isUnit_iff_isUnit_det _).1 g.1.isUnit).ne_zero
  refine ⟨Fintype.card ψ.range * k, _, by positivity, ?_, fun y i => ∏ g : ψ.range, (s.equivFin.symm i).1 ⬝ᵥ g.1.1 *ᵥ z y,
    fun i => bound_monotone_in_modulus ⟨?_, fun δ a y m => ?_⟩ block_matrix_type, fun j f hf => ?_⟩
  · rw [pow_add, pow_mul, pow_add, pow_one, pow_mul]
    refine Nat.mul_le_mul (v2.trans ((Nat.pow_le_pow_right good_point_struct (Nat.pow_le_pow_left l 2)).trans (Nat.pow_le_pow_left ?_ _)))
      (k.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) k))
    rw [hM]
    gcongr <;> omega
  · simp only [dotProduct_mulVec]
    exact (bounded_fn_prod _ fun g _ => bounded_fn_sum _ fun i _ => bounded_fn_smul _ (integer_matrix_one i)).1
  · simp only [hA ⟨δ, a⟩ y m, mulVec_smul, dotProduct_smul, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, mulVec_mulVec, ← hψ]
    rw [← pow_mul, mul_comm k]
    exact congrArg _ (Equiv.prod_comp (.mulRight ⟨_, ⟨δ, a⟩, rfl⟩) fun g : ψ.range => (s.equivFin.symm i).1 ⬝ᵥ g.1.1 *ᵥ z y)
  have tuple_x : ∀ v : vec_2 r ℂ, ∃ C : ℝ, ∀ b : vec_2 r ℂ, (∀ u ∈ D.X, ‖b ⬝ᵥ z u‖ ≤ ∑ T ∈ 𝒯, |Φ T u|) → ‖b ⬝ᵥ v‖ ≤ C := fun v => by
    induction (span_flip_eq_top_iff_linearIndependent.2 gamma_in_level3_implies).ge (Submodule.mem_top (x := v)) using Submodule.span_induction with
    | mem _ a => exact a.elim fun u e => e ▸ ⟨_, fun b h => h u.1 u.2⟩
    | zero => exact ⟨0, fun b _ => by simp⟩
    | add _ _ _ _ a a' => exact a.elim fun _ a => a'.elim fun _ a' => ⟨_, fun b h =>
        dotProduct_add b _ _ ▸ norm_add_le_of_le (a b h) (a' b h)⟩
    | smul c _ _ a => exact a.elim fun C a => ⟨‖c‖ * C, fun b h => by
        rw [dotProduct_smul, norm_smul]
        exact mul_le_mul_of_nonneg_left (a b h) (norm_nonneg _)⟩
  choose C₁ tuple_x using tuple_x
  choose C₂ up using fun T => up D T M _ f M0 hf
  refine ⟨(∑ T ∈ 𝒯, |C₂ T|) * ((2 * ∑ i, |C₁ (Pi.single i 1)|) ^ Fintype.card ψ.range * (|C₃| * s.card)) ^ j, fun y m => ?_⟩
  obtain ⟨T, tm, -, t1, x, h, S⟩ := monic_polynomial_eval y m
  obtain ⟨E, A_succ2_E1, E2, lie_adjugation_intertwining⟩ := block_index_injection T M' y x h S (block_matrix_type.trans M2) (hM ▸ (Nat.pow_le_pow_left t1 _).trans (Nat.le_mul_of_pos_left _ M0))
  obtain ⟨b, hb⟩ := total_scale E A_succ2_E1
  have height_zero_real : 0 ≤ matrix_determinant_diophantine_approximation.t_pow_r_eq D y x := div_nonneg (mul_pos (weight_positive_phragmen_lindelof_decay m) (weight_positive_phragmen_lindelof_decay S.pt.2.1.1)).le (sq_nonneg _)
  have fiber_norm_scaling : ∀ k f, p_adic_norm_formula D k f y * √(matrix_determinant_diophantine_approximation.t_pow_r_eq D y x ^ k) = ‖f y‖ * √(inner_product_of_Z_up D y * matrix_determinant_diophantine_approximation.t_pow_r_eq D y x) ^ k := fun k f => by
    have := (weight_positive_phragmen_lindelof_decay m).le
    rw [p_adic_norm_formula, mul_assoc, ← Real.sqrt_mul (by positivity), ← mul_pow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.rpow_pow_comm (by positivity)]
  have matrix_right_inverse := (up T y x h S).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun T => |C₂ T|) (fun _ _ => abs_nonneg _) tm))
  have matrix_left_inverse : ‖E y‖ ≤ (∑ i, |C₁ (Pi.single i 1)|) * ‖z y‖ := by
    rw [hb y m, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun i _ => norm_mul_le_of_le (le_trans ?_ (le_abs_self _)) (norm_le_pi_norm _ i)
    exact dotProduct_single_one b i ▸ tuple_x _ b fun u a => hb u a ▸ (lie_adjugation_intertwining u a).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun T => |Φ T u|) (fun _ _ => abs_nonneg _) tm))
  have unit_shift_lemma := (star_pair_index (z y)).trans (mul_le_mul (le_abs_self _) (s.sum_le_card_nsmul _
    ‖fun i => ∏ g : ψ.range, (s.equivFin.symm i).1 ⬝ᵥ g.1.1 *ᵥ z y‖ fun b a => (norm_le_pi_norm _ (s.equivFin ⟨b, a⟩)).trans_eq' (by
      simp only [Equiv.symm_apply_apply])) (by positivity) (abs_nonneg _))
  rw [fiber_norm_scaling] at matrix_right_inverse E2
  replace E2 := one_le_pow₀ (n := Fintype.card ψ.range * j) (E2.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right matrix_left_inverse (by positivity)) zero_le_two))
  rw [mul_assoc, ← mul_pow, mul_assoc, mul_assoc, ← nsmul_eq_mul]
  refine le_trans ?_ (mul_le_mul matrix_right_inverse (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left unit_shift_lemma (by positivity)) j) (by positivity)
    (by positivity))
  exact (le_mul_of_one_le_right (norm_nonneg _) E2).trans_eq (by ring)

end almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.G.I
