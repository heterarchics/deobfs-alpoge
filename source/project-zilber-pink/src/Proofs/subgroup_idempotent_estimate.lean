import Proofs.cyclotomic_height_bounds
import Proofs.bounded_complex_properties_2
import Proofs.ominimal_definability
import Proofs.galois_valuation_orthogonality
import Proofs.arc_relation_property
import Proofs.projector_transform_id

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace fast_growing_bounds_algebraic.transcendence_flatness_framework.matrix_action_eigenvalue_bounds
open almost_complex_lattice_automorphic Matrix Complex almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.H.galois_valuation_matrix_polynomial K Module

theorem error_bound_for_injective_evaluation {G M : Type} [Group G] [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M] (ρ : G → M →ₗ[ℂ] M)
    (m : ∀ a b u, ρ (a * b) u = ρ b (ρ a u)) (o : ∀ u, ρ 1 u = u) (N : Submodule ℂ M) {T : ℕ → Set G} (t : Monotone T) (t1 : 1 ∈ T 0)
    {S : Set G} (s : ∀ a ∈ S, ∀ k, ∀ b ∈ T k, a * b ∈ T (k + 1) ∧ a⁻¹ * b ∈ T (k + 1)) {u : M} (h : ∀ b ∈ T (finrank ℂ M), ρ b u ∈ N) :
    ∀ a ∈ Subgroup.closure S, ρ a u ∈ N := by
  obtain ⟨V, hV⟩ : ∃ V : ℕ → Submodule ℂ M, ∀ k u, u ∈ V k ↔ ∀ b ∈ T k, ρ b u ∈ N :=
    ⟨fun k => ⨅ b ∈ T k, N.comap (ρ b), fun k u => by simp [Submodule.mem_iInf]⟩
  obtain ⟨k, l, e⟩ : ∃ k ≤ finrank ℂ M, V k ≤ V (k + 1) := by
    by_contra! c
    have : ∀ k ≤ finrank ℂ M + 1, finrank ℂ (V k) + k ≤ finrank ℂ M := fun k => by
      induction k with
      | zero => exact fun _ => (V 0).finrank_le
      | succ k i =>
        intro l
        have := Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge
          (fun u a => (hV k u).2 fun b q => (hV (k + 1) u).1 a b (t k.le_succ q)) (c k (by omega)))
        have := i (by omega)
        omega
    have := this _ le_rfl
    omega
  have : ∀ a ∈ Subgroup.closure S, ∀ u ∈ V k, ρ a u ∈ V k ∧ ρ a⁻¹ u ∈ V k := fun a q => by
    induction q using Subgroup.closure_induction with
    | mem a q =>
      exact fun u c => ⟨(hV _ _).2 fun b r => by rw [← m]; exact (hV _ _).1 (e c) _ (s a q k b r).1,
        (hV _ _).2 fun b r => by rw [← m]; exact (hV _ _).1 (e c) _ (s a q k b r).2⟩
    | one => exact fun u c => by rw [inv_one, o]; exact ⟨c, c⟩
    | mul a b _ _ p q => exact fun u c => by rw [_root_.mul_inv_rev, m, m]; exact ⟨(q _ (p u c).1).1, (p _ (q u c).2).2⟩
    | inv a _ p => exact fun u c => by rw [inv_inv]; exact (p u c).symm
  intro a q
  rw [← o (ρ a u)]
  exact (hV _ _).1 (this a q u ((hV _ _).2 fun b r => h b (t l r))).1 1 (t k.zero_le t1)

variable {D : data_bundle_almost_complex_lattice_automorphic} {y : vec_2 D.n ℝ} {R : ℕ}
theorem sigma_w_bound {δ : gl_int D.n} (g : preserves_structure D.L D.y₀ δ) (u : sq_matrix D.n ℂ) :
    (1 - D.filter_add_step (multiplicative_action_instance δ y)) * u * D.filter_add_step (multiplicative_action_instance δ y) = 0 ↔ (1 - D.filter_add_step y) * (gl_int_to_matrix_R ℂ δ⁻¹ * u * gl_int_to_matrix_R ℂ δ) * D.filter_add_step y = 0 := by
  rw [← (IsUnit.of_mul_eq_one _ (gl_int_to_matrix_R_inv (R := ℂ) δ).1).mul_right_eq_zero (b := (1 - D.filter_add_step y) * _ * _),
    ← (IsUnit.of_mul_eq_one _ (gl_int_to_matrix_R_inv (R := ℂ) δ).2).mul_left_eq_zero (a := gl_int_to_matrix_R ℂ δ * _), via_exponential,
    show unit_conjugate (multiplicative_action_instance δ y) = gl_int_to_matrix_R ℂ δ *ᵥ unit_conjugate y from (mat_vec_mul_commutes_real_embedding _ _).trans (congrArg (· *ᵥ _) (Matrix.ext fun i j => ofReal_intCast _)),
    parabolic_automorphism_structure.adjoin_matrix (ad_int_equivariance g) (gl_int_to_matrix_R_inv _).1, conjugation_equivariance_simultaneous_diagonalization_lie_3 (gl_int_to_matrix_R_inv _).2, ← via_exponential]
  simp only [mul_sub, sub_mul, one_mul, mul_assoc]
  rw [← mul_assoc (gl_int_to_matrix_R ℂ δ) (gl_int_to_matrix_R ℂ δ⁻¹), (gl_int_to_matrix_R_inv δ).1, one_mul]
instance main_result_lp {s : Sc} {n j : ℕ} [sc_reaches_class s n j] {b : Bool} : transcendental_witness ℂ s (fun x : separating_model_data n → ℂ => slice_by_bool x b) (j + 4) :=
  have h : transcendental_witness ℂ s (fun a : separating_model_data n → ℂ => a) (j + 4) := transcendental_witness.id'.up'
  .of_entries h.c fun x y => transcendental_witness.primrec_fst_of_tuple (x := (b, x, y)) (h := h)

theorem approx_star {n k : ℕ} {a b : sq_matrix n ℤ} (p : ∀ i j, |a i j| ≤ R) (q : ∀ i j, |b i j| ≤ ((n * R + 1) ^ k : ℕ)) (i j) :
    |(a * b) i j| ≤ ((n * R + 1) ^ (k + 1) : ℕ) := by
  rw [mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun l _ =>
    (abs_mul _ _).trans_le (mul_le_mul (p i l) (q l j) (abs_nonneg _) R.cast_nonneg)).trans ?_)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, pow_succ']
  exact_mod_cast Nat.mul_le_mul_right _ (Nat.le_succ _)

variable (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) (bs : almost_complex_lattice_automorphic.divisibility_base_property) (frobenius_lift_degree_bound_result : almost_complex_lattice_automorphic.H.irreducibility_and_local_analyticity)
include lv bs frobenius_lift_degree_bound_result
theorem scalar_coefficient_map (ge : bounded_group_generation D 3 R) (m : y ∈ D.X) {u : sq_matrix D.n ℂ} (h : ∀ δ ∈ D.tag_of 3, (∀ i j, |δ.1 i j| ≤ ((D.n * R + 1) ^ (D.n * D.n) : ℕ)) →
    (1 - D.filter_add_step (multiplicative_action_instance δ y)) * u * D.filter_add_step (multiplicative_action_instance δ y) = 0) : coefficient_sum_type D u := by
  obtain ⟨r, θ, 𝒯, b⟩ := bs D 3 three_pos dvd_rfl
  have g := fun δ (c : δ ∈ D.tag_of 3) => (((lv D 3).1 _).1 c).1
  refine polynomial_vanishing_implies_condition arc_relation_property_instance eventual_algebraicity_holds (S := Set.range fun δ : D.tag_of 3 => multiplicative_action_instance δ.1 y)
    (Set.range_subset_iff.2 fun δ => (g _ δ.2).2.le ⟨y, m, rfl⟩)
    (fun P k => (frobenius_lift_degree_bound_result D 3 _ θ 𝒯 three_pos dvd_rfl b).1 y m P fun γ c => k _ ⟨⟨γ, c⟩, rfl⟩)
    (Set.forall_mem_range.2 fun δ => (sigma_w_bound (g _ δ.2) u).2 ?_)
  have := error_bound_for_injective_evaluation (fun δ : gl_int D.n => LinearMap.mulLeftRight ℂ (gl_int_to_matrix_R ℂ δ⁻¹, gl_int_to_matrix_R ℂ δ))
    (fun a b u => by simp only [LinearMap.mulLeftRight_apply, _root_.mul_inv_rev, gl_int_to_matrix_R_mul, mul_assoc])
    (fun u => by simp only [LinearMap.mulLeftRight_apply, inv_one, gl_int_to_matrix_R_one, one_mul, mul_one])
    (LinearMap.ker (LinearMap.mulLeftRight ℂ (1 - D.filter_add_step y, D.filter_add_step y)))
    (T := fun k => {δ ∈ D.tag_of 3 | ∀ i j, |δ.1 i j| ≤ ((D.n * R + 1) ^ k : ℕ)})
    (fun k l e δ q => ⟨q.1, fun i j => (q.2 i j).trans (Nat.cast_le.2 (Nat.pow_le_pow_right (Nat.succ_pos _) e))⟩)
    ⟨one_mem _, fun i j => by rw [Units.val_one, one_apply]; split_ifs <;> simp⟩
    (S := {γ ∈ D.tag_of 3 | pure_shimura_bounds_composite_structure R γ}) (fun a p k b q => ⟨⟨mul_mem p.1 q.1, approx_star (fun i j => (p.2 i j).1) q.2⟩, mul_mem (inv_mem p.1) q.1,
      approx_star (fun i j => (p.2 i j).2) q.2⟩) (u := u) (fun b q => by
        rw [finrank_matrix, Fintype.card_fin, finrank_self, mul_one] at q
        simpa only [LinearMap.mem_ker, LinearMap.mulLeftRight_apply] using (sigma_w_bound (g b q.1) u).1 (h b q.1 q.2)) δ (ge.1 δ.2)
  simpa only [LinearMap.mem_ker, LinearMap.mulLeftRight_apply] using this

theorem index_type_constructor (property_N : matrix_quadratic_form_bounds.F.structural_axioms) (subgroup_finiteness_property_base : valuation_ring_membership_criterion) : reduction_and_galois_descent := fun D R y m h ge ay => by
  have B := h.1
  have : diophantine_approx_class (sc_from_ack_two B) D 0 := ⟨h⟩
  have : algebraic_element ℝ (sc_from_ack_two B) y 0 := ⟨ay⟩
  have scalar_coefficient_map := fun u => scalar_coefficient_map lv bs frobenius_lift_degree_bound_result ge m (u := u)
  have tuple_x := count_in_set (sc_from_ack_two B) ((D.n * R + 1) ^ (D.n * D.n)) 4
  generalize (D.n * R + 1) ^ (D.n * D.n) = c at scalar_coefficient_map tuple_x
  have fin : {δ : D.tag_of 3 | ∀ i j, |δ.1.1 i j| ≤ c}.Finite :=
    ((Set.Finite.pi' fun i => Set.Finite.pi' fun j => Set.finite_Icc (-c : ℤ) c).preimage (f := fun δ : D.tag_of 3 => δ.1.1)
      (Units.val_injective.comp Subtype.val_injective).injOn).subset fun δ q i j => abs_le.1 (q i j)
  have submatrix_2 : ∀ δ : gl_int D.n, (∀ i j, |δ.1 i j| ≤ c) → algebraic_element ℝ (sc_from_ack_two B) (multiplicative_action_instance δ y) 8 := fun δ q =>
    have : ∀ i j, sc_reaches_class (sc_from_ack_two B) (δ.1 i j).natAbs 4 := fun i j => .implies_X ((q i j).trans (Nat.cast_le.2 tuple_x))
    ⟨cons_bit _ 8⟩
  have sc : ∀ {M : sq_matrix D.n ℂ}, coordinate_integrality ℝ ((sc_from_ack_two B).tower_10_pow_100 20) M → ∀ i j, vanishing_ideal_cone_geometry (A 21 R) (M i j) := fun q i j =>
    tower_exp_and_integral_bounds.denominator_monotone ((holds_free_lattice_evaluation.bounded_field_operations_property_holds.2.2 (A 20 R) _ (gl_scaling_invariance.tower_one_lower_bound B)).2 fun t => q (i, j, t)) gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence.le
  refine ⟨(A 9 (A 40 R)).factorial, gl_scaling_invariance.A_factorial_bound B (gl_scaling_invariance.up gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence.le), fin.toFinset, Nat.factorial_pos _, fun O w c0 c1 c2 abs_le_one_cases main_result_step_three i j => ?_⟩
  obtain ⟨pt, p0, p1, p2⟩ := sigma_mem_BX_iff_conditions O w c1
  have mv : ∀ (W : sq_matrix D.n ℤ) a, (Int.castRingHom ℂ).mapMatrix W *ᵥ evaluate_over_D ℂ a = evaluate_over_D ℂ (W *ᵥ a) := fun W a =>
    funext fun i => ((Int.castRingHom ℂ).map_mulVec W a i).symm
  have az : ∀ a, ad D.L ℂ (evaluate_over_D ℂ a) = (Int.castRingHom ℂ).mapMatrix (ad D.L ℤ a) := fun a =>
    (almost_complex_lattice_automorphic.H.matrix_eigenspace_communication.map_ad_map (Int.castRingHom ℂ) a).symm
  have := subgroup_finiteness_property_base (separating_model_data D.n) {f | hermitian_complex_structure ℂ ((sc_from_ack_two B).tower_10_pow_100 40) f ∧ O.valuation (f pt) < 1} (fun x => (slice_by_bool x true - 1 : sq_matrix D.n ℂ) i j) (A 40 R) (gl_scaling_invariance.tower_one_lower_bound B)
    (count_in_set (sc_from_ack_two B) _ 40) (Set.forall_mem_insert.2 ⟨filter_add_step (sc_from_ack_two B) 40, fun f q => q.1⟩) (fun x x1 u0 => ?_) O c0 pt p0 fun f q => q.2
  · beta_reduce at this
    rwa [p1, ← map_one (Int.castRingHom ℂ).mapMatrix, ← map_sub] at this
  have us : ∀ F : (separating_model_data D.n → ℂ) → sq_matrix D.n ℂ, hermitian_complex_structure ℂ ((sc_from_ack_two B).tower_10_pow_100 40) F → (∀ i j, O.valuation (F pt i j) < 1) → F x = 0 := fun F p q =>
    Matrix.ext fun i j => u0 (F · i j) ⟨fun t => p (i, j, t), q i j⟩
  refine congrFun (congrFun (sub_eq_zero.2 (one_2 property_N (w := slice_by_bool x true) (w' := slice_by_bool x false) (fun i j => (x1 _).isIntegral)
    (sub_eq_zero.1 (us (fun x => slice_by_bool x true * slice_by_bool x false - 1) (filter_add_step _ 40) fun i j => ?_)) (fun z => ?_) (fun a k => ?_)
      fun σ => scalar_coefficient_map _ fun δ k q => ?_)) i) j
  · simp only [p2, sub_self, Matrix.zero_apply, map_zero, zero_lt_one]
  · have s : ∀ i, (Pi.single i 1 : vec_2 D.n ℂ) = evaluate_over_D ℂ (Pi.single i 1) := fun i => funext fun k => by
      simp only [evaluate_over_D, Pi.single_apply]; split_ifs <;> simp
    have double_submodule_via_product : ∀ l, slice_by_bool x true * ad D.L ℂ (Pi.single l 1) = ad D.L ℂ (slice_by_bool x true *ᵥ Pi.single l 1) * slice_by_bool x true := fun l =>
      sub_eq_zero.1 (us (fun x => slice_by_bool x true * ad D.L ℂ (Pi.single l 1) - ad D.L ℂ (slice_by_bool x true *ᵥ Pi.single l 1) * slice_by_bool x true) (filter_add_step _ 40)
        fun i j => by
          simp only [p1, s, mv, az]
          rw [← map_mul, ← map_mul, ← map_sub]
          exact c2 _ i j)
    rw [pi_eq_sum_univ' z]
    simp only [ad_finset_sum, ad_smul_linear_bilinear_symplectic_bounds, mulVec_sum, mulVec_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
    simp only [double_submodule_via_product]
  · have int_weight_to_lie : ∀ a : vec_2 D.n ℤ, unit_conjugate (int_to_rat_coe (cast_vec_int_to_rat a)) = evaluate_over_D ℂ a := fun a => funext fun i => by simp [unit_conjugate, int_to_rat_coe, cast_vec_int_to_rat]
    have scalar_mul_preserves_valuation := (holds_free_lattice_evaluation.property_implies_bounded_rational_solution_existence (Fin D.n) (A 21 R)
        {l | ∃ δ ∈ D.tag_of 3, (∀ i j, |δ.1 i j| ≤ c) ∧ ∃ i, l = D.embed_right_real (multiplicative_action_instance δ y) i} (gl_scaling_invariance.tower_one_lower_bound       B) (count_in_set (sc_from_ack_two B) _ 21)
        fun l ⟨δ, _, q, i, e⟩ t => by have := submatrix_2 δ q; rw [e]; exact sc (M := D.embed_right_real (multiplicative_action_instance                δ y)) (cons_bit _ 20) i t.1).1 (cast_vec_int_to_rat a) (fun l ⟨δ, g, _, i, e⟩ => by
          rw [e]
          exact (congrFun (matrix_mul_commutes_with_complexification_simultaneous_diagonalization_lie _ (int_to_rat_coe (cast_vec_int_to_rat a))) i).trans (by
            rw [k _ ((((lv D 3).1 _).1 g).1.2.le ⟨y, m, rfl⟩)]; exact ofReal_zero)) fun                             i => Rat.den_intCast _
    have := (AddSubgroup.closure_le ((slice_by_bool x true - 1).mulVecLin.toAddMonoidHom.comp
      ((Rat.castHom ℂ).compLeft (Fin D.n)).toAddMonoidHom).ker).2 ?_ scalar_mul_preserves_valuation
    · replace this : (slice_by_bool x true - 1) *ᵥ unit_conjugate (int_to_rat_coe (cast_vec_int_to_rat a)) = 0 := this
      rwa [int_weight_to_lie, sub_mulVec, one_mulVec, sub_eq_zero] at this
    rintro z ⟨integer_matrix_one, total_scale⟩
    obtain ⟨a, rfl⟩ : ∃ a, z = cast_vec_int_to_rat a := ⟨fun i => (z i).num, funext fun i => (Rat.coe_int_num_of_den_eq_one (total_scale i).1).symm⟩
    have : ∀ i, sc_reaches_class (sc_from_ack_two B) (a i).natAbs 22 := fun i => .implies_X (by
      have := (total_scale i).2
      rw [gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence, cast_vec_int_to_rat] at this
      exact_mod_cast this)
    show (slice_by_bool x true - 1) *ᵥ unit_conjugate (int_to_rat_coe (cast_vec_int_to_rat a)) = 0
    rw [int_weight_to_lie, sub_mulVec, one_mulVec]
    refine funext fun i => u0 (fun x => (slice_by_bool x true *ᵥ evaluate_over_D ℂ a - evaluate_over_D ℂ a) i) ⟨filter_add_step _ 40, ?_⟩
    beta_reduce
    rw [p1, mv, Pi.sub_apply, ← Int.cast_sub]
    refine abs_le_one_cases a (fun v boolean_component_weight => funext fun l => ofReal_injective ((congrFun (matrix_mul_commutes_with_complexification_simultaneous_diagonalization_lie v _) l).symm.trans (congrFun (map_complement
      (scalar_coefficient_map _ fun δ g q => ?_) boolean_component_weight) l))) i
    have e : Commute (ad D.L ℂ (unit_conjugate (int_to_rat_coe (cast_vec_int_to_rat a)))) (D.embed_right_real (multiplicative_action_instance δ y)) := (sub_eq_zero.1 ((ad_antisymmetry_lie_algebra_adjoint_properties _ _).symm.trans
      ((congrArg _ (funext fun l => integer_matrix_one _ ⟨δ, g, q, l, rfl⟩)).trans ad_zero_simultaneous_diagonalization_lie))).symm
    rw [mul_assoc, (show Commute _ (D.filter_add_step (multiplicative_action_instance δ y)) from (((e.smul_right I).add_right (e.pow_right 2)).smul_right _).neg_right).eq,
      ← mul_assoc, sub_mul, one_mul, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.p_composition_eq_inter ((((lv D 3).1 _).1 g).1.2.le ⟨y, m, rfl⟩), sub_self, zero_mul]
  · have := submatrix_2 δ q
    have : algebraic_element ℂ (sc_from_ack_two B) ((D.filter_add_step (multiplicative_action_instance δ y)).map σ.symm) 21 := ⟨fun t => (holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality _ _ (sc (cons_bit _ 20) t.1 t.2.1)).2.2.2.1 σ.symm⟩
    have := congrArg σ.mapMatrix (us (fun x => (1 - (D.filter_add_step (multiplicative_action_instance δ y)).map σ.symm) * slice_by_bool x true * (D.filter_add_step (multiplicative_action_instance δ y)).map σ.symm) (filter_add_step _ 40)
      fun i j => by
        simp only [p1]
        exact main_result_step_three ⟨δ, k⟩ (fin.mem_toFinset.2 q) σ.symm i j)
    simp only [map_mul, map_sub, map_one, map_zero] at this
    rwa [show σ.mapMatrix ((D.filter_add_step (multiplicative_action_instance δ y)).map σ.symm) = D.filter_add_step (multiplicative_action_instance δ y) from σ.mapMatrix.apply_symm_apply _] at this

end fast_growing_bounds_algebraic.transcendence_flatness_framework.matrix_action_eigenvalue_bounds
