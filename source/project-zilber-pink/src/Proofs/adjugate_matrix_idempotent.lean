import Proofs.peirce_condition_projections
import Proofs.orbit_map_structural_axioms

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace almost_complex_lattice_automorphic.L
open Matrix Complex Finset
variable {n : ℕ} {L : structure_alt_jac n} {c c' : Fin n → ℂ} {g g' : Matrix (Fin n) (Fin n) ℂ}

variable (L) in
def adjoin_matrix (c : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := I • ad L ℂ c
variable (L) in
def triple_nesting_nilpotent (c : Fin n → ℂ) : Prop := adjoin_matrix L c * adjoin_matrix L c * adjoin_matrix L c = adjoin_matrix L c
variable (L) in
def p_adic_field_data (c v : Fin n → ℂ) : Prop := p_minus (adjoin_matrix L c) *ᵥ v = v

theorem real_vector_in_range {y : Fin n → ℝ} (h : y ∈ special_mu_set L) : triple_nesting_nilpotent L (unit_conjugate y) := by
  rw [triple_nesting_nilpotent, ← pow_three', adjoin_matrix, smul_pow, ad_left_cubed_is_neg_self h, I_pow_three, neg_smul_neg]
theorem square_of_exponential_eq_neg_adjugate_sq (c : Fin n → ℂ) : adjoin_matrix L c * adjoin_matrix L c = -ad L ℂ c ^ 2 := by
  rw [adjoin_matrix, smul_mul_smul_comm, I_mul_I, neg_one_smul, pow_two]
theorem pm_via_exponential (D : data_bundle_almost_complex_lattice_automorphic) (y : vec_2 D.n ℝ) : D.pm y = p_plus (adjoin_matrix D.L (unit_conjugate y)) := by
  rw [p_plus, square_of_exponential_eq_neg_adjugate_sq, ← sub_eq_add_neg]; rfl
theorem via_exponential (D : data_bundle_almost_complex_lattice_automorphic) (y : vec_2 D.n ℝ) : D.filter_add_step y = p_minus (adjoin_matrix D.L (unit_conjugate y)) := by
  rw [p_minus, square_of_exponential_eq_neg_adjugate_sq, ← neg_add', smul_neg, add_comm]; rfl
theorem bilinear_form_tau_equivalence (D : data_bundle_almost_complex_lattice_automorphic) (v : sq_matrix D.n ℂ) (y : vec_2 D.n ℝ) : D.good_matrix_predicate v y ↔ peirce_condition (adjoin_matrix D.L (unit_conjugate y)) v := by
  rw [data_bundle_almost_complex_lattice_automorphic.good_matrix_predicate, pm_via_exponential, via_exponential]; rfl
theorem adjugate_mul_smul_Leibniz (c w : Fin n → ℂ) : ad L ℂ (adjoin_matrix L c *ᵥ w) = adjoin_matrix L c * ad L ℂ w - ad L ℂ w * adjoin_matrix L c := by
  rw [adjoin_matrix, smul_mulVec, ad_smul_linear_bilinear_symplectic_bounds, ad_antisymmetry_lie_algebra_adjoint_properties, smul_sub, smul_mul_assoc, mul_smul_comm]
theorem p_adic_field_data.wt (h : triple_nesting_nilpotent L c) {v : Fin n → ℂ} (u : p_adic_field_data L c v) : adjoin_matrix L c *ᵥ v = -v := by
  conv_lhs => rw [← u, mulVec_mulVec, h_times_p_minus_identity h, neg_mulVec, u]
theorem p_adic_field_data.add {v w : Fin n → ℂ} (u : p_adic_field_data L c v) (u' : p_adic_field_data L c w) : p_adic_field_data L c (v + w) := by rw [p_adic_field_data, mulVec_add, u, u']
theorem p_adic_field_data.sub_2 {v w : Fin n → ℂ} (u : p_adic_field_data L c v) (u' : p_adic_field_data L c w) : p_adic_field_data L c (v - w) := by rw [p_adic_field_data, mulVec_sub, u, u']
theorem p_adic_field_data.rel (h : triple_nesting_nilpotent L c) (u : p_adic_field_data L c (c - c')) : adjoin_matrix L c * adjoin_matrix L c' - adjoin_matrix L c' * adjoin_matrix L c = adjoin_matrix L c - adjoin_matrix L c' := by
  have e := adjugate_mul_smul_Leibniz (L := L) c (c - c')
  rw [u.wt h, ad_negation_simultaneous_diagonalization_lie, ad_subtractive_simultaneous_diagonalization_lie] at e
  simp only [adjoin_matrix] at e ⊢
  linear_combination (norm := (simp only [p_plus, p_minus, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) I • e
theorem p_adic_field_data.joint_condition_transfer (h : triple_nesting_nilpotent L c) (h' : triple_nesting_nilpotent L c') (u : p_adic_field_data L c (c - c')) (v : Fin n → ℂ) : p_adic_field_data L c v ↔ p_adic_field_data L c' v :=
  ⟨fun k => by rw [p_adic_field_data, ← k, mulVec_mulVec, (to_module_map h (u.rel h)).2],
    fun k => by rw [p_adic_field_data, ← k, mulVec_mulVec, (to_module_map h' (swap_flag (u.rel h))).2]⟩
theorem parabolic_automorphism_structure.adjoin_matrix (a : parabolic_automorphism_structure L g) (e : g * g' = 1) (c : Fin n → ℂ) : adjoin_matrix L (g *ᵥ c) = g * adjoin_matrix L c * g' := by
  rw [almost_complex_lattice_automorphic.L.adjoin_matrix, a.ad_linear_expansion e, almost_complex_lattice_automorphic.L.adjoin_matrix, mul_smul_comm, smul_mul_assoc]
theorem parabolic_automorphism_structure.tuple_x (a : parabolic_automorphism_structure L g) (e : g * g' = 1) (h : triple_nesting_nilpotent L c) : triple_nesting_nilpotent L (g *ᵥ c) := by
  rw [triple_nesting_nilpotent, a.adjoin_matrix e]; exact conjugation_preserves_cubic (mul_eq_one_comm.1 e) h
theorem parabolic_automorphism_structure.up (a : parabolic_automorphism_structure L g) (e : g * g' = 1) {v : Fin n → ℂ} (u : p_adic_field_data L c v) : p_adic_field_data L (g *ᵥ c) (g *ᵥ v) := by
  rw [p_adic_field_data, a.adjoin_matrix e, conjugation_equivariance_simultaneous_diagonalization_lie_3 (mul_eq_one_comm.1 e), mulVec_mulVec, mul_assoc, mul_eq_one_comm.1 e, mul_one, ← mulVec_mulVec, u]
theorem nilpotent_adjugate_in_group {Z : Fin n → ℂ} (h : ad L ℂ Z ^ 3 = 0) : parabolic_automorphism_structure L (truncated_expansion (ad L ℂ Z)) := fun x => by
  have a := congrArg (fun M => ad L ℂ (M *ᵥ x)) h
  simp only [pow_three, ← mulVec_mulVec, zero_mulVec, ad_zero_simultaneous_diagonalization_lie, ad_antisymmetry_lie_algebra_adjoint_properties] at a
  rw [truncated_expansion_conjugation_formula h a]
  simp only [truncated_expansion, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, ad_additive_adjoint_structure_constants, ad_smul_linear_bilinear_symplectic_bounds, ad_antisymmetry_lie_algebra_adjoint_properties]
theorem poly_eq_zero_on_dense {y d : Fin n → ℝ} (h : adjoin_matrix L (unit_conjugate y) *ᵥ unit_conjugate d = -unit_conjugate d) : d = 0 := funext fun i => by
  rw [adjoin_matrix, smul_mulVec, ad_complex_lifts_real, ← mat_vec_mul_commutes_real_embedding] at h
  simpa [unit_conjugate] using congrArg re (congrFun h i)
theorem commuting_matrix_eigenvalue_implies_commutation {A v : Matrix (Fin n) (Fin n) ℝ} (k : peirce_condition (I • A.map ofReal) (v.map ofReal)) : v * A = A * v := by
  let σ : Matrix (Fin n) (Fin n) ℂ →+* Matrix (Fin n) (Fin n) ℂ := (starRingEnd ℂ).mapMatrix
  have s1 : ∀ M, σ ((2 : ℂ)⁻¹ • M) = (2 : ℂ)⁻¹ • σ M := fun M => by ext; simp [σ, map_ofNat]
  have s2 : σ (I • A.map ofReal) = -(I • A.map ofReal) := by ext; simp [σ]
  have cancellation_mod_three : σ (v.map ofReal) = v.map ofReal := by ext; simp [σ]
  have matrix_right_inverse := congrArg σ k.1
  have matrix_left_inverse := congrArg σ k.2
  simp only [p_plus, p_minus, map_mul, map_sub, map_add, map_one, map_zero, s1, s2, cancellation_mod_three] at matrix_right_inverse matrix_left_inverse
  refine Matrix.map_injective ofReal_injective (smul_right_injective _ I_ne_zero ?_)
  have m : ∀ X Y : Matrix (Fin n) (Fin n) ℝ, (X * Y).map ofReal = X.map ofReal * Y.map ofReal := fun X Y =>
    Matrix.map_mul (f := ofRealHom)
  simp only [m]
  rw [← mul_smul_comm, ← smul_mul_assoc]
  obtain ⟨unit_shift_lemma, pair_four_eq_neg_2⟩ := k
  generalize I • A.map ofReal = H at *
  linear_combination (norm := (simp only [p_plus, p_minus, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) matrix_left_inverse - unit_shift_lemma + matrix_right_inverse - pair_four_eq_neg_2

theorem e2_additive_exponent_law (D : data_bundle_almost_complex_lattice_automorphic) (a : D.cone_data_approximation_admissibility) (z z' : Fin a.m → ℂ) : D.e2 (a.cone_vector (z + z')) = D.e2 (a.cone_vector z) * D.e2 (a.cone_vector z') := by
  have mp : ∀ y : Fin D.n → ℤ, ad D.L ℂ (fun i => y i) = (Int.castRingHom ℂ).mapMatrix (ad D.L ℤ y) := fun y => by
    ext p q
    simp only [ad, RingHom.mapMatrix_apply, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, eq_intCast,
      Int.cast_sum, Int.cast_mul, Int.cast_id]
  have e : ∀ z, ad D.L ℂ (a.cone_vector z) = ∑ j, z j • (Int.castRingHom ℂ).mapMatrix (ad D.L ℤ (a.N j)) := fun z => by
    simp only [data_bundle_almost_complex_lattice_automorphic.cone_data_approximation_admissibility.cone_vector, ad_finset_sum, ad_smul_linear_bilinear_symplectic_bounds, mp]
  have t : ∀ z z' h_inductive_2, ad D.L ℂ (a.cone_vector z) * ad D.L ℂ (a.cone_vector z') * ad D.L ℂ (a.cone_vector h_inductive_2) = 0 := fun z z' h_inductive_2 => by
    simp only [e, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, ← map_mul, (a.mapped_G_satisfies_condition _ _ _).2, map_zero, smul_zero,
      sum_const_zero]
  have k : Commute (ad D.L ℂ (a.cone_vector z)) (ad D.L ℂ (a.cone_vector z')) := by
    rw [e, e]
    refine Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => ((Commute.map ?_ _).smul_left _).smul_right _
    exact sub_eq_zero.1 (by rw [← ad_antisymmetry_lie_algebra_adjoint_properties, (a.mapped_G_satisfies_condition i j i).1, ad_zero_simultaneous_diagonalization_lie])
  show truncated_expansion _ = truncated_expansion _ * truncated_expansion _
  rw [← truncated_expansion_additive k (t _ _ _) (t _ _ _)]
  simp only [e, Pi.add_apply, add_smul, sum_add_distrib]

theorem eventual_algebraicity_holds : N.structural_axioms := fun D => by
  have tuple_x : ∀ {y}, y ∈ D.X → triple_nesting_nilpotent D.L (unit_conjugate y) := fun h => real_vector_in_range (connectedComponentIn_subset _ _ h)
  have tr : ∀ g x y, N.is_fixed_point_condition D g x y ↔ y ∈ D.X ∧ p_adic_field_data D.L (unit_conjugate y) (unit_conjugate y - g *ᵥ unit_conjugate x) := fun g x y => by
    rw [N.is_fixed_point_condition, via_exponential]; rfl
  refine ⟨fun Z h => ⟨isUnit_det_of_right_inverse (truncated_expansion_inverse h), nilpotent_adjugate_in_group h⟩, e2_additive_exponent_law D, fun x hx => ?_⟩
  have wronskian_growth_bound : ad D.L ℝ x ^ 3 = -ad D.L ℝ x := (connectedComponentIn_subset _ _ hx).1
  refine ⟨⟨isUnit_det_of_right_inverse (left_mult_involution wronskian_growth_bound), left_mult_matrix_is_invertible wronskian_growth_bound⟩, fun ξ h => ?_,
    fun v k => commuting_matrix_eigenvalue_implies_commutation (by rwa [bilinear_form_tau_equivalence, adjoin_matrix, ad_complex_lifts_real] at k), fun g y a t => ?_⟩
  · have e := adjugate_mul_smul_Leibniz (L := D.L) (unit_conjugate x) ξ
    rw [show adjoin_matrix D.L (unit_conjugate x) *ᵥ ξ = ξ by conv_lhs => rw [← h, mulVec_mulVec, pm_via_exponential, h_times_p_plus_identity (tuple_x hx), ← pm_via_exponential, h]] at e
    have c : _ * _ * _ = _ := tuple_x hx
    exact (indicator_energy_bound (H := -adjoin_matrix D.L (unit_conjugate x)) (by linear_combination (norm := noncomm_ring) -c)
      (by linear_combination (norm := noncomm_ring) e)).2.2
  simp only [tr] at t ⊢
  have e := mul_nonsing_inv g a.1
  have a2 : parabolic_automorphism_structure D.L g := a.2
  have c' := a2.tuple_x e (tuple_x hx)
  have u := (t.2.joint_condition_transfer (tuple_x t.1) c' _).1 t.2
  refine ⟨fun y' t' => ?_, fun g' y' a' => and_congr_right fun hy' => ?_, fun v => ?_⟩
  · have := (((t.2.joint_condition_transfer (tuple_x t.1) c' _).2 ((t'.2.joint_condition_transfer (tuple_x t'.1) c' _).1 t'.2)).sub_2 t.2).wt (tuple_x t.1)
    rw [sub_sub_sub_cancel_right, show unit_conjugate y' - unit_conjugate y = unit_conjugate (y' - y) from funext fun i => (ofReal_sub _ _).symm] at this
    exact sub_eq_zero.1 (poly_eq_zero_on_dense this)
  · have e' := mul_nonsing_inv g' a'.1
    have a3 : parabolic_automorphism_structure D.L g' := a'.2
    rw [← mulVec_mulVec]
    refine ⟨fun k => ?_, fun k => ?_⟩
    · have := k.add ((k.joint_condition_transfer (tuple_x hy') (a3.tuple_x e' (tuple_x t.1)) _).2 (a3.up e' t.2))
      rwa [mulVec_sub, sub_add_sub_cancel] at this
    · have := k.sub_2 ((k.joint_condition_transfer (tuple_x hy') (a3.tuple_x e' c') _).2 (a3.up e' u))
      rwa [mulVec_sub, sub_sub_sub_cancel_right] at this
  · rw [bilinear_form_tau_equivalence, bilinear_form_tau_equivalence, ← conjugated_predicate_equivalence (mul_eq_one_comm.1 e) e, ← a2.adjoin_matrix e]
    exact ⟨peirce_condition.transpose_2 (tuple_x t.1) c' (t.2.rel (tuple_x t.1)), peirce_condition.transpose_2 c' (tuple_x t.1) (swap_flag (t.2.rel (tuple_x t.1)))⟩

end almost_complex_lattice_automorphic.L
