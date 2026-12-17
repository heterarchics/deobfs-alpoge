import Proofs.peirce_condition_projections
import Proofs.orbit_map_structural_axioms

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace almost_complex_lattice_automorphic.L
open Matrix Complex Finset
variable {n : ℕ} {L : structure_alt_jac n} {c c' : Fin n → ℂ} {g g' : Matrix (Fin n) (Fin n) ℂ}

variable (L) in
def poly_norm (c : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := I • ad L ℂ c
variable (L) in
def computable_monotone_unbounded_modular_forms_cones_isogenies (c : Fin n → ℂ) : Prop := poly_norm L c * poly_norm L c * poly_norm L c = poly_norm L c
variable (L) in
def le_pow_two (c v : Fin n → ℂ) : Prop := p_minus (poly_norm L c) *ᵥ v = v

theorem real_vector_in_range {y : Fin n → ℝ} (h : y ∈ matrix_factorization_consequence L) : computable_monotone_unbounded_modular_forms_cones_isogenies L (aeval_comp_C_eq_algebraMap y) := by
  rw [computable_monotone_unbounded_modular_forms_cones_isogenies, ← pow_three', poly_norm, smul_pow, ad_left_cubed_is_neg_self h, I_pow_three, neg_smul_neg]
theorem square_of_exponential_eq_neg_adjugate_sq (c : Fin n → ℂ) : poly_norm L c * poly_norm L c = -ad L ℂ c ^ 2 := by
  rw [poly_norm, smul_mul_smul_comm, I_mul_I, neg_one_smul, pow_two]
theorem pm_via_exponential (D : flatness_data) (y : vec_2 D.n ℝ) : D.pm y = p_plus (poly_norm D.L (aeval_comp_C_eq_algebraMap y)) := by
  rw [p_plus, square_of_exponential_eq_neg_adjugate_sq, ← sub_eq_add_neg]; rfl
theorem via_exponential (D : flatness_data) (y : vec_2 D.n ℝ) : D.prime_subgroup y = p_minus (poly_norm D.L (aeval_comp_C_eq_algebraMap y)) := by
  rw [p_minus, square_of_exponential_eq_neg_adjugate_sq, ← neg_add', smul_neg, add_comm]; rfl
theorem step_decomposition_iff (D : flatness_data) (v : sq_matrix D.n ℂ) (y : vec_2 D.n ℝ) : D.good_matrix_predicate v y ↔ peirce_condition (poly_norm D.L (aeval_comp_C_eq_algebraMap y)) v := by
  rw [flatness_data.good_matrix_predicate, pm_via_exponential, via_exponential]; rfl
theorem adjugate_mul_smul_Leibniz (c w : Fin n → ℂ) : ad L ℂ (poly_norm L c *ᵥ w) = poly_norm L c * ad L ℂ w - ad L ℂ w * poly_norm L c := by
  rw [poly_norm, smul_mulVec, ad_smul_rational_to_real_matrix_lie_algebra, ad_jacobi_identity_simultaneous_diagonalization_lie, smul_sub, smul_mul_assoc, mul_smul_comm]
theorem le_pow_two.wt (h : computable_monotone_unbounded_modular_forms_cones_isogenies L c) {v : Fin n → ℂ} (u : le_pow_two L c v) : poly_norm L c *ᵥ v = -v := by
  conv_lhs => rw [← u, mulVec_mulVec, h_times_p_minus_identity h, neg_mulVec, u]
theorem le_pow_two.add {v w : Fin n → ℂ} (u : le_pow_two L c v) (u' : le_pow_two L c w) : le_pow_two L c (v + w) := by rw [le_pow_two, mulVec_add, u, u']
theorem le_pow_two.sub_2 {v w : Fin n → ℂ} (u : le_pow_two L c v) (u' : le_pow_two L c w) : le_pow_two L c (v - w) := by rw [le_pow_two, mulVec_sub, u, u']
theorem le_pow_two.rel (h : computable_monotone_unbounded_modular_forms_cones_isogenies L c) (u : le_pow_two L c (c - c')) : poly_norm L c * poly_norm L c' - poly_norm L c' * poly_norm L c = poly_norm L c - poly_norm L c' := by
  have e := adjugate_mul_smul_Leibniz (L := L) c (c - c')
  rw [u.wt h, ad_negation_simultaneous_diagonalization_lie, ad_subtractive_simultaneous_diagonalization_lie] at e
  simp only [poly_norm] at e ⊢
  linear_combination (norm := (simp only [p_plus, p_minus, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) I • e
theorem le_pow_two.equiv_centers (h : computable_monotone_unbounded_modular_forms_cones_isogenies L c) (h' : computable_monotone_unbounded_modular_forms_cones_isogenies L c') (u : le_pow_two L c (c - c')) (v : Fin n → ℂ) : le_pow_two L c v ↔ le_pow_two L c' v :=
  ⟨fun k => by rw [le_pow_two, ← k, mulVec_mulVec, (to_module_map h (u.rel h)).2],
    fun k => by rw [le_pow_two, ← k, mulVec_mulVec, (to_module_map h' (swap_flag (u.rel h))).2]⟩
theorem equivariant_matrix.poly_norm (a : equivariant_matrix L g) (e : g * g' = 1) (c : Fin n → ℂ) : poly_norm L (g *ᵥ c) = g * poly_norm L c * g' := by
  rw [almost_complex_lattice_automorphic.L.poly_norm, a.equivariant_matrix_inverse_ad e, almost_complex_lattice_automorphic.L.poly_norm, mul_smul_comm, smul_mul_assoc]
theorem equivariant_matrix.tuple_x (a : equivariant_matrix L g) (e : g * g' = 1) (h : computable_monotone_unbounded_modular_forms_cones_isogenies L c) : computable_monotone_unbounded_modular_forms_cones_isogenies L (g *ᵥ c) := by
  rw [computable_monotone_unbounded_modular_forms_cones_isogenies, a.poly_norm e]; exact conjugation_preserves_cubic (mul_eq_one_comm.1 e) h
theorem equivariant_matrix.up (a : equivariant_matrix L g) (e : g * g' = 1) {v : Fin n → ℂ} (u : le_pow_two L c v) : le_pow_two L (g *ᵥ c) (g *ᵥ v) := by
  rw [le_pow_two, a.poly_norm e, conjugation_equivariance_simultaneous_diagonalization_lie_3 (mul_eq_one_comm.1 e), mulVec_mulVec, mul_assoc, mul_eq_one_comm.1 e, mul_one, ← mulVec_mulVec, u]
theorem nilpotent_adjugate_in_group {Z : Fin n → ℂ} (h : ad L ℂ Z ^ 3 = 0) : equivariant_matrix L (truncated_expansion (ad L ℂ Z)) := fun x => by
  have a := congrArg (fun M => ad L ℂ (M *ᵥ x)) h
  simp only [pow_three, ← mulVec_mulVec, zero_mulVec, ad_zero_simultaneous_diagonalization_lie, ad_jacobi_identity_simultaneous_diagonalization_lie] at a
  rw [truncated_expansion_conjugation_formula h a]
  simp only [truncated_expansion, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, ad_add_rational_to_real_matrix_lie_algebra, ad_smul_rational_to_real_matrix_lie_algebra, ad_jacobi_identity_simultaneous_diagonalization_lie]
theorem poly_eq_zero_on_dense {y d : Fin n → ℝ} (h : poly_norm L (aeval_comp_C_eq_algebraMap y) *ᵥ aeval_comp_C_eq_algebraMap d = -aeval_comp_C_eq_algebraMap d) : d = 0 := funext fun i => by
  rw [poly_norm, smul_mulVec, ad_complex_lifts_real, ← mat_vec_mul_commutes_real_embedding] at h
  simpa [aeval_comp_C_eq_algebraMap] using congrArg re (congrFun h i)
theorem commuting_matrix_eigenvalue_implies_commutation {A v : Matrix (Fin n) (Fin n) ℝ} (k : peirce_condition (I • A.map ofReal) (v.map ofReal)) : v * A = A * v := by
  let σ : Matrix (Fin n) (Fin n) ℂ →+* Matrix (Fin n) (Fin n) ℂ := (starRingEnd ℂ).mapMatrix
  have s1 : ∀ M, σ ((2 : ℂ)⁻¹ • M) = (2 : ℂ)⁻¹ • σ M := fun M => by ext; simp [σ, map_ofNat]
  have s2 : σ (I • A.map ofReal) = -(I • A.map ofReal) := by ext; simp [σ]
  have main_theorem_chain_2_main_implication_chains : σ (v.map ofReal) = v.map ofReal := by ext; simp [σ]
  have nat_index_eq := congrArg σ k.1
  have pair_two_eq_add := congrArg σ k.2
  simp only [p_plus, p_minus, map_mul, map_sub, map_add, map_one, map_zero, s1, s2, main_theorem_chain_2_main_implication_chains] at nat_index_eq pair_two_eq_add
  refine Matrix.map_injective ofReal_injective (smul_right_injective _ I_ne_zero ?_)
  have m : ∀ X Y : Matrix (Fin n) (Fin n) ℝ, (X * Y).map ofReal = X.map ofReal * Y.map ofReal := fun X Y =>
    Matrix.map_mul (f := ofRealHom)
  simp only [m]
  rw [← mul_smul_comm, ← smul_mul_assoc]
  obtain ⟨pair_three_eq_mul, pair_four_eq_neg⟩ := k
  generalize I • A.map ofReal = H at *
  linear_combination (norm := (simp only [p_plus, p_minus, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) pair_two_eq_add - pair_three_eq_mul + nat_index_eq - pair_four_eq_neg

theorem e2_additive_exponent_law (D : flatness_data) (a : D.cone_data_approximation_admissibility) (z z' : Fin a.m → ℂ) : D.e2 (a.cone_vector (z + z')) = D.e2 (a.cone_vector z) * D.e2 (a.cone_vector z') := by
  have mp : ∀ y : Fin D.n → ℤ, ad D.L ℂ (fun i => y i) = (Int.castRingHom ℂ).mapMatrix (ad D.L ℤ y) := fun y => by
    ext p q
    simp only [ad, RingHom.mapMatrix_apply, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, eq_intCast,
      Int.cast_sum, Int.cast_mul, Int.cast_id]
  have e : ∀ z, ad D.L ℂ (a.cone_vector z) = ∑ j, z j • (Int.castRingHom ℂ).mapMatrix (ad D.L ℤ (a.N j)) := fun z => by
    simp only [flatness_data.cone_data_approximation_admissibility.cone_vector, ad_finset_sum, ad_smul_rational_to_real_matrix_lie_algebra, mp]
  have t : ∀ z z' h_inductive_3, ad D.L ℂ (a.cone_vector z) * ad D.L ℂ (a.cone_vector z') * ad D.L ℂ (a.cone_vector h_inductive_3) = 0 := fun z z' h_inductive_3 => by
    simp only [e, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, ← map_mul, (a.double_commutator_map _ _ _).2, map_zero, smul_zero,
      sum_const_zero]
  have k : Commute (ad D.L ℂ (a.cone_vector z)) (ad D.L ℂ (a.cone_vector z')) := by
    rw [e, e]
    refine Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => ((Commute.map ?_ _).smul_left _).smul_right _
    exact sub_eq_zero.1 (by rw [← ad_jacobi_identity_simultaneous_diagonalization_lie, (a.double_commutator_map i j i).1, ad_zero_simultaneous_diagonalization_lie])
  show truncated_expansion _ = truncated_expansion _ * truncated_expansion _
  rw [← truncated_expansion_additive k (t _ _ _) (t _ _ _)]
  simp only [e, Pi.add_apply, add_smul, sum_add_distrib]

theorem eventual_algebraicity_property_holds : N.structural_axioms := fun D => by
  have tuple_x : ∀ {y}, y ∈ D.X → computable_monotone_unbounded_modular_forms_cones_isogenies D.L (aeval_comp_C_eq_algebraMap y) := fun h => real_vector_in_range (connectedComponentIn_subset _ _ h)
  have tr : ∀ g x y, N.is_fixed_point_condition D g x y ↔ y ∈ D.X ∧ le_pow_two D.L (aeval_comp_C_eq_algebraMap y) (aeval_comp_C_eq_algebraMap y - g *ᵥ aeval_comp_C_eq_algebraMap x) := fun g x y => by
    rw [N.is_fixed_point_condition, via_exponential]; rfl
  refine ⟨fun Z h => ⟨isUnit_det_of_right_inverse (truncated_expansion_inverse h), nilpotent_adjugate_in_group h⟩, e2_additive_exponent_law D, fun x hx => ?_⟩
  have curry_pair : ad D.L ℝ x ^ 3 = -ad D.L ℝ x := (connectedComponentIn_subset _ _ hx).1
  refine ⟨⟨isUnit_det_of_right_inverse (left_mult_involution curry_pair), left_mult_matrix_is_invertible curry_pair⟩, fun ξ h => ?_,
    fun v k => commuting_matrix_eigenvalue_implies_commutation (by rwa [step_decomposition_iff, poly_norm, ad_complex_lifts_real] at k), fun g y a t => ?_⟩
  · have e := adjugate_mul_smul_Leibniz (L := D.L) (aeval_comp_C_eq_algebraMap x) ξ
    rw [show poly_norm D.L (aeval_comp_C_eq_algebraMap x) *ᵥ ξ = ξ by conv_lhs => rw [← h, mulVec_mulVec, pm_via_exponential, h_times_p_plus_identity (tuple_x hx), ← pm_via_exponential, h]] at e
    have c : _ * _ * _ = _ := tuple_x hx
    exact (quadratic_integral_bound (H := -poly_norm D.L (aeval_comp_C_eq_algebraMap x)) (by linear_combination (norm := noncomm_ring) -c)
      (by linear_combination (norm := noncomm_ring) e)).2.2
  simp only [tr] at t ⊢
  have e := mul_nonsing_inv g a.1
  have a2 : equivariant_matrix D.L g := a.2
  have c' := a2.tuple_x e (tuple_x hx)
  have u := (t.2.equiv_centers (tuple_x t.1) c' _).1 t.2
  refine ⟨fun y' t' => ?_, fun g' y' a' => and_congr_right fun hy' => ?_, fun v => ?_⟩
  · have := (((t.2.equiv_centers (tuple_x t.1) c' _).2 ((t'.2.equiv_centers (tuple_x t'.1) c' _).1 t'.2)).sub_2 t.2).wt (tuple_x t.1)
    rw [sub_sub_sub_cancel_right, show aeval_comp_C_eq_algebraMap y' - aeval_comp_C_eq_algebraMap y = aeval_comp_C_eq_algebraMap (y' - y) from funext fun i => (ofReal_sub _ _).symm] at this
    exact sub_eq_zero.1 (poly_eq_zero_on_dense this)
  · have e' := mul_nonsing_inv g' a'.1
    have a3 : equivariant_matrix D.L g' := a'.2
    rw [← mulVec_mulVec]
    refine ⟨fun k => ?_, fun k => ?_⟩
    · have := k.add ((k.equiv_centers (tuple_x hy') (a3.tuple_x e' (tuple_x t.1)) _).2 (a3.up e' t.2))
      rwa [mulVec_sub, sub_add_sub_cancel] at this
    · have := k.sub_2 ((k.equiv_centers (tuple_x hy') (a3.tuple_x e' c') _).2 (a3.up e' u))
      rwa [mulVec_sub, sub_sub_sub_cancel_right] at this
  · rw [step_decomposition_iff, step_decomposition_iff, ← conjugated_predicate_equivalence (mul_eq_one_comm.1 e) e, ← a2.poly_norm e]
    exact ⟨peirce_condition.sqrt_eight_lambda_eta (tuple_x t.1) c' (t.2.rel (tuple_x t.1)), peirce_condition.sqrt_eight_lambda_eta c' (tuple_x t.1) (swap_flag (t.2.rel (tuple_x t.1)))⟩

end almost_complex_lattice_automorphic.L
