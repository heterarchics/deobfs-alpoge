import Proofs.dual_pair_diagonalization
import Proofs.galois_dense_subgroup

set_option autoImplicit false
set_option linter.ambiguousOpen false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms.structure_idempotent_commutation
open Matrix Complex almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.integer_matrix_properties Polynomial Submodule
open Lie (commutator_x)
open scoped ComplexOrder
variable {D : data_bundle_almost_complex_lattice_automorphic} {y : vec_2 D.n ℝ} {T U V A B : nat_le_mul_class D.n} {v : vec_2 D.n ℚ}

theorem dot_prod_coe_commute (u v : vec_2 D.n ℚ) : int_to_rat_coe u ⬝ᵥ transpose_relation D.L ℝ *ᵥ int_to_rat_coe v = ((u ⬝ᵥ transpose_relation D.L ℚ *ᵥ v : ℚ) : ℝ) := by
  simp [int_to_rat_coe, transpose_relation, dotProduct, mulVec]
theorem orthogonal_complement_extension {u : vec_2 D.n ℝ} (o : ∀ v ∈ V, u ⬝ᵥ transpose_relation D.L ℝ *ᵥ int_to_rat_coe v = 0) : ∀ w ∈ real_span_lie V, u ⬝ᵥ transpose_relation D.L ℝ *ᵥ w = 0 :=
  (real_span_le_iff (W := LinearMap.ker (dotProductBilin ℝ ℝ u ∘ₗ (transpose_relation D.L ℝ).mulVecLin))).2 o
theorem Q_to_B (h : D.compatible_tau_lie V y) {u : vec_2 D.n ℝ} (m : u ∈ real_span_lie V) (o : ∀ v ∈ V, u ⬝ᵥ transpose_relation D.L ℝ *ᵥ int_to_rat_coe v = 0) : u = 0 :=
  by_contra fun n => (negative_definiteness_on_X h.1 n).ne (orthogonal_complement_extension o _ (ad_L_preserves_subspace h u m))
theorem rational_orthogonal_complement_trivial (h : D.compatible_tau_lie V y) (m : v ∈ V) (o : ∀ w ∈ V, v ⬝ᵥ transpose_relation D.L ℚ *ᵥ w = 0) : v = 0 :=
  funext fun i => (Rat.cast_eq_zero (α := ℝ)).1 (congrFun (Q_to_B h (coe_mem_real_span m) fun w b => by rw [dot_prod_coe_commute, o w b, Rat.cast_zero]) i)
theorem multidim_character_sum (l : A ≤ V) (h : ∀ v ∈ V, (∀ a ∈ A, v ⬝ᵥ transpose_relation D.L ℚ *ᵥ a = 0) → v = 0) : A = V :=
  eq_of_le_of_finrank_le l ((LinearMap.finrank_le_finrank_of_injective
    (f := LinearMap.domRestrict₁₂ (Matrix.toBilin' (transpose_relation D.L ℚ)) V A) ((injective_iff_map_eq_zero _).2 fun v e =>
      Subtype.ext (h v v.2 fun a m => (Matrix.toBilin'_apply' _ _ _).symm.trans (LinearMap.congr_fun e ⟨a, m⟩)))).trans
    Subspace.dual_finrank_eq.le)
theorem lift_matrix_invariance (l : A ≤ V) (h : ∀ φ : ℝ →ₗ[ℚ] ℚ, ∀ v ∈ V, ad D.L ℚ (φ ∘ y) *ᵥ v ∈ A) :
    ∀ x ∈ D.minimal_sub_object y, ∀ v ∈ V, ad D.L ℚ x *ᵥ v ∈ A := by
  obtain ⟨N, n⟩ : ∃ N : nat_le_mul_class D.n, ∀ x, x ∈ N ↔ ∀ v ∈ V, ad D.L ℚ x *ᵥ v ∈ A :=
    ⟨⨅ v ∈ V, A.comap (ad D.L ℚ v).mulVecLin, fun x => by
      simp only [mem_iInf, mem_comap, mulVecLin_apply, ad_antisymmetric_simultaneous_diagonalization_lie x, neg_mem_iff]⟩
  refine fun x m => (n x).1 (sInf_le (s := {U | D.Sub U ∧ y ∈ real_span_lie U}) (a := N)
    ⟨fun a p b q => (n _).2 fun v c => ?_, toR_mem_span_toR.2 fun φ => (n _).2 (h φ)⟩ m)
  rw [ad_antisymmetry_lie_algebra_adjoint_properties, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  exact sub_mem ((n a).1 p _ (l ((n b).1 q v c))) ((n b).1 q _ (l ((n a).1 p v c)))
theorem span_implies (h : ad D.L ℝ y *ᵥ int_to_rat_coe v = 0) : v ∈ D.exists_commute (D.minimal_sub_object y) := mem_iff_ad_zero.2 fun x m =>
  lift_matrix_invariance (A := ⊥) (V := ⨅ φ : ℝ →ₗ[ℚ] ℚ, LinearMap.ker (ad D.L ℚ (φ ∘ y)).mulVecLin) bot_le
    (fun φ _ c => (mem_iInf _).1 c φ) x m v
    ((mem_iInf _).2 fun φ => (ad_map_linear_eq φ y v).symm.trans (by rw [h]; exact funext fun _ => map_zero φ))
theorem witt_ideal (h : D.compatible_tau_lie V y) : ∀ x ∈ D.minimal_sub_object y, ∀ v ∈ V, ad D.L ℚ x *ᵥ v ∈ V :=
  lift_matrix_invariance le_rfl fun φ v c => ad_map_linear_eq φ y v ▸ toR_mem_span_toR.1 (h.2.2 v c) φ
theorem reverse_ad_action_preserves_subspace (h : D.compatible_tau_lie V y) : ∀ x ∈ D.minimal_sub_object y, ∀ v ∈ V, ad D.L ℚ v *ᵥ x ∈ V := fun x a v c => by
  rw [ad_antisymmetric_simultaneous_diagonalization_lie]; exact neg_mem (witt_ideal h x a v c)
theorem top_divides_y0 (hy : y ∈ D.X) (l : V ≤ D.minimal_sub_object y) (h : ∀ x ∈ D.minimal_sub_object y, ∀ v ∈ V, ad D.L ℚ x *ᵥ v ∈ V) : D.compatible_tau_lie V y :=
  ⟨hy, fun x a => h x (l a), fun v c => toR_mem_span_toR.2 fun φ => by
    rw [ad_map_linear_eq]; exact h _ (toR_mem_span_toR.1 (projection_satisfies_relation hy).2.2 φ) v c⟩
theorem ad_action_in_span {x : vec_2 D.n ℚ} (a : x ∈ V) (b : v ∈ V) : ad D.L ℚ x *ᵥ v ∈ D.shift_deriv V := subset_span ⟨x, a, v, b, rfl⟩
theorem adjoint_pair_product_in_ideal (s : ∀ x ∈ V, ∀ z ∈ V, ad D.L ℚ x *ᵥ z ∈ A) : D.shift_deriv V ≤ A :=
  span_le.2 (by rintro _ ⟨x, a, z, b, rfl⟩; exact s x a z b)
theorem good_dim (hy : y ∈ D.X) : D.shift_deriv (D.minimal_sub_object y) ≤ D.minimal_sub_object y := adjoint_pair_product_in_ideal (projection_satisfies_relation hy).2.1
theorem annihilator_of_closure_localization (hy : y ∈ D.X) : D.compatible_tau_lie (D.shift_deriv (D.minimal_sub_object y)) y := top_divides_y0 hy (good_dim hy) fun _ a _ c => ad_action_in_span a (good_dim hy c)
theorem trivial_intersection_localization (hy : y ∈ D.X) (a : v ∈ D.shift_deriv (D.minimal_sub_object y)) (c : v ∈ D.exists_commute (D.minimal_sub_object y)) : v = 0 :=
  rational_orthogonal_complement_trivial (annihilator_of_closure_localization hy) a (adjoint_pair_product_in_ideal (A := LinearMap.ker (dotProductBilin ℚ ℚ v ∘ₗ (transpose_relation D.L ℚ).mulVecLin)) fun x m z _ => by
    change v ⬝ᵥ transpose_relation D.L ℚ *ᵥ ad D.L ℚ x *ᵥ z = 0
    rw [← neg_eq_zero, ← ad_skew_orthogonality, mem_iff_ad_zero.1 c x m, zero_dotProduct])
theorem annihilator_meet_infimum (t : D.compatible_tau_lie T y) (l : T ≤ D.minimal_sub_object y) (h : D.compatible_tau_lie V y) : D.compatible_tau_lie (T ⊓ D.exists_commute V) y :=
  top_divides_y0 h.1 (inf_le_left.trans l) fun x a v c => ⟨witt_ideal t x a v c.1, mem_iff_ad_zero.2 fun u b => by
    rw [twisted_discriminant, mem_iff_ad_zero.1 c.2 u b, mem_iff_ad_zero.1 c.2 _ (reverse_ad_action_preserves_subspace h x a u b), mulVec_zero, add_zero]⟩
theorem split (t : D.compatible_tau_lie T y) (l : T ≤ D.minimal_sub_object y) (h : D.compatible_tau_lie V y) (w : D.shift_deriv V ≤ A) (w' : A ≤ T) : T ⊓ D.exists_commute V ⊔ A = T :=
  multidim_character_sum (sup_le inf_le_left w') fun v m o => rational_orthogonal_complement_trivial (annihilator_meet_infimum t l h) ⟨m, mem_iff_ad_zero.2 fun u a => rational_orthogonal_complement_trivial h (reverse_ad_action_preserves_subspace h v (l m) u a) fun z b => by
    rw [ad_skew_orthogonality, o _ (mem_sup_right (w (ad_action_in_span a b))), neg_zero]⟩ fun w c => o w (mem_sup_left c)
theorem truncated_composition_in_kernel (hy : y ∈ D.X) : twist_unit y ⊔ D.shift_deriv (D.minimal_sub_object y) = D.minimal_sub_object y :=
  split (strong_implies_weak_condition (projection_satisfies_relation hy)) le_rfl (strong_implies_weak_condition (projection_satisfies_relation hy)) le_rfl (good_dim hy)
theorem exists_intermediate_set (h : D.compatible_tau_lie V y) (l : V ≤ D.shift_deriv (D.minimal_sub_object y)) : D.stewart_theorem_identity V y :=
  ⟨h, fun U' _ p => inf_eq_left.1 (multidim_character_sum inf_le_left fun v m o => trivial_intersection_localization h.1 (l m) (span_implies (Q_to_B h (h.2.2 v m) fun w b => by
    rw [ad_skew_orthogonality, orthogonal_complement_extension (V := V ⊓ U') (fun z c => by rw [dot_prod_coe_commute, o z c, Rat.cast_zero]) _
      (real_span_inf.ge ⟨h.2.2 w b, p ⟨h.2.2 w b, _, rfl⟩⟩), neg_zero])))⟩
theorem leading_coeff_det (h : D.compatible_tau_lie V y) (l : V ≤ D.shift_deriv (D.minimal_sub_object y)) (a : v ∈ V) (c : v ∈ D.exists_commute V) : v = 0 :=
  trivial_intersection_localization h.1 (l a) (mem_iff_ad_zero.2 fun x m => rational_orthogonal_complement_trivial h (witt_ideal h x m v a) fun u b => by
    rw [ad_antisymmetric_simultaneous_diagonalization_lie, neg_dotProduct, ad_skew_orthogonality, ad_antisymmetric_simultaneous_diagonalization_lie v, mem_iff_ad_zero.1 c u b]; simp)

theorem bilinear_deriv_lift {M : Type} [AddCommGroup M] [Module ℂ M] (Φ : vec_2 D.n ℂ →ₗ[ℂ] vec_2 D.n ℂ →ₗ[ℂ] M)
    (h : ∀ x ∈ A, ∀ z ∈ B, Φ (unit_conjugate (int_to_rat_coe x)) (unit_conjugate (int_to_rat_coe z)) = 0) : ∀ x ∈ cons_bit A, ∀ z ∈ cons_bit B, Φ x z = 0 := fun _ a z b =>
  span_le_iff (W := LinearMap.ker (Φ.flip z)) (fun x a => span_le_iff (W := LinearMap.ker (Φ _)) (h x a) b) a
theorem bracket_scalar_compat (x z : vec_2 D.n ℚ) : ad D.L ℂ (unit_conjugate (int_to_rat_coe x)) *ᵥ unit_conjugate (int_to_rat_coe z) = unit_conjugate (int_to_rat_coe (ad D.L ℚ x *ᵥ z)) := by
  rw [← ad_real_mulVec_coe, adjoint_action_complex_compat]; rfl
theorem c_i_nonzero {n : ℕ} : unit_conjugate (int_to_rat_coe (0 : vec_2 n ℚ)) = 0 := funext fun _ => by simp [unit_conjugate, int_to_rat_coe]
theorem mapped_G_satisfies_condition (h : B ≤ D.exists_commute A) : ∀ x ∈ cons_bit A, ∀ z ∈ cons_bit B, ad D.L ℂ x *ᵥ z = 0 :=
  bilinear_deriv_lift (toLin'.toLinearMap ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℂ) fun x a z b => (bracket_scalar_compat x z).trans (by rw [mem_iff_ad_zero.1 (h b) x a, c_i_nonzero])
theorem proportional_entries_from (W : theta_function_properties_trace_identities_and_valuation_bounds D.n ℂ) : ∃ U : nat_le_mul_class D.n, ∀ x, x ∈ U ↔ unit_conjugate (int_to_rat_coe x) ∈ W :=
  ⟨(W.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft _), fun x => by rw [cast_hom_composition]; rfl⟩
theorem monotone_sub (m : v ∈ U) : unit_conjugate (int_to_rat_coe v) ∈ cons_bit U := maps_into.2 (coe_mem_real_span m)
theorem posdef_entry_bound {x : vec_2 D.n ℂ} (h : ∀ φ : ℂ →ₗ[ℚ] ℚ, φ ∘ x = 0) : x = 0 :=
  span_le_iff (U := ⊥) (W := ⊥) (fun x a => by rw [(mem_bot ℚ).1 a, c_i_nonzero]; rfl) (lie_algebra_galois_descent.2 h)

theorem is_K {ι : Type} [Fintype ι] [DecidableEq ι] {H X : Matrix ι ι ℂ} (p : H.PosDef) (e : Xᴴ * H = H * X) {c : ℕ}
    (h : ∀ (t : ℂ) v, v ≠ 0 → X *ᵥ v = t • v → ‖t‖ ≤ c ∧ ∃ k : ℤ, t = k) : bounded_representation_data c X := by
  unfold bounded_representation_data
  generalize hq : (∏ i ∈ Finset.Icc (-c : ℤ) c, (Polynomial.X - C i : ℤ[X])) = q
  have k := aeval_pow_card_eq_zero (X := X) (p := q.map (algebraMap ℤ ℂ)) fun t v n a => by
    obtain ⟨matrix_right_inverse, k, rfl⟩ := h t v n a
    rw [← hq, Polynomial.map_prod, eval_prod]
    rw [Complex.norm_intCast] at matrix_right_inverse
    exact Finset.prod_eq_zero (i := k) (Finset.mem_Icc.2 (abs_le.1 (by exact_mod_cast matrix_right_inverse))) (by simp)
  rw [map_pow, aeval_map_algebraMap] at k
  have e' : (aeval X q)ᴴ * H = H * aeval X q := by
    clear hq k
    induction q using Polynomial.induction_on with
    | C a => rw [aeval_C, eq_intCast, conjTranspose_intCast, Int.cast_comm]
    | add p q a b => rw [map_add, conjTranspose_add, add_mul, mul_add, a, b]
    | monomial n a h =>
      rw [pow_succ, ← mul_assoc]
      generalize C a * Polynomial.X ^ n = r at h
      conv_rhs => rw [mul_comm r]
      rw [map_mul, map_mul, aeval_X, conjTranspose_mul, mul_assoc, h, ← mul_assoc, e, mul_assoc]
  generalize aeval X q = N at k e'
  have z : ∀ j u, N ^ j *ᵥ N *ᵥ u = 0 → N *ᵥ u = 0 := fun j => by
    induction j with
    | zero => simp
    | succ j ih => exact fun u h => by_contra fun n => (p.dotProduct_mulVec_pos n).ne' (by
        rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, e', ← mulVec_mulVec,
          ih _ (by rwa [pow_succ, ← mulVec_mulVec] at h)]; simp)
  exact toLin'.map_eq_zero_iff.1 (LinearMap.ext fun u => z _ u (by rw [k, zero_mulVec]))
theorem decomposition_integral_condition (hy : y ∈ D.X) {a b : vec_2 D.n ℝ} (admissible_from_relation : a ∈ real_span_lie (twist_unit y)) (graded_alg_hom_iterated : b ∈ real_span_lie (D.shift_deriv (D.minimal_sub_object y))) (e : a + b = y) :
    bounded_representation_data (D.n.factorial * (1 + D.n ^ 2)) (ad D.L ℂ ((D.n.factorial : ℂ) • I • unit_conjugate a)) := by
  have monomial_product_foundations := (projection_satisfies_relation hy).2.2
  refine is_K (H := real_to_complex_matrix_algebra_map_integer_matrix_properties (D.real_quadratic_operator y)) (posdef_preserved_by_transform (pt_maps_omega_to_X hy).2) ?_ fun t v n h => ?_
  · have := adjoint_negation_identity hy a
    rw [ad_L_action_identity, mem_span_iff_ad_zero.1 (real_span_mono.2 inf_le_right admissible_from_relation) y monomial_product_foundations, mulVec_zero, smul_zero, add_zero] at this
    have := congrArg real_to_complex_matrix_algebra_map_integer_matrix_properties this
    rw [map_mul, map_neg, map_mul, ← hermitian_conjugate_equals_conjugate_transpose, show real_to_complex_matrix_algebra_map_integer_matrix_properties (ad D.L ℝ a) = ad D.L ℂ (unit_conjugate a) from (ad_complex_lifts_real a).symm] at this
    generalize real_to_complex_matrix_algebra_map_integer_matrix_properties (D.real_quadratic_operator y) = H at this
    simp [ad_smul_linear_bilinear_symplectic_bounds, this]
  have c : ∀ x ∈ cons_bit (D.minimal_sub_object y), ad D.L ℂ x *ᵥ (I • unit_conjugate a) = 0 := fun x m =>
    mapped_G_satisfies_condition (B := twist_unit y) inf_le_right x m _ (smul_mem _ _ (maps_into.2 admissible_from_relation))
  have m : I • unit_conjugate y ∈ cons_bit (D.minimal_sub_object y) := smul_mem _ _ (maps_into.2 monomial_product_foundations)
  have h_zero_set_cover : ∀ x, ad D.L ℂ (I • unit_conjugate y) *ᵥ ad D.L ℂ (I • unit_conjugate y) *ᵥ ad D.L ℂ (I • unit_conjugate y) *ᵥ x = ad D.L ℂ (I • unit_conjugate y) *ᵥ x := fun x => by
    rw [mulVec_mulVec, mulVec_mulVec, ← pow_three', ad_smul_linear_bilinear_symplectic_bounds, _root_.smul_pow, ad_left_cubed_is_neg_self (pt_maps_omega_to_X hy), I_pow_three, neg_smul_neg]
  have e' : I • unit_conjugate b = I • unit_conjugate y - I • unit_conjugate a := by rw [← e]; ext i; simp [unit_conjugate, mul_add]
  have st : ∀ x ∈ cons_bit (D.minimal_sub_object y), ad D.L ℂ (I • unit_conjugate y) *ᵥ x ∈ cons_bit (D.minimal_sub_object y) := lie_sub_of_sub (projection_satisfies_relation hy).2.1 _ m
  have k : ∀ x ∈ cons_bit (D.minimal_sub_object y), ad D.L ℂ (I • unit_conjugate b) * ad D.L ℂ x - ad D.L ℂ x * ad D.L ℂ (I • unit_conjugate b) =
      ad D.L ℂ (ad D.L ℂ (I • unit_conjugate y) *ᵥ x) := fun x m => by
    rw [← ad_antisymmetry_lie_algebra_adjoint_properties, e', ad_subtractive_simultaneous_diagonalization_lie, sub_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie (I • unit_conjugate a), c x m, neg_zero, sub_zero]
  obtain ⟨Q, q⟩ := proportional_entries_from ((span ℂ {Z | ∃ Y ∈ ad D.L ℂ '' cons_bit (D.minimal_sub_object y), ∃ Y' ∈ ad D.L ℂ '' cons_bit (D.minimal_sub_object y),
    Y * Y' - Y' * Y = Z}).comap (ad_linear_map_simultaneous_diagonalization_lie D.L ℂ))
  have g := fun (l : ℂ) w => eigenvalue_norm_and_integrality (X := ad D.L ℂ (I • unit_conjugate b)) (span_le_iff (fun x a => (q x).1 (adjoint_pair_product_in_ideal (fun x a z b => (q _).2
    (subset_span ⟨_, ⟨_, monotone_sub a, rfl⟩, _, ⟨_, monotone_sub b, rfl⟩, by rw [← ad_antisymmetry_lie_algebra_adjoint_properties, bracket_scalar_compat]; rfl⟩)) a)) (smul_mem _ I (maps_into.2 graded_alg_hom_iterated)))
    (by
      rintro _ ⟨x, m, rfl⟩ _ _ rfl rfl
      rw [k x m, k _ (st x m), k _ (st _ (st x m)), h_zero_set_cover]) (l := l) (v := w)
  have cayley_transform_cayley_transform_exponential := ad_antisymmetry_lie_algebra_adjoint_properties (L := D.L) (I • unit_conjugate y) (I • unit_conjugate a)
  rw [c _ m, ad_zero_simultaneous_diagonalization_lie, eq_comm, sub_eq_zero] at cayley_transform_cayley_transform_exponential
  rw [e', ad_subtractive_simultaneous_diagonalization_lie, Fintype.card_fin] at g
  rw [ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec] at h
  have f_i_nonzero : (D.n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 D.n.factorial_ne_zero
  obtain ⟨l, rfl⟩ : ∃ l, t = D.n.factorial * l := ⟨_, (mul_div_cancel₀ t f_i_nonzero).symm⟩
  rw [mul_smul] at h
  replace h := smul_right_injective _ f_i_nonzero h
  generalize ad D.L ℂ (I • unit_conjugate y) = Y at g cayley_transform_cayley_transform_exponential h_zero_set_cover
  generalize ad D.L ℂ (I • unit_conjugate a) = A at g cayley_transform_cayley_transform_exponential h
  have u : ∀ w, A *ᵥ w = l • w → A *ᵥ Y *ᵥ w = l • Y *ᵥ w := fun w h => by
    rw [mulVec_mulVec, ← cayley_transform_cayley_transform_exponential, ← mulVec_mulVec, h, mulVec_smul]
  obtain ⟨s, s1, w, w_is_grade_zero, w_of_EE_identity, w_of_WEx_identity⟩ : ∃ s : ℤ, ‖(s : ℂ)‖ ≤ 1 ∧ ∃ w ≠ 0, Y *ᵥ w = (s : ℂ) • w ∧ A *ᵥ w = l • w := by
    by_cases h1 : Y *ᵥ v = 0
    · exact ⟨0, by simp, v, n, by simpa, h⟩
    by_cases h2 : Y *ᵥ Y *ᵥ v = Y *ᵥ v
    · exact ⟨1, by simp, _, h1, by rw [h2, Int.cast_one, one_smul], u _ h⟩
    exact ⟨-1, by simp, _, sub_ne_zero.2 h2, by rw [mulVec_sub, h_zero_set_cover, Int.cast_neg, Int.cast_one, neg_one_smul, neg_sub],
      by rw [mulVec_sub, u _ h, u _ (u _ h), smul_sub]⟩
  obtain ⟨g1, j, g2⟩ := g (s - l) w w_is_grade_zero (by rw [sub_mulVec, w_of_EE_identity, w_of_WEx_identity, sub_smul])
  refine ⟨?_, D.n.factorial * s - j, by push_cast; linear_combination -g2⟩
  rw [norm_mul, Complex.norm_natCast]; push_cast
  exact mul_le_mul_of_nonneg_left ((norm_le_norm_add_norm_sub _ _).trans (add_le_add s1 g1)) (Nat.cast_nonneg _)
theorem level_c_preservation (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (D : data_bundle_almost_complex_lattice_automorphic) : ∃ c : ℕ, ∀ y ∈ D.X, cons_bit (twist_unit y) ≤ span ℂ {z ∈ cons_bit (twist_unit y) | bounded_representation_data c (ad D.L ℂ z)} := by
  refine ⟨D.n.factorial * (1 + D.n ^ 2), fun y hy => ?_⟩
  obtain ⟨a, admissible_from_relation, b, graded_alg_hom_iterated, e⟩ := mem_sup.1 (real_span_sup.le (real_span_mono.2 (truncated_composition_in_kernel hy).ge (projection_satisfies_relation hy).2.2))
  have k := decomposition_integral_condition hy admissible_from_relation graded_alg_hom_iterated e
  generalize D.n.factorial * (1 + D.n ^ 2) = c at k
  obtain ⟨Q, q⟩ := proportional_entries_from (span ℂ {z ∈ cons_bit (twist_unit y) | bounded_representation_data c (ad D.L ℂ z)})
  have l : Q ≤ twist_unit y := fun x m => coe_mem_real_span_iff.1 (maps_into.1 (span_le.2 (fun _ => And.left) ((q x).1 m)))
  have d : _ ≤ cons_bit Q := hensel_lemma_style (fun _ => almost_complex_lattice_automorphic.galois_descent_framework.galois_eigenvalue_adjoint_action.galois_fixed_by_valuation_approximation a2) (W := span ℂ {z ∈ cons_bit (twist_unit y) | bounded_representation_data c (ad D.L ℂ z)}) (fun τ w m => by
    induction m using span_induction with
    | mem z m =>
      refine subset_span ⟨ring_equiv_preserves_span_integer_matrix_properties τ m.1, ?_⟩
      rw [show ad D.L ℂ (τ ∘ z) = τ.toRingHom.mapMatrix.toIntAlgHom (ad D.L ℂ z) by ext; simp [ad, Matrix.sum_apply], bounded_representation_data,
        aeval_algHom_apply, m.2, map_zero]
    | zero => rw [show τ ∘ (0 : vec_2 D.n ℂ) = 0 from funext fun _ => map_zero τ]; exact zero_mem _
    | add x z _ _ p r => rw [show τ ∘ (x + z) = τ ∘ x + τ ∘ z from funext fun _ => map_add τ _ _]; exact add_mem p r
    | smul s x _ p => rw [show τ ∘ (s • x) = τ s • τ ∘ x from funext fun _ => map_mul τ _ _]; exact smul_mem _ _ p)
    fun x m => by rw [← cast_hom_composition] at m ⊢; exact monotone_sub ((q x).2 m)
  have l' : Q ⊔ D.shift_deriv (D.minimal_sub_object y) ≤ D.minimal_sub_object y := sup_le (l.trans inf_le_left) (good_dim hy)
  have s : D.minimal_sub_object y ≤ Q ⊔ D.shift_deriv (D.minimal_sub_object y) := sInf_le ⟨fun _ a _ b => mem_sup_right (ad_action_in_span (l' a) (l' b)),
    real_span_sup.ge (mem_sup.2 ⟨a, maps_into.1 ((smul_mem_iff _ I_ne_zero).1 ((smul_mem_iff _ (Nat.cast_ne_zero.2 D.n.factorial_ne_zero)).1
      (d (subset_span ⟨smul_mem _ _ (smul_mem _ _ (maps_into.2 admissible_from_relation)), k⟩)))), b, graded_alg_hom_iterated, e⟩)⟩
  refine span_le_iff fun z m => (q z).1 ?_
  obtain ⟨u, u1, w, w_of_EE_identity, rfl⟩ := mem_sup.1 (s m.1)
  rwa [trivial_intersection_localization hy w_of_EE_identity ((Submodule.add_mem_iff_right _ (l u1)).1 m).2, add_zero]

theorem tau_squares_to_minus_one {g : ℕ} {τ : matrix_quadratic_form_bounds.triplet_structure g} (h : τ ∈ matrix_quadratic_form_bounds.symm_implies g) : matrix_quadratic_form_bounds.cast_to_complex τ * matrix_quadratic_form_bounds.cast_to_complex τ = -1 := by
  have u := (isUnit_iff_isUnit_det _).1 h.2.isUnit
  have a := mul_nonsing_inv _ u
  have b := nonsing_inv_mul _ u
  unfold matrix_quadratic_form_bounds.cast_to_complex
  generalize (τ.map im)⁻¹ = R at a b
  generalize τ.map im = Q at a b
  generalize τ.map re = P
  have c : Q * (R * P) = P := by rw [← mul_assoc, a, one_mul]
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg, fromBlocks_inj]
  simp only [mul_neg, neg_mul, mul_add, add_mul, mul_assoc, a, b, c, mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> abel
section
variable {E : Type} [Ring E] [Algebra ℂ E] {σ : vec_2 D.n ℂ →ₗ[ℂ] E}
variable (y U σ) in
def multiplicative_submultiplicative : Prop := ∀ x ∈ cons_bit U, (∀ x' ∈ cons_bit U, σ (commutator_x D.L ℂ x x') = σ x * σ x' - σ x' * σ x) ∧
  (D.filter_add_step y *ᵥ x = x ∨ D.pm y *ᵥ x = x → ∀ τ : ℂ ≃+* ℂ, σ (τ ∘ x) ^ 2 = 0)
theorem multiplicative_submultiplicative.of_entries [FiniteDimensional ℂ E] (s : multiplicative_submultiplicative y U σ) (i : ∀ x ∈ cons_bit U, σ x = 0 → x = 0) :
    ∃ (m : ℕ) (σ : vec_2 D.n ℂ →ₗ[ℂ] sq_matrix m ℂ), is_toric_image_set y U σ ∧ Set.InjOn σ (cons_bit U) :=
  ⟨_, (Algebra.leftMulMatrix (Module.finBasis ℂ E)).toLinearMap ∘ₗ σ, fun x a =>
    ⟨fun z b => by simp [(s x a).1 z b], fun p τ => (map_pow (Algebra.leftMulMatrix (Module.finBasis ℂ E)) _ _).symm.trans
      (by rw [(s x a).2 p τ, map_zero])⟩,
    fun x a z b e => sub_eq_zero.1 (i _ (sub_mem a b) ((map_sub σ x z).trans
      (sub_eq_zero.2 (Algebra.leftMulMatrix_injective (Module.finBasis ℂ E) e))))⟩
theorem span_sup_distributive : cons_bit (A ⊔ B) ≤ cons_bit A ⊔ cons_bit B := by
  obtain ⟨Q, q⟩ := proportional_entries_from (cons_bit A ⊔ cons_bit B)
  exact span_le_iff fun x a => (q x).1 (sup_le (c := Q) (fun x a => (q x).2 (mem_sup_left (monotone_sub a)))
    (fun x a => (q x).2 (mem_sup_right (monotone_sub a))) a)
theorem frame_component_formula (h : D.compatible_tau_lie A y) {x : vec_2 D.n ℂ} (a : x ∈ cons_bit A) : D.filter_add_step y *ᵥ x ∈ cons_bit A ∧ D.pm y *ᵥ x ∈ cons_bit A := by
  have k : ∀ x ∈ cons_bit A, D.embed_right_real y *ᵥ x ∈ cons_bit A := span_le_iff (W := (cons_bit A).comap (D.embed_right_real y).mulVecLin) fun x a =>
    (congrArg (· ∈ cons_bit A) (adjoint_action_complex_compat y (int_to_rat_coe x))).mp (maps_into.2 (h.2.2 x a))
  simp only [data_bundle_almost_complex_lattice_automorphic.filter_add_step, data_bundle_almost_complex_lattice_automorphic.pm, neg_mulVec, smul_mulVec, add_mulVec, sub_mulVec, pow_two, ← mulVec_mulVec]
  exact ⟨neg_mem (smul_mem _ _ (add_mem (smul_mem _ _ (k x a)) (k _ (k x a)))),
    smul_mem _ _ (sub_mem (smul_mem _ _ (k x a)) (k _ (k x a)))⟩
theorem multiplicative_submultiplicative.ext (s : multiplicative_submultiplicative y A σ) (h : D.compatible_tau_lie A y) (h' : D.compatible_tau_lie B y) (c : B ≤ D.exists_commute A) {π : vec_2 D.n ℂ →ₗ[ℂ] vec_2 D.n ℂ}
    (p : ∀ a ∈ cons_bit A, ∀ b ∈ cons_bit B, π (a + b) = a) : multiplicative_submultiplicative y (A ⊔ B) (σ ∘ₗ π) := fun x m => by
  obtain ⟨a, admissible_from_relation, b, graded_alg_hom_iterated, rfl⟩ := mem_sup.1 (span_sup_distributive m)
  refine ⟨fun z m => ?_, fun e τ => ?_⟩
  · obtain ⟨a', ma', b', mb', rfl⟩ := mem_sup.1 (span_sup_distributive m)
    simp only [LinearMap.comp_apply]
    rw [p a admissible_from_relation b graded_alg_hom_iterated, p a' ma' b' mb', ← (s a admissible_from_relation).1 a' ma', ← p _ (lie_sub_of_sub h.2.1 a admissible_from_relation a' ma') _ (lie_sub_of_sub h'.2.1 b graded_alg_hom_iterated b' mb')]
    simp only [commutator_x, ad_additive_adjoint_structure_constants, add_mulVec, mulVec_add, mapped_G_satisfies_condition c a admissible_from_relation b' mb', ad_antisymmetric_simultaneous_diagonalization_lie b a', mapped_G_satisfies_condition c a' ma' b graded_alg_hom_iterated, neg_zero, add_zero,
      zero_add]
  rw [LinearMap.comp_apply, show τ ∘ (a + b) = τ ∘ a + τ ∘ b from funext fun _ => map_add τ _ _,
    p _ (ring_equiv_preserves_span_integer_matrix_properties τ admissible_from_relation) _ (ring_equiv_preserves_span_integer_matrix_properties τ graded_alg_hom_iterated)]
  exact (s a admissible_from_relation).2 (e.imp (fun e => by rw [← p _ (frame_component_formula h admissible_from_relation).1 _ (frame_component_formula h' graded_alg_hom_iterated).1, ← mulVec_add, e, p a admissible_from_relation b graded_alg_hom_iterated])
    fun e => by rw [← p _ (frame_component_formula h admissible_from_relation).2 _ (frame_component_formula h' graded_alg_hom_iterated).2, ← mulVec_add, e, p a admissible_from_relation b graded_alg_hom_iterated]) τ
theorem double_bracket_vanishes {J X : E} {s : ℂ} (j : J * J = -1) (s0 : s ≠ 0) (h : J * X - X * J = s • X) : X ^ 2 = 0 := by
  have a : J * X = -(X * J) := smul_right_injective _ s0 (by
    change s • _ = s • _
    rw [smul_neg, ← mul_smul_comm, ← smul_mul_assoc, ← h, mul_sub, sub_mul, ← mul_assoc, mul_assoc X, j]; noncomm_ring)
  refine (smul_eq_zero_iff_right (mul_ne_zero two_ne_zero s0)).1 ?_
  have b : J * X * X = X * X * J := by rw [a, neg_mul, mul_assoc, a, mul_neg, neg_neg, mul_assoc]
  rw [mul_smul, two_smul, pow_two]
  nth_rewrite 1 [← smul_mul_assoc]
  rw [← mul_smul_comm, ← h, sub_mul, b]; noncomm_ring
end
theorem exp_action_on_X {g : ℕ} {ρ : vec_2 D.n ℚ →ₗ[ℚ] matrix_quadratic_form_bounds.matrix_over g ℚ} {τ : matrix_quadratic_form_bounds.triplet_structure g} (h : Real D U ρ y τ) :
    multiplicative_submultiplicative y U (block_embed ρ ℂ) ∧ ∀ x ∈ cons_bit U, block_embed ρ ℂ x = 0 → x = 0 := by
  obtain ⟨t, s, i, b, r, r1, r2⟩ := h
  have q : ∀ x, block_embed ρ ℂ (unit_conjugate (int_to_rat_coe x)) = (Rat.castHom ℂ).mapMatrix (ρ x) := fun x => by rw [cast_hom_composition, representation_to_matrix_rational]; rfl
  refine ⟨fun x m => ⟨fun z m' => sub_eq_zero.1 (bilinear_deriv_lift ((toLin'.toLinearMap ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℂ).compr₂ (block_embed ρ ℂ) -
    ((LinearMap.mul ℂ _).compl₁₂ (block_embed ρ ℂ) (block_embed ρ ℂ) - ((LinearMap.mul ℂ _).compl₁₂ (block_embed ρ ℂ) (block_embed ρ ℂ)).flip))
    (fun x a z c => ?_) x m z m'), fun e τ' => ?_⟩, fun x m e => posdef_entry_bound fun φ => i (lie_algebra_galois_descent.1 m φ) (zero_mem U) ?_⟩
  · change block_embed ρ ℂ (ad D.L ℂ _ *ᵥ _) - (block_embed ρ ℂ _ * block_embed ρ ℂ _ - block_embed ρ ℂ _ * block_embed ρ ℂ _) = 0
    rw [bracket_scalar_compat, q, q, q, (b x a).2 z c, map_sub, map_mul, map_mul, sub_self]
  · have minimum_exponential_sum_implies_zero_derivative : ∀ x, real_to_complex_matrix_algebra_map_integer_matrix_properties (r x) = block_embed ρ ℂ (unit_conjugate x) := fun x => (congrArg real_to_complex_matrix_algebra_map_integer_matrix_properties ((real_span_le_iff (U := ⊤) (W := LinearMap.eqLocus r (block_embed ρ ℝ))).2
      (fun x _ => (r1 x).trans (representation_to_matrix_real ρ x).symm) mem_real_span_top)).trans (representation_to_matrix_complex ρ x).symm
    have k : real_to_complex_matrix_algebra_map_integer_matrix_properties (matrix_quadratic_form_bounds.cast_to_complex τ) * block_embed ρ ℂ x - block_embed ρ ℂ x * real_to_complex_matrix_algebra_map_integer_matrix_properties (matrix_quadratic_form_bounds.cast_to_complex τ) = (2 : ℂ) • block_embed ρ ℂ (D.embed_right_real y *ᵥ x) :=
      span_le_iff (W := LinearMap.eqLocus ((LinearMap.mulLeft ℂ (real_to_complex_matrix_algebra_map_integer_matrix_properties (matrix_quadratic_form_bounds.cast_to_complex τ)) - LinearMap.mulRight ℂ (real_to_complex_matrix_algebra_map_integer_matrix_properties (matrix_quadratic_form_bounds.cast_to_complex τ))) ∘ₗ block_embed ρ ℂ)
        ((2 : ℂ) • block_embed ρ ℂ ∘ₗ (D.embed_right_real y).mulVecLin)) (fun x a => by
          have := congrArg real_to_complex_matrix_algebra_map_integer_matrix_properties (r2 _ (coe_mem_real_span a))
          rw [two_smul, map_sub, map_mul, map_mul, map_add, minimum_exponential_sum_implies_zero_derivative, minimum_exponential_sum_implies_zero_derivative, adjoint_action_complex_compat, ← two_smul ℂ] at this
          exact this) m
    have h_zero_set_cover : D.embed_right_real y * D.embed_right_real y ^ 2 = -D.embed_right_real y := (pow_succ' _ 2).symm.trans (ad_left_cubed_is_neg_self (pt_maps_omega_to_X t.1.1))
    obtain ⟨c, c0, c1⟩ : ∃ c : ℂ, c ≠ 0 ∧ D.embed_right_real y *ᵥ x = c • x := by
      refine e.elim (fun e => ⟨I, I_ne_zero, ?_⟩) fun e => ⟨-I, neg_ne_zero.2 I_ne_zero, ?_⟩ <;>
        rw [← e, mulVec_mulVec, ← smul_mulVec] <;> congr 1 <;>
        simp only [data_bundle_almost_complex_lattice_automorphic.filter_add_step, data_bundle_almost_complex_lattice_automorphic.pm, mul_neg, mul_smul_comm, mul_add, mul_sub, h_zero_set_cover, ← pow_two] <;>
        match_scalars <;> ring_nf <;> norm_num
    rw [c1, map_smul, smul_smul] at k
    rw [show block_embed ρ ℂ (τ' ∘ x) = τ'.toRingHom.mapMatrix (block_embed ρ ℂ x) by
      ext; simp [block_embed, Fintype.linearCombination_apply, Matrix.sum_apply], ← map_pow,
      double_bracket_vanishes (by rw [← map_mul, tau_squares_to_minus_one s, map_neg, map_one]) (mul_ne_zero two_ne_zero c0) k, map_zero]
  rw [map_zero, pi_eq_sum_univ' (φ ∘ x), map_sum]
  ext i j
  have := congrArg φ (congrFun (congrFun e i) j)
  simp only [block_embed, Fintype.linearCombination_apply, Matrix.sum_apply, map_sum, Matrix.smul_apply, map_apply, smul_eq_mul,
    mul_comm (x _), ← Rat.smul_def, map_smul, Matrix.zero_apply, map_zero] at this
  simpa [Matrix.sum_apply, mul_comm] using this
theorem ex (D : data_bundle_almost_complex_lattice_automorphic) (y : vec_2 D.n ℝ) (hy : y ∈ D.X) : ∃ 𝔢 U, structure_block_decomposition (D := D) y U 𝔢 := by
  obtain ⟨U, ⟨n, l, m, σ, s, i⟩, max_bound_bounded_arithmetic_instances_3_2⟩ := wellFounded_gt.has_min {U : nat_le_mul_class D.n | D.compatible_tau_lie U y ∧ U ≤ D.shift_deriv (D.minimal_sub_object y) ∧
    ∃ (m : ℕ) (σ : vec_2 D.n ℂ →ₗ[ℂ] sq_matrix m ℂ), is_toric_image_set y U σ ∧ Set.InjOn σ (cons_bit U)} ⟨⊥, top_divides_y0 hy bot_le (by simp), bot_le,
      multiplicative_submultiplicative.of_entries (E := ℂ) (σ := 0) (fun _ _ => by simp) fun _ a _ => posdef_entry_bound (lie_algebra_galois_descent.1 a)⟩
  refine ⟨_, U, ⟨exists_intermediate_set (annihilator_meet_infimum (annihilator_of_closure_localization hy) (good_dim hy) n) inf_le_left, inf_le_left.trans (good_dim hy), fun V l' n0 g ρ τ r => ?_⟩,
    exists_intermediate_set n l, split (annihilator_of_closure_localization hy) (good_dim hy) n (adjoint_pair_product_in_ideal n.2.1) l, inf_le_right, m, σ, s, i⟩
  have d : ∀ v ∈ U, v ∈ V → v = 0 := fun v a b => leading_coeff_det n l a (l' b).2
  have choice_q_H_pi_bound := sup_le l (l'.trans inf_le_left)
  obtain ⟨f, f1⟩ := LinearMap.exists_leftInverse_of_injective ((cons_bit V).mkQ ∘ₗ (cons_bit U).subtype) (LinearMap.ker_eq_bot'.2
    fun x e => Subtype.ext (posdef_entry_bound fun φ => d _ (lie_algebra_galois_descent.1 x.2 φ) (lie_algebra_galois_descent.1 ((Quotient.mk_eq_zero _).1 e) φ)))
  obtain ⟨π, p⟩ : ∃ π : vec_2 D.n ℂ →ₗ[ℂ] vec_2 D.n ℂ, ∀ a ∈ cons_bit U, ∀ b ∈ cons_bit V, π (a + b) = a :=
    ⟨(cons_bit U).subtype ∘ₗ f ∘ₗ (cons_bit V).mkQ, fun a c b e => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, map_add, mkQ_apply _ b, (Quotient.mk_eq_zero _).2 e, add_zero]
      exact congrArg Subtype.val (LinearMap.congr_fun f1 ⟨a, c⟩)⟩
  have p' : ∀ b ∈ cons_bit V, ∀ a ∈ cons_bit U, (1 - π) (b + a) = b := fun b e a c => by
    rw [add_comm, LinearMap.sub_apply, p a c b e]; exact add_sub_cancel_left a b
  have s1 := multiplicative_submultiplicative.ext (σ := σ) s n r.1.1 (l'.trans inf_le_right) p
  have s2 := (exp_action_on_X r).1.ext r.1.1 n (fun u a => mem_iff_ad_zero.2 fun v b => by rw [ad_antisymmetric_simultaneous_diagonalization_lie, mem_iff_ad_zero.1 (l' b).2 u a, neg_zero]) p'
  rw [sup_comm] at s2
  refine max_bound_bounded_arithmetic_instances_3_2 (U ⊔ V) ⟨top_divides_y0 hy (choice_q_H_pi_bound.trans (good_dim hy)) fun x a => sup_le (c := (U ⊔ V).comap (ad D.L ℚ x).mulVecLin)
    (fun v c => mem_sup_left (witt_ideal n x a v c)) fun v c => mem_sup_right (witt_ideal r.1.1 x a v c), choice_q_H_pi_bound,
    multiplicative_submultiplicative.of_entries (σ := (σ ∘ₗ π).prod (block_embed ρ ℂ ∘ₗ (1 - π))) (fun x a => ⟨fun z b => Prod.ext ((s1 x a).1 z b) ((s2 x a).1 z b),
      fun e τ => Prod.ext ((s1 x a).2 e τ) ((s2 x a).2 e τ)⟩) fun x c e => ?_⟩
    (left_lt_sup.2 fun c => n0 (eq_bot_iff.2 fun v a => d v (c a) a))
  obtain ⟨a, admissible_from_relation, b, graded_alg_hom_iterated, rfl⟩ := mem_sup.1 (span_sup_distributive c)
  have e1 : σ (π (a + b)) = σ 0 := (congrArg Prod.fst e).trans σ.map_zero.symm
  have e2 : block_embed ρ ℂ ((1 - π) (a + b)) = 0 := congrArg Prod.snd e
  rw [p a admissible_from_relation b graded_alg_hom_iterated] at e1
  rw [add_comm, p' b graded_alg_hom_iterated a admissible_from_relation] at e2
  rw [i admissible_from_relation (zero_mem _) e1, (exp_action_on_X r).2 b graded_alg_hom_iterated e2, add_zero]

end almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms.structure_idempotent_commutation
