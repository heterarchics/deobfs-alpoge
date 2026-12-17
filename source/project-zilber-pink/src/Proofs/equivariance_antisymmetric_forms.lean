import Proofs.pauli_lie_algebra_maps

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_structure_congruence.def_family_of_subgroups
open Matrix automorphic_forms_lie_algebra.B
open matrix_quadratic_form_bounds (matrix_over triplet_structure fin_g_coproduct multiplicative_submultiplicative anti_commutes_with_J symm_implies cast_to_complex omega_is_good toR approx_mod_integer inverse_sq_list symplectic_action_axiom analytic_coordinate_subalgebra eigenvalue_bound_set automorphism_transitivity_and_group_action_matrix_quadratic_form_bounds global_approximation_property)
open matrix_quadratic_form_bounds.poly_q (gamma_existence_2 equiv_mod_iff_map_eq mod_equiv_refl mod_equiv_symm mod_equiv_trans rel_dvd_of_dvd matrix_congruence_mul_transitivity unit_mul_inv unit_inv_mul)
variable {g n N : ℕ} {L : structure_alt_jac n}
def structure_equiv_lift {R : Type} [CommRing R] (b : Fin n → matrix_over g ℤ) (w : matrix_over g R) (u : sq_matrix n R) : Prop :=
  ∀ x, w * threshold_count R b x = threshold_count R b (u *ᵥ x) * w
def int_to_real_matrix_map (N : ℕ) : sq_matrix n ℤ →+* sq_matrix n (ZMod N) := (Int.castRingHom (ZMod N)).mapMatrix
theorem matrix_congruent_mod_n_iff_antisymmetric_forms_and_lie_algebra_coordinates {A B : sq_matrix n ℤ} : congruent_mod_n N A B ↔ int_to_real_matrix_map N A = int_to_real_matrix_map N B :=
  (forall₂_congr fun i j => by
    rw [Matrix.sub_apply, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]; rfl).trans Matrix.ext_iff
section
variable {b : Fin n → matrix_over g ℤ}
section
variable {R : Type} [CommRing R] {w w' : matrix_over g R} {u u' : sq_matrix n R}
theorem structure_equiv_lift.one_2 : structure_equiv_lift b (1 : matrix_over g R) 1 := fun x => by rw [one_mulVec, one_mul, mul_one]
theorem structure_equiv_lift.mul (a' : structure_equiv_lift b w' u') (a : structure_equiv_lift b w u) : structure_equiv_lift b (w' * w) (u' * u) := fun x => by
  rw [mul_assoc, a, ← mul_assoc, a', mulVec_mulVec, mul_assoc]
theorem lift_factorization_existence (i : w * w' = 1) {A B : matrix_over g R} (e : A * w = B * w) : A = B := by
  rw [← mul_one A, ← i, ← mul_assoc, e, mul_assoc, i, mul_one]
theorem structure_equiv_lift.is_lift_unique (j : Function.Injective (threshold_count R b)) (i : w * w' = 1) (a : structure_equiv_lift b w u) (a' : structure_equiv_lift b w u') : u = u' :=
  fin4_to_finsupp fun x => j (lift_factorization_existence i ((a x).symm.trans (a' x)))
theorem structure_equiv_lift.commutator_x (h : lie_algebra_basis_structure L b) (j : Function.Injective (threshold_count R b)) (i : w * w' = 1) (a : structure_equiv_lift b w u) (x : vec_2 n R) :
    u * ad L R x = ad L R (u *ᵥ x) * u := fin4_to_finsupp fun z => j (lift_factorization_existence i (by
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← a, h.commutator_x, h.commutator_x, mul_sub, sub_mul, mul_assoc, mul_assoc, ← a, ← a, ← mul_assoc, ← mul_assoc,
    ← mul_assoc, ← mul_assoc, ← a, ← a]))
theorem structure_equiv_lift.map {S : Type} [CommRing S] (f : R →+* S) (a : structure_equiv_lift b w u) : structure_equiv_lift b (w.map f) (u.map f) := fun x => by
  refine LinearMap.congr_fun (f := LinearMap.mulLeft S (w.map f) ∘ₗ threshold_count S b)
    (g := LinearMap.mulRight S (w.map f) ∘ₗ threshold_count S b ∘ₗ (u.map f).mulVecLin) ((Pi.basisFun S _).ext fun i => ?_) x
  have := congrArg (·.map f) (a (Pi.single i 1))
  have e : f ∘ Pi.single i 1 = Pi.basisFun S _ i := funext fun j => by by_cases q : j = i <;> simp [q]
  simp only [Matrix.map_mul, coord_map_ring_hom] at this
  rw [show f ∘ (u *ᵥ Pi.single i 1) = _ from funext (f.map_mulVec u _), e] at this
  exact this
end
theorem structure_equiv_lift.truncated_composition_in_kernel {w : matrix_over g ℤ} {u : sq_matrix n ℤ} (a : structure_equiv_lift b w u) (N : ℕ) : structure_equiv_lift b (gamma_existence_2 N w) (int_to_real_matrix_map N u) := a.map (Int.castRingHom (ZMod N))
theorem equivariance_condition_mod_n_iff {w : matrix_over g ℤ} {u : sq_matrix n ℤ} :
    structure_equiv_lift b (gamma_existence_2 N w) (int_to_real_matrix_map N u) ↔ ∀ a, approx_mod_integer N (w * threshold_count ℤ b a) (threshold_count ℤ b (u *ᵥ a) * w) := by
  have e : ∀ a, gamma_existence_2 N (threshold_count ℤ b a) = threshold_count (ZMod N) b (Int.castRingHom _ ∘ a) := coord_map_ring_hom _
  have e' : ∀ a, Int.castRingHom (ZMod N) ∘ (u *ᵥ a) = int_to_real_matrix_map N u *ᵥ (Int.castRingHom _ ∘ a) := fun a =>
    funext ((Int.castRingHom _).map_mulVec u a)
  simp only [equiv_mod_iff_map_eq, map_mul, e, e']
  refine ⟨fun h a => h _, fun h x => ?_⟩
  choose a ha using fun i => ZMod.intCast_surjective (x i)
  exact (show Int.castRingHom _ ∘ a = x from funext ha) ▸ h a
theorem equivariance_condition_mod_n_rational {w : matrix_over g ℤ} {u : sq_matrix n ℤ} : structure_equiv_lift b (gamma_existence_2 N w) (int_to_real_matrix_map N u) ↔
    ∀ a A B, omega_is_good A = threshold_count ℚ b (cast_vec_int_to_rat a) → omega_is_good B = threshold_count ℚ b (cast_vec_int_to_rat (u *ᵥ a)) → approx_mod_integer N (w * A) (B * w) :=
  equivariance_condition_mod_n_iff.trans ⟨fun h a A B p q => by rw [intEmbed_injective (p.trans (coord_int_to_rat a).symm), intEmbed_injective (q.trans (coord_int_to_rat _).symm)]; exact h a,
    fun h a => h a _ _ (coord_int_to_rat a) (coord_int_to_rat _)⟩
theorem lie_algebra_basis_structure.is_isogeny_relation_lifting (h : lie_algebra_basis_structure L b) (w : matrix_over g ℤ) (k : ℤ) :
    ∃ u : sq_matrix n ℤ, ∀ a, threshold_count ℤ b (u *ᵥ a) * w = w * threshold_count ℤ b a * (k • -(J (Fin g) ℤ * (wᵀ * J (Fin g) ℤ * w))) := by
  have s : ∀ A, anti_commutes_with_J A → anti_commutes_with_J (w * A * -(J (Fin g) ℤ * wᵀ * J (Fin g) ℤ)) := fun A a => by
    have j := J_squared (Fin g) ℤ
    unfold anti_commutes_with_J at *
    simp only [transpose_mul, transpose_neg, transpose_transpose, J_transpose]
    generalize J (Fin g) ℤ = Q at *
    linear_combination (norm := noncomm_ring) Q * w * Q * a * Q * wᵀ * Q - Q * w * Q * Aᵀ * j * wᵀ * Q - Q * w * j * A * Q * wᵀ * Q
  choose c hc using fun j => h.surjectivity_alpha _ ((antisymmetric_submodule_symmetric_maps_and_von_mangoldt_structure g ℤ).smul_mem k (s _ (h.sp j)))
  refine ⟨of fun i j => c j i, fun x => ?_⟩
  rw [show (of fun i j => c j i) *ᵥ x = ∑ j, x j • c j from funext fun k => by
    simp [mulVec, dotProduct, Finset.sum_apply, mul_comm], map_sum, show threshold_count ℤ b x = ∑ i, x i • b i from rfl, Finset.mul_sum,
    Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, hc]
  simp only [smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul]
  exact smul_comm _ _ _
theorem lie_algebra_basis_structure.existence_of_common_divisor (h : lie_algebra_basis_structure L b) (β : multiplicative_submultiplicative g) : ∃ u, structure_equiv_lift b β.1 u := (h.is_isogeny_relation_lifting β.1 1).imp fun u a x => by
  rw [a, SymplecticGroup.mem_iff'.1 β.2, J_squared, neg_neg, one_smul, mul_one]
end

def intertwining_data_cone_pullback_descent (σ : ℂ ≃+* ℂ) (τ τ' : triplet_structure g) (w : ℕ → matrix_over g ℤ) : Prop := ∃ τ₁ v, ∃ β : multiplicative_submultiplicative g, matrix_quadratic_form_bounds.is_Galois_equivariant_pair σ τ τ₁ v ∧ τ' = matrix_quadratic_form_bounds.multiplicative_action_instance β.1 τ₁ ∧
  ∀ N, 0 < N → gamma_existence_2 N (w N) = gamma_existence_2 N (β.1 * v N)
section
variable (choice_q_H_pi_bound : symplectic_action_axiom) (c0 : eigenvalue_bound_set) (analytic_zeta_polynomial_dependence_result : automorphism_transitivity_and_group_action_matrix_quadratic_form_bounds) (integer_null_vector_existence_result : global_approximation_property) {σ σ' : ℂ ≃+* ℂ} {τ τ' τ'' : triplet_structure g} {w w' : ℕ → matrix_over g ℤ}
theorem intertwining_data_cone_pullback_descent.galois_equivariant_pair_implies_approx_sequence (h : intertwining_data_cone_pullback_descent σ τ τ' w) {N' : ℕ} (p : 0 < N') (d : N ∣ N') : gamma_existence_2 N (w N) = gamma_existence_2 N (w N') := by
  obtain ⟨_, v, β, m, -, e⟩ := h
  rw [e N (Nat.pos_of_dvd_of_pos d p), equiv_mod_iff_map_eq.1 (rel_dvd_of_dvd d (equiv_mod_iff_map_eq.2 (e N' p))), map_mul, map_mul, equiv_mod_iff_map_eq.1 (m.galois_equivariant_pair_implies_approx_sequence N N' p d)]
theorem intertwining_data_cone_pullback_descent.summand_weight (h : intertwining_data_cone_pullback_descent σ τ τ' w) (p : 0 < N) : ∃ k : ℤ, gamma_existence_2 N ((w N)ᵀ * J (Fin g) ℤ * w N) = k • gamma_existence_2 N (J (Fin g) ℤ) := by
  obtain ⟨_, v, β, m, -, e⟩ := h
  obtain ⟨k, -, q⟩ := m.mul N p
  have t : gamma_existence_2 N (w N)ᵀ = gamma_existence_2 N (β.1 * v N)ᵀ := congrArg transpose (e N p)
  refine ⟨k, ?_⟩
  rw [← map_zsmul, ← equiv_mod_iff_map_eq.1 q, map_mul, map_mul, t, e N p, ← map_mul, ← map_mul, transpose_mul]
  congr 1
  linear_combination (norm := noncomm_ring) (v N)ᵀ * SymplecticGroup.mem_iff'.1 β.2 * v N
include integer_null_vector_existence_result in
theorem intertwining_data_cone_pullback_descent.step_integral (h : intertwining_data_cone_pullback_descent σ τ τ' w) (p : 0 < N) {x : triplet_structure g} (t : x ∈ symm_implies g) : ∃ x' v, intertwining_data_cone_pullback_descent σ x x' v ∧ gamma_existence_2 N (v N) = gamma_existence_2 N (w N) := by
  obtain ⟨_, v, β, m, -, e⟩ := h
  obtain ⟨x', v', m', q⟩ := integer_null_vector_existence_result g σ _ _ v m N p x t
  exact ⟨_, fun N => β.1 * v' N, ⟨x', v', β, m', rfl, fun _ _ => rfl⟩, by rw [e N p, map_mul, map_mul, equiv_mod_iff_map_eq.1 q]⟩
include choice_q_H_pi_bound
theorem intertwining_data_cone_pullback_descent.lift_zero_mem (h : intertwining_data_cone_pullback_descent σ τ τ' w) : τ ∈ symm_implies g ∧ τ' ∈ symm_implies g :=
  let ⟨_, _, β, m, e, _⟩ := h; ⟨m.src, e ▸ matrix_quadratic_form_bounds.poly_q.group_action_preserves_subset choice_q_H_pi_bound β m.tgt⟩
theorem intertwining_data_cone_pullback_descent.of_exists_and_bound (m : matrix_quadratic_form_bounds.is_Galois_equivariant_pair σ τ τ' w) : intertwining_data_cone_pullback_descent σ τ τ' w :=
  ⟨τ', w, 1, m, (matrix_quadratic_form_bounds.poly_q.gl_rep_one choice_q_H_pi_bound τ').symm, fun _ _ => congrArg _ (one_mul _).symm⟩
include c0
include analytic_zeta_polynomial_dependence_result in
theorem is_isogeny_relation_refl_iff (t : τ ∈ symm_implies g) : intertwining_data_cone_pullback_descent (RingEquiv.refl ℂ) τ τ' w ↔
    ∃ β : multiplicative_submultiplicative g, τ' = matrix_quadratic_form_bounds.multiplicative_action_instance β.1 τ ∧ ∀ N, 0 < N → gamma_existence_2 N (w N) = gamma_existence_2 N β.1 := by
  have m := (analytic_zeta_polynomial_dependence_result g).2 1 τ t (.inl (mod_equiv_refl _ _))
  rw [matrix_quadratic_form_bounds.poly_q.gl_rep_one choice_q_H_pi_bound] at m
  refine ⟨fun ⟨x, v, β, m', e, q⟩ => ?_, fun ⟨β, e, q⟩ => ⟨τ, _, β, m, e, fun N p => (q N p).trans (congrArg _ (mul_one _).symm)⟩⟩
  obtain ⟨δ, rfl, r⟩ := (c0 g _ _ _ _ m).2 1 x v ((matrix_quadratic_form_bounds.poly_q.gl_rep_one choice_q_H_pi_bound τ).symm ▸ m')
  refine ⟨β * δ, e.trans (matrix_quadratic_form_bounds.poly_q.action_composition_group_action_height_bounds_2 choice_q_H_pi_bound _ _ t).symm, fun N p => ?_⟩
  have := equiv_mod_iff_map_eq.1 (r N p)
  rw [OneMemClass.coe_one, mul_one, mul_one] at this
  rw [q N p, map_mul, this, ← map_mul]; rfl
include integer_null_vector_existence_result
theorem intertwining_data_cone_pullback_descent.action_preserves_membership (h : intertwining_data_cone_pullback_descent σ τ τ' w) : ∃ w', intertwining_data_cone_pullback_descent σ.symm τ' τ w' ∧ ∀ N, 0 < N → gamma_existence_2 N (w' N) * gamma_existence_2 N (w N) = 1 := by
  obtain ⟨x, v, β, m, rfl, e⟩ := h
  obtain ⟨v', m', q⟩ := (c0 g _ _ _ _ m).1
  obtain ⟨y, v'', m'', -⟩ := integer_null_vector_existence_result g _ _ _ _ m' 1 one_pos _ (matrix_quadratic_form_bounds.poly_q.group_action_preserves_subset choice_q_H_pi_bound β m.tgt)
  obtain ⟨δ, rfl, r⟩ := (c0 g _ _ _ _ m').2 β y v'' m''
  refine ⟨fun N => δ⁻¹.1 * v'' N, ⟨_, v'', δ⁻¹, m'', (matrix_quadratic_form_bounds.poly_q.action_inv_left choice_q_H_pi_bound δ m.src).symm, fun _ _ => rfl⟩, fun N p => ?_⟩
  rw [e N p, ← map_mul, mul_assoc, ← mul_assoc (v'' N), map_mul, map_mul, equiv_mod_iff_map_eq.1 (r N p), ← map_mul, ← map_mul, mul_assoc,
    ← mul_assoc, unit_inv_mul, one_mul, equiv_mod_iff_map_eq.1 (q N p).1, map_one]
theorem intertwining_data_cone_pullback_descent.lift_mul_invariance (h : intertwining_data_cone_pullback_descent σ τ τ' w) (p : 0 < N) : ∃ z, gamma_existence_2 N (w N) * z = 1 :=
  let ⟨_, _, q⟩ := h.action_preserves_membership choice_q_H_pi_bound c0 integer_null_vector_existence_result; ⟨_, mul_eq_one_comm.1 (q N p)⟩
theorem intertwining_data_cone_pullback_descent.is_isogeny_relation_lifting {b : Fin n → matrix_over g ℤ} (l : lie_algebra_basis_structure L b) (h : intertwining_data_cone_pullback_descent σ τ τ' w) :
    ∃ u : ℕ → sq_matrix n ℤ, ∀ N, 0 < N → structure_equiv_lift b (gamma_existence_2 N (w N)) (int_to_real_matrix_map N (u N)) := by
  obtain ⟨w', h', q⟩ := h.action_preserves_membership choice_q_H_pi_bound c0 integer_null_vector_existence_result
  have : ∀ N, 0 < N → ∃ u, structure_equiv_lift b (gamma_existence_2 N (w N)) (int_to_real_matrix_map N u) := fun N p => by
    obtain ⟨k, e⟩ := h'.summand_weight p
    refine (l.is_isogeny_relation_lifting (w N) k).imp fun u a => equivariance_condition_mod_n_iff.2 fun x => equiv_mod_iff_map_eq.2 ?_
    have t : gamma_existence_2 N (w N)ᵀ * gamma_existence_2 N (w' N)ᵀ = 1 := (transpose_mul _ _).symm.trans ((congrArg transpose (q N p)).trans transpose_one)
    rw [a, map_mul _ (_ * _), map_zsmul, map_neg, map_mul _ (J _ _), smul_neg, ← mul_smul_comm, map_mul _ (_ * J _ _),
      map_mul _ _ (J _ _), ← smul_mul_assoc, ← mul_smul_comm, ← e, map_mul _ (_ * J _ _), map_mul _ _ (J _ _), ← mul_assoc (gamma_existence_2 N (w N)ᵀ),
      ← mul_assoc (gamma_existence_2 N (w N)ᵀ), t, one_mul, mul_assoc _ _ (gamma_existence_2 N (w N)), q N p, mul_one, ← map_mul _ (J _ _), J_squared, map_neg,
      neg_neg, map_one, mul_one]
  choose! u hu using this
  exact ⟨u, hu⟩
include analytic_zeta_polynomial_dependence_result
theorem intertwining_data_cone_pullback_descent.mul (h : intertwining_data_cone_pullback_descent σ τ τ' w) (h' : intertwining_data_cone_pullback_descent σ' τ' τ'' w') : intertwining_data_cone_pullback_descent (σ.trans σ') τ τ'' fun N => w' N * w N := by
  obtain ⟨x, v, β, m, rfl, e⟩ := h
  obtain ⟨y, v', β', m', rfl, e'⟩ := h'
  obtain ⟨z, v₃, m₃, -⟩ := integer_null_vector_existence_result g _ _ _ _ m' 1 one_pos _ m.tgt
  obtain ⟨δ, rfl, r⟩ := (c0 g _ _ _ _ m₃).2 β y v' m'
  refine ⟨z, _, β' * δ, (analytic_zeta_polynomial_dependence_result g).1 _ _ _ _ _ _ _ m m₃, (matrix_quadratic_form_bounds.poly_q.action_composition_group_action_height_bounds_2 choice_q_H_pi_bound _ _ m₃.tgt).symm, fun N p => ?_⟩
  rw [map_mul, e N p, e' N p, ← map_mul, mul_assoc, ← mul_assoc (v' N), map_mul, map_mul, equiv_mod_iff_map_eq.1 (r N p), ← map_mul, ← map_mul,
    mul_assoc, ← mul_assoc]
  rfl
end

section
variable {D : data_bundle_almost_complex_lattice_automorphic} {b : Fin D.n → matrix_over g ℤ} {π : triplet_structure g → vec_2 D.n ℝ} (choice_q_H_pi_bound : symplectic_action_axiom) (h : main_structure_graded_algebra_evaluation_complex D b π)
include choice_q_H_pi_bound h
theorem main_structure_graded_algebra_evaluation_complex.multiplicative_action_instance {β : multiplicative_submultiplicative g} {γ : gl_int D.n} (a : structure_equiv_lift b β.1 γ.1) {τ : triplet_structure g} (t : τ ∈ symm_implies g) : π (matrix_quadratic_form_bounds.multiplicative_action_instance β.1 τ) = multiplicative_action_instance γ (π τ) := by
  have i : toR (omega_is_good β.1) * toR (omega_is_good β⁻¹.1) = 1 := by
    rw [← toR_preserves_matrix_mul, ← matrix_quadratic_form_bounds.poly_q.int_to_rat_mul, unit_mul_inv, matrix_quadratic_form_bounds.poly_q.ring_hom_one_matrix_quadratic_form_bounds_2]; exact map_one (Rat.castHom ℝ).mapMatrix
  have := (((choice_q_H_pi_bound g).2.2.2 _ ((choice_q_H_pi_bound g).2.1 β).1).2 τ t).2.1
  have a' : toR (omega_is_good β.1) * threshold_count ℝ b (π τ) = threshold_count ℝ b (almost_complex_lattice_automorphic.multiplicative_action_instance γ (π τ)) * toR (omega_is_good β.1) := by
    rw [toR, rat_cast_map_compat]; exact a.map (Int.castRingHom ℝ) _
  rw [← (choice_q_H_pi_bound g).1, h.cast_to_complex _ t, h.cast_to_complex _ (matrix_quadratic_form_bounds.poly_q.group_action_preserves_subset choice_q_H_pi_bound β t), inv_eq_right_inv i, mul_smul_comm, a', smul_mul_assoc, mul_assoc, i,
    mul_one] at this
  exact h.coord_injective (smul_right_injective _ two_ne_zero this)
theorem main_structure_graded_algebra_evaluation_complex.exists_dual_element_for_beta (β : multiplicative_submultiplicative g) : ∃ γ : gl_int D.n, preserves_structure D.L D.y₀ γ ∧ structure_equiv_lift b β.1 γ.1 := by
  obtain ⟨u, a⟩ := h.existence_of_common_divisor β
  obtain ⟨u', a'⟩ := h.existence_of_common_divisor β⁻¹
  let γ : gl_int D.n := ⟨u, u', structure_equiv_lift.is_lift_unique h.inj (mul_one 1) (unit_mul_inv β ▸ a.mul a') .one_2,
    structure_equiv_lift.is_lift_unique h.inj (mul_one 1) (unit_inv_mul β ▸ a'.mul a) .one_2⟩
  refine ⟨γ, ⟨a.commutator_x h.tolie_algebra_basis_structure h.inj (unit_mul_inv β), Set.Subset.antisymm ?_ fun x m => ?_⟩, a⟩
  · rintro _ ⟨x, m, rfl⟩
    obtain ⟨τ, t, rfl⟩ := h.bij.2.2 m
    exact h.multiplicative_action_instance choice_q_H_pi_bound (γ := γ) a t ▸ h.bij.1 (matrix_quadratic_form_bounds.poly_q.group_action_preserves_subset choice_q_H_pi_bound β t)
  · obtain ⟨τ, t, rfl⟩ := h.bij.2.2 m
    have t' := matrix_quadratic_form_bounds.poly_q.group_action_preserves_subset choice_q_H_pi_bound β⁻¹ t
    exact ⟨_, h.bij.1 t', by rw [← h.multiplicative_action_instance choice_q_H_pi_bound (γ := γ) a t', matrix_quadratic_form_bounds.poly_q.action_inv_right choice_q_H_pi_bound β t]⟩
theorem main_structure_graded_algebra_evaluation_complex.surjectivity_onto_X (l1 : inverse_sq_list) {γ : gl_int D.n} (a : preserves_structure D.L D.y₀ γ) : ∃ β : multiplicative_submultiplicative g, structure_equiv_lift b β.1 γ.1 :=
  (h.gamma_in_level3_implies_L_property l1 choice_q_H_pi_bound a).imp fun β q x => intEmbed_injective (by
    rw [matrix_quadratic_form_bounds.poly_q.int_to_rat_mul, matrix_quadratic_form_bounds.poly_q.int_to_rat_mul, coord_int_to_rat, coord_int_to_rat, ← q]
    exact congrArg (fun y => threshold_count ℚ b y * _) (funext fun i => ((Int.castRingHom ℚ).map_mulVec γ.1 x i).symm))
theorem main_structure_graded_algebra_evaluation_complex.annihilator_is_zero {a : vec_2 D.n ℚ} (z : ∀ x ∈ D.X, ad D.L ℝ x *ᵥ int_to_rat_coe a = 0) : a = 0 := by
  have k : ∀ Y, rational_pauli_element Y → Y * threshold_count ℚ b a = threshold_count ℚ b a * Y := fun Y ⟨_, τ, t, e⟩ => rat_coord_map_injective (by
    rw [toR_preserves_matrix_mul, toR_preserves_matrix_mul, ← e, h.cast_to_complex τ t, coord_rat_to_real, smul_mul_assoc, mul_smul_comm, ← sub_eq_zero, ← smul_sub, ← h.commutator_x,
      z _ (h.bij.1 t), map_zero, smul_zero])
  refine h.coord_injective ((centralizer_zero (h.coord_is_special a) fun e e0 => ?_).trans (map_zero _).symm)
  have k' := fun t => k _ (pos_sqrt_matrix choice_q_H_pi_bound e t)
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm] at k'
  refine smul_right_injective _ (r := e ⬝ᵥ e) (mt dotProduct_self_eq_zero.1 e0) ?_
  beta_reduce
  linear_combination (norm := module) (4 : ℚ)⁻¹ • ((2 : ℚ) • k' 0 - k' 1 - k' (-1))
end

def theta_function_properties_trace_identities_and_valuation_bounds {D : data_bundle_almost_complex_lattice_automorphic} (b : Fin D.n → matrix_over g ℤ) (π : triplet_structure g → vec_2 D.n ℝ) : D.structure_special_element_closure_congruence := fun σ x x' u => congruent_mod_n 3 (u 3) 1 ∧
  ∃ τ τ' w, intertwining_data_cone_pullback_descent σ τ τ' w ∧ x = π τ ∧ x' = π τ' ∧ ∀ N, 0 < N → structure_equiv_lift b (gamma_existence_2 N (w N)) (int_to_real_matrix_map N (u N))
theorem heegner_condition_equiv_pointwise {D : data_bundle_almost_complex_lattice_automorphic} {b : Fin D.n → matrix_over g ℤ} {π : triplet_structure g → vec_2 D.n ℝ} {T : transfer_structure_transfer_structure_congruence D} :
    transition_relation_def (threshold_count ℚ b) π T ↔ ∀ σ x x' u, T.is_Galois_equivariant_pair σ x x' u ↔ theta_function_properties_trace_identities_and_valuation_bounds b π σ x x' u :=
  forall₄_congr fun _ _ _ _ => iff_congr .rfl (and_congr_right fun _ =>
    ⟨fun ⟨τ, τ', v, β, m, p, q, r⟩ => ⟨τ, _, fun N => β.1 * v N, ⟨τ', v, β, m, rfl, fun _ _ => rfl⟩, p, q,
      fun N a => equivariance_condition_mod_n_rational.2 (r N a)⟩,
    fun ⟨τ, _, _, ⟨τ', v, β, m, e, s⟩, p, q, r⟩ => ⟨τ, τ', v, β, m, p, e ▸ q, fun N a => equivariance_condition_mod_n_rational.1 (s N a ▸ r N a)⟩⟩)

theorem field_automorphism_transfer_instance (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) (c0 : eigenvalue_bound_set) (analytic_zeta_polynomial_dependence_result : automorphism_transitivity_and_group_action_matrix_quadratic_form_bounds) (integer_null_vector_existence_result : global_approximation_property) (lv : F.theta_abelian_variety_heights) : field_automorphism_transfer := fun g D _ π s => by
  obtain ⟨b, rfl, h⟩ := good_config_implies_basis s
  have un : ∀ {σ} {τ τ' : triplet_structure g} {w N u u'}, intertwining_data_cone_pullback_descent σ τ τ' w → 0 < N → structure_equiv_lift b (gamma_existence_2 N (w N)) u → structure_equiv_lift b (gamma_existence_2 N (w N)) u' → u = u' :=
    fun e p a a' => let ⟨_, i⟩ := e.lift_mul_invariance choice_q_H_pi_bound c0 integer_null_vector_existence_result p; a.is_lift_unique (h.coord_injective_zmod p) i a'
  have co : ∀ {σ} {τ τ' : triplet_structure g} {w} {u : ℕ → sq_matrix D.n ℤ}, intertwining_data_cone_pullback_descent σ τ τ' w → (∀ N, 0 < N → structure_equiv_lift b (gamma_existence_2 N (w N)) (int_to_real_matrix_map N (u N))) →
      ∀ N N', 0 < N' → N ∣ N' → int_to_real_matrix_map N (u N) = int_to_real_matrix_map N (u N') := fun e a N N' p d =>
    have q := Nat.pos_of_dvd_of_pos d p
    un e q (a N q) ((e.galois_equivariant_pair_implies_approx_sequence p d).symm ▸ equivariance_condition_mod_n_iff.2 fun x => rel_dvd_of_dvd d (equivariance_condition_mod_n_iff.1 (a N' p) x))
  refine ⟨⟨theta_function_properties_trace_identities_and_valuation_bounds b π, ?_, fun y m₀ y' u => ⟨?_, ?_⟩, ?_, ?_, ?_⟩, heegner_condition_equiv_pointwise.2 fun _ _ _ _ => .rfl, fun σ τ τ' v m c => ?_⟩
  · rintro σ _ _ u ⟨c, τ, τ', w, e, rfl, rfl, a⟩
    refine ⟨h.bij.1 (e.lift_zero_mem choice_q_H_pi_bound).1, h.bij.1 (e.lift_zero_mem choice_q_H_pi_bound).2, c, fun N N' p d => matrix_congruent_mod_n_iff_antisymmetric_forms_and_lie_algebra_coordinates.2 (co e a N N' p d), fun N p x => ⟨?_, fun z i => ?_⟩⟩
    · obtain ⟨_, i⟩ := e.lift_mul_invariance choice_q_H_pi_bound c0 integer_null_vector_existence_result p
      have z : ∀ x, int_to_real_matrix_map N (ad D.L ℤ x) = ad D.L (ZMod N) (Int.castRingHom _ ∘ x) := fun x => by
        ext p q; simp [int_to_real_matrix_map, ad, Matrix.sum_apply, -zsmul_eq_mul]
      rw [matrix_congruent_mod_n_iff_antisymmetric_forms_and_lie_algebra_coordinates, map_mul, map_mul, z, z, (a N p).commutator_x h.tolie_algebra_basis_structure (h.coord_injective_zmod p) i]
      exact congrArg (fun y => ad D.L _ y * _) (funext fun i => ((Int.castRingHom _).map_mulVec (u N) x i).symm)
    · obtain rfl : x = 0 := funext fun i => Int.cast_eq_zero.1 (congrFun (h.annihilator_is_zero choice_q_H_pi_bound z) i)
      simp
  · rintro ⟨c, τ, τ', w, e, rfl, rfl, a⟩
    obtain ⟨β, rfl, q⟩ := (is_isogeny_relation_refl_iff choice_q_H_pi_bound c0 analytic_zeta_polynomial_dependence_result (e.lift_zero_mem choice_q_H_pi_bound).1).1 e
    obtain ⟨γ, p, t⟩ := h.exists_dual_element_for_beta choice_q_H_pi_bound β
    have k : ∀ N, 0 < N → int_to_real_matrix_map N (u N) = int_to_real_matrix_map N γ.1 := fun N o => un e o (a N o) ((q N o).symm ▸ t.truncated_composition_in_kernel N)
    exact ⟨γ, ((lv D 3).1 γ).2 ⟨p, matrix_congruent_mod_n_iff_antisymmetric_forms_and_lie_algebra_coordinates.2 ((k 3 three_pos).symm.trans (matrix_congruent_mod_n_iff_antisymmetric_forms_and_lie_algebra_coordinates.1 c))⟩, h.multiplicative_action_instance choice_q_H_pi_bound t (e.lift_zero_mem choice_q_H_pi_bound).1,
      fun N o => matrix_congruent_mod_n_iff_antisymmetric_forms_and_lie_algebra_coordinates.2 (k N o)⟩
  · rintro ⟨γ, p, rfl, q⟩
    obtain ⟨p, c⟩ := ((lv D 3).1 γ).1 p
    obtain ⟨β, t⟩ := h.surjectivity_onto_X choice_q_H_pi_bound l1 p
    obtain ⟨τ, m, rfl⟩ := h.bij.2.2 m₀
    exact ⟨matrix_congruent_mod_n_iff_antisymmetric_forms_and_lie_algebra_coordinates.2 ((matrix_congruent_mod_n_iff_antisymmetric_forms_and_lie_algebra_coordinates.1 (q 3 three_pos)).trans (matrix_congruent_mod_n_iff_antisymmetric_forms_and_lie_algebra_coordinates.1 c)), τ, _, fun _ => β.1, (is_isogeny_relation_refl_iff choice_q_H_pi_bound c0 analytic_zeta_polynomial_dependence_result m).2 ⟨β, rfl, fun _ _ => rfl⟩,
      rfl, (h.multiplicative_action_instance choice_q_H_pi_bound t m).symm, fun N o => (matrix_congruent_mod_n_iff_antisymmetric_forms_and_lie_algebra_coordinates.1 (q N o)).symm ▸ t.truncated_composition_in_kernel N⟩
  · rintro σ _ _ u ⟨c, τ, τ', w, e, rfl, rfl, a⟩
    obtain ⟨w', e', q⟩ := e.action_preserves_membership choice_q_H_pi_bound c0 integer_null_vector_existence_result
    obtain ⟨u', a'⟩ := e'.is_isogeny_relation_lifting choice_q_H_pi_bound c0 integer_null_vector_existence_result h.tolie_algebra_basis_structure
    have k : ∀ N, 0 < N → int_to_real_matrix_map N (u' N) * int_to_real_matrix_map N (u N) = 1 := fun N o =>
      structure_equiv_lift.is_lift_unique (h.coord_injective_zmod o) (mul_one 1) (q N o ▸ (a' N o).mul (a N o)) .one_2
    refine ⟨u', ⟨matrix_congruent_mod_n_iff_antisymmetric_forms_and_lie_algebra_coordinates.2 ?_, _, _, w', e', rfl, rfl, a'⟩, fun N o => matrix_congruent_mod_n_iff_antisymmetric_forms_and_lie_algebra_coordinates.2 (by rw [map_mul, k N o, map_one])⟩
    rw [map_one, ← k 3 three_pos, matrix_congruent_mod_n_iff_antisymmetric_forms_and_lie_algebra_coordinates.1 c, map_one, mul_one]
  · rintro σ σ' _ _ _ u u' ⟨c, τ, τ', w, e, rfl, rfl, a⟩ ⟨c', x, τ'', w', e', q, rfl, a'⟩
    obtain rfl := h.bij.2.1 (e.lift_zero_mem choice_q_H_pi_bound).2 (e'.lift_zero_mem choice_q_H_pi_bound).1 q
    exact ⟨matrix_congruent_mod_n_iff_antisymmetric_forms_and_lie_algebra_coordinates.2 (by rw [map_mul, matrix_congruent_mod_n_iff_antisymmetric_forms_and_lie_algebra_coordinates.1 c, matrix_congruent_mod_n_iff_antisymmetric_forms_and_lie_algebra_coordinates.1 c', map_one, mul_one]), _, _, _, e.mul choice_q_H_pi_bound c0 analytic_zeta_polynomial_dependence_result integer_null_vector_existence_result e', rfl, rfl,
      fun N o => by rw [map_mul, map_mul]; exact (a' N o).mul (a N o)⟩
  · rintro M σ _ _ u o d ⟨c, τ, τ', w, e, rfl, rfl, a⟩ _ m₀
    obtain ⟨x, m, rfl⟩ := h.bij.2.2 m₀
    obtain ⟨x', w', e', q⟩ := e.step_integral integer_null_vector_existence_result o m
    obtain ⟨u', a'⟩ := e'.is_isogeny_relation_lifting choice_q_H_pi_bound c0 integer_null_vector_existence_result h.tolie_algebra_basis_structure
    have k := matrix_congruent_mod_n_iff_antisymmetric_forms_and_lie_algebra_coordinates.2 (un e o (q ▸ a' M o) (a M o))
    refine ⟨_, u', ⟨matrix_congruent_mod_n_iff_antisymmetric_forms_and_lie_algebra_coordinates.2 ?_, _, _, w', e', rfl, rfl, a'⟩, k⟩
    rw [co e' a' 3 M o d, ← matrix_congruent_mod_n_iff_antisymmetric_forms_and_lie_algebra_coordinates.1 c, co e a 3 M o d]
    exact matrix_congruent_mod_n_iff_antisymmetric_forms_and_lie_algebra_coordinates.1 fun i j => (Int.natCast_dvd_natCast.2 d).trans (k i j)
  · have e := intertwining_data_cone_pullback_descent.of_exists_and_bound choice_q_H_pi_bound m
    obtain ⟨u, a⟩ := e.is_isogeny_relation_lifting choice_q_H_pi_bound c0 integer_null_vector_existence_result h.tolie_algebra_basis_structure
    exact ⟨u, ⟨matrix_congruent_mod_n_iff_antisymmetric_forms_and_lie_algebra_coordinates.2 (un e three_pos (a 3 three_pos) (by rw [equiv_mod_iff_map_eq.1 c, map_one, map_one]; exact .one_2)), _, _, v, e, rfl, rfl, a⟩,
      fun N o => equivariance_condition_mod_n_rational.1 (a N o)⟩

end almost_complex_lattice_automorphic.transfer_structure_congruence.def_family_of_subgroups
