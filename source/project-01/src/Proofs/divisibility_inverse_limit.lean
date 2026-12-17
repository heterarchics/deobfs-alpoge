import Proofs.lie_ideal_commutator

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace poly_q

theorem divisibility_implies_scalar_multiple_lie_ideal_classification_and_cocycle {D : ℕ} {B : real_matrix g ℤ} (h : approx_mod_integer D B 0) : ∃ B' : real_matrix g ℤ, B = (D : ℤ) • B' := by
  choose z hz using h
  exact ⟨Matrix.of z, by ext i j; simpa using hz i j⟩
theorem cancel_common_factor {D N : ℕ} (hD : 0 < D) {A B : real_matrix g ℤ} (h : approx_mod_integer (D * N) ((D : ℤ) • A) ((D : ℤ) • B)) :
    approx_mod_integer N A B := fun i j => by
  have := h i j
  rw [← smul_sub, Matrix.smul_apply, smul_eq_mul, Nat.cast_mul] at this
  exact Int.dvd_of_mul_dvd_mul_left (Int.natCast_ne_zero.2 hD.ne') this
theorem scalar_multiple_divisibility_lie_ideal_classification_and_cocycle (D : ℕ) (A : real_matrix g ℤ) : approx_mod_integer D ((D : ℤ) • A) 0 := fun i j => by
  rw [sub_zero, Matrix.smul_apply, smul_eq_mul]; exact Dvd.intro _ rfl
theorem commutativity_of_divisibility_product {N : ℕ} {u v : real_matrix g ℤ} (h : approx_mod_integer N (v * u) 1) : approx_mod_integer N (u * v) 1 := by
  rw [equiv_mod_iff_map_eq, map_mul, map_one] at *
  exact mul_eq_one_comm.1 h
theorem away_eval_at_Xk {D N : ℕ} (hD : 0 < D) {u₁ sum_problem_instance_parameters v A C : real_matrix g ℤ} (ratio_le_sum_cross : approx_mod_integer D (u₁ * v) 1)
    (h : approx_mod_integer (D * N) (sum_problem_instance_parameters * ((D : ℤ) • A)) (C * u₁)) : ∃ B, C = (D : ℤ) • B ∧ approx_mod_integer N (sum_problem_instance_parameters * A) (B * u₁) := by
  have a := equiv_conj_mul (rel_dvd_of_dvd (Dvd.intro N rfl) h) (mod_equiv_refl D v)
  have b := equiv_conj_mul (mod_equiv_refl D C) ratio_le_sum_cross
  rw [mul_one, ← mul_assoc] at b
  rw [mul_smul_comm, smul_mul_assoc] at a
  obtain ⟨B, rfl⟩ := divisibility_implies_scalar_multiple_lie_ideal_classification_and_cocycle (mod_equiv_trans (mod_equiv_symm b) (mod_equiv_trans (mod_equiv_symm a) (scalar_multiple_divisibility_lie_ideal_classification_and_cocycle _ _)))
  rw [mul_smul_comm, smul_mul_assoc] at h
  exact ⟨B, rfl, cancel_common_factor hD h⟩
theorem inverse_limit_construction {u₁ sum_problem_instance_parameters : ℕ → real_matrix g ℤ} (c₁ : ∀ N N', 0 < N' → N ∣ N' → approx_mod_integer N (u₁ N) (u₁ N'))
    (c₂ : ∀ N N', 0 < N' → N ∣ N' → approx_mod_integer N (sum_problem_instance_parameters N) (sum_problem_instance_parameters N')) (i₁ : ∀ N, 0 < N → ∃ v, approx_mod_integer N (u₁ N * v) 1)
    {A : real_matrix g ℤ} {β : real_matrix g ℚ} (h : shift_invariant_data u₁ sum_problem_instance_parameters (int_to_rat_matrix A) β) :
    ∃ B, int_to_rat_matrix B = β ∧ ∀ N, 0 < N → approx_mod_integer N (sum_problem_instance_parameters N * A) (B * u₁ N) := by
  obtain ⟨D, A', C, hD, eA, inverse_twelve_k_sq, c⟩ := h
  obtain rfl : A' = (D : ℤ) • A := intEmbed_injective (by rw [eA, int_to_rat_smul, Int.cast_natCast])
  have k : ∀ N, 0 < N → ∃ B, int_to_rat_matrix B = β ∧ approx_mod_integer N (sum_problem_instance_parameters N * A) (B * u₁ N) := fun N hN => by
    have p := Nat.mul_pos hD hN
    obtain ⟨v, ratio_le_sum_cross⟩ := i₁ _ p
    obtain ⟨B, rfl, hB⟩ := away_eval_at_Xk hD (rel_dvd_of_dvd (Dvd.intro N rfl) ratio_le_sum_cross) (c _ p)
    rw [int_to_rat_smul, Int.cast_natCast] at inverse_twelve_k_sq
    exact ⟨B, smul_right_injective _ (Nat.cast_ne_zero.2 hD.ne') inverse_twelve_k_sq,
      mod_equiv_trans (equiv_conj_mul (c₂ N _ p (Dvd.intro_left D rfl)) (mod_equiv_refl _ _))
        (mod_equiv_trans hB (equiv_conj_mul (mod_equiv_refl _ _) (mod_equiv_symm (c₁ N _ p (Dvd.intro_left D rfl)))))⟩
  obtain ⟨B, hB, -⟩ := k 1 one_pos
  refine ⟨B, hB, fun N hN => ?_⟩
  obtain ⟨B', hB', h⟩ := k N hN
  rwa [intEmbed_injective (hB.trans hB'.symm)]

theorem linear_bound_13b_plus_1 (h2 : inductive_hypothesis) (g2 : automorphism_symplectic_coherence_matrix_quadratic_form_bounds) (eta2_over_eta3_cubed : automorphism_inverse_symplectic_matrix_quadratic_form_bounds) : valuation_etale_compatibility := by
  have ring_equiv_symm_solve : ∀ g σ (u u' : ℕ → real_matrix g ℤ) N, 0 < N → approx_mod_integer N (u N * u' N) 1 → ∀ x x', transfer_relation_at_N σ u N x x' →
      transfer_relation_at_N σ.symm u' N x' x := by
    rintro g σ u u' N hN c x x' ⟨v, mv, embed_real_vector⟩
    obtain ⟨v', h_exists_34, h_v'_prop⟩ := (eta2_over_eta3_cubed g σ x x' v mv).1
    refine ⟨v', h_exists_34, ?_⟩
    have a := equiv_conj_mul (mod_equiv_refl N (v' N)) (mod_equiv_trans (equiv_conj_mul embed_real_vector (mod_equiv_refl N (u' N))) c)
    have b := equiv_conj_mul (h_v'_prop N hN) (mod_equiv_refl N (u' N))
    rw [mul_one, ← mul_assoc] at a
    rw [one_mul] at b
    exact mod_equiv_trans (mod_equiv_symm a) b
  intro g σ τ τ' u mk
  obtain ⟨u', mk', c⟩ := (eta2_over_eta3_cubed g σ τ τ' u mk).1
  refine ⟨⟨u', mk', fun N hN => ⟨c N hN, commutativity_of_divisibility_product (c N hN), fun x x' =>
    ⟨ring_equiv_symm_solve g σ u u' N hN (commutativity_of_divisibility_product (c N hN)) x x', ring_equiv_symm_solve g σ.symm u' u N hN (c N hN) x' x⟩⟩⟩, fun γ τ'' u'' m => ?_⟩
  rw [action_via_norm h2] at m
  obtain ⟨β, hβ, anticommuting_kernel_product, e⟩ := g2 g σ τ τ' τ'' u u'' _ ((h2 g).2.1 γ).1 mk m
  obtain ⟨B, rfl, hB⟩ := inverse_limit_construction mk.zmod_cast_compatibility m.zmod_cast_compatibility (fun N hN => ⟨u' N, commutativity_of_divisibility_product (c N hN)⟩) anticommuting_kernel_product
  have j : int_to_rat_matrix (J (Fin g) ℤ) = J (Fin g) ℚ := symplectic_form_map (Int.castRingHom ℚ)
  refine ⟨⟨B, SymplecticGroup.mem_iff.2 (intEmbed_injective ?_)⟩, by rw [action_via_norm h2]; exact e, hB⟩
  rw [int_to_rat_mul, int_to_rat_mul, j]
  exact SymplecticGroup.mem_iff.1 hβ

theorem matrix_divisibility_scaling_result : matrix_divisibility_scaling_matrix_quadratic_form_bounds := by
  intro κ κ' _ _ L
  classical
  let f : (κ → ℚ) →ₗ[ℚ] κ' → ℚ := (L.map (Int.cast : ℤ → ℚ)).mulVecLin
  obtain ⟨s₁, h₁⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨s₂, h₂⟩ := (LinearMap.range f).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  have hs : ∀ x, f (s₁ (s₂ (f x))) = f x := fun x => by
    have a : s₂ (f x) = f.rangeRestrict x := LinearMap.congr_fun h₂ (f.rangeRestrict x)
    rw [a]; exact congrArg Subtype.val (LinearMap.congr_fun h₁ (f.rangeRestrict x))
  have cf : ∀ x : κ → ℤ, f (fun j => x j) = fun i => (((L *ᵥ x) i : ℤ) : ℚ) := fun x => by
    funext i; simp [f, Matrix.mulVec, dotProduct]
  obtain ⟨D, hD, r, hr⟩ := common_denominator_exists_lie_ideal_classification_and_cocycle fun p : κ × κ' => s₁ (s₂ (Pi.single p.2 1)) p.1
  refine ⟨D, hD, fun N x hx => ?_⟩
  choose w hw using hx
  refine ⟨fun j => x j - N * ∑ i, r (j, i) * w i, ?_, fun j => by simp⟩
  have e : f (fun j => x j) = ∑ i, ((N : ℚ) * w i * D) • Pi.single i 1 := by
    rw [cf]; funext i
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, hw i]
    push_cast; ring
  have e' : (fun j => ((x j - N * ∑ i, r (j, i) * w i : ℤ) : ℚ)) = (fun j => (x j : ℚ)) - s₁ (s₂ (f fun j => x j)) := by
    funext j
    rw [e, map_sum, map_sum, Pi.sub_apply, Finset.sum_apply]
    push_cast
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← hr]
    congr 1; exact Finset.sum_congr rfl fun i _ => by ring
  have z := cf fun j => x j - N * ∑ i, r (j, i) * w i
  rw [e', map_sub, hs, sub_self] at z
  funext i
  exact Int.cast_eq_zero.1 (congrFun z i).symm

theorem approximation_in_submodule {U : Submodule ℚ (real_matrix g ℚ)} {N : ℕ} {u v A B : real_matrix g ℤ} (ratio_le_sum_cross : approx_mod_integer N (u * v) 1)
    (hB : int_to_rat_matrix B ∈ U) (c : approx_mod_integer N (u * A) (B * u)) :
    ∃ Z : real_matrix g ℤ, ((1 : ℕ) : ℚ) • LinearMap.id (R := ℚ) (int_to_rat_matrix (u * A * v)) - (N : ℚ) • int_to_rat_matrix Z ∈ U := by
  have b := equiv_conj_mul (mod_equiv_refl N B) ratio_le_sum_cross
  rw [mul_one, ← mul_assoc] at b
  obtain ⟨Z, morphism_evaluation_at_points⟩ := division_property_of_embedding (mod_equiv_trans (equiv_conj_mul c (mod_equiv_refl N v)) b)
  exact ⟨Z, by rw [Nat.cast_one, one_smul, LinearMap.id_apply, morphism_evaluation_at_points]; exact hB⟩
theorem lift_2 {u : ℕ → real_matrix g ℤ} (zmod_cast_compatibility : ∀ N N', 0 < N' → N ∣ N' → approx_mod_integer N (u N) (u N')) {N N' : ℕ} (p : 0 < N')
    (d : N ∣ N') {v A C : real_matrix g ℤ} (ratio_le_sum_cross : approx_mod_integer N' (u N' * v) 1) (c : approx_mod_integer N (u N' * A * v) C) :
    approx_mod_integer N (u N * A) (C * u N) := by
  have a := equiv_conj_mul (equiv_conj_mul (mod_equiv_symm (zmod_cast_compatibility N _ p d)) (mod_equiv_refl N A)) (rel_dvd_of_dvd d (commutativity_of_divisibility_product ratio_le_sum_cross))
  rw [mul_one, ← mul_assoc] at a
  exact mod_equiv_trans (mod_equiv_symm a) (equiv_conj_mul c (mod_equiv_symm (zmod_cast_compatibility N _ p d)))
theorem submodule_closure_by_approximation {U : Submodule ℚ (real_matrix g ℚ)} {A : real_matrix g ℚ}
    (h : ∀ N : ℕ, 0 < N → ∃ Z : real_matrix g ℤ, A - (N : ℚ) • int_to_rat_matrix Z ∈ U) : A ∈ U := by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U _).1 fun l hl => ?_
  obtain ⟨F, hF, r, hr⟩ := dual_cleared_by_denominator l
  have k : ∀ N : ℕ, 0 < N → ∃ z : ℤ, (F : ℚ) * l A = N * z := fun N hN => by
    obtain ⟨Z, morphism_evaluation_at_points⟩ := h N hN
    have z := (Submodule.mem_dualAnnihilator l).1 hl _ morphism_evaluation_at_points
    rw [map_sub, map_smul, smul_eq_mul] at z
    exact ⟨_, by rw [← hr Z]; linear_combination (F : ℚ) * z⟩
  obtain ⟨z, hz⟩ := k 1 one_pos
  obtain ⟨w, hw⟩ := k (z.natAbs + 1) (by omega)
  have : z = ((z.natAbs + 1 : ℕ) : ℤ) * w := Int.cast_injective (α := ℚ) (by
    rw [Int.cast_mul, Int.cast_natCast, ← hw, hz, Nat.cast_one, one_mul])
  have z0 : z = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ⟨w, this⟩ (by simp only [Int.natAbs_natCast]; omega)
  rw [z0, Int.cast_zero, mul_zero] at hz
  exact (mul_eq_zero.1 hz).resolve_left (Nat.cast_ne_zero.2 hF.ne')

def commutant_submodule_lie_ideal_classification_and_cocycle (τ : valuation_ring_structure g) : Submodule ℚ (real_matrix g ℚ) where
  carrier := {A | cast_to_complex τ * toR A = toR A * cast_to_complex τ}
  add_mem' := fun {A B} a b => by
    have : toR (A + B) = toR A + toR B := by ext i j; simp [toR]
    simp only [Set.mem_ofPred_eq] at *
    rw [this, mul_add, add_mul, a, b]
  zero_mem' := by
    have : toR (0 : real_matrix g ℚ) = 0 := by ext i j; simp [toR]
    simp [this]
  smul_mem' := fun c A a => by
    have : toR (c • A) = (c : ℝ) • toR A := by ext i j; simp [toR]
    simp only [Set.mem_ofPred_eq] at *
    rw [this, mul_smul_comm, smul_mul_assoc, a]

theorem combined_symplectic_specialization_result (eta2_over_eta3_cubed : automorphism_inverse_symplectic_matrix_quadratic_form_bounds) (c0 : valuation_etale_compatibility) (matrix_divisibility_scaling_result : matrix_divisibility_scaling_matrix_quadratic_form_bounds) : product_ideal_membership_ideal_membership_bounds := by
  rintro g σ τ τ' u mk ⟨-, t, st, ht⟩
  obtain ⟨u', mk', hu'⟩ := (c0 g σ τ τ' u mk).1
  have anticommuting_kernel_product : ∀ A : real_matrix g ℤ, int_to_rat_matrix A ∈ commutant_submodule_lie_ideal_classification_and_cocycle τ → ∃ B, int_to_rat_matrix B ∈ commutant_submodule_lie_ideal_classification_and_cocycle τ' ∧ ∀ N, 0 < N → approx_mod_integer N (u N * A * u' N) B := by
    intro A hA
    obtain ⟨φ, l, hφ⟩ := (eta2_over_eta3_cubed g σ τ τ' u mk).2 _ hA
    obtain ⟨B, rfl, hB⟩ := inverse_limit_construction mk.zmod_cast_compatibility mk.zmod_cast_compatibility (exists_scalar_multiple_condition c0 mk) l
    refine ⟨B, hφ, fun N hN => ?_⟩
    have b := equiv_conj_mul (mod_equiv_refl N B) (hu' N hN).2.1
    rw [mul_one, ← mul_assoc] at b
    exact mod_equiv_trans (equiv_conj_mul (hB N hN) (mod_equiv_refl _ _)) b
  have star_commutes_with_smul : ∀ {D : ℕ} {A : real_matrix g ℚ} {T : real_matrix g ℤ}, int_to_rat_matrix T = (D : ℚ) • A → subring_second_projection_condition A → subring_second_projection_condition T := fun {D A T} e h => by
    have : symplectic_adjoint_linear_map g (int_to_rat_matrix T) = 0 := by rw [e, map_smul, show symplectic_adjoint_linear_map g A = 0 from h, smul_zero]
    exact anti_commutes_with_J_iff_rationalization.1 this
  obtain ⟨D, hD, T, eT⟩ := clear_denominator_for_vector t
  obtain ⟨T', -, c_k_in_T⟩ := anticommuting_kernel_product T (eT ▸ (commutant_submodule_lie_ideal_classification_and_cocycle τ).smul_mem _ (ht t st rfl))
  refine ⟨mk.tgt, int_to_rat_matrix T', ?_, fun A sc_from_ack_two combined_param => ?_⟩
  · refine submodule_closure_by_approximation (U := ⊥) (A := symplectic_adjoint_linear_map g (int_to_rat_matrix T')) fun N hN => ?_
    have := symplectic_adjoint_approximation (equiv_mod_iff_map_eq.1 (c_k_in_T N hN) ▸ approximation_preserves_predicate mk hN (hu' N hN).2.1 (star_commutes_with_smul eT st))
    rwa [Nat.cast_one, one_smul] at this
  · obtain ⟨E, hE, A₀, eA⟩ := clear_denominator_for_vector A
    have h_a0_t_commute : A₀ * T' = T' * A₀ := intEmbed_injective (by rw [int_to_rat_mul, int_to_rat_mul, eA, mul_smul_comm, smul_mul_assoc, combined_param])
    obtain ⟨F, hF, h⟩ := of_target matrix_divisibility_scaling_result {(symplectic_adjoint_linear_map g, ⊥), (single_element (int_to_rat_matrix T), ⊥)} (fun K => u' K * A₀ * u K) (by
      rintro _ (rfl | rfl)
      · exact ⟨1, one_pos, fun K hK => symplectic_adjoint_approximation (approximation_preserves_predicate mk' hK (hu' K hK).1 (star_commutes_with_smul eA sc_from_ack_two))⟩
      · refine ⟨1, one_pos, fun K hK => ?_⟩
        have : approx_mod_integer K (u' K * A₀ * u K * T - T * (u' K * A₀ * u K)) 0 := by
          have e1 := equiv_mod_iff_map_eq.1 (c_k_in_T K hK)
          have e2 := equiv_mod_iff_map_eq.1 (hu' K hK).1
          have phi_preserves_sum_condition := congrArg (fun z => decode_index K (u' K) * decode_index K z * decode_index K (u K)) h_a0_t_commute
          rw [equiv_mod_iff_map_eq]
          simp only [map_mul, map_one, map_sub, map_zero] at *
          have bounded_rational_projection_from_linear_map : ∀ z, decode_index K (u' K) * (decode_index K (u K) * z) = z := fun z => by rw [← mul_assoc, e2, one_mul]
          simp only [← e1, mul_assoc, e2, bounded_rational_projection_from_linear_map, mul_one] at phi_preserves_sum_condition
          simp only [mul_assoc, phi_preserves_sum_condition, sub_self]
        obtain ⟨Z, morphism_evaluation_at_points⟩ := division_property_of_embedding this
        refine ⟨Z, ?_⟩
        rw [int_to_rat_sub, int_to_rat_mul _ T, int_to_rat_mul T] at morphism_evaluation_at_points
        rw [Nat.cast_one, one_smul, commutator_map_eval, morphism_evaluation_at_points, Submodule.mem_bot]
        ext i j; simp [int_to_rat_matrix])
    refine div_scalar_mem_submodule (U := commutant_submodule_lie_ideal_classification_and_cocycle τ') hE (eA ▸ submodule_closure_by_approximation fun N hN => ?_)
    obtain ⟨B, hB, tower_height_base⟩ := h N hN
    have box_power : subring_second_projection_condition (int_to_rat_matrix B) := hB _ (Or.inl rfl)
    have box_scalar_multiple : single_element (int_to_rat_matrix T) (int_to_rat_matrix B) = 0 := hB _ (Or.inr rfl)
    rw [commutator_map_eval, eT, mul_smul_comm, smul_mul_assoc, ← smul_sub] at box_scalar_multiple
    obtain ⟨B', hB', val_ext_adjoin_wit⟩ := anticommuting_kernel_product B (ht _ box_power (sub_eq_zero.1
      ((smul_eq_zero.1 box_scalar_multiple).resolve_left (Nat.cast_ne_zero.2 hD.ne'))))
    have a := equiv_conj_mul (mod_equiv_refl N (u N)) (lift_2 mk'.zmod_cast_compatibility (Nat.mul_pos hF hN) (Dvd.intro_left F rfl)
      (hu' _ (Nat.mul_pos hF hN)).1 tower_height_base)
    have b := equiv_conj_mul (hu' N hN).2.1 (mod_equiv_refl N A₀)
    rw [← mul_assoc, ← mul_assoc] at a
    rw [one_mul] at b
    obtain ⟨Z, morphism_evaluation_at_points⟩ := division_property_of_embedding (mod_equiv_trans (mod_equiv_symm b) (mod_equiv_trans a (val_ext_adjoin_wit N hN)))
    exact ⟨Z, morphism_evaluation_at_points ▸ hB'⟩

end poly_q
end matrix_quadratic_form_bounds
