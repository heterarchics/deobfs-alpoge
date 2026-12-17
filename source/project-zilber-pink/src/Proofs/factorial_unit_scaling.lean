import Proofs.lifting_property_integrality
import Proofs.weight_induction_bounds

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.algebraic_group_decomposition
open Matrix almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.algebraic_group_decomposition
open frobenius_lift_framework (graded_structure)
open differential_order (graded_hopf_algebra_structure spanning_communicator_condition integer_vector_equiv)
variable {N l R : ℕ} {H : graded_structure N l}

theorem weight_preserving_map_implies_relation {K : Type} [Field K] {w : integer_vector_equiv l} {g g' : sq_matrix N K} (s : sub_equiv_inductive H w g g') (δ : graded_hopf_algebra_structure H K) {r : Fin N → Fin N}
    (e : ∀ a, H.wt (r a) = w (H.wt a)) : seminorm_structure H H r g' :=
  have m := s.mon.action_preserves_membership s.inv
  have i : g' * g = 1 := mul_eq_one_comm.1 s.inv
  ⟨δ, s.hm.action_preserves_membership s.inv, fun a p =>
    have z : H.wt (r a) ≠ 0 := fun z => p (w.map_eq_zero_iff.1 ((e a).symm.trans z))
    have c := m.vec_single_of_vanishing z (i := a) (by rw [e, w.symm_apply_apply])
    ⟨z, let ⟨b, f⟩ := differential_order.invertible_matrix_nonzero_column i (r a); not_not.1 (mt (c b) f) ▸ f, c, fun j f => m a j fun u =>
      f (H.one _ _ (by rw [e, u, w.apply_symm_apply]) z).symm⟩,
  fun a j p q => m a j fun u => q (w.symm.map_eq_zero_iff.1 (u.symm.trans p)), fun a k p => by
    have := congrFun₂ i a a
    rwa [mul_apply, Finset.sum_eq_single_of_mem (r a) (Finset.mem_univ _) fun c _ u => by rw [s.mon.vec_single_of_vanishing (by simp [p]) (e a) c u, mul_zero],
      s.p_adic_norm_formula _ a k p (e a), mul_one, one_apply_eq] at this⟩
theorem commutation_extends_to_A (σ : Std H) (s : Sc R H.L) (h : 99 ≤ R) {w : integer_vector_equiv l} (d : ∀ b, ∃ a, H.wt a = w (H.wt b)) (c : ℕ) (e : structure_equiv_lift R 6 ≤ c) : ∃ δ δ' : sq_matrix N ℤ,
    (∃ (k : Type) (_ : Field k), IsUnit (c.factorial : k) ∧ ∃ g g' : sq_matrix N k, sub_equiv_inductive H w g g') →
      ∀ (A : Type) [CommRing A] (r : A), c.factorial * r = 1 → sub_equiv_inductive H w (scaled_matrix r δ) (scaled_matrix r δ') := by
  choose r hr using d
  obtain ⟨D', δ', bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := den σ s s h r
  have slice_height_bound : 5 * R + 9 ≤ R ^ 5 := le_trans (by nlinarith) (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ 5))
  obtain ⟨D, hD⟩ : ∃ D, D = (transpose_relation H.L ℤ).det * D' := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (transpose_relation H.L ℤ).adjugate * (δ'ᵀ * transpose_relation H.L ℤ) := ⟨_, rfl⟩
  have a1 : compatible_homomorphism_data R (2 * R ^ 5) D := hD ▸ ((determinant_height_bound_factorial_bound_arithmetic_structure h s.1 s.transpose_relation).mul bound_iterated).le h
  have a2 : ∀ a b, compatible_homomorphism_data R (2 * R ^ 5) (δ a b) := fun a b => hδ ▸ (matrix_product_entry_bound_factorial_bound_arithmetic_structure s.1 (fun i j => by
    rw [adjugate_apply]
    refine determinant_height_bound_factorial_bound_arithmetic_structure (d := 4) h s.1 fun a b => ?_
    rw [updateRow_apply, Pi.single_apply]
    split_ifs
    exacts [bounded_one_factorial_bound_arithmetic_structure h, bounded_zero_factorial_bound_arithmetic_structure, s.transpose_relation a b]) (matrix_product_entry_bound_factorial_bound_arithmetic_structure (A := δ'ᵀ) s.1 (fun i j => k_leq_R_bound j i) s.transpose_relation) a b).le h
  replace bound_iterated : compatible_homomorphism_data R (2 * R ^ 5) D' := bound_iterated.le h
  refine ⟨((c.factorial : ℤ) / D) • δ, ((c.factorial : ℤ) / D') • δ', fun ⟨k, _, u, g, g', q⟩ A _ x hx => ?_⟩
  have γ := (factorial_sufficient_conditions σ s h ((iterated_bound_succ h (by omega)).trans e) k u).2.1
  obtain ⟨abs_le_one_cases, main_result_step_three⟩ := card_le_two_pow_T k g' (weight_preserving_map_implies_relation q γ hr)
  have c1 : (D : k) ≠ 0 := by rw [hD, Int.cast_mul, ← det_ring_hom_coe_int]; exact mul_ne_zero γ.transpose_relation.ne_zero abs_le_one_cases
  have c2 : δ.map (Int.cast : ℤ → k) = (D : k) • g := by
    have t : g'ᵀ * transpose_relation H.L k = transpose_relation H.L k * g := by
      conv_lhs => rw [← q.hm.transpose_relation q.inv, ← mul_assoc, ← mul_assoc, ← transpose_mul, q.inv, transpose_one, one_mul]
    change (Int.castRingHom k).mapMatrix δ = _
    rw [hδ, hD, map_mul, map_mul, RingHom.map_adjugate, show (Int.castRingHom k).mapMatrix (transpose_relation H.L ℤ) = transpose_relation H.L k from
      Matrix.ext fun _ _ => by simp [transpose_relation], show (Int.castRingHom k).mapMatrix δ'ᵀ = (D' : k) • g'ᵀ from congrArg transpose main_result_step_three,
      smul_mul_assoc, t, mul_smul_comm, ← mul_assoc, adjugate_mul, smul_mul_assoc, one_mul, smul_smul, Int.cast_mul, det_ring_hom_coe_int, mul_comm]
  have exists_linear_dependence_approximation : 4 * R ^ 5 + 9 ≤ R ^ 6 := by have := Nat.le_self_pow (n := 5) (by omega) R; rw [pow_succ R 5]; nlinarith
  have z : ∀ {x y : ℤ}, compatible_homomorphism_data R (4 * R ^ 5 + 8) x → compatible_homomorphism_data R (4 * R ^ 5 + 8) y → (x : k) = y → x = y := fun a b f => sub_eq_zero.1 (by_contra fun o =>
    (is_unit_mod_p_adic u o (((a.sub_2 h b).iterated_power_tower_bounded_height_finiteness h exists_linear_dependence_approximation).trans e)).ne_zero (by rw [Int.cast_sub, f, sub_self]))
  have i : ∀ D : ℤ, compatible_homomorphism_data R (2 * R ^ 5) D → (D : k) ≠ 0 → ∀ δ : sq_matrix N ℤ, ∃ y : A, y * D = 1 ∧ scaled_matrix x (((c.factorial : ℤ) / D) • δ) = scaled_matrix y δ := fun D a b δ =>
    ⟨x * ((c.factorial : ℤ) / D : ℤ), by
      rw [mul_assoc, ← Int.cast_mul, Int.ediv_mul_cancel (Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial
        (Int.natAbs_pos.2 fun o => b (by rw [o, Int.cast_zero])) ((a.iterated_power_tower_bounded_height_finiteness h (by omega)).trans e)))), Int.cast_natCast, mul_comm, hx],
      Matrix.ext fun i j => by simp only [scaled_matrix, Matrix.smul_apply, map_apply, smul_eq_mul, Int.cast_mul, mul_assoc]⟩
  obtain ⟨y, one_le_y_x, y2⟩ := i D a1 c1 δ
  obtain ⟨y', h_zero_set_cover, def_delta_weighted_term⟩ := i D' bound_iterated abs_le_one_cases δ'
  have en : ∀ a b, (δ a b : k) = D * g a b := congrFun₂ c2
  have en' : ∀ a b, (δ' a b : k) = D' * g' a b := congrFun₂ main_result_step_three
  rw [y2, def_delta_weighted_term]
  refine ⟨Matrix.ext fun a b => ?_, of_commute_condition fun j => Matrix.ext fun a b => ?_, fun a b f => ?_, fun a b j p f => ?_⟩
  · have := congrArg (Int.cast : ℤ → A) (z ((matrix_product_entry_bound_factorial_bound_arithmetic_structure s.1 a2 k_leq_R_bound a b).le h) (((a1.mul bound_iterated).mul (e := 0) (y := if a = b then 1 else 0) (by
      split_ifs; exacts [bounded_one_factorial_bound_arithmetic_structure h, bounded_zero_factorial_bound_arithmetic_structure])).le h) (by
        have := congrFun₂ q.inv a b
        simp only [mul_apply, one_apply] at this ⊢
        push_cast
        rw [← this, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [en, en', mul_mul_mul_comm]))
    rw [scaled_matrix, scaled_matrix, smul_mul_smul_comm]
    simp only [Matrix.smul_apply, mul_apply, map_apply, one_apply, smul_eq_mul] at this ⊢
    push_cast at this
    rw [this, ← mul_assoc, mul_mul_mul_comm, one_le_y_x, h_zero_set_cover, one_mul, one_mul]
  · have := congrArg (Int.cast : ℤ → A) (z ((a1.mul (matrix_product_entry_bound_factorial_bound_arithmetic_structure s.1 a2 (s.c j) a b)).le h) ((matrix_product_entry_bound_factorial_bound_arithmetic_structure (A := of fun a i => ∑ t, δ t j * H.L.c t a i) s.1
      (fun a i => matrix_times_vector_as_linear_combination (by simpa using s.1) fun t => (a2 t j).mul (s.c t a i)) a2 a b).le h) (by
        have := congrFun₂ (q.hm (Pi.single j 1)) a b
        rw [ad_single_basis_image] at this
        simp only [ad, mul_apply, map_apply, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mulVec_single_one, col_apply] at this ⊢
        push_cast
        simp only [en, mul_assoc, mul_left_comm _ (D : k), ← Finset.mul_sum, this]))
    rw [ad_single_basis_image]
    simp only [scaled_matrix, ad, mul_apply, map_apply, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mulVec_single_one, col_apply] at this ⊢
    push_cast at this
    simp only [mul_assoc, mul_left_comm _ y, ← Finset.mul_sum, ← this]
    rw [← mul_assoc y D, one_le_y_x, one_mul]
  · simp [scaled_matrix, z ((a2 a b).le h) bounded_zero_factorial_bound_arithmetic_structure (by rw [en, q.mon a b f, mul_zero, Int.cast_zero])]
  · simpa [scaled_matrix, z ((a2 a b).le h) (a1.le h) (by rw [en, q.p_adic_norm_formula a b j p f, mul_one])] using one_le_y_x
theorem exists_factorial_unit_implies_properties (σ : Std H) (s : Sc R H.L) (h : 99 ≤ R) : ∃ c ≤ structure_equiv_lift R 7, 0 < c ∧ ∀ (A : Type) [CommRing A], IsUnit (c.factorial : A) →
    unit_separated_ring H A ∧ graded_hopf_algebra_structure H A ∧ isomorphism_data_affine_map_intertwining H A ∧ bounded_commuting_family H A := ⟨_, le_rfl, Nat.pow_pos (by omega), fun A _ u =>
  let ⟨a, b, c⟩ := factorial_sufficient_conditions σ s h (iterated_bound_succ h (by omega)) A u
  ⟨a, b, c, fun k i φ _ t t' q => let ⟨_, _, e⟩ := commutation_extends_to_A σ s h (weight_surjectivity_from_inverse q.mon q.inv) _ (iterated_bound_succ h (by omega : 6 ≤ 7))
    ⟨_, _, e ⟨k, i, map_natCast φ _ ▸ u.map φ, t, t', q⟩ A _ u.exists_right_inv.choose_spec⟩⟩⟩

end fast_growing_bounds_algebraic.algebraic_group_decomposition
