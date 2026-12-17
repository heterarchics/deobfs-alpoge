import Proofs.lie_subalgebra_rational_maps
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.G
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (coord_is_special conjugate_by_gamma_group_action_analytic_solution)
open matrix_quadratic_form_bounds.number_theoretic_transfer (shift_le_out p_adic_valuation_bound_spectral_decomposition_core compatible_family_truncated_gauge_approximation kronecker_conjugation_matrix commutator_kronecker int_to_real_matrix span_of_integer_set diophantine_approx_class conjugated_representation map_submodule_by_linear fraction_ring_embedding sub_module_closure_inductive)
open matrix_quadratic_form_bounds.number_theoretic_transfer.G hiding pair_well_formed index_type_constructor
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem exists_power_bound (C k : ℕ) : ∃ c : ℕ, ∀ N : ℕ, C * (N + 2) ^ k ≤ (N + 2) ^ c := ⟨C + k, fun N => by
  rw [pow_add]; exact Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le⟩
theorem matrix_bounded_iff_entrywise {m n : Type} {x : Matrix m n ℤ} {N : ℕ} : shift_le_out (N : ℝ) x ↔ ∀ i j, |x i j| ≤ N := by
  simp only [shift_le_out, Int.norm_eq_abs]; norm_cast
theorem row {R : Type} [CommRing R] (A : matrix_over g ℤ) (x : fin_g_coproduct g × fin_g_coproduct g → R) (p : fin_g_coproduct g × fin_g_coproduct g) :
    ∑ k, ((commutator_kronecker A p k : ℤ) : R) * x k = (A.map (Int.cast : ℤ → R) * number_theoretic_transfer.G.pair_well_formed x - number_theoretic_transfer.G.pair_well_formed x * A.map (Int.cast : ℤ → R)) p.1 p.2 := by
  rw [← lin_map_commutator, ← show (commutator_kronecker A).map (Int.cast : ℤ → R) = commutator_kronecker (A.map (Int.cast : ℤ → R)) from polar_map_commutes (Int.castRingHom R) A]; rfl
theorem inf_sup_bound_Q {R : Type} [CommRing R] (A : matrix_over g ℤ) (x : fin_g_coproduct g × fin_g_coproduct g → R) :
    ∑ k : fin_g_coproduct g × fin_g_coproduct g, ((A k.2 k.1 : ℤ) : R) * x k = (A.map (Int.cast : ℤ → R) * number_theoretic_transfer.G.pair_well_formed x).trace := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]; rfl
theorem trace_bound_for_idempotent_commuting (l1 : inverse_sq_list) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) {ε φ : matrix_over g ℝ} {b : ℝ} (e1 : ε * ε = ε)
    (e2 : εᵀ * J (Fin g) ℝ = J (Fin g) ℝ * ε) (c1 : ε * cast_to_complex τ = cast_to_complex τ * ε) (c2 : φ * cast_to_complex τ = cast_to_complex τ * φ) (hb : shift_le_out b φ) :
    2 * |(φ * ε).trace| ≤ Fintype.card (fin_g_coproduct g) + Fintype.card (fin_g_coproduct g) * (Fintype.card (fin_g_coproduct g) * (b * b)) := by
  have t1 : ∀ y, (εᵀ * J (Fin g) ℝ * y * J (Fin g) ℝ).trace = -(y * ε).trace := fun y => by
    rw [e2, mul_assoc (J (Fin g) ℝ) ε y, trace_conjugation_by_J, trace_mul_comm]
  have t2 : ∀ y, (yᵀ * J (Fin g) ℝ * ε * J (Fin g) ℝ).trace = -(y * ε).trace := fun y => by
    rw [mul_assoc yᵀ, ← e2, ← mul_assoc, mul_assoc, J_squared, ← transpose_mul, mul_neg, mul_one, trace_neg,
      trace_transpose, trace_mul_comm]
  have a := (trace_inequality_for_commuting_element l1 hτ (z := ε + φ) (by rw [add_mul, mul_add, c1, c2])).1
  have b' := (trace_inequality_for_commuting_element l1 hτ (z := ε - φ) (by rw [sub_mul, mul_sub, c1, c2])).1
  have c := (trace_inequality_for_commuting_element l1 hτ (z := ε - 1) (by rw [sub_mul, mul_sub, c1, one_mul, mul_one])).1
  simp only [transpose_add, transpose_sub, add_mul, mul_add, sub_mul, mul_sub, trace_add, trace_sub, t1, t2, e1] at a b' c
  simp only [transpose_one, one_mul, mul_one, J_squared, trace_neg, trace_one] at c
  have d := abs_le.1 (bounded_matrix_trace_bound (mul_closed_in (right_J_mul_preserves_property (entrywise_bound_transpose_group_action_estimates hb)) (right_J_mul_preserves_property hb)))
  rw [← mul_assoc _ φ] at d
  cases abs_cases (φ * ε).trace <;> linarith [d.1]

theorem existence_of_integer_scaling_for_idempotent (l1 : inverse_sq_list) (bounded_integer_linear_systems_result : bounded_integer_linear_systems) (g : ℕ) : ∃ c : ℕ, ∀ (𝔥 : Lie g) τ (N : ℕ) (ε : matrix_over g ℚ), matrix_quadratic_form_bounds.good_sequence_properties 𝔥 τ →
    bounded_rational_submodule 𝔥.toSubmodule N → ε * ε = ε → εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε → (∀ A ∈ 𝔥, A * ε = ε * A) →
    (∀ φ : matrix_over g ℚ, (∀ A ∈ 𝔥, A * φ = φ * A) → φ * ε = ε * φ) → ∃ (q : ℕ) (e : matrix_over g ℤ), 0 < q ∧ q ≤ (N + 2) ^ c ∧
      shift_le_out ((N + 2) ^ c : ℕ) e ∧ omega_is_good e = (q : ℚ) • ε := by
  obtain ⟨c₁, bounded_integer_linear_systems_result⟩ := bounded_integer_linear_systems_result (fin_g_coproduct g × fin_g_coproduct g)
  set n := Fintype.card (fin_g_coproduct g)
  obtain ⟨c₂, h2⟩ := exists_power_bound (n + n * n + 4) (2 * (2 * c₁ + 2))
  refine ⟨c₂ * c₁, fun 𝔥 τ N ε ad sp e1 e2 g_inverse_lipschitz eventually_property_c_at_top => ?_⟩
  let ι := {A : matrix_over g ℤ // shift_le_out N A ∧ omega_is_good A ∈ 𝔥} × (fin_g_coproduct g × fin_g_coproduct g)
  have cm : ∀ X : matrix_over g ℚ, (∀ i : ι, (omega_is_good i.1.1 * X - X * omega_is_good i.1.1) i.2.1 i.2.2 = 0) → ∀ A ∈ 𝔥, A * X = X * A :=
    fun X h A hA => sub_eq_zero.1 ((Submodule.span_le (p := LinearMap.ker (LinearMap.mulRight ℚ X - LinearMap.mulLeft ℚ X))).2
      (by rintro _ ⟨a, B, b, rfl⟩; exact Matrix.ext fun i j => h (⟨B, matrix_bounded_iff_entrywise.2 b, a⟩, (i, j))) (sp hA))
  have vec_to_int : ∀ X : matrix_over g ℚ, (∀ A ∈ 𝔥, A * X = X * A) → matrix_map_K_to_C ℝ X * cast_to_complex τ = cast_to_complex τ * matrix_map_K_to_C ℝ X := fun X h =>
    sub_eq_zero.1 (ad_L_bracket_in_submodule (U := ⊥) (fun A hA => by
      change matrix_map_K_to_C ℝ X * matrix_map_K_to_C ℝ A - matrix_map_K_to_C ℝ A * matrix_map_K_to_C ℝ X = 0
      rw [← matrix_cast_mul, ← matrix_cast_mul, h A hA, sub_self]) _ ad.2.2)
  have bound_iterated : ∀ (i : ι) k, |commutator_kronecker i.1.1 i.2 k| ≤ (2 * N : ℕ) := fun i k =>
    matrix_bounded_iff_entrywise.1 (by push_cast; exact entrywise_bound_triangle_ineq i.1.2.1) _ _
  set P := (N + 2) ^ (2 * c₁ + 2) with hP
  have p1 : 2 * N + 2 ≤ (N + 2) ^ 2 := by nlinarith
  have p2 : (2 * N + 2) ^ c₁ ≤ P := by
    rw [hP, pow_add, pow_mul]
    exact (Nat.pow_le_pow_left p1 _).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have two_pow_le_ack_three : 2 * N + 2 ≤ P := p1.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have pow_four_le_two_pow : n + n * (n * (P * P)) + P + 2 ≤ (N + 2) ^ c₂ := by
    have := h2 N
    rw [mul_comm 2, pow_mul, ← hP] at this
    have ad_H_is_diagonalizable : P ≤ P * P := Nat.le_mul_self P
    nlinarith [Nat.mul_le_mul_left n (show 1 ≤ P * P by omega)]
  let ι' := {φ : matrix_over g ℤ // shift_le_out P φ ∧ ∀ A ∈ 𝔥, A * omega_is_good φ = omega_is_good φ * A}
  have A_succ2_E1 : matrix_map_K_to_C ℝ ε * matrix_map_K_to_C ℝ ε = matrix_map_K_to_C ℝ ε := by rw [← matrix_cast_mul, e1]
  have ex : ∀ φ : ι', ∃ y : ℤ, (y : ℝ) = (φ.1.map (Int.cast : ℤ → ℝ) * matrix_map_K_to_C ℝ ε).trace := fun φ =>
    rational_to_real_matrix_lie_algebra.integer_trace_rational φ.1 (matrix_map_K_to_C ℝ ε) (omega_is_good φ.1 * ε).trace (by
      rw [← toR_jacobian_eq]; change _ * (matrix_map_K_to_C ℝ _ * _) = matrix_map_K_to_C ℝ _ * _
      rw [← matrix_cast_mul, ← matrix_cast_mul, ← mul_assoc, ← eventually_property_c_at_top _ φ.2.2, mul_assoc, e1]) (by rw [← trace_commutes_with_base_change, matrix_cast_mul, ← toR_jacobian_eq]; rfl)
  choose y hy using ex
  obtain ⟨q, z, q_bracket_bound, pm_identity, ev_negation_identity, four_arg_typed_product⟩ := (bounded_integer_linear_systems_result (ι ⊕ ι') (n + n * (n * (P * P)) + P)
    (Sum.elim (fun i => commutator_kronecker i.1.1 i.2) fun φ k => φ.1 k.2 k.1) (Sum.elim 0 y) (by
      rintro (i | φ)
      · exact ⟨by simp; positivity, fun k => (bound_iterated i k).trans (by exact_mod_cast (by omega))⟩
      · refine ⟨?_, fun k => (matrix_bounded_iff_entrywise.1 φ.2.1 _ _).trans (by exact_mod_cast (by omega))⟩
        have := trace_bound_for_idempotent_commuting l1 ad.1 A_succ2_E1 (by rw [← map_all_ones_matrix, ← matrix_cast_mul, ← e2, matrix_cast_mul]; rfl) (vec_to_int ε g_inverse_lipschitz)
          (toR_jacobian_eq φ.1 ▸ vec_to_int _ φ.2.2) (entrywise_bound_int_cast_iff.2 φ.2.1)
        rw [← hy] at this
        have k : 2 * |y φ| ≤ n + n * (n * (P * P)) := by exact_mod_cast this
        have := abs_nonneg (y φ)
        change |y φ| ≤ _
        push_cast; linarith [Int.natCast_nonneg P])).2 ⟨orbit_embedding (matrix_map_K_to_C ℝ ε), by
      rintro (i | φ)
      · refine (row i.1.1 _ i.2).trans ?_
        rw [← toR_jacobian_eq]; change (matrix_map_K_to_C ℝ (omega_is_good i.1.1) * matrix_map_K_to_C ℝ ε - matrix_map_K_to_C ℝ ε * matrix_map_K_to_C ℝ (omega_is_good i.1.1)) _ _ = _
        rw [← matrix_cast_mul, ← matrix_cast_mul, g_inverse_lipschitz _ i.1.2.2]; simp
      · exact (inf_sup_bound_Q φ.1 _).trans (hy φ).symm⟩
  have cast_vec_int_to_rat : ∀ z : fin_g_coproduct g × fin_g_coproduct g → ℤ, (∀ i : ι, ∑ k, commutator_kronecker i.1.1 i.2 k * z k = 0) →
      ∀ A ∈ 𝔥, A * omega_is_good (number_theoretic_transfer.G.pair_well_formed z) = omega_is_good (number_theoretic_transfer.G.pair_well_formed z) * A := fun z h => cm _ fun i =>
    (row i.1.1 (fun k => (z k : ℚ)) i.2).symm.trans (by exact_mod_cast h i)
  have le : (n + n * (n * (P * P)) + P + 2) ^ c₁ ≤ (N + 2) ^ (c₂ * c₁) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left pow_four_le_two_pow _
  refine ⟨q, number_theoretic_transfer.G.pair_well_formed z, q_bracket_bound, pm_identity.trans le, matrix_bounded_iff_entrywise.2 fun i j => (ev_negation_identity (i, j)).trans (by exact_mod_cast le), sub_eq_zero.1 ?_⟩
  have d1 : ∀ A ∈ 𝔥, A * (omega_is_good (number_theoretic_transfer.G.pair_well_formed z) - (q : ℚ) • ε) = (omega_is_good (number_theoretic_transfer.G.pair_well_formed z) - (q : ℚ) • ε) * A := fun A hA => by
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, g_inverse_lipschitz A hA, cast_vec_int_to_rat z (fun i => by simpa using four_arg_typed_product (.inl i)) A hA]
  have d2 : ∀ φ : ι', (omega_is_good φ.1 * (omega_is_good (number_theoretic_transfer.G.pair_well_formed z) - (q : ℚ) • ε)).trace = 0 := fun φ => by
    have matrix_right_inverse : (omega_is_good φ.1 * omega_is_good (number_theoretic_transfer.G.pair_well_formed z)).trace = q * y φ :=
      (inf_sup_bound_Q φ.1 fun k => (z k : ℚ)).symm.trans (by exact_mod_cast four_arg_typed_product (.inr φ))
    have matrix_left_inverse : (omega_is_good φ.1 * ε).trace = y φ := Rat.cast_injective (α := ℝ) (by
      rw [← trace_commutes_with_base_change, matrix_cast_mul, Rat.cast_intCast, hy, ← toR_jacobian_eq]; rfl)
    rw [mul_sub, mul_smul_comm, trace_sub, trace_smul, matrix_right_inverse, matrix_left_inverse, smul_eq_mul, sub_self]
  generalize omega_is_good (number_theoretic_transfer.G.pair_well_formed z) - (q : ℚ) • ε = δ at *
  let f : (fin_g_coproduct g × fin_g_coproduct g → ℚ) →ₗ[ℚ] ℚ := traceLinearMap _ ℚ ℚ ∘ₗ LinearMap.mulRight ℚ δ ∘ₗ
    ⟨⟨number_theoretic_transfer.G.pair_well_formed, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have d3 : (J (Fin g) ℚ * δᵀ * J (Fin g) ℚ * δ).trace = 0 := (Submodule.span_le (p := LinearMap.ker f)).2
    (by rintro _ ⟨w, w_of_EE_identity, w_of_WEx_identity, rfl⟩
        exact d2 ⟨number_theoretic_transfer.G.pair_well_formed w, matrix_bounded_iff_entrywise.2 fun i j => (w_of_EE_identity (i, j)).trans (by exact_mod_cast p2), cast_vec_int_to_rat w w_of_WEx_identity⟩)
    ((bounded_integer_linear_systems_result ι (2 * N) (fun i => commutator_kronecker i.1.1 i.2) 0 fun i => ⟨by simp, bound_iterated i⟩).1 (orbit_embedding (J (Fin g) ℚ * δᵀ * J (Fin g) ℚ)) fun i => by
      refine (row i.1.1 _ i.2).trans ?_
      have s := ad.2.1 _ i.1.2.2
      have k := congrArg transpose (d1 _ i.1.2.2)
      have left_kernel_of_one_minus_eps := J_squared (Fin g) ℚ
      rw [transpose_mul, transpose_mul] at k
      unfold anti_commutes_with_J at s
      change (omega_is_good i.1.1 * (J (Fin g) ℚ * δᵀ * J (Fin g) ℚ) - J (Fin g) ℚ * δᵀ * J (Fin g) ℚ * omega_is_good i.1.1) _ _ = 0
      generalize omega_is_good i.1.1 = A at *
      generalize J (Fin g) ℚ = j at *
      rw [show A * (j * δᵀ * j) - j * δᵀ * j * A = 0 by
        linear_combination (norm := noncomm_ring) j * k * j - j * δᵀ * s - j * s * j * δᵀ * j + left_kernel_of_one_minus_eps * A * j * δᵀ * j
          + j * Aᵀ * left_kernel_of_one_minus_eps * δᵀ * j]
      rfl)
  refine map_injective_matrix (K := ℝ) (((trace_inequality_for_commuting_element l1 ad.1 (vec_to_int δ d1)).2 ?_).trans map_zero_matrix.symm)
  have := trace_commutes_with_base_change (K := ℝ) (J (Fin g) ℚ * δᵀ * J (Fin g) ℚ * δ)
  rw [d3, matrix_cast_mul, matrix_cast_mul, matrix_cast_mul, map_all_ones_matrix, Rat.cast_zero] at this
  rw [trace_mul_comm, ← mul_assoc, ← mul_assoc]; exact this

end theta_series_lie_algebra.height_bounds_and_theta_series_approximation.G
