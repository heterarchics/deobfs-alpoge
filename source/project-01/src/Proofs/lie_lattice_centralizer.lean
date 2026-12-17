import Proofs.lie_lattice_integer_mod

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.matrix_bound_from_data.T
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def endomorphism_subring (τ : valuation_ring_structure g) : Submodule ℚ (real_matrix g ℚ) where
  carrier := {x | cast_to_complex τ * toR x = toR x * cast_to_complex τ}
  add_mem' {a b} (ha : _ = _) (hb : _ = _) := show _ = _ by rw [toR_add, mul_add, add_mul, ha, hb]
  zero_mem' := by simp [toR]
  smul_mem' c x (hx : _ = _) := show _ = _ by rw [toR_smul, mul_smul_comm, smul_mul_assoc, hx]

theorem approx_mul_inv (γ : multiplicative_submultiplicative g) : γ⁻¹.1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)

theorem norm_inv_unit (γ : multiplicative_submultiplicative g) : int_to_rat_matrix γ⁻¹.1 = (int_to_rat_matrix γ.1)⁻¹ :=
  (inv_eq_left_inv (by rw [← int_to_rat_mul, approx_mul_inv, ring_hom_one_matrix_quadratic_form_bounds_2])).symm

theorem divisibility_scale_down {N e : ℕ} {A B : real_matrix g ℤ} (h : approx_mod_integer (e * N) A B) : approx_mod_integer N A B := fun i j =>
  (Int.natCast_dvd_natCast.2 (Dvd.intro_left e rfl)).trans (h i j)

theorem growth_estimate (h : automorphism_inverse_symplectic_matrix_quadratic_form_bounds) {σ} {τ τ' : valuation_ring_structure g} {u} (m : is_Galois_equivariant_pair σ τ τ' u) {φ : real_matrix g ℤ} (hφ : int_to_rat_matrix φ ∈ endomorphism_subring τ) :
    ∃ ψ, int_to_rat_matrix ψ ∈ endomorphism_subring τ' ∧ ∀ N, 0 < N → approx_mod_integer N (u N * φ) (ψ * u N) := by
  obtain ⟨⟨u', -, hu⟩, h2⟩ := h g σ τ τ' u m
  obtain ⟨φ', ⟨D, A, B, hD, e1, e2, c⟩, h3⟩ := h2 _ hφ
  obtain rfl : A = (D : ℤ) • φ := intEmbed_injective (by rw [int_to_rat_smul, e1, Int.cast_natCast])
  obtain ⟨ψ, rfl⟩ := (zmod_matrix_zero_iff_divisible (N := D) (A := B)).1 (by
    have h1 := equiv_mod_iff_map_eq.1 (hu D hD)
    have h2 := equiv_mod_iff_map_eq.1 (c D hD)
    rw [map_mul, map_one] at h1
    rw [map_mul, map_mul, zmod_matrix_zero_iff_divisible.2 ⟨φ, rfl⟩, mul_zero] at h2
    rw [← mul_one (subgroup_map D B), ← mul_eq_one_comm.1 h1, ← mul_assoc, ← h2, zero_mul])
  rw [int_to_rat_smul, Int.cast_natCast] at e2
  obtain rfl := smul_right_injective _ (show (D : ℚ) ≠ 0 from Nat.cast_ne_zero.2 hD.ne') e2
  refine ⟨ψ, h3, fun N hN => equiv_mod_iff_map_eq.2 ?_⟩
  have hp := Nat.mul_pos hD hN
  rw [map_mul, map_mul, equiv_mod_iff_map_eq.1 (m.zmod_cast_compatibility N _ hp (Dvd.intro_left D rfl)), ← map_mul, ← map_mul]
  refine equiv_mod_iff_map_eq.1 fun i j => (mul_dvd_mul_iff_left (Int.natCast_ne_zero.2 hD.ne')).1 ?_
  have := c _ hp i j
  rwa [mul_smul_comm, smul_mul_assoc, ← smul_sub, Nat.cast_mul] at this

theorem of_target (h3 : pade_approximation_main) (var_index_eq : bilinear_form_shift_operator.kernel_sub) (𝔫 : Lie g) (t : real_matrix g ℤ) : ∃ e : ℕ, 0 < e ∧ ∀ N A, int_to_rat_matrix A ∈ 𝔫 →
    approx_mod_integer (e * N) (t * A) (A * t) → ∃ A₀, int_to_rat_matrix A₀ ∈ 𝔫 ∧ A₀ * t = t * A₀ ∧ approx_mod_integer N A A₀ := by
  classical
  obtain ⟨S, hS⟩ := ((h3 g).1 𝔫.toSubmodule).2
  choose m B hm hB using loc_scale (g := g)
  have nat_index_eq : ∀ A, int_to_rat_matrix A ∈ 𝔫 ↔ ∀ b ∈ S, (B b * A).trace = 0 := fun A => (hS _).trans (forall₂_congr
    fun b _ => by
      rw [← Int.cast_eq_zero (α := ℚ), ← int_to_rat_trace_commutes, int_to_rat_mul, hB, smul_mul_assoc, trace_smul,
        smul_eq_zero_iff_right (hm b)])
  have pair_two_eq_add : ∀ (A : real_matrix g ℤ) i j, ((single j i 1 * t - t * single j i 1) * A).trace =
      (t * A - A * t) i j := fun A i j => by rw [trace_jacobi_identity, trace_single_mul, one_smul]
  obtain ⟨e, he, H⟩ := (var_index_eq (fin_g_coproduct g)).1 (S.image B ∪ Finset.univ.image fun p : fin_g_coproduct g × fin_g_coproduct g =>
    single p.2 p.1 1 * t - t * single p.2 p.1 1)
  simp only [Finset.forall_mem_union, Finset.forall_mem_image, pair_two_eq_add] at H
  refine ⟨e, he, fun N A hA c => ?_⟩
  obtain ⟨A₀, ⟨h1, h2⟩, h3⟩ := H N A ⟨fun b hb => (nat_index_eq A).1 hA b hb ▸ dvd_zero _,
    fun p _ => Nat.cast_mul (α := ℤ) e N ▸ c p.1 p.2⟩
  exact ⟨A₀, (nat_index_eq A₀).2 h1, (sub_eq_zero.1 (Matrix.ext fun i j =>
    h2 (Finset.mem_univ (i, j)))).symm, h3⟩

theorem two_nat_definable (h2 : inductive_hypothesis) (h3 : pade_approximation_main) (h5 : gram_matrix_determinant) (eval_sum_result : field_descent_valuation) (h12 : axiom_equivariance) (eta2_over_eta3_cubed : automorphism_inverse_symplectic_matrix_quadratic_form_bounds) (conjugate_clm : lie_lattice_transfer_property_matrix_quadratic_form_bounds)
    (var_index_eq : bilinear_form_shift_operator.kernel_sub) (nat_index_eq : threshold_at_least_one_diophantine_approximation) : iterated_tower_bounds := fun g σ τ τ₁ u 𝔫 t X m h dX hw p => by
  obtain ⟨exponential_size_witness, h', c0, hr, -, -, c1⟩ := (conjugate_clm g σ τ τ u m).2 𝔫 h
  obtain ⟨τ₁', hw', v, m₁, c2⟩ := c1 τ₁ hw
  have matrix_divisibility_implies_subspace_preservation : permutation_agreement_data v (succ_from_bound 𝔫) (succ_from_bound exponential_size_witness) := fun N hN A hA => by
    obtain ⟨γ, -, e1, e2⟩ := c2 N hN
    obtain ⟨B, hB, phi_preserves_sum_condition⟩ := c0 N hN A hA
    obtain ⟨a1, -, a2⟩ := h12 g _ ((h2 g).2.1 γ).1
    obtain ⟨𝔩, a3⟩ := a1 exponential_size_witness
    obtain ⟨-, a_le_t_minus_invR_times_J_with_Q, -, iterated_double_bound_ackermann_five, -⟩ := (a2 _ _ a3).2.2 τ m.src
    refine ⟨γ.1 * B * γ⁻¹.1, ((eval_sum_result g 𝔩 _).2 (a_le_t_minus_invR_times_J_with_Q h')).2.2 exponential_size_witness τ h'.1 (by
      rw [← iterated_double_bound_ackermann_five, ← funext ((h2 g).1 γ.1), e1]) (by
        rw [int_to_rat_mul, int_to_rat_mul, norm_inv_unit]; exact (a3 _).1 hB), equiv_mod_iff_map_eq.2 ?_⟩
    rw [map_mul, map_mul _ _ (v N), equiv_mod_iff_map_eq.1 e2, ← map_mul _ _ (γ.1 * u N), mul_assoc _ γ⁻¹.1,
      ← mul_assoc γ⁻¹.1, approx_mul_inv, one_mul, mul_assoc γ.1, map_mul, map_mul _ γ.1, ← equiv_mod_iff_map_eq.1 phi_preserves_sum_condition,
      map_mul, mul_assoc]
  obtain ⟨v', -, ratio_le_sum_cross⟩ := (eta2_over_eta3_cubed g σ τ₁ τ₁' v m₁).1
  obtain ⟨four_element_fin_vector, shifted_cl_index⟩ := nat_index_eq g v v' 𝔫 exponential_size_witness ratio_le_sum_cross matrix_divisibility_implies_subspace_preservation hr
  obtain ⟨D, hD⟩ := (h5 g exponential_size_witness τ h'.1).2.2.1
  obtain ⟨t', -, main_result_104⟩ := growth_estimate eta2_over_eta3_cubed m₁ (p.2 _ p.1 rfl)
  have choice_I2_lower_bound : ∀ N, 0 < N → subgroup_map N (v' N) * subgroup_map N (v N) = 1 := fun N hN => by
    rw [← map_mul, equiv_mod_iff_map_eq.1 (ratio_le_sum_cross N hN), map_one]
  have choice_alpha_exponential_bound := fun N hN => mul_eq_one_comm.1 (choice_I2_lower_bound N hN)
  have main_classification_result := fun N hN => equiv_mod_iff_map_eq.1 (main_result_104 N hN)
  simp only [map_mul] at main_classification_result
  refine ⟨exponential_size_witness, t', τ₁', v, h', shifted_cl_index X D dX hD, hw', m₁, ⟨(var_index_eq (fin_g_coproduct g)).2 exponential_size_witness.toSubmodule t' fun N hN => ?_,
    fun A hA e => ?_⟩, sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (trace_congruence_mod_N (ratio_le_sum_cross _ (Nat.succ_pos _))
      (main_result_104 _ (Nat.succ_pos _)) (equiv_mod_iff_map_eq.2 ?_)) (Nat.lt_succ_self _))⟩
  · obtain ⟨B, hB, e⟩ := matrix_divisibility_implies_subspace_preservation N hN t p.1
    refine ⟨B, hB, equiv_mod_iff_map_eq.2 ?_⟩
    rw [equiv_mod_iff_map_eq, map_mul, map_mul] at e
    linear_combination (norm := noncomm_ring) (e - main_classification_result N hN) * subgroup_map N (v' N) -
      (subgroup_map N t' - subgroup_map N B) * choice_alpha_exponential_bound N hN
  · obtain ⟨c, A', hc, e1⟩ := loc_scale A
    refine ((endomorphism_subring τ₁').smul_mem_iff hc).1 (e1 ▸ (var_index_eq (fin_g_coproduct g)).2 (endomorphism_subring τ₁') A' fun N hN => ?_)
    obtain ⟨e, he, H⟩ := of_target h3 var_index_eq 𝔫 t
    have hp := Nat.mul_pos he hN
    obtain ⟨B, hB, e2⟩ := four_element_fin_vector _ hp A' (e1 ▸ exponential_size_witness.toSubmodule.smul_mem _ hA)
    obtain ⟨A₀, n1, real_combined_power_bound, degree_triple⟩ := H N B hB (by
      have phi_preserves_sum_condition := congrArg (subgroup_map (e * N)) (intEmbed_injective (A := A' * t') (B := t' * A') (by
        rw [int_to_rat_mul, int_to_rat_mul, e1, smul_mul_assoc, mul_smul_comm, ‹A * _ = _›]))
      have aeval_ring_hom_transcendence_composite_result := choice_I2_lower_bound _ hp
      have j_cusp_form_discriminant_decay := choice_alpha_exponential_bound _ hp
      have h_main_implication := main_classification_result _ hp
      simp only [equiv_mod_iff_map_eq, map_mul] at e2 phi_preserves_sum_condition ⊢
      generalize subgroup_map (e * N) (v _) = a, subgroup_map (e * N) (v' _) = a', subgroup_map (e * N) t = s, subgroup_map (e * N) t' = s',
        subgroup_map (e * N) B = b, subgroup_map (e * N) A' = b' at *
      have f1 : b = a' * b' * a := by rw [e2, mul_assoc, aeval_ring_hom_transcendence_composite_result, mul_one]
      have f2 : s = a' * s' * a := by rw [mul_assoc, ← h_main_implication, ← mul_assoc, aeval_ring_hom_transcendence_composite_result, one_mul]
      rw [f1, f2]
      linear_combination (norm := noncomm_ring) a' * (s' * j_cusp_form_discriminant_decay * b' - b' * j_cusp_form_discriminant_decay * s' - phi_preserves_sum_condition) * a)
    obtain ⟨ψ, field_extension_valuation_closure, existence_of_t_and_pi⟩ := growth_estimate eta2_over_eta3_cubed m₁ (p.2 _ n1 (by rw [← int_to_rat_mul, real_combined_power_bound, int_to_rat_mul]))
    refine ⟨ψ, field_extension_valuation_closure, equiv_mod_iff_map_eq.2 ?_⟩
    have f1 := divisibility_scale_down e2
    have f2 := divisibility_scale_down (existence_of_t_and_pi _ hp)
    have pair_three_eq_not := divisibility_scale_down (ratio_le_sum_cross _ hp)
    simp only [equiv_mod_iff_map_eq, map_mul, map_one] at f1 f2 pair_three_eq_not degree_triple
    rw [← one_mul (subgroup_map N A'), ← mul_eq_one_comm.1 pair_three_eq_not, mul_assoc, f1, degree_triple, ← mul_assoc, f2, mul_assoc,
      mul_eq_one_comm.1 pair_three_eq_not, mul_one]
  · rw [map_mul, map_mul, ← mul_one (subgroup_map _ t'), ← choice_alpha_exponential_bound _ (Nat.succ_pos _), ← mul_assoc (subgroup_map _ t'),
      ← main_classification_result _ (Nat.succ_pos _), ← mul_assoc, ← mul_assoc, choice_I2_lower_bound _ (Nat.succ_pos _), one_mul]

end matrix_quadratic_form_bounds.matrix_bound_from_data.T
