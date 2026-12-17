import Mathlib
import Proofs.weierstrass_curve_parametrization_2

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.period_pair_lattice_structure

open Polynomial

noncomputable section

theorem omega1_omega2_independent (L : PeriodPair) (m n : ℤ) (h : (m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂ = 0) :
    m = 0 ∧ n = 0 := by
  have := LinearIndependent.pair_iff.mp L.indep (m : ℝ) (n : ℝ)
    (by simpa [Complex.real_smul] using h)
  exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩

theorem period_pair_first_nonzero (L : PeriodPair) : L.ω₁ ≠ 0 := by
  intro h
  have := omega1_omega2_independent L 1 0 (by simp [h])
  exact one_ne_zero this.1

theorem period_pair_omega2_nonzero_period_pair_lattice_structure (L : PeriodPair) : L.ω₂ ≠ 0 := by
  intro h
  have := omega1_omega2_independent L 0 1 (by simp [h])
  exact one_ne_zero this.2

theorem period_pair_matrix_cofactor_relation (L L' : PeriodPair) (M : Matrix (Fin 2) (Fin 2) ℤ)
    (h0 : L.ω₁ = (M 0 0 : ℂ) * L'.ω₁ + (M 0 1 : ℂ) * L'.ω₂)
    (h1 : L.ω₂ = (M 1 0 : ℂ) * L'.ω₁ + (M 1 1 : ℂ) * L'.ω₂) :
    ((M.det : ℤ) : ℂ) * L'.ω₁ = (M 1 1 : ℂ) * L.ω₁ - (M 0 1 : ℂ) * L.ω₂ ∧
      ((M.det : ℤ) : ℂ) * L'.ω₂ = -(M 1 0 : ℂ) * L.ω₁ + (M 0 0 : ℂ) * L.ω₂ := by
  rw [Matrix.det_fin_two]
  push_cast
  constructor
  · rw [h0, h1]; ring
  · rw [h0, h1]; ring

theorem det_nonzero_one_point (L L' : PeriodPair) (M : Matrix (Fin 2) (Fin 2) ℤ)
    (h0 : L.ω₁ = (M 0 0 : ℂ) * L'.ω₁ + (M 0 1 : ℂ) * L'.ω₂)
    (h1 : L.ω₂ = (M 1 0 : ℂ) * L'.ω₁ + (M 1 1 : ℂ) * L'.ω₂) : M.det ≠ 0 := by
  intro hd
  obtain ⟨a1, a2⟩ := period_pair_matrix_cofactor_relation L L' M h0 h1
  rw [hd] at a1 a2
  push_cast at a1 a2
  obtain ⟨h_block_one, h_upper_unipotent_apply⟩ := omega1_omega2_independent L (M 1 1) (-(M 0 1)) (by push_cast; linear_combination -a1)
  obtain ⟨frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant, block_matrix_product_first_entry⟩ := omega1_omega2_independent L (-(M 1 0)) (M 0 0) (by push_cast; linear_combination -a2)
  have : L.ω₁ = 0 := by
    have ha : M 0 0 = 0 := block_matrix_product_first_entry
    have hb : M 0 1 = 0 := by omega
    rw [h0, ha, hb]; simp
  exact period_pair_first_nonzero L this

theorem scaled_lattice_membership_period_pair_lattice_structure_2 (L L' : PeriodPair) (M : Matrix (Fin 2) (Fin 2) ℤ)
    (h0 : L.ω₁ = (M 0 0 : ℂ) * L'.ω₁ + (M 0 1 : ℂ) * L'.ω₂)
    (h1 : L.ω₂ = (M 1 0 : ℂ) * L'.ω₁ + (M 1 1 : ℂ) * L'.ω₂) (k : ℤ) (hk : k ≠ 0)
    (N : Matrix (Fin 2) (Fin 2) ℤ) (hN : ∀ i j, M i j = k * N i j) :
    ∀ w ∈ L'.lattice, ((k * N.det : ℤ) : ℂ) * w ∈ L.lattice := by
  obtain ⟨a1, a2⟩ := period_pair_matrix_cofactor_relation L L' M h0 h1
  have differentiability_of_matrix_determinant : M.det = k ^ 2 * N.det := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two, hN 0 0, hN 0 1, hN 1 0, hN 1 1]; ring
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  rw [differentiability_of_matrix_determinant] at a1 a2
  simp only [hN] at a1 a2
  push_cast at a1 a2
  have bound_iterated : ((k * N.det : ℤ) : ℂ) * L'.ω₁ = (N 1 1 : ℂ) * L.ω₁ - (N 0 1 : ℂ) * L.ω₂ := by
    apply mul_left_cancel₀ hk'; push_cast; linear_combination a1
  have k_leq_R_bound : ((k * N.det : ℤ) : ℂ) * L'.ω₂ = -(N 1 0 : ℂ) * L.ω₁ + (N 0 0 : ℂ) * L.ω₂ := by
    apply mul_left_cancel₀ hk'; push_cast; linear_combination a2
  generalize ((k * N.det : ℤ) : ℂ) = c at bound_iterated k_leq_R_bound ⊢
  intro w hw
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hw
  rw [PeriodPair.mem_lattice]
  refine ⟨m * N 1 1 - n * N 1 0, -(m * N 0 1) + n * N 0 0, ?_⟩
  push_cast
  linear_combination (-(m : ℂ)) * bound_iterated - (n : ℂ) * k_leq_R_bound

theorem matrix_det_coprime (L L' : PeriodPair) (M : Matrix (Fin 2) (Fin 2) ℤ)
    (h0 : L.ω₁ = (M 0 0 : ℂ) * L'.ω₁ + (M 0 1 : ℂ) * L'.ω₂)
    (h1 : L.ω₂ = (M 1 0 : ℂ) * L'.ω₁ + (M 1 1 : ℂ) * L'.ω₂)
    (hw : ∃ w ∈ L'.lattice, ∀ k : ℕ, 0 < k → (k : ℂ) * w ∈ L.lattice → M.det.natAbs ≤ k) :
    ∀ k : ℕ, (∀ i j, (k : ℤ) ∣ M i j) → k = 1 := by
  intro k hk
  have hd := det_nonzero_one_point L L' M h0 h1
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin 2) (Fin 2) ℤ, ∀ i j, M i j = (k : ℤ) * N i j :=
    ⟨fun i j => (hk i j).choose, fun i j => (hk i j).choose_spec⟩
  have transition_matrix_existence : k ≠ 0 := by
    rintro rfl
    apply hd
    have : M = 0 := by ext i j; simp [hN i j]
    simp [this]
  obtain ⟨w, h_witness_22, exists_orthogonal_nilpotent_element⟩ := hw
  have differentiability_of_matrix_determinant : M.det = (k : ℤ) ^ 2 * N.det := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two, hN 0 0, hN 0 1, hN 1 0, hN 1 1]; ring
  have valuation_bound_submodule_2 : N.det ≠ 0 := by rintro h; rw [h] at differentiability_of_matrix_determinant; simp at differentiability_of_matrix_determinant; exact hd differentiability_of_matrix_determinant
  have hmem := scaled_lattice_membership_period_pair_lattice_structure_2 L L' M h0 h1 k (by exact_mod_cast transition_matrix_existence) N hN w h_witness_22
  set m : ℕ := ((k : ℤ) * N.det).natAbs with hm
  have hm0 : 0 < m := by
    rw [hm]; exact Int.natAbs_pos.mpr (mul_ne_zero (by exact_mod_cast transition_matrix_existence) valuation_bound_submodule_2)
  have m_mul_w_in_lattice : (m : ℂ) * w ∈ L.lattice := by
    rcases Int.natAbs_eq ((k : ℤ) * N.det) with h | h
    · have : ((m : ℤ) : ℂ) = (((k : ℤ) * N.det : ℤ) : ℂ) := by rw [hm, ← h]
      rw [← Int.cast_natCast, this]; exact hmem
    · have : ((m : ℤ) : ℂ) = -(((k : ℤ) * N.det : ℤ) : ℂ) := by
        rw [hm]; nth_rewrite 2 [h]; push_cast; ring
      rw [← Int.cast_natCast, this, neg_mul]; exact L.lattice.neg_mem hmem
  have hle := exists_orthogonal_nilpotent_element m hm0 m_mul_w_in_lattice
  rw [differentiability_of_matrix_determinant, hm, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow] at hle
  simp only [Int.natAbs_natCast] at hle
  have hN1 : 1 ≤ N.det.natAbs := Int.natAbs_pos.mpr valuation_bound_submodule_2
  have : k ^ 2 * N.det.natAbs ≤ k * N.det.natAbs := hle
  have from_membership : k ≤ 1 := by
    by_contra hc
    push Not at hc
    have : k * N.det.natAbs < k ^ 2 * N.det.natAbs := by
      apply Nat.mul_lt_mul_of_pos_right _ (by omega)
      nlinarith
    omega
  omega

theorem lattice_multiplier_is_integral_period_pair_lattice_structure (L : PeriodPair) (β : ℂ) (h : ∀ z ∈ L.lattice, β * z ∈ L.lattice) : IsIntegral ℤ β := by
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp (h _ L.ω₁_mem_lattice)
  obtain ⟨c, e, hce⟩ := PeriodPair.mem_lattice.mp (h _ L.ω₂_mem_lattice)
  have key : ((β - a) * (β - e) - b * c) * L.ω₁ = 0 := by
    linear_combination (-(β - (e : ℂ))) * hab - (b : ℂ) * hce
  have hq : (β - a) * (β - e) - b * c = 0 := by
    rcases mul_eq_zero.mp key with h | h
    · exact h
    · exact absurd h (period_pair_first_nonzero L)
  refine ⟨X ^ 2 - C (a + e) * X + C (a * e - b * c), ?_, ?_⟩
  · monicity!
  · simp only [eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
    push_cast
    linear_combination hq

end

end elliptic_torsion_conjecture.weierstrass_period_bounds.period_pair_lattice_structure

namespace elliptic_torsion_conjecture.weierstrass_period_bounds

theorem primitive_period_matrix_property : elliptic_torsion_conjecture.weierstrass_period_bounds.U.primitive_period_matrix := by
  intro L L' M h0 h1 hw
  exact period_pair_lattice_structure.matrix_det_coprime L L' M h0 h1 hw

theorem lattice_multiplier_is_integral_instance : elliptic_torsion_conjecture.weierstrass_period_bounds.U.lattice_multiplier_is_integral_weierstrass_curve_parametrization := by
  intro L β h
  exact period_pair_lattice_structure.lattice_multiplier_is_integral_period_pair_lattice_structure L β h

end elliptic_torsion_conjecture.weierstrass_period_bounds

