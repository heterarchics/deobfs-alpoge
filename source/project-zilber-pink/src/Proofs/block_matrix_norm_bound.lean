import Proofs.p_adic_norm_bounds
import Proofs.matrix_up_homomorphism

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.is_axiomatic_p_adic_lfun.X
open Matrix Filter Topology
theorem fromBlocks_2 {A : Type} [NormedCommRing A] {κ : Type} [DecidableEq κ] {r : ℝ} (height_zero_real : 0 ≤ r) {X Y Z : Matrix κ κ A} (x : seminorm_structure r (X - 1))
    (y : seminorm_structure r Y) (z : seminorm_structure r (Z - 1)) : seminorm_structure r (fromBlocks X Y 0 Z - 1) := by
  rw [← fromBlocks_one]
  rintro (i | i) (j | j)
  · exact x i j
  · simpa using y i j
  · simpa using height_zero_real
  · exact z i j
theorem derivation_image : to_p_adic_l_function_existence_2 := by
  intro HE matrix_step_filtration_foundations p _ S ζ A c T κ _ _ ρ N hN Θ ε hc hm hS e
  have q0 := p_inv_positive (p := p)
  obtain ⟨transfer_property_hensel_lift_isometry_admissibility, ha, ha'⟩ := hc ((p : ℝ)⁻¹ ^ 20) (by positivity)
  obtain ⟨M, hM, iterated_schwartz_lemma_alg_closed⟩ := (T.top_divides_y0 N hN).2.2.1 transfer_property_hensel_lift_isometry_admissibility ha
  obtain ⟨C, hC⟩ := HE p S ζ A c T M hM
  have m0 : 0 < max C 1 := one_pos.trans_le (le_max_right _ _)
  obtain ⟨d, d0, d1⟩ := NormedField.exists_norm_lt ℚ_[p] (r := min 1 (ε / max C 1)) (by positivity)
  have bounded_of_succ : d ≠ 0 := norm_pos_iff.1 d0
  have d2 : ‖d‖ ≤ 1 := d1.le.trans (min_le_left _ _)
  refine ⟨‖d‖ * (p : ℝ)⁻¹ ^ 20, by positivity, fun ρ' tiling_type hc' hm' hS' h => ?_⟩
  have key : ∀ (g : S.G) (r : ℝ), 0 ≤ r → seminorm_structure r (ρ g - 1) → seminorm_structure (‖d‖ * r) (ρ' g - ρ g) →
      seminorm_structure r (fromBlocks (ρ g) (d⁻¹ • (ρ' g - ρ g)) 0 (ρ' g) - 1) := fun g r height_zero_real a b => by
    refine fromBlocks_2 height_zero_real a (mono (q_triangle_inequalities (norm_inv d).le b) (le_of_eq (by field_simp))) ?_
    simpa using add (mono b (mul_le_of_le_one_left height_zero_real d2)) a
  obtain ⟨h_witness_97, s2, shift_two⟩ := hC (κ ⊕ κ) (fun g => fromBlocks (ρ g) (d⁻¹ • (ρ' g - ρ g)) 0 (ρ' g)) (fun η eta_pos => by
      obtain ⟨N₁, h1, a1⟩ := hc (‖d‖ * η) (by positivity)
      obtain ⟨N₂, h2, a2⟩ := hc' (‖d‖ * η) (by positivity)
      obtain ⟨N₃, h3, m_divisible_by_three⟩ := (T.top_divides_y0 N₁ h1).2.2.1 N₂ h2
      refine ⟨N₃, h3, fun g hg => key g η eta_pos.le (mono (a1 g (m_divisible_by_three hg).1) (mul_le_of_le_one_left eta_pos.le d2)) ?_⟩
      simpa using sub_2 (a2 g (m_divisible_by_three hg).2) (a1 g (m_divisible_by_three hg).1))
    ⟨by simp [hm.1, hm'.1], fun g hg k hk => by
      simp only [fromBlocks_multiply, hm.2 g (iterated_schwartz_lemma_alg_closed hg).1 k (iterated_schwartz_lemma_alg_closed hk).1, hm'.2 g (iterated_schwartz_lemma_alg_closed hg).1 k (iterated_schwartz_lemma_alg_closed hk).1, Matrix.mul_zero,
        Matrix.zero_mul, add_zero, zero_add, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, Matrix.mul_sub, Matrix.sub_mul,
        sub_self, smul_zero, sub_add_sub_cancel']⟩
    fun g hg => key g _ (by positivity) (ha' g (iterated_schwartz_lemma_alg_closed hg).2) (h g (iterated_schwartz_lemma_alg_closed hg).1)
  have x := matrix_step_filtration_foundations p S ζ A c T κ ρ (κ ⊕ κ) _ (fromRows 1 0) Θ h_witness_97 hS s2 ⟨M, hM, fun g _ => by
    simp [fromBlocks_mul_fromRows, fromRows_mul]⟩
  have y := matrix_step_filtration_foundations p S ζ A c T κ ρ' (κ ⊕ κ) _ (fromRows 1 (d • 1)) tiling_type h_witness_97 hS' s2 ⟨M, hM, fun g _ => by
    simp [fromBlocks_mul_fromRows, fromRows_mul, smul_smul, bounded_of_succ]⟩
  intro i j
  have x' := congrFun (congrFun x (.inl i)) j
  have y' := congrFun (congrFun y (.inl i)) j
  simp [full_setup_structure.up, Matrix.mul_apply, Matrix.one_apply, apply_ite (algebraMap ℚ_[p] S.Λ)] at x' y'
  rw [Matrix.sub_apply, x', y', add_sub_cancel_left]
  refine (norm_mul_le _ _).trans ?_
  rw [norm_algebraMap', mul_comm]
  exact (mul_le_mul_of_nonneg_left ((shift_two _ _).trans (le_max_left C 1)) d0.le).trans
    ((le_div_iff₀ m0).1 (d1.le.trans (min_le_right _ _)))
end almost_complex_lattice_automorphic.is_axiomatic_p_adic_lfun.X
