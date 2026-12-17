import Proofs.valuation_ball_properties
import Proofs.valuation_property_template

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open fast_growing_bounds_algebraic.X
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity
open Matrix
section section_start_40
variable {K : Type} [Field K] (v : Val K)
variable {n : ℕ} (L : structure_alt_jac n)
variable [CharZero K]
end section_start_40
section section_start_2
variable {n : ℕ} (L : structure_alt_jac n) (K : Type) [Field K] [CharZero K]
variable {L K}
end section_start_2
section section_name_5
variable {n : ℕ} {L : structure_alt_jac n} {K : Type} [Field K] [CharZero K]
end section_name_5
theorem instance_implies_property [fast_growing_bounds_algebraic.T.Sc] : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.unipotent_surjection_statement := by
  intro c
  refine ⟨c, fun n L K _ _ v b ok => ?_⟩
  obtain ⟨bound_iterated, hf⟩ := factorial_valuation_bound v L ok
  have index_three : (0 : ℝ) ≤ b := by linarith
  refine ⟨(Subgroup.closure_le _).2 ?_, ?_, ?_⟩
  · rintro g ⟨y, hn, hg⟩
    exact exp_ad_mem_G hn hg
  · rintro y g k ⟨hn, hg⟩ hk
    have block_sign_matrix : ad L K (k.1 *ᵥ y) = conjugation_ring_hom_weight_decomposition_proximity k (ad L K y) := hk.ad_linear_expansion k.mul_inv y
    refine ⟨by rw [block_sign_matrix]; exact hn.map (conjugation_ring_hom_weight_decomposition_proximity k), ?_⟩
    rw [block_sign_matrix, ← IsNilpotent.map_exp hn (conjugation_ring_hom_weight_decomposition_proximity k), ← hg]
    rfl
  · intro y hy
    refine ⟨exp_ad_to_GL hy, ⟨hy, rfl⟩, ⟨by rw [almost_complex_lattice_automorphic.L.ad_negation_simultaneous_diagonalization_lie]; exact hy.neg, ?_⟩, ?_⟩
    · show IsNilpotent.exp (-ad L K y) = _
      rw [almost_complex_lattice_automorphic.L.ad_negation_simultaneous_diagonalization_lie]
    intro r height_zero_real bool_flag_fin4 hr
    have hA := ad_mem_ball_of_mem_ball v L height_zero_real hr
    show lifting_condition_integrality_embedding_bounded v (b ^ c * r) (IsNilpotent.exp (ad L K y) - 1)
    rw [IsNilpotent.exp_eq_sum (nilpotent_pow_dim_eq_zero hy)]
    have hn2 := ok.1
    rcases n with _ | m
    · intro i; exact i.elim0
    rw [Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, add_sub_cancel_right]
    refine Finset.sum_induction _ (lifting_condition_integrality_embedding_bounded v (b ^ c * r)) (fun _ _ p q => p.add q)
      (fun _ _ => by simpa using mul_nonneg (pow_nonneg index_three c) height_zero_real) fun i hi => ?_
    have hi' : i + 1 ≤ c := by have := Finset.mem_range.1 hi; omega
    have hq : v.ν ((((i + 1).factorial : ℚ)⁻¹ : ℚ) : K) ≤ b := by
      rw [Rat.cast_inv, Rat.cast_natCast, map_inv₀]
      have h1 := hf (i + 1) (by omega)
      have hp : 0 < v.ν ((i + 1).factorial : K) := by
        by_contra hh; push_neg at hh; nlinarith [v.ν.nonneg ((i + 1).factorial : K)]
      calc (v.ν ((i + 1).factorial : K))⁻¹ = (v.ν ((i + 1).factorial : K))⁻¹ * 1 := (mul_one _).symm
        _ ≤ (v.ν ((i + 1).factorial : K))⁻¹ * (b * v.ν ((i + 1).factorial : K)) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hp.le)
        _ = b := by field_simp
    refine ball_mono_weight_decomposition_proximity (ball_smul_rational hq index_three (ball_pow height_zero_real hA (i + 1))) ?_
    calc b * r ^ (i + 1) = b * r ^ i * r := by ring
      _ ≤ b * b ^ i * r := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ height_zero_real bool_flag_fin4 i) index_three) height_zero_real
      _ = b ^ (i + 1) * r := by ring
      _ ≤ b ^ c * r := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ bound_iterated hi') height_zero_real
end almost_complex_lattice_automorphic.weight_decomposition_proximity
