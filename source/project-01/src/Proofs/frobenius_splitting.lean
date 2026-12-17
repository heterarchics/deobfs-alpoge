module
public import Proofs.frobenius_lifting_2

@[expose] public section

namespace bounded_height_framework_2.gaussian_theta_transformations.descent_data_frobenius_lifting

private theorem p_derivative_structure.ring_homomorphism_vanishes_on_integers {p : ℕ} {B A : Type} [CommRing B] [CommRing A]
    {ρ : B →+* A} {h : B → A} (hh : p_derivative_structure p ρ 0 h) (n : ℤ) : h n = 0 := by
  let G : B →+ A := AddMonoidHom.mk' h fun a b => by simp [hh.map_add]
  have : G.comp (Int.castAddHom B) = 0 := AddMonoidHom.ext_int (by simpa [G] using hh.sub_map_one)
  simpa [G] using DFunLike.congr_fun this n

theorem frobenius_splitting_hypotheses_main : frobenius_splitting_kahler_implication := by
  intro hTK p _ B R σ _ _ _ _ _ f W F π δ hδ
  have hp := (Fact.out : p.Prime).ne_zero
  have valuation_bound_estimate_discriminant_solution_decomposition : ∀ i, p_derivative_structure p π 0 (F.frobenius_part_power p π i) := fun i => derivation_pow_char π (F.part i)
  refine ⟨?_, valuation_bound_estimate_discriminant_solution_decomposition, fun j => ?_, fun i j => ?_, fun A _ _ x ε δ' h_delta_prime_bound b => ?_⟩
  · convert (hδ.fourier_series_smul (π W ^ p)).sub_2
      (p_derivative_structure.G_sum Finset.univ (fun i => δ (f i)) 0 _ fun i _ => valuation_bound_estimate_discriminant_solution_decomposition i) using 1
    · simp
    · rfl
  · simp [kaehler_derivation_splitting.frobenius_defect, kaehler_derivation_splitting.frobenius_part_power, F.h_part_identity, apply_ite, zero_pow hp, mul_comm]
  · simp only [kaehler_derivation_splitting.frobenius_part_power, F.h_part_identity]
    split_ifs <;> simp [zero_pow hp]
  · have hh := h_delta_prime_bound.sub_2 ((hδ.map x).fourier_series_smul ε)
    rw [map_one, mul_one, sub_self] at hh
    obtain ⟨Λ, hΛ, h_pow_nonneg_7⟩ := hTK p ℤ B A (x.comp π) _ hh fun n => hh.ring_homomorphism_vanishes_on_integers n
    have key := congrArg Λ (F.expand b)
    simp only [map_sum, hΛ, h_pow_nonneg_7, RingHom.comp_apply] at key
    have hsum : ∑ i, x (π (F.part i b)) ^ p * (δ' (f i) - ε * x (δ (f i))) =
        ∑ i, δ' (f i) * x (π (F.part i b)) ^ p - ε * ∑ i, x (δ (f i)) * x (π (F.part i b)) ^ p := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [kaehler_derivation_splitting.frobenius_defect, kaehler_derivation_splitting.frobenius_part_power, map_sub, map_mul, map_pow, map_sum]
    linear_combination key + hsum

end bounded_height_framework_2.gaussian_theta_transformations.descent_data_frobenius_lifting
