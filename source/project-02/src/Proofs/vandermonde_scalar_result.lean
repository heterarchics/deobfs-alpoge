import Proofs.schanuel_main_implications

noncomputable section

namespace bounded_height_framework.schanuel_main

open bounded_height_framework.height_valuation_transfer

theorem vandermonde_scalar_mul_schanuel_main {L K : Type} [Field L] [Field K] [Algebra L K] {p : ℕ} (m : ℕ)
    (a f : K) (τ : Fin p → K) :
    line_chart m (a • V.extended_scheme_height_properties.kaehler_differential_wedge L p τ) f = omega_tprod L m τ (f * a ^ m) := by
  have h := (PiTensorProduct.tprod K :
    MultilinearMap K (fun _ : Fin m => ⋀[K]^p Ω[K⁄L]) _).map_smul_univ
    (fun _ => a) (fun _ => V.extended_scheme_height_properties.kaehler_differential_wedge L p τ)
  beta_reduce at h
  simp only [line_chart, omega_tprod]
  rw [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_smul]

theorem main_result_100 : auxiliary_prop_3_main_implication := by
  intro centre val_transfer_bound characterization_of_diophantine_condition_proof instance_schanuel_main_4 valuation_membership L K _ _ _ _ X Δ n hΔ
  have : CharZero L := (algebraMap L ℂ).charZero
  rw [(characterization_of_diophantine_condition_proof L K X Δ n hΔ).1]
  apply not_congr
  constructor
  · rintro ⟨p, m, τ, f, hp, hind, h_pow_le⟩
    exact ⟨p, m, V.extended_scheme_height_properties.kaehler_differential_wedge L p τ, f, hp, hind, h_pow_le⟩
  · rintro ⟨p, m, ω, f, hp, hind, h_pow_le⟩
    have nonvanishing_log_representation : ∀ i (O : ValuationSubring K), (∀ a : L, algebraMap L K a ∈ O) →
        integral_element_tensor_product O (line_chart m ω (f i)) := by
      intro i O hO
      obtain ⟨b, q, hq, hsub⟩ := centre L K X O hO
      obtain ⟨z, ι, block_sign_matrix, hT⟩ := h_pow_le i b q hq
      exact (valuation_membership L K p m O _).2 X Δ hO
        (val_transfer_bound L K X Δ n p m b q z ι _ O hΔ.2.2.1 block_sign_matrix hT hsub)
    obtain ⟨a, ha⟩ := instance_schanuel_main_4 L K p m ω f ⟨X⟩ hind nonvanishing_log_representation
    have key : ∀ i, line_chart m ω (f i) = omega_tprod L m (fun j : Fin p => f j.succ / f 0) (f i * a ^ m) :=
      fun i => by rw [ha]; exact vandermonde_scalar_mul_schanuel_main m a (f i) _
    have h_sum_elim_eq_2 : (fun i => omega_tprod L m (fun j : Fin p => f j.succ / f 0) (f i * a ^ m)) =
        fun i => line_chart m ω (f i) := funext fun i => (key i).symm
    refine ⟨p, m, fun j : Fin p => f j.succ / f 0, fun i => f i * a ^ m, hp, ?_, ?_⟩
    · rw [h_sum_elim_eq_2]
      exact hind
    · intro i b q hq
      obtain ⟨z, ι, block_sign_matrix, hT⟩ := h_pow_le i b q hq
      exact ⟨z, ι, block_sign_matrix, key i ▸ hT⟩

end bounded_height_framework.schanuel_main
