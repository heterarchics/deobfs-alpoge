module
public import Proofs.nullstellensatz_modular_bound

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial

private theorem map_totalDegree_le_gaussian_theta_transformations_3 {σ R S : Type} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (p : MvPolynomial σ R) : (map φ p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset φ p)

theorem nullstellensatz_degree_bound_from_growth : nullstellensatz_from_growth := by
  intro h_t_mem_invariant G hG ι _ _ V s hV K _ f hf
  obtain ⟨hcard, h_separation_6, hΔ, -⟩ := hV
  obtain ⟨a₀, ha₀⟩ := h_t_mem_invariant ι V K f hf
  have not_indep_x : Fintype.card V.dependent ≤ s :=
    (Fintype.card_coe V.dependent).trans_le ((Finset.card_le_univ _).trans hcard)
  have h_delta_ne_zero : (map (Int.castRingHom K) V.Δ).totalDegree ≤ s :=
    (map_totalDegree_le_gaussian_theta_transformations_3 _ _).trans hΔ
  obtain ⟨a, ha, c, hc, total_degree_bound_9⟩ := hG (2 * s) K ι V.dependent
    (fun i => map (Int.castRingHom K) (V.eqn i)) (map (Int.castRingHom K) V.Δ) f
    (by omega) (fun j => (map_totalDegree_le_gaussian_theta_transformations_3 _ _).trans ((h_separation_6 j).1.trans (by omega)))
    (h_delta_ne_zero.trans (by omega)) ⟨a₀, ha₀⟩
  set d := f.totalDegree
  set g := G (2 * s)
  have hab : a ≤ (g + 1) * (d + 1) := by nlinarith
  set b := (g + 1) * (d + 1) - a
  refine ⟨fun i => map (Int.castRingHom K) V.Δ ^ b * c i, fun i => ?_, ?_⟩
  · have hb : b ≤ (g + 1) * (d + 1) := Nat.sub_le _ _
    calc (map (Int.castRingHom K) V.Δ ^ b * c i).totalDegree
        ≤ b * s + g * (d + 1) :=
          (totalDegree_mul _ _).trans (add_le_add
            ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ h_delta_ne_zero)) (total_degree_bound_9 i))
      _ ≤ (g + 1) * (d + 1) * s + g * (d + 1) := by gcongr
      _ = (g + (g + 1) * s) * (d + 1) := by ring
  · have exp_nilpotent_intertiner : (g + 1) * (d + 1) = b + a := by omega
    rw [exp_nilpotent_intertiner, pow_add, mul_assoc, hc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

end bounded_height_framework_2.gaussian_theta_transformations
