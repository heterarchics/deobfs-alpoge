module
public import Proofs.frobenius_lifting_2

@[expose] public section

namespace bounded_height_framework_2.gaussian_theta_transformations.descent_data_frobenius_lifting

variable {p g n n' : ℕ} {ι B S R K : Type} [CommRing B] [CommRing S] [CommRing R] [CommRing K]
  [Algebra B S] [Algebra R K]

private theorem eta_maps_into_overlap (𝒟 : theta_structure_torus_fourier_theta_series g n n' ι B S R K) {e : K} {η : S → K}
    (hη : p_derivative_structure p 𝒟.red e η) {c c' : ι} (hreg : ∀ w ∈ 𝒟.jacobian_alg_hom c', η w ∈ 𝒟.fin2_decompose c')
    {v : S} (ratio_le_sum_cross : v ∈ 𝒟.jacobian_alg_hom c) : η v ∈ 𝒟.overlap c c' := by
  obtain ⟨τ, hτ, h_val_eq_shift, θ, hθ, h_weight_component⟩ := 𝒟.h_jacobian_transfer c c' v ratio_le_sum_cross
  have key : η v = θ ^ p * (η (τ * v) - 𝒟.red v ^ p * η τ) := by
    rw [hη.map_mul, add_sub_cancel_right, ← mul_assoc, ← mul_pow, h_weight_component, one_pow, one_mul]
  rw [key]
  exact mul_mem (pow_mem hθ p) (sub_mem (𝒟.teich_overlap c c' (hreg _ h_val_eq_shift))
    (mul_mem (pow_mem (𝒟.teichmuller_overlap c c' (𝒟.red_in_teichmuller_prod c v ratio_le_sum_cross)) p)
      (𝒟.teich_overlap c c' (hreg τ hτ))))

theorem combined_lift_implication_holds : combined_lift_implication := by
  intro hloc exp_nilpotent_intertiner p _ g n n' ι B S R K _ _ _ _ _ _ _ 𝒟 ε δ hδ
  choose h_chosen_element h_local_choice using hloc p g n n' ι B S R K 𝒟 ε δ hδ
  set o := 𝒟.origin
  have h_sum_eq_6 : ∀ c, p_derivative_structure p 𝒟.red 0 fun v => h_chosen_element c v - h_chosen_element o v := fun c => by
    have := (h_local_choice c).1.sub_2 (h_local_choice o).1
    rwa [sub_self] at this
  choose k hk h_matrix_identity_2 using fun c => exp_nilpotent_intertiner p g n n' ι B S R K K 𝒟 𝒟.red _ (h_sum_eq_6 c) fun b => by
    rw [(h_local_choice c).2.1, (h_local_choice o).2.1, sub_self]
  have h_finset_poly_bound : ∀ a c c', k c a - k c' a ∈ 𝒟.overlap c c' := fun a c c' => by
    obtain ⟨m, u, v, huv, hu⟩ := 𝒟.dual c a
    rw [h_matrix_identity_2 c a m u v hu, h_matrix_identity_2 c' a m u v hu, ← Finset.sum_sub_distrib]
    refine sum_mem fun i _ => ?_
    rw [← mul_sub, sub_sub_sub_cancel_right]
    exact mul_mem (pow_mem (𝒟.teichmuller_overlap c c' (𝒟.red_in_teichmuller_prod c _ (huv i).1)) p)
      (sub_mem (𝒟.teichmuller_overlap c c' ((h_local_choice c).2.2 _ (huv i).2))
        (eta_maps_into_overlap 𝒟 (h_local_choice c').1 (h_local_choice c').2.2 (huv i).2))
  choose z hz using fun a => 𝒟.cech (fun c => k c a) fun c c' => h_finset_poly_bound a c c'
  refine ⟨fun v => h_chosen_element o v + ∑ a, z a * 𝒟.red (𝒟.derivation_family a v) ^ p, ⟨?_, fun b => ?_, ?_⟩⟩
  · have := (h_local_choice o).1.add (p_derivative_structure.G_sum Finset.univ z (fun _ => 0) _ fun a _ =>
      derivation_pow_char 𝒟.red (𝒟.derivation_family a))
    simpa only [mul_zero, Finset.sum_const_zero, add_zero] using this
  · simp [(h_local_choice o).2.1, (Fact.out : p.Prime).ne_zero]
  · intro c v ratio_le_sum_cross
    have e : 𝒟.pole c ^ n * (h_chosen_element o v + ∑ a, z a * 𝒟.red (𝒟.derivation_family a v) ^ p) =
        𝒟.pole c ^ n * h_chosen_element c v -
          ∑ a, 𝒟.red (𝒟.derivation_family a v) ^ p * (𝒟.pole c ^ n * (k c a - z a)) := by
      have hsum : ∑ a, 𝒟.red (𝒟.derivation_family a v) ^ p * (𝒟.pole c ^ n * (k c a - z a)) =
          𝒟.pole c ^ n * (∑ a, 𝒟.red (𝒟.derivation_family a v) ^ p * k c a -
            ∑ a, z a * 𝒟.red (𝒟.derivation_family a v) ^ p) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring
      rw [hsum, ← hk c v]
      ring
    rw [e]
    refine sub_mem (mul_mem (pow_mem (𝒟.in_O c) n) ((h_local_choice c).2.2 v ratio_le_sum_cross)) (sum_mem fun a _ => ?_)
    refine mul_mem (pow_mem ?_ p) (hz a c)
    rw [← 𝒟.field_red_commutes]
    exact 𝒟.field_preserves_product a c _ (𝒟.red_in_teichmuller_prod c v ratio_le_sum_cross)

end bounded_height_framework_2.gaussian_theta_transformations.descent_data_frobenius_lifting
