import Proofs.hensel_dvr_implications
import Proofs.discriminant_ring_map_commute
import Proofs.hensel_setup_polynomials
import Proofs.derivative_divisibility

noncomputable section

open MvPolynomial

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main

open discriminant_ring_map_commute hensel_setup_definitions second_order_derivative_properties

theorem gradient_vanishing_mod_ideal_trivial : gradient_vanishing_mod_ideal := by
  intro δ Δ hδ hΔ R _ G x i I hG hx log_height_eq_2
  obtain ⟨a, b, hD, hb⟩ := hessian_decomposition hδ hΔ i
  have is_unit_preserved_under_ring_map : map (specialize G x) (homogeneous_generating_polynomial δ) = G := specialize_maps_generating_to_G x hG
  have complex_sign_to_zmod2 : gen_element_of_index_schanuel_main_existence Δ G = (specialize G x) (gen_element_of_index_schanuel_main_existence Δ (homogeneous_generating_polynomial δ)) := by rw [← inverse_series_map_injective, is_unit_preserved_under_ring_map]
  have norm_nonneg_z : (specialize G x) (eval (teichmuller_lift_inl i) (homogeneous_generating_polynomial δ)) = eval x G := by
    rw [specialize_commutes_with_eval_substitution G hx, is_unit_preserved_under_ring_map]
  have hz : ∀ j, (specialize G x) (eval (teichmuller_lift_inl i) (pderiv j (homogeneous_generating_polynomial δ))) = braid_vector G x j := by
    intro j
    rw [specialize_commutes_with_eval_substitution G hx, ← pderiv_map, is_unit_preserved_under_ring_map]
    simp [braid_vector]
  have hh : ∀ m j, (specialize G x) (eval (teichmuller_lift_inl i) (pderiv m (pderiv j (homogeneous_generating_polynomial δ)))) =
      eval x (pderiv m (pderiv j G)) := by
    intro m j
    rw [specialize_commutes_with_eval_substitution G hx, ← pderiv_map, ← pderiv_map, is_unit_preserved_under_ring_map]
  have hI : eval x G ∈ I → ∀ p ∈ specialized_ideal i δ, (specialize G x) p ∈ I := by
    intro h0 p hp
    have hle : specialized_ideal i δ ≤ I.comap (specialize G x) := by
      refine Ideal.span_le.2 ?_
      rintro _ (rfl | ⟨j, rfl⟩)
      · simpa [norm_nonneg_z] using h0
      · simpa [hz j] using log_height_eq_2 j
    exact hle hp
  have hsq : eval x G * (specialize G x) a ∈ I ^ 2 → gen_element_of_index_schanuel_main_existence Δ G ∈ I ^ 2 := by
    intro h0
    rw [complex_sign_to_zmod2, hD, map_add, map_mul, norm_nonneg_z, map_sum]
    refine Ideal.add_mem _ h0 (Ideal.sum_mem _ fun j _ => ?_)
    rw [map_sum]
    refine Ideal.sum_mem _ fun k _ => ?_
    rw [map_mul, map_mul, hz j, hz k, pow_two]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul (log_height_eq_2 j) (log_height_eq_2 k))
  refine ⟨fun h0 => hsq (by rw [h0, zero_mul]; exact Ideal.zero_mem _), ?_⟩
  intro y k h0 hyi hyk h_intro_var3
  by_cases hki : k = i
  · subst hki
    have eval_sum_result_2 : (1 : R) = 0 := hyk.symm.trans hyi
    have cubic_diophantine_bound_for_helper_fn : ∀ r : R, r ∈ I ^ 2 := fun r => by
      rw [← mul_one r, eval_sum_result_2, mul_zero]; exact Ideal.zero_mem _
    exact cubic_diophantine_bound_for_helper_fn _
  have h_k_in_range : k ∈ ({i}ᶜ : Finset (Fin 3)) := by simpa using hki
  set c : Fin 3 → R := fun j => (specialize G x) (b k j + b j k) with hc
  set e : Fin 3 → Fin 3 → R := fun m j => eval x (pderiv m (pderiv j G)) with he
  have hT : ∀ m ∈ ({i}ᶜ : Finset (Fin 3)),
      (if k = m then (specialize G x) a else 0) + ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), c j * e m j ∈ I := by
    intro m hm
    have h1 := hI h0 _ (hb k h_k_in_range m hm)
    rw [map_add, map_sum, apply_ite (specialize G x), map_zero] at h1
    simpa only [map_mul, hh, hc, he] using h1
  have hsum : ∑ m ∈ ({i}ᶜ : Finset (Fin 3)), y m *
      ((if k = m then (specialize G x) a else 0) + ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), c j * e m j) ∈ I :=
    Ideal.sum_mem _ fun m hm => Ideal.mul_mem_left _ _ (hT m hm)
  have h_prod_bound : ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), c j * ∑ m, e m j * y m ∈ I :=
    Ideal.sum_mem _ fun j hj => Ideal.mul_mem_left _ _ (h_intro_var3 j (by simpa using hj))
  have e2_intertwining : ∀ j, ∑ m, e m j * y m = ∑ m ∈ ({i}ᶜ : Finset (Fin 3)), e m j * y m := by
    intro j
    rw [← Finset.sum_add_sum_compl {i}, Finset.sum_singleton, hyi, mul_zero, zero_add]
  have he1 : ∑ m ∈ ({i}ᶜ : Finset (Fin 3)), y m *
      ((if k = m then (specialize G x) a else 0) + ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), c j * e m j) =
      (specialize G x) a + ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), c j * ∑ m, e m j * y m := by
    simp only [e2_intertwining, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mul_sum]
    simp only [h_k_in_range, ↓reduceIte]
    rw [hyk, one_mul, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
    ring
  have ha : (specialize G x) a ∈ I := by
    have := I.sub_mem hsum h_prod_bound
    rwa [he1, add_sub_cancel_right] at this
  exact hsq (by rw [pow_two]; exact Ideal.mul_mem_mul h0 ha)

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main
