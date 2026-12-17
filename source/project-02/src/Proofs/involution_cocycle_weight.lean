import Proofs.cocycle_weight_differences

open bounded_height_framework.height_bound_conjectures_2.Order bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.cocycle_weight_difference

private lemma gen_is_involution_order_weight_and_properties {d : ℕ} (i : Fin d) : gen i * gen i = (1 : Order.involution_group d) :=
  (map_mul (PresentedGroup.mk _) _ _).symm.trans (PresentedGroup.one_of_mem ⟨i, rfl⟩)

private lemma mem_cocycle_weight_difference_2 {d : ℕ} (S : Finset (Fin d)) : involution_of_finset S ∈ sub_2 S := by
  unfold involution_of_finset product_eval
  refine Subgroup.list_prod_mem _ fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact Subgroup.subset_closure ⟨i, by simpa using (List.mem_filter.1 hi).2, rfl⟩

theorem conclusion_f_main : hypothesis_bundle_implies_nonfixed_witness := by
  intro h_extra_49 d V _ _ ε S v hnc
  classical
  have hW := h_extra_49.vanishing_ideal_implies_cocycle_axioms_2
  have hC := h_extra_49.chain
  by_contra hno
  have cubic_diophantine_bound_for_helper_fn : ∀ g ∈ sub_2 S, ∃ n : ℤ, minimal_poly_product ε v g = minimal_poly_product ε v (involution_of_finset S ^ n) := by
    intro g hg
    by_contra h
    push Not at h
    exact hno ⟨g, hg, h⟩
  have hinj := ((hC d V ε S v).1 hnc).1
  have hmul : ∀ w g h, transport_vertex ε w (g * h) = transport_vertex ε (transport_vertex ε w g) h ∧
      minimal_poly_product ε w (g * h) = minimal_poly_product ε w g * minimal_poly_product ε (transport_vertex ε w g) h := fun w g h => ((hW d V ε w).2.2.2.2 g).1 h
  have house_one_le_one_house_function_and_theta_polynomials : ∀ w, transport_vertex ε w 1 = w := fun w => (hW d V ε w).2.1
  have h_offset_bound : ∀ w g g', minimal_poly_product ε w g = minimal_poly_product ε w g' → transport_vertex ε w g = transport_vertex ε w g' := by
    intro w g g' h
    rw [← ((hW d V ε w).2.2.2.2 g).2.1, h, ((hW d V ε w).2.2.2.2 g').2.1]
  have derivation_comb_zero : ∀ w g h (m k : ℤ), minimal_poly_product ε w g = minimal_poly_product ε w (involution_of_finset S ^ m) →
      minimal_poly_product ε (transport_vertex ε w g) h = minimal_poly_product ε (transport_vertex ε w g) (involution_of_finset S ^ k) →
      minimal_poly_product ε w (g * h) = minimal_poly_product ε w (involution_of_finset S ^ (m + k)) := by
    intro w g h m k hg hh
    rw [(hmul w g h).2, hg, hh, h_offset_bound w g _ hg, zpow_add, (hmul w _ _).2]
  let O : Finset V := Finset.univ.filter fun w => ∃ a : ℤ, transport_vertex ε v (involution_of_finset S ^ a) = w
  have hex : ∀ w ∈ O, ∀ g ∈ sub_2 S, ∃ m : ℤ, minimal_poly_product ε w g = minimal_poly_product ε w (involution_of_finset S ^ m) := by
    intro w hw g hg
    obtain ⟨a, rfl⟩ := (Finset.mem_filter.1 hw).2
    obtain ⟨b, hb⟩ := cubic_diophantine_bound_for_helper_fn (involution_of_finset S ^ a * g) (mul_mem (zpow_mem (mem_cocycle_weight_difference_2 S) a) hg)
    refine ⟨b - a, ?_⟩
    have h2 : involution_of_finset S ^ b = involution_of_finset S ^ a * involution_of_finset S ^ (b - a) := by
      rw [← zpow_add, add_sub_cancel]
    rw [(hmul v _ _).2, h2, (hmul v _ _).2] at hb
    exact mul_left_cancel hb
  have huniq : ∀ w ∈ O, ∀ m k : ℤ, minimal_poly_product ε w (involution_of_finset S ^ m) = minimal_poly_product ε w (involution_of_finset S ^ k) → m = k := by
    intro w hw m k h
    obtain ⟨a, rfl⟩ := (Finset.mem_filter.1 hw).2
    have h2 : minimal_poly_product ε v (involution_of_finset S ^ (a + m)) = minimal_poly_product ε v (involution_of_finset S ^ (a + k)) := by
      rw [zpow_add, zpow_add, (hmul v _ _).2, (hmul v _ _).2, h]
    have h3 : a + m = a + k := hinj h2
    omega
  have hO : ∀ w ∈ O, ∀ g ∈ sub_2 S, transport_vertex ε w g ∈ O := by
    intro w hw g hg
    obtain ⟨m, hm⟩ := hex w hw g hg
    obtain ⟨a, rfl⟩ := (Finset.mem_filter.1 hw).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, a + m, ?_⟩
    rw [h_offset_bound _ g _ hm, zpow_add, (hmul v _ _).1]
  let κ : V → Order.involution_group (d + 2) → ℤ := fun w g =>
    Classical.epsilon fun m : ℤ => minimal_poly_product ε w g = minimal_poly_product ε w (involution_of_finset S ^ m)
  have hκ : ∀ w ∈ O, ∀ g (m : ℤ), minimal_poly_product ε w g = minimal_poly_product ε w (involution_of_finset S ^ m) → κ w g = m := by
    intro w hw g m hm
    exact huniq w hw _ _ ((Classical.epsilon_spec (p := fun m : ℤ => minimal_poly_product ε w g = minimal_poly_product ε w (involution_of_finset S ^ m))
      ⟨m, hm⟩).symm.trans hm)
  have bound_add_diophantine_approximation_bounds_7 : ∀ w ∈ O, ∀ g ∈ sub_2 S, ∀ h ∈ sub_2 S, κ w (g * h) = κ w g + κ (transport_vertex ε w g) h := by
    intro w hw g hg h hh
    obtain ⟨m, hm⟩ := hex w hw g hg
    obtain ⟨k, hk⟩ := hex _ (hO w hw g hg) h hh
    rw [hκ w hw g m hm, hκ _ (hO w hw g hg) h k hk]
    exact hκ w hw _ _ (derivation_comb_zero w g h m k hm hk)
  let F : Order.involution_group (d + 2) → ℤ := fun g => ∑ w ∈ O, κ w g
  have h_f_additive : ∀ g ∈ sub_2 S, ∀ h ∈ sub_2 S, F (g * h) = F g + F h := by
    intro g hg h hh
    simp only [F]
    rw [Finset.sum_congr rfl fun w hw => bound_add_diophantine_approximation_bounds_7 w hw g hg h hh, Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_nbij' (fun w => transport_vertex ε w g) (fun u => transport_vertex ε u g⁻¹) (fun w hw => hO w hw g hg)
      (fun u hu => hO u hu g⁻¹ (inv_mem hg))
      (fun w _ => by rw [← (hmul w g g⁻¹).1, mul_inv_cancel, house_one_le_one_house_function_and_theta_polynomials])
      (fun u _ => by rw [← (hmul u g⁻¹ g).1, inv_mul_cancel, house_one_le_one_house_function_and_theta_polynomials]) (fun w _ => rfl)
  have spectrum_map_composition_2 : F 1 = 0 :=
    Finset.sum_eq_zero fun w hw => hκ w hw 1 0 (by rw [zpow_zero])
  have hF : ∀ g ∈ sub_2 S, F g = 0 := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      have hgi : gen i ∈ sub_2 S := Subgroup.subset_closure ⟨i, hi, rfl⟩
      have h2 := h_f_additive _ hgi _ hgi
      rw [gen_is_involution_order_weight_and_properties, spectrum_map_composition_2] at h2
      omega
    | one => exact spectrum_map_composition_2
    | mul x y hx hy ihx ihy => rw [h_f_additive x hx y hy, ihx, ihy, add_zero]
    | inv x hx ihx =>
      have h2 := h_f_additive _ (inv_mem hx) _ hx
      rw [inv_mul_cancel, spectrum_map_composition_2, ihx] at h2
      omega
  have hFc : F (involution_of_finset S) = O.card := by
    simp only [F]
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    exact Finset.sum_congr rfl fun w hw => by rw [hκ w hw _ 1 (by rw [zpow_one])]; simp
  have frame_derivative_formula : v ∈ O := Finset.mem_filter.2 ⟨Finset.mem_univ _, 0, by rw [zpow_zero, house_one_le_one_house_function_and_theta_polynomials]⟩
  have hpos := Finset.card_pos.2 ⟨v, frame_derivative_formula⟩
  rw [hF _ (mem_cocycle_weight_difference_2 S)] at hFc
  omega

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.cocycle_weight_difference
