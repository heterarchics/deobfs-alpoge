module
public import Proofs.wronskian_bracket_expansion
public import Proofs.valuation_boundedness

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial IntermediateField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds valuation_height_bounds_4.matrix_filtration_data Finset
  weight_and_valuation_bounds

theorem final_conclusion_valuation_inequality : final_conclusion_heights_valuations_kahler := by
  intro hB hV _ G G' h_inj_result h_mem_4 hMod h_prod_eq_one F K _ _ _ _ 𝓑 P y g H hS
  classical
  obtain ⟨h_bounded, hG'⟩ := h_inj_result
  obtain ⟨hlt, -, -, hmono, h_growth_3, eval_sum_result, -⟩ := hB G h_bounded
  have hm : 𝓑.m + 1 ≤ g := by
    have h1 := hS.model.natDegree_eq
    rw [Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin] at h1
    rw [← h1]
    exact hS.degree.1
  have hH : 0 ≤ H := by
    have h0 : 0 ≤ max_coeff_nat_abs P := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => height_nonneg_height_reduction_main_theorem _
    exact h0.trans hS.height_le
  have hci : Fintype.card 𝓑.witt_polynomial_data_index_type ≤ g := hS.card_le
  set X := G^[9] g with h_ratio_quantity_eq
  have hGX : ∀ i ≤ 9, G^[i] g ≤ X := fun i hi => hmono i 9 g g hi le_rfl
  have x_lower_bound : 10 ^ 9 ≤ X := (eval_sum_result g).trans (hGX 3 (by norm_num))
  have sub_ne_zero_2 : X ^ 10 ≤ G' g :=
    ((h_growth_3 9 g X 10 le_rfl (le_trans (by norm_num) x_lower_bound)).2.2.1).trans
      ((hmono 10 99 g g (by norm_num) le_rfl).trans (hG' g))
  have h_g_le_x_2 : G g ≤ X := hGX 1 (by norm_num)
  have g2_le_inl : G (G g) ≤ X := hGX 2 (by norm_num)
  have h_g_pow_bound : G^[3] g ≤ X := hGX 3 (by norm_num)
  have field_descent_to_valuation : 1 ≤ G^[3] g := le_trans (by norm_num) (eval_sum_result g)
  have h_g_dominates : g < G g := hlt g
  have hX1 : 1 ≤ X := le_trans (by norm_num) x_lower_bound
  have h_idempotent_eq : X ≤ X ^ 10 := Nat.le_self_pow (by norm_num) X
  have x_le_g_prime : X ≤ G' g := h_idempotent_eq.trans sub_ne_zero_2
  have h_poly_degree_bound : X * (1 + X) ≤ G' g := by
    refine le_trans ?_ sub_ne_zero_2
    calc X * (1 + X) ≤ X * (X * X) := Nat.mul_le_mul_left _ (by nlinarith)
      _ = X ^ 3 := by ring
      _ ≤ X ^ 10 := Nat.pow_le_pow_right hX1 (by norm_num)
  have one_le_pow_bound : (1 : ℝ) ≤ G' g := by exact_mod_cast hX1.trans x_le_g_prime
  have matrix_left_inverse : H ≤ G' g * (1 + H) := by nlinarith
  have x_times_one_plus_h : (X : ℝ) * (1 + H) ≤ G' g * (1 + H) := by
    have : (X : ℝ) ≤ G' g := by exact_mod_cast x_le_g_prime
    nlinarith
  have hM' := hMod F K 𝓑 P y g H hS
  have e1 : ∀ a, ∃ c : Fin (𝓑.m + 1) → Option (Fin (𝓑.m + 1)) → F[X],
      (∀ l i, (c l i).natDegree ≤ X ∧ ∀ j, ht ((c l i).coeff j) ≤ X * (1 + H)) ∧
        𝓑.s a = ∑ l, ∑ i, aeval 𝓑.t (c l i) * 𝓑.ω l * 𝓑.basis_eval_none_gives_one i := fun a => (hM' a a).1
  have e2 : ∀ a, ∃ c : Fin (𝓑.m + 1) → Option (Fin (𝓑.m + 1)) → F[X],
      (∀ l i, (c l i).natDegree ≤ X ∧ ∀ j, ht ((c l i).coeff j) ≤ X * (1 + H)) ∧
        𝓑.t ^ 2 * 𝓑.s a =
          ∑ l, ∑ i, aeval 𝓑.t⁻¹ (c l i) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l) * 𝓑.basis_scaled_eval i :=
    fun a => (hM' a a).2.1
  have eval_rename_sum_inr_eq_aeval_map : ∀ a b, ∃ c : Fin (𝓑.m + 1) →
      Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) → F[X],
      (∀ l i, (c l i).natDegree ≤ X ∧ ∀ j, ht ((c l i).coeff j) ≤ X * (1 + H)) ∧
        𝓑.bracket_of_sections a b = ∑ l, ∑ i, aeval 𝓑.t (c l i) * 𝓑.ω l * triple_product_heights_valuations_kahler 𝓑.basis_eval_none_gives_one i :=
    fun a b => (hM' a b).2.2.1
  have bounded_rational_projection_from_linear_map : ∀ a b, ∃ c : Fin (𝓑.m + 1) →
      Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) → F[X],
      (∀ l i, (c l i).natDegree ≤ X ∧ ∀ j, ht ((c l i).coeff j) ≤ X * (1 + H)) ∧
        𝓑.t ^ 6 * 𝓑.bracket_of_sections a b =
          ∑ l, ∑ i, aeval 𝓑.t⁻¹ (c l i) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l) * triple_product_heights_valuations_kahler 𝓑.basis_scaled_eval i :=
    fun a b => (hM' a b).2.2.2
  choose cF hcF using e1
  choose nat_seq_to_real_seq h_is_integral_11 using e2
  choose power_of_two_bound_approximation_framework s_comp_c_eq using eval_rename_sum_inr_eq_aeval_map
  choose h_projection_2 h_proj_fn using bounded_rational_projection_from_linear_map
  have height_of_finite_family_nonneg : 𝓑.t ≠ 0 := fun h => 𝓑.transcendental (h ▸ isAlgebraic_zero)
  obtain ⟨h_f_def, h_monic_exists⟩ : ∃ f : Option (Fin (𝓑.m + 1)) → K, f = fun i => i.elim 𝓑.t 𝓑.ω := ⟨_, rfl⟩
  obtain ⟨exists_function, h_exists_option_fin⟩ : ∃ f : Option (Fin (𝓑.m + 1)) → K,
    f = fun i => i.elim 𝓑.t⁻¹ fun l => 𝓑.ω l / 𝓑.t ^ 𝓑.d l := ⟨_, rfl⟩
  obtain ⟨finite_subset_k0, h_all_in_k0_2⟩ : ∃ finite_subset_k0 : Finset K, finite_subset_k0 = univ.image h_f_def ∪ univ.image exists_function := ⟨_, rfl⟩
  obtain ⟨Ξ, h_stabilizer_3⟩ : ∃ Ξ : Finset K, Ξ = (finite_subset_k0 ∪ finite_subset_k0.image (· + 1)).filter fun u => 𝓑.D u ≠ 0 := ⟨_, rfl⟩
  have hD1 : ∀ u, 𝓑.D (u + 1) = 𝓑.D u := fun u => by
    rw [map_add, Derivation.map_one_eq_zero, add_zero]
  have h_in_xi_pair : ∀ u ∈ finite_subset_k0, 𝓑.D u ≠ 0 → u ∈ Ξ ∧ u + 1 ∈ Ξ := fun u hu hD => by
    subst h_stabilizer_3
    exact ⟨mem_filter.2 ⟨mem_union_left _ hu, hD⟩,
      mem_filter.2 ⟨mem_union_right _ (mem_image_of_mem (· + 1) hu), by rw [hD1]; exact hD⟩⟩
  have h_phi_in_intermediate_field : ∀ i, 𝓑.D (h_f_def i) ≠ 0 → h_f_def i ∈ Ξ ∧ h_f_def i + 1 ∈ Ξ := fun i =>
    h_in_xi_pair _ (by rw [h_all_in_k0_2]; exact mem_union_left _ (mem_image_of_mem h_f_def (mem_univ i)))
  have h_mem_iff_mul_eq_zero : ∀ i, 𝓑.D (exists_function i) ≠ 0 → exists_function i ∈ Ξ ∧ exists_function i + 1 ∈ Ξ := fun i =>
    h_in_xi_pair _ (by rw [h_all_in_k0_2]; exact mem_union_right _ (mem_image_of_mem exists_function (mem_univ i)))
  have h_card_bound_26 : Ξ.card ≤ 4 * (𝓑.m + 2) := by
    have h0 : finite_subset_k0.card ≤ 2 * (𝓑.m + 2) := by
      rw [h_all_in_k0_2]
      refine (card_union_le _ _).trans ?_
      refine (add_le_add card_image_le card_image_le).trans ?_
      simp only [card_univ, Fintype.card_option, Fintype.card_fin]
      omega
    rw [h_stabilizer_3]
    refine (card_filter_le _ _).trans ((card_union_le _ _).trans ?_)
    have := card_image_le (s := finite_subset_k0) (f := (· + 1))
    omega
  have hg1 : 1 ≤ g := by omega
  have h_thousand_le : g ≤ G g := h_g_dominates.le
  have hHG : H ≤ G g * (1 + H) := by
    have : (1 : ℝ) ≤ G g := by exact_mod_cast (show 1 ≤ G g by omega)
    nlinarith
  have r_nonneg := (h_mem_4 F K P 𝓑.t y 𝓑.D g H hS.model 𝓑.det_t_eq_one hS.degree hS.height_le).2
  have hR1 := (h_mem_4 F K P 𝓑.t y 𝓑.D (G g) (G g * (1 + H)) hS.model 𝓑.det_t_eq_one
    ⟨hS.degree.1.trans h_thousand_le, fun i => (hS.degree.2 i).trans h_thousand_le⟩ (hS.height_le.trans hHG)).2
  have scaling_factor_existence : homogeneous_eval_membership_relation F 𝓑.t y g H 𝓑.t := identity_height_bound hg1 hH
  have rω : ∀ l, homogeneous_eval_membership_relation F 𝓑.t y g H (𝓑.ω l) := fun l => (hS.basis l).1
  have r1 : homogeneous_eval_membership_relation F 𝓑.t y (G g) (G g * (1 + H)) 1 := by
    have := (hS.basis 0).1
    rw [𝓑.omega_zero_eq_one] at this
    exact condition_monotone_in_parameters this h_thousand_le hHG
  have h_membership : homogeneous_eval_membership_relation F 𝓑.t y g H 𝓑.t⁻¹ := by simpa using predicate_inverse_power (y := y) height_of_finite_family_nonneg (n := 1) hg1 hH
  have h_intro_64 : ∀ i, homogeneous_eval_membership_relation F 𝓑.t y (G g) (G g * (1 + H)) (h_f_def i) := by
    subst h_monic_exists
    rintro (_ | l)
    · exact condition_monotone_in_parameters scaling_factor_existence h_thousand_le hHG
    · exact condition_monotone_in_parameters (rω l) h_thousand_le hHG
  have hRI : ∀ i, homogeneous_eval_membership_relation F 𝓑.t y (G g) (G g * (1 + H)) (exists_function i) := by
    subst h_exists_option_fin
    rintro (_ | l)
    · exact condition_monotone_in_parameters h_membership h_thousand_le hHG
    · exact (r_nonneg _ _ (rω l) (predicate_inverse_power height_of_finite_family_nonneg (hS.degree_index_bound l) hH)).1 _ (.inr (.inl (div_eq_mul_inv _ _)))
  have h_hessian_eq : (G (G g) : ℝ) * (1 + G g * (1 + H)) ≤ G' g * (1 + H) := by
    have a1 : (G (G g) : ℝ) ≤ X := by exact_mod_cast g2_le_inl
    have a2 : (G g : ℝ) ≤ X := by exact_mod_cast h_g_le_x_2
    have a3 : ((X * (1 + X) : ℕ) : ℝ) ≤ G' g := by exact_mod_cast h_poly_degree_bound
    push_cast at a3
    have h_log_height_nonneg_2 : (0 : ℝ) ≤ X := Nat.cast_nonneg _
    calc (G (G g) : ℝ) * (1 + G g * (1 + H)) ≤ X * (1 + X * (1 + H)) := by gcongr
      _ ≤ X * (1 + X) * (1 + H) := by nlinarith [mul_nonneg h_log_height_nonneg_2 hH]
      _ ≤ G' g * (1 + H) := by gcongr
  have b_eval_ne_zero_and_mem : ∀ u ∈ Ξ, 𝓑.D u ≠ 0 ∧ homogeneous_eval_membership_relation F 𝓑.t y (G' g) (G' g * (1 + H)) u := by
    intro u hu
    rw [h_stabilizer_3, mem_filter] at hu
    refine ⟨hu.2, ?_⟩
    have hbase : ∀ v ∈ finite_subset_k0, homogeneous_eval_membership_relation F 𝓑.t y (G g) (G g * (1 + H)) v := by
      intro v boolean_component_weight
      rw [h_all_in_k0_2, mem_union, mem_image, mem_image] at boolean_component_weight
      rcases boolean_component_weight with ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩
      exacts [h_intro_64 i, hRI i]
    rcases mem_union.1 hu.1 with boolean_component_weight | boolean_component_weight
    · exact condition_monotone_in_parameters (hbase u boolean_component_weight) (h_g_le_x_2.trans x_le_g_prime)
        (by have : (G g : ℝ) ≤ G' g := by exact_mod_cast h_g_le_x_2.trans x_le_g_prime
            nlinarith)
    · obtain ⟨v, hv', rfl⟩ := mem_image.1 boolean_component_weight
      exact condition_monotone_in_parameters ((hR1 v 1 (hbase v hv') r1).1 (v + 1) (.inl rfl)) (g2_le_inl.trans x_le_g_prime) h_hessian_eq
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset F[X], Q =
      (univ.image fun x : Fin (𝓑.m + 1) × Fin (𝓑.m + 1) × Fin (𝓑.m + 1) =>
        𝓑.table x.1 x.2.1 x.2.2) ∪
      (univ.image fun x : 𝓑.witt_polynomial_data_index_type × Fin (𝓑.m + 1) × Option (Fin (𝓑.m + 1)) => cF x.1 x.2.1 x.2.2) ∪
      (univ.image fun x : 𝓑.witt_polynomial_data_index_type × Fin (𝓑.m + 1) × Option (Fin (𝓑.m + 1)) => nat_seq_to_real_seq x.1 x.2.1 x.2.2) ∪
      (univ.image fun x : 𝓑.witt_polynomial_data_index_type × 𝓑.witt_polynomial_data_index_type × Fin (𝓑.m + 1) ×
        (Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1))) =>
          power_of_two_bound_approximation_framework x.1 x.2.1 x.2.2.1 x.2.2.2) ∪
      (univ.image fun x : 𝓑.witt_polynomial_data_index_type × 𝓑.witt_polynomial_data_index_type × Fin (𝓑.m + 1) ×
        (Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1))) =>
          h_projection_2 x.1 x.2.1 x.2.2.1 x.2.2.2) := ⟨_, rfl⟩
  have pair_second_component : ∀ l l' a, 𝓑.table l l' a ∈ Q := fun l l' a => by
    rw [hQ]; simp only [mem_union, mem_image, mem_univ, true_and]
    exact .inl (.inl (.inl (.inl ⟨(l, l', a), rfl⟩)))
  have hQF : ∀ a l i, cF a l i ∈ Q := fun a l i => by
    rw [hQ]; simp only [mem_union, mem_image, mem_univ, true_and]
    exact .inl (.inl (.inl (.inr ⟨(a, l, i), rfl⟩)))
  have weighted_sum_def : ∀ a l i, nat_seq_to_real_seq a l i ∈ Q := fun a l i => by
    rw [hQ]; simp only [mem_union, mem_image, mem_univ, true_and]
    exact .inl (.inl (.inr ⟨(a, l, i), rfl⟩))
  have hQW : ∀ a b l i, power_of_two_bound_approximation_framework a b l i ∈ Q := fun a b l i => by
    rw [hQ]; simp only [mem_union, mem_image, mem_univ, true_and]
    exact .inl (.inr ⟨(a, b, l, i), rfl⟩)
  have h_in_q : ∀ a b l i, h_projection_2 a b l i ∈ Q := fun a b l i => by
    rw [hQ]; simp only [mem_union, mem_image, mem_univ, true_and]
    exact .inr ⟨(a, b, l, i), rfl⟩
  have hQp : ∀ p ∈ Q, p.natDegree ≤ X + 2 * g ∧ ∀ j, ht (p.coeff j) ≤ G' g * (1 + H) := by
    intro p hp
    rw [hQ] at hp
    simp only [mem_union, mem_image, mem_univ, true_and] at hp
    rcases hp with (((⟨x, rfl⟩ | ⟨x, rfl⟩) | ⟨x, rfl⟩) | ⟨x, rfl⟩) | ⟨x, rfl⟩
    · refine ⟨?_, fun j => (hS.table _ _ _ j).trans matrix_left_inverse⟩
      by_cases h0 : 𝓑.table x.1 x.2.1 x.2.2 = 0
      · rw [h0, natDegree_zero]; omega
      · have := 𝓑.hermite_degree_bound _ _ _ h0
        have := hS.degree_index_bound x.1
        have := hS.degree_index_bound x.2.1
        omega
    · exact ⟨((hcF _).1 _ _).1.trans (by omega), fun j => (((hcF _).1 _ _).2 j).trans x_times_one_plus_h⟩
    · exact ⟨((h_is_integral_11 _).1 _ _).1.trans (by omega), fun j => (((h_is_integral_11 _).1 _ _).2 j).trans x_times_one_plus_h⟩
    · exact ⟨((s_comp_c_eq _ _).1 _ _).1.trans (by omega), fun j => (((s_comp_c_eq _ _).1 _ _).2 j).trans x_times_one_plus_h⟩
    · exact ⟨((h_proj_fn _ _).1 _ _).1.trans (by omega), fun j => (((h_proj_fn _ _).1 _ _).2 j).trans x_times_one_plus_h⟩
  have h_dvd_count : 𝓑.m + 1 + 1 ≤ X := by omega
  have index_mul_le : 𝓑.m + 1 ≤ X := by omega
  have c_le_x : Fintype.card 𝓑.witt_polynomial_data_index_type ≤ X := by omega
  have h_roots_card_eq_degree : Q.card ≤ 5 * X ^ 6 := by
    have h_entropy_subadd : X ^ 3 ≤ X ^ 6 := Nat.pow_le_pow_right hX1 (by norm_num)
    have h_pow_le_pow_6 : X ^ 4 ≤ X ^ 6 := Nat.pow_le_pow_right hX1 (by norm_num)
    have c1 : (univ.image fun x : Fin (𝓑.m + 1) × Fin (𝓑.m + 1) × Fin (𝓑.m + 1) =>
        𝓑.table x.1 x.2.1 x.2.2).card ≤ X ^ 6 := by
      refine card_image_le.trans ?_
      simp only [card_univ, Fintype.card_prod, Fintype.card_fin]
      calc (𝓑.m + 1) * ((𝓑.m + 1) * (𝓑.m + 1)) ≤ X * (X * X) := by gcongr
        _ = X ^ 3 := by ring
        _ ≤ X ^ 6 := h_entropy_subadd
    have c2 : ∀ f : 𝓑.witt_polynomial_data_index_type → Fin (𝓑.m + 1) → Option (Fin (𝓑.m + 1)) → F[X],
        (univ.image fun x : 𝓑.witt_polynomial_data_index_type × Fin (𝓑.m + 1) × Option (Fin (𝓑.m + 1)) =>
          f x.1 x.2.1 x.2.2).card ≤ X ^ 6 := by
      intro f
      refine card_image_le.trans ?_
      simp only [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
      calc Fintype.card 𝓑.witt_polynomial_data_index_type * ((𝓑.m + 1) * (𝓑.m + 1 + 1)) ≤ X * (X * X) := by gcongr
        _ = X ^ 3 := by ring
        _ ≤ X ^ 6 := h_entropy_subadd
    have matrix_divisibility_implies_subspace_preservation : ∀ f : 𝓑.witt_polynomial_data_index_type → 𝓑.witt_polynomial_data_index_type → Fin (𝓑.m + 1) →
        Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) → F[X],
        (univ.image fun x : 𝓑.witt_polynomial_data_index_type × 𝓑.witt_polynomial_data_index_type × Fin (𝓑.m + 1) ×
          (Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1))) =>
            f x.1 x.2.1 x.2.2.1 x.2.2.2).card ≤ X ^ 6 := by
      intro f
      refine card_image_le.trans ?_
      simp only [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
      calc Fintype.card 𝓑.witt_polynomial_data_index_type * (Fintype.card 𝓑.witt_polynomial_data_index_type * ((𝓑.m + 1) *
            ((𝓑.m + 1 + 1) * ((𝓑.m + 1 + 1) * (𝓑.m + 1 + 1))))) ≤
            X * (X * (X * (X * (X * X)))) := by gcongr
        _ = X ^ 6 := by ring
    rw [hQ]
    have hU : ∀ s t : Finset F[X], (s ∪ t).card ≤ s.card + t.card := fun s t => card_union_le s t
    refine (hU _ _).trans ?_
    refine (Nat.add_le_add_right (hU _ _) _).trans ?_
    refine (Nat.add_le_add_right (Nat.add_le_add_right (hU _ _) _) _).trans ?_
    refine (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (hU _ _) _) _)
      _).trans ?_
    have := c2 cF
    have := c2 nat_seq_to_real_seq
    have := matrix_divisibility_implies_subspace_preservation power_of_two_bound_approximation_framework
    have := matrix_divisibility_implies_subspace_preservation h_projection_2
    omega
  obtain ⟨S, h_s_def_3⟩ : ∃ S : Finset F, S =
      Q.biUnion fun p => ((range (X + 2 * g + 1)).image p.coeff).filter (· ≠ 0) := ⟨_, rfl⟩
  have h_encard_le_card : S.card ≤ Q.card * (X + 2 * g + 1) := by
    rw [h_s_def_3]
    refine card_biUnion_le.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (X + 2 * g + 1) fun p _ => ?_).trans (by simp)
    exact (card_filter_le _ _).trans (card_image_le.trans (by simp))
  have hSp : ∀ c ∈ S, c ≠ 0 ∧ ht c ≤ G' g * (1 + H) := by
    intro c hc
    rw [h_s_def_3, mem_biUnion] at hc
    obtain ⟨p, hp, hc⟩ := hc
    rw [mem_filter, mem_image] at hc
    obtain ⟨⟨j, -, rfl⟩, hc0⟩ := hc
    exact ⟨hc0, (hQp p hp).2 j⟩
  have w_omega_bound : ∀ (w : AbsoluteValue F ℝ) (ν : ℝ), 0 ≤ ν → (∀ c ∈ S, w c ≤ ν) → ∀ p ∈ Q, ∀ j,
      w (p.coeff j) ≤ ν := by
    intro w ν hν h_sum_eq_10 p hp j
    by_cases h0 : p.coeff j = 0
    · rw [h0, map_zero]; exact hν
    by_cases hj : j ≤ X + 2 * g
    · refine h_sum_eq_10 _ ?_
      rw [h_s_def_3, mem_biUnion]
      exact ⟨p, hp, mem_filter.2 ⟨mem_image.2 ⟨j, mem_range.2 (by omega), rfl⟩, h0⟩⟩
    · exact absurd (coeff_eq_zero_of_natDegree_lt (by have := (hQp p hp).1; omega)) h0
  have hcard : Ξ.card + S.card ≤ G' g := by
    refine le_trans ?_ sub_ne_zero_2
    have h7 : X ≤ X ^ 7 := Nat.le_self_pow (by norm_num) X
    have h3 : 24 ≤ X ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left x_lower_bound 3)
    have h_fact_dvd : 24 * X ^ 7 ≤ X ^ 3 * X ^ 7 := Nat.mul_le_mul_right _ h3
    have hS' : S.card ≤ 5 * X ^ 6 * (4 * X) :=
      h_encard_le_card.trans (Nat.mul_le_mul h_roots_card_eq_degree (by omega))
    have e1 : 5 * X ^ 6 * (4 * X) = 20 * X ^ 7 := by ring
    have e2 : X ^ 10 = X ^ 3 * X ^ 7 := by ring
    rw [e1] at hS'
    rw [e2]
    omega
  refine ⟨Ξ, S, hcard, b_eval_ne_zero_and_mem, hSp, ?_⟩
  intro O H' hP h_last_hyp_3 w
  obtain ⟨closed_under_d, -, h_matrix_identity⟩ := hP
  have hO : is_valuative_ring_hom O := (hV F K).1 O
  have t_in_o : 𝓑.t ∈ O.1 := (h_matrix_identity _ (.inl rfl)).1
  have h_moller_result : ∀ l, 𝓑.ω l ∈ O.1 := fun l => (h_matrix_identity _ (.inr (.inr (.inl ⟨l, rfl⟩)))).1
  have h_derivation_vanishes : ∀ l, 𝓑.dual l ∈ O.1 := fun l => (h_matrix_identity _ (.inr (.inr (.inr ⟨l, rfl⟩)))).1
  have h_remainder_6 : ∀ a, 𝓑.s a ∈ O.1 := fun a => mul_mem (pow_mem t_in_o _) (h_derivation_vanishes _)
  have alg_map_in_oval : ∀ a b, 𝓑.bracket_of_sections a b ∈ O.1 := fun a b =>
    sub_mem (mul_mem (h_remainder_6 a) (closed_under_d _ (h_remainder_6 b))) (mul_mem (h_remainder_6 b) (closed_under_d _ (h_remainder_6 a)))
  have h_has_good_limit := h_prod_eq_one F K 𝓑 P y g H hS O w
  have hN : (𝓑.m + 1) * ((𝓑.m + 1 + 1) * ((X + 1) * G^[3] g * 1)) * G^[3] g ≤ G' g := by
    refine le_trans ?_ sub_ne_zero_2
    have h5 : 2 ≤ X ^ 5 := le_trans (by norm_num) (Nat.pow_le_pow_left x_lower_bound 5)
    calc (𝓑.m + 1) * ((𝓑.m + 1 + 1) * ((X + 1) * G^[3] g * 1)) * G^[3] g
        ≤ X * (X * ((2 * X) * X * 1)) * X := by gcongr; omega
      _ = 2 * X ^ 5 := by ring
      _ ≤ X ^ 5 * X ^ 5 := Nat.mul_le_mul_right _ h5
      _ = X ^ 10 := by ring
  have exp_nilpotent_intertiner : 1 + G^[3] g + G^[3] g ≤ G' g := by
    have h_sub_ne_zero : 3 * X ≤ X ^ 9 * X :=
      Nat.mul_le_mul_right _ (le_trans (by norm_num) (Nat.pow_le_pow_left x_lower_bound 9))
    have e : X ^ 10 = X ^ 9 * X := by ring
    omega
  have hsplit : ∀ ν : ℝ, 1 ≤ ν → (∀ c ∈ S, w c ≤ ν) → ∃ gen : Option (Fin (𝓑.m + 1)) → K,
      (∀ i, 𝓑.D (gen i) ≠ 0 → gen i ∈ Ξ ∧ gen i + 1 ∈ Ξ) ∧ ∃ i, 𝓑.D (gen i) ≠ 0 ∧
      (∀ a, absolute_value_bound_heights_valuations_kahler w ((𝓑.m + 1) * ((𝓑.m + 1 + 1) * ((X + 1) * G^[3] g * 1)) * G^[3] g)
        (valuation_apply_x O (𝓑.s a)) (ν ^ (1 + G^[3] g + G^[3] g) * w (valuation_apply_x O (𝓑.D (gen i) / gen i)))) ∧
      (ν = 1 → IsNonarchimedean w → ∃ u, (u = gen i ∨ u = gen i + 1) ∧ w (valuation_apply_x O u) = 1 ∧
        𝓑.D u = 𝓑.D (gen i) ∧ ∀ a b, w (valuation_apply_x O (𝓑.s a)) ≤ w (valuation_apply_x O (𝓑.D u)) ∧
          w (valuation_apply_x O (𝓑.bracket_of_sections a b)) ≤ w (valuation_apply_x O (𝓑.D u)) ^ 3) := by
    intro ν hν h_sum_eq_10
    have h_nonneg_5 : (0 : ℝ) ≤ ν := zero_le_one.trans hν
    have nu_positive := w_omega_bound w ν h_nonneg_5 h_sum_eq_10
    have h_main_apply_2 := h_has_good_limit ν hν (fun l l' a j => nu_positive _ (pair_second_component l l' a) j) t_in_o h_moller_result
    have h_growth_bound_4 : (1 : ℝ) ≤ ν ^ G^[3] g := one_le_pow₀ hν
    by_cases height_eq_one_when_in_ring : w (valuation_apply_x O 𝓑.t) ≤ 1
    · have hDF : ∀ i, 𝓑.D (h_f_def i) = 𝓑.basis_eval_none_gives_one i := by
        subst h_monic_exists
        rintro (_ | l)
        · exact 𝓑.det_t_eq_one
        · rfl
      have hgen : ∀ i, h_f_def i ∈ O.1 ∧ 𝓑.D (h_f_def i) ∈ O.1 ∧
          absolute_value_bound_heights_valuations_kahler w (G^[3] g) (valuation_apply_x O (h_f_def i)) (ν ^ G^[3] g) := by
        subst h_monic_exists
        rintro (_ | l)
        · refine ⟨t_in_o, ?_, unit_weight_bound w height_eq_one_when_in_ring field_descent_to_valuation h_growth_bound_4⟩
          change 𝓑.D 𝓑.t ∈ O.1
          rw [𝓑.det_t_eq_one]
          exact one_mem _
        · exact ⟨h_moller_result l, closed_under_d _ (h_moller_result l), h_main_apply_2.1 height_eq_one_when_in_ring l⟩
      obtain ⟨i, d_is_integral, h1, h2⟩ := main_bound_existence_weight_and_valuation_bounds 𝓑 hO w hν (n := X) t_in_o height_eq_one_when_in_ring (one_mem _)
        (by rw [valuative_ring_hom_one hO]; exact one_ne_zero) 𝓑.ω (fun l => ⟨h_moller_result l, h_main_apply_2.1 height_eq_one_when_in_ring l⟩) h_f_def
        𝓑.basis_eval_none_gives_one hgen
        (fun i => ⟨hDF i ▸ (hgen i).2.1, by rw [valuative_ring_hom_one hO, map_one, one_mul, hDF]⟩)
        ⟨none, by rw [hDF]; change valuation_apply_x O 1 ≠ 0; rw [valuative_ring_hom_one hO]; exact one_ne_zero⟩
        (fun i hD => h_last_hyp_3 _ (h_phi_in_intermediate_field i hD).1) h_remainder_6 alg_map_in_oval
        (fun a => ⟨cF a, fun l i => ⟨((hcF a).1 l i).1, nu_positive _ (hQF a l i)⟩,
          by rw [one_mul]; exact (hcF a).2⟩)
        (fun a b => ⟨power_of_two_bound_approximation_framework a b, fun l i => ⟨((s_comp_c_eq a b).1 l i).1, nu_positive _ (hQW a b l i)⟩,
          by rw [one_pow, one_mul]; exact (s_comp_c_eq a b).2⟩)
      exact ⟨h_f_def, h_phi_in_intermediate_field, i, d_is_integral, h1, h2⟩
    · have val_eq_one_x : 1 < w (valuation_apply_x O 𝓑.t) := lt_of_not_ge height_eq_one_when_in_ring
      have htv : valuation_apply_x O 𝓑.t ≠ 0 := fun h => by rw [h, map_zero] at val_eq_one_x; linarith
      obtain ⟨term_gurqzu, h_eval_inv⟩ := valuative_ring_hom_inv hO t_in_o htv
      have hxw : w (valuation_apply_x O 𝓑.t⁻¹) ≤ 1 := by
        rw [h_eval_inv, map_inv₀]
        exact inv_le_one_of_one_le₀ val_eq_one_x.le
      have h_derivation_2 : ∀ l, 𝓑.ω l / 𝓑.t ^ 𝓑.d l ∈ O.1 := fun l => by
        rw [div_eq_mul_inv, ← inv_pow]
        exact mul_mem (h_moller_result l) (pow_mem term_gurqzu _)
      have witt_vector_unit_2 : 𝓑.t ^ 2 * 𝓑.D 𝓑.t⁻¹ = algebraMap F K (-1) := by
        rw [Derivation.leibniz_inv, 𝓑.det_t_eq_one, smul_eq_mul, mul_one, map_neg, map_one, mul_neg,
          ← mul_pow, mul_inv_cancel₀ height_of_finite_family_nonneg, one_pow]
      have h_valuation_result : valuation_apply_x O (𝓑.t ^ 2) * valuation_apply_x O (𝓑.D 𝓑.t⁻¹) = -1 := by
        rw [← valuative_ring_hom_mul hO (pow_mem t_in_o 2) (closed_under_d _ term_gurqzu), witt_vector_unit_2, residue_map_on_base_field hO]
      have hgen : ∀ i, exists_function i ∈ O.1 ∧ 𝓑.D (exists_function i) ∈ O.1 ∧
          absolute_value_bound_heights_valuations_kahler w (G^[3] g) (valuation_apply_x O (exists_function i)) (ν ^ G^[3] g) := by
        subst h_exists_option_fin
        rintro (_ | l)
        · exact ⟨term_gurqzu, closed_under_d _ term_gurqzu, unit_weight_bound w hxw field_descent_to_valuation h_growth_bound_4⟩
        · exact ⟨h_derivation_2 l, closed_under_d _ (h_derivation_2 l), h_main_apply_2.2 val_eq_one_x.le l⟩
      have boolean_component_weight : ∀ i, 𝓑.basis_scaled_eval i ∈ O.1 ∧
          w (valuation_apply_x O (𝓑.basis_scaled_eval i)) = w (valuation_apply_x O (𝓑.t ^ 2)) * w (valuation_apply_x O (𝓑.D (exists_function i))) := by
        subst h_exists_option_fin
        rintro (_ | l)
        · refine ⟨one_mem _, ?_⟩
          change w (valuation_apply_x O 1) = w (valuation_apply_x O (𝓑.t ^ 2)) * w (valuation_apply_x O (𝓑.D 𝓑.t⁻¹))
          rw [← map_mul, h_valuation_result, valuative_ring_hom_one hO]
          simp
        · refine ⟨mul_mem (pow_mem t_in_o 2) (closed_under_d _ (h_derivation_2 l)), ?_⟩
          change w (valuation_apply_x O (𝓑.t ^ 2 * 𝓑.D (𝓑.ω l / 𝓑.t ^ 𝓑.d l))) =
            w (valuation_apply_x O (𝓑.t ^ 2)) * w (valuation_apply_x O (𝓑.D (𝓑.ω l / 𝓑.t ^ 𝓑.d l)))
          rw [valuative_ring_hom_mul hO (pow_mem t_in_o 2) (closed_under_d _ (h_derivation_2 l)), map_mul]
      have hpos : ∃ i, valuation_apply_x O (𝓑.D (exists_function i)) ≠ 0 := ⟨none, by
        subst h_exists_option_fin
        change valuation_apply_x O (𝓑.D 𝓑.t⁻¹) ≠ 0
        intro h
        rw [h, mul_zero] at h_valuation_result
        norm_num at h_valuation_result⟩
      obtain ⟨i, d_is_integral, h1, h2⟩ := main_bound_existence_weight_and_valuation_bounds 𝓑 hO w hν (n := X) term_gurqzu hxw (pow_mem t_in_o 2)
        (by rw [valuative_ring_hom_pow hO t_in_o]; exact pow_ne_zero _ htv) (fun l => 𝓑.ω l / 𝓑.t ^ 𝓑.d l)
        (fun l => ⟨h_derivation_2 l, h_main_apply_2.2 val_eq_one_x.le l⟩) exists_function 𝓑.basis_scaled_eval hgen boolean_component_weight hpos
        (fun i hD => h_last_hyp_3 _ (h_mem_iff_mul_eq_zero i hD).1) h_remainder_6 alg_map_in_oval
        (fun a => ⟨nat_seq_to_real_seq a, fun l i => ⟨((h_is_integral_11 a).1 l i).1, nu_positive _ (weighted_sum_def a l i)⟩, (h_is_integral_11 a).2⟩)
        (fun a b => ⟨h_projection_2 a b, fun l i => ⟨((h_proj_fn a b).1 l i).1, nu_positive _ (h_in_q a b l i)⟩,
          by rw [← pow_mul]; exact (h_proj_fn a b).2⟩)
      exact ⟨exists_function, h_mem_iff_mul_eq_zero, i, d_is_integral, h1, h2⟩
  refine ⟨fun ν hν h_sum_eq_10 => ?_, fun hw hS1 => ?_⟩
  · obtain ⟨gen, hmem, i, d_is_integral, h1, -⟩ := hsplit ν hν h_sum_eq_10
    refine ⟨gen i, (hmem i d_is_integral).1, fun a => monotone_in_N_B w (h1 a) hN ?_
      (mul_nonneg (pow_nonneg (zero_le_one.trans hν) _) (w.nonneg _))⟩
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hν exp_nilpotent_intertiner) (w.nonneg _)
  · obtain ⟨gen, hmem, i, d_is_integral, -, h2⟩ := hsplit 1 le_rfl hS1
    obtain ⟨u, hu, hu1, -, hb⟩ := h2 rfl hw
    refine ⟨u, ?_, hu1, hb⟩
    rcases hu with rfl | rfl
    exacts [(hmem i d_is_integral).1, (hmem i d_is_integral).2]

end valuation_height_bounds_4.heights_valuations_kahler
