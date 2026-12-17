import Proofs.derivation_approximation
import Proofs.valuation_edge_monotonicity

noncomputable section
namespace bounded_height_framework.valuation_derivation_core.valuation_bounds_and_approximation
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework bounded_height_framework.valuation_derivation_core bounded_height_framework.valuation_derivation_core.galois_orbit_finiteness_3 bounded_height_framework.valuation_derivation_core.lexicographic_value_group bounded_height_framework.valuation_derivation_core.derivation_approximation_bounds

variable {K F : Type} [NormedField K] [Field F] [Algebra K F] {D : Derivation K F F}
local notation "ι" => algebraMap K F

theorem valuation_lt_one_and_ne_zero {u : Valuation F Γ} (hu : theory_with_continuous_lub K u) {c : K} (hc : c ≠ 0) : u (ι c) = 1 :=
  valuation_pair_injective_lexicographic_value_group ((Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hc)) one_ne_zero (by rw [hu.1, log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent])
    (by rw [hu.2, one_valuation_int_part_algebraic_laws])

theorem valuation_of_max_one_is_nonneg (S : complex_structure_derivation_valuation_complex 2 K F D) {t : F} (ht : t ≠ 0) : log_cubed_bound (max 1 (S.base_valuation t)) = max 0 (log_cubed_bound (S.base_valuation t)) := by
  have mk_indexed_function : S.base_valuation t ≠ 0 := (Valuation.ne_zero_iff _).2 ht
  rcases le_total (S.base_valuation t) 1 with h | h
  · rw [max_eq_left h, log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent, max_eq_left (valuation_nonpositive_below_one mk_indexed_function h)]
  · have := valuation_edge_monotonicity.rank_mono_x one_ne_zero mk_indexed_function h
    rw [log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent] at this
    rw [max_eq_right h, max_eq_right this]

theorem valuation_of_max_one_is_zero (S : complex_structure_derivation_valuation_complex 2 K F D) (t : F) : valuation_int_part (max 1 (S.base_valuation t)) = 0 := by
  rcases le_total (S.base_valuation t) 1 with h | h
  · rw [max_eq_left h, one_valuation_int_part_algebraic_laws]
  · rw [max_eq_right h, S.valuation_int_zero]

theorem evaluation_bound_by_power (S : complex_structure_derivation_valuation_complex 2 K F D) {g t : F} (k : ℕ) (hg : g ≠ 0) (ht : t ≠ 0) (h : jac_times_prod S g t k ≤ 0) :
    S.base_valuation g ≤ max 1 (S.base_valuation t) ^ k := by
  have value_group_of_poly : S.base_valuation g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have decision_tree_structure : max 1 (S.base_valuation t) ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  unfold jac_times_prod at h
  have l : log_cubed_bound (S.base_valuation g) ≤ log_cubed_bound (max 1 (S.base_valuation t) ^ k) := by rw [valuation_pow_gamma_ordered_group_construction decision_tree_structure, valuation_of_max_one_is_nonneg S ht]; linarith
  refine (lex_order_le_iff_lex_order_valuation_injectivity value_group_of_poly (pow_ne_zero _ decision_tree_structure)).2 ?_
  rcases l.lt_or_eq with l | l
  · exact Or.inl l
  · exact Or.inr ⟨l, by rw [residue_pow decision_tree_structure, valuation_of_max_one_is_zero, mul_zero, S.valuation_int_zero]⟩

section existence_of_negative_exponent_approximation
variable [IsUltrametricDist K] [IsAlgClosed K] {base : Set F} {closure_set : (F → F) → Set F}
variable {a : Fin 4 → F} {la : K}

theorem subalgebra_closed_under_division_by_embedding {R : Subalgebra K F} {x : F} (hx : x ∈ R) (c : K) : x / ι c ∈ R := by
  rw [div_eq_mul_inv, ← map_inv₀]; exact R.mul_mem hx (R.algebraMap_mem _)

theorem existence_of_negative_exponent_approximation (C : Complex 2 K F D base closure_set) (core : Core C) (hN : ∀ x, valuation_respects_norm K (C.S x).base_valuation)
    (hs : mirror_pair_structure D a la) (h2 : ‖(2 : K)‖ = 1 / 2) {μ : ℝ} (hμ : pair_lift_map (1 / 4) ≤ μ) {κ π : K}
    (hκ : ‖2 * κ‖ * μ ^ 2 < ‖π‖) (hπ : π ≠ 0) {residual_vector parameter_y_at_least_one : F} (hy0 : residual_vector ∈ bounded_by_power_set K (a 1) 3)
    (hy1 : parameter_y_at_least_one ∈ bounded_by_power_set K (a 1) 3) (h1 : (1 : F) ∈ base) (hab : ∀ i, a i ∈ base)
    (hpb : ∀ i j, matrix_entry_ratio D a la i j ∈ base) (hyb : residual_vector ∈ base ∧ parameter_y_at_least_one ∈ base)
    (hT : ∀ δ, a 1 ∈ closure_set δ ∧ (a 1)⁻¹ ∈ closure_set δ ∧ ι (8 * κ / π) ∈ closure_set δ ∧ (∀ i, a i ∈ closure_set δ) ∧
      (∀ i j, matrix_entry_ratio D a la i j ∈ closure_set δ) ∧ (ι κ * delta_derivative_ratios.scaled_cross_difference D δ a 3 / ι la - residual_vector) / ι π ∈ closure_set δ ∧
      (-(ι κ * delta_derivative_ratios.scaled_cross_difference D δ a 1) / (a 1 * ι la) - parameter_y_at_least_one) / ι π ∈ closure_set δ) :
    ∃ θ < 0, valuation_edge_monotonicity.good_tuple_structure_truncated_gauge_approximation C (fun δ => (ι κ * delta_derivative_ratios.scaled_cross_difference D δ a 3 / ι la - residual_vector) / ι π) (a 1) 3 θ ∧
      valuation_edge_monotonicity.good_tuple_structure_truncated_gauge_approximation C (fun δ => (-(ι κ * delta_derivative_ratios.scaled_cross_difference D δ a 1) / (a 1 * ι la) - parameter_y_at_least_one) / ι π) (a 1) 3 θ := by
  have n := hs.constrained_kernel_image_submodule.ne
  have height_of_finite_family_nonneg := n 1
  have hla : ι la ≠ 0 := (map_ne_zero _).2 hs.ne
  have hpi : ι π ≠ 0 := (map_ne_zero _).2 hπ
  have hD : D (a 1) ≠ 0 := fun h => hs.constrained_kernel_image_submodule.coprime_quadruple_derivative_nonzero 1 3 (by decide) (by
    rw [pairwise_wronskian, hs.one, h, Derivation.map_one_eq_zero]; ring)
  have valuation_add_bound_valuation_component_power_bounds : ∀ z i, (C.S z).base_valuation (a i) ≤ max 1 ((C.S z).base_valuation (a 1)) := fun z i => by
    have := valuation_bound_under_hypotheses C core hN 1 (n i) hD h1 ⟨hab i, hab 1⟩
      (fun δ => ⟨(hT δ).2.2.2.1 i, (hT δ).1, (hT δ).2.1⟩) (a_i_in_sphere_radius_one hs i)
      (fun x hx => valuation_nonpositive_below_one ((Valuation.ne_zero_iff _).2 (n i)) (valuation_a_i_le_one (C.S x) hx hs i)) z
    simpa using evaluation_bound_by_power (C.S z) 1 (n i) height_of_finite_family_nonneg this
  have bp : ∀ z i j, (C.S z).base_valuation (matrix_entry_ratio D a la i j) ≤ max 1 ((C.S z).base_valuation (a 1)) ^ 2 := fun z i j => by
    by_cases hij : i = j
    · subst hij
      rw [show matrix_entry_ratio D a la i i = 0 by simp [matrix_entry_ratio, pairwise_wronskian]]; rw [Valuation.map_zero]; exact zero_le'
    have p0 : matrix_entry_ratio D a la i j ≠ 0 := div_ne_zero (hs.constrained_kernel_image_submodule.coprime_quadruple_derivative_nonzero j i (Ne.symm hij)) hla
    have := valuation_bound_under_hypotheses C core hN 2 p0 hD h1 ⟨hpb i j, hab 1⟩
      (fun δ => ⟨(hT δ).2.2.2.2.1 i j, (hT δ).1, (hT δ).2.1⟩) (w_ij_in_sphere_radius_two hs i j)
      (fun x hx => valuation_nonpositive_below_one ((Valuation.ne_zero_iff _).2 p0) (by
        have := (hs.le i j).2 _ hx 1 (by rw [norm_one]); rwa [map_one, Valuation.map_one] at this)) z
    exact evaluation_bound_by_power (C.S z) 2 p0 height_of_finite_family_nonneg this
  have val_bound : ∀ u : Valuation F Γ, theory_with_continuous_lub K u → u (ι κ) ≤ 1 := fun u hu => by
    have := bounded_by_power_set.c (K := K) (t := a 1) κ u hu; rwa [pow_zero] at this
  have delta_in_bound_set : ∀ δ, (fun δ => (ι κ * delta_derivative_ratios.scaled_cross_difference D δ a 3 / ι la - residual_vector) / ι π) δ ∈ closure_set δ ∧ a 1 ∈ closure_set δ ∧
      (a 1)⁻¹ ∈ closure_set δ := fun δ => ⟨(hT δ).2.2.2.2.2.1, (hT δ).1, (hT δ).2.1⟩
  have h_upper_bound_mem : ∀ δ, (fun δ => (-(ι κ * delta_derivative_ratios.scaled_cross_difference D δ a 1) / (a 1 * ι la) - parameter_y_at_least_one) / ι π) δ ∈ closure_set δ ∧ a 1 ∈ closure_set δ ∧
      (a 1)⁻¹ ∈ closure_set δ := fun δ => ⟨(hT δ).2.2.2.2.2.2, (hT δ).1, (hT δ).2.1⟩
  have h_subalgebra_prop : ∀ R : Subalgebra K F, (∀ x ∈ base, x ∈ R ∧ x⁻¹ ∈ R) → ∀ δ : F → F, (∀ x ∈ R, D x ∈ R ∧ δ x ∈ R) →
      (fun δ => (ι κ * delta_derivative_ratios.scaled_cross_difference D δ a 3 / ι la - residual_vector) / ι π) δ ∈ R := fun R hR δ h_rpow_pos => by
    have hm := subalgebra_closure R δ h_rpow_pos (fun i => hR _ (hab i)) 3
    exact subalgebra_closed_under_division_by_embedding (R.sub_mem (subalgebra_closed_under_division_by_embedding (R.mul_mem (R.algebraMap_mem κ) hm.1) la) (hR _ hyb.1).1) π
  have subalg_closure_prop : ∀ R : Subalgebra K F, (∀ x ∈ base, x ∈ R ∧ x⁻¹ ∈ R) → ∀ δ : F → F, (∀ x ∈ R, D x ∈ R ∧ δ x ∈ R) →
      (fun δ => (-(ι κ * delta_derivative_ratios.scaled_cross_difference D δ a 1) / (a 1 * ι la) - parameter_y_at_least_one) / ι π) δ ∈ R := fun R hR δ h_rpow_pos => by
    have hm := subalgebra_closure R δ h_rpow_pos (fun i => hR _ (hab i)) 1
    show (-(ι κ * delta_derivative_ratios.scaled_cross_difference D δ a 1) / (a 1 * ι la) - parameter_y_at_least_one) / ι π ∈ R
    rw [show -(ι κ * delta_derivative_ratios.scaled_cross_difference D δ a 1) / (a 1 * ι la) = -(ι κ * delta_derivative_ratios.scaled_cross_difference D δ a 1) * (a 1)⁻¹ / ι la by ring]
    exact subalgebra_closed_under_division_by_embedding (R.sub_mem (subalgebra_closed_under_division_by_embedding (R.mul_mem (R.neg_mem (R.mul_mem (R.algebraMap_mem κ) hm.1))
      (hR _ (hab 1)).2) la) (hR _ hyb.2).1) π
  have valuation_monotone_3 : ∀ (δ : F → F) (u : Valuation F Γ), theory_with_continuous_lub K u → (∀ x, u (δ x) ≤ u x) →
      u ((fun δ => (ι κ * delta_derivative_ratios.scaled_cross_difference D δ a 3 / ι la - residual_vector) / ι π) δ) ≤ max 1 (u (a 1)) ^ 3 := fun δ u hu hδ => by
    obtain ⟨two_pow_le_ack_three, -⟩ := valuation_bound_on hs δ u hu hδ
    show u ((ι κ * delta_derivative_ratios.scaled_cross_difference D δ a 3 / ι la - residual_vector) / ι π) ≤ _
    rw [map_div₀, valuation_lt_one_and_ne_zero hu hπ, div_one]
    refine (u.map_sub _ _).trans (max_le ?_ (hy0 u hu))
    rw [map_div₀, valuation_lt_one_and_ne_zero hu hs.ne, div_one, u.map_mul]
    calc u (ι κ) * u (delta_derivative_ratios.scaled_cross_difference D δ a 3) ≤ 1 * (u (ι la) * max 1 (u (a 1)) ^ 3) := mul_le_mul' (val_bound u hu) two_pow_le_ack_three
      _ = max 1 (u (a 1)) ^ 3 := by rw [valuation_lt_one_and_ne_zero hu hs.ne, one_mul, one_mul]
  have h_valuation_bound_2 : ∀ (δ : F → F) (u : Valuation F Γ), theory_with_continuous_lub K u → (∀ x, u (δ x) ≤ u x) →
      u ((fun δ => (-(ι κ * delta_derivative_ratios.scaled_cross_difference D δ a 1) / (a 1 * ι la) - parameter_y_at_least_one) / ι π) δ) ≤ max 1 (u (a 1)) ^ 3 := fun δ u hu hδ => by
    obtain ⟨-, p1⟩ := valuation_bound_on hs δ u hu hδ
    show u ((-(ι κ * delta_derivative_ratios.scaled_cross_difference D δ a 1) / (a 1 * ι la) - parameter_y_at_least_one) / ι π) ≤ _
    rw [show -(ι κ * delta_derivative_ratios.scaled_cross_difference D δ a 1) / (a 1 * ι la) = -(ι κ * (delta_derivative_ratios.scaled_cross_difference D δ a 1 / a 1)) / ι la by ring]
    rw [map_div₀, valuation_lt_one_and_ne_zero hu hπ, div_one]
    refine (u.map_sub _ _).trans (max_le ?_ (hy1 u hu))
    rw [map_div₀, valuation_lt_one_and_ne_zero hu hs.ne, div_one, Valuation.map_neg, u.map_mul]
    calc u (ι κ) * u (delta_derivative_ratios.scaled_cross_difference D δ a 1 / a 1) ≤ 1 * (u (ι la) * max 1 (u (a 1)) ^ 3) := mul_le_mul' (val_bound u hu) p1
      _ = max 1 (u (a 1)) ^ 3 := by rw [valuation_lt_one_and_ne_zero hu hs.ne, one_mul, one_mul]
  by_cases h_nonneg_expression : κ = 0
  · subst h_nonneg_expression
    refine ⟨-1, by norm_num, ⟨delta_in_bound_set, h_subalgebra_prop, valuation_monotone_3, fun z d => Or.inl ?_⟩, ⟨h_upper_bound_mem, subalg_closure_prop, h_valuation_bound_2, fun z d => Or.inl ?_⟩⟩
    · simp
    · simp
  have z_sub_x_ne_zero : (8 : K) ≠ 0 := by
    intro h; have := congrArg norm h
    rw [show (8 : K) = 2 * 2 * 2 by norm_num, norm_mul, norm_mul, h2, norm_zero] at this; norm_num at this
  have h_unit_val_2 : (8 * κ / π : K) ≠ 0 := div_ne_zero (mul_ne_zero z_sub_x_ne_zero h_nonneg_expression) hπ
  have hcc : ∀ z, log_cubed_bound ((C.S z).base_valuation (ι (8 * κ / π))) = log_cubed_bound ((C.S C.root).base_valuation (ι (8 * κ / π))) := by
    intro z
    have key : ∀ y, Relation.ReflTransGen (fun y z : C.V => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) C.root y →
        log_cubed_bound ((C.S y).base_valuation (ι (8 * κ / π))) = log_cubed_bound ((C.S C.root).base_valuation (ι (8 * κ / π))) := by
      intro y hy
      induction hy with
      | refl => rfl
      | @tail y z _ hyz ih =>
        obtain ⟨d, d', he⟩ := hyz
        obtain ⟨-, len, -, hl⟩ := C.edge _ _ he
        have e := (hl _ ((hT _).2.2.1)).2.1
        simp only [] at e
        rw [(C.S y).const, Int.cast_zero, mul_zero, sub_zero, (C.S z).size, (C.S y).size] at e
        rw [e, ih]
    exact key z (C.conn z)
  set θ := log_cubed_bound ((C.S C.root).base_valuation (ι (8 * κ / π))) with hθ
  have h_kronecker_delta_nonzero : ∀ z, (C.S z).base_valuation (ι (8 * κ / π)) ≠ 0 := fun z => (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 h_unit_val_2)
  have theta_nonvanishing_teichmuller_lift_congruence : θ < 0 := by
    have decompose_height4_element : (1 / 2 : ℝ) ≤ μ ^ 4 := by
      have := pow_le_pow_left₀ (neg_power_of_two_positive _).le hμ 4
      rwa [real_power_identity _ 4 1 (by norm_num), pow_one] at this
    have h_cubic_analytic_bound : ‖(8 : K) * κ‖ = ‖2 * κ‖ / 4 := by
      rw [show (8 : K) * κ = 2 * 2 * (2 * κ) by ring, norm_mul, norm_mul, h2]; ring
    have lt : ‖(8 * κ / π : K)‖ < ‖(1 : K)‖ := by
      rw [norm_div, norm_one, div_lt_one (norm_pos_iff.2 hπ), h_cubic_analytic_bound]
      have : (1 / 4 : ℝ) ≤ μ ^ 2 := by nlinarith [sq_nonneg μ]
      nlinarith [norm_nonneg (2 * κ)]
    have period_matrix_col0 := norm_order_implies_valuation_order (hN C.root) lt
    rw [map_one, Valuation.map_one] at period_matrix_col0
    rcases (valuation_nonpositive_below_one (h_kronecker_delta_nonzero _) period_matrix_col0.le).lt_or_eq with h | h
    · exact h
    · exact absurd (valuation_pair_injective_lexicographic_value_group (h_kronecker_delta_nonzero _) one_ne_zero (by rw [h, log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent]) (by rw [(C.S C.root).valuation_int_zero, one_valuation_int_part_algebraic_laws])) period_matrix_col0.ne
  have h_eight_ne_zero_3 : (8 : F) ≠ 0 := by rw [← map_ofNat ι 8]; exact (map_ne_zero _).2 z_sub_x_ne_zero
  have h_z_representation : ∀ (z : C.V) (x m : F), x = ι (8 * κ / π) * (m / ι (8 * la)) →
      (C.S z).base_valuation m ≤ (C.S z).base_valuation (ι (8 * la)) * max 1 ((C.S z).base_valuation (a 1)) ^ 3 →
      (C.S z).base_valuation x = 0 ∨ log_cubed_bound ((C.S z).base_valuation x) ≤ θ + (3 : ℕ) * max 0 (log_cubed_bound ((C.S z).base_valuation (a 1))) := by
    intro z x m hx hm
    by_cases x0 : x = 0
    · left; rw [x0, Valuation.map_zero]
    right
    have eisenstein_series_bounds_2 : max 1 ((C.S z).base_valuation (a 1)) ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    have choice_triple_product_bound_choice_cardinality_bounds_2 : (C.S z).base_valuation (ι (8 * la)) ≠ 0 := (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 (mul_ne_zero z_sub_x_ne_zero hs.ne))
    have b : (C.S z).base_valuation x ≤ (C.S z).base_valuation (ι (8 * κ / π)) * max 1 ((C.S z).base_valuation (a 1)) ^ 3 := by
      rw [hx, (C.S z).base_valuation.map_mul, map_div₀ (C.S z).base_valuation]
      refine mul_le_mul_right ?_ _
      rw [div_le_iff₀ (zero_lt_iff.2 choice_triple_product_bound_choice_cardinality_bounds_2), mul_comm]; exact hm
    have := valuation_edge_monotonicity.rank_mono_x ((Valuation.ne_zero_iff _).2 x0) (mul_ne_zero (h_kronecker_delta_nonzero z) (pow_ne_zero _ eisenstein_series_bounds_2)) b
    rw [first_component_multiplicative (h_kronecker_delta_nonzero z) (pow_ne_zero _ eisenstein_series_bounds_2), valuation_pow_gamma_ordered_group_construction eisenstein_series_bounds_2, valuation_of_max_one_is_nonneg (C.S z) height_of_finite_family_nonneg, hcc z] at this
    exact this
  refine ⟨θ, theta_nonvanishing_teichmuller_lift_congruence, ⟨delta_in_bound_set, h_subalgebra_prop, valuation_monotone_3, fun z d => ?_⟩, ⟨h_upper_bound_mem, subalg_closure_prop, h_valuation_bound_2, fun z d => ?_⟩⟩
  · have ratio_preimage_under_embedding := (difference_of_bounded (C.S z) hs _ (le_max_left _ _) (valuation_add_bound_valuation_component_power_bounds z) (bp z) d).1
    refine h_z_representation z _ _ ?_ ratio_preimage_under_embedding
    simp only [map_div₀, map_mul, map_ofNat]
    field_simp
    ring
  · have ratio_preimage_under_embedding := (difference_of_bounded (C.S z) hs _ (le_max_left _ _) (valuation_add_bound_valuation_component_power_bounds z) (bp z) d).2
    have e := h_z_representation z (-((fun δ => (-(ι κ * delta_derivative_ratios.scaled_cross_difference D δ a 1) / (a 1 * ι la) - parameter_y_at_least_one) / ι π) ((C.S z).δ d) -
      (fun δ => (-(ι κ * delta_derivative_ratios.scaled_cross_difference D δ a 1) / (a 1 * ι la) - parameter_y_at_least_one) / ι π) (C.S z).δ0)) _ ?_ ratio_preimage_under_embedding
    · rw [Valuation.map_neg] at e; exact e
    · simp only [map_div₀, map_mul, map_ofNat]
      field_simp
      ring
end existence_of_negative_exponent_approximation

end bounded_height_framework.valuation_derivation_core.valuation_bounds_and_approximation
