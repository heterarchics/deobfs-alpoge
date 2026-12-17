module
public import Proofs.local_diophantine_auxiliary
public import Proofs.ring_filtration_operations
public import Proofs.poly_eval_root_factorization
public import Proofs.integral_poly_norm_bounds

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_implications.Loc.field_extension_data
open Polynomial NumberField IsDedekindDomain bounded_height_framework.height_bound_implications.Core approximation_condition_weighted_triple_approximation

def bounded_height_integral_solution {γ ι : Type} (m a : (MvPolynomial (γ ⊕ ι) ℤ)[X]) (k e : ℕ) : Prop :=
  ∀ (J : ℝ) (c : γ → ℤ) (t : ι → ℚ), 1 ≤ J → (∀ g, negation_vector (c g) ≤ J) → (∀ l, Height.logHeight₁ (t l) ≤ k * J) →
    ∃ V : ℕ, 0 < V ∧ Real.log V ≤ e * J ∧ ∀ (L : Type) [Field L] [NumberField L] (x : L),
      eval_mod_p c (fun l => (t l : L)) x m = 0 → IsIntegral ℤ (V * eval_mod_p c (fun l => (t l : L)) x a) ∧
        house (V * eval_mod_p c (fun l => (t l : L)) x a) ≤ Real.exp (e * J)

def auxiliary_bound_at_G (G : ℕ) : ℕ := house_exp_exponent_formula G G G G G (2 ^ G) (2 ^ G)

theorem monic_polynomial_bounded_height_solution {γ ι : Type} [Fintype γ] [Fintype ι] {m a : (MvPolynomial (γ ⊕ ι) ℤ)[X]} {k G : ℕ} (hm : m.Monic)
    (h₁ : bounded_model_framework.poly_of_mv_poly_bounded_bounded_model_framework G m) (h₂ : bounded_model_framework.poly_of_mv_poly_bounded_bounded_model_framework G a) (hk : k ≤ G) (hι : Fintype.card ι ≤ G) :
    bounded_height_integral_solution m a k (auxiliary_bound_at_G G) := by
  intro J c t left_kernel_of_one_minus_eps hc ht
  obtain ⟨V, h0, hl, h⟩ := existence_integral_bounded_clearing γ ι m a k G (2 ^ G) (2 ^ G) hm (fun i => (h₁.2 i).1) (fun i => (h₂.2 i).1)
    (fun i => (h₁.2 i).2) (fun i => (h₂.2 i).2) J c t left_kernel_of_one_minus_eps hc ht
  have le : (house_exp_exponent_formula (Fintype.card ι) k G m.natDegree a.natDegree (2 ^ G) (2 ^ G) : ℝ) * J ≤ auxiliary_bound_at_G G * J := by
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (zero_le_one.trans left_kernel_of_one_minus_eps)
    have := h₁.1
    have := h₂.1
    unfold auxiliary_bound_at_G house_exp_exponent_formula
    gcongr
  exact ⟨V, h0, hl.trans le, fun L _ _ x hx => ⟨(h L x hx).1, (h L x hx).2.trans (Real.exp_le_exp.2 le)⟩⟩

theorem local_diophantine_approximation_degree_estimate (hNB : inverse_integral_element_bound) (h_image_subset : integral_scaling_implies_valuation_local_embedding_approximation) {γ σ ν η ζ φ : Type} [Fintype η] [Fintype ζ]
    (𝒜 : polynomial_data_structure γ (σ ⊕ ν) η ζ φ) (δ k : ℕ) (g : φ) {teichmuller_lift_zero_teichmuller_lift_aggregation scaled_product_param eB E e : ℕ} {mv_polynomial_split_var_equiv : η → ℕ} {sieve_normalization_constant eZ : ζ → ℕ}
    (hX : bounded_height_integral_solution 𝒜.W X k teichmuller_lift_zero_teichmuller_lift_aggregation) (hD : bounded_height_integral_solution 𝒜.W (C 𝒜.D) k scaled_product_param) (hB : bounded_height_integral_solution 𝒜.W (𝒜.be g) k eB)
    (hY : ∀ j, bounded_height_integral_solution 𝒜.W (𝒜.y g j) k (mv_polynomial_split_var_equiv j)) (hR : ∀ i, bounded_height_integral_solution (𝒜.substitution_preserves_property g i) X k (sieve_normalization_constant i))
    (morphism_evaluation_at_points : ∀ i, bounded_height_integral_solution (𝒜.substitution_preserves_property g i) (𝒜.off_diagonal_block g i) k (eZ i)) (hE : E = teichmuller_lift_zero_teichmuller_lift_aggregation + scaled_product_param + eB + ∑ j, mv_polynomial_split_var_equiv j + ∑ i, sieve_normalization_constant i + ∑ i, eZ i)
    (he : E + (3 + δ ^ 2 + Fintype.card ζ * δ ^ 2) * δ * (E + 1) ≤ e) : local_diophantine_approximation 𝒜 δ k g e := by
  classical
  intro J c t L _ _ _ ϑ existence_special_eigenvector
  obtain ⟨left_kernel_of_one_minus_eps, hc, ht⟩ := existence_special_eigenvector.size
  obtain ⟨h_eigenvector_exists, hWs, h_weight_bound_3, h_threshold_pos⟩ := existence_special_eigenvector.field
  obtain ⟨h_c_param, hD0, hsep⟩ := existence_special_eigenvector.with_forms_holds
  have hfin : Module.finrank ℚ L ≤ δ := by rw [← IsGalois.card_aut_eq_finrank ℚ L]; exact h_eigenvector_exists
  have j_squared_eq_neg_one : (0 : ℝ) ≤ J := by linarith
  obtain ⟨VX, left_kernel_membership, h_vx_prop, poly_inequality⟩ := hX J c t left_kernel_of_one_minus_eps hc ht
  obtain ⟨derivation_of_V_operator, h_discr_nonzero, kernel_of_one_minus_eps, h_third⟩ := hD J c t left_kernel_of_one_minus_eps hc ht
  obtain ⟨mf_from_group_finset, h_bound_5, h_prop_4, bounded_analytic⟩ := hB J c t left_kernel_of_one_minus_eps hc ht
  choose h_opaque_property left_kernel_choice h_left_kernel_8 poly_degree_bound using fun j => hY j J c t left_kernel_of_one_minus_eps hc ht
  choose vol_to_real h_kernel_elem left_kernel_data is_valuation_ring using fun i => hR i J c t left_kernel_of_one_minus_eps hc ht
  choose measurable_reduction h_kernel_choice h_morphism_7 v_measurable_wrt_z using fun i => morphism_evaluation_at_points i J c t left_kernel_of_one_minus_eps hc ht
  have tower_degree_lower_bound : mv_eval_with_integer_and_ring_vars c (polynomial_data_structure.scaled_base_point t L) 𝒜.D = ((mv_eval_with_integer_and_ring_vars c t 𝒜.D : ℚ) : L) := mv_polynomial_eval_commute_cast c t 𝒜.D
  have h_eval_ne_zero : ((mv_eval_with_integer_and_ring_vars c t 𝒜.D : ℚ) : L) ≠ 0 := Rat.cast_ne_zero.2 hD0
  have iX : ∀ y : L, eval_mod_p c (polynomial_data_structure.scaled_base_point t L) y 𝒜.W = 0 →
      IsIntegral ℤ ((VX : L) * y) ∧ house ((VX : L) * y) ≤ Real.exp (teichmuller_lift_zero_teichmuller_lift_aggregation * J) := by
    intro y hy
    have h := poly_inequality L y hy
    rwa [show eval_mod_p c (fun l => (t l : L)) y (X : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) = y from eval₂_X _ _] at h
  have iR : ∀ i (y : L), eval_mod_p c (polynomial_data_structure.scaled_base_point t L) y (𝒜.substitution_preserves_property g i) = 0 →
      IsIntegral ℤ ((vol_to_real i : L) * y) ∧ house ((vol_to_real i : L) * y) ≤ Real.exp (sieve_normalization_constant i * J) := by
    intro i y hy
    have h := is_valuation_ring i L y hy
    rwa [show eval_mod_p c (fun l => (t l : L)) y (X : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) = y from eval₂_X _ _] at h
  have total_index_bound : IsIntegral ℤ ((derivation_of_V_operator : L) * ((mv_eval_with_integer_and_ring_vars c t 𝒜.D : ℚ) : L)) ∧
      house ((derivation_of_V_operator : L) * ((mv_eval_with_integer_and_ring_vars c t 𝒜.D : ℚ) : L)) ≤ Real.exp (scaled_product_param * J) := by
    have h := h_third L ϑ h_threshold_pos
    rwa [show eval_mod_p c (fun l => (t l : L)) ϑ (C 𝒜.D) = ((mv_eval_with_integer_and_ring_vars c t 𝒜.D : ℚ) : L) from
      (eval₂_C _ _).trans (mv_polynomial_eval_commute_cast c t 𝒜.D)] at h
  obtain ⟨matrix_transform_vanishing, h_meromorphic_entries⟩ : ∃ P : L[X], P = 𝒜.W.map (mv_eval_with_integer_and_ring_vars c (polynomial_data_structure.scaled_base_point t L)) := ⟨_, rfl⟩
  obtain ⟨matrix_entrywise_polynomial_growth_bound, eq_inv_right⟩ : ∃ P : ζ → L[X], P = fun i => (𝒜.substitution_preserves_property g i).map (mv_eval_with_integer_and_ring_vars c (polynomial_data_structure.scaled_base_point t L)) := ⟨_, rfl⟩
  have h_monic_mapped : matrix_transform_vanishing.Monic := by rw [h_meromorphic_entries]; exact 𝒜.monic.1.map _
  have h_monic : ∀ i, (matrix_entrywise_polynomial_growth_bound i).Monic := fun i => by rw [eq_inv_right]; exact (𝒜.monic.2 g i).map _
  have h_splits_2 : matrix_transform_vanishing.Splits := by rw [h_meromorphic_entries]; exact hWs
  have h_poly_splits : ∀ i, (matrix_entrywise_polynomial_growth_bound i).Splits := fun i => by rw [eq_inv_right]; exact h_weight_bound_3 g i
  have h_roots_iff_eval_zero : ∀ y, y ∈ matrix_transform_vanishing.roots ↔ eval_mod_p c (polynomial_data_structure.scaled_base_point t L) y 𝒜.W = 0 := by
    intro y; rw [mem_roots h_monic_mapped.ne_zero, IsRoot.def, h_meromorphic_entries, eval_map]; rfl
  have roots_iff_eval_zero : ∀ i y, y ∈ (matrix_entrywise_polynomial_growth_bound i).roots ↔ eval_mod_p c (polynomial_data_structure.scaled_base_point t L) y (𝒜.substitution_preserves_property g i) = 0 := by
    intro i y; rw [mem_roots (h_monic i).ne_zero, IsRoot.def, eq_inv_right, eval_map]; rfl
  have h_is_unit_eval : IsUnit (mv_eval_with_integer_and_ring_vars c (polynomial_data_structure.scaled_base_point t L) 𝒜.D) := by rw [tower_degree_lower_bound]; exact isUnit_iff_ne_zero.2 h_eval_ne_zero
  have h_roots_nodup : matrix_transform_vanishing.roots.Nodup := by
    refine roots_nodup_of_nonzero_derivative h_monic_mapped.ne_zero fun y hy => ?_
    have hy' : eval_mod_p c (polynomial_data_structure.scaled_base_point t L) y 𝒜.W = 0 := (h_roots_iff_eval_zero y).1 ((mem_roots h_monic_mapped.ne_zero).2 hy)
    rw [h_meromorphic_entries, derivative_map, eval_map]
    exact ((h_c_param L (polynomial_data_structure.scaled_base_point t L) y h_is_unit_eval hy').1).ne_zero
  have h_roots_nodup_2 : ∀ i, (matrix_entrywise_polynomial_growth_bound i).roots.Nodup := by
    intro i
    refine nodup_roots ?_
    have h := Polynomial.Separable.map (f := algebraMap ℚ L) (hsep g i)
    rw [map_composition_int_to_rat_to_L] at h
    rw [eq_inv_right]; exact h
  obtain ⟨A, hA⟩ : ∃ s : Finset L, s = matrix_transform_vanishing.roots.toFinset := ⟨_, rfl⟩
  obtain ⟨true_side_finset, h_trans_3⟩ : ∃ s : ζ → Finset L, s = fun i => (matrix_entrywise_polynomial_growth_bound i).roots.toFinset := ⟨_, rfl⟩
  have mem_adjoin : ∀ y, y ∈ A ↔ eval_mod_p c (polynomial_data_structure.scaled_base_point t L) y 𝒜.W = 0 := by
    intro y; simp only [hA, Multiset.mem_toFinset, h_roots_iff_eval_zero]
  have h_t2_in_e : ∀ i y, y ∈ true_side_finset i ↔ eval_mod_p c (polynomial_data_structure.scaled_base_point t L) y (𝒜.substitution_preserves_property g i) = 0 := by
    intro i y; simp only [h_trans_3, Multiset.mem_toFinset, roots_iff_eval_zero]
  have h_card_pos : Fintype.card A ≤ δ := by
    rw [Fintype.card_coe, hA]
    refine (roots_finset_card_le_nat_degree matrix_transform_vanishing).trans ?_
    rw [h_meromorphic_entries]; exact natDegree_map_le.trans existence_special_eigenvector.deg.1
  have h_card_embeddings : ∀ i, Fintype.card (true_side_finset i) ≤ δ := by
    intro i
    rw [Fintype.card_coe, h_trans_3]
    refine (roots_finset_card_le_nat_degree (matrix_entrywise_polynomial_growth_bound i)).trans ?_
    rw [eq_inv_right]; exact natDegree_map_le.trans (existence_special_eigenvector.deg.2 g i)
  have h_iterate_growth_2 : ∀ i (a : A), eval_mod_p c (polynomial_data_structure.scaled_base_point t L) (a : L) (𝒜.sc_nnreal g i) ∈ true_side_finset i := fun i a =>
    (h_t2_in_e i _).2 ((h_c_param L (polynomial_data_structure.scaled_base_point t L) a h_is_unit_eval ((mem_adjoin a).1 a.2)).2 g i)
  obtain ⟨S, trivial_action, h_witness_31⟩ : ∃ S : (trivial_polynomial_system 𝒜 g c t).specialization_data_local_embedding_approximation (algebraMap ℚ L) A (fun i => true_side_finset i),
      (∀ a, S.Θ a = a) ∧ (∀ i σ', S.ρ i σ' = σ') := by
    refine ⟨⟨(fun a => (a : L)), (fun i σ' => (σ' : L)), (fun i a => ⟨_, h_iterate_growth_2 i a⟩),
      ⟨Subtype.val_injective, fun i => Subtype.val_injective⟩, ⟨?_, fun i => ?_⟩,
      (fun i a => eval_map_algebra_map_eq c t (𝒜.sc_nnreal g i) (a : L))⟩, fun _ => rfl, fun _ _ => rfl⟩
    · exact ((map_composition_int_to_rat_to_L c t 𝒜.W).trans h_meromorphic_entries.symm).trans (by subst hA; exact monic_splits_eq_prod_linear_factors h_monic_mapped h_splits_2 h_roots_nodup)
    · exact ((map_composition_int_to_rat_to_L c t (𝒜.substitution_preserves_property g i)).trans (congrFun eq_inv_right i).symm).trans
        (by subst h_trans_3; exact monic_splits_eq_prod_linear_factors (h_monic i) (h_poly_splits i) (h_roots_nodup_2 i))
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = ((E : ℝ) + 1) * J := ⟨_, rfl⟩
  have h_alg_indep_apply : 0 ≤ H := by rw [hH]; exact mul_nonneg (by positivity) j_squared_eq_neg_one
  have hK0 : 0 ≤ (δ : ℝ) * H := mul_nonneg (Nat.cast_nonneg _) h_alg_indep_apply
  have h_nonneg_product_19 : ∀ a : ℕ, a ≤ E → (a : ℝ) * J ≤ E * J := fun a ha =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast ha) j_squared_eq_neg_one
  have h_morphism_8 : ∀ a : ℕ, a ≤ E → Real.exp (a * J) + Real.exp (a * J) ≤ Real.exp H := by
    intro a ha
    have h2 : (2 : ℝ) ≤ Real.exp J := by linarith [Real.add_one_le_exp J]
    have h3 : Real.exp (a * J) * Real.exp J ≤ Real.exp H := by
      rw [← Real.exp_add, Real.exp_le_exp, hH]; linarith [h_nonneg_product_19 a ha]
    nlinarith [Real.exp_pos (a * J)]
  have h_exp_bound_5 : ∀ a : ℕ, a ≤ E → Real.exp (a * J) ≤ Real.exp H := fun a ha =>
    le_trans (by linarith [Real.exp_pos (a * J)]) (h_morphism_8 a ha)
  have hYE : ∀ j, mv_polynomial_split_var_equiv j + scaled_product_param ≤ E := fun j => by
    have h : mv_polynomial_split_var_equiv j ≤ ∑ j, mv_polynomial_split_var_equiv j := Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  have hRE : ∀ i, sieve_normalization_constant i ≤ E := fun i => by
    have h : sieve_normalization_constant i ≤ ∑ i, sieve_normalization_constant i := Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have h_pow_le_e : ∀ i, eZ i + scaled_product_param ≤ E := fun i => by
    have h : eZ i ≤ ∑ i, eZ i := Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have h_norm_convergence : ∀ p : A × A, ∃ N : ℕ, 0 < N ∧ Real.log N ≤ δ * H ∧ (p.1 ≠ p.2 →
      IsIntegral ℤ ((N : L) / ((VX : L) * ((p.1 : L) - p.2))) ∧
      ∀ τ : L →+* ℂ, Real.exp (-(δ * H)) ≤ ‖τ ((VX : L) * ((p.1 : L) - p.2))‖) := by
    intro p
    by_cases hp : p.1 = p.2
    · exact ⟨1, one_pos, by rw [Nat.cast_one, Real.log_one]; exact hK0, fun h => absurd hp h⟩
    · have h1 := iX p.1 ((mem_adjoin _).1 p.1.2)
      have h2 := iX p.2 ((mem_adjoin _).1 p.2.2)
      have hint : IsIntegral ℤ ((VX : L) * ((p.1 : L) - p.2)) := by rw [mul_sub]; exact h1.1.sub h2.1
      have kernel_nonzero : (VX : L) * ((p.1 : L) - p.2) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.2 left_kernel_membership.ne') (sub_ne_zero.2 fun h => hp (Subtype.ext h))
      have h_sum_nonneg : house ((VX : L) * ((p.1 : L) - p.2)) ≤ Real.exp H := by
        refine house_bound_by_embedding_norm (Real.exp_pos _).le fun φ => ?_
        rw [mul_sub, map_sub]
        refine (norm_sub_le _ _).trans ((add_le_add ((norm_le_house _ φ).trans h1.2)
          ((norm_le_house _ φ).trans h2.2)).trans (h_morphism_8 teichmuller_lift_zero_teichmuller_lift_aggregation (by omega)))
      obtain ⟨N, valuation_bound_submodule_2, log_abs_ideal_bound, h_norm_bound_11, h_witness_74⟩ := hNB L δ _ H hfin hint kernel_nonzero h_alg_indep_apply h_sum_nonneg
      exact ⟨N, valuation_bound_submodule_2, log_abs_ideal_bound, fun _ => ⟨h_norm_bound_11, h_witness_74⟩⟩
  choose approximation_height_bounds approx_height_bound h_approx_height h_norm_convergence using h_norm_convergence
  have h_reduction_bound : ∀ i (p : true_side_finset i × true_side_finset i), ∃ N : ℕ, 0 < N ∧ Real.log N ≤ δ * H ∧ (p.1 ≠ p.2 →
      IsIntegral ℤ ((N : L) / ((vol_to_real i : L) * ((p.1 : L) - p.2))) ∧
      ∀ τ : L →+* ℂ, Real.exp (-(δ * H)) ≤ ‖τ ((vol_to_real i : L) * ((p.1 : L) - p.2))‖) := by
    intro i p
    by_cases hp : p.1 = p.2
    · exact ⟨1, one_pos, by rw [Nat.cast_one, Real.log_one]; exact hK0, fun h => absurd hp h⟩
    · have h1 := iR i p.1 ((h_t2_in_e i _).1 p.1.2)
      have h2 := iR i p.2 ((h_t2_in_e i _).1 p.2.2)
      have hint : IsIntegral ℤ ((vol_to_real i : L) * ((p.1 : L) - p.2)) := by rw [mul_sub]; exact h1.1.sub h2.1
      have kernel_nonzero : (vol_to_real i : L) * ((p.1 : L) - p.2) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.2 (h_kernel_elem i).ne') (sub_ne_zero.2 fun h => hp (Subtype.ext h))
      have h_sum_nonneg : house ((vol_to_real i : L) * ((p.1 : L) - p.2)) ≤ Real.exp H := by
        refine house_bound_by_embedding_norm (Real.exp_pos _).le fun φ => ?_
        rw [mul_sub, map_sub]
        refine (norm_sub_le _ _).trans ((add_le_add ((norm_le_house _ φ).trans h1.2)
          ((norm_le_house _ φ).trans h2.2)).trans (h_morphism_8 (sieve_normalization_constant i) (hRE i)))
      obtain ⟨N, valuation_bound_submodule_2, log_abs_ideal_bound, h_norm_bound_11, h_witness_74⟩ := hNB L δ _ H hfin hint kernel_nonzero h_alg_indep_apply h_sum_nonneg
      exact ⟨N, valuation_bound_submodule_2, log_abs_ideal_bound, fun _ => ⟨h_norm_bound_11, h_witness_74⟩⟩
  choose reduction_step_distance_bound second_chosen_bound reduction_step_bound h_reduction_bound using h_reduction_bound
  obtain ⟨number_field_height_bounds_2, h_height_bound_10, h_height_bound_12, height_bound_4, term_nlltme⟩ := hNB L δ _ H hfin total_index_bound.1
    (mul_ne_zero (Nat.cast_ne_zero.2 h_discr_nonzero.ne') h_eval_ne_zero) h_alg_indep_apply (total_index_bound.2.trans (h_exp_bound_5 scaled_product_param (by omega)))
  have identity_in_set := bounded_analytic L ϑ h_threshold_pos
  have h_eval_ne_zero_14 : eval_mod_p c (polynomial_data_structure.scaled_base_point t L) ϑ (𝒜.be g) ≠ 0 := fun h => existence_special_eigenvector.ne g (by
    show eval_mod_p c (polynomial_data_structure.scaled_base_point t L) ϑ (𝒜.be g) / mv_eval_with_integer_and_ring_vars c (polynomial_data_structure.scaled_base_point t L) 𝒜.D = 0
    rw [h, zero_div])
  have h_deriv_exp_bound : (derivation_of_V_operator : ℝ) ≤ Real.exp (scaled_product_param * J) := nat_le_exp_nat h_discr_nonzero kernel_of_one_minus_eps
  have h_mf_le_exp : (mf_from_group_finset : ℝ) ≤ Real.exp (eB * J) := nat_le_exp_nat h_bound_5 h_prop_4
  have h_embedding_norm_bound : ∀ φ : L →+* ℂ, ‖φ ((derivation_of_V_operator : L) * ((mf_from_group_finset : L) * eval_mod_p c (polynomial_data_structure.scaled_base_point t L) ϑ (𝒜.be g)))‖ ≤
      Real.exp ((scaled_product_param + eB : ℕ) * J) := by
    intro φ
    rw [norm_nat_scalar_mul, Nat.cast_add, add_mul, Real.exp_add]
    exact mul_le_mul h_deriv_exp_bound ((norm_le_house _ φ).trans identity_in_set.2) (norm_nonneg _) (Real.exp_pos _).le
  obtain ⟨dyadic_lattice_vanishing, h_vanishing_4, h_third_5, h_vanishing, h_dyadic_vanish⟩ := hNB L δ _ H hfin ((isIntegral_natCast derivation_of_V_operator : IsIntegral ℤ (derivation_of_V_operator : L)).mul identity_in_set.1)
    (mul_ne_zero (Nat.cast_ne_zero.2 h_discr_nonzero.ne') (mul_ne_zero (Nat.cast_ne_zero.2 h_bound_5.ne') h_eval_ne_zero_14)) h_alg_indep_apply
    (house_bound_by_embedding_norm (Real.exp_pos _).le fun φ => (h_embedding_norm_bound φ).trans (h_exp_bound_5 _ (by omega)))
  obtain ⟨V, hV⟩ : ∃ V : ℕ, V = VX * derivation_of_V_operator * mf_from_group_finset * (∏ j, h_opaque_property j) * (∏ i, vol_to_real i) * (∏ i, measurable_reduction i) *
      (number_field_height_bounds_2 * dyadic_lattice_vanishing * (∏ p, approximation_height_bounds p) * ∏ i, ∏ p, reduction_step_distance_bound i p) := ⟨_, rfl⟩
  have indexed_family_pullback_along_sigma : 0 < ∏ j, h_opaque_property j := Finset.prod_pos fun j _ => left_kernel_choice j
  have growth_bound_extraction : 0 < ∏ i, vol_to_real i := Finset.prod_pos fun i _ => h_kernel_elem i
  have h_orthogonal_family_z : 0 < ∏ i, measurable_reduction i := Finset.prod_pos fun i _ => h_kernel_choice i
  have analytic_apply_shift : 0 < ∏ p, approximation_height_bounds p := Finset.prod_pos fun p _ => approx_height_bound p
  have h_prod_pos_2 : ∀ i, 0 < ∏ p, reduction_step_distance_bound i p := fun i => Finset.prod_pos fun p _ => second_chosen_bound i p
  have prod_pos_3 : 0 < ∏ i, ∏ p, reduction_step_distance_bound i p := Finset.prod_pos fun i _ => h_prod_pos_2 i
  have p1 : 0 < VX * derivation_of_V_operator := Nat.mul_pos left_kernel_membership h_discr_nonzero
  have p2 : 0 < VX * derivation_of_V_operator * mf_from_group_finset := Nat.mul_pos p1 h_bound_5
  have two_pow_le_ack_three : 0 < VX * derivation_of_V_operator * mf_from_group_finset * (∏ j, h_opaque_property j) := Nat.mul_pos p2 indexed_family_pullback_along_sigma
  have pow_four_le_two_pow : 0 < VX * derivation_of_V_operator * mf_from_group_finset * (∏ j, h_opaque_property j) * (∏ i, vol_to_real i) := Nat.mul_pos two_pow_le_ack_three growth_bound_extraction
  have primrec2_const_second : 0 < VX * derivation_of_V_operator * mf_from_group_finset * (∏ j, h_opaque_property j) * (∏ i, vol_to_real i) * (∏ i, measurable_reduction i) := Nat.mul_pos pow_four_le_two_pow h_orthogonal_family_z
  have q_bracket_bound : 0 < number_field_height_bounds_2 * dyadic_lattice_vanishing := Nat.mul_pos h_height_bound_10 h_vanishing_4
  have pm_identity : 0 < number_field_height_bounds_2 * dyadic_lattice_vanishing * (∏ p, approximation_height_bounds p) := Nat.mul_pos q_bracket_bound analytic_apply_shift
  have ev_negation_identity : 0 < number_field_height_bounds_2 * dyadic_lattice_vanishing * (∏ p, approximation_height_bounds p) * ∏ i, ∏ p, reduction_step_distance_bound i p := Nat.mul_pos pm_identity prod_pos_3
  have hV0 : 0 < V := by rw [hV]; exact Nat.mul_pos primrec2_const_second ev_negation_identity
  have dX : VX ∣ V := ⟨derivation_of_V_operator * mf_from_group_finset * (∏ j, h_opaque_property j) * (∏ i, vol_to_real i) * (∏ i, measurable_reduction i) *
      (number_field_height_bounds_2 * dyadic_lattice_vanishing * (∏ p, approximation_height_bounds p) * ∏ i, ∏ p, reduction_step_distance_bound i p), by rw [hV]; ring⟩
  have d_a_param : mf_from_group_finset * number_field_height_bounds_2 ∣ V := ⟨VX * derivation_of_V_operator * (∏ j, h_opaque_property j) * (∏ i, vol_to_real i) * (∏ i, measurable_reduction i) *
      (dyadic_lattice_vanishing * (∏ p, approximation_height_bounds p) * ∏ i, ∏ p, reduction_step_distance_bound i p), by rw [hV]; ring⟩
  have h_lattice_divisibility : dyadic_lattice_vanishing ∣ V := ⟨VX * derivation_of_V_operator * mf_from_group_finset * (∏ j, h_opaque_property j) * (∏ i, vol_to_real i) * (∏ i, measurable_reduction i) *
      (number_field_height_bounds_2 * (∏ p, approximation_height_bounds p) * ∏ i, ∏ p, reduction_step_distance_bound i p), by rw [hV]; ring⟩
  have imaginary_part_det : ∀ j, h_opaque_property j * number_field_height_bounds_2 ∣ V := fun j => by
    obtain ⟨m, hm⟩ : h_opaque_property j ∣ ∏ j, h_opaque_property j := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    exact ⟨VX * derivation_of_V_operator * mf_from_group_finset * m * (∏ i, vol_to_real i) * (∏ i, measurable_reduction i) * (dyadic_lattice_vanishing * (∏ p, approximation_height_bounds p) * ∏ i, ∏ p, reduction_step_distance_bound i p),
      by rw [hV, hm]; ring⟩
  have derivative_of_twist_at_zero : ∀ i, vol_to_real i ∣ V := fun i => by
    obtain ⟨m, hm⟩ : vol_to_real i ∣ ∏ i, vol_to_real i := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    exact ⟨VX * derivation_of_V_operator * mf_from_group_finset * (∏ j, h_opaque_property j) * m * (∏ i, measurable_reduction i) * (number_field_height_bounds_2 * dyadic_lattice_vanishing * (∏ p, approximation_height_bounds p) * ∏ i, ∏ p, reduction_step_distance_bound i p),
      by rw [hV, hm]; ring⟩
  have single_derivation : ∀ i, measurable_reduction i * number_field_height_bounds_2 ∣ V := fun i => by
    obtain ⟨m, hm⟩ : measurable_reduction i ∣ ∏ i, measurable_reduction i := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    exact ⟨VX * derivation_of_V_operator * mf_from_group_finset * (∏ j, h_opaque_property j) * (∏ i, vol_to_real i) * m * (dyadic_lattice_vanishing * (∏ p, approximation_height_bounds p) * ∏ i, ∏ p, reduction_step_distance_bound i p),
      by rw [hV, hm]; ring⟩
  have h_divides_v : ∀ p, approximation_height_bounds p ∣ V := fun p => by
    obtain ⟨m, hm⟩ : approximation_height_bounds p ∣ ∏ p, approximation_height_bounds p := Finset.dvd_prod_of_mem _ (Finset.mem_univ p)
    exact ⟨VX * derivation_of_V_operator * mf_from_group_finset * (∏ j, h_opaque_property j) * (∏ i, vol_to_real i) * (∏ i, measurable_reduction i) * (number_field_height_bounds_2 * dyadic_lattice_vanishing * m * ∏ i, ∏ p, reduction_step_distance_bound i p),
      by rw [hV, hm]; ring⟩
  have h_divides : ∀ i p, reduction_step_distance_bound i p ∣ V := fun i p => by
    obtain ⟨m₁, hm₁⟩ : (∏ p, reduction_step_distance_bound i p) ∣ ∏ i, ∏ p, reduction_step_distance_bound i p := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    obtain ⟨m₂, hm₂⟩ : reduction_step_distance_bound i p ∣ ∏ p, reduction_step_distance_bound i p := Finset.dvd_prod_of_mem _ (Finset.mem_univ p)
    exact ⟨VX * derivation_of_V_operator * mf_from_group_finset * (∏ j, h_opaque_property j) * (∏ i, vol_to_real i) * (∏ i, measurable_reduction i) * (number_field_height_bounds_2 * dyadic_lattice_vanishing * (∏ p, approximation_height_bounds p) * (m₂ * m₁)),
      by rw [hV, hm₁, hm₂]; ring⟩
  have hsq : ∀ s : Finset L, Fintype.card s ≤ δ → ∑ _p : s × s, (δ : ℝ) * H ≤ δ ^ 2 * (δ * H) := by
    intro s hs
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hK0
    rw [sq]; exact_mod_cast Nat.mul_le_mul hs hs
  have etale_lifting_3 : ∑ i, ∑ _p : true_side_finset i × true_side_finset i, (δ : ℝ) * H ≤ Fintype.card ζ * δ ^ 2 * (δ * H) := by
    calc ∑ i, ∑ _p : true_side_finset i × true_side_finset i, (δ : ℝ) * H ≤ ∑ _i : ζ, (δ : ℝ) ^ 2 * (δ * H) :=
          Finset.sum_le_sum fun i _ => hsq (true_side_finset i) (h_card_embeddings i)
      _ = Fintype.card ζ * δ ^ 2 * (δ * H) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h_alg_map_nonzero : (E : ℝ) * J = teichmuller_lift_zero_teichmuller_lift_aggregation * J + scaled_product_param * J + eB * J + ∑ j, (mv_polynomial_split_var_equiv j : ℝ) * J + ∑ i, (sieve_normalization_constant i : ℝ) * J +
      ∑ i, (eZ i : ℝ) * J := by
    rw [hE, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]; push_cast; ring
  have log_measure_bound : Real.log V ≤ E * J + (2 + δ ^ 2 + Fintype.card ζ * δ ^ 2) * (δ * H) := by
    have l1 := log_mul_le_add pow_four_le_two_pow h_orthogonal_family_z (log_mul_le_add two_pow_le_ack_three growth_bound_extraction (log_mul_le_add p2 indexed_family_pullback_along_sigma (log_mul_le_add p1 h_bound_5
      (log_mul_le_add left_kernel_membership h_discr_nonzero h_vx_prop kernel_of_one_minus_eps) h_prop_4) (log_finset_prod_le_sum Finset.univ left_kernel_choice h_left_kernel_8))
      (log_finset_prod_le_sum Finset.univ h_kernel_elem left_kernel_data)) (log_finset_prod_le_sum Finset.univ h_kernel_choice h_morphism_7)
    have q_times_H1_times_exp_le_H1_pi := log_mul_le_add pm_identity prod_pos_3 (log_mul_le_add q_bracket_bound analytic_apply_shift (log_mul_le_add h_height_bound_10 h_vanishing_4 h_height_bound_12 h_third_5)
      (log_finset_prod_le_sum Finset.univ approx_height_bound h_approx_height))
      (log_finset_prod_le_sum Finset.univ h_prod_pos_2 fun i => log_finset_prod_le_sum Finset.univ (second_chosen_bound i) (reduction_step_bound i))
    have l := log_mul_le_add primrec2_const_second ev_negation_identity l1 q_times_H1_times_exp_le_H1_pi
    rw [← hV] at l
    have hA2 := hsq A h_card_pos
    linarith
  have h_coeff_in_filter : E * J + (3 + δ ^ 2 + Fintype.card ζ * δ ^ 2) * (δ * H) ≤ (e : ℝ) * J := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (Nat.cast_le.2 he) j_squared_eq_neg_one)
    rw [hH]; push_cast; ring
  have h_deg : (1 : ℝ) ≤ 3 + δ ^ 2 + Fintype.card ζ * δ ^ 2 := by
    have h1 : (0 : ℝ) ≤ Fintype.card ζ * δ ^ 2 := by positivity
    nlinarith [sq_nonneg (δ : ℝ)]
  have log_bound_2 : ∀ a : ℕ, a ≤ E → (a : ℝ) * J + δ * H ≤ e * J := by
    intro a ha
    have := mul_le_mul_of_nonneg_right h_deg hK0
    linarith [h_nonneg_product_19 a ha]
  have sum_k_sq_bound : ∀ τ : L →+* ℂ, Real.exp (-(δ * H + scaled_product_param * J)) ≤ ‖τ ((mv_eval_with_integer_and_ring_vars c t 𝒜.D : ℚ) : L)‖ :=
    fun τ => exp_lower_bound_transfer h_deriv_exp_bound τ (term_nlltme τ)
  refine ⟨A, fun i => true_side_finset i, inferInstance, fun i => inferInstance, fun i => inferInstance, S,
    ⟨ϑ, (mem_adjoin ϑ).2 h_threshold_pos⟩, V, trivial_action _, h_card_pos, h_card_embeddings, hV0, ?_, ?_, ?_⟩
  · linarith [log_measure_bound]
  · intro w q hw
    dsimp only [trivial_polynomial_system, bounded_height_number_field_structure]
    simp only [trivial_action, h_witness_31, aeval_map_eq_helper_eval]
    refine ⟨⟨fun a => ?_, fun a a' h_le_trans => ?_⟩, fun i => ⟨fun σ' => ?_, fun σ' σ'' hσ => ?_⟩,
      fun a => ⟨?_, fun j => ?_⟩, fun i σ' => ?_, ?_⟩
    · exact h_image_subset L w q V _ hw hV0 (integral_divisibility_transfer dX (iX a ((mem_adjoin _).1 a.2)).1)
    · exact (valuation_bound_via_padic hw (approx_height_bound (a, a')) hV0 (h_divides_v (a, a'))
        (mul_ne_zero (Nat.cast_ne_zero.2 left_kernel_membership.ne') (sub_ne_zero.2 fun h => h_le_trans (Subtype.ext h)))
        (h_norm_convergence (a, a') h_le_trans).1).trans (valuation_integral_mul_le (isIntegral_natCast VX : IsIntegral ℤ (VX : L)) _)
    · exact h_image_subset L w q V _ hw hV0 (integral_divisibility_transfer (derivative_of_twist_at_zero i) (iR i σ' ((h_t2_in_e i _).1 σ'.2)).1)
    · exact (valuation_bound_via_padic hw (second_chosen_bound i (σ', σ'')) hV0 (h_divides i (σ', σ''))
        (mul_ne_zero (Nat.cast_ne_zero.2 (h_kernel_elem i).ne') (sub_ne_zero.2 fun h => hσ (Subtype.ext h)))
        (h_reduction_bound i (σ', σ'') hσ).1).trans
        (valuation_integral_mul_le (isIntegral_natCast (vol_to_real i) : IsIntegral ℤ (vol_to_real i : L)) _)
    · exact h_image_subset L w q V _ hw hV0 (integral_divisibility_transfer d_a_param
        (integral_product_quotient h_discr_nonzero h_eval_ne_zero (bounded_analytic L a ((mem_adjoin _).1 a.2)).1 height_bound_4))
    · exact h_image_subset L w q V _ hw hV0 (integral_divisibility_transfer (imaginary_part_det j)
        (integral_product_quotient h_discr_nonzero h_eval_ne_zero (poly_degree_bound j L a ((mem_adjoin _).1 a.2)).1 height_bound_4))
    · exact h_image_subset L w q V _ hw hV0 (integral_divisibility_transfer (single_derivation i)
        (integral_product_quotient h_discr_nonzero h_eval_ne_zero (v_measurable_wrt_z i L σ' ((h_t2_in_e i _).1 σ'.2)).1 height_bound_4))
    · have h := valuation_bound_via_padic hw h_vanishing_4 hV0 h_lattice_divisibility
        (mul_ne_zero (Nat.cast_ne_zero.2 h_discr_nonzero.ne') (mul_ne_zero (Nat.cast_ne_zero.2 h_bound_5.ne') h_eval_ne_zero_14)) h_vanishing
      have e1 : (derivation_of_V_operator : L) * ((mf_from_group_finset : L) * eval_mod_p c (polynomial_data_structure.scaled_base_point t L) ϑ (𝒜.be g)) =
          ((mf_from_group_finset : L) * ((derivation_of_V_operator : L) * ((mv_eval_with_integer_and_ring_vars c t 𝒜.D : ℚ) : L))) *
            (eval_mod_p c (polynomial_data_structure.scaled_base_point t L) ϑ (𝒜.be g) / ((mv_eval_with_integer_and_ring_vars c t 𝒜.D : ℚ) : L)) := by
        rw [mul_div_assoc', eq_div_iff h_eval_ne_zero]; ring
      rw [e1] at h
      exact h.trans (valuation_integral_mul_le ((isIntegral_natCast mf_from_group_finset : IsIntegral ℤ (mf_from_group_finset : L)).mul total_index_bound.1) _)
  · intro τ
    dsimp only [trivial_polynomial_system]
    simp only [trivial_action, h_witness_31, aeval_map_eq_helper_eval]
    refine ⟨fun a => ⟨?_, ?_, fun j => ?_, fun a' ha' => ?_⟩, fun i σ' => ⟨?_, ?_, fun σ'' hσ => ?_⟩, ?_⟩
    · exact (house_bound_implies_norm_bound left_kernel_membership (iX a ((mem_adjoin _).1 a.2)).2 τ).trans
        (Real.exp_le_exp.2 ((le_add_of_nonneg_right hK0).trans (log_bound_2 teichmuller_lift_zero_teichmuller_lift_aggregation (by omega))))
    · rw [map_div₀, norm_div]
      refine (div_exp_bound (house_bound_implies_norm_bound h_bound_5 (bounded_analytic L a ((mem_adjoin _).1 a.2)).2 τ) (sum_k_sq_bound τ)).trans
        (Real.exp_le_exp.2 ?_)
      have := log_bound_2 (eB + scaled_product_param) (by omega); push_cast at this; linarith
    · rw [map_div₀, norm_div]
      refine (div_exp_bound (house_bound_implies_norm_bound (left_kernel_choice j) (poly_degree_bound j L a ((mem_adjoin _).1 a.2)).2 τ)
        (sum_k_sq_bound τ)).trans (Real.exp_le_exp.2 ?_)
      have := log_bound_2 (mv_polynomial_split_var_equiv j + scaled_product_param) (hYE j); push_cast at this; linarith
    · have kernel_nonzero : a ≠ a' := fun h => ha' h.symm
      refine le_trans (Real.exp_le_exp.2 ?_)
        (exp_lower_bound_transfer (nat_le_exp_nat left_kernel_membership h_vx_prop) τ ((h_norm_convergence (a, a') kernel_nonzero).2 τ))
      have := log_bound_2 teichmuller_lift_zero_teichmuller_lift_aggregation (by omega); linarith
    · exact (house_bound_implies_norm_bound (h_kernel_elem i) (iR i σ' ((h_t2_in_e i _).1 σ'.2)).2 τ).trans
        (Real.exp_le_exp.2 ((le_add_of_nonneg_right hK0).trans (log_bound_2 (sieve_normalization_constant i) (hRE i))))
    · rw [map_div₀, norm_div]
      refine (div_exp_bound (house_bound_implies_norm_bound (h_kernel_choice i) (v_measurable_wrt_z i L σ' ((h_t2_in_e i _).1 σ'.2)).2 τ)
        (sum_k_sq_bound τ)).trans (Real.exp_le_exp.2 ?_)
      have := log_bound_2 (eZ i + scaled_product_param) (h_pow_le_e i); push_cast at this; linarith
    · have kernel_nonzero : σ' ≠ σ'' := fun h => hσ h.symm
      refine le_trans (Real.exp_le_exp.2 ?_)
        (exp_lower_bound_transfer (nat_le_exp_nat (h_kernel_elem i) (left_kernel_data i)) τ ((h_reduction_bound i (σ', σ'') kernel_nonzero).2 τ))
      have := log_bound_2 (sieve_normalization_constant i) (hRE i); linarith
    · have hden : (mf_from_group_finset : L) * ((derivation_of_V_operator : L) * ((mv_eval_with_integer_and_ring_vars c t 𝒜.D : ℚ) : L)) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.2 h_bound_5.ne') (mul_ne_zero (Nat.cast_ne_zero.2 h_discr_nonzero.ne') h_eval_ne_zero)
      have cons_le_sum_pairs : 0 < ‖τ ((mf_from_group_finset : L) * ((derivation_of_V_operator : L) * ((mv_eval_with_integer_and_ring_vars c t 𝒜.D : ℚ) : L)))‖ :=
        norm_pos_iff.2 ((map_ne_zero τ).2 hden)
      have boolean_component_weight : ‖τ ((mf_from_group_finset : L) * ((derivation_of_V_operator : L) * ((mv_eval_with_integer_and_ring_vars c t 𝒜.D : ℚ) : L)))‖ ≤ Real.exp ((eB + scaled_product_param : ℕ) * J) := by
        rw [norm_nat_scalar_mul, Nat.cast_add, add_mul, Real.exp_add]
        exact mul_le_mul h_mf_le_exp ((norm_le_house _ τ).trans total_index_bound.2) (norm_nonneg _) (Real.exp_pos _).le
      have e2 : eval_mod_p c (polynomial_data_structure.scaled_base_point t L) ϑ (𝒜.be g) / ((mv_eval_with_integer_and_ring_vars c t 𝒜.D : ℚ) : L) =
          (derivation_of_V_operator : L) * ((mf_from_group_finset : L) * eval_mod_p c (polynomial_data_structure.scaled_base_point t L) ϑ (𝒜.be g)) /
            ((mf_from_group_finset : L) * ((derivation_of_V_operator : L) * ((mv_eval_with_integer_and_ring_vars c t 𝒜.D : ℚ) : L))) := by
        rw [div_eq_div_iff h_eval_ne_zero hden]; ring
      show Real.exp (-(e * J)) ≤ ‖τ (eval_mod_p c (polynomial_data_structure.scaled_base_point t L) ϑ (𝒜.be g) / ((mv_eval_with_integer_and_ring_vars c t 𝒜.D : ℚ) : L))‖
      rw [e2, map_div₀, norm_div]
      refine le_trans (Real.exp_le_exp.2 ?_) (exp_neg_le_div (h_dyadic_vanish τ) cons_le_sum_pairs boolean_component_weight)
      have := log_bound_2 (eB + scaled_product_param) (by omega); push_cast at this ⊢; linarith

def explicit_error_bound (G : ℕ) : ℕ :=
  (3 + 3 * G) * auxiliary_bound_at_G (G + 1) + (3 + G ^ 2 + G * G ^ 2) * G * ((3 + 3 * G) * auxiliary_bound_at_G (G + 1) + 1)

theorem explicit_error_bound_realization (hNB : inverse_integral_element_bound) (h_image_subset : integral_scaling_implies_valuation_local_embedding_approximation) : local_property_e_family explicit_error_bound := by
  rintro γ σ ν η ζ φ _ _ _ _ _ 𝒜 δ k G g ⟨weighted_j_derivative, exponent_bound_approximation_framework, weighted_j_bound, h_b_le_y, -, h_framework, h_extra_37⟩ hG
  have up : ∀ {q : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]}, bounded_model_framework.poly_of_mv_poly_bounded_bounded_model_framework G q → bounded_model_framework.poly_of_mv_poly_bounded_bounded_model_framework (G + 1) q := fun h =>
    ⟨h.1.trans G.le_succ, fun i => (mv_polynomial_total_degree_filter _).mono (h.2 i) G.le_succ⟩
  have height_of_variable_algebraic_adjoin_dependence : bounded_model_framework.poly_of_mv_poly_bounded_bounded_model_framework (G + 1) (X : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) :=
    ⟨natDegree_X_le.trans (by omega), fun i => (mv_polynomial_total_degree_filter _).mono ((mv_polynomial_total_degree_filter _).filter_one_X.2 i) (by omega)⟩
  have base_parameter_b : bounded_model_framework.poly_of_mv_poly_bounded_bounded_model_framework G (C 𝒜.D) := ⟨by simp, fun i => by
    rw [coeff_C]
    split_ifs
    exacts [weighted_j_derivative, (mv_polynomial_total_degree_filter _).zero_2 G]⟩
  have val : ∀ {m a : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]}, m.Monic → bounded_model_framework.poly_of_mv_poly_bounded_bounded_model_framework G m → bounded_model_framework.poly_of_mv_poly_bounded_bounded_model_framework (G + 1) a →
      bounded_height_integral_solution m a k (auxiliary_bound_at_G (G + 1)) := fun hm h₁ h₂ =>
    monic_polynomial_bounded_height_solution hm (up h₁) h₂ (by omega) (by rw [Fintype.card_sum]; omega)
  refine local_diophantine_approximation_degree_estimate hNB h_image_subset 𝒜 δ k g (val 𝒜.monic.1 exponent_bound_approximation_framework height_of_variable_algebraic_adjoin_dependence) (val 𝒜.monic.1 exponent_bound_approximation_framework (up base_parameter_b)) (val 𝒜.monic.1 exponent_bound_approximation_framework (up (weighted_j_bound g)))
    (fun j => val 𝒜.monic.1 exponent_bound_approximation_framework (up (h_b_le_y g j))) (fun i => val (𝒜.monic.2 g i) (h_framework g i) height_of_variable_algebraic_adjoin_dependence)
    (fun i => val (𝒜.monic.2 g i) (h_framework g i) (up (h_extra_37 g i))) rfl ?_
  have h₁ : δ ≤ G := by omega
  have h₂ : Fintype.card ζ ≤ G := by omega
  have h₃ := Nat.mul_le_mul_right (auxiliary_bound_at_G (G + 1)) h₂
  have h₄ := Nat.mul_le_mul_right (auxiliary_bound_at_G (G + 1)) (by omega : Fintype.card η ≤ G)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, explicit_error_bound]
  gcongr <;> linarith

end bounded_height_framework.height_bound_implications.Loc.field_extension_data
