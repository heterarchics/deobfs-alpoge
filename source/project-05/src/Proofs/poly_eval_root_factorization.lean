module
public import Proofs.local_galois_implications
public import Proofs.padic_valuation_agreement

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_implications.Loc.approximation_condition_weighted_triple_approximation
open Polynomial NumberField IsDedekindDomain bounded_height_framework.height_bound_implications.Core bounded_height_framework.height_bound_implications.Loc

section Eval
variable {γ ι L : Type} [Field L] [CharZero L] (c : γ → ℤ) (t : ι → ℚ)

theorem algebra_map_comp_eval : (algebraMap ℚ L).comp (mv_eval_with_integer_and_ring_vars c t) = mv_eval_with_integer_and_ring_vars c (fun l => (t l : L)) := by
  refine MvPolynomial.ringHom_ext (fun r => by simp [mv_eval_with_integer_and_ring_vars]) (fun i => ?_)
  cases i <;> simp [mv_eval_with_integer_and_ring_vars]

theorem mv_polynomial_eval_commute_cast (p : MvPolynomial (γ ⊕ ι) ℤ) : mv_eval_with_integer_and_ring_vars c (fun l => (t l : L)) p = ((mv_eval_with_integer_and_ring_vars c t p : ℚ) : L) := by
  rw [← algebra_map_comp_eval c t, RingHom.comp_apply, eq_ratCast]

theorem map_composition_int_to_rat_to_L (p : (MvPolynomial (γ ⊕ ι) ℤ)[X]) :
    (p.map (mv_eval_with_integer_and_ring_vars c t)).map (algebraMap ℚ L) = p.map (mv_eval_with_integer_and_ring_vars c (fun l => (t l : L))) := by
  rw [Polynomial.map_map, algebra_map_comp_eval]

theorem eval_map_algebra_map_eq (p : (MvPolynomial (γ ⊕ ι) ℤ)[X]) (y : L) :
    (p.map (mv_eval_with_integer_and_ring_vars c t)).eval₂ (algebraMap ℚ L) y = eval_mod_p c (fun l => (t l : L)) y p := by
  rw [eval₂_map, algebra_map_comp_eval]; rfl

theorem aeval_map_eq_helper_eval (p : (MvPolynomial (γ ⊕ ι) ℤ)[X]) (y : L) :
    aeval y (p.map (mv_eval_with_integer_and_ring_vars c t)) = eval_mod_p c (fun l => (t l : L)) y p := by
  rw [aeval_def, eval_map_algebra_map_eq]
end Eval

section Roots
variable {L : Type} [Field L] [DecidableEq L]

theorem monic_splits_eq_prod_linear_factors {p : L[X]} (hm : p.Monic) (hs : p.Splits) (hn : p.roots.Nodup) :
    p = ∏ a : p.roots.toFinset, (X - C (a : L)) := by
  have e : (∏ a : p.roots.toFinset, (X - C (a : L))) = ∏ a ∈ p.roots.toFinset, (X - C a) :=
    Finset.prod_coe_sort p.roots.toFinset (fun a : L => (X - C a : L[X]))
  rw [e, Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.2 hn]
  exact (prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm (splits_iff_card_roots.1 hs)).symm

theorem roots_nodup_of_nonzero_derivative {p : L[X]} (hp : p ≠ 0) (h : ∀ a, p.IsRoot a → (derivative p).eval a ≠ 0) :
    p.roots.Nodup := by
  rw [Multiset.nodup_iff_count_le_one]
  intro a
  rw [count_roots]
  by_contra hlt
  obtain ⟨h1, h2⟩ := (one_lt_rootMultiplicity_iff_isRoot hp).1 (not_le.1 hlt)
  exact h a h1 h2

theorem roots_finset_card_le_nat_degree (p : L[X]) : p.roots.toFinset.card ≤ p.natDegree :=
  (Multiset.toFinset_card_le _).trans (card_roots' p)
end Roots

section Val
variable {L : Type} [Field L] [NumberField L]

theorem valuation_integral_element_bounded (w : well_typed_assignment L) {x : L} (hx : IsIntegral ℤ x) : w.valuation L x ≤ 1 :=
  w.valuation_le_one (⟨x, hx⟩ : 𝓞 L)

theorem integral_divisibility_transfer {K V : ℕ} (h : K ∣ V) {x : L} (hx : IsIntegral ℤ ((K : L) * x)) :
    IsIntegral ℤ ((V : L) * x) := by
  obtain ⟨m, rfl⟩ := h
  have := (isIntegral_natCast m : IsIntegral ℤ (m : L)).mul hx
  rw [Nat.cast_mul]
  convert this using 1
  ring

theorem integral_product_quotient {K N U : ℕ} (hU : 0 < U) {b d : L} (hd : d ≠ 0) (hb : IsIntegral ℤ ((K : L) * b))
    (hN : IsIntegral ℤ ((N : L) / ((U : L) * d))) : IsIntegral ℤ (((K * N : ℕ) : L) * (b / d)) := by
  have hU' : (U : L) ≠ 0 := Nat.cast_ne_zero.2 hU.ne'
  have := ((isIntegral_natCast U : IsIntegral ℤ (U : L)).mul hb).mul hN
  convert this using 1
  push_cast
  field_simp

theorem valuation_bound_via_padic {w : well_typed_assignment L} {q N V : ℕ} (hw : Over w q) (hN : 0 < N) (hV : 0 < V) (strong_approximation : N ∣ V)
    {x : L} (hx : x ≠ 0) (h_descent_approx : IsIntegral ℤ ((N : L) / x)) :
    w.valuation L ((q : L) ^ padicValNat q V) ≤ w.valuation L x := by
  have hle : padicValNat q N ≤ padicValNat q V := by
    rw [← Nat.factorization_def N hw.1, ← Nat.factorization_def V hw.1]
    exact (Nat.factorization_le_iff_dvd hN.ne' hV.ne').2 strong_approximation q
  have integral_valued_implies_bounded_denominator : w.valuation L (q : L) ≤ 1 := valuation_integral_element_bounded w (isIntegral_natCast q : IsIntegral ℤ (q : L))
  calc w.valuation L ((q : L) ^ padicValNat q V) = w.valuation L (q : L) ^ padicValNat q V := map_pow _ _ _
    _ ≤ w.valuation L (q : L) ^ padicValNat q N := pow_le_pow_right_of_le_one' integral_valued_implies_bounded_denominator hle
    _ = w.valuation L (N : L) := (valuation_of_nat_via_padic hw hN.ne').symm
    _ = w.valuation L x * w.valuation L ((N : L) / x) := by rw [← map_mul, mul_div_cancel₀ _ hx]
    _ ≤ w.valuation L x := mul_le_of_le_one_right' (valuation_integral_element_bounded w h_descent_approx)

theorem valuation_integral_mul_le {w : well_typed_assignment L} {u : L} (hu : IsIntegral ℤ u) (y : L) :
    w.valuation L (u * y) ≤ w.valuation L y := by
  rw [map_mul]; exact mul_le_of_le_one_left' (valuation_integral_element_bounded w hu)
end Val

section House
variable {L : Type} [Field L] [NumberField L]

theorem norm_le_house (x : L) (φ : L →+* ℂ) : ‖φ x‖ ≤ house x := norm_le_pi_norm (canonicalEmbedding L x) φ

theorem house_bound_by_embedding_norm {x : L} {B : ℝ} (hB : 0 ≤ B) (h : ∀ φ : L →+* ℂ, ‖φ x‖ ≤ B) : house x ≤ B :=
  (pi_norm_le_iff_of_nonneg hB).2 fun φ => h φ

theorem norm_nat_scalar_mul (V : ℕ) (x : L) (φ : L →+* ℂ) : ‖φ ((V : L) * x)‖ = V * ‖φ x‖ := by
  rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]

theorem house_bound_implies_norm_bound {V : ℕ} (hV : 0 < V) {x : L} {B : ℝ} (h : house ((V : L) * x) ≤ B)
    (φ : L →+* ℂ) : ‖φ x‖ ≤ B := by
  have h1 : ‖φ ((V : L) * x)‖ ≤ B := (norm_le_house _ φ).trans h
  rw [norm_nat_scalar_mul] at h1
  have hV1 : (1 : ℝ) ≤ V := by exact_mod_cast hV
  nlinarith [norm_nonneg (φ x)]

theorem exp_lower_bound_transfer {V : ℕ} {a b : ℝ} (main_result_instance_witt_vector_weight_filtration : (V : ℝ) ≤ Real.exp a) {y : L} (φ : L →+* ℂ)
    (h : Real.exp (-b) ≤ ‖φ ((V : L) * y)‖) : Real.exp (-(b + a)) ≤ ‖φ y‖ := by
  rw [norm_nat_scalar_mul] at h
  have h2 : Real.exp (-b) ≤ Real.exp a * ‖φ y‖ := h.trans (mul_le_mul_of_nonneg_right main_result_instance_witt_vector_weight_filtration (norm_nonneg _))
  rw [neg_add, Real.exp_add]
  calc Real.exp (-b) * Real.exp (-a) ≤ Real.exp a * ‖φ y‖ * Real.exp (-a) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = ‖φ y‖ := by rw [mul_comm (Real.exp a), mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
end House

section Real

theorem nat_le_exp_nat {V : ℕ} (hV : 0 < V) {a : ℝ} (h : Real.log V ≤ a) : (V : ℝ) ≤ Real.exp a := by
  rw [← Real.exp_log (Nat.cast_pos.2 hV)]; exact Real.exp_le_exp.2 h

theorem div_exp_bound {u v a b : ℝ} (hu : u ≤ Real.exp a) (boolean_component_weight : Real.exp (-b) ≤ v) : u / v ≤ Real.exp (a + b) := by
  have cons_le_sum_pairs : 0 < v := (Real.exp_pos _).trans_le boolean_component_weight
  calc u / v ≤ Real.exp a / v := div_le_div_of_nonneg_right hu cons_le_sum_pairs.le
    _ ≤ Real.exp a / Real.exp (-b) := div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) boolean_component_weight
    _ = Real.exp (a + b) := by rw [← Real.exp_sub, sub_neg_eq_add]

theorem exp_neg_le_div {u v a b : ℝ} (hu : Real.exp (-a) ≤ u) (cons_le_sum_pairs : 0 < v) (boolean_component_weight : v ≤ Real.exp b) :
    Real.exp (-(a + b)) ≤ u / v := by
  calc Real.exp (-(a + b)) = Real.exp (-a) / Real.exp b := by rw [neg_add, Real.exp_add, Real.exp_neg b, div_eq_mul_inv]
    _ ≤ Real.exp (-a) / v := div_le_div_of_nonneg_left (Real.exp_pos _).le cons_le_sum_pairs boolean_component_weight
    _ ≤ u / v := div_le_div_of_nonneg_right hu cons_le_sum_pairs.le

theorem log_mul_le_add {a b : ℕ} {x y : ℝ} (ha : 0 < a) (hb : 0 < b) (h1 : Real.log a ≤ x) (h2 : Real.log b ≤ y) :
    Real.log ((a * b : ℕ) : ℝ) ≤ x + y := by
  rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 ha.ne') (Nat.cast_ne_zero.2 hb.ne')]; linarith

theorem log_finset_prod_le_sum {ι : Type} (s : Finset ι) {f : ι → ℕ} {b : ι → ℝ} (hf : ∀ i, 0 < f i)
    (h : ∀ i, Real.log (f i) ≤ b i) : Real.log ((∏ i ∈ s, f i : ℕ) : ℝ) ≤ ∑ i ∈ s, b i := by
  rw [Nat.cast_prod, Real.log_prod (fun i _ => Nat.cast_ne_zero.2 (hf i).ne')]
  exact Finset.sum_le_sum fun i _ => h i
end Real

end bounded_height_framework.height_bound_implications.Loc.approximation_condition_weighted_triple_approximation

namespace bounded_height_framework.height_bound_implications.Loc
open Polynomial NumberField IsDedekindDomain bounded_height_framework.height_bound_implications.Core approximation_condition_weighted_triple_approximation

theorem local_prop_d_holds : loc_prop_d := by
  intro h_deriv_integrable_2 hNB h_image_subset γ σ ν η ζ φ _ _ _ _ _ 𝒜 δ k g
  classical
  obtain ⟨teichmuller_lift_zero_teichmuller_lift_aggregation, hX⟩ := h_deriv_integrable_2 γ (σ ⊕ ν) 𝒜.W X k 𝒜.monic.1
  obtain ⟨scaled_product_param, hD⟩ := h_deriv_integrable_2 γ (σ ⊕ ν) 𝒜.W (C 𝒜.D) k 𝒜.monic.1
  obtain ⟨eB, hB⟩ := h_deriv_integrable_2 γ (σ ⊕ ν) 𝒜.W (𝒜.be g) k 𝒜.monic.1
  choose mv_polynomial_split_var_equiv hY using fun j => h_deriv_integrable_2 γ (σ ⊕ ν) 𝒜.W (𝒜.y g j) k 𝒜.monic.1
  choose sieve_normalization_constant hR using fun i => h_deriv_integrable_2 γ (σ ⊕ ν) (𝒜.substitution_preserves_property g i) X k (𝒜.monic.2 g i)
  choose eZ morphism_evaluation_at_points using fun i => h_deriv_integrable_2 γ (σ ⊕ ν) (𝒜.substitution_preserves_property g i) (𝒜.off_diagonal_block g i) k (𝒜.monic.2 g i)
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = teichmuller_lift_zero_teichmuller_lift_aggregation + scaled_product_param + eB + ∑ j, mv_polynomial_split_var_equiv j + ∑ i, sieve_normalization_constant i + ∑ i, eZ i := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℕ, e = E + (3 + δ ^ 2 + Fintype.card ζ * δ ^ 2) * δ * (E + 1) := ⟨_, rfl⟩
  refine ⟨e, ?_⟩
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
  have h_coeff_in_filter : (e : ℝ) * J = E * J + (3 + δ ^ 2 + Fintype.card ζ * δ ^ 2) * (δ * H) := by
    rw [he, hH]; push_cast; ring
  have h_deg : (1 : ℝ) ≤ 3 + δ ^ 2 + Fintype.card ζ * δ ^ 2 := by
    have h1 : (0 : ℝ) ≤ Fintype.card ζ * δ ^ 2 := by positivity
    nlinarith [sq_nonneg (δ : ℝ)]
  have log_bound_2 : ∀ a : ℕ, a ≤ E → (a : ℝ) * J + δ * H ≤ e * J := by
    intro a ha
    rw [h_coeff_in_filter]
    have := mul_le_mul_of_nonneg_right h_deg hK0
    linarith [h_nonneg_product_19 a ha]
  have sum_k_sq_bound : ∀ τ : L →+* ℂ, Real.exp (-(δ * H + scaled_product_param * J)) ≤ ‖τ ((mv_eval_with_integer_and_ring_vars c t 𝒜.D : ℚ) : L)‖ :=
    fun τ => exp_lower_bound_transfer h_deriv_exp_bound τ (term_nlltme τ)
  refine ⟨A, fun i => true_side_finset i, inferInstance, fun i => inferInstance, fun i => inferInstance, S,
    ⟨ϑ, (mem_adjoin ϑ).2 h_threshold_pos⟩, V, trivial_action _, h_card_pos, h_card_embeddings, hV0, ?_, ?_, ?_⟩
  · rw [h_coeff_in_filter]; linarith [log_measure_bound]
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

end bounded_height_framework.height_bound_implications.Loc
