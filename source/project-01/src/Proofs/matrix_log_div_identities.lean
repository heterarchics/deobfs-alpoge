import Proofs.langlands_chamber_conditions

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open NumberField Module bounded_height_framework_2.V bounded_height_framework_2.algebraic_number_theory_minkowski bounded_height_framework_2.field_jacobian_criterion_main
open diophantine_approximation_height_bounds (ht)

namespace degree_bound_from_heights
variable {F : Type} [Field F]

theorem diagonal_entry_nonzero_matrix_log_division_identities (hD : irreducible_decomposition) {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) F)
    (τ : Fin n ≃ ι) (i : Fin n) : (cross_file_main_result M τ).2 i i ≠ 0 := by
  unfold cross_file_main_result
  split_ifs with h
  · obtain ⟨Y, B, h_y_b⟩ := hD F ι n M τ h
    have hF : bounded_lu_decomposition M τ _ _ := Classical.epsilon_spec
      (p := fun p : Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F => bounded_lu_decomposition M τ p.1 p.2)
      ⟨(Y, B), h_y_b⟩
    intro h0
    have h1 := hF.2.2.1 i
    rw [h0, zero_mul] at h1
    exact h i.succ h1.symm
  · simp

theorem log_of_product_quotient (w : AbsoluteValue F ℝ) {X P u v : F} (hX : X ≠ 0) (hP : P ≠ 0) (hu : u ≠ 0)
    (ratio_le_sum_cross : v ≠ 0) (D N p q : ℕ) :
    Real.log (w (X ^ D * P ^ N / (u ^ p * v ^ q))) =
      D * Real.log (w X) + N * Real.log (w P) - (p * Real.log (w u) + q * Real.log (w v)) := by
  have hX' := (w.pos hX).ne'
  have hP' := (w.pos hP).ne'
  have hu' := (w.pos hu).ne'
  have hv' := (w.pos ratio_le_sum_cross).ne'
  rw [map_div₀, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
    Real.log_div (mul_ne_zero (pow_ne_zero _ hX') (pow_ne_zero _ hP'))
      (mul_ne_zero (pow_ne_zero _ hu') (pow_ne_zero _ hv')),
    Real.log_mul (pow_ne_zero _ hX') (pow_ne_zero _ hP'),
    Real.log_mul (pow_ne_zero _ hu') (pow_ne_zero _ hv'),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]

theorem sum_linear_combination {ι : Type} (s : Finset ι) (f a b c m : ι → ℝ) (D N p : ℝ)
    (h : ∀ i ∈ s, f i = D * a i + N * b i - c i + p * m i) :
    ∑ i ∈ s, f i = D * ∑ i ∈ s, a i + N * ∑ i ∈ s, b i - ∑ i ∈ s, c i + p * ∑ i ∈ s, m i := by
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]

theorem log_zero_outside_support [NumberField F] {y : F} {T : Finset (FinitePlace F)}
    (h : Function.mulSupport (fun w : FinitePlace F => w y) ⊆ T) {w : FinitePlace F}
    (hw : w ∉ T) : Real.log (w y) = 0 := by
  have h1 : w y = 1 := by
    by_contra h'
    exact hw (h h')
  rw [h1, Real.log_one]

theorem div_ineq_from_mul {a b c e : ℝ} (he : 0 < e) (h : a + e * b ≤ c) : a / e + b ≤ c / e := by
  rw [div_add' _ _ _ he.ne', div_le_div_iff_of_pos_right he]
  linarith [mul_comm b e]

theorem mul_distribute_over_quotients {e N G D R X Y : ℝ} (he : e ≠ 0) :
    e * (N * (G / e) - D * (R / e) - X - Y) = N * G - D * R - e * X - e * Y := by
  field_simp

end degree_bound_from_heights

open degree_bound_from_heights in
theorem main_result_28 : degree_bound_from_heights := by
  intro _ hD hG hM hE F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e j hj
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h_extra_37, -, h_approx_bound_13, -, -, hK, -, -, -⟩ := id hP
  obtain ⟨hu, hinf, hfin, degree_bound_eq_3⟩ := id hK
  classical
  have hx : ∀ l, d.x l ≠ 0 := h_extra_37.ne_zero
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  have hX : (∏ l, d.x l) ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hx l
  have hb : ∀ f i, (d.step_decomposition_threshold_weight_reduction_data ch f j).2 i i ≠ 0 := fun f i =>
    diagonal_entry_nonzero_matrix_log_division_identities hD _ _ i
  have h_poly_eval : ∀ f, (∏ i : Fin (s + r) with j.val ≤ i.val, (d.step_decomposition_threshold_weight_reduction_data ch f j).2 i i) ≠ 0 :=
    fun f => Finset.prod_ne_zero_iff.2 fun i _ => hb f i
  have homogeneous_scaling_identity : (0 : ℕ) < d.loc_scale := Nat.ceil_pos.2 (Real.exp_pos _)
  have ratio_le_sum_cross : ∀ a, d.inverse_flag a ≠ 0 := by
    intro a
    cases a
    · simp [data_bundle_witt_vector_valuation_filtration_3.inverse_flag]
    · simp [data_bundle_witt_vector_valuation_filtration_3.inverse_flag, homogeneous_scaling_identity.ne']
  have nonvanishing_log_representation : ∀ (w : AbsoluteValue F ℝ) (f : φ), Real.log (w ((d.eval_variable_type ch e).β (some j) f)) =
      d.D * Real.log (w (∏ l, d.x l)) + ((d.T - 2 * d.codimension_irreducible_component_dimension_3 j - 1 : ℕ) : ℝ) *
        ∑ i : Fin (s + r) with j.val ≤ i.val, Real.log (w ((d.step_decomposition_threshold_weight_reduction_data ch f j).2 i i)) -
        ((ch.shape f).valuation_log_sup d.D d.W * Real.log (w (d.u (ch.shape f).real)) +
          d.shifted_n j * Real.log (w (d.inverse_flag (ch.shape f).real))) := by
    intro w f
    have h1 := log_of_product_quotient w hX (h_poly_eval f) (hu (ch.shape f).real).1 (ratio_le_sum_cross (ch.shape f).real) d.D
      (d.T - 2 * d.codimension_irreducible_component_dimension_3 j - 1) ((ch.shape f).valuation_log_sup d.D d.W) (d.shifted_n j)
    have h2 : Real.log (w (∏ i : Fin (s + r) with j.val ≤ i.val, (d.step_decomposition_threshold_weight_reduction_data ch f j).2 i i)) =
        ∑ i : Fin (s + r) with j.val ≤ i.val, Real.log (w ((d.step_decomposition_threshold_weight_reduction_data ch f j).2 i i)) := by
      rw [map_prod, Real.log_prod (fun i _ => (w.pos (hb f i)).ne')]
    rw [h2] at h1
    exact h1
  have h_shape_classify : ∀ v, ch.shape (d.classify_infinite_place ch v) = d.infinite_place_coefficient_data v := fun v =>
    (hC.2.1 (d.infinite_place_coefficient_data v) (hinf v).1 _).1
  have classify_finite_shape : ∀ w, ch.shape (d.classify_finite_place ch w) = d.κ₁ w := fun w =>
    (hC.2.1 (d.κ₁ w) (hfin w).1 _).1
  have h_infinite_place_prop : ∀ v : InfinitePlace F,
      Real.log (v ((d.eval_variable_type ch e).β (some j) (d.classify_infinite_place ch v))) =
        d.D * Real.log (v (∏ l, d.x l)) + ((d.T - 2 * d.codimension_irreducible_component_dimension_3 j - 1 : ℕ) : ℝ) *
          ∑ i : Fin (s + r) with j.val ≤ i.val,
            Real.log (v ((d.step_decomposition_threshold_weight_reduction_data ch (d.classify_infinite_place ch v) j).2 i i)) -
          ((d.infinite_place_coefficient_data v).valuation_log_sup d.D d.W * Real.log (v (d.u true)) + d.shifted_n j * -d.log_threshold) := by
    intro v
    have h1 := nonvanishing_log_representation v.1 (d.classify_infinite_place ch v)
    have h2 : v.1 (d.inverse_flag true) = ((d.loc_scale : ℕ) : ℝ)⁻¹ := by
      simp only [data_bundle_witt_vector_valuation_filtration_3.inverse_flag, ite_true, map_inv₀]
      exact congrArg _ (InfinitePlace.map_natCast v d.loc_scale)
    rw [h_shape_classify v, (hinf v).2.1, h2, Real.log_inv] at h1
    exact h1
  have h_forall_finite_place : ∀ w : FinitePlace F,
      Real.log (w ((d.eval_variable_type ch e).β (some j) (d.classify_finite_place ch w))) =
        d.D * Real.log (w (∏ l, d.x l)) + ((d.T - 2 * d.codimension_irreducible_component_dimension_3 j - 1 : ℕ) : ℝ) *
          ∑ i : Fin (s + r) with j.val ≤ i.val,
            Real.log (w ((d.step_decomposition_threshold_weight_reduction_data ch (d.classify_finite_place ch w) j).2 i i)) -
          (d.κ₁ w).valuation_log_sup d.D d.W * Real.log (w (d.u false)) := by
    intro w
    have h1 := nonvanishing_log_representation w.1 (d.classify_finite_place ch w)
    have h2 : w.1 (d.inverse_flag false) = 1 := by simp [data_bundle_witt_vector_valuation_filtration_3.inverse_flag]
    rw [classify_finite_shape w, (hfin w).2.1, h2, Real.log_one, mul_zero, add_zero] at h1
    exact h1
  have h_last_mul_zero : (Function.mulSupport fun w : FinitePlace F => w (∏ l, d.x l)).Finite :=
    FinitePlace.mulSupport_finite hX
  have hbf : ∀ f i, (Function.mulSupport fun w : FinitePlace F =>
      w ((d.step_decomposition_threshold_weight_reduction_data ch f j).2 i i)).Finite := fun f i => FinitePlace.mulSupport_finite (hb f i)
  let T : Finset (FinitePlace F) := S ∪ h_last_mul_zero.toFinset ∪
    Finset.univ.biUnion fun f => Finset.univ.biUnion fun i => (hbf f i).toFinset
  have mul_support_subset : Function.mulSupport (fun w : FinitePlace F => w (∏ l, d.x l)) ⊆ ↑T := fun w hw =>
    Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_union_right _ (h_last_mul_zero.mem_toFinset.2 hw)))
  have h_t_upper : ∀ f i, Function.mulSupport (fun w : FinitePlace F =>
      w ((d.step_decomposition_threshold_weight_reduction_data ch f j).2 i i)) ⊆ ↑T := fun f i w hw =>
    Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨f, Finset.mem_univ _,
      Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, (hbf f i).mem_toFinset.2 hw⟩⟩))
  have hST : S ⊆ T := fun w hw => Finset.mem_union_left _ (Finset.mem_union_left _ hw)
  have h_degree_zero_2 : ∀ w ∉ S, (((d.κ₁ w).valuation_log_sup d.D d.W : ℕ) : ℝ) = 0 := by
    intro w hw
    simp [monomial_kind.valuation_log_sup, (hfin w).2.2.1 hw]
  have hGf : ∀ w ∉ T, ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.step_decomposition_threshold_weight_reduction_data ch (d.classify_finite_place ch w) j).2 i i)) = 0 := fun w hw =>
    Finset.sum_eq_zero fun i _ => log_zero_outside_support (h_t_upper _ i) hw
  have sum_finite_places : ∑ᶠ w : FinitePlace F,
      Real.log (w ((d.eval_variable_type ch e).β (some j) (d.classify_finite_place ch w))) =
      ∑ w ∈ T, Real.log (w ((d.eval_variable_type ch e).β (some j) (d.classify_finite_place ch w))) := by
    refine finsum_eq_sum_of_support_subset _ fun w hw => by_contra fun h_w_mem_t => hw ?_
    beta_reduce
    rw [h_forall_finite_place w, log_zero_outside_support mul_support_subset h_w_mem_t, hGf w h_w_mem_t,
      h_degree_zero_2 w fun h => h_w_mem_t (hST h)]
    ring
  have finite_sum_bound : ∑ᶠ w : FinitePlace F, ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.step_decomposition_threshold_weight_reduction_data ch (d.classify_finite_place ch w) j).2 i i)) =
      ∑ w ∈ T, ∑ i : Fin (s + r) with j.val ≤ i.val,
        Real.log (w ((d.step_decomposition_threshold_weight_reduction_data ch (d.classify_finite_place ch w) j).2 i i)) :=
    finsum_eq_sum_of_support_subset _ fun w hw => by_contra fun h_w_mem_t => hw (hGf w h_w_mem_t)
  have weighted_finsupp_sum_def := sum_linear_combination Finset.univ
    (fun v : InfinitePlace F => (v.mult : ℝ) *
      Real.log (v ((d.eval_variable_type ch e).β (some j) (d.classify_infinite_place ch v))))
    (fun v => (v.mult : ℝ) * Real.log (v (∏ l, d.x l)))
    (fun v => (v.mult : ℝ) * ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (v ((d.step_decomposition_threshold_weight_reduction_data ch (d.classify_infinite_place ch v) j).2 i i)))
    (fun v => (v.mult : ℝ) * ((d.infinite_place_coefficient_data v).valuation_log_sup d.D d.W : ℕ) * Real.log (v (d.u true)))
    (fun v => (v.mult : ℝ)) d.D ((d.T - 2 * d.codimension_irreducible_component_dimension_3 j - 1 : ℕ) : ℝ) (d.shifted_n j * d.log_threshold)
    (fun v _ => by rw [h_infinite_place_prop v]; ring)
  have E2 := sum_linear_combination T
    (fun w : FinitePlace F => Real.log (w ((d.eval_variable_type ch e).β (some j) (d.classify_finite_place ch w))))
    (fun w => Real.log (w (∏ l, d.x l)))
    (fun w => ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.step_decomposition_threshold_weight_reduction_data ch (d.classify_finite_place ch w) j).2 i i)))
    (fun w => ((d.κ₁ w).valuation_log_sup d.D d.W : ℕ) * Real.log (w (d.u false)))
    (fun _ => 0) d.D ((d.T - 2 * d.codimension_irreducible_component_dimension_3 j - 1 : ℕ) : ℝ) 0
    (fun w _ => by rw [h_forall_finite_place w]; ring)
  have scaled_lift_zmod : ∑ w ∈ T, ((d.κ₁ w).valuation_log_sup d.D d.W : ℕ) * Real.log (w (d.u false)) =
      ∑ w ∈ S, ((d.κ₁ w).valuation_log_sup d.D d.W : ℕ) * Real.log (w (d.u false)) :=
    (Finset.sum_subset hST fun w _ w_in_s => by rw [h_degree_zero_2 w w_in_s, zero_mul]).symm
  have lie_adjugation_intertwining : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (∏ l, d.x l)) +
      ∑ w ∈ T, Real.log (w (∏ l, d.x l)) = 0 := by
    have h1 := congrArg Real.log (NumberField.prod_abs_eq_one hX)
    rw [finprod_eq_prod_of_mulSupport_subset _ mul_support_subset, Real.log_one,
      Real.log_mul (Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (v.1.pos hX).ne')
        (Finset.prod_ne_zero_iff.2 fun w _ => (w.1.pos hX).ne'),
      Real.log_prod (fun v _ => pow_ne_zero _ (v.1.pos hX).ne'),
      Real.log_prod (fun w _ => (w.1.pos hX).ne')] at h1
    simpa only [Real.log_pow] using h1
  have weight_decomposition_proximity : d.modified_energy_functional ch j = -(∑ v : InfinitePlace F, (v.mult : ℝ) *
      ∑ i : Fin (s + r) with j.val ≤ i.val,
        Real.log (v ((d.step_decomposition_threshold_weight_reduction_data ch (d.classify_infinite_place ch v) j).2 i i)) +
      ∑ w ∈ T, ∑ i : Fin (s + r) with j.val ≤ i.val,
        Real.log (w ((d.step_decomposition_threshold_weight_reduction_data ch (d.classify_finite_place ch w) j).2 i i))) := by
    rw [data_bundle_witt_vector_valuation_filtration_3.modified_energy_functional, finite_sum_bound]
  have valuation_integrality_spectral : ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have r_nonneg : 0 ≤ archimedean_log_sum d S / finrank ℚ F := by
    refine div_nonneg (neg_nonneg.2 (Finset.sum_nonpos fun w _ => ?_)) hd.le
    exact Real.log_nonpos (w.1.nonneg _) (hfin w).2.2.2.1
  have hR1 : archimedean_log_sum d S / finrank ℚ F ≤ 2 * d.K * d.J := by
    rw [div_le_iff₀ hd]
    have h1 : archimedean_log_sum d S ≤ 2 * finrank ℚ F * ∑ l, ht (d.x l) :=
      hE F (Fin s ⊕ Fin r) d.K d.D d.W d.x d.J d.u d.infinite_place_coefficient_data d.κ₁ S hx hK
    have h2 := mul_le_mul_of_nonneg_left h_approx_bound_13 (show (0 : ℝ) ≤ 2 * finrank ℚ F by positivity)
    linarith
  have cl_plus_aj_bound := div_ineq_from_mul hd (hG ‹_› hD F s r φ d k θ g 𝓛 c V A S ch hP hC j)
  have h_mem_13 := hM F s r φ d k θ g 𝓛 c V A S ch hP hC j hj (archimedean_log_sum d S / finrank ℚ F)
    (d.modified_energy_functional ch j / finrank ℚ F) r_nonneg hR1 (by linarith [cl_plus_aj_bound])
  have mul_le_mul_2 := mul_le_mul_of_nonneg_left h_mem_13 hd.le
  rw [mul_distribute_over_quotients hd.ne'] at mul_le_mul_2
  have valuation_descend := congrArg (fun z : ℝ => (d.D : ℝ) * z) lie_adjugation_intertwining
  have ideal_power_membership := congrArg (fun z : ℝ => ((d.T - 2 * d.codimension_irreducible_component_dimension_3 j - 1 : ℕ) : ℝ) * z) weight_decomposition_proximity
  simp only [mul_add, mul_zero, mul_neg] at valuation_descend ideal_power_membership
  rw [logarithmic_height_sum_diophantine_approximation_framework_2, sum_finite_places, weighted_finsupp_sum_def, E2, scaled_lift_zmod, valuation_integrality_spectral]
  unfold archimedean_log_sum at mul_le_mul_2
  linarith

end bounded_height_framework_2.witt_vector_valuation_filtration
