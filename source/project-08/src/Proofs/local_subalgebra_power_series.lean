module

public import Proofs.kernel_evaluation_identity

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
namespace existence_of_valuation

open Polynomial omega_dual_trace alg_hom_evaluation derivation_localization_and_maximal_ideal degree_constraint_predicates kernel_evaluation_identities

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : witt_polynomial_data k K} {ι : Type} [DecidableEq ι]
  {P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ ι)} (Y : ramification_data_heights_valuations_kahler P) (p : 𝓑.witt_polynomial_data_index_type ⊕ ι)

abbrev local_subalgebra : Subalgebra P.L Y.E := stalk_subring_function_field Y (maximal_ideal_at_p Y p) (ideal_is_maximal_derivation_localization_and_maximal_ideal Y p).isPrime

theorem constant_coeff_nonzero_outside_ideal {s : image_subalgebra Y} (hs : s ∉ maximal_ideal_at_p Y p) :
    PowerSeries.constantCoeff (taylor_expansion Y p s) ≠ 0 := by
  rw [constant_coeff_of_power_series_map]
  exact fun h => hs ((mem_kernel_iff Y).2 h)

def dl_power_product_def (f : local_subalgebra Y p) : image_subalgebra Y := Classical.choose f.2

theorem chosen_element_not_in_ideal (f : local_subalgebra Y p) : dl_power_product_def Y p f ∉ maximal_ideal_at_p Y p := (Classical.choose_spec f.2).1

theorem product_in_integral_domain (f : local_subalgebra Y p) : (dl_power_product_def Y p f : Y.E) * f ∈ image_subalgebra Y := (Classical.choose_spec f.2).2

def power_series_ratio (f : local_subalgebra Y p) : PowerSeries P.L :=
  taylor_expansion Y p ⟨_, product_in_integral_domain Y p f⟩ * (taylor_expansion Y p (dl_power_product_def Y p f))⁻¹

theorem power_series_ratio_multiplication (f : local_subalgebra Y p) {s : image_subalgebra Y}
    (approximation_bound_transfer : (s : Y.E) * f ∈ image_subalgebra Y) : power_series_ratio Y p f * taylor_expansion Y p s = taylor_expansion Y p ⟨_, approximation_bound_transfer⟩ := by
  set d := dl_power_product_def Y p f
  have hd := constant_coeff_nonzero_outside_ideal Y p (chosen_element_not_in_ideal Y p f)
  have e : (⟨_, product_in_integral_domain Y p f⟩ : image_subalgebra Y) * s = ⟨_, approximation_bound_transfer⟩ * d := Subtype.ext (by push_cast; ring)
  have e' := congrArg (taylor_expansion Y p) e
  rw [map_mul, map_mul] at e'
  calc power_series_ratio Y p f * taylor_expansion Y p s
      = taylor_expansion Y p ⟨_, product_in_integral_domain Y p f⟩ * taylor_expansion Y p s * (taylor_expansion Y p d)⁻¹ := by rw [power_series_ratio]; ring
    _ = taylor_expansion Y p ⟨_, approximation_bound_transfer⟩ * (taylor_expansion Y p d * (taylor_expansion Y p d)⁻¹) := by rw [e']; ring
    _ = taylor_expansion Y p ⟨_, approximation_bound_transfer⟩ := by rw [PowerSeries.mul_inv_cancel _ hd, mul_one]

theorem inverse_power_series_unique (f : local_subalgebra Y p) {s : image_subalgebra Y} (hs : s ∉ maximal_ideal_at_p Y p)
    (approximation_bound_transfer : (s : Y.E) * f ∈ image_subalgebra Y) (z : PowerSeries P.L) (hz : z * taylor_expansion Y p s = taylor_expansion Y p ⟨_, approximation_bound_transfer⟩) :
    power_series_ratio Y p f = z := by
  have hs' := constant_coeff_nonzero_outside_ideal Y p hs
  calc power_series_ratio Y p f = power_series_ratio Y p f * taylor_expansion Y p s * (taylor_expansion Y p s)⁻¹ := by
        rw [mul_assoc, PowerSeries.mul_inv_cancel _ hs', mul_one]
    _ = z := by rw [power_series_ratio_multiplication Y p f approximation_bound_transfer, ← hz, mul_assoc, PowerSeries.mul_inv_cancel _ hs', mul_one]

theorem one_not_in_maximal_ideal_local_subalgebra_power_series : (1 : image_subalgebra Y) ∉ maximal_ideal_at_p Y p := by
  rw [mem_kernel_iff, map_one]; exact one_ne_zero

theorem map_respects_algebra_map (c : P.L) : power_series_ratio Y p (algebraMap P.L (local_subalgebra Y p) c) = algebraMap P.L _ c := by
  have approximation_bound_transfer : ((1 : image_subalgebra Y) : Y.E) * (algebraMap P.L (local_subalgebra Y p) c : Y.E) ∈ image_subalgebra Y := by
    rw [OneMemClass.coe_one, one_mul]; exact (image_subalgebra Y).algebraMap_mem c
  refine inverse_power_series_unique Y p _ (one_not_in_maximal_ideal_local_subalgebra_power_series Y p) approximation_bound_transfer _ ?_
  rw [map_one, mul_one, ← AlgHom.commutes (taylor_expansion Y p) c]
  congr 1
  refine Subtype.ext ?_
  change _ = ((1 : image_subalgebra Y) : Y.E) * ((algebraMap P.L (local_subalgebra Y p) c : local_subalgebra Y p) : Y.E)
  rw [OneMemClass.coe_one, one_mul]
  rfl

theorem product_not_in_maximal_ideal (f g : local_subalgebra Y p) : dl_power_product_def Y p f * dl_power_product_def Y p g ∉ maximal_ideal_at_p Y p :=
  (ideal_is_maximal_derivation_localization_and_maximal_ideal Y p).isPrime.mul_notMem (chosen_element_not_in_ideal Y p f) (chosen_element_not_in_ideal Y p g)

def alg_hom_to_power_series : local_subalgebra Y p →ₐ[P.L] PowerSeries P.L where
  toFun := power_series_ratio Y p
  map_one' := by simpa using map_respects_algebra_map Y p 1
  map_mul' f g := by
    have hm : ((dl_power_product_def Y p f * dl_power_product_def Y p g : image_subalgebra Y) : Y.E) * ((f * g : local_subalgebra Y p) : Y.E) =
        ((dl_power_product_def Y p f : Y.E) * f) * ((dl_power_product_def Y p g : Y.E) * g) := by push_cast; ring
    refine inverse_power_series_unique Y p (f * g) (product_not_in_maximal_ideal Y p f g) (hm ▸ mul_mem (product_in_integral_domain Y p f)
      (product_in_integral_domain Y p g)) _ ?_
    rw [map_mul, show power_series_ratio Y p f * power_series_ratio Y p g * (taylor_expansion Y p (dl_power_product_def Y p f) * taylor_expansion Y p (dl_power_product_def Y p g)) =
      (power_series_ratio Y p f * taylor_expansion Y p (dl_power_product_def Y p f)) * (power_series_ratio Y p g * taylor_expansion Y p (dl_power_product_def Y p g)) by ring,
      power_series_ratio_multiplication Y p f (product_in_integral_domain Y p f),
      power_series_ratio_multiplication Y p g (product_in_integral_domain Y p g), ← map_mul]
    congr 1
    exact Subtype.ext (by simp only [MulMemClass.coe_mul]; exact hm.symm)
  map_zero' := by simpa using map_respects_algebra_map Y p 0
  map_add' f g := by
    have hm : ((dl_power_product_def Y p f * dl_power_product_def Y p g : image_subalgebra Y) : Y.E) * ((f + g : local_subalgebra Y p) : Y.E) =
        (dl_power_product_def Y p g : Y.E) * ((dl_power_product_def Y p f : Y.E) * f) + (dl_power_product_def Y p f : Y.E) * ((dl_power_product_def Y p g : Y.E) * g) := by
      push_cast; ring
    have hmem : (dl_power_product_def Y p g : Y.E) * ((dl_power_product_def Y p f : Y.E) * f) + (dl_power_product_def Y p f : Y.E) * ((dl_power_product_def Y p g : Y.E) * g)
        ∈ image_subalgebra Y :=
      add_mem (mul_mem (dl_power_product_def Y p g).2 (product_in_integral_domain Y p f)) (mul_mem (dl_power_product_def Y p f).2 (product_in_integral_domain Y p g))
    refine inverse_power_series_unique Y p (f + g) (product_not_in_maximal_ideal Y p f g) (hm ▸ hmem) _ ?_
    rw [map_mul, add_mul, show power_series_ratio Y p f * (taylor_expansion Y p (dl_power_product_def Y p f) * taylor_expansion Y p (dl_power_product_def Y p g)) =
      (power_series_ratio Y p f * taylor_expansion Y p (dl_power_product_def Y p f)) * taylor_expansion Y p (dl_power_product_def Y p g) by ring,
      show power_series_ratio Y p g * (taylor_expansion Y p (dl_power_product_def Y p f) * taylor_expansion Y p (dl_power_product_def Y p g)) =
      (power_series_ratio Y p g * taylor_expansion Y p (dl_power_product_def Y p g)) * taylor_expansion Y p (dl_power_product_def Y p f) by ring,
      power_series_ratio_multiplication Y p f (product_in_integral_domain Y p f),
      power_series_ratio_multiplication Y p g (product_in_integral_domain Y p g), ← map_mul, ← map_mul, ← map_add]
    congr 1
    exact Subtype.ext (by simp only [MulMemClass.coe_mul, AddMemClass.coe_add]; ring)
  commutes' c := map_respects_algebra_map Y p c

theorem map_of_subtype_element {f : Y.E} (hf : f ∈ image_subalgebra Y) :
    power_series_ratio Y p ⟨f, subalgebra_in_localization Y _ hf⟩ = taylor_expansion Y p ⟨f, hf⟩ := by
  have approximation_bound_transfer : ((1 : image_subalgebra Y) : Y.E) * f ∈ image_subalgebra Y := by rw [OneMemClass.coe_one, one_mul]; exact hf
  refine inverse_power_series_unique Y p _ (one_not_in_maximal_ideal_local_subalgebra_power_series Y p) approximation_bound_transfer _ ?_
  rw [map_one, mul_one]
  congr 1
  exact Subtype.ext (by change f = ((1 : image_subalgebra Y) : Y.E) * f; rw [OneMemClass.coe_one, one_mul])

theorem map_of_special_element_is_X : power_series_ratio Y p ⟨_, subalgebra_in_localization Y _ (y_in_ring_derivation_localization_and_maximal_ideal Y p)⟩ = PowerSeries.X := by
  rw [map_of_subtype_element Y p (y_in_ring_derivation_localization_and_maximal_ideal Y p)]
  have e : (⟨Y.uniformizer_x p, y_in_ring_derivation_localization_and_maximal_ideal Y p⟩ : image_subalgebra Y) = ⟨_, aeval_t_in_adjoin_t Y (X - C (P.x p 𝓑.t))⟩ :=
    Subtype.ext (thm_aeval Y p)
  rw [e, alg_hom_evaluation.taylor_expansion, alg_hom_on_polynomial, taylor_series_derivation.alg_hom_power_series_eval_of_unit_deriv 𝓑.D (P.x p) 𝓑.det_t_eq_one]
  simp

theorem coeff_formula_local_subalgebra_power_series (l : Fin (𝓑.m + 1)) (n : ℕ) :
    PowerSeries.coeff n (power_series_ratio Y p ⟨_, subalgebra_in_localization Y _ (omega_mem_image_subalgebra Y l)⟩) =
      ((n.factorial : ℚ)⁻¹) • P.x p (𝓑.D^[n] (𝓑.ω l)) := by
  rw [map_of_subtype_element Y p (omega_mem_image_subalgebra Y l), alg_hom_evaluation.taylor_expansion, alg_hom_on_basis_element, taylor_series_derivation.alg_hom_power_series_eval_apply, taylor_series_derivation.taylor_coeff_formula_valuation_height_bounds_5]

theorem element_not_in_maximal_ideal : (⟨_, dual_element_in_ring Y p⟩ : image_subalgebra Y) ∉ maximal_ideal_at_p Y p := by
  rw [mem_kernel_iff, hom_dual_eval_one]; exact one_ne_zero

theorem division_by_preserves_domain (f : local_subalgebra Y p) (h : PowerSeries.constantCoeff (power_series_ratio Y p f) = 0) :
    (f : Y.E) / Y.uniformizer_x p ∈ local_subalgebra Y p := by
  have hn : valuation_apply_x Y p ⟨_, product_in_integral_domain Y p f⟩ = 0 := by
    have := congrArg PowerSeries.constantCoeff (power_series_ratio_multiplication Y p f (product_in_integral_domain Y p f))
    rw [map_mul, h, zero_mul, constant_coeff_of_power_series_map] at this
    exact this.symm
  obtain ⟨c, hc, hce⟩ := bezout_like_identity_derivation_localization_and_maximal_ideal Y p ⟨_, product_in_integral_domain Y p f⟩
  rw [hn, map_zero, zero_mul, sub_zero] at hce
  have h_discriminant_eq_3 : (dl_power_product_def Y p f : Y.E) * f * dual_element_at_p Y p = Y.uniformizer_x p * c := hce
  have hs : dl_power_product_def Y p f * ⟨dual_element_at_p Y p, dual_element_in_ring Y p⟩ ∉ maximal_ideal_at_p Y p :=
    (ideal_is_maximal_derivation_localization_and_maximal_ideal Y p).isPrime.mul_notMem (chosen_element_not_in_ideal Y p f) (element_not_in_maximal_ideal Y p)
  have hm : (dl_power_product_def Y p f : Y.E) * dual_element_at_p Y p * (f / Y.uniformizer_x p) ∈ image_subalgebra Y := by
    rw [show (dl_power_product_def Y p f : Y.E) * dual_element_at_p Y p * (f / Y.uniformizer_x p) =
      (dl_power_product_def Y p f : Y.E) * f * dual_element_at_p Y p / Y.uniformizer_x p by ring, h_discriminant_eq_3, mul_div_cancel_left₀ _ (y_ne_zero Y p)]
    exact hc
  exact ⟨_, hs, hm⟩

theorem kernel_minus_inverse_in_domain : Y.kernel p - (Y.uniformizer_x p)⁻¹ ∈ local_subalgebra Y p := by
  obtain ⟨c, hc, hce⟩ := bezout_like_identity_derivation_localization_and_maximal_ideal Y p ⟨_, dual_element_in_ring Y p⟩
  rw [hom_dual_eval_one, map_one, one_mul] at hce
  refine ⟨⟨_, dual_element_in_ring Y p⟩, element_not_in_maximal_ideal Y p, ?_⟩
  change dual_element_at_p Y p * (Y.kernel p - (Y.uniformizer_x p)⁻¹) ∈ image_subalgebra Y
  rw [kernel_quotient_eq, show dual_element_at_p Y p * (dual_element_at_p Y p / Y.uniformizer_x p - (Y.uniformizer_x p)⁻¹) =
    (dual_element_at_p Y p * dual_element_at_p Y p - dual_element_at_p Y p) / Y.uniformizer_x p by ring, hce, mul_div_cancel_left₀ _ (y_ne_zero Y p)]
  exact hc

theorem kernel_in_localization {𝔪 : Ideal (image_subalgebra Y)} (h_ne_top_2 : 𝔪.IsMaximal) (kernel_nonzero : 𝔪 ≠ maximal_ideal_at_p Y p) :
    Y.kernel p ∈ stalk_subring_function_field Y 𝔪 h_ne_top_2.isPrime := by
  obtain ⟨b, hb, main_result_assembled_ultrametric_germ_davenport⟩ := SetLike.not_le_iff_exists.1 fun hle =>
    kernel_nonzero ((ideal_is_maximal_derivation_localization_and_maximal_ideal Y p).eq_of_le h_ne_top_2.ne_top hle).symm
  obtain ⟨c, hc, hce⟩ := bezout_like_identity_derivation_localization_and_maximal_ideal Y p b
  rw [(mem_kernel_iff Y).1 hb, map_zero, zero_mul, sub_zero] at hce
  refine ⟨b, main_result_assembled_ultrametric_germ_davenport, ?_⟩
  rw [kernel_quotient_eq, mul_div_assoc', hce, mul_div_cancel_left₀ _ (y_ne_zero Y p)]
  exact hc

theorem inverse_of_other_point_in_domain {p' : 𝓑.witt_polynomial_data_index_type ⊕ ι} (h : p ≠ p') : (Y.uniformizer_x p')⁻¹ ∈ local_subalgebra Y p := by
  refine ⟨⟨_, y_in_ring_derivation_localization_and_maximal_ideal Y p'⟩, ?_, ?_⟩
  · rw [mem_kernel_iff, hom_diff_eval]
    exact sub_ne_zero.2 (distinct_x_values h)
  · change Y.uniformizer_x p' * (Y.uniformizer_x p')⁻¹ ∈ image_subalgebra Y
    rw [mul_inv_cancel₀ (y_ne_zero Y p')]
    exact one_mem _

theorem subset_domain {f : Y.E} (hf : f ∈ image_subalgebra Y) : f ∈ local_subalgebra Y p :=
  subalgebra_in_localization Y _ hf

def option_eval_helper : ramification_filtration Y where
  Λ := Option {𝔪 : Ideal (image_subalgebra Y) // 𝔪.IsMaximal}
  O v := v.elim (subalgebra_2 Y) fun 𝔪 => stalk_subring_function_field Y 𝔪.1 𝔪.2.isPrime
  pt := ⟨fun p => some ⟨maximal_ideal_at_p Y p, ideal_is_maximal_derivation_localization_and_maximal_ideal Y p⟩, fun p q h =>
    ideal_map_injective Y (congrArg Subtype.val (Option.some_injective _ h))⟩
  inf := none
  composed_vector_nonzero _ := Option.some_ne_none _
  const f hf := by
    have hB := intersection_of_localizations_is_subalgebra Y fun 𝔪 h_ne_top_2 => hf (some ⟨𝔪, h_ne_top_2⟩)
    exact kernel_sum_plus_h_in_module Y 0 hB (by simpa using hf none)
  upper_range_set_is_closed j v f hf := by
    cases v with
    | none => exact pderivation_preserves Y j hf
    | some 𝔪 => exact pd_preserves_localization Y j 𝔪.2.isPrime hf
  kernel_in_filtration p v boolean_component_weight hinf := by
    cases v with
    | none => exact absurd rfl hinf
    | some 𝔪 => exact kernel_in_localization Y p 𝔪.2 fun h => boolean_component_weight (by congr 1; exact Subtype.ext h)
  kernel_minus_inv_uniformizer p := kernel_minus_inverse_in_domain Y p
  kernel_sum_mem_iff r := kernel_sum_in_module_iff Y r
  inf_split r h hh hsum :=
    kernel_sum_plus_h_in_module Y r (intersection_of_localizations_is_subalgebra Y fun 𝔪 h_ne_top_2 => hh (some ⟨𝔪, h_ne_top_2⟩) (Option.some_ne_none _)) hsum
  eval_exponential_tensor p := alg_hom_to_power_series Y p
  uniformizer_nonzero p := y_ne_zero Y p
  y_in_ring_derivation_localization_and_maximal_ideal p := subset_domain Y p (y_in_ring_derivation_localization_and_maximal_ideal Y p)
  inv_mem _ _ h := inverse_of_other_point_in_domain Y _ h
  lagrange_basis_coeff_in_subfield p l := subset_domain Y p (omega_mem_image_subalgebra Y l)
  eval_exp_tensor p := map_of_special_element_is_X Y p
  coeff_exp_tensor p l n := coeff_formula_local_subalgebra_power_series Y p l n
  div_mem p f hf := division_by_preserves_domain Y p f hf

end existence_of_valuation

theorem main_namespace_result_heights_valuations_kahler : existence_of_valuation := fun _ _ _ _ _ _ _ _ _ _ Y => ⟨existence_of_valuation.option_eval_helper Y⟩

end valuation_height_bounds_4.heights_valuations_kahler
