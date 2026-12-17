import Proofs.hensel_dvr_implications
import Proofs.homogeneous_invariant_map
import Proofs.finite_place_norm_bounds_2
import Proofs.valuation_subring_integrality
import Proofs.hahn_series_ring_hom_2
import Proofs.resultant_height_bounds

noncomputable section

open NumberField MvPolynomial Module
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main
open integral_covering_and_lifting discriminant_invariant_scaling finite_place_value_bounds_2 height_resultant_bounds











set_option maxHeartbeats 800000 in
theorem large_implication_placeholder_result : nine_hypotheses_implies_bound_propagation := by
  intro group_morphism_eq_of_hom_eq power_series_lift_along_injection affine_ratio_map gb charpoly_transfer_corollary fs inf pointed δ r ε B hδ hε0 epsilon_minus_one_mem h_height_bound_20 F _ _ hF G x hG hs hx0
  obtain ⟨Δ, hΔ⟩ := affine_ratio_map δ (by omega)
  have h_min_spec : G ≠ 0 := by
    rintro rfl
    have := hs F (RingHom.id F) ![1, 0, 0] (by simp) (by simp)
    exact one_ne_zero (congrFun this 0)
  set monomial_basis_function : G.support → F := fun m => G.coeff m with squared_polynomial_bound
  have h_maps_to_set : 0 ≤ Height.logHeight monomial_basis_function := Height.logHeight_nonneg _
  have h_log_nonneg_16 : 0 ≤ Real.log |(NumberField.discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F))
  have delta_cubed_bound : (3 : ℝ) ≤ δ := by exact_mod_cast hδ
  have hsq : (4 : ℝ) ≤ ((δ : ℝ) - 1) ^ 2 := by nlinarith
  have aeval_homogeneous_scaling_span_integrality_transcendence : (0 : ℝ) ≤ (small (genus_2 δ) : ℝ) := Nat.cast_nonneg _
  by_cases hx : x = 0
  · subst hx
    rw [Height.logHeight_zero, mul_zero]
    have : (0 : ℝ) ≤ 3 * ((δ : ℝ) - 1) ^ 2 - 1 + 3 * ((δ : ℝ) - 1) ^ 2 * ε := by nlinarith
    have : (0 : ℝ) ≤ 1 + 3 * ((δ : ℝ) - 1) ^ 2 * ε := by nlinarith
    have : (0 : ℝ) ≤ max B 0 + r * (2 * (3 * δ) ^ 7 + 2 * small (genus_2 δ)) := by positivity
    positivity

  have h_alg_map_apply : gen_element_of_index_schanuel_main_existence Δ G ≠ 0 := v_map_nonzero_homogeneous (by omega) hΔ G hG hs
  obtain ⟨X, ρ, commutator_in_r, hpc, cone_satisfaction, h_last_component_14⟩ := pointed δ Δ hδ hΔ F G x hG hs hx0 hx
  have exists_max_coeff : ∀ f : AbsoluteValue F ℝ, ∃ m ∈ G.support, ∀ m', f (G.coeff m') ≤ f (G.coeff m) :=
    fun f => exists_max_coeff_abs_value f G h_min_spec
  choose mF isderm_implies_homogeneity h_homogeneity using exists_max_coeff
  set a : AbsoluteValue F ℝ → F := fun f => (G.coeff (mF f))⁻¹ with ha
  have hcF : ∀ f, G.coeff (mF f) ≠ 0 := fun f => MvPolynomial.mem_support_iff.mp (isderm_implies_homogeneity f)
  have max_height_le_n_times : ∀ (f : AbsoluteValue F ℝ) m, f (a f * G.coeff m) ≤ 1 := by
    intro f m
    rw [map_mul, map_inv₀]
    exact inv_mul_le_one_of_le₀ (h_homogeneity f m) (f.nonneg _)
  set N : ℕ := 3 * (δ - 1) ^ 2 with hN
  set D : FinitePlace F → F := fun w => gen_element_of_index_schanuel_main_existence Δ (C (a w.1) * G) with hd_def
  have hD : ∀ w, D w ≠ 0 := fun w => by
    simp only [hd_def, v_map_scalar_mul hΔ]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (hcF _))) h_alg_map_apply
  have h_obtain_mid : ∀ w : FinitePlace F, w (D w) ≤ 1 := fun w =>
    resultant_coeff_bound_height_resultant_bounds w.1 (fun s t => w.add_le s t) Δ _ fun m => by rw [coeff_C_mul]; exact max_height_le_n_times w.1 m
  set g := genus_2 δ with hg
  have char_coeff_nonneg : (small g : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  set S1 : Set (FinitePlace F) := {w | w (small g : F) ≠ 1} with h_s1_eq_weighted_set
  set kth_power_subalgebra_galois_action : Set (FinitePlace F) := {w | w (D w) < 1} with finsupp_set_property
  have hS1 : S1.Finite := FinitePlace.hasFiniteMulSupport char_coeff_nonneg
  have hS2 : kth_power_subalgebra_galois_action.Finite := by
    have hU : (⋃ m ∈ (G.support : Set (Fin 3 →₀ ℕ)),
        Function.mulSupport fun w : FinitePlace F => w (G.coeff m)).Finite :=
      Set.Finite.biUnion G.support.finite_toSet fun m hm =>
        FinitePlace.hasFiniteMulSupport (MvPolynomial.mem_support_iff.mp (Finset.mem_coe.mp hm))
    refine ((FinitePlace.hasFiniteMulSupport h_alg_map_apply).union hU).subset ?_
    intro w hw
    by_contra h
    have h1 : w (gen_element_of_index_schanuel_main_existence Δ G) = 1 := by
      by_contra h'
      exact h (Or.inl h')
    have h2 : ∀ m ∈ G.support, w (G.coeff m) = 1 := fun m hm => by
      by_contra h'
      exact h (Or.inr (Set.mem_biUnion (Finset.mem_coe.mpr hm) h'))
    have imaginary_part_inequality : w (a w.1) = 1 := by
      change w.1 (G.coeff (mF w.1))⁻¹ = 1
      rw [map_inv₀]
      have := h2 _ (isderm_implies_homogeneity w.1)
      change w.1 _ = 1 at this
      rw [this, inv_one]
    have : w (D w) = 1 := by
      change w.1 (gen_element_of_index_schanuel_main_existence Δ (C (a w.1) * G)) = 1
      rw [v_map_scalar_mul hΔ, map_mul, map_pow]
      change w (a w.1) ^ _ * w (gen_element_of_index_schanuel_main_existence Δ G) = 1
      rw [imaginary_part_inequality, h1, one_pow, one_mul]
    exact (ne_of_lt hw) this
  set S := (hS1.union hS2).toFinset with h_s_def_3
  have h_height_bound_23 : ∀ w ∉ S, height_bounds_product_formula g (special_subalgebra X) w.1 := by
    intro w hw
    rw [Set.Finite.mem_toFinset, Set.mem_union, not_or] at hw
    refine cone_satisfaction w (a w.1) (not_not.mp hw.1) (fun m => max_height_le_n_times w.1 m) ?_
    exact le_antisymm (h_obtain_mid w) (not_lt.mp hw.2)
  obtain ⟨E, _, _, _, μ, ν, hμ, hν, h_measure_bound_6, hsum⟩ := h_height_bound_20 F hF (special_subalgebra X) S hpc h_height_bound_23

  set φ : F →+* E := algebraMap F E with phi_def
  have hφ : Function.Injective φ := φ.injective
  set x_i_in_e : Fin 3 → E := φ ∘ x with h_set_def_5
  have hxE : x_i_in_e ≠ 0 := fun h => hx (funext fun i => hφ ((congrFun h i).trans (map_zero φ).symm))
  set next_n_formula : G.support → E := φ ∘ monomial_basis_function with h_next_n_formula
  obtain ⟨m0, hm0⟩ := Finset.nonempty_iff_ne_empty.mpr (by rwa [Ne, MvPolynomial.support_eq_empty] : G.support ≠ ∅)
  have h_witt_in_filter : next_n_formula ≠ 0 := fun h => (MvPolynomial.mem_support_iff.mp hm0)
    (hφ ((congrFun h ⟨m0, hm0⟩).trans (map_zero φ).symm))
  set product_triple_homomorphism := ρ.coeff 0 with coeff_zero_def
  have h_delta_bound_3 : product_triple_homomorphism ≠ 0 := commutator_in_r.2.2.2.1.ne_zero
  set forcing_extension_basic := map φ G with h_forcing_ext
  have hGE : forcing_extension_basic.IsHomogeneous δ := hG.map φ
  have h_witness_2 : nonzero_solution_implies_nonvanishing_jacobian forcing_extension_basic := resultant_preserves_property φ G hs
  have h_coeff_eq_14 : ∀ m, forcing_extension_basic.coeff m = φ (G.coeff m) := fun m => coeff_map φ G m
  have h_uniform_inducing : ∀ t : E, gen_element_of_index_schanuel_main_existence Δ (C t * forcing_extension_basic) = t ^ N * φ (gen_element_of_index_schanuel_main_existence Δ G) := fun t => by
    rw [v_map_scalar_mul hΔ, h_forcing_ext, inverse_series_map_injective]
  set lx : AbsoluteValue E ℝ → ℝ := fun f => Real.log (⨆ i, f (x_i_in_e i)) with rank_subset_le
  set neg_log : AbsoluteValue E ℝ → ℝ := fun f => Real.log (⨆ m, f (next_n_formula m)) with hlg
  set discr_log_bound_height_bound_monomial_system : AbsoluteValue E ℝ → ℝ := fun f => Real.log (f (φ (gen_element_of_index_schanuel_main_existence Δ G))) with h_log_d_le_e
  set lR : AbsoluteValue E ℝ → ℝ := fun f => Real.log (f (φ product_triple_homomorphism)) with l_eq_x
  set b : AbsoluteValue E ℝ → ℝ := fun f => N * neg_log f - discr_log_bound_height_bound_monomial_system f with hb
  have h_eval_eq_zero : ∀ f : AbsoluteValue E ℝ, 0 < ⨆ i, f (x_i_in_e i) := fun f => by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hxE
    exact lt_of_lt_of_le (f.pos hj) (le_ciSup (f := fun i => f (x_i_in_e i)) (Set.finite_range _).bddAbove j)
  have h_k_delta_bound_2 : ((δ - 3 : ℕ) : ℝ) = (δ : ℝ) - 3 := by rw [Nat.cast_sub hδ]; norm_num
  have h_reduction_bound : (N : ℝ) = 3 * ((δ : ℝ) - 1) ^ 2 := by
    rw [hN]; push_cast [Nat.cast_sub (by omega : 1 ≤ δ)]; ring
  have support_condition : ∀ (f : AbsoluteValue E ℝ) (m₀ : Fin 3 →₀ ℕ), m₀ ∈ G.support →
      (∀ m, f (φ (G.coeff m)) ≤ f (φ (G.coeff m₀))) → (⨆ m, f (next_n_formula m)) = f (φ (G.coeff m₀)) := by
    intro f m₀ hm₀ hmax
    have : Nonempty G.support := ⟨⟨m₀, hm₀⟩⟩
    exact le_antisymm (ciSup_le fun m => hmax m) (le_ciSup (f := fun m : G.support => f (next_n_formula m))
      (Set.finite_range _).bddAbove ⟨m₀, hm₀⟩)

  set C₁ : ℝ := (10 ^ 4 * δ) ^ 2 * 2 ^ (3 * δ) ^ 7 with hC₁
  have hinf : ∀ v : InfinitePlace E, ((δ : ℝ) - 3) * lx v.1 + Real.log (v (μ v)) + lR v.1 + neg_log v.1 ≤
      b v.1 / 2 + Real.log C₁ / 2 ∧ -b v.1 ≤ Real.log (2 ^ (3 * δ) ^ 5) := by
    intro v
    obtain ⟨ι, hι⟩ := hμ v
    obtain ⟨X', ρ', c, y, z, n, H, H', hb', h_one_le_rho, hy1, coordinate_satisfies_H, hy_witness, h_witness_141, hc, c_le_x, hH, h_apply_27, kernel_nonzero, heq⟩ :=
      h_last_component_14 E v.1 ι (μ v) hι
    have aeval_ne_zero_4 : forcing_extension_basic ≠ 0 := fun h => h_min_spec (map_injective φ hφ (by rw [← h_forcing_ext, h, map_zero]))
    obtain ⟨mv, alg_hom_result, max_coeff_abs_value⟩ := exists_max_coeff_abs_value v.1 forcing_extension_basic aeval_ne_zero_4
    have h_s_c_ne_zero : forcing_extension_basic.coeff mv ≠ 0 := MvPolynomial.mem_support_iff.mp alg_hom_result
    have h_mv_in_support : mv ∈ G.support := by
      rw [MvPolynomial.mem_support_iff]
      intro h
      exact h_s_c_ne_zero (by rw [h_coeff_eq_14, h, map_zero])
    have homogeneous_poly_eval_bound_galois_valuation_analytic_structure := laurent_series_map_properties.main_valuation_bound_laurent_series_map_properties hδ hΔ gb inf v forcing_extension_basic hGE h_witness_2 (forcing_extension_basic.coeff mv)⁻¹
      (inv_ne_zero h_s_c_ne_zero) (fun m => by rw [map_mul, map_inv₀]; exact inv_mul_le_one_of_le₀ (max_coeff_abs_value m) (v.1.nonneg _))
      x_i_in_e hxE X' ρ' c y z n H H' hb' hy1 coordinate_satisfies_H hy_witness h_witness_141 hc c_le_x hH h_apply_27 kernel_nonzero heq
    rw [h_uniform_inducing, map_mul, map_pow] at homogeneous_poly_eval_bound_galois_valuation_analytic_structure
    have hμ0 : μ v ≠ 0 := hι.1
    have h_poly_coeff_nonneg : 0 < v (forcing_extension_basic.coeff mv) := v.pos_iff.mpr h_s_c_ne_zero
    have hA : 0 < v (forcing_extension_basic.coeff mv)⁻¹ := v.pos_iff.mpr (inv_ne_zero h_s_c_ne_zero)
    have hV : 0 < v (φ (gen_element_of_index_schanuel_main_existence Δ G)) := v.pos_iff.mpr ((map_ne_zero φ).mpr h_alg_map_apply)
    have hP : 0 < v (ρ'.coeff 0) := by
      rw [h_one_le_rho]; exact v.pos_iff.mpr (mul_ne_zero hμ0 ((map_ne_zero φ).mpr h_delta_bound_3))
    have h_root_subfield : Real.log (v (ρ'.coeff 0)) = Real.log (v (μ v)) + lR v.1 := by
      rw [h_one_le_rho, map_mul, Real.log_mul (v.pos_iff.mpr hμ0).ne' (v.pos_iff.mpr ((map_ne_zero φ).mpr h_delta_bound_3)).ne']
      rfl
    have hsup : (⨆ m, v.1 (next_n_formula m)) = v (forcing_extension_basic.coeff mv) := by
      rw [support_condition v.1 mv h_mv_in_support fun m => by rw [← h_coeff_eq_14, ← h_coeff_eq_14]; exact max_coeff_abs_value m, h_coeff_eq_14]
      rfl
    have hlg : neg_log v.1 = -Real.log (v (forcing_extension_basic.coeff mv)⁻¹) := by
      rw [map_inv₀, Real.log_inv, neg_neg]
      exact congrArg Real.log hsup
    have hlb := log_bound_pow_mul (δ - 3) N (h_eval_eq_zero v.1) hP hA hV homogeneous_poly_eval_bound_galois_valuation_analytic_structure.2
    have log_c_le_two_log_b := Real.log_le_log (by positivity) homogeneous_poly_eval_bound_galois_valuation_analytic_structure.1
    rw [Real.log_mul (by positivity) hV.ne', Real.log_pow] at log_c_le_two_log_b
    rw [h_k_delta_bound_2] at hlb
    have e1 : lx v.1 = Real.log (⨆ i, v.1 (x_i_in_e i)) := rfl
    have e2 : discr_log_bound_height_bound_monomial_system v.1 = Real.log (v (φ (gen_element_of_index_schanuel_main_existence Δ G))) := rfl
    have eval_one_neg_three_sum_twelve : b v.1 = N * neg_log v.1 - discr_log_bound_height_bound_monomial_system v.1 := rfl
    have eval_zero_neg_poly_eq_t_minus_three_sq : Real.log C₁ = Real.log ((10 ^ 4 * (δ : ℝ)) ^ 2 * 2 ^ (3 * δ) ^ 7) := rfl
    have eval_zero_neg_poly_eq_three_t_minus_one_sq : b v.1 = -(N * Real.log (v (forcing_extension_basic.coeff mv)⁻¹)) - discr_log_bound_height_bound_monomial_system v.1 := by rw [eval_one_neg_three_sum_twelve, hlg]; ring
    rw [e1, eval_zero_neg_poly_eq_three_t_minus_one_sq, eval_zero_neg_poly_eq_t_minus_three_sq, hlg, e2]
    constructor <;> linarith
  have hbelow : ∀ v : FinitePlace E, ∃ w : FinitePlace F, v ∈ adelic_structure.gen_set_at_j E {w} := by
    intro v
    have : v ∈ adelic_structure.gen_set_at_j E (Set.univ : Set (FinitePlace F)) := by rw [(power_series_lift_along_injection.2.2.1 F E).1]; trivial
    obtain ⟨w, -, hw⟩ := this
    exact ⟨w, w, rfl, hw⟩
  have pred_trace := (power_series_lift_along_injection.2.2.1 F E).2.2
  set q : FinitePlace E → ℝ := fun v => ((δ : ℝ) - 3) * lx v.1 + Real.log (v (ν v)) + lR v.1 + neg_log v.1 with hq
  set scaled_basis_function : FinitePlace E → ℝ := fun v => b v.1 with hbF
  have valuation_subring_cond_2 : ∀ w v, v ∈ adelic_structure.gen_set_at_j E {w} → scaled_basis_function v = -Real.log (v (φ (D w))) ∧
      q v ≤ -Real.log (v (φ (D w))) / 2 ∧
      ((∀ s t : F, w s < 1 → w t < 1 → D w ≠ s * t) → q v ≤ 0) := by
    intro w v frame_derivative_formula
    obtain ⟨ι, hι⟩ := hν v
    obtain ⟨X', ρ', c, y, z, n, H, H', hb', h_one_le_rho, hy1, coordinate_satisfies_H, hy_witness, h_witness_141, hc, c_le_x, hH, h_apply_27, kernel_nonzero, heq⟩ :=
      h_last_component_14 E v.1 ι (ν v) hι
    have homogeneous_poly_eval_bound_galois_valuation_analytic_structure := valuation_subring_integrality.valuation_bound_for_adjoined_hahn_series hδ hΔ power_series_lift_along_injection fs charpoly_transfer_corollary w v frame_derivative_formula G hG hs (a w.1) (max_height_le_n_times w.1)
      x_i_in_e hxE X' ρ' c y z hb' hc c_le_x hy_witness h_witness_141
    have hc0 : φ (G.coeff (mF w.1)) ≠ 0 := (map_ne_zero φ).mpr (hcF _)
    have hpos : 0 < v (φ (G.coeff (mF w.1))) := FinitePlace.pos_iff.mpr hc0
    have moller_remainder : ∀ m, v (φ (G.coeff m)) ≤ v (φ (G.coeff (mF w.1))) := fun m => by
      have h1 := ((pred_trace w v frame_derivative_formula (a w.1 * G.coeff m)).1).mpr (max_height_le_n_times w.1 m)
      rw [map_mul, map_mul, map_inv₀, map_inv₀] at h1
      rwa [inv_mul_le_one₀ hpos] at h1
    have hsup : (⨆ m, v.1 (next_n_formula m)) = v (φ (G.coeff (mF w.1))) := support_condition v.1 (mF w.1) (isderm_implies_homogeneity w.1) moller_remainder
    have hA : 0 < v (φ (a w.1)) := by rw [map_inv₀, map_inv₀]; exact inv_pos.mpr hpos
    have hlg : neg_log v.1 = -Real.log (v (φ (a w.1))) := by
      rw [map_inv₀, map_inv₀, Real.log_inv, neg_neg]
      exact congrArg Real.log hsup
    have h_nonneg_7 : ν v ≠ 0 := hι.1
    have hV : 0 < v (φ (gen_element_of_index_schanuel_main_existence Δ G)) := FinitePlace.pos_iff.mpr ((map_ne_zero φ).mpr h_alg_map_apply)
    have hP : 0 < v (ρ'.coeff 0) := by
      rw [h_one_le_rho]; exact FinitePlace.pos_iff.mpr (mul_ne_zero h_nonneg_7 ((map_ne_zero φ).mpr h_delta_bound_3))
    have h_root_subfield : Real.log (v (ρ'.coeff 0)) = Real.log (v (ν v)) + lR v.1 := by
      rw [h_one_le_rho, map_mul, Real.log_mul (FinitePlace.pos_iff.mpr h_nonneg_7).ne'
        (FinitePlace.pos_iff.mpr ((map_ne_zero φ).mpr h_delta_bound_3)).ne']
      rfl
    have h_etale_chart_2 : v (φ (D w)) = v (φ (a w.1)) ^ N * v (φ (gen_element_of_index_schanuel_main_existence Δ G)) := by
      change v (φ (gen_element_of_index_schanuel_main_existence Δ (C (a w.1) * G))) = _
      rw [v_map_scalar_mul hΔ, map_mul, map_pow, map_mul, map_pow]
    have log_decomposition : Real.log (v (φ (D w))) = N * Real.log (v (φ (a w.1))) + Real.log (v (φ (gen_element_of_index_schanuel_main_existence Δ G))) := by
      rw [h_etale_chart_2, Real.log_mul (by positivity) hV.ne', Real.log_pow]
    have h1 := homogeneous_poly_eval_bound_galois_valuation_analytic_structure.1
    rw [show v (algebraMap F E (gen_element_of_index_schanuel_main_existence Δ (C (a w.1) * G))) = v (φ (a w.1)) ^ N * v (φ (gen_element_of_index_schanuel_main_existence Δ G)) from h_etale_chart_2] at h1
    have hlb := log_bound_pow_mul (C := 1) (δ - 3) N (h_eval_eq_zero v.1) hP hA hV h1
    rw [h_k_delta_bound_2, Real.log_one] at hlb
    have e1 : lx v.1 = Real.log (⨆ i, v.1 (x_i_in_e i)) := rfl
    have e2 : discr_log_bound_height_bound_monomial_system v.1 = Real.log (v (φ (gen_element_of_index_schanuel_main_existence Δ G))) := rfl
    have eval_one_neg_three_sum_twelve : scaled_basis_function v = N * neg_log v.1 - discr_log_bound_height_bound_monomial_system v.1 := rfl
    have eval_one_plus_three_sum_twelve : q v = ((δ : ℝ) - 3) * lx v.1 + Real.log (v (ν v)) + lR v.1 + neg_log v.1 := rfl
    refine ⟨by rw [eval_one_neg_three_sum_twelve, log_decomposition, hlg, e2]; ring, by rw [eval_one_plus_three_sum_twelve, log_decomposition, e1, hlg]; linarith, fun pfaffian_as_determinant_of_submatrix => ?_⟩
    have log_bound_result := log_bound_one (δ - 3) (h_eval_eq_zero v.1) hP hA (homogeneous_poly_eval_bound_galois_valuation_analytic_structure.2 pfaffian_as_determinant_of_submatrix)
    rw [h_k_delta_bound_2] at log_bound_result
    rw [eval_one_plus_three_sum_twelve, e1, hlg]
    linarith

  have jacobian_criterion_eq_ghost : φ product_triple_homomorphism ≠ 0 := (map_ne_zero φ).mpr h_delta_bound_3
  have total_degree_bound_4 : φ (gen_element_of_index_schanuel_main_existence Δ G) ≠ 0 := (map_ne_zero φ).mpr h_alg_map_apply
  have hsx : (Function.support fun v : FinitePlace E => lx v.1).Finite := finite_support_log_sup_of_values x_i_in_e hxE
  have hsg : (Function.support fun v : FinitePlace E => neg_log v.1).Finite := finite_support_log_sup_of_values next_n_formula h_witt_in_filter
  have h_sum_bound_6 : (Function.support fun v : FinitePlace E => Real.log (v (ν v))).Finite :=
    h_measure_bound_6.subset fun v frame_derivative_formula h1 => frame_derivative_formula (by show Real.log (v (ν v)) = 0; rw [show v (ν v) = 1 from h1, Real.log_one])
  have h_rs_bound : (Function.support fun v : FinitePlace E => lR v.1).Finite :=
    (FinitePlace.hasFiniteMulSupport jacobian_criterion_eq_ghost).subset fun v frame_derivative_formula h1 =>
      frame_derivative_formula (by change Real.log (v (φ product_triple_homomorphism)) = 0; rw [show v (φ product_triple_homomorphism) = 1 from h1, Real.log_one])
  have h_pow : (Function.support fun v : FinitePlace E => discr_log_bound_height_bound_monomial_system v.1).Finite :=
    (FinitePlace.hasFiniteMulSupport total_degree_bound_4).subset fun v frame_derivative_formula h1 =>
      frame_derivative_formula (by change Real.log (v (φ (gen_element_of_index_schanuel_main_existence Δ G))) = 0; rw [show v (φ (gen_element_of_index_schanuel_main_existence Δ G)) = 1 from h1, Real.log_one])
  have support_finite_16 : (Function.support fun v : FinitePlace E => ((δ : ℝ) - 3) * lx v.1).Finite :=
    hsx.subset (Function.support_mul_subset_right _ _)
  have h_surjective_3 : (Function.support fun v : FinitePlace E => (N : ℝ) * neg_log v.1).Finite :=
    hsg.subset (Function.support_mul_subset_right _ _)
  have h_mem_divisor_ideal_prod := (support_finite_16.union h_sum_bound_6).subset (Function.support_add _ _)
  have h_union_subset := (h_mem_divisor_ideal_prod.union h_rs_bound).subset (Function.support_add _ _)
  have hsq : (Function.support q).Finite := (h_union_subset.union hsg).subset (Function.support_add _ _)
  have quadratic_form_bound_by_rank : (Function.support scaled_basis_function).Finite := (h_surjective_3.union h_pow).subset (Function.support_sub _ _)
  have chosen_property_2 : ∑ᶠ v, q v = ((δ : ℝ) - 3) * ∑ᶠ v : FinitePlace E, lx v.1 + ∑ᶠ v : FinitePlace E, Real.log (v (ν v)) +
      ∑ᶠ v : FinitePlace E, lR v.1 + ∑ᶠ v : FinitePlace E, neg_log v.1 := by
    rw [mul_finsum, ← finsum_add_distrib support_finite_16 h_sum_bound_6, ← finsum_add_distrib h_mem_divisor_ideal_prod h_rs_bound, ← finsum_add_distrib h_union_subset hsg]
  have h_norm_bound_3 : ∑ᶠ v, scaled_basis_function v = N * ∑ᶠ v : FinitePlace E, neg_log v.1 - ∑ᶠ v : FinitePlace E, discr_log_bound_height_bound_monomial_system v.1 := by
    rw [mul_finsum, ← finsum_sub_distrib h_surjective_3 h_pow]
  have hacc := place_counting_inequality power_series_lift_along_injection q scaled_basis_function hsq quadratic_form_bound_by_rank D hD h_obtain_mid hS2 (fun w v frame_derivative_formula => (valuation_subring_cond_2 w v frame_derivative_formula).1)
    (fun w v frame_derivative_formula => (valuation_subring_cond_2 w v frame_derivative_formula).2.1) (fun w v frame_derivative_formula => (valuation_subring_cond_2 w v frame_derivative_formula).2.2) ε hε0
  set extended_index_type_sieve_bilinear_intersection_axioms := ∑ v : InfinitePlace E, (v.mult : ℝ) * lx v.1
  set lifting_data_pade_approximation_main := ∑ v : InfinitePlace E, (v.mult : ℝ) * neg_log v.1
  set has_nontrivial_orbit := ∑ v : InfinitePlace E, (v.mult : ℝ) * discr_log_bound_height_bound_monomial_system v.1
  set IR := ∑ v : InfinitePlace E, (v.mult : ℝ) * lR v.1
  set log_sum := ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (v (μ v))
  set T := ∑ v : InfinitePlace E, (v.mult : ℝ) * b v.1
  set L := Real.log (2 ^ (3 * δ) ^ 5 : ℝ)
  have mem_map_witness : (∑ v : InfinitePlace E, (v.mult : ℝ)) = finrank ℚ E := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hT : T = N * lifting_data_pade_approximation_main - has_nontrivial_orbit := by
    simp only [T, lifting_data_pade_approximation_main, has_nontrivial_orbit, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by rw [hb]; ring
  have h_exp_le_t : -(finrank ℚ E * L) ≤ T := by
    rw [← mem_map_witness, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun v _ => by nlinarith [(hinf v).2, (Nat.cast_nonneg v.mult : (0 : ℝ) ≤ v.mult)]
  have hIq : ((δ : ℝ) - 3) * extended_index_type_sieve_bilinear_intersection_axioms + log_sum + IR + lifting_data_pade_approximation_main ≤ T / 2 + finrank ℚ E * (Real.log C₁ / 2) := by
    rw [← mem_map_witness, Finset.mul_sum, Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    nlinarith [(hinf v).1, (Nat.cast_nonneg v.mult : (0 : ℝ) ≤ v.mult)]
  have hhx : Height.logHeight x_i_in_e = extended_index_type_sieve_bilinear_intersection_axioms + ∑ᶠ v : FinitePlace E, lx v.1 := logHeight_formula x_i_in_e hxE
  have h_log_height_bound_18 : Height.logHeight next_n_formula = lifting_data_pade_approximation_main + ∑ᶠ v : FinitePlace E, neg_log v.1 := logHeight_formula next_n_formula h_witt_in_filter
  have h_has_fderiv_2 : IR + ∑ᶠ v : FinitePlace E, lR v.1 = 0 := product_formula_nonzero_elem (φ product_triple_homomorphism) jacobian_criterion_eq_ghost
  have h_dvd_discr : has_nontrivial_orbit + ∑ᶠ v : FinitePlace E, discr_log_bound_height_bound_monomial_system v.1 = 0 := product_formula_nonzero_elem (φ (gen_element_of_index_schanuel_main_existence Δ G)) total_degree_bound_4
  have hex : Height.logHeight x_i_in_e = finrank F E * Height.logHeight x := group_morphism_eq_of_hom_eq F E (Fin 3) x
  have h_surjective_family : Height.logHeight next_n_formula = finrank F E * Height.logHeight monomial_basis_function := group_morphism_eq_of_hom_eq F E G.support monomial_basis_function

  set finrank_real : ℝ := (finrank F E : ℝ) with h_finrank_def
  set vec_val_fin_to_nat_valued : ℝ := (finrank ℚ F : ℝ) with h_g_bound_4
  set lifted_point_value : ℝ := (finrank ℚ E : ℝ) with d_le_e
  have lifted_point_eq : lifted_point_value = vec_val_fin_to_nat_valued * finrank_real := by
    rw [d_le_e, h_g_bound_4, h_finrank_def, ← Module.finrank_mul_finrank ℚ F E]; push_cast; ring
  have finrank_pos_5 : 0 < finrank_real := by rw [h_finrank_def]; exact_mod_cast Module.finrank_pos
  set ld := Real.log |(NumberField.discr F : ℝ)| with h_ld_def
  set pS := sum_log_abs_norm_places ((S : Set (FinitePlace F))) with ps_def
  set h_succ_iterate_bound := sum_log_abs_norm_places S1 with h_sum_log_abs_norm
  set s_sum_log_norm := sum_log_abs_norm_places {w : FinitePlace F | w (D w) < 1} with h_sum_log_norm
  have hSc : ((S : Set (FinitePlace F))) = S1 ∪ kth_power_subalgebra_galois_action := Set.Finite.coe_toFinset _
  have hpS : pS ≤ h_succ_iterate_bound + s_sum_log_norm := by
    have hU := cardinality_union_subadditivity power_series_lift_along_injection hS1 hS2
    rw [ps_def, hSc]
    exact hU
  have h_count_bound : h_succ_iterate_bound ≤ vec_val_fin_to_nat_valued * Real.log (small g) := finite_place_count_bound (small g) (Nat.factorial_pos _)
  have h_sum_eq_18 : ∑ᶠ v, scaled_basis_function v = N * Height.logHeight next_n_formula - T := by
    rw [h_norm_bound_3, h_log_height_bound_18, hT]; linear_combination (-1 : ℝ) * h_dvd_discr
  rw [h_sum_eq_18] at hacc
  have h3 : ((δ : ℝ) - 3) * Height.logHeight x_i_in_e = ((δ : ℝ) - 3) * extended_index_type_sieve_bilinear_intersection_axioms + ((δ : ℝ) - 3) * ∑ᶠ v : FinitePlace E, lx v.1 := by
    rw [hhx, mul_add]
  have hY : ((δ : ℝ) - 3) * Height.logHeight x_i_in_e + Height.logHeight next_n_formula ≤ T / 2 + lifted_point_value * (Real.log C₁ / 2) +
      (1 + ε) * (N * Height.logHeight next_n_formula - T) - finrank_real * (1 + ε) * s_sum_log_norm + finrank_real * ((1 + ε) * (pS + ld) + B) := by
    linarith [hIq, hacc, hsum, h_has_fderiv_2, chosen_property_2, h_log_height_bound_18, h3]
  set Z : ℝ := (1 + ε) * N * Height.logHeight monomial_basis_function + vec_val_fin_to_nat_valued * ((1 / 2 + ε) * L + Real.log C₁ / 2) +
    (1 + ε) * (vec_val_fin_to_nat_valued * Real.log (small g) + ld) + B with morphism_evaluation_at_points
  have key : finrank_real * (((δ : ℝ) - 3) * Height.logHeight x + Height.logHeight monomial_basis_function) ≤ finrank_real * Z := by
    have valuation_subring_matrix_transfer := mul_le_mul_of_nonneg_left h_exp_le_t (by positivity : (0 : ℝ) ≤ 1 / 2 + ε)
    have lie_adjoint_and_bilinear_forms := mul_le_mul_of_nonneg_left hpS (by positivity : (0 : ℝ) ≤ finrank_real * (1 + ε))
    have gaussian_sum_period_domain := mul_le_mul_of_nonneg_left h_count_bound (by positivity : (0 : ℝ) ≤ finrank_real * (1 + ε))
    rw [hex, h_surjective_family, lifted_point_eq] at hY
    rw [lifted_point_eq] at valuation_subring_matrix_transfer
    rw [morphism_evaluation_at_points]
    ring_nf at hY valuation_subring_matrix_transfer lie_adjoint_and_bilinear_forms gaussian_sum_period_domain ⊢
    linarith
  have h1 : ((δ : ℝ) - 3) * Height.logHeight x + Height.logHeight monomial_basis_function ≤ Z := le_of_mul_le_mul_left key finrank_pos_5

  have h_smooth_cover_2 : (1 : ℝ) ≤ (small g : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h_vec_val_le_r : vec_val_fin_to_nat_valued ≤ r := by rw [h_g_bound_4]; exact_mod_cast hF
  rw [morphism_evaluation_at_points, h_reduction_bound] at h1
  exact exp_sum_inequality δ r hδ ε B hε0 epsilon_minus_one_mem (small g) h_smooth_cover_2 _ _ ld vec_val_fin_to_nat_valued h_log_nonneg_16 (by positivity) h_vec_val_le_r h1

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main
