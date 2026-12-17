import Proofs.hensel_dvr_implications
import Proofs.coprime_triple_integral_closure
import Proofs.differential_resultant_integrality
import Proofs.irreducible_integrality
import Proofs.hahn_series_derivatives

noncomputable section

open MvPolynomial Matrix
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main

private lemma eval2_homogeneous_scaling_kahler_differential_scheme_theory {O S : Type} [CommRing O] [CommRing S] {P : quotient_etale_pderiv_vanishing O} {n : ℕ}
    (h : P.IsHomogeneous n) (g : O →+* S) (c : S) (y : Fin 3 → S) :
    eval₂ g (fun k => c * y k) P = c ^ n * eval₂ g y P := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree : ∑ i ∈ d.support, d i = n := by
    have := h (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, total_coeff_degree]
  ring

private lemma map_commute_diophantine_approximation_main_7 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ) (G : quotient_etale_pderiv_vanishing A) : gen_element_of_index_schanuel_main_existence Δ (map f G) = f (gen_element_of_index_schanuel_main_existence Δ G) := by
  simp only [gen_element_of_index_schanuel_main_existence, coeff_map]
  rw [aeval_def, aeval_def, hom_eval₂, RingHom.ext_int (f.comp (algebraMap ℤ A)) (algebraMap ℤ B)]

private lemma formal_derivative_map_eval2 {O E S : Type} [CommRing O] [CommRing E] [CommRing S] [Algebra E S]
    (f : O →+* E) (G : quotient_etale_pderiv_vanishing O) (y : Fin 3 → S) (l : Fin 3) :
    braid_vector (map f G) y l = eval₂ ((algebraMap E S).comp f) y (pderiv l G) := by
  rw [braid_vector, pderiv_map, aeval_def, eval₂_map]

theorem gradient_vanishing_mod_ideal_implies_integrality_over_dvr : gradient_vanishing_implies_integrality_over_dvr := by
  intro hsq δ Δ hδ hΔ O E _ _ _ _ _ _ G x X ρ c i hG h_dist_bound_10 hx hB hc hW
  obtain ⟨homogeneous_mul, h_log_height_nonneg_4, h_third_component_4, -, h_shift_degree_eq⟩ := hB
  set f := algebraMap O E with h_def_f
  have hf : Function.Injective f := IsFractionRing.injective O E
  set κ := HahnSeries.ofPowerSeries ℤ E with kappa_def_2
  have hκ : Function.Injective κ := HahnSeries.ofPowerSeries_injective
  set m : (PowerSeries O) →+* PowerSeries E := PowerSeries.map f with m_def
  have hm : Function.Injective m := PowerSeries.map_injective f hf
  set ι : (PowerSeries O) →+* E⸨X⸩ := κ.comp m with h_set_def_6
  have hι : Function.Injective ι := hκ.comp hm
  set block_count_with_ceil : O →+* PowerSeries E := (algebraMap E (PowerSeries E)).comp f with h_block_count
  choose P hP using fun j => smooth_approximation_tools_2.integrality_resultants.derivative_ring_homomorphism.hahn_series_from_power_series (X j) (h_log_height_nonneg_4 j).2
  obtain ⟨r, hr⟩ := smooth_approximation_tools_2.integrality_resultants.derivative_ring_homomorphism.hahn_series_from_power_series ρ h_third_component_4
  have hP0 : ∀ j, PowerSeries.constantCoeff (P j) = x j := fun j => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← LaurentSeries.coeff_coe_powerSeries, hP]
    exact (h_log_height_nonneg_4 j).1
  have hr0 : PowerSeries.constantCoeff r = ρ.coeff 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← LaurentSeries.coeff_coe_powerSeries, hr]
    rfl
  have h_power_series_prop : ∀ (y : Fin 3 → PowerSeries E) (F : quotient_etale_pderiv_vanishing O),
      κ (eval₂ block_count_with_ceil y F) = eval₂ ((algebraMap E E⸨X⸩).comp f) (fun j => κ (y j)) F := by
    intro y F
    rw [eval₂_comp_left]
    congr 1
  have norm_map_le_x : X = fun j => κ (P j) := funext fun j => (hP j).symm
  subst norm_map_le_x
  have hPG : eval₂ block_count_with_ceil P G = 0 := by
    apply hκ
    rw [h_power_series_prop, map_zero, ← homogeneous_mul, aeval_def, eval₂_map]
  have deriv_cross_product : ∀ l, (P ⨯₃ fun k => PowerSeries.derivative (R := E) (P k)) l =
      r * eval₂ block_count_with_ceil P (pderiv l G) := by
    intro l
    apply hκ
    have h1 := congrFun h_shift_degree_eq l
    have h2 := congrFun (smooth_approximation_tools_2.integrality_resultants.derivative_ring_homomorphism.cross_product_commutes_with_ring_map κ P fun k => PowerSeries.derivative (R := E) (P k)) l
    have h3 : (fun k => LaurentSeries.derivative E (κ (P k))) =
        ⇑κ ∘ fun k => PowerSeries.derivative (R := E) (P k) :=
      funext fun k => smooth_approximation_tools_2.integrality_resultants.derivative_ring_homomorphism.laurent_derivative_of_power_series_derivative_ring_homomorphism (P k)
    rw [map_mul, h_power_series_prop, hr, ← formal_derivative_map_eval2]
    rw [h2, ← h3]
    exact h1
  set c₀ := c.powerSeriesPart with witt_vector_map
  have hcc : c = HahnSeries.single c.order 1 * κ c₀ :=
    (LaurentSeries.single_order_mul_powerSeriesPart c).symm
  have c_nonneg_2 : PowerSeries.constantCoeff c₀ ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, LaurentSeries.powerSeriesPart_coeff]
    simpa using HahnSeries.coeff_order_eq_zero.not.mpr hc
  have hZc : ∀ j (n : ℕ), ∃ a, f a = PowerSeries.coeff n (c₀ * P j) := by
    intro j n
    have h : (c * κ (P j)).coeff ((n : ℤ) + c.order) ∈ (f.range : Set E) := hW j _
    have c_le_x : c * κ (P j) = HahnSeries.single c.order 1 * κ (c₀ * P j) := by
      rw [map_mul, ← mul_assoc, ← hcc]
    rw [c_le_x, HahnSeries.coeff_single_mul_add, one_mul, LaurentSeries.coeff_coe_powerSeries] at h
    exact RingHom.mem_range.mp h
  choose z hz using hZc
  set Z : Fin 3 → (PowerSeries O) := fun j => PowerSeries.mk (z j) with h_z_def
  have witt_map_eq_2 : ∀ j, m (Z j) = c₀ * P j := by
    intro j
    ext n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, hz]
  obtain ⟨ring_int_embedding, hj0⟩ := Function.ne_iff.mp hx
  have h_z_nonneg : Z ≠ 0 := by
    intro morphism_evaluation_at_points
    have h := congrArg PowerSeries.constantCoeff (witt_map_eq_2 ring_int_embedding)
    rw [morphism_evaluation_at_points, Pi.zero_apply, map_zero, map_zero, map_mul, hP0] at h
    exact mul_ne_zero c_nonneg_2 hj0 h.symm
  obtain ⟨g, hg0, Y, coprime_triple_factor_out, morphism_eq_z⟩ := smooth_approximation_tools_2.integrality_resultants.coprime_triple_integrality.factor_out_exact_order Z h_z_nonneg
  have log_height_nonneg_4 : Y ≠ 0 := by
    rintro rfl
    apply h_z_nonneg
    funext j
    simp [morphism_eq_z j]
  set v := m g with h_composed_bound
  have frame_derivative_formula : v ≠ 0 := (map_ne_zero_iff m hm).mpr hg0
  set Ŷ : Fin 3 → PowerSeries E := fun j => m (Y j) with def_x
  have h_aeval_eq_eta : (fun k => v * Ŷ k) = fun k => c₀ * P k :=
    funext fun k => by simp only [v, Ŷ, ← map_mul, ← morphism_eq_z k, witt_map_eq_2]
  have eval_map_eq : ∀ F : quotient_etale_pderiv_vanishing O, m (eval Y (map (algebraMap O (PowerSeries O)) F)) = eval₂ block_count_with_ceil Ŷ F := by
    intro F
    rw [eval_map, eval₂_comp_left]
    congr 1
    ext a n
    simp [m, block_count_with_ceil, PowerSeries.coeff_C]
  have h_nat_degree_lt : eval Y (map (algebraMap O (PowerSeries O)) G) = 0 := by
    apply hm
    rw [eval_map_eq, map_zero]
    have h := eval2_homogeneous_scaling_kahler_differential_scheme_theory hG block_count_with_ceil v Ŷ
    rw [h_aeval_eq_eta, eval2_homogeneous_scaling_kahler_differential_scheme_theory hG, hPG, mul_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ frame_derivative_formula)
  have h_pderiv_eval_eq : ∀ l, v ^ (δ - 1) * eval₂ block_count_with_ceil Ŷ (pderiv l G) =
      c₀ ^ (δ - 1) * eval₂ block_count_with_ceil P (pderiv l G) := by
    intro l
    rw [← eval2_homogeneous_scaling_kahler_differential_scheme_theory hG.pderiv, ← eval2_homogeneous_scaling_kahler_differential_scheme_theory hG.pderiv, h_aeval_eq_eta]
  have v_sq_smul_deriv : v ^ 2 • (Ŷ ⨯₃ fun k => PowerSeries.derivative (R := E) (Ŷ k)) =
      c₀ ^ 2 • (P ⨯₃ fun k => PowerSeries.derivative (R := E) (P k)) := by
    have h := congrArg (fun w : Fin 3 → PowerSeries E =>
      w ⨯₃ fun k => PowerSeries.derivative (R := E) (w k)) h_aeval_eq_eta
    rw [smooth_approximation_tools_2.integrality_resultants.derivative_ring_homomorphism.cross_product_derivation_scalar, smooth_approximation_tools_2.integrality_resultants.derivative_ring_homomorphism.cross_product_derivation_scalar] at h
    exact h
  set τ := P i ^ (δ - 3) * r with h_tau_def_2
  have v_le_bound_expr : ∀ l, τ * eval₂ block_count_with_ceil Ŷ (pderiv l G) =
      Ŷ i ^ (δ - 3) * (Ŷ ⨯₃ fun k => PowerSeries.derivative (R := E) (Ŷ k)) l := by
    intro l
    obtain ⟨k, rfl⟩ : ∃ k, δ = k + 3 := ⟨δ - 3, by omega⟩
    have e1 := h_pderiv_eval_eq l
    have e2 := deriv_cross_product l
    have eval_one_neg_three_sum_twelve := congrFun v_sq_smul_deriv l
    have eval_one_plus_three_sum_twelve : v * Ŷ i = c₀ * P i := congrFun h_aeval_eq_eta i
    have h_power_eq_2 : (v * Ŷ i) ^ k = (c₀ * P i) ^ k := by rw [eval_one_plus_three_sum_twelve]
    simp only [Pi.smul_apply, smul_eq_mul, show k + 3 - 1 = k + 2 by omega] at e1 eval_one_neg_three_sum_twelve
    simp only [τ, show k + 3 - 3 = k by omega]
    apply mul_left_cancel₀ (pow_ne_zero (k + 2) frame_derivative_formula)
    linear_combination (P i ^ k * r) * e1 - (v ^ k * Ŷ i ^ k) * eval_one_neg_three_sum_twelve -
      (c₀ ^ 2 * (P ⨯₃ fun k => PowerSeries.derivative (R := E) (P k)) l) * h_power_eq_2 -
      (P i ^ k * c₀ ^ (k + 2)) * e2
  set t := κ τ with h_t_def_2
  have h_eval_pderiv : ∀ l, m (eval Y (pderiv l (map (algebraMap O (PowerSeries O)) G))) =
      eval₂ block_count_with_ceil Ŷ (pderiv l G) := by
    intro l
    rw [pderiv_map, eval_map_eq]
  have h_derivative_coeff : ∀ l, m ((Y ⨯₃ fun k => PowerSeries.derivative (R := O) (Y k)) l) =
      (Ŷ ⨯₃ fun k => PowerSeries.derivative (R := E) (Ŷ k)) l := by
    intro l
    have h := congrFun (smooth_approximation_tools_2.integrality_resultants.derivative_ring_homomorphism.cross_product_commutes_with_ring_map m Y fun k => PowerSeries.derivative (R := O) (Y k)) l
    have hd : (⇑m ∘ fun k => PowerSeries.derivative (R := O) (Y k)) =
        fun k => PowerSeries.derivative (R := E) (Ŷ k) :=
      funext fun k => (smooth_approximation_tools_2.integrality_resultants.derivative_ring_homomorphism.hahn_series_derivative_commutes_with_map f (Y k)).symm
    rw [hd] at h
    exact h
  have ht : ∀ l, t * ι (eval Y (pderiv l (map (algebraMap O (PowerSeries O)) G))) =
      ι (Y i ^ (δ - 3) * (Y ⨯₃ fun k => PowerSeries.derivative (R := O) (Y k)) l) := by
    intro l
    show κ τ * κ (m _) = κ (m _)
    rw [h_eval_pderiv, ← map_mul, v_le_bound_expr, map_mul m, map_pow m, h_derivative_coeff]
  obtain ⟨l, hl⟩ : ∃ l, eval₂ f x (pderiv l G) ≠ 0 := by
    by_contra hcon
    simp only [not_exists, ne_eq, not_not] at hcon
    set h_galois_embedding : O →+* AlgebraicClosure E := (algebraMap E (AlgebraicClosure E)).comp f
    have h_phi_eq_i : Function.Injective h_galois_embedding := (algebraMap E (AlgebraicClosure E)).injective.comp hf
    have complex_sign_to_zmod2 : gen_element_of_index_schanuel_main_existence Δ (map h_galois_embedding G) ≠ 0 := by
      rw [map_commute_diophantine_approximation_main_7]
      exact (map_ne_zero_iff h_galois_embedding h_phi_eq_i).mpr h_dist_bound_10
    apply complex_sign_to_zmod2
    refine (hΔ.2.2 (AlgebraicClosure E) (map h_galois_embedding G) (hG.map h_galois_embedding)).mpr
      ⟨fun j => algebraMap E (AlgebraicClosure E) (x j), ?_, ?_⟩
    · intro h0
      apply hx
      funext j
      exact (algebraMap E (AlgebraicClosure E)).injective (by simpa using congrFun h0 j)
    · funext l
      have h := congrArg (algebraMap E (AlgebraicClosure E)) (hcon l)
      rw [map_zero, eval₂_comp_left] at h
      rw [formal_derivative_map_eval2, Algebra.algebraMap_self, RingHom.id_comp]
      exact h
  have log_height_eq_2 : ∃ l, eval Y (pderiv l (map (algebraMap O (PowerSeries O)) G)) ≠ 0 := by
    refine ⟨l, fun h0 => hl ?_⟩
    have h1 := congrArg PowerSeries.constantCoeff (h_pderiv_eval_eq l)
    have h2 : PowerSeries.constantCoeff (eval₂ block_count_with_ceil P (pderiv l G)) = eval₂ f x (pderiv l G) := by
      rw [eval₂_comp_left]
      have hx' : (⇑PowerSeries.constantCoeff ∘ P) = x := funext hP0
      rw [hx']
      congr 1
    rw [← h_eval_pderiv, h0, map_zero, mul_zero, map_zero, map_mul, map_pow, h2] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero _ c_nonneg_2)
  have h_norm_sq_bound_2 := fun j => smooth_approximation_tools_2.integrality_resultants.differential_resultant_integrality.ideal_factorization_identity hsq hδ hΔ ι (hG.map (algebraMap O (PowerSeries O))) h_nat_degree_lt (t := t)
    (fun k => ⟨_, (ht k).symm⟩) j
  have h_valued_power : gen_element_of_index_schanuel_main_existence Δ (map (algebraMap O (PowerSeries O)) G) =
      algebraMap O (PowerSeries O) (gen_element_of_index_schanuel_main_existence Δ G) := map_commute_diophantine_approximation_main_7 _ _ _
  have hom_app_property : t ^ 2 * ι (gen_element_of_index_schanuel_main_existence Δ (map (algebraMap O (PowerSeries O)) G)) ∈ ι.range :=
    smooth_approximation_tools_2.integrality_resultants.coprime_triple_integrality.point_in_open_range_via_stalk ι hι coprime_triple_factor_out log_height_nonneg_4 fun j => (h_norm_sq_bound_2 j).1
  have h_linear_map_2 : t * ι (gen_element_of_index_schanuel_main_existence Δ (map (algebraMap O (PowerSeries O)) G)) ∈ ι.range :=
    smooth_approximation_tools_2.integrality_resultants.coprime_triple_integrality.point_in_open_range_via_stalk ι hι coprime_triple_factor_out log_height_nonneg_4 fun j => (h_norm_sq_bound_2 j).2
  have hconst : ∀ b : PowerSeries E, κ b ∈ ι.range → PowerSeries.constantCoeff b ∈ f.range := by
    rintro b ⟨q, hq⟩
    have hb : m q = b := hκ hq
    refine ⟨PowerSeries.constantCoeff q, ?_⟩
    rw [← hb, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_map]
  have g_nonzero_tau : PowerSeries.constantCoeff τ = x i ^ (δ - 3) * ρ.coeff 0 := by
    simp [τ, hP0, hr0]
  have h_partition : ∀ a : O, ι (algebraMap O (PowerSeries O) a) = κ (PowerSeries.C (f a)) := by
    intro a
    show κ (m _) = _
    congr 1
    ext n
    simp [m, PowerSeries.coeff_C]
  refine ⟨?_, fun h_formally_unramified => ?_⟩
  · have h := hconst (τ ^ 2 * PowerSeries.C (f (gen_element_of_index_schanuel_main_existence Δ G)))
      (by rw [map_mul, map_pow, ← h_partition, ← h_valued_power]; exact hom_app_property)
    simpa [g_nonzero_tau] using h
  · have h := smooth_approximation_tools_2.integrality_resultants.integrality_valuation_conditions.integrality_via_injective_ring_hom ι hι hG h_formally_unramified coprime_triple_factor_out h_nat_degree_lt log_height_eq_2 i ht h_dist_bound_10 (by rw [← h_valued_power]; exact h_linear_map_2)
    have h' := hconst τ h
    rwa [g_nonzero_tau] at h'

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main
