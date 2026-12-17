import Mathlib
import Proofs.analytic_germ_valuation
import Proofs.germ_ring_structure
import Proofs.simple_root_lift
import Proofs.root_lift_filtration

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.P
namespace germ_ring_hom_polynomial_evaluation

open Polynomial Filter Topology

noncomputable section

theorem monic_poly_factors_over_extension (n : ℕ) : ∀ F : main_hypotheses_bundle_automorphic_transfer_framework_2[X], F.Monic → F.natDegree = n →
    ∃ (e : ℕ+) (m : Multiset main_hypotheses_bundle_automorphic_transfer_framework_2), F.map (sc_implies e) = (m.map fun a => X - C a).prod := by
  induction n with
  | zero =>
    intro F hF hn
    refine ⟨1, 0, ?_⟩
    rw [Multiset.map_zero, Multiset.prod_zero, eq_one_of_monic_natDegree_zero hF hn,
      Polynomial.map_one]
  | succ n ih =>
    intro F hF hn
    have h_measurable_3 : (F.map ev).Monic := hF.map ev
    have total_coeff_degree : (F.map ev).natDegree = n + 1 := by rw [hF.natDegree_map, hn]
    have hF0 : F.map ev ≠ 0 := h_measurable_3.ne_zero
    obtain ⟨y0_in_domain_X, hy0⟩ := IsAlgClosed.exists_root (F.map ev) (by
      rw [degree_eq_natDegree hF0, total_coeff_degree]; exact_mod_cast n.succ_ne_zero)
    obtain ⟨e, y, -, hy⟩ := root_factorization_unconditional F y0_in_domain_X hF0 hy0
    have factorization_eq_2 : (F.map (sc_implies e)).Monic := hF.map _
    have hQ := mul_divByMonic_eq_iff_isRoot.mpr hy
    have h_witness_exists_2 : (F.map (sc_implies e) /ₘ (X - C y)).Monic :=
      (monic_X_sub_C y).of_mul_monic_left (by rw [hQ]; exact factorization_eq_2)
    have hq_exists : (F.map (sc_implies e) /ₘ (X - C y)).natDegree = n := by
      rw [natDegree_divByMonic _ (monic_X_sub_C y), hF.natDegree_map, hn, natDegree_X_sub_C]
      omega
    obtain ⟨e2, double_poly_map, exponential_inverse_for_level_two⟩ := ih _ h_witness_exists_2 hq_exists
    refine ⟨e2 * e, sc_implies e2 y ::ₘ double_poly_map, ?_⟩
    rw [← comp_mul_2 poly_p_germ_ring_instance, ← Polynomial.map_map, ← hQ, Polynomial.map_mul, exponential_inverse_for_level_two,
      Multiset.map_cons, Multiset.prod_cons, Polynomial.map_sub, map_X, map_C]

def germ_ring_hom_from_complex_to_poly : germ_at_zero →+* Germ (𝓝 (0 : ℂ)) ℂ[X] where
  toFun f := Germ.map (fun z : ℂ => C z) f
  map_one' := by
    show Germ.map _ ((fun _ => (1 : ℂ) : ℂ → ℂ) : germ_at_zero) = ((fun _ => (1 : ℂ[X]) : ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X])
    rw [Germ.map_coe]
    congr 1
  map_mul' f g := Germ.inductionOn₂ f g fun f g => by
    show Germ.map _ ((f * g : ℂ → ℂ) : germ_at_zero) = Germ.map _ (f : germ_at_zero) * Germ.map _ (g : germ_at_zero)
    rw [Germ.map_coe, Germ.map_coe, Germ.map_coe, ← Germ.coe_mul]
    congr 1
    try (funext z; simp)
  map_zero' := by
    show Germ.map _ ((fun _ => (0 : ℂ) : ℂ → ℂ) : germ_at_zero) = ((fun _ => (0 : ℂ[X]) : ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X])
    rw [Germ.map_coe]
    congr 1
    try (funext z; simp)
  map_add' f g := Germ.inductionOn₂ f g fun f g => by
    show Germ.map _ ((f + g : ℂ → ℂ) : germ_at_zero) = Germ.map _ (f : germ_at_zero) + Germ.map _ (g : germ_at_zero)
    rw [Germ.map_coe, Germ.map_coe, Germ.map_coe, ← Germ.coe_add]
    congr 1
    try (funext z; simp)

def poly_germ_ring_hom : main_hypotheses_bundle_automorphic_transfer_framework_2 →+* Germ (𝓝 (0 : ℂ)) ℂ[X] := germ_ring_hom_from_complex_to_poly.comp main_hypotheses_bundle_automorphic_transfer_framework_2.subtype

theorem poly_germ_hom_evaluation (b : main_hypotheses_bundle_automorphic_transfer_framework_2) :
    poly_germ_ring_hom b = ((fun s => C (of_Over_pair b s) : ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X]) := by
  show Germ.map _ (b : germ_at_zero) = _
  rw [← representative_coeq b, Germ.map_coe]
  rfl

theorem germ_const_pow_eq_germ_of_map (e : ℕ+) (b : main_hypotheses_bundle_automorphic_transfer_framework_2) :
    poly_germ_ring_hom (sc_implies e b) = ((fun s => C (of_Over_pair b (s ^ (e : ℕ))) : ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X]) := by
  show Germ.map _ ((b : germ_at_zero).compTendsto (fun t : ℂ => t ^ (e : ℕ)) (tendsto_pow_at_zero e)) = _
  rw [← representative_coeq b, Germ.coe_compTendsto, Germ.map_coe]
  rfl

theorem eval_germ_as_sum (φ : main_hypotheses_bundle_automorphic_transfer_framework_2 →+* Germ (𝓝 (0 : ℂ)) ℂ[X]) (g : main_hypotheses_bundle_automorphic_transfer_framework_2 → ℂ → ℂ)
    (hφ : ∀ b, φ b = ((fun s => C (g b s) : ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X])) (F : main_hypotheses_bundle_automorphic_transfer_framework_2[X]) :
    F.eval₂ φ ((X : ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X]) =
      ((fun s => ∑ j ∈ Finset.range (F.natDegree + 1), C (g (F.coeff j) s) * X ^ j :
        ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X]) := by
  rw [eval₂_eq_sum_range]
  calc ∑ j ∈ Finset.range (F.natDegree + 1), φ (F.coeff j) * ((X : ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X]) ^ j
      = ∑ j ∈ Finset.range (F.natDegree + 1),
          Germ.coeRingHom (𝓝 (0 : ℂ)) (fun s => C (g (F.coeff j) s) * X ^ j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hφ]
        rfl
    _ = Germ.coeRingHom (𝓝 (0 : ℂ))
          (∑ j ∈ Finset.range (F.natDegree + 1), fun s => C (g (F.coeff j) s) * X ^ j) :=
        (map_sum _ _ _).symm
    _ = _ := by
        rw [Finset.sum_fn]
        rfl

theorem multiset_prod_germ (m : Multiset main_hypotheses_bundle_automorphic_transfer_framework_2) (h : main_hypotheses_bundle_automorphic_transfer_framework_2 → ℂ → ℂ[X]) :
    (m.map fun y => ((h y : ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X])).prod =
      ((fun s => (m.map fun y => h y s).prod : ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X]) := by
  induction m using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero]
    rfl
  | cons a m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih]
    simp only [Multiset.map_cons, Multiset.prod_cons]
    rfl

theorem nonvanishing_germ_power (a : main_hypotheses_bundle_automorphic_transfer_framework_2) (ha : a ≠ 0) (e : ℕ+) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), of_Over_pair a (s ^ (e : ℕ)) ≠ 0 := by
  obtain ⟨g, hg, hfg⟩ := exists_analytic_representative a
  have h1 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), of_Over_pair a z ≠ 0 := by
    rcases hg.eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      apply ha
      apply Subtype.ext
      rw [← representative_coeq a]
      show ((of_Over_pair a : ℂ → ℂ) : germ_at_zero) = ((fun _ => (0 : ℂ) : ℂ → ℂ) : germ_at_zero)
      exact Germ.coe_eq.mpr (hfg.trans (h.mono fun z hz => hz))
    · filter_upwards [h, hfg.filter_mono nhdsWithin_le_nhds] with z hz hz'
      rw [hz']
      exact hz
  have ht : Tendsto (fun s : ℂ => s ^ (e : ℕ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(tendsto_pow_at_zero e).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact pow_ne_zero _ hs
  exact ht.eventually h1


theorem newton_polygon_root_asymptotic_main : newton_polygon_root_asymptotic := by
  classical
  intro F hF
  have hA := nonvanishing_germ_power F.leadingCoeff (leadingCoeff_ne_zero.mpr hF)
  by_cases hd : F.natDegree = 0
  · refine ⟨1, 0, ?_⟩
    filter_upwards [hA 1] with s hs w hw
    exfalso
    have h2 : (eval_polynomial_at F (s ^ ((1 : ℕ+) : ℕ))).eval w = of_Over_pair F.leadingCoeff (s ^ ((1 : ℕ+) : ℕ)) := by
      simp [eval_polynomial_at, hd, leadingCoeff]
    exact hs (h2.symm.trans hw.eq_zero)
  have moller_column_decomposition : 1 ≤ F.natDegree := Nat.one_le_iff_ne_zero.mpr hd
  obtain ⟨e, m, hm⟩ := monic_poly_factors_over_extension _ _ (monic_integralNormalization hF) rfl
  refine ⟨e, m, ?_⟩
  have key := integralNormalization_eval₂_leadingCoeff_mul moller_column_decomposition (poly_germ_ring_hom.comp (sc_implies e))
    ((X : ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X])
  rw [← eval₂_map, hm, eval₂_multiset_prod, Multiset.map_map,
    eval_germ_as_sum (poly_germ_ring_hom.comp (sc_implies e)) (fun b s => of_Over_pair b (s ^ (e : ℕ)))
      (fun b => germ_const_pow_eq_germ_of_map e b)] at key
  have H_product_rule : (m.map ((eval₂ poly_germ_ring_hom ((poly_germ_ring_hom.comp (sc_implies e)) F.leadingCoeff *
        ((X : ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X]))) ∘ fun a => X - C a)) =
      m.map fun y => ((fun s => C (of_Over_pair F.leadingCoeff (s ^ (e : ℕ))) * X - C (of_Over_pair y s) :
        ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X]) := by
    refine Multiset.map_congr rfl fun y _ => ?_
    simp only [Function.comp_apply, eval₂_sub, eval₂_X, eval₂_C, RingHom.comp_apply]
    rw [germ_const_pow_eq_germ_of_map, poly_germ_hom_evaluation]
    rfl
  rw [H_product_rule, multiset_prod_germ, RingHom.comp_apply, germ_const_pow_eq_germ_of_map] at key
  have homogeneous_form_eval_diophantine_approximation_main_2 := Germ.coe_eq.mp key
  filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2.filter_mono nhdsWithin_le_nhds, hA e] with s hs hAs w hw
  have h2 := congrArg (eval w) hs
  simp only [eval_multiset_prod, Multiset.map_map] at h2
  have h3 : eval w ((C (of_Over_pair F.leadingCoeff (s ^ (e : ℕ))) ^ (F.natDegree - 1) *
      ∑ j ∈ Finset.range (F.natDegree + 1), C (of_Over_pair (F.coeff j) (s ^ (e : ℕ))) * X ^ j)) = 0 := by
    rw [eval_mul]
    have h4 : eval w (∑ j ∈ Finset.range (F.natDegree + 1),
        C (of_Over_pair (F.coeff j) (s ^ (e : ℕ))) * X ^ j) = 0 := hw.eq_zero
    rw [h4, mul_zero]
  have h5 := h2.trans h3
  obtain ⟨v, boolean_component_weight, cons_le_sum_pairs⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h5)
  refine ⟨v, boolean_component_weight, ?_⟩
  simp only [Function.comp_apply, eval_sub, eval_mul, eval_C, eval_X] at cons_le_sum_pairs
  rw [eq_div_iff hAs]
  linear_combination cons_le_sum_pairs

end

end germ_ring_hom_polynomial_evaluation

theorem monic_polynomial_splits_after_power_main : monic_polynomial_splits_after_power := fun F hF => germ_ring_hom_polynomial_evaluation.monic_poly_factors_over_extension _ F hF rfl

theorem newton_polygon_root_asymptotic_alt : newton_polygon_root_asymptotic := germ_ring_hom_polynomial_evaluation.newton_polygon_root_asymptotic_main

theorem galois_height_sum_bound_main : lie_adjoint_and_bilinear_forms := ⟨root_factorization_unconditional, monic_polynomial_splits_after_power_main, newton_polygon_root_asymptotic_alt⟩

end abc_analytic_foundation.P
