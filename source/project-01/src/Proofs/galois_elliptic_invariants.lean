import Mathlib
import Proofs.cm_elliptic_torsion
import Proofs.weierstrass_p_sigma_lattice
import Proofs.elliptic_torsion_bound_2

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.G.formally_etale_derivation_extension

open Polynomial WeierstrassCurve.Affine

noncomputable section

theorem coefficients_of_transformed_polynomial (L : PeriodPair) (c : ℂ) :
    (elliptic_torsion_conjecture.weierstrass_period_bounds.shifted_weierstrass_polynomial L c).coeff 1 = c ^ 2 / 3 - L.g₂ / 4 ∧
      (elliptic_torsion_conjecture.weierstrass_period_bounds.shifted_weierstrass_polynomial L c).coeff 0 = c ^ 3 / 27 - L.g₂ * c / 12 - L.g₃ / 4 := by
  have e : elliptic_torsion_conjecture.weierstrass_period_bounds.shifted_weierstrass_polynomial L c = X ^ 3 + C (3 * (c / 3)) * X ^ 2 +
      C (3 * (c / 3) ^ 2 - L.g₂ / 4) * X +
      C ((c / 3) ^ 3 - (c / 3) * (L.g₂ / 4) - L.g₃ / 4) := by
    simp only [elliptic_torsion_conjecture.weierstrass_period_bounds.shifted_weierstrass_polynomial, map_sub, map_mul, map_pow, map_ofNat]
    ring
  have k : ∀ a b d : ℂ, (X ^ 3 + C a * X ^ 2 + C b * X + C d : ℂ[X]).coeff 1 = b ∧
      (X ^ 3 + C a * X ^ 2 + C b * X + C d : ℂ[X]).coeff 0 = d := fun a b d => by
    constructor <;> simp [coeff_X, coeff_C, coeff_X_pow]
  rw [e, (k _ _ _).1, (k _ _ _).2]
  constructor <;> ring

theorem g2_g3_formulas_in_terms_of_l (σ : ℂ →+* ℂ) (L L' : PeriodPair) (c : ℂ)
    (h : elliptic_torsion_conjecture.weierstrass_period_bounds.shifted_weierstrass_polynomial L' (σ c) = (elliptic_torsion_conjecture.weierstrass_period_bounds.shifted_weierstrass_polynomial L c).map σ) :
    L'.g₂ = σ L.g₂ ∧ L'.g₃ = σ L.g₃ := by
  have h1 := congrArg (fun p : ℂ[X] => p.coeff 1) h
  have h0 := congrArg (fun p : ℂ[X] => p.coeff 0) h
  simp only [coeff_map, (coefficients_of_transformed_polynomial L c).1, (coefficients_of_transformed_polynomial L c).2, (coefficients_of_transformed_polynomial L' (σ c)).1,
    (coefficients_of_transformed_polynomial L' (σ c)).2, map_sub, map_div₀, map_pow, map_mul, map_ofNat] at h1 h0
  have e2 : L'.g₂ = σ L.g₂ := by linear_combination (-4) * h1
  refine ⟨e2, ?_⟩
  rw [e2] at h0
  linear_combination (-4) * h0

theorem kernel_is_zmultiples (l : ℂ) (L L' : PeriodPair) (hc : elliptic_torsion_conjecture.weierstrass_period_bounds.shifted_weierstrass_polynomial L (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l) = elliptic_torsion_conjecture.f l) (w : ℂ)
    (hL' : lattice_congruence_mod L L' w) :
    elliptic_torsion_conjecture.weierstrass_period_bounds.U.point_subgroup_from_lattice L L' (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l) (elliptic_torsion_conjecture.augmented_label l) = AddSubgroup.zmultiples (period_pair_point L l w) := by
  obtain ⟨height_sum_bound_root_of_unity_height, existence_of_differentiable_determinant_function, -⟩ := elliptic_torsion_conjecture.weierstrass_period_bounds.period_pair_lattice_structure.weierstrass_sigma_additive_surjective l L hc
  have hk : ∀ k : ℤ, period_pair_point L l ((k : ℂ) * w) = k • period_pair_point L l w := by
    intro k
    have := map_zsmul (elliptic_torsion_conjecture.weierstrass_period_bounds.period_pair_lattice_structure.wp_add_monoid_hom l L height_sum_bound_root_of_unity_height) k w
    rw [zsmul_eq_mul] at this
    exact this
  rw [elliptic_torsion_conjecture.weierstrass_period_bounds.period_pair_lattice_structure.image_eq_lattice_map l L L' height_sum_bound_root_of_unity_height]
  ext T
  rw [AddSubgroup.mem_map, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨k, hk'⟩ := (hL' z).1 hz
    refine ⟨k, ?_⟩
    have e : z = (z - (k : ℂ) * w) + (k : ℂ) * w := by ring
    change k • period_pair_point L l w = elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_parametrization_point L (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l) (elliptic_torsion_conjecture.augmented_label l) z
    rw [e, height_sum_bound_root_of_unity_height, (existence_of_differentiable_determinant_function _).2 hk', zero_add]
    exact (hk k).symm
  · rintro ⟨k, rfl⟩
    refine ⟨(k : ℂ) * w, (hL' _).2 ⟨k, by simp⟩, ?_⟩
    exact hk k

theorem finite_additive_order_from_lattice (l : ℂ) (L : PeriodPair) (hc : elliptic_torsion_conjecture.weierstrass_period_bounds.shifted_weierstrass_polynomial L (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l) = elliptic_torsion_conjecture.f l) (w : ℂ)
    (N : ℕ) (hN : 0 < N) (hw : (N : ℂ) * w ∈ L.lattice) : IsOfFinAddOrder (period_pair_point L l w) := by
  obtain ⟨height_sum_bound_root_of_unity_height, existence_of_differentiable_determinant_function, -⟩ := elliptic_torsion_conjecture.weierstrass_period_bounds.period_pair_lattice_structure.weierstrass_sigma_additive_surjective l L hc
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨N, hN, ?_⟩
  have := map_nsmul (elliptic_torsion_conjecture.weierstrass_period_bounds.period_pair_lattice_structure.wp_add_monoid_hom l L height_sum_bound_root_of_unity_height) N w
  rw [nsmul_eq_mul] at this
  change N • elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_parametrization_point L (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l) (elliptic_torsion_conjecture.augmented_label l) w = 0
  rw [← (existence_of_differentiable_determinant_function _).2 hw]
  exact this.symm

theorem galois_equivariance_of_g2_g3_invariants : abc_analytic_foundation.G.galois_equivariance_g2_g3 := by
  intro σ l L primrec_family_exists hc hs w N hN hw L' hL' w'' hw'' L'' h_lattice_ext
  have existence_n_tau : L.lattice ≤ L'.lattice := fun z hz => (hL' z).2 ⟨0, by simpa using hz⟩
  have h_decomposition_2 : primrec_family_exists.lattice ≤ L''.lattice := fun z hz => (h_lattice_ext z).2 ⟨0, by simpa using hz⟩
  have h1 := elliptic_torsion_conjecture.weierstrass_period_bounds.utility_lemma_2 l L L' hc existence_n_tau
  have h2 := elliptic_torsion_conjecture.weierstrass_period_bounds.utility_lemma_2 (σ l) primrec_family_exists L'' hs h_decomposition_2
  rw [kernel_is_zmultiples l L L' hc w hL'] at h1
  rw [kernel_is_zmultiples (σ l) primrec_family_exists L'' hs w'' h_lattice_ext, hw'', ← AddMonoidHom.map_zmultiples] at h2
  have : Finite (AddSubgroup.zmultiples (period_pair_point L l w)) :=
    (finite_additive_order_from_lattice l L hc w N hN hw).finite_zmultiples
  have ratio_le_sum_cross := (elliptic_torsion_conjecture.F.ring_hom_preserves_extended_invariants_restated ℂ ℂ σ l (eval_map_C_id σ l) (ring_hom_preserves_nonsingular_cm_elliptic_curves_and_torsion_bounds σ l)
    (AddSubgroup.zmultiples (period_pair_point L l w))).2.2.2.2
  have ha : elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one (σ l) = σ (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l) := by simp [elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one]
  refine g2_g3_formulas_in_terms_of_l σ L' L'' (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l) ?_
  rw [← ha, h2, h1]
  convert ratio_le_sum_cross using 2

end

end abc_analytic_foundation.G.formally_etale_derivation_extension

namespace abc_analytic_foundation.G

theorem divisor_count_is_subpolynomial : galois_equivariance_g2_g3 := formally_etale_derivation_extension.galois_equivariance_of_g2_g3_invariants

end abc_analytic_foundation.G
