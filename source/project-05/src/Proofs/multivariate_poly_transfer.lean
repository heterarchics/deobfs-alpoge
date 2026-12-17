module

public import Proofs.bivariate_poly_bijection

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.bivariate_transcendence_valuation
open Polynomial IntermediateField

namespace abelian_data

theorem mv_poly_ring_hom_ext_3vars {S : Type*} [Semiring S] {g h : MvPolynomial (Fin 3) ℚ →+* S}
    (h₀ : g (.X 0) = h (.X 0)) (h₁ : g (.X 1) = h (.X 1)) (h₂ : g (.X 2) = h (.X 2)) : g = h :=
  MvPolynomial.ringHom_ext (fun q => RingHom.congr_fun (Subsingleton.elim
    (g.comp MvPolynomial.C) (h.comp MvPolynomial.C)) q) (fun i => by fin_cases i <;> assumption)

theorem poly_eval_degree_lt_3_expansion {K : Type} [Field K] (φ : E →+* K) (s : K) (r : E[X])
    (hr : r.degree < 3) :
    r.eval₂ φ s = ∑ i ∈ Finset.range 3, φ (r.coeff i) * s ^ i := by
  by_cases h0 : r = 0
  · simp [h0]
  exact eval₂_eq_sum_range' φ ((natDegree_lt_iff_degree_lt h0).2 hr) s

theorem constraint_vector {K : Type} [Field K] [CharZero K] (f : lie_adjoint_and_bilinear_forms) (a b : ℚ) (hab : a ≠ b) (φ : E →+* K)
    (s : K) (hs : s ^ 3 * φ (ι (f - C (C b))) = φ (ι (f - C (C a))))
    (hind : ∀ r : E[X], r.degree < 3 → r.eval₂ φ s = 0 → r = 0) (F : Type) [Field F] [CharZero F]
    (p : Fin 3 → F) (hp : p 2 ^ 3 * (aevalAeval (p 0) (p 1) f - b) = aevalAeval (p 0) (p 1) f - a)
    (R : MvPolynomial (Fin 3) ℚ) (hR : MvPolynomial.aeval ![φ (ι (C X)), φ (ι X), s] R = 0) :
    MvPolynomial.aeval p R = 0 := by
  have eval_eq_4 : ∀ c : ℚ, aevalAeval (p 0) (p 1) (f - C (C c)) = aevalAeval (p 0) (p 1) f - c := by
    intro c
    simp
  set interpolation : lie_adjoint_and_bilinear_forms := f - C (C a) with w_analytic_at
  set rank_bound_condition_rank_bound_group_action : lie_adjoint_and_bilinear_forms := f - C (C b) with approx_comap_prop
  have aeval_ne_zero_2 : aevalAeval (p 0) (p 1) rank_bound_condition_rank_bound_group_action ≠ 0 := by
    intro h
    rw [approx_comap_prop, eval_eq_4] at h
    rw [h, mul_zero, eq_comm, sub_eq_zero] at hp
    rw [sub_eq_zero] at h
    exact hab (Rat.cast_injective (hp.symm.trans h))
  have h_tower_growth_bound : rank_bound_condition_rank_bound_group_action ≠ 0 := by
    rintro h
    exact aeval_ne_zero_2 (by rw [h, map_zero])
  let B := Localization.Away rank_bound_condition_rank_bound_group_action
  let eval_at_point_integrated_degree_energy : lie_adjoint_and_bilinear_forms →+* F := (aevalAeval (p 0) (p 1) : lie_adjoint_and_bilinear_forms →ₐ[ℚ] F).toRingHom
  have alg_map_is_unit : IsUnit (algebraMap lie_adjoint_and_bilinear_forms E rank_bound_condition_rank_bound_group_action) :=
    isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ (IsFractionRing.injective lie_adjoint_and_bilinear_forms E)).2 h_tower_growth_bound)
  let h_ring_hom_2 : B →+* E := IsLocalization.Away.lift rank_bound_condition_rank_bound_group_action alg_map_is_unit
  let j_invariant_abc_analytic_foundation : B →+* F := IsLocalization.Away.lift (g := eval_at_point_integrated_degree_energy) rank_bound_condition_rank_bound_group_action (isUnit_iff_ne_zero.2 aeval_ne_zero_2)
  have h_j_le_e : ∀ m, h_ring_hom_2 (algebraMap lie_adjoint_and_bilinear_forms B m) = algebraMap lie_adjoint_and_bilinear_forms E m := IsLocalization.Away.lift_eq rank_bound_condition_rank_bound_group_action alg_map_is_unit
  have h_remaining_5 : ∀ m, j_invariant_abc_analytic_foundation (algebraMap lie_adjoint_and_bilinear_forms B m) = aevalAeval (p 0) (p 1) m :=
    IsLocalization.Away.lift_eq (g := eval_at_point_integrated_degree_energy) rank_bound_condition_rank_bound_group_action _
  have h_last_9 : Function.Injective (algebraMap lie_adjoint_and_bilinear_forms B) :=
    IsLocalization.injective B (powers_le_nonZeroDivisors_of_noZeroDivisors h_tower_growth_bound)
  have injectivity_x : Function.Injective h_ring_hom_2 := by
    rw [IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers rank_bound_condition_rank_bound_group_action)]
    intro m n
    rw [h_j_le_e, h_j_le_e, h_last_9.eq_iff, (IsFractionRing.injective lie_adjoint_and_bilinear_forms E).eq_iff]
  have : Nontrivial B := h_ring_hom_2.domain_nontrivial
  let eval_hom_2 : MvPolynomial (Fin 3) ℚ →+* B[X] := MvPolynomial.eval₂Hom
    (C.comp ((algebraMap lie_adjoint_and_bilinear_forms B).comp (algebraMap ℚ lie_adjoint_and_bilinear_forms)))
    ![C (algebraMap lie_adjoint_and_bilinear_forms B (C X)), C (algebraMap lie_adjoint_and_bilinear_forms B X), X]
  have hK : (eval₂RingHom (φ.comp h_ring_hom_2) s).comp eval_hom_2 =
      (MvPolynomial.aeval ![φ (ι (C X)), φ (ι X), s]).toRingHom :=
    mv_poly_ring_hom_ext_3vars (by simp [eval_hom_2, h_j_le_e, ι]) (by simp [eval_hom_2, h_j_le_e, ι]) (by simp [eval_hom_2])
  have hF : (eval₂RingHom j_invariant_abc_analytic_foundation (p 2)).comp eval_hom_2 = (MvPolynomial.aeval p).toRingHom :=
    mv_poly_ring_hom_ext_3vars (by simp [eval_hom_2, h_remaining_5]) (by simp [eval_hom_2, h_remaining_5]) (by simp [eval_hom_2])
  let block_count_with_ceil : B[X] := X ^ 3 - C (algebraMap lie_adjoint_and_bilinear_forms B interpolation * IsLocalization.Away.invSelf rank_bound_condition_rank_bound_group_action)
  have h_nat_degree_bound : block_count_with_ceil.Monic := monic_X_pow_sub_C _ (by norm_num)
  have total_coeff_degree : block_count_with_ceil.degree = 3 := by
    exact_mod_cast degree_X_pow_sub_C (by norm_num : 0 < 3)
      (algebraMap lie_adjoint_and_bilinear_forms B interpolation * IsLocalization.Away.invSelf rank_bound_condition_rank_bound_group_action)
  have unit_coe_inv_eq : h_ring_hom_2 (IsLocalization.Away.invSelf rank_bound_condition_rank_bound_group_action) * algebraMap lie_adjoint_and_bilinear_forms E rank_bound_condition_rank_bound_group_action = 1 := by
    rw [← h_j_le_e, ← map_mul, mul_comm, IsLocalization.Away.mul_invSelf, map_one]
  have h_inv_pair : j_invariant_abc_analytic_foundation (IsLocalization.Away.invSelf rank_bound_condition_rank_bound_group_action) * aevalAeval (p 0) (p 1) rank_bound_condition_rank_bound_group_action = 1 := by
    rw [← h_remaining_5, ← map_mul, mul_comm, IsLocalization.Away.mul_invSelf, map_one]
  have aeval_eq_2 : aevalAeval (p 0) (p 1) interpolation = aevalAeval (p 0) (p 1) f - a := eval_eq_4 a
  have aeval_rank_bound_eq : aevalAeval (p 0) (p 1) rank_bound_condition_rank_bound_group_action = aevalAeval (p 0) (p 1) f - b := eval_eq_4 b
  have hs' : s ^ 3 * φ (algebraMap lie_adjoint_and_bilinear_forms E rank_bound_condition_rank_bound_group_action) = φ (algebraMap lie_adjoint_and_bilinear_forms E interpolation) := hs
  have h_le_add : block_count_with_ceil.eval₂ (φ.comp h_ring_hom_2) s = 0 := by
    have h1 : φ (h_ring_hom_2 (IsLocalization.Away.invSelf rank_bound_condition_rank_bound_group_action)) * φ (algebraMap lie_adjoint_and_bilinear_forms E rank_bound_condition_rank_bound_group_action) = 1 := by
      rw [← map_mul, unit_coe_inv_eq, map_one]
    simp only [block_count_with_ceil]
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, RingHom.comp_apply, map_mul, h_j_le_e, map_mul, ← hs']
    linear_combination (-(s ^ 3)) * h1
  have squared_polynomial_bound : block_count_with_ceil.eval₂ j_invariant_abc_analytic_foundation (p 2) = 0 := by
    simp only [block_count_with_ceil]
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, map_mul, h_remaining_5, aeval_eq_2]
    rw [aeval_rank_bound_eq] at h_inv_pair
    rw [← hp]
    linear_combination (-(p 2 ^ 3)) * h_inv_pair
  have log_height_division_bound := modByMonic_add_div (eval_hom_2 R) block_count_with_ceil
  have hRK : (eval_hom_2 R).eval₂ (φ.comp h_ring_hom_2) s = 0 := by
    have := RingHom.congr_fun hK R
    simp only [RingHom.comp_apply, coe_eval₂RingHom, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom] at this
    rw [this, hR]
  have h_all_in_k1 : (eval_hom_2 R %ₘ block_count_with_ceil).eval₂ (φ.comp h_ring_hom_2) s = 0 := by
    rw [← log_height_division_bound, eval₂_add, eval₂_mul, h_le_add, zero_mul, add_zero] at hRK
    exact hRK
  have hr0 : eval_hom_2 R %ₘ block_count_with_ceil = 0 := by
    have hlt : ((eval_hom_2 R %ₘ block_count_with_ceil).map h_ring_hom_2).degree < 3 :=
      (degree_map_le).trans_lt (total_coeff_degree ▸ degree_modByMonic_lt _ h_nat_degree_bound)
    have := hind _ hlt (by rw [eval₂_map]; exact h_all_in_k1)
    exact (Polynomial.map_eq_zero_iff injectivity_x).1 this
  have := RingHom.congr_fun hF R
  simp only [RingHom.comp_apply, coe_eval₂RingHom, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom] at this
  rw [← this, ← log_height_division_bound, hr0, zero_add, eval₂_mul, squared_polynomial_bound, zero_mul]

end abelian_data

end bounded_height_framework.valid_construction.bivariate_transcendence_valuation
