import Proofs.hensel_dvr_implications
import Proofs.homogeneous_value_adjoin
import Proofs.homogeneous_aeval_ratios
import Proofs.integral_closure_partial_derivs

open MvPolynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main
open chart_data_matrix_quadratic_forms ratio_subalgebra_finiteness coordinate_ring_property



private theorem nonzero_poly_has_nonzero_pderiv {L : Type} [Field L] {δ : ℕ} {G : MvPolynomial (Fin 3) L} (hG : G.IsHomogeneous δ)
    (aeval_homogeneous_scaling_span_integrality_transcendence : nonzero_solution_implies_nonvanishing_jacobian G) (k : Fin 3) (x : Fin 3 → L) (hk : x k = 1) (hx : eval x G = 0) :
    ∃ j ≠ k, eval x (pderiv j G) ≠ 0 := by
  by_contra kernel_nonzero
  push Not at kernel_nonzero
  have h := congrArg (eval x) hG.sum_X_mul_pderiv
  simp only [map_sum, map_mul, eval_X, map_nsmul, hx, smul_zero] at h
  rw [Finset.sum_eq_single k (fun j _ hj => by rw [kernel_nonzero j hj, mul_zero]) (by simp), hk, one_mul] at h
  have h0 := aeval_homogeneous_scaling_span_integrality_transcendence L (RingHom.id L) x hx fun i => by
    by_cases hi : i = k
    · subst hi; exact h
    · exact kernel_nonzero i hi
  have := congrFun h0 k
  simp [hk] at this

private theorem integral_element_in_valuation_subring_lift_preservation_main_theorems {L K : Type} [Field L] [Field K] [Algebra L K] (R : Subalgebra L K)
    [IsIntegrallyClosed R] {x : K} (a b : R) (hx : x = a / b) (hint : IsIntegral R x) : x ∈ R := by
  have hinj : Function.Injective (Algebra.ofId R K) := Subtype.val_injective
  set φ := IsFractionRing.liftAlgHom (K := FractionRing R) hinj
  have hφ : ∀ r : R, φ (algebraMap R (FractionRing R) r) = r := fun r => by simp [φ]
  have hy : φ (algebraMap R (FractionRing R) a / algebraMap R (FractionRing R) b) = x := by
    rw [map_div₀, hφ, hφ, hx]
  rw [← hy] at hint
  obtain ⟨r, hr⟩ := (isIntegrallyClosed_iff (FractionRing R)).1 inferInstance
    ((isIntegral_algHom_iff φ φ.toRingHom.injective).1 hint)
  rw [← hy, ← hr, hφ]; exact r.2

private theorem intersection_integrally_closed {L K : Type} [Field L] [Field K] [Algebra L K] (A R₁ R₂ : Subalgebra L K)
    (h₁ : A ≤ R₁) (h₂ : A ≤ R₂) (h : R₁ ⊓ R₂ ≤ A) [IsIntegrallyClosed R₁] [IsIntegrallyClosed R₂] :
    IsIntegrallyClosed A := by
  rw [isIntegrallyClosed_iff (FractionRing A)]
  intro x hx
  have hinj : Function.Injective (Algebra.ofId A K) := Subtype.val_injective
  set φ := IsFractionRing.liftAlgHom (K := FractionRing A) hinj
  have hφ : ∀ r : A, φ (algebraMap A (FractionRing A) r) = r := fun r => by simp [φ]
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors A) x
  have hb : (b : A) ≠ 0 := nonZeroDivisors.ne_zero b.2
  have h_derivative_bound_5 : ((b : A) : K) ≠ 0 := fun h0 => hb (Subtype.ext h0)
  have hx' : φ x = (a : K) / ((b : A) : K) := by
    rw [eq_div_iff h_derivative_bound_5]
    have := congrArg φ hab
    rwa [map_mul, hφ, hφ] at this
  have hint : IsIntegral A (φ x) := (isIntegral_algHom_iff φ φ.toRingHom.injective).2 hx
  have hmem : ∀ (R : Subalgebra L K) [IsIntegrallyClosed R], A ≤ R → φ x ∈ R := fun R _ hR => by
    let : Algebra A R := (Subalgebra.inclusion hR).toAlgebra
    have : IsScalarTower A R K := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact integral_element_in_valuation_subring_lift_preservation_main_theorems R (Subalgebra.inclusion hR a) (Subalgebra.inclusion hR b) hx' hint.tower_top
  have hA : φ x ∈ A := h ⟨hmem R₁ h₁, hmem R₂ h₂⟩
  refine ⟨⟨φ x, hA⟩, φ.toRingHom.injective ?_⟩
  change φ _ = φ x
  rw [hφ]

private theorem power_series_linear_independence {R : Type} [Field R] (N : ℕ) (f : ℕ → R⸨X⸩)
    (hf : ∀ j, integral_covering_and_lifting.leading_term_at_k (N + j) (f j)) :
    @LinearIndependent ℕ R R⸨X⸩ f _ _ Algebra.toModule := by
  classical
  let : Module R R⸨X⸩ := Algebra.toModule
  have key : ∀ (r : R) (y : R⸨X⸩) (n : ℤ), (algebraMap R R⸨X⸩ r * y).coeff n = r * y.coeff n := fun r y n => by
    have hC : algebraMap R R⸨X⸩ r = HahnSeries.C r := by
      rw [HahnSeries.algebraMap_apply']
      simp
    rw [hC, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
  rw [linearIndependent_iff']
  intro s g hg i hi
  by_contra kernel_nonzero
  set t := s.filter fun j => g j ≠ 0
  have ht : t.Nonempty := ⟨i, by simp [t, hi, kernel_nonzero]⟩
  have hm : t.max' ht ∈ t := t.max'_mem ht
  simp only [Algebra.smul_def] at hg
  have hc := congrArg (fun y : R⸨X⸩ => y.coeff (-((N + t.max' ht : ℕ) : ℤ))) hg
  simp only [HahnSeries.coeff_sum, key, HahnSeries.coeff_zero] at hc
  rw [Finset.sum_eq_single (t.max' ht), (hf _).1, mul_one] at hc
  · exact (Finset.mem_filter.1 hm).2 hc
  · intro j hj hjm
    by_cases h_gj_eq_zero : g j = 0
    · simp [h_gj_eq_zero]
    · have j_plus_one_le_t : j ∈ t := Finset.mem_filter.2 ⟨hj, h_gj_eq_zero⟩
      have hlt : j < t.max' ht := lt_of_le_of_ne (t.le_max' j j_plus_one_le_t) hjm
      rw [(hf j).2 _ (by push_cast; omega), mul_zero]
  · intro h; exact absurd (Finset.mem_filter.1 hm).1 h


theorem five_hypotheses_imply_integral_closure : five_hypotheses_implies_integral_closure_clearing := by
  intro cells interleaved_element_construction h_pm_bound_2 pm δ L _ G X hpos
  obtain ⟨hG, aeval_homogeneous_scaling_span_integrality_transcendence, h_nat_degree_bound_3, h_log_height_nonneg_4, hX1, ρ, commutator_in_r⟩ := id hpos
  have hmem : ∀ y, y ∈ special_subalgebra X ↔ is_integral_over_adjoin X y := ((interleaved_element_construction δ L G hG).2 _ X ρ commutator_in_r).1
  have hc : ∀ i, (X i).coeff 0 = (![0, 1, 0] : Fin 3 → L) i := fun i => (commutator_in_r.2.1 i).1
  have hreg : ∀ y, y ∈ special_subalgebra X ↔
      (∃ (n : ℕ) (H : MvPolynomial (Fin 3) L), H.IsHomogeneous n ∧ y * X 0 ^ n = aeval X H) ∧
      ∃ (n : ℕ) (H : MvPolynomial (Fin 3) L), H.IsHomogeneous n ∧ y * X 2 ^ n = aeval X H := fun y => by
    rw [hmem, iff_two_sided X y (by simpa using hc 0) (by simpa using hc 1) (by simpa using hc 2)]
  have x_zero_ne_zero : X 0 ≠ 0 := by
    rw [h_log_height_nonneg_4]; exact HahnSeries.single_ne_zero one_ne_zero
  have hψ : ∀ k, X k ≠ 0 → aeval (fun i => X i * (X k)⁻¹) G = 0 := fun k hk => by
    have := aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hG (X k)⁻¹ X
    simp only [mul_comm _ (X k)⁻¹] at this ⊢
    rw [this, commutator_in_r.1, mul_zero]
  have hnorm : ∀ k, X k ≠ 0 → IsAlgClosed L →
      IsIntegrallyClosed (Algebra.adjoin L (Set.range fun i => X i * (X k)⁻¹)) := fun k hk _ =>
    integral_closure_via_partial_derivatives _ k G (mul_inv_cancel₀ hk) (hψ k hk)
      (nonzero_poly_has_nonzero_pderiv hG aeval_homogeneous_scaling_span_integrality_transcendence k)
  have posDef_trivial_identity : ∀ y, X 2 = 0 →
      ∃ (n : ℕ) (H : MvPolynomial (Fin 3) L), H.IsHomogeneous n ∧ y * X 2 ^ n = aeval X H :=
    fun y h => ⟨1, 0, isHomogeneous_zero _ _ _, by simp [h]⟩
  by_cases h2 : X 2 = 0
  · have heq : special_subalgebra X = Algebra.adjoin L (Set.range fun i => X i * (X 0)⁻¹) := by
      ext y; rw [hreg, adjoin_membership_char X 0 x_zero_ne_zero]; exact ⟨fun h => h.1, fun h => ⟨h, posDef_trivial_identity y h2⟩⟩
    refine ⟨fun hL => heq ▸ hnorm 0 x_zero_ne_zero hL, (X 0)⁻¹, inv_ne_zero x_zero_ne_zero, fun i => ?_⟩
    rw [heq, adjoin_membership_char X 0 x_zero_ne_zero]
    exact ⟨1, MvPolynomial.X i, isHomogeneous_X _ _, by field_simp [x_zero_ne_zero]; simp⟩
  · have hle₁ : special_subalgebra X ≤ Algebra.adjoin L (Set.range fun i => X i * (X 0)⁻¹) := fun y hy => by
      rw [hreg] at hy; rw [adjoin_membership_char X 0 x_zero_ne_zero]; exact hy.1
    have hle₂ : special_subalgebra X ≤ Algebra.adjoin L (Set.range fun i => X i * (X 2)⁻¹) := fun y hy => by
      rw [hreg] at hy; rw [adjoin_membership_char X 2 h2]; exact hy.2
    have hinf : ∀ y, y ∈ Algebra.adjoin L (Set.range fun i => X i * (X 0)⁻¹) →
        y ∈ Algebra.adjoin L (Set.range fun i => X i * (X 2)⁻¹) → y ∈ special_subalgebra X := fun y h₁ h₂ => by
      rw [adjoin_membership_char X 0 x_zero_ne_zero] at h₁; rw [adjoin_membership_char X 2 h2] at h₂; exact (hreg y).2 ⟨h₁, h₂⟩
    refine ⟨fun hL => ?_, ?_⟩
    · have := hnorm 0 x_zero_ne_zero hL
      have := hnorm 2 h2 hL
      exact intersection_integrally_closed _ _ _ hle₁ hle₂ fun y hy => hinf y hy.1 hy.2
    · obtain ⟨D, hD, h_pm_bound⟩ := pm δ L G X hpos
      have h_hahn_series_unit : (fun i => (X i).map (RingHom.id L)) = X := by
        funext i; ext n; simp [HahnSeries.map_coeff]
      have ring_hom_id_map_eq_self : D.map (RingHom.id L) = D := by
        cases D; simp only [integral_covering_and_lifting.step_function_structure_matrix_step_filtration_foundations.map, integral_covering_and_lifting.step_function_structure_matrix_step_filtration_foundations.mk.injEq, true_and]; funext j; ext n; simp [HahnSeries.map_coeff]
      have mv_poly_bounded : D.ring = special_subalgebra X := by
        have := h_pm_bound L (RingHom.id L); rwa [ring_hom_id_map_eq_self, h_hahn_series_unit] at this
      have hmonic := (cells.height_with_iff.ring_span_char L (genus_2 δ) D hD).2.1
      have weighted_monomial_function : ∀ j, D.f (2 * genus_2 δ + j) ∈ special_subalgebra X := fun j => by
        rw [← mv_poly_bounded]; exact Algebra.subset_adjoin ⟨_, rfl⟩
      obtain ⟨c, hc0, c_le_x⟩ := exists_common_scalar_in_adjoins δ G X hG h_nat_degree_bound_3 commutator_in_r.1 x_zero_ne_zero (by rw [hX1]) h2
        (fun j => D.f (2 * genus_2 δ + j))
        (power_series_linear_independence (2 * genus_2 δ) _ fun j => hmonic _ (Nat.le_add_right _ _))
        (fun j => hle₁ (weighted_monomial_function j)) (fun j => hle₂ (weighted_monomial_function j))
      exact ⟨c, hc0, fun i => hinf _ (c_le_x i).1 (c_le_x i).2⟩


end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main
