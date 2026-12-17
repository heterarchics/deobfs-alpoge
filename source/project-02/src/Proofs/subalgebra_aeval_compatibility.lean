import Proofs.jacobian_chart_compatibility
import Proofs.hahn_series_base_change_3
import Proofs.power_series_basis_span
import Proofs.curve_point_valuation
import Proofs.ideal_span_common_zero
import Proofs.ring_element_basis_decomposition
import Proofs.neg_vanishing_bound_algebra

noncomputable section

open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle

open curve_point_valuation_bounds



private theorem subalgebra_closed_under_eval {S T : Type} [CommRing S] [CommRing T] [Algebra S T] (A : Subalgebra S T)
    {y z : T} (hy : y ∈ A) (hz : z ∈ A) (Q : MvPolynomial (Fin 2) S) : MvPolynomial.aeval ![y, z] Q ∈ A := by
  have h : MvPolynomial.aeval ![y, z] Q ∈ Algebra.adjoin S (Set.range ![y, z]) := by
    rw [← MvPolynomial.aeval_range]
    exact ⟨Q, rfl⟩
  refine Algebra.adjoin_le ?_ h
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact hy
  · exact hz

private theorem algebra_hom_commutes_with_eval {L T : Type} [Field L] [CommRing T] [Algebra L T] (A : Subalgebra L T)
    (χ : A →ₐ[L] L) {y z : T} (hy : y ∈ A) (hz : z ∈ A) (Q : MvPolynomial (Fin 2) L) :
    χ ⟨MvPolynomial.aeval ![y, z] Q, subalgebra_closed_under_eval A hy hz Q⟩ =
      MvPolynomial.eval ![χ ⟨y, hy⟩, χ ⟨z, hz⟩] Q := by
  have h1 : (⟨MvPolynomial.aeval ![y, z] Q, subalgebra_closed_under_eval A hy hz Q⟩ : A) =
      MvPolynomial.aeval ![(⟨y, hy⟩ : A), ⟨z, hz⟩] Q := by
    apply Subtype.ext
    change MvPolynomial.aeval ![y, z] Q = A.val (MvPolynomial.aeval ![(⟨y, hy⟩ : A), ⟨z, hz⟩] Q)
    have frame_derivative_formula : (fun i => A.val (![(⟨y, hy⟩ : A), ⟨z, hz⟩] i)) = ![y, z] := by
      funext i
      fin_cases i <;> rfl
    rw [MvPolynomial.comp_aeval_apply, frame_derivative_formula]
  have frame_derivative_formula : (fun i => χ (![(⟨y, hy⟩ : A), ⟨z, hz⟩] i)) = ![χ ⟨y, hy⟩, χ ⟨z, hz⟩] := by
    funext i
    fin_cases i <;> rfl
  rw [h1, MvPolynomial.comp_aeval_apply, frame_derivative_formula]
  rfl

theorem is_jacobian_chart_compatibility_lifting : cond_a_p_q_r := by
  intro hS hSR h_cond_3 R _ _ g C hg h_j_bound_5 hC
  set N := (4 * g + 2) ^ 4 with card_def_2
  have hunit : ∀ k : ℕ, 0 < k → k ≤ N → IsUnit (k : R) := by
    intro k hk transition_bound
    obtain ⟨c, hc⟩ := Nat.dvd_factorial hk transition_bound
    have h : IsUnit ((small g : ℕ) : R) := h_j_bound_5
    rw [small, hc, Nat.cast_mul] at h
    exact isUnit_of_mul_isUnit_left h
  have h_g_le_n : 4 * g + 1 ≤ N := by
    have : 4 * g + 2 ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
    omega
  have hu : IsUnit ((4 * g + 1 : ℕ) : R) := hunit _ (by omega) h_g_le_n
  have hcop : (4 * g + 1).Coprime (4 * g) := by
    rw [Nat.coprime_comm, Nat.coprime_self_add_right]
    exact Nat.coprime_one_right _
  have hrel : ∀ (t : Fin (4 * g + 1) → Fin (N + 1)) (u : Fin (4 * g) → Fin (N + 1)),
      ∃ F, bivariate_vanishing_with_weighted_degree_bound (4 * g + 1) (4 * g) (curve_point_with_extra C t) (curve_point C u) F := fun t u =>
    (hS.relation R (4 * g + 1) (4 * g) _ _ (by omega) (by omega) hcop (poly_4g1_has_valuation_bound hC t)
      (poly_4g_has_valuation_bound hC u)).2.2.2 g C inferInstance hC (poly_of_4g1_indices_in_ring t) (poly_of_4g_indices_in_ring u)
  choose F hF using hrel
  set D : (Fin (4 * g + 1) → Fin (N + 1)) × (Fin (4 * g) → Fin (N + 1)) → R⸨X⸩ := fun l =>
    (↑hu.unit⁻¹ : R) • MvPolynomial.aeval ![curve_point_with_extra C l.1, curve_point C l.2] (MvPolynomial.pderiv 1 (F l.1 l.2))
    with hd_def
  have hD : ∀ l, D l ∈ C.ring := fun l =>
    subalgebra_closed_under_smul_from_base _ _ (subalgebra_closed_under_eval _ (poly_of_4g1_indices_in_ring l.1) (poly_of_4g_indices_in_ring l.2) _)
  have hm := derivative_valuation_bound_curve_point_valuation_bounds (by omega) hu (poly_4g1_has_valuation_bound hC 0) (poly_4g_has_valuation_bound hC 0) (hF 0 0)
  obtain ⟨r, δ, hδ⟩ := weighted_degree_support.base_change_ideal_span hC D hD (0, 0) hm
  refine ⟨r, δ, fun L _ _ ρ => ?_⟩
  have hC' := BaseChange.map_preserves_surjectivity ρ hC
  have h_intro_26 : ∀ i j : Fin (N + 1), ((i : ℕ) : L) = ((j : ℕ) : L) → i = j := by
    have key : ∀ i j : Fin (N + 1), (i : ℕ) < j → ((i : ℕ) : L) ≠ ((j : ℕ) : L) := by
      intro i j hij heq
      have h2 : IsUnit (ρ ((j - i : ℕ) : R)) := (hunit _ (by omega) (by omega)).map ρ
      rw [map_natCast, Nat.cast_sub hij.le, heq, sub_self] at h2
      exact not_isUnit_zero h2
    intro i j hij
    rcases lt_trichotomy (i : ℕ) j with h | h | h
    · exact absurd hij (key i j h)
    · exact Fin.ext h
    · exact absurd hij.symm (key j i h)
  have : Algebra.FiniteType L (C.map ρ).ring := by
    refine (Subalgebra.fg_iff_finiteType (C.map ρ).ring).1 ⟨((Set.finite_Iic (4 * g + 1)).image (C.map ρ).f).toFinset, ?_⟩
    rw [Set.Finite.coe_toFinset, ← power_series_basis_span.ring_is_adjoin_finite_set hC']
  have hF' : ∀ t u, bivariate_vanishing_with_weighted_degree_bound (4 * g + 1) (4 * g) (curve_point_with_extra (C.map ρ) t) (curve_point (C.map ρ) u)
      (MvPolynomial.map ρ (F t u)) := fun t u => by
    rw [← poly_4g1_commutes_with_ring_map, ← poly_4g_commutes_with_ring_map]
    exact relation_preserved_under_map_curve_point_valuation_bounds ρ (hF t u)
  rw [hδ L ρ, ideal_span_surjoints_no_common_zero.ideal_span_top_iff_no_common_zero (L := L),
    ring_element_decomposition_kernel.integrally_closed_iff_jacobian_nonvanishing hSR h_cond_3 hC' hg h_intro_26 h_g_le_n _ hF']
  refine forall_congr' fun χ => ?_
  have h_map_rho_eq : ∀ l, (D l).map ρ = ρ (↑hu.unit⁻¹ : R) • MvPolynomial.aeval
      ![curve_point_with_extra (C.map ρ) l.1, curve_point (C.map ρ) l.2] (MvPolynomial.pderiv 1 (MvPolynomial.map ρ (F l.1 l.2))) := by
    intro l
    rw [hd_def, BaseChange.hahn_series_map_smul_base_change_3, aeval_two_vars_commutes_with_map, poly_4g1_commutes_with_ring_map, poly_4g_commutes_with_ring_map, MvPolynomial.pderiv_map]
  have key : ∀ l, χ ⟨(D l).map ρ, BaseChange.map_ring_membership ρ (hD l)⟩ = ρ (↑hu.unit⁻¹ : R) *
      MvPolynomial.eval ![χ ⟨curve_point_with_extra (C.map ρ) l.1, poly_of_4g1_indices_in_ring l.1⟩, χ ⟨curve_point (C.map ρ) l.2, poly_of_4g_indices_in_ring l.2⟩]
        (MvPolynomial.pderiv 1 (MvPolynomial.map ρ (F l.1 l.2))) := by
    intro l
    have hmem := subalgebra_closed_under_eval (C.map ρ).ring (poly_of_4g1_indices_in_ring l.1) (poly_of_4g_indices_in_ring l.2)
      (MvPolynomial.pderiv 1 (MvPolynomial.map ρ (F l.1 l.2)))
    have h1 : (⟨(D l).map ρ, BaseChange.map_ring_membership ρ (hD l)⟩ : (C.map ρ).ring) =
        algebraMap L (C.map ρ).ring (ρ (↑hu.unit⁻¹ : R)) * ⟨_, hmem⟩ := by
      apply Subtype.ext
      change (D l).map ρ = (algebraMap L (C.map ρ).ring (ρ (↑hu.unit⁻¹ : R)) * ⟨_, hmem⟩ : (C.map ρ).ring).1
      rw [h_map_rho_eq l, smul_eq_algebraMap_mul]
      rfl
    rw [h1, map_mul, AlgHom.commutes, algebra_hom_commutes_with_eval]
    rfl
  have kernel_nonzero : ρ (↑hu.unit⁻¹ : R) ≠ 0 := ((Units.isUnit _).map ρ).ne_zero
  simp only [key, ne_eq, mul_eq_zero, kernel_nonzero, false_or, Prod.exists]

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle
