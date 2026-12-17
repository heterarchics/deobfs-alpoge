import Proofs.hensel_dvr_implications
import Proofs.curve_point_valuation
import Proofs.ring_element_basis_decomposition
import Proofs.curve_generator_basis

noncomputable section

open scoped LaurentSeries TensorProduct

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.smooth_approximation_tools_2.hahn_series_splitting.splitting_character_existence
open integral_covering_and_lifting integral_covering_and_lifting.coefficient_bundle curve_point_valuation_bounds integral_covering_and_lifting.coefficient_bundle.smooth_approximation_tools_2.ideal_integral_closure.curve_generators_and_smoothness

private theorem chart_hom_existence {R : Type} [CommRing R] {g : ℕ} {D : step_function_structure_matrix_step_filtration_foundations R g} (hD : D.good_hypotheses) {L : Type}
    [Field L] (ψ : D.ring →+* L) :
    ∃ χ : (D.map (ψ.comp (algebraMap R D.ring))).ring →ₐ[L] L,
      ∀ x : D.ring, χ (pair_data_map D (ψ.comp (algebraMap R D.ring)) x) = ψ x := by
  set ρ : R →+* L := ψ.comp (algebraMap R D.ring) with hρ
  let _ : Algebra R L := ρ.toAlgebra
  let _ : Algebra R (D.map ρ).ring := ((algebraMap L (D.map ρ).ring).comp ρ).toAlgebra
  have : IsScalarTower R L (D.map ρ).ring := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let φ : D.ring →ₐ[R] (D.map ρ).ring :=
    { pair_data_map D ρ with
      commutes' := fun r => by
        apply Subtype.ext
        show (algebraMap R R⸨X⸩ r).map ρ = algebraMap L L⸨X⸩ (ρ r)
        rw [hahn_algebra_map_single_zero, BaseChange.hahn_series_map_single, hahn_algebra_map_single_zero] }
  let e₀ : L ⊗[R] D.ring →ₐ[L] (D.map ρ).ring :=
    Algebra.TensorProduct.lift (Algebra.ofId L _) φ fun _ _ => Commute.all _ _
  let block_count_from_fintype := Algebra.TensorProduct.basis L (basis_extension hD)
  have frame_derivative_formula : ∀ i, e₀ (block_count_from_fintype i) = ⟨(D.map ρ).f i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ := fun i => by
    rw [Algebra.TensorProduct.basis_apply, Algebra.TensorProduct.lift_tmul, map_one, one_mul, basis_element_is_power]
    rfl
  have hli : LinearIndependent L fun i => e₀ (block_count_from_fintype i) := by
    have h := generators_linearly_independent (BaseChange.map_preserves_surjectivity ρ hD)
    have heq : (fun i : {l : ℕ // l ∉ D.cardinality_delta_norm_bounds} => e₀ (block_count_from_fintype i)) = adjoin_element_outside_support (D.map ρ) :=
      funext fun i => by rw [frame_derivative_formula]; rfl
    rw [heq]
    exact h
  have hinj : Function.Injective e₀ := by
    have heq : e₀.toLinearMap = (Finsupp.linearCombination L fun i => e₀ (block_count_from_fintype i)) ∘ₗ block_count_from_fintype.repr.toLinearMap :=
      block_count_from_fintype.ext fun i => by simp
    have h2 : Function.Injective ((Finsupp.linearCombination L fun i => e₀ (block_count_from_fintype i)) ∘ₗ block_count_from_fintype.repr.toLinearMap) :=
      (show Function.Injective (Finsupp.linearCombination L fun i => e₀ (block_count_from_fintype i)) from hli).comp
        block_count_from_fintype.repr.injective
    rw [← heq] at h2
    exact h2
  have hsurj : Function.Surjective e₀ := by
    intro w
    have hle : (D.map ρ).ring ≤ e₀.range.map (D.map ρ).ring.val := by
      apply Algebra.adjoin_le
      rintro _ ⟨j, rfl⟩
      exact ⟨φ ⟨D.f j, Algebra.subset_adjoin ⟨j, rfl⟩⟩,
        ⟨1 ⊗ₜ ⟨D.f j, Algebra.subset_adjoin ⟨j, rfl⟩⟩, by simp [e₀]⟩, rfl⟩
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hle w.2
    exact ⟨t, Subtype.ext ht⟩
  let e := AlgEquiv.ofBijective e₀ ⟨hinj, hsurj⟩
  let h_linear_map_3 : D.ring →ₐ[R] L := { ψ with commutes' := fun _ => rfl }
  let μ : L ⊗[R] D.ring →ₐ[L] L := Algebra.TensorProduct.lift (Algebra.ofId L L) h_linear_map_3 fun _ _ => Commute.all _ _
  refine ⟨μ.comp e.symm.toAlgHom, fun x => ?_⟩
  have hx : pair_data_map D ρ x = e (1 ⊗ₜ x) := by
    show pair_data_map D ρ x = e₀ (1 ⊗ₜ x)
    simp [e₀, φ]
  rw [AlgHom.comp_apply, hx]
  simp [μ, h_linear_map_3]

private theorem aeval_two_vars_commutes_with_map {R A L : Type} [CommRing R] [CommRing A] [Algebra R A] [CommRing L]
    (ψ : A →+* L) (v : Fin 2 → A) (Q : MvPolynomial (Fin 2) R) :
    ψ (MvPolynomial.aeval v Q) = MvPolynomial.eval (ψ ∘ v) (MvPolynomial.map (ψ.comp (algebraMap R A)) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem nonzero_member_implies_nonzero_element (hC : pair_with_step_bound) {R : Type} [CommRing R] {g : ℕ} {D : step_function_structure_matrix_step_filtration_foundations R g}
    (hD : D.good_hypotheses) (hg : 0 < g) (hs : IsUnit (small g : R)) (hdisc : D.discriminant_divisibility_discriminant_fiber_algebra fun _ : Unit => (1 : R))
    (F : (Fin (4 * g + 1) → Fin ((4 * g + 2) ^ 4 + 1)) → (Fin (4 * g) → Fin ((4 * g + 2) ^ 4 + 1)) →
      MvPolynomial (Fin 2) R)
    (hF : ∀ t u, bivariate_vanishing_with_weighted_degree_bound (4 * g + 1) (4 * g) (curve_point_with_extra D t) (curve_point D u) (F t u))
    {L : Type} [Field L] [IsAlgClosed L] (ψ : D.ring →+* L) :
    ∃ t u, ψ (MvPolynomial.aeval ![(⟨curve_point_with_extra D t, poly_of_4g1_indices_in_ring t⟩ : D.ring), ⟨curve_point D u, poly_of_4g_indices_in_ring u⟩]
        (MvPolynomial.pderiv 1 (F t u))) ≠ 0 := by
  have hunit : ∀ k : ℕ, 0 < k → k ≤ (4 * g + 2) ^ 4 → IsUnit (k : R) := by
    intro k hk transition_bound
    obtain ⟨c, hc⟩ := Nat.dvd_factorial hk transition_bound
    have h : IsUnit ((small g : ℕ) : R) := hs
    rw [small, hc, Nat.cast_mul] at h
    exact isUnit_of_mul_isUnit_left h
  have h_g_le_n : 4 * g + 1 ≤ (4 * g + 2) ^ 4 := by
    have : 4 * g + 2 ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
    omega
  have h_intro_26 : ∀ i j : Fin ((4 * g + 2) ^ 4 + 1), ((i : ℕ) : L) = ((j : ℕ) : L) → i = j := by
    have key : ∀ i j : Fin ((4 * g + 2) ^ 4 + 1), (i : ℕ) < j → ((i : ℕ) : L) ≠ ((j : ℕ) : L) := by
      intro i j hij heq
      have h2 : IsUnit ((ψ.comp (algebraMap R D.ring)) ((j - i : ℕ) : R)) :=
        (hunit (j - i) (by omega) (by omega)).map _
      rw [map_natCast, Nat.cast_sub hij.le, heq, sub_self] at h2
      exact not_isUnit_zero h2
    intro i j hij
    rcases lt_trichotomy (i : ℕ) j with h | h | h
    · exact absurd hij (key i j h)
    · exact Fin.ext h
    · exact absurd hij.symm (key j i h)
  have hF' : ∀ t u, bivariate_vanishing_with_weighted_degree_bound (4 * g + 1) (4 * g) (curve_point_with_extra (D.map (ψ.comp (algebraMap R D.ring))) t)
      (curve_point (D.map (ψ.comp (algebraMap R D.ring))) u)
      (MvPolynomial.map (ψ.comp (algebraMap R D.ring)) (F t u)) := fun t u => by
    rw [← poly_4g1_commutes_with_ring_map, ← poly_4g_commutes_with_ring_map]
    exact relation_preserved_under_map_curve_point_valuation_bounds _ (hF t u)
  have hnorm : IsIntegrallyClosed (D.map (ψ.comp (algebraMap R D.ring))).ring :=
    (hdisc L (ψ.comp (algebraMap R D.ring))).1 ⟨(), by simp⟩
  rw [ring_element_decomposition_kernel.integrally_closed_iff_jacobian_nonvanishing hC.root_valuation_transfer_holds hC.ideal_integral_closure_2
    (BaseChange.map_preserves_surjectivity _ hD) hg h_intro_26 h_g_le_n _ hF'] at hnorm
  obtain ⟨χ, hχ⟩ := chart_hom_existence hD ψ
  obtain ⟨t, u, htu⟩ := hnorm χ
  refine ⟨t, u, ?_⟩
  have hy : χ ⟨curve_point_with_extra (D.map (ψ.comp (algebraMap R D.ring))) t, poly_of_4g1_indices_in_ring t⟩ = ψ ⟨curve_point_with_extra D t, poly_of_4g1_indices_in_ring t⟩ := by
    rw [← hχ]
    congr 1
    exact Subtype.ext (poly_4g1_commutes_with_ring_map _ D t).symm
  have hz : χ ⟨curve_point (D.map (ψ.comp (algebraMap R D.ring))) u, poly_of_4g_indices_in_ring u⟩ = ψ ⟨curve_point D u, poly_of_4g_indices_in_ring u⟩ := by
    rw [← hχ]
    congr 1
    exact Subtype.ext (poly_4g_commutes_with_ring_map _ D u).symm
  rw [hy, hz, MvPolynomial.pderiv_map] at htu
  have frame_derivative_formula : ![ψ ⟨curve_point_with_extra D t, poly_of_4g1_indices_in_ring t⟩, ψ ⟨curve_point D u, poly_of_4g_indices_in_ring u⟩] =
      ψ ∘ ![(⟨curve_point_with_extra D t, poly_of_4g1_indices_in_ring t⟩ : D.ring), ⟨curve_point D u, poly_of_4g_indices_in_ring u⟩] := by
    funext i
    fin_cases i <;> rfl
  rwa [frame_derivative_formula, ← aeval_two_vars_commutes_with_map] at htu

theorem span_range_f_is_top (hC : pair_with_step_bound) {R : Type} [CommRing R] {g : ℕ} {D : step_function_structure_matrix_step_filtration_foundations R g}
    (hD : D.good_hypotheses) (hg : 0 < g) (hs : IsUnit (small g : R)) (hdisc : D.discriminant_divisibility_discriminant_fiber_algebra fun _ : Unit => (1 : R))
    (F : (Fin (4 * g + 1) → Fin ((4 * g + 2) ^ 4 + 1)) → (Fin (4 * g) → Fin ((4 * g + 2) ^ 4 + 1)) →
      MvPolynomial (Fin 2) R)
    (hF : ∀ t u, bivariate_vanishing_with_weighted_degree_bound (4 * g + 1) (4 * g) (curve_point_with_extra D t) (curve_point D u) (F t u)) :
    Ideal.span (Set.range fun l : (Fin (4 * g + 1) → Fin ((4 * g + 2) ^ 4 + 1)) ×
        (Fin (4 * g) → Fin ((4 * g + 2) ^ 4 + 1)) =>
      MvPolynomial.aeval ![(⟨curve_point_with_extra D l.1, poly_of_4g1_indices_in_ring l.1⟩ : D.ring), ⟨curve_point D l.2, poly_of_4g_indices_in_ring l.2⟩]
        (MvPolynomial.pderiv 1 (F l.1 l.2))) = ⊤ := by
  by_contra htop
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ htop
  let _ : Field (D.ring ⧸ m) := Ideal.Quotient.field m
  obtain ⟨t, u, htu⟩ := nonzero_member_implies_nonzero_element hC hD hg hs hdisc F hF
    ((algebraMap (D.ring ⧸ m) (AlgebraicClosure (D.ring ⧸ m))).comp (Ideal.Quotient.mk m))
  apply htu
  rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 (hle (Ideal.subset_span ⟨(t, u), rfl⟩)),
    map_zero]

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.smooth_approximation_tools_2.hahn_series_splitting.splitting_character_existence
