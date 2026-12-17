import Proofs.iterated_derivative_taylor
import Proofs.coordinate_projection
import Proofs.complex_automorphism_extension
import Proofs.transcendence_degree_embedding
import Proofs.ring_hom_extension
import Proofs.primitive_element_separability
import Proofs.gaussian_theta_nullstellensatz

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.Z.A
open MvPolynomial hiding funext
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul map_sub
open Topology
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C coefficient_vanishing_ideal)
variable {κ σ : Type} {η y : κ → ℂ} {P : Ideal (MvPolynomial κ ℂ)} {a h : MvPolynomial κ ℂ}

theorem algebraic_closure_is_alg_closed_valuation_integrality_and_nullstellensatz : IsAlgClosed algebraic_closure_Q_in_C := IsAlgClosure.isAlgClosed (R := ℚ) (K := algebraicClosure ℚ ℂ)
theorem algebraic_closure_countable_valuation_integrality_and_nullstellensatz : (algebraic_closure_Q_in_C : Set ℂ).Countable := (Algebraic.countable ℚ ℂ).mono fun _ hx => mem_algebraicClosure_iff.mp hx
theorem element_is_algebraic_over_integers (c : algebraic_closure_Q_in_C) : IsAlgebraic ℚ (algebraMap algebraic_closure_Q_in_C ℂ c) := mem_algebraicClosure_iff.mp c.2
theorem alg_hom_maps_into_submodule {G : MvPolynomial κ algebraic_closure_Q_in_C} (h : aeval η G = 0) : map (algebraMap algebraic_closure_Q_in_C ℂ) G ∈ coefficient_vanishing_ideal algebraic_closure_Q_in_C η :=
  Ideal.subset_span ⟨fun m => by rw [coeff_map]; exact (G.coeff m).2, (eval_map _ _ _).trans h⟩
theorem ratio_in_multiplicative_set {G : MvPolynomial κ ℚ} (h : aeval η G = 0) : map (algebraMap ℚ ℂ) G ∈ coefficient_vanishing_ideal algebraic_closure_Q_in_C η :=
  Ideal.subset_span ⟨fun m => by rw [coeff_map, eq_ratCast]; exact SubfieldClass.ratCast_mem algebraic_closure_Q_in_C _, (eval_map _ _ _).trans h⟩
theorem rel_le_E4 : coefficient_vanishing_ideal algebraic_closure_Q_in_C η ≤ RingHom.ker (eval η) := Ideal.span_le.2 fun _ h => h.2
theorem coeffs_in_subalgebra_lift (B : Subalgebra algebraic_closure_Q_in_C ℂ) (h : (a.coeffs : Set ℂ) ⊆ B) : ∃ G, map (algebraMap B ℂ) G = a :=
  mem_range_map_iff_coeffs_subset.2 fun x b => ⟨⟨x, h b⟩, rfl⟩
theorem finite_set_in_subalgebra_with_nonvanishing {S : Set ℂ} (h : S.Finite) :
    ∃ B : Subalgebra algebraic_closure_Q_in_C ℂ, S ⊆ B ∧ ∀ c : B, c ≠ 0 → ∃ φ : B →ₐ[algebraic_closure_Q_in_C] algebraic_closure_Q_in_C, φ c ≠ 0 :=
  ⟨Algebra.adjoin algebraic_closure_Q_in_C S, Algebra.subset_adjoin, fun c c0 => by
    have := Algebra.FiniteType.adjoin_of_finite (R := algebraic_closure_Q_in_C) h
    have := algebraic_closure_is_alg_closed_valuation_integrality_and_nullstellensatz
    obtain ⟨D, d, e⟩ := matrix_quadratic_form_bounds.F.field_instance_declaration algebraic_closure_Q_in_C _ (algebraMap algebraic_closure_Q_in_C _).injective c c0
    obtain ⟨ψ, u, v⟩ := e algebraic_closure_Q_in_C (RingHom.id _) d
    exact ⟨⟨ψ, v⟩, u⟩⟩
theorem aeval_vanishing_preserves_degree_bound (B : Subalgebra algebraic_closure_Q_in_C ℂ) (φ : B →ₐ[algebraic_closure_Q_in_C] algebraic_closure_Q_in_C) {G : MvPolynomial κ B}
    (h : map (algebraMap B ℂ) G ∈ coefficient_vanishing_ideal algebraic_closure_Q_in_C η) : aeval η (map (φ : B →+* algebraic_closure_Q_in_C) G) = 0 := by
  obtain ⟨l, hl⟩ := LinearMap.exists_extend (p := Subalgebra.toSubmodule B) φ.toLinearMap
  obtain ⟨Λ, e⟩ : ∃ Λ : MvPolynomial κ ℂ →+ ℂ, ∀ (c : ℂ) (G : MvPolynomial κ algebraic_closure_Q_in_C),
      Λ (c • map (algebraMap algebraic_closure_Q_in_C ℂ) G) = l c • aeval η G :=
    ⟨(TensorProduct.lift (l.smulRight (aeval η : MvPolynomial κ algebraic_closure_Q_in_C →ₐ[algebraic_closure_Q_in_C] ℂ).toLinearMap)).toAddMonoidHom.comp
      (algebraTensorAlgEquiv algebraic_closure_Q_in_C ℂ).symm.toAddEquiv.toAddMonoidHom, fun c G => by
        rw [← algebraTensorAlgEquiv_tmul]
        exact (congrArg (TensorProduct.lift (l.smulRight (aeval η : MvPolynomial κ algebraic_closure_Q_in_C →ₐ[algebraic_closure_Q_in_C] ℂ).toLinearMap))
          ((algebraTensorAlgEquiv algebraic_closure_Q_in_C ℂ).symm_apply_apply _)).trans (TensorProduct.lift.tmul _ _)⟩
  have m : ∀ u (z : ℂ), monomial u z = z • map (algebraMap algebraic_closure_Q_in_C ℂ) (monomial u 1 : MvPolynomial κ algebraic_closure_Q_in_C) := fun u z => by
    rw [map_monomial, map_one, smul_monomial, smul_eq_mul, mul_one]
  have k : ∀ H ∈ coefficient_vanishing_ideal algebraic_closure_Q_in_C η, ∀ a, Λ (a * H) = 0 := fun H b => by
    induction b using Submodule.span_induction with
    | mem H b =>
      obtain ⟨H, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap algebraic_closure_Q_in_C ℂ) (x := H)).2 fun x c =>
        (mem_coeffs_iff.1 c).elim fun m w => ⟨⟨_, b.1 m⟩, w.2.symm⟩
      intro a
      induction a using MvPolynomial.induction_on' with
      | monomial u z => rw [m, smul_mul_assoc, ← map_mul, e, map_mul,
          show aeval η H = 0 from (eval_map _ _ _).symm.trans b.2, mul_zero, smul_zero]
      | add _ _ u v => rw [add_mul, map_add, u, v, add_zero]
    | zero => exact fun a => by rw [mul_zero, map_zero]
    | add _ _ _ _ u v => exact fun a => by rw [mul_add, map_add, u, v, add_zero]
    | smul c _ _ u => exact fun a => by rw [smul_eq_mul, ← mul_assoc, u]
  refine Eq.trans ?_ (k _ h 1)
  rw [one_mul]
  clear h
  induction G using MvPolynomial.induction_on' with
  | monomial u z =>
    rw [map_monomial, map_monomial, m, e, ← map_smul, smul_monomial, smul_eq_mul, mul_one]
    exact congrArg (fun x => aeval η (monomial u x)) (LinearMap.congr_fun hl z).symm
  | add _ _ u v => simp only [map_add, u, v]
theorem minimal_prime_avoidance_element {R : Type} [CommRing R] [IsNoetherianRing R] {I J : Ideal R} (h : J ∈ I.minimalPrimes) :
    ∃ g ∉ J, ∀ Q : Ideal R, Q.IsPrime → I ≤ Q → g ∉ Q → J ≤ Q := by
  classical
  have f := Ideal.finite_minimalPrimes_of_isNoetherianRing R I
  obtain ⟨g, g1, g2⟩ := SetLike.not_le_iff_exists.1 (mt (h.1.1.inf_le' (s := f.toFinset.erase J) (f := id)).1
    fun ⟨Q, u, v⟩ => (Finset.mem_erase.1 u).1 (le_antisymm v (h.2 (f.mem_toFinset.1 (Finset.mem_erase.1 u).2).1 v)))
  refine ⟨g, g2, fun Q _ u v => ?_⟩
  obtain ⟨J', c, d⟩ := Ideal.exists_minimalPrimes_le u
  obtain rfl | e := eq_or_ne J' J
  · exact d
  exact (v (d (Finset.inf_le (f := id) (Finset.mem_erase.2 ⟨e, f.mem_toFinset.2 c⟩) g1))).elim
theorem equal_kernel_ring_homs_extend_by_automorphism {R : Type} [CommRing R] [Countable R] (f g : R →+* ℂ) (h : RingHom.ker f = RingHom.ker g) :
    ∃ s : ℂ ≃+* ℂ, ∀ a, s (f a) = g a := by
  have := RingHom.ker_isPrime f
  have l : ∀ g : R →+* ℂ, RingHom.ker f = RingHom.ker g → ∃ i : FractionRing (R ⧸ RingHom.ker f) →+* ℂ,
      ∀ a, i (algebraMap _ _ (Ideal.Quotient.mk (RingHom.ker f) a)) = g a := fun g h =>
    ⟨IsFractionRing.lift (RingHom.lift_injective_of_ker_le_ideal _ (fun _ a => h.le a) h.ge),
      fun a => IsFractionRing.lift_algebraMap _ _⟩
  obtain ⟨i, hi⟩ := l f rfl
  obtain ⟨j, hj⟩ := l g h
  have : Countable (R ⧸ RingHom.ker f) := Ideal.Quotient.mk_surjective.countable
  have : Countable (FractionRing (R ⧸ RingHom.ker f)) := Function.Surjective.countable
    (f := fun p : (R ⧸ RingHom.ker f) × (R ⧸ RingHom.ker f) => algebraMap _ _ p.1 / algebraMap _ _ p.2) fun z =>
      let ⟨x, y, _, e⟩ := IsFractionRing.div_surjective (A := R ⧸ RingHom.ker f) z
      ⟨(x, y), e⟩
  obtain ⟨s, e⟩ := (matrix_quadratic_form_bounds.F.countable_subfield_automorphism_extension_main i.fieldRange i.rangeRestrictFieldEquiv.surjective.countable).1
    (j.comp i.rangeRestrictFieldEquiv.symm.toRingHom)
  exact ⟨s, fun a => by
    rw [← hi, ← hj]
    exact (e (i.rangeRestrictFieldEquiv _)).trans (congrArg j (i.rangeRestrictFieldEquiv.symm_apply_apply _))⟩
section
variable [Fintype κ]
theorem ideal_is_prime_valuation_integrality_and_nullstellensatz (η : κ → ℂ) : (coefficient_vanishing_ideal algebraic_closure_Q_in_C η).IsPrime := (matrix_quadratic_form_bounds.F.polynomial_q_identity κ algebraic_closure_Q_in_C η).1 algebraic_closure_is_alg_closed_valuation_integrality_and_nullstellensatz
theorem integral_dependence_via_adjoin (hP : P.IsPrime) (h0 : h ∉ P) (z : ∀ y ∈ zeroLocus ℂ P, eval y h ≠ 0 → eval y a = 0) : a ∈ P := by
  refine (hP.mem_or_mem (?_ : a * h ∈ P)).resolve_right h0
  rw [← IsPrime.vanishingIdeal_zeroLocus (K := ℂ) P]
  exact fun y hy => (map_mul _ _ _).trans (mul_eq_zero.2 (or_iff_not_imp_right.2 (z y hy)))
theorem exponential_of_single_element (hP : P.IsPrime) (h0 : h ∉ P) : ∃ y ∈ zeroLocus ℂ P, eval y h ≠ 0 := by
  by_contra! w
  exact h0 (integral_dependence_via_adjoin hP h0 fun y u _ => w y u)
theorem one_mem_V {I J : Ideal (MvPolynomial κ ℂ)} (e : ∀ z ∈ zeroLocus ℂ I, z ∉ zeroLocus ℂ J) : ∃ x ∈ J, 1 - x ∈ I := by
  obtain ⟨n, hn⟩ : (1 : MvPolynomial κ ℂ) ∈ (I ⊔ J).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    exact fun z w => (e z (zeroLocus_anti_mono le_sup_left w) (zeroLocus_anti_mono le_sup_right w)).elim
  rw [one_pow] at hn
  obtain ⟨r, r1, x, x1, w⟩ := Submodule.mem_sup.1 hn
  exact ⟨x, x1, eq_sub_of_add_eq w ▸ r1⟩
theorem rat_matrix_integer_lift (hP : P.IsPrime) (h0 : h ∉ P) : zeroLocus ℂ P ⊆ closure {y ∈ zeroLocus ℂ P | eval y h ≠ 0} :=
  let ⟨d, 𝒢, g⟩ := bounded_height_framework.gaussian_theta_transformations.main_theorem_gaussian_theta_transformations_13 κ P hP h h0
  (bounded_height_framework.gaussian_theta_transformations.zero_locus_density_property_instance κ P h d 𝒢 hP g).trans
    (closure_mono fun y u => ⟨u.1, (g.2.2.2.2.2.2.1 y u.1 u.2).1⟩)
theorem local_vanishing_implies_ideal_membership (hP : P.IsPrime) (hy : y ∈ zeroLocus ℂ P) (z : ∀ᶠ x in 𝓝 y, x ∈ zeroLocus ℂ P → eval x a = 0) : a ∈ P :=
  by_contra fun n =>
    let ⟨_, u, v⟩ := ((mem_closure_iff_frequently.1 (rat_matrix_integer_lift hP n hy)).and_eventually z).exists
    u.2 (v u.1)
end
theorem den : nullstellensatz_closure := fun κ _ => ⟨fun _ _ => rat_matrix_integer_lift, fun E c h z hz => by
  have pr : ∀ y : κ → ℂ, (RingHom.ker (eval y)).IsPrime := fun y => RingHom.ker_isPrime _
  obtain ⟨P, p1, p2⟩ := Ideal.exists_minimalPrimes_le (I := vanishingIdeal ℂ E) (J := RingHom.ker (eval z))
    fun p u => hz p u
  obtain ⟨g, g1, g2⟩ := minimal_prime_avoidance_element p1
  obtain ⟨e, e1, e2⟩ : ∃ e ∈ E, eval e g ≠ 0 := by
    by_contra! w
    exact g1 (p1.1.2 w)
  obtain ⟨f, f1, f2⟩ := h e e1
  exact closure_minimal (fun y u => f2 y (zeroLocus_anti_mono p1.1.2 u.1) u.2) c
    (rat_matrix_integer_lift p1.1.1 (fun w => f1 (g2 _ (pr e) (fun _ u => u e e1) e2 w)) fun _ u => p2 u)⟩
theorem galois_invariant_ideal_membership_valuation_integrality_and_nullstellensatz : galois_invariant_ideal_membership_zariski_closure_and_analytic_foundations := fun κ _ η P h => by
  obtain ⟨x, x1, c0_prime_bound⟩ := matrix_quadratic_form_bounds.F.implies_from matrix_quadratic_form_bounds.F.countable_subfield_automorphism_extension_main κ _ ((algebraic_closure_Q_in_C : Set ℂ) ∪ Set.range fun m => P.coeff m) (ideal_is_prime_valuation_integrality_and_nullstellensatz η)
    (algebraic_closure_countable_valuation_integrality_and_nullstellensatz.union (Set.countable_range _))
  have : Countable algebraic_closure_Q_in_C := algebraic_closure_countable_valuation_integrality_and_nullstellensatz.to_subtype
  have : Countable (MvPolynomial κ algebraic_closure_Q_in_C) := inferInstanceAs (Countable (AddMonoidAlgebra algebraic_closure_Q_in_C (κ →₀ ℕ)))
  obtain ⟨s, e⟩ := equal_kernel_ring_homs_extend_by_automorphism (eval₂Hom (algebraMap algebraic_closure_Q_in_C ℂ) η) (eval₂Hom (algebraMap algebraic_closure_Q_in_C ℂ) x) (Ideal.ext fun G =>
    ⟨fun u => (eval_map _ _ _).symm.trans (x1 _ (alg_hom_maps_into_submodule u)), fun u => (eval_map _ _ _).symm.trans (rel_le_E4
      (c0_prime_bound _ (fun m => .inl (by rw [coeff_map]; exact (G.coeff m).2)) ((eval_map _ _ _).trans u)))⟩)
  refine c0_prime_bound P (fun m => .inr ⟨m, rfl⟩) ?_
  rw [← show (fun j => s (η j)) = x from funext fun j => by simpa only [eval₂Hom_X'] using e (X j)]
  exact h s fun u v => (congrArg s (eval₂Hom_C _ η (⟨u, v⟩ : algebraic_closure_Q_in_C))).symm.trans ((e _).trans (eval₂Hom_C _ _ _))

end almost_complex_lattice_automorphic.Z.A
