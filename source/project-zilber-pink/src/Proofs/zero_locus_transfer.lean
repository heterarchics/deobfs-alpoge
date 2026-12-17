import Proofs.algebraic_closure_nullstellensatz

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.Z.A
open MvPolynomial hiding funext
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul map_sub
open Topology
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C coefficient_vanishing_ideal)
variable {κ σ : Type} {η y : κ → ℂ} {P : Ideal (MvPolynomial κ ℂ)} {a h : MvPolynomial κ ℂ}

theorem zero_locus_subset_closure_of_nonvanishing_set {R : Type} [Fintype σ] [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    (f : MvPolynomial σ ℂ →ₐ[ℂ] R) {h : R} (h0 : h ≠ 0) :
    zeroLocus ℂ (RingHom.ker f) ⊆ closure {z | ∃ ψ : R →ₐ[ℂ] ℂ, ψ h ≠ 0 ∧ ∀ i, ψ (f (X i)) = z i} := by
  have := Algebra.FiniteType.of_restrictScalars_finiteType ℂ f.range R
  obtain ⟨D, d, e⟩ := matrix_quadratic_form_bounds.F.field_instance_declaration f.range R Subtype.val_injective h h0
  obtain ⟨D, rfl⟩ := f.rangeRestrict_surjective D
  refine (rat_matrix_integer_lift (h := D) (RingHom.ker_isPrime f) fun w => d (Subtype.ext w)).trans (closure_mono fun z u => ?_)
  obtain ⟨φ, k⟩ : ∃ φ : f.range →ₐ[ℂ] ℂ, ∀ G, φ (f.rangeRestrict G) = aeval z G :=
    ⟨_, AlgHom.liftOfSurjective_apply _ f.rangeRestrict_surjective (aeval z) fun G w => u.1 G (congrArg Subtype.val w)⟩
  obtain ⟨ψ, c, c'⟩ := e ℂ φ.toRingHom ((k D).trans_ne u.2)
  exact ⟨⟨ψ, fun r => (c' (algebraMap ℂ _ r)).trans (φ.commutes r)⟩, c, fun i =>
    (c' (f.rangeRestrict (X i))).trans ((k _).trans (aeval_X _ _))⟩
theorem prime_ideal_localization_existence [Fintype κ] (hP : P.IsPrime) (ha : a ∉ P) : ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra ℂ R)
    (_ : Algebra.FiniteType ℂ R) (ι : MvPolynomial κ ℂ →ₐ[ℂ] R) (t : R), ι a * t = 1 ∧ (∀ G, ι G = 0 ↔ G ∈ P) ∧
      ∀ y ∈ zeroLocus ℂ P, eval y a ≠ 0 → ∃ ψ : R →ₐ[ℂ] ℂ, ∀ G, ψ (ι G) = eval y G := by
  have n := powers_le_nonZeroDivisors_of_noZeroDivisors 
    (show Ideal.Quotient.mk P a ≠ 0 from mt Ideal.Quotient.eq_zero_iff_mem.1 ha)
  have := IsLocalization.Away.finitePresentation (Ideal.Quotient.mk P a) (S := Localization.Away (Ideal.Quotient.mk P a))
  exact ⟨Localization.Away (Ideal.Quotient.mk P a), inferInstance, IsLocalization.isDomain_localization n, inferInstance,
    .trans (S := MvPolynomial κ ℂ ⧸ P) inferInstance inferInstance,
    (IsScalarTower.toAlgHom ℂ (MvPolynomial κ ℂ ⧸ P) _).comp (Ideal.Quotient.mkₐ ℂ P), _,
    IsLocalization.Away.mul_invSelf (Ideal.Quotient.mk P a),
    fun G => (map_eq_zero_iff _ (IsLocalization.injective _ n)).trans Ideal.Quotient.eq_zero_iff_mem, fun y hy w =>
      ⟨IsLocalization.Away.liftAlgHom (Ideal.Quotient.mk P a) (f := Ideal.Quotient.liftₐ P (aeval y) hy) w.isUnit,
        fun G => IsLocalization.Away.lift_eq (Ideal.Quotient.mk P a)
          (g := (Ideal.Quotient.liftₐ P (aeval y) hy).toRingHom) w.isUnit (Ideal.Quotient.mk P G)⟩⟩
theorem bounded_ratio_implies_nonzero_none_component {S : Set κ} [Fintype S] {R : Type} [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    {ι : MvPolynomial κ ℂ →ₐ[ℂ] R} {t : R} {b : MvPolynomial κ ℂ} (ht : ι a * t = ι b) (h1 : ∀ G, ι G = 0 ↔ G ∈ P) (hb : b ∉ P)
    (h : ∀ B : ℝ, ∃ M : ℝ, ∀ y ∈ zeroLocus ℂ P, eval y b ≠ 0 → (∀ j ∈ S, ‖y j‖ ≤ B) → ‖eval y a / eval y b‖ ≤ M)
    {z : Option S → ℂ} (integer_matrix_one : z ∈ zeroLocus ℂ (RingHom.ker (aeval (R := ℂ) fun o : Option S => o.elim t fun j => ι (X j)))) :
    z none ≠ 0 := fun total_scale => by
  obtain ⟨M, hM⟩ := h (‖z‖ + 1)
  have e1 : ∀ᶠ w in 𝓝 z, ‖w‖ < ‖z‖ + 1 := (continuous_norm.tendsto z).eventually_lt_const (lt_add_one _)
  have e2 : ∀ᶠ w in 𝓝 z, M * ‖w none‖ < 1 := ((continuous_const.mul (continuous_apply none).norm).tendsto z).eventually_lt_const
    (show M * ‖z none‖ < 1 by rw [total_scale, norm_zero, mul_zero]; exact one_pos)
  obtain ⟨w, ⟨ψ, c, c'⟩, w_of_EE_identity, w_of_WEx_identity⟩ := ((mem_closure_iff_frequently.1 (zero_locus_subset_closure_of_nonvanishing_set _ (mt (h1 b).1 hb) integer_matrix_one)).and_eventually
    (e1.and e2)).exists
  simp only [aeval_X] at c'
  obtain ⟨y, k⟩ : ∃ y, ∀ G, ψ (ι G) = aeval y G := ⟨_, AlgHom.congr_fun (aeval_unique (ψ.comp ι))⟩
  have := hM y (fun G g => (k G).symm.trans (by rw [(h1 G).2 g, map_zero])) ((k b).symm.trans_ne c) fun j m =>
    ((congrArg norm (((k _).trans (aeval_X y j)).symm.trans (c' (some ⟨j, m⟩)))).trans_le (norm_le_pi_norm w _)).trans w_of_EE_identity.le
  rw [← aeval_eq_eval, ← k, ← k, norm_div, div_le_iff₀ (norm_pos_iff.2 c), ← ht, map_mul, norm_mul,
    show ψ t = w none from c' none] at this
  rw [← ht, map_mul] at c
  exact (this.trans_eq (mul_left_comm _ _ _)).not_gt (mul_lt_of_lt_one_right (norm_pos_iff.2 (left_ne_zero_of_mul c)) w_of_WEx_identity)
theorem reversed_projection {A : Type} [CommRing A] [Nontrivial A] (p : Polynomial A) : ∃ Q : Polynomial A, Q.Monic ∧
    ∀ (φ : A →+* ℂ) (u : ℂ), (u ≠ 0 → 1 - u⁻¹ * (p.map φ).eval u⁻¹ = 0) → Q.eval₂ φ u = 0 := by
  have c : (1 - Polynomial.X * p).coeff 0 = 1 := by simp
  have m : (Polynomial.X * (1 - Polynomial.X * p).reverse).Monic := Polynomial.Monic.mul Polynomial.monic_X (by
    rw [Polynomial.Monic, Polynomial.reverse_leadingCoeff, Polynomial.trailingCoeff_eq_coeff_zero (c.trans_ne one_ne_zero), c])
  refine ⟨_, m, fun φ u w => ?_⟩
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_X, mul_eq_zero, or_iff_not_imp_left]
  intro n
  let _ := invertibleOfNonzero (inv_ne_zero n)
  have := (Polynomial.eval₂_reverse_eq_zero_iff φ u⁻¹ (1 - Polynomial.X * p)).2 (by
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_mul, Polynomial.eval₂_X, ← Polynomial.eval_map, w n])
  rwa [invOf_eq_inv, inv_inv] at this
theorem transfer_integral_dependence_bounded_ratio : integral_dependence_bounded_ratio := fun κ _ P a b S hP hb h => by
  by_cases ha : a ∈ P
  · exact ⟨.X, Polynomial.monic_X, fun y hy _ => by rw [Polynomial.eval₂_X, show eval y a = 0 from hy a ha, zero_div]⟩
  obtain ⟨R, _, _, _, _, ι, t, ht, h1, h2⟩ := prime_ideal_localization_existence hP ha
  replace ht : ι a * (t * ι b) = ι b := by rw [← mul_assoc, ht, one_mul]
  generalize t * ι b = t at ht
  have := Fintype.ofFinite S
  obtain ⟨x, x1, r1⟩ := one_mem_V (J := Ideal.span {X none}) fun z u v =>
    bounded_ratio_implies_nonzero_none_component ht h1 hb h u ((aeval_X z none).symm.trans (v _ (Ideal.subset_span rfl)))
  obtain ⟨G, rfl⟩ := Ideal.mem_span_singleton.1 x1
  refine (reversed_projection (optionEquivLeft ℂ S G)).imp fun Q q => ⟨q.1, fun y hy w => q.2 _ _ fun u => ?_⟩
  replace u := (div_ne_zero_iff.1 u).1
  obtain ⟨ψ, k⟩ := h2 y hy u
  have := congrArg ψ (RingHom.mem_ker.1 r1)
  rw [comp_aeval_apply, map_zero, aeval_eq_eval, show (fun o : Option S => ψ (o.elim t fun j => ι (X j))) =
    fun o => o.elim (eval y a / eval y b)⁻¹ fun j : S => y j from funext ?_, map_sub, map_one, map_mul, eval_X,
    optionEquivLeft_elim_eval] at this
  · exact this
  rintro (_ | j)
  · exact ((inv_div _ _).trans (div_eq_of_eq_mul u (by rw [← k, ← k, ← ht, map_mul, mul_comm]; rfl))).symm
  · exact (k _).trans (eval_X _)

end almost_complex_lattice_automorphic.Z.A
