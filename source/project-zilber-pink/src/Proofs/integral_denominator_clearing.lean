import Proofs.algebraic_independence_transfer_3
import Proofs.integral_eval_ring_hom
import Proofs.coordinate_height_dichotomy
import Proofs.complex_automorphism_extension

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.H.countability_and_automorphisms
open MvPolynomial matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.polynomial_height_bounds_2 matrix_quadratic_form_bounds.number_theoretic_transfer.rho_structure
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds hiding rho_structure mvPolynomial_eval_ring_hom mvPolynomial_eval_ring_hom_eq_aeval mvPolynomial_eval_mem_subring
variable {σ τ L : Type} [Field L] [CharZero L] {T : σ → L}

theorem exists_integer_polynomial_relation (f : MvPolynomial τ ℤ) : ∃ Y, analytic_path_structure f Y := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨a.natAbs, (integer_matrix_properties.C a).mono (Nat.zero_le _) (by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast Nat.lt_two_pow_self.le)⟩
  | add f g a b =>
    obtain ⟨x, a⟩ := a
    obtain ⟨y, b⟩ := b
    exact ⟨x + y + 1, ((mv_poly_height_bound_mono a (Nat.le_add_right x y)).add (mv_poly_height_bound_mono b (Nat.le_add_left y x))).mono (Nat.le_succ _)
      (by rw [pow_succ]; linarith)⟩
  | mul_X f i a => exact a.elim fun x a => ⟨_, mv_poly_height_bound_mul a (variable_satisfies i)⟩
theorem bound_monotonicity_diophantine_approximation_valuation_3 {p : Polynomial (MvPolynomial τ ℤ)} {Y Y' : ℕ} (h : monic_bounded_coeff_condition p Y) (l : Y ≤ Y') : monic_bounded_coeff_condition p Y' :=
  ⟨h.1, h.2.1.trans l, fun k => mv_poly_height_bound_mono (h.2.2 k) l⟩
theorem exists_b_matching_v {ι : Type} [Fintype ι] {a : ι → L} (h : ∀ i, a i ∈ over_element_in_subring T) : ∃ p Y, monic_bounded_coeff_condition p Y ∧ ∀ i, p.eval₂ (eval_ring_hom_transcendence_valuation_bounds_3 T) (a i) = 0 := by
  choose q q_bracket_bound pm_identity using fun i => mem_adjoin_iff_isIntegral_transcendence_valuation_bounds.1 (h i)
  choose Y hY using fun k => exists_integer_polynomial_relation ((∏ i, q i).coeff k)
  refine ⟨∏ i, q i, (∏ i, q i).natDegree + (∏ i, q i).support.sup Y, ⟨Polynomial.monic_prod_of_monic _ _ fun i _ => q_bracket_bound i,
    Nat.le_add_right _ _, fun k => ?_⟩, fun i => ?_⟩
  · by_cases e : k ∈ (∏ i, q i).support
    · exact mv_poly_height_bound_mono (hY k) ((Finset.le_sup e).trans (Nat.le_add_left _ _))
    · rw [Polynomial.notMem_support_iff.1 e]
      simpa using mv_poly_const_height_bound (τ := σ) (Nat.zero_le _)
  · rw [Polynomial.eval₂_finset_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (pm_identity i)
theorem linear_form_row1 (f : MvPolynomial σ ℚ) : ∃ M : ℕ, 0 < M ∧ ∃ g : MvPolynomial σ ℤ, map (Int.castRingHom ℚ) g = M * f := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨a.den, a.pos, C a.num, by rw [map_C, ← map_natCast (C : ℚ →+* _), ← map_mul, Rat.den_mul_eq_num]; rfl⟩
  | add f g a b =>
    obtain ⟨x, x0, u, a⟩ := a
    obtain ⟨y, y0_in_domain_X, w, b⟩ := b
    exact ⟨x * y, mul_pos x0 y0_in_domain_X, y * u + x * w, by simp only [map_add, map_mul, map_natCast, a, b]; push_cast; ring⟩
  | mul_X f i a => exact a.imp fun M a => a.imp_right fun ⟨g, a⟩ => ⟨g * X i, by rw [map_mul, a, map_X, mul_assoc]⟩
theorem aeval_commutes_with_int_embedding (g : MvPolynomial σ ℤ) : mvPolynomial_eval_ring_hom T (map (Int.castRingHom ℚ) g) = aeval T g :=
  RingHom.congr_fun (ringHom_ext' (f := (mvPolynomial_eval_ring_hom T).comp (map (Int.castRingHom ℚ))) (g := eval_ring_hom_transcendence_valuation_bounds_3 T) (RingHom.ext_int _ _)
    fun i => by simp [eval_ring_hom_transcendence_valuation_bounds_3]) g
theorem uniform_denominator_clearing_integral_closure_denominator_clearing {ι : Type} (s : Finset ι) (A : Subring L) {a : ι → L} (h : ∀ i, ∃ M : ℕ, 0 < M ∧ M * a i ∈ A) :
    ∃ M : ℕ, 0 < M ∧ ∀ i ∈ s, M * a i ∈ A := by
  choose M M0 h using h
  refine ⟨∏ i ∈ s, M i, Finset.prod_pos fun i _ => M0 i, fun i hi => ?_⟩
  obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem M hi
  rw [e, Nat.cast_mul, mul_right_comm]
  exact mul_mem (h i) (natCast_mem _ c)
theorem scaled_aeval_in_range (f : MvPolynomial σ ℚ) : ∃ M : ℕ, 0 < M ∧ M * mvPolynomial_eval_ring_hom T f ∈ (eval_ring_hom_transcendence_valuation_bounds_3 T).range :=
  (linear_form_row1 f).imp fun M h => h.imp_right fun ⟨g, e⟩ => ⟨g, ((aeval_commutes_with_int_embedding g).symm.trans (by rw [e, map_mul, map_natCast]))⟩
theorem integral_element_has_integer_multiple {a : L} (h : a ∈ integral_closure_with_rationals T) : ∃ M : ℕ, 0 < M ∧ M * a ∈ over_element_in_subring T := by
  obtain ⟨p, hp, e⟩ := integral_iff_is_integral_elem.1 h
  obtain ⟨M, M0, hM⟩ := uniform_denominator_clearing_integral_closure_denominator_clearing (Finset.range p.natDegree) _ fun k => scaled_aeval_in_range (T := T) (p.coeff k)
  refine ⟨M, M0, monic_poly_root_in_integral_closure (p := (p.map (mvPolynomial_eval_ring_hom T)).scaleRoots M) ((Polynomial.monic_scaleRoots_iff _).2 (hp.map _)) (fun k => ?_)
    (by rw [Polynomial.scaleRoots_eval_mul, Polynomial.eval_map, e, mul_zero])⟩
  rw [Polynomial.coeff_scaleRoots, hp.natDegree_map, Polynomial.coeff_map]
  rcases lt_trichotomy k p.natDegree with l | rfl | l
  · obtain ⟨g, hg⟩ := hM k (Finset.mem_range.2 l)
    rw [← Nat.sub_add_cancel (Nat.sub_pos_of_lt l), pow_succ, mul_comm, mul_assoc, ← hg]
    exact mul_mem (pow_mem (natCast_mem _ M) _) (aeval_in_subfield _ (T_i_in T) g)
  · simpa [hp] using one_mem _
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt l, map_zero, zero_mul]; exact zero_mem _
theorem pair_shift [Fintype σ] [IsAlgClosed L] (hT : IsTranscendenceBasis ℚ T) {F : Type} [Field F] [CharZero F] [IsAlgClosed F] {t : σ → F}
    (ht : AlgebraicIndependent ℚ t) : ∃ j : L →+* F, ∀ i, j (T i) = t i := by
  obtain ⟨φ, h⟩ := (algebraic_extension_properties.h_nonzero σ L T hT F).1 t
  obtain ⟨j, e⟩ := rep_ratfunc_extension hT φ (by rwa [_root_.funext h])
  exact ⟨j, fun i => (e _ (mem_adjoin_of_mem_transcendence_valuation_bounds T i)).trans (h i)⟩
theorem conjugate_root_automorphism_integral_closure_denominator_clearing {a b : ℂ} (ha : IsIntegral ℤ a) (h : Polynomial.aeval b (minpoly ℤ a) = 0) : ∃ s : ℂ ≃+* ℂ, s b = a := by
  have i : IsIntegral ℚ a := ha.tower_top
  have := IntermediateField.adjoin.finiteDimensional i
  have r : Polynomial.aeval b (minpoly ℚ (IntermediateField.adjoin.powerBasis i).gen) = 0 := by
    rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen,
      minpoly.isIntegrallyClosed_eq_field_fractions' ℚ ha, Polynomial.aeval_map_algebraMap, h]
  obtain ⟨s, hs⟩ := (matrix_quadratic_form_bounds.F.countable_subfield_automorphism_extension_main (IntermediateField.adjoin ℚ {a}).toSubfield
    (Module.finBasis ℚ (IntermediateField.adjoin ℚ {a})).equivFun.injective.countable).1
      ((IntermediateField.adjoin.powerBasis i).lift b r).toRingHom
  exact ⟨s.symm, s.symm_apply_eq.2 ((hs (IntermediateField.adjoin.powerBasis i).gen).trans (PowerBasis.lift_gen _ b r)).symm⟩

structure isomorphism_data_affine_map_intertwining (κ : Type) where
  n : ℕ
  K : Type
  [proper_subgroup_existence : Field K]
  [cast_vec_int_to_rat : CharZero K]
  [ac : IsAlgClosed K]
  j : K →+* ℂ
  x : Fin n → K
  ξ : κ → K
  M : ℕ
  bas : IsTranscendenceBasis ℚ x
  pos : 0 < M
  int : ∀ i, M * ξ i ∈ over_element_in_subring x
  to_mvpolynomial : ∀ i, M * x i ∈ (eval_ring_hom_transcendence_valuation_bounds_3 ξ).range
attribute [instance] isomorphism_data_affine_map_intertwining.proper_subgroup_existence isomorphism_data_affine_map_intertwining.cast_vec_int_to_rat isomorphism_data_affine_map_intertwining.ac

theorem factorial_invertibility_implies_unit_weights {κ : Type} [Fintype κ] (P : Ideal (MvPolynomial κ ℚ)) [P.IsPrime] : ∃ G : isomorphism_data_affine_map_intertwining κ, RingHom.ker (mvPolynomial_eval_ring_hom G.ξ) = P := by
  obtain ⟨n, g, g1, g2⟩ := exists_integral_inj_algHom_of_fg ℚ (MvPolynomial κ ℚ ⧸ P)
  obtain ⟨K, _, _, _, x, hx⟩ : ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (x : Fin n → K),
      IsTranscendenceBasis ℚ x := by
    obtain ⟨K, _, a, _, x, hx⟩ := algebraic_independent_derivation_extension ℚ n
    have := algebraRat.charZero K
    exact ⟨K, _, this, ‹_›, x, by convert hx using 1; exact Subsingleton.elim _ _⟩
  obtain ⟨ψ, hψ⟩ := algebraic_extension_properties.alg_closed_extension_algebraic_extension_properties _ _ K g.toRingHom (mvPolynomial_eval_ring_hom x) g2 g1 hx.1
  have inj := injective_of_integral_composite g2 ψ (hψ ▸ hx.1)
  obtain ⟨t, ht⟩ := (matrix_quadratic_form_bounds.F.countable_subfield_automorphism_extension_main ⊥ (Cardinal.mk_le_aleph0_iff.1 (Subfield.closure_empty (K := ℂ) ▸
    (Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl)))).2 n
  obtain ⟨j, -⟩ := pair_shift hx (ht.restrictScalars (R := ℚ) (algebraMap ℚ _).injective)
  have e : mvPolynomial_eval_ring_hom (fun i => ψ (Ideal.Quotient.mk P (X i))) = ψ.comp (Ideal.Quotient.mk P) := adic_complete_ring_hom_unique fun i => eval_ring_hom_X_analytic_subring_integrality i
  obtain ⟨M, M0, hM⟩ := uniform_denominator_clearing_integral_closure_denominator_clearing Finset.univ _ fun i => integral_element_has_integer_multiple (T := x) (a := ψ (Ideal.Quotient.mk P (X i)))
    (integral_iff_is_integral_elem.2 (hψ ▸ integral_maps_forward ψ (g2 _)))
  obtain ⟨M', good_point_struct, hM'⟩ := uniform_denominator_clearing_integral_closure_denominator_clearing (a := x) Finset.univ (eval_ring_hom_transcendence_valuation_bounds_3 fun i => ψ (Ideal.Quotient.mk P (X i))).range fun i => by
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (g (X i))
    have : mvPolynomial_eval_ring_hom (fun i => ψ (Ideal.Quotient.mk P (X i))) f = x i := by
      rw [e, RingHom.comp_apply, hf, ← eval_ring_hom_X_analytic_subring_integrality (T := x) i, ← hψ]; rfl
    exact this ▸ scaled_aeval_in_range f
  refine ⟨⟨n, K, j, x, fun i => ψ (Ideal.Quotient.mk P (X i)), M * M', hx, mul_pos M0 good_point_struct, fun i => ?_, fun i => ?_⟩, ?_⟩
  · rw [Nat.cast_mul, mul_right_comm]; exact mul_mem (hM i (Finset.mem_univ i)) (natCast_mem _ _)
  · rw [Nat.cast_mul, mul_assoc]; exact mul_mem (natCast_mem _ _) (hM' i (Finset.mem_univ i))
  · show RingHom.ker (mvPolynomial_eval_ring_hom fun i => ψ (Ideal.Quotient.mk P (X i))) = P
    rw [e, RingHom.ker_comp_of_injective _ inj, Ideal.mk_ker]

theorem isomorphism_data_affine_map_intertwining.val_in_ring_of_int {κ : Type} (G : isomorphism_data_affine_map_intertwining κ) (i : κ) : G.ξ i ∈ integral_closure_with_rationals G.x := torsion_free_integral_domain G.pos (subset_transcendence_valuation_bounds (G.int i))
theorem isomorphism_data_affine_map_intertwining.scaled_y0 {κ : Type} (G : isomorphism_data_affine_map_intertwining κ) {s : κ → ℂ} (h : RingHom.ker (mvPolynomial_eval_ring_hom G.ξ) ≤ RingHom.ker (mvPolynomial_eval_ring_hom s)) :
    ∃ p : integral_closure_with_rationals G.x →+* ℂ, ∀ i, val p (G.ξ i) = s i := by
  obtain ⟨p, hp⟩ := algebraic_extension_properties.ext _ (integral_closure_with_rationals G.x) ℂ ((mvPolynomial_eval_ring_hom G.ξ).codRestrict _ (mvPolynomial_eval_mem_subring _ G.val_in_ring_of_int (mem_adjoin_of_ratCast _))) (mvPolynomial_eval_ring_hom s) (fun a =>
    integral_descends_injective (i := (integral_closure_with_rationals G.x).subtype) Subtype.val_injective ((den_one_iff_int_mul (mvPolynomial_eval_ring_hom G.ξ)).2 fun O hO => by
      have q : ∀ q : ℚ, (q : G.K) ∈ O := fun q => eval_ring_hom_C_analytic_subring_integrality (T := G.ξ) q ▸ hO _
      refine mem_iff_valuation_subring_transcendence_valuation_bounds_3.1 a.2 O (fun i => ?_) q
      obtain ⟨f, hf⟩ := G.to_mvpolynomial i
      have := mul_mem (q (G.M : ℚ)⁻¹) (hf ▸ aeval_in_subfield O (fun i => eval_ring_hom_X_analytic_subring_integrality (T := G.ξ) i ▸ hO _) f : (G.M : G.K) * G.x i ∈ O)
      rwa [Rat.cast_inv, Rat.cast_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 G.pos.ne')] at this))
    fun f hf => h (congrArg Subtype.val hf)
  exact ⟨p, fun i => by
    rw [for_all_F_S p (G.val_in_ring_of_int i), ← eval_ring_hom_X_analytic_subring_integrality (T := s) i, ← hp]; exact congrArg p (Subtype.ext (eval_ring_hom_X_analytic_subring_integrality i).symm)⟩

theorem list_prod_in_group (partial_in_weierstrass : h_prime_avoidance_finite_basis) {κ : Type} [Fintype κ] {ζ : ℂ} (hζ : IsIntegral ℤ ζ) (o : κ) (𝒮 : Set (κ → ℂ)) (h_reversed_hasse : ∀ s ∈ 𝒮, s o = ζ)
    (h : isomorphism_data_affine_map_intertwining κ → MvPolynomial κ ℤ) (h0 : ∀ G, aeval G.ξ (h G) ≠ 0) : ∃ ℒ : Set (isomorphism_data_affine_map_intertwining κ), ℒ.Finite ∧
    (∀ G ∈ ℒ, G.j (G.ξ o) = ζ ∧ ∀ f : MvPolynomial κ ℤ, (∀ s ∈ 𝒮, aeval s f = 0) → aeval G.ξ f = 0) ∧
    ∀ s ∈ 𝒮, ∃ G ∈ ℒ, aeval s (h G) ≠ 0 ∧ ∃ p : integral_closure_with_rationals G.x →+* ℂ, ∀ i, val p (G.ξ i) = s i := by
  have key : ∀ P : Ideal (MvPolynomial κ ℚ), ∃ (f : MvPolynomial κ ℤ) (G : isomorphism_data_affine_map_intertwining κ), P.IsPrime → map (Int.castRingHom ℚ) f ∉ P ∧
      ((∀ s ∈ 𝒮, aeval s f = 0) ∨ f = h G ∧ RingHom.ker (mvPolynomial_eval_ring_hom G.ξ) = P ∧ G.j (G.ξ o) = ζ ∧
        ∀ f : MvPolynomial κ ℤ, (∀ s ∈ 𝒮, aeval s f = 0) → aeval G.ξ f = 0) := fun P => by
    by_cases hP : P.IsPrime
    swap
    · exact ⟨0, (factorial_invertibility_implies_unit_weights ⊥).choose, fun a => (hP a).elim⟩
    obtain ⟨G, rfl⟩ := factorial_invertibility_implies_unit_weights P
    by_cases! a : ∀ f : MvPolynomial κ ℤ, (∀ s ∈ 𝒮, aeval s f = 0) → aeval G.ξ f = 0
    · obtain ⟨s, hs⟩ := conjugate_root_automorphism_integral_closure_denominator_clearing hζ (b := G.j (G.ξ o)) (by
        have := a (Polynomial.aeval (X o) (minpoly ℤ ζ)) fun s b => by
          rw [← Polynomial.aeval_algHom_apply, aeval_X, h_reversed_hasse s b, minpoly.aeval]
        rw [← Polynomial.aeval_algHom_apply, aeval_X] at this
        exact (Polynomial.aeval_algHom_apply G.j.toIntAlgHom _ _).trans ((congrArg _ this).trans (map_zero _)))
      let G' : isomorphism_data_affine_map_intertwining κ := {G with j := s.toRingHom.comp G.j}
      exact ⟨h G', G', fun _ => ⟨fun e => h0 G' ((aeval_commutes_with_int_embedding _).symm.trans e), .inr ⟨rfl, rfl, hs, a⟩⟩⟩
    · obtain ⟨f, a, b⟩ := a
      exact ⟨f, G, fun _ => ⟨fun e => b ((aeval_commutes_with_int_embedding _).symm.trans e), .inl a⟩⟩
  choose f G key using key
  obtain ⟨t, t1, t2⟩ := partial_in_weierstrass _ (fun P => map (Int.castRingHom ℚ) (f P)) fun P a => (key P a).1
  refine ⟨G '' {P ∈ t | ¬ ∀ s ∈ 𝒮, aeval s (f P) = 0}, (t.finite_toSet.sep _).image _, ?_, fun s a => ?_⟩
  · rintro _ ⟨P, ⟨a, b⟩, rfl⟩
    exact ((key P (t1 P a)).2.resolve_left b).2.2
  obtain ⟨P, b, c, d⟩ := t2 _ (RingHom.ker_isPrime (mvPolynomial_eval_ring_hom s))
  replace d : aeval s (f P) ≠ 0 := fun e => d ((aeval_commutes_with_int_embedding _).trans e)
  obtain ⟨e1, e2, -⟩ := (key P (t1 P b)).2.resolve_left fun e => d (e s a)
  exact ⟨_, ⟨P, ⟨b, fun e => d (e s a)⟩, rfl⟩, e1 ▸ d, (G P).scaled_y0 (e2.trans_le c)⟩

variable [Fintype σ] [IsAlgClosed L]
theorem adjoin_finite_rank_bound_integral_closure_denominator_clearing (hT : IsTranscendenceBasis ℚ T) {ι : Type} [Fintype ι] {x : ι → L} {R : Finset L}
    (h : ∀ (g : L ≃ₐ[kernel_sub T] L) i, g (x i) ∈ R) :
    Module.finrank (kernel_sub T) (IntermediateField.adjoin (kernel_sub T) (Set.range x)) ≤ R.card ^ Fintype.card ι := by
  classical
  have := hT.isAlgebraic_field
  have := adjoin_finite_algebraic_is_finite_dim (K := kernel_sub T) x
  rw [← AlgHom.card (kernel_sub T) _ L, ← Fintype.card_coe R, ← Fintype.card_fun]
  refine Fintype.card_le_of_injective (fun φ i => ⟨φ ⟨x i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩,
    (embedding_extends_to_automorphism _ φ).elim fun g e => e _ ▸ h g i⟩) fun φ ψ e => IntermediateField.adjoin_algHom_ext _ ?_
  rintro _ ⟨i, rfl⟩
  exact congrArg Subtype.val (congrFun e i)
theorem orbit_card_bound (hT : IsTranscendenceBasis ℚ T) {a : L} {R : Finset L} (h : ∀ g : L ≃ₐ[kernel_sub T] L, g a ∈ R) : degree_2 T a ≤ R.card := by
  have := hT.isAlgebraic_field
  have := adjoin_finite_rank_bound_integral_closure_denominator_clearing hT (x := fun _ : Unit => a) fun g _ => h g
  rwa [Set.range_const, IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral a), Fintype.card_unit, pow_one] at this
theorem jet_universe_contains_special_set [Fintype τ] {w : τ → L} {W : Finset L} (h : ∀ (g : L ≃ₐ[kernel_sub T] L) i, g (w i) ∈ W) {p} {Y : ℕ} (hp : monic_bounded_coeff_condition p Y) :
    ∃ R : Finset L, R.card ≤ W.card ^ Fintype.card τ * Y ∧ ∀ (g : L ≃ₐ[kernel_sub T] L) a, p.eval₂ (eval_ring_hom_transcendence_valuation_bounds_3 w) a = 0 → g a ∈ R := by
  classical
  refine ⟨(Fintype.piFinset fun _ : τ => W).biUnion fun w' => (p.map (eval_ring_hom_transcendence_valuation_bounds_3 w')).roots.toFinset,
    (Finset.card_biUnion_le_card_mul _ _ Y fun w' _ => (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
      (Polynomial.natDegree_map_le.trans hp.2.1))).trans_eq (by simp), fun g a e => Finset.mem_biUnion.2 ⟨fun i => g (w i),
      Fintype.mem_piFinset.2 (h g), Multiset.mem_toFinset.2 ((Polynomial.mem_roots (hp.1.map _).ne_zero).2 ?_)⟩⟩
  have : eval_ring_hom_transcendence_valuation_bounds_3 (fun i => g (w i)) = (g : L →+* L).comp (eval_ring_hom_transcendence_valuation_bounds_3 w) := ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [eval_ring_hom_transcendence_valuation_bounds_3]
  rw [Polynomial.IsRoot, Polynomial.eval_map, this]
  exact (Polynomial.hom_eval₂ p _ (g : L →+* L) a).symm.trans ((congrArg _ e).trans (map_zero _))
theorem scaled_root_transcendence_bound (hT : IsTranscendenceBasis ℚ T) [Fintype τ] {w : τ → L} {p} {Y ν : ℕ} (hp : monic_bounded_coeff_condition p Y) (weight_bound_mul : 0 < ν)
    (hν : ν ≤ 2 ^ Y) (hw : ∀ i, bounded_integral_element_conjecture_hypothesis_coercions T (ν * w i) Y) {a : L} (e : p.eval₂ (eval_ring_hom_transcendence_valuation_bounds_3 w) a = 0) : bounded_integral_element_conjecture_hypothesis_coercions T (ν ^ Y * a) (scaling_factor_existence Y) := by
  simpa using root_bound form_preservation_diophantine.poly_q_is holds_free_lattice_evaluation.coordinate_height_comparison_coordinate_height_dichotomy hT (N := 1) rfl hp.2.1 hp.1.coeff_natDegree one_ne_zero hp.2.2 weight_bound_mul hν hw height_zero_polynomial_height_bounds_8 (by simp)
    ((Polynomial.eval_map _ _).trans e)
theorem identity_le_double_exp (Y : ℕ) : Y ≤ scaling_factor_existence Y := Nat.le_add_left _ _
theorem two_polynomial_root_structure (hT : IsTranscendenceBasis ℚ T) [Fintype τ] {n : ℕ} {t : Fin n → L} {u : τ → L} {p q} {Y ν : ℕ} (hp : monic_bounded_coeff_condition p Y)
    (hq : monic_bounded_coeff_condition q Y) (weight_bound_mul : 0 < ν) (hν : ν ≤ 2 ^ Y) (ht : ∀ i, bounded_integral_element_conjecture_hypothesis_coercions T (t i) Y ∧ t i ∈ kernel_sub T) (hu : ∀ i, q.eval₂ (eval_ring_hom_transcendence_valuation_bounds_3 t) (ν * u i) = 0) :
    ∃ R : Finset L, R.card ≤ ((n ^ n * Y) ^ Fintype.card τ * Y) ^ 2 ∧ ∀ a, p.eval₂ (eval_ring_hom_transcendence_valuation_bounds_3 u) a = 0 → ν ^ scaling_factor_existence Y * a ∈ over_element_in_subring T ∧
      ∀ b, p.eval₂ (eval_ring_hom_transcendence_valuation_bounds_3 u) b = 0 → bounded_integral_element_conjecture_hypothesis_coercions T (ν ^ scaling_factor_existence Y * (a - b)) (scaling_factor_existence (scaling_factor_existence Y) + 1) ∧ ∀ g : L ≃ₐ[kernel_sub T] L, g (ν ^ scaling_factor_existence Y * (a - b)) ∈ R := by
  classical
  obtain ⟨W, w_of_EE_identity, w_of_WEx_identity⟩ := jet_universe_contains_special_set (T := T) (w := t) (W := Finset.univ.image t) (fun g i =>
    Finset.mem_image.2 ⟨i, Finset.mem_univ i, (g.commutes ⟨_, (ht i).2⟩).symm⟩) hq
  obtain ⟨R, r1, r2⟩ := jet_universe_contains_special_set (T := T) (w := u) (W := W.image (· / ν)) (fun g i => Finset.mem_image.2 ⟨_, w_of_WEx_identity g _ (hu i), by
    rw [map_mul, map_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 weight_bound_mul.ne')]⟩) hp
  have z : ∀ a, p.eval₂ (eval_ring_hom_transcendence_valuation_bounds_3 u) a = 0 → bounded_integral_element_conjecture_hypothesis_coercions T (ν ^ scaling_factor_existence Y * a) (scaling_factor_existence (scaling_factor_existence Y)) := fun a => scaled_root_transcendence_bound hT (bound_monotonicity_diophantine_approximation_valuation_3 hp (identity_le_double_exp Y)) weight_bound_mul
    (up_integer_matrix_bound hν (identity_le_double_exp Y)) fun i => by
      simpa using scaled_root_transcendence_bound hT hq one_pos Nat.one_le_two_pow (fun i => by simpa using (ht i).1) (hu i)
  refine ⟨(R ×ˢ R).image fun x => ν ^ scaling_factor_existence Y * (x.1 - x.2), Finset.card_image_le.trans ?_, fun a e => ⟨(z a e).1, fun b e' =>
    ⟨mul_sub (ν ^ scaling_factor_existence Y : L) a b ▸ ((z a e).sub_2 (z b e')).mono (Nat.le_succ _) (by rw [pow_succ]; linarith), fun g =>
      Finset.mem_image.2 ⟨(g a, g b), Finset.mem_product.2 ⟨r2 g a e, r2 g b e'⟩, by simp⟩⟩⟩⟩
  rw [Finset.card_product, ← sq]
  refine Nat.pow_le_pow_left (r1.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Finset.card_image_le.trans (w_of_EE_identity.trans
    (Nat.mul_le_mul_right _ ?_))) _))) _
  rw [Fintype.card_fin]
  exact Nat.pow_le_pow_left (Finset.card_image_le.trans (by simp)) _

end almost_complex_lattice_automorphic.H.countability_and_automorphisms
