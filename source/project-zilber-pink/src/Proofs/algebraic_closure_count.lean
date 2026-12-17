import Proofs.analytic_convergence_rigidity
import Proofs.automorphism_sequence_convergence
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_descent_framework.transcendence_basis_algebraic_independence
open MvPolynomial Filter Topology automorphism_sequence_extension
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C coefficient_vanishing_ideal trivial_implication_to faithful_variable_substitution)

theorem shift {k : Type} [Field k] [Algebra k ℂ] {ι : Type} (v : ι → ℂ) (boolean_component_weight : IsTranscendenceBasis k v) (q : ι → k) :
    ∃ σ : ℂ ≃+* ℂ, (∀ a : k, σ (algebraMap k ℂ a) = algebraMap k ℂ a) ∧ ∀ i, σ (v i) = v i + algebraMap k ℂ (q i) := by
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis v boolean_component_weight
  let e := boolean_component_weight.1.aevalEquiv
  let sh : MvPolynomial ι k ≃ₐ[k] MvPolynomial ι k := AlgEquiv.ofAlgHom
    (aeval fun i => X i + C (q i)) (aeval fun i => X i - C (q i)) (by ext i : 1; simp) (by ext i : 1; simp)
  let τ := e.symm.trans (sh.trans e)
  have key : ∀ p, IsAlgClosure.equivOfEquiv ℂ ℂ τ.toRingEquiv (aeval v p) = aeval v (sh p) := fun p => by
    rw [← boolean_component_weight.1.algebraMap_aevalEquiv p, IsAlgClosure.equivOfEquiv_algebraMap, ← boolean_component_weight.1.algebraMap_aevalEquiv (sh p)]
    congr 1
    show e (sh (e.symm (e p))) = e (sh p)
    rw [e.symm_apply_apply]
  generalize IsAlgClosure.equivOfEquiv ℂ ℂ τ.toRingEquiv = σ at key
  refine ⟨σ, fun a => ?_, fun i => ?_⟩
  · have := key (algebraMap _ _ a)
    rwa [sh.commutes, (aeval v).commutes] at this
  · have := key (X i)
    have h1 : sh (X i) = X i + C (q i) := aeval_X _ _
    rwa [h1, map_add, aeval_X, aeval_C] at this

theorem normalize_coupling {k : Type} [Field k] [Algebra k ℂ] (hk : ∀ z : ℂ, IsAlgebraic ℚ z → ∃ a, algebraMap k ℂ a = z) {ι : Type} (v : ι → ℂ)
    (boolean_component_weight : IsTranscendenceBasis k v) (c : ι → k) {p : (ℂ ≃+* ℂ) → Prop} (hp : ∀ᶠ σ in fiber_norm_scaling, p σ) : ∃ σ, ∃ n : ℕ, p σ ∧
      (∀ z, IsAlgebraic ℚ z → σ z = z) ∧ ∀ i, σ (v i) = v i + 1 / ((n : ℂ) + 1) * algebraMap k ℂ (c i) := by
  choose σ h1 h2 using fun n : ℕ => shift v boolean_component_weight fun i => 1 / ((n : k) + 1) * c i
  have h3 : ∀ n i, σ n (v i) = v i + 1 / ((n : ℂ) + 1) * algebraMap k ℂ (c i) := fun n i => by
    have := h2 n i
    rwa [map_mul, map_div₀, map_add, map_one, map_natCast] at this
  have hq : Tendsto (fun n : ℕ => 1 / ((n : ℂ) + 1)) atTop (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine this.congr fun n => ?_
    simp
  have hk' : ∀ a : k, algebraMap k ℂ a ∈ structure_good_function σ := fun a => by
    rw [mem_fixed_convergent_subfield_iff]; simpa only [h1] using tendsto_const_nhds
  have h_t : ∀ i, v i ∈ structure_good_function σ := fun i => by
    rw [mem_fixed_convergent_subfield_iff]; simpa only [h3, zero_mul, add_zero] using (hq.mul_const (algebraMap k ℂ (c i))).const_add (v i)
  have ha : Algebra.IsAlgebraic (structure_good_function σ) ℂ := by
    refine is_algebraic_mono (R := Algebra.adjoin k (Set.range v)) Subtype.val_injective _ ?_ boolean_component_weight.isAlgebraic
    rintro ⟨w, hw⟩
    show w ∈ structure_good_function σ
    induction hw using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h_t i
    | algebraMap q => exact hk' q
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  rw [fiber_norm_scaling, inf_comm, eventually_inf_principal] at hp
  obtain ⟨b, hb⟩ := (mem_iInf_finite _).1 hp
  obtain ⟨s, hs, quadratic_form_bound_by_rank⟩ := step_family σ ha b
  have hl : Tendsto s atTop (⨅ w ∈ b, comap (fun σ : ℂ ≃+* ℂ => σ w) (𝓝 w)) :=
    tendsto_iInf.2 fun w => tendsto_iInf.2 fun hw => tendsto_comap_iff.2 (quadratic_form_bound_by_rank w hw)
  obtain ⟨n, hn⟩ := (hl.eventually hb).exists
  have h4 : ∀ z, IsAlgebraic ℚ z → s n z = z := fun z hz => by
    obtain ⟨a, rfl⟩ := hk z hz
    exact (hs _ (hk' a) n).trans (h1 n a)
  exact ⟨s n, n, hn h4, h4, fun i => (hs _ (h_t i) n).trans (h3 n i)⟩

theorem algebraic_closure_char_iff_is_algebraic {z : ℂ} : z ∈ algebraic_closure_Q_in_C ↔ IsAlgebraic ℚ z := mem_algebraicClosure_iff
instance : IsAlgClosed algebraic_closure_Q_in_C := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
theorem algebraic_closure_countable_transcendence_basis_algebraic_independence : (algebraic_closure_Q_in_C : Set ℂ).Countable := (Algebraic.countable ℚ ℂ).mono fun _ h => algebraic_closure_char_iff_is_algebraic.1 h
theorem from_lie_algebra_and_group_action {S : Set ℂ} (h : S.Countable) : Countable (Subfield.closure S) := by
  have := h.to_subtype
  exact Cardinal.mk_le_aleph0_iff.1 ((Subfield.cardinalMk_closure_le_max S).trans (max_le Cardinal.mk_le_aleph0 le_rfl))

theorem teichmuller_downward {R ι : Type} [CommRing R] [Algebra R ℂ] (hi : Function.Injective (algebraMap R ℂ)) (E : Subfield ℂ)
    (h : ∀ r, algebraMap R ℂ r ∈ E) {y : ι → ℂ} (hy : AlgebraicIndependent E y) : AlgebraicIndependent R y := by
  letI : Algebra R E := ((algebraMap R ℂ).codRestrict E h).toAlgebra
  haveI : IsScalarTower R E ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact hy.restrictScalars fun a b hab => hi (congrArg Subtype.val hab)

theorem min_add_x {ι κ : Type} {E : Subfield ℂ} (hE : algebraic_closure_Q_in_C ≤ E) {x : ι → ℂ} {y : κ → ℂ} (hx : AlgebraicIndependent algebraic_closure_Q_in_C x) (m : ∀ i, x i ∈ E)
    (hy : AlgebraicIndependent E y) : AlgebraicIndependent algebraic_closure_Q_in_C (Sum.elim y x) := by
  refine AlgebraicIndependent.sumElim_iff.2 ⟨hx, teichmuller_downward Subtype.val_injective E ?_ hy⟩
  rintro ⟨w, hw⟩
  show w ∈ E
  induction hw using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact m i
  | algebraMap q => exact hE q.2
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem swap {ι κ : Type} {x : ι → ℂ} {y : κ → ℂ} (h : AlgebraicIndependent algebraic_closure_Q_in_C (Sum.elim y x)) :
    AlgebraicIndependent algebraic_closure_Q_in_C (Sum.elim x y) := by
  have := h.comp Sum.swap Sum.swap_leftInverse.injective
  rwa [Sum.elim_swap] at this

theorem quadratic_form_bound_approximation_exponent_transfer (property_N : matrix_quadratic_form_bounds.F.structural_axioms) {r : ℕ} {t : Fin r → ℂ} (ht : AlgebraicIndependent algebraic_closure_Q_in_C t) {p : (ℂ ≃+* ℂ) → Prop} (hp : ∀ᶠ σ in fiber_norm_scaling, p σ) :
    ∃ σ, p σ ∧ (∀ z ∈ algebraic_closure_Q_in_C, σ z = z) ∧ AlgebraicIndependent algebraic_closure_Q_in_C (Sum.elim t (σ ∘ t)) := by
  obtain ⟨t', h'⟩ := (property_N _ (from_lie_algebra_and_group_action (algebraic_closure_countable_transcendence_basis_algebraic_independence.union (Set.countable_range t)))).2 r
  have h1 := swap (min_add_x (fun _ h => Subfield.subset_closure (.inl h)) ht (fun i => Subfield.subset_closure (.inr ⟨i, rfl⟩)) h')
  let k := IntermediateField.adjoin algebraic_closure_Q_in_C (Set.range t')
  have h2 : AlgebraicIndependent k t := IntermediateField.algebraicIndependent_adjoin_iff.2 (AlgebraicIndependent.sumElim_iff.1 h1).2
  obtain ⟨T, hT, hb⟩ := exists_isTranscendenceBasis_superset (R := k) (s := Set.range t) h2.to_subtype_range
  let e : Fin r → T := fun m => ⟨t m, hT ⟨m, rfl⟩⟩
  have he : Function.Injective e := fun a b h => ht.injective (congrArg Subtype.val h)
  obtain ⟨σ, n, a1, a2, a3⟩ := normalize_coupling (k := k) (fun z hz => ⟨algebraMap algebraic_closure_Q_in_C k ⟨z, algebraic_closure_char_iff_is_algebraic.2 hz⟩, rfl⟩) _ hb
    (Function.extend e (fun m => ⟨t' m, IntermediateField.subset_adjoin _ _ ⟨m, rfl⟩⟩) 0) hp
  refine ⟨σ, a1, fun z hz => a2 z (algebraic_closure_char_iff_is_algebraic.1 hz), ?_⟩
  have a_le_t_minus_invR_times_J_with_Q : ∀ m, σ (t m) = t m + 1 / ((n : ℂ) + 1) * t' m := fun m => by
    have := a3 (e m)
    rwa [he.extend_apply] at this
  have q0 : ((n : algebraic_closure_Q_in_C) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
  let ψ : MvPolynomial (Fin r ⊕ Fin r) algebraic_closure_Q_in_C →ₐ[algebraic_closure_Q_in_C] MvPolynomial (Fin r ⊕ Fin r) algebraic_closure_Q_in_C :=
    aeval (Sum.elim (fun m => X (.inl m)) fun m => X (.inl m) + C ((n : algebraic_closure_Q_in_C) + 1)⁻¹ * X (.inr m))
  let ψ' : MvPolynomial (Fin r ⊕ Fin r) algebraic_closure_Q_in_C →ₐ[algebraic_closure_Q_in_C] MvPolynomial (Fin r ⊕ Fin r) algebraic_closure_Q_in_C :=
    aeval (Sum.elim (fun m => X (.inl m)) fun m => C ((n : algebraic_closure_Q_in_C) + 1) * (X (.inr m) - X (.inl m)))
  have bound_iterated : ψ'.comp ψ = AlgHom.id _ _ := algHom_ext fun i => by
    rcases i with m | m
    · simp only [ψ, ψ', AlgHom.comp_apply, aeval_X, Sum.elim_inl, AlgHom.id_apply]
    · simp only [ψ, ψ', AlgHom.comp_apply, aeval_X, Sum.elim_inl, Sum.elim_inr, AlgHom.id_apply, map_add (aeval _),
        map_mul (aeval _), aeval_C, algebraMap_eq]
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ q0, map_one, one_mul, add_sub_cancel]
  have k_leq_R_bound : aeval (Sum.elim t (σ ∘ t)) = (aeval (Sum.elim t t')).comp ψ := algHom_ext fun i => by
    rcases i with m | m
    · simp only [ψ, AlgHom.comp_apply, aeval_X, Sum.elim_inl]
    · simp only [ψ, AlgHom.comp_apply, aeval_X, Sum.elim_inl, Sum.elim_inr, map_add (aeval _), map_mul (aeval _), aeval_C,
        Function.comp_apply, a_le_t_minus_invR_times_J_with_Q]
      rw [map_inv₀, map_add, map_one, map_natCast, one_div]
  rw [AlgebraicIndependent, k_leq_R_bound, AlgHom.coe_comp]
  exact Function.Injective.comp h1 (Function.LeftInverse.injective (f := ψ) (g := ψ') fun a => DFunLike.congr_fun bound_iterated a)

variable {κ : Type} [Fintype κ]
omit [Fintype κ] in
theorem rel_zero_explicit_form {L : Set ℂ} {x : κ → ℂ} {P} (h : P ∈ coefficient_vanishing_ideal L x) : eval x P = 0 :=
  (Ideal.span_le (I := RingHom.ker (eval x))).2 (fun _ a => a.2) h

theorem conj (property_N : matrix_quadratic_form_bounds.F.structural_axioms) (L : Subfield ℂ) [Countable L] {x x' : κ → ℂ} (h : coefficient_vanishing_ideal L x = coefficient_vanishing_ideal L x') :
    ∃ ρ : ℂ ≃+* ℂ, (∀ z ∈ L, ρ z = z) ∧ ρ ∘ x = x' := by
  have k : ∀ {x x' : κ → ℂ}, coefficient_vanishing_ideal L x = coefficient_vanishing_ideal L x' → ∀ P : MvPolynomial κ L, eval₂Hom L.subtype x P = 0 →
      eval₂Hom L.subtype x' P = 0 := fun h P a => by
    rw [coe_eval₂Hom, eval₂_eq_eval_map] at a ⊢
    exact rel_zero_explicit_form (h.le (Ideal.subset_span ⟨fun m => by rw [coeff_map]; exact Subtype.coe_prop _, a⟩))
  let I := RingHom.ker (eval₂Hom L.subtype x)
  haveI : I.IsPrime := RingHom.ker_isPrime _
  let j := RingHom.kerLift (eval₂Hom L.subtype x)
  let j' := Ideal.Quotient.lift I (eval₂Hom L.subtype x') (k h)
  have i' : Function.Injective j' := RingHom.lift_injective_of_ker_le_ideal I _ fun P a => k h.symm P a
  let f : FractionRing (MvPolynomial κ L ⧸ I) →+* ℂ := IsFractionRing.lift (RingHom.kerLift_injective (eval₂Hom L.subtype x))
  let f' : FractionRing (MvPolynomial κ L ⧸ I) →+* ℂ := IsFractionRing.lift i'
  haveI : Countable (MvPolynomial κ L) := (basisMonomials κ L).repr.injective.countable
  haveI : Countable (MvPolynomial κ L ⧸ I) := Ideal.Quotient.mk_surjective.countable
  haveI : Countable (FractionRing (MvPolynomial κ L ⧸ I)) := Function.Surjective.countable
    (f := fun p : (MvPolynomial κ L ⧸ I) × (MvPolynomial κ L ⧸ I) => algebraMap _ _ p.1 / algebraMap _ _ p.2) fun z => by
      obtain ⟨a, b, -, e⟩ := IsFractionRing.div_surjective (A := MvPolynomial κ L ⧸ I) z
      exact ⟨(a, b), e⟩
  obtain ⟨ρ, hρ⟩ := (property_N f.fieldRange f.rangeRestrictFieldEquiv.surjective.countable).1
    (f'.comp f.rangeRestrictFieldEquiv.symm.toRingHom)
  have e : ∀ P, ρ (eval₂Hom L.subtype x P) = eval₂Hom L.subtype x' P := fun P => by
    have a : ρ (f (algebraMap _ _ (Ideal.Quotient.mk I P))) = f' (algebraMap _ _ (Ideal.Quotient.mk I P)) :=
      (hρ (f.rangeRestrictFieldEquiv _)).trans (congrArg f' (f.rangeRestrictFieldEquiv.symm_apply_apply _))
    rwa [IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap] at a
  exact ⟨ρ, fun z hz => by simpa using e (C ⟨z, hz⟩), funext fun i => by simpa using e (X i)⟩

omit [Fintype κ] in
theorem eval_map_eq_ev (σ : ℂ ≃+* ℂ) (x : κ → ℂ) (P : MvPolynomial κ ℂ) : eval (σ ∘ x) (map (σ : ℂ →+* ℂ) P) = σ (eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q a b => simp only [map_add, a, b]
  | mul_X p i a => simp only [map_mul, a, map_X, eval_X, Function.comp_apply]

omit [Fintype κ] in
theorem ev_invariant_under_A {σ : ℂ ≃+* ℂ} (x : κ → ℂ) {P : MvPolynomial κ ℂ} (h : ∀ m, σ (P.coeff m) = P.coeff m) :
    eval (σ ∘ x) P = σ (eval x P) := by
  rw [← eval_map_eq_ev, show map (σ : ℂ →+* ℂ) P = P from MvPolynomial.ext _ _ fun m => (coeff_map _ _ _).trans (h m)]

omit [Fintype κ] in
theorem gen {σ : ℂ ≃+* ℂ} (h : ∀ z ∈ algebraic_closure_Q_in_C, σ z = z) (x : κ → ℂ) : coefficient_vanishing_ideal algebraic_closure_Q_in_C (σ ∘ x) = coefficient_vanishing_ideal algebraic_closure_Q_in_C x :=
  congrArg Ideal.span (Set.ext fun P => and_congr_right fun a => by rw [ev_invariant_under_A x fun m => h _ (a m), map_eq_zero])

theorem mem_open_map_mul (property_N : matrix_quadratic_form_bounds.F.structural_axioms) (p1 : matrix_quadratic_form_bounds.F.poly_q) (matrix_right_inverse : matrix_quadratic_form_bounds.F.adjoin_range_T) {x x' y : κ → ℂ} (j : Fin (trivial_implication_to (coefficient_vanishing_ideal algebraic_closure_Q_in_C y)) → κ)
    (hx : coefficient_vanishing_ideal algebraic_closure_Q_in_C x = coefficient_vanishing_ideal algebraic_closure_Q_in_C y) (hx' : coefficient_vanishing_ideal algebraic_closure_Q_in_C x' = coefficient_vanishing_ideal algebraic_closure_Q_in_C y)
    (i_two_ge_one : AlgebraicIndependent algebraic_closure_Q_in_C (Sum.elim (x ∘ j) (y ∘ j))) (inv_gamma_mul_eq_one : AlgebraicIndependent algebraic_closure_Q_in_C (Sum.elim (x' ∘ j) (y ∘ j))) :
    ∃ ρ : ℂ ≃+* ℂ, ρ ∘ y = y ∧ ρ ∘ x = x' := by
  let k := IntermediateField.adjoin algebraic_closure_Q_in_C (Set.range (y ∘ j))
  let L := (algebraicClosure k ℂ).toSubfield
  have c1 : IsAlgClosed L := (algebraicClosure.isAlgClosure k ℂ).isAlgClosed
  haveI : Countable k := from_lie_algebra_and_group_action ((algebraic_closure_countable_transcendence_basis_algebraic_independence.mono (by rintro _ ⟨a, rfl⟩; exact a.2)).union (Set.countable_range _))
  haveI : Countable L := ((Algebraic.countable k ℂ).mono fun _ h => mem_algebraicClosure_iff.1 h : (L : Set ℂ).Countable).to_subtype
  have pr := (p1 κ algebraic_closure_Q_in_C y).1 inferInstance
  have le : algebraic_closure_Q_in_C ≤ L := fun z hz => (algebraicClosure k ℂ).algebraMap_mem (algebraMap algebraic_closure_Q_in_C k ⟨z, hz⟩)
  have st : ∀ x : κ → ℂ, coefficient_vanishing_ideal algebraic_closure_Q_in_C x = coefficient_vanishing_ideal algebraic_closure_Q_in_C y → AlgebraicIndependent algebraic_closure_Q_in_C (Sum.elim (x ∘ j) (y ∘ j)) →
      coefficient_vanishing_ideal L x = coefficient_vanishing_ideal algebraic_closure_Q_in_C y := fun x hx i => by
    have a : AlgebraicIndependent k (x ∘ j) :=
      IntermediateField.algebraicIndependent_adjoin_iff.2 (AlgebraicIndependent.sumElim_iff.1 i).2
    have a' : AlgebraicIndependent L (x ∘ j) := a.extendScalars (algebraicClosure k ℂ)
    have b := (p1 κ L x).1 c1
    refine (eq_of_le_of_not_lt (hx ▸ Ideal.span_mono fun P a => ⟨fun m => le (a.1 m), a.2⟩) fun l => ?_).symm
    exact ((matrix_right_inverse κ _ pr).2.2.1 _ b l).not_ge (((matrix_right_inverse κ _ b).1 _).2 ⟨j, ((p1 κ L x).2.2 _ j).2 a'⟩)
  obtain ⟨ρ, h1, h2⟩ := conj property_N L ((st x hx i_two_ge_one).trans (st x' hx' inv_gamma_mul_eq_one).symm)
  refine ⟨ρ, funext fun i => h1 _ (mem_algebraicClosure_iff.2 (IntermediateField.isAlgebraic_adjoin_iff.2 ?_)), h2⟩
  by_contra t
  have a := (((AlgebraicIndependent.sumElim_iff.1 i_two_ge_one).1.option_iff_transcendental (y i)).2 t).comp _ (finSuccEquiv _).injective
  refine (Nat.lt_succ_self _).not_ge (((matrix_right_inverse κ _ pr).1 _).2 ⟨fun m => (finSuccEquiv _ m).elim i j, ((p1 κ algebraic_closure_Q_in_C y).2.2 _ _).2 ?_⟩)
  convert a using 1
  funext m
  simp only [Function.comp_apply]
  cases finSuccEquiv _ m <;> rfl

theorem six_zero_instance (property_N : matrix_quadratic_form_bounds.F.structural_axioms) (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (p1 : matrix_quadratic_form_bounds.F.poly_q) (matrix_right_inverse : matrix_quadratic_form_bounds.F.adjoin_range_T) : ring_structure_axiom := fun H s h1 h2 => by
  classical
  let b : s → ℂ := Subtype.val
  haveI : Countable algebraic_closure_Q_in_C := algebraic_closure_countable_transcendence_basis_algebraic_independence.to_subtype
  have fb : ∀ σ : RingAut ℂ, σ ∘ b = b → σ ∈ H := fun σ h => h1 σ fun z hz => congrFun h ⟨z, hz⟩
  have mv : ∀ ρ ∈ H, ∀ σ : RingAut ℂ, σ ∘ b = ρ ∘ b → σ ∈ H := fun ρ hρ σ h => by
    have := H.mul_mem hρ (fb (ρ⁻¹ * σ) (funext fun i => (congrArg ρ.symm (congrFun h i)).trans (ρ.symm_apply_apply _)))
    rwa [mul_inv_cancel_left] at this
  have fx : ∀ ρ ∈ H, ∀ σ : RingAut ℂ, σ ∘ ρ ∘ b = ρ ∘ b → σ ∈ H := fun ρ hρ σ h => by
    have := H.mul_mem (mv ρ hρ (σ * ρ) h) (H.inv_mem hρ)
    rwa [mul_inv_cancel_right] at this
  have pr := (p1 s algebraic_closure_Q_in_C b).1 inferInstance
  obtain ⟨j, hj⟩ := ((matrix_right_inverse s _ pr).1 _).1 le_rfl
  have ind : ∀ x : s → ℂ, coefficient_vanishing_ideal algebraic_closure_Q_in_C x = coefficient_vanishing_ideal algebraic_closure_Q_in_C b → AlgebraicIndependent algebraic_closure_Q_in_C (x ∘ j) := fun x h =>
    ((p1 s algebraic_closure_Q_in_C x).2.2 _ j).1 fun R a => hj R (h.le a)
  have period_domain_implies_product_expansion : ∀ x x' y : s → ℂ, coefficient_vanishing_ideal algebraic_closure_Q_in_C x = coefficient_vanishing_ideal algebraic_closure_Q_in_C b → coefficient_vanishing_ideal algebraic_closure_Q_in_C x' = coefficient_vanishing_ideal algebraic_closure_Q_in_C b → coefficient_vanishing_ideal algebraic_closure_Q_in_C y = coefficient_vanishing_ideal algebraic_closure_Q_in_C b →
      AlgebraicIndependent algebraic_closure_Q_in_C (Sum.elim (x ∘ j) (y ∘ j)) → AlgebraicIndependent algebraic_closure_Q_in_C (Sum.elim (x' ∘ j) (y ∘ j)) →
      ∃ ρ : ℂ ≃+* ℂ, ρ ∘ y = y ∧ ρ ∘ x = x' := fun x x' y hx hx' hy => by
    clear hj ind
    revert j
    rw [← hy] at hx hx' ⊢
    exact fun j => mem_open_map_mul property_N p1 matrix_right_inverse j hx hx'
  obtain ⟨σ, s1, s2, cancellation_mod_three⟩ := quadratic_form_bound_approximation_exponent_transfer property_N (ind b rfl) h2
  have q : ∀ τ : RingAut ℂ, (∀ z ∈ algebraic_closure_Q_in_C, τ z = z) → τ ∈ H := fun τ hτ => by
    obtain ⟨t, ht⟩ := (property_N _ (from_lie_algebra_and_group_action (algebraic_closure_countable_transcendence_basis_algebraic_independence.union ((Set.countable_range b).union ((Set.countable_range (σ ∘ b)).union
      (Set.countable_range (τ ∘ b))))))).2 (trivial_implication_to (coefficient_vanishing_ideal algebraic_closure_Q_in_C b))
    have le : algebraic_closure_Q_in_C ≤ Subfield.closure (algebraic_closure_Q_in_C ∪ (Set.range b ∪ (Set.range (σ ∘ b) ∪ Set.range (τ ∘ b)))) :=
      fun _ h => Subfield.subset_closure (.inl h)
    obtain ⟨ρ, r1, r2⟩ := (a2 algebraic_closure_Q_in_C inferInstance).1 _ _ t (ind b rfl) (teichmuller_downward Subtype.val_injective _ (fun a => le a.2) ht)
    obtain rfl : (ρ ∘ b) ∘ j = t := funext r2
    obtain ⟨ρ₁, u1, double_submodule_via_product⟩ := period_domain_implies_product_expansion b (ρ ∘ b) (σ ∘ b) rfl (gen r1 b) (gen s2 b) cancellation_mod_three
      (min_add_x le (ind _ (gen s2 b)) (fun i => Subfield.subset_closure (.inr (.inr (.inl ⟨_, rfl⟩)))) ht)
    obtain ⟨ρ₂, v1, v2⟩ := period_domain_implies_product_expansion b (τ ∘ b) (ρ ∘ b) rfl (gen hτ b) (gen r1 b)
      (swap (min_add_x le (ind _ rfl) (fun i => Subfield.subset_closure (.inr (.inl ⟨_, rfl⟩))) ht))
      (swap (min_add_x le (ind _ (gen hτ b)) (fun i => Subfield.subset_closure (.inr (.inr (.inr ⟨_, rfl⟩)))) ht))
    exact mv ρ₂ (fx ρ (mv ρ₁ (fx σ s1 ρ₁ u1) ρ double_submodule_via_product.symm) ρ₂ v1) τ v2.symm
  obtain ⟨G, g1, g2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 (IsNoetherian.noetherian (coefficient_vanishing_ideal algebraic_closure_Q_in_C b))
  let T : Set ℂ := ⋃ P ∈ G, (coeffs P : Set ℂ)
  haveI : Finite T := (G.finite_toSet.biUnion fun P _ => P.coeffs.finite_toSet).to_subtype
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ T) := IntermediateField.finiteDimensional_adjoin fun z hz => by
    obtain ⟨P, a, c⟩ := Set.mem_iUnion₂.1 hz
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 c
    exact (algebraic_closure_char_iff_is_algebraic.1 ((g1 a).1 m)).isIntegral
  obtain ⟨ζ, hζ⟩ := Field.exists_primitive_element ℚ (IntermediateField.adjoin ℚ T)
  have one : ∀ τ : ℂ ≃+* ℂ, τ ζ = ζ → ∀ P ∈ coefficient_vanishing_ideal algebraic_closure_Q_in_C b, eval (τ ∘ b) P = 0 := fun τ hτ P hP => by
    have f : ∀ z : IntermediateField.adjoin ℚ T, τ z = z := fun z => by
      have hz : z ∈ IntermediateField.adjoin ℚ {ζ} := hζ ▸ trivial
      induction hz using IntermediateField.adjoin_induction with
      | mem x hx => rw [hx]; exact hτ
      | algebraMap q => simp
      | add x y _ _ hx hy => rw [IntermediateField.coe_add, map_add, hx, hy]
      | mul x y _ _ hx hy => rw [IntermediateField.coe_mul, map_mul, hx, hy]
      | inv x _ hx => rw [IntermediateField.coe_inv, map_inv₀, hx]
    refine (Ideal.span_le (I := RingHom.ker (eval (τ ∘ b)))).2 (fun Q a => ?_) (g2.le hP)
    show eval _ Q = 0
    rw [ev_invariant_under_A b fun m => ?_, (g1 a).2, map_zero]
    by_cases z : Q.coeff m = 0
    · rw [z, map_zero]
    · exact f ⟨_, IntermediateField.subset_adjoin _ _ (Set.mem_biUnion a (coeff_mem_coeffs m z))⟩
  refine ⟨ζ, (Algebra.IsAlgebraic.isAlgebraic ζ).algHom (IntermediateField.val _), fun τ hτ => ?_⟩
  obtain ⟨ρ, r1, r2⟩ := conj property_N algebraic_closure_Q_in_C (x := b) (x' := τ ∘ b) (congrArg Ideal.span (Set.ext fun P => and_congr_right fun a =>
    ⟨fun c => one τ hτ P (Ideal.subset_span ⟨a, c⟩), fun c => by
      have := one τ.symm (τ.symm_apply_eq.2 hτ.symm) (map (τ.symm : ℂ →+* ℂ) P) (Ideal.subset_span ⟨fun m => by
        rw [coeff_map]; exact algebraic_closure_char_iff_is_algebraic.2 ((algebraic_closure_char_iff_is_algebraic.1 (a m)).algHom (τ.symm : ℂ →+* ℂ).toRatAlgHom), by
        have e := eval_map_eq_ev τ.symm (τ ∘ b) P
        rwa [c, map_zero, show τ.symm ∘ τ ∘ b = b from funext fun i => τ.symm_apply_apply _] at e⟩)
      rwa [eval_map_eq_ev, map_eq_zero] at this⟩))
  exact mv ρ (q ρ r1) τ r2.symm

end almost_complex_lattice_automorphic.galois_descent_framework.transcendence_basis_algebraic_independence
