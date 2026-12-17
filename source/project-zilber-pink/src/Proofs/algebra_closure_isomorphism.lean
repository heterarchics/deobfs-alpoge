module
public import Proofs.cyclotomic_quotient_ring
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial
open scoped TensorProduct

variable {g M : ℕ}

abbrev structure_weighted_generators.root_adjoined_subalgebra (P : structure_weighted_generators g M) : Subalgebra ℤ P.ratio_in_torus :=
  Algebra.adjoin ℤ {Ideal.Quotient.mk P.invariant_subspace_under_lie_action (X (Sum.inr P.root))}

private theorem alg_closed_fields_same_cardinality_isomorphic {A L L' : Type} [CommRing A] [Countable A] [Field L] [Field L']
    [IsAlgClosed L] [IsAlgClosed L'] [iL : Algebra A L] [alg_algebra : Algebra A L'] [fL : FaithfulSMul A L]
    [fL' : FaithfulSMul A L'] (hL : Cardinal.aleph0 < Cardinal.mk L) (existence_n_tau : Cardinal.mk L = Cardinal.mk L') :
    Nonempty (L ≃ₐ[A] L') := by
  have : IsDomain A := (FaithfulSMul.algebraMap_injective A L).isDomain _
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis A L
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis A L'
  have h1 := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs
    (Cardinal.mk_le_aleph0 (α := A)) hL
  have h2 := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht
    (Cardinal.mk_le_aleph0 (α := A)) (existence_n_tau ▸ hL)
  obtain ⟨e⟩ : Nonempty (s ≃ t) := Cardinal.eq.1 (h1.symm.trans (existence_n_tau.trans h2))
  let E : Algebra.adjoin A (Set.range ((↑) : s → L)) ≃ₐ[A] Algebra.adjoin A (Set.range ((↑) : t → L')) :=
    hs.1.aevalEquiv.symm.trans ((MvPolynomial.renameEquiv A e).trans ht.1.aevalEquiv)
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  refine ⟨AlgEquiv.ofRingEquiv (f := IsAlgClosure.equivOfEquiv L L' E.toRingEquiv) fun a => ?_⟩
  have h := IsAlgClosure.equivOfEquiv_algebraMap L L' E.toRingEquiv (algebraMap A _ a)
  rw [AlgEquiv.coe_ringEquiv, AlgEquiv.commutes] at h
  exact h

private theorem tensor_domain_transfer {R B C C' : Type*} [CommRing R] [CommRing B] [CommRing C]
    [CommRing C'] [Algebra R B] [iC : Algebra R C] [h_alg_c : Algebra R C'] (e : C ≃ₐ[R] C')
    [IsDomain (C' ⊗[R] B)] : IsDomain (C ⊗[R] B) :=
  (Algebra.TensorProduct.congr e AlgEquiv.refl).toMulEquiv.isDomain _

private theorem common_denominator_adjoin_adjoin_degree_subfield {ι : Type*} (s : Finset ι) (v : ι → fraction_ring_of_integral_domain g)
    (boolean_component_weight : ∀ i, v i ∈ cyclotomic_subfield_closure g M) :
    ∃ d ∈ cyclotomic_subalgebra_image g M, d ≠ 0 ∧ ∀ i ∈ s, d * v i ∈ cyclotomic_subalgebra_image g M := by
  classical
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation : ∀ y ∈ Subring.closure (cyclotomic_subalgebra_image g M : Set (fraction_ring_of_integral_domain g)), y ∈ cyclotomic_subalgebra_image g M :=
    fun y hy => (Subring.closure_le (t := (cyclotomic_subalgebra_image g M).toSubring)).2 (fun x hx => hx) hy
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, one_ne_zero, by simp⟩
  | insert a s ha ih =>
    obtain ⟨d, hd, moller_character_formula, hds⟩ := ih
    obtain ⟨y, hy, z, hz, hyz⟩ := Subfield.mem_closure_iff.1 (boolean_component_weight a)
    by_cases norm_nonneg_z : z = 0
    · refine ⟨d, hd, moller_character_formula, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [← hyz, norm_nonneg_z, div_zero, mul_zero]; exact zero_mem _
      · exact hds i hi
    · refine ⟨d * z, mul_mem hd (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation z hz), mul_ne_zero moller_character_formula norm_nonneg_z, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [← hyz, mul_assoc, mul_div_cancel₀ _ norm_nonneg_z]; exact mul_mem hd (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation y hy)
      · rw [mul_comm d z, mul_assoc]; exact mul_mem (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation z hz) (hds i hi)

private theorem linear_independent_over_complex (log_height_rational_bound : linear_independence_preservation_gaussian_theta_transformations_3 g M) {ι : Type} (v : ι → fraction_ring_of_integral_domain g)
    (boolean_component_weight : ∀ i, v i ∈ cyclotomic_subfield_closure g M)
    (hli : LinearIndependent (IntermediateField.adjoin ℚ {root_of_unity_exponential M}) v) : LinearIndependent ℂ v := by
  classical
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  obtain ⟨d, -, moller_character_formula, hds⟩ := common_denominator_adjoin_adjoin_degree_subfield s v boolean_component_weight
  have hF : ∀ i : s, ∃ F ∈ generated_subalgebra_closure g M, algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) F = d * v i :=
    fun i => Subalgebra.mem_map.1 (hds i i.2)
  choose F h_measurable_3 h_f_eq_enreal using hF
  have hsum : ∀ (t : Finset s) (c : s → ℂ),
      algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (∑ i ∈ t, c i • F i) = d * ∑ i ∈ t, c i • v i := by
    intro t c
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply ℂ (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g), h_f_eq_enreal,
      Algebra.smul_def]
    ring
  have hK : LinearIndependent (IntermediateField.adjoin ℚ {root_of_unity_exponential M}) F := by
    rw [linearIndependent_iff']
    intro t c hc i hi
    have h1 := hsum t (fun j => (c j : ℂ))
    rw [show ∑ j ∈ t, (c j : ℂ) • F j = ∑ j ∈ t, c j • F j from rfl, hc, map_zero] at h1
    have h2 : ∑ j ∈ t, c j • (v ∘ Subtype.val) j = 0 :=
      (mul_eq_zero.1 h1.symm).resolve_left moller_character_formula
    exact linearIndependent_iff'.1 (hli.comp Subtype.val Subtype.val_injective) t c h2 i hi
  have hC := log_height_rational_bound s F h_measurable_3 hK
  rw [linearIndependent_iff'] at hC ⊢
  intro t c hc i hi
  refine hC t c ?_ i hi
  apply IsFractionRing.injective (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g)
  rw [hsum, map_zero]
  simp only [Function.comp_apply] at hc
  rw [hc, mul_zero]


private theorem transfer_linear_independence_to_complex {A S H : Type} [CommRing A] [IsDomain A] [CommRing S]
    [Algebra A S] [Field H] [Algebra ℂ H] (ψ : A →+* ℂ) (h_psi_injective_2 : Function.Injective ψ) (ev : S →+* H)
    (homogeneous_form_eval_diophantine_approximation_main_2 : Function.Injective ev) (hψ : ∀ a, algebraMap ℂ H (ψ a) = ev (algebraMap A S a))
    (F : Subfield H) (hF : ∀ x, ev x ∈ F) (K' : IntermediateField ℚ ℂ)
    (hK' : ∀ c ∈ K', ∃ k : FractionRing A, IsFractionRing.lift h_psi_injective_2 k = c)
    (v_le_bound_expr : ∀ {ι : Type} (v : ι → H), (∀ i, v i ∈ F) → LinearIndependent K' v → LinearIndependent ℂ v) :
    letI := ψ.toAlgebra; IsDomain (ℂ ⊗[A] S) := by
  let := ψ.toAlgebra
  let j := algebraMap ℂ H
  let : Algebra (FractionRing A) ℂ := (IsFractionRing.lift h_psi_injective_2).toAlgebra
  have : IsScalarTower A (FractionRing A) ℂ :=
    IsScalarTower.of_algebraMap_eq fun a => (IsFractionRing.lift_algebraMap h_psi_injective_2 a).symm
  let : Algebra (FractionRing A) H := (j.comp (algebraMap (FractionRing A) ℂ)).toAlgebra
  have : IsScalarTower (FractionRing A) ℂ H := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Algebra A H := (j.comp ψ).toAlgebra
  have : IsScalarTower A (FractionRing A) H := IsScalarTower.of_algebraMap_eq fun a => by
    change j (ψ a) = j (IsFractionRing.lift h_psi_injective_2 (algebraMap A (FractionRing A) a))
    rw [IsFractionRing.lift_algebraMap]
  let eval_general : S →ₐ[A] H := { ev with commutes' := fun a => (hψ a).symm }
  let β : FractionRing A ⊗[A] S →ₐ[FractionRing A] H :=
    Algebra.TensorProduct.lift (Algebra.ofId (FractionRing A) H) eval_general fun _ _ => Commute.all _ _
  have hβ : ∀ k x, β (k ⊗ₜ x) = j (IsFractionRing.lift h_psi_injective_2 k) * ev x := fun k x =>
    Algebra.TensorProduct.lift_tmul _ _ _ k x
  have homogeneous_component_preserved_under_move : ∀ (c : A) (x : S),
      algebraMap A (FractionRing A) c • ((1 : FractionRing A) ⊗ₜ[A] x) = 1 ⊗ₜ (c • x) := by
    intro c x
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, Algebra.algebraMap_eq_smul_one,
      TensorProduct.smul_tmul]
  have hden : ∀ z : FractionRing A ⊗[A] S, ∃ b : A, b ≠ 0 ∧
      ∃ x : S, algebraMap A (FractionRing A) b • z = 1 ⊗ₜ x := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul k x =>
      obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors A) k
      refine ⟨b, nonZeroDivisors.coe_ne_zero b, a • x, ?_⟩
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_comm, hab, Algebra.algebraMap_eq_smul_one,
        TensorProduct.smul_tmul]
    | add z w hz hw =>
      obtain ⟨b, hb, x, hx⟩ := hz
      obtain ⟨b', hb', x', hx'⟩ := hw
      refine ⟨b * b', mul_ne_zero hb hb', b' • x + b • x', ?_⟩
      have e1 : (algebraMap A (FractionRing A) b * algebraMap A (FractionRing A) b') • z =
          1 ⊗ₜ (b' • x) := by rw [mul_comm, mul_smul, hx, homogeneous_component_preserved_under_move]
      have e2 : (algebraMap A (FractionRing A) b * algebraMap A (FractionRing A) b') • w =
          1 ⊗ₜ (b • x') := by rw [mul_smul, hx', homogeneous_component_preserved_under_move]
      rw [map_mul, smul_add, e1, e2, TensorProduct.tmul_add]
  have theta_matrix_eq : Function.Injective β := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨b, hb, x, hx⟩ := hden z
    have h1 : β (1 ⊗ₜ x) = 0 := by rw [← hx, map_smul, hz, smul_zero]
    rw [hβ, map_one, map_one, one_mul, ← map_zero ev] at h1
    rw [homogeneous_form_eval_diophantine_approximation_main_2 h1, TensorProduct.tmul_zero] at hx
    have hb' : algebraMap A (FractionRing A) b ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]; exact hb
    exact (smul_eq_zero.1 hx).resolve_left hb'
  have h_beta_in_f : ∀ z, β z ∈ F := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul k x =>
      rw [hβ]
      refine mul_mem ?_ (hF x)
      obtain ⟨a, b, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) k
      rw [IsFractionRing.lift_mk', map_div₀, hψ, hψ]
      exact div_mem (hF _) (hF _)
    | add z w hz hw => rw [map_add]; exact add_mem hz hw
  let b := Module.Basis.ofVectorSpace (FractionRing A) (FractionRing A ⊗[A] S)
  have h_lin_indep : LinearIndependent (FractionRing A) fun i => β (b i) :=
    b.linearIndependent.map' β.toLinearMap (LinearMap.ker_eq_bot.2 theta_matrix_eq)
  have h_ring_extension : LinearIndependent K' fun i => β (b i) := by
    rw [linearIndependent_iff'] at h_lin_indep ⊢
    intro t c hc i hi
    choose k hk using fun i => hK' (c i) (c i).2
    have h := h_lin_indep t k (by
      rw [← hc]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def]
      change j (IsFractionRing.lift h_psi_injective_2 (k i)) * _ = (c i : ℂ) • β (b i)
      rw [Algebra.smul_def, hk])
    have := hk i
    rw [h i hi, map_zero] at this
    exact Subtype.ext this.symm
  have hli := v_le_bound_expr _ (fun i => h_beta_in_f (b i)) h_ring_extension
  let L := AlgHom.liftEquiv (FractionRing A) ℂ (FractionRing A ⊗[A] S) H β
  have hL : Function.Injective L := by
    classical
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨c, rfl⟩ := (TensorProduct.equivFinsuppOfBasisRight b).symm.surjective z
    rw [TensorProduct.equivFinsuppOfBasisRight_symm_apply] at hz ⊢
    have hc : c = 0 := by
      apply linearIndependent_iff.1 hli
      rw [Finsupp.linearCombination_apply, ← hz, map_finsuppSum]
      refine Finsupp.sum_congr fun i _ => ?_
      rw [AlgHom.liftEquiv_tmul]
    simp [hc]
  have : IsDomain (ℂ ⊗[FractionRing A] (FractionRing A ⊗[A] S)) := Function.Injective.isDomain L hL
  exact (Algebra.TensorProduct.cancelBaseChange A (FractionRing A) (FractionRing A) ℂ S).symm.toMulEquiv.isDomain _

namespace structure_weighted_generators

variable (P : structure_weighted_generators g M)

private abbrev quotient_ker_lift : P.ratio_in_torus →ₐ[ℤ] fraction_ring_of_integral_domain g :=
  Ideal.kerLiftAlg (aeval P.eval_map_cyclotomic_quotient_ring_construction : MvPolynomial P.witt_eval2_map_commute ℤ →ₐ[ℤ] fraction_ring_of_integral_domain g)

private theorem quotient_ker_lift_injective : Function.Injective P.quotient_ker_lift :=
  Ideal.kerLiftAlg_injective _

private theorem quotient_ker_lift_eval_eq (G : MvPolynomial P.witt_eval2_map_commute ℤ) :
    P.quotient_ker_lift (Ideal.Quotient.mk P.invariant_subspace_under_lie_action G) = aeval P.eval_map_cyclotomic_quotient_ring_construction G :=
  Ideal.kerLiftAlg_mk _ _

private theorem quotient_ker_lift_range_in_module (x : P.ratio_in_torus) : P.quotient_ker_lift x ∈ cyclotomic_subfield_closure g M := by
  obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [quotient_ker_lift_eval_eq]
  induction G using MvPolynomial.induction_on with
  | C n => rw [aeval_C, algebraMap_int_eq, eq_intCast]; exact intCast_mem _ n
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p v hp =>
    rw [map_mul, aeval_X]
    refine mul_mem hp ?_
    rcases v with a | y
    · exact subalgebra_subset_subfield g M
        (Subalgebra.mem_map.2 ⟨_, eisenstein_series_in_lattice M a, rfl⟩)
    · exact P.gen_in_closure y

instance : P.invariant_subspace_under_lie_action.IsPrime := RingHom.ker_isPrime (aeval P.eval_map_cyclotomic_quotient_ring_construction : MvPolynomial P.witt_eval2_map_commute ℤ →ₐ[ℤ] fraction_ring_of_integral_domain g)

private def root_class_in_adjoined_subalgebra : P.root_adjoined_subalgebra := ⟨Ideal.Quotient.mk P.invariant_subspace_under_lie_action (X (Sum.inr P.root)), Algebra.subset_adjoin rfl⟩

private theorem lifted_root_maps_to_algebra_map : P.quotient_ker_lift (P.root_class_in_adjoined_subalgebra : P.ratio_in_torus) = algebraMap ℂ (fraction_ring_of_integral_domain g) (root_of_unity_exponential M) := by
  rw [root_class_in_adjoined_subalgebra, quotient_ker_lift_eval_eq, aeval_X]
  exact P.root_of_unity_bounded_cover

private theorem root_is_root_of_unity : ∃ N : ℕ, 0 < N ∧ root_of_unity_exponential M ^ N = 1 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exact ⟨1, one_pos, by simp [root_of_unity_exponential]⟩
  · refine ⟨8 * M ^ 2, by positivity, ?_⟩
    have h := (Complex.isPrimitiveRoot_exp (8 * M ^ 2) (by positivity)).pow_eq_one
    rw [root_of_unity_exponential]
    push_cast at h
    exact h

private theorem root_is_integral_over_int : IsIntegral ℤ (P.root_class_in_adjoined_subalgebra : P.ratio_in_torus) := by
  obtain ⟨N, hN, hζ⟩ := root_is_root_of_unity (M := M)
  have h : (P.root_class_in_adjoined_subalgebra : P.ratio_in_torus) ^ N = 1 :=
    P.quotient_ker_lift_injective (by rw [map_pow, lifted_root_maps_to_algebra_map, ← map_pow, hζ, map_one, map_one])
  refine ⟨Polynomial.X ^ N - Polynomial.C 1, Polynomial.monic_X_pow_sub_C 1 hN.ne', ?_⟩
  simp [h]

private theorem adjoined_subalgebra_is_integral : Algebra.IsIntegral ℤ P.root_adjoined_subalgebra :=
  Algebra.IsIntegral.adjoin fun x hx => by
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact P.root_is_integral_over_int

private theorem ring_hom_to_complex_is_injective (φ : P.root_adjoined_subalgebra →+* ℂ) : Function.Injective φ := by
  have := P.adjoined_subalgebra_is_integral
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra ha0
  obtain ⟨r, hr, c, hc⟩ := (Algebra.IsIntegral.isIntegral (R := ℤ) a).isAlgebraic.exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero ha0)
  apply hr
  have h := congrArg φ hc
  rw [map_mul, ha, zero_mul, eq_intCast, map_intCast] at h
  exact_mod_cast h

private theorem exists_ring_hom_to_complex_satisfying_condition : ∃ ψ : P.root_adjoined_subalgebra →+* ℂ,
    ∀ a, algebraMap ℂ (fraction_ring_of_integral_domain g) (ψ a) = P.quotient_ker_lift (a : P.ratio_in_torus) := by
  let j := algebraMap ℂ (fraction_ring_of_integral_domain g)
  have hj : Function.Injective j := j.injective
  have hmem : ∀ a : P.root_adjoined_subalgebra, P.quotient_ker_lift (a : P.ratio_in_torus) ∈ j.range := by
    rintro ⟨a, ha⟩
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨root_of_unity_exponential M, (P.lifted_root_maps_to_algebra_map).symm⟩
    | algebraMap n => exact ⟨n, by simp⟩
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  let e := RingEquiv.ofLeftInverse (Function.leftInverse_invFun hj)
  refine ⟨e.symm.toRingHom.comp
    (((P.quotient_ker_lift : P.ratio_in_torus →+* fraction_ring_of_integral_domain g).comp P.root_adjoined_subalgebra.val.toRingHom).codRestrict j.range hmem),
    fun a => ?_⟩
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
  rw [RingEquiv.ofLeftInverse_symm_apply]
  exact Function.invFun_eq (hmem a)


private theorem ring_hom_to_complex_with_condition_implies_letI (log_height_rational_bound : linear_independence_preservation_gaussian_theta_transformations_3 g M) (ψ : P.root_adjoined_subalgebra →+* ℂ)
    (hψ : ∀ a, algebraMap ℂ (fraction_ring_of_integral_domain g) (ψ a) = P.quotient_ker_lift (a : P.ratio_in_torus)) :
    letI := ψ.toAlgebra; IsDomain (ℂ ⊗[P.root_adjoined_subalgebra] P.ratio_in_torus) := by
  have h_psi_injective_2 : Function.Injective ψ := fun a b h =>
    Subtype.ext (P.quotient_ker_lift_injective (by rw [← hψ, ← hψ, h]))
  refine transfer_linear_independence_to_complex ψ h_psi_injective_2 (P.quotient_ker_lift : P.ratio_in_torus →+* fraction_ring_of_integral_domain g) P.quotient_ker_lift_injective
    hψ (cyclotomic_subfield_closure g M) P.quotient_ker_lift_range_in_module (IntermediateField.adjoin ℚ {root_of_unity_exponential M}) ?_
    (fun v boolean_component_weight hli => linear_independent_over_complex log_height_rational_bound v boolean_component_weight hli)
  let E : IntermediateField ℚ ℂ :=
    Subfield.toIntermediateField (IsFractionRing.lift (K := FractionRing P.root_adjoined_subalgebra) h_psi_injective_2).fieldRange
      fun q => by rw [eq_ratCast]; exact SubfieldClass.ratCast_mem _ q
  have hζ : root_of_unity_exponential M ∈ E := by
    refine ⟨algebraMap P.root_adjoined_subalgebra (FractionRing P.root_adjoined_subalgebra) P.root_class_in_adjoined_subalgebra, ?_⟩
    rw [IsFractionRing.lift_algebraMap]
    apply (algebraMap ℂ (fraction_ring_of_integral_domain g)).injective
    rw [hψ, lifted_root_maps_to_algebra_map]
  intro c hc
  exact IntermediateField.adjoin_simple_le_iff.2 hζ hc

end structure_weighted_generators

theorem structure_weighted_generators.ring_hom_to_complex_implies_letI_public (log_height_rational_bound : linear_independence_preservation_gaussian_theta_transformations_3 g M) (P : structure_weighted_generators g M)
    (φ : P.root_adjoined_subalgebra →+* ℂ) : letI := φ.toAlgebra; IsDomain (ℂ ⊗[P.root_adjoined_subalgebra] P.ratio_in_torus) := by
  obtain ⟨ψ, hψ⟩ := P.exists_ring_hom_to_complex_satisfying_condition
  have h_log_height_5 := P.ring_hom_to_complex_with_condition_implies_letI log_height_rational_bound ψ hψ
  have : Countable P.ratio_in_torus := Ideal.Quotient.mk_surjective.countable
  have hc : Cardinal.aleph0 < Cardinal.mk ℂ := by
    rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum
  obtain ⟨e⟩ := alg_closed_fields_same_cardinality_isomorphic (A := P.root_adjoined_subalgebra) (L := ℂ) (L' := ℂ)
    (iL := φ.toAlgebra) (alg_algebra := ψ.toAlgebra)
    (fL := by let := φ.toAlgebra; exact (faithfulSMul_iff_algebraMap_injective _ _).2 (P.ring_hom_to_complex_is_injective φ))
    (fL' := by let := ψ.toAlgebra; exact (faithfulSMul_iff_algebraMap_injective _ _).2 (P.ring_hom_to_complex_is_injective ψ))
    hc rfl
  exact tensor_domain_transfer (iC := φ.toAlgebra) (h_alg_c := ψ.toAlgebra) e

end bounded_height_framework.gaussian_theta_transformations
