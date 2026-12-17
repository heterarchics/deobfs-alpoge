module
public import Proofs.bounded_transcendence_setup
public import Proofs.derivation_lift_adjoin

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.transitive_chain_implication
open MvPolynomial

variable (S : number_field_setup) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
  (K : IntermediateField S.E Ω)

private theorem aeval_coercion_compat {ξ : Fin (S.r + 1) → Ω} (h2_applied_2 : ∀ l, ξ l ∈ K) (p : MvPolynomial (Fin (S.r + 1)) S.k) :
    ((aeval (fun l => (⟨ξ l, h2_applied_2 l⟩ : K)) p : K) : Ω) = aeval ξ p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C]
    rfl
  | add p q hp hq => simp only [map_add, IntermediateField.coe_add, hp, hq]
  | mul_X p l hp => simp only [map_mul, aeval_X, IntermediateField.coe_mul, hp]

private theorem module_end_int_poly_commute {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]
    (g : K →ₐ[S.E] M) (x : Fin (S.r + 1) → K) (p : MvPolynomial (Fin (S.r + 1)) S.k) :
    g (aeval x p) = aeval (fun l => g (x l)) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C, IsScalarTower.algebraMap_apply S.k S.E K, g.commutes,
      ← IsScalarTower.algebraMap_apply]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p l hp => simp only [map_mul, aeval_X, hp]

private theorem algebra_map_preserves_order {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]
    (g : K →ₐ[S.E] M) {o : Fin (S.r + 1)} {x : Fin (S.r + 1) → K} (hx : S.ω.base_point_condition o x) :
    S.ω.base_point_condition o fun l => g (x l) :=
  ⟨hx.1, show g (x o) = 1 by rw [hx.2.1, map_one], fun i => by rw [← module_end_int_poly_commute S K g x, hx.2.2 i, map_zero]⟩

private def submodule_x {p : ℕ} (lam : Fin p → Fin S.ω.g → S.E) (o : Fin (S.r + 1)) (x : Fin (S.r + 1) → K) (i : Fin p) :
    KaehlerDifferential S.E K :=
  ∑ a, ∑ l, (algebraMap S.E K (lam i a) * aeval x (S.ω.c a o l)) • KaehlerDifferential.D S.E K (x l)

private theorem kaehler_differential_linear_map_expansion {N : Type} [AddCommGroup N] [Module K N] (L : KaehlerDifferential S.E K →ₗ[K] N)
    {p : ℕ} (lam : Fin p → Fin S.ω.g → S.E) (o : Fin (S.r + 1)) (x : Fin (S.r + 1) → K) (i : Fin p) :
    L (submodule_x S K lam o x i) = ∑ a, ∑ l, (algebraMap S.E K (lam i a) * aeval x (S.ω.c a o l)) •
      L (KaehlerDifferential.D S.E K (x l)) := by
  simp only [submodule_x, map_sum, map_smul]

private theorem derivation_sum_identity_galois_descent_and_iterated_approximation_2 {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]
    (g : K →ₐ[S.E] M) {o : Fin (S.r + 1)} {x : Fin (S.r + 1) → K} (hx : S.ω.base_point_condition o x) {Q : S.G.pointed_stalk_hom M}
    (hQ : Q.compatibility_condition_extension_data_boundedness fun l => g (x l)) (D : Derivation S.E M M) {p : ℕ} (lam : Fin p → Fin S.ω.g → S.E) (i : Fin p) :
    ∑ a, lam i a • S.derivation_component D Q a =
      ∑ a, ∑ l, g (algebraMap S.E K (lam i a) * aeval x (S.ω.c a o l)) * D (g (x l)) := by
  simp only [transcendence_derivation_height.adjoin_derivation_lift.p_omega_derivation_identity S hQ (algebra_map_preserves_order S K g hx) D, gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence,
    Algebra.smul_def, Finset.mul_sum, map_mul, AlgHom.commutes, module_end_int_poly_commute S K g, mul_assoc]

theorem derivation_vanishing_transfer (S : number_field_setup) {Ω Ω' : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] [Field Ω'] [Algebra S.k Ω'] [Algebra S.E Ω'] [IsScalarTower S.k S.E Ω']
    (K : IntermediateField S.E Ω) (f : K →ₐ[S.E] Ω') {P : S.G.pointed_stalk_hom Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    (hP : P.compatibility_condition_extension_data_boundedness ξ) (ho : S.ω.base_point_condition o ξ) (h2_applied_2 : ∀ l, ξ l ∈ K) {p : ℕ}
    (lam : Fin p → Fin S.ω.g → S.E) (z : K)
    (h_forall_b_y : ∀ D : Derivation S.E Ω Ω, (∀ i, ∑ a, lam i a • S.derivation_component D P a = 0) → D z = 0)
    {P' : S.G.pointed_stalk_hom Ω'} (hP' : P'.compatibility_condition_extension_data_boundedness fun l => f ⟨ξ l, h2_applied_2 l⟩) (D : Derivation S.E Ω' Ω')
    (hD : ∀ i, ∑ a, lam i a • S.derivation_component D P' a = 0) : D (f z) = 0 := by
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  set x : Fin (S.r + 1) → K := fun l => ⟨ξ l, h2_applied_2 l⟩
  have hxc : S.ω.base_point_condition o x :=
    ⟨ho.1, Subtype.ext ho.2.1, fun i => Subtype.ext ((aeval_coercion_compat S K h2_applied_2 (S.ρ i)).trans (ho.2.2 i))⟩
  have hmem : KaehlerDifferential.D S.E K z ∈ Submodule.span K (Set.range (submodule_x S K lam o x)) := by
    by_contra hz
    obtain ⟨ℓ, log_deriv_identity, hℓ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hz inferInstance
    have ell_is_zero : ∀ i, ℓ (submodule_x S K lam o x i) = 0 := fun i => by
      have h := Submodule.mem_map_of_mem (f := ℓ) (Submodule.subset_span ⟨i, rfl⟩ :
        submodule_x S K lam o x i ∈ Submodule.span K (Set.range (submodule_x S K lam o x)))
      rwa [hℓ, Submodule.mem_bot] at h
    obtain ⟨formal_derivative_coefficientwise, rep_zero_witness⟩ := derivation_extension_and_kernel_structure.lift_derivation_to_base (E := S.E) (C := K) (K := Ω)
      ((Algebra.linearMap K Ω).compDer (ℓ.compDer (KaehlerDifferential.D S.E K)))
    have boolean_component_weight : ∀ y : K, formal_derivative_coefficientwise (y : Ω) = algebraMap K Ω (ℓ (KaehlerDifferential.D S.E K y)) := fun y => rep_zero_witness y
    apply log_deriv_identity
    apply (algebraMap K Ω).injective
    rw [map_zero, ← boolean_component_weight]
    refine h_forall_b_y formal_derivative_coefficientwise fun i => ?_
    rw [derivation_sum_identity_galois_descent_and_iterated_approximation_2 S K K.val hxc hP formal_derivative_coefficientwise lam i, ← map_zero (algebraMap K Ω), ← ell_is_zero i, kaehler_differential_linear_map_expansion]
    simp only [map_sum, map_mul, smul_eq_mul]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => by rw [← boolean_component_weight]; rfl
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hmem
  let _ : Algebra K Ω' := f.toRingHom.toAlgebra
  have : IsScalarTower S.E K Ω' := IsScalarTower.of_algebraMap_eq fun e => (f.commutes e).symm
  have hL : ∀ y : K, (D.compAlgebraMap K).liftKaehlerDifferential (KaehlerDifferential.D S.E K y) = D (f y) :=
    fun y => (D.compAlgebraMap K).liftKaehlerDifferential_comp_D y
  rw [← hL, ← hc, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul, kaehler_differential_linear_map_expansion]
  have h := derivation_sum_identity_galois_descent_and_iterated_approximation_2 S K f hxc hP' D lam i
  rw [hD i] at h
  simp only [hL]
  exact (congrArg (c i • ·) h.symm).trans (smul_zero _)

end valuation_height_bounds_4.derivation_height_main.transitive_chain_implication
