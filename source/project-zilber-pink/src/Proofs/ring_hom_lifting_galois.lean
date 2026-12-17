import Proofs.p_adic_ring_extension
import Proofs.valuation_subring_galois_descent
import Proofs.galois_descent_etale
import Proofs.complex_automorphism_extension

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integral_extension_automorphism.structure_block_decomposition
open IsLocalRing TensorProduct almost_complex_lattice_automorphic.cell_lifting_data.T NumberField Function

theorem inj (R : Type) {D E : Type} [CommRing R] [CommRing D] [IsDomain D] [CommRing E] [Algebra R D] (al : ∀ d : D, IsAlgebraic R d)
    (f : D →+* E) (h : ∀ r, f (algebraMap R D r) = 0 → r = 0) : Injective f :=
  (injective_iff_map_eq_zero f).2 fun d u => by_contra fun n => by
    obtain ⟨r, height_zero_real, c, e⟩ := (al d).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero n)
    exact height_zero_real (h r (by rw [e, map_mul, u, zero_mul]))

variable (V : ValuationSubring ℂ)
theorem affine_set {D : Type} [CommRing D] [IsDomain D] [Algebra V D] [FaithfulSMul V D] [a : Algebra.IsAlgebraic V D]
    (χ : D →+* ResidueField V) (c : ∀ v, χ (algebraMap V _ v) = residue V v) : Surjective (algebraMap V D) := fun d => by
  let ι : D →ₐ[V] ℂ := IsAlgClosed.lift
  have i : Injective ι := inj V a.1 ι.toRingHom fun v u => Subtype.ext ((ι.commutes v).symm.trans u)
  by_cases m : ι d ∈ V
  · exact ⟨⟨_, m⟩, i (ι.commutes _)⟩
  let u : V := ⟨_, (V.mem_or_inv_mem _).resolve_left m⟩
  have e : algebraMap V _ u * d = 1 := i (by
    rw [map_mul, ι.commutes, map_one]; exact inv_mul_cancel₀ fun z => m (z ▸ zero_mem V))
  obtain ⟨v, w⟩ := ((residue_ne_zero_iff_isUnit u).1 (left_ne_zero_of_mul_eq_one (b := χ d) (by
    rw [← c, ← map_mul, e, map_one]))).exists_left_inv
  exact ⟨v, by rw [← one_mul d, ← map_one (algebraMap V _), ← w, map_mul, mul_assoc, e, mul_one]⟩
theorem h_mu_property {A S : Type} [CommRing A] [CommRing S] [Algebra A S] [Module.Flat A S] (al : ∀ s : S, IsAlgebraic ℤ s) (ε : A →+* V)
    (x : S →+* ResidueField V) (h : x.comp (algebraMap A S) = (residue V).comp ε) :
    ∃ y : S →+* V, y.comp (algebraMap A S) = ε ∧ (residue V).comp y = x := by
  let := ε.toAlgebra
  let χ : V ⊗[A] S →ₐ[V] ResidueField V :=
    Algebra.TensorProduct.lift (Algebra.ofId _ _) ⟨x, fun a => RingHom.congr_fun h a⟩ fun _ _ => .all _ _
  have := RingHom.ker_isPrime χ
  obtain ⟨P, l, _, o⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := ⊥) (q := (RingHom.ker χ).under V) (RingHom.ker χ) bot_le
  have j : Injective (algebraMap V ((V ⊗[A] S) ⧸ P)) := (injective_iff_map_eq_zero _).2 fun a u => by
    have : a ∈ P.under V := (Ideal.Quotient.eq_zero_iff_mem (I := P)).1 u
    rwa [← o.over] at this
  have := (faithfulSMul_iff_algebraMap_injective _ _).2 j
  let r : S →+* (V ⊗[A] S) ⧸ P := (Ideal.Quotient.mk P).comp (Algebra.TensorProduct.includeRight (R := A)).toRingHom
  have a : Algebra.IsAlgebraic V ((V ⊗[A] S) ⧸ P) := ⟨fun d => by
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective d
    induction t with
    | add a b u v => rw [map_add]; exact u.add v
    | tmul v s =>
      rw [show v ⊗ₜ[A] s = algebraMap V _ v * (1 ⊗ₜ s) by simp, map_mul]
      exact (isAlgebraic_algebraMap v).mul (((al s).algHom r.toIntAlgHom).extendScalars Int.cast_injective)⟩
  let χ' := Ideal.Quotient.lift P χ.toRingHom l
  have c : ∀ v, χ' (algebraMap V _ v) = residue V v := χ.commutes
  have s := affine_set V χ' c
  let e := RingEquiv.ofBijective _ ⟨j, s⟩
  refine ⟨e.symm.toRingHom.comp r, RingHom.ext fun b => e.symm_apply_eq.2 ?_, RingHom.ext fun b => ?_⟩
  · exact congrArg (Ideal.Quotient.mk P) ((Algebra.TensorProduct.includeRight (R := A) (A := V) (B := S)).commutes b)
  · refine (c _).symm.trans ((congrArg χ' (e.apply_symm_apply _)).trans ?_)
    show χ (1 ⊗ₜ b) = _
    simp [χ]; rfl

theorem map_int_to_rat {x : ℂ} : IsAlgebraic ℤ x ↔ IsAlgebraic ℚ x := IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ
theorem ex {A : Type} [CommRing A] [IsDedekindDomain A] (i : A →+* V) (j : Injective i) (al : ∀ a, IsAlgebraic ℚ (i a : ℂ))
    (ε : A →+* V) (F : ResidueField V →+* ResidueField V) (h : ∀ a, F (residue V (i a)) = residue V (ε a)) :
    ∃ σ : ℂ ≃+* ℂ, (∀ a, σ (i a) = ε a) ∧
      ∀ x : V, IsAlgebraic ℚ (x : ℂ) → ∃ y : V, (y : ℂ) = σ x ∧ residue V y = F (residue V x) := by
  let U := V.comap (algebraMap algebraic_closure_Q_in_C ℂ)
  let u : U →+* ℂ := (algebraMap algebraic_closure_Q_in_C ℂ).comp U.subtype
  let i' : A →+* U := ((V.subtype.comp i).codRestrict algebraic_closure_Q_in_C fun a => mem_algebraicClosure_iff.2 (al a)).codRestrict U fun a => (i a).2
  let := i'.toAlgebra
  have : FaithfulSMul A U := (faithfulSMul_iff_algebraMap_injective _ _).2 fun a b e => j (Subtype.ext (congrArg u e))
  have a : ∀ s : U, IsAlgebraic ℤ s := fun s => (isAlgebraic_algHom_iff u.toIntAlgHom
    (Subtype.val_injective.comp Subtype.val_injective)).1 (map_int_to_rat.2 (mem_algebraicClosure_iff.1 s.1.2))
  obtain ⟨y, one_le_y_x, y2⟩ := h_mu_property V a ε (F.comp ((residue V).comp (u.codRestrict V fun a => a.2))) (RingHom.ext h)
  have k : Injective (V.subtype.comp y) := inj ℤ a _ fun r e => by simpa using e
  obtain ⟨σ, s⟩ := (matrix_quadratic_form_bounds.F.countable_subfield_automorphism_extension_main algebraic_closure_Q_in_C.toSubfield ((Algebraic.countable ℚ ℂ).mono
    fun x e => mem_algebraicClosure_iff.1 e)).1 (IsFractionRing.lift (K := algebraic_closure_Q_in_C) k)
  have t : ∀ b : U, σ (u b) = y b := fun b => (s b.1).trans (IsFractionRing.lift_algebraMap (K := algebraic_closure_Q_in_C) k b)
  exact ⟨σ, fun b => (t (i' b)).trans (congrArg _ (RingHom.congr_fun one_le_y_x b)), fun x e =>
    ⟨y ⟨⟨x, mem_algebraicClosure_iff.2 e⟩, x.2⟩, (t _).symm, RingHom.congr_fun y2 _⟩⟩

theorem lift_zmod_equidistribution_approximation {a b : V} : residue V a = residue V b ↔ V.valuation ((a : ℂ) - b) < 1 := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, V.valuation_lt_one_iff]; rfl
theorem col_dot_symm {σ : ℂ ≃+* ℂ} (h : ∀ x ∈ V, IsAlgebraic ℚ x → σ x ∈ V ∧ (V.valuation x < 1 → V.valuation (σ x) < 1)) : direct_sum_decomposition V σ :=
  fun x a => ⟨fun u => by_contra fun n => by
    rcases (normed_field_ideal_divisibility V).1 ((h _ ((V.mem_or_inv_mem x).resolve_left n) a.inv).2 ((normed_field_ideal_divisibility V).2 (.inr (by rwa [inv_inv])))) with e | e
    · exact n (by rw [show x = 0 by simpa using e]; exact zero_mem V)
    · exact e (by simpa using u), fun u => (h x u a).1⟩
theorem implies_galois_valuation_lifting {σ : ℂ ≃+* ℂ} (h : monotone_predicate_le V σ) : direct_sum_decomposition V σ := col_dot_symm V fun x u a => by
  rw [← sub_add_cancel (σ x) x]
  exact ⟨add_mem ((V.valuation_le_one_iff _).1 (h x u a).le) u, fun e => V.valuation.map_add_lt (h x u a) e⟩
theorem symm_galois_valuation_lifting {σ : ℂ ≃+* ℂ} (h : monotone_predicate_le V σ) : monotone_predicate_le V σ.symm := fun x u a => by
  have b : IsAlgebraic ℚ (σ.symm x) := a.algHom σ.symm.toRingHom.toRatAlgHom
  have := h _ ((implies_galois_valuation_lifting V h _ b).1 (by simpa using u)) b
  rwa [σ.apply_symm_apply, V.valuation.map_sub_swap] at this

theorem den {a : ℂ} (u : a ∈ V) (h : IsAlgebraic ℚ a) :
    ∃ s, (∀ K : Subfield ℂ, a ∈ K → s ∈ K) ∧ ¬ V.valuation s < 1 ∧ IsIntegral ℤ s ∧ IsIntegral ℤ (s * a) := by
  obtain ⟨f, f_i_nonzero, e⟩ := map_int_to_rat.2 h
  have e' := Polynomial.aeval_primPart_eq_zero f_i_nonzero e
  rw [Polynomial.aeval_eq_sum_range] at e'
  have b : ∀ (O : ValuationSubring ℂ), ∀ a ∈ (⊥ : Subring ℂ), a ∈ O := fun O => bot_le (a := O.toSubring)
  obtain ⟨s, s1, s2, cancellation_mod_three, existence_bound_nat_param⟩ := unit_avoidance_subset V ⊥ (b V) u _ (fun i => (f.primPart.coeff i : ℂ)) (fun i => intCast_mem _ _)
    (by simpa only [zsmul_eq_mul] using e') (by_contra fun n => by
      obtain ⟨P, i, k⟩ := sequence_term (Int.castRingHom ℂ) V fun a => intCast_mem V a
      obtain ⟨r, rfl⟩ := (IsPrincipalIdealRing.principal P).principal
      refine i.ne_top (Ideal.span_singleton_eq_top.2 (f.isPrimitive_primPart r ((Polynomial.C_dvd_iff_dvd_coeff _ _).2 fun m => ?_)))
      by_cases c : m < f.primPart.natDegree + 1
      · exact Ideal.mem_span_singleton.1 ((k _).2 (by_contra fun z => n ⟨m, c, (unit_mul_mem_iff V (intCast_mem V _)).2 z⟩))
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; exact dvd_zero r)
  exact ⟨s, fun K k => Subring.closure_le (t := K.toSubring).2 (Set.insert_subset k (bot_le (a := K.toSubring))) s1, s2.not_lt,
    integral_criterion_via_valuation_subrings_valuation_galois_descent fun O _ => integral_element_in_valuation_subring_valuation_galois_descent cancellation_mod_three O fun a => b O _ a.2, integral_criterion_via_valuation_subrings_valuation_galois_descent fun O _ => integral_element_in_valuation_subring_valuation_galois_descent existence_bound_nat_param O fun a => b O _ a.2⟩

def of_lb_and : Subfield ℂ := ⨅ σ : {σ // monotone_predicate_le V σ}, RingHom.eqLocusField σ.1.toRingHom (RingHom.id ℂ)
theorem stabilizer_membership {a : ℂ} : a ∈ of_lb_and V ↔ ∀ σ, monotone_predicate_le V σ → σ a = a := Subfield.mem_iInf.trans Subtype.forall
def gamma_bound_to_self_bound (K : IntermediateField ℚ ℂ) : 𝓞 K →+* ℂ := (algebraMap K ℂ).comp (algebraMap (𝓞 K) K)
theorem integers_map_is_integral (K : IntermediateField ℚ ℂ) (a : 𝓞 K) : IsIntegral ℤ (gamma_bound_to_self_bound K a) := map_isIntegral_int (algebraMap K ℂ) a.2
theorem integers_map_injective (K : IntermediateField ℚ ℂ) : Injective (gamma_bound_to_self_bound K) := Subtype.val_injective.comp Subtype.val_injective
theorem integral_element_in_image_galois_valuation_lifting (K : IntermediateField ℚ ℂ) {a : ℂ} (u : a ∈ K) (h : IsIntegral ℤ a) : ∃ b, gamma_bound_to_self_bound K b = a :=
  ⟨⟨⟨a, u⟩, (isIntegral_algHom_iff (algebraMap K ℂ).toIntAlgHom Subtype.val_injective).1 h⟩, rfl⟩
def matrix_compatibility_under_map (K : IntermediateField ℚ ℂ) : 𝓞 K →+* V := (gamma_bound_to_self_bound K).codRestrict V fun a => integral_element_in_valuation_subring_valuation_galois_descent (integers_map_is_integral K a) V fun a => intCast_mem V a
theorem maximal_ideal_comap_valuation_lt_one (K : IntermediateField ℚ ℂ) {a : 𝓞 K} : a ∈ (maximalIdeal V).comap (matrix_compatibility_under_map V K) ↔ V.valuation (gamma_bound_to_self_bound K a) < 1 :=
  V.valuation_lt_one_iff _

variable {p : ℕ} (hp : p.Prime) (boolean_component_weight : V.valuation p < 1)
include hp boolean_component_weight
theorem span_p_equals_under_integers (K : IntermediateField ℚ ℂ) : Ideal.span {(p : ℤ)} = ((maximalIdeal V).comap (matrix_compatibility_under_map V K)).under ℤ :=
  (PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 hp).irreducible).eq_of_le
    (Ideal.IsPrime.ne_top inferInstance) ((Ideal.span_singleton_le_iff_mem _).2 ((maximal_ideal_comap_valuation_lt_one V K).2 (by simpa using boolean_component_weight)))
theorem div_p_in_V {a : ℂ} (h : IsAlgebraic ℚ a) (u : V.valuation a < 1) (f : a ∈ of_lb_and V) : a / p ∈ V := by
  obtain ⟨s, s1, s2, cancellation_mod_three, existence_bound_nat_param⟩ := den V ((V.valuation_le_one_iff _).1 u.le) h
  let K := IntermediateField.adjoin ℚ ((minpoly ℚ a).rootSet ℂ)
  have := IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits ((minpoly ℚ a).map (algebraMap ℚ ℂ)))
  have : FiniteDimensional ℚ K := Polynomial.IsSplittingField.finiteDimensional K (minpoly ℚ a)
  have : Normal ℚ K := .of_isSplittingField (minpoly ℚ a)
  have : IsGalois ℚ K := ⟨⟩
  have : NumberField K := ⟨⟩
  have k : a ∈ K := IntermediateField.subset_adjoin _ _
    (Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero h.isIntegral, minpoly.aeval _ _⟩)
  obtain ⟨z, e⟩ := integral_element_in_image_galois_valuation_lifting K (mul_mem (s1 K.toSubfield k) k) existence_bound_nat_param
  obtain ⟨t, t1, t2⟩ := p_adic_norm_bound (G := K ≃ₐ[ℚ] K) (A := ℤ) ((maximalIdeal V).comap (matrix_compatibility_under_map V K)) (z := z) ((maximal_ideal_comap_valuation_lt_one V K).2 (by
      rw [e, map_mul]
      exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (integral_element_in_valuation_subring_valuation_galois_descent cancellation_mod_three V fun a => intCast_mem V a))).trans_lt u))
    fun g c => by
      obtain ⟨σ, σ1, σ2⟩ := ex V (matrix_compatibility_under_map V K) (fun a b e => integers_map_injective K (congrArg V.subtype e)) (fun a => map_int_to_rat.1 (integers_map_is_integral K a).isAlgebraic)
        ((matrix_compatibility_under_map V K).comp (MulSemiringAction.toRingHom _ _ g)) (RingHom.id _) fun b => ((lift_zmod_equidistribution_approximation V).2 (by
          have := (maximal_ideal_comap_valuation_lt_one V K).1 (c b); rwa [map_sub] at this)).symm
      refine integers_map_injective K ((σ1 z).symm.trans ((stabilizer_membership V).1 (show gamma_bound_to_self_bound K z ∈ _ from e ▸ mul_mem (s1 _ f) f) σ fun x m n => ?_))
      obtain ⟨y, one_le_y_x, y2⟩ := σ2 ⟨x, m⟩ n
      exact one_le_y_x ▸ (lift_zmod_equidistribution_approximation V).1 y2
  rw [← span_p_equals_under_integers V hp boolean_component_weight K, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at t2
  obtain ⟨b, q⟩ := t2
  have q' := congrArg (gamma_bound_to_self_bound K) q
  simp only [map_mul, map_natCast, e] at q'
  rw [maximal_ideal_comap_valuation_lt_one] at t1
  have n : ∀ c : ℂ, ¬ V.valuation c < 1 → c ≠ 0 := fun c m z => m (by simp [z])
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  convert mul_mem (mul_mem (inv_mem' V t1) (inv_mem' V s2)) (matrix_compatibility_under_map V K b).2 using 1
  show _ = _ * gamma_bound_to_self_bound K b
  have := n _ t1
  have := n _ s2
  field_simp
  linear_combination q'

theorem one_2 {a : ℂ} (u : a ∈ V) (h : IsAlgebraic ℚ a) (f : ∀ σ, direct_sum_decomposition V σ → σ a = a) : ∃ z : ℤ, (a - z) / p ∈ V := by
  have := Fact.mk hp
  have : CharP (ResidueField V) p := (CharP.charP_iff_prime_eq_zero hp).2 (by
    rw [← map_natCast (residue V), residue_eq_zero_iff, V.valuation_lt_one_iff]; exact boolean_component_weight)
  obtain ⟨σ, -, s⟩ := ex V (Int.castRingHom V) Int.cast_injective (fun a => isAlgebraic_intCast a) (Int.castRingHom V)
    (frobenius _ p) fun a => by simp
  obtain ⟨y, one_le_y_x, y2⟩ := s ⟨a, u⟩ h
  obtain rfl : y = ⟨a, u⟩ := Subtype.ext (one_le_y_x.trans (f σ (col_dot_symm V fun x m n => by
    obtain ⟨y, one_le_y_x, y2⟩ := s ⟨x, m⟩ n
    refine one_le_y_x ▸ ⟨y.2, fun e => ?_⟩
    rw [← V.valuation_lt_one_iff, ← residue_eq_zero_iff, y2,
      (residue_eq_zero_iff _).2 ((V.valuation_lt_one_iff ⟨x, m⟩).2 e), map_zero])))
  obtain ⟨z, e⟩ := (mem_bot_iff_intCast p _).1 ((Subfield.mem_bot_iff_pow_eq_self _ p).2 y2.symm)
  exact ⟨z, div_p_in_V V hp boolean_component_weight (h.sub (isAlgebraic_intCast z)) ((lift_zmod_equidistribution_approximation V (a := ⟨a, u⟩) (b := z)).1 (by rw [← e, map_intCast]))
    (sub_mem ((stabilizer_membership V).2 fun τ t => f τ (implies_galois_valuation_lifting V t)) (intCast_mem _ z))⟩

theorem four_R_le_A1R (E : Finset ℂ) (h : ∀ a ∈ E, IsAlgebraic ℚ a) : ∃ q : ℕ, q.Coprime p ∧ ∀ σ, direct_sum_decomposition V σ →
    (∀ ω, ω ^ q = 1 → σ ω = ω) → ∃ τ, monotone_predicate_le V τ ∧ ∀ a ∈ E, τ a = σ a := by
  let K := IntermediateField.adjoin ℚ (E : Set ℂ)
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin fun a u => (h a u).isIntegral
  have : NumberField K := ⟨⟩
  have map_int_poly_to_rat := @maximal_ideal_comap_valuation_lt_one V K
  have : ((maximalIdeal V).comap (matrix_compatibility_under_map V K)).IsPrime := inferInstance
  generalize (maximalIdeal V).comap (matrix_compatibility_under_map V K) = q at *
  have of_symm_c : (p : 𝓞 K) ∈ q := map_int_poly_to_rat.2 (by simpa using boolean_component_weight)
  have := Ideal.finiteQuotientOfFreeOfNeBot q fun z => hp.ne_zero (by simpa [z] using of_symm_c)
  have := Fintype.ofFinite (𝓞 K ⧸ q)
  let := (Finite.isField_of_domain (𝓞 K ⧸ q)).toField
  have c : 0 < Fintype.card (𝓞 K ⧸ q) - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have al := fun a => map_int_to_rat.1 (integers_map_is_integral K a).isAlgebraic
  refine ⟨Fintype.card (𝓞 K ⧸ q) - 1, (hp.coprime_iff_not_dvd.2 fun e => ?_).symm, fun σ d f => ?_⟩
  · obtain ⟨r, e⟩ := e
    have := congrArg (Nat.cast : ℕ → 𝓞 K ⧸ q) e
    rw [Nat.cast_pred Fintype.card_pos, Nat.cast_card_eq_zero, Nat.cast_mul, ← map_natCast (Ideal.Quotient.mk q) p,
      Ideal.Quotient.eq_zero_iff_mem.2 of_symm_c] at this
    simp at this
  obtain ⟨τ, t1, t2⟩ := ex V (matrix_compatibility_under_map V K) (fun a b e => integers_map_injective K (congrArg V.subtype e)) al
    ((σ.toRingHom.comp (gamma_bound_to_self_bound K)).codRestrict V fun a => (d _ (al a)).2 (matrix_compatibility_under_map V K a).2) (RingHom.id _) fun b => by
      obtain ⟨ω, a, w, l⟩ : ∃ ω, IsAlgebraic ℚ ω ∧ σ ω = ω ∧ V.valuation (gamma_bound_to_self_bound K b - ω) < 1 := by
        by_cases u : b ∈ q
        · exact ⟨0, isAlgebraic_zero, map_zero σ, by simpa using map_int_poly_to_rat.1 u⟩
        have := map_int_poly_to_rat.1 (Ideal.Quotient.eq.1 (((map_pow _ _ _).trans (FiniteField.pow_card_sub_one_eq_one _
          (mt Ideal.Quotient.eq_zero_iff_mem.1 u))).trans (map_one (Ideal.Quotient.mk q)).symm))
        rw [map_sub, map_pow, map_one, ← one_pow (M := ℂ) (Fintype.card (𝓞 K ⧸ q) - 1),
          (Complex.isPrimitiveRoot_exp _ c.ne').pow_sub_pow_eq_prod_sub_mul _ _ c, map_prod] at this
        by_contra n
        refine this.not_ge (Finset.one_le_prod' fun ω o => not_lt.1 fun l => ?_)
        have o' := (Polynomial.mem_nthRootsFinset c 1).1 o
        exact n ⟨ω, .of_pow c (o' ▸ isAlgebraic_one), f ω o', by simpa using l⟩
      have l' : V.valuation (σ (gamma_bound_to_self_bound K b - ω)) < 1 := (normed_field_ideal_divisibility V).2 (((normed_field_ideal_divisibility V).1 l).imp (fun z => by rw [z, map_zero])
        fun z y => z ((d _ ((al b).sub a).inv).1 (by rwa [map_inv₀])))
      rw [map_sub, w] at l'
      have := V.valuation.map_sub_lt l l'
      rw [sub_sub_sub_cancel_right] at this
      exact (lift_zmod_equidistribution_approximation V).2 this
  refine ⟨τ, fun x m n => ?_, fun a u => RingHom.congr_fun (IsFractionRing.ringHom_ext (A := 𝓞 K)
    (f1 := τ.toRingHom.comp (algebraMap K ℂ)) (f2 := σ.toRingHom.comp (algebraMap K ℂ)) t1) ⟨a, IntermediateField.subset_adjoin _ _ u⟩⟩
  obtain ⟨y, one_le_y_x, y2⟩ := t2 ⟨x, m⟩ n
  exact one_le_y_x ▸ (lift_zmod_equidistribution_approximation V).1 y2

theorem scaled_cardinality (E : Finset ℂ) (h' : ∀ a ∈ E, IsAlgebraic ℚ a) (h : ∀ a ∈ E, a ∈ V ∧ ∀ σ, monotone_predicate_le V σ → σ a = a) : ∃ W : Subring ℂ,
    (Int.castRingHom W).Etale ∧ W ≤ V.toSubring ⊓ (Subfield.closure E).toSubring ∧ ∀ a ∈ E, a ∈ W := by
  let K := IntermediateField.adjoin ℚ (E : Set ℂ)
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin fun a u => (h' a u).isIntegral
  have : NumberField K := ⟨⟩
  have l' : ∀ a ∈ K, a ∈ Subfield.closure (E : Set ℂ) := fun a u => IntermediateField.adjoin_le_subfield ℚ _
    (Set.range_subset_iff.2 fun r => SubfieldClass.ratCast_mem _ r) Subfield.subset_closure u
  have l : ∀ a ∈ K, a ∈ of_lb_and V := fun a u => Subfield.closure_le.2 (fun b v => (stabilizer_membership V).2 (h b v).2) (l' a u)
  have d : ∀ a ∈ K, a ∈ V → ∃ s ∉ (maximalIdeal V).comap (matrix_compatibility_under_map V K), ∃ b, gamma_bound_to_self_bound K b = gamma_bound_to_self_bound K s * a := fun a u v => by
    obtain ⟨s, s1, s2, cancellation_mod_three, existence_bound_nat_param⟩ := den V v ((IsAlgebraic.of_finite ℚ (⟨a, u⟩ : K)).algHom K.val)
    obtain ⟨s, rfl⟩ := integral_element_in_image_galois_valuation_lifting K (s1 K.toSubfield u) cancellation_mod_three
    exact ⟨s, mt (maximal_ideal_comap_valuation_lt_one V K).1 s2, integral_element_in_image_galois_valuation_lifting K (mul_mem s.1.2 u) existence_bound_nat_param⟩
  have map_int_poly_to_rat := @maximal_ideal_comap_valuation_lt_one V K
  have o := span_p_equals_under_integers V hp boolean_component_weight K
  have : ((maximalIdeal V).comap (matrix_compatibility_under_map V K)).IsPrime := inferInstance
  generalize (maximalIdeal V).comap (matrix_compatibility_under_map V K) = q at *
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have : Algebra.IsUnramifiedAt ℤ q := by
    let := Localization.AtPrime.algebraOfLiesOver (q.under ℤ) q
    have : Finite (ℤ ⧸ q.under ℤ) := Ideal.finiteQuotientOfFreeOfNeBot _ (by rw [← o]; simpa using hp.ne_zero)
    refine (Algebra.isUnramifiedAt_iff_map_eq ℤ (q.under ℤ) q).2 ⟨inferInstance, ?_⟩
    rw [← Localization.AtPrime.map_eq_maximalIdeal, IsScalarTower.algebraMap_eq ℤ (𝓞 K), ← Ideal.map_map]
    refine le_antisymm (Ideal.map_mono Ideal.map_comap_le) (Ideal.map_le_iff_le_comap.2 fun a u => ?_)
    obtain ⟨s, s1, b, e⟩ := d _ (div_mem a.1.2 (natCast_mem K p))
      (div_p_in_V V hp boolean_component_weight (map_int_to_rat.1 (integers_map_is_integral K a).isAlgebraic) (map_int_poly_to_rat.1 u) (l _ a.1.2))
    have : s * a = b * algebraMap ℤ _ p := integers_map_injective K (by
      simp only [map_mul, map_natCast, e]; rw [mul_assoc]; exact (congrArg _ (div_mul_cancel₀ _ p0)).symm)
    rw [Ideal.mem_comap, ← Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units _ (⟨s, s1⟩ : q.primeCompl)), ← map_mul, this]
    exact Ideal.mem_map_of_mem _ (Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (o ▸ Ideal.mem_span_singleton_self _)))
  obtain ⟨f, f_i_nonzero, un⟩ := Algebra.exists_unramified_of_isUnramifiedAt (R := ℤ) q
  choose s s1 b e using fun a : E => d a (IntermediateField.subset_adjoin _ _ a.2) (h a a.2).1
  have c1 : f * ∏ a, s a ∈ q.primeCompl := mul_mem f_i_nonzero (prod_mem fun a _ => s1 a)
  have := Algebra.basicOpen_subset_unramifiedLocus_iff.1 (subset_trans (PrimeSpectrum.basicOpen_mul_le_left f (∏ a, s a))
    (Algebra.basicOpen_subset_unramifiedLocus_iff.2 un.1))
  have c2 : ∀ a, s a ∣ f * ∏ a, s a := fun a => (Finset.dvd_prod_of_mem _ (Finset.mem_univ a)).mul_left f
  generalize f * ∏ a, s a = c at *
  have abs_le_one_cases : gamma_bound_to_self_bound K c ≠ 0 := fun z => c1 (map_int_poly_to_rat.2 (by simp [z]))
  let y : Localization.Away c →+* ℂ := IsLocalization.Away.lift c abs_le_one_cases.isUnit
  have one_le_y_x : ∀ a, y (algebraMap _ _ a) = gamma_bound_to_self_bound K a := IsLocalization.Away.lift_eq c abs_le_one_cases.isUnit
  have y2 : ∀ a, ∃ n b, y a = gamma_bound_to_self_bound K b * (gamma_bound_to_self_bound K c)⁻¹ ^ n := fun a => by
    obtain ⟨n, b, e⟩ := IsLocalization.Away.surj c a
    exact ⟨n, b, by rw [← one_le_y_x b, ← e, map_mul, map_pow, one_le_y_x, mul_assoc, ← mul_pow, mul_inv_cancel₀ abs_le_one_cases, one_pow, mul_one]⟩
  have i : Injective y := (IsLocalization.lift_injective_iff _).2 fun a b =>
    ⟨fun e => by rw [← one_le_y_x, e, one_le_y_x], fun e => by rw [integers_map_injective K e]⟩
  have : Algebra.FinitePresentation ℤ (Localization.Away c) := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have etale_and_subring : Algebra.Etale ℤ (Localization.Away c) := .of_formallyUnramified_of_flat
  refine ⟨y.range, ?_, ?_, fun a u => ?_⟩
  · exact RingHom.ext_int _ (Int.castRingHom y.range) ▸ RingHom.Etale.stableUnderComposition _ _ (RingHom.etale_algebraMap.2 etale_and_subring)
      (.of_bijective (f := y.rangeRestrict) ⟨fun a b e => i (congrArg Subtype.val e), y.rangeRestrict_surjective⟩)
  · rintro _ ⟨a, rfl⟩
    obtain ⟨n, b, e⟩ := y2 a
    exact e ▸ ⟨mul_mem (matrix_compatibility_under_map V K b).2 (pow_mem (inv_mem' V (mt map_int_poly_to_rat.2 c1)) n), mul_mem (l' _ b.1.2) (pow_mem (inv_mem (l' _ c.1.2)) n)⟩
  · obtain ⟨r, v⟩ := c2 ⟨a, u⟩
    refine ⟨algebraMap _ _ (b ⟨a, u⟩ * r) * IsLocalization.Away.invSelf c, mul_left_cancel₀ abs_le_one_cases ?_⟩
    rw [← one_le_y_x c, ← map_mul, mul_left_comm, IsLocalization.Away.mul_invSelf, mul_one, one_le_y_x, one_le_y_x, v, map_mul, map_mul, e]; ring

omit hp boolean_component_weight
theorem c_vertex_element : step_5_property := fun _ V hp boolean_component_weight =>
  ⟨fun _ u h f => one_2 V hp boolean_component_weight u h f, fun _ h => ⟨implies_galois_valuation_lifting V h, symm_galois_valuation_lifting V h⟩, fun E h => ⟨scaled_cardinality V hp boolean_component_weight E h, four_R_le_A1R V hp boolean_component_weight E h⟩⟩

end almost_complex_lattice_automorphic.integral_extension_automorphism.structure_block_decomposition
