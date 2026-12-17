module
public import Proofs.iterated_derivation_integrality
import Proofs.valuation_subring_integrality

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.heights_valuations_kahler
open Polynomial

variable {F K : Type} [Field F] [Field K] [Algebra F K]

private def alg_equiv_of_transcendentals {t : K} (ht : Transcendental F t) : F[X] ≃ₐ[F] Algebra.adjoin F {t} :=
  (AlgEquiv.ofInjective (aeval t) (transcendental_iff_injective.mp ht)).trans
    (Subalgebra.equivOfEq _ _ (Algebra.adjoin_singleton_eq_range_aeval F t).symm)

private theorem adjoin_equiv_coeval {t : K} (ht : Transcendental F t) (p : F[X]) :
    ((alg_equiv_of_transcendentals ht p : Algebra.adjoin F {t}) : K) = aeval t p := rfl

private theorem element_in_double_adjoin_representation {t y w : K}
    (hw : w ∈ Algebra.adjoin (Algebra.adjoin F {t}) {y}) :
    ∃ W : F[X][X], w = W.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y := by
  let ev := eval₂RingHom (aeval t : F[X] →ₐ[F] K).toRingHom y
  suffices w ∈ ev.range by
    obtain ⟨W, hW⟩ := this
    exact ⟨W, hW.symm⟩
  induction hw using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff.mp hx]
    exact ⟨X, by simp [ev]⟩
  | algebraMap a =>
    have ha : (a : K) ∈ (aeval t : F[X] →ₐ[F] K).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]
      exact a.2
    obtain ⟨p, hp⟩ := ha
    exact ⟨C p, by simp [ev, ← hp]⟩
  | add u v _ _ hu boolean_component_weight => exact add_mem hu boolean_component_weight
  | mul u v _ _ hu boolean_component_weight => exact mul_mem hu boolean_component_weight

open IntermediateField in
private theorem alg_hom_comp_gen_eq_aeval (t : K) :
    (algebraMap F⟮t⟯ K).comp (aeval (AdjoinSimple.gen F t)).toRingHom =
      (aeval t : F[X] →ₐ[F] K).toRingHom :=
  RingHom.ext fun p => AdjoinSimple.coe_aeval_gen_apply F t p

open IntermediateField in
private theorem adjoin_and_minpoly_from_relation {P : F[X][X]} {t y : K} (hP : entropy_axioms_full P t y) (hm : P.Monic) :
    FiniteDimensional F⟮t⟯ K ∧ Algebra.adjoin F⟮t⟯ {y} = ⊤ ∧
      minpoly F⟮t⟯ y = P.map (aeval (AdjoinSimple.gen F t)).toRingHom := by
  have hfin : FiniteDimensional F⟮t⟯ K :=
    Module.finite_of_finrank_pos (hP.natDegree_eq ▸ hP.natDegree_pos)
  have hint : IsIntegral F⟮t⟯ y := Algebra.IsIntegral.isIntegral y
  have htop : F⟮t⟯⟮y⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective F
    rw [adjoin_simple_adjoin_simple, restrictScalars_top]
    exact hP.adjoin_eq
  have hadj : Algebra.adjoin F⟮t⟯ {y} = ⊤ := by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, htop, top_toSubalgebra]
  refine ⟨hfin, hadj, ?_⟩
  have bounded_integral_power_and_root : aeval y (P.map (aeval (AdjoinSimple.gen F t)).toRingHom) = 0 := by
    rw [aeval_def, eval₂_map, alg_hom_comp_gen_eq_aeval]
    exact hP.root
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) (hm.map _)
    (minpoly.dvd _ _ bounded_integral_power_and_root) ?_).symm
  rw [hm.natDegree_map, hP.natDegree_eq, ← IntermediateField.adjoin.finrank hint, htop,
    IntermediateField.finrank_top']

private theorem discr_times_integral_element_in_image [CharZero F] {P : F[X][X]} {t y : K} (hP : entropy_axioms_full P t y)
    (hm : P.Monic) {z : K} (hz : IsIntegral (Algebra.adjoin F {t}) z) :
    ∃ A : F[X][X], aeval t P.discr * z = A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y := by
  classical
  obtain ⟨hfin, hadj, exists_orthogonal_nilpotent_element⟩ := adjoin_and_minpoly_from_relation hP hm
  have : CharZero (IntermediateField.adjoin F {t}) :=
    charZero_of_injective_algebraMap (algebraMap F _).injective
  let e := alg_equiv_of_transcendentals (F := F) hP.transcendental
  have : UniqueFactorizationMonoid (Algebra.adjoin F {t}) :=
    e.toMulEquiv.uniqueFactorizationMonoid inferInstance
  have hyA : IsIntegral (Algebra.adjoin F {t}) y := by
    refine ⟨P.map e.toRingHom, hm.map _, ?_⟩
    have he : (algebraMap (Algebra.adjoin F {t}) K).comp e.toRingHom =
        (aeval t : F[X] →ₐ[F] K).toRingHom :=
      RingHom.ext fun p => adjoin_equiv_coeval hP.transcendental p
    rw [eval₂_map, he]
    exact hP.root
  open IntermediateField.algebraAdjoinAdjoin in
  have h_matrix_identity_2 := traceForm_dualSubmodule_adjoin (Algebra.adjoin F {t})
    (IntermediateField.adjoin F {t}) hadj hyA
  have hc : aeval y (derivative (minpoly (IntermediateField.adjoin F {t}) y)) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable _ y).aeval_derivative_ne_zero (minpoly.aeval _ y)
  open IntermediateField.algebraAdjoinAdjoin in
  have h_dual_mem : z ∈ (Algebra.traceForm (IntermediateField.adjoin F {t}) K).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin (Algebra.adjoin F {t}) {y})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro w hw
    have hle : Algebra.adjoin (Algebra.adjoin F {t}) {y} ≤
        integralClosure (Algebra.adjoin F {t}) K :=
      Algebra.adjoin_le (Set.singleton_subset_iff.mpr hyA)
    have pred_trace := Algebra.isIntegral_trace (L := IntermediateField.adjoin F {t}) (hz.mul (hle hw))
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp pred_trace
    exact Submodule.mem_one.mpr ⟨a, by rw [Algebra.traceForm_apply]; exact ha⟩
  rw [h_matrix_identity_2] at h_dual_mem
  obtain ⟨w, hw, hwz⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp h_dual_mem
  obtain ⟨W, rfl⟩ := element_in_double_adjoin_representation hw
  have next_witness : aeval y (derivative (minpoly (IntermediateField.adjoin F {t}) y)) =
      (derivative P).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y := by
    rw [exists_orthogonal_nilpotent_element, derivative_map, aeval_def, eval₂_map, alg_hom_comp_gen_eq_aeval]
  rw [next_witness] at hc hwz
  have hpos := hP.natDegree_pos
  obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant P (derivative P) le_rfl
    (natDegree_derivative_le P) (Or.inl hpos.ne')
  rw [resultant_deriv (natDegree_pos_iff_degree_pos.mp hpos), hm.leadingCoeff, mul_one] at hpq
  have homogeneous_form_eval_diophantine_approximation_main_2 := congrArg (eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y) hpq
  simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_pow, eval₂_neg, eval₂_one, map_mul, map_pow,
    map_neg, map_one] at homogeneous_form_eval_diophantine_approximation_main_2
  rw [hP.root, zero_mul, zero_add] at homogeneous_form_eval_diophantine_approximation_main_2
  refine ⟨C ((-1) ^ (P.natDegree * (P.natDegree - 1) / 2)) * q * W, ?_⟩
  set u : K := (-1) ^ (P.natDegree * (P.natDegree - 1) / 2)
  set c := (derivative P).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y
  have hu : u * u = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have eval_diophantine_fn : c * q.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y = u * aeval t P.discr := homogeneous_form_eval_diophantine_approximation_main_2
  have hd : aeval t P.discr = u * (c * q.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y) := by
    rw [eval_diophantine_fn, ← mul_assoc, hu, one_mul]
  have hs : (aeval t : F[X] →ₐ[F] K).toRingHom ((-1) ^ (P.natDegree * (P.natDegree - 1) / 2)) =
      u := by simp [u]
  rw [eval₂_mul, eval₂_mul, eval₂_C, hs, ← hwz, hd, smul_eq_mul]
  field_simp

private theorem discr_eval_ne_zero [CharZero F] {P : F[X][X]} {t y : K} (hP : entropy_axioms_full P t y)
    (hm : P.Monic) : aeval t P.discr ≠ 0 := by
  obtain ⟨hfin, -, exists_orthogonal_nilpotent_element⟩ := adjoin_and_minpoly_from_relation hP hm
  have hint : IsIntegral (IntermediateField.adjoin F {t}) y := Algebra.IsIntegral.isIntegral y
  have : CharZero (IntermediateField.adjoin F {t}) :=
    charZero_of_injective_algebraMap (algebraMap F _).injective
  set φ : F[X] →+* IntermediateField.adjoin F {t} :=
    (aeval (IntermediateField.AdjoinSimple.gen F t)).toRingHom
  have hsep : (P.map φ).Separable := exists_orthogonal_nilpotent_element ▸ (minpoly.irreducible hint).separable
  have hpos : 0 < P.natDegree := hP.natDegree_pos
  have h_hypothesis : P.discr ≠ 0 := by
    intro h0
    have hres : resultant (P.map φ) (derivative (P.map φ)) = 0 := by
      have h_k_g_snd : resultant (P.map φ) (derivative (P.map φ)) =
          resultant (P.map φ) (derivative (P.map φ)) P.natDegree (P.natDegree - 1) := by
        rw [natDegree_derivative, hm.natDegree_map]
      rw [h_k_g_snd, derivative_map, resultant_map_map,
        resultant_deriv (natDegree_pos_iff_degree_pos.mp hpos), h0, mul_zero, map_zero]
    exact (resultant_eq_zero_iff.mp hres).2 hsep
  intro h
  exact h_hypothesis ((transcendental_iff_injective.mp hP.transcendental) (by rw [h, map_zero]))

private theorem aeval_is_integral_heights_valuations_kahler (t : K) (q : F[X]) :
    IsIntegral (Algebra.adjoin F {t}) (aeval t q) :=
  isIntegral_algebraMap (R := Algebra.adjoin F {t}) (A := K)
    (x := ⟨aeval t q, aeval_mem_adjoin_singleton F t⟩)

private theorem y_is_integral {P : F[X][X]} {t y : K} (hP : entropy_axioms_full P t y)
    (hm : P.Monic) : IsIntegral (Algebra.adjoin F {t}) y := by
  let ψ : F[X] →ₐ[F] Algebra.adjoin F {t} :=
    aeval (⟨t, Algebra.self_mem_adjoin_singleton F t⟩ : Algebra.adjoin F {t})
  have hcomp : (algebraMap (Algebra.adjoin F {t}) K).comp ψ.toRingHom =
      (aeval t : F[X] →ₐ[F] K).toRingHom := by
    ext q
    · simp [ψ]
    · simp [ψ]
  refine ⟨P.map ψ.toRingHom, hm.map _, ?_⟩
  rw [eval₂_map, hcomp]
  exact hP.root

private theorem ideal_proportionality_lift [CharZero F] {P : F[X][X]} {t y : K} (hP : entropy_axioms_full P t y)
    (hm : P.Monic) {z : K} (hz : IsIntegral (Algebra.adjoin F {t}) z) :
    ∃ c : Fin P.natDegree × Fin (2 * P.discr.natDegree) → F,
      IsIntegral (Algebra.adjoin F {t}) ((z - ∑ p, algebraMap F K (c p) *
        (t ^ (p.2 : ℕ) * y ^ (p.1 : ℕ) / aeval t P.discr)) / aeval t P.discr) := by
  classical
  set δ := aeval t P.discr with hδ
  have h_delta_nonneg_2 : δ ≠ 0 := discr_eval_ne_zero hP hm
  have h_ne_zero_right : P.discr ≠ 0 := fun h => h_delta_nonneg_2 (by rw [hδ, h, map_zero])
  obtain ⟨A, hA⟩ := discr_times_integral_element_in_image hP hm hz
  have hP1 : P ≠ 1 := by
    intro h
    have := hP.natDegree_pos
    rw [h, natDegree_one] at this
    exact lt_irrefl 0 this
  have mod_deg_lt_p : (A %ₘ P).natDegree < P.natDegree := natDegree_modByMonic_lt A hm hP1
  have homogeneous_form_eval_diophantine_approximation_main_2 : A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y =
      (A %ₘ P).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y := by
    conv_lhs => rw [← modByMonic_add_div A P]
    rw [eval₂_add, eval₂_mul, hP.root, zero_mul, add_zero]
  set rem : ℕ → F[X] := fun j => (A %ₘ P).coeff j % P.discr ^ 2 with lin_diff_eq
  set complex_quotient_or_lhopital : ℕ → F[X] := fun j => (A %ₘ P).coeff j / P.discr ^ 2
  have exp_nilpotent_intertiner : ∀ j, aeval t (rem j) =
      ∑ i ∈ Finset.range (2 * P.discr.natDegree), (rem j).coeff i • t ^ i := by
    intro j
    by_cases h0 : rem j = 0
    · simp [h0]
    · refine aeval_eq_sum_range' ?_ t
      have hQ : (P.discr ^ 2).natDegree = 2 * P.discr.natDegree := by
        rw [natDegree_pow]
      by_cases hd : P.discr.natDegree = 0
      · exfalso
        apply h0
        rw [lin_diff_eq]
        refine EuclideanDomain.mod_eq_zero.mpr ?_
        have hu : IsUnit (P.discr ^ 2) := by
          rw [isUnit_iff_degree_eq_zero, degree_eq_natDegree (pow_ne_zero 2 h_ne_zero_right), hQ, hd]
          rfl
        exact hu.dvd
      · rw [← hQ]
        exact natDegree_mod_lt _ (by rw [hQ]; omega)
  have hsum : ∑ p : Fin P.natDegree × Fin (2 * P.discr.natDegree),
      algebraMap F K ((rem p.1).coeff p.2) * (t ^ (p.2 : ℕ) * y ^ (p.1 : ℕ) / δ) =
      (∑ j ∈ Finset.range P.natDegree, aeval t (rem j) * y ^ j) / δ := by
    rw [Fintype.sum_prod_type, Finset.sum_div,
      ← Fin.sum_univ_eq_sum_range (fun j => aeval t (rem j) * y ^ j / δ)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [exp_nilpotent_intertiner, Finset.sum_mul, Finset.sum_div,
      ← Fin.sum_univ_eq_sum_range (fun i => (rem j).coeff i • t ^ i * y ^ (j : ℕ) / δ)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def]
    ring
  have h1 : δ * z = ∑ j ∈ Finset.range P.natDegree, aeval t ((A %ₘ P).coeff j) * y ^ j := by
    rw [hA, homogeneous_form_eval_diophantine_approximation_main_2, eval₂_eq_sum_range' _ mod_deg_lt_p]
    rfl
  have h2 : ∀ j, aeval t ((A %ₘ P).coeff j) = δ ^ 2 * aeval t (complex_quotient_or_lhopital j) + aeval t (rem j) := by
    intro j
    rw [hδ, ← map_pow, ← map_mul, ← map_add]
    exact congrArg _ (EuclideanDomain.div_add_mod _ _).symm
  have h3 : ∑ j ∈ Finset.range P.natDegree, aeval t ((A %ₘ P).coeff j) * y ^ j =
      δ ^ 2 * (∑ j ∈ Finset.range P.natDegree, aeval t (complex_quotient_or_lhopital j) * y ^ j) +
        ∑ j ∈ Finset.range P.natDegree, aeval t (rem j) * y ^ j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h2]
    ring
  refine ⟨fun p => (rem p.1).coeff p.2, ?_⟩
  have hB : (z - ∑ p : Fin P.natDegree × Fin (2 * P.discr.natDegree),
      algebraMap F K ((rem p.1).coeff p.2) * (t ^ (p.2 : ℕ) * y ^ (p.1 : ℕ) / δ)) / δ =
      ∑ j ∈ Finset.range P.natDegree, aeval t (complex_quotient_or_lhopital j) * y ^ j := by
    rw [hsum]
    have hz' : z = (δ * z) / δ := by field_simp
    rw [hz', h1, h3]
    field_simp
    ring
  rw [hB]
  have hy : IsIntegral (Algebra.adjoin F {t}) y := y_is_integral hP hm
  refine IsIntegral.sum _ fun j _ => ?_
  exact (aeval_is_integral_heights_valuations_kahler t (complex_quotient_or_lhopital j)).mul (hy.pow j)

private def integral_elements_submodule (F : Type) [Field F] [Algebra F K] (t : K) : Submodule F K where
  carrier := {x | IsIntegral (Algebra.adjoin F {t}) x}
  add_mem' ha hb := IsIntegral.add ha hb
  zero_mem' := isIntegral_zero
  smul_mem' c x hx := by
    have hc : IsIntegral (Algebra.adjoin F {t}) (algebraMap F K c) := by
      rw [IsScalarTower.algebraMap_apply F (Algebra.adjoin F {t}) K]
      exact isIntegral_algebraMap
    change IsIntegral _ (c • x)
    rw [Algebra.smul_def]
    exact hc.mul hx

private theorem iterated_deriv_apply_add (D : Derivation F K K) (t : K) (r : F[X]) (e i : ℕ) (a b : K) :
    modified_derivation_step D t r e i (a + b) = modified_derivation_step D t r e i a + modified_derivation_step D t r e i b := by
  simp only [modified_derivation_step, map_add]
  ring

private theorem iterated_deriv_apply_smul (D : Derivation F K K) (t : K) (r : F[X]) (e i : ℕ) (c : F)
    (a : K) : modified_derivation_step D t r e i (c • a) = c • modified_derivation_step D t r e i a := by
  have h : D (c • a) = c • D a := D.map_smul c a
  rw [modified_derivation_step, modified_derivation_step, h]
  simp only [Algebra.smul_def]
  ring

private def iterated_deriv_linear_map (D : Derivation F K K) (t : K) (r : F[X]) (e i : ℕ) : K →ₗ[F] K where
  toFun := modified_derivation_step D t r e i
  map_add' := iterated_deriv_apply_add D t r e i
  map_smul' := iterated_deriv_apply_smul D t r e i

private def iterated_deriv_power (D : Derivation F K K) (t : K) (r : F[X]) (i : ℕ) : ℕ → K →ₗ[F] K
  | 0 => LinearMap.id
  | n + 1 => iterated_deriv_linear_map D t r (n + 1) i ∘ₗ iterated_deriv_power D t r i n

private def nested_iterated_deriv_power (D : Derivation F K K) (t : K) (r : F[X]) (n : ℕ) : ℕ → K →ₗ[F] K
  | 0 => LinearMap.id
  | M + 1 => nested_iterated_deriv_power D t r n M ∘ₗ iterated_deriv_power D t r (M + 1) n

private theorem iterated_deriv_power_coeq (D : Derivation F K K) (t : K) (r : F[X]) (i n : ℕ) :
    ⇑(iterated_deriv_power D t r i n) = iterated_derivation_composition_heights_valuations_kahler D t r i n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext f
    simp only [iterated_deriv_power, iterated_derivation_composition_heights_valuations_kahler, LinearMap.coe_comp, Function.comp_apply, ih]
    rfl

private theorem nested_iterated_deriv_coeq (D : Derivation F K K) (t : K) (r : F[X]) (n M : ℕ) :
    ⇑(nested_iterated_deriv_power D t r n M) = double_iterated_derivation D t r n M := by
  induction M with
  | zero => rfl
  | succ M ih =>
    funext f
    simp only [nested_iterated_deriv_power, double_iterated_derivation, LinearMap.coe_comp, Function.comp_apply, ih,
      iterated_deriv_power_coeq]

theorem main_theorem_heights_valuations_kahler_2 : implication_b_to_representation := by
  intro hL F K _ _ _ _ P t y r D k M hC hP hm hD hr hk _ x hx
  classical
  set δ := aeval t P.discr with hδ
  have h_delta_nonneg_2 : δ ≠ 0 := discr_eval_ne_zero hP hm
  have h_witness_43 : IsIntegral (Algebra.adjoin F {t}) δ := by
    have h := Polynomial.aeval_mem_adjoin_singleton F (x := t) (p := P.discr)
    exact isIntegral_algebraMap (x := (⟨δ, h⟩ : Algebra.adjoin F {t}))
  let R : Submodule F K := integral_elements_submodule F t
  let N : Submodule F K := R.comap (LinearMap.mulRight F δ⁻¹)
  have valuation_ring_char : ∀ u, u ∈ R ↔ IsIntegral (Algebra.adjoin F {t}) u := fun u => Iff.rfl
  have distinct_elements_with_same_image_belong_to_N : ∀ u, u ∈ N ↔ IsIntegral (Algebra.adjoin F {t}) (u / δ) := fun u => by
    simp [N, R, integral_elements_submodule, div_eq_mul_inv]
  have h_reduction_bound : ∀ u ∈ N, u ∈ R := fun u hu => by
    rw [distinct_elements_with_same_image_belong_to_N] at hu
    have := h_witness_43.mul hu
    rwa [mul_div_cancel₀ u h_delta_nonneg_2] at this
  let v : Fin P.natDegree × Fin (2 * P.discr.natDegree) → K :=
    fun p => t ^ (p.2 : ℕ) * y ^ (p.1 : ℕ) / δ
  let w := Fintype.linearCombination F v
  have hw : ∀ c, w c = ∑ p, algebraMap F K (c p) * v p := fun c => by
    simp [w, Fintype.linearCombination_apply, Algebra.smul_def]
  let T := nested_iterated_deriv_power D t r P.natDegree M
  have hT : ∀ u, T u = double_iterated_derivation D t r P.natDegree M u := fun u => by
    simp [T, nested_iterated_deriv_coeq]
  let S := R.comap w
  have hS : ∀ z ∈ R, ∃ c : S, z - w c ∈ N := fun z hz => by
    obtain ⟨c, hc⟩ := ideal_proportionality_lift hP hm hz
    have pow_le_house_pow : z - w c ∈ N := by rw [distinct_elements_with_same_image_belong_to_N, hw]; exact hc
    have hcR : w c ∈ R := by
      have := R.sub_mem hz (h_reduction_bound _ pow_le_house_pow)
      rwa [sub_sub_cancel] at this
    exact ⟨⟨c, hcR⟩, pow_le_house_pow⟩
  let φ := N.mkQ ∘ₗ w ∘ₗ S.subtype
  let ψ := N.mkQ ∘ₗ T ∘ₗ w ∘ₗ S.subtype
  have existence_of_differentiable_determinant_function : LinearMap.ker φ = LinearMap.ker ψ := by
    ext c
    simp only [LinearMap.mem_ker, φ, ψ, LinearMap.coe_comp, Function.comp_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, distinct_elements_with_same_image_belong_to_N, hT]
    exact ((valuation_subring_derivations.derivation_expression_preserves_integrality hL hC hP hm hD hr hk P.natDegree M c.2).2).symm
  have hrank : Module.finrank F (LinearMap.range ψ) = Module.finrank F (LinearMap.range φ) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker φ
    have h2 := LinearMap.finrank_range_add_finrank_ker ψ
    rw [existence_of_differentiable_determinant_function] at h1
    omega
  have hle : LinearMap.range ψ ≤ LinearMap.range φ := by
    rintro _ ⟨c, rfl⟩
    have h_continuous_4 : T (w c) ∈ R := by
      rw [valuation_ring_char, hT]
      exact (valuation_subring_derivations.derivation_expression_preserves_integrality hL hC hP hm hD hr hk P.natDegree M c.2).1
    obtain ⟨c', hc'⟩ := hS _ h_continuous_4
    refine ⟨c', ?_⟩
    simp only [φ, ψ, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply]
    exact ((Submodule.Quotient.eq N).2 hc').symm
  have heq : LinearMap.range ψ = LinearMap.range φ :=
    Submodule.eq_of_le_of_finrank_eq hle hrank
  obtain ⟨c0, hc0⟩ := hS x hx
  have hx' : N.mkQ x ∈ LinearMap.range ψ := by
    rw [heq]
    refine ⟨c0, ?_⟩
    simp only [φ, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply]
    exact ((Submodule.Quotient.eq N).2 hc0).symm
  obtain ⟨c, hc⟩ := hx'
  simp only [ψ, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply] at hc
  have hdiff : x - T (w c) ∈ N := by
    have := (Submodule.Quotient.eq N).1 hc
    rw [← neg_sub]
    exact N.neg_mem this
  rw [distinct_elements_with_same_image_belong_to_N] at hdiff
  obtain ⟨A, hA⟩ := discr_times_integral_element_in_image hP hm hdiff
  rw [mul_div_cancel₀ _ h_delta_nonneg_2] at hA
  refine ⟨A, fun j i => if h : j < P.natDegree ∧ i < 2 * P.discr.natDegree then
    (c.1 : Fin P.natDegree × Fin (2 * P.discr.natDegree) → F) (⟨j, h.1⟩, ⟨i, h.2⟩) else 0, ?_⟩
  rw [← hA, sub_add_eq_add_sub, eq_sub_iff_add_eq, add_right_inj]
  have height_bound_witness : T (w c) = ∑ p, algebraMap F K (c.1 p) * double_iterated_derivation D t r P.natDegree M (v p) := by
    rw [show w c = ∑ p, c.1 p • v p by simp [w, Fintype.linearCombination_apply], map_sum]
    simp only [map_smul]
    simp only [hT, Algebra.smul_def]
  rw [height_bound_witness, Fintype.sum_prod_type, Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [v, j.2, i.2]

end valuation_height_bounds_3.heights_valuations_kahler
