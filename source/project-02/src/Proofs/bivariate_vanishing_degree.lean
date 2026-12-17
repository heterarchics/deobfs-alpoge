import Proofs.derivation_presentation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data



namespace main_result_142

open IntermediateField

theorem totalDegree_le_degreeOf_add_degreeOf {E : Type} [Field E] (P : MvPolynomial (Fin 2) E) :
    P.totalDegree ≤ P.degreeOf 0 + P.degreeOf 1 := by
  unfold MvPolynomial.totalDegree
  refine Finset.sup_le fun m hm => ?_
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  exact add_le_add (MvPolynomial.monomial_le_degreeOf 0 hm) (MvPolynomial.monomial_le_degreeOf 1 hm)

theorem divisibility_bounds_degree {E : Type} [Field E] {P R : MvPolynomial (Fin 2) E} (h : P ∣ R)
    (hR : R ≠ 0) (i : Fin 2) : P.degreeOf i ≤ R.degreeOf i := by
  obtain ⟨S, rfl⟩ := h
  have hS : S ≠ 0 := right_ne_zero_of_mul hR
  have hP : P ≠ 0 := left_ne_zero_of_mul hR
  set f := Equiv.swap (0 : Fin 2) i
  have hf : f i = 0 := Equiv.swap_apply_right 0 i
  have key : ∀ Q : MvPolynomial (Fin 2) E, Q.degreeOf i =
      (MvPolynomial.finSuccEquiv E 1 (MvPolynomial.rename f Q)).natDegree := by
    intro Q
    rw [MvPolynomial.natDegree_finSuccEquiv, ← hf,
      MvPolynomial.degreeOf_rename_of_injective f.injective]
  have kernel_nonzero : ∀ Q : MvPolynomial (Fin 2) E, Q ≠ 0 →
      MvPolynomial.finSuccEquiv E 1 (MvPolynomial.rename f Q) ≠ 0 := by
    intro Q hQ
    rw [Ne, AddEquivClass.map_eq_zero_iff]
    exact fun h => hQ (MvPolynomial.rename_injective f f.injective (by simpa using h))
  rw [key, key, map_mul, map_mul, Polynomial.natDegree_mul (kernel_nonzero P hP) (kernel_nonzero S hS)]
  exact Nat.le_add_right _ _

theorem frame_K_nonzero {E L : Type} [Field E] [Field L] [Algebra E L] (x y : L) (n : ℕ)
    (hx : Transcendental E x) (hfin : FiniteDimensional E⟮x⟯ L)
    (hn : Module.finrank E⟮x⟯ L ≤ n) :
    ∃ P : MvPolynomial (Fin 2) E, P ≠ 0 ∧ MvPolynomial.aeval ![y, x] P = 0 ∧
      P.degreeOf 0 ≤ n ∧
      ∀ Q : MvPolynomial (Fin 2) E, MvPolynomial.aeval ![y, x] Q = 0 → P ∣ Q := by
  classical
  have := hfin
  let x' : E⟮x⟯ := ⟨x, mem_adjoin_simple_self E x⟩
  let : Algebra (MvPolynomial (Fin 1) E) E⟮x⟯ :=
    (MvPolynomial.aeval (R := E) fun _ : Fin 1 => x').toRingHom.toAlgebra
  have is_unit_preserved_under_ring_map : ∀ a : MvPolynomial (Fin 1) E,
      algebraMap (MvPolynomial (Fin 1) E) E⟮x⟯ a = MvPolynomial.aeval (fun _ => x') a :=
    fun _ => rfl
  have hx' : Transcendental E x' :=
    (transcendental_algebraMap_iff (R := E) (a := x') (algebraMap E⟮x⟯ L).injective).mp hx
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin 1) E) E⟮x⟯) :=
    algebraicIndependent_iff_injective_aeval.mp
      ((algebraicIndependent_unique_type_iff (x := fun _ : Fin 1 => x')).mpr hx')
  have : FaithfulSMul (MvPolynomial (Fin 1) E) E⟮x⟯ :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have hcoe : ∀ p : Polynomial E, ((Polynomial.aeval x' p : E⟮x⟯) : L) = Polynomial.aeval x p := by
    intro p
    change IsScalarTower.toAlgHom E E⟮x⟯ L (Polynomial.aeval x' p) = _
    rw [← Polynomial.aeval_algHom_apply]
    rfl
  have : IsFractionRing (MvPolynomial (Fin 1) E) E⟮x⟯ := by
    refine IsFractionRing.of_field _ _ fun z => ?_
    obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff E (z : L)).mp z.2
    refine ⟨r.toMvPolynomial 0, s.toMvPolynomial 0, Subtype.ext ?_⟩
    rw [hrs, IntermediateField.coe_div, is_unit_preserved_under_ring_map, is_unit_preserved_under_ring_map, MvPolynomial.aeval_toMvPolynomial,
      MvPolynomial.aeval_toMvPolynomial, hcoe, hcoe]
  let : NormalizedGCDMonoid (MvPolynomial (Fin 1) E) := Nonempty.some inferInstance
  have hint : IsIntegral E⟮x⟯ y := Algebra.IsIntegral.isIntegral y
  have hm0 : minpoly E⟮x⟯ y ≠ 0 := minpoly.ne_zero hint
  have hmn : (minpoly E⟮x⟯ y).natDegree ≤ n := (minpoly.natDegree_le y).trans hn
  obtain ⟨c, hc0, hc⟩ := IsLocalization.integerNormalization_spec
    (nonZeroDivisors (MvPolynomial (Fin 1) E)) (minpoly E⟮x⟯ y)
  rw [Algebra.smul_def, Polynomial.algebraMap_apply] at hc
  set p0 := IsLocalization.integerNormalization (nonZeroDivisors (MvPolynomial (Fin 1) E))
    (minpoly E⟮x⟯ y) with h_p0_def
  set p := p0.primPart with poly_map_exists
  have hp : p.IsPrimitive := Polynomial.isPrimitive_primPart p0
  have p0_ne_zero : p0 ≠ 0 := fun h =>
    hm0 ((IsFractionRing.integerNormalization_eq_zero_iff (A := MvPolynomial (Fin 1) E)
      (K := E⟮x⟯)).mp h)
  set k := algebraMap (MvPolynomial (Fin 1) E) E⟮x⟯ p0.content with k_def
  have hk : k ≠ 0 := by
    rw [k_def, map_ne_zero_iff _ hinj, Ne, Polynomial.content_eq_zero_iff]; exact p0_ne_zero
  set c' := algebraMap (MvPolynomial (Fin 1) E) E⟮x⟯ c with h_def_c
  have hc' : c' ≠ 0 := by
    rw [h_def_c, map_ne_zero_iff _ hinj]; exact nonZeroDivisors.ne_zero hc0
  have h1 : Polynomial.C k * p.map (algebraMap (MvPolynomial (Fin 1) E) E⟮x⟯) =
      Polynomial.C c' * minpoly E⟮x⟯ y := by
    rw [← hc]
    conv_rhs => rw [p0.eq_C_content_mul_primPart]
    rw [Polynomial.map_mul, Polynomial.map_C]
  set u := k⁻¹ * c' with hu_def
  have hu : u ≠ 0 := mul_ne_zero (inv_ne_zero hk) hc'
  have pm_intertwining : p.map (algebraMap (MvPolynomial (Fin 1) E) E⟮x⟯) =
      Polynomial.C u * minpoly E⟮x⟯ y := by
    calc p.map (algebraMap (MvPolynomial (Fin 1) E) E⟮x⟯)
        = Polynomial.C k⁻¹ * (Polynomial.C k * p.map (algebraMap _ E⟮x⟯)) := by
          rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hk, Polynomial.C_1, one_mul]
      _ = Polynomial.C u * minpoly E⟮x⟯ y := by
          rw [h1, ← mul_assoc, ← Polynomial.C_mul]
  have hpdvd : p.map (algebraMap (MvPolynomial (Fin 1) E) E⟮x⟯) ∣ minpoly E⟮x⟯ y :=
    ⟨Polynomial.C u⁻¹, by
      rw [pm_intertwining, mul_right_comm, ← Polynomial.C_mul, mul_inv_cancel₀ hu, Polynomial.C_1, one_mul]⟩
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ Q : MvPolynomial (Fin 2) E, MvPolynomial.aeval ![y, x] Q =
      Polynomial.aeval y ((MvPolynomial.finSuccEquiv E 1 Q).map
        (algebraMap (MvPolynomial (Fin 1) E) E⟮x⟯)) := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a =>
      rw [MvPolynomial.aeval_C, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes,
        Polynomial.algebraMap_apply, Polynomial.map_C, Polynomial.aeval_C, is_unit_preserved_under_ring_map,
        AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
    | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, Polynomial.map_mul, map_mul, hp]
      congr 1
      fin_cases i
      · simp [MvPolynomial.finSuccEquiv_X_zero]
      · change MvPolynomial.aeval ![y, x] (MvPolynomial.X (Fin.succ 0)) =
          Polynomial.aeval y (Polynomial.map _
            (MvPolynomial.finSuccEquiv E 1 (MvPolynomial.X (Fin.succ 0))))
        rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C, Polynomial.aeval_C, is_unit_preserved_under_ring_map,
          MvPolynomial.aeval_X, MvPolynomial.aeval_X]
        rfl
  refine ⟨(MvPolynomial.finSuccEquiv E 1).symm p, ?_, ?_, ?_, ?_⟩
  · rw [Ne, AddEquivClass.map_eq_zero_iff]; exact hp.ne_zero
  · rw [homogeneous_form_eval_diophantine_approximation_main_2, AlgEquiv.apply_symm_apply, pm_intertwining, map_mul, minpoly.aeval, mul_zero]
  · rw [← MvPolynomial.natDegree_finSuccEquiv, AlgEquiv.apply_symm_apply,
      ← Polynomial.natDegree_map_eq_of_injective hinj, pm_intertwining, Polynomial.natDegree_C_mul hu]
    exact hmn
  · intro Q hQ
    rw [homogeneous_form_eval_diophantine_approximation_main_2] at hQ
    have h2 := hp.dvd_of_fraction_map_dvd_fraction_map (hpdvd.trans (minpoly.dvd _ _ hQ))
    simpa using map_dvd (MvPolynomial.finSuccEquiv E 1).symm h2

end main_result_142

theorem main_result_142 : theorem_yielding_interpolation_condition := by
  intro _ E L _ _ _ n z hz
  obtain ⟨h0t, h_z_zero_result, h_norm_lower_2⟩ := hz 0
  obtain ⟨h1t, h1f, one_mem_n⟩ := hz 1
  obtain ⟨P, hP0, hPz, h_divides, div_discr⟩ := main_result_142.frame_K_nonzero (z 1) (z 0) n h1t h1f one_mem_n
  obtain ⟨P', p_ne_zero, h_partition_2, coeff_d_eq_one, -⟩ := main_result_142.frame_K_nonzero (z 0) (z 1) n h0t h_z_zero_result h_norm_lower_2
  have hz' : z = ![z 0, z 1] := by ext i; fin_cases i <;> rfl
  have hR : MvPolynomial.aeval ![z 0, z 1] (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) P') =
      0 := by
    have hc : (![z 0, z 1] ∘ Equiv.swap (0 : Fin 2) 1) = ![z 1, z 0] := by
      ext i; fin_cases i <;> simp
    rw [MvPolynomial.aeval_rename, hc]
    exact h_partition_2
  have r_nonneg : MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) P' ≠ 0 := fun h =>
    p_ne_zero (MvPolynomial.rename_injective _ (Equiv.injective _) (by rw [map_zero]; exact h))
  have h_has_fderiv : (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) P').degreeOf 1 ≤ n := by
    have h := MvPolynomial.degreeOf_rename_of_injective (p := P')
      (Equiv.injective (Equiv.swap (0 : Fin 2) 1)) 0
    rw [Equiv.swap_apply_left] at h
    rw [h]; exact coeff_d_eq_one
  have h1 := main_result_142.divisibility_bounds_degree (div_discr _ hR) r_nonneg 1
  refine ⟨P, hP0, ?_, ?_⟩
  · have := main_result_142.totalDegree_le_degreeOf_add_degreeOf P; omega
  · rw [hz']; exact hPz

end bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data
