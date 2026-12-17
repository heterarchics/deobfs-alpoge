import Proofs.hyperelliptic_transcendental

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open bounded_height_framework.height_bound_conjectures_2.Field bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting

namespace hahn_series_injective_embedding_and_square_root

theorem power_series_square_root_exists_hahn_series_injective_embedding_and_square_root {k : Type} [Field k] (h2 : (2 : k) ≠ 0) (c : PowerSeries k) (b : k)
    (hb : b ≠ 0) (hc : PowerSeries.constantCoeff c = b ^ 2) :
    ∃ s : PowerSeries k, s ^ 2 = c ∧ PowerSeries.constantCoeff s = b := by
  have h1 : Polynomial.eval (PowerSeries.C b) (Polynomial.X ^ 2 - Polynomial.C c) ∈
      Ideal.span {(PowerSeries.X : PowerSeries k)} := by
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
    simp [hc]
  have h3 : IsUnit ((Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries k)}))
      (Polynomial.eval (PowerSeries.C b)
        (Polynomial.derivative (Polynomial.X ^ 2 - Polynomial.C c)))) := by
    apply IsUnit.map
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [hb]
    rw [one_add_one_eq_two]
    exact h2
  obtain ⟨s, hs, quadratic_form_bound_by_rank⟩ := HenselianRing.is_henselian
    (I := Ideal.span {(PowerSeries.X : PowerSeries k)})
    (Polynomial.X ^ 2 - Polynomial.C c) (Polynomial.monic_X_pow_sub_C c two_ne_zero)
    (PowerSeries.C b) h1 h3
  refine ⟨s, ?_, ?_⟩
  · have := hs.eq_zero
    simpa [sub_eq_zero] using this
  · rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff] at quadratic_form_bound_by_rank
    simpa [sub_eq_zero] using quadratic_form_bound_by_rank

theorem hahn_series_of_power_series_order_zero_hahn_series_injective_embedding_and_square_root {k : Type} [Field k] (s : PowerSeries k)
    (hs : PowerSeries.constantCoeff s ≠ 0) :
    (HahnSeries.ofPowerSeries ℤ k s).order = 0 ∧
      (HahnSeries.ofPowerSeries ℤ k s).coeff 0 = PowerSeries.constantCoeff s := by
  have hc : (HahnSeries.ofPowerSeries ℤ k s).coeff 0 = PowerSeries.constantCoeff s := by
    have := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) s 0
    simpa using this
  have hc' : (HahnSeries.ofPowerSeries ℤ k s).coeff 0 ≠ 0 := by rw [hc]; exact hs
  refine ⟨le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hc') ?_, hc⟩
  have kernel_nonzero : HahnSeries.ofPowerSeries ℤ k s ≠ 0 := fun h => hc' (by rw [h]; rfl)
  by_contra hlt
  push Not at hlt
  obtain ⟨i, hi, hci⟩ := (HahnSeries.order_lt_iff_exists kernel_nonzero).1 hlt
  apply hci
  rw [HahnSeries.ofPowerSeries_apply]
  apply HahnSeries.embDomain_of_notMem_range
  rintro ⟨n, hn⟩
  simp at hn
  omega

def polynomial_to_hahn_series_alg_hom (k : Type) [Field k] : k[X] →ₐ[k] k⸨X⸩ :=
  Polynomial.aeval (HahnSeries.single 1 1)

theorem polynomial_to_hahn_series_eq_coe {k : Type} [Field k] (p : k[X]) :
    polynomial_to_hahn_series_alg_hom k p = HahnSeries.ofPowerSeries ℤ k (p : PowerSeries k) := by
  have e : (polynomial_to_hahn_series_alg_hom k : k[X] →+* k⸨X⸩) =
      (HahnSeries.ofPowerSeries ℤ k).comp Polynomial.coeToPowerSeries.ringHom := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [polynomial_to_hahn_series_alg_hom, LaurentSeries.algebraMap_apply]
    · simp [polynomial_to_hahn_series_alg_hom]
  exact DFunLike.congr_fun e p

theorem polynomial_to_hahn_series_injective {k : Type} [Field k] : Function.Injective (polynomial_to_hahn_series_alg_hom k) := by
  intro p q h
  rw [polynomial_to_hahn_series_eq_coe, polynomial_to_hahn_series_eq_coe] at h
  exact Polynomial.coe_injective k (HahnSeries.ofPowerSeries_injective h)

def shift {k : Type} [Field k] (a : k) : k[X] →ₐ[k] k⸨X⸩ :=
  (polynomial_to_hahn_series_alg_hom k).comp (Polynomial.aeval (X + C a))

theorem coset_translation_injective {k : Type} [Field k] (a : k) : Function.Injective (shift a) := by
  intro p q h
  have h' := polynomial_to_hahn_series_injective h
  have e : ∀ r : k[X], (Polynomial.aeval (X + C a) r).comp (X - C a) = r := by
    intro r
    rw [← Polynomial.comp_eq_aeval, Polynomial.comp_assoc]
    simp
  rw [← e p, ← e q]
  exact congrArg _ h'

theorem shift_maps_X_to_a_plus_X {k : Type} [Field k] (a : k) :
    shift a X = algebraMap k k⸨X⸩ a + HahnSeries.single 1 1 := by
  simp [shift, polynomial_to_hahn_series_eq_coe, Polynomial.coe_X, Polynomial.coe_C,
    LaurentSeries.algebraMap_apply, add_comm]

theorem transcendental_adjoin_to_shift {k K : Type} [Field k] [Field K] [Algebra k K] (x : K)
    (hx : Transcendental k x) (a : k) :
    ∃ φ : k⟮x⟯ →ₐ[k] k⸨X⸩, φ (IntermediateField.AdjoinSimple.gen k x) = shift a X := by
  have hφ : nonZeroDivisors k[X] ≤ (nonZeroDivisors k⸨X⸩).comap (shift a) := by
    intro p hp
    refine mem_nonZeroDivisors_of_ne_zero fun h => nonZeroDivisors.ne_zero hp ?_
    exact coset_translation_injective a (h.trans (map_zero _).symm)
  refine ⟨(RatFunc.liftAlgHom (shift a) hφ).comp
    ((RatFunc.algEquivOfTranscendental x hx).symm : k⟮x⟯ →ₐ[k] RatFunc k), ?_⟩
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, RatFunc.algEquivOfTranscendental_symm_gen,
    RatFunc.liftAlgHom_apply, RatFunc.num_X, RatFunc.denom_X, map_one, div_one]

end hahn_series_injective_embedding_and_square_root

theorem hahn_series_injective_embedding_and_square_root : implies_local_solution_existence := by
  intro hN k K _ _ _ G x y h2 hsep total_coeff_degree hH a b hb hab
  have hfin := (hN k K G x y h2 hsep total_coeff_degree hH).1
  obtain ⟨hx, hy2, htop⟩ := hH
  obtain ⟨φ, hφ⟩ := hahn_series_injective_embedding_and_square_root.transcendental_adjoin_to_shift x hx a
  obtain ⟨s, pfaffian_as_determinant_of_submatrix, hs0⟩ := hahn_series_injective_embedding_and_square_root.power_series_square_root_exists_hahn_series_injective_embedding_and_square_root h2
    ((G.comp (X + C a) : k[X]) : PowerSeries k) b hb (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
        Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]
      simp [hab])
  set S := HahnSeries.ofPowerSeries ℤ k s with h_s_def_3
  set g : k⟮x⟯ := aeval (IntermediateField.AdjoinSimple.gen k x) G with g_def_2
  have hg : algebraMap k⟮x⟯ K g = aeval x G := by
    rw [g_def_2, ← Polynomial.aeval_algebraMap_apply, IntermediateField.AdjoinSimple.algebraMap_gen]
  have hφg : φ g = hahn_series_injective_embedding_and_square_root.shift a G := by
    rw [g_def_2, ← Polynomial.aeval_algHom_apply, hφ, Polynomial.aeval_algHom_apply,
      Polynomial.aeval_X_left_apply]
  have hS : S ^ 2 = hahn_series_injective_embedding_and_square_root.shift a G := by
    rw [h_s_def_3, ← map_pow, pfaffian_as_determinant_of_submatrix, ← hahn_series_injective_embedding_and_square_root.polynomial_to_hahn_series_eq_coe]
    simp [hahn_series_injective_embedding_and_square_root.shift, Polynomial.comp_eq_aeval]
  have hyg : aeval y (X ^ 2 - C g : (k⟮x⟯)[X]) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, hg, hy2, sub_self]
  have h_decomp_2 : IsIntegral k⟮x⟯ y := ⟨X ^ 2 - C g, monic_X_pow_sub_C g two_ne_zero, hyg⟩
  have hadj : IntermediateField.adjoin k⟮x⟯ {y} = ⊤ := by
    rw [← IntermediateField.restrictScalars_eq_top_iff (K := k),
      IntermediateField.adjoin_adjoin_left, Set.singleton_union]
    exact htop
  obtain ⟨pb, hgen⟩ : ∃ pb : PowerBasis k⟮x⟯ K, pb.gen = y :=
    ⟨(IntermediateField.adjoin.powerBasis h_decomp_2).map
      ((IntermediateField.equivOfEq hadj).trans IntermediateField.topEquiv), rfl⟩
  have exists_orthogonal_nilpotent_element : minpoly k⟮x⟯ y = X ^ 2 - C g := by
    refine (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic h_decomp_2)
      (monic_X_pow_sub_C g two_ne_zero) (minpoly.dvd _ y hyg) ?_).symm
    rw [natDegree_X_pow_sub_C, ← hgen, pb.natDegree_minpoly, ← pb.finrank, hfin]
  let _ : Algebra k⟮x⟯ k⸨X⸩ := φ.toRingHom.toAlgebra
  have bounded_integral_power_and_root : aeval S (minpoly k⟮x⟯ pb.gen) = 0 := by
    rw [hgen, exists_orthogonal_nilpotent_element, map_sub, map_pow, aeval_X, aeval_C, hS]
    show hahn_series_injective_embedding_and_square_root.shift a G - φ g = 0
    rw [hφg, sub_self]
  have h_im_le_flatness : pb.lift S bounded_integral_power_and_root y = S := by
    have := pb.lift_gen S bounded_integral_power_and_root
    rwa [hgen] at this
  have j_eq_x : pb.lift S bounded_integral_power_and_root x = φ (IntermediateField.AdjoinSimple.gen k x) := by
    have e := (pb.lift S bounded_integral_power_and_root).commutes (IntermediateField.AdjoinSimple.gen k x)
    rwa [IntermediateField.AdjoinSimple.algebraMap_gen] at e
  have add_order_eq_n := hahn_series_injective_embedding_and_square_root.hahn_series_of_power_series_order_zero_hahn_series_injective_embedding_and_square_root s (by rw [hs0]; exact hb)
  have hcomm : ∀ r : k, pb.lift S bounded_integral_power_and_root (algebraMap k K r) = algebraMap k k⸨X⸩ r := by
    intro r
    rw [IsScalarTower.algebraMap_apply k k⟮x⟯ K r, AlgHom.commutes]
    exact φ.commutes r
  refine ⟨{ toRingHom := (pb.lift S bounded_integral_power_and_root).toRingHom, commutes' := hcomm }, ?_, ?_, ?_, hb⟩
  · show pb.lift S bounded_integral_power_and_root x = _
    rw [j_eq_x, hφ, hahn_series_injective_embedding_and_square_root.shift_maps_X_to_a_plus_X]
  · show (pb.lift S bounded_integral_power_and_root y).order = 0
    rw [h_im_le_flatness]
    exact add_order_eq_n.1
  · show (pb.lift S bounded_integral_power_and_root y).coeff 0 = b
    rw [h_im_le_flatness, add_order_eq_n.2, hs0]

end bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives
