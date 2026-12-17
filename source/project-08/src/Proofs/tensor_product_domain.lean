import Proofs.field_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace main_theorem_29

open scoped TensorProduct

theorem minpoly_map_algebra_map_eq {k K E : Type} [Field k] [Field K] [Field E] [Algebra k K] [Algebra K E]
    [Algebra k E] [IsScalarTower k K E]
    (hK : ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x) {β : E}
    (hβ : IsIntegral k β) : (minpoly k β).map (algebraMap k K) = minpoly K β := by
  refine minpoly.map_algebraMap hβ ?_
  rw [Polynomial.lifts_iff_coeff_lifts]
  intro n
  have hdvd : minpoly K β ∣ (minpoly k β).map (algebraMap k K) :=
    minpoly.dvd_map_of_isScalarTower k K β
  have hint := Polynomial.isIntegral_coeff_of_dvd (minpoly k β) (minpoly K β)
    (minpoly.monic hβ) (minpoly.monic hβ.tower_top) hdvd n
  obtain ⟨c, hc⟩ := hK _ hint.isAlgebraic
  exact ⟨c, hc⟩

theorem tensor_product_is_domain_finite_perfect {k K k' : Type} [Field k] [PerfectField k] [Field K] [Algebra k K]
    [Field k'] [Algebra k k'] [FiniteDimensional k k']
    (hK : ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x) :
    IsDomain (k' ⊗[k] K) := by
  let ι : k' →ₐ[k] AlgebraicClosure K := IsAlgClosed.lift
  let A : IntermediateField k (AlgebraicClosure K) := ι.fieldRange
  let e : k' ≃ₐ[k] A := AlgEquiv.ofInjectiveField ι
  let pb := Field.powerBasisOfFiniteOfSeparable k k'
  have hβ : IsIntegral k (ι pb.gen) := pb.isIntegral_gen.map ι
  have total_coeff_degree : (minpoly K (ι pb.gen)).natDegree = pb.dim := by
    rw [← minpoly_map_algebra_map_eq hK hβ, Polynomial.natDegree_map, minpoly.algHom_eq ι ι.injective,
      pb.natDegree_minpoly]
  have h_linear_map_3 : LinearIndependent K (A.val ∘ (pb.basis.map e.toLinearEquiv)) := by
    have h := (linearIndependent_pow (K := K) (ι pb.gen)).comp (Fin.cast total_coeff_degree.symm)
      (Fin.cast_injective _)
    convert h using 1
    funext i
    simp only [Function.comp_apply, Module.Basis.map_apply, PowerBasis.coe_basis]
    rw [← map_pow]
    rfl
  have H : A.LinearDisjoint K := IntermediateField.LinearDisjoint.of_basis_left _ h_linear_map_3
  have := H.isDomain
  exact (Algebra.TensorProduct.congr e AlgEquiv.refl).toMulEquiv.isDomain

theorem tensor_basis_repr_map_commutes {k K R S ι : Type} [Field k] [Field K] [Algebra k K] [CommRing R] [Algebra k R]
    [CommRing S] [Algebra k S] (b : Module.Basis ι k K) (f : R →ₐ[k] S) (z : R ⊗[k] K) (i : ι) :
    (Algebra.TensorProduct.basis S b).repr (Algebra.TensorProduct.map f (AlgHom.id k K) z) i =
      f ((Algebra.TensorProduct.basis R b).repr z i) := by
  induction z using TensorProduct.inductionOn with
  | tmul r m => simp [Algebra.TensorProduct.basis_repr_tmul]
  | add x y hx hy => simp [hx, hy]

theorem tensor_product_is_domain_perfect {k K Ω : Type} [Field k] [PerfectField k] [Field K] [Algebra k K] [Field Ω]
    [Algebra k Ω] (hK : ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x) :
    IsDomain (Ω ⊗[k] K) := by
  classical
  let b := Module.Free.chooseBasis k K
  let B := Algebra.TensorProduct.basis Ω b
  have hB : ∀ z : Ω ⊗[k] K, z ≠ 0 → ∃ i, B.repr z i ≠ 0 := by
    intro z hz
    by_contra h
    push Not at h
    exact hz (B.repr.injective (by ext i; simp [h i]))
  have : Nontrivial (Ω ⊗[k] K) := by
    obtain ⟨i⟩ : Nonempty (Module.Free.ChooseBasisIndex k K) := b.index_nonempty
    exact ⟨⟨B i, 0, B.ne_zero i⟩⟩
  refine @NoZeroDivisors.to_isDomain _ _ _ ⟨fun {x y} hxy => ?_⟩
  by_contra kernel_nonzero
  push Not at kernel_nonzero
  obtain ⟨i, hi⟩ := hB x kernel_nonzero.1
  obtain ⟨j, hj⟩ := hB y kernel_nonzero.2
  let s : Finset Ω := (B.repr x).support.image (B.repr x) ∪ (B.repr y).support.image (B.repr y)
  let A : Subalgebra k Ω := Algebra.adjoin k (s : Set Ω)
  have hmem : ∀ z : Ω ⊗[k] K, (z = x ∨ z = y) → ∀ l, B.repr z l ∈ A := by
    intro z hz l
    by_cases hl : B.repr z l = 0
    · rw [hl]; exact A.zero_mem
    refine Algebra.subset_adjoin ?_
    rcases hz with rfl | rfl
    · exact Finset.mem_coe.2 (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.2 hl)))
    · exact Finset.mem_coe.2 (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.2 hl)))
  let φ := Algebra.TensorProduct.map A.val (AlgHom.id k K)
  let integral_element_in_integral_closure_valuation_integral_closure := Algebra.TensorProduct.basis A b
  have hlift : ∀ z : Ω ⊗[k] K, (∀ l, B.repr z l ∈ A) → ∃ one_point_measure_def, φ one_point_measure_def = z := by
    intro z hz
    have hfin : (Function.support fun l => (⟨B.repr z l, hz l⟩ : A)).Finite := by
      refine (B.repr z).support.finite_toSet.subset ?_
      intro l hl
      simp only [Function.mem_support, ne_eq] at hl
      simp only [Finset.mem_coe, Finsupp.mem_support_iff]
      intro h0
      exact hl (Subtype.ext h0)
    refine ⟨integral_element_in_integral_closure_valuation_integral_closure.repr.symm (Finsupp.ofSupportFinite _ hfin), B.repr.injective ?_⟩
    ext l
    rw [tensor_basis_repr_map_commutes b A.val]
    change ((integral_element_in_integral_closure_valuation_integral_closure.repr (integral_element_in_integral_closure_valuation_integral_closure.repr.symm (Finsupp.ofSupportFinite _ hfin))) l : Ω) = _
    rw [LinearEquiv.apply_symm_apply, Finsupp.ofSupportFinite_coe]
  have hinj : ∀ one_point_measure_def : A ⊗[k] K, φ one_point_measure_def = 0 → one_point_measure_def = 0 := by
    intro one_point_measure_def hz
    refine integral_element_in_integral_closure_valuation_integral_closure.repr.injective ?_
    ext l
    have h := tensor_basis_repr_map_commutes b A.val one_point_measure_def l
    rw [hz] at h
    simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply] at h
    simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]
    simpa using h.symm
  obtain ⟨xA, hxA⟩ := hlift x (hmem x (Or.inl rfl))
  obtain ⟨y_coord, hyA⟩ := hlift y (hmem y (Or.inr rfl))
  have H_product_rule : xA * y_coord = 0 := hinj _ (by rw [map_mul, hxA, hyA, hxy])
  let c : A := integral_element_in_integral_closure_valuation_integral_closure.repr xA i * integral_element_in_integral_closure_valuation_integral_closure.repr y_coord j
  have hc : c ≠ 0 := by
    intro h0
    have boolean_component_weight : (c : Ω) = B.repr x i * B.repr y j := by
      rw [← hxA, ← hyA, tensor_basis_repr_map_commutes b A.val, tensor_basis_repr_map_commutes b A.val]
      rfl
    rw [h0] at boolean_component_weight
    exact mul_ne_zero hi hj (by rw [← boolean_component_weight]; rfl)
  have : Algebra.FiniteType k A :=
    (Subalgebra.fg_iff_finiteType A).1 (Subalgebra.fg_adjoin_finset s)
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
  obtain ⟨m, hm, preservation⟩ : ∃ m : Ideal A, m.IsMaximal ∧ c ∉ m := by
    have det_ratio_eq := IsJacobsonRing.out' (⊥ : Ideal A) Ideal.isRadical_bot
    have hc' : c ∉ (⊥ : Ideal A).jacobson := by
      rw [det_ratio_eq]; exact hc
    by_contra h
    push Not at h
    apply hc'
    rw [Ideal.jacobson, Submodule.mem_sInf]
    intro J left_kernel_of_one_minus_eps
    exact h J left_kernel_of_one_minus_eps.2
  let : Field (A ⧸ m) := Ideal.Quotient.field m
  have : Algebra.FiniteType k (A ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k m) (Ideal.Quotient.mkₐ_surjective k m)
  have : FiniteDimensional k (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  have := tensor_product_is_domain_finite_perfect (k' := A ⧸ m) (K := K) hK
  let ψ := Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k m) (AlgHom.id k K)
  have hψ : ψ xA * ψ y_coord = 0 := by rw [← map_mul, H_product_rule, map_zero]
  have hypothesis_name : ∀ one_point_measure_def : A ⊗[k] K, ψ one_point_measure_def = 0 → ∀ l, integral_element_in_integral_closure_valuation_integral_closure.repr one_point_measure_def l ∈ m := by
    intro one_point_measure_def hz l
    have h := tensor_basis_repr_map_commutes b (Ideal.Quotient.mkₐ k m) one_point_measure_def l
    rw [hz] at h
    simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply, Ideal.Quotient.mkₐ_eq_mk] at h
    exact Ideal.Quotient.eq_zero_iff_mem.1 h.symm
  rcases mul_eq_zero.1 hψ with h | h
  · exact preservation (m.mul_mem_right _ (hypothesis_name xA h i))
  · exact preservation (m.mul_mem_left _ (hypothesis_name y_coord h j))

end main_theorem_29

theorem main_theorem_29 : prop_f_tensor_product_domain_implication := by
  intro _ k K _ _ _ _ _ hF Ω _ _
  exact main_theorem_29.tensor_product_is_domain_perfect hF.2

end bounded_height_framework.smooth_proper_integral_curve
