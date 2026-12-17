module
public import Proofs.nakayama_differential_complex
public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Mathlib.RingTheory.TensorProduct.Quotient

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.hahn_series_homogeneous

open MvPolynomial TensorProduct

universe u

section Transport

variable {C R R' M A : Type*} [LinearOrder C] [CommRing R] [AddCommGroup M] [Module R M]
  [CommRing A]

private lemma additive_map_iterate_power (g : M →+ A) {f : Module.End R M} {b : A}
    (h : ∀ z, g (f z) = b * g z) (n : ℕ) (z : M) : g ((f ^ n) z) = b ^ n * g z := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Module.End.mul_apply, h, ih, pow_succ', mul_assoc]

private lemma additive_map_finset_product (g : M →+ A) {y : C → Module.End R M} {a : C → A}
    (h : ∀ c z, g (y c z) = a c * g z) (I : Finset C) (z : M) :
    g (ordered_product_endomorphism y I z) = (∏ c ∈ I, a c) * g z := by
  have key : ∀ l : List C, g ((l.map y).prod z) = (l.map a).prod * g z := by
    intro l
    induction l with
    | nil => simp
    | cons c l ih => simp [Module.End.mul_apply, h, ih, mul_assoc]
  rw [ordered_product_endomorphism, key, (List.Perm.map a (I.sort_perm_toList _)).prod_eq, Finset.prod_map_toList]

private lemma iterated_diff_expansion (g : M →+ A) {y : C → Module.End R M} {a : C → A}
    (h : ∀ c z, g (y c z) = a c * g z) (N : ℕ) (c : Finset C → M) (J : Finset C) :
    g (alternating_sum_operator y N c J) =
      ∑ j ∈ J, (-1 : ℤ) ^ (J.filter (· < j)).card • (a j ^ N * g (c (J.erase j))) := by
  simp [alternating_sum_operator, additive_map_iterate_power g (h _)]

end Transport

section Abstract

variable {C R R' M A ν : Type*} [LinearOrder C] [Finite C] [CommRing R] [AddCommGroup M]
  [Module R M] [CommRing A] [CommRing R'] [Algebra R' A]

omit [Finite C] in
private lemma scalar_product_alternating_sum_identity (a : C → A) (N k : ℕ) (b : Finset C → A) (I : Finset C) :
    (∏ c ∈ I, a c) ^ k *
        ∑ j ∈ I, (-1 : ℤ) ^ (I.filter (· < j)).card • (a j ^ N * b (I.erase j)) =
      ∑ j ∈ I, (-1 : ℤ) ^ (I.filter (· < j)).card •
        (a j ^ (N + k) * ((∏ c ∈ I.erase j, a c) ^ k * b (I.erase j))) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← Finset.mul_prod_erase I a hj, mul_smul_comm]
  ring_nf

omit [Finite C] in
private lemma mul_left_iterate_product (a : C → A) (I : Finset C) (n : ℕ) (z : A) :
    (ordered_product_endomorphism (fun c => LinearMap.mulLeft R' (a c)) I ^ n) z = (∏ c ∈ I, a c) ^ n * z :=
  additive_map_iterate_power (AddMonoidHom.id A) (additive_map_finset_product (AddMonoidHom.id A) (fun _ _ => rfl) I) n z

omit [Finite C] in
private lemma mul_left_alternating_sum_formula (a : C → A) (N : ℕ) (b : Finset C → A) (J : Finset C) :
    alternating_sum_operator (fun c => LinearMap.mulLeft R' (a c)) N b J =
      ∑ j ∈ J, (-1 : ℤ) ^ (J.filter (· < j)).card • (a j ^ N * b (J.erase j)) :=
  iterated_diff_expansion (AddMonoidHom.id A) (fun _ _ => rfl) N b J

private theorem hilbert_series_transfer (y : C → Module.End R M) (ℳ : ℕ → Submodule R M) (a : C → A)
    (ℳ' : ℕ → Submodule R' A) (e : M ≃+ (ν →₀ A)) (hy : ∀ c z i, e (y c z) i = a c * e z i)
    (h_mem_iff_2 : ∀ d z, z ∈ ℳ d ↔ ∀ i, e z i ∈ ℳ' d)
    (h_module_closure : ∀ K k d z, z ∈ ℳ' d → (∏ c ∈ K, a c) ^ k * z ∈ ℳ' (d + K.card * k)) (q m : ℕ)
    (h : coeff_in_support_range (fun c => LinearMap.mulLeft R' (a c)) ℳ' q m) : coeff_in_support_range y ℳ q m := by
  classical
  have := Fintype.ofFinite C
  intro N c hc hcyc
  let g : ν → M →+ A := fun i => (Finsupp.applyAddHom i).comp e.toAddMonoidHom
  have hg : ∀ i c z, g i (y c z) = a c * g i z := fun i c z => hy c z i
  have key : ∀ i, ∃ (N' : ℕ) (b : Finset C → A),
      (∀ I, I.card + 1 = q → b I ∈ ℳ' (m + I.card * (N + N'))) ∧
      ∀ I, I.card = q → (∏ c ∈ I, a c) ^ N' * e (c I) i =
        ∑ j ∈ I, (-1 : ℤ) ^ (I.filter (· < j)).card • (a j ^ (N + N') * b (I.erase j)) := by
    intro i
    obtain ⟨N', b, hb, hcb⟩ := h N (fun I => e (c I) i) (fun I hI => (h_mem_iff_2 _ _).1 (hc I hI) i)
      fun J left_kernel_of_one_minus_eps => by
        obtain ⟨N', hN'⟩ := hcyc J left_kernel_of_one_minus_eps
        refine ⟨N', ?_⟩
        have := congrArg (g i) hN'
        rw [additive_map_iterate_power (g i) (additive_map_finset_product (g i) (hg i) J), iterated_diff_expansion (g i) (hg i),
          map_zero] at this
        rw [mul_left_iterate_product, mul_left_alternating_sum_formula]
        simpa [g] using this
    refine ⟨N', b, hb, fun I hI => ?_⟩
    have := hcb I hI
    rw [mul_left_iterate_product, mul_left_alternating_sum_formula] at this
    simpa using this
  choose frame_scalar_multiplication_property bi main_hypothesis_chain_two_unconditional hi using key
  set s : Finset ν := Finset.univ.biUnion fun I => (e (c I)).support
  obtain ⟨N', hN'⟩ : ∃ N', ∀ j ∈ s, ∃ t, N' = frame_scalar_multiplication_property j + t :=
    ⟨s.sup frame_scalar_multiplication_property, fun j hj => Nat.exists_eq_add_of_le (Finset.le_sup hj)⟩
  set f : ν → Finset C → A := fun i K => (∏ c ∈ K, a c) ^ (N' - frame_scalar_multiplication_property i) * bi i K
  have hb : ∀ K j, e (e.symm (∑ i ∈ s, Finsupp.single i (f i K))) j = if j ∈ s then f j K else 0 :=
    fun K j => by simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
  refine ⟨N', fun K => e.symm (∑ i ∈ s, Finsupp.single i (f i K)), fun K hK => (h_mem_iff_2 _ _).2
    fun j => ?_, fun I hI => e.injective (Finsupp.ext fun j => ?_)⟩
  · rw [hb]
    split_ifs with hj
    · obtain ⟨t, ht⟩ := hN' j hj
      have := h_module_closure K t _ _ (main_hypothesis_chain_two_unconditional j K hK)
      simp only [f, ht, Nat.add_sub_cancel_left]
      convert this using 2
      ring
    · exact zero_mem _
  · change g j _ = g j _
    rw [additive_map_iterate_power (g j) (additive_map_finset_product (g j) (hg j) I), iterated_diff_expansion (g j) (hg j)]
    simp only [g, AddMonoidHom.coe_comp, Function.comp_apply, Finsupp.applyAddHom_apply,
      AddEquiv.coe_toAddMonoidHom, hb]
    by_cases hj : j ∈ s
    · obtain ⟨t, ht⟩ := hN' j hj
      simp only [hj, ite_true, f, ht, Nat.add_sub_cancel_left]
      rw [pow_add, mul_comm (_ ^ frame_scalar_multiplication_property j), mul_assoc, hi j I hI, scalar_product_alternating_sum_identity, add_assoc]
    · have : e (c I) j = 0 := Finsupp.notMem_support_iff.mp fun hm =>
        hj (Finset.mem_biUnion.2 ⟨I, Finset.mem_univ _, hm⟩)
      simp [hj, this]

end Abstract

section BaseChange

variable {ι B B' ν : Type u} [CommRing B] [CommRing B'] [Algebra B B'] [DecidableEq ν]
  (𝔞 : Ideal (MvPolynomial ι B))

private def quotient_tensor_multivar_poly_equiv :
    (MvPolynomial ι B ⧸ 𝔞) ⊗[B] B' ≃+*
      MvPolynomial ι B' ⧸ 𝔞.map (MvPolynomial.map (algebraMap B B')) :=
  (Algebra.TensorProduct.quotientTensorEquiv (R := B) B B' _ 𝔞).toRingEquiv.trans <|
    Ideal.quotientEquiv _ _
      ((Algebra.TensorProduct.comm B _ B').toRingEquiv.trans
        (algebraTensorAlgEquiv B B').toRingEquiv) <| by
      rw [Ideal.map_map]
      congr 1
      ext p <;> simp

private lemma quotient_tensor_equiv_on_pure (p : MvPolynomial ι B) (b : B') :
    quotient_tensor_multivar_poly_equiv 𝔞 (Ideal.Quotient.mk 𝔞 p ⊗ₜ b) =
      Ideal.Quotient.mk _ (b • MvPolynomial.map (algebraMap B B') p) := by
  simp [quotient_tensor_multivar_poly_equiv]

private def quotient_tensor_finsupp_equiv :
    (MvPolynomial ι B ⧸ 𝔞) ⊗[B] (ν →₀ B') ≃+
      (ν →₀ MvPolynomial ι B' ⧸ 𝔞.map (MvPolynomial.map (algebraMap B B'))) :=
  (finsuppRight B B (MvPolynomial ι B ⧸ 𝔞) B' ν).toAddEquiv.trans
    (Finsupp.mapRange.addEquiv (quotient_tensor_multivar_poly_equiv 𝔞).toAddEquiv)

private lemma quotient_tensor_finsupp_equiv_on_pure (p : MvPolynomial ι B) (f : ν →₀ B') (i : ν) :
    quotient_tensor_finsupp_equiv 𝔞 (Ideal.Quotient.mk 𝔞 p ⊗ₜ f) i =
      Ideal.Quotient.mk _ (f i • MvPolynomial.map (algebraMap B B') p) := by
  simp [quotient_tensor_finsupp_equiv, quotient_tensor_equiv_on_pure]

private lemma quotient_component_multiplication (c : ι) (z) (i : ν) :
    quotient_tensor_finsupp_equiv 𝔞 (mult_by_variable_endomorphism 𝔞 (ν →₀ B') c z) i =
      Ideal.Quotient.mk _ (X c) * quotient_tensor_finsupp_equiv 𝔞 z i := by
  induction z using TensorProduct.inductionOn with
  | tmul u f =>
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective u
    simp only [mult_by_variable_endomorphism, LinearMap.rTensor_tmul, LinearMap.mulLeft_apply, ← map_mul,
      quotient_tensor_finsupp_equiv_on_pure]
    rw [map_mul, map_X, mul_smul_comm]
  | add z w hz hw => simp_all [mul_add]

private lemma degree_d_membership_iff_range (d : ℕ) (z) :
    z ∈ homogeneous_component_submodule_tensor 𝔞 (ν →₀ B') d ↔ ∀ i, quotient_tensor_finsupp_equiv 𝔞 z i ∈ LinearMap.range
      ((Ideal.Quotient.mkₐ B' (𝔞.map (MvPolynomial.map (algebraMap B B')))).toLinearMap ∘ₗ
        (homogeneousSubmodule ι B' d).subtype) := by
  constructor
  · rintro ⟨t, rfl⟩ i
    induction t using TensorProduct.inductionOn with
    | tmul s f =>
      have hs := ((mem_homogeneousSubmodule _ _).1 s.2).map (algebraMap B B')
      refine ⟨⟨f i • MvPolynomial.map (algebraMap B B') s,
        Submodule.smul_mem _ _ ((mem_homogeneousSubmodule _ _).2 hs)⟩, ?_⟩
      simp [quotient_tensor_finsupp_equiv_on_pure]
    | add t t' ht ht' => simpa using add_mem ht ht'
  · intro h
    have hmono : ∀ i (μ : ι →₀ ℕ) (b : B'), μ.degree = d →
        (quotient_tensor_finsupp_equiv 𝔞).symm (Finsupp.single i
          (Ideal.Quotient.mk (𝔞.map (MvPolynomial.map (algebraMap B B'))) (monomial μ b))) ∈
          homogeneous_component_submodule_tensor 𝔞 (ν →₀ B') d := by
      intro i μ b hμ
      have : (quotient_tensor_finsupp_equiv 𝔞).symm (Finsupp.single i
          (Ideal.Quotient.mk (𝔞.map (MvPolynomial.map (algebraMap B B'))) (monomial μ b))) =
          Ideal.Quotient.mk 𝔞 (monomial μ 1) ⊗ₜ Finsupp.single i b := by
        rw [AddEquiv.symm_apply_eq]
        ext j
        by_cases hj : i = j <;>
          simp [quotient_tensor_finsupp_equiv_on_pure, hj, smul_monomial]
      rw [this]
      exact ⟨⟨monomial μ 1, (mem_homogeneousSubmodule _ _).2 (isHomogeneous_monomial _ hμ)⟩ ⊗ₜ
        Finsupp.single i b, by simp⟩
    rw [← (quotient_tensor_finsupp_equiv 𝔞).symm_apply_apply z, ← (quotient_tensor_finsupp_equiv 𝔞 z).sum_single,
      Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨⟨s, hs⟩, orthogonal_bracket_yields_scalar⟩ := h i
    rw [← orthogonal_bracket_yields_scalar, LinearMap.comp_apply, Submodule.subtype_apply, Submodule.coe_mk,
      AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, s.as_sum, map_sum,
      Finsupp.single_finsetSum, map_sum]
    refine Submodule.sum_mem _ fun μ hμ => hmono i μ _ ?_
    rw [Finsupp.degree_eq_weight_one]
    exact (mem_homogeneousSubmodule _ _).1 hs (mem_support_iff.mp hμ)

private lemma product_power_preserves_range {𝔟 : Ideal (MvPolynomial ι B')} (K : Finset ι) (k d : ℕ)
    {z : MvPolynomial ι B' ⧸ 𝔟}
    (hz : z ∈ LinearMap.range
      ((Ideal.Quotient.mkₐ B' 𝔟).toLinearMap ∘ₗ (homogeneousSubmodule ι B' d).subtype)) :
    (∏ c ∈ K, Ideal.Quotient.mk 𝔟 (X c)) ^ k * z ∈ LinearMap.range
      ((Ideal.Quotient.mkₐ B' 𝔟).toLinearMap ∘ₗ
        (homogeneousSubmodule ι B' (d + K.card * k)).subtype) := by
  obtain ⟨⟨s, hs⟩, rfl⟩ := hz
  have hK : ((∏ c ∈ K, X c) ^ k : MvPolynomial ι B').IsHomogeneous (K.card * k) := by
    simpa using (IsHomogeneous.prod K _ (fun _ => 1) fun c _ => isHomogeneous_X B' c).pow k
  refine ⟨⟨(∏ c ∈ K, X c) ^ k * s, ?_⟩, by simp⟩
  rw [mem_homogeneousSubmodule, add_comm]
  exact hK.mul ((mem_homogeneousSubmodule _ _).1 hs)

end BaseChange

theorem nakayama_base_change : nakayama_base_change_statement.{u} := by
  classical
  intro ι B B' ν _ _ _ _ _ 𝔞 q m h
  exact hilbert_series_transfer _ _ _ _ (quotient_tensor_finsupp_equiv 𝔞)
    (quotient_component_multiplication 𝔞) (degree_d_membership_iff_range 𝔞)
    (fun K k d _ => product_power_preserves_range K k d) q m h


end bounded_height_framework_2.gaussian_theta_transformations.hahn_series_homogeneous
