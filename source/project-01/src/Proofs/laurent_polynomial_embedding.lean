module
public import Proofs.graded_complex_homotopy

@[expose] public section

namespace bounded_height_framework_2.gaussian_theta_transformations.hahn_series_homogeneous

open MvPolynomial graded_complex

variable {ι B : Type*} [CommRing B]

private theorem finsupp_to_laurent_injective : Function.Injective (finsupp_to_int_function_hom ι) :=
  fun _ _ h => Finsupp.ext fun i => by simpa [finsupp_to_int_function_hom] using congrFun h i

private theorem to_laurent_injective : Function.Injective (mv_polynomial_to_add_monoid_algebra_hom ι B) :=
  AddMonoidAlgebra.mapDomain_injective finsupp_to_laurent_injective

private theorem to_laurent_coeff (p : MvPolynomial ι B) (d : ι →₀ ℕ) :
    (mv_polynomial_to_add_monoid_algebra_hom ι B p).coeff (finsupp_to_int_function_hom ι d) = p.coeff d :=
  Finsupp.mapDomain_apply_of_injective finsupp_to_laurent_injective _ _

private theorem coeff_support_nonneg {p : MvPolynomial ι B} {a : ι → ℤ}
    (ha : a ∈ (mv_polynomial_to_add_monoid_algebra_hom ι B p).coeff.support) (i : ι) : 0 ≤ a i := by
  classical
  obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support ha)
  exact Int.natCast_nonneg (d i)

private theorem nonneg_laurent_is_polynomial [Finite ι] (f : add_monoid_algebra_int_indexed ι B)
    (hf : ∀ a ∈ f.coeff.support, ∀ i, 0 ≤ a i) : ∃ p, mv_polynomial_to_add_monoid_algebra_hom ι B p = f := by
  refine ⟨AddMonoidAlgebra.comapDomain _ finsupp_to_laurent_injective f,
    AddMonoidAlgebra.mapDomain_comapDomain (fun a ha => ?_) _⟩
  refine ⟨Finsupp.equivFunOnFinite.symm fun i => (a i).toNat, funext fun i => ?_⟩
  simp [finsupp_to_int_function_hom, hf a ha i]

private theorem graded_weight_membership [Fintype ι] {p : MvPolynomial ι B} {k : ℤ}
    (h : coeff_support_sum_eq k (mv_polynomial_to_add_monoid_algebra_hom ι B p)) :
    p ∈ (if 0 ≤ k then homogeneousSubmodule ι B k.toNat else ⊥) := by
  have hsum : ∀ d : ι →₀ ℕ, p.coeff d ≠ 0 → ((Finsupp.degree d : ℕ) : ℤ) = k := fun d hd => by
    rw [← h _ (by rwa [Finsupp.mem_support_iff, to_laurent_coeff]), Finsupp.degree_eq_sum]
    simp [finsupp_to_int_function_hom]
  split_ifs with hk
  · rw [mem_homogeneousSubmodule]
    intro d hd
    change Finsupp.weight (fun _ => 1) d = _
    rw [← Finsupp.degree_eq_weight_one]
    have := hsum d hd
    omega
  · rw [Submodule.mem_bot]
    ext d
    by_contra hd
    have := hsum d hd
    omega

private theorem single_mul_coeff_support {b a : ι → ℤ} {f : add_monoid_algebra_int_indexed ι B}
    (ha : a ∈ (AddMonoidAlgebra.single b 1 * f).coeff.support) : -b + a ∈ f.coeff.support := by
  simpa [Finsupp.mem_support_iff] using ha

theorem kernel_lifting_lemma_graded_flatness_complex_3 : kernel_lifting_lemma_graded_flatness_complex_2 := by
  classical
  intro ι B _ _ C j d₀ hex J left_kernel_of_one_minus_eps m w w_mem hhom hw
  set N₁ : ℕ := (Finset.univ.biUnion fun l => (w l).coeff.support).sup fun a =>
    Finset.univ.sup fun i => (-a i).toNat
  have hN₁ : ∀ l, ∀ a ∈ (w l).coeff.support, ∀ i, -a i ≤ N₁ := fun l a ha i => by
    have h1 : (-a i).toNat ≤ Finset.univ.sup fun i => (-a i).toNat :=
      Finset.le_sup (f := fun i => (-a i).toNat) (Finset.mem_univ i)
    have h2 : (Finset.univ.sup fun i => (-a i).toNat) ≤ N₁ :=
      Finset.le_sup (f := fun a : ι → ℤ => Finset.univ.sup fun i => (-a i).toNat)
        (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, ha⟩)
    omega
  set N : ℕ := N₁ + (d₀ - m).toNat
  set b : ι → ℤ := fun i => if i ∈ J then (N : ℤ) else 0
  set x : add_monoid_algebra_int_indexed ι B := AddMonoidAlgebra.single b 1
  have h_sum_eq : ∑ i, b i = N * J.card := by
    simp [b, Finset.sum_ite_mem, mul_comm]
  set d : ℤ := m + N * J.card
  have house_nonneg_house_function_and_theta_polynomials : ∀ l, ∀ a ∈ (x * w l).coeff.support, ∀ i, 0 ≤ a i := fun l a ha i => by
    have ha' := single_mul_coeff_support ha
    by_cases hi : i ∈ J
    · have := hN₁ l _ ha' i
      simp only [Pi.add_apply, Pi.neg_apply, b, hi, ite_true] at this
      omega
    · have := w_mem l _ ha' i hi
      simpa [b, hi] using this
  have elimination_gap : ∀ l, coeff_support_sum_eq (d - C.twist (j + 1) l) (x * w l) := fun l a ha => by
    have := hhom l _ (single_mul_coeff_support ha)
    simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      h_sum_eq, graded_complex.twist_shift] at this
    omega
  choose p hp using fun l => nonneg_laurent_is_polynomial (x * w l) (house_nonneg_house_function_and_theta_polynomials l)
  have hpx : mv_polynomial_to_add_monoid_algebra_hom ι B ∘ p = x • w := funext fun l => hp l
  have hpd : d₀ ≤ d := by
    have : 1 ≤ J.card := Finset.card_pos.2 left_kernel_of_one_minus_eps
    have : (N : ℤ) ≤ N * J.card := le_mul_of_one_le_right (by positivity) (by exact_mod_cast this)
    omega
  have p_in_meet_step : p ∈ C.span_power (j + 1) d := Submodule.mem_pi.2 fun l _ => by
    exact graded_weight_membership (by rw [hp l]; exact elimination_gap l)
  have h_eval_ker_zero : (C.diff j).mulVec p = 0 := funext fun k => to_laurent_injective <| by
    rw [RingHom.map_mulVec, hpx, Matrix.mulVec_smul, hw, smul_zero]
    simp
  obtain ⟨u₀, h_u0_le_u⟩ := hex d hpd p p_in_meet_step h_eval_ker_zero
  refine ⟨AddMonoidAlgebra.single (-b) (1 : B) • (mv_polynomial_to_add_monoid_algebra_hom ι B ∘ u₀), fun l a ha i hi => ?_, ?_⟩
  · have := coeff_support_nonneg (single_mul_coeff_support ha) i
    simpa [b, hi] using this
  · have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : ((C.diff (j + 1)).map (mv_polynomial_to_add_monoid_algebra_hom ι B)).mulVec (mv_polynomial_to_add_monoid_algebra_hom ι B ∘ u₀) =
        mv_polynomial_to_add_monoid_algebra_hom ι B ∘ p := funext fun k => by rw [← RingHom.map_mulVec, h_u0_le_u]; rfl
    rw [Matrix.mulVec_smul, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, hpx, smul_smul, AddMonoidAlgebra.single_mul_single,
      neg_add_cancel, mul_one, ← AddMonoidAlgebra.one_def, one_smul]

end bounded_height_framework_2.gaussian_theta_transformations.hahn_series_homogeneous
