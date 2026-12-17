import Mathlib

namespace matrix_quadratic_forms_2

open MvPolynomial

variable {L K ι : Type} [Field L] [Field K] {k : ℕ}

noncomputable def map_add_hom_coeffs {R S : Type} [CommRing R] [CommRing S] (φ : S →+ R) (G : MvPolynomial ι S) :
    MvPolynomial ι R :=
  ∑ m ∈ G.support, monomial m (φ (G.coeff m))

theorem map_coeff_coeff {R S : Type} [CommRing R] [CommRing S] (φ : S →+ R) (G : MvPolynomial ι S)
    (m : ι →₀ ℕ) : (map_add_hom_coeffs φ G).coeff m = φ (G.coeff m) := by
  classical
  simp only [map_add_hom_coeffs, coeff_sum, coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
  split_ifs with hm
  · rfl
  · rw [not_not.mp hm, map_zero]

theorem map_coefficients_mul_map_pullout {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (φ : S →ₗ[R] R)
    (G : MvPolynomial ι S) (H : MvPolynomial ι R) :
    map_add_hom_coeffs φ.toAddMonoidHom (G * map (algebraMap R S) H) = map_add_hom_coeffs φ.toAddMonoidHom G * H := by
  classical
  ext m
  simp only [map_coeff_coeff, coeff_mul, map_sum, coeff_map, LinearMap.toAddMonoidHom_coe]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

theorem eval_commutes_with_linear_map_coeff {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (φ : S →ₗ[R] R)
    (G : MvPolynomial ι S) (x : ι → R) :
    eval x (map_add_hom_coeffs φ.toAddMonoidHom G) = φ (eval (algebraMap R S ∘ x) G) := by
  rw [map_add_hom_coeffs, eval_eq (algebraMap R S ∘ x), map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [eval_monomial, LinearMap.toAddMonoidHom_coe, Function.comp, ← map_pow, ← map_prod]
  rw [mul_comm (G.coeff m), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  rfl

theorem basis_decomposition_of_mvPolynomial {R S β : Type} [CommRing R] [CommRing S] [Algebra R S]
    (b : Module.Basis β R S) (G : MvPolynomial ι S) :
    ∃ T : Finset β, G = ∑ t ∈ T, C (b t) * map (algebraMap R S) (map_add_hom_coeffs (b.coord t).toAddMonoidHom G) := by
  classical
  refine ⟨G.support.biUnion fun m => (b.repr (G.coeff m)).support, ?_⟩
  ext m
  simp only [coeff_sum, coeff_C_mul, coeff_map, map_coeff_coeff, LinearMap.toAddMonoidHom_coe,
    Module.Basis.coord_apply]
  have hsub : (b.repr (G.coeff m)).support ⊆ G.support.biUnion fun m => (b.repr (G.coeff m)).support := by
    by_cases hm : m ∈ G.support
    · exact Finset.subset_biUnion_of_mem (fun m => (b.repr (G.coeff m)).support) hm
    · rw [notMem_support_iff.mp hm]
      simp
  conv_lhs => rw [← b.linearCombination_repr (G.coeff m), Finsupp.linearCombination_apply,
    Finsupp.sum_of_support_subset _ hsub _ (by simp)]
  exact Finset.sum_congr rfl fun t _ => by rw [Algebra.smul_def, mul_comm]

theorem homogeneous_vanishing_in_span (j : K →+* ℂ) {α : Type} (x : α → ι → K) {G : MvPolynomial ι ℂ}
    (hG : G.IsHomogeneous k) (h : ∀ a, eval (j ∘ x a) G = 0) :
    G ∈ Submodule.span ℂ (map j '' {H | H.IsHomogeneous k ∧ ∀ a, eval (x a) H = 0}) := by
  let := j.toAlgebra
  let b := Module.Basis.ofVectorSpace K ℂ
  obtain ⟨T, hT⟩ := basis_decomposition_of_mvPolynomial b G
  rw [hT]
  refine Submodule.sum_mem _ fun t _ => ?_
  rw [← smul_eq_C_mul]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨fun m hm => hG ?_, fun a => ?_⟩, rfl⟩)
  · rw [map_coeff_coeff] at hm
    exact fun h0 => hm (by rw [h0, map_zero])
  · rw [eval_commutes_with_linear_map_coeff, show eval (algebraMap K ℂ ∘ x a) G = 0 from h a, map_zero]

theorem ideal_membership_via_ring_homs [Algebra L K] [FiniteDimensional L K] (j : K →+* ℂ) {I : Ideal (MvPolynomial ι ℂ)}
    {H : MvPolynomial ι K} (h : ∀ s : K →+* ℂ, s.comp (algebraMap L K) = j.comp (algebraMap L K) → map s H ∈ I) :
    map j H ∈ Ideal.map (map (j.comp (algebraMap L K))) (I.comap (map (j.comp (algebraMap L K)))) := by
  let := (j.comp (algebraMap L K)).toAlgebra
  have : CharZero L := RingHom.charZero (j.comp (algebraMap L K))
  let b := Module.Basis.ofVectorSpace L K
  obtain ⟨T, hT⟩ := basis_decomposition_of_mvPolynomial b H
  rw [hT, map_sum]
  refine Ideal.sum_mem _ fun t _ => ?_
  rw [map_mul, map_map]
  refine Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (Ideal.mem_comap.mpr ?_))
  set y := ((Algebra.traceForm L K).toDual (traceForm_nondegenerate L K)).symm (b.coord t) with hy
  have key : map (j.comp (algebraMap L K)) (map_add_hom_coeffs (b.coord t).toAddMonoidHom H)
      = ∑ s : K →ₐ[L] ℂ, C (s y) * map (s : K →+* ℂ) H := by
    ext m
    have e : b.coord t (H.coeff m) = Algebra.trace L K (y * H.coeff m) := by
      rw [← Algebra.traceForm_apply, hy, LinearMap.BilinForm.apply_toDual_symm_apply]
    simp only [coeff_map, map_coeff_coeff, LinearMap.toAddMonoidHom_coe, coeff_sum, coeff_C_mul, e]
    refine (trace_eq_sum_embeddings ℂ).trans ?_
    simp only [map_mul, RingHom.coe_coe]
  rw [key]
  exact Ideal.sum_mem _ fun s _ => Ideal.mul_mem_left _ _ (h _ s.comp_algebraMap)

theorem ideal_proportionality_lift (i : L →+* ℂ) {I : Ideal (MvPolynomial ι L)} {P Q : MvPolynomial ι L} {c : ℂ}
    (h : map i P - C c * map i Q ∈ I.map (map i)) : ∃ a, P - C a * Q ∈ I := by
  let := i.toAlgebra
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one L (one_ne_zero (α := ℂ))
  have key : ∀ G ∈ I.map (map i), ∀ R, map_add_hom_coeffs φ.toAddMonoidHom (R * G) ∈ I := by
    intro G hG
    induction hG using Submodule.span_induction with
    | mem G hG =>
      obtain ⟨H, hH, rfl⟩ := hG
      exact fun R => map_coefficients_mul_map_pullout φ R H ▸ I.mul_mem_left _ hH
    | zero => intro R; simp [map_add_hom_coeffs]
    | add G G' _ _ h1 h2 =>
      intro R
      convert I.add_mem (h1 R) (h2 R) using 1
      ext m
      simp [map_coeff_coeff, mul_add]
    | smul a G _ h1 =>
      intro R
      rw [smul_eq_mul, ← mul_assoc]
      exact h1 _
  refine ⟨φ c, ?_⟩
  convert key _ h 1 using 1
  have e : ∀ (d : ℂ) (a : L), φ (d * i a) = φ d * a := fun d a => by
    rw [mul_comm, show i a * d = a • d from (Algebra.smul_def a d).symm, map_smul, smul_eq_mul, mul_comm]
  have e1 : ∀ a : L, φ (i a) = a := fun a => by simpa [hφ] using e 1 a
  ext m
  simp [map_coeff_coeff, coeff_map, e, e1]

end matrix_quadratic_forms_2
