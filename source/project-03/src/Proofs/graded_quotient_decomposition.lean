module
public import Proofs.weighted_homogeneous_decomp_2
public import Proofs.nonzero_divisor_localization
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.RingTheory.Regular.RegularSequence

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial bounded_height_framework.ring_localization_derivation bounded_height_framework.graded_localization_algebra TensorProduct

section section_name_52

variable {k A : Type} [CommRing k] [CommRing A] [Algebra k A] (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]
  (J : Ideal A)

abbrev graded_component_of_quotient (d : ℕ) : Submodule k (A ⧸ J) := (𝒜 d).map (Ideal.Quotient.mkₐ k J).toLinearMap

def quotient_decompose_hom : A →+ DirectSum ℕ fun d => graded_component_of_quotient 𝒜 J d :=
  (DirectSum.map fun d => ((Ideal.Quotient.mkₐ k J).toLinearMap.submoduleMap (𝒜 d)).toAddMonoidHom).comp
    (DirectSum.decomposeAddEquiv 𝒜).toAddMonoidHom

variable {𝒜 J}

theorem quotient_decompose_eval (a : A) (d : ℕ) :
    (quotient_decompose_hom 𝒜 J a d : A ⧸ J) = Ideal.Quotient.mk J (DirectSum.decompose 𝒜 a d) := by
  rfl

theorem quotient_decompose_of_ideal_elem (left_kernel_of_one_minus_eps : J.IsHomogeneous 𝒜) {a : A} (ha : a ∈ J) :
    quotient_decompose_hom 𝒜 J a = 0 := by
  ext d
  rw [quotient_decompose_eval]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (left_kernel_of_one_minus_eps d ha)

theorem quotient_decompose_well_defined (left_kernel_of_one_minus_eps : J.IsHomogeneous 𝒜) {a b : A}
    (h : Ideal.Quotient.mk J a = Ideal.Quotient.mk J b) :
    quotient_decompose_hom 𝒜 J a = quotient_decompose_hom 𝒜 J b := by
  rw [← sub_eq_zero, ← map_sub]
  exact quotient_decompose_of_ideal_elem left_kernel_of_one_minus_eps (Ideal.Quotient.eq.mp h)

theorem quotient_decompose_coe_eq_mk (a : A) :
    DirectSum.coeAddMonoidHom (graded_component_of_quotient 𝒜 J) (quotient_decompose_hom 𝒜 J a) = Ideal.Quotient.mk J a := by
  have key : ∀ x : DirectSum ℕ fun d => 𝒜 d, DirectSum.coeAddMonoidHom (graded_component_of_quotient 𝒜 J)
      (DirectSum.map (fun d => ((Ideal.Quotient.mkₐ k J).toLinearMap.submoduleMap (𝒜 d)).toAddMonoidHom) x) =
      Ideal.Quotient.mk J (DirectSum.coeAddMonoidHom 𝒜 x) := by
    intro x
    induction x using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero, map_zero, map_zero]
    | of d y => rw [DirectSum.map_of, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]; rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  change DirectSum.coeAddMonoidHom _ (DirectSum.map _ (DirectSum.decompose 𝒜 a)) = _
  rw [key]
  congr 1
  exact (DirectSum.decompose 𝒜).symm_apply_apply a

variable (𝒜 J) in
abbrev quotient_graded_decomposition (left_kernel_of_one_minus_eps : J.IsHomogeneous 𝒜) : DirectSum.Decomposition (graded_component_of_quotient 𝒜 J) where
  decompose' y := quotient_decompose_hom 𝒜 J (Function.surjInv Ideal.Quotient.mk_surjective y)
  left_inv y := by
    rw [quotient_decompose_coe_eq_mk]
    exact Function.surjInv_eq _ y
  right_inv z := by
    have main_conjunction_third_group_holds : ∀ a : A, quotient_decompose_hom 𝒜 J (Function.surjInv Ideal.Quotient.mk_surjective
        (Ideal.Quotient.mk J a)) = quotient_decompose_hom 𝒜 J a :=
      fun a => quotient_decompose_well_defined left_kernel_of_one_minus_eps (Function.surjInv_eq _ _)
    induction z using DirectSum.induction_on with
    | zero =>
      beta_reduce
      rw [map_zero, ← map_zero (Ideal.Quotient.mk J), main_conjunction_third_group_holds, map_zero]
    | of d y =>
      obtain ⟨y, hy⟩ := y
      obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
      rw [DirectSum.coeAddMonoidHom_of]
      change quotient_decompose_hom 𝒜 J (Function.surjInv Ideal.Quotient.mk_surjective
        (Ideal.Quotient.mk J x)) = _
      rw [main_conjunction_third_group_holds, quotient_decompose_hom, AddMonoidHom.comp_apply]
      change DirectSum.map _ (DirectSum.decompose 𝒜 x) = _
      rw [DirectSum.decompose_of_mem 𝒜 hx, DirectSum.map_of]
      rfl
    | add x y hx hy =>
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (DirectSum.coeAddMonoidHom (graded_component_of_quotient 𝒜 J) x)
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (DirectSum.coeAddMonoidHom (graded_component_of_quotient 𝒜 J) y)
      beta_reduce at hx hy ⊢
      rw [map_add, ← ha, ← hb, ← map_add, main_conjunction_third_group_holds, map_add, ← main_conjunction_third_group_holds a, ← main_conjunction_third_group_holds b, ha, hb, hx, hy]

variable (𝒜 J) in
abbrev quotient_graded_algebra (left_kernel_of_one_minus_eps : J.IsHomogeneous 𝒜) : GradedAlgebra (graded_component_of_quotient 𝒜 J) :=
  { quotient_graded_decomposition 𝒜 J left_kernel_of_one_minus_eps with
    one_mem := by
      rw [← map_one (Ideal.Quotient.mkₐ k J)]
      exact Submodule.mem_map_of_mem SetLike.GradedOne.one_mem
    mul_mem := by
      rintro i j - - ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
      change Ideal.Quotient.mk J x * Ideal.Quotient.mk J y ∈ _
      rw [← map_mul]
      exact Submodule.mem_map_of_mem (f := (Ideal.Quotient.mkₐ k J).toLinearMap) (SetLike.GradedMul.mul_mem hx hy) }

end section_name_52

section Helpers

theorem is_localization_of_fraction_condition {Q L : Type} [CommRing Q] [Field L] [Algebra Q L]
    (hs : ∀ x : L, ∃ a b : Q, algebraMap Q L b ≠ 0 ∧ x * algebraMap Q L b = algebraMap Q L a)
    (hk : ∀ z : Q, algebraMap Q L z = 0 → ∃ s : Q, algebraMap Q L s ≠ 0 ∧ s * z = 0) :
    IsLocalization ((nonZeroDivisors L).comap (algebraMap Q L)) L := by
  refine (isLocalization_iff _ _).mpr ⟨fun s => ?_, fun x => ?_, fun {x y} h => ?_⟩
  · exact Ne.isUnit (mem_nonZeroDivisors_iff_ne_zero.mp (Submonoid.mem_comap.mp s.2))
  · obtain ⟨a, b, hb, h⟩ := hs x
    exact ⟨(a, ⟨b, Submonoid.mem_comap.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr hb)⟩), h⟩
  · obtain ⟨s, hs0, hs⟩ := hk (x - y) (by rw [map_sub, h, sub_self])
    refine ⟨⟨s, Submonoid.mem_comap.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr hs0)⟩, ?_⟩
    rw [← sub_eq_zero, ← mul_sub]
    exact hs

theorem divisibility_from_coprime_powers {A : Type} [CommRing A] [IsDomain A] {a b u v : A} (ha : a ≠ 0)
    (hb : IsSMulRegular (QuotSMulTop a A) b) (boolean_component_weight : v ≠ 0) {m n : ℕ} (h₁ : v ∣ a ^ m * u)
    (h₂ : v ∣ b ^ n * u) : v ∣ u := by
  have step : ∀ x y : A, b * x = a * y → a ∣ x := by
    intro x y h
    have h0 : (Submodule.Quotient.mk x : QuotSMulTop a A) = 0 := by
      apply hb
      change b • Submodule.Quotient.mk x = b • (0 : QuotSMulTop a A)
      rw [smul_zero, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul, h]
      exact Submodule.smul_mem_pointwise_smul y a ⊤ Submodule.mem_top
    rw [Submodule.Quotient.mk_eq_zero] at h0
    obtain ⟨z, -, hz⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp h0
    exact ⟨z, hz.symm⟩
  have h_divisibility_2 : ∀ (m : ℕ) (x y : A), b * x = a ^ m * y → a ^ m ∣ x := by
    intro m
    induction m with
    | zero => intro x y _; exact ⟨x, by rw [pow_zero, one_mul]⟩
    | succ m ih =>
      intro x y h
      obtain ⟨x', rfl⟩ := step x (a ^ m * y) (by rw [h, pow_succ']; ring)
      have h' : b * x' = a ^ m * y := mul_left_cancel₀ ha (by rw [pow_succ'] at h; linear_combination h)
      obtain ⟨t, rfl⟩ := ih x' y h'
      exact ⟨t, by ring⟩
  have divisibility_cond : ∀ (n : ℕ) (x y : A), b ^ n * x = a ^ m * y → a ^ m ∣ x := by
    intro n
    induction n with
    | zero => intro x y h; exact ⟨y, by rw [pow_zero, one_mul] at h; exact h⟩
    | succ n ih =>
      intro x y h
      obtain ⟨t, ht⟩ := ih (b * x) y (by rw [← h]; ring)
      exact h_divisibility_2 m x t ht
  obtain ⟨w₁, hw₁⟩ := h₁
  obtain ⟨w₂, hw₂⟩ := h₂
  have h : b ^ n * w₁ = a ^ m * w₂ := mul_left_cancel₀ boolean_component_weight (by linear_combination (-b ^ n) * hw₁ + a ^ m * hw₂)
  obtain ⟨t, rfl⟩ := divisibility_cond n w₁ w₂ h
  exact ⟨t, mul_left_cancel₀ (pow_ne_zero m ha) (by linear_combination hw₁)⟩

theorem integral_element_has_denominator_power {R K : Type} [CommRing R] [Field K] [Algebra R K] {h : R}
    (hh : algebraMap R K h ≠ 0) {x : K} (hx : x ∈ adjoin_inverse_eval K h) :
    ∃ (m : ℕ) (r : R), algebraMap R K h ^ m * x = algebraMap R K r := by
  unfold adjoin_inverse_eval at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact ⟨1, 1, by rw [pow_one, mul_inv_cancel₀ hh, map_one]⟩
  | algebraMap r => exact ⟨0, r, by rw [pow_zero, one_mul]⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, r, hr⟩ := hx
    obtain ⟨n, s, hs⟩ := hy
    exact ⟨m + n, r * h ^ n + s * h ^ m, by
      rw [map_add, map_mul, map_mul, map_pow, map_pow, ← hr, ← hs]; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨m, r, hr⟩ := hx
    obtain ⟨n, s, hs⟩ := hy
    exact ⟨m + n, r * s, by rw [map_mul, ← hr, ← hs]; ring⟩

theorem tensor_power_clears_denominator {k R B : Type} [CommRing k] [CommRing R] [CommRing B] (f : R →+* B)
    (h : R) (hB : ∀ b : B, ∃ (m : ℕ) (r : R), f h ^ m * b = f r) (S : Subring (k ⊗[ℤ] B))
    (hS : ∀ a r, a ⊗ₜ[ℤ] f r ∈ S) (z : k ⊗[ℤ] B) : ∃ m : ℕ, ((1 : k) ⊗ₜ[ℤ] f h) ^ m * z ∈ S := by
  have house_pow_le_pow_house : ∀ m : ℕ, ((1 : k) ⊗ₜ[ℤ] f h) ^ m ∈ S := fun m => S.pow_mem (hS 1 h) m
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    obtain ⟨m, r, hr⟩ := hB b
    refine ⟨m, ?_⟩
    rw [Algebra.TensorProduct.tmul_pow, one_pow, Algebra.TensorProduct.tmul_mul_tmul, one_mul, hr]
    exact hS a r
  | add x y hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, hn⟩ := hy
    refine ⟨m + n, ?_⟩
    have e : ((1 : k) ⊗ₜ[ℤ] f h) ^ (m + n) * (x + y) =
        ((1 : k) ⊗ₜ[ℤ] f h) ^ n * (((1 : k) ⊗ₜ[ℤ] f h) ^ m * x) +
          ((1 : k) ⊗ₜ[ℤ] f h) ^ m * (((1 : k) ⊗ₜ[ℤ] f h) ^ n * y) := by ring
    rw [e]
    exact S.add_mem (S.mul_mem (house_pow_le_pow_house n) hm) (S.mul_mem (house_pow_le_pow_house m) hn)

theorem finite_type_of_adic_subalgebra {R K ι : Type} [CommRing R] [Field K] [Algebra R K] [hR : Algebra.FiniteType ℤ R]
    [Finite ι] (h : R) (y : ι → K) (c : ι) : Algebra.FiniteType ℤ (adjoin_subalgebra (adjoin_inverse_eval K h) y c) := by
  have h₁ : Algebra.FiniteType R (adjoin_inverse_eval K h) := by
    constructor
    rw [Subalgebra.fg_top]
    exact ⟨{(algebraMap R K h)⁻¹}, by simp [adjoin_inverse_eval]⟩
  have h₂ : Algebra.FiniteType ℤ (adjoin_inverse_eval K h) := Algebra.FiniteType.trans (S := R) inferInstance h₁
  exact Algebra.FiniteType.trans (S := adjoin_inverse_eval K h) h₂ inferInstance

theorem nonzero_divisor_in_tensor_localization {R K ι : Type} [CommRing R] [Field K] [CharZero K]
    [Algebra R K] [hR : Algebra.FiniteType ℤ R] [Finite ι] (h : R) {y : ι → K} (hy : ∀ a, y a ≠ 0) (a c : ι) :
    ∃ N : ℕ, 0 < N ∧ ∀ (k L : Type) [Field k] [CommRing L] [Algebra (k ⊗[ℤ] adjoin_inverse_eval K h) L] [Algebra (adjoin_inverse_eval K h) L]
      (S : Submonoid (k ⊗[ℤ] adjoin_inverse_eval K h)) [IsLocalization S L], (N : k) ≠ 0 →
      (∀ b : adjoin_inverse_eval K h, algebraMap (adjoin_inverse_eval K h) L b = algebraMap (k ⊗[ℤ] adjoin_inverse_eval K h) L (1 ⊗ₜ b)) →
        (1 : L) ⊗ₜ[adjoin_inverse_eval K h] (⟨y a / y c, ratio_in_valuation_ring_graded_localization_algebra y a c⟩ : adjoin_subalgebra (adjoin_inverse_eval K h) y c) ∈
          nonZeroDivisors (L ⊗[adjoin_inverse_eval K h] adjoin_subalgebra (adjoin_inverse_eval K h) y c) :=
  haveI := finite_type_of_adic_subalgebra h y c
  nonZeroDivisors_after_localization fun e =>
    div_ne_zero (hy a) (hy c) (congrArg Subtype.val e)

theorem separable_polynomial_quotient_nonzero_eval {k : Type} [Field k] {q : Polynomial k} (hq : q.Separable) {ω : k}
    (hω : q.IsRoot ω) : (q /ₘ (Polynomial.X - Polynomial.C ω)).eval ω ≠ 0 := by
  intro h
  have h₁ := Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hω
  have h₂ := Polynomial.mul_divByMonic_eq_iff_isRoot.mpr (Polynomial.IsRoot.def.mpr h)
  refine Polynomial.not_isUnit_X_sub_C ω (hq.squarefree _ ⟨(q /ₘ (Polynomial.X - Polynomial.C ω)) /ₘ
    (Polynomial.X - Polynomial.C ω), ?_⟩)
  calc q = (Polynomial.X - Polynomial.C ω) * (q /ₘ (Polynomial.X - Polynomial.C ω)) := h₁.symm
    _ = (Polynomial.X - Polynomial.C ω) * ((Polynomial.X - Polynomial.C ω) *
        ((q /ₘ (Polynomial.X - Polynomial.C ω)) /ₘ (Polynomial.X - Polynomial.C ω))) := by rw [h₂]
    _ = _ := by ring

end Helpers

theorem map_preserves_weighted_homogeneity_gaussian_theta_transformations {σ R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S) {w : σ → ℕ}
    {d : ℕ} {G : MvPolynomial σ R} (hG : G.IsWeightedHomogeneous w d) :
    (MvPolynomial.map f G).IsWeightedHomogeneous w d := by
  intro e he
  rw [coeff_map] at he
  exact hG fun h => he (by rw [h, map_zero])

namespace Cone

variable (𝒞 : Cone) {k : Type} [Field k] (u : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) (ω : k)

def eval_num_over_den : 𝒞.quotient_ring_2 →+* MvPolynomial (𝒞.θ ⊕ 𝒞.η) k ⧸ 𝒞.eval_ideal u ω :=
  Ideal.Quotient.lift 𝒞.I ((Ideal.Quotient.mk _).comp (MvPolynomial.map (Int.castRingHom k))) fun _ hG =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hG))

theorem cone_reduction_on_evaluation (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    𝒞.eval_num_over_den u ω (𝒞.quotient_mk G) = Ideal.Quotient.mk _ (MvPolynomial.map (Int.castRingHom k) G) := rfl

theorem cone_reduction_on_scaled_polynomial (N : ℕ) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    𝒞.eval_num_over_den u ω (𝒞.quotient_mk (C (N : ℤ) * G)) =
      algebraMap k _ (N : k) * Ideal.Quotient.mk _ (MvPolynomial.map (Int.castRingHom k) G) := by
  rw [cone_reduction_on_evaluation, map_mul, map_mul, map_C, ← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap,
    map_natCast]

attribute [local instance] MvPolynomial.weightedGradedAlgebra in
theorem homogeneous_ideal_is_weighted_homogeneous {u : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ} (hu : u.IsWeightedHomogeneous 𝒞.action_2 0) :
    (𝒞.eval_ideal u ω).IsHomogeneous (weightedHomogeneousSubmodule k 𝒞.action_2) := by
  classical
  set H : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) := {G | G ∈ 𝒞.I ∧ ∃ d, G.IsWeightedHomogeneous 𝒞.action_2 d}
  have is_unit_preserved_under_ring_map : 𝒞.I.map (MvPolynomial.map (Int.castRingHom k)) =
      Ideal.span (MvPolynomial.map (Int.castRingHom k) '' H) := by
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_mono (Set.image_mono fun G hG => hG.1))
    rintro _ ⟨G, hG, rfl⟩
    rw [← DirectSum.sum_support_decompose (weightedHomogeneousSubmodule ℤ 𝒞.action_2) G, map_sum]
    refine Ideal.sum_mem _ fun i _ => Ideal.subset_span ⟨_, ⟨?_, i, ?_⟩, rfl⟩
    · change ((weightedDecomposition ℤ 𝒞.action_2).decompose' G i : MvPolynomial _ ℤ) ∈ 𝒞.I
      rw [weightedDecomposition.decompose'_apply]
      exact 𝒞.cohomology_at_zero G hG i
    · exact (mem_weightedHomogeneousSubmodule _ _ _ _).mp (DirectSum.decompose _ G i).2
  have hS : 𝒞.eval_ideal u ω = Ideal.span (MvPolynomial.map (Int.castRingHom k) '' H ∪
      {MvPolynomial.map (Int.castRingHom k) u - C ω}) := by
    rw [Ideal.span_union, ← is_unit_preserved_under_ring_map]
    rfl
  rw [hS]
  apply Ideal.homogeneous_span
  rintro x (⟨G, ⟨-, d, hG⟩, rfl⟩ | hx)
  · exact ⟨d, (mem_weightedHomogeneousSubmodule _ _ _ _).mpr (map_preserves_weighted_homogeneity_gaussian_theta_transformations _ hG)⟩
  · rw [Set.mem_singleton_iff.mp hx]
    refine ⟨0, Submodule.sub_mem _ ?_ ?_⟩
    · exact (mem_weightedHomogeneousSubmodule _ _ _ _).mpr (map_preserves_weighted_homogeneity_gaussian_theta_transformations _ hu)
    · exact (mem_weightedHomogeneousSubmodule _ _ _ _).mpr (isWeightedHomogeneous_C _ _)

end Cone

namespace Cone

variable (𝒞 : Cone) {k : Type} [Field k] {u : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ} {ω : k}

theorem separable_root_annihilator_existence [(𝒞.eval_ideal u ω).IsPrime] {Φ : Polynomial ℤ} (hΦ : Polynomial.aeval u Φ ∈ 𝒞.I)
    (hsep : (Φ.map (Int.castRingHom k)).Separable) (hω : (Φ.map (Int.castRingHom k)).IsRoot ω) :
    ∃ e : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k, Ideal.Quotient.mk (𝒞.eval_ideal u ω) e ≠ 0 ∧
      ∀ G ∈ 𝒞.eval_ideal u ω, e * G ∈ 𝒞.I.map (MvPolynomial.map (Int.castRingHom k)) := by
  set q := Φ.map (Int.castRingHom k)
  set v := MvPolynomial.map (Int.castRingHom k) u
  set Ψ := q /ₘ (Polynomial.X - Polynomial.C ω)
  refine ⟨Polynomial.aeval v Ψ, fun h => ?_, fun G hG => ?_⟩
  · have boolean_component_weight : Ideal.Quotient.mk (𝒞.eval_ideal u ω) v = algebraMap k _ ω := by
      rw [← Ideal.Quotient.mk_algebraMap, MvPolynomial.algebraMap_eq]
      exact Ideal.Quotient.eq.mpr (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    have e : Ideal.Quotient.mk (𝒞.eval_ideal u ω) (Polynomial.aeval v Ψ) =
        Polynomial.aeval (Ideal.Quotient.mk (𝒞.eval_ideal u ω) v) Ψ :=
      (Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ k (𝒞.eval_ideal u ω)) v Ψ).symm
    rw [e, boolean_component_weight, Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval] at h
    exact separable_polynomial_quotient_nonzero_eval hsep hω ((map_eq_zero_iff _ (algebraMap k _).injective).mp h)
  · have key : Polynomial.aeval v Ψ * (v - C ω) ∈ 𝒞.I.map (MvPolynomial.map (Int.castRingHom k)) := by
      have h₁ : Polynomial.aeval v Ψ * (v - C ω) = Polynomial.aeval v q := by
        conv_rhs => rw [← Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hω]
        rw [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, mul_comm]
      have h₂ : Polynomial.aeval v q = MvPolynomial.map (Int.castRingHom k) (Polynomial.aeval u Φ) := by
        show Polynomial.aeval v (Φ.map (Int.castRingHom k)) = _
        rw [← algebraMap_int_eq, Polynomial.aeval_map_algebraMap, algebraMap_int_eq]
        exact Polynomial.aeval_algHom_apply (MvPolynomial.map (Int.castRingHom k)).toIntAlgHom u Φ
      rw [h₁, h₂]
      exact Ideal.mem_map_of_mem _ hΦ
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hG
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    rw [mul_add, show Polynomial.aeval v Ψ * (c * (v - C ω)) = c * (Polynomial.aeval v Ψ * (v - C ω)) by ring]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hy) (Ideal.mul_mem_left _ _ key)

theorem localization_extension_from_annihilator [(𝒞.eval_ideal u ω).IsPrime] {e : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k}
    (he : Ideal.Quotient.mk (𝒞.eval_ideal u ω) e ≠ 0)
    (h_forall_b_y : ∀ G ∈ 𝒞.eval_ideal u ω, e * G ∈ 𝒞.I.map (MvPolynomial.map (Int.castRingHom k)))
    {B : Type} [CommRing B] [Algebra 𝒞.quotient_ring_2 B] (h : 𝒞.quotient_ring_2)
    (hB : ∀ b : B, ∃ (m : ℕ) (r : 𝒞.quotient_ring_2),
      algebraMap 𝒞.quotient_ring_2 B h ^ m * b = algebraMap 𝒞.quotient_ring_2 B r)
    (hh : 𝒞.eval_num_over_den u ω h ≠ 0) (L : Type) [Field L]
    [Algebra (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k ⧸ 𝒞.eval_ideal u ω) L]
    [IsFractionRing (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k ⧸ 𝒞.eval_ideal u ω) L] [Algebra B L]
    (hL : ∀ r, algebraMap B L (algebraMap 𝒞.quotient_ring_2 B r) =
      algebraMap (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k ⧸ 𝒞.eval_ideal u ω) L (𝒞.eval_num_over_den u ω r)) :
    ∃ (_ : Algebra (k ⊗[ℤ] B) L) (S : Submonoid (k ⊗[ℤ] B)), IsLocalization S L ∧
      ∀ b : B, algebraMap B L b = algebraMap (k ⊗[ℤ] B) L (1 ⊗ₜ b) := by
  let φ : k ⊗[ℤ] B →ₐ[ℤ] L := Algebra.TensorProduct.productMap
    ((algebraMap (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k ⧸ 𝒞.eval_ideal u ω) L).comp (algebraMap k _)).toIntAlgHom
    (algebraMap B L).toIntAlgHom
  have hφ : ∀ a b, φ (a ⊗ₜ b) = algebraMap (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k ⧸ 𝒞.eval_ideal u ω) L
      (algebraMap k _ a) * algebraMap B L b := fun a b => Algebra.TensorProduct.productMap_apply_tmul _ _ _ _
  let μ : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k →ₐ[k] k ⊗[ℤ] B :=
    aeval fun v => (1 : k) ⊗ₜ[ℤ] algebraMap 𝒞.quotient_ring_2 B (𝒞.quotient_mk (X v))
  have hμ : ∀ G, μ (MvPolynomial.map (Int.castRingHom k) G) =
      (1 : k) ⊗ₜ[ℤ] algebraMap 𝒞.quotient_ring_2 B (𝒞.quotient_mk G) := by
    intro G
    have : μ.toRingHom.comp (MvPolynomial.map (Int.castRingHom k)) =
        (Algebra.TensorProduct.includeRight (R := ℤ) (A := k) (B := B)).toRingHom.comp
          ((algebraMap 𝒞.quotient_ring_2 B).comp (Ideal.Quotient.mk 𝒞.I)) := by
      apply MvPolynomial.ringHom_ext'
      · exact RingHom.ext_int _ _
      · intro v
        simp [μ]
    exact RingHom.congr_fun this G
  have h_phi_mu_eq : ∀ G, φ (μ G) = algebraMap (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k ⧸ 𝒞.eval_ideal u ω) L
      (Ideal.Quotient.mk _ G) := by
    intro G
    have : φ.toRingHom.comp μ.toRingHom =
        (algebraMap (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k ⧸ 𝒞.eval_ideal u ω) L).comp (Ideal.Quotient.mk _) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        change φ (μ (C a)) = _
        rw [MvPolynomial.aeval_C, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
          RingHom.id_apply, hφ, map_one, mul_one, RingHom.comp_apply, ← MvPolynomial.algebraMap_eq,
          Ideal.Quotient.mk_algebraMap]
      · intro v
        change φ (μ (X v)) = _
        rw [MvPolynomial.aeval_X, hφ, map_one, map_one, one_mul, hL, cone_reduction_on_evaluation, MvPolynomial.map_X]
        rfl
    exact RingHom.congr_fun this G
  have hrange : ∀ a r, a ⊗ₜ[ℤ] algebraMap 𝒞.quotient_ring_2 B r ∈ μ.range.toSubring := by
    intro a r
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective r
    refine ⟨C a * MvPolynomial.map (Int.castRingHom k) G, ?_⟩
    change μ (C a * _) = _
    rw [map_mul, hμ, MvPolynomial.aeval_C, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have h_mu_plus_i_ne_zero : 𝒞.I.map (MvPolynomial.map (Int.castRingHom k)) ≤ RingHom.ker μ :=
    Ideal.map_le_iff_le_comap.mpr fun G hG => by
      have h_min_spec : 𝒞.quotient_mk G = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hG
      rw [Ideal.mem_comap, RingHom.mem_ker, hμ, h_min_spec, map_zero,
        TensorProduct.tmul_zero]
  have hinj := IsFractionRing.injective (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k ⧸ 𝒞.eval_ideal u ω) L
  let _ : Algebra (k ⊗[ℤ] B) L := φ.toRingHom.toAlgebra
  refine ⟨inferInstance, _, is_localization_of_fraction_condition (fun x => ?_) (fun z hz => ?_), fun b => ?_⟩
  · obtain ⟨⟨p, q⟩, hpq⟩ := IsLocalization.surj (nonZeroDivisors (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k ⧸ 𝒞.eval_ideal u ω)) x
    obtain ⟨ga, rfl⟩ := Ideal.Quotient.mk_surjective p
    obtain ⟨gb, hgb⟩ := Ideal.Quotient.mk_surjective (q : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k ⧸ 𝒞.eval_ideal u ω)
    refine ⟨μ ga, μ gb, ?_, ?_⟩
    · change φ (μ gb) ≠ 0
      rw [h_phi_mu_eq, hgb]
      exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors q.2
    · change x * φ (μ gb) = φ (μ ga)
      rw [h_phi_mu_eq, h_phi_mu_eq, hgb]
      exact hpq
  · change φ z = 0 at hz
    obtain ⟨m, hm⟩ := tensor_power_clears_denominator (algebraMap 𝒞.quotient_ring_2 B) h hB μ.range.toSubring hrange z
    obtain ⟨g, hg⟩ := hm
    replace hg : μ g = _ := hg
    have hg0 : Ideal.Quotient.mk (𝒞.eval_ideal u ω) g = 0 := by
      apply hinj
      rw [map_zero, ← h_phi_mu_eq, hg, map_mul, hz, mul_zero]
    refine ⟨μ e * ((1 : k) ⊗ₜ[ℤ] algebraMap 𝒞.quotient_ring_2 B h) ^ m, ?_, ?_⟩
    · change φ (μ e * _) ≠ 0
      rw [map_mul, map_pow, h_phi_mu_eq, hφ, map_one, map_one, one_mul, hL]
      exact mul_ne_zero ((map_ne_zero_iff _ hinj).mpr he) (pow_ne_zero _ ((map_ne_zero_iff _ hinj).mpr hh))
    · rw [mul_assoc, ← hg, ← map_mul]
      exact RingHom.mem_ker.mp (h_mu_plus_i_ne_zero (h_forall_b_y g (Ideal.Quotient.eq_zero_iff_mem.mp hg0)))
  · change algebraMap B L b = φ (1 ⊗ₜ b)
    rw [hφ, map_one, map_one, one_mul]

end Cone

namespace Cone

variable (𝒞 : Cone) {k : Type} [Field k] {u : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ} {ω : k}

theorem graded_component_lift_cone_ideal_structure {d : ℕ} {c : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k ⧸ 𝒞.eval_ideal u ω}
    (hc : c ∈ graded_component_of_quotient (weightedHomogeneousSubmodule k 𝒞.action_2) (𝒞.eval_ideal u ω) d) :
    ∃ G, G.IsWeightedHomogeneous 𝒞.action_2 d ∧ Ideal.Quotient.mkₐ k (𝒞.eval_ideal u ω) G = c := by
  obtain ⟨G, hG, h_continuous_on_2⟩ := Submodule.mem_map.mp hc
  exact ⟨G, hG, h_continuous_on_2⟩

end Cone

variable {g M : ℕ}

namespace ConeData

variable (T : ConeData g M)

theorem nonempty_prime_structure {N : ℕ} (hN : 0 < N) (hN₀ : T.N₀ ∣ N) {F : geometric_data_bundle T.cone.quotient_ring_2 (complex_extension_type g) g}
    (hF : T.cone_fibration_structure N F) : ∃ p₀ : ℕ, ∀ p : ℕ, p.Prime → p₀ < p → ∀ (k : Type) [Field k] [CharP k p] (ω : k),
      Polynomial.aeval ω T.Φ = 0 → ∃ (ρ : F.extension_data_valuation_ring_integral_closure k) (π : MvPolynomial (T.cone.θ ⊕ T.cone.η) k →ₐ[k] ρ.Red),
        Function.Surjective π ∧ RingHom.ker π = T.cone.eval_ideal T.root ω ∧
        (∀ G, ρ.red (T.cone.quotient_mk G) = π (map (Int.castRingHom k) G)) ∧
        ∀ d, ∀ c ∈ ρ.grade d, ∃ G, G.IsWeightedHomogeneous T.cone.action_2 d ∧ π G = c := by
  classical
  have key := fun (i : F.Open) (a c : F.base_type) =>
    nonzero_divisor_in_tensor_localization (K := complex_extension_type g) (F.den i) F.nonzero_determinant_implies_nonzero_entry_matrix_determinant_and_linear_system a c
      (hR := by convert (inferInstance : Algebra.FiniteType ℤ T.cone.quotient_ring_2); exact Subsingleton.elim _ _)
  choose n quadratic_form_real_part_nonnegativity hn using key
  refine ⟨N * F.option_condition * ∏ i, ∏ a, ∏ c, n i a c, fun p hp hpp k _ _ ω hω => ?_⟩
  have hpos : 0 < N * F.option_condition * ∏ i, ∏ a, ∏ c, n i a c :=
    Nat.mul_pos (Nat.mul_pos hN hF.option_condition_2) (Finset.prod_pos fun i _ => Finset.prod_pos fun a _ =>
      Finset.prod_pos fun c _ => quadratic_form_real_part_nonnegativity i a c)
  have hcast : ((N * F.option_condition * ∏ i, ∏ a, ∏ c, n i a c : ℕ) : k) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff k p]
    exact Nat.not_dvd_of_pos_of_lt hpos hpp
  simp only [Nat.cast_mul, Nat.cast_prod, ne_eq, mul_eq_zero, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and,
    not_or, not_exists] at hcast
  obtain ⟨⟨h_cast_left, ht_result⟩, hnk⟩ := hcast
  have h_not_dvd : ¬p ∣ T.N₀ := fun h => h_cast_left ((CharP.cast_eq_zero_iff k p N).mpr (h.trans hN₀))
  obtain ⟨hprime, hch, hW, -, hreg⟩ := T.fibre p hp h_not_dvd k ω hω
  have hsep : (T.Φ.map (Int.castRingHom k)).Separable := by
    have h := (T.map_separable p hp h_not_dvd).map (f := ZMod.castHom (dvd_refl p) k)
    rwa [Polynomial.map_map, RingHom.ext_int ((ZMod.castHom (dvd_refl p) k).comp (Int.castRingHom (ZMod p)))
      (Int.castRingHom k)] at h
  have bounded_integral_power_and_root : (T.Φ.map (Int.castRingHom k)).IsRoot ω := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← algebraMap_int_eq, ← Polynomial.aeval_def]
    exact hω
  obtain ⟨e, he, h_forall_b_y⟩ := T.cone.separable_root_annihilator_existence T.aeval_root_in_cone hsep bounded_integral_power_and_root
  let _ : GradedAlgebra (weightedHomogeneousSubmodule k T.cone.action_2) := weightedGradedAlgebra k T.cone.action_2
  have left_kernel_of_one_minus_eps := T.cone.homogeneous_ideal_is_weighted_homogeneous ω T.action_homogeneous
  have hden : ∀ i, T.cone.eval_num_over_den T.root ω (F.den i) ≠ 0 := by
    intro i
    rw [hF.den_eq, ConeData.mk_n_pair, Cone.cone_reduction_on_scaled_polynomial]
    exact mul_ne_zero ((map_ne_zero_iff _ (algebraMap k _).injective).mpr h_cast_left)
      fun h => hch _ (T.h_not_in_cone _) (Ideal.Quotient.eq_zero_iff_mem.mp h)
  refine ⟨{
    Red := MvPolynomial (T.cone.θ ⊕ T.cone.η) k ⧸ T.cone.eval_ideal T.root ω
    red := T.cone.eval_num_over_den T.root ω
    grade := graded_component_of_quotient (weightedHomogeneousSubmodule k T.cone.action_2) (T.cone.eval_ideal T.root ω)
    cohomology_at_zero := quotient_graded_algebra _ _ left_kernel_of_one_minus_eps
    adjoin_range_eq_top := ?adjoin
    red_in_teichmuller_prod := ?term_bgyaja
    h_option_nonzero := ht_result
    h_red_den_ne_zero := hden
    jacobian_nonzero := ?jacobian
    dvr_characterization_of_range := ?dvr_characterization_of_range
    regular := ?regular }, Ideal.Quotient.mkₐ k _, Ideal.Quotient.mkₐ_surjective k _, Ideal.Quotient.mkₐ_ker k _,
    fun G => rfl, fun d c hc => T.cone.graded_component_lift_cone_ideal_structure hc⟩
  case adjoin =>
    rw [eq_top_iff]
    rintro y -
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective y
    induction G using MvPolynomial.induction_on with
    | C a =>
      rw [← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap]
      exact Subalgebra.algebraMap_mem _ a
    | add p q hp hq =>
      rw [map_add]
      exact Subalgebra.add_mem _ hp hq
    | mul_X p v hp =>
      rw [map_mul]
      exact Subalgebra.mul_mem _ hp (Algebra.subset_adjoin ⟨T.cone.quotient_mk (X v), by
        rw [Cone.cone_reduction_on_evaluation, MvPolynomial.map_X]⟩)
  case term_bgyaja =>
    intro d r hr
    obtain ⟨G, hG, rfl⟩ := T.eigenvector_lifts_to_weighted_homogeneous_polynomial hF.scale_degree_bound hr
    exact Submodule.mem_map_of_mem (f := (Ideal.Quotient.mkₐ k _).toLinearMap)
      ((mem_weightedHomogeneousSubmodule _ _ _ _).mpr (map_preserves_weighted_homogeneity_gaussian_theta_transformations _ hG))
  case jacobian =>
    intro f
    rw [hF.jacobian_of_up_G_h, Cone.cone_reduction_on_evaluation]
    exact fun h => hW _ (hF.shift_reindex_equiv f).2 (Ideal.Quotient.eq_zero_iff_mem.mp h)
  case dvr_characterization_of_range =>
    intro x y hy hxy
    have hunit : IsUnit (algebraMap k (MvPolynomial (T.cone.θ ⊕ T.cone.η) k ⧸ T.cone.eval_ideal T.root ω)
        (N : k)) := (IsUnit.mk0 _ h_cast_left).map _
    obtain ⟨a, ha⟩ := hxy (hF.cone_fibration_equiv.symm T.k₁)
    obtain ⟨b, hb⟩ := hxy (hF.cone_fibration_equiv.symm T.k₂)
    rw [hF.den_eq, Equiv.apply_symm_apply, ConeData.mk_n_pair, Cone.cone_reduction_on_scaled_polynomial, mul_pow,
      mul_assoc] at ha hb
    have h_weakly_regular_cons := (RingTheory.Sequence.isWeaklyRegular_cons_iff _ _ _).mp hreg.toIsWeaklyRegular
    have h_weakly_reg_cons := ((RingTheory.Sequence.isWeaklyRegular_cons_iff _ _ _).mp h_weakly_regular_cons.2).1
    exact divisibility_from_coprime_powers (fun h => hch T.k₁ (T.h_not_in_cone _) (Ideal.Quotient.eq_zero_iff_mem.mp h)) h_weakly_reg_cons hy
      ((hunit.pow a).dvd_mul_left.mp ha) ((hunit.pow b).dvd_mul_left.mp hb)
  case regular =>
    intro i L _ _ _ _ hL a c
    have hB : ∀ b : adjoin_inverse_eval (complex_extension_type g) (F.den i), ∃ (m : ℕ) (r : T.cone.quotient_ring_2),
        algebraMap T.cone.quotient_ring_2 _ (F.den i) ^ m * b = algebraMap T.cone.quotient_ring_2 _ r := by
      intro b
      obtain ⟨m, r, hr⟩ := integral_element_has_denominator_power
        ((map_ne_zero_iff _ F.injective).mpr (F.den_ne_zero i)) b.2
      exact ⟨m, r, Subtype.ext hr⟩
    obtain ⟨_, S, hS, hcomp⟩ := T.cone.localization_extension_from_annihilator he h_forall_b_y (F.den i) hB (hden i) L hL
    exact hn i a c k L S (hnk i a c) hcomp

end ConeData

end bounded_height_framework.gaussian_theta_transformations
