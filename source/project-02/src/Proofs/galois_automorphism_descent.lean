import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Data.Int.Star
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.RingTheory.Invariant.Profinite
import Proofs.algebraic_closure_automorphisms

section

namespace multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure

open Matrix

theorem lift_group_action_to_quotient_galois_automorphisms_alg_closure {A G Γ : Type} [AddCommGroup A] [AddCommGroup G] [Group Γ]
    {L : AddSubgroup A}
    (π : A →+ G) (hk : π.ker ≤ L) (α : Γ → G →+ G) (h1 : ∀ y, α 1 y = y)
    (hm : ∀ g g' y, α (g * g') y = α g (α g' y))
    (ex : ∀ g a, ∃ a', α g (π a) = π a' ∧ (a ∈ L → a' ∈ L)) :
    ∃ Φ : Γ →* AddMonoid.End (A ⧸ L), ∀ g (a a' : A), α g (π a) = π a' → Φ g a = a' := by
  choose r r1 r2 using ex
  have k : ∀ {a a' : A}, π a = π a' → (a : A ⧸ L) = a' := fun e =>
    QuotientAddGroup.eq_iff_sub_mem.2 (hk (by rw [AddMonoidHom.mem_ker, map_sub, e, sub_self]))
  let φ : Γ → AddMonoid.End (A ⧸ L) := fun g => QuotientAddGroup.lift L
    (AddMonoidHom.mk' (fun a => (r g a : A ⧸ L)) fun a b =>
      k (by rw [map_add, ← r1, ← r1, ← r1, map_add, map_add]))
    fun a ha => (QuotientAddGroup.eq_zero_iff _).2 (r2 g a ha)
  have e : ∀ g (a a' : A), α g (π a) = π a' → φ g a = a' :=
    fun g a a' h => k ((r1 g a).symm.trans h)
  refine ⟨⟨⟨φ, AddMonoidHom.ext fun y => ?_⟩, fun g g' => AddMonoidHom.ext fun y => ?_⟩, e⟩ <;>
    induction y using QuotientAddGroup.induction_on with | H a => ?_
  · exact e 1 a a (h1 _)
  · exact (e _ a _ (by rw [hm, r1, r1])).trans (e g _ _ (r1 g _)).symm

end multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure

namespace multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure

open Matrix MvPolynomial
section

theorem factor_coprime_power {r : ℕ} (A : ℕ) (hA : A ≠ 0) :
    ∃ k c, c.Coprime r ∧ A ∣ c * r ^ k := by
  induction A using Nat.strong_induction_on with
  | _ A ih =>
    by_cases h : A.Coprime r
    · exact ⟨0, A, h, by simp⟩
    obtain ⟨B, hB⟩ := Nat.gcd_dvd_left A r
    have e_base_sequence : B ≠ 0 := by rintro rfl; exact hA hB
    have : 1 < A.gcd r := lt_of_le_of_ne (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hA))
      (Ne.symm h)
    obtain ⟨k, c, h₁, h₂⟩ := ih B (by nlinarith [Nat.pos_of_ne_zero e_base_sequence]) e_base_sequence
    refine ⟨k + 1, c, h₁, ?_⟩
    rw [hB, pow_succ, ← mul_assoc, mul_comm (A.gcd r)]
    exact mul_dvd_mul h₂ (Nat.gcd_dvd_right A r)

end

end multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure

end

section

section
open multivariate_polynomial_homogeneous.proper_integral_group_scheme
namespace multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure

open CategoryTheory AlgebraicGeometry Matrix
variable {p : Fin 6 → ℂ × ℂ} {M : intermediate_field_Q_galois_automorphisms_alg_closure} {e : alg_closure_Q →+* ℂ} {B : proper_integral_group_object_etale_derivations_galois_spectrum M}
    {σ τ : RingAut ℂ}
variable {w : B.X ⟶ B.X}

theorem automorphism_descends_to_subfield (e : alg_closure_Q →+* ℂ) {K : intermediate_field_Q_galois_automorphisms_alg_closure} {σ : RingAut ℂ}
    (hσ : ∀ x ∈ K, σ (e x) = e x) :
    ∃ g : field_fixing_subgroup K, ∀ x, σ (e x) = e (g.1 x) := by
  have : IsAlgClosure ℚ alg_closure_Q := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ alg_closure_Q := IsAlgClosure.isGalois ℚ alg_closure_Q
  let _ : Algebra alg_closure_Q ℂ := e.toAlgebra
  have : IsScalarTower ℚ alg_closure_Q ℂ := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let ψ : alg_closure_Q →ₐ[ℚ] ℂ := (σ.toRingHom.comp e).toRatAlgHom
  have k : ∀ x, σ (e x) = e (ψ.restrictNormal' alg_closure_Q x) := fun x =>
    (ψ.restrictNormal_commutes alg_closure_Q x).symm
  exact ⟨⟨(ψ.restrictNormal' alg_closure_Q).toRingEquiv, fun x hx =>
    e.injective ((k x).symm.trans (hσ x hx))⟩, k⟩

theorem galois_embedding_fixed_on_base (hσ : ∀ z ∈ M, σ (e z) = e z) :
    (σ : ℂ →+* ℂ).comp (e.comp (algebraMap M alg_closure_Q)) = e.comp (algebraMap M alg_closure_Q) :=
  RingHom.ext fun z => hσ z z.2

end multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure

end

namespace multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure

open NumberField IntermediateField
section
variable (k : Type) [Field k] [NumberField k] [Algebra k alg_closure_Q]

theorem is_galois_extension_galois_automorphisms_alg_closure : IsGalois k alg_closure_Q := by
  have : Algebra.IsAlgebraic ℚ alg_closure_Q := AlgebraicClosure.isAlgebraic ℚ
  have : IsAlgClosure k alg_closure_Q := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) k⟩
  exact IsAlgClosure.isGalois k alg_closure_Q

instance : SMulCommClass (alg_closure_Q ≃ₐ[k] alg_closure_Q) (𝓞 k) (𝓞 alg_closure_Q) :=
  ⟨fun g a x => RingOfIntegers.ext (by
  rw [Algebra.smul_def, Algebra.smul_def]
  change g (algebraMap k alg_closure_Q a * x) = algebraMap k alg_closure_Q a * g x
  rw [map_mul, g.commutes])⟩

theorem algebra_is_invariant_galois :
    Algebra.IsInvariant (𝓞 k) (𝓞 alg_closure_Q) (alg_closure_Q ≃ₐ[k] alg_closure_Q) := ⟨fun x hx => by
  have := is_galois_extension_galois_automorphisms_alg_closure k
  have h1 : (x : alg_closure_Q) ∈ (⊥ : IntermediateField k alg_closure_Q) := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup ⊥, mem_fixedField_iff]
    exact fun g _ => congrArg Subtype.val (hx g)
  obtain ⟨q, hq⟩ := mem_bot.1 h1
  have h2 : IsIntegral ℤ q :=
    (isIntegral_algHom_iff (algebraMap k alg_closure_Q).toIntAlgHom
      (algebraMap k alg_closure_Q).injective).1
      (hq ▸ x.isIntegral_coe : IsIntegral ℤ (algebraMap k alg_closure_Q q))
  exact ⟨⟨q, h2⟩, RingOfIntegers.ext hq⟩⟩

theorem prime_ideals_same_under_galois_equivalence (P Q : Ideal (𝓞 alg_closure_Q)) [P.IsPrime] [Q.IsPrime]
    (h : P.under (𝓞 k) = Q.under (𝓞 k)) :
    ∃ g : alg_closure_Q ≃ₐ[k] alg_closure_Q, ∀ x : 𝓞 alg_closure_Q, x ∈ Q ↔ g • x ∈ P := by
  have := is_galois_extension_galois_automorphisms_alg_closure k
  have := algebra_is_invariant_galois k
  let _ : TopologicalSpace (𝓞 alg_closure_Q) := ⊥
  have : DiscreteTopology (𝓞 alg_closure_Q) := ⟨rfl⟩
  have : ContinuousSMul (alg_closure_Q ≃ₐ[k] alg_closure_Q) (𝓞 alg_closure_Q) :=
    continuousSMul_iff_stabilizer_isOpen.2 fun x => by
    convert stabilizer_isOpen_of_isIntegral (K := k) (x : alg_closure_Q) using 2
    ext g
    exact RingOfIntegers.ext_iff
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite
    (G := alg_closure_Q ≃ₐ[k] alg_closure_Q) P Q h
  exact ⟨g⁻¹, fun x => by rw [hg, Ideal.mem_pointwise_smul_iff_inv_smul_mem]⟩

end

end multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure

section
open multivariate_polynomial_homogeneous.proper_integral_group_scheme
namespace multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure

open CategoryTheory AlgebraicGeometry Matrix
variable {p : Fin 6 → ℂ × ℂ} {M : intermediate_field_Q_galois_automorphisms_alg_closure} {e : alg_closure_Q →+* ℂ} {B : proper_integral_group_object_etale_derivations_galois_spectrum M}
    {σ τ : RingAut ℂ}

theorem extend_ring_aut_to_complex (e : alg_closure_Q →+* ℂ) (g : RingAut alg_closure_Q) :
    ∃ σ : RingAut ℂ, ∀ z, σ (e z) = e (g z) := by
  exact extend_field_automorphism_to_complex e g

theorem algebraic_closure_of_rationals_is_countable_galois_automorphisms_alg_closure : Countable alg_closure_Q :=
  Set.countable_univ_iff.1 ((Algebraic.countable ℚ alg_closure_Q).mono
  fun x _ => (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x)

theorem pigeonhole_galois_finite_set {ι : Type} [Countable ι] (S₀ : Finset alg_closure_Q)
    (C : ι → Set (field_fixing_subgroup M))
    (h₁ : ∀ g : field_fixing_subgroup M, (∀ z ∈ S₀, g.1 z = z) → ∃ i, g ∈ C i)
    (h₂ : ∀ i (g : field_fixing_subgroup M), (∀ z ∈ S₀, g.1 z = z) → g ∉ C i → ∃ S : Finset alg_closure_Q,
      ∀ g' : field_fixing_subgroup M,
      (∀ z ∈ S₀, g'.1 z = z) → (∀ z ∈ S, g'.1 z = g.1 z) → g' ∉ C i) :
    ∃ (i : ι) (g₀ : field_fixing_subgroup M) (S : Finset alg_closure_Q), (∀ z ∈ S₀, g₀.1 z = z) ∧
      ∀ g : field_fixing_subgroup M,
      (∀ z ∈ S₀, g.1 z = z) → (∀ z ∈ S, g.1 z = g₀.1 z) → g ∈ C i := by
  classical
  have := algebraic_closure_of_rationals_is_countable_galois_automorphisms_alg_closure
  obtain ⟨i₀, -⟩ := h₁ 1 fun _ _ => rfl
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨z, hz⟩ := exists_surjective_nat (ι × alg_closure_Q)
  by_contra! H
  have st : ∀ (n : ℕ) (x : {g : field_fixing_subgroup M // ∀ z ∈ S₀, g.1 z = z} × Finset alg_closure_Q),
      ∃ y : {g : field_fixing_subgroup M // ∀ z ∈ S₀, g.1 z = z} × Finset alg_closure_Q, x.2 ⊆ y.2 ∧
        (z n).2 ∈ y.2 ∧
        (∀ a ∈ x.2, y.1.1.1 a = x.1.1.1 a) ∧ ∀ g : field_fixing_subgroup M, (∀ z ∈ S₀, g.1 z = z) →
          (∀ a ∈ y.2, g.1 a = y.1.1.1 a) → g ∉ C (z n).1 := fun n x => by
    obtain ⟨g, g1, g2, galois_factor_multiplicative⟩ := H (z n).1 x.1.1 x.2 x.1.2
    obtain ⟨S, hS⟩ := h₂ _ g g1 galois_factor_multiplicative
    exact ⟨(⟨g, g1⟩, insert (z n).2 (x.2 ∪ S)), fun a ha => by simp [ha], by simp, g2,
      fun g' a b => hS g' a fun c hc => b c (by simp [hc])⟩
  choose F f1 f2 parametric_hypotheses_imply_cardinality_bound pair_four_eq_and using st
  let x : ℕ → {g : field_fixing_subgroup M // ∀ z ∈ S₀, g.1 z = z} × Finset alg_closure_Q :=
    Nat.rec (⟨1, fun _ _ => rfl⟩, ∅) F
  have mono : ∀ n, ∀ a ∈ (x n).2, ∀ m, n ≤ m → a ∈ (x m).2 ∧ (x m).1.1.1 a = (x n).1.1.1 a :=
    fun n a ha m l => by
      induction l with
      | refl => exact ⟨ha, rfl⟩
      | step _ ih => exact ⟨f1 _ _ ih.1, (parametric_hypotheses_imply_cardinality_bound _ _ a ih.1).trans ih.2⟩
  choose G hG using fun a : alg_closure_Q => show ∃ b, ∀ᶠ m in Filter.atTop, (x m).1.1.1 a = b by
    obtain ⟨n, hn⟩ := hz (i₀, a)
    exact ⟨_, Filter.eventually_atTop.2 ⟨n + 1, fun m l =>
      (mono (n + 1) a (by simpa [hn] using f2 n (x n)) m l).2⟩⟩
  have triangular_map : ∀ a b c, ∃ g : RingAut alg_closure_Q, G a = g a ∧ G b = g b ∧ G c = g c := fun a b c =>
    ((hG a).and ((hG b).and (hG c))).exists.elim fun m k => ⟨_, k.1.symm, k.2.1.symm, k.2.2.symm⟩
  let r : alg_closure_Q →+* alg_closure_Q :=
    ⟨⟨⟨G, (triangular_map 1 1 1).elim fun g k => k.1.trans (map_one g)⟩, fun a b =>
    (triangular_map a b (a * b)).elim fun g k => by simp only [k, map_mul]⟩,
    (triangular_map 0 0 0).elim fun g k => k.1.trans (map_zero g), fun a b =>
    (triangular_map a b (a + b)).elim fun g k => by simp only [k, map_add]⟩
  let g : field_fixing_subgroup M := ⟨RingEquiv.ofBijective r
    ((AlgebraicClosure.isAlgebraic ℚ).algHom_bijective r.toRatAlgHom), fun a ha =>
      (hG a).exists.elim fun m k => k.symm.trans ((x m).1.1.2 a ha)⟩
  have g_at_base : ∀ a ∈ S₀, g.1 a = a := fun a ha =>
    (hG a).exists.elim fun m k => k.symm.trans ((x m).1.2 a ha)
  obtain ⟨i, hi⟩ := h₁ g g_at_base
  obtain ⟨n, hn⟩ := hz (i, 0)
  refine pair_four_eq_and n (x n) g g_at_base (fun a ha => ?_) (hn ▸ hi)
  obtain ⟨m, k, l⟩ := ((hG a).and (Filter.eventually_ge_atTop (n + 1))).exists
  exact k.symm.trans (mono (n + 1) a ha m l).2

end multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure

end

namespace multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure

open Complex ComplexConjugate

variable {κ N : ℕ}
variable {J : Type} [Fintype J] {d : J → Type} [∀ j, Fintype (d j)] {φ : ∀ j, ℂ → d j → ℂ}
section

theorem algebraic_element_in_image_of_embedding (ι : alg_closure_Q →+* ℂ) {x : ℂ} (h : IsAlgebraic ℚ x) :
    ∃ y, ι y = x := by
  obtain ⟨p, p0, hp⟩ := h
  refine (IsAlgClosed.splits (p.map (algebraMap ℚ alg_closure_Q))).mem_range_of_isRoot
    (Polynomial.map_ne_zero p0) ?_
  rwa [Polynomial.map_map, Subsingleton.elim (ι.comp _) (algebraMap ℚ ℂ), Polynomial.IsRoot,
    Polynomial.eval_map_algebraMap]

end

end multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure

namespace multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure

open Complex ComplexConjugate

theorem algebraic_element_in_image_of_e (e : alg_closure_Q →+* ℂ) {x : ℂ} (h : IsAlgebraic ℚ x) :
    ∃ y, e y = x := by
  let _ : Algebra alg_closure_Q ℂ := e.toAlgebra
  have : IsScalarTower ℚ alg_closure_Q ℂ := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have h1 : IsIntegral alg_closure_Q x := (h.tower_top alg_closure_Q).isIntegral
  exact minpoly.mem_range_of_degree_eq_one alg_closure_Q x
    (IsAlgClosed.degree_eq_one_of_irreducible alg_closure_Q (minpoly.irreducible h1))

end multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure

namespace multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure

variable {p : ℕ} [Fact p.Prime] {Ω Ω' : Type} [Field Ω] [Field Ω'] {e : alg_closure_Q →+* Ω}
variable [IsAlgClosed Ω]

private theorem extend_mvpolynomial_aut_to_omega [Algebra alg_closure_Q Ω] {s : Set Ω}
    (hs : IsTranscendenceBasis alg_closure_Q ((↑) : s → Ω))
    (τ : MvPolynomial s alg_closure_Q ≃+* MvPolynomial s alg_closure_Q) : ∃ ψ : RingAut Ω, ∀ q,
      ψ (MvPolynomial.aeval ((↑) : s → Ω) q) = MvPolynomial.aeval ((↑) : s → Ω) (τ q) := by
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  refine ⟨IsAlgClosure.equivOfEquiv Ω Ω (hs.1.aevalEquiv.symm.toRingEquiv.trans
    (τ.trans hs.1.aevalEquiv.toRingEquiv)), fun q => ?_⟩
  rw [← hs.1.algebraMap_aevalEquiv, ← hs.1.algebraMap_aevalEquiv,
    IsAlgClosure.equivOfEquiv_algebraMap]
  simp

theorem extend_ring_aut_to_omega (e : alg_closure_Q →+* Ω) (σ : RingAut alg_closure_Q) :
    ∃ ψ : RingAut Ω, ∀ a, ψ (e a) = e (σ a) := by
  let := e.toAlgebra
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis alg_closure_Q Ω
  obtain ⟨ψ, h⟩ := extend_mvpolynomial_aut_to_omega hs (MvPolynomial.mapEquiv s σ)
  exact ⟨ψ, fun a => by simpa using! h (MvPolynomial.C a)⟩

end multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure

namespace multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure

variable {p : ℕ} [Fact p.Prime]

theorem two_embeddings_differ_by_automorphism {Ω : Type} [Field Ω] [CharZero Ω]
    (e e' : alg_closure_Q →+* Ω) :
    ∃ σ : RingAut alg_closure_Q, ∀ z, e (σ z) = e' z := by
  have : IsAlgClosure ℚ alg_closure_Q := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ alg_closure_Q := IsAlgClosure.isGalois ℚ alg_closure_Q
  let _ : Algebra alg_closure_Q Ω := e.toAlgebra
  have : IsScalarTower ℚ alg_closure_Q Ω := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  exact ⟨(e'.toRatAlgHom.restrictNormal' alg_closure_Q).toRingEquiv,
    fun z => e'.toRatAlgHom.restrictNormal_commutes alg_closure_Q z⟩

end multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure

end
