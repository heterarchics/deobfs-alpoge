module
public import Proofs.additive_subgroup_approximation
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Algebraic.Integral

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main
open MvPolynomial

namespace option_eval_and_finiteness

private theorem finite_set_of_polynomials_with_property (σ : Type) [Finite σ] (e : ℕ) :
    {H : MvPolynomial σ ℤ | bounded_height_framework.V.algebraic_independence_bounding.bounded_height_number_field_structure e H}.Finite := by
  classical
  let mon : (σ → Fin (e + 1)) → σ →₀ ℕ := fun v => Finsupp.equivFunOnFinite.symm fun i => v i
  have h_nat_degree_bound_3 : ∀ H : MvPolynomial σ ℤ, bounded_height_framework.V.algebraic_independence_bounding.bounded_height_number_field_structure e H → ∀ a ∈ H.support, ∃ v, mon v = a :=
    fun H hH a ha => ⟨fun i => ⟨a i, Nat.lt_succ_of_le
      ((Finsupp.le_degree i a).trans ((le_totalDegree ha).trans hH.1))⟩,
      Finsupp.ext fun i => by simp [mon]⟩
  have hcoeff : ∀ H : MvPolynomial σ ℤ, bounded_height_framework.V.algebraic_independence_bounding.bounded_height_number_field_structure e H → ∀ a, (H.coeff a).natAbs ≤ 2 ^ e :=
    fun H hH a => by
    by_cases ha : a ∈ H.support
    · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha).trans hH.2
    · simp [notMem_support_iff.1 ha]
  refine Set.Finite.of_injOn (f := fun H v => H.coeff (mon v))
    (t := Set.univ.pi fun _ => Set.Icc (-(2 ^ e : ℤ)) (2 ^ e)) (fun H hH v _ => ?_)
    (fun H hH H' h_apply_27 h => ?_) (Set.Finite.pi fun _ => Set.finite_Icc _ _)
  · have := hcoeff H hH (mon v)
    exact abs_le.1 (by rw [Int.abs_eq_natAbs]; exact_mod_cast this)
  · ext a
    by_cases ha : a ∈ H.support
    · obtain ⟨v, rfl⟩ := h_nat_degree_bound_3 H hH a ha
      exact congrFun h v
    by_cases ha' : a ∈ H'.support
    · obtain ⟨v, rfl⟩ := h_nat_degree_bound_3 H' h_apply_27 a ha'
      exact congrFun h v
    rw [notMem_support_iff.1 ha, notMem_support_iff.1 ha']

private theorem aeval_homogeneous_scaling_valuation_subring_evaluation_bounds {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, total_coeff_degree]
  ring

private theorem ring_hom_commutes_with_aeval_adic_valuation_main_theorems {S S' σ F : Type} [CommRing S] [CommRing S'] [Algebra ℤ S] [Algebra ℤ S']
    [FunLike F S S'] [RingHomClass F S S']
    (φ : F) (x : σ → S)
    (H : MvPolynomial σ ℤ) : φ (aeval x H) = aeval (fun i => φ (x i)) H := by
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

variable {E : Type} [Field E] {r : ℕ} (T : Finset (Fin (r + 1)))

def eval_option_to_univariate (H : MvPolynomial (Option T) ℤ) : Polynomial (FractionRing (MvPolynomial T E)) :=
  aeval (fun o : Option T => o.elim Polynomial.X fun t =>
    Polynomial.C (algebraMap (MvPolynomial T E) (FractionRing (MvPolynomial T E)) (X t))) H

def constraint_vector (H : MvPolynomial (Option T) ℤ) (l : Fin (r + 1)) :
    MvPolynomial (Fin (r + 1)) (FractionRing (MvPolynomial T E)) :=
  aeval (fun o : Option T => o.elim (X l) fun t =>
    C (algebraMap (MvPolynomial T E) (FractionRing (MvPolynomial T E)) (X t))) H

def span_of_evaluated_family (hs : Fin (r + 1) → MvPolynomial (Option T) ℤ) :
    Ideal (MvPolynomial (Fin (r + 1)) (FractionRing (MvPolynomial T E))) :=
  Ideal.span (Set.range fun l => constraint_vector (E := E) T (hs l) l)

theorem eval_option_commutes (H : MvPolynomial (Option T) ℤ) (l : Fin (r + 1)) :
    constraint_vector (E := E) T H l = Polynomial.aeval (X l) (eval_option_to_univariate (E := E) T H) := by
  rw [eval_option_to_univariate, ring_hom_commutes_with_aeval_adic_valuation_main_theorems, constraint_vector]
  congr 2
  funext o
  cases o <;> simp [MvPolynomial.algebraMap_eq]

private theorem eval_option_as_map (H : MvPolynomial (Option T) ℤ) :
    eval_option_to_univariate (E := E) T H = Polynomial.map (algebraMap (MvPolynomial T E) (FractionRing (MvPolynomial T E)))
      (optionEquivLeft E T (MvPolynomial.map (Int.castRingHom E) H)) := by
  have : (aeval (fun o : Option T => o.elim Polynomial.X fun t =>
      Polynomial.C (algebraMap (MvPolynomial T E) (FractionRing (MvPolynomial T E)) (X t))) :
        MvPolynomial (Option T) ℤ →ₐ[ℤ] Polynomial (FractionRing (MvPolynomial T E))).toRingHom =
      (Polynomial.mapRingHom (algebraMap (MvPolynomial T E) (FractionRing (MvPolynomial T E)))).comp
        ((optionEquivLeft E T).toAlgHom.toRingHom.comp (MvPolynomial.map (Int.castRingHom E))) := by
    refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun o => ?_
    cases o <;> simp
  exact RingHom.congr_fun this H

theorem eval_option_nonzero [CharZero E] {H : MvPolynomial (Option T) ℤ} (hH : H ≠ 0) :
    eval_option_to_univariate (E := E) T H ≠ 0 := by
  intro h
  rw [eval_option_as_map] at h
  apply hH
  have h1 := Polynomial.map_injective _ (IsFractionRing.injective (MvPolynomial T E) (FractionRing (MvPolynomial T E)))
    (h.trans (Polynomial.map_zero _).symm)
  have h2 := (optionEquivLeft E T).injective (h1.trans (map_zero _).symm)
  exact MvPolynomial.map_injective _ Int.cast_injective (h2.trans (map_zero _).symm)

theorem finite_primes_above_span [CharZero E] (hs : Fin (r + 1) → MvPolynomial (Option T) ℤ) (kernel_nonzero : ∀ l, hs l ≠ 0) :
    {P : Ideal (MvPolynomial (Fin (r + 1)) (FractionRing (MvPolynomial T E))) |
      P.IsPrime ∧ span_of_evaluated_family T hs ≤ P}.Finite := by
  classical
  set I := span_of_evaluated_family (E := E) T hs
  have hX : ∀ l, IsIntegral (FractionRing (MvPolynomial T E)) (Ideal.Quotient.mk I (X l)) := fun l => by
    refine IsAlgebraic.isIntegral ⟨eval_option_to_univariate T (hs l), eval_option_nonzero T (kernel_nonzero l), ?_⟩
    rw [← Ideal.Quotient.mkₐ_eq_mk (FractionRing (MvPolynomial T E)), Polynomial.aeval_algHom_apply, ← eval_option_commutes,
      Ideal.Quotient.mkₐ_eq_mk]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨l, rfl⟩)
  haveI : Algebra.IsIntegral (FractionRing (MvPolynomial T E)) (MvPolynomial (Fin (r + 1)) (FractionRing (MvPolynomial T E)) ⧸ I) := ⟨fun a => by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    induction p using MvPolynomial.induction_on with
    | C c =>
      have := isIntegral_algebraMap (R := FractionRing (MvPolynomial T E)) (A := MvPolynomial (Fin (r + 1)) (FractionRing (MvPolynomial T E)) ⧸ I) (x := c)
      rwa [← Ideal.Quotient.mk_algebraMap, MvPolynomial.algebraMap_eq] at this
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | mul_X p l hp => rw [map_mul]; exact hp.mul (hX l)⟩
  haveI : Algebra.FiniteType (FractionRing (MvPolynomial T E)) (MvPolynomial (Fin (r + 1)) (FractionRing (MvPolynomial T E)) ⧸ I) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ _ I) (Ideal.Quotient.mkₐ_surjective _ I)
  haveI : Module.Finite (FractionRing (MvPolynomial T E)) (MvPolynomial (Fin (r + 1)) (FractionRing (MvPolynomial T E)) ⧸ I) := Algebra.IsIntegral.finite
  haveI : IsArtinianRing (MvPolynomial (Fin (r + 1)) (FractionRing (MvPolynomial T E)) ⧸ I) := IsArtinianRing.of_finite (FractionRing (MvPolynomial T E)) _
  refine (Set.finite_range fun p : PrimeSpectrum (MvPolynomial (Fin (r + 1)) (FractionRing (MvPolynomial T E)) ⧸ I) =>
    p.asIdeal.comap (Ideal.Quotient.mk I)).subset ?_
  rintro P ⟨hP, hIP⟩
  refine ⟨⟨P.map (Ideal.Quotient.mk I),
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])⟩, ?_⟩
  show Ideal.comap _ (Ideal.map _ P) = P
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
    sup_eq_left.2 hIP]

end option_eval_and_finiteness

open option_eval_and_finiteness in
theorem main_result_272 : option_eval_and_finiteness := by
  intro k _ _ r ι ρ ω G g E _ _
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  classical
  have hB : ∀ T : Finset (Fin (r + 1)), {hs : Fin (r + 1) → MvPolynomial (Option T) ℤ |
      ∀ l, hs l ≠ 0 ∧ bounded_height_framework.V.algebraic_independence_bounding.bounded_height_number_field_structure g (hs l)}.Finite :=
    fun T => (Set.Finite.pi fun _ => finite_set_of_polynomials_with_property (Option T) g).subset fun hs h l _ => (h l).2
  set Ker : Set (Ideal (MvPolynomial (Fin (r + 1)) E)) := ⋃ T : Finset (Fin (r + 1)),
    ⋃ hs ∈ {hs : Fin (r + 1) → MvPolynomial (Option T) ℤ | ∀ l, hs l ≠ 0 ∧ bounded_height_framework.V.algebraic_independence_bounding.bounded_height_number_field_structure g (hs l)},
      (fun P => P.comap (MvPolynomial.map (algebraMap E (FractionRing (MvPolynomial T E))))) ''
        {P | P.IsPrime ∧ span_of_evaluated_family T hs ≤ P} with transfer_equiv
  have hfin : Ker.Finite :=
    Set.finite_iUnion fun T => (hB T).biUnion fun hs h => (finite_primes_above_span T hs fun l => (h l).1).image _
  refine ((hfin.image fun J => {p : G.pointed_stalk_hom E | ∀ (q : MvPolynomial (Fin (r + 1)) E) (e : ℕ),
    q.IsHomogeneous e → q ∈ J → aeval p.1.rep q = 0}).preimage SetLike.coe_injective.injOn).subset ?_
  rintro lattice_reindexing_linear_maps ⟨L, _, _, _, _, δ, o, b, T, hb, -, hind, hsize, hmem⟩
  choose hs kernel_nonzero homogeneous_poly_eval_bound_galois_valuation_analytic_structure homogeneous_form_eval_diophantine_approximation_main_2 using hsize
  have hg : Function.Injective (aeval fun t : T => b t : MvPolynomial T E →ₐ[E] L) :=
    algebraicIndependent_iff_injective_aeval.1 hind
  set φ := IsFractionRing.liftAlgHom (K := FractionRing (MvPolynomial T E)) hg with hφ
  set ψ := eval₂Hom (φ : FractionRing (MvPolynomial T E) →+* L) b with hψ
  have h_phi_coeff_eq : ∀ t : T, φ (algebraMap (MvPolynomial T E) (FractionRing (MvPolynomial T E)) (X t)) = b t := fun t => by
    simp [hφ, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  have hcomap : (RingHom.ker ψ).comap (MvPolynomial.map (algebraMap E (FractionRing (MvPolynomial T E)))) =
      RingHom.ker (aeval b : MvPolynomial (Fin (r + 1)) E →ₐ[E] L) := by
    ext q
    simp only [Ideal.mem_comap, RingHom.mem_ker, RingHom.coe_coe]
    rw [hψ, coe_eval₂Hom, eval₂_map, AlgHom.comp_algebraMap, aeval_def]
  have hrel : span_of_evaluated_family T hs ≤ RingHom.ker ψ := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨l, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    simp only [constraint_vector]
    rw [ring_hom_commutes_with_aeval_adic_valuation_main_theorems]
    convert homogeneous_form_eval_diophantine_approximation_main_2 l using 3
    funext o
    cases o <;> simp [hψ, h_phi_coeff_eq]
  rw [Set.mem_preimage]
  refine ⟨RingHom.ker (aeval b : MvPolynomial (Fin (r + 1)) E →ₐ[E] L), ?_, ?_⟩
  · simp only [transfer_equiv, Set.mem_iUnion]
    exact ⟨T, hs, fun l => ⟨kernel_nonzero l, homogeneous_poly_eval_bound_galois_valuation_analytic_structure l⟩, RingHom.ker ψ, ⟨RingHom.ker_isPrime ψ, hrel⟩, hcomap⟩
  · obtain ⟨u, hu, hrep⟩ := hb.kernel_eq_image_pi_smul (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation δ)
    ext p
    simp only [Set.mem_setOf_eq, SetLike.mem_coe, hmem p, gluing_data_structure_derivation_height_main.pointed_stalk_hom.zero_preserving_map]
    refine forall_congr' fun q => forall_congr' fun e => forall_congr' fun hq => imp_congr_left ?_
    rw [RingHom.mem_ker, hrep, aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

end valuation_height_bounds_3.derivation_height_main
