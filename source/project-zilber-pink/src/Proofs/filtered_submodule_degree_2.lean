module
public import Proofs.monic_vanishing_polynomial_existence
public import Proofs.positive_m_gaussian_property
public import Proofs.gaussian_theta_good_pair

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

open bounded_height_framework.ring_localization_derivation

private def filtered_submodule_gaussian_theta_transformations (g M D : ℕ) : Submodule ℂ (localized_ring_gaussian_theta_transformations g) :=
  Submodule.span ℂ {F | F ∈ generated_subalgebra_closure g M ∧ ∃ e < D, is_polynomial_of_degree e F}

private theorem filtered_submodule_mono {M A B : ℕ} (h : A ≤ B) : filtered_submodule_gaussian_theta_transformations g M A ≤ filtered_submodule_gaussian_theta_transformations g M B :=
  Submodule.span_mono fun _ ⟨hF, e, he, hd⟩ => ⟨hF, e, he.trans_le h, hd⟩

private theorem mem_filtered_submodule_of_degree {M D e : ℕ} {F : localized_ring_gaussian_theta_transformations g} (hF : F ∈ generated_subalgebra_closure g M)
    (hd : is_polynomial_of_degree e F) (he : e < D) : F ∈ filtered_submodule_gaussian_theta_transformations g M D :=
  Submodule.subset_span ⟨hF, e, he, hd⟩

private theorem filtered_submodule_zero (g M : ℕ) : filtered_submodule_gaussian_theta_transformations g M 0 = ⊥ := by
  rw [filtered_submodule_gaussian_theta_transformations, Submodule.span_eq_bot]
  rintro _ ⟨_, e, he, _⟩
  exact absurd he (Nat.not_lt_zero e)

private theorem filtered_submodule_succ (g M D : ℕ) : filtered_submodule_gaussian_theta_transformations g M (D + 1) = filtered_submodule_gaussian_theta_transformations g M D ⊔ span_of_bounded_degree_elements g M D := by
  rw [filtered_submodule_gaussian_theta_transformations, filtered_submodule_gaussian_theta_transformations, span_of_bounded_degree_elements, ← Submodule.span_union]
  congr 1
  ext F
  simp only [Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨hF, e, he, hd⟩
    rcases Nat.lt_add_one_iff_lt_or_eq.1 he with he | rfl
    · exact Or.inl ⟨hF, e, he, hd⟩
    · exact Or.inr ⟨hF, hd⟩
  · rintro (⟨hF, e, he, hd⟩ | ⟨hF, hd⟩)
    · exact ⟨hF, e, he.trans (Nat.lt_add_one D), hd⟩
    · exact ⟨hF, D, Nat.lt_add_one D, hd⟩

private theorem filtered_submodule_finrank_bound_gaussian_theta_transformations {M C n : ℕ} (hC : ∀ d : ℕ, FiniteDimensional ℂ (span_of_bounded_degree_elements g M d) ∧
      Module.finrank ℂ (span_of_bounded_degree_elements g M d) ≤ C * (d + 1) ^ n) (D : ℕ) :
    FiniteDimensional ℂ (filtered_submodule_gaussian_theta_transformations g M D) ∧ Module.finrank ℂ (filtered_submodule_gaussian_theta_transformations g M D) ≤ D * (C * D ^ n) := by
  induction D with
  | zero =>
    rw [filtered_submodule_zero]
    exact ⟨inferInstance, by simp⟩
  | succ D ih =>
    obtain ⟨hfin, hle⟩ := ih
    obtain ⟨h_frobenius, hle'⟩ := hC D
    rw [filtered_submodule_succ]
    refine ⟨inferInstance, (Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_⟩
    have hp : D ^ n ≤ (D + 1) ^ n := Nat.pow_le_pow_left (Nat.le_succ D) n
    calc Module.finrank ℂ (filtered_submodule_gaussian_theta_transformations g M D) + Module.finrank ℂ (span_of_bounded_degree_elements g M D)
        ≤ D * (C * D ^ n) + C * (D + 1) ^ n := add_le_add hle hle'
      _ ≤ D * (C * (D + 1) ^ n) + C * (D + 1) ^ n := by gcongr
      _ = (D + 1) * (C * (D + 1) ^ n) := by ring

private theorem filtered_submodule_mul_gaussian_theta_transformations {M A B : ℕ} {F G : localized_ring_gaussian_theta_transformations g} (hF : F ∈ filtered_submodule_gaussian_theta_transformations g M A)
    (hG : G ∈ filtered_submodule_gaussian_theta_transformations g M B) : F * G ∈ filtered_submodule_gaussian_theta_transformations g M (A + B) := by
  have h : filtered_submodule_gaussian_theta_transformations g M A * filtered_submodule_gaussian_theta_transformations g M B ≤ filtered_submodule_gaussian_theta_transformations g M (A + B) := by
    rw [filtered_submodule_gaussian_theta_transformations, filtered_submodule_gaussian_theta_transformations, Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨F, ⟨hF, e, he, hd⟩, G, ⟨hG, e', coroot_commutes_with_other_e, hd'⟩, rfl⟩
    exact mem_filtered_submodule_of_degree (mul_mem hF hG) (hd.mul hd') (by omega)
  exact h (Submodule.mul_mem_mul hF hG)

private theorem one_mem_filtered_submodule_one (g M : ℕ) : (1 : localized_ring_gaussian_theta_transformations g) ∈ filtered_submodule_gaussian_theta_transformations g M 1 :=
  mem_filtered_submodule_of_degree (one_mem _) (by simpa using degree_algebraMap_eq_zero (g := g) 1) Nat.zero_lt_one

private theorem pow_mem_filtered_submodule {M D : ℕ} {F : localized_ring_gaussian_theta_transformations g} (hF : F ∈ filtered_submodule_gaussian_theta_transformations g M D) (a : ℕ) :
    F ^ a ∈ filtered_submodule_gaussian_theta_transformations g M (D * a + 1) := by
  induction a with
  | zero => simpa using one_mem_filtered_submodule_one g M
  | succ a ih =>
    rw [pow_succ]
    have h := filtered_submodule_mul_gaussian_theta_transformations ih hF
    rwa [show D * a + 1 + D = D * (a + 1) + 1 by ring] at h

private theorem exists_mem_filtered_submodule {M : ℕ} {F : localized_ring_gaussian_theta_transformations g} (hF : F ∈ adjoin_theta_series_subalgebra g M) :
    ∃ D, F ∈ filtered_submodule_gaussian_theta_transformations g M D := by
  rw [adjoin_theta_series_subalgebra] at hF
  induction hF using Algebra.adjoin_induction with
  | mem F hF =>
    obtain ⟨D, G, hG, rfl⟩ := existence_of_degree_bound_gaussian_theta_transformations g M F hF
    exact ⟨D, Submodule.sum_mem _ fun d hd => mem_filtered_submodule_of_degree (hG d).1 (hG d).2 (Finset.mem_range.1 hd)⟩
  | algebraMap c =>
    refine ⟨1, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (one_mem_filtered_submodule_one g M)
  | add F G _ _ hF hG =>
    obtain ⟨A, hA⟩ := hF
    obtain ⟨B, hB⟩ := hG
    exact ⟨A + B, add_mem (filtered_submodule_mono (Nat.le_add_right A B) hA)
      (filtered_submodule_mono (Nat.le_add_left B A) hB)⟩
  | mul F G _ _ hF hG =>
    obtain ⟨A, hA⟩ := hF
    obtain ⟨B, hB⟩ := hG
    exact ⟨A + B, filtered_submodule_mul_gaussian_theta_transformations hA hB⟩

private theorem coord_mem_filtered_submodule_two {M : ℕ} (N : integral_frame_structure g M) (i : extended_domain_as_option g) :
    N.four_point_cayley_matrix i ∈ filtered_submodule_gaussian_theta_transformations g M 2 :=
  Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _
    (mem_filtered_submodule_of_degree (eisenstein_series_in_lattice M a) (degree_of_generator M a) one_lt_two)

private theorem monomial_product_bound {M : ℕ} (N : integral_frame_structure g M) (k : ℕ)
    (f : extended_domain_as_option g → Fin (k + 1)) :
    ∏ i, N.four_point_cayley_matrix i ^ (f i : ℕ) ∈ filtered_submodule_gaussian_theta_transformations g M (Fintype.card (extended_domain_as_option g) * (2 * k + 1) + 1) := by
  classical
  have key : ∀ s : Finset (extended_domain_as_option g),
      ∏ i ∈ s, N.four_point_cayley_matrix i ^ (f i : ℕ) ∈ filtered_submodule_gaussian_theta_transformations g M (s.card * (2 * k + 1) + 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using one_mem_filtered_submodule_one g M
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      have house_pow_le_pow_house : N.four_point_cayley_matrix a ^ (f a : ℕ) ∈ filtered_submodule_gaussian_theta_transformations g M (2 * k + 1) :=
        filtered_submodule_mono (by have := (f a).is_lt; omega) (pow_mem_filtered_submodule (coord_mem_filtered_submodule_two N a) (f a))
      have h := filtered_submodule_mul_gaussian_theta_transformations house_pow_le_pow_house ih
      refine filtered_submodule_mono (le_of_eq ?_) h
      ring
  exact key Finset.univ

private theorem independence_cardinality_bound {M C : ℕ}
    (hC : ∀ d : ℕ, FiniteDimensional ℂ (span_of_bounded_degree_elements g M d) ∧
      Module.finrank ℂ (span_of_bounded_degree_elements g M d) ≤ C * (d + 1) ^ Fintype.card (upper_triangle_indices g))
    (N : integral_frame_structure g M) {ι : Type*} [Fintype ι] (y : ι → localized_ring_gaussian_theta_transformations g)
    (hy : ∀ i, y i ∈ adjoin_theta_series_subalgebra g M)
    (hind : ∀ p : ι → MvPolynomial (extended_domain_as_option g) ℂ,
      ∑ i, MvPolynomial.aeval N.four_point_cayley_matrix (p i) * y i = 0 → ∀ i, p i = 0) :
    Fintype.card ι ≤ C * (2 * Fintype.card (extended_domain_as_option g) + 1) ^ Fintype.card (extended_domain_as_option g) := by
  classical
  choose D hD using fun i => exists_mem_filtered_submodule (hy i)
  set k := ∑ i, D i with hk
  set m := Fintype.card (extended_domain_as_option g) with hm
  set n := Fintype.card (upper_triangle_indices g) with hn
  have hmn : m = n + 1 := by simp [hm, hn]
  set L := m * (2 * k + 1) + 1 + k with hL
  let v : (extended_domain_as_option g → Fin (k + 1)) × ι → localized_ring_gaussian_theta_transformations g := fun p => (∏ i, N.four_point_cayley_matrix i ^ (p.1 i : ℕ)) * y p.2
  have boolean_component_weight : ∀ p, v p ∈ filtered_submodule_gaussian_theta_transformations g M L := fun p =>
    filtered_submodule_mul_gaussian_theta_transformations (monomial_product_bound N k p.1)
      (filtered_submodule_mono (Finset.single_le_sum (fun j _ => Nat.zero_le (D j)) (Finset.mem_univ p.2)) (hD p.2))
  let e : (extended_domain_as_option g → Fin (k + 1)) → (extended_domain_as_option g →₀ ℕ) := fun f =>
    Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ)
  have he : Function.Injective e := by
    intro f f' h
    funext i
    exact Fin.ext (by simpa [e] using DFunLike.congr_fun h i)
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc p
    let q : ι → MvPolynomial (extended_domain_as_option g) ℂ := fun i => ∑ f, MvPolynomial.monomial (e f) (c (f, i))
    have hq : ∑ i, MvPolynomial.aeval N.four_point_cayley_matrix (q i) * y i = 0 := by
      rw [← hc, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Algebra.smul_def,
        mul_assoc]
      simp [e, v]
    have h := congrArg (fun r : MvPolynomial (extended_domain_as_option g) ℂ => r.coeff (e p.1)) (hind q hq p.2)
    simpa [q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, he.eq_iff] using h
  obtain ⟨hfin, hle⟩ := filtered_submodule_finrank_bound_gaussian_theta_transformations hC L
  have hw : LinearIndependent ℂ (fun p => (⟨v p, boolean_component_weight p⟩ : filtered_submodule_gaussian_theta_transformations g M L)) :=
    LinearIndependent.of_comp (filtered_submodule_gaussian_theta_transformations g M L).subtype hli
  have hcard := hw.fintype_card_le_finrank
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at hcard
  have cardinality_bound_9 : L ≤ (2 * m + 1) * (k + 1) := by rw [hL]; nlinarith
  have h1 : (k + 1) ^ m * Fintype.card ι ≤ C * L ^ m := by
    calc (k + 1) ^ m * Fintype.card ι ≤ L * (C * L ^ n) := hcard.trans hle
      _ = C * L ^ m := by rw [hmn, pow_succ]; ring
  have h2 : C * L ^ m ≤ C * (2 * m + 1) ^ m * (k + 1) ^ m := by
    rw [mul_assoc, ← mul_pow]
    gcongr
  have hpos : 0 < (k + 1) ^ m := by positivity
  have h3 : (k + 1) ^ m * Fintype.card ι ≤ (k + 1) ^ m * (C * (2 * m + 1) ^ m) := by
    calc (k + 1) ^ m * Fintype.card ι ≤ C * (2 * m + 1) ^ m * (k + 1) ^ m := h1.trans h2
      _ = (k + 1) ^ m * (C * (2 * m + 1) ^ m) := by ring
  exact Nat.le_of_mul_le_mul_left h3 hpos

universe u in
private theorem finite_module_of_bounded_independent_set {P : Type*} {A : Type u} [CommRing P] [IsDomain P] [IsIntegrallyClosed P]
    [IsNoetherianRing P] [CharZero P] [CommRing A] [IsDomain A] [Algebra P A]
    (hinj : Function.Injective (algebraMap P A)) (hint : ∀ a : A, IsIntegral P a) (n : ℕ)
    (h_factorization_13 : ∀ (ι : Type u) [Fintype ι] (y : ι → A),
      (∀ p : ι → P, ∑ i, p i • y i = 0 → ∀ i, p i = 0) → Fintype.card ι ≤ n) :
    Module.Finite P A := by
  classical
  have a_jl_decomposition : Function.Injective (algebraMap A (FractionRing A)) := IsFractionRing.injective A _
  have hPL : Function.Injective (algebraMap P (FractionRing A)) := by
    rw [IsScalarTower.algebraMap_eq P A (FractionRing A)]
    exact a_jl_decomposition.comp hinj
  have : FaithfulSMul P (FractionRing A) := (faithfulSMul_iff_algebraMap_injective _ _).2 hPL
  let _ : Algebra (FractionRing P) (FractionRing A) := FractionRing.liftAlgebra P _
  have : CharZero (FractionRing P) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective P (FractionRing P))
  have hfd : FiniteDimensional (FractionRing P) (FractionRing A) := by
    refine Module.rank_lt_aleph0_iff.1
      ((rank_le (n := n) fun s hs => ?_).trans_lt (Cardinal.natCast_lt_aleph0))
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors A) s
    choose z hz using hb
    have corollary_Q : algebraMap A (FractionRing A) b ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
    have hc := h_factorization_13 s (fun x => z x x.2) fun p hp x => ?_
    · simpa using hc
    apply IsFractionRing.injective P (FractionRing P)
    rw [map_zero]
    refine Fintype.linearIndependent_iff.1 hs (fun x => algebraMap P (FractionRing P) (p x)) ?_ x
    have h1 := congrArg (algebraMap A (FractionRing A)) hp
    rw [map_sum, map_zero] at h1
    apply mul_right_injective₀ corollary_Q
    simp only [mul_zero, Finset.mul_sum]
    rw [← h1]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Algebra.smul_def (p x), map_mul, hz x x.2, Algebra.smul_def (b : A) (x : FractionRing A),
      ← IsScalarTower.algebraMap_apply P A (FractionRing A),
      IsScalarTower.algebraMap_apply P (FractionRing P) (FractionRing A), Algebra.smul_def]
    ring
  have : Module.Finite P (integralClosure P (FractionRing A)) :=
    IsIntegralClosure.finite P (FractionRing P) (FractionRing A) (integralClosure P (FractionRing A))
  let ψ : A →ₗ[P] integralClosure P (FractionRing A) :=
    { toFun := fun a => ⟨algebraMap A (FractionRing A) a, (hint a).map (IsScalarTower.toAlgHom P A _)⟩
      map_add' := fun a b => Subtype.ext (map_add _ a b)
      map_smul' := fun r a => Subtype.ext (by
        simp [Algebra.smul_def, IsScalarTower.algebraMap_apply P A (FractionRing A)]) }
  have hψ : Function.Injective ψ := fun a b hab => a_jl_decomposition (congrArg Subtype.val hab)
  have : IsNoetherian P A := isNoetherian_of_ker_bot ψ (LinearMap.ker_eq_bot.2 hψ)
  exact Module.IsNoetherian.finite P A

private theorem finite_type_of_integral_elements {M C : ℕ}
    (hC : ∀ d : ℕ, FiniteDimensional ℂ (span_of_bounded_degree_elements g M d) ∧
      Module.finrank ℂ (span_of_bounded_degree_elements g M d) ≤ C * (d + 1) ^ Fintype.card (upper_triangle_indices g))
    (N : integral_frame_structure g M)
    (hν : ∀ y ∈ adjoin_theta_series_subalgebra g M, ∃ ν : Polynomial (MvPolynomial (extended_domain_as_option g) ℂ), ν.Monic ∧
      Polynomial.eval₂ (MvPolynomial.aeval N.four_point_cayley_matrix).toRingHom y ν = 0) :
    Algebra.FiniteType ℂ (adjoin_theta_series_subalgebra g M) := by
  classical
  have h_submodule_in_adjoin : ∀ i, N.four_point_cayley_matrix i ∈ adjoin_theta_series_subalgebra g M := fun i =>
    Subalgebra.sum_mem _ fun a _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin (eisenstein_series_in_lattice M a)) _
  let φ : MvPolynomial (extended_domain_as_option g) ℂ →ₐ[ℂ] adjoin_theta_series_subalgebra g M :=
    MvPolynomial.aeval fun i => (⟨N.four_point_cayley_matrix i, h_submodule_in_adjoin i⟩ : adjoin_theta_series_subalgebra g M)
  have hcomp : (adjoin_theta_series_subalgebra g M).val.comp φ = MvPolynomial.aeval N.four_point_cayley_matrix :=
    MvPolynomial.algHom_ext fun i => by simp [φ]
  have phi_eq_aeval : ∀ p, (φ p : localized_ring_gaussian_theta_transformations g) = MvPolynomial.aeval N.four_point_cayley_matrix p := fun p =>
    congrArg (fun ψ : MvPolynomial (extended_domain_as_option g) ℂ →ₐ[ℂ] localized_ring_gaussian_theta_transformations g => ψ p) hcomp
  have h_integral_inj_hom : Function.Injective φ := by
    intro p q hpq
    have h := congrArg (fun a : adjoin_theta_series_subalgebra g M => (a : localized_ring_gaussian_theta_transformations g)) hpq
    simp only [phi_eq_aeval] at h
    exact N.pi_z_algebraically_independent h
  let _ : Algebra (MvPolynomial (extended_domain_as_option g) ℂ) (adjoin_theta_series_subalgebra g M) := φ.toRingHom.toAlgebra
  have : IsScalarTower ℂ (MvPolynomial (extended_domain_as_option g) ℂ) (adjoin_theta_series_subalgebra g M) :=
    IsScalarTower.of_algebraMap_eq fun c => (φ.commutes c).symm
  have hint : ∀ a : adjoin_theta_series_subalgebra g M, IsIntegral (MvPolynomial (extended_domain_as_option g) ℂ) a := by
    intro a
    obtain ⟨ν, h_nat_degree_bound_3, homogeneous_form_eval_diophantine_approximation_main_2⟩ := hν a a.2
    refine ⟨ν, h_nat_degree_bound_3, Subtype.ext ?_⟩
    have h1 := Polynomial.hom_eval₂ ν (algebraMap (MvPolynomial (extended_domain_as_option g) ℂ) (adjoin_theta_series_subalgebra g M))
      (adjoin_theta_series_subalgebra g M).val.toRingHom a
    have r_exists : (adjoin_theta_series_subalgebra g M).val.toRingHom.comp (algebraMap (MvPolynomial (extended_domain_as_option g) ℂ) (adjoin_theta_series_subalgebra g M)) =
        (MvPolynomial.aeval N.four_point_cayley_matrix).toRingHom :=
      RingHom.ext phi_eq_aeval
    change (adjoin_theta_series_subalgebra g M).val.toRingHom
      (Polynomial.eval₂ (algebraMap (MvPolynomial (extended_domain_as_option g) ℂ) (adjoin_theta_series_subalgebra g M)) a ν) = 0
    rw [h1, r_exists]
    exact homogeneous_form_eval_diophantine_approximation_main_2
  have : Module.Finite (MvPolynomial (extended_domain_as_option g) ℂ) (adjoin_theta_series_subalgebra g M) :=
    finite_module_of_bounded_independent_set h_integral_inj_hom hint _ fun ι _ y hy => by
      refine independence_cardinality_bound hC N (fun i => (y i : localized_ring_gaussian_theta_transformations g)) (fun i => (y i).2) fun p hp => hy p ?_
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero, ← hp]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, MulMemClass.coe_mul]
      exact congrArg (· * (y i : localized_ring_gaussian_theta_transformations g)) (phi_eq_aeval (p i))
  exact Algebra.FiniteType.trans (S := MvPolynomial (extended_domain_as_option g) ℂ) inferInstance inferInstance

theorem finite_type_main {g M : ℕ} {c : ℝ} (hL : good_pair_condition_gaussian_theta_transformations_3 g c M) :
    Algebra.FiniteType ℂ (adjoin_theta_series_subalgebra g M) := by
  obtain ⟨N⟩ := nonempty_integral_frame hL
  obtain ⟨C, hC⟩ := graded_dimension_polynomial_bound hL
  refine finite_type_of_integral_elements hC N fun y hy => ?_
  obtain ⟨ν, δ, h_nat_degree_bound_3, -, homogeneous_form_eval_diophantine_approximation_main_2, -⟩ := integral_frame_structure.existence_of_monic_vanishing_polynomial hL N y hy
  exact ⟨ν, h_nat_degree_bound_3, homogeneous_form_eval_diophantine_approximation_main_2⟩

theorem finite_type_cyclotomic_subalgebra (h : global_uniform_bound_gaussian_theta_transformations) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M →
    Algebra.FiniteType ℂ (adjoin_theta_series_subalgebra g M) := by
  obtain ⟨c, M₀, h_continuous_bound⟩ := prop_holds_for_divisible_M h g
  exact ⟨M₀, fun M hM omega1_relation h4 => finite_type_main (h_continuous_bound M hM omega1_relation h4)⟩

private abbrev adjoin_rational_subalgebra (g M : ℕ) : Subalgebra ℚ (localized_ring_gaussian_theta_transformations g) :=
  Algebra.adjoin ℚ (Set.range (scaled_matrix_function (g := g) M))

private theorem primitive_root_8M2 {M : ℕ} (hM : 0 < M) : IsPrimitiveRoot (root_of_unity_exponential M) (8 * M ^ 2) := by
  have hN : 8 * M ^ 2 ≠ 0 := by positivity
  have h := Complex.isPrimitiveRoot_exp (8 * M ^ 2) hN
  rw [root_of_unity_exponential]
  convert h using 3
  push_cast
  ring

private theorem intermediate_field_adjoin_coeq {M : ℕ} (hM : 0 < M) (k : IntermediateField.adjoin ℚ {root_of_unity_exponential M}) :
    (k : ℂ) ∈ Algebra.adjoin ℚ {root_of_unity_exponential M} := by
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    ((primitive_root_8M2 hM).isIntegral (by positivity)).tower_top.isAlgebraic]
  exact k.2

private theorem adjoin_element_in_subalgebra {M : ℕ} {S : Subalgebra ℚ (localized_ring_gaussian_theta_transformations g)}
    (hS : algebraMap ℂ (localized_ring_gaussian_theta_transformations g) (root_of_unity_exponential M) ∈ S) {k : ℂ} (hk : k ∈ Algebra.adjoin ℚ {root_of_unity_exponential M}) :
    algebraMap ℂ (localized_ring_gaussian_theta_transformations g) k ∈ S := by
  induction hk using Algebra.adjoin_induction with
  | mem k hk => rwa [Set.mem_singleton_iff.1 hk]
  | algebraMap q =>
    rw [← IsScalarTower.algebraMap_apply]
    exact S.algebraMap_mem q
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb

private theorem span_adjoin_rational {M : ℕ} (hM : 0 < M) {T : Set (localized_ring_gaussian_theta_transformations g)} (hT : T ⊆ generated_subalgebra_closure g M)
    {y : localized_ring_gaussian_theta_transformations g} (hy : y ∈ generated_subalgebra_closure g M) (hyT : y ∈ Submodule.span ℂ T) :
    y ∈ Submodule.span (IntermediateField.adjoin ℚ {root_of_unity_exponential M}) T := by
  classical
  set K := IntermediateField.adjoin ℚ {root_of_unity_exponential M}
  obtain ⟨b, h_ball_bound_3, h_deformation, hli⟩ := exists_linearIndependent K T
  by_contra hnot
  rw [← h_deformation] at hnot
  have hyb : y ∉ b := fun h => hnot (Submodule.subset_span h)
  have h_ring_extension : LinearIndepOn K id (insert y b) := (linearIndepOn_id_insert hyb).2 ⟨hli, hnot⟩
  have hmem : ∀ x : (insert y b : Set (localized_ring_gaussian_theta_transformations g)), (x : localized_ring_gaussian_theta_transformations g) ∈ generated_subalgebra_closure g M := by
    rintro ⟨x, hx | hx⟩
    · exact hx ▸ hy
    · exact hT (h_ball_bound_3 hx)
  have hC : LinearIndepOn ℂ id (insert y b) := positive_M_implies_property hM _ _ hmem h_ring_extension
  refine ((linearIndepOn_id_insert hyb).1 hC).2 ((Submodule.span_le.2 fun x hx => ?_) hyT)
  have hx : x ∈ Submodule.span K b := h_deformation ▸ Submodule.subset_span hx
  exact Submodule.span_le_restrictScalars K ℂ b hx

private theorem integral_from_polynomial_relation_gaussian_theta_transformations_3 {R B : Type*} [CommRing R] [CommRing B] [Algebra R B] {y : B} {m : ℕ}
    (c : ℕ → B) (hc : ∀ i, c i ∈ integralClosure R B) (hy : y ^ m = ∑ i ∈ Finset.range m, c i * y ^ i) :
    IsIntegral R y := by
  let c' : Fin m → integralClosure R B := fun j => -⟨c j, hc j⟩
  have hyA : IsIntegral (integralClosure R B) y := by
    refine ⟨Polynomial.X ^ m + ∑ j : Fin m, Polynomial.C (c' j) * Polynomial.X ^ (j : ℕ),
      Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt c'), ?_⟩
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
      Polynomial.eval₂_C]
    rw [hy, Finset.sum_range, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    change c j * y ^ (j : ℕ) + ((-⟨c j, hc j⟩ : integralClosure R B) : B) * y ^ (j : ℕ) = 0
    rw [NegMemClass.coe_neg, neg_mul, add_neg_cancel]
  exact isIntegral_trans y hyA

private theorem integral_closure_membership_gaussian_theta_transformations {M : ℕ} (hM : 0 < M) (N : integral_frame_structure g M)
    (hν : ∀ y ∈ adjoin_theta_series_subalgebra g M, ∃ ν : Polynomial (MvPolynomial (extended_domain_as_option g) ℂ), ν.Monic ∧
      Polynomial.eval₂ (MvPolynomial.aeval N.four_point_cayley_matrix).toRingHom y ν = 0)
    {y : localized_ring_gaussian_theta_transformations g} (hy : y ∈ generated_subalgebra_closure g M) : y ∈ integralClosure (adjoin_rational_subalgebra g M) (localized_ring_gaussian_theta_transformations g) := by
  classical
  obtain ⟨ν, h_nat_degree_bound_3, homogeneous_form_eval_diophantine_approximation_main_2⟩ := hν y (Algebra.subset_adjoin hy)
  set m := ν.natDegree
  have adjoin_subset_closure : (adjoin_rational_subalgebra g M : Set (localized_ring_gaussian_theta_transformations g)) ⊆ generated_subalgebra_closure g M :=
    Algebra.adjoin_le (by rintro _ ⟨a, rfl⟩; exact eisenstein_series_in_lattice M a)
  have group_convolution_form : ∀ p : MvPolynomial (extended_domain_as_option g) ℂ,
      MvPolynomial.aeval N.four_point_cayley_matrix p ∈ Submodule.span ℂ (adjoin_rational_subalgebra g M : Set (localized_ring_gaussian_theta_transformations g)) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ c (Submodule.subset_span (one_mem _))
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, MvPolynomial.aeval_X]
      have hf : N.four_point_cayley_matrix i ∈ Submodule.span ℂ (adjoin_rational_subalgebra g M : Set (localized_ring_gaussian_theta_transformations g)) :=
        Submodule.sum_mem _ fun a _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span (Algebra.subset_adjoin ⟨a, rfl⟩))
      have h := Submodule.mul_mem_mul hp hf
      rw [Submodule.span_mul_span] at h
      refine Submodule.span_mono ?_ h
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact mul_mem ha hb
  let T : Set (localized_ring_gaussian_theta_transformations g) := {z | ∃ r ∈ adjoin_rational_subalgebra g M, ∃ i < m, z = r * y ^ i}
  have hT : T ⊆ generated_subalgebra_closure g M := by
    rintro _ ⟨r, hr, i, -, rfl⟩
    exact mul_mem (adjoin_subset_closure hr) (pow_mem hy i)
  have span_adjoin_property : ∀ z ∈ Submodule.span ℂ (adjoin_rational_subalgebra g M : Set (localized_ring_gaussian_theta_transformations g)), ∀ i < m,
      z * y ^ i ∈ Submodule.span ℂ T := by
    intro z hz i hi
    induction hz using Submodule.span_induction with
    | mem r hr => exact Submodule.subset_span ⟨r, hr, i, hi, rfl⟩
    | zero => rw [zero_mul]; exact zero_mem _
    | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
    | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha
  have hyT : y ^ m ∈ Submodule.span ℂ T := by
    rw [h_nat_degree_bound_3.as_sum, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum] at homogeneous_form_eval_diophantine_approximation_main_2
    rw [eq_neg_of_add_eq_zero_left homogeneous_form_eval_diophantine_approximation_main_2]
    refine neg_mem (Submodule.sum_mem _ fun i hi => ?_)
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
    exact span_adjoin_property _ (group_convolution_form _) i (Finset.mem_range.1 hi)
  have y_hyp := span_adjoin_rational hM hT (pow_mem hy m) hyT
  have hRA : ∀ r ∈ adjoin_rational_subalgebra g M, r ∈ integralClosure (adjoin_rational_subalgebra g M) (localized_ring_gaussian_theta_transformations g) :=
    fun r hr => isIntegral_algebraMap (x := (⟨r, hr⟩ : adjoin_rational_subalgebra g M))
  have root_in_integral_closure : algebraMap ℂ (localized_ring_gaussian_theta_transformations g) (root_of_unity_exponential M) ∈ integralClosure (adjoin_rational_subalgebra g M) (localized_ring_gaussian_theta_transformations g) := by
    have h := ((primitive_root_8M2 hM).isIntegral (by positivity)).map
      (algebraMap ℂ (localized_ring_gaussian_theta_transformations g)).toIntAlgHom
    exact h.tower_top
  have hsum : ∀ z ∈ Submodule.span (IntermediateField.adjoin ℚ {root_of_unity_exponential M}) T,
      ∃ c : ℕ → localized_ring_gaussian_theta_transformations g, (∀ i, c i ∈ integralClosure (adjoin_rational_subalgebra g M) (localized_ring_gaussian_theta_transformations g)) ∧
        z = ∑ i ∈ Finset.range m, c i * y ^ i := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨r, hr, i, hi, rfl⟩ := hz
      refine ⟨fun j => if j = i then r else 0, fun j => ?_, ?_⟩
      · show (if j = i then r else 0) ∈ integralClosure (adjoin_rational_subalgebra g M) (localized_ring_gaussian_theta_transformations g)
        split_ifs
        · exact hRA r hr
        · exact zero_mem _
      · simp [Finset.mem_range.2 hi]
    | zero => exact ⟨0, fun _ => zero_mem _, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨c, hc, rfl⟩ := ha
      obtain ⟨c', hc', rfl⟩ := hb
      exact ⟨c + c', fun i => add_mem (hc i) (hc' i), by simp [add_mul, Finset.sum_add_distrib]⟩
    | smul k a _ ha =>
      obtain ⟨c, hc, rfl⟩ := ha
      have hk : algebraMap ℂ (localized_ring_gaussian_theta_transformations g) (k : ℂ) ∈ integralClosure (adjoin_rational_subalgebra g M) (localized_ring_gaussian_theta_transformations g) :=
        adjoin_element_in_subalgebra (S := (integralClosure (adjoin_rational_subalgebra g M) (localized_ring_gaussian_theta_transformations g)).restrictScalars ℚ) root_in_integral_closure
          (intermediate_field_adjoin_coeq hM k)
      refine ⟨fun i => algebraMap ℂ (localized_ring_gaussian_theta_transformations g) (k : ℂ) * c i, fun i => mul_mem hk (hc i), ?_⟩
      change algebraMap ℂ (localized_ring_gaussian_theta_transformations g) (k : ℂ) * _ = _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
  obtain ⟨c, hc, h_smul_eq⟩ := hsum _ y_hyp
  exact integral_from_polynomial_relation_gaussian_theta_transformations_3 c hc h_smul_eq

private theorem finite_generating_set_exists_gaussian_theta_transformations {M : ℕ} (hM : 0 < M) (hfin : Algebra.FiniteType ℂ (adjoin_theta_series_subalgebra g M)) :
    ∃ G : Finset (localized_ring_gaussian_theta_transformations g), (G : Set (localized_ring_gaussian_theta_transformations g)) ⊆ generated_subalgebra_closure g M ∧
      generated_subalgebra_closure g M ≤ Algebra.adjoin ℚ (G : Set (localized_ring_gaussian_theta_transformations g)) := by
  classical
  obtain ⟨t, ht⟩ := hfin.out
  have h_deformation : ∀ a : adjoin_theta_series_subalgebra g M, ∃ T : Finset (localized_ring_gaussian_theta_transformations g), (T : Set (localized_ring_gaussian_theta_transformations g)) ⊆ generated_subalgebra_closure g M ∧
      (a : localized_ring_gaussian_theta_transformations g) ∈ Submodule.span ℂ (T : Set (localized_ring_gaussian_theta_transformations g)) := by
    intro a
    have ha : (a : localized_ring_gaussian_theta_transformations g) ∈ Algebra.adjoin ℂ (generated_subalgebra_closure g M : Set (localized_ring_gaussian_theta_transformations g)) := a.2
    have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation : Submonoid.closure (generated_subalgebra_closure g M : Set (localized_ring_gaussian_theta_transformations g)) = (generated_subalgebra_closure g M).toSubmonoid :=
      Submonoid.closure_eq (generated_subalgebra_closure g M).toSubmonoid
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation] at ha
    exact Submodule.mem_span_finite_of_mem_span ha
  choose T hT last_component_6 using h_deformation
  set S := t.biUnion T
  have hS : (S : Set (localized_ring_gaussian_theta_transformations g)) ⊆ generated_subalgebra_closure g M := by
    intro x hx
    obtain ⟨a, -, hxa⟩ := Finset.mem_biUnion.1 hx
    exact hT a hxa
  have hCS : adjoin_theta_series_subalgebra g M ≤ Algebra.adjoin ℂ (S : Set (localized_ring_gaussian_theta_transformations g)) := by
    intro y hy
    have hy' : (⟨y, hy⟩ : adjoin_theta_series_subalgebra g M) ∈ Algebra.adjoin ℂ (t : Set (adjoin_theta_series_subalgebra g M)) :=
      ht ▸ Algebra.mem_top
    have is_unit_preserved_under_ring_map : y ∈ (Algebra.adjoin ℂ (t : Set (adjoin_theta_series_subalgebra g M))).map (adjoin_theta_series_subalgebra g M).val :=
      Subalgebra.mem_map.2 ⟨_, hy', rfl⟩
    rw [AlgHom.map_adjoin] at is_unit_preserved_under_ring_map
    refine Algebra.adjoin_le ?_ is_unit_preserved_under_ring_map
    rintro _ ⟨a, ha, rfl⟩
    exact (Submodule.span_le (p := Subalgebra.toSubmodule (Algebra.adjoin ℂ (S : Set (localized_ring_gaussian_theta_transformations g))))).2
      (fun x hx => Algebra.subset_adjoin (Finset.mem_biUnion.2 ⟨a, ha, hx⟩)) (last_component_6 a)
  set ζ := algebraMap ℂ (localized_ring_gaussian_theta_transformations g) (root_of_unity_exponential M)
  refine ⟨insert ζ S, ?_, ?_⟩
  · rw [Finset.coe_insert]
    exact Set.insert_subset (constant_in_lattice M) hS
  have h_closure_bound : Submonoid.closure (S : Set (localized_ring_gaussian_theta_transformations g)) ≤
      (Algebra.adjoin ℚ ((insert ζ S : Finset (localized_ring_gaussian_theta_transformations g)) : Set (localized_ring_gaussian_theta_transformations g))).toSubmonoid :=
    Submonoid.closure_le.2 fun x hx => Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_insert_of_mem hx))
  have hζ : ζ ∈ Algebra.adjoin ℚ ((insert ζ S : Finset (localized_ring_gaussian_theta_transformations g)) : Set (localized_ring_gaussian_theta_transformations g)) :=
    Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_insert_self ζ S))
  intro y hy
  have h_c_exists_2 : y ∈ Algebra.adjoin ℂ (S : Set (localized_ring_gaussian_theta_transformations g)) := hCS (Algebra.subset_adjoin hy)
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at h_c_exists_2
  obtain ⟨U, h_mem_set_2, hyU⟩ := Submodule.mem_span_finite_of_mem_span h_c_exists_2
  have h_subset_closure : (U : Set (localized_ring_gaussian_theta_transformations g)) ⊆ generated_subalgebra_closure g M := fun x hx =>
    (Submonoid.closure_le.2 hS : Submonoid.closure (S : Set (localized_ring_gaussian_theta_transformations g)) ≤ (generated_subalgebra_closure g M).toSubmonoid) (h_mem_set_2 hx)
  have y_hyp := span_adjoin_rational hM h_subset_closure hy hyU
  clear hy h_c_exists_2 hyU
  induction y_hyp using Submodule.span_induction with
  | mem x hx => exact h_closure_bound (h_mem_set_2 hx)
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul k x _ hx =>
    change algebraMap ℂ (localized_ring_gaussian_theta_transformations g) (k : ℂ) * x ∈ _
    exact mul_mem (adjoin_element_in_subalgebra hζ (intermediate_field_adjoin_coeq hM k)) hx

theorem condition_implies_property_gaussian_theta_transformations {g M : ℕ} {c : ℝ} (hL : good_pair_condition_gaussian_theta_transformations_3 g c M) : finite_generation_property_gaussian_theta_transformations g M := by
  classical
  have omega1_relation : 0 < M := hL.to_nat_primrec
  obtain ⟨N⟩ := nonempty_integral_frame hL
  have hν : ∀ y ∈ adjoin_theta_series_subalgebra g M, ∃ ν : Polynomial (MvPolynomial (extended_domain_as_option g) ℂ), ν.Monic ∧
      Polynomial.eval₂ (MvPolynomial.aeval N.four_point_cayley_matrix).toRingHom y ν = 0 := fun y hy => by
    obtain ⟨ν, δ, h_nat_degree_bound_3, -, homogeneous_form_eval_diophantine_approximation_main_2, -⟩ := integral_frame_structure.existence_of_monic_vanishing_polynomial hL N y hy
    exact ⟨ν, h_nat_degree_bound_3, homogeneous_form_eval_diophantine_approximation_main_2⟩
  obtain ⟨G, all_evals_vanish_3, h_smul_collinear⟩ := finite_generating_set_exists_gaussian_theta_transformations omega1_relation (finite_type_main hL)
  obtain ⟨s, hs⟩ := fg_adjoin_of_finite (R := adjoin_rational_subalgebra g M) G.finite_toSet
    fun x hx => integral_closure_membership_gaussian_theta_transformations omega1_relation N hν (all_evals_vanish_3 hx)
  refine ⟨s, ?_⟩
  rw [hs, Subalgebra.coe_toSubmodule]
  ext y
  constructor
  · intro hy
    have hsub : (G : Set (localized_ring_gaussian_theta_transformations g)) ⊆
        ((Algebra.adjoin (adjoin_rational_subalgebra g M) (G : Set (localized_ring_gaussian_theta_transformations g))).restrictScalars ℚ : Set (localized_ring_gaussian_theta_transformations g)) :=
      Algebra.subset_adjoin
    exact Algebra.adjoin_le hsub (h_smul_collinear hy)
  · intro hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx => exact all_evals_vanish_3 hx
    | algebraMap r =>
      exact Algebra.adjoin_le (by rintro _ ⟨a, rfl⟩; exact eisenstein_series_in_lattice M a) r.2
    | add a b _ _ ha hb => exact add_mem ha hb
    | mul a b _ _ ha hb => exact mul_mem ha hb

theorem eventual_property_for_divisible_M (h : global_uniform_bound_gaussian_theta_transformations) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M →
    finite_generation_property_gaussian_theta_transformations g M := by
  obtain ⟨c, M₀, h_continuous_bound⟩ := prop_holds_for_divisible_M h g
  exact ⟨M₀, fun M hM omega1_relation h4 => condition_implies_property_gaussian_theta_transformations (h_continuous_bound M hM omega1_relation h4)⟩

end bounded_height_framework.gaussian_theta_transformations
