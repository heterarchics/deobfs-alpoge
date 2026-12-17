module
public import Proofs.graded_flatness_complex
public import Proofs.mv_poly_add_monoid_algebra_embedding
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Flat.Stability

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.hahn_series_homogeneous

open MvPolynomial graded_complex mv_poly_nonneg_support_embedding

variable {ι B : Type*} [CommRing B]

section Ring

variable [DecidableEq ι] [Fintype ι]

private def finsupp_indicator (J : Finset ι) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => if i ∈ J then 1 else 0

private def monomial_product_vars (J : Finset ι) : MvPolynomial ι B := monomial (finsupp_indicator J) 1

private theorem monomial_product_vars_pow (J : Finset ι) (N : ℕ) :
    (monomial_product_vars J : MvPolynomial ι B) ^ N = monomial (N • finsupp_indicator J) 1 := by
  rw [monomial_product_vars, monomial_pow, one_pow]

private theorem monomial_pow_eq_single (J : Finset ι) (N : ℕ) :
    mv_polynomial_to_add_monoid_algebra_hom ι B (monomial_product_vars J ^ N) = AddMonoidAlgebra.single (indicator_const_x J N) 1 := by
  rw [monomial_product_vars_pow, monomial_image_eq_single]
  congr 1
  funext i
  by_cases hi : i ∈ J <;> simp [finsupp_to_int_function_hom, finsupp_indicator, indicator_const_x, hi]

private theorem variable_divides_monomial_product {J : Finset ι} {i : ι} (hi : i ∈ J) :
    X i ∣ (monomial_product_vars J : MvPolynomial ι B) :=
  X_dvd_monomial.2 (Or.inr (by simp [finsupp_indicator, hi]))

variable (𝔞 : Ideal (MvPolynomial ι B)) (c : ι) (J : Finset ι)

private abbrev localization_away_quotient_Xc := Localization.Away (Ideal.Quotient.mk 𝔞 (X c))

private abbrev localization_away_quotient_monomial := Localization.Away
  (algebraMap (MvPolynomial ι B ⧸ 𝔞) (localization_away_quotient_Xc 𝔞 c) (Ideal.Quotient.mk 𝔞 (monomial_product_vars J)))

private def alg_hom_to_localized_ring : MvPolynomial ι B →ₐ[B] localization_away_quotient_monomial 𝔞 c J :=
  (IsScalarTower.toAlgHom B (localization_away_quotient_Xc 𝔞 c) (localization_away_quotient_monomial 𝔞 c J)).comp
    ((IsScalarTower.toAlgHom B (MvPolynomial ι B ⧸ 𝔞) (localization_away_quotient_Xc 𝔞 c)).comp
      (Ideal.Quotient.mkₐ B 𝔞))

private theorem alg_hom_factors_through_maps (p : MvPolynomial ι B) :
    alg_hom_to_localized_ring 𝔞 c J p = algebraMap (localization_away_quotient_Xc 𝔞 c) (localization_away_quotient_monomial 𝔞 c J)
      (algebraMap (MvPolynomial ι B ⧸ 𝔞) (localization_away_quotient_Xc 𝔞 c) (Ideal.Quotient.mk 𝔞 p)) :=
  rfl

variable {J} in
private theorem variable_is_unit_in_localization {i : ι} (hi : i ∈ J) : IsUnit (alg_hom_to_localized_ring 𝔞 c J (X i)) := by
  refine isUnit_of_dvd_unit (map_dvd _ (variable_divides_monomial_product hi)) ?_
  rw [alg_hom_factors_through_maps]
  exact IsLocalization.Away.algebraMap_isUnit _

private def monomial_lattice_map (a : ι → ℤ) : localization_away_quotient_monomial 𝔞 c J :=
  ∏ i, if h : i ∈ J then ↑((variable_is_unit_in_localization 𝔞 c h).unit ^ a i)
    else alg_hom_to_localized_ring 𝔞 c J (X i) ^ (a i).toNat

private theorem monomial_lattice_map_zero : monomial_lattice_map 𝔞 c J 0 = 1 := by
  simp [monomial_lattice_map]

variable {J} in
private theorem monomial_lattice_map_additive {a b : ι → ℤ} (ha : ∀ i ∉ J, 0 ≤ a i)
    (hb : ∀ i ∉ J, 0 ≤ b i) :
    monomial_lattice_map 𝔞 c J (a + b) = monomial_lattice_map 𝔞 c J a * monomial_lattice_map 𝔞 c J b := by
  rw [monomial_lattice_map, monomial_lattice_map, monomial_lattice_map, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ J
  · simp [h, zpow_add]
  · simp only [h, dite_false, Pi.add_apply, Int.toNat_add (ha i h) (hb i h), pow_add]

variable {J} in
private theorem monomial_lattice_map_inverse {a : ι → ℤ} (ha : ∀ i ∉ J, a i = 0) :
    monomial_lattice_map 𝔞 c J (-a) * monomial_lattice_map 𝔞 c J a = 1 := by
  rw [← monomial_lattice_map_additive _ _ (fun i hi => by simp [ha i hi]) (fun i hi => (ha i hi).ge),
    neg_add_cancel, monomial_lattice_map_zero]

private theorem monomial_lattice_map_finsupp (d : ι →₀ ℕ) :
    monomial_lattice_map 𝔞 c J (finsupp_to_int_function_hom ι d) = alg_hom_to_localized_ring 𝔞 c J (monomial d 1) := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod,
    monomial_lattice_map]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ J
  · simp [h, finsupp_to_int_function_hom]
  · simp [h, finsupp_to_int_function_hom]

private def add_monoid_algebra_to_localized : add_monoid_algebra_int_indexed ι B →ₗ[B] localization_away_quotient_monomial 𝔞 c J :=
  Finsupp.linearCombination B (monomial_lattice_map 𝔞 c J) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv B).toLinearMap

private theorem linear_map_coeff_sum (f : add_monoid_algebra_int_indexed ι B) :
    add_monoid_algebra_to_localized 𝔞 c J f = f.coeff.sum fun a r => r • monomial_lattice_map 𝔞 c J a := by
  simp [add_monoid_algebra_to_localized, Finsupp.linearCombination_apply]

private theorem linear_map_single (a : ι → ℤ) (r : B) :
    add_monoid_algebra_to_localized 𝔞 c J (AddMonoidAlgebra.single a r) = r • monomial_lattice_map 𝔞 c J a := by
  simp [add_monoid_algebra_to_localized]

variable {J} in
private theorem linear_map_mul {f g : add_monoid_algebra_int_indexed ι B} (hf : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 J f) (hg : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 J g) :
    add_monoid_algebra_to_localized 𝔞 c J (f * g) = add_monoid_algebra_to_localized 𝔞 c J f * add_monoid_algebra_to_localized 𝔞 c J g := by
  rw [AddMonoidAlgebra.mul_def, map_finsuppSum, linear_map_coeff_sum, linear_map_coeff_sum,
    Finsupp.sum_mul]
  refine Finsupp.sum_congr fun a ha => ?_
  rw [map_finsuppSum, Finsupp.mul_sum]
  refine Finsupp.sum_congr fun b hb => ?_
  rw [linear_map_single, monomial_lattice_map_additive _ _ (fun i hi => hf a ha i hi)
    (fun i hi => hg b hb i hi), smul_mul_smul_comm]

private theorem initial_map_preserves_embedding (p : MvPolynomial ι B) :
    add_monoid_algebra_to_localized 𝔞 c J (mv_polynomial_to_add_monoid_algebra_hom ι B p) = alg_hom_to_localized_ring 𝔞 c J p := by
  induction p using MvPolynomial.induction_on' with
  | monomial d r =>
    rw [monomial_image_eq_single, linear_map_single, monomial_lattice_map_finsupp, ← map_smul,
      smul_monomial, smul_eq_mul, mul_one]
  | add p q hp hq => simp only [map_add, hp, hq]

variable {J} in
private theorem initial_map_monomial_product {a : ι → ℤ} (ha : ∀ i ∉ J, 0 ≤ a i)
    (p : MvPolynomial ι B) :
    add_monoid_algebra_to_localized 𝔞 c J (AddMonoidAlgebra.single a 1 * mv_polynomial_to_add_monoid_algebra_hom ι B p) =
      monomial_lattice_map 𝔞 c J a * alg_hom_to_localized_ring 𝔞 c J p := by
  rw [linear_map_mul _ _ (single_satisfies_predicate ha 1) (image_has_finite_support_subset J p), linear_map_single,
    one_smul, initial_map_preserves_embedding]

end Ring

section reduction_problem_data

variable [DecidableEq ι] [Fintype ι] (𝔞 : Ideal (MvPolynomial ι B)) (c : ι) {J : Finset ι}

private theorem power_transfer_between_sets (hc : c ∈ J) {q : MvPolynomial ι B}
    (hq : alg_hom_to_localized_ring 𝔞 c J q = 0) : ∃ K : ℕ, monomial_product_vars J ^ K * q ∈ 𝔞 := by
  rw [alg_hom_factors_through_maps, IsLocalization.map_eq_zero_iff (Submonoid.powers (algebraMap
    (MvPolynomial ι B ⧸ 𝔞) (localization_away_quotient_Xc 𝔞 c) (Ideal.Quotient.mk 𝔞 (monomial_product_vars J))))] at hq
  obtain ⟨⟨_, hm⟩, integrality_iff_real_cast⟩ := hq
  obtain ⟨n, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.1 hm
  have hn : algebraMap (MvPolynomial ι B ⧸ 𝔞) (localization_away_quotient_Xc 𝔞 c)
      (Ideal.Quotient.mk 𝔞 (monomial_product_vars J ^ n * q)) = 0 := by
    rwa [map_mul, map_pow, map_mul, map_pow]
  rw [IsLocalization.map_eq_zero_iff (Submonoid.powers (Ideal.Quotient.mk 𝔞 (X c)))] at hn
  obtain ⟨⟨_, hk⟩, nat_degree_le_k⟩ := hn
  obtain ⟨k, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.1 hk
  have term_jeixtu : X c ^ k * (monomial_product_vars J ^ n * q) ∈ 𝔞 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_pow]
    exact nat_degree_le_k
  obtain ⟨t, ht⟩ := pow_dvd_pow_of_dvd (variable_divides_monomial_product (B := B) hc) k
  refine ⟨k + n, ?_⟩
  have : monomial_product_vars J ^ (k + n) * q = t * (X c ^ k * (monomial_product_vars J ^ n * q)) := by
    rw [pow_add, ht]
    ring
  rw [this]
  exact 𝔞.mul_mem_left t term_jeixtu

private theorem initial_map_surjective (hc : c ∈ J) (y : localization_away_quotient_monomial 𝔞 c J) :
    ∃ f, renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 J f ∧ add_monoid_algebra_to_localized 𝔞 c J f = y := by
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (algebraMap (MvPolynomial ι B ⧸ 𝔞)
    (localization_away_quotient_Xc 𝔞 c) (Ideal.Quotient.mk 𝔞 (monomial_product_vars J))) y
  obtain ⟨m, r, hr⟩ := IsLocalization.Away.surj (Ideal.Quotient.mk 𝔞 (X c)) a
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective r
  set b : ι →₀ ℕ := n • finsupp_indicator J + Finsupp.single c m
  have hb : ∀ i ∉ J, finsupp_to_int_function_hom ι b i = 0 := fun i hi => by
    have hci : c ≠ i := fun h => hi (h ▸ hc)
    simp [finsupp_to_int_function_hom, b, finsupp_indicator, hi, hci]
  have h_nat_degree_bound_3 : (monomial b 1 : MvPolynomial ι B) = monomial_product_vars J ^ n * X c ^ m := by
    rw [monomial_product_vars_pow, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
  have hy : y * alg_hom_to_localized_ring 𝔞 c J (monomial b 1) = alg_hom_to_localized_ring 𝔞 c J q := by
    rw [h_nat_degree_bound_3, map_mul, map_pow, map_pow, alg_hom_factors_through_maps, alg_hom_factors_through_maps, ← mul_assoc, ha,
      ← map_pow, ← map_mul, hr, alg_hom_factors_through_maps]
  refine ⟨AddMonoidAlgebra.single (-finsupp_to_int_function_hom ι b) 1 * mv_polynomial_to_add_monoid_algebra_hom ι B q,
    mul_single_nonneg_preserves_support (fun i hi => by simp [hb i hi]) (image_has_finite_support_subset J q), ?_⟩
  rw [initial_map_monomial_product _ _ (fun i hi => by simp [hb i hi]), ← hy,
    ← monomial_lattice_map_finsupp, mul_left_comm, monomial_lattice_map_inverse _ _ hb, mul_one]

end reduction_problem_data

section Complex

variable [DecidableEq ι] [Fintype ι] (C : graded_complex ι B) (J : Finset ι)

private def componentwise_J_membership_submodule (n : ℕ) : Submodule B (Fin n → add_monoid_algebra_int_indexed ι B) :=
  Submodule.pi Set.univ fun _ => nonneg_outside_J_submodule J

omit [DecidableEq ι] [Fintype ι] in
private theorem mem_componentwise_submodule_iff {J : Finset ι} {n : ℕ} {v : Fin n → add_monoid_algebra_int_indexed ι B} :
    v ∈ componentwise_J_membership_submodule J n ↔ ∀ l, renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 J (v l) := by
  simp [componentwise_J_membership_submodule, Submodule.mem_pi, submodule_membership_iff]

private abbrev diff_matrix_linear_map_graded_flatness_complex :
    (Fin (C.rank 1) → add_monoid_algebra_int_indexed ι B) →ₗ[B] (Fin (C.rank 0) → add_monoid_algebra_int_indexed ι B) :=
  (Matrix.mulVecLin ((C.diff 0).map (mv_polynomial_to_add_monoid_algebra_hom ι B))).restrictScalars B

private abbrev quotient_module_def_graded_flatness_complex :=
  componentwise_J_membership_submodule J (C.rank 0) ⧸ (Submodule.map (diff_matrix_linear_map_graded_flatness_complex C) (componentwise_J_membership_submodule J (C.rank 1))).comap
    (componentwise_J_membership_submodule J (C.rank 0)).subtype

omit [DecidableEq ι] [Fintype ι] in
private theorem diff_map_commutes_with_smul (s : add_monoid_algebra_int_indexed ι B)
    (p : Fin (C.rank 1) → MvPolynomial ι B) :
    diff_matrix_linear_map_graded_flatness_complex C (s • (mv_polynomial_to_add_monoid_algebra_hom ι B ∘ p)) = s • (mv_polynomial_to_add_monoid_algebra_hom ι B ∘ (C.diff 0).mulVec p) := by
  funext k
  simp [RingHom.map_mulVec]

variable (𝔞 : Ideal (MvPolynomial ι B)) (c : ι)

private abbrev initial_composition_linear_map :
    (Fin (C.rank 0) → add_monoid_algebra_int_indexed ι B) →ₗ[B] (Fin (C.rank 0) → localization_away_quotient_monomial 𝔞 c J) :=
  LinearMap.compLeft (add_monoid_algebra_to_localized 𝔞 c J) _

variable {C J 𝔞 c}

private theorem initial_map_ker_of_diff_image
    (h_zero_locus_prop : ∀ v : Fin (C.rank 0) → MvPolynomial ι B,
      (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞)
    {w : Fin (C.rank 1) → add_monoid_algebra_int_indexed ι B} (hw : ∀ l, renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 J (w l)) :
    initial_composition_linear_map C J 𝔞 c (diff_matrix_linear_map_graded_flatness_complex C w) = 0 := by
  obtain ⟨N, p, rfl⟩ := uniform_factorization_of_family w hw
  have hmem := (h_zero_locus_prop _).1 ⟨p, rfl⟩
  funext k
  rw [diff_map_commutes_with_smul]
  simp only [LinearMap.compLeft_apply, Function.comp_apply, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply]
  rw [initial_map_monomial_product _ _ (neg_indicator_const_nonneg_outside _), alg_hom_factors_through_maps,
    Ideal.Quotient.eq_zero_iff_mem.2 (hmem k), map_zero, map_zero, mul_zero]

private theorem lift_through_diff_map (hc : c ∈ J)
    (h_zero_locus_prop : ∀ v : Fin (C.rank 0) → MvPolynomial ι B,
      (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞)
    {v : Fin (C.rank 0) → add_monoid_algebra_int_indexed ι B} (boolean_component_weight : ∀ k, renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 J (v k))
    (h0 : initial_composition_linear_map C J 𝔞 c v = 0) : ∃ w, (∀ l, renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 J (w l)) ∧ diff_matrix_linear_map_graded_flatness_complex C w = v := by
  obtain ⟨N, p, rfl⟩ := uniform_factorization_of_family v boolean_component_weight
  have hp : ∀ k, alg_hom_to_localized_ring 𝔞 c J (p k) = 0 := fun k => by
    have h := congrFun h0 k
    simp only [LinearMap.compLeft_apply, Function.comp_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at h
    rw [initial_map_monomial_product _ _ (neg_indicator_const_nonneg_outside _)] at h
    have hu := monomial_lattice_map_inverse 𝔞 c (J := J) (a := indicator_const_x J N)
      (fun i hi => by simp [indicator_const_x, hi])
    calc alg_hom_to_localized_ring 𝔞 c J (p k)
        = monomial_lattice_map 𝔞 c J (indicator_const_x J N) *
          (monomial_lattice_map 𝔞 c J (-indicator_const_x J N) * alg_hom_to_localized_ring 𝔞 c J (p k)) := by
          rw [← mul_assoc, mul_comm (monomial_lattice_map _ _ _ (indicator_const_x J N)), hu, one_mul]
      _ = 0 := by rw [h, mul_zero]
  choose K hK using fun k => power_transfer_between_sets 𝔞 c hc (hp k)
  set K' := ∑ k, K k
  have hK' : ∀ k, ((monomial_product_vars J : MvPolynomial ι B) ^ K' • p) k ∈ 𝔞 := fun k => by
    have hle : K k ≤ K' := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    rw [Pi.smul_apply, smul_eq_mul, ← Nat.sub_add_cancel hle, pow_add, mul_assoc]
    exact 𝔞.mul_mem_left _ (hK k)
  obtain ⟨u, hu⟩ := (h_zero_locus_prop _).2 hK'
  refine ⟨AddMonoidAlgebra.single (-indicator_const_x J ↑(N + K')) (1 : B) • (mv_polynomial_to_add_monoid_algebra_hom ι B ∘ u),
    fun l => mul_single_nonneg_preserves_support (neg_indicator_const_nonneg_outside _) (image_has_finite_support_subset J _), ?_⟩
  have he : -indicator_const_x J ↑(N + K') + indicator_const_x J ↑K' = -indicator_const_x J N := by
    funext i
    simp only [indicator_const_x, Pi.add_apply, Pi.neg_apply]
    split_ifs <;> push_cast; ring
  rw [diff_map_commutes_with_smul, hu]
  funext k
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, map_mul,
    monomial_pow_eq_single, ← mul_assoc, AddMonoidAlgebra.single_mul_single, one_mul, he]

private def induced_map_on_quotient_graded_flatness_complex
    (h_zero_locus_prop : ∀ v : Fin (C.rank 0) → MvPolynomial ι B,
      (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞) :
    quotient_module_def_graded_flatness_complex C J →ₗ[B] (Fin (C.rank 0) → localization_away_quotient_monomial 𝔞 c J) :=
  Submodule.liftQ _ (initial_composition_linear_map C J 𝔞 c ∘ₗ (componentwise_J_membership_submodule J (C.rank 0)).subtype) (by
    rintro ⟨v, boolean_component_weight⟩ hmem
    obtain ⟨w, hw, hwv⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hmem)
    change diff_matrix_linear_map_graded_flatness_complex C w = v at hwv
    rw [LinearMap.mem_ker]
    change initial_composition_linear_map C J 𝔞 c v = 0
    rw [← hwv]
    exact initial_map_ker_of_diff_image h_zero_locus_prop (mem_componentwise_submodule_iff.1 hw))

private theorem induced_quotient_map_bijective (hc : c ∈ J)
    (h_zero_locus_prop : ∀ v : Fin (C.rank 0) → MvPolynomial ι B,
      (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞) :
    Function.Bijective (induced_map_on_quotient_graded_flatness_complex (J := J) (c := c) h_zero_locus_prop) := by
  refine ⟨LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ ?_), fun y => ?_⟩
  · rintro ⟨v, boolean_component_weight⟩ h0
    obtain ⟨w, hw, hwv⟩ :=
      lift_through_diff_map hc h_zero_locus_prop (mem_componentwise_submodule_iff.1 boolean_component_weight) (LinearMap.mem_ker.1 h0)
    exact Submodule.mem_comap.2 (Submodule.mem_map.2 ⟨w, mem_componentwise_submodule_iff.2 hw, hwv⟩)
  · choose f hf using fun k => initial_map_surjective 𝔞 c hc (y k)
    refine ⟨Submodule.Quotient.mk ⟨f, mem_componentwise_submodule_iff.2 fun k => (hf k).1⟩, ?_⟩
    funext k
    exact (hf k).2

omit [DecidableEq ι] [Fintype ι] in
private theorem quotient_module_is_flat [Finite ι] (hc : c ∈ J)
    (h_zero_locus_prop : ∀ v : Fin (C.rank 0) → MvPolynomial ι B,
      (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞)
    [Module.Flat B (localization_away_quotient_Xc 𝔞 c)] : Module.Flat B (quotient_module_def_graded_flatness_complex C J) := by
  classical
  have := Fintype.ofFinite ι
  have : Module.Flat B (Fin (C.rank 0) → localization_away_quotient_monomial 𝔞 c J) := Module.Flat.of_linearEquiv
    (DirectSum.linearEquivFunOnFintype B (Fin (C.rank 0)) fun _ => localization_away_quotient_monomial 𝔞 c J).symm
  exact Module.Flat.of_linearEquiv (LinearEquiv.ofBijective _ (induced_quotient_map_bijective hc h_zero_locus_prop))

end Complex

section Retract

variable [Fintype ι] (C : graded_complex ι B) (J : Finset ι) (d : ℤ)

private def twisted_derivative_linear_map (k : ℕ) :
    (Fin (C.rank k) → add_monoid_algebra_int_indexed ι B) →ₗ[B] (Fin (C.rank k) → add_monoid_algebra_int_indexed ι B) :=
  LinearMap.pi fun l => gradeBy_projection (d - C.twist k l) ∘ₗ LinearMap.proj l

private theorem mem_special_submodule_of_pointwise {k : ℕ} {v : Fin (C.rank k) → add_monoid_algebra_int_indexed ι B}
    (boolean_component_weight : ∀ l, renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 J (v l)) : twisted_derivative_linear_map C d k v ∈ C.graded_piece_submodule_graded_flatness_complex k J d :=
  fun l => ⟨gradeBy_projection_preserves_support _ (boolean_component_weight l), gradeBy_iff_degree_ge.2 (gradeBy_projection_mem _ _)⟩

private theorem eq_self_on_submodule {k : ℕ} {v : Fin (C.rank k) → add_monoid_algebra_int_indexed ι B}
    (boolean_component_weight : v ∈ C.graded_piece_submodule_graded_flatness_complex k J d) : twisted_derivative_linear_map C d k v = v :=
  funext fun l => gradeBy_projection_id_on_mem (gradeBy_iff_degree_ge.1 (boolean_component_weight l).2)

private theorem submodule_le_kernel (k : ℕ) :
    C.graded_piece_submodule_graded_flatness_complex k J d ≤ componentwise_J_membership_submodule J (C.rank k) :=
  fun _ boolean_component_weight => mem_componentwise_submodule_iff.2 fun l => (boolean_component_weight l).1

private theorem commute_with_graded_flatness_complex (w : Fin (C.rank 1) → add_monoid_algebra_int_indexed ι B) :
    twisted_derivative_linear_map C d 0 (diff_matrix_linear_map_graded_flatness_complex C w) = diff_matrix_linear_map_graded_flatness_complex C (twisted_derivative_linear_map C d 1 w) := by
  funext k
  simp only [twisted_derivative_linear_map, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearMap.restrictScalars_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    Matrix.map_apply, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : C.diff 0 k l = 0
  · simp [h]
  obtain ⟨n, hn, hh⟩ := C.homogeneous 0 k l h
  have h1 : C.twist (0 + 1) l = C.twist 1 l := rfl
  have h2 : d - C.twist 0 k = n + (d - C.twist 1 l) := by omega
  rw [h2, gradeBy_projection_mul _ (homogeneous_mem_gradeBy hh)]

private def quotient_to_target : C.graded_piece_quotient J d →ₗ[B] quotient_module_def_graded_flatness_complex C J :=
  Submodule.mapQ _ _ (Submodule.inclusion (submodule_le_kernel C J d 0)) (by
    rintro ⟨v, boolean_component_weight⟩ hmem
    obtain ⟨w, hw, hwv⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hmem)
    exact Submodule.mem_comap.2 (Submodule.mem_comap.2
      (Submodule.mem_map.2 ⟨w, submodule_le_kernel C J d 1 hw, hwv⟩)))

private def target_to_quotient : quotient_module_def_graded_flatness_complex C J →ₗ[B] C.graded_piece_quotient J d :=
  Submodule.mapQ _ _ ((twisted_derivative_linear_map C d 0 ∘ₗ (componentwise_J_membership_submodule J (C.rank 0)).subtype).codRestrict
    (C.graded_piece_submodule_graded_flatness_complex 0 J d) fun v => mem_special_submodule_of_pointwise C J d (mem_componentwise_submodule_iff.1 v.2)) (by
    rintro ⟨v, boolean_component_weight⟩ hmem
    obtain ⟨w, hw, hwv⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hmem)
    change diff_matrix_linear_map_graded_flatness_complex C w = v at hwv
    refine Submodule.mem_comap.2 (Submodule.mem_comap.2 (Submodule.mem_map.2
      ⟨twisted_derivative_linear_map C d 1 w, mem_special_submodule_of_pointwise C J d (mem_componentwise_submodule_iff.1 hw), ?_⟩))
    rw [← commute_with_graded_flatness_complex, hwv]
    rfl)

private theorem target_to_quotient_left_inverse :
    target_to_quotient C J d ∘ₗ quotient_to_target C J d = LinearMap.id := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk v
  exact congrArg _ (Subtype.ext (eq_self_on_submodule C J d v.2))

end Retract

theorem main_result_graded_flatness_complex : flat_graded_piece_induction_base := by
  intro ι B _ _ C 𝔞 _ h_zero_locus_prop homogeneous_lift_valuation_coefficient_matrix_encoding J left_kernel_of_one_minus_eps d
  classical
  obtain ⟨c, hc⟩ := left_kernel_of_one_minus_eps
  have := homogeneous_lift_valuation_coefficient_matrix_encoding c
  have := quotient_module_is_flat hc h_zero_locus_prop (C := C) (𝔞 := 𝔞)
  exact Module.Flat.of_retract (quotient_to_target C J d) (target_to_quotient C J d)
    (target_to_quotient_left_inverse C J d)

end bounded_height_framework.gaussian_theta_transformations.hahn_series_homogeneous
