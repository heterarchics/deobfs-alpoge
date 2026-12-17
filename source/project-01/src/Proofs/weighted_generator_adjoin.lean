module
public import Proofs.degree_predicate_bounds
public import Proofs.integral_closure_weighted

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial

variable {g : ℕ}

abbrev embed_into_ring_of_integers (M : ℕ) (a : derivation_rank_kernel_structure g M) : fraction_ring_of_integral_domain g :=
  algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (theta_series_with_characteristic M a)

structure structure_weighted_generators (g M : ℕ) where
  η : Type
  [h_instance_2 : Fintype η]
  [h_three_le_two_pow : DecidableEq η]
  wt : η → ℕ
  gen : η → fraction_ring_of_integral_domain g
  root : η
  root_of_unity_bounded_cover : gen root = algebraMap ℂ (fraction_ring_of_integral_domain g) (root_of_unity_exponential M)
  wt_root_zero : wt root = 0
  wt_d_integral : ∀ y, is_d_integral_element (wt y) (gen y)
  gen_in_closure : ∀ y, gen y ∈ cyclotomic_subfield_closure g M
  integral : ∀ y, ∃ q : Polynomial (MvPolynomial (derivation_rank_kernel_structure g M) ℤ), q.Monic ∧
    q.eval₂ (eval₂Hom (Int.castRingHom (fraction_ring_of_integral_domain g)) (embed_into_ring_of_integers M)) (gen y) = 0
  adjoin_bound : cyclotomic_subalgebra_image g M ≤ Algebra.adjoin ℚ (Set.range (Sum.elim (embed_into_ring_of_integers M) gen))
  normal : IsIntegrallyClosed (Algebra.adjoin ℚ (Set.range (Sum.elim (embed_into_ring_of_integers M) gen)))

attribute [instance] structure_weighted_generators.h_instance_2 structure_weighted_generators.h_three_le_two_pow

namespace structure_weighted_generators

variable {M : ℕ} (P : structure_weighted_generators g M)

abbrev witt_eval2_map_commute : Type := derivation_rank_kernel_structure g M ⊕ P.η

def eval_map_cyclotomic_quotient_ring_construction : P.witt_eval2_map_commute → fraction_ring_of_integral_domain g := Sum.elim (embed_into_ring_of_integers M) P.gen

def action_2 : P.witt_eval2_map_commute → ℕ := Sum.elim (fun _ => 1) P.wt

def invariant_subspace_under_lie_action : Ideal (MvPolynomial P.witt_eval2_map_commute ℤ) :=
  RingHom.ker (aeval P.eval_map_cyclotomic_quotient_ring_construction : MvPolynomial P.witt_eval2_map_commute ℤ →ₐ[ℤ] fraction_ring_of_integral_domain g)

def ring : Subalgebra ℚ (fraction_ring_of_integral_domain g) := Algebra.adjoin ℚ (Set.range P.eval_map_cyclotomic_quotient_ring_construction)

end structure_weighted_generators



private theorem weight_zero_of_one_gaussian_theta_transformations : is_polynomial_of_degree 0 (1 : localized_ring_gaussian_theta_transformations g) := by
  simpa using degree_algebraMap_eq_zero (g := g) 1

private theorem weight_of_power {d : ℕ} {F : localized_ring_gaussian_theta_transformations g} (hF : is_polynomial_of_degree d F) (n : ℕ) :
    is_polynomial_of_degree (n * d) (F ^ n) := by
  induction n with
  | zero => simpa using weight_zero_of_one_gaussian_theta_transformations (g := g)
  | succ n ih => rw [pow_succ, add_mul, one_mul]; exact ih.mul hF

private theorem weight_of_monomial_gaussian_theta_transformations {σ : Type*} {w : σ → ℕ} {v : σ → localized_ring_gaussian_theta_transformations g}
    (ratio_le_sum_cross : ∀ s, is_polynomial_of_degree (w s) (v s)) (u : σ →₀ ℕ) (c : ℚ) :
    is_polynomial_of_degree (Finsupp.weight w u) (aeval v (monomial u c)) := by
  classical
  rw [aeval_monomial, Finsupp.weight_apply, Finsupp.prod, Finsupp.sum]
  have h : is_polynomial_of_degree (∑ i ∈ u.support, u i • w i) (∏ i ∈ u.support, v i ^ u i) := by
    induction u.support using Finset.induction_on with
    | empty => simpa using weight_zero_of_one_gaussian_theta_transformations (g := g)
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      exact (weight_of_power (ratio_le_sum_cross a) (u a)).mul ih
  have h' := (degree_algebraMap_eq_zero (g := g) (algebraMap ℚ ℂ c)).mul h
  rwa [zero_add, ← IsScalarTower.algebraMap_apply ℚ ℂ (localized_ring_gaussian_theta_transformations g)] at h'

private theorem weight_of_weighted_homogeneous_poly {σ : Type*} {w : σ → ℕ} {v : σ → localized_ring_gaussian_theta_transformations g}
    (ratio_le_sum_cross : ∀ s, is_polynomial_of_degree (w s) (v s)) {P : MvPolynomial σ ℚ} {m : ℕ}
    (hP : P.IsWeightedHomogeneous w m) : is_polynomial_of_degree m (aeval v P) := by
  classical
  rw [P.as_sum, map_sum]
  refine Finset.sum_induction _ (is_polynomial_of_degree m) (fun _ _ h₁ h₂ => h₁.add h₂)
    ⟨0, fun x => by simp⟩ ?_
  intro u hu
  rw [← hP (mem_support_iff.mp hu)]
  exact weight_of_monomial_gaussian_theta_transformations ratio_le_sum_cross u _

private theorem decompose_weighted_homogeneous {τ : Type*} (w : τ → ℕ) (P : MvPolynomial τ ℚ) :
    ∑ k ∈ P.support.image (Finsupp.weight w), weightedHomogeneousComponent w k P = P := by
  classical
  have hsub : Function.support (fun k => weightedHomogeneousComponent w k P) ⊆
      (P.support.image (Finsupp.weight w) : Set ℕ) := fun k hk => by
    by_contra homomorphism_lift_via_surjection
    refine hk (weightedHomogeneousComponent_eq_zero' k P fun d hd hdk => homomorphism_lift_via_surjection ?_)
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨d, hd, hdk⟩)
  rw [← finsum_eq_sum_of_support_subset _ hsub, finsum_weightedHomogeneousComponent]

private theorem weighted_hom_component_vanishes {σ : Type*} {w : σ → ℕ}
    {v : σ → localized_ring_gaussian_theta_transformations g} (ratio_le_sum_cross : ∀ s, is_polynomial_of_degree (w s) (v s)) {P : MvPolynomial σ ℚ}
    (hP : aeval v P = 0) (m : ℕ) : aeval v (weightedHomogeneousComponent w m P) = 0 := by
  classical
  set s := P.support.image (Finsupp.weight w) with hs
  by_cases hm : m ∈ s
  · have h0 : ∑ k ∈ s, aeval v (weightedHomogeneousComponent w k P) = 0 := by
      rw [← map_sum, hs, decompose_weighted_homogeneous, hP]
    exact is_polynomial_of_degree.degree_independent_sum_zero
      (fun k _ => weight_of_weighted_homogeneous_poly ratio_le_sum_cross (weightedHomogeneousComponent_isWeightedHomogeneous k P))
      h0 m hm
  · rw [weightedHomogeneousComponent_eq_zero' m P fun d hd hdm =>
      hm (Finset.mem_image.mpr ⟨d, hd, hdm⟩), map_zero]

private theorem weighted_homog_component_mul_X {τ : Type*} (w : τ → ℕ) (i : τ) (n : ℕ)
    (p : MvPolynomial τ ℚ) :
    weightedHomogeneousComponent w (w i + n) (X i * p) = X i * weightedHomogeneousComponent w n p := by
  classical
  ext m
  simp only [coeff_weightedHomogeneousComponent, coeff_X_mul']
  by_cases hi : i ∈ m.support
  · have hw := Finsupp.weight_sub_single_add (w := w) (Finsupp.mem_support_iff.mp hi)
    simp only [hi, ite_true]
    have h : (Finsupp.weight w m = w i + n) ↔ (Finsupp.weight w (m - Finsupp.single i 1) = n) := by
      omega
    simp only [h]
  · simp only [hi, ite_false, ite_self]

private theorem weighted_homog_component_rename_sum_inl {τ κ : Type*} (w : τ → ℕ) (w' : κ → ℕ)
    (n : ℕ) (p : MvPolynomial τ ℚ) :
    weightedHomogeneousComponent (Sum.elim w w') n (rename Sum.inl p) =
      rename Sum.inl (weightedHomogeneousComponent w n p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial u c =>
    have h_inv_weight_sq : Finsupp.weight (Sum.elim w w') (Finsupp.mapDomain Sum.inl u) =
        Finsupp.weight w u := by
      rw [Finsupp.weight_apply, Finsupp.weight_apply,
        Finsupp.sum_mapDomain_index_inj Sum.inl_injective]
      rfl
    rw [rename_monomial,
      weightedHomogeneousComponent_of_mem (m := n) (n := Finsupp.weight w u)
        (isWeightedHomogeneous_monomial _ _ _ rfl),
      weightedHomogeneousComponent_of_mem (m := n)
        (isWeightedHomogeneous_monomial (Sum.elim w w') (Finsupp.mapDomain Sum.inl u) c h_inv_weight_sq)]
    split_ifs <;> simp [rename_monomial]
  | add p q hp hq => simp only [map_add, hp, hq]

private theorem exists_bounded_denominator {τ : Type*} (r : MvPolynomial τ ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∃ z : MvPolynomial τ ℤ,
      map (Int.castRingHom ℚ) z = (N : MvPolynomial τ ℚ) * r := by
  induction r using MvPolynomial.induction_on' with
  | monomial u c =>
    refine ⟨c.den, c.den_pos, monomial u c.num, ?_⟩
    rw [map_monomial, show ((c.den : ℕ) : MvPolynomial τ ℚ) = C (c.den : ℚ) from
      (map_natCast (C : ℚ →+* MvPolynomial τ ℚ) c.den).symm, C_mul_monomial]
    congr 1
    simp [Rat.den_mul_eq_num]
  | add p q hp hq =>
    obtain ⟨N₁, h₁, z₁, e₁⟩ := hp
    obtain ⟨N₂, h₂, z₂, e₂⟩ := hq
    refine ⟨N₁ * N₂, mul_pos h₁ h₂, (N₂ : MvPolynomial τ ℤ) * z₁ + (N₁ : MvPolynomial τ ℤ) * z₂, ?_⟩
    rw [map_add, map_mul, map_mul, map_natCast, map_natCast, e₁, e₂]
    push_cast
    ring

private theorem integral_element_integer_monic_poly {M : ℕ} {x : fraction_ring_of_integral_domain g}
    (hx : IsIntegral (Algebra.adjoin ℚ (Set.range (embed_into_ring_of_integers (g := g) M))) x) :
    ∃ n : ℕ, 0 < n ∧ ∃ q : Polynomial (MvPolynomial (derivation_rank_kernel_structure g M) ℤ), q.Monic ∧
      q.eval₂ (eval₂Hom (Int.castRingHom (fraction_ring_of_integral_domain g)) (embed_into_ring_of_integers M)) ((n : fraction_ring_of_integral_domain g) * x) = 0 := by
  classical
  set adjoin_set := Algebra.adjoin ℚ (Set.range (embed_into_ring_of_integers (g := g) M))
  set φ := eval₂Hom (Int.castRingHom (fraction_ring_of_integral_domain g)) (embed_into_ring_of_integers (g := g) M)
  have hφ : ∀ w : MvPolynomial (derivation_rank_kernel_structure g M) ℤ,
      φ w = aeval (embed_into_ring_of_integers M) (map (Int.castRingHom ℚ) w) := fun w => by
    rw [aeval_def, MvPolynomial.eval₂_map, RingHom.ext_int ((algebraMap ℚ _).comp _) (Int.castRingHom _)]
    rfl
  obtain ⟨p, pm_intertwining_2, hp⟩ := hx
  have h_deg : ∀ i, ∃ r : MvPolynomial (derivation_rank_kernel_structure g M) ℚ,
      aeval (embed_into_ring_of_integers M) r = ((p.coeff i : adjoin_set) : fraction_ring_of_integral_domain g) := fun i => by
    simpa [adjoin_set, Algebra.adjoin_range_eq_range_aeval] using (p.coeff i).2
  choose r hr using h_deg
  choose frame_scalar_multiplication_property h_norm_bound_16 integer_iterate hzi using fun i => exists_bounded_denominator (r i)
  set N := ∏ i ∈ Finset.range p.natDegree, frame_scalar_multiplication_property i
  have hN : 0 < N := Finset.prod_pos fun i _ => h_norm_bound_16 i
  set pB := p.map (algebraMap adjoin_set (fraction_ring_of_integral_domain g))
  have h_not_in_ball : pB.Monic := pm_intertwining_2.map _
  have nat_degree_eq_4 : pB.natDegree = p.natDegree := pm_intertwining_2.natDegree_map _
  have bounded_integral_power_and_root : pB.eval₂ (RingHom.id _) x = 0 := by
    rw [Polynomial.eval₂_map]
    simpa using hp
  set q' := pB.scaleRoots (N : fraction_ring_of_integral_domain g)
  have h_aeval_zero_12 : q'.eval₂ (RingHom.id _) ((N : fraction_ring_of_integral_domain g) * x) = 0 := by
    simpa using Polynomial.scaleRoots_eval₂_eq_zero (RingHom.id _) (s := (N : fraction_ring_of_integral_domain g)) bounded_integral_power_and_root
  have h_monic_2 : q'.Monic := (Polynomial.monic_scaleRoots_iff _).mpr h_not_in_ball
  have hlift : q' ∈ Polynomial.lifts φ := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [Polynomial.coeff_scaleRoots, nat_degree_eq_4]
    rcases lt_trichotomy i p.natDegree with hi | rfl | hi
    · obtain ⟨K, hK⟩ : frame_scalar_multiplication_property i ∣ N := Finset.dvd_prod_of_mem frame_scalar_multiplication_property (Finset.mem_range.mpr hi)
      obtain ⟨k, hk⟩ : ∃ k, p.natDegree - i = k + 1 := ⟨p.natDegree - i - 1, by omega⟩
      refine ⟨(N : MvPolynomial (derivation_rank_kernel_structure g M) ℤ) ^ k * ((K : MvPolynomial _ ℤ) * integer_iterate i), ?_⟩
      have hc : pB.coeff i = ((p.coeff i : adjoin_set) : fraction_ring_of_integral_domain g) := (Polynomial.coeff_map _ _).trans rfl
      simp only [hk, map_mul, map_pow, map_natCast, hφ, hzi, hr, pow_succ, hc, hK, Nat.cast_mul]
      ring
    · refine ⟨1, ?_⟩
      rw [map_one, Nat.sub_self, pow_zero, mul_one, ← nat_degree_eq_4]
      exact h_not_in_ball.coeff_natDegree.symm
    · refine ⟨0, ?_⟩
      rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  obtain ⟨q, h_lifts_degree, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift h_monic_2
  refine ⟨N, hN, q, hqm, ?_⟩
  rw [← h_aeval_zero_12, ← h_lifts_degree, Polynomial.eval₂_map, RingHom.id_comp]

private theorem adjoin_range_le_module {M : ℕ} :
    Algebra.adjoin ℚ (Set.range (embed_into_ring_of_integers (g := g) M)) ≤ cyclotomic_subalgebra_image g M :=
  Algebra.adjoin_le (by
    rintro _ ⟨a, rfl⟩
    exact Subalgebra.mem_map.mpr ⟨theta_series_with_characteristic M a, eisenstein_series_in_lattice M a, rfl⟩)

private theorem algebra_map_preserves_adjoin {M : ℕ} {r : localized_ring_gaussian_theta_transformations g}
    (hr : r ∈ Algebra.adjoin ℚ (Set.range (theta_series_with_characteristic (g := g) M))) :
    algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) r ∈ Algebra.adjoin ℚ (Set.range (embed_into_ring_of_integers (g := g) M)) := by
  set f := IsScalarTower.toAlgHom ℚ (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g)
  have h : f r ∈ (Algebra.adjoin ℚ (Set.range (theta_series_with_characteristic (g := g) M))).map f :=
    Subalgebra.mem_map.mpr ⟨r, hr, rfl⟩
  rw [AlgHom.map_adjoin] at h
  refine Algebra.adjoin_mono ?_ h
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  exact ⟨a, rfl⟩

private theorem module_membership_by_span {M : ℕ} {s : Finset (localized_ring_gaussian_theta_transformations g)}
    (hs : (generated_subalgebra_closure g M : Set (localized_ring_gaussian_theta_transformations g)) =
      Submodule.span (Algebra.adjoin ℚ (Set.range (theta_series_with_characteristic (g := g) M))) (s : Set (localized_ring_gaussian_theta_transformations g)))
    (N : Submodule (Algebra.adjoin ℚ (Set.range (embed_into_ring_of_integers (g := g) M))) (fraction_ring_of_integral_domain g))
    (hN : ∀ F ∈ s, algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) F ∈ N) {y : fraction_ring_of_integral_domain g}
    (hy : y ∈ cyclotomic_subalgebra_image g M) : y ∈ N := by
  obtain ⟨F, hF, rfl⟩ := Subalgebra.mem_map.mp hy
  have hF' : F ∈ Submodule.span (Algebra.adjoin ℚ (Set.range (theta_series_with_characteristic (g := g) M))) (s : Set _) := by
    rw [← SetLike.mem_coe, ← hs]; exact hF
  clear hF hy
  induction hF' using Submodule.span_induction with
  | mem x hx => exact hN x hx
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact N.add_mem hx hy
  | smul a x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
    exact N.smul_mem (⟨_, algebra_map_preserves_adjoin a.2⟩ : Algebra.adjoin ℚ _) hx

private theorem integral_over_adjoin_simultaneous_vanishing_lift {M : ℕ} (hfin : finite_generation_property_gaussian_theta_transformations g M) {x : fraction_ring_of_integral_domain g}
    (hx : x ∈ cyclotomic_subalgebra_image g M) : IsIntegral (Algebra.adjoin ℚ (Set.range (embed_into_ring_of_integers (g := g) M))) x := by
  classical
  obtain ⟨s, hs⟩ := hfin
  set adjoin_set := Algebra.adjoin ℚ (Set.range (embed_into_ring_of_integers (g := g) M))
  set f := IsScalarTower.toAlgHom ℚ (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g)
  set N : Submodule adjoin_set (fraction_ring_of_integral_domain g) := Submodule.span adjoin_set (f '' (s : Set (localized_ring_gaussian_theta_transformations g)))
  have hsub₁ : ∀ y ∈ cyclotomic_subalgebra_image g M, y ∈ N := fun y hy =>
    module_membership_by_span hs N (fun F hF => Submodule.subset_span ⟨F, hF, rfl⟩) hy
  have h_sub_result_2 : ∀ y ∈ N, y ∈ cyclotomic_subalgebra_image g M := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨F, hFs, rfl⟩ := hx
      exact Subalgebra.mem_map.mpr ⟨F, by rw [← SetLike.mem_coe, hs]; exact Submodule.subset_span hFs, rfl⟩
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul a x _ hx =>
      rw [Subalgebra.smul_def]
      exact mul_mem (adjoin_range_le_module a.2) hx
  refine isIntegral_of_smul_mem_submodule N ?_ ⟨s.image f, by rw [Finset.coe_image]⟩ x
    fun n hn => hsub₁ _ (mul_mem hx (h_sub_result_2 n hn))
  exact fun h => one_ne_zero ((Submodule.mem_bot _).mp (h ▸ hsub₁ 1 (one_mem _)))

private theorem integral_elem_transfer_gaussian_theta_transformations {M : ℕ} (hfin : finite_generation_property_gaussian_theta_transformations g M) {R : Type*}
    [CommRing R] (f : R →+* fraction_ring_of_integral_domain g) (hf : ∀ r, f r ∈ cyclotomic_subalgebra_image g M) {x : fraction_ring_of_integral_domain g}
    (hx : f.IsIntegralElem x) :
    IsIntegral (Algebra.adjoin ℚ (Set.range (embed_into_ring_of_integers (g := g) M))) x := by
  set adjoin_set := Algebra.adjoin ℚ (Set.range (embed_into_ring_of_integers (g := g) M))
  set C := integralClosure adjoin_set (fraction_ring_of_integral_domain g)
  have hC : ∀ r, f r ∈ C := fun r => integral_over_adjoin_simultaneous_vanishing_lift hfin (hf r)
  let f' : R →+* C := f.codRestrict C hC
  obtain ⟨p, pm_intertwining_2, hp⟩ := hx
  exact isIntegral_trans x ⟨p.map f', pm_intertwining_2.map _, by rwa [Polynomial.eval₂_map]⟩

private theorem ring_hom_agree_on_rationals {τ K : Type*} [Semiring K] (f₁ f₂ : MvPolynomial τ ℚ →+* K) (r : ℚ) :
    f₁ (C r) = f₂ (C r) :=
  RingHom.congr_fun (RingHom.ext_rat (f₁.comp C) (f₂.comp C)) r

private theorem exists_integrally_closed_extension_with_ratios (hN : integral_closure_weighted_homogeneous.integrally_closed_extension) {σ : Type} [Fintype σ]
    {w : σ → ℕ} {v : σ → localized_ring_gaussian_theta_transformations g} (ratio_le_sum_cross : ∀ s, is_polynomial_of_degree (w s) (v s)) :
    ∃ (η : Type) (_ : Fintype η) (wt : η → ℕ) (Y : η → fraction_ring_of_integral_domain g),
      IsIntegrallyClosed (Algebra.adjoin ℚ (Set.range
        (Sum.elim (fun s => algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (v s)) Y))) ∧
      (∀ y, is_d_integral_element (wt y) (Y y)) ∧
      (∀ y, ∃ P Q : MvPolynomial σ ℚ, aeval v Q ≠ 0 ∧
        Y y = algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (aeval v P) /
          algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (aeval v Q)) ∧
      (∀ y, ((algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g)).comp (aeval (R := ℚ) v).toRingHom).IsIntegralElem (Y y)) := by
  classical
  set π : MvPolynomial σ ℚ →ₐ[ℚ] localized_ring_gaussian_theta_transformations g := aeval v with pi_def_eq
  set 𝔭 : Ideal (MvPolynomial σ ℚ) := RingHom.ker π with h_ker_eq_2
  have h_intro_var_16 : 𝔭.IsPrime := RingHom.ker_isPrime π
  have hhom : ∀ P ∈ 𝔭, ∀ m, weightedHomogeneousComponent w m P ∈ 𝔭 := fun P hP m =>
    RingHom.mem_ker.mpr (weighted_hom_component_vanishes ratio_le_sum_cross (RingHom.mem_ker.mp hP) m)
  obtain ⟨η, hη, wt, J, left_kernel_of_one_minus_eps, hcomap, h_right_kernel, hint, fraction_surj, hclosed⟩ := hN σ w 𝔭 h_intro_var_16 hhom
  choose P Q hQ hPQ using fraction_surj
  let ιR : localized_ring_gaussian_theta_transformations g →+* fraction_ring_of_integral_domain g := algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g)
  have injective_iso : Function.Injective ιR := IsFractionRing.injective (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g)
  let ring_hom_5 : MvPolynomial σ ℚ ⧸ 𝔭 →+* fraction_ring_of_integral_domain g :=
    Ideal.Quotient.lift 𝔭 (ιR.comp π.toRingHom) fun a ha => by
      simp [RingHom.mem_ker.mp ha]
  have h_lift_injective : Function.Injective ring_hom_5 := RingHom.lift_injective_of_ker_le_ideal 𝔭 _ fun a ha =>
    RingHom.mem_ker.mpr ((map_eq_zero_iff ιR injective_iso).mp (RingHom.mem_ker.mp ha))
  let zero_count_bound_zero_count_main := FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)
  let unit_approximation_set := FractionRing (MvPolynomial (σ ⊕ η) ℚ ⧸ J)
  let lift_ring_hom_3 : zero_count_bound_zero_count_main →+* fraction_ring_of_integral_domain g := IsFractionRing.lift h_lift_injective
  have hle : 𝔭 ≤ J.comap (rename (R := ℚ) (Sum.inl : σ → σ ⊕ η)).toRingHom := hcomap.ge
  let quot_ring_hom : MvPolynomial σ ℚ ⧸ 𝔭 →+* MvPolynomial (σ ⊕ η) ℚ ⧸ J :=
    Ideal.quotientMap J (rename (R := ℚ) (Sum.inl : σ → σ ⊕ η)).toRingHom hle
  have h_injective_19 : Function.Injective quot_ring_hom := Ideal.quotientMap_injective' hcomap.le
  let alg_hom_to_integral_closure : MvPolynomial (σ ⊕ η) ℚ ⧸ J →+* unit_approximation_set := algebraMap _ unit_approximation_set
  have h_is_integral_10 : Function.Injective alg_hom_to_integral_closure := IsFractionRing.injective _ _
  let lift_ring_hom : zero_count_bound_zero_count_main →+* unit_approximation_set := IsFractionRing.lift (g := alg_hom_to_integral_closure.comp quot_ring_hom) (h_is_integral_10.comp h_injective_19)
  let f_alg_map : MvPolynomial σ ℚ ⧸ 𝔭 →+* zero_count_bound_zero_count_main := algebraMap _ zero_count_bound_zero_count_main
  let W : σ ⊕ η → zero_count_bound_zero_count_main := Sum.elim (fun s => f_alg_map (Ideal.Quotient.mk 𝔭 (X s)))
    (fun y => f_alg_map (Ideal.Quotient.mk 𝔭 (P y)) / f_alg_map (Ideal.Quotient.mk 𝔭 (Q y)))
  let ψ : MvPolynomial (σ ⊕ η) ℚ →+* zero_count_bound_zero_count_main := eval₂Hom (f_alg_map.comp (algebraMap ℚ _)) W
  have h_q_ne_bot : ∀ y, alg_hom_to_integral_closure (Ideal.Quotient.mk J (rename Sum.inl (Q y))) ≠ 0 := fun y h => hQ y (by
    rw [← hcomap, Ideal.mem_comap]
    exact Ideal.Quotient.eq_zero_iff_mem.mp ((map_eq_zero_iff alg_hom_to_integral_closure h_is_integral_10).mp h))
  have prime_ext_holds : lift_ring_hom.comp ψ = alg_hom_to_integral_closure.comp (Ideal.Quotient.mk J) := by
    refine MvPolynomial.ringHom_ext (fun r => ring_hom_agree_on_rationals _ _ r) (fun i => ?_)
    rcases i with s | y
    · simp [ψ, W, lift_ring_hom, f_alg_map, IsFractionRing.lift_algebraMap, quot_ring_hom, Ideal.quotientMap_mk]
    · simp only [RingHom.comp_apply, ψ, coe_eval₂Hom, eval₂_X, W, Sum.elim_inr, map_div₀, lift_ring_hom, f_alg_map,
        IsFractionRing.lift_algebraMap, quot_ring_hom, Ideal.quotientMap_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [div_eq_iff (h_q_ne_bot y), ← map_mul, ← map_mul]
      congr 1
      refine Ideal.Quotient.eq.mpr ?_
      rw [← neg_sub]
      exact J.neg_mem (hPQ y)
  have h_psi_zero : ∀ G ∈ J, ψ G = 0 := fun G hG => lift_ring_hom.injective (by
    rw [map_zero, ← RingHom.comp_apply, prime_ext_holds, RingHom.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem.mpr hG, map_zero])
  let ψ' : MvPolynomial (σ ⊕ η) ℚ ⧸ J →+* zero_count_bound_zero_count_main := Ideal.Quotient.lift J ψ h_psi_zero
  have h_injective_25 : Function.Injective ψ' := by
    have h : lift_ring_hom.comp ψ' = alg_hom_to_integral_closure := Ideal.Quotient.ringHom_ext (RingHom.ext fun G => by
      simpa [ψ'] using RingHom.congr_fun prime_ext_holds G)
    exact Function.Injective.of_comp (f := lift_ring_hom) (by rw [← RingHom.coe_comp, h]; exact h_is_integral_10)
  let Φ : MvPolynomial (σ ⊕ η) ℚ ⧸ J →+* fraction_ring_of_integral_domain g := lift_ring_hom_3.comp ψ'
  have phi_injective_3 : Function.Injective Φ := lift_ring_hom_3.injective.comp h_injective_25
  let V : σ ⊕ η → fraction_ring_of_integral_domain g := fun i => lift_ring_hom_3 (W i)
  have h_quotient_aeval : ∀ G, Φ (Ideal.Quotient.mk J G) = aeval V G := by
    intro G
    have h : lift_ring_hom_3.comp ψ = (aeval V).toRingHom :=
      MvPolynomial.ringHom_ext (fun r => ring_hom_agree_on_rationals _ _ r) (fun i => by simp [ψ, V])
    simpa [Φ, ψ'] using RingHom.congr_fun h G
  have h_mul_le_mul_6 : ∀ G ∈ J, aeval V G = 0 := fun G hG => by
    rw [← h_quotient_aeval, Ideal.Quotient.eq_zero_iff_mem.mpr hG, map_zero]
  have hVl : ∀ s, V (Sum.inl s) = ιR (v s) := fun s => by
    simp [V, W, lift_ring_hom_3, f_alg_map, IsFractionRing.lift_algebraMap, ring_hom_5, π, ιR]
  have hVr : ∀ y, V (Sum.inr y) = ιR (π (P y)) / ιR (π (Q y)) := fun y => by
    simp [V, W, lift_ring_hom_3, f_alg_map, map_div₀, IsFractionRing.lift_algebraMap, ring_hom_5, ιR]
  have h_aeval_rename_eq : ∀ R : MvPolynomial σ ℚ, aeval V (rename Sum.inl R) = ιR (π R) := fun R => by
    rw [aeval_rename, show V ∘ Sum.inl = fun s => (IsScalarTower.toAlgHom ℚ (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g))
      (v s) from funext hVl, ← comp_aeval, AlgHom.comp_apply]
    rfl
  refine ⟨η, hη, wt, fun y => V (Sum.inr y), ?_, ?_, ?_, ?_⟩
  ·
    have hV : Sum.elim (fun s => ιR (v s)) (fun y => V (Sum.inr y)) = V :=
      funext fun i => i.casesOn (fun s => (hVl s).symm) fun _ => rfl
    have hrange : Algebra.adjoin ℚ (Set.range V) = Φ.toRatAlgHom.range := by
      rw [Algebra.adjoin_range_eq_range_aeval]
      ext z
      refine ⟨fun ⟨G, hG⟩ => ⟨Ideal.Quotient.mk J G, (h_quotient_aeval G).trans hG⟩, fun ⟨a, ha⟩ => ?_⟩
      obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact ⟨G, (h_quotient_aeval G).symm.trans ha⟩
    rw [hV, hrange]
    exact IsIntegrallyClosed.of_equiv (AlgEquiv.ofInjective Φ.toRatAlgHom phi_injective_3).toRingEquiv
  ·
    intro y
    obtain ⟨e, he⟩ : ∃ e, π (weightedHomogeneousComponent w e (Q y)) ≠ 0 := by
      by_contra! h
      apply hQ y
      rw [RingHom.mem_ker, ← decompose_weighted_homogeneous w (Q y), map_sum]
      exact Finset.sum_eq_zero fun k _ => h k
    have hcomp := h_right_kernel _ (hPQ y) (wt y + e)
    rw [map_sub, show wt y + e = Sum.elim w wt (Sum.inr y) + e from rfl,
      weighted_homog_component_mul_X, weighted_homog_component_rename_sum_inl,
      weighted_homog_component_rename_sum_inl] at hcomp
    have h0 := h_mul_le_mul_6 _ hcomp
    rw [map_sub, map_mul, aeval_X, h_aeval_rename_eq, h_aeval_rename_eq, sub_eq_zero] at h0
    exact ⟨e, π (weightedHomogeneousComponent w (wt y + e) (P y)),
      π (weightedHomogeneousComponent w e (Q y)), he,
      weight_of_weighted_homogeneous_poly ratio_le_sum_cross (weightedHomogeneousComponent_isWeightedHomogeneous _ _),
      weight_of_weighted_homogeneous_poly ratio_le_sum_cross (weightedHomogeneousComponent_isWeightedHomogeneous _ _), h0⟩
  ·
    intro y
    exact ⟨P y, Q y, fun h => hQ y (RingHom.mem_ker.mpr h), hVr y⟩
  ·
    intro y
    obtain ⟨q, hqm, hq⟩ := hint y
    refine ⟨q, hqm, ?_⟩
    have h := h_mul_le_mul_6 _ hq
    rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂] at h
    have hcomp : ((aeval (R := ℚ) V : MvPolynomial (σ ⊕ η) ℚ →ₐ[ℚ] fraction_ring_of_integral_domain g) :
        MvPolynomial (σ ⊕ η) ℚ →+* fraction_ring_of_integral_domain g).comp
        (rename (R := ℚ) (Sum.inl : σ → σ ⊕ η)).toRingHom = ιR.comp π.toRingHom :=
      RingHom.ext fun R => by simpa using h_aeval_rename_eq R
    rw [hcomp, RingHom.coe_coe, aeval_X] at h
    exact h

private theorem div_scalar_stays_in_subalgebra {S : Subalgebra ℚ (fraction_ring_of_integral_domain g)} {x : fraction_ring_of_integral_domain g} {n : ℕ}
    (hn : 0 < n) (h : (n : fraction_ring_of_integral_domain g) * x ∈ S) : x ∈ S := by
  have hn' : (n : fraction_ring_of_integral_domain g) ≠ 0 := by
    rw [← map_natCast (algebraMap ℚ (fraction_ring_of_integral_domain g))]
    exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr hn.ne')
  have h' := S.smul_mem h ((n : ℚ)⁻¹)
  rwa [Algebra.smul_def, map_inv₀, map_natCast, inv_mul_cancel_left₀ hn'] at h'

private theorem monic_poly_annihilates_algebra_map (M : ℕ) :
    ∃ q : Polynomial (MvPolynomial (derivation_rank_kernel_structure g M) ℤ), q.Monic ∧
      q.eval₂ (eval₂Hom (Int.castRingHom (fraction_ring_of_integral_domain g)) (embed_into_ring_of_integers M))
        (algebraMap ℂ (fraction_ring_of_integral_domain g) (root_of_unity_exponential M)) = 0 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · refine ⟨Polynomial.X - Polynomial.C 1, Polynomial.monic_X_sub_C 1, ?_⟩
    simp [root_of_unity_exponential]
  · have hk : 8 * M ^ 2 ≠ 0 := by positivity
    refine ⟨Polynomial.X ^ (8 * M ^ 2) - Polynomial.C 1, Polynomial.monic_X_pow_sub_C 1 hk, ?_⟩
    have h := (Complex.isPrimitiveRoot_exp (8 * M ^ 2) hk).pow_eq_one
    push_cast at h
    simp [root_of_unity_exponential, ← map_pow, h]

theorem nonempty_integral_basis (hN : integral_closure_weighted_homogeneous.integrally_closed_extension) {M : ℕ} (hfin : finite_generation_property_gaussian_theta_transformations g M)
    (hgr : decomposition_property_gaussian_theta_transformations_3 g M) : Nonempty (structure_weighted_generators g M) := by
  classical
  obtain ⟨s, hs⟩ := id hfin
  have norm_sum_bound : ∀ f : s, ∃ (D : ℕ) (G : ℕ → localized_ring_gaussian_theta_transformations g),
      (∀ d, G d ∈ generated_subalgebra_closure g M ∧ is_polynomial_of_degree d (G d)) ∧ (f : localized_ring_gaussian_theta_transformations g) = ∑ d ∈ Finset.range D, G d :=
    fun f => hgr f (by rw [← SetLike.mem_coe, hs]; exact Submodule.subset_span f.2)
  choose D G hG hfG using norm_sum_bound
  set ιR : localized_ring_gaussian_theta_transformations g →+* fraction_ring_of_integral_domain g := algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g)
  let v : derivation_rank_kernel_structure g M ⊕ ((Σ f : s, Fin (D f)) ⊕ Unit) → localized_ring_gaussian_theta_transformations g :=
    Sum.elim (theta_series_with_characteristic M) (Sum.elim (fun p => G p.1 p.2) fun _ => algebraMap ℂ (localized_ring_gaussian_theta_transformations g) (root_of_unity_exponential M))
  let w : derivation_rank_kernel_structure g M ⊕ ((Σ f : s, Fin (D f)) ⊕ Unit) → ℕ :=
    Sum.elim (fun _ => 1) (Sum.elim (fun p => (p.2 : ℕ)) fun _ => 0)
  have ratio_le_sum_cross : ∀ i, is_polynomial_of_degree (w i) (v i) := by
    rintro (a | p | _)
    exacts [degree_of_generator M a, (hG p.1 p.2).2, degree_algebraMap_eq_zero _]
  have eval_eq_value : ∀ i, v i ∈ generated_subalgebra_closure g M := by
    rintro (a | p | _)
    exacts [eisenstein_series_in_lattice M a, (hG p.1 p.2).1, constant_in_lattice M]
  have h_aeval_in_closure : ∀ r : MvPolynomial _ ℚ, aeval v r ∈ generated_subalgebra_closure g M := fun r =>
    Algebra.adjoin_le (Set.range_subset_iff.mpr eval_eq_value)
      (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨r, rfl⟩)
  have hsub : ∀ F ∈ generated_subalgebra_closure g M, ιR F ∈ cyclotomic_subalgebra_image g M := fun F hF =>
    Subalgebra.mem_map.mpr ⟨F, hF, rfl⟩
  obtain ⟨η', eta_bound, conditional_weight_sq, Y, hclosed, h_ratios, h_ratios_2, h_ratios_3⟩ := exists_integrally_closed_extension_with_ratios hN ratio_le_sum_cross
  choose param_b_k pair_index h_even_embedding using fun p : Σ f : s, Fin (D f) =>
    integral_element_integer_monic_poly (integral_over_adjoin_simultaneous_vanishing_lift hfin (hsub _ (hG p.1 p.2).1))
  choose aux_expression h_param_b h_integral_element_2 using fun y => integral_element_integer_monic_poly
    (integral_elem_transfer_gaussian_theta_transformations hfin (ιR.comp (aeval (R := ℚ) v).toRingHom)
      (fun r => hsub _ (h_aeval_in_closure r)) (h_ratios_3 y))
  let gen : ((Σ f : s, Fin (D f)) ⊕ Unit) ⊕ η' → fraction_ring_of_integral_domain g :=
    Sum.elim (Sum.elim (fun p => (param_b_k p : fraction_ring_of_integral_domain g) * ιR (G p.1 p.2))
      fun _ => algebraMap ℂ (fraction_ring_of_integral_domain g) (root_of_unity_exponential M)) fun y => (aux_expression y : fraction_ring_of_integral_domain g) * Y y
  have bounded_integral_power_and_root : algebraMap ℂ (fraction_ring_of_integral_domain g) (root_of_unity_exponential M) = ιR (algebraMap ℂ (localized_ring_gaussian_theta_transformations g) (root_of_unity_exponential M)) :=
    IsScalarTower.algebraMap_apply ℂ (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) _
  have h_adjoin_eq : Algebra.adjoin ℚ (Set.range (Sum.elim (embed_into_ring_of_integers M) gen)) =
      Algebra.adjoin ℚ (Set.range (Sum.elim (fun i => ιR (v i)) Y)) := by
    apply le_antisymm
    · refine Algebra.adjoin_le (Set.range_subset_iff.mpr ?_)
      rintro (a | (p | _) | y)
      · exact Algebra.subset_adjoin ⟨Sum.inl (Sum.inl a), rfl⟩
      · exact mul_mem (natCast_mem _ _) (Algebra.subset_adjoin ⟨Sum.inl (Sum.inr (Sum.inl p)), rfl⟩)
      · exact Algebra.subset_adjoin ⟨Sum.inl (Sum.inr (Sum.inr ())), bounded_integral_power_and_root.symm⟩
      · exact mul_mem (natCast_mem _ _) (Algebra.subset_adjoin ⟨Sum.inr y, rfl⟩)
    · refine Algebra.adjoin_le (Set.range_subset_iff.mpr ?_)
      rintro ((a | p | _) | y)
      · exact Algebra.subset_adjoin ⟨Sum.inl a, rfl⟩
      · exact div_scalar_stays_in_subalgebra (pair_index p)
          (Algebra.subset_adjoin ⟨Sum.inr (Sum.inl (Sum.inl p)), rfl⟩)
      · exact Algebra.subset_adjoin ⟨Sum.inr (Sum.inl (Sum.inr ())), bounded_integral_power_and_root⟩
      · exact div_scalar_stays_in_subalgebra (h_param_b y) (Algebra.subset_adjoin ⟨Sum.inr (Sum.inr y), rfl⟩)
  refine ⟨{
    η := ((Σ f : s, Fin (D f)) ⊕ Unit) ⊕ η'
    h_instance_2 := inferInstance
    h_three_le_two_pow := inferInstance
    wt := Sum.elim (Sum.elim (fun p => (p.2 : ℕ)) fun _ => 0) conditional_weight_sq
    gen := gen
    root := Sum.inl (Sum.inr ())
    root_of_unity_bounded_cover := rfl
    wt_root_zero := rfl
    wt_d_integral := ?_
    gen_in_closure := ?_
    integral := ?_
    adjoin_bound := ?_
    normal := ?_ }⟩
  · rintro ((p | _) | y)
    · have h := (algebra_map_preserves_degree_gaussian_theta_transformations (hG p.1 p.2).2).degree_pred_scalar_mul (param_b_k p : ℤ)
      rwa [Int.cast_natCast] at h
    · show is_d_integral_element 0 (algebraMap ℂ (fraction_ring_of_integral_domain g) (root_of_unity_exponential M))
      rw [bounded_integral_power_and_root]
      exact algebra_map_preserves_degree_gaussian_theta_transformations (degree_algebraMap_eq_zero _)
    · have h := (h_ratios y).degree_pred_scalar_mul (aux_expression y : ℤ)
      rwa [Int.cast_natCast] at h
  · rintro ((p | _) | y)
    · exact mul_mem (natCast_mem _ _) (subalgebra_subset_subfield g M (hsub _ (hG p.1 p.2).1))
    · show algebraMap ℂ (fraction_ring_of_integral_domain g) (root_of_unity_exponential M) ∈ cyclotomic_subfield_closure g M
      rw [bounded_integral_power_and_root]
      exact subalgebra_subset_subfield g M (hsub _ (constant_in_lattice M))
    · obtain ⟨P, Q, -, hPQ⟩ := h_ratios_2 y
      refine mul_mem (natCast_mem _ _) ?_
      rw [hPQ]
      exact div_mem (subalgebra_subset_subfield g M (hsub _ (h_aeval_in_closure P)))
        (subalgebra_subset_subfield g M (hsub _ (h_aeval_in_closure Q)))
  · rintro ((p | _) | y)
    exacts [h_even_embedding p, monic_poly_annihilates_algebra_map M, h_integral_element_2 y]
  · intro y hy
    have hRT : Algebra.adjoin ℚ (Set.range (embed_into_ring_of_integers (g := g) M)) ≤
        Algebra.adjoin ℚ (Set.range (Sum.elim (embed_into_ring_of_integers M) gen)) :=
      Algebra.adjoin_mono (by rintro _ ⟨b, rfl⟩; exact ⟨Sum.inl b, rfl⟩)
    let N : Submodule (Algebra.adjoin ℚ (Set.range (embed_into_ring_of_integers (g := g) M))) (fraction_ring_of_integral_domain g) :=
      { carrier := Algebra.adjoin ℚ (Set.range (Sum.elim (embed_into_ring_of_integers M) gen))
        add_mem' := add_mem
        zero_mem' := zero_mem _
        smul_mem' := fun c _ hx => mul_mem (hRT c.2) hx }
    refine module_membership_by_span hs N (fun f hf => ?_) hy
    show ιR f ∈ Algebra.adjoin ℚ _
    rw [show f = ((⟨f, hf⟩ : s) : localized_ring_gaussian_theta_transformations g) from rfl, hfG, map_sum, Finset.sum_range]
    exact sum_mem fun d _ => div_scalar_stays_in_subalgebra (pair_index ⟨⟨f, hf⟩, d⟩)
      (Algebra.subset_adjoin ⟨Sum.inr (Sum.inl (Sum.inl ⟨⟨f, hf⟩, d⟩)), rfl⟩)
  · rw [h_adjoin_eq]
    exact hclosed

end bounded_height_framework_2.gaussian_theta_transformations
