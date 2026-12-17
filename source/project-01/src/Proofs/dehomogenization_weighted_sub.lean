module

public import Proofs.cone_transcendental_relations
public import Proofs.poly_height_coefficient_bounds

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.cone_transcendental_construction.lambda_data

open MvPolynomial bounded_height_framework_2.V.primcodable_structure bounded_integral_presentation.height_bounds_and_integral_closure

section approximation_condition_weighted_triple_approximation
variable {σ : Type}

theorem height_homogeneous_component {g : ℕ} {φ : MvPolynomial σ ℤ} (h : bounded_height_number_field_conditions g φ) (j : ℕ) :
    bounded_height_number_field_conditions g (homogeneousComponent j φ) := by
  classical
  have hs : (homogeneousComponent j φ).support ⊆ φ.support := by
    rw [support_homogeneousComponent]; exact Finset.filter_subset _ _
  refine ⟨le_trans ?_ h.1, le_trans ?_ h.2⟩
  · unfold totalDegree; exact Finset.sup_mono hs
  · calc ∑ a ∈ (homogeneousComponent j φ).support, ((homogeneousComponent j φ).coeff a).natAbs
        ≤ ∑ a ∈ (homogeneousComponent j φ).support, (φ.coeff a).natAbs :=
          Finset.sum_le_sum fun a _ => by rw [coeff_homogeneousComponent]; split_ifs <;> simp
      _ ≤ _ := Finset.sum_le_sum_of_subset hs


end approximation_condition_weighted_triple_approximation

section Expansion
variable {σ K L : Type} [Field K] [Field L] [Algebra K L]

theorem aeval_homogeneous_scaling_weighted_dehomogenization_cone {A : Type} [CommRing A] {P : MvPolynomial σ ℤ} {d : ℕ}
    (hP : P.IsHomogeneous d) (a : A) (z : σ → A) : aeval (fun j => a * z j) P = a ^ d * aeval z P := by
  classical
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw := hP (mem_support_iff.mp hm)
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum] at hw
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hw]
  ring

theorem aeval_homogeneous_scaling_extension {P : MvPolynomial σ ℤ} {d : ℕ} (hP : P.IsHomogeneous d) (T : L)
    (κ : σ → K) : aeval (fun j => T * algebraMap K L (κ j)) P = T ^ d * algebraMap K L (aeval κ P) := by
  rw [aeval_homogeneous_scaling_weighted_dehomogenization_cone hP, show (fun j => algebraMap K L (κ j)) = algebraMap K L ∘ κ from rfl,
    aeval_algebraMap_apply]

def dehomogenization (κ : σ → K) (N : MvPolynomial σ ℤ) : Polynomial K :=
  ∑ m ∈ Finset.range (N.totalDegree + 1), Polynomial.C (aeval κ (homogeneousComponent m N)) * Polynomial.X ^ m

theorem dehomogenization_coeff (κ : σ → K) (N : MvPolynomial σ ℤ) (k : ℕ) :
    (dehomogenization κ N).coeff k = aeval κ (homogeneousComponent k N) := by
  classical
  simp only [dehomogenization, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq,
    Finset.mem_range]
  split_ifs with h
  · rfl
  · rw [homogeneousComponent_eq_zero _ _ (by omega), map_zero]

theorem aeval_map_mvPolynomial (T : L) (κ : σ → K) (N : MvPolynomial σ ℤ) :
    Polynomial.aeval T (dehomogenization κ N) = aeval (fun j => T * algebraMap K L (κ j)) N := by
  conv_rhs => rw [← sum_homogeneousComponent N]
  simp only [dehomogenization, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [aeval_homogeneous_scaling_extension (homogeneousComponent_isHomogeneous m N)]
  ring

def weighted_substitution (κ : σ → K) (c : K) (wt : ℕ) (Q : Polynomial (MvPolynomial σ ℤ)) : Polynomial K :=
  ∑ i ∈ Finset.range (Q.natDegree + 1), dehomogenization κ (Q.coeff i) * Polynomial.C (c ^ i) * Polynomial.X ^ (wt * i)

theorem weighted_substitution_eval (T : L) (κ : σ → K) (c : K) (wt : ℕ) (Q : Polynomial (MvPolynomial σ ℤ)) :
    Polynomial.aeval T (weighted_substitution κ c wt Q) =
      Q.eval₂ (aeval (fun j => T * algebraMap K L (κ j))).toRingHom (algebraMap K L c * T ^ wt) := by
  rw [Polynomial.eval₂_eq_sum_range, weighted_substitution, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, aeval_map_mvPolynomial, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, mul_pow, ← pow_mul]
  ring

def weighted_homogeneous_decomp_weighted_dehomogenization_cone (wt j : ℕ) (Q : Polynomial (MvPolynomial σ ℤ)) : Polynomial (MvPolynomial σ ℤ) :=
  ∑ i ∈ (Finset.range (Q.natDegree + 1)).filter (fun i => wt * i ≤ j),
    Polynomial.monomial i (homogeneousComponent (j - wt * i) (Q.coeff i))

theorem weighted_homogeneous_coeff (wt j : ℕ) (Q : Polynomial (MvPolynomial σ ℤ)) (i : ℕ) :
    (weighted_homogeneous_decomp_weighted_dehomogenization_cone wt j Q).coeff i = if wt * i ≤ j then homogeneousComponent (j - wt * i) (Q.coeff i) else 0 := by
  classical
  simp only [weighted_homogeneous_decomp_weighted_dehomogenization_cone, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
    Finset.mem_filter, Finset.mem_range]
  by_cases h : i < Q.natDegree + 1
  · simp [h]
  · simp [h, Polynomial.coeff_eq_zero_of_natDegree_lt (show Q.natDegree < i by omega)]

theorem weighted_eval_identity (T : L) (κ : σ → K) (c : K) (wt j : ℕ) (Q : Polynomial (MvPolynomial σ ℤ)) :
    (weighted_homogeneous_decomp_weighted_dehomogenization_cone wt j Q).eval₂ (aeval (fun k => T * algebraMap K L (κ k))).toRingHom (algebraMap K L c * T ^ wt) =
      T ^ j * algebraMap K L ((weighted_substitution κ c wt Q).coeff j) := by
  classical
  have hcoeff : (weighted_substitution κ c wt Q).coeff j = ∑ i ∈ (Finset.range (Q.natDegree + 1)).filter (fun i => wt * i ≤ j),
      aeval κ (homogeneousComponent (j - wt * i) (Q.coeff i)) * c ^ i := by
    rw [Finset.sum_filter, weighted_substitution, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_mul_X_pow', Polynomial.coeff_mul_C, dehomogenization_coeff]
  rw [hcoeff, weighted_homogeneous_decomp_weighted_dehomogenization_cone, Polynomial.eval₂_finsetSum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle : wt * i ≤ j := (Finset.mem_filter.1 hi).2
  have hT : T ^ j = T ^ (j - wt * i) * T ^ (wt * i) := by rw [← pow_add, Nat.sub_add_cancel hle]
  rw [Polynomial.eval₂_monomial]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [aeval_homogeneous_scaling_extension (homogeneousComponent_isHomogeneous _ _), map_mul, map_pow, mul_pow, ← pow_mul,
    hT]
  ring

end Expansion

section Cone
variable {ι α β : Type} [Fintype α] [Fintype β] {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L]
  {s ρ n : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {T : L}

open transcendence_cone_existence


theorem cone_value_ring_hom_commutes {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') {m : ℕ} (ℓ : Fin m → β × α × α → ℤ)
    (ρ : ℕ) (θ : α → ι) (u : β → ι) (x : Option ι → S) (j : Fin m) :
    φ (triple_from_pair ℓ ρ θ u x j) = triple_from_pair ℓ ρ θ u (φ ∘ x) j := by
  simp [triple_from_pair, weighted_product_term, map_sum, map_mul, map_pow, map_intCast]

theorem cone_gen_coeff_formula (C : transcendence_cone_existence.Cone s ρ w θ u T n) (j : Fin (n + 2)) :
    cone_generator_sequence C j = T * algebraMap K L (triple_from_pair C.ℓ ρ θ u (fun o : Option ι => o.elim 1 w) j) := by
  have h := cone_value_ring_hom_commutes (algebraMap K L) C.ℓ ρ θ u (fun o : Option ι => o.elim 1 w) j
  rw [h, cone_generator_sequence, triple_from_pair, triple_from_pair, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [weighted_product_term, cone_target_map, Function.comp, Option.elim, map_one]
  ring

end Cone


theorem approx_lift_to_algebra {τ K L : Type} [CommRing K] [CommRing L] [Algebra K L] {y : τ → K} {x : K}
    {g : ℕ} (Z : L) (hx : bounded_dependence_with_constant g y x) :
    bounded_dependence_with_constant g (fun o : Option τ => o.elim Z fun i => algebraMap K L (y i)) (algebraMap K L x) := by
  obtain ⟨H, hH, hb, ratio_le_sum_cross⟩ := hx
  refine ⟨rename (Option.map some) H, fun h => hH ?_, (bounded_poly_closure_properties_holds _ _ g g H H).2.2.2.2.2.2.2.2.2.1 hb _, ?_⟩
  · exact rename_injective _ (Option.map_injective (Option.some_injective _)) (by simpa using h)
  · rw [aeval_rename]
    have hc : ((fun o : Option (Option τ) => o.elim (algebraMap K L x) fun o =>
        o.elim Z fun i => algebraMap K L (y i)) ∘ Option.map some) =
        (algebraMap K L) ∘ (fun o : Option τ => o.elim x y) := by
      funext o; cases o <;> rfl
    rw [hc]
    have h1 := MvPolynomial.eval₂_comp_left (algebraMap K L) (algebraMap ℤ K) (fun o : Option τ => o.elim x y) H
    have h2 : (algebraMap K L).comp (algebraMap ℤ K) = algebraMap ℤ L := RingHom.ext_int _ _
    rw [h2] at h1
    change eval₂ (algebraMap ℤ L) _ H = 0
    rw [← h1]
    change algebraMap K L (aeval (fun o : Option τ => o.elim x y) H) = 0
    rw [ratio_le_sum_cross, map_zero]

section Span
variable {L : Type} [Field L] [CharZero L]

theorem adjoin_element_in_span_powers_order_integral_closure (K' : IntermediateField ℚ L) {y x : L} {F : Polynomial K'} {d : ℕ} (hF : F.Monic)
    (hd : F.natDegree = d) (hy : Polynomial.aeval y F = 0) (hx : x ∈ IntermediateField.adjoin K' {y}) :
    x ∈ Submodule.span K' (Set.range fun i : Fin d => y ^ (i : ℕ)) := by
  subst hd
  have hint : IsIntegral K' y := ⟨F, hF, by rwa [Polynomial.aeval_def] at hy⟩
  have hx' : x ∈ Algebra.adjoin K' {y} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic]; exact hx
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx'
  obtain ⟨p, rfl⟩ := hx'
  have spectrum_map_composition : F ≠ 1 := by rintro rfl; simp at hy
  change Polynomial.aeval y p ∈ _
  rw [← Polynomial.aeval_modByMonic_eq_self_of_root (p := p) hy,
    Polynomial.aeval_eq_sum_range' (Polynomial.natDegree_modByMonic_lt p hF spectrum_map_composition),
    ← Fin.sum_univ_eq_sum_range (fun i => (p %ₘ F).coeff i • y ^ i)]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end Span

section Common
variable {σ : Type}

theorem loc_finite_support {O L : Type} [Fintype O] [DecidableEq O] [Field L] {d b : ℕ} (t : σ → L) (y : L)
    (x : O → L) (a : O → Fin d → L) (p q : O → Fin d → MvPolynomial σ ℤ)
    (hp : ∀ o j, bounded_height_number_field_conditions b (p o j)) (hq : ∀ o j, bounded_height_number_field_conditions b (q o j)) (zero_character_bounded_denominator : ∀ o j, aeval t (q o j) ≠ 0)
    (hpq : ∀ o j, aeval t (q o j) * a o j = aeval t (p o j)) (hx : ∀ o, x o = ∑ j, a o j * y ^ (j : ℕ)) :
    ∃ (D : MvPolynomial σ ℤ) (num : O → Polynomial (MvPolynomial σ ℤ)),
      bounded_height_number_field_conditions ((Fintype.card O * d + 1) * b + d) D ∧
      (∀ o, bounded_univariate_poly_of_mv ((Fintype.card O * d + 1) * b + d) (num o)) ∧ D ≠ 0 ∧
      ∀ o, (num o).eval₂ (aeval t).toRingHom y = aeval t D * x o := by
  classical
  set S : Finset (O × Fin d) := Finset.univ with hS
  have hcard : S.card = Fintype.card O * d := by simp [hS]
  have hle : Fintype.card O * d * b ≤ (Fintype.card O * d + 1) * b + d :=
    le_trans (Nat.mul_le_mul_right b (Nat.le_succ _)) (Nat.le_add_right _ _)
  have log_height_bound_2 : ∀ o j, bounded_height_number_field_conditions (b + Fintype.card O * d * b) (p o j * ∏ k ∈ S.erase (o, j), q k.1 k.2) := by
    intro o j
    have h1 := ((bounded_poly_closure_properties_holds σ (O × Fin d) b b 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 (S.erase (o, j))
      (fun k => q k.1 k.2) fun k _ => hq k.1 k.2).2
    refine monotone_in_degree_ball_containment_algebraic_dependence ?_ (coeff_bound_mul_coefficient_bound_shift (hp o j) h1)
    have : (S.erase (o, j)).card ≤ Fintype.card O * d := hcard ▸ Finset.card_erase_le
    exact Nat.add_le_add_left (Nat.mul_le_mul_right b this) b
  refine ⟨∏ k ∈ S, q k.1 k.2, fun o => ∑ j : Fin d, Polynomial.monomial (j : ℕ)
    (p o j * ∏ k ∈ S.erase (o, j), q k.1 k.2), ?_, fun o => ⟨?_, fun k => ?_⟩, ?_, fun o => ?_⟩
  · have h1 := ((bounded_poly_closure_properties_holds σ (O × Fin d) b b 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 S
      (fun k => q k.1 k.2) fun k _ => hq k.1 k.2).2
    rw [hcard] at h1
    exact monotone_in_degree_ball_containment_algebraic_dependence hle h1
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Polynomial.coeff_monomial]
    split_ifs with h_power_eq_2
    · have := j.2
      omega
    · rfl
  · rw [Polynomial.finsetSum_coeff]
    have h2 := ((bounded_poly_closure_properties_holds σ (Fin d) (b + Fintype.card O * d * b) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1
      (Finset.univ : Finset (Fin d)) (fun j => (Polynomial.monomial (j : ℕ)
        (p o j * ∏ k ∈ S.erase (o, j), q k.1 k.2)).coeff k) fun j _ => by
          rw [Polynomial.coeff_monomial]; split_ifs
          · exact log_height_bound_2 o j
          · exact coeff_bound_zero_coefficient_bound_shift _).1
    refine monotone_in_degree_ball_containment_algebraic_dependence (le_of_eq ?_) h2
    simp only [Finset.card_univ, Fintype.card_fin]
    ring
  · intro h
    have h1 := congrArg (aeval t) h
    rw [map_prod, map_zero] at h1
    exact Finset.prod_ne_zero_iff.2 (fun k _ => zero_character_bounded_denominator k.1 k.2) h1
  · rw [hx o, Finset.mul_sum, Polynomial.eval₂_finsetSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.eval₂_monomial]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_prod]
    rw [← Finset.mul_prod_erase S (fun k => aeval t (q k.1 k.2)) (Finset.mem_univ (o, j))]
    simp only
    rw [← hpq]
    ring

theorem top_homogeneous_component_nonzero_algebraic_independence_bounding {P : MvPolynomial σ ℤ} (hP : P ≠ 0) :
    homogeneousComponent P.totalDegree P ≠ 0 := by
  classical
  obtain ⟨a, ha, hsup⟩ := Finset.exists_mem_eq_sup P.support (MvPolynomial.support_nonempty.2 hP)
    fun m => m.sum fun _ e => e
  intro h
  have total_coeff_degree : Finsupp.degree a = P.totalDegree := by
    rw [totalDegree, hsup, Finsupp.degree_apply]
    rfl
  have h1 : (homogeneousComponent P.totalDegree P).coeff a = (0 : MvPolynomial σ ℤ).coeff a := by rw [h]
  rw [coeff_homogeneousComponent] at h1
  simp only [total_coeff_degree, ↓reduceIte] at h1
  exact (mem_support_iff.1 ha) (h1.trans (by simp))

theorem weighted_decomp_preserves_bound {g wt j : ℕ} {Q : Polynomial (MvPolynomial σ ℤ)} (hQ : bounded_univariate_poly_of_mv g Q) :
    bounded_univariate_poly_of_mv g (weighted_homogeneous_decomp_weighted_dehomogenization_cone wt j Q) := by
  refine ⟨?_, fun i => ?_⟩
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [weighted_homogeneous_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hQ.1; omega)]
    simp
  · rw [weighted_homogeneous_coeff]
    split_ifs
    · exact height_homogeneous_component (hQ.2 i) _
    · exact coeff_bound_zero_coefficient_bound_shift _

end Common

section system_height_transfer
variable {σ K L : Type} [Field K] [Field L] [Algebra K L] {T : L}

theorem transcendental_weighted_decomp_split (hT : Transcendental K T) (κ : σ → K) (c lam : K) (wt δ m : ℕ) (D₀ : MvPolynomial σ ℤ)
    (Q : Polynomial (MvPolynomial σ ℤ))
    (h : Q.eval₂ (aeval (fun j => T * algebraMap K L (κ j))).toRingHom (algebraMap K L c * T ^ wt) =
      aeval (fun j => T * algebraMap K L (κ j)) D₀ * (T ^ δ * algebraMap K L lam)) :
    (weighted_homogeneous_decomp_weighted_dehomogenization_cone wt (m + δ) Q).eval₂ (aeval (fun j => T * algebraMap K L (κ j))).toRingHom
        (algebraMap K L c * T ^ wt) =
      aeval (fun j => T * algebraMap K L (κ j)) (homogeneousComponent m D₀) * (T ^ δ * algebraMap K L lam) := by
  have h2 : weighted_substitution κ c wt Q = dehomogenization κ D₀ * Polynomial.C lam * Polynomial.X ^ δ := by
    rw [← sub_eq_zero]
    refine transcendental_iff.1 hT _ ?_
    rw [map_sub, weighted_substitution_eval, h, map_mul, map_mul, aeval_map_mvPolynomial, Polynomial.aeval_C, map_pow,
      Polynomial.aeval_X, sub_eq_zero]
    ring
  rw [weighted_eval_identity, h2, Polynomial.coeff_mul_X_pow, Polynomial.coeff_mul_C, dehomogenization_coeff,
    aeval_homogeneous_scaling_extension (homogeneousComponent_isHomogeneous m D₀), map_mul, pow_add]
  ring

end system_height_transfer

section Equation
variable {ι α β : Type} [Fintype α] [Fintype β] {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L]
  {s ρ n : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {T : L}

theorem cone_monic_polynomial_existence (C : transcendence_cone_existence.Cone s ρ w θ u T n) : ∃ F' : Polynomial (gen (cone_generator_sequence C)),
    F'.Monic ∧ F'.natDegree = C.F.natDegree ∧ Polynomial.aeval C.y F' = 0 := by
  let φ : MvPolynomial (Fin (n + 2)) ℤ →+* gen (cone_generator_sequence C) :=
    (aeval fun j => (⟨cone_generator_sequence C j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩ : gen (cone_generator_sequence C))).toRingHom
  have hφ : (algebraMap (gen (cone_generator_sequence C)) L).comp φ = (aeval (cone_generator_sequence C)).toRingHom :=
    MvPolynomial.ringHom_ext (fun _ => by simp [φ]) (fun j => by simp [φ])
  refine ⟨C.F.map φ, C.monic.map φ, C.monic.natDegree_map φ, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hφ]
  exact (C.minimal C.F).2 dvd_rfl

end Equation

end bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.cone_transcendental_construction.lambda_data
