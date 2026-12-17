module
public import Proofs.frobenius_weighted_homogeneity

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure
open MvPolynomial

section Weights
variable {k : Type*} [CommRing k] {w : Fin 2 → ℕ}

theorem weighted_homogeneous_congr {φ : MvPolynomial (Fin 2) k} {n n' : ℕ}
    (h : φ.IsWeightedHomogeneous w n) (e : n = n') : φ.IsWeightedHomogeneous w n' := e ▸ h

theorem zero_is_weighted_homogeneous_weighted_homogeneity_frobenius_approximation_3 {φ : MvPolynomial (Fin 2) k} (hφ : φ = 0) (n : ℕ) :
    φ.IsWeightedHomogeneous w n := by
  subst hφ
  intro d hd
  simp at hd

theorem sum_weighted_homogeneous {ι : Type*} (s : Finset ι) (φ : ι → MvPolynomial (Fin 2) k) {n : ℕ}
    (h : ∀ i ∈ s, (φ i).IsWeightedHomogeneous w n) : (∑ i ∈ s, φ i).IsWeightedHomogeneous w n :=
  (mem_weightedHomogeneousSubmodule k w n _).1
    (Submodule.sum_mem _ fun i hi => (mem_weightedHomogeneousSubmodule k w n (φ i)).2 (h i hi))

theorem sub_weighted_homogeneous_weighted_homogeneity_frobenius_approximation_4 {φ ψ : MvPolynomial (Fin 2) k} {n : ℕ}
    (hφ : φ.IsWeightedHomogeneous w n) (hψ : ψ.IsWeightedHomogeneous w n) : (φ - ψ).IsWeightedHomogeneous w n :=
  (mem_weightedHomogeneousSubmodule k w n _).1
    (Submodule.sub_mem _ ((mem_weightedHomogeneousSubmodule k w n φ).2 hφ)
      ((mem_weightedHomogeneousSubmodule k w n ψ).2 hψ))

theorem neg_weighted_homogeneous_weighted_homogeneity_frobenius_approximation_3 {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (hφ : φ.IsWeightedHomogeneous w n) : (-φ).IsWeightedHomogeneous w n :=
  (mem_weightedHomogeneousSubmodule k w n _).1 (Submodule.neg_mem _ ((mem_weightedHomogeneousSubmodule k w n φ).2 hφ))

theorem scalar_mul_weighted_homogeneous_weighted_homogeneity_frobenius_approximation_3 {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (h : φ.IsWeightedHomogeneous w n) (r : k) : (C r * φ).IsWeightedHomogeneous w n := by
  intro d hd
  rw [coeff_C_mul] at hd
  exact h (right_ne_zero_of_mul hd)

theorem map_weighted_homogeneous {k' : Type*} [CommRing k'] (f : k →+* k') {φ : MvPolynomial (Fin 2) k}
    {n : ℕ} (h : φ.IsWeightedHomogeneous w n) : (map f φ).IsWeightedHomogeneous w n := by
  intro d hd
  rw [coeff_map] at hd
  exact h fun h0 => hd (by rw [h0, map_zero])

theorem pderiv_weighted_homogeneous_weighted_homogeneity_frobenius_approximation_4 {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (h : φ.IsWeightedHomogeneous w n) (i : Fin 2) : (pderiv i φ).IsWeightedHomogeneous w (n - w i) := by
  intro d hd
  rw [coeff_pderiv] at hd
  have h2 := h (left_ne_zero_of_mul hd)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega

theorem expand_preserves_weighted_homogeneity (q : ℕ) {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (h : φ.IsWeightedHomogeneous w n) : (expand q φ).IsWeightedHomogeneous w (q * n) := by
  rw [φ.as_sum, map_sum]
  refine sum_weighted_homogeneous _ _ fun d hd => ?_
  rw [expand_monomial]
  have hdn : Finsupp.weight w d = n := h (mem_support_iff.1 hd)
  refine isWeightedHomogeneous_monomial _ _ _ ?_
  rw [map_nsmul, hdn, smul_eq_mul]

end Weights

theorem weight_of_wt_finsupp (a b : ℕ) (d : Fin 2 →₀ ℕ) : Finsupp.weight (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) d = d 0 * a + d 1 * b := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_two, bounded_height_framework.diophantine_approximation_bounds_2.wt]

theorem frobenius_weighted_homogeneous (p : ℕ) {w : Fin 2 → ℕ} {Φ : MvPolynomial (Fin 2) ℤ} {δ : ℕ}
    (h : Φ.IsWeightedHomogeneous w δ) : (frobenius_defect_divided p Φ).IsWeightedHomogeneous w (p * δ) := by
  have hD : (expand p Φ - Φ ^ p).IsWeightedHomogeneous w (p * δ) :=
    sub_weighted_homogeneous_weighted_homogeneity_frobenius_approximation_4 (expand_preserves_weighted_homogeneity p h) (by simpa using h.pow p)
  unfold frobenius_defect_divided
  exact sum_weighted_homogeneous _ _ fun d hd =>
    isWeightedHomogeneous_monomial _ _ _ (hD (mem_support_iff.1 hd))

section Expansion
variable {R : Type*} [CommRing R]

def taylor_coefficient_sum (T : ℕ) (u v : R) (Q : Polynomial R) (j : ℕ) : R :=
  ∑ i ∈ Finset.range (T + 1), Q.coeff i * u ^ (T - i) * (i.choose j : R) * (-v) ^ (i - j)

theorem taylor_coefficient_vanishes {T j : ℕ} (hj : T < j) (u v : R) (Q : Polynomial R) : taylor_coefficient_sum T u v Q j = 0 := by
  unfold taylor_coefficient_sum
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Nat.choose_eq_zero_of_lt (by simp at hi; omega)]
  simp

theorem polynomial_expansion_identity_weighted_homogeneity_frobenius_approximation {T : ℕ} (u v : R) {Q : Polynomial R} (hQ : Q.natDegree ≤ T) :
    Polynomial.C (u ^ T) * Q = ∑ j ∈ Finset.range (T + 1),
      Polynomial.C (taylor_coefficient_sum T u v Q j) * (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ j := by
  set om := Polynomial.C u * Polynomial.X + Polynomial.C v with hom
  have hQ' : Q = ∑ i ∈ Finset.range (T + 1), Polynomial.C (Q.coeff i) * Polynomial.X ^ i := by
    conv_lhs => rw [Q.as_sum_range' (T + 1) (by omega)]
    simp only [Polynomial.C_mul_X_pow_eq_monomial]
  have hX : Polynomial.C u * Polynomial.X = om + Polynomial.C (-v) := by
    rw [hom, map_neg]
    ring
  have key : ∀ i ∈ Finset.range (T + 1), Polynomial.C (u ^ T) * (Polynomial.C (Q.coeff i) * Polynomial.X ^ i) =
      ∑ j ∈ Finset.range (T + 1), Polynomial.C (Q.coeff i * u ^ (T - i) * (i.choose j : R) * (-v) ^ (i - j)) *
        om ^ j := by
    intro i hi
    have h_mem_subring : i ≤ T := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hu : u ^ T = u ^ (T - i) * u ^ i := by rw [← pow_add, Nat.sub_add_cancel h_mem_subring]
    have h1 : Polynomial.C (u ^ T) * (Polynomial.C (Q.coeff i) * Polynomial.X ^ i) =
        Polynomial.C (Q.coeff i * u ^ (T - i)) * (Polynomial.C u * Polynomial.X) ^ i := by
      rw [hu, mul_pow]
      simp only [map_mul, map_pow]
      ring
    rw [h1, hX, add_pow, Finset.mul_sum, Finset.sum_subset (Finset.range_mono (by omega : i + 1 ≤ T + 1))]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp only [map_mul, map_pow, map_natCast, map_neg]
      ring
    · intro j _ hj
      rw [Finset.mem_range, not_lt] at hj
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
  conv_lhs => rw [hQ']
  rw [Finset.mul_sum, Finset.sum_congr rfl key, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [taylor_coefficient_sum, map_sum, Finset.sum_mul]

def taylor_coefficient_linear_map_weighted_homogeneity_frobenius_approximation (T : ℕ) (u v : R) (j : ℕ) : Polynomial R →ₗ[R] R where
  toFun Q := taylor_coefficient_sum T u v Q j
  map_add' Q₁ Q₂ := by simp only [taylor_coefficient_sum, Polynomial.coeff_add, add_mul, Finset.sum_add_distrib]
  map_smul' c Q := by
    simp only [taylor_coefficient_sum, Polynomial.coeff_smul, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

end Expansion

section section_name_29
variable (p : ℕ) [Fact p.Prime]

theorem frobenius_pth_power_identity (l m : ZMod p) (Ψ : MvPolynomial (Fin 2) ℤ) :
    computably_presentable_predicate_closure p l m Ψ ^ p = C (algebraMap (ZMod p) (base_ring_p p) l) * pderiv 0 (reduce_phi_mod_p p Ψ) ^ p +
      C (algebraMap (ZMod p) (base_ring_p p) m) * pderiv 1 (reduce_phi_mod_p p Ψ) ^ p := by
  have : CharP (base_ring_p p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (base_ring_p p)).injective p
  have hc : ∀ t : ZMod p, (C (algebraMap (ZMod p) (base_ring_p p) t) : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) ^ p = C (algebraMap (ZMod p) (base_ring_p p) t) := by
    intro t
    rw [← map_pow, ← map_pow, ZMod.pow_card]
  rw [computably_presentable_predicate_closure, add_pow_char, mul_pow, mul_pow, hc, hc]

theorem polynomial_identity_with_parameters (a b : ℕ) (l m : ZMod p) (Ψ : MvPolynomial (Fin 2) ℤ) :
    weighted_difference_poly p a b l m Ψ = Polynomial.C (computably_presentable_predicate_closure p l m Ψ ^ p) * Polynomial.X + Polynomial.C
      (C (algebraMap (ZMod p) (base_ring_p p) l) * (C (b : base_ring_p p) * X 1 ^ p * reduce_frobenius_defect p Ψ) -
        C (algebraMap (ZMod p) (base_ring_p p) m) * (C (a : base_ring_p p) * X 0 ^ p * reduce_frobenius_defect p Ψ)) := by
  rw [frobenius_pth_power_identity]
  simp only [weighted_difference_poly, auxiliary_poly_b, auxiliary_poly_a, map_add, map_sub, map_mul]
  ring

theorem weighted_homogeneous_decomposition_weighted_homogeneity_frobenius_approximation {a b δ : ℕ} (l m : ZMod p) {Φ : MvPolynomial (Fin 2) ℤ}
    (hΦ : Φ.IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) δ) (ha : a ≤ δ) (hb : b ≤ δ) (p_j_eq_two_false : a = b ∨ l * m = 0) :
    ∃ g : ℕ, (computably_presentable_predicate_closure p l m Φ).IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) g ∧
      (C (algebraMap (ZMod p) (base_ring_p p) l) * (C (b : base_ring_p p) * X 1 ^ p * reduce_frobenius_defect p Φ) -
        C (algebraMap (ZMod p) (base_ring_p p) m) * (C (a : base_ring_p p) * X 0 ^ p * reduce_frobenius_defect p Φ)).IsWeightedHomogeneous
          (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) (p * g + p * (a + b)) := by
  have hP : (reduce_phi_mod_p p Φ).IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) δ := map_weighted_homogeneous _ hΦ
  have hX : (pderiv 0 (reduce_phi_mod_p p Φ)).IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) (δ - a) := by
    simpa [bounded_height_framework.diophantine_approximation_bounds_2.wt] using pderiv_weighted_homogeneous_weighted_homogeneity_frobenius_approximation_4 hP 0
  have hY : (pderiv 1 (reduce_phi_mod_p p Φ)).IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) (δ - b) := by
    simpa [bounded_height_framework.diophantine_approximation_bounds_2.wt] using pderiv_weighted_homogeneous_weighted_homogeneity_frobenius_approximation_4 hP 1
  have hc : (reduce_frobenius_defect p Φ).IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) (p * δ) :=
    map_weighted_homogeneous _ (frobenius_weighted_homogeneous p hΦ)
  have hA : (C (b : base_ring_p p) * X 1 ^ p * reduce_frobenius_defect p Φ).IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) (p * b + p * δ) :=
    weighted_homogeneous_congr
      (((isWeightedHomogeneous_C _ _).mul ((isWeightedHomogeneous_X (base_ring_p p) (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) 1).pow p)).mul hc)
      (by simp [bounded_height_framework.diophantine_approximation_bounds_2.wt])
  have hB : (C (a : base_ring_p p) * X 0 ^ p * reduce_frobenius_defect p Φ).IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) (p * a + p * δ) :=
    weighted_homogeneous_congr
      (((isWeightedHomogeneous_C _ _).mul ((isWeightedHomogeneous_X (base_ring_p p) (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) 0).pow p)).mul hc)
      (by simp [bounded_height_framework.diophantine_approximation_bounds_2.wt])
  rcases p_j_eq_two_false with hab | hlm
  · refine ⟨δ - a, ?_, ?_⟩
    · rw [computably_presentable_predicate_closure]
      exact (scalar_mul_weighted_homogeneous_weighted_homogeneity_frobenius_approximation_3 hX _).add
        (scalar_mul_weighted_homogeneous_weighted_homogeneity_frobenius_approximation_3 (weighted_homogeneous_congr hY (by rw [hab])) _)
    · refine sub_weighted_homogeneous_weighted_homogeneity_frobenius_approximation_4
        (scalar_mul_weighted_homogeneous_weighted_homogeneity_frobenius_approximation_3 (weighted_homogeneous_congr hA ?_) _)
        (scalar_mul_weighted_homogeneous_weighted_homogeneity_frobenius_approximation_3 (weighted_homogeneous_congr hB ?_) _)
      · zify [ha]
        ring
      · subst hab
        zify [ha]
        ring
  · rcases mul_eq_zero.1 hlm with hl | hm
    · refine ⟨δ - b, ?_, ?_⟩
      · rw [computably_presentable_predicate_closure]
        simp only [hl, map_zero, zero_mul, zero_add]
        exact scalar_mul_weighted_homogeneous_weighted_homogeneity_frobenius_approximation_3 hY _
      · simp only [hl, map_zero, zero_mul, zero_sub]
        exact neg_weighted_homogeneous_weighted_homogeneity_frobenius_approximation_3 (scalar_mul_weighted_homogeneous_weighted_homogeneity_frobenius_approximation_3
          (weighted_homogeneous_congr hB (by zify [hb]; ring)) _)
    · refine ⟨δ - a, ?_, ?_⟩
      · rw [computably_presentable_predicate_closure]
        simp only [hm, map_zero, zero_mul, add_zero]
        exact scalar_mul_weighted_homogeneous_weighted_homogeneity_frobenius_approximation_3 hX _
      · simp only [hm, map_zero, zero_mul, sub_zero]
        exact scalar_mul_weighted_homogeneous_weighted_homogeneity_frobenius_approximation_3 (weighted_homogeneous_congr hA (by zify [ha]; ring)) _

theorem weighted_homogeneous_unit {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {h : mv_poly_ring_weighted_homogeneity_frobenius_approximation p}
    (hh : h.IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) 0) (kernel_nonzero : h ≠ 0) : IsUnit h := by
  have hC : h = C (h.coeff 0) := by
    ext d
    rw [coeff_C]
    split_ifs with hd
    · rw [hd]
    · by_contra hcd
      have hw := hh hcd
      rw [weight_of_wt_finsupp] at hw
      obtain ⟨h0, h1⟩ := Nat.add_eq_zero_iff.1 hw
      refine hd (Finsupp.ext fun i => ?_)
      fin_cases i
      · simp [(Nat.mul_eq_zero.1 h0).resolve_right ha.ne']
      · simp [(Nat.mul_eq_zero.1 h1).resolve_right hb.ne']
  rw [hC]
  exact (isUnit_iff_ne_zero.2 fun h0 => kernel_nonzero (by rw [hC, h0, map_zero])).map C

def poly_implies_tower_bound (q : ℕ × ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 q.1 + Finsupp.single 1 q.2

theorem to_finsupp_injective : Function.Injective poly_implies_tower_bound := by
  intro q q' h
  have h0 := congrArg (fun d => d 0) h
  have h1 := congrArg (fun d => d 1) h
  simp [poly_implies_tower_bound] at h0 h1
  exact Prod.ext h0 h1

def fiber_set_weighted_homogeneity_frobenius_approximation (a b E j : ℕ) : Finset (ℕ × ℕ) :=
  if p * (a + b) * j ≤ E then
    (Finset.range (E - p * (a + b) * j + 1) ×ˢ Finset.range (E - p * (a + b) * j + 1)).filter
      fun q => a * q.1 + b * q.2 = E - p * (a + b) * j
  else ∅

abbrev represents (a b E T : ℕ) : Type := (j : Fin (T + 1)) → fiber_set_weighted_homogeneity_frobenius_approximation p a b E j → base_ring_p p

def graded_mvar_component (a b E T : ℕ) (f : represents p a b E T) (j : Fin (T + 1)) : mv_poly_ring_weighted_homogeneity_frobenius_approximation p :=
  ∑ q : fiber_set_weighted_homogeneity_frobenius_approximation p a b E j, monomial (poly_implies_tower_bound q.1) (f j q)

def graded_poly_map (a b E T : ℕ) : represents p a b E T →ₗ[base_ring_p p] poly_over_mv_poly p where
  toFun f := ∑ j : Fin (T + 1), Polynomial.monomial (j : ℕ) (graded_mvar_component p a b E T f j)
  map_add' f g := by simp [graded_mvar_component, Finset.sum_add_distrib]
  map_smul' c f := by simp [graded_mvar_component, Finset.smul_sum, Polynomial.smul_monomial, MvPolynomial.smul_monomial]

variable {p}

theorem graded_poly_coeff {a b E T : ℕ} (f : represents p a b E T) (j : Fin (T + 1)) :
    (graded_poly_map p a b E T f).coeff j = graded_mvar_component p a b E T f j := by
  simp only [graded_poly_map, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    rw [if_neg fun h => hij (Fin.ext h)]
  · intro h
    exact absurd (Finset.mem_univ j) h

theorem graded_poly_high_coeff_zero {a b E T : ℕ} (f : represents p a b E T) {j : ℕ} (hj : T < j) :
    (graded_poly_map p a b E T f).coeff j = 0 := by
  simp only [graded_poly_map, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  exact Finset.sum_eq_zero fun i _ => if_neg (by have := i.isLt; omega)

theorem graded_poly_satisfies_constraint {a b E T : ℕ} (f : represents p a b E T) : weighted_homogeneous_degree_bound_weighted_homogeneity_frobenius_approximation p a b E (graded_poly_map p a b E T f) := by
  intro j
  by_cases h_j_not_mem_t : j < T + 1
  · have hc : (graded_poly_map p a b E T f).coeff j = graded_mvar_component p a b E T f ⟨j, h_j_not_mem_t⟩ := graded_poly_coeff f ⟨j, h_j_not_mem_t⟩
    rw [hc]
    constructor
    · refine sum_weighted_homogeneous _ _ fun q _ => isWeightedHomogeneous_monomial _ _ _ ?_
      rcases q with ⟨x, hq⟩
      dsimp only [Fin.val_mk] at hq
      unfold fiber_set_weighted_homogeneity_frobenius_approximation at hq
      split_ifs at hq with hE
      · rw [Finset.mem_filter] at hq
        rw [weight_of_wt_finsupp, ← hq.2]
        simp [poly_implies_tower_bound, mul_comm]
      · simp at hq
    · intro hE
      refine Finset.sum_eq_zero fun q _ => ?_
      rcases q with ⟨x, hq⟩
      dsimp only [Fin.val_mk] at hq
      unfold fiber_set_weighted_homogeneity_frobenius_approximation at hq
      rw [if_neg (by omega)] at hq
      simp at hq
  · rw [graded_poly_high_coeff_zero f (by omega)]
    exact ⟨zero_is_weighted_homogeneous_weighted_homogeneity_frobenius_approximation_3 rfl _, fun _ => rfl⟩

theorem graded_poly_nat_degree_le {a b E T : ℕ} (f : represents p a b E T) : (graded_poly_map p a b E T f).natDegree ≤ T :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun _ hj => graded_poly_high_coeff_zero f (by exact_mod_cast hj)

theorem graded_poly_nonzero_weighted_homogeneity_frobenius_approximation {a b E T : ℕ} {f : represents p a b E T} (hf : f ≠ 0) : graded_poly_map p a b E T f ≠ 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hf
  obtain ⟨q, hq⟩ := Function.ne_iff.1 hj
  intro h0
  apply hq
  have hc := congrArg (fun P : poly_over_mv_poly p => (P.coeff j).coeff (poly_implies_tower_bound q.1)) h0
  simp only [graded_poly_coeff, Polynomial.coeff_zero, MvPolynomial.coeff_zero, graded_mvar_component, coeff_sum,
    coeff_monomial] at hc
  rw [Finset.sum_eq_single q] at hc
  · simpa using hc
  · intro q' _ hq'
    rw [if_neg fun he => hq' (Subtype.ext (to_finsupp_injective he))]
  · intro h
    exact absurd (Finset.mem_univ q) h

theorem graded_coeff_finrank (a b E T : ℕ) : Module.finrank (base_ring_p p) (represents p a b E T) =
    ∑ j ∈ Finset.range (T + 1), (if p * (a + b) * j ≤ E then padic_definable_families a b (E - p * (a + b) * j) else 0) := by
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  rw [Fin.sum_univ_eq_sum_range (fun j => (fiber_set_weighted_homogeneity_frobenius_approximation p a b E j).card) (T + 1)]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold fiber_set_weighted_homogeneity_frobenius_approximation padic_definable_families
  split_ifs <;> simp

theorem bracket_weighted_homogeneous {a b E T unit_of_not_dvd j : ℕ} {u v : mv_poly_ring_weighted_homogeneity_frobenius_approximation p} {Q : poly_over_mv_poly p} (hQ : weighted_homogeneous_degree_bound_weighted_homogeneity_frobenius_approximation p a b E Q)
    (hu : u.IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) unit_of_not_dvd)
    (boolean_component_weight : v.IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) (unit_of_not_dvd + p * (a + b))) (hj : j ≤ T) :
    (taylor_coefficient_sum T u v Q j).IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) (E + T * unit_of_not_dvd - j * (unit_of_not_dvd + p * (a + b))) := by
  unfold taylor_coefficient_sum
  refine sum_weighted_homogeneous _ _ fun i hi => ?_
  have h_mem_subring : i ≤ T := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  by_cases hji : j ≤ i
  swap
  · exact zero_is_weighted_homogeneous_weighted_homogeneity_frobenius_approximation_3 (by rw [Nat.choose_eq_zero_of_lt (by omega)]; simp) _
  by_cases hE : p * (a + b) * i ≤ E
  swap
  · exact zero_is_weighted_homogeneous_weighted_homogeneity_frobenius_approximation_3 (by rw [(hQ i).2 (by omega)]; simp) _
  have hc : ((i.choose j : ℕ) : mv_poly_ring_weighted_homogeneity_frobenius_approximation p).IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) 0 := by
    rw [← map_natCast (C : base_ring_p p →+* mv_poly_ring_weighted_homogeneity_frobenius_approximation p)]
    exact isWeightedHomogeneous_C _ _
  refine weighted_homogeneous_congr ((((hQ i).1.mul (hu.pow (T - i))).mul hc).mul
    ((neg_weighted_homogeneous_weighted_homogeneity_frobenius_approximation_3 boolean_component_weight).pow (i - j))) ?_
  simp only [smul_eq_mul, add_zero]
  have h1 : j * unit_of_not_dvd ≤ T * unit_of_not_dvd := Nat.mul_le_mul_right unit_of_not_dvd hj
  have h2 : p * (a + b) * j ≤ p * (a + b) * i := Nat.mul_le_mul_left _ hji
  have h3 : j * (unit_of_not_dvd + p * (a + b)) ≤ E + T * unit_of_not_dvd := by nlinarith
  zify [hE, h_mem_subring, hji, h3]
  ring

end section_name_29

theorem noninjective_if_dim_drop {k V W : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W] (F : V →ₗ[k] W)
    (h : Module.finrank k W < Module.finrank k V) : ∃ x, x ≠ 0 ∧ F x = 0 := by
  have h1 := F.finrank_range_add_finrank_ker
  have h2 := (LinearMap.range F).finrank_le
  have hk : 0 < Module.finrank k (LinearMap.ker F) := by omega
  obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.1 hk
  exact ⟨x, fun h0 => hx ((Submodule.coe_eq_zero).1 h0), LinearMap.mem_ker.1 x.2⟩

theorem main_result_weighted_homogeneity_frobenius_approximation (h_vanishing_implies_2 : linear_map_vanishing_implies_divisibility) (weighted_homogeneous_2 : weighted_homogeneous_polynomial_expansion) (coprime_coeff_divisibility : relprime_coefficient_divisibility) : existence_of_vanishing_poly := by
  intro p _ a b δ E T n l m Φ ha hb hab hdvd _ hΦ kernel_nonzero hrel p_j_eq_two_false h_factorization_10
  have hh : (reduce_phi_mod_p p Φ).IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) δ := map_weighted_homogeneous _ hΦ
  have hlt : Module.finrank (base_ring_p p) ((j : Fin (T + 1)) → Fin (p * (n - j) * (δ / (a * b))) → base_ring_p p) <
      Module.finrank (base_ring_p p) (represents p a b E T) := by
    rw [graded_coeff_finrank, Module.finrank_pi_fintype]
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun j => p * (n - j) * (δ / (a * b))) (T + 1)]
    exact h_factorization_10
  by_cases hu : IsUnit (reduce_phi_mod_p p Φ)
  · obtain ⟨f, hf, -⟩ := noninjective_if_dim_drop
      (0 : represents p a b E T →ₗ[base_ring_p p] ((j : Fin (T + 1)) → Fin (p * (n - j) * (δ / (a * b))) → base_ring_p p)) hlt
    exact ⟨graded_poly_map p a b E T f, graded_poly_nonzero_weighted_homogeneity_frobenius_approximation hf, graded_poly_satisfies_constraint f, graded_poly_nat_degree_le f,
      0, 0, 0, fun _ => 0, zero_is_weighted_homogeneous_weighted_homogeneity_frobenius_approximation_3 rfl 0, isRelPrime_zero_left.2 hu,
      fun _ => dvd_zero _, by simp⟩
  have hδ : δ ≠ 0 := fun h0 => hu (weighted_homogeneous_unit p ha hb (h0 ▸ hh) kernel_nonzero)
  have hab' : a * b ≤ δ := Nat.le_of_dvd (Nat.pos_of_ne_zero hδ) hdvd
  have delta_pow_ne_zero : a ≤ δ := le_trans (Nat.le_mul_of_pos_right a hb) hab'
  have term_tefixz : b ≤ δ := le_trans (Nat.le_mul_of_pos_left b ha) hab'
  obtain ⟨g, hg, boolean_component_weight⟩ := weighted_homogeneous_decomposition_weighted_homogeneity_frobenius_approximation p l m hΦ delta_pow_ne_zero term_tefixz p_j_eq_two_false
  rw [polynomial_identity_with_parameters]
  have h_valuation_bounds : (computably_presentable_predicate_closure p l m Φ ^ p).IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) (p * g) := by
    simpa using hg.pow p
  have h_alg_extension_eq : IsRelPrime (computably_presentable_predicate_closure p l m Φ ^ p) (reduce_phi_mod_p p Φ) := hrel.pow_left
  generalize computably_presentable_predicate_closure p l m Φ ^ p = u at h_valuation_bounds h_alg_extension_eq ⊢
  generalize (C (algebraMap (ZMod p) (base_ring_p p) l) * (C (b : base_ring_p p) * X 1 ^ p * reduce_frobenius_defect p Φ) -
    C (algebraMap (ZMod p) (base_ring_p p) m) * (C (a : base_ring_p p) * X 0 ^ p * reduce_frobenius_defect p Φ)) = v at boolean_component_weight ⊢
  choose L hL using fun j : Fin (T + 1) => h_vanishing_implies_2 p a b δ (p * (n - j))
    (E + T * (p * g) - j * (p * g + p * (a + b))) (reduce_phi_mod_p p Φ) ha hb hab hdvd kernel_nonzero hh
  let F := LinearMap.pi fun j : Fin (T + 1) => (L j).comp
    (((taylor_coefficient_linear_map_weighted_homogeneity_frobenius_approximation T u v j).restrictScalars (base_ring_p p)).comp (graded_poly_map p a b E T))
  obtain ⟨f, hf, hF⟩ := noninjective_if_dim_drop F hlt
  refine ⟨graded_poly_map p a b E T f, graded_poly_nonzero_weighted_homogeneity_frobenius_approximation hf, graded_poly_satisfies_constraint f, graded_poly_nat_degree_le f,
    u ^ T, T * (p * g), T, fun j => taylor_coefficient_sum T u v (graded_poly_map p a b E T f) j,
    by simpa using h_valuation_bounds.pow T, h_alg_extension_eq.pow_left, fun j => ?_,
    polynomial_expansion_identity_weighted_homogeneity_frobenius_approximation u v (graded_poly_nat_degree_le f)⟩
  beta_reduce
  by_cases h_j_not_mem_t : j ≤ T
  · have hz := congrFun hF ⟨j, by omega⟩
    have := hL ⟨j, by omega⟩ _ (bracket_weighted_homogeneous (graded_poly_satisfies_constraint f) h_valuation_bounds boolean_component_weight h_j_not_mem_t) hz
    rw [← mul_tsub]
    exact this
  · rw [taylor_coefficient_vanishes (by omega)]
    exact dvd_zero _

end bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure
