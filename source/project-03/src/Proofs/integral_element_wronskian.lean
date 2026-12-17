module
public import Proofs.frame_trace_polynomials

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

namespace Frame

variable {F K : Type} [Field F] [Field K] [Algebra F K] {η : Frame F K}

private theorem aeval_aeval_eq_eval_Frame (x y : K) (P : F[X][Y]) :
    aevalAeval x y P = P.eval₂ (aeval x).toRingHom y := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, eval₂_add]
  | monomial n a => simp [← C_mul_X_pow_eq_monomial]

private theorem subalgebra_elements_integral_algebraic_independence_bounding {S : Subalgebra F K} {x : K} (hx : x ∈ S) : IsIntegral S x :=
  isIntegral_algebraMap (x := (⟨x, hx⟩ : S))

private theorem isIntegral_of_eval_eq_zero {R : Type*} [CommRing R] [Algebra R K] {p : K[X]} (hp : p.Monic)
    (hc : ∀ i, IsIntegral R (p.coeff i)) {v : K} (boolean_component_weight : p.eval₂ (RingHom.id K) v = 0) :
    IsIntegral R v := by
  obtain ⟨q, hq, -, int_to_mv_polynomial_map⟩ := lifts_and_natDegree_eq_and_monic (f := algebraMap (integralClosure R K) K)
    ((lifts_iff_coeff_lifts p).2 fun n => ⟨⟨_, hc n⟩, rfl⟩) hp
  rw [← hq, eval₂_map, RingHom.id_comp] at boolean_component_weight
  exact isIntegral_trans v ⟨q, int_to_mv_polynomial_map, boolean_component_weight⟩

theorem membership_iff_monic_bivariate_vanishing {u : K} : η.is_integral_over_adjoin u ↔ ∃ P : F[X][Y], P.Monic ∧ aevalAeval η.T u P = 0 := by
  let φ : F[X] →+* Algebra.adjoin F {η.T} :=
    (aeval (⟨η.T, Algebra.self_mem_adjoin_singleton F η.T⟩ : Algebra.adjoin F {η.T})).toRingHom
  have e : (algebraMap (Algebra.adjoin F {η.T}) K).comp φ = (aeval η.T).toRingHom :=
    ringHom_ext (fun a => by simp [φ]) (by simp [φ])
  simp_rw [aeval_aeval_eq_eval_Frame]
  constructor
  · rintro ⟨p, pm, hp⟩
    have hφ : Function.Surjective φ := by
      rintro ⟨a, ha⟩
      rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
      obtain ⟨q, rfl⟩ := ha
      exact ⟨q, Subtype.ext (by simp [φ, aeval_subalgebra_coe])⟩
    obtain ⟨q, hq, -, int_to_mv_polynomial_map⟩ := lifts_and_natDegree_eq_and_monic
      ((lifts_iff_coeff_lifts p).2 fun n => hφ _) pm
    exact ⟨q, int_to_mv_polynomial_map, by rw [← e, ← eval₂_map, hq]; exact hp⟩
  · rintro ⟨P, hP, hu⟩
    exact ⟨P.map φ, hP.map φ, by rw [eval₂_map, e]; exact hu⟩

private theorem inverse_of_T_is_integral : IsIntegral (Algebra.adjoin F {η.T⁻¹}) η.T⁻¹ :=
  subalgebra_elements_integral_algebraic_independence_bounding (Algebra.self_mem_adjoin_singleton F _)

private theorem base_case_degree_zero_Frame {D : ℕ} : η.frame_condition_D D 0 :=
  ⟨isIntegral_zero, by rw [zero_div]; exact isIntegral_zero⟩

private theorem base_case_degree_one_Frame : η.frame_condition_D 0 1 :=
  ⟨isIntegral_one, by rw [pow_zero, div_one]; exact isIntegral_one⟩

private theorem base_case_degree_one_T : η.frame_condition_D 1 η.T :=
  ⟨subalgebra_elements_integral_algebraic_independence_bounding (Algebra.self_mem_adjoin_singleton F _), by
    rw [pow_one, div_self η.transcendental.ne_zero]; exact isIntegral_one⟩

theorem frame_condition_D.mono {D D' : ℕ} {u : K} (h : η.frame_condition_D D u) (hD : D ≤ D') : η.frame_condition_D D' u := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hD
  refine ⟨h.1, ?_⟩
  rw [pow_add, ← div_div, div_eq_mul_inv _ (η.T ^ k), ← inv_pow]
  exact h.2.mul (inverse_of_T_is_integral.pow k)

theorem frame_condition_D.add {D : ℕ} {u w : K} (h : η.frame_condition_D D u) (h' : η.frame_condition_D D w) : η.frame_condition_D D (u + w) :=
  ⟨IsIntegral.add h.1 h'.1, by rw [add_div]; exact h.2.add h'.2⟩

theorem frame_condition_D.smul {D : ℕ} {u : K} (h : η.frame_condition_D D u) (c : F) : η.frame_condition_D D (c • u) :=
  ⟨IsIntegral.smul c h.1, by rw [smul_div_assoc]; exact h.2.smul c⟩

theorem frame_condition_D.mul {D D' : ℕ} {u w : K} (h : η.frame_condition_D D u) (h' : η.frame_condition_D D' w) :
    η.frame_condition_D (D + D') (u * w) :=
  ⟨IsIntegral.mul h.1 h'.1, by rw [pow_add, mul_div_mul_comm]; exact h.2.mul h'.2⟩

theorem frame_condition_D.pow {D : ℕ} {u : K} (h : η.frame_condition_D D u) (j : ℕ) : η.frame_condition_D (j * D) (u ^ j) :=
  ⟨IsIntegral.pow h.1 j, by rw [Nat.mul_comm j D, pow_mul, ← div_pow]; exact h.2.pow j⟩

theorem valuation_finset_sum_Frame {ι : Type*} {D : ℕ} (s : Finset ι) {u : ι → K} (h : ∀ i ∈ s, η.frame_condition_D D (u i)) :
    η.frame_condition_D D (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact base_case_degree_zero_Frame
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem valuation_polynomial_eval {D : ℕ} {Q : F[X]} (hQ : Q.natDegree ≤ D) : η.frame_condition_D D (aeval η.T Q) := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hQ)]
  refine valuation_finset_sum_Frame _ fun i hi => ((base_case_degree_one_T.pow i).mono ?_).smul _
  rw [mul_one]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)

theorem valuation_finset_prod_Frame {ι : Type*} (s : Finset ι) {D : ι → ℕ} {u : ι → K} (h : ∀ i ∈ s, η.frame_condition_D (D i) (u i)) :
    η.frame_condition_D (∑ i ∈ s, D i) (∏ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty]; exact base_case_degree_one_Frame
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem valuation_fintype_prod_pow {ι : Type*} [Fintype ι] {D : ℕ} {u : ι → K} (h : ∀ i, η.frame_condition_D D (u i))
    (γ : ι → ℕ) : η.frame_condition_D ((∑ i, γ i) * D) (∏ i, u i ^ γ i) := by
  rw [Finset.sum_mul]
  exact valuation_finset_prod_Frame Finset.univ fun i _ => (h i).pow (γ i)

theorem valuation_of_monic_poly_root {D : ℕ} {u : K} {P : F[X][Y]} (hP : P.Monic) (hu : aevalAeval η.T u P = 0)
    (hD : ∀ j, (P.coeff j).natDegree ≤ (P.natDegree - j) * D) : η.frame_condition_D D u := by
  refine ⟨membership_iff_monic_bivariate_vanishing.2 ⟨P, hP, hu⟩, ?_⟩
  rw [aeval_aeval_eq_eval_Frame] at hu
  have bounded_integral_power_and_root : ((P.map (aeval η.T).toRingHom).scaleRoots (η.T⁻¹ ^ D)).eval₂ (RingHom.id K)
      (η.T⁻¹ ^ D * u) = 0 :=
    scaleRoots_eval₂_eq_zero (RingHom.id K) (by rw [eval₂_map, RingHom.id_comp]; exact hu)
  rw [div_eq_inv_mul, ← inv_pow]
  refine isIntegral_of_eval_eq_zero ((monic_scaleRoots_iff _).2 (hP.map _)) (fun i => ?_) bounded_integral_power_and_root
  rw [coeff_scaleRoots, hP.natDegree_map, coeff_map, ← pow_mul, inv_pow, ← div_eq_mul_inv,
    Nat.mul_comm D]
  exact (valuation_polynomial_eval (hD i)).2

theorem valuation_bivariate_eval {D : ℕ} {y : K} (hy : η.frame_condition_D 1 y) {A : F[X][Y]}
    (hA : ∀ i j, (A.coeff j).coeff i ≠ 0 → i + j ≤ D) : η.frame_condition_D D (aevalAeval η.T y A) := by
  rw [aeval_aeval_eq_eval_Frame, eval₂_eq_sum_range]
  refine valuation_finset_sum_Frame _ fun j _ => ?_
  by_cases hj : j ≤ D
  · have hd : (A.coeff j).natDegree ≤ D - j := natDegree_le_iff_coeff_eq_zero.2 fun i hi => by
      by_contra h0
      have := hA i j h0
      omega
    exact ((valuation_polynomial_eval hd).mul (hy.pow j)).mono (by omega)
  · have h0 : A.coeff j = 0 := Polynomial.ext fun i => by
      rw [coeff_zero]
      by_contra h0
      have := hA i j h0
      omega
    rw [h0, map_zero, zero_mul]
    exact base_case_degree_zero_Frame

theorem valuation_span_triv {ι : Type*} {D k : ℕ} {b : ι → K} (h : ∀ i, η.frame_condition_D D (η.triv k (b i))) {s : K}
    (hs : s ∈ Submodule.span F (Set.range b)) : η.frame_condition_D D (η.triv k s) := by
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact h i
  | zero => rw [map_zero]; exact base_case_degree_zero_Frame
  | add x y _ _ hx hy => rw [map_add]; exact hx.add hy
  | smul a x _ hx => rw [map_smul]; exact hx.smul a

end Frame

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
