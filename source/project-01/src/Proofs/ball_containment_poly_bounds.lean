module
public import Proofs.adjoin_zeta_independence
public import Proofs.fast_growing_iterate_bounds
public import Proofs.poly_coefficient_norms

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.bounded_integral_presentation.prime_ideal_localization
open MvPolynomial bounded_height_framework_2.V.primcodable_structure

namespace ball_containment_algebraic_dependence

section Bounds
variable {σ : Type}

theorem monotone_in_degree_ball_containment_algebraic_dependence {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : bounded_height_number_field_conditions g P) : bounded_height_number_field_conditions g' P :=
  (bounded_poly_closure_properties_holds σ σ g g' P P).1 h hP

theorem constant_integer {g : ℕ} {m : ℤ} (hm : m.natAbs ≤ 2 ^ g) : bounded_height_number_field_conditions g (C m : MvPolynomial σ ℤ) :=
  (bounded_poly_closure_properties_holds σ σ g g 0 0).2.2.2.1 m hm

theorem power_constant {N e b : ℕ} (h : N ^ e ≤ b) : bounded_height_number_field_conditions b (C ((N : ℤ) ^ e) : MvPolynomial σ ℤ) := by
  refine constant_integer ?_
  rw [Int.natAbs_pow, Int.natAbs_natCast]
  exact h.trans (Nat.lt_two_pow_self).le

theorem one_has_property (g : ℕ) : bounded_height_number_field_conditions g (1 : MvPolynomial σ ℤ) := by
  have h := constant_integer (σ := σ) (g := g) (m := 1) (by simpa using Nat.one_le_two_pow)
  rwa [C_1] at h

theorem coeff_bound_zero_coefficient_bound_shift (g : ℕ) : bounded_height_number_field_conditions g (0 : MvPolynomial σ ℤ) := (bounded_poly_closure_properties_holds σ σ g g 0 0).2.1

theorem degree_neg_height_degree_bounds_2 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_conditions g P) : bounded_height_number_field_conditions g (-P) :=
  (bounded_poly_closure_properties_holds σ σ g g P P).2.2.2.2.1 hP

theorem coeff_bound_mul_coefficient_bound_shift {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : bounded_height_number_field_conditions g P) (hQ : bounded_height_number_field_conditions g' Q) :
    bounded_height_number_field_conditions (g + g') (P * Q) :=
  (bounded_poly_closure_properties_holds σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem pow_ball_containment_algebraic_dependence {g : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_conditions g P) (k : ℕ) : bounded_height_number_field_conditions (k * g) (P ^ k) :=
  (bounded_poly_closure_properties_holds σ σ g g P P).2.2.2.2.2.2.2.1 hP k

end Bounds

theorem height_monotone_height_bounds_and_integral_closure {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, monotone_in_degree_ball_containment_algebraic_dependence h hb, he⟩

theorem approximation_monotone_in_degree_structured {E : alg_indep_data_algebraic_independence_bounding} {ι : Type} [Fintype ι] {w : ι → E.K} {g g' : ℕ} (h : g ≤ g') (hw : E.smooth_nonvanishing_theta_structure g w) :
    E.smooth_nonvanishing_theta_structure g' w :=
  ⟨hw.1.trans h, hw.2.1.trans h, fun l => height_monotone_height_bounds_and_integral_closure h (hw.2.2 l)⟩

theorem degree_bound_aeval_2 {G : ℕ → ℕ} (hS : approximation_condition_weighted_triple_approximation G) (E : alg_indep_data_algebraic_independence_bounding) {ι : Type} (w : ι → E.K) {g' : ℕ}
    (hw : ∀ l, bounded_dependence_with_constant g' E.y (w l)) {q : MvPolynomial ι ℤ} (hq : bounded_height_number_field_conditions g' q) :
    bounded_dependence_with_constant (G g') E.y (aeval w q) :=
  (hS.1.2.1 E g' ι).1 w _ hw ⟨q, 1, hq, one_has_property g', by simp, by simp⟩

theorem aeval_aeval_base_commute {K ι σ : Type} [CommRing K] (w : ι → K) (base : σ → MvPolynomial ι ℤ)
    (Q : MvPolynomial σ ℤ) : aeval w (aeval base Q) = aeval (fun j => aeval w (base j)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P j hP => simp only [map_mul, hP, aeval_X]

theorem eval2_aeval_composition_ball_containment_algebraic_dependence {K ι σ : Type} [CommRing K] (w : ι → K) (base : σ → MvPolynomial ι ℤ)
    (x : MvPolynomial ι ℤ) (q : Polynomial (MvPolynomial σ ℤ)) :
    aeval w (q.eval₂ (aeval base).toRingHom x) =
      q.eval₂ (aeval fun j => aeval w (base j)).toRingHom (aeval w x) := by
  rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow]
  congr 1
  exact aeval_aeval_base_commute w base _

theorem aeval_int_polynomial_in_ring {K ι : Type} [Field K] [CharZero K] (c : ι → K) (Q : MvPolynomial ι ℤ) :
    aeval c Q ∈ adjoin_range_bounded_integral_presentation c := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, algebraMap_int_eq, eq_intCast]
    exact intCast_mem _ a
  | add P Q hP hQ => rw [map_add]; exact add_mem hP hQ
  | mul_X P j hP => rw [map_mul, aeval_X]; exact mul_mem hP (Algebra.subset_adjoin ⟨j, rfl⟩)

section scaled_metric_space
variable {σ : Type}

def char_poly_from_coefficients (D N : ℕ) (A : Fin D → MvPolynomial σ ℤ) : Polynomial (MvPolynomial σ ℤ) :=
  Polynomial.X ^ D - ∑ i : Fin D, Polynomial.C (C ((N : ℤ) ^ (D - 1 - (i : ℕ))) * A i) * Polynomial.X ^ (i : ℕ)

theorem char_poly_monic_degree (D N : ℕ) (A : Fin D → MvPolynomial σ ℤ) :
    (char_poly_from_coefficients D N A).Monic ∧ (char_poly_from_coefficients D N A).natDegree = D := by
  have hlt : (∑ i : Fin D, Polynomial.C (C ((N : ℤ) ^ (D - 1 - (i : ℕ))) * A i) *
      Polynomial.X ^ (i : ℕ)).degree < (Polynomial.X ^ D : Polynomial (MvPolynomial σ ℤ)).degree := by
    rw [Polynomial.degree_X_pow]
    exact Polynomial.degree_sum_fin_lt _
  refine ⟨(Polynomial.monic_X_pow D).sub_of_left hlt, ?_⟩
  apply Polynomial.natDegree_eq_of_degree_eq_some
  rw [char_poly_from_coefficients, Polynomial.degree_sub_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]

theorem char_poly_coeff_divisibility {D N b : ℕ} {A : Fin D → MvPolynomial σ ℤ}
    (hA : ∀ i : Fin D, bounded_height_number_field_conditions b (C ((N : ℤ) ^ (D - 1 - (i : ℕ))) * A i)) (k : ℕ) :
    bounded_height_number_field_conditions b ((char_poly_from_coefficients D N A).coeff k) := by
  rw [char_poly_from_coefficients, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k < D
  · rw [Finset.sum_eq_single ⟨k, hk⟩ (fun j _ hj => by simp only [ite_eq_right_iff]; intro h; exact absurd (Fin.ext h.symm) hj)
      (by simp)]
    have h_degree_eq_4 : k ≠ D := by omega
    simp only [h_degree_eq_4, ↓reduceIte, zero_sub]
    exact degree_neg_height_degree_bounds_2 (hA ⟨k, hk⟩)
  · rw [Finset.sum_eq_zero (fun j _ => by simp only [ite_eq_right_iff]; intro h; omega), sub_zero]
    split_ifs
    · exact one_has_property b
    · exact coeff_bound_zero_coefficient_bound_shift b

theorem char_poly_root_condition {K : Type} [CommRing K] (φ : MvPolynomial σ ℤ →+* K) {D N : ℕ} {A : Fin D → MvPolynomial σ ℤ}
    {a : Fin D → K} (hA : ∀ i, (N : K) * a i = φ (A i)) {p : K} (hp : p ^ D = ∑ i : Fin D, a i * p ^ (i : ℕ)) :
    (char_poly_from_coefficients D N A).eval₂ φ ((N : K) * p) = 0 := by
  have hC : ∀ e : ℕ, φ (C ((N : ℤ) ^ e)) = (N : K) ^ e := by
    intro e
    rw [map_pow C, map_pow φ, map_natCast C, map_natCast φ]
  have log_height_bound_2 : ∀ i : Fin D, φ (C ((N : ℤ) ^ (D - 1 - (i : ℕ))) * A i) * ((N : K) * p) ^ (i : ℕ) =
      (N : K) ^ D * (a i * p ^ (i : ℕ)) := by
    intro i
    rw [map_mul, hC, ← hA, mul_pow]
    have hD : (N : K) ^ D = (N : K) ^ (D - 1 - (i : ℕ)) * (N : K) * (N : K) ^ (i : ℕ) := by
      rw [← pow_succ, ← pow_add]
      congr 1
      omega
    rw [hD]
    ring
  rw [char_poly_from_coefficients, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum]
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
  rw [Finset.sum_congr rfl fun i _ => log_height_bound_2 i, ← Finset.mul_sum, ← hp, mul_pow, sub_self]

def scaled_polynomial_transform_ball_containment_algebraic_dependence (e N : ℕ) (q : Polynomial (MvPolynomial σ ℤ)) : Polynomial (MvPolynomial σ ℤ) :=
  ∑ i ∈ Finset.range (e + 1), Polynomial.C (C ((N : ℤ) ^ (e - i)) * q.coeff i) * Polynomial.X ^ i

theorem scaled_polynomial_eval_identity {K : Type} [CommRing K] (φ : MvPolynomial σ ℤ →+* K) {e : ℕ} (N : ℕ)
    {q : Polynomial (MvPolynomial σ ℤ)} (hq : q.natDegree ≤ e) (x : K) :
    (scaled_polynomial_transform_ball_containment_algebraic_dependence e N q).eval₂ φ ((N : K) * x) = (N : K) ^ e * q.eval₂ φ x := by
  rw [scaled_polynomial_transform_ball_containment_algebraic_dependence, Polynomial.eval₂_finsetSum, Polynomial.eval₂_eq_sum_range' φ (Nat.lt_succ_of_le hq),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ e := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, map_mul, map_pow C, map_pow φ,
    map_natCast C, map_natCast φ, mul_pow]
  have he : (N : K) ^ e = (N : K) ^ (e - i) * (N : K) ^ i := by
    rw [← pow_add]
    congr 1
    omega
  rw [he]
  ring

end scaled_metric_space
end ball_containment_algebraic_dependence

open ball_containment_algebraic_dependence in
theorem main_approximation_existence_prime_ideal_localization (G : ℕ → ℕ) (hG : good_basis_data G) (hS : approximation_condition_weighted_triple_approximation G) (hM : full_equivalence_data G) (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) (ι : Type)
    [Fintype ι] (w : ι → E.K) (u : MvPolynomial ι ℤ) (hw : E.smooth_nonvanishing_theta_structure g w) (hu : bounded_height_number_field_conditions g u)
    (hζ : IsAlgebraic ℚ (aeval w u)) (M : cone_data_transcendence_cone_existence (G g) w) :
    ∃ (N : ℕ) (W : Polynomial (MvPolynomial (Option (Fin M.dim)) ℤ)) (den : MvPolynomial (Fin M.dim) ℤ)
      (num : ι → Polynomial (MvPolynomial (Fin M.dim) ℤ)),
      0 < N ∧ N ≤ G^[40] g ∧ bounded_univariate_poly_of_mv (G^[40] g) W ∧ bounded_height_number_field_conditions (G^[40] g) den ∧ den ≠ 0 ∧
      minimal_polynomial_condition_prime_ideal_localization (aeval w u) (fun j => aeval w (M.base j)) ((N : E.K) * aeval w M.prim) W ∧
      ∀ l, aeval (fun j => aeval w (M.base j)) den * w l =
        (num l).eval₂ (aeval fun j => aeval w (M.base j)).toRingHom ((N : E.K) * aeval w M.prim) := by
  classical
  obtain ⟨hτ, -, hwl⟩ := hw
  obtain ⟨hdim, -, hbase, hprim, hnum, exists_orthogonal_nilpotent_element, hden⟩ := M.size
  have hg1 : g ≤ G g := (hG.B_lt_C g).le
  have hw1 : ∀ l, bounded_dependence_with_constant (G g) E.y (w l) := fun l => height_monotone_height_bounds_and_integral_closure hg1 (hwl l)
  set t : Fin M.dim → E.K := fun j => aeval w (M.base j) with ht
  set p : E.K := aeval w M.prim with hp
  set ζ : E.K := aeval w u with h_zeta_def
  have hqp : M.minimal.eval₂ (aeval t).toRingHom p = 0 := by
    have h := (M.poly_height_bound M.minimal).2 dvd_rfl
    rw [RingHom.mem_ker, eval2_aeval_composition_ball_containment_algebraic_dependence] at h
    exact h
  obtain ⟨D, β, hD0, h_obtain_mid, hβ, h_sa_bound, hind⟩ := algebraic_dependence_minimal_polynomial_bound hζ M.indep M.minimal M.minimal_monic hqp
  have h_remaining_18 : D ≤ G g := h_obtain_mid.trans exists_orthogonal_nilpotent_element.1
  have hβ' : ∀ i, β i ∈ gen (fun o : Option (Fin M.dim) => o.elim ζ t) :=
    fun i => IntermediateField.algebra_adjoin_le_adjoin ℚ _ (hβ i)
  have norm_inv_two_complex_le_one : ∀ o : Option (Fin M.dim), bounded_dependence_with_constant (G^[2] g) E.y (o.elim ζ t) := by
    intro o
    cases o with
    | none => exact degree_bound_aeval_2 hS E w hw1 (monotone_in_degree_ball_containment_algebraic_dependence hg1 hu)
    | some j => exact degree_bound_aeval_2 hS E w hw1 (hbase j)
  have house_pow_le_pow_house : ∀ i ≤ D, bounded_dependence_with_constant (G^[3] g) E.y (p ^ i) := by
    intro i hi
    have hb : bounded_height_number_field_conditions (G^[2] g) (M.prim ^ i) :=
      monotone_in_degree_ball_containment_algebraic_dependence (hG.valuation_mul_mono (i := 1) (hi.trans h_remaining_18) le_rfl) (pow_ball_containment_algebraic_dependence hprim i)
    have h := degree_bound_aeval_2 hS E w (fun l => height_monotone_height_bounds_and_integral_closure (hG.iterate_G_ge_b 2 g) (hwl l)) hb
    rw [map_pow] at h
    exact h
  have hcF : E.smooth_nonvanishing_theta_structure (G^[3] g) (fun o : Option (Fin M.dim) => o.elim ζ t) := by
    refine ⟨hτ.trans (hG.iterate_G_ge_b 3 g), ?_, fun o => height_monotone_height_bounds_and_integral_closure (hG.lift_iterate_monotone (by norm_num) le_rfl) (norm_inv_two_complex_le_one o)⟩
    rw [Fintype.card_option, Fintype.card_fin]
    exact (Nat.succ_le_of_lt (lt_of_le_of_lt hdim (hG.B_lt_C (G g)))).trans (hG.lift_iterate_monotone (i := 2) (by norm_num) le_rfl)
  have h_factorization_3 : E.smooth_nonvanishing_theta_structure (G^[3] g) (fun i : Fin D => p ^ (i : ℕ)) :=
    ⟨hτ.trans (hG.iterate_G_ge_b 3 g), by rw [Fintype.card_fin]; exact h_remaining_18.trans (hG.lift_iterate_monotone (i := 1) (by norm_num) le_rfl),
      fun i => house_pow_le_pow_house i i.2.le⟩
  have h_deformation : p ^ D ∈ Submodule.span (gen fun o : Option (Fin M.dim) => o.elim ζ t)
      (Set.range fun i : Fin D => p ^ (i : ℕ)) := by
    have h : p ^ D = ∑ i : Fin D, (⟨-β i, neg_mem (hβ' i)⟩ : gen fun o : Option (Fin M.dim) => o.elim ζ t) •
        p ^ (i : ℕ) := by
      rw [eq_neg_of_add_eq_zero_left h_sa_bound, Finset.sum_range (fun i => β i * p ^ i), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      change -(β i * p ^ (i : ℕ)) = (-β i) * p ^ (i : ℕ)
      ring
    rw [h]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨a, ha, hpa⟩ := hS.1.2.2.2.2.2.1 E (G^[3] g) (Option (Fin M.dim)) (Fin D)
    (fun o : Option (Fin M.dim) => o.elim ζ t) (fun i : Fin D => p ^ (i : ℕ)) (p ^ D) hcF h_factorization_3 (house_pow_le_pow_house D le_rfl) h_deformation
  have h_add_pow_bound : ∀ j : Fin D, a j = -β j := by
    have h0 := hind (fun i => if h : i < D then a ⟨i, h⟩ + β i else 0)
      (fun i hi => by simp only [hi, ↓reduceDIte]; exact add_mem (ha _).1 (hβ' i)) (by
        rw [Finset.sum_range (fun i => (if h : i < D then a ⟨i, h⟩ + β i else 0) * p ^ i)]
        simp only [Fin.is_lt, ↓reduceDIte, Fin.eta, add_mul, Finset.sum_add_distrib]
        rw [← hpa, ← Finset.sum_range (fun i => β i * p ^ i)]
        exact h_sa_bound)
    intro j
    have h := h0 j j.2
    simp only [Fin.is_lt, ↓reduceDIte, Fin.eta] at h
    exact eq_neg_of_add_eq_zero_left h
  have h1 : bounded_dependence_with_constant (G^[2] g) E.y (1 : E.K) := by
    have h := degree_bound_aeval_2 hS E w hw1 (one_has_property (G g))
    rw [map_one] at h
    exact h
  have h0 : bounded_dependence_with_constant (G^[2] g) E.y (0 : E.K) := by
    have h := degree_bound_aeval_2 hS E w hw1 (coeff_bound_zero_coefficient_bound_shift (G g))
    rw [map_zero] at h
    exact h
  have h_sq_le_pow4 : G^[2] g ≤ G^[4] g := hG.lift_iterate_monotone (by norm_num) le_rfl
  have h_proximity_bound : D ≤ G^[4] g := h_remaining_18.trans (hG.lift_iterate_monotone (i := 1) (by norm_num) le_rfl)
  have h_boolean_weight : E.smooth_nonvanishing_theta_structure (G^[4] g) (fun case_bound : Fin D × Fin D => if case_bound.1 = case_bound.2 then (1 : E.K) else 0) := by
    refine ⟨hτ.trans (hG.iterate_G_ge_b 4 g), ?_, fun case_bound => ?_⟩
    · rw [Fintype.card_prod, Fintype.card_fin]
      exact (hG.valuation_mul_mono (i := 1) h_remaining_18 h_remaining_18).trans h_sq_le_pow4
    · show bounded_dependence_with_constant (G^[4] g) E.y (if case_bound.1 = case_bound.2 then (1 : E.K) else 0)
      split_ifs
      · exact height_monotone_height_bounds_and_integral_closure h_sq_le_pow4 h1
      · exact height_monotone_height_bounds_and_integral_closure h_sq_le_pow4 h0
  have haF : E.smooth_nonvanishing_theta_structure (G^[4] g) a :=
    ⟨hτ.trans (hG.iterate_G_ge_b 4 g), by rw [Fintype.card_fin]; exact h_proximity_bound, fun j => (ha j).2⟩
  obtain ⟨N, A, valuation_bound_submodule, h_factorial_bound, prod_in_weight_submodule, h_norm_convergence⟩ := hM E (G^[4] g) (Option (Fin M.dim)) (Fin D) (Fin D)
    (fun o : Option (Fin M.dim) => o.elim ζ t) (fun case_bound : Fin D × Fin D => if case_bound.1 = case_bound.2 then (1 : E.K) else 0) a
    (approximation_monotone_in_degree_structured (hG.lift_iterate_monotone (by norm_num) le_rfl) hcF) h_boolean_weight haF (by rw [Fintype.card_fin]; exact h_proximity_bound)
    ⟨fun j => ⟨-β j, neg_mem (hβ j)⟩, fun s => by simp [h_add_pow_bound s]⟩
  have hA' : ∀ s, (N : E.K) * a s = (aeval fun o : Option (Fin M.dim) => o.elim ζ t).toRingHom (A s) := by
    intro s
    rw [h_norm_convergence s]
    simp
  have prime_ideal_div_tools : N ≤ G^[5] g := h_factorial_bound
  have h_exp_bound_11 : ∀ e ≤ G^[5] g, N ^ e ≤ G^[6] g := fun e he => hG.two_pow_q_le_C prime_ideal_div_tools he
  have symmetric_von_mangoldt : D ≤ G^[5] g := h_remaining_18.trans (hG.lift_iterate_monotone (i := 1) (by norm_num) le_rfl)
  have implication_chain_23 : G g ≤ G^[5] g := hG.lift_iterate_monotone (i := 1) (by norm_num) le_rfl
  have h_iterate_growth : ∀ x y, x ≤ G^[6] g → y ≤ G^[6] g → x + y ≤ G^[40] g :=
    fun x y hx hy => hG.up (hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings hx hy) (by norm_num)
  obtain ⟨h_int_structure, zero_le_w_mul_d⟩ := char_poly_monic_degree D N A
  refine ⟨N, char_poly_from_coefficients D N A, C ((N : ℤ) ^ G g) * M.den, fun l => scaled_polynomial_transform_ball_containment_algebraic_dependence (G g) N (M.num l), valuation_bound_submodule,
    hG.up prime_ideal_div_tools (by norm_num), ⟨?_, fun k => ?_⟩, ?_, ?_, ⟨h_int_structure, by rw [zero_le_w_mul_d]; exact hD0, ?_, ?_⟩, fun l => ?_⟩
  · rw [zero_le_w_mul_d]
    exact h_remaining_18.trans (hG.lift_iterate_monotone (i := 1) (by norm_num) le_rfl)
  · refine char_poly_coeff_divisibility (fun i => ?_) k
    refine monotone_in_degree_ball_containment_algebraic_dependence (h_iterate_growth _ _ le_rfl le_rfl) (coeff_bound_mul_coefficient_bound_shift (power_constant ?_) (monotone_in_degree_ball_containment_algebraic_dependence ?_ (prod_in_weight_submodule i)))
    · exact (Nat.pow_le_pow_right valuation_bound_submodule (by omega)).trans (h_exp_bound_11 D symmetric_von_mangoldt)
    · exact hG.lift_iterate_monotone (i := 5) (by norm_num) le_rfl
  · refine monotone_in_degree_ball_containment_algebraic_dependence (h_iterate_growth _ _ le_rfl le_rfl) (coeff_bound_mul_coefficient_bound_shift (power_constant (h_exp_bound_11 _ implication_chain_23)) (monotone_in_degree_ball_containment_algebraic_dependence ?_ hden))
    exact hG.lift_iterate_monotone (i := 1) (by norm_num) le_rfl
  · refine mul_ne_zero ?_ M.den_ne_zero
    rw [Ne, C_eq_zero]
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 valuation_bound_submodule.ne')
  · exact char_poly_root_condition _ hA' hpa
  · intro R hR r_expression k _ ω hω
    rw [zero_le_w_mul_d] at hR
    have h_deg : ∀ i < D, aeval (fun o : Option (Fin M.dim) => o.elim ζ t) (R.coeff i) = 0 := by
      have h := hind (fun i => aeval (fun o : Option (Fin M.dim) => o.elim ζ t) (R.coeff i) * (N : E.K) ^ i)
        (fun i _ => mul_mem (IntermediateField.algebra_adjoin_le_adjoin ℚ _ (aeval_int_polynomial_in_ring _ _))
          (pow_mem (natCast_mem _ N) i)) (by
          have hR' := r_expression
          unfold ring_hom_from_pq at hR'
          rw [Polynomial.eval₂_eq_sum_range' _ hR] at hR'
          rw [← hR']
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_pow]
          simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
          ring)
      intro i hi
      exact (mul_eq_zero.1 (h i hi)).resolve_right (pow_ne_zero _ (Nat.cast_ne_zero.2 valuation_bound_submodule.ne'))
    refine Polynomial.ext fun i => ?_
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    by_cases hi : i < D
    · exact spec_vanishes_on_algebraic_relation hζ M.indep (h_deg i hi) k ω hω
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
  · have hdl := M.den_mul l
    rw [RingHom.mem_ker, map_sub, map_mul, aeval_aeval_base_commute, aeval_X, eval2_aeval_composition_ball_containment_algebraic_dependence, sub_eq_zero] at hdl
    rw [scaled_polynomial_eval_identity _ N (hnum l).2.1 p, ← hdl, map_mul, aeval_C]
    simp only [algebraMap_int_eq, eq_intCast, Int.cast_pow, Int.cast_natCast]
    ring

end bounded_height_framework_2.bounded_integral_presentation.prime_ideal_localization
