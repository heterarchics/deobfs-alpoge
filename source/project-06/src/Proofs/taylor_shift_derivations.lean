import Proofs.number_field_height_descent_2
import Proofs.polynomial_shift_invariance

noncomputable section
namespace bounded_height_framework.irreducibility_height_bounds.number_field_height_descent.auxiliary_polynomial_system_height_bound_transcendence
open Polynomial NumberField bounded_height_framework.irreducibility_height_bounds.auxiliary_polynomial_system_height_bound_transcendence

section Quotient
variable {R : Type} [CommRing R]

def adjoin_root_taylor_equiv (G : R[X]) (u : R) : AdjoinRoot (taylor u G) ≃ₐ[R] AdjoinRoot G :=
  Ideal.quotientEquivAlg (Ideal.span {taylor u G}) (Ideal.span {G}) (taylorEquiv u).symm (by
    rw [Ideal.map_span, Set.image_singleton]
    congr 2
    exact ((taylorEquiv u).symm_apply_apply G).symm)

theorem norm_taylor_invariant (G H : R[X]) (u : R) :
    Algebra.norm R (AdjoinRoot.mk (taylor u G) (taylor u H)) = Algebra.norm R (AdjoinRoot.mk G H) := by
  rw [← Algebra.norm_eq_of_algEquiv (adjoin_root_taylor_equiv G u) (AdjoinRoot.mk (taylor u G) (taylor u H))]
  congr 1
  exact congrArg (Ideal.Quotient.mk (Ideal.span {G})) ((taylorEquiv u).symm_apply_apply H)

theorem irreducible_taylor_shift [IsDomain R] {G : R[X]} (hG : Irreducible G) (u : R) : Irreducible (taylor u G) :=
  (MulEquiv.irreducible_iff (f := (taylorEquiv u).toRingEquiv.toMulEquiv)).2 hG

end Quotient

section valuation_pullback_relations
variable {K : Type} [Field K]

theorem derivative_levniz_rule_root_height_bounds_3 (u v : K[X][X]) : D.coeff_derivative_sum (u * v) = D.coeff_derivative_sum u * v + u * D.coeff_derivative_sum v :=
  Polynomial.ext fun n => by
    simp only [coeff_add, D.derivative_coeff_root_height_bounds_3_4, coeff_mul, derivative_sum, derivative_mul, Finset.sum_add_distrib]

theorem derivation_X_zero : D.coeff_derivative_sum (X : K[X][X]) = 0 := by
  have h := D.derivative_mul_X_root_height_bounds_3 (1 : K[X][X])
  rwa [one_mul, ← C_1, D.derivative_of_constant_root_height_bounds_3, derivative_one, C_0, zero_mul] at h

theorem derivation_taylor_formula (u : K[X]) (G : K[X][X]) :
    D.coeff_derivative_sum (taylor u G) = taylor u (D.coeff_derivative_sum G) + C (derivative u) * taylor u (derivative G) := by
  have hY : D.coeff_derivative_sum (X + C u : K[X][X]) = C (derivative u) := by rw [D.derivative_additive_root_height_bounds_3_4, derivation_X_zero, D.derivative_of_constant_root_height_bounds_3, zero_add]
  refine Polynomial.induction_on G (fun b => ?_) (fun p q hp hq => ?_) (fun n b h => ?_)
  · rw [taylor_C, D.derivative_of_constant_root_height_bounds_3, taylor_C, derivative_C, map_zero, mul_zero, add_zero]
  · rw [map_add, D.derivative_additive_root_height_bounds_3_4, hp, hq, D.derivative_additive_root_height_bounds_3_4, map_add, derivative_add, map_add]
    ring
  · have e : C b * X ^ (n + 1) = C b * X ^ n * X := by ring
    have hd : derivative (C b * X ^ n * X) = derivative (C b * X ^ n) * X + C b * X ^ n := by
      rw [derivative_mul, derivative_X, mul_one]
    rw [e, taylor_mul, taylor_X, derivative_levniz_rule_root_height_bounds_3, h, hY, D.derivative_mul_X_root_height_bounds_3, hd]
    simp only [map_add, taylor_mul, taylor_X]
    ring

theorem derivative_taylor_shift {R : Type} [CommRing R] (u : R) (G : R[X]) :
    derivative (taylor u G) = taylor u (derivative G) := by
  rw [taylor_apply, taylor_apply, derivative_comp, derivative_add, derivative_X, derivative_C, add_zero, one_mul]

def shear_map (l : K) (G : K[X][X]) : K[X][X] := taylor (-(C l * X)) G

theorem shear_multiplicative (l : K) (G H : K[X][X]) : shear_map l (G * H) = shear_map l G * shear_map l H := taylor_mul _ _ _

theorem eval_maps_constant (l : K) (p : K[X]) : shear_map l (C p) = C p := taylor_C _ _

theorem derivation_taylor_linear_substitution (l : K) (G : K[X][X]) :
    D.coeff_derivative_sum (shear_map l G) = shear_map l (D.coeff_derivative_sum G) - C (C l) * shear_map l (derivative G) := by
  rw [shear_map, derivation_taylor_formula, derivative_neg, derivative_C_mul_X, map_neg, neg_mul, ← sub_eq_add_neg]
  rfl

theorem derivative_taylor_linear_substitution (l : K) (G : K[X][X]) : derivative (shear_map l G) = shear_map l (derivative G) :=
  derivative_taylor_shift _ _

theorem resultant_taylor_linear_substitution_invariant (l : K) (G H : K[X][X]) : poly_resultant (shear_map l G) (shear_map l H) = poly_resultant G H :=
  norm_taylor_invariant G H _

theorem shift_coeff_natDegree_bound {a N : ℕ} (ha : 1 ≤ a) {G : K[X][X]} (hS : weighted_shape_condition a N G) (l : K) (i : ℕ) :
    ((shear_map l G).coeff i).natDegree ≤ a * (N - i) := by
  have hlt : (hasseDeriv i G).natDegree < N + 1 :=
    Nat.lt_succ_of_le ((natDegree_hasseDeriv_le G i).trans ((Nat.sub_le _ _).trans hS.deg.le))
  have hu : (-(C l * X) : K[X]).natDegree ≤ 1 := by
    rw [natDegree_neg]
    exact (natDegree_C_mul_le _ _).trans natDegree_X_le
  rw [shear_map, taylor_coeff, eval_eq_sum_range' hlt]
  refine natDegree_sum_le_of_forall_le _ _ fun m _ => ?_
  rw [hasseDeriv_coeff]
  by_cases hm : m + i ≤ N
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm
    have h1 : ((((m + i).choose i : ℕ) : K[X]) * G.coeff (m + i)).natDegree ≤ a * (N - (m + i)) := by
      refine natDegree_mul_le.trans ?_
      rw [natDegree_natCast, zero_add]
      exact hS.wt _
    have h2 := natDegree_pow_le_of_le m hu
    refine natDegree_mul_le.trans ((add_le_add h1 h2).trans ?_)
    have e1 : N - (m + i) = k := by omega
    have e2 : N - i = m + k := by omega
    rw [e1, e2]
    nlinarith
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hS.deg]; omega), mul_zero, zero_mul, natDegree_zero]
    exact Nat.zero_le _

theorem shift_preserves_condition_taylor_shift_invariance {a N : ℕ} (ha : 1 ≤ a) {G : K[X][X]} (hS : weighted_shape_condition a N G) (l : K) : weighted_shape_condition a N (shear_map l G) :=
  ⟨by rw [Monic, shear_map, leadingCoeff_taylor]; exact hS.monic, by rw [shear_map, natDegree_taylor]; exact hS.deg,
    shift_coeff_natDegree_bound ha hS l⟩

theorem shift_preserves_degree_condition {a N l : ℕ} {G : K[X][X]} (hD : atlas_data_structure a N l G) : atlas_data_structure a N 0 (shear_map (l : K) G) := by
  have e1 : poly_resultant (shear_map (l : K) G) (derivative (shear_map (l : K) G)) = poly_resultant G (derivative G) := by
    rw [derivative_taylor_linear_substitution, resultant_taylor_linear_substitution_invariant]
  have e2 : poly_resultant (shear_map (l : K) G) (((0 : ℕ) : K[X][X]) * derivative (shear_map (l : K) G) - D.coeff_derivative_sum (shear_map (l : K) G)) =
      poly_resultant G ((l : K[X][X]) * derivative G - D.coeff_derivative_sum G) := by
    rw [← resultant_taylor_linear_substitution_invariant (l : K) G ((l : K[X][X]) * derivative G - D.coeff_derivative_sum G)]
    congr 1
    have hl : ((l : ℕ) : K[X][X]) = C (C (l : K)) := by simp
    rw [derivation_taylor_linear_substitution, hl]
    simp only [shear_map, map_sub, taylor_mul, taylor_C, Nat.cast_zero, zero_mul]
    ring
  refine ⟨hD.a1, hD.N2, shift_preserves_condition_taylor_shift_invariance hD.a1 hD.shape _, by rw [e1]; exact hD.ne, fun h h1 h2 => ?_⟩
  rw [e1] at h1 ⊢
  rw [e2] at h2
  exact hD.R h h1 h2

theorem shift_preserves_irreducibility {L : Type} [Field L] (ι : K →+* L) {G : K[X][X]}
    (hG : Irreducible (G.map (mapRingHom ι))) (l : K) : Irreducible ((shear_map l G).map (mapRingHom ι)) := by
  rw [shear_map, map_taylor]
  exact irreducible_taylor_shift hG _

theorem eval_eval_commutes_with_map (G : K[X][X]) (q : K[X]) (t : K) :
    (G.eval q).eval t = (G.map (evalRingHom t)).eval (q.eval t) := by
  rw [eval_map]
  change evalRingHom t (eval₂ (RingHom.id _) q G) = _
  rw [hom_eval₂, RingHom.comp_id]
  rfl

theorem shift_eval_substitution (l : K) (G : K[X][X]) (s t : K) : D.eval_polynomial_at_pair (shear_map l G) t (s + l * t) = D.eval_polynomial_at_pair G t s := by
  simp only [D.eval_polynomial_at_pair]
  rw [shear_map, taylor_eval, eval_eval_commutes_with_map, eval_eval_commutes_with_map]
  congr 1
  simp only [eval_add, eval_C, eval_neg, eval_mul, eval_X]
  ring

theorem scaleRoots_preserves_degree_condition {a N : ℕ} {c : K} {G : K[X][X]} (hD : atlas_data_structure a N 0 G) (hc : c ≠ 0) :
    atlas_data_structure a N 0 (G.scaleRoots (C c)) := by
  have h_nat_degree_bound_2 := hD.shape.monic
  have total_coeff_degree := hD.shape.deg
  have hN : 1 ≤ N := by have := hD.N2; omega
  have hk : IsUnit (C c) := Polynomial.isUnit_C.2 (Ne.isUnit hc)
  have e1 : poly_resultant (G.scaleRoots (C c)) (derivative (G.scaleRoots (C c))) =
      Algebra.norm K[X] (AdjoinRoot.of G (C c ^ (N - 1))) * poly_resultant G (derivative G) := by
    show Algebra.norm K[X] _ = _
    rw [norm_scale_roots_comp G _ hk, derivative_scale_roots_composition total_coeff_degree, norm_mul_constant_factorization]
    rfl
  have e2 : poly_resultant (G.scaleRoots (C c)) (((0 : ℕ) : K[X][X]) * derivative (G.scaleRoots (C c)) -
      D.coeff_derivative_sum (G.scaleRoots (C c))) =
      Algebra.norm K[X] (AdjoinRoot.of G (C c ^ N)) * poly_resultant G (((0 : ℕ) : K[X][X]) * derivative G - D.coeff_derivative_sum G) := by
    simp only [Nat.cast_zero, zero_mul, zero_sub]
    show Algebra.norm K[X] _ = _
    rw [norm_scale_roots_comp G _ hk, neg_comp, discriminant_scale_root_comp total_coeff_degree, ← mul_neg, norm_mul_constant_factorization]
    rfl
  have hu1 := norm_of_root_is_unit G (hk.pow (N - 1))
  have hu2 := norm_of_root_is_unit G (hk.pow N)
  have unit_mul_nat_degree : ∀ {v : K[X]} (x : K[X]), IsUnit v → (v * x).natDegree = x.natDegree := fun x boolean_component_weight => by
    obtain ⟨e, he, rfl⟩ := Polynomial.isUnit_iff.1 boolean_component_weight
    exact natDegree_C_mul he.ne_zero
  refine ⟨hD.a1, hD.N2, ⟨(monic_scaleRoots_iff _).2 h_nat_degree_bound_2, by rw [natDegree_scaleRoots, total_coeff_degree], fun i => ?_⟩,
    ?_, fun h h1 h2 => ?_⟩
  · rw [coeff_scaleRoots, ← C_pow]
    exact (natDegree_mul_C_le _ _).trans (hD.shape.wt i)
  · rw [e1]
    exact mul_ne_zero hu1.ne_zero hD.ne
  · rw [e1] at h1 ⊢
    rw [e2] at h2
    rw [unit_mul_nat_degree _ hu1]
    exact hD.R h (hu1.dvd_mul_left.1 h1) (hu2.dvd_mul_left.1 h2)

end valuation_pullback_relations

section approximation_condition_weighted_triple_approximation
variable {F : Type} [Field F] [NumberField F]

theorem shift_coeff_ring_membership_and_house_bound (S : Subring F) {G : F[X][X]} {N l : ℕ} (hG : G.natDegree ≤ N) {B : ℝ} (hB0 : 0 ≤ B)
    (hS : ∀ i k, (G.coeff i).coeff k ∈ S) (hB : ∀ i k, house ((G.coeff i).coeff k) ≤ B) (i k : ℕ) :
    ((shear_map (l : F) G).coeff i).coeff k ∈ S ∧
      house (((shear_map (l : F) G).coeff i).coeff k) ≤ (N + 1) * ((2 * (l + 1)) ^ N * B) := by
  have hlt : (hasseDeriv i G).natDegree < N + 1 :=
    Nat.lt_succ_of_le ((natDegree_hasseDeriv_le G i).trans ((Nat.sub_le _ _).trans hG))
  have log_height_bound_2 : ∀ m, ((hasseDeriv i G).coeff m * (-(C (l : F) * X)) ^ m).coeff k =
      (((m + i).choose i : ℕ) : F) * (-(l : F)) ^ m * (if m ≤ k then (G.coeff (m + i)).coeff (k - m) else 0) := by
    intro m
    have hc : ((((m + i).choose i : ℕ)) : F[X]) = C ((((m + i).choose i : ℕ)) : F) := (map_natCast C _).symm
    have e : (hasseDeriv i G).coeff m * (-(C (l : F) * X)) ^ m =
        C ((((m + i).choose i : ℕ) : F) * (-(l : F)) ^ m) * (G.coeff (m + i) * X ^ m) := by
      rw [hasseDeriv_coeff, hc, C_mul, C_pow, C_neg]
      ring
    rw [e, coeff_C_mul, coeff_mul_X_pow']
  have hsum : ((shear_map (l : F) G).coeff i).coeff k = ∑ m ∈ Finset.range (N + 1),
      (((m + i).choose i : ℕ) : F) * (-(l : F)) ^ m * (if m ≤ k then (G.coeff (m + i)).coeff (k - m) else 0) := by
    rw [shear_map, taylor_coeff, eval_eq_sum_range' hlt, finsetSum_coeff]
    exact Finset.sum_congr rfl fun m _ => log_height_bound_2 m
  have hl : house (-(l : F)) = l := by
    rw [show -(l : F) = ((-(l : ℤ) : ℤ) : F) by push_cast; ring, house_intCast]
    simp
  have h0 : house (0 : F) = 0 := by simpa using house_intCast (K := F) 0
  have l_eq_x : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  rw [hsum]
  refine ⟨S.sum_mem fun m _ => S.mul_mem (S.mul_mem (natCast_mem S _) (S.pow_mem (S.neg_mem (natCast_mem S l)) _))
    (by split_ifs; exacts [hS _ _, S.zero_mem]), ?_⟩
  refine (house_sum_le_sum_house _ _).trans ?_
  calc ∑ m ∈ Finset.range (N + 1), house ((((m + i).choose i : ℕ) : F) * (-(l : F)) ^ m *
        (if m ≤ k then (G.coeff (m + i)).coeff (k - m) else 0))
      ≤ ∑ _m ∈ Finset.range (N + 1), (2 * ((l : ℝ) + 1)) ^ N * B := Finset.sum_le_sum fun m hm => ?_
    _ = (N + 1) * ((2 * (l + 1)) ^ N * B) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
  rw [Finset.mem_range] at hm
  by_cases main_conjunction_third_group_holds : m ≤ k ∧ m + i ≤ N
  · simp only [main_conjunction_third_group_holds.1, ↓reduceIte]
    have h1 : (((m + i).choose i : ℕ) : ℝ) ≤ 2 ^ N := by
      exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) main_conjunction_third_group_holds.2)
    have h2 : (l : ℝ) ^ m ≤ ((l : ℝ) + 1) ^ N :=
      (pow_le_pow_left₀ l_eq_x (by linarith) m).trans (pow_le_pow_right₀ (by linarith) (by omega))
    calc house ((((m + i).choose i : ℕ) : F) * (-(l : F)) ^ m * (G.coeff (m + i)).coeff (k - m))
        ≤ house ((((m + i).choose i : ℕ) : F) * (-(l : F)) ^ m) * house ((G.coeff (m + i)).coeff (k - m)) :=
          house_mul_le _ _
      _ ≤ ((((m + i).choose i : ℕ) : ℝ) * (l : ℝ) ^ m) * B := by
          refine mul_le_mul ((house_mul_le _ _).trans ?_) (hB _ _) (house_nonneg _) (by positivity)
          rw [bounded_height_framework.D.house_coe_nat_eq_self, ← hl]
          exact mul_le_mul_of_nonneg_left (house_pow _ _).le (Nat.cast_nonneg _)
      _ ≤ (2 ^ N * ((l : ℝ) + 1) ^ N) * B :=
          mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) (by positivity)) hB0
      _ = (2 * ((l : ℝ) + 1)) ^ N * B := by rw [mul_pow]
  · have hz : (if m ≤ k then (G.coeff (m + i)).coeff (k - m) else 0) = 0 := by
      split_ifs with h
      · have h' := not_and.1 main_conjunction_third_group_holds h
        rw [coeff_eq_zero_of_natDegree_lt (p := G) (n := m + i) (by omega), coeff_zero]
      · rfl
    rw [hz, mul_zero, h0]
    positivity

end approximation_condition_weighted_triple_approximation

end bounded_height_framework.irreducibility_height_bounds.number_field_height_descent.auxiliary_polynomial_system_height_bound_transcendence
