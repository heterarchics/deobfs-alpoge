module
public import Proofs.weighted_homogeneous_substitution
public import Proofs.poly_coefficient_norms

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data
open MvPolynomial bounded_height_framework_2.V.primcodable_structure Fintype

namespace degree_bound_algebra

theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : bounded_height_number_field_conditions g P) :
    bounded_height_number_field_conditions g' P := (bounded_poly_closure_properties_holds σ σ g g' P P).1 h hP

theorem coeff_bound_mul_coefficient_bound_shift {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : bounded_height_number_field_conditions g P) (hQ : bounded_height_number_field_conditions g' Q) :
    bounded_height_number_field_conditions (g + g') (P * Q) := (bounded_poly_closure_properties_holds σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem pow_ball_containment_algebraic_dependence {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_conditions g P) (k : ℕ) :
    bounded_height_number_field_conditions (k * g) (P ^ k) := (bounded_poly_closure_properties_holds σ σ g g P P).2.2.2.2.2.2.2.1 hP k

theorem degree_bound_eval {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)} {g k : ℕ} (hq : q.natDegree ≤ k)
    (hc : ∀ i, bounded_height_number_field_conditions g (q.coeff i)) : bounded_height_number_field_conditions (g + k + (k + 1)) (substitute_var_to_new_variable q) := by
  rw [substitute_var_to_new_variable, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hq)]
  have h := ((bounded_poly_closure_properties_holds (σ ⊕ Unit) ℕ (g + k) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 (Finset.range (k + 1))
    (fun i => (rename Sum.inl).toRingHom (q.coeff i) * X (Sum.inr ()) ^ i) fun i hi => ?_).1
  · rwa [Finset.card_range] at h
  · rw [Finset.mem_range] at hi
    exact coeff_bound_mul_coefficient_bound_shift ((bounded_poly_closure_properties_holds σ (σ ⊕ Unit) g g (q.coeff i) (q.coeff i)).2.2.2.2.2.2.2.2.2.1 (hc i) Sum.inl)
      (poly_degree_monotone_algebraic_independence_bounding (by omega) (pow_ball_containment_algebraic_dependence ((bounded_poly_closure_properties_holds (σ ⊕ Unit) (σ ⊕ Unit) 0 0 0 0).2.2.1 (Sum.inr ())) i))

theorem coefficient_degree_bound_degree_bound_algebra {σ : Type} {g L N : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_conditions g P) (hg : g ≤ L)
    (hN : 2 ^ L ≤ N) : P.totalDegree ≤ N ∧ ∀ a, |P.coeff a| ≤ N := by
  have h2 : 2 ^ g ≤ N := (Nat.pow_le_pow_right (by norm_num) hg).trans hN
  have hL : L < 2 ^ L := by first | exact Nat.lt_two_pow_self | exact Nat.lt_two_pow_self L | exact Nat.nat_lt_two_pow_depth_size_tower_bounds L
  refine ⟨hP.1.trans (hg.trans (hL.le.trans hN)), fun a => ?_⟩
  by_cases h0 : P.coeff a = 0
  · simp [h0]
  · have ha : a ∈ P.support := MvPolynomial.mem_support_iff.2 h0
    have : (P.coeff a).natAbs ≤ ∑ b ∈ P.support, (P.coeff b).natAbs :=
      Finset.single_le_sum (f := fun b => (P.coeff b).natAbs) (fun _ _ => Nat.zero_le _) ha
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (this.trans hP.2).trans h2

end degree_bound_algebra

open degree_bound_algebra in
public theorem cone_bounded_size_condition : degree_bound_algebra := by
  intro ι α β γ K _ _ _ _ _ s ρ n m N w θ u v π hN
  obtain ⟨log_height_upper_bound_height_bounds_and_monotonicity, hF, hΔ, hnum, -, -, -⟩ := π.size
  have h_pow_le_n : 2 ^ ((m + 1) * (3 * s + 3) ^ 2) ≤ N := le_trans (Nat.le_add_left _ _) hN
  have pow_le_house_pow : card γ * card α ≤ N := le_trans (Nat.le_add_right _ _) hN
  have h_exp_growth : (m + 1) * (3 * s + 3) ^ 2 < 2 ^ ((m + 1) * (3 * s + 3) ^ 2) := by
    first | exact Nat.lt_two_pow_self | exact Nat.lt_two_pow_self _ | exact Nat.nat_lt_two_pow_depth_size_tower_bounds _
  have hsq : 6 * s + 2 ≤ (3 * s + 3) ^ 2 := by nlinarith
  have h_support_finite_7 : m * (6 * s + 2) ≤ (m + 1) * (3 * s + 3) ^ 2 := Nat.mul_le_mul (Nat.le_succ m) hsq
  have hsL : 5 * s + 1 ≤ (m + 1) * (3 * s + 3) ^ 2 := by nlinarith
  have hA := degree_bound_eval hF.1 hF.2
  have hnA := fun o => degree_bound_eval (hnum o).1 (hnum o).2
  have h_degree_lt : (Polynomial.derivative π.F).natDegree ≤ s :=
    (Polynomial.natDegree_derivative_le _).trans (by have := hF.1; omega)
  have fderiv_continuous : ∀ i, bounded_height_number_field_conditions (s + s) ((Polynomial.derivative π.F).coeff i) := by
    intro i
    rw [Polynomial.coeff_derivative]
    by_cases hi : i + 1 ≤ s
    · have hC : ((i : MvPolynomial (Fin (n + 2)) ℤ) + 1) = C ((i : ℤ) + 1) := by simp
      rw [hC]
      refine coeff_bound_mul_coefficient_bound_shift (hF.2 (i + 1)) ((bounded_poly_closure_properties_holds (Fin (n + 2)) (Fin (n + 2))         s s 0 0).2.2.2.1 _ ?_)
      have : i + 1 < 2 ^ s := lt_of_le_of_lt hi (by first | exact Nat.lt_two_pow_self | exact Nat.lt_two_pow_self s | exact Nat.nat_lt_two_pow_depth_size_tower_bounds s)
      omega
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hF.1; omega), zero_mul]
      exact (bounded_poly_closure_properties_holds (Fin (n + 2)) (Fin (n + 2)) (s + s) (s + s) 0 0).2.1
  have hD := coeff_bound_mul_coefficient_bound_shift ((bounded_poly_closure_properties_holds (Fin (n + 2)) (Fin (n + 2) ⊕ Unit) s s π.Δ π.Δ).2.2.2.2.2.2.2.2.2.1 hΔ Sum.inl)
    (degree_bound_eval h_degree_lt fderiv_continuous)
  refine ⟨{substitute_var_to_new_variable π.F}, fun _ => π.F, by
      show Ideal.span (({substitute_var_to_new_variable π.F} : Finset (MvPolynomial (Fin (n + 2) ⊕ Unit) ℤ)) :
        Set (MvPolynomial (Fin (n + 2) ⊕ Unit) ℤ)) = Ideal.span {substitute_var_to_new_variable π.F}
      rw [Finset.coe_singleton],
    (Finset.card_singleton _).le.trans (Nat.one_le_two_pow.trans h_pow_le_n), fun G hG => ?_, fun y => ?_, ?_, ?_, ?_,
    ?_, fun _ => ?_, ?_, fun f => ?_, fun _ => ?_, fun _ _ => ?_⟩
  · have hG' : G = substitute_var_to_new_variable π.F := Finset.mem_singleton.1 hG
    subst hG'
    exact coefficient_degree_bound_degree_bound_algebra hA (by omega) h_pow_le_n
  · refine ⟨π.monic.1, by cases y; exact Ideal.subset_span rfl, hF.1.trans (by omega),
      fun k => coefficient_degree_bound_degree_bound_algebra (hF.2 k) (by omega) h_pow_le_n⟩
  · show Fintype.card (Fin (n + 2)) ≤ N
    rw [Fintype.card_fin]; omega
  · show Fintype.card Unit ≤ N
    rw [Fintype.card_unit]; omega
  · show Fintype.card (γ × α) ≤ N
    rw [Fintype.card_prod]; exact pow_le_house_pow
  · show Fintype.card Unit ≤ N
    rw [Fintype.card_unit]; omega
  · show π.wt ≤ N
    omega
  · show 2 * m * π.Δ.totalDegree ≤ N
    have h1 : 2 * m * π.Δ.totalDegree ≤ 2 * m * s := Nat.mul_le_mul_left _ hΔ.1
    have h2 : 2 * m * s ≤ m * (6 * s + 2) := by nlinarith
    omega
  · exact coefficient_degree_bound_degree_bound_algebra (pow_ball_containment_algebraic_dependence (coeff_bound_mul_coefficient_bound_shift (hnA _) (hnA _)) m) (by nlinarith) h_pow_le_n
  · exact coefficient_degree_bound_degree_bound_algebra hD (by omega) h_pow_le_n
  · exact coefficient_degree_bound_degree_bound_algebra hA (by omega) h_pow_le_n

end bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data
