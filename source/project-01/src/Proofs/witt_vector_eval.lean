import Proofs.witt_vector_truncation_2
import Proofs.witt_filtration_frobenius

noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.extended_hypotheses_spectral_sl2_analytic_3.witt_truncation_evaluation
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.paulson_type_abbreviation MvPolynomial valuation_weight_filtration

namespace witt_eval2_map_commute

section lifted_filtration_polynomial_filtration
variable {p : ℕ} [Fact p.Prime] {S A : Type} [CommRing S] [CommRing A] {Φ : step_function_structure_entropy_decomposition_determinant S} {m : ℕ} {σ : Type}

theorem eval2_valuation_bound_nonneg {f : A →+* S} (hf : ∀ c : A, f c ∈ Φ.F 0) {c : σ → WittVector p S}
    (hc : ∀ i, coeff_in_filter_scaled Φ 0 m (c i)) (P : MvPolynomial σ (WittVector p A)) :
    coeff_in_filter_scaled Φ 0 m (eval₂ (WittVector.map f) c P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [eval₂_C]
    intro j _
    rw [WittVector.map_coeff, zero_mul]
    exact hf _
  | add P Q hP hQ => rw [eval₂_add]; exact hP.add hQ
  | mul_X P i hP => rw [eval₂_mul, eval₂_X]; exact (hP.mul (hc i)).computable_rep_preserved_under_eq (add_zero 0)

theorem eval2_difference_witt_bound (hm : Monotone Φ.F) {f : A →+* S} (hf : ∀ c : A, f c ∈ Φ.F 0) {u c : σ → WittVector p S}
    {γ : ℤ} (hγ : γ ≤ 0) (hc : ∀ i, coeff_in_filter_scaled Φ 0 m (c i)) (hu : ∀ i, coeff_in_filter_scaled Φ γ m (u i - c i))
    (P : MvPolynomial σ (WittVector p A)) :
    coeff_in_filter_scaled Φ γ m (eval₂ (WittVector.map f) u P - eval₂ (WittVector.map f) c P) := by
  have hu0 : ∀ i, coeff_in_filter_scaled Φ 0 m (u i) := fun i => by
    simpa using ((hu i).mono hm hγ).add (hc i)
  induction P using MvPolynomial.induction_on with
  | C a => simpa using coeff_in_filter_scaled.zero_2
  | add P Q hP hQ =>
    have e : eval₂ (WittVector.map f) u (P + Q) - eval₂ (WittVector.map f) c (P + Q) =
        (eval₂ (WittVector.map f) u P - eval₂ (WittVector.map f) c P) +
          (eval₂ (WittVector.map f) u Q - eval₂ (WittVector.map f) c Q) := by
      rw [eval₂_add, eval₂_add]; ring
    rw [e]
    exact hP.add hQ
  | mul_X P i hP =>
    have e : eval₂ (WittVector.map f) u (P * X i) - eval₂ (WittVector.map f) c (P * X i) =
        (eval₂ (WittVector.map f) u P - eval₂ (WittVector.map f) c P) * u i +
          eval₂ (WittVector.map f) c P * (u i - c i) := by
      rw [eval₂_mul, eval₂_mul, eval₂_X, eval₂_X]; ring
    rw [e]
    exact ((hP.mul (hu0 i)).computable_rep_preserved_under_eq (add_zero γ)).add (((eval2_valuation_bound_nonneg hf hc P).mul (hu i)).computable_rep_preserved_under_eq (zero_add γ))
end lifted_filtration_polynomial_filtration

theorem ghost_map_commutes_with_trunc_witt_eval2_map_commute {p : ℕ} [Fact p.Prime] {ι S S' : Type} [CommRing S] [CommRing S'] [CharP S p] [CharP S' p]
    (f : S →+* S') (k : ι → ℕ) (z : valuation_ring_structure p ι S) : valuation_ring_structure.iterated_frobenius k (valuation_ring_structure.map f z) = valuation_ring_structure.map f (valuation_ring_structure.iterated_frobenius k z) := by
  funext l
  ext j
  simp only [multi_witt_frobenius_coeff, valuation_ring_structure.map, WittVector.map_coeff, map_pow]

theorem eval2_commutes_with_witt_map {p : ℕ} [Fact p.Prime] {K S : Type} [CommRing K] [CommRing S] (f : K →+* S) {d : ℕ}
    (y : Fin d → WittVector p K) (P : MvPolynomial (Fin d) (WittVector p K)) :
    eval₂ (WittVector.map f) (valuation_ring_structure.map f y) P = WittVector.map f (eval y P) := by
  rw [MvPolynomial.eval, coe_eval₂Hom, hom_eval₂, RingHom.comp_id]
  rfl

end witt_eval2_map_commute

open witt_eval2_map_commute in
theorem valuation_bound_preserved_under_truncated_evaluation : valuation_bound_preservation_witt_truncation_evaluation := by
  intro p _ K _ _ ι _ _ dep d n Ξ y θ R hn hR
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set Φ := twisted_ideal_by_witt_vector (fun _ : Fin d => n) K n Finset.univ y with hΦ
  have hm : Monotone Φ.F := fun x y hxy Q hQ => weight_filtration_monotone _ hxy hQ
  have hK : ∀ c : K, algebraMap K (computable_with_exp_bound K fun _ : Fin d => n) c ∈ Φ.F 0 := fun c => by
    change sqrt_eight_lambda_eta _ K y (algebraMap K _ c) ∈ (weight_filtration_valuation_weight_filtration K _).F 0
    rw [AlgHom.commutes]
    exact constant_in_weight_filtration_zero _ c
  have hC : ∀ c : K, (C c : computable_with_exp_bound K fun _ : Fin d => n) ∈ Φ.F 0 := hK
  set η : valuation_ring_structure p ι (computable_with_exp_bound K fun _ : Fin d => n) := valuation_ring_structure.iterated_frobenius (fun l => n - dep l)
    ((fun l => eval₂ (WittVector.map C) (teichm_ller_lift p (fun _ : Fin d => n) K) (Ξ l)) -
      fun l => eval₂ (WittVector.map C) (valuation_ring_structure.map C y) (Ξ l)) with hη
  have e1 : (fun l => eval₂ (WittVector.map C) (valuation_ring_structure.map C y) (Ξ l)) =
      valuation_ring_structure.map (algebraMap K (computable_with_exp_bound K fun _ : Fin d => n)) fun l => eval y (Ξ l) := by
    funext l
    rw [eval2_commutes_with_witt_map]
    rfl
  have e : witt_truncation_eval p n K dep Ξ =
      valuation_ring_structure.map (algebraMap K _) (valuation_ring_structure.iterated_frobenius (fun l => n - dep l) fun l => eval y (Ξ l)) + η := by
    rw [hη, frobenius_additive_frobenius_twist_weight_rename_2, e1, ghost_map_commutes_with_trunc_witt_eval2_map_commute, add_sub_cancel]
    rfl
  have h : ev K dep η (sqrt_eight_lambda_eta dep K (valuation_ring_structure.iterated_frobenius (fun l => n - dep l) fun l => eval y (Ξ l)) R) ∈
      Φ.F (-(⌊θ * (p : ℝ) ^ n / p⌋ + 1)) := by
    refine filtration_bound_from_coefficients Φ hm hK (g := fun l => -1 * (p : ℤ) ^ (n - dep l))
      (fun l j hj => ?_) fun a ha => ?_
    · rw [hη]
      refine frobenius_coeff_filtration_frobenius_twist_weight_rename (fun l => n - dep l) _ l ?_ (le_refl j)
      rw [Pi.sub_apply]
      refine eval2_difference_witt_bound hm hC (by norm_num) (fun i k _ => ?_) (fun i => ?_) _
      · rw [valuation_ring_structure.map, WittVector.map_coeff, zero_mul]
        exact hC _
      · have := coeff_neg_pow_eval (p := p) (K := K) (dep := fun _ : Fin d => n) (n := n) Finset.univ y i
          (hj.trans_le (hn l))
        rwa [ite_eq_left (Finset.mem_univ i), Nat.sub_self, pow_zero] at this
    · simp only [neg_mul, one_mul, Finset.sum_neg_distrib, neg_le_neg_iff]
      rw [Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hp, sum_equals_finsupp_weight_finsupp_weight_graded_submodule hn]
      exact mul_lt_mul_of_pos_right (mem_open_superlevel_iff.1 hR a ha) (by positivity)
  rw [aeval_aeval_rename, ← e] at h
  refine mem_open_superlevel_iff.2 fun a ha => ?_
  have h1 := weight_filtration_mem_iff.1 h a ha
  have h2 : Finsupp.weight (fun v => -(indicator_nonneg_real p n Finset.univ v : ℤ)) a =
      -((Finsupp.weight (indicator_nonneg_real p n Finset.univ) a : ℕ) : ℤ) := by
    rw [← weight_nat_to_int_cast]
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [h2, neg_le_neg_iff, Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hp, Int.cast_natCast, uniform_weight_times_p_identity] at h1
  exact lt_of_mul_lt_mul_right h1 (by positivity)

end bounded_height_framework_2.algebraic_number_theory_minkowski.extended_hypotheses_spectral_sl2_analytic_3.witt_truncation_evaluation
