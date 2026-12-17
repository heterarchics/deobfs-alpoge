import Proofs.witt_vector_term_submodule
import Proofs.witt_filtration_frobenius
import Proofs.schwarz_lemma_nullstellensatz
import Proofs.homogeneous_elimination

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds.witt_truncation_evaluation
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

def witt_vector_polynomial_substitution (p : ℕ) [Fact p.Prime] (n : ℕ) (K : Type) [CommRing K] {ι : Type}
    (dep : ι → ℕ) {d : ℕ}
    (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) : tree_lift_data p ι (computable_with_exp_bound K fun _ : Fin d => n) :=
  tree_lift_data.iterated_frobenius (fun l => n - dep l) fun l => eval₂ (WittVector.map C)
      (teichm_ller_lift p (fun _ : Fin d => n) K) (Ξ l)

def evaluation_commutes_with_substitution_witt_truncation_evaluation_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p] (ι : Type) (dep : ι → ℕ) (d n : ℕ)
    (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) (z : Fin d → WittVector p K) (R : computable_with_exp_bound K dep),
        (∀ l, dep l ≤ n) →
    ev K (fun _ : Fin d => n) z (ev K dep (witt_vector_polynomial_substitution p n K dep Ξ) R) =
      ev K dep (tree_lift_data.iterated_frobenius (fun l => n - dep l) fun l => eval z (Ξ l)) R

def degree_bound_under_substitution_witt_truncation_evaluation_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p] (ι : Type) [Fintype ι]
      [DecidableEq ι] (dep : ι → ℕ)
    (d n e₀ : ℕ) (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) (N : ℝ) (R : computable_with_exp_bound K dep),
        (∀ l, dep l ≤ n) →
    (∀ l, (Ξ l).totalDegree ≤ e₀) → R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 N →
    ev K dep (witt_vector_polynomial_substitution p n K dep Ξ) R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin d => n) K 1 (e₀ * N)

def evaluation_preserves_radius_membership_witt_truncation_evaluation_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p] (ι : Type) [Fintype ι]
      [DecidableEq ι] (dep : ι → ℕ)
    (d n : ℕ) (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) (y : Fin d → WittVector p K) (θ : ℝ)
    (R : computable_with_exp_bound K dep),
    (∀ l, dep l ≤ n) → R ∈ comap_submodule_graded_ideal_witt_constructions dep K (tree_lift_data.iterated_frobenius (fun l => n - dep l) fun l => eval y (Ξ l)) 1 θ →
    ev K dep (witt_vector_polynomial_substitution p n K dep Ξ) R ∈ comap_submodule_graded_ideal_witt_constructions (fun _ : Fin d => n) K y 1 θ

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds.witt_truncation_evaluation

end

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds.witt_truncation_evaluation
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

namespace witt_truncate_eval_congruence

variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K]

theorem map_commutes_with_eval2_witt_truncate_eval_congruence {d n : ℕ} (z : Fin d → WittVector p K)
    (P : MvPolynomial (Fin d) (WittVector p K)) :
    WittVector.map (ev K (fun _ : Fin d => n) z : computable_with_exp_bound K (fun _ : Fin d => n) →+* K)
        (eval₂ (WittVector.map C) (teichm_ller_lift p (fun _ : Fin d => n) K) P) =
      eval (fun i => WittVector.map (ev K (fun _ : Fin d => n) z : computable_with_exp_bound K (fun _ : Fin d => n) →+* K)
        (teichm_ller_lift p (fun _ : Fin d => n) K i)) P := by
  rw [MvPolynomial.hom_eval₂]
  congr 1
  refine RingHom.ext fun a => WittVector.ext fun j => ?_
  simp [WittVector.map_coeff]

theorem truncate_eval_respects_agreement {d n : ℕ} {x y : Fin d → WittVector p K}
    (h : ∀ i, WittVector.truncate n (x i) =
    WittVector.truncate n (y i)) (P : MvPolynomial (Fin d) (WittVector p K)) :
    WittVector.truncate n (eval x P) = WittVector.truncate n (eval y P) := by
  rw [eval, eval, coe_eval₂Hom, coe_eval₂Hom, MvPolynomial.hom_eval₂, MvPolynomial.hom_eval₂]
  congr 1
  funext i
  exact h i

end witt_truncate_eval_congruence

open witt_truncate_eval_congruence in
theorem evaluation_commutes_with_substitution_witt_truncation_evaluation_3 : evaluation_commutes_with_substitution_witt_truncation_evaluation_2 := by
  intro p _ K _ _ ι dep d n Ξ z R hn
  rw [ev_map_commute]
  refine DFunLike.congr_fun (ev_congr_of_coeff_eq fun l => TruncatedWittVector.ext fun j => ?_) R
  have key : WittVector.truncate n (WittVector.map (ev K (fun _ : Fin d => n) z : _ →+* K)
      (eval₂ (WittVector.map C) (teichm_ller_lift p (fun _ : Fin d => n) K) (Ξ l))) =
          WittVector.truncate n (eval z (Ξ l)) := by
    rw [map_commutes_with_eval2_witt_truncate_eval_congruence]
    exact truncate_eval_respects_agreement (fun i => truncate_n_map_ghostComp_eq (K := K) (dep := fun _ : Fin d => n) z i) _
  have hj := congrArg (TruncatedWittVector.coeff ⟨j, j.2.trans_le (hn l)⟩) key
  simp only [WittVector.coeff_truncate, WittVector.map_coeff] at hj
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, tree_lift_data.iterated_frobenius,
      WittVector.iterate_frobenius_coeff, tree_lift_data.map,
    WittVector.map_coeff, witt_vector_polynomial_substitution, tree_lift_data.iterated_frobenius, WittVector.iterate_frobenius_coeff, map_pow, hj]

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds.witt_truncation_evaluation

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds.witt_truncation_evaluation
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

namespace entropy_structure
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.frobenius_twist_weight_rename

variable {p : ℕ} [Fact p.Prime] {S k : Type} [CommRing S] [CommRing k] {Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S} {m : ℕ}
  {σ : Type}

theorem eval2_witt_vector_bound (hm : Monotone Φ.F) {f : k →+* S} (hf : ∀ c, f c ∈ Φ.F 0)
    {u : σ → WittVector p S} {γ : ℤ}
    (hγ : 0 ≤ γ) (hu : ∀ i, valuation_weight_filtration.coeff_in_filter_scaled Φ γ m (u i)) {P : MvPolynomial σ (WittVector p k)} {e₀ : ℕ}
    (hP : P.totalDegree ≤ e₀) : valuation_weight_filtration.coeff_in_filter_scaled Φ (e₀ * γ) m (eval₂ (WittVector.map f) u P) := by
  rw [eval₂_eq]
  refine valuation_weight_filtration.coeff_in_filter_scaled.finsum_x fun a ha => ?_
  have H_product_rule : ∀ s : Finset σ, valuation_weight_filtration.coeff_in_filter_scaled Φ (((∑ i ∈ s, a i : ℕ) : ℤ) * γ) m (∏ i ∈ s, u i ^ a i) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using valuation_weight_filtration.coeff_in_filter_scaled.one_2
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hu i).pow (a i)).mul ih).approx_eq_gamma (by push_cast; ring)
  have hc : valuation_weight_filtration.coeff_in_filter_scaled Φ 0 m (WittVector.map f (P.coeff a)) := fun j _ => by
    rw [WittVector.map_coeff, zero_mul]
    exact hf _
  refine (hc.mul (H_product_rule a.support)).mono hm ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e₀ := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ

omit [Fact p.Prime] in
theorem finsupp_weight_integer_cast {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (n : ℕ) (T : Finset ι)
    (a : grid_index_type dep) :
    Finsupp.weight (fun v => (indicator_at_offset p n T v : ℤ)) a = (Finsupp.weight (indicator_at_offset p n T) a : ℕ) := by
  simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]

end entropy_structure

open entropy_structure frobenius_twist_weight_rename in
theorem degree_bound_under_substitution_witt_truncation_evaluation_3 : degree_bound_under_substitution_witt_truncation_evaluation_2 := by
  intro p _ K _ _ ι _ _ dep d n e₀ Ξ N R hn h_stabilizer_3 hR
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hm : Monotone (graded_ideal_generator p (fun _ : Fin d => n) K n Finset.univ).F := valuation_weight_filtration.weight_filtration_monotone _
  have h : ev K dep (witt_vector_polynomial_substitution p n K dep Ξ) R ∈
      (graded_ideal_generator p (fun _ : Fin d => n) K n Finset.univ).F ⌊e₀ * N * (p : ℝ) ^ n / p⌋ := by
    refine filtration_bound_from_coefficients _ hm (fun c => valuation_weight_filtration.constant_in_weight_filtration_zero _ c)
        (g := fun l => e₀ * 1 * (p : ℤ) ^ (n - dep l))
      (fun l j _ => ?_) fun a ha => ?_
    · refine frobenius_coeff_filtration_frobenius_twist_weight_rename (fun l => n - dep l)
        (fun l => eval₂ (WittVector.map C) (teichm_ller_lift p (fun _ : Fin d => n) K) (Ξ l)) l
        (eval2_witt_vector_bound hm (fun c => valuation_weight_filtration.constant_in_weight_filtration_zero _ c) zero_le_one (fun i => ?_) (h_stabilizer_3 l)) (le_refl j)
      simpa using graded_ideal_coefficient_property (p := p) (K := K) (dep := fun _ : Fin d => n) (n := n) Finset.univ i j
    · rw [Int.le_floor, le_div_iff₀ hp]
      simp only [mul_one, mul_assoc]
      rw [← Finset.mul_sum, Int.cast_mul, mul_assoc, sum_equals_finsupp_weight_finsupp_weight_graded_submodule hn, Int.cast_natCast]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mem_closed_sublevel_iff.1 hR a ha)
          (by positivity))
        (Nat.cast_nonneg _)
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  have h1 := valuation_weight_filtration.weight_filtration_mem_iff.1 h a ha
  rw [finsupp_weight_integer_cast, Int.le_floor, le_div_iff₀ hp, Int.cast_natCast, uniform_weight_times_p_identity] at h1
  exact le_of_mul_le_mul_right h1 (by positivity)

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds.witt_truncation_evaluation

end

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds.witt_truncation_evaluation
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.frobenius_twist_weight_rename MvPolynomial valuation_weight_filtration

namespace witt_eval2_map_commute

section lifted_filtration_polynomial_filtration
variable {p : ℕ} [Fact p.Prime] {S A : Type} [CommRing S] [CommRing A] {Φ : step_function_structure_entropy_decomposition_determinant S} {m : ℕ}
  {σ : Type}

theorem eval2_witt_vector_bound {f : A →+* S} (hf : ∀ c : A, f c ∈ Φ.F 0) {c : σ → WittVector p S}
    (hc : ∀ i, coeff_in_filter_scaled Φ 0 m (c i)) (P : MvPolynomial σ (WittVector p A)) :
    coeff_in_filter_scaled Φ 0 m (eval₂ (WittVector.map f) c P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [eval₂_C]
    intro j _
    rw [WittVector.map_coeff, zero_mul]
    exact hf _
  | add P Q hP hQ => rw [eval₂_add]; exact hP.add hQ
  | mul_X P i hP => rw [eval₂_mul, eval₂_X]; exact (hP.mul (hc i)).approx_eq_gamma (add_zero 0)

theorem eval2_difference_valuation (hm : Monotone Φ.F) {f : A →+* S} (hf : ∀ c : A, f c ∈ Φ.F 0)
    {u c : σ → WittVector p S}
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
    exact ((hP.mul (hu0 i)).approx_eq_gamma (add_zero γ)).add
        (((eval2_witt_vector_bound hf hc P).mul (hu i)).approx_eq_gamma (zero_add γ))
end lifted_filtration_polynomial_filtration

theorem map_commutes_with_truncate {p : ℕ} [Fact p.Prime] {ι S S' : Type} [CommRing S] [CommRing S'] [CharP S p]
    [CharP S' p]
    (f : S →+* S') (k : ι → ℕ) (z : tree_lift_data p ι S) : tree_lift_data.iterated_frobenius k (tree_lift_data.map f z) =
        tree_lift_data.map f (tree_lift_data.iterated_frobenius k z) := by
  funext l
  ext j
  simp only [multi_witt_frobenius_coeff, tree_lift_data.map, WittVector.map_coeff, map_pow]

theorem eval2_map_commutes_with_eval {p : ℕ} [Fact p.Prime] {K S : Type} [CommRing K] [CommRing S]
    (f : K →+* S) {d : ℕ}
    (y : Fin d → WittVector p K) (P : MvPolynomial (Fin d) (WittVector p K)) :
    eval₂ (WittVector.map f) (tree_lift_data.map f y) P = WittVector.map f (eval y P) := by
  rw [MvPolynomial.eval, coe_eval₂Hom, hom_eval₂, RingHom.comp_id]
  rfl

end witt_eval2_map_commute

open witt_eval2_map_commute in
theorem evaluation_preserves_radius_membership_witt_truncation_evaluation_3 : evaluation_preserves_radius_membership_witt_truncation_evaluation_2 := by
  intro p _ K _ _ ι _ _ dep d n Ξ y θ R hn hR
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set Φ := twisted_ideal_by_witt_vector (fun _ : Fin d => n) K n Finset.univ y with hΦ
  have hm : Monotone Φ.F := fun x y hxy Q hQ => weight_filtration_monotone _ hxy hQ
  have hK : ∀ c : K, algebraMap K (computable_with_exp_bound K fun _ : Fin d => n) c ∈ Φ.F 0 := fun c => by
    change sqrt_eight_lambda_eta _ K y (algebraMap K _ c) ∈ (weight_filtration_valuation_weight_filtration K _).F 0
    rw [AlgHom.commutes]
    exact constant_in_weight_filtration_zero _ c
  have hC : ∀ c : K, (C c : computable_with_exp_bound K fun _ : Fin d => n) ∈ Φ.F 0 := hK
  set η : tree_lift_data p ι (computable_with_exp_bound K fun _ : Fin d => n) := tree_lift_data.iterated_frobenius (fun l => n - dep l)
    ((fun l => eval₂ (WittVector.map C) (teichm_ller_lift p (fun _ : Fin d => n) K) (Ξ l)) -
      fun l => eval₂ (WittVector.map C) (tree_lift_data.map C y) (Ξ l)) with hη
  have e1 : (fun l => eval₂ (WittVector.map C) (tree_lift_data.map C y) (Ξ l)) =
      tree_lift_data.map (algebraMap K (computable_with_exp_bound K fun _ : Fin d => n)) fun l => eval y (Ξ l) := by
    funext l
    rw [eval2_map_commutes_with_eval]
    rfl
  have e : witt_vector_polynomial_substitution p n K dep Ξ =
      tree_lift_data.map (algebraMap K _) (tree_lift_data.iterated_frobenius (fun l => n - dep l) fun l => eval y (Ξ l)) + η := by
    rw [hη, frobenius_additive_frobenius_twist_weight_rename_2, e1, map_commutes_with_truncate, add_sub_cancel]
    rfl
  have h : ev K dep η (sqrt_eight_lambda_eta dep K (tree_lift_data.iterated_frobenius (fun l => n - dep l) fun l => eval y (Ξ l)) R) ∈
      Φ.F (-(⌊θ * (p : ℝ) ^ n / p⌋ + 1)) := by
    refine filtration_bound_from_coefficients Φ hm hK (g := fun l => -1 * (p : ℤ) ^ (n - dep l))
      (fun l j hj => ?_) fun a ha => ?_
    · rw [hη]
      refine frobenius_coeff_filtration_frobenius_twist_weight_rename (fun l => n - dep l) _ l ?_ (le_refl j)
      rw [Pi.sub_apply]
      refine eval2_difference_valuation hm hC (by norm_num) (fun i k _ => ?_) (fun i => ?_) _
      · rw [tree_lift_data.map, WittVector.map_coeff, zero_mul]
        exact hC _
      · have := coeff_neg_pow_eval (p := p) (K := K) (dep := fun _ : Fin d => n)
            (n := n) Finset.univ y i
          (hj.trans_le (hn l))
        rwa [ite_eq_left (Finset.mem_univ i), Nat.sub_self, pow_zero] at this
    · simp only [neg_mul, one_mul, Finset.sum_neg_distrib, neg_le_neg_iff]
      rw [Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hp, sum_equals_finsupp_weight_finsupp_weight_graded_submodule hn]
      exact mul_lt_mul_of_pos_right (mem_open_superlevel_iff.1 hR a ha) (by positivity)
  rw [aeval_aeval_rename, ← e] at h
  refine mem_open_superlevel_iff.2 fun a ha => ?_
  have h1 := weight_filtration_mem_iff.1 h a ha
  have h2 : Finsupp.weight (fun v => -(indicator_at_offset p n Finset.univ v : ℤ)) a =
      -((Finsupp.weight (indicator_at_offset p n Finset.univ) a : ℕ) : ℤ) := by
    rw [← weight_nat_to_int_cast]
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [h2, neg_le_neg_iff, Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hp, Int.cast_natCast,
      uniform_weight_times_p_identity] at h1
  exact lt_of_mul_lt_mul_right h1 (by positivity)

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds.witt_truncation_evaluation

end

section

open MvPolynomial
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions hilbert_nullstellensatz_core

theorem axiom_reduction_to_key_props (h₁ : witt_truncation_evaluation.evaluation_commutes_with_substitution_witt_truncation_evaluation_2) (h₂ : witt_truncation_evaluation.degree_bound_under_substitution_witt_truncation_evaluation_2) (h₃ : witt_truncation_evaluation.evaluation_preserves_radius_membership_witt_truncation_evaluation_2)
    {B : ℕ → ℕ → ℕ → ℕ}
    (clamped_quantized_step : ∀ (d n M p : ℕ) [Fact p.Prime], B d n M < p →
        ∀ (N θ : ℝ) (Q : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin d => n),
      0 < θ → N ≤ M * θ → Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) → Q ∈ comap_submodule_graded_ideal_witt_constructions _ _ (int_to_witt_vector p _ ω) 1 θ) → Q = 0) :
    axiom_distance_evaluation_bound B := by
  intro d n M p _ hp ι _ _ dep Ξ e₀ T N θ θ' Q hn h_stabilizer_3 hθ hN hQ hω z
  refine ideal_membership_iff_vanishing_derivatives.2 fun I _ => ?_
  have total_coeff_degree : D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) I Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 N := mem_closed_sublevel_iff.2 fun a ha =>
    (mem_closed_sublevel_iff.1 (derivative_mem_valuation_set_graded_ideal_witt_constructions_2 I hQ) a ha).trans (sub_le_self _ (weighted_sum_nonneg_graded_ideal_witt_constructions (fun _ => zero_le_one) I))
  have hind : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) →
      D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) I Q ∈ comap_submodule_graded_ideal_witt_constructions dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        (tree_lift_data.iterated_frobenius (fun l => n - dep l) fun l => eval (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω) (Ξ l)) 1 θ :=
    fun ω h => mem_open_superlevel_iff.2 fun a ha => by
      have h1 := mem_open_superlevel_iff.1 (derivative_reduces_weight I (hω ω h)) a ha
      have h2 : degree_2 p (indicator_function_graded_ideal_witt_constructions T) a ≤ degree_2 p 1 a :=
          weighted_sum_monotone_in_weights (fun l => by unfold indicator_function_graded_ideal_witt_constructions; split_ifs <;> simp) a
      linarith
  have h0 := clamped_quantized_step d n M p hp _ θ _ hθ hN (h₂ p _ ι dep d n e₀ Ξ N _ hn h_stabilizer_3 total_coeff_degree)
    fun ω h => h₃ p _ ι dep d n Ξ (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω) θ _ hn (hind ω h)
  rw [← h₁ p _ ι dep d n Ξ z _ hn, h0, map_zero]

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds

end

end

namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds

open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions in
theorem explicit_bound_for_main_theorem : axiom_distance_evaluation_bound fun d n M =>
    min (weighted_degree_support.bound_d_n_M d n M) (hilbert_nullstellensatz_core.scaled_recursive_bound d n M) := by
  refine axiom_reduction_to_key_props witt_truncation_evaluation.evaluation_commutes_with_substitution_witt_truncation_evaluation_3 witt_truncation_evaluation.degree_bound_under_substitution_witt_truncation_evaluation_3 witt_truncation_evaluation.evaluation_preserves_radius_membership_witt_truncation_evaluation_3 fun d n M p _ => ?_
  rcases le_total (weighted_degree_support.bound_d_n_M d n M) (hilbert_nullstellensatz_core.scaled_recursive_bound d n M) with h | h
  · rw [min_eq_left h]
    exact fun hp N θ Q hθ hN hQ => weighted_degree_support.property_for_all_d d n M p hp _ θ Q hθ
      (mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hQ a ha).trans hN)
  · rw [min_eq_right h]
    exact fun hp => hilbert_nullstellensatz_core.schwarz_lemma_vanishing d n M p hp _

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds
