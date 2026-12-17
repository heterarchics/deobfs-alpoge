module
public import Proofs.teichmuller_lift_construction
public import Proofs.beta_polynomial_construction
public import Proofs.polynomial_l1_norm_height

public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
open entropy_decomposition_determinant bounded_height_framework.V.height_bound_assembly bounded_height_framework.V.height_bound_assembly.beta_polynomial_construction
open bounded_height_framework.height_bound_implications.Core (auxiliary_polynomial_system_height_bound_transcendence)
open Fintype (card)

section approximation_condition_weighted_triple_approximation
open MvPolynomial bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
variable {σ τ : Type}

private def weighted_coefficient_sum_teichmuller_lift_construction (q : Polynomial (MvPolynomial σ ℤ)) : ℕ :=
  ∑ k ∈ q.support, mv_polynomial_l1_norm_polynomial_l1_norm_height (q.coeff k)

private def bounded_polynomial_predicate (n : ℕ) (q : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  q.natDegree ≤ n ∧ (∀ k, (q.coeff k).totalDegree ≤ n) ∧ weighted_coefficient_sum_teichmuller_lift_construction q ≤ 2 ^ n

private theorem weighted_sum_over_superset {q : Polynomial (MvPolynomial σ ℤ)} {S : Finset ℕ}
    (h : q.support ⊆ S) : weighted_coefficient_sum_teichmuller_lift_construction q = ∑ k ∈ S, mv_polynomial_l1_norm_polynomial_l1_norm_height (q.coeff k) :=
  Finset.sum_subset h fun k _ hk => by rw [Polynomial.notMem_support_iff.1 hk, mv_polynomial_l1_norm_zero]

private theorem weighted_sum_subadditive_teichmuller_lift_construction (p q : Polynomial (MvPolynomial σ ℤ)) :
    weighted_coefficient_sum_teichmuller_lift_construction (p + q) ≤ weighted_coefficient_sum_teichmuller_lift_construction p + weighted_coefficient_sum_teichmuller_lift_construction q := by
  classical
  rw [weighted_sum_over_superset (Polynomial.support_add (p := p) (q := q)),
    weighted_sum_over_superset (Finset.subset_union_left (s₂ := q.support)),
    weighted_sum_over_superset (Finset.subset_union_right (s₁ := p.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => by rw [Polynomial.coeff_add]; exact mv_polynomial_l1_norm_add_le _ _

private theorem weighted_sum_finite_subadditive {ι : Type} (s : Finset ι)
    (f : ι → Polynomial (MvPolynomial σ ℤ)) :
    weighted_coefficient_sum_teichmuller_lift_construction (∑ j ∈ s, f j) ≤ ∑ j ∈ s, weighted_coefficient_sum_teichmuller_lift_construction (f j) := by
  classical
  refine Finset.induction_on s (by simp [weighted_coefficient_sum_teichmuller_lift_construction]) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (weighted_sum_subadditive_teichmuller_lift_construction _ _).trans (Nat.add_le_add_left ih _)

private theorem degree_monomial_eq_coeff_degree (k : ℕ) (c : MvPolynomial σ ℤ) :
    weighted_coefficient_sum_teichmuller_lift_construction (Polynomial.monomial k c) = mv_polynomial_l1_norm_polynomial_l1_norm_height c := by
  rw [weighted_sum_over_superset (Polynomial.support_monomial_subset k c), Finset.sum_singleton,
    Polynomial.coeff_monomial_same]

private theorem degree_mul_le_mul_degree (p q : Polynomial (MvPolynomial σ ℤ)) :
    weighted_coefficient_sum_teichmuller_lift_construction (p * q) ≤ weighted_coefficient_sum_teichmuller_lift_construction p * weighted_coefficient_sum_teichmuller_lift_construction q := by
  calc weighted_coefficient_sum_teichmuller_lift_construction (p * q)
      = weighted_coefficient_sum_teichmuller_lift_construction (∑ i ∈ p.support, ∑ j ∈ q.support,
          Polynomial.monomial (i + j) (p.coeff i * q.coeff j)) := by
        congr 1
        conv_lhs => rw [p.as_sum_support, q.as_sum_support]
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum, Polynomial.monomial_mul_monomial]
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, mv_polynomial_l1_norm_polynomial_l1_norm_height (p.coeff i) * mv_polynomial_l1_norm_polynomial_l1_norm_height (q.coeff j) :=
        (weighted_sum_finite_subadditive _ _).trans <| Finset.sum_le_sum fun i _ =>
          (weighted_sum_finite_subadditive _ _).trans <| Finset.sum_le_sum fun j _ =>
            (degree_monomial_eq_coeff_degree _ _).trans_le (mv_polynomial_l1_norm_mul_le _ _)
    _ = weighted_coefficient_sum_teichmuller_lift_construction p * weighted_coefficient_sum_teichmuller_lift_construction q := by rw [weighted_coefficient_sum_teichmuller_lift_construction, weighted_coefficient_sum_teichmuller_lift_construction, Finset.sum_mul_sum]

private theorem weight_rename_le (f : σ → τ) (P : MvPolynomial σ ℤ) :
    mv_polynomial_l1_norm_polynomial_l1_norm_height (rename f P) ≤ mv_polynomial_l1_norm_polynomial_l1_norm_height P := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (mv_polynomial_l1_norm_finset_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [rename_monomial, mv_polynomial_l1_norm_monomial]

private theorem poly_degree_monotone_algebraic_independence_bounding {m n : ℕ} {P : MvPolynomial σ ℤ} (h : m ≤ n)
    (hP : bounded_height_number_field_structure m P) :
    bounded_height_number_field_structure n P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem valuation_mul_ball_containment_transcendence {m n : ℕ} {P Q : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure m P)
    (hQ : bounded_height_number_field_structure n Q) :
    bounded_height_number_field_structure (m + n) (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1),
    (mv_polynomial_l1_norm_mul_le P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

private theorem height_pow_number_field_approximation_and_witt_vectors {n : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure n P) (k : ℕ) :
    bounded_height_number_field_structure (k * n) (P ^ k) := by
  induction k with
  | zero => exact ⟨by simp, by simp⟩
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact valuation_mul_ball_containment_transcendence ih hP

private theorem degree_of_variable (i : σ) : bounded_height_number_field_structure 1 (X i : MvPolynomial σ ℤ) :=
  ⟨(totalDegree_X i).le, (mv_polynomial_l1_norm_monomial (Finsupp.single i 1) 1).trans_le (by norm_num)⟩

private theorem height_rename_injective_number_field_approximation_and_witt_vectors {n : ℕ} (f : σ → τ) {P : MvPolynomial σ ℤ}
    (hP : bounded_height_number_field_structure n P) :
    bounded_height_number_field_structure n (rename f P) :=
  ⟨(totalDegree_rename_le f P).trans hP.1, (weight_rename_le f P).trans hP.2⟩

private theorem monotone_teichmuller_lift_construction_3 {m n : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : m ≤ n)
    (hq : bounded_polynomial_predicate m q) : bounded_polynomial_predicate n q :=
  ⟨hq.1.trans h, fun k => (hq.2.1 k).trans h, hq.2.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem mul_teichmuller_lift_construction_3 {m n : ℕ} {p q : Polynomial (MvPolynomial σ ℤ)}
    (hp : bounded_polynomial_predicate m p) (hq : bounded_polynomial_predicate n q) : bounded_polynomial_predicate (m + n) (p * q) := by
  refine ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add hp.1 hq.1), fun k => ?_,
    (degree_mul_le_mul_degree p q).trans (by rw [pow_add]; exact Nat.mul_le_mul hp.2.2 hq.2.2)⟩
  rw [Polynomial.coeff_mul]
  exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ =>
    (totalDegree_mul _ _).trans (Nat.add_le_add (hp.2.1 _) (hq.2.1 _)))

private theorem one_teichmuller_lift_construction : bounded_polynomial_predicate 0 (1 : Polynomial (MvPolynomial σ ℤ)) := by
  refine ⟨by simp, fun k => ?_, ?_⟩
  · rw [Polynomial.coeff_one]; split_ifs <;> simp
  · rw [← Polynomial.monomial_zero_one, degree_monomial_eq_coeff_degree, max_coeff_one_polynomial_l1_norm_height]; simp

private theorem pow_teichmuller_lift_construction_3 {n : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (hq : bounded_polynomial_predicate n q)
    (k : ℕ) :
    bounded_polynomial_predicate (k * n) (q ^ k) := by
  induction k with
  | zero => rw [pow_zero, zero_mul]; exact one_teichmuller_lift_construction
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact mul_teichmuller_lift_construction_3 ih hq

private theorem C_of {n : ℕ} {c : MvPolynomial σ ℤ} (hc : bounded_height_number_field_structure n c) :
    bounded_polynomial_predicate n (Polynomial.C c) := by
  refine ⟨by simp, fun k => ?_, ?_⟩
  · rw [Polynomial.coeff_C]; split_ifs
    · exact hc.1
    · simp
  · rw [← Polynomial.monomial_zero_left, degree_monomial_eq_coeff_degree]; exact hc.2

private theorem map_rename_2 {n : ℕ} (f : σ → τ)
    {q : Polynomial (MvPolynomial σ ℤ)} (hq : bounded_polynomial_predicate n q) :
    bounded_polynomial_predicate n (q.map (rename f).toRingHom) := by
  refine ⟨Polynomial.natDegree_map_le.trans hq.1, fun k => ?_, ?_⟩
  · rw [Polynomial.coeff_map]; exact (totalDegree_rename_le f _).trans (hq.2.1 k)
  · rw [weighted_sum_over_superset (Polynomial.support_map_subset _ q)]
    refine le_trans (Finset.sum_le_sum fun k _ => ?_) hq.2.2
    rw [Polynomial.coeff_map]; exact weight_rename_le f _

private theorem implies_double {g : ℕ} {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : bounded_univariate_poly_of_mv g q) :
    bounded_polynomial_predicate (2 * g) q := by
  refine ⟨hq.1.trans (by omega), fun k => (hq.2 k).1.trans (by omega), ?_⟩
  rw [weighted_sum_over_superset (Polynomial.supp_subset_range_natDegree_succ.trans
    (Finset.range_subset_range.2 (Nat.succ_le_succ hq.1)))]
  calc ∑ k ∈ Finset.range (g + 1), mv_polynomial_l1_norm_polynomial_l1_norm_height (q.coeff k)
      ≤ ∑ _k ∈ Finset.range (g + 1), 2 ^ g := Finset.sum_le_sum fun k _ => (hq.2 k).2
    _ = (g + 1) * 2 ^ g := by simp
    _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
    _ = 2 ^ (2 * g) := by rw [← pow_add, two_mul]

private theorem implies_teichmuller_lift_construction {n : ℕ} {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : bounded_polynomial_predicate n q) :
    bounded_univariate_poly_of_mv n q := by
  refine ⟨hq.1, fun k => ⟨hq.2.1 k, le_trans ?_ hq.2.2⟩⟩
  by_cases hk : k ∈ q.support
  · exact Finset.single_le_sum (f := fun k => mv_polynomial_l1_norm_polynomial_l1_norm_height (q.coeff k)) (fun _ _ => Nat.zero_le _) hk
  · rw [Polynomial.notMem_support_iff.1 hk]
    exact (le_of_eq mv_polynomial_l1_norm_zero).trans (Nat.zero_le _)

end approximation_condition_weighted_triple_approximation

section Cover
open MvPolynomial bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
variable {γ Φ B : Type} {s : ℕ}

private theorem height_bound_for_evaluation {g : ℕ} (𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ s Φ B) (slope_eq_lambda : ∀ f, bounded_univariate_poly_of_mv g (𝓜.el f))
    (f : Φ) :
    bounded_polynomial_predicate (2 * g) (mapped_model_polynomial 𝓜 f) :=
  map_rename_2 _ (implies_double (slope_eq_lambda f))

private theorem height_bound_composite_polynomial {g m : ℕ} {dl : MvPolynomial (γ ⊕ Fin s) ℤ}
    (hdl : bounded_height_number_field_structure g dl) (a b k : ℕ) (j : Bool) (z : ℤ)
    {P : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)}
    (hP : bounded_polynomial_predicate m P) :
    bounded_polynomial_predicate ((a - k) * g + (b + 1) * 1 + ((b : ℤ) + 1 + z).toNat * 1 + m)
      (index_zero_index_type_constructors_3 dl a b k j z P) :=
  mul_teichmuller_lift_construction_3 (C_of (valuation_mul_ball_containment_transcendence (valuation_mul_ball_containment_transcendence (height_pow_number_field_approximation_and_witt_vectors (height_rename_injective_number_field_approximation_and_witt_vectors _ hdl) _)
    (height_pow_number_field_approximation_and_witt_vectors (degree_of_variable _) _)) (height_pow_number_field_approximation_and_witt_vectors (degree_of_variable _) _))) hP

private theorem height_bound_cubic_estimate {g a b k m : ℕ} {z : ℤ} (ha : a ≤ g + 2)
    (hb : b ≤ g * (g * g + g)) (hz : z ≤ 2 * g + 1) (hm : m ≤ 2 * g * g + 4 * g) :
    (a - k) * g + (b + 1) * 1 + ((b : ℤ) + 1 + z).toNat * 1 + m ≤ 8 * (g + 2) ^ 3 := by
  have h1 : (a - k) * g ≤ (g + 2) * g := Nat.mul_le_mul_right _ (by omega)
  have h2 : ((b : ℤ) + 1 + z).toNat ≤ b + 2 * g + 2 := by omega
  nlinarith

private theorem sum_of_heights_bound_teichmuller_lift_construction {φ : Type} [Fintype φ] (κ : φ → combinatorial_data_structure Φ B s) {g : ℕ}
    (hs : s ≤ g) (hφ : card φ ≤ g) (hκ : ∀ f, bounded_coefficient_property_teichmuller_lift_construction g (κ f)) : def_total_weight κ ≤ g * (g * g + g) :=
  calc def_total_weight κ ≤ ∑ _f : φ, (s * g + g) := Finset.sum_le_sum fun f _ => Nat.add_le_add
        ((Finset.sum_le_sum fun i _ => (hκ f).1 i).trans (by simp))
        ((Nat.le_add_left _ _).trans (hκ f).2)
    _ = card φ * (s * g + g) := by simp
    _ ≤ g * (g * g + g) := Nat.mul_le_mul hφ (by gcongr)

private theorem lift_lower_bound_cubic_teichmuller_lift_construction {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    8 * (g + 2) ^ 3 ≤ G' g := by
  obtain ⟨⟨hmono, house_pow_le_pow_house⟩, is_match_at⟩ := hG
  have homogeneous_component_id : ∀ b, b ≤ G b := fun b =>
    (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (house_pow_le_pow_house b))
  have hx : (g + 2) ^ 2 ≤ G g := (Nat.pow_le_pow_right (by omega) (by omega)).trans (house_pow_le_pow_house g)
  have hx2 : 2 ^ 2 ≤ (g + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hc : (g + 2) ^ 3 ≤ (G g + 2) ^ 3 := Nat.pow_le_pow_left (by nlinarith) 3
  have z_sub_x_ne_zero : 8 ≤ (G g + 2) ^ 3 :=
    (Nat.pow_le_pow_left (show 2 ≤ G g + 2 by omega) 3).trans' (by norm_num)
  calc 8 * (g + 2) ^ 3 ≤ (G g + 2) ^ 3 * (G g + 2) ^ 3 := Nat.mul_le_mul z_sub_x_ne_zero hc
    _ = (G g + 2) ^ 6 := by ring
    _ ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G^[2] g := house_pow_le_pow_house _
    _ ≤ G^[99] g := hmono.monotone_iterate_of_le_map (homogeneous_component_id g) (by norm_num)
    _ ≤ G' g := is_match_at g

private theorem lift_height_bound_main {G G' : ℕ → ℕ} (hG : Lift G G') {γ Φ B : Type} [Fintype γ]
    [Fintype Φ] [Fintype B] {s : ℕ} (𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ s Φ B) {φ : Type} [Fintype φ]
    (κ : φ → combinatorial_data_structure Φ B s) {l D g : ℕ}
    (h_size_bound_13 : system_size_bound g 𝓜) (hg : l + D + card φ ≤ g) (hκ : ∀ f, bounded_coefficient_property_teichmuller_lift_construction g (κ f)) :
    is_good_parameter (G' g) (rational_function 𝓜 κ l D) := by
  obtain ⟨hcard, hdl, hW, slope_eq_lambda, -⟩ := h_size_bound_13
  have hb := sum_of_heights_bound_teichmuller_lift_construction κ (by omega) (by omega) hκ
  have hM := lift_lower_bound_cubic_teichmuller_lift_construction hG g
  have hsize : ∀ {q : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)},
      bounded_polynomial_predicate (8 * (g + 2) ^ 3) q → bounded_univariate_poly_of_mv (G' g) q := fun hq =>
    implies_teichmuller_lift_construction (monotone_teichmuller_lift_construction_3 hM hq)
  have h_eval_split_3 := height_bound_for_evaluation 𝓜 slope_eq_lambda
  refine ⟨?_, ?_, fun f i => hsize ?_, fun f => hsize ?_⟩
  · refine poly_degree_monotone_algebraic_independence_bounding ?_ (valuation_mul_ball_containment_transcendence (height_pow_number_field_approximation_and_witt_vectors (height_rename_injective_number_field_approximation_and_witt_vectors _ hdl) _)
      (height_pow_number_field_approximation_and_witt_vectors (valuation_mul_ball_containment_transcendence (degree_of_variable _) (degree_of_variable _)) _))
    have : (l + D + 2) * g ≤ (g + 2) * g := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  · exact implies_teichmuller_lift_construction (monotone_teichmuller_lift_construction_3 (by nlinarith)
      (map_rename_2 _ (implies_double hW)))
  · have he := (hκ f).1
    have hε := (hκ f).2
    rcases i with (_ | g') | (_ | i) | i
    · exact monotone_teichmuller_lift_construction_3 (height_bound_cubic_estimate (by omega) hb (by omega) (by nlinarith))
        (height_bound_composite_polynomial hdl _ _ 1 _ 0 (h_eval_split_3 _))
    · exact monotone_teichmuller_lift_construction_3 (height_bound_cubic_estimate (by omega) hb (by omega) (by nlinarith))
        (height_bound_composite_polynomial hdl _ _ 2 _ 0 (mul_teichmuller_lift_construction_3 (h_eval_split_3 _) (h_eval_split_3 _)))
    · exact monotone_teichmuller_lift_construction_3 (height_bound_cubic_estimate (by omega) hb (by omega) (by nlinarith))
        (height_bound_composite_polynomial hdl _ _ 0 _ 1 one_teichmuller_lift_construction)
    · have := he i
      exact monotone_teichmuller_lift_construction_3 (height_bound_cubic_estimate (by omega) hb (by omega) (by nlinarith))
        (height_bound_composite_polynomial hdl _ _ 1 _ (-(κ f).e i) (h_eval_split_3 _))
    · have := he i
      exact monotone_teichmuller_lift_construction_3 (height_bound_cubic_estimate (by omega) hb (by omega) (by nlinarith))
        (height_bound_composite_polynomial hdl _ _ 1 _ ((κ f).e i + (κ f).ε) (h_eval_split_3 _))
  · have hm : l * (2 * g) + D * (2 * g) ≤ 2 * g * g + 4 * g := by nlinarith
    exact monotone_teichmuller_lift_construction_3 (height_bound_cubic_estimate (by omega) hb (by omega) hm)
      (height_bound_composite_polynomial hdl _ _ (l + D) _ (-((κ f).N : ℤ))
        (mul_teichmuller_lift_construction_3 (pow_teichmuller_lift_construction_3 (h_eval_split_3 _) l) (pow_teichmuller_lift_construction_3 (h_eval_split_3         _) D)))

end Cover

section Properties
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
variable {γ Φ B : Type} {s : ℕ}

private theorem constructed_object_properties_teichmuller_lift_construction (𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ s Φ B) {φ : Type} [Fintype φ] (κ : φ → combinatorial_data_structure Φ B s)
    (l D : ℕ) :
    (∀ I, implicit_function_property 𝓜 I → (rational_function 𝓜 κ l D).unramified_condition I) ∧
    (∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (f : φ) Q R,
      (κ f).quotient_etale_pderiv_vanishing 𝓜 l D p n c Q R → (rational_function 𝓜 κ l D).quotient_etale_pderiv_vanishing p n c f Q R) ∧
    ∀ (F : Type) [Field F] (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F)
      (u : Bool → Fˣ), ring_hom_from_pq c t 𝓜.dl ≠ 0 → poly_eval_via_split_hom c t ϑ 𝓜.W = 0 →
      (∀ f, ring_hom_from_pq c t 𝓜.dl * v f = poly_eval_via_split_hom c t ϑ (𝓜.el f)) →
      let x : Fin s ⊕ Bool → F := Sum.elim t fun j => u j
      ring_hom_from_pq c x (rational_function 𝓜 κ l D).D ≠ 0 ∧ poly_eval_via_split_hom c x ϑ (rational_function 𝓜 κ l D).W = 0 ∧
        (∀ f i, poly_eval_via_split_hom c x ϑ ((rational_function 𝓜 κ l D).z f i) / ring_hom_from_pq c x (rational_function 𝓜 κ l D).D =
          (κ f).sub_fin_succ 𝓜 v u i) ∧
        ∀ f, poly_eval_via_split_hom c x ϑ ((rational_function 𝓜 κ l D).β f) / ring_hom_from_pq c x (rational_function 𝓜 κ l D).D =
          (κ f).modified_energy_functional 𝓜 l D v u := by
  refine ⟨?_, ?_, ?_⟩
  · intro I hI S _ c x Θ hc hD hW
    have hd : ring_hom_from_pq c (x ∘ Sum.inl) 𝓜.dl ≠ 0 := fun h => hD (by
      change ring_hom_from_pq c x (index_one_index_type_constructors_3 _ _ _) = 0
      rw [thm_eval_beta_polynomial_construction_2, h, zero_pow (by omega), zero_mul])
    have hW' : poly_eval_via_split_hom c (x ∘ Sum.inl) Θ 𝓜.W = 0 := by
      rw [← thm_eval_map_compat]; exact hW
    have h := (hI S c (x ∘ Sum.inl) Θ
      (fun f => (ring_hom_from_pq c (x ∘ Sum.inl) 𝓜.dl)⁻¹ * poly_eval_via_split_hom c (x ∘ Sum.inl) Θ (𝓜.el f)) hc
      (isUnit_iff_ne_zero.mpr hd) hW' fun f => mul_inv_cancel_left₀ hd _).1
    change poly_eval_via_split_hom c x Θ (Polynomial.derivative (𝓜.W.map extend_polynomial)) ≠ 0
    rw [Polynomial.derivative_map, thm_eval_map_compat]
    exact h.ne_zero
  · intro p _ n c f Q R hF S _ _ _ x Θ β Z c' hD0 hW morphism_evaluation_at_points hβ
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S).injective p
    have h_dual_deriv_3 : IsUnit (ring_hom_from_pq c' x (rational_function 𝓜 κ l D).D) :=
      WittVector.isUnit_of_coeff_zero_ne_zero _ hD0
    have h_is_unit_13 := h_dual_deriv_3
    change IsUnit (ring_hom_from_pq c' x (index_one_index_type_constructors_3 _ _ _)) at h_is_unit_13
    rw [thm_eval_beta_polynomial_construction_2, IsUnit.mul_iff, isUnit_pow_iff (by omega), isUnit_pow_iff (by omega),
      IsUnit.mul_iff] at h_is_unit_13
    obtain ⟨⟨U, hU⟩, hx0, hx1⟩ := h_is_unit_13
    have hxu : ∀ j, IsUnit (x (.inr j)) := fun j => by cases j <;> assumption
    set u : Bool → (WittVector p S)ˣ := fun j => (hxu j).unit
    have hx : ∀ j, x (.inr j) = u j := fun j => (hxu j).unit_spec.symm
    set v : Φ → WittVector p S := fun f => ↑U⁻¹ * poly_eval_via_split_hom c' (x ∘ Sum.inl) Θ (𝓜.el f)
    have frame_derivative_formula : ∀ f, ring_hom_from_pq c' (x ∘ Sum.inl) 𝓜.dl * v f = poly_eval_via_split_hom c' (x ∘ Sum.inl) Θ (𝓜.el f) :=
      fun f => by rw [← hU]; exact U.mul_inv_cancel_left _
    have hW' : poly_eval_via_split_hom c' (x ∘ Sum.inl) Θ 𝓜.W = 0 := by
      rw [← thm_eval_map_compat]; exact hW
    have hZ' : Z = (κ f).sub_fin_succ 𝓜 v u := funext fun i => h_dual_deriv_3.mul_left_cancel ((morphism_evaluation_at_points i).trans
      (thm_eval_beta_polynomial_construction_5 𝓜 frame_derivative_formula u hx (κ f) (by omega) (thm_exponent_bound κ f) i))
    have hβ' : β = (κ f).modified_energy_functional 𝓜 l D v u := h_dual_deriv_3.mul_left_cancel (hβ.trans
      (thm_eval_beta 𝓜 frame_derivative_formula u hx (κ f) (by omega) (thm_norm_bound κ f)))
    rw [hZ', hβ']
    exact hF S (fun i => x (.inl i)) Θ v u (hU ▸ U.isUnit) hW' frame_derivative_formula
  · intro F _ c t ϑ v u hdl hW frame_derivative_formula x
    have hx : ∀ j, x (.inr j) = u j := fun _ => rfl
    have ht : x ∘ Sum.inl = t := rfl
    have hv' : ∀ f, ring_hom_from_pq c (x ∘ Sum.inl) 𝓜.dl * v f =
        poly_eval_via_split_hom c (x ∘ Sum.inl) ϑ (𝓜.el f) := by
      rw [ht]; exact frame_derivative_formula
    have hD : ring_hom_from_pq c x (rational_function 𝓜 κ l D).D ≠ 0 := by
      change ring_hom_from_pq c x (index_one_index_type_constructors_3 _ _ _) ≠ 0
      rw [thm_eval_beta_polynomial_construction_2, hx, hx]
      exact mul_ne_zero (pow_ne_zero _ hdl)
        (pow_ne_zero _ (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)))
    refine ⟨hD, ?_, fun f i => ?_, fun f => ?_⟩
    · change poly_eval_via_split_hom c x ϑ (𝓜.W.map extend_polynomial) = 0
      rw [thm_eval_map_compat]; exact hW
    · rw [div_eq_iff hD, mul_comm]
      exact thm_eval_beta_polynomial_construction_5 𝓜 hv' u hx (κ f) (by omega) (thm_exponent_bound κ f) i
    · rw [div_eq_iff hD, mul_comm]
      exact thm_eval_beta 𝓜 hv' u hx (κ f) (by omega) (thm_norm_bound κ f)

end Properties

theorem lift_preserves_main_construction_teichmuller_lift_construction_3 : polynomial_height_degree_bounds := by
  intro G G' hG γ Φ B _ _ _ s 𝓜 φ _ κ l D g h_size_bound_13 hg hκ
  exact ⟨rational_function 𝓜 κ l D, lift_height_bound_main hG 𝓜 κ h_size_bound_13 hg hκ, constructed_object_properties_teichmuller_lift_construction 𝓜 κ l D⟩

end bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
