import Proofs.witt_vector_monomial_evaluation_2
import Proofs.witt_vector_valuation_filtration
import Proofs.teichmuller_monomial_valuation

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition.witt_vector_norm_frobenius
open bounded_height_framework bounded_height_framework.V entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.V.algebraic_independence_bounding
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

section valuation_linear_combination_transcendence
variable {γ ι S S' : Type} [CommRing S] [CommRing S']

theorem aeval_comp_rename_x (φ : S →+* S') (c : γ → S) (x : ι → S) :
    φ.comp (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x) = mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (φ ∘ c) (φ ∘ x) := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [mv_polynomial_eval_hom_multivariate_polynomial_homogeneous]
  · intro i; cases i <;> simp [mv_polynomial_eval_hom_multivariate_polynomial_homogeneous]

theorem map_rename_eq_rename_map (φ : S →+* S') (c : γ → S) (x : ι → S) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    φ (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x f) = mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (φ ∘ c) (φ ∘ x) f := by
  rw [← aeval_comp_rename_x]; rfl

theorem map_aeval_eq_aeval (φ : S →+* S') (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    φ (polynomial_eval_via_hom c x Θ a) = polynomial_eval_via_hom (φ ∘ c) (φ ∘ x) (φ Θ) a := by
  simp only [polynomial_eval_via_hom, Polynomial.hom_eval₂, aeval_comp_rename_x]

theorem avoid_ideal_preserved_under_map {I : Ideal (MvPolynomial γ ℤ)} {c : γ → S} (φ : S →+* S')
    (h : ideal_vanishes_at_point_multivariate_polynomial_homogeneous I c) : ideal_vanishes_at_point_multivariate_polynomial_homogeneous I (φ ∘ c) := by
  intro g hg
  have e : aeval (φ ∘ c) g = φ.toIntAlgHom (aeval c g) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl
  rw [e, h g hg, map_zero]

theorem witt_system_preserved_under_map {Φ B : Type} {s : ℕ} (𝓜 : number_field_height_closure.recursive_system_structure γ s Φ B) (φ : S →+* S') {c : γ →
    S}
    {T : Fin s → S} {Θ : S} {v : Φ → S} (h : hensel_lifting_filtration.is_solution_def 𝓜 c T Θ v) :
    hensel_lifting_filtration.is_solution_def 𝓜 (φ ∘ c) (φ ∘ T) (φ Θ) (φ ∘ v) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [← map_rename_eq_rename_map]; exact h1.map φ, by rw [← map_aeval_eq_aeval, h2, map_zero], fun f => ?_⟩
  simp only [Function.comp_apply]
  rw [← map_rename_eq_rename_map, ← map_aeval_eq_aeval, ← map_mul, h3 f]

theorem filtered_ring_eval_bound {R σ : Type} [CommRing R] (V : ℕ → Set R)
    (hmono : ∀ a b, a ≤ b → V a ⊆ V b) (hint : ∀ m : ℤ, (m : R) ∈ V 0)
    (bound_add_diophantine_approximation_bounds_7 : ∀ c x y, x ∈ V c → y ∈ V c → x + y ∈ V c)
    (hmul : ∀ c c' x y, x ∈ V c → y ∈ V c' → x * y ∈ V (c + c'))
    (z : σ → R) (hz : ∀ i, z i ∈ V 1) (f : MvPolynomial σ ℤ) :
    eval₂ (Int.castRingHom R) z f ∈ V f.totalDegree := by
  classical
  have house_one_le_one_house_function_and_theta_polynomials : (1 : R) ∈ V 0 := by simpa using hint 1
  have house_pow_le_pow_house : ∀ (x : R) (e : ℕ), x ∈ V 1 → x ^ e ∈ V e := by
    intro x e hx
    induction e with
    | zero => simpa using house_one_le_one_house_function_and_theta_polynomials
    | succ e ih => rw [pow_succ]; exact hmul _ _ _ _ ih hx
  have H_product_rule : ∀ (d : σ →₀ ℕ) (t : Finset σ), ∏ i ∈ t, z i ^ d i ∈ V (∑ i ∈ t, d i) := by
    intro d t
    induction t using Finset.induction_on with
    | empty => simpa using house_one_le_one_house_function_and_theta_polynomials
    | insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact hmul _ _ _ _ (house_pow_le_pow_house _ _ (hz i)) ih
  rw [eval₂_eq]
  have hsum : ∀ t : Finset (σ →₀ ℕ), t ⊆ f.support →
      ∑ d ∈ t, (Int.castRingHom R) (f.coeff d) * ∏ i ∈ d.support, z i ^ d i ∈ V f.totalDegree := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simpa using hmono 0 _ (Nat.zero_le _) (by simpa using hint 0)
    | insert d t hd ih =>
      intro ht
      rw [Finset.sum_insert hd]
      refine bound_add_diophantine_approximation_bounds_7 _ _ _ ?_ (ih ((Finset.subset_insert _ _).trans ht))
      have h1 := hmul _ _ _ _ (hint (f.coeff d)) (H_product_rule d d.support)
      refine hmono _ _ ?_ (by simpa using h1)
      exact le_totalDegree (ht (Finset.mem_insert_self d t))
  exact hsum _ subset_rfl

end valuation_linear_combination_transcendence

section has_rational_expansion
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S]

omit [CharP K p] in
theorem norm_le_monotone {y : η → WittVector p S} {c c' : ℕ} {w : WittVector p S}
    (h : valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p K n y c w) (hc : c ≤ c') : valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p K n y c' w :=
        by
  intro j hj
  refine valuation_filtration_witt_vectors.valuation_monotone_witt_vector_valuation_filtration_2 p K n y ?_ (h j hj)
  have : (c : ℝ) ≤ c' := by exact_mod_cast hc
  gcongr

theorem norm_mv_polynomial_eval_witt_vector_norm_frobenius (y : η → WittVector p S) {γ ι : Type} (c : γ → WittVector p S)
    (x : ι → WittVector p S) (hc : ∀ i, valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p K n y 1 (c i))
    (hx : ∀ i, valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p K n y 1 (x i)) (f : MvPolynomial (γ ⊕ ι) ℤ) {d : ℕ}
    (hf : f.totalDegree ≤ d) : valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p K n y d (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x f) := by
  obtain ⟨-, -, -, -, hint, h_remainder_2, h_theta_bound_2, -⟩ := valuation_filtration_witt_vectors.witt_vector_property_placeholder p K n η S y
  have h := filtered_ring_eval_bound (fun e : ℕ => {w | valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p K n y e w})
    (fun a b hab w hw => norm_le_monotone hw hab) (fun m => by simpa using hint m)
    (fun e a b ha hb => (h_remainder_2 e a b ha hb).1) (fun e e' a b ha hb => h_theta_bound_2 e e' a b ha hb)
    (Sum.elim c x) (fun i => by cases i <;> simp [hc, hx]) f
  exact norm_le_monotone h hf

theorem norm_sum_le_witt_vector_norm_frobenius (y : η → WittVector p S) {ι : Type} (t : Finset ι)
    (f : ι → WittVector p S) {c : ℕ}
    (h : ∀ i ∈ t, valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p K n y c (f i)) : valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p K n y c (∑ i ∈
        t, f i) := by
  classical
  obtain ⟨-, -, -, -, hint, h_remainder_2, -⟩ := valuation_filtration_witt_vectors.witt_vector_property_placeholder p K n η S y
  induction t using Finset.induction_on with
  | empty => simpa using norm_le_monotone (c' := c) (by simpa using hint 0) (Nat.zero_le c)
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h_remainder_2 c _ _ (h i (Finset.mem_insert_self i t))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).1

theorem norm_composition_bound (y : η → WittVector p S) {γ ι : Type} (c : γ → WittVector p S)
    (x : ι → WittVector p S) (hc : ∀ i, valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p K n y 1 (c i))
    (hx : ∀ i, valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p K n y 1 (x i)) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) {g
        : ℕ}
    (ha : bounded_univariate_poly_of_mv g a) {Θ : WittVector p S} {e : ℕ} (hΘ : valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p K n y e Θ) :
    valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p K n y ((g + g * e : ℕ) : ℝ) (polynomial_eval_via_hom c x Θ a) := by
  obtain ⟨-, -, -, -, hint, -, h_theta_bound_2, -⟩ := valuation_filtration_witt_vectors.witt_vector_property_placeholder p K n η S y
  have house_pow_le_pow_house : ∀ k : ℕ, valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p K n y ((e * k : ℕ) : ℝ) (Θ ^ k) := by
    intro k
    induction k with
    | zero =>
      have h := hint 1
      rw [Int.cast_one] at h
      rw [pow_zero, Nat.mul_zero, Nat.cast_zero]
      exact h
    | succ k ih =>
      have h := h_theta_bound_2 _ _ _ _ ih hΘ
      rw [← Nat.mul_succ, ← pow_succ] at h
      exact h
  have h2 : polynomial_eval_via_hom c x Θ a = ∑ k ∈ Finset.range (a.natDegree + 1),
      mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x (a.coeff k) * Θ ^ k :=
    Polynomial.eval₂_eq_sum_range _ _
  rw [h2]
  refine norm_sum_le_witt_vector_norm_frobenius y _ _ fun k hk => ?_
  have hk' : k ≤ g := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)).trans ha.1
  have h3 := h_theta_bound_2 _ _ _ _ (norm_mv_polynomial_eval_witt_vector_norm_frobenius y c x hc hx _ (ha.2 k).1) (house_pow_le_pow_house k)
  refine norm_le_monotone h3 ?_
  exact Nat.add_le_add_left (by rw [Nat.mul_comm g e]; exact Nat.mul_le_mul_left e hk') g

omit [CharP K p] in
theorem norm_teichmuller {y : η → WittVector p S} {c : ℕ} {w : WittVector p S}
    (h : valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p K n y c w) : valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p K n y c
        (WittVector.teichmuller p (w.coeff 0)) := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hpos
  · rw [WittVector.teichmuller_coeff_zero]; exact h 0 hj
  · rw [WittVector.teichmuller_coeff_pos p _ j hpos]; exact Submodule.zero_mem _

omit [CharP K p] in
theorem norm_map_algebra_map (y : η → WittVector p S) (w : WittVector p K) (c : ℕ) :
    valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p K n y c (WittVector.map (algebraMap K S) w) := by
  intro j hj
  rw [WittVector.map_coeff]
  refine valuation_filtration_witt_vectors.valuation_monotone_witt_vector_valuation_filtration_2 p K n y ?_ (valuation_filtration_witt_vectors.algebraMap_mem_valuation p n y _)
  positivity

end has_rational_expansion

section Reduction
variable {p : ℕ} {K : Type} [Field K] {n s : ℕ} {S : Type} [CommRing S] [Algebra K S]

def witt_span_set (K : Type) [Field K] (n : ℕ) {S : Type} [CommRing S] [Algebra K S] (T : witt_vector_family p (Fin s) S)
    (θ : S) (N : ℕ) (r : ℝ) : Set S :=
  {z | ∃ A : Fin N → computable_with_exp_bound K (fun _ : Fin s => n), (∀ j, A j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 r) ∧
    z = ∑ j, ev K _ T (A j) * θ ^ (j : ℕ)}

variable {T : witt_vector_family p (Fin s) S} {θ : S} {N : ℕ}

theorem constant_in_valuation_filter [Fact p.Prime] {ι : Type} {dep : ι → ℕ} (k : K) {r : ℝ} (hr : 0 ≤ r) :
    (C k : computable_with_exp_bound K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 r := by
  classical
  refine mem_closed_sublevel_iff.2 fun d hd => ?_
  rw [mem_support_iff, coeff_C] at hd
  split_ifs at hd with h
  · subst h
    simpa [field_extension_degree] using hr
  · exact absurd rfl hd

theorem norm_ball_monotone_witt_vector_hensel_and_norm_balls [Fact p.Prime] {r r' : ℝ} (h : r ≤ r') {z : S} (hz : z ∈ witt_span_set K n T θ N r) :
    z ∈ witt_span_set K n T θ N r' := by
  obtain ⟨A, hA, rfl⟩ := hz
  exact ⟨A, fun j => mem_closed_sublevel_iff.2 fun d hd => (mem_closed_sublevel_iff.1 (hA j) d hd).trans h, rfl⟩

theorem zero_in_norm_ball (r : ℝ) : (0 : S) ∈ witt_span_set K n T θ N r :=
  ⟨0, fun _ => Submodule.zero_mem _, by simp⟩

theorem norm_ball_add_closed {r : ℝ} {z z' : S} (hz : z ∈ witt_span_set K n T θ N r)
    (hz' : z' ∈ witt_span_set K n T θ N r) :
    z + z' ∈ witt_span_set K n T θ N r := by
  obtain ⟨A, hA, rfl⟩ := hz
  obtain ⟨A', hA', rfl⟩ := hz'
  refine ⟨A + A', fun j => Submodule.add_mem _ (hA j) (hA' j), ?_⟩
  simp [add_mul, Finset.sum_add_distrib]

theorem norm_ball_smul_closed {r : ℝ} (k : K) {z : S} (hz : z ∈ witt_span_set K n T θ N r) :
    k • z ∈ witt_span_set K n T θ N r := by
  obtain ⟨A, hA, rfl⟩ := hz
  refine ⟨k • A, fun j => Submodule.smul_mem _ k (hA j), ?_⟩
  simp [Finset.smul_sum]

theorem finset_sum_in_valuation_set {r : ℝ} {ι : Type} (t : Finset ι) (f : ι → S)
    (h : ∀ i ∈ t, f i ∈ witt_span_set K n T θ N r) :
    ∑ i ∈ t, f i ∈ witt_span_set K n T θ N r := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using zero_in_norm_ball r
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact norm_ball_add_closed (h i (Finset.mem_insert_self i t))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem eval_mul_valuation_bound [Fact p.Prime] {r d : ℝ} {Q : computable_with_exp_bound K (fun _ : Fin s => n)}
    (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 d) {z : S}
    (hz : z ∈ witt_span_set K n T θ N r) :
    ev K _ T Q * z ∈ witt_span_set K n T θ N (d + r) := by
  obtain ⟨A, hA, rfl⟩ := hz
  refine ⟨fun j => Q * A j, fun j => mul_mem_valuation_set_graded_ideal_witt_constructions_2 hQ (hA j), ?_⟩
  simp [Finset.mul_sum, mul_assoc]

theorem theta_pow_in_zero_ball [Fact p.Prime] {j : ℕ} (hj : j < N) :
    θ ^ j ∈ witt_span_set K n T θ N 0 := by
  classical
  refine ⟨fun i => if i = ⟨j, hj⟩ then 1 else 0, fun i => ?_, ?_⟩
  · by_cases hi : i = ⟨j, hj⟩
    · simpa [hi] using constant_in_valuation_filter (p := p) (dep := fun _ : Fin s => n) (1 : K) le_rfl
    · simp only [hi, ↓reduceIte]; exact Submodule.zero_mem _
  · rw [Finset.sum_eq_single ⟨j, hj⟩ (fun i _ hi => by simp [hi]) (by simp)]
    simp

theorem theta_power_valuation_bound [Fact p.Prime] {w : ℝ} (hw : 0 ≤ w) (ω : Fin N → computable_with_exp_bound K (fun _ : Fin s => n))
    (hω : ∀ k, ω k ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 w) (hθ : θ ^ N = -∑ k : Fin N, ev K _ T (ω k) * θ ^ (k : ℕ))
    (e : ℕ) :
    θ ^ e ∈ witt_span_set K n T θ N (e * w) := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    by_cases he : e < N
    · exact norm_ball_monotone_witt_vector_hensel_and_norm_balls (by positivity) (theta_pow_in_zero_ball he)
    obtain ⟨m, rfl⟩ : ∃ m, e = N + m := ⟨e - N, by omega⟩
    rw [pow_add, hθ, neg_mul, Finset.sum_mul]
    have hneg : ∀ z : S, z ∈ witt_span_set K n T θ N ((N + m : ℕ) * w) →
        -z ∈ witt_span_set K n T θ N ((N + m : ℕ) * w) := fun z hz => by
      simpa using norm_ball_smul_closed (-1 : K) hz
    refine hneg _ (finset_sum_in_valuation_set _ _ fun k _ => ?_)
    rw [mul_assoc, ← pow_add]
    have h1 := eval_mul_valuation_bound (hω k) (ih (k + m) (by omega))
    refine norm_ball_monotone_witt_vector_hensel_and_norm_balls ?_ h1
    have hk : ((k : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast k.2
    push_cast
    nlinarith

theorem teichmuller_valuation_bound_witt_vector_norm_frobenius [Fact p.Prime] {g : ℕ} (ω : Fin N → computable_with_exp_bound K (fun _ : Fin s => n))
    (hω : ∀ k, ω k ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (g * ((p : ℝ) / p ^ n)))
    (hθ : θ ^ N = -∑ k : Fin N, ev K _ T (ω k) * θ ^ (k : ℕ)) {r : ℝ} {z : S}
    (hz : z ∈ valuation_filtration_witt_vectors.witt_vector_weight_submodule p K n (fun o : Option (Fin s) =>
        o.elim (WittVector.teichmuller p θ) T) r) :
    z ∈ witt_span_set K n T θ N ((g + 1) * r) := by
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hz
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hq : (0 : ℝ) ≤ (p : ℝ) / p ^ n := (div_pos hp (pow_pos hp n)).le
  rw [AlgHom.toLinearMap_apply, ← Q.support_sum_monomial_coeff, map_sum]
  refine finset_sum_in_valuation_set _ _ fun a ha => ?_
  have total_coeff_degree : field_extension_degree p 1 a ≤ r := (mem_closed_sublevel_iff.1 hQ) a ha
  rw [show monomial a (Q.coeff a) = Q.coeff a • monomial a
      (1 : K) by rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul]
  refine norm_ball_smul_closed _ ?_
  rcases valuation_filtration_witt_vectors.teichmuller_monomial_evaluation_decomposition p K n T θ a with h | ⟨m, b, h, hd⟩
  · rw [h]; exact zero_in_norm_ball _
  have hb : 0 ≤ field_extension_degree p 1 b := finsupp_nonneg_degree_nonneg (fun _ => zero_le_one) b
  have integrality_iff_real_cast : 0 ≤ (m : ℝ) * ((p : ℝ) / p ^ n) := mul_nonneg (Nat.cast_nonneg m) hq
  have h_nat_degree_bound : monomial b (1 : K) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin s => n) K 1 (field_extension_degree p 1 b) :=
      mem_closed_sublevel_iff.2 fun a' ha' => by
    rw [Finset.mem_singleton.1 (support_monomial_subset ha')]
  rw [h, mul_comm (θ ^ m)]
  have h1 := eval_mul_valuation_bound h_nat_degree_bound (theta_power_valuation_bound (mul_nonneg (Nat.cast_nonneg g) hq) ω hω hθ m)
  refine norm_ball_monotone_witt_vector_hensel_and_norm_balls ?_ h1
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have e1 : (m : ℝ) * (g * ((p : ℝ) / p ^ n)) = g * (m * ((p : ℝ) / p ^ n)) := by ring
  rw [e1]
  nlinarith [mul_le_mul_of_nonneg_left (show (m : ℝ) * ((p : ℝ) / p ^ n) ≤ r by linarith) hg]

end Reduction

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition.witt_vector_norm_frobenius
