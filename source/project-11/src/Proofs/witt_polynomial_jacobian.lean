import Proofs.witt_vector_approximation_4

section

noncomputable section

namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition

open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open Fintype (card)

private lemma evaluate_rename_commutes_with_variable_change {p : ℕ} [Fact p.Prime] {K S α β : Type} [Field K] [CommRing S]
    [Algebra K S] (f : α → β) (x : β → WittVector p S) (P : MvPolynomial α (WittVector p K)) :
    number_field_height_closure.witt_eval_hom_number_field_height_closure p K x (rename f P) = number_field_height_closure.witt_eval_hom_number_field_height_closure p K (x ∘ f) P := by
  simp only [number_field_height_closure.witt_eval_hom_number_field_height_closure, coe_eval₂Hom, eval₂_rename]

private lemma constant_coeff_of_evaluation {p : ℕ} [Fact p.Prime] {K S α : Type} [Field K]
    [CommRing S] [Algebra K S] (x : α → WittVector p S) (P : MvPolynomial α (WittVector p K)) :
    aeval (fun l => (x l).coeff 0) (P.map (WittVector.constantCoeff (p := p) (R := K))) =
      (number_field_height_closure.witt_eval_hom_number_field_height_closure p K x P).coeff 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [number_field_height_closure.witt_eval_hom_number_field_height_closure, WittVector.map_coeff]
  | add P Q hP hQ => simp only [map_add, hP, hQ, WittVector.add_coeff_zero]
  | mul_X P i h => simp only [map_X, map_mul, aeval_X, h,
      WittVector.mul_coeff_zero, number_field_height_closure.witt_eval_hom_number_field_height_closure, coe_eval₂Hom, eval₂_X]

private lemma jacobian_determinant_equals_resultant {p : ℕ} [Fact p.Prime] {K σ ν : Type} [Field K] [Fintype ν]
    [DecidableEq ν] {n : ℕ} (e : σ ⊕ ν ≃ Fin n)
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) :
    (Matrix.of fun i j => pderiv j (variable_substitution_map_witt_vector_approximation_2 e ρ i)).det = rename e (jacobian_matrix_outside_set ρ) := by
  classical
  have : Fintype σ := Fintype.ofInjective (fun s => e (.inl s)) fun _ _ h =>
    Sum.inl_injective (e.injective h)
  rw [← Matrix.det_submatrix_equiv_self e]
  have h : (Matrix.of fun i j => pderiv j (variable_substitution_map_witt_vector_approximation_2 e ρ i)).submatrix e e =
      Matrix.fromBlocks 1 0 (Matrix.of fun (k : ν) (s : σ) => rename e (pderiv (.inl s) (ρ k)))
        ((Matrix.of fun i j => pderiv (.inr j) (ρ i)).map (rename e)) := by
    ext a b
    rcases a with s | k <;> rcases b with t | k' <;>
      simp [variable_substitution_map_witt_vector_approximation_2, Matrix.one_apply, pderiv_X, Pi.single_apply, pderiv_rename e.injective]
  rw [h, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, jacobian_matrix_outside_set, AlgHom.map_det]
  rfl

private lemma coeff_zero_of_ev_poly {p : ℕ} {K ι : Type} [Field K] (m : ℕ) (a : ι) :
    (teichm_ller_lift p (fun _ : ι => m + 1) K a).coeff 0 = X (zero_index_embedding m a) := by
  simp only [teichm_ller_lift, WittVector.coeff_mk, Nat.succ_pos, ↓reduceDIte]
  rfl

private lemma coeff_succ_of_ev_poly {p : ℕ} {K ι : Type} [Field K] (m : ℕ) (a : ι) (j : Fin m) :
    (teichm_ller_lift p (fun _ : ι => m + 1) K a).coeff ((j : ℕ) + 1) = X (successor_index_embedding m (a, j)) := by
  have h : (j : ℕ) + 1 < m + 1 := by omega
  simp only [teichm_ller_lift, WittVector.coeff_mk, h, ↓reduceDIte]
  rfl

private lemma eval_formula_for_witt_polynomial {p : ℕ} {K A : Type} [Field K] [CommRing A]
    [Algebra K A] {n M : ℕ} (D w : ℕ) (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin M → number_field_height_closure.mv_polynomial_indexed (MvPolynomial (Fin n) K) n M) (q :
        number_field_height_closure.mv_polynomial_indexed (MvPolynomial (Fin n) K) n M)
    (x₀ : Fin n → A) (g y : Fin n × Fin M → A)
    (hη : ∀ v, aeval x₀ Δ ^ (2 * number_field_height_closure.secondary_exponent p v) * y v = eval₂ (aeval x₀).toRingHom g (η
        v))
    (hw : valuation_weight_filtration.mv_polynomial_weight_bounded (number_field_height_closure.secondary_exponent p) w q) :
    eval₂ (aeval x₀).toRingHom g (weighted_sum_operator p K D w Δ η q) = aeval x₀ Δ ^ (2 * w) *
      ∑ b ∈ q.support, aeval x₀ (q.coeff b) *
        (∏ i, x₀ i ^ (D * p ^ M - Finsupp.weight (number_field_height_closure.modified_weight p i) b)) * ∏ v ∈ b.support,
            y v ^ b v := by
  unfold weighted_sum_operator
  rw [eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have eta_bound : ∀ v, eval₂ ((aeval x₀ : MvPolynomial (Fin n) K →ₐ[K] A) : _ →+* A) g (η v) =
      aeval x₀ Δ ^ (2 * number_field_height_closure.secondary_exponent p v) * y v := fun v => (hη v).symm
  simp only [eval₂_mul, eval₂_C, eval₂_prod, eval₂_pow, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, map_mul, map_prod, map_pow, aeval_X, eta_bound]
  have H_product_rule : ∏ v ∈ b.support, (aeval x₀ Δ ^ (2 * number_field_height_closure.secondary_exponent p v) * y v) ^ b v =
      aeval x₀ Δ ^ (2 * Finsupp.weight (number_field_height_closure.secondary_exponent p) b) * ∏ v ∈ b.support, y v ^ b v := by
    rw [Finset.prod_congr rfl fun v _ => by rw [mul_pow, ← pow_mul], Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [smul_eq_mul]
    ring
  have house_pow_le_pow_house : aeval x₀ Δ ^ (2 * w - 2 * Finsupp.weight (number_field_height_closure.secondary_exponent p) b) *
      aeval x₀ Δ ^ (2 * Finsupp.weight (number_field_height_closure.secondary_exponent p) b) = aeval x₀ Δ ^ (2 * w) := by
    rw [← pow_add, Nat.sub_add_cancel (by have := hw b hb; omega)]
  rw [H_product_rule, ← house_pow_le_pow_house]
  ring

section Degree

variable {p : ℕ} [Fact p.Prime] {K ι : Type} [Field K] {dep : ι → ℕ} {ω : ι → ℝ}

private lemma filter_downward_closed {γ γ' : ℝ} (h : γ' ≤ γ) {Q : computable_with_exp_bound K dep} (hQ : Q ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) :
    Q ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω γ' :=
  mem_closed_superlevel_iff.2 fun a ha => h.trans (mem_closed_superlevel_iff.1 hQ a ha)

private lemma one_in_nonpositive_set_neg : (1 : computable_with_exp_bound K dep) ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω 0 := by
  classical
  refine mem_closed_superlevel_iff.2 fun a ha => ?_
  have ha0 : a = 0 := by
    by_contra h
    exact (mem_support_iff.1 ha) (by rw [← C_1, coeff_C]; simp [Ne.symm h])
  subst ha0
  simp [field_extension_degree]

private lemma filter_product_bound_number_field_approximation_and_witt_vectors {α : Type} (s : Finset α) (f : α → computable_with_exp_bound K dep) (γ : α → ℝ)
    (h : ∀ i ∈ s, f i ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω (γ i)) : ∏ i ∈ s, f i ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω (∑ i ∈ s, γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (one_in_nonpositive_set_neg : (1 : computable_with_exp_bound K dep) ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω 0)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_mem_valuation_set_graded_ideal_witt_constructions_3 (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

private lemma power_of_X_in_filter (v : tree_node_tree_pullback_submodule dep) (c : ℕ) :
    (X v ^ c : computable_with_exp_bound K dep) ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω (c * (ω v.1.1 * monomial_weight p v)) := by
  classical
  refine mem_closed_superlevel_iff.2 fun a ha => ?_
  rw [X_pow_eq_monomial, support_monomial] at ha
  simp only [one_ne_zero, ↓reduceIte, Finset.mem_singleton] at ha
  subst ha
  simp [field_extension_degree, Finsupp.weight_apply, Finsupp.sum_single_index]

end Degree

private lemma weight_of_padic_index_map {p : ℕ} {n M : ℕ} (b : Fin n × Fin M →₀ ℕ) (i : Fin n) :
    Finsupp.weight (number_field_height_closure.modified_weight p i) b = ∑ j : Fin M, b (i, j) * p ^ ((j : ℕ) + 1) := by
  classical
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type,
    Fintype.sum_eq_single i fun i' hi' => by simp [number_field_height_closure.modified_weight, hi']]
  simp [number_field_height_closure.modified_weight]

private lemma monomial_in_ideal_span_witt_vector_approximation_2 {p : ℕ} [Fact p.Prime] {K σ ν A : Type} [Field K] [CommRing A]
    [Algebra K A] [Fintype ν] {n M : ℕ} (e : σ ⊕ ν ≃ Fin n) (R : witt_vector_family p ν A)
    (f : MvPolynomial (Fin n) K →+* A) (g : Fin n × Fin M → A)
    (hg : ∀ k (j : Fin M), g (e (.inr k), j) = (R k).coeff ((j : ℕ) + 1)) (L : ℕ)
    (b : Fin n × Fin M →₀ ℕ) (hb : ∀ i, L * p ^ M ≤ Finsupp.weight (number_field_height_closure.modified_weight p i) b) :
    eval₂ f g (monomial b 1) ∈ Ideal.span (ev K (fun _ : ν => M + 1) R ''
      {P | P ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => M + 1) K 1 (card ν * L : ℕ)}) := by
  classical
  have : Fintype σ := Fintype.ofInjective (fun s => e (.inl s)) fun _ _ h =>
    Sum.inl_injective (e.injective h)
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h_forall_k_j : ∀ (k : ν) (j : Fin M),
      monomial_weight p (successor_index_embedding M (k, j)) = (p : ℝ) ^ ((j : ℕ) + 1) / p ^ M := by
    intro k j
    change (p : ℝ) ^ ((j : ℕ) + 1 + 1) / p ^ (M + 1) = _
    rw [pow_succ _ ((j : ℕ) + 1), pow_succ _ M, mul_div_mul_right _ _ hp.ne']
  have key : ∀ i, (L : ℝ) ≤
      ∑ j : Fin M, (b (i, j) : ℝ) * ((p : ℝ) ^ ((j : ℕ) + 1) / p ^ M) := by
    intro i
    have h := hb i
    rw [weight_of_padic_index_map] at h
    simp_rw [mul_div_assoc']
    rw [← Finset.sum_div, le_div_iff₀ (pow_pos hp M)]
    exact_mod_cast h
  rw [eval₂_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_prod_type, ← e.prod_comp (fun i => ∏ j : Fin M, g (i, j) ^ b (i, j)),
    Fintype.prod_sum_type]
  refine Ideal.mul_mem_left _ _ (Ideal.subset_span
    ⟨∏ k, ∏ j : Fin M, X (successor_index_embedding M (k, j)) ^ b (e (.inr k), j), ?_, ?_⟩)
  · refine filter_downward_closed ?_ (filter_product_bound_number_field_approximation_and_witt_vectors _ _ _ fun k _ => filter_product_bound_number_field_approximation_and_witt_vectors _ _ _ fun j _ =>
      power_of_X_in_filter (successor_index_embedding M (k, j)) (b (e (.inr k), j)))
    calc ((card ν * L : ℕ) : ℝ) = ∑ _k : ν, (L : ℝ) := by simp [Finset.card_univ]
      _ ≤ _ := Finset.sum_le_sum fun k _ => (key (e (.inr k))).trans (le_of_eq
          (Finset.sum_congr rfl fun j _ => by rw [h_forall_k_j]; simp))
  · simp only [map_prod, map_pow, ev_witt_X_is_coeff, hg]
    rfl

private lemma polynomial_in_ideal_span_witt_vector_approximation_2 {p : ℕ} [Fact p.Prime] {K σ ν A : Type} [Field K] [CommRing A]
    [Algebra K A] [Fintype ν] {n M : ℕ} (e : σ ⊕ ν ≃ Fin n) (R : witt_vector_family p ν A)
    (f : MvPolynomial (Fin n) K →+* A) (g : Fin n × Fin M → A)
    (hg : ∀ k (j : Fin M), g (e (.inr k), j) = (R k).coeff ((j : ℕ) + 1)) (L : ℕ)
    (T : number_field_height_closure.mv_polynomial_indexed (MvPolynomial (Fin n) K) n M)
    (hT : ∀ b ∈ T.support, ∀ i, L * p ^ M ≤ Finsupp.weight (number_field_height_closure.modified_weight p i) b) :
    eval₂ f g T ∈ Ideal.span (ev K (fun _ : ν => M + 1) R ''
      {P | P ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => M + 1) K 1 (card ν * L : ℕ)}) := by
  rw [T.as_sum, eval₂_sum]
  refine Ideal.sum_mem _ fun b hb => ?_
  rw [show monomial b (T.coeff b) = C (T.coeff b) * monomial b 1 by rw [C_mul_monomial, mul_one],
    eval₂_mul, eval₂_C]
  exact Ideal.mul_mem_left _ _ (monomial_in_ideal_span_witt_vector_approximation_2 e R f g hg L b (hT b hb))

theorem evaluation_vanishing_prop_holds : evaluation_vanishing_prop := by
  intro p _ K σ ν _ _ _ _ _ _ ρ l y D w e η hη q _ hw h_homogeneous_in_set
  set U := teichm_ller_lift p (fun _ : σ ⊕ ν => 2 ^ l + 1) K with hU
  set x : witt_vector_family p (Fin (card (σ ⊕ ν))) (number_field_height_closure.witt_polynomial_ring K (2 ^ l + 1) (σ ⊕ ν)) :=
      fun i => U (e.symm i) with hx
  have hxe : x ∘ e = U := funext fun a => by simp [hx]
  have hΔ : (number_field_height_closure.witt_eval_hom_number_field_height_closure p K x (Matrix.of
      fun i j => pderiv j (variable_substitution_map_witt_vector_approximation_2 e ρ i)).det).coeff 0 =
      (number_field_height_closure.witt_eval_hom_number_field_height_closure p K U (jacobian_matrix_outside_set ρ)).coeff 0 := by
    rw [jacobian_determinant_equals_resultant, evaluate_rename_commutes_with_variable_change, hxe]
  have h_aeval_witt_jacobian : aeval (fun l => (x l).coeff 0) (witt_jacobian_determinant_constant_coeff (p := p) (variable_substitution_map_witt_vector_approximation_2 e ρ)) =
      (number_field_height_closure.witt_eval_hom_number_field_height_closure p K x (Matrix.of fun i j => pderiv j (variable_substitution_map_witt_vector_approximation_2 e ρ i)).det).coeff 0 :=
    constant_coeff_of_evaluation x _
  have hlift : (number_field_height_closure.witt_eval_hom_number_field_height_closure p K U (jacobian_matrix_outside_set ρ)).coeff 0 ^ (2 * w) * multivariate_poly_lift p K e (2 ^ l)
      D q =
      eval₂ (aeval fun l => (x l).coeff 0).toRingHom
        (fun v' => (number_field_height_closure.witt_eval_hom_number_field_height_closure p K x (variable_substitution_map_witt_vector_approximation_2 e ρ v'.1)).coeff (v'.2 + 1))
        (weighted_sum_operator p K D w (witt_jacobian_determinant_constant_coeff (p := p) (variable_substitution_map_witt_vector_approximation_2 e ρ)) η q) := by
    rw [eval_formula_for_witt_polynomial D w _ η q _ _ (fun v => (x v.1).coeff (v.2 + 1))
      (fun v => by rw [h_aeval_witt_jacobian]; exact hη _ x v) hw, h_aeval_witt_jacobian, hΔ]
    refine congrArg (_ * ·) ?_
    unfold multivariate_poly_lift
    refine Finset.sum_congr rfl fun b _ => ?_
    have h_aeval_eq_4 : (aeval
        fun i => (X (zero_index_embedding (2 ^ l) (e.symm i)) :
            number_field_height_closure.witt_polynomial_ring K (2 ^ l + 1) (σ ⊕ ν))) =
        rename fun i => zero_index_embedding (2 ^ l) (e.symm i) := algHom_ext fun i => by simp
    simp only [hx, hU, coeff_zero_of_ev_poly, coeff_succ_of_ev_poly, h_aeval_eq_4]
  unfold jacobian_membership_condition
  refine ⟨2 * w, ?_⟩
  rw [hlift]
  refine polynomial_in_ideal_span_witt_vector_approximation_2 e
      (fun i => number_field_height_closure.witt_eval_hom_number_field_height_closure p K U (ρ i)) _ _ (fun k j => ?_) (l - y - 4) _
    fun b hb i => ?_
  · simp only [hx]
    rw [show variable_substitution_map_witt_vector_approximation_2 e ρ (e (.inr k)) = rename e (ρ k) by simp [variable_substitution_map_witt_vector_approximation_2],
      evaluate_rename_commutes_with_variable_change, hxe]
  · have cubic_diophantine_bound_for_helper_fn : ¬ ∃ i, Finsupp.weight (number_field_height_closure.modified_weight p i) b + (y + 4) * p ^ 2 ^ l < l * p ^
      2 ^ l :=
      fun h => (mem_support_iff.1 hb) (h_homogeneous_in_set b h)
    simp only [not_exists, not_lt] at cubic_diophantine_bound_for_helper_fn
    rw [Nat.sub_sub, Nat.sub_mul]
    exact Nat.sub_le_iff_le_add.2 (cubic_diophantine_bound_for_helper_fn i)

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
