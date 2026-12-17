import Proofs.cone_bound_implication_chain
import Proofs.homogeneous_poly_analysis

noncomputable section

open Metric Set Filter Topology MvPolynomial

namespace bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain.weighted_derivation_and_ode_vanishing

def weighted_derivation_weighted_derivation_and_ode_vanishing {N R : ℕ} (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : complex_vector_main_multivariable_approximation R) :
    Derivation ℂ (MvPolynomial (Fin N) ℂ) (MvPolynomial (Fin N) ℂ) :=
  ∑ l, (∑ i, MvPolynomial.C (c i) * σ i l) • pderiv l

theorem weighted_derivation_eval_formula {N R : ℕ} (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : complex_vector_main_multivariable_approximation R)
    (P : MvPolynomial (Fin N) ℂ) :
    weighted_derivation_weighted_derivation_and_ode_vanishing σ c P = ∑ l, (∑ i, MvPolynomial.C (c i) * σ i l) * pderiv l P := by
  simp [weighted_derivation_weighted_derivation_and_ode_vanishing]

theorem eval_weighted_derivation_dot_product {N R : ℕ} (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : complex_vector_main_multivariable_approximation R)
    (P : MvPolynomial (Fin N) ℂ) (z : complex_vector_main_multivariable_approximation N) :
    eval z (weighted_derivation_weighted_derivation_and_ode_vanishing σ c P) = braid_vector P z ⬝ᵥ eval_polynomial_family σ z c := by
  simp only [weighted_derivation_eval_formula, map_sum, map_mul, eval_C, braid_vector, eval_polynomial_family, dotProduct]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem eval_weighted_derivation_expanded {N R : ℕ} (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (c : complex_vector_main_multivariable_approximation R) (P : MvPolynomial (Fin N) ℂ) (z : complex_vector_main_multivariable_approximation N) :
    eval z (weighted_derivation_weighted_derivation_and_ode_vanishing σ c P) = ∑ i, c i * eval z (∑ j, σ i j * pderiv j P) := by
  simp only [weighted_derivation_eval_formula, map_sum, map_mul, eval_C, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem hasDerivAt_eval_mvPolynomial {N : ℕ} {g : ℂ → complex_vector_main_multivariable_approximation N} {V : complex_vector_main_multivariable_approximation N} {t : ℂ} (hg : HasDerivAt g V t)
    (P : MvPolynomial (Fin N) ℂ) : HasDerivAt (fun s => eval (g s) P) (braid_vector P (g t) ⬝ᵥ V) t := by
  obtain ⟨L, hL, h_fderiv_dot⟩ := homogeneous_poly_analysis.mv_poly_eval_fderiv_is_dot_product P (g t)
  have h := hL.hasFDerivAt.comp_hasDerivAt t hg
  rw [h_fderiv_dot] at h
  exact h

private theorem iterated_deriv_weighted_derivation {N R : ℕ} (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : complex_vector_main_multivariable_approximation R)
    {g : ℂ → complex_vector_main_multivariable_approximation N} {U : Set ℂ} (hU : IsOpen U) (hg : ∀ t ∈ U, HasDerivAt g (eval_polynomial_family σ (g t) c) t)
    (k : ℕ) : ∀ (P : MvPolynomial (Fin N) ℂ), ∀ t ∈ U,
      iteratedDeriv k (fun s => eval (g s) P) t = eval (g t) ((weighted_derivation_weighted_derivation_and_ode_vanishing σ c)^[k] P) := by
  induction k with
  | zero => intro P t _; simp
  | succ k ih =>
    intro P t ht
    rw [iteratedDeriv_succ', Function.iterate_succ_apply, ← ih (weighted_derivation_weighted_derivation_and_ode_vanishing σ c P) t ht]
    apply Filter.EventuallyEq.iteratedDeriv_eq
    filter_upwards [hU.mem_nhds ht] with s hs
    rw [(hasDerivAt_eval_mvPolynomial (hg s hs) P).deriv, eval_weighted_derivation_dot_product]

private theorem vanishing_on_ball_via_iterated_derivatives {N R : ℕ} (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : complex_vector_main_multivariable_approximation R)
    {g : ℂ → complex_vector_main_multivariable_approximation N} (hg : ∀ t ∈ ball (0 : ℂ) 3, HasDerivAt g (eval_polynomial_family σ (g t) c) t)
    (P : MvPolynomial (Fin N) ℂ) {a b : ℂ} {r : ℝ} (hsub : ball a r ⊆ ball 0 3) (hb : b ∈ ball a r)
    (h : ∀ k, eval (g a) ((weighted_derivation_weighted_derivation_and_ode_vanishing σ c)^[k] P) = 0) : eval (g b) P = 0 := by
  have ha : a ∈ ball (0 : ℂ) 3 := hsub (mem_ball_self (pos_of_mem_ball hb))
  have hd : DifferentiableOn ℂ (fun s => eval (g s) P) (ball a r) := fun s hs =>
    (hasDerivAt_eval_mvPolynomial (hg s (hsub hs)) P).differentiableAt.differentiableWithinAt
  rw [← Complex.taylorSeries_eq_on_ball' hb hd]
  simp [iterated_deriv_weighted_derivation σ c isOpen_ball hg _ P a ha, h]

private theorem directional_derivative_vanishes_on_cone (hC : homogeneous_fiber_properties) {N n : ℕ} (C : Cone N n) {P : MvPolynomial (Fin N) ℂ}
    (hP : ∀ z ∈ C.matrix_factorization_consequence, eval z P = 0) {z : complex_vector_main_multivariable_approximation N} (hz : z ∈ C.matrix_factorization_consequence) {V : complex_vector_main_multivariable_approximation N} (hV : C.busemann_retraction_structure z V) :
    braid_vector P z ⬝ᵥ V = 0 := by
  obtain ⟨homogeneous_scaling_identity, ⟨V₀, hframe⟩, h_deformation, embed_extended_into_augmented, -⟩ := (hC N n C).2.2 z hz
  obtain ⟨L, hL, h_fderiv_dot⟩ := homogeneous_poly_analysis.mv_poly_eval_fderiv_is_dot_product P z
  obtain ⟨χ, hχ, h_sum_eq_6, aeval_homogeneous_scaling_independence_valuation⟩ := embed_extended_into_augmented V₀ hframe
  have h_embed_exists : χ 0 = z := by simpa [analytic_jacobian_extension] using congrFun h_sum_eq_6 0
  have existence_of_differentiable_determinant_function : ∀ a, L ((Fin.cons z V₀ : Fin (n + 1) → complex_vector_main_multivariable_approximation N) a) = 0 := by
    intro a
    refine Fin.cases ?_ (fun j => ?_) a
    · have h1 : HasDerivAt (fun s : ℂ => s • z) z 1 := by
        simpa using (hasDerivAt_id (1 : ℂ)).smul_const z
      have hd : HasDerivAt (fun s : ℂ => eval (s • z) P) (L z) 1 :=
        hL.hasFDerivAt.comp_hasDerivAt_of_eq (1 : ℂ) h1 (by simp)
      have house_zero_eq_zero_house_function_and_theta_polynomials : (fun s : ℂ => eval (s • z) P) =ᶠ[𝓝 1] fun _ => 0 := by
        filter_upwards [eventually_ne_nhds one_ne_zero] with s hs
        exact hP _ (homogeneous_scaling_identity s hs).1
      simpa using hd.unique ((hasDerivAt_const (1 : ℂ) (0 : ℂ)).congr_of_eventuallyEq house_zero_eq_zero_house_function_and_theta_polynomials)
    · have hj : fderiv ℂ χ 0 (pigeonhole_large_coordinate j) = V₀ j := by simpa [analytic_jacobian_extension] using congrFun h_sum_eq_6 j.succ
      have h1 : HasDerivAt (fun s : ℂ => s • (pigeonhole_large_coordinate j : complex_vector_main_multivariable_approximation n)) (pigeonhole_large_coordinate j) 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).smul_const (pigeonhole_large_coordinate j : complex_vector_main_multivariable_approximation n)
      have h2 : HasDerivAt (fun s : ℂ => χ (s • pigeonhole_large_coordinate j)) (fderiv ℂ χ 0 (pigeonhole_large_coordinate j)) 0 :=
        hχ.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) h1 (by simp)
      have hd : HasDerivAt (fun s : ℂ => eval (χ (s    • pigeonhole_large_coordinate j)) P) (L (fderiv ℂ χ 0 (pigeonhole_large_coordinate j))) 0 :=
        hL.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ)   h2 (by simp [h_embed_exists])
      have ht : Tendsto (fun s : ℂ => s • (pigeonhole_large_coordinate j : complex_vector_main_multivariable_approximation n)) (𝓝 0) (𝓝 0) := by
        have hc : Continuous fun s : ℂ => s • (pigeonhole_large_coordinate j : complex_vector_main_multivariable_approximation n) := continuous_id.smul continuous_const
        simpa using hc.tendsto 0
      have house_zero_eq_zero_house_function_and_theta_polynomials : (fun s : ℂ => eval (χ (s • pigeonhole_large_coordinate j)) P) =ᶠ[𝓝 0] fun _ => 0 := by
        filter_upwards [ht.eventually aeval_homogeneous_scaling_independence_valuation] with s hs
        exact hP _ hs.1
      have := hd.unique ((hasDerivAt_const (0 : ℂ) (0  : ℂ)).congr_of_eventuallyEq house_zero_eq_zero_house_function_and_theta_polynomials)
      simpa [hj] using this
  have hle : Submodule.span ℂ (Set.range (Fin.cons z V₀ : Fin (n + 1) → complex_vector_main_multivariable_approximation N)) ≤
      LinearMap.ker (L : complex_vector_main_multivariable_approximation N →ₗ[ℂ] ℂ) := by
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    exact existence_of_differentiable_determinant_function a
  rw [← h_fderiv_dot]
  exact hle (h_deformation _ hframe V hV)

private theorem pair_operator_preserves_vanishing (hC : homogeneous_fiber_properties) {N n : ℕ} (C : Pair N n) (c : complex_vector_main_multivariable_approximation C.R)
    {P : MvPolynomial (Fin N) ℂ} (hP : ∀ z ∈ C.matrix_factorization_consequence, eval z P = 0) :
    ∀ z ∈ C.matrix_factorization_consequence, eval z (weighted_derivation_weighted_derivation_and_ode_vanishing C.field c P) = 0 := fun z hz => by
  rw [eval_weighted_derivation_dot_product]
  exact directional_derivative_vanishes_on_cone hC C.toCone hP hz ((C.fibre z hz).1 c)

private theorem pair_operator_iterate_preserves_vanishing (hC : homogeneous_fiber_properties) {N n : ℕ} (C : Pair N n) (c : complex_vector_main_multivariable_approximation C.R) (k : ℕ) :
    ∀ {P : MvPolynomial (Fin N) ℂ}, (∀ z ∈ C.matrix_factorization_consequence, eval z P = 0) →
      ∀ z ∈ C.matrix_factorization_consequence, eval z ((weighted_derivation_weighted_derivation_and_ode_vanishing C.field c)^[k] P) = 0 := by
  induction k with
  | zero => intro P hP; simpa using hP
  | succ k ih =>
    intro P hP
    rw [Function.iterate_succ_apply]
    exact ih (pair_operator_preserves_vanishing hC C c hP)

theorem ode_solution_stays_in_pair_variety (hC : homogeneous_fiber_properties) {N n : ℕ} (C : Pair N n) (c : complex_vector_main_multivariable_approximation C.R) (g : ℂ → complex_vector_main_multivariable_approximation N)
    (hg : ∀ t ∈ Metric.ball (0 : ℂ) 3, HasDerivAt g (eval_polynomial_family C.field (g t) c) t) (h0 : g 0 ∈ C.matrix_factorization_consequence) :
    g 1 ∈ insert 0 C.matrix_factorization_consequence := by
  by_cases h1 : g 1 = 0
  · exact Set.mem_insert_iff.mpr (Or.inl h1)
  refine Set.mem_insert_iff.mpr (Or.inr ⟨h1, fun j => ?_⟩)
  have hmem : (1 : ℂ) ∈ ball (0 : ℂ) 3 := by rw [mem_ball, dist_zero_right, norm_one]; norm_num
  exact vanishing_on_ball_via_iterated_derivatives C.field c hg _ subset_rfl hmem fun k =>
    pair_operator_iterate_preserves_vanishing hC C c k (fun z hz => hz.2 j) _ h0

private def pair_modulo_ideal_set {N n : ℕ} (C : Pair N n) : Set (MvPolynomial (Fin N) ℂ) :=
  {P | ∃ Q ∈ Ideal.span (Set.range C.iterated_boundary_list), ∀ z ∈ C.matrix_factorization_consequence, eval z P = eval z Q}

private theorem ideal_element_in_modulo_set {N n : ℕ} {C : Pair N n} {Q : MvPolynomial (Fin N) ℂ}
    (hQ : Q ∈ Ideal.span (Set.range C.iterated_boundary_list)) : Q ∈ pair_modulo_ideal_set C :=
  ⟨Q, hQ, fun _ _ => rfl⟩

private theorem modulo_set_closed_under_agreement {N n : ℕ} {C : Pair N n} {P P' : MvPolynomial (Fin N) ℂ}
    (hP : P ∈ pair_modulo_ideal_set C) (h : ∀ z ∈ C.matrix_factorization_consequence, eval z P' = eval z P) : P' ∈ pair_modulo_ideal_set C := by
  obtain ⟨Q, hQ, hPQ⟩ := hP
  exact ⟨Q, hQ, fun z hz => (h z hz).trans (hPQ z hz)⟩

private theorem modulo_set_closed_under_addition {N n : ℕ} {C : Pair N n} {P P' : MvPolynomial (Fin N) ℂ}
    (hP : P ∈ pair_modulo_ideal_set C) (hP' : P' ∈ pair_modulo_ideal_set C) : P + P' ∈ pair_modulo_ideal_set C := by
  obtain ⟨Q, hQ, hPQ⟩ := hP
  obtain ⟨Q', hQ', hPQ'⟩ := hP'
  exact ⟨Q + Q', add_mem hQ hQ', fun z hz => by simp [hPQ z hz, hPQ' z hz]⟩

private theorem modulo_set_closed_under_multiplication {N n : ℕ} {C : Pair N n} (A : MvPolynomial (Fin N) ℂ)
    {P : MvPolynomial (Fin N) ℂ} (hP : P ∈ pair_modulo_ideal_set C) : A * P ∈ pair_modulo_ideal_set C := by
  obtain ⟨Q, hQ, hPQ⟩ := hP
  exact ⟨A * Q, Ideal.mul_mem_left _ A hQ, fun z hz => by simp [hPQ z hz]⟩

private theorem generator_image_in_modulo_set {N n : ℕ} (C : Pair N n) (c : complex_vector_main_multivariable_approximation C.R) (l : Fin C.s) :
    weighted_derivation_weighted_derivation_and_ode_vanishing C.field c (C.iterated_boundary_list l) ∈ pair_modulo_ideal_set C := by
  choose A hA using fun i => C.lift_preserves i l
  refine modulo_set_closed_under_agreement (P := ∑ i, MvPolynomial.C (c i) * ∑ l', A i l' * C.iterated_boundary_list l')
    (ideal_element_in_modulo_set (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _
      (Ideal.sum_mem _ fun l' _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨l', rfl⟩)))) fun z hz => ?_
  rw [eval_weighted_derivation_expanded, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hA i z hz, map_mul, eval_C]

private theorem ideal_image_in_modulo_set {N n : ℕ} (C : Pair N n) (c : complex_vector_main_multivariable_approximation C.R)
    {Q : MvPolynomial (Fin N) ℂ} (hQ : Q ∈ Ideal.span (Set.range C.iterated_boundary_list)) :
    weighted_derivation_weighted_derivation_and_ode_vanishing C.field c Q ∈ pair_modulo_ideal_set C := by
  induction hQ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    exact generator_image_in_modulo_set C c l
  | zero => simpa using ideal_element_in_modulo_set (Ideal.zero_mem _)
  | add x y _ _ hx hy => simpa using modulo_set_closed_under_addition hx hy
  | smul a x hx ih =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact modulo_set_closed_under_addition (modulo_set_closed_under_multiplication a ih)
      (ideal_element_in_modulo_set (Ideal.mul_mem_right _ _ hx))

private theorem field_operator_preserves_modulo_set {N n : ℕ} (hC : homogeneous_fiber_properties) (C : Pair N n) (c : complex_vector_main_multivariable_approximation C.R)
    {P : MvPolynomial (Fin N) ℂ} (hP : P ∈ pair_modulo_ideal_set C) : weighted_derivation_weighted_derivation_and_ode_vanishing C.field c P ∈ pair_modulo_ideal_set C := by
  obtain ⟨Q, hQ, hPQ⟩ := hP
  have hsplit : weighted_derivation_weighted_derivation_and_ode_vanishing C.field c P = weighted_derivation_weighted_derivation_and_ode_vanishing C.field c (P - Q) + weighted_derivation_weighted_derivation_and_ode_vanishing C.field c Q := by
    rw [← map_add, sub_add_cancel]
  rw [hsplit]
  refine modulo_set_closed_under_addition (modulo_set_closed_under_agreement (ideal_element_in_modulo_set (Ideal.zero_mem _))
    fun z hz => ?_) (ideal_image_in_modulo_set C c hQ)
  rw [pair_operator_preserves_vanishing hC C c (fun w hw => by simp [hPQ w hw]) z hz, map_zero]

private theorem ideal_element_vanishes_on_common_zeros {N n : ℕ} {C : Pair N n} {Q : MvPolynomial (Fin N) ℂ}
    (hQ : Q ∈ Ideal.span (Set.range C.iterated_boundary_list)) {z : complex_vector_main_multivariable_approximation N} (hz : ∀ l, eval z (C.iterated_boundary_list l) = 0) : eval z Q = 0 := by
  have hle : Ideal.span (Set.range C.iterated_boundary_list) ≤ RingHom.ker (eval z) := by
    rw [Ideal.span_le]
    rintro _ ⟨l, rfl⟩
    exact hz l
  exact hle hQ

theorem ode_solution_stays_in_pair_zero_set (hC : homogeneous_fiber_properties) {N n : ℕ} (C : Pair N n) (c : complex_vector_main_multivariable_approximation C.R) (g : ℂ → complex_vector_main_multivariable_approximation N)
    (hg : ∀ t ∈ Metric.ball (0 : ℂ) 3, HasDerivAt g (eval_polynomial_family C.field (g t) c) t) (h0 : g 0 ∈ C.nondegenerate_locus) :
    g 1 ∈ insert 0 C.nondegenerate_locus := by
  rcases Set.mem_insert_iff.mp (ode_solution_stays_in_pair_variety hC C c g hg h0.1) with h1 | h1
  · exact Set.mem_insert_iff.mpr (Or.inl h1)
  refine Set.mem_insert_iff.mpr (Or.inr ⟨h1, ?_⟩)
  by_contra hb
  simp only [not_exists, ne_eq, not_not] at hb
  obtain ⟨l, hl⟩ := h0.2
  apply hl
  have hsub : ball (1 : ℂ) 2 ⊆ ball 0 3 := by
    intro t ht
    rw [mem_ball, dist_eq_norm] at ht
    rw [mem_ball, dist_zero_right]
    have := norm_sub_norm_le t 1
    rw [norm_one] at this
    linarith
  have hmem : (0 : ℂ) ∈ ball (1 : ℂ) 2 := by rw [mem_ball, dist_comm, dist_zero_right, norm_one]; norm_num
  have tower_growth_result : ∀ k, (weighted_derivation_weighted_derivation_and_ode_vanishing C.field c)^[k] (C.iterated_boundary_list l) ∈ pair_modulo_ideal_set C := by
    intro k
    induction k with
    | zero => exact ideal_element_in_modulo_set (Ideal.subset_span ⟨l, rfl⟩)
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact field_operator_preserves_modulo_set hC C c ih
  refine vanishing_on_ball_via_iterated_derivatives C.field c hg (C.iterated_boundary_list l) hsub hmem fun k => ?_
  obtain ⟨Q, hQ, hPQ⟩ := tower_growth_result k
  rw [hPQ _ h1, ideal_element_vanishes_on_common_zeros hQ hb]

end bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain.weighted_derivation_and_ode_vanishing
