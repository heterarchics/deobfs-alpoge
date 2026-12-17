import Proofs.graded_ring_filtration

open scoped BigOperators
noncomputable section

namespace multivariate_polynomial_homogeneous.witt_vector_filtered_ring

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section expansion
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι κ : Type}

private theorem witt_vector_eval_map_commutes {α S S' : Type} [CommRing S] [Algebra K S] [CommRing S']
    [Algebra K S'] (φ : S →+* S') (hφ : ∀ a : K, φ (algebraMap K S a) = algebraMap K S' a)
    (x : α → WittVector p S) (P : MvPolynomial α (WittVector p K)) :
    WittVector.map φ (number_field_height_closure.witt_eval_hom_number_field_height_closure p K x P) = number_field_height_closure.witt_eval_hom_number_field_height_closure p K
        (fun a => WittVector.map φ (x a)) P := by
  have e : (WittVector.map φ).comp (number_field_height_closure.witt_eval_hom_number_field_height_closure p K x) =
      number_field_height_closure.witt_eval_hom_number_field_height_closure p K (fun a => WittVector.map φ (x a)) := by
    refine MvPolynomial.ringHom_ext (fun w => ?_) fun i => ?_
    · ext j
      simp [number_field_height_closure.witt_eval_hom_number_field_height_closure, WittVector.map_coeff, hφ]
    · simp [number_field_height_closure.witt_eval_hom_number_field_height_closure]
  exact RingHom.congr_fun e P

private theorem witt_vector_eval_truncation_congruence {α S : Type} [CommRing S] [Algebra K S]
    {x x' : α → WittVector p S} {N : ℕ}
    (h : ∀ a, WittVector.truncate N (x a) = WittVector.truncate N (x' a))
    (P : MvPolynomial α (WittVector p K)) {j : ℕ} (hj : j < N) :
    (number_field_height_closure.witt_eval_hom_number_field_height_closure p K x P).coeff j = (number_field_height_closure.witt_eval_hom_number_field_height_closure p K x' P).coeff j := by
  have e : (WittVector.truncate N).comp (number_field_height_closure.witt_eval_hom_number_field_height_closure p K x) =
      (WittVector.truncate N).comp (number_field_height_closure.witt_eval_hom_number_field_height_closure p K x') :=
    MvPolynomial.ringHom_ext
        (fun w => by simp [number_field_height_closure.witt_eval_hom_number_field_height_closure]) fun i => by simpa [number_field_height_closure.witt_eval_hom_number_field_height_closure] using h i
  exact variable_filtration_witt_coefficient.witt_truncate_eq_iff.1 (RingHom.congr_fun e P) j hj

variable (p K n ι) in
private def teichmuller_lift_composed_with_C : witt_vector_family p ι (computable_with_exp_bound (number_field_height_closure.witt_polynomial_ring K n ι) fun _ : ι => n) :=
  witt_vector_family.map (C : number_field_height_closure.witt_polynomial_ring K n ι →+* computable_with_exp_bound (number_field_height_closure.witt_polynomial_ring K n ι)
      fun _ : ι => n) (teichm_ller_lift p (fun _ : ι => n) K)

variable (p K n ι) in
private def teichmuller_plus_frobenius : witt_vector_family p ι (computable_with_exp_bound (number_field_height_closure.witt_polynomial_ring K n ι) fun _ : ι => n) :=
  teichmuller_lift_composed_with_C p K n ι + teichm_ller_lift p (fun _ : ι => n) (number_field_height_closure.witt_polynomial_ring K n ι)

private theorem coeff_of_teichmuller_plus_frobenius_eval (P : MvPolynomial ι (WittVector p K)) {j : ℕ} (hj : j < n) :
    frobenius_composition p (fun _ : ι => n) K ((number_field_height_closure.witt_eval_hom_number_field_height_closure p K (teichm_ller_lift p (fun _ : ι => n) K) P).coeff j) =
      (number_field_height_closure.witt_eval_hom_number_field_height_closure p K (teichmuller_plus_frobenius p K n ι) P).coeff j := by
  change (WittVector.map (ev K (fun _ : ι => n) (teichmuller_plus_frobenius p K n ι) :
      number_field_height_closure.witt_polynomial_ring K n ι →+* computable_with_exp_bound (number_field_height_closure.witt_polynomial_ring K n ι)
          fun _ : ι => n) (number_field_height_closure.witt_eval_hom_number_field_height_closure p K (teichm_ller_lift p _ K) P)).coeff j = _
  rw [witt_vector_eval_map_commutes _ (fun a => by simp)]
  exact witt_vector_eval_truncation_congruence (fun l => truncate_map_ev_teichmuller (teichmuller_plus_frobenius p K n ι) l) P hj

private theorem teichmuller_lift_eval_as_map (P : MvPolynomial ι (WittVector p K)) :
    number_field_height_closure.witt_eval_hom_number_field_height_closure p K (teichmuller_lift_composed_with_C p K n ι) P =
      WittVector.map (C : number_field_height_closure.witt_polynomial_ring K n ι →+* computable_with_exp_bound (number_field_height_closure.witt_polynomial_ring K n ι)
          fun _ : ι => n)
        (number_field_height_closure.witt_eval_hom_number_field_height_closure p K (teichm_ller_lift p (fun _ : ι => n) K) P) :=
  (witt_vector_eval_map_commutes _ (fun a => (MvPolynomial.algebraMap_apply a).symm) _ P).symm

private theorem teichmuller_lift_coeff_zero_bounded {m : ℕ} (a : WittVector p (computable_with_exp_bound (number_field_height_closure.witt_polynomial_ring K n ι)
    fun _ : ι => n)) :
    valuation_weight_filtration.coeff_in_filter_scaled (filtration_from_threshold p K n ι) 0 m a := fun _ _ => filtration_threshold_coeff_char.2 fun J => filtration_submodule_top_mem <| by
  simpa using finsupp_nonneg_degree_nonneg (p := p) (ω := 1) (fun _ => zero_le_one) J

omit [Fact p.Prime] in
private theorem frobenius_coeff_bounded_witt_vector_filtered_ring {m : ℕ} (hm : m < n) (l : ι) :
    valuation_weight_filtration.coeff_in_filter_scaled (filtration_from_threshold p K n ι) 1 m (teichm_ller_lift p
        (fun _ : ι => n) (number_field_height_closure.witt_polynomial_ring K n ι) l) := fun j hj => by
  classical
  refine filtration_threshold_coeff_char.2 fun J => ?_
  rw [variable_filtration_witt_coefficient.artin_schreier_polynomial_coeff (dep := fun _ : ι => n) (hj.trans_lt hm), coeff_X]
  split_ifs with h
  · refine filtration_submodule_top_mem ?_
    rw [← h, norm_of_single, valuation_eq_scaled_ratio]
    simp [variable_filtration_witt_coefficient.mk_variable]
  · exact zero_mem _

private theorem algebra_map_in_f_zero (a : K) :
    algebraMap K (computable_with_exp_bound (number_field_height_closure.witt_polynomial_ring K n ι) fun _ : ι => n) a ∈ (filtration_from_shifted_ideals p K n ι).F 0 :=
  filtration_shifted_coeff_char.2 fun J => by
    classical
    rw [MvPolynomial.algebraMap_apply, coeff_C]
    split_ifs with h
    · rw [← h, valuation_of_zero_valuation_filtration_graded_ring, MvPolynomial.algebraMap_eq]; exact constant_in_valuation_filter a (by simp)
    · exact zero_mem _

private theorem teichmuller_lift_coeff_bounded_in_ideal {m : ℕ} (hm : m < n) (l : ι) :
    valuation_weight_filtration.coeff_in_filter_scaled (filtration_from_shifted_ideals p K n ι) 1 m (teichmuller_lift_composed_with_C p K n ι l) := fun j hj => by
  classical
  refine filtration_shifted_coeff_char.2 fun J => ?_
  simp only [teichmuller_lift_composed_with_C, witt_vector_family.map, WittVector.map_coeff,
    variable_filtration_witt_coefficient.artin_schreier_polynomial_coeff (dep := fun _ : ι => n) (hj.trans_lt hm), coeff_C]
  split_ifs with h
  · rw [← h, valuation_of_zero_valuation_filtration_graded_ring, sub_zero]
    exact monomial_in_weighted_set_height_and_lattice_definitions _ (le_of_eq (by rw [valuation_eq_scaled_ratio]; simp [variable_filtration_witt_coefficient.mk_variable]))
  · exact zero_mem _

private theorem frobenius_coeff_bounded_in_ideal {m : ℕ} (hm : m < n) (l : ι) :
    valuation_weight_filtration.coeff_in_filter_scaled (filtration_from_shifted_ideals p K n ι) 1 m (teichm_ller_lift p
        (fun _ : ι => n) (number_field_height_closure.witt_polynomial_ring K n ι) l) := fun j hj => by
  classical
  refine filtration_shifted_coeff_char.2 fun J => ?_
  rw [variable_filtration_witt_coefficient.artin_schreier_polynomial_coeff (dep := fun _ : ι => n) (hj.trans_lt hm), coeff_X]
  split_ifs with h
  · rw [← h, norm_of_single, valuation_eq_scaled_ratio]
    exact one_in_filtered_module_at_zero (by simp [variable_filtration_witt_coefficient.mk_variable])
  · exact zero_mem _

private theorem witt_poly_eval_congruence {m : ℕ} {z : ι → WittVector p (computable_with_exp_bound (number_field_height_closure.witt_polynomial_ring K n ι)
    fun _ : ι => n)}
    (hz : ∀ l, valuation_weight_filtration.coeff_in_filter_scaled (filtration_from_shifted_ideals p K n ι) 1 m (z l)) (c : ℕ) (P : MvPolynomial ι (WittVector p K))
    (hP : P.totalDegree ≤ c) : valuation_weight_filtration.coeff_in_filter_scaled (filtration_from_shifted_ideals p K n ι) c m (number_field_height_closure.witt_eval_hom_number_field_height_closure p K z P) := by
  classical
  rw [P.as_sum, map_sum]
  refine valuation_weight_filtration.coeff_in_filter_scaled.finsum_x fun a ha => ?_
  rw [number_field_height_closure.witt_eval_hom_number_field_height_closure, eval₂Hom_monomial]
  have h1 : valuation_weight_filtration.coeff_in_filter_scaled (filtration_from_shifted_ideals p K n ι) 0 m (WittVector.map (algebraMap K _) (P.coeff a)) :=
    valuation_weight_filtration.coeff_in_filter_scaled.card_le_pow_self (fun w => algebra_map_in_f_zero w) (P.coeff a)
  have h2 := frobenius_product (m := m) a.support z (fun l => a l) (γ := 1) fun l _ => hz l
  refine (h1.mul h2).mono filtration_shifted_monotone ?_
  have : ((∑ l ∈ a.support, a l : ℕ) : ℤ) ≤ c := by exact_mod_cast (le_totalDegree ha).trans hP
  linarith

private theorem witt_polynomial_evaluation_difference_congruence {m : ℕ} (hm : m < n) (P : MvPolynomial ι (WittVector p K)) :
    valuation_weight_filtration.coeff_in_filter_scaled (filtration_from_threshold p K n ι) 1 m
      (number_field_height_closure.witt_eval_hom_number_field_height_closure p K (teichmuller_plus_frobenius p K n ι) P - number_field_height_closure.witt_eval_hom_number_field_height_closure p K (teichmuller_lift_composed_with_C p K n ι)
          P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [number_field_height_closure.witt_eval_hom_number_field_height_closure, eval₂Hom_C, sub_self]; exact valuation_weight_filtration.coeff_in_filter_scaled.zero_2
  | add P Q hP hQ => rw [map_add, map_add, add_sub_add_comm]; exact hP.add hQ
  | mul_X P l hP =>
    have e : number_field_height_closure.witt_eval_hom_number_field_height_closure p K (teichmuller_plus_frobenius p K n ι) (P * X l) -
          number_field_height_closure.witt_eval_hom_number_field_height_closure p K (teichmuller_lift_composed_with_C p K n ι) (P * X l) =
        number_field_height_closure.witt_eval_hom_number_field_height_closure p K (teichmuller_plus_frobenius p K n ι) P * teichm_ller_lift p
            (fun _ : ι => n) (number_field_height_closure.witt_polynomial_ring K n ι) l +
          (number_field_height_closure.witt_eval_hom_number_field_height_closure p K (teichmuller_plus_frobenius p K n ι) P - number_field_height_closure.witt_eval_hom_number_field_height_closure p K (teichmuller_lift_composed_with_C p K n
              ι) P) *
            teichmuller_lift_composed_with_C p K n ι l := by
      simp only [map_mul, number_field_height_closure.witt_eval_hom_number_field_height_closure, eval₂Hom_X', teichmuller_plus_frobenius, Pi.add_apply]
      ring
    rw [e]
    exact (((teichmuller_lift_coeff_zero_bounded _).mul (frobenius_coeff_bounded_witt_vector_filtered_ring hm l)).approx_eq_gamma (zero_add 1)).add
      ((hP.mul (teichmuller_lift_coeff_zero_bounded _)).approx_eq_gamma (add_zero 1))

private theorem coeff_in_interval_from_power_ratio {r : witt_vector_family p κ (number_field_height_closure.witt_polynomial_ring K n ι)} (i : κ) {j : ℕ} (hj :
    j < n)
    {lo hi e : ℝ} (hl : lo ≤ (p : ℝ) ^ j * p_pow_ratio p n) (hh : (p : ℝ) ^ j * p_pow_ratio p n ≤ hi)
    (he : 0 ≤ e) : (r i).coeff j ∈ mixed_filtration_submodule_witt_vector_filtered_ring K r lo hi e := by
  have h1 : (r i).coeff j ∈ (weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ => n) K 1 lo ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ => n) K 1 hi).map
      (ev K (fun _ : κ => n) r).toLinearMap :=
    Submodule.mem_map.2 ⟨X (variable_filtration_witt_coefficient.mk_variable i j hj), Submodule.mem_inf.2
      ⟨ge_val_implies_mem_lower_level_set _ (by rwa [valuation_eq_scaled_ratio]), monomial_in_weighted_set_height_and_lattice_definitions _ (by rwa [valuation_eq_scaled_ratio])⟩, ev_witt_X_is_coeff r _⟩
  have h := Submodule.mul_mem_mul h1
    (one_in_filtered_module_at_zero (p := p) (dep := fun _ : ι => n) (K := K) (ω := 1) he)
  rwa [mul_one] at h

private theorem coeff_constant_in_finite_set {r : witt_vector_family p κ (number_field_height_closure.witt_polynomial_ring K n ι)} {c : ℝ} (hc : 0 ≤ c)
    (i : κ) {j : ℕ}
    (hj : j < n) :
    (C ((r i).coeff j) : computable_with_exp_bound (number_field_height_closure.witt_polynomial_ring K n ι)
        fun _ : ι => n) ∈ (height_constrained_poly_filter K r c).F ((p : ℤ) ^ j) :=
  mem_height_constrained_filter_iff.2 fun J => by
    classical
    rw [coeff_C]
    split_ifs with h
    · rw [← h, valuation_of_zero_valuation_filtration_graded_ring, sub_zero, sub_zero]
      exact coeff_in_interval_from_power_ratio i hj (by push_cast; rfl) (by push_cast; rfl)
        (mul_nonneg hc (mul_nonneg (by positivity) p_pow_ratio_nonneg))
    · exact zero_mem _

variable (F : κ → MvPolynomial ι (WittVector p K)) (c : ℕ)

private theorem coeff_of_poly_eval_in_finite_set (hF : ∀ i, (F i).totalDegree ≤ c) (i : κ) {j : ℕ}
    (hj : j < n) :
    frobenius_composition p (fun _ : ι => n) K ((number_field_height_closure.witt_eval_hom_number_field_height_closure p K (teichm_ller_lift p (fun _ : ι => n) K) (F i)).coeff j) ∈
      (height_constrained_poly_filter K
          (fun i => number_field_height_closure.witt_eval_hom_number_field_height_closure p K (teichm_ller_lift p (fun _ : ι => n) K) (F i)) c).F
        ((p : ℤ) ^ j) := by
  have hm : n - 1 < n := by omega
  set G := number_field_height_closure.witt_eval_hom_number_field_height_closure p K (teichmuller_plus_frobenius p K n ι) (F i) - number_field_height_closure.witt_eval_hom_number_field_height_closure p K (teichmuller_lift_composed_with_C p
      K n ι) (F i)
  have hT : valuation_weight_filtration.coeff_in_filter_scaled (filtration_from_shifted_ideals p K n ι) c (n - 1) G := by
    simp only [G, sub_eq_add_neg]
    exact (witt_poly_eval_congruence (fun l => (teichmuller_lift_coeff_bounded_in_ideal hm l).add (frobenius_coeff_bounded_in_ideal hm l))
      c _ (hF i)).add (witt_poly_eval_congruence (teichmuller_lift_coeff_bounded_in_ideal hm) c _ (hF i)).tag_negate
  have hG : valuation_weight_filtration.coeff_in_filter_scaled (height_constrained_poly_filter K
      (fun i => number_field_height_closure.witt_eval_hom_number_field_height_closure p K (teichm_ller_lift p (fun _ : ι => n) K) (F i)) c) 1
      (n - 1) G := fun j' hj' =>
    height_constrained_filter_transfer (witt_polynomial_evaluation_difference_congruence hm (F i) j' hj') (hT j' hj') (by push_cast; ring) (by positivity)
  have hY : valuation_weight_filtration.coeff_in_filter_scaled (height_constrained_poly_filter K
      (fun i => number_field_height_closure.witt_eval_hom_number_field_height_closure p K (teichm_ller_lift p (fun _ : ι => n) K) (F i)) c) 1
      (n - 1) (number_field_height_closure.witt_eval_hom_number_field_height_closure p K (teichmuller_lift_composed_with_C p K n ι) (F i)) := fun j' hj' => by
    rw [teichmuller_lift_eval_as_map, WittVector.map_coeff, one_mul]
    exact coeff_constant_in_finite_set (Nat.cast_nonneg c) i (by omega)
  simpa [G, coeff_of_teichmuller_plus_frobenius_eval _ hj] using (hY.add hG) j (by omega)

private theorem monomial_eval_in_finite_set (hF : ∀ i, (F i).totalDegree ≤ c) (a : grid_index_type fun _ : κ => n) :
    frobenius_composition p (fun _ : ι => n) K (ev K (fun _ : κ => n)
                          (fun i => number_field_height_closure.witt_eval_hom_number_field_height_closure p K (teichm_ller_lift p (fun _ : ι => n) K) (F i)) (monomial a 1)) ∈
      (height_constrained_poly_filter K (fun i => number_field_height_closure.witt_eval_hom_number_field_height_closure p K (teichm_ller_lift p (fun _ : ι => n) K) (F i)) c).F
        (∑ v ∈ a.support, (a v : ℤ) * (p : ℤ) ^ v.1.2) := by
  rw [ev, aeval_monomial, map_one, one_mul, map_finsuppProd]
  simp only [map_pow]
  exact product_preserves_grading _ a.support _ (fun v => a v) _ fun v _ =>
    coeff_of_poly_eval_in_finite_set F c hF v.1.1 v.2

omit [Fact p.Prime] in
private theorem weighted_sum_finsupp_probability (a : grid_index_type fun _ : κ => n) :
    field_extension_degree p 1 a = ((∑ v ∈ a.support, (a v : ℤ) * (p : ℤ) ^ v.1.2 : ℤ) : ℝ) * p_pow_ratio p n := by
  rw [field_extension_degree, Finsupp.weight_apply, Finsupp.sum]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [valuation_eq_scaled_ratio]
  simp only [Pi.one_apply, one_mul, nsmul_eq_mul]
  ring

private theorem eval_times_ball_membership [Finite ι] (hF : ∀ i, (F i).totalDegree ≤ c) (k : ℕ)
    (t b : ℝ) (I : grid_index_type fun _ : ι => n) (a : grid_index_type fun _ : κ => n) (hypotheses_imply_all_satisfying : t ≤ field_extension_degree p 1 a)
    (hak : field_extension_degree p 1 a ≤ k) {B : number_field_height_closure.witt_polynomial_ring K n ι} (hB : B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p
        (fun _ : ι => n) K 1 b) :
    D p K I (ev K
        (fun _ : κ => n) (fun i => number_field_height_closure.witt_eval_hom_number_field_height_closure p K (teichm_ller_lift p (fun _ : ι => n) K) (F i))
        (monomial a 1) * B) ∈
      mixed_filtration_submodule_witt_vector_filtered_ring K (fun i => number_field_height_closure.witt_eval_hom_number_field_height_closure p K (teichm_ller_lift p (fun _ : ι => n) K) (F i)) (t - field_extension_degree p 1 I) k
        (b + c * k) := by
  classical
  have := Fintype.ofFinite ι
  rw [hasse_derivative_mul]
  refine sum_mem fun x hx => ?_
  have hx' : field_extension_degree p 1 x.1 + field_extension_degree p 1 x.2 = field_extension_degree p 1 I := by
    rw [← valuation_additive_valuation_filtration_graded_ring, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
  have h1 := mem_height_constrained_filter_iff.1 (monomial_eval_in_finite_set F c hF a) x.1
  rw [← weighted_sum_finsupp_probability] at h1
  have h3 := mixed_filtration_mul_ideal h1 (derivative_mem_valuation_set_graded_ideal_witt_constructions_2 x.2 hB)
  have hx1 : 0 ≤ field_extension_degree p 1 x.1 := finsupp_nonneg_degree_nonneg (ω := 1) (fun _ => zero_le_one) _
  have hx2 : 0 ≤ field_extension_degree p 1 x.2 := finsupp_nonneg_degree_nonneg (ω := 1) (fun _ => zero_le_one) _
  have h_pair_elim : (c : ℝ) * field_extension_degree p 1 a ≤ c * k := mul_le_mul_of_nonneg_left hak (Nat.cast_nonneg c)
  exact ghost_component_monotone (by linarith) hak (by linarith) h3

end expansion

theorem witt_vector_existence_for_char_p_field (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) :
    number_field_height_closure.differential_degree_bound p K n := by
  intro ι κ _ _ F c k t b I A hF hA
  classical
  refine Submodule.mul_induction_on hA (fun x hx y hy => ?_) fun x y hx hy => ?_
  · obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hx
    rw [Q.as_sum, map_sum, Finset.sum_mul, map_sum]
    refine sum_mem fun a ha => ?_
    have e : monomial a (Q.coeff a) = Q.coeff a • monomial a 1 := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [e, map_smul, smul_mul_assoc, map_smul]
    exact Submodule.smul_mem _ _ (eval_times_ball_membership F c hF k t b I a
      (mem_closed_superlevel_iff.1 (Submodule.mem_inf.1 hQ).1 a ha) (mem_closed_sublevel_iff.1 (Submodule.mem_inf.1 hQ).2 a ha) hy)
  · rw [map_add]; exact add_mem hx hy

end multivariate_polynomial_homogeneous.witt_vector_filtered_ring
