import Proofs.witt_verschiebung_truncation

noncomputable section
namespace bounded_height_framework.E.diophantine_approximation_main_5
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

variable {p : ℕ} [Fact p.Prime]

section holds

theorem witt_truncate_ev_congruence {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S] {n : ℕ}
    {z w : main_hypothesis_structure_valuation_geometric_conditions_2 p ι S} (h : ∀ l, WittVector.truncate n (z l) = WittVector.truncate n (w l))
    (P : computable_with_exp_bound K (fun _ : ι => n)) : ev K (fun _ : ι => n) z P = ev K (fun _ : ι => n) w P := by
  have hc : (fun v : tree_node_tree_pullback_submodule (fun _ : ι => n) => (z v.1.1).coeff v.1.2) = fun v => (w v.1.1).coeff v.1.2 := by
    funext v
    have := congrArg (TruncatedWittVector.coeff ⟨v.1.2, v.2⟩) (h v.1.1)
    simpa [WittVector.coeff_truncate] using this
  unfold ev
  rw [hc]

theorem ev_substitution_composition {ι ι' K : Type} [CommRing K] {dep : ι → ℕ} {h_dep : ι' → ℕ} (z : main_hypothesis_structure_valuation_geometric_conditions_2 p ι' K)
    (R : main_hypothesis_structure_valuation_geometric_conditions_2 p ι (computable_with_exp_bound K h_dep)) (P : computable_with_exp_bound K dep) :
    ev K h_dep z (ev K dep R P) = ev K dep (main_hypothesis_structure_valuation_geometric_conditions_2.map (ev K h_dep z).toRingHom R) P := by
  change (ev K h_dep z).comp (aeval fun v : tree_node_tree_pullback_submodule dep => (R v.1.1).coeff v.1.2) P = _
  rw [MvPolynomial.comp_aeval]
  simp only [ev, main_hypothesis_structure_valuation_geometric_conditions_2.map, WittVector.map_coeff]
  rfl

end holds

section scale
variable {ι φ : Type} {s : ℕ} {K : Type} [Field K]

def teichmuller_scaling (n k : ℕ) (τ : ι → ℝ) (c : K) (x : main_hypothesis_structure_valuation_geometric_conditions_2 p (index_type_v1 ι φ s) K) : main_hypothesis_structure_valuation_geometric_conditions_2 p (index_type_v1 ι φ s) K :=
  fun v => WittVector.teichmuller p (c⁻¹ ^ nat_weight_function n k τ v) * x v

theorem teichmuller_scaling_coeff (n k : ℕ) (τ : ι → ℝ) (c : K) (x : main_hypothesis_structure_valuation_geometric_conditions_2 p (index_type_v1 ι φ s) K) (v : index_type_v1 ι φ s) (j : ℕ) :
    (teichmuller_scaling n k τ c x v).coeff j = c⁻¹ ^ (nat_weight_function n k τ v * p ^ j) * (x v).coeff j := by
  rw [teichmuller_scaling, valuation_weight_filtration.teichmuller_times_witt_coeff, ← pow_mul]

theorem ev_monomial_scaling {n : ℕ} (k : ℕ) (τ : ι → ℝ) (c : K) (x : main_hypothesis_structure_valuation_geometric_conditions_2 p (index_type_v1 ι φ s) K)
    (b : grid_index_type (fun _ : index_type_v1 ι φ s => n)) (r : K) :
    ev K (fun _ : index_type_v1 ι φ s => n) (teichmuller_scaling n k τ c x) (monomial b r) =
      c⁻¹ ^ indicator_nonneg_real p n k τ b * ev K (fun _ : index_type_v1 ι φ s => n) x (monomial b r) := by
  simp only [ev, aeval_monomial, teichmuller_scaling_coeff, mul_pow, Finsupp.prod_mul]
  have hw : (b.prod fun v e => (c⁻¹ ^ (nat_weight_function n k τ v.1.1 * p ^ v.1.2)) ^ e) = c⁻¹ ^ indicator_nonneg_real p n k τ b := by
    simp only [indicator_nonneg_real, Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, smul_eq_mul, ← pow_mul,
      Finset.prod_pow_eq_pow_sum]
    congr 1
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [hw]
  ring

theorem weight_add_single_witt_vector_weight_filtration {n : ℕ} (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) (a : grid_index_type (fun _ : index_type_v1 ι φ s => n)) (m : ℕ) :
    indicator_nonneg_real p n k τ (a + Finsupp.single (t_pos n hn) m) = indicator_nonneg_real p n k τ a + m := by
  rw [indicator_nonneg_real, indicator_nonneg_real, map_add, Finsupp.weight_apply (f := Finsupp.single _ _), Finsupp.sum_single_index (by simp)]
  simp [t_pos, nat_weight_function, zero_label]

theorem ev_bounded_weight_scaling {n : ℕ} (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) (N : ℕ) (c : K) (x : main_hypothesis_structure_valuation_geometric_conditions_2 p (index_type_v1 ι φ s) K)
    (F : computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n)) (hF : ∀ a ∈ F.support, indicator_nonneg_real p n k τ a ≤ N) :
    ev K (fun _ : index_type_v1 ι φ s => n) (teichmuller_scaling n k τ c x) (matrix_step_filtration_foundations p K n k hn τ N F) =
      c⁻¹ ^ N * ev K (fun _ : index_type_v1 ι φ s => n) x (matrix_step_filtration_foundations p K n k hn τ N F) := by
  simp only [matrix_step_filtration_foundations, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [ev_monomial_scaling, weight_add_single_witt_vector_weight_filtration, Nat.add_sub_cancel' (hF a ha)]

theorem ev_unit_const_term_invariance {n : ℕ} (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) (N : ℕ) (x : main_hypothesis_structure_valuation_geometric_conditions_2 p (index_type_v1 ι φ s) K)
    (hx : (x zero_label).coeff 0 = 1) (F : computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n)) :
    ev K (fun _ : index_type_v1 ι φ s => n) x (matrix_step_filtration_foundations p K n k hn τ N F) = ev K (fun _ : index_type_v1 ι φ s => n) x F := by
  conv_rhs => rw [F.as_sum]
  simp only [matrix_step_filtration_foundations, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show monomial (a + Finsupp.single (t_pos n hn) (N - indicator_nonneg_real p n k τ a)) (F.coeff a) =
      monomial a (F.coeff a) * monomial (Finsupp.single (t_pos n hn) (N - indicator_nonneg_real p n k τ a)) 1 by
    rw [monomial_mul, mul_one], map_mul]
  have h1 : ev K (fun _ : index_type_v1 ι φ s => n) x (monomial (Finsupp.single (t_pos n hn) (N - indicator_nonneg_real p n k τ a)) (1 : K)) = 1 := by
    simp only [ev, aeval_monomial, map_one, one_mul]
    rw [Finsupp.prod_single_index (by simp)]
    show ((x zero_label).coeff 0) ^ (N - indicator_nonneg_real p n k τ a) = 1
    rw [hx, one_pow]
  rw [h1, mul_one]

theorem truncate_map_nilpotent [CharP K p] {n : ℕ} (x : main_hypothesis_structure_valuation_geometric_conditions_2 p (index_type_v1 ι φ s) K) (hx : (x zero_label).coeff 0 = 1) :
    1 + WittVector.truncate n (WittVector.map (ev K (fun _ : index_type_v1 ι φ s => n) x).toRingHom
        (witt_vector_indeterminate (ι := ι) (φ := φ) (s := s) p K n)) = WittVector.truncate n (x zero_label) ∧
      WittVector.truncate n (WittVector.map (ev K (fun _ : index_type_v1 ι φ s => n) x).toRingHom
        (witt_vector_indeterminate (ι := ι) (φ := φ) (s := s) p K n)) ^ n = 0 := by
  set y : WittVector p K := WittVector.mk p fun j => if j + 1 < n then (x zero_label).coeff (j + 1) else 0 with hy
  have hV : WittVector.map (ev K (fun _ : index_type_v1 ι φ s => n) x).toRingHom (witt_vector_indeterminate (ι := ι) (φ := φ) (s := s) p K n) =
      WittVector.verschiebung y := by
    ext j
    rw [WittVector.map_coeff]
    rcases j with _ | j
    · simp [witt_vector_indeterminate, WittVector.verschiebung_coeff_zero]
    · rw [WittVector.verschiebung_coeff_succ]
      by_cases h : j + 1 < n
      · simp only [witt_vector_indeterminate, hy, WittVector.coeff_mk, dif_pos (show 0 < j + 1 ∧ j + 1 < n from ⟨Nat.succ_pos j, h⟩),
          if_pos h]
        simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        exact aeval_X _ _
      · simp [witt_vector_indeterminate, hy, h]
  refine ⟨?_, ?_⟩
  · rw [hV, ← map_one (WittVector.truncate n), ← map_add]
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_add_of_disjoint]
    · rcases i with ⟨_ | i, hi⟩
      · simp [WittVector.verschiebung_coeff_zero, hx]
      · simp [WittVector.verschiebung_coeff_succ, hy, hi, WittVector.one_coeff_eq_of_pos]
    · intro j
      rcases j with _ | j
      · exact Or.inr (WittVector.verschiebung_coeff_zero _)
      · exact Or.inl (WittVector.one_coeff_eq_of_pos p K _ (Nat.succ_pos _))
  · rw [hV, ← map_pow, witt_vector_truncate_verschiebung_power_zero]

theorem invertibility_truncated_component [CharP K p] {n : ℕ} (k : ℕ) (τ : ι → ℝ) (x : main_hypothesis_structure_valuation_geometric_conditions_2 p (index_type_v1 ι φ s) K)
    (hx : (x zero_label).coeff 0 = 1) (l : ι) :
    ∃ b, WittVector.truncate n (WittVector.map (ev K (fun _ : index_type_v1 ι φ s => n) x).toRingHom
        (teichm_ller_lift p (fun _ : index_type_v1 ι φ s => n) K (Sum.inl l) * witt_frobenius_correction_poly (ι := ι) (φ := φ) (s := s) p K n (node_ceil_bound n k τ l))) =
      WittVector.truncate n (x (Sum.inl l)) * b ∧ WittVector.truncate n (x zero_label) ^ node_ceil_bound n k τ l * b = 1 := by
  obtain ⟨h1, hmn⟩ := truncate_map_nilpotent (n := n) x hx
  refine ⟨∑ i ∈ Finset.range n, (((-1 : ℤ) ^ i * ((node_ceil_bound n k τ l + i - 1).choose i : ℤ) : ℤ) :
      TruncatedWittVector p n K) * WittVector.truncate n (WittVector.map (ev K (fun _ : index_type_v1 ι φ s => n) x).toRingHom
        (witt_vector_indeterminate (ι := ι) (φ := φ) (s := s) p K n)) ^ i, ?_, ?_⟩
  · rw [map_mul, map_mul]
    congr 1
    · refine TruncatedWittVector.ext fun i => ?_
      simp only [WittVector.coeff_truncate, WittVector.map_coeff, teichm_ller_lift, WittVector.coeff_mk, dif_pos i.2]
      simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      erw [aeval_X]
    · simp only [witt_frobenius_correction_poly, map_sum, map_mul, map_intCast, map_pow]
  · rw [← h1]
    exact nilpotent_inverse_binomial_identity hmn _

end scale

section transfer
variable {ι φ : Type} {s : ℕ}

theorem weight_bound_by_prime_power_witt_vector_weight_filtration {n : ℕ} (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) (E : ℕ) (a : grid_index_type (fun _ : index_type_v1 ι φ s => n))
    (h : dual_vector_sum_formula p (real_weight_function_witt_vector_weight_filtration n k τ) a ≤ E) : indicator_nonneg_real p n k τ a ≤ p ^ (n - 1) * E := by
  have hom : ∀ t : index_type_v1 ι φ s, real_weight_function_witt_vector_weight_filtration n k τ t = (nat_weight_function n k τ t : ℝ) := by
    intro t
    rcases t with l | _ | _ <;> simp [real_weight_function_witt_vector_weight_filtration, nat_weight_function]
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have key : (indicator_nonneg_real p (m + 1) k τ a : ℝ) = (p : ℝ) ^ m * dual_vector_sum_formula p (real_weight_function_witt_vector_weight_filtration (m + 1) k τ) a := by
    simp only [indicator_nonneg_real, dual_vector_sum_formula, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul, Nat.cast_sum,
      Nat.cast_mul, Nat.cast_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hom, monomial_weight]
    field_simp
    ring
  have h' : (indicator_nonneg_real p (m + 1) k τ a : ℝ) ≤ ((p ^ m * E : ℕ) : ℝ) := by
    rw [key]
    push_cast
    exact mul_le_mul_of_nonneg_left h (by positivity)
  simpa using (by exact_mod_cast h' : indicator_nonneg_real p (m + 1) k τ a ≤ p ^ m * E)


theorem contrapositive_vanishing_witt_vector : contrapositive_vanishing := by
  intro ι φ _ _ n s k hn J z u τ q p _ _ E P hP z' hrep house_zero_eq_zero_house_function_and_theta_polynomials
  have ht : (q : ℤ) ^ log_scaled_ceil_bound n k q J * z' zero_label ≡ 1 [ZMOD (p : ℤ) ^ n] := hrep zero_label
  have hl : ∀ l, (q : ℤ) ^ (log_scaled_ceil_bound n k q J * node_ceil_bound n k τ l) * z' (Sum.inl l) ≡ z l [ZMOD (p : ℤ) ^ n] :=
    fun l => hrep (Sum.inl l)
  set c : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p := ((z' zero_label : ℤ) : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) with h_c_def_4
  have hc : c ≠ 0 := by
    intro h0
    have hpz : (p : ℤ) ∣ z' zero_label := (CharP.intCast_eq_zero_iff (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p _).mp h0
    have h1 : (p : ℤ) ∣ 1 - (q : ℤ) ^ log_scaled_ceil_bound n k q J * z' zero_label :=
      (dvd_pow_self (p : ℤ) hn.ne').trans (Int.modEq_iff_dvd.mp ht)
    have h2 : (p : ℤ) ∣ 1 := by
      have := dvd_add h1 (dvd_mul_of_dvd_right hpz ((q : ℤ) ^ log_scaled_ceil_bound n k q J))
      simpa using this
    have h3 : (p : ℤ) = 1 := Int.eq_one_of_dvd_one (by positivity) h2
    exact (Fact.out : p.Prime).one_lt.ne' (by exact_mod_cast h3)
  set x : main_hypothesis_structure_valuation_geometric_conditions_2 p (index_type_v1 ι φ s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) := int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) z' with h_x_def
  have hx0 : (x zero_label).coeff 0 = c := by
    have h := map_intCast (WittVector.constantCoeff (p := p) (R := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (z' zero_label)
    simp only [h_x_def, int_to_witt_vector, h_c_def_4]
    exact h
  set x' := teichmuller_scaling n k τ c x with x_prime_def
  have hx' : (x' zero_label).coeff 0 = 1 := by
    rw [x_prime_def, teichmuller_scaling_coeff, hx0]
    simp [nat_weight_function, zero_label, hc]
  have hF : ∀ a ∈ (witt_algebra_map (s := s) (φ := φ) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ P).support, indicator_nonneg_real p n k τ a ≤ p ^ (n - 1) * E :=
    fun a ha => weight_bound_by_prime_power_witt_vector_weight_filtration hn k τ E a (((Finsupp.mem_supported (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _).mp hP) ha)
  have hF0 : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x' (witt_algebra_map (s := s) (φ := φ) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ P) = 0 := by
    rw [← ev_unit_const_term_invariance hn k τ (p ^ (n - 1) * E) x' hx', x_prime_def, ev_bounded_weight_scaling hn k τ _ c x _ hF]
    have h0 : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (matrix_step_filtration_foundations p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k hn τ (p ^ (n - 1) * E)
        (witt_algebra_map (s := s) (φ := φ) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ P)) = 0 := house_zero_eq_zero_house_function_and_theta_polynomials
    rw [h0, mul_zero]
  rw [show ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x' (witt_algebra_map (s := s) (φ := φ) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ P) =
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) (main_hypothesis_structure_valuation_geometric_conditions_2.map (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x').toRingHom
        (fun l => teichm_ller_lift p (fun _ : index_type_v1 ι φ s => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Sum.inl l) *
          witt_frobenius_correction_poly (ι := ι) (φ := φ) (s := s) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (node_ceil_bound n k τ l))) P from ev_substitution_composition x' _ P] at hF0
  rw [witt_truncate_ev_congruence (w := int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) z) ?_ P] at hF0
  · exact hF0
  intro l
  obtain ⟨b, hb1, hb2⟩ := invertibility_truncated_component k τ x' hx' l
  have infimum_related_value : z' (Sum.inl l) ≡ z l * z' zero_label ^ node_ceil_bound n k τ l [ZMOD (p : ℤ) ^ n] := by
    have h1 := (hl l).symm.mul_right (z' zero_label ^ node_ceil_bound n k τ l)
    have h2 := (ht.pow (node_ceil_bound n k τ l)).mul_left (z' (Sum.inl l))
    rw [show (q : ℤ) ^ (log_scaled_ceil_bound n k q J * node_ceil_bound n k τ l) * z' (Sum.inl l) * z' zero_label ^ node_ceil_bound n k τ l =
      z' (Sum.inl l) * ((q : ℤ) ^ log_scaled_ceil_bound n k q J * z' zero_label) ^ node_ceil_bound n k τ l by rw [pow_mul]; ring] at h1
    rw [one_pow, mul_one] at h2
    exact h2.symm.trans h1.symm
  have hcong : WittVector.truncate n ((z' (Sum.inl l) : ℤ) : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) =
      WittVector.truncate n ((z l : ℤ) : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) *
        WittVector.truncate n ((z' zero_label : ℤ) : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) ^ node_ceil_bound n k τ l := by
    rw [witt_vector_truncate_congruent_integers n infimum_related_value]
    push_cast
    rw [map_mul, map_pow]
  have hxl : WittVector.truncate n (x' (Sum.inl l)) = WittVector.truncate n ((z l : ℤ) : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) *
      WittVector.truncate n (x' zero_label) ^ node_ceil_bound n k τ l := by
    have e1 : x' (Sum.inl l) = WittVector.teichmuller p c⁻¹ ^ node_ceil_bound n k τ l *
        ((z' (Sum.inl l) : ℤ) : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) := by
      show WittVector.teichmuller p (c⁻¹ ^ node_ceil_bound n k τ l) * ((z' (Sum.inl l) : ℤ) : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) = _
      rw [map_pow]
    have e2 : x' zero_label = WittVector.teichmuller p c⁻¹ * ((z' zero_label : ℤ) : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) := by
      show WittVector.teichmuller p (c⁻¹ ^ 1) * ((z' zero_label : ℤ) : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) = _
      rw [pow_one]
    rw [e1, e2, map_mul, map_mul, map_pow, hcong]
    ring
  change WittVector.truncate n (WittVector.map _ (_ * _)) = _
  rw [hb1, hxl, mul_assoc, hb2, mul_one]
  rfl

end transfer

end bounded_height_framework.E.diophantine_approximation_main_5
