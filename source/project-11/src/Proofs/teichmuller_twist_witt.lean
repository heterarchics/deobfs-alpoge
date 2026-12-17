import Proofs.witt_vector_binomial_series
import Proofs.verschiebung_truncation
import Auxiliary.witt_teichmuller_twist

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_weight_filtrations
open entropy_decomposition_determinant bounded_height_framework bounded_height_framework.E entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

variable {ι φ : Type} {s : ℕ}

section holds

variable {p : ℕ} [Fact p.Prime]

private theorem ev_congr_truncate_bounds_group {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S]
    {n : ℕ} {z w : witt_vector_family p ι S} (h : ∀ l, WittVector.truncate n (z l) = WittVector.truncate n (w l))
    (P : computable_with_exp_bound K (fun _ : ι => n)) : ev K (fun _ : ι => n) z P = ev K (fun _ : ι => n) w P := by
  unfold ev
  congr 2
  funext v
  simpa [WittVector.coeff_truncate] using
    congrArg (TruncatedWittVector.coeff ⟨v.1.2, v.2⟩) (h v.1.1)

private theorem ev_composition_bounds_group {ι ι' K : Type} [CommRing K] {dep : ι → ℕ} {h_dep : ι' → ℕ}
    (z : witt_vector_family p ι' K) (R : witt_vector_family p ι (computable_with_exp_bound K h_dep)) (P : computable_with_exp_bound K dep) :
    ev K h_dep z (ev K dep R P) = ev K dep (witt_vector_family.map (ev K h_dep z).toRingHom R) P := by
  change (ev K h_dep z).comp (aeval fun v : tree_node_tree_pullback_submodule dep => (R v.1.1).coeff v.1.2) P = _
  rw [MvPolynomial.comp_aeval]
  simp only [ev, witt_vector_family.map, WittVector.map_coeff]
  rfl

end holds

section scale

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private def teichmuller_twist_bounds_group (n k : ℕ) (τ : ι → ℝ) (c : K) (x : witt_vector_family p (variable_index_type_bounds_group ι φ s) K) :
    witt_vector_family p (variable_index_type_bounds_group ι φ s) K :=
  fun v => WittVector.teichmuller p (c⁻¹ ^ nat_eval_on_sum_type n k τ v) * x v

private theorem teichmuller_twist_coeff (n k : ℕ) (τ : ι → ℝ) (c : K) (x : witt_vector_family p (variable_index_type_bounds_group ι φ s) K)
    (v : variable_index_type_bounds_group ι φ s) (j : ℕ) :
    (teichmuller_twist_bounds_group n k τ c x v).coeff j = c⁻¹ ^ (nat_eval_on_sum_type n k τ v * p ^ j) * (x v).coeff j := by
  rw [teichmuller_twist_bounds_group, valuation_weight_filtration.teichmuller_times_witt_coeff, ← pow_mul]

private theorem ev_teichmuller_twist_monomial {n : ℕ} (k : ℕ) (τ : ι → ℝ) (c : K)
    (x : witt_vector_family p (variable_index_type_bounds_group ι φ s) K) (b : grid_index_type (fun _ : variable_index_type_bounds_group ι φ s => n)) (r : K) :
    ev K _ (teichmuller_twist_bounds_group n k τ c x) (monomial b r) =
      c⁻¹ ^ weighted_degree_on_finsupp p n k τ b * ev K _ x (monomial b r) := by
  simp only [ev, aeval_monomial, teichmuller_twist_coeff, mul_pow, Finsupp.prod_mul]
  have hw : (b.prod fun v e => (c⁻¹ ^ (nat_eval_on_sum_type n k τ v.1.1 * p ^ v.1.2)) ^ e) =
      c⁻¹ ^ weighted_degree_on_finsupp p n k τ b := by
    simp only [weighted_degree_on_finsupp, Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, smul_eq_mul,
      ← pow_mul, Finset.prod_pow_eq_pow_sum]
    congr 1
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [hw]
  ring

private theorem ev_teichmuller_twist_bounded {n : ℕ} (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) (N : ℕ)
    (c : K) (x : witt_vector_family p (variable_index_type_bounds_group ι φ s) K) (F : computable_with_exp_bound K (fun _ : variable_index_type_bounds_group ι φ s => n))
    (hF : ∀ a ∈ F.support, weighted_degree_on_finsupp p n k τ a ≤ N) :
    ev K _ (teichmuller_twist_bounds_group n k τ c x) (shift_monomial_support p K n k hn τ N F) =
      c⁻¹ ^ N * ev K _ x (shift_monomial_support p K n k hn τ N F) := by
  rw [shift_monomial_support, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hw : weighted_degree_on_finsupp p n k τ (a + Finsupp.single (constant_degree_instance n hn) (N -
      weighted_degree_on_finsupp p n k τ a)) = N := by
    rw [weighted_degree_on_finsupp, map_add, ← weighted_degree_on_finsupp, Finsupp.weight_single, smul_eq_mul]
    change _ + _ * (1 * p ^ 0) = N
    rw [pow_zero, mul_one, mul_one, Nat.add_sub_cancel' (hF a ha)]
  rw [ev_teichmuller_twist_monomial, hw]

omit [Fact p.Prime] in
private theorem ev_teichmuller_twist_unit_coeff {n : ℕ} (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) (N : ℕ)
    (x : witt_vector_family p (variable_index_type_bounds_group ι φ s) K) (hx : (x zero_marker).coeff 0 = 1)
    (F : computable_with_exp_bound K (fun _ : variable_index_type_bounds_group ι φ s => n)) :
    ev K _ x (shift_monomial_support p K n k hn τ N F) = ev K _ x F := by
  conv_rhs => rw [F.as_sum]
  rw [shift_monomial_support, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← mul_one (F.coeff a), ← monomial_mul_monomial, map_mul, mul_one]
  simp only [ev, aeval_monomial, map_one, one_mul, Finsupp.prod_single_index, pow_zero]
  change _ * (x zero_marker).coeff 0 ^ _ = _
  rw [hx, one_pow, mul_one]

end scale

section lifted_filtration_polynomial_filtration

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

private theorem map_frobenius_truncation {n : ℕ} (x : witt_vector_family p (variable_index_type_bounds_group ι φ s) K)
    (hx : (x zero_marker).coeff 0 = 1) :
    1 + WittVector.truncate n (WittVector.map (ev K _ x).toRingHom
        (witt_vector_x_generator (ι := ι) (φ := φ) (s := s) p K n)) = WittVector.truncate n (x zero_marker) ∧
      WittVector.truncate n (WittVector.map (ev K _ x).toRingHom
        (witt_vector_x_generator (ι := ι) (φ := φ) (s := s) p K n)) ^ n = 0 := by
  set y : WittVector p K :=
    WittVector.mk p fun j => if j + 1 < n then (x zero_marker).coeff (j + 1) else 0 with hy
  have hV : WittVector.map (ev K _ x).toRingHom (witt_vector_x_generator (ι := ι) (φ := φ) (s := s) p K n) =
      WittVector.verschiebung y := by
    ext (_ | j)
    · simp [witt_vector_x_generator, WittVector.verschiebung_coeff_zero]
    · rw [WittVector.map_coeff, WittVector.verschiebung_coeff_succ]
      by_cases h : j + 1 < n
      · simp only [witt_vector_x_generator, hy, WittVector.coeff_mk, Nat.succ_pos, h, and_self, ↓reduceDIte,
          ↓reduceIte]
        exact aeval_X _ _
      · simp [witt_vector_x_generator, hy, h]
  refine ⟨?_, by rw [hV, ← map_pow, witt_vector_truncate_verschiebung_power_zero]⟩
  rw [hV, ← map_one (WittVector.truncate n), ← map_add]
  refine TruncatedWittVector.ext fun i => ?_
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_add_of_disjoint]
  · rcases i with ⟨_ | i, hi⟩
    · simp [WittVector.verschiebung_coeff_zero, hx]
    · simp [WittVector.verschiebung_coeff_succ, hy, hi, WittVector.one_coeff_eq_of_pos]
  · rintro (_ | j)
    · exact Or.inr (WittVector.verschiebung_coeff_zero _)
    · exact Or.inl (WittVector.one_coeff_eq_of_pos p K _ (Nat.succ_pos _))

private theorem invertibility_of_twisted_evaluation {n : ℕ} (k : ℕ) (τ : ι → ℝ)
    (x : witt_vector_family p (variable_index_type_bounds_group ι φ s) K) (hx : (x zero_marker).coeff 0 = 1) (l : ι) :
    ∃ b, WittVector.truncate n (WittVector.map (ev K _ x).toRingHom
        (teichm_ller_lift p (fun _ : variable_index_type_bounds_group ι φ s => n) K (Sum.inl l) *
          witt_vector_binomial_series (ι := ι) (φ := φ) (s := s) p K n (ceiling_weighted_value n k τ l))) =
      WittVector.truncate n (x (Sum.inl l)) * b ∧
      WittVector.truncate n (x zero_marker) ^ ceiling_weighted_value n k τ l * b = 1 := by
  obtain ⟨h1, hmn⟩ := map_frobenius_truncation (n := n) x hx
  refine ⟨_, ?_, h1 ▸ nilpotent_binomial_inverse hmn _⟩
  rw [map_mul, map_mul]
  congr 1
  · refine TruncatedWittVector.ext fun i => ?_
    simp only [WittVector.coeff_truncate, WittVector.map_coeff, teichm_ller_lift, WittVector.coeff_mk,
      i.2, ↓reduceDIte]
    exact aeval_X _ _
  · simp only [witt_vector_binomial_series, map_sum, map_mul, map_intCast, map_pow]

end lifted_filtration_polynomial_filtration

private theorem weight_degree_bound {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 0 < n) (k : ℕ)
    (τ : ι → ℝ) (E : ℕ) (a : grid_index_type (fun _ : variable_index_type_bounds_group ι φ s => n))
    (h : field_extension_degree p (vertex_weight_fn n k τ) a ≤ E) : weighted_degree_on_finsupp p n k τ a ≤ p ^ (n - 1) * E := by
  have hp : (p : ℝ) ≠ 0 := mod_cast (Fact.out : p.Prime).ne_zero
  have key : (weighted_degree_on_finsupp p n k τ a : ℝ) = (p : ℝ) ^ (n - 1) * field_extension_degree p (vertex_weight_fn n k τ) a := by
    simp only [weighted_degree_on_finsupp, field_extension_degree, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    obtain ⟨⟨l | _ | _, j⟩, hj⟩ := v <;>
    · simp only [vertex_weight_fn, nat_eval_on_sum_type, monomial_weight]
      rw [show (p : ℝ) ^ n = p ^ (n - 1) * p by rw [← pow_succ, Nat.sub_add_cancel hn]]
      field_simp
      push_cast
      ring
  exact_mod_cast key ▸ mul_le_mul_of_nonneg_left h (by positivity)

theorem main_vanishing_transfer {n : ℕ} (k : ℕ) (hn : 0 < n) (J : ℝ) (z : ι → ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (τ : ι → ℝ) {q p : ℕ} [Fact p.Prime] (hpq : ¬ (p : ℤ) ∣ q)
    (E : ℕ) {P : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n)}
    (hP : alg_hom_evaluation_map (s := s) (φ := φ) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ P ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (vertex_weight_fn (s := s) n k τ) E)
    {z' : variable_index_type_bounds_group ι φ s → ℤ}
    (hz' : congruence_modulus_condition q ((p : ℤ) ^ n) (integer_encoding_map n k q J z u) (natural_degree_map n k q J τ z u) z')
    (h0 : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) z')
      (shift_monomial_support_scaled (s := s) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k hn τ E (alg_hom_evaluation_map (s := s) p
        (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ P)) = 0) :
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) z) P = 0 := by
  set K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p
  set I := logarithmic_threshold_count n k q J
  have ht : (q : ℤ) ^ I * z' zero_marker ≡ 1 [ZMOD (p : ℤ) ^ n] := hz' zero_marker
  set c : K := (z' zero_marker : K)
  have hc : c ≠ 0 := by
    rw [Ne, CharP.intCast_eq_zero_iff K p]
    intro hpz
    have h1 : (p : ℤ) ∣ 1 := by
      simpa using dvd_add ((dvd_pow_self (p : ℤ) hn.ne').trans ht.dvd)
        (dvd_mul_of_dvd_right hpz ((q : ℤ) ^ I))
    exact (Fact.out : p.Prime).not_dvd_one (mod_cast h1)
  set x := int_to_witt_vector p K z'
  set x' := teichmuller_twist_bounds_group n k τ c x
  have hx' : (x' zero_marker).coeff 0 = 1 := by
    have hx0 : (x zero_marker).coeff 0 = c :=
      map_intCast (WittVector.constantCoeff (p := p) (R := K)) (z' zero_marker)
    rw [teichmuller_twist_coeff, hx0]
    simp [nat_eval_on_sum_type, zero_marker, hc]
  have hF0 : ev K _ x' (alg_hom_evaluation_map (s := s) (φ := φ) p K n k τ P) = 0 := by
    rw [← ev_teichmuller_twist_unit_coeff hn k τ (p ^ (n - 1) * E) x' hx',
      ev_teichmuller_twist_bounded hn k τ _ c x (alg_hom_evaluation_map p K n k τ P) fun a ha =>
        weight_degree_bound hn k τ E a ((Finsupp.mem_supported K _).mp hP ha)]
    exact mul_eq_zero_of_right _ h0
  rw [alg_hom_evaluation_map, ev_composition_bounds_group, ev_congr_truncate_bounds_group (w := int_to_witt_vector p K z) ?_ P] at hF0
  · exact hF0
  intro l
  obtain ⟨b, hb1, hb2⟩ := invertibility_of_twisted_evaluation k τ x' hx' l
  have infimum_related_value : z' (Sum.inl l) ≡ z l * z' zero_marker ^ ceiling_weighted_value n k τ l [ZMOD (p : ℤ) ^ n] := by
    have h1 : (q : ℤ) ^ (I * ceiling_weighted_value n k τ l) * z' (Sum.inl l) ≡ z l [ZMOD (p : ℤ) ^ n] :=
      hz' (Sum.inl l)
    calc z' (Sum.inl l) = z' (Sum.inl l) * 1 ^ ceiling_weighted_value n k τ l := by ring
      _ ≡ z' (Sum.inl l) * ((q : ℤ) ^ I * z' zero_marker) ^ ceiling_weighted_value n k   τ l [ZMOD _] :=
        ((ht.pow _).mul_left _).symm
      _ = (q : ℤ) ^ (I * ceiling_weighted_value n k τ l) * z' (Sum.inl l) *
          z' zero_marker ^ ceiling_weighted_value n k τ l := by ring
      _ ≡ z l * z' zero_marker ^ ceiling_weighted_value n k τ l [ZMOD _] := h1.mul_right _
  have hxl : WittVector.truncate n (x' (Sum.inl l)) =
      WittVector.truncate n (z l : WittVector p K) *
        WittVector.truncate n (x' zero_marker) ^ ceiling_weighted_value n k τ l := by
    change WittVector.truncate n (WittVector.teichmuller p (c⁻¹ ^ ceiling_weighted_value n k τ l) *
        (z' (Sum.inl l) : WittVector p K)) = WittVector.truncate n (z l : WittVector p K) *
      WittVector.truncate n (WittVector.teichmuller p (c⁻¹ ^ 1) *
        (z' zero_marker : WittVector p K)) ^ ceiling_weighted_value n k τ l
    rw [map_mul, map_mul, truncate_congr_int_mod n infimum_related_value, Int.cast_mul, Int.cast_pow, map_mul,
      pow_one]
    simp only [map_pow]
    ring
  change WittVector.truncate n (WittVector.map _ (_ * _)) = _
  rw [hb1, hxl, mul_assoc, hb2, mul_one]
  rfl

end multivariate_polynomial_homogeneous.witt_vector_weight_filtrations
