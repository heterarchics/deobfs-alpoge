import Proofs.integral_closure_valuation

namespace bounded_height_framework.filter_structure_shift_lift_convexity
open valuation_derivation_degree.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate
namespace integral_closure_valuation_membership
variable {K L : Type} [Field K] [Field L] [Algebra K L] {m k : ℕ} {Q : Fin m → place_type_measure_minkowski_constructions K L} {d : Derivation K L L}
  {Δ : geometric_setup_linear_recurrence_and_polynomial_bounds K L m} {W : ValuationSubring K}

theorem ring_le_localization {R : Subring K} (g : Δ.good_function_structure_probabilistic_independence_bounds R Q d k) (b : Bool) : Δ.ring R b ≤ integral_closure_gen_valuation_ring_axioms R (Δ.φ b) :=
  gen_le_iff.2 ⟨fun _ => algebra_map_mem_adjoin_phi, by rintro _ ⟨i, rfl⟩; exact g.integral b i⟩

theorem val_in_ring {R : Subring K} (g : Δ.good_function_structure_probabilistic_independence_bounds R Q d k) {b : Bool} {c : reduction_problem_data K L m} (hc : c ∈ Δ.torsor_construction b) :
    c.val c.h ∈ Δ.ring R b := by
  obtain ⟨e, cg, hz, -⟩ := g.local_deriv_bound b c hc
  exact val_poly_in_subring (fun _ => algebra_map_mem_gen) (e ▸ (g.mem b).2) hz fun i j => (cg.coeff i j).2

theorem elim_2 (g : Δ.good_function_structure_probabilistic_independence_bounds W.toSubring Q d k) {U : ValuationSubring L} (hU : weighted_homogeneous_support_condition W U) {b : Bool}
    (hb : Δ.φ b ∈ U) : ∃ c ∈ Δ.torsor_construction b, ∀ x ∈ c.ring W.toSubring, x ∈ U := by
  have le : ∀ x ∈ Δ.ring W.toSubring b, x ∈ U := fun x hx => adic_subring_le_valuation_ring hU hb (ring_le_localization g b hx)
  obtain ⟨β, hβ, e⟩ := g.cover b
  have : ∃ c ∈ Δ.torsor_construction b, 1 ≤ U.valuation (c.val c.h) := by
    by_contra! c
    have := U.valuation.map_sum_lt one_ne_zero (s := Δ.torsor_construction b) (f := fun c => β c * c.val c.h) fun i hi => by
      rw [map_mul]
      exact (mul_le_of_le_one_left' ((U.valuation_le_one_iff _).2 (le _ (hβ i)))).trans_lt (c i hi)
    simp [e] at this
  obtain ⟨c, hc, h⟩ := this
  obtain ⟨e, -, hz, -⟩ := g.local_deriv_bound b c hc
  refine ⟨c, hc, fun x hx => (gen_le_iff (C := U.toSubring)).2 ⟨fun a ha => (hU a).2 ha, ?_⟩ hx⟩
  rintro _ (rfl | rfl | rfl)
  · exact e ▸ hb
  · exact le _ hz
  · exact (U.valuation_le_one_iff _).1 (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h)

theorem phi_div_theta_m_in_B {c : reduction_problem_data K L m} (g : c.good_function_structure_probabilistic_independence_bounds W.toSubring Q) (h0 : c.val (derivative c.G) ≠ 0)
    {U : ValuationSubring L} (le : ∀ x ∈ c.ring W.toSubring, x ∈ U) {t : L} (ht : ∀ v, d v / v / t ∈ U) :
    c.log_of_bounded Q d / t ∈ U := by
  have hφ : c.φ ∈ c.ring W.toSubring := mem_gen_of_mem_set (by simp)
  have hz : c.z ∈ c.ring W.toSubring := mem_gen_of_mem_set (by simp)
  have key : ∀ v, d v / t = d v / v / t * v := fun v => by
    rcases eq_or_ne v 0 with rfl | h
    · simp
    · field_simp
  have ht' : ∀ v ∈ U, d v / t ∈ U := fun v frame_derivative_formula => key v ▸ mul_mem (ht v) frame_derivative_formula
  rcases hm : c.log_val_sum_bound with _ | j
  · have e : c.log_of_bounded Q d = d c.φ / c.val (derivative c.G) := by simp [reduction_problem_data.log_of_bounded, reduction_problem_data.denominator_2, hm]
    have r := chain_property d c.φ c.z c.G
    change d (c.val _) = c.val _ * _ + c.val _ * _ at r
    rw [g.root, map_zero] at r
    have G := fun i j => (g.coeff i j).1
    have v : ∀ p : K[X][Y], (∀ i j, (p.coeff i).coeff j ∈ W.toSubring) → c.val p ∈ U := fun p hp =>
      le _ (val_poly_in_subring (fun _ => algebra_map_mem_gen) hφ hz hp)
    rw [e]
    obtain ⟨p, rfl | rfl | rfl, p0, -, hp⟩ := g.nodal
    · have : d c.φ / c.val (derivative c.G) = -(c.val (derivative_monomial_map c.G))⁻¹ * d c.z := by
        field_simp
        linear_combination -r
      rw [this, mul_div_assoc]
      exact mul_mem (neg_mem (le _ hp)) (ht' _ (le _ hz))
    · rw [div_right_comm, div_eq_mul_inv]
      exact mul_mem (ht' _ (le _ hφ)) (le _ hp)
    · have H : c.val (h_and_x4_coprime c.G) = c.val (derivative_monomial_map (derivative_monomial_map c.G)) * c.val (derivative (derivative c.G)) -
          c.val (derivative_monomial_map (derivative c.G)) ^ 2 := by simp only [reduction_problem_data.val, h_and_x4_coprime, map_sub, map_mul, map_pow]
      have r1 := chain_property d c.φ c.z (derivative_monomial_map c.G)
      have r2 := chain_property d c.φ c.z (derivative c.G)
      rw [formal_derivative_commutes_with_polynomial_derivative] at r1
      change d (c.val _) = c.val _ * _ + c.val _ * _ at r1 r2
      have bound_g_plus_n_squared : d c.z = -(c.val (derivative_monomial_map c.G) * d c.φ) / c.val (derivative c.G) := by
        field_simp
        linear_combination -r
      refine mu_in_valuation_subring U (A := c.val (derivative_monomial_map c.G)) (v _ (partial_derivative_preserves_lifted_subring (partial_derivative_preserves_lifted_subring G))) (v _ (partial_derivative_preserves_lifted_subring (derivative_preserves_lifted_subring G)))
        (v _ (derivative_preserves_lifted_subring (derivative_preserves_lifted_subring G))) (ht (c.val (derivative_monomial_map c.G))) (ht (c.val (derivative c.G))) (H ▸ p0) (H ▸ le _ hp) h0 ?_ ?_
      · rw [← key, r1, bound_g_plus_n_squared, div_eq_mul_inv _ t, div_eq_mul_inv _ t]; generalize t⁻¹ = s; field_simp; ring
      · rw [← key, r2, bound_g_plus_n_squared, div_eq_mul_inv _ t, div_eq_mul_inv _ t]; generalize t⁻¹ = s; field_simp; ring
  · have e : d (c.denominator_2 Q) = d c.φ := by simp [reduction_problem_data.denominator_2, hm]
    have : c.log_of_bounded Q d / t = (c.val (derivative c.G))⁻¹ * (d (c.denominator_2 Q) / c.denominator_2 Q / t) := by
      rw [reduction_problem_data.log_of_bounded, e]; ring
    exact this ▸ mul_mem (le _ (g.point     j hm).1.2.2) (ht _)

theorem in_ring {R : Subring K} {c : reduction_problem_data K L m} (g : c.good_function_structure_probabilistic_independence_bounds R Q) : c.denominator_2 Q ∈ c.ring R := by
  rcases hm : c.log_val_sum_bound with _ | j
  · simp [reduction_problem_data.denominator_2, hm]
  · simp only [reduction_problem_data.denominator_2, hm, Option.elim]
    exact sub_mem (mem_gen_of_mem_set (by simp)) (algebra_map_mem_gen ((g.point j hm).2.1 _ (by simp)).2)

theorem phi_b_transcendental {R : Subring K} (g : Δ.good_function_structure_probabilistic_independence_bounds R Q d k) (b : Bool) : Transcendental K (Δ.φ b) := by
  cases b
  · exact g.tr
  · exact fun c => g.tr (IsAlgebraic.inv_iff.1 c)

variable [IsAlgClosed K] [CharZero K] [transcendence_cone_data K L]

theorem val_ev_dominated_by_const (h : has_property_valuation_ring_axioms_7) (hW : ∀ q : ℚ, (q : K) ∈ W) {φ : L} (hφ : Transcendental K φ) {D p : K[X]} {i : ℕ}
    (hi : is_unit_in_subring_valuation_ring_axioms W.toSubring (D.coeff i)) (hp : ∀ n, (D * p).coeff n ∈ W) (n : ℕ) : p.coeff n ∈ W := by
  obtain ⟨V, hV⟩ := (h.closure K L W hW φ hφ).2.1
  obtain ⟨-, h1, -, h2⟩ := (h.basic K L W hW).2.2.1 V
  have h3 := (h2 φ hV).2
  obtain ⟨a, ha⟩ := h1 (aeval φ D)
  have norm_quotient_bound : aeval φ D ≠ 0 := fun e => hi.1 (by
    rw [transcendental_iff_injective.1 hφ (e.trans (map_zero _).symm), coeff_zero])
  have a0 : algebraMap K L a ≠ 0 := fun e => norm_quotient_bound (by simpa [e] using ha)
  have v0 := (map_ne_zero V.V.valuation).2 a0
  have h4 := (h3 (C a⁻¹ * D)).1 (by
    rw [map_mul, aeval_C, ← V.V.valuation_le_one_iff, map_mul, ha, map_inv₀, map_inv₀, inv_mul_cancel₀ v0]) i
  have h5 : a⁻¹ ∈ W := by
    have := mul_mem h4 (show _ ∈ W from hi.2.2)
    rwa [coeff_C_mul, mul_inv_cancel_right₀ hi.1] at this
  have reduction_coordinate_height_dichotomy : (aeval φ D)⁻¹ ∈ V.V := by
    rw [← V.V.valuation_le_one_iff, map_inv₀, ha, ← map_inv₀, ← map_inv₀, V.V.valuation_le_one_iff]
    exact (V.above _).2 h5
  have := mul_mem reduction_coordinate_height_dichotomy ((h3 _).2 hp)
  rw [map_mul, inv_mul_cancel_left₀ norm_quotient_bound] at this
  exact (h3 _).1 this n

theorem ring_eq_localization (h : has_property_valuation_ring_axioms_7) (hW : ∀ q : ℚ, (q : K) ∈ W) (g : Δ.good_function_structure_probabilistic_independence_bounds W.toSubring Q d k) (b : Bool) :
    Δ.ring W.toSubring b = integral_closure_gen_valuation_ring_axioms W.toSubring (Δ.φ b) := by
  have le := ring_le_localization g b
  refine le_antisymm le fun y hy => ?_
  have tr := phi_b_transcendental g b
  have := transcendental_finite_dimensional_valuation_derivation_degree tr
  have T := (h.closure K L W hW _ tr).2.2.2.2.2.1
  have T' : ∀ x ∈ integral_closure_gen_valuation_ring_axioms W.toSubring (Δ.φ b), (Algebra.trace K⟮Δ.φ b⟯ L x : L) ∈ Δ.ring W.toSubring b := fun x hx => by
    obtain ⟨p, hp, hp'⟩ := T x hx
    rw [hp]
    exact aeval_fin_bot_in_adjoin (R := W.toSubring) (fun _ => algebra_map_mem_gen) (g.mem b).2 hp'
  obtain ⟨β, p, i, hβ, hp, hi⟩ := g.discr b
  have hD := det_matrix_eval_times_element_in_subring tr _ β p hβ hp (fun e => hi.1 (by rw [e, coeff_zero]))
    (fun a a' => by rw [← hp a a']; exact T' _ (le (mul_mem (hβ a) (hβ a')))) y fun a => T' _ (mul_mem hy (le (hβ a)))
  obtain ⟨a, -, a0, ha⟩ := exists_unit_integral_scaling_for_element W (g.normal b (subring_inclusion_monotonicity le_top hy))
  obtain ⟨γ, hγ, e⟩ := g.cover b
  refine element_in_subring_via_partition_of_unity _ _ γ (fun c => c.val c.h) hγ (fun c => val_in_ring g) e fun c hc => ?_
  obtain ⟨h_phi_compat, cg, hz, he, -⟩ := g.local_deriv_bound b c hc
  obtain ⟨f1, -, f2, parametric_hypotheses_imply_cardinality_bound, -⟩ := h.linear_vars_excluding K L m Q _ c cg
  have le' : Δ.ring W.toSubring b ≤ c.ring W.toSubring :=
    gen_le_iff.2 ⟨fun _ => algebra_map_mem_gen, by rintro _ ⟨i, rfl⟩; exact he i⟩
  have hh : c.val c.h ∈ gen W.toSubring {c.φ, c.z} :=
    val_poly_in_subring (fun _ => algebra_map_mem_gen) (mem_gen_of_mem_set (by simp)) (mem_gen_of_mem_set (by simp)) fun i j => (cg.coeff i j).2
  obtain ⟨n, hn⟩ := (parametric_hypotheses_imply_cardinality_bound _).1 (le' hD)
  obtain ⟨n', hn'⟩ := (parametric_hypotheses_imply_cardinality_bound _).1 (le' ha)
  obtain ⟨q, dq, hq, eq⟩ := (f2 _).1 (mul_mem (pow_mem hh n') hn)
  obtain ⟨q', h_q_prime_mem, -, eq'⟩ := (f2 _).1 (mul_mem (pow_mem hh n) hn')
  have h_gamma_weighted := (_root_.map_ne_zero (algebraMap K L)).2 a0
  have e1 : c.val (C (C a⁻¹) * q') = c.val c.h ^ (n + n') * y := by
    rw [reduction_problem_data.val, map_mul, aevalAeval_C, aeval_C, ← reduction_problem_data.val, eq', map_inv₀]
    field_simp
    ring
  have e2 : C p.det * (C (C a⁻¹) * q') - q = 0 := by
    refine eq_zero_of_dvd_of_degree_lt ((f1 _).1 ?_) ((degree_sub_le _ _).trans_lt (max_lt ?_ dq))
    · rw [reduction_problem_data.val, map_sub, map_mul, aevalAeval_C, ← reduction_problem_data.val, ← reduction_problem_data.val, e1, eq, h_phi_compat]; ring
    · rw [← mul_assoc, ← C_mul, ← smul_eq_C_mul]
      exact (degree_smul_le _ _).trans_lt h_q_prime_mem
  refine ⟨n + n', e1 ▸ val_poly_in_subring (R := W.toSubring) (fun _ => algebra_map_mem_gen) (h_phi_compat ▸ (g.mem b).2) hz fun j => ?_⟩
  refine val_ev_dominated_by_const h hW tr hi fun l => ?_
  rw [← coeff_C_mul, sub_eq_zero.1 e2]
  exact hq j l

theorem e_i_over_d_xk_in_valuation (h : has_property_valuation_ring_axioms_7) (hW : ∀ q : ℚ, (q : K) ∈ W) (hd : d ≠ 0) (g : Δ.good_function_structure_probabilistic_independence_bounds W.toSubring Q d k)
    (V : lifted_valuation L W) {x : L} (hx : row_op_closed_property K V.V x) (i : Fin Δ.n) : Δ.e i / d x ^ k ∈ V.V := by
  obtain ⟨b, hb⟩ : ∃ b, Δ.φ b ∈ V.V := (V.V.mem_or_inv_mem Δ.f).elim (fun e => ⟨false, e⟩) fun e => ⟨true, e⟩
  obtain ⟨c, hc, le⟩ := elim_2 g V.above hb
  obtain ⟨-, cg, -, he, u0, hu, -⟩ := g.local_deriv_bound b c hc
  have := phi_div_theta_m_in_B cg (h.linear_vars_excluding K L m Q _ c cg).2.1 le (h.derive K L W hW d hd V x hx).2.1
  have := mul_mem (mul_mem (le _ (he i)) (le _ hu)) (pow_mem this k)
  obtain ⟨u1, primrec_snd_unpair⟩ := div_ne_zero_iff.1 u0
  rwa [div_pow, div_mul_div_cancel₀ u1, div_mul_div_cancel₀ primrec_snd_unpair] at this

theorem coeff_in_valuation_ring_from_sum (h : has_property_valuation_ring_axioms_7) (hW : ∀ q : ℚ, (q : K) ∈ W) (hd : d ≠ 0) (g : Δ.good_function_structure_probabilistic_independence_bounds W.toSubring Q d k)
    (a : Fin Δ.n → K) (ha : ∀ V ∈ relevant_valuations_set W Δ.f, (∑ i, a i • Δ.e i) / d Δ.f ^ k ∈ V.V) (i : Fin Δ.n) : a i ∈ W := by
  obtain ⟨-, -, -, -, c1, T, -⟩ := h.closure K L W hW _ g.tr
  have e : (∑ i, a i • Δ.e i) / Δ.η = ∑ i, algebraMap K L (a i) * (Δ.e i / Δ.η) := by
    simp only [Finset.sum_div, Algebra.smul_def, mul_div_assoc]
  have hy : (∑ i, a i • Δ.e i) / Δ.η ∈ integral_closure_gen_valuation_ring_axioms W.toSubring Δ.f := by
    refine (c1 _).2 ⟨e ▸ sum_mem fun i _ => mul_mem (algebra_map_mem_adjoin_phi trivial) (subring_inclusion_monotonicity le_top (g.integral false i)),
      fun V hV => ?_⟩
    obtain ⟨c, hc, le⟩ := elim_2 g V.above (b := false) hV.1
    obtain ⟨h_phi_compat, cg, -, -, u0, -, hu⟩ := g.local_deriv_bound _ c hc
    have d0 := (h.derive K L W hW d hd V _ hV).1
    have : d Δ.f / c.log_of_bounded Q d ∈ V.V := by
      rw [reduction_problem_data.log_of_bounded, show c.φ = Δ.f from h_phi_compat, div_div_cancel₀ d0]
      exact le _ (mul_mem (val_poly_in_subring (fun _ => algebra_map_mem_gen) (mem_gen_of_mem_set (by simp)) (mem_gen_of_mem_set (by simp))
        (derivative_preserves_lifted_subring fun i j => (cg.coeff i j).1)) (in_ring cg))
    have := mul_mem (mul_mem (ha V hV) (pow_mem this k)) (le _ hu)
    rwa [div_pow, inv_div, div_mul_div_cancel₀ (pow_ne_zero k d0), div_mul_div_cancel₀ (div_ne_zero_iff.1 u0).2] at this
  obtain ⟨γ, p, j, hγ, hp, u0, -, hu⟩ := g.dual
  have hγ' := fun a => ring_le_localization g false (hγ a)
  have T' : ∀ x ∈ integral_closure_gen_valuation_ring_axioms W.toSubring Δ.f, ∀ p, trace_represented_by_polynomial Δ.f x p → ∀ n, p.coeff n ∈ W := fun x hx p hp => by
    obtain ⟨q, hq, hq'⟩ := T x hx
    exact transcendental_representation_uniqueness g.tr hq hp ▸ hq'
  have := matrix_det_times_vector_in_subring W.toSubring (Matrix.of fun a a' => (p a a').coeff (j a')).transpose a
    (fun l l' => T' _ (mul_mem (g.integral false l') (hγ' l)) _ (hp l' l) _) (fun l => by
      have := T' _ (mul_mem hy (hγ' l)) (∑ i, a i • p i l) (by
        rw [trace_represented_by_polynomial, e, Finset.sum_mul, map_sum, map_sum, AddSubmonoidClass.coe_finsetSum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_assoc, ← Algebra.smul_def, LinearMap.map_smul_of_tower, map_smul, ← hp i l]
        rfl) (j l)
      simpa [Matrix.mulVec, dotProduct, mul_comm] using this) i
  rw [Matrix.det_transpose] at this
  have := mul_mem hu (by convert this : (Matrix.of fun a a' => (p a a').coeff (j a')).det * a i ∈ W.toSubring)
  rwa [inv_mul_cancel_left₀ u0] at this

end integral_closure_valuation_membership
open integral_closure_valuation_membership

theorem main_theorem_weight_bounded_below (h : has_property_valuation_ring_axioms_7) : height_approximation_main := by
  intro K L _ _ _ _ _ _ W hW m Q d k Δ hd g
  refine ⟨ring_eq_localization h hW g, fun y => ⟨?_, fun ⟨h1, h2⟩ => ?_⟩⟩
  · rintro ⟨a, ha, rfl⟩
    refine ⟨sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), fun V x hx => ?_⟩
    rw [Finset.sum_div]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def, mul_div_assoc]
    exact mul_mem ((V.above _).2 (ha i)) (e_i_over_d_xk_in_valuation h hW hd g V hx i)
  · obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 h1
    exact ⟨a, coeff_in_valuation_ring_from_sum h hW hd g a fun V hV => h2 V _ hV, rfl⟩

end bounded_height_framework.filter_structure_shift_lift_convexity
