import Proofs.algebraic_approximation_criterion

namespace number_field_discriminant_height_bounds

open Complex number_field_discriminant_height_bounds.prime_ideal_containment_set number_field_discriminant_height_bounds.recursively_enumerable_predicates_2 Filter Topology

noncomputable def gaussian_rational_enumeration (t : (ℤ × ℤ) × ℕ) : ℂ := (t.1.1 + t.1.2 * I) / (t.2 + 1)

theorem gaussian_rationals_satisfy_tower_bound : low_rank_decomposition_circuit_complexity_encoding_3 gaussian_rational_enumeration := ⟨Prod.fst, Computable.fst, fun a n => by simp [gaussian_rational_enumeration]⟩

theorem gaussian_rationals_approximate (w : ℂ) (m : ℕ) : ∃ t, ‖gaussian_rational_enumeration t - w‖ ≤ 2 / (m + 1) := by
  refine ⟨((⌊w.re * (m + 1)⌋, ⌊w.im * (m + 1)⌋), m), ?_⟩
  have h0 : (0 : ℝ) < m + 1 := by positivity
  have h1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast h0.ne'
  have h2 : gaussian_rational_enumeration ((⌊w.re * (m + 1)⌋, ⌊w.im * (m + 1)⌋), m) - w =
      (((⌊w.re * (m + 1)⌋ - w.re * (m + 1) : ℝ) : ℂ) +
        ((⌊w.im * (m + 1)⌋ - w.im * (m + 1) : ℝ) : ℂ) * I) / ((m + 1 : ℝ) : ℂ) := by
    conv_lhs => rw [← re_add_im w]
    simp only [gaussian_rational_enumeration, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    push_cast
    field_simp
    ring
  have h3 : ∀ x : ℝ, ‖((⌊x⌋ - x : ℝ) : ℂ)‖ ≤ 1 := fun x => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x]
  rw [h2, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
  refine div_le_div_of_nonneg_right ((norm_add_le _ _).trans ?_) h0.le
  rw [norm_mul, norm_I]
  linarith [h3 (w.re * (m + 1)), h3 (w.im * (m + 1))]

variable [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic]

noncomputable def decode_nat_to_algebraic_closure (j : ℕ) : algebraic_closure_Q_galois_stabilizer_arithmetic := (Encodable.decode j).getD 0

@[fun_prop] theorem computable_decode_to_int_pair {A : Type} [Primcodable A] {j : A → ℕ} (h : Computable j) :
    Computable fun a => decode_nat_to_algebraic_closure (j a) :=
  (Computable.option_getD Computable.decode (Computable.const _)).comp h

def polynomial_approximation_condition (d : ℕ → ℕ) (k : ℕ) (r : List ((ℤ × ℤ) × ℕ)) : Prop :=
  ∀ l ∈ list_prefixes_n (List.range (d k + 1)) k,
    algebraic_approximation_criterion ((List.range k).map fun j => (l.getD j 0 : algebraic_closure_Q_galois_stabilizer_arithmetic) * decode_nat_to_algebraic_closure j).sum
      (∑ j ∈ Finset.range k, (l.getD j 0 : ℂ) * gaussian_rational_enumeration (r.getD j ((0, 0), 0))) (k + 1)

theorem polynomial_approximation_condition.replace_form [computable_ring] {d : ℕ → ℕ} (hd : Computable d) :
    REPred fun x : ℕ × List ((ℤ × ℤ) × ℕ) => polynomial_approximation_condition d x.1 x.2 :=
  recursively_enumerable_predicates_2.redpred_ball_list (p := fun y : (ℕ × List ((ℤ × ℤ) × ℕ)) × List ℕ =>
    algebraic_approximation_criterion ((List.range y.1.1).map fun j => (y.2.getD j 0 : algebraic_closure_Q_galois_stabilizer_arithmetic) * decode_nat_to_algebraic_closure j).sum
      (∑ j ∈ Finset.range y.1.1, (y.2.getD j 0 : ℂ) * gaussian_rational_enumeration (y.1.2.getD j ((0, 0), 0))) (y.1.1 + 1))
    (algebraic_approximation_criterion.replace_form (by fun_prop) (low_rank_decomposition_circuit_complexity_encoding_3.finsum_x
      (s := fun y : ((ℕ × List ((ℤ × ℤ) × ℕ)) × List ℕ) × ℕ =>
        (y.1.2.getD y.2 0 : ℂ) * gaussian_rational_enumeration (y.1.1.2.getD y.2 ((0, 0), 0)))
      ((low_rank_decomposition_circuit_complexity_encoding_3.padic_alg_cl_nat_cast (by fun_prop)).mul (gaussian_rationals_satisfy_tower_bound.comp (by fun_prop))) (by fun_prop)) (by fun_prop))
    (by fun_prop)

theorem polynomial_approximation_condition.of_target (d : ℕ → ℕ) (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ r, polynomial_approximation_condition d k r ∧ ∀ j < k, ‖gaussian_rational_enumeration (r.getD j ((0, 0), 0)) - e (decode_nat_to_algebraic_closure j)‖ < η := by
  choose a ha using gaussian_rationals_approximate
  let r : ℕ → List ((ℤ × ℤ) × ℕ) := fun m => (List.range k).map fun j => a (e (decode_nat_to_algebraic_closure j)) m
  have h1 : ∀ j < k, Tendsto (fun m => gaussian_rational_enumeration ((r m).getD j ((0, 0), 0))) atTop (𝓝 (e (decode_nat_to_algebraic_closure j))) := by
    intro j hj
    have : ∀ m, (r m).getD j ((0, 0), 0) = a (e (decode_nat_to_algebraic_closure j)) m := fun m => by simp [r, hj]
    simp only [this]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ha _ m) ?_
    simpa [div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  have h2 : ∀ᶠ m in atTop, polynomial_approximation_condition d k (r m) := by
    refine (eventually_all_finite (List.finite_toSet _)).2 fun l _ => ?_
    refine Tendsto.eventually (p := fun ρ => algebraic_approximation_criterion _ ρ (k + 1)) ?_ (algebraic_approximation_criterion.of_target e _ (k + 1))
    rw [list_sum_eq_finset_sum_recursively_enumerable_predicates_3, map_sum]
    refine tendsto_finsetSum _ fun j hj => ?_
    simpa using (h1 j (Finset.mem_range.1 hj)).const_mul (l.getD j 0 : ℂ)
  have h3 : ∀ᶠ m in atTop, ∀ j ∈ Finset.range k,
      ‖gaussian_rational_enumeration ((r m).getD j ((0, 0), 0)) - e (decode_nat_to_algebraic_closure j)‖ < η :=
    (eventually_all_finset _).2 fun j hj =>
      (tendsto_iff_norm_sub_tendsto_zero.1 (h1 j (Finset.mem_range.1 hj))).eventually
        (gt_mem_nhds hη)
  obtain ⟨m, h4, h5⟩ := (h2.and h3).exists
  exact ⟨r m, h4, fun j hj => h5 j (Finset.mem_range.2 hj)⟩

theorem polynomial_approximation_condition.sound {L : ℕ → List (List algebraic_closure_Q_galois_stabilizer_arithmetic)}
    (hL : ∀ k Y_sum_component, Y_sum_component ∈ L k ↔ ∃ g : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic, ((List.range k).map decode_nat_to_algebraic_closure).map g = Y_sum_component) {k : ℕ}
    {r : List ((ℤ × ℤ) × ℕ)} (h : polynomial_approximation_condition (fun k => (L k).length) k r) :
    ∃ e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ, ∀ j < k, ‖e (decode_nat_to_algebraic_closure j) - gaussian_rational_enumeration (r.getD j ((0, 0), 0))‖ < 1 / 2 ^ k := by
  obtain ⟨e⟩ := ring_hom_to_complex_exists
  obtain ⟨t, ht, h1⟩ := uniform_small_norm_from_linear_combination (k := k) (L k) (ε := 1 / 2 ^ k)
    (fun t j => e (t.getD j 0) - gaussian_rational_enumeration (r.getD j ((0, 0), 0))) fun l => by
      obtain ⟨e', coroot_commutes_with_other_e⟩ := (h (List.ofFn fun j => (l j : ℕ)) (list_prefixes_n_mem_iff.2 ⟨by simp, fun a ha => by
        obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 ha
        exact List.mem_range.2 (l j).2⟩)).sound
      obtain ⟨σ, hσ⟩ := ring_homs_differ_by_automorphism e e'
      refine ⟨_, (hL k _).2 ⟨σ, rfl⟩, ?_⟩
      rw [list_sum_eq_finset_sum_recursively_enumerable_predicates_3, map_sum, ← Finset.sum_sub_distrib, Finset.sum_range] at coroot_commutes_with_other_e
      refine lt_of_eq_of_lt (congrArg _ (Finset.sum_congr rfl fun j _ => ?_))
        (coroot_commutes_with_other_e.trans_eq (by ring))
      simp [hσ, mul_sub]
  obtain ⟨σ, rfl⟩ := (hL k t).1 ht
  refine ⟨e.comp (σ : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic), fun j hj => ?_⟩
  simpa [hj] using h1 ⟨j, hj⟩

local notation "type_pair" => List ((ℤ × ℤ) × ℕ) × ℕ

set_option maxHeartbeats 1600000 in
theorem computable_approximation_sequence [computable_ring] : ∃ r : ℕ → List ((ℤ × ℤ) × ℕ), Computable r ∧ ∀ k,
    (∃ e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ, ∀ j < k + 1,
      ‖e (decode_nat_to_algebraic_closure j) - gaussian_rational_enumeration ((r (k + 1)).getD j ((0, 0), 0))‖ < 1 / 2 ^ (k + 1)) ∧
    ∀ j < k + 1, ‖gaussian_rational_enumeration ((r (k + 2)).getD j ((0, 0), 0)) - gaussian_rational_enumeration ((r (k + 1)).getD j ((0, 0), 0))‖ <
      1 / 2 ^ k := by
  obtain ⟨J, aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay⟩ := galois_stable_sets_ring_automorphisms.computable_fixed_point_aut_image list_aut_equiv_computable_pred_main
  let L : ℕ → List (List algebraic_closure_Q_galois_stabilizer_arithmetic) := fun k => J ([], (List.range k).map decode_nat_to_algebraic_closure)
  have hL : ∀ k Y_sum_component, Y_sum_component ∈ L k ↔ ∃ g : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic, ((List.range k).map decode_nat_to_algebraic_closure).map g = Y_sum_component :=
    fun k Y_sum_component => by simp only [L, j_cusp_form_discriminant_decay]; simp
  have hd : Computable fun k => (L k).length := by simp only [L]; fun_prop
  obtain ⟨P, p1, -, p2⟩ := repred_exists_nat_decomposition (polynomial_approximation_condition.replace_form hd)
  have c1 : REPred fun y : ((ℕ × (type_pair)) × (type_pair)) × ℕ =>
      ‖gaussian_rational_enumeration (y.1.2.1.getD y.2 ((0, 0), 0)) - gaussian_rational_enumeration (y.1.1.2.1.getD y.2 ((0, 0), 0))‖ <
        ‖((2 : ℕ) : ℂ) * (2 : ℂ)⁻¹ ^ y.1.1.1‖ :=
    ((gaussian_rationals_satisfy_tower_bound.comp (by fun_prop)).sub_2 (gaussian_rationals_satisfy_tower_bound.comp (by fun_prop))).B_lt_C
      ((low_rank_decomposition_circuit_complexity_encoding_3.padic_alg_cl_nat_cast (Computable.const 2)).mul (inverse_power_of_two_is_summable (by fun_prop)))
  have c2 : ∀ k : ℕ, ‖((2 : ℕ) : ℂ) * (2 : ℂ)⁻¹ ^ k‖ = 1 / 2 ^ k + 1 / 2 ^ k := fun k => by
    rw [← two_mul]; simp
  have matrix_divisibility_implies_subspace_preservation : ComputablePred fun y : (ℕ × (type_pair)) × (type_pair) => P ((y.1.1 + 1, y.2.1), y.2.2) :=
    computable_pred_comp_computable_function_closure_5 p1 (g := fun y : (ℕ × (type_pair)) × (type_pair) => ((y.1.1 + 1, y.2.1), y.2.2)) (by fun_prop)
  have four_element_fin_vector : ComputablePred fun y : (ℕ × (type_pair)) × (type_pair) => P ((y.1.1, y.1.2.1), y.1.2.2) :=
    computable_pred_comp_computable_function_closure_5 p1 (g := fun y : (ℕ × (type_pair)) × (type_pair) => ((y.1.1, y.1.2.1), y.1.2.2)) (by fun_prop)
  have main_result_104 : Computable fun y : (ℕ × (type_pair)) × (type_pair) => List.range y.1.1 := by fun_prop
  have shifted_cl_index : REPred fun y : (ℕ × (type_pair)) × (type_pair) => ∀ j ∈ List.range y.1.1,
      ‖gaussian_rational_enumeration (y.2.1.getD j ((0, 0), 0)) - gaussian_rational_enumeration (y.1.2.1.getD j ((0, 0), 0))‖ <
        ‖((2 : ℕ) : ℂ) * (2 : ℂ)⁻¹ ^ y.1.1‖ := recursively_enumerable_predicates_2.redpred_ball_list c1 main_result_104
  obtain ⟨F, f1, f2⟩ := redpred_choice_function (r := fun y : (ℕ × (type_pair)) × (type_pair) => P ((y.1.1 + 1, y.2.1), y.2.2) ∧
      (¬ P ((y.1.1, y.1.2.1), y.1.2.2) ∨ ∀ j ∈ List.range y.1.1,
        ‖gaussian_rational_enumeration (y.2.1.getD j ((0, 0), 0)) - gaussian_rational_enumeration (y.1.2.1.getD j ((0, 0), 0))‖ <
          ‖((2 : ℕ) : ℂ) * (2 : ℂ)⁻¹ ^ y.1.1‖))
    (recursively_enumerable_predicates_2.repred_and_recursively_enumerable_predicates_3 matrix_divisibility_implies_subspace_preservation.to_re (recursively_enumerable_predicates_2.repred_or_recursively_enumerable_predicates_3 four_element_fin_vector.not.to_re shifted_cl_index)) fun y => by
      by_cases hy : P ((y.1, y.2.1), y.2.2)
      · obtain ⟨e, he⟩ := polynomial_approximation_condition.sound hL ((p2 _).2 ⟨_, hy⟩)
        obtain ⟨r, r1, r2⟩ := polynomial_approximation_condition.of_target (fun k => (L k).length) e (y.1 + 1)
          (η := 1 / 2 ^ y.1) (by positivity)
        obtain ⟨n, hn⟩ := (p2 (y.1 + 1, r)).1 r1
        refine ⟨(r, n), hn, .inr fun j hj => ?_⟩
        have : j < y.1 := List.mem_range.1 hj
        rw [c2]
        exact (norm_sub_le_norm_sub_add_norm_sub _ (e (decode_nat_to_algebraic_closure j)) _).trans_lt
          (add_lt_add (r2 j (by omega)) (he j this))
      · obtain ⟨e⟩ := ring_hom_to_complex_exists
        obtain ⟨r, r1, -⟩ := polynomial_approximation_condition.of_target (fun k => (L k).length) e (y.1 + 1) one_pos
        obtain ⟨n, hn⟩ := (p2 (y.1 + 1, r)).1 r1
        exact ⟨(r, n), hn, .inl hy⟩
  obtain ⟨s, hs, s1⟩ : ∃ s : ℕ → type_pair, Computable s ∧ ∀ n, s (n + 1) = F (n, s n) :=
    ⟨fun z => (List.range z).foldl (fun x n => F (n, x)) ([], 0),
      by fun_prop, fun n => by simp [List.range_succ]⟩
  have s2 : ∀ k, P ((k + 1, (s (k + 1)).1), (s (k + 1)).2) := fun k => by
    rw [s1]; exact (f2 (k, s k)).1
  refine ⟨fun k => (s k).1, by fun_prop, fun k => ⟨polynomial_approximation_condition.sound hL ((p2 _).2 ⟨_, s2 k⟩), fun j hj => ?_⟩⟩
  have := (f2 (k + 1, s (k + 1))).2.resolve_left (not_not.2 (s2 k)) j (List.mem_range.2 hj)
  rw [c2, ← s1] at this
  exact this.trans_eq (by ring)

theorem ring_hom_exists [computable_ring] : ∃ e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ, low_rank_decomposition_circuit_complexity_encoding_3 e := by
  obtain ⟨r, hr, h⟩ := computable_approximation_sequence
  choose w hw using fun k => (h k).1
  obtain ⟨e, he⟩ := computable_enumeration_algebraic_closure.tendsto_bounded_family (hyperfilter ℕ) (fun k z => w k z) (by simp) (by simp) (by simp)
  have h1 : ∀ m j, j < m + 1 → ∀ k, m ≤ k →
      ‖gaussian_rational_enumeration ((r (k + 1)).getD j ((0, 0), 0)) - gaussian_rational_enumeration ((r (m + 1)).getD j ((0, 0), 0))‖ ≤
        2 / 2 ^ m - 2 / 2 ^ k := by
    intro m j hj k hk
    induction hk with
    | refl => simp
    | @step k hk ih =>
      have := (h k).2 j (by have : m ≤ k := hk; omega)
      refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add this.le ih).trans_eq ?_)
      rw [Nat.succ_eq_add_one]
      ring
  refine ⟨e, fun x => (r (Encodable.encode x.1 + x.2 + 1 + 1)).getD (Encodable.encode x.1) ((0, 0), 0),
    by fun_prop, fun z n => ?_⟩
  obtain ⟨k, nat_index_eq, pair_two_eq_add⟩ := ((he z).and (Nat.hyperfilter_le_atTop
    (eventually_ge_atTop (Encodable.encode z + n + 1)))).exists
  have a1 := hw k (Encodable.encode z) (by omega)
  have a2 := h1 (Encodable.encode z + n + 1) (Encodable.encode z) (by omega) k pair_two_eq_add
  have a3 : decode_nat_to_algebraic_closure (Encodable.encode z) = z := by simp [decode_nat_to_algebraic_closure]
  rw [a3, nat_index_eq] at a1
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add a1.le a2).trans ?_)
  have a_le_t_minus_invR_times_J_with_Q : (2 : ℝ) / 2 ^ (Encodable.encode z + n + 1) ≤ 1 / 2 ^ n := by
    rw [pow_succ, mul_comm, ← div_div, div_self two_ne_zero]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have iterated_double_bound_ackermann_five : (1 : ℝ) / 2 ^ (k + 1) ≤ 2 / 2 ^ k := by
    have : (1 : ℝ) / 2 ^ (k + 1) = 2 / 2 ^ k / 4 := by ring
    have : (0 : ℝ) < 2 / 2 ^ k := by positivity
    linarith
  linarith

end number_field_discriminant_height_bounds
