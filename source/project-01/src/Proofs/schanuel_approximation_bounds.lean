module

public import Proofs.shifted_submodule_measure
public import Proofs.rational_approximation_shadow
public import Proofs.rational_lift_approximation
public import Proofs.eventual_approximation_bounds
public import Proofs.lattice_equidistribution
public import Proofs.predicate_step_reduction
public import Proofs.sieving_step_error_control

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.schanuel_constants_2
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space

section step_finite_decomposition
variable [K : growth_parameters] {A : adelic_structure} {d : entropy_structure A} {C : ℝ} {n C₀ : ℕ}

theorem g_lift_monotone {a a' c c' : ℕ} (ha : a' ≤ a) (hc : c ≤ c') : ∀ᶠ s : Sc in good_filter,
    (bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) a ≤ (bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) a' ∧ s.lam ^ c ≤ s.lam ^ c' := by
  filter_upwards [seqs_positive_antitone, eventually_t_le_lam_le_J] with s h₁ h₂
  exact ⟨h₁.2.1 ha, pow_le_pow_right₀ (by linarith [h₂.1, h₂.2.1]) hc⟩

theorem eventually_rational_approximation_property_probabilistic_independence_bounds_2.mono {j a a' c c' : ℕ} (h : eventually_rational_approximation_property_probabilistic_independence_bounds_2 d n C₀ j a c) (ha : a' ≤ a) (hc : c ≤ c') :
    eventually_rational_approximation_property_probabilistic_independence_bounds_2 d n C₀ j a' c' := by
  filter_upwards [h, g_lift_monotone ha hc] with s H m 𝒮 V hV hb
  obtain ⟨y, hy, hl⟩ := H 𝒮 V hV hb
  exact ⟨y, hy.mono le_rfl m.2, hl.mono m.1 m.1⟩

theorem eventually_approx_in_range.mono {C₁ : ℝ} {j a c c' : ℕ} (h : eventually_approx_in_range d n C₀ C₁ j a c) (hc : c ≤ c') :
    eventually_approx_in_range d n C₀ C₁ j a c' := by
  filter_upwards [h, g_lift_monotone (le_refl a) hc] with s H m 𝒮 z h₁ h₂ L hL
  obtain ⟨y, hy, hl⟩ := H 𝒮 z h₁ h₂ L hL
  exact ⟨y, hy.mono le_rfl (by linarith [m.2]), hl⟩

def recurrence_seq : ℕ → ℕ
  | 0 => 0
  | j + 1 => 2 * recurrence_seq j + 1729
omit K in
theorem recurrence_closed_form (j : ℕ) : recurrence_seq j + 1729 = 1729 * 2 ^ j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [recurrence_seq, pow_succ]; omega

variable [bounded_by_m (n : ℝ)] [bounded_by_m (C₀ : ℝ)] [bounded_by_m C]

theorem bound_schanuel_constants_2_2 (hA : d.good_curve_structure C) (h₀ : 10 ≤ C₀) :
    ∀ j ≤ n, ∀ a, 1755 ^ j * (a + 3) ≤ K.al → recurrence_seq j ≤ K.be → eventually_rational_approximation_property_probabilistic_independence_bounds_2 d n C₀ j a (recurrence_seq j) := by
  intro j
  induction j with
  | zero => exact fun _ a _ _ => base_case_predicate hA a
  | succ j ih =>
    intro hj a₅ implies_hecke_eigenvec_and_sl2_triple_3 hbe
    have pos : 1 ≤ 1755 ^ j := Nat.one_le_pow _ _ (by norm_num)
    have e : 1755 ^ (j + 1) * (a₅ + 3) = 1755 ^ j * (1755 * a₅ + 5265) := by ring
    have low : 1755 * a₅ + 5265 ≤ K.al := (Nat.le_mul_of_pos_left _ pos).trans (e ▸ implies_hecke_eigenvec_and_sl2_triple_3)
    rw [recurrence_seq] at hbe ⊢
    obtain ⟨a₄, e₄, h₅⟩ := step_2a5_reduction hA h₀ hj a₅ (by omega)
    obtain ⟨a₃, e₃, h₄⟩ := step_5a17_reduction hA h₀ hj a₄ (by omega)
    obtain ⟨a₂, e₂, h₃⟩ := main_comparison hA h₀ hj a₃ (by omega)
    obtain ⟨a₁, e₁, h₂⟩ := computable_binary_composition_computable_function_closure_5 hA h₀ hj a₂ (by omega)
    have hc := ih (Nat.le_of_lt hj) a₁ ((Nat.mul_le_mul_left _ (by omega)).trans (e ▸ implies_hecke_eigenvec_and_sl2_triple_3)) (by omega)
    obtain ⟨c₂, f₂, k₂⟩ := h₂ (recurrence_seq j) (by omega)
    obtain ⟨c₃, f₃, k₃⟩ := h₃ c₂ (by omega)
    obtain ⟨c₄, f₄, k₄⟩ := h₄ c₃ (by omega)
    obtain ⟨h_witness_38, f₅, h5_witness⟩ := h₅ c₄ (by omega)
    exact (h5_witness (k₄ (k₃ (k₂ hc)) (hc.mono (by omega) (by omega)))).mono le_rfl (by omega)

theorem bound_schanuel_constants_2_3 (hA : d.good_curve_structure C) (h₀ : 10 ≤ C₀) (C₁ : ℝ) [bounded_by_m C₁] :
    ∀ j ≤ n, ∀ a, 1755 ^ j * (a + 12) ≤ K.al → recurrence_seq j + 225 ≤ K.be → eventually_approx_in_range d n C₀ C₁ j a (recurrence_seq j + 224) := by
  intro j
  induction j with
  | zero => exact fun _ a _ _ => (sieve_base_level_zero hA h₀ C₁ a).mono (Nat.zero_le _)
  | succ j ih =>
    intro hj a' implies_hecke_eigenvec_and_sl2_triple_3 hbe
    have pos : 1 ≤ 1755 ^ j := Nat.one_le_pow _ _ (by norm_num)
    have e : 1755 ^ (j + 1) * (a' + 12) = 1755 ^ j * (1755 * a' + 21060) := by ring
    have low : 1755 * a' + 21060 ≤ K.al := (Nat.le_mul_of_pos_left _ pos).trans (e ▸ implies_hecke_eigenvec_and_sl2_triple_3)
    have hS : recurrence_seq (j + 1) = 2 * recurrence_seq j + 1729 := rfl
    obtain ⟨a, a_prime_decomposition, h⟩ := G_map hA h₀ C₁ hj a' (by omega)
    have h₁ := bound_schanuel_constants_2_2 hA h₀ (j + 1) hj a ((Nat.mul_le_mul_left _ (by omega)).trans implies_hecke_eigenvec_and_sl2_triple_3) (by omega)
    have h₂ := ih (Nat.le_of_lt hj) a ((Nat.mul_le_mul_left _ (by omega)).trans (e ▸ implies_hecke_eigenvec_and_sl2_triple_3)) (by omega)
    obtain ⟨c, aeval_tower_composition_algebra_tower_analytic_eval, hc⟩ := h (recurrence_seq (j + 1)) (by omega)
    exact aeval_tower_composition_algebra_tower_analytic_eval ▸ hc h₁ (h₂.mono (by omega))

theorem eventual_bound (hA : d.good_curve_structure C) (h₀ : 10 ≤ C₀) (C₁ : ℝ) [bounded_by_m C₁] (implies_hecke_eigenvec_and_sl2_triple_3 : 17 * 1755 ^ n ≤ K.al)
    {c : ℕ} (hc : 1729 * 2 ^ n ≤ c) (hbe : c ≤ K.be) : ∀ᶠ s : Sc in good_filter, ∀ j : Fin n,
    ∀ (𝒮 : bounded_height_framework_2.schanuel_constants_2.smooth_nonvanishing_theta_structure A n C₀ s) (z : ℝ), 10 * s.sc_log_nat_ceil_bound n C₀ ≤ z → z ≤ C₁ * s.J →
      bounded_height_framework_2.schanuel_constants_2.rat_approx_at_scale d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) z ((bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) 5) ((bounded_height_framework_2.schanuel_constants_2.ratio_mod_p s) * ((j : ℕ) + 1 : ℕ) * z + s.lam ^ c) := by
  refine eventually_all.2 fun j => ?_
  have h₁ : 1755 ^ ((j : ℕ) + 1) ≤ 1755 ^ n := Nat.pow_le_pow_right (by norm_num) j.2
  have h₂ : 2 ^ ((j : ℕ) + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) j.2
  have h₃ := recurrence_closed_form ((j : ℕ) + 1)
  exact (bound_schanuel_constants_2_3 hA h₀ C₁ (j + 1) j.2 5 (by omega) (by omega)).mono (by omega)
end step_finite_decomposition

open Classical in
def house_bound_automorphism {A : adelic_structure} (d : entropy_structure A)
    (Q : ∀ (p : Nat.Primes) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), combinatorial_structure_probabilistic_independence_bounds_2 (p := p) (A.res p) n η Λ → Prop)
    (n C₀ : ℕ) (C₁ : ℝ) (b C : ℕ) (J t : ℝ) : Prop :=
    ∀ Λ : Finset ℝ, (∀ l ∈ Λ, t ^ b / 2 ≤ l ∧ l ≤ t ^ b) →
    (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hi_embedding (t⁻¹ ^ 2) l ≤ lo (t⁻¹ ^ 2) l') →
    ∃ 𝒥 : ∀ p : Nat.Primes, J ^ C₀ ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ C₀ →
        combinatorial_structure_probabilistic_independence_bounds_2 (p := p) (A.res p) n (t⁻¹ ^ 2) Λ,
      (∀ p h h', (𝒥 p h h').variance_and_distance_property ∧ Q p _ _ _ (𝒥 p h h')) ∧
      ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : product_finite_type → ℤ), C * t ≤ z → z ≤ C₁ * J → distribution_approximation J z L →
        ∃ (y : A.M.F) (option_condition : Finset ℕ), A.finite_step_range_condition y ∧ y.step_mean = 0 ∧
          y.step (t + 2) = ⊥ ∧ y.step (-(t + 2)) = ⊤ ∧
          d.D y ≤ (1 + 3 / √t) * (j + 1) * lo (t⁻¹ ^ 2) l * eval_option_pl_u (t⁻¹ ^ 2) * z +
            t ^ C ∧
          (option_condition.card : ℝ) ≤ t⁻¹ ^ 5 *
            ((Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime).card ∧
          ∀ (p : Nat.Primes) h h', p.1 ∉ option_condition → ∀ (E : product_finite_type → ZMod ((p : ℕ) ^ n)) (I : Finset pair_index_type_entropy_decomposition_determinant), proper_analytic_action_data E →
            tree_node_tree_pullback_submodule.is_pull_family (Setoid.ker E) I → tree_node_tree_pullback_submodule.is_pull_family (Setoid.ker L) I →
            approx_probability I (fun ω => E ω ≠ L ω) ≤ J⁻¹ ^ 4 →
            dist (A.fiber_map_x p y) ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 = (l, j) then 1 else 0) ≤
              2 * t⁻¹ ^ 5

theorem sieve_parametrized_bound {A : adelic_structure} (d : entropy_structure A) {C : ℝ} (h : d.good_curve_structure C) {n C₀ m b c : ℕ} {C₁ J t : ℝ} (h₀ : 10 ≤ C₀)
    (extended_model : n ≤ m) (c0_le_m : C₀ ≤ m) (h_c1_le_m : C₁ ≤ m) (floor_scaled_decay : C ≤ m) (hb : 17 * 1755 ^ n + m + 5 ≤ b)
    (hc : 1729 * 2 ^ n ≤ c)
    (hT : 10 ^ 6 * ((m : ℝ) + 1) ^ 3 ≤ t) (h_j_bound_4 : t ^ (b * c) ≤ J) (nonvanishing_log_representation : Real.log J ≤ t) :
    house_bound_automorphism d (fun p _ _ _ 𝒥 => approximation_bound_property_module_map_teichmuller (p := p) 𝒥) n C₀ C₁ b
      (max (b * c) (10 * ((n + 4) * C₀ + 21))) J t := by
  have two : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  let K : growth_parameters := ⟨m, b - 1, c, t, by omega, by omega⟩
  have : bounded_by_m (n : ℝ) := ⟨Nat.cast_le.2 extended_model⟩
  have : bounded_by_m (C₀ : ℝ) := ⟨Nat.cast_le.2 c0_le_m⟩
  have : bounded_by_m C₁ := ⟨h_c1_le_m⟩
  have : bounded_by_m C := ⟨floor_scaled_decay⟩
  have all := eventually_iff_forall_good.1 ((eventual_bound (n := n) h h₀ C₁ (show _ ≤ b - 1 by omega) hc le_rfl).and
    ((triple_bound_on_w_and_v n (C₀ := C₀) (by omega)).and (eventually_t_le_lam_le_J.and (J_dominates_poly_in_lam 2 1 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega))))))
  have computable_height_growth_bound_under_hypotheses : (7 : ℝ) ≤ t := (bound_by_million (by norm_num)).trans hT
  have ht : (3 : ℝ) ≤ t := by linarith
  have left_kernel_of_one_minus_eps : (7 : ℝ) ≤ J :=
    computable_height_growth_bound_under_hypotheses.trans ((le_self_pow₀ (by linarith) (Nat.mul_ne_zero (by omega) (by omega))).trans h_j_bound_4)
  have ok : ∀ l : ℝ, t ^ b / 2 ≤ l → l ≤ t ^ b → growth_parameters.density_condition_good_points_density ⟨J, l⟩ := fun l hl hl' => by
    have house_pow_le_pow_house : t ^ (b - 1) ≤ l :=
      calc t ^ (b - 1) = t ^ (b - 1) * 2 / 2 := by ring
        _ ≤ t ^ (b - 1) * t / 2 := by gcongr; linarith
        _ = t ^ b / 2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        _ ≤ l := hl
    refine ⟨hT, house_pow_le_pow_house, ?_, nonvanishing_log_representation⟩
    calc l ^ c ≤ (t ^ b) ^ c := pow_le_pow_left₀ (le_trans (by positivity) house_pow_le_pow_house) hl' c
      _ ≤ J := by rwa [← pow_mul]
  have H := fun l hl hl' => all ⟨J, l⟩ (ok l hl hl')
  clear all ok hT h_j_bound_4 computable_height_growth_bound_under_hypotheses
  have e_t : ∀ s : Sc, tower_monotonicity_hilbert_irreducibility_nullstellensatz s = t := fun _ => rfl
  intro Λ hΛ hd
  have hη : (0 : ℝ) < t⁻¹ ^ 2 := by positivity
  have eta_bound : t⁻¹ ^ 2 < 1 / 4 := by
    rw [inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]; nlinarith
  have hJC : J ≤ J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
  have ex := fun (p : Nat.Primes) (h₁ : J ^ C₀ ≤ (p : ℕ)) (_ : ((p : ℕ) : ℝ) ≤ 2 * J ^ C₀) =>
    main_covering_existence_module_map_teichmuller (p := p) (A.res p) n _ Λ hη eta_bound (fun l hl => by
      obtain ⟨-, -, ⟨k₁, k₂, -⟩, k₃⟩ := H l (hΛ l hl).1 (hΛ l hl).2
      exact ⟨k₁.trans k₂, by simp only [pow_one] at k₃; linarith⟩) hd
      (by exact_mod_cast (left_kernel_of_one_minus_eps.trans hJC).trans h₁)
  choose 𝒥 hKN S hS using ex
  refine ⟨𝒥, hKN, fun l j z L hz hz' hL => ?_⟩
  obtain ⟨hT, ⟨-, hD, -⟩, ⟨k₁, k₂, -⟩, -⟩ := H l (hΛ l l.2).1 (hΛ l l.2).2
  have hz₀ : 10 * Sc.sc_log_nat_ceil_bound ⟨J, l⟩ n C₀ ≤ z := by
    refine le_trans ?_ hz
    have : ((10 * ((n + 4) * C₀ + 21) : ℕ) : ℝ) ≤ (max (b * c) (10 * ((n + 4) * C₀ + 21)) : ℕ) := by
      exact_mod_cast le_max_right _ _
    have h2 := mul_le_mul_of_nonneg_right this (show 0 ≤ t by linarith)
    simp only [e_t] at hD
    push_cast at h2 ⊢
    linarith
  obtain ⟨y, hy, option_condition, ht_result, cone_satisfaction_2⟩ := hT j (fun p => S p.1 p.2.1 p.2.2 l) z hz₀ hz' L hL
  refine ⟨y, option_condition, hy.fin, hy.mean, hy.range.2 _ (by simp [e_t]), ?_, hy.ht.trans ?_, ht_result, ?_⟩
  · exact top_le_iff.1 (hy.range.1 ▸ y.anti (by simp [e_t]))
  · have h1 : (l : ℝ) ^ c ≤ t ^ max (b * c) (10 * ((n + 4) * C₀ + 21)) :=
      (pow_le_pow_left₀ (by linarith [k₁.trans k₂]) (hΛ l l.2).2 c).trans
        (by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (le_max_left _ _))
    simp only [bounded_height_framework_2.schanuel_constants_2.ratio_mod_p, bounded_height_framework_2.schanuel_constants_2.inv_sq, e_t]
    push_cast
    nlinarith [h1]
  · intro p h₁ h₂ hp E I hE hI hI' hpr
    have not_indep_x : DependsOn (fun ω => E ω ≠ real_span_lie _ L ω) (I : Set pair_index_type_entropy_decomposition_determinant) := fun ω ω' hω => by
      simp only [real_span_lie, depends_on_iff_ker_containment.2 hI hω, depends_on_iff_ker_containment.2 hI' hω]
    have := cone_satisfaction_2 ⟨p, h₁, h₂⟩ hp E ⟨hE, (depends_on_measure_eq_finite_sum not_indep_x).trans_le hpr⟩
    rw [hS p h₁ h₂ l j E hE]
    have h5 : (0 : ℝ) ≤ t⁻¹ ^ 5 := by positivity
    exact this.trans (by simp only [bounded_height_framework_2.schanuel_constants_2.scaled_lambda, e_t]; linarith)

end bounded_height_framework_2.schanuel_constants_2
