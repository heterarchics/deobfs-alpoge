module

public import Proofs.automorphism_energy
public import Proofs.height_function_structure
public import Proofs.reduction_distance_bounds
public import Proofs.floor_round_down
public import Proofs.tower_product_exp_bound
public import Proofs.group_action_independence
public import Proofs.finset_sum_pair_ops

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.sieve_data_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {c : ℕ} {B : ℝ}
  (R : sieve_data_structure_spectral_character_approximation w sc c B)

theorem map_zero_is_zero_sieve_independence_approximation (w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L) : proj_onto_set (0 : w.W.M.F) = 0 := by
  refine (zero_iff_projection_zero (0 : w.W.M.F)).1 fun p _ => ?_
  simp [inner_product_form, norm_from_origin, dist_comm]

theorem exp_nine_lt_ten_thousand : Real.exp 9 < 10 ^ 4 := by
  have h := Real.exp_one_lt_d9
  have h_sub_ne_zero : Real.exp 9 = Real.exp 1 ^ 9 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h_sub_ne_zero]
  calc Real.exp 1 ^ 9 < 2.7182818286 ^ 9 := by gcongr
    _ < 10 ^ 4 := by norm_num

theorem approximation_height_and_error_bound (hc : 1 ≤ c) (norm_inv_two_complex_le_one : 2 ≤ c) {m q : ℕ} [NeZero q] {a : bounded_measurable_function L} {X : product_finite_type → vec_mod_q w.D q}
    (ta : chain_and_tails_property w sc c B m a) (hq : is_admissible_packing w sc m q) (hX : uniform_random_variable X) (hd : 9 * (Fintype.card w.D : ℝ) ≤ sc.T)
    (y : w.W.M.F) (hy : dist y (R.sieve_map_definition a q X) ≤ sc.e / sc.T ^ 2) :
    norm_from_origin y ≤ sc.T / 2 ∧ norm_from_origin (proj_onto_set y) ≤ 10 * (sc.e * sc.T ^ 2) := by
  have hT : 100 ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have he0 := sc.chain_edge_lengths_positive
  have iterated_tower_bounds_2 : (1 : ℝ) ≤ sc.T ^ 2 := one_le_pow₀ (by linarith)
  have hx2 := R.norm_sq_bound_single hc norm_inv_two_complex_le_one ta hq hX
  have hxn : 0 ≤ norm_from_origin (R.sieve_map_definition a q X) := dist_nonneg
  have hx : norm_from_origin (R.sieve_map_definition a q X) ≤ 0.48 * sc.T := by
    by_contra hh
    push_neg at hh
    nlinarith
  have distance_triangle_ineq : norm_from_origin y ≤ dist y (R.sieve_map_definition a q X) + norm_from_origin (R.sieve_map_definition a q X) := dist_triangle _ _ _
  have hp0 : proj_onto_set (R.sieve_map_definition a q X) = 0 := (zero_iff_projection_zero _).1 (R.apply_satisfies X ta hq hX)
  have hp := weighted_triple_approximation.norm_of_projection_le_self y (R.sieve_map_definition a q X)
  rw [hp0] at hp
  have hz : norm_from_origin (0 : w.W.M.F) = 0 := dist_self _
  have he1 : sc.e ≤ 0.01 := sc.linear_log_cubic_bound.trans (by rw [div_le_iff₀ valuation_subring_integral]; linarith)
  have h_et_bound : sc.e / sc.T ^ 2 ≤ sc.e := div_le_self he0.le iterated_tower_bounds_2
  have e_le_e_times_t2 : sc.e ≤ sc.e * sc.T ^ 2 := le_mul_of_one_le_right he0.le iterated_tower_bounds_2
  constructor
  · linarith
  · linarith

theorem rational_approximation_vanishes {m q : ℕ} [NeZero q] {b : bounded_measurable_function L} {X : product_finite_type → vec_mod_q w.D q} (tb : chain_and_tails_property w sc c B m b)
    (hq : is_admissible_packing w sc m q) (hX : uniform_random_variable X) : (R.sieve_map_definition b q X).step_mean = 0 := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have ht := (R.h_main_bound_8 m (fun _ : Unit => b) (fun _ => q) (fun _ => X) (fun _ => 1) (by simpa using hT)
    (fun _ => tb) (fun _ => hq) (fun _ => hX) (fun _ => le_rfl)).1
  rwa [modular_pair_constructions.finprod_single (Finset.mem_univ ()) (fun j _ hj => absurd (Subsingleton.elim j ()) hj), one_smul] at ht

theorem dist_bounded_by_error_times_scale (hc : 1 ≤ c) (norm_inv_two_complex_le_one : 2 ≤ c) {g : Parameters} {m q : ℕ} [NeZero q] {b : bounded_measurable_function L}
    {X : product_finite_type → vec_mod_q w.D q} (hb : bounded_measurable_function.is_pull_family g m b) (tb : chain_and_tails_property w sc c B m b)
    (fg_top_has_transcendence_basis : chain_and_tails_property w sc c B m (floor_round_down_discretization.round_down_family ⟨sc.e, sc.chain_edge_lengths_positive.le⟩ b)) (hq : is_admissible_packing w sc m q) (hX : uniform_random_variable X)
    (hA : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * m * (g.K * g.η) ≤ sc.T ^ 4) :
    dist (R.sieve_map_definition b q X) (R.sieve_map_definition (floor_round_down_discretization.round_down_family ⟨sc.e, sc.chain_edge_lengths_positive.le⟩ b) q X) ≤ 2 * (sc.e * sc.T ^ 2) := by
  have h1 := R.dist_bound_two_elements hc norm_inv_two_complex_le_one tb fg_top_has_transcendence_basis hq hX
  have h2 := floor_round_down_discretization.rounding_error_bound_floor_round_down_discretization hb (ε := ⟨sc.e, sc.chain_edge_lengths_positive.le⟩) sc.chain_edge_lengths_positive
  have h3 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * m * (((⟨sc.e, sc.chain_edge_lengths_positive.le⟩ : ℝ≥0) : ℝ)) ^ 2 * (g.K * g.η) ≤
      (sc.e * sc.T ^ 2) ^ 2 := by
    show (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * m * sc.e ^ 2 * (g.K * g.η) ≤ (sc.e * sc.T ^ 2) ^ 2
    calc (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * m * sc.e ^ 2 * (g.K * g.η)
        = sc.e ^ 2 * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * m * (g.K * g.η)) := by ring
      _ ≤ sc.e ^ 2 * sc.T ^ 4 := mul_le_mul_of_nonneg_left hA (sq_nonneg _)
      _ = (sc.e * sc.T ^ 2) ^ 2 := by ring
  have he0 := sc.chain_edge_lengths_positive
  have h4 : √(energy_form m b (floor_round_down_discretization.round_down_family ⟨sc.e, sc.chain_edge_lengths_positive.le⟩ b)) ≤ sc.e * sc.T ^ 2 := by
    calc √(energy_form m b (floor_round_down_discretization.round_down_family ⟨sc.e, sc.chain_edge_lengths_positive.le⟩ b)) ≤ √((sc.e * sc.T ^ 2) ^ 2) :=
          Real.sqrt_le_sqrt (h2.trans h3)
      _ = sc.e * sc.T ^ 2 := Real.sqrt_sq (by positivity)
  linarith

theorem height_and_degree_upper_bounds (g : Parameters) (hc : 1 ≤ c) (hY : sc.lo ≤ sc.Y) (hg : w.full_approximation_property_field_sieve_construction c sc g) {m₀ q₀ : ℕ}
    (hA₀ : is_admissible_packing w sc m₀ q₀) :
    (g.K : ℝ) ≤ sc.T ∧ (g.K : ℝ) * g.η ≤ sc.T ∧ (sc.n : ℝ) * (c * (c + 1) * Real.log sc.T) ≤ sc.T ∧
      (sc.n : ℝ) ≤ sc.T ∧ 9 * (Fintype.card w.D : ℝ) ≤ sc.T := by
  obtain ⟨⟨⟨-, -⟩, hK, k_eta_bound_2, h_bound_122, term_rcuemq, -, -, -, -⟩, -⟩ := hg
  have hT : 100 ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hlo : sc.T ^ (c * (c + 1)) ≤ sc.lo := by
    have h1 : (sc.T ^ c * sc.T) ^ c ≤ (g.β * sc.T) ^ c :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h_bound_122 valuation_subring_integral.le) c
    have h2 : (sc.T ^ c * sc.T) ^ c = sc.T ^ (c * (c + 1)) := by
      rw [← pow_succ, ← pow_mul, mul_comm]
    linarith
  have h_lo_le_one : 1 ≤ sc.lo := le_trans (one_le_pow₀ (by linarith)) hlo
  have h_lo_nonneg_2 : 0 < sc.lo := by linarith
  have h_log_abs_norm : 9 ≤ 2 * Real.log sc.T := by
    have h1 : Real.exp 9 ≤ sc.T ^ 2 := by nlinarith [exp_nine_lt_ten_thousand]
    have h2 := Real.log_le_log (Real.exp_pos 9) h1
    rw [Real.log_exp, Real.log_pow] at h2
    push_cast at h2
    linarith
  have hcc : (2 : ℝ) ≤ c * (c + 1) := by nlinarith
  have log_inequality_2 : c * (c + 1) * Real.log sc.T ≤ Real.log sc.lo := by
    have h := Real.log_le_log (by positivity) hlo
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  have h_log_nonneg_30 : 0 ≤ Real.log sc.T := by linarith
  have h_log_nine_le_eight : 9 ≤ c * (c + 1) * Real.log sc.T := by nlinarith
  have h_log_y_eq : c * (c + 1) * Real.log sc.T ≤ Real.log sc.Y := log_inequality_2.trans (Real.log_le_log h_lo_nonneg_2 hY)
  have hn : (sc.n : ℝ) * (c * (c + 1) * Real.log sc.T) ≤ sc.T :=
    (mul_le_mul_of_nonneg_left h_log_y_eq (Nat.cast_nonneg _)).trans sc.log_bound_34
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have norm_eq_self_2 : (sc.n : ℝ) ≤ sc.T := by nlinarith
  have k_eta_bound : (g.K : ℝ) * g.η ≤ sc.T := by
    have := Real.log_le_log (Real.exp_pos _) k_eta_bound_2
    rw [Real.log_exp] at this
    linarith [Real.log_le_sub_one_of_pos valuation_subring_integral]
  have hd : 9 * (Fintype.card w.D : ℝ) ≤ sc.T := by
    obtain ⟨integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one⟩ := hA₀
    have h_r_bound_le_qy : 1 ≤ sc.Y ^ m₀ := one_le_pow₀ (by linarith)
    have hq : sc.lo ≤ (q₀ : ℝ) := by nlinarith
    have hlq : 9 ≤ Real.log q₀ := by
      have := Real.log_le_log h_lo_nonneg_2 hq
      linarith
    have moller_character_formula : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    nlinarith
  exact ⟨hK, k_eta_bound, hn, norm_eq_self_2, hd⟩

theorem existence_of_small_covering_set (g : Parameters) (hc : 1 ≤ c) (norm_inv_two_complex_le_one : 2 ≤ c) (he : (sc.T ^ c)⁻¹ ≤ sc.e) (hY : sc.lo ≤ sc.Y) (hg : w.full_approximation_property_field_sieve_construction c sc g) (hB : g.β * sc.T ≤ B) :
    ∃ (ι : Type) (_ : Fintype ι) (ℓ : ι → w.W.M.F × w.W.M.F), (Fintype.card ι : ℝ) ≤ Real.exp (sc.T ^ 4) ∧
      (∀ i, w.IsRat (ℓ i).1 sc.G sc.G ∧ w.IsRat (ℓ i).2 sc.G sc.G ∧ norm_from_origin (ℓ i).1 ≤ sc.T / 2 ∧ norm_from_origin (ℓ i).2 ≤ sc.T / 2 ∧
        norm_from_origin (proj_onto_set (ℓ i).1) ≤ 10 * (sc.e * sc.T ^ 2) ∧ norm_from_origin (proj_onto_set (ℓ i).2) ≤ 10 * (sc.e * sc.T ^ 2)) ∧
      ∀ (m q : ℕ) [NeZero q] (a a' : bounded_measurable_function L) (X : product_finite_type → vec_mod_q w.D q), 1 ≤ m → m ≤ sc.n → bounded_measurable_function.is_pull_family g m a →
        bounded_measurable_function.is_pull_family g m a' → is_admissible_packing w sc m q → uniform_random_variable X →
        (R.sieve_map_definition a q X, R.sieve_map_definition a' q X) ∈ perturbed_pair_set w.toExt ℓ (10 * (sc.e * sc.T ^ 2)) := by
  classical
  by_cases hex : ∃ m q : ℕ, q ≠ 0 ∧ is_admissible_packing w sc m q
  swap
  · refine ⟨Empty, inferInstance, Empty.elim, by simp; positivity, fun i => i.elim, ?_⟩
    intro m q _ a a' X _ _ _ _ hq _
    exact absurd ⟨m, q, NeZero.ne q, hq⟩ hex
  obtain ⟨m₀, q₀, -, hA₀⟩ := hex
  obtain ⟨hK, k_eta_bound, hn, norm_eq_self_2, hd⟩ := height_and_degree_upper_bounds g hc hY hg hA₀
  have hT : 100 ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have he0 := sc.chain_edge_lengths_positive
  have h_extra_35 : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank ℚ L, ← NumberField.RingOfIntegers.rank L,
      Module.finrank_eq_card_basis (w.basis_poly_term 1)]
  set ε : ℝ≥0 := ⟨sc.e, sc.chain_edge_lengths_positive.le⟩ with hε
  set N : ℕ := ⌊ε⁻¹⌋₊ with card_def_x
  have hN : (N : ℝ) ≤ sc.T ^ c := by
    have h1 : (N : ℝ) ≤ ((ε⁻¹ : ℝ≥0) : ℝ) := by exact_mod_cast Nat.floor_le bot_le
    have h2 : ((ε⁻¹ : ℝ≥0) : ℝ) = sc.e⁻¹ := by rw [NNReal.coe_inv]; rfl
    have h3 : sc.e⁻¹ ≤ sc.T ^ c := by
      have := inv_anti₀ (by positivity) he
      rwa [inv_inv] at this
    linarith
  set Q : ℕ := ⌊Real.exp sc.T⌋₊ with hQ
  let C := (L ≃ₐ[ℚ] L) → Fin sc.n → Fin g.K → Fin (N + 1)
  let Spec : C × C × Fin (Q + 1) → w.W.M.F × w.W.M.F → Prop := fun i p =>
    w.IsRat p.1 sc.G sc.G ∧ w.IsRat p.2 sc.G sc.G ∧ norm_from_origin p.1 ≤ sc.T / 2 ∧ norm_from_origin p.2 ≤ sc.T / 2 ∧
      norm_from_origin (proj_onto_set p.1) ≤ 10 * (sc.e * sc.T ^ 2) ∧ norm_from_origin (proj_onto_set p.2) ≤ 10 * (sc.e * sc.T ^ 2) ∧
      ∃ (m : ℕ) (a a' : bounded_measurable_function L) (X : product_finite_type → vec_mod_q w.D ((i.2.2 : ℕ) + 1)), 1 ≤ m ∧ m ≤ sc.n ∧ bounded_measurable_function.is_pull_family g m a ∧
        bounded_measurable_function.is_pull_family g m a' ∧ is_admissible_packing w sc m ((i.2.2 : ℕ) + 1) ∧ uniform_random_variable X ∧ floor_round_down_discretization.sign_to_pair g sc.n N ε a = i.1 ∧
        floor_round_down_discretization.sign_to_pair g sc.n N ε a' = i.2.1 ∧
        dist p.1 (R.sieve_map_definition (floor_round_down_discretization.round_down_family ε a) ((i.2.2 : ℕ) + 1) X) ≤ sc.e / sc.T ^ 2 ∧
        dist p.2 (R.sieve_map_definition (floor_round_down_discretization.round_down_family ε a') ((i.2.2 : ℕ) + 1) X) ≤ sc.e / sc.T ^ 2
  let ℓ : C × C × Fin (Q + 1) → w.W.M.F × w.W.M.F := fun i =>
    if h : ∃ p, Spec i p then h.choose else (0, 0)
  have hℓ : ∀ i, (∃ p, Spec i p) → Spec i (ℓ i) := fun i h => by
    simp only [ℓ, dif_pos h]
    exact h.choose_spec
  have iterated_tower_bounds_2 : (1 : ℝ) ≤ sc.T ^ 2 := one_le_pow₀ (by linarith)
  have h_j_bound_2 : sc.e / sc.T ^ 2 ≤ sc.e * sc.T ^ 2 :=
    (div_le_self he0.le iterated_tower_bounds_2).trans (le_mul_of_one_le_right he0.le iterated_tower_bounds_2)
  refine ⟨C × C × Fin (Q + 1), inferInstance, ℓ, ?_, ?_, ?_⟩
  ·
    have hcard : Fintype.card (C × C × Fin (Q + 1)) =
        (((N + 1) ^ g.K) ^ sc.n) ^ Fintype.card (L ≃ₐ[ℚ] L) * (((N + 1) ^ g.K) ^ sc.n) ^ Fintype.card (L ≃ₐ[ℚ] L) *
          (Q + 1) := by
      simp only [C, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, mul_assoc]
    rw [hcard]
    exact tower_product_exp_bound.card_D_le_S hT hc hK (by rw [h_extra_35]; exact hd) hn hN
  · intro i
    by_cases h : ∃ p, Spec i p
    · obtain ⟨h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, -⟩ := hℓ i h
      exact ⟨h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy⟩
    · have h0 : ℓ i = (0, 0) := by simp only [ℓ, dif_neg h]
      have hz : norm_from_origin (0 : w.W.M.F) = 0 := dist_self _
      have hr : w.IsRat (0 : w.W.M.F) sc.G sc.G :=
        (Ext.IsRat.zero_2 (h := w.toExt)).mono (by linarith [sc.t_upper_bound]) (by linarith [sc.t_upper_bound])
      rw [h0]
      simp only [map_zero_is_zero_sieve_independence_approximation w, hz]
      exact ⟨hr, hr, by linarith, by linarith, by positivity, by positivity⟩
  · intro m q _ a a' X hm hmn ha ha' hq hX
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne q)
    have hk : k < Q + 1 := by
      have moller_column_decomposition : (1 : ℝ) ≤ Fintype.card w.D := by
        rw [← h_extra_35]
        exact_mod_cast Fintype.card_pos
      have h0 : 0 ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
        Real.log_nonneg (by push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
      have hl : Real.log ((k + 1 : ℕ) : ℝ) ≤ sc.T := by
        have := hq.2
        nlinarith
      have hle : ((k + 1 : ℕ) : ℝ) ≤ Real.exp sc.T := by
        rw [← Real.exp_log (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))]
        exact Real.exp_le_exp.2 hl
      have : k + 1 ≤ Q := Nat.le_floor hle
      omega
    have ta : chain_and_tails_property w sc c B m a := ⟨hm, hmn, g, hg, hB, ha⟩
    have chain_tails_property : chain_and_tails_property w sc c B m a' := ⟨hm, hmn, g, hg, hB, ha'⟩
    have t0 : chain_and_tails_property w sc c B m (floor_round_down_discretization.round_down_family ε a) := ⟨hm, hmn, g, hg, hB, floor_round_down_discretization.round_down_preserves_condition ε ha⟩
    have h_t_nonneg : chain_and_tails_property w sc c B m (floor_round_down_discretization.round_down_family ε a') := ⟨hm, hmn, g, hg, hB, floor_round_down_discretization.round_down_preserves_condition ε ha'⟩
    let i : C × C × Fin (Q + 1) := (floor_round_down_discretization.sign_to_pair g sc.n N ε a, floor_round_down_discretization.sign_to_pair g sc.n N ε a', ⟨k, hk⟩)
    have hi : ∃ p, Spec i p := by
      obtain ⟨y, hyr, h_directed⟩ := R.approx X t0 hq hX
      obtain ⟨y', witte_vec_coeff_map, span_inner_product⟩ := R.approx X h_t_nonneg hq hX
      obtain ⟨n1, p1⟩ := R.approximation_height_and_error_bound hc norm_inv_two_complex_le_one t0 hq hX hd y h_directed
      obtain ⟨composite_ceil, p2⟩ := R.approximation_height_and_error_bound hc norm_inv_two_complex_le_one h_t_nonneg hq hX hd y' span_inner_product
      exact ⟨(y, y'), hyr, witte_vec_coeff_map, n1, composite_ceil, p1, p2, m, a, a', X, hm, hmn, ha, ha', hq, hX, rfl, rfl, h_directed, span_inner_product⟩
    obtain ⟨-, -, -, -, -, -, m₁, a₁, a₁', X₁, -, hm₁, ha₁, coeff_a1_prime, -, hX₁, hc₁, tag_minus_scaled_lt_c, hd₁, h_respects_complexes_2⟩ := hℓ i hi
    have he₁ : floor_round_down_discretization.round_down_family ε a₁ = floor_round_down_discretization.round_down_family ε a := floor_round_down_discretization.equal_indices_implies_equal_rounded le_rfl ha₁ ha hm₁ hmn hc₁
    have e1_eq_max : floor_round_down_discretization.round_down_family ε a₁' = floor_round_down_discretization.round_down_family ε a' :=
      floor_round_down_discretization.equal_indices_implies_equal_rounded le_rfl coeff_a1_prime ha' hm₁ hmn tag_minus_scaled_lt_c
    rw [he₁] at hd₁
    rw [e1_eq_max] at h_respects_complexes_2
    obtain ⟨γ, hγ⟩ := conj' hX₁.1 hX.1 (fun x => (hX₁.2 x).trans (hX.2 x).symm)
    have alg_hom_result : γ • R.sieve_map_definition (floor_round_down_discretization.round_down_family ε a) (k + 1) X₁ = R.sieve_map_definition (floor_round_down_discretization.round_down_family ε a) (k + 1) X := by
      rw [R.eqv t0 hq γ X₁ hX₁, hγ]
    have h_trans_bound : γ • R.sieve_map_definition (floor_round_down_discretization.round_down_family ε a') (k + 1) X₁ = R.sieve_map_definition (floor_round_down_discretization.round_down_family ε a') (k + 1) X := by
      rw [R.eqv h_t_nonneg hq γ X₁ hX₁, hγ]
    have hA : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * m * (g.K * g.η) ≤ sc.T ^ 4 := by
      have h_nonneg_product_38 : 0 ≤ (g.K : ℝ) * g.η := mul_nonneg (Nat.cast_nonneg _) g.h_eta_pos_4.le
      have h_applied_8 : (m : ℝ) ≤ sc.T := le_trans (by exact_mod_cast hmn) norm_eq_self_2
      have h_moller : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ sc.T := by
        rw [h_extra_35]
        linarith
      have h1 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * m * (g.K * g.η) ≤ sc.T * sc.T * sc.T :=
        mul_le_mul (mul_le_mul h_moller h_applied_8 (Nat.cast_nonneg _) valuation_subring_integral.le) k_eta_bound h_nonneg_product_38 (by positivity)
      have h2 : sc.T * sc.T * sc.T ≤ sc.T ^ 4 := by
        have : sc.T ^ 3 ≤ sc.T ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
        calc sc.T * sc.T * sc.T = sc.T ^ 3 := by ring
          _ ≤ sc.T ^ 4 := this
      linarith
    have hpos : 0 ≤ sc.e * sc.T ^ 2 := by positivity
    refine ⟨R.rational_approximation_vanishes ta hq hX, R.rational_approximation_vanishes chain_tails_property hq hX, i, γ, ?_, ?_⟩
    · calc dist (R.sieve_map_definition a (k + 1) X) (γ • (ℓ i).1)
          ≤ dist (R.sieve_map_definition a (k + 1) X) (R.sieve_map_definition (floor_round_down_discretization.round_down_family ε a) (k + 1) X) +
              dist (R.sieve_map_definition (floor_round_down_discretization.round_down_family ε a) (k + 1) X) (γ • (ℓ i).1) := dist_triangle _ _ _
        _ ≤ 2 * (sc.e * sc.T ^ 2) + sc.e / sc.T ^ 2 := by
          gcongr
          · exact R.dist_bounded_by_error_times_scale hc norm_inv_two_complex_le_one ha ta t0 hq hX hA
          · rw [← alg_hom_result, _root_.dist_smul, dist_comm]
            exact hd₁
        _ ≤ 10 * (sc.e * sc.T ^ 2) := by linarith
    · calc dist (R.sieve_map_definition a' (k + 1) X) (γ • (ℓ i).2)
          ≤ dist (R.sieve_map_definition a' (k + 1) X) (R.sieve_map_definition (floor_round_down_discretization.round_down_family ε a') (k + 1) X) +
              dist (R.sieve_map_definition (floor_round_down_discretization.round_down_family ε a') (k + 1) X) (γ • (ℓ i).2) := dist_triangle _ _ _
        _ ≤ 2 * (sc.e * sc.T ^ 2) + sc.e / sc.T ^ 2 := by
          gcongr
          · exact R.dist_bounded_by_error_times_scale hc norm_inv_two_complex_le_one ha' chain_tails_property h_t_nonneg hq hX hA
          · rw [← h_trans_bound, _root_.dist_smul, dist_comm]
            exact h_respects_complexes_2
        _ ≤ 10 * (sc.e * sc.T ^ 2) := by linarith

end spectral_character_approximation.sieve_data_structure_spectral_character_approximation
