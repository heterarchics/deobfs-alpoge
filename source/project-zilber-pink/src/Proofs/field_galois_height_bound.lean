module
public import Proofs.field_galois_weight_data
public import Proofs.lattice_point_sum_bound
public import Proofs.z_function_integrability
public import Proofs.field_orthogonality_existence
public import Proofs.integrability_scaled_bound
public import Proofs.event_probability_bounds
public import Proofs.independent_family_props

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp]
  {N : ℕ} [NeZero N] {algebraic_closure_Q_in_C : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)]
  {signed_divisors : structured_data w sc g c σ₀ σ₁ witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C} {F : Finset (𝓞 L)}

private theorem log_linear_bound_power_decay_estimates {T x : ℝ} (hT : 100 ≤ T) (hx0 : 0 ≤ x) (hx : x ≤ T ^ 62) :
    Real.log (1 + x) ≤ T ^ 2 := by
  have analytic_approx_3 : (1 : ℝ) ≤ T := by linarith
  have valuation_subring_integral : (0 : ℝ) < T := by linarith
  have h1 : 1 + x ≤ T ^ 63 := by
    have : (1 : ℝ) ≤ T ^ 62 := one_le_pow₀ analytic_approx_3
    have h2 : T ^ 63 = T * T ^ 62 := by ring
    nlinarith
  have h3 : Real.log (1 + x) ≤ Real.log (T ^ 63) := Real.log_le_log (by linarith) h1
  rw [Real.log_pow] at h3
  have h4 : Real.log T ≤ T - 1 := Real.log_le_sub_one_of_pos valuation_subring_integral
  push_cast at h3
  nlinarith

private theorem field_discriminant_bound {T β e : ℝ} (hT : 100 ≤ T) (he0 : 0 ≤ e) (he : e ≤ β ^ 2 * T ^ 30) :
    (1 + T) * ((5 + 3 * T) * e) ≤ β ^ 2 * T ^ 40 := by
  have valuation_subring_integral : (0 : ℝ) ≤ T := by linarith
  have h1 : (1 + T) * (5 + 3 * T) ≤ T ^ 10 := by
    have z_sub_x_ne_zero : (100 : ℝ) ^ 8 ≤ T ^ 8 := pow_le_pow_left₀ (by norm_num) hT 8
    have : T ^ 10 = T ^ 8 * T ^ 2 := by ring
    nlinarith
  have hβ : 0 ≤ β ^ 2 * T ^ 30 := by positivity
  calc (1 + T) * ((5 + 3 * T) * e) = ((1 + T) * (5 + 3 * T)) * e := by ring
    _ ≤ T ^ 10 * (β ^ 2 * T ^ 30) := mul_le_mul h1 he he0 (by positivity)
    _ = β ^ 2 * T ^ 40 := by ring

private theorem main_height_bound_existence_field_galois_approximation (linear_recurrence_and_polynomial_bounds : main_construction_data_field_galois_approximation signed_divisors F) (hc : 1000 ≤ c) (sieve_card_bound : w.full_approximation_property_field_sieve_construction c sc g) (p : transcendental_witness L)
    {C : Type} [Fintype C] [Nonempty C] (hC : (Fintype.card C : ℝ) ≤ sc.T) (ul : C → 𝓞 L)
    (hul : Function.Injective fun v => p.1.ι (signed_divisors.τ • ul v)) (h_tau_ne_cn : ∀ v v', signed_divisors.τ • ul v ≠ ((linear_recurrence_and_polynomial_bounds.cN v' : ℤ) : 𝓞 L))
    (house_bound_3 : ∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62)
    (h_discrepancy_bound : ∀ v, probability_x (fun o => w.twisted_module_map 1 (w.elementary_row_map 1 signed_divisors.X (fun o => ul v * w.twisted_module_map 1 (signed_divisors.U (.inr signed_divisors.j)) o)) o ≠
      w.twisted_module_map 1 signed_divisors.X o + ul v * w.twisted_module_map 1 (signed_divisors.U (.inr signed_divisors.j)) o) ≤ (sc.T ^ 901)⁻¹)
    {lo hi : ℝ} (term_sytkvn : g.β ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ g.β * sc.T ^ 2) (h_ball_bound_2 : signed_divisors.parameter_conditions lo hi)
    (h_ratio_in_oval : hi / lo ≤ (Fintype.card C : ℝ) * (1 - 1 / sc.T)) :
    ∃ (T₀ union_finset F₁ : w.W.M.F) (F₂ : C → w.W.M.F) (y : w.W.M.F) (x : C → w.W.M.F) (α₁ α₂ b : ℝ),
      (w.res p).field_map T₀ ⊞₂ (w.res p).field_map union_finset = 0 ∧
      (∀ v, (w.res p).field_map F₁ ⊞₂ (w.res p).field_map (F₂ v) = (w.res p).field_map T₀) ∧
      is_step_function_matrix_step_filtration_foundations y (field_degree_bound_field_galois_approximation sc g) ∧ (∀ v, is_step_function_matrix_step_filtration_foundations (x v) (field_degree_bound_field_galois_approximation sc g)) ∧
      dist y (hi.toNNReal • F₁) ≤ 3 ∧ (∀ v, dist (x v) (lo.toNNReal • F₂ v) ≤ 3) ∧
      α₁ ≤ linear_recurrence_and_polynomial_bounds.D.prime_power_vanishing.local_energy_density (one_point_matrix_matrix_step_filtration_foundations OnePoint.infty) y (field_degree_bound_field_galois_approximation sc g) - linear_recurrence_and_polynomial_bounds.D.prime_power_vanishing.digit_weighted_with_piecewise_gamma ∧
      (∀ v, α₂ ≤ linear_recurrence_and_polynomial_bounds.D.prime_power_vanishing.local_energy_density (toF !![(1 : 𝓞 L), -(signed_divisors.τ • ul v); 0, 1]) (x v) (field_degree_bound_field_galois_approximation sc g)) ∧
      -b ≤ ∑ w', fin_sum_inclusion (linear_recurrence_and_polynomial_bounds.D.z w') union_finset ∧
      hi * b - α₁ - hi / lo * α₂ + (1 + hi / lo) * 3 * (linear_recurrence_and_polynomial_bounds.err / 3) ≤ (5 + 3 * sc.T) * linear_recurrence_and_polynomial_bounds.err := by
  classical
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx_3 : (1 : ℝ) ≤ sc.T := by linarith only [hT]
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith only [hT]
  obtain ⟨-, -, h_bound_114, -⟩ := sieve_card_bound.1.2
  have one_le_exp_beta : 1 ≤ g.β := le_trans (one_le_pow₀ analytic_approx_3) h_bound_114
  have beta_ne_zero : (0 : ℝ) < g.β := by linarith
  have h_lo_le_one : 1 ≤ lo := le_trans one_le_exp_beta term_sytkvn
  have h_lo_nonneg_2 : 0 < lo := by linarith
  have one_le_hi_2 : 1 ≤ hi := le_trans h_lo_le_one hlh
  have h_beta_sq_le_lo : lo ≤ g.β * sc.T ^ 2 := le_trans hlh hhi
  have h_sum_bound_4 := linear_recurrence_and_polynomial_bounds.sc9_nonneg
  obtain ⟨hX, h_prob_bounds, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 signed_divisors.equiv_extension_preserves_injectivity
  obtain ⟨-, w_hu1_result, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_prob_bounds
  have h_obtained_7 : measurable_wrt (w.twisted_module_map 1 (signed_divisors.U (.inr signed_divisors.j))) signed_divisors.T₁ := fun o o' h => by
    simp only [main_construction_data_additive_combinatorics_sieve.twisted_module_map]; rw [signed_divisors.measurable_on_inr signed_divisors.j o o' h]
  obtain ⟨matrix_block_diagonal_support, h_polarization, h_busemann_retraction_2, effective_transfer_property_holds⟩ := orthogonality_scaled_bound.field_element_orthogonality_existence w p signed_divisors.X signed_divisors.T₀ signed_divisors.T₁ signed_divisors.equiv_extension_preserves_injectivity signed_divisors.h_galois_bound_3.2 signed_divisors.card_le_exp_t_2 signed_divisors.card_le_exp_t
    (w.twisted_module_map 1 (signed_divisors.U (.inr signed_divisors.j))) h_obtained_7
  have exp_nilpotent_intertiner : Real.exp sc.T ≤ Real.exp (2 * sc.T) := Real.exp_le_exp.2 (by linarith)
  let f : hp_decomp → 𝓞 L := fun t => if h : ∃ o, signed_divisors.T₁ o = t then w.twisted_module_map 1 (signed_divisors.U (.inr signed_divisors.j)) h.choose else 0
  have hf : ∀ o, f (signed_divisors.T₁ o) = w.twisted_module_map 1 (signed_divisors.U (.inr signed_divisors.j)) o := by
    intro o
    have h : ∃ o', signed_divisors.T₁ o' = signed_divisors.T₁ o := ⟨o, rfl⟩
    simp only [f, h, dite_true]
    exact h_obtained_7 _ _ h.choose_spec
  have hκ₁ : probability_x (fun o => f (signed_divisors.T₁ o) ≠ signed_divisors.V (some (.inr signed_divisors.j)) o) ≤ (sc.T ^ 901)⁻¹ := by
    rw [modular_update_probability.prob_of_false (fun o h => h (hf o))]
    positivity
  set A₁ : Finset (σ₀ ⊕ σ₁) := (Finset.univ.erase signed_divisors.j).map Function.Embedding.inr with hA₁
  set A₂ : Finset (σ₀ ⊕ σ₁) := Finset.univ.map Function.Embedding.inl with hA₂
  have h_inr_not_mem : Sum.inr signed_divisors.j ∉ A₁ := by simp [hA₁]
  have h_not_in_set : Sum.inr signed_divisors.j ∉ A₂ := by simp [hA₂]
  have h_measurable_wrt : ∀ γ ∈ A₁, measurable_wrt (signed_divisors.U γ) signed_divisors.T₁ := by
    intro γ hγ
    simp only [hA₁, Finset.mem_map, Function.Embedding.inr_apply] at hγ
    obtain ⟨b', -, rfl⟩ := hγ
    exact signed_divisors.measurable_on_inr b'
  obtain ⟨y, hyI, h_directed, hyc⟩ := linear_recurrence_and_polynomial_bounds.h_approximation_bound_3 hi one_le_hi_2 hhi hp_decomp (signed_divisors.card_le_exp_t.trans exp_nilpotent_intertiner) signed_divisors.T₁ w_hu1_result f hκ₁ A₁ h_inr_not_mem h_measurable_wrt
  let integer_vector : C → saturation_set → uniform_ball w.D N × witt_vector_root_data := fun v o =>
    (w.elementary_row_map 1 signed_divisors.X (fun o => ul v * w.twisted_module_map 1 (signed_divisors.U (.inr signed_divisors.j)) o) o, signed_divisors.T₀ o)
  have hcard : (Fintype.card (uniform_ball w.D N × witt_vector_root_data) : ℝ) ≤ Real.exp (2 * sc.T) := by
    rw [Fintype.card_prod, Fintype.card_fun, ZMod.card]
    push_cast
    have valuation_bound_submodule_2 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have h_det_nonzero : (N : ℝ) ^ Fintype.card w.D ≤ Real.exp sc.T := by
      rw [← Real.exp_log (pow_pos valuation_bound_submodule_2 _), Real.log_pow]
      exact Real.exp_le_exp.2 signed_divisors.h_galois_bound_3.2
    rw [show 2 * sc.T = sc.T + sc.T by ring, Real.exp_add]
    exact mul_le_mul h_det_nonzero signed_divisors.card_le_exp_t_2 (by positivity) (Real.exp_pos _).le
  have cl_plus_aj_bound : ∀ v, ∃ a2_2 : w.W.M.F, is_step_function_matrix_step_filtration_foundations a2_2 (field_degree_bound_field_galois_approximation sc g) ∧
      dist a2_2 (lo.toNNReal • gamma_condition w.W (integer_vector v)) ≤ 3 ∧
      linear_recurrence_and_polynomial_bounds.k * signed_divisors.atom_collection lo A₂ - 2 * linear_recurrence_and_polynomial_bounds.err ≤
        linear_recurrence_and_polynomial_bounds.D.prime_power_vanishing.local_energy_density (toF (modified_weights (signed_divisors.τ • ul v))) a2_2 (field_degree_bound_field_galois_approximation sc g) := by
    intro v
    have h_mem_z_2 : proper_analytic_action_data (integer_vector v) := ((effective_transfer_property_holds (ul v)).1)
    have nonvanishing_log_representation : Real.log (1 + NumberField.house (ul v : L)) ≤ sc.T ^ 2 :=
      log_linear_bound_power_decay_estimates hT (NumberField.house_nonneg _) (house_bound_3 v)
    have hκ₂ : probability_x (fun o => (fun z : uniform_ball w.D N × witt_vector_root_data => inv_apply_2 (w.ext_galois_basis 1) z.1) (integer_vector v o) ≠
        signed_divisors.V none o + ul v * signed_divisors.V (some (.inr signed_divisors.j)) o) ≤ (sc.T ^ 901)⁻¹ := h_discrepancy_bound v
    have h_measurable_7 : ∀ γ ∈ A₂, measurable_wrt (signed_divisors.U γ) (integer_vector v) := by
      intro γ hγ
      simp only [hA₂, Finset.mem_map, Function.Embedding.inl_apply] at hγ
      obtain ⟨a', -, rfl⟩ := hγ
      intro o o' h
      exact signed_divisors.measurable_inl_x a' o o' (congrArg Prod.snd h)
    exact linear_recurrence_and_polynomial_bounds.house_log_bound_3 (ul v) (fun v' => h_tau_ne_cn v v') nonvanishing_log_representation lo h_lo_le_one h_beta_sq_le_lo (uniform_ball w.D N × witt_vector_root_data) hcard (integer_vector v) h_mem_z_2
      (fun z : uniform_ball w.D N × witt_vector_root_data => inv_apply_2 (w.ext_galois_basis 1) z.1) hκ₂ A₂
      h_not_in_set h_measurable_7
  choose x hxI hxd hxc using cl_plus_aj_bound
  have hneg := linear_recurrence_and_polynomial_bounds.neg matrix_block_diagonal_support h_polarization
  have top_val_eq := orthogonality_scaled_bound.upper_bound_for_scaled_b signed_divisors (lt_of_lt_of_le beta_ne_zero signed_divisors.beta_le_complexity) h_lo_nonneg_2 hlh h_ball_bound_2
  have eigenvalue_equation_for_P_e := linear_recurrence_and_polynomial_bounds.minpoly_degree_le_dim
  have h_delta_bound_3 : 0 ≤ hi / lo := div_nonneg (by linarith) h_lo_nonneg_2.le
  have h_nonneg_product_10 : hi / lo ≤ sc.T := by
    have h1 : (1 : ℝ) - 1 / sc.T ≤ 1 := by
      have : 0 ≤ 1 / sc.T := by positivity
      linarith
    have h2 : (0 : ℝ) ≤ Fintype.card C := by positivity
    calc hi / lo ≤ (Fintype.card C : ℝ) * (1 - 1 / sc.T) := h_ratio_in_oval
      _ ≤ (Fintype.card C : ℝ) * 1 := mul_le_mul_of_nonneg_left h1 h2
      _ ≤ sc.T := by rw [mul_one]; exact hC
  have transition_matrix_existence : (0 : ℝ) ≤ linear_recurrence_and_polynomial_bounds.k := by positivity
  have h_ball_bound_3 : hi * (linear_recurrence_and_polynomial_bounds.err / (g.β * sc.T ^ 2)) ≤ linear_recurrence_and_polynomial_bounds.err := by
    have hpos : 0 < g.β * sc.T ^ 2 := by positivity
    rw [mul_div_assoc', div_le_iff₀ hpos]
    exact mul_le_mul_of_nonneg_right hhi h_sum_bound_4 |>.trans_eq (by ring)
  refine ⟨matrix_block_diagonal_support.top w.W, matrix_block_diagonal_support.neg_2 w.W, gamma_condition w.W signed_divisors.T₁, fun v => gamma_condition w.W (integer_vector v), y, x,
    linear_recurrence_and_polynomial_bounds.k * signed_divisors.atom_collection hi A₁ - 2 * linear_recurrence_and_polynomial_bounds.err - (linear_recurrence_and_polynomial_bounds.k * signed_divisors.D₁ + linear_recurrence_and_polynomial_bounds.err), linear_recurrence_and_polynomial_bounds.k * signed_divisors.atom_collection lo A₂ - 2 * linear_recurrence_and_polynomial_bounds.err,
    linear_recurrence_and_polynomial_bounds.k * sum_additive_combinatorics_sieve_3 sc.n signed_divisors.b + linear_recurrence_and_polynomial_bounds.err / (g.β * sc.T ^ 2), h_busemann_retraction_2, fun v => (effective_transfer_property_holds (ul v)).2, hyI, hxI, ?_, hxd,
    ?_, ?_, ?_, ?_⟩
  · simpa using h_directed
  · linarith
  · intro v
    have := hxc v
    simpa [modified_weights] using this
  · linarith
  · have hk : linear_recurrence_and_polynomial_bounds.k * (hi * sum_additive_combinatorics_sieve_3 sc.n signed_divisors.b) ≤
        linear_recurrence_and_polynomial_bounds.k * (signed_divisors.atom_collection hi A₁ - signed_divisors.D₁ + hi / lo * signed_divisors.atom_collection lo A₂) := mul_le_mul_of_nonneg_left top_val_eq transition_matrix_existence
    have g_inverse_lipschitz : (1 + hi / lo) * 3 * (linear_recurrence_and_polynomial_bounds.err / 3) = (1 + hi / lo) * linear_recurrence_and_polynomial_bounds.err := by ring
    rw [g_inverse_lipschitz]
    have h_factorization_4 : hi / lo * linear_recurrence_and_polynomial_bounds.err ≤ sc.T * linear_recurrence_and_polynomial_bounds.err := mul_le_mul_of_nonneg_right h_nonneg_product_10 h_sum_bound_4
    nlinarith [hk, h_ball_bound_3, h_factorization_4]

theorem local_height_bound_field_galois_approximation (linear_recurrence_and_polynomial_bounds : main_construction_data_field_galois_approximation signed_divisors F) (hc : 1000 ≤ c) (sieve_card_bound : w.full_approximation_property_field_sieve_construction c sc g) (p : transcendental_witness L)
    {C : Type} [Fintype C] [Nonempty C] (hC : (Fintype.card C : ℝ) ≤ sc.T) (ul : C → 𝓞 L)
    (hul : Function.Injective fun v => p.1.ι (signed_divisors.τ • ul v)) (h_tau_ne_cn : ∀ v v', signed_divisors.τ • ul v ≠ ((linear_recurrence_and_polynomial_bounds.cN v' : ℤ) : 𝓞 L))
    (house_bound_3 : ∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62)
    (h_discrepancy_bound : ∀ v, probability_x (fun o => w.twisted_module_map 1 (w.elementary_row_map 1 signed_divisors.X (fun o => ul v * w.twisted_module_map 1 (signed_divisors.U (.inr signed_divisors.j)) o)) o ≠
      w.twisted_module_map 1 signed_divisors.X o + ul v * w.twisted_module_map 1 (signed_divisors.U (.inr signed_divisors.j)) o) ≤ (sc.T ^ 901)⁻¹)
    {lo hi : ℝ} (term_sytkvn : g.β ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ g.β * sc.T ^ 2) (h_ball_bound_2 : signed_divisors.parameter_conditions lo hi)
    (h_ratio_in_oval : hi / lo ≤ (Fintype.card C : ℝ) * (1 - 1 / sc.T)) (v : C) (q : ℕ) :
    (w.res p).integrated linear_recurrence_and_polynomial_bounds.D.prime_power_vanishing (p.1.ι (signed_divisors.τ • ul v) : OnePoint (algebraic_closure_zmod p.1.P)) q ≤ g.β ^ 2 * sc.T ^ 40 := by
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith only [hT]
  obtain ⟨-, -, h_bound_114, -⟩ := sieve_card_bound.1.2
  have beta_ne_zero : (0 : ℝ) < g.β := lt_of_lt_of_le (pow_pos valuation_subring_integral _) h_bound_114
  have h_lo_nonneg_2 : 0 < lo := lt_of_lt_of_le beta_ne_zero term_sytkvn
  obtain ⟨T₀, union_finset, F₁, F₂, y, x, α₁, α₂, b, h_indep_family_2, hF, hy, hx, h_directed, hxd, h₁, h₂, hb, hE⟩ :=
    main_height_bound_existence_field_galois_approximation linear_recurrence_and_polynomial_bounds hc sieve_card_bound p hC ul hul h_tau_ne_cn house_bound_3 h_discrepancy_bound term_sytkvn hlh hhi h_ball_bound_2 h_ratio_in_oval
  have h_log_ratio : 0 < lo.toNNReal := Real.toNNReal_pos.2 h_lo_nonneg_2
  have to_nnreal_mono : lo.toNNReal ≤ hi.toNNReal := Real.toNNReal_le_toNNReal hlh
  have hθ : (0 : ℝ) < 1 / sc.T := by positivity
  have h_theta_le_bound : 1 / sc.T ≤ 1 := by rw [div_le_one valuation_subring_integral]; linarith
  have h_embedding_eq_3 : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ (by linarith)
  have h_lo_eq_a : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal _ h_lo_nonneg_2.le
  have h_ratio_in_o : ((hi.toNNReal : ℝ) / (lo.toNNReal : ℝ)) ≤ (Fintype.card C : ℝ) * (1 - 1 / sc.T) := by
    rw [h_embedding_eq_3, h_lo_eq_a]; exact h_ratio_in_oval
  have hr : p_adic_norm_formula (linear_recurrence_and_polynomial_bounds.D.prime_power_vanishing.box_sum_over_finite_set (0, 1)) ≤ linear_recurrence_and_polynomial_bounds.err / 3 := by linarith [linear_recurrence_and_polynomial_bounds.orbit_stabilizer_counting]
  set q₁ := max q (2 * field_degree_bound_field_galois_approximation sc g) with hq₁
  have hq : 2 * field_degree_bound_field_galois_approximation sc g ≤ q₁ := le_max_right _ _
  have key := reduction_data_field_valuation_galois.sum_bound_final (w.res p) linear_recurrence_and_polynomial_bounds.D h_log_ratio to_nnreal_mono hθ h_theta_le_bound (fun v => signed_divisors.τ • ul v) hul h_ratio_in_o F₂ h_indep_family_2 hF hq
    x hy hx h_directed hxd h₁ h₂ hb hr v
  rw [h_embedding_eq_3, h_lo_eq_a] at key
  have hmono := reduction_data_field_valuation_galois.z_function_monotone (w.res p) linear_recurrence_and_polynomial_bounds.D.prime_power_vanishing (p.1.ι (signed_divisors.τ • ul v) : OnePoint (algebraic_closure_zmod p.1.P))
    (le_max_left q (2 * field_degree_bound_field_galois_approximation sc g))
  have hmax : max (hi * b - α₁ - hi / lo * α₂ + (1 + hi / lo) * 3 * (linear_recurrence_and_polynomial_bounds.err / 3)) 0 ≤ (5 + 3 * sc.T) * linear_recurrence_and_polynomial_bounds.err :=
    max_le hE (by have := linear_recurrence_and_polynomial_bounds.sc9_nonneg; positivity)
  have h_one_in_sup : 1 + 1 / (1 / sc.T) = 1 + sc.T := by rw [one_div_one_div]
  calc _ ≤ _ := hmono
    _ ≤ _ := key
    _ ≤ (1 + sc.T) * ((5 + 3 * sc.T) * linear_recurrence_and_polynomial_bounds.err) := by
      rw [h_one_in_sup]; exact mul_le_mul_of_nonneg_left hmax (by linarith)
    _ ≤ g.β ^ 2 * sc.T ^ 40 := field_discriminant_bound hT linear_recurrence_and_polynomial_bounds.sc9_nonneg linear_recurrence_and_polynomial_bounds.bound_N_times_T_inv

end additive_combinatorics_sieve.Field.field_galois_approximation
