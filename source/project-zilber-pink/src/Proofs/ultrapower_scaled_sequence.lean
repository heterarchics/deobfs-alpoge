module

public import Proofs.ultrafilter_density_labels
public import Proofs.step_function_degree_bounds
public import Proofs.bounded_step_function_props
public import Proofs.diophantine_lattice_construction

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace lattice_data
open matroid_structure_entropy_decomposition_determinant_3
variable {A : matroid_structure_entropy_decomposition_determinant_3} {σ : divergence_data} {d : entropy_structure A} (R : (filtration_matroid d σ).Real)
  {𝔏 : Type} [valued_complete_lattice 𝔏] (𝔘 : valued_complete_lattice.ultraproduct_module_structure_matroid_filtration_valuation σ.𝒰 (fun _ => A.M.Sub Unit) 𝔏)

theorem field_power_bound (A : matroid_structure_entropy_decomposition_determinant_3) (_J : ℕ) : lift_sum_formula (A.M.Sub Unit) ≤ 1 := A.mass.le
def zmod_char_group_homomorphism (lam : ℕ → ℕ) (y : ℕ → A.M.F) : step_function_structure_entropy_decomposition_determinant 𝔏 :=
  (𝔘.existence_of_optimal_path 1 (field_power_bound A)).choose fun J => (lam J : ℝ≥0)⁻¹ • y J

structure parameter_constraints_modular_lift_approximations (σ : divergence_data) (lam : ℕ → ℕ) : Prop where
  analytic_vanishing_tendsto : Tendsto lam σ.𝒰 atTop
  le : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (lam J : ℝ) ^ 3 ≤ c * σ.u J

variable {lam : ℕ → ℕ} {c : ℕ} {y z : ℕ → A.M.F}
theorem parameter_constraints_modular_lift_approximations.equiv_nonzero_T (hl : parameter_constraints_modular_lift_approximations σ lam) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), lam J ≠ 0 :=
  hl.analytic_vanishing_tendsto.eventually_ne_atTop 0
private theorem norm_bound_idempotent (hy : A.cubic_dominated_by_u_approximate_embedding_pairing lam c y) (J : ℕ) :
    ((lam J : ℝ≥0)⁻¹ • y J).is_rat_trunc c = (lam J : ℝ≥0)⁻¹ • y J :=
  step_function_structure_entropy_decomposition_determinant.bounded_support_step.norm_bound_idempotent (by rw [NNReal.coe_natCast]; exact hy.scaled_component_has J)
private theorem zmod_homomorphism_surjective_with_lift (hy : A.cubic_dominated_by_u_approximate_embedding_pairing lam c y) (hz : A.cubic_dominated_by_u_approximate_embedding_pairing lam c z) :
    fin_sum_inclusion (zmod_char_group_homomorphism 𝔘 lam y) (zmod_char_group_homomorphism 𝔘 lam z) =
                       ultrafilter_limit_ennreal σ.𝒰 (fun J => fin_sum_inclusion ((lam J : ℝ≥0)⁻¹ • y J) ((lam J : ℝ≥0)⁻¹ • z J)) ∧
      (𝔘.existence_of_optimal_path 1 (field_power_bound A)).choose
          (fun J => (lam J : ℝ≥0)⁻¹ • y J ⊞₂ (lam J : ℝ≥0)⁻¹ • z J) =
        zmod_char_group_homomorphism 𝔘 lam y ⊞₂ zmod_char_group_homomorphism 𝔘 lam z ∧
      ∀ a, (zmod_char_group_homomorphism 𝔘 lam y).step a =
        ⨅ b ∈ Set.Iio a, 𝔘.cls fun J => ((lam J : ℝ≥0)⁻¹ • y J).step b :=
  (𝔘.existence_of_optimal_path 1 (field_power_bound A)).choose_spec _ _ fun ε hε =>
    ⟨c, .of_forall fun J => by simp [norm_bound_idempotent hy, norm_bound_idempotent hz, hε.le]⟩
private theorem scaled_sequence_is_cauchy (hy : A.cubic_dominated_by_u_approximate_embedding_pairing lam c y) : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable σ.𝒰 fun J => (lam J : ℝ≥0)⁻¹ • y J :=
  .monotone_bounded_in_class c (.of_forall (norm_bound_idempotent hy))
private theorem ultrapower_limit_of_scaled_sequence (hy : A.cubic_dominated_by_u_approximate_embedding_pairing lam c y) :
    zmod_char_group_homomorphism 𝔘 lam y = 𝔘.ultralimit fun J => (lam J : ℝ≥0)⁻¹ • y J :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun a => ((zmod_homomorphism_surjective_with_lift 𝔘 hy hy).2.2 a).trans (𝔘.ultralimit_step_eq (scaled_sequence_is_cauchy hy) a).symm)
theorem step_of_ultralimit_formula (hl : parameter_constraints_modular_lift_approximations σ lam) (hy : A.cubic_dominated_by_u_approximate_embedding_pairing lam c y) (β : ℝ) :
    (zmod_char_group_homomorphism 𝔘 lam y).step β = ⨅ b ∈ Set.Iio β, 𝔘.cls fun J => (y J).step (b * lam J) := by
  rw [(zmod_homomorphism_surjective_with_lift 𝔘 hy hy).2.2]
  refine iInf_congr fun b => iInf_congr fun _ => 𝔘.quotient_congruence ?_
  filter_upwards [hl.equiv_nonzero_T] with J left_kernel_of_one_minus_eps using step_function_structure_entropy_decomposition_determinant.step_scalar_mul left_kernel_of_one_minus_eps _ _
theorem step_upper_bound (hl : parameter_constraints_modular_lift_approximations σ lam) (hy : A.cubic_dominated_by_u_approximate_embedding_pairing lam c y) {b β : ℝ} (h : b < β) :
    (zmod_char_group_homomorphism 𝔘 lam y).step β ≤ 𝔘.cls fun J => (y J).step (b * lam J) := by
  rw [step_of_ultralimit_formula 𝔘 hl hy]
  exact iInf₂_le b h
theorem step_lower_bound (hl : parameter_constraints_modular_lift_approximations σ lam) (hy : A.cubic_dominated_by_u_approximate_embedding_pairing lam c y) (β : ℝ) :
    (𝔘.cls fun J => (y J).step (β * lam J)) ≤ (zmod_char_group_homomorphism 𝔘 lam y).step β := by
  rw [step_of_ultralimit_formula 𝔘 hl hy]
  exact le_iInf₂ fun b hb => OrderHomClass.mono 𝔘.cls fun J =>
    (y J).anti (mul_le_mul_of_nonneg_right (le_of_lt hb) (Nat.cast_nonneg _))
theorem ultralimit_inherits_admissibility (hl : parameter_constraints_modular_lift_approximations σ lam) (hy : A.cubic_dominated_by_u_approximate_embedding_pairing lam c y) : (zmod_char_group_homomorphism 𝔘 lam y).bounded_support_step c := by
  have w := step_function_structure_entropy_decomposition_determinant.shift_preserves_orthogonal_pair_lattice_steps (zmod_char_group_homomorphism 𝔘 lam y) c
  rw [NNReal.coe_natCast, ultrapower_limit_of_scaled_sequence 𝔘 hy, ← 𝔘.lim_apply_operator (scaled_sequence_is_cauchy hy)] at w
  rw [ultrapower_limit_of_scaled_sequence 𝔘 hy]
  simpa only [norm_bound_idempotent hy] using w
theorem inner_product_convergence_lattice_data_construction (hl : parameter_constraints_modular_lift_approximations σ lam) (hy : A.cubic_dominated_by_u_approximate_embedding_pairing lam c y) (hz : A.cubic_dominated_by_u_approximate_embedding_pairing lam c z) :
    Tendsto (fun J => fin_sum_inclusion (y J) (z J) / (lam J : ℝ) ^ 2) σ.𝒰
      (𝓝 (fin_sum_inclusion (zmod_char_group_homomorphism 𝔘 lam y) (zmod_char_group_homomorphism 𝔘 lam z))) := by
  rw [ultrapower_limit_of_scaled_sequence 𝔘 hy, ultrapower_limit_of_scaled_sequence 𝔘 hz]
  refine (𝔘.binary_op_continuous (scaled_sequence_is_cauchy hy) (scaled_sequence_is_cauchy hz)).congr fun J => ?_
  rw [normed_smul_metric_space.inner_smul_left_nnreal, normed_smul_metric_space.hermitian_trace_form_symmetric, normed_smul_metric_space.inner_smul_left_nnreal, normed_smul_metric_space.hermitian_trace_form_symmetric (z J)]
  push_cast
  ring
theorem norm_convergence (hl : parameter_constraints_modular_lift_approximations σ lam) (hy : A.cubic_dominated_by_u_approximate_embedding_pairing lam c y) :
    Tendsto (fun J => (y J).step_mean / lam J) σ.𝒰 (𝓝 (zmod_char_group_homomorphism 𝔘 lam y).step_mean) := by
  rw [ultrapower_limit_of_scaled_sequence 𝔘 hy]
  refine (𝔘.tendsto_underlying_value (scaled_sequence_is_cauchy hy)).congr fun J => ?_
  rw [step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition]
  push_cast
  ring
theorem ultralimit_additive (hl : parameter_constraints_modular_lift_approximations σ lam) (hy : A.cubic_dominated_by_u_approximate_embedding_pairing lam c y) (hz : A.cubic_dominated_by_u_approximate_embedding_pairing lam c z) :
    zmod_char_group_homomorphism 𝔘 lam (fun J => y J ⊞₂ z J) = zmod_char_group_homomorphism 𝔘 lam y ⊞₂ zmod_char_group_homomorphism 𝔘 lam z := by
  rw [← (zmod_homomorphism_surjective_with_lift 𝔘 hy hz).2.1]
  exact congrArg (𝔘.existence_of_optimal_path 1 (field_power_bound A)).choose (funext fun J => normed_smul_metric_space.box_equivariant _ _ _)
theorem scaled_distance_convergence (hl : parameter_constraints_modular_lift_approximations σ lam) (hy : A.cubic_dominated_by_u_approximate_embedding_pairing lam c y) (hz : A.cubic_dominated_by_u_approximate_embedding_pairing lam c z) (ξ : ℝ≥0) :
    Tendsto (fun J => dist (ξ • y J) (z J) / lam J) σ.𝒰
      (𝓝 (dist (ξ • zmod_char_group_homomorphism 𝔘 lam y) (zmod_char_group_homomorphism 𝔘 lam z))) := by
  have hξ := 𝔘.lim_smul (scaled_sequence_is_cauchy hy) (t := fun _ => ξ) tendsto_const_nhds
  rw [ultrapower_limit_of_scaled_sequence 𝔘 hy, ultrapower_limit_of_scaled_sequence 𝔘 hz, ← hξ.2]
  refine (𝔘.lift_distance_convergence hξ.1 (scaled_sequence_is_cauchy hz)).congr fun J => ?_
  rw [smul_smul, mul_comm, ← smul_smul, normed_smul_metric_space.dist_smul_nnreal]
  push_cast
  ring
theorem step_commutes_with_action_lattice_data_construction (hl : parameter_constraints_modular_lift_approximations σ lam) (hy : A.cubic_dominated_by_u_approximate_embedding_pairing lam c y) (g : ℕ → exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) {γ₀ : 𝔏 → 𝔏}
    (h : ∀ S, γ₀ (𝔘.cls S) = 𝔘.cls fun J => (A.act.hom (g J)).app Unit (S J)) (β : ℝ) :
    (zmod_char_group_homomorphism 𝔘 lam fun J => A.toadmissible_structure_entropy_decomposition_determinant.map_submodule_by_linear (g J) (y J)).step β = γ₀ ((zmod_char_group_homomorphism 𝔘 lam y).step β) := by
  have theta_log_map : ∀ J (S : A.M.Sub Unit), val ((A.act.hom (g J)).app Unit S) = val S :=
    fun J => A.log_bound_invariant (g J) Unit
  obtain ⟨F, hF, -⟩ := 𝔘.exists_lifted_phi 𝔘 (fun J S => (A.act.hom (g J)).app Unit S) 1
    (.of_forall fun J => ⟨fun _ _ => (A.act.hom (g J)).mono, fun a b _ => by rw [theta_log_map, theta_log_map, one_mul]⟩)
  have boolean_component_weight : ∀ S, val (F S) = val S := fun S => by
    obtain ⟨S, rfl⟩ := 𝔘.surj S
    simp only [hF, 𝔘.val_cls_eq_limit, theta_log_map]
  have ht : F ⊤ = ⊤ := by
    rw [← 𝔘.ultraproduct_cls_top, hF]
    exact congrArg 𝔘.cls (funext fun J => (A.act.hom (g J)).hom_map_top_hom_submodule_lattice_action_3)
  have e := 𝔘.ultrafilter_limit_map_commute 𝔘 (fun J => ⟨(A.act.hom (g J)).app Unit, OrderHomClass.mono _⟩)
    (fun J => A.log_bound_invariant (g J) Unit) (fun J => (A.act.hom (g J)).hom_map_top_hom_submodule_lattice_action_3) F boolean_component_weight ht hF (scaled_sequence_is_cauchy hy)
  simp only [step_function_structure_entropy_decomposition_determinant.map_smul_orthogonal_pair_lattice_steps] at e
  obtain ⟨S, hS⟩ := 𝔘.surj ((zmod_char_group_homomorphism 𝔘 lam y).step β)
  rw [ultrapower_limit_of_scaled_sequence 𝔘 (hy.map_submodule_by_linear g), ← hS, h, ← hF, hS, ultrapower_limit_of_scaled_sequence 𝔘 hy, ← step_function_structure_entropy_decomposition_determinant.map_step_eq_apply F boolean_component_weight ht, e]
  rfl
theorem admissibility_from_rank_bound {r : ℕ → ℕ}
    (hy : ∀ J, A.finite_step_range_condition (y J) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y J) (r J) ∧ r J ≤ c * lam J) : A.cubic_dominated_by_u_approximate_embedding_pairing lam c y :=
  fun J => ⟨(hy J).1, (hy J).2.1.Le_antitone (hy J).2.2⟩
theorem log_scaled_norm_convergence (hl : parameter_constraints_modular_lift_approximations σ lam) (hz : A.cubic_dominated_by_u_approximate_embedding_pairing lam c z) {x : ℕ → ℚ} {ξ : ℝ≥0}
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    Tendsto (fun J => (z J).step_mean * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰
      (𝓝 (ξ • zmod_char_group_homomorphism 𝔘 lam z).step_mean) := by
  rw [step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, mul_comm (ξ : ℝ)]
  refine ((norm_convergence 𝔘 hl hz).mul hx).congr' ?_
  filter_upwards [hl.equiv_nonzero_T] with J left_kernel_of_one_minus_eps
  rw [div_mul_div_comm, mul_left_comm, mul_div_mul_left _ _ (Nat.cast_ne_zero.2 left_kernel_of_one_minus_eps)]
theorem hyperfilter_limit_nonempty (hl : parameter_constraints_modular_lift_approximations σ lam) {r : ℕ → ℕ} {x : ℕ → ℚ} {ξ : ℝ≥0}
    (hz : ∀ J, A.finite_step_range_condition (z J) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z J) (r J) ∧ r J ≤ c * lam J ∧ 1 ≤ |x J|)
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    ∃ l : lattice_data A σ, l.is_below_scaled_zero ∧ R.U l = ((valuation_subring_from_prime_ideal_valuation_galois_descent R 𝔘).step_function_map (ξ • zmod_char_group_homomorphism 𝔘 lam z)).pt.1 ∧
      ∀ J U, A.sub_module_closure_inductive U →
        d.entropy_with_trivial_index (l.S J) (l.t J) U = d.entropy_with_trivial_index (step_submodule_from_function (z J) (r J)) (power_matrix_unit_fin (x J) (r J)) U := by
  have h : construction_data_lattice_data_construction σ lam c z r x ξ := ⟨hl.le, fun J => (hz J).1, fun J => (hz J).2.1,
    fun J => (hz J).2.2.1, fun J => (hz J).2.2.2, hx⟩
  have hy : A.cubic_dominated_by_u_approximate_embedding_pairing lam c z := admissibility_from_rank_bound fun J => ⟨(hz J).1, (hz J).2.1, (hz J).2.2.1⟩
  have hU := (h.h_invariant_property_holds.U R).1
  refine ⟨h.singleton_submodule, h.h_invariant_property_holds, (ring_like_structure_on_relation.antisymm_via_valuation ((valuation_subring_from_prime_ideal_valuation_galois_descent R 𝔘).step_function_map _).pt.2 hU ?_
    ((h.log_tendsto_lower_bound R (log_scaled_norm_convergence 𝔘 hl hy hx)).trans ((valuation_subring_from_prime_ideal_valuation_galois_descent R 𝔘).f_of_f_is_identity _).ge)).symm,
    fun _ _ _ => rfl⟩
  refine (valuation_subring_from_prime_ideal_valuation_galois_descent R 𝔘).sup_step_le_n ((ultralimit_inherits_admissibility 𝔘 hl hy).smul ξ) hU fun β =>
    ring_like_structure_on_relation.le_of_le_neg_epsilon_all hU fun ε hε => ?_
  by_cases hbot : ξ = 0 ∧ 0 < β
  · obtain ⟨rfl, h0⟩ := hbot
    rw [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset, if_neg (not_le.2 h0), theory_with_continuous_lub.lattice_map_bot_is_bot, ring_like_structure_on_relation.shift_preserves_bot]
    exact bot_le
  obtain ⟨b₀, b, hb, hβ, hs⟩ : ∃ b₀ b : ℝ, b < b₀ ∧ β ≤ ε + ξ * b ∧
      (ξ • zmod_char_group_homomorphism 𝔘 lam z).step β ≤ (zmod_char_group_homomorphism 𝔘 lam z).step b₀ := by
    rcases eq_or_ne ξ 0 with rfl | hξ
    · refine ⟨-c, -c - 1, by linarith, ?_,
        le_top.trans_eq ((ultralimit_inherits_admissibility 𝔘 hl hy).low _ le_rfl).symm⟩
      simp only [NNReal.coe_zero, zero_mul, add_zero]
      linarith [not_lt.1 fun h => hbot ⟨rfl, h⟩]
    · have hp : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
      refine ⟨β / ξ, (β - ε) / ξ, (div_lt_div_iff_of_pos_right hp).2 (by linarith), ?_,
        (step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply hξ _ _).le⟩
      rw [mul_div_cancel₀ _ hp.ne']
      linarith
  have w : ∀ J, A.sub_module_closure_inductive ((z J).step (b * lam J)) := fun J => (hz J).1.2 _
  have hY := (ultrafilter_limit_exists_lattice_data_construction R _ w).1.1
  calc R.C.nat_poly_bound_growth_bound_predicates (-β) ((valuation_subring_from_prime_ideal_valuation_galois_descent R 𝔘).conjugate_tau ((ξ • zmod_char_group_homomorphism 𝔘 lam z).step β))
    _ ≤ R.C.nat_poly_bound_growth_bound_predicates (-β) (R.U (sub_2 _ w)) := (ring_like_structure_on_relation.strict_mono_iff _ ((valuation_subring_from_prime_ideal_valuation_galois_descent R 𝔘).pure _).1 hY).2
        (((valuation_subring_from_prime_ideal_valuation_galois_descent R 𝔘).conjugate_tau.mono (hs.trans (step_upper_bound 𝔘 hl hy hb))).trans (closure_cls_commutes_with_u R 𝔘 _ w).le)
    _ ≤ R.C.nat_poly_bound_growth_bound_predicates (-ε + -(ξ * b)) (R.U (sub_2 _ w)) := ring_like_structure_on_relation.antitone_in_time (by linarith) hY
    _ = R.C.nat_poly_bound_growth_bound_predicates (-ε) (R.U (coprimality_of_Z_up (ξ * b) (sub_2 _ w))) := by
      rw [ring_like_structure_on_relation.add_apply_2 _ _ hY]; exact congrArg _ (R.shift_power_identity _ _).symm
    _ ≤ R.C.nat_poly_bound_growth_bound_predicates (-ε) (R.U h.singleton_submodule) :=
      (ring_like_structure_on_relation.strict_mono_iff _ (R.mem _) (R.C.pointwise_bound _ hU)).2 (R.mono (h.sub_limit_upper_bound b w fun _ => le_rfl))
theorem distance_ratio_convergence {l : lattice_data A σ} (h : l.is_below_scaled_zero) (U : ℕ → A.M.Sub Unit)
    (hU : ∀ J, A.sub_module_closure_inductive (U J)) :
    Tendsto (fun J => d.entropy_with_trivial_index (l.S J) (l.t J) (U J) / σ.u J) σ.𝒰
      (𝓝 (R.C.limit_under_at_top_def (R.U (sub_2 U hU)) (R.U l))) := by
  obtain ⟨mem, ⟨φ₀, hφ₀⟩, atom_2⟩ := h.U R
  obtain ⟨pure, rk⟩ := ultrafilter_limit_exists_lattice_data_construction R U hU
  obtain ⟨C, hC⟩ := l.norm
  obtain ⟨φ, h₀, h₁, h₂⟩ : ∃ φ : ℝ, 0 ≤ φ ∧ φ₀ ≤ φ ∧ C ≤ φ :=
    ⟨max 0 (max φ₀ C), by simp, by simp, by simp⟩
  have value := (ring_like_structure_on_relation.meet_join_decomposition_shift_lift_convexity pure mem φ).2
  rw [← ring_like_structure_on_relation.limit_equals_meet_under_bound pure mem (ring_like_structure_on_relation.main_estimates_and_descent.mono hφ₀ h₁).2, ring_like_structure_on_relation.sub_pow_unit_eq_id] at value
  have err := ((divergence_data.cubic_bounded_by_u.small_scalar_mul l.rank 2).add σ.constant_one_cubic_bounded).m_times_w_over_u_tends_to_zero.const_mul 3
  rw [mul_zero] at err
  rw [value, mul_comm φ]
  refine ((atom_2.sub (matrix_ratio_tendsto_limit R h hU φ)).add (rk.mul (σ.log_over_u_tends_to_theta φ))).congr_dist
    (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ err)
  filter_upwards [hC, h.eventually_map_eq_top, σ.n_eventually_positive] with J left_kernel_of_one_minus_eps top hu
  have norm : matrix_bounded_by_entropy_decomposition_determinant (l.t J) (exp_approx_rational (σ.u J) φ) := fun k i => (left_kernel_of_one_minus_eps k i).trans <| by
    rw [exp_approx_rational, if_pos h₀, Rat.cast_intCast]
    exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h₂ hu.le)).trans (Int.le_ceil _)
  have app := d.height_approximation_error (l.word J) top (hU J) (positivity_entropy_decomposition_determinant (σ.u J) φ) norm
  rw [Fintype.card_fin] at app
  rw [Real.dist_eq, ← mul_div_assoc, ← mul_div_assoc, ← sub_div, ← add_div, ← sub_div, abs_div,
    abs_of_pos hu, abs_sub_comm]
  exact div_le_div_of_nonneg_right app hu.le
section Sum
variable {v : theory_with_continuous_lub 𝔏} {n : v.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X} {φ : ℝ} {χ : ℕ → A.M.Sub Unit → ℝ}
  (lim : ∀ U : ℕ → A.M.Sub Unit, (∀ J, A.sub_module_closure_inductive (U J)) →
    Tendsto (fun J => χ J (U J)) σ.𝒰 (𝓝 (v.T.limit_under_at_top_def (v.conjugate_tau (𝔘.cls U)) n.pt.1)))
include lim

theorem chi_step_local_lipschitz_bound (hy : ∀ J, A.finite_step_range_condition (y J)) (hb : v.T.main_estimates_and_descent n.pt.1 φ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), ∀ a b, a ≤ b → |χ J ((y J).step a) - χ J ((y J).step b)| ≤
      φ * (val ((y J).step a) - val ((y J).step b)) + ε := by
  let E J a b := |χ J ((y J).step a) - χ J ((y J).step b)| ≤
    φ * (val ((y J).step a) - val ((y J).step b)) + ε
  have pick : ∀ J, ∃ a b, a ≤ b ∧ (E J a b → ∀ a b, a ≤ b → E J a b) := fun J => by
    by_contra! h
    obtain ⟨a, b, hab, option_condition⟩ := (h 0 0 le_rfl).2
    exact option_condition (h a b hab).1
  choose a b hab hp using pick
  have lhs := ((lim _ fun J => (hy J).2 (a J)).sub (lim _ fun J => (hy J).2 (b J))).abs
  have rhs := (((𝔘.tendsto_val_of_rep fun J => (y J).step (a J)).sub
    (𝔘.tendsto_val_of_rep fun J => (y J).step (b J))).const_mul φ).add_const ε
  have lt := (v.integral_difference_bound_continuous_lub_embedding hb
    (OrderHomClass.mono 𝔘.cls fun J => (y J).anti (hab J))).trans_lt (lt_add_of_pos_right _ hε)
  filter_upwards [lhs.eventually_lt rhs lt] with J left_kernel_of_one_minus_eps using hp J left_kernel_of_one_minus_eps.le
theorem chi_integral_tendsto_limit (hl : parameter_constraints_modular_lift_approximations σ lam) (hy : A.cubic_dominated_by_u_approximate_embedding_pairing lam c y) (hφ : 0 ≤ φ)
    (hb : v.T.main_estimates_and_descent n.pt.1 φ) (h0 : v.atom_2 n = 0) (bot : ∀ J, χ J ⊥ = 0) (top : ∀ J, χ J ⊤ = 0) :
    Tendsto (fun J => ∫ a, χ J (((lam J : ℝ≥0)⁻¹ • y J).step a)) σ.𝒰
      (𝓝 (v.b (zmod_char_group_homomorphism 𝔘 lam y) n)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, h_dist_bound_6⟩ := exists_pos_mul_lt (div_pos hε three_pos) (2 * dist n chain_of_boxes.o + 2 * φ)
  obtain ⟨K, hK⟩ := exists_nat_ge ((c + δ) / δ)
  rw [div_le_iff₀ hδ] at hK
  have h_symplectic_hypothesis : (0 : ℝ) < δ * (2 * K) := by linarith [c.cast_nonneg (α := ℝ)]
  obtain ⟨η, hη, e⟩ : ∃ η : ℝ, 0 < η ∧ δ * (2 * K) * η = ε / 3 :=
    ⟨ε / 3 / (δ * (2 * K)), by positivity, mul_div_cancel₀ _ h_symplectic_hypothesis.ne'⟩
  have Z_satisfies_relation := v.bessel_function_step_approximation_bound (ultralimit_inherits_admissibility 𝔘 hl hy) hδ hφ h0 hb
    (C := fun i => 𝔘.cls fun J => (y J).step (i * δ * lam J))
    (fun i => step_upper_bound 𝔘 hl hy (by push_cast; linarith)) (fun i => step_lower_bound 𝔘 hl hy _) hK
  have fiber_sum_bound_chart_section_projection := (tendsto_finsetSum (Finset.Ioc (-(K : ℤ)) K) fun i _ =>
    lim _ fun J => (hy J).1.2 (i * δ * lam J)).const_mul δ
  filter_upwards [Metric.tendsto_nhds.1 fiber_sum_bound_chart_section_projection (ε / 3) (by positivity), hl.equiv_nonzero_T,
    chi_step_local_lipschitz_bound 𝔘 lim (fun J => (hy J).1.smul (lam J : ℝ≥0)⁻¹) hb hη] with J h₁ ne minimizer_stability
  have h₂ := (hy.scaled_component_has J).integral_step_riemann_error_bound ((hy J).1.smul _).1 hδ hφ (χ J) (bot J) (top J)
    minimizer_stability (K := K) (by linarith)
  simp only [step_function_structure_entropy_decomposition_determinant.step_scalar_mul ne _ (_ * δ), show lift_sum_formula (A.M.Sub Unit) = 1 from A.mass, mul_one,
    mul_add δ] at h₂
  rw [Real.dist_eq, abs_lt] at h₁ ⊢
  rw [abs_le] at h₂ Z_satisfies_relation
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, Z_satisfies_relation.1, Z_satisfies_relation.2, e]
end Sum

theorem weighted_sum_tendsto_zero_lattice_data_construction_3 (hl : parameter_constraints_modular_lift_approximations σ lam) {r : ℕ → ℕ} (hr : ∀ J, r J ≤ c * lam J) {a : ℕ → ℝ}
    (ha : Tendsto (fun J => a J / σ.u J) σ.𝒰 (𝓝 0)) : Tendsto (fun J =>
      (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), finite_strict_complete_distance.theta_log_map ((y J).step i) * a J) / (lam J * σ.u J))
      σ.𝒰 (𝓝 0) := by
  have lim := ha.abs.const_mul (2 * c : ℝ)
  rw [abs_zero, mul_zero] at lim
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [hl.equiv_nonzero_T, σ.n_eventually_positive] with J left_kernel_of_one_minus_eps hu
  have hp : (0 : ℝ) < lam J * σ.u J := mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero left_kernel_of_one_minus_eps)) hu
  have hs := Finset.sum_le_card_nsmul (Finset.Ioc (-(r J : ℤ)) (r J))
    (fun i => finite_strict_complete_distance.theta_log_map ((y J).step i)) 1 fun i _ =>
      (valued_complete_lattice.val_le_diameter ((y J).step i)).trans_eq A.mass
  rw [Int.card_Ioc, show ((r J : ℤ) - -(r J : ℤ)).toNat = 2 * r J by omega, nsmul_eq_mul,
    mul_one] at hs
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hp, ← Finset.sum_mul, abs_mul, div_le_iff₀ hp, abs_div,
    abs_of_pos hu, abs_of_nonneg (Finset.sum_nonneg fun (i : ℤ) _ =>
      show (0 : ℝ) ≤ finite_strict_complete_distance.theta_log_map ((y J).step i) from valued_complete_lattice.val_nonneg_orthogonal_pair_lattice_steps_3 ((y J).step i))]
  have hr' : (r J : ℝ) ≤ c * lam J := by exact_mod_cast hr J
  calc _ ≤ 2 * c * lam J * |a J| := by gcongr; push_cast at hs; linarith
    _ = _ := by field_simp
theorem corrected_sum_tendsto_target_lattice_data_construction_3 (hl : parameter_constraints_modular_lift_approximations σ lam) {l : lattice_data A σ} (h : l.is_below_scaled_zero) {r : ℕ → ℕ}
    (hy : ∀ J, A.finite_step_range_condition (y J) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y J) (r J) ∧ r J ≤ c * lam J) (n : R.C.X)
    (hn : n.pt.1 = R.C.nat_poly_bound_growth_bound_predicates (R.C.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 (R.U l)) (R.U l)) {a : ℕ → ℝ}
    (ha : Tendsto (fun J => a J / σ.u J) σ.𝒰 (𝓝 (R.C.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 (R.U l)))) :
    Tendsto (fun J => (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), (d.entropy_with_trivial_index (l.S J) (l.t J) ((y J).step i) -
      finite_strict_complete_distance.theta_log_map ((y J).step i) * a J)) / (lam J * σ.u J)) σ.𝒰
      (𝓝 ((valuation_subring_from_prime_ideal_valuation_galois_descent R 𝔘).b (zmod_char_group_homomorphism 𝔘 lam y) n)) := by
  obtain ⟨mem, ⟨φ, hφ⟩, atom_2⟩ := h.U R
  let χ : ℕ → A.M.Sub Unit → ℝ := fun J U =>
    (d.entropy_with_trivial_index (l.S J) (l.t J) U - finite_strict_complete_distance.theta_log_map U * d.entropy_adjusted_by_matrix (l.S J) (l.t J)) / σ.u J
  have bot : ∀ J, χ J ⊥ = 0 := fun J => by simp [χ, d.height_bottom_zero_height_and_prime_bounds_3 (l.word J), finite_strict_complete_distance.rank_bot_zero]
  have top : ∀ J, χ J ⊤ = 0 := fun J => by
    simp [χ, d.height_top_equals, show finite_strict_complete_distance.theta_log_map (⊤ : A.M.Sub Unit) = 1 from A.mass]
  have lim : ∀ U : ℕ → A.M.Sub Unit, (∀ J, A.sub_module_closure_inductive (U J)) →
      Tendsto (fun J => χ J (U J)) σ.𝒰 (𝓝 (R.C.limit_under_at_top_def ((valuation_subring_from_prime_ideal_valuation_galois_descent R 𝔘).conjugate_tau (𝔘.cls U)) n.pt.1)) :=
    fun U hU => by
      obtain ⟨pure, rk⟩ := ultrafilter_limit_exists_lattice_data_construction R U hU
      rw [closure_cls_commutes_with_u R 𝔘 U hU, hn, ← neg_neg (R.C.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 _), ring_like_structure_on_relation.height_shift_by_scaling pure mem,
        neg_mul, mul_comm, ← sub_eq_add_neg]
      exact ((distance_ratio_convergence R h U hU).sub (rk.mul atom_2)).congr fun J => by simp only [χ]; ring
  have h0 : (valuation_subring_from_prime_ideal_valuation_galois_descent R 𝔘).atom_2 n = 0 := by
    change R.C.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 n.pt.1 = 0
    rw [hn, ring_like_structure_on_relation.translate_degree_shift _ mem]
    simp
  have main := chi_integral_tendsto_limit 𝔘 (v := valuation_subring_from_prime_ideal_valuation_galois_descent R 𝔘) lim hl (admissibility_from_rank_bound hy) (by positivity)
    (hn ▸ (ring_like_structure_on_relation.main_estimates_and_descent.mono hφ (le_abs_self φ)).nat_poly_bound_growth_bound_predicates (R.mem l) _) h0 bot top
  have diff : Tendsto (fun J => (d.entropy_adjusted_by_matrix (l.S J) (l.t J) - a J) / σ.u J) σ.𝒰 (𝓝 0) := by
    simpa only [sub_div, sub_self] using atom_2.sub ha
  have sum := main.add (weighted_sum_tendsto_zero_lattice_data_construction_3 (y := y) hl (fun J => (hy J).2.2) diff)
  rw [add_zero] at sum
  refine sum.congr' ?_
  filter_upwards [hl.equiv_nonzero_T, σ.n_eventually_positive] with J left_kernel_of_one_minus_eps hu
  have h_last_bound_4 : (lam J : ℝ) ≠ 0 := Nat.cast_ne_zero.2 left_kernel_of_one_minus_eps
  simp only [step_function_structure_entropy_decomposition_determinant.step_scalar_mul left_kernel_of_one_minus_eps]
  rw [Measure.integral_comp_mul_right (fun a => χ J ((y J).step a)),
    (hy J).2.1.integral_equals_finite_sum _ (bot J) (top J), abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)),
    smul_eq_mul, Finset.mul_sum, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [χ]; field_simp; ring
theorem corrected_sum_with_scaled_a_tendsto_target (hl : parameter_constraints_modular_lift_approximations σ lam) {l : lattice_data A σ} (h : l.is_below_scaled_zero) {r : ℕ → ℕ}
    (hy : ∀ J, A.finite_step_range_condition (y J) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y J) (r J) ∧ r J ≤ c * lam J) (n : R.C.X)
    (hn : n.pt.1 = R.C.nat_poly_bound_growth_bound_predicates (R.C.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 (R.U l)) (R.U l)) :
    Tendsto (fun J => (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), (d.entropy_with_trivial_index (l.S J) (l.t J) ((y J).step i) -
      finite_strict_complete_distance.theta_log_map ((y J).step i) * (R.C.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 (R.U l) * σ.u J))) / (lam J * σ.u J)) σ.𝒰
      (𝓝 ((valuation_subring_from_prime_ideal_valuation_galois_descent R 𝔘).b (zmod_char_group_homomorphism 𝔘 lam y) n)) :=
  corrected_sum_tendsto_target_lattice_data_construction_3 R 𝔘 hl h hy n hn (tendsto_const_nhds.congr'
    (σ.n_eventually_positive.mono fun J hu => (mul_div_cancel_right₀ _ hu.ne').symm))
end lattice_data
end entropy_decomposition_determinant
