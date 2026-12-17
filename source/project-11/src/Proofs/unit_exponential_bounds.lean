import Proofs.diophantine_weight_bounds
import Proofs.coefficient_update_bounds

open scoped NNReal BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous.scale_params
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework
open bounded_height_framework.G (partition_block is_norm_on_R2)

variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : parameter_data_structure d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem distinct_prime_is_unit_zmod {q P : Nat.Primes} (h : P ≠ q) (k : ℕ) :
    IsUnit (((q : ℕ) : ZMod ((P : ℕ) ^ k))) :=
  (ZMod.isUnit_iff_coprime _ _).2 <|
    ((Nat.coprime_primes q.2 P.2).2 fun e => h (Subtype.ext e.symm)).pow_right k

theorem unit_construction_from_hypotheses (h : K.parameter_constraints_decaying_lambda_parameters) (hs : valid_dependency_structure K dep τ)
    (R : approximation_data_diophantine_approximation_construction K dep τ) (q : Nat.Primes) (m : ℕ) (g : exists_renaming_subgroup)
    (hoff : disagreement_probability_le (apply_function_to_family g R.Z) (compose_integer_map (g_interpolation_def K dep τ (((q : ℕ) : ℤ) ^ m)) R.Z) (K.π
        / 4)) :
    group_action_approximation.existence_good_family K.level R.I R.promoted_Z g⁻¹ (10 * K.π) 1 := by
  set u : ℤ := ((q : ℕ) : ℤ) ^ m
  set L : is_norm_on_R2 dep → integer_field_index :=
      fun β ω => compose_integer_map (g_interpolation_def K dep τ u) R.Z (promote_node K dep τ β) ω
  have hπ : 0 < K.π := h.normalized_squared_norm.1
  obtain ⟨B, hB, cubic_diophantine_bound_for_helper_fn⟩ := (parameter_data_structure.level_bound_and_transfer_existence h (g := 1) (Z' := R.Z ∘ Sum.inr)
    (probabilistic_invariance_under_embedding_main R.Z (node_weight_diophantine_approximation_construction K dep) 0 R.indexed_family_indep Function.Embedding.inr)
    (fun α => (level_size_membership h (.inr α)).2) (card_bound_Q15 h hs).2.2).1
  have twisted_steps_complement_2 : disagreement_probability_le L (apply_function_to_family g R.promoted_Z) (K.π / 4) :=
    approx_congruence_symmetric_main _ _ _ (approx_congruence_composition_proof _ _ _ hoff fun β v => v (promote_node K dep τ β))
  refine ⟨insert q B, ?_, fun P hP theta_in_nonunits => ?_⟩
  · have : ((insert q B).card : ℝ) ≤ B.card + 1 := by exact_mod_cast Finset.card_insert_le q B
    linarith
  have h_pow_bound_3 : P ≠ q := fun e => theta_in_nonunits (e ▸ Finset.mem_insert_self q B)
  obtain ⟨E₀, h_disjoint_surj_2⟩ := cubic_diophantine_bound_for_helper_fn P hP fun h => theta_in_nonunits (Finset.mem_insert_of_mem h)
  obtain ⟨E, hE, hind⟩ := (group_action_approximation.auxiliary_result_from_hypothesis_bundle main_hypothesis_holds_multivariate_polynomial_homogeneous_3 hypotheses_bundle_holds
      lattice_approximation.main_conjunction_holds_lattice_approximation).2.2.2.2.2.2.1 _
    (R.Z ∘ Sum.inr) R.I R.I' E₀ K.π (fun α => R.depends_on_z α) R.disjoint_spans_preserved h_disjoint_surj_2
  let U := (distinct_prime_is_unit_zmod h_pow_bound_3 n).unit ^ m
  let f : partition_block dep → (index_type_with_power K dep → ℤ) → ℤ := fun β => (exists_decomposition_at_beta hs u β).choose
  let Y : probabilistic_independence_bounds.independent_family_measure.dependent_fin_family_type R.I → index_type_with_power K dep → ℤ :=
    fun c x => R.Z (.inl x) (extend_fin_fun R.I c)
  let w : is_norm_on_R2 dep → (ZMod ((P : ℕ) ^ n))ˣ := fun α =>
    if α.2 then 1 else U ^ degree_bound_diophantine_approximation_construction K τ (G.partition_block.fst_2 α.1)
  let s : probabilistic_independence_bounds.independent_family_measure.dependent_fin_family_type R.I → is_norm_on_R2 dep → ZMod ((P : ℕ) ^ n) := fun c α =>
    if α.2 then 0 else ((f α.1 (Y c) : ℤ) : ZMod ((P : ℕ) ^ n))
  let e : probabilistic_independence_bounds.independent_family_measure.dependent_fin_family_type R.I →
      (is_norm_on_R2 dep → ZMod ((P : ℕ) ^ n)) ≃ (is_norm_on_R2 dep → ZMod ((P : ℕ) ^ n)) :=
    fun c => Equiv.piCongrRight fun α => (Units.mulLeft (w α)).trans (Equiv.addLeft (s c α))
  obtain ⟨hU, hI⟩ := probabilistic_independence_bounds.Indep.upper_unipotent_3x3 hE.1 hind e
  let E₁ : is_norm_on_R2 dep → product_finite_type → ZMod ((P : ℕ) ^ n) := fun α ω =>
    e (probabilistic_independence_bounds.coordinate_projection_probabilistic_independence_bounds R.I ω) (fun α => E α ω) α
  have key : ∀ ω, (∀ α, E α ω = ((R.Z (.inr α) ω : ℤ) : ZMod ((P : ℕ) ^ n))) → ∀ β,
      E₁ β ω = ((L β ω : ℤ) : ZMod ((P : ℕ) ^ n)) := by
    rintro ω hω ⟨β, _ | _⟩
    · have hY : Y (probabilistic_independence_bounds.coordinate_projection_probabilistic_independence_bounds R.I ω) = (fun α => R.Z α ω) ∘ Sum.inl :=
        funext fun x => probabilistic_independence_bounds.independent_family_measure.depends_on_reindex_eq (R.depends_on_inl x) ω
      change s (probabilistic_independence_bounds.coordinate_projection_probabilistic_independence_bounds R.I ω) (β, false) + (w (β, false) : ZMod ((P : ℕ) ^ n)) *
        E (β, false) ω = _
      simp only [s, w, L, U, compose_integer_map, Bool.false_eq_true, ↓reduceIte, hY, hω,
        (exists_decomposition_at_beta hs u β).choose_spec (fun α => R.Z α ω)]
      push_cast [Units.val_pow_eq_pow_val, IsUnit.unit_spec, u]
      ring
    · change s (probabilistic_independence_bounds.coordinate_projection_probabilistic_independence_bounds R.I ω) (β, true) + (w (β, true) : ZMod ((P : ℕ) ^ n)) *
        E (β, true) ω = _
      simp [s, w, L, hω, compose_integer_map, promote_node, g_interpolation_def]
  have h_approx_condition : approximation_by_modular_encoding ((P : ℕ) ^ n) L E₁ K.π := by
    refine ⟨hU, le_trans (MeasureTheory.measureReal_mono fun ω hω => ?_) hE.2⟩
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hc
    push Not at hc
    obtain ⟨α, hα⟩ := hω
    exact hα (key ω hc α)
  have w_unipotent := proof_group_action_invariance _ (apply_function_to_family g R.promoted_Z) E₁ _ (height_shift_under_equivalence_holds _ _ _ E₁ K.π (K.π /
      4) h_approx_condition twisted_steps_complement_2)
    (fun β => (R.indexed_family_indep.1 (promote_node K dep τ β)).loc_rename g) g⁻¹
  have h_rk_apply : apply_function_to_family g⁻¹ (apply_function_to_family g R.promoted_Z) = R.promoted_Z := by
    funext β
    change loc_rename (g⁻¹ * g) (R.promoted_Z β) = R.promoted_Z β
    rw [inv_mul_cancel]
    rfl
  rw [h_rk_apply] at w_unipotent
  refine ⟨fun α => loc_rename g⁻¹ (E₁ α), modular_approx_monotone_main _ _ _ _ _ w_unipotent (by linarith), ?_⟩
  have hfix : (fun ω α => loc_rename g⁻¹⁻¹ (loc_rename g⁻¹ (E₁ α)) ω) = fun ω α => E₁ α ω := by
    funext ω α
    change loc_rename (g⁻¹⁻¹ * g⁻¹) (E₁ α) ω = E₁ α ω
    rw [inv_mul_cancel]
    rfl
  rwa [hfix]

namespace step_condition_diophantine_approximation_construction
variable {R : approximation_data_diophantine_approximation_construction K dep τ} {q : Nat.Primes} {m : ℕ}

private theorem tau_j_log_bound (h : K.parameter_constraints_decaying_lambda_parameters) (hs : valid_dependency_structure K dep τ)
    (hg : step_condition_diophantine_approximation_construction R q m) (l : ι) :
    τ l * K.J ≤ (m * degree_bound_diophantine_approximation_construction K τ l : ℕ) * Real.log (q : ℕ) ∧
      (m * degree_bound_diophantine_approximation_construction K τ l : ℕ) * Real.log (q : ℕ) ≤ 2 * K.J := by
  obtain ⟨-, hr, hlo, hhi⟩ := weight_two_sided_bounds hs l
  have g_nonzero_tau : (0 : ℝ) ≤ τ l := (τ l).coe_nonneg
  have hr' : (degree_bound_diophantine_approximation_construction K τ l : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast hr
  have hQ := h.Q_pow_gap_exceeds_100 (i := 0) (j := 13) (by norm_num)
  have left_kernel_of_one_minus_eps : (K.Q : ℝ) ^ 13 * K.scaled_J_constant = K.J := h.q_pow_13_times_eq_J
  have hb : (K.Q : ℝ) ^ 13 * (K.J / (K.Q : ℝ) ^ 60) = K.J / (K.Q : ℝ) ^ 47 :=
    h.Q_pow_mul_div_cancel K.J (by norm_num)
  have hb' : 100 * (K.J / (K.Q : ℝ) ^ 47) ≤ K.scaled_J_constant :=
    h.div_Q_pow_anti_le h.j_positive.le (by norm_num)
  have hX := h.good_seq_iterated_bound.1
  have hL := h.pos_constant_q_pow_bounds_3
  rw [Nat.cast_mul, mul_comm (m : ℝ), mul_assoc]
  have hx0 : 0 ≤ (m : ℝ) * Real.log (q : ℕ) := by nlinarith [hg.lo]
  constructor
  · nlinarith [mul_le_mul hlo hg.lo (by nlinarith) (by positivity), mul_le_mul_of_nonneg_left
      (h.Q_pow_positive 13).le g_nonzero_tau]
  · nlinarith [mul_le_mul hr' (hg.hi.trans (by linarith : _ ≤ K.scaled_J_constant)) hx0 (by positivity)]

private theorem exponential_inequality_from_coefficients (h : K.parameter_constraints_decaying_lambda_parameters) (hs : valid_dependency_structure K dep τ)
    (hg : step_condition_diophantine_approximation_construction R q m) {z : ι → ℤ}
    (hz : bounded_by_weights K q (fun l => m * degree_bound_diophantine_approximation_construction K τ l) z) (β : partition_block dep) :
    |(z (G.partition_block.fst_2 β) : ℝ)| * Real.exp (node_weight_diophantine_approximation_construction K dep (.inr (β, true)) + K.dist_approx) ≤
      Real.exp (node_weight_diophantine_approximation_construction K dep (promote_node K dep τ (β, false))) := by
  set r := degree_bound_diophantine_approximation_construction K τ (G.partition_block.fst_2 β)
  have hW : node_weight_diophantine_approximation_construction K dep (promote_node K dep τ (β, false)) = K.scale_param_2 + r * K.scaled_J_constant :=
    weight_linear_in_index β (weight_two_sided_bounds hs _).2.1
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast (weight_two_sided_bounds hs _).1
  have hq : (0 : ℝ) < (q : ℕ) := Nat.cast_pos.2 q.2.pos
  have house_pow_le_pow_house : ((q : ℕ) : ℝ) ^ (m * r) ≤ Real.exp (r * K.scaled_J_constant) := by
    rw [← Real.exp_log (pow_pos hq _), Real.log_pow, Real.exp_le_exp, Nat.cast_mul]
    have := mul_le_mul_of_nonneg_left (hg.hi.trans (sub_le_self _ h.good_seq_iterated_bound.1))
      (by positivity : (0 : ℝ) ≤ r)
    linarith
  rw [hW, show node_weight_diophantine_approximation_construction K dep (.inr (β, true)) = K.dist_approx from rfl]
  calc |(z (G.partition_block.fst_2 β) : ℝ)| * Real.exp (K.dist_approx + K.dist_approx)
      ≤ Real.exp (r * K.scaled_J_constant) * Real.exp (K.J / (K.Q : ℝ) ^ 12) *
          Real.exp (K.dist_approx + K.dist_approx) := by gcongr; exact (hz _).trans (by gcongr)
    _ ≤ Real.exp (K.scale_param_2 + r * K.scaled_J_constant) := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      linarith [h.good_seq_iterated_bound.2.2.2.1]

theorem exists_equiv_data (h : K.parameter_constraints_decaying_lambda_parameters) (hs : valid_dependency_structure K dep τ) (hg : step_condition_diophantine_approximation_construction R q m) :
    (∀ l, τ l * K.J ≤ (m * degree_bound_diophantine_approximation_construction K τ l : ℕ) * Real.log (q : ℕ) ∧
        (m * degree_bound_diophantine_approximation_construction K τ l : ℕ) * Real.log (q : ℕ) ≤ 2 * K.J) ∧
      ∃ mv : (ι → ℤ) → exists_renaming_subgroup, mv 0 = 1 ∧
        ∀ z, bounded_by_weights K q (fun l => m * degree_bound_diophantine_approximation_construction K τ l) z →
          disagreement_probability_le (apply_function_to_family (mv z) R.Z) (compose_integer_map (lifted_operator_z K dep τ z) R.Z) K.π ∧
            disagreement_probability_le (apply_function_to_family (mv z) R.promoted_Z) (G.step_update dep z R.promoted_Z) K.π := by
  refine ⟨hg.tau_j_log_bound h hs, ?_⟩
  have hsep : valid_tree_structure (fun β : partition_block dep => promote_node K dep τ (β, false))
      fun β => (.inr (β, true) : extended_index_type_diophantine_approximation_construction K dep) :=
    ⟨fun β β' e => (Prod.mk.inj (encoding_map_injective_diophantine_approximation_construction hs e)).1,
      fun β β' e => Bool.false_ne_true (Prod.mk.inj (encoding_map_injective_diophantine_approximation_construction hs e)).2⟩
  have hex : ∀ z, ∃ g : exists_renaming_subgroup, bounded_by_weights K q (fun l => m * degree_bound_diophantine_approximation_construction K τ l) z →
      disagreement_probability_le (apply_function_to_family g R.Z) (compose_integer_map (lifted_operator_z K dep τ z) R.Z) K.π := fun z => by
    by_cases hz : bounded_by_weights K q (fun l => m * degree_bound_diophantine_approximation_construction K τ l) z
    · obtain ⟨g, hg'⟩ := h.main_existence_with_bound (fun β => z (G.partition_block.fst_2 β)) hsep hs.partition_card_le
        R.indexed_family_indep (hg.exponential_inequality_from_coefficients h hs hz)
      exact ⟨g, fun _ => hg'.trans (by linarith [h.normalized_squared_norm.1])⟩
    · exact ⟨1, fun h => absurd h hz⟩
  classical
  refine ⟨fun z => if z = 0 then 1 else (hex z).choose, by simp, fun z hz => ?_⟩
  have key : disagreement_probability_le (apply_function_to_family (if z = 0 then 1 else (hex z).choose) R.Z)
      (compose_integer_map (lifted_operator_z K dep τ z) R.Z) K.π := by
    split_ifs with h0
    · subst h0
      have e : compose_integer_map (lifted_operator_z K dep τ 0) R.Z = R.Z := by
        funext x ω
        simp [compose_integer_map, lifted_operator_z, tree_update_map]
      rw [e, show apply_function_to_family 1 R.Z = R.Z from rfl]
      simp [disagreement_probability_le, probabilistic_independence_bounds.probability_x, h.normalized_squared_norm.1.le]
    · exact (hex z).choose_spec hz
  refine ⟨key, ?_⟩
  have e : G.step_update dep z R.promoted_Z =
      fun α ω => compose_integer_map (lifted_operator_z K dep τ z) R.Z (promote_node K dep τ α) ω := by
    funext α ω
    have e := congrFun (compose_eq_G hs z fun x => R.Z x ω) α
    rcases α with ⟨β, _ | _⟩ <;> simpa [G.step_update, approximation_data_diophantine_approximation_construction.promoted_Z, compose_integer_map] using e.symm
  rw [e]
  exact approx_congruence_composition_proof _ _ _ key fun α v => v (promote_node K dep τ α)

end step_condition_diophantine_approximation_construction

end multivariate_polynomial_homogeneous.scale_params
