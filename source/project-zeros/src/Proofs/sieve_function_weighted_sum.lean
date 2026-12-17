module

public import Proofs.spectral_frame_parameters
public import Proofs.uniform_independence_norm
public import Proofs.finite_sum_convex_fubini
public import Proofs.weighted_integral_cone
public import Proofs.bilinear_integral_bound
public import Proofs.pairwise_independence_sum
public import Proofs.zmod_lift_independence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_error_bounds.sieve_weighted_sum_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

theorem sieve_function_stabilizes_at_large_P {g : Parameters} (sc : sieve_parameter_context) (s : CoefficientData g) (hf : ∀ i, s.f i ≤ sc.n) {P : ℕ}
    (hP : 3 * Real.exp (g.K * g.η) ≤ P) :
    s.defect_term (g.β * Real.exp (g.K * g.η)) (scaling_factor_spectral_character_approximation sc g) P = s.weighted_sum_exp := by
  have hβ := g.beta_pos_x
  have hη := g.h_eta_pos_4
  have hE := Real.exp_pos ((g.K : ℝ) * g.η)
  have hP0 : (0 : ℝ) < P := lt_of_lt_of_le (by positivity) hP
  unfold CoefficientData.defect_term CoefficientData.weighted_sum_exp scaling_factor_spectral_character_approximation
  rw [Finset.filter_true_of_mem]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have h_dim_extension : i < g.K := Finset.mem_range.mp hi
    have exp_nilpotent_intertiner : Real.exp ((i : ℝ) * g.η) ≤ Real.exp (g.K * g.η) := by
      apply Real.exp_le_exp.2
      have : (i : ℝ) ≤ g.K := by exact_mod_cast h_dim_extension.le
      nlinarith
    have hfi : (s.f i : ℝ) ≤ sc.n := by exact_mod_cast hf i
    have h_eisenstein_data : 0 ≤ g.β * Real.exp ((i : ℝ) * g.η) := mul_nonneg hβ.le (Real.exp_pos _).le
    have h1 : (s.f i : ℝ) * (g.β * Real.exp ((i : ℝ) * g.η)) ≤ sc.n * (g.β * Real.exp ((i : ℝ) * g.η)) :=
      mul_le_mul_of_nonneg_right hfi h_eisenstein_data
    have h2 : (sc.n : ℝ) * (g.β * Real.exp ((i : ℝ) * g.η)) ≤ sc.n * (g.β * Real.exp (g.K * g.η)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left exp_nilpotent_intertiner hβ.le) (Nat.cast_nonneg _)
    have hle : (s.f i : ℝ) * (g.β * Real.exp ((i : ℝ) * g.η)) ≤ sc.n * g.β * Real.exp (g.K * g.η) := by
      have e : (sc.n : ℝ) * (g.β * Real.exp (g.K * g.η)) = sc.n * g.β * Real.exp (g.K * g.η) := by ring
      linarith
    rw [min_eq_left hle]
  · intro i _
    have h1 : 3 * (g.β * Real.exp (g.K * g.η)) / P ≤ g.β := by
      rw [div_le_iff₀ hP0]
      nlinarith
    have h2 : g.β ≤ g.β * Real.exp ((i : ℝ) * g.η) := by
      have : 1 ≤ Real.exp ((i : ℝ) * g.η) := Real.one_le_exp (by positivity)
      nlinarith
    linarith

theorem sieve_function_zero_at_zero {g : Parameters} (s : CoefficientData g) (hi : ℝ) (P : ℕ) : s.defect_term hi 0 P = 0 := by
  unfold CoefficientData.defect_term
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [min_eq_right (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg g.beta_pos_x.le (Real.exp_pos _).le)), mul_zero]

theorem congr_ae_exp {g : Parameters} (s : CoefficientData g) : s.morphism_structure (g.β * Real.exp (g.K * g.η)) := by
  intro i hi _ _
  have h1 : (i : ℝ) + 1 ≤ g.K := by exact_mod_cast Nat.succ_le_of_lt hi
  have h2 : ((i : ℝ) + 1) * g.η ≤ g.K * g.η := mul_le_mul_of_nonneg_right h1 g.h_eta_pos_4.le
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h2) g.beta_pos_x.le

theorem character_sum_bound (w : main_construction_data_additive_combinatorics_sieve) {sc : sieve_parameter_context} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.field_sieve_data sc (q α) (a α)) {g : Parameters}
    (ht : ∀ α, g.consistent_weighting (a α)) {z : ℝ} (hz : sc.n * (g.K * g.η) ≤ z) (he : 100 * sc.e * sc.T ≤ 1)
    (X : ∀ α, product_finite_type → ZMod (q α)) (hX : uniform_random_variable fun ω α => X α ω) :
    norm_from_origin (w.multi_sieve_apply J X) ≤ √(Fintype.card σ * (z + 1)) := by
  obtain ⟨hU, hI⟩ := (indep_pi_iff (E := fun α ω => X α ω)).mp hX
  have hc : ∀ α, ((J α).Y (X α)).step_mean = 0 ∧ stabilizer_of_coloring (X α) ((J α).Y (X α)) :=
    fun α => ⟨(J α).mean _ (hU α), (J α).fix _ (hU α)⟩
  obtain ⟨-, hn, -⟩ := block_2 hI hc hc
  have hper : ∀ α, norm_from_origin ((J α).Y (X α)) ^ 2 ≤ z + 1 := by
    intro α
    have h1 := main_construction_data_additive_combinatorics_sieve.field_sieve_data.squared_norm_approx_error_bound w (J α) (hU α)
    have h2 := bilinear_form_bound_additive_combinatorics_sieve_3 (n := sc.n) (ht α) (J α).le_one (J α).iterative_join.1
    have h3 := le_abs_self (norm_from_origin ((J α).Y (X α)) ^ 2 - weighted_integral_sum_additive_combinatorics_sieve sc.n (a α) (a α))
    linarith
  have h2 : norm_from_origin (w.multi_sieve_apply J X) ^ 2 ≤ Fintype.card σ * (z + 1) := by
    rw [show w.multi_sieve_apply J X = span_of_finset_pairwise Finset.univ (fun α => (J α).Y (X α)) from rfl, hn]
    calc _ ≤ ∑ _α : σ, (z + 1) := Finset.sum_le_sum fun α _ => hper α
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc norm_from_origin (w.multi_sieve_apply J X) = √(norm_from_origin (w.multi_sieve_apply J X) ^ 2) := (Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _)).symm
    _ ≤ _ := Real.sqrt_le_sqrt h2

variable (w : main_construction_data_additive_combinatorics_sieve) {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

theorem scaled_vector_properties {N : ℕ} (Ω : σ → ℕ) (P : Nat.Primes) (X : ∀ k : σ × Fin N, product_finite_type → ZMod (q k.1))
    (hX : uniform_random_variable fun ω k => X k ω) (r : σ × Fin N → ℝ≥0) (k : σ × Fin N) :
    (r k • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))).step_mean = 0 ∧
      stabilizer_of_coloring (X k) (r k • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) ∧
      Loc (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1)) ∧
      measurable_wrt (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1)) (X k) := by
  obtain ⟨hU, -⟩ := (indep_pi_iff (E := fun k ω => X k ω)).mp hX
  have h_sum_elim_eq : measurable_wrt (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1)) (X k) := by
    intro ω ω' h
    dsimp only
    rw [h]
  have hL : Loc (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1)) := Loc.pair_relation_base (hU k).1 h_sum_elim_eq
  have hm : (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))).step_mean = 0 :=
    (w.A.toadmissible_structure_entropy_decomposition_determinant.F_d_vanishes (kernel_quotient_valid hL)).1
  refine ⟨by rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, hm, mul_zero], (fixed_set_of_cocycle_nonempty_closed _).1.smul _ _ ((W_Z_satisfies_predicate hL).mono h_sum_elim_eq), hL, h_sum_elim_eq⟩

theorem weighted_sum_decomposition_sieve_weighted_sum_bounds_3 (N : ℕ) (t : ℝ) (Ω : σ → ℕ) (P : Nat.Primes) (A : Finset σ)
    (X : ∀ k : σ × Fin N, product_finite_type → ZMod (q k.1)) (hX : uniform_random_variable fun ω k => X k ω) :
    w.build_mf_scaled_t N t Ω P A X = span_of_finset_pairwise Finset.univ fun k : σ × Fin N =>
      (if k.1 ∈ A then t else 0).toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant
        (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1)) := by
  classical
  obtain ⟨-, hI⟩ := (indep_pi_iff (E := fun k ω => X k ω)).mp hX
  have hc : ∀ k : σ × Fin N, is_nonpositive_on_special_set ((if k.1 ∈ A then t else 0).toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant
        (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) ∧
      stabilizer_of_coloring (X k) ((if k.1 ∈ A then t else 0).toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant
        (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) := by
    intro k
    obtain ⟨h1, h2, -, -⟩ := scaled_vector_properties w Ω P X hX (fun k => (if k.1 ∈ A then t else 0).toNNReal) k
    exact ⟨zero_implies_vanishing_under_hypothesis w.A.prod h1, h2⟩
  obtain ⟨K, hK, hmem, -⟩ := exists_normed_set_containing_family hI hc
  have hsplit : (Finset.univ : Finset (σ × Fin N)) =
      Finset.univ.filter (fun k : σ × Fin N => k.1 ∈ A) ∪ Finset.univ.filter (fun k : σ × Fin N => ¬ k.1 ∈ A) :=
by
    ext k
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    exact em _
  rw [hsplit, finite_sum_disjoint_union_additive_combinatorics_sieve_3 hK (Finset.disjoint_filter.2 fun _ _ h1 h2 => h2 h1) (fun k _ => hmem k)]
  have h0 : span_of_finset_pairwise (Finset.univ.filter fun k : σ × Fin N => ¬ k.1 ∈ A) (fun k : σ × Fin N =>
      (if k.1 ∈ A then t else 0).toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant
        (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) = 0 := by
    rw [finset_sum_congr_modular_pair_constructions (v := fun _ => (0 : w.A.M.F)) fun k hk => by
      rw [if_neg (Finset.mem_filter.mp hk).2, Real.toNNReal_zero, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3]]
    exact sum_of_zero_is_zero_additive_combinatorics_sieve _
  rw [h0, op_zero_right]
  unfold main_construction_data_additive_combinatorics_sieve.build_mf_scaled_t
  exact finset_sum_congr_modular_pair_constructions fun k hk => by rw [if_pos (Finset.mem_filter.mp hk).2]

theorem constructed_object_vanishes_with_bound (N : ℕ) {t : ℝ} (ht : 0 ≤ t) (Ω : σ → ℕ) (P : Nat.Primes) (A : Finset σ)
    (X : ∀ k : σ × Fin N, product_finite_type → ZMod (q k.1)) (hX : uniform_random_variable fun ω k => X k ω) {z : ℝ}
    (norm_nonneg_z : 0 ≤ z) (hq : ∀ α, Real.log (q α) ≤ z) :
    norm_from_origin (w.build_mf_scaled_t N t Ω P A X) ≤ t * √(Fintype.card σ * N * z) := by
  classical
  rw [weighted_sum_decomposition_sieve_weighted_sum_bounds_3 w N t Ω P A X hX]
  obtain ⟨hU, hI⟩ := (indep_pi_iff (E := fun k ω => X k ω)).mp hX
  have hc := fun k => scaled_vector_properties w Ω P X hX (fun k => (if k.1 ∈ A then t else 0).toNNReal) k
  obtain ⟨-, hn, -⟩ := block_2 hI (fun k => ⟨(hc k).1, (hc k).2.1⟩) (fun k => ⟨(hc k).1, (hc k).2.1⟩)
  have hper : ∀ k : σ × Fin N, norm_from_origin ((if k.1 ∈ A then t else 0).toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant
      (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) ^ 2 ≤ t ^ 2 * z := by
    intro k
    obtain ⟨-, -, hL, h_sum_elim_eq⟩ := hc k
    have one_le_h := entropy_deterministic_map (hU k).1 h_sum_elim_eq
    have h_coeff_vanishes_2 : H (X k) ≤ Real.log (Fintype.card (ZMod (q k.1))) := additive_combinatorics_sieve.entropy_upper_bound_log_card (hU k).1
    rw [ZMod.card] at h_coeff_vanishes_2
    have zmod_two_2 : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) ^ 2 ≤ z := by
      rw [norm_sq_W_eq_H hL]; linarith [hq k.1]
    have hs : (((if k.1 ∈ A then t else 0).toNNReal : ℝ≥0) : ℝ) ≤ t := by
      split_ifs <;> simp [ht]
    have hs0 : (0 : ℝ) ≤ ((if k.1 ∈ A then t else 0).toNNReal : ℝ≥0) := NNReal.coe_nonneg _
    rw [norm_smul_nnreal, mul_pow]
    have pfaffian_as_determinant_of_submatrix : (((if k.1 ∈ A then t else 0).toNNReal : ℝ≥0) : ℝ) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hs0 hs 2
    exact mul_le_mul pfaffian_as_determinant_of_submatrix zmod_two_2 (sq_nonneg _) (sq_nonneg _)
  have h2 : norm_from_origin (span_of_finset_pairwise Finset.univ fun k : σ × Fin N => (if k.1 ∈ A then t else 0).toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant
      (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) ^ 2 ≤
        (t * √(Fintype.card σ * N * z)) ^ 2 := by
    rw [hn]
    calc _ ≤ ∑ _k : σ × Fin N, t ^ 2 * z := Finset.sum_le_sum fun k _ => hper k
      _ = t ^ 2 * (Fintype.card σ * N * z) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
      _ = (t * √(Fintype.card σ * N * z)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
  calc _ = √(norm_from_origin (span_of_finset_pairwise Finset.univ fun k : σ × Fin N => (if k.1 ∈ A then t else 0).toNNReal •
        kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) ^ 2) :=
        (Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _)).symm
    _ ≤ √((t * √(Fintype.card σ * N * z)) ^ 2) := Real.sqrt_le_sqrt h2
    _ = t * √(Fintype.card σ * N * z) := Real.sqrt_sq (mul_nonneg ht (Real.sqrt_nonneg _))

end spectral_character_approximation.sieve_error_bounds.sieve_weighted_sum_bounds
