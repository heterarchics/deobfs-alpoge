module
public import Proofs.extension_data_structure
public import Proofs.weighted_sum_step_decomposition

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.good_tower_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field spectral_character_approximation.lattice_approximation_and_height_bounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def def_trivial_phi_block_function (E : main_structure_spectral_character_approximation L) (F : ℕ → main_structure_spectral_character_approximation.quotient_valid_sections L) (r i : ℕ) (τ : L ≃ₐ[ℚ] L) : CoefficientData E.g where
  φ := fun _ => 1
  f := fun t => if t % E.N₁ < E.N₁ - 1 ∧ t / E.N₁ < E.alg_closure_zmod_p_unitary_approximation_setup then F (min i r) τ (t / E.N₁) else 0
  phi_le_one := fun _ => le_rfl
  φ_one := fun _ _ => rfl

theorem trivial_phi_block_f_unfold (E : main_structure_spectral_character_approximation L) (F : ℕ → main_structure_spectral_character_approximation.quotient_valid_sections L) (r i : ℕ) (τ : L ≃ₐ[ℚ] L) (t : ℕ) :
    (def_trivial_phi_block_function E F r i τ).f t =
      if t % E.N₁ < E.N₁ - 1 ∧ t / E.N₁ < E.alg_closure_zmod_p_unitary_approximation_setup then F (min i r) τ (t / E.N₁) else 0 := rfl

theorem trivial_phi_block_phi_unfold (E : main_structure_spectral_character_approximation L) (F : ℕ → main_structure_spectral_character_approximation.quotient_valid_sections L) (r i : ℕ) (τ : L ≃ₐ[ℚ] L) (t : ℕ) :
    (def_trivial_phi_block_function E F r i τ).φ t = 1 := rfl

theorem div_mod_interval_equiv {N j t : ℕ} (hN : 0 < N) :
    (j * N ≤ t ∧ t < j * N + (N - 1)) ↔ (t / N = j ∧ t % N < N - 1) := by
  have e := Nat.div_add_mod t N
  have hm := Nat.mod_lt t hN
  have eval_rename_sum_inr_eq_aeval_map : j * N = N * j := mul_comm _ _
  constructor
  · rintro ⟨h1, h2⟩
    have hd : t / N = j := by
      refine Nat.div_eq_of_lt_le h1 ?_
      have h3 : t < j * N + N := by omega
      simpa [Nat.succ_mul, add_mul] using h3
    refine ⟨hd, ?_⟩
    rw [hd] at e
    omega
  · rintro ⟨hd, h2⟩
    rw [hd] at e
    omega

theorem sum_indicator_reindex (E : main_structure_spectral_character_approximation L) (f : main_structure_spectral_character_approximation.quotient_valid_sections L) (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) :
    (∑ t ∈ Finset.range E.g.K, if k < (if t % E.N₁ < E.N₁ - 1 ∧ t / E.N₁ < E.alg_closure_zmod_p_unitary_approximation_setup then f τ (t / E.N₁) else 0)
      then (1 : ℝ≥0) * (E.g.pairing_map t).indicator 1 μ else 0) =
    ∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, if k < f τ j then (E.union_of_sets_for_block j).indicator 1 μ else 0 := by
  have hN : 0 < E.N₁ := by have := E.h_n1_lower_bound; omega
  rw [E.frame_K_transformation, ← Finset.sum_fiberwise_of_maps_to (t := Finset.range E.alg_closure_zmod_p_unitary_approximation_setup) (g := fun t => t / E.N₁)
    (fun t ht => by
      rw [Finset.mem_range] at ht ⊢
      exact Nat.div_lt_of_lt_mul ht)]
  beta_reduce
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have h_finite_set_3 : (E.union_of_sets_for_block j).indicator (1 : ℝ → ℝ≥0) μ = ∑ t ∈ E.index_block j, (E.g.pairing_map t).indicator 1 μ := by
    unfold main_structure_spectral_character_approximation.union_of_sets_for_block
    exact Finset.indicator_biUnion_apply _ _ (fun a _ b _ hab => E.g.disjoint_intervals hab) μ
  have hmem : ∀ t, t ∈ E.index_block j ↔ (t / E.N₁ = j ∧ t % E.N₁ < E.N₁ - 1) := fun t => by
    unfold main_structure_spectral_character_approximation.index_block
    have e1 : (j + 1) * E.N₁ - 1 = j * E.N₁ + (E.N₁ - 1) := by
      rw [add_mul, one_mul]
      omega
    rw [Finset.mem_Ico, e1]
    exact div_mod_interval_equiv hN
  have hsub : E.index_block j ⊆ (Finset.range (E.N₁ * E.alg_closure_zmod_p_unitary_approximation_setup)).filter (fun t => t / E.N₁ = j) := by
    intro t ht
    obtain ⟨hd, hm⟩ := (hmem t).1 ht
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, hd⟩
    have e := Nat.div_add_mod t E.N₁
    rw [hd] at e
    have h1 : E.N₁ * (j + 1) ≤ E.N₁ * E.alg_closure_zmod_p_unitary_approximation_setup := Nat.mul_le_mul_left _ hj
    have e2 : E.N₁ * (j + 1) = E.N₁ * j + E.N₁ := by ring
    omega
  rw [← Finset.sum_subset hsub ?_]
  · rw [h_finite_set_3]
    split_ifs with hk
    · refine Finset.sum_congr rfl fun t ht => ?_
      obtain ⟨hd, hm⟩ := (hmem t).1 ht
      have hA : t % E.N₁ < E.N₁ - 1 ∧ t / E.N₁ < E.alg_closure_zmod_p_unitary_approximation_setup := ⟨hm, by rw [hd]; exact hj⟩
      rw [if_pos hA, hd, if_pos hk, one_mul]
    · refine Finset.sum_eq_zero fun t ht => ?_
      obtain ⟨hd, hm⟩ := (hmem t).1 ht
      have hA : t % E.N₁ < E.N₁ - 1 ∧ t / E.N₁ < E.alg_closure_zmod_p_unitary_approximation_setup := ⟨hm, by rw [hd]; exact hj⟩
      rw [if_pos hA, hd, if_neg hk]
  · intro t ht hnot
    rw [Finset.mem_filter] at ht
    have hm : ¬ t % E.N₁ < E.N₁ - 1 := fun hm => hnot ((hmem t).2 ⟨ht.2, hm⟩)
    rw [if_neg (show ¬ (t % E.N₁ < E.N₁ - 1 ∧ t / E.N₁ < E.alg_closure_zmod_p_unitary_approximation_setup) from fun h => hm h.1)]
    simp

theorem exists_covering_family (E : main_structure_spectral_character_approximation L) {m r : ℕ} {F : ℕ → main_structure_spectral_character_approximation.quotient_valid_sections L} (hF : E.bounded_increment_path m r F) :
    ∃ approximation_step_frobenius_approximation_convergence : ℕ → (L ≃ₐ[ℚ] L), ∀ (n : ℕ) (ϑ : ℝ), n = r → (E.P : ℝ) * (1 - 1 / E.sc.T) ≤ ϑ →
      ∃ C : sieve_data_structure_lattice_approximation_and_height_bounds E.g m n approximation_step_frobenius_approximation_convergence ϑ, ∀ i ≤ n, C.weighted_step_function i = E.mk_word (F i) := by
  classical
  obtain ⟨hF0, hFs, h_in_weight_submodule_2⟩ := hF
  choose! approximation_step_frobenius_approximation_convergence pair_element j_eq_j_prime reduce_polynomial_identity_to_S using hFs
  refine ⟨approximation_step_frobenius_approximation_convergence, fun n ϑ hn h_threshold_pos => ?_⟩
  have hN : 0 < E.N₁ := by have := E.h_n1_lower_bound; omega
  have h_ball_bound_2 : Real.exp (((E.N₁ - 1 : ℕ) : ℝ) * E.g.η) ≤ ϑ := by
    have hη := E.g.h_eta_pos_4
    have h1 : ((E.N₁ - 1 : ℕ) : ℝ) * E.g.η ≤ 1 / 50 := by
      have h0 : ((E.N₁ - 1 : ℕ) : ℝ) ≤ E.N₁ := by exact_mod_cast Nat.sub_le _ _
      nlinarith [E.eta_lower_bound]
    have h2 : Real.exp (1 / 50 : ℝ) ≤ 2 := by
      have h := Real.abs_exp_sub_one_sub_id_le (x := 1 / 50) (by rw [abs_le]; constructor <;> norm_num)
      rw [abs_le] at h
      nlinarith [h.2]
    have hT : (1 : ℝ) / E.sc.T ≤ 1 / 100 := by
      rw [div_le_div_iff₀ (by linarith [E.sc.sc_T_lower_bound]) (by norm_num)]
      linarith [E.sc.sc_T_lower_bound]
    have hP : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.lower_bound_on_M
    calc Real.exp (((E.N₁ - 1 : ℕ) : ℝ) * E.g.η) ≤ Real.exp (1 / 50) := Real.exp_le_exp.2 h1
      _ ≤ 2 := h2
      _ ≤ (E.P : ℝ) * (1 - 1 / E.sc.T) := by nlinarith
      _ ≤ ϑ := h_threshold_pos
  refine ⟨{
      S := fun i τ => def_trivial_phi_block_function E F r i τ
      l := fun i => pair_element i * E.N₁
      Lw := fun _ => E.N₁ - 1
      phi_factorization := fun _ _ _ => rfl
      f_eval_valuation_le_one := ?_
      nonzero_neq_implies_zero := ?_
      weight_formula_mid_range := fun _ _ => h_ball_bound_2
      pow_is_valid_configuration := ?_
      frobenius_stability := ?_ }, ?_⟩
  · intro i τ t
    simp only [trivial_phi_block_f_unfold]
    split_ifs
    · exact h_in_weight_submodule_2 _ (min_le_right _ _) _ _
    · exact Nat.zero_le _
  · intro τ t
    simp only [trivial_phi_block_f_unfold, Nat.zero_min, hF0]
    simp
  · intro i hi t
    have hir : i < r := by omega
    have hjk := j_eq_j_prime i hir
    have hw : (pair_element i * E.N₁ ≤ t ∧ t < pair_element i * E.N₁ + (E.N₁ - 1)) ↔ (t / E.N₁ = pair_element i ∧ t % E.N₁ < E.N₁ - 1) :=
      div_mod_interval_equiv hN
    simp only [trivial_phi_block_f_unfold, min_eq_left (show i + 1 ≤ r by omega), min_eq_left hir.le, reduce_polynomial_identity_to_S i hir,
      Function.update_self, Function.update_apply, hw]
    clear reduce_polynomial_identity_to_S h_in_weight_submodule_2 hw
    split_ifs <;> simp_all <;> omega
  · intro i hi τ' hτ'
    have hir : i < r := by omega
    funext t
    simp only [trivial_phi_block_f_unfold, min_eq_left (show i + 1 ≤ r by omega), min_eq_left hir.le, reduce_polynomial_identity_to_S i hir,
      Function.update_apply, if_neg hτ']
  · intro i hi
    funext τ k μ
    simp only [sieve_data_structure_lattice_approximation_and_height_bounds.weighted_step_function, CoefficientData.iterative_join, main_structure_spectral_character_approximation.mk_word, trivial_phi_block_f_unfold, trivial_phi_block_phi_unfold,
      min_eq_left (show i ≤ r by omega)]
    exact sum_indicator_reindex E (F i) τ k μ

end spectral_character_approximation.good_tower_construction

end
