module

public import Proofs.sieve_weighted_bounds
public import Proofs.weighted_sum_truncation
public import Proofs.frobenius_embedding_identities

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.sieve_support_properties.sub_2

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

theorem arithmetic_progression_interval_card_bound (u s a l : ℝ) (hs : 0 < s) (K : ℕ) :
    ((Finset.range K).filter (fun i : ℕ => a ≤ u + i * s ∧ u + i * s < a + l)).card ≤ ⌈l / s⌉₊ := by
  classical
  rcases ((Finset.range K).filter (fun i : ℕ => a ≤ u + i * s ∧ u + i * s < a + l)).eq_empty_or_nonempty
    with h | h
  · rw [h]; simp
  · have hi₀ := Finset.min'_mem _ h
    have hsub : (Finset.range K).filter (fun i : ℕ => a ≤ u + i * s ∧ u + i * s < a + l) ⊆
        Finset.Ico (Finset.min' _ h) (Finset.min' _ h + ⌈l / s⌉₊) := by
      intro i hi
      have h1 := Finset.min'_le _ i hi
      have hi' := (Finset.mem_filter.1 hi).2
      have k_nonneg := (Finset.mem_filter.1 hi₀).2
      rw [Finset.mem_Ico]
      refine ⟨h1, ?_⟩
      have he : ((i : ℝ) - (Finset.min' _ h : ℕ)) * s = (u + i * s) - (u + (Finset.min' _ h : ℕ) * s) := by ring
      have h2 : ((i : ℝ) - (Finset.min' _ h : ℕ)) * s < l := by rw [he]; linarith [hi'.2, k_nonneg.1]
      have h3 : (i : ℝ) - (Finset.min' _ h : ℕ) < l / s := by rw [lt_div_iff₀ hs]; linarith
      have h4 : (i : ℝ) < (Finset.min' _ h : ℕ) + (⌈l / s⌉₊ : ℕ) := by linarith [Nat.le_ceil (l / s)]
      exact_mod_cast h4
    calc _ ≤ (Finset.Ico (Finset.min' _ h) (Finset.min' _ h + ⌈l / s⌉₊)).card := Finset.card_le_card hsub
      _ = ⌈l / s⌉₊ := by simp

theorem sparse_sum_bound_by_interval_count (u s a l M : ℝ) (hs : 0 < s) (K : ℕ) (f : ℕ → ℝ) (hM : 0 ≤ M)
    (hf : ∀ i, f i ≤ M) (hz : ∀ i : ℕ, ¬ (a ≤ u + i * s ∧ u + i * s < a + l) → f i = 0) :
    ∑ i ∈ Finset.range K, f i ≤ ⌈l / s⌉₊ * M := by
  classical
  rw [← Finset.sum_filter_of_ne (p := fun i : ℕ => a ≤ u + i * s ∧ u + i * s < a + l)
    (fun i _ hi => by by_contra h; exact hi (hz i h))]
  calc _ ≤ ((Finset.range K).filter (fun i : ℕ => a ≤ u + i * s ∧ u + i * s < a + l)).card • M :=
        Finset.sum_le_card_nsmul _ _ _ (fun i _ => hf i)
    _ ≤ ⌈l / s⌉₊ * M := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast arithmetic_progression_interval_card_bound u s a l hs K) hM

theorem disjoint_support_sum_bound {ι : Type*} (s : Finset ι) (f : ι → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hle : ∀ i ∈ s, f i ≤ M) (house_one_le_one_house_function_and_theta_polynomials : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i ≠ 0 → f j = 0) : ∑ i ∈ s, f i ≤ M := by
  classical
  by_cases cubic_diophantine_bound_for_helper_fn : ∀ i ∈ s, f i = 0
  · rw [Finset.sum_eq_zero cubic_diophantine_bound_for_helper_fn]; exact hM
  · push_neg at cubic_diophantine_bound_for_helper_fn
    obtain ⟨i, hi, kernel_nonzero_2⟩ := cubic_diophantine_bound_for_helper_fn
    rw [Finset.sum_eq_single_of_mem i hi (fun j hj hji => house_one_le_one_house_function_and_theta_polynomials i hi j hj (Ne.symm hji) kernel_nonzero_2)]
    exact hle i hi

theorem binomial_weight_polynomial_identity (η : ℝ) (ψ : ℕ → ℝ) (s M₀ : ℕ) (hη : 0 < η) (hM : 0 < M₀) (v : ℝ) :
    stepped_function_value η ψ s v = if ((s * M₀ : ℕ) : ℤ) ≤ ⌊v / (η / M₀)⌋ then
      ψ ((⌊v / (η / M₀)⌋.toNat - s * M₀) / M₀) else 0 := by
  have hM' : (0 : ℝ) < M₀ := by exact_mod_cast hM
  have h_valuation_bound_18 : v / (η / M₀) = v * M₀ / η := by field_simp
  unfold stepped_function_value
  have hiff : (s : ℝ) * η ≤ v ↔ ((s * M₀ : ℕ) : ℤ) ≤ ⌊v / (η / M₀)⌋ := by
    rw [Int.le_floor, h_valuation_bound_18, le_div_iff₀ hη]; push_cast
    constructor <;> intro h <;> nlinarith
  by_cases h : (s : ℝ) * η ≤ v
  · rw [if_pos h, if_pos (hiff.1 h)]
    congr 1
    have h1 : (v - s * η) / η = (v / (η / M₀) - ((s * M₀ : ℕ) : ℝ)) / (M₀ : ℝ) := by
      push_cast; field_simp
    rw [h1, Nat.floor_div_natCast, ← Int.floor_toNat, Int.floor_sub_natCast]
    congr 1
    generalize s * M₀ = k
    omega
  · rw [if_neg h, if_neg (fun h' => h (hiff.2 h'))]

theorem step_function_satisfies_property_sub (η : ℝ) (ψ : ℕ → ℝ) (s M₀ : ℕ) (hη : 0 < η) (hM : 0 < M₀) :
    lift_extension_condition (η / M₀) (stepped_function_value η ψ s) := by
  intro u
  have he : 0 < η / M₀ := div_pos hη (by exact_mod_cast hM)
  rw [binomial_weight_polynomial_identity η ψ s M₀ hη hM u, binomial_weight_polynomial_identity η ψ s M₀ hη hM, mul_div_cancel_left₀ _ he.ne',
    Int.floor_intCast]

theorem nonzero_step_function_support_bound (η β₀ : ℝ) (ψ : ℕ → ℝ) (s : ℕ) (hη : 0 < η)
    (hz : ∀ j : ℕ, β₀ < ((j : ℝ) + 1) * η → ψ j = 0) (u : ℝ) (h : stepped_function_value η ψ s u ≠ 0) :
    (s : ℝ) * η ≤ u ∧ u < s * η + β₀ ∧ ∃ j, ψ j ≠ 0 := by
  unfold stepped_function_value at h
  split_ifs at h with hs
  swap
  · exact absurd rfl h
  refine ⟨hs, ?_, ⟨_, h⟩⟩
  have h1 : ¬ β₀ < ((⌊(u - s * η) / η⌋₊ : ℕ) + 1) * η := fun h' => h (hz _ h')
  have h2 := Nat.lt_floor_add_one ((u - s * η) / η)
  rw [div_lt_iff₀ hη] at h2
  push_neg at h1
  linarith

section Block

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {β₀ A a : ℝ} {c : ℕ} {B : ℝ}

theorem nonnegativity_sub (tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B) (b : Fin tendsto_to_zero_transverse_tendsto.I) (τ : L ≃ₐ[ℚ] L) (u : ℝ) : 0 ≤ tendsto_to_zero_transverse_tendsto.field_access b τ u := by
  unfold sieve_data_spectral_character_approximation.field_access fiber_sum_of_weighted_function
  refine Finset.sum_nonneg fun ν _ => ?_
  unfold stepped_function_value; split_ifs <;> positivity

theorem vanishing_outside_range (tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B) (hη : 0 < tendsto_to_zero_transverse_tendsto.η) (b : Fin tendsto_to_zero_transverse_tendsto.I) (τ : L ≃ₐ[ℚ] L) {u : ℝ}
    (hu : u < 0 ∨ Real.log tendsto_to_zero_transverse_tendsto.x ≤ u) : tendsto_to_zero_transverse_tendsto.field_access b τ u = 0 := by
  unfold sieve_data_spectral_character_approximation.field_access fiber_sum_of_weighted_function
  refine Finset.sum_eq_zero fun ν _ => ?_
  by_contra h
  obtain ⟨h1, h2, -⟩ := nonzero_step_function_support_bound tendsto_to_zero_transverse_tendsto.η β₀ _ _ hη (fun j hj => by simp [tendsto_to_zero_transverse_tendsto.ψ_zero ν τ j hj]) u h
  have h3 := tendsto_to_zero_transverse_tendsto.sup_exp_bound_upper_bound ν
  have h4 : (0 : ℝ) ≤ (tendsto_to_zero_transverse_tendsto.start ν : ℝ) * tendsto_to_zero_transverse_tendsto.η := by positivity
  rcases hu with hu | hu <;> linarith

theorem upper_bound_by_x (tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B) (hη : 0 < tendsto_to_zero_transverse_tendsto.η) (hx : 0 ≤ tendsto_to_zero_transverse_tendsto.x) (b : Fin tendsto_to_zero_transverse_tendsto.I) (τ : L ≃ₐ[ℚ] L)
    (u : ℝ) : tendsto_to_zero_transverse_tendsto.field_access b τ u ≤ tendsto_to_zero_transverse_tendsto.x := by
  unfold sieve_data_spectral_character_approximation.field_access fiber_sum_of_weighted_function
  refine disjoint_support_sum_bound _ _ _ hx (fun ν _ => ?_) (fun ν hν ν' hν' kernel_nonzero_2 h0 => ?_)
  · unfold stepped_function_value; split_ifs
    · exact le_trans (Nat.cast_le.2 (tendsto_to_zero_transverse_tendsto.psi_upper_bound ν τ _)) (tendsto_to_zero_transverse_tendsto.num_le ν)
    · exact hx
  · by_contra h1
    obtain ⟨a1, a2, a3⟩ := nonzero_step_function_support_bound tendsto_to_zero_transverse_tendsto.η β₀ _ _ hη (fun j hj => by simp [tendsto_to_zero_transverse_tendsto.ψ_zero ν τ j hj]) u h0
    obtain ⟨choice_2_aI1_n1_le_k0_2T, choice_a_n1_bound, card_le_two_pow_T⟩ := nonzero_step_function_support_bound tendsto_to_zero_transverse_tendsto.η β₀ _ _ hη (fun j hj => by simp [tendsto_to_zero_transverse_tendsto.ψ_zero ν' τ j hj]) u h1
    have hb : tendsto_to_zero_transverse_tendsto.block_diagonal_matrix_house_bound_infrastructure ν = tendsto_to_zero_transverse_tendsto.block_diagonal_matrix_house_bound_infrastructure ν' := by rw [(Finset.mem_filter.1 hν).2, (Finset.mem_filter.1 hν').2]
    obtain ⟨j, hj⟩ := a3
    obtain ⟨j', hj'⟩ := card_le_two_pow_T
    rcases tendsto_to_zero_transverse_tendsto.reduced_matrix_construction ν ν' kernel_nonzero_2 hb τ ⟨j, fun h => hj (by simp [h])⟩ ⟨j', fun h => hj' (by simp [h])⟩ with h | h <;>
      linarith

theorem scaled_eta_preserves_property (tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B) (hη : 0 < tendsto_to_zero_transverse_tendsto.η) (M₀ : ℕ) (hM : 0 < M₀) (b : Fin tendsto_to_zero_transverse_tendsto.I)
    (τ : L ≃ₐ[ℚ] L) : lift_extension_condition (tendsto_to_zero_transverse_tendsto.η / M₀) (tendsto_to_zero_transverse_tendsto.field_access b τ) := by
  intro u
  unfold sieve_data_spectral_character_approximation.field_access fiber_sum_of_weighted_function
  exact Finset.sum_congr rfl fun ν _ => step_function_satisfies_property_sub tendsto_to_zero_transverse_tendsto.η _ _ M₀ hη hM u

theorem sum_over_fiber_equals_total {K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework : ℕ} {tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B} (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework)
    (hη : 0 < R.rescaled_eta) (eta_le_one : R.rescaled_eta ≤ 1 / 10) (hL : 0 ≤ R.log_q_zero) (b : Fin tendsto_to_zero_transverse_tendsto.I) (τ : L ≃ₐ[ℚ] L) (v : ℝ) :
    ∑ k ∈ Finset.univ.filter (fun k => R.index_to_component k = b), R.S k τ v =
      tendsto_to_zero_transverse_tendsto.field_access b τ v + box_expand R.rescaled_eta R.log_q_zero tendsto_to_zero_transverse_tendsto.sc.n (tendsto_to_zero_transverse_tendsto.field_access b) τ v := by
  rw [Finset.sum_filter, Fintype.sum_sum_type]
  congr 1
  · unfold sieve_data_spectral_character_approximation.field_access fiber_sum_of_weighted_function
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ν _ => ?_
    by_cases h : tendsto_to_zero_transverse_tendsto.block_diagonal_matrix_house_bound_infrastructure ν = b <;> simp [h, full_sieve_construction.index_to_component, full_sieve_construction.S]
  · rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single b (fun b' _ hb' => Finset.sum_eq_zero fun j _ => by simp [full_sieve_construction.index_to_component, hb'])
      (by simp)]
    simp only [full_sieve_construction.index_to_component, full_sieve_construction.S, ↓reduceIte]
    rw [Fin.sum_univ_eq_sum_range (fun i => indexed_windowed_function R.rescaled_eta R.log_q_zero tendsto_to_zero_transverse_tendsto.sc.n (tendsto_to_zero_transverse_tendsto.field_access b) i τ v) R.chain_module_at_index]
    exact shift_decomposition_sum hη eta_le_one hL τ v

end Block

section diophantine_sieve_existence

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {β₀ A a : ℝ} {c : ℕ} {B : ℝ}
  {K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework : ℕ} {tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B}

theorem cardinality_ratio_one_implies_subset {X : Type*} (S T : X → Prop)
    (h : (Nat.card {x // S x ∧ T x} : ℝ) / Nat.card {x // S x} = 1) (x : X) (hx : S x) : T x := by
  have hden : Nat.card {x // S x} ≠ 0 := by
    intro h0; rw [h0] at h; simp at h
  have heq : Nat.card {x // S x ∧ T x} = Nat.card {x // S x} := by
    have h1 := (div_eq_one_iff_eq (by exact_mod_cast hden)).1 h
    exact_mod_cast h1
  haveI : Finite {x // S x} := Nat.finite_of_card_ne_zero hden
  have hinj : Function.Injective (fun y : {x // S x ∧ T x} => (⟨y.1, y.2.1⟩ : {x // S x})) :=
    fun y z hyz => Subtype.ext (congrArg (fun w : {x // S x} => w.1) hyz)
  obtain ⟨y, hy⟩ := (hinj.bijective_of_nat_card_le heq.ge).2 ⟨x, hx⟩
  have : y.1 = x := congrArg Subtype.val hy
  exact this ▸ y.2.2

theorem prime_eq_q0_implies_exponent_one (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework) (p : R.supp) (hp : (p.1.1.P : ℕ) = R.q₀) :
    (R.L' p).dual_pair_condition_orthogonal_partial_sums_bilinear_forms = 1 := by
  have : Fact ((p.1.1.P : ℕ)).Prime := ⟨p.1.1.P.2⟩
  have hs := R.frob_density_one
  rw [← hp] at hs
  unfold arith_frob_density at hs
  split_ifs at hs with hc
  swap
  · norm_num at hs
  have existence_of_differentiable_determinant_function := kernel_is_maximal_lies_over_p (p.1.1.P : ℕ) p.1.1.ι
  have card_ratio_one_implies_subset := cardinality_ratio_one_implies_subset _ _ hs (RingHom.ker p.1.1.ι) ⟨existence_of_differentiable_determinant_function.1.isPrime, existence_of_differentiable_determinant_function.2⟩
  have h1 := (arith_frob_iff_frobenius_action (p.1.1.P : ℕ) p.1.1.ι 1).2 card_ratio_one_implies_subset
  obtain ⟨σ, -, huniq⟩ := exists_unique_artin_frobenius (L := L) (p.1.1.P : ℕ) hc.2 p.1.1.ι
  rw [huniq _ (R.L' p).frob, huniq 1 h1]

theorem double_sum_bound_half_sc_n (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework)
    (hx : Real.exp (12 + 4 * ((|a| + 12) * cH + 10 * (|a| + 8))) ≤ tendsto_to_zero_transverse_tendsto.x)
    (p : R.supp) (b : Fin tendsto_to_zero_transverse_tendsto.I) (τ : L ≃ₐ[ℚ] L) (u : ℝ) :
    ∑ i ∈ Finset.range ((R.L' p).alg_closure_zmod_p_unitary_approximation_setup + 1), ∑ k ∈ Finset.univ.filter (fun k => R.index_to_component k = b),
      R.S k ((R.L' p).dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ i * τ) (u + i * Real.log (R.L' p).P) ≤ (tendsto_to_zero_transverse_tendsto.log_sq_ceiling : ℝ) / 2 := by
  set E' := (|a| + 12) * (cH : ℝ) + 10 * (|a| + 8) with h_k_exists_2
  have e_prime_nonneg : 0 ≤ E' := by positivity
  have hx1 : 1 ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (Real.one_le_exp (by positivity)) hx
  have hx0 : 0 < tendsto_to_zero_transverse_tendsto.x := by linarith
  have ht : 12 + 4 * E' ≤ Real.log tendsto_to_zero_transverse_tendsto.x := by rw [Real.le_log_iff_exp_le hx0]; exact hx
  have hη : 0 < tendsto_to_zero_transverse_tendsto.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) tendsto_to_zero_transverse_tendsto.eta_lower_bound_2
  have hM : (1 : ℝ) ≤ R.M₀ := by exact_mod_cast R.h_m0_pos
  have h_move_eq_2 : 0 < R.rescaled_eta := div_pos hη (by linarith)
  have h_ker_bound : R.rescaled_eta ≤ 1 / 10 := by
    have : R.rescaled_eta ≤ tendsto_to_zero_transverse_tendsto.η := div_le_self hη.le hM
    linarith [tendsto_to_zero_transverse_tendsto.eta_bound_7]
  have hq₀ : (2 : ℝ) ≤ R.q₀ := by exact_mod_cast R.q0_prime.two_le
  have h_approx_cond_14 : 0 ≤ R.log_q_zero := Real.log_nonneg (by linarith)
  have lam_pow_bound : (5 : ℝ) ≤ ((R.L' p).P : ℝ) := by exact_mod_cast (R.pl p.1 p.2).lower_bound_on_M
  have h_norm_bound_22 : 1 < Real.log 5 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]; linarith [Real.exp_one_lt_d9]
  set s := Real.log ((R.L' p).P : ℝ) with hs
  have hs1 : 1 < s := lt_of_lt_of_le h_norm_bound_22 (Real.log_le_log (by norm_num) lam_pow_bound)
  have hs0 : 0 < s := by linarith
  rw [Finset.sum_congr rfl (fun i _ => sum_over_fiber_equals_total R h_move_eq_2 h_ker_bound h_approx_cond_14 b _ _), Finset.sum_add_distrib]
  have hA := sparse_sum_bound_by_interval_count u s 0 (Real.log tendsto_to_zero_transverse_tendsto.x) tendsto_to_zero_transverse_tendsto.x hs0 ((R.L' p).alg_closure_zmod_p_unitary_approximation_setup + 1)
    (fun i => tendsto_to_zero_transverse_tendsto.field_access b ((R.L' p).dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ i * τ) (u + i * s)) hx0.le
    (fun i => upper_bound_by_x tendsto_to_zero_transverse_tendsto hη hx0.le b _ _)
    (fun i hi => vanishing_outside_range tendsto_to_zero_transverse_tendsto hη b _ (by
      by_contra h; push_neg at h; exact hi ⟨by linarith [h.1], by linarith [h.2]⟩))
  have hB := sparse_sum_bound_by_interval_count u s R.log_q_zero R.log_q_zero (tendsto_to_zero_transverse_tendsto.sc.n : ℝ) hs0 ((R.L' p).alg_closure_zmod_p_unitary_approximation_setup + 1)
    (fun i => box_expand R.rescaled_eta R.log_q_zero tendsto_to_zero_transverse_tendsto.sc.n (tendsto_to_zero_transverse_tendsto.field_access b) ((R.L' p).dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ i * τ) (u + i * s)) (by positivity)
    (fun i => windowed_le_n (fun τ u => nonnegativity_sub tendsto_to_zero_transverse_tendsto b τ u) _ _)
    (fun i hi => windowed_vanishes_outside h_move_eq_2 _ (by
      by_contra h; push_neg at h; exact hi ⟨h.1, by linarith [h.2]⟩))
  have hceil : ∀ l : ℝ, 0 ≤ l → (⌈l / s⌉₊ : ℝ) ≤ l + 1 := fun l hl => by
    have h1 := (Nat.ceil_lt_add_one (div_nonneg hl hs0.le)).le
    have h2 : l / s ≤ l := div_le_self hl hs1.le
    linarith
  have h_exists_8 : R.log_q_zero ≤ 1 + E' * Real.log tendsto_to_zero_transverse_tendsto.x := by
    unfold full_sieve_construction.log_q_zero
    have h1 := R.q_le_two_x
    have hE : (a + 12) * cH + 10 * (a + 8) ≤ E' := by
      have : a ≤ |a| := le_abs_self a
      have : (0 : ℝ) ≤ cH := Nat.cast_nonneg _
      nlinarith
    have h2 : tendsto_to_zero_transverse_tendsto.x ^ ((a + 12) * cH + 10 * (a + 8)) ≤ tendsto_to_zero_transverse_tendsto.x ^ E' := Real.rpow_le_rpow_of_exponent_le hx1 hE
    have h3 : Real.log R.q₀ ≤ Real.log (2 * tendsto_to_zero_transverse_tendsto.x ^ E') := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hx0] at h3
    have : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    linarith
  have hn : (tendsto_to_zero_transverse_tendsto.sc.n : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x + 1 := by rw [tendsto_to_zero_transverse_tendsto.transcendental_adjoin_dedekind_finite.n_eq]; exact (Nat.ceil_lt_add_one hx0.le).le
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.sc.n := Nat.cast_nonneg _
  have hm : tendsto_to_zero_transverse_tendsto.x * Real.log tendsto_to_zero_transverse_tendsto.x ^ 2 ≤ (tendsto_to_zero_transverse_tendsto.log_sq_ceiling : ℝ) := Nat.le_ceil _
  have hermitian_matrix_eq := hceil (Real.log tendsto_to_zero_transverse_tendsto.x) (by linarith)
  have h_nonvanishing_5 := hceil R.log_q_zero h_approx_cond_14
  have height_of_finite_family_nonneg : 0 ≤ Real.log tendsto_to_zero_transverse_tendsto.x := by linarith
  have key : Real.log tendsto_to_zero_transverse_tendsto.x + 1 + 2 * (2 + E' * Real.log tendsto_to_zero_transverse_tendsto.x) ≤ Real.log tendsto_to_zero_transverse_tendsto.x ^ 2 / 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 ht) height_of_finite_family_nonneg, mul_nonneg e_prime_nonneg height_of_finite_family_nonneg]
  calc _ ≤ (⌈Real.log tendsto_to_zero_transverse_tendsto.x / s⌉₊ : ℝ) * tendsto_to_zero_transverse_tendsto.x + ⌈R.log_q_zero / s⌉₊ * (tendsto_to_zero_transverse_tendsto.sc.n : ℝ) := by
        simpa using add_le_add hA hB
    _ ≤ (Real.log tendsto_to_zero_transverse_tendsto.x + 1) * tendsto_to_zero_transverse_tendsto.x + (2 + E' * Real.log tendsto_to_zero_transverse_tendsto.x) * (2 * tendsto_to_zero_transverse_tendsto.x) := by
        refine add_le_add (mul_le_mul_of_nonneg_right hermitian_matrix_eq hx0.le) ?_
        exact mul_le_mul (by linarith) (by linarith) quadratic_form_real_part_nonnegativity (by positivity)
    _ ≤ tendsto_to_zero_transverse_tendsto.x * Real.log tendsto_to_zero_transverse_tendsto.x ^ 2 / 2 := by nlinarith [mul_le_mul_of_nonneg_left key hx0.le]
    _ ≤ _ := by linarith

theorem double_sum_bound_sc_n (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework)
    (hx : Real.exp (12 + 4 * ((|a| + 12) * cH + 10 * (|a| + 8))) ≤ tendsto_to_zero_transverse_tendsto.x)
    (p : R.supp) (hp : (p.1.1.P : ℕ) = R.q₀) (b : Fin tendsto_to_zero_transverse_tendsto.I) (τ : L ≃ₐ[ℚ] L) (u : ℝ) :
    ∑ i ∈ Finset.range ((R.L' p).alg_closure_zmod_p_unitary_approximation_setup + 1), ∑ k ∈ Finset.univ.filter (fun k => R.index_to_component k = b),
      R.S k ((R.L' p).dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ i * τ) (u + i * Real.log (R.L' p).P) ≤ tendsto_to_zero_transverse_tendsto.sc.n := by
  have hx1 : 1 ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (Real.one_le_exp (by positivity)) hx
  have hx0 : 0 < tendsto_to_zero_transverse_tendsto.x := by linarith
  have hη : 0 < tendsto_to_zero_transverse_tendsto.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) tendsto_to_zero_transverse_tendsto.eta_lower_bound_2
  have hM : (1 : ℝ) ≤ R.M₀ := by exact_mod_cast R.h_m0_pos
  have h_move_eq_2 : 0 < R.rescaled_eta := div_pos hη (by linarith)
  have h_ker_bound : R.rescaled_eta ≤ 1 / 10 := by
    have : R.rescaled_eta ≤ tendsto_to_zero_transverse_tendsto.η := div_le_self hη.le hM
    linarith [tendsto_to_zero_transverse_tendsto.eta_bound_7]
  have hq₀ : (1 : ℝ) < R.q₀ := by exact_mod_cast R.q0_prime.one_lt
  have h_approx_cond_14 : 0 ≤ R.log_q_zero := Real.log_nonneg hq₀.le
  have h_pow_pos_7 : 0 < R.log_q_zero := Real.log_pos hq₀
  have hxq : tendsto_to_zero_transverse_tendsto.x ≤ R.q₀ := by
    have ha := R.a_nonneg
    have hE : (1 : ℝ) ≤ (a + 12) * cH + 10 * (a + 8) := by
      have : (0 : ℝ) ≤ cH := Nat.cast_nonneg _
      nlinarith
    have h2 := Real.rpow_le_rpow_of_exponent_le hx1 hE
    rw [Real.rpow_one] at h2
    exact h2.trans R.analytic_closure_bound
  have h_height_bound_23 : Real.log tendsto_to_zero_transverse_tendsto.x ≤ R.log_q_zero := Real.log_le_log hx0 hxq
  have hxn : tendsto_to_zero_transverse_tendsto.x ≤ tendsto_to_zero_transverse_tendsto.sc.n := by rw [tendsto_to_zero_transverse_tendsto.transcendental_adjoin_dedekind_finite.n_eq]; exact Nat.le_ceil _
  have hFn : ∀ τ u, tendsto_to_zero_transverse_tendsto.field_access b τ u ≤ tendsto_to_zero_transverse_tendsto.sc.n := fun τ u => (upper_bound_by_x tendsto_to_zero_transverse_tendsto hη hx0.le b τ u).trans hxn
  have h_extra_hypothesis_4 := prime_eq_q0_implies_exponent_one R p hp
  have hPL : Real.log ((R.L' p).P : ℝ) = R.log_q_zero := by
    rw [show (R.L' p).P = R.q₀ from hp]; rfl
  rw [h_extra_hypothesis_4, hPL]
  simp only [one_pow, one_mul]
  rw [Finset.sum_congr rfl (fun i _ => sum_over_fiber_equals_total R h_move_eq_2 h_ker_bound h_approx_cond_14 b _ _), Finset.sum_add_distrib]
  have hg := sparse_sum_bound_by_interval_count (u - R.log_q_zero) R.log_q_zero 0 R.log_q_zero (tendsto_to_zero_transverse_tendsto.sc.n : ℝ) h_pow_pos_7 ((R.L' p).alg_closure_zmod_p_unitary_approximation_setup + 2)
    (fun i => tendsto_to_zero_transverse_tendsto.field_access b τ (u - R.log_q_zero + i * R.log_q_zero) +
      box_expand R.rescaled_eta R.log_q_zero tendsto_to_zero_transverse_tendsto.sc.n (tendsto_to_zero_transverse_tendsto.field_access b) τ (u - R.log_q_zero + i * R.log_q_zero + R.log_q_zero)) (by positivity)
    (fun i => shifted_sum_bound h_move_eq_2 hFn (fun τ => scaled_eta_preserves_property tendsto_to_zero_transverse_tendsto hη R.M₀ R.h_m0_pos b τ) τ _)
    (fun i hi => by
      have h1 : tendsto_to_zero_transverse_tendsto.field_access b τ (u - R.log_q_zero + i * R.log_q_zero) = 0 := vanishing_outside_range tendsto_to_zero_transverse_tendsto hη b τ (by
        by_contra h; push_neg at h; exact hi ⟨h.1, by linarith [h.2]⟩)
      have h2 : box_expand R.rescaled_eta R.log_q_zero tendsto_to_zero_transverse_tendsto.sc.n (tendsto_to_zero_transverse_tendsto.field_access b) τ (u - R.log_q_zero + i * R.log_q_zero + R.log_q_zero) = 0 :=
        windowed_vanishes_outside h_move_eq_2 τ (by
          by_contra h; push_neg at h; exact hi ⟨by linarith [h.1], by linarith [h.2]⟩)
      simp only [h1, h2, add_zero])
  rw [div_self h_pow_pos_7.ne', Nat.ceil_one, Nat.cast_one, one_mul, Finset.sum_add_distrib] at hg
  have hA : ∑ i ∈ Finset.range ((R.L' p).alg_closure_zmod_p_unitary_approximation_setup + 1), tendsto_to_zero_transverse_tendsto.field_access b τ (u + i * R.log_q_zero) ≤
      ∑ i ∈ Finset.range ((R.L' p).alg_closure_zmod_p_unitary_approximation_setup + 2), tendsto_to_zero_transverse_tendsto.field_access b τ (u - R.log_q_zero + i * R.log_q_zero) := by
    rw [Finset.sum_range_succ' (fun i : ℕ => tendsto_to_zero_transverse_tendsto.field_access b τ (u - R.log_q_zero + i * R.log_q_zero))]
    have e : ∀ i : ℕ, u - R.log_q_zero + ((i + 1 : ℕ) : ℝ) * R.log_q_zero = u + i * R.log_q_zero := fun i => by push_cast; ring
    simp only [e]
    linarith [nonnegativity_sub tendsto_to_zero_transverse_tendsto b τ (u - R.log_q_zero + ((0 : ℕ) : ℝ) * R.log_q_zero)]
  have hB : ∑ i ∈ Finset.range ((R.L' p).alg_closure_zmod_p_unitary_approximation_setup + 1), box_expand R.rescaled_eta R.log_q_zero tendsto_to_zero_transverse_tendsto.sc.n (tendsto_to_zero_transverse_tendsto.field_access b) τ (u + i * R.log_q_zero) ≤
      ∑ i ∈ Finset.range ((R.L' p).alg_closure_zmod_p_unitary_approximation_setup + 2),
        box_expand R.rescaled_eta R.log_q_zero tendsto_to_zero_transverse_tendsto.sc.n (tendsto_to_zero_transverse_tendsto.field_access b) τ (u - R.log_q_zero + i * R.log_q_zero + R.log_q_zero) := by
    rw [Finset.sum_range_succ _ ((R.L' p).alg_closure_zmod_p_unitary_approximation_setup + 1)]
    have e : ∀ i : ℕ, u - R.log_q_zero + (i : ℝ) * R.log_q_zero + R.log_q_zero = u + i * R.log_q_zero := fun i => by ring
    simp only [e]
    linarith [windowed_nonneg (η' := R.rescaled_eta) (L := R.log_q_zero) hFn τ (u + (((R.L' p).alg_closure_zmod_p_unitary_approximation_setup + 1 : ℕ) : ℝ) * R.log_q_zero)]
  linarith

end diophantine_sieve_existence

end spectral_character_approximation.sieve_support_properties.sub_2
