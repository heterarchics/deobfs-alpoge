module
public import Proofs.product_entropy_bounds

@[expose] public section

noncomputable section

namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds
open Finset Real NumberField IsDedekindDomain
open scoped Classical

namespace finitely_supported_weighted_measure
variable {Ω α β γ : Type}

private theorem entropy_formula_pushforward_entropy_formulas (μ : finitely_supported_weighted_measure Ω) (X : Ω → α) :
    μ.entropy_of_map X = ∑ ω ∈ μ.supp, -(μ.w ω * Real.log (μ.measure_of_event fun ω' => X ω' = X ω)) := by
  unfold entropy_of_map
  refine Finset.sum_image' _ fun ω _ => ?_
  have h : ∀ j ∈ μ.supp.filter (fun j => X j = X ω),
      -(μ.w j * Real.log (μ.measure_of_event fun ω' => X ω' = X j)) =
        -(μ.w j * Real.log (μ.measure_of_event fun ω' => X ω' = X ω)) := by
    intro j hj; rw [(Finset.mem_filter.1 hj).2]
  rw [Finset.sum_congr rfl h, Finset.sum_neg_distrib, ← Finset.sum_mul]
  simp only [Real.negMulLog, measure_of_event, neg_mul]

private theorem entropy_level_set_invariance (μ : finitely_supported_weighted_measure Ω) {X : Ω → α} {Y : Ω → β}
    (h : ∀ ω ∈ μ.supp, ∀ ω' ∈ μ.supp, X ω' = X ω ↔ Y ω' = Y ω) : μ.entropy_of_map X = μ.entropy_of_map Y := by
  rw [entropy_formula_pushforward_entropy_formulas, entropy_formula_pushforward_entropy_formulas]
  refine Finset.sum_congr rfl fun ω hω => ?_
  have : (μ.measure_of_event fun ω' => X ω' = X ω) = μ.measure_of_event fun ω' => Y ω' = Y ω := by
    unfold measure_of_event; rw [Finset.filter_congr fun ω' h_omega_ge_half => h ω hω ω' h_omega_ge_half]
  rw [this]

private theorem uniform_measure_of_set (s : Finset Ω) (E : Ω → Prop) :
    (uniformly_bounded_finite_collection s).measure_of_event E = (#(s.filter E) : ℝ) / #s := by
  simp [measure_of_event, uniformly_bounded_finite_collection, div_eq_mul_inv]

private theorem finite_measure_probability {s : Finset Ω} (hs : s.Nonempty) : (uniformly_bounded_finite_collection s).is_probability_measure_entropy_mutual_information_fundamentals := by
  refine ⟨fun _ => by simp [uniformly_bounded_finite_collection], ?_⟩
  have : (0 : ℝ) < #s := by exact_mod_cast hs.card_pos
  simp [uniformly_bounded_finite_collection]; field_simp

private theorem entropy_subset_decomposition (s u : Finset Ω) (Z : Ω → α) (hu : u ⊆ s) (hu0 : u.Nonempty)
    (morphism_evaluation_at_points : ∀ ω ∈ s, ∀ ω' ∈ s, Z ω' = Z ω → (ω' ∈ u ↔ ω ∈ u)) :
    ∑ ω ∈ u, -((uniformly_bounded_finite_collection s).w ω * Real.log ((uniformly_bounded_finite_collection s).measure_of_event fun ω' => Z ω' = Z ω)) =
      negMulLog (#u / #s) + (#u / #s : ℝ) * (uniformly_bounded_finite_collection u).entropy_of_map Z := by
  have hs : (0:ℝ) < #s := by exact_mod_cast (hu0.mono hu).card_pos
  have hu' : (0:ℝ) < #u := by exact_mod_cast hu0.card_pos
  rw [entropy_formula_pushforward_entropy_formulas, Finset.mul_sum]
  have key : ∀ ω ∈ u, -((uniformly_bounded_finite_collection s).w ω * Real.log ((uniformly_bounded_finite_collection s).measure_of_event fun ω' => Z ω' = Z ω)) =
      negMulLog (#u / #s) / #u +
        (#u / #s : ℝ) * -((uniformly_bounded_finite_collection u).w ω * Real.log ((uniformly_bounded_finite_collection u).measure_of_event fun ω' => Z ω' = Z ω)) := by
    intro ω hω
    have hf : s.filter (fun ω' => Z ω' = Z ω) = u.filter (fun ω' => Z ω' = Z ω) := by
      ext ω'; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨(morphism_evaluation_at_points ω (hu hω) ω' h1 h2).2 hω, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨hu h1, h2⟩
    have hc : (0:ℝ) < #(u.filter fun ω' => Z ω' = Z ω) := by
      exact_mod_cast Finset.card_pos.2 ⟨ω, by simp [hω]⟩
    rw [uniform_measure_of_set, uniform_measure_of_set, hf]
    have : (#(u.filter fun ω' => Z ω' = Z ω) / #s : ℝ) =
        (#u / #s) * (#(u.filter fun ω' => Z ω' = Z ω) / #u) := by field_simp
    rw [this, Real.log_mul (by positivity) (by positivity)]
    simp only [uniformly_bounded_finite_collection, Real.negMulLog]
    field_simp
    ring
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  field_simp
  rfl

private theorem entropy_partition_identity_entropy_mutual_information_fundamentals [DecidableEq Ω] (s t : Finset Ω) (Z : Ω → α) (ht : t ⊆ s) (height_of_finite_family_nonneg : t.Nonempty)
    (hu0 : (s \ t).Nonempty) (morphism_evaluation_at_points : ∀ ω ∈ s, ∀ ω' ∈ s, Z ω' = Z ω → (ω' ∈ t ↔ ω ∈ t)) :
    (uniformly_bounded_finite_collection s).entropy_of_map Z = negMulLog (#t / #s) + negMulLog (#(s \ t) / #s) +
      (#t / #s : ℝ) * (uniformly_bounded_finite_collection t).entropy_of_map Z + (#(s \ t) / #s : ℝ) * (uniformly_bounded_finite_collection (s \ t)).entropy_of_map Z := by
  have h1 := entropy_subset_decomposition s t Z ht height_of_finite_family_nonneg morphism_evaluation_at_points
  have h2 := entropy_subset_decomposition s (s \ t) Z Finset.sdiff_subset hu0 (fun ω hω ω' h_omega_ge_half he => by
    simp only [Finset.mem_sdiff, hω, h_omega_ge_half, true_and]; exact not_congr (morphism_evaluation_at_points ω hω ω' h_omega_ge_half he))
  rw [entropy_formula_pushforward_entropy_formulas]
  change ∑ ω ∈ s, _ = _
  rw [← Finset.sum_sdiff ht, h1, h2]
  ring

private theorem conditional_entropy_partition [DecidableEq Ω] (s t : Finset Ω) (X : Ω → α) (Y : Ω → β) (ht : t ⊆ s)
    (height_of_finite_family_nonneg : t.Nonempty) (hu0 : (s \ t).Nonempty) :
    (uniformly_bounded_finite_collection s).conditional_entropy_entropy_mutual_information_fundamentals X (fun ω => (Y ω, ω ∈ t)) =
      (#t / #s : ℝ) * (uniformly_bounded_finite_collection t).conditional_entropy_entropy_mutual_information_fundamentals X Y + (#(s \ t) / #s : ℝ) * (uniformly_bounded_finite_collection (s \ t)).conditional_entropy_entropy_mutual_information_fundamentals X Y := by
  have d1 : ∀ ω ∈ s, ∀ ω' ∈ s, (X ω', (Y ω', ω' ∈ t)) = (X ω, (Y ω, ω ∈ t)) → (ω' ∈ t ↔ ω ∈ t) :=
    fun _ _ _ _ h => Iff.of_eq (congrArg (fun p => p.2.2) h)
  have d2 : ∀ ω ∈ s, ∀ ω' ∈ s, (Y ω', ω' ∈ t) = (Y ω, ω ∈ t) → (ω' ∈ t ↔ ω ∈ t) :=
    fun _ _ _ _ h => Iff.of_eq (congrArg (fun p => p.2) h)
  unfold conditional_entropy_entropy_mutual_information_fundamentals
  rw [entropy_partition_identity_entropy_mutual_information_fundamentals s t _ ht height_of_finite_family_nonneg hu0 d1, entropy_partition_identity_entropy_mutual_information_fundamentals s t _ ht height_of_finite_family_nonneg hu0 d2]
  have e1 : (uniformly_bounded_finite_collection t).entropy_of_map (fun ω => (X ω, (Y ω, ω ∈ t))) = (uniformly_bounded_finite_collection t).entropy_of_map (fun ω => (X ω, Y ω)) :=
    entropy_level_set_invariance _ fun ω hω ω' h_omega_ge_half => by
      have h1 : ω ∈ t := hω; have h2 : ω' ∈ t := h_omega_ge_half
      simp [Prod.ext_iff, h1, h2]
  have e2 : (uniformly_bounded_finite_collection t).entropy_of_map (fun ω => (Y ω, ω ∈ t)) = (uniformly_bounded_finite_collection t).entropy_of_map Y :=
    entropy_level_set_invariance _ fun ω hω ω' h_omega_ge_half => by
      have h1 : ω ∈ t := hω; have h2 : ω' ∈ t := h_omega_ge_half
      simp [Prod.ext_iff, h1, h2]
  have eval_rename_sum_inr_eq_aeval_map : (uniformly_bounded_finite_collection (s \ t)).entropy_of_map (fun ω => (X ω, (Y ω, ω ∈ t))) =
      (uniformly_bounded_finite_collection (s \ t)).entropy_of_map (fun ω => (X ω, Y ω)) :=
    entropy_level_set_invariance _ fun ω hω ω' h_omega_ge_half => by
      have h1 : ω ∉ t := (Finset.mem_sdiff.1 hω).2; have h2 : ω' ∉ t := (Finset.mem_sdiff.1 h_omega_ge_half).2
      simp [Prod.ext_iff, h1, h2]
  have bounded_rational_projection_from_linear_map : (uniformly_bounded_finite_collection (s \ t)).entropy_of_map (fun ω => (Y ω, ω ∈ t)) = (uniformly_bounded_finite_collection (s \ t)).entropy_of_map Y :=
    entropy_level_set_invariance _ fun ω hω ω' h_omega_ge_half => by
      have h1 : ω ∉ t := (Finset.mem_sdiff.1 hω).2; have h2 : ω' ∉ t := (Finset.mem_sdiff.1 h_omega_ge_half).2
      simp [Prod.ext_iff, h1, h2]
  rw [e1, e2, eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_from_linear_map]; ring

private theorem conditional_entropy_binary_bound (hE : entropy_axioms) (μ : finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals)
    (kernel_nonzero : μ.supp.Nonempty) (X : Ω → α) (Y : Ω → β) (b : Ω → Prop) :
    μ.conditional_entropy_entropy_mutual_information_fundamentals X Y ≤ Real.log 2 + μ.conditional_entropy_entropy_mutual_information_fundamentals X (fun ω => (Y ω, b ω)) := by
  have hA := (hE μ X Y b hμ).2.2.2.2.2
  have hB := (hE μ b Y X hμ).2.2.2.2.2
  have h0 := (hE μ b (fun ω => (Y ω, X ω)) X hμ).1
  have h1 := (hE μ b Y X hμ).2.1
  have h2 := (hE μ b Y X hμ).2.2.1
  have theta_series_eq : μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => (X ω, b ω)) Y = μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => (b ω, X ω)) Y := by
    unfold conditional_entropy_entropy_mutual_information_fundamentals
    rw [entropy_level_set_invariance μ (X := fun ω => ((X ω, b ω), Y ω)) (Y := fun ω => ((b ω, X ω), Y ω))
      fun _ _ _ _ => by simp only [Prod.ext_iff]; tauto]
  have h3 : μ.entropy_of_map b ≤ Real.log 2 := h2.trans (by
    have hp := (kernel_nonzero.image b).card_pos
    have hl := Finset.card_le_univ (μ.supp.image b)
    rw [Fintype.card_prop] at hl
    apply Real.log_le_log
    · norm_cast; convert hp
    · norm_cast; convert hl)
  rw [theta_series_eq, hB] at hA
  linarith

private theorem product_filter_cardinality_sum (s : Finset α) (t : Finset β) (p : α × β → Prop) [DecidablePred p] :
    #((s ×ˢ t).filter p) = ∑ a ∈ s, #(t.filter fun y => p (a, y)) := by
  rw [Finset.card_filter, Finset.sum_product]
  simp only [Finset.card_filter]

end finitely_supported_weighted_measure

namespace galois_descent_data_galois_descent_heights
variable {K : Type} [Field K] [NumberField K]

private def commuting_basis_and_diophantine_invariance (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (ε κ : ℝ) (R₀ : ℕ)
    (σ : galois_descent_data_galois_descent_heights K) (L : Finset (galois_descent_data_galois_descent_heights K)) : Prop :=
  (∀ τ ∈ L, τ.valid_basis_conditions P A C ∧ σ.n ≤ τ.n ∧ τ.lam ≤ σ.lam ∧ τ.mu ≤ σ.mu ∧ τ.F ≤ σ.F ∧
      (τ.bad_partition_condition P A B C ε κ R₀ ∨ τ.sigma_injective_on_A_prime P ∨ τ.sigma_density_bound B C R₀)) ∧
    (L : Set (galois_descent_data_galois_descent_heights K)).PairwiseDisjoint galois_descent_data_galois_descent_heights.A' ∧ L.biUnion galois_descent_data_galois_descent_heights.A' = σ.A'

private def weighted_sum_sigma_approximation_and_partition (P : Finset (HeightOneSpectrum (𝓞 K))) (B C : Finset K) (σ : galois_descent_data_galois_descent_heights K)
    (L : Finset (galois_descent_data_galois_descent_heights K)) : ℝ :=
  ∑ τ ∈ L, (#τ.A' / #σ.A' : ℝ) * τ.ev_join_meet_defect P B C

private def bound (P : Finset (HeightOneSpectrum (𝓞 K))) (A : Finset K) : ℤ :=
  ((P ×ˢ A ×ˢ A).sup fun t => (valuation_log_val t.1 (t.2.2 - t.2.1)).toNat : ℕ)

private def rule_pair_list (C : Finset K) (σ : galois_descent_data_galois_descent_heights K) : ℕ :=
  #((σ.A' ×ˢ σ.A').filter fun p => σ.lam.r p.1 p.2) + #((C ×ˢ C).filter fun p => σ.mu.r p.1 p.2) +
    #(((σ.A' ×ˢ C) ×ˢ (σ.A' ×ˢ C)).filter fun p => σ.F.r p.1 p.2)

private def rank_deficit_sigma_approximation_and_partition (P : Finset (HeightOneSpectrum (𝓞 K))) (A : Finset K) (σ : galois_descent_data_galois_descent_heights K) : ℕ :=
  ∑ q ∈ P, (bound P A + 1 - σ.n q).toNat

private theorem contribution_nonneg (hE : entropy_axioms) (P : Finset (HeightOneSpectrum (𝓞 K))) {B C : Finset K}
    (σ : galois_descent_data_galois_descent_heights K) (hA : σ.A'.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) : 0 ≤ σ.energy_functional P B C := by
  have hμ : (σ.C_measure_equals B C).is_probability_measure_entropy_mutual_information_fundamentals := finitely_supported_weighted_measure.finite_measure_probability (hA.product (hB.product hC))
  unfold energy_functional
  refine add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_ <;>
    exact (hE _ _ _ (fun _ => ()) hμ).1

private theorem singleton_partition_base (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (ε κ : ℝ) (R₀ : ℕ)
    (σ : galois_descent_data_galois_descent_heights K) (boolean_component_weight : σ.valid_basis_conditions P A C) (hk : σ.bad_partition_condition P A B C ε κ R₀ ∨ σ.sigma_injective_on_A_prime P ∨ σ.sigma_density_bound B C R₀) :
    commuting_basis_and_diophantine_invariance P A B C ε κ R₀ σ {σ} ∧ weighted_sum_sigma_approximation_and_partition P B C σ {σ} = σ.ev_join_meet_defect P B C := by
  refine ⟨⟨fun τ hτ => ?_, by simp, by simp⟩, ?_⟩
  · rw [Finset.mem_singleton] at hτ
    subst hτ
    exact ⟨boolean_component_weight, le_rfl, le_rfl, le_rfl, le_rfl, hk⟩
  · have : (0 : ℝ) < #σ.A' := by exact_mod_cast boolean_component_weight.2.1.card_pos
    simp [weighted_sum_sigma_approximation_and_partition, this.ne']

private theorem partition_swap_invariance (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (ε κ : ℝ) (R₀ : ℕ)
    (σ τ : galois_descent_data_galois_descent_heights K) (L : Finset (galois_descent_data_galois_descent_heights K)) (hL : commuting_basis_and_diophantine_invariance P A B C ε κ R₀ τ L) (hA : τ.A' = σ.A')
    (hr : σ.n ≤ τ.n ∧ τ.lam ≤ σ.lam ∧ τ.mu ≤ σ.mu ∧ τ.F ≤ σ.F) :
    commuting_basis_and_diophantine_invariance P A B C ε κ R₀ σ L ∧ weighted_sum_sigma_approximation_and_partition P B C σ L = weighted_sum_sigma_approximation_and_partition P B C τ L := by
  obtain ⟨h1, h2, h3⟩ := hL
  obtain ⟨fin_n_vector, int_to_real_embedding_periodic_function_fourier, multiplication_is_invariant, linear_combination_ofR⟩ := hr
  refine ⟨⟨fun τ' hτ' => ?_, h2, h3.trans hA⟩, by simp only [weighted_sum_sigma_approximation_and_partition, hA]⟩
  obtain ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, iterate_ack_four_le_ack_six⟩ := h1 τ' hτ'
  exact ⟨a1, fin_n_vector.trans a2, a3.trans int_to_real_embedding_periodic_function_fourier, a_le_t_minus_invR_times_J_with_Q.trans multiplication_is_invariant, ackermann_bound_by_A.trans linear_combination_ofR, iterate_ack_four_le_ack_six⟩

private theorem partition_union_additivity (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (ε κ : ℝ) (R₀ : ℕ)
    (σ τ₁ τ₂ : galois_descent_data_galois_descent_heights K) (L₁ L₂ : Finset (galois_descent_data_galois_descent_heights K)) (h1 : commuting_basis_and_diophantine_invariance P A B C ε κ R₀ τ₁ L₁)
    (h2 : commuting_basis_and_diophantine_invariance P A B C ε κ R₀ τ₂ L₂) (hr1 : σ.n ≤ τ₁.n ∧ τ₁.lam ≤ σ.lam ∧ τ₁.mu ≤ σ.mu ∧ τ₁.F ≤ σ.F)
    (norm_inv_two_real_le_one : σ.n ≤ τ₂.n ∧ τ₂.lam ≤ σ.lam ∧ τ₂.mu ≤ σ.mu ∧ τ₂.F ≤ σ.F) (hd : Disjoint τ₁.A' τ₂.A')
    (hu : τ₁.A' ∪ τ₂.A' = σ.A') (hn1 : τ₁.A'.Nonempty) (hn2 : τ₂.A'.Nonempty) :
    commuting_basis_and_diophantine_invariance P A B C ε κ R₀ σ (L₁ ∪ L₂) ∧ weighted_sum_sigma_approximation_and_partition P B C σ (L₁ ∪ L₂) =
      (#τ₁.A' / #σ.A' : ℝ) * weighted_sum_sigma_approximation_and_partition P B C τ₁ L₁ + (#τ₂.A' / #σ.A' : ℝ) * weighted_sum_sigma_approximation_and_partition P B C τ₂ L₂ := by
  obtain ⟨a1, a2, a3⟩ := h1
  obtain ⟨exponential_size_bound, product_le_exponential, card_le_two_pow_threshold⟩ := h2
  have union_subset_2 : ∀ τ ∈ L₁, τ.A' ⊆ τ₁.A' := fun τ hτ => by
    rw [← a3]; exact Finset.subset_biUnion_of_mem galois_descent_data_galois_descent_heights.A' hτ
  have h_ball_subset_3 : ∀ τ ∈ L₂, τ.A' ⊆ τ₂.A' := fun τ hτ => by
    rw [← card_le_two_pow_threshold]; exact Finset.subset_biUnion_of_mem galois_descent_data_galois_descent_heights.A' hτ
  have hdisj : Disjoint L₁ L₂ := by
    rw [Finset.disjoint_left]
    intro τ h₁ h₂
    obtain ⟨x, hx⟩ := (a1 τ h₁).1.2.1
    exact Finset.disjoint_left.1 hd (union_subset_2 τ h₁ hx) (h_ball_subset_3 τ h₂ hx)
  refine ⟨⟨fun τ hτ => ?_, ?_, ?_⟩, ?_⟩
  · rcases Finset.mem_union.1 hτ with hτ | hτ
    · obtain ⟨c1, c2, matrix_divisibility_implies_subspace_preservation, four_element_fin_vector, shifted_cl_index, main_result_134⟩ := a1 τ hτ
      exact ⟨c1, hr1.1.trans c2, matrix_divisibility_implies_subspace_preservation.trans hr1.2.1, four_element_fin_vector.trans hr1.2.2.1, shifted_cl_index.trans hr1.2.2.2, main_result_134⟩
    · obtain ⟨c1, c2, matrix_divisibility_implies_subspace_preservation, four_element_fin_vector, shifted_cl_index, main_result_134⟩ := exponential_size_bound τ hτ
      exact ⟨c1, norm_inv_two_real_le_one.1.trans c2, matrix_divisibility_implies_subspace_preservation.trans norm_inv_two_real_le_one.2.1, four_element_fin_vector.trans norm_inv_two_real_le_one.2.2.1, shifted_cl_index.trans norm_inv_two_real_le_one.2.2.2, main_result_134⟩
  · rw [Finset.coe_union, Set.pairwiseDisjoint_union]
    exact ⟨a2, product_le_exponential, fun τ hτ τ' hτ' _ => hd.mono (union_subset_2 τ hτ) (h_ball_subset_3 τ' hτ')⟩
  · rw [Finset.union_biUnion, a3, card_le_two_pow_threshold, hu]
  · have h_coeff_eq_9 : (0 : ℝ) < #τ₁.A' := by exact_mod_cast hn1.card_pos
    have h2' : (0 : ℝ) < #τ₂.A' := by exact_mod_cast hn2.card_pos
    have hσ : (0 : ℝ) < #σ.A' := by
      rw [← hu]; exact_mod_cast (hn1.mono  Finset.subset_union_left).card_pos
    unfold weighted_sum_sigma_approximation_and_partition
    rw [Finset.sum_union hdisj, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr    rfl fun τ _ => ?_ <;> field_simp

private theorem n_bounded_by_bound (P : Finset (HeightOneSpectrum (𝓞 K))) (A : Finset K) (σ : galois_descent_data_galois_descent_heights K)
    (hA : σ.A' ⊆ A) (h : ¬ σ.sigma_injective_on_A_prime P) : ∀ q ∈ P, σ.n q ≤ bound P A := by
  intro q hq
  by_contra hlt
  push Not at hlt
  apply h
  intro a ha a' ha' he
  have h1 := congrFun he q
  simp only [reduce_element, hq, ite_true] at h1
  have h2 : a' ∈ {y : K | y = a ∨ σ.n q ≤ valuation_log_val q (y - a)} := by rw [h1]; exact Or.inl rfl
  rcases h2 with h2 | h2
  · exact h2.symm
  · exfalso
    have hm : (q, a, a') ∈ P ×ˢ A ×ˢ A := by simp [hq, hA ha, hA ha']
    have := Finset.le_sup (f := fun t : HeightOneSpectrum (𝓞 K) × K × K => (valuation_log_val t.1 (t.2.2 - t.2.1)).toNat) hm
    have h3 : valuation_log_val q (a' - a) ≤ bound P A :=
      calc valuation_log_val q (a' - a) ≤ ((valuation_log_val q (a' - a)).toNat : ℤ) := Int.self_le_toNat _
        _ ≤ _ := by unfold bound; exact_mod_cast this
    omega

private theorem measure_map_invariant_under_equivalence {Ω α β β' : Type} (μ : finitely_supported_weighted_measure Ω) (X : Ω → α) {Y : Ω → β} {Y' : Ω → β'}
    (h : ∀ ω ∈ μ.supp, ∀ ω' ∈ μ.supp, Y ω' = Y ω ↔ Y' ω' = Y' ω) : μ.conditional_entropy_entropy_mutual_information_fundamentals X Y = μ.conditional_entropy_entropy_mutual_information_fundamentals X Y' := by
  unfold finitely_supported_weighted_measure.conditional_entropy_entropy_mutual_information_fundamentals
  rw [finitely_supported_weighted_measure.entropy_level_set_invariance μ (X := fun ω => (X ω, Y ω)) (Y := fun ω => (X ω, Y' ω)) fun ω hω ω' h_omega_ge_half => by
      simp only [Prod.mk.injEq, h ω hω ω' h_omega_ge_half], finitely_supported_weighted_measure.entropy_level_set_invariance μ h]

private theorem contribution_depends_only_on_relations (P : Finset (HeightOneSpectrum (𝓞 K))) (B C : Finset K) (σ τ : galois_descent_data_galois_descent_heights K)
    (hA : τ.A' = σ.A') (hres : reduce_element P τ.n = reduce_element P σ.n)
    (hl : ∀ a ∈ σ.A', ∀ a' ∈ σ.A', τ.lam.r a a' ↔ σ.lam.r a a')
    (hm : ∀ c ∈ C, ∀ c' ∈ C, τ.mu.r c c' ↔ σ.mu.r c c')
    (hF : ∀ x ∈ σ.A' ×ˢ C, ∀ y ∈ σ.A' ×ˢ C, τ.F.r x y ↔ σ.F.r x y) : τ.energy_functional P B C = σ.energy_functional P B C := by
  have analyticity_hyp_2 : τ.C_measure_equals B C = σ.C_measure_equals B C := by unfold galois_descent_data_galois_descent_heights.C_measure_equals; rw [hA]
  have hs : ∀ ω ∈ (σ.C_measure_equals B C).supp, ω.1 ∈ σ.A' ∧ ω.2.1 ∈ B ∧ ω.2.2 ∈ C := fun ω hω => by
    simpa [galois_descent_data_galois_descent_heights.C_measure_equals, finitely_supported_weighted_measure.uniformly_bounded_finite_collection] using hω
  have bound_on_bind_one_pow_lie_lattice_entry_bounds : (σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.1) (fun ω => Quotient.mk τ.lam ω.1) =
      (σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) :=
    measure_map_invariant_under_equivalence _ _ fun ω hω ω' h_omega_ge_half => by
      rw [Quotient.eq, Quotient.eq]; exact hl _ (hs ω' h_omega_ge_half).1 _ (hs ω hω).1
  have symplectic_action_implies_matrix_en : (σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.2.2) (fun ω => Quotient.mk τ.mu ω.2.2) =
      (σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) :=
    measure_map_invariant_under_equivalence _ _ fun ω hω ω' h_omega_ge_half => by
      rw [Quotient.eq, Quotient.eq]; exact hm _ (hs ω' h_omega_ge_half).2.2 _ (hs ω hω).2.2
  have height_decrease_and_nor_bound_conclusion : (σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk τ.F (ω.1, ω.2.2)) =
      (σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) :=
    measure_map_invariant_under_equivalence _ _ fun ω hω ω' h_omega_ge_half => by
      rw [Quotient.eq, Quotient.eq]
      exact hF (ω'.1, ω'.2.2) (Finset.mem_product.2 ⟨(hs ω' h_omega_ge_half).1, (hs ω' h_omega_ge_half).2.2⟩) (ω.1, ω.2.2)
        (Finset.mem_product.2 ⟨(hs ω hω).1, (hs ω hω).2.2⟩)
  unfold energy_functional
  rw [analyticity_hyp_2, hres, bound_on_bind_one_pow_lie_lattice_entry_bounds, symplectic_action_implies_matrix_en, height_decrease_and_nor_bound_conclusion]

private theorem lexicographic_descent (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (σ τ : galois_descent_data_galois_descent_heights K)
    (hA : τ.A' = σ.A') (hr : σ.n ≤ τ.n ∧ τ.lam ≤ σ.lam ∧ τ.mu ≤ σ.mu ∧ τ.F ≤ σ.F)
    (hle : ∀ q ∈ P, σ.n q ≤ bound P A)
    (h : τ.energy_functional P B C < σ.energy_functional P B C ∨ ∃ q ∈ P, τ.n = Function.update σ.n q (σ.n q + 1)) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (#τ.A', rule_pair_list C τ, rank_deficit_sigma_approximation_and_partition P A τ)
      (#σ.A', rule_pair_list C σ, rank_deficit_sigma_approximation_and_partition P A σ) := by
  obtain ⟨hn, hl, hm, hF⟩ := hr
  have s1 : (τ.A' ×ˢ τ.A').filter (fun p => τ.lam.r p.1 p.2) ⊆
      (σ.A' ×ˢ σ.A').filter (fun p => σ.lam.r p.1 p.2) := by
    rw [hA]; intro x hx; simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hl hx.2⟩
  have s2 : (C ×ˢ C).filter (fun p => τ.mu.r p.1 p.2) ⊆ (C ×ˢ C).filter (fun p => σ.mu.r p.1 p.2) := by
    intro x hx; simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hm hx.2⟩
  have main_theorem_chain_2_main_implication_chains : ((τ.A' ×ˢ C) ×ˢ (τ.A' ×ˢ C)).filter (fun p => τ.F.r p.1 p.2) ⊆
      ((σ.A' ×ˢ C) ×ˢ (σ.A' ×ˢ C)).filter (fun p => σ.F.r p.1 p.2) := by
    rw [hA]; intro x hx; simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hF hx.2⟩
  have c1 := Finset.card_le_card s1
  have c2 := Finset.card_le_card s2
  have matrix_divisibility_implies_subspace_preservation := Finset.card_le_card main_theorem_chain_2_main_implication_chains
  have intertwining_structured_decomposition_partition_3 : rule_pair_list C τ ≤ rule_pair_list C σ := by unfold rule_pair_list; omega
  have hnl : ∀ q ∈ P, (bound P A + 1 - τ.n q).toNat ≤ (bound P A + 1 - σ.n q).toNat :=
    fun q _ => by have : σ.n q ≤ τ.n q := hn q; omega
  have hstrict : (∃ q ∈ P, σ.n q < τ.n q) → rank_deficit_sigma_approximation_and_partition P A τ < rank_deficit_sigma_approximation_and_partition P A σ := by
    rintro ⟨q, hq, hlt⟩
    exact Finset.sum_lt_sum hnl ⟨q, hq, by have := hle q hq; omega⟩
  rw [hA]
  rcases lt_or_eq_of_le intertwining_structured_decomposition_partition_3 with hlt | heq
  · exact Prod.Lex.right _ (Prod.Lex.left _ _ hlt)
  rw [heq]
  refine Prod.Lex.right _ (Prod.Lex.right _ (hstrict ?_))
  rcases h with h_energy_eq | ⟨q, hq, bound_monotone_exponent⟩
  · by_contra hno
    push Not at hno
    have hneq : ∀ q ∈ P, τ.n q = σ.n q := fun q hq => le_antisymm (hno q hq) (hn q)
    have hres : reduce_element P τ.n = reduce_element P σ.n := by
      funext x q
      unfold reduce_element
      split_ifs with hq
      · rw [hneq q hq]
      · rfl
    unfold rule_pair_list at heq
    have apply_single_index := Finset.eq_of_subset_of_card_le s1 (by omega)
    have E2 := Finset.eq_of_subset_of_card_le s2 (by omega)
    have lie_adjugation_intertwining := Finset.eq_of_subset_of_card_le main_theorem_chain_2_main_implication_chains (by omega)
    refine absurd (contribution_depends_only_on_relations P B C σ τ hA hres ?_ ?_ ?_) h_energy_eq.ne
    · intro a ha a' ha'
      refine ⟨fun h => hl h, fun h => ?_⟩
      have hx : (a, a') ∈ (σ.A' ×ˢ σ.A').filter (fun p => σ.lam.r p.1 p.2) :=
        Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha, ha'⟩, h⟩
      rw [← apply_single_index] at hx
      exact (Finset.mem_filter.1 hx).2
    · intro c hc c' hc'
      refine ⟨fun h => hm h, fun h => ?_⟩
      have hx : (c, c') ∈ (C ×ˢ C).filter (fun p => σ.mu.r p.1 p.2) :=
        Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hc, hc'⟩, h⟩
      rw [← E2] at hx
      exact (Finset.mem_filter.1 hx).2
    · intro x hx y hy
      refine ⟨fun h => hF h, fun h => ?_⟩
      have hz : (x, y) ∈ ((σ.A' ×ˢ C) ×ˢ (σ.A' ×ˢ C)).filter (fun p => σ.F.r p.1 p.2) :=
        Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hx, hy⟩, h⟩
      rw [← lie_adjugation_intertwining] at hz
      exact (Finset.mem_filter.1 hz).2
  · exact ⟨q, hq, by rw [bound_monotone_exponent, Function.update_self]; omega⟩

private theorem validity_preserved_under_subset (P : Finset (HeightOneSpectrum (𝓞 K))) (A C : Finset K) (σ : galois_descent_data_galois_descent_heights K)
    (boolean_component_weight : σ.valid_basis_conditions P A C) (D : Finset K) (hD : D ⊆ σ.A') (hD0 : D.Nonempty) :
    ({ σ with A' := D } : galois_descent_data_galois_descent_heights K).valid_basis_conditions P A C := by
  obtain ⟨h1, -, h3, h4, h5⟩ := boolean_component_weight
  exact ⟨hD.trans h1, hD0, fun a ha a' ha' c hc c' hc' h => h3 a (hD ha) a' (hD ha') c hc c' hc' h,
    fun a ha a' ha' c hc c' hc' h h' => h4 a (hD ha) a' (hD ha') c hc c' hc' h h',
    fun a ha a' ha' c hc h => h5 a (hD ha) a' (hD ha') c hc h⟩

private theorem from_cardinality_bound (B C : Finset K) (R₀ : ℕ) (σ : galois_descent_data_galois_descent_heights K)
    (h : ∀ a ∈ σ.A', #B * #C ≤ 2 * #((B ×ˢ C).filter fun p => σ.fiber_count_sigma_approximation_and_partition C a p.2 < R₀)) : σ.sigma_density_bound B C R₀ := by
  unfold sigma_density_bound
  rw [finitely_supported_weighted_measure.product_filter_cardinality_sum, Finset.mul_sum, mul_assoc, ← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum h

private theorem update_A_preserves_density_bound (B C : Finset K) (R₀ : ℕ) (σ : galois_descent_data_galois_descent_heights K) :
    ({ σ with A' := σ.option_condition B C R₀ } : galois_descent_data_galois_descent_heights K).sigma_density_bound B C R₀ := by
  refine from_cardinality_bound B C R₀ _ fun _ ha => ?_
  have hb := (Finset.mem_filter.1 ha).2
  refine hb.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card fun p hp => ?_))
  simp only [Finset.mem_filter] at hp ⊢
  refine ⟨hp.1, lt_of_le_of_lt (Finset.card_le_card fun x hx => ?_) hp.2⟩
  simp only [Finset.mem_filter, Finset.mem_product] at hx ⊢
  exact ⟨⟨Finset.filter_subset _ _ hx.1.1, hx.1.2⟩, hx.2⟩

private theorem subset_A_implies_density_bound (B C : Finset K) (R₀ : ℕ) (σ : galois_descent_data_galois_descent_heights K) (h : σ.A' ⊆ σ.option_condition B C R₀) :
    σ.sigma_density_bound B C R₀ :=
  from_cardinality_bound B C R₀ σ fun _ ha => (Finset.mem_filter.1 (h ha)).2

private theorem entropy_split_bound (hE : entropy_axioms) {α β : Type} (B C : Finset K) (σ : galois_descent_data_galois_descent_heights K) (D : Finset K)
    (hD : D ⊆ σ.A') (hD0 : D.Nonempty) (r_nonneg : (σ.A' \ D).Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (X : K × K × K → α) (Y : K × K × K → β) :
    (σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals X Y ≤ Real.log 2 + (#D / #σ.A' : ℝ) * (finitely_supported_weighted_measure.uniformly_bounded_finite_collection (D ×ˢ B ×ˢ C)).conditional_entropy_entropy_mutual_information_fundamentals X Y +
        (#(σ.A' \ D) / #σ.A' : ℝ) * (finitely_supported_weighted_measure.uniformly_bounded_finite_collection ((σ.A' \ D) ×ˢ B ×ˢ C)).conditional_entropy_entropy_mutual_information_fundamentals X Y ∧
      (#(σ.A' \ D) / #σ.A' : ℝ) * (finitely_supported_weighted_measure.uniformly_bounded_finite_collection ((σ.A' \ D) ×ˢ B ×ˢ C)).conditional_entropy_entropy_mutual_information_fundamentals X Y ≤
        (σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals X Y := by
  have hs : σ.A' ×ˢ B ×ˢ C \ D ×ˢ B ×ˢ C = (σ.A' \ D) ×ˢ B ×ˢ C := by
    ext ⟨a, b, c⟩; simp only [Finset.mem_sdiff, Finset.mem_product]; tauto
  have ht : D ×ˢ B ×ˢ C ⊆ σ.A' ×ˢ B ×ˢ C := Finset.product_subset_product_left hD
  have height_of_finite_family_nonneg : (D ×ˢ B ×ˢ C).Nonempty := hD0.product (hB.product hC)
  have hu0 : (σ.A' ×ˢ B ×ˢ C \ D ×ˢ B ×ˢ C).Nonempty := by rw [hs]; exact r_nonneg.product (hB.product hC)
  have h_poly_coeff_nonneg : (0 : ℝ) < #σ.A' := by exact_mod_cast (hD0.mono hD).card_pos
  have hB0 : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  have valuation_compat_3 : (0 : ℝ) < #C := by exact_mod_cast hC.card_pos
  have p1 : (#(D ×ˢ B ×ˢ C) / #(σ.A' ×ˢ B ×ˢ C) : ℝ) = #D / #σ.A' := by
    simp only [Finset.card_product, Nat.cast_mul]; field_simp
  have p2 : (#(σ.A' ×ˢ B ×ˢ C \ D ×ˢ B ×ˢ C) / #(σ.A' ×ˢ B ×ˢ C) : ℝ) = #(σ.A' \ D) / #σ.A' := by
    rw [hs]; simp only [Finset.card_product, Nat.cast_mul]; field_simp
  have homogeneous_submodule_as_span := finitely_supported_weighted_measure.finite_measure_probability (height_of_finite_family_nonneg.mono ht)
  have split := finitely_supported_weighted_measure.conditional_entropy_partition _ _ X Y ht height_of_finite_family_nonneg hu0
  rw [p1, p2, hs] at split
  have h1 := finitely_supported_weighted_measure.conditional_entropy_binary_bound hE _ homogeneous_submodule_as_span (height_of_finite_family_nonneg.mono ht) X Y (· ∈ D ×ˢ B ×ˢ C)
  have h2 := (hE (finitely_supported_weighted_measure.uniformly_bounded_finite_collection (σ.A' ×ˢ B ×ˢ C)) X Y (fun ω => (Y ω, ω ∈ D ×ˢ B ×ˢ C)) homogeneous_submodule_as_span).2.2.2.1
    fun _ _ _ _ h => congrArg Prod.fst h
  have h3 := (hE (finitely_supported_weighted_measure.uniformly_bounded_finite_collection (D ×ˢ B ×ˢ C)) X Y X (finitely_supported_weighted_measure.finite_measure_probability height_of_finite_family_nonneg)).1
  have h4 : (0 : ℝ) ≤ #D / #σ.A' := by positivity
  show (finitely_supported_weighted_measure.uniformly_bounded_finite_collection (σ.A' ×ˢ B ×ˢ C)).conditional_entropy_entropy_mutual_information_fundamentals X Y ≤ _ ∧ _ ≤ (finitely_supported_weighted_measure.uniformly_bounded_finite_collection (σ.A' ×ˢ B ×ˢ C)).conditional_entropy_entropy_mutual_information_fundamentals X Y
  rw [split] at h1 h2
  exact ⟨by linarith, by nlinarith [mul_nonneg h4 h3]⟩

private theorem complexity_split_bound (hE : entropy_axioms) (P : Finset (HeightOneSpectrum (𝓞 K))) (B C : Finset K)
    (σ : galois_descent_data_galois_descent_heights K) (D : Finset K) (hD : D ⊆ σ.A') (hD0 : D.Nonempty) (r_nonneg : (σ.A' \ D).Nonempty)
    (hB : B.Nonempty) (hC : C.Nonempty) :
    σ.ev_join_meet_defect P B C ≤ (#D / #σ.A' : ℝ) * ({ σ with A' := D } : galois_descent_data_galois_descent_heights K).ev_join_meet_defect P B C +
        (#(σ.A' \ D) / #σ.A' : ℝ) * ({ σ with A' := σ.A' \ D } : galois_descent_data_galois_descent_heights K).ev_join_meet_defect P B C + 2 * Real.log 2 ∧
      (#(σ.A' \ D) / #σ.A' : ℝ) * ({ σ with A' := σ.A' \ D } : galois_descent_data_galois_descent_heights K).energy_functional P B C ≤ σ.energy_functional P B C := by
  obtain ⟨a1, -⟩ := entropy_split_bound hE B C σ D hD hD0 r_nonneg hB hC (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, reduce_element P σ.n ω.1))
  obtain ⟨a2, -⟩ := entropy_split_bound hE B C σ D hD hD0 r_nonneg hB hC (fun ω => ω.2.2) (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2))
  obtain ⟨-, exponential_size_bound⟩ := entropy_split_bound hE B C σ D hD hD0 r_nonneg hB hC (fun ω => ω.1) (fun ω => reduce_element P σ.n ω.1)
  obtain ⟨-, product_le_exponential⟩ := entropy_split_bound hE B C σ D hD hD0 r_nonneg hB hC (fun ω => ω.2.1) (fun ω => reduce_element P σ.n ω.2.1)
  obtain ⟨-, card_le_two_pow_threshold⟩ := entropy_split_bound hE B C σ D hD hD0 r_nonneg hB hC (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1)
  obtain ⟨-, complex_expression_le_bound⟩ := entropy_split_bound hE B C σ D hD hD0 r_nonneg hB hC (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2)
  obtain ⟨-, bound_le_two_pow_threshold⟩ := entropy_split_bound hE B C σ D hD hD0 r_nonneg hB hC (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2))
  constructor
  · simp only [ev_join_meet_defect, C_measure_equals] at *; linarith
  · simp only [energy_functional, C_measure_equals, mul_add] at *; linarith

end galois_descent_data_galois_descent_heights

open galois_descent_data_galois_descent_heights in
private theorem exists_approximating_element_with_bound (hE : entropy_axioms) (ε κ : ℝ) (R₀ : ℕ) {K : Type} [Field K] [NumberField K]
    (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (hε : 0 < ε) (hκ : 0 < κ)
    (hB : B.Nonempty) (hC : C.Nonempty) (σ : galois_descent_data_galois_descent_heights K) (boolean_component_weight : σ.valid_basis_conditions P A C) :
    ∃ L, commuting_basis_and_diophantine_invariance P A B C ε κ R₀ σ L ∧
      σ.ev_join_meet_defect P B C - ε * σ.energy_functional P B C - 4 * Real.log 2 / κ ≤ weighted_sum_sigma_approximation_and_partition P B C σ L := by
  induction σ using (InvImage.wf (fun σ : galois_descent_data_galois_descent_heights K => (#σ.A', rule_pair_list C σ, rank_deficit_sigma_approximation_and_partition P A σ))
    (WellFounded.prod_lex wellFounded_lt (WellFounded.prod_lex wellFounded_lt wellFounded_lt))).induction
    with
  | _ σ ih =>
  have hc0 : 0 ≤ 4 * Real.log 2 / κ := by positivity
  by_cases hk : σ.bad_partition_condition P A B C ε κ R₀ ∨ σ.sigma_injective_on_A_prime P ∨ σ.sigma_density_bound B C R₀
  · obtain ⟨h1, h2⟩ := singleton_partition_base P A B C ε κ R₀ σ boolean_component_weight hk
    refine ⟨{σ}, h1, ?_⟩
    have := contribution_nonneg hE P σ boolean_component_weight.2.1 hB hC
    rw [h2]; nlinarith
  obtain ⟨hS, h_product_bound_7, hXD⟩ : ¬ σ.bad_partition_condition P A B C ε κ R₀ ∧ ¬ σ.sigma_injective_on_A_prime P ∧ ¬ σ.sigma_density_bound B C R₀ := by tauto
  have hle := n_bounded_by_bound P A σ boolean_component_weight.1 h_product_bound_7
  have h_lift_preserves_pair : ∃ a ∈ σ.A', ∃ a' ∈ σ.A', a ≠ a' ∧ reduce_element P σ.n a = reduce_element P σ.n a' := by
    by_contra h
    push Not at h
    exact h_product_bound_7 fun a ha a' ha' he => by_contra fun kernel_nonzero => h a ha a' ha' kernel_nonzero he
  by_cases h_place_condition : ∃ τ₁ τ₂, epsilon_approximation_condition P A B C σ τ₁ τ₂ ε
  · obtain ⟨τ₁, τ₂, ⟨hv1, global_presentation_existence_conjecture_trivial, hd, hu, hr⟩, hl, hp⟩ := h_place_condition
    have hr1 := hr τ₁ (by simp)
    have norm_inv_two_real_le_one := hr τ₂ (by simp)
    have h_sigma_exists_2 : (0 : ℝ) < #σ.A' := by exact_mod_cast boolean_component_weight.2.1.card_pos
    rcases global_presentation_existence_conjecture_trivial with h2_applied | global_presentation_existence_conjecture_trivial
    · have hA1 : τ₁.A' = σ.A' := by rw [← hu, h2_applied, Finset.union_empty]
      have hlt := lexicographic_descent P A B C σ τ₁ hA1 hr1 hle (by
        rcases hp with hp | ⟨-, -, -, -, -, hq⟩
        · left; simpa [step_mean, hA1, h2_applied, h_sigma_exists_2.ne'] using hp
        · exact Or.inr hq)
      obtain ⟨L, hL, hm⟩ := ih τ₁ hlt hv1
      obtain ⟨hL', he⟩ := partition_swap_invariance    P A B C ε κ R₀ σ τ₁ L hL hA1 hr1
      refine ⟨L, hL', ?_⟩
      rw [he]
      simp only [step_mean, hA1, h2_applied, Finset.card_empty, Nat.cast_zero, zero_div, zero_mul, add_zero,
        div_self h_sigma_exists_2.ne', one_mul] at hl
      linarith
    · have hn1 := hv1.2.1
      have hn2 := global_presentation_existence_conjecture_trivial.2.1
      have hs1 : τ₁.A' ⊂ σ.A' := by
        rw [← hu]; exact Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_union_left, fun h => by
          obtain ⟨x, hx⟩ := hn2
          exact Finset.disjoint_left.1 hd (h ▸ Finset.mem_union_right _ hx) hx⟩
      have pfaffian_as_determinant_of_submatrix : τ₂.A' ⊂ σ.A' := by
        rw [← hu]; exact Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_union_right, fun h => by
          obtain ⟨x, hx⟩ := hn1
          exact Finset.disjoint_right.1 hd (h ▸ Finset.mem_union_left _ hx) hx⟩
      obtain ⟨L₁, hL₁, hm₁⟩ := ih τ₁ (Prod.Lex.left _ _ (Finset.card_lt_card hs1)) hv1
      obtain ⟨L₂, hL₂, hm₂⟩ := ih τ₂ (Prod.Lex.left _ _ (Finset.card_lt_card pfaffian_as_determinant_of_submatrix)) global_presentation_existence_conjecture_trivial
      obtain ⟨h, hsum⟩ := partition_union_additivity P A B C ε κ R₀ σ τ₁ τ₂ L₁ L₂ hL₁ hL₂ hr1 norm_inv_two_real_le_one hd hu hn1 hn2
      refine ⟨L₁ ∪ L₂, h, ?_⟩
      rw [hsum]
      have hp1 : (0 : ℝ) ≤ #τ₁.A' / #σ.A' := by positivity
      have hp2 : (0 : ℝ) ≤ #τ₂.A' / #σ.A' := by positivity
      have h_sum_bound_19 : (#τ₁.A' / #σ.A' : ℝ) + #τ₂.A' / #σ.A' = 1 := by
        rw [← add_div, div_eq_one_iff_eq h_sigma_exists_2.ne', ← hu, Finset.card_union_of_disjoint hd, Nat.cast_add]
      unfold step_mean at hl
      nlinarith [mul_le_mul_of_nonneg_left hm₁ hp1, mul_le_mul_of_nonneg_left hm₂ hp2]
  · have ht_result : κ / 2 * #σ.A' ≤ #(σ.option_condition B C R₀) := by
      by_contra h
      push Not at h
      exact hS ⟨boolean_component_weight, h_lift_preserves_pair, h, fun τ₁ τ₂ hc => h_place_condition ⟨τ₁, τ₂, hc⟩⟩
    have h_sigma_exists_2 : (0 : ℝ) < #σ.A' := by exact_mod_cast boolean_component_weight.2.1.card_pos
    have support_subset_erase : σ.option_condition B C R₀ ⊆ σ.A' := Finset.filter_subset _ _
    have hD0 : (σ.option_condition B C R₀).Nonempty := by
      rw [← Finset.card_pos]
      have : (0 : ℝ) < #(σ.option_condition B C R₀) := lt_of_lt_of_le (by positivity) ht_result
      exact_mod_cast this
    have r_nonneg : (σ.A' \ σ.option_condition B C R₀).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
      exact hXD (subset_A_implies_density_bound B C R₀ σ h)
    have h_denominator_one := validity_preserved_under_subset P A C σ boolean_component_weight _ support_subset_erase hD0
    have eval_eq_value := validity_preserved_under_subset P A C σ boolean_component_weight _ Finset.sdiff_subset r_nonneg
    obtain ⟨main_inductive_step_property, factorization_eq, h_abs_m_eq⟩ := ih { σ with A' := σ.A' \ σ.option_condition B C R₀ }
      (Prod.Lex.left _ _ (Finset.card_lt_card (Finset.sdiff_ssubset support_subset_erase hD0))) eval_eq_value
    obtain ⟨hs1, pfaffian_as_determinant_of_submatrix⟩ := singleton_partition_base P A B C ε κ R₀ _ h_denominator_one (Or.inr (Or.inr (update_A_preserves_density_bound B C R₀ σ)))
    obtain ⟨h, hsum⟩ := partition_union_additivity P A B C ε κ R₀ σ _ _ _ main_inductive_step_property hs1 factorization_eq
      ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩ Finset.disjoint_sdiff
      (Finset.union_sdiff_of_subset support_subset_erase) hD0 r_nonneg
    refine ⟨_, h, ?_⟩
    rw [hsum, pfaffian_as_determinant_of_submatrix]
    obtain ⟨hc1, norm_inv_two_complex_le_one⟩ := complexity_split_bound hE P B C σ _ support_subset_erase hD0 r_nonneg hB hC
    have h_has_fderiv_3 : (0 : ℝ) ≤ #(σ.A' \ σ.option_condition B C R₀) / #σ.A' := by positivity
    have h_sum_bound_19 : (#(σ.option_condition B C R₀) / #σ.A' : ℝ) + #(σ.A' \ σ.option_condition B C R₀) / #σ.A' = 1 := by
      rw [← add_div, div_eq_one_iff_eq h_sigma_exists_2.ne', ← Nat.cast_add, add_comm, Finset.card_sdiff_add_card_eq_card support_subset_erase]
    have h_dvd_discr : κ / 2 ≤ (#(σ.option_condition B C R₀) / #σ.A' : ℝ) := by rw [le_div_iff₀ h_sigma_exists_2]; exact ht_result
    have h_mul_le_mul_15 : 2 * Real.log 2 ≤ 4 * Real.log 2 / κ * (#(σ.option_condition B C R₀) / #σ.A' : ℝ) := by
      have h2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
      calc 2 * Real.log 2 = 4 * Real.log 2 / κ * (κ / 2) := by field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h_dvd_discr (by positivity)
    have contribution_nonneg_2 := contribution_nonneg hE P ({ σ with A' := σ.A' \ σ.option_condition B C R₀ } : galois_descent_data_galois_descent_heights K) r_nonneg hB hC
    nlinarith [mul_le_mul_of_nonneg_left h_abs_m_eq h_has_fderiv_3, mul_le_mul_of_nonneg_left norm_inv_two_complex_le_one hε.le]

theorem decomposition_existence_entropy_axioms_and_sumset_bounds_2 : decomposition_existence_entropy_axioms_and_sumset_bounds_3 := by
  intro hE ε κ R₀ K _ _ P A B C σ₀ hε hκ _ hB hC _ boolean_component_weight
  obtain ⟨L, ⟨h1, h2, h3⟩, h4⟩ := exists_approximating_element_with_bound hE ε κ R₀ P A B C hε hκ hB hC σ₀ boolean_component_weight
  exact ⟨L, h1, h2, h3, h4⟩

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds
