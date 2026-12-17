module
public import Proofs.lattice_encoding_bounds
public import Proofs.clipping_lemma
public import Proofs.free_lattice_independence

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Base.lattice_sieve_existence

open spectral_character_approximation.Base additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.Filter spectral_character_approximation.pairing_pattern_structure

theorem chinese_remainder_bijectivity_zmod_equidistribution_main {σ : Type} {N N₁ : ℕ} (d : σ → ZMod N₁) :
    Function.Bijective fun a : σ → ZMod N => zmod_shift_add (Q := fun _ => N) (q := fun _ => N₁) a d := by
  refine ⟨fun a b hab => ?_, fun b => ⟨fun α => b α - ((d α).val : ZMod N), ?_⟩⟩
  · funext α
    have := congrFun hab α
    simpa [zmod_shift_add] using this
  · funext α
    simp [zmod_shift_add]

theorem shift_bijective {κ m : ℕ} {𝓔 : Finset (is_norm_on_R2 κ m → ℤ)} {N N₁ : ℕ} (d : is_norm_on_R2 κ m → ZMod N₁) :
    Function.Bijective fun x : lifted_state 𝓔 N => shift_modular x d := by
  refine ⟨fun x y hxy => ?_, fun y => ?_⟩
  · simp only [shift_modular, Prod.mk.injEq] at hxy
    exact Prod.ext hxy.1 ((chinese_remainder_bijectivity_zmod_equidistribution_main (N := N) d).1 hxy.2)
  · obtain ⟨b, hb⟩ := (chinese_remainder_bijectivity_zmod_equidistribution_main (N := N) d).2 y.2
    exact ⟨(y.1, b), Prod.ext rfl hb⟩

theorem pushforward_le_bound {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ]
    {act : Γ → Δ → Γ} {ξ : approximation_data_field_sieve_construction w Γ} {y : approximation_data_field_sieve_construction w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (hact : ∀ d, Function.Bijective fun a => act a d) (ρ : ℝ≥0) (φ : Γ → Θ)
    (hφ : ∀ a d, φ (act a d) = φ a) : Le act (perturbed_element_construction ρ φ ξ) y δ := by
  have h1 := le_additivity h (le_entropy_transfer (w := w) hact ρ φ (fun _ : Δ => ()) (fun _ t => t) (fun _ _ _ h => h) hφ)
  have hn : corner_distance_structure (add ξ (perturbed_element_construction ρ φ (zero_2 : approximation_data_field_sieve_construction w Γ))) (perturbed_element_construction ρ φ ξ) 0 := by
    intro X _
    simp [add, perturbed_element_construction, zero_2, approximation_data_field_sieve_construction.cycle_add, midpoint_zero_left]
  have hn' : corner_distance_structure (add y (perturbed_element_construction ρ (fun _ : Δ => ()) (zero_2 : approximation_data_field_sieve_construction w Δ))) y 0 := by
    intro X _
    simp [add, perturbed_element_construction, zero_2, approximation_data_field_sieve_construction.cycle_add, W_const_eq_zero]
  simpa using le_approximate_triangle_y (le_approximate_triangle h1 hn) hn'

theorem main_sieve_existence_lattice_sieve_existence (hH : additive_combinatorics_sieve.uniform_nonempty_property) : ∃ h_threshold : ℕ, ∀ ce : ℕ, h_threshold ≤ ce → ∀ algebraic_height_bounds_3 cs : ℕ, ∃ C c : ℕ, ∀ (B x : ℝ) (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context)
    (h η ε Θ : ℝ) (m κ kl uniform_zero_bound N R : ℕ) [NeZero N], ∀ hS : lattice_parameter_constraints ce C c B x sc h η ε Θ m κ kl uniform_zero_bound N R,
    ∀ 𝓔 : Finset (is_norm_on_R2 κ m → ℤ), bounded_injective_encoding algebraic_height_bounds_3 𝓔 N →
    ∀ (U δ e₁ S Λ e R' D o : ℝ),
      (N : ℝ) * (algebraic_height_bounds_3 : ℝ) ^ m * ((κ : ℝ) * m) ^ algebraic_height_bounds_3 * (h * sc.T) ^ c ≤ Real.exp (3 * sc.n * Real.log sc.Y) → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      S ≤ sc.T ^ (1 / 1000 : ℝ) → Real.log 𝓔.card + Fintype.card (is_norm_on_R2 κ m) * Real.log N ≤ S →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R' → R' ≤ sc.T ^ (1 / 2 : ℝ) →
      0 ≤ δ → 0 ≤ e₁ → 0 ≤ e → 0 ≤ o →
      (∀ (Q : ℕ) [NeZero Q], (∃ k : ℕ, Q = 2 ^ k) → (N : ℝ) * (algebraic_height_bounds_3 : ℝ) ^ m * ((κ : ℝ) * m) ^ algebraic_height_bounds_3 * (h * sc.T) ^ c ≤ Q → (3 * sc.n * Real.log sc.Y) ≤ Real.log Q → Real.log Q ≤ U →
        ∀ J : ∀ α : is_norm_on_R2 κ m, w.field_sieve_data sc Q ((masked_matrix_lattice_encoding_matrix_bounds η m α.2).iterative_join h η),
          Le (shift_encoding_mod_q 𝓔 N Q) (approximation_data_field_sieve_construction.smul (m : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)) (filter_refinement (w := w) 𝓔 N (base_height_threshold h) R)
            (δ * Real.sqrt (Fintype.card (is_norm_on_R2 κ m)))) →
      (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (algebraic_height_bounds_3 : ℝ) ^ m * ((κ : ℝ) * m) ^ algebraic_height_bounds_3 * sc.T ^ cs ≤ N →
          ((algebraic_height_bounds_3 : ℝ) / ε) ^ m * sc.T ^ cs ≤ N₁ →
          ∀ ζ : ∀ α : is_norm_on_R2 κ m, structure_with_cell_distance_bound w sc N₁ (weighted_sum_indicator_sieve_approximation_main_theorems hS.extract_lattice_config kl kl uniform_zero_bound α), (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ α)) →
          Le (shift_modular (𝓔 := 𝓔) (N₁ := N₁)) (filter_refinement (w := w) 𝓔 N (base_height_threshold h) R) (approximation_data_field_sieve_construction.smul (5 * m : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction)) e₁) →
      valuation_ordering_property (filter_refinement (w := w) 𝓔 N (base_height_threshold h) R) S Λ e → shift_invariance_bounds (filter_refinement (w := w) 𝓔 N (base_height_threshold h) R) R' D o →
      (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (algebraic_height_bounds_3 : ℝ) ^ m * ((κ : ℝ) * m) ^ algebraic_height_bounds_3 * sc.T ^ cs ≤ N →
          ((algebraic_height_bounds_3 : ℝ) / ε) ^ m * sc.T ^ cs ≤ N₁ →
          ∀ ζ : ∀ α : is_norm_on_R2 κ m, structure_with_cell_distance_bound w sc N₁ (weighted_sum_indicator_sieve_approximation_main_theorems hS.extract_lattice_config kl kl uniform_zero_bound α), (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ α)) →
            Le zmod_shift_add (scaled_pushforward_modulus (w := w) 𝓔 N (base_height_threshold h) R) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction) (e₁ + zmod_equidistribution_main.sieve_decay_power sc 9)) := by
  refine ⟨0, fun ce _ algebraic_height_bounds_3 cs => ⟨0, 0, ?_⟩⟩
  intro B x w sc h η ε Θ m κ kl uniform_zero_bound N R _ hS 𝓔 h_main_bound U δ e₁ S Λ e R' D o
    _ _ _ _ _ _ _ _ _ _ _ _ he₁ _ _ _ bound_monotone_exponent _ _ N₁ _ hN hN₁ ζ hζ
  have hm : (1 : ℝ≥0) ≤ (m : ℝ≥0) := by exact_mod_cast hS.m_pos
  have hc1 : (1 : ℝ≥0) ≤ (5 * m : ℝ≥0) := le_trans hm (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hc0 : (5 * m : ℝ≥0) ≠ 0 := (lt_of_lt_of_le one_pos hc1).ne'
  haveI : Nonempty ↥𝓔 := ⟨⟨_, h_main_bound.1.choose_spec⟩⟩
  have hU := bound_monotone_exponent N₁ hN hN₁ ζ hζ
  have h2 := pushforward_le_bound hU (fun d => shift_bijective (N := N) d) (5 * m : ℝ≥0) Prod.fst
    (fun _ _ => rfl)
  have h3 := le_equiv_reindex h2 (Equiv.prodComm (is_norm_on_R2 κ m → ZMod N) ↥𝓔)
  have h4 := le_fst_projection (Φ := ↥𝓔) (fst_projection_fn := zmod_shift_add (Q := fun _ => N) (q := fun _ => N₁))
    (fun d => chinese_remainder_bijectivity_zmod_equidistribution_main d) (fun _ _ => rfl) h3
  have h5 := smul_le_mono h4 (5 * m : ℝ≥0)⁻¹
  have hn : corner_distance_structure (approximation_data_field_sieve_construction.smul (5 * m : ℝ≥0)⁻¹ (approximation_data_field_sieve_construction.smul (5 * m : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction)))
      (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction) 0 := by
    intro X _
    show dist ((5 * m : ℝ≥0)⁻¹ • (5 * m : ℝ≥0) • (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction).Y X)
      ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction).Y X) ≤ 0
    rw [smul_smul, inv_mul_cancel₀ hc0, one_smul, dist_self]
  have reduction_coordinate_height_dichotomy := le_approximate_triangle_y h5 hn
  refine le_monotone_in_delta reduction_coordinate_height_dichotomy ?_
  have hT : 0 ≤ sc.T := le_trans (by positivity) hS.main_hypothesis_implies_conclusion_main_hypothesis_bundle.1
  have h_sum_bound_3 : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 9 := Real.rpow_nonneg hT _
  have hinv : (((5 * m : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast inv_le_one_of_one_le₀ hc1
  linarith [mul_le_mul_of_nonneg_right hinv he₁]

end spectral_character_approximation.Base.lattice_sieve_existence
