module

public import Proofs.sum_type_zmod_gauss
public import Proofs.predicate_height_bounds
public import Proofs.valuation_ordering_property
public import Proofs.free_lattice_independence
public import Proofs.surjection_measure_transfer
public import Proofs.approximation_transfer_2
public import Proofs.push_functional_bound
public import Proofs.distribution_shift_bound
public import Proofs.independence_le_transfer

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.main_sieve_estimate.zmod_sum_type_constructions

namespace right_injection_index_sums

variable {σ₁ σ₀ : Type} [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀]

def of_sum_inr {w : main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {a : σ₁ ⊕ σ₀ → ℕ → ℝ → ℝ≥0} {q : σ₁ ⊕ σ₀ → ℕ} {q' : σ₀ → ℕ}
    [∀ α, NeZero (q α)] [∀ i, NeZero (q' i)] (ζ' : ∀ i, structure_with_cell_distance_bound w sc (q' i) (a (Sum.inr i))) :
    ∀ α, α ∈ right_injections_finset σ₁ σ₀ → structure_with_cell_distance_bound w sc (extend_q_by_qprime q q' α) (a α)
  | Sum.inl _, h => absurd h (by simp [right_injections_finset])
  | Sum.inr i, _ => ζ' i

theorem sum_over_index_set_is_sum_inr (f : σ₁ ⊕ σ₀ → ℝ) : ∑ α ∈ right_injections_finset σ₁ σ₀, f α = ∑ i : σ₀, f (Sum.inr i) := by
  simp [right_injections_finset, Finset.sum_filter, Fintype.sum_sum_type]

theorem sum_over_product_index_set (N : ℕ) (f : σ₁ ⊕ σ₀ → ℝ) :
    ∑ k : {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∈ right_injections_finset σ₁ σ₀}, f k.1.1 = N * ∑ i : σ₀, f (Sum.inr i) := by
  rw [← Finset.sum_subtype (Finset.univ.filter fun k : (σ₁ ⊕ σ₀) × Fin N => k.1 ∈ right_injections_finset σ₁ σ₀) (by simp)
    (fun k => f k.1)]
  rw [Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_sum_type]
  simp [right_injections_finset, Finset.mul_sum]

theorem log_card_bound_by_sum_logs (N : ℕ) (q ceiling_of_N : σ₁ ⊕ σ₀ → ℕ) [∀ α, NeZero (q α)] [∀ α, NeZero (ceiling_of_N α)]
    (hle : ∀ i, (ceiling_of_N (Sum.inr i) : ℝ) ≤ q (Sum.inr i)) :
    Real.log (Fintype.card (chinese_remainder_ch_type N (right_injections_finset σ₁ σ₀) q ceiling_of_N)) ≤
      2 * N * ∑ i : σ₀, Real.log (q (Sum.inr i)) := by
  have hpos : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have h_ceiling_pos : ∀ α, (0 : ℝ) < ceiling_of_N α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (ceiling_of_N α))
  rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod (fun k _ => by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul]; exact (mul_pos (hpos _) (h_ceiling_pos _)).ne')]
  calc ∑ k : {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∈ right_injections_finset σ₁ σ₀},
        Real.log (Fintype.card (ZMod (q k.1.1) × ZMod (ceiling_of_N k.1.1)) : ℝ)
      ≤ ∑ k : {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∈ right_injections_finset σ₁ σ₀}, 2 * Real.log (q k.1.1) := by
        refine Finset.sum_le_sum fun k _ => ?_
        obtain ⟨⟨α, l⟩, hα⟩ := k
        rcases α with i | i
        · simp [right_injections_finset] at hα
        · rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul,
            Real.log_mul (hpos _).ne' (h_ceiling_pos _).ne']
          have := Real.log_le_log (h_ceiling_pos _) (hle i)
          simp only
          linarith
    _ = 2 * N * ∑ i : σ₀, Real.log (q (Sum.inr i)) := by
        rw [sum_over_product_index_set N (fun α => 2 * Real.log (q α)), ← Finset.mul_sum]
        ring

variable {N : ℕ} {q : σ₁ ⊕ σ₀ → ℕ} {q' : σ₀ → ℕ} [∀ α, NeZero (q α)] [∀ i, NeZero (q' i)]

theorem val_preserved_under_mod_projection (i : σ₁) (l : Fin N) (x : ZMod (q (Sum.inl i))) :
    (((x.val : ℕ) : ZMod (combined_modulus N (right_injections_finset σ₁ σ₀) q (extend_q_by_qprime q q') (Sum.inl i, l)))).val = x.val := by
  have hB : combined_modulus N (right_injections_finset σ₁ σ₀) q (extend_q_by_qprime q q') (Sum.inl i, l) = q (Sum.inl i) := by simp [combined_modulus, right_injections_finset]
  rw [ZMod.val_natCast, hB]
  exact Nat.mod_eq_of_lt (ZMod.val_lt x)

theorem linear_map_bijective {Δ : Type} {σ : Type} (t : Δ → σ × Fin N → ℤ) {Q : σ × Fin N → ℕ} (d : Δ) :
    Function.Bijective fun B : (∀ k, ZMod (Q k)) => shift_by_integer_map t B d := by
  refine ⟨fun B B' h => ?_, fun B => ⟨fun k => B k - ((t d k : ℤ) : ZMod (Q k)), ?_⟩⟩
  · funext k
    have := congrFun h k
    simpa [shift_by_integer_map] using this
  · funext k
    simp [shift_by_integer_map]

theorem linear_map_commutes_with_split {Δ : Type} (t : Δ → σ₁ × Fin N → ℤ)
    (p : (∀ k : σ₁ × Fin N, ZMod (q (Sum.inl k.1))) × (∀ k : σ₀ × Fin N, ZMod (q' k.1))) (d : Δ) :
    sum_type_zmod_inclusion N q q' (shift_by_integer_map t p.1 d, p.2) = shift_by_integer_map (extend_by_zero_to_sum t) (sum_type_zmod_inclusion N q q' p) d := by
  funext k
  rcases k with ⟨i | i, l⟩
  · have hB : combined_modulus N (right_injections_finset σ₁ σ₀) q (extend_q_by_qprime q q') (Sum.inl i, l) ∣ q (Sum.inl i) := by
      simp [combined_modulus, right_injections_finset]
    simp only [sum_type_zmod_inclusion, shift_by_integer_map, extend_by_zero_to_sum, ZMod.natCast_val]
    rw [ZMod.cast_add hB, ZMod.cast_intCast hB]
  · simp [sum_type_zmod_inclusion, shift_by_integer_map, extend_by_zero_to_sum]

end right_injection_index_sums

theorem main_transference_theorem_main_sieve_estimate (hH : uniform_nonempty_property) : ∃ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve), isometry_on_units w.A →
    ∀ (sc : sieve_parameter_context) (g : Parameters) (S z : ℝ), approx_condition_D c sc g S z →
    ∀ (σ₁ σ₀ : Type) [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀] (N : ℕ)
      (a : σ₁ ⊕ σ₀ → ℕ → ℝ → ℝ≥0) (q Ω : σ₁ ⊕ σ₀ → ℕ) [∀ α, NeZero (q α)], Frame c sc g S z N a q Ω →
    ∀ (J : ∀ α, w.field_sieve_data sc (q α) (a α)) (M : σ₁ ⊕ σ₀ → ℕ), (∀ α, (q α : ℝ) * (g.β * sc.T) ^ c ≤ M α) →
      (∀ α, Real.log (M α) + z ≤ sc.T / 2) →
      (∀ α (Q : ℕ) [NeZero Q], M α ≤ Q → Q ≤ M α * q α → Nonempty (w.field_sieve_data sc Q (a α))) →
    ∀ (q' : σ₀ → ℕ) [∀ i, NeZero (q' i)],
      (∀ i, (5 : ℝ) ^ sc.n * sc.T ^ c ≤ q' i) → (∀ i, (q' i : ℝ) * (g.β * sc.T) ^ (2 * c) ≤ q (Sum.inr i)) →
    ∀ (ζ' : ∀ i, structure_with_cell_distance_bound w sc (q' i) (a (Sum.inr i))),
      (∀ i (X : product_finite_type → ZMod (q' i)), uniform_random_variable X →
        |norm_from_origin ((ζ' i).Y X) ^ 2 - weighted_integral_sum_additive_combinatorics_sieve sc.n (a (Sum.inr i)) (a (Sum.inr i))| ≤ 1 / sc.T) →
    ∀ (y : approximation_data_field_sieve_construction w (∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (q k.1))) (R D o ε : ℝ),
      (∀ X : product_finite_type → ∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (q k.1), uniform_random_variable X → w.approximation_sequence (y.Y X) R D o ∧
        dist (y.Y X) (w.build_mf_from_j_x N J fun k ω => X ω k) ≤
          ε * Real.sqrt ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ)) →
      1 ≤ R → R ≤ sc.T → 0 ≤ D → D ≤ g.β * sc.T → 0 ≤ o → o ≤ (S ^ 10)⁻¹ → 0 ≤ ε → ε ≤ 1 →
    ∀ (diophantine_approximation_data_diophantine_homogeneous_fraction S₁ radius_val : ℝ), parameter_constraints_predicate_height_bounds diophantine_approximation_data_diophantine_homogeneous_fraction S₁ radius_val →
      2 * R + S ^ 11 * Real.sqrt ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) * Real.log sc.T ≤ S₁ →
      1 ≤ g.β * sc.T →
      D - N * ∑ i : σ₀, sum_of_integrals sc.n (a (Sum.inr i)) *
          (Real.log (q (Sum.inr i)) - Real.log (q' i) - (2 * c + 1) * Real.log (g.β * sc.T)) +
        ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 10 / z) ≤ diophantine_approximation_data_diophantine_homogeneous_fraction / 10 ^ 9 →
    ∃ (ceiling_of_N : σ₁ ⊕ σ₀ → ℕ) (_ : ∀ α, NeZero (ceiling_of_N α)) (y' : approximation_data_field_sieve_construction w (∀ k : σ₁ × Fin N, ZMod (q (Sum.inl k.1)))),
      y' = map_box_to_summand N q q' ceiling_of_N y (S ^ 10).toNNReal ∧
      corner_distance_structure y' (approximation_data_field_sieve_construction.iInf_mem_x fun k : σ₁ × Fin N => (J (Sum.inl k.1)).toapproximation_data_field_sieve_construction)
        ((ε + S ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ)) ∧
      shift_invariance_bounds y' (2 * R + S ^ 11 * Real.sqrt ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) * Real.log sc.T + radius_val)
        (D - N * ∑ i : σ₀, sum_of_integrals sc.n (a (Sum.inr i)) *
            (Real.log (q (Sum.inr i)) - Real.log (q' i) - (2 * c + 1) * Real.log (g.β * sc.T)) +
          ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 10 / z) +
          S₁ ^ 6 * Real.log diophantine_approximation_data_diophantine_homogeneous_fraction)
        (o + 2 / sc.T + 2 * radius_val) ∧
      (∀ cost_structure Λ em : ℝ, valuation_ordering_property y cost_structure Λ em → 2 * N * ∑ i : σ₀, Real.log (q (Sum.inr i)) ≤ cost_structure →
        valuation_ordering_property y' cost_structure (Λ + 2 * S ^ 10) em) ∧
      (∀ {Q : σ₁ × Fin N → ℕ} [∀ k, NeZero (Q k)] (ξ : approximation_data_field_sieve_construction w (∀ k, ZMod (Q k))) (δ : ℝ),
        Le zmod_add_projection ξ y δ → Le zmod_shift_add ξ y' δ) ∧
      (∀ {Δ : Type} [Fintype Δ] (ζ : approximation_data_field_sieve_construction w Δ) (t : Δ → σ₁ × Fin N → ℤ) (δ : ℝ),
        Le (shift_by_integer_map (extend_by_zero_to_sum t)) y ζ δ → Le (shift_by_integer_map t) y' ζ δ) := by
  obtain ⟨c, hc⟩ := main_transference_theorem_spectral_character_approximation hH
  refine ⟨c, ?_⟩
  intro w hw sc g S z h_card_bound_14 σ₁ σ₀ _ _ _ _ N a q Ω _ hF J M q_in_span h_log_nonneg_16 h_move_eq_2 q' _ hypothesis_7 approximation_bound_4 ζ' hζ' y R D o ε hy
    hR1 hRT hD0 h_d_in_adjoin h_o_nonneg h_sqrt_bound_14 hε0 epsilon_minus_one_mem diophantine_approximation_data_diophantine_homogeneous_fraction S₁ radius_val hr hS₁ beta_in_t map_r_eq_s
  obtain ⟨ceiling_of_N, h_n_inl, -, h_bound_126, -, height_product_bound_height_invariance_and_dependence⟩ := hc w hw sc g S z h_card_bound_14 (σ₁ ⊕ σ₀) N a q Ω hF J M q_in_span h_log_nonneg_16 h_move_eq_2
    (right_injections_finset σ₁ σ₀) (extend_q_by_qprime q q')
    (by
      rintro (i | i) hi
      · simp [right_injections_finset] at hi
      · simpa [extend_q_by_qprime] using hypothesis_7 i)
    (by
      rintro (i | i) hi
      · simp [right_injections_finset] at hi
      · simpa [extend_q_by_qprime] using approximation_bound_4 i)
    (right_injection_index_sums.of_sum_inr ζ')
    (by
      rintro (i | i) hi X hX
      · simp [right_injections_finset] at hi
      · exact hζ' i X hX)
    y R D o ε hy hR1 hRT hD0 h_d_in_adjoin h_o_nonneg h_sqrt_bound_14 hε0 epsilon_minus_one_mem
  have hS0 : 0 ≤ S := by linarith [h_card_bound_14.h_z_lower_bound, h_card_bound_14.kappa_z_bound]
  have hρ : (((S ^ 10).toNNReal : ℝ≥0) : ℝ) = S ^ 10 := Real.coe_toNNReal _ (pow_nonneg hS0 10)
  have h_sum_eq_9 : ∑ α ∈ right_injections_finset σ₁ σ₀, sum_of_integrals sc.n (a α) *
        (Real.log (q α) - Real.log (extend_q_by_qprime q q' α) - (2 * c + 1) * Real.log (g.β * sc.T)) =
      ∑ i : σ₀, sum_of_integrals sc.n (a (Sum.inr i)) *
        (Real.log (q (Sum.inr i)) - Real.log (q' i) - (2 * c + 1) * Real.log (g.β * sc.T)) :=
    right_injection_index_sums.sum_over_index_set_is_sum_inr _
  refine ⟨ceiling_of_N, h_n_inl, _, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro X hX
    have valuation_bound_submodule_2 : corner_distance_structure (lifted_approximation_map N (right_injections_finset σ₁ σ₀) q (extend_q_by_qprime q q') ceiling_of_N y (S ^ 10).toNNReal) _ _ :=
      fun Z one_point_weighted_sum_probabilistic_independence_bounds => (height_product_bound_height_invariance_and_dependence Z one_point_weighted_sum_probabilistic_independence_bounds).1
    have h1 := corner_distance_structure.push (corner_distance_structure.preimage_2 (sum_type_zmod_isometry N q q') valuation_bound_submodule_2) X hX
    have h2 := independence_and_le_transport.push_functional_bound N q q'
      (fun k => (right_injection_index_sums.of_sum_inr ζ' k.1.1 k.2).toapproximation_data_field_sieve_construction) (fun α => (J α).toapproximation_data_field_sieve_construction) X hX
    calc _ ≤ _ := dist_triangle _ _ _
      _ ≤ _ := add_le_add h1 h2
      _ = _ := add_zero _
  · have r_nonneg : shift_invariance_bounds (lifted_approximation_map N (right_injections_finset σ₁ σ₀) q (extend_q_by_qprime q q') ceiling_of_N y (S ^ 10).toNNReal) _ _ _ :=
      fun Z one_point_weighted_sum_probabilistic_independence_bounds => (height_product_bound_height_invariance_and_dependence Z one_point_weighted_sum_probabilistic_independence_bounds).2
    rw [h_sum_eq_9] at r_nonneg
    exact predicate_push_bound hr hS₁ map_r_eq_s (predicate_preserved_under_map (sum_type_zmod_isometry N q q') r_nonneg)
  · intro cost_structure Λ em hm local_smoothness
    have hle : ∀ i, (ceiling_of_N (Sum.inr i) : ℝ) ≤ q (Sum.inr i) := by
      intro i
      have h := h_bound_126 (Sum.inr i) (by simp [right_injections_finset])
      have h1 : (1 : ℝ) ≤ ((extend_q_by_qprime q q' (Sum.inr i) : ℕ) : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
      have h2 : (1 : ℝ) ≤ (g.β * sc.T) ^ (2 * c) := one_le_pow₀ beta_in_t
      have h0 : (0 : ℝ) ≤ ceiling_of_N (Sum.inr i) := Nat.cast_nonneg _
      nlinarith [mul_nonneg h0 (sub_nonneg.2 h1),
        mul_nonneg (mul_nonneg h0 (zero_le_one.trans h1)) (sub_nonneg.2 h2)]
    have hcard := (right_injection_index_sums.log_card_bound_by_sum_logs N q ceiling_of_N hle).trans local_smoothness
    have h := push_preserves_property (pullback_predicate_height_bounds (sum_type_zmod_isometry N q q')
      (independence_and_le_transport.distribution_shift_bound N (right_injections_finset σ₁ σ₀) q (extend_q_by_qprime q q') ceiling_of_N y (S ^ 10).toNNReal hm hcard))
    rw [hρ] at h
    exact h
  · intro Q _ ξ δ h
    have h1 := le_map_index
      (independence_and_le_transport.le_preserved_under_mixture_construction N q q' ceiling_of_N y (S ^ 10).toNNReal ξ δ h) (sum_type_zmod_isometry N q q')
    refine le_snd_projection (fst_projection_fn := zmod_shift_add) (fun B p => ?_) h1
    funext k
    simp only [zmod_add_projection, zmod_shift_add, sum_type_zmod_inclusion]
    rw [right_injection_index_sums.val_preserved_under_mod_projection]
  · intro Δ _ ζ t δ h
    have h1 := le_preserved_under_extend_y N (right_injections_finset σ₁ σ₀) q (extend_q_by_qprime q q') ceiling_of_N y (S ^ 10).toNNReal ζ (extend_by_zero_to_sum t)
      (by
        rintro d ⟨i | i, l⟩ hk
        · simp [right_injections_finset] at hk
        · rfl) δ h
    have hb := right_injection_index_sums.linear_map_bijective (Q := fun k : σ₁ × Fin N => q (Sum.inl k.1)) t
    have h2 := surjection_transfer.le_transfer_along_surjection h1 (sum_type_zmod_isometry N q q')
      (act' := fun p d => (shift_by_integer_map t p.1 d, p.2)) (fun d => (hb d).prodMap Function.bijective_id)
      (right_injection_index_sums.linear_map_commutes_with_split t)
    exact le_fst_projection (fst_projection_fn := shift_by_integer_map t) hb (fun p d => rfl) h2

end spectral_character_approximation.main_sieve_estimate
