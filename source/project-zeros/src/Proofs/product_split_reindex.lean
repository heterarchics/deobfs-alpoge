module

public import Proofs.weight_profile_sieve
public import Proofs.mgf_diophantine_transfer
public import Proofs.product_reindex_identity
public import Proofs.equivariant_product_reindex
public import Proofs.product_family_lift
public import Proofs.free_lattice_independence
public import Proofs.product_bounded_by_sqrt_sum
public import Proofs.approximation_transfer_2
public import Proofs.valuation_ordering_property
public import Proofs.predicate_height_bounds
public import Proofs.finset_sum_pair_ops

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

open Classical

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

namespace decomposition_data_entropy_decomposition_determinant

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r N : ℕ}

def split (Φ : Type) (r N : ℕ) : Fin N × (Φ × Fin (r + 1)) ≃ (Φ × Fin N) × Fin (r + 1) where
  toFun p := ((p.2.1, p.1), p.2.2)
  invFun β := (β.1.2, (β.1.1, β.2))
  left_inv _ := rfl
  right_inv _ := rfl

def pi_type_reindex_split {Γ : (Φ × Fin N) × Fin (r + 1) → Type} :
    (∀ β, Γ β) ≃ ∀ (i : Fin N) (α : Φ × Fin (r + 1)), Γ ((α.1, i), α.2) where
  toFun X i α := X ((α.1, i), α.2)
  invFun Y β := Y β.1.2 (β.1.1, β.2)
  left_inv _ := rfl
  right_inv _ := rfl

def reindex_via_swap_fin_sum {Γ : (Φ × Fin N) × Fin (r + 1) → Type} :
    (∀ β, Γ β) ≃ ∀ p : Fin N × (Φ × Fin (r + 1)), Γ (split Φ r N p) where
  toFun X p := X (split Φ r N p)
  invFun Y β := Y ((split Φ r N).symm β)
  left_inv _ := rfl
  right_inv _ := rfl

theorem product_choice_decomposition {Γ : (Φ × Fin N) × Fin (r + 1) → Type} [∀ β, Fintype (Γ β)] (G : ∀ β, approximation_data_field_sieve_construction w (Γ β))
    (X : product_finite_type → ∀ β, Γ β) (hX : uniform_random_variable X) :
    (approximation_data_field_sieve_construction.iInf_mem_x G).Y X = (approximation_data_field_sieve_construction.iInf_mem_x fun i : Fin N => approximation_data_field_sieve_construction.iInf_mem_x fun α : Φ × Fin (r + 1) => G ((α.1, i), α.2)).Y
      fun o => pi_type_reindex_split (X o) := by
  rw [spectral_character_approximation.main_sieve_estimate.bounded_index_compression.pi_congr_equiv_invariance (split Φ r N) G X hX]
  exact spectral_character_approximation.main_sieve_estimate.bounded_index_compression.product_index_reindexing (fun p => G (split Φ r N p)) _
    (composition_preserves_property_predicate_height_bounds (matrix_word_data.equiv_is_valid reindex_via_swap_fin_sum) X hX)

theorem bijective_action_implies_surj {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    (hb : ∀ d, Function.Bijective fun a => act a d) : uniform_fiber_cardinality fun p : Γ × Δ => act p.1 p.2 := by
  intro c
  let e : {p : Γ × Δ // act p.1 p.2 = c} ≃ Δ :=
    { toFun := fun p => p.1.2
      invFun := fun d => ⟨((Equiv.ofBijective _ (hb d)).symm c, d),
        (Equiv.ofBijective _ (hb d)).apply_symm_apply c⟩
      left_inv := by
        rintro ⟨⟨a, d⟩, hp⟩
        refine Subtype.ext (Prod.ext ?_ rfl)
        exact (Equiv.symm_apply_eq _).2 hp.symm
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem le_congruence_product_splitting_and_reindexing {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ} {ξ index_map_x : approximation_data_field_sieve_construction w Γ}
    {y y' : approximation_data_field_sieve_construction w Δ} {δ : ℝ} (h : Le act ξ y δ) (hξ : ∀ X, uniform_random_variable X → index_map_x.Y X = ξ.Y X)
    (hy : ∀ X, uniform_random_variable X → y'.Y X = y.Y X) : Le act index_map_x y' δ := by
  refine ⟨h.1, fun A X h_mul_le_16 => ?_⟩
  have hA : uniform_random_variable A := composition_preserves_property_predicate_height_bounds prod_fst_is_valid _ h_mul_le_16
  have hX : uniform_random_variable X := composition_preserves_property_predicate_height_bounds prod_snd_is_valid _ h_mul_le_16
  have hB : uniform_random_variable fun o => act (A o) (X o) := composition_preserves_property_predicate_height_bounds (bijective_action_implies_surj h.1) _ h_mul_le_16
  rw [hξ A hA, hξ _ hB, hy X hX]
  exact h.2 A X h_mul_le_16

theorem norm_nonneg_norm_and_weighted_sum_bounds {Γ : Type} [Fintype Γ] (y : approximation_data_field_sieve_construction w Γ) : 0 ≤ y_common_value y := by
  unfold y_common_value
  split_ifs
  · exact dist_nonneg
  · exact le_rfl

theorem sqrt_sum_squares (N : ℕ) {e : ℝ} (he : 0 ≤ e) : Real.sqrt (∑ _i : Fin N, e ^ 2) = Real.sqrt N * e := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq he]

theorem card_split_product (Φ : Type) [Fintype Φ] (r N : ℕ) :
    ((N * Fintype.card (Φ × Fin (r + 1)) : ℕ) : ℝ) = Fintype.card ((Φ × Fin N) × Fin (r + 1)) := by
  push_cast [Fintype.card_prod, Fintype.card_fin]
  ring

end decomposition_data_entropy_decomposition_determinant

open decomposition_data_entropy_decomposition_determinant in
theorem weight_structure_sieve_construction_estimates.nsmul_2 {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {q q₁ : ℕ} [NeZero q] [NeZero q₁] {local_embedding : Φ × Fin (r + 1) → grid_function_type} {k₀ : ℤ}
    {D R o ν lo U δ δ₁ cost_structure h_cost em : ℝ} {S S₁ radius_val : ℝ} (hr : parameter_constraints_predicate_height_bounds S S₁ radius_val) (N : ℕ) (hN1 : 1 ≤ N)
    (hR : R ≤ S₁) (hN₁ : (N : ℝ) ≤ S₁) (hD : N * D ≤ S / 10 ^ 9) (hN : R ^ 2 ≤ N) (h1 : 1 ≤ ν + o) (hδ : 0 ≤ δ) (hδ₁ : 0 ≤ δ₁)
    (I : weight_structure_sieve_construction_estimates w sc h η β r Φ q q₁ local_embedding k₀ D R o ν lo U δ δ₁ cost_structure h_cost em) :
    ∃ I' : weight_structure_sieve_construction_estimates w sc h η β r (Φ × Fin N) q q₁ (fun α => local_embedding (α.1.1, α.2)) k₀
        (N * D + S₁ ^ 5 * Real.log S) (10 * Real.sqrt N * (ν + o + 1) * Real.log S₁)
        (Real.sqrt N * o + 1 / S₁) (Real.sqrt N * ν) lo U δ δ₁ cost_structure (N * h_cost)
        (N * em),
      ∀ (ζ : ∀ α : Φ × Fin (r + 1), structure_with_cell_distance_bound w sc q ((local_embedding α).iterative_join h η)) (e' : ℝ), 0 ≤ e' →
        corner_distance_structure I.y (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction) e' →
          corner_distance_structure I'.y (approximation_data_field_sieve_construction.iInf_mem_x fun α : (Φ × Fin N) × Fin (r + 1) => (ζ (α.1.1, α.2)).toapproximation_data_field_sieve_construction)
            (Real.sqrt N * e') := by
  have hbx := matrix_word_data.equiv_is_valid (pi_type_reindex_split (Φ := Φ) (r := r) (N := N) (Γ := fun _ => ZMod q))
  set y' : approximation_data_field_sieve_construction w (canonical_submodule_pair.Box fun _ : (Φ × Fin N) × Fin (r + 1) => q) :=
    preimage_2 (pi_type_reindex_split (Φ := Φ) (r := r) (N := N) (Γ := fun _ => ZMod q)) hbx (approximation_data_field_sieve_construction.iInf_mem_x fun _ : Fin N => I.y)
    with hy'
  have hM : ∀ c : ℝ, 0 ≤ c → Real.sqrt (∑ _i : Fin N, (c * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) ^ 2) =
      c * Real.sqrt (Fintype.card ((Φ × Fin N) × Fin (r + 1))) := by
    intro c hc
    rw [spectral_character_approximation.main_sieve_estimate.bounded_index_compression.sqrt_sum_of_squares_identity N _ (mul_nonneg hc (Real.sqrt_nonneg _)), card_split_product]
  refine ⟨{
    h_weight_ineq := fun α j k => I.h_weight_ineq (α.1.1, α.2) j k
    weight_bound := fun α j k => I.weight_bound (α.1.1, α.2) j k
    support_outside_range := fun α j k hk => I.support_outside_range (α.1.1, α.2) j k hk
    weight_eq_log_growth := fun α j k hk => I.weight_eq_log_growth (α.1.1, α.2) j k hk
    y := y'
    rat := predicate_preserved_under_map hbx (matrix_word_data.diophantine_approximation_transfer_predicate_height_bounds hr hR hN₁ hD I.rat I.ball_bounds hN h1)
    ball_bounds := ?_
    abv := ?_
    upper := ?_
    mod := pullback_predicate_height_bounds hbx (spectral_character_approximation.main_sieve_estimate.main_approximation_error_bound.product_family_property_lift fun _ => I.mod)
    q1_t_pow_le_q := I.q1_t_pow_le_q }, ?_⟩
  ·
    by_cases hX : ∃ X : product_finite_type → canonical_submodule_pair.Box (fun _ : (Φ × Fin N) × Fin (r + 1) => q), uniform_random_variable X
    · obtain ⟨X, hX⟩ := hX
      rw [y_common_value_witness _ X hX]
      have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable fun o => pi_type_reindex_split (Γ := fun _ => ZMod q) (X o) := composition_preserves_property_predicate_height_bounds hbx X hX
      have h0 : corner_distance_structure I.y (matrix_word_data.zero_2 : approximation_data_field_sieve_construction w (canonical_submodule_pair.Box fun _ : Φ × Fin (r + 1) => q)) (y_common_value I.y) := by
        intro Z hZ'
        rw [y_common_value_witness I.y Z hZ']
        exact le_of_eq rfl
      have h2 := corner_distance_structure.iInf_mem_x (F := fun _ : Fin N => I.y) (F' := fun _ => matrix_word_data.zero_2) (e := fun _ => y_common_value I.y)
        (fun _ => h0) _ one_point_weighted_sum_probabilistic_independence_bounds
      have hz : (approximation_data_field_sieve_construction.iInf_mem_x fun _ : Fin N => (matrix_word_data.zero_2 : approximation_data_field_sieve_construction w (canonical_submodule_pair.Box fun _ : Φ × Fin (r + 1) => q))).Y
          (fun o => pi_type_reindex_split (Γ := fun _ => ZMod q) (X o)) = 0 :=
        entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions.sum_zero_is_zero_group_action_rational_approximation fun _ _ => rfl
      rw [hz, sqrt_sum_squares N (norm_nonneg_norm_and_weighted_sum_bounds I.y)] at h2
      calc norm_from_origin (y'.Y X) = dist ((approximation_data_field_sieve_construction.iInf_mem_x fun _ : Fin N => I.y).Y fun o => pi_type_reindex_split (Γ := fun _ => ZMod q) (X o)) 0 :=
            rfl
        _ ≤ Real.sqrt N * y_common_value I.y := h2
        _ ≤ Real.sqrt N * ν := mul_le_mul_of_nonneg_left I.ball_bounds (Real.sqrt_nonneg _)
    · rw [y_common_value, dif_neg hX]
      exact mul_nonneg (Real.sqrt_nonneg _) (le_trans (norm_nonneg_norm_and_weighted_sum_bounds I.y) I.ball_bounds)
  ·
    intro Q _ hQ hlo J
    have hi : ∀ i : Fin N, Le zmod_shift_add (approximation_data_field_sieve_construction.iInf_mem_x fun α : Φ × Fin (r + 1) => (J ((α.1, i), α.2)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) I.y
        (δ * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) := fun i =>
      I.abv (fun α => Q ((α.1, i), α.2)) (fun α => hQ _) (fun α => hlo _) (fun α => J ((α.1, i), α.2))
    have h2 := le_map_index (le_pi_root_sum_square (act := fun _ => zmod_shift_add) hi) hbx
    have h3 := le_equiv_reindex h2 (pi_type_reindex_split (Φ := Φ) (r := r) (N := N) (Γ := fun β => ZMod (Q β)))
    have h4 := le_congruence_product_splitting_and_reindexing (act := zmod_shift_add) (index_map_x := approximation_data_field_sieve_construction.iInf_mem_x fun β => (J β).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (y' := y') h3
      (fun X hX => product_choice_decomposition _ X hX) (fun _ _ => rfl)
    rw [hM δ hδ] at h4
    exact h4
  ·
    intro ζ₁ hG
    have hi : ∀ i : Fin N, Le zmod_shift_add I.y (approximation_data_field_sieve_construction.iInf_mem_x fun α : Φ × Fin (r + 1) => (ζ₁ ((α.1, i), α.2)).toapproximation_data_field_sieve_construction)
        (δ₁ * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) := fun i =>
      I.upper (fun α => ζ₁ ((α.1, i), α.2)) fun α => hG _
    have h2 := le_equiv_reindex (le_pi_root_sum_square (act := fun _ => zmod_shift_add) hi) (pi_type_reindex_split (Φ := Φ) (r := r) (N := N)
      (Γ := fun _ => ZMod q))
    have h3 := le_map_index h2 (matrix_word_data.equiv_is_valid (pi_type_reindex_split (Φ := Φ) (r := r) (N := N) (Γ := fun _ => ZMod q₁)))
    have h4 := le_congruence_product_splitting_and_reindexing (act := zmod_shift_add) (index_map_x := y') (y' := approximation_data_field_sieve_construction.iInf_mem_x fun β => (ζ₁ β).toapproximation_data_field_sieve_construction) h3
      (fun _ _ => rfl) (fun X hX => product_choice_decomposition _ X hX)
    rw [hM δ₁ hδ₁] at h4
    exact h4
  ·
    intro ζ e' he h_last_intro_2 X hX
    have h2 := corner_distance_structure.iInf_mem_x (F := fun _ : Fin N => I.y) (F' := fun _ => approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction) (e := fun _ => e')
      (fun _ => h_last_intro_2)
    have h3 := corner_distance_structure.preimage_2 hbx h2 X hX
    rw [sqrt_sum_squares N he] at h3
    rw [product_choice_decomposition _ X hX]
    exact h3

end spectral_character_approximation.sieve_construction_estimates
