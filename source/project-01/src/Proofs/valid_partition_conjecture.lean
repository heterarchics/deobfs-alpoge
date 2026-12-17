import Proofs.bounded_homogeneous_matrix_bounds

set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds
open Matrix

def valid_partition_condition_matrix_quadratic_form_bounds {g M : ℕ} (T : Finset (extended_index_type_sieve_bilinear_intersection_axioms g M)) : Prop :=
  (∀ c ∈ T, ∀ i, M ∣ 4 * (c i : ℕ)) ∧
    Set.BijOn (fun (c : extended_index_type_sieve_bilinear_intersection_axioms g M) i => 4 * (c i : ℕ) / M % 2) (T : Set (extended_index_type_sieve_bilinear_intersection_axioms g M)) {e | ∀ i, e i < 2}

open Classical in
def all_valid_partitions_finset (g M : ℕ) : Finset (Finset (extended_index_type_sieve_bilinear_intersection_axioms g M)) := Finset.univ.filter valid_partition_condition_matrix_quadratic_form_bounds

theorem membership_iff_valid_partition {g M : ℕ} {T : Finset (extended_index_type_sieve_bilinear_intersection_axioms g M)} : T ∈ all_valid_partitions_finset g M ↔ valid_partition_condition_matrix_quadratic_form_bounds T := by simp [all_valid_partitions_finset]

def base_existence_conjecture_with_valid_partitions : Prop := ∀ g (c : ℝ), 0 < c → chain_threshold_structure fun M => 4 ∣ M ∧ Base g M c (all_valid_partitions_finset g M)

def uniform_partition_existence_conjecture : Prop := ∀ g, chain_threshold_structure fun M => filtration_pair g M (all_valid_partitions_finset g M)

def galois_action_property_matrix_quadratic_form_bounds : Prop := ∀ g, chain_threshold_structure fun L => ∀ (σ : ℂ ≃+* ℂ) (k : ℤ),
  σ (ex (1 / (2 * L ^ 2))) = ex (k / (2 * L ^ 2)) → ∀ τ ∈ symm_implies g, ∃ τ' ∈ symm_implies g, ∃ κ : ℂ, κ ≠ 0 ∧
    ∀ y : fin_g_coproduct g → ℤ, σ (coefficient_true_branch τ fun i => (y i : ℚ) / L) =
      κ * coefficient_true_branch τ' fun i => ((((fromBlocks (k • 1) 0 0 1 : real_matrix g ℤ) *ᵥ y) i : ℤ) : ℚ) / L

theorem base_conjecture_implies_main_result (h : base_existence_conjecture_with_valid_partitions) : base_transfer_along_lift := fun g c hc =>
  let ⟨M₀, h0, hM⟩ := h g c hc
  ⟨M₀, h0, fun M m d => ⟨(hM M m d).1, _, (hM M m d).2⟩⟩

theorem base_and_hypotheses_implies_uniform (hB : base_existence_conjecture_with_valid_partitions) (hR : torus_shift_covering) (hA : index_type_main) : uniform_partition_existence_conjecture := by
  intro g
  obtain ⟨c, hc, h_main_bound_3⟩ := hR g
  obtain ⟨c', η, h1, h2, h3, ball_bounded_prop⟩ := hA g c hc
  obtain ⟨M₀, h0, hM⟩ := hB g c' h1
  exact ⟨M₀, h0, fun M m d => ⟨m, (hM M m d).1, c, c', η, h1, h2, h3, h_main_bound_3, ball_bounded_prop, (hM M m d).2⟩⟩

end matrix_quadratic_form_bounds
