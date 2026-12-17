module

public import Proofs.automorphism_energy
public import Proofs.independent_modular_family
public import Proofs.universe_compatibility
public import Proofs.independent_map_construction
public import Proofs.galois_orbit_bound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.sieve_data_structure_spectral_character_approximation.zmod_decomposition_bound
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_error_correction (w : main_construction_data_additive_combinatorics_sieve L) {P : Nat.Primes} (hP : P ∈ w.multiplicative_submultiplicative) {n q q' : ℕ} [NeZero q] [NeZero q']
    [NeZero ((P : ℕ) ^ n)] {κ : Type} [Fintype κ] [DecidableEq κ]
    [DecidableEq (L ≃ₐ[ℚ] L)] (log_height_division_bound : (P : ℕ) ^ n ∣ q ∨ Fintype.card κ ≤ 1) (h_pow_bound_8 : (P : ℕ) ^ n ≤ q')
    (X : product_finite_type → vec_mod_q w.D q') (set_mapped_x : κ → product_finite_type → vec_mod_q w.D q) (hU : uniform_random_variable (shifted_pair X fun o k => set_mapped_x k o)) :
    ∃ E' : Unit × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ n),
      w.evasion_condition_field_sieve_construction_2 P n ((Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q') E' (fun _ => w.twisted_module_map 1 X) ∧
      Indep (fun o i => E' i o) (fun o k => w.elementary_row_map 1 (set_mapped_x k) (fun o' => -w.twisted_module_map 1 X o') o) ∧
      uniform_random_variable (fun o (i : κ × (L ≃ₐ[ℚ] L)) => E' ((), i.2) o +
        w.sieve_map_definition P n (i.2 • lift_vec_to_O (w.basis_poly_term 1) (w.elementary_row_map 1 (set_mapped_x i.1) (fun o' => -w.twisted_module_map 1 X o') o))) ∧
      w.evasion_condition_field_sieve_construction_2 P n ((Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q' + (Fintype.card w.D : ℝ) * q' / q)
        (fun i o => E' ((), i.2) o + w.sieve_map_definition P n (i.2 • lift_vec_to_O (w.basis_poly_term 1) (w.elementary_row_map 1 (set_mapped_x i.1) (fun o' => -w.twisted_module_map 1 X o') o)))
        (fun k => w.twisted_module_map 1 (set_mapped_x k)) := by
  classical
  have hD := independent_family_galois_universe.universe_compatibility w X set_mapped_x hU
  obtain ⟨hX, lex_value_group, h_analytic_2⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hD
  obtain ⟨E', h_k_exists_2, hind⟩ := independent_family_galois_universe.independent_family_modular_construction w hP n h_pow_bound_8 hX h_analytic_2
  have h_inclusion_matrix := h_k_exists_2
  unfold additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.evasion_condition_field_sieve_construction_2 at h_inclusion_matrix
  have h_intro_6 := independent_family_galois_universe.independent_construction w hP log_height_division_bound
    (fun k => w.elementary_row_map 1 (set_mapped_x k) (fun o' => -w.twisted_module_map 1 X o')) lex_value_group E' (by convert h_inclusion_matrix.1) hind
  refine ⟨E', h_k_exists_2, hind, by convert h_intro_6, ?_⟩
  unfold additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.evasion_condition_field_sieve_construction_2
  refine ⟨by convert h_intro_6, fun k τ' => ?_⟩
  dsimp only
  have h1 := h_inclusion_matrix.2 () τ'
  have h2 := independent_family_galois_universe.galois_orbit_disagreement_bound w hP n X set_mapped_x hU k τ'
  refine le_trans (modular_update_probability.measure_subadditivity_union (B := fun o => E' ((), τ') o ≠ w.sieve_map_definition P n (τ' • w.twisted_module_map 1 X o))
    (C := fun o => w.sieve_map_definition P n (τ' • w.twisted_module_map 1 (set_mapped_x k) o) ≠
      w.sieve_map_definition P n (τ' • lift_vec_to_O (w.basis_poly_term 1) (w.elementary_row_map 1 (set_mapped_x k) (fun o' => -w.twisted_module_map 1 X o') o)) +
        w.sieve_map_definition P n (τ' • w.twisted_module_map 1 X o)) ?_) (add_le_add h1 h2)
  intro o hB hC hA
  apply hA
  push_neg at hB hC
  rw [hC, hB, add_comm]

end spectral_character_approximation.sieve_data_structure_spectral_character_approximation.zmod_decomposition_bound
