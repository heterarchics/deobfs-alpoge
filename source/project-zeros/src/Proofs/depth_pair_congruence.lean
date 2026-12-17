module

public import Proofs.automorphism_energy

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.sieve_data_structure_spectral_character_approximation.depth_congruence
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {c : ℕ} {B : ℝ}
  (R : sieve_data_structure_spectral_character_approximation w sc c B)

theorem depth_pair_congruence {m q q' : ℕ} [NeZero q] [NeZero q'] {a a' : bounded_measurable_function L} (ha : chain_and_tails_property w sc c B m a)
    (ha' : chain_and_tails_property w sc c B m a') (hq : is_admissible_packing w sc m q) (hq' : is_admissible_packing w sc m q') {X : product_finite_type → vec_mod_q w.D q}
    {Y : product_finite_type → vec_mod_q w.D q'} (hX : uniform_random_variable X) (hY : uniform_random_variable Y) :
    w.good_reduction_element (sieve_parameter_context.depth sc m) (fun p : Fin 2 × (L ≃ₐ[ℚ] L) => ![a, a'] p.1 p.2)
      ![w.twisted_module_map 1 X, w.twisted_module_map 1 Y] (R.sieve_map_definition a q X ⊞₂ R.sieve_map_definition a' q' Y) := by
  haveI norm_inv_two_rat_le_one : ∀ i : Fin 2, NeZero (![q, q'] i) := by
    intro i
    fin_cases i
    · simpa using (inferInstance : NeZero q)
    · simpa using (inferInstance : NeZero q')
  let option_option_family_morphism : ∀ i : Fin 2, product_finite_type → vec_mod_q w.D (![q, q'] i) :=
    Fin.cases (motive := fun i => product_finite_type → vec_mod_q w.D (![q, q'] i)) X
      (Fin.cases (motive := fun i => product_finite_type → vec_mod_q w.D (![q, q'] i.succ)) Y fun j => j.elim0)
  have hT : (Fintype.card (Fin 2) : ℝ) ≤ sc.T := by
    have := sc.sc_T_lower_bound
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    linarith
  have h := R.h_main_bound_8 (ν := Fin 2) m ![a, a'] ![q, q'] option_option_family_morphism (fun _ => 1) hT
    (fun i => by fin_cases i <;> assumption) (fun i => by fin_cases i <;> assumption)
    (fun i => by fin_cases i <;> assumption) (fun _ => le_rfl)
  have smear_eq_sum_elim : (fun p : Fin 2 × (L ≃ₐ[ℚ] L) => (fun _ : Fin 2 => (1 : ℝ≥0)) p.1 • ![a, a'] p.1 p.2) =
      fun p : Fin 2 × (L ≃ₐ[ℚ] L) => ![a, a'] p.1 p.2 := by
    funext p
    exact one_smul _ _
  have h_homogeneous : (fun i => w.twisted_module_map 1 (option_option_family_morphism i)) = ![w.twisted_module_map 1 X, w.twisted_module_map 1 Y] := by
    funext i
    fin_cases i <;> rfl
  have height_product_bound_height_invariance_and_dependence : span_of_finset_pairwise Finset.univ (fun i : Fin 2 => (fun _ : Fin 2 => (1 : ℝ≥0)) i • R.sieve_map_definition (![a, a'] i) (![q, q'] i) (option_option_family_morphism i)) =
      R.sieve_map_definition a q X ⊞₂ R.sieve_map_definition a' q' Y := by
    rw [modular_pair_constructions.finset_sum_split_two]
    simp only [one_smul]
    rfl
  rw [smear_eq_sum_elim, h_homogeneous, height_product_bound_height_invariance_and_dependence] at h
  exact h

end spectral_character_approximation.sieve_data_structure_spectral_character_approximation.depth_congruence
