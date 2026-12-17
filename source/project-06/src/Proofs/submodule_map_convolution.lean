import Proofs.convolution_index_submodularity

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.modular_lattice_convolution
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

variable {A : masking_structure}

private theorem conv_sub_bot_is_bot : delta_object (⊥ : A.M.Sub Unit) = ⊥ :=
  Prod.ext rfl (funext fun ℓ => (A.B.uniform_avg_eq_2 ℓ ⊥).trans (A.prime_subgroup ℓ).lattice_map_bot_is_bot)

private theorem conv_sub_monotone : Monotone (delta_object : A.M.Sub Unit → product_lattice_type A) :=
  fun _ _ h => ⟨h, fun ℓ => (A.B.map_stab ℓ).mono h⟩

private theorem index_at_prime_is_zero (S : A.M.Sub Unit) (ℓ : Nat.Primes) : (delta_object S).index ℓ = 0 :=
  (A.prime_subgroup ℓ).T.rel_eq_zero_of_le_modular_lattice_metric le_rfl

private theorem conv_sub_of_supported_family {r : ℕ} {Y : ℤ → A.M.Sub Unit} (hY : ideal_norm_height_bounds.antitone_bounded_sequence r Y) :
    ideal_norm_height_bounds.antitone_bounded_sequence r fun j => delta_object (Y j) :=
  ⟨conv_sub_monotone.comp_antitone hY.anti, fun j => conv_sub_monotone (hY.top j), fun j hj => by rw [hY.bot j hj, conv_sub_bot_is_bot]⟩

private theorem conv_sub_conv_fst {r : ℕ} {Y Z : ℤ → A.M.Sub Unit} (i : ℤ) :
    (conv_sub_convolution r Y Z i).1 = ideal_norm_height_bounds.conv r Y Z i :=
  Finset.apply_sup_eq_sup_comp (fun a : product_lattice_type A => a.1) (fun _ _ => rfl) rfl

theorem good_implies_main_result (good : index_join_meet_identities) : telescoping_index_inequality := by
  intro A r Y Z hY morphism_evaluation_at_points q hq h0 h χ h₀ w c hw e hχ
  obtain ⟨opaque_X_property_from_group_data, hcmp⟩ := good A
  have key := ideal_norm_height_bounds.conv_subadditivity_inequality (conv_sub_of_supported_family hY) (conv_sub_of_supported_family morphism_evaluation_at_points) hq (congrArg delta_object h0) product_lattice_type.good_function_structure_probabilistic_independence_bounds
    (fun j => ⟨opaque_X_property_from_group_data _ (h j).1, opaque_X_property_from_group_data _ (h j).2⟩) (fun a b ha hb => (hcmp a b ha hb).1)
    (fun a b ha hb => (hcmp a b ha hb).2.1) (fun a => χ a.1 - ∑' ℓ, w ℓ * (product_lattice_type.index a ℓ).toReal)
    (by rw [← conv_sub_bot_is_bot]; simp only [index_at_prime_is_zero]; simpa [delta_object] using h₀) e fun a b ha hb => by
      have h1 := hχ _ _ ha.word hb.word
      have h2 := (hcmp a b ha hb).2.2 w c hw
      simp only [Prod.fst_sup, Prod.fst_inf]
      linarith
  simp only [index_at_prime_is_zero, ENNReal.toReal_zero, mul_zero, tsum_zero, sub_zero, Finset.sum_sub_distrib] at key
  simp only [← conv_sub_conv_fst]
  exact sub_le_iff_le_add.2 (by have := sub_le_iff_le_add.1 key; simp only [conv_sub_convolution, delta_object] at this ⊢; linarith)

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.modular_lattice_convolution
