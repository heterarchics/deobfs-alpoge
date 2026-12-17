module
public import Proofs.phase_composition_map
import Proofs.free_lattice_independence
import Proofs.shift_weight_algebra
import Proofs.independence_norm_bounds
import Proofs.probabilistic_independence_bounds_4
import Proofs.finset_sum_cone_lemmas
import Proofs.admissible_density_projection
import Proofs.event_probability_bounds
import Proofs.coordinate_dependence_reindex
import Proofs.independent_family_props
import Proofs.independent_rename_partition
import Proofs.convex_sum_pairing_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.pairing_pattern_structure.fiber_triple_weighted_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

private def prod_assoc_equiv (G : Type) (κ m : ℕ) : G × is_norm_on_R2 κ m ≃ index_type_sieve_approximation_main_theorems G κ m where
  toFun p := ((p.1, p.2.1), p.2.2)
  invFun α := (α.1.1, (α.1.2, α.2))
  left_inv _ := rfl
  right_inv _ := rfl

private def curry_equiv (G : Type) (κ m N₁ : ℕ) : (index_type_sieve_approximation_main_theorems G κ m → ZMod N₁) ≃ (G → is_norm_on_R2 κ m → ZMod N₁) where
  toFun D g β := D ((g, β.1), β.2)
  invFun F α := F α.1.1 (α.1.2, α.2)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem constant_map_Y_identity {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {G Γ : Type} [Fintype G] [DecidableEq G] [Fintype Γ] (lam : ℝ≥0)
    (u : approximation_data_field_sieve_construction w Γ) (A : product_finite_type → G → Γ) (hA : uniform_random_variable A) :
    (approximation_data_field_sieve_construction.iInf_mem_x fun _ : G => matrix_word_data.perturbed_element_construction lam id u).Y A =
      (matrix_word_data.add (approximation_data_field_sieve_construction.scaled_cycle lam) (approximation_data_field_sieve_construction.iInf_mem_x fun _ : G => u)).Y A := by
  set Z : G → product_finite_type → Γ := fun g o => A o g with z_def_4
  obtain ⟨one_point_weighted_sum_probabilistic_independence_bounds, h_ae_linear⟩ := indep_pi_iff.1 (show uniform_random_variable fun o g => Z g o from hA)
  have hI : Indep (fun ω g => Z g ω) (fun _ : product_finite_type => ()) := modular_update_probability.indep_trivial (Loc.iInf_mem_x h_ae_linear.1)
  have hC : ∀ g, convex_cone_with_addition (zero_valued_set w.A (Z g)) := fun g => admissible_set_property w.A (Z g)
  have hN : ∀ g, ∀ y ∈ zero_valued_set w.A (Z g), is_nonpositive_on_special_set y ∧ stabilizer_of_coloring (Z g) y := fun g y hy => ⟨zero_norm_implies_special_property hy.2, hy.1⟩
  have hu : ∀ g, u.Y (Z g) ∈ zero_valued_set w.A (Z g) := fun g => ⟨u.fix _ (one_point_weighted_sum_probabilistic_independence_bounds g), u.mean _ (one_point_weighted_sum_probabilistic_independence_bounds g)⟩
  have hp : ∀ g, (approximation_data_field_sieve_construction.scaled_cycle (w := w) lam).Y (Z g) ∈ zero_valued_set w.A (Z g) := fun g =>
    ⟨(approximation_data_field_sieve_construction.scaled_cycle lam).fix _ (one_point_weighted_sum_probabilistic_independence_bounds g), (approximation_data_field_sieve_construction.scaled_cycle lam).mean _ (one_point_weighted_sum_probabilistic_independence_bounds g)⟩
  have hr := (full_fold_box_metric_identities (W := w.A.toadmissible_structure_entropy_decomposition_determinant) h_ae_linear hI hC hN hu hp (zmod_equidistribution_main.independence_norm_misc.holds_for_zero_good_regime_eventual_bounds (w := w) _)
    (zmod_equidistribution_main.independence_norm_misc.holds_for_zero_good_regime_eventual_bounds (w := w) _)).2.2.2
  have hF : span_of_finset_pairwise Finset.univ (fun g => lam • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (Z g)) =
      lam • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω g => Z g ω) := by
    rw [← scale_one_gives_second w.A.toadmissible_structure_entropy_decomposition_determinant h_ae_linear h_ae_linear.1, additive_combinatorics_sieve.matrix_patch, additive_combinatorics_sieve.scalar_mul_sum_commutes]
    simp only [Pi.one_apply, one_smul]
  show (span_of_finset_pairwise Finset.univ fun g => u.Y (Z g) ⊞₂ lam • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => id (Z g o)) =
    lam • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant A ⊞₂ span_of_finset_pairwise Finset.univ fun g => u.Y (Z g)
  have hr' : (span_of_finset_pairwise Finset.univ fun g => u.Y (Z g) ⊞₂ lam • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => id (Z g o)) =
      span_of_finset_pairwise Finset.univ (fun g => u.Y (Z g)) ⊞₂ span_of_finset_pairwise Finset.univ (fun g => lam • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (Z g)) :=
    hr.symm
  rw [hr', hF, op_commutativity]

private theorem group_averaged_smul_eval_eq {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {G : Type} [Fintype G] [DecidableEq G] {κ m N₁ : ℕ} [NeZero N₁]
    (y : index_type_sieve_approximation_main_theorems G κ m → approximation_data_field_sieve_construction w (ZMod N₁)) (a : ℝ≥0) (X : product_finite_type → index_type_sieve_approximation_main_theorems G κ m → ZMod N₁) (hX : uniform_random_variable X) :
    (matrix_word_data.preimage_2 (curry_equiv G κ m N₁) (matrix_word_data.equiv_is_valid _)
        (approximation_data_field_sieve_construction.iInf_mem_x fun g : G => approximation_data_field_sieve_construction.smul a (approximation_data_field_sieve_construction.iInf_mem_x fun β : is_norm_on_R2 κ m => y ((g, β.1), β.2)))).Y X =
      (approximation_data_field_sieve_construction.smul a (approximation_data_field_sieve_construction.iInf_mem_x y)).Y X := by
  set V : index_type_sieve_approximation_main_theorems G κ m → product_finite_type → ZMod N₁ := fun α o => X o α with h_eval_2
  obtain ⟨hV, h_ae_linear⟩ := indep_pi_iff.1 (show uniform_random_variable fun o α => V α o from hX)
  obtain ⟨𝒦, hK, hmem, -⟩ := exists_normed_set_containing_family (W := w.A.toadmissible_structure_entropy_decomposition_determinant) h_ae_linear (x := fun α => (y α).Y (V α))
    (fun α => ⟨zero_norm_implies_special_property ((y α).mean _ (hV α)), (y α).fix _ (hV α)⟩)
  show (span_of_finset_pairwise Finset.univ fun g => a • span_of_finset_pairwise Finset.univ fun β : is_norm_on_R2 κ m => (y ((g, β.1), β.2)).Y (V ((g, β.1), β.2))) =
    a • span_of_finset_pairwise Finset.univ fun α => (y α).Y (V α)
  have e1 : span_of_finset_pairwise Finset.univ (fun α => (y α).Y (V α)) =
      span_of_finset_pairwise Finset.univ fun g : G => span_of_finset_pairwise Finset.univ fun β : is_norm_on_R2 κ m => (y ((g, β.1), β.2)).Y (V ((g, β.1), β.2)) := by
    rw [hK.finset_sum_embedding (prod_assoc_equiv G κ m).toEmbedding (fun α => hmem α)
      (fun α hα => absurd ⟨(prod_assoc_equiv G κ m).symm α, (prod_assoc_equiv G κ m).apply_symm_apply α⟩ hα)]
    exact hK.finset_sum_fubini (fun q => hmem _)
  rw [e1, entropy_decomposition_determinant.probabilistic_independence_bounds.scalar_mul_sum_commutes]

theorem group_averaging_le_inequality {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {G : Type} [Fintype G] [DecidableEq G] [Nonempty G] {κ m N N₁ : ℕ}
    [NeZero N] [NeZero N₁] (𝓔 : Finset (is_norm_on_R2 κ m → ℤ)) (u : approximation_data_field_sieve_construction w (lifted_state 𝓔 N))
    (y : index_type_sieve_approximation_main_theorems G κ m → approximation_data_field_sieve_construction w (ZMod N₁)) (a lam : ℝ≥0) (δ : ℝ)
    (h : ∀ g : G, Le (shift_modular (𝓔 := 𝓔) (N₁ := N₁)) u
      (approximation_data_field_sieve_construction.smul a (approximation_data_field_sieve_construction.iInf_mem_x fun β : is_norm_on_R2 κ m => y ((g, β.1), β.2))) δ) :
    Le (compose_phase_with_d 𝓔 N N₁) (approximation_data_field_sieve_construction.iInf_mem_x fun _ : G => matrix_word_data.perturbed_element_construction lam id u)
      (matrix_word_data.add (approximation_data_field_sieve_construction.scaled_cycle lam) (approximation_data_field_sieve_construction.smul a (approximation_data_field_sieve_construction.iInf_mem_x y))) (√(Fintype.card G) * δ) := by
  classical
  have hpi := matrix_word_data.le_pi_root_sum_square (act := fun _ : G => shift_modular (𝓔 := 𝓔) (N₁ := N₁)) (F := fun _ : G => u)
    (G := fun g => approximation_data_field_sieve_construction.smul a (approximation_data_field_sieve_construction.iInf_mem_x fun β : is_norm_on_R2 κ m => y ((g, β.1), β.2))) (δ := fun _ => δ) h
  have hc0 := matrix_word_data.le_map_index hpi (matrix_word_data.equiv_is_valid (curry_equiv G κ m N₁))
  have hc : Le (compose_phase_with_d 𝓔 N N₁) (approximation_data_field_sieve_construction.iInf_mem_x fun _ : G => u)
      (matrix_word_data.preimage_2 (curry_equiv G κ m N₁) (matrix_word_data.equiv_is_valid _)
        (approximation_data_field_sieve_construction.iInf_mem_x fun g : G => approximation_data_field_sieve_construction.smul a (approximation_data_field_sieve_construction.iInf_mem_x fun β : is_norm_on_R2 κ m => y ((g, β.1), β.2))))
      (√(∑ _ : G, δ ^ 2)) := hc0
  have hn : matrix_word_data.corner_distance_structure (matrix_word_data.preimage_2 (curry_equiv G κ m N₁) (matrix_word_data.equiv_is_valid _)
        (approximation_data_field_sieve_construction.iInf_mem_x fun g : G => approximation_data_field_sieve_construction.smul a (approximation_data_field_sieve_construction.iInf_mem_x fun β : is_norm_on_R2 κ m => y ((g, β.1), β.2))))
      (approximation_data_field_sieve_construction.smul a (approximation_data_field_sieve_construction.iInf_mem_x y)) 0 := fun X hX => by rw [group_averaged_smul_eval_eq y a X hX, dist_self]
  have hc' := matrix_word_data.le_approximate_triangle_y hc hn
  have hb : ∀ d, Function.Bijective fun x => compose_phase_with_d 𝓔 N N₁ x d := hc.1
  have hp := matrix_word_data.le_entropy_transfer (w := w) hb lam id id (fun d x => compose_phase_with_d 𝓔 N N₁ x d) (fun d => (hb d).1)
    (fun _ _ => rfl)
  have hp' : Le (compose_phase_with_d 𝓔 N N₁) (approximation_data_field_sieve_construction.scaled_cycle (w := w) (Γ := G → lifted_state 𝓔 N) lam)
      (approximation_data_field_sieve_construction.scaled_cycle (w := w) (Γ := index_type_sieve_approximation_main_theorems G κ m → ZMod N₁) lam) 0 := by
    rw [shift_weight_algebra.constant_as_shift_of_zero lam, shift_weight_algebra.constant_as_shift_of_zero lam]
    exact hp
  have ha := matrix_word_data.le_additivity hp' hc'
  have hn2 : matrix_word_data.corner_distance_structure (matrix_word_data.add (approximation_data_field_sieve_construction.scaled_cycle lam) (approximation_data_field_sieve_construction.iInf_mem_x fun _ : G => u))
      (approximation_data_field_sieve_construction.iInf_mem_x fun _ : G => matrix_word_data.perturbed_element_construction lam id u) 0 := fun A hA => by rw [constant_map_Y_identity lam u A hA, dist_self]
  have hl := matrix_word_data.le_approximate_triangle ha hn2
  refine ⟨hl.1, fun A X h_mul_le_16 => ?_⟩
  have hd := hl.2 A X h_mul_le_16
  obtain ⟨hA, -, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (show uniform_random_variable (shifted_pair A X) from h_mul_le_16)
  obtain ⟨hA', indep_pi_family_5⟩ := indep_pi_iff.1 (show uniform_random_variable fun o g => A o g from hA)
  obtain ⟨g_at_base⟩ := ‹Nonempty G›
  obtain ⟨E, hE, subalgebra_le_e⟩ := exists_independent_rename (is_norm_on_R2 κ m → ZMod N₁) (indep_pi_family_5.1 g_at_base)
  have h0 := (h g_at_base).2 (fun o => A o g_at_base) E (indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hA' g_at_base, hE, subalgebra_le_e.symm⟩)
  have hδ : 0 ≤ δ := dist_nonneg.trans h0
  refine hd.trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hδ]
  ring

end fiber_triple_weighted_bounds

end spectral_character_approximation.pairing_pattern_structure
