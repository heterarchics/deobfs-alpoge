module
public import Proofs.shear_matrix_equidistribution
import Proofs.independence_norm_bounds
import Proofs.probabilistic_independence_bounds_4
import Proofs.admissible_density_projection
import Proofs.event_probability_bounds
import Proofs.coordinate_dependence_reindex
import Proofs.independent_family_props
import Proofs.cone_tendsto_product_dist

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.matrix_word_data.product_leq_sqrt_sum_sq

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)]
  [∀ α, Fintype (Δ α)]

theorem le_pi_root_sum_square {act : ∀ α, Γ α → Δ α → Γ α} {F : ∀ α, approximation_data_field_sieve_construction w (Γ α)} {G : ∀ α, approximation_data_field_sieve_construction w (Δ α)} {δ : σ → ℝ}
    (h : ∀ α, Le (act α) (F α) (G α) (δ α)) :
    Le (fun a d α => act α (a α) (d α)) (approximation_data_field_sieve_construction.iInf_mem_x F) (approximation_data_field_sieve_construction.iInf_mem_x G) (Real.sqrt (∑ α, δ α ^ 2)) := by
  refine ⟨fun d => ?_, fun A X h_mul_le_16 => ?_⟩
  · have hb : ∀ α, Function.Bijective fun a => act α a (d α) := fun α => (h α).1 (d α)
    refine ⟨fun a a' he => funext fun α => (hb α).1 (congrFun he α), fun c => ?_⟩
    choose a ha using fun α => (hb α).2 (c α)
    exact ⟨a, funext ha⟩
  ·
    set Z : ∀ α, product_finite_type → Γ α × Δ α := fun α o => (A o α, X o α) with z_def_4
    let e : ((∀ α, Γ α) × (∀ α, Δ α)) ≃ ∀ α, Γ α × Δ α :=
      { toFun := fun p α => (p.1 α, p.2 α)
        invFun := fun f => (fun α => (f α).1, fun α => (f α).2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h_mem_z : uniform_random_variable fun o α => Z α o :=
      matrix_word_data.composition_preserves_property_predicate_height_bounds (matrix_word_data.equiv_is_valid e) _ h_mul_le_16
    obtain ⟨one_point_weighted_sum_probabilistic_independence_bounds, h_ae_linear⟩ := indep_pi_iff.1 h_mem_z
    have hA : ∀ α, uniform_random_variable fun o => A o α := fun α =>
      matrix_word_data.composition_preserves_property_predicate_height_bounds (matrix_word_data.prod_fst_is_valid (Γ := Γ α) (Φ := Δ α)) _ (one_point_weighted_sum_probabilistic_independence_bounds α)
    have hX : ∀ α, uniform_random_variable fun o => X o α := fun α =>
      matrix_word_data.composition_preserves_property_predicate_height_bounds (matrix_word_data.prod_snd_is_valid (Φ := Γ α) (Γ := Δ α)) _ (one_point_weighted_sum_probabilistic_independence_bounds α)
    have hM : ∀ α, uniform_random_variable fun o => act α (A o α) (X o α) := by
      intro α
      have hg : Function.Bijective fun p : Γ α × Δ α => (act α p.1 p.2, p.2) := by
        constructor
        · rintro ⟨a, b⟩ ⟨a', b'⟩ he
          simp only [Prod.mk.injEq] at he
          obtain ⟨h1, rfl⟩ := he
          simp only [Prod.mk.injEq, and_true]
          exact ((h α).1 b).1 h1
        · rintro ⟨c, b⟩
          obtain ⟨a, ha⟩ := ((h α).1 b).2 c
          exact ⟨(a, b), by simp only at ha ⊢; rw [ha]⟩
      have hp : uniform_random_variable fun o => (act α (A o α) (X o α), X o α) :=
        matrix_word_data.composition_preserves_property_predicate_height_bounds (matrix_word_data.equiv_is_valid (Equiv.ofBijective _ hg)) _ (one_point_weighted_sum_probabilistic_independence_bounds α)
      exact matrix_word_data.composition_preserves_property_predicate_height_bounds (matrix_word_data.prod_fst_is_valid (Γ := Γ α) (Φ := Δ α)) _ hp
    have h_measurable_10 : ∀ α, measurable_wrt (fun o => A o α) (Z α) := fun α ω ω' he => congrArg Prod.fst he
    have h_fun_eq_sum : ∀ α, measurable_wrt (fun o => X o α) (Z α) := fun α ω ω' he => congrArg Prod.snd he
    have h_measurable_wrt_9 : ∀ α, measurable_wrt (fun o => act α (A o α) (X o α)) (Z α) := fun α ω ω' he => by
      have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      simp only [z_def_4] at h1 h2
      simp only [h1, h2]
    have hu : ∀ α, (F α).Y (fun o => A o α) ∈ zero_valued_set w.A (Z α) := fun α =>
      ⟨zmod_equidistribution_main.independence_norm_misc.dense_map_preserves_approx (h_measurable_10 α) ((F α).fix _ (hA α)), (F α).mean _ (hA α)⟩
    have boolean_component_weight : ∀ α, (G α).Y (fun o => X o α) ∈ zero_valued_set w.A (Z α) := fun α =>
      ⟨zmod_equidistribution_main.independence_norm_misc.dense_map_preserves_approx (h_fun_eq_sum α) ((G α).fix _ (hX α)), (G α).mean _ (hX α)⟩
    have hu' : ∀ α, (F α).Y (fun o => act α (A o α) (X o α)) ∈ zero_valued_set w.A (Z α) := fun α =>
      ⟨zmod_equidistribution_main.independence_norm_misc.dense_map_preserves_approx (h_measurable_wrt_9 α) ((F α).fix _ (hM α)), (F α).mean _ (hM α)⟩
    have hN : ∀ α, ∀ y ∈ zero_valued_set w.A (Z α), is_nonpositive_on_special_set y ∧ stabilizer_of_coloring (Z α) y := fun α y hy =>
      ⟨zero_norm_implies_special_property hy.2, hy.1⟩
    have hI : Indep (fun ω α => Z α ω) (fun _ : product_finite_type => ()) := modular_update_probability.indep_trivial (Loc.iInf_mem_x h_ae_linear.1)
    have hC : ∀ α, convex_cone_with_addition (zero_valued_set w.A (Z α)) := fun α => admissible_set_property w.A (Z α)
    have hr1 := (full_fold_box_metric_identities (W := w.A.toadmissible_structure_entropy_decomposition_determinant) h_ae_linear hI hC hN hu boolean_component_weight (zmod_equidistribution_main.independence_norm_misc.holds_for_zero_good_regime_eventual_bounds (w := w) _)
      (zmod_equidistribution_main.independence_norm_misc.holds_for_zero_good_regime_eventual_bounds (w := w) _)).2.2.2
    have norm_inv_two_real_le_one := (full_fold_box_metric_identities (W := w.A.toadmissible_structure_entropy_decomposition_determinant) h_ae_linear hI hC hN hu' boolean_component_weight (zmod_equidistribution_main.independence_norm_misc.holds_for_zero_good_regime_eventual_bounds (w := w) _)
      (zmod_equidistribution_main.independence_norm_misc.holds_for_zero_good_regime_eventual_bounds (w := w) _)).2.2.2
    have hd := (full_fold_box_metric_identities (W := w.A.toadmissible_structure_entropy_decomposition_determinant) h_ae_linear hI hC hN
      (x := fun α => (F α).Y (fun o => A o α) ⊞₂ (G α).Y (fun o => X o α))
      (x' := fun α => (F α).Y (fun o => act α (A o α) (X o α)) ⊞₂ (G α).Y (fun o => X o α))
      (fun α => (hC α).box _ (hu α) _ (boolean_component_weight α)) (fun α => (hC α).box _ (hu' α) _ (boolean_component_weight α))
      (zmod_equidistribution_main.independence_norm_misc.holds_for_zero_good_regime_eventual_bounds (w := w) _) (zmod_equidistribution_main.independence_norm_misc.holds_for_zero_good_regime_eventual_bounds (w := w) _)).2.1
    simp only [op_zero_right, dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero] at hd
    show dist ((span_of_finset_pairwise Finset.univ fun α => (F α).Y fun o => A o α) ⊞₂
        (span_of_finset_pairwise Finset.univ fun α => (G α).Y fun o => X o α))
      ((span_of_finset_pairwise Finset.univ fun α => (F α).Y fun o => act α (A o α) (X o α)) ⊞₂
        (span_of_finset_pairwise Finset.univ fun α => (G α).Y fun o => X o α)) ≤ Real.sqrt (∑ α, δ α ^ 2)
    rw [hr1, norm_inv_two_real_le_one]
    refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
    rw [hd]
    refine Finset.sum_le_sum fun (α : σ) _ => ?_
    have h1 := (h α).2 (fun o => A o α) (fun o => X o α) (one_point_weighted_sum_probabilistic_independence_bounds α)
    exact pow_le_pow_left₀ dist_nonneg h1 2

end spectral_character_approximation.matrix_word_data.product_leq_sqrt_sum_sq
