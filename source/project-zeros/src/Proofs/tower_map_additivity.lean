module

public import Proofs.shear_matrix_equidistribution
import Proofs.probabilistic_independence_bounds_5
import Proofs.convolution_measurable_entropy
import Proofs.probabilistic_independence_bounds_4
import Proofs.vojta_zmod_two_decomposition
import Proofs.projection_norm_lipschitz
import Proofs.equidistribution_independence
import Proofs.finset_sum_pair_ops
import Proofs.approximation_independence
import Proofs.projection_renaming_subgroup
import Proofs.convex_set_binary_op
import Proofs.independence_factorization
import Proofs.independent_rename_partition
import Proofs.independent_expectation_sum

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

namespace matrix_word_data

section Split

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

theorem tower_map_additivity (θ : ℝ≥0) (ξ : approximation_data_field_sieve_construction w Γ) (y : approximation_data_field_sieve_construction w Δ) (A : product_finite_type → Γ) (X : product_finite_type → Δ)
    (h : uniform_random_variable (shifted_pair A X)) :
    step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (ξ.Y A ⊞₂ y.Y X) =
      step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (ξ.Y A) ⊞₂ step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (y.Y X) := by
  have hA : uniform_random_variable A := h.fst_2
  have h_det_unit : uniform_random_variable X := h.snd
  have hb := flow_near_additivity_bound hA h.indep_2 (ξ.fix A hA) (y.fix X h_det_unit) θ (zero_implies_vanishing_under_hypothesis w.A.prod (ξ.mean A hA))
    (zero_implies_vanishing_under_hypothesis w.A.prod (scaled_tower_mean_zero_predicate_height_bounds θ ξ A hA))
  have hpr : proj_onto_set (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (y.Y X)) = 0 :=
    (zero_iff_projection_zero _).1 (zero_implies_vanishing_under_hypothesis w.A.prod (scaled_tower_mean_zero_predicate_height_bounds θ y X h_det_unit))
  rw [hpr, show norm_from_origin (0 : w.A.M.F) = 0 from dist_self 0, mul_zero] at hb
  have h2 := le_antisymm hb (sq_nonneg _)
  exact dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)

theorem product_tower_map_additivity {Γ₂ Δ₂ : Type} [Fintype Γ₂] [Fintype Δ₂] (ξ : approximation_data_field_sieve_construction w (Γ × Γ₂)) (y : approximation_data_field_sieve_construction w (Δ × Δ₂))
    (A₁ : product_finite_type → Γ) (A₂ : product_finite_type → Γ₂) (X₁ : product_finite_type → Δ) (X₂ : product_finite_type → Δ₂)
    (h : uniform_random_variable (shifted_pair (shifted_pair A₁ A₂) (shifted_pair X₁ X₂))) :
    preserves_truncation (shifted_pair A₁ X₁) (ξ.Y (shifted_pair A₁ A₂) ⊞₂ y.Y (shifted_pair X₁ X₂)) =
      preserves_truncation A₁ (ξ.Y (shifted_pair A₁ A₂)) ⊞₂ preserves_truncation X₁ (y.Y (shifted_pair X₁ X₂)) := by
  have hN := zero_implies_vanishing_under_hypothesis w.A.prod (ξ.mean _ h.fst_2)
  have hN₀ := zero_implies_vanishing_under_hypothesis w.A.prod (field_lifting_and_implicit_function.zero_component_preserved A₁ (ξ.mean _ h.fst_2))
  have hd := dist_bound_independent_pair_projection h.indep_2 (Z := A₁) (Z' := X₁) (fun ω ω' e => congrArg Prod.fst e)
    (fun ω ω' e => congrArg Prod.fst e) (ξ.fix _ h.fst_2) (y.fix _ h.snd) hN hN₀
  have hpr : proj_onto_set (preserves_truncation X₁ (y.Y (shifted_pair X₁ X₂))) = 0 :=
    (zero_iff_projection_zero _).1 (zero_implies_vanishing_under_hypothesis w.A.prod (field_lifting_and_implicit_function.zero_component_preserved X₁ (y.mean _ h.snd)))
  rw [hpr, show norm_from_origin (0 : w.A.M.F) = 0 from dist_self 0, mul_zero] at hd
  have h2 := le_antisymm hd (sq_nonneg _)
  exact dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)

theorem tower_map_unit_scalar (y : approximation_data_field_sieve_construction w Γ) (X : product_finite_type → Γ) (hX : uniform_random_variable X) :
    step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant 1 (y.Y X ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X) = y.Y X := by
  obtain ⟨B, hB⟩ := convex_finset_sum_and_digit_independence.exists_basis_x hX
  have hfy := y.fix X hX
  have in_tsch_eval : stabilizer_of_coloring X (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X) := W_Z_satisfies_predicate hX.1
  have hu : stabilizer_of_coloring X (y.Y X ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X) := (fixed_set_of_cocycle_nonempty_closed X).1.box _ hfy _ in_tsch_eval
  rw [eq_G_minus hB hu 1, ← partition_block.Is.top (W := w.A.toadmissible_structure_entropy_decomposition_determinant) hB]
  have base_result_concludes_main_package : B.top w.A.toadmissible_structure_entropy_decomposition_determinant ⊞₂ B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant = 0 := partition_block.top_relation B
  have hp : valid_params_probabilistic_independence_bounds (B.top w.A.toadmissible_structure_entropy_decomposition_determinant) (B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant) (y.Y X) :=
    modular_pair_constructions.top_apply_eq (modular_pair_constructions.is_implies_measurable hB hfy)
  have h1 := (valid_params_probabilistic_independence_bounds.scalar_multiple_compatibility base_result_concludes_main_package hp 0 1).2
  rw [zero_add, one_smul, one_smul, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, normed_smul_metric_space.op_zero_right] at h1
  rw [one_smul, h1]
  exact renaming_stabilizer_and_projections.projection_uniqueness (fixed_set_of_cocycle_nonempty_closed X).1 (fixed_set_of_cocycle_nonempty_closed X).2 hfy (fun v _ => le_rfl) (norm_sq_eq_sq_norm _).ge

theorem dist_independent_shift {X : product_finite_type → Γ} {W : product_finite_type → Δ} (hX : Loc X) (hW : Loc W) (h_ratio_le : Indep X W)
    {u u' p : w.A.M.F} (hu : stabilizer_of_coloring X u) (hu' : stabilizer_of_coloring X u') (hp : stabilizer_of_coloring W p) (hu0 : u.step_mean = 0)
    (h_eval_ne_zero_2 : u'.step_mean = 0) (hp0 : p.step_mean = 0) :
    dist (u ⊞₂ p) (u' ⊞₂ p) = dist u u' := by
  have hN := zero_implies_vanishing_under_hypothesis w.A.prod hu0
  have hN' := zero_implies_vanishing_under_hypothesis w.A.prod h_eval_ne_zero_2
  have big_ineq_result : is_nonpositive_on_special_set (u ⊞₂ u') := zero_implies_vanishing_under_hypothesis w.A.prod (by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, hu0, h_eval_ne_zero_2, add_zero])
  obtain ⟨hd, -, -⟩ := pythagorean_indep_families h_ratio_le hN hN' big_ineq_result hu hu' hp hp
  rw [dist_self] at hd
  have h2 : dist (u ⊞₂ p) (u' ⊞₂ p) ^ 2 = dist u u' ^ 2 := by rw [hd]; ring
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 h2

end Split

private theorem tower_map_zero {Θ : Type} [Fintype Θ] (θ : ℝ≥0) (X : product_finite_type → Θ) (hX : uniform_random_variable X) :
    step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (0 : w.A.M.F) = 0 := by
  have hm : (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (0 : w.A.M.F)).step_mean = 0 := scaled_tower_mean_zero_predicate_height_bounds θ (spectral_character_approximation.matrix_word_data.zero_2 : approximation_data_field_sieve_construction w Θ) X hX
  have hc : Loc (fun _ : product_finite_type => ()) := ⟨∅, fun _ _ _ => rfl⟩
  have hf : stabilizer_of_coloring (fun _ : product_finite_type => ()) (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (0 : w.A.M.F)) :=
    flow_preserves_measurability hc ((fixed_set_of_cocycle_nonempty_closed _).1.zero) θ
  have h1 : preserves_truncation (fun _ : product_finite_type => ()) (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (0 : w.A.M.F)) = step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ 0 :=
    renaming_stabilizer_and_projections.projection_uniqueness (fixed_set_of_cocycle_nonempty_closed _).1 (fixed_set_of_cocycle_nonempty_closed _).2 hf (fun v _ => le_rfl) (norm_sq_eq_sq_norm _).ge
  rw [barycenter_constant_eq_projection] at h1
  rw [← h1]
  exact (zero_iff_projection_zero _).1 (zero_implies_vanishing_under_hypothesis w.A.prod hm)

private theorem cone_independence {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    {X : product_finite_type → ∀ α, Γ α} (hX : uniform_random_variable X) {b : σ} {s : Finset σ} (hb : b ∉ s) :
    Indep (fun ω => X ω b) (fun ω (β : s) => X ω β) := by
  obtain ⟨g, I, hd, not_indep_x⟩ := mutually_independent.cardinality_injection_bound ((indep_pi_iff (E := fun α ω => X ω α)).1 hX).2
  have h1 : DependsOn (loc_action g (fun ω => X ω b)) (I b : Set pair_index_type_entropy_decomposition_determinant) := not_indep_x b
  have h2 : DependsOn (loc_action g (fun ω (β : s) => X ω β)) ((s.biUnion I : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) := by
    intro ω ω' h
    funext β
    exact not_indep_x β fun n hn => h n (by simp only [Finset.coe_biUnion, Set.mem_iUnion]; exact ⟨β, β.2, hn⟩)
  have hdisj : Disjoint (I b) (s.biUnion I) := by
    rw [Finset.disjoint_biUnion_right]
    intro β hβ
    exact hd fun e => hb (e ▸ hβ)
  have hi := (indep_of_disjoint_index_sets h1 h2 hdisj).loc_action g⁻¹
  rwa [← independent_family_measure.rename_mul, ← independent_family_measure.rename_mul, inv_mul_cancel] at hi

section Pi

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Φ : σ → Type} [∀ α, Fintype (Γ α)]
  [∀ α, Fintype (Φ α)]

theorem product_distribution_commutes (θ : ℝ≥0) (F : ∀ α, approximation_data_field_sieve_construction w (Γ α)) (X : product_finite_type → ∀ α, Γ α) (hX : uniform_random_variable X) :
    (scale_tower θ (approximation_data_field_sieve_construction.iInf_mem_x F)).Y X = (approximation_data_field_sieve_construction.iInf_mem_x fun α => scale_tower θ (F α)).Y X := by
  classical
  show step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (approximation_data_field_sieve_construction.max_of_equivariance_maps F X) = approximation_data_field_sieve_construction.max_of_equivariance_maps (fun α => scale_tower θ (F α)) X
  unfold approximation_data_field_sieve_construction.max_of_equivariance_maps
  set E : ∀ α, product_finite_type → Γ α := fun α o => X o α with hE
  have h_bound_100 := (indep_pi_iff (E := E)).1 hX
  set x : σ → w.A.M.F := fun α => (F α).Y (E α) with hx
  set x' : σ → w.A.M.F := fun α => step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (x α) with hx'
  show step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (span_of_finset_pairwise Finset.univ x) = span_of_finset_pairwise Finset.univ x'
  have hN : ∀ α, is_nonpositive_on_special_set (x α) ∧ stabilizer_of_coloring (E α) (x α) := fun α =>
    ⟨zero_implies_vanishing_under_hypothesis w.A.prod ((F α).mean _ (h_bound_100.1 α)), (F α).fix _ (h_bound_100.1 α)⟩
  have hN' : ∀ α, is_nonpositive_on_special_set (x' α) ∧ stabilizer_of_coloring (E α) (x' α) := fun α =>
    ⟨zero_implies_vanishing_under_hypothesis w.A.prod (scaled_tower_mean_zero_predicate_height_bounds θ (F α) _ (h_bound_100.1 α)), scaled_tower_fixpoint θ (F α) _ (h_bound_100.1 α)⟩
  obtain ⟨K, hK, term_llixxv, -⟩ := exists_normed_set_containing_family h_bound_100.2 hN
  obtain ⟨K', hK', h_convex_set_prop, convex_set_containing⟩ := exists_normed_set_containing_family h_bound_100.2 hN'
  have key : ∀ s : Finset σ, step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (span_of_finset_pairwise s x) = span_of_finset_pairwise s x' := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa [span_of_finset_pairwise] using tower_map_zero θ X hX
    | @insert b s hb ih =>
      rw [independent_sum_insert hK hb (fun i _ => term_llixxv i), independent_sum_insert hK' hb (fun i _ => h_convex_set_prop i)]
      have hind : Indep (fun ω => X ω b) (fun ω (β : s) => X ω β) := cone_independence hX hb
      have hfix : stabilizer_of_coloring (fun ω (β : s) => X ω β) (span_of_finset_pairwise s x) := by
        intro g hg
        rw [smul_finite_sum]
        exact modular_pair_constructions.finset_sum_congr_modular_pair_constructions fun β hβ =>
          ((hN β).2.mono (fun ω ω' e => congrFun e ⟨β, hβ⟩)) g hg
      have hb' := flow_near_additivity_bound (h_bound_100.1 b) hind (hN b).2 hfix θ (hN b).1 (hN' b).1
      have hpr : proj_onto_set (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (span_of_finset_pairwise s x)) = 0 := by
        rw [ih]
        exact (zero_iff_projection_zero _).1 (convex_set_containing _ ((sc_butterfly_convolution.convex_set_implies_midpoint_closed hK').span_of_finset_pairwise fun i _ => h_convex_set_prop i))
      rw [hpr, show norm_from_origin (0 : w.A.M.F) = 0 from dist_self 0, mul_zero] at hb'
      have h2 := le_antisymm hb' (sq_nonneg _)
      rw [dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2), ih]
  exact key Finset.univ

def pi_prod_distrib : (∀ α, Γ α) × (∀ α, Φ α) ≃ ∀ α, Γ α × Φ α := (Equiv.arrowProdEquivProdArrow _ _ _).symm

theorem push_product_commutes [∀ α, Nonempty (Φ α)] (F : ∀ α, approximation_data_field_sieve_construction w (Γ α × Φ α)) (X : product_finite_type → ∀ α, Γ α) (hX : uniform_random_variable X) :
    (push (preimage_2 pi_prod_distrib (equiv_is_valid pi_prod_distrib) (approximation_data_field_sieve_construction.iInf_mem_x F))).Y X = (approximation_data_field_sieve_construction.iInf_mem_x fun α => push (F α)).Y X := by
  classical
  obtain ⟨U, hU, hUX⟩ := exists_independent_rename (∀ α, Φ α) hX.1
  have h_x_le_u : uniform_random_variable (shifted_pair X U) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hX, hU, hUX.symm⟩
  have hV : uniform_random_variable fun ω α => (X ω α, U ω α) := composition_preserves_property_predicate_height_bounds (equiv_is_valid pi_prod_distrib) (shifted_pair X U) h_x_le_u
  have h_weakly_differentiable := (indep_pi_iff (E := fun α ω => (X ω α, U ω α))).1 hV
  rw [push_y_evaluates_component _ X U h_x_le_u]
  have hR : (approximation_data_field_sieve_construction.iInf_mem_x fun α => push (F α)).Y X =
      span_of_finset_pairwise Finset.univ fun α => preserves_truncation (fun o => X o α) ((F α).Y fun o => (X o α, U o α)) := by
    show span_of_finset_pairwise _ _ = _
    exact modular_pair_constructions.finset_sum_congr_modular_pair_constructions fun α _ => push_y_evaluates_component (F α) _ _ (h_weakly_differentiable.1 α)
  rw [hR]
  exact independence_expectation.expectation_of_sum_decomposes _ X U hV fun α => ⟨(F α).mean _ (h_weakly_differentiable.1 α), (F α).fix _ (h_weakly_differentiable.1 α)⟩

end Pi

end matrix_word_data

end spectral_character_approximation
