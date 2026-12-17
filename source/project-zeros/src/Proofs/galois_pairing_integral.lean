module
public import Proofs.galois_action_properties
public import Proofs.lattice_eval_orthogonal
public import Proofs.step_integral_minimizer
public import Proofs.step_function_threshold
public import Proofs.lattice_step_integrals

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
open MeasureTheory

namespace additive_combinatorics_sieve.Field.galois_sum_pairing_approximation.integral_linearity_step_range
open entropy_decomposition_determinant normed_smul_metric_space valued_lattice valued_complete_lattice

variable {Λ : Type*} [valued_complete_lattice Λ]

theorem finset_sum_integral_linearity {ι : Type*} (s : Finset ι) (f : ι → Λ → ℝ) (h0 : ∀ i, f i ⊥ = 0)
    {x : step_function_structure_entropy_decomposition_determinant Λ} (hx : (Set.range x.step).Finite) :
    step_function_structure_entropy_decomposition_determinant.degree_integral_orthogonal_pair_lattice_steps (fun S => ∑ i ∈ s, f i S) x = ∑ i ∈ s, step_function_structure_entropy_decomposition_determinant.degree_integral_orthogonal_pair_lattice_steps (f i) x := by
  have sum_abs_nonneg : (fun S => ∑ i ∈ s, f i S) ⊥ = 0 := by simp [h0]
  rw [step_integral_minimizer.eq_integral (step_integral_minimizer.integrable_finite_range sum_abs_nonneg hx),
    Finset.sum_congr rfl fun i _ => step_integral_minimizer.eq_integral (step_integral_minimizer.integrable_finite_range (h0 i) hx),
    ← integral_finset_sum s fun i _ => step_integral_minimizer.integrable_finite_range (h0 i) hx]
  congr 1
  funext a
  split_ifs <;> simp [Finset.sum_sub_distrib]

theorem integral_congr_on_step_range {f g : Λ → ℝ} {x : step_function_structure_entropy_decomposition_determinant Λ} (hs : ∀ a, f (x.step a) = g (x.step a)) (ht : f ⊤ = g ⊤) :
    step_function_structure_entropy_decomposition_determinant.degree_integral_orthogonal_pair_lattice_steps f x = step_function_structure_entropy_decomposition_determinant.degree_integral_orthogonal_pair_lattice_steps g x := by
  unfold step_function_structure_entropy_decomposition_determinant.degree_integral_orthogonal_pair_lattice_steps
  simp only [hs, ht]

theorem integral_of_val_equals_value (x : step_function_structure_entropy_decomposition_determinant Λ) : step_function_structure_entropy_decomposition_determinant.degree_integral_orthogonal_pair_lattice_steps (fun S => val S) x = x.step_mean := by
  have h := step_function_structure_entropy_decomposition_determinant.eval_as_sup_over_principal_ideals x (step_function_structure_entropy_decomposition_determinant.of_submodule ⊤)
  simp only [step_function_structure_entropy_decomposition_determinant.pairing_of_L_eq_inf_val, inf_top_eq] at h
  rw [← h, inner_symm_normed_cone_structure, step_function_structure_entropy_decomposition_determinant.eval_top_equals_norm]

end additive_combinatorics_sieve.Field.galois_sum_pairing_approximation.integral_linearity_step_range

namespace additive_combinatorics_sieve.Field.galois_sum_pairing_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field valued_lattice valued_complete_lattice

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem galois_action_on_eval_commutes (f : h.W.M.Sub Unit → ℝ) (σ : L ≃ₐ[ℚ] L) (u : h.W.M.F) :
    step_function_structure_entropy_decomposition_determinant.degree_integral_orthogonal_pair_lattice_steps f (h.galois_action_on_W σ u) = step_function_structure_entropy_decomposition_determinant.degree_integral_orthogonal_pair_lattice_steps (fun T => f (h.gal_action_on_points σ Unit T)) u := by
  unfold step_function_structure_entropy_decomposition_determinant.degree_integral_orthogonal_pair_lattice_steps Ext.galois_action_on_W
  simp only [step_function_structure_entropy_decomposition_determinant.map_step_eq_apply, OrderHom.coe_mk, h.galois_action_preserves_top σ]
  rfl

theorem galois_twist_of_bot_is_zero (σ : L ≃ₐ[ℚ] L) (S : h.W.M.Sub Unit) : val (h.gal_action_on_points σ Unit ⊥ ⊓ S) = 0 := by
  refine le_antisymm ((val_monotone_orthogonal_pair_lattice_steps_3 inf_le_left).trans ?_) (val_nonneg_orthogonal_pair_lattice_steps_3 _)
  rw [finite_strict_complete_distance.val_unfold, h.galois_submodule_action_dim_preserved, ← finite_strict_complete_distance.val_unfold, val_bot]

theorem galois_sum_pairing_identity
    (h_nonzero_points_sum : ∀ (I J : Finset pair_index_type_entropy_decomposition_determinant), Disjoint I J → ∀ (S T : h.W.M.Sub Unit),
      matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set path_x.is_admissible_path_admissible_path_inner_product h.W.F I) Unit S → matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set path_x.is_admissible_path_admissible_path_inner_product h.W.F J) Unit T →
      ∑ᶠ σ : L ≃ₐ[ℚ] L, finite_strict_complete_distance.is_pow_of_succ (S ⊓ h.gal_action_on_points σ Unit T) = Fintype.card h.D * finite_strict_complete_distance.is_pow_of_succ S * finite_strict_complete_distance.is_pow_of_succ T)
    (I J : Finset pair_index_type_entropy_decomposition_determinant) (hIJ : Disjoint I J) (y u : h.W.M.F) (hy : h.finite_step_range_condition y) (hu : h.finite_step_range_condition u)
    (hyI : ∀ a, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set path_x.is_admissible_path_admissible_path_inner_product h.W.F I) Unit (y.step a))
    (u_in_recurrence : ∀ a, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set path_x.is_admissible_path_admissible_path_inner_product h.W.F J) Unit (u.step a)) :
    ∑ᶠ σ : L ≃ₐ[ℚ] L, inner_product_form y (h.galois_action_on_W σ u) = Fintype.card h.D * y.step_mean * u.step_mean := by
  classical
  haveI : Fintype (L ≃ₐ[ℚ] L) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  obtain ⟨a0, ha0⟩ := decay_step_function.step_eventually_top hy.1
  obtain ⟨index_three, corollary_Q⟩ := decay_step_function.step_eventually_top hu.1
  have t_ideal_is_top : matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set path_x.is_admissible_path_admissible_path_inner_product h.W.F I) Unit ⊤ := ha0 ▸ hyI a0
  have h_ideal_eq : matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set path_x.is_admissible_path_admissible_path_inner_product h.W.F J) Unit ⊤ := corollary_Q ▸ u_in_recurrence index_three
  have hst : ∀ S T, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set path_x.is_admissible_path_admissible_path_inner_product h.W.F I) Unit S → matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set path_x.is_admissible_path_admissible_path_inner_product h.W.F J) Unit T →
      ∑ σ, val (h.gal_action_on_points σ Unit T ⊓ S) = Fintype.card h.D * val S * val T := by
    intro S T hS hT
    rw [Finset.sum_congr rfl fun σ _ => by rw [inf_comm, finite_strict_complete_distance.val_unfold], ← finsum_eq_sum_of_fintype,
      finite_strict_complete_distance.val_unfold, finite_strict_complete_distance.val_unfold]
    exact h_nonzero_points_sum I J hIJ S T hS hT
  have inner : ∀ S, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set path_x.is_admissible_path_admissible_path_inner_product h.W.F I) Unit S →
      ∑ σ, step_function_structure_entropy_decomposition_determinant.degree_integral_orthogonal_pair_lattice_steps (fun T => val (h.gal_action_on_points σ Unit T ⊓ S)) u = Fintype.card h.D * val S * u.step_mean := by
    intro S hS
    have key := integral_linearity_step_range.finset_sum_integral_linearity Finset.univ (fun σ T => val (h.gal_action_on_points σ Unit T ⊓ S))
      (fun σ => galois_twist_of_bot_is_zero h σ S) hu.1
    beta_reduce at key
    rw [← key, integral_linearity_step_range.integral_congr_on_step_range (g := fun T => (Fintype.card h.D * val S) * val T)
      (fun a => hst S _ hS (u_in_recurrence a)) (hst S ⊤ hS h_ideal_eq), step_function_structure_entropy_decomposition_determinant.scalar_multiplication_orthogonal_pair_lattice_steps, integral_linearity_step_range.integral_of_val_equals_value]
  have hip : ∀ σ S, inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule S) (h.galois_action_on_W σ u) = step_function_structure_entropy_decomposition_determinant.degree_integral_orthogonal_pair_lattice_steps (fun T => val (h.gal_action_on_points σ Unit T ⊓ S)) u := by
    intro σ S
    rw [inner_symm_normed_cone_structure, step_function_structure_entropy_decomposition_determinant.eval_as_sup_over_principal_ideals, galois_action_on_eval_commutes]
    simp only [step_function_structure_entropy_decomposition_determinant.pairing_of_L_eq_inf_val]
  have g_at_base : ∀ σ, step_function_structure_entropy_decomposition_determinant.degree_integral_orthogonal_pair_lattice_steps (fun T => val (h.gal_action_on_points σ Unit T ⊓ (⊥ : h.W.M.Sub Unit))) u = 0 := by
    intro σ
    simp [step_function_structure_entropy_decomposition_determinant.degree_integral_orthogonal_pair_lattice_steps, val_bot]
  rw [Finset.sum_congr rfl fun σ _ => step_function_structure_entropy_decomposition_determinant.eval_as_sup_over_principal_ideals y (h.galois_action_on_W σ u)]
  simp_rw [hip]
  have key := integral_linearity_step_range.finset_sum_integral_linearity Finset.univ
    (fun σ S => step_function_structure_entropy_decomposition_determinant.degree_integral_orthogonal_pair_lattice_steps (fun T => val (h.gal_action_on_points σ Unit T ⊓ S)) u) g_at_base hy.1
  beta_reduce at key
  rw [← key, integral_linearity_step_range.integral_congr_on_step_range (g := fun S => (Fintype.card h.D * u.step_mean) * val S)
    (fun a => by rw [inner _ (hyI a)]; ring) (by rw [inner _ t_ideal_is_top]; ring),
    step_function_structure_entropy_decomposition_determinant.scalar_multiplication_orthogonal_pair_lattice_steps, integral_linearity_step_range.integral_of_val_equals_value]
  ring

end additive_combinatorics_sieve.Field.galois_sum_pairing_approximation
