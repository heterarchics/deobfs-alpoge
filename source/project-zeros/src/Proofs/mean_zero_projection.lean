module
public import Proofs.shear_matrix_equidistribution
public import Proofs.zmod_sieve_equidistribution
import Proofs.tower_transform_y_functional
import Proofs.projection_norm_lipschitz
import Proofs.convolution_measurable_entropy
import Proofs.joint_measure_shifts
import Proofs.uniform_random_var_equiv

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.pairing_pattern_structure.cross_modular_distance.distance_entropy_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {to_onnf_abbrev : Parameters} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

def mean_zero_fixed_point_construction {Γ : Type} [Fintype Γ] {V : product_finite_type → Γ} (hV : uniform_random_variable V) {u : w.A.M.F} (hu : stabilizer_of_coloring V u)
    (hm : u.step_mean = 0) : approximation_data_field_sieve_construction w Γ where
  Y := transport_y_along_coloring V u
  eqv := (section_action_is_equiv_and_identity hV hu).1
  mean := fun E hE => by
    obtain ⟨g, rfl⟩ := uniform_random_variable.conj hV hE
    rw [section_action_gives_group_action hu g, (group_action_preserves_components (W := w.A.toadmissible_structure_entropy_decomposition_determinant) g u).2]
    exact hm
  fix := fun E hE => (section_action_is_equiv_and_identity hV hu).1.span_implies hE

theorem dist_minimizer_inequality {u s v : w.A.M.F}
    (h : ∀ t : ℝ≥0, 0 < t → dist s (t • v) ≤ dist u (t • v)) : inner_product_form u v ≤ inner_product_form s v := by
  by_contra hlt
  push_neg at hlt
  set d := inner_product_form u v - inner_product_form s v with hd
  have moller_character_formula : 0 < d := by rw [hd]; linarith
  set t : ℝ≥0 := ⟨(norm_from_origin u ^ 2 + 1) / (2 * d), div_nonneg (by positivity) (by linarith)⟩ with ht
  have h_t_pos : (0 : ℝ) < t := by simp only [ht, NNReal.coe_mk]; exact div_pos (by positivity) (by linarith)
  have h1 := h t (by exact_mod_cast h_t_pos)
  have h2 : dist s (t • v) ^ 2 ≤ dist u (t • v) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg h1 2
  rw [normed_smul_metric_space.dist_sq_expansion_normed_cone_structure, normed_smul_metric_space.dist_sq_expansion_normed_cone_structure, normed_smul_metric_space.inner_smul_right_normed_cone_structure, normed_smul_metric_space.inner_smul_right_normed_cone_structure] at h2
  have h3 : (t : ℝ) * (2 * d) = norm_from_origin u ^ 2 + 1 := by
    show (norm_from_origin u ^ 2 + 1) / (2 * d) * (2 * d) = _
    exact div_mul_cancel₀ _ (mul_pos two_pos moller_character_formula).ne'
  have h4 : 0 ≤ norm_from_origin s ^ 2 := sq_nonneg _
  nlinarith

theorem approximate_projection_bound {Z : product_finite_type → ZMod q} {X' : product_finite_type → ZMod q'} (h_subset_4 : uniform_random_variable fun o => (Z o, X' o))
    {y₀ : approximation_data_field_sieve_construction w (ZMod q × ZMod q')} {y : approximation_data_field_sieve_construction w (ZMod q)} {default_sup_element : w.A.M.F} {ε ε' δ : ℝ}
    (hmid : dist ((single_step 2 Prod.fst Prod.snd y₀).Y fun o => (Z o, X' o)) default_sup_element ≤ ε)
    (hy : ∀ v : w.A.M.F, stabilizer_of_coloring Z v → v.step_mean = 0 → inner_product_form default_sup_element v ≤ inner_product_form (y.Y Z) v + ε' * norm_from_origin v)
    (hxl : norm_from_origin (y.Y Z) ^ 2 - δ ≤ inner_product_form (y₀.Y fun o => (Z o, X' o)) (y.Y Z)) :
    dist (preserves_truncation Z (y₀.Y fun o => (Z o, X' o))) (y.Y Z) ^ 2 ≤
      (ε + ε') * norm_from_origin (preserves_truncation Z (y₀.Y fun o => (Z o, X' o))) + δ := by
  set V : product_finite_type → ZMod q × ZMod q' := fun o => (Z o, X' o) with h_eval_2
  have hV : uniform_random_variable V := h_subset_4
  have hp3 := indep_pair_iff_probabilistic_independence_bounds_3.mp (show uniform_random_variable (shifted_pair Z X') from h_subset_4)
  have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z := hp3.1
  have hI : Indep Z X' := hp3.2.2
  set x := y₀.Y V with h_x_def
  set m := preserves_truncation Z x with h_m_def
  set l := y.Y Z with h_l_eq
  have hx0 : x.step_mean = 0 := y₀.mean V hV
  have hp := projection_properties_probabilistic_independence_bounds_3 (fixed_set_of_cocycle_nonempty_closed Z).1 (fixed_set_of_cocycle_nonempty_closed Z).2 x
  have witt_map_eq : stabilizer_of_coloring Z m := hp.1
  have hm0 : m.step_mean = 0 := field_lifting_and_implicit_function.zero_component_preserved (W := w.A.toadmissible_structure_entropy_decomposition_determinant) Z hx0
  have h_l_ne_zero_2 : stabilizer_of_coloring Z l := y.fix Z one_point_weighted_sum_probabilistic_independence_bounds
  have hxm : inner_product_form x m = norm_from_origin m ^ 2 := hp.2.1
  have h_inner_le_2 : inner_product_form x l ≤ inner_product_form m l := hp.2.2.1 l h_l_ne_zero_2
  have h_support_subset_3 : stabilizer_of_coloring V m := witt_map_eq.mono (fun ω ω' e => congrArg Prod.fst e)
  have htV : ∀ t : ℝ≥0, stabilizer_of_coloring V (t • m) := fun t => (fixed_set_of_cocycle_nonempty_closed V).1.smul t _ h_support_subset_3
  have htm : ∀ t : ℝ≥0, (t • m).step_mean = 0 := fun t => by rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, hm0, mul_zero]
  have hinj : Function.Injective fun a : ZMod q × ZMod q' => (a.1, a.2) := fun a b e => by
    simpa using e
  have h_stabilizes_eventually : ∀ t : ℝ≥0, (mean_zero_fixed_point_construction hV (htV t) (htm t)).Y V = t • m := fun t =>
    (section_action_is_equiv_and_identity hV (htV t)).2
  have h_single_step : ∀ t : ℝ≥0, (single_step 2 Prod.fst Prod.snd (mean_zero_fixed_point_construction hV (htV t) (htm t))).Y V = t • m := by
    intro t
    refine (transform_Y_invariant_under_indep_decomp 2 hinj (mean_zero_fixed_point_construction hV (htV t) (htm t)) V hV hI
      ((fixed_set_of_cocycle_nonempty_closed Z).1.smul t _ witt_map_eq) ((fixed_set_of_cocycle_nonempty_closed X').1.zero) (htm t) zero_mean_is_zero ?_).trans (h_stabilizes_eventually t)
    rw [h_stabilizes_eventually t, normed_smul_metric_space.op_zero_right]
  have h_rho_short : ∀ t : ℝ≥0, dist ((single_step 2 Prod.fst Prod.snd y₀).Y V) (t • m) ≤ dist x (t • m) := by
    intro t
    have key : dist ((single_step 2 Prod.fst Prod.snd y₀).Y V)
        ((single_step 2 Prod.fst Prod.snd (mean_zero_fixed_point_construction hV (htV t) (htm t))).Y V) ≤
        dist x ((mean_zero_fixed_point_construction hV (htV t) (htm t)).Y V) := by
      show dist (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant 2 ((perturbed_element_construction 2 Prod.snd (perturbed_element_construction 2 Prod.fst y₀)).Y V))
        (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant 2 ((perturbed_element_construction 2 Prod.snd (perturbed_element_construction 2 Prod.fst (mean_zero_fixed_point_construction hV (htV t) (htm t)))).Y V)) ≤ _
      refine (flow_is_contraction (((perturbed_element_construction 2 Prod.snd (perturbed_element_construction 2 Prod.fst y₀)).fix V hV).coloring_stabilizer_with_local_implies_exists_coloring_stabilizer hV.1)
        (((perturbed_element_construction 2 Prod.snd (perturbed_element_construction 2 Prod.fst (mean_zero_fixed_point_construction hV (htV t) (htm t)))).fix V hV).coloring_stabilizer_with_local_implies_exists_coloring_stabilizer hV.1) 2).trans ?_
      show dist ((x ⊞₂ _) ⊞₂ _) (((mean_zero_fixed_point_construction hV (htV t) (htm t)).Y V ⊞₂ _) ⊞₂ _) ≤ _
      refine (normed_smul_metric_space.op_lipschitz _ _ _ _).trans ?_
      rw [dist_self, add_zero]
      refine (normed_smul_metric_space.op_lipschitz _ _ _ _).trans ?_
      rw [dist_self, add_zero]
    rwa [h_single_step t, h_stabilizes_eventually t] at key
  have aeval_homogeneous_scaling_span_integrality_transcendence : inner_product_form x m ≤ inner_product_form ((single_step 2 Prod.fst Prod.snd y₀).Y V) m :=
    dist_minimizer_inequality (fun t _ => h_rho_short t)
  have hlip : inner_product_form m ((single_step 2 Prod.fst Prod.snd y₀).Y V) - inner_product_form m default_sup_element ≤
      norm_from_origin m * dist ((single_step 2 Prod.fst Prod.snd y₀).Y V) default_sup_element := normed_smul_metric_space.inner_lipschitz_in_second_arg _ _ _
  have h_abs_le_lower_2 : norm_from_origin m * dist ((single_step 2 Prod.fst Prod.snd y₀).Y V) default_sup_element ≤ norm_from_origin m * ε :=
    mul_le_mul_of_nonneg_left hmid (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 m)
  have is_step_fn : inner_product_form default_sup_element m ≤ inner_product_form l m + ε' * norm_from_origin m := hy m witt_map_eq hm0
  have hd := normed_smul_metric_space.dist_sq_expansion_normed_cone_structure m l
  rw [normed_smul_metric_space.inner_symm_normed_cone_structure m ((single_step 2 Prod.fst Prod.snd y₀).Y V), normed_smul_metric_space.inner_symm_normed_cone_structure m default_sup_element] at hlip
  rw [normed_smul_metric_space.inner_symm_normed_cone_structure l m] at is_step_fn
  nlinarith

end spectral_character_approximation.pairing_pattern_structure.cross_modular_distance.distance_entropy_approximation
