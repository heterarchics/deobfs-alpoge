module

public import Proofs.weighted_valuation_lipschitz

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions

open normed_smul_metric_space
namespace ramification_data_hahn_series_order_ramification
variable {R : ultrafilter_growth_data} (S : ramification_data_hahn_series_order_ramification R)
def X : Type := S.admissible_growth
instance : normed_lattice_class S.X := normed_lattice_class.subtype_boxed_semimodule S.admissible_growth S.zero_in_unbounded S.unbounded_set_smul_closed S.pair_count_is_bounded
instance : MulAction ideal_saturation_main_theorems S.X where
  smul g x := ⟨S.limit_scalar_mult g x.1, S.unbounded_set_shift_closed g x.1 x.2⟩
  one_smul x := Subtype.ext (S.shift_by_one_is_identity x.1)
  mul_smul g h x := Subtype.ext (S.group_action_composition_witness_weighted_valuation g h x.1)
def D (x : S.X) : ℝ := S.scaled_metric x.1
def bounded_function_subalgebra (a : ℝ≥0) : Set S.X := {x | x.1 ∈ S.specialized_witness_weighted_valuation_3 a}
def is_unit_dilation (a : ℝ≥0) (x : S.X) : S.X := ⟨S.limit_2 a x.1, specialized_witness_weighted_valuation_3.chain_from_atTop_convergence (S.scaled_rep_in_bounded_set a x.1 x.2)⟩
def rep (x : S.X) : ℕ → S.A.M.F := x.2.1.choose
theorem rep_satisfies_homogeneous_polynomial_eval (x : S.X) : S.homogeneous_eval_membership_relation (S.rep x) x.1 := x.2.1.choose_spec
def valuation_compatibility_lattice_reduction_main (x : S.X) (w : ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.F) : Prop := reduction_data_structure_perturbed_var_map_bounds S.d R S.lam x.1 w
open Classical in
def K {σ : Type} [Fintype σ] (Z : σ → indexed_integer_family_abbrev) (a : σ × Fin R.n → ℝ≥0) : S.X :=
  if h : (∀ α i, Loc (Z α i)) ∧ ∃ x : S.X, ∃ E, R.zmod_equidistribution_main Z E ∧ S.valuation_compatibility_lattice_reduction_main x fun p => S.ζ p (E p) a then h.2.choose else 0
def triangular_map (x y z : S.A.M.F) : S.A.M.F := mackey_point_evaluation S.A.mass (projective_three_points ℚ) ![x, y, z] (0, 1)
def box_kernel_intersection (x y z : S.X) : ℝ := ultrafilter_limit_ennreal R.U fun i => normed_smul_metric_space.norm_from_origin (S.triangular_map (S.rep x i) (S.rep y i) (S.rep z i)) / S.lam i
def pair_interaction_sum (v : ℕ → ℕ) (y z : S.X) : ℝ :=
  ultrafilter_limit_ennreal R.U fun i => S.A.modified_energy_functional (v i) (S.rep y i) (S.rep z i) / ((S.lam i : ℝ) ^ 2 * R.J i)

structure embedding_data_witness_weighted_valuation_2 : Type 1 where
  B : Type
  [power_bound_formula : MetricSpace B]
  [tower_height_base : katet_metric_space B]
  [mem_bot_filter : MulAction ideal_saturation_main_theorems B]
  [identity_in_set : IsIsometricSMul ideal_saturation_main_theorems B]
  ν : S.X → B
  eval_right_branch : S.X → B → ℝ
attribute [instance] embedding_data_witness_weighted_valuation_2.power_bound_formula embedding_data_witness_weighted_valuation_2.tower_height_base embedding_data_witness_weighted_valuation_2.mem_bot_filter embedding_data_witness_weighted_valuation_2.identity_in_set
variable {S}
structure embedding_data_witness_weighted_valuation_2.entropy_admissibility (v : S.embedding_data_witness_weighted_valuation_2) : Prop where
  nu_equivariant : ∀ (g : ideal_saturation_main_theorems) x, v.ν (g • x) = g • v.ν x
  lipschitz_2 : ∀ x y, dist (v.ν x) (v.ν y) ≤ dist x y
  dist_eq_norm_origin : ∀ x, dist (v.ν x) (v.ν 0) = norm_from_origin x
  b_is_additive : ∀ x, katet_metric_space.midpoint_convex_function (v.eval_right_branch x)
  b_at_zero_is_zero_restricted_product_l2_action : ∀ x, v.eval_right_branch x (v.ν 0) = 0
  b_scalar_linearity : ∀ (t : ℝ≥0) x p, v.eval_right_branch (t • x) p = t * v.eval_right_branch x p
  h_b_invariant : ∀ (g : ideal_saturation_main_theorems) x p, v.eval_right_branch (g • x) (g • p) = v.eval_right_branch x p
  bilinear_form_difference_bound_restricted_product_l2_action : ∀ x y p q, (v.eval_right_branch x p - v.eval_right_branch y p) - (v.eval_right_branch x q - v.eval_right_branch y q) ≤ dist x y * dist p q
  inner_product_inequality : ∀ x z, inner_product_form x z ≤ v.eval_right_branch x (v.ν z)
  dist_sq_bound : ∀ x p, dist p (v.ν x) ^ 2 ≤ dist p (v.ν 0) ^ 2 + norm_from_origin x ^ 2 - 2 * v.eval_right_branch x p
variable (S)
def support_function_set (m : ℕ) : Finset Nat.Primes := (m.primeFactors.subtype Nat.Prime :)
abbrev complex_points_of_subalgebra := ℕ → ∀ ℓ, S.A.X ℓ
def weighted_distance_sum_witness_weighted_valuation (u : ℕ → ℕ) (n n' : S.complex_points_of_subalgebra) (i : ℕ) : ℝ :=
  (∑ ℓ ∈ support_function_set (u i), Real.log ℓ / (u i).factorization ℓ * dist (n i ℓ) (n' i ℓ) ^ 2) /
    (Real.log (u i) * (S.lam i : ℝ) ^ 2)
def admissible_sequence (u : ℕ → ℕ) (n : S.complex_points_of_subalgebra) : Prop :=
  (∀ i ℓ, (S.A.pl ℓ).atom_2 (n i ℓ) = 0) ∧ ∃ C, ∀ᶠ i in (R.U : Filter ℕ), S.weighted_distance_sum_witness_weighted_valuation u n (fun _ _ => chain_of_boxes.o) i ≤ C
variable {S}
structure convergence_structure (u : ℕ → ℕ) (v : S.embedding_data_witness_weighted_valuation_2) (pt : S.complex_points_of_subalgebra → v.B) : Prop where
  surj : ∀ p, ∃ n, S.admissible_sequence u n ∧ pt n = p
  embed_pair_l2_distance : ∀ n n', S.admissible_sequence u n → S.admissible_sequence u n' →
    Tendsto (S.weighted_distance_sum_witness_weighted_valuation u n n') (R.U : Filter ℕ) (𝓝 (dist (pt n) (pt n') ^ 2))
  m_smul_in_image : ∀ (g : ideal_saturation_main_theorems) n, S.admissible_sequence u n → S.admissible_sequence u (fun i ℓ => g i • n i ℓ) ∧ g • pt n = pt fun i ℓ => g i • n i ℓ
  homogeneous_eval_relation : ∀ (x : S.X) y, S.homogeneous_eval_membership_relation y x.1 →
    S.admissible_sequence u (fun i ℓ => (S.A.pl ℓ).scale_selection (((u i).factorization ℓ : ℝ≥0) • y i)) ∧
    v.ν x = pt fun i ℓ => (S.A.pl ℓ).scale_selection (((u i).factorization ℓ : ℝ≥0) • y i)
  tendsto_condition : ∀ (x : S.X) y n, S.homogeneous_eval_membership_relation y x.1 → S.admissible_sequence u n → Tendsto (fun i =>
    (∑ ℓ ∈ support_function_set (u i), Real.log ℓ * (S.A.pl ℓ).b (y i) (n i ℓ)) / (Real.log (u i) * (S.lam i : ℝ) ^ 2))
    (R.U : Filter ℕ) (𝓝 (v.eval_right_branch x (pt n)))
structure subadditivity_structure (u : ℕ → ℕ) (v : S.embedding_data_witness_weighted_valuation_2) : Prop where
  cross_entropy_sum : ∀ (x z : S.X) y y' (ρ ρ' : ℕ → ℕ) (c : ℝ) (t : ℕ → ℚ) (ξ : ℝ≥0), S.homogeneous_eval_membership_relation y x.1 → S.homogeneous_eval_membership_relation y' z.1 →
    (∀ᶠ i in (R.U : Filter ℕ), matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y i) (ρ i) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y' i) (ρ' i) ∧ (ρ i : ℝ) ≤ c * S.lam i ∧
      (ρ' i : ℝ) ≤ c * S.lam i ∧ 1 ≤ |t i|) →
    Tendsto (fun i => Real.log |(t i : ℝ)| / Real.log (u i)) (R.U : Filter ℕ) (𝓝 ξ) →
    Tendsto (fun i => S.d.cross_entropy_sum (y i) (y' i) (ρ i) (ρ' i) (t i) / ((S.lam i : ℝ) ^ 2 * Real.log (u i)))
      (R.U : Filter ℕ) (𝓝 (v.eval_right_branch x (v.ν (ξ • z))))
  col : ∀ (x z : S.X) y y' (c : ℕ) (e : ℝ), S.homogeneous_eval_membership_relation y x.1 → S.homogeneous_eval_membership_relation y' z.1 →
    (∀ᶠ i in (R.U : Filter ℕ), matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y i) (c * S.lam i) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y' i) (c * S.lam i) ∧
      S.d.joint_deficiency (y i) (y' i) ≤ e * ((S.lam i : ℝ) ^ 2 * Real.log (u i))) →
    ∀ n, v.eval_right_branch x n + v.eval_right_branch z n - e ≤ v.eval_right_branch (x ⊞ z) n
end ramification_data_hahn_series_order_ramification

end entropy_decomposition_determinant.measure_minkowski_constructions
