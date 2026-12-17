module

public import Proofs.pullback_convergence_properties
import Proofs.gaussian_measure_props
import Proofs.matrix_rank_step_function
import Proofs.polynomial_eval_construction
import Proofs.orthogonal_pair_step_limits

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.pullback_limit_convergence
open normed_smul_metric_space path_x valued_lattice

variable {I : Finset pair_index_type_entropy_decomposition_determinant} {x x' : path_x pair_index_type_entropy_decomposition_determinant}

theorem pull_of_constant_is_self (k : ℕ) : (zero_2 : path_x pair_index_type_entropy_decomposition_determinant).pull k = zero_2 := by
  funext t
  by_cases ht : t ≤ 0
  · simp only [pull, zero_2, F, ht, ite_true]
  · simp only [pull, zero_2, F, ht, ite_false, ite_self]
    rfl

theorem pull_preserves_cauchy_property (hx : x.shift_admissible_point) (k : ℕ) : (x.pull k).shift_admissible_point := let ⟨_, h⟩ := hx.1; (pull_preserves_properties_admissible_path_inner_product k hx h).1

theorem coupling_reflexive (h : x.is_valid_path I) : comparable_admissible_path_inner_product I x x :=
  ⟨h, h, fun s t => (le_total s t).imp (fun le => sup_le_sup_right (h.mono le) _)
    fun le => sup_le_sup_right (h.mono le) _⟩

theorem pull_norm_converges (hx : x.shift_admissible_point) : Tendsto (fun k => (x.pull k).norm) atTop (𝓝 x.norm) := by
  obtain ⟨I, h⟩ := hx.1
  have lim := (relation_tendsto_limit hx hx (coupling_reflexive h)).sqrt
  simpa only [← h.norm_sq_eq_inner_admissible_path_inner_product, fun k => (pull_preserves_properties_admissible_path_inner_product k hx h).2.norm_sq_eq_inner_admissible_path_inner_product.symm, Real.sqrt_sq (path_x.norm_nonneg_admissible_path_inner_product_2 _)] using lim

theorem matrix_measure_difference_bound {M : finite_strict_complete_distance.{0} ℚ} {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (U V : κ → M.Sub Unit) : |finite_strict_complete_distance.log_cubed_bound (weighted_sup_of_submodules v U) - finite_strict_complete_distance.log_cubed_bound (weighted_sup_of_submodules v V)| ≤ ∑ i, join_meet_val_diff (U i) (V i) := by
  have sup_icIci_family : ∀ U V : κ → M.Sub Unit, finite_strict_complete_distance.log_cubed_bound (weighted_sup_of_submodules v U) - finite_strict_complete_distance.log_cubed_bound (weighted_sup_of_submodules v V) ≤ ∑ i, join_meet_val_diff (U i) (V i) :=
    fun U V => (matrix_rank_step_function.total_rank_diff_le_sum_rel v U V).trans (Finset.sum_le_sum fun i _ => by
      rw [r_decomposition_identity]; exact le_add_of_nonneg_right (rel_nonneg_modular_lattice_metric_2 _ _))
  exact abs_sub_le_iff.2 ⟨sup_icIci_family U V, by simpa only [dist_comm_modular_lattice_metric_2] using sup_icIci_family V U⟩

variable (m : mass_distribution_structure_entropy_decomposition_determinant_3 Nat_index_type)

def limit_under_pullback (x : path_x pair_index_type_entropy_decomposition_determinant) : m.M.F := limUnder atTop fun k => m.F (x.pull k)

theorem pullback_limit_converges (hx : x.shift_admissible_point) : Tendsto (fun k => m.F (x.pull k)) atTop (𝓝 (limit_under_pullback m x)) :=
  haveI := step_function_structure_entropy_decomposition_determinant.is_adic_complete_span_p (L := m.M.Sub Unit)
  (m.functional_cauchy_sequence hx).tendsto_limUnder

theorem limit_of_constant_equals_value : limit_under_pullback m zero_2 = m.F zero_2 :=
  tendsto_nhds_unique (pullback_limit_converges m is_closed_entropy_decomposition_determinant_2.zero) (by simpa only [pull_of_constant_is_self] using tendsto_const_nhds)

theorem val_step_eq_norm (hx : x.shift_admissible_point) (ne : x ≠ zero_2) (b : ℝ) : val ((limit_under_pullback m x).step b) = gaussian_tail_probability_entropy_decomposition_determinant x.norm b := by
  have pos : x.norm ≠ 0 := fun e => ne (hx.1.norm_eq_zero_iff_admissible_path_inner_product.1 e)
  refine step_function_structure_entropy_decomposition_determinant.step_val_limit_identification (L := m.M.Sub Unit) m.mass (pullback_limit_converges m hx)
    (continuous_iff_continuousAt.2 fun c =>
      (continuous_at_parametrized_function pos c).comp (continuousAt_const.prodMk continuousAt_id)) (fun c => ?_) b
  refine ((continuous_at_parametrized_function pos c).tendsto.comp
    ((pull_norm_converges hx).prodMk_nhds tendsto_const_nhds)).congr fun k => ?_
  exact (m.rep.step_norm_identity is_closed_entropy_decomposition_determinant_2 m.J_delta_satisfy (pull_preserves_cauchy_property hx k) c).symm

structure approximation_sequence (y : ℕ → path_x Nat_index_type) (x : path_x pair_index_type_entropy_decomposition_determinant) : Prop where
  chain : x.shift_admissible_point
  tendsto : Tendsto (fun k => m.F (y k)) atTop (𝓝 (limit_under_pullback m x))
  zero : x = zero_2 → ∀ k, y k = zero_2

theorem pull_is_approximation (hx : x.shift_admissible_point) : approximation_sequence m (fun k => x.pull k) x :=
  ⟨hx, pullback_limit_converges m hx, fun e k => e ▸ pull_of_constant_is_self k⟩

variable {m} in
theorem approximation_sequence.tendsto_val_of_ultraproduct {y : ℕ → path_x Nat_index_type} (h : approximation_sequence m y x) (b : ℝ) :
    Tendsto (fun k => join_meet_val_diff ((m.F (y k)).step b) ((limit_under_pullback m x).step b)) atTop (𝓝 0) := by
  by_cases e : x = path_x.zero_2
  · simpa only [h.zero e, e, limit_of_constant_equals_value, dist_self_eq_zero_modular_lattice_metric] using tendsto_const_nhds
  refine step_function_structure_entropy_decomposition_determinant.step_tendsto_zero_orthogonal_pair_lattice_steps_2 (L := m.M.Sub Unit) m.mass h.tendsto ?_
  simp only [val_step_eq_norm m h.chain e]
  exact (continuous_at_parametrized_function (fun n => e (h.chain.1.norm_eq_zero_iff_admissible_path_inner_product.1 n)) b).comp
    (continuousAt_const.prodMk continuousAt_id)

theorem exists_perm_approximation {κ : Type} [Finite κ] {x : κ → path_x pair_index_type_entropy_decomposition_determinant} (hx : ∀ i, (x i).shift_admissible_point)
    {g : Equiv.Perm (coordinate_function_space pair_index_type_entropy_decomposition_determinant)} (hg : is_renaming_perm g) : ∃ h : ℕ → Equiv.Perm (coordinate_function_space Nat_index_type),
      (∀ k, is_renaming_perm (h k)) ∧ ∀ i, approximation_sequence m (fun k => ((x i).pull k).move (h k)) ((x i).move g) := by
  obtain ⟨I, hI⟩ := hg
  obtain ⟨I', on⟩ := loc_finite_support x fun i => (hx i).1
  obtain ⟨h, multi_poly_index_map, lim⟩ := m.commuting_renames_pullbacks (hI.mono (Finset.subset_union_left (s₂ := I')))
  have chain := fun i => is_closed_entropy_decomposition_determinant_2.move (hx i) ⟨I, hI⟩
  refine ⟨h, multi_poly_index_map, fun i => ⟨chain i, (pullback_limit_converges m (chain i)).congr_dist
    (lim _ (hx i) ((on i).support_monotone_admissible_path_inner_product Finset.subset_union_right)), fun e k => ?_⟩⟩
  have : x i = path_x.zero_2 := by
    rw [← (hx i).1.norm_eq_zero_iff_admissible_path_inner_product, ← (hx i).1.norm_perm_invariant_admissible_path_inner_product_2 ⟨I, hI⟩, (chain i).1.norm_eq_zero_iff_admissible_path_inner_product, e]
  rw [this, pull_of_constant_is_self, move_zero_eq_zero]

theorem matrix_step_tendsto {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {x : κ → path_x pair_index_type_entropy_decomposition_determinant}
    {y : κ → ℕ → path_x Nat_index_type} (h : ∀ i, approximation_sequence m (y i) (x i)) (a : κ → ℝ) :
    Tendsto (fun k => finite_strict_complete_distance.log_cubed_bound (weighted_sup_of_submodules v fun i => (m.F (y i k)).step (a i))) atTop
      (𝓝 (finite_strict_complete_distance.log_cubed_bound (weighted_sup_of_submodules v fun i => (limit_under_pullback m (x i)).step (a i)))) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun k => matrix_measure_difference_bound v _ _) ?_)
  simpa using tendsto_finsetSum Finset.univ fun i _ => (h i).tendsto_val_of_ultraproduct (a i)

theorem matrix_step_perm_invariant {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (x : κ → path_x pair_index_type_entropy_decomposition_determinant) (a : κ → ℝ)
    (g : Equiv.Perm (coordinate_function_space pair_index_type_entropy_decomposition_determinant)) (hx : ∀ i, (x i).shift_admissible_point) (hg : is_renaming_perm g) :
    finite_strict_complete_distance.log_cubed_bound (weighted_sup_of_submodules v fun i => (limit_under_pullback m ((x i).move g)).step (a i)) =
      finite_strict_complete_distance.log_cubed_bound (weighted_sup_of_submodules v fun i => (limit_under_pullback m (x i)).step (a i)) := by
  obtain ⟨h, multi_poly_index_map, approx⟩ := exists_perm_approximation m hx hg
  exact tendsto_nhds_unique ((matrix_step_tendsto m v approx a).congr fun k =>
    m.move v _ a (h k) (fun i => pull_preserves_cauchy_property (hx i) k) (multi_poly_index_map k))
    (matrix_step_tendsto m v (fun i => pull_is_approximation m (hx i)) a)

theorem polynomial_eval_tendsto {ι : Type} [Fintype ι] (w : SubmoduleExpression ℚ ({x : path_x pair_index_type_entropy_decomposition_determinant // x.shift_admissible_point} × ℝ) ι) :
    Tendsto (fun k => finite_strict_complete_distance.log_cubed_bound (M := m.M) (w.eval (step_of_pair path_x.shift_admissible_point fun x => m.F (x.pull k)))) atTop
      (𝓝 (finite_strict_complete_distance.log_cubed_bound (M := m.M) (w.eval (step_of_pair path_x.shift_admissible_point (limit_under_pullback m))))) := by
  obtain ⟨l, realized_L_lipschitz⟩ := w.weight_eval_bounded_by_generator_list.{0}
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun k => (abs_val_diff_le_dist_modular_lattice_metric_2 (L := m.M.Sub ι) _ _).trans (realized_L_lipschitz _ _ _)) ?_)
  simpa [step_of_pair] using tendsto_list_sum l fun a _ => (pull_is_approximation m a.1.2).tendsto_val_of_ultraproduct a.2

theorem inner_product_decomposition_pullback_limit_convergence_2 {N : Type} [class_with_size_at_least_two N] [DecidableEq N] {I : Finset N} {x x' : path_x N}
    (hc : comparable_admissible_path_inner_product I x x') : x.norm ^ 2 = step_repr_inner_product_formula I x x ∧ x.norm * (step_repr_inner_product_formula I x x' / x.norm) = step_repr_inner_product_formula I x x' ∧
      (step_repr_inner_product_formula I x x' / x.norm) ^ 2 + √(step_repr_inner_product_formula I x' x' - (step_repr_inner_product_formula I x x' / x.norm) ^ 2) ^ 2 = step_repr_inner_product_formula I x' x' := by
  have root : √(step_repr_inner_product_formula I x x) = x.norm := by rw [← hc.1.norm_sq_eq_inner_admissible_path_inner_product, Real.sqrt_sq x.norm_nonneg_admissible_path_inner_product_2]
  exact root ▸ sqrt_decomposition_identity_pullback_limit_convergence_2 (hc.1.norm_sq_eq_inner_admissible_path_inner_product ▸ sq_nonneg _) (hc.2.1.norm_sq_eq_inner_admissible_path_inner_product ▸ sq_nonneg _) (inner_cauchy_schwarz_admissible_path_inner_product hc.1 hc.2.1)

theorem pull_inner_product_tendsto (hx : x.shift_admissible_point) (hx' : x'.shift_admissible_point) (hc : comparable_admissible_path_inner_product I x x') :
    Tendsto (fun k => step_repr_inner_product_formula (pair_index_type_entropy_decomposition_determinant.function_from_p k I) (x.pull k) (x'.pull k) / (x.pull k).norm) atTop
      (𝓝 (step_repr_inner_product_formula I x x' / x.norm)) := by
  by_cases e : x.norm = 0
  · have zero : ∀ k, (x.pull k).norm = 0 := fun k => by
      rw [(pull_preserves_cauchy_property hx k).1.norm_eq_zero_iff_admissible_path_inner_product, hx.1.norm_eq_zero_iff_admissible_path_inner_product.1 e, pull_of_constant_is_self]
    simpa only [e, zero, div_zero] using tendsto_const_nhds
  · exact (relation_tendsto_limit hx hx' hc).div (pull_norm_converges hx) e

theorem limit_is_valid_vector : intersection_formula path_x.shift_admissible_point (limit_under_pullback m) := by
  intro I x x' hx hx' hc p q r hp hq hr a b
  have law : ∀ k, step_function_structure_entropy_decomposition_determinant.joint_step_measure (m.F (x.pull k)) (m.F (x'.pull k)) = gaussian_triangular_measure _ _ _ := fun k =>
    have h := inner_product_decomposition_pullback_limit_convergence_2 (pull_preserves_relation_admissible_path_inner_product_2 k hx hx' hc)
    step_function_structure_entropy_decomposition_determinant.pair_measure_unique _ _ fun a b => (quadrant_measure_formula _ _ _ a b).trans (m.normal _ _ _ (pull_preserves_cauchy_property hx k)
      (pull_preserves_cauchy_property hx' k) (pull_preserves_relation_admissible_path_inner_product_2 k hx hx' hc) _ _ _ h.1 h.2.1 h.2.2 a b).symm
  obtain ⟨h₁, h₂, h₃⟩ := inner_product_decomposition_pullback_limit_convergence_2 hc
  rw [← quadrant_measure_formula, gaussian_measure_invariance (hp.trans h₁.symm) (hq.trans h₂.symm) (hr.trans h₃.symm),
    ← finite_strict_complete_distance.val_unfold, ← step_function_structure_entropy_decomposition_determinant.pair_measure_quadrant_formula]
  congr 1
  refine measure_uniqueness_by_quadrant_and_integral (l := atTop) (fun k => step_function_structure_entropy_decomposition_determinant.joint_step_measure (m.F (x.pull k)) (m.F (x'.pull k)))
    (fun a b => ?_) fun f hf bound => ?_
  · have word := polynomial_eval_tendsto m ((SubmoduleExpression.gen (⟨x, hx⟩, a)).inf (.gen (⟨x', hx'⟩, b)))
    simp only [SubmoduleExpression.eval, step_of_pair] at word
    simp only [step_function_structure_entropy_decomposition_determinant.pair_measure_quadrant_formula]
    exact word
  · have h_inner_tendsto := pull_inner_product_tendsto hx hx' hc
    simp only [law]
    exact gaussian_measure_tendsto_continuous_integral (pull_norm_converges hx) h_inner_tendsto
      ((relation_tendsto_limit hx' hx' (coupling_reflexive hc.2.1)).sub (h_inner_tendsto.pow 2)).sqrt hf bound

theorem limit_add_disjoint (I I' : Finset pair_index_type_entropy_decomposition_determinant) (x x' : path_x pair_index_type_entropy_decomposition_determinant) (hx : x.shift_admissible_point) (hx' : x'.shift_admissible_point) (on : x.is_valid_path I)
    (h_valid_index : x'.is_valid_path I') (hd : Disjoint I I') : limit_under_pullback m (x.add x') = limit_under_pullback m x ⊞₂ limit_under_pullback m x' := by
  refine tendsto_nhds_unique (pullback_limit_converges m (is_closed_entropy_decomposition_determinant_2.add hx hx' on h_valid_index hd))
    (((infop_continuous.tendsto _).comp ((pullback_limit_converges m hx).prodMk_nhds (pullback_limit_converges m hx'))).congr fun k => ?_)
  rw [pull_additivity]
  exact (m.add _ _ _ _ (pull_preserves_cauchy_property hx k) (pull_preserves_cauchy_property hx' k) (pull_preserves_properties_admissible_path_inner_product k hx on).2 (pull_preserves_properties_admissible_path_inner_product k hx' h_valid_index).2
    (pull_disjointness k hd k)).symm

theorem limit_is_additive_pullback_limit_convergence : product_multiplicativity_entropy_decomposition_determinant path_x.shift_admissible_point (limit_under_pullback m) := by
  intro I I' hd ι κ _ _ S T hS hT
  obtain ⟨w, rfl, on⟩ := exists_polynomial_realizing_submodule hS
  obtain ⟨w', rfl, h_valid_index⟩ := exists_polynomial_realizing_submodule hT
  obtain ⟨v, boolean_component_weight⟩ := w.exists_submodule_span_smul w'
  have step : ∀ k {A : Finset pair_index_type_entropy_decomposition_determinant} (x : path_x pair_index_type_entropy_decomposition_determinant) (a : ℝ), x.shift_admissible_point → x.is_valid_path A →
      (m.F (x.pull k)).step a ∈ step_function_set path_x.shift_admissible_point m.F (pair_index_type_entropy_decomposition_determinant.function_from_p k A) :=
    fun k _ x a hx hA => ⟨_, a, pull_preserves_cauchy_property hx k, (pull_preserves_properties_admissible_path_inner_product k hx hA).2, rfl⟩
  have lim := polynomial_eval_tendsto m v
  rw [boolean_component_weight m.M.tomatroid_structure_entropy_decomposition_determinant_2] at lim
  refine tendsto_nhds_unique (lim.congr fun k => ?_) ((polynomial_eval_tendsto m w).mul (polynomial_eval_tendsto m w'))
  rw [boolean_component_weight m.M.tomatroid_structure_entropy_decomposition_determinant_2]
  exact m.prod _ _ (pull_disjointness k hd k) _ _ (on _ _ _ (step k)) (h_valid_index _ _ _ (step k))

end entropy_decomposition_determinant.pullback_limit_convergence
