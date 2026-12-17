module
public import Proofs.pullback_cauchy_properties
import Proofs.gaussian_measure_convergence
import Proofs.submodule_rank_bounds
import Proofs.eval_realizes_submodule
import Proofs.valued_lattice_step_limits

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.pullback_limit_convergence
open normed_smul_metric_space path_x valued_lattice

variable {I : Finset pair_index_type_entropy_decomposition_determinant} {x x' : path_x pair_index_type_entropy_decomposition_determinant}

theorem pull_identity_element (k : ℕ) : (zero_2 : path_x pair_index_type_entropy_decomposition_determinant).pull k = zero_2 := by
  funext t
  simp only [path_x.pull, path_x.zero_2, path_x.F]
  split_ifs
  · rfl
  all_goals exact Setoid.ext fun _ _ => by simp [Setoid.comap_rel]

theorem pull_preserves_property_pullback_limit_convergence (hx : x.filtration_data_field_galois_approximation) (k : ℕ) : (x.pull k).filtration_data_field_galois_approximation :=
  (pull_preserves_properties_admissible_path_inner_product k hx hx.1.choose_spec).1

private theorem implies_refl {N : Type} [class_with_size_at_least_two N] [DecidableEq N] {I : Finset N} {y : path_x N}
    (h : y.is_valid_path I) : comparable_admissible_path_inner_product I y y := by
  simpa only [h.lift_zero_x] using (h.lift_properties le_rfl le_rfl).1

theorem implies_refl_public (h : x.is_valid_path I) : comparable_admissible_path_inner_product I x x := implies_refl h

theorem pull_norm_converges_to_norm (hx : x.filtration_data_field_galois_approximation) : Tendsto (fun k => (x.pull k).norm) atTop (𝓝 x.norm) := by
  obtain ⟨I, hI⟩ := hx.1
  have lim := (relation_tendsto_limit hx hx (implies_refl_public hI)).sqrt
  rw [← hI.norm_sq_eq_inner_self_admissible_path_inner_product, Real.sqrt_sq (path_x.norm_nonneg_admissible_path_inner_product_3 x)] at lim
  refine lim.congr fun k => ?_
  rw [← (pull_preserves_properties_admissible_path_inner_product k hx hI).2.norm_sq_eq_inner_self_admissible_path_inner_product, Real.sqrt_sq (path_x.norm_nonneg_admissible_path_inner_product_3 _)]

theorem matrix_subunit_measure_lipschitz {M : finite_strict_complete_distance.{0} ℚ} {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ ℤ)
    (U V : κ → M.Sub Unit) : |finite_strict_complete_distance.is_pow_of_succ (weighted_sup_of_submodules v U) - finite_strict_complete_distance.is_pow_of_succ (weighted_sup_of_submodules v V)| ≤ ∑ i,
        D1_lt_d (U i) (V i) := by
  have h1 := matrix_rank_step_function.norm_diff_bound_by_rel_sum v U V
  have h2 := matrix_rank_step_function.norm_diff_bound_by_rel_sum v V U
  have s : ∑ i, D1_lt_d (U i) (V i) = ∑ i, valued_lattice.rel (U i) (V i) + ∑ i, valued_lattice.rel (V i) (U i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => dist_eq_rel_add _ _
  have n1 : 0 ≤ ∑ i, valued_lattice.rel (U i) (V i) := Finset.sum_nonneg fun i _ => rel_nonneg_modular_lattice_metric_3 _ _
  have composite_ceil : 0 ≤ ∑ i, valued_lattice.rel (V i) (U i) := Finset.sum_nonneg fun i _ => rel_nonneg_modular_lattice_metric_3 _ _
  rw [abs_sub_le_iff]
  constructor <;> linarith

variable (m : mass_distribution_structure_entropy_decomposition_determinant_3 Nat_index_type)

def limit_under_pullback (x : path_x pair_index_type_entropy_decomposition_determinant) : m.M.F := limUnder atTop fun k => m.F (x.pull k)

theorem pull_F_converges (hx : x.filtration_data_field_galois_approximation) : Tendsto (fun k => m.F (x.pull k)) atTop (𝓝 (limit_under_pullback m x)) :=
  tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (m.pull_yields_cauchy_sequence hx))

theorem identity_eq_mF : limit_under_pullback m zero_2 = m.F zero_2 := by
  simp only [limit_under_pullback, pull_identity_element]
  exact tendsto_const_nhds.limUnder_eq

private theorem step_of_mF_equals {y : path_x Nat_index_type} (hy : y.filtration_data_field_galois_approximation) (b : ℝ) :
    finite_strict_complete_distance.is_pow_of_succ ((m.F y).step b) = gaussian_tail_probability_entropy_decomposition_determinant y.norm b := by
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := hy.1
  have h := m.normal J y y hy hy (implies_refl left_kernel_of_one_minus_eps) y.norm y.norm 0 left_kernel_of_one_minus_eps.norm_sq_eq_inner_self_admissible_path_inner_product
    (by rw [← sq, left_kernel_of_one_minus_eps.norm_sq_eq_inner_self_admissible_path_inner_product]) (by rw [left_kernel_of_one_minus_eps.norm_sq_eq_inner_self_admissible_path_inner_product]; ring) b b
  rw [inf_idem] at h
  rw [h, bivariate_gaussian_probability, gaussian_tail_probability_entropy_decomposition_determinant]
  have e : {z : ℝ × ℝ | b ≤ y.norm * z.1 ∧ b ≤ y.norm * z.1 + 0 * z.2} =
      {z : ℝ | b ≤ y.norm * z} ×ˢ Set.univ := by
    ext z
    simp
  rw [e, measureReal_prod_prod, probReal_univ, mul_one]

theorem val_step_of_pull_eq_norm (hx : x.filtration_data_field_galois_approximation) (ne : x ≠ zero_2) (b : ℝ) : val ((limit_under_pullback m x).step b) =
    gaussian_tail_probability_entropy_decomposition_determinant x.norm b := by
  have hm : top_val (m.M.Sub Unit) = 1 := m.mass
  have hd : x.norm ≠ 0 := fun h => ne ((hx.1.norm_eq_zero_iff_eq_zero_x).1 h)
  refine step_function_structure_entropy_decomposition_determinant.val_step_limit_identification hm (pull_F_converges m hx) ?_ (fun c => ?_) b
  · exact continuous_iff_continuousAt.2 fun c =>
      (gaussian_pair_continuous_at_nonzero hd c).comp (continuousAt_const.prodMk continuousAt_id)
  · have := (gaussian_pair_continuous_at_nonzero hd c).tendsto.comp
      ((pull_norm_converges_to_norm hx).prodMk_nhds tendsto_const_nhds)
    exact this.congr fun k => (step_of_mF_equals m (pull_preserves_property_pullback_limit_convergence hx k) c).symm

structure approximation_sequence (y : ℕ → path_x Nat_index_type) (x : path_x pair_index_type_entropy_decomposition_determinant) : Prop where
  chain : x.filtration_data_field_galois_approximation
  tendsto : Tendsto (fun k => m.F (y k)) atTop (𝓝 (limit_under_pullback m x))
  zero : x = zero_2 → ∀ k, y k = zero_2

theorem pull_converges_to_x (hx : x.filtration_data_field_galois_approximation) : approximation_sequence m (fun k => x.pull k) x :=
  ⟨hx, pull_F_converges m hx, fun h k => by rw [h, pull_identity_element]⟩

variable {m} in
theorem approximation_sequence.dist_continuous {y : ℕ → path_x Nat_index_type} (h : approximation_sequence m y x) (b : ℝ) :
    Tendsto (fun k => D1_lt_d ((m.F (y k)).step b) ((limit_under_pullback m x).step b)) atTop (𝓝 0) := by
  by_cases hz : x = path_x.zero_2
  · subst hz
    simp only [h.zero rfl, identity_eq_mF, dist_self_eq_zero_modular_lattice_metric, tendsto_const_nhds]
  have hd : x.norm ≠ 0 := fun e => hz ((h.chain.1.norm_eq_zero_iff_eq_zero_x).1 e)
  have hm : top_val (m.M.Sub Unit) = 1 := m.mass
  refine step_function_structure_entropy_decomposition_determinant.step_tendsto_zero_orthogonal_pair_lattice_steps_3 hm h.tendsto ?_
  have e : (fun c => val ((limit_under_pullback m x).step c)) = fun c => gaussian_tail_probability_entropy_decomposition_determinant x.norm c :=
    funext (val_step_of_pull_eq_norm m h.chain hz)
  rw [e]
  exact (gaussian_pair_continuous_at_nonzero hd b).comp (continuousAt_const.prodMk continuousAt_id)

theorem exists_perm_sequence_moving {κ : Type} [Finite κ] {x : κ → path_x pair_index_type_entropy_decomposition_determinant} (hx : ∀ i, (x i).filtration_data_field_galois_approximation)
    {g : Equiv.Perm (coordinate_function_space pair_index_type_entropy_decomposition_determinant)} (hg : is_renaming_perm g) : ∃ h : ℕ → Equiv.Perm (coordinate_function_space Nat_index_type),
      (∀ k, is_renaming_perm (h k)) ∧ ∀ i,
          approximation_sequence m (fun k => ((x i).pull k).move (h k)) ((x i).move g) := by
  obtain ⟨I₀, hI₀⟩ := hg
  obtain ⟨I, hI⟩ := finite_support_union x fun i => (hx i).1
  obtain ⟨h, hh, lim⟩ := m.renaming_compatibility_with_pull (hI₀.mono (Finset.subset_union_left (s₂ := I)))
  refine ⟨h, hh, fun i => ?_⟩
  have hxg : ((x i).move g).filtration_data_field_galois_approximation := is_entropy_decomposition_determinant_2.move (hx i) ⟨I₀, hI₀⟩
  refine ⟨hxg, (pull_F_converges m hxg).congr_dist
      (lim (x i) (hx i) ((hI i).support_mono_union Finset.subset_union_right)), ?_⟩
  intro e k
  have : x i = zero_2 := ((hx i).1.norm_eq_zero_iff_eq_zero_x).1 (by
    rw [← (hx i).1.norm_perm_invariant_admissible_path_inner_product_3 ⟨I₀, hI₀⟩, e, norm_zero_admissible_path_inner_product_3])
  simp only [this, pull_identity_element, move_zero_fixed]

theorem matrix_eval_continuous_under_convergence {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    {x : κ → path_x pair_index_type_entropy_decomposition_determinant}
    {y : κ → ℕ → path_x Nat_index_type} (h : ∀ i, approximation_sequence m (y i) (x i)) (a : κ → ℝ) :
    Tendsto (fun k => finite_strict_complete_distance.is_pow_of_succ (weighted_sup_of_submodules v fun i => (m.F (y i k)).step (a i))) atTop
      (𝓝 (finite_strict_complete_distance.is_pow_of_succ (weighted_sup_of_submodules v fun i => (limit_under_pullback m (x i)).step (a i)))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have lim := tendsto_finsetSum Finset.univ fun i _ => (h i).dist_continuous (a i)
  rw [Finset.sum_const_zero] at lim
  exact squeeze_zero (fun _ => dist_nonneg) (fun k => (Real.dist_eq _ _).trans_le
    (matrix_subunit_measure_lipschitz v _ _)) lim

theorem matrix_eval_invariant_under_perm {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (x : κ → path_x pair_index_type_entropy_decomposition_determinant)
    (a : κ → ℝ)
    (g : Equiv.Perm (coordinate_function_space pair_index_type_entropy_decomposition_determinant)) (hx : ∀ i, (x i).filtration_data_field_galois_approximation) (hg : is_renaming_perm g) :
    finite_strict_complete_distance.is_pow_of_succ (weighted_sup_of_submodules v fun i => (limit_under_pullback m ((x i).move g)).step (a i)) =
      finite_strict_complete_distance.is_pow_of_succ (weighted_sup_of_submodules v fun i => (limit_under_pullback m (x i)).step (a i)) := by
  obtain ⟨h, hh, ap⟩ := exists_perm_sequence_moving m hx hg
  refine tendsto_nhds_unique (matrix_eval_continuous_under_convergence m v ap a) ?_
  refine (matrix_eval_continuous_under_convergence m v (fun i => pull_converges_to_x m (hx i)) a).congr fun k => ?_
  exact (m.move v (fun i => (x i).pull k) a (h k) (fun i => pull_preserves_property_pullback_limit_convergence (hx i) k) (hh k)).symm

private theorem dist_inf_le_sum {L : Type*} [Lattice L] [valued_lattice L] (A A' B B' : L) :
    D1_lt_d (A ⊓ B) (A' ⊓ B') ≤ D1_lt_d A A' + D1_lt_d B B' := by
  have e : D1_lt_d (A' ⊓ B) (A' ⊓ B') ≤ D1_lt_d B B' := by
    rw [inf_comm A', inf_comm A']
    exact dist_inf_le _ _ _
  linarith [edist_triangle_inequality (A ⊓ B) (A' ⊓ B) (A' ⊓ B'), dist_inf_le A A' B]

private theorem dist_sup_le_add_pullback_limit_convergence {L : Type*} [Lattice L] [valued_lattice L] (A A' B B' : L) :
    D1_lt_d (A ⊔ B) (A' ⊔ B') ≤ D1_lt_d A A' + D1_lt_d B B' := by
  have e : D1_lt_d (A' ⊔ B) (A' ⊔ B') ≤ D1_lt_d B B' := by
    rw [sup_comm A', sup_comm A']
    exact dist_sup_le _ _ _
  linarith [edist_triangle_inequality (A ⊔ B) (A' ⊔ B) (A' ⊔ B'), dist_sup_le A A' B]

private theorem abs_val_diff_le_dist_modular_lattice_metric_3 {L : Type*} [Lattice L] [valued_lattice L] (A B : L) : |val A - val B| ≤
    D1_lt_d A B := by
  rw [abs_sub_le_iff, D1_lt_d]
  constructor <;> linarith [val_monotone_orthogonal_pair_lattice_steps_3 (le_sup_left : A ≤ A ⊔ B), val_monotone_orthogonal_pair_lattice_steps_3 (le_sup_right : B ≤ A ⊔ B),
    val_monotone_orthogonal_pair_lattice_steps_3 (inf_le_left : A ⊓ B ≤ A), val_monotone_orthogonal_pair_lattice_steps_3 (inf_le_right : A ⊓ B ≤ B)]

private theorem squeeze_tendsto_zero_pullback_limit_convergence {f g h : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) (le : ∀ k, f k ≤ g k + h k)
    (hg : Tendsto g atTop (𝓝 0)) (hh : Tendsto h atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) := by
  have lim := hg.add hh
  rw [add_zero] at lim
  exact squeeze_zero hf le lim

private theorem weighted_pull_eval_tends_to_zero {ι : Type} [Fintype ι] (w : SubmoduleExpression ℚ ({x : path_x pair_index_type_entropy_decomposition_determinant // x.filtration_data_field_galois_approximation} × ℝ) ι) :
    Tendsto (fun k => D1_lt_d (w.eval (M := m.M.tomatroid_structure_entropy_decomposition_determinant_4) (step_of_pair path_x.filtration_data_field_galois_approximation fun x => m.F (x.pull k)))
      (w.eval (step_of_pair path_x.filtration_data_field_galois_approximation (limit_under_pullback m)))) atTop (𝓝 0) := by
  induction w with
  | gen p => exact (pull_converges_to_x m p.1.2).dist_continuous p.2
  | bot ι => simp only [SubmoduleExpression.eval, dist_self_eq_zero_modular_lattice_metric, tendsto_const_nhds]
  | inf w w' ih ih' =>
    exact squeeze_tendsto_zero_pullback_limit_convergence (fun _ => dist_nonneg_modular_lattice_metric _ _) (fun _ => dist_inf_le_sum _ _ _ _) ih ih'
  | sup w w' ih ih' =>
    exact squeeze_tendsto_zero_pullback_limit_convergence (fun _ => dist_nonneg_modular_lattice_metric _ _) (fun _ => dist_sup_le_add_pullback_limit_convergence _ _ _ _) ih ih'
  | map t w ih => exact squeeze_zero (fun _ => dist_nonneg_modular_lattice_metric _ _) (fun _ => finite_strict_complete_distance.relation_measure_map_le t _ _) ih
  | comap t w ih => exact squeeze_zero (fun _ => dist_nonneg_modular_lattice_metric _ _) (fun _ => finite_strict_complete_distance.relation_measure_comap_le t _ _) ih

theorem tendsto_eval_convergence {ι : Type} [Fintype ι] (w : SubmoduleExpression ℚ ({x : path_x pair_index_type_entropy_decomposition_determinant // x.filtration_data_field_galois_approximation} × ℝ) ι) :
    Tendsto (fun k => finite_strict_complete_distance.is_pow_of_succ (M := m.M)
        (w.eval (step_of_pair path_x.filtration_data_field_galois_approximation fun x => m.F (x.pull k)))) atTop
      (𝓝 (finite_strict_complete_distance.is_pow_of_succ (M := m.M) (w.eval (step_of_pair path_x.filtration_data_field_galois_approximation (limit_under_pullback m))))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) (fun k => (Real.dist_eq _ _).trans_le (by
    rw [← finite_strict_complete_distance.val_unfold, ← finite_strict_complete_distance.val_unfold]; exact abs_val_diff_le_dist_modular_lattice_metric_3 _ _)) (weighted_pull_eval_tends_to_zero m w)

theorem inner_product_decomposition_pullback_limit_convergence_3 {N : Type} [class_with_size_at_least_two N] [DecidableEq N] {I : Finset N} {x x' : path_x N}
    (hc : comparable_admissible_path_inner_product I x x') : x.norm ^ 2 = pairing_formula_via_coefficients I x x ∧ x.norm * (pairing_formula_via_coefficients I x x' / x.norm) =
        pairing_formula_via_coefficients I x x' ∧
      (pairing_formula_via_coefficients I x x' / x.norm) ^ 2 + √(pairing_formula_via_coefficients I x' x' - (pairing_formula_via_coefficients I x x' / x.norm) ^ 2) ^ 2 =
          pairing_formula_via_coefficients I x' x' := by
  have hA := hc.1.norm_sq_eq_inner_self_admissible_path_inner_product
  have hC := hc.2.1.norm_sq_eq_inner_self_admissible_path_inner_product
  rw [← Real.sqrt_sq (path_x.norm_nonneg_admissible_path_inner_product_3 x), hA]
  exact sqrt_decomposition_identity_pullback_limit_convergence_3 (hA ▸ sq_nonneg _) (hC ▸ sq_nonneg _) (cauchy_schwarz hc.1 hc.2.1)

theorem inner_product_ratio_converges (hx : x.filtration_data_field_galois_approximation) (hx' : x'.filtration_data_field_galois_approximation) (hc : comparable_admissible_path_inner_product I x x') :
    Tendsto (fun k => pairing_formula_via_coefficients (pair_index_type_entropy_decomposition_determinant.function_from_p k I) (x.pull k) (x'.pull k) / (x.pull k).norm) atTop
      (𝓝 (pairing_formula_via_coefficients I x x' / x.norm)) := by
  by_cases h0 : x.norm = 0
  · obtain rfl : x = zero_2 := (hx.1.norm_eq_zero_iff_eq_zero_x).1 h0
    simp only [pull_identity_element, norm_zero_admissible_path_inner_product_3, div_zero]
    exact tendsto_const_nhds
  · exact (relation_tendsto_limit hx hx' hc).div (pull_norm_converges_to_norm hx) h0

private theorem val_inf_continuous {L : Type*} [Lattice L] [valued_lattice L] {U V : ℕ → L} {U' V' : L}
    (hU : Tendsto (fun k => D1_lt_d (U k) U') atTop (𝓝 0))
        (hV : Tendsto (fun k => D1_lt_d (V k) V') atTop (𝓝 0)) :
    Tendsto (fun k => val (U k ⊓ V k)) atTop (𝓝 (val (U' ⊓ V'))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_tendsto_zero_pullback_limit_convergence (fun _ => dist_nonneg)
    (fun k => ((Real.dist_eq _ _).trans_le (abs_val_diff_le_dist_modular_lattice_metric_3 _ _)).trans
        (dist_inf_le_sum _ _ _ _)) hU hV

theorem pull_of_m_is : intersection_formula path_x.filtration_data_field_galois_approximation (limit_under_pullback m) := by
  intro I x x' hx hx' hc p q r hp hq hr a b
  obtain ⟨c₁, c₂, c₃⟩ := inner_product_decomposition_pullback_limit_convergence_3 hc
  rw [← Ici_measure_formula, gaussian_triangular_measure_invariant_under_quadratic_relations (hp.trans c₁.symm) (hq.trans c₂.symm)
      (hr.trans c₃.symm)]
  have corner : ∀ k a b, val ((m.F (x.pull k)).step a ⊓ (m.F (x'.pull k)).step b) =
      bivariate_gaussian_probability (x.pull k).norm (pairing_formula_via_coefficients (pair_index_type_entropy_decomposition_determinant.function_from_p k I) (x.pull k) (x'.pull k)
          / (x.pull k).norm)
        √(pairing_formula_via_coefficients (pair_index_type_entropy_decomposition_determinant.function_from_p k I) (x'.pull k) (x'.pull k) -
          (pairing_formula_via_coefficients (pair_index_type_entropy_decomposition_determinant.function_from_p k I) (x.pull k) (x'.pull k) / (x.pull k).norm) ^ 2) a b :=
              fun k a b => by
    have hk := pull_preserves_relation_admissible_path_inner_product_3 k hx hx' hc
    obtain ⟨d₁, d₂, d₃⟩ := inner_product_decomposition_pullback_limit_convergence_3 hk
    exact m.normal _ _ _ (pull_preserves_property_pullback_limit_convergence hx k) (pull_preserves_property_pullback_limit_convergence hx' k) hk _ _ _ d₁ d₂ d₃ a b
  have hq' := inner_product_ratio_converges hx hx' hc
  have hr' := ((relation_tendsto_limit hx' hx' (implies_refl_public hc.2.1)).sub (hq'.pow 2)).sqrt
  have law : step_function_structure_entropy_decomposition_determinant.joint_step_measure (limit_under_pullback m x) (limit_under_pullback m x') = gaussian_triangular_measure x.norm (pairing_formula_via_coefficients I x x' / x.norm)
      √(pairing_formula_via_coefficients I x' x' - (pairing_formula_via_coefficients I x x' / x.norm) ^ 2) := by
    refine weak_convergence_Ici_implies_measure_eq (fun k => gaussian_triangular_measure _ _ _) (fun a b => ?_)
      (fun f hf norm_cone_card_bound => tendsto_integral_of_continuous_bounded (pull_norm_converges_to_norm hx) hq' hr' hf norm_cone_card_bound)
    simp only [step_function_structure_entropy_decomposition_determinant.joint_cdf_quadrant_formula, Ici_measure_formula, ← corner]
    exact val_inf_continuous ((pull_converges_to_x m hx).dist_continuous a) ((pull_converges_to_x m hx').dist_continuous b)
  rw [← law, step_function_structure_entropy_decomposition_determinant.joint_cdf_quadrant_formula]
  rfl

theorem support_add_on_disjoint_sets (I I' : Finset pair_index_type_entropy_decomposition_determinant) (x x' : path_x pair_index_type_entropy_decomposition_determinant) (hx : x.filtration_data_field_galois_approximation) (hx' : x'.filtration_data_field_galois_approximation)
    (on : x.is_valid_path I)
    (h_valid_index : x'.is_valid_path I') (hd : Disjoint I I') : limit_under_pullback m (x.add x') = limit_under_pullback m x ⊞₂ limit_under_pullback m x' := by
  refine tendsto_nhds_unique (pull_F_converges m (is_entropy_decomposition_determinant_2.add hx hx' on h_valid_index hd)) ?_
  refine ((normed_smul_metric_space.op_continuous.tendsto _).comp
      ((pull_F_converges m hx).prodMk_nhds (pull_F_converges m hx'))).congr
    fun k => ?_
  obtain ⟨c, o⟩ := pull_preserves_properties_admissible_path_inner_product k hx on
  obtain ⟨c', o'⟩ := pull_preserves_properties_admissible_path_inner_product k hx' h_valid_index
  rw [Function.comp_apply, pull_is_additive, m.add _ _ _ _ c c' o o' (disjoint_pull_preserves_disjointness k hd k)]

theorem transform_is_additive_map : product_multiplicativity_entropy_decomposition_determinant path_x.filtration_data_field_galois_approximation (limit_under_pullback m) := by
  intro I I' hd ι κ _ _ S T hS hT
  obtain ⟨w, rfl, hw⟩ := exists_eval_realizes_sub hS
  obtain ⟨w', rfl, hw'⟩ := exists_eval_realizes_sub hT
  obtain ⟨v, boolean_component_weight⟩ := SubmoduleExpression.exists_eval_eq_product.{0} w w'
  have lim := tendsto_eval_convergence m v
  simp only [boolean_component_weight] at lim
  refine tendsto_nhds_unique lim (((tendsto_eval_convergence m w).mul (tendsto_eval_convergence m w')).congr fun k => ?_)
  have steps : ∀ {J : Finset pair_index_type_entropy_decomposition_determinant} (x : path_x pair_index_type_entropy_decomposition_determinant) (a : ℝ), x.filtration_data_field_galois_approximation → x.is_valid_path J →
      (m.F (x.pull k)).step a ∈ step_function_set path_x.filtration_data_field_galois_approximation m.F (pair_index_type_entropy_decomposition_determinant.function_from_p k J) := fun x a hx on =>
    ⟨x.pull k, a, pull_preserves_property_pullback_limit_convergence hx k, (pull_preserves_properties_admissible_path_inner_product k hx on).2, rfl⟩
  exact (m.prod _ _ (disjoint_pull_preserves_disjointness k hd k) _ _ (hw m.M _ _ steps) (hw' m.M _ _ steps)).symm

end entropy_decomposition_determinant.pullback_limit_convergence
