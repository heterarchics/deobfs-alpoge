module

public import Proofs.jacobian_normalization_convergence
public import Proofs.antitone_integral_bounds
import Proofs.quadrant_measure_gaussian

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.symmetric_excess_distance
open normed_smul_metric_space katet_metric_space
set_option warn.classDefReducibility false

section height_data_structure_ultrafilter_limit_independence
variable {N : Type} [class_with_size_at_least_two N] {Q : path_x N → Prop} {f : functional_on_states_type N} {x x' : path_x N}

theorem scaled_pair_preserves_Q (hx : Q x) (hx' : Q x') (ϑ : ℝ) : (zeta_measure_structure.pair_height_add x x' ϑ).is_basis_x Q :=
  ⟨fun b => by cases b; exacts [hx, hx'], fun _ => ⟨true, fun _ => rfl⟩⟩
theorem interpolation_functional_equation (h : entropy_admissibility Q f) (hx : Q x) (hx' : Q x') (ϑ : ℝ) :
    f (zeta_measure_structure.pair_height_add x x' ϑ) = ϑ + f (zeta_measure_structure.pair_height_add x' x (-ϑ)) := by
  have r := h.raise (zeta_measure_structure.pair_height_add x' x (-ϑ)) ϑ (scaled_pair_preserves_Q hx' hx _)
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at r
  rw [add_comm, ← r]
  have v := scaled_pair_preserves_Q hx' hx (-ϑ)
  have v' := scaled_pair_preserves_Q hx hx' ϑ
  refine le_antisymm (h.mono _ _ 1 1 (.of fun i j => if i = !j then 1 else 0) ⟨v.1, v.2⟩ v'
    (mul_one 1) (mul_one 1) ?_ ?_) (h.mono _ _ 1 1 (.of fun i j => if i = !j then 1 else 0) v'
      ⟨v.1, v.2⟩ (mul_one 1) (mul_one 1) ?_ ?_)
  all_goals first
    | ext _ j; rw [Matrix.one_mul, Matrix.mul_apply]; cases j <;> simp [zeta_measure_structure.pair_height_add, zeta_measure_structure.replace_coefficients_basis_system_property_preservation]
    | intro i j; cases i <;> cases j <;> simp [zeta_measure_structure.pair_height_add, zeta_measure_structure.replace_coefficients_basis_system_property_preservation]
variable (f x x') in
def val_power_bound (ϑ : ℝ) : ℝ := (f (zeta_measure_structure.pair_height_add x x' ϑ) - ϑ) + (f (zeta_measure_structure.pair_height_add x' x ϑ) - ϑ)

private theorem interpolation_equiv_commutes (φ : path_x N → path_x N) (ϑ : ℝ) :
    (zeta_measure_structure.pair_height_add x x' ϑ).map_tuples φ = zeta_measure_structure.pair_height_add (φ x) (φ x') ϑ := by
  unfold zeta_measure_structure.map_tuples zeta_measure_structure.pair_height_add
  congr 1
  funext b
  cases b <;> rfl

theorem pair_function_symmetric : val_power_bound f x x' = val_power_bound f x' x :=
  funext fun _ => add_comm _ _
theorem pair_function_perm_invariant (h : entropy_admissibility Q f) (hx : Q x) (hx' : Q x') {g : Equiv.Perm (coordinate_function_space N)}
    (hg : is_renaming_perm g) : val_power_bound f (x.move g) (x'.move g) = val_power_bound f x x' := by
  funext ϑ
  simp only [val_power_bound, ← h.move _ g (scaled_pair_preserves_Q hx hx' ϑ) hg, ← h.move _ g (scaled_pair_preserves_Q hx' hx ϑ) hg,
    interpolation_equiv_commutes]
theorem pair_function_add_invariant (h : entropy_admissibility Q f) (hx : Q x) (hx' : Q x') {I I' : Finset N} (hI : x.is_valid_path I)
    (hI' : x'.is_valid_path I) {w : path_x N} (hw : Q w) (hw' : w.is_valid_path I') (hd : Disjoint I I') :
    val_power_bound f (x.add w) (x'.add w) = val_power_bound f x x' := by
  funext ϑ
  simp only [val_power_bound, ← h.context _ I I' w (scaled_pair_preserves_Q hx hx' ϑ)
      (fun b => by cases b; exacts [hI, hI']) hw hw' hd,
    ← h.context _ I I' w (scaled_pair_preserves_Q hx' hx ϑ) (fun b => by cases b; exacts [hI', hI]) hw hw' hd,
    interpolation_equiv_commutes]
variable [DecidableEq N]

theorem eq_drop (R : valuation_data_entropy_decomposition_determinant_2 Q f) (h : entropy_admissibility Q f) (hx : Q x) (hx' : Q x') {n n' : R.T.X}
    (hn : n.pt.1 = R.U x) (hn' : n'.pt.1 = R.U x') (ϑ : ℝ) :
    chain_of_boxes.cross_rel n n' ϑ = f (zeta_measure_structure.pair_height_add x x' ϑ) - ϑ := by
  have p : R.T.nat_poly_bound_growth_bound_predicates (-ϑ) (R.U x') = (shifted_valued_lattice.shift ϑ n'.pt).1 := by
    rw [← hn', R.T.h_power_shift, neg_neg]
    try rfl
  rw [← R.rel_toReal_shifted hx hx' h, ← hn, p, admissible_lattice_structure_entropy_decomposition_determinant_3.rel_eq_ofReal_rel,
    ENNReal.toReal_ofReal (valued_lattice.rel_nonneg_modular_lattice_metric_3 _ _)]
  rfl
theorem pair_function_decomposition_symmetric_excess_distance (R : valuation_data_entropy_decomposition_determinant_2 Q f) (h : entropy_admissibility Q f) (hx : Q x) (hx' : Q x') {n n' : R.T.X}
    (hn : n.pt.1 = R.U x) (hn' : n'.pt.1 = R.U x') :
    val_power_bound f x x' = fun ϑ => chain_of_boxes.cross_rel n n' ϑ + chain_of_boxes.cross_rel n' n ϑ := by
  funext ϑ
  simp only [val_power_bound, eq_drop R h hx hx' hn hn', eq_drop R h hx' hx hn' hn]
end height_data_structure_ultrafilter_limit_independence

section bracketing_condition
variable {L : Type*} [Lattice L] [shifted_valued_lattice L] (F G : chain_of_boxes L)
theorem nonneg_orthogonal_pair_lattice_steps_2 (r : ℝ) : 0 ≤ chain_of_boxes.cross_rel F G r := valued_lattice.rel_nonneg_modular_lattice_metric_3 _ _
theorem antitone_step_function_convergence_3 : Antitone (chain_of_boxes.cross_rel F G) :=
  fun _ _ hr => valued_lattice.rel_antitone_right_submodule_relation_properties _ (G.filter_point_shift_monotone hr)
theorem dist_squared_integral_formula_symmetric_excess_distance_3 :
    dist F G ^ 2 = 2 * ∫ r in Ioi (0 : ℝ), (chain_of_boxes.cross_rel F G r + chain_of_boxes.cross_rel G F r) := by
  rw [chain_of_boxes.dist_eq_integral_sqrt, Real.sq_sqrt (mul_nonneg zero_le_two (setIntegral_nonneg measurableSet_Ioi
    fun r _ => add_nonneg (nonneg_orthogonal_pair_lattice_steps_2 F G r) (nonneg_orthogonal_pair_lattice_steps_2 G F r)))]
end bracketing_condition

section Cube
variable {q : ℕ} {I : Finset pair_index_type_entropy_decomposition_determinant} {x : Bool → path_x pair_index_type_entropy_decomposition_determinant}

variable (x) in
def uniform_ball (A : Finset (Fin q)) (s : Fin q → Bool) : path_x pair_index_type_entropy_decomposition_determinant :=
  path_x.height_sum_le_bounded_arithmetic_instances_3 A fun i => (x (s i)).support_image i

variable (I) in
def fin_curry_equiv (A : Finset (Fin q)) : Finset pair_index_type_entropy_decomposition_determinant := A.biUnion fun i => I.image (pair_index_type_entropy_decomposition_determinant.pair_shift i)

private theorem images_disjoint_for_distinct_indices {i j : Fin q} (h : i ≠ j) :
    Disjoint (I.image (pair_index_type_entropy_decomposition_determinant.pair_shift i)) (I.image (pair_index_type_entropy_decomposition_determinant.pair_shift j)) := by
  simp only [Finset.disjoint_left, Finset.mem_image]
  rintro _ ⟨a, -, rfl⟩ ⟨b, -, e⟩
  exact h (Fin.ext (pair_index_type_entropy_decomposition_determinant.bool_inj_injective e).1.symm)
theorem image_disjoint_from_complement {A : Finset (Fin q)} {i : Fin q} (h : i ∉ A) :
    Disjoint (I.image (pair_index_type_entropy_decomposition_determinant.pair_shift i)) (fin_curry_equiv I A) :=
  (Finset.disjoint_biUnion_right _ _ _).2 fun j hj => images_disjoint_for_distinct_indices (j := j) fun e => h (e ▸ hj)
theorem select_insert_decomposition (A : Finset (Fin q)) (i : Fin q) (s : Fin q → Bool) :
    uniform_ball x (insert i A) s = ((x (s i)).support_image i).add (uniform_ball x A s) :=
  path_x.bind_insert_eq_add A i _
theorem select_update_irrelevant {A : Finset (Fin q)} {i : Fin q} (h : i ∉ A) (s : Fin q → Bool) (b : Bool) :
    uniform_ball x A (Function.update s i b) = uniform_ball x A s := by
  unfold uniform_ball path_x.height_sum_le_bounded_arithmetic_instances_3
  funext t
  have e : ∀ j ∈ A, (x (Function.update s i b j)).support_image j t = (x (s j)).support_image j t :=
    fun j hj => by rw [Function.update_of_ne (a := j) (a' := i) fun e => h (e ▸ hj)]
  split_ifs
  exacts [Finset.sup_congr rfl e, Finset.inf_congr rfl e]
variable (hx : ∀ b, (x b).is_valid_path I)
include hx

theorem flip_preserves_membership (A : Finset (Fin q)) (s : Fin q → Bool) : (uniform_ball x A s).is_valid_path (fin_curry_equiv I A) :=
  path_x.bind_support_subset A _ _ (fun i _ => (hx _).support_image i) fun _ _ _ _ => images_disjoint_for_distinct_indices
variable {f : functional_on_states_type pair_index_type_entropy_decomposition_determinant} (h : entropy_admissibility path_x.exact_normal_structure f)
include h

theorem flip_invariance_of_pairing (c : ℕ) (b : Bool) :
    val_power_bound f ((x b).support_image c) ((x !b).support_image c) = val_power_bound f (x true) (x false) := by
  obtain ⟨g, -, -, hg⟩ := exists_move_matching_shifted_image c I
  rw [hg _ (hx b), hg _ (hx !b), pair_function_perm_invariant h ⟨_, hx b⟩ ⟨_, hx !b⟩ g.2]
  cases b
  exacts [pair_function_symmetric, rfl]
theorem single_flip_pairing_invariance (s : Fin q → Bool) (i : Fin q) :
    val_power_bound f (uniform_ball x Finset.univ s) (uniform_ball x Finset.univ (Function.update s i !s i)) =
      val_power_bound f (x true) (x false) := by
  have hi := Finset.notMem_erase i Finset.univ
  rw [← Finset.insert_erase (Finset.mem_univ i), select_insert_decomposition, select_insert_decomposition, Function.update_self,
    select_update_irrelevant hi, pair_function_add_invariant h ⟨_, (hx _).support_image i⟩ ⟨_, (hx _).support_image i⟩ ((hx _).support_image i)
      ((hx _).support_image i) ⟨_, flip_preserves_membership hx _ s⟩ (flip_preserves_membership hx _ s) (image_disjoint_from_complement hi)]
  exact flip_invariance_of_pairing hx h i (s i)
end Cube

section Zero
variable (Z : normalization_structure) {x x' : path_x pair_index_type_entropy_decomposition_determinant}

theorem j_kernel_shift_formula (hx : x.exact_normal_structure) (hx' : x'.exact_normal_structure) (ϑ : ℝ) :
    Z.J (zeta_measure_structure.pair_height_add x x' ϑ) = ϑ + gaussian_truncated_expectation (dist (Z.F x) (Z.F x')) ϑ := by
  obtain ⟨p, q, r, hc⟩ := Z.normal x x' hx hx'
  have law : step_function_structure_entropy_decomposition_determinant.joint_step_measure (Z.F x) (Z.F x') = gaussian_triangular_measure p q r :=
    step_function_structure_entropy_decomposition_determinant.Ici_determines_measure fun a b => by rw [step_function_structure_entropy_decomposition_determinant.joint_cdf_quadrant_formula, Ici_measure_formula, ← hc a b]; rfl
  have hd : dist (Z.F x) (Z.F x') ^ 2 = (p - q) ^ 2 + r ^ 2 := by
    rw [step_function_structure_entropy_decomposition_determinant.integral_distance_squared_formula, law, difference_second_moment]
  rw [Z.rep.delta_equals_jacobian is_entropy_decomposition_determinant_3 Z.model hx hx' ϑ, law, max_difference_integral_formula hd]
theorem j_kernel_as_function (hx : x.exact_normal_structure) (hx' : x'.exact_normal_structure) :
    val_power_bound Z.J x x' = fun ϑ => 2 * gaussian_truncated_expectation (dist (Z.F x) (Z.F x')) ϑ := by
  funext ϑ
  rw [val_power_bound, j_kernel_shift_formula Z hx hx', j_kernel_shift_formula Z hx' hx, dist_comm]
  ring
theorem dist_sq_add_decomposition {I I' : Finset pair_index_type_entropy_decomposition_determinant} {y y' : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.is_valid_path I) (hx' : x'.is_valid_path I)
    (hy : y.is_valid_path I') (hy' : y'.is_valid_path I') (hd : Disjoint I I') :
    dist (Z.F (x.add y)) (Z.F (x'.add y')) ^ 2 =
      dist (Z.F x) (Z.F x') ^ 2 + dist (Z.F y) (Z.F y') ^ 2 := by
  rw [Z.add I I' x y hx hy hd, Z.add I I' x' y' hx' hy' hd]
  exact finite_strict_complete_distance.Indep.indep_dist_pythagorean (Z.prod.indep_2 hd) (matroid_structure_entropy_decomposition_determinant_4.sublattice_image_under_map _) (matroid_structure_entropy_decomposition_determinant_4.sublattice_image_under_map _) Z.rep.mass
    (fun a => .gen ⟨x, a, ⟨I, hx⟩, hx, rfl⟩) (fun a => .gen ⟨y, a, ⟨I', hy⟩, hy, rfl⟩)
    (fun a => .gen ⟨x', a, ⟨I, hx'⟩, hx', rfl⟩) (fun a => .gen ⟨y', a, ⟨I', hy'⟩, hy', rfl⟩)
    ((Z.rep.eq_integral_step is_entropy_decomposition_determinant_3 Z.model ⟨I, hx⟩).1.trans
      (Z.rep.eq_integral_step is_entropy_decomposition_determinant_3 Z.model ⟨I, hx'⟩).1.symm)
theorem j_kernel_integrability_and_integral (hx : x.exact_normal_structure) (hx' : x'.exact_normal_structure) : IntegrableOn (val_power_bound Z.J x x') (Ioi 0) ∧
    dist (Z.F x) (Z.F x') ^ 2 = 2 * ∫ ϑ in Ioi 0, val_power_bound Z.J x x' ϑ :=
  Z.rep.dist_sq_expansion_normed_cone_structure is_entropy_decomposition_determinant_3 Z.model hx hx'
theorem flip_pair_distance_squared {q : ℕ} {I : Finset pair_index_type_entropy_decomposition_determinant} {x : Bool → path_x pair_index_type_entropy_decomposition_determinant} (hx : ∀ b, (x b).is_valid_path I)
    (A : Finset (Fin q)) (s : Fin q → Bool) :
    dist (Z.F (uniform_ball x A s)) (Z.F (uniform_ball x A fun i => !s i)) ^ 2 =
      A.card * dist (Z.F (x true)) (Z.F (x false)) ^ 2 := by
  induction A using Finset.induction_on with
  | empty => simp [uniform_ball, path_x.bind_empty_eq_zero]
  | insert i A hi ih =>
    simp only [select_insert_decomposition]
    rw [dist_sq_add_decomposition Z ((hx (s i)).support_image i) ((hx !s i).support_image i) (flip_preserves_membership hx A s)
      (flip_preserves_membership hx A _) (image_disjoint_from_complement hi), ih,
      (j_kernel_integrability_and_integral Z ⟨_, (hx (s i)).support_image i⟩ ⟨_, (hx !s i).support_image i⟩).2,
      flip_invariance_of_pairing hx Z.model.f_prime_additive i (s i), ← (j_kernel_integrability_and_integral Z ⟨_, hx true⟩ ⟨_, hx false⟩).2,
      Finset.card_insert_of_notMem hi]
    push_cast
    ring
end Zero

section Prime
variable (Z : normalization_structure) {ℓ : ℕ} (hℓ : ℓ.Prime) {x x' : path_x pair_index_type_entropy_decomposition_determinant}
include hℓ

theorem entropy_delta_bound {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : zeta_measure_structure pair_index_type_entropy_decomposition_determinant ρ κ}
    (hs : s.is_basis_x path_x.exact_normal_structure) {C : ℝ} (hC : ∀ sh w, doubly_stochastic_support s.v sh w → entropy_like_sum s.v w ≤ C) :
    Real.log ℓ * (Z.J s - Z.Δ ℓ s) ≤ C := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨sh, w, -, hw, le⟩ := Z.model.limit_of_primewise_limit.star s hs {ℓ}
    (by simpa using hℓ) ε hε
  rw [Finset.sum_singleton] at le
  linarith [hC sh w hw]
theorem delta_lower_bound_by_j (hx : x.exact_normal_structure) (hx' : x'.exact_normal_structure) (ϑ : ℝ) :
    val_power_bound Z.J x x' ϑ - 2 ≤ val_power_bound (Z.Δ ℓ) x x' ϑ := by
  have c := fun (y y' : path_x pair_index_type_entropy_decomposition_determinant) (hy : y.exact_normal_structure) (hy' : y'.exact_normal_structure) =>
    entropy_delta_bound Z hℓ (scaled_pair_preserves_Q hy hy' ϑ) (C := Real.log 2) fun sh w hw => by
      have row := hw.row ()
      simp only [Fintype.sum_bool] at row
      have matrix_eq_entrywise := Real.binEntropy_le_log_two (p := w () true)
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, ← row, add_sub_cancel_left] at matrix_eq_entrywise
      simpa [entropy_like_sum, zeta_measure_structure.pair_height_add, Fintype.sum_bool, Finset.univ_unique] using matrix_eq_entrywise
  have two : Real.log 2 ≤ Real.log ℓ := Real.log_le_log two_pos (by exact_mod_cast hℓ.two_le)
  have positive_scale_bound_2 : 0 < Real.log ℓ := (Real.log_pos one_lt_two).trans_le two
  have := c x x' hx hx'
  have := c x' x hx' hx
  simp only [val_power_bound]
  nlinarith
variable (R : valuation_data_entropy_decomposition_determinant_2 path_x.exact_normal_structure (Z.Δ ℓ))
include R

theorem exists_embedding_with_delta_isometry : ∃ n : {x : path_x pair_index_type_entropy_decomposition_determinant // x.exact_normal_structure} → R.T.X, ∀ x x',
    IntegrableOn (val_power_bound (Z.Δ ℓ) x.1 x'.1) (Ioi 0) ∧ Antitone (val_power_bound (Z.Δ ℓ) x.1 x'.1) ∧
      (∀ ϑ, 0 ≤ val_power_bound (Z.Δ ℓ) x.1 x'.1 ϑ) ∧
        dist (n x) (n x') ^ 2 = 2 * ∫ ϑ in Ioi 0, val_power_bound (Z.Δ ℓ) x.1 x'.1 ϑ := by
  choose pt existence_special_eigenvector using fun y : {x : path_x pair_index_type_entropy_decomposition_determinant // x.exact_normal_structure} =>
    R.exists_zero_coordinate is_entropy_decomposition_determinant_3 Z.model (Z.model.relation_Q_J_Delta_prime_holds hℓ) y.2
  refine ⟨pt, fun y y' => ?_⟩
  rw [pair_function_decomposition_symmetric_excess_distance R (Z.model.limit_of_primewise_limit.f_prime_additive ℓ hℓ) y.2 y'.2 (existence_special_eigenvector y).1 (existence_special_eigenvector y').1]
  exact ⟨(chain_of_boxes.integrable_on _ _).add (chain_of_boxes.integrable_on _ _),
    (antitone_step_function_convergence_3 _ _).add (antitone_step_function_convergence_3 _ _), fun _ => add_nonneg (nonneg_orthogonal_pair_lattice_steps_2 _ _ _)
      (nonneg_orthogonal_pair_lattice_steps_2 _ _ _), dist_squared_integral_formula_symmetric_excess_distance_3 _ _⟩
theorem j_integral_le_delta_integral_symmetric_excess_distance_3 {I : Finset pair_index_type_entropy_decomposition_determinant} {x : Bool → path_x pair_index_type_entropy_decomposition_determinant} (hx : ∀ b, (x b).is_valid_path I) :
    ∫ ϑ in Ioi 0, val_power_bound Z.J (x true) (x false) ϑ ≤
      ∫ ϑ in Ioi 0, val_power_bound (Z.Δ ℓ) (x true) (x false) ϑ := by
  obtain ⟨special_mu_set, h_cone_admissibility⟩ := exists_embedding_with_delta_isometry Z hℓ R
  have plus : ∀ b, (x b).exact_normal_structure := fun b => ⟨I, hx b⟩
  have cont : Continuous (val_power_bound Z.J (x true) (x false)) := by
    rw [j_kernel_as_function Z (plus true) (plus false)]
    exact continuous_const.mul (continuous_of_d _)
  refine integral_upper_bound_via_scaling (j_kernel_integrability_and_integral Z (plus true) (plus false)).1 fun n hn ξ hξ => ?_
  have p_is_nonunit : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have pc : ∀ s : Fin (n ^ 2) → Bool, (uniform_ball x Finset.univ s).exact_normal_structure :=
    fun s => ⟨_, flip_preserves_membership hx _ s⟩
  have diag : ∀ s : Fin (n ^ 2) → Bool,
      2 * ((n : ℝ) ^ 2 * (∫ t in (0 : ℝ)..ξ, val_power_bound Z.J (x true) (x false) t) - 2 * n * ξ) ≤
        dist (special_mu_set ⟨_, pc s⟩) (special_mu_set ⟨_, pc fun i => !s i⟩) ^ 2 := fun s => by
    obtain ⟨int, -, nn, hsq⟩ := h_cone_admissibility ⟨_, pc s⟩ ⟨_, pc fun i => !s i⟩
    have col_dot_symm : dist (Z.F (uniform_ball x Finset.univ s)) (Z.F (uniform_ball x Finset.univ fun i => !s i)) =
        n * dist (Z.F (x true)) (Z.F (x false)) :=
      (sq_eq_sq₀ dist_nonneg (mul_nonneg p_is_nonunit.le dist_nonneg)).1 (by
        rw [flip_pair_distance_squared Z hx, Finset.card_univ, Fintype.card_fin]; push_cast; ring)
    have low := integral_lower_bound_symmetric_excess_distance cont int nn p_is_nonunit hξ fun t => by
      have g := delta_lower_bound_by_j Z hℓ (pc s) (pc fun i => !s i) (n * t)
      simp only [j_kernel_as_function Z (pc _) (pc _), col_dot_symm, homogeneity_of_opaque_function p_is_nonunit.le] at g
      simp only [j_kernel_as_function Z (plus true) (plus false)]
      linarith
    rw [hsq]
    linarith
  have key := (Finset.sum_le_sum fun s _ => diag s).trans
    ((katet_metric_space.flip_triangle_inequality _ fun s => special_mu_set ⟨_, pc s⟩).trans_eq
      (Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => by
        rw [(h_cone_admissibility ⟨_, pc s⟩ ⟨_, pc _⟩).2.2.2, single_flip_pairing_invariance hx (Z.model.limit_of_primewise_limit.f_prime_additive ℓ hℓ)]))
  simp at key
  nlinarith
theorem delta_eq_j_nonneg_shift (hx : x.exact_normal_structure) (hx' : x'.exact_normal_structure) {ϑ : ℝ} (h_threshold_pos : 0 ≤ ϑ) :
    Z.Δ ℓ (zeta_measure_structure.pair_height_add x x' ϑ) = Z.J (zeta_measure_structure.pair_height_add x x' ϑ) := by
  obtain ⟨I, hI⟩ := path_x.finite_support_union (fun b : Bool => if b then x else x')
    fun b => by cases b; exacts [hx', hx]
  obtain ⟨special_mu_set, h_cone_admissibility⟩ := exists_embedding_with_delta_isometry Z hℓ R
  have le (t : ℝ) := And.intro (Z.model.limit_of_primewise_limit.le ℓ hℓ _ (scaled_pair_preserves_Q hx hx' t))
    (Z.model.limit_of_primewise_limit.le ℓ hℓ _ (scaled_pair_preserves_Q hx' hx t))
  have e := antitone_integral_equality (h_cone_admissibility ⟨x, hx⟩ ⟨x', hx'⟩).1 (j_kernel_integrability_and_integral Z hx hx').1
    (fun t => add_le_add (sub_le_sub_right (le t).1 _) (sub_le_sub_right (le t).2 _))
    (j_integral_le_delta_integral_symmetric_excess_distance_3 Z hℓ R hI) (h_cone_admissibility ⟨x, hx⟩ ⟨x', hx'⟩).2.1 (by
      rw [j_kernel_as_function Z hx hx']
      exact continuous_const.mul (continuous_of_d _)) h_threshold_pos
  have := le ϑ
  simp only [val_power_bound] at e
  linarith [this.1, this.2]
end Prime

end entropy_decomposition_determinant.symmetric_excess_distance
