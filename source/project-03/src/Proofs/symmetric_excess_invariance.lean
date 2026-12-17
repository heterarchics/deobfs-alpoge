module

public import Proofs.jacobian_normalization_convergence
public import Proofs.gaussian_integral_bounds
import Proofs.gaussian_measure_approximation

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.symmetric_excess_distance
open normed_smul_metric_space katet_metric_space
set_option warn.classDefReducibility false

section height_data_structure_ultrafilter_limit_independence
variable {N : Type} [class_with_size_at_least_two N] {Q : path_x N → Prop} {f : functional_on_states_type N} {x x' : path_x N}

theorem intermediate_point_in_set (hx : Q x) (hx' : Q x') (ϑ : ℝ) : (zeta_function_structure.computable_pair_computable_function_closure_5_2 x x' ϑ).valid_basis_conditions Q :=
  ⟨fun b => by cases b; exacts [hx, hx'], fun _ => ⟨true, fun _ => rfl⟩⟩

theorem function_symmetry_intermediate (h : entropy_admissibility Q f) (hx : Q x) (hx' : Q x') (ϑ : ℝ) :
    f (zeta_function_structure.computable_pair_computable_function_closure_5_2 x x' ϑ) = ϑ + f (zeta_function_structure.computable_pair_computable_function_closure_5_2 x' x (-ϑ)) := by
  have le : ∀ {x x' : path_x N}, Q x → Q x' → ∀ ϑ, f (zeta_function_structure.computable_pair_computable_function_closure_5_2 x x' ϑ) ≤ ϑ + f (zeta_function_structure.computable_pair_computable_function_closure_5_2 x' x (-ϑ)) :=
    fun {x x'} hx hx' ϑ => by
      have boolean_component_weight := intermediate_point_in_set hx' hx (-ϑ)
      have raise := h.raise _ ϑ boolean_component_weight
      rw [Fintype.card_unit, Nat.cast_one, one_mul, add_comm] at raise
      rw [← raise]
      refine h.mono _ _ 1 1 (Matrix.of fun b b' => if b = b' then 0 else 1) ⟨boolean_component_weight.1, boolean_component_weight.2⟩ (intermediate_point_in_set hx hx' ϑ)
        (Matrix.one_mul 1) (Matrix.one_mul 1) ?_ ?_
      · ext _ b
        rw [Matrix.one_mul, Matrix.mul_apply]
        cases b <;> simp [zeta_function_structure.computable_pair_computable_function_closure_5_2, zeta_function_structure.replace_coefficients_basis_system_property_preservation]
      · rintro (_ | _) (_ | _) <;> simp [zeta_function_structure.computable_pair_computable_function_closure_5_2, zeta_function_structure.replace_coefficients_basis_system_property_preservation]
  have back := le hx' hx (-ϑ)
  rw [neg_neg] at back
  linarith [le hx hx' ϑ]

variable (f x x') in
def distance_p1X_2L (ϑ : ℝ) : ℝ := (f (zeta_function_structure.computable_pair_computable_function_closure_5_2 x x' ϑ) - ϑ) + (f (zeta_function_structure.computable_pair_computable_function_closure_5_2 x' x ϑ) - ϑ)

theorem symmetric_excess_symmetry : distance_p1X_2L f x x' = distance_p1X_2L f x' x := funext fun _ => add_comm _ _

theorem symmetric_excess_perm_invariant (h : entropy_admissibility Q f) (hx : Q x) (hx' : Q x') {g : Equiv.Perm (coordinate_function_space N)} (hg : is_renaming_perm g) :
    distance_p1X_2L f (x.move g) (x'.move g) = distance_p1X_2L f x x' := by
  have e : ∀ {x x' : path_x N}, Q x → Q x' → ∀ ϑ, f (zeta_function_structure.computable_pair_computable_function_closure_5_2 (x.move g) (x'.move g) ϑ) = f (zeta_function_structure.computable_pair_computable_function_closure_5_2 x x' ϑ) :=
    fun hx hx' ϑ => by
      rw [← h.move _ g (intermediate_point_in_set hx hx' ϑ) hg]
      simp only [zeta_function_structure.computable_pair_computable_function_closure_5_2, zeta_function_structure.map_tuples, apply_ite (path_x.move g)]
  funext ϑ
  rw [distance_p1X_2L, e hx hx', e hx' hx, distance_p1X_2L]

theorem difference_operator_additive (h : entropy_admissibility Q f) (hx : Q x) (hx' : Q x') {I I' : Finset N} (hI : x.is_valid_path I) (hI' : x'.is_valid_path I)
    {w : path_x N} (hw : Q w) (hw' : w.is_valid_path I') (hd : Disjoint I I') : distance_p1X_2L f (x.add w) (x'.add w) = distance_p1X_2L f x x' := by
  have e : ∀ {x x' : path_x N}, Q x → Q x' → x.is_valid_path I → x'.is_valid_path I → ∀ ϑ,
      f (zeta_function_structure.computable_pair_computable_function_closure_5_2 (x.add w) (x'.add w) ϑ) = f (zeta_function_structure.computable_pair_computable_function_closure_5_2 x x' ϑ) := fun hx hx' hI hI' ϑ => by
    rw [← h.context _ I I' w (intermediate_point_in_set hx hx' ϑ) (fun b => by cases b; exacts [hI, hI']) hw hw' hd]
    simp only [zeta_function_structure.computable_pair_computable_function_closure_5_2, zeta_function_structure.map_tuples, apply_ite fun y : path_x N => y.add w]
  funext ϑ
  rw [distance_p1X_2L, e hx hx' hI hI', e hx' hx hI' hI, distance_p1X_2L]

variable [DecidableEq N]

theorem dist_eq_drop (R : valuation_data_entropy_decomposition_determinant_2 Q f) (h : entropy_admissibility Q f) (hx : Q x) (hx' : Q x') {n n' : R.T.X} (hn : n.pt.1 = R.U x)
    (hn' : n'.pt.1 = R.U x') (ϑ : ℝ) : chain_of_boxes.cross_rel n n' ϑ = f (zeta_function_structure.computable_pair_computable_function_closure_5_2 x x' ϑ) - ϑ := by
  have shift : (shifted_valued_lattice.shift ϑ n'.pt).1 = R.T.power_2 (-ϑ) n'.pt.1 := by
    rw [R.T.h_power_shift, neg_neg]
    rfl
  have idx := ring_like_structure_on_relation.as_difference_of_potential n.pt.2 (n.pt ⊓ shifted_valued_lattice.shift ϑ n'.pt).2
  rw [ring_like_structure_on_relation.top_index, Sublattice.coe_inf, R.T.rel_inf_eq_rel, R.T.rel_eq_zero_of_le_modular_lattice_metric inf_le_left, ENNReal.toReal_zero, sub_zero] at idx
  rw [← R.rel_toReal_equals_f_minus_theta hx hx' h, ← hn, ← hn', ← shift, idx]
  rfl

theorem symmetric_excess_pair_decomposition (R : valuation_data_entropy_decomposition_determinant_2 Q f) (h : entropy_admissibility Q f) (hx : Q x) (hx' : Q x') {n n' : R.T.X} (hn : n.pt.1 = R.U x)
    (hn' : n'.pt.1 = R.U x') : distance_p1X_2L f x x' = fun ϑ => chain_of_boxes.cross_rel n n' ϑ + chain_of_boxes.cross_rel n' n ϑ :=
  funext fun ϑ => by rw [dist_eq_drop R h hx hx' hn hn', dist_eq_drop R h hx' hx hn' hn, distance_p1X_2L]
end height_data_structure_ultrafilter_limit_independence

section bracketing_condition
variable {L : Type*} [Lattice L] [shifted_valued_lattice L] (F G : chain_of_boxes L)
theorem distance_nonneg_orthogonal_pair_lattice_steps (r : ℝ) : 0 ≤ chain_of_boxes.cross_rel F G r := valued_lattice.rel_nonneg_modular_lattice_metric_2 _ _
theorem pair_function_antitone : Antitone (chain_of_boxes.cross_rel F G) := fun _ _ h => valued_lattice.rel_antimono_right _ (G.shift_point_monotone h)
theorem dist_squared_integral_formula_symmetric_excess_distance_2 : dist F G ^ 2 = 2 * ∫ r in Ioi (0 : ℝ), (chain_of_boxes.cross_rel F G r + chain_of_boxes.cross_rel G F r) :=
  Real.sq_sqrt (mul_nonneg zero_le_two (integral_nonneg fun r => add_nonneg (distance_nonneg_orthogonal_pair_lattice_steps F G r) (distance_nonneg_orthogonal_pair_lattice_steps G F r)))
end bracketing_condition

section Cube
variable {q : ℕ} {I : Finset pair_index_type_entropy_decomposition_determinant} {x : Bool → path_x pair_index_type_entropy_decomposition_determinant}

variable (x) in
def box_set (A : Finset (Fin q)) (s : Fin q → Bool) : path_x pair_index_type_entropy_decomposition_determinant := path_x.finsum_x A fun i => (x (s i)).indicator_embed i

variable (I) in
def fin_curry_equiv (A : Finset (Fin q)) : Finset pair_index_type_entropy_decomposition_determinant := A.biUnion fun i => I.image (pair_index_type_entropy_decomposition_determinant.pair_shift i)

private theorem distinct_supports_disjoint {i j : Fin q} (h : i ≠ j) : Disjoint (I.image (pair_index_type_entropy_decomposition_determinant.pair_shift i)) (I.image (pair_index_type_entropy_decomposition_determinant.pair_shift j)) := by
  simp only [Finset.disjoint_left, Finset.mem_image]
  rintro _ ⟨n, -, rfl⟩ ⟨n', -, e⟩
  exact h (Fin.ext (pair_index_type_entropy_decomposition_determinant.pair_shift_injective e).1).symm

theorem new_index_support_disjoint {A : Finset (Fin q)} {i : Fin q} (h : i ∉ A) :
    Disjoint (I.image (pair_index_type_entropy_decomposition_determinant.pair_shift i)) (fin_curry_equiv I A) :=
  (Finset.disjoint_biUnion_right _ _ _).2 fun _ hj => distinct_supports_disjoint fun e => h (e ▸ hj)

theorem signed_vector_insert_decomposition (A : Finset (Fin q)) (i : Fin q) (s : Fin q → Bool) :
    box_set x (insert i A) s = ((x (s i)).indicator_embed i).add (box_set x A s) := path_x.sup_inf_insert_eq_add A i _

theorem eval_outside_support_unchanged {A : Finset (Fin q)} {i : Fin q} (h : i ∉ A) (s : Fin q → Bool) (b : Bool) :
    box_set x A (Function.update s i b) = box_set x A s := by
  have e : ∀ t, ∀ j ∈ A, (x (Function.update s i b j)).indicator_embed j t = (x (s j)).indicator_embed j t := fun t j hj => by
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hj h)]
  funext t
  simp only [box_set, path_x.finsum_x, Finset.sup_congr rfl (e t), Finset.inf_congr rfl (e t)]

variable (hx : ∀ b, (x b).is_valid_path I)
include hx

theorem eval_supported_on_I (A : Finset (Fin q)) (s : Fin q → Bool) : (box_set x A s).is_valid_path (fin_curry_equiv I A) :=
  path_x.sup_inf_support_union A _ _ (fun _ _ => (hx _).indicator_embed _) fun _ _ _ _ => distinct_supports_disjoint

variable {f : functional_on_states_type pair_index_type_entropy_decomposition_determinant} (h : entropy_admissibility path_x.exact_normal_structure f)
include h

theorem eval_swap_invariance (c : ℕ) (b : Bool) : distance_p1X_2L f ((x b).indicator_embed c) ((x !b).indicator_embed c) = distance_p1X_2L f (x true) (x false) := by
  obtain ⟨g, -, -, hg⟩ := exists_move_preserving_setoids c I
  rw [hg _ (hx _), hg _ (hx _), symmetric_excess_perm_invariant h ⟨I, hx _⟩ ⟨I, hx _⟩ g.2]
  cases b
  exacts [symmetric_excess_symmetry, rfl]

theorem eval_flip_distance_eq_base (s : Fin q → Bool) (i : Fin q) :
    distance_p1X_2L f (box_set x Finset.univ s) (box_set x Finset.univ (Function.update s i !s i)) = distance_p1X_2L f (x true) (x false) := by
  have out := Finset.notMem_erase i Finset.univ
  rw [← Finset.insert_erase (Finset.mem_univ i), signed_vector_insert_decomposition, signed_vector_insert_decomposition, eval_outside_support_unchanged out, Function.update_self,
    difference_operator_additive h ⟨_, (hx _).indicator_embed _⟩ ⟨_, (hx _).indicator_embed _⟩ ((hx _).indicator_embed _) ((hx _).indicator_embed _) ⟨_, eval_supported_on_I hx _ s⟩
      (eval_supported_on_I hx _ s) (new_index_support_disjoint out), eval_swap_invariance hx h]
end Cube

section Zero
variable (Z : normalization_structure) {x x' : path_x pair_index_type_entropy_decomposition_determinant}

theorem j_invariant_adds_theta_times_delta (hx : x.exact_normal_structure) (hx' : x'.exact_normal_structure) (ϑ : ℝ) :
    Z.J (zeta_function_structure.computable_pair_computable_function_closure_5_2 x x' ϑ) = ϑ + gaussian_truncated_expectation (dist (Z.F x) (Z.F x')) ϑ := by
  obtain ⟨p, q, r, h⟩ := Z.normal x x' hx hx'
  have law : step_function_structure_entropy_decomposition_determinant.joint_step_measure (Z.F x) (Z.F x') = gaussian_triangular_measure p q r :=
    step_function_structure_entropy_decomposition_determinant.pair_measure_unique _ _ fun a b => (quadrant_measure_formula p q r a b).trans (h a b).symm
  rw [Z.rep.J_integral_formula is_closed_entropy_decomposition_determinant_3 Z.model hx hx', law, call_option_integral_formula]
  rw [step_function_structure_entropy_decomposition_determinant.rep_distance_squared, law, variance_of_difference]

theorem j_distance_formula (hx : x.exact_normal_structure) (hx' : x'.exact_normal_structure) :
    distance_p1X_2L Z.J x x' = fun ϑ => 2 * gaussian_truncated_expectation (dist (Z.F x) (Z.F x')) ϑ := by
  funext ϑ
  rw [distance_p1X_2L, j_invariant_adds_theta_times_delta Z hx hx', j_invariant_adds_theta_times_delta Z hx' hx, dist_comm (Z.F x')]
  ring

theorem pythagorean_distance_disjoint_F {I I' : Finset pair_index_type_entropy_decomposition_determinant} {y y' : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.is_valid_path I) (hx' : x'.is_valid_path I) (hy : y.is_valid_path I')
    (hy' : y'.is_valid_path I') (hd : Disjoint I I') : dist (Z.F (x.add y)) (Z.F (x'.add y')) ^ 2 =
      dist (Z.F x) (Z.F x') ^ 2 + dist (Z.F y) (Z.F y') ^ 2 := by
  have step : ∀ {A : Finset pair_index_type_entropy_decomposition_determinant} {z : path_x pair_index_type_entropy_decomposition_determinant}, z.is_valid_path A → ∀ a,
      matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive (step_function_set path_x.exact_normal_structure Z.F A) Unit ((Z.F z).step a) := fun hz a => .gen ⟨_, a, ⟨_, hz⟩, hz, rfl⟩
  rw [Z.add _ _ _ _ hx hy hd, Z.add _ _ _ _ hx' hy' hd]
  exact finite_strict_complete_distance.Indep.indep_distance_pythagorean (Z.prod.indep_pair_indep hd) (matroid_structure_entropy_decomposition_determinant_2.closure_system_from_set _) (matroid_structure_entropy_decomposition_determinant_2.closure_system_from_set _) Z.rep.mass (step hx) (step hy)
    (step hx') (step hy') ((Z.rep.F_image_has_zero_mean is_closed_entropy_decomposition_determinant_3 Z.model ⟨I, hx⟩).1.trans
      (Z.rep.F_image_has_zero_mean is_closed_entropy_decomposition_determinant_3 Z.model ⟨I, hx'⟩).1.symm)

theorem j_integrable_and_integral_formula (hx : x.exact_normal_structure) (hx' : x'.exact_normal_structure) : IntegrableOn (distance_p1X_2L Z.J x x') (Ioi 0) ∧
    dist (Z.F x) (Z.F x') ^ 2 = 2 * ∫ ϑ in Ioi 0, distance_p1X_2L Z.J x x' ϑ := Z.rep.dist_sq_formula_geodesic_square_embedding is_closed_entropy_decomposition_determinant_3 Z.model hx hx'

theorem flip_distance_cardinality_formula {q : ℕ} {I : Finset pair_index_type_entropy_decomposition_determinant} {x : Bool → path_x pair_index_type_entropy_decomposition_determinant} (hx : ∀ b, (x b).is_valid_path I) (A : Finset (Fin q))
    (s : Fin q → Bool) : dist (Z.F (box_set x A s)) (Z.F (box_set x A fun i => !s i)) ^ 2 =
      A.card * dist (Z.F (x true)) (Z.F (x false)) ^ 2 := by
  induction A using Finset.induction_on with
  | empty => simp [box_set, path_x.sup_inf_empty_eq_zero]
  | insert i A hi ih =>
    rw [signed_vector_insert_decomposition, signed_vector_insert_decomposition, pythagorean_distance_disjoint_F Z ((hx _).indicator_embed _) ((hx _).indicator_embed _) (eval_supported_on_I hx _ _) (eval_supported_on_I hx _ _)
      (new_index_support_disjoint hi), ih, (j_integrable_and_integral_formula Z ⟨_, (hx _).indicator_embed _⟩ ⟨_, (hx _).indicator_embed _⟩).2,
      eval_swap_invariance hx Z.model.f_is_additive, ← (j_integrable_and_integral_formula Z ⟨_, hx _⟩ ⟨_, hx _⟩).2, Finset.card_insert_of_notMem hi]
    push_cast
    ring
end Zero

section Prime
variable (Z : normalization_structure) {ℓ : ℕ} (hℓ : ℓ.Prime) {x x' : path_x pair_index_type_entropy_decomposition_determinant}
include hℓ

theorem log_bound_j_minus_delta {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : zeta_function_structure pair_index_type_entropy_decomposition_determinant ρ κ}
    (hs : s.valid_basis_conditions path_x.exact_normal_structure) {C : ℝ} (hC : ∀ sh w, doubly_stochastic_support s.v sh w → entropy_like_sum s.v w ≤ C) :
    Real.log ℓ * (Z.J s - Z.Δ ℓ s) ≤ C := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨sh, w, -, hw, le⟩ := Z.model.limit_of_primewise_limit.star s hs {ℓ} (by simpa using hℓ) ε hε
  rw [Finset.sum_singleton] at le
  exact le.trans (add_le_add (hC sh w hw) le_rfl)

theorem j_minus_two_le_delta (hx : x.exact_normal_structure) (hx' : x'.exact_normal_structure) (ϑ : ℝ) : distance_p1X_2L Z.J x x' ϑ - 2 ≤ distance_p1X_2L (Z.Δ ℓ) x x' ϑ := by
  have one : ∀ {x x' : path_x pair_index_type_entropy_decomposition_determinant}, x.exact_normal_structure → x'.exact_normal_structure → Z.J (zeta_function_structure.computable_pair_computable_function_closure_5_2 x x' ϑ) - Z.Δ ℓ (zeta_function_structure.computable_pair_computable_function_closure_5_2 x x' ϑ) ≤ 1 :=
    fun hx hx' => by
      have two : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.two_le
      refine le_of_mul_le_mul_left ?_ (Real.log_pos (one_lt_two.trans_le two))
      rw [mul_one]
      exact (log_bound_j_minus_delta Z hℓ (intermediate_point_in_set hx hx' ϑ) fun _ _ => bool_matrix_cost_le_log_two).trans (Real.log_le_log two_pos two)
  rw [distance_p1X_2L, distance_p1X_2L]
  linarith [one hx hx', one hx' hx]

variable (R : valuation_data_entropy_decomposition_determinant_2 path_x.exact_normal_structure (Z.Δ ℓ))
include R

theorem exists_embedding_via_delta : ∃ n : {x : path_x pair_index_type_entropy_decomposition_determinant // x.exact_normal_structure} → R.T.X, ∀ x x', IntegrableOn (distance_p1X_2L (Z.Δ ℓ) x.1 x'.1) (Ioi 0) ∧
    Antitone (distance_p1X_2L (Z.Δ ℓ) x.1 x'.1) ∧ (∀ ϑ, 0 ≤ distance_p1X_2L (Z.Δ ℓ) x.1 x'.1 ϑ) ∧
      dist (n x) (n x') ^ 2 = 2 * ∫ ϑ in Ioi 0, distance_p1X_2L (Z.Δ ℓ) x.1 x'.1 ϑ := by
  have hf := Z.model.prime_power_valuation_bound hℓ
  choose n hn _ using fun x : {x : path_x pair_index_type_entropy_decomposition_determinant // x.exact_normal_structure} => R.congruence_one_map_shift is_closed_entropy_decomposition_determinant_3 Z.model hf x.2
  refine ⟨n, fun x x' => ?_⟩
  rw [symmetric_excess_pair_decomposition R hf.f_is_additive x.2 x'.2 (hn x) (hn x')]
  exact ⟨(chain_of_boxes.integrable_on_positive_reals_of_pair_function _ _).add (chain_of_boxes.integrable_on_positive_reals_of_pair_function _ _), (pair_function_antitone _ _).add (pair_function_antitone _ _),
    fun _ => add_nonneg (distance_nonneg_orthogonal_pair_lattice_steps _ _ _) (distance_nonneg_orthogonal_pair_lattice_steps _ _ _), dist_squared_integral_formula_symmetric_excess_distance_2 _ _⟩

theorem j_integral_le_delta_integral_symmetric_excess_distance_2 {I : Finset pair_index_type_entropy_decomposition_determinant} {x : Bool → path_x pair_index_type_entropy_decomposition_determinant} (hx : ∀ b, (x b).is_valid_path I) :
    ∫ ϑ in Ioi 0, distance_p1X_2L Z.J (x true) (x false) ϑ ≤ ∫ ϑ in Ioi 0, distance_p1X_2L (Z.Δ ℓ) (x true) (x false) ϑ := by
  obtain ⟨n, hn⟩ := exists_embedding_via_delta Z hℓ R
  have plus : ∀ b, (x b).exact_normal_structure := fun b => ⟨I, hx b⟩
  refine integral_upper_bound_via_n_scaling (j_integrable_and_integral_formula Z (plus _) (plus _)).1 fun k hk ξ hξ => ?_
  have pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  let y : (Fin (k ^ 2) → Bool) → {x : path_x pair_index_type_entropy_decomposition_determinant // x.exact_normal_structure} :=
    fun s => ⟨box_set x Finset.univ s, _, eval_supported_on_I hx _ s⟩
  have diag : ∀ s, 2 * ((k : ℝ) ^ 2 * (∫ t in (0 : ℝ)..ξ, distance_p1X_2L Z.J (x true) (x false) t) - 2 * k * ξ) ≤
      dist (n (y s)) (n (y fun i => !s i)) ^ 2 := fun s => by
    obtain ⟨int, -, nonneg, e⟩ := hn (y s) (y fun i => !s i)
    have dist : dist (Z.F (y s)) (Z.F (y fun i => !s i)) = k * dist (Z.F (x true)) (Z.F (x false)) := by
      rw [← sq_eq_sq₀ dist_nonneg (by positivity), flip_distance_cardinality_formula Z hx, mul_pow]
      simp
    rw [e]
    refine mul_le_mul_of_nonneg_left (integral_lower_bound_via_scaling ?_ int nonneg pos hξ fun t => ?_) zero_le_two
    · exact j_distance_formula Z (plus _) (plus _) ▸ (continuity_of_gaussian_truncated_expectation _).const_mul 2
    · refine le_of_eq_of_le ?_ (j_minus_two_le_delta Z hℓ (y s).2 (y _).2 _)
      simp only [j_distance_formula Z (plus _) (plus _), j_distance_formula Z (y _).2 (y _).2, dist, homogeneity_of_opaque_function pos.le]
      ring
  have edge : ∀ s i, dist (n (y s)) (n (y (Function.update s i !s i))) ^ 2 =
      2 * ∫ ϑ in Ioi 0, distance_p1X_2L (Z.Δ ℓ) (x true) (x false) ϑ := fun s i => by
    rw [(hn _ _).2.2.2, eval_flip_distance_eq_base hx (Z.model.limit_of_primewise_limit.f_is_additive ℓ hℓ)]
  have box_set := (Finset.sum_le_sum fun s _ => diag s).trans (boolean_flip_distance_bound (k ^ 2) fun s => n (y s))
  simp only [edge, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow] at box_set
  linarith [le_of_mul_le_mul_left box_set (Nat.cast_pos.2 Fintype.card_pos)]

theorem delta_eq_j_on_flow (hx : x.exact_normal_structure) (hx' : x'.exact_normal_structure) {ϑ : ℝ} (h_threshold_pos : 0 ≤ ϑ) :
    Z.Δ ℓ (zeta_function_structure.computable_pair_computable_function_closure_5_2 x x' ϑ) = Z.J (zeta_function_structure.computable_pair_computable_function_closure_5_2 x x' ϑ) := by
  have le : ∀ {x x' : path_x pair_index_type_entropy_decomposition_determinant}, x.exact_normal_structure → x'.exact_normal_structure → ∀ ϑ, Z.Δ ℓ (zeta_function_structure.computable_pair_computable_function_closure_5_2 x x' ϑ) ≤ Z.J (zeta_function_structure.computable_pair_computable_function_closure_5_2 x x' ϑ) :=
    fun hx hx' ϑ => Z.model.limit_of_primewise_limit.le ℓ hℓ _ (intermediate_point_in_set hx hx' ϑ)
  obtain ⟨I, hI⟩ := path_x.loc_finite_support (fun b => bif b then x else x') fun b => by cases b; exacts [hx', hx]
  obtain ⟨n, hn⟩ := exists_embedding_via_delta Z hℓ R
  obtain ⟨int, anti, -⟩ := hn ⟨x, hx⟩ ⟨x', hx'⟩
  have e := antitone_integral_equality_implies_pointwise_equality int (j_integrable_and_integral_formula Z hx hx').1
    (fun t => add_le_add (sub_le_sub_right (le hx hx' t) t) (sub_le_sub_right (le hx' hx t) t))
    (j_integral_le_delta_integral_symmetric_excess_distance_2 Z hℓ R hI) anti (j_distance_formula Z hx hx' ▸ (continuity_of_gaussian_truncated_expectation _).const_mul 2) h_threshold_pos
  rw [distance_p1X_2L, distance_p1X_2L] at e
  linarith [le hx hx' ϑ, le hx' hx ϑ]
end Prime

end entropy_decomposition_determinant.symmetric_excess_distance
