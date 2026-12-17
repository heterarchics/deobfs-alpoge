module

public import Proofs.sc_growth_condition_bounds
public import Proofs.empty_module_17
import Proofs.modular_shift_approximation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space

variable {Γ Δ : Type}

def lift_vec_to_O {q : ℕ} (X : product_finite_type → ZMod q) : product_finite_type → ℤ := fun ω => ((X ω).val : ℤ)
def slice_by_fixed_q (m : ℕ) (V : product_finite_type → ℤ) : product_finite_type → ZMod m := fun ω => (V ω : ZMod m)
def shift_label {q : ℕ} (X : product_finite_type → ZMod q) (V : product_finite_type → ℤ) : product_finite_type → ZMod q := fun ω => X ω + (V ω : ZMod q)
def zmod_equidistribution_main (s : Sc) {m : ℕ} [NeZero m] (E : product_finite_type → ZMod m) (V : product_finite_type → ℤ) : Prop :=
  uniform_random_variable E ∧ probability_x (fun ω => E ω ≠ slice_by_fixed_q m V ω) ≤ s.J⁻¹ ^ 4
instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩
instance (p : Nat.Primes) : NeZero (p : ℕ) := ⟨p.2.ne_zero⟩
def parameter_size_constraints_complexity_degree_bounds (s : Sc) (n C₀ : ℕ) (V : product_finite_type → ℤ) : Prop := Loc V ∧ ∀ p : divisibility_constraints_full C₀ s.J,
  ∃ E : product_finite_type → ZMod ((p.1 : ℕ) ^ n), uniform_random_variable E ∧ probability_x (fun ω => E ω ≠ slice_by_fixed_q _ V ω) ≤ 2 * s.J⁻¹ ^ 5
open Classical in
def equidistribution_bound_probabilistic_independence_bounds (J z : ℝ) (L : product_finite_type → ℤ) : Prop :=
  ∃ I, tree_node_tree_pullback_submodule.is_pull_family (Setoid.ker L) I ∧ ∀ A : Set ℤ, |approx_probability I (fun ω => L ω ∈ A) -
    (((Finset.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).filter (· ∈ A)).card : ℝ) /
      (2 * ⌊Real.exp z⌋ + 1)| ≤ J⁻¹ ^ 5
def shifted_index_map (z : ℝ) (l : ℕ) : product_finite_type → ℤ :=
  fun ω => lift_vec_to_O (crt_push_filter (2 * ⌊Real.exp z⌋₊ + 1) l) ω - ⌊Real.exp z⌋₊
def box_level_from_exponential (z : ℝ) (l : ℕ) : pair_index_type_entropy_decomposition_determinant := index_split (2 * ⌊Real.exp z⌋₊ + 1) l

structure Box (q q' : ℕ) where
  box_dim : ℕ
  box_nat : ℕ
  ne : index_split q box_dim ≠ index_split q' box_nat
  g : ℕ → equiv_relabeling_as_monodromy_matrix
  g_add : ∀ v v', g (v + v') = g v * g v'
  reindex_2 : ∀ v, Renaming (g v).1 {index_split q box_dim, index_split q' box_nat}
  variable_inl : ∀ v : ℕ, loc_action (g v) (crt_push_filter q box_dim) = shift_label (crt_push_filter q box_dim) fun ω => v * lift_vec_to_O (crt_push_filter q' box_nat) ω
  variable_inl_shifted : ∀ v, loc_action (g v) (crt_push_filter q' box_nat) = crt_push_filter q' box_nat
namespace Box
variable {q q' : ℕ} (B : Box q q')
abbrev X : product_finite_type → ZMod q := crt_push_filter q B.box_dim
abbrev Y : product_finite_type → ZMod q' := crt_push_filter q' B.box_nat
abbrev I : Finset pair_index_type_entropy_decomposition_determinant := {index_split q B.box_dim, index_split q' B.box_nat}
theorem unit_interval_measure [NeZero q] [NeZero q'] (h : 2 ≤ q) (h' : 2 ≤ q') : uniform_random_variable (shifted_pair B.X B.Y) := by
  exact indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨modular_update_probability.eval_is_monic h _, modular_update_probability.eval_is_monic h' _, modular_update_probability.eval_indep_distinct_vars B.ne⟩
theorem box_x_y_mutual_relation (h : 2 ≤ q) (h' : 2 ≤ q') :
    measurable_wrt (shifted_pair B.X B.Y) (coordinate_projection_probabilistic_independence_bounds B.I) ∧ measurable_wrt (coordinate_projection_probabilistic_independence_bounds B.I) (shifted_pair B.X B.Y) := by
  haveI : NeZero q := ⟨by omega⟩
  haveI : NeZero q' := ⟨by omega⟩
  refine ⟨fun ω ω' e => ?_, fun ω ω' e => funext fun ⟨n, hn⟩ => ?_⟩
  · exact Prod.ext
      (congrArg (fun x => (Fin.val x : ZMod q)) (congrFun e ⟨_, Finset.mem_insert_self _ _⟩))
      (congrArg (fun x => (Fin.val x : ZMod q'))
        (congrFun e ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩))
  · rcases Finset.mem_insert.1 hn with rfl | hn
    · exact (modular_update_probability.decompose_zmod_fin h B.box_dim).injective (congrArg Prod.fst e)
    · obtain rfl := Finset.mem_singleton.1 hn
      exact (modular_update_probability.decompose_zmod_fin h' B.box_nat).injective (congrArg Prod.snd e)
end Box
set_option linter.unusedVariables false in
theorem box_existence_from_inequality {q q' : ℕ} (h : 2 ≤ q) (h' : 2 ≤ q') {box_dim box_nat : ℕ} (ne : index_split q box_dim ≠ index_split q' box_nat) :
    ∃ B : Box q q', B.box_dim = box_dim ∧ B.box_nat = box_nat := by
  haveI : NeZero q := ⟨by omega⟩
  exact ⟨⟨box_dim, box_nat, ne, fun v => modular_update_probability.update_group_element h ne v,
    fun v v' => by rw [Nat.cast_add, modular_update_probability.renaming_mul_homomorphism], fun v => modular_update_probability.renaming_supported_on_pair h ne v,
    fun v => modular_update_probability.renaming_action_on_q_eval h ne v, fun v => modular_update_probability.renaming_fixes_qprime_eval h ne v⟩, rfl, rfl⟩
theorem exists_element_not_in_finset (q : ℕ) (I : Finset pair_index_type_entropy_decomposition_determinant) : ∃ l, index_split q l ∉ I := by
  exact (Infinite.exists_notMem_finset (I.image Prod.snd)).imp fun l hl h =>
    hl (Finset.mem_image_of_mem Prod.snd h)
theorem depends_on_singleton_modular_update_probability_3 (q l : ℕ) :
    DependsOn (crt_push_filter q l) (({index_split q l} : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) := by
  exact modular_update_probability.depends_on_singleton_modular_update_probability_3 q l
theorem exists_transformed_element_outside_finset (q l : ℕ) (I : Finset pair_index_type_entropy_decomposition_determinant) :
    ∃ (g : equiv_relabeling_as_monodromy_matrix) (l' : ℕ), index_split q l' ∉ I ∧ loc_action g (crt_push_filter q l) = crt_push_filter q l' := by
  obtain ⟨g, I', hd, τ, hg, -, hI, -⟩ := exists_disjoint_extension {index_split q l} I
  have hm : apply_perm_at_index τ (index_split q l) ∈ I' := hI ▸ Finset.mem_image_of_mem _ (Finset.mem_singleton_self _)
  refine ⟨g, τ (q - 2) l, fun h => Finset.disjoint_left.1 hd hm (Finset.mem_union_right _ h),
    funext fun ω => ?_⟩
  show ((g.1.symm ω (index_split q l) : ℕ) : ZMod q) = _
  rw [hg]
  rfl
theorem independent_extension_with_bound [Fintype Γ] {Z : product_finite_type → Δ} {V E₀ : product_finite_type → Γ} (hV : Loc V) (h₀ : uniform_random_variable E₀)
    (hi : Indep E₀ Z)
    (I : Finset pair_index_type_entropy_decomposition_determinant) : ∃ (E : product_finite_type → Γ) (U : Finset pair_index_type_entropy_decomposition_determinant), Disjoint I U ∧ uniform_random_variable E ∧ Indep E Z ∧
      probability_x (fun ω => E ω ≠ V ω) ≤ probability_x (fun ω => E₀ ω ≠ V ω) ∧ measurable_wrt E (shifted_pair (shifted_pair Z V) (coordinate_projection_probabilistic_independence_bounds U)) := by
  exact modular_update_probability.independent_extension_with_bound hV h₀ hi I
theorem zmod_equidistribution_main.loc_action {s : Sc} {m : ℕ} [NeZero m] {E : product_finite_type → ZMod m} {V : product_finite_type → ℤ} (h : zmod_equidistribution_main s E V)
    (hV : Loc V) (g : equiv_relabeling_as_monodromy_matrix) :
    zmod_equidistribution_main s (loc_action g E) (loc_action g V) := by
  exact ⟨h.1.loc_action g, (prob_action_invariant g (A := fun ω => E ω ≠ slice_by_fixed_q m V ω)
    (modular_update_probability.loc_pair_fst_snd h.1.1 (hV.comp _) Ne)).trans_le h.2⟩
theorem exceptional_set_degree_bound {q : ℕ} [NeZero q] {X : product_finite_type → ZMod q} {V : product_finite_type → ℤ} (hX : uniform_random_variable X) (hi : Indep X V)
    {m : ℝ}
    (hm : ∀ ω, |(V ω : ℝ)| ≤ m) : probability_x (fun ω => lift_vec_to_O (shift_label X V) ω ≠ lift_vec_to_O X ω + V ω) ≤ m / q := by
  exact modular_update_probability.exceptional_set_degree_bound hX hi hm
theorem decompose_finsupp_low_high {q m : ℕ} [NeZero q] [NeZero m] (hm : m ≤ q) {X : product_finite_type → ZMod q} {Z : product_finite_type → Δ}
    (hX : uniform_random_variable X) (hi : Indep X Z) : ∃ (E : product_finite_type → ZMod m) (Q : product_finite_type → Fin (q / m)), uniform_random_variable (shifted_pair E Q) ∧
      Indep (shifted_pair E Q) Z ∧
      probability_x (fun ω => lift_vec_to_O X ω ≠ lift_vec_to_O E ω + m * (Q ω : ℕ)) ≤ m / q := by
  have : NeZero (q / m) := ⟨(Nat.div_pos hm (NeZero.pos m)).ne'⟩
  obtain ⟨E, K, hE, hi', hτ⟩ := modular_update_probability.exp_double_exp_bound (m := m) rfl hX hi
  let e := (Equiv.refl (ZMod m)).prodCongr (modular_update_probability.fin_equiv_zmod_modular_update_probability_3 (q / m)).symm
  exact ⟨E, fun ω => (modular_update_probability.fin_equiv_zmod_modular_update_probability_3 _).symm (K ω), hE.comp (equiv_is_valid e),
    modular_update_probability.indep_of_measurable_right hi' fun _ _ h => congrArg e h, hτ⟩
private theorem eventually_bounded (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in filter_at_infinity, s.J ^ 20 ≤ s.pred_B n C₀ ∧
    ∀ p : divisibility_constraints_full C₀ s.J, (((p.1 : ℕ) ^ n : ℕ) : ℝ) * s.J ^ 20 ≤ s.pred_B n C₀ := by
  filter_upwards [eventually_bounded_quantities n h, J_eventually_ge_const 1] with s hs left_kernel_of_one_minus_eps
  have h1 : 1 ≤ 2 * s.J ^ C₀ := by nlinarith [one_le_pow₀ (n := C₀) left_kernel_of_one_minus_eps]
  refine ⟨le_trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ h1)) hs.2.2,
    fun p => le_trans ?_ hs.2.2⟩
  gcongr
  push_cast
  exact (pow_le_pow_left₀ (by positivity) p.2.2 n).trans (pow_le_pow_right₀ h1 (by omega))
private theorem ratio_bound_from_power_inequality {J a q : ℝ} (left_kernel_of_one_minus_eps : 2 ≤ J) (ha : 0 ≤ a) (h : a * J ^ 15 ≤ q)
    (hq : 0 < q) :
    a ≤ q ∧ 64 * (a / q) ≤ J⁻¹ ^ 5 := by
  have eval_sum_result : 64 * J ^ 5 ≤ J ^ 15 := by
    nlinarith [pow_le_pow_left₀ (by norm_num) left_kernel_of_one_minus_eps 10, pow_pos (by linarith : (0 : ℝ) < J) 5]
  refine ⟨by nlinarith [one_le_pow₀ (n := 15) (by linarith : (1 : ℝ) ≤ J)], ?_⟩
  rw [inv_pow, ← one_div, mul_div_assoc',
    div_le_div_iff₀ hq (pow_pos (show (0 : ℝ) < J by linarith) 5)]
  linarith [mul_le_mul_of_nonneg_left eval_sum_result ha]
private theorem eventually_exists_good_approximation (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in filter_at_infinity, ∀ (q : ℕ) [NeZero q]
    (X : product_finite_type → ZMod q)
    (c : ℤ), s.pred_B n C₀ ≤ q → uniform_random_variable X → ∀ p : divisibility_constraints_full C₀ s.J, ∃ E : product_finite_type → ZMod ((p.1 : ℕ) ^ n), uniform_random_variable E ∧
      probability_x (fun ω => E ω ≠ slice_by_fixed_q _ (fun ω => lift_vec_to_O X ω - c) ω) ≤ s.J⁻¹ ^ 5 := by
  filter_upwards [eventually_bounded n h, J_eventually_ge_const 2] with s hb left_kernel_of_one_minus_eps q _ X c hq hX p
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 (NeZero.pos q)
  have m0 := Nat.cast_nonneg (α := ℝ) ((p.1 : ℕ) ^ n)
  have hm := ratio_bound_from_power_inequality left_kernel_of_one_minus_eps m0 (q := q) ((mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by linarith) (by norm_num)) m0).trans
      ((hb.2 p).trans (by exact_mod_cast hq))) hq'
  obtain ⟨E, hE, -, hτ⟩ := modular_update_probability.basis_reindex_existence (m := (p.1 : ℕ) ^ n) (by exact_mod_cast hm.1) hX
    (modular_update_probability.indep_trivial hX.1)
  refine ⟨fun ω => E ω - c, hE.comp (equiv_is_valid (Equiv.subRight (c : ZMod ((p.1 : ℕ) ^ n)))),
    (modular_update_probability.probability_congr fun ω => ?_).trans_le (hτ.trans ?_)⟩
  · simp only [slice_by_fixed_q, lift_vec_to_O, Int.cast_sub, Int.cast_natCast, ne_eq, sub_left_inj]
  · linarith [div_nonneg m0 hq'.le]
theorem eventually_satisfies_probabilistic_independence_bounds (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in filter_at_infinity, ∀ (q : ℕ) [NeZero q]
    (X : product_finite_type → ZMod q),
    s.pred_B n C₀ ≤ q → uniform_random_variable X → parameter_size_constraints_complexity_degree_bounds s n C₀ (lift_vec_to_O X) := by
  filter_upwards [eventually_exists_good_approximation n h, J_eventually_ge_const 0] with s hs left_kernel_of_one_minus_eps q _ X hq hX
  refine ⟨hX.1.comp fun x => (x.val : ℤ), fun p => ?_⟩
  obtain ⟨E, hE, hτ⟩ := hs q X 0 hq hX p
  simp only [sub_zero] at hτ
  exact ⟨E, hE, hτ.trans (by linarith [pow_nonneg (inv_nonneg.2 left_kernel_of_one_minus_eps) 5])⟩
theorem parameter_size_constraints_complexity_degree_bounds.hat : ∀ᶠ s : Sc in filter_at_infinity, ∀ {n C₀ : ℕ} {V : product_finite_type → ℤ}, parameter_size_constraints_complexity_degree_bounds s n C₀ V → ∀ p : divisibility_constraints_full C₀ s.J,
    ∃ E : product_finite_type → ZMod ((p.1 : ℕ) ^ n), zmod_equidistribution_main s E V := by
  filter_upwards [J_eventually_ge_const 2] with s left_kernel_of_one_minus_eps n C₀ V hV p
  obtain ⟨E, hE, hτ⟩ := hV.2 p
  exact ⟨E, hE, hτ.trans (by
    nlinarith [inv_anti₀ two_pos left_kernel_of_one_minus_eps, pow_nonneg (inv_nonneg.2 (by linarith : (0 : ℝ) ≤ s.J)) 4])⟩
theorem entropy_bound_eventually_probabilistic_independence_bounds_3 (c : ℕ) : ∀ᶠ s : Sc in filter_at_infinity, ∀ τ N : ℝ, 0 ≤ τ → τ ≤ s.J⁻¹ ^ 3 → N ≤ s.J →
    s.lam ^ c * √(Real.binEntropy τ + τ * N) ≤ s.sc_inv_lam_pow_c c := by
  filter_upwards [u_eventually_positive_approximate_embedding_pairing, J_dominates_const_times_lam_pow 3 (c * (2 * 2))] with s ⟨h2, h3, h4⟩ left_kernel_of_one_minus_eps τ N h0 hτ hN
  have eisenstein_lambert_series : 0 < s.J := by linarith
  have relative_measure_of_cell_submodule := pow_pos (by linarith : 0 < s.lam) c
  have i0 := inv_nonneg.2 eisenstein_lambert_series.le
  have i_two_ge_one : s.J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hτ1 : τ ≤ s.J⁻¹ ^ 2 := hτ.trans (pow_le_pow_of_le_one i0 i_two_ge_one (by norm_num))
  have := modular_update_probability.bin_entropy_sqrt_bound h0 (hτ1.trans (pow_le_one₀ i0 i_two_ge_one))
  have := Real.sqrt_le_iff.2 ⟨i0, hτ1⟩
  have := mul_le_mul_of_nonneg_right hτ1 eisenstein_lambert_series.le
  have : s.J⁻¹ ^ 2 * s.J = s.J⁻¹ := by rw [pow_two, mul_assoc, inv_mul_cancel₀ eisenstein_lambert_series.ne', mul_one]
  have : 3 * s.J⁻¹ ≤ (s.sc_inv_lam_pow_c c ^ 2) ^ 2 := by
    rw [Sc.sc_inv_lam_pow_c, ← pow_mul, ← pow_mul, inv_pow, ← div_eq_mul_inv, div_le_iff₀ eisenstein_lambert_series, inv_mul_eq_div,
      le_div_iff₀ (pow_pos (by linarith) _)]
    exact left_kernel_of_one_minus_eps
  calc _ ≤ s.lam ^ c * s.sc_inv_lam_pow_c c ^ 2 := mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.2
        ⟨by positivity, by linarith [mul_le_mul_of_nonneg_left hN h0]⟩) relative_measure_of_cell_submodule.le
    _ = s.sc_inv_lam_pow_c c := by rw [Sc.sc_inv_lam_pow_c, inv_pow, pow_two, ← mul_assoc, mul_inv_cancel₀ relative_measure_of_cell_submodule.ne', one_mul]
theorem equidistribution_bound_probabilistic_independence_bounds.depends_on {J z : ℝ} {L : product_finite_type → ℤ} (h : equidistribution_bound_probabilistic_independence_bounds J z L) : Loc L := by
  exact h.imp fun _ h => depends_on_iff_ker_partition.2 h.1
open Classical in
private theorem indep_summable_iff {J z : ℝ} {L : product_finite_type → ℤ} : equidistribution_bound_probabilistic_independence_bounds J z L ↔ Loc L ∧
    ∀ A : Set ℤ, |probability_x (fun ω => L ω ∈ A) -
      𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0| ≤
        J⁻¹ ^ 5 := by
  have e : ∀ A : Set ℤ, (((Finset.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).filter (· ∈ A)).card : ℝ) /
      (2 * ⌊Real.exp z⌋ + 1) = 𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊,
        if a ∈ A then (1 : ℝ) else 0 := fun A => by
    rw [Finset.expect_eq_sum_div_card, Finset.sum_boole, Int.card_Icc,
      ← Int.natCast_floor_eq_floor (Real.exp_pos z).le]
    congr 1
    norm_cast
    omega
  constructor
  · rintro ⟨I, hI, h⟩
    refine ⟨⟨I, depends_on_iff_ker_partition.2 hI⟩, fun A => ?_⟩
    rw [← e, prob_eq_finite_sum fun _ _ e' => congrArg (· ∈ A) (depends_on_iff_ker_partition.2 hI e')]
    exact h A
  · rintro ⟨⟨I, hI⟩, h⟩
    refine ⟨I, depends_on_iff_ker_partition.1 hI, fun A => ?_⟩
    rw [e, ← prob_eq_finite_sum fun _ _ e' => congrArg (· ∈ A) (hI e')]
    exact h A
private theorem floor_exp_z_lower_bound {z : ℝ} (hz : 0 ≤ z) : 2 ≤ 2 * ⌊Real.exp z⌋₊ + 1 := by
  have : 1 ≤ ⌊Real.exp z⌋₊ := Nat.le_floor (by simpa using Real.one_le_exp hz)
  omega
open Classical in
private theorem measure_of_equals_uniform {z : ℝ} (hz : 0 ≤ z) (l : ℕ) (A : Set ℤ) : probability_x (fun ω => shifted_index_map z l ω ∈ A) =
    𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0 := by
  have hX := modular_update_probability.eval_is_monic (floor_exp_z_lower_bound hz) l
  simp only [shifted_index_map, lift_vec_to_O, sub_eq_add_neg]
  rw [modular_update_probability.uniform_zmod_outer_measure_2 hX (modular_update_probability.indep_trivial hX.1) (-⌊Real.exp z⌋₊) fun _ a => a ∈ A]
  refine Finset.expect_congr ?_ fun a _ => by by_cases ha : a ∈ A <;> simp [probability_x, ha]
  ext a
  simp only [Finset.mem_Icc, Finset.mem_Ico]
  push_cast
  omega
private theorem is_local_probabilistic_independence_bounds_4 (z : ℝ) (l : ℕ) : Loc (shifted_index_map z l) := by
  exact Loc.comp ⟨_, modular_update_probability.depends_on_singleton_modular_update_probability_3 _ l⟩ fun x : ZMod (2 * ⌊Real.exp z⌋₊ + 1) =>
    (x.val : ℤ) - ⌊Real.exp z⌋₊
theorem satisfies_approximation {J z : ℝ} (left_kernel_of_one_minus_eps : 0 ≤ J) (hz : 0 ≤ z) (l : ℕ) : equidistribution_bound_probabilistic_independence_bounds J z (shifted_index_map z l) := by
  exact indep_summable_iff.2 ⟨is_local_probabilistic_independence_bounds_4 z l, fun A => by
    rw [measure_of_equals_uniform hz, sub_self, abs_zero]; exact pow_nonneg (inv_nonneg.2 left_kernel_of_one_minus_eps) 5⟩
set_option linter.unusedVariables false in
theorem bounded_by_exp_z {z : ℝ} (hz : 0 ≤ z) (l : ℕ) (ω : product_finite_type) : |(shifted_index_map z l ω : ℝ)| ≤ Real.exp z := by
  have h₁ : ((crt_push_filter (2 * ⌊Real.exp z⌋₊ + 1) l ω).val : ℝ) ≤ 2 * ⌊Real.exp z⌋₊ := by
    exact_mod_cast Nat.lt_succ_iff.1 (ZMod.val_lt _)
  have h₂ := Nat.floor_le (Real.exp_pos z).le
  simp only [shifted_index_map, lift_vec_to_O, Int.cast_sub, Int.cast_natCast, abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (crt_push_filter (2 * ⌊Real.exp z⌋₊ + 1) l ω).val]
theorem depends_on_finite_set_probabilistic_independence_bounds_3 (z : ℝ) (l : ℕ) :
    DependsOn (shifted_index_map z l) (({box_level_from_exponential z l} : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) := by
  exact fun _ _ e => congrArg (fun x : ZMod (2 * ⌊Real.exp z⌋₊ + 1) => (x.val : ℤ) - ⌊Real.exp z⌋₊)
    (modular_update_probability.depends_on_singleton_modular_update_probability_3 _ l e)
theorem equidistribution_bound_probabilistic_independence_bounds.approximation_implies_eventually_probabilistic_independence_bounds (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in filter_at_infinity, ∀ (z : ℝ) (L : product_finite_type → ℤ),
    s.sc_log_nat_ceil_bound n C₀ ≤ z → equidistribution_bound_probabilistic_independence_bounds s.J z L → parameter_size_constraints_complexity_degree_bounds s n C₀ L := by
  filter_upwards [eventually_exists_good_approximation n h] with s hs z L hz hL
  obtain ⟨hl, hL⟩ := indep_summable_iff.1 hL
  have z0 := (Real.log_natCast_nonneg _).trans hz
  have hq : s.pred_B n C₀ ≤ 2 * ⌊Real.exp z⌋₊ + 1 := by
    have := Nat.le_floor ((Real.le_exp_log _).trans (Real.exp_le_exp.2 hz))
    omega
  refine ⟨hl, fun p => ?_⟩
  obtain ⟨E, hE, hτ⟩ := hs _ (crt_push_filter _ 0) ⌊Real.exp z⌋₊ hq (modular_update_probability.eval_is_monic (floor_exp_z_lower_bound z0) 0) p
  exact (modular_update_probability.exists_independent_complement_rename (modular_update_probability.loc_const ()) (V := slice_by_fixed_q ((p.1 : ℕ) ^ n) L)
    (hl.comp _) (τ := 2 * s.J⁻¹ ^ 5) fun A => by
      have a := hL {a | ((), (a : ZMod _)) ∈ A}
      have b := modular_update_probability.prob_coupling_symmetric E (slice_by_fixed_q _ (shifted_index_map z 0)) fun c => ((), c) ∈ A
      rw [← measure_of_equals_uniform z0 0] at a
      rw [modular_update_probability.indep_expectation_decomposition hE (modular_update_probability.indep_trivial hE.1) fun _ c => ((), c) ∈ A] at b
      simp only [slice_by_fixed_q, shifted_index_map, Set.mem_setOf_eq] at a b hτ ⊢
      linarith [(abs_le.1 a).2, (abs_le.1 b).1]).imp fun _ h => ⟨h.1, h.2.2⟩
theorem equidistribution_bound_probabilistic_independence_bounds.conj {J z : ℝ} {L L' : product_finite_type → ℤ} (h : equidistribution_bound_probabilistic_independence_bounds J z L) (h' : equidistribution_bound_probabilistic_independence_bounds J z L') :
    ∃ g : equiv_relabeling_as_monodromy_matrix, probability_x (fun ω => loc_action g L ω ≠ L' ω) ≤ 2 * J⁻¹ ^ 5 := by
  obtain ⟨hL, h₁⟩ := indep_summable_iff.1 h
  obtain ⟨hL', h₂⟩ := indep_summable_iff.1 h'
  exact (modular_update_probability.local_approximation_transfer_modular_update_probability (modular_update_probability.loc_const ()) hL' hL (τ := 2 * J⁻¹ ^ 5) fun A => by
    have a := h₁ {a | ((), a) ∈ A}
    have b := h₂ {a | ((), a) ∈ A}
    simp only [Set.mem_setOf_eq] at a b ⊢
    linarith [(abs_le.1 a).1, (abs_le.1 b).2]).imp fun _ h => h.2
def floor_exp_half (z : ℝ) : ℕ := ⌊Real.exp (z / 2)⌋₊
theorem eventually_distinct_coordinates_bound (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in filter_at_infinity, ∀ (z : ℝ) (l l' : ℕ),
    30 * s.sc_log_nat_ceil_bound n C₀ ≤ z →
    box_level_from_exponential (z / 2 + s.sc_log_nat_ceil_bound n C₀) l ≠ box_level_from_exponential (z - Real.log (floor_exp_half z)) l' →
    let X := shifted_index_map (z / 2 + s.sc_log_nat_ceil_bound n C₀) l
    let Y := shifted_index_map (z - Real.log (floor_exp_half z)) l'
    let L := fun ω => X ω + floor_exp_half z * Y ω
    equidistribution_bound_probabilistic_independence_bounds s.J z L ∧
    (∀ v : ℤ, |(v : ℝ)| ≤ s.lam → ∃ g : equiv_relabeling_as_monodromy_matrix,
      probability_x (fun ω => loc_action g (shifted_pair X Y) ω ≠ (X ω + v * Y ω, Y ω)) ≤ s.J⁻¹ ^ 5) ∧
    ∀ p : divisibility_constraints_full C₀ s.J, ∃ E : product_finite_type → ZMod ((p.1 : ℕ) ^ n), uniform_random_variable E ∧ Indep E L ∧
      probability_x (fun ω => E ω ≠ slice_by_fixed_q _ Y ω) ≤ s.J⁻¹ ^ 5 := by
  filter_upwards [eventually_bounded n h, eventually_bounded_quantities n h, u_eventually_positive_approximate_embedding_pairing] with s hb hD ⟨t2, tail_sum_term, h_ideal_le_bound⟩ z l l' hz kernel_nonzero_2
  intro X Y L
  have majorant_and_smoothness : (2 : ℝ) ≤ s.J := by linarith
  have h_lam_sq_le : (2 : ℝ) ≤ s.J ^ 20 := majorant_and_smoothness.trans (le_self_pow₀ (by linarith) (by norm_num))
  have h_pow_le_pow_60 : s.J ^ 15 ≤ s.J ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have valuation_maximal_ideal_adjoin : (0 : ℝ) < s.pred_B n C₀ := by linarith [hb.1]
  have scaled_product_param : Real.exp (s.sc_log_nat_ceil_bound n C₀) = s.pred_B n C₀ := Real.exp_log valuation_maximal_ideal_adjoin
  have hx2 : Real.exp (z / 2) ^ 2 = Real.exp z := by rw [← Real.exp_nat_mul]; ring_nf
  have rep_zero_witness : (s.pred_B n C₀ : ℝ) ^ 2 ≤ Real.exp (z / 2) := by
    rw [← scaled_product_param, ← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by push_cast; linarith [hD.1])
  have : NeZero (floor_exp_half z) := ⟨(Nat.floor_pos.2 (by nlinarith)).ne'⟩
  obtain ⟨k, hk⟩ : ∃ k, (2 * ⌊Real.exp (z / 2 + s.sc_log_nat_ceil_bound n C₀)⌋₊ + 1) / floor_exp_half z = k := ⟨_, rfl⟩
  obtain ⟨⟨A1, sl2_triple_module_conversion, h₁, h₂⟩, bound_scaled_by_degree, f1, f2, swap_first_second_components, pair_four_eq_and⟩ := modular_update_probability.floor_parameter_relations (D := s.pred_B n C₀) (Q := floor_exp_half z)
    (B := ⌊Real.exp (z - Real.log (floor_exp_half z))⌋₊) (M := ⌊Real.exp z⌋₊) (by linarith [hb.1]) rep_zero_witness
    (by rw [Real.exp_add, scaled_product_param]) rfl
    (by rw [Real.exp_sub, Real.exp_log (Nat.cast_pos.2 (NeZero.pos _)), hx2]) (by rw [hx2]) hk
  have : NeZero k := ⟨Nat.one_le_iff_ne_zero.1 ((Nat.one_le_cast (α := ℝ)).1 (by linarith [hb.1]))⟩
  have hu := indep_pair_iff_probabilistic_independence_bounds_3.2
    ⟨modular_update_probability.eval_is_monic (by omega) l, modular_update_probability.eval_is_monic (by omega) l', modular_update_probability.eval_indep_distinct_vars kernel_nonzero_2⟩
  have s1 := (ratio_bound_from_power_inequality majorant_and_smoothness zero_le_one (q := s.pred_B n C₀) (by linarith [hb.1]) valuation_maximal_ideal_adjoin).2
  have d0 : 0 ≤ 1 / (s.pred_B n C₀ : ℝ) := one_div_nonneg.2 valuation_maximal_ideal_adjoin.le
  simp only [div_eq_mul_inv] at f1 f2 swap_first_second_components pair_four_eq_and s1 d0
  refine ⟨indep_summable_iff.2 ⟨modular_update_probability.loc_pair_fst_snd (is_local_probabilistic_independence_bounds_4 _ l) (is_local_probabilistic_independence_bounds_4 _ l') fun a b => a + floor_exp_half z * b,
    fun S => (modular_update_probability.shifted_sum_distribution_bound hk hu h₁ h₂ S).trans ?_⟩, fun v boolean_component_weight => ?_, fun p => ?_⟩
  · simp only [div_eq_mul_inv]
    linarith
  · obtain ⟨g, hg⟩ := modular_update_probability.exists_approximation_bound_modular_update_probability hu v
    have s2 := (ratio_bound_from_power_inequality majorant_and_smoothness (by linarith : (0 : ℝ) ≤ s.J) (q := s.pred_B n C₀)
      (by nlinarith [pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ s.J) (by norm_num : 16 ≤ 20),
                hb.1]) valuation_maximal_ideal_adjoin).2
    have := mul_le_mul (boolean_component_weight.trans h_ideal_le_bound) pair_four_eq_and (by positivity) (by linarith)
    refine ⟨g, hg.trans ?_⟩
    simp only [div_eq_mul_inv, mul_assoc] at this s2 ⊢
    linarith
  · have m0 := Nat.cast_nonneg (α := ℝ) ((p.1 : ℕ) ^ n)
    have main_theorem_chain_2_main_implication_chains := (ratio_bound_from_power_inequality majorant_and_smoothness m0 (q := s.pred_B n C₀)
      (by nlinarith [hb.2 p, mul_le_mul_of_nonneg_left h_pow_le_pow_60 m0]) valuation_maximal_ideal_adjoin).2
    obtain ⟨E, hE, hi, hτ⟩ := modular_update_probability.approximate_independent_modular_projection hk
      ((Nat.cast_le (α := ℝ)).1 (by nlinarith [hb.2 p, mul_le_mul_of_nonneg_left h_lam_sq_le m0])) hu
    refine ⟨E, hE, hi, hτ.trans ?_⟩
    have := div_le_div_of_nonneg_left m0 (by linarith) bound_scaled_by_degree
    rw [div_div_eq_mul_div] at this
    simp only [div_eq_mul_inv] at this main_theorem_chain_2_main_implication_chains ⊢
    linarith
end entropy_decomposition_determinant.probabilistic_independence_bounds
