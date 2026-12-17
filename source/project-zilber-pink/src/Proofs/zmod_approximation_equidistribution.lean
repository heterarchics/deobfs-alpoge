module

public import Proofs.sc_growth_condition_bounds
public import Proofs.empty_module_18
import Proofs.modular_shift_approximation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space

variable {Γ Δ : Type}

def inv_apply_2 {q : ℕ} (X : saturation_set → ZMod q) : saturation_set → ℤ := fun ω => ((X ω).val : ℤ)
def real_span_lie (m : ℕ) (V : saturation_set → ℤ) : saturation_set → ZMod m := fun ω => (V ω : ZMod m)
def coprimality_of_Z_up {q : ℕ} (X : saturation_set → ZMod q) (V : saturation_set → ℤ) : saturation_set → ZMod q := fun ω => X ω + (V ω : ZMod q)
def zmod_equidistribution_main (s : Sc) {m : ℕ} [NeZero m] (E : saturation_set → ZMod m) (V : saturation_set → ℤ) : Prop :=
  proper_analytic_action_data E ∧ probability_x (fun ω => E ω ≠ real_span_lie m V ω) ≤ s.J⁻¹ ^ 4
instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩
instance (p : Nat.Primes) : NeZero (p : ℕ) := ⟨p.2.ne_zero⟩
def parameter_size_constraints_complexity_degree_bounds (s : Sc) (n C₀ : ℕ) (V : saturation_set → ℤ) : Prop := Loc V ∧ ∀ p : product_dimension_structure C₀ s.J,
  ∃ E : saturation_set → ZMod ((p.1 : ℕ) ^ n), proper_analytic_action_data E ∧ probability_x (fun ω => E ω ≠ real_span_lie _ V ω) ≤ 2 * s.J⁻¹ ^ 5
open Classical in
def equidistribution_bound_probabilistic_independence_bounds (J z : ℝ) (L : saturation_set → ℤ) : Prop :=
  ∃ I, tree_node_tree_pullback_submodule.is_pull_family (Setoid.ker L) I ∧ ∀ A : Set ℤ, |approx_probability I (fun ω => L ω ∈ A) -
    (((Finset.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).filter (· ∈ A)).card : ℝ) /
      (2 * ⌊Real.exp z⌋ + 1)| ≤ J⁻¹ ^ 5
def shifted_index_map (z : ℝ) (l : ℕ) : saturation_set → ℤ :=
  fun ω => inv_apply_2 (submodule_finite_support_basis (2 * ⌊Real.exp z⌋₊ + 1) l) ω - ⌊Real.exp z⌋₊
def box_level_from_exponential (z : ℝ) (l : ℕ) : pair_index_type_entropy_decomposition_determinant := trace_JAJA (2 * ⌊Real.exp z⌋₊ + 1) l

structure Box (q q' : ℕ) where
  box_dim : ℕ
  box_nat : ℕ
  ne : trace_JAJA q box_dim ≠ trace_JAJA q' box_nat
  g : ℕ → equiv_relabeling_as_monodromy_matrix
  g_add : ∀ v v', g (v + v') = g v * g v'
  project_all : ∀ v, Renaming (g v).1 {trace_JAJA q box_dim, trace_JAJA q' box_nat}
  variable_inl : ∀ v : ℕ, loc_action (g v) (submodule_finite_support_basis q box_dim) = coprimality_of_Z_up (submodule_finite_support_basis q box_dim) fun ω => v * inv_apply_2 (submodule_finite_support_basis q' box_nat) ω
  shifted_power_bound : ∀ v, loc_action (g v) (submodule_finite_support_basis q' box_nat) = submodule_finite_support_basis q' box_nat
namespace Box
variable {q q' : ℕ} (B : Box q q')
abbrev X : saturation_set → ZMod q := submodule_finite_support_basis q B.box_dim
abbrev Y : saturation_set → ZMod q' := submodule_finite_support_basis q' B.box_nat
abbrev I : Finset pair_index_type_entropy_decomposition_determinant := {trace_JAJA q B.box_dim, trace_JAJA q' B.box_nat}
theorem equiv_extension_preserves_injectivity [NeZero q] [NeZero q'] (h : 2 ≤ q) (h' : 2 ≤ q') : proper_analytic_action_data (pair_height_add B.X B.Y) := by
  exact indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨modular_update_probability.eval_is_monic h _, modular_update_probability.eval_is_monic h' _, modular_update_probability.eval_indep_distinct_vars B.ne⟩
theorem depends_on_implies_membership (h : 2 ≤ q) (h' : 2 ≤ q') :
    measurable_wrt (pair_height_add B.X B.Y) (coordinate_projection_probabilistic_independence_bounds B.I) ∧ measurable_wrt (coordinate_projection_probabilistic_independence_bounds B.I) (pair_height_add B.X B.Y) := by
  haveI : NeZero q := ⟨by omega⟩
  haveI : NeZero q' := ⟨by omega⟩
  refine ⟨fun ω ω' e => ?_, fun ω ω' e => funext fun ⟨n, hn⟩ => ?_⟩
  · exact Prod.ext
      (congrArg (fun x => (Fin.val x : ZMod q)) (congrFun e ⟨_, Finset.mem_insert_self _ _⟩))
      (congrArg (fun x => (Fin.val x : ZMod q'))
        (congrFun e ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩))
  · rcases Finset.mem_insert.1 hn with rfl | hn
    · exact (modular_update_probability.extended_ideal_generator h B.box_dim).injective (congrArg Prod.fst e)
    · obtain rfl := Finset.mem_singleton.1 hn
      exact (modular_update_probability.extended_ideal_generator h' B.box_nat).injective (congrArg Prod.snd e)
end Box
set_option linter.unusedVariables false in
theorem box_existence_from_inequality {q q' : ℕ} (h : 2 ≤ q) (h' : 2 ≤ q') {box_dim box_nat : ℕ} (ne : trace_JAJA q box_dim ≠ trace_JAJA q' box_nat) :
    ∃ B : Box q q', B.box_dim = box_dim ∧ B.box_nat = box_nat := by
  haveI : NeZero q := ⟨by omega⟩
  exact ⟨⟨box_dim, box_nat, ne, fun v => modular_update_probability.update_group_element h ne v,
    fun v v' => by rw [Nat.cast_add, modular_update_probability.renaming_mul_homomorphism], fun v => modular_update_probability.renaming_supported_on_pair h ne v,
    fun v => modular_update_probability.renaming_action_on_q_eval h ne v, fun v => modular_update_probability.renaming_fixes_qprime_eval h ne v⟩, rfl, rfl⟩
theorem exists_element_not_in_finset (q : ℕ) (I : Finset pair_index_type_entropy_decomposition_determinant) : ∃ l, trace_JAJA q l ∉ I := by
  exact (Infinite.exists_notMem_finset (I.image Prod.snd)).imp fun l hl h =>
    hl (Finset.mem_image_of_mem Prod.snd h)
theorem depends_on_singleton_modular_update_probability_3 (q l : ℕ) :
    DependsOn (submodule_finite_support_basis q l) (({trace_JAJA q l} : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) := by
  exact modular_update_probability.depends_on_singleton_modular_update_probability_3 q l
theorem exists_transformed_element_outside_finset (q l : ℕ) (I : Finset pair_index_type_entropy_decomposition_determinant) :
    ∃ (g : equiv_relabeling_as_monodromy_matrix) (l' : ℕ), trace_JAJA q l' ∉ I ∧ loc_action g (submodule_finite_support_basis q l) = submodule_finite_support_basis q l' := by
  obtain ⟨g, I', hd, τ, hg, -, hI, -⟩ := exists_disjoint_extension {trace_JAJA q l} I
  have hm : apply_perm_at_index τ (trace_JAJA q l) ∈ I' := hI ▸ Finset.mem_image_of_mem _ (Finset.mem_singleton_self _)
  refine ⟨g, τ (q - 2) l, fun h => Finset.disjoint_left.1 hd hm (Finset.mem_union_right _ h),
    funext fun ω => ?_⟩
  show ((g.1.symm ω (trace_JAJA q l) : ℕ) : ZMod q) = _
  rw [hg]
  rfl
theorem independent_extension_with_bound [Fintype Γ] {Z : saturation_set → Δ} {V E₀ : saturation_set → Γ} (hV : Loc V) (h₀ : proper_analytic_action_data E₀)
    (hi : Indep E₀ Z)
    (I : Finset pair_index_type_entropy_decomposition_determinant) : ∃ (E : saturation_set → Γ) (U : Finset pair_index_type_entropy_decomposition_determinant), Disjoint I U ∧ proper_analytic_action_data E ∧ Indep E Z ∧
      probability_x (fun ω => E ω ≠ V ω) ≤ probability_x (fun ω => E₀ ω ≠ V ω) ∧ measurable_wrt E (pair_height_add (pair_height_add Z V) (coordinate_projection_probabilistic_independence_bounds U)) := by
  exact modular_update_probability.independent_extension_with_bound hV h₀ hi I
theorem zmod_equidistribution_main.loc_action {s : Sc} {m : ℕ} [NeZero m] {E : saturation_set → ZMod m} {V : saturation_set → ℤ} (h : zmod_equidistribution_main s E V)
    (hV : Loc V) (g : equiv_relabeling_as_monodromy_matrix) :
    zmod_equidistribution_main s (loc_action g E) (loc_action g V) := by
  exact ⟨h.1.loc_action g, (prob_action_invariant g (A := fun ω => E ω ≠ real_span_lie m V ω)
    (modular_update_probability.loc_pair_fst_snd h.1.1 (hV.comp _) Ne)).trans_le h.2⟩
theorem exceptional_set_degree_bound {q : ℕ} [NeZero q] {X : saturation_set → ZMod q} {V : saturation_set → ℤ} (hX : proper_analytic_action_data X) (hi : Indep X V)
    {m : ℝ}
    (hm : ∀ ω, |(V ω : ℝ)| ≤ m) : probability_x (fun ω => inv_apply_2 (coprimality_of_Z_up X V) ω ≠ inv_apply_2 X ω + V ω) ≤ m / q := by
  exact modular_update_probability.exceptional_set_degree_bound hX hi hm
theorem splitting_lemma_surjective_hom {q m : ℕ} [NeZero q] [NeZero m] (hm : m ≤ q) {X : saturation_set → ZMod q} {Z : saturation_set → Δ}
    (hX : proper_analytic_action_data X) (hi : Indep X Z) : ∃ (E : saturation_set → ZMod m) (Q : saturation_set → Fin (q / m)), proper_analytic_action_data (pair_height_add E Q) ∧
      Indep (pair_height_add E Q) Z ∧
      probability_x (fun ω => inv_apply_2 X ω ≠ inv_apply_2 E ω + m * (Q ω : ℕ)) ≤ m / q := by
  have : NeZero (q / m) := ⟨(Nat.div_pos hm (NeZero.pos m)).ne'⟩
  obtain ⟨E, K, hE, hi', hτ⟩ := modular_update_probability.dirichlet_data_nonempty (m := m) rfl hX hi
  let e := (Equiv.refl (ZMod m)).prodCongr (modular_update_probability.fin_equiv_zmod_modular_update_probability_3 (q / m)).symm
  exact ⟨E, fun ω => (modular_update_probability.fin_equiv_zmod_modular_update_probability_3 _).symm (K ω), hE.comp (equiv_is_measurable e),
    modular_update_probability.indep_of_measurable_right hi' fun _ _ h => congrArg e h, hτ⟩
private theorem eventually_bounded (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in good_filter, s.J ^ 20 ≤ s.lift_to_extended_index n C₀ ∧
    ∀ p : product_dimension_structure C₀ s.J, (((p.1 : ℕ) ^ n : ℕ) : ℝ) * s.J ^ 20 ≤ s.lift_to_extended_index n C₀ := by
  filter_upwards [triple_bound_on_w_and_v n h, eventually_c_le_J 1] with s hs left_kernel_of_one_minus_eps
  have h1 : 1 ≤ 2 * s.J ^ C₀ := by nlinarith [one_le_pow₀ (n := C₀) left_kernel_of_one_minus_eps]
  refine ⟨le_trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ h1)) hs.2.2,
    fun p => le_trans ?_ hs.2.2⟩
  gcongr
  push_cast
  exact (pow_le_pow_left₀ (by positivity) p.2.2 n).trans (pow_le_pow_right₀ h1 (by omega))
private theorem bound_a_ratio_and_inverse_power_probabilistic_independence_bounds_2 {J a q : ℝ} (left_kernel_of_one_minus_eps : 2 ≤ J) (ha : 0 ≤ a) (h : a * J ^ 15 ≤ q)
    (hq : 0 < q) :
    a ≤ q ∧ 64 * (a / q) ≤ J⁻¹ ^ 5 := by
  have eval_sum_result : 64 * J ^ 5 ≤ J ^ 15 := by
    nlinarith [pow_le_pow_left₀ (by norm_num) left_kernel_of_one_minus_eps 10, pow_pos (by linarith : (0 : ℝ) < J) 5]
  refine ⟨by nlinarith [one_le_pow₀ (n := 15) (by linarith : (1 : ℝ) ≤ J)], ?_⟩
  rw [inv_pow, ← one_div, mul_div_assoc',
    div_le_div_iff₀ hq (pow_pos (show (0 : ℝ) < J by linarith) 5)]
  linarith [mul_le_mul_of_nonneg_left eval_sum_result ha]
private theorem exists_good_extension_with_small_error (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in good_filter, ∀ (q : ℕ) [NeZero q]
    (X : saturation_set → ZMod q)
    (c : ℤ), s.lift_to_extended_index n C₀ ≤ q → proper_analytic_action_data X → ∀ p : product_dimension_structure C₀ s.J, ∃ E : saturation_set → ZMod ((p.1 : ℕ) ^ n), proper_analytic_action_data E ∧
      probability_x (fun ω => E ω ≠ real_span_lie _ (fun ω => inv_apply_2 X ω - c) ω) ≤ s.J⁻¹ ^ 5 := by
  filter_upwards [eventually_bounded n h, eventually_c_le_J 2] with s hb left_kernel_of_one_minus_eps q _ X c hq hX p
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 (NeZero.pos q)
  have m0 := Nat.cast_nonneg (α := ℝ) ((p.1 : ℕ) ^ n)
  have hm := bound_a_ratio_and_inverse_power_probabilistic_independence_bounds_2 left_kernel_of_one_minus_eps m0 (q := q) ((mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by linarith) (by norm_num)) m0).trans
      ((hb.2 p).trans (by exact_mod_cast hq))) hq'
  obtain ⟨E, hE, -, hτ⟩ := modular_update_probability.basis_reindex_existence (m := (p.1 : ℕ) ^ n) (by exact_mod_cast hm.1) hX
    (modular_update_probability.loc_implies_indep_trivial hX.1)
  refine ⟨fun ω => E ω - c, hE.comp (equiv_is_measurable (Equiv.subRight (c : ZMod ((p.1 : ℕ) ^ n)))),
    (modular_update_probability.probability_congr fun ω => ?_).trans_le (hτ.trans ?_)⟩
  · simp only [real_span_lie, inv_apply_2, Int.cast_sub, Int.cast_natCast, ne_eq, sub_left_inj]
  · linarith [div_nonneg m0 hq'.le]
theorem eventually_X_satisfies_property (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in good_filter, ∀ (q : ℕ) [NeZero q]
    (X : saturation_set → ZMod q),
    s.lift_to_extended_index n C₀ ≤ q → proper_analytic_action_data X → parameter_size_constraints_complexity_degree_bounds s n C₀ (inv_apply_2 X) := by
  filter_upwards [exists_good_extension_with_small_error n h, eventually_c_le_J 0] with s hs left_kernel_of_one_minus_eps q _ X hq hX
  refine ⟨hX.1.comp fun x => (x.val : ℤ), fun p => ?_⟩
  obtain ⟨E, hE, hτ⟩ := hs q X 0 hq hX p
  simp only [sub_zero] at hτ
  exact ⟨E, hE, hτ.trans (by linarith [pow_nonneg (inv_nonneg.2 left_kernel_of_one_minus_eps) 5])⟩
theorem parameter_size_constraints_complexity_degree_bounds.hat : ∀ᶠ s : Sc in good_filter, ∀ {n C₀ : ℕ} {V : saturation_set → ℤ}, parameter_size_constraints_complexity_degree_bounds s n C₀ V → ∀ p : product_dimension_structure C₀ s.J,
    ∃ E : saturation_set → ZMod ((p.1 : ℕ) ^ n), zmod_equidistribution_main s E V := by
  filter_upwards [eventually_c_le_J 2] with s left_kernel_of_one_minus_eps n C₀ V hV p
  obtain ⟨E, hE, hτ⟩ := hV.2 p
  exact ⟨E, hE, hτ.trans (by
    nlinarith [inv_anti₀ two_pos left_kernel_of_one_minus_eps, pow_nonneg (inv_nonneg.2 (by linarith : (0 : ℝ) ≤ s.J)) 4])⟩
theorem eventually_entropy_bound (c : ℕ) : ∀ᶠ s : Sc in good_filter, ∀ τ N : ℝ, 0 ≤ τ → τ ≤ s.J⁻¹ ^ 3 → N ≤ s.J →
    s.lam ^ c * √(Real.binEntropy τ + τ * N) ≤ s.sc_inv_lam_pow_c c := by
  filter_upwards [eventually_t_le_lam_le_J, lam_pow_a_le_j_eventually 3 (c * (2 * 2))] with s ⟨h2, h3, h4⟩ left_kernel_of_one_minus_eps τ N h0 hτ hN
  have eisenstein_lambert_series : 0 < s.J := by linarith
  have p_adic_prime_nonzero := pow_pos (by linarith : 0 < s.lam) c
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
        ⟨by positivity, by linarith [mul_le_mul_of_nonneg_left hN h0]⟩) p_adic_prime_nonzero.le
    _ = s.sc_inv_lam_pow_c c := by rw [Sc.sc_inv_lam_pow_c, inv_pow, pow_two, ← mul_assoc, mul_inv_cancel₀ p_adic_prime_nonzero.ne', one_mul]
theorem equidistribution_bound_probabilistic_independence_bounds.unit_avoidance_subset {J z : ℝ} {L : saturation_set → ℤ} (h : equidistribution_bound_probabilistic_independence_bounds J z L) : Loc L := by
  exact h.imp fun _ h => depends_on_iff_ker_partition.2 h.1
open Classical in
private theorem equivalence_loc_and_distribution_bound {J z : ℝ} {L : saturation_set → ℤ} : equidistribution_bound_probabilistic_independence_bounds J z L ↔ Loc L ∧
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
private theorem floor_exp_lower_bound {z : ℝ} (hz : 0 ≤ z) : 2 ≤ 2 * ⌊Real.exp z⌋₊ + 1 := by
  have : 1 ≤ ⌊Real.exp z⌋₊ := Nat.le_floor (by simpa using Real.one_le_exp hz)
  omega
open Classical in
private theorem distribution_of_is_uniform {z : ℝ} (hz : 0 ≤ z) (l : ℕ) (A : Set ℤ) : probability_x (fun ω => shifted_index_map z l ω ∈ A) =
    𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0 := by
  have hX := modular_update_probability.eval_is_monic (floor_exp_lower_bound hz) l
  simp only [shifted_index_map, inv_apply_2, sub_eq_add_neg]
  rw [modular_update_probability.uniform_zmod_outer_measure_2 hX (modular_update_probability.loc_implies_indep_trivial hX.1) (-⌊Real.exp z⌋₊) fun _ a => a ∈ A]
  refine Finset.expect_congr ?_ fun a _ => by by_cases ha : a ∈ A <;> simp [probability_x, ha]
  ext a
  simp only [Finset.mem_Icc, Finset.mem_Ico]
  push_cast
  omega
private theorem is_local_probabilistic_independence_bounds_2 (z : ℝ) (l : ℕ) : Loc (shifted_index_map z l) := by
  exact Loc.comp ⟨_, modular_update_probability.depends_on_singleton_modular_update_probability_3 _ l⟩ fun x : ZMod (2 * ⌊Real.exp z⌋₊ + 1) =>
    (x.val : ℤ) - ⌊Real.exp z⌋₊
theorem satisfies_approximation {J z : ℝ} (left_kernel_of_one_minus_eps : 0 ≤ J) (hz : 0 ≤ z) (l : ℕ) : equidistribution_bound_probabilistic_independence_bounds J z (shifted_index_map z l) := by
  exact equivalence_loc_and_distribution_bound.2 ⟨is_local_probabilistic_independence_bounds_2 z l, fun A => by
    rw [distribution_of_is_uniform hz, sub_self, abs_zero]; exact pow_nonneg (inv_nonneg.2 left_kernel_of_one_minus_eps) 5⟩
set_option linter.unusedVariables false in
theorem bounded_by_exp_z {z : ℝ} (hz : 0 ≤ z) (l : ℕ) (ω : saturation_set) : |(shifted_index_map z l ω : ℝ)| ≤ Real.exp z := by
  have h₁ : ((submodule_finite_support_basis (2 * ⌊Real.exp z⌋₊ + 1) l ω).val : ℝ) ≤ 2 * ⌊Real.exp z⌋₊ := by
    exact_mod_cast Nat.lt_succ_iff.1 (ZMod.val_lt _)
  have h₂ := Nat.floor_le (Real.exp_pos z).le
  simp only [shifted_index_map, inv_apply_2, Int.cast_sub, Int.cast_natCast, abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (submodule_finite_support_basis (2 * ⌊Real.exp z⌋₊ + 1) l ω).val]
theorem depends_on_finite_set_probabilistic_independence_bounds_3 (z : ℝ) (l : ℕ) :
    DependsOn (shifted_index_map z l) (({box_level_from_exponential z l} : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) := by
  exact fun _ _ e => congrArg (fun x : ZMod (2 * ⌊Real.exp z⌋₊ + 1) => (x.val : ℤ) - ⌊Real.exp z⌋₊)
    (modular_update_probability.depends_on_singleton_modular_update_probability_3 _ l e)
theorem equidistribution_bound_probabilistic_independence_bounds.nilpotent_vector_in_span (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in good_filter, ∀ (z : ℝ) (L : saturation_set → ℤ),
    s.sc_log_nat_ceil_bound n C₀ ≤ z → equidistribution_bound_probabilistic_independence_bounds s.J z L → parameter_size_constraints_complexity_degree_bounds s n C₀ L := by
  filter_upwards [exists_good_extension_with_small_error n h] with s hs z L hz hL
  obtain ⟨hl, hL⟩ := equivalence_loc_and_distribution_bound.1 hL
  have z0 := (Real.log_natCast_nonneg _).trans hz
  have hq : s.lift_to_extended_index n C₀ ≤ 2 * ⌊Real.exp z⌋₊ + 1 := by
    have := Nat.le_floor ((Real.le_exp_log _).trans (Real.exp_le_exp.2 hz))
    omega
  refine ⟨hl, fun p => ?_⟩
  obtain ⟨E, hE, hτ⟩ := hs _ (submodule_finite_support_basis _ 0) ⌊Real.exp z⌋₊ hq (modular_update_probability.eval_is_monic (floor_exp_lower_bound z0) 0) p
  exact (modular_update_probability.exists_independent_complement_rename (modular_update_probability.loc_const ()) (V := real_span_lie ((p.1 : ℕ) ^ n) L)
    (hl.comp _) (τ := 2 * s.J⁻¹ ^ 5) fun A => by
      have a := hL {a | ((), (a : ZMod _)) ∈ A}
      have b := modular_update_probability.prob_coupling_symmetric E (real_span_lie _ (shifted_index_map z 0)) fun c => ((), c) ∈ A
      rw [← distribution_of_is_uniform z0 0] at a
      rw [modular_update_probability.indep_expectation_decomposition hE (modular_update_probability.loc_implies_indep_trivial hE.1) fun _ c => ((), c) ∈ A] at b
      simp only [real_span_lie, shifted_index_map, Set.mem_setOf_eq] at a b hτ ⊢
      linarith [(abs_le.1 a).2, (abs_le.1 b).1]).imp fun _ h => ⟨h.1, h.2.2⟩
theorem equidistribution_bound_probabilistic_independence_bounds.conj {J z : ℝ} {L L' : saturation_set → ℤ} (h : equidistribution_bound_probabilistic_independence_bounds J z L) (h' : equidistribution_bound_probabilistic_independence_bounds J z L') :
    ∃ g : equiv_relabeling_as_monodromy_matrix, probability_x (fun ω => loc_action g L ω ≠ L' ω) ≤ 2 * J⁻¹ ^ 5 := by
  obtain ⟨hL, h₁⟩ := equivalence_loc_and_distribution_bound.1 h
  obtain ⟨hL', h₂⟩ := equivalence_loc_and_distribution_bound.1 h'
  exact (modular_update_probability.local_approximation_transfer_modular_update_probability (modular_update_probability.loc_const ()) hL' hL (τ := 2 * J⁻¹ ^ 5) fun A => by
    have a := h₁ {a | ((), a) ∈ A}
    have b := h₂ {a | ((), a) ∈ A}
    simp only [Set.mem_setOf_eq] at a b ⊢
    linarith [(abs_le.1 a).1, (abs_le.1 b).2]).imp fun _ h => h.2
def floor_exp_half (z : ℝ) : ℕ := ⌊Real.exp (z / 2)⌋₊
theorem eventually_inequality (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in good_filter, ∀ (z : ℝ) (l l' : ℕ),
    30 * s.sc_log_nat_ceil_bound n C₀ ≤ z →
    box_level_from_exponential (z / 2 + s.sc_log_nat_ceil_bound n C₀) l ≠ box_level_from_exponential (z - Real.log (floor_exp_half z)) l' →
    let X := shifted_index_map (z / 2 + s.sc_log_nat_ceil_bound n C₀) l
    let Y := shifted_index_map (z - Real.log (floor_exp_half z)) l'
    let L := fun ω => X ω + floor_exp_half z * Y ω
    equidistribution_bound_probabilistic_independence_bounds s.J z L ∧
    (∀ v : ℤ, |(v : ℝ)| ≤ s.lam → ∃ g : equiv_relabeling_as_monodromy_matrix,
      probability_x (fun ω => loc_action g (pair_height_add X Y) ω ≠ (X ω + v * Y ω, Y ω)) ≤ s.J⁻¹ ^ 5) ∧
    ∀ p : product_dimension_structure C₀ s.J, ∃ E : saturation_set → ZMod ((p.1 : ℕ) ^ n), proper_analytic_action_data E ∧ Indep E L ∧
      probability_x (fun ω => E ω ≠ real_span_lie _ Y ω) ≤ s.J⁻¹ ^ 5 := by
  filter_upwards [eventually_bounded n h, triple_bound_on_w_and_v n h, eventually_t_le_lam_le_J] with s hb hD ⟨t2, drop_prefix_x, h_ideal_le_bound⟩ z l l' hz kernel_nonzero
  intro X Y L
  have s_unit_equation_bound : (2 : ℝ) ≤ s.J := by linarith
  have h_lam_sq_le : (2 : ℝ) ≤ s.J ^ 20 := s_unit_equation_bound.trans (le_self_pow₀ (by linarith) (by norm_num))
  have h_pow_le_pow_36 : s.J ^ 15 ≤ s.J ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have e_base_sequence : (0 : ℝ) < s.lift_to_extended_index n C₀ := by linarith [hb.1]
  have def_adjoint_commutator : Real.exp (s.sc_log_nat_ceil_bound n C₀) = s.lift_to_extended_index n C₀ := Real.exp_log e_base_sequence
  have hx2 : Real.exp (z / 2) ^ 2 = Real.exp z := by rw [← Real.exp_nat_mul]; ring_nf
  have rep_zero_witness : (s.lift_to_extended_index n C₀ : ℝ) ^ 2 ≤ Real.exp (z / 2) := by
    rw [← def_adjoint_commutator, ← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by push_cast; linarith [hD.1])
  have : NeZero (floor_exp_half z) := ⟨(Nat.floor_pos.2 (by nlinarith)).ne'⟩
  obtain ⟨k, hk⟩ : ∃ k, (2 * ⌊Real.exp (z / 2 + s.sc_log_nat_ceil_bound n C₀)⌋₊ + 1) / floor_exp_half z = k := ⟨_, rfl⟩
  obtain ⟨⟨A1, germ_valuation_axioms, h₁, h₂⟩, bound_scaled_by_degree, f1, f2, l_fixes_vector_c, bracket_mul_vec_commute_phi⟩ := modular_update_probability.floor_parameter_relations (D := s.lift_to_extended_index n C₀) (Q := floor_exp_half z)
    (B := ⌊Real.exp (z - Real.log (floor_exp_half z))⌋₊) (M := ⌊Real.exp z⌋₊) (by linarith [hb.1]) rep_zero_witness
    (by rw [Real.exp_add, def_adjoint_commutator]) rfl
    (by rw [Real.exp_sub, Real.exp_log (Nat.cast_pos.2 (NeZero.pos _)), hx2]) (by rw [hx2]) hk
  have : NeZero k := ⟨Nat.one_le_iff_ne_zero.1 ((Nat.one_le_cast (α := ℝ)).1 (by linarith [hb.1]))⟩
  have hu := indep_pair_iff_probabilistic_independence_bounds_3.2
    ⟨modular_update_probability.eval_is_monic (by omega) l, modular_update_probability.eval_is_monic (by omega) l', modular_update_probability.eval_indep_distinct_vars kernel_nonzero⟩
  have s1 := (bound_a_ratio_and_inverse_power_probabilistic_independence_bounds_2 s_unit_equation_bound zero_le_one (q := s.lift_to_extended_index n C₀) (by linarith [hb.1]) e_base_sequence).2
  have d0 : 0 ≤ 1 / (s.lift_to_extended_index n C₀ : ℝ) := one_div_nonneg.2 e_base_sequence.le
  simp only [div_eq_mul_inv] at f1 f2 l_fixes_vector_c bracket_mul_vec_commute_phi s1 d0
  refine ⟨equivalence_loc_and_distribution_bound.2 ⟨modular_update_probability.loc_pair_fst_snd (is_local_probabilistic_independence_bounds_2 _ l) (is_local_probabilistic_independence_bounds_2 _ l') fun a b => a + floor_exp_half z * b,
    fun S => (modular_update_probability.shifted_sum_distribution_bound hk hu h₁ h₂ S).trans ?_⟩, fun v boolean_component_weight => ?_, fun p => ?_⟩
  · simp only [div_eq_mul_inv]
    linarith
  · obtain ⟨g, hg⟩ := modular_update_probability.exists_approximation_bound_modular_update_probability hu v
    have s2 := (bound_a_ratio_and_inverse_power_probabilistic_independence_bounds_2 s_unit_equation_bound (by linarith : (0 : ℝ) ≤ s.J) (q := s.lift_to_extended_index n C₀)
      (by nlinarith [pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ s.J) (by norm_num : 16 ≤ 20),
                hb.1]) e_base_sequence).2
    have := mul_le_mul (boolean_component_weight.trans h_ideal_le_bound) bracket_mul_vec_commute_phi (by positivity) (by linarith)
    refine ⟨g, hg.trans ?_⟩
    simp only [div_eq_mul_inv, mul_assoc] at this s2 ⊢
    linarith
  · have m0 := Nat.cast_nonneg (α := ℝ) ((p.1 : ℕ) ^ n)
    have cancellation_mod_three := (bound_a_ratio_and_inverse_power_probabilistic_independence_bounds_2 s_unit_equation_bound m0 (q := s.lift_to_extended_index n C₀)
      (by nlinarith [hb.2 p, mul_le_mul_of_nonneg_left h_pow_le_pow_36 m0]) e_base_sequence).2
    obtain ⟨E, hE, hi, hτ⟩ := modular_update_probability.approximate_independent_modular_projection hk
      ((Nat.cast_le (α := ℝ)).1 (by nlinarith [hb.2 p, mul_le_mul_of_nonneg_left h_lam_sq_le m0])) hu
    refine ⟨E, hE, hi, hτ.trans ?_⟩
    have := div_le_div_of_nonneg_left m0 (by linarith) bound_scaled_by_degree
    rw [div_div_eq_mul_div] at this
    simp only [div_eq_mul_inv] at this cancellation_mod_three ⊢
    linarith
end entropy_decomposition_determinant.probabilistic_independence_bounds
