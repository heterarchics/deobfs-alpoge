module

public import Proofs.sc_growth_conditions
public import Proofs.empty_module_30
import Proofs.modular_carry_approximation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space

variable {Γ Δ : Type}

def term_inv {q : ℕ} (X : product_finite_type → ZMod q) : product_finite_type → ℤ := fun ω => ((X ω).val : ℤ)
def real_span_lie (m : ℕ) (V : product_finite_type → ℤ) : product_finite_type → ZMod m := fun ω => (V ω : ZMod m)
def poly_aeval {q : ℕ} (X : product_finite_type → ZMod q) (V : product_finite_type → ℤ) : product_finite_type → ZMod q := fun ω => X ω + (V ω : ZMod q)
def zmod_equidistribution_main (s : Sc) {m : ℕ} [NeZero m] (E : product_finite_type → ZMod m) (V : product_finite_type → ℤ) : Prop :=
  proper_analytic_action_data E ∧ probability_x (fun ω => E ω ≠ real_span_lie m V ω) ≤ s.J⁻¹ ^ 4
instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩
instance (p : Nat.Primes) : NeZero (p : ℕ) := ⟨p.2.ne_zero⟩
def parameter_size_constraints_complexity_degree_bounds (s : Sc) (n C₀ : ℕ) (V : product_finite_type → ℤ) : Prop := Loc V ∧ ∀ p : divisibility_constraints_full C₀ s.J,
  ∃ E : product_finite_type → ZMod ((p.1 : ℕ) ^ n), proper_analytic_action_data E ∧ probability_x (fun ω => E ω ≠ real_span_lie _ V ω) ≤ 2 * s.J⁻¹ ^ 5
open Classical in
def distribution_approximation (J z : ℝ) (L : product_finite_type → ℤ) : Prop :=
  ∃ I, tree_node_tree_pullback_submodule.is_pull_family (Setoid.ker L) I ∧ ∀ A : Set ℤ, |approx_probability I (fun ω => L ω ∈ A) -
    (((Finset.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).filter (· ∈ A)).card : ℝ) / (2 * ⌊Real.exp z⌋ + 1)| ≤ J⁻¹ ^ 5
def shifted_exp_index (z : ℝ) (l : ℕ) : product_finite_type → ℤ := fun ω => term_inv (coeff_in_W_of_sum_mem (2 * ⌊Real.exp z⌋₊ + 1) l) ω - ⌊Real.exp z⌋₊
def box_level_from_exponential (z : ℝ) (l : ℕ) : pair_index_type_entropy_decomposition_determinant := valuation_subring_not_mem_iff (2 * ⌊Real.exp z⌋₊ + 1) l

structure Box (q q' : ℕ) where
  box_dim : ℕ
  box_nat : ℕ
  ne : valuation_subring_not_mem_iff q box_dim ≠ valuation_subring_not_mem_iff q' box_nat
  g : ℕ → equiv_relabeling_as_monodromy_matrix
  g_add : ∀ v v', g (v + v') = g v * g v'
  multi_poly_index_map : ∀ v, Renaming (g v).1 {valuation_subring_not_mem_iff q box_dim, valuation_subring_not_mem_iff q' box_nat}
  variable_inl : ∀ v : ℕ, loc_rename (g v) (coeff_in_W_of_sum_mem q box_dim) = poly_aeval (coeff_in_W_of_sum_mem q box_dim) fun ω => v * term_inv (coeff_in_W_of_sum_mem q' box_nat) ω
  seq_j_invariant_toM : ∀ v, loc_rename (g v) (coeff_in_W_of_sum_mem q' box_nat) = coeff_in_W_of_sum_mem q' box_nat
namespace Box
variable {q q' : ℕ} (B : Box q q')
abbrev X : product_finite_type → ZMod q := coeff_in_W_of_sum_mem q B.box_dim
abbrev Y : product_finite_type → ZMod q' := coeff_in_W_of_sum_mem q' B.box_nat
abbrev I : Finset pair_index_type_entropy_decomposition_determinant := {valuation_subring_not_mem_iff q B.box_dim, valuation_subring_not_mem_iff q' B.box_nat}
theorem bool_generator [NeZero q] [NeZero q'] (h : 2 ≤ q) (h' : 2 ≤ q') : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 B.X B.Y) :=
  indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨modular_update_probability.proj_satisfies_property h _, modular_update_probability.proj_satisfies_property h' _, modular_update_probability.indep_distinct_projections B.ne⟩
theorem depends_on_subset (h : 2 ≤ q) (h' : 2 ≤ q') : measurable_wrt (computable_pair_computable_function_closure_5_2 B.X B.Y) (prime_homogeneity_conjecture B.I) ∧ measurable_wrt (prime_homogeneity_conjecture B.I) (computable_pair_computable_function_closure_5_2 B.X B.Y) := by
  have : NeZero q := ⟨by omega⟩
  have : NeZero q' := ⟨by omega⟩
  refine ⟨fun ω ω' e => Prod.ext ?_ ?_, fun ω ω' e => funext fun ⟨n, hn⟩ => ?_⟩
  · exact congrArg (modular_update_probability.extract_node_data h _) (congrFun e ⟨valuation_subring_not_mem_iff q B.box_dim, by simp⟩)
  · exact congrArg (modular_update_probability.extract_node_data h' _) (congrFun e ⟨valuation_subring_not_mem_iff q' B.box_nat, by simp⟩)
  · rcases Finset.mem_insert.1 hn with rfl | hn
    · exact (modular_update_probability.extract_node_data h _).injective (congrArg Prod.fst e)
    · obtain rfl := Finset.mem_singleton.1 hn
      exact (modular_update_probability.extract_node_data h' _).injective (congrArg Prod.snd e)
end Box
set_option linter.unusedVariables false in
theorem box_existence {q q' : ℕ} (h : 2 ≤ q) (h' : 2 ≤ q') {box_dim box_nat : ℕ} (ne : valuation_subring_not_mem_iff q box_dim ≠ valuation_subring_not_mem_iff q' box_nat) :
    ∃ B : Box q q', B.box_dim = box_dim ∧ B.box_nat = box_nat :=
  have : NeZero q := ⟨by omega⟩
  ⟨⟨box_dim, box_nat, ne, fun v => modular_update_probability.update_group_element h ne v, fun v v' => by rw [Nat.cast_add, modular_update_probability.update_group_hom],
    fun v => modular_update_probability.update_is_renaming h ne v, fun v => modular_update_probability.update_action_on_projection h ne v,
    fun v => modular_update_probability.involution_fixes_reindexed_element h ne v⟩, rfl, rfl⟩
theorem index_not_in_finite_set (q : ℕ) (I : Finset pair_index_type_entropy_decomposition_determinant) : ∃ l, valuation_subring_not_mem_iff q l ∉ I := by
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (I.image Prod.snd)
  exact ⟨l, fun h => hl (Finset.mem_image_of_mem Prod.snd h)⟩
theorem depends_on_singleton_modular_update_probability_2 (q l : ℕ) : DependsOn (coeff_in_W_of_sum_mem q l) (({valuation_subring_not_mem_iff q l} : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) :=
  modular_update_probability.depends_on_singleton_modular_update_probability_2 q l
theorem rename_to_avoid_finite_set (q l : ℕ) (I : Finset pair_index_type_entropy_decomposition_determinant) :
    ∃ (g : equiv_relabeling_as_monodromy_matrix) (l' : ℕ), valuation_subring_not_mem_iff q l' ∉ I ∧ loc_rename g (coeff_in_W_of_sum_mem q l) = coeff_in_W_of_sum_mem q l' := by
  obtain ⟨g, I', hd, τ, hg, -, hI, -⟩ := exists_disjoint_renaming {valuation_subring_not_mem_iff q l} I
  refine ⟨g, τ (q - 2) l, fun h => Finset.disjoint_left.1 hd ?_ (Finset.mem_union_right _ h), ?_⟩
  · exact hI ▸ Finset.mem_image_of_mem (apply_perm_at_index τ) (Finset.mem_singleton_self (valuation_subring_not_mem_iff q l))
  · rw [loc_rename, hg]
    rfl

theorem extend_independent_field [Fintype Γ] {Z : product_finite_type → Δ} {V E₀ : product_finite_type → Γ} (hV : Loc V) (h₀ : proper_analytic_action_data E₀) (hi : Indep E₀ Z)
    (I : Finset pair_index_type_entropy_decomposition_determinant) : ∃ (E : product_finite_type → Γ) (U : Finset pair_index_type_entropy_decomposition_determinant), Disjoint I U ∧ proper_analytic_action_data E ∧ Indep E Z ∧
      probability_x (fun ω => E ω ≠ V ω) ≤ probability_x (fun ω => E₀ ω ≠ V ω) ∧ measurable_wrt E (computable_pair_computable_function_closure_5_2 (computable_pair_computable_function_closure_5_2 Z V) (prime_homogeneity_conjecture U)) :=
  modular_update_probability.extend_independent_field hV h₀ hi I
theorem zmod_equidistribution_main.loc_rename {s : Sc} {m : ℕ} [NeZero m] {E : product_finite_type → ZMod m} {V : product_finite_type → ℤ} (h : zmod_equidistribution_main s E V) (hV : Loc V) (g : equiv_relabeling_as_monodromy_matrix) :
    zmod_equidistribution_main s (loc_rename g E) (loc_rename g V) :=
  ⟨h.1.loc_rename g, (measure_invariant_under_reindexing g (modular_update_probability.loc_pair_fst_snd h.1.1 hV fun e v => e ≠ (v : ZMod m))).trans_le h.2⟩
theorem small_v_discrepancy_bound {q : ℕ} [NeZero q] {X : product_finite_type → ZMod q} {V : product_finite_type → ℤ} (hX : proper_analytic_action_data X) (hi : Indep X V) {m : ℝ}
    (hm : ∀ ω, |(V ω : ℝ)| ≤ m) : probability_x (fun ω => term_inv (poly_aeval X V) ω ≠ term_inv X ω + V ω) ≤ m / q :=
  modular_update_probability.small_v_discrepancy_bound hX hi hm
theorem exists_of_x {q m : ℕ} [NeZero q] [NeZero m] (hm : m ≤ q) {X : product_finite_type → ZMod q} {Z : product_finite_type → Δ} (hX : proper_analytic_action_data X)
    (hi : Indep X Z) : ∃ (E : product_finite_type → ZMod m) (Q : product_finite_type → Fin (q / m)), proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E Q) ∧ Indep (computable_pair_computable_function_closure_5_2 E Q) Z ∧
      probability_x (fun ω => term_inv X ω ≠ term_inv E ω + m * (Q ω : ℕ)) ≤ m / q := by
  have : NeZero (q / m) := ⟨(Nat.div_pos hm (NeZero.pos m)).ne'⟩
  obtain ⟨E, K, hE, h_eisenstein_data, hτ⟩ := modular_update_probability.exp_tower_bound (m := m) rfl hX hi
  exact ⟨E, fun ω => (modular_update_probability.fin_equiv_zmod_modular_update_probability_3 _).symm (K ω),
    hE.comp (equiv_preserves_independence_probabilistic_independence_bounds ((Equiv.refl _).prodCongr (modular_update_probability.fin_equiv_zmod_modular_update_probability_3 _).symm)),
    modular_update_probability.indep_trans_left h_eisenstein_data fun _ _ e => congrArg (Prod.map id (modular_update_probability.fin_equiv_zmod_modular_update_probability_3 _).symm) e, hτ⟩
private theorem prime_power_bound_eventually (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in good_filter, s.J ^ 20 ≤ s.lift_to_extended_index n C₀ ∧
    ∀ p : divisibility_constraints_full C₀ s.J, (((p.1 : ℕ) ^ n : ℕ) : ℝ) * s.J ^ 20 ≤ s.lift_to_extended_index n C₀ := by
  filter_upwards [triple_bound_on_w_and_v n h, eventually_c_le_J 1] with s hs left_kernel_of_one_minus_eps
  have h1 : 1 ≤ 2 * s.J ^ C₀ := by linarith [one_le_pow₀ (n := C₀) left_kernel_of_one_minus_eps]
  refine ⟨le_trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ h1)) hs.2.2, fun p => le_trans ?_ hs.2.2⟩
  push_cast
  gcongr
  exact (pow_le_pow_left₀ (by positivity) p.2.2 n).trans (pow_le_pow_right₀ h1 (by omega))
private theorem bound_a_ratio_and_inverse_power_probabilistic_independence_bounds_2 {J a q : ℝ} (left_kernel_of_one_minus_eps : 2 ≤ J) (ha : 0 ≤ a) (h : a * J ^ 15 ≤ q) (hq : 0 < q) :
    a ≤ q ∧ 64 * (a / q) ≤ J⁻¹ ^ 5 := by
  have eval_sum_result : (64 : ℝ) ≤ J ^ 10 := le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two left_kernel_of_one_minus_eps 10)
  refine ⟨(le_mul_of_one_le_right ha (one_le_pow₀ (by linarith))).trans h, ?_⟩
  rw [inv_pow, ← mul_div_assoc, ← one_div, div_le_div_iff₀ hq (by positivity), one_mul]
  calc 64 * a * J ^ 5 ≤ J ^ 10 * a * J ^ 5 := by gcongr
    _ = a * J ^ 15 := by ring
    _ ≤ q := h
private theorem almost_everywhere_independent_extension_bound (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in good_filter, ∀ (q : ℕ) [NeZero q] (X : product_finite_type → ZMod q)
    (c : ℤ), s.lift_to_extended_index n C₀ ≤ q → proper_analytic_action_data X → ∀ p : divisibility_constraints_full C₀ s.J, ∃ E : product_finite_type → ZMod ((p.1 : ℕ) ^ n), proper_analytic_action_data E ∧
      probability_x (fun ω => E ω ≠ real_span_lie _ (fun ω => term_inv X ω - c) ω) ≤ s.J⁻¹ ^ 5 := by
  filter_upwards [prime_power_bound_eventually n h, eventually_c_le_J 2] with s hs left_kernel_of_one_minus_eps q _ X c hq hX p
  have hq' : (s.lift_to_extended_index n C₀ : ℝ) ≤ q := by exact_mod_cast hq
  have h_pow_le_3 : s.J ^ 15 ≤ s.J ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  obtain ⟨hm, hτ⟩ := bound_a_ratio_and_inverse_power_probabilistic_independence_bounds_2 left_kernel_of_one_minus_eps (Nat.cast_nonneg ((p.1 : ℕ) ^ n)) (q := q)
    (le_trans (by gcongr) ((hs.2 p).trans hq')) (by exact_mod_cast NeZero.pos q)
  obtain ⟨E, hE, -, h_k_exists_2⟩ := modular_update_probability.exists_map_embedding (Nat.cast_le.1 hm) hX (modular_update_probability.local_variable_independent_of_trivial hX.1)
  refine ⟨fun ω => E ω - c, hE.comp (equiv_preserves_independence_probabilistic_independence_bounds (Equiv.subRight (c : ZMod ((p.1 : ℕ) ^ n)))),
    (modular_update_probability.prob_compl_anti_mono h_k_exists_2 fun ω e => by simp [real_span_lie, term_inv, e]).trans ?_⟩
  linarith [(by positivity : 0 ≤ (((p.1 : ℕ) ^ n : ℕ) : ℝ) / q)]
theorem eventually_X_satisfies_property (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in good_filter, ∀ (q : ℕ) [NeZero q] (X : product_finite_type → ZMod q),
    s.lift_to_extended_index n C₀ ≤ q → proper_analytic_action_data X → parameter_size_constraints_complexity_degree_bounds s n C₀ (term_inv X) := by
  filter_upwards [almost_everywhere_independent_extension_bound n h, eventually_c_le_J 0] with s hs left_kernel_of_one_minus_eps q _ X hq hX
  refine ⟨hX.1.comp fun x => (x.val : ℤ), fun p => ?_⟩
  obtain ⟨E, hE, hτ⟩ := hs q X 0 hq hX p
  simp only [sub_zero] at hτ
  exact ⟨E, hE, hτ.trans (le_mul_of_one_le_left (by positivity) one_le_two)⟩
theorem parameter_size_constraints_complexity_degree_bounds.hat : ∀ᶠ s : Sc in good_filter, ∀ {n C₀ : ℕ} {V : product_finite_type → ℤ}, parameter_size_constraints_complexity_degree_bounds s n C₀ V → ∀ p : divisibility_constraints_full C₀ s.J,
    ∃ E : product_finite_type → ZMod ((p.1 : ℕ) ^ n), zmod_equidistribution_main s E V := by
  filter_upwards [eventually_c_le_J 2] with s left_kernel_of_one_minus_eps n C₀ V hV p
  obtain ⟨E, hE, hτ⟩ := hV.2 p
  refine ⟨E, hE, hτ.trans ?_⟩
  calc 2 * s.J⁻¹ ^ 5 ≤ s.J * s.J⁻¹ ^ 5 := by gcongr
    _ = s.J⁻¹ ^ 4 := by field_simp
theorem eventually_entropy_bound (c : ℕ) : ∀ᶠ s : Sc in good_filter, ∀ τ N : ℝ, 0 ≤ τ → τ ≤ s.J⁻¹ ^ 3 → N ≤ s.J →
    s.lam ^ c * √(Real.binEntropy τ + τ * N) ≤ s.sc_inv_lam_pow_c c := by
  filter_upwards [J_dominates_poly_in_lam 3 (4 * c), eventually_c_le_J 1, eventually_c_le_lam 1] with s hc left_kernel_of_one_minus_eps hl τ N h0 hτ hN
  have j_squared_eq_neg_one : 0 < s.J := by linarith
  have hi : s.J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ left_kernel_of_one_minus_eps
  have h32 : s.J⁻¹ ^ 3 ≤ s.J⁻¹ ^ 2 := pow_le_pow_of_le_one (by positivity) hi (by norm_num)
  have hH : Real.binEntropy τ ≤ 2 * s.J⁻¹ :=
    (modular_update_probability.bin_entropy_le_sqrt_modular_update_probability h0 (hτ.trans (pow_le_one₀ (by positivity) hi))).trans
      (by gcongr; exact Real.sqrt_le_iff.2 ⟨by positivity, hτ.trans h32⟩)
  have tau_n_le_inv_j : τ * N ≤ s.J⁻¹ :=
    calc τ * N ≤ τ * s.J := by gcongr
      _ ≤ s.J⁻¹ ^ 2 * s.J := by gcongr; exact hτ.trans h32
      _ = s.J⁻¹ := by field_simp
  have hsq : √(Real.binEntropy τ + τ * N) ≤ s.lam⁻¹ ^ (2 * c) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, le_trans (show _ ≤ 3 * s.J⁻¹ by linarith) ?_⟩
    rw [← pow_mul, inv_pow, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ j_squared_eq_neg_one (by positivity), one_mul,
      show 2 * c * 2 = 4 * c by ring]
    exact hc
  calc s.lam ^ c * √(Real.binEntropy τ + τ * N) ≤ s.lam ^ c * s.lam⁻¹ ^ (2 * c) := by gcongr
    _ = s.sc_inv_lam_pow_c c := by rw [Sc.sc_inv_lam_pow_c, two_mul, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by positivity)]; simp

theorem distribution_approximation.implies_loc {J z : ℝ} {L : product_finite_type → ℤ} (h : distribution_approximation J z L) : Loc L :=
  let ⟨I, hI, _⟩ := h
  ⟨I, depends_on_iff_ker_containment.2 hI⟩
open Classical in
private theorem equivalence_loc_and_distribution_bound {J z : ℝ} {L : product_finite_type → ℤ} : distribution_approximation J z L ↔ Loc L ∧ ∀ A : Set ℤ, |probability_x (fun ω => L ω ∈ A) -
    𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0| ≤ J⁻¹ ^ 5 := by
  have box : ∀ A : Set ℤ, (𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0) =
      (((Finset.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).filter (· ∈ A)).card : ℝ) / (2 * ⌊Real.exp z⌋ + 1) := fun A => by
    have c : (Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊).card = 2 * ⌊Real.exp z⌋₊ + 1 := by
      rw [Int.card_Icc]; omega
    rw [Finset.expect_eq_sum_div_card, Finset.sum_boole, c, ← Int.natCast_floor_eq_floor (Real.exp_pos z).le]
    push_cast
    rfl
  have count : ∀ {I : Finset pair_index_type_entropy_decomposition_determinant}, DependsOn L (I : Set pair_index_type_entropy_decomposition_determinant) → ∀ A : Set ℤ,
      probability_x (fun ω => L ω ∈ A) = approx_probability I fun ω => L ω ∈ A := fun hI A => depends_on_measure_eq_finite_sum fun _ _ e => by rw [hI e]
  simp only [box]
  exact ⟨fun ⟨I, hI, h⟩ => ⟨⟨I, depends_on_iff_ker_containment.2 hI⟩, fun A => count (depends_on_iff_ker_containment.2 hI) A ▸ h A⟩,
    fun ⟨⟨I, hI⟩, h⟩ => ⟨I, depends_on_iff_ker_containment.1 hI, fun A => count hI A ▸ h A⟩⟩
private theorem floor_exp_lower_bound {z : ℝ} (hz : 0 ≤ z) : 2 ≤ 2 * ⌊Real.exp z⌋₊ + 1 := by
  have : 1 ≤ ⌊Real.exp z⌋₊ := Nat.le_floor (by simpa using hz)
  omega
open Classical in
private theorem distribution_of_is_uniform {z : ℝ} (hz : 0 ≤ z) (l : ℕ) (A : Set ℤ) : probability_x (fun ω => shifted_exp_index z l ω ∈ A) =
    𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0 := by
  have hX := modular_update_probability.proj_satisfies_property (floor_exp_lower_bound hz) l
  refine (modular_update_probability.uniform_indicator_expectation hX fun x => (x.val : ℤ) + -⌊Real.exp z⌋₊ ∈ A).trans
    ((modular_update_probability.expectation_zmod_shift_eq_interval _ _ fun a => if a ∈ A then (1 : ℝ) else 0).trans (Finset.expect_congr ?_ fun _ _ => rfl))
  ext a
  rw [Finset.mem_Ico, Finset.mem_Icc]
  omega
private theorem is_local_probabilistic_independence_bounds_2 (z : ℝ) (l : ℕ) : Loc (shifted_exp_index z l) :=
  Loc.comp ⟨_, depends_on_singleton_modular_update_probability_2 _ l⟩ fun x : ZMod (2 * ⌊Real.exp z⌋₊ + 1) => (x.val : ℤ) - ⌊Real.exp z⌋₊
theorem satisfies_probabilistic_independence_bounds_5 {J z : ℝ} (left_kernel_of_one_minus_eps : 0 ≤ J) (hz : 0 ≤ z) (l : ℕ) : distribution_approximation J z (shifted_exp_index z l) :=
  equivalence_loc_and_distribution_bound.2 ⟨is_local_probabilistic_independence_bounds_2 z l, fun A => by rw [distribution_of_is_uniform hz, sub_self, abs_zero]; positivity⟩
set_option linter.unusedVariables false in
theorem exp_bound_probabilistic_independence_bounds {z : ℝ} (hz : 0 ≤ z) (l : ℕ) (ω : product_finite_type) : |(shifted_exp_index z l ω : ℝ)| ≤ Real.exp z := by
  have hlt := ZMod.val_lt (coeff_in_W_of_sum_mem (2 * ⌊Real.exp z⌋₊ + 1) l ω)
  have hb : |shifted_exp_index z l ω| ≤ ⌊Real.exp z⌋₊ := by
    rw [shifted_exp_index, term_inv, abs_le]
    omega
  exact le_trans (by exact_mod_cast hb) (Nat.floor_le (Real.exp_pos z).le)
theorem depends_on_finite_set_probabilistic_independence_bounds_2 (z : ℝ) (l : ℕ) : DependsOn (shifted_exp_index z l) (({box_level_from_exponential z l} : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) :=
  fun _ _ e => by simp only [shifted_exp_index, term_inv, depends_on_singleton_modular_update_probability_2 _ l e]
theorem distribution_approximation.implies_sieve_eventually (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in good_filter, ∀ (z : ℝ) (L : product_finite_type → ℤ),
    s.sc_log_nat_ceil_bound n C₀ ≤ z → distribution_approximation s.J z L → parameter_size_constraints_complexity_degree_bounds s n C₀ L := by
  filter_upwards [almost_everywhere_independent_extension_bound n h, triple_bound_on_w_and_v n h, eventually_c_le_t 1] with s hs hD ht z L hz hL
  have norm_nonneg_z : 0 ≤ z := by linarith [hD.1]
  refine ⟨hL.implies_loc, fun p => ?_⟩
  have hq : s.lift_to_extended_index n C₀ ≤ 2 * ⌊Real.exp z⌋₊ + 1 := by
    have : s.lift_to_extended_index n C₀ ≤ ⌊Real.exp z⌋₊ :=
      Nat.le_floor ((Real.le_exp_log _).trans (Real.exp_le_exp.2 hz))
    omega
  obtain ⟨E, hE, hτ⟩ := hs _ _ ⌊Real.exp z⌋₊ hq (modular_update_probability.proj_satisfies_property (floor_exp_lower_bound norm_nonneg_z) 0) p
  obtain ⟨I, hI, hI'⟩ := modular_update_probability.loc_finite_support (is_local_probabilistic_independence_bounds_2 z 0) hL.implies_loc
  obtain ⟨g, -, hg⟩ := approximate_renaming hI hI' (ε := s.J⁻¹ ^ 5) fun A => by
    rw [distribution_of_is_uniform norm_nonneg_z]
    exact (abs_sub_le_iff.1 ((equivalence_loc_and_distribution_bound.1 hL).2 A)).2
  replace hτ := (measure_invariant_under_reindexing g (modular_update_probability.loc_pair_fst_snd hE.1 (is_local_probabilistic_independence_bounds_2 z 0) fun e v => e ≠ (v : ZMod _))).trans_le hτ
  refine ⟨loc_rename g E, hE.loc_rename g, le_trans (modular_update_probability.prob_union_bound_modular_update_probability_2 fun ω h₁ h₂ => ?_) ((add_le_add hτ hg).trans_eq (by ring))⟩
  rw [real_span_lie, ← not_not.1 h₂]
  exact h₁
theorem distribution_approximation.conj {J z : ℝ} {L L' : product_finite_type → ℤ} (h : distribution_approximation J z L) (h' : distribution_approximation J z L') :
    ∃ g : equiv_relabeling_as_monodromy_matrix, probability_x (fun ω => loc_rename g L ω ≠ L' ω) ≤ 2 * J⁻¹ ^ 5 := by
  obtain ⟨I, hI, hI'⟩ := modular_update_probability.loc_finite_support h.implies_loc h'.implies_loc
  obtain ⟨g, -, hg⟩ := approximate_renaming hI hI' (ε := 2 * J⁻¹ ^ 5) fun A => by
    linarith [abs_sub_le_iff.1 ((equivalence_loc_and_distribution_bound.1 h).2 A), abs_sub_le_iff.1 ((equivalence_loc_and_distribution_bound.1 h').2 A)]
  exact ⟨g, hg⟩
def floor_exp_half (z : ℝ) : ℕ := ⌊Real.exp (z / 2)⌋₊
theorem eventually_inequality (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in good_filter, ∀ (z : ℝ) (l l' : ℕ), 30 * s.sc_log_nat_ceil_bound n C₀ ≤ z →
    box_level_from_exponential (z / 2 + s.sc_log_nat_ceil_bound n C₀) l ≠ box_level_from_exponential (z - Real.log (floor_exp_half z)) l' →
    let X := shifted_exp_index (z / 2 + s.sc_log_nat_ceil_bound n C₀) l
    let Y := shifted_exp_index (z - Real.log (floor_exp_half z)) l'
    let L := fun ω => X ω + floor_exp_half z * Y ω
    distribution_approximation s.J z L ∧
    (∀ v : ℤ, |(v : ℝ)| ≤ s.lam → ∃ g : equiv_relabeling_as_monodromy_matrix,
      probability_x (fun ω => loc_rename g (computable_pair_computable_function_closure_5_2 X Y) ω ≠ (X ω + v * Y ω, Y ω)) ≤ s.J⁻¹ ^ 5) ∧
    ∀ p : divisibility_constraints_full C₀ s.J, ∃ E : product_finite_type → ZMod ((p.1 : ℕ) ^ n), proper_analytic_action_data E ∧ Indep E L ∧
      probability_x (fun ω => E ω ≠ real_span_lie _ Y ω) ≤ s.J⁻¹ ^ 5 := by
  filter_upwards [prime_power_bound_eventually n h, eventually_c_le_J 2, eventually_t_le_lam_le_J] with s hs left_kernel_of_one_minus_eps hpos z l l' hz ne X Y L
  set D : ℝ := (s.lift_to_extended_index n C₀ : ℝ)
  have h_pow_le_3 : ∀ a : ℝ, a ≤ s.J ^ 5 → a * s.J ^ 15 ≤ D := fun a ha =>
    le_trans (by rw [show 20 = 5 + 15 from rfl, pow_add]; gcongr) hs.1
  have h_pow_ineq_2 : s.J ≤ s.J ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
  have hD : 2 ≤ D := (left_kernel_of_one_minus_eps.trans (le_self_pow₀ (by linarith) (by norm_num))).trans hs.1
  have hD0 : 0 < D := by linarith
  have scaled_product_param : Real.exp (s.sc_log_nat_ceil_bound n C₀) = D := Real.exp_log hD0
  have hΔ : 0 ≤ s.sc_log_nat_ceil_bound n C₀ := Real.log_nonneg (by linarith)
  have hx : D ^ 2 ≤ Real.exp (z / 2) := by
    rw [← scaled_product_param, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  have hQ : 0 < floor_exp_half z := Nat.floor_pos.2 (Real.one_le_exp (by linarith))
  have int_mv_polynomial_eval : Real.exp z = Real.exp (z / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  obtain ⟨⟨hA, hB, hM₁, hM₂⟩, hk, e₁, e₂, e₃, e₄⟩ := modular_update_probability.floor_parameter_bounds hD hx (A := ⌊Real.exp (z / 2 + s.sc_log_nat_ceil_bound n C₀)⌋₊)
    (B := ⌊Real.exp (z - Real.log (floor_exp_half z))⌋₊) (Q := floor_exp_half z) (M := ⌊Real.exp z⌋₊) (by rw [Real.exp_add, scaled_product_param]) rfl
    (by rw [Real.exp_sub, Real.exp_log (by exact_mod_cast hQ), int_mv_polynomial_eval]) (by rw [int_mv_polynomial_eval]) rfl
  have : NeZero (floor_exp_half z) := ⟨hQ.ne'⟩
  have : NeZero ((2 * ⌊Real.exp (z / 2 + s.sc_log_nat_ceil_bound n C₀)⌋₊ + 1) / floor_exp_half z) := ⟨fun e => by
    rw [e, Nat.cast_zero] at hk
    linarith⟩
  have hXY := indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨modular_update_probability.proj_satisfies_property (l := l) (by omega), modular_update_probability.proj_satisfies_property (l := l') (by omega),
    modular_update_probability.indep_distinct_projections ne⟩
  have small := (bound_a_ratio_and_inverse_power_probabilistic_independence_bounds_2 left_kernel_of_one_minus_eps zero_le_one (h_pow_le_3 1 (by linarith)) hD0).2
  have nonzero_weight_existence_main_implication_chains_2 : 6 / D = 6 * (1 / D) := by ring
  have h0 : 0 ≤ 1 / D := by positivity
  refine ⟨equivalence_loc_and_distribution_bound.2 ⟨modular_update_probability.loc_pair_fst_snd (is_local_probabilistic_independence_bounds_2 _ l) (is_local_probabilistic_independence_bounds_2 _ l') fun a b => a + floor_exp_half z * b, fun A =>
    (modular_update_probability.interval_counting_error_bound rfl hXY hM₁ hM₂ A).trans (by linarith)⟩, fun v ratio_le_sum_cross => ?_, fun p => ?_⟩
  · obtain ⟨g, hg⟩ := modular_update_probability.exists_good_approximation_bound hXY v
    refine ⟨g, hg.trans ?_⟩
    have hv' := (bound_a_ratio_and_inverse_power_probabilistic_independence_bounds_2 left_kernel_of_one_minus_eps (abs_nonneg (v : ℝ)) (h_pow_le_3 _ (by linarith [hpos.2.2])) hD0).2
    calc _ ≤ |(v : ℝ)| * (2 / D) := by rw [mul_div_assoc]; gcongr
      _ = 2 * (|(v : ℝ)| / D) := by ring
      _ ≤ _ := by linarith [(by positivity : 0 ≤ |(v : ℝ)| / D)]
  ·
    have hm : (((p.1 : ℕ) ^ n : ℕ) : ℝ) * 4 * s.J ^ 15 ≤ D := by
      refine le_trans ?_ (hs.2 p)
      rw [mul_assoc, show 20 = 5 + 15 from rfl, pow_add]
      gcongr
      exact le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two left_kernel_of_one_minus_eps 5)
    obtain ⟨hm₁, hm₂⟩ := bound_a_ratio_and_inverse_power_probabilistic_independence_bounds_2 left_kernel_of_one_minus_eps (Nat.cast_nonneg ((p.1 : ℕ) ^ n)) (le_trans (by linarith) hk) (by linarith)
    obtain ⟨E, hE, hi, hτ⟩ := modular_update_probability.modulus_reduction_with_error rfl (Nat.cast_le.1 hm₁) hXY
    have j_squared_eq_neg_one : 0 ≤ s.J⁻¹ ^ 5 := by positivity
    exact ⟨E, hE, hi, hτ.trans (by linarith)⟩

end entropy_decomposition_determinant.probabilistic_independence_bounds
