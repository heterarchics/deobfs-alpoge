module
public import Proofs.dense_approximation_lattice
public import Proofs.gaussian_product_distribution
public import Proofs.gaussian_projection_measure
import Proofs.weighted_cone_sum_generators
import Proofs.weighted_interval_bounds

@[expose] public section
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W}
namespace zeta_function_structure
variable (S : zeta_function_structure D)

def weighted_sum_of_generators (γ : ℝ → ℝ≥0) (n : ℕ) : measure_minkowski_constructions.greedy_basis_inductive W n := fun E a =>
  box_finset_sum Finset.univ fun α => box_finset_sum Finset.univ fun j : Fin n => a (α, j) • S.G γ n (j + 1) (E α)

variable [W.IsDense] {γ γ' : ℝ → ℝ≥0} {n : ℕ} {lam : ℝ≥0} {σ : Type} [Fintype σ] [DecidableEq σ]
  {E : σ → product_finite_type → ZMod (p ^ n)}

omit [W.IsDense] [DecidableEq σ] in
private theorem weighted_sum_decomposes_per_alpha (γ : ℝ → ℝ≥0) (E : σ → product_finite_type → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) :
    S.weighted_sum_of_generators γ n E a = box_finset_sum Finset.univ fun α => S.span_single γ n (fun j => a (α, j)) (E α) := rfl

omit [W.IsDense] in
private theorem weighted_sum_unit_index (γ : ℝ → ℝ≥0) (E : product_finite_type → ZMod (p ^ n)) (a : Unit × Fin n → ℝ≥0) :
    S.weighted_sum_of_generators γ n (fun _ : Unit => E) a = S.span_single γ n (fun j => a ((), j)) E := by
  rw [weighted_sum_decomposes_per_alpha, Finset.univ_unique, independent_family_singleton]

omit [W.IsDense] [DecidableEq σ] in
private theorem construction_scalar_mul (γ : ℝ → ℝ≥0) (E : σ → product_finite_type → ZMod (p ^ n)) (t : ℝ≥0) (a : σ × Fin n → ℝ≥0) :
    S.weighted_sum_of_generators γ n E (t • a) = t • S.weighted_sum_of_generators γ n E a := by
  rw [weighted_sum_decomposes_per_alpha, weighted_sum_decomposes_per_alpha, finsum_smul_distrib_probabilistic_independence_bounds]
  exact finsum_congr_probabilistic_independence_bounds fun α _ => S.weighted_cone_sum_scalar_mul γ t _ _

private theorem construction_additive (hγ : approximation_transfer_3 p γ) (hE : uniform_random_variable fun ω α => E α ω) (a b : σ × Fin n → ℝ≥0) :
    S.weighted_sum_of_generators γ n E (a + b) = S.weighted_sum_of_generators γ n E a ⊞₂ S.weighted_sum_of_generators γ n E b := by
  obtain ⟨ℒ, flat, mem, -⟩ := S.cone_separation_existence hE
  have pair_AD_satisfies := (indep_pi_family_iff.1 hE).1
  rw [weighted_sum_decomposes_per_alpha, weighted_sum_decomposes_per_alpha, weighted_sum_decomposes_per_alpha, ← flat.finsum_distrib (fun α _ => mem α _ (S.weighted_cone_sum_is_cone_element hγ (pair_AD_satisfies α) _))
    fun α _ => mem α _ (S.weighted_cone_sum_is_cone_element hγ (pair_AD_satisfies α) _)]
  exact finsum_congr_probabilistic_independence_bounds fun α _ => S.weighted_cone_sum_additive hγ (pair_AD_satisfies α) _ _

theorem fst_divisor_height_single (hγ : approximation_transfer_3 p γ) (hE : uniform_random_variable fun ω α => E α ω) (α : σ) (j : Fin n) :
    S.weighted_sum_of_generators γ n E (Pi.single (α, j) 1) = S.G γ n (j + 1) (E α) := by
  obtain ⟨ℒ, flat, mem, -⟩ := S.cone_separation_existence hE
  have pair_AD_satisfies := (indep_pi_family_iff.1 hE).1
  rw [weighted_sum_decomposes_per_alpha, flat.finsum_single_eq (Finset.mem_univ α) (mem α _ (S.weighted_cone_sum_is_cone_element hγ (pair_AD_satisfies α) _)) fun β _ e => by
    rw [← S.weighted_cone_sum_zero_coeff γ (E β)]
    exact congrArg (S.span_single γ n · (E β)) (funext fun k => by simp [e]),
    S.weighted_cone_sum_single_support hγ (pair_AD_satisfies α) j fun k e => by simp [e], Pi.single_eq_same, one_smul]

private theorem weighted_sum_bilinear_form (hγ : approximation_transfer_3 p γ) (hγ' : approximation_transfer_3 p γ') (hE : uniform_random_variable fun ω α => E α ω) (a b : σ × Fin n → ℝ≥0) :
    inner_product_form (S.weighted_sum_of_generators γ n E a) (S.weighted_sum_of_generators γ' n E b) = ∑ x, ∑ y, (a x : ℝ) * measure_minkowski_constructions.inner_product_of_up_maps_formula σ n (inner_product_module_map_teichmuller p γ γ') x y * b y := by
  obtain ⟨ℒ, flat, mem, -, greedy_orthogonal_outside⟩ := S.cone_separation_existence hE
  have pair_AD_satisfies := (indep_pi_family_iff.1 hE).1
  rw [weighted_sum_decomposes_per_alpha, weighted_sum_decomposes_per_alpha, flat.inner_product_of_sums (fun α _ => mem α _ (S.weighted_cone_sum_is_cone_element hγ (pair_AD_satisfies α) _))
    fun α _ => mem α _ (S.weighted_cone_sum_is_cone_element hγ' (pair_AD_satisfies α) _), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_eq_single_of_mem α (Finset.mem_univ α) fun β _ e =>
    greedy_orthogonal_outside α β _ _ e.symm (S.weighted_cone_sum_is_cone_element hγ (pair_AD_satisfies α) _) (S.weighted_cone_sum_is_cone_element hγ' (pair_AD_satisfies β) _), S.weighted_cone_sum_pairing_formula hγ hγ' (pair_AD_satisfies α)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem α (Finset.mem_univ α) fun β _ e => by
    simp [measure_minkowski_constructions.inner_product_of_up_maps_formula, e.symm]]
  simp [measure_minkowski_constructions.inner_product_of_up_maps_formula]

private theorem weighted_sum_properties (hγ : approximation_transfer_3 p γ) (hE : uniform_random_variable fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    is_nonpositive_on_special_set (S.weighted_sum_of_generators γ n E a) ∧ stabilizer_of_fixed_point (fun ω α => E α ω) (S.weighted_sum_of_generators γ n E a) :=
  let ⟨_, flat, mem, hN, _⟩ := S.cone_separation_existence hE
  hN _ (flat.finsum_mem_cone fun α _ => mem α _ (S.weighted_cone_sum_is_cone_element hγ ((indep_pi_family_iff.1 hE).1 α) _))

private theorem weighted_sum_embedding (hγ : approximation_transfer_3 p γ) (hE : uniform_random_variable fun ω α => E α ω) {τ : Type} [Fintype τ] (i : τ ↪ σ)
    {a : σ × Fin n → ℝ≥0} (ha : ∀ q, q.1 ∉ Set.range i → a q = 0) :
    S.weighted_sum_of_generators γ n E a = S.weighted_sum_of_generators γ n (E ∘ i) fun q => a (i q.1, q.2) := by
  obtain ⟨ℒ, flat, mem, -⟩ := S.cone_separation_existence hE
  exact flat.finsum_equiv_comp (u := fun α => S.span_single γ n (fun j => a (α, j)) (E α)) i
    (fun α => mem α _ (S.weighted_cone_sum_is_cone_element hγ ((indep_pi_family_iff.1 hE).1 α) _)) fun α hα => by
      rw [show (fun j => a (α, j)) = 0 from funext fun j => ha (α, j) hα, weighted_cone_sum_zero_coeff]

private theorem weighted_sum_split_two (hγ : approximation_transfer_3 p γ) (hE : uniform_random_variable fun ω α => E α ω) {α β : σ} (e : α ≠ β) (a : σ × Fin n → ℝ≥0) :
    S.weighted_sum_of_generators γ n E a = (S.span_single γ n (fun j => a (α, j)) (E α) ⊞₂ S.span_single γ n (fun j => a (β, j)) (E β)) ⊞₂
      box_finset_sum ((Finset.univ.erase α).erase β) fun δ => S.span_single γ n (fun j => a (δ, j)) (E δ) :=
  let ⟨_, flat, mem, _⟩ := S.cone_separation_existence hE
  flat.finsum_fin_two (u := fun δ => S.span_single γ n (fun j => a (δ, j)) (E δ)) e fun δ =>
    mem δ _ (S.weighted_cone_sum_is_cone_element hγ ((indep_pi_family_iff.1 hE).1 δ) _)

private theorem comb_invariant_under_row_op (hγ : approximation_transfer_3 p γ) (hE : uniform_random_variable fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) {α β : σ} (e : α ≠ β)
    (u : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n))
    (ha : ∀ m, measure_minkowski_constructions.tag_of (fun j => a (α, j)) m ≤ measure_minkowski_constructions.tag_of (fun j => a (β, j)) m) :
    S.weighted_sum_of_generators γ n (Function.update E α fun ω => u * E α ω + χ * E β ω) a = S.weighted_sum_of_generators γ n E a := by
  have two := cone_pairing_decomposition.pair_independent hE e
  rw [S.weighted_sum_split_two hγ (cone_pairing_decomposition.linear_combination_preserves_property_cone_pairing_decomposition hE e u χ) e, S.weighted_sum_split_two hγ hE e, Function.update_self,
    Function.update_of_ne e.symm, S.relation_monotone hγ χ ha _ _ (by simpa using cone_pairing_decomposition.independence_add_left two u 0),
    S.sum_invariant_unit_scaling hγ _ u (indep_pair_iff_probabilistic_independence_bounds_2.1 two).1]
  refine congrArg _ (finsum_congr_probabilistic_independence_bounds fun δ hδ => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hδ))]

private theorem weighted_sum_factorization (hγ : approximation_transfer_3 p γ) (hE : uniform_random_variable fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    ∃ (Ξ : W.M.F) (δ : σ → ℕ → ℝ → ℝ≥0), (∀ α i, measurable_bdd_above_condition p (δ α i)) ∧
      witt_congruence_pair Ξ (S.weighted_sum_of_generators γ n E a) (box_finset_sum Finset.univ fun α => digit_weighted_sum D n (δ α) (E α)) := by
  have pair_AD_satisfies := (indep_pi_family_iff.1 hE).1
  have hp : 3 ≤ p := le_trans (by norm_num) S.prime_bound
  cases n with
  | zero =>
    refine ⟨0, 0, fun _ _ => cone_pairing_decomposition.zero_orthogonal_lift_decomposition, zero_direction_parallel_iff_eq.2 (finsum_congr_probabilistic_independence_bounds fun α _ => ?_)⟩
    rw [digit_weighted_sum, Finset.univ_eq_empty, finsum_empty_is_zero, Finset.range_zero, finsum_empty_is_zero]
  | succ m =>
    have one : ∀ α, linear_2 ((1 : Matrix σ σ (ZMod (p ^ (m + 1)))) α) E = E α := fun α => funext fun ω => by
      simp [linear_2, Matrix.one_apply]
    have teichmuller_lift_one_modular_pair_constructions_2 : ∀ α i, mod_p_truncated_combination i ((1 : Matrix σ σ (ZMod (p ^ (m + 1)))) α) E = zmod_digit_extraction p i ∘ E α := fun α i => by
      have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow m.succ_ne_zero (by omega)⟩
      have d₀ : zmod_digit_extraction p 0 (0 : ZMod (p ^ (m + 1))) = 0 := by simp [zmod_digit_extraction]
      have d₁ : zmod_digit_extraction p 0 (1 : ZMod (p ^ (m + 1))) = 1 := by simp [zmod_digit_extraction, ZMod.val_one]
      funext ω
      simp [mod_p_truncated_combination, linear_2, Matrix.one_apply, apply_ite (zmod_digit_extraction p 0), d₀, d₁]
    choose δ invariant_extends_to_all_levels of_target using fun α => S.existence_dominating_sequence hγ (pair_AD_satisfies α) fun j => a (α, j)
    have := adjoin_subalgebra hE 1 isUnit_one δ invariant_extends_to_all_levels (fun α => S.span_single γ (m + 1) (fun j => a (α, j)) (E α))
      (fun α => by rw [one]; exact (S.sum_equiv_exists hγ _).eqv.holds_operator_norm_indicator_properties (pair_AD_satisfies α)) (fun α => by rw [one]; exact of_target α) hp
    simp only [teichmuller_lift_one_modular_pair_constructions_2] at this
    exact ⟨_, δ, invariant_extends_to_all_levels, this⟩

theorem weighted_sum_has_property_weighted_sum_generators (hγ : approximation_transfer_3 p γ) (hE : uniform_random_variable fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    sub_equiv_mapped_inductive (S.weighted_sum_of_generators γ n E a) := by
  obtain ⟨Ξ, δ, hδ, of_target⟩ := S.weighted_sum_factorization hγ hE a
  have digits := cone_pairing_decomposition.multivariate_unit_transfer hE
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (E := fun q : σ × Fin n => zmod_digit_extraction p q.2 ∘ E q.1) digits
  have filtration_yields_object := product_distribution_property D (le_trans (by norm_num) S.prime_bound) (E := fun q : σ × Fin n => zmod_digit_extraction p q.2 ∘ E q.1) digits
    (fun q => δ q.1 q.2) fun q => hδ _ _
  rw [flat.finsum_fintype_prod fun q => mem _ q (hδ _ _)] at filtration_yields_object
  rw [finsum_congr_probabilistic_independence_bounds (u := fun α => digit_weighted_sum D n (δ α) (E α)) fun α _ =>
    flat.finsum_range_eq_fin_univ fun i hi => mem _ (α, ⟨i, hi⟩) (hδ α i)] at of_target
  rwa [sub_equiv_mapped_inductive, of_target.C_measure_equals.1, of_target.C_measure_equals.2.1]

theorem weighted_sum_is_homomorphism (hγ : approximation_transfer_3 p γ) (le : ∀ μ, γ μ ≤ lam) : measure_minkowski_constructions.minkowski_functional_axioms (S.weighted_sum_of_generators γ n) (inner_product_module_map_teichmuller p γ γ) (integral_single p γ) lam where
  add _ a b hE := S.construction_additive hγ hE a b
  smul E t a _ := S.construction_scalar_mul γ E t a
  gram _ a b hE := S.weighted_sum_bilinear_form hγ hγ hE a b
  sub _ i _ hE ha := S.weighted_sum_embedding hγ hE i ha
  r_equivariance_under_sl2z E a g hE := by
    rw [weighted_sum_decomposes_per_alpha, smul_finsum_x]
    exact finsum_congr_probabilistic_independence_bounds fun α _ => (S.sum_equiv_exists hγ _).eqv g _ ((indep_pi_family_iff.1 hE).1 α)
  upper_unipotent_3x3 E a α β u χ e hu hE ha := by
    obtain ⟨u, rfl⟩ := hu
    exact S.comb_invariant_under_row_op hγ hE a e u χ ha
  indep_zmod_bound E Z f a hE ind ha := by
    rw [weighted_sum_unit_index, weighted_sum_unit_index]
    have eqv := (S.sum_equiv_exists hγ fun j => a ((), j)).eqv
    exact equiv_independent_smoothing_identity eqv ((S.le_bound_scaled_weight hγ le _).le_scale_up eqv (mul_le_of_le_one_right' ha)) hE ind f
  mod E E' a hE h_k_exists := by
    rw [weighted_sum_unit_index, weighted_sum_unit_index]
    simpa using cell_lifting_data (S.sum_equiv_exists hγ _).eqv (correlated_preserves_order.1 (S.le_bound_scaled_weight hγ le fun j => a ((), j))) hE h_k_exists
  indep_measure_bound E Z a hE ind := by
    have mem := S.weighted_cone_sum_is_cone_element hγ hE fun j => a ((), j)
    have sub := (S.cone_nonempty_and_properties hE).2
    have prod := pythagorean_independent_families ind (sub _ mem).1 (loc_implies_of_map hE.1) (sub _ (mem.box (S.top_mem_D E))).1 (sub _ mem).2
      (satisfies_probabilistic_independence_bounds_2 hE.1) (config_range_nonempty_closed Z).1.zero (satisfies_probabilistic_independence_bounds_2 ind.2.1)
    rw [measure_minkowski_constructions.approximation_step_frobenius_approximation_convergence, one_smul, weighted_sum_unit_index, ← S.sum_equiv_scaled_weight hγ hE]
    refine (congrArg _ (independent_gaussian_additivity ind).1).trans ?_
    simpa using prod.2.1
  relation_implies_domain_membership _ _ _ _ := admissible_structure_entropy_decomposition_determinant.IsDense.dense (W := W) Unit ▸ Set.mem_univ _
  prod _ _ a b _ _ hE ind hy hy' :=
    (pythagorean_independent_families ind (S.weighted_sum_properties hγ hE a).1 (S.weighted_sum_properties hγ hE b).1 (S.construction_additive hγ hE a b ▸ (S.weighted_sum_properties hγ hE _).1)
      (S.weighted_sum_properties hγ hE a).2 (S.weighted_sum_properties hγ hE b).2 hy.2 hy'.2).1
  mean _ a hE := (S.weighted_sum_properties hγ hE a).1.step_mean
  tail _ a A hE := by
    obtain ⟨int, bound⟩ := (S.weighted_sum_has_property_weighted_sum_generators hγ hE a).lift_output_integrality 2
    refine (measure_minkowski_constructions.row_ops_weighted_comb.scaled_distance_sq_le_moment_four _ A int).trans (bound.trans_eq ?_)
    norm_num [Nat.doubleFactorial]

theorem cone_generator_characterization (hγ : approximation_transfer_3 p γ) (hE : uniform_random_variable fun ω α => E α ω) {x : W.M.F}
    (hx : Cone {y | ∃ α j, j ≤ n ∧ y = S.G γ n j (E α)} x) : ∃ a, x = S.weighted_sum_of_generators γ n E a := by
  have zero : 0 = S.weighted_sum_of_generators γ n E 0 := (finsum_eq_zero_of_all_zero_probabilistic_independence_bounds fun α _ => S.weighted_cone_sum_zero_coeff γ (E α)).symm
  induction hx with
  | gen h =>
    obtain ⟨α, _ | j, hj, rfl⟩ := h
    · exact ⟨0, (S.S_G_at_zero_is_zero hγ ((indep_pi_family_iff.1 hE).1 α)).trans zero⟩
    · exact ⟨_, (S.fst_divisor_height_single hγ hE α ⟨j, hj⟩).symm⟩
  | zero => exact ⟨0, zero⟩
  | box _ _ ih ih' =>
    obtain ⟨a, rfl⟩ := ih
    obtain ⟨b, rfl⟩ := ih'
    exact ⟨a + b, (S.construction_additive hγ hE a b).symm⟩
  | smul c _ ih =>
    obtain ⟨a, rfl⟩ := ih
    exact ⟨c • a, (S.construction_scalar_mul γ E c a).symm⟩

omit [Fintype σ] in
private theorem bilinear_kernel_bound {κ : ℝ} (hκ : 0 ≤ κ) (x y : σ × Fin n) : measure_minkowski_constructions.inner_product_of_up_maps_formula σ n κ x y ≤ n * κ := by
  rw [measure_minkowski_constructions.inner_product_of_up_maps_formula]
  split_ifs
  · have : min (x.2 : ℕ) y.2 + 1 ≤ n := (min_le_left _ _).trans_lt x.2.2
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) hκ
  · positivity

theorem squared_distance_bound_for_ideal_maps (hγ : approximation_transfer_3 p γ) (hγ' : approximation_transfer_3 p γ') (hE : uniform_random_variable fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    dist (S.weighted_sum_of_generators γ n E a) (S.weighted_sum_of_generators γ' n E a) ^ 2 ≤ n * (∑ q, (a q : ℝ)) ^ 2 * l2_distance_squared p γ γ' := by
  have nonneg : 0 ≤ l2_distance_squared p γ γ' := MeasureTheory.integral_nonneg fun _ => sq_nonneg _
  have gram : ∀ x y, measure_minkowski_constructions.inner_product_of_up_maps_formula σ n (l2_distance_squared p γ γ') x y =
      measure_minkowski_constructions.inner_product_of_up_maps_formula σ n (inner_product_module_map_teichmuller p γ γ) x y + measure_minkowski_constructions.inner_product_of_up_maps_formula σ n (inner_product_module_map_teichmuller p γ' γ') x y - 2 * measure_minkowski_constructions.inner_product_of_up_maps_formula σ n (inner_product_module_map_teichmuller p γ γ') x y := fun x y => by
    simp only [measure_minkowski_constructions.inner_product_of_up_maps_formula, l2_distance_expansion hγ.1 hγ'.1]
    split_ifs <;> ring
  calc dist (S.weighted_sum_of_generators γ n E a) (S.weighted_sum_of_generators γ' n E a) ^ 2
      = ∑ x, ∑ y, (a x : ℝ) * measure_minkowski_constructions.inner_product_of_up_maps_formula σ n (l2_distance_squared p γ γ') x y * a y := by
        rw [dist_sq_formula_geodesic_square_embedding, ← inner_self_eq_norm_sq_normed_cone_structure_2, ← inner_self_eq_norm_sq_normed_cone_structure_2, S.weighted_sum_bilinear_form hγ hγ hE, S.weighted_sum_bilinear_form hγ' hγ' hE, S.weighted_sum_bilinear_form hγ hγ' hE]
        simp only [gram, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    _ ≤ ∑ x, ∑ y, (a x : ℝ) * (n * l2_distance_squared p γ γ') * a y := by
        gcongr with x _ y _
        exact bilinear_kernel_bound nonneg x y
    _ = n * (∑ q, (a q : ℝ)) ^ 2 * l2_distance_squared p γ γ' := by
        simp only [← Finset.mul_sum, ← Finset.sum_mul]
        ring

private theorem comb_decomposition_weighted_sum_generators_2 {η : ℝ} {Λ : Finset ℝ} (hΛ : ∀ l ∈ Λ, shift_join η l ⊆ support_interval p) (𝒥 : combinatorial_structure_probabilistic_independence_bounds_2 W n η Λ)
    (h : ∀ (l : Λ) (j : Fin n) E, uniform_random_variable E → 𝒥.comb (fun _ : Unit => E)
      (fun q => open Classical in if q.2 = (l, j) then 1 else 0) = S.G (interval_indicator_probabilistic_independence_bounds_2 η l) n (j + 1) E)
    (hE : uniform_random_variable fun ω α => E α ω) (w : σ × Λ × Fin n → ℝ≥0) :
    𝒥.comb E w = box_finset_sum Finset.univ fun q => w q • S.G (interval_indicator_probabilistic_independence_bounds_2 η q.2.1) n (q.2.2 + 1) (E q.1) := by
  classical
  obtain ⟨ℒ, flat, mem, -⟩ := S.cone_separation_existence hE
  have single : ∀ (q : σ × Λ × Fin n) (t : ℝ≥0),
      𝒥.comb E (Pi.single q t) = t • S.G (interval_indicator_probabilistic_independence_bounds_2 η q.2.1) n (q.2.2 + 1) (E q.1) := fun ⟨α, l, j⟩ t => by
    rw [← h l j _ ((indep_pi_family_iff.1 hE).1 α), show Pi.single (α, l, j) t = t • (Pi.single (α, l, j) 1 : _ → ℝ≥0) by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], 𝒥.construction_scalar_mul E t _ hE,
      𝒥.sub E ⟨fun _ : Unit => α, fun _ _ _ => rfl⟩ _ hE fun q hq => Pi.single_eq_of_ne
        (fun e => hq ⟨(), (congrArg Prod.fst e).symm⟩) _]
    congr 2
    funext q
    change (Pi.single (α, l, j) 1 : σ × Λ × Fin n → ℝ≥0) (α, q.2) = _
    simp [Pi.single_apply]
  have part : ∀ s : Finset (σ × Λ × Fin n), 𝒥.comb E (∑ q ∈ s, Pi.single q (w q)) =
      box_finset_sum s fun q => w q • S.G (interval_indicator_probabilistic_independence_bounds_2 η q.2.1) n (q.2.2 + 1) (E q.1) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using 𝒥.construction_scalar_mul E 0 0 hE
    | insert q s hq ih =>
      rw [Finset.sum_insert hq, 𝒥.construction_additive E _ _ hE, ih, single, finset_barycenter_insert flat hq fun q _ =>
        mem q.1 _ (S.generator_scaled_in_set (integrable_charfunc (hΛ _ q.2.1.2)) _ _ _)]
  rw [← part, Finset.univ_sum_single]

theorem comb_equals_ideal_map_of_weighted_sum {η : ℝ} {Λ : Finset ℝ} (hΛ : ∀ l ∈ Λ, shift_join η l ⊆ support_interval p) (𝒥 : combinatorial_structure_probabilistic_independence_bounds_2 W n η Λ)
    (h : ∀ (l : Λ) (j : Fin n) E, uniform_random_variable E → 𝒥.comb (fun _ : Unit => E)
      (fun q => open Classical in if q.2 = (l, j) then 1 else 0) = S.G (interval_indicator_probabilistic_independence_bounds_2 η l) n (j + 1) E)
    (hE : uniform_random_variable fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    measure_minkowski_constructions.pairing_map 𝒥 E a = S.weighted_sum_of_generators (∑ l ∈ Λ, (lo η l).toNNReal • interval_indicator_probabilistic_independence_bounds_2 η l) n E a := by
  obtain ⟨ℒ, flat, mem, -⟩ := S.cone_separation_existence hE
  have pair_AD_satisfies := (indep_pi_family_iff.1 hE).1
  have pf : ∀ l : Λ, approximation_transfer_3 p (interval_indicator_probabilistic_independence_bounds_2 η l) := fun l => integrable_charfunc (hΛ l l.2)
  have term : ∀ α (l : Λ) (j : Fin n) (t : ℝ≥0), t • S.G (interval_indicator_probabilistic_independence_bounds_2 η l) n (j + 1) (E α) ∈ ℒ := fun α l j t =>
    mem α _ (S.generator_scaled_in_set (pf l) t j _)
  rw [measure_minkowski_constructions.pairing_map, S.comb_decomposition_weighted_sum_generators_2 hΛ 𝒥 h hE, flat.finsum_fintype_prod fun q : σ × Λ × Fin n => term q.1 q.2.1 q.2.2 _, weighted_sum_of_generators]
  refine finsum_congr_probabilistic_independence_bounds fun α _ => ?_
  rw [flat.finsum_fintype_prod fun q : Λ × Fin n => term α q.1 q.2 _, flat.double_sum_commute_cone_finite_sum fun l _ j _ => term α l j _]
  refine finsum_congr_probabilistic_independence_bounds fun j _ => ?_
  rw [← Finset.sum_coe_sort Λ, S.g_finite_sum (fun (l : Λ) _ => (pf l).smul _) j.2 (pair_AD_satisfies α), finsum_smul_distrib_probabilistic_independence_bounds]
  exact finsum_congr_probabilistic_independence_bounds fun l _ => by rw [S.g_homogeneous (pf l) _ j.2 (pair_AD_satisfies α), mul_smul]

end zeta_function_structure
end entropy_decomposition_determinant.module_map_teichmuller
