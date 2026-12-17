module
public import Proofs.filtration_complement_evaluation
public import Proofs.gaussian_measurable_sum
public import Proofs.gaussian_independence
import Proofs.convolution_cone_membership
import Proofs.embedding_height_bounds

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W}
namespace zeta_measure_structure
variable (S : zeta_measure_structure D)

def truncation_defect (γ : ℝ → ℝ≥0) (n : ℕ) : measure_minkowski_constructions.greedy_basis_inductive W n := fun E a =>
  span_of_finset_pairwise Finset.univ fun α => span_of_finset_pairwise Finset.univ fun j : Fin n => a (α, j) • S.G γ n (j + 1) (E α)

variable [W.IsDense] {γ γ' : ℝ → ℝ≥0} {n : ℕ} {lam : ℝ≥0} {σ : Type} [Fintype σ] [DecidableEq σ]
  {E : σ → product_finite_type → ZMod (p ^ n)}

omit [W.IsDense] [DecidableEq σ] in
private theorem weighted_sum_decomposes_per_alpha (γ : ℝ → ℝ≥0) (E : σ → product_finite_type → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) :
    S.truncation_defect γ n E a = span_of_finset_pairwise Finset.univ fun α => S.span_single γ n (fun j => a (α, j)) (E α) := rfl

omit [W.IsDense] in
private theorem unit_index_simplification (γ : ℝ → ℝ≥0) (E : product_finite_type → ZMod (p ^ n)) (a : Unit × Fin n → ℝ≥0) :
    S.truncation_defect γ n (fun _ : Unit => E) a = S.span_single γ n (fun j => a ((), j)) E := by
  simp [weighted_sum_decomposes_per_alpha, span_of_finset_pairwise]

omit [W.IsDense] [DecidableEq σ] in
private theorem transform_smul_linear (γ : ℝ → ℝ≥0) (E : σ → product_finite_type → ZMod (p ^ n)) (t : ℝ≥0)
    (a : σ × Fin n → ℝ≥0) :
    S.truncation_defect γ n E (t • a) = t • S.truncation_defect γ n E a := by
  rw [weighted_sum_decomposes_per_alpha, weighted_sum_decomposes_per_alpha, scalar_mul_sum_commutes]
  exact finset_sum_congr_modular_pair_constructions fun α _ => S.convolution_smul_linearity γ t _ (E α)

private theorem sum_superadditive (hγ : approximation_transfer_3 p γ) (hE : uniform_random_variable fun ω α => E α ω) (a b : σ × Fin n → ℝ≥0) :
    S.truncation_defect γ n E (a + b) = S.truncation_defect γ n E a ⊞₂ S.truncation_defect γ n E b := by
  obtain ⟨unit_interval_measure, -⟩ := indep_pi_iff.1 hE
  obtain ⟨ℒ, flat, mem, -⟩ := S.existence_orthogonal_cone_family hE
  rw [weighted_sum_decomposes_per_alpha, weighted_sum_decomposes_per_alpha, weighted_sum_decomposes_per_alpha, ← flat.finset_sum_distributes (fun α _ => mem α _ (S.cone_of_convolution hγ (unit_interval_measure α) _))
    fun α _ => mem α _ (S.cone_of_convolution hγ (unit_interval_measure α) _)]
  exact finset_sum_congr_modular_pair_constructions fun α _ => S.convolution_additive_weighted_sum_generators hγ (unit_interval_measure α) _ _

theorem single_eq_G (hγ : approximation_transfer_3 p γ) (hE : uniform_random_variable fun ω α => E α ω) (α : σ) (j : Fin n) :
    S.truncation_defect γ n E (Pi.single (α, j) 1) = S.G γ n (j + 1) (E α) := by
  have u := (indep_pi_iff.1 hE).1
  obtain ⟨ℒ, flat, mem, -⟩ := S.existence_orthogonal_cone_family hE
  rw [weighted_sum_decomposes_per_alpha,
    flat.finprod_single (Finset.mem_univ α) (mem α _ (S.cone_of_convolution hγ (u α) _)) fun β _ hβ => ?_,
    S.convolution_single_coordinate hγ (u α) j fun j' hj' => by simp [hj'], Pi.single_eq_same, one_smul]
  simpa [hβ, Pi.zero_def] using S.convolution_zero_vector γ (E β)

private theorem distance_to_expansion (hγ : approximation_transfer_3 p γ) (hγ' : approximation_transfer_3 p γ') (hE : uniform_random_variable fun ω α => E α ω)
    (a b : σ × Fin n → ℝ≥0) : inner_product_form (S.truncation_defect γ n E a) (S.truncation_defect γ' n E b) =
      ∑ x, ∑ y, (a x : ℝ) * measure_minkowski_constructions.cross_sum_p_adic σ n (inner_product_module_map_teichmuller p γ γ') x y * b y := by
  obtain ⟨unit_interval_measure, -⟩ := indep_pi_iff.1 hE
  obtain ⟨ℒ, flat, mem, -, main_inequality_decay⟩ := S.existence_orthogonal_cone_family hE
  rw [weighted_sum_decomposes_per_alpha, weighted_sum_decomposes_per_alpha, flat.pairing_of_sums_expansion (fun α _ => mem α _ (S.cone_of_convolution hγ (unit_interval_measure α) _))
    (fun α _ => mem α _ (S.cone_of_convolution hγ' (unit_interval_measure α) _))]
  simp only [Fintype.sum_prod_type, measure_minkowski_constructions.cross_sum_p_adic]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  by_cases e : α = β
  · subst e
    rw [S.weighted_cone_sum_pairing_formula hγ hγ' (unit_interval_measure α)]
    simp
  · rw [main_inequality_decay α β _ _ e (S.cone_of_convolution hγ (unit_interval_measure α) _) (S.cone_of_convolution hγ' (unit_interval_measure β) _)]
    simp [e]

private theorem nonneg_and_bounded (hγ : approximation_transfer_3 p γ) (hE : uniform_random_variable fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    is_nonpositive_on_special_set (S.truncation_defect γ n E a) ∧ stabilizer_of_coloring (fun ω α => E α ω) (S.truncation_defect γ n E a) := by
  obtain ⟨unit_interval_measure, -⟩ := indep_pi_iff.1 hE
  obtain ⟨ℒ, flat, mem, hN, -⟩ := S.existence_orthogonal_cone_family hE
  exact hN _ (flat.finsum_mem_cone fun α _ => mem α _ (S.cone_of_convolution hγ (unit_interval_measure α) _))

private theorem embedding_invariance_weighted_sum_generators (hγ : approximation_transfer_3 p γ) (hE : uniform_random_variable fun ω α => E α ω) {τ : Type} [Fintype τ]
    (i : τ ↪ σ)
    {a : σ × Fin n → ℝ≥0} (ha : ∀ q, q.1 ∉ Set.range i → a q = 0) :
    S.truncation_defect γ n E a = S.truncation_defect γ n (E ∘ i) fun q => a (i q.1, q.2) := by
  obtain ⟨unit_interval_measure, -⟩ := indep_pi_iff.1 hE
  obtain ⟨ℒ, flat, mem, -⟩ := S.existence_orthogonal_cone_family hE
  refine flat.finset_sum_embedding i (fun α => mem α _ (S.cone_of_convolution hγ (unit_interval_measure α) _)) fun α hα => ?_
  exact (congrArg (S.span_single γ n · (E α)) (funext fun j => ha (α, j) hα)).trans (S.convolution_zero_vector γ (E α))

private theorem decompose_two (hγ : approximation_transfer_3 p γ) (hE : uniform_random_variable fun ω α => E α ω) {α β : σ} (e : α ≠ β)
    (a : σ × Fin n → ℝ≥0) : S.truncation_defect γ n E a =
      (S.span_single γ n (fun j => a (α, j)) (E α) ⊞₂ S.span_single γ n (fun j => a (β, j)) (E β)) ⊞₂
      span_of_finset_pairwise ((Finset.univ.erase α).erase β) fun δ => S.span_single γ n (fun j => a (δ, j)) (E δ) := by
  obtain ⟨unit_interval_measure, -⟩ := indep_pi_iff.1 hE
  obtain ⟨ℒ, flat, mem, -⟩ := S.existence_orthogonal_cone_family hE
  exact flat.finset_sum_split_two e fun α => mem α _ (S.cone_of_convolution hγ (unit_interval_measure α) _)

private theorem unit_coefficient_update_invariance (hγ : approximation_transfer_3 p γ) (hE : uniform_random_variable fun ω α => E α ω) (a : σ × Fin n → ℝ≥0)
    {α β : σ} (e : α ≠ β)
    (u : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n))
    (ha : ∀ m, measure_minkowski_constructions.tag_of (fun j => a (α, j)) m ≤ measure_minkowski_constructions.tag_of (fun j => a (β, j)) m) :
    S.truncation_defect γ n (Function.update E α fun ω => u * E α ω + χ * E β ω) a = S.truncation_defect γ n E a := by
  have two := cone_pairing_decomposition.equidistributed_pair_iff hE e
  rw [S.decompose_two hγ (cone_pairing_decomposition.independence_via_updated_family hE e u χ) e, S.decompose_two hγ hE e, Function.update_self,
    Function.update_of_ne e.symm]
  have hu : (fun ω => (u : ZMod (p ^ n)) * E α ω + χ * E β ω) =
      fun ω => (u : ZMod (p ^ n)) * (E α ω + (u⁻¹ : (ZMod (p ^ n))ˣ) * χ * E β ω) := by
    funext ω
    rw [mul_add, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]
  rw [hu, S.convolution_unit_invariance hγ _ u (indep_pair_iff_probabilistic_independence_bounds_3.1 (cone_pairing_decomposition.independence_add_scalar_multiple two _)).1,
    S.monotonicity_of_spherical_average hγ _ ha _ _ two]
  congr 1
  exact finset_sum_congr_modular_pair_constructions fun δ hδ => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hδ))]

private theorem factorization_existence_weighted_sum_generators (hγ : approximation_transfer_3 p γ) (hE : uniform_random_variable fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    ∃ (Ξ : W.M.F) (δ : σ → ℕ → ℝ → ℝ≥0), (∀ α i, measurable_bdd_above_on_Ico p (δ α i)) ∧
      corner_distance_structure Ξ (S.truncation_defect γ n E a) (span_of_finset_pairwise Finset.univ fun α => digit_weighted_sum D n (δ α) (E α)) := by
  have unit_interval_measure := (indep_pi_iff.1 hE).1
  rcases n with _ | m
  · refine ⟨0, 0, fun _ _ => cone_pairing_decomposition.zero_is_valid_weight, busemann_parallel_zero_iff_eq.2 ?_⟩
    rw [weighted_sum_decomposes_per_alpha]
    refine finset_sum_congr_modular_pair_constructions fun α _ => ?_
    simp [span_single, digit_weighted_sum]
  · have row : ∀ α, integral_step_def ((1 : Matrix σ σ (ZMod (p ^ (m + 1)))) α) E = E α := fun α => by
      funext ω
      simp [integral_step_def, Matrix.one_apply]
    have h_mod_p_trunc_eq : ∀ α i, mod_p_linear_combination i ((1 : Matrix σ σ (ZMod (p ^ (m + 1)))) α) E = tensor_decomposition_constrained p i ∘ E α := by
      intro α i
      have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow m.succ_ne_zero (by have := S.prime_bound_2; omega)⟩
      have zero : tensor_decomposition_constrained p 0 (0 : ZMod (p ^ (m + 1))) = 0 := by simp [tensor_decomposition_constrained]
      have one : tensor_decomposition_constrained p 0 (1 : ZMod (p ^ (m + 1))) = 1 := by simp [tensor_decomposition_constrained, ZMod.val_one]
      funext ω
      simp [mod_p_linear_combination, integral_step_def, Matrix.one_apply, apply_ite (tensor_decomposition_constrained p 0), zero, one]
    choose δ weighted_step_function Z_satisfies_relation using fun α => S.existence_of_dominating_sequence hγ (unit_interval_measure α) fun j => a (α, j)
    have h := p_adic_lift_bound hE 1 isUnit_one δ weighted_step_function (fun α => S.span_single γ (m + 1) (fun j => a (α, j)) (E α))
      (fun α => by rw [row]; exact (S.convolution_equivariance_weighted_sum_generators hγ _).eqv.span_implies (unit_interval_measure α))
      (fun α => by rw [row]; exact Z_satisfies_relation α) (by have := S.prime_bound_2; omega)
    simp only [h_mod_p_trunc_eq] at h
    exact ⟨_, δ, weighted_step_function, h⟩

theorem has_property_weighted_sum_generators (hγ : approximation_transfer_3 p γ) (hE : uniform_random_variable fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    sub_equiv_mapped_inductive (S.truncation_defect γ n E a) := by
  obtain ⟨Ξ, δ, hδ, Z_satisfies_relation⟩ := S.factorization_existence_weighted_sum_generators hγ hE a
  have digits := cone_pairing_decomposition.multivariate_to_univariate hE
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (E := fun q : σ × Fin n => tensor_decomposition_constrained p q.2 ∘ E q.1) digits
  have sum : (span_of_finset_pairwise Finset.univ fun α => digit_weighted_sum D n (δ α) (E α)) =
      span_of_finset_pairwise Finset.univ fun q : σ × Fin n => D.filter_set_def (δ q.1 q.2) (tensor_decomposition_constrained p q.2 ∘ E q.1) := by
    rw [flat.finset_sum_fubini fun q => mem _ q (hδ _ _)]
    exact finset_sum_congr_modular_pair_constructions fun α _ => flat.finset_range_eq_fin_univ fun i hi => mem _ (α, ⟨i, hi⟩) (hδ α i)
  rw [sum] at Z_satisfies_relation
  rw [sub_equiv_mapped_inductive, Z_satisfies_relation.pushforward_measure.1, Z_satisfies_relation.pushforward_measure.2.1]
  exact measurable_sum_of_distributed_terms D (by have := S.prime_bound_2; omega) digits (fun q => δ q.1 q.2) fun q => hδ _ _

theorem property_row_ops_weighted_comb (hγ : approximation_transfer_3 p γ) (le : ∀ μ, γ μ ≤ lam) :
    measure_minkowski_constructions.minkowski_functional_axioms (S.truncation_defect γ n) (inner_product_module_map_teichmuller p γ γ) (integral_single p γ) lam where
  add E a b hE := S.sum_superadditive hγ hE a b
  smul E t a _ := S.transform_smul_linear γ E t a
  gram E a b hE := S.distance_to_expansion hγ hγ hE a b
  sub E i a hE ha := S.embedding_invariance_weighted_sum_generators hγ hE i ha
  r_equivariance_under_sl2z E a g hE := by
    rw [weighted_sum_decomposes_per_alpha, weighted_sum_decomposes_per_alpha, smul_finite_sum]
    refine finset_sum_congr_modular_pair_constructions fun α _ => ?_
    exact (S.convolution_equivariance_weighted_sum_generators hγ _).eqv g _ ((indep_pi_iff.1 hE).1 α)
  rel_update E a α β u χ e hu hE ha := S.unit_coefficient_update_invariance hγ hE a e hu.unit χ ha
  indep_zmod_bound E Z f a hE ind ha := by
    have eqv := (S.convolution_equivariance_weighted_sum_generators hγ fun j => a ((), j)).eqv
    have bound := (S.spherical_average_bound_by_scaled_measure hγ le fun j => a ((), j)).le_scalar_monotone_probabilistic_independence_bounds_3 eqv (mul_le_of_le_one_right' ha)
    rw [unit_index_simplification, unit_index_simplification]
    exact le_implies_shift_invariance eqv bound hE ind f
  mod E E' a hE h_k_exists_2 := by
    have h := valuation_ordering_property (S.convolution_equivariance_weighted_sum_generators hγ fun j => a ((), j)).eqv
      (phi_app_le_iff.1 (S.spherical_average_bound_by_scaled_measure hγ le fun j => a ((), j))) hE h_k_exists_2
    rw [unit_index_simplification, unit_index_simplification]
    simpa using h
  indep_measure_bound_2 E Z a hE ind := by
    have hx := S.cone_of_convolution hγ hE fun j => a ((), j)
    have cone := (S.cone_nonempty_and_members_in_E hE).2
    have h := pythagorean_indep_families ind (cone _ hx).1 (loc_implies_of_construction hE.1) (cone _ (hx.box (S.top_in_D E))).1
      (cone _ hx).2
      (W_Z_satisfies_predicate hE.1) (fixed_set_of_cocycle_nonempty_closed Z).1.zero (W_Z_satisfies_predicate ind.2.1)
    rw [measure_minkowski_constructions.approximation_step_frobenius_approximation_convergence, one_smul, unit_index_simplification, ← S.convolution_support_identity hγ hE]
    simp [← (indep_pair_map_add_and_orthogonal ind).1] at h
    exact h.2.1
  relation_implies_domain_membership _ _ _ _ := admissible_structure_entropy_decomposition_determinant.IsDense.dense (W := W) Unit ▸ Set.mem_univ _
  prod E Z a b y y' hE ind hy hy' := by
    obtain ⟨le_add_dup, fa⟩ := S.nonneg_and_bounded hγ hE a
    obtain ⟨nb, fb⟩ := S.nonneg_and_bounded hγ hE b
    have modified_derivative_sequence := S.sum_superadditive hγ hE a b ▸ (S.nonneg_and_bounded hγ hE (a + b)).1
    exact (pythagorean_indep_families ind le_add_dup nb modified_derivative_sequence fa fb hy.2 hy'.2).1
  mean E a hE := (S.nonneg_and_bounded hγ hE a).1.step_mean
  tail E a A hE := by
    obtain ⟨int, bound⟩ := (S.has_property_weighted_sum_generators hγ hE a).lift_pair_integrality 2
    refine (measure_minkowski_constructions.row_ops_weighted_comb.scaled_dist_sq_le_moment _ A int).trans (bound.trans_eq ?_)
    norm_num [Nat.doubleFactorial]

theorem cone_generated_by_G (hγ : approximation_transfer_3 p γ) (hE : uniform_random_variable fun ω α => E α ω) {x : W.M.F}
    (hx : Cone {y | ∃ α j, j ≤ n ∧ y = S.G γ n j (E α)} x) : ∃ a, x = S.truncation_defect γ n E a := by
  have zero : S.truncation_defect γ n E 0 = 0 := by simpa using S.transform_smul_linear γ E 0 0
  induction hx with
  | gen h =>
    obtain ⟨α, j, hj, rfl⟩ := h
    rcases j with _ | k
    · exact ⟨0, by rw [S.G_at_zero_vanishes hγ ((indep_pi_iff.1 hE).1 α), zero]⟩
    · exact ⟨Pi.single (α, ⟨k, hj⟩) 1, (S.single_eq_G hγ hE α ⟨k, hj⟩).symm⟩
  | zero => exact ⟨0, zero.symm⟩
  | box _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, (S.sum_superadditive hγ hE a b).symm⟩
  | smul c _ hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨c • a, (S.transform_smul_linear γ E c a).symm⟩

omit [Fintype σ] in
private theorem bilinear_form_bound_weighted_sum_generators {κ : ℝ} (hκ : 0 ≤ κ) (x y : σ × Fin n) :
    measure_minkowski_constructions.cross_sum_p_adic σ n κ x y ≤ n * κ := by
  have := x.2.isLt
  unfold measure_minkowski_constructions.cross_sum_p_adic
  split_ifs
  · exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show min (x.2 : ℕ) y.2 + 1 ≤ n by omega)) hκ
  · positivity

theorem distance_bound_weighted_sum_generators (hγ : approximation_transfer_3 p γ) (hγ' : approximation_transfer_3 p γ') (hE : uniform_random_variable fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    dist (S.truncation_defect γ n E a) (S.truncation_defect γ' n E a) ^ 2 ≤ n * (∑ q, (a q : ℝ)) ^ 2 * l2_distance_squared p γ γ' := by
  have hd : 0 ≤ l2_distance_squared p γ γ' := MeasureTheory.integral_nonneg fun μ => sq_nonneg _
  have key : ∀ x y, measure_minkowski_constructions.cross_sum_p_adic σ n (l2_distance_squared p γ γ') x y = measure_minkowski_constructions.cross_sum_p_adic σ n (inner_product_module_map_teichmuller p γ γ) x y +
      measure_minkowski_constructions.cross_sum_p_adic σ n (inner_product_module_map_teichmuller p γ' γ') x y - 2 * measure_minkowski_constructions.cross_sum_p_adic σ n (inner_product_module_map_teichmuller p γ γ') x y := by
    intro x y
    rw [distance_identity_module_map_teichmuller hγ.1 hγ'.1]
    unfold measure_minkowski_constructions.cross_sum_p_adic
    split_ifs <;> ring
  rw [dist_sq_expansion_normed_cone_structure, ← norm_sq_eq_sq_norm, ← norm_sq_eq_sq_norm, S.distance_to_expansion hγ hγ hE, S.distance_to_expansion hγ' hγ' hE,
    S.distance_to_expansion hγ hγ' hE, sq, Finset.sum_mul_sum]
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (bilinear_form_bound_weighted_sum_generators hd x y) (a x).coe_nonneg)
    (a y).coe_nonneg
  rw [key] at h
  linarith

private theorem comb_decomposition_weighted_sum_generators_3 {η : ℝ} {Λ : Finset ℝ} (hΛ : ∀ l ∈ Λ, shift_join η l ⊆ open_interval_one_to_p p) (𝒥 : combinatorial_structure_probabilistic_independence_bounds_3 W n η Λ)
    (h : ∀ (l : Λ) (j : Fin n) E, uniform_random_variable E → 𝒥.comb (fun _ : Unit => E)
      (fun q => open Classical in if q.2 = (l, j) then 1 else 0) = S.G (interval_indicator_probabilistic_independence_bounds_3 η l) n (j + 1) E)
    (hE : uniform_random_variable fun ω α => E α ω) (w : σ × Λ × Fin n → ℝ≥0) :
    𝒥.comb E w = span_of_finset_pairwise Finset.univ fun q => w q • S.G (interval_indicator_probabilistic_independence_bounds_3 η q.2.1) n (q.2.2 + 1) (E q.1) := by
  obtain ⟨unit_interval_measure, -⟩ := indep_pi_iff.1 hE
  obtain ⟨ℒ, flat, mem, -⟩ := S.existence_orthogonal_cone_family hE
  have hG : ∀ q : σ × Λ × Fin n, w q • S.G (interval_indicator_probabilistic_independence_bounds_3 η q.2.1) n (q.2.2 + 1) (E q.1) ∈ ℒ := fun q =>
    mem q.1 _ (.smul _ (S.g_output_in_cone (property_of_transformed_function (hΛ _ q.2.1.2)) q.2.2.2 _))
  have one : ∀ q : σ × Λ × Fin n,
      𝒥.comb E (Pi.single q 1) = S.G (interval_indicator_probabilistic_independence_bounds_3 η q.2.1) n (q.2.2 + 1) (E q.1) := by
    intro q
    rw [𝒥.sub E ⟨fun _ : Unit => q.1, fun _ _ _ => rfl⟩ _ hE fun r hr => ?_]
    · convert h q.2.1 q.2.2 (E q.1) (unit_interval_measure q.1) using 2
      all_goals first
        | rfl
        | funext r
          simp only [Pi.single_apply, Prod.ext_iff]
          exact if_congr ⟨And.right, fun h => ⟨rfl, h⟩⟩ rfl rfl
    · have : r.1 ≠ q.1 := fun e => hr ⟨(), e.symm⟩
      simp [Prod.ext_iff, this]
  have part : ∀ s : Finset (σ × Λ × Fin n), 𝒥.comb E (∑ q ∈ s, w q • Pi.single q 1) =
      span_of_finset_pairwise s fun q => w q • S.G (interval_indicator_probabilistic_independence_bounds_3 η q.2.1) n (q.2.2 + 1) (E q.1) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using 𝒥.transform_smul_linear E 0 0 hE
    | insert q s hq ih =>
      rw [Finset.sum_insert hq, 𝒥.sum_superadditive E _ _ hE, 𝒥.transform_smul_linear E _ _ hE, one, ih,
        independent_sum_insert flat hq fun r _ => hG r]
  rw [← part]
  congr 1
  funext r
  simp [Finset.sum_apply, Pi.single_apply]

theorem comb_equals {η : ℝ} {Λ : Finset ℝ} (hΛ : ∀ l ∈ Λ, shift_join η l ⊆ open_interval_one_to_p p) (𝒥 : combinatorial_structure_probabilistic_independence_bounds_3 W n η Λ)
    (h : ∀ (l : Λ) (j : Fin n) E, uniform_random_variable E → 𝒥.comb (fun _ : Unit => E)
      (fun q => open Classical in if q.2 = (l, j) then 1 else 0) = S.G (interval_indicator_probabilistic_independence_bounds_3 η l) n (j + 1) E)
    (hE : uniform_random_variable fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    measure_minkowski_constructions.pairing_map 𝒥 E a = S.truncation_defect (∑ l ∈ Λ, (lo η l).toNNReal • interval_indicator_probabilistic_independence_bounds_3 η l) n E a := by
  obtain ⟨unit_interval_measure, -⟩ := indep_pi_iff.1 hE
  obtain ⟨ℒ, flat, mem, -⟩ := S.existence_orthogonal_cone_family hE
  have m : ∀ α (l : Λ) (j : Fin n) (c : ℝ≥0), c • S.G (interval_indicator_probabilistic_independence_bounds_3 η l) n (j + 1) (E α) ∈ ℒ :=
    fun α l j c => mem α _ (.smul c (S.g_output_in_cone (property_of_transformed_function (hΛ _ l.2)) j.2 _))
  have steps : ∀ α (j : Fin n), S.G (∑ l : Λ, (lo η l).toNNReal • interval_indicator_probabilistic_independence_bounds_3 η l) n (j + 1) (E α) =
      span_of_finset_pairwise Finset.univ fun l : Λ => (lo η l).toNNReal • S.G (interval_indicator_probabilistic_independence_bounds_3 η l) n (j + 1) (E α) := by
    intro α j
    rw [S.g_finite_additivity (fun l _ => (property_of_transformed_function (hΛ _ l.2)).smul _) j.2 (unit_interval_measure α)]
    exact finset_sum_congr_modular_pair_constructions fun l _ => S.g_homogeneous_in_gamma (property_of_transformed_function (hΛ _ l.2)) _ j.2 (unit_interval_measure α)
  rw [← Finset.sum_coe_sort Λ, measure_minkowski_constructions.pairing_map, S.comb_decomposition_weighted_sum_generators_3 hΛ 𝒥 h hE, weighted_sum_decomposes_per_alpha,
    flat.finset_sum_fubini fun q => m _ _ _ _]
  refine finset_sum_congr_modular_pair_constructions fun α _ => ?_
  rw [flat.finset_sum_fubini fun q => m _ _ _ _, span_single, flat.sum_commute fun l _ j _ => m _ _ _ _]
  refine finset_sum_congr_modular_pair_constructions fun j _ => ?_
  rw [steps, scalar_mul_sum_commutes]
  exact finset_sum_congr_modular_pair_constructions fun l _ => mul_smul _ _ _

end zeta_measure_structure
end entropy_decomposition_determinant.module_map_teichmuller
