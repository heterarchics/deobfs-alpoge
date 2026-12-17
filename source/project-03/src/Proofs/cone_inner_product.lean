module
public import Proofs.gauss_lemma_divisibility
import Proofs.automorphic_data_surjectivity
import Proofs.measurable_independence
import Proofs.measurable_bounded_power_map_properties

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.low_degree_basis_decomposition
open normed_smul_metric_space probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W} {γ γ' : ℝ → ℝ≥0}

theorem uniform_bound_exists_multivariable_power_series_bounds (h : approximation_transfer_3 p γ) : ∃ lam : ℝ≥0, ∀ μ, γ μ ≤ lam := by
  obtain ⟨lam, is_homogeneous_3⟩ := h.1.bounded_by_exists_sup
  refine ⟨lam, fun μ => ?_⟩
  by_cases hμ : μ ∈ support_interval p
  · have pos : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    exact is_homogeneous_3 μ ⟨by linarith [hμ.1], by linarith [hμ.2, hμ.1]⟩
  · exact (h.2 μ hμ).trans_le zero_le

theorem cone_sum_preservation {Γ Δ σ : Type} [Fintype Γ] [AddCommGroup Γ] {x : (product_finite_type → Γ) → W.M.F} {Z : product_finite_type → Δ} {y : W.M.F}
    {s : Finset σ} {f : σ → Δ → Γ} (h : ∀ l ∈ s, approximate_independence_bound 0 x Z (f l) y) :
    approximate_independence_bound 0 x Z (fun z => ∑ l ∈ s, f l z) y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun E _ _ => by simp
  | insert a s ha ih =>
    intro E hE ind
    obtain ⟨h_k_exists_2, iterated_covering_nonvanishing⟩ := renaming_stabilizer_and_projections.shift hE ind fun z => ∑ l ∈ s, f l z
    have first := dist_le_zero.1 (ih (fun l hl => h l (Finset.mem_insert_of_mem hl)) E hE ind)
    have second := dist_le_zero.1 (h a (Finset.mem_insert_self a s) _ h_k_exists_2 iterated_covering_nonvanishing)
    simp only [Finset.sum_insert ha, add_comm (f a _), ← add_assoc]
    rw [second, first, dist_self]

variable (S : zeta_function_structure D) [W.IsDense] {n i : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → product_finite_type → ZMod (p ^ n)}
  {j j' : σ → ℕ}

omit [W.IsDense] in
theorem g_in_cone (hγ : approximation_transfer_3 p γ) (hi : i ≤ n) (E : product_finite_type → ZMod (p ^ n)) : Cone (S.coeff_invert_map n E) (S.G γ n i E) :=
  .gen (.inl ⟨γ, i, hγ, hi, rfl⟩)
omit [W.IsDense] in
theorem cone_of_full_element (E : product_finite_type → ZMod (p ^ n)) : Cone (S.coeff_invert_map n E) (kernel_quotient_path_construction W E) := .gen (.inr (.inr rfl))

variable (morphism_evaluation_at_points : uniform_random_variable fun ω l => Z l ω)
include morphism_evaluation_at_points

theorem inner_product_sum_decomposition_low_degree_basis_decomposition_2 {x y : σ → W.M.F} (hx : ∀ l, Cone (S.coeff_invert_map n (Z l)) (x l)) (hy : ∀ l, Cone (S.coeff_invert_map n (Z l)) (y l)) :
    inner_product_form (box_finset_sum Finset.univ x) (box_finset_sum Finset.univ y) = ∑ l, inner_product_form (x l) (y l) := by
  obtain ⟨ℒ, flat, mem, -, greedy_orthogonal_outside⟩ := S.cone_separation_existence morphism_evaluation_at_points
  rw [flat.inner_product_of_sums (fun l _ => mem l _ (hx l)) fun l _ => mem l _ (hy l)]
  exact Finset.sum_congr rfl fun l _ =>
    Finset.sum_eq_single l (fun k _ e => greedy_orthogonal_outside l k _ _ e.symm (hx l) (hy k)) (by simp)

theorem gamut_inner_product_formula (hγ : approximation_transfer_3 p γ) (hγ' : approximation_transfer_3 p γ') (hj : ∀ l, j l ≤ n) (hj' : ∀ l, j' l ≤ n) :
    inner_product_form (box_finset_sum Finset.univ fun l => S.G γ n (j l) (Z l)) (box_finset_sum Finset.univ fun l => S.G γ' n (j' l) (Z l)) =
      inner_product_module_map_teichmuller p γ γ' * ∑ l, ((min (j l) (j' l) : ℕ) : ℝ) := by
  rw [inner_product_sum_decomposition_low_degree_basis_decomposition_2 S morphism_evaluation_at_points (fun l => g_in_cone S hγ (hj l) _) fun l => g_in_cone S hγ' (hj' l) _, mul_comm, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ => S.gram _ _ _ _ _ _ hγ hγ' (hj l) (hj' l) ((indep_pi_family_iff.1 morphism_evaluation_at_points).1 l)

theorem gamut_vs_full_inner_product (hγ : approximation_transfer_3 p γ) (hj : ∀ l, j l ≤ n) :
    inner_product_form (kernel_quotient_path_construction W fun ω l => Z l ω) (box_finset_sum Finset.univ fun l => S.G γ n (j l) (Z l)) = integral_single p γ * ∑ l, (j l : ℝ) := by
  rw [conditional_expectation_factorization morphism_evaluation_at_points Finset.univ fun _ _ => by simp [funext_iff],
    inner_product_sum_decomposition_low_degree_basis_decomposition_2 S morphism_evaluation_at_points (fun l => cone_of_full_element S _) fun l => g_in_cone S hγ (hj l) _, mul_comm, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ => S.S_G_dense_approximation_value hγ (hj l) ((indep_pi_family_iff.1 morphism_evaluation_at_points).1 l)

theorem gamut_sum_cone_and_norm (hγ : approximation_transfer_3 p γ) (hj : ∀ l, j l ≤ n) : is_nonpositive_on_special_set (box_finset_sum Finset.univ fun l => S.G γ n (j l) (Z l)) ∧
    stabilizer_of_fixed_point (fun ω l => Z l ω) (box_finset_sum Finset.univ fun l => S.G γ n (j l) (Z l)) :=
  let ⟨_, flat, mem, hN, _⟩ := S.cone_separation_existence morphism_evaluation_at_points
  hN _ (flat.finsum_mem_cone fun l _ => mem l _ (g_in_cone S hγ (hj l) _))

theorem gamut_sum_reindex_embedding (hγ : approximation_transfer_3 p γ) (hj : ∀ l, j l ≤ n) {τ : Type} [Fintype τ] (e : τ ↪ σ)
    (h0 : ∀ l ∉ Set.range e, j l = 0) : (box_finset_sum Finset.univ fun l => S.G γ n (j l) (Z l)) =
      box_finset_sum Finset.univ fun k => S.G γ n (j (e k)) (Z (e k)) :=
  let ⟨_, flat, mem, _⟩ := S.cone_separation_existence morphism_evaluation_at_points
  flat.finsum_equiv_comp e (fun l => mem l _ (g_in_cone S hγ (hj l) _)) fun l hl => by
    rw [h0 l hl, S.S_G_at_zero_is_zero hγ ((indep_pi_family_iff.1 morphism_evaluation_at_points).1 l)]

theorem cone_divisibility_condition (hγ : approximation_transfer_3 p γ) (hj : ∀ l, j l ≤ n) (hi : i ≤ n) (l : σ) {c : ZMod (p ^ n)}
    (hc : (p : ZMod (p ^ n)) ^ (i - j l) ∣ c) : approximate_independence_bound 0 (S.G γ n i) (fun ω l => Z l ω) (fun z => c * z l)
      (box_finset_sum Finset.univ fun k => S.G γ n (j k) (Z k)) := by
  obtain ⟨ℒ, flat, mem, hN, -⟩ := S.cone_separation_existence morphism_evaluation_at_points
  have mem' : ∀ k, S.G γ n (j k) (Z k) ∈ ℒ := fun k => mem k _ (g_in_cone S hγ (hj k) _)
  obtain ⟨χ, rfl⟩ := hc
  rw [← Finset.insert_erase (Finset.mem_univ l), finset_barycenter_insert flat (Finset.notMem_erase l _) fun k _ => mem' k]
  refine approximate_independence_bound.box (S.S_G_is hγ hi) (hN _ (mem' l)).2 (hN _ (flat.finsum_mem_cone fun k _ => mem' k)).2
    fun E hE ind => dist_le_zero.2 ?_
  exact S.gauss_lemma_power_times_chi hγ hi (hj l) (by omega) χ E (Z l) (indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨hE, (indep_pi_family_iff.1 morphism_evaluation_at_points).1 l,
    ind.mono (renaming_stabilizer_and_projections.measurable_self E) fun _ _ e => congrFun e l⟩)

theorem gamut_inner_product_lower_bound (hγ : approximation_transfer_3 p γ) (hj : ∀ l, j l ≤ n) (hi : i ≤ n) {c : σ → ZMod (p ^ n)}
    (hc : ∀ l, (p : ZMod (p ^ n)) ^ (i - j l) ∣ c l) (hA : uniform_random_variable fun ω => ∑ l, c l * Z l ω) :
    i * inner_product_module_map_teichmuller p γ γ ≤ inner_product_form (S.G γ n i fun ω => ∑ l, c l * Z l ω) (box_finset_sum Finset.univ fun l => S.G γ n (j l) (Z l)) := by
  obtain ⟨lam, is_homogeneous_3⟩ := uniform_bound_exists_multivariable_power_series_bounds hγ
  have key := le_variance_inequality (S.S_G_is hγ hi) (S.g_bounded_by_lambda_W hγ is_homogeneous_3 hi) morphism_evaluation_at_points.1 (f := fun z => ∑ l, c l * z l) hA
    (gamut_sum_cone_and_norm S morphism_evaluation_at_points hγ hj).2 (cone_sum_preservation fun l _ => cone_divisibility_condition S morphism_evaluation_at_points hγ hj hi l (hc l))
  have norm := S.gram _ _ _ _ _ _ hγ hγ hi hi hA
  rw [min_self, dist_self_eq_norm_sq] at norm
  rw [zero_mul, sub_zero] at key
  exact norm.ge.trans key

end entropy_decomposition_determinant.module_map_teichmuller.low_degree_basis_decomposition
