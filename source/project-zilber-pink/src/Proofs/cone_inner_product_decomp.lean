module
public import Proofs.gauss_lemma_divisibility
import Proofs.independence_factorization_2
import Proofs.stochastic_independence
import Proofs.power_map_measurable_approx

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.low_degree_basis_decomposition
open normed_smul_metric_space probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W} {γ γ' : ℝ → ℝ≥0}

theorem inverse_error_bounded (h : polynomial_function_family p γ) : ∃ lam : ℝ≥0, ∀ μ, γ μ ≤ lam := by
  obtain ⟨lam, is_homogeneous_2⟩ := h.1.bounded_probabilistic_independence_bounds
  refine ⟨lam, fun μ => ?_⟩
  by_cases hμ : μ ∈ support_interval p
  · exact is_homogeneous_2 μ ⟨by linarith [hμ.1], hμ.2.trans_le (half_le_self (by positivity))⟩
  · simp [h.2 μ hμ]

theorem cone_property_preserved_under_finset_sum {Γ Δ σ : Type} [Fintype Γ] [AddCommGroup Γ] {x : (saturation_set → Γ) → W.M.F}
    {Z : saturation_set → Δ} {y : W.M.F} {s : Finset σ} {f : σ → Δ → Γ}
    (h : ∀ l ∈ s, approx_shift_invariance 0 x Z (f l) y) : approx_shift_invariance 0 x Z (fun z => ∑ l ∈ s, f l z) y := by
  classical
  induction s using Finset.induction_on with
  | empty => intro E _ _; simp
  | insert a s ha ih =>
    intro E hE hi
    obtain ⟨h_k_exists_3, hi'⟩ := renaming_stabilizer_and_projections.shift hE hi (f a)
    simp only [Finset.sum_insert ha, ← add_assoc]
    rw [dist_le_zero.1 (ih (fun l hl => h l (Finset.mem_insert_of_mem hl)) _ h_k_exists_3 hi'),
      dist_le_zero.1 (h a (Finset.mem_insert_self a s) E hE hi), dist_self]

variable (S : zeta_measure_structure D) [W.IsDense] {n i : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
  {Z : σ → saturation_set → ZMod (p ^ n)} {j j' : σ → ℕ}

omit [W.IsDense] in
theorem g_output_in_cone (hγ : polynomial_function_family p γ) (hi : i ≤ n) (E : saturation_set → ZMod (p ^ n)) :
    Cone (S.def_dense_subspace_set n E) (S.G γ n i E) := .gen (Or.inl ⟨γ, i, hγ, hi, rfl⟩)
omit [W.IsDense] in
theorem cone_from_full_span (E : saturation_set → ZMod (p ^ n)) : Cone (S.def_dense_subspace_set n E) (gamma_condition W E) := .gen (Or.inr (Or.inr rfl))

variable (one_point_weighted_sum_probabilistic_independence_bounds : proper_analytic_action_data fun ω l => Z l ω)
include one_point_weighted_sum_probabilistic_independence_bounds

theorem inner_product_sum_decomposition_low_degree_basis_decomposition_3 {x y : σ → W.M.F} (hx : ∀ l, Cone (S.def_dense_subspace_set n (Z l)) (x l))
    (hy : ∀ l, Cone (S.def_dense_subspace_set n (Z l)) (y l)) :
    fin_sum_inclusion (span_of_finset_pairwise Finset.univ x) (span_of_finset_pairwise Finset.univ y) = ∑ l, fin_sum_inclusion (x l) (y l) := by
  obtain ⟨K, hK, mem, -, multidim_character_sum⟩ := S.existence_orthogonal_cone_family one_point_weighted_sum_probabilistic_independence_bounds
  rw [hK.pairing_of_sums_expansion (fun l _ => mem l _ (hx l)) fun l _ => mem l _ (hy l)]
  exact Finset.sum_congr rfl fun l _ =>
    Finset.sum_eq_single l (fun k _ hk => multidim_character_sum l k _ _ (Ne.symm hk) (hx l) (hy k)) (by simp)

theorem inner_product_gamma_cone_formula (hγ : polynomial_function_family p γ) (hγ' : polynomial_function_family p γ') (hj : ∀ l, j l ≤ n) (hj' : ∀ l, j' l ≤ n) :
    fin_sum_inclusion (span_of_finset_pairwise Finset.univ fun l => S.G γ n (j l) (Z l))
                       (span_of_finset_pairwise Finset.univ fun l => S.G γ' n (j' l) (Z l)) =
      inner_product_module_map_teichmuller p γ γ' * ∑ l, ((min (j l) (j' l) : ℕ) : ℝ) := by
  rw [inner_product_sum_decomposition_low_degree_basis_decomposition_3 S one_point_weighted_sum_probabilistic_independence_bounds (fun l => g_output_in_cone S hγ (hj l) _) (fun l => g_output_in_cone S hγ' (hj' l) _),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by
    rw [S.gram γ γ' n _ _ _ hγ hγ' (hj l) (hj' l) ((indep_pi_iff.1 one_point_weighted_sum_probabilistic_independence_bounds).1 l), mul_comm]

theorem inner_product_span_cone_formula (hγ : polynomial_function_family p γ) (hj : ∀ l, j l ≤ n) :
    fin_sum_inclusion (gamma_condition W fun ω l => Z l ω) (span_of_finset_pairwise Finset.univ fun l => S.G γ n (j l) (Z l)) =
      integral_single p γ * ∑ l, (j l : ℝ) := by
  rw [indep_conditional_expectation_factorization one_point_weighted_sum_probabilistic_independence_bounds Finset.univ (by simp [funext_iff]),
    inner_product_sum_decomposition_low_degree_basis_decomposition_3 S one_point_weighted_sum_probabilistic_independence_bounds (fun l => cone_from_full_span S _) (fun l => g_output_in_cone S hγ (hj l) _), Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by
    rw [S.inner_product_top_with_g_formula hγ (hj l) ((indep_pi_iff.1 one_point_weighted_sum_probabilistic_independence_bounds).1 l), mul_comm]

theorem cone_sum_nonneg_and_bounded_conclusion (hγ : polynomial_function_family p γ) (hj : ∀ l, j l ≤ n) :
    is_nonpositive_on_special_set (span_of_finset_pairwise Finset.univ fun l => S.G γ n (j l) (Z l)) ∧
      stabilizer_of_coloring (fun ω l => Z l ω) (span_of_finset_pairwise Finset.univ fun l => S.G γ n (j l) (Z l)) := by
  obtain ⟨K, hK, mem, hN, -⟩ := S.existence_orthogonal_cone_family one_point_weighted_sum_probabilistic_independence_bounds
  exact hN _ (hK.finsum_mem_cone fun l _ => mem l _ (g_output_in_cone S hγ (hj l) _))

theorem cone_sum_reindex_embedding (hγ : polynomial_function_family p γ) (hj : ∀ l, j l ≤ n) {τ : Type} [Fintype τ] (e : τ ↪ σ)
    (h0 : ∀ l ∉ Set.range e, j l = 0) : (span_of_finset_pairwise Finset.univ fun l => S.G γ n (j l) (Z l)) =
      span_of_finset_pairwise Finset.univ fun k => S.G γ n (j (e k)) (Z (e k)) := by
  obtain ⟨K, hK, mem, -, -⟩ := S.existence_orthogonal_cone_family one_point_weighted_sum_probabilistic_independence_bounds
  exact hK.finset_sum_embedding e (fun l => mem l _ (g_output_in_cone S hγ (hj l) _)) fun l hl => by
    rw [h0 l hl, S.G_at_zero_vanishes hγ ((indep_pi_iff.1 one_point_weighted_sum_probabilistic_independence_bounds).1 l)]

theorem cone_divisibility_implies_bound (hγ : polynomial_function_family p γ) (hj : ∀ l, j l ≤ n) (hi : i ≤ n) (l : σ) {c : ZMod (p ^ n)}
    (hc : (p : ZMod (p ^ n)) ^ (i - j l) ∣ c) : approx_shift_invariance 0 (S.G γ n i) (fun ω l => Z l ω)
      (fun z => c * z l) (span_of_finset_pairwise Finset.univ fun k => S.G γ n (j k) (Z k)) := by
  obtain ⟨χ, rfl⟩ := hc
  have hu := (indep_pi_iff.1 one_point_weighted_sum_probabilistic_independence_bounds).1
  obtain ⟨K, hK, mem, hN, -⟩ := S.existence_orthogonal_cone_family one_point_weighted_sum_probabilistic_independence_bounds
  have hs := fun k => mem k _ (g_output_in_cone S hγ (hj k) _)
  have of : measurable_wrt (Z l) fun ω l => Z l ω := fun _ _ h => congrFun h l
  rw [← Finset.insert_erase (Finset.mem_univ l),
    weighted_avg_insert_decompose hK (Finset.notMem_erase l _) fun k _ => hs k]
  refine approx_shift_invariance.box (S.G_satisfies_property hγ hi) (((S.G_satisfies_property hγ (hj l)).eqv.span_implies (hu l)).mono of)
    (hN _ (hK.finsum_mem_cone fun k _ => hs k)).2 fun E hE hi' => ?_
  dsimp only
  rw [S.gauss_lemma_divisibility_general hγ hi (hj l) (by omega : i ≤ j l + (i - j l)) χ E (Z l)
    (indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hE, hu l, hi'.mono (renaming_stabilizer_and_projections.Z_independent_of_itself E) of⟩), dist_self]

theorem scaled_cone_lower_bound (hγ : polynomial_function_family p γ) (hj : ∀ l, j l ≤ n) (hi : i ≤ n) {c : σ → ZMod (p ^ n)}
    (hc : ∀ l, (p : ZMod (p ^ n)) ^ (i - j l) ∣ c l) (hA : proper_analytic_action_data fun ω => ∑ l, c l * Z l ω) :
    i * inner_product_module_map_teichmuller p γ γ ≤ fin_sum_inclusion (S.G γ n i fun ω => ∑ l, c l * Z l ω)
      (span_of_finset_pairwise Finset.univ fun l => S.G γ n (j l) (Z l)) := by
  obtain ⟨lam, is_homogeneous_2⟩ := inverse_error_bounded hγ
  have h := quadratic_bound_via_local_section (S.G_satisfies_property hγ hi) (S.g_bounded_by_scaled_W hγ is_homogeneous_2 hi) one_point_weighted_sum_probabilistic_independence_bounds.1
    (f := fun z => ∑ l, c l * z l) hA (cone_sum_nonneg_and_bounded_conclusion S one_point_weighted_sum_probabilistic_independence_bounds hγ hj).2
    (cone_property_preserved_under_finset_sum fun l _ => cone_divisibility_implies_bound S one_point_weighted_sum_probabilistic_independence_bounds hγ hj hi l (hc l))
  have sq := S.gram γ γ n i i _ hγ hγ hi hi hA
  rw [min_self, norm_sq_eq_sq_norm] at sq
  rw [zero_mul, sub_zero] at h
  rw [← sq]
  exact h

end entropy_decomposition_determinant.module_map_teichmuller.low_degree_basis_decomposition
