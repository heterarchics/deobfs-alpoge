module

public import Proofs.tail_sum_induction

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.Loc
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.Loc (iInf_mem_x)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.Loc
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.witt_congruence_pair
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.witt_congruence_pair (identity_2)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.witt_congruence_pair
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space

theorem dense_subspace_product_distance {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} [W.IsDense] {σ : Type} [Fintype σ]
    {Γ : σ → Type} {Z : ∀ α, saturation_set → Γ α} (h : mutually_independent Z) {𝒦 : σ → Set W.M.F}
    (flat : ∀ α, convex_hull_like_set (𝒦 α)) (hN : ∀ α, ∀ x ∈ 𝒦 α, is_nonpositive_on_special_set x ∧ stabilizer_of_coloring (Z α) x) :
    ∃ ℒ : Set W.M.F, convex_hull_like_set ℒ ∧ (∀ α, 𝒦 α ⊆ ℒ) ∧
      (∀ x ∈ ℒ, is_nonpositive_on_special_set x ∧ stabilizer_of_coloring (fun ω α => Z α ω) x) ∧
      ∀ x x' : σ → W.M.F, (∀ α, x α ∈ 𝒦 α) → (∀ α, x' α ∈ 𝒦 α) →
        fin_sum_inclusion (span_of_finset_pairwise Finset.univ x) (span_of_finset_pairwise Finset.univ x') = ∑ α, fin_sum_inclusion (x α) (x' α) := by
  classical
  obtain ⟨Z', -, ind⟩ := integer_module_rank_bound Unit (Loc.iInf_mem_x h.1)
  have z₀ : stabilizer_of_coloring Z' (0 : W.M.F) := (fixed_set_of_cocycle_nonempty_closed Z').1.zero
  have P := fun {x x' : σ → W.M.F} (hx : ∀ α, x α ∈ 𝒦 α) (hx' : ∀ α, x' α ∈ 𝒦 α) =>
    full_fold_box_metric_identities h ind.symm (fun α => (flat α).cone_mem_cone) hN hx hx' z₀ z₀
  simp only [op_zero_right, inner_zero_right_normed_cone_structure_3, add_zero] at P
  refine ⟨{y | ∃ x : σ → W.M.F, (∀ α, x α ∈ 𝒦 α) ∧ y = span_of_finset_pairwise Finset.univ x},
    ⟨⟨fun _ => 0, fun α => (flat α).zero, (finset_sum_eq_zero_of_all_zero fun _ _ => rfl).symm⟩, ?_, ?_, ?_⟩,
    fun α x hx => ?_, ?_, fun x x' hx hx' => (P hx hx').2.2.1⟩
  · rintro c _ ⟨x, hx, rfl⟩
    exact ⟨_, fun α => (flat α).smul c _ (hx α), scalar_mul_diameter c _ x⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    exact ⟨_, fun α => (flat α).box _ (hx α) _ (hx' α), (P hx hx').2.2.2⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ _ ⟨z, hz, rfl⟩
    rw [(P hx hx').2.2.2, (P hz fun α => (flat α).box _ (hx α) _ (hx' α)).2.2.1, (P hz hx).2.2.1,
      (P hz hx').2.2.1, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => (flat α).add _ (hx α) _ (hx' α) _ (hz α)
  · refine ⟨fun β => if β = α then x else 0, fun β => ?_, ?_⟩
    · beta_reduce
      split_ifs with e
      exacts [e ▸ hx, (flat β).zero]
    · exact (((flat α).finprod_single (Finset.mem_univ α) (by simpa using hx)
        fun β _ e => if_neg e).trans (if_pos rfl)).symm
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨(P hx hx).1, (fixed_set_of_cocycle_nonempty_closed _).1.span_of_finset_pairwise fun α _ => (hN α _ (hx α)).2.mono fun _ _ e =>
      congrFun e α⟩
namespace cone_pairing_decomposition
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
  (T : ∀ l : Λ, algebraic_cocycle_data D n η l) {σ : Type} [Fintype σ]

def multiset_product_of_family (E : σ → saturation_set → ZMod (p ^ n)) (a : σ × Λ × Fin n → ℝ≥0) : W.M.F :=
  span_of_finset_pairwise Finset.univ fun α => weighted_sum_from_family T (fun q => a (α, q)) (E α)

theorem unit_index_simplification (E : saturation_set → ZMod (p ^ n)) (a : Unit × Λ × Fin n → ℝ≥0) :
    multiset_product_of_family T (fun _ : Unit => E) a = weighted_sum_from_family T (fun q => a ((), q)) E := by
  simp [multiset_product_of_family, span_of_finset_pairwise, Finset.univ_unique]
variable [DecidableEq σ] [W.IsDense] (h : valid_partition_condition_cone_pairing_decomposition p η Λ) {E : σ → saturation_set → ZMod (p ^ n)}
  (hE : proper_analytic_action_data fun ω α => E α ω)
include h hE

theorem product_distance_decomposition_existence : ∃ ℒ : Set W.M.F, convex_hull_like_set ℒ ∧ (∀ α a, weighted_sum_from_family T a (E α) ∈ ℒ) ∧
    (∀ x ∈ ℒ, is_nonpositive_on_special_set x ∧ stabilizer_of_coloring (fun ω α => E α ω) x) ∧
    ∀ a b, fin_sum_inclusion (multiset_product_of_family T E a) (multiset_product_of_family T E b) = ∑ α, fin_sum_inclusion (weighted_sum_from_family T (fun q => a (α, q)) (E α))
      (weighted_sum_from_family T (fun q => b (α, q)) (E α)) := by
  have hU := (indep_pi_iff.1 hE).1
  obtain ⟨ℒ, fl, sub, hN, hip⟩ := dense_subspace_product_distance (indep_pi_iff.1 hE).2
    (fun α => is_cone_pairing_decomposition T (hU α) h) fun α _ hx => membership_conditions (hU α) h hx
  exact ⟨ℒ, fl, fun α a => sub α (weighted_sum_in T (E α) a), hN, fun a b =>
    hip _ _ (fun α => weighted_sum_in T (E α) _) fun α => weighted_sum_in T (E α) _⟩
theorem additive_homomorphism_cone_pairing_decomposition (a b : σ × Λ × Fin n → ℝ≥0) : multiset_product_of_family T E (a + b) = multiset_product_of_family T E a ⊞₂ multiset_product_of_family T E b := by
  obtain ⟨ℒ, fl, mem, -⟩ := product_distance_decomposition_existence T h hE
  unfold multiset_product_of_family
  rw [← fl.finset_sum_distributes_over_binary_op (fun α _ => mem α _) fun α _ => mem α _]
  exact finite_sum_congruence_scaled_grid_lattice_3 fun α _ => additive_cone_pairing_decomposition T ((indep_pi_iff.1 hE).1 α) h _ _
theorem distance_expansion (a b : σ × Λ × Fin n → ℝ≥0) : fin_sum_inclusion (multiset_product_of_family T E a) (multiset_product_of_family T E b) =
    ∑ α, ∑ l, ∑ j, ∑ j', (a (α, l, j) * b (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * log_ratio_expr η := by
  obtain ⟨-, -, -, -, hip⟩ := product_distance_decomposition_existence T h hE
  rw [hip]
  exact Finset.sum_congr rfl fun α _ => distance_between_elements T ((indep_pi_iff.1 hE).1 α) h _ _
theorem embedding_invariance_cone_pairing_decomposition {τ : Type} [Fintype τ] (i : τ ↪ σ) {a : σ × Λ × Fin n → ℝ≥0}
    (ha : ∀ q, q.1 ∉ Set.range i → a q = 0) :
    multiset_product_of_family T E a = multiset_product_of_family T (E ∘ i) fun q => a (i q.1, q.2) := by
  obtain ⟨ℒ, fl, mem, -⟩ := product_distance_decomposition_existence T h hE
  refine fl.finset_sum_embedding i (fun α => mem α _) fun α hα => ?_
  rw [show (fun q => a (α, q)) = 0 from funext fun q => ha (α, q) hα]
  exact transform_zero_vanishes T (E α)
theorem membership_and_property (a : σ × Λ × Fin n → ℝ≥0) :
    is_nonpositive_on_special_set (multiset_product_of_family T E a) ∧ stabilizer_of_coloring (fun ω α => E α ω) (multiset_product_of_family T E a) := by
  obtain ⟨ℒ, fl, mem, hN, -⟩ := product_distance_decomposition_existence T h hE
  exact hN _ (fl.finsum_mem_cone fun α _ => mem α _)
theorem pairwise_decomposition {α γ : σ} (e : α ≠ γ) (a : σ × Λ × Fin n → ℝ≥0) : multiset_product_of_family T E a =
    (weighted_sum_from_family T (fun q => a (α, q)) (E α) ⊞₂ weighted_sum_from_family T (fun q => a (γ, q)) (E γ)) ⊞₂
      span_of_finset_pairwise ((Finset.univ.erase α).erase γ) fun δ => weighted_sum_from_family T (fun q => a (δ, q)) (E δ) := by
  obtain ⟨ℒ, fl, mem, -⟩ := product_distance_decomposition_existence T h hE
  exact fl.fin2_sum_eq_binary_op e fun δ => mem δ _
omit h [W.IsDense] in
theorem equidistributed_pair_iff {α γ : σ} (e : α ≠ γ) : proper_analytic_action_data (pair_height_add (E α) (E γ)) :=
  conditional_lift_independence.equidistributed_pair_iff hE e
omit h [W.IsDense] in
theorem linear_update_preserves_property {α γ : σ} (e : α ≠ γ) (β : (ZMod (p ^ n))ˣ) (κ : ZMod (p ^ n)) :
    proper_analytic_action_data fun ω δ => Function.update E α (fun ω => β * E α ω + κ * E γ ω) δ ω := by
  let f : (σ → ZMod (p ^ n)) ≃ _ :=
    { toFun := fun c => Function.update c α (β * c α + κ * c γ)
      invFun := fun c => Function.update c α (↑β⁻¹ * (c α - κ * c γ))
      left_inv := fun c => funext fun δ => by
        by_cases hδ : δ = α <;> simp [Function.update_apply, e.symm, hδ]
      right_inv := fun c => funext fun δ => by
        by_cases hδ : δ = α <;> simp [Function.update_apply, e.symm, hδ] }
  convert hE.comp (equiv_is_measurable f) using 1
  funext ω δ
  by_cases hδ : δ = α <;> simp [f, Function.update_apply, hδ]
theorem p_power_update_invariance (a : σ × Λ × Fin n → ℝ≥0) {α γ : σ} (β : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n))
    (i : Fin 2) (e : α ≠ γ)
    (ha : ∀ l m, computable_list_tail (fun q => a (α, q)) l (m + i) ≤ computable_list_tail (fun q => a (γ, q)) l m) :
    multiset_product_of_family T (Function.update E α fun ω => β * E α ω + (p : ZMod (p ^ n)) ^ (i : ℕ) * χ * E γ ω) a =
      multiset_product_of_family T E a := by
  have hp2 : proper_analytic_action_data (pair_height_add (fun ω => β * E α ω) (E γ)) := by
    simpa using independence_add_right (conditional_lift_independence.equidistributed_pair_iff hE e) β 0
  have sh := relation_on T h i χ ha _ _ hp2
  rw [transform_unit_mult_invariant T _ β ((indep_pi_iff.1 hE).1 α)] at sh
  rw [pairwise_decomposition T h (linear_update_preserves_property hE e β _) e, pairwise_decomposition T h hE e, Function.update_self,
    Function.update_of_ne e.symm, sh]
  congr 1
  exact finite_sum_congruence_scaled_grid_lattice_3 fun δ hδ => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hδ))]
theorem pythagorean_product_distance {Δ : Type} {Z : saturation_set → Δ} (ind : Indep (fun ω α => E α ω) Z)
    (a b : σ × Λ × Fin n → ℝ≥0) {y y' : W.M.F} (hy : stabilizer_of_coloring Z y) (hy' : stabilizer_of_coloring Z y') :
    dist (multiset_product_of_family T E a ⊞₂ y) (multiset_product_of_family T E b ⊞₂ y') ^ 2 =
      dist (multiset_product_of_family T E a) (multiset_product_of_family T E b) ^ 2 + dist y y' ^ 2 := by
  have hU := (indep_pi_iff.1 hE).1
  have d := fun {y y' : W.M.F} (hy : stabilizer_of_coloring Z y) (hy' : stabilizer_of_coloring Z y') => (full_fold_box_metric_identities (indep_pi_iff.1 hE).2 ind
    (fun α => (is_cone_pairing_decomposition T (hU α) h).cone_mem_cone) (fun α _ hx => membership_conditions (hU α) h hx)
    (fun α => weighted_sum_in T (E α) fun q => a (α, q)) (fun α => weighted_sum_in T (E α) fun q => b (α, q))
    hy hy').2.1
  have d₀ := d (fixed_set_of_cocycle_nonempty_closed Z).1.zero (fixed_set_of_cocycle_nonempty_closed Z).1.zero
  simp only [op_zero_right, dist_self] at d₀
  unfold multiset_product_of_family
  rw [d hy hy', d₀]
  ring
private theorem existence_of_approximate_decomposition (hp : 3 ≤ p) (a : σ × Λ × Fin n → ℝ≥0) :
    ∃ (Ξ : W.M.F) (γ : σ → ℕ → ℝ → ℝ≥0), (∀ α i, measurable_bdd_above_on_Ico p (γ α i)) ∧
      witt_congruence_pair Ξ (multiset_product_of_family T E a) (span_of_finset_pairwise Finset.univ fun α => digit_weighted_sum D n (γ α) (E α)) := by
  rcases n with _ | m
  ·
    exact ⟨0, 0, fun _ _ => zero_is_valid_exponent, by simp [multiset_product_of_family, weighted_sum_from_family, digit_weighted_sum, span_of_finset_pairwise, witt_congruence_pair.identity_2]⟩
  have hU := (indep_pi_iff.1 hE).1
  have hγ : ∀ α i, measurable_bdd_above_on_Ico p (∑ q : Λ × Fin (m + 1),
      if i ≤ (q.2 : ℕ) then a (α, q) • interval_indicator_probabilistic_independence_bounds_3 η q.1 else 0) := fun α i =>
    summable_preserves_property_p fun q _ => by split_ifs; exacts [(indicator_measure_property η q.1).smul _, zero_is_valid_exponent]
  have one : ∀ α, linear_combination_of_evaluations ((1 : Matrix σ σ _) α) E = E α := fun α =>
    funext fun ω => by simp [linear_combination_of_evaluations, Matrix.one_apply]
  have digit : ∀ α i, mod_p_linear_combination i ((1 : Matrix σ σ _) α) E = distribution_concentration_property p i ∘ E α :=
    fun α i => funext fun ω => by
      simp [mod_p_linear_combination, linear_combination_of_evaluations, Matrix.one_apply, apply_ite (distribution_concentration_property p 0 : ZMod (p ^ (m + 1)) → ZMod p),
        digit_extraction_teichmuller_units.teichmuller_char_zero]
  have Z_satisfies_relation := p_adic_lift_bound (D := D) hE 1 isUnit_one _ hγ (fun α => weighted_sum_from_family T (fun q => a (α, q)) (E α))
    (by simpa only [one] using fun α => (membership_conditions (hU α) h (weighted_sum_in T (E α) _)).2)
    (by simpa only [one] using fun α => satisfies_cone_pairing_decomposition_3 T (hU α) h fun q => a (α, q)) hp
  simp only [digit] at Z_satisfies_relation
  exact ⟨_, _, hγ, Z_satisfies_relation⟩
theorem satisfies_approximation_property (hp : 3 ≤ p) (a : σ × Λ × Fin n → ℝ≥0) : subgaussian_moment_bound (multiset_product_of_family T E a) := by
  obtain ⟨Ξ, γ, hγ, hn⟩ := existence_of_approximate_decomposition T h hE hp a
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (cone_pairing_decomposition.multivariate_to_univariate hE)
  rw [subgaussian_moment_bound, hn.measure_m_equals_opaque_constant.1, hn.measure_m_equals_opaque_constant.2.1]
  simp only [digit_weighted_sum, Function.comp_def]
  rw [finite_sum_congruence_scaled_grid_lattice_3 fun α _ =>
    flat.finset_range_eq_fin_univ (w := fun i => D.convolution_decomposition_under_partition (γ α i) fun ω => distribution_concentration_property p i (E α ω)) fun i hi =>
      mem _ (α, ⟨i, hi⟩) (hγ α i), ← flat.finset_sum_fubini fun q => mem _ q (hγ q.1 q.2)]
  exact D.lift_pair_integrality hp (cone_pairing_decomposition.multivariate_to_univariate hE) (fun q => γ q.1 q.2) fun q => hγ q.1 q.2
end cone_pairing_decomposition
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
