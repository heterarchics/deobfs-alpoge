module

public import Proofs.tail_sum_decomposition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space

theorem product_formula_dense_family {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} [W.IsDense] {σ : Type} [Fintype σ] {Γ : σ → Type}
    {Z : ∀ α, product_finite_type → Γ α} (h : mutually_independent Z) {𝒦 : σ → Set W.M.F} (flat : ∀ α, convex_hull_like_set (𝒦 α))
    (hN : ∀ α, ∀ x ∈ 𝒦 α, is_nonpositive_on_special_set x ∧ stabilizer_of_fixed_point (Z α) x) : ∃ ℒ : Set W.M.F, convex_hull_like_set ℒ ∧ (∀ α, 𝒦 α ⊆ ℒ) ∧
      (∀ x ∈ ℒ, is_nonpositive_on_special_set x ∧ stabilizer_of_fixed_point (fun ω α => Z α ω) x) ∧ ∀ x x' : σ → W.M.F, (∀ α, x α ∈ 𝒦 α) → (∀ α, x' α ∈ 𝒦 α) →
        inner_product_form (box_finset_sum Finset.univ x) (box_finset_sum Finset.univ x') = ∑ α, inner_product_form (x α) (x' α) := by
  classical
  obtain ⟨Z', -, ind⟩ := spanning_set_contains_basis Unit (Loc.Sub_prod h.1)
  have prod := fun {x x' : σ → W.M.F} (hx : ∀ α, x α ∈ 𝒦 α) (hx' : ∀ α, x' α ∈ 𝒦 α) =>
    independent_sum_with_external_distance h ind.symm (fun α => (flat α).cone_mem_cone) hN hx hx' (config_range_nonempty_closed Z').1.zero (config_range_nonempty_closed Z').1.zero
  simp only [infop_zero_right, inner_zero_right_normed_cone_structure_2, add_zero] at prod
  refine ⟨{y | ∃ x : σ → W.M.F, (∀ α, x α ∈ 𝒦 α) ∧ y = box_finset_sum Finset.univ x}, ⟨?_, ?_, ?_, ?_⟩, fun α x hx => ?_, ?_,
    fun x x' hx hx' => (prod hx hx').2.2.1⟩
  · exact ⟨fun _ => 0, fun α => (flat α).zero, (finsum_eq_zero_of_all_zero_probabilistic_independence_bounds fun _ _ => rfl).symm⟩
  · rintro c _ ⟨x, hx, rfl⟩
    exact ⟨_, fun α => (flat α).smul c _ (hx α), finsum_smul_distrib_probabilistic_independence_bounds c _ x⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    exact ⟨_, fun α => (flat α).box _ (hx α) _ (hx' α), (prod hx hx').2.2.2⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ _ ⟨z, hz, rfl⟩
    rw [(prod hx hx').2.2.2, (prod hz fun α => (flat α).box _ (hx α) _ (hx' α)).2.2.1, (prod hz hx).2.2.1,
      (prod hz hx').2.2.1, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => (flat α).add _ (hx α) _ (hx' α) _ (hz α)
  · refine ⟨fun β => if β = α then x else 0, fun β => ?_, ?_⟩
    · beta_reduce
      split_ifs with e
      exacts [e ▸ hx, (flat β).zero]
    · rw [(flat α).finsum_single_eq (Finset.mem_univ α) (by simpa using hx) fun β _ e => ite_eq_right e, ite_eq_left rfl]
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨(prod hx hx).1, (config_range_nonempty_closed _).1.box_finset_sum fun α _ => (hN α _ (hx α)).2.mono fun _ _ e => congrFun e α⟩

namespace cone_pairing_decomposition
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
  (T : ∀ l : Λ, algebraic_cocycle_data D n η l) {σ : Type} [Fintype σ]

def weighted_sum_of_generators (E : σ → product_finite_type → ZMod (p ^ n)) (a : σ × Λ × Fin n → ℝ≥0) : W.M.F :=
  box_finset_sum Finset.univ fun α => weighted_sum_of_functions T (fun q => a (α, q)) (E α)

theorem weighted_sum_unit_index (E : product_finite_type → ZMod (p ^ n)) (a : Unit × Λ × Fin n → ℝ≥0) :
    weighted_sum_of_generators T (fun _ : Unit => E) a = weighted_sum_of_functions T (fun q => a ((), q)) E := by
  rw [weighted_sum_of_generators, Finset.univ_unique, independent_family_singleton]

variable [DecidableEq σ] [W.IsDense] (h : valid_partition_condition_cone_pairing_decomposition p η Λ) {E : σ → product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable fun ω α => E α ω)
include h hE

theorem product_distribution_key_properties : ∃ ℒ : Set W.M.F, convex_hull_like_set ℒ ∧ (∀ α a, weighted_sum_of_functions T a (E α) ∈ ℒ) ∧
    (∀ x ∈ ℒ, is_nonpositive_on_special_set x ∧ stabilizer_of_fixed_point (fun ω α => E α ω) x) ∧
    ∀ a b, inner_product_form (weighted_sum_of_generators T E a) (weighted_sum_of_generators T E b) = ∑ α, inner_product_form (weighted_sum_of_functions T (fun q => a (α, q)) (E α))
      (weighted_sum_of_functions T (fun q => b (α, q)) (E α)) := by
  obtain ⟨pair_AD_satisfies, ind⟩ := indep_pi_family_iff.1 hE
  obtain ⟨ℒ, flat, sub, hN, prod⟩ :=
    product_formula_dense_family ind (fun α => cone_is_closed_cone_pairing_decomposition T (pair_AD_satisfies α) h) fun α x hx => cone_element_properties_cone_pairing_decomposition (pair_AD_satisfies α) h hx
  exact ⟨ℒ, flat, fun α a => sub α (convex_combination_in_unit_interval T _ a), hN, fun a b =>
    prod _ _ (fun α => convex_combination_in_unit_interval T _ _) fun α => convex_combination_in_unit_interval T _ _⟩

theorem product_distribution_additive (a b : σ × Λ × Fin n → ℝ≥0) : weighted_sum_of_generators T E (a + b) = weighted_sum_of_generators T E a ⊞₂ weighted_sum_of_generators T E b := by
  obtain ⟨ℒ, flat, mem, -⟩ := product_distribution_key_properties T h hE
  rw [weighted_sum_of_generators, weighted_sum_of_generators, weighted_sum_of_generators, ← flat.finsum_distrib (fun α _ => mem α _) fun α _ => mem α _]
  exact finsum_congr_probabilistic_independence_bounds fun α _ => construction_additive T ((indep_pi_family_iff.1 hE).1 α) h _ _

theorem inner_product_expansion_cone_pairing_decomposition (a b : σ × Λ × Fin n → ℝ≥0) : inner_product_form (weighted_sum_of_generators T E a) (weighted_sum_of_generators T E b) =
    ∑ α, ∑ l, ∑ j, ∑ j', (a (α, l, j) * b (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * eval_option_pl_u η := by
  obtain ⟨ℒ, -, -, -, prod⟩ := product_distribution_key_properties T h hE
  rw [prod]
  exact Finset.sum_congr rfl fun α _ => pairing_of_two_constructions T ((indep_pi_family_iff.1 hE).1 α) h _ _

theorem product_distribution_embedding {τ : Type} [Fintype τ] (i : τ ↪ σ) {a : σ × Λ × Fin n → ℝ≥0}
    (ha : ∀ q, q.1 ∉ Set.range i → a q = 0) : weighted_sum_of_generators T E a = weighted_sum_of_generators T (E ∘ i) fun q => a (i q.1, q.2) := by
  obtain ⟨ℒ, flat, mem, -⟩ := product_distribution_key_properties T h hE
  exact flat.finsum_equiv_comp i (fun α => mem α _) fun α hα => by
    rw [show (fun q => a (α, q)) = 0 from funext fun q => ha (α, q) hα, comb_zero_eq_zero]

theorem product_distribution_satisfies_properties (a : σ × Λ × Fin n → ℝ≥0) : is_nonpositive_on_special_set (weighted_sum_of_generators T E a) ∧ stabilizer_of_fixed_point (fun ω α => E α ω) (weighted_sum_of_generators T E a) :=
  let ⟨_, flat, mem, hN, _⟩ := product_distribution_key_properties T h hE
  hN _ (flat.finsum_mem_cone fun α _ => mem α _)

theorem product_distribution_split_two {α γ : σ} (e : α ≠ γ) (a : σ × Λ × Fin n → ℝ≥0) : weighted_sum_of_generators T E a =
    (weighted_sum_of_functions T (fun q => a (α, q)) (E α) ⊞₂ weighted_sum_of_functions T (fun q => a (γ, q)) (E γ)) ⊞₂
      box_finset_sum ((Finset.univ.erase α).erase γ) fun δ => weighted_sum_of_functions T (fun q => a (δ, q)) (E δ) :=
  let ⟨_, flat, mem, _⟩ := product_distribution_key_properties T h hE
  flat.finsum_fin_two e fun δ => mem δ _

omit h [W.IsDense] in
theorem pair_independent {α γ : σ} (e : α ≠ γ) : uniform_random_variable (shifted_pair (E α) (E γ)) :=
  hE.comp (surj_hom_preserves_independence ((Pi.evalAddMonoidHom (fun _ => ZMod (p ^ n)) α).prod (Pi.evalAddMonoidHom _ γ))
    fun y => ⟨Pi.single α y.1 + Pi.single γ y.2, by simp [e, e.symm]⟩)

omit h [W.IsDense] in
theorem linear_combination_preserves_property_cone_pairing_decomposition {α γ : σ} (e : α ≠ γ) (β : (ZMod (p ^ n))ˣ) (κ : ZMod (p ^ n)) :
    uniform_random_variable fun ω δ => Function.update E α (fun ω => β * E α ω + κ * E γ ω) δ ω := by
  let f : (σ → ZMod (p ^ n)) →+ σ → ZMod (p ^ n) :=
    { toFun := fun x => Function.update x α (β * x α + κ * x γ)
      map_zero' := by simp
      map_add' := fun x y => funext fun δ => by
        rcases eq_or_ne δ α with rfl | hδ
        · simp only [Function.update_self, Pi.add_apply]; ring
        · simp [hδ] }
  have surj : Function.Surjective f := fun y =>
    ⟨Function.update y α (β⁻¹ * (y α - κ * y γ)), by simp [f, e.symm]⟩
  convert hE.comp (surj_hom_preserves_independence f surj) using 3 with ω δ
  rcases eq_or_ne δ α with rfl | hδ
  · simp [f]
  · simp [f, hδ]

theorem product_distribution_invariance_under_update (a : σ × Λ × Fin n → ℝ≥0) {α γ : σ} (β : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n)) (i : Fin 2)
    (e : α ≠ γ) (ha : ∀ l m, tail_sum_nnreal (fun q => a (α, q)) l (m + i) ≤ tail_sum_nnreal (fun q => a (γ, q)) l m) :
    weighted_sum_of_generators T (Function.update E α fun ω => β * E α ω + (p : ZMod (p ^ n)) ^ (i : ℕ) * χ * E γ ω) a = weighted_sum_of_generators T E a := by
  have two := pair_independent hE e
  rw [product_distribution_split_two T h (linear_combination_preserves_property_cone_pairing_decomposition hE e β _) e, product_distribution_split_two T h hE e, Function.update_self, Function.update_of_ne e.symm,
    shifted_monomial_bound T h i χ ha _ _ (by simpa using independence_add_left two β 0), construction_unit_invariance T _ β (indep_pair_iff_probabilistic_independence_bounds_2.1 two).1]
  refine congrArg _ (finsum_congr_probabilistic_independence_bounds fun δ hδ => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hδ))]

theorem distance_pythagorean_with_independent {Δ : Type} {Z : product_finite_type → Δ} (ind : Indep (fun ω α => E α ω) Z) (a b : σ × Λ × Fin n → ℝ≥0)
    {y y' : W.M.F} (hy : stabilizer_of_fixed_point Z y) (hy' : stabilizer_of_fixed_point Z y') :
    dist (weighted_sum_of_generators T E a ⊞₂ y) (weighted_sum_of_generators T E b ⊞₂ y') ^ 2 = dist (weighted_sum_of_generators T E a) (weighted_sum_of_generators T E b) ^ 2 + dist y y' ^ 2 :=
  (pythagorean_independent_families ind (product_distribution_satisfies_properties T h hE a).1 (product_distribution_satisfies_properties T h hE b).1 (product_distribution_additive T h hE a b ▸ (product_distribution_satisfies_properties T h hE _).1)
    (product_distribution_satisfies_properties T h hE a).2 (product_distribution_satisfies_properties T h hE b).2 hy hy').1

private theorem approximation_by_smooth_distribution (hp : 3 ≤ p) (a : σ × Λ × Fin n → ℝ≥0) : ∃ (Ξ : W.M.F) (γ : σ → ℕ → ℝ → ℝ≥0),
    (∀ α i, measurable_bdd_above_condition p (γ α i)) ∧ witt_congruence_pair Ξ (weighted_sum_of_generators T E a) (box_finset_sum Finset.univ fun α => digit_weighted_sum D n (γ α) (E α)) := by
  have pair_AD_satisfies := (indep_pi_family_iff.1 hE).1
  cases n with
  | zero =>
    refine ⟨0, 0, fun _ _ => zero_orthogonal_lift_decomposition, zero_direction_parallel_iff_eq.2 (finsum_congr_probabilistic_independence_bounds fun α _ => ?_)⟩
    rw [weighted_sum_of_functions, digit_weighted_sum, Finset.univ_eq_empty, finsum_empty_is_zero, Finset.range_zero, finsum_empty_is_zero]
  | succ m =>
    have one : ∀ α, linear_map_preserves_reduction ((1 : Matrix σ σ (ZMod (p ^ (m + 1)))) α) E = E α := fun α => funext fun ω => by
      simp [linear_map_preserves_reduction, Matrix.one_apply]
    have teichmuller_lift_one_modular_pair_constructions_2 : ∀ α i, mod_p_truncated_combination i ((1 : Matrix σ σ (ZMod (p ^ (m + 1)))) α) E = zmod_digit_extraction p i ∘ E α := fun α i => by
      have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow m.succ_ne_zero (by omega)⟩
      have d₀ : zmod_digit_extraction p 0 (0 : ZMod (p ^ (m + 1))) = 0 := by simp [zmod_digit_extraction]
      have d₁ : zmod_digit_extraction p 0 (1 : ZMod (p ^ (m + 1))) = 1 := by simp [zmod_digit_extraction, ZMod.val_one]
      funext ω
      simp [mod_p_truncated_combination, linear_map_preserves_reduction, Matrix.one_apply, apply_ite (zmod_digit_extraction p 0), d₀, d₁]
    have invariant_extends_to_all_levels : ∀ α i, measurable_bdd_above_condition p (∑ q : Λ × Fin (m + 1), if i ≤ (q.2 : ℕ) then a (α, q) • interval_indicator_probabilistic_independence_bounds_2 η q.1 else 0) :=
      fun α i => sum_of_units_is_unit fun q _ => by
        split_ifs
        exacts [(satisfies_probabilistic_independence_bounds_3 _ _).smul _, zero_orthogonal_lift_decomposition]
    have := invert_coordinate hE 1 isUnit_one _ invariant_extends_to_all_levels (fun α => weighted_sum_of_functions T (fun q => a (α, q)) (E α))
      (fun α => by rw [one]; exact (construction_is_equivalence T h _).eqv.holds_operator_norm_indicator_properties (pair_AD_satisfies α))
      (fun α => by rw [one]; exact main_construction_membership T (pair_AD_satisfies α) h _) hp
    simp only [teichmuller_lift_one_modular_pair_constructions_2] at this
    exact ⟨_, _, invariant_extends_to_all_levels, this⟩

theorem product_distribution_smooth (hp : 3 ≤ p) (a : σ × Λ × Fin n → ℝ≥0) : moment_bound_double_factorial (weighted_sum_of_generators T E a) := by
  obtain ⟨Ξ, γ, hγ, of_target⟩ := approximation_by_smooth_distribution T h hE hp a
  have digits := multivariate_unit_transfer hE
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (E := fun q : σ × Fin n => zmod_digit_extraction p q.2 ∘ E q.1) digits
  have sub := D.lift_output_integrality hp (E := fun q : σ × Fin n => zmod_digit_extraction p q.2 ∘ E q.1) digits (fun q => γ q.1 q.2) fun q => hγ _ _
  rw [flat.finsum_fintype_prod fun q => mem _ q (hγ _ _)] at sub
  rw [finsum_congr_probabilistic_independence_bounds (u := fun α => digit_weighted_sum D n (γ α) (E α)) fun α _ =>
    flat.finsum_range_eq_fin_univ fun i hi => mem _ (α, ⟨i, hi⟩) (hγ α i)] at of_target
  rwa [moment_bound_double_factorial, of_target.C_measure_equals.1, of_target.C_measure_equals.2.1]

end cone_pairing_decomposition
end entropy_decomposition_determinant.probabilistic_independence_bounds
