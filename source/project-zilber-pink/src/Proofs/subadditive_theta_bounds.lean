module
public import Proofs.tail_sum_minkowski
public import Proofs.bilinear_form_bounds_2

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions

theorem ultrafilter_growth_data.indexed_family_independence.filter_growth_bound {R : ultrafilter_growth_data} {σ : Type} [Fintype σ] {Z : σ → indexed_integer_family_abbrev} {z} (h : R.indexed_family_independence Z z) {α γ : σ}
    (kernel_nonzero : α ≠ γ) {u : integer_sequences}
    (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(u i : ℝ)| * Real.exp (z γ i) ≤ Real.exp (z α i)) :
    R.equidistribution_bound_probabilistic_independence_bounds (Z α + u • Z γ) (z α) := by
  classical
  have small : R.morphism_structure (fun i ω => u i * Z γ i ω) fun i => 1 * Real.exp (z α i) / R.J i := by
    refine (h.sum_satisfies γ).congr_ae_exp.mono' (.of_forall fun _ => MeasureTheory.measureReal_nonneg) ?_
    filter_upwards [hu, ultrafilter_growth_data.tendsto_R_J_atTop.eventually_gt_atTop 0] with i hi left_kernel_of_one_minus_eps
    refine MeasureTheory.measureReal_mono fun ω (hω : _ < _) => ?_
    rw [one_mul, Int.cast_mul, abs_mul, div_lt_iff₀ left_kernel_of_one_minus_eps] at hω
    have key : R.J i * |(u i : ℝ)| * Real.exp (z γ i) < R.J i * |(u i : ℝ)| * |(Z γ i ω : ℝ)| := by linarith
    exact lt_of_mul_lt_mul_left key (by positivity)
  obtain ⟨indexed_family_indep, -⟩ := ultrafilter_growth_data.update_preserves_independence_ultrafilter_limit_independence_3 h α (fun i x => u i * x γ)
    (fun i _ _ hxy => congrArg (u i * ·) (hxy γ kernel_nonzero.symm)) ⟨1, small⟩
  have hs := indexed_family_indep.sum_satisfies α
  rw [Function.update_self] at hs
  exact hs

namespace cone_framework
variable {R : ultrafilter_growth_data} (W : cone_framework R) {𝔭 : transcendental_witness} {σ τ : Type} [Fintype σ] [Fintype τ] {Z Z' : σ → indexed_integer_family_abbrev}

def subadditivity_pair (𝔭 : transcendental_witness) (x z : W.X) : Prop := ∀ p, W.eval_right_branch 𝔭 x p + W.eval_right_branch 𝔭 z p ≤ W.eval_right_branch 𝔭 (x ⊞ z) p

theorem quadratic_bound_on_distance (h_intro_var_8 : 𝔭.base_change_data R) {x z : W.X} {ς : ℝ≥0} (h_mono_3 : 0 < ς) (h : W.subadditivity_pair 𝔭 x (ς • z)) :
    W.to_lex_ordering 𝔭 z x ≤ ς * (p_adic_norm_formula z ^ 2 / 2) := by
  have hs := h (W.ν 𝔭 x)
  rw [W.b_scales_linearly 𝔭 ς z _ h_intro_var_8] at hs
  have hx : W.eval_right_branch 𝔭 x (W.ν 𝔭 x) = p_adic_norm_formula x ^ 2 := by simpa using W.bilinear_form_scaled_self h_intro_var_8 1 x
  have up := W.lipschitz_busemann_bundle_construction h_intro_var_8 (x ⊞ ς • z) (W.ν 𝔭 x) (W.ν 𝔭 0)
  rw [W.bilinear_form_vanishes_at_origin 𝔭 _ h_intro_var_8, sub_zero, W.dist_eq_norm_origin 𝔭 x h_intro_var_8] at up
  have sq : p_adic_norm_formula (x ⊞ ς • z) ^ 2 = p_adic_norm_formula x ^ 2 + ς ^ 2 * p_adic_norm_formula z ^ 2 + 2 * (ς * fin_sum_inclusion x z) := by
    rw [normed_lattice_class.norm_sq_of_G_eq_j_times_v, normed_lattice_class.box_inner_product, ← normed_lattice_class.norm_sq_of_G_eq_j_times_v, ← normed_lattice_class.norm_sq_of_G_eq_j_times_v, normed_lattice_class.norm_smul_nnreal, normed_lattice_class.inner_smul_right_inner_product_identities_2_3,
      mul_pow]
  have am : p_adic_norm_formula (x ⊞ ς • z) * p_adic_norm_formula x ≤ p_adic_norm_formula x ^ 2 + ς * fin_sum_inclusion x z + ς ^ 2 * p_adic_norm_formula z ^ 2 / 2 := by
    nlinarith [sq_nonneg (p_adic_norm_formula (x ⊞ ς • z) - p_adic_norm_formula x)]
  have split : W.eval_right_branch 𝔭 z (W.ν 𝔭 x) = W.to_lex_ordering 𝔭 z x + fin_sum_inclusion x z := by
    rw [to_lex_ordering]
    ring
  rw [hx, split] at hs
  have key : (ς : ℝ) * W.to_lex_ordering 𝔭 z x ≤ ς * (ς * (p_adic_norm_formula z ^ 2 / 2)) := by nlinarith
  exact le_of_mul_le_mul_left key (NNReal.coe_pos.2 h_mono_3)

theorem dense_pairwise_relation_extension (h_intro_var_8 : 𝔭.base_change_data R) (one_point_weighted_sum_probabilistic_independence_bounds : compatible_family_truncated_gauge_approximation R Z) {T : Set (σ × Fin R.n → ℝ≥0)} (hT : Dense T)
    (h : ∀ a ∈ T, ∀ b ∈ T, W.subadditivity_pair 𝔭 (W.K Z a) (W.K Z b)) (a b) : W.subadditivity_pair 𝔭 (W.K Z a) (W.K Z b) := by
  intro p
  have hb := W.bilinear_form_continuous_indexed_family_kernel h_intro_var_8
  have hK := W.kernel_continuous_indexed_family_kernel one_point_weighted_sum_probabilistic_independence_bounds
  have h_continuous_map : ∀ f : (σ × Fin R.n → ℝ≥0) × (σ × Fin R.n → ℝ≥0) → W.X, Continuous f →
      Continuous fun q => W.eval_right_branch 𝔭 (f q) p := fun f hf => hb.comp (hf.prodMk continuous_const)
  have cont : Continuous fun q : (σ × Fin R.n → ℝ≥0) × (σ × Fin R.n → ℝ≥0) =>
      W.eval_right_branch 𝔭 (W.K Z q.1) p + W.eval_right_branch 𝔭 (W.K Z q.2) p - W.eval_right_branch 𝔭 (W.K Z (q.1 + q.2)) p :=
    ((h_continuous_map _ (hK.comp continuous_fst)).add (h_continuous_map _ (hK.comp continuous_snd))).sub
      (h_continuous_map _ (hK.comp (continuous_fst.add continuous_snd)))
  have sub : T ×ˢ T ⊆
      {q | W.eval_right_branch 𝔭 (W.K Z q.1) p + W.eval_right_branch 𝔭 (W.K Z q.2) p - W.eval_right_branch 𝔭 (W.K Z (q.1 + q.2)) p ≤ 0} :=
    fun q hq => by
      have := h q.1 hq.1 q.2 hq.2 p
      rw [← W.kernel_additive one_point_weighted_sum_probabilistic_independence_bounds] at this
      exact sub_nonpos.2 this
  have mem := (isClosed_le cont continuous_const).closure_subset_iff.2 sub ((hT.prod hT) (a, b))
  have := sub_nonpos.1 mem
  rwa [W.kernel_additive one_point_weighted_sum_probabilistic_independence_bounds] at this

theorem pairwise_implies_range_property (h_intro_var_8 : 𝔭.base_change_data R) (one_point_weighted_sum_probabilistic_independence_bounds : compatible_family_truncated_gauge_approximation R Z) (h : ∀ a b, W.subadditivity_pair 𝔭 (W.K Z a) (W.K Z b)) :
    W.sieve_construction_estimates 𝔭 (Set.range (W.K Z)) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  refine le_antisymm ?_ (W.nonnegativity_of_bilinear_form h_intro_var_8 _ _)
  have bound : ∀ ς : ℝ≥0, 0 < ς → W.to_lex_ordering 𝔭 (W.K Z b) (W.K Z a) ≤ ς * (p_adic_norm_formula (W.K Z b) ^ 2 / 2) :=
    fun ς h_mono_3 =>
    W.quadratic_bound_on_distance h_intro_var_8 h_mono_3 (by rw [← W.kernel_smul one_point_weighted_sum_probabilistic_independence_bounds]; exact h a (ς • b))
  have lim : Tendsto (fun ς : ℝ≥0 => (ς : ℝ) * (p_adic_norm_formula (W.K Z b) ^ 2 / 2)) (𝓝[>] 0) (𝓝 0) := by
    refine ((by fun_prop : Continuous fun ς : ℝ≥0 => (ς : ℝ) * (p_adic_norm_formula (W.K Z b) ^ 2 / 2)).tendsto' 0 0
      (by simp)).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto lim (eventually_nhdsWithin_of_forall fun ς h_mono_3 => bound ς h_mono_3)

theorem equivariant_range_property_transfer (h_intro_var_8 : 𝔭.base_change_data R) {g : ideal_saturation_main_theorems} (hg : ∀ a, g • W.K Z a = W.K Z' a)
    (h : W.sieve_construction_estimates 𝔭 (Set.range (W.K Z))) : W.sieve_construction_estimates 𝔭 (Set.range (W.K Z')) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  rw [← hg a, ← hg b, W.inner_map_group_equivariance h_intro_var_8]
  exact h _ ⟨a, rfl⟩ _ ⟨b, rfl⟩

private theorem K_composition_equivariance (one_point_weighted_sum_probabilistic_independence_bounds : compatible_family_truncated_gauge_approximation R Z) (e : τ ≃ σ) (c : τ × Fin R.n → ℝ≥0) :
    W.K (Z ∘ e) c = W.K Z fun p => c (e.symm p.1, p.2) := by
  rw [← W.kernel_equiv_invariant one_point_weighted_sum_probabilistic_independence_bounds e]
  exact congrArg (W.K (Z ∘ e)) (funext fun p => by simp)

theorem range_property_invariant_under_reindexing (one_point_weighted_sum_probabilistic_independence_bounds : compatible_family_truncated_gauge_approximation R Z) (e : τ ≃ σ) (h : W.sieve_construction_estimates 𝔭 (Set.range (W.K Z))) :
    W.sieve_construction_estimates 𝔭 (Set.range (W.K (Z ∘ e))) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  rw [W.K_composition_equivariance one_point_weighted_sum_probabilistic_independence_bounds, W.K_composition_equivariance one_point_weighted_sum_probabilistic_independence_bounds]
  exact h _ ⟨_, rfl⟩ _ ⟨_, rfl⟩

theorem range_property_invariant_under_Z_equivalence (h_intro_var_8 : 𝔭.base_change_data R) {z} (one_point_weighted_sum_probabilistic_independence_bounds : R.indexed_family_independence Z z) (hZ' : R.indexed_family_independence Z' z)
    (h : W.sieve_construction_estimates 𝔭 (Set.range (W.K Z))) : W.sieve_construction_estimates 𝔭 (Set.range (W.K Z')) := by
  obtain ⟨g, hg⟩ := W.action_preserves_membership one_point_weighted_sum_probabilistic_independence_bounds.1 hZ'.1 (one_point_weighted_sum_probabilistic_independence_bounds.unique_ultrafilter_limit_independence hZ')
  exact W.equivariant_range_property_transfer h_intro_var_8 (fun a => hg (fun δ _ v => v δ) (fun δ => ⟨z δ, one_point_weighted_sum_probabilistic_independence_bounds.sum_satisfies δ⟩) a) h

theorem admissibility_of_difference_pair {Z : Fin 2 → indexed_integer_family_abbrev} {z} (one_point_weighted_sum_probabilistic_independence_bounds : R.indexed_family_independence Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) : compatible_family_truncated_gauge_approximation R ![Z 0 + Z 1, Z 0] := by
  have h₁ : R.equidistribution_bound_probabilistic_independence_bounds (Z 0 + (1 : integer_sequences) • Z 1) (z 0) :=
    one_point_weighted_sum_probabilistic_independence_bounds.filter_growth_bound (by decide) (hz.mono fun i hi => by simpa using hi)
  have f₁ := (compatible_family_truncated_gauge_approximation.locally_orthogonal_of_pointwise one_point_weighted_sum_probabilistic_independence_bounds).apply_equiv_x (α := 0) (γ := 1) (by decide) (β := 1) (χ := 1) (R.constant_is_subexponential 1)
    (.of_forall fun _ => one_ne_zero) ⟨z 0, by convert h₁ using 1; funext i ω; simp⟩
  have f₂ := f₁.apply_equiv_x (α := 1) (γ := 0) (by decide) (β := -1) (χ := 1) (R.constant_is_subexponential (-1))
    (.of_forall fun _ => by simp) ⟨z 0, by
      convert one_point_weighted_sum_probabilistic_independence_bounds.sum_satisfies 0 using 1
      funext i ω
      simp [Function.update]⟩
  convert f₂ using 1
  funext k
  fin_cases k <;> funext i ω <;> simp [Function.update]

theorem range_property_for_difference_pairs (h_intro_var_8 : 𝔭.base_change_data R) {Z Z' : Fin 2 → indexed_integer_family_abbrev} {z} (one_point_weighted_sum_probabilistic_independence_bounds : R.indexed_family_independence Z z) (hZ' : R.indexed_family_independence Z' z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i))
    (h : W.sieve_construction_estimates 𝔭 (Set.range (W.K ![Z 0 + Z 1, Z 0]))) : W.sieve_construction_estimates 𝔭 (Set.range (W.K ![Z' 0 + Z' 1, Z' 0])) := by
  obtain ⟨g, hg⟩ := W.action_preserves_membership one_point_weighted_sum_probabilistic_independence_bounds.1 hZ'.1 (one_point_weighted_sum_probabilistic_independence_bounds.unique_ultrafilter_limit_independence hZ')
  let f : Fin 2 → ℕ → (Fin 2 → ℤ) → ℤ := fun δ _ v => ![v 0 + v 1, v 0] δ
  have e : ∀ Y : Fin 2 → indexed_integer_family_abbrev, (fun δ i ω => f δ i fun β => Y β i ω) = ![Y 0 + Y 1, Y 0] := fun Y => by
    funext δ i ω
    fin_cases δ <;> rfl
  have hf : ∀ δ, ∃ y, R.equidistribution_bound_probabilistic_independence_bounds (fun i ω => f δ i fun β => Z β i ω) y := fun δ => by
    have := (admissibility_of_difference_pair one_point_weighted_sum_probabilistic_independence_bounds hz).1 δ
    rw [← e Z] at this
    exact this
  refine W.equivariant_range_property_transfer h_intro_var_8 (g := g) (fun a => ?_) h
  have := hg f hf a
  rwa [e Z, e Z'] at this

section Step
variable [DecidableEq σ] [DecidableEq τ] {α γ : σ} {u : integer_sequences}

def nu_invariance_under_update_indexed_family_kernel (𝔭 : transcendental_witness) (u : integer_sequences) (Z : σ → indexed_integer_family_abbrev) (α γ : σ) : Prop :=
  ∀ a, interleave_condition (fun j => a (α, j)) (fun j => a (γ, j)) →
    W.ν 𝔭 (W.K (Function.update Z α (Z α + u • Z γ)) a) = W.ν 𝔭 (W.K Z a)

theorem compatible_family_truncated_gauge_approximation.admissibility_preserved_under_update (one_point_weighted_sum_probabilistic_independence_bounds : compatible_family_truncated_gauge_approximation R Z) (kernel_nonzero : α ≠ γ) (hs : ∃ y, R.equidistribution_bound_probabilistic_independence_bounds (Z α + u • Z γ) y) :
    compatible_family_truncated_gauge_approximation R (Function.update Z α (Z α + u • Z γ)) := by
  have e : (1 : integer_sequences) • Z α + u • Z γ = Z α + u • Z γ := by
    funext i ω
    simp
  have := one_point_weighted_sum_probabilistic_independence_bounds.apply_equiv_x kernel_nonzero (β := 1) (χ := u) (R.constant_is_subexponential 1) (.of_forall fun _ => one_ne_zero)
    (by rw [e]; exact hs)
  rwa [e] at this

omit [DecidableEq σ] in
theorem kernel_equality_for_f_and_z (one_point_weighted_sum_probabilistic_independence_bounds : compatible_family_truncated_gauge_approximation R Z) (hZ' : compatible_family_truncated_gauge_approximation R Z') (a) : p_adic_norm_formula (W.K Z' a) = p_adic_norm_formula (W.K Z a) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, normed_lattice_class.norm_sq_of_G_eq_j_times_v, normed_lattice_class.norm_sq_of_G_eq_j_times_v, W.kernel_inner_product_formula_indexed_family_kernel one_point_weighted_sum_probabilistic_independence_bounds, W.kernel_inner_product_formula_indexed_family_kernel hZ']

theorem invariant_from_dense_measure_equality (h_intro_var_8 : 𝔭.base_change_data R) (one_point_weighted_sum_probabilistic_independence_bounds : compatible_family_truncated_gauge_approximation R Z) (kernel_nonzero : α ≠ γ) (hs : ∃ y, R.equidistribution_bound_probabilistic_independence_bounds (Z α + u • Z γ) y)
    {T : Set (σ × Fin R.n → ℝ≥0)} (hT : {a | interleave_condition (fun j => a (α, j)) fun j => a (γ, j)} ⊆ closure T)
    (h : ∀ a ∈ T, W.ν 𝔭 (W.K (Function.update Z α (Z α + u • Z γ)) a) = W.ν 𝔭 (W.K Z a)) :
    W.nu_invariance_under_update_indexed_family_kernel 𝔭 u Z α γ := by
  intro a ha
  have hν : Continuous (W.ν 𝔭) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by simpa using W.lipschitz_2 𝔭 x y h_intro_var_8).continuous
  have closed :=
    isClosed_eq (hν.comp (W.kernel_continuous_indexed_family_kernel (one_point_weighted_sum_probabilistic_independence_bounds.admissibility_preserved_under_update kernel_nonzero hs))) (hν.comp (W.kernel_continuous_indexed_family_kernel one_point_weighted_sum_probabilistic_independence_bounds))
  exact closed.closure_subset_iff.2 (fun b hb => h b hb) (hT ha)

theorem invariant_under_reindexing_indexed_family_kernel (one_point_weighted_sum_probabilistic_independence_bounds : compatible_family_truncated_gauge_approximation R Z) (e : τ ≃ σ) {α γ : τ} (kernel_nonzero : α ≠ γ)
    (hs : ∃ y, R.equidistribution_bound_probabilistic_independence_bounds (Z (e α) + u • Z (e γ)) y) (h : W.nu_invariance_under_update_indexed_family_kernel 𝔭 u Z (e α) (e γ)) :
    W.nu_invariance_under_update_indexed_family_kernel 𝔭 u (Z ∘ e) α γ := by
  intro a ha
  have hne' : e α ≠ e γ := e.injective.ne kernel_nonzero
  have comp : Function.update (Z ∘ e) α ((Z ∘ e) α + u • (Z ∘ e) γ) =
      Function.update Z (e α) (Z (e α) + u • Z (e γ)) ∘ e := by
    funext t
    by_cases ht : t = α
    · subst ht
      simp
    · simp [Function.update_of_ne ht, Function.update_of_ne (e.injective.ne ht)]
  rw [comp, W.K_composition_equivariance (one_point_weighted_sum_probabilistic_independence_bounds.admissibility_preserved_under_update hne' hs), W.K_composition_equivariance one_point_weighted_sum_probabilistic_independence_bounds]
  exact h _ (by simpa using ha)

theorem invariant_under_Z_equivalence (h_intro_var_8 : 𝔭.base_change_data R) {z} (one_point_weighted_sum_probabilistic_independence_bounds : R.indexed_family_independence Z z) (hZ' : R.indexed_family_independence Z' z) (kernel_nonzero : α ≠ γ)
    (hs : ∃ y, R.equidistribution_bound_probabilistic_independence_bounds (Z α + u • Z γ) y) (h : W.nu_invariance_under_update_indexed_family_kernel 𝔭 u Z α γ) : W.nu_invariance_under_update_indexed_family_kernel 𝔭 u Z' α γ := by
  intro a ha
  obtain ⟨g, hg⟩ := W.action_preserves_membership one_point_weighted_sum_probabilistic_independence_bounds.1 hZ'.1 (one_point_weighted_sum_probabilistic_independence_bounds.unique_ultrafilter_limit_independence hZ')
  let f : σ → ℕ → (σ → ℤ) → ℤ := fun δ i v => if δ = α then v α + u i * v γ else v δ
  have e : ∀ Y : σ → indexed_integer_family_abbrev, (fun δ i ω => f δ i fun β => Y β i ω) = Function.update Y α (Y α + u • Y γ) :=
    fun Y => by
      funext δ i ω
      by_cases hδ : δ = α
      · subst hδ
        simp [f]
      · simp [f, hδ]
  have hf : ∀ δ, ∃ y, R.equidistribution_bound_probabilistic_independence_bounds (fun i ω => f δ i fun β => Z β i ω) y := fun δ => by
    have := ((compatible_family_truncated_gauge_approximation.locally_orthogonal_of_pointwise one_point_weighted_sum_probabilistic_independence_bounds).admissibility_preserved_under_update kernel_nonzero hs).1 δ
    rw [← e Z] at this
    exact this
  have h₁ : g • W.K (Function.update Z α (Z α + u • Z γ)) a =
      W.K (Function.update Z' α (Z' α + u • Z' γ)) a := by
    have := hg f hf a
    rwa [e Z, e Z'] at this
  have h₀ : g • W.K Z a = W.K Z' a := hg (fun δ _ v => v δ) (fun δ => ⟨z δ, one_point_weighted_sum_probabilistic_independence_bounds.sum_satisfies δ⟩) a
  rw [← h₁, ← h₀, W.nu_equivariant 𝔭 g _ h_intro_var_8, W.nu_equivariant 𝔭 g _ h_intro_var_8, h a ha]
end Step

theorem quadratic_distance_bound (h_intro_var_8 : 𝔭.base_change_data R) {z₀ span_inclusion x₀ xs c : W.X} {e : ℝ} (hn : p_adic_norm_formula span_inclusion = p_adic_norm_formula z₀) (hx : p_adic_norm_formula x₀ ≤ p_adic_norm_formula z₀)
    (h₀ : dist x₀ z₀ ≤ e) (hs : dist xs span_inclusion ≤ e) (hc : dist z₀ c ≤ e) (derivation_valuation_transfer_from_hypotheses : p_adic_norm_formula c ≤ p_adic_norm_formula z₀)
    (h : p_adic_norm_formula x₀ ^ 2 - dist c x₀ * p_adic_norm_formula x₀ ≤ W.eval_right_branch 𝔭 xs (W.ν 𝔭 c)) :
    p_adic_norm_formula z₀ ^ 2 - 6 * e * p_adic_norm_formula z₀ ≤ W.eval_right_branch 𝔭 span_inclusion (W.ν 𝔭 z₀) := by
  set N := p_adic_norm_formula z₀ with hN
  have e0 : 0 ≤ e := dist_nonneg.trans h₀
  have triangular_action_conditions : 0 ≤ N := dist_nonneg
  have t0 : 0 ≤ p_adic_norm_formula x₀ := dist_nonneg
  have h_dist_eq_n : dist (W.ν 𝔭 z₀) (W.ν 𝔭 0) = N := W.dist_eq_norm_origin 𝔭 z₀ h_intro_var_8
  have low : -(N * N) ≤ W.eval_right_branch 𝔭 span_inclusion (W.ν 𝔭 z₀) := by
    have := W.lipschitz_busemann_bundle_construction h_intro_var_8 span_inclusion (W.ν 𝔭 0) (W.ν 𝔭 z₀)
    rw [W.bilinear_form_vanishes_at_origin 𝔭 span_inclusion h_intro_var_8, dist_comm (W.ν 𝔭 0), h_dist_eq_n, hn] at this
    linarith
  have l₁ := W.bilinear_form_diff_bound h_intro_var_8 xs span_inclusion (W.ν 𝔭 z₀)
  rw [h_dist_eq_n] at l₁
  have l₂ := W.lipschitz_busemann_bundle_construction h_intro_var_8 xs (W.ν 𝔭 c) (W.ν 𝔭 z₀)
  have h_dist_bound_11 : dist (W.ν 𝔭 c) (W.ν 𝔭 z₀) ≤ e := (W.lipschitz_2 𝔭 c z₀ h_intro_var_8).trans (by rw [dist_comm]; exact hc)
  have t₁ : p_adic_norm_formula xs ≤ dist xs span_inclusion + p_adic_norm_formula span_inclusion := dist_triangle xs span_inclusion 0
  have t₂ : N ≤ dist z₀ x₀ + p_adic_norm_formula x₀ := dist_triangle z₀ x₀ 0
  have t₃ : dist c x₀ ≤ dist c z₀ + dist z₀ x₀ := dist_triangle c z₀ x₀
  have h₀' : dist z₀ x₀ ≤ e := by rw [dist_comm]; exact h₀
  have hc' : dist c z₀ ≤ e := by rw [dist_comm]; exact hc
  have p₁ : p_adic_norm_formula xs * dist (W.ν 𝔭 c) (W.ν 𝔭 z₀) ≤ (N + e) * e :=
    mul_le_mul (by linarith) h_dist_bound_11 dist_nonneg (by linarith)
  have p₂ : dist xs span_inclusion * N ≤ e * N := mul_le_mul_of_nonneg_right hs triangular_action_conditions
  have p₃ : dist c x₀ * p_adic_norm_formula x₀ ≤ 2 * e * p_adic_norm_formula x₀ := mul_le_mul_of_nonneg_right (by linarith) t0
  rcases le_total e N with hle | hle
  · have a₁ : 0 ≤ (p_adic_norm_formula x₀ - (N - e)) * (N - e) := mul_nonneg (by linarith) (by linarith)
    nlinarith [sq_nonneg (N - p_adic_norm_formula x₀), sq_nonneg e]
  · nlinarith [mul_le_mul_of_nonneg_right hle triangular_action_conditions]

end cone_framework
end entropy_decomposition_determinant.measure_minkowski_constructions
