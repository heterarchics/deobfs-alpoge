module

public import Proofs.tail_sum_weight
public import Proofs.indexed_family_kernel_bounds

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions

theorem ultrafilter_growth_data.indexed_family_independence.update_preserves_measure_minkowski_constructions {R : ultrafilter_growth_data} {σ : Type} [Fintype σ] {Z : σ → indexed_integer_family_abbrev} {z} (h : R.indexed_family_independence Z z) {α γ : σ}
    (kernel_nonzero_3 : α ≠ γ) {u : integer_sequences}
    (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(u i : ℝ)| * Real.exp (z γ i) ≤ Real.exp (z α i)) :
    R.distribution_approximation (Z α + u • Z γ) (z α) := by
  refine (ultrafilter_growth_data.perturbation_preserves_regularity (h.implies_pointwise α) (V := Z ∘ fun _ : Unit => γ) (fun _ => h.1 γ) (h.implies_independent α _ fun _ => kernel_nonzero_3.symm)
    (fun i v => u i * v ()) ⟨1, ?_⟩).1
  refine ultrafilter_growth_data.negligible_vs_inverse_J.mono' (h.implies_pointwise γ).interval_index_set (.of_forall fun _ => MeasureTheory.measureReal_nonneg) ?_
  filter_upwards [hu, ultrafilter_growth_data.ultrafilter_J_tendsto_atTop.eventually_gt_atTop 0] with i hi left_kernel_of_one_minus_eps
  refine MeasureTheory.measureReal_mono fun ω hω => ?_
  rw [Set.mem_ofPred_eq, ← not_le] at hω ⊢
  refine fun small => hω ?_
  rw [Int.cast_mul, abs_mul, one_mul, le_div_iff₀' left_kernel_of_one_minus_eps, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_left small (by positivity)).trans hi

namespace cone_framework
variable {R : ultrafilter_growth_data} (W : cone_framework R) {𝔭 : place_type_measure_minkowski_constructions} {σ τ : Type} [Fintype σ] [Fintype τ] {Z Z' : σ → indexed_integer_family_abbrev}

def subadditivity_pair (𝔭 : place_type_measure_minkowski_constructions) (x z : W.X) : Prop := ∀ p, W.eval_right_branch 𝔭 x p + W.eval_right_branch 𝔭 z p ≤ W.eval_right_branch 𝔭 (x ⊞ z) p

theorem bregman_divergence_bound (h_intro_var_4 : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) {x z : W.X} {ς : ℝ≥0} (h_mono_3 : 0 < ς) (h : W.subadditivity_pair 𝔭 x (ς • z)) :
    W.to_lex_ordering 𝔭 z x ≤ ς * (norm_from_origin z ^ 2 / 2) := by
  have col := h (W.ν 𝔭 x)
  have self := W.nu_smul h_intro_var_4 1 x
  have realized_L_lipschitz := W.seminorm_lipschitz_bound h_intro_var_4 (x ⊞ ς • z) (W.ν 𝔭 x) (W.ν 𝔭 0)
  have norm := normed_lattice_class.box_inner_product x (ς • z)
  rw [one_smul, NNReal.coe_one, one_mul] at self
  rw [W.b_at_zero_is_zero_restricted_product_l2_action _ _ h_intro_var_4, W.dist_eq_norm_origin _ _ h_intro_var_4] at realized_L_lipschitz
  rw [← normed_lattice_class.rep_norm_squared, ← normed_lattice_class.rep_norm_squared, ← normed_lattice_class.rep_norm_squared, normed_lattice_class.norm_smul_normed_cone_structure, normed_lattice_class.inner_smul_right_inner_product_identities_2_2] at norm
  rw [W.b_scalar_linearity _ _ _ _ h_intro_var_4, self] at col
  refine le_of_mul_le_mul_left ?_ (NNReal.coe_pos.2 h_mono_3)
  rw [to_lex_ordering]
  nlinarith [sq_nonneg (norm_from_origin (x ⊞ ς • z) - norm_from_origin x)]

theorem subadditivity_dense_extension (h_intro_var_4 : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) (morphism_evaluation_at_points : good_tuple_structure_truncated_gauge_approximation R Z) {T : Set (σ × Fin R.n → ℝ≥0)} (hT : Dense T)
    (h : ∀ a ∈ T, ∀ b ∈ T, W.subadditivity_pair 𝔭 (W.K Z a) (W.K Z b)) (a b) : W.subadditivity_pair 𝔭 (W.K Z a) (W.K Z b) := fun p => by
  have eval_right_branch : Continuous fun x => W.eval_right_branch 𝔭 x p := (W.continuous_of_path h_intro_var_4).comp (continuous_id.prodMk continuous_const)
  have fst := (W.K_continuous morphism_evaluation_at_points).comp (continuous_fst (Y := σ × Fin R.n → ℝ≥0))
  have snd := (W.K_continuous morphism_evaluation_at_points).comp (continuous_snd (X := σ × Fin R.n → ℝ≥0))
  exact closure_minimal (fun c hc => h c.1 hc.1 c.2 hc.2 p)
    (isClosed_le ((eval_right_branch.comp fst).add (eval_right_branch.comp snd)) (eval_right_branch.comp (normed_lattice_class.infop_continuous.comp (fst.prodMk snd))))
    (hT.prod hT (a, b))

theorem subadditivity_implies (h_intro_var_4 : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) (morphism_evaluation_at_points : good_tuple_structure_truncated_gauge_approximation R Z) (h : ∀ a b, W.subadditivity_pair 𝔭 (W.K Z a) (W.K Z b)) :
    W.sieve_construction_estimates 𝔭 (Set.range (W.K Z)) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  refine le_antisymm ?_ (W.nonneg_indexed_family_kernel h_intro_var_4 _ _)
  have lim : Tendsto (fun ς : ℝ≥0 => (ς : ℝ) * (norm_from_origin (W.K Z b) ^ 2 / 2)) (𝓝[>] 0) (𝓝 0) :=
    ((NNReal.continuous_coe.mul continuous_const).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim (eventually_mem_nhdsWithin.mono fun ς h_mono_3 => W.bregman_divergence_bound h_intro_var_4 h_mono_3 ?_)
  rw [← W.K_smul morphism_evaluation_at_points]
  exact h _ _

theorem equivariant_indexed_family_kernel (h_intro_var_4 : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) {g : ideal_saturation_main_theorems} (hg : ∀ a, g • W.K Z a = W.K Z' a)
    (h : W.sieve_construction_estimates 𝔭 (Set.range (W.K Z))) : W.sieve_construction_estimates 𝔭 (Set.range (W.K Z')) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  rw [← hg, ← hg, W.smul_invariant_indexed_family_kernel h_intro_var_4]
  exact h _ ⟨a, rfl⟩ _ ⟨b, rfl⟩

theorem reindex_indexed_family_kernel_2 (morphism_evaluation_at_points : good_tuple_structure_truncated_gauge_approximation R Z) (e : τ ≃ σ) (h : W.sieve_construction_estimates 𝔭 (Set.range (W.K Z))) :
    W.sieve_construction_estimates 𝔭 (Set.range (W.K (Z ∘ e))) := by
  have sub : Set.range (W.K (Z ∘ e)) ⊆ Set.range (W.K Z) := by
    rintro _ ⟨a, rfl⟩
    exact ⟨fun p => a (e.symm p.1, p.2), by simpa using (W.K_equiv_invariant morphism_evaluation_at_points e fun p => a (e.symm p.1, p.2)).symm⟩
  exact fun x hx z hz => h x (sub hx) z (sub hz)

theorem transfer_indexed_family_kernel (h_intro_var_4 : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) {z} (morphism_evaluation_at_points : R.indexed_family_independence Z z) (hZ' : R.indexed_family_independence Z' z)
    (h : W.sieve_construction_estimates 𝔭 (Set.range (W.K Z))) : W.sieve_construction_estimates 𝔭 (Set.range (W.K Z')) := by
  obtain ⟨g, hg⟩ := W.mem_inv_x morphism_evaluation_at_points.1 hZ'.1 (morphism_evaluation_at_points.congr_right_2 hZ')
  exact W.equivariant_indexed_family_kernel h_intro_var_4 (hg (fun α _ v => v α) fun α => ⟨_, morphism_evaluation_at_points.implies_pointwise α⟩) h

theorem pair_construction_from_growth {Z : Fin 2 → indexed_integer_family_abbrev} {z} (morphism_evaluation_at_points : R.indexed_family_independence Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) : good_tuple_structure_truncated_gauge_approximation R ![Z 0 + Z 1, Z 0] := by
  have size : R.distribution_approximation (Z 0 + (1 : integer_sequences) • Z 1) (z 0) := morphism_evaluation_at_points.update_preserves_measure_minkowski_constructions zero_ne_one (by simpa using hz)
  have eval_succ_poly := (good_tuple_structure_truncated_gauge_approximation.is_good_family_intro morphism_evaluation_at_points).eval_succ_poly (α := 1) (γ := 0) one_ne_zero (β := 1) (χ := 1) (ultrafilter_growth_data.const_ultrafilter_limit_independence 1)
    (.of_forall fun _ => one_ne_zero) ⟨z 0, by rwa [add_comm, one_smul _ (Z 0)]⟩
  convert eval_succ_poly.comp (Equiv.swap 0 1).toEmbedding using 1
  funext α
  fin_cases α <;> simp [add_comm]

theorem pair_transfer (h_intro_var_4 : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) {Z Z' : Fin 2 → indexed_integer_family_abbrev} {z} (morphism_evaluation_at_points : R.indexed_family_independence Z z) (hZ' : R.indexed_family_independence Z' z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i))
    (h : W.sieve_construction_estimates 𝔭 (Set.range (W.K ![Z 0 + Z 1, Z 0]))) : W.sieve_construction_estimates 𝔭 (Set.range (W.K ![Z' 0 + Z' 1, Z' 0])) := by
  obtain ⟨g, hg⟩ := W.mem_inv_x morphism_evaluation_at_points.1 hZ'.1 (morphism_evaluation_at_points.congr_right_2 hZ')
  have form : ∀ Y : Fin 2 → indexed_integer_family_abbrev, (fun γ i ω => ![fun _ v => v 0 + v 1, fun _ (v : Fin 2 → ℤ) => v 0] γ i
      fun α => Y α i ω) = ![Y 0 + Y 1, Y 0] := fun Y => by
    funext γ
    fin_cases γ <;> rfl
  have move := hg ![fun _ v => v 0 + v 1, fun _ v => v 0] (by
    simpa only [fun γ => congrFun (form Z) γ] using (pair_construction_from_growth morphism_evaluation_at_points hz).1)
  rw [form, form] at move
  exact W.equivariant_indexed_family_kernel h_intro_var_4 move h

section Step
variable [DecidableEq σ] [DecidableEq τ] {α γ : σ} {u : integer_sequences}

def nu_invariance_under_update_indexed_family_kernel (𝔭 : place_type_measure_minkowski_constructions) (u : integer_sequences) (Z : σ → indexed_integer_family_abbrev) (α γ : σ) : Prop :=
  ∀ a, interleave_condition (fun j => a (α, j)) (fun j => a (γ, j)) →
    W.ν 𝔭 (W.K (Function.update Z α (Z α + u • Z γ)) a) = W.ν 𝔭 (W.K Z a)

theorem good_tuple_structure_truncated_gauge_approximation.update_preserves_indexed_family_kernel (morphism_evaluation_at_points : good_tuple_structure_truncated_gauge_approximation R Z) (kernel_nonzero_3 : α ≠ γ) (hs : ∃ y, R.distribution_approximation (Z α + u • Z γ) y) :
    good_tuple_structure_truncated_gauge_approximation R (Function.update Z α (Z α + u • Z γ)) := by
  simpa only [one_smul] using morphism_evaluation_at_points.eval_succ_poly kernel_nonzero_3 (β := 1) (χ := u) (ultrafilter_growth_data.const_ultrafilter_limit_independence 1) (.of_forall fun _ => one_ne_zero)
    (by simpa only [one_smul] using hs)

omit [DecidableEq σ] in
theorem kernel_equality (morphism_evaluation_at_points : good_tuple_structure_truncated_gauge_approximation R Z) (hZ' : good_tuple_structure_truncated_gauge_approximation R Z') (a) : norm_from_origin (W.K Z' a) = norm_from_origin (W.K Z a) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, normed_lattice_class.rep_norm_squared, normed_lattice_class.rep_norm_squared, W.K_inner_product_formula morphism_evaluation_at_points, W.K_inner_product_formula hZ']

theorem nu_invariance_from_dense (h_intro_var_4 : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) (morphism_evaluation_at_points : good_tuple_structure_truncated_gauge_approximation R Z) (kernel_nonzero_3 : α ≠ γ) (hs : ∃ y, R.distribution_approximation (Z α + u • Z γ) y)
    {T : Set (σ × Fin R.n → ℝ≥0)} (hT : {a | interleave_condition (fun j => a (α, j)) fun j => a (γ, j)} ⊆ closure T)
    (h : ∀ a ∈ T, W.ν 𝔭 (W.K (Function.update Z α (Z α + u • Z γ)) a) = W.ν 𝔭 (W.K Z a)) :
    W.nu_invariance_under_update_indexed_family_kernel 𝔭 u Z α γ := fun _ ha => by
  have ν : Continuous (W.ν 𝔭) := (LipschitzWith.mk_one fun x y => W.lipschitz_2 𝔭 x y h_intro_var_4).continuous
  exact closure_minimal h
    (isClosed_eq (ν.comp (W.K_continuous (morphism_evaluation_at_points.update_preserves_indexed_family_kernel kernel_nonzero_3 hs))) (ν.comp (W.K_continuous morphism_evaluation_at_points))) (hT ha)

theorem reindex_indexed_family_kernel_3 (morphism_evaluation_at_points : good_tuple_structure_truncated_gauge_approximation R Z) (e : τ ≃ σ) {α γ : τ} (kernel_nonzero_3 : α ≠ γ)
    (hs : ∃ y, R.distribution_approximation (Z (e α) + u • Z (e γ)) y) (h : W.nu_invariance_under_update_indexed_family_kernel 𝔭 u Z (e α) (e γ)) :
    W.nu_invariance_under_update_indexed_family_kernel 𝔭 u (Z ∘ e) α γ := fun a ha => by
  have step := h (fun p => a (e.symm p.1, p.2)) (by simpa using ha)
  rw [← W.K_equiv_invariant morphism_evaluation_at_points e, ← W.K_equiv_invariant (morphism_evaluation_at_points.update_preserves_indexed_family_kernel (e.injective.ne kernel_nonzero_3) hs) e,
    Function.update_comp_eq_of_injective _ e.injective] at step
  simpa using step

theorem substitution_preserves_condition (h_intro_var_4 : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) {z} (morphism_evaluation_at_points : R.indexed_family_independence Z z) (hZ' : R.indexed_family_independence Z' z) (kernel_nonzero_3 : α ≠ γ)
    (hs : ∃ y, R.distribution_approximation (Z α + u • Z γ) y) (h : W.nu_invariance_under_update_indexed_family_kernel 𝔭 u Z α γ) : W.nu_invariance_under_update_indexed_family_kernel 𝔭 u Z' α γ := fun a ha => by
  obtain ⟨g, hg⟩ := W.mem_inv_x morphism_evaluation_at_points.1 hZ'.1 (morphism_evaluation_at_points.congr_right_2 hZ')
  have form : ∀ Y : σ → indexed_integer_family_abbrev, (fun δ i ω => (fun δ i (v : σ → ℤ) => if δ = α then v α + u i * v γ else v δ) δ i
      fun β => Y β i ω) = Function.update Y α (Y α + u • Y γ) := fun Y => by
    funext δ i ω
    by_cases hδ : δ = α <;> simp [hδ]
  have move := hg (fun δ i v => if δ = α then v α + u i * v γ else v δ) (by
    simpa only [← form Z] using ((good_tuple_structure_truncated_gauge_approximation.is_good_family_intro morphism_evaluation_at_points).update_preserves_indexed_family_kernel kernel_nonzero_3 hs).1) a
  have T_r_determine_point : g • W.K Z a = W.K Z' a := hg (fun δ _ v => v δ) (fun δ => ⟨_, morphism_evaluation_at_points.implies_pointwise δ⟩) a
  rw [form, form] at move
  rw [← move, ← T_r_determine_point, W.nu_equivariant _ _ _ h_intro_var_4, W.nu_equivariant _ _ _ h_intro_var_4, h a ha]
end Step

theorem norm_bound_inequality_indexed_family_kernel (h_intro_var_4 : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) {z₀ G_C_H_product_vanishing x₀ xs c : W.X} {e : ℝ} (hn : norm_from_origin G_C_H_product_vanishing = norm_from_origin z₀) (hx : norm_from_origin x₀ ≤ norm_from_origin z₀)
    (h₀ : dist x₀ z₀ ≤ e) (hs : dist xs G_C_H_product_vanishing ≤ e) (hc : dist z₀ c ≤ e) (derivation_valuation_transfer_from_hypotheses : norm_from_origin c ≤ norm_from_origin z₀)
    (h : norm_from_origin x₀ ^ 2 - dist c x₀ * norm_from_origin x₀ ≤ W.eval_right_branch 𝔭 xs (W.ν 𝔭 c)) :
    norm_from_origin z₀ ^ 2 - 6 * e * norm_from_origin z₀ ≤ W.eval_right_branch 𝔭 G_C_H_product_vanishing (W.ν 𝔭 z₀) := by
  have he : 0 ≤ e := dist_nonneg.trans hc
  have hz : 0 ≤ norm_from_origin z₀ := dist_nonneg
  have low : norm_from_origin z₀ - e ≤ norm_from_origin x₀ := by
    linarith [dist_triangle_left z₀ 0 x₀]
  have of_target : dist c x₀ * norm_from_origin x₀ ≤ 2 * e * norm_from_origin z₀ :=
    mul_le_mul (by linarith [dist_triangle_left c x₀ z₀, dist_comm x₀ z₀]) hx dist_nonneg (by positivity)
  have h_joint_bound := W.joint_bound h_intro_var_4 xs G_C_H_product_vanishing (W.ν 𝔭 c)
  have point := W.seminorm_lipschitz_bound h_intro_var_4 G_C_H_product_vanishing (W.ν 𝔭 c) (W.ν 𝔭 z₀)
  rw [W.dist_eq_norm_origin _ _ h_intro_var_4] at h_joint_bound
  rw [hn] at point
  have e₁ : dist xs G_C_H_product_vanishing * norm_from_origin c ≤ e * norm_from_origin z₀ := mul_le_mul hs derivation_valuation_transfer_from_hypotheses dist_nonneg he
  have e₂ : norm_from_origin z₀ * dist (W.ν 𝔭 c) (W.ν 𝔭 z₀) ≤ norm_from_origin z₀ * e :=
    mul_le_mul_of_nonneg_left ((W.lipschitz_2 𝔭 c z₀ h_intro_var_4).trans ((dist_comm c z₀).trans_le hc)) hz
  nlinarith [sq_nonneg (norm_from_origin x₀ - norm_from_origin z₀), mul_le_mul_of_nonneg_left low hz]

end cone_framework
end entropy_decomposition_determinant.measure_minkowski_constructions
