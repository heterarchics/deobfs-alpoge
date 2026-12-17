module

public import Proofs.p_adic_cone_construction
public import Proofs.probabilistic_independence_bounds_5
import Proofs.cone_decomposition_validity
import Proofs.cone_construction_properties
import Proofs.cone_cross_entropy_bound
import Proofs.normed_cone_structure
import Proofs.geodesic_convexity_inequality
import Proofs.inner_product_boxplus_ops
import Proofs.finset_sum_cone_lemmas
import Proofs.filtration_complement_evaluation
import Proofs.independence_factorization
import Proofs.independent_family_props

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.truncation_cone_approximation.measurability_independence_algebra
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space

section Geometry
variable {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X]

private theorem add_right_lipschitz_measurability_independence_algebra (g : X) : LipschitzWith 1 fun x : X => x ⊞₂ g := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have := op_lipschitz x g y g
  simp only [dist_self, add_zero] at this
  simpa using this

private theorem cancel_add_on_compact {𝒦 : Set X} (cone_indep_bounds : convex_hull_like_set 𝒦) {e f f' g : X} (he : e ∈ 𝒦) (hf' : f' ∈ 𝒦)
    (hg : g ∈ 𝒦) (hfg : f ⊞₂ g = f' ⊞₂ g) (hn : norm_from_origin f = norm_from_origin f') (hef : inner_product_form e f = inner_product_form e f') :
    e ⊞₂ f ⊞₂ g = e ⊞₂ (f' ⊞₂ g) := by
  have a1 : inner_product_form (e ⊞₂ g) (f' ⊞₂ g) = inner_product_form e f' + inner_product_form e g + inner_product_form f' g + inner_product_form g g := by
    rw [cone_indep_bounds.add _ hf' _ hg _ (cone_indep_bounds.box _ he _ hg), inner_symm_normed_cone_structure _ f', inner_symm_normed_cone_structure _ g, cone_indep_bounds.add _ he _ hg _ hf',
      cone_indep_bounds.add _ he _ hg _ hg, inner_symm_normed_cone_structure f' e, inner_symm_normed_cone_structure f' g, inner_symm_normed_cone_structure g e]
    ring
  have a2 : inner_product_form e (f' ⊞₂ g) = inner_product_form e f' + inner_product_form e g := cone_indep_bounds.add _ hf' _ hg _ he
  have h_inner_product_eq : inner_product_form f g = inner_product_form f' g := by
    have h1 := norm_sq_expansion f g
    rw [hfg, norm_sq_expansion, hn] at h1
    linarith
  have hd : dist (e ⊞₂ g) (f ⊞₂ g) = dist e f := by
    rw [hfg]
    have s1 := dist_sq_expansion_normed_cone_structure (e ⊞₂ g) (f' ⊞₂ g)
    have s2 := dist_sq_expansion_normed_cone_structure e f
    rw [norm_sq_expansion, norm_sq_expansion, a1, ← norm_sq_eq_sq_norm g] at s1
    rw [hn, hef] at s2
    have : dist (e ⊞₂ g) (f' ⊞₂ g) ^ 2 = dist e f ^ 2 := by rw [s1, s2]; ring
    exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 this
  have hm := geodesic_commutes_with_lipschitz_isometry (add_right_lipschitz_measurability_independence_algebra g) hd (t := 1 / 2) (by norm_num)
  have hm' : ((1 / 2 : ℝ≥0) • (e ⊞₂ f)) ⊞₂ g = (1 / 2 : ℝ≥0) • ((e ⊞₂ g) ⊞₂ (f' ⊞₂ g)) := by
    have m1 : convex_comb_preserved e f (1 / 2) = (1 / 2 : ℝ≥0) • (e ⊞₂ f) := by rw [← midpoint_eq_half_midpoint_sum]; rfl
    have double_poly_map : convex_comb_preserved (e ⊞₂ g) (f ⊞₂ g) (1 / 2) = (1 / 2 : ℝ≥0) • ((e ⊞₂ g) ⊞₂ (f ⊞₂ g)) := by
      rw [← midpoint_eq_half_midpoint_sum]; rfl
    rw [m1, double_poly_map, hfg] at hm
    exact hm
  have hq : inner_product_form (e ⊞₂ f) g = inner_product_form e g + inner_product_form f g := by
    have h1 := congrArg (fun x => norm_from_origin x ^ 2) hm'
    simp only [norm_sq_expansion, norm_smul_nnreal, inner_smul_left_nnreal, mul_pow] at h1
    rw [a1, norm_sq_eq_sq_norm g] at h1
    have hn2 : norm_from_origin f ^ 2 = norm_from_origin f' ^ 2 := by rw [hn]
    push_cast at h1
    rw [h_inner_product_eq]
    linarith
  refine op_characterization ?_ ?_
  · refine le_of_eq ((pow_left_inj₀ (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _) two_ne_zero).1 ?_)
    rw [norm_sq_expansion, norm_sq_expansion, norm_sq_expansion, norm_sq_expansion, a2, hq, hn, hef, h_inner_product_eq]
    ring
  · have choice_2_aI1_n1_le_k0_2T : inner_product_form e (e ⊞₂ f) + inner_product_form e g ≤ inner_product_form (e ⊞₂ f ⊞₂ g) e := by
      rw [inner_symm_normed_cone_structure _ e]; exact additive_pairing e _ g
    have choice_a_n1_bound : inner_product_form (f' ⊞₂ g) (e ⊞₂ f) + inner_product_form (f' ⊞₂ g) g ≤ inner_product_form (e ⊞₂ f ⊞₂ g) (f' ⊞₂ g) := by
      rw [inner_symm_normed_cone_structure _ (f' ⊞₂ g)]; exact additive_pairing _ _ g
    have card_le_two_pow_T : inner_product_form (e ⊞₂ f) f + inner_product_form (e ⊞₂ f) g ≤ inner_product_form (f' ⊞₂ g) (e ⊞₂ f) := by
      rw [← hfg, inner_symm_normed_cone_structure (f ⊞₂ g)]; exact additive_pairing _ f g
    have c1 : inner_product_form e (e ⊞₂ f) = norm_from_origin e ^ 2 + inner_product_form e f := inner_product_identities.inner_op_left e f
    have c2 : inner_product_form (e ⊞₂ f) f = norm_from_origin f ^ 2 + inner_product_form f e := by
      rw [inner_symm_normed_cone_structure, op_commutativity]; exact inner_product_identities.inner_op_left f e
    have matrix_divisibility_implies_subspace_preservation : inner_product_form (f' ⊞₂ g) g = norm_from_origin g ^ 2 + inner_product_form g f := by
      rw [← hfg, inner_symm_normed_cone_structure, op_commutativity]; exact inner_product_identities.inner_op_left g f
    rw [norm_sq_expansion, norm_sq_expansion, a2]
    rw [hq] at card_le_two_pow_T
    have hn2 : norm_from_origin f ^ 2 = norm_from_origin f' ^ 2 := by rw [hn]
    have i_two_ge_one := inner_symm_normed_cone_structure f e
    have alpha_plus_three_le_two_pow_i_two := inner_symm_normed_cone_structure g f
    linarith

end Geometry

section bounded_coefficient_condition_additive_combinatorics_sieve

private theorem subtraction_preserves_property {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n a) {c : ℝ → ℝ≥0}
    (hc : Measurable c) : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n fun i μ => a i μ - c μ := by
  obtain ⟨m, ⟨B, hB⟩, d, z⟩ := ha
  refine ⟨fun i => (m i).sub hc, ⟨B, fun i μ => tsub_le_self.trans (hB i μ)⟩,
    fun i μ => tsub_le_tsub_right (d i μ) _, fun i hi => ?_⟩
  funext μ
  simp [z i hi]

private theorem min_measurable_preserves_class {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n a) {c : ℝ → ℝ≥0}
    (hc : Measurable c) : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n fun i μ => min (a i μ) (c μ) := by
  obtain ⟨m, ⟨B, hB⟩, d, z⟩ := ha
  refine ⟨fun i => (m i).min hc, ⟨B, fun i μ => (min_le_left _ _).trans (hB i μ)⟩,
    fun i μ => min_le_min_right _ (d i μ), fun i hi => ?_⟩
  funext μ
  simp [z i hi]

variable {a b c : ℝ≥0}

private theorem max_min_identities (bound_monotone_exponent : b - c ≤ a - c) (h_equiv_2 : min a c ≤ min b c) :
    max a b = a - c + min b c ∧ min a b = b - c + min a c ∧ (a - c) * min a c = (a - c) * min b c ∧
      (b - c) * min b c = (b - c) * min a c := by
  rcases le_total c a with h | h
  · have hcb : c ≤ b := by rw [min_eq_right h] at h_equiv_2; exact (le_min_iff.1 h_equiv_2).1
    have hba : b ≤ a := (tsub_le_tsub_iff_right h).1 bound_monotone_exponent
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [max_eq_left hba, min_eq_right hba, min_eq_right hcb, min_eq_right h,
      tsub_add_cancel_of_le h, tsub_add_cancel_of_le hcb]
  · have hbc : b ≤ c := by rw [tsub_eq_zero_of_le h] at bound_monotone_exponent; exact tsub_eq_zero_iff_le.1 (le_zero_iff.1 bound_monotone_exponent)
    have hab : a ≤ b := by rw [min_eq_left h, min_eq_left hbc] at h_equiv_2; exact h_equiv_2
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [max_eq_right hab, min_eq_left hab, min_eq_left hbc, min_eq_left h,
      tsub_eq_zero_of_le h, tsub_eq_zero_of_le hbc]

end bounded_coefficient_condition_additive_combinatorics_sieve

section Cones
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem surjective_image_preserves_independence {Γ₀ Γ₁ : Type} [Fintype Γ₀] [Fintype Γ₁] [AddCommGroup Γ₀] [AddCommGroup Γ₁]
    {X : product_finite_type → Γ₀} (hX : uniform_random_variable X) (f : Γ₀ →+ Γ₁) (hf : Function.Surjective f) {Y : product_finite_type → Γ₁}
    (hY : ∀ ω, Y ω = f (X ω)) : uniform_random_variable Y := by
  have finite_set_x : Y = f ∘ X := funext hY
  rw [finite_set_x]
  exact hX.comp (surjective_add_hom_is_measurable f hf)

private theorem independence_fiberwise {X Y : product_finite_type → σ → ZMod (p ^ n)} (h : uniform_random_variable (shifted_pair X Y)) (α : σ) :
    uniform_random_variable (shifted_pair (fun ω => X ω α) fun ω => Y ω α) :=
  h.comp (surjective_add_hom_is_measurable ((Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α).prodMap
    (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α)) fun q => ⟨(fun _ => q.1, fun _ => q.2), rfl⟩)

private theorem independence_sum_elim {X Y : product_finite_type → σ → ZMod (p ^ n)} (h : uniform_random_variable (shifted_pair X Y)) :
    uniform_random_variable fun ω (x : σ ⊕ σ) => Sum.elim (X ω) (Y ω) x :=
  h.comp (equiv_is_valid (Equiv.sumArrowEquivProdArrow σ σ (ZMod (p ^ n))).symm)

private theorem indep_fst {X Y : product_finite_type → σ → ZMod (p ^ n)} (h : uniform_random_variable (shifted_pair X Y)) : uniform_random_variable X :=
  surjective_image_preserves_independence h (AddMonoidHom.fst (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n))) (fun x => ⟨(x, 0), rfl⟩)
    fun _ => rfl

private theorem common_cone_for_pair {X Y : product_finite_type → σ → ZMod (p ^ n)} (h : uniform_random_variable (shifted_pair X Y)) :
    ∃ ℒ : Set W.M.F, convex_hull_like_set ℒ ∧
      (∀ α (a : ℕ → ℝ → ℝ≥0), additive_combinatorics_sieve.decreasing_truncated_sequence_prop n a → additive_combinatorics_sieve.mollifier_function_construction S n a (fun ω => X ω α) ∈ ℒ) ∧
      (∀ α (a : ℕ → ℝ → ℝ≥0), additive_combinatorics_sieve.decreasing_truncated_sequence_prop n a → additive_combinatorics_sieve.mollifier_function_construction S n a (fun ω => Y ω α) ∈ ℒ) ∧
      kernel_quotient_path_construction W X ∈ ℒ ∧ kernel_quotient_path_construction W Y ∈ ℒ := by
  obtain ⟨ℒ, convex_set_exists, hmem, -, -⟩ := S.existence_orthogonal_cone_family (E := fun x ω => Sum.elim (X ω) (Y ω) x) (independence_sum_elim h)
  have hX : uniform_random_variable X := indep_fst h
  have hY : uniform_random_variable Y := surjective_image_preserves_independence h (AddMonoidHom.snd (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n)))
    (fun x => ⟨(0, x), rfl⟩) fun _ => rfl
  refine ⟨ℒ, convex_set_exists, fun α a ha => hmem (Sum.inl α) _ (additive_combinatorics_sieve.Cone.cone_construction_forms_cone S ha),
    fun α a ha => hmem (Sum.inr α) _ (additive_combinatorics_sieve.Cone.cone_construction_forms_cone S ha), ?_, ?_⟩
  · rw [indep_conditional_expectation_factorization (e := fun α ω => X ω α) hX Finset.univ fun ω ω' => by simp [funext_iff]]
    exact convex_set_exists.finsum_mem_cone fun α _ => hmem (Sum.inl α) _ (Cone.gen (Or.inr (Or.inr rfl)))
  · rw [indep_conditional_expectation_factorization (e := fun α ω => Y ω α) hY Finset.univ fun ω ω' => by simp [funext_iff]]
    exact convex_set_exists.finsum_mem_cone fun α _ => hmem (Sum.inr α) _ (Cone.gen (Or.inr (Or.inr rfl)))

omit [W.IsDense] [DecidableEq σ] in
private theorem cone_membership_in_sigma_algebra {ℒ : Set W.M.F} (convex_set_exists : convex_hull_like_set ℒ) {X : product_finite_type → σ → ZMod (p ^ n)}
    (hm : ∀ α (a : ℕ → ℝ → ℝ≥0), additive_combinatorics_sieve.decreasing_truncated_sequence_prop n a → additive_combinatorics_sieve.mollifier_function_construction S n a (fun ω => X ω α) ∈ ℒ)
    {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (a α)) : additive_combinatorics_sieve.Cone.cone_module_from_family S n a X ∈ ℒ :=
  convex_set_exists.finsum_mem_cone fun α _ => hm α _ (ha α)

private theorem linear_combination_cone_equality {a b : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (a α))
    (hb : ∀ α, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (b α)) (hab : ∀ α m, ∀ μ ∈ open_interval_one_to_p p, a α m μ ≤ b α m μ)
    {X Y Z : product_finite_type → σ → ZMod (p ^ n)} (β : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n))
    (one_point_weighted_sum_probabilistic_independence_bounds : ∀ ω α, Z ω α = β * X ω α + χ * Y ω α) (hXY : uniform_random_variable (shifted_pair X Y)) (morphism_eq_z : uniform_random_variable (shifted_pair Z Y)) :
    additive_combinatorics_sieve.Cone.cone_module_from_family S n a Z ⊞₂ additive_combinatorics_sieve.Cone.cone_module_from_family S n b Y = additive_combinatorics_sieve.Cone.cone_module_from_family S n a X ⊞₂ additive_combinatorics_sieve.Cone.cone_module_from_family S n b Y := by
  obtain ⟨ℒ, convex_set_exists, hX, hY, -⟩ := common_cone_for_pair S hXY
  obtain ⟨ℒ', cone_decomp, hZ', hY', -⟩ := common_cone_for_pair S morphism_eq_z
  simp only [additive_combinatorics_sieve.Cone.cone_module_from_family]
  rw [← cone_decomp.finset_sum_distributes (fun α _ => hZ' α _ (ha α)) (fun α _ => hY' α _ (hb α)),
    ← convex_set_exists.finset_sum_distributes (fun α _ => hX α _ (ha α)) (fun α _ => hY α _ (hb α))]
  refine finset_sum_congr_modular_pair_constructions fun α _ => ?_
  have hle : ∀ m, ∀ μ ∈ open_interval_one_to_p p, a α (m + ((0 : Fin 2) : ℕ)) μ ≤ b α m μ := fun m μ hμ => by
    simpa using hab α m μ hμ
  have key := additive_combinatorics_sieve.Cone.cone_shift_invariance_cone_evaluation_decomposition S (ha α) (hb α) 0 hle β χ (independence_fiberwise hXY α)
  have hz : (fun ω => Z ω α) = fun ω => β * X ω α + (p : ZMod (p ^ n)) ^ ((0 : Fin 2) : ℕ) * χ * Y ω α := by
    funext ω
    simp [one_point_weighted_sum_probabilistic_independence_bounds]
  rw [hz]
  exact key

private theorem cone_sum_elim_decomposition {a b : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (a α))
    (hb : ∀ α, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (b α)) {X Y : product_finite_type → σ → ZMod (p ^ n)} (h : uniform_random_variable (shifted_pair X Y)) :
    additive_combinatorics_sieve.Cone.cone_module_from_family S n (Sum.elim a b) (fun ω => Sum.elim (X ω) (Y ω)) =
      additive_combinatorics_sieve.Cone.cone_module_from_family S n a X ⊞₂ additive_combinatorics_sieve.Cone.cone_module_from_family S n b Y :=
  additive_combinatorics_sieve.Cone.sum_type_decomposition S (by rintro (α | α); exacts [ha α, hb α]) (independence_sum_elim h)

private theorem cone_pairing_formula {a b a' b' : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (a α))
    (hb : ∀ α, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (b α)) (ha' : ∀ α, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (a' α)) (hb' : ∀ α, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (b' α))
    {X Y : product_finite_type → σ → ZMod (p ^ n)} (h : uniform_random_variable (shifted_pair X Y)) :
    inner_product_form (additive_combinatorics_sieve.Cone.cone_module_from_family S n a X ⊞₂ additive_combinatorics_sieve.Cone.cone_module_from_family S n b Y) (additive_combinatorics_sieve.Cone.cone_module_from_family S n a' X ⊞₂ additive_combinatorics_sieve.Cone.cone_module_from_family S n b' Y) =
      ∑ α, additive_combinatorics_sieve.Cone.cross_sum_p_adic p n (a α) (a' α) + ∑ α, additive_combinatorics_sieve.Cone.cross_sum_p_adic p n (b α) (b' α) := by
  have hs : ∀ x, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (Sum.elim a b x) := by rintro (α | α); exacts [ha α, hb α]
  have hs' : ∀ x, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (Sum.elim a' b' x) := by rintro (α | α); exacts [ha' α, hb' α]
  rw [← cone_sum_elim_decomposition S ha hb h, ← cone_sum_elim_decomposition S ha' hb' h,
    additive_combinatorics_sieve.Cone.transform_inner_product_formula S (A := Sum.elim a b) (B := Sum.elim a' b') hs hs' (independence_sum_elim h), Fintype.sum_sum_type]
  rfl

omit [W.IsDense] [DecidableEq σ] in
private theorem cone_val_eq_of_pointwise_eq {a b : σ → ℕ → ℝ → ℝ≥0} (h : ∀ α m, ∀ μ ∈ open_interval_one_to_p p, a α m μ = b α m μ)
    (X : product_finite_type → σ → ZMod (p ^ n)) : additive_combinatorics_sieve.Cone.cone_module_from_family S n a X = additive_combinatorics_sieve.Cone.cone_module_from_family S n b X := by
  unfold additive_combinatorics_sieve.Cone.cone_module_from_family additive_combinatorics_sieve.mollifier_function_construction
  refine finset_sum_congr_modular_pair_constructions fun α _ => finset_sum_congr_modular_pair_constructions fun m _ => ?_
  congr 1
  funext μ
  simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator]
  split_ifs with hμ
  · simp [h α m μ hμ, h α (m + 1) μ hμ]
  · rfl

omit [W.IsDense] [DecidableEq σ] in
private theorem cone_prod_eq_of_mul_eq {a b b' : ℕ → ℝ → ℝ≥0} (h : ∀ i, ∀ μ ∈ open_interval_one_to_p p, a i μ * b i μ = a i μ * b' i μ) :
    additive_combinatorics_sieve.Cone.cross_sum_p_adic p n a b = additive_combinatorics_sieve.Cone.cross_sum_p_adic p n a b' := by
  unfold additive_combinatorics_sieve.Cone.cross_sum_p_adic
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold inner_product_module_map_teichmuller
  congr 1
  funext μ
  simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator]
  split_ifs with hμ
  · exact_mod_cast h i μ hμ
  · simp

end Cones

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

theorem cone_max_min_distributivity (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) {ξ₁ ξ₂ : σ → ℕ → ℝ → ℝ≥0} (h₁ : ∀ α, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (ξ₁ α))
    (h₂ : ∀ α, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (ξ₂ α)) {K : ℝ≥0} (hK₁ : ∀ α i, ∀ μ ∈ open_interval_one_to_p p, ξ₁ α i μ ≤ K)
    (hK₂ : ∀ α i, ∀ μ ∈ open_interval_one_to_p p, ξ₂ α i μ ≤ K) {c : σ → ℝ → ℝ≥0} (hc : ∀ α, Measurable (c α))
    (bound_monotone_exponent : ∀ α i, ∀ μ ∈ open_interval_one_to_p p, ξ₂ α i μ - c α μ ≤ ξ₁ α i μ - c α μ)
    (h_equiv_2 : ∀ α i, ∀ μ ∈ open_interval_one_to_p p, min (ξ₁ α i μ) (c α μ) ≤ min (ξ₂ α i μ) (c α μ))
    {A Δ : product_finite_type → σ → ZMod (p ^ n)} (h_parity_bound : uniform_random_variable (shifted_pair A Δ)) :
    (additive_combinatorics_sieve.Cone.cone_module_from_family S n ξ₁ A ⊞₂ additive_combinatorics_sieve.Cone.cone_module_from_family S n ξ₂ (fun ω => A ω - Δ ω)) ⊞₂ K • kernel_quotient_path_construction W Δ =
      additive_combinatorics_sieve.Cone.cone_module_from_family S n (fun α i μ => max (ξ₁ α i μ) (ξ₂ α i μ)) A ⊞₂
        (additive_combinatorics_sieve.Cone.cone_module_from_family S n (fun α i μ => min (ξ₁ α i μ) (ξ₂ α i μ)) Δ ⊞₂ K • kernel_quotient_path_construction W Δ) := by
  classical
  obtain ⟨e₁, he₁⟩ : ∃ e : σ → ℕ → ℝ → ℝ≥0, e = fun α i μ => ξ₁ α i μ - c α μ := ⟨_, rfl⟩
  obtain ⟨f₁, hf₁⟩ : ∃ f : σ → ℕ → ℝ → ℝ≥0, f = fun α i μ => min (ξ₁ α i μ) (c α μ) := ⟨_, rfl⟩
  obtain ⟨e₂, he₂⟩ : ∃ e : σ → ℕ → ℝ → ℝ≥0, e = fun α i μ => ξ₂ α i μ - c α μ := ⟨_, rfl⟩
  obtain ⟨f₂, hf₂⟩ : ∃ f : σ → ℕ → ℝ → ℝ≥0, f = fun α i μ => min (ξ₂ α i μ) (c α μ) := ⟨_, rfl⟩
  have h_decreasing_seq_prop_2 : ∀ α, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (e₁ α) := by rw [he₁]; exact fun α => subtraction_preserves_property (h₁ α) (hc α)
  have decreasing_seq_prop_3 : ∀ α, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (f₁ α) := by rw [hf₁]; exact fun α => min_measurable_preserves_class (h₁ α) (hc α)
  have h_decreasing_seq_2 : ∀ α, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (e₂ α) := by rw [he₂]; exact fun α => subtraction_preserves_property (h₂ α) (hc α)
  have decreasing_seq_prop : ∀ α, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (f₂ α) := by rw [hf₂]; exact fun α => min_measurable_preserves_class (h₂ α) (hc α)
  set B : product_finite_type → σ → ZMod (p ^ n) := fun ω => A ω - Δ ω with hB
  let fst_hom_x := AddMonoidHom.fst (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n))
  let add_hom_snd := AddMonoidHom.snd (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n))
  have h_proper_analytic_54 : uniform_random_variable (shifted_pair A B) := surjective_image_preserves_independence h_parity_bound (fst_hom_x.prod (fst_hom_x - add_hom_snd))
    (by rintro ⟨u, v⟩; exact ⟨(u, u - v), by simp [fst_hom_x, add_hom_snd]⟩) fun ω => by simp [shifted_pair, fst_hom_x, add_hom_snd, hB]
  have h_mem_8 : uniform_random_variable (shifted_pair B A) := surjective_image_preserves_independence h_parity_bound ((fst_hom_x - add_hom_snd).prod fst_hom_x)
    (by rintro ⟨u, v⟩; exact ⟨(v, v - u), by simp [fst_hom_x, add_hom_snd]⟩) fun ω => by simp [shifted_pair, fst_hom_x, add_hom_snd, hB]
  have proper_analytic_data_10 : uniform_random_variable (shifted_pair Δ A) := surjective_image_preserves_independence h_parity_bound (add_hom_snd.prod fst_hom_x)
    (by rintro ⟨u, v⟩; exact ⟨(v, u), by simp [fst_hom_x, add_hom_snd]⟩) fun ω => by simp [shifted_pair, fst_hom_x, add_hom_snd]
  have h_shifted_proper_2 : uniform_random_variable (shifted_pair Δ B) := surjective_image_preserves_independence h_parity_bound (add_hom_snd.prod (fst_hom_x - add_hom_snd))
    (by rintro ⟨u, v⟩; exact ⟨(u + v, u), by simp [fst_hom_x, add_hom_snd]⟩) fun ω => by simp [shifted_pair, fst_hom_x, add_hom_snd, hB]
  have proper_analytic_action_8 : uniform_random_variable (shifted_pair B Δ) := surjective_image_preserves_independence h_parity_bound ((fst_hom_x - add_hom_snd).prod add_hom_snd)
    (by rintro ⟨u, v⟩; exact ⟨(u + v, v), by simp [fst_hom_x, add_hom_snd]⟩) fun ω => by simp [shifted_pair, fst_hom_x, add_hom_snd, hB]
  have pi_pow_mem_A : uniform_random_variable A := indep_fst h_parity_bound
  have h_prob_indep_20 : uniform_random_variable B := indep_fst h_mem_8
  have uD : uniform_random_variable Δ := indep_fst proper_analytic_data_10
  obtain ⟨basis_pair_data, basis_pair_witness, h_third_component_4, h_basis_relation_2, -, -⟩ := common_cone_for_pair S h_proper_analytic_54
  obtain ⟨h_basis, h_basis_pair_rel, basis_relation_component, h_relation, -, h_30⟩ := common_cone_for_pair S h_parity_bound
  obtain ⟨h_basis_pair, h_basis_relation, basis_pair_prop, basis_pair_relation, h_basis_relation_3, -⟩ := common_cone_for_pair S h_shifted_proper_2
  have hG₂ : K • kernel_quotient_path_construction W Δ ∈ h_basis := h_basis_pair_rel.smul K _ h_30
  have g3_exists : K • kernel_quotient_path_construction W Δ ∈ h_basis_pair := h_basis_relation.smul K _ h_basis_relation_3
  have h_sober_point : additive_combinatorics_sieve.Cone.cone_module_from_family S n ξ₁ A = additive_combinatorics_sieve.Cone.cone_module_from_family S n e₁ A ⊞₂ additive_combinatorics_sieve.Cone.cone_module_from_family S n f₁ A := by
    rw [← additive_combinatorics_sieve.Cone.additive_rational_approximation_construction S h_decreasing_seq_prop_2 decreasing_seq_prop_3 pi_pow_mem_A]
    congr 1
    funext α i μ
    simp [he₁, hf₁, tsub_add_min]
  have term_elfqeo : additive_combinatorics_sieve.Cone.cone_module_from_family S n ξ₂ B = additive_combinatorics_sieve.Cone.cone_module_from_family S n e₂ B ⊞₂ additive_combinatorics_sieve.Cone.cone_module_from_family S n f₂ B := by
    rw [← additive_combinatorics_sieve.Cone.additive_rational_approximation_construction S h_decreasing_seq_2 decreasing_seq_prop h_prob_indep_20]
    congr 1
    funext α i μ
    simp [he₂, hf₂, tsub_add_min]
  have hq : additive_combinatorics_sieve.Cone.cone_module_from_family S n ξ₁ A ⊞₂ additive_combinatorics_sieve.Cone.cone_module_from_family S n ξ₂ B =
      (additive_combinatorics_sieve.Cone.cone_module_from_family S n e₁ A ⊞₂ additive_combinatorics_sieve.Cone.cone_module_from_family S n e₂ B) ⊞₂
        (additive_combinatorics_sieve.Cone.cone_module_from_family S n f₁ A ⊞₂ additive_combinatorics_sieve.Cone.cone_module_from_family S n f₂ B) := by
    rw [h_sober_point, term_elfqeo]
    exact basis_pair_witness.swap_additivity (cone_membership_in_sigma_algebra S basis_pair_witness h_third_component_4 h_decreasing_seq_prop_2) (cone_membership_in_sigma_algebra S basis_pair_witness h_third_component_4 decreasing_seq_prop_3) (cone_membership_in_sigma_algebra S basis_pair_witness h_basis_relation_2 h_decreasing_seq_2)
      (cone_membership_in_sigma_algebra S basis_pair_witness h_basis_relation_2 decreasing_seq_prop)
  have bilinear_form_action_on_e_j : additive_combinatorics_sieve.Cone.cone_module_from_family S n e₁ A ⊞₂ additive_combinatorics_sieve.Cone.cone_module_from_family S n e₂ B =
      additive_combinatorics_sieve.Cone.cone_module_from_family S n e₁ A ⊞₂ additive_combinatorics_sieve.Cone.cone_module_from_family S n e₂ Δ := by
    have h := linear_combination_cone_equality S h_decreasing_seq_2 h_decreasing_seq_prop_2 (fun α m μ hμ => by simp only [he₁, he₂]; exact bound_monotone_exponent α m μ hμ)
      (X := B) (Y := A) (Z := Δ) (-1) 1 (fun ω α => by simp only [hB, Pi.sub_apply, Units.val_neg, Units.val_one]; ring)
      h_mem_8 proper_analytic_data_10
    rw [op_commutativity, ← h, op_commutativity]
  have bilinear_form_action_on_f_i : additive_combinatorics_sieve.Cone.cone_module_from_family S n f₁ A ⊞₂ additive_combinatorics_sieve.Cone.cone_module_from_family S n f₂ B =
      additive_combinatorics_sieve.Cone.cone_module_from_family S n f₁ Δ ⊞₂ additive_combinatorics_sieve.Cone.cone_module_from_family S n f₂ B :=
    (linear_combination_cone_equality S decreasing_seq_prop_3 decreasing_seq_prop (fun α m μ hμ => by simp only [hf₁, hf₂]; exact h_equiv_2 α m μ hμ)
      (X := A) (Y := B) (Z := Δ) 1 (-1) (fun ω α => by simp only [hB, Pi.sub_apply, Units.val_one]; ring) h_proper_analytic_54 h_shifted_proper_2).symm
  have hff : (additive_combinatorics_sieve.Cone.cone_module_from_family S n f₁ Δ ⊞₂ additive_combinatorics_sieve.Cone.cone_module_from_family S n f₂ B) ⊞₂ K • kernel_quotient_path_construction W Δ =
      (additive_combinatorics_sieve.Cone.cone_module_from_family S n f₂ A ⊞₂ additive_combinatorics_sieve.Cone.cone_module_from_family S n f₁ Δ) ⊞₂ K • kernel_quotient_path_construction W Δ := by
    have hle := additive_combinatorics_sieve.Cone.cone_bounded_by_scalar_cone_evaluation_decomposition_2 S decreasing_seq_prop (ϱ := K)
      (fun α μ hμ => by simp only [hf₂]; exact (min_le_left _ _).trans (hK₂ α 0 μ hμ)) B Δ proper_analytic_action_8
    have hBD : (fun ω => B ω + Δ ω) = A := funext fun ω => by simp [hB]
    beta_reduce at hle
    rw [hBD] at hle
    rw [h_basis_relation.associativity_x (cone_membership_in_sigma_algebra S h_basis_relation basis_pair_prop decreasing_seq_prop_3) (cone_membership_in_sigma_algebra S h_basis_relation basis_pair_relation decreasing_seq_prop) g3_exists, ← hle,
      ← h_basis_pair_rel.associativity_x (cone_membership_in_sigma_algebra S h_basis_pair_rel h_relation decreasing_seq_prop_3) (cone_membership_in_sigma_algebra S h_basis_pair_rel basis_relation_component decreasing_seq_prop) hG₂,
      op_commutativity (additive_combinatorics_sieve.Cone.cone_module_from_family S n f₁ Δ)]
  have hn : norm_from_origin (additive_combinatorics_sieve.Cone.cone_module_from_family S n f₁ Δ ⊞₂ additive_combinatorics_sieve.Cone.cone_module_from_family S n f₂ B) =
      norm_from_origin (additive_combinatorics_sieve.Cone.cone_module_from_family S n f₂ A ⊞₂ additive_combinatorics_sieve.Cone.cone_module_from_family S n f₁ Δ) := by
    have i_two_ge_one := cone_pairing_formula S decreasing_seq_prop_3 decreasing_seq_prop decreasing_seq_prop_3 decreasing_seq_prop h_shifted_proper_2
    have alpha_plus_three_le_two_pow_i_two := cone_pairing_formula S decreasing_seq_prop decreasing_seq_prop_3 decreasing_seq_prop decreasing_seq_prop_3 h_parity_bound
    rw [norm_sq_eq_sq_norm] at i_two_ge_one alpha_plus_three_le_two_pow_i_two
    exact (pow_left_inj₀ (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _) two_ne_zero).1 (by rw [i_two_ge_one, alpha_plus_three_le_two_pow_i_two]; ring)
  have hef : inner_product_form (additive_combinatorics_sieve.Cone.cone_module_from_family S n e₁ A ⊞₂ additive_combinatorics_sieve.Cone.cone_module_from_family S n e₂ Δ)
      (additive_combinatorics_sieve.Cone.cone_module_from_family S n f₁ Δ ⊞₂ additive_combinatorics_sieve.Cone.cone_module_from_family S n f₂ B) =
      inner_product_form (additive_combinatorics_sieve.Cone.cone_module_from_family S n e₁ A ⊞₂ additive_combinatorics_sieve.Cone.cone_module_from_family S n e₂ Δ)
        (additive_combinatorics_sieve.Cone.cone_module_from_family S n f₂ A ⊞₂ additive_combinatorics_sieve.Cone.cone_module_from_family S n f₁ Δ) := by
    conv_lhs => rw [← bilinear_form_action_on_e_j, ← bilinear_form_action_on_f_i]
    rw [cone_pairing_formula S h_decreasing_seq_prop_2 h_decreasing_seq_2 decreasing_seq_prop_3 decreasing_seq_prop h_proper_analytic_54, cone_pairing_formula S h_decreasing_seq_prop_2 h_decreasing_seq_2 decreasing_seq_prop decreasing_seq_prop_3 h_parity_bound]
    congr 1 <;> refine Finset.sum_congr rfl fun α _ => cone_prod_eq_of_mul_eq fun i μ hμ => ?_
    · simp only [he₁, hf₁, hf₂]
      exact (max_min_identities (bound_monotone_exponent α i μ hμ) (h_equiv_2 α i μ hμ)).2.2.1
    · simp only [he₂, hf₁, hf₂]
      exact (max_min_identities (bound_monotone_exponent α i μ hμ) (h_equiv_2 α i μ hμ)).2.2.2
  have he : additive_combinatorics_sieve.Cone.cone_module_from_family S n e₁ A ⊞₂ additive_combinatorics_sieve.Cone.cone_module_from_family S n e₂ Δ ∈ h_basis :=
    h_basis_pair_rel.box _ (cone_membership_in_sigma_algebra S h_basis_pair_rel basis_relation_component h_decreasing_seq_prop_2) _ (cone_membership_in_sigma_algebra S h_basis_pair_rel h_relation h_decreasing_seq_2)
  have hf' : additive_combinatorics_sieve.Cone.cone_module_from_family S n f₂ A ⊞₂ additive_combinatorics_sieve.Cone.cone_module_from_family S n f₁ Δ ∈ h_basis :=
    h_basis_pair_rel.box _ (cone_membership_in_sigma_algebra S h_basis_pair_rel basis_relation_component decreasing_seq_prop) _ (cone_membership_in_sigma_algebra S h_basis_pair_rel h_relation decreasing_seq_prop_3)
  have construction_bound := cancel_add_on_compact h_basis_pair_rel he hf' hG₂ hff hn hef
  have hmax : additive_combinatorics_sieve.Cone.cone_module_from_family S n (fun α i μ => max (ξ₁ α i μ) (ξ₂ α i μ)) A =
      additive_combinatorics_sieve.Cone.cone_module_from_family S n e₁ A ⊞₂ additive_combinatorics_sieve.Cone.cone_module_from_family S n f₂ A := by
    rw [← additive_combinatorics_sieve.Cone.additive_rational_approximation_construction S h_decreasing_seq_prop_2 decreasing_seq_prop pi_pow_mem_A]
    refine cone_val_eq_of_pointwise_eq S (fun α m μ hμ => ?_) A
    simp only [he₁, hf₂, Pi.add_apply]
    exact (max_min_identities (bound_monotone_exponent α m μ hμ) (h_equiv_2 α m μ hμ)).1
  have exists_orthogonal_nilpotent_element : additive_combinatorics_sieve.Cone.cone_module_from_family S n (fun α i μ => min (ξ₁ α i μ) (ξ₂ α i μ)) Δ =
      additive_combinatorics_sieve.Cone.cone_module_from_family S n e₂ Δ ⊞₂ additive_combinatorics_sieve.Cone.cone_module_from_family S n f₁ Δ := by
    rw [← additive_combinatorics_sieve.Cone.additive_rational_approximation_construction S h_decreasing_seq_2 decreasing_seq_prop_3 uD]
    refine cone_val_eq_of_pointwise_eq S (fun α m μ hμ => ?_) Δ
    simp only [he₂, hf₁, Pi.add_apply]
    exact (max_min_identities (bound_monotone_exponent α m μ hμ) (h_equiv_2 α m μ hμ)).2.1
  rw [hq, bilinear_form_action_on_e_j, bilinear_form_action_on_f_i, construction_bound, hmax, exists_orthogonal_nilpotent_element, ← h_basis_pair_rel.associativity_x he hf' hG₂,
    ← h_basis_pair_rel.associativity_x (h_basis_pair_rel.box _ (cone_membership_in_sigma_algebra S h_basis_pair_rel basis_relation_component h_decreasing_seq_prop_2) _ (cone_membership_in_sigma_algebra S h_basis_pair_rel basis_relation_component decreasing_seq_prop))
      (h_basis_pair_rel.box _ (cone_membership_in_sigma_algebra S h_basis_pair_rel h_relation h_decreasing_seq_2) _ (cone_membership_in_sigma_algebra S h_basis_pair_rel h_relation decreasing_seq_prop_3)) hG₂,
    h_basis_pair_rel.swap_additivity (cone_membership_in_sigma_algebra S h_basis_pair_rel basis_relation_component h_decreasing_seq_prop_2) (cone_membership_in_sigma_algebra S h_basis_pair_rel h_relation h_decreasing_seq_2) (cone_membership_in_sigma_algebra S h_basis_pair_rel basis_relation_component decreasing_seq_prop)
      (cone_membership_in_sigma_algebra S h_basis_pair_rel h_relation decreasing_seq_prop_3)]

end spectral_character_approximation.truncation_cone_approximation.measurability_independence_algebra
