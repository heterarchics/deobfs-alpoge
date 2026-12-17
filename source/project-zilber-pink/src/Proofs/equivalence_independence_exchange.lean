module

public import Proofs.cone_norm_identities
public import Proofs.fiber_count_measure_bounds
public import Proofs.entropy_triple_independence
public import Proofs.zmod_lift_equidistribution
public import Proofs.independent_rename_partition
public import Proofs.independence_factorization

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve.cone_defect_entropy_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : entropy_decomposition_determinant.module_map_teichmuller.zeta_measure_structure D)
  {n : ℕ} {T poly_bounded_at lo hi : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))

omit [W.IsDense] in
theorem equivalence_preserves_dependence {Γ Δ : Type} {Z : saturation_set → Γ} {Z' : saturation_set → Δ} (h : measurable_wrt Z Z') {y : W.M.F} (hy : stabilizer_of_coloring Z y) :
    stabilizer_of_coloring Z' y := by
  intro g hg
  apply hy g
  funext ω
  exact h _ _ (congrFun hg ω)

theorem measurable_transitivity {Γ Δ Θ : Type} {A : saturation_set → Γ} {B : saturation_set → Δ} {C : saturation_set → Θ} (h : measurable_wrt A B)
    (h' : measurable_wrt B C) : measurable_wrt A C :=
  fun ω ω' hω => h ω ω' (h' ω ω' hω)

def zero_out_component {G Θ : Type} [Zero G] (e : saturation_set → σ₁ → G) (Z₁ : saturation_set → Θ) (c : σ₁) : saturation_set → (σ₁ → G) × Θ :=
  fun ω => ((fun b' => if b' = c then 0 else e ω b'), Z₁ ω)

theorem indep_after_zeroing_component {G Θ : Type} [Fintype G] [Zero G] [Fintype Θ] {e : saturation_set → σ₁ → G} {Z₁ : saturation_set → Θ}
    (h : proper_analytic_action_data (pair_height_add e Z₁)) (c : σ₁) : Indep (fun ω => e ω c) (zero_out_component e Z₁ c) := by
  classical
  let f : (σ₁ → G) × Θ → G × (({b' // b' ≠ c} → G) × Θ) := fun x => (x.1 c, (fun b => x.1 b, x.2))
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨g, θ⟩ ⟨g', θ'⟩ hgg
      simp only [f, Prod.mk.injEq] at hgg
      obtain ⟨h1, h2, h3⟩ := hgg
      refine Prod.ext (funext fun b => ?_) h3
      by_cases hb : b = c
      · subst hb; exact h1
      · exact congrFun h2 ⟨b, hb⟩
    · rintro ⟨a, g, θ⟩
      refine ⟨(fun b => if hb : b = c then a else g ⟨b, hb⟩, θ), ?_⟩
      refine Prod.ext (by simp [f]) (Prod.ext (funext fun b => by simp [f, b.2]) rfl)
  have hu : proper_analytic_action_data (pair_height_add (fun ω => e ω c) (fun ω => ((fun b : {b' // b' ≠ c} => e ω b), Z₁ ω))) :=
    independent_family_measure.equiv_preserves_valid_config h (Equiv.ofBijective f hf)
  have hi := (indep_pair_iff_probabilistic_independence_bounds_3.1 hu).2.2
  refine Indep.mono hi (independent_family_measure.Z_independent_of_itself _) ?_
  intro ω ω' hω
  simp only [Prod.mk.injEq] at hω
  obtain ⟨h1, h2⟩ := hω
  simp only [zero_out_component, Prod.mk.injEq]
  refine ⟨funext fun b' => ?_, h2⟩
  by_cases hb : b' = c
  · simp [hb]
  · simp only [hb, ite_false]; exact congrFun h1 ⟨b', hb⟩

omit [Fintype σ₁] in
theorem zeroed_family_equivalent_to_original {G Θ : Type} [Zero G] (e : saturation_set → σ₁ → G) (Z₁ : saturation_set → Θ) (c : σ₁) :
    measurable_wrt (pair_height_add (fun ω => e ω c) (zero_out_component e Z₁ c)) (pair_height_add e Z₁) ∧
      measurable_wrt (pair_height_add e Z₁) (pair_height_add (fun ω => e ω c) (zero_out_component e Z₁ c)) := by
  classical
  constructor
  · intro ω ω' hω
    simp only [Prod.mk.injEq] at hω
    show (e ω c, zero_out_component e Z₁ c ω) = (e ω' c, zero_out_component e Z₁ c ω')
    simp only [zero_out_component, hω.1, hω.2]
  · intro ω ω' hω
    simp only [zero_out_component, Prod.mk.injEq] at hω
    obtain ⟨h1, h2, h3⟩ := hω
    simp only [Prod.mk.injEq, h3, and_true]
    funext b'
    by_cases hb : b' = c
    · subst hb; exact h1
    · have := congrFun h2 b'; simpa [hb] using this

open Classical in
theorem main_exchange_estimate_cone_defect_entropy_bounds (hW : prime_interval_and_condition_prop) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T)
    (hb : ∀ α, decreasing_truncated_sequence_prop n (b α)) (b_le_approximation : ∀ α m μ, (b α m μ : ℝ) ≤ poly_bounded_at)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (infty_not_in_good_set : OnePoint.infty ∉ N) (hk : 3 ≤ N.card) (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ poly_bounded_at)
    {τ : ℝ} (hτ : 0 ≤ τ) (h_scaling_factor : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ ≤ 1 / 2)
    {M : ℕ} [NeZero M] {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [Fintype hp_decomp] (X : saturation_set → ZMod M) (T₀ : saturation_set → witt_vector_root_data) (T₁ : saturation_set → hp_decomp)
    (h_norm_le_t : proper_analytic_action_data fun ω => (X ω, T₀ ω, T₁ ω)) (hM : (M : ℝ) ≤ Real.exp T)
    (h_diff_in_ideal : (Fintype.card witt_vector_root_data : ℝ) ≤ Real.exp T) (h_one_le_norm : (Fintype.card hp_decomp : ℝ) ≤ Real.exp T)
    (V : Option (σ₀ ⊕ σ₁) → saturation_set → ℤ) (hV : V none = inv_apply_2 X)
    (v_bound : ∀ a, Loc (V (some (.inl a))) ∧ measurable_wrt (V (some (.inl a))) T₀)
    (hV₁ : ∀ b', Loc (V (some (.inr b'))) ∧ measurable_wrt (V (some (.inr b'))) T₁)
    (E : Option (σ₀ ⊕ σ₁) → saturation_set → ZMod (p ^ n)) (hE : valid_modular_assignment τ E V) :
    ∃ (E' : Option (σ₀ ⊕ σ₁) → saturation_set → ZMod (p ^ n)) (Δ : Type) (Z : saturation_set → Δ), (proper_analytic_action_data fun ω α => E' α ω) ∧
      Indep (E' (some (.inr j))) Z ∧
      (∀ b' : σ₁, b' ≠ j → ∃ (Δ' : Type) (Z' : saturation_set → Δ'), Indep (E' (some (.inr b'))) Z' ∧
        measurable_wrt (pair_height_add (E' (some (.inr b'))) Z') (pair_height_add (E' (some (.inr j))) Z) ∧
        measurable_wrt (pair_height_add (E' (some (.inr j))) Z) (pair_height_add (E' (some (.inr b'))) Z')) ∧
      p_adic_norm_formula (Cone.cone_element_from_finset N (one_point_elim_weight (cone_construction_additive_combinatorics_sieve S n b E none (some (.inr j))))) ^ 2 ≤
        p_adic_norm_formula (Cone.cone_element_from_finset N (one_point_elim_weight (cone_construction_additive_combinatorics_sieve S n b E' none (some (.inr j))))) ^ 2 +
          10 ^ 3 * poly_bounded_at ^ 2 * T ^ 4 * (1 + N.card ^ 2 * mutual_info_fano_fintype (8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) (3 * T ^ 2)) ∧
      p_adic_norm_formula (Cone.cone_element_from_finset (insert OnePoint.infty N) (Function.update (one_point_elim_weight (cone_construction_additive_combinatorics_sieve S n b E' none (some (.inr j))))
                          OnePoint.infty (hi.toNNReal • gamma_condition W (pair_height_add (E' (some (.inr j))) Z)))) ^ 2 -
                          10 ^ 3 * poly_bounded_at ^ 2 * T ^ 4 * (1 + N.card ^ 2 * mutual_info_fano_fintype (8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) (3 * T ^ 2)) ≤
        p_adic_norm_formula (Cone.cone_element_from_finset (insert OnePoint.infty N) (Function.update (one_point_elim_weight (cone_construction_additive_combinatorics_sieve S n b E none (some (.inr j))))
          OnePoint.infty (hi.toNNReal • gamma_condition W T₁))) ^ 2 := by
  classical
  have h_approx_nonneg : 0 ≤ poly_bounded_at := by linarith
  set φ := mutual_info_fano_fintype (8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) (3 * T ^ 2) with phi_def
  have hφ : 0 ≤ φ := Real.sqrt_nonneg _
  clear_value φ
  have h_discrepancy_bound : probability_x (fun ω => inv_apply_2 (coprimality_of_Z_up X (fun ω => (0 : ℤ) * V (some (.inr j)) ω)) ω ≠
      inv_apply_2 X ω + (0 : ℤ) * V (some (.inr j)) ω) ≤ τ := by
    rw [independent_family_measure.probability_of_false_event]
    · exact hτ
    · intro ω
      simp only [ne_eq, zero_mul, add_zero, not_not]
      unfold coprimality_of_Z_up inv_apply_2
      simp
  obtain ⟨R₀, R₁, R₂, E'', Z₀, Z₁, Z₂, h_galois_scaling, h_weighted_support, h_inclusion_matrix, h_pow_le_pow_19, h_approx_cond_3, hf1, main_hypothesis, -, -⟩ :=
    entropy_triple_existence_with_independence j X T₀ T₁ h_norm_le_t V hV v_bound hV₁ E hE 0 h_discrepancy_bound
  set e : saturation_set → σ₁ → ZMod (p ^ n) := fun ω b' => E'' (some (.inr b')) ω with he
  have hC : proper_analytic_action_data (pair_height_add e Z₁) := independent_family_measure.pairwise_indep_proj_right (independent_family_measure.pairwise_indep_proj_right h_pow_le_pow_19)
  set is_admissible_algebraic_number : saturation_set → (Option (σ₀ ⊕ σ₁) → ZMod (p ^ n)) × ZMod M × witt_vector_root_data × hp_decomp :=
    fun ω => ((fun α => E α ω), X ω, T₀ ω, T₁ ω) with h_radial_scaling_diff
  have h_indep_action_data : proper_analytic_action_data R₁ := independent_family_measure.pairwise_indep_proj_right (independent_family_measure.pairwise_indep_proj_right h_galois_scaling)
  have h_measurable_triple : measurable_wrt R₁ (fun ω => (R₂ ω, R₀ ω, R₁ ω)) := by
    intro ω ω' h; simp only [Prod.mk.injEq] at h; exact h.2.2
  have h_admissible : measurable_wrt T₁ is_admissible_algebraic_number := by
    intro ω ω' h; simp only [h_radial_scaling_diff, Prod.mk.injEq] at h; exact h.2.2.2
  have nonvanishing_jac : Indep is_admissible_algebraic_number R₁ := Indep.mono h_weighted_support (independent_family_measure.Z_independent_of_itself _) h_measurable_triple
  have hTR : Indep T₁ R₁ := Indep.mono h_weighted_support h_admissible h_measurable_triple
  have h_pair_dependent : Loc T₁ := Loc.pair_relation_base nonvanishing_jac.1 h_admissible
  have hfix : ∀ v ∈ N, stabilizer_of_coloring is_admissible_algebraic_number (one_point_elim_weight (cone_construction_additive_combinatorics_sieve S n b E none (some (.inr j))) v) := by
    intro v boolean_component_weight
    induction v using OnePoint.rec with
    | infty => exact absurd boolean_component_weight infty_not_in_good_set
    | coe v0 =>
      show stabilizer_of_coloring is_admissible_algebraic_number (cone_construction_additive_combinatorics_sieve S n b E none (some (.inr j)) (v0.val : ℤ))
      have hu := shifted_family_is_smooth (i := (none : Option (σ₀ ⊕ σ₁))) (j := some (.inr j)) (by simp) hE.1
        (((v0.val : ℤ) : ZMod (p ^ n)))
      refine equivalence_preserves_dependence ?_ (Cone.transform_output_property S hb hu)
      intro ω ω' h
      simp only [h_radial_scaling_diff, Prod.mk.injEq] at h
      funext α
      simp only [update_add_multiple_additive_combinatorics_sieve, Function.update_apply]
      split_ifs with hα
      · show E none ω + _ * E (some (.inr j)) ω = E none ω' + _ * E (some (.inr j)) ω'
        rw [congrFun h.1 none, congrFun h.1 (some (.inr j))]
      · exact congrFun h.1 α
  have h_kernel_bound_4 : gamma_condition W (pair_height_add (E'' (some (.inr j))) (zero_out_component e Z₁ j)) = gamma_condition W (pair_height_add T₁ R₁) :=
    W_eq_of_mutual_equiv (measurable_transitivity (zeroed_family_equivalent_to_original e Z₁ j).1 hf1) (measurable_transitivity main_hypothesis (zeroed_family_equivalent_to_original e Z₁ j).2)
  have quadratic_form_real_part_nonnegativity : 0 ≤ (n : ℝ) * Real.log p := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg this)
  have h_destruct : (Fintype.card σ₁ : ℝ) ≤ T := by
    refine le_trans ?_ hcard
    exact_mod_cast Fintype.card_le_of_injective (fun b' => some (Sum.inr b'))
      (fun x y h => by simpa using h)
  have h_log_nonneg_28 : Real.log (Fintype.card (σ₁ → ZMod (p ^ n))) ≤ T ^ 2 := by
    rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow]
    have : (Fintype.card σ₁ : ℝ) * (n * Real.log p) ≤ T * T :=
      mul_le_mul h_destruct hn quadratic_form_real_part_nonnegativity (by linarith)
    nlinarith
  have h_sigma_13 : H R₁ ≤ T ^ 2 := (entropy_upper_bound_log_card h_indep_action_data.1).trans h_log_nonneg_28
  have h_shifted_bound_2 : H (pair_height_add T₁ R₁) ≤ 2 * T ^ 2 := by
    have h1 := entropy_upper_bound_log_card (Loc.pair_height_add h_pair_dependent h_indep_action_data.1)
    have : Nonempty hp_decomp := ⟨T₁ (Classical.arbitrary saturation_set)⟩
    have hpos : (0 : ℝ) < Fintype.card hp_decomp := by exact_mod_cast Fintype.card_pos
    have h_diag_im_lower_bound : (0 : ℝ) < Fintype.card (σ₁ → ZMod (p ^ n)) := by exact_mod_cast Fintype.card_pos
    rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul hpos.ne' h_diag_im_lower_bound.ne'] at h1
    have h2 : Real.log (Fintype.card hp_decomp) ≤ T := by
      calc Real.log (Fintype.card hp_decomp) ≤ Real.log (Real.exp T) := Real.log_le_log hpos h_one_le_norm
        _ = T := Real.log_exp T
    nlinarith
  have hu : p_adic_norm_formula (hi.toNNReal • gamma_condition W (pair_height_add T₁ R₁)) ≤ 2 * poly_bounded_at * T := by
    rw [norm_smul_nnreal]
    have hF : p_adic_norm_formula (gamma_condition W (pair_height_add T₁ R₁)) ≤ 2 * T := by
      have h1 := norm_sq_W_eq_H (W := W) (Loc.pair_height_add h_pair_dependent h_indep_action_data.1)
      have h0 : 0 ≤ p_adic_norm_formula (gamma_condition W (pair_height_add T₁ R₁)) := dist_nonneg
      nlinarith
    have hhi : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ (by linarith)
    rw [hhi]
    have h0 : 0 ≤ p_adic_norm_formula (gamma_condition W (pair_height_add T₁ R₁)) := dist_nonneg
    nlinarith
  have transition_matrix_existence : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have iterated_tower_bounds_3 : T ^ 2 ≤ T ^ 4 := pow_le_pow_right₀ hT (by norm_num)
  have h_component_weight_2 : ∀ (s : ZMod (p ^ n)) α, probability_x (fun ω => update_add_multiple_additive_combinatorics_sieve E'' none (some (.inr j)) s α ω ≠
      update_add_multiple_additive_combinatorics_sieve E none (some (.inr j)) s α ω) ≤ 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ := by
    intro s α; simpa [ne_comm] using h_approx_cond_3 s α
  refine ⟨E'', _, zero_out_component e Z₁ j, h_inclusion_matrix, indep_after_zeroing_component hC j,
    fun b' _ => ⟨_, zero_out_component e Z₁ b', indep_after_zeroing_component hC b',
      measurable_transitivity (zeroed_family_equivalent_to_original e Z₁ b').1 (zeroed_family_equivalent_to_original e Z₁ j).2,
      measurable_transitivity (zeroed_family_equivalent_to_original e Z₁ j).1 (zeroed_family_equivalent_to_original e Z₁ b').2⟩, ?_, ?_⟩
  ·
    have h1 := cone_norm_approximation_bound S j b hT hn hcard hb b_le_approximation h_approx_nonneg hτ h_scaling_factor E E'' hE.1 h_inclusion_matrix h_approx_cond_3 N 0
      (by rw [show p_adic_norm_formula (0 : W.M.F) = 0 from dist_self _]; positivity)
    have e1 : ∀ E₀ : Option (σ₀ ⊕ σ₁) → saturation_set → ZMod (p ^ n),
        Function.update (one_point_elim_weight (cone_construction_additive_combinatorics_sieve S n b E₀ none (some (.inr j)))) OnePoint.infty 0 =
          one_point_elim_weight (cone_construction_additive_combinatorics_sieve S n b E₀ none (some (.inr j))) := fun _ => Function.update_eq_self_iff.2 rfl
    rw [e1, e1, ← phi_def] at h1
    have hB : 0 ≤ poly_bounded_at ^ 2 := sq_nonneg _
    have s1 : poly_bounded_at ^ 2 * T ^ 2 * φ ≤ poly_bounded_at ^ 2 * T ^ 4 * φ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left iterated_tower_bounds_3 hB) hφ
    have cancellation_mod_three : (N.card : ℝ) ^ 2 * (poly_bounded_at ^ 2 * T ^ 2 * φ) ≤ (N.card : ℝ) ^ 2 * (poly_bounded_at ^ 2 * T ^ 4 * φ) :=
      mul_le_mul_of_nonneg_left s1 (sq_nonneg _)
    have hX : 0 ≤ (N.card : ℝ) ^ 2 * (poly_bounded_at ^ 2 * T ^ 4 * φ) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hB (pow_nonneg (by linarith) 4)) hφ)
    have hY : 0 ≤ poly_bounded_at ^ 2 * T ^ 4 := by positivity
    have e2 : 16 * (N.card : ℝ) ^ 2 * poly_bounded_at ^ 2 * T ^ 2 * φ = 16 * ((N.card : ℝ) ^ 2 * (poly_bounded_at ^ 2 * T ^ 2 * φ)) := by
      ring
    have g_inverse_lipschitz : 10 ^ 3 * poly_bounded_at ^ 2 * T ^ 4 * (1 + N.card ^ 2 * φ) =
        10 ^ 3 * (poly_bounded_at ^ 2 * T ^ 4) + 10 ^ 3 * ((N.card : ℝ) ^ 2 * (poly_bounded_at ^ 2 * T ^ 4 * φ)) := by ring
    rw [e2] at h1
    rw [g_inverse_lipschitz]
    linarith
  ·
    rw [h_kernel_bound_4]
    have h2 := cone_norm_approximation_bound S j b hT hn hcard hb b_le_approximation h_approx_nonneg hτ h_scaling_factor E'' E h_inclusion_matrix hE.1 h_component_weight_2 (insert OnePoint.infty N)
      _ hu
    rw [← phi_def, Finset.card_insert_of_notMem infty_not_in_good_set] at h2
    have h3 := cone_norm_parallelotope_law infty_not_in_good_set (one_point_elim_weight (cone_construction_additive_combinatorics_sieve S n b E none (some (.inr j)))) h_pair_dependent h_indep_action_data nonvanishing_jac hTR
      hfix h_admissible hi.toNNReal
    have hhi : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ (by linarith)
    rw [hhi] at h3
    have h4 : hi ^ 2 * H R₁ ≤ poly_bounded_at ^ 2 * T ^ 2 := by
      have : hi ^ 2 ≤ poly_bounded_at ^ 2 := by nlinarith
      calc hi ^ 2 * H R₁ ≤ hi ^ 2 * T ^ 2 := mul_le_mul_of_nonneg_left h_sigma_13 (sq_nonneg _)
        _ ≤ poly_bounded_at ^ 2 * T ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
    have h5 : 16 * ((N.card : ℝ) + 1) ^ 2 * poly_bounded_at ^ 2 * T ^ 2 * φ + poly_bounded_at ^ 2 * T ^ 2 ≤
        10 ^ 3 * poly_bounded_at ^ 2 * T ^ 4 * (1 + N.card ^ 2 * φ) := by
      have hB : 0 ≤ poly_bounded_at ^ 2 := sq_nonneg _
      have degree_le_x : ((N.card : ℝ) + 1) ^ 2 ≤ 2 * N.card ^ 2 := by
        have h0 := mul_nonneg (sub_nonneg.2 transition_matrix_existence) (by linarith : (0 : ℝ) ≤ N.card + 1)
        have bounded_height_and_index_main_implication : 2 * (N.card : ℝ) ^ 2 - ((N.card : ℝ) + 1) ^ 2 = ((N.card : ℝ) - 3) * ((N.card : ℝ) + 1) + 2 := by
          ring
        linarith
      have hA : 0 ≤ poly_bounded_at ^ 2 * T ^ 2 * φ := mul_nonneg (mul_nonneg hB (sq_nonneg _)) hφ
      have s0 : poly_bounded_at ^ 2 * T ^ 2 ≤ poly_bounded_at ^ 2 * T ^ 4 := mul_le_mul_of_nonneg_left iterated_tower_bounds_3 hB
      have s1 : poly_bounded_at ^ 2 * T ^ 2 * φ ≤ poly_bounded_at ^ 2 * T ^ 4 * φ := mul_le_mul_of_nonneg_right s0 hφ
      have s2 : ((N.card : ℝ) + 1) ^ 2 * (poly_bounded_at ^ 2 * T ^ 2 * φ) ≤ 2 * N.card ^ 2 * (poly_bounded_at ^ 2 * T ^ 2 * φ) :=
        mul_le_mul_of_nonneg_right degree_le_x hA
      have cancellation_mod_three : (N.card : ℝ) ^ 2 * (poly_bounded_at ^ 2 * T ^ 2 * φ) ≤ (N.card : ℝ) ^ 2 * (poly_bounded_at ^ 2 * T ^ 4 * φ) :=
        mul_le_mul_of_nonneg_left s1 (sq_nonneg _)
      have hX : 0 ≤ (N.card : ℝ) ^ 2 * (poly_bounded_at ^ 2 * T ^ 4 * φ) :=
        mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hB (pow_nonneg (by linarith) 4)) hφ)
      have e2 : 16 * ((N.card : ℝ) + 1) ^ 2 * poly_bounded_at ^ 2 * T ^ 2 * φ + poly_bounded_at ^ 2 * T ^ 2 =
          16 * (((N.card : ℝ) + 1) ^ 2 * (poly_bounded_at ^ 2 * T ^ 2 * φ)) + poly_bounded_at ^ 2 * T ^ 2 := by ring
      have g_inverse_lipschitz : 10 ^ 3 * poly_bounded_at ^ 2 * T ^ 4 * (1 + N.card ^ 2 * φ) =
          10 ^ 3 * (poly_bounded_at ^ 2 * T ^ 4) + 10 ^ 3 * ((N.card : ℝ) ^ 2 * (poly_bounded_at ^ 2 * T ^ 4 * φ)) := by ring
      have eventually_property_c_at_top : 2 * (N.card : ℝ) ^ 2 * (poly_bounded_at ^ 2 * T ^ 2 * φ) = 2 * ((N.card : ℝ) ^ 2 * (poly_bounded_at ^ 2 * T ^ 2 * φ)) := by
        ring
      have hY : 0 ≤ poly_bounded_at ^ 2 * T ^ 4 := mul_nonneg hB (pow_nonneg (by linarith) 4)
      rw [e2, g_inverse_lipschitz]
      rw [eventually_property_c_at_top] at s2
      linarith
    push_cast at h2
    linarith

end additive_combinatorics_sieve.cone_defect_entropy_bounds
