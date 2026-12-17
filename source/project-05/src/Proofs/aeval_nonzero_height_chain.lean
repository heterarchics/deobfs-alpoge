module
public import Proofs.valuation_ring_homomorphism_3
public import Proofs.valuation_preserving_aeval
public import Proofs.height_valuation_decomposition
public import Proofs.weighted_inequality_algebra

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open NumberField Height Module MvPolynomial

namespace valuations_heights
variable {k : Type} [Field k] {r : ℕ} {w_type : Type} {ρ : w_type → MvPolynomial (Fin (r + 1)) k}

theorem aeval_nonzero_at_some_index (ω : gluing_data_structure_derivation_height_main ρ) {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)}
    {ξ : Fin (r + 1) → K} {ι' : Type} {σ : ι' → MvPolynomial (Fin (r + 1)) k} (hno : ω.derivation_valuation_condition_good_points_derivations o ξ σ)
    (h_inr_eq_one : ξ o = 1) : ∃ i, aeval ξ (σ i) ≠ 0 := by
  obtain ⟨i, w, -, hw⟩ := hno ⊤ o (fun _ => ValuationSubring.mem_top _) (by rw [h_inr_eq_one]; exact one_ne_zero)
    (fun _ => ValuationSubring.mem_top _)
  refine ⟨i, fun h0 => ?_⟩
  have hx : (fun l => ξ l / ξ o) = ξ := by
    funext l
    rw [h_inr_eq_one, div_one]
  have h_foldr_zero : ∀ w : List (Derivation k K K), w.foldr (fun D f => D f) (0 : K) = 0 := by
    intro w
    induction w with
    | nil => rfl
    | cons D w ih => simp [List.foldr, ih]
  rw [hx, h0, h_foldr_zero, Valuation.map_zero] at hw
  exact absurd hw (not_le.2 zero_lt_one)

end valuations_heights

open valuations_heights in
theorem main_result_29 : valuations_heights := by
  intro h_intro_var_17 h_homogeneous_sum_bound hInt h_height_bound_7 k _ _ r ι _ ρ hρ ω G homogeneous_submodule_as_span nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat K _ _ o ξ hg ι' _ σ e hσ h_complement_codiscrete hno ε hε
  classical
  obtain ⟨Φ⟩ := h_intro_var_17 k r ι ρ hρ ω G homogeneous_submodule_as_span nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat K o ξ hg
  obtain ⟨N, hPs⟩ := h_homogeneous_sum_bound k r ι ρ hρ ω K o ξ Φ ι' σ e hσ hno
  let bounded_degree_algebraic_set_abc_hecke_algebraicity : Finset (Fin (r + 1)) := Finset.univ.filter fun b => ω.Λ b = ∅ ∧ ξ b ≠ 0
  have hIs : ∀ b ∈ bounded_degree_algebraic_set_abc_hecke_algebraicity, ω.choice_admissibility ξ fun F _ _ z t => ∃ T : Finset (FinitePlace F),
      (∀ w ∈ T, ∀ l, w (z.val (ξ l / ξ b)) ≤ 1) ∧
      t = ∑ w ∈ T, -Real.log (⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (σ i)))) := fun b hb => by
    obtain ⟨hb1, hb2⟩ := (Finset.mem_filter.1 hb).2
    exact hInt k r ι ρ hρ ω K o ξ Φ homogeneous_submodule_as_span b hb1 hb2 ι' σ (trdeg_lower_bound_with_specialization ω hρ hg.1 Φ h_complement_codiscrete hb1 hb2)
  obtain ⟨A₀, hA₀⟩ := hPs.add (gluing_data_structure_derivation_height_main.choice_admissibility.finsum_x bounded_degree_algebraic_set_abc_hecke_algebraicity hIs)
  obtain ⟨𝒢, h𝒢⟩ := hA₀ ε hε
  choose evaluation_construction_data hC using h𝒢
  obtain ⟨i₀, hi₀⟩ := aeval_nonzero_at_some_index ω hno hg.1.2.1
  choose state_machine_mono derivation_sum_orthogonality half_dim_intersection hq_exists h_int_clearing h_divides_2 using fun g : K => gen_element_cleared_by_denominator (k := k) hg.2.1 hg.1.2.1 g
  let q : MvPolynomial (Fin (r + 1)) k := X o * (∏ b ∈ bounded_degree_algebraic_set_abc_hecke_algebraicity, X b) * σ i₀ * ∏ g ∈ 𝒢, state_machine_mono g
  have hqhom : q.IsHomogeneous (1 + ∑ b ∈ bounded_degree_algebraic_set_abc_hecke_algebraicity, 1 + e + ∑ g ∈ 𝒢, half_dim_intersection g) :=
    (((isHomogeneous_X k o).mul (IsHomogeneous.prod _ _ _ fun b _ => isHomogeneous_X k b)).mul (hσ i₀)).mul
      (IsHomogeneous.prod _ _ _ fun g _ => hq_exists g)
  have h_aeval_eq_q : aeval ξ q ≠ 0 := by
    simp only [q, map_mul, map_prod, aeval_X, hg.1.2.1, one_mul]
    exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun b hb => (Finset.mem_filter.1 hb).2.2) hi₀)
      (Finset.prod_ne_zero_iff.2 fun g _ => h_int_clearing g)
  obtain ⟨local_chart_independence_structure, centralizer_extension, hc⟩ := h_height_bound_7 k r ι Unit ρ hρ ω G homogeneous_submodule_as_span nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat (fun _ => q) (fun _ => ⟨_, hqhom⟩)
  refine ⟨q, _, |A₀| + N + e * |local_chart_independence_structure|, fun d => |evaluation_construction_data d| + e * |centralizer_extension d|, hqhom, h_aeval_eq_q, ?_⟩
  intro F E _ _ _ _ _ _ _ _ z P hP
  have hbc := ω.height_nonneg_derivation_height_main z
  have hD := gluing_data_structure_derivation_height_main.log_discriminant_bound_good_points_derivations F
  have hh := logHeight_nonneg z
  have log_height_nonneg_2 := logHeight_nonneg fun i => aeval z (σ i)
  have e0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have h_mul_le_abs_2 : A₀ * ω.restricted_log_height_good_points_derivations z ≤ |A₀| * ω.restricted_log_height_good_points_derivations z := mul_le_mul_of_nonneg_right (le_abs_self _) hbc
  have hC' : evaluation_construction_data (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ≤
      |evaluation_construction_data (finrank ℚ F)| * (1 + Real.log |(discr F : ℝ)|) := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  have h_nonneg_24 : 0 ≤ (e : ℝ) * |local_chart_independence_structure| * ω.restricted_log_height_good_points_derivations z := mul_nonneg (mul_nonneg e0 (abs_nonneg _)) hbc
  have h_weight_nonneg_2 : 0 ≤ (e : ℝ) * |centralizer_extension (finrank ℚ F)| * (1 + Real.log |(discr F : ℝ)|) :=
    mul_nonneg (mul_nonneg e0 (abs_nonneg _)) (by linarith)
  have h_abs_a0_mul_height : 0 ≤ |A₀| * ω.restricted_log_height_good_points_derivations z := mul_nonneg (abs_nonneg _) hbc
  have valuation_bound_submodule_2 : 0 ≤ (N : ℝ) * ω.restricted_log_height_good_points_derivations z := mul_nonneg (Nat.cast_nonneg _) hbc
  have valuation_compat_3 : 0 ≤ |evaluation_construction_data (finrank ℚ F)| * (1 + Real.log |(discr F : ℝ)|) := mul_nonneg (abs_nonneg _) (by linarith)
  have h_witt_vector_def : 0 ≤ ε * logHeight z := mul_nonneg hε.le hh
  by_cases hqz : aeval z q = 0
  · have hon : P.is_pull_family fun _ : Unit => q := (gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.membership_iff_range_subset (fun _ => ⟨_, hqhom⟩) hP).2 fun _ =>
      (aeval_algebraMap_eq_zero_iff_of_injective (B := E) (h := (algebraMap F E).injective)).2 hqz
    rcases hc F E z P hP hon with h | h
    · exact Or.inl h
    · right
      have h1 : local_chart_independence_structure * ω.restricted_log_height_good_points_derivations z ≤ |local_chart_independence_structure| * ω.restricted_log_height_good_points_derivations z := mul_le_mul_of_nonneg_right (le_abs_self _) hbc
      have h2 : centralizer_extension (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ≤
          |centralizer_extension (finrank ℚ F)| * (1 + Real.log |(discr F : ℝ)|) := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
      have h3 : (e : ℝ) * logHeight z ≤
          e * (|local_chart_independence_structure| * ω.restricted_log_height_good_points_derivations z + |centralizer_extension (finrank ℚ F)| * (1 + Real.log |(discr F : ℝ)|)) :=
        mul_le_mul_of_nonneg_left (by linarith) e0
      nlinarith
  · right
    have h_cross_block : z o ≠ 0 := fun h0 => hqz (by simp only [q, map_mul, aeval_X, h0, zero_mul])
    have hzρ : ∀ i, aeval z (ρ i) = 0 := fun i =>
      (aeval_algebraMap_eq_zero_iff_of_injective (B := E) (h := (algebraMap F E).injective)).1
        (gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.system_aeval_vanishing hρ hP i)
    obtain ⟨x, hx⟩ : ∃ x : Fin (r + 1) → F, x = fun l => z l / z o := ⟨_, rfl⟩
    have hxs : x = (z o)⁻¹ • z := by
      rw [hx]
      funext l
      simp [div_eq_inv_mul]
    have hxo : x o = 1 := by rw [hx]; exact div_self h_cross_block
    have hspec : ∀ p : MvPolynomial (Fin (r + 1)) k, aeval ξ p = 0 → aeval x p = 0 := by
      rw [hx]
      exact normalized_zero_of_nonzero_coord ω hρ hg z hzρ h_cross_block
    have hxq : aeval x q ≠ 0 := by
      rw [hxs, aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hqhom]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h_cross_block)) hqz
    obtain ⟨shifted_embedding_plus, h_coeff_bounded, h_24⟩ := exists_valuation_preserving_aeval ξ x hspec q hxq
    have h_shifted_embedding : ∀ l, ξ l ∈ shifted_embedding_plus.A ∧ shifted_embedding_plus.val (ξ l) = x l := fun l => by simpa using h_24 (X l)
    have hk : ∀ c : k, algebraMap k K c ∈ shifted_embedding_plus.A ∧ shifted_embedding_plus.val (algebraMap k K c) = algebraMap k F c := fun c => by
      simpa using h_24 (C c)
    have hA : ∀ p : MvPolynomial (Fin (r + 1)) k, aeval ξ p ∈ shifted_embedding_plus.A := fun p => (h_24 p).1
    have hdvd : ∀ a, a ∣ q → (aeval ξ a)⁻¹ ∈ shifted_embedding_plus.A := fun a ha => valuation_divisor_inverse_in_ring shifted_embedding_plus ξ hA h_coeff_bounded ha h_aeval_eq_q
    have eventually_near_zero : ∀ b ∈ bounded_degree_algebraic_set_abc_hecke_algebraicity, ∀ p : MvPolynomial (Fin (r + 1)) k, aeval (fun l => ξ l / ξ b) p ∈ shifted_embedding_plus.A ∧
        shifted_embedding_plus.val (aeval (fun l => ξ l / ξ b) p) = aeval (fun l => x l / x b) p := by
      intro b hb p
      have tail_in_ball := (Finset.mem_filter.1 hb).2.2
      have hinv : (ξ b)⁻¹ ∈ shifted_embedding_plus.A := by
        have := hdvd (X b) ((((Finset.dvd_prod_of_mem X hb).mul_left (X o)).mul_right (σ i₀)).mul_right _)
        simpa using this
      have h_valuation_result : shifted_embedding_plus.val (ξ b)⁻¹ = (x b)⁻¹ := by rw [val_inverse_on_A shifted_embedding_plus (h_shifted_embedding b).1 hinv tail_in_ball, (h_shifted_embedding b).2]
      have hy : ∀ l, ξ l / ξ b ∈ shifted_embedding_plus.A ∧ shifted_embedding_plus.val (ξ l / ξ b) = x l / x b := fun l => by
        refine ⟨by rw [div_eq_mul_inv]; exact shifted_embedding_plus.A.mul_mem (h_shifted_embedding l).1 hinv, ?_⟩
        rw [div_eq_mul_inv, valuation_preserves_multiplication_algebraic_independence_derivations_2 shifted_embedding_plus (h_shifted_embedding l).1 hinv, (h_shifted_embedding l).2, h_valuation_result, div_eq_mul_inv]
      obtain ⟨h1, h2⟩ := valuation_commutes_with_aeval_algebraic_independence_derivations_2 shifted_embedding_plus hk _ (fun l => (hy l).1) p
      refine ⟨h1, ?_⟩
      rw [h2]
      exact congrArg (fun y => aeval y p) (funext fun l => (hy l).2)
    have h_g_in_a : ∀ g ∈ 𝒢, g ∈ shifted_embedding_plus.A := fun g hg' => by
      have hinv := hdvd (state_machine_mono g) ((Finset.dvd_prod_of_mem state_machine_mono hg').mul_left _)
      have : g = aeval ξ (derivation_sum_orthogonality g) * (aeval ξ (state_machine_mono g))⁻¹ := by rw [← h_divides_2 g, mul_inv_cancel_right₀ (h_int_clearing g)]
      rw [this]
      exact shifted_embedding_plus.A.mul_mem (hA _) hinv
    have h_aeval_ne_zero_8 : aeval x (σ i₀) ≠ 0 := fun h0 => hxq (by simp only [q, map_mul, h0, mul_zero, zero_mul])
    obtain ⟨T₀, S, c, hT₀, hS, hsplit⟩ := existence_bounded_place_set ω σ hσ x hxo i₀ h_aeval_ne_zero_8
    have h_nonvanishing_11 : ∀ w ∈ S, c w ∈ bounded_degree_algebraic_set_abc_hecke_algebraicity := fun w hw => by
      obtain ⟨h1, h2, -⟩ := hS w hw
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, fun h0 => h2 ?_⟩
      simpa using hspec (X (c w)) (by simpa using h0)
    have h_t_upper : ∀ b ∈ bounded_degree_algebraic_set_abc_hecke_algebraicity, ∀ w ∈ S.filter (fun w => c w = b), ∀ l, w (shifted_embedding_plus.val (ξ l / ξ b)) ≤ 1 := by
      intro b hb w hw l
      obtain ⟨w_in_s, h_aeval_eq_submodule⟩ := Finset.mem_filter.1 hw
      have := (eventually_near_zero b hb (X l)).2
      simp only [aeval_X] at this
      rw [this, ← h_aeval_eq_submodule]
      exact (hS w w_in_s).2.2.1 l
    have embedding_val_eq : ∀ l, shifted_embedding_plus.val (ξ l) = x l := fun l => (h_shifted_embedding l).2
    have shifted_eval_eq : ∀ i, shifted_embedding_plus.val (aeval ξ (σ i)) = aeval x (σ i) := fun i => (h_24 (σ i)).2
    have ht₁ : (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log ((⨆ l, v (x l)) ^ e / ⨆ i, v (aeval x (σ i))) +
        ∑ w ∈ T₀, Real.log ((⨆ l, w (x l)) ^ e / ⨆ i, w (aeval x (σ i))) -
        N * ∑ w ∈ T₀, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) =
        ∑ v : InfinitePlace F, v.mult * Real.log ((⨆ l, v (shifted_embedding_plus.val (ξ l))) ^ e / ⨆ i, v (shifted_embedding_plus.val (aeval ξ (σ i)))) +
          ∑ w ∈ T₀, (Real.log ((⨆ l, w (shifted_embedding_plus.val (ξ l))) ^ e / ⨆ i, w (shifted_embedding_plus.val (aeval ξ (σ i)))) -
            N * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) := by
      simp only [embedding_val_eq, shifted_eval_eq, Finset.sum_sub_distrib, Finset.mul_sum]
      ring
    let spec_inclusion_to_invertible_subalgebra : Fin (r + 1) → ℝ := fun b =>
      ∑ w ∈ S.filter (fun w => c w = b), -Real.log (⨆ i, w (shifted_embedding_plus.val (aeval (fun l => ξ l / ξ b) (σ i))))
    have ht₂ : ∑ w ∈ S, -Real.log (⨆ i, w (aeval (fun l => x l / x (c w)) (σ i))) = ∑ b ∈ bounded_degree_algebraic_set_abc_hecke_algebraicity, spec_inclusion_to_invertible_subalgebra b := by
      rw [← Finset.sum_fiberwise_of_maps_to h_nonvanishing_11]
      refine Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun w hw => ?_
      have h_aeval_eq_submodule := (Finset.mem_filter.1 hw).2
      have hcb := fun p => (eventually_near_zero b hb p).2
      rw [h_aeval_eq_submodule]
      simp only [hcb]
    have log_bound_2 := hC (finrank ℚ F) F rfl shifted_embedding_plus h_g_in_a (fun c => (hk c).1) _
      ⟨_, _, ⟨T₀, ht₁⟩, ⟨spec_inclusion_to_invertible_subalgebra, fun b hb => ⟨_, h_t_upper b hb, rfl⟩, ht₂.le⟩, le_rfl⟩
    have shifted_eq_x : (fun l => shifted_embedding_plus.val (ξ l)) = x := funext embedding_val_eq
    rw [shifted_eq_x] at log_bound_2
    have continuous_on_ball : ∑ w ∈ T₀, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ ω.restricted_log_height_good_points_derivations x := by
      have h := schmidt_bunnell_jacobian.restricted_sum_le_omega ω x o hxo hg.1.1 (· ∈ T₀) hT₀
      have e1 : (∑ᶠ w : FinitePlace F, if w ∈ T₀ then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) =
          ∑ w ∈ T₀, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
        rw [finsum_eq_sum_of_support_subset _ (s := T₀) ?_]
        · exact Finset.sum_congr rfl fun w hw => if_pos hw
        · intro w hw
          by_contra h'
          exact (Function.mem_support.1 hw) (if_neg h')
      exact e1.symm.le.trans (by convert h)
    have hhx : logHeight x = logHeight z := by
      rw [hxs]
      exact logHeight_smul_eq_logHeight z (inv_ne_zero h_cross_block)
    have h_log_height_eq : logHeight (fun i => aeval x (σ i)) = logHeight (fun i => aeval z (σ i)) := by
      have : (fun i => aeval x (σ i)) = ((z o)⁻¹ ^ e) • fun i => aeval z (σ i) := by
        funext i
        rw [hxs, aeval_homogeneous_scaling_valuation_subring_evaluation_bounds (hσ i)]
        rfl
      rw [this]
      exact logHeight_smul_eq_logHeight _ (pow_ne_zero _ (inv_ne_zero h_cross_block))
    have h_comap_ideal_2 : ω.restricted_log_height_good_points_derivations x = ω.restricted_log_height_good_points_derivations z := by
      rw [hxs]
      exact number_field_valuation_smul_invariant ω z (inv_ne_zero h_cross_block)
    rw [hhx, h_comap_ideal_2] at log_bound_2
    rw [hhx, h_log_height_eq] at hsplit
    rw [h_comap_ideal_2] at continuous_on_ball
    have h_sc_reaches : (N : ℝ) * ∑ w ∈ T₀, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ N * ω.restricted_log_height_good_points_derivations z :=
      mul_le_mul_of_nonneg_left continuous_on_ball (Nat.cast_nonneg _)
    nlinarith

end valuation_height_bounds_4.derivation_height_main
