module
public import Proofs.product_entropy_bounds
public import Proofs.valuation_algebraic_laws
public import Proofs.entropy_log_absolute_bound
public import Proofs.valuation_round_down

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.pushforward_height_spectrum
open Finset Real NumberField IsDedekindDomain valuation_algebraic_properties_2 valuation_rounding_grid
open scoped Classical

section Laws
variable {Ω α β γ : Type}

private lemma pushforward_injective_invariance_fiber_counting_and_pushforward (μ : finitely_supported_weighted_measure Ω) (X : Ω → α) (f : α → β) (hf : Function.Injective f) :
    μ.entropy_of_map (fun ω => f (X ω)) = μ.entropy_of_map X := by
  unfold finitely_supported_weighted_measure.entropy_of_map
  rw [show μ.supp.image (fun ω => f (X ω)) = (μ.supp.image X).image f by rw [Finset.image_image]; rfl,
    Finset.sum_image fun x _ y _ h => hf h]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [finitely_supported_weighted_measure.measure_of_event, hf.eq_iff]

private lemma pushforward_pair_swap (μ : finitely_supported_weighted_measure Ω) (X : Ω → α) (Z : Ω → γ) (Y : Ω → β) :
    μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => (Z ω, X ω)) Y = μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => (X ω, Z ω)) Y := by
  unfold finitely_supported_weighted_measure.conditional_entropy_entropy_mutual_information_fundamentals
  congr 1
  have h := pushforward_injective_invariance_fiber_counting_and_pushforward μ (fun ω => ((X ω, Z ω), Y ω)) (fun p => ((p.1.2, p.1.1), p.2))
    (fun p p' h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Prod.ext h.1.2 h.1.1) h.2)
  exact h

private lemma conditional_expectation_monotonicity (hE : entropy_axioms) (μ : finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) (X : Ω → α) (Y : Ω → γ)
    (W : Ω → β) (h : μ.y_determines_x (fun ω => (W ω, Y ω)) X) : μ.conditional_entropy_entropy_mutual_information_fundamentals X W ≤ μ.conditional_entropy_entropy_mutual_information_fundamentals Y W := by
  have h1 := (hE μ Y W X hμ).2.2.2.2.2
  have h2 := (hE μ X W Y hμ).2.2.2.2.2
  have h3 := (hE μ X (fun ω => (W ω, Y ω)) X hμ).2.2.2.2.1 h
  have h4 := (hE μ Y (fun ω => (W ω, X ω)) X hμ).1
  have h5 := pushforward_pair_swap μ X Y W
  linarith

private lemma conditional_expectation_difference_bound (hE : entropy_axioms) (μ : finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) {δ : Type} (X : Ω → α) (Y : Ω → β)
    (Y' : Ω → δ) (Z : Ω → γ) (morphism_evaluation_at_points : μ.y_determines_x (fun ω => (Y ω, X ω)) Z)
    (hY : μ.y_determines_x (fun ω => (Y ω, Z ω)) Y') : μ.conditional_entropy_entropy_mutual_information_fundamentals X Y - μ.conditional_entropy_entropy_mutual_information_fundamentals X Y' ≤ μ.conditional_entropy_entropy_mutual_information_fundamentals Z Y := by
  have h1 := (hE μ Z Y X hμ).2.2.2.2.2
  have h2 := (hE μ X Y Z hμ).2.2.2.2.2
  have h3 := (hE μ Z (fun ω => (Y ω, X ω)) Z hμ).2.2.2.2.1 morphism_evaluation_at_points
  have h4 := (hE μ X Y' (fun ω => (Y ω, Z ω)) hμ).2.2.2.1 hY
  have h5 := pushforward_pair_swap μ X Z Y
  linarith

private lemma conditional_expectation_reverse_bound (hE : entropy_axioms) (μ : finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) {δ : Type} (X : Ω → α) (Y : Ω → β)
    (Y' : Ω → δ) (Z : Ω → γ) (hY : μ.y_determines_x Y' (fun ω => (Y ω, Z ω))) :
    μ.conditional_entropy_entropy_mutual_information_fundamentals Z Y - μ.conditional_entropy_entropy_mutual_information_fundamentals Z (fun ω => (Y ω, X ω)) ≤ μ.conditional_entropy_entropy_mutual_information_fundamentals X Y - μ.conditional_entropy_entropy_mutual_information_fundamentals X Y' := by
  have h1 := (hE μ Z Y X hμ).2.2.2.2.2
  have h2 := (hE μ X Y Z hμ).2.2.2.2.2
  have h4 := (hE μ X (fun ω => (Y ω, Z ω)) Y' hμ).2.2.2.1 hY
  have h5 := pushforward_pair_swap μ X Z Y
  linarith

private lemma finite_measure_probability (s : Finset Ω) (hs : s.Nonempty) : (finitely_supported_weighted_measure.uniformly_bounded_finite_collection s).is_probability_measure_entropy_mutual_information_fundamentals := by
  refine ⟨fun _ => by simp [finitely_supported_weighted_measure.uniformly_bounded_finite_collection], ?_⟩
  simp only [finitely_supported_weighted_measure.uniformly_bounded_finite_collection, Finset.sum_const, nsmul_eq_mul]
  have : (#s : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  field_simp

end Laws

variable {K : Type} [Field K] [NumberField K]

def log_threshold_constant (K₁ : ℝ) : ℝ := 3 + Real.log (2 + 3 * K₁)

private lemma height_one_spectrum_equiv_relation (q : HeightOneSpectrum (𝓞 K)) (k : ℤ) (x y : K) :
    translate_set_by_valuation q k x = translate_set_by_valuation q k y ↔ x - y ∈ valuation_add_subgroup_valuation_algebraic_properties_2 q k := by
  constructor
  · intro h
    have hx : x ∈ translate_set_by_valuation q k x := by simp [translate_set_by_valuation]
    rw [h] at hx
    exact hx
  · intro h
    ext z
    simp only [translate_set_by_valuation, Set.mem_ofPred_eq]
    constructor
    · intro hz
      have := (valuation_add_subgroup_valuation_algebraic_properties_2 q k).add_mem hz h
      simpa [sub_add_sub_cancel] using this
    · intro hz
      have := (valuation_add_subgroup_valuation_algebraic_properties_2 q k).sub_mem hz h
      simpa [sub_sub_sub_cancel_left] using this

theorem height_one_spectrum_sum_bound_pushforward_height_spectrum (hE : entropy_axioms) {ε κ K₁ field_data : ℝ} (hε : 0 < ε) (hK₁ : 0 < K₁) {R₀ : ℕ}
    {P : Finset (HeightOneSpectrum (𝓞 K))} {A B C : Finset K} {σ : galois_descent_data_galois_descent_heights K} (hB : B.Nonempty)
    (hC : C.Nonempty) (h_log_nonneg_15 : (0 : K) ∉ C) (hst : σ.bad_partition_condition P A B C ε κ R₀) {q : HeightOneSpectrum (𝓞 K)}
    (hq : q ∈ P) {Δ : ℕ} {m : K → ℤ} {κ₁ : ℝ} (eval2_homogeneous_scaling_compatible_embedding_lifting : σ.sigma_approximation_condition B C q Δ m K₁ κ₁)
    (hy : (σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => translate_set_by_valuation q (σ.n q + lift Δ) ω.2.1) (fun ω => reduce_element P σ.n ω.2.1) ≤ field_data) :
    (σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => (step_three q m Δ ω.2.2, translate_set_by_valuation q (σ.n q + lift Δ + step_three q m Δ ω.2.2) (ω.1 * ω.2.2)))
      (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) ≤ log_threshold_constant K₁ + (log_threshold_constant K₁ + field_data) / ε := by
  obtain ⟨hV, -, -, hnc⟩ := hst
  obtain ⟨h_subset_3, h_decompose, v_component, h_factorization_3, hv_witness⟩ := hV
  obtain ⟨hΔ, hm, exp_nilpotent_intertiner, -⟩ := eval2_homogeneous_scaling_compatible_embedding_lifting
  have hμ : (σ.C_measure_equals B C).is_probability_measure_entropy_mutual_information_fundamentals := finite_measure_probability _ (h_decompose.product (hB.product hC))
  have hsupp : ∀ ω ∈ (σ.C_measure_equals B C).supp, ω.1 ∈ σ.A' ∧ ω.2.1 ∈ B ∧ ω.2.2 ∈ C := fun ω hω => by
    simpa [galois_descent_data_galois_descent_heights.C_measure_equals, finitely_supported_weighted_measure.uniformly_bounded_finite_collection, Finset.mem_product] using hω
  have hg : 1 ≤ lift Δ := by simp only [lift, delta_div_three]; omega
  set n' := Function.update σ.n q (σ.n q + lift Δ) with hn'
  have witte_coeff_stable : ∀ x q', q' ≠ q → reduce_element P n' x q' = reduce_element P σ.n x q' := by
    intro x q' kernel_nonzero
    simp only [reduce_element, hn', Function.update_of_ne kernel_nonzero]
  have witte_coeff_eq_2 : ∀ x, reduce_element P n' x q = translate_set_by_valuation q (σ.n q + lift Δ) x := by
    intro x
    rw [neighborhood_as_coset q n' x hq]
    simp [hn', translate_set_by_valuation]
  have h_residue_eq : ∀ a a', reduce_element P n' a = reduce_element P n' a' →
      reduce_element P σ.n a = reduce_element P σ.n a' ∧ a - a' ∈ valuation_add_subgroup_valuation_algebraic_properties_2 q (σ.n q + lift Δ) := by
    intro a a' h
    have hq' : a - a' ∈ valuation_add_subgroup_valuation_algebraic_properties_2 q (σ.n q + lift Δ) := by
      have := congrFun h q
      rw [witte_coeff_eq_2, witte_coeff_eq_2, height_one_spectrum_equiv_relation] at this
      exact this
    refine ⟨funext fun q' => ?_, hq'⟩
    by_cases kernel_nonzero : q' = q
    · subst kernel_nonzero
      rw [neighborhood_eq_iff q' σ.n a a' hq]
      exact valuation_subgroup_antitone q' (by omega) hq'
    · rw [← witte_coeff_stable a q' kernel_nonzero, ← witte_coeff_stable a' q' kernel_nonzero, h]
  have witte_coeff_injective : ∀ a a', reduce_element P σ.n a = reduce_element P σ.n a' →
      translate_set_by_valuation q (σ.n q + lift Δ) a = translate_set_by_valuation q (σ.n q + lift Δ) a' → reduce_element P n' a = reduce_element P n' a' := by
    intro a a' h1 h2
    funext q'
    by_cases kernel_nonzero : q' = q
    · subst kernel_nonzero
      rw [witte_coeff_eq_2, witte_coeff_eq_2, h2]
    · rw [witte_coeff_stable a q' kernel_nonzero, witte_coeff_stable a' q' kernel_nonzero, h1]
  let f_pair : K × K → ℤ × Set K := fun p =>
    (step_three q m Δ p.2, translate_set_by_valuation q (σ.n q + lift Δ + step_three q m Δ p.2) (p.1 * p.2))
  let mu' : Setoid K := ⟨fun c c' => σ.mu.r c c' ∧ step_three q m Δ c = step_three q m Δ c',
    ⟨fun c => ⟨σ.mu.iseqv.refl c, rfl⟩, fun h => ⟨σ.mu.iseqv.symm h.1, h.2.symm⟩,
      fun h h' => ⟨σ.mu.iseqv.trans h.1 h'.1, h.2.trans h'.2⟩⟩⟩
  let F' : Setoid (K × K) := ⟨fun p p' => σ.F.r p p' ∧ f_pair p = f_pair p',
    ⟨fun p => ⟨σ.F.iseqv.refl p, rfl⟩, fun h => ⟨σ.F.iseqv.symm h.1, h.2.symm⟩,
      fun h h' => ⟨σ.F.iseqv.trans h.1 h'.1, h.2.trans h'.2⟩⟩⟩
  let τ₁ : galois_descent_data_galois_descent_heights K := ⟨σ.A', n', σ.lam, mu', F'⟩
  let τ₂ : galois_descent_data_galois_descent_heights K := ⟨∅, σ.n, σ.lam, σ.mu, σ.F⟩
  have auxiliary_inequality_main_result : galois_descent_data_galois_descent_heights.valid_basis_conditions P A C τ₁ := by
    refine ⟨h_subset_3, h_decompose, ?_, ?_, ?_⟩
    · intro a ha a' ha' c hc c' hc' h
      exact ⟨v_component a ha a' ha' c hc c' hc' h.1, congrArg Prod.fst h.2⟩
    · intro a ha a' ha' c hc c' hc' hz h_mu_bound_2
      refine ⟨h_factorization_3 a ha a' ha' c hc c' hc' hz h_mu_bound_2.1, ?_⟩
      show (step_three q m Δ c, translate_set_by_valuation q (σ.n q + lift Δ + step_three q m Δ c) (a * c)) =
        (step_three q m Δ c', translate_set_by_valuation q (σ.n q + lift Δ + step_three q m Δ c') (a' * c'))
      rw [h_mu_bound_2.2, hz]
    · intro a ha a' ha' c hc h
      obtain ⟨h1, h2⟩ := h_residue_eq a a' h
      refine ⟨hv_witness a ha a' ha' c hc h1, ?_⟩
      show (step_three q m Δ c, translate_set_by_valuation q (σ.n q + lift Δ + step_three q m Δ c) (a * c)) =
        (step_three q m Δ c, translate_set_by_valuation q (σ.n q + lift Δ + step_three q m Δ c) (a' * c))
      have hc0 : c ≠ 0 := fun h0 => h_log_nonneg_15 (h0 ▸ hc)
      have := valuation_subgroup_mul_shift q h2 hc0
      rw [sub_mul] at this
      refine Prod.ext rfl ((height_one_spectrum_equiv_relation _ _ _ _).2 ?_)
      exact valuation_subgroup_antitone q (by linarith [valuation_round_down_upper_bound q m hΔ c]) this
  have reduce_polynomial_identity_to_S : galois_descent_data_galois_descent_heights.matrix_reduction_relation P A C σ τ₁ τ₂ := by
    refine ⟨auxiliary_inequality_main_result, Or.inl rfl, Finset.disjoint_empty_right _, Finset.union_empty _, ?_⟩
    intro τ hτ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
    rcases hτ with rfl | rfl
    · refine ⟨fun q' => ?_, le_rfl, Setoid.le_def.2 fun h => h.1, Setoid.le_def.2 fun h => h.1⟩
      by_cases kernel_nonzero : q' = q
      · subst kernel_nonzero
        show σ.n q' ≤ Function.update σ.n q' (σ.n q' + lift Δ) q'
        rw [Function.update_self]
        omega
      · show σ.n q' ≤ Function.update σ.n q (σ.n q + lift Δ) q'
        rw [Function.update_of_ne kernel_nonzero]
    · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  have hcard : (#σ.A' : ℝ) ≠ 0 := by exact_mod_cast h_decompose.card_pos.ne'
  have h_sieve_weight : ∀ f : galois_descent_data_galois_descent_heights K → ℝ, galois_descent_data_galois_descent_heights.step_mean σ τ₁ τ₂ f = f τ₁ := by
    intro f
    show (#σ.A' / #σ.A' : ℝ) * f τ₁ + (#(∅ : Finset K) / #σ.A' : ℝ) * f τ₂ = f τ₁
    rw [div_self hcard]
    simp
  have h_place_condition := hnc τ₁ τ₂
  unfold galois_descent_data_galois_descent_heights.epsilon_approximation_condition at h_place_condition
  rw [h_sieve_weight, h_sieve_weight] at h_place_condition
  set μ := σ.C_measure_equals B C with h_mu_def
  have h_snd_eq_zero : μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => step_three q m Δ ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) ≤ log_threshold_constant K₁ := by
    set J : K × K × K → ℤ := fun ω => (valuation_log_val q ω.2.2 - m ω.2.2) / delta_div_three Δ with left_kernel_of_one_minus_eps
    have hd := delta_div_three_pos hΔ
    have h1 : μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => step_three q m Δ ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) ≤
        μ.conditional_entropy_entropy_mutual_information_fundamentals J (fun ω => Quotient.mk σ.mu ω.2.2) := by
      refine conditional_expectation_monotonicity hE μ hμ _ _ _ fun ω hω ω' h_omega_ge_half h => ?_
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      have unitary_inverse_product : m ω.2.2 = m ω'.2.2 := hm _ (hsupp ω hω).2.2 _ (hsupp ω' h_omega_ge_half).2.2 (Quotient.exact h1)
      show m ω.2.2 + delta_div_three Δ * J ω = m ω'.2.2 + delta_div_three Δ * J ω'
      rw [unitary_inverse_product, h2]
    have h2 := (hE μ J (fun ω => Quotient.mk σ.mu ω.2.2) J hμ).2.1
    have h3 := log_sum_inequalities.entropy_bound_via_log_absolute_value μ J hμ
    have existence_special_eigenvector : ∀ ω, |(J ω : ℝ)| ≤ |(valuation_log_val q ω.2.2 : ℝ) - m ω.2.2| / delta_div_three Δ + 1 := by
      intro ω
      have e1 := Int.mul_ediv_add_emod (valuation_log_val q ω.2.2 - m ω.2.2) (delta_div_three Δ)
      have e2 := Int.emod_nonneg (valuation_log_val q ω.2.2 - m ω.2.2) hd.ne'
      have eval_rename_sum_inr_eq_aeval_map := Int.emod_lt_of_pos (valuation_log_val q ω.2.2 - m ω.2.2) hd
      have hdR : (0 : ℝ) < delta_div_three Δ := by exact_mod_cast hd
      have key : (delta_div_three Δ : ℝ) * |(J ω : ℝ)| ≤ |(valuation_log_val q ω.2.2 : ℝ) - m ω.2.2| + delta_div_three Δ := by
        have h_finrank_sum_eq : (delta_div_three Δ : ℝ) * (J ω : ℝ) + ((valuation_log_val q ω.2.2 - m ω.2.2) % delta_div_three Δ : ℤ) =
            (valuation_log_val q ω.2.2 : ℝ) - m ω.2.2 := by exact_mod_cast e1
        have finrank_dual_sum : (0 : ℝ) ≤ ((valuation_log_val q ω.2.2 - m ω.2.2) % delta_div_three Δ : ℤ) := by exact_mod_cast e2
        have final_cond : (((valuation_log_val q ω.2.2 - m ω.2.2) % delta_div_three Δ : ℤ) : ℝ) < delta_div_three Δ := by exact_mod_cast eval_rename_sum_inr_eq_aeval_map
        rw [← abs_of_pos hdR, ← abs_mul, abs_of_pos hdR]
        have : (delta_div_three Δ : ℝ) * (J ω : ℝ) = ((valuation_log_val q ω.2.2 : ℝ) - m ω.2.2) -
            ((valuation_log_val q ω.2.2 - m ω.2.2) % delta_div_three Δ : ℤ) := by linarith
        rw [this]
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg finrank_dual_sum]
        linarith
      rw [div_add_one hdR.ne', le_div_iff₀ hdR]
      linarith
    have h_exp_log_j : μ.expected_value (fun ω => |(J ω : ℝ)|) ≤ 1 + 3 * K₁ := by
      have hdR : (0 : ℝ) < delta_div_three Δ := by exact_mod_cast hd
      have term_jodatb : (Δ : ℝ) ≤ 3 * delta_div_three Δ := by
        have : (Δ : ℤ) ≤ 3 * delta_div_three Δ := by unfold delta_div_three; omega
        exact_mod_cast this
      have hle : μ.expected_value (fun ω => |(J ω : ℝ)|) ≤
          μ.expected_value (fun ω => |(valuation_log_val q ω.2.2 : ℝ) - m ω.2.2|) / delta_div_three Δ + 1 := by
        unfold finitely_supported_weighted_measure.expected_value
        calc ∑ ω ∈ μ.supp, μ.w ω * |(J ω : ℝ)|
            ≤ ∑ ω ∈ μ.supp, μ.w ω * (|(valuation_log_val q ω.2.2 : ℝ) - m ω.2.2| / delta_div_three Δ + 1) :=
              Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (existence_special_eigenvector ω) (hμ.1 ω)
          _ = (∑ ω ∈ μ.supp, μ.w ω * |(valuation_log_val q ω.2.2 : ℝ) - m ω.2.2|) / delta_div_three Δ + ∑ ω ∈ μ.supp, μ.w ω := by
              rw [Finset.sum_div, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun ω _ => ?_
              ring
          _ = _ := by rw [hμ.2]
      have hK : μ.expected_value (fun ω => |(valuation_log_val q ω.2.2 : ℝ) - m ω.2.2|) / delta_div_three Δ ≤ 3 * K₁ := by
        rw [div_le_iff₀ hdR]
        nlinarith
      linarith
    have h_e_eq_zero : 0 ≤ μ.expected_value (fun ω => |(J ω : ℝ)|) :=
      Finset.sum_nonneg fun ω _ => mul_nonneg (hμ.1 ω) (abs_nonneg _)
    have h4 : Real.log (1 + μ.expected_value fun ω => |(J ω : ℝ)|) ≤ Real.log (2 + 3 * K₁) :=
      Real.log_le_log (by linarith) (by linarith)
    unfold log_threshold_constant
    linarith
  have height_bound_3 : σ.ev_join_meet_defect P B C - τ₁.ev_join_meet_defect P B C ≤ field_data + log_threshold_constant K₁ := by
    have l_ne_one : σ.ev_join_meet_defect P B C = μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, reduce_element P σ.n ω.1)) +
        μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.2.2) (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)) := rfl
    have linear_le_tower : τ₁.ev_join_meet_defect P B C = μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, reduce_element P n' ω.1)) +
        μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.2.2) (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk mu' ω.2.2)) := rfl
    have c1 := conditional_expectation_difference_bound hE μ hμ (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, reduce_element P σ.n ω.1))
      (fun ω => (ω.1 + ω.2.1, reduce_element P n' ω.1)) (fun ω => translate_set_by_valuation q (σ.n q + lift Δ) ω.1)
      (fun ω _ ω' _ h => by
        obtain ⟨-, h2⟩ := Prod.mk.inj h
        show translate_set_by_valuation q _ ω.1 = translate_set_by_valuation q _ ω'.1
        rw [h2])
      (fun ω _ ω' _ h => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        obtain ⟨hd_one_one, h12⟩ := Prod.mk.inj h1
        show (ω.1 + ω.2.1, reduce_element P n' ω.1) = (ω'.1 + ω'.2.1, reduce_element P n' ω'.1)
        rw [hd_one_one, witte_coeff_injective _ _ h12 h2])
    have compact_solution_covering : μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => translate_set_by_valuation q (σ.n q + lift Δ) ω.1) (fun ω => (ω.1 + ω.2.1, reduce_element P σ.n ω.1)) ≤
        μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => translate_set_by_valuation q (σ.n q + lift Δ) ω.2.1) (fun ω => (ω.1 + ω.2.1, reduce_element P σ.n ω.1)) :=
      conditional_expectation_monotonicity hE μ hμ _ _ _ fun ω _ ω' _ h => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        obtain ⟨hd_one_one, -⟩ := Prod.mk.inj h1
        show translate_set_by_valuation q _ ω.1 = translate_set_by_valuation q _ ω'.1
        have h2' : translate_set_by_valuation q (σ.n q + lift Δ) ω.2.1 = translate_set_by_valuation q (σ.n q + lift Δ) ω'.2.1 := h2
        rw [height_one_spectrum_equiv_relation] at h2' ⊢
        have e : ω.1 - ω'.1 = -(ω.2.1 - ω'.2.1) := by linear_combination hd_one_one
        rw [e]
        exact neg_mem h2'
    have branch_covering := (hE μ (fun ω => translate_set_by_valuation q (σ.n q + lift Δ) ω.2.1) (fun ω => reduce_element P σ.n ω.2.1)
      (fun ω => (ω.1 + ω.2.1, reduce_element P σ.n ω.1)) hμ).2.2.2.1 (fun ω _ ω' _ h => by
        obtain ⟨hd_one_one, h12⟩ := Prod.mk.inj h
        show reduce_element P σ.n ω.2.1 = reduce_element P σ.n ω'.2.1
        funext q'
        by_cases hq' : q' ∈ P
        · rw [neighborhood_eq_iff q' σ.n _ _ hq']
          have := (neighborhood_eq_iff q' σ.n _ _ hq').1 (congrFun h12 q')
          have e : ω.2.1 - ω'.2.1 = -(ω.1 - ω'.1) := by linear_combination hd_one_one
          rw [e]
          exact neg_mem this
        · simp [reduce_element, hq'])
    have c2 := conditional_expectation_difference_bound hE μ hμ (fun ω => ω.2.2)
      (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2))
      (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk mu' ω.2.2)) (fun ω => step_three q m Δ ω.2.2)
      (fun ω _ ω' _ h => by
        obtain ⟨-, h2⟩ := Prod.mk.inj h
        show step_three q m Δ ω.2.2 = step_three q m Δ ω'.2.2
        rw [h2])
      (fun ω _ ω' _ h => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        obtain ⟨hd_one_one, h12⟩ := Prod.mk.inj h1
        obtain ⟨w_pair, h_q_pow_le_t⟩ := Prod.mk.inj h12
        have hr : mu'.r ω.2.2 ω'.2.2 := ⟨Quotient.exact h_q_pow_le_t, h2⟩
        show (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk mu' ω.2.2) =
          (ω'.1 * ω'.2.2, Quotient.mk σ.lam ω'.1, Quotient.mk mu' ω'.2.2)
        rw [hd_one_one, w_pair, Quotient.sound (s := mu') hr])
    have fiber_nonempty_under_nonvanishing := (hE μ (fun ω => step_three q m Δ ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2)
      (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)) hμ).2.2.2.1 (fun ω _ ω' _ h => by
        obtain ⟨-, h2⟩ := Prod.mk.inj h
        obtain ⟨-, blocks_eq⟩ := Prod.mk.inj h2
        exact blocks_eq)
    rw [l_ne_one, linear_le_tower]
    linarith
  have cl_plus_aj_bound : μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => (step_three q m Δ ω.2.2, translate_set_by_valuation q (σ.n q + lift Δ + step_three q m Δ ω.2.2) (ω.1 * ω.2.2))) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) - log_threshold_constant K₁ ≤
      σ.energy_functional P B C - τ₁.energy_functional P B C := by
    have hp1 : σ.energy_functional P B C = μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.1) (fun ω => reduce_element P σ.n ω.1) +
        μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.2.1) (fun ω => reduce_element P σ.n ω.2.1) +
        μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) +
        μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) +
        μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) := rfl
    have hp2 : τ₁.energy_functional P B C = μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.1) (fun ω => reduce_element P n' ω.1) +
        μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.2.1) (fun ω => reduce_element P n' ω.2.1) +
        μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) +
        μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.2.2) (fun ω => Quotient.mk mu' ω.2.2) +
        μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk F' (ω.1, ω.2.2)) := rfl
    have g1 := (hE μ (fun ω => ω.1) (fun ω => reduce_element P σ.n ω.1) (fun ω => reduce_element P n' ω.1) hμ).2.2.2.1
      (fun ω _ ω' _ h => (h_residue_eq _ _ h).1)
    have g2 := (hE μ (fun ω => ω.2.1) (fun ω => reduce_element P σ.n ω.2.1) (fun ω => reduce_element P n' ω.2.1) hμ).2.2.2.1
      (fun ω _ ω' _ h => (h_residue_eq _ _ h).1)
    have analytic_zeta_polynomial_dependence_result := (hE μ (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) (fun ω => Quotient.mk mu' ω.2.2)
      hμ).2.2.2.1 (fun ω _ ω' _ h => by
        have hr : mu'.r ω.2.2 ω'.2.2 := Quotient.exact h
        exact Quotient.sound hr.1)
    have integer_null_vector_existence_result := conditional_expectation_reverse_bound hE μ hμ (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2))
      (fun ω => Quotient.mk F' (ω.1, ω.2.2)) (fun ω => (step_three q m Δ ω.2.2, translate_set_by_valuation q (σ.n q + lift Δ + step_three q m Δ ω.2.2) (ω.1 * ω.2.2))) (fun ω _ ω' _ h => by
        have hr : F'.r (ω.1, ω.2.2) (ω'.1, ω'.2.2) := Quotient.exact h
        have norm_inv_two_real_le_one : f_pair (ω.1, ω.2.2) = f_pair (ω'.1, ω'.2.2) := hr.2
        show (Quotient.mk σ.F (ω.1, ω.2.2), f_pair (ω.1, ω.2.2)) = (Quotient.mk σ.F (ω'.1, ω'.2.2), f_pair (ω'.1, ω'.2.2))
        rw [Quotient.sound (s := σ.F) hr.1, norm_inv_two_real_le_one])
    have auxiliary_lie_divisor_coefficient_bound : μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => (step_three q m Δ ω.2.2, translate_set_by_valuation q (σ.n q + lift Δ + step_three q m Δ ω.2.2) (ω.1 * ω.2.2))) (fun ω => (Quotient.mk σ.F (ω.1, ω.2.2), ω.1 * ω.2.2)) ≤
        μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => step_three q m Δ ω.2.2) (fun ω => (Quotient.mk σ.F (ω.1, ω.2.2), ω.1 * ω.2.2)) :=
      conditional_expectation_monotonicity hE μ hμ _ _ _ fun ω _ ω' _ h => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        obtain ⟨-, h12⟩ := Prod.mk.inj h1
        have h2' : step_three q m Δ ω.2.2 = step_three q m Δ ω'.2.2 := h2
        have comp_eq_x : ω.1 * ω.2.2 = ω'.1 * ω'.2.2 := h12
        show (step_three q m Δ ω.2.2, translate_set_by_valuation q (σ.n q + lift Δ + step_three q m Δ ω.2.2) (ω.1 * ω.2.2)) =
          (step_three q m Δ ω'.2.2, translate_set_by_valuation q (σ.n q + lift Δ + step_three q m Δ ω'.2.2) (ω'.1 * ω'.2.2))
        rw [h2', comp_eq_x]
    have main_hypotheses_implication_lie_lattice_entry_bounds := (hE μ (fun ω => step_three q m Δ ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2)
      (fun ω => (Quotient.mk σ.F (ω.1, ω.2.2), ω.1 * ω.2.2)) hμ).2.2.2.1 (fun ω hω ω' h_omega_ge_half h => by
        obtain ⟨h1, -⟩ := Prod.mk.inj h
        exact Quotient.sound (v_component _ (hsupp ω hω).1 _ (hsupp ω' h_omega_ge_half).1 _ (hsupp ω hω).2.2 _ (hsupp ω' h_omega_ge_half).2.2
          (Quotient.exact h1)))
    rw [hp1, hp2]
    linarith
  have hK₂ : 0 ≤ log_threshold_constant K₁ := by
    unfold log_threshold_constant
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 + 3 * K₁ by linarith)
    linarith
  have h_def_8 : 0 ≤ field_data :=
    le_trans (hE μ (fun ω => translate_set_by_valuation q (σ.n q + lift Δ) ω.2.1) (fun ω => reduce_element P σ.n ω.2.1) (fun ω => ω) hμ).1 hy
  by_cases hlt : τ₁.energy_functional P B C < σ.energy_functional P B C
  · have hc : ¬ (σ.ev_join_meet_defect P B C - τ₁.ev_join_meet_defect P B C ≤ ε * (σ.energy_functional P B C - τ₁.energy_functional P B C)) :=
      fun h => h_place_condition ⟨reduce_polynomial_identity_to_S, h, Or.inl hlt⟩
    rw [not_le] at hc
    have h1 := mul_le_mul_of_nonneg_left cl_plus_aj_bound hε.le
    have h2 : μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => (step_three q m Δ ω.2.2, translate_set_by_valuation q (σ.n q + lift Δ + step_three q m Δ ω.2.2) (ω.1 * ω.2.2))) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) - log_threshold_constant K₁ < (log_threshold_constant K₁ + field_data) / ε := by
      rw [lt_div_iff₀ hε]
      linarith
    linarith
  · rw [not_lt] at hlt
    have : 0 ≤ (log_threshold_constant K₁ + field_data) / ε := div_nonneg (by linarith) hε.le
    linarith

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.pushforward_height_spectrum
