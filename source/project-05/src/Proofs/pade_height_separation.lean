module
public import Proofs.local_diophantine_auxiliary
public import Proofs.valuation_power_bounds
public import Proofs.good_element_degree_bound
public import Proofs.eval_substitution_lemmas
public import Proofs.local_equivalence_transfer

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_implications.Loc
open Polynomial NumberField bounded_height_framework.height_bound_implications.Core

def pade_approximation_existence (δ k₁ k₂ cN : ℕ) : Prop :=
  ∀ (L η ζ A : Type) (E : ζ → Type) [Field L] [NumberField L] [IsGalois ℚ L]
    [Fintype η] [Fintype ζ] [Fintype A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (𝒞 : local_data_structure_local_embedding_approximation_2 ℚ η ζ)
    (S : 𝒞.specialization_data_local_embedding_approximation (algebraMap ℚ L) A E) (a₀ : A) (holds_scheme_height_bounds : Bool) (Ps : Finset ℕ) (w : ℕ → well_typed_assignment L) (matrix_entrywise_norm_bound_p_adic_valuation_galois_2 : ℕ → ℕ),
    Nat.card (L ≃ₐ[ℚ] L) ≤ δ → Fintype.card A ≤ δ → (∀ i, Fintype.card (E i) ≤ δ) → 𝒞.D ≠ 0 →
    let v : ℚ[X] → L → L := fun a x => aeval x a / (𝒞.D : L)
    (∀ q ∈ Ps, Over (w q) q ∧ bounded_height_number_field_structure S.Θ (w q) q (matrix_entrywise_norm_bound_p_adic_valuation_galois_2 q) ∧ (∀ i, bounded_height_number_field_structure (S.ρ i) (w q) q (matrix_entrywise_norm_bound_p_adic_valuation_galois_2 q)) ∧
      (∀ a, valuation_le_power_local_embedding_approximation (w q) q (-matrix_entrywise_norm_bound_p_adic_valuation_galois_2 q) (v 𝒞.be (S.Θ a)) ∧ ∀ j, valuation_le_power_local_embedding_approximation (w q) q (-matrix_entrywise_norm_bound_p_adic_valuation_galois_2 q) (v (𝒞.y j) (S.Θ a))) ∧
      (∀ i σ, valuation_le_power_local_embedding_approximation (w q) q (-matrix_entrywise_norm_bound_p_adic_valuation_galois_2 q) (v (𝒞.off_diagonal_block i) (S.ρ i σ))) ∧
      (∀ j, valuation_le_power_local_embedding_approximation (w q) q 0 (v (𝒞.y j) (S.Θ a₀))) ∧ (∀ i, valuation_le_power_local_embedding_approximation (w q) q 0 (v (𝒞.off_diagonal_block i) (S.ρ i (S.s i a₀)))) ∧
      (w q).valuation L ((q : L) ^ matrix_entrywise_norm_bound_p_adic_valuation_galois_2 q) ≤ (w q).valuation L (v 𝒞.be (S.Θ a₀)) ∧
      (holds_scheme_height_bounds = false → δ < q ∧ ∀ i, valuation_rigid_element_core_diophantine_approximation (w q) (S.ρ i (S.s i a₀)))) →
    ∃ θ e' e vp β, choice_admissibility δ (cN * (1 + ∑ q ∈ Ps, (matrix_entrywise_norm_bound_p_adic_valuation_galois_2 q + 1) * Real.log q)) θ e' e vp β ∧
      (S.local_data_update θ e' e vp β).span_relation_weighted_sum_generators k₂ ∧ ∀ q ∈ Ps,
        (∀ T, (S.local_data_update θ e' e vp β).tendsto_cubic_bound T → T.valid_encoding_structure_conditional_midpoint_protocol k₁ k₂ → ∀ t ∈ T.triple_from_pair, valuation_le_power_local_embedding_approximation (w q) q 0 t) ∧
        normalized_valuation_ratio_core_diophantine_approximation (w q) q (v 𝒞.be (S.Θ a₀)) - 1 - auxiliary_degree_bound_local_embedding_approximation δ holds_scheme_height_bounds * (k₁ + 1) ≤ padicValRat q β

def local_height_separation_condition (δ k₁ k₂ c cN : ℕ) : Prop :=
  ∀ (L η ζ A : Type) (E : ζ → Type) [Field L] [NumberField L] [IsGalois ℚ L]
    [Fintype η] [Fintype ζ] [Fintype A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (𝒞 : local_data_structure_local_embedding_approximation_2 ℚ η ζ)
    (S : 𝒞.specialization_data_local_embedding_approximation (algebraMap ℚ L) A E) (a₀ : A) (τ : L →+* ℂ) (B h : ℝ),
    Fintype.card A ≤ δ → (∀ i, Fintype.card (E i) ≤ δ) → Fintype.card η + Fintype.card ζ ≤ c → 𝒞.D ≠ 0 →
    0 ≤ B → 0 ≤ h →
    let v : ℚ[X] → L → ℝ := fun a x => ‖τ (aeval x a / (𝒞.D : L))‖
    (∀ a, ‖τ (S.Θ a)‖ ≤ Real.exp B ∧ v 𝒞.be (S.Θ a) ≤ Real.exp B ∧ (∀ j, v (𝒞.y j) (S.Θ a) ≤ Real.exp B) ∧
      ∀ a' ≠ a, Real.exp (-B) ≤ ‖τ (S.Θ a - S.Θ a')‖) →
    (∀ i σ, ‖τ (S.ρ i σ)‖ ≤ Real.exp B ∧ v (𝒞.off_diagonal_block i) (S.ρ i σ) ≤ Real.exp B ∧
      ∀ σ' ≠ σ, Real.exp (-B) ≤ ‖τ (S.ρ i σ - S.ρ i σ')‖) →
    Real.exp (-B) ≤ v 𝒞.be (S.Θ a₀) → (∀ j, v (𝒞.y j) (S.Θ a₀) ≤ Real.exp h) →
    (∀ i, v (𝒞.off_diagonal_block i) (S.ρ i (S.s i a₀)) ≤ Real.exp h) →
    ∃ θ e' e vp β, choice_admissibility δ (cN * (B + 1)) θ e' e vp β ∧ (S.local_data_update θ e' e vp β).span_relation_weighted_sum_generators k₂ ∧
      (∀ T, (S.local_data_update θ e' e vp β).tendsto_cubic_bound T → T.valid_encoding_structure_conditional_midpoint_protocol k₁ k₂ → ∀ t ∈ T.triple_from_pair, ‖τ t‖ ≤ Real.exp (cN * (h + 1))) ∧
      |(β : ℝ)| ≤ 2 * v 𝒞.be (S.Θ a₀)

open valuation_power_bounds_3 in
theorem local_condition_satisfaction (term_lhsvpr : step_approximation_condition) (h_last_3 : interpolation_polynomial_existence_local_embedding_approximation) (h_param_17 : selective_vanishing_polynomial) (h_main_goal_2 : simultaneous_approximation_polynomial) (δ k₁ : ℕ) {k₂ : ℕ}
    (hk₂ : 0 < k₂) : pade_approximation_existence δ k₁ k₂ (aux_degree_bound_delta_k δ k₁) := by
  intro L η ζ A E _ _ _ _ _ _ _ _ 𝒞 S a₀ holds_scheme_height_bounds Ps w B hn hA hE hD v h
  have hδ : 0 < δ := (Fintype.card_pos_iff.2 ⟨a₀⟩).trans_le hA
  have hs : ∀ q ∈ Ps, q.Prime := fun q hq => (h q hq).1.1
  have hDL : algebraMap ℚ L 𝒞.D ≠ 0 := (_root_.map_ne_zero _).2 hD
  obtain ⟨C₀, hC, hC₁, hC₂⟩ : ∃ C₀ : ℕ, (C₀ = (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 4 ∨ C₀ = 0 ∧ holds_scheme_height_bounds = false) ∧
      C₀ ≤ (δ + 1) ^ 4 ∧ δ * C₀ ≤ auxiliary_degree_bound_local_embedding_approximation δ holds_scheme_height_bounds := by
    cases holds_scheme_height_bounds
    · exact ⟨0, Or.inr ⟨rfl, rfl⟩, Nat.zero_le _, Nat.zero_le _⟩
    · exact ⟨_, Or.inl rfl, by gcongr, by rw [auxiliary_degree_bound_local_embedding_approximation, if_pos rfl]; gcongr⟩
  have ha : ∀ q ∈ Ps, δ ≤ auxiliary_degree_bound_local_embedding_approximation δ holds_scheme_height_bounds ∨ δ < q := fun q hq => by
    rcases Bool.eq_false_or_eq_true holds_scheme_height_bounds with hc | hc
    · exact Or.inl (by rw [auxiliary_degree_bound_local_embedding_approximation, if_pos hc]; exact Nat.le_mul_of_pos_right _ (by positivity))
    · exact Or.inr ((h q hq).2.2.2.2.2.2.2.2 hc).1
  have hsep : ∀ i q, C₀ + 1 + Fintype.card (E i) ^ 2 * (2 * B q + 1) ≤ aux_expression_delta_B δ (B q) := fun i q => by
    have := hE i
    rw [aux_expression_delta_B]
    gcongr
  choose θ h_gaussian_diff integral_generator _ theta_is_integral_3 hθ using fun i => simultaneous_separating_polynomial_existence h_last_3 term_lhsvpr h_main_goal_2 (S.construct_local_element i (S.s i a₀)) Ps w B
    (fun _ => C₀) fun q hq => ⟨(h q hq).1, (h q hq).2.2.1 i, hC.imp_right fun hc =>
      ⟨hc.1, hn.trans_lt ((h q hq).2.2.2.2.2.2.2.2 hc.2).1, ((h q hq).2.2.2.2.2.2.2.2 hc.2).2 i⟩⟩
  choose e' hed h_approx_main he0 coroot_commutes_with_other_e using fun i => unit_valuation_polynomial_existence h_param_17 h_main_goal_2 (S.construct_local_element i (S.s i a₀)) Ps w B
    fun q hq => ⟨(h q hq).1, (h q hq).2.2.1 i⟩
  have psum := fun (e : ℚ[X]) q hq => sum_power_valuation_bound (h q hq).1 (fun a => aeval (S.Θ a) e)
    ((S.galois_action_def a₀).witt_congruence_pair (w q)) (a₀ := a₀) ⟨AlgEquiv.refl, fun _ => rfl, rfl⟩ (N := aux_expression_delta_B_linear δ (B q)) hA
    (by rw [aux_expression_delta_B_linear]; omega) (ha q hq) hk₂
  obtain ⟨e, hd, hh, kernel_nonzero, he⟩ : ∃ e : ℚ[X], e.degree < δ ∧
      (∀ k, Height.logHeight₁ (e.coeff k) ≤ aux_degree_bound_delta_k δ k₁ * (1 + ∑ q ∈ Ps, (B q + 1) * Real.log q)) ∧
      ∑ a, aeval (S.Θ a) e ^ k₂ ≠ 0 ∧ ∀ q ∈ Ps, ∀ a, valuation_le_power_local_embedding_approximation (w q) q 0 (aeval (S.Θ a) e) ∧
        ((S.galois_action_def a₀).witt_congruence_pair (w q) a → valuation_le_power_local_embedding_approximation (w q) q (aux_expression_delta_B_linear δ (B q)) (aeval (S.Θ a) e - 1)) ∧
        (¬ (S.galois_action_def a₀).witt_congruence_pair (w q) a → valuation_le_power_local_embedding_approximation (w q) q (aux_expression_delta_B_linear δ (B q)) (aeval (S.Θ a) e)) := by
    rcases Ps.eq_empty_or_nonempty with hP | ⟨q, hq⟩
    · refine ⟨1, by rw [degree_one]; exact_mod_cast hδ, fun k => ?_, ?_, by simp [hP]⟩
      · rw [coeff_one, hP]
        split_ifs <;> simp
      · simpa using (Fintype.card_pos_iff.2 ⟨a₀⟩).ne'
    · obtain ⟨e, hd, hh, he⟩ := congruence_controlled_polynomial_existence h_param_17 h_main_goal_2 (S.galois_action_def a₀) Ps w B (fun q => aux_expression_delta_B_linear δ (B q))
        fun q hq => ⟨(h q hq).1, (h q hq).2.1⟩
      exact ⟨e, hd.trans_le (by exact_mod_cast hA), coefficient_height_bound_valuation_power_bounds_4 k₁ hA (fun _ => le_rfl) hh,
        (psum e q hq (he q hq)).ne_zero_of_equiv (h q hq).1, he⟩
  let m : ℕ → ℤ := fun q => ⌊normalized_valuation_ratio_core_diophantine_approximation (w q) q (v 𝒞.be (S.Θ a₀))⌋
  have hm : ∀ q ∈ Ps, valuation_le_power_local_embedding_approximation (w q) q (m q) (v 𝒞.be (S.Θ a₀)) ∧ -(B q : ℤ) ≤ m q ∧ m q ≤ B q := fun q hq => by
    have h1 : valuation_power_le_element (w q) q (B q) (v 𝒞.be (S.Θ a₀)) := by
      rw [valuation_power_le_element, zpow_natCast, ← map_pow]
      exact (h q hq).2.2.2.2.2.2.2.1
    have h2 := valuation_le_floor_bound (h q hq).1 (h1.ne_zero_of_equiv (h q hq).1)
    refine ⟨valuation_bound_iff_local_embedding_approximation.2 h2, congruence_implies_floor_bound (h q hq).1 (h1.ne_zero_of_equiv (h q hq).1) ((h q hq).2.2.2.1 a₀).1, ?_⟩
    by_contra hlt
    exact (pow_strict_anti_mono_of_lt_one (over_nat_cast_valuation_ne_zero (h q hq).1) (prime_valuation_lt_one (h q hq).1)
      (not_le.1 hlt)).not_ge (le_trans h1 h2)
  have hK : (auxiliary_degree_bound_local_embedding_approximation δ holds_scheme_height_bounds : ℤ) * (k₁ + 1) + 1 ≤ aux_degree_bound_delta_k δ k₁ := by exact_mod_cast auxiliary_inequality δ k₁ holds_scheme_height_bounds
  have ha0 : (0 : ℤ) ≤ auxiliary_degree_bound_local_embedding_approximation δ holds_scheme_height_bounds := Int.natCast_nonneg _
  have hak : (0 : ℤ) ≤ auxiliary_degree_bound_local_embedding_approximation δ holds_scheme_height_bounds * k₁ := by positivity
  have h_param_ineq : ∀ q, (B q : ℤ) ≤ aux_degree_bound_delta_k δ k₁ * B q := fun q =>
    le_mul_of_one_le_left (Int.natCast_nonneg _) (by linarith)
  have hP0 := fun n => (_root_.map_ne_zero (algebraMap ℚ L)).2 (prime_power_product_nonzero (fun q hq => (hs q hq).ne_zero) n)
  refine ⟨θ, e', e, prime_part_ideal Ps fun _ => auxiliary_degree_bound_local_embedding_approximation δ holds_scheme_height_bounds, prime_part_ideal Ps fun q => m q - auxiliary_degree_bound_local_embedding_approximation δ holds_scheme_height_bounds * (k₁ + 1),
    ⟨?_, rational_height_bound_valuation_power_bounds_4 hs fun q _ => ?_, rational_height_bound_valuation_power_bounds_4 hs fun q hq => ?_⟩,
    ⟨hDL, hP0 _, hP0 _, theta_is_integral_3, he0, kernel_nonzero⟩, fun q hq => ⟨fun T hF hT => ?_, ?_⟩⟩
  · rintro a ((⟨i, rfl⟩ | ⟨i, rfl⟩) | rfl)
    · exact ⟨(h_gaussian_diff i).trans_le (by exact_mod_cast hE i), coefficient_height_bound_valuation_power_bounds_4 k₁ (hE i) (fun q => (hsep i q).trans (by
        have := Nat.le_mul_of_pos_left (aux_expression_delta_B δ (B q)) hδ
        rw [aux_expression_delta_B_linear]
        omega)) (integral_generator i)⟩
    · exact ⟨(hed i).trans_le (by exact_mod_cast hE i), coefficient_height_bound_valuation_power_bounds_4 k₁ (hE i) (fun q => by
        rw [aux_expression_delta_B_linear]
        omega) (h_approx_main i)⟩
    · exact ⟨hd, hh⟩
  · rw [abs_of_nonneg ha0]
    linarith [h_param_ineq q, Int.natCast_nonneg (B q)]
  · obtain ⟨-, h1, h2⟩ := hm q hq
    rw [abs_le]
    constructor <;> linarith [h_param_ineq q]
  · obtain ⟨hq', -, -, hb, z_decomposition, hy₀, hz₀, -⟩ := h q hq
    obtain ⟨f₁, f₂, f₃, f₄, f₅⟩ := hF
    have div : ∀ {x y : L}, algebraMap ℚ L 𝒞.D * x = y → x = y / (𝒞.D : L) := fun hxy => by
      rw [← hxy, ← eq_ratCast (algebraMap ℚ L), mul_div_cancel_left₀ _ hDL]
    have h_sum_eq_4 : ∀ i σ, T.sc_nnreal i σ = aeval (S.ρ i σ) (θ i) := fun i σ => (f₄ i σ).1
    have ep_aeval_formula : ∀ i σ, T.ep' i σ = aeval (S.ρ i σ) (e' i) := fun i σ => (f₄ i σ).2.1
    have int_mv_polynomial_eval : ∀ i σ, T.z i σ = v (𝒞.off_diagonal_block i) (S.ρ i σ) := fun i σ => div (f₄ i σ).2.2
    have poly_range_aeval : ∀ a, T.case_2 a = aeval (S.Θ a) e := fun a => (f₅ a).1
    have h_t_be_eq : ∀ a, T.be a = v 𝒞.be (S.Θ a) := fun a => div (f₅ a).2.1
    have eval_mv_poly_map : ∀ j a, T.y j a = v (𝒞.y j) (S.Θ a) := fun j a => div ((f₅ a).2.2 j)
    have evaluation_map_composed : (w q).valuation L T.vp = (w q).valuation L (q : L) ^ (auxiliary_degree_bound_local_embedding_approximation δ holds_scheme_height_bounds : ℤ) :=
      f₂ ▸ rational_product_valuation hs _ hq' hq
    have eβ : (w q).valuation L T.β = (w q).valuation L (q : L) ^ (m q - auxiliary_degree_bound_local_embedding_approximation δ holds_scheme_height_bounds * (k₁ + 1)) :=
      f₃ ▸ rational_product_valuation hs _ hq' hq
    refine tree_valuation_bounded T hq' hT (a := auxiliary_degree_bound_local_embedding_approximation δ holds_scheme_height_bounds) (B := B q) (G := δ * aux_expression_delta_B δ (B q))
      (N := aux_expression_delta_B_linear δ (B q)) (m := m q) ((S.galois_action_def a₀).witt_congruence_pair (w q)) (fun i => (S.construct_local_element i (S.s i a₀)).witt_congruence_pair (w q))
      (fun i a ha => by rw [f₁]; exact S.specialization_preserved_under_section ha i) (by rw [aux_expression_delta_B_linear]; omega) (hm q hq).2.2
      (fun i σ => h_sum_eq_4 i σ ▸ (hθ i q hq).1 σ) (fun i σ => ep_aeval_formula i σ ▸ coroot_commutes_with_other_e i q hq σ)
      (fun i σ => int_mv_polynomial_eval i σ ▸ ⟨fun hn => valuation_transfer_along_relation _ hn _ _ (hz₀ i), z_decomposition i σ⟩) (fun i σ => ⟨fun hn => ?_, ?_⟩)
      (fun a => poly_range_aeval a ▸ ⟨(he q hq a).1, (he q hq a).2.2⟩)
      (fun j a => eval_mv_poly_map j a ▸ ⟨fun hn => valuation_transfer_along_relation _ hn _ _ (hy₀ j), (hb a).2 j⟩)
      (fun a => h_t_be_eq a ▸ ⟨fun hn => valuation_transfer_along_relation _ hn _ _ (hm q hq).1, (hb a).1⟩) (valuation_bound_iff_local_embedding_approximation.2 evaluation_map_composed.le) ?_ ?_
    · refine product_valuation_lower_bound hq' _ σ (hE i) hC₂ fun j hj => ?_
      rw [h_sum_eq_4, h_sum_eq_4]
      exact valuation_difference_bound_valuation_power_bounds_4 _ hn hj _ (hθ i q hq).2.2
    · refine product_valuation_lower_bound hq' _ σ (hE i) (Nat.mul_le_mul_left δ (hsep i q)) fun j hj => ?_
      rw [h_sum_eq_4, h_sum_eq_4]
      exact (not_le.1 (mt valuation_bound_iff_local_embedding_approximation.2 ((hθ i q hq).2.1 σ j hj.symm))).le
    · rw [valuation_power_le_element, map_mul, map_pow, evaluation_map_composed, eβ, ← zpow_natCast, ← zpow_mul,
        ← zpow_add₀ (over_nat_cast_valuation_ne_zero hq')]
      exact valuation_power_antitone hq' (by push_cast; omega)
    · simp only [poly_range_aeval]
      exact psum e q hq (he q hq)
  · rw [padicVal_prime_power_product hs _ hq]
    push_cast
    linarith [Int.sub_one_lt_floor (normalized_valuation_ratio_core_diophantine_approximation (w q) q (v 𝒞.be (S.Θ a₀)))]

variable {γ σ ν η ζ φ : Type} [Fintype η] [Fintype ζ] {𝒜 : polynomial_data_structure γ (σ ⊕ ν) η ζ φ} {δ k k₁ k₂ M N : ℕ}
  {D' : MvPolynomial (γ ⊕ (σ ⊕ local_state_type ν ζ φ δ)) ℤ} {b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ local_state_type ν ζ φ δ)) ℤ}

theorem local_height_bound_main {e_image_finset cN : ℕ} (transcendence_linear_dependence_from_unique_derivation : local_diophantine_approximation 𝒜 δ k 𝒜.inf e_image_finset) (pow_le_house_pow : local_height_separation_condition δ k₁ k₂ (Fintype.card η + Fintype.card ζ) cN)
    (h_degree_bound_17 : local_solvability_property (extend_polynomial_system 𝒜 δ none) k₁ k₂ D' N b) : local_archimedean_auxiliary 𝒜 δ k N D' b (cN * (e_image_finset + 1)) := by
  intro J c t L _ _ _ ϑ τ h existence_special_eigenvector hh hy hz
  obtain ⟨A, E, _, _, _, S, a₀, _, hΘ, hA, hE, -, -, -, hτ⟩ := transcendence_linear_dependence_from_unique_derivation J c t L ϑ existence_special_eigenvector
  obtain ⟨tau_witness, rho_bound, h_tau_result⟩ := hτ τ
  have left_kernel_of_one_minus_eps : 1 ≤ J := existence_special_eigenvector.size.1
  have hD : (trivial_polynomial_system 𝒜 𝒜.inf c t).D ≠ 0 := existence_special_eigenvector.with_forms_holds.2.1
  have hxi : ∀ i, S.ρ i (S.s i a₀) = 𝒜.a2_2 c t ϑ 𝒜.inf i := by
    intro i
    rw [← S.sc_nnreal i a₀, hΘ]
    exact eval_map_algebra_map_eq c t _ ϑ
  have complex_sign_to_zmod2 : ∀ (P : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) (x : L),
      aeval x (P.map (mv_eval_with_integer_and_ring_vars c t)) / (((trivial_polynomial_system 𝒜 𝒜.inf c t).D : ℚ) : L) =
        eval_mod_p c (polynomial_data_structure.scaled_base_point t L) x P / mv_eval_with_integer_and_ring_vars c (polynomial_data_structure.scaled_base_point t L) 𝒜.D := fun P x =>
    congrArg₂ (· / ·) (by rw [aeval_def]; exact eval_map_algebra_map_eq c t P x) (eval_map_coe_commute c t 𝒜.D)
  have y_coord : ∀ j, ‖τ (aeval (S.Θ a₀) ((trivial_polynomial_system 𝒜 𝒜.inf c t).y j) / (((trivial_polynomial_system 𝒜 𝒜.inf c t).D : ℚ) : L))‖ ≤
      Real.exp h := fun j => by
    rw [hΘ]; exact (congrArg (fun z => ‖τ z‖) (complex_sign_to_zmod2 _ ϑ)).le.trans (hy j)
  have one_point_measure_def : ∀ i, ‖τ (aeval (S.ρ i (S.s i a₀)) ((trivial_polynomial_system 𝒜 𝒜.inf c t).off_diagonal_block i) /
      (((trivial_polynomial_system 𝒜 𝒜.inf c t).D : ℚ) : L))‖ ≤ Real.exp h := fun i => by
    rw [hxi i]; exact (congrArg (fun z => ‖τ z‖) (complex_sign_to_zmod2 _ _)).le.trans (hz i)
  have hbe : aeval (S.Θ a₀) (trivial_polynomial_system 𝒜 𝒜.inf c t).be / (((trivial_polynomial_system 𝒜 𝒜.inf c t).D : ℚ) : L) =
      𝒜.evaluate_be_over_D c t ϑ 𝒜.inf := by
    rw [hΘ]; exact complex_sign_to_zmod2 _ ϑ
  obtain ⟨θ, e', e, vp, β, h_2, symplectic_faithful, h_intro_4, hβ⟩ :=
    pow_le_house_pow L η ζ A E (trivial_polynomial_system 𝒜 𝒜.inf c t) S a₀ τ (e_image_finset * J) h hA hE le_rfl hD
      (mul_nonneg (Nat.cast_nonneg _) (by linarith)) hh tau_witness rho_bound h_tau_result y_coord one_point_measure_def
  have total_coeff_degree : ∀ p ∈ Set.range θ ∪ Set.range e' ∪ {e}, p.degree < δ := fun p hp => (h_2.1 p hp).1
  have key : (cN : ℝ) * (e_image_finset * J + 1) ≤ ((cN * (e_image_finset + 1) : ℕ) : ℝ) * J := by
    push_cast
    nlinarith [(Nat.cast_nonneg cN : (0 : ℝ) ≤ cN), (Nat.cast_nonneg e_image_finset : (0 : ℝ) ≤ e_image_finset)]
  have beta_ne_zero_2 : β ≠ 0 := fun h0 => symplectic_faithful.2.2.1 (by
    change algebraMap ℚ L β = 0
    rw [h0, map_zero])
  refine ⟨local_coefficient_map θ e' e vp β, fun v => ?_, by simpa [local_coefficient_map] using beta_ne_zero_2, ?_, fun t' germ_weighted_count fiber_sign_card_bound => ?_⟩
  · rcases v with ⟨i, j, l⟩ | l | j
    · simp only [local_coefficient_map]
      split_ifs
      · exact ((h_2.1 (θ i) (by simp)).2 l).trans key
      · exact ((h_2.1 (e' i) (by simp)).2 l).trans key
    · exact ((h_2.1 e (by simp)).2 l).trans key
    · simp only [local_coefficient_map]
      split_ifs
      · exact h_2.2.1.trans key
      · exact h_2.2.2.trans key
  · have : |(β : ℝ)| ≤ 2 * ‖τ (𝒜.evaluate_be_over_D c t ϑ 𝒜.inf)‖ := by rw [← hbe]; exact hβ
    simpa [local_coefficient_map] using this
  · have h_sum_le_tower := local_equivalence_from_data (L := L) 𝒜 δ c t θ e' e vp β
      (fun i => total_coeff_degree _ (by simp)) (fun i => total_coeff_degree _ (by simp)) (total_coeff_degree _ (by simp)) t' germ_weighted_count fiber_sign_card_bound
    obtain ⟨-, hCS⟩ := h_degree_bound_17 L (mv_eval_with_integer_and_ring_vars c fun l => (t' l : L))
    obtain ⟨unit_witness, hunit⟩ := hCS A E (h_sum_le_tower.transfer_solution (S.local_data_update θ e' e vp β))
    have mv_eval_ne_zero : mv_eval_with_integer_and_ring_vars c (fun l => (t' l : L)) D' ≠ 0 := unit_witness ((h_sum_le_tower.transfer_solution_bound _ k₂).2 symplectic_faithful)
    refine ⟨fun h0 => mv_eval_ne_zero (by rw [← eval_map_coe_commute, h0, Rat.cast_zero]), fun a => ?_⟩
    obtain ⟨T, r, h_good_regime, h_theta_param, hr, hrange⟩ := hunit (isUnit_iff_ne_zero.2 mv_eval_ne_zero)
    have two_r_t_eq_rho : r a ∈ T.triple_from_pair := hrange ▸ Set.mem_range_self a
    have hb := h_intro_4 T ((h_sum_le_tower.transfer_solution_predicate _ T).1 h_good_regime) h_theta_param (r a) two_r_t_eq_rho
    have hra : ((mv_eval_with_integer_and_ring_vars c t' (b a) / mv_eval_with_integer_and_ring_vars c t' D' ^ N : ℚ) : L) = r a := by
      rw [Rat.cast_div, Rat.cast_pow, eval_map_coe_commute, eval_map_coe_commute, ← hr a]
      exact mul_div_cancel_left₀ _ (pow_ne_zero _ mv_eval_ne_zero)
    have hnorm : ∀ x : ℚ, ‖τ (x : L)‖ = |(x : ℝ)| := fun x => by
      rw [map_ratCast, ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
    rw [← hnorm, hra]
    refine hb.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ (by linarith)))
    push_cast
    nlinarith [(Nat.cast_nonneg cN : (0 : ℝ) ≤ cN), (Nat.cast_nonneg e_image_finset : (0 : ℝ) ≤ e_image_finset)]

namespace field_extension_data

theorem algebra_map_comp_eval {γ ι L : Type} [Field L] [NumberField L] (c : γ → ℤ) (t : ι → ℚ) :
    (algebraMap ℚ L).comp (mv_eval_with_integer_and_ring_vars c t) = mv_eval_with_integer_and_ring_vars c (fun l => (t l : L)) := by
  rw [eval_substitution_comp_ring_hom]; congr 1

theorem eval_map_algebra_map_eq {γ ι L : Type} [Field L] [NumberField L] (c : γ → ℤ) (t : ι → ℚ)
    (P : (MvPolynomial (γ ⊕ ι) ℤ)[X]) (x : L) :
    (P.map (mv_eval_with_integer_and_ring_vars c t)).eval₂ (algebraMap ℚ L) x = eval_mod_p c (fun l => (t l : L)) x P := by
  rw [eval₂_map, algebra_map_comp_eval]; rfl

theorem rename_comp_evaluation_eq {γ σ ν ζ φ L : Type} [Field L] [NumberField L] {δ : ℕ} (c : γ → ℤ)
    (t : σ ⊕ ν → ℚ) (t' : σ ⊕ local_state_type ν ζ φ δ → ℚ) (ht : t' ∘ sum_map_inl_x = t) :
    (mv_eval_with_integer_and_ring_vars c fun l => (t' l : L)).comp
        (MvPolynomial.rename (R := ℤ) (Sum.map id (sum_map_inl_x (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom =
      (algebraMap ℚ L).comp (mv_eval_with_integer_and_ring_vars c t) := by
  subst ht
  rw [algebra_map_comp_eval]
  refine MvPolynomial.ringHom_ext (fun n => ?_) (fun i => ?_)
  · simp [mv_eval_with_integer_and_ring_vars]
  · rcases i with g | l <;> simp [mv_eval_with_integer_and_ring_vars, sum_map_inl_x]

theorem local_height_bound_with_section (h_padic_val_bound : sum_padic_valuations_le_log_local_embedding_approximation_2) (valuation_agreement : valuation_padic_agreement) {g : φ} {C_times_plus_T_pow cN : ℕ} (hS : local_diophantine_approximation 𝒜 δ k g C_times_plus_T_pow)
    (hN : pade_approximation_existence δ k₁ k₂ cN) (h_degree_bound_17 : local_solvability_property (extend_polynomial_system 𝒜 δ (some g)) k₁ k₂ D' N b) :
    local_p_adic_auxiliary 𝒜 δ k k₁ N g D' b (cN * (1 + C_times_plus_T_pow + k)) := by
  intro J c t L _ _ _ ϑ Ps w existence_special_eigenvector h_product_factorization hPs
  obtain ⟨A, E, _, _, _, S, a₀, V, hΘ, hA, hE, hV0, h_mul_le_mul_5, hfin, -⟩ := hS J c t L ϑ existence_special_eigenvector
  obtain ⟨w', hw'⟩ : ∃ w' : ℕ → well_typed_assignment L, ∀ p : Nat.Primes, w' p = w p :=
    ⟨fun n => if h : n.Prime then w ⟨n, h⟩ else w ⟨2, Nat.prime_two⟩, fun p => dite_eq_left p.2⟩
  have hx : ∀ i, S.ρ i (S.s i a₀) = 𝒜.a2_2 c t ϑ g i := fun i => by
    rw [← S.sc_nnreal i a₀, hΘ]; exact eval_map_algebra_map_eq c t (𝒜.sc_nnreal g i) ϑ
  obtain ⟨θ, e', e, vp, β, local_smoothness, symplectic_faithful, hq⟩ := hN L η ζ A E (trivial_polynomial_system 𝒜 g c t) S a₀ (𝒜.holds_scheme_height_bounds g)
    (Ps.image fun p : Nat.Primes => (p : ℕ)) w' (fun q => padicValNat q V) existence_special_eigenvector.field.1 hA hE
    existence_special_eigenvector.with_forms_holds.2.1 (by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨h_open_prop, hyv, evaluation_degree_bound_weighted_homogeneity_evaluation_integral, h_basis_ext⟩ := hPs p hp
      obtain ⟨h1, h2, h3, h4, h5⟩ := hfin (w p) p h_open_prop
      rw [hw' p]
      refine ⟨h_open_prop, h1, h2, h3, h4, fun j => ?_, fun i => ?_, h5, fun hc => ⟨(h_basis_ext hc).1, fun i => ?_⟩⟩
      · show (w p).valuation L (aeval (S.Θ a₀) ((𝒜.y g j).map (mv_eval_with_integer_and_ring_vars c t)) / ((mv_eval_with_integer_and_ring_vars c t 𝒜.D : ℚ) : L)) ≤
          (w p).valuation L (((p : ℕ) : L) ^ (0 : ℤ))
        rw [hΘ, aeval_div_substitution_eq, zpow_zero, map_one]; exact hyv j
      · show (w p).valuation L (aeval (S.ρ i (S.s i a₀)) ((𝒜.off_diagonal_block g i).map (mv_eval_with_integer_and_ring_vars c t)) /
          ((mv_eval_with_integer_and_ring_vars c t 𝒜.D : ℚ) : L)) ≤ (w p).valuation L (((p : ℕ) : L) ^ (0 : ℤ))
        rw [hx i, aeval_div_substitution_eq, zpow_zero, map_one]; exact evaluation_degree_bound_weighted_homogeneity_evaluation_integral i
      · rw [hx i]; exact (h_basis_ext hc).2 i)
  have hH : (cN : ℝ) * (1 + ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)),
      ((padicValNat q V : ℝ) + 1) * Real.log q) ≤ ((cN * (1 + C_times_plus_T_pow + k) : ℕ) : ℝ) * J := by
    have h_finrank_le_s := h_padic_val_bound V (Ps.image fun p : Nat.Primes => (p : ℕ)) hV0 fun q hq => by
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hq; exact p.2
    have hsum : ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)), Real.log q ≤ k * J := by
      rw [Finset.sum_image (g := fun p : Nat.Primes => (p : ℕ)) fun a _ b _ h => Subtype.ext h]; exact h_product_factorization
    rw [← sub_nonneg]
    have left_kernel_of_one_minus_eps := existence_special_eigenvector.size.1
    have pow_le_house_pow : (0 : ℝ) ≤ cN := Nat.cast_nonneg _
    have hsplit : ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)), ((padicValNat q V : ℝ) + 1) * Real.log q =
        ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)), (padicValNat q V : ℝ) * Real.log q +
          ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)), Real.log q := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun q _ => by ring
    rw [hsplit]; push_cast
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add (h_finrank_le_s.trans h_mul_le_mul_5) hsum) pow_le_house_pow,
      mul_le_mul_of_nonneg_left left_kernel_of_one_minus_eps pow_le_house_pow]
  refine ⟨coefficient_extraction_map_local_embedding_approximation δ θ e' e vp β, fun v => ?_,
    fun h0 => symplectic_faithful.2.2.1 (by show algebraMap ℚ L β = 0; rw [show β = 0 from h0, map_zero]),
    fun p hp => ?_, fun t' ht hY => ?_⟩
  · rcases v with ⟨i, j, k⟩ | k | j
    · fin_cases j
      · exact ((local_smoothness.1 (θ i) (by simp)).2 k).trans hH
      · exact ((local_smoothness.1 (e' i) (by simp)).2 k).trans hH
    · exact ((local_smoothness.1 e (by simp)).2 k).trans hH
    · fin_cases j
      · exact local_smoothness.2.1.trans hH
      · exact local_smoothness.2.2.trans hH
  · have hbv : aeval (S.Θ a₀) ((𝒜.be g).map (mv_eval_with_integer_and_ring_vars c t)) / ((mv_eval_with_integer_and_ring_vars c t 𝒜.D : ℚ) : L) = 𝒜.evaluate_be_over_D c t ϑ g := by
      rw [hΘ]; exact aeval_div_substitution_eq c t (𝒜.be g) 𝒜.D ϑ
    have prime_spec_base_iff := (hq p (Finset.mem_image_of_mem _ hp)).2
    rw [hw' p] at prime_spec_base_iff
    rw [← hbv]; exact prime_spec_base_iff
  · have total_coeff_degree : ∀ a ∈ Set.range θ ∪ Set.range e' ∪ {e}, a.degree < δ := fun a ha => (local_smoothness.1 a ha).1
    have hSI : (extend_polynomial_system 𝒜 δ (some g)).compatible_data_structure (mv_eval_with_integer_and_ring_vars c fun l => (t' l : L))
        ((trivial_polynomial_system 𝒜 g c t).local_data_update θ e' e vp β) (algebraMap ℚ L) :=
      { D := RingHom.congr_fun (rename_comp_evaluation_eq c t t' ht) 𝒜.D
        vp := (eval_substitution_X_inr c t' (some g) (.inr (.inr 0))).trans (by rw [hY]; rfl)
        β := (eval_substitution_X_inr c t' (some g) (.inr (.inr 1))).trans (by rw [hY]; rfl)
        W := map_rename_substitution_eq c t t' ht 𝒜.W
        be := map_rename_substitution_eq c t t' ht (𝒜.be g)
        e := poly_map_coefficient_match _ _ (fun k => MvPolynomial.X (Sum.inr (build_triple (σ := σ) (some g) (.inr (.inl k)))))
          e (total_coeff_degree e (by simp)) fun k => (eval_substitution_X_inr c t' (some g) (.inr (.inl k))).trans (by rw [hY]; rfl)
        y := fun j => map_rename_substitution_eq c t t' ht (𝒜.y g j)
        sc_nnreal := fun i => map_rename_substitution_eq c t t' ht (𝒜.sc_nnreal g i)
        substitution_preserves_property := fun i => map_rename_substitution_eq c t t' ht (𝒜.substitution_preserves_property g i)
        off_diagonal_block := fun i => map_rename_substitution_eq c t t' ht (𝒜.off_diagonal_block g i)
        θ := fun i => poly_map_coefficient_match _ _
          (fun k => MvPolynomial.X (Sum.inr (build_triple (σ := σ) (some g) (.inl (i, 0, k))))) (θ i) (total_coeff_degree _ (by simp))
          fun k => (eval_substitution_X_inr c t' (some g) (.inl (i, 0, k))).trans (by rw [hY]; rfl)
        e' := fun i => poly_map_coefficient_match _ _
          (fun k => MvPolynomial.X (Sum.inr (build_triple (σ := σ) (some g) (.inl (i, 1, k))))) (e' i) (total_coeff_degree _ (by simp))
          fun k => (eval_substitution_X_inr c t' (some g) (.inl (i, 1, k))).trans (by rw [hY]; rfl) }
    obtain ⟨-, hC⟩ := h_degree_bound_17 L (mv_eval_with_integer_and_ring_vars c fun l => (t' l : L))
    obtain ⟨hgen, hunit⟩ := hC A E ((S.local_data_update θ e' e vp β).transfer_solution_along_compatible hSI)
    have h_map_eq_9 := hgen (local_data_structure_local_embedding_approximation_2.specialization_data_local_embedding_approximation.preserved_property_under_transfer hSI _ symplectic_faithful)
    have hχ : ∀ P, mv_eval_with_integer_and_ring_vars c (fun l => (t' l : L)) P = ((mv_eval_with_integer_and_ring_vars c t' P : ℚ) : L) := fun P => by
      rw [← eval_substitution_algebra_map_poly, eq_ratCast]
    have disc_ne_zero : mv_eval_with_integer_and_ring_vars c t' D' ≠ 0 := fun h => h_map_eq_9 (by rw [hχ, h, Rat.cast_zero])
    obtain ⟨T, r, unit_factorization, intro_hypothesis, hr, hrange⟩ := hunit (isUnit_iff_ne_zero.mpr h_map_eq_9)
    refine ⟨disc_ne_zero, fun p hp a => ?_⟩
    have const_fn_bound := (hq p (Finset.mem_image_of_mem _ hp)).1 T (local_data_structure_local_embedding_approximation_2.specialization_data_local_embedding_approximation.preserved_under_transfer hSI _ unit_factorization) intro_hypothesis (r a)
      (by rw [← hrange]; exact Set.mem_range_self a)
    rw [hw' p] at const_fn_bound
    have hra : r a = ((mv_eval_with_integer_and_ring_vars c t' (b a) / mv_eval_with_integer_and_ring_vars c t' D' ^ N : ℚ) : L) := by
      have h1 := hr a
      rw [hχ, hχ] at h1
      rw [Rat.cast_div, Rat.cast_pow, eq_div_iff (pow_ne_zero _ (by exact_mod_cast disc_ne_zero)), mul_comm]
      exact h1
    rw [hra] at const_fn_bound
    by_cases hx0 : mv_eval_with_integer_and_ring_vars c t' (b a) / mv_eval_with_integer_and_ring_vars c t' D' ^ N = 0
    · simp [hx0]
    · exact (valuation_agreement L (w p) p 0 _ (hPs p hp).1 hx0).mp const_fn_bound

def global_height_constant_def (e : ℕ → ℕ) (G : ℕ) : ℕ := aux_degree_bound_delta_k G G * (1 + e G + G)
def global_degree_constant_def (e : ℕ → ℕ) (G : ℕ) : ℕ := degree_bound_formula_local_embedding_approximation G G G * (e G + 1)

theorem global_height_bound_teichmuller_lift_bounds (h_padic_val_bound : sum_padic_valuations_le_log_local_embedding_approximation_2) (valuation_agreement : valuation_padic_agreement) (term_lhsvpr : step_approximation_condition) (h_last_3 : interpolation_polynomial_existence_local_embedding_approximation) (h_param_17 : selective_vanishing_polynomial)
    (h_main_goal_2 : simultaneous_approximation_polynomial) {e : ℕ → ℕ} (hS : local_property_e_family e) : local_p_adic_property_e_family (global_height_constant_def e) := by
  intro γ σ ν η ζ φ _ _ _ _ _ 𝒜 δ k k₁ k₂ M N G g D' b hA hG hk₂ h_degree_bound_17 J c t L _ _ _ ϑ Ps w existence_special_eigenvector hsum hPs
  obtain ⟨Y, h₁, h₂⟩ := local_height_bound_with_section h_padic_val_bound valuation_agreement (hS γ σ ν η ζ φ 𝒜 δ k G g hA (by omega))
    (local_condition_satisfaction term_lhsvpr h_last_3 h_param_17 h_main_goal_2 δ k₁ hk₂) h_degree_bound_17 J c t L ϑ Ps w existence_special_eigenvector hsum hPs
  refine ⟨Y, fun v => (h₁ v).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (zero_le_one.trans existence_special_eigenvector.size.1)), h₂⟩
  unfold global_height_constant_def aux_degree_bound_delta_k
  gcongr <;> omega

theorem global_degree_bound (h_coeff_bounded_2 : complex_approximation_polynomial) {e : ℕ → ℕ} (hS : local_property_e_family e) : local_archimedean_property_e_family (global_degree_constant_def e) := by
  intro γ σ ν η ζ φ _ _ _ _ _ 𝒜 δ k k₁ k₂ M N G D' b hA hG hk₂ h_degree_bound_17 J c t L _ _ _ ϑ τ h existence_special_eigenvector hh hy hz
  obtain ⟨Y, h₁, h₂, h₃, h₄⟩ := local_height_bound_main (hS γ σ ν η ζ φ 𝒜 δ k G _ hA (by omega)) (main_theorem_40 h_coeff_bounded_2 δ k₁ k₂ _ hk₂) h_degree_bound_17
    J c t L ϑ τ h existence_special_eigenvector hh hy hz
  have le : ((degree_bound_formula_local_embedding_approximation δ k₂ (Fintype.card η + Fintype.card ζ) * (e G + 1) : ℕ) : ℝ) ≤ global_degree_constant_def e G := by
    refine Nat.cast_le.2 ?_
    unfold global_degree_constant_def degree_bound_formula_local_embedding_approximation
    gcongr <;> omega
  exact ⟨Y, fun v => (h₁ v).trans (mul_le_mul_of_nonneg_right le (zero_le_one.trans existence_special_eigenvector.size.1)), h₂, h₃, fun t' a a' =>
    ⟨(h₄ t' a a').1, fun i => ((h₄ t' a a').2 i).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right le (by positivity)))⟩⟩

end field_extension_data
end bounded_height_framework.height_bound_implications.Loc
