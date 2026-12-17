import Proofs.ramification_valuation_bounds
import Proofs.ramification_finiteness
import Proofs.finite_place_correspondence
import Proofs.log_bound_factorial_split
import Proofs.finite_place_norm_bounds
import Proofs.complex_det_bound
import Proofs.growth_bound_jacobian
import Proofs.iterate_grow_dominance
import Mathlib.NumberTheory.Primorial
import Proofs.scaled_matrix_leading_coefficient
import Proofs.frame_evaluation_height_bound
import Proofs.height_bound_generator_system
import Proofs.etale_point_height_bound
import Proofs.linear_system_lifting_chain
import Proofs.polynomial_degree_height_bounds
import Proofs.substitution_polynomial_transfer
import Proofs.approximation_rational_bounds
import Proofs.jacobian_nonvanishing
import Proofs.mv_poly_split_height
import Proofs.height_bound_polynomial_generators
import Proofs.power_bound_inequalities
import Proofs.tower_exponential_bounds

namespace bounded_height_framework.field_jacobian_criterion_main.cone_module_product_expansion

theorem parametrized_bound_implication : step_input_to_final :=
  theorem_implication_chain_holds growth_bound_condition_consequence main_hypothesis_bundle_holds_field_jacobian_criterion_main

theorem main_implication_chain_five_valuation_main_implication_chain : main_implication_chain_5_field_jacobian_criterion_main := fun main_bound_valuation valuation_order_ram =>
  main_result_24 finite_place_correspondence_holds reexport_place_norm_bound residue_characteristic_property (main_result_13 main_bound_valuation reexport_place_norm_bound) main_number_field_theorem
      (subchain_two_dependencies_holds valuation_order_ram) (reexport_ramification_finiteness valuation_order_ram)

theorem main_implication_chain_six_valuation_main_implication_chain : main_implication_chain_6_field_jacobian_criterion_main := fun main_bound_valuation minor power_one_option indicator_divisor row =>
  main_theorem_implication_holds_field_jacobian_criterion_main minor power_one_option row (reexport_place_compatibility_block prove_nonarchimedean_det_bound finite_place_correspondence_holds)
      (reexport_main_lemma_block main_bound_valuation diophantine_approximation_bounds.entropy_method_data.schanuel_height_assembly.main_complex_determinant_bound)
    (reexport_finite_partition_sum power_one_option alias_of_log_prod_finite_places place_sum_scaling_identity) (ramification_aware_height_bound_field_jacobian_criterion_main_3 power_one_option place_sum_scaling_identity indicator_divisor) opaque_combinatorial_bound_holds

end bounded_height_framework.field_jacobian_criterion_main.cone_module_product_expansion

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main.finite_place_product_formula
open NumberField bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.One Real
variable {F : Type} [Field F]

theorem exists_integer_exponent_approx (w : AbsoluteValue F ℝ) {u x : F} {W : ℕ} (u0 : u ≠ 0) (hx : x ≠ 0)
    (hu : 0 < -log (w u))
    (h : |log (w x)| ≤ W * -log (w u)) :
    ∃ e : ℤ, e.natAbs ≤ W ∧ w (x / 1 * u ^ (-e)) ≤ 1 ∧ w (1 / x * u ^ (e + 1)) ≤ 1 := by
  have p₁ := w.pos hx
  have p₂ := w.pos u0
  have h₁ := (le_div_iff₀ hu).1 (Int.floor_le (-log (w x) / -log (w u)))
  have h₂ := (div_lt_iff₀ hu).1 (Int.lt_floor_add_one (-log (w x) / -log (w u)))
  generalize ⌊-log (w x) / -log (w u)⌋ = e at h₁ h₂
  have h₃ : (e : ℝ) ≤ W := le_of_mul_le_mul_right (by linarith [(abs_le.1 h).1]) hu
  have h₄ : (-W : ℝ) < e + 1 := lt_of_mul_lt_mul_right (by linarith [(abs_le.1 h).2]) hu.le
  have h₅ : e ≤ W := by exact_mod_cast h₃
  have h₆ : -(W : ℤ) < e + 1 := by exact_mod_cast h₄
  refine ⟨e, by omega, ?_, ?_⟩ <;> rw [← log_nonpos_iff (w.nonneg _), map_mul, map_zpow₀, map_div₀,
      map_one,
    log_mul (by positivity) (by positivity), log_zpow, log_div (by positivity) (by positivity),
        log_one] <;>
    push_cast <;> linarith

variable [NumberField F]

def finite_place_log_norm_finite_place_product_formula (w : FinitePlace F) : ℝ := log (Ideal.absNorm w.maximalIdeal.asIdeal)

theorem finite_place_log_norm_positive_finite_place_product_formula (w : FinitePlace F) : 0 < finite_place_log_norm_finite_place_product_formula w :=
  log_pos (Nat.one_lt_cast.2 (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal))

theorem finite_place_log_eq_order (w : FinitePlace F) {x : F} (hx : x ≠ 0) : log (w x) =
    -(order w x * finite_place_log_norm_finite_place_product_formula w) := by
  have boolean_component_weight : w.maximalIdeal.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding',
      WithZeroMulInt.toNNReal_neg_apply _ boolean_component_weight,
    NNReal.coe_zpow, NNReal.coe_natCast, log_zpow, order, WithZero.toAdd_unzero_eq_log,
        Int.cast_neg, neg_mul, neg_neg,
    finite_place_log_norm_finite_place_product_formula]

theorem finite_place_bounded_on_integers (w : FinitePlace F) (x : 𝓞 F) : w (x : F) ≤ 1 := by
  have h := FinitePlace.norm_le_one F w.maximalIdeal x
  rwa [FinitePlace.norm_embedding_eq] at h

theorem finite_place_rational_bounded (w : FinitePlace F) (n : ℤ) : w (n : F) ≤ 1 := by simpa using finite_place_bounded_on_integers w n

theorem finite_place_trivial_on_bounded_int (w : FinitePlace F) {W : ℕ} (h : w (primorial W : F) = 1) {e : ℤ}
    (h₀ : e ≠ 0)
    (he : e.natAbs ≤ W) : w (e : F) = 1 := by
  have nat : ∀ m : ℕ, w (m : F) ≤ 1 := fun m => by simpa using finite_place_rational_bounded w m
  have key : ∀ m : ℕ, m ≠ 0 → m ≤ W → w (m : F) = 1 := fun m => by
    induction m using induction_on_primes with
    | zero => simp
    | one => simp
    | prime_mul p m hp ih =>
      intro h₁ h₂
      have m0 : m ≠ 0 := right_ne_zero_of_mul h₁
      obtain ⟨c, hc⟩ : p ∣ primorial W :=
          Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_range.2
        (Nat.lt_succ_of_le ((Nat.le_mul_of_pos_right p m0.bot_lt).trans h₂)), hp⟩)
      rw [hc, Nat.cast_mul, map_mul] at h
      rw [Nat.cast_mul, map_mul, ih m0 ((Nat.le_mul_of_pos_left m hp.pos).trans h₂), mul_one]
      exact le_antisymm (nat p) (h.ge.trans (mul_le_of_le_one_right (apply_nonneg _ _) (nat c)))
  have := key e.natAbs (Int.natAbs_ne_zero.2 h₀) he
  rcases Int.natAbs_eq e with h' | h' <;> rw [h']
  · simpa using this
  · rw [Int.cast_neg, Int.cast_natCast]
    exact (w.1.map_neg _).trans this

theorem finite_support_log_finite_places (y : F) : (Function.support fun w : FinitePlace F => log (w y)).Finite := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · exact (FinitePlace.hasFiniteMulSupport hy).subset fun w h e =>
        h ((congrArg log e).trans log_one)

theorem product_formula_places {y : F} (hy : y ≠ 0) (T : Finset (FinitePlace F))
    (h : (Function.support fun w : FinitePlace F => log (w y)) ⊆ T) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * log (v y) + ∑ w ∈ T, log (w y) = 0 :=
  height_bound_algebraic_independence.product_formula_log_matrix_determinant_and_linear_system y hy T fun w hw =>
    eq_one_of_pos_of_log_eq_zero (w.1.pos hy) (by_contra fun e => hw (h e))

theorem sum_of_log_absolute_values_bound (y : F) (T : Finset (FinitePlace F)) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * |log (v y)| + ∑ w ∈ T, |log (w y)| ≤
        2 * (Module.finrank ℚ F * diophantine_approximation_height_bounds.ht y) := by
  have one : ∀ t : F, ∑ v : InfinitePlace F, (v.mult : ℝ) * posLog (v t) + ∑ w ∈ T, posLog (w t) ≤
      Height.logHeight₁ t := fun t => by
    classical
    obtain ⟨fin, le⟩ := height_bound_assembly.height_bound_proved F Unit (fun _ => t) (fun _ => ()) fun _ => ()
    rw [finsum_eq_sum_of_support_subset (s := T ∪ fin.toFinset) _ fun w
        h => by simpa using Or.inr (by simpa using h),
      Fintype.sum_unique fun _ : Unit => Height.logHeight₁ t] at le
    exact le_trans (add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg
        Finset.subset_union_left
      fun _ _ _ => posLog_nonneg)) le
  have := add_le_add (one y) (one y⁻¹)
  rw [diophantine_approximation_height_bounds.ht, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Module.finrank_pos.ne')]
  simp only [abs_log_eq_posLog_add_posLog_inv, mul_add, Finset.sum_add_distrib]
  simp only [map_inv₀, Height.logHeight₁_inv] at this
  linarith

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {s r r' : ℕ} {𝓛 : system_data σ r} {c₀ : 𝓛.γ → F}
  (ε : Fin s ≃ σ) {x : σ ⊕ Fin r → F}
  {V : Matrix σ (σ ⊕ Fin r) F} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F}
  {ν : Matrix (Fin r') (σ ⊕ Fin r) F}

theorem exists_gaussian_embedding (h_extra_6 : etale_point_data 𝓛 c₀ x V A) (w : AbsoluteValue F ℝ) (infinite_place_coefficient_data : filtration_data_structure_submodule_filtration_floor_decomposition σ s 𝓛.s r)
    (u : Bool × Bool → Fˣ) (D l' : ℕ)
    {W : ℕ} (midpoint_def : infinite_place_coefficient_data.bounded_error_term W) (hu : ∀ b, w (u (b, infinite_place_coefficient_data.real)) ≤ 1)
    (hw : if infinite_place_coefficient_data.real then w 2 = 2 else IsNonarchimedean w)
    (hk : infinite_place_coefficient_data.kind = 1 → w (infinite_place_coefficient_data.e infinite_place_coefficient_data.i₀) = 1 ∧ ∀ l, w (infinite_place_coefficient_data.e l) ≤ 1)
    (hx : ∀ l, w (x l / 1 * (u (false, infinite_place_coefficient_data.real) : F) ^ (-infinite_place_coefficient_data.e l)) ≤ 1 ∧
      w (1 / x l * (u (false, infinite_place_coefficient_data.real) : F) ^ (infinite_place_coefficient_data.e l + if infinite_place_coefficient_data.kind = 2 then 1 else 0)) ≤ 1)
    (hB : (A.submatrix id infinite_place_coefficient_data.B).det ≠ 0 ∧ ∀ b y, (∀ j, (ν b + Matrix.vecMul y A) (infinite_place_coefficient_data.B j) = 0) →
      ∀ l, w (u (true, infinite_place_coefficient_data.real) * ((ν b + Matrix.vecMul y A) l / x l)) ≤ 1) {O : ℝ}
    (hO : ∀ C : Matrix σ σ F, C.det ≠ 0 →
        (∀ a, ∃ ρ : F, w (u (false, infinite_place_coefficient_data.real) * ρ) ≤ 1 ∧ (infinite_place_coefficient_data.kind ≠ 1 → ρ = 0) ∧
      ∀ l, w ((C * V) a l / x l - ρ * infinite_place_coefficient_data.e l) ≤ 1) → O ≤ -log (w C.det)) :
    ∃ κ : filtration_data_structure_submodule_filtration_floor_decomposition σ s 𝓛.s r, κ.place_good_condition (normalize_matrix_ratios ε x V A ν) W ∧
      (∀ i, w (scaled_difference u κ.real (κ.indicator_map (normalize_matrix_ratios ε x V A ν) i)) ≤ 1) ∧
      log (w (scaled_difference u κ.real (κ.power_param (normalize_matrix_ratios ε x V A ν) D W l'))) + l' * O ≤
        D * log (w (∏ l, x l)) - l' * log (w (∏ i, x (.inl i))) -
          (Fintype.card (σ ⊕ Fin r) * (D + 1) : ℕ) * log (w (u (true, infinite_place_coefficient_data.real))) +
          (infinite_place_coefficient_data.monomial_kind_degree D W - if infinite_place_coefficient_data.kind = 1 then (l' : ℝ) else 0) * -log (w (u (false, infinite_place_coefficient_data.real))) := by
  have x0 := h_extra_6.ne_zero
  have hV : ∀ a b, (normalize_matrix_ratios ε x V A ν).x (.inl (ε b)) * (normalize_matrix_ratios ε x V A ν).V (.inl (ε b)) a =
      if a = b then 1 else 0 :=
    fun a b => (mul_div_cancel₀ _ (x0 _)).trans ((h_extra_6.dual _ _).trans (by simp))
  have base : infinite_place_coefficient_data.pair_def (normalize_matrix_ratios ε x V A ν) ≠ 0 := by
    refine ne_of_eq_of_ne ?_ (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) =>
      inv_ne_zero (x0 (infinite_place_coefficient_data.B i))) hB.1)
    rw [← Matrix.det_transpose, ← Matrix.det_mul_column]
    exact congrArg Matrix.det (Matrix.ext fun i j => div_eq_inv_mul _ _)
  have col : ∀ a c l, (normalize_matrix_ratios ε x V A ν).ν l a + ∑ k, (normalize_matrix_ratios ε x V A ν).A l k * c k =
      (ν a + Matrix.vecMul c A) l / x l := fun a c l => by
    simp only [normalize_matrix_ratios, Pi.add_apply, Matrix.vecMul, dotProduct, add_div, Finset.sum_div]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)
  obtain ⟨τ, p0, he, C, hC, hρ⟩ := existence_of_tau w infinite_place_coefficient_data (normalize_matrix_ratios ε x V A ν) ε
      (u (false, infinite_place_coefficient_data.real)).ne_zero (hu false)
    (hu true) hV hw hk hx base fun a c h l => by
      rw [col]
      exact hB.2 a c (fun j => (div_eq_zero_iff.1 ((col a c _).symm.trans (h j))).resolve_right
          (x0 _)) l
  refine ⟨{infinite_place_coefficient_data with τ := τ}, ⟨midpoint_def, base.isUnit, fun i => (p0 i).isUnit⟩, he, ?_⟩
  have h₁ := congrArg log (filtration_data_structure_submodule_filtration_floor_decomposition.absolute_value_product_one {infinite_place_coefficient_data with τ := τ} _ w ε (fun h => (hk h).1) hV)
  have h₂ := congrArg (fun y => log (w y)) hC
  have C0 := right_ne_zero_of_mul_eq_one hC
  have h₃ := hO (C.submatrix ε.symm ε.symm) (by rwa [Matrix.det_submatrix_equiv_self]) fun a => by
    obtain ⟨ρ, ρ₁, ρ₂, h_rho_result⟩ := hρ (ε.symm a)
    refine ⟨ρ, ρ₁, ρ₂, fun l => (congrArg (fun y => w (y - _)) ?_).trans_le (h_rho_result l)⟩
    simp [Matrix.mul_apply, ← ε.sum_comp, Finset.sum_div, normalize_matrix_ratios, mul_div_assoc]
  have max_distance : (filtration_data_structure_submodule_filtration_floor_decomposition.kind_one_indicator {infinite_place_coefficient_data with τ := τ} (s + r) : ℝ) * l' = if infinite_place_coefficient_data.kind =
      1 then (l' : ℝ) else 0 := by
    simp [filtration_data_structure_submodule_filtration_floor_decomposition.kind_one_indicator]
  have a₁ := w.pos (Finset.prod_ne_zero_iff.2 fun l (_ : l ∈ Finset.univ) => x0 l)
  have a₂ := w.pos (Finset.prod_ne_zero_iff.2 fun l (_ : l ∈ Finset.univ) => x0 (.inl l))
  have a₃ := w.pos (p0 (Fin.last _))
  have a₄ := w.pos (p0 ⟨s, by omega⟩)
  have a₅ := w.pos (u (false, infinite_place_coefficient_data.real)).ne_zero
  have a₆ := w.pos (u (true, infinite_place_coefficient_data.real)).ne_zero
  have a₇ := w.pos C0
  clear hO hB hx hk hw hu hρ he col base hV midpoint_def hC
  rw [Matrix.det_submatrix_equiv_self] at h₃
  replace h₁ := (log_mul a₃.ne' a₂.ne').symm.trans (h₁.trans log_one)
  simp only [map_mul, map_zpow₀, map_one, log_one] at h₂
  rw [log_mul (by positivity) a₇.ne', log_mul (by positivity) a₄.ne', log_zpow] at h₂
  change log (w ((∏ l, x l) ^ D * _ ^ l' / _ ^ l' * _ ^ (_ - (infinite_place_coefficient_data.monomial_kind_degree D W : ℤ)) * _ ^ _)) + _ ≤ _
  rw [← max_distance, map_mul, map_mul, map_div₀, map_mul, map_pow, map_pow, map_pow, map_zpow₀, map_zpow₀,
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
        log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow, log_zpow, log_zpow]
  simp only [filtration_data_structure_submodule_filtration_floor_decomposition.power_param]
  push_cast
  linear_combination (l' : ℝ) * h₁ - (l' : ℝ) * h₂ + mul_le_mul_of_nonneg_left h₃
      (Nat.cast_nonneg (α := ℝ) l')

theorem finite_set_of_admissible_parameters (s' W : ℕ) : {κ : filtration_data_structure_submodule_filtration_floor_decomposition σ s s' r | κ.bounded_error_term W}.Finite :=
  (((Set.Finite.pi' fun _ : σ ⊕ Fin r => Set.finite_Icc (-W : ℤ) W).prod
      (Set.finite_univ (α := Fin 3 × Bool × (σ ⊕ Fin r) ×
    (Fin (s + r) ≃ σ ⊕ Fin r) × (Fin s' → σ ⊕ Fin r)))).image
    fun y => ⟨y.2.1, y.2.2.1, y.1, y.2.2.2.1, y.2.2.2.2.1, y.2.2.2.2.2⟩).subset fun κ h =>
      ⟨⟨κ.e, κ.kind, κ.real, κ.i₀, κ.τ, κ.B⟩,
          ⟨fun l => by have := h.1 l; constructor <;> dsimp only <;> omega, trivial⟩, rfl⟩
end

end bounded_height_framework.field_jacobian_criterion_main.finite_place_product_formula

end

namespace bounded_height_framework.field_jacobian_criterion_main
open auxiliary_structure_system_frame diophantine_approximation_bounds.entropy_method_data.matrix_word_data

theorem main_result_11 : inductive_step_G_to_Gprime := fun bounded =>
  combined_hypotheses_implies_main_result no_common_zero_property_holds
    (combined_approximation_hypotheses_main (main_theorem_implication_chain_lifting bounded solve_linear_system_bounded_main) main_theorem_15 restated_matrix_snoc_result construction_output_height_bound_height_bound_main_4_3
        construction_count_finiteness_trivial) span_determinant_nonzero_holds
    construction_count_finiteness_trivial (main_theorem_combined_hypotheses_b bounded height_bound_field_extension_main_result main_theorem_5 tangent_space_lifting_property_holds holds_implication_chain_lifting_3
        restated_matrix_snoc_result) bounding_conditions_conjunction_holds bounded

end bounded_height_framework.field_jacobian_criterion_main

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main
open MvPolynomial NumberField entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.One
open bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller

section
variable {F : Type} [Field F] [NumberField F]

private theorem number_field_bound_monotone {σ : Type} {e e' : ℕ} {h h' : ℝ} {t : σ → F}
    (H : height_bound_exists_diophantine_approximation_framework_2 e h t) (he : e ≤ e') (hh : h ≤ h') :
    height_bound_exists_diophantine_approximation_framework_2 e' h' t :=
  let ⟨P, h₁, h₂, h₃, h₄⟩ := H
  ⟨P, h₁, h₂.trans he, fun a => (h₃ a).trans hh, h₄⟩

omit [NumberField F] in
private theorem elim_eq {Φ : Type} {v : Φ → F} {b : Bool} {μ : Option (Φ × (Bool × Bool → ℤ))}
    {y : F × F × ℤ × ℤ}
    (h : local_constraint_prop v b μ y) (u : Bool × Bool → Fˣ) (h₀ : y.2.1 ≠ 0) : μ.elim 0 (monomial_evaluation_witt_vector_approximation_2 v u) =
        scaled_difference u b y := by
  refine mul_left_cancel₀ h₀ ((h.spec u).trans ?_)
  rw [scaled_difference, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ h₀, mul_assoc]
  simp

private theorem nonzero_second_component_of {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r r' W : ℕ}
    {κ : filtration_data_structure_submodule_filtration_floor_decomposition σ s s' r}
    {z : matrix_data_bundle (σ ⊕ Fin r) s s' r' F} (h : κ.place_good_condition z W) (hx : ∀ l, z.x l ≠ 0) : ∀ i,
        (κ.indicator_map z i).2.1 ≠ 0 := by
  rintro ((((_ | l) | l) | ⟨_ | l, a | j⟩) | (_ | j))
  exacts [one_ne_zero, one_ne_zero, hx l, one_ne_zero, (h.2.2 _).ne_zero, h.2.1.ne_zero,
      (h.2.2 _).ne_zero, one_ne_zero,
    mul_ne_zero (by split_ifs <;> simp) (h.2.2 _).ne_zero]
end

theorem main_result_v2_2 : inductive_step_full_chain := by
  classical
  rintro lift_scale_factor f_is_additive h_module_ext h_witness_8 a G G' ⟨tower_growth_function_number_field_approximation_and_witt_vectors, up⟩ hM hF F _ _ σ _ _ r 𝓛 c₀ K k δ l y g Q x V A J Λ hr hs
      hk hK hδ hy hl ha hg h_extra_6
    ⟨γ', _, c', r', ν, h_left_kernel, hc', hr', hq, hN⟩ left_kernel_of_one_minus_eps hH cl_plus_aj_bound
  obtain ⟨mono, power_2, add, -⟩ := (f_is_additive a).2.2 G tower_growth_function_number_field_approximation_and_witt_vectors
  obtain ⟨l', e₁, e₂, e₃, e₄⟩ := exists_l_prime_bound hr (by omega : r ≤ K) hk hl
  have lt : l < 2 ^ l := Nat.lt_two_pow_self
  rw [pow_succ] at ha
  have sec := fun γ Φ ψ 𝓜 𝒩 j I => h_witness_8 σ γ Φ ψ
      (Fintype.card σ) r r' K δ l y l' 𝓛 𝓜 𝒩 j I hr hK hy e₁
  have h_le_mul : l + 10 * K + 10 ≤ K * 2 ^ l * (l + 10 * K + 10) :=
      Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
  have h_cubic_bound_4 : K * 2 ^ l * (l + 10 * K + 10) ≤ a ^ 3 := by
    rw [pow_succ, sq]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  generalize K * 2 ^ l * (l + 10 * K + 10) = W at sec h_le_mul h_cubic_bound_4
  generalize l + 10 * K + 10 = D at sec h_le_mul e₂ e₃
  have pa : ∀ e ≤ 100, a ^ e ≤ G^[1] g :=
      fun e he => power_2 0 g a e (by omega) (he.trans (Nat.pow_le_pow_left (by omega : 10 ≤ a + 10) 2))
  have K1 : K ≤ G^[1] g := le_trans (by rw [pow_one]; omega) (pa 1 (by norm_num))
  have ideal_theory_coefficients : W ≤ G^[1] g := h_cubic_bound_4.trans (pa 3 (by norm_num))
  have n₁ : _ ≤ G^[2] g := (add 1 g K W K1 ideal_theory_coefficients).1
  have n₂ : _ ≤ G^[2] g := (add 1 g (G g) K le_rfl K1).1
  have n₃ : _ ≤ G^[2] g := (add 1 g W W ideal_theory_coefficients ideal_theory_coefficients).1
  have n₄ : _ ≤ G^[3] g := (add 2 g ((W + 1) ^ 2) (K + 1) (by nlinarith) (by omega)).1
  have h_iterate_g : G (G^[2] g) = G^[3] g := (Function.iterate_succ_apply' G 2 g).symm
  have h_iterate_le : _ ≤ G^[4] g := (add 3 g _ _ le_rfl le_rfl).1
  have h_iterate_le_3 : G^[4] g ≤ G' g := (mono 4 9 g g (by norm_num) le_rfl).trans (up g)
  have h_iterate_mono_2 : G^[2] g ≤ G^[3] g := mono 2 3 g g (by norm_num) le_rfl
  clear mono power_2 add pa up
  generalize G^[2] g = g₂ at *
  generalize G^[3] g = g₃ at *
  have h_nonneg_3 : 0 ≤ Λ := by
    obtain ⟨-, -, m, -, h, -⟩ := hN
    exact (height_bound_monomial_system.nonneg_height_bound_monomial_system_2 m).trans h
  have H1 : 1 + Λ ≤ conductor_sum c₀ + Λ := add_le_add
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
    div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _))) le_rfl
  have E₁ : height_offset F ≤ height_bound_function_number_field_height_approximation (G' g) F := (lift_scale_factor F).1 ▸ ((lift_scale_factor F).2 1).2.2 _ (by omega)
  have E₃ : height_bound_function_number_field_height_approximation g₃ F ≤ height_bound_function_number_field_height_approximation (G' g) F := ((lift_scale_factor F).2 g₃).2.2 _ (by omega)
  have E₀ := ((lift_scale_factor F).2 (G' g)).1
  have lead_is_unit_of_unipotent_times_block_diagonal : ∀ t : ℕ, t ≤ (Q + 2) ^ g₃ * g₃ → t * (conductor_sum c₀ + Λ + height_bound_function_number_field_height_approximation (G' g) F) ≤ J :=
      fun t h => by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by linarith)) left_kernel_of_one_minus_eps
    exact_mod_cast h.trans ((Nat.mul_le_mul_left _
        (Nat.lt_pow_self (by omega : 1 < Q + 2)).le).trans
      ((pow_add _ _ _).ge.trans (Nat.pow_le_pow_right (by omega) (by omega))))
  have lam_ge_100 : ∀ t : ℕ, t ≤ (Q + 2) ^ g₃ * g₃ → t * (conductor_sum c₀ + Λ) ≤ J := fun t h =>
    (mul_le_mul_of_nonneg_left (by linarith) t.cast_nonneg).trans (lead_is_unit_of_unipotent_times_block_diagonal t h)
  have product_manifold_block_decomposition : Q + 2 ≤ (Q + 2) ^ g₃ := Nat.le_self_pow (by omega) _
  have HJ : conductor_sum c₀ + Λ ≤ J := by simpa using lam_ge_100 1 (Nat.mul_pos (by omega) (by omega))
  have eisenstein_lambert_series : 0 ≤ J := by linarith
  obtain ⟨u, infinite_place_coefficient_data, κ₁, u₁, sum_problem_instance_parameters, u₃, u₄, u₅⟩ :=
      h_module_ext F σ r r' _ K k D W l' 𝓛 c₀ (Fintype.equivFin σ).symm x V A ν J Λ hr hK hk e₂
    h_le_mul e₃ h_extra_6 hN ((mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)).trans
      (lead_is_unit_of_unipotent_times_block_diagonal _ (le_trans (by rw [mul_assoc, mul_comm (K + 1)]; omega)
          (Nat.le_mul_of_pos_left _ (by omega))))) hH cl_plus_aj_bound
  rcases hM F σ γ' _ r r' δ g D W l' 𝓛 c₀ (Fintype.equivFin σ).symm c' x V A ν Λ hs
      (by omega) hr' e₂ h_le_mul h_cubic_bound_4 hg h_left_kernel hc' hδ h_extra_6
    hN hq with h | ⟨γ, Φ, ψ, _, _, _, 𝓜, I, c, j, 𝒩, ϑ, v, val, size, sat, hc, implies_sieve_eventually, pt, boolean_component_weight, hz, all⟩
  · refine number_field_bound_monotone h (by omega) ((le_div_iff₀' (by positivity)).2 ?_)
    have := lam_ge_100 ((Q + 1) * G g) (Nat.mul_le_mul (by omega) (by omega))
    push_cast at this
    linarith
  choose f₀ hf₀ using fun w => all _ (sum_problem_instance_parameters _ (.inl ⟨w, rfl⟩))
  choose f₁ hf₁ using fun w => all _ (sum_problem_instance_parameters _ (.inr ⟨w, rfl⟩))
  obtain ⟨-, -, rep⟩ := implies_sieve_eventually F c _ ϑ v sat pt
  rw [hz] at rep
  have entropy_entropy_decomposition_determinant := fun f i => elim_eq ((rep f).2.2 i) u (nonzero_second_component_of (rep f).1 h_extra_6.ne_zero i)
  have power_param := fun f => elim_eq (rep f).2.1 u (pow_ne_zero _ ((rep f).1.2.2 _).ne_zero)
  have le : G g ≤ g₂ := by omega
  have build_step_result : ∀ {ι : Type} {P : MvPolynomial ι ℤ}, main_estimates_and_descent (G g) P → main_estimates_and_descent g₂ P := fun h =>
    ⟨h.1.trans le, h.2.trans (Nat.pow_le_pow_right two_pos le)⟩
  have deg : ∀ {p : ℕ} [Fact p.Prime] {ι : Type}
      {P : computable_with_exp_bound (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => 2 ^ l + 1},
      P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (20 * K * W : ℕ) → P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 g₂ := fun h =>
    mem_closed_sublevel_iff.2 fun b hb => (mem_closed_sublevel_iff.1 h b hb).trans (Nat.cast_le.2 (by linarith))
  obtain ⟨v₁, v₂, v₃, h_v1_v2_v3, h_second_condition, h_last_component_8, h_val_result⟩ := val
  have cs : 𝓛.s ≤ Fintype.card σ := (Fintype.card_fin _).ge.trans (Fintype.card_le_of_embedding 𝓛.e)
  refine number_field_bound_monotone (hF γ Φ _ ψ _ _ 𝓜 I 𝒩.classes (2 ^ l + 1) g₂ Q
      ⟨v₁, v₂, v₃.trans le, build_step_result h_v1_v2_v3,
    ⟨h_second_condition.1.trans le, fun i => build_step_result (h_second_condition.2 i)⟩, fun f => ⟨(h_last_component_8 f).1.trans le, fun i => build_step_result ((h_last_component_8 f).2 i)⟩,
        fun b => build_step_result (h_val_result b)⟩
    ⟨size.1.trans le, fun f i => ⟨(size.2 f i).1.trans le, fun b μ h =>
        ((size.2 f i).2 b μ h).trans le⟩⟩ hs (Nat.succ_pos _)
    (by omega) (fun p _ hp c hc Ω _ _ T Θ v h₁ h₂ => ?_) F J c _ ϑ v u f₀ f₁ ?_ (fun i => ?_) sat pt
    (fun f => (boolean_component_weight f).trans ?_) (fun b => (u₁ b).trans (mul_le_mul_of_nonneg_right ?_ eisenstein_lambert_series))
        (fun w i => ?_) (fun w i => ?_) ?_)
    (by omega) le_rfl
  · obtain ⟨P, P₁, P₂, P₃⟩ := sec γ Φ ψ 𝓜 𝒩 j I implies_sieve_eventually p (by omega) c hc Ω T Θ v h₁ h₂
    exact ⟨P, deg P₁, P₂, fun f => let ⟨R, R₁, R₂⟩ := P₃ f; ⟨R, deg R₁, R₂⟩⟩
  · have := lead_is_unit_of_unipotent_times_block_diagonal ((Q + 2) ^ g₃) (Nat.le_mul_of_pos_right _ (by omega))
    rw [h_iterate_g]
    push_cast at this
    exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans this
  · have := lam_ge_100 ((Q + 2) ^ g₃ * G g) (Nat.mul_le_mul_left _ (by omega))
    rw [h_iterate_g]
    push_cast at this
    exact (mul_le_mul_of_nonneg_left (hc i) (by positivity)).trans (by rwa [← mul_assoc])
  · have h₂ : (G g * (K + 1) : ℝ) ≤ g₂ := by exact_mod_cast (by linarith : G g * (K + 1) ≤ g₂)
    linarith [mul_le_mul_of_nonneg_left (add_le_add HJ hH) (Nat.cast_nonneg (α := ℝ) (G g)),
        mul_le_mul_of_nonneg_right h₂ eisenstein_lambert_series]
  · exact_mod_cast (by omega : 6 * K + 1 ≤ g₂)
  · exact (congrArg w (entropy_entropy_decomposition_determinant _ i)).trans_le (hf₀ w ▸ u₃ w i)
  · exact (congrArg w (entropy_entropy_decomposition_determinant _ i)).trans_le (hf₁ w ▸ u₄ w i)
  · have e : ∀ f, 𝒩.classes.power_param v u f = _ := power_param
    have h : Module.finrank ℚ F * J ≤ log_absolute_value_diophantine_approximation_framework_2 (𝒩.classes.power_param v u) f₀ f₁ := by
      simpa only [log_absolute_value_diophantine_approximation_framework_2, e, hf₀, hf₁] using u₅
    exact h.trans (le_mul_of_one_le_left ((mul_nonneg (Nat.cast_nonneg _) eisenstein_lambert_series).trans h)
        (Nat.one_le_cast.2 (by omega)))

end bounded_height_framework.field_jacobian_criterion_main

end

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main
open MvPolynomial NumberField bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.One bounded_height_framework.One.tower_exponential_bounds
  bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst)

private theorem subst_total_degree_leq_witt_vector_degree_monotone {γ ι F : Type} [Field F] (c : γ → F)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    (subst c P).totalDegree ≤ P.totalDegree := by
  rw [subst, aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun d hd => (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans
      (le_trans (Finset.sum_le_sum fun i _ => ?_) (le_totalDegree hd))
  refine (totalDegree_pow _ _).trans (mul_le_of_le_one_right' ?_)
  rcases i with i | i <;> simp

theorem main_result_2 : tower_exponential_bounds := by
  intro lift_scale_factor f_is_additive gate F _ _ K k L Q s r 𝓛 c x V A J hk algebra_map_mem hs hr hK hs' size h_extra_6 left_kernel_of_one_minus_eps hsum cl_plus_aj_bound
  obtain ⟨l, hl⟩ : ∃ l, l = 100 * k * (K + 1) ^ 2 * (2 * L + 4 * K + 40 + K + 1) := ⟨_, rfl⟩
  have le : step_three (2 ^ (l + 1)) 8 (2 ^ 2 ^ L) ≤ 2 ^ 2 ^ threshold_parameter K k L :=
    (iterate_bound_lifted_polynomial_bounds f_is_additive l _ _ (le_trans (by omega) (sup_weight_upper_bound L K l))).trans
      (tower_two_monotone (le_trans (Nat.le_add_right _ 2) (hl ▸ truncated_lemma K k L hk)))
  have gate := gate (2 ^ (l + 1)) F (Fin s) r 𝓛 c K k (2 ^ L) l (2 * L + 4 * K + 40)
      (2 ^ 2 ^ L) Q x V A J 0 hr
    (hs.trans_eq hs'.symm) hk ((congrArg (· + r) (Fintype.card_fin s)).trans_le hK)
    (fun i => (subst_total_degree_leq_witt_vector_degree_monotone _ _).trans (size.2.2 i).1) (hl ▸ polynomial_tower_bound K k L algebra_map_mem) hl.ge le_rfl
    size h_extra_6
  generalize step_three (2 ^ (l + 1)) 8 (2 ^ 2 ^ L) = E at le gate
  generalize 2 ^ 2 ^ threshold_parameter K k L = κ at le left_kernel_of_one_minus_eps ⊢
  have surjective_cover : Function.Surjective 𝓛.e :=
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨𝓛.e.injective, by simp [hs']⟩).2
  have red : ∀ q, submatrix_solvability_condition_field_jacobian_criterion_main_3 x A (Fin.elim0 : Matrix (Fin 0) _ F) q :=
      fun q => ⟨fun j => .inl (𝓛.e j), by
    rw [show A.submatrix id (fun j => Sum.inl (𝓛.e j)) = 1 from Matrix.ext fun i j => h_extra_6.rational_independence_exponentiation i j,
        Matrix.det_one]
    exact one_ne_zero, fun b => b.elim0⟩
  obtain ⟨H, H0, deg, coeffs, ev⟩ := gate
      ⟨Empty, inferInstance, Empty.elim, 0, Fin.elim0, by simp, fun j => j.elim, by simp,
    fun b => b.elim0, fun b => b.elim0, fun z => ⟨z ∘ 𝓛.e, 0, fun i => by
      obtain ⟨j, rfl⟩ := surjective_cover i
      simp [Matrix.vecMul, dotProduct, h_extra_6.rational_independence_exponentiation]⟩, 1, one_ne_zero, by
      have : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
      simp [height_bound_monomial_system.log_house, this], fun _ => red _, fun _ => red _⟩ (le_trans (by
      have h₀ : 0 ≤ conductor_sum c := add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ =>
        div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _))
      have h₁ := (lift_scale_factor F).2 E
      push_cast
      exact mul_le_mul (pow_le_pow_right₀ (by linarith [Q.cast_nonneg (α := ℝ)]) le)
          (by linarith [h₁.2.2 κ le])
        (by linarith [h₁.1]) (by positivity)) left_kernel_of_one_minus_eps) hsum cl_plus_aj_bound
  refine ⟨rename 𝓛.e H, fun h => H0 (rename_injective _ 𝓛.e.injective (by rwa [map_zero])),
    (totalDegree_rename_le _ _).trans (deg.trans le), fun α => ?_, by rwa [eval_rename]⟩
  obtain ⟨α, rfl⟩ := Finsupp.mapDomain_surjective surjective_cover α
  rw [coeff_rename_mapDomain _ 𝓛.e.injective]
  exact coeffs α

end bounded_height_framework.field_jacobian_criterion_main

end
