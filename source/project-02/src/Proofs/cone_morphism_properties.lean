import Proofs.nonvanishing_section_chain

noncomputable section

open Set bounded_height_framework.V.extended_scheme_height_properties

namespace bounded_height_framework.height_bound_conjectures_2.reduction_axioms
open adelic_structure
open main_multivariable_approximation (squared_norm_sum_main_multivariable_approximation valuation_dominance_condition_main_multivariable_approximation)

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private theorem cone_nonempty_finite_dimensional {d : ℕ} (y : Fin d → K)
    [FiniteDimensional (IntermediateField.adjoin k (range y)) K] : Nonempty (auxiliary_polynomial_system_height_bound_transcendence k K) := by
  classical
  set L := IntermediateField.adjoin k (range y)
  let B := Module.finBasis L K
  let g : Fin (d + Module.finrank L K) → K := Sum.elim y (fun i => (B i : K)) ∘ finSumFinEquiv.symm
  let x : Fin (d + Module.finrank L K + 1) → K := Fin.cons 1 fun i => if g i = 0 then 1 else g i
  refine ⟨⟨_, x, rfl, fun b => ?_, ?_⟩⟩
  · refine Fin.cases one_ne_zero (fun i => ?_) b
    simp only [x, Fin.cons_succ]
    split_ifs with h
    exacts [one_ne_zero, h]
  set F := IntermediateField.adjoin k (range x)
  have hg : ∀ i, g i ∈ F := by
    intro i
    by_cases h : g i = 0
    · rw [h]; exact zero_mem _
    · exact IntermediateField.subset_adjoin _ _ ⟨i.succ, by simp [x, h]⟩
  have hy : ∀ a, y a ∈ F := fun a => by simpa [g] using hg (finSumFinEquiv (Sum.inl a))
  have hB : ∀ i, (B i : K) ∈ F := fun i => by simpa [g] using hg (finSumFinEquiv (Sum.inr i))
  have hL : L ≤ F := IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨a, rfl⟩; exact hy a)
  refine eq_top_iff.2 fun z _ => ?_
  rw [← B.sum_repr z]
  exact sum_mem fun i _ => by rw [Algebra.smul_def]; exact mul_mem (hL (B.repr z i).2) (hB i)

private theorem integral_element_in_valuation_subring_lift_preservation_main_theorems (O : ValuationSubring K) (hO : ∀ c : k, algebraMap k K c ∈ O) {x : K}
    (hx : IsIntegral k x) : x ∈ O := by
  let _ : Algebra k O := ((algebraMap k K).codRestrict O hO).toAlgebra
  have : IsScalarTower k O K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 (hx.tower_top (A := O))
  rw [← hz]
  exact z.2

private def combined_field_element {d n : ℕ} {y : Fin d → K} (A : extended_polynomial_valuation_conditions k y n) (t : Fin 3 → K) :
    Fin A.M ⊕ Fin d ⊕ (Fin d × Fin d) ⊕ Fin A.N ⊕ Fin A.N ⊕ Fin A.N ⊕ (Fin A.N × Fin n) ⊕ Fin 3 → K
  | .inl i => A.w i
  | .inr (.inl i) => y i
  | .inr (.inr (.inl p)) => (y p.1 - y p.2)⁻¹
  | .inr (.inr (.inr (.inl b))) => (A.σ b)⁻¹
  | .inr (.inr (.inr (.inr (.inl b)))) => A.atom_2 b
  | .inr (.inr (.inr (.inr (.inr (.inl b))))) => (A.atom_2 b)⁻¹
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))) => (A.z p.1 p.2)⁻¹
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr i)))))) => t i

private theorem subalgebra_membership_from_coefficients {d n : ℕ} {y : Fin d → K} (A : extended_polynomial_valuation_conditions k y n) (t : Fin 3 → K) (R : Subalgebra k K)
    (h : ∀ i, combined_field_element A t i ∈ R) : A.tendsto_cubic_bound R ∧ ∀ i, t i ∈ R :=
  ⟨⟨fun i => h (.inl i), fun i => ⟨h (.inr (.inl i)), fun j => h (.inr (.inr (.inl (i, j))))⟩,
    fun b => ⟨h (.inr (.inr (.inr (.inl b)))), h (.inr (.inr (.inr (.inr (.inl b))))),
      h (.inr (.inr (.inr (.inr (.inr (.inl b)))))), fun i => h (.inr (.inr (.inr (.inr (.inr (.inr (.inl (b, i))))))))⟩⟩,
    fun i => h (.inr (.inr (.inr (.inr (.inr (.inr (.inr i)))))))⟩

section Points
variable [Algebra k ℂ] {R : Subalgebra k K}

private theorem valuation_val_mul (φ : complex_points_of_subalgebra R) {a b : K} (ha : a ∈ R) (hb : b ∈ R) : φ.val (a * b) = φ.val a * φ.val b := by
  simp only [complex_points_of_subalgebra.val, R.mul_mem ha hb, ha, hb, ↓reduceDIte]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨a, ha⟩ ⟨b, hb⟩

private theorem ring_hom_preserves_pow_discriminant_height_main (φ : complex_points_of_subalgebra R) {a : K} (ha : a ∈ R) (e : ℕ) : φ.val (a ^ e) = φ.val a ^ e := by
  simp only [complex_points_of_subalgebra.val, R.pow_mem ha e, ha, ↓reduceDIte]
  exact map_pow (show R →ₐ[k] ℂ from φ) ⟨a, ha⟩ e

private theorem ring_hom_preserves_one_discriminant_height_main (φ : complex_points_of_subalgebra R) : φ.val (1 : K) = 1 := by
  simp only [complex_points_of_subalgebra.val, R.one_mem, ↓reduceDIte]
  exact map_one (show R →ₐ[k] ℂ from φ)

private theorem ring_hom_invertible_nonzero (φ : complex_points_of_subalgebra R) {s : K} (hs : s ∈ R) (hs' : s⁻¹ ∈ R) (h0 : s ≠ 0) : φ.val s ≠ 0 := by
  intro h
  have := valuation_val_mul φ hs hs'
  rw [mul_inv_cancel₀ h0, ring_hom_preserves_one_discriminant_height_main, h, zero_mul] at this
  exact one_ne_zero this

private theorem norm_one_lower_bound {d : ℕ} {y : Fin (d + 2) → K} (hy1 : y 1 = 1) (φ : complex_points_of_subalgebra R) : 1 ≤ squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag y) := by
  have h := Finset.single_le_sum (f := fun a => ‖φ.evaluate_tag y a‖ ^ 2) (fun a _ => by positivity) (Finset.mem_univ 1)
  show 1 ≤ ∑ a, ‖φ.evaluate_tag y a‖ ^ 2
  simpa [complex_points_of_subalgebra.evaluate_tag, hy1, ring_hom_preserves_one_discriminant_height_main] using h

end Points

private theorem cone_map_quadratic_bound [Algebra k ℂ] {n d : ℕ} {y : Fin (d + 2) → K} (A : extended_polynomial_valuation_conditions k y (n + 1))
    {R : Subalgebra k K} (hR : weak_weight_structure R) (hy : ∀ a, y a ∈ R) (hw : ∀ i, A.w i ∈ R) {s : K} {e : ℕ} (hs : s ∈ R)
    (hdom : ∀ i, valuation_dominance_condition_main_multivariable_approximation k (fun a => y a ^ e) (s * (A.w ∘ A.o) i)) :
    ∃ C : ℝ, ∀ φ : complex_points_of_subalgebra R, ‖φ.val s‖ ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag A.next_w)) ≤ C * squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag y) ^ e := by
  choose B hB using fun i : Fin (n + 2) => hR (Fin (d + 2)) (fun a => y a ^ e) (s * A.w (A.o i))
    (fun a => R.pow_mem (hy a) e) (R.mul_mem hs (hw _)) (hdom i)
  refine ⟨(∑ i, |B i|) * (d + 2), fun φ => ?_⟩
  have discrete_gaussian_lattice : squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag fun a => y a ^ e) ≤ (d + 2) * squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag y) ^ e := by
    calc squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag fun a => y a ^ e) = ∑ a, (‖φ.val (y a)‖ ^ 2) ^ e := by
          simp only [squared_norm_sum_main_multivariable_approximation, complex_points_of_subalgebra.evaluate_tag, ring_hom_preserves_pow_discriminant_height_main φ (hy _), norm_pow, ← pow_mul, mul_comm]
      _ ≤ ∑ _a : Fin (d + 2), squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag y) ^ e := Finset.sum_le_sum fun a _ =>
          pow_le_pow_left₀ (by positivity) (Finset.single_le_sum (f := fun a => ‖φ.evaluate_tag y a‖ ^ 2)
            (fun a _ => by positivity) (Finset.mem_univ a)) e
      _ = (d + 2) * squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag y) ^ e := by simp
  have hN : 0 ≤ squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag fun a => y a ^ e) := Finset.sum_nonneg fun _ _ => by positivity
  have hsum : ‖φ.val s‖ ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag A.next_w)) = ∑ i, ‖φ.val (s * A.w (A.o i))‖ ^ 2 := by
    simp only [valuation_val_mul φ hs (hw _), norm_mul, mul_pow, ← Finset.mul_sum]
    rw [Fin.sum_univ_succ, A.one, ring_hom_preserves_one_discriminant_height_main, norm_one, one_pow]
    rfl
  rw [hsum]
  calc ∑ i, ‖φ.val (s * A.w (A.o i))‖ ^ 2 ≤ ∑ i, |B i| * squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag fun a => y a ^ e) :=
        Finset.sum_le_sum fun i _ => (hB i φ).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hN)
    _ = (∑ i, |B i|) * squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag fun a => y a ^ e) := by rw [Finset.sum_mul]
    _ ≤ (∑ i, |B i|) * ((d + 2) * squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag y) ^ e) :=
        mul_le_mul_of_nonneg_left discrete_gaussian_lattice (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    _ = (∑ i, |B i|) * (d + 2) * squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag y) ^ e := by ring

private theorem cone_map_cone_membership [Algebra k ℂ] {n d : ℕ} {R : Subalgebra k K} (U : structure_with_polynomial_data (complex_points_of_subalgebra R) n) (ξ : Fin n → K)
    (y : Fin (d + 2) → K) {s : K} {e : ℕ} {C : ℝ} (hp : U.p = complex_points_of_subalgebra.evaluate_tag ξ) (infimum_related_value : U.polynomial_growth_holomorphic (complex_points_of_subalgebra.val s))
    (kernel_nonzero : U.Ω.Nonempty) (hs : ∀ φ : complex_points_of_subalgebra R, φ.val s ≠ 0) (hy : ∀ φ : complex_points_of_subalgebra R, 1 ≤ squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag y))
    (hC : ∀ φ : complex_points_of_subalgebra R, ‖φ.val s‖ ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag ξ)) ≤ C * squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag y) ^ e) :
    U.algebraic_independence_bounding ((e : ℝ) • eval_at_gen_hom (complex_points_of_subalgebra.evaluate_tag y) - U.α) := by
  classical
  refine ⟨1, one_pos, U.Ω.indicator (complex_points_of_subalgebra.val s), ⟨fun O σ hσ => ?_, fun x hx => indicator_of_notMem hx _, C,
    fun x hx => ?_⟩, ?_⟩
  · exact (infimum_related_value.1 O σ hσ).congr fun ζ hζ => by simp [Function.comp, indicator_of_mem (hσ.2.2 ζ hζ).1]
  · rw [indicator_of_mem hx]
    have hN : 0 < squared_norm_sum_main_multivariable_approximation (complex_points_of_subalgebra.evaluate_tag y x) := lt_of_lt_of_le one_pos (hy x)
    have hP : 0 < 1 + squared_norm_sum_main_multivariable_approximation (U.p x) := by
      have : 0 ≤ squared_norm_sum_main_multivariable_approximation (U.p x) := Finset.sum_nonneg fun _ _ => by positivity
      linarith
    have exp_nilpotent_intertiner : Real.exp ((((1 : ℕ) : ℝ) • ((e : ℝ) • eval_at_gen_hom (complex_points_of_subalgebra.evaluate_tag y) - U.α) : complex_points_of_subalgebra R → ℝ) x) =
        squared_norm_sum_main_multivariable_approximation (complex_points_of_subalgebra.evaluate_tag y x) ^ e / (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) := by
      simp only [Nat.cast_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, eval_at_gen_hom, structure_with_polynomial_data.α, one_mul]
      rw [Real.exp_sub, Real.exp_log hP, Real.exp_nat_mul, Real.exp_log hN]
    rw [exp_nilpotent_intertiner, mul_div_assoc', le_div_iff₀ hP, hp]
    exact hC x
  · obtain ⟨x, hx⟩ := kernel_nonzero
    intro h0
    have := congr_fun h0 x
    rw [indicator_of_mem hx] at this
    exact hs x this

theorem main_implication_full_holds : main_implication_full_chain := by
  intro h_theta_transform atlas_chart h_intro_109 h_growth_conditions h_main_11 h_intro_var_3 obtained_witness h_intro_37 term_popwqw height_with_unity_prepended h_height h_roth_theorem hPos k K _ _ _ _ n d D y hinj hy0
    hy1 hfin j
  have : CharZero k := (algebraMap k ℂ).charZero
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin k (range y)) K := Algebra.IsAlgebraic.of_finite _ _
  obtain ⟨b, hb⟩ := ((h_theta_transform k K n).2 D).1 (d + 2) y halg
  cases n with
  | zero =>
    have hk : Algebra.IsAlgebraic k K := hb.isEmpty_iff_isAlgebraic.mp inferInstance
    refine ⟨1, one_ne_zero, fun O hO => ⟨Fin.elim0, fun _ i => i.elim0, fun a => ?_⟩⟩
    have hy : y a ∈ O := integral_element_in_valuation_subring_lift_preservation_main_theorems O hO (hk.isAlgebraic (y a)).isIntegral
    simpa [log_sum_over_places, Matrix.det_isEmpty] using pow_le_one' (O.valuation_le_one ⟨y a, hy⟩) j
  | succ n =>
    have pred_trace : has_transcendence_basis k K (n + 1) := ⟨_, hb⟩
    have height_bounds_all : Nonempty (auxiliary_polynomial_system_height_bound_transcendence k K) := cone_nonempty_finite_dimensional y
    obtain ⟨A⟩ := atlas_chart k K (n + 1) d y height_bounds_all pred_trace hinj hy0 hy1
    obtain ⟨A_j_is_valid_bound, bound_le_t⟩ := ((h_theta_transform k K (n + 1)).2 A.D).1 (d + 2) y halg
    have det_ratio_eq : derivative_product A.D (y ∘ A_j_is_valid_bound) ≠ 0 := (((h_theta_transform k K (n + 1)).2 A.D).2.1 pred_trace _).1 bound_le_t
    obtain ⟨c, hc⟩ := h_intro_109 k K (n + 1) (d + 2) y A hinj
    obtain ⟨s, e, hs, hdom⟩ := h_growth_conditions k K d (n + 1 + 1) y (A.w ∘ A.o) hy1 halg
    obtain ⟨R, U, hU, hu⟩ := h_intro_var_3 k K _ (n + 1) A.next_w A.D (combined_field_element A ![(derivative_product A.D (y ∘ A_j_is_valid_bound))⁻¹, s, s⁻¹]) height_bounds_all
      A.basis A.dual
    obtain ⟨h_witt, ht⟩ := subalgebra_membership_from_coefficients A _ R hu
    have hyR : ∀ a, y a ∈ R := fun a => (h_witt.2.1 a).1
    have h_trans_basis := term_popwqw k K (n + 1) d c y A R U hinj hy0 hy1 hc h_witt hU
    obtain ⟨N, tower_function_growth_tower_construction, T, hcov, hdisc⟩ := h_intro_37 k K (n + 1) d c y A R U hinj hy0 hy1 hc h_witt hU
    have h_implies_valuation_2 := h_roth_theorem (n + 1) d N c (complex_points_of_subalgebra R) U (complex_points_of_subalgebra.evaluate_tag y) (A.masked_perturbed_ratio_flat_main_constructions U c) T _ _ hU.prime_homogeneous_ideal_from_evaluation h_trans_basis.1
      (h_trans_basis.2 N tower_function_growth_tower_construction T hcov hdisc)
    have hindep := (obtained_witness k K (n + 1) R U A.next_w (y ∘ A_j_is_valid_bound) A.D hU (fun i => hyR _) det_ratio_eq (ht 0)).1
    have hpos := hPos n d (complex_points_of_subalgebra R) U (complex_points_of_subalgebra.evaluate_tag y) (A.masked_perturbed_ratio_flat_main_constructions U c) A_j_is_valid_bound hU.prime_homogeneous_ideal_from_evaluation hU.preconnected_zero_locus_dichotomy.isOpen h_trans_basis.1 hindep h_implies_valuation_2
    obtain ⟨C, hC⟩ := cone_map_quadratic_bound A hU.height_one_set hyR h_witt.1 (ht 1) hdom
    have h_det_norm_lower_bound : U.algebraic_independence_bounding ((e : ℝ) • eval_at_gen_hom (complex_points_of_subalgebra.evaluate_tag y) - U.α) :=
      cone_map_cone_membership U A.next_w y hU.proj (hU.weakly_differentiable_of_norm_bounded s (ht 1)) hU.prime_homogeneous_ideal_from_evaluation.2.nonempty
        (fun φ => ring_hom_invertible_nonzero φ (ht 1) (ht 2) hs) (norm_one_lower_bound hy1) hC
    obtain ⟨h, hh, kernel_nonzero⟩ := h_height (n + 1) d e (complex_points_of_subalgebra R) U (complex_points_of_subalgebra.evaluate_tag y) (A.masked_perturbed_ratio_flat_main_constructions U c) A_j_is_valid_bound hU.prime_homogeneous_ideal_from_evaluation h_trans_basis.1 hindep h_implies_valuation_2
      hpos h_det_norm_lower_bound j
    have hcast : ((j + (n + 1) + 3 : ℕ) : ℝ) = (j : ℝ) + ((n + 1 : ℕ) : ℝ) + 3 := by push_cast; ring
    obtain ⟨f, hf, group_convolution_form⟩ := height_with_unity_prepended k K (n + 1) d c y A R U hinj hy0 hy1 hc h_witt hU (j + (n + 1) + 3) j
      ⟨h, by rw [hcast]; exact hh, kernel_nonzero⟩
    obtain ⟨cc, hcc, hlv⟩ := ((h_theta_transform k K (n + 1)).2 A.D).2.2 D
    refine ⟨f * cc ^ (j + (n + 1) + 3), mul_ne_zero hf (pow_ne_zero _ hcc), fun O hO => ?_⟩
    obtain ⟨index_three, corollary_Q⟩ := hc.1 O hO
    obtain ⟨u, hu1, hu2⟩ := h_main_11 k K (n + 1) d y (A.ring index_three : Set K) (A.z index_three) (A.a index_three) A.D O hy0 (A.local_deriv_bound index_three).2
      (fun x hx => corollary_Q x hx)
    refine ⟨u, hu1, fun a => ?_⟩
    have frame_derivative_formula : O.valuation (A.cone_weight_ratio index_three) = O.valuation (log_sum_over_places A.D u) := hu2.symm
    calc O.valuation (y a ^ j * (f * cc ^ (j + (n + 1) + 3)))
        = O.valuation (y a ^ j * f) * O.valuation cc ^ (j + (n + 1) + 3) := by rw [← mul_assoc, map_mul, map_pow]
      _ ≤ O.valuation (A.cone_weight_ratio index_three) ^ (j + (n + 1) + 3) * O.valuation cc ^ (j + (n + 1) + 3) :=
        mul_le_mul_left (group_convolution_form O index_three corollary_Q a) _
      _ = O.valuation (log_sum_over_places D u) ^ (j + (n + 1) + 3) := by rw [hlv u, frame_derivative_formula, map_mul, mul_pow, mul_comm]

end bounded_height_framework.height_bound_conjectures_2.reduction_axioms
