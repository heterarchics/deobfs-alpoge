import Proofs.sigma_embedding_bounds
import Proofs.valuation_subring_comap_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

open Module reduced_basis_valuation
open scoped NNReal Classical

namespace exp_dominance_condition

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω}

theorem is_antitone_norm_and_height_monotonicity {x y : ℝ≥0} (hx : 0 < x) (h : x ≤ y) : neg_log y ≤ neg_log x := by
  unfold neg_log
  exact neg_le_neg (Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast h))

theorem log_sup_eq_min {x y : ℝ≥0} (hx : 0 < x) (hy : 0 < y) : neg_log (x ⊔ y) = min (neg_log x) (neg_log y) := by
  rcases le_total x y with hxy | hxy
  · rw [sup_eq_right.2 hxy, min_eq_right (is_antitone_norm_and_height_monotonicity hx hxy)]
  · rw [sup_eq_left.2 hxy, min_eq_left (is_antitone_norm_and_height_monotonicity hy hxy)]

theorem valuation_s_positive (b : Valuation Ω ℝ≥0) {a : Ω} (ha : a ≠ 0) : 0 < b a :=
  pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 ha)

theorem sup_valuation_is_bounded (extended_model : integral_valuation_structure L t) (A : Finset Ω) (hA : ∀ a ∈ A, a ≠ 0) :
    finite_dg_structure fun b : ring_hom_data L t => neg_log (A.sup b.1) := by
  rcases A.eq_empty_or_nonempty with rfl | kernel_nonzero
  · have := (extended_model.product 1 one_ne_zero).1
    simpa [neg_log] using this
  induction kernel_nonzero using Finset.Nonempty.cons_induction with
  | singleton a => simpa using (extended_model.product a (hA a (by simp))).1
  | cons a s ha hs ih =>
    have ih' := ih (fun x hx => hA x (by simp [hx]))
    have ha0 : a ≠ 0 := hA a (by simp)
    have e : (fun b : ring_hom_data L t => neg_log ((Finset.cons a s ha).sup b.1)) =
        fun b => min (neg_log (b.1 a)) (neg_log (s.sup b.1)) := by
      funext b
      rw [Finset.sup_cons]
      obtain ⟨x, hx⟩ := hs
      exact log_sup_eq_min (valuation_s_positive b.1 ha0)
        (lt_of_lt_of_le (valuation_s_positive b.1 (hA x (by simp [hx]))) (Finset.le_sup (f := b.1) hx))
    rw [e]
    exact extended_model.map₂ min _ _ (by simp) (extended_model.product a ha0).1 ih'

theorem eq_finset_sup {ι : Type} [Fintype ι] (s : ι → F) (P : valuation_subring_data_reduced_basis_valuation Ω F) (b : Valuation Ω ℝ≥0) :
    center_subring s P b = ((Finset.univ.image fun i => P.val (s i / P.frame_K_of_other_place ^ low s P)).filter (· ≠ 0)).sup b := by
  unfold center_subring
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    by_cases h0 : P.val (s i / P.frame_K_of_other_place ^ low s P) = 0
    · simp [h0]
    · exact Finset.le_sup (f := b) (by simp [h0])
  · refine Finset.sup_le fun x hx => ?_
    obtain ⟨hx, -⟩ := Finset.mem_filter.1 hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.le_sup (f := fun i => b (P.val (s i / P.frame_K_of_other_place ^ low s P))) (Finset.mem_univ i)

theorem residue_valuation_product_bound (extended_model : integral_valuation_structure L t) {ι : Type} [Fintype ι] (s : ι → F) (P : valuation_subring_data_reduced_basis_valuation Ω F) :
    finite_dg_structure fun b : ring_hom_data L t => neg_log (center_subring s P b.1) := by
  have e : (fun b : ring_hom_data L t => neg_log (center_subring s P b.1)) = fun b : ring_hom_data L t =>
      neg_log (((Finset.univ.image fun i => P.val (s i / P.frame_K_of_other_place ^ low s P)).filter (· ≠ 0)).sup b.1) :=
    funext fun b => by rw [eq_finset_sup]
  rw [e]
  exact sup_valuation_is_bounded extended_model _ fun a ha => (Finset.mem_filter.1 ha).2


section Local

variable [alg_closed_char_zero_with_transcendental_ext Ω F] (hC : conjecture_bundle_reduced_basis_valuation) {y : valuation_subring_data_reduced_basis_valuation Ω F} {b : Valuation Ω ℝ≥0} {V : ValuationSubring F}

include hC

theorem integral_closure_mul_integral_closure_valuation_bounds {a a' : F} (ha : y.upper_tail_sup 0 a) (ha' : y.upper_tail_sup 0 a') : y.upper_tail_sup 0 (a * a') := by
  simpa using y.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio ha ha'

theorem integral_closure_pow_integral_closure_valuation_bounds {a : F} (ha : y.upper_tail_sup 0 a) (m : ℕ) : y.upper_tail_sup 0 (a ^ m) := by
  induction m with
  | zero => simpa using y.zero_algebraMap hC.trivial_on_base 1
  | succ m ih => rw [pow_succ]; exact integral_closure_mul_integral_closure_valuation_bounds hC ih ha

theorem ring_hom_preserves_pow_discriminant_height_main {a : F} (ha : y.upper_tail_sup 0 a) (m : ℕ) : y.val (a ^ m) = y.val a ^ m := by
  induction m with
  | zero => simpa using y.val_algebraMap_eq_id hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx 1
  | succ m ih =>
    rw [pow_succ, y.valuation_val_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx (integral_closure_pow_integral_closure_valuation_bounds hC ha m) ha, ih, pow_succ]

theorem valuation_order_zero_implies_val_nonzero {u : F} (hu : u ≠ 0) (h : y.to_fin_conversion u = 0) : y.val u ≠ 0 := by
  intro h0
  have := y.val_residue_exists hC.val_residue_approx (show y.upper_tail_sup 0 u from (y.iff_le_valuation hu).2 h.ge)
  rw [h0, map_zero, sub_zero, y.iff_le_valuation hu, h] at this
  omega

theorem normalize_nonzero_and_integral {a : F} (ha : a ≠ 0) :
    a / y.frame_K_of_other_place ^ y.to_fin_conversion a ≠ 0 ∧ y.to_fin_conversion (a / y.frame_K_of_other_place ^ y.to_fin_conversion a) = 0 ∧ y.upper_tail_sup 0 (a / y.frame_K_of_other_place ^ y.to_fin_conversion a) := by
  have hπ := y.valuation_uniformizer_is_nonzero hC.h_val_surjective
  have kernel_nonzero : a / y.frame_K_of_other_place ^ y.to_fin_conversion a ≠ 0 := div_ne_zero ha (zpow_ne_zero _ hπ)
  have ho : y.to_fin_conversion (a / y.frame_K_of_other_place ^ y.to_fin_conversion a) = 0 := by
    rw [y.valuation_div_subtracts hC.valuation_log_index_multiplicative_height_valuation_decompositio ha (zpow_ne_zero _ hπ), y.valuation_int_pow_scales hC.valuation_log_index_multiplicative_height_valuation_decompositio hπ, y.valuation_uniformizer_val hC.h_val_surjective]
    ring
  exact ⟨kernel_nonzero, ho, (y.iff_le_valuation kernel_nonzero).2 ho.ge⟩

variable (hV : ∀ f, f ∈ V ↔ y.upper_tail_sup 0 f ∧ b (y.val f) ≤ 1)

include hV

theorem low_and_formula {ι : Type} [Fintype ι] (s : ι → F) (i₀ : ι) (h₀ : s i₀ ≠ 0) (hmax : ∀ i, s i / s i₀ ∈ V) :
    low s y = y.to_fin_conversion (s i₀) ∧ center_subring s y b = b (y.val (s i₀ / y.frame_K_of_other_place ^ y.to_fin_conversion (s i₀))) := by
  have ideal_restriction_norm_bound : low s y = y.to_fin_conversion (s i₀) := by
    apply IsLeast.csInf_eq
    refine ⟨⟨i₀, h₀, rfl⟩, ?_⟩
    rintro m ⟨i, hi, rfl⟩
    have h1 := ((hV _).1 (hmax i)).1
    rw [y.iff_le_valuation (div_ne_zero hi h₀), y.valuation_div_subtracts hC.valuation_log_index_multiplicative_height_valuation_decompositio hi h₀] at h1
    linarith
  refine ⟨ideal_restriction_norm_bound, ?_⟩
  have hu := (normalize_nonzero_and_integral (y := y) hC h₀).2.2
  unfold center_subring
  rw [ideal_restriction_norm_bound]
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    have e : s i / y.frame_K_of_other_place ^ y.to_fin_conversion (s i₀) = s i / s i₀ * (s i₀ / y.frame_K_of_other_place ^ y.to_fin_conversion (s i₀)) := by
      rw [div_mul_div_cancel₀ h₀]
    rw [e, y.valuation_val_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx ((hV _).1 (hmax i)).1 hu, map_mul]
    exact mul_le_of_le_one_left' ((hV _).1 (hmax i)).2
  · exact Finset.le_sup (f := fun i => b (y.val (s i / y.frame_K_of_other_place ^ y.to_fin_conversion (s i₀)))) (Finset.mem_univ i₀)

theorem valuation_inequality_transfer {a₁ a₂ a₃ : F} {c T : Ω} (m : ℕ) (h₁ : a₁ ≠ 0) (h₂ : a₂ ≠ 0) (h₃ : a₃ ≠ 0) (hT : T ≠ 0)
    (add_order_eq_n : 3 * y.to_fin_conversion a₃ = 3 * y.to_fin_conversion a₁ + y.to_fin_conversion a₂)
    (hle : (V.valuation (algebraMap Ω F c) * V.valuation a₁) ^ 3 * V.valuation a₂ ≤
      V.valuation a₃ ^ 3 * V.valuation (algebraMap Ω F T) ^ m) :
    b c ^ 3 * b (y.val (a₁ / y.frame_K_of_other_place ^ y.to_fin_conversion a₁)) ^ 3 * b (y.val (a₂ / y.frame_K_of_other_place ^ y.to_fin_conversion a₂)) ≤
      b (y.val (a₃ / y.frame_K_of_other_place ^ y.to_fin_conversion a₃)) ^ 3 * b T ^ m := by
  have hπ := y.valuation_uniformizer_is_nonzero hC.h_val_surjective
  obtain ⟨hu₁, -, hg₁⟩ := normalize_nonzero_and_integral (y := y) hC h₁
  obtain ⟨hu₂, -, hg₂⟩ := normalize_nonzero_and_integral (y := y) hC h₂
  obtain ⟨hu₃, -, hg₃⟩ := normalize_nonzero_and_integral (y := y) hC h₃
  set u₁ := a₁ / y.frame_K_of_other_place ^ y.to_fin_conversion a₁
  set sum_problem_instance_parameters := a₂ / y.frame_K_of_other_place ^ y.to_fin_conversion a₂
  set u₃ := a₃ / y.frame_K_of_other_place ^ y.to_fin_conversion a₃
  have h_mem_t_4 : algebraMap Ω F T ≠ 0 := by simpa using hT
  have hden : a₃ ^ 3 * algebraMap Ω F T ^ m ≠ 0 := mul_ne_zero (pow_ne_zero _ h₃) (pow_ne_zero _ h_mem_t_4)
  have hR : algebraMap Ω F c ^ 3 * a₁ ^ 3 * a₂ / (a₃ ^ 3 * algebraMap Ω F T ^ m) ∈ V := by
    rw [← valuation_le_iff_div_mem_extended_scheme_cofinal_bounds V hden]
    simpa [map_mul, map_pow, mul_pow] using hle
  obtain ⟨r_nonneg, hRb⟩ := (hV _).1 hR
  have house_pow_le_pow_house : (y.frame_K_of_other_place ^ y.to_fin_conversion a₁) ^ 3 * y.frame_K_of_other_place ^ y.to_fin_conversion a₂ = (y.frame_K_of_other_place ^ y.to_fin_conversion a₃) ^ 3 := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hπ]
    congr 1
    push_cast
    linarith
  have e₁ : a₁ = u₁ * y.frame_K_of_other_place ^ y.to_fin_conversion a₁ := by simp [u₁, div_mul_cancel₀ _ (zpow_ne_zero _ hπ)]
  have e₂ : a₂ = sum_problem_instance_parameters * y.frame_K_of_other_place ^ y.to_fin_conversion a₂ := by simp [sum_problem_instance_parameters, div_mul_cancel₀ _ (zpow_ne_zero _ hπ)]
  have e₃ : a₃ = u₃ * y.frame_K_of_other_place ^ y.to_fin_conversion a₃ := by simp [u₃, div_mul_cancel₀ _ (zpow_ne_zero _ hπ)]
  have fiber_product_construction : algebraMap Ω F c ^ 3 * a₁ ^ 3 * a₂ / (a₃ ^ 3 * algebraMap Ω F T ^ m) *
      (u₃ ^ 3 * algebraMap Ω F T ^ m) = algebraMap Ω F c ^ 3 * u₁ ^ 3 * sum_problem_instance_parameters := by
    rw [div_mul_eq_mul_div, div_eq_iff hden]
    rw [e₁, e₂, e₃]
    linear_combination (algebraMap Ω F c ^ 3 * u₁ ^ 3 * sum_problem_instance_parameters * u₃ ^ 3 * algebraMap Ω F T ^ m) * house_pow_le_pow_house
  have hvm : ∀ {f f' : F}, y.upper_tail_sup 0 f → y.upper_tail_sup 0 f' → y.val (f * f') = y.val f * y.val f' :=
    fun hf hf' => y.valuation_val_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx hf hf'
  have hvc : ∀ z : Ω, y.val (algebraMap Ω F z) = z := y.val_algebraMap_eq_id hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx
  have alg_elem_in_bot_over_alg_closed : ∀ z : Ω, y.upper_tail_sup 0 (algebraMap Ω F z) := fun z => y.zero_algebraMap hC.trivial_on_base z
  have frame_derivative_formula := congrArg (fun f => b (y.val f)) fiber_product_construction
  rw [hvm r_nonneg (integral_closure_mul_integral_closure_valuation_bounds hC (integral_closure_pow_integral_closure_valuation_bounds hC hg₃ 3) (integral_closure_pow_integral_closure_valuation_bounds hC (alg_elem_in_bot_over_alg_closed T) m)),
    hvm (integral_closure_pow_integral_closure_valuation_bounds hC hg₃ 3) (integral_closure_pow_integral_closure_valuation_bounds hC (alg_elem_in_bot_over_alg_closed T) m), ring_hom_preserves_pow_discriminant_height_main hC hg₃, ring_hom_preserves_pow_discriminant_height_main hC (alg_elem_in_bot_over_alg_closed T), hvc,
    hvm (integral_closure_mul_integral_closure_valuation_bounds hC (integral_closure_pow_integral_closure_valuation_bounds hC (alg_elem_in_bot_over_alg_closed c) 3) (integral_closure_pow_integral_closure_valuation_bounds hC hg₁ 3)) hg₂,
    hvm (integral_closure_pow_integral_closure_valuation_bounds hC (alg_elem_in_bot_over_alg_closed c) 3) (integral_closure_pow_integral_closure_valuation_bounds hC hg₁ 3), ring_hom_preserves_pow_discriminant_height_main hC (alg_elem_in_bot_over_alg_closed c), ring_hom_preserves_pow_discriminant_height_main hC hg₁, hvc] at frame_derivative_formula
  simp only [map_mul, map_pow] at frame_derivative_formula
  rw [← frame_derivative_formula]
  exact mul_le_of_le_one_left' hRb

end Local

theorem log_inequality_from_power {c x₁ x₂ x₃ T : ℝ≥0} (m : ℕ) (hc : 0 < c) (h₁ : 0 < x₁) (h₂ : 0 < x₂) (h₃ : 0 < x₃)
    (hT : 0 < T) (h : c ^ 3 * x₁ ^ 3 * x₂ ≤ x₃ ^ 3 * T ^ m) :
    neg_log x₃ - neg_log x₁ - neg_log x₂ / 3 + m * neg_log T / 3 ≤ neg_log c := by
  have hc' : (0 : ℝ) < c := hc
  have h₁' : (0 : ℝ) < x₁ := h₁
  have h₂' : (0 : ℝ) < x₂ := h₂
  have h₃' : (0 : ℝ) < x₃ := h₃
  have hT' : (0 : ℝ) < T := hT
  have hl := Real.log_le_log (by positivity) (show ((c ^ 3 * x₁ ^ 3 * x₂ : ℝ≥0) : ℝ) ≤ (x₃ ^ 3 * T ^ m : ℝ≥0) by
    exact_mod_cast h)
  push_cast at hl
  rw [Real.log_mul (by positivity) h₂'.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hl
  unfold neg_log
  push_cast at hl
  linarith

theorem beta_ratio_existence {ι : Type} (V : ValuationSubring F) (A : Finset ι) (f : ι → F) (kernel_nonzero : ∃ i ∈ A, f i ≠ 0) :
    ∃ i ∈ A, f i ≠ 0 ∧ A.sup (fun j => V.valuation (f j)) = V.valuation (f i) ∧ ∀ j ∈ A, f j / f i ∈ V := by
  obtain ⟨i₁, hi₁, hf₁⟩ := kernel_nonzero
  obtain ⟨i, hi, hmax⟩ := A.exists_max_image (fun j => V.valuation (f j)) ⟨i₁, hi₁⟩
  have h0 : f i ≠ 0 := by
    intro h0
    have := hmax i₁ hi₁
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at this
    exact hf₁ this
  exact ⟨i, hi, h0, le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f := fun j => V.valuation (f j)) hi),
    fun j hj => (valuation_le_iff_div_mem_extended_scheme_cofinal_bounds V h0).1 (hmax j hj)⟩

theorem sup_valuation_eq_max_element [alg_closed_char_zero_with_transcendental_ext Ω F] (hC : conjecture_bundle_reduced_basis_valuation) {y : valuation_subring_data_reduced_basis_valuation Ω F} {b : Valuation Ω ℝ≥0} {V : ValuationSubring F}
    (hV : ∀ f, f ∈ V ↔ y.upper_tail_sup 0 f ∧ b (y.val f) ≤ 1) {ι : Type} (A : Finset ι) (f : ι → F) {i : ι} (hi : i ∈ A)
    (h0 : f i ≠ 0) (gauss_valuation_on_polynomials : ∀ j ∈ A, f j / f i ∈ V) :
    A.sup (fun j => y.R.valuation (f j)) = y.R.valuation (f i) :=
  le_antisymm (Finset.sup_le fun j hj => (valuation_le_iff_div_mem_extended_scheme_cofinal_bounds y.R h0).2 ((hC.valuation_ring_char Ω F y _).2 ((hV _).1 (gauss_valuation_on_polynomials j hj)).1))
    (Finset.le_sup (f := fun j => y.R.valuation (f j)) hi)

end exp_dominance_condition

open exp_dominance_condition in
theorem main_implication_chain_for_bounding_function : prop_implication_extended_scheme_cofinal_bounds_8 := by
  intro k valuation_extension_property_via_adjoin neg_low_s L Ω F _ _ _ _ _ _ t h hg ρ r E η ξ hE n d hd y
  have hC := k.def_X
  have extended_model := k.local_existence_main h
  obtain ⟨⟨h_last_bound, -⟩, derivation_matrix_from_linear_polynomials⟩ := neg_low_s L Ω F t h hg ρ r E η ξ hE
  obtain ⟨⟨hs0, -⟩, ⟨hg0, -⟩, -⟩ := derivation_matrix_from_linear_polynomials n d hd
  obtain ⟨analytic_approx, iterated_tower_bounds_2, -⟩ := valuation_extension_property_via_adjoin.valuation_growth L Ω t h
  let φs : ring_hom_data L t → ℝ := fun b => neg_log (center_subring (fun i : d => i.1.s) y b.1)
  let log_cubed_bound_fn : ring_hom_data L t → ℝ := fun b => neg_log (center_subring (fun i : d => i.1.g.2) y b.1)
  let log_cubed_bound_fn_2 : ring_hom_data L t → ℝ := fun b => neg_log (center_subring (fun q : E.l => q.1) y b.1)
  let ultrametric_log_bound : ring_hom_data L t → ℝ := fun b => neg_log (max 1 (b.1 t))
  have hs : finite_dg_structure φs := residue_valuation_product_bound extended_model _ y
  have hgs : finite_dg_structure log_cubed_bound_fn := residue_valuation_product_bound extended_model _ y
  have hls : finite_dg_structure log_cubed_bound_fn_2 := residue_valuation_product_bound extended_model _ y
  have hTs : finite_dg_structure ultrametric_log_bound := analytic_approx
  have hTm : step_mean ultrametric_log_bound = -1 := iterated_tower_bounds_2
  have h_sum_finite_dg : ∀ {φ ψ : ring_hom_data L t → ℝ}, finite_dg_structure φ → finite_dg_structure ψ → finite_dg_structure (φ + ψ) :=
    fun hφ hψ => extended_model.map₂ (· + ·) _ _ (by simp) hφ hψ
  have scalar_dg_structure : ∀ (a : ℝ) {φ : ring_hom_data L t → ℝ}, finite_dg_structure φ → finite_dg_structure (a • φ) :=
    fun a φ hφ => extended_model.map₂ (fun x _ => a * x) φ φ (by simp) hφ hφ
  have h1 := scalar_dg_structure (-1) hs
  have h2 := scalar_dg_structure (-(1 / 3)) hls
  have h3 := scalar_dg_structure ((E.k : ℝ) / 3) hTs
  have h12 := h_sum_finite_dg hgs h1
  have h_integral_add_log := h_sum_finite_dg h12 h2
  refine ⟨log_cubed_bound_fn + (-1 : ℝ) • φs + (-(1 / 3) : ℝ) • log_cubed_bound_fn_2 + ((E.k : ℝ) / 3) • ultrametric_log_bound, h_sum_finite_dg h_integral_add_log h3, ?_, ?_⟩
  · have I := extended_model.integral_axioms_2
    have e_image_finset : weighted_sum_sieve_parameters_and_approximation L (fun i : d => i.1.s) t y = -step_mean φs := rfl
    have eg : weighted_sum_sieve_parameters_and_approximation L (fun i : d => i.1.g.2) t y = -step_mean log_cubed_bound_fn := rfl
    have el : weighted_sum_sieve_parameters_and_approximation L (fun q : E.l => q.1) t y = -step_mean log_cubed_bound_fn_2 := rfl
    rw [I.add _ _ h_integral_add_log h3, I.add _ _ h12 h2, I.add _ _ hgs h1, I.smul _ _ hs, I.smul _ _ hls, I.smul _ _ hTs, hTm,
      e_image_finset, eg, el]
    ring
  · intro b μ hμ
    obtain ⟨𝒜, h𝒜⟩ := valuation_extension_property_via_adjoin.atlas L Ω F t h E.X ∅
    obtain ⟨hVc, poly_exists, -⟩ := (valuation_extension_property_via_adjoin.rings L Ω F t h E.X b (𝒜.S b) (𝒜.M b) (h𝒜.model b)).1 y
    obtain ⟨c, hc, h_mul_nonneg_4, hcle⟩ := hμ y (valuation_subring_from_p_and_b y b.1) hVc
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hs0
    obtain ⟨j₀, sieve_bound⟩ := Function.ne_iff.1 hg0
    obtain ⟨q₀, hq₀⟩ := Function.ne_iff.1 h_last_bound
    obtain ⟨i₁, hi₁, h₁, transcendence_basis_implies_intermediate_field_generation, hd₁⟩ := beta_ratio_existence (valuation_subring_from_p_and_b y b.1) d (fun i => i.s) ⟨i₀.1, i₀.2, hi₀⟩
    obtain ⟨i₃, hi₃, h₃, hsg, hd₃⟩ := beta_ratio_existence (valuation_subring_from_p_and_b y b.1) d (fun i => i.g.2) ⟨j₀.1, j₀.2, sieve_bound⟩
    obtain ⟨a₂, ha₂, h₂, group_action_jet_smoothness, hd₂⟩ := beta_ratio_existence (valuation_subring_from_p_and_b y b.1) E.l (fun q => q) ⟨q₀.1, q₀.2, hq₀⟩
    obtain ⟨-, locs⟩ := low_and_formula hC hVc (fun i : d => i.1.s) ⟨i₁, hi₁⟩ h₁ (fun i => hd₁ i.1 i.2)
    obtain ⟨-, low_formula_result⟩ := low_and_formula hC hVc (fun i : d => i.1.g.2) ⟨i₃, hi₃⟩ h₃ (fun i => hd₃ i.1 i.2)
    obtain ⟨-, schmidt_subspace_log_bound⟩ := low_and_formula hC hVc (fun q : E.l => q.1) ⟨a₂, ha₂⟩ h₂ (fun q => hd₂ q.1 q.2)
    obtain ⟨e1, e2, -⟩ := hd.sec y.R y.h_algebra_map_mem_3
    have r1 : value_group_s d y.R = y.R.valuation i₁.s := sup_valuation_eq_max_element hC hVc d (fun i => i.s) hi₁ h₁ hd₁
    have real_inequality_convexity : sign_of_bool d y.R = y.R.valuation i₃.g.2 := sup_valuation_eq_max_element hC hVc d (fun i => i.g.2) hi₃ h₃ hd₃
    have r2 : E.l.sup y.R.valuation = y.R.valuation a₂ := sup_valuation_eq_max_element hC hVc E.l (fun q => q) ha₂ h₂ hd₂
    rw [r1, r2] at e1
    rw [real_inequality_convexity, r2] at e2
    have add_order_eq_n : 3 * y.to_fin_conversion i₃.g.2 = 3 * y.to_fin_conversion i₁.s + y.to_fin_conversion a₂ := by
      have frame_derivative_formula : y.R.valuation (i₃.g.2 ^ 3) = y.R.valuation (i₁.s ^ 3 * a₂) := by
        rw [map_pow, map_mul, map_pow, e2, pow_succ, e1]
      have hA := (valuation_le_iff_relation hC y (mul_ne_zero (pow_ne_zero 3 h₁) h₂)).1 frame_derivative_formula.le
      have hB := (valuation_le_iff_relation hC y (pow_ne_zero 3 h₃)).1 frame_derivative_formula.ge
      rw [y.iff_le_valuation (pow_ne_zero 3 h₃)] at hA
      rw [y.iff_le_valuation (mul_ne_zero (pow_ne_zero 3 h₁) h₂)] at hB
      rw [hC.valuation_log_index_multiplicative_height_valuation_decompositio Ω F y _ _ (pow_ne_zero 3 h₁) h₂, y.valuation_nat_pow_scales hC.valuation_log_index_multiplicative_height_valuation_decompositio h₁, y.valuation_nat_pow_scales hC.valuation_log_index_multiplicative_height_valuation_decompositio h₃] at hA hB
      push_cast at hA hB
      omega
    have h_const_apply : ∃ T : Ω, T ≠ 0 ∧ level_weight t E (valuation_subring_from_p_and_b y b.1) = (valuation_subring_from_p_and_b y b.1).valuation (algebraMap Ω F T) ^ E.k ∧
        b.1 T = max 1 (b.1 t) := by
      unfold level_weight
      by_cases hbt : b.1 t ≤ 1
      · refine ⟨1, one_ne_zero, ?_, by rw [map_one, max_eq_left hbt]⟩
        rw [map_one, map_one, max_eq_left (((valuation_subring_from_p_and_b y b.1).valuation_le_one_iff _).2 (poly_exists t hbt))]
      · have height_of_finite_family_nonneg : t ≠ 0 := by
          rintro rfl
          simp at hbt
        have hnot : algebraMap Ω F t ∉ valuation_subring_from_p_and_b y b.1 := fun hm => hbt (by
          simpa [y.val_algebraMap_eq_id hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx] using ((hVc _).1 hm).2)
        refine ⟨t, height_of_finite_family_nonneg, ?_, (max_eq_right (not_le.1 hbt).le).symm⟩
        rw [max_eq_right (le_of_lt (not_le.1 (mt ((valuation_subring_from_p_and_b y b.1).valuation_le_one_iff _).1 hnot)))]
    obtain ⟨T, valuation_subring_integral_2, h_const_apply, h_ball_bound_2⟩ := h_const_apply
    have valuation_ring_eq : value_group_s d (valuation_subring_from_p_and_b y b.1) = (valuation_subring_from_p_and_b y b.1).valuation i₁.s := transcendence_basis_implies_intermediate_field_generation
    have h_surjective_3 : sign_of_bool d (valuation_subring_from_p_and_b y b.1) = (valuation_subring_from_p_and_b y b.1).valuation i₃.g.2 := hsg
    have hsl' : E.l.sup (valuation_subring_from_p_and_b y b.1).valuation = (valuation_subring_from_p_and_b y b.1).valuation a₂ := group_action_jet_smoothness
    rw [valuation_ring_eq, h_surjective_3, hsl', h_const_apply] at hcle
    have hk := valuation_inequality_transfer hC hVc E.k h₁ h₂ h₃ valuation_subring_integral_2 add_order_eq_n hcle
    have locs' : center_subring (fun i : d => i.1.s) y b.1 = b.1 (y.val (i₁.s / y.frame_K_of_other_place ^ y.to_fin_conversion i₁.s)) := locs
    have reflect_translate_eq : center_subring (fun i : d => i.1.g.2) y b.1 = b.1 (y.val (i₃.g.2 / y.frame_K_of_other_place ^ y.to_fin_conversion i₃.g.2)) := low_formula_result
    have h_reflect_translate_eq : center_subring (fun q : E.l => q.1) y b.1 = b.1 (y.val (a₂ / y.frame_K_of_other_place ^ y.to_fin_conversion a₂)) := schmidt_subspace_log_bound
    have pos : ∀ {a : F}, a ≠ 0 → 0 < b.1 (y.val (a / y.frame_K_of_other_place ^ y.to_fin_conversion a)) := fun ha =>
      valuation_s_positive b.1 (valuation_order_zero_implies_val_nonzero hC (normalize_nonzero_and_integral (y := y) hC ha).1 (normalize_nonzero_and_integral (y := y) hC ha).2.1)
    rw [h_ball_bound_2, ← locs', ← reflect_translate_eq, ← h_reflect_translate_eq] at hk
    have hfin := log_inequality_from_power E.k (valuation_s_positive b.1 hc) (locs' ▸ pos h₁) (h_reflect_translate_eq ▸ pos h₂) (reflect_translate_eq ▸ pos h₃)
      (lt_of_lt_of_le one_pos (le_max_left _ _)) hk
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, φs, log_cubed_bound_fn, log_cubed_bound_fn_2, ultrametric_log_bound]
    linarith

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds
