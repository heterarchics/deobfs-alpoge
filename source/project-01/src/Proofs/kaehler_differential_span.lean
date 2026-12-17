module
public import Proofs.dual_pairing_valuation
public import Proofs.formally_smooth_quotient
public import Proofs.valuation_subring_uniqueness_3
public import Proofs.valuation_weight_link

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.Dual

open NumberField IsDedekindDomain smooth_frame_approximation_height_bounds
open scoped NNReal

namespace valuation_extension_kahler_2

section gaussian_space_structure

variable {F : Type} [Field F] [Algebra dual_algebraic_closure_Q F] {g : ℕ}

def kaehler_differential_spanned (v : Valuation F ℝ≥0) (T : Fin g → F) (f : F) : Prop :=
  ∃ a : Fin g → F, (∀ i, v (a i) ≤ 1) ∧
    KaehlerDifferential.D dual_algebraic_closure_Q F f = ∑ i, a i • KaehlerDifferential.D dual_algebraic_closure_Q F (T i)

theorem kaehler_differential_algebraMap_spanned (v : Valuation F ℝ≥0) (T : Fin g → F) (c : dual_algebraic_closure_Q) :
    kaehler_differential_spanned v T (algebraMap dual_algebraic_closure_Q F c) :=
  ⟨0, fun _ => by simp, by simp⟩

variable {v : Valuation F ℝ≥0} {T : Fin g → F} {x y : F}

theorem kaehler_differential_spanned.add (hx : kaehler_differential_spanned v T x) (hy : kaehler_differential_spanned v T y) : kaehler_differential_spanned v T (x + y) := by
  obtain ⟨a, ha, hxa⟩ := hx
  obtain ⟨b, hb, hyb⟩ := hy
  refine ⟨a + b, fun i => (Valuation.map_add _ _ _).trans (max_le (ha i) (hb i)), ?_⟩
  rw [map_add, hxa, hyb, ← Finset.sum_add_distrib]
  simp only [Pi.add_apply, add_smul]

theorem kaehler_differential_spanned.mul (hx : kaehler_differential_spanned v T x) (hy : kaehler_differential_spanned v T y) (hx1 : v x ≤ 1) (hy1 : v y ≤ 1) :
    kaehler_differential_spanned v T (x * y) := by
  obtain ⟨a, ha, hxa⟩ := hx
  obtain ⟨b, hb, hyb⟩ := hy
  refine ⟨fun i => x * b i + y * a i, fun i => (Valuation.map_add _ _ _).trans (max_le ?_ ?_), ?_⟩
  · rw [map_mul]; exact mul_le_one' hx1 (hb i)
  · rw [map_mul]; exact mul_le_one' hy1 (ha i)
  · rw [Derivation.leibniz, hxa, hyb, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    simp only [smul_smul, add_smul]

theorem kaehler_differential_spanned.inv_2 (hx : kaehler_differential_spanned v T x) (h1 : v x = 1) : kaehler_differential_spanned v T x⁻¹ := by
  obtain ⟨a, ha, hxa⟩ := hx
  refine ⟨fun i => -x⁻¹ ^ 2 * a i, fun i => ?_, ?_⟩
  · rw [map_mul, Valuation.map_neg, map_pow, map_inv₀, h1, inv_one, one_pow, one_mul]
    exact ha i
  · rw [Derivation.leibniz_inv, hxa, Finset.smul_sum]
    simp only [smul_smul]

theorem kaehler_differential_transfer_algebra {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {a : L →+* dual_algebraic_closure_Q}
    {ψ : K →+* F} (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : proper_flat_pullback_cover_structure a ψ) {w : HeightOneSpectrum (𝓞 L)} {O : Subalgebra (𝓞 L) K}
    {T : Fin g → K} (hch : smooth_frame_structure w O T) (ratio_le_sum_cross : ∀ z ∈ O, v (ψ z) ≤ 1) {z : K} (hz : z ∈ O) :
    kaehler_differential_spanned v (ψ ∘ T) (ψ z) := by
  obtain ⟨c, hc, hD⟩ := hch.span z hz
  letI : Algebra L dual_algebraic_closure_Q := a.toAlgebra
  letI : Algebra K F := ψ.toAlgebra
  letI : Algebra L F := (ψ.comp (algebraMap L K)).toAlgebra
  haveI : IsScalarTower L K F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower L dual_algebraic_closure_Q F := IsScalarTower.of_algebraMap_eq fun y => RingHom.congr_fun nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.1 y
  exact ⟨fun i => ψ (c i), fun i => ratio_le_sum_cross _ (hc i),
    valuation_height_one_bounds.kaehler_differential_base_change_valuation_height_one_bounds (L₄ := dual_algebraic_closure_Q) (field_data_2 := F) T z c hD⟩

end gaussian_space_structure

section Constants

theorem valuation_of_ring_hom_image_of_integral_element_le_one (s : ultrametric_data) {L : Type} [Field L] [NumberField L] (a : L →+* dual_algebraic_closure_Q) (r : 𝓞 L) :
    s.v (a r) ≤ 1 := by
  have hint : IsIntegral ℤ (a r) := (RingOfIntegers.isIntegral_coe r).map a.toIntAlgHom
  exact (Valuation.integer.integers s.v).mem_of_integral (hint.tower_top (A := s.v.integer))

theorem valuation_lt_one_iff_inverse_gt_one_dual_valuation_height_one_kaehler {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (u : Valuation K Γ)
    {x : K} (hx : x ≠ 0) : u x < 1 ↔ ¬ u x⁻¹ ≤ 1 := by
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff u).2 hx)), not_le]

theorem valuation_lt_one_at_height_one_spectrum {s : ultrametric_data} {L : Type} [Field L] [NumberField L] {a : L →+* dual_algebraic_closure_Q}
    {w : HeightOneSpectrum (𝓞 L)} (hw : s.good_bound_structure_ackermann_iterate_bounds_3 a w) (c : L) : s.v (a c) < 1 ↔ w.valuation L c < 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  rw [valuation_lt_one_iff_inverse_gt_one_dual_valuation_height_one_kaehler _ ((map_ne_zero a).2 hc), valuation_lt_one_iff_inverse_gt_one_dual_valuation_height_one_kaehler _ hc, ← map_inv₀, hw]

theorem pos_def_implies_exists_K (s : ultrametric_data) {L : Type} [Field L] [NumberField L] (a : L →+* dual_algebraic_closure_Q) :
    ∃ w : HeightOneSpectrum (𝓞 L), s.good_bound_structure_ackermann_iterate_bounds_3 a w := by
  classical
  let f : 𝓞 L →+* dual_algebraic_closure_Q := a.comp (algebraMap (𝓞 L) L)
  have hle : ∀ r, s.v (f r) ≤ 1 := valuation_of_ring_hom_image_of_integral_element_le_one s a
  let P : Ideal (𝓞 L) :=
    { carrier := {r | s.v (f r) < 1}
      add_mem' := fun {x y} (hx : s.v (f x) < 1) (hy : s.v (f y) < 1) => show s.v (f (x + y)) < 1 by
        rw [map_add]; exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hx hy)
      zero_mem' := show s.v (f 0) < 1 by simp
      smul_mem' := fun c x (hx : s.v (f x) < 1) => show s.v (f (c * x)) < 1 by
        rw [map_mul, map_mul]; exact (mul_le_of_le_one_left' (hle c)).trans_lt hx }
  have hmem : ∀ r, r ∈ P ↔ s.v (f r) < 1 := fun _ => Iff.rfl
  have hP : P.IsPrime := by
    refine ⟨fun h => ?_, fun {x y} hxy => ?_⟩
    · have h1 := (hmem 1).1 (h ▸ Submodule.mem_top)
      simp at h1
    · by_contra kernel_nonzero
      simp only [not_or, hmem, not_lt] at kernel_nonzero
      have h2 := (hmem _).1 hxy
      rw [map_mul, map_mul, le_antisymm (hle x) kernel_nonzero.1, le_antisymm (hle y) kernel_nonzero.2, one_mul] at h2
      exact lt_irrefl _ h2
  have hp : (s.p : dual_algebraic_closure_Q) ≠ 0 := Nat.cast_ne_zero.2 s.prime.ne_zero
  have kernel_nonzero : P ≠ ⊥ := by
    intro h
    have hpP : (s.p : 𝓞 L) ∈ P := (hmem _).2 (by rw [map_natCast]; exact s.lt)
    rw [h, Ideal.mem_bot] at hpP
    have := congrArg f hpP
    rw [map_natCast, map_zero] at this
    exact hp this
  let w : HeightOneSpectrum (𝓞 L) := ⟨P, hP, kernel_nonzero⟩
  refine ⟨w, fun c => ?_⟩
  have key := formally_smooth_valuation_extension.valuation_subring_uniqueness_main L w (s.v.comap a).valuationSubring (fun r => hle r)
    (fun r hr x hx h1 => by
      have h2 : s.v (a ((r : L) * x)) < 1 := by
        rw [map_mul, map_mul]
        exact mul_lt_one_of_lt_of_le ((hmem r).1 hr) hx
      rw [h1, map_one, map_one] at h2
      exact lt_irrefl _ h2) c
  exact key

theorem compatible_height_one_primes_in_number_field_extension {s : ultrametric_data} {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L']
    [Algebra L L'] {a : L →+* dual_algebraic_closure_Q} {a' : L' →+* dual_algebraic_closure_Q} (hb : a'.comp (algebraMap L L') = a)
    {w : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 L')} (hw : s.good_bound_structure_ackermann_iterate_bounds_3 a w) (hw' : s.good_bound_structure_ackermann_iterate_bounds_3 a' w') :
    compatible_valuations w w' := fun c => by
  rw [← valuation_lt_one_at_height_one_spectrum hw', ← valuation_lt_one_at_height_one_spectrum hw, ← RingHom.comp_apply, hb]

theorem ring_hom_into_algebraic_closure_is_algebraic {L : Type} [Field L] [NumberField L] (a : L →+* dual_algebraic_closure_Q) :
    (letI := a.toAlgebra; Algebra.IsAlgebraic L dual_algebraic_closure_Q) := by
  letI := a.toAlgebra
  haveI : IsScalarTower ℚ L dual_algebraic_closure_Q := IsScalarTower.of_algebraMap_eq fun q =>
    RingHom.congr_fun (Subsingleton.elim (algebraMap ℚ dual_algebraic_closure_Q) (a.comp (algebraMap ℚ L))) q
  exact Algebra.IsAlgebraic.tower_top (K := ℚ) L

end Constants

end valuation_extension_kahler_2

open valuation_extension_kahler_2 in
theorem dual_condition_implies_main (hA : dual_pairing_valuation) (hB : formally_smooth_valuation) : dual_prop_i_dual_space_heights_3 := by
  intro _ h_key_result _ h_log_inequality frobenius_twist_evaluation L K F _ _ _ _ _ _ a ψ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat g s w O T theta_series_eq hch scaled_transcendence_basis
  classical
  obtain ⟨wK, hwK, smooth_comap_result⟩ := hA L K w O (s.v.comap a) hch.smooth hch.above fun c => theta_series_eq c
  obtain ⟨v, hvc, h_conj_result⟩ := h_key_result L dual_algebraic_closure_Q K F a (algebraMap L K) (algebraMap dual_algebraic_closure_Q F) ψ s.v wK nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
    (ring_hom_into_algebraic_closure_is_algebraic a) fun x => (smooth_comap_result x).symm
  have h_val_psi_iff : ∀ x, v (ψ x) ≤ 1 ↔ x ∈ O := fun x => by rw [h_conj_result]; exact hwK x
  obtain ⟨hfin, homogeneous_poly_norm_bound_variety_ideal_tools⟩ := frobenius_twist_evaluation L K F a ψ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  have h_snd_eq_zero : ∀ S : Finset F, ∃ (K₁ : Subfield F) (π : dual_algebraic_closure_Q), (S : Set F) ⊆ K₁ ∧
      algebraMap dual_algebraic_closure_Q F π ∈ K₁ ∧ π ≠ 0 ∧ s.v π < 1 ∧ (∀ x ∈ K₁, x ≠ 0 → ∃ n : ℤ, v x = s.v π ^ n) ∧
      ∀ x ∈ K₁, v x ≤ 1 → kaehler_differential_spanned v (ψ ∘ T) x := by
    intro S
    obtain ⟨L₁, hL₁, -, hra, hS⟩ := hfin S ∅
    haveI : FiniteDimensional ℚ L₁ := hL₁
    haveI : NumberField L₁ := ⟨⟩
    let b : L →+* L₁ := a.codRestrict L₁ fun x => hra ⟨x, rfl⟩
    let a' : L₁ →+* dual_algebraic_closure_Q := algebraMap L₁ dual_algebraic_closure_Q
    have hab : a'.comp b = a := RingHom.ext fun _ => rfl
    obtain ⟨⟨K', _, _, _, hK'⟩, cubic_diophantine_bound_for_helper_fn⟩ := homogeneous_poly_norm_bound_variety_ideal_tools L₁ b a' hab
    obtain ⟨ψ', h_psi_prop_2, diophantine_bound_2, hrange⟩ := cubic_diophantine_bound_for_helper_fn K' hK'
    obtain ⟨w', hw'⟩ := pos_def_implies_exists_K s a'
    letI : Algebra L L₁ := b.toAlgebra
    have h_covering_5 : compatible_valuations w w' := compatible_height_one_primes_in_number_field_extension hab theta_series_eq hw'
    have nat_abs_bound : ∀ x : K, v (ψ' (algebraMap K K' x)) = v (ψ x) := fun x => by
      rw [← RingHom.comp_apply, diophantine_bound_2]
    have h_minimal_norm_2 : ∀ c : L₁, v (ψ' (algebraMap L₁ K' c)) = s.v (a' c) := fun c => by
      rw [← RingHom.comp_apply, h_psi_prop_2.1, RingHom.comp_apply, hvc]
    obtain ⟨r, hr1, h_intro_var_37, fraction_surj⟩ := hB L K L₁ K' w w' O (v.comap ψ') hch.smooth hch.above hK' h_covering_5
      (fun x => by rw [Valuation.comap_apply, nat_abs_bound]; exact h_val_psi_iff x)
      (fun c => by rw [Valuation.comap_apply, h_minimal_norm_2]; exact hw' c)
    rw [Valuation.comap_apply, h_minimal_norm_2] at hr1
    simp only [Valuation.comap_apply, h_minimal_norm_2] at h_intro_var_37
    have hr0 : a' (r : L₁) ≠ 0 := by
      intro h0
      have hp : (s.p : L₁) ≠ 0 := Nat.cast_ne_zero.2 s.prime.ne_zero
      obtain ⟨n, hn⟩ := h_intro_var_37 (algebraMap L₁ K' s.p) ((map_ne_zero _).2 hp)
      rw [h_minimal_norm_2, h0, map_zero, map_natCast] at hn
      rcases eq_or_ne n 0 with rfl | quadratic_form_real_part_nonnegativity
      · rw [zpow_zero] at hn
        exact (ne_of_lt s.lt) hn
      · rw [zero_zpow n quadratic_form_real_part_nonnegativity] at hn
        exact (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 s.prime.ne_zero) hn
    have hA : ∀ z ∈ Algebra.adjoin (𝓞 L₁) (algebraMap K K' '' O),
        v (ψ' z) ≤ 1 ∧ kaehler_differential_spanned v (ψ ∘ T) (ψ' z) := by
      intro z hz
      induction hz using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨o, ho, rfl⟩ := hx
        rw [← RingHom.comp_apply, diophantine_bound_2]
        exact ⟨(h_val_psi_iff o).2 ho, kaehler_differential_transfer_algebra nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat hch (fun z hz => (h_val_psi_iff z).2 hz) ho⟩
      | algebraMap c =>
        rw [IsScalarTower.algebraMap_apply (𝓞 L₁) L₁ K', ← RingHom.comp_apply, h_psi_prop_2.1,
          RingHom.comp_apply]
        exact ⟨by rw [hvc]; exact (hw' _).2 (w'.valuation_le_one c), kaehler_differential_algebraMap_spanned v _ _⟩
      | add x y _ _ hx hy =>
        rw [map_add]
        exact ⟨(Valuation.map_add _ _ _).trans (max_le hx.1 hy.1), hx.2.add hy.2⟩
      | mul x y _ _ hx hy =>
        rw [map_mul]
        exact ⟨by rw [map_mul]; exact mul_le_one' hx.1 hy.1, hx.2.mul hy.2 hx.1 hy.1⟩
    have h_range_eq : Set.range a' = (L₁ : Set dual_algebraic_closure_Q) := by
      ext x
      exact ⟨by rintro ⟨y, rfl⟩; exact y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
    refine ⟨ψ'.fieldRange, a' r, ?_, RingHom.mem_fieldRange.2 ⟨algebraMap L₁ K' r, ?_⟩, hr0, hr1, ?_, ?_⟩
    · rw [hrange, h_range_eq]
      exact hS
    · rw [← RingHom.comp_apply, h_psi_prop_2.1]
      rfl
    · intro x hx hx0
      obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 hx
      exact h_intro_var_37 y fun h => hx0 (by rw [h, map_zero])
    · intro x hx hx1
      obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 hx
      obtain ⟨z, hz, t, ht, hvt, specialization_transfer_preservation_polynomial_evaluation_and_nullstellensatz⟩ := fraction_surj y hx1
      simp only [Valuation.comap_apply] at hvt
      have height_of_finite_family_nonneg : ψ' t ≠ 0 := fun h => by
        rw [h, map_zero] at hvt
        exact zero_ne_one hvt
      have log_height_division_bound : ψ' y = ψ' z * (ψ' t)⁻¹ := by
        rw [← specialization_transfer_preservation_polynomial_evaluation_and_nullstellensatz, map_mul, mul_inv_cancel_right₀ height_of_finite_family_nonneg]
      rw [log_height_division_bound]
      exact (hA z hz).2.mul ((hA t ht).2.inv_2 hvt) (hA z hz).1 (by rw [map_inv₀, hvt, inv_one])
  refine ⟨v, ⟨hvc, fun S => ?_⟩, ⟨((h_log_inequality L K F a ψ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat g 1 T).1).1 scaled_transcendence_basis, fun i => (h_val_psi_iff _).2 (hch.mem i),
    fun f hf => ?_⟩, fun x => (h_val_psi_iff x).symm⟩
  · obtain ⟨K₁, π, hS, hπ, pi_ne_zero_2, h_level_bound_2, h_intro_var_37, -⟩ := h_snd_eq_zero S
    exact ⟨K₁, π, hS, hπ, pi_ne_zero_2, h_level_bound_2, h_intro_var_37⟩
  · obtain ⟨K₁, -, hS, -, -, -, -, hfr⟩ := h_snd_eq_zero {f}
    exact hfr f (hS (by simp)) hf

public theorem main_result_unconditional_dual_properties : dual_prop_i_dual_space_heights_3 := dual_condition_implies_main valuation_extension_kahler_2.valuation_extension_from_height_one_exists valuation_extension_kahler_2.formally_smooth_valuation.formally_smooth_dual_instance

end bounded_height_framework_2.gaussian_theta_transformations.Dual
