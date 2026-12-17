module
public import Proofs.compatible_valuation_extension
public import Proofs.height_one_spectrum_lift
public import Proofs.algebraic_element_transfer

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.height_one_spectrum_transfer
open NumberField IsDedekindDomain Module MvPolynomial
open scoped Nat

namespace height_one_spectrum_transfer_2

theorem valuation_le_one_iff_weight_nonneg {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L']
    [Algebra L L'] {w : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 L')}
    (h : compatible_valuations w w') (c : L) :
    w'.valuation L' (algebraMap L L' c) ≤ 1 ↔ w.valuation L c ≤ 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  rw [← not_lt, ← not_lt, (w'.valuation L').one_lt_val_iff ((map_ne_zero _).2 hc),
    (w.valuation L).one_lt_val_iff hc, ← map_inv₀]
  exact not_congr (h c⁻¹)

theorem compatible_valuations_transitive {L L₂ L₃ : Type} [Field L] [NumberField L] [Field L₂] [NumberField L₂]
    [Field L₃] [NumberField L₃] (f : L →+* L₂) (f' : L₂ →+* L₃) {w : HeightOneSpectrum (𝓞 L)}
    {w₂ : HeightOneSpectrum (𝓞 L₂)} {w₃ : HeightOneSpectrum (𝓞 L₃)}
    (h : @compatible_valuations L L₂ _ _ _ _ f.toAlgebra w w₂)
    (h' : @compatible_valuations L₂ L₃ _ _ _ _ f'.toAlgebra w₂ w₃) :
    @compatible_valuations L L₃ _ _ _ _ (f'.comp f).toAlgebra w w₃ :=
  fun c => (h' (f c)).trans (h c)

theorem integral_element_in_valuation_ring_compatible_valuations_height_one {K : Type} [Field K] (V : Subring K) (hV : ∀ x : K, x ∈ V ∨ x⁻¹ ∈ V)
    {S : Set K} (hS : S ⊆ V) {y : K} (hy : IsIntegral (Algebra.adjoin ℤ S) y) : y ∈ V := by
  let V' : ValuationSubring K := { V with mem_or_inv_mem' := hV }
  have hle : (Algebra.adjoin ℤ S).toSubring ≤ V'.toSubring := fun s hs =>
    Algebra.adjoin_le (S := subalgebraOfSubring V) hS hs
  obtain ⟨p, hp, hpy⟩ := hy
  have hyV : IsIntegral V' y :=
    ⟨p.map (Subring.inclusion hle), hp.map _, by rw [Polynomial.eval₂_map]; exact hpy⟩
  obtain ⟨v, ratio_le_sum_cross⟩ := IsIntegrallyClosed.isIntegral_iff.1 hyV
  exact ratio_le_sum_cross ▸ v.2

variable {g M : ℕ} (hM : 0 < M) {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
  (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F)

theorem adjoin_range_eq_top_compatible_valuations_height_one :
    IntermediateField.adjoin L (Set.range (normalized_evaluation hM ρ)) = ⊤ := by
  apply IntermediateField.lift_injective (intermediate_field_from_ratio hM ρ)
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
  rfl

theorem map_at_special_point_is_one (hρ : ρ (X (zero_cocycle hM)) ≠ 0) :
    normalized_evaluation hM ρ (zero_cocycle hM) = 1 :=
  Subtype.ext (div_self hρ)

theorem prime_power_divides_factorial_power_compatible_valuations_height_one {l δ : ℕ} (hl : l.Prime) (hδ : l ≤ δ) (g : ℕ) :
    (l ^ (2 * padicValNat l δ ! + 4)) ^ g ∣ δ ! ^ (6 * g) := by
  haveI := Fact.mk hl
  have ratio_le_sum_cross : 1 ≤ padicValNat l δ ! :=
    one_le_padicValNat_of_dvd (Nat.factorial_ne_zero δ) (Nat.dvd_factorial hl.pos hδ)
  have h₁ : (l ^ (2 * padicValNat l δ ! + 4)) ^ g ∣ l ^ (padicValNat l δ ! * (6 * g)) := by
    rw [← pow_mul]
    exact pow_dvd_pow l (by nlinarith)
  have h₂ : l ^ (padicValNat l δ ! * (6 * g)) ∣ δ ! ^ (6 * g) := by
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd pow_padicValNat_dvd _
  exact h₁.trans h₂

end height_one_spectrum_transfer_2

open height_one_spectrum_transfer_2 in
theorem main_result_from_hypothesis_height_one_spectrum_transfer (h_symplectic_invariance : algebraic_element_transfer_compatible_compatible_valuations_height_one_3) : height_one_spectrum_transfer_2 := by
  have field_ext_intro := instance_compatible_valuations_height_one
  have h_intro_15 := height_one_spectrum_factorization_compatible_valuations_height_one_2
  intro h_intro_var_62 hUp h_main_8 h_integrality_9 g M hM L _ _ F _ _ ρ δ hρ total_coeff_degree halg ⟨x, hx⟩ w
  obtain ⟨L₂, _, _, _, K₂, _, _, _, _, _, _, w₂, a, hw₂, htop, ha, hx₀, hind, hint⟩ :=
    h_intro_var_62 L (intermediate_field_from_ratio hM ρ) g (derivation_rank_kernel_structure g M) (normalized_evaluation hM ρ) (zero_cocycle hM) x w
      (adjoin_range_eq_top_compatible_valuations_height_one hM ρ) (map_at_special_point_is_one hM ρ hρ) hx
  obtain ⟨hfin, hle⟩ := total_coeff_degree L₂ K₂ a htop hind
  have : FiniteDimensional L L₂ := Module.Finite.of_restrictScalars_finite ℚ L L₂
  have hsq : (algebraMap L₂ K₂).comp (algebraMap L L₂) =
      (algebraMap (intermediate_field_from_ratio hM ρ) K₂).comp (algebraMap L (intermediate_field_from_ratio hM ρ)) := by
    rw [← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq]
  have hreg := field_ext_intro L (intermediate_field_from_ratio hM ρ) L₂ K₂ (algebraMap _ K₂) halg hsq htop
  obtain ⟨l, hl, h_log_height_9⟩ := height_one_spectrum_contains_prime w₂
  obtain ⟨r, hr0, hr, hD⟩ : ∃ r : ℕ, r ≠ 0 ∧ r ^ g ∣ δ ! ^ (6 * g) ∧ ¬descends_to_all_extensions K₂ w₂
      (fun L₃ K₃ _ _ _ _ _ w₃ => ¬∃ (u₀ : Fin g → L₃) (O : Subalgebra (𝓞 L₃) K₃),
        (∀ i, w₃.valuation L₃ (u₀ i) ≤ 1) ∧ smooth_frame_structure w₃ O fun i =>
          (algebraMap K₂ K₃ (sum_over_coefficient_times_generator hM ρ (a i.succ) / sum_over_coefficient_times_generator hM ρ (a 0)) -
            algebraMap L₃ K₃ (u₀ i)) / (r : K₃)) := by
    rcases lt_or_ge δ l with hδ | hδ
    · exact ⟨1, one_ne_zero, by simp, h_main_8 L₂ K₂ g δ l w₂ _ hl h_log_height_9 hδ hreg hind hfin hle⟩
    · exact ⟨_, pow_ne_zero _ hl.ne_zero, prime_power_divides_factorial_power_compatible_valuations_height_one hl hδ g,
        h_integrality_9 L₂ K₂ g δ l w₂ _ hl h_log_height_9 trivial hreg hind hfin hle⟩
  by_contra hgoal
  apply hD
  intro L₃ K₃ _ _ _ _ _ _ w₃ hcomp h_covering_5 hP
  obtain ⟨u₀, O, h_u0_le_u, hO⟩ := hP
  apply hgoal
  letI : Algebra L L₃ := ((algebraMap L₂ L₃).comp (algebraMap L L₂)).toAlgebra
  have hw₃ : compatible_valuations w w₃ := compatible_valuations_transitive (algebraMap L L₂) (algebraMap L₂ L₃) hw₂ h_covering_5
  obtain ⟨L₁, _, _, a₁, hL₁⟩ := h_intro_15 L L₃ w w₃ hw₃
  refine ⟨L₁, inferInstance, inferInstance, a₁, ?_⟩
  intro L' K' _ _ _ _ _ b h_ring_hom_comp_2 j hj w' hw'
  have h_j_eq_comp : j = b.comp a₁ := RingHom.ext fun t =>
    (algebraMap L' K').injective (RingHom.congr_fun (hj.trans h_ring_hom_comp_2.1) t)
  subst h_j_eq_comp
  obtain ⟨β, hβ, h_beta_w_in_lattice⟩ := hL₁ L' b w' hw'
  have : FiniteDimensional L L₃ := Module.Finite.of_restrictScalars_finite ℚ L L₃
  have hpq : (algebraMap L₃ K₃).comp (algebraMap L L₃) =
      ((algebraMap K₂ K₃).comp (algebraMap (intermediate_field_from_ratio hM ρ) K₂)).comp
        (algebraMap L (intermediate_field_from_ratio hM ρ)) := by
    ext t
    have h1 := RingHom.congr_fun hcomp.1 (algebraMap L L₂ t)
    have h2 := RingHom.congr_fun hsq t
    simp only [RingHom.comp_apply] at h1 h2 ⊢
    show algebraMap L₃ K₃ (algebraMap L₂ L₃ (algebraMap L L₂ t)) = _
    rw [← h1, h2]
  have hT₀ : ∀ e : L₂, algebraMap L₂ K₂ e ∈ (Subfield.closure (Set.range (algebraMap L₃ K₃) ∪
      Set.range ((algebraMap K₂ K₃).comp (algebraMap (intermediate_field_from_ratio hM ρ) K₂)))).comap
        (algebraMap K₂ K₃) := fun e => by
    rw [Subfield.mem_comap, ← RingHom.comp_apply, hcomp.1, RingHom.comp_apply]
    exact Subfield.subset_closure (Or.inl ⟨_, rfl⟩)
  have hgen : IntermediateField.adjoin L₂ (Set.range (algebraMap (intermediate_field_from_ratio hM ρ) K₂)) ≤
      Subfield.toIntermediateField _ hT₀ := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨θ, rfl⟩
    exact Subfield.subset_closure (Or.inr ⟨θ, rfl⟩)
  have h_forall_i_4 : Subfield.closure (Set.range (algebraMap L₃ K₃) ∪
      Set.range ((algebraMap K₂ K₃).comp (algebraMap (intermediate_field_from_ratio hM ρ) K₂))) = ⊤ := by
    rw [eq_top_iff, ← hcomp.2.2, Subfield.closure_le]
    rintro _ (⟨t, rfl⟩ | ⟨y, rfl⟩)
    · exact Subfield.subset_closure (Or.inl ⟨t, rfl⟩)
    · exact hgen (by rw [htop]; trivial)
  obtain ⟨κ, h_kappa_exists_2, h_field_prop, h_obtained_20⟩ := h_symplectic_invariance L (intermediate_field_from_ratio hM ρ) L₃ K₃ L' K' (algebraMap L₃ K₃)
    ((algebraMap K₂ K₃).comp (algebraMap _ K₂)) (b.comp a₁) (algebraMap L' K') (algebraMap _ K') β
    halg hpq h_forall_i_4 h_ring_hom_comp_2 hβ
    (by letI := β.toAlgebra; exact Module.Finite.of_restrictScalars_finite ℚ L₃ L')
  letI : Algebra L₃ L' := β.toAlgebra
  letI : Algebra K₃ K' := κ.toAlgebra
  obtain ⟨O', h_comap_bound, h_upper_bound⟩ := hUp L₃ K₃ g w₃ O _ hO L' K' w' h_obtained_20 h_beta_w_in_lattice
  have h_linear_map : ∀ j, (sum_over_coefficient_times_generator hM ρ (fun c => β (algebraMap L₂ L₃ (a j c))) : K') =
      κ (algebraMap K₂ K₃ (sum_over_coefficient_times_generator hM ρ (a j))) := by
    intro j
    simp only [sum_over_coefficient_times_generator, map_sum, map_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    · have h1 := RingHom.congr_fun h_field_prop (algebraMap L₂ L₃ (a j c))
      have h2 := RingHom.congr_fun hcomp.1 (a j c)
      simp only [RingHom.comp_apply] at h1 h2
      rw [h2, h1]
    · exact (RingHom.congr_fun h_kappa_exists_2 (normalized_evaluation hM ρ c)).symm
  have : CharZero K₃ := charZero_of_injective_algebraMap (algebraMap L₃ K₃).injective
  have hV : ∀ y : K₂, y ∈ O.toSubring.comap (algebraMap K₂ K₃) ∨
      y⁻¹ ∈ O.toSubring.comap (algebraMap K₂ K₃) := fun y => by
    simp only [Subring.mem_comap, map_inv₀]
    exact hO.smooth.1 _
  have h_surj_9 : {t | ∃ e : L₂, w₂.valuation L₂ e ≤ 1 ∧ t = algebraMap L₂ K₂ e} ∪
      Set.range (fun j : Fin g => sum_over_coefficient_times_generator hM ρ (a j.succ) / sum_over_coefficient_times_generator hM ρ (a 0)) ⊆
        O.toSubring.comap (algebraMap K₂ K₃) := by
    rintro _ (⟨e, he, rfl⟩ | ⟨i, rfl⟩)
    · show algebraMap K₂ K₃ (algebraMap L₂ K₂ e) ∈ O
      rw [← RingHom.comp_apply, hcomp.1, RingHom.comp_apply]
      exact (hO.above _).2 ((valuation_le_one_iff_weight_nonneg h_covering_5 e).2 he)
    · show algebraMap K₂ K₃ (sum_over_coefficient_times_generator hM ρ (a i.succ) / sum_over_coefficient_times_generator hM ρ (a 0)) ∈ O
      have hr' : (r : K₃) ≠ 0 := Nat.cast_ne_zero.2 hr0
      rw [show algebraMap K₂ K₃ (sum_over_coefficient_times_generator hM ρ (a i.succ) / sum_over_coefficient_times_generator hM ρ (a 0)) =
        (r : K₃) * ((algebraMap K₂ K₃ (sum_over_coefficient_times_generator hM ρ (a i.succ) / sum_over_coefficient_times_generator hM ρ (a 0)) -
          algebraMap L₃ K₃ (u₀ i)) / r) + algebraMap L₃ K₃ (u₀ i) by field_simp; ring]
      exact O.add_mem (O.mul_mem (natCast_mem O r) (hO.mem i)) ((hO.above _).2 (h_u0_le_u i))
  have val_le_one_imp_mem : ∀ c, algebraMap K₂ K₃ (algebraMap (intermediate_field_from_ratio hM ρ) K₂ (normalized_evaluation hM ρ c) /
      sum_over_coefficient_times_generator hM ρ (a 0)) ∈ O := fun c => integral_element_in_valuation_ring_compatible_valuations_height_one _ hV h_surj_9 (hint c)
  refine ⟨fun j c => β (algebraMap L₂ L₃ (a j c)), fun i => β (u₀ i), r, O', hr,
    fun j c => (valuation_le_one_iff_weight_nonneg h_beta_w_in_lattice _).2 ((valuation_le_one_iff_weight_nonneg h_covering_5 _).2 (ha j c)), ?_, ?_, ?_⟩
  · rw [h_linear_map]
    exact (map_ne_zero κ).2 ((map_ne_zero _).2 hx₀)
  · intro c
    rw [← (RingHom.congr_fun h_kappa_exists_2 (normalized_evaluation hM ρ c) :), h_linear_map]
    show κ _ / κ _ ∈ O'
    rw [← map_div₀]
    refine h_upper_bound _ ?_
    rw [RingHom.comp_apply, ← map_div₀]
    exact val_le_one_imp_mem c
  · convert h_comap_bound using 1
    funext i
    have algebra_map_eq : algebraMap L' K' (β (u₀ i)) = κ (algebraMap L₃ K₃ (u₀ i)) :=
      (RingHom.congr_fun h_field_prop (u₀ i)).symm
    simp only [Function.comp_apply, h_linear_map]
    rw [algebra_map_eq]
    show _ = κ _
    rw [map_div₀ κ, map_sub κ, map_div₀ (algebraMap K₂ K₃), map_div₀ κ, map_natCast]

public theorem main_result_public_height_one_spectrum_transfer_3 : height_one_spectrum_transfer_2 :=
  main_result_from_hypothesis_height_one_spectrum_transfer height_one_spectrum_transfer_2.algebraic_element_transfer_compatible_compatible_valuations_height_one_2

end bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.height_one_spectrum_transfer
