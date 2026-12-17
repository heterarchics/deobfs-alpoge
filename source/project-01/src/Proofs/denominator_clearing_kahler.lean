module
public import Proofs.kahler_differential_nonvanishing

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open NumberField

private lemma clear_denominator_algebraic_element {L K : Type} [Field L] [NumberField L]
    [Field K] [Algebra L K] {x : K} (hx : IsAlgebraic L x) :
    ∃ d : 𝓞 L, d ≠ 0 ∧ ((algebraMap L K).comp (algebraMap (𝓞 L) L)).IsIntegralElem
      (algebraMap L K (algebraMap (𝓞 L) L d) * x) := by
  let _ : Algebra (𝓞 L) K := ((algebraMap L K).comp (algebraMap (𝓞 L) L)).toAlgebra
  have : IsScalarTower (𝓞 L) L K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨⟨d, hd⟩, hint⟩ :=
    IsIntegral.exists_multiple_integral_of_isLocalization (nonZeroDivisors (𝓞 L)) x
      hx.isIntegral
  refine ⟨d, nonZeroDivisors.ne_zero hd, ?_⟩
  rw [Submonoid.smul_def, Algebra.smul_def] at hint
  exact hint

private lemma clear_denominator_adjoin {L K : Type} [Field L] [NumberField L]
    [Field K] [Algebra L K] (S : Subring K)
    (hO : ∀ d : 𝓞 L, algebraMap L K (algebraMap (𝓞 L) L d) ∈ S) {s : Set K}
    (hs : ∀ x ∈ s, ∃ d : 𝓞 L, d ≠ 0 ∧ algebraMap L K (algebraMap (𝓞 L) L d) * x ∈ S)
    {x : K} (hx : x ∈ Algebra.adjoin L s) :
    ∃ d : 𝓞 L, d ≠ 0 ∧ algebraMap L K (algebraMap (𝓞 L) L d) * x ∈ S := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap r =>
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) r
    have hq' : algebraMap (𝓞 L) L q ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hq
    refine ⟨q, nonZeroDivisors.ne_zero hq, ?_⟩
    rw [← map_mul, mul_div_cancel₀ _ hq']
    exact hO p
  | add x y _ _ hx hy =>
    obtain ⟨d₁, h₁, m₁⟩ := hx
    obtain ⟨d₂, h₂, m₂⟩ := hy
    refine ⟨d₁ * d₂, mul_ne_zero h₁ h₂, ?_⟩
    have e : algebraMap L K (algebraMap (𝓞 L) L (d₁ * d₂)) * (x + y) =
        algebraMap L K (algebraMap (𝓞 L) L d₂) * (algebraMap L K (algebraMap (𝓞 L) L d₁) * x) +
          algebraMap L K (algebraMap (𝓞 L) L d₁) *
            (algebraMap L K (algebraMap (𝓞 L) L d₂) * y) := by
      simp only [map_mul]; ring
    rw [e]
    exact add_mem (mul_mem (hO d₂) m₁) (mul_mem (hO d₁) m₂)
  | mul x y _ _ hx hy =>
    obtain ⟨d₁, h₁, m₁⟩ := hx
    obtain ⟨d₂, h₂, m₂⟩ := hy
    refine ⟨d₁ * d₂, mul_ne_zero h₁ h₂, ?_⟩
    have e : algebraMap L K (algebraMap (𝓞 L) L (d₁ * d₂)) * (x * y) =
        (algebraMap L K (algebraMap (𝓞 L) L d₁) * x) *
          (algebraMap L K (algebraMap (𝓞 L) L d₂) * y) := by
      simp only [map_mul]; ring
    rw [e]
    exact mul_mem m₁ m₂

private lemma exterior_power_kahler_scaling {g : ℕ} {L K : Type} [Field L] [Field K]
    [Algebra L K] (r : Fin g → K) (hr : ∀ k, r k ≠ 0) :
    exteriorPower.ιMulti K g (fun k => KaehlerDifferential.D L K (r k)) =
      (∏ k, r k) • exteriorPower.ιMulti K g (fun k =>
        ((Units.mk0 (r k) (hr k) : K)⁻¹) • KaehlerDifferential.D L K (Units.mk0 (r k) (hr k))) := by
  rw [← AlternatingMap.map_smul_univ]
  congr 1
  funext k
  simp only [Units.val_mk0, smul_smul, mul_inv_cancel₀ (hr k), one_smul]

theorem nonvanishing_expansion_imply_representability_instance : nonvanishing_and_expansion_imply_representability := by
  intro hθ h_deformation g
  obtain ⟨M₀, h_continuous_bound, h⟩ := h_deformation g
  refine ⟨M₀, h_continuous_bound, ?_⟩
  intro M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ m hm
  have kernel_nonzero := hθ g M hM τ hτ L i F ρ hρ
  have h_ratio_in_oval : ∀ b c, normalized_evaluation hM ρ c / normalized_evaluation hM ρ b ≠ 0 :=
    fun b c => div_ne_zero (kernel_nonzero c) (kernel_nonzero b)
  choose n a I ha group_convolution_form using h M hM hdvd τ hτ L i y hy F ρ hρ m hm
  have hsub : ∀ b, (Set.range fun c => normalized_evaluation hM ρ c / normalized_evaluation hM ρ b) ⊆
      (integral_closure_with_ratios hM ρ b : Set (intermediate_field_from_ratio hM ρ)) :=
    fun b => Set.subset_union_right.trans Subring.subset_closure
  have hint : ∀ b (d : 𝓞 L), algebraMap L (intermediate_field_from_ratio hM ρ) (algebraMap (𝓞 L) L d) ∈
      integral_closure_with_ratios hM ρ b :=
    fun b d => Subring.subset_closure (Or.inl (RingHom.isIntegralElem_map _))
  have hgen : ∀ b, ∀ x ∈ ({k | IsAlgebraic L k} ∪
      Set.range fun c => normalized_evaluation hM ρ c / normalized_evaluation hM ρ b),
      ∃ d : 𝓞 L, d ≠ 0 ∧
        algebraMap L (intermediate_field_from_ratio hM ρ) (algebraMap (𝓞 L) L d) * x ∈
          integral_closure_with_ratios hM ρ b := by
    rintro b x (hx | hx)
    · obtain ⟨d, hd, hdx⟩ := clear_denominator_algebraic_element hx
      exact ⟨d, hd, Subring.subset_closure (Or.inl hdx)⟩
    · exact ⟨1, one_ne_zero, by simpa using hsub b hx⟩
  choose d moller_character_formula hdmem using fun p : (Σ b, Fin (n b)) =>
    clear_denominator_adjoin (integral_closure_with_ratios hM ρ p.1) (hint p.1) (hgen p.1)
      (ha p.1 p.2)
  have hD : algebraMap (𝓞 L) L (∏ p, d p) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L) L)).2
      (Finset.prod_ne_zero_iff.2 fun p _ => moller_character_formula p)
  have prod_ne_zero_3 : algebraMap L (intermediate_field_from_ratio hM ρ) (algebraMap (𝓞 L) L (∏ p, d p)) ≠ 0 :=
    (map_ne_zero _).2 hD
  refine ⟨(algebraMap (𝓞 L) L (∏ p, d p))⁻¹, inv_ne_zero hD, fun b => ?_⟩
  have algebra_map_prod : ∀ j, algebraMap L (intermediate_field_from_ratio hM ρ) (algebraMap (𝓞 L) L (∏ p, d p)) *
      a b j ∈ integral_closure_with_ratios hM ρ b := by
    intro j
    rw [← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ ⟨b, j⟩), map_mul, map_mul,
      mul_comm (algebraMap L _ (algebraMap (𝓞 L) L (d ⟨b, j⟩))), mul_assoc]
    exact mul_mem (hint b _) (hdmem ⟨b, j⟩)
  refine ⟨n b, fun j => algebraMap L _ (algebraMap (𝓞 L) L (∏ p, d p)) * a b j *
      ∏ k, normalized_evaluation hM ρ (I b j k) / normalized_evaluation hM ρ b,
    fun j k => Units.mk0 _ (h_ratio_in_oval b (I b j k)),
    fun j => mul_mem (algebra_map_prod j) (prod_mem fun k _ => hsub b ⟨I b j k, rfl⟩), ?_⟩
  rw [group_convolution_form b, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [exterior_power_from_kahler_derivations, exterior_power_kahler_scaling _ (fun k => h_ratio_in_oval b (I b j k)), smul_smul,
    smul_smul]
  congr 1
  simp only [map_inv₀, ← mul_assoc, inv_mul_cancel₀ prod_ne_zero_3, one_mul]

end bounded_height_framework_2.gaussian_theta_transformations
