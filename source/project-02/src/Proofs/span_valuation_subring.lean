import Proofs.hermite_norm_curve_props

noncomputable section
namespace bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties.hermite_height_bounds
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential MeasureTheory smooth_proper_integral_curve
open scoped ENNReal NNReal TensorProduct

variable {E K : Type} [Field E] [Field K] [Algebra E K]

lemma basis_image_in_span (prime_spec_base_iff : dedekind_valuation_properties) (A : Subalgebra E K) (hA : dedekind_fraction_ring_structure A) (δ : K → K) (m : ℕ) (φ : K)
    (H : ∀ W : ValuationSubring K, (A : Set K) ⊆ W → ∃ a ∈ A, δ a ≠ 0 ∧ φ * ((δ a) ^ m)⁻¹ ∈ W) :
    φ ∈ Submodule.span A (Set.range fun a : A => δ a ^ m) := by
  have := hA.is_dedekind_domain_2
  have := hA.fraction
  set M := Submodule.span A (Set.range fun a : A => δ a ^ m) with hM
  let I : Ideal A := M.comap (LinearMap.toSpanSingleton A K φ)
  have hI : ∀ x : A, x ∈ I ↔ x • φ ∈ M := fun x => Iff.rfl
  have hw : ∀ (a : K) (ha : a ∈ A) (x : A), x • δ a ^ m ∈ M := fun a ha x =>
    M.smul_mem x (Submodule.subset_span ⟨⟨a, ha⟩, rfl⟩)
  have aeval_scaling_homogeneous_norm_and_integral_dependence : ∀ (x : A) (y : K), x • y = (x : K) * y := fun x y => rfl
  suffices h1 : (1 : A) ∈ I by simpa using (hI 1).1 h1
  by_contra kernel_nonzero
  have t_ideal_is_top : I ≠ ⊤ := fun h => kernel_nonzero (h ▸ Submodule.mem_top)
  obtain ⟨𝔪, hmax, hle⟩ := Ideal.exists_le_maximal I t_ideal_is_top
  obtain ⟨a0, ha0, h_top_condition, -⟩ := H ⊤ (fun _ _ => trivial)
  have hw0 : δ a0 ^ m ≠ 0 := pow_ne_zero _ h_top_condition
  obtain ⟨y, s, h_div_surj, hs⟩ := IsFractionRing.div_surjective (A := A) (φ * (δ a0 ^ m)⁻¹)
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero h_div_surj
  have hsK : (s : K) ≠ 0 := by
    intro h; apply hs0; exact Subtype.ext h
  have h_sym_in_implies : s ∈ I := by
    rw [hI, aeval_scaling_homogeneous_norm_and_integral_dependence]
    have : (s : K) * φ = (y : K) * δ a0 ^ m := by
      have e : algebraMap A K y / algebraMap A K s = φ * (δ a0 ^ m)⁻¹ := hs
      have e2 : (algebraMap A K y : K) = y := rfl
      have eval_one_neg_three_sum_twelve : (algebraMap A K s : K) = s := rfl
      rw [e2, eval_one_neg_three_sum_twelve] at e
      field_simp at e
      linear_combination -e
    rw [this, ← aeval_scaling_homogeneous_norm_and_integral_dependence]
    exact hw _ ha0 y
  have h_ne_top_3 : 𝔪 ≠ ⊥ := by
    intro h; rw [h] at hle; exact hs0 ((Submodule.mem_bot A).1 (hle h_sym_in_implies))
  let v : IsDedekindDomain.HeightOneSpectrum A := ⟨𝔪, hmax.isPrime, h_ne_top_3⟩
  let W := (v.valuation K).valuationSubring
  have h_w_bound_2 : (A : Set K) ⊆ W := by
    intro x hx
    show x ∈ (v.valuation K).valuationSubring
    rw [Valuation.mem_valuationSubring_iff]
    exact v.valuation_le_one ⟨x, hx⟩
  obtain ⟨a, ha, hda, hW⟩ := H W h_w_bound_2
  obtain ⟨s', s_prime_exists, h_integral_elem, subring_elem⟩ := ((prime_spec_base_iff K A.toSubring hA.is_dedekind_domain_2 hA.fraction).2.2 W h_w_bound_2).1 _ hW
  have mem_ideal : (⟨s', s_prime_exists⟩ : A) ∈ I := by
    rw [hI, aeval_scaling_homogeneous_norm_and_integral_dependence]
    have : s' * φ = (s' * (φ * (δ a ^ m)⁻¹)) * δ a ^ m := by
      field_simp
    rw [show ((⟨s', s_prime_exists⟩ : A) : K) = s' from rfl, this]
    exact hw _ ha ⟨_, subring_elem⟩
  have hmem : (⟨s', s_prime_exists⟩ : A) ∈ v.asIdeal := hle mem_ideal
  have hlt : v.valuation K s' < 1 := (v.valuation_lt_one_iff_mem ⟨s', s_prime_exists⟩).2 hmem
  have h_s_prime_mem : s' ∈ W := h_w_bound_2 s_prime_exists
  have hunit : IsUnit (⟨s', h_s_prime_mem⟩ : W) := (W.valuation_eq_one_iff ⟨s', h_s_prime_mem⟩).2 h_integral_elem
  have place_pos : s' ≠ 0 := by
    intro h; rw [h, map_zero] at h_integral_elem; exact zero_ne_one h_integral_elem
  have hinv : s'⁻¹ ∈ W := by
    obtain ⟨u, hu⟩ := hunit
    have : ((u⁻¹ : Wˣ) : W) * (⟨s', h_s_prime_mem⟩ : W) = 1 := by rw [← hu]; exact u.inv_mul
    have e : (((u⁻¹ : Wˣ) : W) : K) = s'⁻¹ := by
      have h3 : (((u⁻¹ : Wˣ) : W) : K) * s' = 1 := congrArg (fun x : W => (x : K)) this
      exact eq_inv_of_mul_eq_one_left h3
    rw [← e]; exact ((u⁻¹ : Wˣ) : W).2
  have padic_val_bound : v.valuation K s'⁻¹ ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).1 hinv
  have : v.valuation K s' * v.valuation K s'⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ place_pos, map_one]
  have h2 : v.valuation K s' * v.valuation K s'⁻¹ < 1 :=
    lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_left padic_val_bound (zero_le : 0 ≤ v.valuation K s')) hlt
  exact (ne_of_lt h2) this

lemma kaehler_differential_smul_height_kahler_differential_bounds (m : ℕ) (c : K) (ω : Ω[K⁄E]) : omega_tprod E m (c • ω) = c ^ m • omega_tprod E m ω := by
  unfold omega_tprod
  rw [(PiTensorProduct.tprod K).map_smul_univ (fun _ => c) (fun _ => ω), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

end bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties.hermite_height_bounds
