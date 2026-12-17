module
public import Proofs.derivation_valuation_extension

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.main_implication_framework

namespace ultrametric_data
variable {K : Type} [Field K] (σ : ultrametric_data K)

theorem val_agrees_with_phi_valuation_filtration_derivatives {g : K} (hg : g ∈ σ.z.A) : σ.z.val g = σ.z.φ ⟨g, hg⟩ := by
  simp only [valuation_data_diophantine_approximation_framework_2.val, hg, ↓reduceDIte]

theorem valuation_size_nonneg (g : K) : 0 ≤ σ.size g := σ.w.nonneg _

theorem mu_positive : 0 < σ.μ := lt_of_lt_of_le one_pos σ.one_le

theorem size_zero_x : σ.size 0 = 0 := by
  rw [size, σ.val_agrees_with_phi_valuation_filtration_derivatives σ.z.A.zero_mem]
  show σ.w (σ.z.φ 0) = 0
  rw [map_zero, map_zero]

theorem size_one_eq_one : σ.size 1 = 1 := by
  rw [size, σ.val_agrees_with_phi_valuation_filtration_derivatives σ.z.A.one_mem]
  show σ.w (σ.z.φ 1) = 1
  rw [map_one, map_one]

theorem size_mul {a b : K} (ha : a ∈ σ.z.A) (hb : b ∈ σ.z.A) : σ.size (a * b) = σ.size a * σ.size b := by
  rw [size, size, size, σ.val_agrees_with_phi_valuation_filtration_derivatives ha, σ.val_agrees_with_phi_valuation_filtration_derivatives hb, σ.val_agrees_with_phi_valuation_filtration_derivatives (σ.z.A.mul_mem ha hb), ← map_mul σ.w,
    ← map_mul σ.z.φ]
  rfl

theorem size_add_le {a b : K} (ha : a ∈ σ.z.A) (hb : b ∈ σ.z.A) :
    σ.size (a + b) ≤ σ.μ * max (σ.size a) (σ.size b) := by
  have h : σ.z.val (a + b) = σ.z.val a + σ.z.val b := by
    rw [σ.val_agrees_with_phi_valuation_filtration_derivatives ha, σ.val_agrees_with_phi_valuation_filtration_derivatives hb, σ.val_agrees_with_phi_valuation_filtration_derivatives (σ.z.A.add_mem ha hb), ← map_add]
    rfl
  rw [size, h]
  exact σ.add_le _ _

theorem size_neg {a : K} (ha : a ∈ σ.z.A) : σ.size (-a) = σ.size a := by
  have h : σ.z.val (-a) = -σ.z.val a := by
    rw [σ.val_agrees_with_phi_valuation_filtration_derivatives ha, σ.val_agrees_with_phi_valuation_filtration_derivatives (σ.z.A.neg_mem ha), ← map_neg]
    rfl
  rw [size, size, h, AbsoluteValue.map_neg]

theorem size_inv {g : K} (hg : g ≠ 0) (h₁ : g ∈ σ.z.A) (h₂ : g⁻¹ ∈ σ.z.A) :
    σ.size g * σ.size g⁻¹ = 1 := by
  rw [← σ.size_mul h₁ h₂, mul_inv_cancel₀ hg, σ.size_one_eq_one]

end ultrametric_data

section Limit
variable {K ι : Type} [Field K] (U : Ultrafilter ι) (σ : ι → ultrametric_data K) (hA : ∀ g, ∀ᶠ i in U, g ∈ (σ i).z.A)

def bounded_size_subring : Subring K where
  carrier := {g | ∃ n : ℕ, ∀ᶠ i in U, (σ i).size g ≤ (σ i).μ ^ n}
  zero_mem' := ⟨0, Filter.Eventually.of_forall fun i => by rw [(σ i).size_zero_x, pow_zero]; exact zero_le_one⟩
  one_mem' := ⟨0, Filter.Eventually.of_forall fun i => by rw [(σ i).size_one_eq_one, pow_zero]⟩
  mul_mem' := by
    rintro a b ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    filter_upwards [hn, hm, hA a, hA b] with i h₁ h₂ ha hb
    rw [(σ i).size_mul ha hb, pow_add]
    exact mul_le_mul h₁ h₂ ((σ i).valuation_size_nonneg _) (pow_nonneg (σ i).mu_positive.le _)
  add_mem' := by
    rintro a b ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨max n m + 1, ?_⟩
    filter_upwards [hn, hm, hA a, hA b] with i h₁ h₂ ha hb
    have hμ := (σ i).one_le
    calc (σ i).size (a + b) ≤ (σ i).μ * max ((σ i).size a) ((σ i).size b) := (σ i).size_add_le ha hb
      _ ≤ (σ i).μ * (σ i).μ ^ max n m :=
        mul_le_mul_of_nonneg_left (max_le (h₁.trans (pow_le_pow_right₀ hμ (le_max_left n m)))
          (h₂.trans (pow_le_pow_right₀ hμ (le_max_right n m)))) (σ i).mu_positive.le
      _ = (σ i).μ ^ (max n m + 1) := by rw [pow_succ, mul_comm]
  neg_mem' := by
    rintro a ⟨n, hn⟩
    exact ⟨n, by filter_upwards [hn, hA a] with i h ha; rwa [(σ i).size_neg ha]⟩

theorem mem_bounded_size_subring_iff {g : K} :
    g ∈ bounded_size_subring U σ hA ↔ ∃ n : ℕ, ∀ᶠ i in U, (σ i).size g ≤ (σ i).μ ^ n := Iff.rfl

theorem either_g_or_inv_g_bounded (g : K) : g ∈ bounded_size_subring U σ hA ∨ g⁻¹ ∈ bounded_size_subring U σ hA := by
  rcases eq_or_ne g 0 with rfl | hg
  · exact Or.inl (bounded_size_subring U σ hA).zero_mem
  by_cases h : ∀ᶠ i in U, (σ i).size g ≤ 1
  · exact Or.inl ((mem_bounded_size_subring_iff U σ hA).2 ⟨0, by simpa only [pow_zero] using h⟩)
  · refine Or.inr ((mem_bounded_size_subring_iff U σ hA).2 ⟨0, ?_⟩)
    filter_upwards [U.eventually_not.2 h, hA g, hA g⁻¹] with i hi h₁ h₂
    have h₃ := (σ i).size_inv hg h₁ h₂
    have h₄ := (σ i).valuation_size_nonneg g⁻¹
    rw [pow_zero]
    rw [not_le] at hi
    nlinarith

def bounded_size_valuation_subring : ValuationSubring K :=
  ValuationSubring.ofSubring (bounded_size_subring U σ hA) (either_g_or_inv_g_bounded U σ hA)

theorem mem_bounded_size_valuation_subring_iff {g : K} :
    g ∈ bounded_size_valuation_subring U σ hA ↔ ∃ n : ℕ, ∀ᶠ i in U, (σ i).size g ≤ (σ i).μ ^ n :=
  ValuationSubring.mem_ofSubring _ _ _

theorem inv_not_in_bounded_size_iff {g : K} (hg : g ≠ 0) :
    g⁻¹ ∉ bounded_size_valuation_subring U σ hA ↔ ∀ n : ℕ, ∀ᶠ i in U, (σ i).μ ^ n * (σ i).size g < 1 := by
  rw [mem_bounded_size_valuation_subring_iff, not_exists]
  refine forall_congr' fun n => ?_
  rw [← Ultrafilter.eventually_not]
  refine Filter.eventually_congr ?_
  filter_upwards [hA g, hA g⁻¹] with i h₁ h₂
  have h := (σ i).size_inv hg h₁ h₂
  have hs : 0 < (σ i).size g := by
    rcases ((σ i).valuation_size_nonneg g).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', zero_mul] at h
      exact absurd h zero_ne_one
  rw [not_le, eq_inv_of_mul_eq_one_right h, ← one_div, lt_div_iff₀ hs]

end Limit

theorem valuation_lt_one_iff_inv_not_mem_derivation_valuation_extension {L : Type} [Field L] (O : ValuationSubring L) {x : L} (hx : x ≠ 0) :
    O.valuation x < 1 ↔ x⁻¹ ∉ O := by
  rw [← not_le, Valuation.one_le_val_iff _ hx, ValuationSubring.valuation_le_one_iff]

theorem exists_extension_to_algebraic_closure {K : Type} [Field K] (h_valuation_subring_2 : ValuationSubring K) :
    ∃ O : ValuationSubring (AlgebraicClosure K), ∀ g : K, algebraMap K _ g ∈ O ↔ g ∈ h_valuation_subring_2 := by
  set f := algebraMap K (AlgebraicClosure K)
  obtain ⟨O, hO⟩ := (h_valuation_subring_2.toLocalSubring.map f).exists_le_valuationSubring
  obtain ⟨hle, hloc⟩ := LocalSubring.le_def.1 hO
  refine ⟨O, fun g => ⟨fun hg => ?_, fun hg => hle (Subring.mem_map.2 ⟨g, hg, rfl⟩)⟩⟩
  by_contra hg₀
  have kernel_nonzero : g ≠ 0 := by
    rintro rfl
    exact hg₀ h_valuation_subring_2.zero_mem
  have hinv : g⁻¹ ∈ h_valuation_subring_2 := (h_valuation_subring_2.mem_or_inv_mem g).resolve_left hg₀
  let x : (h_valuation_subring_2.toLocalSubring.map f).toSubring := ⟨f g⁻¹, Subring.mem_map.2 ⟨g⁻¹, hinv, rfl⟩⟩
  have hu : IsUnit (Subring.inclusion hle x) := by
    refine IsUnit.of_mul_eq_one ⟨f g, hg⟩ (Subtype.ext ?_)
    show f g⁻¹ * f g = 1
    rw [← map_mul, inv_mul_cancel₀ kernel_nonzero, map_one]
  obtain ⟨y, hy⟩ := (IsUnit.of_map (Subring.inclusion hle) x hu).exists_right_inv
  have h₁ : f g⁻¹ * (y : AlgebraicClosure K) = 1 := congrArg Subtype.val hy
  have h₂ : (y : AlgebraicClosure K) = f g := by
    rw [eq_inv_of_mul_eq_one_right h₁, map_inv₀, inv_inv]
  obtain ⟨z, hz, h_z_pow_mem⟩ := Subring.mem_map.1 y.2
  rw [h₂] at h_z_pow_mem
  exact hg₀ (f.injective h_z_pow_mem ▸ hz)

theorem ultrafilter_valuation_subring_existence_derivation_valuation_extension_3 : ultrafilter_valuation_subring_existence_derivation_valuation_extension_2 := by
  intro K hK ι U σ hA
  obtain ⟨O, hO⟩ := exists_extension_to_algebraic_closure (bounded_size_valuation_subring U σ hA)
  refine ⟨O, fun g => ⟨(hO g).trans (mem_bounded_size_valuation_subring_iff U σ hA), ?_⟩⟩
  rcases eq_or_ne g 0 with rfl | hg
  · rw [map_zero, map_zero]
    exact iff_of_true zero_lt_one fun n =>
      Filter.Eventually.of_forall fun i => by rw [(σ i).size_zero_x, mul_zero]; exact zero_lt_one
  · rw [valuation_lt_one_iff_inv_not_mem_derivation_valuation_extension O ((map_ne_zero _).2 hg), ← map_inv₀, hO]
    exact inv_not_in_bounded_size_iff U σ hA hg

end bounded_height_framework.V.main_implication_framework
