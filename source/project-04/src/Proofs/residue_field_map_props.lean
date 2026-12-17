module
public import Proofs.torsion_division_polynomial
public import Proofs.weierstrass_p_symmetry
public import Proofs.lagrange_interpolation_degree
public import Proofs.polynomial_identity_finite_set
public import Proofs.valuation_discriminant_nonzero
import Proofs.weierstrass_p_differential
import Proofs.weierstrass_p_discriminant
import Proofs.lattice_coset_index

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

section short_element_data

variable {K : Type*} [Field K] (v : Valuation K ℝ≥0)

private noncomputable def project_2 (x : K) : IsLocalRing.ResidueField v.valuationSubring :=
  if h : x ∈ v.valuationSubring then IsLocalRing.residue _ ⟨x, h⟩ else 0

private lemma residue_field_map_agrees_on_subring {x : K} (h : x ∈ v.valuationSubring) :
    project_2 v x = IsLocalRing.residue _ ⟨x, h⟩ := by
  simp only [project_2, h, ↓reduceDIte]

private lemma residue_field_map_additive {x y : K} (hx : x ∈ v.valuationSubring) (hy : y ∈ v.valuationSubring) :
    project_2 v (x + y) = project_2 v x + project_2 v y := by
  rw [residue_field_map_agrees_on_subring v (add_mem hx hy), residue_field_map_agrees_on_subring v hx, residue_field_map_agrees_on_subring v hy, ← map_add]; rfl

private lemma residue_field_map_subtractive {x y : K} (hx : x ∈ v.valuationSubring) (hy : y ∈ v.valuationSubring) :
    project_2 v (x - y) = project_2 v x - project_2 v y := by
  rw [residue_field_map_agrees_on_subring v (sub_mem hx hy), residue_field_map_agrees_on_subring v hx, residue_field_map_agrees_on_subring v hy, ← map_sub]; rfl

private lemma residue_field_map_multiplicative {x y : K} (hx : x ∈ v.valuationSubring) (hy : y ∈ v.valuationSubring) :
    project_2 v (x * y) = project_2 v x * project_2 v y := by
  rw [residue_field_map_agrees_on_subring v (mul_mem hx hy), residue_field_map_agrees_on_subring v hx, residue_field_map_agrees_on_subring v hy, ← map_mul]; rfl

private lemma residue_field_map_pow {x : K} (hx : x ∈ v.valuationSubring) (n : ℕ) :
    project_2 v (x ^ n) = project_2 v x ^ n := by
  rw [residue_field_map_agrees_on_subring v (pow_mem hx n), residue_field_map_agrees_on_subring v hx, ← map_pow]; rfl

private lemma residue_field_map_one : project_2 v (1 : K) = 1 := by
  rw [residue_field_map_agrees_on_subring v (one_mem _), ← map_one (IsLocalRing.residue v.valuationSubring)]; rfl

private lemma residue_field_map_finset_sum {ι : Type*} (s : Finset ι) (f : ι → K)
    (hf : ∀ t ∈ s, f t ∈ v.valuationSubring) : project_2 v (∑ t ∈ s, f t) = ∑ t ∈ s, project_2 v (f t) := by
  rw [residue_field_map_agrees_on_subring v (sum_mem hf)]
  have : (⟨∑ t ∈ s, f t, sum_mem hf⟩ : v.valuationSubring) =
      ∑ t ∈ s.attach, ⟨f t, hf t t.2⟩ := Subtype.ext (by simp [Finset.sum_attach s f])
  rw [this, map_sum, ← Finset.sum_attach s (fun t ↦ project_2 v (f t))]
  exact Finset.sum_congr rfl fun t _ ↦ (residue_field_map_agrees_on_subring v (hf t t.2)).symm

private lemma unit_iff_val_eq_one_j_invariant_torsion {x : K} (h : v x = 1) :
    IsUnit (⟨x, (v.mem_valuationSubring_iff x).2 h.le⟩ : v.valuationSubring) := by
  have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at h
  exact (Units.mkOfMulEqOne _ ⟨x⁻¹, (v.mem_valuationSubring_iff _).2 (by simp [h])⟩
    (Subtype.ext (mul_inv_cancel₀ hx0))).isUnit

private lemma residue_ne_zero_of_val_eq_one {x : K} (h : v x = 1) : project_2 v x ≠ 0 := by
  rw [residue_field_map_agrees_on_subring v ((v.mem_valuationSubring_iff x).2 h.le)]
  exact (IsLocalRing.residue_ne_zero_iff_isUnit _).2 (unit_iff_val_eq_one_j_invariant_torsion v h)

private lemma residue_eq_zero_of_val_lt_one {x : K} (h : v x < 1) : project_2 v x = 0 := by
  rw [residue_field_map_agrees_on_subring v ((v.mem_valuationSubring_iff x).2 h.le)]
  by_contra kernel_nonzero
  obtain ⟨u, hu⟩ := ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 kernel_nonzero).exists_right_inv
  have h1 : v x * v (u : K) = 1 := by
    simpa using congrArg (fun y : v.valuationSubring ↦ v (y : K)) hu
  have hu1 : v (u : K) ≤ 1 := u.2
  exact absurd h1 ((mul_le_of_le_one_right zero_le hu1).trans_lt h).ne

private lemma residue_div_mul {x y : K} (hx : x ∈ v.valuationSubring) (hy : v y = 1) :
    project_2 v (x / y) = project_2 v x / project_2 v y := by
  have hy0 : y ≠ 0 := fun h0 ↦ by simp [h0] at hy
  have hxy : x / y ∈ v.valuationSubring := by
    rw [Valuation.mem_valuationSubring_iff, map_div₀, hy, div_one]; exact hx
  rw [eq_div_iff (residue_ne_zero_of_val_eq_one v hy), ← residue_field_map_multiplicative v hxy ((v.mem_valuationSubring_iff y).2 hy.le),
    div_mul_cancel₀ x hy0]

private lemma div_valuation_subring {x y : K} (hx : x ∈ v.valuationSubring) (hy : v y = 1) :
    x / y ∈ v.valuationSubring := by
  rw [Valuation.mem_valuationSubring_iff, map_div₀, hy, div_one]; exact hx

private lemma residue_of_combination {ι : Type*} (a c d : ι → K) (s : Finset ι) (x : K)
    (ha : ∀ t ∈ s, a t ∈ v.valuationSubring) (hc : ∀ t ∈ s, c t ∈ v.valuationSubring)
    (hd : ∀ t ∈ s, d t ∈ v.valuationSubring) (hx : x ∈ v.valuationSubring)
    (hxa : ∀ t ∈ s, v (x - a t) = 1) :
    partial_fraction_sum_j_invariant_torsion a c d s x ∈ v.valuationSubring ∧
      project_2 v (partial_fraction_sum_j_invariant_torsion a c d s x) = partial_fraction_sum_j_invariant_torsion (fun t ↦ project_2 v (a t)) (fun t ↦ project_2 v (c t))
        (fun t ↦ project_2 v (d t)) s (project_2 v x) := by
  have hT : ∀ t ∈ s, c t / (x - a t) ^ 2 + d t / (x - a t) ∈ v.valuationSubring ∧
      project_2 v (c t / (x - a t) ^ 2 + d t / (x - a t)) =
        project_2 v (c t) / (project_2 v x - project_2 v (a t)) ^ 2 + project_2 v (d t) / (project_2 v x - project_2 v (a t)) := by
    intro t ht
    have h1 := hxa t ht
    have h2 : v ((x - a t) ^ 2) = 1 := by rw [map_pow, h1, one_pow]
    have m1 := div_valuation_subring v (hc t ht) h2
    have double_poly_map := div_valuation_subring v (hd t ht) h1
    refine ⟨add_mem m1 double_poly_map, ?_⟩
    rw [residue_field_map_additive v m1 double_poly_map, residue_div_mul v (hc t ht) h2, residue_div_mul v (hd t ht) h1,
      residue_field_map_pow v (sub_mem hx (ha t ht)), residue_field_map_subtractive v hx (ha t ht)]
  have hS := sum_mem fun t ht ↦ (hT t ht).1
  simp only [partial_fraction_sum_j_invariant_torsion]
  refine ⟨add_mem hx hS, ?_⟩
  rw [residue_field_map_additive v hx hS, residue_field_map_finset_sum v s _ fun t ht ↦ (hT t ht).1]
  exact congrArg _ (Finset.sum_congr rfl fun t ht ↦ (hT t ht).2)

end short_element_data

private noncomputable def toK (K : Subfield ℂ) (w : ℂ) : K := if h : w ∈ K then ⟨w, h⟩ else 0

private lemma nat_cast_toK_eq {K : Subfield ℂ} (n : ℕ) [n.AtLeastTwo] :
    ((no_index (OfNat.ofNat n) : K) : ℂ) = OfNat.ofNat n := rfl

private lemma toK_of_mem {K : Subfield ℂ} {w : ℂ} (h : w ∈ K) : toK K w = ⟨w, h⟩ := by
  simp [toK, h]

private lemma toK_coe_eq {K : Subfield ℂ} {w : ℂ} (h : w ∈ K) : (toK K w : ℂ) = w := by
  simp [toK, h]

private lemma combination_coe_complex {K : Subfield ℂ} (a c d : ℂ → K) (s : Finset ℂ) (x : K) :
    ((partial_fraction_sum_j_invariant_torsion a c d s x : K) : ℂ) = partial_fraction_sum_j_invariant_torsion (fun t ↦ (a t : ℂ)) (fun t ↦ (c t : ℂ))
      (fun t ↦ (d t : ℂ)) s x := by
  simp [partial_fraction_sum_j_invariant_torsion]

private lemma combination_congr {ι k : Type*} [Field k] {a c d a' c' d' : ι → k} {s : Finset ι} (x : k)
    (h : ∀ t ∈ s, a t = a' t ∧ c t = c' t ∧ d t = d' t) :
    partial_fraction_sum_j_invariant_torsion a c d s x = partial_fraction_sum_j_invariant_torsion a' c' d' s x := by
  simp only [partial_fraction_sum_j_invariant_torsion]
  refine congrArg _ (Finset.sum_congr rfl fun t ht ↦ ?_)
  obtain ⟨h1, h2, h3⟩ := h t ht
  rw [h1, h2, h3]

private lemma weierstrassP_periodic_j_invariant_torsion (M : PeriodPair) {t u : ℂ}
    (h : t - u ∈ M.lattice ∨ t + u ∈ M.lattice) : M.weierstrassP t = M.weierstrassP u := by
  rcases h with h | h
  · have e : M.weierstrassP (u + (t - u)) = M.weierstrassP u := M.weierstrassP_add_coe u ⟨t - u, h⟩
    rwa [add_sub_cancel] at e
  · have e : M.weierstrassP (-u + (t + u)) = M.weierstrassP (-u) :=
      M.weierstrassP_add_coe (-u) ⟨t + u, h⟩
    rwa [show -u + (t + u) = t by ring, M.weierstrassP_neg] at e


private structure valuation_conditions_j_invariant_torsion (M : PeriodPair) (K : Subfield ℂ) (v : Valuation K ℝ≥0) (m : ℕ) :
    Prop where
  h2 : v 2 = 1
  h3 : v 3 = 1
  hg₂ : M.g₂ ∈ K
  hg₃ : M.g₃ ∈ K
  hv₂ : v ⟨M.g₂, hg₂⟩ ≤ 1
  v_le_one : v ⟨M.g₃, hg₃⟩ ≤ 1
  hΔ : weierstrass_discriminant_valuation_height_bounds_5 M = 1
  hm0 : 0 < m
  hm : v (m : K) = 1
  hK : ∀ z, (m : ℂ) * z ∈ M.lattice → z ∉ M.lattice →
    M.weierstrassP z ∈ K ∧ M.derivWeierstrassP z ∈ K

private noncomputable def weierstrassP_toK (M : PeriodPair) (K : Subfield ℂ) (t : ℂ) : K :=
  toK K (M.weierstrassP t)

private noncomputable def weierstrass_rhs_toK (M : PeriodPair) (K : Subfield ℂ) (t : ℂ) : K :=
  (4 * weierstrassP_toK M K t ^ 3 - toK K M.g₂ * weierstrassP_toK M K t - toK K M.g₃) / 2

private noncomputable def weierstrass_p_transformed (M : PeriodPair) (K : Subfield ℂ) (t : ℂ) : K :=
  (12 * weierstrassP_toK M K t ^ 2 - toK K M.g₂) / 4

section Torsion

variable {M : PeriodPair} {K : Subfield ℂ} {v : Valuation K ℝ≥0} {m : ℕ}

private lemma wp_eq_weierstrass_p (H : valuation_conditions_j_invariant_torsion M K v m) {t : ℂ} (htm : (m : ℂ) * t ∈ M.lattice)
    (ht : t ∉ M.lattice) : (weierstrassP_toK M K t : ℂ) = M.weierstrassP t :=
  toK_coe_eq (H.hK t htm ht).1

private lemma wp_in_valuation_subring (H : valuation_conditions_j_invariant_torsion M K v m) {t : ℂ} (htm : (m : ℂ) * t ∈ M.lattice)
    (ht : t ∉ M.lattice) : weierstrassP_toK M K t ∈ v.valuationSubring :=
  division_polynomial_valuation_bound_j_invariant_torsion M K v H.h2 H.hg₂ H.hg₃ H.hv₂ H.v_le_one H.hm H.hK
    (a := ⟨t, htm⟩) ht

private lemma wp_difference_valuation_one (H : valuation_conditions_j_invariant_torsion M K v m) {t u : ℂ} (htm : (m : ℂ) * t ∈ M.lattice)
    (ht : t ∉ M.lattice) (hum : (m : ℂ) * u ∈ M.lattice) (hu : u ∉ M.lattice)
    (h₁ : t - u ∉ M.lattice) (h₂ : t + u ∉ M.lattice) : v (weierstrassP_toK M K t - weierstrassP_toK M K u) = 1 :=
  division_polynomial_difference_valuation M K v H.h2 H.hg₂ H.hg₃ H.hv₂ H.v_le_one H.hΔ H.hm H.hK
    (a := ⟨t, htm⟩) (b := ⟨u, hum⟩) ht hu h₁ h₂

private lemma wp_congruent_mod_lattice (M : PeriodPair) (K : Subfield ℂ) {t u : ℂ}
    (h : t - u ∈ M.lattice ∨ t + u ∈ M.lattice) : weierstrassP_toK M K t = weierstrassP_toK M K u := by
  simp only [weierstrassP_toK, weierstrassP_periodic_j_invariant_torsion M h]

private lemma wp_valuation_eq_iff_lattice (H : valuation_conditions_j_invariant_torsion M K v m) {t u : ℂ} (htm : (m : ℂ) * t ∈ M.lattice)
    (ht : t ∉ M.lattice) (hum : (m : ℂ) * u ∈ M.lattice) (hu : u ∉ M.lattice) :
    project_2 v (weierstrassP_toK M K t) = project_2 v (weierstrassP_toK M K u) ↔ t - u ∈ M.lattice ∨ t + u ∈ M.lattice := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [wp_congruent_mod_lattice M K h]⟩
  by_contra hn
  push Not at hn
  apply residue_ne_zero_of_val_eq_one v (wp_difference_valuation_one H htm ht hum hu hn.1 hn.2)
  rw [residue_field_map_subtractive v (wp_in_valuation_subring H htm ht) (wp_in_valuation_subring H hum hu), h, sub_self]

private lemma g2_in_valuation_subring (H : valuation_conditions_j_invariant_torsion M K v m) : toK K M.g₂ ∈ v.valuationSubring := by
  rw [toK_of_mem H.hg₂]; exact H.hv₂

private lemma g3_in_valuation_subring (H : valuation_conditions_j_invariant_torsion M K v m) : toK K M.g₃ ∈ v.valuationSubring := by
  rw [toK_of_mem H.hg₃]; exact H.v_le_one

private lemma valuation_of_four (H : valuation_conditions_j_invariant_torsion M K v m) : v (4 : K) = 1 := by
  rw [show (4 : K) = 2 * 2 by norm_num, map_mul, H.h2, one_mul]

private lemma wp_derivative_in_valuation_subring (H : valuation_conditions_j_invariant_torsion M K v m) {t : ℂ} (htm : (m : ℂ) * t ∈ M.lattice)
    (ht : t ∉ M.lattice) : weierstrass_rhs_toK M K t ∈ v.valuationSubring := by
  have hx := wp_in_valuation_subring H htm ht
  refine div_valuation_subring v (sub_mem (sub_mem (mul_mem (ofNat_mem _ 4) (pow_mem hx 3))
    (mul_mem (g2_in_valuation_subring H) hx)) (g3_in_valuation_subring H)) H.h2

private lemma wp_transformed_in_valuation_subring (H : valuation_conditions_j_invariant_torsion M K v m) {t : ℂ} (htm : (m : ℂ) * t ∈ M.lattice)
    (ht : t ∉ M.lattice) : weierstrass_p_transformed M K t ∈ v.valuationSubring := by
  have hx := wp_in_valuation_subring H htm ht
  exact div_valuation_subring v (sub_mem (mul_mem (ofNat_mem _ 12) (pow_mem hx 2)) (g2_in_valuation_subring H))
    (valuation_of_four H)

private lemma wp_or_wp_transformed_nonzero_valuation (H : valuation_conditions_j_invariant_torsion M K v m) {t : ℂ} (htm : (m : ℂ) * t ∈ M.lattice)
    (ht : t ∉ M.lattice) : project_2 v (weierstrass_rhs_toK M K t) ≠ 0 ∨ project_2 v (weierstrass_p_transformed M K t) ≠ 0 := by
  by_cases h2t : 2 * t ∈ M.lattice
  · right
    apply residue_ne_zero_of_val_eq_one v
    have h := division_polynomial_half_lattice_valuation M K v H.h2 H.hg₂ H.hg₃ H.hv₂ H.v_le_one H.hΔ H.hK
      (a := ⟨t, htm⟩) ht h2t
    rw [weierstrass_p_transformed, map_div₀, valuation_of_four H, div_one, toK_of_mem H.hg₂]
    exact h
  · left
    apply residue_ne_zero_of_val_eq_one v
    have hY := division_polynomial_double_valuation M K v H.h2 H.hg₂ H.hg₃ H.hv₂ H.v_le_one H.hΔ H.hm
      H.hK (a := ⟨t, htm⟩) ht h2t
    have h_continuous_ext : (deriv_weierstrass_p_into_subfield M K m ⟨t, htm⟩ : ℂ) = M.derivWeierstrassP t := by
      simp [deriv_weierstrass_p_into_subfield, (H.hK t htm ht).2]
    have hnum : 4 * weierstrassP_toK M K t ^ 3 - toK K M.g₂ * weierstrassP_toK M K t - toK K M.g₃ =
        deriv_weierstrass_p_into_subfield M K m ⟨t, htm⟩ ^ 2 := by
      apply Subtype.ext
      push_cast
      rw [h_continuous_ext, wp_eq_weierstrass_p H htm ht, toK_coe_eq H.hg₂, toK_coe_eq H.hg₃, M.derivWeierstrassP_sq t ht]
      rfl
    rw [weierstrass_rhs_toK, map_div₀, H.h2, div_one, hnum, map_pow, hY, one_pow]

end Torsion

section section_start_17

variable {M : PeriodPair} {K : Subfield ℂ} {v : Valuation K ℝ≥0} {m : ℕ} {Λ : PeriodPair}
  {s : Finset ℂ}

private lemma finset_element_lattice_condition (hs : lattice_coset_representatives M Λ s) (hms : s.card + 1 ∣ m) {t : ℂ}
    (ht : t ∈ s) : (m : ℂ) * t ∈ M.lattice ∧ t ∉ M.lattice := by
  refine ⟨?_, (hs.2.1 t ht).2⟩
  obtain ⟨q, hq⟩ := hms
  have h := M.lattice.smul_mem (q : ℤ) (lattice_index_multiplication_holds M Λ s hs t (hs.2.1 t ht).1)
  rw [zsmul_eq_mul] at h
  convert h using 1
  rw [hq]
  push_cast
  ring

private noncomputable def g2_shifted_sum (M : PeriodPair) (K : Subfield ℂ) (s : Finset ℂ) : K :=
  toK K M.g₂ + ∑ t ∈ s, (60 * weierstrassP_toK M K t ^ 2 - 5 * toK K M.g₂)

private noncomputable def g3_shifted_sum (M : PeriodPair) (K : Subfield ℂ) (s : Finset ℂ) : K :=
  toK K M.g₃ + ∑ t ∈ s, (140 * weierstrassP_toK M K t ^ 3 - 21 * toK K M.g₂ * weierstrassP_toK M K t - 14 * toK K M.g₃)

private lemma g2_shifted_sum_eq_lattice_g2 (H : valuation_conditions_j_invariant_torsion M K v m) (hs : lattice_coset_representatives M Λ s) (hms : s.card + 1 ∣ m) :
    (g2_shifted_sum M K s : ℂ) = Λ.g₂ := by
  rw [g2_shift_formula hs, g2_shifted_sum]
  push_cast
  rw [toK_coe_eq H.hg₂]
  refine congrArg _ (Finset.sum_congr rfl fun t ht ↦ ?_)
  obtain ⟨htm, ht'⟩ := finset_element_lattice_condition hs hms ht
  rw [wp_eq_weierstrass_p H htm ht']
  rfl

private lemma sum_equals_g3 (H : valuation_conditions_j_invariant_torsion M K v m) (hs : lattice_coset_representatives M Λ s)
    (hms : s.card + 1 ∣ m) : (g3_shifted_sum M K s : ℂ) = Λ.g₃ := by
  rw [g3_shift_formula hs, g3_shifted_sum]
  push_cast
  rw [toK_coe_eq H.hg₃]
  refine congrArg _ (Finset.sum_congr rfl fun t ht ↦ ?_)
  obtain ⟨htm, ht'⟩ := finset_element_lattice_condition hs hms ht
  rw [wp_eq_weierstrass_p H htm ht', toK_coe_eq H.hg₂]
  rfl

private lemma sum_in_valuation_subring (H : valuation_conditions_j_invariant_torsion M K v m) (hs : lattice_coset_representatives M Λ s) (hms : s.card + 1 ∣ m) :
    g2_shifted_sum M K s ∈ v.valuationSubring := by
  refine add_mem (g2_in_valuation_subring H) (sum_mem fun t ht ↦ ?_)
  obtain ⟨htm, ht'⟩ := finset_element_lattice_condition hs hms ht
  exact sub_mem (mul_mem (ofNat_mem _ 60) (pow_mem (wp_in_valuation_subring H htm ht') 2))
    (mul_mem (ofNat_mem _ 5) (g2_in_valuation_subring H))

private lemma in_valuation_subring (H : valuation_conditions_j_invariant_torsion M K v m) (hs : lattice_coset_representatives M Λ s)
    (hms : s.card + 1 ∣ m) : g3_shifted_sum M K s ∈ v.valuationSubring := by
  refine add_mem (g3_in_valuation_subring H) (sum_mem fun t ht ↦ ?_)
  obtain ⟨htm, ht'⟩ := finset_element_lattice_condition hs hms ht
  have hx := wp_in_valuation_subring H htm ht'
  exact sub_mem (sub_mem (mul_mem (ofNat_mem _ 140) (pow_mem hx 3))
    (mul_mem (mul_mem (ofNat_mem _ 21) (g2_in_valuation_subring H)) hx)) (mul_mem (ofNat_mem _ 14) (g3_in_valuation_subring H))

private noncomputable def def_weierstrass_ratio (M : PeriodPair) (K : Subfield ℂ) (s : Finset ℂ) (z : ℂ) : K :=
  partial_fraction_sum_j_invariant_torsion (weierstrassP_toK M K) (weierstrass_rhs_toK M K) (weierstrass_p_transformed M K) s (weierstrassP_toK M K z)

private lemma valuation_of_difference_eq_one (H : valuation_conditions_j_invariant_torsion M K v m) (hs : lattice_coset_representatives M Λ s)
    (hms : s.card + 1 ∣ m) {z : ℂ} (obtain_decomp : (m : ℂ) * z ∈ M.lattice) (hz : z ∉ Λ.lattice) {t : ℂ}
    (ht : t ∈ s) : v (weierstrassP_toK M K z - weierstrassP_toK M K t) = 1 := by
  obtain ⟨htm, ht'⟩ := finset_element_lattice_condition hs hms ht
  have h_has_good_limit_3 := (hs.2.1 t ht).1
  exact wp_difference_valuation_one H obtain_decomp (fun h ↦ hz (hs.1 h)) htm ht'
    (fun h ↦ hz (by simpa using add_mem (hs.1 h) h_has_good_limit_3))
    (fun h ↦ hz (by simpa using sub_mem (hs.1 h) h_has_good_limit_3))

private lemma def_equals_weierstrassP (H : valuation_conditions_j_invariant_torsion M K v m) (hs : lattice_coset_representatives M Λ s)
    (hms : s.card + 1 ∣ m) {z : ℂ} (obtain_decomp : (m : ℂ) * z ∈ M.lattice) (hz : z ∉ Λ.lattice) :
    (def_weierstrass_ratio M K s z : ℂ) = Λ.weierstrassP z := by
  have house_bound_z : z ∉ M.lattice := fun h ↦ hz (hs.1 h)
  have kernel_nonzero : ∀ t ∈ s, M.weierstrassP z ≠ M.weierstrassP t := fun t ht h ↦ by
    have fatou_component := valuation_of_difference_eq_one H hs hms obtain_decomp hz ht
    rw [show weierstrassP_toK M K z = weierstrassP_toK M K t by simp only [weierstrassP_toK, h], sub_self, map_zero] at fatou_component
    exact zero_ne_one fatou_component
  rw [weierstrass_p_substitution_formula hs house_bound_z kernel_nonzero, def_weierstrass_ratio, combination_coe_complex, wp_eq_weierstrass_p H obtain_decomp house_bound_z]
  refine combination_congr _ fun t ht ↦ ?_
  obtain ⟨htm, ht'⟩ := finset_element_lattice_condition hs hms ht
  refine ⟨wp_eq_weierstrass_p H htm ht', ?_, ?_⟩
  · rw [weierstrass_rhs_toK]
    push_cast
    rw [wp_eq_weierstrass_p H htm ht', toK_coe_eq H.hg₂, toK_coe_eq H.hg₃]
    rfl
  · rw [weierstrass_p_transformed]
    push_cast
    rw [wp_eq_weierstrass_p H htm ht', toK_coe_eq H.hg₂]
    rfl

private lemma def_in_valuation_subring_and_residual (H : valuation_conditions_j_invariant_torsion M K v m) (hs : lattice_coset_representatives M Λ s)
    (hms : s.card + 1 ∣ m) {z : ℂ} (obtain_decomp : (m : ℂ) * z ∈ M.lattice) (hz : z ∉ Λ.lattice) :
    def_weierstrass_ratio M K s z ∈ v.valuationSubring ∧ project_2 v (def_weierstrass_ratio M K s z) =
      partial_fraction_sum_j_invariant_torsion (fun t ↦ project_2 v (weierstrassP_toK M K t)) (fun t ↦ project_2 v (weierstrass_rhs_toK M K t)) (fun t ↦ project_2 v (weierstrass_p_transformed M K t)) s
        (project_2 v (weierstrassP_toK M K z)) :=
  residue_of_combination v _ _ _ s _
    (fun _ ht ↦ wp_in_valuation_subring H (finset_element_lattice_condition hs hms ht).1 (finset_element_lattice_condition hs hms ht).2)
    (fun _ ht ↦ wp_derivative_in_valuation_subring H (finset_element_lattice_condition hs hms ht).1 (finset_element_lattice_condition hs hms ht).2)
    (fun _ ht ↦ wp_transformed_in_valuation_subring H (finset_element_lattice_condition hs hms ht).1 (finset_element_lattice_condition hs hms ht).2)
    (wp_in_valuation_subring H obtain_decomp fun h ↦ hz (hs.1 h)) fun _ ht ↦ valuation_of_difference_eq_one H hs hms obtain_decomp hz ht

end section_start_17

private lemma rational_function_eval_ratio {ι k : Type*} [Field k] (a c d : ι → k) (s : Finset ι) {x : k}
    (hx : ∀ t ∈ s, x ≠ a t) : (product_of_squares a s).eval x ≠ 0 ∧
      partial_fraction_sum_j_invariant_torsion a c d s x = (derivative_like_polynomial a c d s).eval x / (product_of_squares a s).eval x := by
  have hD : (product_of_squares a s).eval x ≠ 0 := by
    simp only [product_of_squares, eval_prod, eval_pow, eval_sub, eval_X, eval_C]
    exact Finset.prod_ne_zero_iff.2 fun t ht ↦ pow_ne_zero _ (sub_ne_zero.2 (hx t ht))
  exact ⟨hD, by rw [lagrange_interpolation_eval_factorization a c d s hx, mul_div_cancel_left₀ _ hD]⟩

private lemma exists_torsion_relation {K : Subfield ℂ} (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (h3 : v 3 = 1) {G₂ G₃ : K} (hG₂ : v G₂ ≤ 1) (g3_exists : v G₃ ≤ 1) (hD : G₂ ^ 3 - 27 * G₃ ^ 2 ≠ 0) :
    ∃ (k₀ : Fin 3) (e : ℕ) (C : K → K → K), 0 < e ∧ e ≤ 3 ∧ 1 ≤ v (C G₂ G₃) ∧
      ∀ (Λ : PeriodPair) (g₂ g₃ w : K) (z : ℂ), (g₂ : ℂ) = Λ.g₂ → (g₃ : ℂ) = Λ.g₃ →
        (w : ℂ) = Λ.weierstrassP z → normalized_weierstrass_power k₀ Λ z = ((C g₂ g₃ * w ^ e : K) : ℂ) := by
  rcases valuation_discriminant_nonzero v h2 h3 hG₂ g3_exists hD with h | h
  · refine ⟨1, 2, fun g₂ g₃ ↦ (12 * g₂) ^ 2 / (((12 * g₂) ^ 3 - (216 * g₃) ^ 2) / 1728), by norm_num,
      by norm_num, h, fun Λ g₂ g₃ w z hg₂ hg₃ hw ↦ ?_⟩
    simp only [normalized_weierstrass_power]
    push_cast [nat_cast_toK_eq]
    rw [hg₂, hg₃, hw]
    ring
  · refine ⟨2, 3, fun g₂ g₃ ↦ 216 * g₃ / (((12 * g₂) ^ 3 - (216 * g₃) ^ 2) / 1728), by norm_num,
      le_rfl, h, fun Λ g₂ g₃ w z hg₂ hg₃ hw ↦ ?_⟩
    simp only [normalized_weierstrass_power]
    push_cast [nat_cast_toK_eq]
    rw [hg₂, hg₃, hw]
    ring

private lemma card_bound_via_lattice_map {β : Type*} [DecidableEq β] {Z : Finset ℂ}
    {L : Submodule ℤ ℂ} (f : ℂ → β) (h_diff_on_ball_4 : ∀ z ∈ Z, ∀ z' ∈ Z, z - z' ∈ L → z = z')
    (hf : ∀ z ∈ Z, ∀ z' ∈ Z, f z = f z' → z - z' ∈ L ∨ z + z' ∈ L) :
    Z.card ≤ 2 * (Z.image f).card := by
  refine Finset.card_le_mul_card_image Z 2 fun b hb ↦ ?_
  obtain ⟨z₀, hz₀, rfl⟩ := Finset.mem_image.1 hb
  have hsub : Z.filter (fun x ↦ f x = f z₀) ⊆ {z₀} ∪ Z.filter (fun x ↦ x + z₀ ∈ L) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rcases hf x hx.1 z₀ hz₀ hx.2 with h | h
    · simp [h_diff_on_ball_4 x hx.1 z₀ hz₀ h]
    · simp [hx.1, h]
  have h1 : (Z.filter (fun x ↦ x + z₀ ∈ L)).card ≤ 1 := Finset.card_le_one.2 fun x hx y hy ↦ by
    rw [Finset.mem_filter] at hx hy
    exact h_diff_on_ball_4 x hx.1 y hy.1 (by simpa using sub_mem hx.2 hy.2)
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ({z₀} : Finset ℂ).card + _ := Finset.card_union_le _ _
    _ ≤ 2 := by rw [Finset.card_singleton]; omega

theorem main_comparison_theorem_j_invariant_torsion (M : PeriodPair) (K : Subfield ℂ) (v : Valuation K ℝ≥0) (h2 : v 2 = 1) (h3 : v 3 = 1)
    (hg₂ : M.g₂ ∈ K) (hg₃ : M.g₃ ∈ K) (hv₂ : v ⟨M.g₂, hg₂⟩ ≤ 1) (v_le_one : v ⟨M.g₃, hg₃⟩ ≤ 1)
    (hΔ : weierstrass_discriminant_valuation_height_bounds_5 M = 1) {m : ℕ} (hm0 : 0 < m) (hm : v (m : K) = 1)
    (hK : ∀ z, (m : ℂ) * z ∈ M.lattice → z ∉ M.lattice →
      M.weierstrassP z ∈ K ∧ M.derivWeierstrassP z ∈ K) {Λ₁ Λ₂ : PeriodPair} {s₁ s₂ : Finset ℂ}
    (hs₁ : lattice_coset_representatives M Λ₁ s₁) (hs₂ : lattice_coset_representatives M Λ₂ s₂) (hm₁ : s₁.card + 1 ∣ m)
    (hm₂ : s₂.card + 1 ∣ m) (Z : Finset ℂ) (digit_weighted_surjective : ∀ z ∈ Z, (m : ℂ) * z ∈ M.lattice)
    (finite_reindex_prop : ∀ z ∈ Z, z ∉ Λ₁.lattice) (h_decay : ∀ z ∈ Z, z ∉ Λ₂.lattice)
    (h_diff_on_ball_4 : ∀ z ∈ Z, ∀ z' ∈ Z, z - z' ∈ M.lattice → z = z')
    (hZc : 12 * (s₁.card + s₂.card + 1) < Z.card)
    (hcong : ∀ (k : Fin 3), ∀ z ∈ Z, ∀ (h₁ : normalized_weierstrass_power k Λ₁ z ∈ K)
      (h₂ : normalized_weierstrass_power k Λ₂ z ∈ K), v (⟨_, h₁⟩ - ⟨_, h₂⟩) < 1) :
    ∃ (k : Type) (_ : Field k) (a c d : ℂ → k) (e : ℕ) (l : k), 0 < e ∧ l ≠ 0 ∧ (2 : k) ≠ 0 ∧
      C l * derivative_like_polynomial a c d s₁ ^ e * product_of_squares a s₂ ^ e = C l * derivative_like_polynomial a c d s₂ ^ e * product_of_squares a s₁ ^ e ∧
      (∀ t ∈ s₁ ∪ s₂, ∀ u ∈ s₁ ∪ s₂, a t = a u ↔ (t - u ∈ M.lattice ∨ t + u ∈ M.lattice)) ∧
      (∀ t ∈ s₁ ∪ s₂, ∀ u ∈ s₁ ∪ s₂, a t = a u → c t = c u ∧ d t = d u) ∧
      (∀ t ∈ s₁ ∪ s₂, c t ≠ 0 ∨ d t ≠ 0) := by
  have H : valuation_conditions_j_invariant_torsion M K v m := ⟨h2, h3, hg₂, hg₃, hv₂, v_le_one, hΔ, hm0, hm, hK⟩
  have h_intro_3 : ∀ z ∈ Z, z ∉ M.lattice := fun z hz h ↦ finite_reindex_prop z hz (hs₁.1 h)
  have hu : ∀ t ∈ s₁ ∪ s₂, (m : ℂ) * t ∈ M.lattice ∧ t ∉ M.lattice := fun t ht ↦ by
    rcases Finset.mem_union.1 ht with ht | ht
    exacts [finset_element_lattice_condition hs₁ hm₁ ht, finset_element_lattice_condition hs₂ hm₂ ht]
  have obtain_extra : g2_shifted_sum M K s₁ ^ 3 - 27 * g3_shifted_sum M K s₁ ^ 2 ≠ 0 := fun h ↦ by
    apply (discriminant_zeros_main_result weierstrass_p_main_result Λ₁).1
    have h' := congrArg (fun x : K ↦ (x : ℂ)) h
    push_cast [nat_cast_toK_eq] at h'
    rw [g2_shifted_sum_eq_lattice_g2 H hs₁ hm₁, sum_equals_g3 H hs₁ hm₁] at h'
    exact h'
  obtain ⟨k₀, e, C, he0, h_ratio_bound_2, hC, hW⟩ :=
    exists_torsion_relation v h2 h3 (sum_in_valuation_subring H hs₁ hm₁) (in_valuation_subring H hs₁ hm₁) obtain_extra
  obtain ⟨B, hB₁, hB₂, h_lin_form_bound⟩ : ∃ B : K, v (C (g2_shifted_sum M K s₁) (g3_shifted_sum M K s₁)) ≤ v B ∧
      v (C (g2_shifted_sum M K s₂) (g3_shifted_sum M K s₂)) ≤ v B ∧
      (B = C (g2_shifted_sum M K s₁) (g3_shifted_sum M K s₁) ∨ B = C (g2_shifted_sum M K s₂) (g3_shifted_sum M K s₂)) := by
    by_cases h : v (C (g2_shifted_sum M K s₂) (g3_shifted_sum M K s₂)) ≤ v (C (g2_shifted_sum M K s₁) (g3_shifted_sum M K s₁))
    exacts [⟨_, le_rfl, h, Or.inl rfl⟩, ⟨_, (not_le.1 h).le, le_rfl, Or.inr rfl⟩]
  have hB1 : 1 ≤ v B := hC.trans hB₁
  have hB0 : B ≠ 0 := fun h ↦ by simp [h] at hB1
  have h_special_eigvec : v B⁻¹ ≤ 1 := by rw [map_inv₀]; exact inv_le_one_of_one_le₀ hB1
  have hL : ∀ C' : K, v C' ≤ v B → B⁻¹ * C' ∈ v.valuationSubring := fun C' h ↦ by
    rw [Valuation.mem_valuationSubring_iff, map_mul, map_inv₀]
    exact inv_mul_le_one_of_le₀ h zero_le
  have v_le_bound_expr : ∀ z ∈ Z, project_2 v (B⁻¹ * C (g2_shifted_sum M K s₁) (g3_shifted_sum M K s₁)) *
      (derivative_like_polynomial (fun t ↦ project_2 v (weierstrassP_toK M K t)) (fun t ↦ project_2 v (weierstrass_rhs_toK M K t)) (fun t ↦ project_2 v (weierstrass_p_transformed M K t))
        s₁).eval (project_2 v (weierstrassP_toK M K z)) ^ e *
      (product_of_squares (fun t ↦ project_2 v (weierstrassP_toK M K t)) s₂).eval (project_2 v (weierstrassP_toK M K z)) ^ e =
      project_2 v (B⁻¹ * C (g2_shifted_sum M K s₂) (g3_shifted_sum M K s₂)) *
      (derivative_like_polynomial (fun t ↦ project_2 v (weierstrassP_toK M K t)) (fun t ↦ project_2 v (weierstrass_rhs_toK M K t)) (fun t ↦ project_2 v (weierstrass_p_transformed M K t))
        s₂).eval (project_2 v (weierstrassP_toK M K z)) ^ e *
      (product_of_squares (fun t ↦ project_2 v (weierstrassP_toK M K t)) s₁).eval (project_2 v (weierstrassP_toK M K z)) ^ e := by
    intro z hz
    have obtain_decomp := digit_weighted_surjective z hz
    obtain ⟨hR₁, hr₁⟩ := def_in_valuation_subring_and_residual H hs₁ hm₁ obtain_decomp (finite_reindex_prop z hz)
    obtain ⟨hR₂, hr₂⟩ := def_in_valuation_subring_and_residual H hs₂ hm₂ obtain_decomp (h_decay z hz)
    have hw₁ := hW Λ₁ _ _ _ z (g2_shifted_sum_eq_lattice_g2 H hs₁ hm₁) (sum_equals_g3 H hs₁ hm₁)
      (def_equals_weierstrassP H hs₁ hm₁ obtain_decomp (finite_reindex_prop z hz))
    have hw₂ := hW Λ₂ _ _ _ z (g2_shifted_sum_eq_lattice_g2 H hs₂ hm₂) (sum_equals_g3 H hs₂ hm₂)
      (def_equals_weierstrassP H hs₂ hm₂ obtain_decomp (h_decay z hz))
    have hlt := hcong k₀ z hz (hw₁ ▸ SetLike.coe_mem _) (hw₂ ▸ SetLike.coe_mem _)
    have e₁ : ∀ h, (⟨normalized_weierstrass_power k₀ Λ₁ z, h⟩ : K) =
        C (g2_shifted_sum M K s₁) (g3_shifted_sum M K s₁) * def_weierstrass_ratio M K s₁ z ^ e := fun _ ↦ Subtype.ext hw₁
    have e₂ : ∀ h, (⟨normalized_weierstrass_power k₀ Λ₂ z, h⟩ : K) =
        C (g2_shifted_sum M K s₂) (g3_shifted_sum M K s₂) * def_weierstrass_ratio M K s₂ z ^ e := fun _ ↦ Subtype.ext hw₂
    rw [e₁, e₂] at hlt
    have hlt' : v (B⁻¹ * C (g2_shifted_sum M K s₁) (g3_shifted_sum M K s₁) * def_weierstrass_ratio M K s₁ z ^ e -
        B⁻¹ * C (g2_shifted_sum M K s₂) (g3_shifted_sum M K s₂) * def_weierstrass_ratio M K s₂ z ^ e) < 1 := by
      rw [mul_assoc B⁻¹, mul_assoc B⁻¹, ← mul_sub, map_mul]
      exact (mul_le_of_le_one_left zero_le h_special_eigvec).trans_lt hlt
    have m₁ := mul_mem (hL _ hB₁) (pow_mem hR₁ e)
    have m₂ := mul_mem (hL _ hB₂) (pow_mem hR₂ e)
    have heq := residue_eq_zero_of_val_lt_one v hlt'
    rw [residue_field_map_subtractive v m₁ m₂, sub_eq_zero, residue_field_map_multiplicative v (hL _ hB₁) (pow_mem hR₁ e),
      residue_field_map_multiplicative v (hL _ hB₂) (pow_mem hR₂ e), residue_field_map_pow v hR₁, residue_field_map_pow v hR₂, hr₁, hr₂] at heq
    have hx : ∀ {s' : Finset ℂ} {Λ' : PeriodPair}, lattice_coset_representatives M Λ' s' → s'.card + 1 ∣ m →
        z ∉ Λ'.lattice → ∀ t ∈ s', project_2 v (weierstrassP_toK M K z) ≠ project_2 v (weierstrassP_toK M K t) := by
      intro s' Λ' hs' hm' h_eq_11 t ht h
      obtain ⟨htm, ht'⟩ := finset_element_lattice_condition hs' hm' ht
      apply residue_ne_zero_of_val_eq_one v (valuation_of_difference_eq_one H hs' hm' obtain_decomp h_eq_11 ht)
      rw [residue_field_map_subtractive v (wp_in_valuation_subring H obtain_decomp (h_intro_3 z hz)) (wp_in_valuation_subring H htm ht'), h, sub_self]
    obtain ⟨h_approx_condition, hq₁⟩ := rational_function_eval_ratio (fun t ↦ project_2 v (weierstrassP_toK M K t)) (fun t ↦ project_2 v (weierstrass_rhs_toK M K t))
      (fun t ↦ project_2 v (weierstrass_p_transformed M K t)) s₁ (hx hs₁ hm₁ (finite_reindex_prop z hz))
    obtain ⟨h_prob_indep_bound, hq₂⟩ := rational_function_eval_ratio (fun t ↦ project_2 v (weierstrassP_toK M K t)) (fun t ↦ project_2 v (weierstrass_rhs_toK M K t))
      (fun t ↦ project_2 v (weierstrass_p_transformed M K t)) s₂ (hx hs₂ hm₂ (h_decay z hz))
    rw [hq₁, hq₂, div_pow, div_pow, mul_div_assoc', mul_div_assoc',
      div_eq_div_iff (pow_ne_zero _ h_approx_condition) (pow_ne_zero _ h_prob_indep_bound)] at heq
    exact heq
  have hcard : Z.card ≤ 2 * (Z.image fun z ↦ project_2 v (weierstrassP_toK M K z)).card :=
    card_bound_via_lattice_map _ h_diff_on_ball_4 fun z hz z' hz' h ↦
      (wp_valuation_eq_iff_lattice H (digit_weighted_surjective z hz) (h_intro_3 z hz) (digit_weighted_surjective z' hz') (h_intro_3 z' hz')).1 h
  have hSc : e * (2 * s₁.card + 2 * s₂.card + 1) < (Z.image fun z ↦ project_2 v (weierstrassP_toK M K z)).card :=
    (Nat.mul_le_mul_right _ h_ratio_bound_2).trans_lt (by omega)
  obtain ⟨hlm, fiber_product_construction⟩ := polynomial_identity_from_finite_set (lagrange_interpolation_monic _ _ _ s₁) (lagrange_interpolation_degree _ _ _ s₁)
    (product_squares_monic _ s₁) (product_squares_degree _ s₁) (lagrange_interpolation_monic _ _ _ s₂)
    (lagrange_interpolation_degree _ _ _ s₂) (product_squares_monic _ s₂) (product_squares_degree _ s₂) _ hSc
    fun x hx ↦ by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
      exact v_le_bound_expr z hz
  have hl : project_2 v (B⁻¹ * C (g2_shifted_sum M K s₁) (g3_shifted_sum M K s₁)) ≠ 0 := by
    rcases h_lin_form_bound with h | h
    · rw [← h, inv_mul_cancel₀ hB0, residue_field_map_one]; exact one_ne_zero
    · rw [hlm, ← h, inv_mul_cancel₀ hB0, residue_field_map_one]; exact one_ne_zero
  have htwo : (2 : IsLocalRing.ResidueField v.valuationSubring) ≠ 0 := by
    have h := residue_ne_zero_of_val_eq_one v h2
    rw [residue_field_map_agrees_on_subring v ((v.mem_valuationSubring_iff _).2 h2.le)] at h
    exact (map_ofNat (IsLocalRing.residue v.valuationSubring) 2) ▸ h
  refine ⟨IsLocalRing.ResidueField v.valuationSubring, inferInstance, fun t ↦ project_2 v (weierstrassP_toK M K t),
    fun t ↦ project_2 v (weierstrass_rhs_toK M K t), fun t ↦ project_2 v (weierstrass_p_transformed M K t), e, _, he0, hl, htwo, ?_, ?_, ?_, ?_⟩
  · rw [← hlm] at fiber_product_construction
    exact fiber_product_construction
  · intro t ht u hu'
    exact wp_valuation_eq_iff_lattice H (hu t ht).1 (hu t ht).2 (hu u hu').1 (hu u hu').2
  · intro t ht u hu' h
    have hp := wp_congruent_mod_lattice M K ((wp_valuation_eq_iff_lattice H (hu t ht).1 (hu t ht).2 (hu u hu').1 (hu u hu').2).1 h)
    exact ⟨by simp only [weierstrass_rhs_toK, hp], by simp only [weierstrass_p_transformed, hp]⟩
  · intro t ht
    exact wp_or_wp_transformed_nonzero_valuation H (hu t ht).1 (hu t ht).2

end valuation_height_bounds_4.entropy_structure
