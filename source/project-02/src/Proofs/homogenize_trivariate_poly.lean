import Proofs.hensel_dvr_implications
import Proofs.sigma_finset_cardinality
import Proofs.homogeneous_poly_vanishing_2
import Proofs.homogeneous_division_reindex
import Proofs.hahn_series_idempotent

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.smooth_approximation_tools_2.hahn_series_homogeneous.homogenization_and_approximation

open bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main

variable {R : Type} [CommRing R]

def coeff_sum_by_indices (F : quotient_etale_pderiv_vanishing R) (i k : ℕ) : R :=
  ∑ m ∈ F.support.filter (fun m => m 0 = i ∧ m 2 = k), F.coeff m

lemma coeff_sum_by_indices_map {R' : Type} [CommRing R'] (φ : R →+* R') (F : quotient_etale_pderiv_vanishing R) (i k : ℕ) :
    coeff_sum_by_indices (map φ F) i k = φ (coeff_sum_by_indices F i k) := by
  unfold coeff_sum_by_indices
  rw [map_sum]
  have hsub : (map φ F).support.filter (fun m => m 0 = i ∧ m 2 = k) ⊆
      F.support.filter (fun m => m 0 = i ∧ m 2 = k) :=
    Finset.filter_subset_filter _ (support_map_subset φ F)
  rw [Finset.sum_subset hsub]
  · exact Finset.sum_congr rfl fun m _ => coeff_map φ F m
  · intro m isderm_implies_homogeneity hm
    by_contra h
    exact hm (Finset.mem_filter.mpr ⟨mem_support_iff.mpr h, (Finset.mem_filter.mp isderm_implies_homogeneity).2⟩)

def grid_pairs (δ : ℕ) : Fin (genus_2 δ) ≃ ((Finset.range δ).sigma fun k => Finset.Ioo 0 k) :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, smooth_approximation_tools_2.hahn_series_homogeneous.sigma_finset_cardinality.sigma_finset_cardinality_formula])).symm



def aeval_tower_X (D : ℕ) (m : Fin 3 →₀ ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 (m 0) + Finsupp.single 1 (D - m 0 - m 2) + Finsupp.single 2 (m 2)

lemma homogenize_monomial_components (D : ℕ) (m : Fin 3 →₀ ℕ) :
    aeval_tower_X D m 0 = m 0 ∧ aeval_tower_X D m 1 = D - m 0 - m 2 ∧ aeval_tower_X D m 2 = m 2 := by
  simp [aeval_tower_X]

def weighted_homogenize (D : ℕ) (F : quotient_etale_pderiv_vanishing R) : quotient_etale_pderiv_vanishing R :=
  ∑ m ∈ F.support, monomial (aeval_tower_X D m) (F.coeff m)

lemma homogenize_monomial_degree {D : ℕ} {m : Fin 3 →₀ ℕ} (h : m 0 + m 2 ≤ D) : (aeval_tower_X D m).degree = D := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]
  obtain ⟨h0, h1, h2⟩ := homogenize_monomial_components D m
  rw [h0, h1, h2]
  omega

lemma support_multidegree_bounded_by_total_degree {F : quotient_etale_pderiv_vanishing R} {m : Fin 3 →₀ ℕ} (hm : m ∈ F.support) : m 0 + m 2 ≤ F.totalDegree := by
  have := le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three] at this
  omega

lemma homogenize_is_homogeneous_root_height_bounds_3_2 {F : quotient_etale_pderiv_vanishing R} {D : ℕ} (hD : F.totalDegree ≤ D) :
    (weighted_homogenize D F).IsHomogeneous D := by
  apply IsHomogeneous.sum
  intro m hm
  apply isHomogeneous_monomial
  exact homogenize_monomial_degree ((support_multidegree_bounded_by_total_degree hm).trans hD)

lemma aeval_homogenize_preserved {X : Fin 3 → R⸨X⸩} (h1 : X 1 = 1) (D : ℕ) (F : quotient_etale_pderiv_vanishing R) :
    aeval X (weighted_homogenize D F) = aeval X F := by
  conv_rhs => rw [F.as_sum]
  simp only [weighted_homogenize, map_sum, aeval_monomial, Finsupp.prod_pow, Fin.prod_univ_three]
  refine Finset.sum_congr rfl fun m _ => ?_
  obtain ⟨h0, h_coeff_eq_15, h2⟩ := homogenize_monomial_components D m
  rw [h0, h_coeff_eq_15, h2, h1]
  simp

lemma homogenize_monomial_injective (D : ℕ) (m t : Fin 3 →₀ ℕ) : aeval_tower_X D m = aeval_tower_X D t ↔ m 0 = t 0 ∧ m 2 = t 2 := by
  constructor
  · intro h
    exact ⟨by simpa [(homogenize_monomial_components D m).1, (homogenize_monomial_components D t).1] using congrArg (· 0) h,
      by simpa [(homogenize_monomial_components D m).2.2, (homogenize_monomial_components D t).2.2] using congrArg (· 2) h⟩
  · rintro ⟨h0, h2⟩
    simp only [aeval_tower_X, h0, h2]

lemma homogenize_preserves_degree_bound {F : quotient_etale_pderiv_vanishing R} {δ D : ℕ} (hF : degreeOf 2 F < δ) :
    degreeOf 2 (weighted_homogenize D F) < δ := by
  have hδ : 0 < δ := lt_of_le_of_lt (Nat.zero_le _) hF
  rw [degreeOf_lt_iff hδ] at hF ⊢
  intro b hb
  obtain ⟨m, hm, hb'⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hb)
  rw [Finset.mem_singleton.mp (support_monomial_subset hb'), (homogenize_monomial_components D m).2.2]
  exact hF m hm

lemma coeff_of_eq (D : ℕ) (F : quotient_etale_pderiv_vanishing R) (t : Fin 3 →₀ ℕ) :
    (weighted_homogenize D F).coeff (aeval_tower_X D t) = coeff_sum_by_indices F (t 0) (t 2) := by
  simp only [weighted_homogenize, coeff_sum, coeff_monomial, homogenize_monomial_injective, coeff_sum_by_indices]
  rw [Finset.sum_filter]

lemma coeff_vanishes_below_degree_homogenization_and_approximation {D' : Type} [CommRing D'] [IsDomain D'] (hK : kernel_intersection_bound) {δ : ℕ} {G : quotient_etale_pderiv_vanishing D'}
    {X : Fin 3 → D'⸨X⸩} (hP : normalized_hensel_setup δ G X) {F : quotient_etale_pderiv_vanishing D'} (hF : degreeOf 2 F < δ)
    (h0 : aeval X F = 0) (i k : ℕ) : coeff_sum_by_indices F i k = 0 := by
  set D := F.totalDegree + i + k
  have hH := homogenize_is_homogeneous_root_height_bounds_3_2 (F := F) (D := D) (by omega)
  have hz := smooth_approximation_tools_2.hahn_series_homogeneous.homogeneous_poly_vanishing_2.homogeneous_poly_vanishing hK hP hH (homogenize_preserves_degree_bound hF)
    (by rw [aeval_homogenize_preserved hP.2.2.2.2.1, h0])
  have := coeff_of_eq D F (Finsupp.single 0 i + Finsupp.single 2 k)
  rw [hz, AddMonoidAlgebra.coeff_zero] at this
  simpa using this.symm




def choose_approximating_poly {δ : ℕ} {G : quotient_etale_pderiv_vanishing R} {X : Fin 3 → R⸨X⸩} (hP : normalized_hensel_setup δ G X) (M : ℕ) : quotient_etale_pderiv_vanishing R :=
  if hM : 1 ≤ M then Classical.choose ((Classical.choose_spec (smooth_approximation_tools_2.hahn_series_homogeneous.hahn_power_series_and_idempotent.existence_idempotent_like_element hP hM)).1 :
    ∃ F : quotient_etale_pderiv_vanishing R, aeval X F = _) else 1

def choose_remainder_poly {δ : ℕ} {G : quotient_etale_pderiv_vanishing R} {X : Fin 3 → R⸨X⸩} (hP : normalized_hensel_setup δ G X) (M : ℕ) : quotient_etale_pderiv_vanishing R :=
  if hδ : 0 < δ then Classical.choose (Classical.choose_spec (smooth_approximation_tools_2.hahn_series_homogeneous.homogeneous_division_reindexing.matrix_poly_decomposition hδ hP.1
    hP.2.2.1 (homogenize_is_homogeneous_root_height_bounds_3_2 (F := choose_approximating_poly hP M) le_rfl))) else 0


lemma hahn_series_property_preserved_under_map (hB : hensel_laurent_derivatives) {δ : ℕ} {G : quotient_etale_pderiv_vanishing R} {X : Fin 3 → R⸨X⸩} (hP : normalized_hensel_setup δ G X)
    {R' : Type} [CommRing R'] (φ : R →+* R') :
    normalized_hensel_setup δ (map φ G) (fun i => (X i).map φ) := by
  obtain ⟨hG, hS, h1, h_log_height_nonneg_4, hX1, ρ, hρ⟩ := hP
  refine ⟨hG.map φ, ?_, ?_, ?_, ?_, ρ.map φ, ?_⟩
  · intro L _ ψ x hx hd
    apply hS L (ψ.comp φ) x
    · simpa [eval₂_map] using hx
    · intro i
      simpa [eval₂_map, pderiv_map] using hd i
  · simp [coeff_map, h1]
  · show (X 0).map φ = _
    rw [h_log_height_nonneg_4]
    exact (HahnSeries.map_single (f := (φ : R →+* R').toMonoidWithZeroHom.toZeroHom)).trans (by simp)
  · show (X 1).map φ = _
    rw [hX1]
    exact HahnSeries.map_one (φ : R →+* R').toMonoidWithZeroHom
  · have := (hB δ R G hG).2 _ _ _ hρ |>.2.1 R' φ
    convert this using 2
    funext i
    fin_cases i <;> simp


section Domain

variable {D : Type} [CommRing D] [IsDomain D]

def good_sequence_def_homogenization_and_approximation (δ : ℕ) (X : Fin 3 → D⸨X⸩) (E : ℕ → quotient_etale_pderiv_vanishing D) : Prop := ∀ n, degreeOf 2 (E n) < δ ∧
  (∃ u ∈ (aeval X : quotient_etale_pderiv_vanishing D →ₐ[D] D⸨X⸩).range, 1 - aeval X (E n) = X 2 ^ (n + 1) * u) ∧
  (∃ w ∈ (aeval X : quotient_etale_pderiv_vanishing D →ₐ[D] D⸨X⸩).range, X 2 ^ (n + 1) * aeval X (E n) = X 0 ^ (n + 1) * w) ∧
  (∃ t ∈ (aeval X : quotient_etale_pderiv_vanishing D →ₐ[D] D⸨X⸩).range, aeval X (E n) * X 2 = X 0 * t)

def coeff_vector_of_good_seq {S : Type} [CommRing S] (δ : ℕ) (E : ℕ → quotient_etale_pderiv_vanishing S) (n : ℕ) : Fin (genus_2 δ) → S :=
  fun ι => if (grid_pairs δ ι).1.2 ≤ n + 1 then coeff_sum_by_indices (E n) (n + 1 - (grid_pairs δ ι).1.2) (grid_pairs δ ι).1.1 else 0

end Domain

def hahn_series_map_ring_hom_homogenization_and_approximation {R' : Type} [CommRing R'] (φ : R →+* R') : R⸨X⸩ →+* R'⸨X⸩ where
  toFun x := x.map φ
  map_one' := by ext n; simp [HahnSeries.coeff_one]
  map_mul' x y := HahnSeries.map_mul (φ : R →ₙ+* R')
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

lemma hahn_map_eq_map {R' : Type} [CommRing R'] (φ : R →+* R') (x : R⸨X⸩) : hahn_series_map_ring_hom_homogenization_and_approximation φ x = x.map φ := rfl

lemma aeval_commutes_with_map_homogenization_and_approximation {R' : Type} [CommRing R'] (φ : R →+* R') (X : Fin 3 → R⸨X⸩) (F : quotient_etale_pderiv_vanishing R) :
    aeval (fun i => (X i).map φ) (map φ F) = hahn_series_map_ring_hom_homogenization_and_approximation φ (aeval X F) := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    simp only [map_C, aeval_C]
    ext n
    rw [hahn_map_eq_map]
    simp only [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
      HahnSeries.C_apply, Algebra.algebraMap_self, RingHom.id_apply]
    rw [HahnSeries.map_coeff, HahnSeries.coeff_single, HahnSeries.coeff_single]
    split_ifs <;> simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul (map φ), map_X, map_mul, hp, aeval_X, map_mul (aeval X), aeval_X, map_mul]
    rfl

lemma map_preserves_aeval_range {R' : Type} [CommRing R'] (φ : R →+* R') {X : Fin 3 → R⸨X⸩} {u : R⸨X⸩}
    (hu : u ∈ (aeval X : quotient_etale_pderiv_vanishing R →ₐ[R] R⸨X⸩).range) :
    hahn_series_map_ring_hom_homogenization_and_approximation φ u ∈ (aeval (fun i => (X i).map φ) : quotient_etale_pderiv_vanishing R' →ₐ[R'] R'⸨X⸩).range := by
  obtain ⟨U, rfl⟩ := hu
  exact ⟨map φ U, aeval_commutes_with_map_homogenization_and_approximation φ X U⟩

lemma degreeOf_le_under_map {R' : Type} [CommRing R'] (φ : R →+* R') (F : quotient_etale_pderiv_vanishing R) :
    degreeOf 2 (map φ F) ≤ degreeOf 2 F := by
  rw [degreeOf_def, degreeOf_def]
  exact Multiset.count_le_of_le _ (by
    simp only [degrees_def]
    exact Finset.sup_mono (support_map_subset φ F))

lemma approx_poly_satisfies_conditions {δ : ℕ} {G : quotient_etale_pderiv_vanishing R} {X : Fin 3 → R⸨X⸩} (hP : normalized_hensel_setup δ G X) {M : ℕ} (hM : 1 ≤ M) :
    (∃ u ∈ (aeval X : quotient_etale_pderiv_vanishing R →ₐ[R] R⸨X⸩).range, 1 - aeval X (choose_approximating_poly hP M) = X 2 ^ M * u) ∧
    (∃ w ∈ (aeval X : quotient_etale_pderiv_vanishing R →ₐ[R] R⸨X⸩).range, X 2 ^ M * aeval X (choose_approximating_poly hP M) = X 0 ^ M * w) ∧
    (∃ t ∈ (aeval X : quotient_etale_pderiv_vanishing R →ₐ[R] R⸨X⸩).range, aeval X (choose_approximating_poly hP M) * X 2 = X 0 * t) := by
  have hspec := Classical.choose_spec (smooth_approximation_tools_2.hahn_series_homogeneous.hahn_power_series_and_idempotent.existence_idempotent_like_element hP hM)
  have complex_sign_to_zmod2 : aeval X (choose_approximating_poly hP M) = Classical.choose
      (smooth_approximation_tools_2.hahn_series_homogeneous.hahn_power_series_and_idempotent.existence_idempotent_like_element hP hM) := by
    unfold choose_approximating_poly
    rw [dif_pos hM]
    exact Classical.choose_spec (hspec.1 : ∃ F : quotient_etale_pderiv_vanishing R, aeval X F = _)
  rw [complex_sign_to_zmod2]
  exact hspec.2

lemma remainder_poly_degree_and_division {δ : ℕ} {G : quotient_etale_pderiv_vanishing R} {X : Fin 3 → R⸨X⸩} (hP : normalized_hensel_setup δ G X) (hδ : 0 < δ) (M : ℕ) :
    degreeOf 2 (choose_remainder_poly hP M) < δ ∧ ∃ Q, weighted_homogenize (choose_approximating_poly hP M).totalDegree (choose_approximating_poly hP M) =
      G * Q + choose_remainder_poly hP M := by
  unfold choose_remainder_poly
  rw [dif_pos hδ]
  have hspec := Classical.choose_spec (Classical.choose_spec (smooth_approximation_tools_2.hahn_series_homogeneous.homogeneous_division_reindexing.matrix_poly_decomposition hδ hP.1
    hP.2.2.1 (homogenize_is_homogeneous_root_height_bounds_3_2 (F := choose_approximating_poly hP M) le_rfl)))
  exact ⟨hspec.2.1, _, hspec.2.2⟩

lemma remainder_degree_bound_homogenization_and_approximation {δ : ℕ} {G : quotient_etale_pderiv_vanishing R} {X : Fin 3 → R⸨X⸩} (hP : normalized_hensel_setup δ G X) (hδ : 0 < δ)
    (M : ℕ) : degreeOf 2 (choose_remainder_poly hP M) < δ := (remainder_poly_degree_and_division hP hδ M).1

lemma remainder_eval_equals_approx_eval {δ : ℕ} {G : quotient_etale_pderiv_vanishing R} {X : Fin 3 → R⸨X⸩} (hP : normalized_hensel_setup δ G X) (hδ : 0 < δ) (M : ℕ) :
    aeval X (choose_remainder_poly hP M) = aeval X (choose_approximating_poly hP M) := by
  obtain ⟨Q, hQ⟩ := (remainder_poly_degree_and_division hP hδ M).2
  obtain ⟨ρ, hρ⟩ := hP.2.2.2.2.2
  have := congrArg (aeval X) hQ
  rw [aeval_homogenize_preserved hP.2.2.2.2.1, map_add, map_mul, hρ.1, zero_mul, zero_add] at this
  exact this.symm

lemma preserves_property_under_ring_map (hB : hensel_laurent_derivatives) {δ : ℕ} {G : quotient_etale_pderiv_vanishing R} {X : Fin 3 → R⸨X⸩} (hP : normalized_hensel_setup δ G X)
    {R' : Type} [CommRing R'] [IsDomain R'] (φ : R →+* R') :
    good_sequence_def_homogenization_and_approximation δ (fun i => (X i).map φ) (fun n => map φ (choose_remainder_poly hP (n + 1))) := by
  have hδ : 0 < δ := by
    by_contra h_delta_nonneg
    obtain rfl : δ = 0 := by omega
    have eval_sum_result_2 : (1 : R) = 0 := by
      have hc : G.coeff 0 = 1 := by simpa using hP.2.2.1
      rcases eq_or_ne G 0 with h_min_spec | h_min_spec
      · simp [h_min_spec] at hc
        exact hc.symm
      · have ht := hP.1.totalDegree h_min_spec
        have galois_equivariance : G = C 1 := by
          rw [totalDegree_eq_zero_iff_eq_C] at ht
          rw [ht, hc]
        obtain ⟨ρ, hρ⟩ := hP.2.2.2.2.2
        have h0 := hρ.1
        rw [galois_equivariance, aeval_C, map_one] at h0
        simpa using congrArg (fun x : R⸨X⸩ => x.coeff 0) h0
    have := φ.map_one
    rw [eval_sum_result_2, map_zero] at this
    exact zero_ne_one this
  intro n
  have hM : 1 ≤ n + 1 := by omega
  obtain ⟨hu, hw, ht⟩ := approx_poly_satisfies_conditions hP hM
  have complex_sign_to_zmod2 : aeval (fun i => (X i).map φ) (map φ (choose_remainder_poly hP (n + 1))) =
      hahn_series_map_ring_hom_homogenization_and_approximation φ (aeval X (choose_approximating_poly hP (n + 1))) := by
    rw [aeval_commutes_with_map_homogenization_and_approximation, remainder_eval_equals_approx_eval hP hδ]
  have hX : ∀ i, (X i).map φ = hahn_series_map_ring_hom_homogenization_and_approximation φ (X i) := fun i => rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact lt_of_le_of_lt (degreeOf_le_under_map φ _) (remainder_degree_bound_homogenization_and_approximation hP hδ _)
  · obtain ⟨u, hu, he⟩ := hu
    refine ⟨hahn_series_map_ring_hom_homogenization_and_approximation φ u, map_preserves_aeval_range φ hu, ?_⟩
    beta_reduce
    rw [complex_sign_to_zmod2, hX, ← map_one (hahn_series_map_ring_hom_homogenization_and_approximation φ), ← map_sub, he, map_mul, map_pow]
  · obtain ⟨w, hw, he⟩ := hw
    refine ⟨hahn_series_map_ring_hom_homogenization_and_approximation φ w, map_preserves_aeval_range φ hw, ?_⟩
    beta_reduce
    rw [complex_sign_to_zmod2, hX, hX, ← map_pow, ← map_mul, he, map_mul, map_pow]
  · obtain ⟨t, ht, he⟩ := ht
    refine ⟨hahn_series_map_ring_hom_homogenization_and_approximation φ t, map_preserves_aeval_range φ ht, ?_⟩
    beta_reduce
    rw [complex_sign_to_zmod2, hX, hX, ← map_mul, he, map_mul]

lemma commutes_ring_map_with_sequence {δ : ℕ} {G : quotient_etale_pderiv_vanishing R} {X : Fin 3 → R⸨X⸩} (hP : normalized_hensel_setup δ G X)
    {R' : Type} [CommRing R'] (φ : R →+* R') (n : ℕ) :
    coeff_vector_of_good_seq δ (fun n => map φ (choose_remainder_poly hP (n + 1))) n = φ ∘ coeff_vector_of_good_seq δ (fun n => choose_remainder_poly hP (n + 1)) n := by
  funext ι
  simp only [coeff_vector_of_good_seq, Function.comp_apply]
  split_ifs
  · exact coeff_sum_by_indices_map φ _ _ _
  · exact (map_zero φ).symm

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.smooth_approximation_tools_2.hahn_series_homogeneous.homogenization_and_approximation
