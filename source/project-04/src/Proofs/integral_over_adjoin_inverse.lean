module
public import Proofs.witt_kahler_derivation
public import Proofs.poly_matrix_degree_bounds
public import Proofs.field_extension_trdeg
public import Proofs.valuation_integral_closure_2
public import Proofs.kaehler_differential_transcendental
public import Proofs.integral_closure_transcendental
public import Proofs.localization_at_prime
public import Proofs.rational_function_subring
public import Proofs.transcendental_polynomial_eval
public import Proofs.integral_valuation_subring

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open Polynomial IntermediateField bounded_height_framework.valuation_transcendence_main bounded_height_framework.valuation_transcendence_main.integral_algebraic_elements_and_weighted_basis

namespace integral_basis_existence_heights_valuations_kahler_3

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem independent_family_invariant_under_equiv {ι κ : Type} [Fintype ι] [Fintype κ] {t : K} {ω : ι → K} {d : ι → ℤ} {l₀ : ι}
    (h : good_basis_with_unit_structure k K t ω d l₀) (e : κ ≃ ι) : good_basis_with_unit_structure k K t (ω ∘ e) (d ∘ e) (e.symm l₀) where
  indep := h.indep.comp e e.injective
  span := by rw [Set.range_comp, e.range_eq_univ, Set.image_univ, h.span]
  fin x := by
    rw [h.fin]
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨p ∘ e, (e.sum_comp fun l => aeval t (p l) * ω l).symm⟩
    · rintro ⟨p, rfl⟩
      exact ⟨p ∘ e.symm, by rw [← e.sum_comp]; simp⟩
  inf x := by
    rw [h.inf]
    constructor
    · rintro ⟨a, b, hb, hab, rfl⟩
      exact ⟨a ∘ e, b ∘ e, fun l => hb _, fun l => hab _,
        (e.sum_comp fun l => aeval t (a l) / aeval t (b l) * (ω l * t ^ (-d l))).symm⟩
    · rintro ⟨a, b, hb, hab, rfl⟩
      exact ⟨a ∘ e.symm, b ∘ e.symm, fun l => hb _, fun l => hab _, by rw [← e.sum_comp]; simp⟩
  one := by simp [h.one]
  zero := by simp [h.zero]
  pos l hl := h.pos _ fun h' => hl (by rw [← h', e.symm_apply_apply])
  trace_zero l hl := h.trace_zero _ fun h' => hl (by rw [← h', e.symm_apply_apply])

theorem adjoin_inverse_element_clears_denominator_integral_over_adjoin_inverse {t : K} (ht : t ≠ 0) {a : K} (ha : a ∈ Algebra.adjoin k ({t⁻¹} : Set K)) :
    ∃ M : ℕ, ∀ n, M ≤ n → t ^ n * a ∈ Algebra.adjoin k ({t} : Set K) := by
  have htm : t ∈ Algebra.adjoin k ({t} : Set K) := Algebra.subset_adjoin rfl
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    refine ⟨1, fun n hn => ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    rw [pow_succ, mul_assoc, mul_inv_cancel₀ ht, mul_one]
    exact pow_mem htm _
  | algebraMap c => exact ⟨0, fun n _ => mul_mem (pow_mem htm _) (Subalgebra.algebraMap_mem _ c)⟩
  | add x y _ _ hx hy =>
    obtain ⟨M, hM⟩ := hx
    obtain ⟨N, hN⟩ := hy
    exact ⟨max M N, fun n hn => by
      rw [mul_add]; exact add_mem (hM n (le_of_max_le_left hn)) (hN n (le_of_max_le_right hn))⟩
  | mul x y _ _ hx hy =>
    obtain ⟨M, hM⟩ := hx
    obtain ⟨N, hN⟩ := hy
    refine ⟨M + N, fun n hn => ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    have e : t ^ (M + N + j) * (x * y) = t ^ M * x * (t ^ (N + j) * y) := by ring
    rw [e]
    exact mul_mem (hM M le_rfl) (hN _ (by omega))

theorem integral_over_adjoin_inverse_clears_denominator {t : K} (ht : t ≠ 0) {f : K}
    (hf : IsIntegral (Algebra.adjoin k ({t⁻¹} : Set K)) f) :
    ∃ N : ℕ, IsIntegral (Algebra.adjoin k ({t} : Set K)) (t ^ N * f) := by
  obtain ⟨p, hp, hpf⟩ := hf
  choose M hM using fun i => adjoin_inverse_element_clears_denominator_integral_over_adjoin_inverse (k := k) ht (p.coeff i).2
  have hMN : ∀ i ≤ p.natDegree, M i ≤ ∑ j ∈ Finset.range (p.natDegree + 1), M j := fun i hi =>
    Finset.single_le_sum (f := M) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  set N := ∑ j ∈ Finset.range (p.natDegree + 1), M j
  have total_coeff_degree : (p.map (algebraMap (Algebra.adjoin k ({t⁻¹} : Set K)) K)).natDegree = p.natDegree :=
    hp.natDegree_map _
  have hlift : (p.map (algebraMap (Algebra.adjoin k ({t⁻¹} : Set K)) K)).scaleRoots (t ^ N) ∈
      lifts (algebraMap (Algebra.adjoin k ({t} : Set K)) K) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    rw [coeff_scaleRoots, total_coeff_degree, coeff_map]
    have hmem : algebraMap (Algebra.adjoin k ({t⁻¹} : Set K)) K (p.coeff i) * (t ^ N) ^ (p.natDegree - i) ∈
        Algebra.adjoin k ({t} : Set K) := by
      rcases lt_trichotomy i p.natDegree with hi | rfl | hi
      · rw [mul_comm, ← pow_mul]
        exact hM i _ (le_trans (hMN i hi.le) (Nat.le_mul_of_pos_right _ (by omega)))
      · simp [hp.coeff_natDegree]
      · simp [coeff_eq_zero_of_natDegree_lt hi]
    exact ⟨⟨_, hmem⟩, rfl⟩
  obtain ⟨q, h_lifts_degree, -, hqm⟩ := lifts_and_degree_eq_and_monic hlift ((monic_scaleRoots_iff _).2 (hp.map _))
  refine ⟨N, q, hqm, ?_⟩
  have key := scaleRoots_eval₂_mul (p := p.map (algebraMap (Algebra.adjoin k ({t⁻¹} : Set K)) K))
    (RingHom.id K) f (t ^ N)
  simp only [RingHom.id_apply, eval₂_id, eval_map, hpf, mul_zero] at key
  rw [eval₂_eq_eval_map, h_lifts_degree]
  exact key

theorem integral_over_adjoin_inverse_implies_integral_over_adjoin {t x : K} (hx : x ∈ elements_in_all_valuation_rings_containing_t k K t⁻¹) : x ∈ elements_in_all_valuation_rings_not_containing_t k K t :=
  fun O hO ht => hx O hO ((O.mem_or_inv_mem t).resolve_left ht)

theorem degree_bound_in_valuation_relation {ι : Type} [Fintype ι] {t : K} (ht : Transcendental k t) {ω : ι → K} {d : ι → ℤ}
    (h : good_basis_structure_valuation_transcendence_main k K t ω d) {l l' a : ι} {p : ι → k[X]} (hp : ω l * ω l' = ∑ j, aeval t (p j) * ω j)
    (hpa : p a ≠ 0) : ((p a).natDegree : ℤ) ≤ d l + d l' - d a := by
  classical
  have height_of_finite_family_nonneg : t ≠ 0 := transcendental_ne_zero_rational_function_field_basics ht
  obtain ⟨r, hr, hrx⟩ := (valuation_ring_char_with_weighted_basis h _).1 (algebraic_element_set_mul_closed (scaled_basis_element_in_valuation_ring h l) (scaled_basis_element_in_valuation_ring h l'))
  have hx : ω l * t ^ (-d l) * (ω l' * t ^ (-d l')) = ∑ j, aeval t (p j) * t ^ (-(d l + d l')) * ω j := by
    rw [show ω l * t ^ (-d l) * (ω l' * t ^ (-d l')) = ω l * ω l' * t ^ (-(d l + d l')) by
      rw [neg_add, zpow_add₀ height_of_finite_family_nonneg]; ring, hp, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hc := linear_map_coeff_vanishes h.indep (fun j => r j * t ^ (-d j) - aeval t (p j) * t ^ (-(d l + d l')))
    (fun j => sub_mem (mul_mem (hr j).mem_2 (integer_power_mem_laurange (k := k) t _))
      (mul_mem (aeval_mem_laurange t _) (integer_power_mem_laurange (k := k) t _))) (by
      simp only [sub_mul, Finset.sum_sub_distrib]
      rw [← hx, sub_eq_zero, hrx]
      exact Finset.sum_congr rfl fun j _ => by ring) a
  rw [sub_eq_zero] at hc
  have key : aeval t (p a) * t ^ (-(d l + d l' - d a)) = r a := by
    rw [show -(d l + d l' - d a) = -(d l + d l') + d a by ring, zpow_add₀ height_of_finite_family_nonneg, ← mul_assoc, ← hc, mul_assoc,
      ← zpow_add₀ height_of_finite_family_nonneg, neg_add_cancel, zpow_zero, mul_one]
  exact algebraic_degree_bound ht hpa (by rw [key]; exact hr a)

theorem integral_element_expansion_in_basis_integral_over_adjoin_inverse {ι : Type} [Fintype ι] {t : K} (ht : Transcendental k t) {ω : ι → K} {d : ι → ℤ}
    (h : good_basis_structure_valuation_transcendence_main k K t ω d) (hd : ∀ l, 0 ≤ d l) {f : K}
    (hf : IsIntegral (Algebra.adjoin k ({t⁻¹} : Set K)) f) :
    ∃ c : ι → k[X], f = ∑ l, aeval t⁻¹ (c l) * (ω l / t ^ (d l).toNat) := by
  classical
  have height_of_finite_family_nonneg : t ≠ 0 := transcendental_ne_zero_rational_function_field_basics ht
  obtain ⟨N, hN⟩ := integral_over_adjoin_inverse_clears_denominator height_of_finite_family_nonneg hf
  obtain ⟨p, hp⟩ := (h.fin _).1 ((holds_valuation_transcendence_main k K t _).2 hN)
  obtain ⟨r, hr, hrf⟩ := (valuation_ring_char_with_weighted_basis h f).1 (integral_over_adjoin_inverse_implies_integral_over_adjoin ((holds_valuation_transcendence_main k K t⁻¹ f).2 hf))
  have hfp : f = ∑ l, aeval t (p l) * t ^ (-(N : ℤ)) * ω l := by
    apply mul_left_cancel₀ (pow_ne_zero N height_of_finite_family_nonneg)
    rw [hp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [zpow_neg, zpow_natCast]
    field_simp
  have total_coeff_degree : ∀ l, p l ≠ 0 → (p l).natDegree + (d l).toNat ≤ N := fun l hl => by
    have hc := linear_map_coeff_vanishes h.indep (fun j => r j * t ^ (-d j) - aeval t (p j) * t ^ (-(N : ℤ)))
      (fun j => sub_mem (mul_mem (hr j).mem_2 (integer_power_mem_laurange (k := k) t _))
        (mul_mem (aeval_mem_laurange t _) (integer_power_mem_laurange (k := k) t _))) (by
        simp only [sub_mul, Finset.sum_sub_distrib]
        rw [← hfp, sub_eq_zero]
        conv_rhs => rw [hrf]
        exact Finset.sum_congr rfl fun j _ => by ring) l
    rw [sub_eq_zero] at hc
    have key : aeval t (p l) * t ^ (-((N : ℤ) - d l)) = r l := by
      rw [show -((N : ℤ) - d l) = -(N : ℤ) + d l by ring, zpow_add₀ height_of_finite_family_nonneg, ← mul_assoc, ← hc, mul_assoc,
        ← zpow_add₀ height_of_finite_family_nonneg, neg_add_cancel, zpow_zero, mul_one]
    have := algebraic_degree_bound ht hl (by rw [key]; exact hr l)
    have := hd l
    omega
  refine ⟨fun l => reflect (N - (d l).toNat) (p l), ?_⟩
  rw [hfp]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : p l = 0
  · simp [hl]
  dsimp only
  have hle := total_coeff_degree l hl
  obtain ⟨M, hM⟩ : ∃ M, N = M + (d l).toNat := ⟨N - (d l).toNat, by omega⟩
  rw [show N - (d l).toNat = M by omega, zpow_neg, zpow_natCast, hM, pow_add,
    ← localization_adjoin_transcendental.reflect_eval_relation height_of_finite_family_nonneg (by omega : (p l).natDegree ≤ M)]
  have := pow_ne_zero M height_of_finite_family_nonneg
  have := pow_ne_zero (d l).toNat height_of_finite_family_nonneg
  field_simp

theorem exists_map_global [CharZero k] {ι : Type} [Fintype ι] [DecidableEq ι] {t : K}
    (B : Module.Basis ι k⟮t⟯ K) :
    ∃ δ : ι → K, ∀ l l', Algebra.trace k⟮t⟯ K (B l * δ l') = if l = l' then 1 else 0 := by
  have : CharZero k⟮t⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮t⟯).injective
  have : FiniteDimensional k⟮t⟯ K := Module.Finite.of_basis B
  have : Algebra.IsSeparable k⟮t⟯ K := Algebra.IsSeparable.of_integral _ _
  refine ⟨fun l => (Algebra.traceForm k⟮t⟯ K).dualBasis (traceForm_nondegenerate _ _) B l, fun l l' => ?_⟩
  have := LinearMap.BilinForm.apply_dualBasis_left (traceForm_nondegenerate k⟮t⟯ K) B l' l
  rw [Algebra.traceForm_apply, mul_comm] at this
  exact this

theorem derivative_nonalgebraic_element [CharZero k] (hK : intermediate_field_condition k K) {t : K} (ht : Transcendental k t) :
    ∃ D : Derivation k K K, D t = 1 := by
  have h0 := (kaehler_differential_of_transcendental_is_nonzero k K hK t ht).1
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual K Ω[K⁄k], φ (KaehlerDifferential.D k K t) ≠ 0 := by
    by_contra hc
    exact h0 ((Module.forall_dual_apply_eq_zero_iff K _).1 fun φ => not_not.1 fun h => hc ⟨φ, h⟩)
  refine ⟨((φ (KaehlerDifferential.D k K t))⁻¹ • φ).compDer (KaehlerDifferential.D k K), ?_⟩
  simp [hφ]

theorem integral_basis_both_sides [CharZero k] (hK : intermediate_field_condition k K) {t : K} (ht : Transcendental k t) {m : ℕ}
    {ω : Fin (m + 1) → K} {d : Fin (m + 1) → ℤ} (h : good_basis_with_unit_structure k K t ω d 0) :
    ∃ 𝓑 : valuation_height_bounds_4.heights_valuations_kahler.witt_polynomial_data k K, 𝓑.t = t ∧
      (∀ f : K, IsIntegral (Algebra.adjoin k {t}) f →
        ∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval t (c l) * 𝓑.ω l) ∧
      ∀ f : K, IsIntegral (Algebra.adjoin k {t⁻¹}) f →
        ∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval t⁻¹ (c l) * (𝓑.ω l / t ^ 𝓑.d l) := by
  have hd : ∀ l, 0 ≤ d l := fun l => by
    by_cases hl : l = 0
    · rw [hl, h.zero]
    · exact (h.pos l hl).le
  let B : Module.Basis (Fin (m + 1)) k⟮t⟯ K := .mk h.indep h.span.ge
  have hB : ∀ l, B l = ω l := fun l => Module.Basis.mk_apply _ _ _
  choose table htable using fun l l' => (h.fin (ω l * ω l')).1
    (integral_element_set_mul_closed (basis_element_in_integral_closure h.togood_basis_structure_valuation_transcendence_main l) (basis_element_in_integral_closure h.togood_basis_structure_valuation_transcendence_main l'))
  obtain ⟨δ, hδ⟩ := exists_map_global B
  obtain ⟨D, hD⟩ := derivative_nonalgebraic_element hK ht
  refine ⟨{
      t := t
      transcendental := ht
      m := m
      ω := B
      d := fun l => (d l).toNat
      omega_zero_eq_one := by rw [hB, h.one]
      d_zero := by simp [h.zero]
      d_pos := fun l hl => by have := h.pos l hl; omega
      trace_eq_aeval_minpoly := fun l hl => by rw [hB]; exact h.trace_zero l hl
      table := table
      mul_eq := fun l l' => by simp only [hB]; exact htable l l'
      hermite_degree_bound := fun l l' a ha => by
        have := degree_bound_in_valuation_relation ht h.togood_basis_structure_valuation_transcendence_main (htable l l') ha
        have := hd l
        have := hd l'
        have := hd a
        omega
      dual := δ
      dual_basis_trace_identity := hδ
      D := D
      det_t_eq_one := hD }, rfl, ?_, ?_⟩
  · intro f hf
    simp only [hB]
    exact (h.fin f).1 ((holds_valuation_transcendence_main k K t f).2 hf)
  · intro f hf
    simp only [hB]
    exact integral_element_expansion_in_basis_integral_over_adjoin_inverse ht h.togood_basis_structure_valuation_transcendence_main hd hf

end integral_basis_existence_heights_valuations_kahler_3

theorem integral_basis_existence_holds_heights_valuations_kahler : valuation_height_bounds_4.heights_valuations_kahler.integral_basis_existence_heights_valuations_kahler_3 := by
  intro k K _ _ _ _ hK t ht
  have exp_upper_bound : intermediate_field_condition k K := field_extension_property_implication_valuation_transcendence_main_3 k K hK
  obtain ⟨n, e, he, transcendence_linear_dependence_from_unique_derivation, hef⟩ := module_inst_valuation_transcendence_main_3 k K exp_upper_bound t ht
  obtain ⟨n', f, hf, bilinear_form_sub_left, hfi⟩ := fraction_ring_module_basis_valuation_transcendence_main_3 k K exp_upper_bound t ht
  obtain rfl : n' = n := by
    have h1 := Module.finrank_eq_card_basis (Module.Basis.mk he transcendence_linear_dependence_from_unique_derivation.ge)
    have h2 := Module.finrank_eq_card_basis (Module.Basis.mk hf bilinear_form_sub_left.ge)
    simp only [Fintype.card_fin] at h1 h2
    omega
  obtain ⟨ω, d, hω⟩ := kt_module_instance namespace_instantiation_valuation_transcendence_main k K exp_upper_bound t ht n' e f he transcendence_linear_dependence_from_unique_derivation hef hf bilinear_form_sub_left hfi
  obtain ⟨ω', d', l₀, hN⟩ := existence_special_element_with_exponents integral_closure_property_implies_opaque k K exp_upper_bound t ht n' ω d hω
  obtain ⟨m, rfl⟩ : ∃ m, n' = m + 1 := ⟨n' - 1, by have := l₀.pos; omega⟩
  have h0 := integral_basis_existence_heights_valuations_kahler_3.independent_family_invariant_under_equiv hN (Equiv.swap 0 l₀)
  rw [Equiv.symm_swap, Equiv.swap_apply_right] at h0
  exact integral_basis_existence_heights_valuations_kahler_3.integral_basis_both_sides exp_upper_bound ht h0

end valuation_height_bounds_4.heights_valuations_kahler
