module
public import Proofs.hasse_derivative_char_p
public import Proofs.residue_valuation_derivative

@[expose] public section

noncomputable section

open valuation_derivation_degree.V IntermediateField
open scoped WithZero

namespace char_p_frobenius_coefficients

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [transcendental_extension_class_valuation_derivation_degree k F]

variable (p : ℕ) [Fact p.Prime] [CharP F p] {x : F}

private theorem element_expansion_in_finite_field (hx : transcendental_separable_char_p_frobenius_coefficients k x) (h : F) :
    h = ∑ i : Fin p, artin_schreier_unique_roots p x h i ^ p * x ^ (i : ℕ) := by
  have hu := unique_pth_power_sum_representation p hx h
  rw [artin_schreier_unique_roots, dite_eq_left hu]
  exact hu.exists.choose_spec

private theorem pm_times_m_plus_i_eq_neg1_iff {m : ℤ} {i : ℕ} (hi : i < p) :
    (p : ℤ) * m + i = -1 ↔ m = -1 ∧ i = p - 1 := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hp' : (1 : ℤ) ≤ p := by exact_mod_cast hp
  have hi' : (i : ℤ) < p := by exact_mod_cast hi
  have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : (0 : ℤ) ≤ i := by positivity
  constructor
  · intro h
    have hm : m = -1 := by
      rcases lt_trichotomy m (-1) with hm | hm | hm
      · have : (p : ℤ) * m ≤ p * (-2) := mul_le_mul_of_nonneg_left (by omega) (by positivity)
        linarith
      · exact hm
      · have : (p : ℤ) * 0 ≤ p * m := mul_le_mul_of_nonneg_left (by omega) (by positivity)
        linarith
    subst hm
    exact ⟨rfl, by omega⟩
  · rintro ⟨rfl, rfl⟩
    push_cast [Nat.cast_sub hp]
    ring

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] [CharP F p] in
private theorem valuation_of_sum_bound (P : place_type_measure_minkowski_constructions k F) {u : F} (hu : P.analytic_order u = 1) (c : Fin p → F) {g : F}
    (hg : g = ∑ i : Fin p, c i ^ p * u ^ (i : ℕ)) (j : Fin p) (hj : c j ≠ 0) :
    P.analytic_order g ≤ p * P.analytic_order (c j) + (j : ℕ) := by
  have u0 : u ≠ 0 := by
    rintro rfl
    simp [place_type_measure_minkowski_constructions.analytic_order] at hu
  set a : Fin p → F := fun i => c i ^ p * u ^ (i : ℕ) with ha
  have submodule_base_change_morphism_eq : ∀ i, c i ≠ 0 → P.analytic_order (a i) = p * P.analytic_order (c i) + (i : ℕ) := fun i hi => by
    rw [ha, P.valuation_mul_valuation_padic_norm_relations (pow_ne_zero _ hi) (pow_ne_zero _ u0), ← zpow_natCast (c i),
      ← zpow_natCast u, P.valuation_pow_additive_valuation_derivation_degree, P.valuation_pow_additive_valuation_derivation_degree, hu, mul_one]
  have parameter_a_is_nonzero : ∀ i, c i ≠ 0 → a i ≠ 0 := fun i hi =>
    mul_ne_zero (pow_ne_zero _ hi) (pow_ne_zero _ u0)
  have : Nonempty (Fin p) := ⟨j⟩
  obtain ⟨i₀, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => P.1 (a i))
    Finset.univ_nonempty
  have hj0 : P.1 (a j) ≠ 0 := (map_ne_zero _).2 (parameter_a_is_nonzero j hj)
  have hi₀ : a i₀ ≠ 0 := by
    intro e
    have := hmax j (Finset.mem_univ _)
    rw [e, map_zero] at this
    exact hj0 (le_antisymm this zero_le)
  have hc₀ : c i₀ ≠ 0 := by
    intro e
    exact hi₀ (by simp [ha, e, (Fact.out : p.Prime).ne_zero])
  have hlt : ∀ i ∈ Finset.univ.erase i₀, P.1 (a i) < P.1 (a i₀) := by
    intro i hi
    have kernel_nonzero : i ≠ i₀ := Finset.ne_of_mem_erase hi
    by_cases hci : c i = 0
    · rw [show a i = 0 by simp [ha, hci, (Fact.out : p.Prime).ne_zero], map_zero]
      exact zero_lt_iff.2 ((map_ne_zero _).2 hi₀)
    refine lt_of_le_of_ne (hmax i (Finset.mem_univ _)) fun e => kernel_nonzero ?_
    have e' : P.analytic_order (a i) = P.analytic_order (a i₀) := by rw [place_type_measure_minkowski_constructions.analytic_order, place_type_measure_minkowski_constructions.analytic_order, e]
    rw [submodule_base_change_morphism_eq i hci, submodule_base_change_morphism_eq i₀ hc₀] at e'
    have hi' : ((i : ℕ) : ℤ) < p := by exact_mod_cast i.2
    have hi₀' : ((i₀ : ℕ) : ℤ) < p := by exact_mod_cast i₀.2
    have key : ((i : ℕ) : ℤ) - (i₀ : ℕ) = p * (P.analytic_order (c i₀) - P.analytic_order (c i)) := by linarith
    have hp0 : (0 : ℤ) ≤ p := by positivity
    rcases lt_trichotomy (P.analytic_order (c i₀) - P.analytic_order (c i)) 0 with hm | hm | hm
    · have : (p : ℤ) * (P.analytic_order (c i₀) - P.analytic_order (c i)) ≤ p * (-1) :=
        mul_le_mul_of_nonneg_left (by omega) hp0
      have : (0 : ℤ) ≤ (i : ℕ) := by positivity
      linarith
    · rw [hm, mul_zero, sub_eq_zero] at key
      exact Fin.ext (by exact_mod_cast key)
    · have : (p : ℤ) * 1 ≤ p * (P.analytic_order (c i₀) - P.analytic_order (c i)) :=
        mul_le_mul_of_nonneg_left (by omega) hp0
      have : (0 : ℤ) ≤ (i₀ : ℕ) := by positivity
      linarith
  have hg' : P.1 g = P.1 (a i₀) := by
    rw [hg, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    exact P.1.map_add_eq_of_lt_left (P.1.map_sum_lt ((map_ne_zero _).2 hi₀) hlt)
  have hle : P.1 (a j) ≤ P.1 (a i₀) := hmax j (Finset.mem_univ _)
  have hg0 : g ≠ 0 := by
    intro e
    rw [e, map_zero] at hg'
    exact (map_ne_zero _).2 hi₀ hg'.symm
  rw [P.v_as_polynomial_in_V (parameter_a_is_nonzero j hj), P.v_as_polynomial_in_V hi₀, WithZero.exp_le_exp, neg_le_neg_iff] at hle
  have : P.analytic_order g = P.analytic_order (a i₀) := by rw [place_type_measure_minkowski_constructions.analytic_order, place_type_measure_minkowski_constructions.analytic_order, hg']
  rw [this, ← submodule_base_change_morphism_eq j hj]
  exact hle

private theorem valuation_of_coeff_bound (P : place_type_measure_minkowski_constructions k F) {g : F} (hc : artin_schreier_root_char_p_frobenius_coefficients p P.u g ≠ 0) :
    P.analytic_order g ≤ p * P.analytic_order (artin_schreier_root_char_p_frobenius_coefficients p P.u g) + (p - 1 : ℕ) :=
  valuation_of_sum_bound p P P.valuation_uniformizer_properties.2.1 _ (element_expansion_in_finite_field p (underlying_element_is_tangent_vector P) g)
    ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩ hc

theorem valuation_division_bound_char_p_frobenius_coefficients (hx : transcendental_separable_char_p_frobenius_coefficients k x) (P : place_type_measure_minkowski_constructions k F) {h : F} (hh : h ≠ 0)
    (hc : artin_schreier_root_char_p_frobenius_coefficients p x h ≠ 0) :
    (P.analytic_order h + valuation_via_derivation k x P) / (p : ℤ) ≤ P.analytic_order (artin_schreier_root_char_p_frobenius_coefficients p x h) + valuation_via_derivation k x P := by
  have hu := underlying_element_is_tangent_vector (k := k) P
  have hd : dual_derivation k P.u x ≠ 0 := (tangent_vector_iff_differential_nonzero hu).1 hx
  have h_affine_intertwine := frobenius_mul_twisted p hu hx h
  have hc' : artin_schreier_root_char_p_frobenius_coefficients p P.u (h * dual_derivation k P.u x) ≠ 0 := by
    rw [h_affine_intertwine]
    exact mul_ne_zero hc hd
  have key := valuation_of_coeff_bound p P hc'
  rw [h_affine_intertwine, P.valuation_mul_valuation_padic_norm_relations hc hd, P.valuation_mul_valuation_padic_norm_relations hh hd] at key
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp
  push_cast [Nat.cast_sub hp] at key
  rw [valuation_via_derivation, ← Int.lt_add_one_iff, Int.ediv_lt_iff_lt_mul hp0]
  nlinarith

private theorem valuation_sum_additive (P : place_type_measure_minkowski_constructions k F) {ι : Type} (s : Finset ι) (f : ι → F) :
    neg_det_val k P.u P (∑ i ∈ s, f i) = ∑ i ∈ s, neg_det_val k P.u P (f i) := by
  classical
  have hu := underlying_element_is_tangent_vector (k := k) P
  refine Finset.induction_on s (by simpa using smul_linear_char_p_frobenius_coefficients hu P 0 0) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, additive_char_p_frobenius_coefficients_3 hu P, ih, Finset.sum_insert ha]

private theorem valuation_of_linear_comb_with_remainder (P : place_type_measure_minkowski_constructions k F) (s : Finset ℕ) (a : ℕ → k) (e : ℕ → ℤ) {r : F}
    (hr : P.1 r ≤ 1) :
    neg_det_val k P.u P (∑ j ∈ s, algebraMap k F (a j) * P.u ^ e j + r) =
      ∑ j ∈ s, a j * if e j = -1 then 1 else 0 := by
  have hu := underlying_element_is_tangent_vector (k := k) P
  rw [additive_char_p_frobenius_coefficients_3 hu P, valuation_sum_additive P,
    vanishing_char_p_frobenius_coefficients hu P (by rwa [differential_at_tangent_vector_of_unit hu, mul_one]), add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_linear_char_p_frobenius_coefficients hu P, power_of_u]

private theorem taylor_expansion_upto_n (P : place_type_measure_minkowski_constructions k F) {f : F} (hf : P.1 f ≤ 1) (n : ℕ) :
    ∃ (a : ℕ → k) (r : F), P.1 r ≤ 1 ∧
      f = ∑ j ∈ Finset.range n, algebraMap k F (a j) * P.u ^ j + P.u ^ n * r := by
  induction n with
  | zero => exact ⟨0, f, hf, by simp⟩
  | succ n ih =>
    obtain ⟨a, r, hr, hfr⟩ := ih
    obtain ⟨b, g, hg, place_log_norm_eq⟩ := exists_decomp_via_valuation_bound P hr
    refine ⟨fun j => if j < n then a j else b, g, hg, ?_⟩
    have hs : ∑ j ∈ Finset.range n, algebraMap k F (if j < n then a j else b) * P.u ^ j =
        ∑ j ∈ Finset.range n, algebraMap k F (a j) * P.u ^ j :=
      Finset.sum_congr rfl fun j hj => by rw [ite_eq_left (Finset.mem_range.1 hj)]
    show f = ∑ j ∈ Finset.range (n + 1), algebraMap k F (if j < n then a j else b) * P.u ^ j +
      P.u ^ (n + 1) * g
    rw [Finset.sum_range_succ, ite_eq_right (lt_irrefl n), hs, hfr, place_log_norm_eq]
    ring

private theorem element_laur_series_expansion (P : place_type_measure_minkowski_constructions k F) (c : F) :
    ∃ (N : ℕ) (a : ℕ → k) (r : F), P.1 r ≤ 1 ∧
      c = ∑ j ∈ Finset.range N, algebraMap k F (a j) * P.u ^ ((j : ℤ) - N) + r := by
  have u0 := P.valuation_uniformizer_properties.2.2
  have hf : P.1 (c * P.u ^ (-P.analytic_order c).toNat) ≤ 1 := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    rw [← P.height_nonneg_iff_valuation_le_one, P.valuation_mul_valuation_padic_norm_relations hc (pow_ne_zero _ u0), ← zpow_natCast, P.valuation_pow_additive_valuation_derivation_degree,
      P.valuation_uniformizer_properties.2.1]
    omega
  obtain ⟨a, r, hr, he⟩ := taylor_expansion_upto_n P hf (-P.analytic_order c).toNat
  refine ⟨(-P.analytic_order c).toNat, a, r, hr, ?_⟩
  apply mul_right_cancel₀ (pow_ne_zero (-P.analytic_order c).toNat u0)
  rw [he, add_mul, Finset.sum_mul, mul_comm r]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, ← zpow_natCast P.u (-P.analytic_order c).toNat, ← zpow_add₀ u0, sub_add_cancel,
    zpow_natCast]

private theorem residue_power_frobenius (P : place_type_measure_minkowski_constructions k F) (c : F) {i : ℕ} (hi : i < p) :
    neg_det_val k P.u P (c ^ p * P.u ^ i) = if i = p - 1 then neg_det_val k P.u P c ^ p else 0 := by
  have : CharP k p := ((algebraMap k F).charP_iff_charP p).2 inferInstance
  obtain ⟨N, a, r, hr, rfl⟩ := element_laur_series_expansion P c
  have u0 := P.valuation_uniformizer_properties.2.2
  have hu1 : P.1 P.u ≤ 1 := (P.height_nonneg_iff_valuation_le_one _).1 (by rw [P.valuation_uniformizer_properties.2.1]; norm_num)
  have hr' : P.1 (r ^ p * P.u ^ i) ≤ 1 := by
    rw [map_mul, map_pow, map_pow]
    exact mul_le_one' (pow_le_one' hr _) (pow_le_one' hu1 _)
  have exp_nilpotent_intertiner : (∑ j ∈ Finset.range N, algebraMap k F (a j) * P.u ^ ((j : ℤ) - N) + r) ^ p *
      P.u ^ i = ∑ j ∈ Finset.range N, algebraMap k F (a j ^ p) *
        P.u ^ ((p : ℤ) * ((j : ℤ) - N) + (i : ℤ)) + r ^ p * P.u ^ i := by
    rw [add_pow_char, sum_pow_char, add_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, ← map_pow, mul_comm (p : ℤ), zpow_add₀ u0, zpow_mul, mul_assoc]
    simp only [zpow_natCast]
  rw [exp_nilpotent_intertiner, valuation_of_linear_comb_with_remainder P _ _ (fun j => (p : ℤ) * ((j : ℤ) - N) + (i : ℤ)) hr',
    valuation_of_linear_comb_with_remainder P _ _ (fun j => (j : ℤ) - N) hr]
  split_ifs with hip
  · subst hip
    rw [sum_pow_char]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hiff := pm_times_m_plus_i_eq_neg1_iff p (m := (j : ℤ) - N) hi
    simp only [and_true] at hiff
    rw [mul_pow]
    by_cases hj : (j : ℤ) - N = -1
    · rw [ite_eq_left (hiff.2 hj), ite_eq_left hj, one_pow]
    · rw [ite_eq_right (mt hiff.1 hj), ite_eq_right hj, zero_pow (Fact.out : p.Prime).ne_zero]
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [ite_eq_right fun h => hip ((pm_times_m_plus_i_eq_neg1_iff p hi).1 h).2, mul_zero]

private theorem residue_teichmuller_pth_power (P : place_type_measure_minkowski_constructions k F) (g : F) :
    neg_det_val k P.u P (artin_schreier_root_char_p_frobenius_coefficients p P.u g) ^ p = neg_det_val k P.u P g := by
  have hu := underlying_element_is_tangent_vector (k := k) P
  have e := element_expansion_in_finite_field p hu g
  conv_rhs => rw [e]
  rw [valuation_sum_additive P,
    Finset.sum_eq_single ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩]
  · rw [residue_power_frobenius p P _ (Fin.is_lt _), ite_eq_left rfl]
    rfl
  · intro i _ hi
    rw [residue_power_frobenius p P _ i.2, ite_eq_right fun h => hi (Fin.ext h)]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem residue_teichmuller_pth_power_general (hx : transcendental_separable_char_p_frobenius_coefficients k x) (P : place_type_measure_minkowski_constructions k F) (h : F) :
    neg_det_val k x P (artin_schreier_root_char_p_frobenius_coefficients p x h) ^ p = neg_det_val k x P h := by
  have hu := underlying_element_is_tangent_vector (k := k) P
  have homogeneous_component_id : ∀ y, neg_det_val k P.u P y = hensel_lift_root P y := fun y => by
    rw [neg_det_val, differential_at_tangent_vector_of_unit hu, mul_one]
  have := residue_teichmuller_pth_power p P (h * dual_derivation k P.u x)
  rw [frobenius_mul_twisted p hu hx h, homogeneous_component_id, homogeneous_component_id] at this
  exact this

end char_p_frobenius_coefficients
