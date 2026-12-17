module
public import Proofs.integral_element_wronskian
public import Proofs.galois_twist_invariance
public import Proofs.valuation_unit_condition
public import Proofs.integrality_valuation_trace
public import Proofs.valuation_transcendental_degree

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module valuation_derivation_degree.V char_p_frobenius_coefficients

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {F K : Type} (k L : Type) [Field F] [Field K] [Field k] [Field L] [Algebra F K] [Algebra F k]
  [Algebra K L] [Algebra k L] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L] [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L]
  [Algebra.IsPushout F K k L] [IsGalois F k] [CharZero F] {η : Frame F K}

namespace Frame

private theorem root_of_monic_integral_is_integral_linear_recurrence_and_polynomial_bounds {R E : Type*} [CommRing R] [Field E] [Algebra R E] {p : E[X]}
    (hp : p.Monic) (hc : ∀ i, IsIntegral R (p.coeff i)) {v : E} (boolean_component_weight : p.eval₂ (RingHom.id E) v = 0) :
    IsIntegral R v := by
  obtain ⟨q, hq, -, int_to_mv_polynomial_map⟩ := lifts_and_natDegree_eq_and_monic (f := algebraMap (integralClosure R E) E)
    ((lifts_iff_coeff_lifts p).2 fun n => ⟨⟨_, hc n⟩, rfl⟩) hp
  rw [← hq, eval₂_map, RingHom.id_comp] at boolean_component_weight
  exact isIntegral_trans v ⟨q, int_to_mv_polynomial_map, boolean_component_weight⟩

private theorem integral_from_valuation_inequality {z u : K} (hz : Transcendental F z)
    (h : ∀ P : place_type_measure_minkowski_constructions k L, 0 ≤ P.valuation_log_val (algebraMap K L z) → 0 ≤ P.valuation_log_val (algebraMap K L u)) :
    IsIntegral (Algebra.adjoin F {z}) u := by
  set A := Algebra.adjoin F {z}
  have hA : ∀ y ∈ Algebra.adjoin k {algebraMap K L z}, IsIntegral A y := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      rw [Set.mem_singleton_iff.1 hy]
      exact isIntegral_algebraMap (R := A) (x := (⟨z, Algebra.self_mem_adjoin_singleton F z⟩ : A))
    | algebraMap c =>
      exact ((Algebra.IsIntegral.isIntegral (R := F) c).map (IsScalarTower.toAlgHom F k L)).tower_top
    | add _ _ _ _ h1 h2 => exact h1.add h2
    | mul _ _ _ _ h1 h2 => exact h1.mul h2
  obtain ⟨p, pm, hp⟩ := (integral_iff_valuation_nonneg (transcendental_implies_valuation_condition k L hz) _).2 h
  have hu : IsIntegral A (algebraMap K L u) :=
    root_of_monic_integral_is_integral_linear_recurrence_and_polynomial_bounds
      (pm.map (algebraMap (Algebra.adjoin k {algebraMap K L z}) L))
      (fun i => by rw [coeff_map]; exact hA (p.coeff i : L) (p.coeff i).2)
      (by rw [eval₂_map, RingHom.id_comp]; exact hp)
  exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom A K L) (algebraMap K L).injective).1 hu

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L] in
private theorem valuation_nonneg_on_polynomial_eval_Frame (P : place_type_measure_minkowski_constructions k L) {t : L} (ht : P.1 t ≤ 1) (Q : k[X]) :
    0 ≤ P.valuation_log_val (aeval t Q) := by
  have hc (a : k) : P.1 (algebraMap k L a) ≤ 1 := (P.valuation_le_one_implies_int_val_nonneg _).1 (by rw [P.valuation_base_field_trivial])
  rw [place_type_measure_minkowski_constructions.valuation_le_one_implies_int_val_nonneg]
  induction Q using Polynomial.induction_on with
  | C a => rw [aeval_C]; exact hc a
  | add p q hp hq => rw [map_add]; exact (P.1.map_add _ _).trans (max_le hp hq)
  | monomial n a _ =>
    rw [map_mul, aeval_C, map_pow, aeval_X, map_mul, map_pow]
    exact mul_le_one' (hc a) (pow_le_one' ht _)

theorem approximation_bound_implies_relation {D : ℕ} {u : K}
    (h : ∀ P : place_type_measure_minkowski_constructions k L, D * min 0 (P.valuation_log_val (algebraMap K L η.T)) ≤ P.valuation_log_val (algebraMap K L u)) : η.frame_condition_D D u := by
  have hT := η.transcendental
  have valuation_subring_integral_2 : algebraMap K L η.T ≠ 0 := (_root_.map_ne_zero _).2 hT.ne_zero
  refine ⟨integral_from_valuation_inequality k L hT fun P hP => ?_, ?_⟩
  · have := h P
    rwa [min_eq_left hP, mul_zero] at this
  rcases eq_or_ne u 0 with rfl | hu
  · rw [zero_div]
    exact isIntegral_zero
  refine integral_from_valuation_inequality k L (fun c => hT (IsAlgebraic.inv_iff.1 c)) fun P hP => ?_
  rw [map_inv₀, ← zpow_neg_one, place_type_measure_minkowski_constructions.valuation_pow_additive_valuation_derivation_degree] at hP
  rw [map_div₀, map_pow, div_eq_mul_inv, ← zpow_natCast, ← zpow_neg,
    P.valuation_mul_brunn_minkowski_lattice ((_root_.map_ne_zero _).2 hu) (zpow_ne_zero _ valuation_subring_integral_2), place_type_measure_minkowski_constructions.valuation_pow_additive_valuation_derivation_degree]
  have := h P
  rw [min_eq_right (by linarith)] at this
  linarith

theorem approximation_via_transcendental_element {x g : K} (hx : Transcendental F x) (hμ : η.μ = g * dual_derivation F η.T x) {D : ℕ}
    (h : ∀ P : place_type_measure_minkowski_constructions k L, valuation_via_derivation k (algebraMap K L η.T) P + D * min 0 (P.valuation_log_val (algebraMap K L η.T)) ≤
      P.valuation_log_val (algebraMap K L g)) {w : ℕ} {s : K} (hs : s ∈ degree_submodule F k L x w) :
    η.frame_condition_D (w * D) (η.triv w s) := by
  have hsep := transcendental_implies_valuation_condition k L η.transcendental
  have hmem : algebraMap K L (s * dual_derivation F η.T x ^ w) ∈ def_zsmul_submodule k (algebraMap K L η.T) w :=
    mem_restricted_valuation_iff.1 ((valuation_submodule_change_transcendental hx η.transcendental).1 hs)
  have he : η.triv w s = s * dual_derivation F η.T x ^ w * g ^ w := by rw [triv_apply, hμ]; ring
  refine approximation_bound_implies_relation k L fun P => ?_
  rw [he, map_mul (algebraMap K L) _ (g ^ w), map_pow (algebraMap K L) g]
  rcases eq_or_ne (algebraMap K L (s * dual_derivation F η.T x ^ w) * algebraMap K L g ^ w) 0 with h0 | h0
  · rw [h0, show P.valuation_log_val (0 : L) = 0 by simp [place_type_measure_minkowski_constructions.valuation_log_val]]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (min_le_left _ _)
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h0
  have hb := (mem_bounded_iff_valuation_lower_bound h1).1 hmem P
  rw [Finsupp.smul_apply, smul_eq_mul, eq_char_p_frobenius_coefficients hsep] at hb
  rw [P.valuation_mul_brunn_minkowski_lattice h1 h2, ← zpow_natCast (algebraMap K L g), place_type_measure_minkowski_constructions.valuation_pow_additive_valuation_derivation_degree]
  have := mul_le_mul_of_nonneg_left (h P) (show (0 : ℤ) ≤ w by positivity)
  rw [Nat.cast_mul]
  nlinarith

theorem approximation_via_polynomial_condition {x : K} (hx : Transcendental F x) {Λ : F[X]}
    (hμ : η.μ = aeval η.T Λ * dual_derivation F η.T x) {D : ℕ} (hD : Λ.natDegree ≤ D + 1)
    (h : ∀ P : place_type_measure_minkowski_constructions k L, P.1 (algebraMap K L η.T) ≤ 1 →
      P.valuation_log_val (algebraMap K L η.T - algebraMap k L (P.ev (algebraMap K L η.T))) = 1 ∨
        aeval (P.ev (algebraMap K L η.T)) Λ = 0)
    {w : ℕ} {s : K} (hs : s ∈ degree_submodule F k L x w) : η.frame_condition_D (w * D) (η.triv w s) := by
  have hT := η.transcendental
  have hsep := transcendental_implies_valuation_condition k L hT
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap F k).injective
  set t := algebraMap K L η.T with ht
  have pred_trace : Transcendental k t := hsep.1
  have h_norm_nonzero : Λ ≠ 0 := by
    rintro rfl
    exact η.mu_ne_zero (by rw [hμ, map_zero, zero_mul])
  set lambda_map := Λ.map (algebraMap F k)
  have h_map_ne_zero_5 : lambda_map ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap F k).injective).2 h_norm_nonzero
  have kernel_nonzero : aeval t lambda_map ≠ 0 := fun e => pred_trace ⟨lambda_map, h_map_ne_zero_5, e⟩
  refine approximation_via_transcendental_element k L hx hμ (fun P => ?_) hs
  rw [← aeval_algebraMap_apply, ← ht, ← aeval_map_algebraMap k]
  rcases le_or_gt 0 (P.valuation_log_val t) with h0 | h0
  · rw [min_eq_left h0, mul_zero, add_zero]
    have hle : P.1 t ≤ 1 := (P.valuation_le_one_implies_int_val_nonneg t).1 h0
    have hsub : t - algebraMap k L (P.ev t) ≠ 0 := fun e =>
      pred_trace (by rw [sub_eq_zero.1 e]; exact isAlgebraic_algebraMap _)
    have hpos : 0 < P.valuation_log_val (t - algebraMap k L (P.ev t)) := (P.valuation_of_over_prime_positive hsub).2 (P.ring_hom_to_spec_construction hle)
    have hdx : valuation_via_derivation k t P = P.valuation_log_val (t - algebraMap k L (P.ev t)) - 1 := by
      have hd : dual_derivation k P.u t = dual_derivation k P.u (t - algebraMap k L (P.ev t)) := by
        rw [map_sub, Derivation.map_algebraMap, sub_zero]
      rw [valuation_via_derivation, hd, (valuation_shift_nonzero_and_val P hsub (by exact_mod_cast hpos.ne')).2]
    rcases h P hle with h1 | h1
    · rw [hdx, h1, sub_self]
      exact valuation_nonneg_on_polynomial_eval_Frame k L P hle lambda_map
    have bounded_integral_power_and_root : lambda_map.IsRoot (P.ev t) := by rw [IsRoot, eval_map_algebraMap]; exact h1
    obtain ⟨R, hR⟩ := dvd_iff_isRoot.2 bounded_integral_power_and_root
    have e : aeval t lambda_map = (t - algebraMap k L (P.ev t)) * aeval t R := by
      rw [hR, map_mul, map_sub, aeval_X, aeval_C]
    rw [e] at kernel_nonzero ⊢
    rw [P.valuation_mul_brunn_minkowski_lattice hsub (mul_ne_zero_iff.1 kernel_nonzero).2, hdx]
    have := valuation_nonneg_on_polynomial_eval_Frame k L P hle R
    linarith
  rw [min_eq_right h0.le]
  have hdx : valuation_via_derivation k t P = P.valuation_log_val t - 1 := by
    rw [valuation_via_derivation, (valuation_shift_nonzero_and_val P pred_trace.ne_zero (by exact_mod_cast h0.ne)).2]
  have hΛ : (Λ.natDegree : ℤ) * P.valuation_log_val t ≤ P.valuation_log_val (aeval t lambda_map) := by
    rcases Nat.eq_zero_or_pos lambda_map.natDegree with hn | hn
    · rw [← natDegree_map (algebraMap F k), hn, Nat.cast_zero, zero_mul, eq_C_of_natDegree_eq_zero hn,
        aeval_C, P.valuation_base_field_trivial]
    have := congrArg (fun D => D P) (valuation_composition_degree_scaling t hn)
    simp only [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply,
      Finsupp.smul_apply, smul_eq_mul, valuation_of_element] at this
    rw [max_eq_left (show (0 : ℤ) ≤ -P.valuation_log_val t by linarith), natDegree_map] at this
    have := le_max_left (-P.valuation_log_val (aeval t lambda_map)) 0
    nlinarith
  rw [hdx]
  have hD' : (Λ.natDegree : ℤ) ≤ D + 1 := by exact_mod_cast hD
  nlinarith

end Frame

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
