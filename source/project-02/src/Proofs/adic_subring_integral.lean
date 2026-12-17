import Proofs.valuation_axiom_hierarchy

namespace bounded_height_framework.filter_structure_shift_lift_convexity.adic_subring_valuation
open valuation_derivation_degree.V IsLocalRing Polynomial

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {U U' : ValuationSubring L}
  {f φ x : L}

theorem derivation_common_divisor {ι : Type} (S : Submonoid L) (T : Finset ι) (O : ι → Subring L) (y : ι → L)
    (hS : ∀ i ∈ T, ∀ s ∈ S, s ∈ O i) (h : ∀ i ∈ T, ∃ s ∈ S, s * y i ∈ O i) : ∃ s ∈ S, ∀ i ∈ T, s * y i ∈ O i := by
  classical
  choose! t tsum_power_series ht using h
  refine ⟨∏ i ∈ T, t i, S.prod_mem tsum_power_series, fun i hi => ?_⟩
  rw [← Finset.prod_erase_mul T t hi, mul_assoc]
  exact mul_mem (hS i hi _ (S.prod_mem fun j hj => tsum_power_series j (Finset.mem_of_mem_erase hj))) (ht i hi)

theorem integral_element_cleared_by_submonoid (S : Submonoid L) {C D : Subring L} (hS : ∀ s ∈ S, s ∈ C) (h : ∀ d ∈ D, ∃ s ∈ S, s * d ∈ C)
    (hx : IsIntegral D x) : ∃ s ∈ S, IsIntegral C (s * x) := by
  obtain ⟨p, pm, one_point_to_k⟩ := hx
  set q := p.map (algebraMap D L) with hq
  have int_to_mv_polynomial_map : q.Monic := pm.map _
  obtain ⟨s, eta_to_fourth, hs⟩ := derivation_common_divisor S (Finset.range q.natDegree) (fun _ => C) q.coeff (fun _ _ => hS)
    fun i _ => h _ (by rw [hq, coeff_map]; exact (p.coeff i).2)
  have hc : (↑(q.scaleRoots s).coeffs : Set L) ⊆ C := by
    intro c hc
    obtain ⟨n, hn, rfl⟩ := mem_coeffs_iff.1 hc
    rw [coeff_scaleRoots]
    rcases (le_natDegree_of_mem_supp n (support_scaleRoots_le q s hn)).lt_or_eq with l | e
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.sub_ne_zero_of_lt l)
      rw [hk, pow_succ, mul_comm, mul_assoc]
      exact mul_mem (pow_mem (hS s eta_to_fourth) _) (hs n (Finset.mem_range.2 l))
    · rw [e, int_to_mv_polynomial_map.coeff_natDegree, Nat.sub_self, pow_zero, mul_one]; exact C.one_mem
  refine ⟨s, eta_to_fourth, (q.scaleRoots s).toSubring C hc, (monic_toSubring _ _ _).2 ((monic_scaleRoots_iff s).2 int_to_mv_polynomial_map), ?_⟩
  rw [← eval_map, show algebraMap C L = C.subtype from rfl, map_toSubring, scaleRoots_eval_mul, hq, eval_map, one_point_to_k,
    mul_zero]

theorem is_integral_of_le_subring {C D : Subring L} (h : D ≤ C) (hx : IsIntegral D x) : IsIntegral C x :=
  hx.map_of_comp_eq (Subring.inclusion h) (RingHom.id L) rfl

theorem gen_le {R : Subring K} : gen R {φ} ≤ integral_closure_gen_valuation_ring_axioms R φ := fun y h =>
  mem_adjoin_iff_isIntegral_valuation_ring_axioms.2 (isIntegral_algebraMap (x := (⟨y, h⟩ : gen R {φ})))

theorem mem_adic_subring {R : Subring K} : φ ∈ integral_closure_gen_valuation_ring_axioms R φ := gen_le (mem_gen_of_mem_set rfl)

theorem algebra_map_mem_adjoin_phi {R : Subring K} {a : K} (h : a ∈ R) : algebraMap K L a ∈ integral_closure_gen_valuation_ring_axioms R φ :=
  gen_le (algebra_map_mem_gen h)

theorem integral_implies_mem_adic_subring {R : Subring K} (h : IsIntegral (integral_closure_gen_valuation_ring_axioms R φ) x) : x ∈ integral_closure_gen_valuation_ring_axioms R φ :=
  mem_adjoin_iff_isIntegral_valuation_ring_axioms.2 (isIntegral_trans (A := integralClosure (gen R {φ}) L) x h)

theorem integral_implies_mem_valuation_ring (h : IsIntegral U.toSubring x) : x ∈ U :=
  LocalSubring.mem_of_isMax_of_isIntegral U.isMax_toLocalSubring h

theorem adic_subring_le_valuation_ring (hU : weighted_homogeneous_support_condition W U) (h : φ ∈ U) : integral_closure_gen_valuation_ring_axioms W.toSubring φ ≤ U.toSubring := fun _ hy =>
  integral_implies_mem_valuation_ring (is_integral_of_le_subring (gen_le_iff.2 ⟨fun a ha => (hU a).2 ha, Set.singleton_subset_iff.2 h⟩) (mem_adjoin_iff_isIntegral_valuation_ring_axioms.1 hy))

variable (W φ U) in
def den : Submonoid L where
  carrier := {s | s ∈ integral_closure_gen_valuation_ring_axioms W.toSubring φ ∧ U.valuation s = 1}
  one_mem' := ⟨one_mem _, map_one _⟩
  mul_mem' h h' := ⟨mul_mem h.1 h'.1, by rw [map_mul, h.2, h'.2, mul_one]⟩

def fraction_ring_representation (S : Submonoid L) (C : Subring L) (h : ∀ s ∈ S, s ∈ C) : Subring L where
  carrier := {x | ∃ s ∈ S, s * x ∈ C}
  one_mem' := ⟨1, one_mem _, by simp⟩
  zero_mem' := ⟨1, one_mem _, by simp⟩
  mul_mem' := fun ⟨s, a, b⟩ ⟨t, c, d⟩ => ⟨s * t, mul_mem a c, by rw [mul_mul_mul_comm]; exact mul_mem b d⟩
  add_mem' := fun {x y} ⟨s, a, b⟩ ⟨t, c, d⟩ => ⟨s * t, mul_mem a c, by
    rw [show s * t * (x + y) = t * (s * x) + s * (t * y) by ring]
    exact add_mem (mul_mem (h t c) b) (mul_mem (h s a) d)⟩
  neg_mem' := fun ⟨s, a, b⟩ => ⟨s, a, by rw [mul_neg]; exact neg_mem b⟩

theorem ring_hom_preserves_one_discriminant_height_main (h0 : x ≠ 0) (h : x ∈ U) (h' : x⁻¹ ∈ U) : U.valuation x = 1 := by
  rw [← U.valuation_le_one_iff] at h h'
  rw [map_inv₀, inv_le_one₀ (by simpa [zero_lt_iff] using h0)] at h'
  exact le_antisymm h h'

theorem swap (h : φ ∈ U) (h' : φ⁻¹ ∈ U) (hx : x ∈ integral_closure_gen_valuation_ring_axioms W.toSubring φ⁻¹) :
    ∃ s ∈ den W U φ, s * x ∈ integral_closure_gen_valuation_ring_axioms W.toSubring φ := by
  rcases eq_or_ne φ 0 with rfl | h0
  · exact ⟨1, one_mem _, by simpa using hx⟩
  have : gen W.toSubring {φ⁻¹} ≤ fraction_ring_representation (den W U φ) _ fun _ a => a.1 :=
    gen_le_iff.2 ⟨fun a ha => ⟨1, one_mem _, by simpa using algebra_map_mem_adjoin_phi ha⟩, Set.singleton_subset_iff.2
      ⟨φ, ⟨mem_adic_subring, ring_hom_preserves_one_discriminant_height_main h0 h h'⟩, by simp [h0]⟩⟩
  exact (integral_element_cleared_by_submonoid (den W U φ) (fun _ a => a.1) (fun d hd => this hd) (mem_adjoin_iff_isIntegral_valuation_ring_axioms.1 hx)).imp
    fun s a => ⟨a.1, integral_implies_mem_adic_subring a.2⟩

theorem inv_f_eq : center_subring W f⁻¹ U = center_subring W f U := by rw [center_subring, center_subring, inv_inv, Set.pair_comm]

theorem mem_iff_exists_s (h : φ ∈ U) : x ∈ center_subring W φ U ↔ ∃ s ∈ den W U φ, s * x ∈ integral_closure_gen_valuation_ring_axioms W.toSubring φ := by
  refine ⟨fun hx => (Subring.closure_le (t := fraction_ring_representation (den W U φ) _ fun _ a => a.1)).2 ?_ hx,
    fun ⟨s, a, b⟩ => Subring.subset_closure ⟨φ, .inl rfl, h, s, a.1, a.2, b⟩⟩
  rintro y ⟨ψ, rfl | rfl, h', s, a, b, c⟩
  · exact ⟨s, ⟨a, b⟩, c⟩
  obtain ⟨t, tsum_power_series, ht⟩ := swap h h' a
  obtain ⟨r, multiply_by_function_linear_map, hr⟩ := swap h h' c
  refine ⟨r * (t * s), mul_mem multiply_by_function_linear_map ⟨ht, by rw [map_mul, tsum_power_series.2, b, mul_one]⟩, ?_⟩
  rw [show r * (t * s) * y = t * (r * (s * y)) by ring]
  exact mul_mem tsum_power_series.1 hr

theorem adic_subring_le (h : φ ∈ U) : integral_closure_gen_valuation_ring_axioms W.toSubring φ ≤ center_subring W φ U := fun _ hx =>
  (mem_iff_exists_s h).2 ⟨1, one_mem _, by simpa using hx⟩

variable (W f U) in
theorem indicator_one : ∃ φ ∈ U, φ ∈ ({f, f⁻¹} : Set L) ∧ ∀ T, center_subring W f T = center_subring W φ T :=
  (U.mem_or_inv_mem f).elim (fun h => ⟨f, h, .inl rfl, fun _ => rfl⟩) fun h =>
    ⟨f⁻¹, h, .inr rfl, fun _ => inv_f_eq.symm⟩

theorem algebraMap_mem_2 {a : K} (h : a ∈ W) : algebraMap K L a ∈ center_subring W f U := by
  obtain ⟨φ, hφ, -, e⟩ := indicator_one W U f
  exact e U ▸ adic_subring_le hφ (algebra_map_mem_adjoin_phi h)

theorem subset_U (hU : weighted_homogeneous_support_condition W U) : center_subring W f U ≤ U.toSubring := fun x hx => by
  obtain ⟨φ, hφ, -, e⟩ := indicator_one W U f
  obtain ⟨s, a, b⟩ := (mem_iff_exists_s hφ).1 (e U ▸ hx)
  have := (U.valuation_le_one_iff _).2 (adic_subring_le_valuation_ring hU hφ b)
  rwa [map_mul, a.2, one_mul, U.valuation_le_one_iff] at this

theorem valuation_ring_unit_inverse (hx : x ∈ center_subring W f U) (h : U.valuation x = 1) : x⁻¹ ∈ center_subring W f U := by
  obtain ⟨φ, hφ, -, e⟩ := indicator_one W U f
  obtain ⟨s, a, b⟩ := (mem_iff_exists_s hφ).1 (e U ▸ hx)
  have x0 : x ≠ 0 := fun z => by simp [z] at h
  exact e U ▸ (mem_iff_exists_s hφ).2 ⟨s * x, ⟨b, by rw [map_mul, a.2, h, mul_one]⟩, by simpa [x0] using a.1⟩

theorem integral_element_in_valuation_ring_adic_subring_valuation (hx : IsIntegral (center_subring W f U) x) : x ∈ center_subring W f U := by
  obtain ⟨φ, hφ, -, e⟩ := indicator_one W U f
  rw [e U] at hx ⊢
  exact (mem_iff_exists_s hφ).2 ((integral_element_cleared_by_submonoid (den W U φ) (fun _ a => a.1) (fun d hd => (mem_iff_exists_s hφ).1 hd) hx).imp
    fun s a => ⟨a.1, integral_implies_mem_adic_subring a.2⟩)

theorem valuation_comparison_via_inclusion (hU : weighted_homogeneous_support_condition W U) (h : ∀ y ∈ center_subring W f U, y ∈ U') (hx : x ∈ center_subring W f U) (h' : U'.valuation x < 1) :
    U.valuation x < 1 := lt_of_le_of_ne ((U.valuation_le_one_iff _).2 (subset_U hU hx)) fun e =>
  h'.ne (ring_hom_preserves_one_discriminant_height_main (fun z => by simp [z] at e) (h _ hx) (h _ (valuation_ring_unit_inverse hx e)))

theorem valuation_ring_equality_criterion (hU : weighted_homogeneous_support_condition W U) (hU' : weighted_homogeneous_support_condition W U') : center_subring W f U = center_subring W f U' ↔
    ∀ x ∈ center_subring W f U, x ∈ U' ∧ (U.valuation x < 1 → U'.valuation x < 1) := by
  refine ⟨fun e x hx => ⟨subset_U hU' (e.le hx), valuation_comparison_via_inclusion hU' (fun y hy => subset_U hU (e.ge hy)) (e.le hx)⟩,
    fun h => ?_⟩
  obtain ⟨φ, hφ, -, e⟩ := indicator_one W U f
  rw [e] at h
  have hφ' := (h φ (adic_subring_le hφ mem_adic_subring)).1
  have : den W U φ = den W U' φ := Submonoid.ext fun s => and_congr_right fun hs => by
    rw [← ((U.valuation_le_one_iff _).2 (adic_subring_le_valuation_ring hU hφ hs)).not_lt_iff_eq,
      ← ((U'.valuation_le_one_iff _).2 (adic_subring_le_valuation_ring hU' hφ' hs)).not_lt_iff_eq]
    exact not_congr ⟨(h s (adic_subring_le hφ hs)).2, valuation_comparison_via_inclusion hU (fun y hy => (h y hy).1) (adic_subring_le hφ hs)⟩
  ext y
  rw [e, e, mem_iff_exists_s hφ, mem_iff_exists_s hφ', this]

theorem valuation_ring_monotone_in_element (hU : weighted_homogeneous_support_condition W U) (h : φ ∈ center_subring W f U) : center_subring W φ U ≤ center_subring W f U := fun y hy => by
  have : integral_closure_gen_valuation_ring_axioms W.toSubring φ ≤ center_subring W f U := fun z hz => integral_element_in_valuation_ring_adic_subring_valuation (is_integral_of_le_subring
    (gen_le_iff.2 ⟨fun _ => algebraMap_mem_2, Set.singleton_subset_iff.2 h⟩) (mem_adjoin_iff_isIntegral_valuation_ring_axioms.1 hz))
  obtain ⟨s, a, b⟩ := (mem_iff_exists_s (subset_U hU h)).1 hy
  have s0 : s ≠ 0 := fun z => by simpa [z] using a.2
  simpa [s0] using mul_mem (valuation_ring_unit_inverse (this a.1) a.2) (this b)

theorem approximation_by (hU : weighted_homogeneous_support_condition W U) (hx : x ∈ U) (h : ¬ row_op_closed_property K U x) :
    ∃ a ∈ W, U.valuation (x - algebraMap K L a) < 1 := by
  obtain ⟨a, ha⟩ := not_forall.1 fun c => h ⟨hx, c⟩
  refine ⟨a, (hU a).1 ?_, not_le.1 ha⟩
  simpa using U.sub_mem hx ((U.valuation_le_one_iff _).1 (not_le.1 ha).le)

theorem torsion_point_exponential {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [transcendence_cone_data k F] {t : F}
    (h : Transcendental k t) : ∃ P : place_type_measure_minkowski_constructions k F, ¬ P.1 t ≤ 1 := by
  obtain ⟨P, hP⟩ := exists_place_over_prime (k := k) (t := t⁻¹) (fun c => h (by simpa using c.inv)) 0
  have t0 : t ≠ 0 := fun e => h (e ▸ isAlgebraic_zero)
  rw [map_zero, sub_zero, map_inv₀, inv_lt_one₀ (by simpa [zero_lt_iff] using t0)] at hP
  exact ⟨P, hP.not_ge⟩

end bounded_height_framework.filter_structure_shift_lift_convexity.adic_subring_valuation
