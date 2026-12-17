import Proofs.valuation_axiom_hierarchy

namespace bounded_height_framework.filter_structure_shift_lift_convexity.integral_closure_valuation_correspondence
open valuation_derivation_degree.V IsLocalRing Polynomial IntermediateField Module

section not_algebraically_independent_wrt_bound
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L}

theorem is_integral_of_monic_with_base_coeffs {B : Type} [CommRing B] [Algebra B L] {x : L} {p : L[X]} (m : p.Monic)
    (e : p.eval x = 0) (c : ∀ n, p.coeff n ∈ Set.range (algebraMap B L)) : IsIntegral B x := by
  have : Nontrivial B := (algebraMap B L).domain_nontrivial
  obtain ⟨q, rfl, -, hq⟩ := lifts_and_natDegree_eq_and_monic ((lifts_iff_coeff_lifts (f := algebraMap B L) p).2 c) m
  exact ⟨q, hq, by rwa [eval_map] at e⟩

theorem is_integral_algebra_tower {A B : Type} [CommRing A] [Algebra A L] [CommRing B] [Algebra B L]
    (h : ∀ a, algebraMap A L a ∈ Set.range (algebraMap B L)) {x : L} (hx : IsIntegral A x) : IsIntegral B x := by
  obtain ⟨p, m, e⟩ := hx
  exact is_integral_of_monic_with_base_coeffs (m.map (algebraMap A L)) (by rwa [eval_map]) fun n => by rw [coeff_map]; exact h _

theorem integral_elem_in_valuation_subring_integral_closure_valuation_correspondence {C : Subring L} {U : ValuationSubring L} (h : C ≤ U.toSubring) {x : L} (hx : IsIntegral C x) :
    x ∈ U := by
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (is_integral_algebra_tower (B := U) (fun a => ⟨⟨a.1, h a.2⟩, rfl⟩) hx)
  exact y.2

theorem aeval_in_gen_of_coeffs_in {R : Subring K} {p : K[X]} (c : ∀ n, p.coeff n ∈ R) : aeval f p ∈ gen R {f} := by
  rw [aeval_eq_sum_range]
  refine Subring.sum_mem _ fun i _ => ?_
  rw [Algebra.smul_def]
  exact Subring.mul_mem _ (algebra_map_mem_gen (c i)) (Subring.pow_mem _ (mem_gen_of_mem_set (Set.mem_singleton f)) _)

theorem adjoin_eq_integral_iff [Algebra K[X] L] (e : ∀ q, algebraMap K[X] L q = aeval f q) {x : L} :
    x ∈ integral_closure_gen_valuation_ring_axioms (⊤ : Subring K) f ↔ IsIntegral K[X] x := by
  have : gen (⊤ : Subring K) {f} ≤ (algebraMap K[X] L).range :=
    gen_le_iff.2 ⟨fun a _ => ⟨C a, by rw [e, aeval_C]⟩, fun a ha => ⟨X, by rw [e, aeval_X]; exact ha.symm⟩⟩
  exact ⟨is_integral_algebra_tower fun a => this a.2,
    is_integral_algebra_tower fun q => ⟨⟨_, aeval_in_gen_of_coeffs_in (p := q) fun _ => trivial⟩, (e q).symm⟩⟩

theorem adjoin_W_subset_adjoin_top {x : L} (hx : x ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f) : x ∈ integral_closure_gen_valuation_ring_axioms (⊤ : Subring K) f :=
  is_integral_algebra_tower (fun a => ⟨⟨a.1, gen_mono_x le_top subset_rfl a.2⟩, rfl⟩) (mem_adjoin_iff_isIntegral_valuation_ring_axioms.1 hx)

theorem adjoin_W_implies_in_all_valuations {x : L} (hx : x ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f) : ∀ V ∈ relevant_valuations_set W f, x ∈ V.V := fun V hV =>
  integral_elem_in_valuation_subring_integral_closure_valuation_correspondence (gen_le_iff.2 ⟨fun a ha => (V.above a).2 ha, Set.singleton_subset_iff.2 hV.1⟩) (mem_adjoin_iff_isIntegral_valuation_ring_axioms.1 hx)

theorem exists_scaling_coeff_in_valuation (W : ValuationSubring K) {p : K[X]} (hp : p ≠ 0) :
    ∃ c : K, (∀ i, (C c * p).coeff i ∈ W) ∧ ∃ i, (C c * p).coeff i = 1 := by
  obtain ⟨j, hj, hm⟩ := p.support.exists_max_image (fun i => W.valuation (p.coeff i)) (by simpa using hp)
  have ring_int_embedding : p.coeff j ≠ 0 := mem_support_iff.1 hj
  refine ⟨(p.coeff j)⁻¹, fun i => ?_, j, by simp [ring_int_embedding]⟩
  by_cases hi : i ∈ p.support
  · rw [← W.valuation_le_one_iff, coeff_C_mul, map_mul, map_inv₀]
    exact inv_mul_le_one_of_le₀ (hm i hi) zero_le
  · rw [coeff_C_mul, notMem_support_iff.1 hi, mul_zero]; exact W.zero_mem

variable (W f) in
structure integral_closure_condition_integral_closure_valuation_correspondence (R : ValuationSubring K⟮f⟯) : Prop where
  ex : ∃ V ∈ relevant_valuations_set W f, weighted_homogeneous_support_condition R V.V
  int : ∀ x, (∀ V ∈ relevant_valuations_set W f, x ∈ V.V) → IsIntegral R x

end not_algebraically_independent_wrt_bound

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [transcendence_cone_data K L]
  {W : ValuationSubring K} {f : L}

theorem valuation_set_invariant_under_inverse (h : basic_property_axiom) (hW : ∀ q : ℚ, (q : K) ∈ W) (f : L) : relevant_valuations_set W f⁻¹ = relevant_valuations_set W f := by
  have : ∀ x : L, relevant_valuations_set W x ⊆ relevant_valuations_set W x⁻¹ := fun x V hV => by
    have b := ((h.basic K L W hW).2.2.1 V).2.2.1
    have t := (b x).1 hV
    have x0 : V.subgroup_map x ≠ 0 := fun e => t (e ▸ isAlgebraic_zero)
    refine (b _).2 ?_
    rw [V.red_inv_val_eq_one (V.valuation_eq_one_iff_unit_map_nonzero.1 x0)]
    exact fun c => t (IsAlgebraic.inv_iff.1 c)
  exact (by simpa using this f⁻¹ : relevant_valuations_set W f⁻¹ ⊆ relevant_valuations_set W f).antisymm (this f)

theorem adjoin_top_iff_valuation_bound (f : L) : ∀ x, x ∈ integral_closure_gen_valuation_ring_axioms (⊤ : Subring K) f ↔ ∀ Q : place_type_measure_minkowski_constructions K L, Q.1 f ≤ 1 → Q.1 x ≤ 1 := fun x => by
  refine ⟨fun hx Q hQ => integral_elem_in_valuation_subring_integral_closure_valuation_correspondence (U := Q.1.valuationSubring)
    (gen_le_iff.2 ⟨fun a _ => ?_, Set.singleton_subset_iff.2 hQ⟩) (mem_adjoin_iff_isIntegral_valuation_ring_axioms.1 hx), fun hx => ?_⟩
  · change Q.1 _ ≤ 1
    rcases eq_or_ne a 0 with rfl | a0
    · simp
    · exact (Q.2.2 a a0).le
  · have := iInf_valuationSubring_superset (s := algebraMap K L '' (⊤ : Subring K) ∪ {f})
    refine this.le (Subring.mem_iInf.2 fun O => ?_)
    rcases eq_or_ne O.1 ⊤ with e | e
    · rw [e]; trivial
    · obtain ⟨P, hP⟩ := valuation_subring_gives_place (k := K) O.1 e fun a => O.2 (.inl ⟨a, trivial, rfl⟩)
      exact (hP x).2 (hx P ((hP f).1 (O.2 (.inr rfl))))

theorem valuation_of_aeval_eq_one_integral_closure_valuation_correspondence (h : basic_property_axiom) (hW : ∀ q : ℚ, (q : K) ∈ W) {V : lifted_valuation L W} (hV : V ∈ relevant_valuations_set W f) (p : K[X])
    (c : ∀ n, p.coeff n ∈ W) {i : ℕ} (hi : p.coeff i = 1) : V.V.valuation (aeval f p) = 1 := by
  obtain ⟨-, b, -, b'⟩ := (h.basic K L W hW).2.2.1 V
  obtain ⟨t, b'⟩ := b' f hV
  refine ((V.V.valuation_le_one_iff _).2 ((b' p).2 c)).antisymm ?_
  obtain ⟨a, ha⟩ := b (aeval f p)
  have p0 : aeval f p ≠ 0 := fun e => t ⟨p, fun z => by simp [z] at hi, e⟩
  have v0 : V.V.valuation (aeval f p) ≠ 0 := by simpa using p0
  have h1 : aeval f (C a⁻¹ * p) ∈ V.V := by
    rw [← V.V.valuation_le_one_iff, map_mul, aeval_C, map_mul, map_inv₀, map_inv₀, ← ha, inv_mul_cancel₀ v0]
  have h2 := (V.V.valuation_le_one_iff _).2 ((V.above _).2 ((b' _).1 h1 i))
  rw [coeff_C_mul, hi, mul_one, map_inv₀, map_inv₀, ← ha] at h2
  exact (inv_le_one₀ (zero_lt_iff.2 v0)).1 h2

variable {R : ValuationSubring K⟮f⟯}

theorem coeffs_in_W_from_integral_element (h : basic_property_axiom) (hW : ∀ q : ℚ, (q : K) ∈ W) (g : integral_closure_condition_integral_closure_valuation_correspondence W f R) {p : K[X]} {a : K⟮f⟯}
    (ha : a ∈ R) (e : algebraMap K⟮f⟯ L a = aeval f p) : ∀ n, p.coeff n ∈ W := by
  obtain ⟨V, hV, hR⟩ := g.ex
  exact ((((h.basic K L W hW).2.2.1 V).2.2.2 f hV).2 p).1 (e ▸ (hR a).2 ha)

theorem adjoin_W_char_through_valuations (h : basic_property_axiom) (hW : ∀ q : ℚ, (q : K) ∈ W) (hf : Transcendental K f) (g : integral_closure_condition_integral_closure_valuation_correspondence W f R) :
    ∀ x, x ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f ↔ x ∈ integral_closure_gen_valuation_ring_axioms (⊤ : Subring K) f ∧ ∀ V ∈ relevant_valuations_set W f, x ∈ V.V := fun x => by
  refine ⟨fun hx => ⟨adjoin_W_subset_adjoin_top hx, adjoin_W_implies_in_all_valuations hx⟩, fun ⟨h1, h2⟩ => ?_⟩
  obtain ⟨_, _, _, _, e⟩ := transcendental_fraction_ring_extension hf
  have choice_I2_lower_bound := (adjoin_eq_integral_iff e).1 h1
  have choice_alpha_exponential_bound := g.int x h2
  have e1 := minpoly.isIntegrallyClosed_eq_field_fractions' K⟮f⟯ choice_I2_lower_bound
  have e2 := minpoly.isIntegrallyClosed_eq_field_fractions' K⟮f⟯ choice_alpha_exponential_bound
  refine is_integral_of_monic_with_base_coeffs ((minpoly.monic (choice_I2_lower_bound.tower_top (A := K⟮f⟯))).map (algebraMap K⟮f⟯ L))
    (by rw [eval_map_algebraMap, minpoly.aeval]) fun n => ?_
  have c1 : algebraMap K⟮f⟯ L ((minpoly K⟮f⟯ x).coeff n) = aeval f ((minpoly K[X] x).coeff n) := by
    rw [e1, coeff_map, ← IsScalarTower.algebraMap_apply, e]
  have c2 : (minpoly K⟮f⟯ x).coeff n ∈ R := by rw [e2, coeff_map]; exact ((minpoly R x).coeff n).2
  rw [coeff_map, c1]
  exact ⟨⟨_, aeval_in_gen_of_coeffs_in (R := W.toSubring) (coeffs_in_W_from_integral_element h hW g c2 c1)⟩, rfl⟩

theorem exists_poly_rep_with_coeffs_in_W (h : basic_property_axiom) (hW : ∀ q : ℚ, (q : K) ∈ W) (hf : Transcendental K f) (g : integral_closure_condition_integral_closure_valuation_correspondence W f R) :
    ∀ x ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f, ∃ p, trace_represented_by_polynomial f x p ∧ ∀ n, p.coeff n ∈ W := fun x hx => by
  obtain ⟨_, _, _, _, e⟩ := transcendental_fraction_ring_extension hf
  have := transcendental_finite_dimensional_valuation_derivation_degree hf
  have choice_I2_lower_bound := Algebra.isIntegral_trace (L := K⟮f⟯) ((adjoin_eq_integral_iff e).1 (adjoin_W_subset_adjoin_top hx))
  have choice_alpha_exponential_bound := Algebra.isIntegral_trace (L := K⟮f⟯) (g.int x (adjoin_W_implies_in_all_valuations hx))
  obtain ⟨p, hp⟩ := IsIntegrallyClosed.isIntegral_iff.1 choice_I2_lower_bound
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1 choice_alpha_exponential_bound
  have c : algebraMap K⟮f⟯ L (Algebra.trace K⟮f⟯ L x) = aeval f p := by
    rw [← hp, ← IsScalarTower.algebraMap_apply, e]
  exact ⟨p, c, coeffs_in_W_from_integral_element h hW g (ha ▸ a.2) c⟩

theorem exists_denominator_in_adjoin_integral_closure_valuation_correspondence (h : basic_property_axiom) (hW : ∀ q : ℚ, (q : K) ∈ W) (hf : Transcendental K f) (g : integral_closure_condition_integral_closure_valuation_correspondence W f R) :
    ∀ x, (∀ V ∈ relevant_valuations_set W f, x ∈ V.V) → ∃ p : K[X], (∀ V ∈ relevant_valuations_set W f, V.V.valuation (aeval f p) = 1) ∧
      aeval f p * x ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f := fun x hx => by
  obtain ⟨_, _, _, _, e⟩ := transcendental_fraction_ring_extension hf
  have := transcendental_finite_dimensional_valuation_derivation_degree hf
  obtain ⟨q, q0, hq⟩ := ((IsFractionRing.isAlgebraic_iff K[X] K⟮f⟯ L).2
    (Algebra.IsAlgebraic.isAlgebraic x)).exists_integral_multiple
  obtain ⟨c, hc, i, hi⟩ := exists_scaling_coeff_in_valuation W q0
  have v := fun V (hV : V ∈ relevant_valuations_set W f) => valuation_of_aeval_eq_one_integral_closure_valuation_correspondence h hW hV _ hc hi
  refine ⟨C c * q, v, (adjoin_W_char_through_valuations h hW hf g _).2 ⟨(adjoin_eq_integral_iff e).2 ?_, fun V hV =>
    mul_mem ((V.V.valuation_le_one_iff _).1 (v V hV).le) (hx V hV)⟩⟩
  rw [← e, ← Algebra.smul_def, mul_smul]
  exact hq.smul _

end bounded_height_framework.filter_structure_shift_lift_convexity.integral_closure_valuation_correspondence
