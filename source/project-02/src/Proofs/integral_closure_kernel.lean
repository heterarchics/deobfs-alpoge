import Proofs.flat_valuation_approximation
import Proofs.poly_derivative_rules

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_integral_closure
open valuation_derivation_degree.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [transcendence_cone_data K L]
  {W : ValuationSubring K} [H : valuation_system_axioms W] {f x y z : L} {U U' : ValuationSubring L} {b b' : tower_solution L W} {V : lifted_valuation L W}
  {m : ℕ} {Q : Fin m → place_type_measure_minkowski_constructions K L} (ν : counting_bound_axioms W f Q)

theorem adjoin_subset_of_integral_closure (hz : z ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f) : gen W.toSubring {f, z} ≤ integral_closure_gen_valuation_ring_axioms W.toSubring f :=
  gen_le_iff.2 ⟨fun _ => algebra_map_mem_adjoin_phi, by rintro _ (rfl | rfl); exacts [mem_adic_subring, hz]⟩

include ν in
theorem flat_data_structure.index_one_index_type_constructors_3 {a : W} (c : flat_data_structure f z b a) : ∃ r ∈ gen W.toSubring {f, z}, b.ring.valuation r = 1 ∧
    ∀ x ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f, r * x ∈ gen W.toSubring {f, z} := by
  obtain ⟨s, h1, h2⟩ := H.h.finite K L W H.rat f ν.tr
  set A := gen W.toSubring {f, z}
  have AB : A ≤ integral_closure_gen_valuation_ring_axioms W.toSubring f := adjoin_subset_of_integral_closure c.mem
  have theta_series_lie_algebra : A ≤ b.ring.toSubring := fun x hx => subset_U ν.tr (valuation_subring_from_ball b) (integral_closure_le_valuation_approximation_integral_closure ν.tr (valuation_subring_from_ball b) c.step_update (AB hx))
  have sp (x) : x ∈ Submodule.span A (s : Set L) ↔ x ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · induction h using Submodule.span_induction with
      | mem x h => exact h1 h
      | zero => exact zero_mem _
      | add _ _ _ _ h h' => exact add_mem h h'
      | smul a _ _ h => exact mul_mem (AB a.2) h
    · have := h2 x h
      clear h
      induction this using Submodule.span_induction with
      | mem x h => exact Submodule.subset_span h
      | zero => exact zero_mem _
      | add _ _ _ _ h h' => exact add_mem h h'
      | smul a _ _ h => exact Submodule.smul_mem _ (⟨a, gen_mono_x le_rfl (by simp) a.2⟩ : A) h
  let I : Ideal A := (maximalIdeal b.ring).comap (Subring.inclusion theta_series_lie_algebra)
  have hI (y : A) : y ∈ I ↔ b.ring.valuation (y : L) < 1 := b.ring.valuation_lt_one_iff ⟨y, theta_series_lie_algebra y.2⟩
  have mul {y x : L} (hy : y ∈ A) (l : b.ring.valuation y < 1) (hx : x ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f) :
      y * x ∈ I • Submodule.span A (s : Set L) := Submodule.smul_mem_smul ((hI ⟨y, hy⟩).2 l) ((sp x).2 hx)
  obtain ⟨r, ceiling_quotient_formula, degree_formula_local_embedding_approximation⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup (I := I) (N := 1)
    (N' := Submodule.span A (s : Set L)) ⟨s, rfl⟩ le_rfl fun x hx => by
      obtain ⟨c₀, μ, hμ, u, hu, v, frame_derivative_formula, r, hr, rfl⟩ := c.split ν ((sp x).1 hx)
      exact Submodule.add_mem_sup (Submodule.mem_one.2 ⟨⟨_, algebra_map_mem_gen c₀.2⟩, rfl⟩) (add_mem (add_mem
        (mul (sub_mem (mem_gen_of_mem_set (by simp)) (algebra_map_mem_gen a.2)) c.lt hu) (mul (mem_gen_of_mem_set (by simp)) c.flat_data_z_valuation_lt_one frame_derivative_formula))
        (mul (algebra_map_mem_gen μ.2) ((valuation_algebraMap_lt_one_iff (valuation_subring_from_ball b)).2 hμ) hr))
  refine ⟨r, r.2, by simpa using b.ring.valuation.map_eq_of_sub_lt (x := 1) (by simpa using (hI _).1 ceiling_quotient_formula),
    fun x hx => ?_⟩
  obtain ⟨y, e⟩ := Submodule.mem_one.1 (degree_formula_local_embedding_approximation (Submodule.smul_mem_pointwise_smul x r _ ((sp x).2 hx)))
  exact (show (y : L) = r * x from e) ▸ y.2

theorem transcendental_adjoin_is_top (hf : Transcendental K f) {r : L} (poly_f : r ≠ 0)
    (h : ∀ x ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f, r * x ∈ gen W.toSubring {f, z}) : K⟮f, z⟯ = ⊤ := by
  obtain ⟨-, ⟨V, hV⟩, -, -, -, -, -, k, -⟩ := H.h.closure K L W H.rat f hf
  have le : gen W.toSubring {f, z} ≤ K⟮f, z⟯.toSubring :=
    gen_le_iff.2 ⟨fun a _ => IntermediateField.algebraMap_mem _ a, subset_adjoin _ _⟩
  have (x) (hx : x ∈ V.V) : x ∈ K⟮f, z⟯ := by
    obtain ⟨s, h1, h2, h3⟩ := k V hV x hx
    have s0 : s ≠ 0 := fun e => by simp [e] at h2
    have : r * (s * x) / (r * s) ∈ K⟮f, z⟯ := div_mem (le (h _ h3)) (le (h _ h1))
    rwa [mul_div_mul_left _ _ poly_f, mul_div_cancel_left₀ _ s0] at this
  exact eq_top_iff.2 fun x _ => (V.V.mem_or_inv_mem x).elim (this x) fun e => inv_mem_iff.1 (this _ e)

variable (f z) in
structure monic_kernel_generator_structure (R : Subring K) (G : K[X][Y]) : Prop where
  mem : G ∈ subring_polynomial_lift R
  monic : G.Monic
  degree : G.natDegree = finrank K⟮f⟯ L
  ker : ∀ p, aevalAeval f z p = 0 ↔ G ∣ p
  top : K⟮f, z⟯ = ⊤

theorem exists_coeff_annihilation (hf : Transcendental K f) (hz : z ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f) (top : K⟮f, z⟯ = ⊤) :
    ∃ G, monic_kernel_generator_structure f z W.toSubring G := by
  have := transcendental_finite_dimensional_valuation_derivation_degree hf
  let ψ : K[X] →+* K⟮f⟯ := (aeval (AdjoinSimple.gen K f)).toRingHom
  have hψ (p) : (ψ p : L) = aeval f p := (aeval_algHom_apply K⟮f⟯.val _ p).symm
  have inj : Function.Injective ψ := fun p q e => transcendental_iff_injective.1 hf (by rw [← hψ, ← hψ, e])
  have int : IsIntegral K⟮f⟯ z := .of_finite _ _
  have val (p : K[X][Y]) : aevalAeval f z p = aeval z (p.map ψ) := by
    induction p using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add, ha, hb, Polynomial.map_add, map_add]
    | monomial n a => simp [← C_mul_X_pow_eq_monomial, ← hψ]
  have key (i) : ∃ p : K[X], (∀ j, p.coeff j ∈ W) ∧ ψ p = (minpoly K⟮f⟯ z).coeff i := by
    obtain ⟨q, q_bracket_bound, pm_identity⟩ := hz
    have le : gen W.toSubring {f} ≤ K⟮f⟯.toSubring :=
      gen_le_iff.2 ⟨fun a _ => IntermediateField.algebraMap_mem _ a, subset_adjoin _ _⟩
    let ι : gen W.toSubring {f} →+* K⟮f⟯ := Subring.inclusion le
    have d := Polynomial.map_dvd (algebraMap K⟮f⟯ L) (minpoly.dvd K⟮f⟯ z (p := q.map ι) (by
      rw [aeval_def, eval₂_map]; exact pm_identity))
    rw [Polynomial.map_map] at d
    obtain ⟨y, e⟩ := (lifts_iff_coeff_lifts _).1 (integralClosure.mem_lifts_of_monic_of_dvd_map L q_bracket_bound
      ((minpoly.monic int).map _) d) i
    rw [coeff_map] at e
    obtain ⟨p, p1, p2⟩ := (H.h.closure K L W H.rat f hf).2.2.2.2.2.1 (y : L) y.2
    rw [trace_represented_by_polynomial, show (y : L) = _ from e, Algebra.trace_algebraMap, ← hψ, Subtype.coe_inj, nsmul_eq_mul] at p1
    have n0 : (finrank K⟮f⟯ L : K⟮f⟯) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
    refine ⟨C (finrank K⟮f⟯ L : K)⁻¹ * p, fun j => ?_, ?_⟩
    · rw [coeff_C_mul]
      exact mul_mem (by simpa using H.rat (finrank K⟮f⟯ L : ℚ)⁻¹) (p2 j)
    · rw [map_mul, ← p1]
      simp [ψ, n0]
  obtain ⟨G, e⟩ := (lifts_iff_coeff_lifts (f := ψ) _).2 fun i => (key i).imp fun _ h => h.2
  replace e : G.map ψ = minpoly K⟮f⟯ z := e
  have deg_lex_monomial_order : G.Monic := inj.monic_map_iff.2 (e ▸ minpoly.monic int)
  refine ⟨G, mem_subring_polynomial_lift_iff.2 fun i j => ?_, deg_lex_monomial_order, ?_, fun p => ?_, top⟩
  · obtain ⟨p, p1, p2⟩ := key i
    rw [← e, coeff_map] at p2
    exact inj p2 ▸ p1 j
  · rw [← natDegree_map_eq_of_injective inj, e, ← Field.primitive_element_iff_minpoly_natDegree_eq,
      ← restrictScalars_eq_top_iff (K := K), adjoin_simple_adjoin_simple, top]
  · rw [val, ← map_dvd_map ψ inj deg_lex_monomial_order, e, minpoly.dvd_iff]

variable (f z b) in
structure extended_kernel_data_structure (a : W) (G h : K[X][Y]) : Prop extends flat_data_structure f z b a where
  eqn : monic_kernel_generator_structure f z W.toSubring G
  hmem : h ∈ subring_polynomial_lift W.toSubring
  hunit : b.ring.valuation (aevalAeval f z h) = 1
  denom : ∀ x ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f, aevalAeval f z h * x ∈ gen W.toSubring {f, z}

theorem exists_extended_kernel_data (hb : b.1 ∈ relevant_valuations_set W f) (hr : f ∈ b.ring)
    (hN : ∀ b' ∈ ν.N, b'.center_subring f = b.center_subring f → ∃ a ∈ W, b'.2.to_fin_conversion (b'.1.subgroup_map (f - algebraMap K L a)) = 1) :
    ∃ z a G h, extended_kernel_data_structure f z b a G h := by
  obtain ⟨z, a, c⟩ := flat_data_existence ν hb hr hN
  obtain ⟨r, r1, r2, real_inequality_convexity⟩ := c.index_one_index_type_constructors_3 ν
  obtain ⟨G, hG⟩ := exists_coeff_annihilation ν.tr c.mem (transcendental_adjoin_is_top ν.tr (fun e => by simp [e] at r2) real_inequality_convexity)
  obtain ⟨h, h1, rfl⟩ := exists_scalar_in_valuation_submodule r1
  exact ⟨z, a, G, h, c, hG, h1, r2, real_inequality_convexity⟩

variable {a : W} {G h : K[X][Y]} (c : extended_kernel_data_structure f z b a G h)
include c

theorem extended_kernel_data_structure.map_ne_x : aevalAeval f z h ≠ 0 := fun e => by simpa [e] using c.hunit

theorem extended_kernel_data_structure.integral_closure_in_localization : integral_closure_gen_valuation_ring_axioms W.toSubring f ≤ gen W.toSubring {f, z, (aevalAeval f z h)⁻¹} := fun x hx => by
  have := mul_mem (mem_gen_of_mem_set (s := {f, z, (aevalAeval f z h)⁻¹}) (x := (aevalAeval f z h)⁻¹) (by simp))
    (gen_mono_x le_rfl (by simp [Set.insert_subset_iff]) (c.denom x hx))
  rwa [inv_mul_cancel_left₀ c.map_ne_x] at this

theorem extended_kernel_data_structure.ideal_elements_in_valuation_ring (hf : Transcendental K f) {p : K[X][Y]} (hp : p ∈ subring_polynomial_lift W.toSubring) :
    aevalAeval f z p ∈ b.center_subring f := integral_closure_le_valuation_approximation_integral_closure hf (valuation_subring_from_ball b) c.step_update (adjoin_subset_of_integral_closure c.mem (val_poly_in_subring hp))

theorem extended_kernel_data_structure.ring_b_le_R (hf : Transcendental K f) : gen W.toSubring {f, z, (aevalAeval f z h)⁻¹} ≤ b.center_subring f := by
  have l := integral_closure_le_valuation_approximation_integral_closure hf (valuation_subring_from_ball b) c.step_update
  refine gen_le_iff.2 ⟨fun _ e => l (algebra_map_mem_adjoin_phi e), ?_⟩
  rintro _ (rfl | rfl | rfl)
  exacts [l mem_adic_subring, l c.mem, valuation_ring_unit_inverse hf (valuation_subring_from_ball b) (c.ideal_elements_in_valuation_ring hf c.hmem) c.hunit]

end bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_integral_closure
