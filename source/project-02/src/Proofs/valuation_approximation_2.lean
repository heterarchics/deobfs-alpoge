import Proofs.valuation_subring_heights

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_integral_closure
open valuation_derivation_degree.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false
open scoped WithZero

theorem positive_valuation_bounded_below_by_exponentials {w : ℤᵐ⁰} (h : w ≠ 0) : ∃ n : ℕ, WithZero.exp (-(n : ℤ)) < w := by
  refine ⟨(WithZero.log w).natAbs + 1, ?_⟩
  conv_rhs => rw [← WithZero.exp_log h]
  rw [WithZero.exp_lt_exp]
  omega

theorem approximation_with_transcendental_element (h : combinatorial_structure_probabilistic_independence_bounds_2) {k F : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F] [transcendence_cone_data k F]
    {t : F} (ht : Transcendental k t) {S : Set (place_type_measure_minkowski_constructions k F)} (hS : S.Finite) (α : place_type_measure_minkowski_constructions k F → F) (w : place_type_measure_minkowski_constructions k F → ℤᵐ⁰)
    (hα : ∀ P ∈ S, P.1 t ≤ 1 ∧ P.1 (α P) ≤ 1 ∧ w P ≠ 0) :
    ∃ y, (∀ P : place_type_measure_minkowski_constructions k F, P.1 t ≤ 1 → P.1 y ≤ 1) ∧ ∀ P ∈ S, P.1 (y - α P) < w P := by
  lift S to Finset (place_type_measure_minkowski_constructions k F) using hS
  choose! n hn using fun P (hP : P ∈ S) => positive_valuation_bounded_below_by_exponentials (hα P hP).2.2
  set M : valuation_finsupp_type k F := ∑ P ∈ S, Finsupp.single P (n P : ℤ) with hM
  have M0 : 0 ≤ M := Finset.sum_nonneg fun P _ => Finsupp.single_nonneg.2 (Int.natCast_nonneg _)
  have gram_determinant_properties (P) (hP : P ∈ S) : M P = n P := by
    simp [hM, Finsupp.finset_sum_apply, Finsupp.single_apply, hP]
  obtain ⟨r, hr⟩ : ∃ r : ℕ, 2 * (genus_2 k F : ℤ) + M.degree ≤ r := ⟨_, Int.le_natAbs⟩
  have norm_quotient_bound (P : place_type_measure_minkowski_constructions k F) (hP : P.1 t ≤ 1) : (r • (monomial_weight k t)⁻) P = 0 := by
    have : (monomial_weight k t)⁻ P = 0 := by
      change (-monomial_weight k t ⊔ 0) P = 0
      simpa [valuation_of_element] using (P.valuation_le_one_implies_int_val_nonneg t).2 hP
    simp [this]
  have := transcendental_finite_dimensional_valuation_derivation_degree ht
  have p : (1 : ℤ) ≤ finrank k⟮t⟯ F := Int.ofNat_le.2 finrank_pos
  obtain ⟨y, h1, h2⟩ := (h k F).2 (r • (monomial_weight k t)⁻) (r • (monomial_weight k t)⁻ - M) (sub_le_self _ M0) (by
    rw [map_sub, map_nsmul, transcendental_negative_degree ht, nsmul_eq_mul]; nlinarith) (fun P => if P ∈ S then α P else 0) (fun P => by
    by_cases hP : P ∈ S
    · simpa [hP, norm_quotient_bound P (hα P hP).1, -Finsupp.coe_nsmul] using (hα P hP).2.1
    · simp [hP])
  refine ⟨y, fun P hP => by simpa [norm_quotient_bound P hP, -Finsupp.coe_nsmul] using mem_bounded_iff_valuation_bound.1 h1 P, fun P hP => ?_⟩
  have hP' : P ∈ S := hP
  have := h2 P
  rw [Finsupp.sub_apply, norm_quotient_bound P (hα P hP).1, gram_determinant_properties P hP, zero_sub, Pi.sub_apply, if_pos hP', P.1.map_sub_swap] at this
  exact this.trans_lt (hn P hP)

theorem ev_truncate_congruence {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [transcendence_cone_data k F] (P : place_type_measure_minkowski_constructions k F) {x y : F}
    (hy : P.1 y ≤ 1) (h : P.1 (x - y) < 1) : P.ev x = P.ev y := P.valuation_residue_unique (by
  simpa using P.1.map_add_lt h (P.valuation_sub_algebra_map_lt_one hy))

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [transcendence_cone_data K L]
  {W : ValuationSubring K} [H : valuation_system_axioms W] {f x y z : L} {U U' : ValuationSubring L} {b b' : tower_solution L W} {V : lifted_valuation L W}
  {m : ℕ} {Q : Fin m → place_type_measure_minkowski_constructions K L} (ν : counting_bound_axioms W f Q)

theorem truncation_submodule {S : Set (tower_solution L W)} (hS : S.Finite) (α : ∀ b : tower_solution L W, b.1.residue_field_of_lift) (w : tower_solution L W → ℤᵐ⁰)
    (hα : ∀ b, b.1 ∈ relevant_valuations_set W f → f ∈ b.ring → b.2.1 (α b) ≤ 1 ∧ w b ≠ 0)
    (glue : ∀ b ∈ ν.N, ∀ b' ∈ ν.N, f ∈ b.ring → b.center_subring f = b'.center_subring f → b.2.ev (α b) = b'.2.ev (α b')) :
    ∃ x ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f, ∀ b ∈ S, b.1 ∈ relevant_valuations_set W f → f ∈ b.ring → b.2.1 (b.1.subgroup_map x - α b) < w b := by
  have key (V : lifted_valuation L W) : ∃ y : V.residue_field_of_lift, V ∈ relevant_valuations_set W f → (∀ P : place_type_measure_minkowski_constructions (ResidueField W) V.residue_field_of_lift, P.1 (V.subgroup_map f) ≤ 1 → P.1 y ≤ 1) ∧
      ∀ P, (⟨V, P⟩ : tower_solution L W) ∈ S ∪ ν.N → f ∈ tower_solution.ring ⟨V, P⟩ → P.1 (y - α ⟨V, P⟩) < min (w ⟨V, P⟩) 1 := by
    by_cases hV : V ∈ relevant_valuations_set W f
    · obtain ⟨y, h1, h2⟩ := approximation_with_transcendental_element H.h.construct_jacket_instance (transcendental_residue_image_of_quasi_translation hV)
        (S := {P | (⟨V, P⟩ : tower_solution L W) ∈ S ∪ ν.N ∧ f ∈ tower_solution.ring ⟨V, P⟩})
        (((hS.union ν.N.finite_toSet).preimage sigma_mk_injective.injOn).subset fun _ h => h.1) (fun P => α ⟨V, P⟩)
        (fun P => min (w ⟨V, P⟩) 1) fun P hP => ⟨(mem_valuation_ring_iff_val_le_one_quadratic_adjoin_valuation.1 hP.2).2, (hα ⟨V, P⟩ hV hP.2).1,
          (lt_min (zero_lt_iff.2 (hα ⟨V, P⟩ hV hP.2).2) zero_lt_one).ne'⟩
      exact ⟨y, fun _ => ⟨h1, fun P a b => h2 P ⟨a, b⟩⟩⟩
    · exact ⟨0, fun c => (hV c).elim⟩
  choose y hy using key
  have ev (b) (hb : b ∈ ν.N) (h : f ∈ b.ring) : b.2.ev (y b.1) = b.2.ev (α b) := ev_truncate_congruence _ (hα b (ν.on b hb) h).1
    (((hy b.1 (ν.on b hb)).2 b.2 (.inr hb) h).trans_le (min_le_right _ _))
  obtain ⟨x, hx, e⟩ := (H.h.surjective_cover K L W H.rat f m Q ν).1 y (fun b hb h => (hy b.1 hb).1 _ (mem_valuation_ring_iff_val_le_one_quadratic_adjoin_valuation.1 h).2)
    fun b hb b' hb' h e => by
      rw [ev b hb h, ev b' hb' (membership_preserved_under_equal_residue_field ν.tr (valuation_subring_from_ball b) (valuation_subring_from_ball b') e h), glue b hb b' hb' h e]
  exact ⟨x, hx, fun b hb hc h => e _ hc ▸ ((hy b.1 hc).2 b.2 (.inl hb) h).trans_le (min_le_left _ _)⟩

theorem difference_in_subring_membership (a : W) : f - algebraMap K L a ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f := sub_mem mem_adic_subring (algebra_map_mem_adjoin_phi a.2)

theorem nonvanishing_of_difference_under_valuation (hV : V ∈ relevant_valuations_set W f) (a : W) : V.subgroup_map (f - algebraMap K L a) ≠ 0 :=
  V.valuation_eq_one_iff_unit_map_nonzero.2 ((instance_size_le_iff.2 (sub_mem hV.1 ((V.above _).2 a.2))).antisymm (hV.2 a))

theorem div_by_val_lt_mem_V {a : W} (h : b.ring.valuation (f - algebraMap K L a) < 1) : f ∈ b.ring := by
  simpa using add_mem (instance_size_le_iff.1 h.le) (((valuation_subring_from_ball b) _).2 a.2)

theorem finiteness_of_small_valuation_set (hf : Transcendental K f) (a : W) :
    {b : tower_solution L W | b.1 ∈ relevant_valuations_set W f ∧ b.ring.valuation (f - algebraMap K L a) < 1}.Finite := by
  refine ((finite_valuation_approximation_integral_closure (W := W) hf).biUnion fun V hV => (polys_coeff_ne_one_finite (k := ResidueField W) (nonvanishing_of_difference_under_valuation hV a)).image
    (Sigma.mk V)).subset fun b hb => Set.mem_biUnion hb.1 ⟨b.2, (valuation_lt_one_iff_mem_and_residue_lt_one.1 hb.2).2.ne, rfl⟩

include ν in
theorem away_eval_at_Xk (a : W) (hy : y ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f) (h : ∀ b : tower_solution L W, b.1 ∈ relevant_valuations_set W f →
    b.ring.valuation (f - algebraMap K L a) < 1 → b.2.1 (b.1.subgroup_map y) < b.2.1 (b.1.subgroup_map (f - algebraMap K L a))) :
    ∃ u ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f, ∃ μ : W, W.valuation (μ : K) < 1 ∧ ∃ r ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f,
      y = (f - algebraMap K L a) * u + algebraMap K L μ * r := by
  have ht := difference_in_subring_membership (f := f) a
  set t := f - algebraMap K L a
  have lt (b : tower_solution L W) (hb : b.1 ∈ relevant_valuations_set W f) (c : b.ring.valuation t < 1) :
      b.2.1 (b.1.subgroup_map y / b.1.subgroup_map t) < 1 := by
    rw [map_div₀, div_lt_one₀ (zero_le.trans_lt (h b hb c))]; exact h b hb c
  have eq (b : tower_solution L W) (hb : b.1 ∈ relevant_valuations_set W f) (hr : f ∈ b.ring) (c : ¬ b.ring.valuation t < 1) :
      b.2.1 (b.1.subgroup_map t) = 1 := (valuation_bound_on_subring_element ν.tr hr ht).antisymm (not_lt.1 fun e => c (valuation_lt_one_iff_mem_and_residue_lt_one.2 ⟨integral_closure_mem_V ν.tr hb ht, e⟩))
  obtain ⟨u, hu, e⟩ := (H.h.surjective_cover K L W H.rat f m Q ν).1 (fun V => V.subgroup_map y / V.subgroup_map t) (fun b hb hr => by
    by_cases c : b.ring.valuation t < 1
    · exact (lt b hb c).le
    · rw [map_div₀, eq b hb hr c, div_one]; exact valuation_bound_on_subring_element ν.tr hr hy) fun b hb b' hb' hr e => by
    by_cases c : b.ring.valuation t < 1
    · have h1 := lt b (ν.on b hb) c
      have h2 := lt b' (ν.on b' hb') (valuation_transfer_valuation_approximation_integral_closure ν.tr (valuation_subring_from_ball b) (valuation_subring_from_ball b') e
        (integral_closure_le_valuation_approximation_integral_closure ν.tr (valuation_subring_from_ball b) hr ht) c)
      rw [(b.2.residue_map_eq_zero_iff h1.le).2 h1, (b'.2.residue_map_eq_zero_iff h2.le).2 h2]
    · exact residue_map_unit_div ν.tr hr e hy ht (eq b (ν.on b hb) hr c)
  obtain ⟨μ, hμ, r, hr, e'⟩ := pivot_j_bound ν.tr (sub_mem hy (mul_mem ht hu)) fun V hV => by
    rw [V.red_sub (integral_closure_mem_V ν.tr hV hy) (integral_closure_mem_V ν.tr hV (mul_mem ht hu)), V.cast_zmod_mul (integral_closure_mem_V ν.tr hV ht) (integral_closure_mem_V ν.tr hV hu),
      e V hV, mul_div_cancel₀ _ (nonvanishing_of_difference_under_valuation hV a), sub_self]
  exact ⟨u, hu, μ, hμ, r, hr, by rw [← e']; ring⟩

end bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_integral_closure
