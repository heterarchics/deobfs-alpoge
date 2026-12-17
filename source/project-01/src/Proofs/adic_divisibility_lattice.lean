import Proofs.abelian_smooth_model
import Proofs.galois_submodule_factorization
import Proofs.span_descent_fixed_points

namespace matrix_quadratic_forms_2

open galois_stabilizer_spec NumberField ring_automorphism_lifting.K vanishing_ideal_cone_geometry Matrix

variable {g k q n r s : ℕ} {F F' : V (Fin g) → ℂ}

section
variable {Γ : Subgroup (RingAut ℂ)} {X : shimura_data_matrix_quadratic_forms g k Γ} {σ : Γ} {a a' : pair_of_rational_vectors (Fin g)}

private theorem equivariant_map_preservation (hq : Even q) (h' : is_periodic_function_matrix_quadratic_forms X.Ω X.lattice q F')
    (c : conjugation_compatibility_matrix_quadratic_forms σ.1 (X.action σ) F F') (n₀ : n ≠ 0) (ha : n • a ∈ X.lattice) (h : row_op_closed_property (X.action σ) n a a') :
    σ.1 (F (replace_form a)) = F' (replace_form a') := by
  have n₁ : 2 * n ≠ 0 := by positivity
  obtain ⟨x, hx⟩ := X.exists_equiv_data σ n₁ a
  obtain ⟨l, hl, rfl⟩ := h.torsion_bound_p_ne_3 (hx.mono n₁ (dvd_mul_left _ _)) n₀
  obtain ⟨z, hz⟩ := X.pairing_is_integer_on_lattice_matrix_quadratic_forms hl (h.approx_scalar_transfer n₀ ha)
  obtain ⟨q, rfl⟩ := hq
  rw [X.equivariance_from_automorphic h' c n₀ ha hx, ← congrFun (h'.2 _ (nsmul_mem hl n)) (replace_form a'), sqrt_eight_lambda_eta, eval_additive_on_positive_definite_manifold, sym_via_eval, pairing_smul_left_nat,
    ← pairing_smul_right_nat, hz, approximation_hypotheses_valuation_definitions.ex_periodic_mod_two (t := 0) (q * z) (by push_cast; ring), approximation_hypotheses_valuation_definitions.ex_zero, one_mul]

private theorem continuous_vanishing_on_lattice (hr : 2 ≤ r) (h : Continuous F)
    (z : ∀ (j : ℕ) a, r ^ j • a ∈ X.lattice → F (replace_form a) = 0) : F = 0 := by
  refine h.ext_on (s := {x | F x = 0}) (Metric.dense_iff.2 fun x ε ε₀ => ?_) continuous_zero fun _ => id
  have k₀ : (0 : ℝ) < k := Nat.cast_pos.2 X.ne_zero.bot_lt
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (k / ε) (Nat.one_lt_cast.2 hr : (1 : ℝ) < r)
  have m₀ : (0 : ℝ) < r ^ j := by positivity
  have key (y : ℝ) : dist ((r ^ j : ℝ)⁻¹ * (k * ⌊r ^ j / k * y⌋)) y < ε := by
    rw [dist_comm, Real.dist_eq, show y - _ = k / r ^ j * Int.fract (r ^ j / k * y) by rw [Int.fract]; field_simp,
      abs_of_nonneg (mul_nonneg (by positivity) (Int.fract_nonneg _))]
    exact (mul_lt_of_lt_one_right (by positivity) (Int.fract_lt_one _)).trans ((div_lt_comm₀ ε₀ m₀).1 hj)
  refine ⟨_, ?_, z j (((r ^ j : ℕ) : ℚ)⁻¹ • k • pair_to_element_conversion (fun i => ⌊r ^ j / k * x.1 i⌋, fun i => ⌊r ^ j / k * x.2 i⌋))
    (by rw [smul_inv_smul_2 (by positivity)]; exact X.exponent _ (pair_maps_into_lattice _))⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  constructor <;> exact (dist_pi_lt_iff ε₀).2 fun i => by simpa [replace_form, pair_to_element_conversion] using key _

end

variable {K : field_structure_def} [NumberField K] {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {X : shimura_data_matrix_quadratic_forms g k (galois_stabilizer_spec.stabilizer_of_fixed_point (e '' K))} {p : ℕ} [Fact p.Prime]
  {ι : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p}

private theorem existence_of_invariant_subspace_decomposition (s₀ : s ≠ 0) (hs : Even s) (cont : X.n_torsion_finiteness_condition e) {κ : ℂ} (infinite_place_coefficient_data : κ ≠ 0)
    (hκ : ∀ a, κ * relation_data_fast_growing_bounds_algebraic X.Ω (replace_form a) ∈ (padic_integral_closure ι).toSubring.map e) : ∃ (n : ℕ) (Φ : Fin n → V (Fin g) → ℂ),
      (∀ i, is_periodic_function_matrix_quadratic_forms X.Ω X.lattice (s ^ 2) (Φ i) ∧ (∀ σ, conjugation_compatibility_matrix_quadratic_forms σ.1 (X.action σ) (Φ i) (Φ i)) ∧
        ∀ a, Φ i (replace_form a) ∈ (padic_integral_closure ι).toSubring.map e) ∧
      eigenvalue_eigenspace_submodule X.Ω X.lattice (s ^ 2) ≤ Submodule.span ℂ (Set.range Φ) := by
  classical
  obtain ⟨ρ, conj, ring_hom_commutes_with_aeval_valuation_transfer_blowup_scaling⟩ := X.galois_representative_exists s₀ hs
  obtain ⟨ε, hε⟩ := lattice_reindexing_linear_maps.K.exists_rational_lift_of_complex_ex e
  let G (b : {b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) (s * k) // lattice_rationality_condition X.lattice s (project_to_tail b)}) : eigenvalue_eigenspace_submodule X.Ω X.lattice (s ^ 2) :=
    κ • ⟨_, X.lattice_function_congruence_even hs b.2⟩
  have span : eigenvalue_eigenspace_submodule X.Ω X.lattice (s ^ 2) ≤ Submodule.span ℂ (Set.range fun b => (G b).1) := fun F h => by
    obtain ⟨c, c₀, rfl, -⟩ := X.theta_series_decomposition_even s₀ hs h
    refine sum_mem fun b _ => ?_
    by_cases d : lattice_rationality_condition X.lattice s (project_to_tail b)
    · exact Submodule.smul_mem _ _ ((Submodule.smul_mem_iff _ infinite_place_coefficient_data).1 (Submodule.subset_span ⟨⟨b, d⟩, rfl⟩))
    · rw [c₀ b d, zero_smul]
      exact zero_mem _
  have root (t : ℚ) : ε t ∈ padic_integral_closure ι := ((pow_eq_one_iff_of_nonneg (norm_nonneg _) (n := 2 * t.den) (by
    positivity)).1 (by
      rw [← norm_pow, ← map_pow, show ε t ^ _ = 1 from e.injective (by
        rw [map_pow, hε, map_one, ← zpow_natCast, ← ex_mul_pow, approximation_hypotheses_valuation_definitions.ex_periodic_mod_two (t := 0) t.num (by
          push_cast
          rw [Rat.cast_def]
          field_simp
          ring), approximation_hypotheses_valuation_definitions.ex_zero]), map_one, norm_one])).le
  choose y y₁ y₂ using fun b a => show (G b).1 (replace_form a) ∈ (padic_integral_closure ι).toSubring.map e by
    convert mul_mem (show _ ∈ Subring.map e _ from ⟨_, root (cross_term_matrix (project_to_tail b.1) (s • a)), rfl⟩) (hκ (s • a + project_to_tail b.1)) using 1
    rw [hε, mul_left_comm, eval_additive_on_positive_definite_manifold, ← Complex.ofReal_ratCast, ← sym_via_eval, eval_smul_nat]
    simp [G, embed_option_sigma, sqrt_eight_lambda_eta]
  have N₀ : s ^ 2 * k ^ 2 ≠ 0 := by have := X.ne_zero; positivity
  choose a a₁ a₂ using fun b => show ∃ a, (s ^ 2 * k ^ 2) • a ∈ X.lattice ∧ (G b).1 (replace_form a) ≠ 0 by
    by_contra! h
    exact smul_ne_zero infinite_place_coefficient_data (theta_nonvanishing_matrix_quadratic_forms_2 X.symm_implies s₀ _) (X.vanishing_from_theta_galois_modular s₀ hs (G b).2 h)
  obtain ⟨S, hS⟩ := cont (2 * (s ^ 2 * k ^ 2) ^ 2) (by positivity)
  let L := IntermediateField.adjoin ℚ (S ∪ Set.range fun b => y b (a b) : Set algebraic_closure_Q_galois_stabilizer_arithmetic)
  have : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_adjoin fun x _ =>
    ((AlgebraicClosure.isAlgebraic ℚ).1 x).isIntegral
  have : NumberField L := {}
  obtain ⟨ω, low, orbit, fix⟩ := number_field_embedding_conjugate_element (e.comp (algebraMap L algebraic_closure_Q_galois_stabilizer_arithmetic)) (le_max_left _ _) (le_max_right _ _)
  obtain ⟨m, -, t, ht⟩ := galois_module_span_decomposition (Γ := galois_stabilizer_spec.stabilizer_of_fixed_point (e '' K))
    ((Set.encard_le_encard (by rintro _ ⟨σ, rfl⟩; exact ⟨_, rfl⟩)).trans orbit)
  replace ht := fun b => ht _ (fun σ => ρ σ) (fun σ τ w => by rw [map_mul]; rfl) ring_hom_commutes_with_aeval_valuation_transfer_blowup_scaling (G b) fun σ h => by
    have unit_product_from_list := hS σ fun z m => fix _ h ⟨z, IntermediateField.subset_adjoin _ _ (.inl m)⟩
    obtain ⟨d, -, hd⟩ := X.theta_series_eigenvalue_existence s₀ hs unit_product_from_list
    have q : ρ σ (G b) = (σ.1 κ * d / κ) • G b := Subtype.ext (X.equivariant_target_uniqueness_theta_series_lattice_action_3 (ρ σ (G b)).2
      ((σ.1 κ * d / κ) • G b).2 (conj σ _) (by simpa [G, smul_smul, infinite_place_coefficient_data] using (hd _ b.2).smul κ))
    have v := X.equivariance_from_automorphic (ρ σ (G b)).2 (conj σ _) N₀ (a₁ b) (unit_product_from_list _ (by
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, sq (_ * _), ← mul_assoc, mul_nsmul,
        smul_inv_smul_2 (by positivity)]
      exact a₁ b))
    have u : σ.1 (e (y b (a b))) = e (y b (a b)) :=
      fix _ h ⟨_, IntermediateField.subset_adjoin _ _ (.inr ⟨b, rfl⟩)⟩
    rw [y₂] at u
    rw [q, u] at v
    exact q.trans (by rw [(mul_eq_right₀ (a₂ b)).1 v.symm, one_smul])
  have scale (Ψ : eigenvalue_eigenspace_submodule X.Ω X.lattice (s ^ 2)) (h : ∀ a, IsAlgebraic ℚ (Ψ.1 (replace_form a))) :
      ∃ N : ℕ, N ≠ 0 ∧ ∀ a, N * Ψ.1 (replace_form a) ∈ (padic_integral_closure ι).toSubring.map e := by
    choose z hz using fun a => algebraic_element_in_image_matrix_quadratic_forms e (h a)
    have : z ∈ Submodule.span algebraic_closure_Q_galois_stabilizer_arithmetic (Set.range y) := by
      refine span_descent_along_embedding e ?_
      rw [show e ∘ z = LinearMap.funLeft ℂ ℂ replace_form Ψ.1 from funext hz]
      refine Submodule.mem_comap.1 (Submodule.span_le.2 ?_ (span Ψ.2))
      rintro _ ⟨b, rfl⟩
      exact Submodule.mem_comap.2 (Submodule.subset_span ⟨_, ⟨b, rfl⟩, funext (y₂ b)⟩)
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 this
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (∑ b, ‖ι (c b)‖) (galois_stabilizer_arithmetic.padic_norm_roots_of_unity.base_greater_than_one (p := p))
    refine ⟨p ^ j, pow_ne_zero _ (Fact.out : p.Prime).ne_zero, fun a => ⟨(p ^ j : ℕ) * (∑ b, c b • y b) a, ?_, by
      rw [map_mul, map_natCast, hz]⟩⟩
    change _ ∈ padic_integral_closure ι
    rw [Finset.sum_apply, Finset.mul_sum]
    refine sum_mem fun b _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc]
    refine mul_mem (padic_integral_closure_membership.2 ?_) (y₁ b a)
    rw [map_mul, map_natCast, norm_mul, Nat.cast_pow, norm_pow, galois_stabilizer_arithmetic.padic_norm_roots_of_unity.norm_p_eq_inv_p_padic_norm_bounds_and_embeddings, inv_pow,
      inv_mul_le_one₀ (pow_pos (one_pos.trans galois_stabilizer_arithmetic.padic_norm_roots_of_unity.base_greater_than_one) _)]
    exact (Finset.single_le_sum (fun b _ => norm_nonneg (ι (c b))) (Finset.mem_univ b)).trans hj.le
  choose N N₁ N₂ using fun x : _ × Fin m => scale (∑ j, (t j).1 ω ^ (x.2 : ℕ) • ρ (t j) (G x.1)) fun a' => by
    rw [Submodule.coe_sum, Finset.sum_apply]
    refine Finset.sum_induction _ _ (fun _ _ => IsAlgebraic.add) isAlgebraic_zero fun j _ =>
      ((low.map _).extension_is_algebraic.pow _).mul ?_
    obtain ⟨n, n₀, h⟩ := X.bounded_element_in_closure a'
    obtain ⟨u, u₁, sum_problem_instance_parameters⟩ := X.action_relation_lattice_preservation (t j) (n := 2 * n) (by positivity) a'
    rw [← X.equivariance_from_automorphic (ρ _ (G x.1)).2 (conj _ _) n₀ (sum_problem_instance_parameters n h) u₁, ← y₂]
    exact ((AlgebraicClosure.isAlgebraic ℚ).1 _).algHom ((t j).1.toRingHom.comp e).toRatAlgHom
  refine ⟨_, (fun x => ((N x : ℂ) • ∑ j, (t j).1 ω ^ (x.2 : ℕ) • ρ (t j) (G x.1)).1) ∘ (Fintype.equivFin _).symm,
    (Fintype.equivFin _).surjective.forall.2 fun x => ?_, span.trans (Submodule.span_le.2 ?_)⟩
  · rw [Function.comp_apply, Equiv.symm_apply_apply]
    refine ⟨Subtype.prop (p := (· ∈ eigenvalue_eigenspace_submodule X.Ω X.lattice (s ^ 2))) _, fun σ => ?_, N₂ x⟩
    convert conj σ _ using 2
    rw [ring_hom_commutes_with_aeval_valuation_transfer_blowup_scaling, map_natCast]
    exact congrArg _ ((ht x.1).1 x.2 σ).symm
  rintro _ ⟨b, rfl⟩
  rw [(Fintype.equivFin _).symm.surjective.range_comp]
  refine Submodule.mem_comap (f := Submodule.subtype _).1 (Submodule.span_le.2 ?_ (ht b).2)
  rintro _ ⟨i, rfl⟩
  exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℂ).2 (N₁ (b, i)))).1
    (Submodule.mem_comap.2 (Submodule.subset_span ⟨(b, i), rfl⟩))

theorem p_adic_divisibility_main_result_wrapper : p_adic_divisibility_theorem := by
  rintro K _ e g k X w E r s π hr s₀ hs join_adjoin_refinement galois_fixed_matrix_entries cont ⟨κ, infinite_place_coefficient_data, hκ⟩
  have r₀ (j) : r ^ j ≠ 0 := by positivity
  have lift (γ : stabilizer_of_intermediate_field K) : ∃ σ : galois_stabilizer_spec.stabilizer_of_fixed_point (e '' K), ∀ z, σ.1 (e z) = e (γ.1 z) :=
    (group_action_lifting.T.over_morphism_nonempty e γ.1).elim fun σ h => ⟨⟨σ, by rintro _ ⟨x, m, rfl⟩; rw [h, γ.2 x m]⟩, h⟩
  have fix {d F} (hd : Even d) (h : is_periodic_function_matrix_quadratic_forms X.Ω X.lattice d F) (c : ∀ σ, conjugation_compatibility_matrix_quadratic_forms σ.1 (X.action σ) F F) {j a}
      (ha : r ^ j • a ∈ X.lattice) {z} (hz : F (replace_form a) = e z) (γ : stabilizer_of_intermediate_field K) (f : p_adic_power_condition E.e 1 γ.1) : γ.1 z = z := by
    obtain ⟨σ, hσ⟩ := lift γ
    refine e.injective ((hσ z).symm.trans (hz ▸ equivariant_map_preservation hd h (c σ) (r₀ j) ha (galois_fixed_matrix_entries σ _ hσ f (j + j) _ ?_)))
    rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, pow_add, mul_nsmul, smul_inv_smul_2 (r₀ j)]
  refine ⟨?_, fun d F hd h c j a ha z hz lt => ?_⟩
  · obtain ⟨n, Φ, hΦ, span⟩ := existence_of_invariant_subspace_decomposition s₀ hs cont infinite_place_coefficient_data hκ
    have ev := hs.pow_of_ne_zero two_ne_zero
    choose v v₁ v₂ using fun (t : {a // ∃ j, r ^ j • a ∈ X.lattice}) i => (hΦ i).2.2 t
    obtain ⟨m, A, B, rat, back, dual⟩ := existence_of_matrix_factorization_with_ring_membership E e v₁ (fun γ ⟨a, j, ha⟩ => by
      obtain ⟨σ, hσ⟩ := lift γ
      obtain ⟨a', h⟩ := X.exists_equiv_data σ (r₀ j) a
      exact ⟨⟨a', j, h.approx_scalar_transfer (r₀ j) ha⟩, funext fun i => e.injective (by
        rw [Function.comp_apply, ← hσ, v₂, v₂, equivariant_map_preservation ev (hΦ i).1 ((hΦ i).2.1 σ) (r₀ j) ha h])⟩)
      fun γ f t i => t.2.elim fun _ ha => fix ev (hΦ i).1 (hΦ i).2.1 ha (v₂ t i).symm γ f
    have form (l) : ∑ i, e (A l i) • Φ i ∈ eigenvalue_eigenspace_submodule X.Ω X.lattice (s ^ 2) :=
      sum_mem fun i _ => Submodule.smul_mem _ _ (hΦ i).1
    have val (l t) : e ((A *ᵥ v t) l) = (∑ i, e (A l i) • Φ i) (replace_form t) := by simp [mulVec, dotProduct, v₂]
    refine ⟨m, _, ⟨form, fun l j a ha => ⟨_, (back ⟨a, j, ha⟩).2 l, val _ _⟩, fun F h => ?_⟩, fun σ l =>
      Finset.sum_induction _ (fun F => conjugation_compatibility_matrix_quadratic_forms σ.1 (X.action σ) F F) (fun _ _ => .add)
        (fun _ => ⟨1, one_ne_zero, fun _ _ => map_zero _⟩) fun i _ => ?_⟩
    · generalize hψ : (fun l => ∑ i, e (A l i) • Φ i) = ψ
      simp only [congrFun hψ] at form val ⊢
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ (v := ψ)).1 (Submodule.span_le.2 (by
        rintro _ ⟨i, rfl⟩
        refine (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨fun l => e (B i l), sub_eq_zero.1
          (continuous_vanishing_on_lattice (X := X) hr (sub_mem (sum_mem fun l _ => Submodule.smul_mem _ _ (form l))
            (show _ ∈ eigenvalue_eigenspace_submodule _ _ _ from (hΦ i).1)).1.continuous_2 fun j a ha => ?_)⟩
        rw [Pi.sub_apply, ← v₂ ⟨a, j, ha⟩, ← (back _).1, mulVec, dotProduct, map_sum]
        simp [val]) (span h))
      exact ⟨c, rfl, fun q => dual c fun t => t.2.elim fun j ha => by
        simpa only [dotProduct, Function.comp, val, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using q j _ ha⟩
    · simpa only [σ.2 _ ⟨_, rat l i, rfl⟩] using ((hΦ i).2.1 σ).smul (e (A l i))
  obtain ⟨u, hu⟩ := galois_stabilizer_arithmetic.padic_norm_roots_of_unity.padic_norm_property_padic_norm_roots_of_unity K E.p E.e z (fix hd h c ha hz)
  have val {a : K} : a ∈ germ_image_set w ↔ ‖E.e a‖ ≤ 1 := axiom_bundle.valuation_integrality_spectral.valuation_span_power_bound_generic_point_valuation ⟨E.p, E.e, E.above⟩
  obtain ⟨b, hb⟩ : (show germ_image_set w from π) ∣ ⟨u, val.2 (hu ▸ lt.le)⟩ := by
    rw [← Ideal.mem_span_singleton, ← Irreducible.maximalIdeal_eq (R := germ_image_set w) join_adjoin_refinement]
    refine fun q => q.exists_right_inv.elim fun b hb => (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) lt
      (val.1 b.2)).ne ?_
    rw [hu, ← norm_mul, ← map_mul, show (u : algebraic_closure_Q_galois_stabilizer_arithmetic) * _ = 1 from congrArg (fun x : germ_image_set w => ((x : K) : algebraic_closure_Q_galois_stabilizer_arithmetic)) hb,
      map_one, norm_one]
  refine ⟨z / (π : K), padic_integral_closure_membership.2 ?_, by rw [map_div₀, hz]⟩
  rw [map_div₀, norm_div, hu, show (u : algebraic_closure_Q_galois_stabilizer_arithmetic) = (π : K) * (b : K) from congrArg (fun x : germ_image_set w => ((x : K) : algebraic_closure_Q_galois_stabilizer_arithmetic)) hb,
    map_mul, norm_mul]
  exact div_le_one_of_le₀ (mul_le_of_le_one_right (norm_nonneg _) (val.1 b.2)) (norm_nonneg _)

end matrix_quadratic_forms_2
