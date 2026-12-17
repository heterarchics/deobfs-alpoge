import Proofs.evaluation_ring_homomorphism
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace height_chain_conjectures.approximation_germ_main.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open E291425 (dual_algebraic_closure_Q hermitian_complex_structure complex_structure_matrix)
open height_chain_conjectures.frame_data_structures (closure_under_ops_analytic_closure_operations algebraically_closed_in_subfield torus_embedding_data)
open scoped Classical
open E291425 (degree_2 surjective_valuation_structure)
set_option maxHeartbeats 800000 in
theorem good_triple_properties_implies_ordering_property : implication_to_ordering_property := fun rational_point_extension δ S f hf u => by
  have st := hensel_derivative_val_one_factorization S hf
  have nat_log_eval := ev_injective_if_algebraic S rational_point_extension hf u
  choose θ hθ using fun j => root_element (ev_ring_homomorphism S j) fun A d a z => S.polynomial_equality_iff_eventually_specialization_equality.2 (((Germ.coe_eq.1 z).and (nat_log_eval j d)).mono fun n x =>
    (x.2 _ (S.specialization_preserves_homogeneity a n) x.1).trans (by rw [ultrafilter_limit_homomorphism.lift_mv_poly, map_zero, trunc_zero_is_zero_approximation_germ_main]))
  have hq : ∀ j A B d, A.IsHomogeneous d → B.IsHomogeneous d → θ j (adjugate_matrix_from_b A B) = RatFunc.C (block_map Φ (ev S j A / ev S j B)) :=
    fun j A B d a b => (hθ j A B d a b).trans (congrArg _ (Germ.coe_div _ _).symm)
  have hc : ∀ j c, θ j (algebraMap S.algebraic_closure_type _ c) = RatFunc.C (block_map Φ fun n => algebraMap dual_algebraic_closure_Q Φ (germ_rep (c : Q) n)) := fun j c => by
    rw [algebra_map_eq_coeff_one, hθ j _ _ 0 (isHomogeneous_C _ _) (isHomogeneous_one _ _), map_one, div_one]; exact congrArg _ (ev_C S j c)
  obtain ⟨O, hO⟩ : ∃ O : IntermediateField S.algebraic_closure_type (dual_basis_structure_galois_valuation_descent S.algebraic_closure_type), ∀ a, a ∈ O ↔ a ∈ cross_ratio_field S.algebraic_closure_type ∧
      ∀ j, ∃ w ∈ bounded_cover_monotone fun n => S.m n j, RatFunc.C w = θ j a :=
    ⟨cross_ratio_field _ ⊓ (⨅ j, ((bounded_cover_monotone fun n => S.m n j).map RatFunc.C).comap (θ j)).toIntermediateField fun c => Subfield.mem_iInf.2
      fun j => ⟨_, mem_bounded_growth_iff_eventually_le.2 fun _ => .of_forall fun n => by rw [height_of_algebra_map_is_zero]; exact Nat.zero_le _, (hc j c).symm⟩,
      fun a => IntermediateField.mem_inf.trans (and_congr_right' Subfield.mem_iInf)⟩
  have eval_composed_with_w_nonzero : ∀ {a j} {w : ℕ → Φ}, a ∈ O → θ j a = RatFunc.C (block_map Φ w) → ∀ c, ∀ᶠ n in germ_filter, c * degree_2 dual_algebraic_closure_Q (w n) ≤ S.m n j :=
    fun {a j w} m e => let ⟨_, x, y⟩ := ((hO a).1 m).2 j; mem_bounded_growth_iff_eventually_le.1 (RatFunc.C_injective (y.trans e) ▸ x)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : dual_basis_structure_galois_valuation_descent S.algebraic_closure_type →+* dual_basis_structure_galois_valuation_descent S.algebraic_closure_type, ∀ A B, ρ (adjugate_matrix_from_b A B) = adjugate_matrix_from_b (f.pull A) (f.pull B) :=
    ⟨IsFractionRing.lift (g := (algebraMap _ _).comp f.pull.toRingHom) ((IsFractionRing.injective _ _).comp f.pull_map_injective),
      fun A B => by rw [adjugate_matrix_from_b, map_div₀, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap]; rfl⟩
  haveI : Nonempty (Φ →ₐ[dual_algebraic_closure_Q] Φ) := ⟨.id _ _⟩
  choose φ hφ using fun j => ((st j).mono fun n h => star (evaluated_function S n j) h.1).choice
  have x1 := isHomogeneous_X (σ := Fin 3) S.algebraic_closure_type
  have teichmuller_lift_zero_teichmuller_lift_aggregation : ∀ j, ∀ᶠ n in germ_filter, ∀ i, ev S j (X i) n = aeval tower_monotonicity_hilbert_irreducibility_nullstellensatz (S.ι n j i) := fun j => eventually_all.2 fun i =>
    (S.approx_preserves_variable i).mono fun n h => by rw [ev, h, bind₁_X_right]
  have key : ∀ j, ∀ a ∈ cross_ratio_field S.algebraic_closure_type, ρ a ∈ cross_ratio_field S.algebraic_closure_type ∧ ∃ w : ℕ → Φ, θ (j + 1) a = RatFunc.C (block_map Φ w) ∧
      θ j (ρ a) = RatFunc.C (block_map Φ fun n => φ j n (w n)) := fun j a m => by
    induction m using IntermediateField.adjoin_induction with
    | mem _ h =>
      obtain ⟨⟨i, l⟩, rfl⟩ := h
      rw [hρ, f.pull_X, f.pull_X]
      refine ⟨resultant_of_homogeneous_pair (f.hom i) (f.hom l), _, hq _ _ _ 1 (x1 i) (x1 l), (hq _ _ _ _ (f.hom i) (f.hom l)).trans
        (congrArg _ (Germ.coe_eq.2 ?_))⟩
      filter_upwards [teichmuller_lift_zero_teichmuller_lift_aggregation (j + 1), hφ j, st j] with n a ⟨_, c, c0, b⟩ ⟨_, _, _, c', c1, k⟩
      have h := (S.probability_x n (j + 1)).hom.1
      rw [Pi.div_apply, Pi.div_apply, a, a, map_div₀, b _ _ (h i), b _ _ (h l), k, k, mul_div_mul_left _ _ (pow_ne_zero _ c0),
        map_mul, map_mul, mul_div_mul_left _ _ (by simpa using c1)]
      rfl
    | algebraMap c =>
      have : ρ (algebraMap S.algebraic_closure_type _ c) = algebraMap S.algebraic_closure_type _ c := by
        rw [algebra_map_eq_coeff_one, hρ, map_one]; exact congrArg (adjugate_matrix_from_b · 1) (f.pull.commutes c)
      rw [this]
      exact ⟨algebraMap_mem _ c, _, hc _ c, (hc j c).trans (by simp only [AlgHom.commutes])⟩
    | add a b _ _ x y =>
      obtain ⟨x, w, p, q⟩ := x
      obtain ⟨y, w', p', q'⟩ := y
      rw [ρ.map_add, RingHom.map_add, RingHom.map_add, p, p', q, q', ← RingHom.map_add RatFunc.C, ← RingHom.map_add RatFunc.C,
        ← (block_map Φ).map_add, ← (block_map Φ).map_add]
      exact ⟨add_mem x y, _, rfl, congrArg _ (congrArg _ (funext fun n => (map_add (φ j n) _ _).symm))⟩
    | mul a b _ _ x y =>
      obtain ⟨x, w, p, q⟩ := x
      obtain ⟨y, w', p', q'⟩ := y
      rw [ρ.map_mul, RingHom.map_mul, RingHom.map_mul, p, p', q, q', ← RingHom.map_mul RatFunc.C, ← RingHom.map_mul RatFunc.C,
        ← (block_map Φ).map_mul, ← (block_map Φ).map_mul]
      exact ⟨mul_mem x y, _, rfl, congrArg _ (congrArg _ (funext fun n => (map_mul (φ j n) _ _).symm))⟩
    | inv a _ x =>
      obtain ⟨x, w, p, q⟩ := x
      rw [map_inv₀ ρ, map_inv₀, map_inv₀, p, q]
      exact ⟨inv_mem x, w⁻¹, (map_inv₀ _ _).symm.trans (congrArg _ (Germ.coe_inv w).symm), (map_inv₀ _ _).symm.trans
        (congrArg _ ((Germ.coe_inv _).symm.trans (congrArg (block_map Φ) (funext fun n => (map_inv₀ (φ j n) _).symm))))⟩
  refine ⟨O, lt_of_le_not_ge (fun a m => ((hO a).1 m).1) fun l => ?_, fun a m al => (hO a).2 ⟨m, fun j => ?_⟩,
    fun A B m => ?_, fun r d A h s li i => (hO _).2 ⟨resultant_of_homogeneous_pair (h i).2.2 (h 0).2.2, fun j =>
      ⟨_, mem_bounded_growth_iff_eventually_le.2 fun c => ?_, (hq j _ _ d (h i).2.2 (h 0).2.2).symm⟩⟩⟩
  · obtain ⟨n, a, b, c⟩ := ((teichmuller_lift_zero_teichmuller_lift_aggregation 0).and ((nat_log_eval 0 1).and (eventually_all.2 fun i =>
      eval_composed_with_w_nonzero (l (resultant_of_homogeneous_pair (x1 i) (x1 0))) (hq 0 _ _ 1 (x1 i) (x1 0)) 4))).exists
    have := (height_of_evaluated_homogeneous (S.probability_x n 0).hom.1 (S.probability_x n 0).nz).ge.trans (E291425.height_le_sum_valuations_derivation_conductor_valuation _ (j := 0) fun z => X_ne_zero 0
      (b _ (isHomogeneous_X _ 0) (by rwa [bind₁_X_right])))
    simp only [Pi.div_apply, a] at c
    rw [Fin.sum_univ_three] at this
    have p := le_mul_of_one_le_right (Nat.cast_nonneg (S.m n 0)) (show 1 ≤ E291425.ht dual_algebraic_closure_Q tower_monotonicity_hilbert_irreducibility_nullstellensatz from height_of_X_one_positive)
    have := c 0; have := c 1; have := c 2; have := (S.probability_x n 0).to_nat_primrec
    omega
  · obtain ⟨p, pm, e⟩ := al.isIntegral
    obtain ⟨-, w, a1, -⟩ := key (j - 1) a m
    rw [sub_add_cancel] at a1
    choose v v1 v2 using fun i : Fin (p.natDegree + 1) => ((hO _).1 (p.coeff i).2).2 j
    refine ⟨_, polynomial_root_in_growth_class v1 (RatFunc.C_injective (by
      rw [v2, Fin.val_last, pm.coeff_natDegree, RingHom.map_one]; exact (θ j).map_one))
      (RatFunc.C_injective ?_), a1.symm⟩
    have e := (Polynomial.hom_eval₂ p _ (θ j) a).symm.trans ((congrArg (θ j) e).trans (θ j).map_zero)
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range] at e
    rw [map_sum, RingHom.map_zero, ← e]
    exact Finset.sum_congr rfl fun i _ => by rw [RingHom.map_mul, RingHom.map_pow, v2, a1]; rfl
  · rw [← hρ]
    refine (hO _).2 ⟨(key 0 _ ((hO _).1 m).1).1, fun j => ?_⟩
    obtain ⟨-, w, a1, a2⟩ := key j _ ((hO _).1 m).1
    refine ⟨_, mem_bounded_growth_iff_eventually_le.2 fun c => ?_, a2.symm⟩
    filter_upwards [eval_composed_with_w_nonzero m a1 (c * δ), hφ j, st j] with n x ⟨y, _⟩ ⟨_, _, z, _⟩
    rw [y]
    exact Nat.le_of_mul_le_mul_left (c := δ) (by nlinarith [Nat.mul_le_mul_left (to_end S n j) x]) (two_pos.trans_le S.two)
  · obtain ⟨K, monotone_in_exponent_height_place_bounds_3⟩ := ratio_bounded_by_root_count r (Nat.pos_of_ne_zero (by rintro rfl; exact (h 0).2.1 (by simpa using s)))
    choose T t1 t2 using fun i => (h i).1 j ((r + 1) * (2 * (c * K)))
    have z : ∀ i, ∀ᶠ n in germ_filter, ∀ a : poly_q, eval a.rep (bind₁ (S.ι n j) (S.lift_mv_poly n (A i))) = 0 → a ∈ T i n := fun i => germ_forall_swap fun x => by
      by_cases e : aeval (S.p j (x : Germ germ_filter poly_q)) (A i) = 0
      · exact ((t2 i _ e).and (germ_rep_agrees_ae x)).mono fun n y _ => (congrArg (· ∈ T i n) y.2).mp y.1
      · exact ((germ_filter_complement (mt (primrec_list_int_get S).2 e)).and (germ_rep_agrees_ae x)).mono fun n y w =>
          (y.1 (by rwa [show place_type_measure_minkowski_constructions.at (x : Germ germ_filter poly_q) n = x n from y.2])).elim
    have s0 : block_map Φ (∑ i, ev S j (A i)) = block_map Φ 0 := by
      rw [map_sum, map_zero]; exact (map_sum (ev_ring_homomorphism S j) A _).symm.trans (by rw [s, map_zero])
    filter_upwards [eventually_all.2 t1, eventually_all.2 z, Germ.coe_eq.1 s0, eventually_linear_independent_evaluation S li, nat_log_eval j d,
      sigma_tendsto_at_top S hf u j (2 * (c * K))] with n a b e l k w
    have := monotone_in_exponent_height_place_bounds_3 (fun i => bind₁ (S.ι n j) (S.lift_mv_poly n (A i))) _ (Finset.univ.biUnion fun i => T i n)
      (fun i => (S.specialization_preserves_homogeneity (h i).2.2 n).aeval _ (S.probability_x n j).hom.1) ((Finset.sum_apply n _ fun i => ev S j (A i)).symm.trans e)
      (Fintype.linearIndependent_iff.2 fun g y => congrFun (l g (k _ (.sum _ _ _ fun i _ => (S.specialization_preserves_homogeneity (h _).2.2 n).C_mul _)
        (by simpa only [map_sum, map_mul, bind₁_C_right, aeval_C, Algebra.smul_def] using y))))
      (fun i x y => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, b i x y⟩) i
    have q := Finset.sum_le_card_nsmul _ _ _ fun i (_ : i ∈ Finset.univ) => a i
    rw [← Finset.mul_sum, Finset.card_fin, smul_eq_mul, mul_assoc] at q
    have q := (Nat.mul_le_mul_left _ Finset.card_biUnion_le).trans (Nat.le_of_mul_le_mul_left q r.succ_pos)
    exact (Nat.mul_le_mul_left c this).trans (by nlinarith)

end height_chain_conjectures.approximation_germ_main.U
