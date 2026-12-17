import Proofs.height_bound_nullstellensatz
import Proofs.coefficient_valuation_bounds
import Proofs.homogeneous_poly_span
import Proofs.transcendence_automorphism

set_option autoImplicit false
namespace parametrization_bound_main_framework.P
end parametrization_bound_main_framework.P
namespace effective_nullstellensatz_2.P
open parametrization_bound_main_framework parametrization_bound_main_framework.P parametrization_bound_main_framework.P.approximation
variable [height_bound_class]
open MvPolynomial IntermediateField reduction_valuation_roth E291425 Matrix transcendence_bounded_freeness hilbert_function_degree_bounds bounded_height_framework_2.V.primcodable_structure
open Fintype (card)
attribute [local irreducible] hilbert_function_degree_bounds.iterated_power_tower_bounded_height_finiteness
noncomputable section
namespace approximation
variable {L τ τ' : Type} [Field L] {g : ℕ}
theorem approximation_degree_monotone_matrix_transcendence {k : Type} [Field k] [Algebra k L] {y : τ → L} {a : L} {g' : ℕ} (h : constructed_bound k g y a) (l : g ≤ g') : constructed_bound k g' y a :=
  h.imp fun _ u => ⟨u.1, u.2.1.trans l, u.2.2⟩
theorem approximation_index_reindex {k : Type} [Field k] [Algebra k L] {y : τ → L} {y' : τ' → L} {a : L} (f : τ → τ') (i : f.Injective) (e : ∀ t, y' (f t) = y t)
    (h : constructed_bound k g y a) : constructed_bound k g y' a :=
  let ⟨_, p, d, z⟩ := h
  (transfer_algebraic_relation_along_injection i e p z).imp fun _ u => ⟨u.1, u.2.1.trans d, u.2.2⟩
theorem approximation_char_zero_implies_rational [CharZero L] {y : τ → L} {a : L} (h : bounded_dependence_with_constant g y a) : constructed_bound ℚ g y a :=
  let ⟨P, p, b, z⟩ := h
  ⟨MvPolynomial.map (algebraMap ℤ ℚ) P, (map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int)).2 p,
    (Finset.sup_mono (support_map_subset _ _)).trans b.1, (MvPolynomial.aeval_map_algebraMap ℚ _ P).trans z⟩
theorem approximation_mv_polynomial_eval (al : master_axioms) [CharZero L] [Fintype τ] [Fintype τ'] {y : τ → L} {w : τ' → L} (F : char_zero_reduction_valuation ℚ g y w) (l : 1 ≤ g) {p : MvPolynomial τ' ℚ}
    (d : p.totalDegree ≤ g) : constructed_bound ℚ (T 8 g) y (aeval w p) :=
  let ⟨P, a, b, c, e⟩ := prime_subgroup d l w
  (al ℚ L τ τ' g y w F).1 P _ a b c e

variable {M κ δ k j G m : ℕ} {U : ℝ} {D : diagonal_structure M κ δ} (R : main_construction_height_bound_dynamical_systems D k j G U) [Algebra R.Ω L]
theorem aux_mvpoly_construction {x : τ → Fin (M + 1) → L} (h : period_lift_condition R.I κ x) (i : τ) (n : ℕ) (H : tangent_space_structure M R.Ω) (p : H.IsHomogeneous n) : aeval (x i) H = 0 ↔ H ∈ R.I := by
  refine ⟨fun z => ?_, fun u => (h.1 i).1 u⟩
  have : R.I.IsPrime := by
    have := R.holds_commutation_under_algebra_map R.Ω
    rwa [show MvPolynomial.map (algebraMap R.Ω R.Ω) = RingHom.id (tangent_space_structure M R.Ω) from RingHom.ext MvPolynomial.map_id, Ideal.map_id] at this
  obtain ⟨l, e⟩ := (h.1 i).2
  have t := h.2 {i}
  rw [Finset.card_singleton, one_mul, show {a | ∃ k ∈ ({i} : Finset _), ∃ j, a = x k j} = Set.range (x i) from Set.ext fun a => by
    simp [eq_comm]] at t
  have q : ∀ {n} {H : tangent_space_structure M R.Ω}, H.IsHomogeneous n → aeval (x i) H = 0 →
      aeval ((.X : Polynomial L) • (Polynomial.CAlgHom (R := R.Ω) ∘ x i)) H = 0 := fun p z => by
    rw [dual_basis_structure_galois_valuation_descent.N.eval_homogeneous_scaling_integral_nullstellensatz p, dual_basis_structure_galois_valuation_descent.N.eval_analytic_at, z, map_zero, mul_zero]
  refine fraction_field_existence R.dim t _ (fun P u => ?_) (fun P => ?_) (j := l) (by simp [e]) (q p z)
  · rw [← sum_homogeneousComponent P, map_sum]
    exact Finset.sum_eq_zero fun d _ => q (homogeneousComponent_isHomogeneous d P) ((h.1 i).1 (R.hom P u d))
  · exact (comp_aeval_apply _ ((Polynomial.aeval (1 : L) : Polynomial L →ₐ[L] L).restrictScalars R.Ω) P).trans
      (congrArg (aeval · P) (funext fun _ => by simp))
theorem valuation_bound_polynomial_eval_matrix_transcendence {e : ℕ} (O : ValuationSubring L) (h : ∀ i, algebraMap R.Ω L (R.β i) ∈ O) (c : (Fin (M + 1) → Fin (e + 1)) → Fin R.s)
    (x : Fin (M + 1) → L) : O.valuation (aeval x (C.main_result_6_2 (R.β ∘ c))) ≤ value_group_of_family O x ^ e := (aeval_of_homogeneous_poly_eq_witness (R.β ∘ c) x).symm ▸ valuation_bound_on_witness O (fun _ => h _) x
omit [Algebra R.Ω L] in
def fg_implies_finite_span : transcendence_bounded_freeness.S.smooth_nonvanishing_theta_structure ℚ R.Ω := ⟨R.s, M, κ, δ, R.β, R.top, D.two, D.pos, R.I, R.hom, R.holds_commutation_under_algebra_map, R.dim, fun i => C.main_result_6_2 (R.β ∘ R.f i),
  fun _ => homogeneous_poly_is_homogeneous_coefficient_valuation_bounds _, R.maps, fun L _ _ O x _ hO hx => by
    have δ0 := D.two
    refine le_antisymm (Finset.sup_le fun l _ => valuation_bound_polynomial_eval_matrix_transcendence R O hO _ x) ?_
    rcases eq_or_ne (value_group_of_family O x) 0 with h0 | h0
    · rw [h0, zero_pow (by omega)]; exact zero_le
    refine le_of_mul_le_mul_left ?_ (pow_pos (zero_lt_iff.2 h0) R.t)
    rw [← pow_add]
    refine ultrafilter_limit_structure_reduction_valuation_roth.valuation_monotone_bound O x (· ^ (R.t + δ)) (zero_pow (by omega)) fun i => ?_
    have e : aeval x (X i ^ (R.t + δ) - ∑ l, C.main_result_6_2 (R.β ∘ R.c i l) * C.main_result_6_2 (R.β ∘ R.f l)) = 0 := hx (R.integral_dependence_property_proof i)
    rw [map_sub, map_pow, aeval_X, sub_eq_zero, map_sum] at e
    rw [← map_pow, e]
    refine Valuation.map_sum_le _ fun l _ => ?_
    rw [map_mul, map_mul]
    exact mul_le_mul' (valuation_bound_polynomial_eval_matrix_transcendence R O hO _ x) (ultrafilter_limit_structure_reduction_valuation_roth.valuation_le_sup_valuation O (primrec_fst_of_tuple (fun i => C.main_result_6_2 (R.β ∘ R.f i)) x) l)⟩
theorem wt (w ν : ℕ) (x : Fin m → Fin (M + 1) → L) : (fun O => max 1 (value_group_of_family O (algebraMap R.Ω L ∘ R.β)) ^ ((R.s + 1) * δ ^ ν) *
    ∏ i, value_group_of_family O ((primrec_fst_of_tuple (fg_implies_finite_span R).F)^[ν] (x i)) ^ w) = (value_group_of_family · (succ_from_bound R w ν (Sum.elim (algebraMap R.Ω L ∘ R.β) x.uncurry))) := funext fun O => by
  rw [valuation_formula_coefficient_valuation_bounds, show primrec_fst_of_tuple (fg_implies_finite_span R).F = fun (x : Fin (M + 1) → L) l => weighted_homogeneous_sum_height_bounds ((algebraMap R.Ω L ∘ R.β) ∘ R.f l) x from
    funext fun x => funext fun l => aeval_of_homogeneous_poly_eq_witness _ x]
  rfl
omit [Algebra R.Ω L] in
def box_coordinate_data {r : ℕ} (P : Fin r → tangent_space_structure M R.Ω) (w m ν : ℕ) : Prop := ∃ C : Matrix (Fin m → Fin r) (Fin m → Fin r) R.Ω, C.det ≠ 0 ∧
  ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra R.Ω L] [CharZero L] n derivation_structure_standard_etale_charts (y : Fin (n + 1) → L) (x : Fin m → Fin (M + 1) → L), dual_transcendence_basis_transcendence_bounded_freeness ℚ derivation_structure_standard_etale_charts y →
    period_lift_condition R.I κ x → (∀ i, y i ∈ adjoin R.Ω (Set.range x.uncurry)) → ∃ η ∈ adjoin R.Ω (Set.range x.uncurry), η ≠ 0 ∧ ∀ J,
      is_regular_at_valuation_homogeneous_polynomials_3 derivation_structure_standard_etale_charts (η * (C.map (algebraMap R.Ω L) *ᵥ to_function P x) J) (δ ^ ν) (value_group_of_family · (succ_from_bound R w ν (Sum.elim (algebraMap R.Ω L ∘ R.β) x.uncurry)))
omit [Algebra R.Ω L] [Field L]
variable {r w ν : ℕ} {P Q : Fin r → tangent_space_structure M R.Ω}
theorem non_degeneracy_transfer_matrix_transcendence {N N' : tangent_space_structure M R.Ω} {e e' : ℕ} (n : N ∉ R.I) (n' : N' ∉ R.I) (h : N.IsHomogeneous e) (h' : N'.IsHomogeneous e')
    {B : Matrix (Fin r) (Fin r) R.Ω} (d : B.det ≠ 0) (b : ∀ u, N' * P u - N * ∑ l, B u l • Q l ∈ R.I) (f : box_coordinate_data R P w m ν) : box_coordinate_data R Q w m ν := by
  obtain ⟨C, discriminant_of_z, f⟩ := f
  refine ⟨C * matrix_power m B, by rw [det_mul]; exact mul_ne_zero discriminant_of_z (matrix_power_det_nonzero d), fun L _ _ _ _ n₀ derivation_structure_standard_etale_charts y x c i u => ?_⟩
  obtain ⟨η, a, z, f⟩ := f L n₀ derivation_structure_standard_etale_charts y x c i u
  have witt_index_inl : ∀ s H, aeval (x s) H ∈ adjoin R.Ω (Set.range x.uncurry) := fun s => matrix_bound_from_data.aeval_in_over_ring _ fun l => subset_adjoin _ _ ⟨(s, l), rfl⟩
  have z' := fun s => mt (aux_mvpoly_construction R i s _ _ h').1 n'
  refine ⟨η * ∏ s, aeval (x s) N / aeval (x s) N', mul_mem a (prod_mem fun s _ => div_mem (witt_index_inl s N) (witt_index_inl s N')),
    mul_ne_zero z (Finset.prod_ne_zero_iff.2 fun s _ => div_ne_zero (mt (aux_mvpoly_construction R i s _ _ h).1 n) (z' s)), fun J => ?_⟩
  have := matrix_product_identity_with_ratios (p := fun s u => aeval (x s) (P u)) (q := fun s u => aeval (x s) (Q u)) (N := fun s => aeval (x s) N) (B := B) z' (fun s u => by
    have : aeval (x s) _ = 0 := (i.1 s).1 (b u)
    simpa only [map_sub, map_mul, map_sum, map_smul, sub_eq_zero] using this) C η J
  exact (congrArg (is_regular_at_valuation_homogeneous_polynomials_3 derivation_structure_standard_etale_charts · _ _) this).mpr (f J)
theorem one_2 (al : master_axioms) (m_theorem : auxiliary_adjoin_property) (l1 : M + δ ≤ k) (sum_type_cardinality_bound : k ≤ j) (lw : w ≤ (M + 1) * (R.t + δ + 3)) (f : box_coordinate_data R P w 1 0) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra R.Ω L) (x : Fin 1 → Fin (M + 1) → L) (h : L) (C : Matrix (Fin r) (Fin r) R.Ω) (P' : Fin r → tangent_space_structure M R.Ω),
      period_lift_condition R.I κ x ∧ h ≠ 0 ∧ C.det ≠ 0 ∧ ∀ u, (P' u).IsHomogeneous (T 43 j + 1) ∧ (∀ α, ∃ q : MvPolynomial (Fin R.s) ℚ,
        q.totalDegree ≤ T 43 j + 1 ∧ (P' u).coeff α = aeval R.β q) ∧ aeval (x 0) (P' u) = h * ∑ l, C u l • aeval (x 0) (P l) := by
  classical
  obtain ⟨C, discriminant_of_z, f⟩ := f
  obtain ⟨L, _, _, _, _, x, i, x1, tb, as, -⟩ := R.matrix_factorization_consequence 1
  obtain ⟨n, hn⟩ : ∃ n, R.q + κ = n + 1 := ⟨R.q + κ - 1, by have := D.pos; omega⟩
  have ε : Fin (n + 1) ≃ Fin R.q ⊕ Fin κ := Fintype.equivOfCardEq (by simp [hn])
  have t1 := (isTranscendenceBasis_equiv ε).2 (basis_repr_decomposition R.top R.fg_implies_finite_span.1 (fun l => (approximation_char_zero_implies_rational (R.fg_implies_finite_span.2.2 l)).imp fun _ u => ⟨u.1, u.2.2⟩) tb)
  obtain ⟨y, t1, parameter_y_at_least_one⟩ : ∃ y : Fin (n + 1) → L, IsTranscendenceBasis ℚ y ∧ ∀ t, y (ε.symm t) =
      Sum.elim (algebraMap R.Ω L ∘ R.β ∘ R.S) (fun p : Fin κ => x 0 (R.e p.succ)) t := ⟨_, t1, fun t => congrArg _ (ε.apply_symm_apply t)⟩
  have h_zero_set_cover : ∀ p : L → Prop, (∀ l, p (x 0 l)) → (∀ l, p (algebraMap R.Ω L (R.β l))) → ∀ a, p (y a) := fun p u v a => by
    rw [← ε.symm_apply_apply a, parameter_y_at_least_one]
    cases ε a
    exacts [v _, u _]
  have witt_index_inl : ∀ s l, x s l ∈ adjoin R.Ω (Set.range x.uncurry) := fun s l => subset_adjoin _ _ ⟨(s, l), rfl⟩
  choose derivation_structure_standard_etale_charts hD using fun a => matrix_bound_from_data.existence_derivation_with_specified_values t1 fun b => if a = b then 1 else 0
  obtain ⟨η, a, z, f⟩ := f L n derivation_structure_standard_etale_charts y x ⟨t1, hD⟩ i (h_zero_set_cover (· ∈ adjoin R.Ω (Set.range x.uncurry)) (witt_index_inl 0) fun _ => IntermediateField.algebraMap_mem _ _)
  have s1 := R.le
  have s2 : R.q ≤ R.s := by simpa using Fintype.card_le_of_embedding R.S
  have main_theorem_chain_2_main_implication_chains : κ + 1 ≤ M + 1 := by simpa using Fintype.card_le_of_embedding R.e
  have u : ∀ i, ∀ a ≤ j + 9, a ≤ T i j := fun i a _ => effective_nullstellensatz_2.P.constant_bound_in_T
  have n1 : card (Fin (n + 1)) ≤ T 2 j := ((Fintype.card_fin _).trans hn.symm).trans_le (sum_closed_under_T (u 1 _ (by omega)) (u 1 _ (by omega)))
  have real_combined_power_bound : card (Fin R.s ⊕ Fin (M + 1)) ≤ T 2 j := sum_card_le_T fin_card_le_T fin_card_le_T
  have degree_triple : card (Option (Fin R.s) × (Fin 1 → Fin (M + 1))) ≤ T 2 j := prod_card_le_T (option_card_le_T fin_card_le_T) (u 1 _ (by simp; omega))
  have square_cubic_bound : (R.s + 1) * δ ^ 0 + w ≤ T 3 j := sum_closed_under_T (u 2 _ (by rw [pow_zero]; omega)) (lw.trans (product_closed_under_T (u 1 _ (by omega))
    ((add_assoc _ _ _).trans_le (sum_closed_under_T (u 0 _ (by omega)) (u 0 _ (by omega))))))
  have F : ∀ g, T 3 j ≤ g → char_zero_reduction_valuation ℚ g y (Sum.elim (algebraMap R.Ω L ∘ R.β) (x 0)) := fun g l => by
    have l' := (shifted_iterate_le_self 3 j).trans l
    refine ⟨t1.1, (sum_closed_under_T n1 real_combined_power_bound).trans l, fun b => approximation_index_reindex ε.symm ε.symm.injective parameter_y_at_least_one ?_⟩
    rcases b with b | b
    · obtain ⟨p, n, d, e⟩ := approximation_char_zero_implies_rational (R.fg_implies_finite_span.2.2 b)
      obtain ⟨q, n', d', e'⟩ := parametrization_bound_main_framework.approximation.shift (y' := algebraMap R.Ω L ∘ R.β ∘ R.S) (algebraMap R.Ω L).toRatAlgHom (fun _ => ⟨0, by simp⟩) n e
      exact approximation_index_reindex (y := algebraMap R.Ω L ∘ R.β ∘ R.S) .inl Sum.inl_injective (fun _ => rfl) ⟨q, n', d'.trans (d.trans l'), e'⟩
    · exact approximation_degree_monotone_matrix_transcendence (approximation_char_zero_implies_rational (as 0 b)) l'
  have ρ := (Fintype.equivFin (Option (Fin R.s) × (Fin 1 → Fin (M + 1)))).symm
  have F' : char_zero_reduction_valuation ℚ (T 8 (T 3 j)) y (succ_from_bound R w 0 (Sum.elim (algebraMap R.Ω L ∘ R.β) x.uncurry) ∘ ρ) := by
    refine ⟨t1.1, (sum_closed_under_T n1 ((Fintype.card_fin _).trans_le degree_triple)).trans (shifted_iterate_le_self _ _), fun l => ?_⟩
    obtain ⟨p, d, e⟩ := eval_composed_with_w_is_zero (Ω := ℚ) (ρ l).1 ((ρ l).2 0) ((R.s + 1) * δ ^ 0) w (algebraMap R.Ω L ∘ R.β) (x 0)
    have := approximation_mv_polynomial_eval al (F _ le_rfl) (u 3 1 (by omega)) (d.trans square_cubic_bound)
    rw [e] at this
    rw [Function.comp_apply, succ_from_bound, Fin.prod_univ_one]
    exact this
  obtain ⟨q, -, q0, k⟩ := m_theorem ℚ L n derivation_structure_standard_etale_charts y ⟨t1, hD⟩ _ _ _ _ _ (F _ (shifted_iterate_le_self _ _)) F' (Set.range_subset_iff.2
    (h_zero_set_cover (· ∈ Set.range (Sum.elim (algebraMap R.Ω L ∘ R.β) (x 0))) (fun l => ⟨.inr l, rfl⟩) fun l => ⟨.inl l, rfl⟩))
  simp only [matrix_bound_from_data.valuation_invariant_under_equiv] at k
  have mm : ∀ J, η * (C.map (algebraMap R.Ω L) *ᵥ to_function P x) J ∈ adjoin R.Ω (Set.range x.uncurry) := fun J => mul_mem a (sum_mem fun T _ =>
    mul_mem (IntermediateField.algebraMap_mem _ (C J T)) (prod_mem fun s _ => matrix_bound_from_data.aeval_in_over_ring _ (witt_index_inl s) (P (T s))))
  choose p dp poly_range_in_domain using fun u => k _ (adjoin_subset_rational_adjoin R.top x (mm fun _ => u)) (δ ^ 0) Nat.one_pos (f _)
  have triple_product_cubic_bound : T 30 (T 8 (T 3 j)) ≤ T 43 j + 1 := (tower_le_monotone (k := 12) (tower_le_monotone (k := 3) le_rfl)).trans (Nat.le_succ _)
  choose P' h1 h2 h3 using fun u => exists_homogeneous_representative R.β (x1 0) ((dp u).trans triple_product_cubic_bound)
  obtain ⟨C', h_const_color, e⟩ := unit_is_type_fn discriminant_of_z fun s l => aeval (x s) (P l)
  refine ⟨L, _, _, x, _, C', P', i, mul_ne_zero q0 z, h_const_color, fun u => ⟨h1 u, h2 u, ?_⟩⟩
  rw [h3, ← poly_range_in_domain, mul_assoc, ← e]
  rfl
end approximation
open approximation

theorem main_result_137 (ne : main_theorem_transcendence_bounded_freeness_2) (al : master_axioms) (m_theorem : auxiliary_adjoin_property) : property_holds_for_degree := fun M κ δ k j G U D R l1 sum_type_cardinality_bound => by
  classical
  obtain ⟨A, w, lw, f⟩ : ∃ (A : auxiliary_data_transcendence_bounded_freeness R.I) (w : Fin 2 → ℕ), (∀ a, w a ≤ (M + 1) * (R.t + δ + 3)) ∧ ∀ a m ν, box_coordinate_data R (A.P a) (w a) m ν := by
    obtain ⟨A, w, lw, f⟩ := ne R.Ω (fg_implies_finite_span R) R.t (fun i l => C.main_result_6_2 (R.β ∘ R.c i l)) fun i => ⟨R.integral_dependence_property_proof i, fun _ => homogeneous_poly_is_homogeneous_coefficient_valuation_bounds _⟩
    refine ⟨A, w, lw, fun a m ν => (f a m ν).imp fun C h => ⟨h.1, fun L _ _ _ _ n derivation_structure_standard_etale_charts y x c i u => ?_⟩⟩
    rw [← approximation.wt]
    exact h.2 L n derivation_structure_standard_etale_charts y x c i u
  obtain ⟨L, _, _, x, h, C, P', i, h0, discriminant_of_z, p⟩ := one_2 R al m_theorem l1 sum_type_cardinality_bound (lw 0) (f 0 1 0)
  obtain ⟨Q, hom, ind, mul, rfl, if_then_pick, N, n, N', n', hN, hN', b⟩ := swap (aux_mvpoly_construction R i 0) A.hom A.ind A.mul A.ne (fun u => (p u).1) h0 discriminant_of_z
    fun u => (p u).2.2
  have c : ∀ a, A.r a ≤ T 46 j := fun a => ((Fintype.card_fin _).ge.trans (homogeneous_independent_count_bound (hom a) (ind a))).trans (power_closed_under_T (j := 44)
    ((show _ ≤ T 43 j + 3 by have := a.2; omega).trans (sum_closed_under_T le_rfl effective_nullstellensatz_2.P.constant_bound_in_T)) fin_card_le_T)
  have d : T 43 j + 1 ≤ T 50 j := T_monotone_in_both_args (sum_closed_under_T le_rfl effective_nullstellensatz_2.P.constant_bound_in_T)
  have q := fun l α => ((p l).2.1 α).imp fun _ u => And.intro (u.1.trans d) u.2
  refine ⟨⟨T 43 j, A.r, Q, hom, ind, mul, A.ne⟩, w, T_monotone_in_both_args (sum_closed_under_T (sum_closed_under_T (T_monotone_in_both_args le_rfl) (c 0)) (T_monotone_in_both_args (c 1))), lw, Fin.forall_fin_two.2 ⟨q, fun l α => ?_⟩,
    if_then_pick, fun a m ν => let ⟨_, d, e⟩ := b a; non_degeneracy_transfer_matrix_transcendence R n n' hN hN' d e (f a m ν)⟩
  obtain ⟨s, l', e⟩ := if_then_pick l
  change ∃ p : MvPolynomial (Fin R.s) ℚ, _ ∧ (Q 1 l).coeff α = _
  rw [e, coeff_X_mul']
  split_ifs
  exacts [q _ _, ⟨0, Nat.zero_le _, (map_zero _).symm⟩]

end
end effective_nullstellensatz_2.P
