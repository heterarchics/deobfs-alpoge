import Proofs.valuation_span_bounds
import Proofs.fiber_joinedness_transfer
import Proofs.vanishing_transcendence_degree
set_option autoImplicit false

namespace transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.N
open MvPolynomial IntermediateField Set Function Submodule reduction_valuation_roth Filter Matrix
noncomputable section
variable {Ω R L : Type} [Field Ω] [Field R] [Field L] [Algebra Ω R] [Algebra Ω L]
theorem valuation_comap_exists_bound {ι : Type} [Fintype ι] (ψ : R →+* L) (O : ValuationSubring L) (s : ι → R) :
    ∃ e, value_group_of_family (O.comap ψ) s = (O.comap ψ).valuation e ∧ ∀ c, O.valuation (c * ψ e) ≤ value_group_of_family O (c • (ψ ∘ s)) := by
  cases isEmpty_or_nonempty ι
  · exact ⟨0, by rw [map_zero]; exact le_antisymm (sup_valuation_le_uniform_bound isEmptyElim) zero_le', fun c => by simp⟩
  obtain ⟨i, -, e⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => (O.comap ψ).valuation (s i)
  exact ⟨s i, e, fun c => valuation_of_element_le_sup_valuation (x := c • (ψ ∘ s)) i⟩
theorem move {ι ι' ι'' : Type} [Fintype ι] [Fintype ι'] [Fintype ι''] (ψ : R →+* L) (O : ValuationSubring L) {b : ι → R} {X : ι' → ι'' → R}
    {g : R} {s k w : ℕ} (h : (O.comap ψ).valuation g ^ s < max 1 (value_group_of_family (O.comap ψ) b) ^ k * ∏ i, value_group_of_family (O.comap ψ) (X i) ^ w) {c : ι' → L}
    (z : ∀ i, c i ≠ 0) : O.valuation (ψ g * ∏ i, c i ^ w) ^ s < max 1 (value_group_of_family O (ψ ∘ b)) ^ k * ∏ i, value_group_of_family O (c i ^ s • (ψ ∘ X i)) ^ w := by
  choose e p q using fun i => valuation_comap_exists_bound ψ O (X i)
  obtain ⟨d, u, v⟩ : ∃ d, max 1 (value_group_of_family (O.comap ψ) b) = (O.comap ψ).valuation d ∧ O.valuation (ψ d) ≤ max 1 (value_group_of_family O (ψ ∘ b)) := by
    obtain ⟨d, u, v⟩ := valuation_comap_exists_bound ψ O b
    rcases max_choice 1 (value_group_of_family (O.comap ψ) b) with t | t
    · exact ⟨1, by rw [t, map_one], by rw [map_one, map_one]; exact le_max_left _ _⟩
    · exact ⟨d, t.trans u, le_max_of_le_right (by simpa using v 1)⟩
  simp only [p, u, ← map_pow, ← map_prod, ← map_mul, swap_sum_components] at h
  rw [map_mul, mul_pow, ← map_pow _ (ψ g), ← map_pow ψ]
  refine (mul_lt_mul_of_pos_right h (pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 (Finset.prod_ne_zero_iff.2 fun i _ =>
    pow_ne_zero _ (z i)))) s)).trans_le ?_
  simp only [map_mul, map_pow, map_prod, mul_assoc, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine mul_le_mul' (pow_le_pow_left' v k) (Finset.prod_le_prod' fun i _ => le_trans (le_of_eq ?_) (pow_le_pow_left' (q i (c i ^ s)) w))
  rw [map_mul, map_pow, mul_pow, mul_comm, pow_right_comm]
variable [good_ring Ω] {Φ : smooth_nonvanishing_theta_structure ℚ Ω} {ℓ : Fin (Φ.κ + 1) → tangent_space_structure Φ.M Ω} {x : Fin (Φ.M + 1) → R}
theorem iterate_f_commute_scalar (f : R →ₐ[Ω] L) (c : L) (ν : ℕ) : (primrec_fst_of_tuple Φ.F)^[ν] (c • (f ∘ x)) = c ^ Φ.δ ^ ν • (f ∘ (primrec_fst_of_tuple Φ.F)^[ν] x) := by
  induction ν with
  | zero => rw [pow_zero, pow_one]; rfl
  | succ ν ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih, pow_succ Φ.δ, pow_mul]
    exact _root_.funext fun j => (eval_homogeneous_scaling_integral_nullstellensatz (Φ.map_field_element j) _ _).trans (congrArg _ (eval_analytic_at f _ _))
theorem iterate_f_invariant_and_degree (z : isometry_structure Φ.I x) (ν : ℕ) : isometry_structure Φ.I ((primrec_fst_of_tuple Φ.F)^[ν] x) ∧ span Ω (range ((primrec_fst_of_tuple Φ.F)^[ν] x)) ≤ span Ω (range x) ^ Φ.δ ^ ν ∧
    ∀ O : ValuationSubring R, (∀ c : ℚ, algebraMap Ω R (algebraMap ℚ Ω c) ∈ O) → (∀ i, algebraMap Ω R (Φ.b i) ∈ O) →
      value_group_of_family O ((primrec_fst_of_tuple Φ.F)^[ν] x) = value_group_of_family O x ^ Φ.δ ^ ν := by
  induction ν with
  | zero => exact ⟨z, (pow_one _).ge, fun _ _ _ => (pow_one _).symm⟩
  | succ ν ih =>
    rw [iterate_succ_apply', pow_succ Φ.δ, pow_mul]
    exact ⟨frobenius_preserves_membership ih.1, span_le.2 (range_subset_iff.2 fun j => pow_le_pow_left' ih.2.1 _ (frobenius_in_span_power _ j)),
      fun O a b => by rw [Φ.map_aeval_2 R O _ a b ih.1, ih.2.2 O a b, pow_mul]⟩
theorem generic_point_structure.adjoin_element_reduction_mod_p (g : generic_point_structure Φ ℓ x) (U : Fin 2 → Submodule Ω R) {Δ : R} {e : ℕ} (z : Δ ≠ 0) (o : 1 ∈ U 0) (u : U 1 = span Ω (range x) * U 0)
    (d : ∀ a ∈ U 0, Δ * a ∈ span Ω (range x) ^ e) : ∃ (A : auxiliary_data_transcendence_bounded_freeness Φ.I) (G : ∀ a, Fin (A.r a) → R),
      ∀ a, span Ω (range (G a)) = U a ∧ ∀ j, aeval x (A.P a j) = Δ * G a j := by
  have d0 : ∀ a ∈ U 0, Δ * a ∈ span Ω (range x) ^ (e + 1) := fun a m => pow_le_pow_right' g.one_2 (Nat.le_succ e) (d a m)
  have d1 : ∀ i : Fin 2, ∀ a ∈ U i, Δ * a ∈ span Ω (range x) ^ (e + 1 + i) := Fin.forall_fin_two.2 ⟨d0, fun a m =>
    (mul_le (P := (span Ω (range x) ^ (e + 1 + 1)).comap (LinearMap.mulLeft Ω Δ))).2 (fun v p w q => by
      rw [Submodule.mem_comap, LinearMap.mulLeft_apply, mul_left_comm, pow_succ']
      exact mul_mem_mul p (d0 w q)) (u.le m)⟩
  have i : Injective (LinearMap.mulLeft Ω Δ) := mul_right_injective₀ z
  have : ∀ a, Module.Finite Ω (span Ω (U a : Set R)) := fun a => by
    have := Module.Finite.of_fg ((fg_span (R := Ω) (finite_range x)).pow (e + 1 + a))
    rw [span_eq]
    exact .of_injective ((LinearMap.mulLeft Ω Δ).restrict (d1 a)) fun v w t => Subtype.ext (i (congrArg Subtype.val t))
  choose G m s l using fun a => exists_fun_fin_finrank_span_eq Ω (U a : Set R)
  replace s := fun a => (s a).trans (span_eq _)
  choose P p q using fun a j => mem_span_iff_homogeneous_poly.1 (d1 a _ (m a j))
  have ideal_comap_inl := fun r : Fin (Φ.M + 1) × _ => add_comm 1 _ ▸ (isHomogeneous_X Ω r.1).mul (p 0 r.2)
  refine ⟨⟨e, _, P, p, fun a => .of_comp (Ideal.Quotient.liftₐ Φ.I (aeval x) g.alg_closed_val_extension_root.1).toLinearMap (by
    convert (l a).map' _ (LinearMap.ker_eq_bot.2 i) using 1
    exact _root_.funext (q a)), le_antisymm (span_quotient_inclusion_from_mod_I (fun P => g.ker P _) (p 1) ideal_comap_inl fun j => ?_) (span_quotient_inclusion_from_mod_I (fun P => g.ker P _) ideal_comap_inl (p 1) fun r => ?_),
    Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨1, subset_span o⟩, fun t => one_ne_zero (congrArg Subtype.val t)⟩⟩, G, fun a => ⟨s a, q a⟩⟩
  · have t := (u.trans ((congrArg (span Ω (range x) * ·) (s 0).symm).trans (span_mul_span _ _ _))).le (m 1 j)
    rw [q]
    refine (span_le (p := (span Ω _).comap (LinearMap.mulLeft Ω Δ))).2 ?_ t
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨k, rfl⟩, rfl⟩
    exact subset_span ⟨(i, k), by simp only [map_mul, aeval_X, q]; exact mul_left_comm _ _ _⟩
  · rw [map_mul, aeval_X, q, mul_left_comm]
    refine (span_le (p := (span Ω _).comap (LinearMap.mulLeft Ω Δ))).2 ?_ ((s 1).ge (u.ge (mul_mem_mul (subset_span ⟨_, rfl⟩) (m 0 _))))
    rintro _ ⟨k, rfl⟩
    exact subset_span ⟨k, q 1 k⟩
theorem generic_point_structure.matrix_factorization_consequence (g : generic_point_structure Φ ℓ x) {m : ℕ} {w : Fin m → Fin (Φ.M + 1) → L} (h : period_lift_condition Φ.I Φ.κ w) :
    ∃ (c : Fin m → adjoin Ω (range (uncurry w))) (z : Fin m → _ → _), (∀ i, c i ≠ 0 ∧ w i = (adjoin Ω (range (uncurry w))).val ∘ (c i • z i)) ∧
      triple_absorption Φ.I ℓ Ω z ∧ adjoin Ω (range (uncurry z)) = ⊤ := by
  refine g.natural_transform_pullback_morphism.is_unit_of_is_unit_submodule Φ.pos (fun i => ⟨h.1 i, ?_⟩) ?_
  · have := h.2 {i}
    rwa [Finset.card_singleton, one_mul, show {a | ∃ k ∈ ({i} : Finset _), ∃ j, a = w k j} = range (w i) from Set.ext fun a => by
      simp [eq_comm]] at this
  · have := h.2 Finset.univ
    rwa [Finset.card_fin, show {a | ∃ k ∈ Finset.univ, ∃ j, a = w k j} = range (uncurry w) from Set.ext fun a => by simp [eq_comm]] at this

theorem transcendence_composition_result (fx : transcendence_basis_property_foundations_3) (mv : weight_extension_under_galois) (nu : existence_filter_structure) (specialized_dimension : trace_span_power_bound) : corollary_implication_foundations := by
  intro fin reduction_main_valuation_inequality Ω _ _ Φ
  have : good_ring Ω := { fg := Φ.top ▸ IntermediateField.fg_adjoin_of_finite (finite_range _), reg := Φ.reg }
  obtain ⟨R, _, _, ℓ, x, g⟩ := generic_point_exists Φ
  have := m_theorem g.top g.algebraic_elements_are_base
  obtain ⟨q, t, ht, monomial_eval_polynomial_representation_degree⟩ : ∃ q, ∃ t : Fin q → Ω, IsTranscendenceBasis ℚ t ∧ range t ⊆ range Φ.b := by
    have := algebraic_extension_from_algebraic_generators (Algebra.adjoin ℚ (range Φ.b)) Φ.top (adjoin_element_is_algebraic_generic_point_valuation _)
    obtain ⟨s, a, b⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (range Φ.b)
    have := ((finite_range _).subset a).fintype
    exact ⟨_, _, (isTranscendenceBasis_equiv (Fintype.equivFin s).symm).2 b, range_subset_iff.2 fun i => a (Subtype.coe_prop _)⟩
  obtain ⟨Y, _, _, _, _, y, hy, ty⟩ : ∃ (Y : Type) (_ : Field Y) (_ : Algebra Ω Y) (_ : Algebra Y R) (_ : IsScalarTower Ω Y R)
      (y : Fin Φ.κ → Y), algebraMap Y R ∘ y = tail_2 ℓ x ∧ adjoin Ω (range y) = ⊤ := ⟨_, _, _, _, inferInstance, adjoin_factorization Ω (tail_2 ℓ x)⟩
  have := m_theorem ty fun c h => by
    obtain ⟨d, e⟩ := IntermediateField.mem_bot.1 (g.algebraic_elements_are_base _ (h.algebraMap (A := R)))
    exact IntermediateField.mem_bot.2 ⟨d, (algebraMap Y R).injective ((IsScalarTower.algebraMap_apply Ω Y R d).symm.trans e)⟩
  obtain ⟨c, d, D, S, ok, rfl, rfl, rfl⟩ := g.sd fx nu specialized_dimension ht hy ty
  obtain ⟨a, n, e, pair_zero_eq_eq, f1, em⟩ := fin _ Ω Y R S ok
  obtain ⟨Δ, -, z, del⟩ := pair_zero_eq_eq.del
  have o : ∀ a, 1 ∈ S.E n a := fun a => S.power_bound_E (one_le.1 (one_le_pow_of_one_le' g.one_2 _))
  obtain ⟨A, G, hA⟩ := g.adjoin_element_reduction_mod_p (fun i => S.E n (a + i)) z (o _) em del
  refine ⟨A, _, q + 1, Φ.b, fun i => a + i, fun i m ν => ?_⟩
  by_cases ex : ∃ (K : Type) (_ : Field K) (_ : Algebra Ω K) (z : Fin m → _ → K), triple_absorption Φ.I ℓ Ω z ∧ adjoin Ω (range (uncurry z)) = ⊤
  swap
  · exact ⟨1, by simp, fun L _ _ _ _ _ _ _ w _ h _ => let ⟨_, z, _, p⟩ := g.matrix_factorization_consequence h; absurd ⟨_, _, _, z, p⟩ ex⟩
  obtain ⟨K, _, _, w, p, iterated_power_tower_bounded_height_finiteness⟩ := ex
  have := m_theorem iterated_power_tower_bounded_height_finiteness fun c => g.natural_transform_pullback_morphism.algebraic_elements_are_base p iterated_power_tower_bounded_height_finiteness
  choose ι hι using fun i => g.hom (p.1 i) (p.one_2 i)
  obtain ⟨-, choice_alpha_exponential_bound, choice_lower_bound⟩ := iterate_f_invariant_and_degree g.alg_closed_val_extension_root.1 ν
  have s0 : 0 < Φ.δ ^ ν := pow_pos (by have := Φ.two; omega) ν
  obtain ⟨k, hk⟩ := (nu Ω R _ _ S.x _ _ s0 (fun O o => (choice_lower_bound O (fun _ => o _) fun _ => o _).ge) fun j => choice_alpha_exponential_bound (subset_span ⟨j, rfl⟩)).exists
  obtain ⟨E, fr⟩ := (fx K _ (S.Z ι) good_ring.fg (by
    convert transcendence_basis_from_generic ht (p.2.isTranscendenceBasis_iff_isAlgebraic.2 (g.natural_transform_pullback_morphism.adjoin_algebraic_of_algebraically_independent p.1 iterated_power_tower_bounded_height_finiteness)) using 1
    exact _root_.funext (Sum.rec (fun _ => rfl) fun r => show ι r.1 (algebraMap Y R (S.y r.2)) = tail_2 ℓ (w r.1) r.2 by
      rw [← hι, coordinate_map_comp, ← hy]; rfl))).1
  obtain ⟨M, sp, hM⟩ := reduction_main_valuation_inequality _ (a + i) n e Ω Y R S ok ((Fin.forall_fin_two (p := fun i : Fin 2 => S.normalization_structure (a + i) n e)).2 ⟨pair_zero_eq_eq, f1⟩ i) K m ι _
    ((primrec_fst_of_tuple Φ.F)^[ν] S.x) _ k _ Φ.b ⟨E, fr⟩ s0 (le_antisymm (by rw [pow_add]; exact mul_le_mul_left choice_alpha_exponential_bound _) hk) monomial_eval_polynomial_representation_degree
    fun O o b => (choice_lower_bound O (fun c => IsScalarTower.algebraMap_apply ℚ Ω R c ▸ o c) b).ge
  have ne : M.Nonempty := nonempty_iff_ne_empty.2 fun t => by
    have : 1 ≤ span Ω M := sp.symm ▸ Finset.one_le_prod' fun r _ => Submodule.one_le.2 (Submodule.mem_map.2 ⟨1, o _, map_one (ι r)⟩)
    rw [t, span_empty, Submodule.one_le, Submodule.mem_bot] at this
    exact one_ne_zero this
  obtain ⟨C, C0, hC⟩ := exists_invertible_matrix_span_equivalence (Ω := Ω) (fun J : Fin m → Fin (A.r i) => ∏ r, ι r (G i (J r))) ne (by rw [sp, ← product_of_span_maps_eq_span_products, (hA i).1])
  refine ⟨C, C0, fun L _ _ _ _ n' D' y' v cr h hy' => ?_⟩
  obtain ⟨u, w', hu, p', wfinsupp_result⟩ := g.matrix_factorization_consequence h
  generalize adjoin Ω (range (uncurry v)) = F at u w' hu p' wfinsupp_result hy' ⊢
  obtain ⟨ψ, hψ⟩ := isomorphism_from_kernel_equality iterated_power_tower_bounded_height_finiteness (g.natural_transform_pullback_morphism.aeval_zero_iff_under_predicate p p')
  have ev : ∀ r, v r = (u r : L) • ((F.val.comp ψ).comp (ι r) ∘ S.x) := fun r => (hu r).2.trans (_root_.funext fun j =>
    congrArg (fun a : F => (u r : L) * a) ((hψ (r, j)).symm.trans (congrArg ψ (congrFun (hι r) j).symm)))
  have sj : ∀ b : F, ∃ c, ψ c = b := fun b => (adjoin_le_iff (T := ψ.fieldRange)).2 (range_subset_iff.2 fun s => ⟨_, hψ s⟩)
    (wfinsupp_result.ge (IntermediateField.mem_top (x := b)))
  obtain ⟨j, ring_int_embedding, hj⟩ := mv K L _ (F.val.comp ψ).toRingHom _ E n' D' y' fr cr fun r =>
    (sj ⟨y' r, hy' r⟩).imp fun _ e => congrArg Subtype.val e
  have var_index_eq : (∏ r, u r ^ (A.e + 1 + i) * ψ (ι r Δ)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun r _ =>
    mul_ne_zero (pow_ne_zero _ (hu r).1) ((map_ne_zero _).2 ((map_ne_zero _).2 z))
  refine ⟨F.val ((ψ j * ∏ r, u r ^ (a + i)) / ∏ r, u r ^ (A.e + 1 + i) * ψ (ι r Δ)), by rw [coe_val]; exact SetLike.coe_mem _,
    (map_ne_zero _).2 (div_ne_zero
    (mul_ne_zero ((map_ne_zero _).2 ring_int_embedding) (Finset.prod_ne_zero_iff.2 fun r _ => pow_ne_zero _ (hu r).1)) var_index_eq), fun J O U a_anticommutes_with_b => ?_⟩
  obtain ⟨integral_operator_analytic, u', r', E', fr', adjugate_times_eval, le⟩ := hj O U a_anticommutes_with_b
  have key := move _ O (hM _ (hC J) _ u' r' E' fr' adjugate_times_eval) (c := fun r => (u r : L)) fun r t => (hu r).1 (Subtype.ext t)
  have e1 : (C.map (algebraMap Ω L) *ᵥ to_function (A.P i) v) J =
      F.val ((∏ r, u r ^ (A.e + 1 + i) * ψ (ι r Δ)) * ψ (∑ J', C J J' • ∏ r, ι r (G i (J' r)))) := by
    simp only [mulVec, dotProduct, to_function, ev, eval_homogeneous_scaling_integral_nullstellensatz (A.hom i _), eval_analytic_at, (hA i).2, map_sum, map_prod, map_mul, map_pow, Finset.mul_sum,
      Algebra.smul_def (C J _), AlgHom.commutes, Finset.prod_mul_distrib, map_apply, AlgHom.comp_apply]
    exact Finset.sum_congr rfl fun _ _ => (mul_left_comm _ _ _).trans ((congrArg _ (mul_left_comm _ _ _)).trans (mul_assoc _ _ _).symm)
  generalize ∑ J', C J J' • ∏ r, ι r (G i (J' r)) = γ at key e1
  have e2 := fun r => (congrArg (primrec_fst_of_tuple Φ.F)^[ν] (ev r)).trans (iterate_f_commute_scalar _ _ ν)
  beta_reduce
  simp only [e2]
  rw [e1, ← map_mul, ← mul_assoc, div_mul_cancel₀ _ var_index_eq, show algebraMap Ω L ∘ Φ.b = (F.val.comp ψ).toRingHom ∘ algebraMap Ω K ∘ Φ.b from
    _root_.funext fun s => ((F.val.comp ψ).commutes _).symm]
  refine lt_of_le_of_lt ((pow_le_pow_left' ?_ _).trans_eq (mul_pow _ _ _)) (mul_lt_mul_of_pos_left key
    (pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 integral_operator_analytic)) _))
  refine le_trans (le_of_eq ?_) ((mul_le_mul_left le (O.valuation (F.val (ψ γ) * ∏ r, (u r : L) ^ (a + i)))).trans_eq ?_) <;>
    simp only [← map_mul O.valuation] <;> congr 1 <;> simp <;> ring
end
end transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.N
theorem transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.transcendence_composition_result : transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.corollary_implication_foundations := transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.N.transcendence_composition_result transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.transcendence_basis_property_foundations_2 transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.move transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.rational_theta_series transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.trace_in_span_power
