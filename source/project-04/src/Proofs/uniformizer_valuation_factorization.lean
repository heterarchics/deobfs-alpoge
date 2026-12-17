import Proofs.valuation_wronskian_bound_2
import Proofs.dvr_and_derivations
import Proofs.valuation_power_discriminant
import Proofs.integer_combination_valuation
set_option autoImplicit false

namespace derivation_approximation_framework.valuation_subring_algebra_extension_invariance.uniformizer_valuation_bound_factorization
open MvPolynomial IntermediateField Set transcendence_bounded_freeness.dual_pair_separation.J transcendence_bounded_freeness.Val reduction_valuation_roth derivation_approximation_framework.dvr_transcendence_basis_embedding.existence_of_distinguished_element
open derivation_approximation_framework.integer_combination_valuation (decision_tree_structure)
variable {k K L : Type} [Field k] [CharZero k] [Field K] [Field L] [Algebra k K] [Algebra k L] {n m : ℕ} {g : K}

theorem ceil_2 (m : ℕ) : m + 1 - (m + 1) ⌈/⌉ (m + 1) = m := by
  rw [Nat.ceilDiv_eq_add_pred_div, show m + 1 + (m + 1) - 1 = m + (m + 1) by omega, Nat.add_div_right _ m.succ_pos,
    Nat.div_eq_of_lt m.lt_succ_self]
  omega
theorem le_of_le_default {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {G P J T : Γ} (h : G * P ^ m ≤ (J * T) ^ (m + 1)) (l : T ≤ P) (p1 : P < 1)
    (p0 : 0 < P) (degree_bound_s : 0 < G) : G < J ^ (m + 1) := by
  have a := h.trans (pow_le_pow_left' (mul_le_mul_right l J) _)
  rw [mul_pow, pow_succ' P, ← mul_assoc] at a
  have b := le_of_mul_le_mul_right a (pow_pos p0 m)
  exact b.trans_lt (mul_lt_of_lt_one_right (zero_lt_iff.2 (left_ne_zero_of_mul (degree_bound_s.trans_le b).ne')) p1)
theorem pair_AD_satisfies {O : ValuationSubring K} (d : IsDiscreteValuationRing O) : ∃ π, uniform_random_variable O π := by
  obtain ⟨π, h⟩ := IsDiscreteValuationRing.exists_irreducible O
  refine ⟨π, fun e => h.ne_zero (Subtype.ext e), (O.valuation_lt_one_iff π).1 h.not_isUnit, fun a l => ?_⟩
  have := (O.valuation_lt_one_iff ⟨a, (O.valuation_le_one_iff _).1 l.le⟩).2 l
  rw [h.maximalIdeal_eq, Ideal.mem_span_singleton] at this
  obtain ⟨c, e⟩ := this
  rw [show a = π * c from congrArg Subtype.val e, map_mul]
  exact mul_le_of_le_one_right' (O.valuation_le_one c)
theorem implies_loc {z : Fin n → K} {D : Fin n → Derivation k K K} (f : tangent_space_structure z D)
    (G : ∀ O, derivation_on_ideal_derivation_extension_algebraic k O → ∀ π, uniform_random_variable O π → cone_small_valuation D O (m + 1) (g * π ^ m) 1) {O : ValuationSubring K} (d : derivation_on_ideal_derivation_extension_algebraic k O) :
    ∃ (h : Fin n → K) (π : K), π ≠ 0 ∧ O.valuation π < 1 ∧ O.valuation (g * π ^ m) ≤ O.valuation (wronskian_det_derivation_valuation_bounds_6 D h ^ (m + 1)) ∧
      O.valuation (∏ j, h j) ≤ O.valuation π := by
  obtain ⟨π, u⟩ := pair_AD_satisfies d.1
  obtain ⟨w, h_world, h⟩ := G O d π u
  obtain ⟨Q, i, q_bracket_bound, pm_identity⟩ := integer_combination_valuation.rel f.tb d.2 (fun t => u.2.1.not_ge ((map_one _).symm.trans_le
    ((valuation_comap_monotone O u.1).2 (t.ge (ValuationSubring.mem_top _))))) h_world
  refine ⟨Function.update w i (aeval w Q), π, u.1, u.2.1, h.trans_eq ?_, ?_⟩
  · rw [map_pow, integer_combination_valuation.derivation_eval_update, map_mul, pm_identity, one_mul, one_mul]
  · rw [Finset.prod_update_of_mem (Finset.mem_univ i), map_mul]
    exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (prod_mem fun i _ => h_world i))).trans (u.2.2 _ q_bracket_bound)

theorem gt_degree_membership (lifted_char_poly_eval : implies_full_data) (valuation_extension_property_instance : valuation_extension_property_derivation_approximation_framework) [Algebra K L] [IsScalarTower k K L] [Algebra.IsAlgebraic K L] {z : Fin (n + 1) → K} {D : Fin (n + 1) → Derivation k K K}
    (f : tangent_space_structure z D) {D' : Fin (n + 1) → Derivation k L L} (c : ∀ b a, D' b (algebraMap K L a) = algebraMap K L (D b a)) (degree_bound_s : g ≠ 0)
    (G : ∀ O, derivation_on_ideal_derivation_extension_algebraic k O → ∀ π, uniform_random_variable O π → cone_small_valuation D O (m + 1) (g * π ^ m) 1) (U : ValuationSubring L) (u : Fin (n + 1) → L) (u0 : u 0 ≠ 0)
    (p : U.valuation (u 0) < 1) (q : ∀ P : MvPolynomial (Fin n) k, P ≠ 0 → U.valuation (aeval (fun i => u i.succ) P) = 1) :
    U.valuation (algebraMap K L g) < U.valuation (det_valuation D' u) ^ (m + 1) := by
  obtain ⟨R, cubic_polynomial_derivation_existence_localization, membership_valuation_iff⟩ : ∃ R : IntermediateField K L, FiniteDimensional K R ∧ ∀ i, u i ∈ R :=
    ⟨adjoin K (range u), finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x, fun i => subset_adjoin K _ ⟨i, rfl⟩⟩
  have := IsScalarTower.of_algebraMap_eq (R := k) (S := R) (A := L) fun _ => rfl
  obtain ⟨v, rfl⟩ : ∃ v : Fin (n + 1) → R, IsScalarTower.toAlgHom k R L ∘ v = u := ⟨fun i => ⟨_, membership_valuation_iff i⟩, rfl⟩
  have := fg_top_iff.1 f.fg
  have fg : field_extension_finitely_generated k R := fg_top_iff.2 (.comp k K R)
  have e := valuation_comap_is_equiv_valuation_power_discriminant_bounds (algebraMap R L) U
  have p' := (e.lt_one_iff_lt_one (x := v 0)).2 p
  obtain ⟨a, b⟩ := ite_one_zero (k := k) _ (fun h => u0 (congrArg Subtype.val h)) p' fun P h =>
    e.eq_one_iff_eq_one.2 ((congrArg _ (comp_aeval_apply _ (IsScalarTower.toAlgHom k R L) P)).trans (q P h))
  have tb := a.isTranscendenceBasis_of_trdeg_le_of_finite (f.tb.algebraMap_comp (A := R)).cardinalMk_eq_trdeg.ge
  obtain ⟨height_data_distance, -, -, -, j, -⟩ := valuation_extension_property_instance k R fg _ _ v 0 ⟨tb, p', b⟩
  obtain ⟨E, d⟩ := (lifted_char_poly_eval k R fg _ v tb).1.exists
  obtain ⟨w, π, p0, p1, h, hp⟩ := implies_loc f G ⟨GT.dvr_derivations_transcendence.is_discrete_valuation_ring_of_valuation_powers (K := K) _ height_data_distance.1,
    fun c => show algebraMap K R _ ∈ U.comap _ from IsScalarTower.algebraMap_apply k K R c ▸ height_data_distance.2 c⟩
  have h' : U.valuation (algebraMap K L (g * π ^ m)) ≤ U.valuation (algebraMap K L (wronskian_det_derivation_valuation_bounds_6 D w ^ (m + 1))) :=
    (e _ _).1 ((valuation_comap_is_equiv_valuation_power_discriminant_bounds (algebraMap K R) _ _ _).1 h)
  have p2 : U.valuation (algebraMap K L π) < 1 := e.lt_one_iff_lt_one.1 ((valuation_comap_is_equiv_valuation_power_discriminant_bounds (algebraMap K R) _).lt_one_iff_lt_one.1 p1)
  have l1 : (U.comap (algebraMap R L)).valuation (algebraMap K R (∏ j, w j)) ≤ (U.comap (algebraMap R L)).valuation (algebraMap K R π) :=
    (valuation_comap_is_equiv_valuation_power_discriminant_bounds (algebraMap K R) _ _ _).1 hp
  rw [map_prod, map_prod] at l1
  have l : U.valuation (IsScalarTower.toAlgHom k R L (wronskian_det_derivation_valuation_bounds_6 E (algebraMap K R ∘ w) * v 0)) ≤ U.valuation (algebraMap K L π) :=
    (e _ _).1 ((j E d (algebraMap K R ∘ w)).1.trans l1)
  have := tb.isAlgebraic_field
  have := charZero_of_injective_algebraMap (algebraMap k R).injective
  have s : ∀ i : Fin n, U.valuation ((IsScalarTower.toAlgHom k R L ∘ v) i.succ) = 1 := fun i => (congrArg _ (aeval_X _ i).symm).trans (q _ (X_ne_zero i))
  have t : U.valuation (algebraMap K L (wronskian_det_derivation_valuation_bounds_6 D w)) = U.valuation (det_valuation D' (IsScalarTower.toAlgHom k R L ∘ v)) *
      U.valuation (IsScalarTower.toAlgHom k R L (wronskian_det_derivation_valuation_bounds_6 E (algebraMap K R ∘ w) * v 0)) := by
    rw [(wronskian_algebra_map_commute c w).symm.trans (wronskian_jacobian_factorization d.dual (IsScalarTower.toAlgHom k R L) D' (algebraMap K R ∘ w)), discriminant_product_factorization (Fin.forall_fin_succ.2 ⟨u0, fun i =>
      (Valuation.pos_iff _).1 (one_pos.trans_eq (s i).symm)⟩), Fin.prod_univ_succ, map_mul, map_mul, map_mul, map_prod, Finset.prod_eq_one fun i _ => s i,
      mul_one, map_mul, map_mul]
    exact (mul_assoc _ _ _).trans ((mul_comm _ _).trans (mul_assoc _ _ _))
  simp only [map_mul, map_pow] at h'
  rw [t] at h'
  exact le_of_le_default h' l p2 (valuation_nonneg_of_nonzero ((map_ne_zero _).2 p0)) (valuation_nonneg_of_nonzero ((map_ne_zero _).2 degree_bound_s))

omit [CharZero k] in
theorem fin {z : Fin n → K} {D : Fin n → Derivation k K K} (f : tangent_space_structure z D) (degree_bound_s : g ≠ 0)
    (st : ∀ O : ValuationSubring K, Over k O → O ≠ ⊤ → ∃ h, O.valuation g < O.valuation (det_valuation D h ^ (m + 1))) (O : ValuationSubring K)
    (o : Over k O) : ∃ (ι : Type) (_ : Fintype ι) (e : ι → K) (h : Fin n → K), (∀ j, e j ≠ 0 ∧ e j ∈ O) ∧ (∀ i, decision_tree_structure e (h i)) ∧
      g = (∏ j, e j) * (wronskian_det_derivation_valuation_bounds_6 D h / ∏ c, h c) ^ (m + 1) := by
  classical
  by_cases ne : O = ⊤
  · subst ne
    have p0 : ∏ j, z j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => f.tb.1.ne_zero j
    have eval2_hom_from_subring : wronskian_det_derivation_valuation_bounds_6 D z ≠ 0 := ((congrArg Matrix.det (Matrix.ext f.dual)).trans Matrix.det_one).trans_ne one_ne_zero
    have q0 := pow_ne_zero (m + 1) (div_ne_zero eval2_hom_from_subring p0)
    refine ⟨Option (Fin n), inferInstance, fun o => o.elim (g / (wronskian_det_derivation_valuation_bounds_6 D z / ∏ j, z j) ^ (m + 1) / ∏ j, z j) z, z,
      Option.forall.2 ⟨⟨div_ne_zero (div_ne_zero degree_bound_s q0) p0, trivial⟩, fun i => ⟨f.tb.1.ne_zero i, trivial⟩⟩,
      fun i => decision_tree_structure.gen (e := fun o : Option (Fin n) => o.elim _ z) (some i), ?_⟩
    simp only [Fintype.prod_option, Option.elim]
    rw [div_mul_cancel₀ _ p0, div_mul_cancel₀ _ q0]
  obtain ⟨_, t⟩ := exists_Top_element f.tb o ne
  obtain ⟨V, le, comap_uniformizer_surjectivity, main_conclusion_quotients_generate_valuation_conditions⟩ := t.edge_div_nat_map
  obtain ⟨h, l⟩ := st V (fun c => le (o c)) comap_uniformizer_surjectivity
  have z0 := zero_le.trans_lt l
  have n0 := (Valuation.pos_iff _).1 z0
  have h0 : ∀ j, h j ≠ 0 := fun j e => ne_zero_pow m.succ_ne_zero n0 (Matrix.det_eq_zero_of_row_eq_zero j fun a => by simp [complex_linear_part_one, e])
  obtain ⟨ι, _, e, p, q, r⟩ := integer_combination_valuation.split (main_conclusion_quotients_generate_valuation_conditions _ (div_ne_zero degree_bound_s n0) (by rwa [map_div₀, div_lt_one₀ z0])) (Finset.univ.image h)
    (Finset.forall_mem_image.2 fun i _ => h0 i)
  refine ⟨ι, inferInstance, e, h, p, fun i => r _ (Finset.mem_image_of_mem h (Finset.mem_univ i)), ?_⟩
  rw [q, discriminant_product_factorization h0, mul_div_cancel_left₀ _ (Finset.prod_ne_zero_iff.2 fun j _ => h0 j), div_mul_cancel₀ _ n0]

theorem factorization_over_alg_closed (lifted_char_poly_eval : implies_full_data) (valuation_extension_property_instance : valuation_extension_property_derivation_approximation_framework) (index_map_fin2_to_fin7 : ∀ (k L : Type) [Field k] [CharZero k] [Field L] [IsAlgClosed L] [Algebra k L] (n m : ℕ)
    (D : Fin (n + 1) → Derivation k L L) (y : Fin (n + 1) → L) (g : L), IsTranscendenceBasis k y → (∀ a b, D a (y b) = if a = b then 1 else 0) → 0 < m →
    (∀ (U : ValuationSubring L) (u : Fin (n + 1) → L), u 0 ≠ 0 → U.valuation (u 0) < 1 → (∀ P : MvPolynomial (Fin n) k, P ≠ 0 →
      U.valuation (aeval (fun i => u i.succ) P) = 1) → U.valuation g < U.valuation (det_valuation D u) ^ m) →
    ∀ U : ValuationSubring L, Over k U → U ≠ ⊤ → ∃ ζ, det_valuation D ζ ≠ 0 ∧ U.valuation g < U.valuation (det_valuation D ζ) ^ m)
    {σ : Type} [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K} (f : tangent_space_structure z D) (degree_bound_s : g ≠ 0)
    (G : ∀ O, derivation_on_ideal_derivation_extension_algebraic k O → ∀ π, uniform_random_variable O π → cone_small_valuation D O (m + 1) (g * π ^ m) 1) (O : ValuationSubring K) (o : Over k O) :
    ∃ (l : ℕ) (e : Fin l → K) (h : σ → K), (∀ j, e j ∈ O) ∧ (∀ i, decision_tree_structure e (h i)) ∧ g = (∏ j, e j) * (wronskian_det_derivation_valuation_bounds_6 D h / ∏ c, h c) ^ (m + 1) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  have j : ∀ u, wronskian_det_derivation_valuation_bounds_6 (D ∘ e.symm) (u ∘ e.symm) = wronskian_det_derivation_valuation_bounds_6 D u := fun u => Matrix.det_submatrix_equiv_self e.symm (.of fun a b => D a (u b))
  have f' : tangent_space_structure (z ∘ e.symm) (D ∘ e.symm) := ⟨f.fg, f.tb.comp_equiv _, fun a b => (f.dual _ _).trans (if_congr e.symm.apply_eq_iff_eq rfl rfl)⟩
  have G' : ∀ O, derivation_on_ideal_derivation_extension_algebraic k O → ∀ π, uniform_random_variable O π → cone_small_valuation (D ∘ e.symm) O (m + 1) (g * π ^ m) 1 := fun O d π u =>
    (G O d π u).elim fun u h => ⟨u ∘ e.symm, fun _ => h.1 _, (j u).symm ▸ h.2⟩
  obtain ⟨ι, _, ε, h, p, r, s⟩ := fin (m := m) f' degree_bound_s (fun V o ne => by
    cases n with
    | zero => exact (ne (eq_top_iff.2 fun x _ => algebraic_identity_TEPQ V o ((f'.tb.isEmpty_iff_isAlgebraic.1 inferInstance).1 x))).elim
    | succ n =>
      have := charZero_of_injective_algebraMap (algebraMap k K).injective
      choose D' c using fun b => derivation_extension_separable (L := AlgebraicClosure K) ((D ∘ e.symm) b)
      exact val_tendsto_inf c (index_map_fin2_to_fin7 k _ n (m + 1) D' _ _ f'.tb.algebraMap_comp (fun a b => (c a _).trans (by rw [f'.dual]; split_ifs <;> simp))
        m.succ_pos (gt_degree_membership lifted_char_poly_eval valuation_extension_property_instance f' c degree_bound_s G')) o ne) O o
  have a : ∀ i, decision_tree_structure (ε ∘ (Fintype.equivFin ι).symm) (ε i) := fun i => by
    simpa using decision_tree_structure.gen (e := ε ∘ (Fintype.equivFin ι).symm) (Fintype.equivFin ι i)
  refine ⟨_, ε ∘ (Fintype.equivFin ι).symm, h ∘ e, fun j => (p _).2, fun i => (r _).trace_and_rank_formula (fun j => (p _).1) a, ?_⟩
  rw [← j, Function.comp_assoc, e.self_comp_symm, show ∏ c, (h ∘ e) c = _ from e.prod_comp h,
    show ∏ j, (ε ∘ (Fintype.equivFin ι).symm) j = _ from (Fintype.equivFin ι).symm.prod_comp ε]
  exact s

end derivation_approximation_framework.valuation_subring_algebra_extension_invariance.uniformizer_valuation_bound_factorization
