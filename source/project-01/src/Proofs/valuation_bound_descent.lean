import Proofs.valuation_height_bounds_13
import Proofs.transcendence_basis_transfer_3
import Proofs.valuation_wronskian_bound
import Proofs.approximation_main_result_2
import Proofs.derivation_valuation_approx
set_option autoImplicit false

namespace valuation_height_framework.valuation_bound_descent
open MvPolynomial IntermediateField Set transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J transcendence_bounded_freeness.Val reduction_valuation_roth derivation_approximation_framework derivation_approximation_framework.dvr_transcendence_basis_embedding
variable {k K L : Type} [Field k] [CharZero k] [Field K] [Field L] [Algebra k K] [Algebra k L] {n m : ℕ} {g : K}

theorem valuation_bound_with_derivations_valuation_bound_descent (main_result_6_2 : dense_implies_nonempty_extension) (valuation_extension_property_instance : valuation_extension_property_derivation_approximation_framework) [Algebra K L] [IsScalarTower k K L] [Algebra.IsAlgebraic K L] {z : Fin (n + 1) → K} {D : Fin (n + 1) → Derivation k K K}
    (f : derivation_approximation_framework.tangent_space_structure z D) {D' : Fin (n + 1) → Derivation k L L} (c : ∀ b a, D' b (algebraMap K L a) = algebraMap K L (D b a)) (m0 : 0 < m) (g_at_base : g ≠ 0)
    {ι : Type} [Fintype ι] {τ : ι → K} (G : ∀ O, derivation_on_ideal_derivation_extension_algebraic k O → ∃ i, tale_point_data D O m g (O.valuation (τ i))) (U : ValuationSubring L) (u : Fin (n + 1) → L) (u0 : u 0 ≠ 0)
    (p : U.valuation (u 0) < 1) (q : ∀ P : MvPolynomial (Fin n) k, P ≠ 0 → U.valuation (aeval (fun i => u i.succ) P) = 1) :
    U.valuation (algebraMap K L g) < U.valuation (det_valuation D' u) ^ m * value_group_of_family U (algebraMap K L ∘ τ) := by
  obtain ⟨R, rel_n_e_definable, right_mul_end⟩ : ∃ R : IntermediateField K L, FiniteDimensional K R ∧ ∀ i, u i ∈ R :=
    ⟨adjoin K (range u), finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x, fun i => subset_adjoin K _ ⟨i, rfl⟩⟩
  have := IsScalarTower.of_algebraMap_eq (R := k) (S := R) (A := L) fun _ => rfl
  obtain ⟨v, rfl⟩ : ∃ v : Fin (n + 1) → R, IsScalarTower.toAlgHom k R L ∘ v = u := ⟨fun i => ⟨_, right_mul_end i⟩, rfl⟩
  have := fg_top_iff.1 f.fg
  have fg : field_extension_finitely_generated k R := fg_top_iff.2 (.comp k K R)
  have e := existence_of_distinguished_element.valuation_comap_is_equiv_valuation_power_discriminant_bounds (algebraMap R L) U
  have p' := (e.lt_one_iff_lt_one (x := v 0)).2 p
  obtain ⟨a, b⟩ := existence_of_distinguished_element.is_unit_of_is_unit_submodule (k := k) _ (fun h => u0 (congrArg Subtype.val h)) p' fun P h =>
    e.eq_one_iff_eq_one.2 ((congrArg _ (comp_aeval_apply _ (IsScalarTower.toAlgHom k R L) P)).trans (q P h))
  have tb := a.isTranscendenceBasis_of_trdeg_le_of_finite (f.tb.algebraMap_comp (A := R)).cardinalMk_eq_trdeg.ge
  obtain ⟨height_data_distance, -, -, -, j, -⟩ := valuation_extension_property_instance k R fg _ _ v 0 ⟨tb, p', b⟩
  obtain ⟨E, d⟩ := (main_result_6_2 k R fg _ v tb).1.exists
  obtain ⟨i, w, h_world, h⟩ := G _ ⟨GT.dvr_derivations_transcendence.is_discrete_valuation_ring_of_valuation_powers (K := K) _ height_data_distance.1, fun c => show algebraMap K R _ ∈ U.comap _ from IsScalarTower.algebraMap_apply k K R c ▸ height_data_distance.2 c⟩
  rw [← map_pow, ← map_mul] at h
  have h' : U.valuation (algebraMap K L g) ≤ U.valuation (algebraMap K L (τ i * wronskian_2x2 D w ^ m)) := (e _ _).1 ((existence_of_distinguished_element.valuation_comap_is_equiv_valuation_power_discriminant_bounds (algebraMap K R) _ _ _).1 h)
  have l : U.valuation (IsScalarTower.toAlgHom k R L (wronskian_2x2 E (algebraMap K R ∘ w) * v 0)) < 1 := e.lt_one_iff_lt_one.1 ((j E d _).2 h_world)
  have := tb.isAlgebraic_field
  have := charZero_of_injective_algebraMap (algebraMap k R).injective
  have s : ∀ i : Fin n, U.valuation ((IsScalarTower.toAlgHom k R L ∘ v) i.succ) = 1 := fun i => (congrArg _ (aeval_X _ i).symm).trans (q _ (X_ne_zero i))
  have t : U.valuation (algebraMap K L (wronskian_2x2 D w)) = U.valuation (det_valuation D' (IsScalarTower.toAlgHom k R L ∘ v)) *
      U.valuation (IsScalarTower.toAlgHom k R L (wronskian_2x2 E (algebraMap K R ∘ w) * v 0)) := by
    rw [(wronskian_algebra_map_commute c w).symm.trans (wronskian_jacobian_factorization d.dual (IsScalarTower.toAlgHom k R L) D' (algebraMap K R ∘ w)), existence_of_distinguished_element.j_invariant_like (Fin.forall_fin_succ.2 ⟨u0, fun i =>
      (Valuation.pos_iff _).1 (one_pos.trans_eq (s i).symm)⟩), Fin.prod_univ_succ, map_mul, map_mul, map_mul, map_prod, Finset.prod_eq_one fun i _ => s i,
      mul_one, map_mul, map_mul]
    exact (mul_assoc _ _ _).trans ((mul_comm _ _).trans (mul_assoc _ _ _))
  rw [map_mul, map_mul, map_pow, map_pow, t] at h'
  have z0 := ((valuation_nonneg_of_nonzero ((map_ne_zero _).2 g_at_base)).trans_le h').ne'
  exact h'.trans_lt ((mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (mul_lt_of_lt_one_right (zero_lt_iff.2 (left_ne_zero_of_mul (ne_zero_pow m0.ne'
    (right_ne_zero_of_mul z0)))) l) zero_le m0.ne') (zero_lt_iff.2 (left_ne_zero_of_mul z0))).trans_le
      ((mul_comm _ _).trans_le (mul_le_mul' le_rfl (derivation_approximation_framework.valuation_le_sup_weight U (algebraMap K L ∘ τ) i))))

theorem main_property_from_hypotheses (valuation_extension_property_instance : valuation_extension_property_derivation_approximation_framework) (div_valuation_eq_one : derivation_valuation_dichotomy_derivation_approximation_framework) (height_function_diameter_properties_from_analyticity : height_function_diameter_properties_derivation_approximation_framework) {z : Fin n → K} {D : Fin n → Derivation k K K} (f : derivation_approximation_framework.tangent_space_structure z D) (m0 : 0 < m) (O : ValuationSubring K) (o : Over k O)
    (G : ∀ V, O ≤ V → derivation_on_ideal_derivation_extension_algebraic k V → tale_point_data D V m g 1) (st : g ≠ 0 → ∀ V, O ≤ V → V ≠ ⊤ → ∃ h, V.valuation g < V.valuation (det_valuation D h ^ m)) : tale_point_data D O m g 1 := by
  by_cases g_at_base : g = 0
  · exact ⟨0, fun _ => zero_mem O, by simp [g_at_base]⟩
  by_cases ne : O = ⊤
  · refine ⟨z, fun _ => ne.ge (ValuationSubring.mem_top _), ?_⟩
    rw [show wronskian_2x2 D z = 1 from (congrArg _ (Matrix.ext f.dual)).trans Matrix.det_one, map_one, one_pow, mul_one, O.valuation_le_one_iff]
    exact ne.ge (ValuationSubring.mem_top _)
  obtain ⟨_, t⟩ := exists_Top_element f.tb o ne
  obtain ⟨V, le, natural_transform_pullback_morphism, prod_type_decidable⟩ := t.edge_div_nat_map
  have o' : Over k V := fun c => le (o c)
  suffices h : ∃ a h, V.valuation a < 1 ∧ V.valuation g ≤ V.valuation (a * det_valuation D h) ^ m from h.elim fun a h => h.elim fun h l => existence_of_distinguished_element.submodule_family_from_aux prod_type_decidable m0 g_at_base l.1 l.2
  by_cases c : ∃ π, proper_analytic_action_data V π
  · obtain ⟨π, p0, p1, p2⟩ := c
    have height_data_distance : derivation_on_ideal_derivation_extension_algebraic k V := ⟨existence_of_distinguished_element.is_discrete_valuation_ring_of_valuation_powers V (π := ⟨π, (V.valuation_le_one_iff _).1 p1.le⟩) (fun e => p0 (congrArg Subtype.val e))
      (fun u => p1.ne ((V.valuation_eq_one_iff _).1 u)) fun x x0 => ((prod_type_decidable π p0 p1).2.2 x fun e => x0 (Subtype.ext e)).elim fun M l =>
        existence_of_distinguished_element.power_sum_product_bound V p0 p2 M x x.2 ((map_pow _ _ _).symm.trans_le ((valuation_le_of_comap_le V fun e => x0 (Subtype.ext e)).2 (le ((valuation_le_of_comap_le O fun e => x0 (Subtype.ext e)).1
          ((map_pow _ _ _).trans_le l))))), o'⟩
    obtain h | ⟨u, i, adjugate_times_eval, un⟩ := div_valuation_eq_one k K f.fg _ z D f V height_data_distance
    · obtain ⟨b, hb⟩ := V.valuation_surjective (max 1 (V.valuation g))
      obtain ⟨u, valuation_subring_from_family, h⟩ := h (b / π)
      rw [one_mul, pow_one, map_div₀, hb, div_le_iff₀' (valuation_nonneg_of_nonzero p0)] at h
      rw [existence_of_distinguished_element.j_invariant_like (existence_of_distinguished_element.pattern_combine_with_sequence ((Valuation.ne_zero_iff _).1 (right_ne_zero_of_mul ((one_pos.trans_le (le_max_left _ _)).trans_le h).ne'))), map_mul] at h
      replace h := max_le_iff.1 (h.trans ((mul_le_mul_right (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (prod_mem fun i _ => valuation_subring_from_family i))) _).trans_eq
        (map_mul _ _ _).symm))
      exact ⟨π, u, p1, h.2.trans (le_self_pow₀ h.1 m0.ne')⟩
    · have h := ((height_function_diameter_properties_from_analyticity k K f.fg _ z D f V height_data_distance).2.1 u i m g 1 adjugate_times_eval un).1 (G V le height_data_distance)
      rw [one_mul, existence_of_distinguished_element.j_invariant_like adjugate_times_eval.1.1.ne_zero] at h
      refine ⟨_, u, ?_, h⟩
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), map_mul]
      exact mul_lt_one_of_lt_of_le adjugate_times_eval.2.1 ((V.valuation_le_one_iff _).2 (prod_mem fun j _ => (valuation_extension_property_instance k K f.fg _ V u i adjugate_times_eval).2.1 j))
  · obtain ⟨h, l⟩ := st g_at_base V le natural_transform_pullback_morphism
    have z0 := zero_le.trans_lt l
    obtain ⟨a, -, a1, e⟩ := existence_of_distinguished_element.generic_fiber V (fun π p0 p1 => by_contra fun x => c ⟨π, p0, p1, fun a a1 => not_lt.1 fun y => x ⟨a, a1, y⟩⟩) m
      (div_ne_zero g_at_base ((Valuation.pos_iff _).1 z0)) (by rwa [map_div₀, div_lt_one₀ z0])
    exact ⟨a, h, a1, by rwa [map_div₀, div_le_iff₀ z0, map_pow, ← mul_pow, ← map_mul] at e⟩

theorem descend_valuation_bound_to_base [IsAlgClosed L] [Algebra K L] [IsScalarTower k K L] [Algebra.IsAlgebraic K L] {O : ValuationSubring K} {D : Fin n → Derivation k K K}
    {D' : Fin n → Derivation k L L} (c : ∀ b a, D' b (algebraMap K L a) = algebraMap K L (D b a))
    (h : ∀ U : ValuationSubring L, (U.valuation.comap (algebraMap K L)).IsEquiv O.valuation → Over k U → U ≠ ⊤ →
      ∃ ζ, det_valuation D' ζ ≠ 0 ∧ U.valuation (algebraMap K L g) < U.valuation (det_valuation D' ζ) ^ m) (o : Over k O) (ne : O ≠ ⊤) :
    ∃ h, O.valuation g < O.valuation (det_valuation D h ^ m) := by
  have := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨U, e⟩ := exists_valuation_subring_equiv (algebraMap K L) O.valuation
  have membership_predicate_from_set_family : ∀ x, algebraMap K L x ∈ U ↔ x ∈ O := fun x => (U.valuation_le_one_iff _).symm.trans (e.le_one_iff_le_one.trans (O.valuation_le_one_iff _))
  have o' : ∀ c, algebraMap k L c ∈ U := fun c => IsScalarTower.algebraMap_apply k K L c ▸ (membership_predicate_from_set_family _).2 (o c)
  obtain ⟨ζ, z, l⟩ := h U e o' fun t => ne (eq_top_iff.2 fun x _ => (membership_predicate_from_set_family x).1 (t.ge (ValuationSubring.mem_top _)))
  obtain ⟨h, -, l'⟩ := affine_set (O := U) (T := (univ : Set K)) (fun a => matrix_det_factorization D' (algebraMap K L a)) (matrix_det_factorization D' ∘ ζ) (fun i => quotient_property (K := K)
    (fun m => by simpa using o' (m : k)⁻¹) (fun a => Submodule.subset_span ⟨a, trivial, rfl⟩) (Algebra.IsAlgebraic.isAlgebraic (ζ i))) z
  refine ⟨h, e.lt_iff_lt.1 (l.trans_le ((pow_le_pow_left' (l'.trans_eq (congrArg _ ?_)) m).trans_eq (map_pow (U.valuation.comap (algebraMap K L)) _ m).symm))⟩
  exact (congrArg _ (Matrix.ext fun i a => (congrArg (· / _) (c a _)).trans (map_div₀ _ _ _).symm)).trans ((algebraMap K L).map_det _).symm

theorem valuation_bound_modulo_element {z : Fin (n + 1) → K} {D : Fin (n + 1) → Derivation k K K} (f : derivation_approximation_framework.tangent_space_structure z D) (m0 : 0 < m) {ι : Type} [Fintype ι] (τ : ι → K)
    (r : ∀ D' : Fin (n + 1) → Derivation k (AlgebraicClosure K) (AlgebraicClosure K), (∀ b a, D' b (algebraMap K _ a) = algebraMap K _ (D b a)) →
      ∀ U u, transcendence_bounded_freeness.transcendental_valuation_approximation_2 k U u → U.valuation (algebraMap K _ g) < U.valuation (det_valuation D' u) ^ m * value_group_of_family U (algebraMap K _ ∘ τ))
    {O : ValuationSubring K} (o : Over k O) (ne : O ≠ ⊤) {b : K} (hb : ∀ i, O.valuation (τ i) ≤ O.valuation b) :
    ∃ h, O.valuation (g / b) < O.valuation (det_valuation D h ^ m) := by
  have := charZero_of_injective_algebraMap (algebraMap k K).injective
  choose D' c using fun b => derivation_extension_separable (L := AlgebraicClosure K) (D b)
  obtain ⟨l, ⟨ε⟩⟩ := Finite.exists_equiv_fin ι
  refine descend_valuation_bound_to_base c (fun U e C_r2_times_combined_plus_T_pow base_u_squared => ?_) o ne
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) g) m0
  have cr : transcendence_bounded_freeness.dual_transcendence_basis_transcendence_bounded_freeness k D' (algebraMap K _ ∘ z) := ⟨f.tb.algebraMap_comp, fun a b => (c a _).trans (by rw [f.dual]; split_ifs <;> simp)⟩
  obtain ⟨ζ, hz, w⟩ := transcendence_bounded_freeness.transcendental_valuation_approximation_2.approximation_statement_proved k _ n D' _ cr γ m l (algebraMap K _ ∘ τ ∘ ε.symm) m0 (fun W u a => by
    rw [← map_pow, hγ, derivation_eq_valuation_lemmas]
    exact (r D' c W u a).trans_le (mul_le_mul' le_rfl (Finset.sup_le fun i _ => by simpa using derivation_approximation_framework.valuation_le_sup_weight W (algebraMap K _ ∘ τ ∘ ε.symm) (ε i)))) U C_r2_times_combined_plus_T_pow base_u_squared
  have p : ∏ j, ζ j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => (hz j).1
  refine ⟨ζ, (derivation_product_formula_valuation_lemmas cr hz).trans_ne (inv_ne_zero p), ?_⟩
  replace w : _ < U.valuation (algebraMap K _ b) := w.trans_le (Finset.sup_le fun i _ => (e _ _).2 (hb _))
  rw [map_mul, mul_pow, ← map_pow, hγ] at w
  rwa [derivation_product_formula_valuation_lemmas cr hz, map_inv₀, inv_pow, ← one_div, lt_div_iff₀ (pow_pos (valuation_nonneg_of_nonzero p) m), map_div₀, map_div₀, div_mul_eq_mul_div, div_lt_one₀ (zero_le.trans_lt w)]

theorem derivation_order_bound_from_hypotheses (main_result_6_2 : derivation_approximation_framework.dense_implies_nonempty_extension) (valuation_extension_property_instance : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) (div_valuation_eq_one : derivation_approximation_framework.derivation_valuation_dichotomy_derivation_approximation_framework) (height_function_diameter_properties_from_analyticity : derivation_approximation_framework.height_function_diameter_properties_derivation_approximation_framework) : valuation_height_framework.derivation_order_bound := by
  intro k K _ _ _ _ n z D cd m m0 ι _ s c g G O o group_span_via_action
  have f : derivation_approximation_framework.tangent_space_structure z D := ⟨cd.1, cd.2.1, fun a b => (congrFun₂ cd.2.2 a b).trans Matrix.one_apply⟩
  refine main_property_from_hypotheses valuation_extension_property_instance div_valuation_eq_one height_function_diameter_properties_from_analyticity f m0 O o (fun V le d => (G V d).mono (pow_le_one' (ht_monotone_in_diameter le_rfl fun i => (V.valuation_le_one_iff _).2 (le (group_span_via_action i))) c)) fun g_at_base V le ne => ?_
  have o' : Over k V := fun c => le (o c)
  cases n with
  | zero => exact (ne (eq_top_iff.2 fun x _ => existence_of_distinguished_element.adjoin_algebraic_of_algebraically_independent V o' ((f.tb.isEmpty_iff_isAlgebraic.1 inferInstance).1 x))).elim
  | succ n =>
    rw [← div_one g]
    refine valuation_bound_modulo_element f m0 (fun i : Option ι => i.elim 1 s ^ c) (fun D' e U u a => valuation_bound_with_derivations_valuation_bound_descent main_result_6_2 valuation_extension_property_instance f e m0 g_at_base (fun W d => ?_) U u a.2.1 a.2.2.1 a.2.2.2) o' ne fun i => ?_
    · obtain ⟨β, h, -, e⟩ := height_attained s W
      obtain ⟨i, rfl⟩ : ∃ i : Option ι, i.elim 1 s = β := h.elim (fun h => ⟨none, h.symm⟩) fun ⟨i, h⟩ => ⟨some i, h⟩
      exact ⟨i, (G W d).mono (by rw [map_pow, e])⟩
    · rw [map_one, V.valuation_le_one_iff]
      exact pow_mem (by cases i; exacts [one_mem V, le (group_span_via_action _)]) c

end valuation_height_framework.valuation_bound_descent
