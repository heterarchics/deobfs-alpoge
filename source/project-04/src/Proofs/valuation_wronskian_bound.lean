import Proofs.valuation_wronskian_bound_2
import Proofs.dvr_and_derivations
import Proofs.valuation_power_discriminant
set_option autoImplicit false

namespace derivation_approximation_framework.dvr_transcendence_basis_embedding.existence_of_distinguished_element
open MvPolynomial IntermediateField Set transcendence_bounded_freeness.dual_pair_separation.J transcendence_bounded_freeness.Val reduction_valuation_roth
variable {k K L : Type} [Field k] [CharZero k] [Field K] [Field L] [Algebra k K] [Algebra k L] {n m : ℕ} {g : K}

theorem gt_degree_membership (lifted_char_poly_eval : implies_full_data) (valuation_extension_property_instance : valuation_extension_property_derivation_approximation_framework) [Algebra K L] [IsScalarTower k K L] [Algebra.IsAlgebraic K L] {z : Fin (n + 1) → K} {D : Fin (n + 1) → Derivation k K K}
    (f : tangent_space_structure z D) {D' : Fin (n + 1) → Derivation k L L} (c : ∀ b a, D' b (algebraMap K L a) = algebraMap K L (D b a)) (m0 : 0 < m) (degree_bound_s : g ≠ 0)
    (G : full_diophantine_data D m (fun _ => 1) g) (U : ValuationSubring L) (u : Fin (n + 1) → L) (u0 : u 0 ≠ 0) (p : U.valuation (u 0) < 1)
    (q : ∀ P : MvPolynomial (Fin n) k, P ≠ 0 → U.valuation (aeval (fun i => u i.succ) P) = 1) : U.valuation (algebraMap K L g) < U.valuation (det_valuation D' u) ^ m := by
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
  obtain ⟨w, h_world, h⟩ := G _ ⟨GT.dvr_derivations_transcendence.is_discrete_valuation_ring_of_valuation_powers (K := K) _ height_data_distance.1, fun c => show algebraMap K R _ ∈ U.comap _ from IsScalarTower.algebraMap_apply k K R c ▸ height_data_distance.2 c⟩
  rw [one_mul, ← map_pow] at h
  have h' : U.valuation (algebraMap K L g) ≤ U.valuation (algebraMap K L (wronskian_det_derivation_valuation_bounds_6 D w ^ m)) := (e _ _).1 ((valuation_comap_is_equiv_valuation_power_discriminant_bounds (algebraMap K R) _ _ _).1 h)
  have l : U.valuation (IsScalarTower.toAlgHom k R L (wronskian_det_derivation_valuation_bounds_6 E (algebraMap K R ∘ w) * v 0)) < 1 := e.lt_one_iff_lt_one.1 ((j E d _).2 h_world)
  have := tb.isAlgebraic_field
  have := charZero_of_injective_algebraMap (algebraMap k R).injective
  have s : ∀ i : Fin n, U.valuation ((IsScalarTower.toAlgHom k R L ∘ v) i.succ) = 1 := fun i => (congrArg _ (aeval_X _ i).symm).trans (q _ (X_ne_zero i))
  have t : U.valuation (algebraMap K L (wronskian_det_derivation_valuation_bounds_6 D w)) = U.valuation (det_valuation D' (IsScalarTower.toAlgHom k R L ∘ v)) *
      U.valuation (IsScalarTower.toAlgHom k R L (wronskian_det_derivation_valuation_bounds_6 E (algebraMap K R ∘ w) * v 0)) := by
    rw [(wronskian_algebra_map_commute c w).symm.trans (wronskian_jacobian_factorization d.dual (IsScalarTower.toAlgHom k R L) D' (algebraMap K R ∘ w)), discriminant_product_factorization (Fin.forall_fin_succ.2 ⟨u0, fun i =>
      (Valuation.pos_iff _).1 (one_pos.trans_eq (s i).symm)⟩), Fin.prod_univ_succ, map_mul, map_mul, map_mul, map_prod, Finset.prod_eq_one fun i _ => s i,
      mul_one, map_mul, map_mul]
    exact (mul_assoc _ _ _).trans ((mul_comm _ _).trans (mul_assoc _ _ _))
  rw [map_pow, map_pow, t] at h'
  exact h'.trans_lt (pow_lt_pow_left₀ (mul_lt_of_lt_one_right (zero_lt_iff.2 (left_ne_zero_of_mul (ne_zero_pow m0.ne'
    ((valuation_nonneg_of_nonzero ((map_ne_zero _).2 degree_bound_s)).trans_le h').ne'))) l) zero_le m0.ne')

theorem fin (valuation_extension_property_instance : valuation_extension_property_derivation_approximation_framework) (derivation_valuation_dichotomy : derivation_valuation_dichotomy_derivation_approximation_framework) (height_function_diameter_properties_from_analyticity : height_function_diameter_properties_derivation_approximation_framework) {z : Fin n → K} {D : Fin n → Derivation k K K} (f : tangent_space_structure z D) (m0 : 0 < m) (G : full_diophantine_data D m (fun _ => 1) g)
    (st : g ≠ 0 → ∀ O : ValuationSubring K, Over k O → O ≠ ⊤ → ∃ h, O.valuation g < O.valuation (det_valuation D h ^ m)) (O : ValuationSubring K) (o : Over k O) : cone_small_valuation D O m g 1 := by
  by_cases degree_bound_s : g = 0
  · exact ⟨0, fun _ => zero_mem O, by simp [degree_bound_s]⟩
  by_cases ne : O = ⊤
  · refine ⟨z, fun _ => ne.ge (ValuationSubring.mem_top _), ?_⟩
    rw [show wronskian_det_derivation_valuation_bounds_6 D z = 1 from (congrArg _ (Matrix.ext f.dual)).trans Matrix.det_one, map_one, one_pow, mul_one, O.valuation_le_one_iff]
    exact ne.ge (ValuationSubring.mem_top _)
  obtain ⟨_, t⟩ := exists_Top_element f.tb o ne
  obtain ⟨V, le, comap_uniformizer_surjectivity, main_conclusion_quotients_generate_valuation_conditions⟩ := t.edge_div_nat_map
  have o' : Over k V := fun c => le (o c)
  suffices h : ∃ a h, V.valuation a < 1 ∧ V.valuation g ≤ V.valuation (a * det_valuation D h) ^ m from h.elim fun a h => h.elim fun h l => setoid_ker_on_subset main_conclusion_quotients_generate_valuation_conditions m0 degree_bound_s l.1 l.2
  by_cases c : ∃ π, uniform_random_variable V π
  · obtain ⟨π, p0, p1, p2⟩ := c
    have height_data_distance : derivation_on_ideal_derivation_extension_algebraic k V := ⟨is_discrete_valuation_ring_of_valuation_powers V (π := ⟨π, (V.valuation_le_one_iff _).1 p1.le⟩) (fun e => p0 (congrArg Subtype.val e))
      (fun u => p1.ne ((V.valuation_eq_one_iff _).1 u)) fun x x0 => ((main_conclusion_quotients_generate_valuation_conditions π p0 p1).2.2 x fun e => x0 (Subtype.ext e)).elim fun M l =>
        power_2 V p0 p2 M x x.2 ((map_pow _ _ _).symm.trans_le ((valuation_comap_monotone V fun e => x0 (Subtype.ext e)).2 (le ((valuation_comap_monotone O fun e => x0 (Subtype.ext e)).1
          ((map_pow _ _ _).trans_le l))))), o'⟩
    obtain h | ⟨u, i, monomial_weight, un⟩ := derivation_valuation_dichotomy k K f.fg _ z D f V height_data_distance
    · obtain ⟨b, hb⟩ := V.valuation_surjective (max 1 (V.valuation g))
      obtain ⟨u, valuation_subring_from_family, h⟩ := h (b / π)
      rw [one_mul, pow_one, map_div₀, hb, div_le_iff₀' (valuation_nonneg_of_nonzero p0)] at h
      rw [discriminant_product_factorization (nonzero_discriminant_implies_nonzero_entries ((Valuation.ne_zero_iff _).1 (right_ne_zero_of_mul ((one_pos.trans_le (le_max_left _ _)).trans_le h).ne'))), map_mul] at h
      replace h := max_le_iff.1 (h.trans ((mul_le_mul_right (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (prod_mem fun i _ => valuation_subring_from_family i))) _).trans_eq
        (map_mul _ _ _).symm))
      exact ⟨π, u, p1, h.2.trans (le_self_pow₀ h.1 m0.ne')⟩
    · have h := ((height_function_diameter_properties_from_analyticity k K f.fg _ z D f V height_data_distance).2.1 u i m g 1 monomial_weight un).1 (G V height_data_distance)
      rw [one_mul, discriminant_product_factorization monomial_weight.1.1.ne_zero] at h
      refine ⟨_, u, ?_, h⟩
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), map_mul]
      exact mul_lt_one_of_lt_of_le monomial_weight.2.1 ((V.valuation_le_one_iff _).2 (prod_mem fun j _ => (valuation_extension_property_instance k K f.fg _ V u i monomial_weight).2.1 j))
  · obtain ⟨h, l⟩ := st degree_bound_s V o' comap_uniformizer_surjectivity
    have z0 := zero_le.trans_lt l
    obtain ⟨a, -, a1, e⟩ := generic_fiber V (fun π p0 p1 => by_contra fun x => c ⟨π, p0, p1, fun a a1 => not_lt.1 fun y => x ⟨a, a1, y⟩⟩) m
      (div_ne_zero degree_bound_s ((Valuation.pos_iff _).1 z0)) (by rwa [map_div₀, div_lt_one₀ z0])
    exact ⟨a, h, a1, by rwa [map_div₀, div_le_iff₀ z0, map_pow, ← mul_pow, ← map_mul] at e⟩

theorem alg_closed_case_valuation_wronskian (lifted_char_poly_eval : implies_full_data) (valuation_extension_property_instance : valuation_extension_property_derivation_approximation_framework) (derivation_valuation_dichotomy : derivation_valuation_dichotomy_derivation_approximation_framework) (height_function_diameter_properties_from_analyticity : height_function_diameter_properties_derivation_approximation_framework) (index_map_fin2_to_fin7 : ∀ (k L : Type) [Field k] [CharZero k] [Field L] [IsAlgClosed L] [Algebra k L] (n m : ℕ)
    (D : Fin (n + 1) → Derivation k L L) (y : Fin (n + 1) → L) (g : L), IsTranscendenceBasis k y → (∀ a b, D a (y b) = if a = b then 1 else 0) → 0 < m →
    (∀ (U : ValuationSubring L) (u : Fin (n + 1) → L), u 0 ≠ 0 → U.valuation (u 0) < 1 → (∀ P : MvPolynomial (Fin n) k, P ≠ 0 →
      U.valuation (aeval (fun i => u i.succ) P) = 1) → U.valuation g < U.valuation (det_valuation D u) ^ m) →
    ∀ U : ValuationSubring L, Over k U → U ≠ ⊤ → ∃ ζ, det_valuation D ζ ≠ 0 ∧ U.valuation g < U.valuation (det_valuation D ζ) ^ m) : derivation_trivial_action_derivation_approximation_framework := by
  intro k K _ _ _ _ fg σ _ _ z D f m m0 g G O o
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  have j : ∀ u, wronskian_det_derivation_valuation_bounds_6 (D ∘ e.symm) (u ∘ e.symm) = wronskian_det_derivation_valuation_bounds_6 D u := fun u => Matrix.det_submatrix_equiv_self e.symm (.of fun a b => D a (u b))
  have f' : tangent_space_structure (z ∘ e.symm) (D ∘ e.symm) := ⟨fg, f.tb.comp_equiv _, fun a b => (f.dual _ _).trans (if_congr e.symm.apply_eq_iff_eq rfl rfl)⟩
  have G' : full_diophantine_data (D ∘ e.symm) m (fun _ => 1) g := fun O d => (G O d).elim fun u h => ⟨u ∘ e.symm, fun _ => h.1 _, (j u).symm ▸ h.2⟩
  obtain ⟨u, a, b⟩ := fin valuation_extension_property_instance derivation_valuation_dichotomy height_function_diameter_properties_from_analyticity f' m0 G' (fun degree_bound_s V o ne => by
    cases n with
    | zero => exact (ne (eq_top_iff.2 fun x _ => algebraic_identity_TEPQ V o ((f'.tb.isEmpty_iff_isAlgebraic.1 inferInstance).1 x))).elim
    | succ n =>
      have := charZero_of_injective_algebraMap (algebraMap k K).injective
      choose D' c using fun b => derivation_extension_separable (L := AlgebraicClosure K) ((D ∘ e.symm) b)
      exact val_tendsto_inf c (index_map_fin2_to_fin7 k _ n m D' _ _ f'.tb.algebraMap_comp (fun a b => (c a _).trans (by rw [f'.dual]; split_ifs <;> simp)) m0
        (gt_degree_membership lifted_char_poly_eval valuation_extension_property_instance f' c m0 degree_bound_s G')) o ne) O o
  exact ⟨u ∘ e, fun _ => a _, by rwa [← j, Function.comp_assoc, e.self_comp_symm]⟩

end derivation_approximation_framework.dvr_transcendence_basis_embedding.existence_of_distinguished_element
