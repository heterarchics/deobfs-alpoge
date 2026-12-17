import Proofs.valuation_axiom_hierarchy

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.residue_map_valuation_evaluation
open valuation_derivation_degree.V Module
open scoped Classical

theorem span_from_surjective_functional {k A I : Type} [Field k] [AddCommGroup A] [Module k A] [FiniteDimensional k A] [Fintype I]
    (δ : A →ₗ[k] (I → k)) (hδ : Function.Surjective δ) {n : ℕ} (r : Fin n → A) (hr : LinearIndependent k r)
    (h0 : ∀ i, δ (r i) = 0) (hn : finrank k A ≤ n + Fintype.card I) {y : A} (hy : δ y = 0) :
    y ∈ Submodule.span k (Set.range r) := by
  have le : Submodule.span k (Set.range r) ≤ LinearMap.ker δ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact h0 i
  have e1 := LinearMap.finrank_range_add_finrank_ker δ
  rw [LinearMap.range_eq_top.2 hδ, finrank_top, finrank_fintype_fun_eq_card] at e1
  have e2 := finrank_span_eq_card hr
  rw [Fintype.card_fin] at e2
  rw [Submodule.eq_of_le_of_finrank_le le (by omega)]
  exact hy

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [transcendence_cone_data k F]

omit [IsAlgClosed k] [transcendence_cone_data k F] in
theorem almost_leq_div {D : valuation_finsupp_type k F} {P : place_type_measure_minkowski_constructions k F} {t y : F} (ht : t ≠ 0) (hD : D P = -P.to_fin_conversion t) (hy : y ∈ bounded_element_submodule D) :
    P.1 (y / t) ≤ 1 := by
  rw [map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 ht), P.v_factors_through_W ht, ← hD]
  exact hy P

omit [IsAlgClosed k] [transcendence_cone_data k F] in
theorem valuation_strict_bound_residue_map_valuation_evaluation {P : place_type_measure_minkowski_constructions k F} {t y : F} {n : ℤ} (ht : t ≠ 0) (hD : n < -P.to_fin_conversion t) (hy : P.1 y ≤ WithZero.exp n) :
    P.1 (y / t) < 1 := by
  rw [map_div₀, div_lt_one₀ ((Valuation.pos_iff _).2 ht), P.v_factors_through_W ht]
  exact hy.trans_lt (WithZero.exp_lt_exp.2 hD)

def gen_element_of_index_schanuel_main_existence (D : valuation_finsupp_type k F) (P : place_type_measure_minkowski_constructions k F) (t : F) (ht : t ≠ 0) (hD : D P = -P.to_fin_conversion t) : bounded_element_submodule D →ₗ[k] k where
  toFun y := P.ev (y / t)
  map_add' y z := by
    rw [Submodule.coe_add, add_div, P.ev_add_tree_pullback_submodule (almost_leq_div ht hD y.2) (almost_leq_div ht hD z.2)]
  map_smul' a y := by
    rw [Submodule.coe_smul, Algebra.smul_def, mul_div_assoc, P.val_X_multiplicative (valuation_unit_bound_valuation_derivation_degree P a) (almost_leq_div ht hD y.2),
      P.valuation_residue_unique (a := a) (by simp)]
    rfl

omit [IsAlgClosed k] [transcendence_cone_data k F] in
theorem sum_of_residues_is_indicator (A : Finset (place_type_measure_minkowski_constructions k F)) (P : place_type_measure_minkowski_constructions k F) : (∑ R ∈ A, scaled_y0 R) P = if P ∈ A then 1 else 0 := by
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply]

omit [IsAlgClosed k] [transcendence_cone_data k F] in
theorem degree_of_residue_sum (A : Finset (place_type_measure_minkowski_constructions k F)) : (∑ R ∈ A, scaled_y0 R).degree = A.card := by
  simp [map_sum]

theorem local_variable_finite_range [CharZero k] (left_kernel_of_one_minus_eps : combinatorial_structure_probabilistic_independence_bounds_2) (D : valuation_finsupp_type k F) (A : Finset (place_type_measure_minkowski_constructions k F)) (t : place_type_measure_minkowski_constructions k F → F)
    (ht : ∀ P, t P ≠ 0) (hD : ∀ P, D P = -P.to_fin_conversion (t P)) (hd : 2 * (genus_2 k F : ℤ) - 1 + A.card ≤ D.degree)
    (w : place_type_measure_minkowski_constructions k F → k) : ∃ y ∈ bounded_element_submodule D, ∀ P ∈ A, P.ev (y / t P) = w P := by
  obtain ⟨y, hy, h⟩ := (left_kernel_of_one_minus_eps k F).2 D (D - ∑ R ∈ A, scaled_y0 R) (fun P => by
      rw [Finsupp.sub_apply, sum_of_residues_is_indicator]; split_ifs <;> omega) (by rw [map_sub, degree_of_residue_sum]; omega)
    (fun P => algebraMap k F (w P) * t P) (fun P => by
      rw [map_mul, P.v_factors_through_W (ht P), ← hD]
      exact mul_le_of_le_one_left' (valuation_unit_bound_valuation_derivation_degree P _))
  refine ⟨y, hy, fun P hP => P.valuation_residue_unique ?_⟩
  have := valuation_strict_bound_residue_map_valuation_evaluation (P := P) (ht P) (n := (D - ∑ R ∈ A, scaled_y0 R) P) (by
    rw [Finsupp.sub_apply, sum_of_residues_is_indicator, ite_eq_left hP, hD]; omega) (h P)
  rw [Valuation.map_sub_swap]
  simpa [sub_div, ht P] using this

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K}

theorem pair_with_valuation_injective (V : lifted_valuation L W) : Function.Injective fun P => (⟨V, P⟩ : tower_solution L W) := fun _ _ e =>
  eq_of_heq (Sigma.mk.inj e).2

def fiber_of_p (N : Finset (tower_solution L W)) (V : lifted_valuation L W) : Finset (place_type_measure_minkowski_constructions (IsLocalRing.ResidueField W) V.residue_field_of_lift) :=
  N.preimage (fun P => ⟨V, P⟩) (pair_with_valuation_injective V).injOn

theorem fiber_preimage_membership {N : Finset (tower_solution L W)} {V : lifted_valuation L W} {P} : P ∈ fiber_of_p N V ↔ ⟨V, P⟩ ∈ N := Finset.mem_preimage

theorem primes_fiber_cardinality {f : L} {m : ℕ} {Q : Fin m → place_type_measure_minkowski_constructions K L} (ν : counting_bound_axioms W f Q) (V : lifted_valuation L W) :
    ((fiber_of_p ν.N V).card : ℤ) ≤ ν.count_in_N V :=
  Int.ofNat_le.2 (Finset.card_le_card_of_injOn (fun P => (⟨V, P⟩ : tower_solution L W))
    (fun P hP => by simpa using fiber_preimage_membership.1 hP) (pair_with_valuation_injective V).injOn)

theorem red_sum_integral (V : lifted_valuation L W) {n : ℕ} (e : Fin n → L) (he : ∀ i, e i ∈ V.V) (a : Fin n → W) :
    (∑ i, (a i : K) • e i) ∈ V.V ∧
      V.subgroup_map (∑ i, (a i : K) • e i) = ∑ i, IsLocalRing.residue W (a i) • V.subgroup_map (e i) := by
  have e1 : (∑ i, (a i : K) • e i) = ((∑ i, V.hahn_series_algebra_map_eventual_arithmetic_properties (a i) * ⟨e i, he i⟩ : V.V) : L) := by
    rw [AddSubmonoidClass.coe_finsetSum]
    exact Finset.sum_congr rfl fun i _ => Algebra.smul_def _ _
  rw [e1, V.extend_valuation_coe, map_sum]
  refine ⟨Subtype.property _, Finset.sum_congr rfl fun i _ => ?_⟩
  rw [map_mul, V.extend_valuation_mem (he i), Algebra.smul_def]
  rfl

end bounded_height_framework.filter_structure_shift_lift_convexity.residue_map_valuation_evaluation
