import Proofs.transcendence_main_result

set_option autoImplicit false
noncomputable section
namespace ideal_saturation_main_theorems.K.valuation_extension_construction_2
open IntermediateField reduction_valuation_roth derivation_approximation_framework GT Set transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J valuation_height_framework valuation_height_framework.valuation_comap_wronskian_bounds Classical
open Fintype (card)
variable {Ω R : Type} [Field Ω] [Field R] [Algebra Ω R] {n q : ℕ}
theorem valuation_bound_from_derivations_valuation_extension_construction_3 [CharZero Ω] (div_valuation_eq_one : derivation_valuation_dichotomy_derivation_approximation_framework) (height_function_diameter_properties_from_analyticity : height_function_diameter_properties_derivation_approximation_framework) {z : Fin n → R} {D : Fin n → Derivation Ω R R} (G_composition : tangent_space_structure z D) {O : ValuationSubring R} (o : derivation_on_ideal_derivation_extension_algebraic Ω O) {m a : ℕ} (m0 : 0 < m) (am : a ≤ m) {g : R}
    (h : ∀ π, proper_analytic_action_data O π → tale_point_data D O m (g * π ^ (m - a)) 1) : ∃ (π : R) (u : Fin n → R), π ≠ 0 ∧ O.valuation π < 1 ∧ O.valuation (g / π ^ a) ≤ O.valuation ((wronskian_2x2 D u / ∏ j, u j) ^ m) := by
  rcases div_valuation_eq_one Ω R G_composition.fg _ z D G_composition O o with d | ⟨u, i, d, un⟩
  · have := o.1
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
    obtain ⟨β, -, h_beta_4, e⟩ := height_attained (fun _ : Unit => g / π ^ a) O
    obtain ⟨u, hu, l⟩ := d β
    rw [one_mul, pow_one, e] at l
    have l1 := (height_one_le_derivation_approximation_framework _ O).trans l
    have u0 : ∏ j, u j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ z => by
      rw [wronskian_2x2, Matrix.det_eq_zero_of_column_eq_zero j fun i => by simp [z]] at l1
      simp at l1
    have sum_type_cardinality_bound : O.valuation (wronskian_2x2 D u) ≤ O.valuation (wronskian_2x2 D u / ∏ j, u j) := by
      rw [map_div₀, le_div_iff₀ (O.valuation.pos_iff.2 u0)]
      exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (prod_mem fun j _ => hu j))
    refine ⟨π, u, by simpa using hπ.ne_zero, (O.valuation_lt_one_iff π).1 hπ.not_isUnit, ((valuation_le_height (fun _ : Unit => g / π ^ a) O ()).trans (l.trans sum_type_cardinality_bound)).trans ?_⟩
    rw [map_pow]
    exact le_self_pow₀ (l1.trans sum_type_cardinality_bound) m0.ne'
  · have l := ((height_function_diameter_properties_from_analyticity Ω R G_composition.fg _ z D G_composition O o).2.1 u i m _ 1 d un).1 (h _ un)
    have e : O.valuation (∏ j, u j) = O.valuation (u i) := by
      rw [map_prod, Finset.prod_eq_single i (fun j _ n => by simpa using d.2.2 (.X j) (MvPolynomial.X_ne_zero j) (by simpa using n.symm)) (by simp)]
    refine ⟨u i, u, un.1, un.2.1, ?_⟩
    rw [map_pow, map_div₀ _ (wronskian_2x2 D u), e, div_pow, le_div_iff₀ (pow_pos (O.valuation.pos_iff.2 un.1) m), ← map_pow, ← map_mul]
    rw [one_mul] at l
    convert l using 2
    rw [pow_sub₀ _ un.1 am]; ring
variable (Ω) in
def nonunit_iff_has_zero (y : Fin q → R) (μ : ValuationSubring R → ℕ) : valuation_function_type Ω R := fun _ L _ _ e O => if ∀ i j, e i (y j) ∈ O then 1 else
  sInf {c | c ≠ 0 ∧ ∃ i, derivation_on_ideal_derivation_extension_algebraic Ω (O.comap (e i : R →+* L)) ∧ (¬ ∀ j, e i (y j) ∈ O) ∧ μ (O.comap (e i : R →+* L)) = c}
variable {y : Fin q → R} {μ : ValuationSubring R → ℕ}
theorem valuation_extension_agrees_with_base (h : ∀ O, (∀ i, y i ∈ O) → μ O = 1) (O : ValuationSubring R) (o : derivation_on_ideal_derivation_extension_algebraic Ω O) : (nonunit_iff_has_zero Ω y μ).one_2 O = μ O := by
  by_cases a : ∀ j, y j ∈ O
  · rw [h O a]; exact if_pos fun _ => a
  refine (if_neg fun b => a (b ())).trans ?_
  change sInf {c | c ≠ 0 ∧ ∃ _ : Unit, derivation_on_ideal_derivation_extension_algebraic Ω O ∧ (¬ ∀ j, y j ∈ O) ∧ μ O = c} = _
  by_cases z : μ O = 0
  · rw [z, Nat.sInf_eq_zero]
    exact .inr (eq_empty_of_forall_notMem fun c ⟨c0, _, _, _, e⟩ => c0 e.symm)
  · rw [show {c | c ≠ 0 ∧ ∃ _ : Unit, derivation_on_ideal_derivation_extension_algebraic Ω O ∧ (¬ ∀ j, y j ∈ O) ∧ μ O = c} = {μ O} from
      subset_antisymm (fun c ⟨_, _, _, _, e⟩ => e.symm) (by rintro _ rfl; exact ⟨z, (), o, a, rfl⟩), csInf_singleton]
theorem sqrt_2 (O : ValuationSubring R) : exists_nonvanishing_homogeneous {none} O.valuation (Option.elim · 1 y) ↔ ∀ j, y j ∈ O := by
  simp [exists_nonvanishing_homogeneous, Option.forall, O.valuation_le_one_iff]
theorem main_result (valuation_bounded_approximation_from_factorization : valuation_bounded_approximation_property) (main_result_6_2 : dense_implies_nonempty_extension) (div_valuation_eq_one : derivation_valuation_dichotomy_derivation_approximation_framework) (valuation_extension_property_instance : valuation_extension_property_derivation_approximation_framework) (height_function_diameter_properties_from_analyticity : height_function_diameter_properties_derivation_approximation_framework) (differential_ideal_condition_holds_algebraic_independence_transfer_4 : def_differential_ideal_condition) [Algebra special_subvariety_dynamical_conjectures.dual_algebraic_closure_Q Ω] [Algebra special_subvariety_dynamical_conjectures.dual_algebraic_closure_Q R] [IsScalarTower special_subvariety_dynamical_conjectures.dual_algebraic_closure_Q Ω R] {d : ℕ} {t : Fin d → Ω} {z : Fin n → R}
    {D : Fin n → Derivation Ω R R} (tb : IsTranscendenceBasis special_subvariety_dynamical_conjectures.dual_algebraic_closure_Q t) (co : tangent_space_structure z D) (h1 : ∀ O, (∀ i, y i ∈ O) → μ O = 1) (sc_iterate_predicate : abelian_module_periodicity_structure D μ) : graded_system special_subvariety_dynamical_conjectures.dual_algebraic_closure_Q (nonunit_iff_has_zero Ω y μ) t z D := by
  have := mv_poly_zero_coeff special_subvariety_dynamical_conjectures.dual_algebraic_closure_Q Ω
  refine ⟨fun I I' L L' _ _ _ _ _ e' e α O _ => ?_, ⟨q, y, fun O _ h => if_pos fun _ => h⟩, fun l x => ?_, fun m m0 r g hg => ?_⟩
  · refine @if_congr ℕ _ _ (propDecidable _) (propDecidable _) _ _ _ _ (e.surjective.forall (p := fun i => ∀ j, e' i (y j) ∈ O.comap (α : L →+* L'))).symm rfl (congrArg sInf (Set.ext fun c => and_congr_right' ?_))
    exact (e.surjective.exists (p := fun i => derivation_on_ideal_derivation_extension_algebraic Ω ((O.comap (α : L →+* L')).comap (e' i : R →+* L)) ∧ (¬ ∀ j, e' i (y j) ∈ O.comap (α : L →+* L')) ∧
      μ ((O.comap (α : L →+* L')).comap (e' i : R →+* L)) = c)).symm
  · obtain ⟨m, m0, g, g_at_base, h⟩ := sc_iterate_predicate l x
    exact ⟨m, m0, g, g_at_base, fun a ha => ⟨fun O o => by rw [valuation_extension_agrees_with_base h1 O o]; exact (h a ha).1 O o, (h a ha).2⟩⟩
  choose U T h using fun i => valuation_bounded_approximation_from_factorization Ω R n z D ⟨co.fg, co.tb, Matrix.ext fun a b => (co.dual a b).trans (by simp [Matrix.one_apply])⟩ _ {none} (Option.elim · 1 y) ⟨none, rfl, one_ne_zero⟩ m m0 (g i)
    (((differential_ideal_condition_holds_algebraic_independence_transfer_4 Ω R co.fg _ z D co _ m _).2.2 _ (hg i).1).2.1 _ _ fun O => ⟨le_rfl, by
      by_cases a : ∀ j, y j ∈ O
      · have e1 : (nonunit_iff_has_zero Ω y μ).one_2 O = 1 := if_pos fun _ => a
        have e2 : (sigma_fst_U Ω {none} (Option.elim · 1 y)).one_2 O = 1 := if_pos fun _ => (sqrt_2 O).2 a
        omega
      · exact .inl (if_neg fun b => a ((sqrt_2 O).1 (b ())))⟩) (hg i).2
  obtain ⟨l, b, -, hb⟩ := ((finite_range t).union (finite_iUnion fun i => (T i).finite_toSet)).fin_param
  refine ⟨l, b, fun I _ _ => ⟨card I + card (Fin d) * m + m, fun L _ _ _ _ e _ K D' G_composition O o π p => ?_⟩⟩
  obtain ⟨β, -, -, hβ⟩ := height_attained (algebraMap Ω L ∘ b) O
  have H1 := height_one_le_derivation_approximation_framework (algebraMap Ω L ∘ b) O
  have hc : ∀ c ∈ range t ∪ ⋃ i, (T i : Set Ω), O.valuation (algebraMap Ω L c) ≤ derivation_approximation_framework.ht (algebraMap Ω L ∘ b) O := fun c hc => by
    obtain ⟨i, rfl⟩ := hb.ge hc
    exact valuation_le_height (algebraMap Ω L ∘ b) O i
  have hT : ∀ i, ∀ c ∈ T i, O.valuation (algebraMap Ω L c) ≤ derivation_approximation_framework.ht (algebraMap Ω L ∘ b) O := fun i c m => hc c (.inr (mem_iUnion.2 ⟨i, m⟩))
  choose u _ hu hu' using fun i => h (K i) (O.comap (e i : R →+* L))
  have dg : (Matrix.of fun a b => D' (.inl a) (algebraMap Ω L (t b))) = 1 := by
    ext a b
    exact (G_composition.dual (.inl a) (.inl b)).trans (by simp [Matrix.one_apply])
  have cr := fun (u : I → Fin n → R) (g : I → L) => index_type_constructor main_result_6_2 div_valuation_eq_one valuation_extension_property_instance G_composition o p (m := m) (algebraMap Ω L ∘ t) (fun i b => e i (u i b)) (fun i => e i (wronskian_2x2 D (u i))) g
    (by have trace_ball := (derivation_approximation_framework.option_matrix_weighted_approximation.transport_object tb co e G_composition.dual).2.2 t u; rwa [dg, Matrix.det_one, one_mul] at trace_ball) fun a => ⟨(map_ne_zero _).2 (tb.1.ne_zero a), hc _ (.inl ⟨a, rfl⟩)⟩
  have hg' : ∀ i, O.valuation (e i (g (K i))) ≤ derivation_approximation_framework.ht (algebraMap Ω L ∘ b) O * O.valuation (e i (wronskian_2x2 D (u i)) / ∏ b, e i (u i b)) ^ m := fun i => by
    have r := valuation_comap_wronskian_bounds.sqrt_eight_lambda_eta (e i) O H1 (hT _) (hu i)
    rwa [det_valuation, map_div₀, map_prod] at r
  obtain ⟨a, a'⟩ := cr u (fun i => e i (g (K i))) hg'
  have k : tale_point_data D' O m (_ * π ^ (m - m ⌈/⌉ (if ∀ i j, e i (y j) ∈ O then 1 else 0 : ℕ))) _ := computable_binary_composition_computable_function_closure_5 p hβ H1 a fun h1 of => a' h1 fun i c => valuation_comap_unit_preserved (e i : R →+* L) O (hu' i (fun c m =>
    (O.valuation_le_one_iff _).1 ((congrArg O.valuation ((e i).commutes c)).trans_le ((hT _ c m).trans_eq h1))) ((sqrt_2 _).2 (of i)) c)
  by_cases c1 : ∀ i j, e i (y j) ∈ O
  · rw [if_pos c1] at k
    rwa [show nonunit_iff_has_zero Ω y μ I L e O = 1 from if_pos c1]
  rw [if_neg c1] at k
  by_cases c2 : nonunit_iff_has_zero Ω y μ I L e O = 0
  · rwa [c2]
  obtain ⟨i, height_data_distance, e0⟩ : ∃ i, derivation_on_ideal_derivation_extension_algebraic Ω (O.comap (e i : R →+* L)) ∧ μ (O.comap (e i : R →+* L)) = nonunit_iff_has_zero Ω y μ I L e O := by
    rw [nonunit_iff_has_zero, if_neg c1] at c2 ⊢
    obtain ⟨-, i, a, -, b⟩ := Nat.sInf_mem (Nat.nonempty_of_pos_sInf (Nat.pos_of_ne_zero c2))
    exact ⟨i, a, b⟩
  have am : m ⌈/⌉ nonunit_iff_has_zero Ω y μ I L e O ≤ m := (ceilDiv_le_iff_le_mul (Nat.pos_of_ne_zero c2)).2 (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero c2))
  obtain ⟨ϖ, w, approximation_bound_2, consequence, hw⟩ := valuation_bound_from_derivations_valuation_extension_construction_3 div_valuation_eq_one height_function_diameter_properties_from_analyticity co height_data_distance m0 am (g := g (K i)) (by rw [← e0, ← valuation_extension_agrees_with_base h1 _ height_data_distance]; exact (hg _).1 _ height_data_distance)
  generalize m ⌈/⌉ nonunit_iff_has_zero Ω y μ I L e O = s at am hw
  have box_power := (cr (Function.update u i w) (Function.update (fun i => e i (g (K i))) i (e i (g (K i) / ϖ ^ s))) fun j => by
    by_cases left_cancel_J_mul_Jprime : j = i
    · subst left_cancel_J_mul_Jprime
      rw [valuation_comap_wronskian_bounds.swap_sum_components, map_pow, map_pow, map_div₀ _ (wronskian_2x2 D w), map_prod] at hw
      simp only [Function.update_self]
      exact hw.trans (le_mul_of_one_le_left' H1)
    · simp only [Function.update_of_ne left_cancel_J_mul_Jprime]
      exact hg' j).1
  have box_scalar_multiple : O.valuation (e i ϖ) ≤ O.valuation π := p.2.2 _ (not_le.1 fun l => consequence.not_ge (by
    rw [← map_one (O.comap (e i : R →+* L)).valuation, valuation_comap_wronskian_bounds.swap_sum_components, map_one, map_one]; exact l))
  have card_le_two_pow_threshold := box_power.smul (g' := (e i ϖ / π) ^ s) (γ' := derivation_approximation_framework.ht (algebraMap Ω L ∘ b) O ^ (card I + card (Fin d) * m + m)) ((mul_le_of_le_one_left' (by
    rw [map_pow, map_div₀]; exact pow_le_one' (div_le_one_of_le₀ box_scalar_multiple zero_le) _)).trans (pow_le_pow_right' H1 (Nat.le_add_right _ _)))
  convert card_le_two_pow_threshold using 1
  have := (map_ne_zero (e i)).2 approximation_bound_2
  have := p.1
  rw [Finset.prod_update_of_mem (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase, pow_sub₀ _ p.1 am, map_div₀, map_pow, div_pow]
  field_simp
end ideal_saturation_main_theorems.K.valuation_extension_construction_2
