module
public import Proofs.schanuel_span_adjoin
public import Proofs.derivation_extension_kernel
public import Proofs.poly_coefficient_norms

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.schanuel_main_existence_2
open MvPolynomial Module diophantine_approximation_height_bounds bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

variable {C : Type} [Field C] [CharZero C] {ι : Type} [Fintype ι]

private def gen_element_of_index_schanuel_main_existence (W : ι → C) (i : ι) : gen W := ⟨W i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩

private def gen_element_of_fin (W : ι → C) (T₀ : Finset ι) (s : Fin T₀.card) : gen W := gen_element_of_index_schanuel_main_existence W (T₀.equivFin.symm s)

private theorem gen_element_of_fin_eq (W : ι → C) (T₀ : Finset ι) (h0 : ∀ t : T₀, W t ≠ 0) (s : Fin T₀.card) :
    pad_with_one W (index_map_x T₀ s) = gen_element_of_fin W T₀ s :=
  Subtype.ext (by simp [pad_with_one, cons_one_nonzero_or_one, index_map_x, gen_element_of_fin, gen_element_of_index_schanuel_main_existence, nonzero_or_one_schanuel_main_existence, h0 (T₀.equivFin.symm s)])

private theorem algebraic_independent_gen_subset (W : ι → C) (T₀ : Finset ι) (hind : AlgebraicIndependent ℚ fun t : T₀ => W t) :
    AlgebraicIndependent ℚ (gen_element_of_fin W T₀) :=
  AlgebraicIndependent.of_comp (gen W).val (hind.comp _ T₀.equivFin.symm.injective)

private theorem adjoin_range_gen_eq_top (W : ι → C) : IntermediateField.adjoin ℚ (Set.range (gen_element_of_index_schanuel_main_existence W)) = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  have hz : (z : C) ∈ (IntermediateField.adjoin ℚ (Set.range (gen_element_of_index_schanuel_main_existence W))).map (gen W).val := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    exact z.2
  obtain ⟨z', hz', z_decomposition⟩ := hz
  exact (Subtype.ext z_decomposition : z' = z) ▸ hz'

private theorem is_algebraic_over_adjoin_gen (W : ι → C) (T₀ : Finset ι) (hind : AlgebraicIndependent ℚ fun t : T₀ => W t)
    (halg : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => W t)) (W i)) (i : ι) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range (gen_element_of_fin W T₀))) (gen_element_of_index_schanuel_main_existence W i) := by
  have aeval_injective := hind.comp _ T₀.equivFin.symm.injective
  have hC : IsAlgebraic (Algebra.adjoin ℚ (Set.range ((fun t : T₀ => W t) ∘ T₀.equivFin.symm))) (W i) := by
    rw [EquivLike.range_comp]
    exact IntermediateField.isAlgebraic_adjoin_iff.1 (halg i)
  have cost_bound_scaled : ¬AlgebraicIndependent ℚ fun o : Option (Fin T₀.card) =>
      o.elim (W i) ((fun t : T₀ => W t) ∘ T₀.equivFin.symm) := by
    rw [aeval_injective.option_iff_transcendental]
    exact fun h => h hC
  have hn : ¬AlgebraicIndependent ℚ fun o : Option (Fin T₀.card) => o.elim (gen_element_of_index_schanuel_main_existence W i) (gen_element_of_fin W T₀) := by
    intro h
    refine cost_bound_scaled ?_
    have h' := h.map' (f := (gen W).val) Subtype.val_injective
    convert h' using 1
    funext o
    cases o <;> rfl
  rw [(algebraic_independent_gen_subset W T₀ hind).option_iff_transcendental] at hn
  by_contra h
  exact hn h

private theorem is_transcendence_basis_gen (W : ι → C) (T₀ : Finset ι)
    (hind : AlgebraicIndependent ℚ fun t : T₀ => W t)
    (halg : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => W t)) (W i)) :
    IsTranscendenceBasis ℚ (gen_element_of_fin W T₀) := by
  refine (algebraic_independent_gen_subset W T₀ hind).isTranscendenceBasis_iff_isAlgebraic.2 ?_
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
  set K := IntermediateField.adjoin ℚ (Set.range (gen_element_of_fin W T₀))
  have hgen : IntermediateField.adjoin K (Set.range (gen_element_of_index_schanuel_main_existence W)) = ⊤ := by
    refine eq_top_iff.2 fun z _ => ?_
    have hle : IntermediateField.adjoin ℚ (Set.range (gen_element_of_index_schanuel_main_existence W)) ≤
        (IntermediateField.adjoin K (Set.range (gen_element_of_index_schanuel_main_existence W))).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.2 fun x hx => IntermediateField.subset_adjoin K _ hx
    rw [adjoin_range_gen_eq_top] at hle
    exact hle (show z ∈ (⊤ : IntermediateField ℚ (gen W)) from trivial)
  have hA := IntermediateField.isAlgebraic_adjoin (K := K) (S := Set.range (gen_element_of_index_schanuel_main_existence W)) (by
    rintro _ ⟨i, rfl⟩
    exact (IntermediateField.isAlgebraic_adjoin_iff.2 (is_algebraic_over_adjoin_gen W T₀ hind halg i)).isIntegral)
  rw [hgen] at hA
  exact ⟨fun z => (hA.isAlgebraic ⟨z, trivial⟩).algHom (⊤ : IntermediateField K (gen W)).val⟩

theorem exists_map_global (W : ι → C) (T₀ : Finset ι) (hind : AlgebraicIndependent ℚ fun t : T₀ => W t)
    (halg : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => W t)) (W i)) :
    ∃ shift_deriv : Basis (Fin T₀.card) (gen W) (Derivation ℚ (gen W) (gen W)),
      constructible_set_conclusion_bundle.pair_orthogonality_condition (pair_instance_from_basis W shift_deriv) (index_map_x T₀) := by
  classical
  obtain ⟨b, hb⟩ := derivation_extension_and_kernel_structure.dual_basis_existence_and_ratio (E := ℚ) (C := gen W) (K := gen W)
    (is_transcendence_basis_gen W T₀ hind halg)
  refine ⟨b, fun i j => ?_⟩
  refine (congrArg (b j) (gen_element_of_fin_eq W T₀ (fun t => hind.ne_zero t) i)).trans ((hb j i).trans ?_)
  split_ifs with h₁ h₂ h₂ <;> first | rfl | exact absurd h₁.symm h₂ | exact absurd h₂.symm h₁

private theorem base_case_schanuel_main_existence {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 2 ≤ g) : bounded_dependence_with_constant g y 1 := by
  have hL := bounded_poly_closure_properties_holds (Option τ) (Option τ) 1 g (X none) (C (-1))
  have h2 : bounded_height_number_field_structure 2 (X none + C (-1) : MvPolynomial (Option τ) ℤ) :=
    hL.2.2.2.2.2.1 (hL.2.2.1 none) (hL.2.2.2.1 (-1) (by norm_num))
  have e : (X none - 1 : MvPolynomial (Option τ) ℤ) = X none + C (-1) := by simp [sub_eq_add_neg]
  refine ⟨X none - 1, fun h => ?_, ?_, by simp⟩
  · have := congrArg (eval fun _ => (0 : ℤ)) h
    simp at this
  · rw [e]
    exact (bounded_poly_closure_properties_holds (Option τ) (Option τ) 2 g (X none + C (-1)) 0).1 hg h2

private theorem valuation_commutes_with_aeval_algebraic_independence_derivations_2 (W : ι → C) {σ : Type} (f : σ → gen W) (p : MvPolynomial σ ℤ) :
    ((aeval f p : gen W) : C) = aeval (fun o => (f o : C)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => simp [hp]

private theorem monotone_in_degree_schanuel_main_existence (W : ι → C) (T₀ : Finset ι) {m g : ℕ} (filter_eval_clear_denominator : m ≤ g) (i : ι)
    (h : bounded_dependence_with_constant m (fun t : T₀ => W t) (W i)) : bounded_dependence_with_constant g (gen_element_of_fin W T₀) (gen_element_of_index_schanuel_main_existence W i) := by
  obtain ⟨H, h_alg_indep_apply, h_second_component_24, hH⟩ := h
  refine ⟨rename (Option.map T₀.equivFin) H, fun h0 => h_alg_indep_apply ?_, ?_, ?_⟩
  · exact rename_injective _ (Option.map_injective T₀.equivFin.injective) (by rw [h0, map_zero])
  · exact (bounded_poly_closure_properties_holds (Option (Fin T₀.card)) (Option (Fin T₀.card)) m g _ 0).1 filter_eval_clear_denominator
      ((bounded_poly_closure_properties_holds (Option T₀) (Option (Fin T₀.card)) m m H 0).2.2.2.2.2.2.2.2.2.1 h_second_component_24 _)
  · apply Subtype.val_injective
    rw [aeval_rename, valuation_commutes_with_aeval_algebraic_independence_derivations_2]
    refine (congrArg (fun f => aeval f H) (funext fun o => ?_)).trans (hH.trans rfl)
    cases o <;> simp [gen_element_of_fin, gen_element_of_index_schanuel_main_existence]

private theorem extended_degree (W : ι → C) (T₀ : Finset ι) {m g : ℕ} (filter_eval_clear_denominator : m ≤ g) (hg : 2 ≤ g)
    (log_height_upper_bound_height_bounds_and_monotonicity : ∀ i, bounded_dependence_with_constant m (fun t : T₀ => W t) (W i)) (b : Fin (Fintype.card ι + 1)) :
    bounded_dependence_with_constant g (gen_element_of_fin W T₀) (pad_with_one W b) := by
  induction b using Fin.cases with
  | zero =>
    have h1 : pad_with_one W 0 = 1 := Subtype.ext (by simp [pad_with_one, cons_one_nonzero_or_one])
    rw [h1]
    exact base_case_schanuel_main_existence _ hg
  | succ b =>
    by_cases hi : W ((Fintype.equivFin ι).symm b) = 0
    · have h1 : pad_with_one W b.succ = 1 := Subtype.ext (by simp [pad_with_one, cons_one_nonzero_or_one, nonzero_or_one_schanuel_main_existence, hi])
      rw [h1]
      exact base_case_schanuel_main_existence _ hg
    · have h1 : pad_with_one W b.succ = gen_element_of_index_schanuel_main_existence W ((Fintype.equivFin ι).symm b) :=
        Subtype.ext (by simp [pad_with_one, cons_one_nonzero_or_one, nonzero_or_one_schanuel_main_existence, hi, gen_element_of_index_schanuel_main_existence])
      rw [h1]
      exact monotone_in_degree_schanuel_main_existence W T₀ filter_eval_clear_denominator _ (log_height_upper_bound_height_bounds_and_monotonicity _)

theorem height_bound_for_independent_family {G : ℕ → ℕ} (hL : has_nat_size.entropy_admissibility G) (hG : good_function_structure_probabilistic_independence_bounds G) (W : ι → C) (T₀ : Finset ι)
    (shift_deriv : Basis (Fin T₀.card) (gen W) (Derivation ℚ (gen W) (gen W))) (m : ℕ) (hm : Fintype.card ι + 2 ≤ m)
    (hind : AlgebraicIndependent ℚ fun t : T₀ => W t) (log_height_upper_bound_height_bounds_and_monotonicity : ∀ i, bounded_dependence_with_constant m (fun t : T₀ => W t) (W i)) :
    pair_good_condition (G m) (pair_instance_from_basis W shift_deriv) (index_map_x T₀) := by
  have hx : (pair_instance_from_basis W shift_deriv).x ∘ index_map_x T₀ = gen_element_of_fin W T₀ :=
    funext (gen_element_of_fin_eq W T₀ fun t => hind.ne_zero t)
  have subgroup_index_finite : m ≤ G m := (Nat.le_add_right m 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 m))
  refine ⟨show Fintype.card ι + 1 ≤ G m by omega, hx ▸ algebraic_independent_gen_subset W T₀ hind,
    fun b => hx ▸ extended_degree W T₀ subgroup_index_finite (by omega) log_height_upper_bound_height_bounds_and_monotonicity b, fun _ => ?_⟩
  show bounded_height_number_field_structure (G m) (1 : MvPolynomial (Fin (Fintype.card ι + 1)) ℤ)
  simpa using (bounded_poly_closure_properties_holds (Fin (Fintype.card ι + 1)) (Fin (Fintype.card ι + 1)) (G m) (G m) 0 0).2.2.2.1 1
    (by simpa using Nat.one_le_two_pow)

end valuation_height_bounds_3.derivation_height_main.schanuel_main_existence_2
