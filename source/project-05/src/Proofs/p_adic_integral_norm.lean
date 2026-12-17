import Proofs.padic_embedding_uniqueness
import Proofs.padic_root_norm_bounds
import Proofs.integral_padic_criterion

open multivariate_polynomial_homogeneous.galois_scheme_definitions
namespace matrix_quadratic_forms.solution_search_encoding

variable {s n : ℕ} {f : Fin (s + 1) → ℤ} {Z : Finset (short_element_data f)} {φ : short_element_data f →+* algebraic_closure_Q_galois_scheme_definitions}

theorem mem_subalgebra_of_join_adjoin {K : intermediate_field_Q_galois_scheme_definitions} {z w : algebraic_closure_Q_galois_scheme_definitions} (S : Subalgebra ℚ algebraic_closure_Q_galois_scheme_definitions) (hK : ∀ a ∈ K,
    a ∈ S) (hz : z ∈ S)
    (hw : w ∈ K ⊔ IntermediateField.adjoin ℚ {z}) : w ∈ S := by
  have alg : S.IsAlgebraic := fun a _ => (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic a
  have le : K ⊔ IntermediateField.adjoin ℚ {z} ≤ alg.toIntermediateField :=
    sup_le (fun a ha => hK a ha) (IntermediateField.adjoin_simple_le_iff.2 hz)
  exact le hw

theorem mem_subalgebra_of_basis {K : intermediate_field_Q_galois_scheme_definitions} (β : Module.Basis (Fin n) ℚ K) (S : Subalgebra ℚ algebraic_closure_Q_galois_scheme_definitions)
    (hβ : ∀ i, (β i : algebraic_closure_Q_galois_scheme_definitions) ∈ S)
    (a : algebraic_closure_Q_galois_scheme_definitions) (ha : a ∈ K) : a ∈ S := by
  have e := congrArg K.val (β.sum_repr ⟨a, ha⟩)
  rw [map_sum] at e
  refine (show _ = a from e) ▸ S.sum_mem fun i _ => ?_
  rw [map_rat_smul]
  exact S.smul_mem (hβ i) _

theorem norm_integral_element_le_one {p : ℕ} [Fact p.Prime] (ι : algebraic_closure_Q_galois_scheme_definitions →+* PadicAlgCl p) {a : algebraic_closure_Q_galois_scheme_definitions}
    (ha : IsIntegral ℤ a) : ‖ι a‖ ≤ 1 := by
  have := (Valuation.integer.integers (NormedField.valuation (K := PadicAlgCl p))).mem_of_integral
    ((ha.map ι.toIntAlgHom).tower_top)
  exact_mod_cast (Valuation.mem_integer_iff _ _).1 this

theorem ring_aut_extension_structure.exists_norm_ge_one_under_aut (h : ring_aut_extension_structure Z φ) {p : ℕ} [Fact p.Prime]
    (ι : algebraic_closure_Q_galois_scheme_definitions →+* PadicAlgCl p)
    (γ : RingAut algebraic_closure_Q_galois_scheme_definitions) {t : short_element_data f} (ht : IsIntegral ℤ (φ t)) (hm : 1 ≤ ‖ι (γ (φ t) - φ t)‖) :
    ∃ v, 1 ≤ ‖ι (γ (φ (pigeonhole_element Z v)) - φ (pigeonhole_element Z v))‖ := by
  by_contra! c
  refine absurd hm (not_le.2 ?_)
  clear hm
  have ht' := h.integral_iff_in_add_subgroup_closure_solution_search_encoding_3.1 ht
  clear ht
  induction ht' using AddSubgroup.closure_induction with
  | mem _ m =>
    obtain ⟨v, rfl⟩ := m
    exact c v
  | zero => simp
  | add a b _ _ u v =>
    rw [map_add, map_add, add_sub_add_comm, map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt u v)
  | neg a _ u => rwa [map_neg, map_neg, ← neg_sub', map_neg, norm_neg]

theorem ring_aut_extension_structure.equivalence_of_relations_via_basis (h : ring_aut_extension_structure Z φ) {K : intermediate_field_Q_galois_scheme_definitions} [NumberField K]
    {β : Module.Basis (Fin n) ℚ K}
    {κ : Fin n → short_element_data f} (hκ : ∀ i, φ (κ i) = β i) {δ x y : short_element_data f} (δ₀ : δ ≠ 0)
      (int : IsIntegral ℤ (φ δ)) :
    commutation_or_special_condition Z κ δ x y ↔ p_adic_fixed_point_property K (φ δ) (φ x / φ y) := by
  have hw : Function.Injective fun v : Fin (s + 1) → Fin (mk_n_pair f + 1) =>
      (finFunctionFinEquiv v : ℕ) := Fin.val_injective.comp finFunctionFinEquiv.injective
  have key : ∀ (γ : RingAut algebraic_closure_Q_galois_scheme_definitions) (r : short_element_data f), (∀ a, γ (φ a) = φ (preserved_under_relation r a)) →
      (preserved_under_relation r x * y = x * preserved_under_relation r y ↔ γ (φ x / φ y) = φ x / φ y) := by
    intro γ r e
    rw [← h.injective.eq_iff, map_mul, map_mul, ← e, ← e, map_div₀]
    by_cases y₀ : φ y = 0
    · simp [y₀]
    · exact (div_eq_div_iff ((map_ne_zero γ).2 y₀) y₀).symm
  refine ⟨fun H p _ ι γ unit fr => ?_, fun H r hr fix => ?_⟩
  · obtain ⟨r, hr, e⟩ := h.restrict γ.1
    rcases H r hr (fun i => h.injective (by rw [← e, hκ]; exact γ.2 _ (β i).2)) with u | u
    · exact (key γ.1 r e).1 u
    · obtain ⟨_, ⟨v, rfl⟩, -, le⟩ := (h.algebraic_independence_equiv hw δ₀ int).1 u p ι unit
      have := fr _ (norm_integral_element_le_one ι
        (h.integral_iff_in_add_subgroup_closure_solution_search_encoding_3.2 (AddSubgroup.subset_closure ⟨v, rfl⟩)))
      beta_reduce at le
      rw [map_one, map_one, norm_one, map_sub, ← e] at le
      rw [pow_one] at this
      exact absurd le (not_le.2 this)
  obtain ⟨γ, e⟩ := (h.extend r hr).2
  by_cases ne : γ (φ x / φ y) = φ x / φ y
  · exact .inl ((key γ r e).2 ne)
  refine .inr ((h.algebraic_independence_equiv hw δ₀ int).2 fun p _ ι unit => ?_)
  let E : RingAut algebraic_closure_Q_galois_scheme_definitions → Subalgebra ℚ algebraic_closure_Q_galois_scheme_definitions := fun σ =>
    AlgHom.equalizer (σ : algebraic_closure_Q_galois_scheme_definitions →+* algebraic_closure_Q_galois_scheme_definitions).toRatAlgHom (AlgHom.id ℚ algebraic_closure_Q_galois_scheme_definitions)
  have hγ : γ ∈ intermediate_field_degree_as_set_function K := mem_subalgebra_of_basis β (E γ) fun i => show γ (β i : algebraic_closure_Q_galois_scheme_definitions) = β i by
    rw [← hκ, e, fix]
  have alg : IsIntegral ℚ (φ x / φ y) := ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic _).isIntegral
  have := IntermediateField.adjoin.finiteDimensional alg
  let L : intermediate_field_Q_galois_scheme_definitions := K ⊔ IntermediateField.adjoin ℚ {φ x / φ y}
  have : NumberField L := NumberField.mk
  obtain ⟨i, hi⟩ := galois_action_nontrivial_bound (K := K) (L := L) (ι := ι) le_sup_left
    (fun σ fr _ hz => mem_subalgebra_of_join_adjoin (E σ.1) σ.2 (H p ι σ unit fr) hz)
    (NumberField.RingOfIntegers.basis L) (γ := ⟨γ, hγ⟩)
    ((le_sup_right : _ ≤ L) (IntermediateField.mem_adjoin_simple_self ℚ _)) ne
  have ratio : φ x / φ y ∈ φ.toRatAlgHom.range := by
    rw [div_eq_mul_inv]
    exact mul_mem ⟨x, rfl⟩ (φ.toRatAlgHom.range.inv_mem_of_algebraic (x := ⟨φ y, y, rfl⟩)
      ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic _))
  obtain ⟨t, ht⟩ := mem_subalgebra_of_join_adjoin φ.toRatAlgHom.range
    (mem_subalgebra_of_basis β _ fun i => ⟨κ i, hκ i⟩) ratio (NumberField.RingOfIntegers.basis L i : L).2
  replace ht : φ t = _ := ht
  obtain ⟨v, boolean_component_weight⟩ := h.exists_norm_ge_one_under_aut ι γ (t := t)
    (ht ▸ (NumberField.RingOfIntegers.basis L i).isIntegral_coe.map L.val.toRingHom.toIntAlgHom)
      (ht ▸ hi)
  rw [e, ← map_sub] at boolean_component_weight
  refine ⟨_, ⟨v, rfl⟩, fun z₀ => ?_, by simpa only [map_one, norm_one] using boolean_component_weight⟩
  beta_reduce at z₀
  rw [z₀, map_zero, norm_zero] at boolean_component_weight
  exact absurd boolean_component_weight (by norm_num)

end matrix_quadratic_forms.solution_search_encoding
