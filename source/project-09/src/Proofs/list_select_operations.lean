import Proofs.derivation_chain_rule_aeval

noncomputable section

namespace bounded_height_framework.computable_polynomial_axioms_and_schanuel.rational_function_pair_decomposition

open MvPolynomial V.extended_scheme_height_properties

section Lists

theorem list_lookup_in_range {R : Type} [Zero R] (T : List ℕ) (x : ℕ → R) {l : ℕ} (h : l < T.length) :
    indicator_fin2 T x l = x (T.get ⟨l, h⟩) := by
  simp [indicator_fin2, List.getD_eq_getElem?_getD, h]

theorem select_list_ge_length {R : Type} [Zero R] (T : List ℕ) (x : ℕ → R) {l : ℕ} (h : T.length ≤ l) :
    indicator_fin2 T x l = 0 := by
  simp [indicator_fin2, List.getD_eq_getElem?_getD, h]

theorem range_eq_ite {R : Type} [Zero R] (N : ℕ) (x : ℕ → R) (l : ℕ) :
    indicator_fin2 (List.range N) x l = if l < N then x l else 0 := by
  split_ifs with h
  · rw [list_lookup_in_range _ _ (by simpa using h)]
    simp
  · exact select_list_ge_length _ _ (by simpa using h)

theorem select_map_commute {R S : Type} [Zero R] [Zero S] (f : R → S) (hf : f 0 = 0) (T : List ℕ) (x : ℕ → R) :
    f ∘ indicator_fin2 T x = indicator_fin2 T (f ∘ x) := by
  funext l
  by_cases h : l < T.length
  · simp only [Function.comp_apply, list_lookup_in_range _ _ h]
  · simp only [Function.comp_apply, select_list_ge_length _ _ (not_lt.1 h), hf]

theorem select_range_then_T_eq_select_T {R : Type} [Zero R] {N : ℕ} {T : List ℕ} (hT : ∀ i ∈ T, i < N) (x : ℕ → R) :
    indicator_fin2 T (indicator_fin2 (List.range N) x) = indicator_fin2 T x := by
  funext l
  by_cases h : l < T.length
  · rw [list_lookup_in_range _ _ h, list_lookup_in_range _ _ h, range_eq_ite]
    simp only [hT _ (List.get_mem _ _), ↓reduceIte]
  · rw [select_list_ge_length _ _ (not_lt.1 h), select_list_ge_length _ _ (not_lt.1 h)]

theorem prepend_map_commute {R S : Type} (f : R → S) (a : R) (x : ℕ → R) : f ∘ cons_nat a x = cons_nat (f a) (f ∘ x) := by
  funext i
  cases i <;> rfl

@[simp] theorem poly_val_empty_list {R : Type} [CommRing R] (x : ℕ → R) : signed_nat_list.val x [] = 0 := rfl

@[simp] theorem poly_coeff_empty_list (l : ℕ) : signed_nat_list.expand_by_count l [] = [] := rfl

theorem poly_val_mem_subalgebra {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (S : Subalgebra R A) (x : ℕ → A)
    (hx : ∀ i, x i ∈ S) (p : signed_nat_list) : p.val x ∈ S := by
  have h := ring_hom_commutes_with_poly_eval_alt (S.val : S →+* A) (fun i => ⟨x i, hx i⟩) p
  have e : (S.val : S →+* A) ∘ (fun i => (⟨x i, hx i⟩ : S)) = x := rfl
  rw [e] at h
  rw [← h]
  exact SetLike.coe_mem _

end Lists

variable (c : certificate_type) (N : ℕ) (T : List ℕ) (η : ℕ → ℂ)

theorem coeff_beyond_list_length_vanishes {j : ℕ} (h : c.2.1.length ≤ j) : c.mv_polynomial_var_image N T η j = 0 := by
  simp [certificate_type.mv_polynomial_var_image, List.getElem?_eq_none h]

def intermediate_field_rational_function_pair_decomposition : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range (c.mv_polynomial_var_image N T η))

def pair_shift : intermediate_field_rational_function_pair_decomposition c N T η →+* ℂ := (intermediate_field_rational_function_pair_decomposition c N T η).val

theorem sigma_map_injective : Function.Injective (pair_shift c N T η) := Subtype.val_injective

def generator_in_field (j : ℕ) : intermediate_field_rational_function_pair_decomposition c N T η := ⟨c.mv_polynomial_var_image N T η j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩

@[simp] theorem inclusion_generator (j : ℕ) : pair_shift c N T η (generator_in_field c N T η j) = c.mv_polynomial_var_image N T η j := rfl

theorem inclusion_comp_generator : pair_shift c N T η ∘ generator_in_field c N T η = c.mv_polynomial_var_image N T η := rfl

def rational_function_eval_rational_function_pair_decomposition (i : ℕ) : intermediate_field_rational_function_pair_decomposition c N T η :=
  (c.2.2.2.2.1.getD i ([], [])).1.val (generator_in_field c N T η) / (c.2.2.2.2.1.getD i ([], [])).2.val (generator_in_field c N T η)

theorem rational_function_eval_target (i : ℕ) : pair_shift c N T η (rational_function_eval_rational_function_pair_decomposition c N T η i) = c.submodule_x N T η i := by
  rw [rational_function_eval_rational_function_pair_decomposition, map_div₀, ring_hom_commutes_with_poly_eval_alt, ring_hom_commutes_with_poly_eval_alt, inclusion_comp_generator]
  rfl

theorem generator_vanishes {j : ℕ} (h : c.2.1.length ≤ j) : generator_in_field c N T η j = 0 :=
  Subtype.ext (coeff_beyond_list_length_vanishes c N T η h)

theorem adjoin_range_top : IntermediateField.adjoin ℚ (Set.range (generator_in_field c N T η)) = ⊤ := by
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
  rfl

theorem adjoin_fin_range_top {M : ℕ} (hM : M + 1 = c.2.1.length) :
    IntermediateField.adjoin ℚ (Set.range fun j : Fin (M + 1) => generator_in_field c N T η j) = ⊤ := by
  rw [eq_top_iff, ← adjoin_range_top c N T η, IntermediateField.adjoin_le_iff]
  rintro _ ⟨j, rfl⟩
  by_cases h : j < M + 1
  · exact IntermediateField.subset_adjoin _ _ ⟨⟨j, h⟩, rfl⟩
  · rw [generator_vanishes c N T η (by omega)]
    exact zero_mem _

variable {c N T η} (boolean_component_weight : c.good_hypotheses N T η) (hT : ∀ i ∈ T, i < N)

include boolean_component_weight in
theorem sieve_in_unit_interval {i : ℕ} (hi : i < N) : η i ∈ intermediate_field_rational_function_pair_decomposition c N T η := by
  rcases boolean_component_weight.2.2.2.2.1 i hi with h | ⟨j, -, h⟩
  · rw [h]
    exact zero_mem _
  · rw [h]
    exact IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩

def eta_T_in_field (l : Fin T.length) : intermediate_field_rational_function_pair_decomposition c N T η := ⟨η (T.get l), sieve_in_unit_interval boolean_component_weight (hT _ (List.get_mem _ _))⟩

def eta_T_extended (l : ℕ) : intermediate_field_rational_function_pair_decomposition c N T η := if h : l < T.length then eta_T_in_field boolean_component_weight hT ⟨l, h⟩ else 0

theorem inclusion_eta_T : pair_shift c N T η ∘ eta_T_extended boolean_component_weight hT = indicator_fin2 T η := by
  funext l
  unfold eta_T_extended
  by_cases h : l < T.length
  · simp only [Function.comp_apply, h, ↓reduceDIte, list_lookup_in_range _ _ h]
    rfl
  · simp only [Function.comp_apply, h, ↓reduceDIte, map_zero, select_list_ge_length _ _ (not_lt.1 h)]

theorem polynomial_eval_commute (p : signed_nat_list) (a : intermediate_field_rational_function_pair_decomposition c N T η) :
    pair_shift c N T η (p.val (cons_nat a (eta_T_extended boolean_component_weight hT))) = p.val (cons_nat (pair_shift c N T η a) (indicator_fin2 T η)) := by
  rw [ring_hom_commutes_with_poly_eval_alt, prepend_map_commute, inclusion_eta_T]

theorem algebraic_independent_of_generators (hg : good_hypothesis T η) : AlgebraicIndependent ℚ (eta_T_in_field boolean_component_weight hT) :=
  AlgebraicIndependent.of_comp (intermediate_field_rational_function_pair_decomposition c N T η).val hg

theorem is_algebraic_adjoin_element (hL : eval_ring_homomorphism_properties) (j : ℕ) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range (eta_T_in_field boolean_component_weight hT))) (generator_in_field c N T η j) := by
  by_cases hj : j < c.2.1.length
  · obtain ⟨-, hs0, hs1⟩ := boolean_component_weight.2.2.2.1 j hj
    refine algebraic_from_vanishing_polynomial hL _ (c.2.2.1.getD j []) _ (eta_T_extended boolean_component_weight hT) (fun i => ?_) ?_ ?_
    · unfold eta_T_extended
      split_ifs
      · exact Algebra.subset_adjoin ⟨_, rfl⟩
      · exact zero_mem _
    · exact sigma_map_injective c N T η ((polynomial_eval_commute boolean_component_weight hT _ _).trans (hs0.trans (map_zero _).symm))
    · intro h
      apply hs1
      rw [← inclusion_generator, ← polynomial_eval_commute boolean_component_weight hT, h, map_zero]
  · rw [generator_vanishes c N T η (not_lt.1 hj)]
    exact isAlgebraic_zero

theorem is_algebraic_adjoin_element_single (hL : eval_ring_homomorphism_properties) :
    Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range (eta_T_in_field boolean_component_weight hT))) (intermediate_field_rational_function_pair_decomposition c N T η) := by
  let S := Algebra.adjoin ℚ (Set.range (eta_T_in_field boolean_component_weight hT))
  let C : IntermediateField ℚ (intermediate_field_rational_function_pair_decomposition c N T η) :=
    { (Subalgebra.algebraicClosure S (intermediate_field_rational_function_pair_decomposition c N T η)).restrictScalars ℚ with
      inv_mem' := fun x hx => (IsAlgebraic.inv_iff (R := S)).2 hx }
  have h : ⊤ ≤ C := by
    rw [← adjoin_range_top c N T η, IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    exact is_algebraic_adjoin_element boolean_component_weight hT hL j
  exact ⟨fun x => h trivial⟩

theorem is_transcendence_basis_rational_function_pair_decomposition (hL : eval_ring_homomorphism_properties) (hg : good_hypothesis T η) : IsTranscendenceBasis ℚ (eta_T_in_field boolean_component_weight hT) :=
  (algebraic_independent_of_generators boolean_component_weight hT hg).isTranscendenceBasis_iff_isAlgebraic.2 (is_algebraic_adjoin_element_single boolean_component_weight hT hL)

end bounded_height_framework.computable_polynomial_axioms_and_schanuel.rational_function_pair_decomposition
