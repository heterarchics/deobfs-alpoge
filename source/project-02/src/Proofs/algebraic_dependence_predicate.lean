module
public import Proofs.field_extension_transfer

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.Field
open MvPolynomial

section approximation_condition_weighted_triple_approximation

variable {σ τ : Type}

private theorem height_rename_injective_number_field_approximation_and_witt_vectors {g : ℕ} {P : MvPolynomial σ ℤ} (h : bounded_height_number_field_structure g P) {f : σ → τ}
    (hf : Function.Injective f) : bounded_height_number_field_structure g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun _ _ _ _ h ↦ Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using h.2

private theorem poly_degree_monotone_algebraic_independence_bounding {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : bounded_height_number_field_structure g P) (hg : g ≤ g') :
    bounded_height_number_field_structure g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem evaluation_divisibility_monotone {g g' : ℕ} {K : Type} [CommRing K] {y : τ → K} {x : K}
    (h : bounded_dependence_with_constant g y x) (hg : g ≤ g') : bounded_dependence_with_constant g' y x :=
  let ⟨H, kernel_nonzero, hb, hz⟩ := h
  ⟨H, kernel_nonzero, poly_degree_monotone_algebraic_independence_bounding hb hg, hz⟩

private theorem evaluation_predicate_under_injective_composition {g : ℕ} {K : Type} [CommRing K] {y : τ → K} {f : σ → τ}
    (hf : Function.Injective f) {x : K} (h : bounded_dependence_with_constant g (y ∘ f) x) : bounded_dependence_with_constant g y x := by
  obtain ⟨H, kernel_nonzero, hb, hz⟩ := h
  refine ⟨rename (Option.map f) H, ?_, height_rename_injective_number_field_approximation_and_witt_vectors hb (Option.map_injective hf), ?_⟩
  · exact (map_ne_zero_iff _ (rename_injective _ (Option.map_injective hf))).mpr kernel_nonzero
  · have : (fun o : Option τ ↦ o.elim x y) ∘ Option.map f = fun o ↦ o.elim x (y ∘ f) := by
      funext o
      cases o <;> rfl
    rw [aeval_rename, this]
    exact hz

private theorem non_algebraic_independence_from_predicate {g : ℕ} {K : Type} [Field K] [CharZero K]
    {z : τ → K} (h : bounded_algebraic_dependence g z) : ¬ AlgebraicIndependent ℚ z := by
  obtain ⟨H, kernel_nonzero, -, hz⟩ := h
  intro hi
  apply kernel_nonzero
  apply map_injective _ (RingHom.injective_int (algebraMap ℤ ℚ))
  rw [map_zero]
  apply hi
  rw [aeval_map_algebraMap, hz, map_zero]

private theorem approximant_is_algebraic {g : ℕ} {K : Type} [Field K] [CharZero K] {y : τ → K}
    {x : K} (hy : AlgebraicIndependent ℚ y) (h : bounded_dependence_with_constant g y x) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range y)) x := by
  rw [IntermediateField.isAlgebraic_adjoin_iff]
  by_contra hx
  exact non_algebraic_independence_from_predicate h (AlgebraicIndependent.option_iff.mpr ⟨hy, hx⟩)

end approximation_condition_weighted_triple_approximation

section entropy_method_data

variable {K : Type} [Field K] [CharZero K]

private def intermediate_field_inclusion_ring_hom {M : IntermediateField ℚ K} {E : Type} [Field E] [Algebra E K]
    (L : IntermediateField E K) (h : ∀ a ∈ M, a ∈ L) : M →+* L where
  toFun a := ⟨a, h a a.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

omit [CharZero K] in
private theorem algebraic_transfer_along_compatible_ring_hom {A B : Type} [Field A] [Field B] [Algebra A K] [Algebra B K]
    (f : A →+* B) (hf : ∀ a, algebraMap B K (f a) = algebraMap A K a) {x : K}
    (hx : IsAlgebraic A x) : IsAlgebraic B x := by
  let := f.toAlgebra
  have : IsScalarTower A B K := .of_algebraMap_eq fun a ↦ (hf a).symm
  exact hx.tower_top B

omit [CharZero K] in
private theorem algebraic_independence_transfer_field_extension_transfer {A B : Type} [Field A] [Field B] [Algebra A K]
    [Algebra B K] (f : A →+* B) (hf : ∀ a, algebraMap B K (f a) = algebraMap A K a)
    (halg : ∀ b : B, IsAlgebraic A (algebraMap B K b)) {ι : Type} {x : ι → K}
    (hx : AlgebraicIndependent A x) : AlgebraicIndependent B x := by
  let := f.toAlgebra
  have : IsScalarTower A B K := .of_algebraMap_eq fun a ↦ (hf a).symm
  have : Algebra.IsAlgebraic A B := ⟨fun b ↦
    (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom A B K) (algebraMap B K).injective).mp
      (halg b)⟩
  exact hx.extendScalars B

private theorem algebraic_element_preserved_by_adjoin {M : IntermediateField ℚ K} {s : Set K}
    (hs : ∀ a ∈ s, IsAlgebraic M a) {a : K} (ha : a ∈ IntermediateField.adjoin ℚ s) :
    IsAlgebraic M a := by
  have : IntermediateField.adjoin ℚ s ≤ (algebraicClosure M K).restrictScalars ℚ :=
    IntermediateField.adjoin_le_iff.mpr fun b hb ↦ mem_algebraicClosure_iff.mpr (hs b hb)
  exact mem_algebraicClosure_iff.mp (this ha)

private theorem transcendence_basis_decomposition {α γ ι : Type} {a : α → K} {c : γ → K}
    {t : ι → K} (hind : AlgebraicIndependent ℚ (Sum.elim a t)) (ha : ∀ i, a i ∈ gen c)
    (hc : ∀ j, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range a)) (c j))
    (hK : ∀ z : K, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (Sum.elim a t))) z) :
    IsTranscendenceBasis (gen c) t := by
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic,
    ← IntermediateField.isAlgebraic_adjoin_iff_top]
  constructor
  · have hswap : Sum.elim a t ∘ Sum.swap = Sum.elim t a := by
      funext i
      cases i <;> rfl
    have h₁ := (AlgebraicIndependent.sumElim_iff.mp
      (hswap ▸ hind.comp _ (Function.LeftInverse.injective Sum.swap_swap))).2
    refine algebraic_independence_transfer_field_extension_transfer
      (intermediate_field_inclusion_ring_hom (M := IntermediateField.adjoin ℚ (Set.range a)) (gen c) fun z hz ↦ ?_)
      (fun _ ↦ rfl)
      (fun b ↦ algebraic_element_preserved_by_adjoin ?_ b.2)
      (IntermediateField.algebraicIndependent_adjoin_iff.mpr h₁)
    · exact (IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact ha i) :
        IntermediateField.adjoin ℚ (Set.range a) ≤ gen c) hz
    · rintro _ ⟨j, rfl⟩
      exact hc j
  · refine ⟨fun z ↦ algebraic_transfer_along_compatible_ring_hom (intermediate_field_inclusion_ring_hom
      (M := IntermediateField.adjoin ℚ (Set.range (Sum.elim a t)))
      (IntermediateField.adjoin (gen c) (Set.range t)) fun b hb ↦ ?_) (fun _ ↦ rfl) (hK z)⟩
    refine (IntermediateField.adjoin_le_iff.mpr ?_ :
      IntermediateField.adjoin ℚ (Set.range (Sum.elim a t)) ≤
        (IntermediateField.adjoin (gen c) (Set.range t)).restrictScalars ℚ) hb
    rintro _ ⟨i | i, rfl⟩
    · rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars]
      exact (IntermediateField.adjoin (gen c) (Set.range t)).algebraMap_mem ⟨a i, ha i⟩
    · rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars]
      exact IntermediateField.subset_adjoin (gen c) (Set.range t) ⟨i, rfl⟩

end entropy_method_data

section Jacobian

variable {F : Type} [Field F]

private theorem pderiv_rename_injective_approximation_algebraic_properties {α β : Type} [Fintype α] [Fintype β] (f : α → β) (w v : β → F)
    (P : MvPolynomial α ℤ) :
    ∑ l, v l * aeval w (pderiv l (rename f P)) = ∑ a, v (f a) * aeval (w ∘ f) (pderiv a P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, mul_add, Finset.sum_add_distrib, hp, hq]
  | mul_X p a hp =>
    simp only [map_mul, rename_X, pderiv_mul, pderiv_X, map_add, aeval_X, aeval_rename, mul_add,
      Finset.sum_add_distrib, Pi.single_apply, apply_ite (aeval _), map_zero, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Function.comp_apply]
    simp only [← mul_assoc]
    rw [← Finset.sum_mul, ← Finset.sum_mul, hp]

private theorem iterated_aeval_compose {γ σ : Type} (c : γ → F) (t : σ → F)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval t (aeval (Sum.elim (fun j ↦ C (c j)) X) P : MvPolynomial σ F) =
      aeval (Sum.elim c t) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p b hp =>
    rw [map_mul, map_mul, map_mul, hp]
    cases b <;> simp

private theorem pderiv_commutes_with_aeval_substitution_field_extension_transfer {γ σ : Type} (c : γ → F) (t : σ → F)
    (P : MvPolynomial (γ ⊕ σ) ℤ) (l : σ) :
    aeval t (pderiv l (aeval (Sum.elim (fun j ↦ C (c j)) X) P : MvPolynomial σ F)) =
      aeval (Sum.elim c t) (pderiv (.inr l) P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p b hp =>
    cases b <;>
    · simp only [map_mul, map_add, aeval_X, Sum.elim_inl, Sum.elim_inr, pderiv_mul, pderiv_C,
        pderiv_X, Pi.single_apply, mul_zero, add_zero, hp, iterated_aeval_compose, Sum.inr.injEq,
        reduceCtorEq, ite_false]
      try split_ifs
      all_goals simp

end Jacobian

section Joined

variable {σ ν : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]

private def combined_rename_map (S : galois_descent_data_galois_descent_heights σ) (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) :
    S.γ ⊕ (σ ⊕ ν) → MvPolynomial (S.γ ⊕ (σ ⊕ ν)) ℤ :=
  Sum.elim (fun j ↦ rename Sum.inl (S.H j))
    (Sum.elim (fun i ↦ rename (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)) (S.R i))
      fun k ↦ rename Sum.inr (ρ k))

private def field_index_set (S : galois_descent_data_galois_descent_heights σ) : Finset (S.γ ⊕ (σ ⊕ ν)) := S.U.disjSum (S.T.disjSum ∅)

private def field_index_equiv (S : galois_descent_data_galois_descent_heights σ) : S.U ⊕ S.T ≃ field_index_set (ν := ν) S where
  toFun := Sum.elim (fun j ↦ ⟨.inl j, by simp [field_index_set]⟩)
    fun i ↦ ⟨.inr (.inl i), by simp [field_index_set]⟩
  invFun
    | ⟨.inl j, h⟩ => .inl ⟨j, by simpa [field_index_set] using h⟩
    | ⟨.inr (.inl i), h⟩ => .inr ⟨i, by simpa [field_index_set] using h⟩
    | ⟨.inr (.inr _), h⟩ => absurd h (by simp [field_index_set])
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro ⟨_ | _ | _, h⟩ <;> first | rfl | simp [field_index_set] at h

private theorem field_extension_property_field_extension_transfer {F : Type} [Field F] {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ}
    {S : galois_descent_data_galois_descent_heights σ} {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F} {c : S.γ → F} (hx : trivial_square_zero_spec ρ x v)
    (hS : S.solution_point_data c (x ∘ .inl)) : jacobian_nondegeneracy_algebraic_independence_bounding (field_index_set S) (combined_rename_map S ρ) (Sum.elim c x) := by
  obtain ⟨⟨hH, h_left⟩, hR, h_c_r⟩ := hS
  have hf : Sum.elim c x ∘ Sum.elim Sum.inl (Sum.inr ∘ Sum.inl) = Sum.elim c (x ∘ .inl) := by
    funext b
    cases b <;> rfl
  refine ⟨?_, fun u hu existence_of_differentiable_determinant_function ↦ ?_⟩
  · rintro (j | i | k) hi
    · rw [combined_rename_map, Sum.elim_inl, aeval_rename, Sum.elim_comp_inl]
      exact hH j (by simpa [field_index_set] using hi)
    · rw [combined_rename_map, Sum.elim_inr, Sum.elim_inl, aeval_rename, hf, ← iterated_aeval_compose]
      exact hR i (by simpa [field_index_set] using hi)
    · rw [combined_rename_map, Sum.elim_inr, Sum.elim_inr, aeval_rename, Sum.elim_comp_inr]
      exact hx.1 k
  have hc : u ∘ Sum.inl = 0 := by
    refine h_left _ (fun l hl ↦ hu _ (by simpa [field_index_set] using hl)) fun j hj ↦ ?_
    have := existence_of_differentiable_determinant_function (.inl j) (by simpa [field_index_set] using hj)
    rwa [combined_rename_map, Sum.elim_inl, pderiv_rename_injective_approximation_algebraic_properties, Sum.elim_comp_inl] at this
  have hs : u ∘ Sum.inr ∘ Sum.inl = 0 := by
    refine h_c_r _ (fun l hl ↦ hu _ (by simpa [field_index_set] using hl)) fun i hi ↦ ?_
    have := existence_of_differentiable_determinant_function (.inr (.inl i)) (by simpa [field_index_set] using hi)
    rw [combined_rename_map, Sum.elim_inr, Sum.elim_inl, pderiv_rename_injective_approximation_algebraic_properties, hf,
      Fintype.sum_sum_type] at this
    have hc' : ∀ a, u (.inl a) = 0 := fun a ↦ congrFun hc a
    simpa [pderiv_commutes_with_aeval_substitution_field_extension_transfer, hc'] using this
  have hn : u ∘ Sum.inr ∘ Sum.inr = 0 := by
    refine Matrix.eq_zero_of_mulVec_eq_zero hx.2.1 (funext fun k ↦ ?_)
    have := existence_of_differentiable_determinant_function (.inr (.inr k)) (by simp [field_index_set])
    rw [combined_rename_map, Sum.elim_inr, Sum.elim_inr, pderiv_rename_injective_approximation_algebraic_properties, Sum.elim_comp_inr,
      Fintype.sum_sum_type] at this
    have hs' : ∀ i, u (.inr (.inl i)) = 0 := fun i ↦ congrFun hs i
    simpa [Matrix.mulVec, dotProduct, hs', mul_comm] using this
  funext l
  rcases l with j | i | k
  exacts [congrFun hc j, congrFun hs i, congrFun hn k]

end Joined

private theorem lift_growth_properties {G G' : ℕ → ℕ} (h : Lift G G') (g : ℕ) :
    G (2 * g) ≤ G' g ∧ 5 * g ≤ G' g := by
  obtain ⟨⟨hmono, house_pow_le_pow_house⟩, is_match_at⟩ := h
  have hsq : ∀ b, 5 * b + 1 ≤ G b := fun b ↦ by
    have h₁ : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h₂ : 5 * b + 1 ≤ (b + 2) ^ 2 := by nlinarith [Nat.le_mul_self b]
    exact h₂.trans (h₁.trans (house_pow_le_pow_house b))
  have tower_growth_result : ∀ n b, b ≤ G^[n] b := by
    intro n
    induction n with
    | zero => exact fun _ ↦ le_rfl
    | succ n ih => exact fun b ↦ (by linarith [hsq b] : b ≤ G b).trans (ih (G b))
  have h₁ : G (G g) ≤ G' g := (tower_growth_result 97 (G (G g))).trans (is_match_at g)
  have h₂ : G g ≤ G (G g) := hmono (by linarith [hsq g])
  exact ⟨(hmono (by linarith [hsq g])).trans h₁, by linarith [hsq g]⟩

theorem main_result_109 : field_lift_preservation := by
  intro h_dual_derivations h_inj_result symplectic_faithful G G' hGG' hL g σ ν F _ _ _ _ _ _ ρ S x v c hcard hρ hS hx h_extra_46
  have jacobian_nondegenerate : has_nat_size.unramified_condition G := hL.2.2.2.2.2.2.2.2.2.1
  obtain ⟨homogeneous_poly_eval_bound_galois_valuation_analytic_structure, iterate_lower_bound⟩ := lift_growth_properties hGG' g
  have h₀ := field_extension_property_field_extension_transfer hx h_extra_46
  obtain ⟨K, _, _, w, htop, homogeneous_submodule_as_span, house_zero_eq_zero_house_function_and_theta_polynomials, hind⟩ := h_inj_result _ F _ _ _ h₀
  have hw := symplectic_faithful _ K F _ _ w _ homogeneous_submodule_as_span house_zero_eq_zero_house_function_and_theta_polynomials h₀
  have h_nullstellensatz_inv : zero_preserving_map (w ∘ Sum.inl) c := fun f hf ↦ by
    have := homogeneous_submodule_as_span (rename Sum.inl f) (by rwa [aeval_rename])
    rwa [aeval_rename, Sum.elim_comp_inl] at this
  have hwc : jacobian_nondegeneracy_algebraic_independence_bounding S.U S.H (w ∘ Sum.inl) := symplectic_faithful _ K F _ _ _ _ h_nullstellensatz_inv (fun j hj ↦ by
    have := house_zero_eq_zero_house_function_and_theta_polynomials (.inl j) (by simpa [field_index_set] using hj)
    rwa [combined_rename_map, Sum.elim_inl, aeval_rename] at this) h_extra_46.1
  set y := S.image_of_e_as_finset (w ∘ Sum.inl) ((w ∘ Sum.inr) ∘ Sum.inl)
  have hfy : (fun t : field_index_set (ν := ν) S ↦ w t) ∘ field_index_equiv S = y := by
    funext i
    cases i <;> rfl
  have hy : AlgebraicIndependent ℚ y := hfy ▸ hind.comp _ (field_index_equiv (ν := ν) S).injective
  have hsize : ∀ l, bounded_dependence_with_constant (G' g) y (w l) := fun l ↦ by
    have triple_sum_card_le : Fintype.card (S.γ ⊕ (σ ⊕ ν)) ≤ 2 * g := by
      rw [Fintype.card_sum]
      have := hS.1
      omega
    have hb : ∀ i ∉ field_index_set (ν := ν) S, bounded_height_number_field_structure (2 * g) (combined_rename_map S ρ i) := by
      rintro (j | i | k) -
      · exact poly_degree_monotone_algebraic_independence_bounding (height_rename_injective_number_field_approximation_and_witt_vectors (hS.2.1 j) Sum.inl_injective) (by omega)
      · exact poly_degree_monotone_algebraic_independence_bounding (height_rename_injective_number_field_approximation_and_witt_vectors (hS.2.2 i) (Sum.inl_injective.sumElim
          (Sum.inr_injective.comp Sum.inl_injective) fun _ _ ↦ Sum.inl_ne_inr)) (by omega)
      · exact poly_degree_monotone_algebraic_independence_bounding (height_rename_injective_number_field_approximation_and_witt_vectors (hρ k) Sum.inr_injective) (by omega)
    have h := jacobian_nondegenerate (2 * g) _ K _ _ w triple_sum_card_le hb hw l
    have hsymm : y ∘ (field_index_equiv (ν := ν) S).symm = fun t : field_index_set (ν := ν) S ↦ w t := by
      rw [← hfy, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
    rw [← hsymm] at h
    exact evaluation_divisibility_monotone (evaluation_predicate_under_injective_composition (field_index_equiv (ν := ν) S).symm.injective h) homogeneous_poly_eval_bound_galois_valuation_analytic_structure
  have hbasis : IsTranscendenceBasis (gen (w ∘ Sum.inl))
      fun i : S.T ↦ ((w ∘ Sum.inr) ∘ Sum.inl) i := by
    refine transcendence_basis_decomposition (a := fun j : S.U ↦ (w ∘ Sum.inl) j) hy
      (fun i ↦ IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩) (fun j ↦ ?_) fun z ↦ ?_
    · have hyU : AlgebraicIndependent ℚ (y ∘ Sum.inl) := hy.comp Sum.inl Sum.inl_injective
      exact approximant_is_algebraic hyU (jacobian_nondegenerate g S.γ K S.U S.H _ hS.1 (fun j _ ↦ hS.2.1 j) hwc j)
    · refine algebraic_element_preserved_by_adjoin (s := Set.range w) ?_
        (show z ∈ gen w from htop ▸ IntermediateField.mem_top)
      rintro _ ⟨l, rfl⟩
      exact approximant_is_algebraic hy (hsize l)
  replace hbasis := (isTranscendenceBasis_equiv S.T.equivFin.symm).mpr hbasis
  obtain ⟨D, h_dual_result_2, h_matrix_identity_2⟩ := h_dual_derivations K _ _ _ hbasis
  have hfg : (⊤ : IntermediateField (gen (w ∘ Sum.inl)) K).FG := by
    refine ⟨(Set.finite_range w).toFinset, eq_top_iff.mpr fun z _ ↦ ?_⟩
    have hz : z ∈ gen w := htop ▸ IntermediateField.mem_top
    rw [Set.Finite.coe_toFinset]
    refine (IntermediateField.adjoin_le_iff.mpr fun b hb ↦ ?_ :
      gen w ≤ (IntermediateField.adjoin (gen (w ∘ Sum.inl)) (Set.range w)).restrictScalars ℚ) hz
    rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars]
    exact IntermediateField.subset_adjoin _ _ hb
  let X : transcendence_data_diophantine_approximation_framework_2 :=
    { K := K
      κ := gen (w ∘ Sum.inl)
      fg_condition := IntermediateField.fg_adjoin_of_finite (Set.finite_range _)
      fg := hfg
      s := S.T.card
      T := _
      basis := hbasis
      D := D
      vertical := h_dual_result_2
      dual := h_matrix_identity_2 }
  refine ⟨X, w ∘ Sum.inl, w ∘ Sum.inr, S.T.equivFin.symm, fun _ ↦ rfl,
    ⟨hy, rfl, ?_, ?_, fun j ↦ hsize _, fun l ↦ hsize _, fun i ↦ hsize _⟩, ?_, fun i ↦ ?_⟩
  · rw [Sum.elim_comp_inl_inr]
    exact htop
  · have h₁ := S.U.card_le_univ
    have h₂ := S.T.card_le_univ
    have h₃ := hS.1
    rw [Fintype.card_sum] at hcard
    change Fintype.card (S.U ⊕ S.T) + Fintype.card S.γ + Fintype.card (σ ⊕ ν) + S.T.card ≤ G' g
    simp only [Fintype.card_sum, Fintype.card_coe]
    omega
  · rw [Sum.elim_comp_inl_inr]
    exact homogeneous_submodule_as_span
  · have := house_zero_eq_zero_house_function_and_theta_polynomials (.inr (.inr i)) (by simp [field_index_set])
    rwa [combined_rename_map, Sum.elim_inr, Sum.elim_inr, aeval_rename] at this

end bounded_height_framework.V.algebraic_independence_bounding.Field
