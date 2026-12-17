module
public import Proofs.alg_indep_transfer

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.algebraic_independence_transfer_2
open diophantine_approximation_height_bounds MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.Field bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain
open Fintype (card)

namespace transcendence_data_construction

theorem rename_height {σ σ' : Type} {f : σ → σ'} (hf : Function.Injective f) {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : main_estimates_and_descent g P) : main_estimates_and_descent g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using hP.2

theorem eval_property_compose_injective {σ σ' R : Type} [CommRing R] {e : ℕ} {t : σ → R} {f : σ' → σ}
    (hf : Function.Injective f) (h : has_small_degree_annihilator e (t ∘ f)) : has_small_degree_annihilator e t := by
  obtain ⟨H, hH, hb, h0⟩ := h
  refine ⟨rename f H, fun h' => hH (rename_injective f hf (h'.trans (map_zero _).symm)), rename_height hf hb, ?_⟩
  rw [aeval_rename]
  exact h0

theorem number_field_eval_equiv {σ σ' F : Type} [Field F] [NumberField F] {e : ℕ} {r : ℝ} {t : σ → F} (f : σ' ≃ σ)
    (h : height_bound_exists_diophantine_approximation_framework_2 e r (t ∘ f)) : height_bound_exists_diophantine_approximation_framework_2 e r t := by
  obtain ⟨H, hH, hd, hc, h0⟩ := h
  refine ⟨rename f H, fun h' => hH (rename_injective f f.injective (h'.trans (map_zero _).symm)),
    (totalDegree_rename_le _ _).trans hd, fun α => ?_, ?_⟩
  · have hα : α = Finsupp.mapDomain f (Finsupp.mapDomain f.symm α) := by
      rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]
    rw [hα, coeff_rename_mapDomain f f.injective]
    exact hc _
  · rw [eval_rename]
    exact h0

theorem intermediate_field_eq_top_transcendence_data_construction {K K' ι σ : Type} [Field K] [CharZero K] [Field K'] [CharZero K'] [Algebra K K']
    {v : ι → K} (boolean_component_weight : gen v = ⊤) {x : σ → K'} (hx : IntermediateField.adjoin K (Set.range x) = ⊤)
    (L : IntermediateField ℚ K') (h_minimal_norm_2 : ∀ i, algebraMap K K' (v i) ∈ L) (hxL : ∀ i, x i ∈ L) : L = ⊤ := by
  have hK : ∀ f : K, algebraMap K K' f ∈ L := by
    intro f
    have hle : gen v ≤ L.comap (algebraMap K K').toRatAlgHom := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact h_minimal_norm_2 i
    exact hle (boolean_component_weight ▸ IntermediateField.mem_top)
  rw [eq_top_iff]
  intro y _
  have hy : y ∈ IntermediateField.adjoin K (Set.range x) := hx ▸ IntermediateField.mem_top
  have hle : (IntermediateField.adjoin K (Set.range x)).toSubfield ≤ L.toSubfield := by
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
    rintro _ (⟨f, rfl⟩ | ⟨i, rfl⟩)
    · exact hK f
    · exact hxL i
  exact hle hy

variable (X : filtration_data_structure_submodule_filtration_floor_decomposition) {τ : Type} [Fintype τ] (S : galois_descent_data_galois_descent_heights (Fin X.s ⊕ τ)) {K' : Type} [Field K'] [CharZero K']
  [Algebra X.K K'] (x' : S.γ ⊕ τ → K')

def combined_field_embedding : X.ι ⊕ τ → K' := Sum.elim (algebraMap X.K K' ∘ X.w) (x' ∘ Sum.inr)

def trivial_field_data (htop : gen (Sum.elim (extend_gamma_to_field X S x') (combined_field_embedding X S x')) = ⊤)
    (hb : IsTranscendenceBasis (gen (extend_gamma_to_field X S x')) (restrict_to_T X S x' ∘ S.T.equivFin.symm))
    (D : Fin S.T.card → Derivation ℚ K' K') (boolean_component_weight : ∀ i, ∀ x ∈ gen (extend_gamma_to_field X S x'), D i x = 0)
    (hd : ∀ i j, D i ((restrict_to_T X S x' ∘ S.T.equivFin.symm) j) = if i = j then 1 else 0) : transcendence_data_diophantine_approximation_framework_2 where
  K := K'
  κ := gen (extend_gamma_to_field X S x')
  fg_condition := IntermediateField.fg_adjoin_of_finite (Set.finite_range _)
  fg := by
    refine ⟨(Set.finite_range (Sum.elim (extend_gamma_to_field X S x') (combined_field_embedding X S x'))).toFinset, ?_⟩
    rw [Set.Finite.coe_toFinset, eq_top_iff]
    intro y _
    have hle : gen (Sum.elim (extend_gamma_to_field X S x') (combined_field_embedding X S x')) ≤
        (IntermediateField.adjoin (gen (extend_gamma_to_field X S x')) (Set.range (Sum.elim (extend_gamma_to_field X S x') (combined_field_embedding X S x')))).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.2 (IntermediateField.subset_adjoin _ _)
    exact hle (htop ▸ IntermediateField.mem_top)
  s := S.T.card
  T := restrict_to_T X S x' ∘ S.T.equivFin.symm
  basis := hb
  D := D
  vertical := boolean_component_weight
  dual := hd

def adjoin_subalgebra (htop : gen (Sum.elim (extend_gamma_to_field X S x') (combined_field_embedding X S x')) = ⊤)
    (hb : IsTranscendenceBasis (gen (extend_gamma_to_field X S x')) (restrict_to_T X S x' ∘ S.T.equivFin.symm))
    (D : Fin S.T.card → Derivation ℚ K' K') (boolean_component_weight : ∀ i, ∀ x ∈ gen (extend_gamma_to_field X S x'), D i x = 0)
    (hd : ∀ i j, D i ((restrict_to_T X S x' ∘ S.T.equivFin.symm) j) = if i = j then 1 else 0) (z' : valuation_data_diophantine_approximation_framework_2 K' ℚ)
    (hloc : is_closed_under_inverse z')
    (hmem : (∀ k, extend_gamma_to_field X S x' k ∈ z'.A) ∧ (∀ l, combined_field_embedding X S x' l ∈ z'.A) ∧
      ∀ i, (restrict_to_T X S x' ∘ S.T.equivFin.symm) i ∈ z'.A) : filtration_data_structure_submodule_filtration_floor_decomposition where
  totranscendence_data_diophantine_approximation_framework_2 := trivial_field_data X S x' htop hb D boolean_component_weight hd
  γ := X.γ ⊕ S.γ
  ι := X.ι ⊕ τ
  c := (extend_gamma_to_field X S x' : X.γ ⊕ S.γ → K')
  w := (combined_field_embedding X S x' : X.ι ⊕ τ → K')
  m := S.U.card
  j := fun k => Sum.inr (S.U.equivFin.symm k : S.γ)
  z := z'
  isLocal := hloc
  mem := hmem

omit [CharZero K'] in
theorem eval_injection_on_embedding (a : Fin X.m ↪ S.γ)
    (heq : ∀ i ∉ free_variable_finset X S a, aeval (Sum.elim (algebraMap X.K K' ∘ X.y) x') (constraint_polynomial_algebraic_independence_transfer_2 X S a i) = 0)
    (k : Fin X.m) : x' (.inl (a k)) = algebraMap X.K K' (X.c (X.j k)) := by
  classical
  have hnot : (Sum.inl (a k) : S.γ ⊕ τ) ∉ free_variable_finset X S a := by
    simp only [free_variable_finset, Finset.inl_mem_disjSum, Finset.mem_filter, not_and, not_forall, not_not]
    exact fun _ => ⟨k, rfl⟩
  have hch : ∀ h : ∃ k', a k' = a k, h.choose = k := fun h => a.injective h.choose_spec
  have hex : ∃ k', a k' = a k := ⟨k, rfl⟩
  have h := heq _ hnot
  simp only [constraint_polynomial_algebraic_independence_transfer_2, Sum.elim_inl, hex, ↓reduceDIte, hch, map_sub, aeval_X,
    Sum.elim_inr, Function.comp_apply, filtration_data_structure_submodule_filtration_floor_decomposition.y, sub_eq_zero] at h
  exact h

end transcendence_data_construction

open transcendence_data_construction in
theorem main_theorem_algebraic_independence_transfer_2 : transcendence_data_construction := by
  intro dual indep deriv h_cubic_diophantine_bound X g e τ _ ω S c a K' _ _ _ x' z' hX hτ hS he hT ha hloc complex_sign_to_zmod2 hx' heq hind htop
    cubic_diophantine_bound_for_helper_fn hb
  classical
  set eT := S.T.equivFin
  set nat_equiv_unit_finsupp := S.U.equivFin
  set t₀ : Fin X.s ⊕ τ → ℚ := Sum.elim (X.z.val ∘ X.T) ω
  have hb' : IsTranscendenceBasis (gen (extend_gamma_to_field X S x')) (restrict_to_T X S x' ∘ eT.symm) := hb.comp_equiv eT.symm
  obtain ⟨D, h_etale_chart, h_norm_bound_5⟩ := dual K' (gen (extend_gamma_to_field X S x')) S.T.card _ hb'
  have h_in_ideal_prod : gen (Sum.elim (extend_gamma_to_field X S x') (combined_field_embedding X S x')) = ⊤ := by
    refine intermediate_field_eq_top_transcendence_data_construction hX.top htop _ ?_ ?_
    · rintro (k | l)
      · exact IntermediateField.subset_adjoin _ _ ⟨.inl (.inl k), rfl⟩
      · exact IntermediateField.subset_adjoin _ _ ⟨.inr (.inl l), rfl⟩
    · rintro (j | t)
      · exact IntermediateField.subset_adjoin _ _ ⟨.inl (.inr j), rfl⟩
      · exact IntermediateField.subset_adjoin _ _ ⟨.inr (.inr t), rfl⟩
  have h_restrict_in_a : ∀ p : S.T, restrict_to_T X S x' p ∈ z'.A ∧ z'.val (restrict_to_T X S x' p) = t₀ p := by
    rintro ⟨i | t, hi⟩
    · exact complex_sign_to_zmod2 _ (X.mem.2.2 i)
    · exact hx' (.inr t)
  have hmem : (∀ k, extend_gamma_to_field X S x' k ∈ z'.A) ∧ (∀ l, combined_field_embedding X S x' l ∈ z'.A) ∧
      ∀ i, (restrict_to_T X S x' ∘ eT.symm) i ∈ z'.A := by
    refine ⟨?_, ?_, fun i => (h_restrict_in_a _).1⟩
    · rintro (k | j)
      · exact (complex_sign_to_zmod2 _ (X.mem.1 k)).1
      · exact (hx' (.inl j)).1
    · rintro (l | t)
      · exact (complex_sign_to_zmod2 _ (X.mem.2.1 l)).1
      · exact (hx' (.inr t)).1
  set X' := adjoin_subalgebra X S x' h_in_ideal_prod hb' D h_etale_chart h_norm_bound_5 z' hloc hmem
  have hfix := eval_injection_on_embedding X S x' a heq
  let mv_polynomial_split_var_equiv : Fin X.m ⊕ Fin X.s → Fin X'.m ⊕ Fin X'.s :=
    Sum.map (fun k => nat_equiv_unit_finsupp ⟨a k, (ha k).1⟩) fun i => eT ⟨.inl i, hT i⟩
  have ramification_idx_eq : Function.Injective mv_polynomial_split_var_equiv := by
    exact Sum.map_injective.2 ⟨fun k k' h => a.injective (congrArg Subtype.val (nat_equiv_unit_finsupp.injective h)),
      fun i i' h => Sum.inl_injective (congrArg Subtype.val (eT.injective h))⟩
  have term_bqwxrg : ∀ t, X'.y (mv_polynomial_split_var_equiv t) = algebraMap X.K K' (X.y t) := by
    rintro (k | i)
    · show x' (.inl (nat_equiv_unit_finsupp.symm (nat_equiv_unit_finsupp ⟨a k, (ha k).1⟩) : S.γ)) = _
      rw [Equiv.symm_apply_apply]
      exact hfix k
    · show restrict_to_T X S x' (eT.symm (eT ⟨.inl i, hT i⟩)) = _
      rw [Equiv.symm_apply_apply]
      rfl
  have hsize : ∀ g₀ x, bounded_dependence_with_constant g₀ X.y x → bounded_dependence_with_constant g₀ X'.y (algebraMap X.K K' x) :=
    fun g₀ x h => h_cubic_diophantine_bound g₀ g₀ _ _ X.K K' (algebraMap X.K K') mv_polynomial_split_var_equiv X.y X'.y x ramification_idx_eq term_bqwxrg le_rfl h
  have hconst : ∀ x ∈ X.κ, algebraMap X.K K' x ∈ gen (extend_gamma_to_field X S x') := by
    intro x hx
    rw [hX.base] at hx
    have hle : gen X.c ≤ (gen (extend_gamma_to_field X S x')).comap (algebraMap X.K K').toRatAlgHom := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨k, rfl⟩
      exact IntermediateField.subset_adjoin _ _ ⟨.inl k, rfl⟩
    exact hle hx
  let ε : filtration_data_structure_submodule_filtration_floor_decomposition.ramification_data_heights_valuations_kahler X X' :=
    { j := algebraMap X.K K'
      e := ⟨fun i => eT ⟨.inl i, hT i⟩, fun i i' h => Sum.inl_injective (congrArg Subtype.val (eT.injective h))⟩
      coord := fun i => by
        show restrict_to_T X S x' (eT.symm (eT ⟨.inl i, hT i⟩)) = _
        rw [Equiv.symm_apply_apply]
        rfl
      const := hconst
      size := hsize
      val := complex_sign_to_zmod2 }
  refine ⟨X', ε, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨Sum.inr, fun t => (hx' (.inr t)).2, fun u hu hj hw => deriv X.K K' (S.γ ⊕ τ) x' htop u hj ?_⟩
    rintro (j | t)
    · exact hu (x' (.inl j)) (IntermediateField.subset_adjoin ℚ (Set.range (extend_gamma_to_field X S x')) ⟨.inr j, rfl⟩)
    · exact hw t
  · have hy : X'.y = restrict_to_U_or_T X S x' ∘ Sum.map nat_equiv_unit_finsupp.symm eT.symm := by
      funext t
      rcases t with k | i <;> rfl
    have germ_weighted_count : ∀ x, bounded_dependence_with_constant g X.y x → bounded_dependence_with_constant e X'.y (algebraMap X.K K' x) := fun x h =>
      h_cubic_diophantine_bound g e _ _ K' K' (RingHom.id K') id X'.y X'.y _ Function.injective_id (fun _ => rfl) (by omega)
        (hsize g x h)
    have hnew : ∀ l, bounded_dependence_with_constant e X'.y (x' l) := fun l =>
      h_cubic_diophantine_bound e e _ _ K' K' (RingHom.id K') (Sum.map nat_equiv_unit_finsupp eT) (restrict_to_U_or_T X S x') X'.y (x' l)
        (Sum.map_injective.2 ⟨nat_equiv_unit_finsupp.injective, eT.injective⟩) (by rintro (j | p) <;> simp [hy]) le_rfl (cubic_diophantine_bound_for_helper_fn l)
    refine ⟨?_, rfl, h_in_ideal_prod, ?_, ?_, ?_, ?_⟩
    · rw [hy]
      exact (indep X g τ S a K' x' hX hT (fun k => (ha k).1) heq hind).comp _
        (Sum.map_injective.2 ⟨nat_equiv_unit_finsupp.symm.injective, eT.symm.injective⟩)
    · have h1 := hX.card_le
      have h2 := hS.1
      have h3 : S.U.card ≤ card S.γ := Finset.card_le_univ _
      have h4 : S.T.card ≤ X.s + card τ := by simpa using Finset.card_le_univ S.T
      simp only [Fintype.card_sum, Fintype.card_fin] at h1
      show card (Fin S.U.card ⊕ Fin S.T.card) + card (X.γ ⊕ S.γ) + card (X.ι ⊕ τ) + S.T.card ≤ e
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega
    · rintro (k | j)
      · exact germ_weighted_count _ (hX.size.1 k)
      · exact hnew (.inl j)
    · rintro (l | t)
      · exact germ_weighted_count _ (hX.size.2.1 l)
      · exact hnew (.inr t)
    · intro i
      refine (?_ : ∀ p : S.T, @bounded_dependence_with_constant e _ K' _ X'.y (restrict_to_T X S x' p)) (eT.symm i)
      rintro ⟨i₀ | t, hp⟩
      · exact germ_weighted_count _ (hX.size.2.2 i₀)
      · exact hnew (.inr t)
  · rintro (k | j)
    · exact .inl ⟨k, (complex_sign_to_zmod2 _ (X.mem.1 k)).2⟩
    · exact .inr ⟨j, (hx' (.inl j)).2⟩
  · intro h J h_norm_le_t hω
    refine ⟨?_, fun i => ?_⟩
    · rintro (l | t)
      · show ht (z'.val (algebraMap X.K K' (X.w l))) ≤ _
        rw [(complex_sign_to_zmod2 _ (X.mem.2.1 l)).2]
        exact h_norm_le_t.1 l
      · show ht (z'.val (x' (.inr t))) ≤ _
        rw [(hx' (.inr t)).2]
        exact hω t
    · show ht (z'.val (restrict_to_T X S x' (eT.symm i))) ≤ _
      rw [(h_restrict_in_a _).2]
      generalize eT.symm i = p
      rcases p with ⟨i₀ | t, hp⟩
      · exact h_norm_le_t.2 i₀
      · exact hω t
  · intro e' r h_last_component_3
    have hy : z'.val ∘ X'.y = S.combined_evaluation_algebraic_independence_bounding c t₀ ∘ Sum.map nat_equiv_unit_finsupp.symm eT.symm := by
      funext t
      rcases t with k | i
      · exact (hx' (.inl _)).2
      · exact (h_restrict_in_a _).2
    have hT' : z'.val ∘ X'.T = (fun p : S.T => t₀ p) ∘ eT.symm := funext fun i => (h_restrict_in_a _).2
    rcases h_last_component_3 with h | h
    · exact .inl (eval_property_compose_injective (Sum.map_injective.2 ⟨nat_equiv_unit_finsupp.symm.injective, eT.symm.injective⟩)
        (by rw [← hy]; exact h))
    · exact .inr (number_field_eval_equiv eT.symm (by rw [← hT']; exact h))

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.algebraic_independence_transfer_2
