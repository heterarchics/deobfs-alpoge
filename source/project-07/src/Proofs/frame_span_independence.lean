module

public import Proofs.witt_kahler_derivation

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler

namespace implication_to_heights_valuations_kahler_4

open IntermediateField

section Disjoint

variable {k K L E : Type} [Field k] [Field K] [Field L] [Field E] [Algebra k K] [Algebra k L] [Algebra k E]
  [Algebra L E] [IsScalarTower k L E]

private def frame_span_set (y : K →ₐ[k] E) (G : IntermediateField k L) : Set E :=
  {a | ∃ g ∈ G, ∃ f : K, a = algebraMap L E g * y f}

omit [IsScalarTower k L E] in
private lemma frame_span_set_mul_closed {y : K →ₐ[k] E} {G : IntermediateField k L} {a b : E} (ha : a ∈ frame_span_set y G)
    (hb : b ∈ frame_span_set y G) : a * b ∈ frame_span_set y G := by
  obtain ⟨g, hg, f, rfl⟩ := ha
  obtain ⟨g', hg', f', rfl⟩ := hb
  exact ⟨g * g', G.mul_mem hg hg', f * f', by rw [map_mul, map_mul]; ring⟩

omit [IsScalarTower k L E] in
private lemma frame_span_mul_closed {y : K →ₐ[k] E} {G : IntermediateField k L} {a b : E}
    (ha : a ∈ Submodule.span k (frame_span_set y G)) (hb : b ∈ Submodule.span k (frame_span_set y G)) :
    a * b ∈ Submodule.span k (frame_span_set y G) := by
  have h := Submodule.mul_mem_mul ha hb
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact frame_span_set_mul_closed ha hb

omit [IsScalarTower k L E] in
private lemma adjoin_in_submodule_if_monomials_in (y : K →ₐ[k] E) (G : IntermediateField k L) :
    Algebra.adjoin k (Set.range y ∪ algebraMap L E '' G) ≤
      (Submodule.span k (frame_span_set y G)).toSubalgebra
        (Submodule.subset_span ⟨1, G.one_mem, 1, by simp⟩) (fun _ _ => frame_span_mul_closed) := by
  refine Algebra.adjoin_le ?_
  rintro _ (⟨f, rfl⟩ | ⟨g, hg, rfl⟩)
  · exact Submodule.subset_span ⟨1, G.one_mem, f, by simp⟩
  · exact Submodule.subset_span ⟨g, hg, 1, by simp⟩

private def power_series_converges_to_power_series_convergence {β : Type} (y : K →ₐ[k] E) (G : IntermediateField k L) (B : Module.Basis β k K) (a : E) :
    Prop :=
  ∃ h : β →₀ L, (∀ b, h b ∈ G) ∧ a = h.sum fun b c => algebraMap L E c * y (B b)

private lemma span_implies_L_combination_rep {β : Type} {y : K →ₐ[k] E} {G : IntermediateField k L} (B : Module.Basis β k K)
    {a : E} (ha : a ∈ Submodule.span k (frame_span_set y G)) : power_series_converges_to_power_series_convergence y G B a := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨g, hg, f, rfl⟩ := ha
    refine ⟨(B.repr f).mapRange (fun c => algebraMap k L c * g) (by simp), fun b => ?_, ?_⟩
    · simpa using G.mul_mem (G.algebraMap_mem (B.repr f b)) hg
    · rw [Finsupp.sum_mapRange_index (by simp)]
      conv_lhs => rw [← B.linearCombination_repr f]
      rw [Finsupp.linearCombination_apply, map_finsuppSum, Finsupp.mul_sum]
      refine Finsupp.sum_congr fun b _ => ?_
      rw [map_smul, map_mul, ← IsScalarTower.algebraMap_apply, Algebra.smul_def]
      ring
  | zero => exact ⟨0, fun b => by simp, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨h, hh, rfl⟩ := ha
    obtain ⟨h', hh', rfl⟩ := hb
    refine ⟨h + h', fun b => by simpa using G.add_mem (hh b) (hh' b), ?_⟩
    rw [Finsupp.sum_add_index' (by simp) (by intros; rw [map_add, add_mul])]
  | smul c a _ ha =>
    obtain ⟨h, hh, rfl⟩ := ha
    refine ⟨algebraMap k L c • h, fun b => by simpa using G.smul_mem (x := c) (hh b), ?_⟩
    rw [Finsupp.sum_smul_index (by simp), Finsupp.smul_sum]
    refine Finsupp.sum_congr fun b _ => ?_
    rw [map_mul, ← IsScalarTower.algebraMap_apply, Algebra.smul_def]
    ring

omit [Algebra k L] [IsScalarTower k L E] in
private lemma linear_map_coeff_vanishes {β : Type} {y : K →ₐ[k] E}
    (hy : ∀ (n : ℕ) (f : Fin n → K), LinearIndependent k f → LinearIndependent L (y ∘ f))
    (B : Module.Basis β k K) (s : Finset β) (c : β → L)
    (hc : ∑ b ∈ s, algebraMap L E (c b) * y (B b) = 0) : ∀ b ∈ s, c b = 0 := by
  classical
  let e := s.equivFin.symm
  have hli := hy _ (fun t => B (e t)) (B.linearIndependent.comp _ (Subtype.val_injective.comp e.injective))
  rw [Fintype.linearIndependent_iff] at hli
  have house_zero_eq_zero_house_function_and_theta_polynomials := hli (fun t => c (e t)) (by
    calc ∑ t, c (e t) • (y ∘ fun t => B (e t)) t
        = ∑ t, (fun b : s => algebraMap L E (c b) * y (B b)) (e t) := by simp [Algebra.smul_def]
      _ = ∑ b : s, algebraMap L E (c b) * y (B b) := e.sum_comp (fun b : s => algebraMap L E (c b) * y (B b))
      _ = 0 := by rw [Finset.sum_coe_sort s (fun b => algebraMap L E (c b) * y (B b))]; exact hc)
  intro b hb
  simpa using house_zero_eq_zero_house_function_and_theta_polynomials (e.symm ⟨b, hb⟩)

omit [IsScalarTower k L E] in
private lemma weighted_independence_of_representable_elements {β : Type} {y : K →ₐ[k] E}
    (hy : ∀ (n : ℕ) (f : Fin n → K), LinearIndependent k f → LinearIndependent L (y ∘ f))
    (B : Module.Basis β k K) (G : IntermediateField k L) {n : ℕ} (v : Fin n → L) (boolean_component_weight : LinearIndependent G v)
    (a : Fin n → E) (ha : ∀ j, power_series_converges_to_power_series_convergence y G B (a j)) (hsum : ∑ j, a j * algebraMap L E (v j) = 0) :
    ∀ j, a j = 0 := by
  classical
  choose h hh ha using ha
  let s := Finset.univ.biUnion fun j => (h j).support
  have hs : ∀ j, (h j).support ⊆ s := fun j =>
    Finset.subset_biUnion_of_mem (fun j => (h j).support) (Finset.mem_univ j)
  have exp_nilpotent_intertiner : ∀ j, a j = ∑ b ∈ s, algebraMap L E (h j b) * y (B b) := fun j => by
    rw [ha j, Finsupp.sum_of_support_subset _ (hs j) _ (fun b _ => by simp)]
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ b ∈ s, ∑ j, h j b * v j = 0 := by
    refine linear_map_coeff_vanishes hy B s _ ?_
    calc ∑ b ∈ s, algebraMap L E (∑ j, h j b * v j) * y (B b)
        = ∑ b ∈ s, ∑ j, algebraMap L E (h j b) * y (B b) * algebraMap L E (v j) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_mul]
          ring
      _ = ∑ j, a j * algebraMap L E (v j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [exp_nilpotent_intertiner j, Finset.sum_mul]
      _ = 0 := hsum
  have h_deg : ∀ b j, h j b = 0 := by
    intro b j
    by_cases hb : b ∈ s
    · have := Fintype.linearIndependent_iff.1 boolean_component_weight (fun j => ⟨h j b, hh j b⟩)
        (by simpa [IntermediateField.smul_def] using house_zero_eq_zero_house_function_and_theta_polynomials b hb) j
      simpa using congrArg Subtype.val this
    · exact Finsupp.notMem_support_iff.1 fun hm => hb (hs j hm)
  intro j
  rw [exp_nilpotent_intertiner j]
  simp [h_deg]

private lemma linear_independence_transfer_to_intermediate {y : K →ₐ[k] E}
    (hy : ∀ (n : ℕ) (f : Fin n → K), LinearIndependent k f → LinearIndependent L (y ∘ f))
    (G : IntermediateField k L) (F : IntermediateField k E) (hF : F ≤ adjoin k (Set.range y ∪ algebraMap L E '' G))
    {n : ℕ} (v : Fin n → L) (boolean_component_weight : LinearIndependent G v) : LinearIndependent F (algebraMap L E ∘ v) := by
  classical
  set A := Algebra.adjoin k (Set.range y ∪ algebraMap L E '' G)
  have hden : ∀ c ∈ F, ∃ s ∈ A, s ≠ 0 ∧ c * s ∈ A := by
    intro c hc
    obtain ⟨r, hr, s, hs, rfl⟩ := mem_adjoin_iff_div.1 (hF hc)
    by_cases h0 : s = 0
    · exact ⟨1, A.one_mem, one_ne_zero, by simp [h0, A.zero_mem]⟩
    · exact ⟨s, hs, h0, by rwa [div_mul_cancel₀ r h0]⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  choose s hsA hs0 hgs using fun j => hden (g j) (g j).2
  have H_product_rule : ∏ l, s l ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hs0 l
  have hmem : ∀ j, (g j : E) * ∏ l, s l ∈ A := fun j => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ← mul_assoc]
    exact A.mul_mem (hgs j) (A.prod_mem fun l _ => hsA l)
  have hg' : ∑ j, (g j : E) * algebraMap L E (v j) = 0 := by
    simpa [IntermediateField.smul_def] using hg
  have house_zero_eq_zero_house_function_and_theta_polynomials := weighted_independence_of_representable_elements hy (Module.Basis.ofVectorSpace k K) G v boolean_component_weight (fun j => (g j : E) * ∏ l, s l)
    (fun j => span_implies_L_combination_rep _ (adjoin_in_submodule_if_monomials_in y G (hmem j))) (by
      simp_rw [mul_right_comm _ (∏ l, s l)]
      rw [← Finset.sum_mul, hg', zero_mul])
  exact_mod_cast (mul_eq_zero.1 (house_zero_eq_zero_house_function_and_theta_polynomials j)).resolve_right H_product_rule

omit [Algebra k L] [IsScalarTower k L E] in
private lemma linear_independence_from_range_to_intermediate {F : IntermediateField k E}
    (hF : ∀ c ∈ F, c ∈ Set.range (algebraMap L E)) {n : ℕ} {w : Fin n → E} (hw : LinearIndependent L w) :
    LinearIndependent F w := by
  rw [Fintype.linearIndependent_iff] at hw ⊢
  intro g hg j
  choose l hl using fun j => hF _ (g j).2
  have house_zero_eq_zero_house_function_and_theta_polynomials := hw l (by simpa [Algebra.smul_def, hl, IntermediateField.smul_def] using hg)
  exact Subtype.ext (by rw [← hl j, house_zero_eq_zero_house_function_and_theta_polynomials j, map_zero]; rfl)

end Disjoint

section Power

variable {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K]

private def derivation_structure_empty_index (D : Derivation k K K) [DecidableEq PEmpty] : derivation_extension_data D PEmpty where
  L := k
  x := fun i => i.elim
  independent := fun i => i.elim
  adjoin_eq := eq_top_iff.2 fun c _ => (adjoin k _).algebraMap_mem c
  pd := fun i => i.elim
  pd_diagonal := fun i => i.elim

private def derivation_structure_reindex {D : Derivation k K K} {α β : Type} [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    (P : derivation_extension_data D α) : derivation_extension_data D β where
  L := P.L
  x b := P.x (e.symm b)
  independent b n f hf := by
    have h_set_eq_singleton : (⋃ j ∈ ({b}ᶜ : Set β), Set.range (P.x (e.symm j))) =
        ⋃ j ∈ ({e.symm b}ᶜ : Set α), Set.range (P.x j) := by
      ext c
      simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_range, exists_prop]
      constructor
      · rintro ⟨j, hj, g, rfl⟩
        exact ⟨e.symm j, fun h => hj (e.symm.injective h), g, rfl⟩
      · rintro ⟨j, hj, g, rfl⟩
        exact ⟨e j, fun h => hj (by rw [← h, Equiv.symm_apply_apply]), g, by simp⟩
    rw [h_set_eq_singleton]
    exact P.independent (e.symm b) n f hf
  adjoin_eq := by
    rw [e.symm.surjective.iUnion_comp (fun j => Set.range (P.x j))]
    exact P.adjoin_eq
  pd b := P.pd (e.symm b)
  pd_diagonal i j f := by
    rw [P.pd_diagonal]
    by_cases h : i = j <;> simp [h]

private theorem derivation_structure_option_extension (hE : joint_extension_property) (hK : transcendental_extension_with_trivial_residues_heights_valuations_kahler k K) (D : Derivation k K K) {α : Type}
    [DecidableEq α] [DecidableEq (Option α)] (P : derivation_extension_data D α) : Nonempty (derivation_extension_data D (Option α)) := by
  obtain ⟨E, lift_to_zmod_p_pow, a_E_j_commute, h_eigenspace_bound, finrank_eigenspace_bound_and_ker_condition, y, -, hadj, h_linear_map_3, homogeneous_poly_deriv_at_zero⟩ := hE k K P.L hK
  choose h_deriv_zero h_deriv_at_zero h_deriv_at_zero_2 using homogeneous_poly_deriv_at_zero
  have hchar : CharZero E := charZero_of_injective_algebraMap (algebraMap P.L E).injective
  let φ := IsScalarTower.toAlgHom k P.L E
  let x : Option α → K →ₐ[k] E := fun o => o.elim y fun j => φ.comp (P.x j)
  let pd : Option α → Derivation k E E := fun o => o.elim (h_deriv_zero 0 D) fun i => h_deriv_zero (P.pd i) 0
  have hind : ∀ i (n : ℕ) (f : Fin n → K), LinearIndependent k f →
      LinearIndependent (adjoin k (⋃ j ∈ ({i}ᶜ : Set (Option α)), Set.range (x j))) (x i ∘ f) := by
    rintro (_ | i) n f hf
    · have hle : adjoin k (⋃ j ∈ ({none}ᶜ : Set (Option α)), Set.range (x j)) ≤ φ.fieldRange := by
        rw [adjoin_le_iff]
        intro c hc
        simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_range] at hc
        obtain ⟨j, hj, g, rfl⟩ := hc
        cases j with
        | none => exact absurd rfl hj
        | some j => exact ⟨P.x j g, rfl⟩
      refine linear_independence_from_range_to_intermediate (fun c hc => ?_) (h_linear_map_3 n f hf)
      obtain ⟨c', rfl⟩ := hle hc
      exact ⟨c', rfl⟩
    · refine linear_independence_transfer_to_intermediate h_linear_map_3 (adjoin k (⋃ j ∈ ({i}ᶜ : Set α), Set.range (P.x j))) _ ?_
        (P.x i ∘ f) (P.independent i n f hf)
      rw [adjoin_le_iff]
      intro c hc
      simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_range] at hc
      obtain ⟨j, hj, g, rfl⟩ := hc
      refine subset_adjoin _ _ ?_
      cases j with
      | none => exact Or.inl ⟨g, rfl⟩
      | some j =>
        refine Or.inr ⟨P.x j g, subset_adjoin _ _ ?_, rfl⟩
        exact Set.mem_biUnion (fun h : j = i => hj (by rw [h])) ⟨g, rfl⟩
  have h_adjoin_eq : adjoin k (⋃ j, Set.range (x j)) = ⊤ := by
    have hL : ∀ c : P.L, algebraMap P.L E c ∈ adjoin k (⋃ j, Set.range (x j)) := by
      have hle : (adjoin k (⋃ j, Set.range (P.x j))).map φ ≤ adjoin k (⋃ j, Set.range (x j)) := by
        rw [adjoin_map, adjoin_le_iff]
        rintro _ ⟨c, hc, rfl⟩
        obtain ⟨j, g, rfl⟩ := Set.mem_iUnion.1 hc
        exact subset_adjoin _ _ (Set.mem_iUnion.2 ⟨some j, g, rfl⟩)
      intro c
      refine hle ?_
      rw [P.adjoin_eq]
      exact ⟨c, trivial, rfl⟩
    have hle : adjoin P.L (Set.range y) ≤
        (adjoin k (⋃ j, Set.range (x j))).toSubfield.toIntermediateField hL := by
      rw [adjoin_le_iff]
      rintro _ ⟨g, rfl⟩
      show y g ∈ adjoin k (⋃ j, Set.range (x j))
      exact subset_adjoin _ _ (Set.mem_iUnion.2 ⟨none, g, rfl⟩)
    rw [hadj] at hle
    exact eq_top_iff.2 fun c _ => hle (mem_top : c ∈ (⊤ : IntermediateField P.L E))
  have hpd : ∀ i j f, pd i (x j f) = if i = j then x i (D f) else 0 := by
    rintro (_ | i) (_ | j) f
    · show h_deriv_zero 0 D (y f) = _
      rw [h_deriv_at_zero_2]
      simp [x]
    · show h_deriv_zero 0 D (φ (P.x j f)) = _
      rw [IsScalarTower.toAlgHom_apply, h_deriv_at_zero]
      simp
    · show h_deriv_zero (P.pd i) 0 (y f) = _
      rw [h_deriv_at_zero_2]
      simp
    · show h_deriv_zero (P.pd i) 0 (φ (P.x j f)) = if some i = some j then φ (P.x i (D f)) else 0
      rw [IsScalarTower.toAlgHom_apply, h_deriv_at_zero, P.pd_diagonal]
      by_cases h : i = j <;> simp [h, φ]
  exact ⟨{ L := E, x := x, independent := hind, adjoin_eq := h_adjoin_eq, pd := pd, pd_diagonal := hpd }⟩

end Power

end implication_to_heights_valuations_kahler_4

open implication_to_heights_valuations_kahler_4 in
theorem field_extension_to_derivation_prolongation : implication_to_heights_valuations_kahler_4 := by
  intro hE k K _ _ _ _ hK D ι _ inst
  have key : ∀ (α : Type) [Fintype α], ∀ _ : DecidableEq α, Nonempty (derivation_extension_data D α) := by
    classical
    refine Fintype.induction_empty_option (P := fun α _ => ∀ _ : DecidableEq α, Nonempty (derivation_extension_data D α)) ?_ ?_ ?_
    · intro α β _ e h _
      exact ⟨derivation_structure_reindex e (h _).some⟩
    · intro _
      exact ⟨derivation_structure_empty_index D⟩
    · intro α _ h _
      exact derivation_structure_option_extension hE hK D (h _).some
  exact key ι inst

end valuation_height_bounds_4.heights_valuations_kahler
