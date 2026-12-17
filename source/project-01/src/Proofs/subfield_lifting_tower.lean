import Proofs.transcendence_basis_transfer_3
import Proofs.bounded_coeff_dependence

set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures.main_existence_and_tower_bounds
open MvPolynomial IntermediateField Set derivation_approximation_framework
open derivation_frame_existence.primcodable_structure (Val scaled_val_at_bound polynomial_data_structure)
variable {k K L ι σ μ : Type} [Field k] [Field K] [Field L] [Algebra k K] [Fintype ι] {b : ℕ} {y : ι → L} {t : L}
theorem sub_2 (φ : K →+* L) (T : IntermediateField k K) {S : Set L} (h : S ⊆ φ '' T) (a : K) (m : φ a ∈ Subfield.closure S) : a ∈ T := by
  obtain ⟨b, hb, e⟩ := (Subfield.closure_le (t := T.toSubfield.map φ)).2 h m
  exact φ.injective e ▸ hb
theorem val (T : Subfield L) (h : ∀ i, y i ∈ T) (v : Val b y t) : t ∈ T := by
  obtain ⟨P, -, rfl⟩ := v
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q a b => rw [map_add]; exact add_mem a b
  | mul_X p j a => rw [map_mul, aeval_X]; exact mul_mem a (h j)
theorem isomorphic_extension_criterion (T : Subfield L) (h : ∀ i, y i ∈ T) (v : scaled_val_at_bound b y t) : t ∈ T := by
  obtain ⟨s, s0, a, b⟩ := v
  rw [← mul_div_cancel_left₀ t s0]
  exact div_mem (val T h b) (val T h a)
theorem adjoin_algebraic_of_algebraically_independent (φ : K →+* L) (h : ∀ i, ∃ c, φ (algebraMap k K c) = y i) {t : K} (v : polynomial_data_structure b y (φ t)) : IsAlgebraic k t := by
  obtain ⟨a, a0, v, e⟩ := v
  choose c hc using fun l => val (φ.comp (algebraMap k K)).fieldRange h (v l)
  obtain rfl : a = fun l => φ (algebraMap k K (c l)) := (funext hc).symm
  refine ⟨∑ l : Fin b, Polynomial.monomial l (c l), fun q => a0 (funext fun l => ?_), φ.injective (by simpa [Polynomial.aeval_monomial] using e)⟩
  simpa [Polynomial.coeff_monomial, Fin.val_inj] using congrArg (·.coeff l) q
theorem eval_map_iff_aeval (φ : K →+* L) {ψ : k →+* L} (h : ∀ c, ψ c = φ (algebraMap k K c)) (x : σ → K) {z : σ → L} (e : ∀ i, z i = φ (x i)) (Q : MvPolynomial σ k) : eval z (map ψ Q) = 0 ↔ aeval x Q = 0 := by
  rw [← _root_.map_eq_zero φ, map_aeval, eval_map, coe_eval₂Hom, show ψ = φ.comp (algebraMap k K) from RingHom.ext h, funext e]
theorem top (x : σ → K) : adjoin k (range fun i => (⟨x i, subset_adjoin k _ ⟨i, rfl⟩⟩ : adjoin k (range x))) = ⊤ := map_injective (adjoin k (range x)).val (by
  rw [adjoin_map, ← range_comp, ← AlgHom.fieldRange_eq_map, fieldRange_val]
  rfl)
theorem tow (κ : σ → ℂ) (e : ℕ → ℂ) (ξ : μ → ℂ) : ∃ (Ω F L : Type) (_ : Field Ω) (_ : Field F) (_ : Field L) (_ : CharZero Ω) (_ : CharZero F) (_ : Algebra Ω F) (_ : Algebra F L) (_ : Algebra Ω L)
    (_ : IsScalarTower Ω F L) (_ : IsAlgClosed F) (φ : L →+* ℂ) (e' : ℕ → Ω) (κ' : σ → F) (index_map_x : μ → L), φ ∘ algebraMap F L ∘ algebraMap Ω F ∘ e' = e ∧ φ ∘ algebraMap F L ∘ κ' = κ ∧ φ ∘ index_map_x = ξ ∧
      adjoin ℚ (range e') = ⊤ ∧ Algebra.IsAlgebraic (adjoin ℚ (range κ' ∪ range (algebraMap Ω F ∘ e'))) F ∧ adjoin F (range index_map_x) = ⊤ := by
  let Q := Subfield.closure (range κ ∪ range e)
  let F := algebraicClosure Q ℂ
  have m : ∀ a ∈ Q, a ∈ F := fun a h => F.algebraMap_mem ⟨a, h⟩
  let j : Subfield.closure (range e) →+* F := (algebraMap Q F).comp (Subfield.inclusion (Subfield.closure_mono subset_union_right))
  let _a := j.toAlgebra
  let _b := ((algebraMap F (adjoin F (range ξ))).comp j).toAlgebra
  refine ⟨Subfield.closure (range e), F, adjoin F (range ξ), inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, j.toAlgebra, inferInstance, _b,
    .of_algebraMap_eq fun _ => rfl, (algebraicClosure.isAlgClosure Q ℂ).isAlgClosed, (adjoin F (range ξ)).val, fun i => ⟨e i, Subfield.subset_closure ⟨i, rfl⟩⟩,
    fun i => ⟨κ i, m _ (Subfield.subset_closure (.inl ⟨i, rfl⟩))⟩, _, rfl, rfl, rfl, top_unique fun a _ => sub_2 (Subfield.subtype _) _ ?_ a a.2, ⟨fun a => ?_⟩, top ξ⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨_, subset_adjoin _ _ ⟨i, rfl⟩, rfl⟩
  · refine IsAlgebraic.ringHom_of_comp_eq ((algebraMap Q F).codRestrict _ fun c => sub_2 (F.val : F →+* ℂ) _ ?_ _ c.2) (RingHom.id F)
      (Algebra.IsAlgebraic.isAlgebraic a) (RingHom.injective _) rfl
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    exacts [⟨_, subset_adjoin _ _ (.inl ⟨i, rfl⟩), rfl⟩, ⟨_, subset_adjoin _ _ (.inr ⟨i, rfl⟩), rfl⟩]
theorem base_iteration_existence_corollary [Fintype σ] [Fintype μ] {ν : Type} (φ : K →+* L) (κ : ι → k) (ξ : μ → K) {η : σ → L} {f : ν → L} (h : ∀ o, scaled_val_at_bound b (Sum.elim (φ ∘ algebraMap k K ∘ κ) (φ ∘ ξ)) (η o))
    (h' : ∀ o, scaled_val_at_bound b (Sum.elim (φ ∘ algebraMap k K ∘ κ) η) (f o)) : ∃ (W : IntermediateField k K) (χ : W →+* L) (η' : σ → W) (f' : ν → W), χ ∘ η' = η ∧ χ ∘ f' = f ∧ adjoin k (range η') = ⊤ ∧
      χ = φ.comp (algebraMap W K) := by
  choose x hx using fun o => isomorphic_extension_criterion φ.fieldRange (Sum.forall.2 ⟨fun i => ⟨_, rfl⟩, fun i => ⟨_, rfl⟩⟩) (h o)
  obtain rfl : η = φ ∘ x := (funext hx).symm
  choose g hg using fun o => isomorphic_extension_criterion (φ.comp (algebraMap (adjoin k (range x)) K)).fieldRange (Sum.forall.2 ⟨fun i => ⟨algebraMap k _ (κ i), rfl⟩, fun i => ⟨⟨x i, subset_adjoin k _ ⟨i, rfl⟩⟩, rfl⟩⟩) (h' o)
  exact ⟨_, _, _, g, rfl, funext hg, top x, rfl⟩
theorem gt_transcendence_basis_from_algebraic_independence [CharZero k] [Fintype σ] (main_result_6_2 : dense_implies_nonempty_extension) (sigma_tendsto_at_top : omitted_set_continuity) {r m : ℕ} {η : σ ⊕ Fin r → K} (prod_type_decidable : adjoin k (range η) = ⊤) (a : ∀ o, IsAlgebraic (adjoin k (range (η ∘ .inr))) (η o))
    {f : Option (Fin r) → K} (pair_zero_eq_eq : f none ≠ 0) (ind : AlgebraicIndependent k fun i => f (some i) / f none) (m0 : 0 < m)
    (gt_implies_trivial_gt : field_extension_finitely_generated k K → ∀ D, tangent_space_structure (k := k) (η ∘ .inr) D → ∀ o, full_data_transcendence_bounded_freeness D m (fun _ => 1) (f o)) : GT.transcendence_basis_derivation_property k K := by
  have fg : field_extension_finitely_generated k K := by rw [field_extension_finitely_generated, ← prod_type_decidable]; exact fg_adjoin_of_finite (finite_range η)
  have a' : Algebra.IsAlgebraic (adjoin k (range (η ∘ .inr))) K := ⟨fun x => mem_algebraicClosure_iff.1
    ((prod_type_decidable.ge.trans (adjoin_le_iff.2 (range_subset_iff.2 fun o => mem_algebraicClosure_iff.2 (a o)) : _ ≤ (algebraicClosure (adjoin k (range (η ∘ .inr))) K).restrictScalars k)) trivial)⟩
  have := isAlgebraic_adjoin_iff_top.1 a'
  have tb := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k (η ∘ .inr) ind.cardinalMk_le_trdeg
  obtain ⟨D, G_composition, -⟩ := (main_result_6_2 k K fg _ _ tb).1
  refine (sigma_tendsto_at_top k K fg _ _ D G_composition _ fun i => f (some i) / f none).2 (ind.isTranscendenceBasis_of_trdeg_le_of_finite tb.cardinalMk_eq_trdeg.ge).isAlgebraic_field m m0 _ pair_zero_eq_eq fun O o => ?_
  obtain ⟨β, m, h_beta_4, e⟩ := height_attained (fun i => f (some i) / f none) O
  obtain ⟨i, hi⟩ : ∃ i, f none = β⁻¹ * f i := by
    obtain rfl | ⟨i, rfl⟩ := m
    · exact ⟨none, by simp⟩
    · exact ⟨some i, by rw [inv_div, div_mul_cancel₀ _ (div_ne_zero_iff.1 h_beta_4).1]⟩
  have := (gt_implies_trivial_gt fg D G_composition i O o).smul (g' := β⁻¹) le_rfl
  rwa [← hi, mul_one, map_inv₀, e] at this
end transcendence_main_conjectures.main_existence_and_tower_bounds
