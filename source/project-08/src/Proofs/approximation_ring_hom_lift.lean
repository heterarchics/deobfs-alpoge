module
public import Proofs.algebraic_independence_bounding

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.size_bound_class
open MvPolynomial

private theorem integral_condition_ring_hom_map {A B τ : Type} [CommRing A] [CommRing B] (f : A →+* B) {g : ℕ} {y : τ → A} {x : A}
    (h : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g (f ∘ y) (f x) := by
  obtain ⟨H, hH, hb, he⟩ := h
  refine ⟨H, hH, hb, ?_⟩
  have h_sum_elim_eq : (fun o : Option τ => o.elim (f x) (f ∘ y)) = fun o => f.toIntAlgHom (o.elim x y) := by
    funext o; cases o <;> rfl
  rw [h_sum_elim_eq, ← comp_aeval_apply, he, map_zero]

private theorem approximation_reflected_by_injective_hom {A B τ : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : Function.Injective f) {g : ℕ} {y : τ → A} {x : A} (h : bounded_dependence_with_constant g (f ∘ y) (f x)) : bounded_dependence_with_constant g y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  refine ⟨H, hH, hb, hf ?_⟩
  have h_sum_elim_eq : (fun o : Option τ => o.elim (f x) (f ∘ y)) = fun o => f.toIntAlgHom (o.elim x y) := by
    funext o; cases o <;> rfl
  rw [h_sum_elim_eq, ← comp_aeval_apply] at he
  rw [map_zero]
  exact he

private theorem approximation_monotone_in_degree_approximation_ring_operations {A τ : Type} [CommRing A] {g g' : ℕ} (hg : g ≤ g') {y : τ → A} {x : A}
    (h : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, ⟨hb.1.trans hg, hb.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, he⟩

private theorem lift_is_pointwise_bounded {G G' : ℕ → ℕ} (h : Lift G G') (b : ℕ) : G b ≤ G' b := by
  have hinf : ∀ c, c ≤ G c := fun c =>
    (Nat.lt_pow_self (by omega : 1 < c + 2) |>.le.trans' (by omega)).trans
      ((Nat.pow_le_pow_right (by omega) (by omega : c + 2 ≤ c + 2)).trans (h.1.2 c))
  have is_match_at : ∀ n c, c ≤ G^[n] c := by
    intro n
    induction n with
    | zero => intro c; rfl
    | succ n ih => intro c; rw [Function.iterate_succ_apply']; exact (ih c).trans (hinf _)
  calc G b ≤ G^[98] (G b) := is_match_at 98 (G b)
    _ = G^[99] b := (Function.iterate_succ_apply G 98 b).symm
    _ ≤ G' b := h.2 b

private theorem approximation_implies_integral_bounded_complexity_framework (E : alg_indep_data_algebraic_independence_bounding) (L : IntermediateField ℚ E.K) (hyL : ∀ i, E.y i ∈ L) {g : ℕ}
    {x : E.K} (h : bounded_dependence_with_constant g E.y x) : IsIntegral L x := by
  obtain ⟨H, hH, -, he⟩ := h
  have not_indep_x : ¬ AlgebraicIndependent ℚ (fun o : Option E.τ => o.elim x E.y) := by
    intro hind
    have is_unit_preserved_under_ring_map : MvPolynomial.map (Int.castRingHom ℚ) H ≠ 0 := by
      intro h0
      apply hH
      exact MvPolynomial.map_injective _ (RingHom.injective_int (Int.castRingHom ℚ)) (by rw [h0, map_zero])
    apply is_unit_preserved_under_ring_map
    apply hind.eq_zero_of_aeval_eq_zero
    rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl, MvPolynomial.aeval_map_algebraMap]
    exact he
  have halg : IsAlgebraic (Algebra.adjoin ℚ (Set.range E.y)) x := by
    by_contra hx
    exact not_indep_x (AlgebraicIndependent.option_iff.2 ⟨E.indep, hx⟩)
  have hle : Algebra.adjoin ℚ (Set.range E.y) ≤ L.toSubalgebra :=
    Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact hyL i)
  exact (IsAlgebraic.tower_top_of_subalgebra_le hle halg).isIntegral

private theorem linear_independence_deduction {F K Ω κ : Type} [Field F] [Field K] [Field Ω] [Algebra F K] [Algebra F Ω]
    [IsAlgClosed Ω] [FiniteDimensional F K] [Algebra.IsSeparable F K] [Fintype κ] (w : κ → K)
    (hw : LinearIndependent F w) (u : κ → Ω) (h : ∀ σ : K →ₐ[F] Ω, ∑ k, σ (w k) * u k = 0) : u = 0 := by
  classical
  let B := Module.Basis.sumExtend hw
  have : Finite (κ ⊕ Module.Basis.sumExtendIndex hw) := Module.Finite.finite_basis B
  have : Finite (Module.Basis.sumExtendIndex hw) := Finite.of_injective (Sum.inr : _ → κ ⊕ _) Sum.inr_injective
  have : Fintype (Module.Basis.sumExtendIndex hw) := Fintype.ofFinite _
  have hB : ∀ k, B (Sum.inl k) = w k := by
    intro k
    simp only [B, Module.Basis.sumExtend, Module.Basis.reindex_apply, Module.Basis.coe_extend]
    rfl
  have hcard : Fintype.card (κ ⊕ Module.Basis.sumExtendIndex hw) = Fintype.card (K →ₐ[F] Ω) := by
    rw [AlgHom.card, Module.finrank_eq_card_basis B]
  let e := Fintype.equivOfCardEq hcard
  have det_bound_divisibility : (Algebra.embeddingsMatrixReindex F Ω B e).det ≠ 0 := by
    intro h0
    apply Algebra.discr_not_zero_of_basis F B
    apply (algebraMap F Ω).injective
    rw [Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two F Ω (b := B) e, h0]
    simp
  let U : κ ⊕ Module.Basis.sumExtendIndex hw → Ω := Sum.elim u 0
  have hU : Matrix.vecMul U (Algebra.embeddingsMatrixReindex F Ω B e) = 0 := by
    funext j
    simp only [Matrix.vecMul, dotProduct, Algebra.embeddingsMatrixReindex, Algebra.embeddingsMatrix,
      Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, Equiv.refl_symm, Equiv.refl_apply,
      Equiv.symm_symm, Fintype.sum_sum_type, U, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, hB]
    simpa [mul_comm] using h (e j)
  have h_bound_31 : U = 0 := by
    by_contra kernel_nonzero
    exact det_bound_divisibility (Matrix.exists_vecMul_eq_zero_iff.1 ⟨U, kernel_nonzero, hU⟩)
  funext k
  exact congrFun h_bound_31 (Sum.inl k)

theorem lift_preserves_span_membership_decomposition : lift_preserves_prop_g_bounded_complexity_framework := by
  intro G G' hGG' h_extra_21 cramer_rule_det E g L ι _ z x hyL hz hx hxs
  classical
  obtain ⟨b, hbz, h_deformation, hli⟩ := exists_linearIndependent L (Set.range z)
  let index : b → ι := fun v => (hbz v.2).choose
  have h_third : ∀ v, z (index v) = v := fun v => (hbz v.2).choose_spec
  have index_injective : Function.Injective index := fun v v' h => Subtype.ext (by rw [← h_third v, ← h_third v', h])
  have : Finite b := Finite.of_injective index index_injective
  have : Fintype b := Fintype.ofFinite _
  have hcard : Fintype.card b ≤ g := (Fintype.card_le_of_injective index index_injective).trans hz.2.1
  have hxb : x ∈ Submodule.span L (Set.range (Subtype.val : b → E.K)) := by
    rw [Subtype.range_coe, h_deformation]
    exact hxs
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun L).1 hxb
  let K1 : IntermediateField L E.K := IntermediateField.adjoin L (b : Set E.K)
  have hint : ∀ v ∈ (b : Set E.K), IsIntegral L v := by
    intro v boolean_component_weight
    have := hz.2.2 (index ⟨v, boolean_component_weight⟩)
    rw [h_third] at this
    exact approximation_implies_integral_bounded_complexity_framework E L hyL this
  have : FiniteDimensional L K1 := IntermediateField.finiteDimensional_adjoin hint
  let w : b → K1 := fun v => ⟨v, IntermediateField.subset_adjoin L _ v.2⟩
  have hw : LinearIndependent L w := LinearIndependent.of_comp K1.val.toLinearMap hli
  have hxK : x ∈ K1 := by
    rw [← hd]
    exact K1.sum_mem fun v _ => K1.smul_mem (IntermediateField.subset_adjoin L _ v.2)
  let x1 : K1 := ⟨x, hxK⟩
  have hx1 : x1 = ∑ v, d v • w v := Subtype.ext (by simp [x1, w, hd])
  let Ω := AlgebraicClosure E.K
  let E' : alg_indep_data_algebraic_independence_bounding :=
    { K := Ω, τ := E.τ, y := algebraMap E.K Ω ∘ E.y,
      indep := E.indep.map' (f := (algebraMap E.K Ω).toRatAlgHom) (algebraMap E.K Ω).injective }
  have pred_trace : ∀ a : K1, bounded_dependence_with_constant g E.y (a : E.K) → ∀ σ : K1 →ₐ[L] Ω, bounded_dependence_with_constant g E'.y (σ a) := by
    intro a ha σ
    let parameter_y_at_least_one : E.τ → K1 := fun i => algebraMap L K1 ⟨E.y i, hyL i⟩
    have h1 : bounded_dependence_with_constant g parameter_y_at_least_one a := approximation_reflected_by_injective_hom (K1.val : K1 →+* E.K) Subtype.val_injective ha
    have h2 := integral_condition_ring_hom_map (σ : K1 →+* Ω) h1
    have hy : (σ : K1 →+* Ω) ∘ parameter_y_at_least_one = E'.y := by
      funext i
      simp only [Function.comp_apply, RingHom.coe_coe, parameter_y_at_least_one, AlgHom.commutes, E']
      exact IsScalarTower.algebraMap_apply L E.K Ω _
    rw [hy] at h2
    exact h2
  have h_witness_34 : ∀ v, bounded_dependence_with_constant g E.y ((w v : K1) : E.K) := fun v => by
    show bounded_dependence_with_constant g E.y (v : E.K)
    rw [← h_third v]
    exact hz.2.2 _
  have h_val_ge_one : ∀ σ : K1 →ₐ[L] Ω, σ x1 = ∑ v, σ (w v) * algebraMap L Ω (d v) := by
    intro σ
    rw [hx1, map_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, mul_comm]
  obtain ⟨c, hc, hcs⟩ := cramer_rule_det E' g ⊤ (K1 →ₐ[L] Ω) b (fun σ v => σ (w v)) (fun σ => σ x1) hcard
    (fun σ => ⟨⟨IntermediateField.mem_top, pred_trace x1 hx σ⟩,
      fun v => ⟨IntermediateField.mem_top, pred_trace (w v) (h_witness_34 v) σ⟩⟩)
    ⟨fun v => algebraMap L Ω (d v), fun σ => (h_val_ge_one σ).symm⟩
  have nu_sum_eq_m : ∀ v, c v = algebraMap L Ω (d v) := by
    have h0 := linear_independence_deduction w hw (fun v => c v - algebraMap L Ω (d v)) (fun σ => by
      simp only [mul_sub, Finset.sum_sub_distrib, hcs σ, h_val_ge_one σ, sub_self])
    intro v
    exact sub_eq_zero.1 (congrFun h0 v)
  have h_bdd_dependence : ∀ v, bounded_dependence_with_constant (G g) E.y (d v : E.K) := by
    intro v
    apply approximation_reflected_by_injective_hom (algebraMap E.K Ω) (algebraMap E.K Ω).injective
    have := (hc v).2
    rw [nu_sum_eq_m v, IsScalarTower.algebraMap_apply L E.K Ω] at this
    exact this
  have h_bounded_dep_10 : bounded_dependence_with_constant (G g) E.y (0 : E.K) := by
    have := (h_extra_21 E g x x hx hx).2.2.2.2.2 0 (by simp)
    simpa using this
  refine ⟨Function.extend index (fun v => (d v : E.K)) 0, fun j => ?_, ?_⟩
  · by_cases hj : ∃ v, index v = j
    · obtain ⟨v, rfl⟩ := hj
      rw [index_injective.extend_apply]
      exact ⟨(d v).2, approximation_monotone_in_degree_approximation_ring_operations (lift_is_pointwise_bounded hGG' g) (h_bdd_dependence v)⟩
    · rw [Function.extend_apply' _ _ _ hj]
      exact ⟨L.zero_mem, approximation_monotone_in_degree_approximation_ring_operations (lift_is_pointwise_bounded hGG' g) h_bounded_dep_10⟩
  · rw [← hd]
    refine Fintype.sum_of_injective index index_injective _ _ (fun j hj => ?_) (fun v => ?_)
    · rw [Function.extend_apply' _ _ _ (by simpa using hj)]
      simp
    · rw [index_injective.extend_apply, h_third v]
      rfl

end bounded_height_framework.V.algebraic_independence_bounding.size_bound_class
