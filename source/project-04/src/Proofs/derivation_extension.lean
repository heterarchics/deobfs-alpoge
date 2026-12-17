import Proofs.derivations_tau_algebraicity
import Proofs.transcendence_basis_valuation_2
import Proofs.transcendence_basis_transfer_3
import Proofs.dual_derivations_transcendence_3
set_option autoImplicit false

noncomputable section
namespace derivation_approximation_framework.valuation_transcendence_basis.A
open IntermediateField Set Filter reduction_valuation_roth transcendence_bounded_freeness.dual_pair_separation.J
variable {k W F L : Type} [Field k] [Field W] [Field F] [Field L] [Algebra k W]

variable (k W) in
theorem ultrafilter_primes_congruent_one (G : Type) (𝒰 : Ultrafilter G) : ∃ (F E : Type) (_ : Field F) (_ : Field E) (a : (G → k) →+* F) (b : (G → W) →+* E) (f : F →+* E), Function.Surjective a ∧
    (∀ x, f (a x) = b (algebraMap k W ∘ x)) ∧ ∀ x, b x = 0 ↔ ∀ᶠ σ in (𝒰 : Filter G), x σ = 0 :=
  ⟨Germ (𝒰 : Filter G) k, Germ (𝒰 : Filter G) W, inferInstance, inferInstance, Germ.coeRingHom _, Germ.coeRingHom _,
    { toFun := Germ.map (algebraMap k W)
      map_one' := congrArg Germ.ofFun (funext fun _ => map_one _)
      map_zero' := congrArg Germ.ofFun (funext fun _ => map_zero _)
      map_mul' := fun x y => Germ.inductionOn₂ x y fun _ _ => congrArg Germ.ofFun (funext fun _ => map_mul _ _ _)
      map_add' := fun x y => Germ.inductionOn₂ x y fun _ _ => congrArg Germ.ofFun (funext fun _ => map_add _ _ _) },
    Quotient.mk''_surjective, fun _ => rfl, fun _ => Germ.coe_eq⟩
theorem property_transfer_to_module (c : IsAlgClosed k) : algebraic_elements_in_bottom k W := fun _ a => (eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k W)).le (mem_algebraicClosure_iff.2 a)
theorem quotient_set_of_family {ι : Type} (T : IntermediateField k W) {φ : ι → W} {o : ι} (n : φ o ≠ 0) (h : ∀ i, φ i / φ o ∈ T) {g g' : W} (m : g ∈ Submodule.span k (range φ))
    (m' : g' ∈ Submodule.span k (range φ)) : g / g' ∈ T := by
  have le : Submodule.span k (range φ) ≤ T.toSubalgebra.toSubmodule.comap (LinearMap.mulRight k (φ o)⁻¹) :=
    Submodule.span_le.2 (range_subset_iff.2 fun i => show φ i * (φ o)⁻¹ ∈ T from div_eq_mul_inv (φ i) _ ▸ h i)
  rw [← mul_div_mul_right g g' (inv_ne_zero n)]
  exact T.div_mem (le m) (le m')
theorem finite_linear_comb_in_span {ι : Type} [Fintype ι] (a : ι → k) (φ : ι → W) : ∑ l, a l • φ l ∈ Submodule.span k (range φ) :=
  Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
variable [CharZero k] [Algebra k L]
theorem decode_integer_from_nat {τ : Type} (f : W →ₐ[k] L) {u : τ → W} (b : IsTranscendenceBasis k u) (δ : Derivation k L L) (d : Derivation k W W) (h : ∀ i, δ (f (u i)) = f (d (u i))) (a : W) :
    δ (f a) = f (d a) := by
  let _ := f.toRingHom.toAlgebra
  have : IsScalarTower k W L := .of_algebraMap_eq fun c => (f.commutes c).symm
  have := derivation_approximation_framework.valuation_bound_transcendence_basis_replacement.adjoin_separable b
  exact sub_eq_zero.1 (derivation_vanishes_on_separable_extension (δ.compAlgebraMap W - (Algebra.linearMap W L).compDer d) (range u) (forall_mem_range.2 fun i => sub_eq_zero.2 (h i)) a)
theorem base_tag_true {σ : Type} [Fintype σ] [DecidableEq σ] {z : σ → W} {D : σ → Derivation k W W} (teichmuller_rep_eval : tangent_space_structure z D) (m : ℕ) (s : W ≃ₐ[k] W) :
    ∃ c ≠ 0, ∀ g, full_diophantine_data D m (fun _ => 1) g → full_diophantine_data D m (fun _ => 1) (c * s g) := by
  have := teichmuller_rep_eval.adjoin_separable
  refine ⟨wronskian_det_derivation_valuation_bounds_6 D (s ∘ z) ^ m, pow_ne_zero _ (derivation_approximation_framework.valuation_bound_transcendence_basis_replacement.nonsingular_implies_nonzero_entry (s.isTranscendenceBasis teichmuller_rep_eval.tb) teichmuller_rep_eval.dual), fun g h O o => ?_⟩
  have := o.1
  let e := RingEquiv.ofBijective (((s : W →+* W).comp (O.comap (s : W →+* W)).subtype).codRestrict O fun a => a.2)
    ⟨fun a b h => Subtype.ext (s.injective (congrArg Subtype.val h)), fun a => ⟨⟨s.symm a, show s (s.symm a) ∈ O from (s.apply_symm_apply a).symm ▸ a.2⟩,
      Subtype.ext (s.apply_symm_apply a)⟩⟩
  obtain ⟨u, p, q⟩ := h (O.comap (s : W →+* W)) ⟨IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e.symm,
    fun c => show s _ ∈ O from (s.commutes c).symm ▸ o.2 c⟩
  have v : (O.valuation.comap (s : W →+* W)).IsEquiv (O.comap (s : W →+* W)).valuation := Valuation.isEquiv_iff_val_le_one.2 fun {_} =>
    (O.valuation_le_one_iff _).trans ((O.comap (s : W →+* W)).valuation_le_one_iff _).symm
  rw [one_mul, ← map_pow] at q
  replace q : O.valuation (s g) ≤ O.valuation (s (wronskian_det_derivation_valuation_bounds_6 D u ^ m)) := (v _ _).2 q
  refine ⟨s ∘ u, p, ?_⟩
  rw [one_mul, show wronskian_det_derivation_valuation_bounds_6 D (s ∘ u) = wronskian_det_derivation_valuation_bounds_6 D (s ∘ z) * s (wronskian_det_derivation_valuation_bounds_6 D u) from wronskian_jacobian_factorization teichmuller_rep_eval.dual (s : W →ₐ[k] W) D u, ← map_pow, mul_pow, ← map_pow s, map_mul, map_mul]
  exact mul_le_mul' le_rfl q
variable [Algebra k F] [Algebra F L] [IsScalarTower k F L]
theorem ext {τ σ : Type} {t : τ → F} (monomial_eval_polynomial_representation_degree : IsTranscendenceBasis k t) {z : σ → W} (fin2_to_int_embedding : IsTranscendenceBasis k z) (j : W →ₐ[k] L) (b : IsTranscendenceBasis F (j ∘ z))
    [DecidableEq τ] (d : Derivation k F F) (a : τ) (du : ∀ i, d (t i) = if a = i then 1 else 0) :
    ∃ δ : Derivation k L L, (∀ c, δ (algebraMap F L c) = algebraMap F L (d c)) ∧ ∀ w, δ (j w) = 0 := by
  classical
  obtain ⟨D, h⟩ := derivation_approximation_framework.valuation_bound_transcendence_basis_replacement.existence_of_dual_derivations_valuation_bound_transcendence_basis_replacement (transcendence_basis_glue monomial_eval_polynomial_representation_degree b)
  exact ⟨D (.inl a), decode_integer_from_nat (IsScalarTower.toAlgHom k F L) monomial_eval_polynomial_representation_degree _ d fun i => (h _ (.inl i)).trans (by rw [du]; split_ifs <;> simp_all),
    fun w => (decode_integer_from_nat j fin2_to_int_embedding _ 0 (fun i => (h _ (.inr i)).trans (by simp)) w).trans (by simp)⟩
theorem combined_construction (sub : derivation_approximation_framework.height_transfer_through_algebraic_map_derivation_approximation_framework) (to_function : derivation_approximation_framework.height_property_existence_and_transfer_derivation_approximation_framework) (vec : derivation_approximation_framework.derivation_matrix_scalar) (cl : IsAlgClosed k) (gt : GT.transcendence_basis_derivation_property k W) (j₀ j₁ : W →ₐ[k] L) (fr : independent_pair_structure F j₀) {r : ℕ} {ψ : Fin r → W} (o : Fin r)
    (top : adjoin k {a | ∃ i i', a = ψ i / ψ i'} = ⊤) (li : LinearIndependent F (j₁ ∘ ψ)) (A : Matrix (Fin r) (Fin r) F) {c : L} (c0 : c ≠ 0)
    (e : ∀ i, c * j₁ (ψ i) = ∑ l, A i l • j₀ (ψ l)) (i i' : Fin r) : j₁ (ψ i / ψ i') ∈ range j₀ := by
  classical
  have := char_zero_extension k F
  have mul : ∀ v : Fin r → F, ∑ i, v i • (c * j₁ (ψ i)) = ∑ l, Matrix.vecMul v A l • j₀ (ψ l) := fun v => by
    simp only [e, Finset.smul_sum, smul_smul, Matrix.vecMul, dotProduct, Finset.sum_smul]
    exact Finset.sum_comm
  have int_matrix_to_complex_matrix : ∀ v : Fin r → F, ∑ i, v i • (c * j₁ (ψ i)) = c * ∑ i, v i • (j₁ ∘ ψ) i := fun v => by simp only [Finset.mul_sum, mul_smul_comm, Function.comp_apply]
  have dt : IsUnit A.det := Ne.isUnit fun z => (Matrix.exists_vecMul_eq_zero_iff.2 z).elim fun v h => h.1 (funext (Fintype.linearIndependent_iff.1 li v
    ((mul_eq_zero.1 ((int_matrix_to_complex_matrix v).symm.trans ((mul v).trans (by simp [h.2])))).resolve_left c0)))
  have inv : ∀ v : Fin r → F, ∑ l, v l • j₀ (ψ l) = c * ∑ i, Matrix.vecMul v A⁻¹ i • (j₁ ∘ ψ) i := fun v => by
    rw [← int_matrix_to_complex_matrix, mul, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul A dt, Matrix.vecMul_one]
  have t₁ : adjoin F {a | ∃ i i', a = (j₁ ∘ ψ) i / (j₁ ∘ ψ) i'} = ⊤ := top_le_iff.1 (fr.1.ge.trans (adjoin_le_iff.2 (range_subset_iff.2 fun w =>
    const_mul_mem_succ (j₀ : W →+* L) _ (fun a => by
      rw [RingHom.coe_coe, j₀.commutes, IsScalarTower.algebraMap_apply k F L]
      exact IntermediateField.algebraMap_mem _ _) (by
      rintro _ ⟨p, q, rfl⟩
      have s := fun p => inv (Pi.single p 1)
      simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at s
      rw [map_div₀, RingHom.coe_coe, s, s, mul_div_mul_left _ _ c0]
      refine quotient_set_of_family _ (li.ne_zero o) (fun i => subset_adjoin _ _ ?_) (finite_linear_comb_in_span _ _) (finite_linear_comb_in_span _ _)
      exact ⟨i, o, rfl⟩) w (top.ge trivial))))
  have t₂ : adjoin F (range j₁) = ⊤ := top_le_iff.1 (t₁.ge.trans (adjoin.mono _ _ _ fun _ ⟨p, q, h⟩ => ⟨ψ p / ψ q, (map_div₀ j₁ _ _).trans h.symm⟩))
  obtain ⟨σ, _, z, fin2_to_int_embedding⟩ := derivation_approximation_framework.nonvanishing_rank_stop.transcendence_basis_exists_field_embedding_algebraic_transfer gt.1
  have tb := fun (j : W →ₐ[k] L) (h : adjoin F (range j) = ⊤) => (derivation_approximation_framework.nonvanishing_rank_stop.algebraic_independent_composed_transcendence j fin2_to_int_embedding h fr.2).isTranscendenceBasis_iff_isAlgebraic.2 (derivation_approximation_framework.nonvanishing_rank_stop.algebraic_identity_TEPQ j fin2_to_int_embedding h)
  have g : GT.transcendence_basis_derivation_property F L := sub k F L W j₀ gt ((congrArg IntermediateField.FG t₁).mp <| fg_adjoin_of_finite ((finite_range fun p : Fin r × Fin r => (j₁ ∘ ψ) p.1 / (j₁ ∘ ψ) p.2).subset
    fun _ ⟨p, q, h⟩ => ⟨(p, q), h.symm⟩)) ⟨fun x => isAlgebraic_algebraMap (⟨x, fr.1.ge trivial⟩ : adjoin F (range j₀))⟩
  have al : ∀ p q p' q', IsAlgebraic k (A p q / A p' q') := fun p q p' q' => by_contra fun n => by
    obtain ⟨t, m, monomial_eval_polynomial_representation_degree⟩ := exists_isTranscendenceBasis_superset (R := k) (s := {A p q / A p' q'})
      ((algebraicIndependent_singleton_iff (⟨_, rfl⟩ : ({A p q / A p' q'} : Set F))).2 n)
    obtain ⟨D, du⟩ := derivation_approximation_framework.valuation_bound_transcendence_basis_replacement.existence_of_dual_derivations_valuation_bound_transcendence_basis_replacement monomial_eval_polynomial_representation_degree
    obtain ⟨d, hd⟩ : ∃ d, d = D ⟨_, m rfl⟩ := ⟨_, rfl⟩
    obtain ⟨δ₀, a₀, b₀⟩ := ext monomial_eval_polynomial_representation_degree fin2_to_int_embedding j₀ (tb j₀ fr.1) d _ (hd ▸ du _)
    obtain ⟨δ₁, a₁, b₁⟩ := ext monomial_eval_polynomial_representation_degree fin2_to_int_embedding j₁ (tb j₁ t₂) d _ (hd ▸ du _)
    let η : Derivation F L L := .mk' ⟨⟨(δ₀ - δ₁ : Derivation k L L), map_add _⟩, fun a x => show (δ₀ - δ₁) (a • x) = a • (δ₀ - δ₁) x by
      rw [Algebra.smul_def, Derivation.leibniz, Derivation.sub_apply (algebraMap F L a), a₀, a₁, sub_self, smul_zero, add_zero, algebraMap_smul]⟩ (δ₀ - δ₁).leibniz
    obtain ⟨β, h⟩ := vec F L r _ (A.map d * A⁻¹) (-δ₀ c / c) η g (to_function.1 k F L W j₀ gt.1 (property_transfer_to_module cl) fr).1 li t₁ fun i => by
      have s := congrArg δ₀ (e i)
      simp only [map_sum, Algebra.smul_def, Derivation.leibniz, a₀, b₀, mul_zero, zero_add, Algebra.algebraMap_self, RingHom.id_apply, mul_comm (j₀ _)] at s
      simp only [← Algebra.smul_def] at s
      rw [inv] at s
      refine mul_left_cancel₀ c0 ((congrArg (c * ·) (show δ₀ (j₁ (ψ i)) - δ₁ (j₁ (ψ i)) = δ₀ (j₁ (ψ i)) by rw [b₁, sub_zero])).trans ?_)
      rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ c0, neg_mul, mul_comm (δ₀ c), ← sub_eq_add_neg, eq_sub_iff_add_eq]
      exact s
    have dA : ∀ p q, d (A p q) = β * A p q := fun p q => by
      have : A.map d = Matrix.diagonal (fun _ => β) * A := by rw [← Matrix.nonsing_inv_mul_cancel_right A (A.map d) dt, h, Matrix.scalar_apply]
      exact (congrFun₂ this p q).trans (Matrix.diagonal_mul _ _ _ _)
    have : d (A p q / A p' q') = 1 := by
      rw [hd]
      exact (du ⟨_, m rfl⟩ ⟨_, m rfl⟩).trans (by simp)
    rw [d.leibniz_div, dA, dA, smul_eq_mul, smul_eq_mul, smul_eq_mul] at this
    exact zero_ne_one (Eq.trans (by ring) this)
  obtain ⟨q, q0⟩ : ∃ q, A o q ≠ 0 := not_forall.1 fun h => mul_ne_zero c0 (li.ne_zero o) ((e o).trans (by simp [h]))
  choose a ha using fun p l => property_transfer_to_module cl _ (al p l o q)
  have s : ∀ p, c * j₁ (ψ p) = algebraMap F L (A o q) * j₀ (∑ l, a p l • ψ l) := fun p => by
    rw [e, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, ← algebraMap_smul F (a p l), ← Algebra.smul_def, smul_smul, show algebraMap k F (a p l) = _ from ha p l, mul_div_cancel₀ _ q0]
  exact ⟨(∑ l, a i l • ψ l) / ∑ l, a i' l • ψ l, by rw [map_div₀, map_div₀, ← mul_div_mul_left (j₁ _) _ c0, s, s, mul_div_mul_left _ _ ((map_ne_zero _).2 q0)]⟩
omit [CharZero k] [Algebra k F] [IsScalarTower k F L] in
theorem algebraic_independence_preserved_derivation_extension_lemmas {σ : Type} (j : W →ₐ[k] L) (h : ∀ v : (σ →₀ ℕ) → W, LinearIndependent k v → LinearIndependent F (j ∘ v)) {z : σ → W} (i : AlgebraicIndependent k z) :
    AlgebraicIndependent F (j ∘ z) := algebraicIndependent_iff.2 fun P e => MvPolynomial.ext _ _ fun α => by_contra fun n => n
  (linearIndependent_iff'.1 (h _ ((MvPolynomial.basisMonomials σ k).linearIndependent.map' (MvPolynomial.aeval z).toLinearMap (LinearMap.ker_eq_bot.2 i))) P.support P.coeff
    (by
      rw [← e, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
      exact Finset.sum_congr rfl fun β _ => by simp [MvPolynomial.aeval_monomial, Algebra.smul_def, Finsupp.prod]) α (MvPolynomial.mem_support_iff.2 n))
theorem ratio_preimage_under_embedding (sub : derivation_approximation_framework.height_transfer_through_algebraic_map_derivation_approximation_framework) (to_function : derivation_approximation_framework.height_property_existence_and_transfer_derivation_approximation_framework) (vec : derivation_approximation_framework.derivation_matrix_scalar) (cl : IsAlgClosed k) (gt : GT.transcendence_basis_derivation_property k W) (J₀ J₁ : W →ₐ[k] L) {σ : Type} {z : σ → W} (fin2_to_int_embedding : IsTranscendenceBasis k z)
    (l₀ : ∀ v : (σ →₀ ℕ) → W, LinearIndependent k v → LinearIndependent F (J₀ ∘ v)) {r : ℕ} {ψ : Fin r → W} (o : Fin r) (top : adjoin k {a | ∃ i i', a = ψ i / ψ i'} = ⊤)
    (li : LinearIndependent F (J₁ ∘ ψ)) (A : Matrix (Fin r) (Fin r) F) {c : L} (c0 : c ≠ 0) (e : ∀ i, c * J₁ (ψ i) = ∑ l, A i l • J₀ (ψ l)) (i i' : Fin r) :
    ∃ w, J₀ w = J₁ (ψ i / ψ i') := by
  let T := adjoin F (range J₀)
  have m₀ : ∀ w, J₀ w ∈ T := fun w => subset_adjoin _ _ ⟨w, rfl⟩
  have ms : ∀ i, c * J₁ (ψ i) ∈ T := fun i => by
    rw [e]
    exact sum_mem fun l _ => T.smul_mem (m₀ _)
  have m₁ : ∀ w, J₁ w ∈ T := fun w => const_mul_mem_succ (J₁ : W →+* L) T (fun x => by
    rw [RingHom.coe_coe, J₁.commutes, IsScalarTower.algebraMap_apply k F L]
    exact T.algebraMap_mem _) (by
    rintro _ ⟨p, q, rfl⟩
    rw [map_div₀, ← mul_div_mul_left _ _ c0]
    exact T.div_mem (ms p) (ms q)) w (top.ge trivial)
  let j₀ : W →ₐ[k] T := { (J₀ : W →+* L).codRestrict T m₀ with commutes' := fun x => Subtype.ext (J₀.commutes x) }
  let j₁ : W →ₐ[k] T := { (J₁ : W →+* L).codRestrict T m₁ with commutes' := fun x => Subtype.ext (J₁.commutes x) }
  have t₀ : adjoin F (range j₀) = ⊤ := lift_injective T (by rw [lift_adjoin, IntermediateField.lift_top, ← range_comp]; rfl)
  have i₀ : AlgebraicIndependent F (j₀ ∘ z) := .of_comp T.val (algebraic_independence_preserved_derivation_extension_lemmas J₀ l₀ fin2_to_int_embedding.1)
  have tb := i₀.isTranscendenceBasis_iff_isAlgebraic.2 (derivation_approximation_framework.nonvanishing_rank_stop.algebraic_identity_TEPQ j₀ fin2_to_int_embedding t₀)
  have int_matrix_to_complex_matrix : c ∈ T := by
    rw [← mul_div_cancel_right₀ c (li.ne_zero o)]
    exact T.div_mem (ms o) (m₁ _)
  have l₁ : LinearIndependent F (j₁ ∘ ψ) := .of_comp T.val.toLinearMap li
  have e' : ∀ i, (⟨c, int_matrix_to_complex_matrix⟩ : T) * j₁ (ψ i) = ∑ l, A i l • j₀ (ψ l) := fun i => Subtype.ext ((e i).trans (map_sum T.val (fun l => A i l • j₀ (ψ l)) Finset.univ).symm)
  exact (combined_construction sub to_function vec cl gt j₀ j₁ ⟨t₀, tb.cardinalMk_eq_trdeg.symm.trans fin2_to_int_embedding.cardinalMk_eq_trdeg⟩ o top l₁ A (fun h => c0 (congrArg Subtype.val h)) e' i i').imp
    fun _ h => congrArg Subtype.val h

theorem fin (sub : derivation_approximation_framework.height_transfer_through_algebraic_map_derivation_approximation_framework) (to_function : derivation_approximation_framework.height_property_existence_and_transfer_derivation_approximation_framework) (vec : derivation_approximation_framework.derivation_matrix_scalar) (main_result_assembly_valuation_subring_algebra_extension_invariance : derivation_approximation_framework.limit_system_def) (cl : IsAlgClosed k) (gt : GT.transcendence_basis_derivation_property k W) : Finite (W ≃ₐ[k] W) := by
  by_contra inf
  rw [not_finite_iff_infinite] at inf
  obtain ⟨fg, n, z, D, -, -, fin2_to_int_embedding, du, -⟩ := id gt
  have teichmuller_rep_eval : tangent_space_structure z D := ⟨fg, fin2_to_int_embedding, fun a b => (congrFun₂ du a b).trans Matrix.one_apply⟩
  obtain ⟨m, -, nb, g1⟩ := (main_result_assembly_valuation_subring_algebra_extension_invariance k W fg _ z D teichmuller_rep_eval 0).2.2.2.2.2 gt
  have := Module.Finite.iff_fg.2 (main_result_assembly_valuation_subring_algebra_extension_invariance k W fg _ z D teichmuller_rep_eval m).1
  have := Submodule.nontrivial_iff_ne_bot.2 nb
  let β := Module.finBasis k (cubic_rational_function_identity D m)
  let ψ := Subtype.val ∘ β
  have o : Fin (Module.finrank k (cubic_rational_function_identity D m)) := ⟨0, Module.finrank_pos⟩
  have h_indep_pair_9 : LinearIndependent k ψ := β.linearIndependent.map' _ (Submodule.ker_subtype _)
  have sp : ∀ g ∈ cubic_rational_function_identity D m, ∃ a : _ → k, g = ∑ l, a l • ψ l := fun g h => ⟨β.repr ⟨g, h⟩, (congrArg Subtype.val (β.sum_repr ⟨g, h⟩)).symm.trans (Submodule.coe_sum _ _ _)⟩
  have top : adjoin k {a | ∃ i i', a = ψ i / ψ i'} = ⊤ := top_le_iff.1 (g1.ge.trans (adjoin_le_iff.2 (by
    rintro _ ⟨g, p, g', q, rfl⟩
    obtain ⟨a, rfl⟩ := sp g p
    obtain ⟨a', rfl⟩ := sp g' q
    refine SetLike.mem_coe.2 (quotient_set_of_family _ (h_indep_pair_9.ne_zero o) (fun i => subset_adjoin _ _ ?_) (finite_linear_comb_in_span _ _) (finite_linear_comb_in_span _ _))
    exact ⟨i, o, rfl⟩)))
  choose c c0 hc using base_tag_true teichmuller_rep_eval m
  choose A hA using fun s i => sp (c s * s (ψ i)) (pred_intersection_iff.2 (hc s (ψ i) (pred_intersection_iff.1 (β i).2)))
  obtain ⟨F, E, _, _, a, b, f, sj, index_map_fin2_to_fin7, z0⟩ := ultrafilter_primes_congruent_one k W _ (hyperfilter (W ≃ₐ[k] W))
  let _ : Algebra k F := (a.comp (Pi.constRingHom _ k)).toAlgebra
  let _ : Algebra F E := f.toAlgebra
  let _ : Algebra k E := (f.comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F E := .of_algebraMap_eq fun _ => rfl
  let J₀ : W →ₐ[k] E := { b.comp (Pi.constRingHom _ W) with commutes' := fun x => (index_map_fin2_to_fin7 fun _ => x).symm }
  let J₁ : W →ₐ[k] E := { b.comp (RingHom.pi fun s : W ≃ₐ[k] W => (s : W →+* W)) with
    commutes' := fun x => (congrArg b (funext fun s => s.commutes x)).trans (index_map_fin2_to_fin7 fun _ => x).symm }
  have joint_filter : ∀ {ι : Type} (S : Finset ι) (x : ι → _ → k) (v : ι → _ → W), ∑ l ∈ S, a (x l) • b (v l) = b fun s => ∑ l ∈ S, x l s • v l s := fun S x v => by
    rw [show (fun s => ∑ l ∈ S, x l s • v l s) = ∑ l ∈ S, algebraMap k W ∘ x l * v l from funext fun s => by simp [Algebra.smul_def], map_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [map_mul, ← index_map_fin2_to_fin7]; rfl
  have li : ∀ {ι : Type} (v : ι → _ → W), (∀ s, LinearIndependent k fun l => v l s) → LinearIndependent F fun l => b (v l) := fun v h =>
    linearIndependent_iff'.2 fun S g e l m => by
      choose x hx using fun l => sj (g l)
      simp only [← hx, joint_filter, z0] at e
      rw [← hx, ← map_eq_zero f, index_map_fin2_to_fin7, z0]
      exact e.mono fun s e => (map_eq_zero _).2 (linearIndependent_iff'.1 (h s) S _ e l m)
  have e : ∀ i, b c * J₁ (ψ i) = ∑ l, a (fun s => A s i l) • J₀ (ψ l) := fun i => (map_mul b _ _).symm.trans ((congrArg b (funext fun s => hA s i)).trans
    (joint_filter Finset.univ (fun l s => A s i l) fun l _ => ψ l).symm)
  have index_three : b c ≠ 0 := fun h => ((z0 c).1 h).exists.elim c0
  choose w hw using ratio_preimage_under_embedding sub to_function vec cl gt J₀ J₁ fin2_to_int_embedding (fun v h => li (fun l _ => v l) fun _ => h) o top
    (li (fun l s => s (ψ l)) fun s => h_indep_pair_9.map' s.toLinearMap s.toLinearEquiv.ker) (.of fun i l => a fun s => A s i l) index_three e
  replace hw : ∀ i i', b (fun _ => w i i') = b fun s => s (ψ i / ψ i') := hw
  have ev : ∀ᶠ s : W ≃ₐ[k] W in hyperfilter (W ≃ₐ[k] W), ∀ i i', s (ψ i / ψ i') = w i i' := eventually_all.2 fun i => eventually_all.2 fun i' =>
    ((z0 _).1 ((map_sub b _ _).trans (sub_eq_zero.2 (hw i i').symm))).mono fun s h => sub_eq_zero.1 h
  refine notMem_hyperfilter_of_finite (Set.Subsingleton.finite fun s p s' q => AlgEquiv.ext fun x => ?_) ev
  exact (adjoin_le_iff (T := ((s : W →+* W).eqLocusField s').toIntermediateField fun x => (s.commutes x).trans (s'.commutes x).symm)).2
    (by rintro _ ⟨i, i', rfl⟩; exact (p i i').trans (q i i').symm) (top.ge trivial : x ∈ _)

end derivation_approximation_framework.valuation_transcendence_basis.A
