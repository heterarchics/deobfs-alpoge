import Proofs.galois_automorphism_descent
import Proofs.padic_root_of_unity
import Proofs.section_ring_homomorphism
import Proofs.weighted_homogeneous_eval_3

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace multivariate_polynomial_homogeneous.galois_evaluation_ideal_2

open MvPolynomial
variable {α β J κ : Type} [Finite J] [Finite κ] {ι : J → Type} [∀ j, Finite (ι j)]

theorem weighted_homogeneous_span_condition.congr {A Ω : Type} [CommRing A] [Field Ω] {e : A →+* Ω} {x : α → ∀ j,
    ι j → Ω}
    {y : α → κ → Ω} (h : weighted_homogeneous_span_condition e x y) {x' : β → ∀ j, ι j → Ω} {y' : β → κ → Ω}
    (k : ∀ b, ∃ a, (∀ j, ∃ c : Ω, c ≠ 0 ∧ x' b j = c • x a j) ∧ ∃ c : Ω, y a = c • y' b) :
    weighted_homogeneous_span_condition e x' y' := by
  intro b₀
  choose a h1 h2 using k
  choose c c0 hc using h1
  obtain ⟨p, d, p1, p2, two_pow_le_ack_three⟩ := h (a b₀)
  refine ⟨p, d, p1, fun e => p2 (funext fun i => ?_), fun b => ?_⟩
  · exact (mul_eq_zero.1 ((eval_scaled_homogeneous_galois_evaluation_ideal _ (p1 i) (hc b₀)).symm.trans
      (congrFun e i))).resolve_left
      (prod_powers_nonzero d (c0 b₀))
  · obtain ⟨u, hu⟩ := two_pow_le_ack_three (a b)
    obtain ⟨v, boolean_component_weight⟩ := h2 b
    refine ⟨(d.prod fun j n => c b j ^ n) * (u * v), funext fun i => ?_⟩
    rw [eval_scaled_homogeneous_galois_evaluation_ideal _ (p1 i) (hc b), congrFun hu i, boolean_component_weight]
    simp [mul_assoc]

theorem weighted_homogeneous_span_condition.pair_growth_function (k : intermediate_field_Q_galois_automorphisms_alg_closure) {x : α → ∀ j, ι j → alg_closure_Q} {y : α → κ →
    alg_closure_Q}
    (h : weighted_homogeneous_span_condition (RingHom.id alg_closure_Q) x y) (hg : ∀ (g : field_fixing_subgroup k) a, ∃ b,
      (∀ j, ∃ c : alg_closure_Q, c ≠ 0 ∧ (fun i => g.1 (x b j i)) = c • x a j) ∧
        ∃ c : alg_closure_Q, (fun i => g.1 (y b i)) = c • y a) :
          weighted_homogeneous_span_condition (algebraMap k alg_closure_Q) x y := by
  classical
  intro a₀
  obtain ⟨p, d, p1, p2, two_pow_le_ack_three⟩ := h a₀
  have := Fintype.ofFinite κ
  obtain ⟨L, _, r, h₁, h₂⟩ := finite_set_stabilizing_field (Finset.univ.biUnion fun i => (p i).coeffs)
  have m : ∀ i m, (p i).coeff m ∈ L := fun i m => by
    by_cases e : (p i).coeff m = 0
    · rw [e]; exact zero_mem _
    · exact h₁ _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
        coeff_mem_coeffs m e⟩)
  let I := (r.comp (field_fixing_subgroup k).subtype).range
  have := Fintype.ofFinite I
  choose s hs using fun q : I => q.2
  have e1 : ∀ q (z : L), (s q).1 z = q.1 z := fun q z => by rw [← hs q]; exact (h₂ _ z).symm
  have tr : ∀ z : L, ∑ q : I, (q.1 z : alg_closure_Q) ∈ k :=
    fun z => galois_invariant_element_in_base_field k fun g => by
    rw [map_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft ⟨r g.1, g, rfl⟩) _ _ fun q => (h₂ _ _).symm
  let V : I → α → κ → alg_closure_Q := fun q a i =>
    eval₂ ((s q).1 : alg_closure_Q →+* alg_closure_Q) (fun t => x a t.1 t.2) (p i)
  have key : ∀ (t : L) a i, eval₂ (algebraMap k alg_closure_Q) (fun t => x a t.1 t.2)
      (map_coefficients_galois_evaluation_ideal (fun z => if h : z ∈ L then (⟨_, tr (t * ⟨z, h⟩)⟩ : k) else 0) (p i)) =
      ∑ q : I, V q a i * q.1 t := fun t a i => by
    rw [eval_map_coefficients_galois_evaluation_ideal]
    simp only [V, eval₂_eq, dite_eq_left (m i _), Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    change (∑ q : I, _) * _ = _
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_mul, IntermediateField.coe_mul, ← e1 q ⟨_, m i n⟩]
    change _ = (s q).1 _ * _ * _
    ring
  obtain ⟨i, hi⟩ := Function.ne_iff.1 p2
  obtain ⟨t, ht⟩ : ∃ t : L, ∑ q : I, V q a₀ i * q.1 t ≠ 0 := by
    by_contra! H
    let χ : I → L →* alg_closure_Q := fun q => (L.val : L →* alg_closure_Q).comp (q.1 : L →* L)
    have inj : Function.Injective χ := fun q q' e => Subtype.ext (AlgEquiv.ext fun z =>
      Subtype.ext (DFunLike.congr_fun e z))
    refine hi (Eq.trans ?_ (Fintype.linearIndependent_iff.1
      ((linearIndependent_monoidHom L alg_closure_Q).comp χ inj) (fun q => V q a₀ i)
      (funext fun z => by simpa [χ] using H z) 1))
    simp only [V, eval₂_eq]
    exact Finset.sum_congr rfl fun n _ => congrArg (· * _) (e1 1 ⟨_, m i n⟩).symm
  have law : ∀ q a, ∃ c : alg_closure_Q, V q a = c • y a := fun q a => by
    obtain ⟨b, h1, v, boolean_component_weight⟩ := hg (s q) a
    choose c c0 hc using h1
    obtain ⟨u, hu⟩ := two_pow_le_ack_three b
    refine ⟨(d.prod fun j n => c j ^ n)⁻¹ * ((s q).1 u * v), funext fun i => ?_⟩
    have e2 := eval₂_comp_left ((s q).1 : alg_closure_Q →+* alg_closure_Q) (RingHom.id alg_closure_Q)
      (fun t => x b t.1 t.2) (p i)
    have eval_rename_sum_inr_eq_aeval_map := eval_scaled_homogeneous_galois_evaluation_ideal ((s q).1 : alg_closure_Q →+* alg_closure_Q) (p1 i) hc
    rw [congrFun hu i, RingHom.comp_id, Pi.smul_apply, smul_eq_mul, map_mul] at e2
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc,
      eq_inv_mul_iff_mul_eq₀ (prod_powers_nonzero d c0), mul_assoc]
    exact (e2.trans eval_rename_sum_inr_eq_aeval_map).symm.trans (congrArg _ (congrFun boolean_component_weight i))
  refine ⟨fun i => map_coefficients_galois_evaluation_ideal _ (p i), d, fun i => map_coefficients_preserves_weighted_homogeneity _ (p1 i),
    fun e => ht ((key t a₀ i).symm.trans (congrFun e i)), fun a => ?_⟩
  choose c hc using fun q => law q a
  refine ⟨∑ q : I, c q * q.1 t, funext fun i => ?_⟩
  rw [key, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [hc, Pi.smul_apply, smul_eq_mul, mul_right_comm]

end multivariate_polynomial_homogeneous.galois_evaluation_ideal_2

end

section
open multivariate_polynomial_homogeneous.proper_integral_group_scheme multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace multivariate_polynomial_homogeneous.galois_evaluation_ideal_2

open CategoryTheory AlgebraicGeometry Limits MvPolynomial
section

private theorem ideal_lifting_for_evaluation {ι L : Type} [Field L] (ε : alg_closure_Q →+* L)
    (f : MvPolynomial ι L) :
    ∃ T : Set (MvPolynomial ι alg_closure_Q), f ∈ Ideal.span (map ε '' T) ∧
      ∀ z : ι → alg_closure_Q, eval (ε ∘ z) f = 0 → ∀ q ∈ T, eval z q = 0 := by
  classical
  let _ := ε.toAlgebra
  let b := Module.Basis.ofVectorSpace alg_closure_Q L
  let q := fun m => ∑ d ∈ f.support, monomial d (b.repr (f.coeff d) m)
  let M := f.support.biUnion fun d => (b.repr (f.coeff d)).support
  have e : f = ∑ m ∈ M, C (b m) * map ε (q m) := by
    simp only [q, map_sum, map_monomial, Finset.mul_sum, C_mul_monomial]
    rw [Finset.sum_comm]
    refine f.as_sum.trans (Finset.sum_congr rfl fun d hd => ?_)
    rw [← map_sum]
    refine congrArg _ ((b.linearCombination_repr _).symm.trans ?_)
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
      (Finset.subset_biUnion_of_mem (fun d => (b.repr (f.coeff d)).support) hd) _ (by simp)]
    exact Finset.sum_congr rfl fun m _ => (Algebra.smul_def _ _).trans (mul_comm _ _)
  refine ⟨q '' M, e ▸ Ideal.sum_mem _ fun m hm => Ideal.mul_mem_left _ _
    (Ideal.subset_span ⟨_, ⟨m, hm, rfl⟩, rfl⟩), fun z hz => ?_⟩
  rintro _ ⟨m, hm, rfl⟩
  refine linearIndependent_iff'.1 b.linearIndependent M (fun m => eval z (q m)) ?_ m hm
  rw [← hz, congrArg (eval _) e, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, eval_C, MvPolynomial.eval_map, ← eval₂_comp, Algebra.smul_def, mul_comm]
  rfl

variable {k : intermediate_field_Q_galois_automorphisms_alg_closure} {G ι : Type} [MulAction (field_fixing_subgroup k) G] {x : G → ι → alg_closure_Q}

variable (k x) in
noncomputable def galois_evaluation_ideal : Ideal (MvPolynomial ι k) :=
  RingHom.ker (RingHom.pi fun z : G × alg_closure_Q =>
    eval₂Hom (algebraMap k alg_closure_Q) (z.2 • x z.1))

omit [MulAction (field_fixing_subgroup k) G] in
private theorem galois_evaluation_ideal_membership {p : MvPolynomial ι k} :
    p ∈ galois_evaluation_ideal k x ↔ ∀ a (c : alg_closure_Q),
      eval₂ (algebraMap k alg_closure_Q) (c • x a) p = 0 :=
  funext_iff.trans Prod.forall

omit [MulAction (field_fixing_subgroup k) G] in
private theorem homogeneous_component_in_ideal_galois_evaluation_ideal_3 {p : MvPolynomial ι k}
    (h : p ∈ galois_evaluation_ideal k x) (n : ℕ) :
    homogeneousComponent n p ∈ galois_evaluation_ideal k x := by
  refine galois_evaluation_ideal_membership.2 fun a c => ?_
  have : (∑ i ∈ Finset.range (p.totalDegree + 1), Polynomial.monomial i
      (eval₂ (algebraMap k alg_closure_Q) (x a) (homogeneousComponent i p))) = 0 :=
    Polynomial.funext fun c => by
      rw [Polynomial.eval_zero, ← galois_evaluation_ideal_membership.1 h a c, ← congrArg (eval₂ _ _)
        (sum_homogeneousComponent p), eval₂_sum, Polynomial.eval_finsetSum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [eval2_homogeneous_scaling_galois_evaluation_ideal (homogeneousComponent_isHomogeneous i p),
          Polynomial.eval_monomial, mul_comm]
  have := congrArg (Polynomial.coeff · n) this
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
    Finset.mem_range, Polynomial.coeff_zero] at this
  split_ifs at this with c
  · rw [eval2_homogeneous_scaling_galois_evaluation_ideal (homogeneousComponent_isHomogeneous n p), this, mul_zero]
  · rw [homogeneousComponent_eq_zero _ _ (by omega), eval₂_zero]

private theorem evaluation_vanishing_implies_ring_hom_vanishing (h : equivariant_algebraically_independent_family k x) {R : Type} [CommRing R]
    (τ : MvPolynomial ι alg_closure_Q →+* R)
    (hτ : ∀ p ∈ galois_evaluation_ideal k x, τ (map (algebraMap k alg_closure_Q) p) = 0)
      {f : MvPolynomial ι alg_closure_Q}
    (hf : ∀ a (c : alg_closure_Q), eval (c • x a) f = 0) : τ f = 0 := by
  obtain ⟨T, h1, h2, h3⟩ := reduction_mod_galois_ideal k f
  refine (Ideal.span_le (I := RingHom.ker τ)).2 (fun m hm => ?_) h2
  obtain ⟨p, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap k alg_closure_Q) (x := m)).2
    fun c hc => by
      obtain ⟨d, -, rfl⟩ := mem_coeffs_iff.1 hc
      exact ⟨⟨_, h1 m hm d⟩, rfl⟩
  refine hτ p (galois_evaluation_ideal_membership.2 fun a c =>
    (MvPolynomial.eval_map _ _ _).symm.trans (h3 _ (fun g => ?_) _ hm))
  obtain ⟨c', e⟩ := h.smul g a
  rw [← hf (g • a) (g.1 c * c'), mul_smul, ← e]
  exact congrArg (eval · f) (funext fun i => map_mul g.1 _ _)

open TensorProduct in
private theorem tensor_product_is_domain_galois_evaluation_ideal (h : equivariant_algebraically_independent_family k x) {A : Type}
    [CommRing A]
    [Algebra k A]
    {π : MvPolynomial ι k →ₐ[k] A} (hπ : Function.Surjective π) (z : ∀ p, π p = 0 ↔
      p ∈ galois_evaluation_ideal k x)
    (L : Type) [Field L] [Algebra k L] : IsDomain (L ⊗[k] A) := by
  wlog _ : IsAlgClosed L generalizing L with H
  · have := H (AlgebraicClosure L) inferInstance
    exact Function.Injective.isDomain (Algebra.TensorProduct.map
      (IsScalarTower.toAlgHom k L (AlgebraicClosure L)) (AlgHom.id k A))
      (Module.Flat.rTensor_preserves_injective_linearMap
        (IsScalarTower.toAlgHom k L (AlgebraicClosure L)).toLinearMap (RingHom.injective _))
  have : Algebra.IsAlgebraic ℚ alg_closure_Q := AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsAlgebraic k alg_closure_Q := Algebra.IsAlgebraic.tower_top (K := ℚ) k
  let ε : alg_closure_Q →ₐ[k] L := IsAlgClosed.lift
  let τ : MvPolynomial ι L →ₐ[L] L ⊗[k] A := aeval fun i => 1 ⊗ₜ π (X i)
  have t1 : ∀ p, τ (map ε.toRingHom (map (algebraMap k alg_closure_Q) p)) = 1 ⊗ₜ π p := fun p => by
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [map_C, map_C, aeval_C, show ε.toRingHom _ = _ from ε.commutes a,
        ← IsScalarTower.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply']
      exact congrArg _ (π.commutes a).symm
    | add p q hp hq => simp only [map_add, hp, hq, tmul_add]
    | mul_X p i hp =>
      rw [map_mul, map_mul, map_mul, hp, map_mul, map_X, map_X, aeval_X,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  have t2 : Function.Surjective τ := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | tmul l a =>
      obtain ⟨p, rfl⟩ := hπ a
      exact ⟨_, (map_smul τ l _).trans ((congrArg _ (t1 p)).trans (by simp [smul_tmul']))⟩
    | add _ _ a b =>
      obtain ⟨f, rfl⟩ := a
      obtain ⟨g, rfl⟩ := b
      exact ⟨f + g, map_add _ _ _⟩
  have bound_on_bind_one_pow_lie_lattice_entry_bounds : ∀ a (c : alg_closure_Q) f, τ f = 0 → eval (ε.toRingHom ∘ (c • x a)) f = 0 :=
    fun a c f hf => by
    let ψ : A →+* L := π.toRingHom.liftOfSurjective hπ ⟨(ε.comp (aeval (c • x a))).toRingHom,
      fun p hp => (congrArg ε (galois_evaluation_ideal_membership.1 ((z p).1 hp) a c)).trans (map_zero _)⟩
    have hψ : ∀ p, ψ (π p) = ε (aeval (c • x a) p) := RingHom.liftOfSurjective_comp_apply _ _ _
    let Φ := Algebra.TensorProduct.lift (AlgHom.id k L) ⟨ψ, fun r =>
      (congrArg ψ (π.commutes r).symm).trans ((hψ _).trans ((ε.comp (aeval (c • x a))).commutes r))⟩
      fun _ _ => .all _ _
    rw [← map_zero Φ, ← hf]
    refine RingHom.congr_fun (ringHom_ext (f := eval _) (g := Φ.toRingHom.comp τ.toRingHom)
      (fun l => ?_) fun i => ?_) f
    · simp [Φ, τ]
    · simp [Φ, τ, hψ]
  have symplectic_action_implies_matrix_en : ∀ {f T}, f ∈ Ideal.span (map ε.toRingHom '' T) →
      (∀ q ∈ T, ∀ a (c : alg_closure_Q), eval (c • x a) q = 0) → τ f = 0 := fun hf hT =>
    (Ideal.span_le (I := RingHom.ker τ)).2 (by
      rintro _ ⟨q, hq, rfl⟩
      exact evaluation_vanishing_implies_ring_hom_vanishing h (τ.toRingHom.comp (map ε.toRingHom)) (fun p hp =>
        (t1 p).trans (by
        rw [(z p).2 hp, tmul_zero])) (hT q hq)) hf
  have : Nontrivial (L ⊗[k] A) := ⟨1, 0, fun e =>
    h.nonempty.elim fun a => by simpa using bound_on_bind_one_pow_lie_lattice_entry_bounds a 1 1 ((map_one τ).trans e)⟩
  have : NoZeroDivisors (L ⊗[k] A) := ⟨fun {z w} e => by
    obtain ⟨f, rfl⟩ := t2 z
    obtain ⟨g, rfl⟩ := t2 w
    obtain ⟨T, a1, a2⟩ := ideal_lifting_for_evaluation ε.toRingHom f
    obtain ⟨T', exponential_size_bound, product_le_exponential⟩ := ideal_lifting_for_evaluation ε.toRingHom g
    refine or_iff_not_imp_left.2 fun c => symplectic_action_implies_matrix_en exponential_size_bound fun q' hq' => by_contra fun c' =>
      c (symplectic_action_implies_matrix_en a1 fun q hq => (h.irreducible_of_monic_mod_maximal q q' fun a c => ?_).resolve_right c')
    have := bound_on_bind_one_pow_lie_lattice_entry_bounds a c _ ((map_mul τ f g).trans e)
    rw [map_mul, mul_eq_zero] at this ⊢
    exact this.imp (a2 _ · q hq) (product_le_exponential _ · q' hq')⟩
  exact NoZeroDivisors.to_isDomain _

end

theorem equivariant_algebraically_independent_family.existence_of_proper_scheme_with_group_action {k : intermediate_field_Q_galois_automorphisms_alg_closure} {G ι : Type} [Finite ι]
    [MulAction (field_fixing_subgroup k) G] {x : G → ι → alg_closure_Q}
    (h : equivariant_algebraically_independent_family k x) : ∃ (X : Over (Spec (.of k))) (_ : IsProper X.hom)
      (_ : GeometricallyIntegral X.hom) (c : affine_cover_data_galois_evaluation_ideal X ι)
        (θ : (over_category_object_from_ring_hom (algebraMap k alg_closure_Q) ⟶ X) ≃ G),
      (∀ P, c.G_property_transference_main_8 P.left (x (θ P))) ∧ ∀ (R : Type) [CommRing R] (e : k →+* R) (y : ι → R),
        (∃ j, IsUnit (y j)) → ((∃ P : over_category_object_from_ring_hom e ⟶ X, c.G_property_transference_main_8 P.left y) ↔
          ∀ (p : MvPolynomial ι k) d,
          p.IsHomogeneous d → (∀ a, eval₂ (algebraMap k alg_closure_Q) (x a) p = 0) →
            eval₂ e y p = 0) := by
  obtain ⟨A, _, _, π, hπ, z⟩ : ∃ (A : Type) (_ : CommRing A) (_ : Algebra k A)
      (π : MvPolynomial ι k →ₐ[k] A), Function.Surjective π ∧ ∀ p, π p = 0 ↔
        p ∈ galois_evaluation_ideal k x :=
    ⟨_, _, _, Ideal.Quotient.mkₐ k (galois_evaluation_ideal k x), Ideal.Quotient.mkₐ_surjective k _,
      fun p => Ideal.Quotient.eq_zero_iff_mem⟩
  have hk : ∀ p n, π p = 0 → π (homogeneousComponent n p) = 0 := fun p n e =>
    (z _).2 (homogeneous_component_in_ideal_galois_evaluation_ideal_3 ((z _).1 e) n)
  obtain ⟨_⟩ := graded_algebra_from_surjective hπ hk
  have g : ∀ n a, a ∈ (homogeneousSubmodule ι k n).map π.toLinearMap ↔
      ∃ p : MvPolynomial ι k, p.IsHomogeneous n ∧ π p = a := fun _ _ => Iff.rfl
  have : IsDomain A :=
    have := tensor_product_is_domain_galois_evaluation_ideal h hπ z k
    (Algebra.TensorProduct.lid k _).symm.toMulEquiv.isDomain _
  have : GeometricallyIntegral (spec_map_of_ring_hom_etale_derivations_galois_spectrum (algebraMap k A)) := by
    refine ⟨geometrically_iff_of_commRing.2 fun L _ _ Z a b H => ?_⟩
    have := tensor_product_is_domain_galois_evaluation_ideal h hπ z L
    exact IsIntegral.of_isIso (H.flip.isoPullback ≪≫ pullbackSpecIso k L _).inv
  have un : ∀ y : ι → alg_closure_Q, y ≠ 0 → ∃ j, IsUnit (y j) := fun y hy =>
    (Function.ne_iff.1 hy).imp fun _ => Ne.isUnit
  have weighted_finsupp_set : ∀ (R : Type) [CommRing R] (e : k →+* R) (y : ι → R), (∃ j, IsUnit (y j)) →
      ((∃ P : over_category_object_from_ring_hom e ⟶ proj_over_spec_zero _, (affine_chart_construction g hπ).G_property_transference_main_8 P.left y) ↔
        ∀ (p : MvPolynomial ι k) d,
        p.IsHomogeneous d → (∀ a, eval₂ (algebraMap k alg_closure_Q) (x a) p = 0) → eval₂ e y p = 0) :=
    fun R _ e y hy => (rational_point_iff_vanishing g hπ hk e hy).trans (forall₃_congr fun p d hp =>
      imp_congr_left
      ((z p).trans (galois_evaluation_ideal_membership.trans ⟨fun H a => by simpa using H a 1, fun H a c => by
        rw [eval2_homogeneous_scaling_galois_evaluation_ideal hp, H, mul_zero]⟩)))
  choose P hP using fun a =>
    (weighted_finsupp_set _ (algebraMap k alg_closure_Q) (x a) (un _ (h.ne a))).2 fun _ _ _ H => H a
  have bij : Function.Bijective P := ⟨fun a b e => by
    obtain ⟨u, hu⟩ := (affine_cover_data_galois_evaluation_ideal.G_property_transference_main_8.chart_data_scalar_equiv _ (hP b)).1 (e ▸ hP a)
    exact h.inj a b u hu, fun Q => by
    obtain ⟨y, hy⟩ := (affine_chart_construction g hπ).exists_chart_data Q.left
    have parameter_y_at_least_one : ∃ j, IsUnit (y j) := hy.imp fun _ H => H.2.1
    have residual_vector : y ≠ 0 := fun e => parameter_y_at_least_one.elim fun j H => H.ne_zero (congrFun e j)
    obtain ⟨a, c, rfl⟩ :=
      h.closed y residual_vector fun f hf => evaluation_vanishing_implies_ring_hom_vanishing h (eval y) (fun p hp => by
      rw [MvPolynomial.eval_map, ← sum_homogeneousComponent p, eval₂_sum]
      exact Finset.sum_eq_zero fun n _ => (rational_point_iff_vanishing g hπ hk _ parameter_y_at_least_one).1 ⟨Q, hy⟩ _ n
        (homogeneousComponent_isHomogeneous n p) (hk p n ((z p).2 hp))) hf
    exact ⟨a, affine_cover_data_galois_evaluation_ideal.G_property_transference_main_8.ext _ ((affine_cover_data_galois_evaluation_ideal.G_property_transference_main_8.chart_data_scalar_equiv _ (hP a)).2
      ⟨Units.mk0 c (left_ne_zero_of_smul residual_vector), rfl⟩) hy⟩⟩
  obtain ⟨a⟩ := h.nonempty
  obtain ⟨j, hj⟩ := un _ (h.ne a)
  refine ⟨_, away_hom_is_proper g hπ,
    geometrically_integral_away_hom _ (pi_X_i_in_away_one g j) fun e => hj.ne_zero ?_,
    affine_chart_construction g hπ, (Equiv.ofBijective P bij).symm, fun Q => ?_, weighted_finsupp_set⟩
  · simpa using galois_evaluation_ideal_membership.1 ((z _).1 e) a 1
  · obtain ⟨a, rfl⟩ := bij.2 Q
    rw [Equiv.ofBijective_symm_apply_apply]
    exact hP a

end multivariate_polynomial_homogeneous.galois_evaluation_ideal_2

end

section
open multivariate_polynomial_homogeneous.proper_integral_group_scheme multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace multivariate_polynomial_homogeneous.galois_evaluation_ideal_2

open CategoryTheory AlgebraicGeometry Limits MvPolynomial MonoidalCategory CartesianMonoidalCategory
section
variable {k : intermediate_field_Q_galois_automorphisms_alg_closure} {G ι : Type} [AddCommGroup G] {x : G → ι →
    alg_closure_Q} {X : Over (Spec (.of k))}
  {c : affine_cover_data_galois_evaluation_ideal X ι} {θ : (over_category_object_from_ring_hom (algebraMap k alg_closure_Q) ⟶ X) ≃ G} (h₁ : ∀ P,
    c.G_property_transference_main_8 P.left (x (θ P)))
include h₁

theorem trivial_section_composition (h0 : x 0 ≠ 0)
    (char_coeff_map_range : ∀ g : field_fixing_subgroup k, ∃ u : alg_closure_Q, u ≠ 0 ∧ (fun i => g.1 (x 0 i)) = u • x 0) :
    ∃ z : 𝟙_ (Over (Spec (.of k))) ⟶ X, θ (toUnit _ ≫ z) = 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h0
  have m : ∀ i, x 0 i / x 0 j ∈ k := fun i => by
    have := is_galois_extension_galois_automorphisms_alg_closure ℚ
    rw [← InfiniteGalois.fixedField_fixingSubgroup k, IntermediateField.mem_fixedField_iff]
    intro γ hγ
    obtain ⟨u, u0, hu⟩ := char_coeff_map_range ⟨γ.toRingEquiv, (IntermediateField.mem_fixingSubgroup_iff _ _).1 hγ⟩
    rw [map_div₀]
    exact (congrArg₂ (· / ·) (congrFun hu i) (congrFun hu j)).trans (mul_div_mul_left _ _ u0)
  have a := h₁ (θ.symm 0)
  rw [Equiv.apply_symm_apply] at a
  obtain ⟨Q, -, hQ⟩ :=
    affine_cover_data_galois_evaluation_ideal.G_property_transference_main_8.pair_growth_function c (RingHom.id k) (algebraMap k alg_closure_Q) (P := θ.symm 0)
    (x := fun i => ⟨_, m i⟩) (a.chart_data_scalar_equiv.2 ⟨(Units.mk0 _ hj)⁻¹, funext fun i => by
      simp [div_eq_inv_mul, Units.smul_def]⟩)
  have w : Q.left ≫ X.hom = 𝟙 _ := (Over.w Q).trans (Spec.map_id _)
  refine ⟨Over.homMk Q.left w, ?_⟩
  rw [show toUnit _ ≫ Over.homMk Q.left w = θ.symm 0 from Over.OverMorphism.ext hQ,
    Equiv.apply_symm_apply]

end

theorem equivariant_algebraically_independent_family.shafarevich_from_lattice_data {k : intermediate_field_Q_galois_automorphisms_alg_closure} {G ι : Type} [Finite ι]
    [AddCommGroup G] [DistribMulAction (field_fixing_subgroup k) G]
    {x : G → ι → alg_closure_Q} (h : equivariant_algebraically_independent_family k x)
    (law : weighted_homogeneous_span_condition (RingHom.id alg_closure_Q) (fun (a : G × G) (j : Fin 2) =>
      x (![a.1, a.2] j))
      fun a => x (a.1 - a.2)) :
        ∃ (A : proper_integral_group_object_etale_derivations_galois_spectrum k) (c : affine_cover_data_galois_evaluation_ideal A.X ι) (θ : height_one_spectrum_adic A ≃+ G),
      (∀ (g : field_fixing_subgroup k) P, θ (g • P) = g • θ P) ∧ (∀ P, c.G_property_transference_main_8 P.to_left_component (x (θ P))) ∧
      ∀ (R : Type) [CommRing R] (e : k →+* R) (y : ι → R),
        (∃ j, IsUnit (y j)) → ((∃ P : additive_monoid_hom_to_obj A e, c.G_property_transference_main_8 P.to_left_component y) ↔
          ∀ (p : MvPolynomial ι k) d,
          p.IsHomogeneous d → (∀ a, eval₂ (algebraMap k alg_closure_Q) (x a) p = 0) →
            eval₂ e y p = 0) := by
  obtain ⟨X, _, _, c, θ, h₁, h₂⟩ := h.existence_of_proper_scheme_with_group_action
  have key : ∀ (P : over_category_object_from_ring_hom (algebraMap k alg_closure_Q) ⟶ X) a, c.G_property_transference_main_8 P.left (x a) →
    θ P = a := fun P a ha => by
    obtain ⟨u, hu⟩ := ha.chart_data_scalar_equiv.1 (h₁ P)
    exact h.inj _ _ u hu
  have char_coeff_map_range : ∀ (g : field_fixing_subgroup k) a, ∃ u : alg_closure_Q, u ≠ 0 ∧
    (fun i => g.1 (x a i)) = u • x (g • a) :=
    fun g a => (h.smul g a).imp fun u hu => ⟨fun z => h.ne a (funext fun i => by
      simpa [z] using congrFun hu i), hu⟩
  have : IsIntegral X.left := GeometricallyIntegral.isIntegral_of_subsingleton X.hom
  obtain ⟨_, _⟩ := proper_base_change_preserves_integral_finite_type X X
  obtain ⟨_, _⟩ := proper_base_change_preserves_integral_finite_type (X ⊗ X) X
  have extended_model : ∀ (T : Over (Spec (.of k))) [LocallyOfFiniteType T.hom],
      scheme_point_density ((·.left) '' (Set.univ : Set (over_category_object_from_ring_hom (algebraMap k alg_closure_Q) ⟶ T))) :=
        fun T _ => by
    rw [Set.image_univ]
    exact algebraically_closed_points_dense _ T
  have existence_of_lattice_with_height_bound := law.pair_growth_function k fun g a => ⟨(g⁻¹ • a.1, g⁻¹ • a.2), fun j => by
    fin_cases j
    · simpa using char_coeff_map_range g (g⁻¹ • a.1)
    · simpa using char_coeff_map_range g (g⁻¹ • a.2), by
    simpa [← smul_sub] using h.smul g (g⁻¹ • (a.1 - a.2))⟩
  obtain ⟨s, hs⟩ := gluing_local_morphisms_into_global c (extended_model (X ⊗ X))
    (fun P => θ.symm (θ (P.1 ≫ fst X X) - θ (P.1 ≫ snd X X))) fun P =>
      (exists_local_section_vanishing h₁ ![fst X X, snd X X] existence_of_lattice_with_height_bound P.1).imp fun _ a => a.imp fun _ b =>
        ⟨b.1, fun Q => b.2 Q.1⟩
  obtain ⟨z, hz⟩ := trivial_section_composition h₁ (h.ne 0) fun g => by simpa using char_coeff_map_range g 0
  obtain ⟨grp, hg⟩ := group_object_from_cartesian_monoidal θ s z (fun P Q => by
      rw [hs ⟨lift P Q, trivial⟩, Equiv.apply_symm_apply, lift_fst, lift_snd]) hz
    (fun f g e => morphism_equality_on_dense_subset (extended_model X) fun P _ => e P) fun f g e =>
      morphism_equality_on_dense_subset (extended_model _) fun P _ => e P
  refine ⟨⟨X, grp, inferInstance, inferInstance⟩, c, ⟨θ, hg⟩, fun g P => key _ _ ?_, h₁, h₂⟩
  obtain ⟨u, u0, hu⟩ := char_coeff_map_range g (θ P)
  refine ((h₁ P).map c (g.1 : alg_closure_Q →+* alg_closure_Q)).chart_data_scalar_equiv.2 ⟨(Units.mk0 u u0)⁻¹, ?_⟩
  exact (eq_inv_smul_iff.2 hu.symm)

end multivariate_polynomial_homogeneous.galois_evaluation_ideal_2

end
