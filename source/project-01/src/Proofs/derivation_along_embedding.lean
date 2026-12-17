import Mathlib

set_option autoImplicit false
noncomputable section
namespace derivation_approximation_framework.injective_reindex_bounded_degree
open IntermediateField
variable {Ω R L I σ N : Type} [Field Ω] [Field R] [Field L] [Algebra Ω R] [Algebra Ω L]
structure derivation_along_embedding (j : R →ₐ[Ω] L) (d : R → L) : Prop where
  add : ∀ a b, d (a + b) = d a + d b
  mul : ∀ a b, d (a * b) = j a * d b + j b * d a
  const_nat_is_pred : ∀ c, d (algebraMap Ω R c) = 0
def derivation_along_embedding.kronecker_2 {j : R →ₐ[Ω] L} {d : R → L} (h : derivation_along_embedding j d) : IntermediateField Ω R where
  carrier := {a | d a = 0}
  mul_mem' {a b} (ha : d a = 0) (hb : d b = 0) := show d (a * b) = 0 by rw [h.mul, ha, hb, mul_zero, mul_zero, add_zero]
  add_mem' {a b} (ha : d a = 0) (hb : d b = 0) := show d (a + b) = 0 by rw [h.add, ha, hb, add_zero]
  algebraMap_mem' := h.const_nat_is_pred
  inv_mem' a (ha : d a = 0) := show d a⁻¹ = 0 by
    by_cases z : a = 0
    · rw [z, inv_zero, ← z, ha]
    · have := h.mul a a⁻¹
      rw [mul_inv_cancel₀ z, ← map_one (algebraMap Ω R), h.const_nat_is_pred, ha, mul_zero, add_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_left ((map_ne_zero j).2 z)
theorem derivation_along_embedding.adjoin_algebraic_of_algebraically_independent [CharZero Ω] {j : R →ₐ[Ω] L} {d : R → L} (h : derivation_along_embedding j d) {a : R} (ha : IsAlgebraic h.kronecker_2 a) : d a = 0 := by
  have : CharZero h.kronecker_2 := charZero_of_injective_algebraMap (algebraMap Ω h.kronecker_2).injective
  have e : ∀ p : Polynomial h.kronecker_2, d (Polynomial.aeval a p) = j (Polynomial.aeval a p.derivative) * d a := fun p => by
    induction p using Polynomial.induction_on with
    | C c =>
      rw [Polynomial.aeval_C, Polynomial.derivative_C, map_zero, map_zero, zero_mul]
      exact c.2
    | add p q hp hq => rw [map_add, h.add, hp, hq, map_add, map_add, map_add, add_mul]
    | monomial n c ih =>
      rw [pow_succ, ← mul_assoc]
      generalize Polynomial.C c * Polynomial.X ^ n = q at ih
      rw [map_mul, h.mul, ih, Polynomial.derivative_mul, Polynomial.derivative_X, mul_one, map_add, map_mul, Polynomial.aeval_X, map_add, map_mul]
      ring
  have := e (minpoly h.kronecker_2 a)
  rw [minpoly.aeval, show d 0 = 0 from h.kronecker_2.zero_mem] at this
  exact (mul_eq_zero.1 this.symm).resolve_left ((map_ne_zero j).2
    ((minpoly.irreducible ha.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval _ a)))
theorem index_encoding (j : R →ₐ[Ω] L) (δ : Derivation Ω L L) : derivation_along_embedding j fun a => δ (j a) :=
  ⟨fun a b => by rw [map_add, map_add], fun a b => by rw [map_mul, δ.leibniz, smul_eq_mul, smul_eq_mul], fun c => by rw [j.commutes, δ.map_algebraMap]⟩
theorem parametrized_family_existence [CharZero Ω] [Fintype σ] [DecidableEq σ] (j : R →ₐ[Ω] L) (δ : Derivation Ω L L) (y : σ → R) (D : σ → Derivation Ω R R)
    (tb : IsTranscendenceBasis Ω y) (du : ∀ a b, D a (y b) = if a = b then 1 else 0) (f : R) : δ (j f) = ∑ a, δ (j (y a)) * j (D a f) := by
  have h : derivation_along_embedding j fun f => δ (j f) - ∑ a, δ (j (y a)) * j (D a f) := by
    refine ⟨fun a b => ?_, fun a b => ?_, fun c => ?_⟩
    · simp only [map_add, mul_add, Finset.sum_add_distrib]
      ring
    · have e : ∀ s, δ (j (y s)) * j (D s (a * b)) = j a * (δ (j (y s)) * j (D s b)) + j b * (δ (j (y s)) * j (D s a)) := fun s => by
        rw [(D s).leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
        ring
      simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [map_mul, δ.leibniz, smul_eq_mul, smul_eq_mul]
      ring
    · simp
  have le : Algebra.adjoin Ω (Set.range y) ≤ h.kronecker_2.toSubalgebra := Algebra.adjoin_le (Set.range_subset_iff.2 fun b => by
    show δ (j (y b)) - ∑ a, δ (j (y a)) * j (D a (y b)) = 0
    simp [du, apply_ite j])
  exact sub_eq_zero.1 (h.adjoin_algebraic_of_algebraically_independent ((tb.isAlgebraic.isAlgebraic f).tower_top_of_subalgebra_le le))
theorem reduction_map_lift_addMonoidHom [Fintype I] [Fintype N] (ι : I → R →ₐ[Ω] L) (f : N ↪ I)
    (power_sum_product_bound : ∀ (κ : Type) (ω : κ → R), LinearIndependent Ω ω → LinearIndependent Ω fun J : I → κ => ∏ i, ι i (ω (J i)))
    (v : N → R) (B : N → L) (h : ∀ z, ∑ p, B p * ι z (v p) = 0) (l : L →ₗ[Ω] Ω) : ∑ p, algebraMap Ω R (l (B p)) * v p = 0 := by
  classical
  obtain ⟨κ, a, forall_measurable, sp, li⟩ := exists_linearIndependent' Ω v
  have : Fintype κ := Fintype.ofInjective a forall_measurable
  obtain ⟨e⟩ : Nonempty (κ ↪ I) := ⟨(⟨a, forall_measurable⟩ : κ ↪ N).trans f⟩
  generalize v ∘ a = ω at sp li
  choose c hc using fun p => (Submodule.mem_span_range_iff_exists_fun Ω).1 (sp.ge (Submodule.subset_span ⟨p, rfl⟩))
  have dt : (Matrix.of fun s b : κ => ι (e b) (ω s)).det ≠ 0 := fun z => by
    rcases isEmpty_or_nonempty κ with _ | ⟨⟨b₀⟩⟩
    · exact one_ne_zero ((@Matrix.det_isEmpty κ (fun a b => Classical.propDecidable (a = b)) _ L _ _ _).symm.trans z)
    have inj : Function.Injective fun π : Equiv.Perm κ => Function.extend e π fun _ => b₀ := fun π π' q => Equiv.ext fun b => by
      have := congrFun q (e b)
      beta_reduce at this
      rwa [e.injective.extend_apply, e.injective.extend_apply] at this
    have := Fintype.linearIndependent_iff.1 ((power_sum_product_bound κ ω li).comp _ inj) (fun π => ((Equiv.Perm.sign π : ℤ) : Ω)) (by
      have z' := congrArg (· * ∏ i ∈ (Finset.univ.map e)ᶜ, ι i (ω b₀)) z
      simp only [zero_mul, Matrix.det_apply', Finset.sum_mul] at z'
      refine Eq.trans (Finset.sum_congr rfl fun π _ => ?_) z'
      rw [Algebra.smul_def, map_intCast, mul_assoc, Function.comp_apply, ← Finset.prod_mul_prod_compl (Finset.univ.map e), Finset.prod_map]
      congr 2
      · exact Finset.prod_congr rfl fun b _ => by rw [e.injective.extend_apply, Matrix.of_apply]
      · exact Finset.prod_congr rfl fun i m => by rw [Function.extend_apply' _ _ _ (by simpa using m)]) 1
    simp at this
  have u : (fun s => ∑ p, c p s • B p) = 0 := Matrix.eq_zero_of_vecMul_eq_zero dt (funext fun b => by
    refine Eq.trans ?_ (h (e b))
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, ← hc, map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
    exact Finset.sum_comm)
  have u' : ∀ s, ∑ p, l (B p) * c p s = 0 := fun s => by
    have := congrArg l (congrFun u s)
    simpa only [map_sum, map_smul, smul_eq_mul, Pi.zero_apply, map_zero, mul_comm] using this
  simp only [← Algebra.smul_def, ← hc, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun s _ => by rw [← Finset.sum_smul, u', zero_smul]
section
variable {r : ℕ} (ψ : Fin r → R)
def sigma_ratio (i i' : Fin r) (p : Fin r × Fin r) : R := (if p.1 = i then ψ p.2 / ψ i' else 0) - if p.1 = i' then ψ i * ψ p.2 / ψ i' ^ 2 else 0
theorem swap_flag (j : R →ₐ[Ω] L) (B : Fin r → Fin r → L) (i i' : Fin r) :
    ∑ p : Fin r × Fin r, B p.1 p.2 * j (sigma_ratio ψ i i' p) = (∑ l, B i l * j (ψ l)) / j (ψ i') - j (ψ i) * (∑ l, B i' l * j (ψ l)) / j (ψ i') ^ 2 := by
  simp only [sigma_ratio, Fintype.sum_prod_type_right, map_sub, apply_ite j, map_zero, mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, map_div₀, map_mul, map_pow, Finset.mul_sum, Finset.sum_div]
  congr 1 <;> exact Finset.sum_congr rfl fun l _ => by ring
theorem transition_matrix_entry [Fintype N] [Fintype σ] (j : R →ₐ[Ω] L) (B : N → L) (g : N → R) (g' : σ → N → R) (c : σ → R) :
    ∑ p, B p * j (g p - ∑ a, g' a p * c a) = ∑ p, B p * j (g p) - ∑ a, (∑ p, B p * j (g' a p)) * j (c a) := by
  simp only [map_sub, map_sum, map_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
theorem linear_combination_polynomials (D : σ → Derivation Ω R R) (c : σ → R) (s : Finset σ) : ∃ δ : Derivation Ω R R, ∀ g, δ g = ∑ a ∈ s, c a * D a g := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun g => by simp⟩
  | insert a s n ih =>
    obtain ⟨δ, h⟩ := ih
    exact ⟨c a • D a + δ, fun g => by simp [Finset.sum_insert n, h]⟩
theorem index_type_constructor [CharZero Ω] [Fintype I] [Fintype σ] [DecidableEq σ] (o : Fin r) (n0 : ∀ i, ψ i ≠ 0) (ι : I → R →ₐ[Ω] L) (f : Fin r × Fin r ↪ I)
    (power_sum_product_bound : ∀ (κ : Type) (ω : κ → R), LinearIndependent Ω ω → LinearIndependent Ω fun J : I → κ => ∏ i, ι i (ω (J i)))
    (u u' : σ → Fin r) (D : σ → Derivation Ω R R) (tb : IsTranscendenceBasis Ω fun a => ψ (u a) / ψ (u' a))
    (du : ∀ a b, D a (ψ (u b) / ψ (u' b)) = if a = b then 1 else 0)
    (vec : ∀ (B : Matrix (Fin r) (Fin r) Ω) (μ : R) (δ : Derivation Ω R R), (∀ i, δ (ψ i) = ∑ j, B i j • ψ j + μ * ψ i) → ∃ c : Ω, B = Matrix.scalar _ c)
    (δ : Derivation Ω L L) (B : Fin r → Fin r → L) (μ : I → L) (h : ∀ z i, δ (ι z (ψ i)) = ∑ j, B i j * ι z (ψ j) + μ z * ι z (ψ i)) (z : I) (a : R) :
    δ (ι z a) = 0 := by
  have hw : ∀ z i i', δ (ι z (ψ i / ψ i')) = ∑ p : Fin r × Fin r, B p.1 p.2 * ι z (sigma_ratio ψ i i' p) := fun z i i' => by
    have n := (map_ne_zero (ι z)).2 (n0 i')
    rw [swap_flag, map_div₀, δ.leibniz_div, h, h]
    simp only [smul_eq_mul]
    field_simp
    ring
  have sc : ∀ (l : L →ₗ[Ω] Ω), ∃ c, ∀ i j, l (B i j) = if i = j then c else 0 := fun l => by
    obtain ⟨δ', h'⟩ := linear_combination_polynomials D (fun a => ∑ p : Fin r × Fin r, algebraMap Ω R (l (B p.1 p.2)) * sigma_ratio ψ (u a) (u' a) p) Finset.univ
    obtain ⟨c, hc⟩ := vec (Matrix.of fun i j => l (B i j)) (δ' (ψ o) / ψ o - (∑ j, algebraMap Ω R (l (B o j)) * ψ j) / ψ o) δ' fun i => by
      have t := reduction_map_lift_addMonoidHom ι f power_sum_product_bound (fun p => sigma_ratio ψ i o p - ∑ a, sigma_ratio ψ (u a) (u' a) p * D a (ψ i / ψ o)) (fun p => B p.1 p.2) (fun z => by
        rw [transition_matrix_entry, ← hw, parametrized_family_existence (ι z) δ _ D tb du]
        simp only [hw, sub_self]) l
      have t1 := transition_matrix_entry (AlgHom.id Ω R) (fun p : Fin r × Fin r => algebraMap Ω R (l (B p.1 p.2))) (sigma_ratio ψ i o) (fun a => sigma_ratio ψ (u a) (u' a)) fun a => D a (ψ i / ψ o)
      have t2 := swap_flag ψ (AlgHom.id Ω R) (fun i j => algebraMap Ω R (l (B i j))) i o
      simp only [AlgHom.id_apply] at t1 t2
      rw [t, t2, ← h'] at t1
      have n := n0 o
      have e := δ'.leibniz (ψ i / ψ o) (ψ o)
      rw [div_mul_cancel₀ _ n, ← sub_eq_zero.1 t1.symm] at e
      simp only [Matrix.of_apply, Algebra.smul_def]
      rw [e]
      simp only [smul_eq_mul]
      field_simp
      ring
    exact ⟨c, fun i j => by simpa [Matrix.scalar_apply, Matrix.diagonal_apply] using congrFun (congrFun hc i) j⟩
  have hB : ∀ i j, B i j = if i = j then B o o else 0 := fun i j => sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff Ω _).1 fun l => by
    obtain ⟨c, hc⟩ := sc l
    rw [map_sub, apply_ite l, hc, hc, if_pos rfl, map_zero, sub_self])
  obtain ⟨β, hβ⟩ : ∃ β, ∀ i j, B i j = if i = j then β else 0 := ⟨_, hB⟩
  rw [parametrized_family_existence (ι z) δ _ D tb du]
  refine Finset.sum_eq_zero fun s _ => mul_eq_zero_of_left ?_ _
  have n := (map_ne_zero (ι z)).2 (n0 (u' s))
  rw [hw, swap_flag]
  simp only [hβ, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  field_simp
  ring
theorem linear_map_preserves_reduction (δ : Derivation Ω L L) (A : Matrix (Fin r) (Fin r) L) (hA : A.det ≠ 0) (x : Fin r → L) (c : L) (ν : Fin r → L) (hν : ∀ a, δ (ν a) = 0)
    (e : x = c • A.mulVec ν) (c0 : c ≠ 0) (i : Fin r) : δ (x i) = ∑ j, (A.map δ * A⁻¹) i j * x j + δ c / c * x i := by
  have : (A.map δ * A⁻¹).mulVec x = c • (A.map δ).mulVec ν := by
    rw [e, Matrix.mulVec_smul, Matrix.mulVec_mulVec, mul_assoc, Matrix.nonsing_inv_mul _ (Ne.isUnit hA), mul_one]
  have h1 : ∑ j, (A.map δ * A⁻¹) i j * x j = c * ∑ b, δ (A i b) * ν b := congrFun this i
  have h2 : x i = c * ∑ b, A i b * ν b := congrFun e i
  have h3 : δ (∑ b, A i b * ν b) = ∑ b, δ (A i b) * ν b := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [δ.leibniz, hν, smul_zero, zero_add, smul_eq_mul, mul_comm]
  rw [h1, h2, δ.leibniz, h3, smul_eq_mul, smul_eq_mul]
  field_simp
end
theorem transcendence_basis_extraction (S : Set R) (h : adjoin Ω S = ⊤) : ∃ t ⊆ S, IsTranscendenceBasis Ω ((↑) : t → R) := by
  have a : Algebra.IsAlgebraic (adjoin Ω S) R := ⟨fun x => isAlgebraic_algebraMap (⟨x, h.ge trivial⟩ : adjoin Ω S)⟩
  have := IntermediateField.isAlgebraic_adjoin_iff_top.1 a
  exact exists_isTranscendenceBasis_subset S
end derivation_approximation_framework.injective_reindex_bounded_degree
