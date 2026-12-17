import Proofs.substituted_poly_filtration
import Proofs.charpoly_height_closure

noncomputable section

namespace multivariate_polynomial_homogeneous.substitution_coefficient_estimates

open MvPolynomial number_field_height_closure

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

def tree_recursive_evaluation {R : Type} [CommRing R] [Algebra K R] {s H g m : ℕ}
    {Φ : filtered_ring K R s H} {B : Type} [DecidableEq B] (𝒯 : jacobi_tree p K Φ g B)
    (η : B → Fin m → mv_polynomial_indexed R s m) (N : ℕ) (Q₀ : mv_polynomial_indexed R s m) :
    ℕ → B → mv_polynomial_indexed R s m
  | 0, _ => Q₀
  | n + 1, β => if h : β = 𝒯.root then Q₀ else
      up_succ_decomposition_operator_norm_indicator_properties (𝒯.pos β) (η β) (𝒯.exchange β h).implicit_function_jacobian_none N
        (tree_recursive_evaluation 𝒯 η N Q₀ n (𝒯.parent β))

variable {p K} {R : Type} [CommRing R] [Algebra K R] {s H g m : ℕ}
  {Φ : filtered_ring K R s H} {B : Type} [DecidableEq B] (𝒯 : jacobi_tree p K Φ g B)
  (η : B → Fin m → mv_polynomial_indexed R s m) (N : ℕ)

omit [CharP K p] [DecidableEq B] in
private theorem depth_zero_is_root {β : B} (h : 𝒯.depth β = 0) : β = 𝒯.root := by
  by_contra hβ
  have := (𝒯.step β hβ).1
  omega

omit [CharP K p] in
theorem eval_at_root_is_base (Q₀ : mv_polynomial_indexed R s m) (n : ℕ) :
    tree_recursive_evaluation p K 𝒯 η N Q₀ n 𝒯.root = Q₀ := by
  cases n <;> simp [tree_recursive_evaluation]

omit [CharP K p] in
private theorem eval_succ_unfold (Q₀ : mv_polynomial_indexed R s m) (n : ℕ) {β : B}
    (h : β ≠ 𝒯.root) :
    tree_recursive_evaluation p K 𝒯 η N Q₀ (n + 1) β =
      up_succ_decomposition_operator_norm_indicator_properties (𝒯.pos β) (η β) (𝒯.exchange β h).implicit_function_jacobian_none N
        (tree_recursive_evaluation p K 𝒯 η N Q₀ n (𝒯.parent β)) := by
  simp [tree_recursive_evaluation, h]

omit [CharP K p] in
theorem eval_is_linear_map (n : ℕ) (β : B) :
    ∃ L : mv_polynomial_indexed R s m →ₗ[R] mv_polynomial_indexed R s m, ∀ Q₀,
      tree_recursive_evaluation p K 𝒯 η N Q₀ n β = L Q₀ := by
  induction n generalizing β with
  | zero => exact ⟨LinearMap.id, fun _ => rfl⟩
  | succ n ih =>
    by_cases h : β = 𝒯.root
    · exact ⟨LinearMap.id, fun Q₀ => by rw [h, eval_at_root_is_base]; rfl⟩
    obtain ⟨L, hL⟩ := ih (𝒯.parent β)
    refine ⟨LinearMap.mulLeft R (C ((𝒯.exchange β h).implicit_function_jacobian_none ^ N)) ∘ₗ
      (aeval fun v : Fin s × Fin m => if v.1 = 𝒯.pos β then η β v.2 else X v).toLinearMap ∘ₗ L,
      fun Q₀ => ?_⟩
    rw [eval_succ_unfold 𝒯 η N Q₀ n h, hL]
    rfl

omit [CharP K p] in
private theorem eval_stable_past_depth (Q₀ : mv_polynomial_indexed R s m) {n n' : ℕ} {β : B}
    (hn : 𝒯.depth β ≤ n) (hn' : 𝒯.depth β ≤ n') :
    tree_recursive_evaluation p K 𝒯 η N Q₀ n β = tree_recursive_evaluation p K 𝒯 η N Q₀ n' β := by
  induction n generalizing n' β with
  | zero =>
    rw [depth_zero_is_root 𝒯 (Nat.le_zero.1 hn)]
    cases n' <;> simp [tree_recursive_evaluation]
  | succ n ih =>
    by_cases h : β = 𝒯.root
    · subst h
      cases n' <;> simp [tree_recursive_evaluation]
    have hlt := (𝒯.step β h).1
    obtain ⟨k, rfl⟩ : ∃ k, n' = k + 1 := ⟨n' - 1, by omega⟩
    rw [eval_succ_unfold 𝒯 η N Q₀ n h, eval_succ_unfold 𝒯 η N Q₀ k h,
      ih (n' := k) (β := 𝒯.parent β) (by omega) (by omega)]

omit [CharP K p] in
theorem witt_vector_exchange_recursive_coeff (Q₀ : mv_polynomial_indexed R s m) {β : B} (h : β ≠ 𝒯.root) :
    tree_recursive_evaluation p K 𝒯 η N Q₀ (𝒯.depth β) β =
      up_succ_decomposition_operator_norm_indicator_properties (𝒯.pos β) (η β) (𝒯.exchange β h).implicit_function_jacobian_none N
      (tree_recursive_evaluation p K 𝒯 η N Q₀ (𝒯.depth (𝒯.parent β)) (𝒯.parent β)) := by
  have hlt := (𝒯.step β h).1
  obtain ⟨r, hr⟩ : ∃ r, 𝒯.depth β = r + 1 := ⟨𝒯.depth β - 1, by omega⟩
  rw [hr, eval_succ_unfold 𝒯 η N Q₀ r h,
    eval_stable_past_depth 𝒯 η N Q₀ (n := r) (n' := 𝒯.depth (𝒯.parent β)) (by omega) le_rfl]

theorem witt_vector_eval_jacobi_factorization
    (hη : ∀ β (h : β ≠ 𝒯.root) (A : Type) [CommRing A] [Algebra K A] (f : R →ₐ[K] A)
      (Y : WittVector p A) (x : Fin s → WittVector p A),
      Y.coeff 0 = f (𝒯.ξ (𝒯.parent β) (𝒯.pos β)) →
      (∀ i, (x i).coeff 0 = f (𝒯.ξ β i)) →
      (∀ j ≤ m, (eval_witt_vector_poly p K
          (fun o : Option (Fin s) => o.elim Y x) (𝒯.exchange β h).P).coeff j = 0) →
      ∀ j : Fin m, Y.coeff ((j : ℕ) + 1) =
        eval₂ f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) (η β j))
    (Q₀ : mv_polynomial_indexed R s m) (A : Type) [CommRing A] [Algebra K A]
    (z : 𝒯.jacobi_tree_truncation p K m A) (β : B) :
    eval₂ z.f.toRingHom (fun v => (z.x 𝒯.root v.1).coeff ((v.2 : ℕ) + 1)) Q₀ =
      z.f (𝒯.jac β) ^ N * eval₂ z.f.toRingHom (fun v => (z.x β v.1).coeff ((v.2 : ℕ) + 1))
        (tree_recursive_evaluation p K 𝒯 η N Q₀ (𝒯.depth β) β) := by
  induction hn : 𝒯.depth β using Nat.strong_induction_on generalizing β with
  | _ n ih =>
  subst hn
  by_cases hr : β = 𝒯.root
  · subst hr
    simp [eval_at_root_is_base, 𝒯.root_product_eq_one]
  have h_frobenius_lifting : (fun v : Fin s × Fin m => eval₂ z.f.toRingHom
      (fun v => (z.x β v.1).coeff ((v.2 : ℕ) + 1))
      (if v.1 = 𝒯.pos β then η β v.2 else X v)) =
      fun v => (z.x (𝒯.parent β) v.1).coeff ((v.2 : ℕ) + 1) := by
    funext v
    split_ifs with boolean_component_weight
    · rw [boolean_component_weight]
      exact (hη β hr A z.f _ _ (z.coeff_zero _ _) (z.coeff_zero β) (z.eval_witt_bound β hr)
          v.2).symm
    · rw [eval₂_X]
      exact (z.coeff_eq β hr v.1 boolean_component_weight _ v.2.isLt).symm
  have m_le_m_sq : z.f (𝒯.exchange β hr).implicit_function_jacobian_i0 ^ N * z.f (𝒯.exchange β hr).implicit_function_jacobian_none ^ N
      = 1 := by
    rw [← mul_pow, ← map_mul, components_product_eq_one, map_one, one_pow]
  have h_alg_indep_b := eval₂Hom_bind₁ z.f.toRingHom (fun v => (z.x β v.1).coeff ((v.2 : ℕ) + 1))
    (fun v : Fin s × Fin m => if v.1 = 𝒯.pos β then η β v.2 else X v)
    (tree_recursive_evaluation p K 𝒯 η N Q₀ (𝒯.depth (𝒯.parent β)) (𝒯.parent β))
  simp only [coe_eval₂Hom] at h_alg_indep_b
  rw [witt_vector_exchange_recursive_coeff 𝒯 η N Q₀ hr, up_succ_decomposition_operator_norm_indicator_properties, eval₂_mul, eval₂_C, aeval_eq_bind₁, h_alg_indep_b, h_frobenius_lifting,
    𝒯.nonroot_product_relation β hr, map_mul, mul_pow,
    ih _ (𝒯.step β hr).1 (𝒯.parent β) rfl, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow]
  linear_combination (-(z.f (𝒯.jac (𝒯.parent β)) ^ N * eval₂ (z.f : R →+* A)
    (fun v => (z.x (𝒯.parent β) v.1).coeff ((v.2 : ℕ) + 1))
    (tree_recursive_evaluation p K 𝒯 η N Q₀ (𝒯.depth (𝒯.parent β)) (𝒯.parent β)))) * m_le_m_sq

end multivariate_polynomial_homogeneous.substitution_coefficient_estimates
