import Proofs.hensel_lifting_filtration

noncomputable section

namespace multivariate_polynomial_homogeneous.hensel_lifting_filtration
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

private theorem evaluation_extension_formula {p : ℕ} [Fact p.Prime] {K ζ : Type} [Field K] [CharP K p]
    {n k : ℕ} {R : number_field_height_closure.witt_polynomial_ring K n ζ} {R' : number_field_height_closure.witt_polynomial_ring K n (Option ζ)}
    (homogeneous_form_eval_diophantine_approximation_main_2 : ∀ (S : Type) [Field S] [Algebra K S] (x : witt_vector_family p (Option ζ) S) (y : witt_vector_family p ζ S),
      (x none).coeff 0 ≠ 0 → (∀ w, x (some w) = x none * y w) →
        ev K _ x R' = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R)
    {A : Type} [CommRing A] [IsDomain A] [Algebra K A] (x : witt_vector_family p (Option ζ) A) (y : witt_vector_family p ζ A)
    (h0 : (x none).coeff 0 ≠ 0) (hx : ∀ w, x (some w) = x none * y w) :
    ev K _ x R' = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R := by
  let φ : A →ₐ[K] FractionRing A := IsScalarTower.toAlgHom K A (FractionRing A)
  have hφ : Function.Injective φ := IsFractionRing.injective A (FractionRing A)
  have hc : ((witt_vector_family.map (φ : A →+* FractionRing A) x) none).coeff 0 = φ ((x none).coeff 0) :=
    WittVector.map_coeff _ _ _
  apply hφ
  rw [ev_map_commute, homogeneous_form_eval_diophantine_approximation_main_2, hc, map_mul, map_pow, map_pow, ev_map_commute]
  · rwa [hc, map_ne_zero_iff _ hφ]
  · intro w
    simp only [witt_vector_family.map, hx, map_mul]

theorem witt_frobenius_like_map (wit_vector_main_result : number_field_height_closure.algebraic_hypotheses) : norm_extension_property := by
  intro p _ K ζ _ _ _ n k R hn hR
  obtain ⟨R', total_coeff_degree, -, homogeneous_form_eval_diophantine_approximation_main_2⟩ := (wit_vector_main_result p K n).2.2.2.2 k R hn hR
  refine ⟨R', total_coeff_degree, fun S _ _ x y => ?_⟩
  let u : witt_vector_family p (Option ζ) (number_field_height_closure.witt_polynomial_ring K n (Option ζ)) := teichm_ller_lift p (fun _ => n) K
  let v : witt_vector_family p ζ (number_field_height_closure.witt_polynomial_ring K n (Option ζ)) := fun w => u (some w)
  let u' : witt_vector_family p (Option ζ) (number_field_height_closure.witt_polynomial_ring K n (Option ζ)) :=
      fun o => o.elim (u none) (u none * v ·)
  have hu0 : (u none).coeff 0 = X (⟨(none, 0), hn⟩ : tree_node_tree_pullback_submodule fun _ : Option ζ => n) := by
    simp [u, teichm_ller_lift, WittVector.coeff_mk, hn]
    rfl
  have key : ev K _ u' R' = ((u none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ v R :=
    evaluation_extension_formula homogeneous_form_eval_diophantine_approximation_main_2 u' v (hu0 ▸ X_ne_zero _) fun _ => rfl
  let z : witt_vector_family p (Option ζ) S := fun o => o.elim x y
  let ψ := ev K (fun _ : Option ζ => n) z
  have hu (o : Option ζ) : WittVector.truncate n (WittVector.map (ψ : _ →+* S) (u o)) =
      WittVector.truncate n (z o) :=
    truncate_map_ev_teichmuller (K := K) (dep := fun _ => n) z o
  have hx : ev K _ (fun o : Option ζ => o.elim 1 y * x) R' = ψ (ev K _ u' R') := by
    rw [ev_map_commute]
    refine congrArg
        (fun f : number_field_height_closure.witt_polynomial_ring K n (Option ζ) →ₐ[K] S => f R') (ev_witt_truncation_invariant fun o => ?_)
    cases o with
    | none => exact (congrArg (WittVector.truncate n) (one_mul x)).trans (hu none).symm
    | some w =>
      change _ = WittVector.truncate n (WittVector.map (ψ : _ →+* S) (u none * u (some w)))
      rw [map_mul, map_mul, map_mul, hu none, hu (some w)]
      exact mul_comm _ _
  have hy : ev K _ (witt_vector_family.map (ψ : _ →+* S) v) R = ev K _ y R :=
    congrArg (fun f : number_field_height_closure.witt_polynomial_ring K n ζ →ₐ[K] S => f R) (ev_witt_truncation_invariant fun w => hu (some w))
  have hψ : ψ ((u none).coeff 0) = x.coeff 0 := by
    rw [hu0]
    exact ev_witt_X_is_coeff z _
  rw [hx, key, map_mul, map_pow, map_pow, ev_map_commute, hy, hψ]

end multivariate_polynomial_homogeneous.hensel_lifting_filtration
