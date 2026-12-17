module
public import Proofs.graded_submodule_lifts

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main
open MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace covering_data_structure_derivation_height_main

theorem aeval_homogeneous_scaling_valuation_subring_evaluation_bounds {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, total_coeff_degree]
  ring

theorem aeval_composition_graded_lifts_homogeneous {σ τ S : Type} [CommRing S] [Algebra k S] (f : τ → S) (g : σ → MvPolynomial τ k)
    (p : MvPolynomial σ k) : aeval f (aeval g p) = aeval (fun i => aeval f (g i)) p := by
  rw [← AlgHom.comp_apply, comp_aeval]

theorem aeval_quotient_commutes {σ : Type} (J : Ideal (MvPolynomial (Fin (r + 1)) k)) (f : σ → MvPolynomial (Fin (r + 1)) k)
    (p : MvPolynomial σ k) : Ideal.Quotient.mk J (aeval f p) = aeval (fun i => Ideal.Quotient.mk J (f i)) p := by
  rw [← Ideal.Quotient.mkₐ_eq_mk k, ← AlgHom.comp_apply, comp_aeval]

theorem aeval_equal_mod_ideal {R : Type} [CommRing R] [Algebra k R] {x : Fin (r + 1) → R}
    (hx : ∀ j, aeval x (ρ j) = 0) {p q : MvPolynomial (Fin (r + 1)) k} (h : p - q ∈ Ideal.span (Set.range ρ)) :
    aeval x p = aeval x q := by
  have hle : Ideal.span (Set.range ρ) ≤ RingHom.ker (aeval x : MvPolynomial (Fin (r + 1)) k →ₐ[k] R) := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact RingHom.mem_ker.2 (hx j)
  have := RingHom.mem_ker.1 (hle h)
  rwa [map_sub, sub_eq_zero] at this

theorem homogeneous_degree_rewrite_root_height_bounds_3 {σ : Type} {p : MvPolynomial σ k} {m n : ℕ} (h : p.IsHomogeneous m) (e : m = n) :
    p.IsHomogeneous n :=
  e ▸ h

variable (F : covering_data_structure_derivation_height_main ρ)

theorem phi_is_homogeneous_degree_D (d : Fin (F.r₁ + 1)) : (F.Φ d).IsHomogeneous F.D := by
  rw [F.eq_mul d]
  exact homogeneous_degree_rewrite_root_height_bounds_3 ((isHomogeneous_X k (F.local_deriv_bound d)).mul (F.homogeneous_degree d))
    (by have := F.pos; omega)

theorem monomial_homogeneous_degree_D (b l : Fin (r + 1)) :
    (X l * X b ^ (F.D - 1) : MvPolynomial (Fin (r + 1)) k).IsHomogeneous (1 * F.D) := by
  exact homogeneous_degree_rewrite_root_height_bounds_3 ((isHomogeneous_X k l).mul
    (show (X b ^ (F.D - 1) : MvPolynomial (Fin (r + 1)) k).IsHomogeneous (F.D - 1) from isHomogeneous_X_pow _ _))
    (by have := F.pos; omega)

def valuation_eventually_max (b l : Fin (r + 1)) : MvPolynomial (Fin (F.r₁ + 1)) k :=
  (F.homogeneous_preimage_modulo_ideal 1 (F.monomial_homogeneous_degree_D b l)).choose

theorem lifted_monomial_homogeneous (b l : Fin (r + 1)) : (F.valuation_eventually_max b l).IsHomogeneous 1 :=
  (F.homogeneous_preimage_modulo_ideal 1 (F.monomial_homogeneous_degree_D b l)).choose_spec.1

theorem lifted_monomial_approx_mod_ideal (b l : Fin (r + 1)) :
    aeval F.Φ (F.valuation_eventually_max b l) - X l * X b ^ (F.D - 1) ∈ Ideal.span (Set.range ρ) :=
  (F.homogeneous_preimage_modulo_ideal 1 (F.monomial_homogeneous_degree_D b l)).choose_spec.2

def masked_perturbed_ratio_flat_main_constructions (c : Fin (F.r₁ + 1)) : MvPolynomial (Fin (F.r₁ + 1)) k :=
  (F.homogeneous_preimage_modulo_ideal (F.D - 1) ((F.homogeneous_degree c).pow F.D)).choose

theorem lifted_power_homogeneous (c : Fin (F.r₁ + 1)) : (F.masked_perturbed_ratio_flat_main_constructions c).IsHomogeneous (F.D - 1) :=
  (F.homogeneous_preimage_modulo_ideal (F.D - 1) ((F.homogeneous_degree c).pow F.D)).choose_spec.1

theorem lifted_power_approx_mod_ideal (c : Fin (F.r₁ + 1)) :
    aeval F.Φ (F.masked_perturbed_ratio_flat_main_constructions c) - F.product_except_index c ^ F.D ∈ Ideal.span (Set.range ρ) :=
  (F.homogeneous_preimage_modulo_ideal (F.D - 1) ((F.homogeneous_degree c).pow F.D)).choose_spec.2

def mv_polynomial_var_image (c : Fin (F.r₁ + 1)) (l : Fin (r + 1)) : MvPolynomial (Fin (F.r₁ + 1)) k :=
  F.valuation_eventually_max (F.local_deriv_bound c) l * F.masked_perturbed_ratio_flat_main_constructions c

theorem combined_lift_homogeneous (c : Fin (F.r₁ + 1)) (l : Fin (r + 1)) : (F.mv_polynomial_var_image c l).IsHomogeneous F.D := by
  exact homogeneous_degree_rewrite_root_height_bounds_3 ((F.lifted_monomial_homogeneous (F.local_deriv_bound c) l).mul (F.lifted_power_homogeneous c))
    (by have := F.pos; omega)

theorem combined_lift_quotient_eq (c : Fin (F.r₁ + 1)) (l : Fin (r + 1)) :
    Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (aeval F.Φ (F.mv_polynomial_var_image c l)) =
      Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (X l * (X (F.local_deriv_bound c) ^ (F.D - 1) * F.product_except_index c ^ F.D)) := by
  rw [mv_polynomial_var_image, map_mul, map_mul, Ideal.Quotient.eq.2 (F.lifted_monomial_approx_mod_ideal _ l), Ideal.Quotient.eq.2 (F.lifted_power_approx_mod_ideal c),
    ← map_mul, mul_assoc]

theorem combined_lift_approx_mod_ideal (c : Fin (F.r₁ + 1)) (l : Fin (r + 1)) :
    aeval F.Φ (F.mv_polynomial_var_image c l) - X l * (X (F.local_deriv_bound c) ^ (F.D - 1) * F.product_except_index c ^ F.D) ∈ Ideal.span (Set.range ρ) :=
  Ideal.Quotient.eq.1 (F.combined_lift_quotient_eq c l)

abbrev index_type_graded_lifts_homogeneous : Type := Fin (F.r₁ + 1) ⊕ (Fin (F.r₁ + 1) × Fin F.n₀) ⊕ (Fin (F.r₁ + 1) × Fin (F.r₁ + 1))

def constraint_vector : F.index_type_graded_lifts_homogeneous → MvPolynomial (Fin (F.r₁ + 1)) k
  | .inl c => F.valuation_eventually_max (F.local_deriv_bound c) (F.local_deriv_bound c) * F.masked_perturbed_ratio_flat_main_constructions c - X c ^ F.D
  | .inr (.inl (c, j)) => aeval (F.mv_polynomial_var_image c) (ρ (F.eqn j))
  | .inr (.inr (c, d)) => X d * X c ^ (F.D * F.D) - F.valuation_eventually_max (F.local_deriv_bound c) (F.local_deriv_bound c) * aeval (F.mv_polynomial_var_image c) (F.Φ d)

def num_generating_polys : ℕ := Fintype.card F.index_type_graded_lifts_homogeneous

def snoc_relation_lift (i : Fin F.num_generating_polys) : MvPolynomial (Fin (F.r₁ + 1)) k :=
  F.constraint_vector ((Fintype.equivFin F.index_type_graded_lifts_homogeneous).symm i)

theorem exists_homogeneous_component (hρ : abelian_function_data ρ) (i : F.index_type_graded_lifts_homogeneous) : ∃ e, (F.constraint_vector i).IsHomogeneous e := by
  have hD := F.pos
  rcases i with c | ⟨c, j⟩ | ⟨c, d⟩
  · have h1 : (F.valuation_eventually_max (F.local_deriv_bound c) (F.local_deriv_bound c) * F.masked_perturbed_ratio_flat_main_constructions c).IsHomogeneous F.D := by
      convert (F.lifted_monomial_homogeneous _ _).mul (F.lifted_power_homogeneous c) using 1
      omega
    exact ⟨F.D, h1.sub (isHomogeneous_X_pow _ _)⟩
  · obtain ⟨e, he⟩ := hρ (F.eqn j)
    exact ⟨F.D * e, he.aeval _ (F.combined_lift_homogeneous c)⟩
  · exact ⟨1 + F.D * F.D, ((isHomogeneous_X k d).mul (isHomogeneous_X_pow _ _)).sub
      ((F.lifted_monomial_homogeneous _ _).mul ((F.phi_is_homogeneous_degree_D d).aeval _ (F.combined_lift_homogeneous c)))⟩

theorem valuation_preserved_by_map (hρ : abelian_function_data ρ) : abelian_function_data F.snoc_relation_lift :=
  fun i => F.exists_homogeneous_component hρ _

theorem aeval_in_span_of_rho (hρ : abelian_function_data ρ) (i : F.index_type_graded_lifts_homogeneous) :
    aeval F.Φ (F.constraint_vector i) ∈ Ideal.span (Set.range ρ) := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have hl : ∀ b l, Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (aeval F.Φ (F.valuation_eventually_max b l)) =
      Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (X l * X b ^ (F.D - 1)) := fun b l => Ideal.Quotient.eq.2 (F.lifted_monomial_approx_mod_ideal b l)
  have hΦ : ∀ d, Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (F.Φ d) =
      Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (X (F.local_deriv_bound d)) * Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (F.product_except_index d) := fun d => by
    rw [F.eq_mul, map_mul]
  have hsub : ∀ (e : ℕ) (p : MvPolynomial (Fin (r + 1)) k), p.IsHomogeneous e → ∀ c,
      Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (aeval F.Φ (aeval (F.mv_polynomial_var_image c) p)) =
        Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (X (F.local_deriv_bound c) ^ (F.D - 1) * F.product_except_index c ^ F.D) ^ e * Ideal.Quotient.mk (Ideal.span (Set.range ρ)) p := by
    intro e p hp c
    rw [aeval_composition_graded_lifts_homogeneous, aeval_quotient_commutes]
    have : (fun l => Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (aeval F.Φ (F.mv_polynomial_var_image c l))) =
        Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (X (F.local_deriv_bound c) ^ (F.D - 1) * F.product_except_index c ^ F.D) •
          fun l : Fin (r + 1) => Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (X l : MvPolynomial (Fin (r + 1)) k) := by
      funext l
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [F.combined_lift_quotient_eq, map_mul, mul_comm]
    rw [this, aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hp, ← aeval_quotient_commutes, aeval_X_left_apply]
  obtain ⟨D', hD⟩ : ∃ D' : ℕ, F.D = D' + 1 := ⟨F.D - 1, by have := F.pos; omega⟩
  rcases i with c | ⟨c, j⟩ | ⟨c, d⟩
  · simp only [constraint_vector, map_sub, map_mul, map_pow, aeval_X, hl, hΦ,
      Ideal.Quotient.eq.2 (F.lifted_power_approx_mod_ideal c)]
    rw [hD, Nat.add_sub_cancel]
    ring
  · simp only [constraint_vector]
    obtain ⟨e, he⟩ := hρ (F.eqn j)
    rw [hsub e _ he, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_range_self (F.eqn j))), mul_zero]
  · simp only [constraint_vector, map_sub, map_mul, map_pow, aeval_X]
    rw [hsub _ _ (F.phi_is_homogeneous_degree_D d) c]
    simp only [map_mul, map_pow, hl, hΦ]
    rw [hD, Nat.add_sub_cancel]
    ring

def solution_point_data (T : functor_structure ρ) {R : Type} [CommRing R] [Algebra k R] (P : T.tree_truncation_data R) (c : Fin (F.r₁ + 1))
    (z : Fin (F.r₁ + 1) → R) : Prop :=
  z c = 1 ∧ ∃ x u, T.solution_point_data P (F.local_deriv_bound c) x ∧ ∀ d, z d = u * aeval x (F.Φ d)

theorem aeval_vanishes_under_specialization (hρ : abelian_function_data ρ) {T : functor_structure ρ} {R : Type} [CommRing R] [Algebra k R]
    {P : T.tree_truncation_data R} {c : Fin (F.r₁ + 1)} {z : Fin (F.r₁ + 1) → R} (h : F.solution_point_data T P c z) (i : Fin F.num_generating_polys) :
    aeval z (F.snoc_relation_lift i) = 0 := by
  obtain ⟨-, x, u, hx, hz⟩ := h
  obtain ⟨-, h_aeval_zero_26⟩ := T.valuation_condition_equiv_invariance hx
  have hz' : z = u • fun d => aeval x (F.Φ d) := funext fun d => by rw [hz d, Pi.smul_apply, smul_eq_mul]
  obtain ⟨e, he⟩ := F.exists_homogeneous_component hρ ((Fintype.equivFin F.index_type_graded_lifts_homogeneous).symm i)
  change aeval z (F.constraint_vector _) = 0
  rw [hz', aeval_homogeneous_scaling_valuation_subring_evaluation_bounds he, ← aeval_composition_graded_lifts_homogeneous,
    aeval_equal_mod_ideal h_aeval_zero_26 (q := 0) (by rw [sub_zero]; exact F.aeval_in_span_of_rho hρ _), map_zero, mul_zero]

theorem existence_of_specialization_graded_lifts_homogeneous {T : functor_structure ρ} (hT : ∀ j, T.good_parametrization_structure j) {R : Type} [CommRing R] [Algebra k R]
    {c : Fin (F.r₁ + 1)} {z : Fin (F.r₁ + 1) → R} (hc : z c = 1) (hz : ∀ i, aeval z (F.snoc_relation_lift i) = 0) :
    ∃ P, F.solution_point_data T P c z := by
  have hrel : ∀ i, aeval z (F.constraint_vector i) = 0 := fun i => by
    have := hz (Fintype.equivFin F.index_type_graded_lifts_homogeneous i)
    change aeval z (F.constraint_vector ((Fintype.equivFin F.index_type_graded_lifts_homogeneous).symm (Fintype.equivFin F.index_type_graded_lifts_homogeneous i))) = 0 at this
    rwa [Equiv.symm_apply_apply] at this
  have hxb : aeval z (F.mv_polynomial_var_image c (F.local_deriv_bound c)) = 1 := by
    have := hrel (.inl c)
    simp only [constraint_vector, map_sub, map_mul, map_pow, aeval_X, hc, one_pow, sub_eq_zero] at this
    rw [mv_polynomial_var_image, map_mul, this]
  have hx0 : ∀ i, aeval (fun l => aeval z (F.mv_polynomial_var_image c l)) (ρ (F.eqn i)) = 0 := fun i => by
    have := hrel (.inr (.inl (c, i)))
    rwa [constraint_vector, aeval_composition_graded_lifts_homogeneous] at this
  have hx : ∀ j, aeval (fun l => aeval z (F.mv_polynomial_var_image c l)) (ρ j) = 0 := by
    intro j
    have hle : Ideal.span (Set.range fun i => ρ (F.eqn i)) ≤
        RingHom.ker (aeval (fun l => aeval z (F.mv_polynomial_var_image c l)) : MvPolynomial (Fin (r + 1)) k →ₐ[k] R) := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact RingHom.mem_ker.2 (hx0 i)
    exact RingHom.mem_ker.1 (hle (F.mem_span j))
  obtain ⟨P, hP⟩ := T.existence_of_specialization_graded_lifts_homogeneous (hT (F.local_deriv_bound c)) hxb hx
  refine ⟨P, hc, _, aeval z (F.valuation_eventually_max (F.local_deriv_bound c) (F.local_deriv_bound c)), hP, fun d => ?_⟩
  have := hrel (.inr (.inr (c, d)))
  simp only [constraint_vector, map_sub, map_mul, map_pow, aeval_X, hc, one_pow, mul_one, sub_eq_zero] at this
  rw [this, aeval_composition_graded_lifts_homogeneous]

theorem uniqueness_of_specialization_x {T : functor_structure ρ} {R : Type} [CommRing R] [Algebra k R] {P : T.tree_truncation_data R} {c : Fin (F.r₁ + 1)}
    {z : Fin (F.r₁ + 1) → R} {x : Fin (r + 1) → R} {u : R} (hx : T.solution_point_data P (F.local_deriv_bound c) x) (hc : z c = 1)
    (hz : ∀ d, z d = u * aeval x (F.Φ d)) : x = fun l => aeval z (F.mv_polynomial_var_image c l) := by
  obtain ⟨hxb, h_aeval_zero_26⟩ := T.valuation_condition_equiv_invariance hx
  have hz' : z = u • fun d => aeval x (F.Φ d) := funext fun d => by rw [hz d, Pi.smul_apply, smul_eq_mul]
  have hu : u * aeval x (F.product_except_index c) = 1 := by
    have := hz c
    rw [hc, F.eq_mul, map_mul, aeval_X, hxb, one_mul] at this
    exact this.symm
  funext l
  rw [hz', aeval_homogeneous_scaling_valuation_subring_evaluation_bounds (F.combined_lift_homogeneous c l), ← aeval_composition_graded_lifts_homogeneous,
    aeval_equal_mod_ideal h_aeval_zero_26 (F.combined_lift_approx_mod_ideal c l)]
  simp only [map_mul, map_pow, aeval_X, hxb, one_pow, one_mul]
  rw [mul_left_comm, ← mul_pow, hu, one_pow, mul_one]

end covering_data_structure_derivation_height_main
end valuation_height_bounds_3.derivation_height_main
