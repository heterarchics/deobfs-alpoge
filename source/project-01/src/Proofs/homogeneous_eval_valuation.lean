import Proofs.irreducibility_framework

set_option autoImplicit false

noncomputable section

open MvPolynomial derivation_frame_existence

namespace ideal_saturation_main_theorems.bounded_growth_valuation_subring

section
variable {σ : monomial_kind} {k E L A A₀ J J' : Type} [Field k] [Field E] [Field L] [Algebra k L] [Algebra E L] [CommRing A] [CommRing A₀] {a b p : ℕ}
  {v : A →+* E} {G' : J' → exponential_map_posdef σ.N' A} {P : algebraic_patch_data σ A} {γ : atom_collection σ.N σ.n a E} {l₀ : Fin σ.N} {S₀ : Fin σ.n → Fin σ.N}
  {x : Fin σ.r → Fin σ.N → L} {D : Fin p ⊕ Fin σ.r × Fin σ.n → Derivation k L L} {ω : L} {z : Fin σ.N' → L}

theorem aeval_map_eval2_commute {N : ℕ} (v : A →+* E) (z : Fin N → L) (f : exponential_map_posdef N A) : aeval z (map v f) = eval₂ ((algebraMap E L).comp v) z f := by
  rw [aeval_def, eval₂_map]

variable (pa : auxiliary_solution_structure b (span_2 v G') (P.span_2 v) γ l₀ S₀ x D ω z)
include pa

theorem homogeneous_components_property (inj : Function.Injective v) (β : Fin σ.q) : (P.h β).IsHomogeneous σ.e ∧ (P.u β).IsHomogeneous σ.e ∧
    ∀ i, P.ψ β i (σ.l β i) = P.h β ∧ ∀ j, (P.ψ β i j).IsHomogeneous σ.e :=
  ⟨.of_map inj (pa.hom β).1, .of_map inj (pa.hom β).2.1, fun i => ⟨map_injective _ inj ((pa.hom β).2.2 i).1, fun j => .of_map inj (((pa.hom β).2.2 i).2 j)⟩⟩

theorem vanishing_transfer_bounded_growth_valuation_subring [IsDomain A] [Fintype J'] (vanishing_lifting : coeff_in_support_range) (inj : Function.Injective v) {c : ℕ} (sum_is_type_fn : strong_effective_nullstellensatz_c c G') (φ : A →+* ℂ) (w : Fin σ.N' → ℂ)
    (on : is_pull_family (gen G') φ w) (f : exponential_map_posdef σ.N' A) (d : ℕ) (h : f.IsHomogeneous d) (e : eval₂ ((algebraMap E L).comp v) z f = 0) : eval₂ φ w f = 0 :=
  vanishing_lifting σ.N' c A E J' v G' f inj sum_is_type_fn ((pa.build_monic_poly.2 _ d (h.map _)).2 ((aeval_map_eval2_commute v z f).trans e)) ℂ φ w on

theorem scaled_vector_eval_ratio (β : Fin σ.q) (i : Fin σ.r) (s : Fin σ.N) : ((x i (σ.l β i))⁻¹ • x i) s =
    eval₂ ((algebraMap E L).comp v) z (P.ψ β i s) / eval₂ ((algebraMap E L).comp v) z (P.h β) := by
  rw [← (pa.val β).2.1 i, ← eval₂_map, ← eval₂_map]
  rfl

theorem product_eval_identity_bounded_growth_valuation_subring {v₀ : A₀ →+* E} {γ₀ : atom_collection σ.N σ.n a A₀} (hγ : ∀ l S, map v₀ (γ₀ l S) = γ l S) (β : Fin σ.q) (l' : Fin σ.r → Fin σ.N)
    (h : ∀ i, ((x i (σ.l β i))⁻¹ • x i) (l' i) ≠ 0) :
    (eval₂ ((algebraMap E L).comp v) z (P.u β) / eval₂ ((algebraMap E L).comp v) z (P.h β)) ^ a *
      ∏ i, eval₂ ((algebraMap E L).comp v₀) ((x i (σ.l β i))⁻¹ • x i) (norm_tuple γ₀ (σ.l β i) (σ.S β i)) / ((x i (σ.l β i))⁻¹ • x i) (l' i) ^ b =
        ω ^ a * ∏ i, aeval (x i) (norm_tuple γ l₀ S₀) / x i (l' i) ^ b := by
  have bound_g_by_beta_J : (aeval z (map v (P.u β)) / aeval z (map v (P.h β))) ^ a * _ = _ := (pa.val β).2.2.2
  have e : ∀ i, aeval ((P.span_2 v).scaled_y0 (algebraMap E L) β z i) (norm_tuple γ (σ.l β i) (σ.S β i)) =
      eval₂ ((algebraMap E L).comp v₀) ((x i (σ.l β i))⁻¹ • x i) (norm_tuple γ₀ (σ.l β i) (σ.S β i)) := fun i => by
    rw [(pa.val β).2.1 i, norm_tuple, norm_tuple, ← hγ, aeval_map_eval2_commute]
  rw [aeval_map_eval2_commute, aeval_map_eval2_commute, Finset.prod_congr rfl fun i _ => e i] at bound_g_by_beta_J
  rw [Finset.prod_div_distrib, ← mul_div_assoc, bound_g_by_beta_J, mul_div_assoc, ← Finset.prod_div_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [div_div, ← mul_pow, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ (inv_eq_zero.not.1 (left_ne_zero_of_mul (h i)))]

end

theorem hom_to_matroid {k E : Type} [Field k] [Field E] [Algebra k E] {m : ℕ} {y : Fin m → E} {A₀ A : Subalgebra k E} (g : A₀ = Algebra.adjoin k (Set.range y))
    {y₁ : Fin m → A} (hy : ∀ i, (y₁ i : E) = y i) : ∃ ι : A₀ →+* A, (A.val : A →+* E).comp ι = A₀.val ∧ ∀ c, ∃ F : MvPolynomial (Fin m) k, ι c = aeval y₁ F := by
  have le : A₀ ≤ A := g.le.trans (Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; rw [← hy i]; exact (y₁ i).2))
  refine ⟨Subalgebra.inclusion le, RingHom.ext fun _ => rfl, fun c => ?_⟩
  obtain ⟨F, hF⟩ := (AlgHom.mem_range _).1 ((Algebra.adjoin_range_eq_range_aeval k y).le (g.le c.2))
  refine ⟨F, Subtype.ext (hF.symm.trans ?_)⟩
  rw [← funext hy]
  exact (comp_aeval_apply _ A.val F).symm

theorem omega_power_in_valuation_ring {k E L J : Type} [Field k] [Field E] [Field L] [Algebra k E] [Algebra k L] [Algebra E L] [IsScalarTower k E L] {N n a r m b κ p : ℕ}
    {τ : Fin p → E} {y : Fin m → E} {G : J → exponential_map_posdef N E} {γ : atom_collection N n a E} {l : Fin N} {S : Fin n → Fin N} {x : Fin r → Fin N → L}
    {D : Fin p ⊕ Fin r × Fin n → Derivation k L L} {ω : L} (modified_energy_functional : transcendence_structure_ideal_saturation_main_theorems b κ τ y G γ l S x D ω) {A₀ : Subalgebra k E}
    (g : A₀ = Algebra.adjoin k (Set.range y)) (t : Fin r → L) (l' : Fin r → Fin N) (O : ValuationSubring L)
    (hc : ∀ c, (algebraMap E L).comp (A₀.val : A₀ →+* E) c ∈ O) (hx : ∀ i, (t i • x i) (l' i) ≠ 0 ∧ ∀ q, (t i • x i) q / (t i • x i) (l' i) ∈ O) :
    ω ^ a * ∏ i, aeval (x i) (norm_tuple γ l S) / x i (l' i) ^ b ∈ O := by
  refine modified_energy_functional.int O l' (fun c => ?_) (fun i => hc ⟨y i, g.ge (Algebra.subset_adjoin ⟨i, rfl⟩)⟩) fun i => ⟨right_ne_zero_of_mul (hx i).1, fun s => ?_⟩
  · rw [IsScalarTower.algebraMap_apply k E L]
    exact hc (algebraMap k A₀ c)
  · rw [← mul_div_mul_left _ _ (left_ne_zero_of_mul (hx i).1)]
    exact (hx i).2 s

end ideal_saturation_main_theorems.bounded_growth_valuation_subring
