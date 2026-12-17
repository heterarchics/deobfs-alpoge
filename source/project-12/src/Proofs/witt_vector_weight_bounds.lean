module
public import Proofs.witt_vector_coefficients_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.subalgebra_extension_existence.witt_presentation_weight_bounds
open bounded_height_framework.height_bound_implications.subalgebra_extension_existence
open MvPolynomial valuation_weight_filtration entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.height_bound_implications.bounded_pole_structure
open scoped TensorProduct

section weights
variable {σ τ R : Type} [CommRing R]

theorem weight_map_domain_formula (w : τ → ℕ) (f : σ → τ) (a : σ →₀ ℕ) :
    Finsupp.weight w (Finsupp.mapDomain f a) = Finsupp.weight (w ∘ f) a := by
  simp only [Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index (h := fun i c => c • w i) (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  rfl

theorem monomial_weight_bounded {w : σ → ℕ} {N : ℕ} {a : σ →₀ ℕ} (h : Finsupp.weight w a ≤ N) (c : R) :
    mv_polynomial_weight_bounded w N (monomial a c) := fun b hb => by
  classical
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  exact h

theorem rename_preserves_weight_bound {w : τ → ℕ} (f : σ → τ) {N : ℕ} {P : MvPolynomial σ R} (h : mv_polynomial_weight_bounded (w ∘ f) N P) :
    mv_polynomial_weight_bounded w N (rename f P) := by
  rw [P.as_sum, map_sum]
  refine mv_polynomial_weight_bounded.derivation_finite_sum_bound fun b hb => ?_
  rw [rename_monomial]
  exact monomial_weight_bounded (by rw [weight_map_domain_formula]; exact h b hb) _

theorem zero_weight_bound_all_polynomials (P : MvPolynomial σ R) : mv_polynomial_weight_bounded (0 : σ → ℕ) 0 P := fun a _ => by
  simp [Finsupp.weight_apply]

theorem totalDegree_implies_weight_bound {D : ℕ} {P : MvPolynomial σ R} (h : P.totalDegree ≤ D) :
    mv_polynomial_weight_bounded (1 : σ → ℕ) D P := fun b hb => by
  have := (le_totalDegree hb).trans h
  simpa [Finsupp.weight_apply] using this
theorem map_totalDegree_le_witt_presentation_weight_bounds {S : Type} [CommRing S] (f : R →+* S) (P : MvPolynomial σ R) :
    (P.map f).totalDegree ≤ P.totalDegree := Finset.sup_mono (support_map_subset f P)

end weights

section lift
variable {K : Type} [Field K] {R G τ : Type} [CommRing R] [Algebra K R]

theorem lift_polynomial_with_weight_bounds (gen : G → R) (D κ : ℕ) (w : τ → ℕ) (elementary_transform_set : MvPolynomial τ R)
    (hc : ∀ a, elementary_transform_set.coeff a ∈ (restrictTotalDegree G K D).map (aeval gen).toLinearMap) (hw : mv_polynomial_weight_bounded w κ elementary_transform_set) :
    ∃ R' : MvPolynomial (G ⊕ τ) K, mv_polynomial_weight_bounded (Sum.elim 1 0) D R' ∧ mv_polynomial_weight_bounded (Sum.elim 0 w) κ R' ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (y : τ → A),
        aeval (Sum.elim (fun x => f (gen x)) y) R' = eval₂ f.toRingHom y elementary_transform_set := by
  choose L hL h_measure_bound_3 using fun a => Submodule.mem_map.1 (hc a)
  refine ⟨∑ a ∈ elementary_transform_set.support, rename Sum.inl (L a) * rename Sum.inr (monomial a 1), ?_, ?_, ?_⟩
  · refine mv_polynomial_weight_bounded.derivation_finite_sum_bound fun a _ => ?_
    have h1 : mv_polynomial_weight_bounded (Sum.elim (1 : G → ℕ) (0 : τ → ℕ) ∘ Sum.inl) D (L a) := by
      rw [Sum.elim_comp_inl]
      exact totalDegree_implies_weight_bound ((mem_restrictTotalDegree _ _ _).1 (hL a))
    have h2 : mv_polynomial_weight_bounded (Sum.elim (1 : G → ℕ) (0 : τ → ℕ) ∘ Sum.inr) 0 (monomial a (1 : K)) := by
      rw [Sum.elim_comp_inr]
      exact zero_weight_bound_all_polynomials _
    simpa using (rename_preserves_weight_bound Sum.inl h1).mul (rename_preserves_weight_bound Sum.inr h2)
  · refine mv_polynomial_weight_bounded.derivation_finite_sum_bound fun a ha => ?_
    have h1 : mv_polynomial_weight_bounded (Sum.elim (0 : G → ℕ) w ∘ Sum.inl) 0 (L a) := by
      rw [Sum.elim_comp_inl]
      exact zero_weight_bound_all_polynomials _
    have h2 : mv_polynomial_weight_bounded (Sum.elim (0 : G → ℕ) w ∘ Sum.inr) κ (monomial a (1 : K)) := by
      rw [Sum.elim_comp_inr]
      exact monomial_weight_bounded (hw a ha) _
    simpa using (rename_preserves_weight_bound Sum.inl h1).mul (rename_preserves_weight_bound Sum.inr h2)
  · intro A _ _ f y
    rw [eval₂_eq, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, aeval_rename, aeval_rename, Sum.elim_comp_inl, Sum.elim_comp_inr, aeval_monomial, map_one,
      one_mul, ← comp_aeval_apply, ← h_measure_bound_3 a]
    rfl
end lift

section level
variable {p : ℕ} [Fact p.Prime]

theorem truncatedWittVector_truncate_out {S : Type} [CommRing S] {n : ℕ} (x : TruncatedWittVector p n S) :
    WittVector.truncate n x.out = x :=
  TruncatedWittVector.truncateFun_out x

theorem truncatedWittVector_coeff_zero_out {S : Type} [CommRing S] {m : ℕ} (x : TruncatedWittVector p (m + 1) S) :
    x.out.coeff 0 = x.coeff 0 := by
  simpa using TruncatedWittVector.coeff_out x 0

theorem WittVector_truncate_coeff_zero {S : Type} [CommRing S] {m : ℕ} (x : WittVector p S) :
    (WittVector.truncate (m + 1) x).coeff 0 = x.coeff 0 := by
  rw [WittVector.coeff_truncate]
  rfl

variable (p) in
def truncatedWittVector_coeff_zero_ringHom (S : Type) [CommRing S] (m : ℕ) : TruncatedWittVector p (m + 1) S →+* S where
  toFun x := x.coeff 0
  map_one' := by
    rw [← map_one (WittVector.truncate (p := p) (R := S) (m + 1)), WittVector_truncate_coeff_zero, WittVector.one_coeff_zero]
  map_mul' x y := by
    obtain ⟨a, rfl⟩ := WittVector.truncate_surjective (p := p) (R := S) (m + 1) x
    obtain ⟨b, rfl⟩ := WittVector.truncate_surjective (p := p) (R := S) (m + 1) y
    rw [← map_mul, WittVector_truncate_coeff_zero, WittVector_truncate_coeff_zero, WittVector_truncate_coeff_zero, WittVector.mul_coeff_zero]
  map_zero' := TruncatedWittVector.coeff_zero p (m + 1) S 0
  map_add' x y := by
    obtain ⟨a, rfl⟩ := WittVector.truncate_surjective (p := p) (R := S) (m + 1) x
    obtain ⟨b, rfl⟩ := WittVector.truncate_surjective (p := p) (R := S) (m + 1) y
    rw [← map_add, WittVector_truncate_coeff_zero, WittVector_truncate_coeff_zero, WittVector_truncate_coeff_zero, WittVector.add_coeff_zero]
end level

section frames
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
variable {Λ 𝒜 G B : Type} [CommRing Λ] [CommRing 𝒜] [Algebra Λ 𝒜] [Algebra Λ K] {s g ρ : ℕ}

variable (K) in
abbrev include_right_tensor : 𝒜 →ₐ[Λ] K ⊗[Λ] 𝒜 := Algebra.TensorProduct.includeRight

theorem eval2_include_right_eq_aeval {ν : Type} (y : ν → 𝒜) (P : MvPolynomial ν Λ) :
    eval₂ ((algebraMap K (K ⊗[Λ] 𝒜)).comp (algebraMap Λ K)) (fun i => include_right_tensor (Λ := Λ) K (y i)) P = include_right_tensor K (aeval y P) := by
  rw [comp_aeval_apply, aeval_def]
  congr 1

theorem aeval_map_include_right_eq_aeval {ν : Type} (y : ν → 𝒜) (P : MvPolynomial ν Λ) :
    aeval (fun i => include_right_tensor (Λ := Λ) K (y i)) (P.map (algebraMap Λ K)) = include_right_tensor K (aeval y P) := by
  rw [aeval_def, eval₂_map, eval2_include_right_eq_aeval]

theorem witt_eval2_map_eq_aeval (σ : Λ →+* WittVector p K) (hσ : ∀ c, algebraMap Λ K c = (σ c).coeff 0) {ν : Type}
    (y : ν → 𝒜) (P : MvPolynomial ν Λ) :
    eval_constant_coeff p K (fun i => include_right_tensor (Λ := Λ) K (y i)) (P.map σ) = include_right_tensor K (aeval y P) := by
  rw [eval_constant_coeff, eval₂_map, ← eval2_include_right_eq_aeval]
  congr 1
  exact RingHom.ext fun c => by
    show algebraMap K (K ⊗[Λ] 𝒜) ((σ c).coeff 0) = algebraMap K (K ⊗[Λ] 𝒜) (algebraMap Λ K c)
    rw [hσ]

theorem gen_option_elim_commutes (M : jacobian_data_structure Λ 𝒜 s g ρ G B) (β : B) :
    (fun o : Option (Fin s) => o.elim (include_right_tensor (Λ := Λ) K (M.gen (M.fr (M.par β) (M.pos β))))
      fun i => include_right_tensor (Λ := Λ) K (M.gen (M.fr β i))) =
      fun o => include_right_tensor (Λ := Λ) K (M.gen (o.elim (M.fr (M.par β) (M.pos β)) (M.fr β))) := by
  funext o
  cases o <;> rfl

def lift_presentation_to_witt (M : jacobian_data_structure Λ 𝒜 s g ρ G B) (σ : Λ →+* WittVector p K) (hσ : ∀ c, algebraMap Λ K c = (σ c).coeff 0)
    {H : ℕ} (Φ : filtered_ring_structure_witt_verschiebung_filtration K (K ⊗[Λ] 𝒜) s H) (hgen : ∀ x, include_right_tensor K (M.gen x) ∈ Φ.F 1) : tree_data_witt_verschiebung_filtration_2 p K Φ g B where
  ξ β i := include_right_tensor K (M.gen (M.fr β i))
  index_map_x β i := include_right_tensor K (M.gen (M.fr' β i))
  inv β i := ⟨by rw [← map_mul, M.inv, map_one], hgen _, hgen _⟩
  root := M.root
  par := M.par
  rk := M.rk
  relfinrank_le_poly_degree := M.relfinrank_le_poly_degree
  adjoin_single_finite_dim_le_degree := M.adjoin_single_finite_dim_le_degree
  pos := M.pos
  E β h :=
    { i₀ := M.pos β
      P := (M.P β).map σ
      u := include_right_tensor K (M.gen (M.u β))
      u' := include_right_tensor K (M.gen (M.u' β))
      deg := (map_totalDegree_le_witt_presentation_weight_bounds _ _).trans_lt (M.deg β)
      mem := ⟨hgen _, fun _ => hgen _, hgen _, hgen _⟩
      zero := by rw [gen_option_elim_commutes, witt_eval2_map_eq_aeval σ hσ, (M.rel β h).1, map_zero]
      hu := by rw [gen_option_elim_commutes, pderiv_map, witt_eval2_map_eq_aeval σ hσ, ← map_mul, (M.rel β h).2.1, map_one]
      hu' := by rw [gen_option_elim_commutes, pderiv_map, witt_eval2_map_eq_aeval σ hσ, ← map_mul, (M.rel β h).2.2, map_one] }
  step β h := ⟨(M.step β h).1, rfl, fun i hi => by simp only [(M.step β h).2 i hi]⟩
  jac β := include_right_tensor K (M.jac β)
  root_product_eq_one := by rw [M.root_product_eq_one, map_one]
  nonroot_product_relation β h := by
    have key : M.jac β = M.jac (M.par β) * -(M.gen (M.u β) *
        aeval (fun o : Option (Fin s) => M.gen (o.elim (M.fr (M.par β) (M.pos β)) (M.fr β)))
          (pderiv (some (M.pos β)) (M.P β))) := by
      linear_combination (-M.jac β) * (M.rel β h).2.2 +
        aeval (fun o : Option (Fin s) => M.gen (o.elim (M.fr (M.par β) (M.pos β)) (M.fr β)))
          (pderiv (some (M.pos β)) (M.P β)) * M.nonroot_product_relation β h
    show include_right_tensor K (M.jac β) = include_right_tensor K (M.jac (M.par β)) * -(include_right_tensor K (M.gen (M.u β)) *
      eval_constant_coeff p K (fun o : Option (Fin s) => o.elim (include_right_tensor K (M.gen (M.fr (M.par β) (M.pos β))))
        fun i => include_right_tensor K (M.gen (M.fr β i))) (pderiv (some (M.pos β)) ((M.P β).map σ)))
    rw [gen_option_elim_commutes, pderiv_map, witt_eval2_map_eq_aeval σ hσ, key, map_mul, map_neg, map_mul]

theorem alg_hom_lift_equiv_include_right (S : Type) [CommRing S] [Algebra K S] [Algebra Λ S] [IsScalarTower Λ K S]
    (φ : 𝒜 →ₐ[Λ] S) (a : 𝒜) : AlgHom.liftEquiv Λ K 𝒜 S φ (include_right_tensor K a) = φ a := by
  show AlgHom.liftEquiv Λ K 𝒜 S φ ((1 : K) ⊗ₜ[Λ] a) = φ a
  rw [AlgHom.liftEquiv_tmul, one_smul]

def lift_alg_hom_via_witt_truncation (σ : Λ →+* WittVector p K) (hσ : ∀ c, algebraMap Λ K c = (σ c).coeff 0) (S : Type)
    [CommRing S] [Algebra K S] [Algebra Λ S] [IsScalarTower Λ K S] (m : ℕ)
    (χ : 𝒜 →+* TruncatedWittVector p (m + 1) S)
    (hχ : ∀ c, χ (algebraMap Λ 𝒜 c) = WittVector.truncate (m + 1) (WittVector.map (algebraMap K S) (σ c))) :
    𝒜 →ₐ[Λ] S :=
  { (truncatedWittVector_coeff_zero_ringHom p S m).comp χ with
    commutes' := fun c => by
      show truncatedWittVector_coeff_zero_ringHom p S m (χ (algebraMap Λ 𝒜 c)) = algebraMap Λ S c
      rw [hχ, IsScalarTower.algebraMap_apply Λ K S, hσ]
      exact (WittVector_truncate_coeff_zero _).trans (WittVector.map_coeff _ _ _) }

def lift_presentation_to_truncated_witt (M : jacobian_data_structure Λ 𝒜 s g ρ G B) (σ : Λ →+* WittVector p K) (hσ : ∀ c, algebraMap Λ K c = (σ c).coeff 0)
    {H : ℕ} (Φ : filtered_ring_structure_witt_verschiebung_filtration K (K ⊗[Λ] 𝒜) s H) (hgen : ∀ x, include_right_tensor K (M.gen x) ∈ Φ.F 1) (m : ℕ) (S : Type) [CommRing S]
    [Algebra K S] [Algebra Λ S] [IsScalarTower Λ K S] (χ : 𝒜 →+* TruncatedWittVector p (m + 1) S)
    (hχ : ∀ c, χ (algebraMap Λ 𝒜 c) = WittVector.truncate (m + 1) (WittVector.map (algebraMap K S) (σ c))) :
    (lift_presentation_to_witt M σ hσ Φ hgen).main_hypothesis_structure_valuation_geometric_conditions_2 p K m S where
  f := AlgHom.liftEquiv Λ K 𝒜 S (lift_alg_hom_via_witt_truncation σ hσ S m χ hχ)
  x β i := (χ (M.gen (M.fr β i))).out
  tag_of β i := by
    rw [truncatedWittVector_coeff_zero_out]
    exact (alg_hom_lift_equiv_include_right (K := K) S (lift_alg_hom_via_witt_truncation σ hσ S m χ hχ) (M.gen (M.fr β i))).symm
  T_r_determine_point β hβ i hi j _ := by
    show (χ (M.gen (M.fr (M.par β) i))).out.coeff j = (χ (M.gen (M.fr β i))).out.coeff j
    rw [(M.step β hβ).2 i hi]
  rel β h j hj := by
    have h2 : (⇑(WittVector.truncate (m + 1)) ∘ fun o : Option (Fin s) =>
        o.elim ((χ (M.gen (M.fr (M.par β) (M.pos β)))).out) fun i => (χ (M.gen (M.fr β i))).out) =
        ⇑χ ∘ fun o => M.gen (o.elim (M.fr (M.par β) (M.pos β)) (M.fr β)) := by
      funext o
      cases o <;> exact truncatedWittVector_truncate_out _
    have h1 : (WittVector.truncate (m + 1)).comp ((valuation_weight_filtration.subfield_x p K S).comp σ) = χ.comp (algebraMap Λ 𝒜) :=
      RingHom.ext fun c => (hχ c).symm
    have ht : WittVector.truncate (m + 1) (eval_witt_poly p K (fun o : Option (Fin s) =>
        o.elim ((χ (M.gen (M.fr (M.par β) (M.pos β)))).out) fun i => (χ (M.gen (M.fr β i))).out)
        ((M.P β).map σ)) = 0 := by
      rw [eval_witt_poly, eval₂_map, eval₂_comp_left, h1, h2, ← eval₂_comp_left, ← aeval_def, (M.rel β h).1, map_zero]
    have := congrArg (TruncatedWittVector.coeff ⟨j, Nat.lt_succ_of_le hj⟩) ht
    rw [WittVector.coeff_truncate, TruncatedWittVector.coeff_zero] at this
    exact this

theorem hensel_lemma_witt_presentation (M : jacobian_data_structure Λ 𝒜 s g ρ G B) (σ : Λ →+* WittVector p K)
    (hσ : ∀ c, algebraMap Λ K c = (σ c).coeff 0) {H : ℕ} (Φ : filtered_ring_structure_witt_verschiebung_filtration K (K ⊗[Λ] 𝒜) s H)
    (hΦ : ∀ D, Φ.F D = (restrictTotalDegree G K D).map (aeval fun x => include_right_tensor K (M.gen x)).toLinearMap)
    (hgen : ∀ x, include_right_tensor K (M.gen x) ∈ Φ.F 1) {l m D κ κ' : ℕ} (Q : computable_with_exp_bound K fun _ : Fin s => m + 1)
    (q : mv_poly_ring_witt_verschiebung_filtration (K ⊗[Λ] 𝒜) s m) (β : B) {e : Fin s → ℤ} {ε N : ℕ}
    (hQ : ∀ (A : Type) [CommRing A] [Algebra K A] (z : (lift_presentation_to_witt M σ hσ Φ hgen).main_hypothesis_structure_valuation_geometric_conditions_2 p K m A),
      entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.ev K _ (z.x (lift_presentation_to_witt M σ hσ Φ hgen).root) Q =
        z.f ((lift_presentation_to_witt M σ hσ Φ hgen).jac β * ∏ i, (lift_presentation_to_witt M σ hσ Φ hgen).ξ β i) ^ (l * p ^ m) *
          eval₂ z.f.toRingHom (fun v => (z.x β v.1).coeff (v.2 + 1) *
            z.f ((lift_presentation_to_witt M σ hσ Φ hgen).index_map_x β v.1) ^ p ^ (v.2 + 1 : ℕ)) q)
    (hCF : wit_vector_eval_condition p K (Φ.F D) κ q e ε N) (hκ : κ ≤ κ') : M.wit_polynomial_condition p K σ l m D κ' Q β e ε N := by
  obtain ⟨elementary_transform_set, h_transform_set, h_choose_r, h_sign_order_bound⟩ := hCF
  obtain ⟨R', h_lift_weight_2, h_lift_weight, h_lift_2⟩ := lift_polynomial_with_weight_bounds (fun x => include_right_tensor K (M.gen x)) D κ (index_to_nat_witt_coefficient_bounds p) elementary_transform_set
    (fun a => hΦ D ▸ h_transform_set a) h_choose_r
  refine ⟨R', h_lift_weight_2, h_lift_weight.mono hκ, ?_⟩
  intro S _ _ χ u u' t hχ hu ht hx
  letI : Algebra Λ S := ((algebraMap K S).comp (algebraMap Λ K)).toAlgebra
  haveI : IsScalarTower Λ K S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let z := lift_presentation_to_truncated_witt M σ hσ Φ hgen m S χ hχ
  have hf : ∀ a, z.f (include_right_tensor K a) = (χ a).coeff 0 := fun a =>
    alg_hom_lift_equiv_include_right (K := K) S (lift_alg_hom_via_witt_truncation σ hσ S m χ hχ) a
  have hinv : ∀ i, ((χ (M.gen (M.fr β i))).out).coeff 0 * z.f (include_right_tensor K (M.gen (M.fr' β i))) = 1 := fun i => by
    rw [truncatedWittVector_coeff_zero_out, hf]
    show truncatedWittVector_coeff_zero_ringHom p S m (χ _) * truncatedWittVector_coeff_zero_ringHom p S m (χ _) = 1
    rw [← map_mul, ← map_mul, M.inv, map_one, map_one]
  have hxj : ∀ i, ∀ j ≤ m, ((χ (M.gen (M.fr β i))).out * u ^ (-e i).toNat).coeff j =
      (u ^ (e i).toNat * u' i).coeff j := fun i j hj => by
    have h := congrArg (TruncatedWittVector.coeff ⟨j, Nat.lt_succ_of_le hj⟩)
      (show WittVector.truncate (m + 1) ((χ (M.gen (M.fr β i))).out * u ^ (-e i).toNat) =
        WittVector.truncate (m + 1) (u ^ (e i).toNat * u' i) by rw [map_mul, map_pow, truncatedWittVector_truncate_out, hx i])
    rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at h
  have eventually_near_zero := h_sign_order_bound S z.f (fun i => (χ (M.gen (M.fr β i))).out) u' u
    (fun i => z.f (include_right_tensor K (M.gen (M.fr' β i)))) t hinv hu ht hxj
  have h_z_eval : z.f ((lift_presentation_to_witt M σ hσ Φ hgen).jac β * ∏ i, (lift_presentation_to_witt M σ hσ Φ hgen).ξ β i) = (χ (M.jac_times_prod β)).coeff 0 := by
    rw [← hf]
    show z.f (include_right_tensor K (M.jac β) * ∏ i, include_right_tensor K (M.gen (M.fr β i))) = z.f (include_right_tensor K (M.jac β * ∏ i, M.gen (M.fr β i)))
    rw [map_mul (include_right_tensor K), map_prod]
  have h_eventually_eq : entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.ev K _ (fun i => (χ (M.gen (M.fr M.root i))).out) Q =
      (χ (M.jac_times_prod β)).coeff 0 ^ (l * p ^ m) * eval₂ z.f.toRingHom (fun v => ((χ (M.gen (M.fr β v.1))).out).coeff (v.2 + 1) *
        z.f (include_right_tensor K (M.gen (M.fr' β v.1))) ^ p ^ (v.2 + 1 : ℕ)) q := by
    rw [← h_z_eval]
    exact hQ S z
  have hG : (fun a => (χ (M.gen a)).coeff 0) = fun a => z.f (include_right_tensor K (M.gen a)) := funext fun a => (hf _).symm
  rw [h_eventually_eq, hG, h_lift_2 S z.f (witt_coeff_extraction_witt_coefficient_bounds p u u' t), ← eventually_near_zero]
  ring

end frames

theorem _root_.bounded_height_framework.height_bound_implications.subalgebra_extension_existence.witt_vector_exists : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], main_theorem_hypothesis_chain_witt_coefficient_bounds p K := by
  intro p _ K _ _ h_intro_22 h_nonzero_degree_zero h_main_hypothesis_5 h_extra_hypothesis_4 h_param_2 Λ 𝒜 G B _ _ _ _ _ s g ρ l c' M σ hs hl hc'
  letI : Algebra Λ K := ((WittVector.constantCoeff (p := p) (R := K)).comp σ).toAlgebra
  have hσ : ∀ c, algebraMap Λ K c = (σ c).coeff 0 := fun _ => rfl
  have hg : 0 < g := Nat.lt_of_le_of_lt (Nat.zero_le _) (M.deg M.root)
  obtain ⟨Φ, hΦ⟩ := h_param_2 s g ρ (K ⊗[Λ] 𝒜) G (fun i => include_right_tensor K (M.gen (M.fr M.root i))) (fun x => include_right_tensor K (M.gen x))
    (M.δ.map (algebraMap Λ K)) (fun a => include_right_tensor K (M.ω a)) (by rw [M.omega_zero_eq_one, map_one])
    (by rw [aeval_map_include_right_eq_aeval]; exact M.is_unit_and_deg.1.map _)
    ((map_totalDegree_le_witt_presentation_weight_bounds _ _).trans M.is_unit_and_deg.2) hg (fun x a => by
      obtain ⟨μ, hμ, heq⟩ := M.table x a
      refine ⟨fun b => (μ b).map (algebraMap Λ K),
        fun b => (map_totalDegree_le_witt_presentation_weight_bounds _ _).trans (hμ b), ?_⟩
      simp only [aeval_map_include_right_eq_aeval]
      rw [← map_mul, ← map_mul, heq, map_sum]
      simp only [map_mul])
  have hgen : ∀ x, include_right_tensor K (M.gen x) ∈ Φ.F 1 := fun x => by
    rw [hΦ]
    exact ⟨X x, (mem_restrictTotalDegree _ _ _).2 (by rw [totalDegree_X]), by simp⟩
  obtain ⟨Q, q, h_log_height_nonneg_2, h_aeval_bound, hq, homogeneous_form_eval_diophantine_approximation_main_2⟩ := h_intro_22 s g ((ρ + 1) * g ^ s) l c' B (K ⊗[Λ] 𝒜) Φ (lift_presentation_to_witt M σ hσ Φ hgen) hs hg
    (by positivity) hl hc'
  refine ⟨Q, h_log_height_nonneg_2, h_aeval_bound, fun β => ?_⟩
  obtain ⟨hqc, hqW, hq_remaining⟩ := hq β
  have eval_diophantine_fn := fun (A : Type) [CommRing A] [Algebra K A] (z : (lift_presentation_to_witt M σ hσ Φ hgen).main_hypothesis_structure_valuation_geometric_conditions_2 p K (2 ^ l) A) => homogeneous_form_eval_diophantine_approximation_main_2 A z β
  refine ⟨hensel_lemma_witt_presentation M σ hσ Φ hΦ hgen Q (q β) β eval_diophantine_fn (h_nonzero_degree_zero _ s _ _ _ (q β) hqc hqW) ?_,
    fun e he => ?_, fun e => hensel_lemma_witt_presentation M σ hσ Φ hΦ hgen Q (q β) β eval_diophantine_fn
      (h_extra_hypothesis_4 _ s _ _ _ (q β) hqc hqW e) ?_⟩
  · nlinarith [Nat.zero_le ((2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l)]
  · obtain ⟨i₀, hi₀⟩ := he
    have h := h_main_hypothesis_5 _ s _ _ _ (q β) hqc hqW e i₀ _ hi₀ (hq_remaining e i₀)
    have exists_orthogonal_nilpotent_element : ∀ a b c : ℕ, min (a * c) (b * c) = min a b * c := fun a b c => by
      rcases le_total a b with hab | hab
      · rw [min_eq_left hab, min_eq_left (Nat.mul_le_mul_right c hab)]
      · rw [min_eq_right hab, min_eq_right (Nat.mul_le_mul_right c hab)]
    rw [exists_orthogonal_nilpotent_element] at h
    exact hensel_lemma_witt_presentation M σ hσ Φ hΦ hgen Q (q β) β eval_diophantine_fn h (le_of_eq (by ring))
  · nlinarith [Nat.zero_le ((2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l)]

end bounded_height_framework.height_bound_implications.subalgebra_extension_existence.witt_presentation_weight_bounds
