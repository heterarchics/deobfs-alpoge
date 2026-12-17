module
public import Proofs.derivation_height_nonvanishing
public import Proofs.aeval_homogeneous_eval

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.bounded_dependence_approximation
open MvPolynomial

variable {S : number_field_setup} {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

theorem aeval_homogeneous_scaling_valuation_subring_evaluation_bounds {R T σ : Type} [CommSemiring R] [CommSemiring T] [Algebra R T]
    [Finite σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : T) (x : σ → T) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  have := Fintype.ofFinite σ
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, total_coeff_degree]
  ring

theorem eval_bind_smul_homogeneous {w : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E} {x y : Fin (S.r + 1) → S.E}
    {u : S.E} (h : (fun l => eval x (w l)) = u • y) {F : MvPolynomial (Fin (S.r + 1)) S.E} {d : ℕ}
    (hF : F.IsHomogeneous d) : eval x (bind₁ w F) = u ^ d * eval y F := by
  change aeval x (bind₁ w F) = u ^ d * aeval y F
  have h' : (fun i => aeval x (w i)) = u • y := h
  rw [aeval_bind₁, h', aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hF]

omit [Algebra S.k K] [IsScalarTower S.k S.E K] in
theorem aeval_nested_composition {κ : Type} (c : κ → S.E) (P : MvPolynomial (Fin (S.r + 1) ⊕ κ) ℤ)
    (u : Fin (S.r + 1) → K) :
    aeval u (aeval (Sum.elim X fun i => C (c i)) P : MvPolynomial (Fin (S.r + 1)) S.E) =
      aeval (Sum.elim u fun i => algebraMap S.E K (c i)) P := by
  rw [← AlgHom.restrictScalars_apply ℤ, ← AlgHom.comp_apply, comp_aeval]
  refine congrArg (fun f => aeval f P) (funext fun s => ?_)
  rcases s with i | i <;> simp

variable (S) in
theorem homogeneous_membership_preserved_under_alg_equiv (H : Set (S.G.pointed_stalk_hom S.E)) (f : K →ₐ[S.E] L) {X : S.G.pointed_stalk_hom K} (h : S.vanishing_condition_transcendence_setup H X) :
    S.vanishing_condition_transcendence_setup H (S.G.map S.homogeneous (f.restrictScalars S.k) X) := by
  intro q e hq h_homogeneous_in_set
  have h1 := h q e hq h_homogeneous_in_set
  obtain ⟨u, hu, hrep⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.kernel_eq_image_pi_smul
    (S.G.base_change_map_ideal_hom_spec S.homogeneous (f.restrictScalars S.k) (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation X))
    (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation (S.G.map S.homogeneous (f.restrictScalars S.k) X))
  rw [hrep, aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hq]
  have h2 : aeval (fun l => (f.restrictScalars S.k) (X.1.rep l)) q = f (aeval X.1.rep q) := by
    rw [← AlgHom.comp_apply, comp_aeval]
    rfl
  rw [h2, h1, map_zero, mul_zero]

variable (S) in
theorem const_in_relation_set (H : Set (S.G.pointed_stalk_hom S.E)) {s : S.G.pointed_stalk_hom S.E} (hs : s ∈ H) : S.vanishing_condition_transcendence_setup H (S.const K s) := by
  have h0 : S.vanishing_condition_transcendence_setup H s := fun q e hq h_homogeneous_in_set => h_homogeneous_in_set s hs
  have h1 := homogeneous_membership_preserved_under_alg_equiv S H (Algebra.ofId S.E K) h0
  have h2 : (Algebra.ofId S.E K).restrictScalars S.k = IsScalarTower.toAlgHom S.k S.E K := AlgHom.ext fun _ => rfl
  rwa [h2] at h1

omit [IsScalarTower S.k S.E K] in
theorem divisibility_implies_add_subgroup_membership {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]
    {δ : S.G.pointed_stalk_hom M} {H : AddSubgroup (S.G.pointed_stalk_hom S.E)} (hH : S.frobenius_twisted_vector δ = H) {X : S.G.pointed_stalk_hom K}
    (hX : S.vanishing_condition_transcendence_setup (H : Set (S.G.pointed_stalk_hom S.E)) X) {p : S.G.pointed_stalk_hom S.E} (hp : X.structure_equivalence_under_substitution S.E p) : p ∈ H := by
  have h : S.vanishing_condition_transcendence_setup (S.frobenius_twisted_vector δ) p := fun q e hq h_homogeneous_in_set => hp q e hq (hX q e hq (by rwa [← hH]))
  have h' : p ∈ S.frobenius_twisted_vector δ := (S.equivalence_iff δ p).1 h
  rwa [hH] at h'

variable {x : Fin (S.r + 1) → S.E} {ζ : Fin (S.r + 1) → K} {J : AddSubgroup (S.G.pointed_stalk_hom K × S.G.pointed_stalk_hom S.E)}

theorem const_pair_in_ideal
    (left_kernel_of_one_minus_eps : ∀ (Q : S.G.pointed_stalk_hom K) (a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E),
      Q.compatibility_condition_extension_data_boundedness (fun l => aeval ζ (a l)) → ∀ b, S.ω.Λ b = ∅ → eval x (a b) ≠ 0 →
        ∃ q : S.G.pointed_stalk_hom S.E, q.compatibility_condition_extension_data_boundedness (fun l => eval x (a l)) ∧ (Q, q) ∈ J) (c : S.G.pointed_stalk_hom S.E) :
    (S.const K c, c) ∈ J := by
  obtain ⟨b, hb, hcb⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.representative_satisfies_nonvanishing_condition (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation c)
  have hc : (S.const K c).compatibility_condition_extension_data_boundedness fun l => aeval ζ (C (c.1.rep l)) := by
    simp only [aeval_C]
    exact S.G.base_change_map_ideal_hom_spec S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation c)
  obtain ⟨q, hq, h_mem_15⟩ := left_kernel_of_one_minus_eps _ _ hc b hb (by simpa using hcb)
  have hq' : q.compatibility_condition_extension_data_boundedness c.1.rep := by simpa using hq
  rwa [gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.ext hq' (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation c)] at h_mem_15

omit [IsScalarTower S.k S.E K] in
theorem pair_in_ideal_from_vanishing
    (left_kernel_of_one_minus_eps : ∀ (Q : S.G.pointed_stalk_hom K) (a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E),
      Q.compatibility_condition_extension_data_boundedness (fun l => aeval ζ (a l)) → ∀ b, S.ω.Λ b = ∅ → eval x (a b) ≠ 0 →
        ∃ q : S.G.pointed_stalk_hom S.E, q.compatibility_condition_extension_data_boundedness (fun l => eval x (a l)) ∧ (Q, q) ∈ J)
    {Z : S.G.pointed_stalk_hom K} {p : S.G.pointed_stalk_hom S.E} (morphism_evaluation_at_points : Z.compatibility_condition_extension_data_boundedness ζ) (hp : p.compatibility_condition_extension_data_boundedness x) {o : Fin (S.r + 1)} (hΛ : S.ω.Λ o = ∅)
    (hxo : x o = 1) : (Z, p) ∈ J := by
  obtain ⟨q, hq, h_mem_15⟩ := left_kernel_of_one_minus_eps Z (fun l => X l) (by simpa using morphism_evaluation_at_points) o hΛ (by simp [hxo])
  have hq' : q.compatibility_condition_extension_data_boundedness x := by simpa using hq
  rwa [gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.ext hq' hp] at h_mem_15

end valuation_height_bounds_4.derivation_height_main.bounded_dependence_approximation
