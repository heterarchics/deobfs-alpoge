module
public import Proofs.ramification_galois_descent
public import Proofs.equivalence_specialization
public import Proofs.derivation_extension_kernel

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open MvPolynomial gluing_data_structure_derivation_height_main

namespace torsion_finite_condition
variable (S : number_field_setup)

def lift_preservation_proofs (T : Set (S.G.pointed_stalk_hom S.E)) (o : Fin (S.r + 1)) (I : Ideal (MvPolynomial (Fin (S.r + 1)) S.E)) :
    Set (S.G.pointed_stalk_hom S.E) :=
  {p | p ∈ T ∧ ∃ x, p.compatibility_condition_extension_data_boundedness x ∧ x o = 1 ∧ ∀ q ∈ I, eval x q = 0}

theorem fiber_finiteness_fiber_finiteness_via_prime_ideals (T : Set (S.G.pointed_stalk_hom S.E)) (o : Fin (S.r + 1))
    (reduce_polynomial_identity_to_S : ∀ I : Ideal (MvPolynomial (Fin (S.r + 1)) S.E), I.IsPrime →
      (∀ q, (∀ p x, p ∈ T → p.compatibility_condition_extension_data_boundedness x → x o = 1 → (∀ q' ∈ I, eval x q' = 0) → eval x q = 0) → q ∈ I) →
      (lift_preservation_proofs S T o I).Finite) (I : Ideal (MvPolynomial (Fin (S.r + 1)) S.E)) : (lift_preservation_proofs S T o I).Finite := by
  classical
  induction I using IsNoetherian.induction with
  | hgt I IH =>
  let J : Ideal (MvPolynomial (Fin (S.r + 1)) S.E) := ⨅ (x : Fin (S.r + 1) → S.E)
    (_ : ∃ p, p ∈ T ∧ p.compatibility_condition_extension_data_boundedness x ∧ x o = 1 ∧ ∀ q ∈ I, eval x q = 0), RingHom.ker (eval x)
  have left_kernel_of_one_minus_eps : ∀ q, q ∈ J ↔ ∀ p x, p ∈ T → p.compatibility_condition_extension_data_boundedness x → x o = 1 → (∀ q' ∈ I, eval x q' = 0) → eval x q = 0 := by
    intro q
    simp only [J, Submodule.mem_iInf, RingHom.mem_ker]
    constructor
    · intro h p x h1 h3 h4 h5
      exact h x ⟨p, h1, h3, h4, h5⟩
    · rintro h x ⟨p, h1, h3, h4, h5⟩
      exact h p x h1 h3 h4 h5
  have hIJ : I ≤ J := fun q hq => (left_kernel_of_one_minus_eps q).2 fun p x _ _ _ h5 => h5 q hq
  rcases hIJ.lt_or_eq with hlt | heq
  · refine (IH J hlt).subset ?_
    rintro p ⟨h1, x, h3, h4, h5⟩
    exact ⟨h1, x, h3, h4, fun q hq => (left_kernel_of_one_minus_eps q).1 hq p x h1 h3 h4 h5⟩
  have h_homogeneous_in_set : ∀ q, (∀ p x, p ∈ T → p.compatibility_condition_extension_data_boundedness x → x o = 1 → (∀ q' ∈ I, eval x q' = 0) → eval x q = 0) → q ∈ I :=
    fun q h => heq ▸ (left_kernel_of_one_minus_eps q).2 h
  by_cases htop : I = ⊤
  · subst htop
    refine Set.finite_empty.subset ?_
    rintro p ⟨-, x, -, -, hx⟩
    exact absurd (hx 1 Submodule.mem_top) (by simp)
  by_cases hprime : Ideal.IsPrime I
  · exact reduce_polynomial_identity_to_S I hprime h_homogeneous_in_set
  obtain ⟨f, g, hfg, hf, hg⟩ : ∃ f g, f * g ∈ I ∧ f ∉ I ∧ g ∉ I := by
    by_contra h
    push_neg at h
    refine hprime ⟨htop, fun {f g} hfg => ?_⟩
    by_contra hc
    push_neg at hc
    exact hc.2 (h f g hfg hc.1)
  have hlt : ∀ f, f ∉ I → I < I ⊔ Ideal.span {f} := fun f hf =>
    SetLike.lt_iff_le_and_exists.2 ⟨le_sup_left, f, Ideal.mem_sup_right (Ideal.subset_span rfl), hf⟩
  refine ((IH _ (hlt f hf)).union (IH _ (hlt g hg))).subset ?_
  rintro p ⟨h1, x, h3, h4, h5⟩
  have hx : eval x f = 0 ∨ eval x g = 0 := by
    rw [← mul_eq_zero, ← map_mul]
    exact h5 _ hfg
  have hI : I ≤ RingHom.ker (eval x) := fun q hq => RingHom.mem_ker.2 (h5 q hq)
  rcases hx with hx | hx
  · refine Or.inl ⟨h1, x, h3, h4, fun q hq => RingHom.mem_ker.1 ?_⟩
    exact sup_le hI ((Ideal.span_singleton_le_iff_mem _).2 (RingHom.mem_ker.2 hx)) hq
  · refine Or.inr ⟨h1, x, h3, h4, fun q hq => RingHom.mem_ker.1 ?_⟩
    exact sup_le hI ((Ideal.span_singleton_le_iff_mem _).2 (RingHom.mem_ker.2 hx)) hq

theorem finite_torsion_prime_ideal_condition {m : ℕ} (hm : m ≠ 0) {o : Fin (S.r + 1)} (ho : S.ω.Λ o = ∅)
    (I : Ideal (MvPolynomial (Fin (S.r + 1)) S.E)) [I.IsPrime]
    (h_homogeneous_in_set : ∀ q, (∀ p x, p ∈ {p : S.G.pointed_stalk_hom S.E | m • p = 0} → p.compatibility_condition_extension_data_boundedness x → x o = 1 → (∀ q' ∈ I, eval x q' = 0) →
      eval x q = 0) → q ∈ I) : (lift_preservation_proofs S {p : S.G.pointed_stalk_hom S.E | m • p = 0} o I).Finite := by
  classical
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  let A := MvPolynomial (Fin (S.r + 1)) S.E ⧸ I
  let K := FractionRing A
  let ξ : Fin (S.r + 1) → K := fun l => algebraMap A K (Ideal.Quotient.mk I (X l))
  have h1 : ∀ q, aeval ξ q = algebraMap A K (Ideal.Quotient.mk I q) := by
    intro q
    have : (IsScalarTower.toAlgHom S.E A K).comp (Ideal.Quotient.mkₐ S.E I) = aeval ξ :=
      MvPolynomial.algHom_ext fun l => by simp [ξ]; rfl
    rw [← this]
    rfl
  have h_valuation_cond : ∀ q, aeval ξ q = 0 ↔ q ∈ I := fun q => by
    rw [h1, map_eq_zero_iff _ (IsFractionRing.injective A K), Ideal.Quotient.eq_zero_iff_mem]
  have hmem : ∀ q, (∀ p x, p ∈ {p : S.G.pointed_stalk_hom S.E | m • p = 0} → p.compatibility_condition_extension_data_boundedness x → x o = 1 → (∀ q' ∈ I, eval x q' = 0) →
      eval x q = 0) → aeval ξ q = 0 := fun q h => (h_valuation_cond q).2 (h_homogeneous_in_set q h)
  have h_inr_eq_one : ξ o = 1 := by
    have := hmem (X o - 1) fun p x _ _ h4 _ => by simp [h4]
    simpa [sub_eq_zero] using this
  have coeff_norm_bound : ∀ i, aeval ξ (S.ρ i) = 0 := by
    intro i
    rw [← MvPolynomial.aeval_map_algebraMap S.E]
    refine hmem _ fun p x _ h3 _ _ => ?_
    rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
    exact h3.system_aeval_vanishing S.homogeneous i
  have hIn : S.ω.base_point_condition o ξ := ⟨ho, h_inr_eq_one, coeff_norm_bound⟩
  obtain ⟨P, hP⟩ := pointed_stalk_hom.common_zero_gives_projective_point (ω := S.ω) S.homogeneous coeff_norm_bound ⟨o, ho, by rw [h_inr_eq_one]; exact one_ne_zero⟩
  let P' : S.G.pointed_stalk_hom K := P
  have hφ : ∀ x : Fin (S.r + 1) → S.E, (∀ q ∈ I, eval x q = 0) →
      ∃ φ : A →ₐ[S.E] S.E, ∀ q, φ (Ideal.Quotient.mk I q) = eval x q := fun x hx =>
    ⟨Ideal.Quotient.liftₐ I (aeval x) fun a ha => hx a ha,
      fun q => rfl⟩
  let i : A →ₐ[S.E] K := IsScalarTower.toAlgHom S.E A K
  have hi : Function.Injective i := IsFractionRing.injective A K
  let z : Fin (S.r + 1) → A := fun l => Ideal.Quotient.mk I (X l)
  have hPz : P'.compatibility_condition_extension_data_boundedness fun l => i (z l) := hP
  obtain ⟨b, c, hc, h_taylor_error⟩ := pointed_stalk_hom.projective_point_has_nonvanishing_representative S.homogeneous (0 : S.G.pointed_stalk_hom S.E)
  have hwH : (m • P').compatibility_condition_extension_data_boundedness (m • P').1.rep := pointed_stalk_hom.representative_satisfies_representative_relation _
  have fraction_surj : ∀ a, ∃ α β : A, β ≠ 0 ∧ (m • P').1.rep a = algebraMap A K α / algebraMap A K β := fun a => by
    obtain ⟨α, β, hβ, h⟩ := IsFractionRing.div_surjective (A := A) ((m • P').1.rep a)
    exact ⟨α, β, nonZeroDivisors.ne_zero hβ, h.symm⟩
  choose α β hβ hαβ using fraction_surj
  have preimage_elem_2 : ∀ a, algebraMap A K (β a) ≠ 0 := fun a =>
    (map_ne_zero_iff _ (IsFractionRing.injective A K)).2 (hβ a)
  have v_le_bound_expr : ∀ a, α a * β b - α b * β a * algebraMap S.E A (c a) = 0 := by
    intro a
    obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (α a * β b - α b * β a * algebraMap S.E A (c a))
    rw [← hq, Ideal.Quotient.eq_zero_iff_mem]
    refine h_homogeneous_in_set q fun p x hpT hpx hxo hxI => ?_
    obtain ⟨φ, h_valuation_ctrl⟩ := hφ x hxI
    obtain ⟨J, left_kernel_of_one_minus_eps, -⟩ := number_field_setup.specialization_equivalence.nonvanishing_extension_lemma S i hi φ
    have h_phi_prop_3 : (fun l => φ (z l)) = x := funext fun l => by simp [z, h_valuation_ctrl]
    have hPp : (P', p) ∈ J := (left_kernel_of_one_minus_eps _ _).2 ⟨z, hPz, by rw [h_phi_prop_3]; exact hpx⟩
    have hmp := J.nsmul_mem hPp m
    rw [Prod.smul_mk, show m • p = 0 from hpT] at hmp
    obtain ⟨u, hu1, hu2⟩ := (left_kernel_of_one_minus_eps _ _).1 hmp
    obtain ⟨t, ht, hte⟩ := hwH.kernel_eq_image_pi_smul hu1
    obtain ⟨μ, hμ, mu_exp_bound⟩ := h_taylor_error.kernel_eq_image_pi_smul hu2
    have hia : i (u a) = t * (m • P').1.rep a := congrFun hte a
    have hib : i (u b) = t * (m • P').1.rep b := congrFun hte b
    have hφa : φ (u a) = μ * c a := congrFun mu_exp_bound a
    have h_orthogonality : φ (u b) = μ := by rw [congrFun mu_exp_bound b, Pi.smul_apply, smul_eq_mul, hc.2.1, mul_one]
    have hA : u a * α b * β a = u b * α a * β b := by
      apply hi
      simp only [map_mul]
      show i (u a) * algebraMap A K (α b) * algebraMap A K (β a) =
        i (u b) * algebraMap A K (α a) * algebraMap A K (β b)
      rw [hia, hib, hαβ a, hαβ b]
      have e1 := div_mul_cancel₀ (algebraMap A K (α a)) (preimage_elem_2 a)
      have e2 := div_mul_cancel₀ (algebraMap A K (α b)) (preimage_elem_2 b)
      linear_combination (t * algebraMap A K (α b)) * e1 - (t * algebraMap A K (α a)) * e2
    have hE := congrArg φ hA
    simp only [map_mul, hφa, h_orthogonality] at hE
    rw [← h_valuation_ctrl, hq]
    simp only [map_sub, map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
    have : μ * (φ (α a) * φ (β b) - φ (α b) * φ (β a) * c a) = 0 := by linear_combination -hE
    exact (mul_eq_zero.1 this).resolve_left hμ
  have hwc : ∀ a, (m • P').1.rep a = (m • P').1.rep b * algebraMap A K (algebraMap S.E A (c a)) := by
    intro a
    have h := congrArg (algebraMap A K) (v_le_bound_expr a)
    simp only [map_sub, map_mul, map_zero] at h
    rw [hαβ a, hαβ b, div_eq_iff (preimage_elem_2 a), div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff (preimage_elem_2 b)]
    linear_combination h
  have hwb : (m • P').1.rep b ≠ 0 := by
    intro h0
    apply hwH.ne_zero_of_equiv
    funext a
    rw [hwc a, h0, zero_mul]
    rfl
  have mul_le_mul_right_6 : m • P' = S.const K 0 := by
    refine pointed_stalk_hom.compatibility_condition_extension_data_boundedness.ext hwH ?_
    have hw : (m • P').1.rep = (m • P').1.rep b • fun l => algebraMap S.E K (c l) :=
      funext fun a => by rw [hwc a, ← IsScalarTower.algebraMap_apply]; rfl
    rw [hw]
    exact (S.G.base_change_map_ideal_hom_spec S.homogeneous _ h_taylor_error).smul hwb
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap S.E K).injective
  have h_forall_b_y : ∀ (D : Derivation S.E K K) l, D (ξ l) = 0 := by
    intro D l
    have complex_sign_to_zmod2 : ∀ a, S.ω.gen_element_of_index_schanuel_main_existence a o ξ (D.restrictScalars S.k) = 0 := by
      intro a
      have h2 : S.G.submodule_x S.homogeneous a (D.restrictScalars S.k) (m • P') =
          m • S.G.submodule_x S.homogeneous a (D.restrictScalars S.k) P' := map_nsmul _ _ _
      rw [mul_le_mul_right_6, map_zero, map_zero] at h2
      rw [← S.G.p_map_decomposition S.homogeneous a _ hP hIn]
      have h3 : (m : K) * S.G.submodule_x S.homogeneous a (D.restrictScalars S.k) P' = 0 := by
        rw [← nsmul_eq_mul]; exact h2.symm
      exact (mul_eq_zero.1 h3).resolve_left (Nat.cast_ne_zero.2 hm)
    exact S.spanning K o ξ hIn (D.restrictScalars S.k) complex_sign_to_zmod2 l
  have halg : ∀ l, ∃ e : S.E, algebraMap S.E K e = ξ l := by
    intro l
    have hint : IsIntegral S.E (ξ l) :=
      (derivation_extension_and_kernel_structure.algebraic_iff_all_derivations_vanish fun D => h_forall_b_y D l).isIntegral
    exact minpoly.mem_range_of_degree_eq_one S.E (ξ l)
      (IsAlgClosed.degree_eq_one_of_irreducible S.E (minpoly.irreducible hint))
  choose e he using halg
  have hXe : ∀ l, X l - C (e l) ∈ I := fun l => (h_valuation_cond _).1 (by simp [he l])
  have hx : ∀ x : Fin (S.r + 1) → S.E, (∀ q ∈ I, eval x q = 0) → x = e := fun x hxI =>
    funext fun l => by simpa [sub_eq_zero] using hxI _ (hXe l)
  refine Set.Subsingleton.finite ?_
  rintro p ⟨-, x, hpx, -, hxI⟩ p' ⟨-, x', h_state, -, h_mem_right⟩
  rw [hx x hxI] at hpx
  rw [hx x' h_mem_right] at h_state
  exact hpx.ext h_state

end torsion_finite_condition

theorem alias_of_main_theorem_6 : torsion_finite_condition := by
  intro S m hm
  classical
  let T : Set (S.G.pointed_stalk_hom S.E) := {p | m • p = 0}
  have hcov : T ⊆ ⋃ o ∈ {o : Fin (S.r + 1) | S.ω.Λ o = ∅}, torsion_finite_condition.lift_preservation_proofs S T o ⊥ := by
    intro p hp
    obtain ⟨o, x, hx, hpx⟩ := pointed_stalk_hom.projective_point_has_nonvanishing_representative S.homogeneous p
    exact Set.mem_biUnion hx.1 ⟨hp, x, hpx, hx.2.1, fun q hq => by rw [Ideal.mem_bot.1 hq, map_zero]⟩
  refine Set.Finite.subset (Set.Finite.biUnion (Set.toFinite _) fun o ho => ?_) hcov
  exact torsion_finite_condition.fiber_finiteness_fiber_finiteness_via_prime_ideals S T o (fun I _ h_homogeneous_in_set => torsion_finite_condition.finite_torsion_prime_ideal_condition S hm ho I h_homogeneous_in_set) ⊥

end valuation_height_bounds_4.derivation_height_main
