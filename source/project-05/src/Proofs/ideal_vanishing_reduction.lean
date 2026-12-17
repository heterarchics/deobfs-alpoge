module
public import Proofs.derivation_density_induction

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open MvPolynomial

namespace main_induction_scheme
variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : gluing_data_structure_derivation_height_main ρ}
  {G : ω.group_structure_data} {E : Type} [Field E] [Algebra k E]

def lift_preservation_proofs (Γ : AddSubgroup (G.pointed_stalk_hom E)) (σ : ι' → MvPolynomial (Fin (r + 1)) E) (o : Fin (r + 1))
    (I : Ideal (MvPolynomial (Fin (r + 1)) E)) (P : G.pointed_stalk_hom E) : Prop :=
  P ∈ Γ ∧ P.is_pull_family σ ∧ ∃ x, P.compatibility_condition_extension_data_boundedness x ∧ x o = 1 ∧ ∀ q ∈ I, eval x q = 0

def def_approximation_property_valuation_approximation_2 (Γ : AddSubgroup (G.pointed_stalk_hom E)) (σ : ι' → MvPolynomial (Fin (r + 1)) E) (o : Fin (r + 1))
    (I : Ideal (MvPolynomial (Fin (r + 1)) E)) : Prop :=
  ∃ s : Finset (G.pointed_stalk_hom E × AddSubgroup (G.pointed_stalk_hom E)), (∀ c ∈ s, ∀ P, P - c.1 ∈ c.2 → P ∈ Γ ∧ P.is_pull_family σ) ∧
    ∀ P, lift_preservation_proofs Γ σ o I P → ∃ c ∈ s, P - c.1 ∈ c.2

variable {Γ : AddSubgroup (G.pointed_stalk_hom E)} {σ : ι' → MvPolynomial (Fin (r + 1)) E} {o : Fin (r + 1)}

theorem ideal_containment_single {I J : Ideal (MvPolynomial (Fin (r + 1)) E)} (left_kernel_of_one_minus_eps : def_approximation_property_valuation_approximation_2 Γ σ o J)
    (h : ∀ P, lift_preservation_proofs Γ σ o I P → lift_preservation_proofs Γ σ o J P) : def_approximation_property_valuation_approximation_2 Γ σ o I := by
  obtain ⟨s, hs, hs'⟩ := left_kernel_of_one_minus_eps
  exact ⟨s, hs, fun P hP => hs' P (h P hP)⟩

theorem ideal_containment_union {I J J' : Ideal (MvPolynomial (Fin (r + 1)) E)} (left_kernel_of_one_minus_eps : def_approximation_property_valuation_approximation_2 Γ σ o J)
    (hJ' : def_approximation_property_valuation_approximation_2 Γ σ o J') (h : ∀ P, lift_preservation_proofs Γ σ o I P → lift_preservation_proofs Γ σ o J P ∨ lift_preservation_proofs Γ σ o J' P) : def_approximation_property_valuation_approximation_2 Γ σ o I := by
  classical
  obtain ⟨s, hs, hs'⟩ := left_kernel_of_one_minus_eps
  obtain ⟨s', ht, ht'⟩ := hJ'
  refine ⟨s ∪ s', fun c hc => ?_, fun P hP => ?_⟩
  · rcases Finset.mem_union.1 hc with hc | hc
    exacts [hs c hc, ht c hc]
  · rcases h P hP with hP | hP
    · obtain ⟨c, hc, hPc⟩ := hs' P hP
      exact ⟨c, Finset.mem_union_left _ hc, hPc⟩
    · obtain ⟨c, hc, hPc⟩ := ht' P hP
      exact ⟨c, Finset.mem_union_right _ hc, hPc⟩

theorem top_ideal_satisfies_property : def_approximation_property_valuation_approximation_2 Γ σ o ⊤ :=
  ⟨∅, by simp, fun _ ⟨_, _, x, _, _, hx⟩ => absurd (hx 1 Submodule.mem_top) (by simp)⟩

theorem ideal_vanishes_iff_ker (I : Ideal (MvPolynomial (Fin (r + 1)) E)) (x : Fin (r + 1) → E) :
    (∀ q ∈ I, eval x q = 0) ↔ I ≤ RingHom.ker (eval x) :=
  ⟨fun h _ hq => RingHom.mem_ker.2 (h _ hq), fun h _ hq => RingHom.mem_ker.1 (h hq)⟩

theorem prime_ideal_property_reduction (reduce_polynomial_identity_to_S : ∀ I : Ideal (MvPolynomial (Fin (r + 1)) E), I.IsPrime →
      (∀ q, (∀ P x, P ∈ Γ → P.is_pull_family σ → P.compatibility_condition_extension_data_boundedness x → x o = 1 → (∀ q' ∈ I, eval x q' = 0) → eval x q = 0) → q ∈ I) →
      def_approximation_property_valuation_approximation_2 Γ σ o I) (I : Ideal (MvPolynomial (Fin (r + 1)) E)) : def_approximation_property_valuation_approximation_2 Γ σ o I := by
  classical
  induction I using IsNoetherian.induction with
  | hgt I IH =>
  let J : Ideal (MvPolynomial (Fin (r + 1)) E) := ⨅ (x : Fin (r + 1) → E)
    (_ : ∃ P, P ∈ Γ ∧ P.is_pull_family σ ∧ P.compatibility_condition_extension_data_boundedness x ∧ x o = 1 ∧ ∀ q ∈ I, eval x q = 0), RingHom.ker (eval x)
  have left_kernel_of_one_minus_eps : ∀ q, q ∈ J ↔
      ∀ P x, P ∈ Γ → P.is_pull_family σ → P.compatibility_condition_extension_data_boundedness x → x o = 1 → (∀ q' ∈ I, eval x q' = 0) → eval x q = 0 := by
    intro q
    simp only [J, Submodule.mem_iInf, RingHom.mem_ker]
    constructor
    · intro h P x h1 h2 h3 h4 h5
      exact h x ⟨P, h1, h2, h3, h4, h5⟩
    · rintro h x ⟨P, h1, h2, h3, h4, h5⟩
      exact h P x h1 h2 h3 h4 h5
  have hIJ : I ≤ J := fun q hq => (left_kernel_of_one_minus_eps q).2 fun P x _ _ _ _ h5 => h5 q hq
  rcases hIJ.lt_or_eq with hlt | heq
  · refine ideal_containment_single (IH J hlt) ?_
    rintro P ⟨h1, h2, x, h3, h4, h5⟩
    exact ⟨h1, h2, x, h3, h4, fun q hq => (left_kernel_of_one_minus_eps q).1 hq P x h1 h2 h3 h4 h5⟩
  have h_homogeneous_in_set : ∀ q, (∀ P x, P ∈ Γ → P.is_pull_family σ → P.compatibility_condition_extension_data_boundedness x → x o = 1 → (∀ q' ∈ I, eval x q' = 0) →
      eval x q = 0) → q ∈ I := fun q h => heq ▸ (left_kernel_of_one_minus_eps q).2 h
  by_cases htop : I = ⊤
  · subst htop
    exact top_ideal_satisfies_property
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
  refine ideal_containment_union (IH _ (hlt f hf)) (IH _ (hlt g hg)) ?_
  rintro P ⟨h1, h2, x, h3, h4, h5⟩
  have hx : eval x f = 0 ∨ eval x g = 0 := by
    rw [← mul_eq_zero, ← map_mul]
    exact h5 _ hfg
  have hI := (ideal_vanishes_iff_ker I x).1 h5
  rcases hx with hx | hx
  · exact Or.inl ⟨h1, h2, x, h3, h4, (ideal_vanishes_iff_ker _ x).2
      (sup_le hI ((Ideal.span_singleton_le_iff_mem _).2 (RingHom.mem_ker.2 hx)))⟩
  · exact Or.inr ⟨h1, h2, x, h3, h4, (ideal_vanishes_iff_ker _ x).2
      (sup_le hI ((Ideal.span_singleton_le_iff_mem _).2 (RingHom.mem_ker.2 hx)))⟩

theorem property_via_algebraic_point {p : ∀ {r : ℕ}, (Fin (r + 1) → Finset (Fin (r + 1))) → Prop}
    (hC : derivation_density_condition p) (h_cond_3 : tensor_product_transcendence_degree) [NumberField k] (hρ : aeval_scaling_coefficients ρ) (G : ω.group_structure_data)
    (hS : ω.derivation_vanishing_property_good_points_derivations) (h_span_ideal : ω.ring_like_structure_on_relation) (hp : p ω.Λ) [IsAlgClosure k E] {σ : ι' → MvPolynomial (Fin (r + 1)) E}
    (hσ : aeval_scaling_coefficients σ) {Γ : AddSubgroup (G.pointed_stalk_hom E)} (hΓ : Γ.FG) {o : Fin (r + 1)} (ho : ω.Λ o = ∅)
    {I : Ideal (MvPolynomial (Fin (r + 1)) E)}
    (h_homogeneous_in_set : ∀ q, (∀ P x, P ∈ Γ → P.is_pull_family σ → P.compatibility_condition_extension_data_boundedness x → x o = 1 → (∀ q' ∈ I, eval x q' = 0) → eval x q = 0) → q ∈ I)
    {K : Type} [Field K] [Algebra E K] [Algebra k K] [IsScalarTower k E K] (ξ : Fin (r + 1) → K)
    (hξ : ∀ q, aeval ξ q = 0 ↔ q ∈ I) (hadj : IntermediateField.adjoin E (Set.range ξ) = ⊤) :
    def_approximation_property_valuation_approximation_2 Γ σ o I := by
  classical
  haveI : IsAlgClosed E := IsAlgClosure.isAlgClosed k
  by_cases kernel_nonzero : ∃ s₀, lift_preservation_proofs Γ σ o I s₀
  swap
  · exact ⟨∅, by simp, fun P hP => (kernel_nonzero ⟨P, hP⟩).elim⟩
  obtain ⟨s₀, hs₀⟩ := kernel_nonzero
  have hmem : ∀ q : MvPolynomial (Fin (r + 1)) E, (∀ P x, P ∈ Γ → P.is_pull_family σ → P.compatibility_condition_extension_data_boundedness x → x o = 1 →
      (∀ q' ∈ I, eval x q' = 0) → eval x q = 0) → aeval ξ q = 0 := fun q h => (hξ q).2 (h_homogeneous_in_set q h)
  have h_inr_eq_one : ξ o = 1 := by
    have := hmem (X o - 1) fun P x _ _ _ h4 _ => by simp [h4]
    simpa [sub_eq_zero] using this
  have coeff_norm_bound : ∀ i, aeval ξ (ρ i) = 0 := by
    intro i
    rw [← MvPolynomial.aeval_map_algebraMap E]
    refine hmem _ fun P x _ _ h3 _ _ => ?_
    rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
    exact h3.system_aeval_vanishing hρ i
  have hIn : ω.base_point_condition o ξ := ⟨ho, h_inr_eq_one, coeff_norm_bound⟩
  have h_second_component_13 : ∀ q : MvPolynomial (Fin (r + 1)) E, aeval ξ q ≠ 0 → ∃ γ ∈ Γ, ∃ x, γ.compatibility_condition_extension_data_boundedness x ∧ eval x q ≠ 0 ∧
      ∀ q' : MvPolynomial (Fin (r + 1)) E, aeval ξ q' = 0 → eval x q' = 0 := by
    intro q hq
    have h_q_bound_2 : q ∉ I := fun h => hq ((hξ q).2 h)
    have h := mt (h_homogeneous_in_set q) h_q_bound_2
    push_neg at h
    obtain ⟨P, x, h1, -, h3, -, h5, reduction_coordinate_height_dichotomy⟩ := h
    exact ⟨P, h1, x, h3, reduction_coordinate_height_dichotomy, fun q' hq' => h5 q' ((hξ q').1 hq')⟩
  have hconst := hC k r ι ρ hρ ω G hS h_span_ideal hp E K o ξ hIn hadj Γ hΓ h_second_component_13
  obtain ⟨P₀, hP₀⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.common_zero_gives_projective_point (ω := ω) hρ coeff_norm_bound ⟨o, ho, by rw [h_inr_eq_one]; exact one_ne_zero⟩
  have main_bound_applied := h_cond_3 k r ι ρ hρ ω G hS E K o ξ P₀ hIn hP₀ hadj hconst
  have hspec : ∀ P, lift_preservation_proofs Γ σ o I P → gluing_data_structure_derivation_height_main.pointed_stalk_hom.structure_equivalence_under_substitution E P₀ P := by
    rintro P ⟨-, -, x, h3, h4, h5⟩
    refine (gluing_data_structure_derivation_height_main.pointed_stalk_hom.base_change_iff_aeval_vanishing (E := E) hP₀ h3 h_inr_eq_one h4).2 fun q hq => ?_
    rw [MvPolynomial.aeval_def, Algebra.algebraMap_self]
    exact h5 q ((hξ q).1 hq)
  have h_is_pull_family_4 : gluing_data_structure_derivation_height_main.pointed_stalk_hom.is_pull_family P₀ σ := (hP₀.membership_iff_range_subset hσ).2 fun i => hmem (σ i) fun P x _ h2 h3 _ _ => by
    have := (h3.membership_iff_range_subset hσ).1 h2 i
    rwa [MvPolynomial.aeval_def, Algebra.algebraMap_self] at this
  have hspec_applied := hspec s₀ hs₀
  let H : AddSubgroup (G.pointed_stalk_hom E) :=
    { carrier := {b | b ∈ Γ ∧ gluing_data_structure_derivation_height_main.pointed_stalk_hom.structure_equivalence_under_substitution E P₀ (s₀ + b)}
      zero_mem' := ⟨Γ.zero_mem, by simpa using hspec_applied⟩
      add_mem' := fun {a b} ha hb => ⟨Γ.add_mem ha.1 hb.1, by
        have := main_bound_applied _ _ _ ha.2 hspec_applied hb.2
        rwa [show s₀ + a - s₀ + (s₀ + b) = s₀ + (a + b) by abel] at this⟩
      neg_mem' := fun {a} ha => ⟨Γ.neg_mem ha.1, by
        have := main_bound_applied _ _ _ hspec_applied ha.2 hspec_applied
        rwa [show s₀ - (s₀ + a) + s₀ = s₀ + -a by abel] at this⟩ }
  have left_cancellation_x : ∀ P : G.pointed_stalk_hom E, s₀ + (P - s₀) = P := fun P => by abel
  refine ⟨{(s₀, H)}, ?_, fun P hP => ⟨(s₀, H), Finset.mem_singleton_self _, Γ.sub_mem hP.1 hs₀.1, ?_⟩⟩
  · simp only [Finset.mem_singleton]
    rintro c rfl P ⟨h1, h2⟩
    rw [left_cancellation_x] at h2
    refine ⟨by simpa [left_cancellation_x] using Γ.add_mem hs₀.1 h1, fun i => ?_⟩
    obtain ⟨e, he⟩ := hσ i
    exact h2 (σ i) e he (h_is_pull_family_4 i)
  · show gluing_data_structure_derivation_height_main.pointed_stalk_hom.structure_equivalence_under_substitution E P₀ (s₀ + (P - s₀))
    rw [left_cancellation_x]
    exact hspec P hP

theorem property_via_prime_ideal {p : ∀ {r : ℕ}, (Fin (r + 1) → Finset (Fin (r + 1))) → Prop}
    (hC : derivation_density_condition p) (h_cond_3 : tensor_product_transcendence_degree) [NumberField k] (hρ : aeval_scaling_coefficients ρ) (G : ω.group_structure_data)
    (hS : ω.derivation_vanishing_property_good_points_derivations) (h_span_ideal : ω.ring_like_structure_on_relation) (hp : p ω.Λ) [IsAlgClosure k E] {σ : ι' → MvPolynomial (Fin (r + 1)) E}
    (hσ : aeval_scaling_coefficients σ) {Γ : AddSubgroup (G.pointed_stalk_hom E)} (hΓ : Γ.FG) {o : Fin (r + 1)} (ho : ω.Λ o = ∅)
    (I : Ideal (MvPolynomial (Fin (r + 1)) E)) [I.IsPrime]
    (h_homogeneous_in_set : ∀ q, (∀ P x, P ∈ Γ → P.is_pull_family σ → P.compatibility_condition_extension_data_boundedness x → x o = 1 → (∀ q' ∈ I, eval x q' = 0) → eval x q = 0) → q ∈ I) :
    def_approximation_property_valuation_approximation_2 Γ σ o I := by
  let A := MvPolynomial (Fin (r + 1)) E ⧸ I
  let ξ : Fin (r + 1) → FractionRing A := fun l => algebraMap A (FractionRing A) (Ideal.Quotient.mk I (X l))
  have h1 : ∀ q, aeval ξ q = algebraMap A (FractionRing A) (Ideal.Quotient.mk I q) := by
    intro q
    have : (IsScalarTower.toAlgHom E A (FractionRing A)).comp (Ideal.Quotient.mkₐ E I) = aeval ξ :=
      MvPolynomial.algHom_ext fun l => by simp [ξ]; rfl
    rw [← this]
    rfl
  refine property_via_algebraic_point hC h_cond_3 hρ G hS h_span_ideal hp hσ hΓ ho h_homogeneous_in_set ξ (fun q => ?_) ?_
  · rw [h1, map_eq_zero_iff _ (IsFractionRing.injective A (FractionRing A)), Ideal.Quotient.eq_zero_iff_mem]
  · refine eq_top_iff.2 fun z _ => ?_
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := A) z
    have hmem : ∀ c : A, algebraMap A (FractionRing A) c ∈ IntermediateField.adjoin E (Set.range ξ) := by
      intro c
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective c
      rw [← h1]
      refine IntermediateField.algebra_adjoin_le_adjoin E _ ?_
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨q, rfl⟩
    exact div_mem (hmem a) (hmem b)

end main_induction_scheme

theorem main_namespace_theorem_derivation_height_main : main_induction_scheme := by
  intro p hC h_cond_3 k _ _ r ι ι' ρ hρ ω G hS h_span_ideal hp E _ _ _ σ hσ Γ hΓ
  classical
  have hcov : ∀ o, ω.Λ o = ∅ → main_induction_scheme.def_approximation_property_valuation_approximation_2 Γ σ o ⊥ := fun o ho =>
    main_induction_scheme.prime_ideal_property_reduction (fun I _ h_homogeneous_in_set => main_induction_scheme.property_via_prime_ideal hC h_cond_3 hρ G hS h_span_ideal hp hσ hΓ ho I h_homogeneous_in_set) ⊥
  let s : Finset (G.pointed_stalk_hom E × AddSubgroup (G.pointed_stalk_hom E)) :=
    Finset.univ.biUnion fun o => if h : ω.Λ o = ∅ then (hcov o h).choose else ∅
  refine ⟨s, fun P => ⟨fun ⟨h_mem_iff_2, h_stabilizer_comap⟩ => ?_, fun ⟨c, hc, hPc⟩ => ?_⟩⟩
  · obtain ⟨o, x, ⟨ho, hxo, -⟩, hx⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.projective_point_has_nonvanishing_representative hρ (P : ω.pointed_stalk_hom E)
    obtain ⟨c, hc, hPc⟩ := (hcov o ho).choose_spec.2 P
      ⟨h_mem_iff_2, h_stabilizer_comap, x, hx, hxo, fun q hq => by rw [Ideal.mem_bot.1 hq, map_zero]⟩
    exact ⟨c, Finset.mem_biUnion.2 ⟨o, Finset.mem_univ _, by rw [dif_pos ho]; exact hc⟩, hPc⟩
  · obtain ⟨o, -, ho'⟩ := Finset.mem_biUnion.1 hc
    split_ifs at ho' with ho
    · exact (hcov o ho).choose_spec.1 c ho' P hPc
    · simp at ho'

end valuation_height_bounds_4.derivation_height_main
