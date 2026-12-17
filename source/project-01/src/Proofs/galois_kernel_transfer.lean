import Proofs.valuation_adjoin_dependence

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace reduction_valuation_roth.flattening_exists
open MvPolynomial IntermediateField bounded_height_and_index
noncomputable section
variable {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω] {O V : ValuationSubring Ω} {E : IntermediateField k Ω} {m : ℕ}

theorem transfer {R K K' β γ : Type} [CommRing R] [Field K] [Field K'] (π : R →+* K) (π' : R →+* K')
    (hk : ∀ r, π r = 0 ↔ π' r = 0) (z : ι → K') (s : Finset β) (c : β → K) (M : β → MvPolynomial ι R) (t : Finset γ)
    (a : γ → MvPolynomial ι K) (g : γ → MvPolynomial ι R) (hg : ∀ i ∈ t, eval₂Hom π' z (g i) = 0)
    (H : ∑ i ∈ s, C (c i) * MvPolynomial.map π (M i) = ∑ i ∈ t, a i * MvPolynomial.map π (g i)) {α : β} (hα : α ∈ s)
    (hc : c α ≠ 0) : ∃ r : β → R, π' (r α) ≠ 0 ∧ eval₂Hom π' z (∑ i ∈ s, C (r i) * M i) = 0 := by
  haveI := RingHom.ker_isPrime π
  let f : R ⧸ RingHom.ker π →+* K' := Ideal.Quotient.lift _ π' fun r h => (hk r).1 h
  have hf : Function.Injective f := (injective_iff_map_eq_zero _).2 fun r h => by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((hk r).2 h)
  let κ := FractionRing (R ⧸ RingHom.ker π)
  letI : Algebra κ K := (IsFractionRing.lift (RingHom.kerLift_injective π)).toAlgebra
  let f' : κ →+* K' := IsFractionRing.lift hf
  let ρ : R →+* κ := (algebraMap (R ⧸ RingHom.ker π) κ).comp (Ideal.Quotient.mk _)
  have e1 : (algebraMap κ K).comp ρ = π := RingHom.ext fun r =>
    IsFractionRing.lift_algebraMap (RingHom.kerLift_injective π) (Ideal.Quotient.mk _ r)
  have e2 : f'.comp ρ = π' := RingHom.ext fun r => IsFractionRing.lift_algebraMap hf (Ideal.Quotient.mk _ r)
  have phi_preserves_sum_condition : ∀ P : MvPolynomial ι R, MvPolynomial.map π P =
      MvPolynomial.map (algebraMap κ K) (MvPolynomial.map ρ P) := fun P => by
    rw [MvPolynomial.map_map, e1]
  have bounded_rational_projection_from_linear_map : ∀ P, eval₂Hom f' z (MvPolynomial.map ρ P) = eval₂Hom π' z P := fun P => by rw [eval₂Hom_map_hom, e2]
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero κ hc
  obtain ⟨Λ, h1, h2⟩ := linear_map_extends_to_multivariate_polynomial (ι := ι) l
  have h3 := congrArg (fun P => eval₂Hom f' z (Λ P)) H
  simp only [phi_preserves_sum_condition, map_sum, h2, h1, map_mul, bounded_rational_projection_from_linear_map, eval₂Hom_C] at h3
  rw [Finset.sum_eq_zero (s := t) fun i hi => by rw [hg i hi, mul_zero]] at h3
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (R ⧸ RingHom.ker π)) s fun i => l (c i)
  have H' : ∀ i ∈ s, ∃ r, π' r = f' (algebraMap _ κ b.1) * f' (l (c i)) := fun i hi => by
    obtain ⟨r, hr⟩ := hb i hi
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact ⟨r, by rw [← e2, ← map_mul, ← Algebra.smul_def, ← hr]; rfl⟩
  choose! r hr using H'
  refine ⟨r, ?_, ?_⟩
  · rw [hr α hα, ← map_mul, map_ne_zero]
    exact mul_ne_zero (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2) hl
  · rw [map_sum, Finset.sum_congr rfl fun i hi => by rw [map_mul, eval₂Hom_C, hr i hi, mul_assoc], ← Finset.mul_sum, h3,
      mul_zero]
theorem coeff_valuation_bound_galois_automorphism_kernel_invariance (G : Finset (MvPolynomial ι Ω)) (hG : coeffs_union_of_finset G ⊆ E)
    (hc : ∀ a ∈ Algebra.adjoin k (coeffs_union_of_finset G), a ∈ O ∧ a ∈ V ∧ (O.valuation a < 1 ↔ V.valuation a < 1))
    {x : ι → Ω} (hx : ∀ i, x i ∈ V) (h0 : ∀ g ∈ G, eval x g = 0) {w : Fin m → MvPolynomial ι k}
    (hw : valuation_congruence_condition_reduction_valuation_roth V E fun a => aeval x (w a)) {h : MvPolynomial ι k} (hh : V.valuation (aeval x h) = 1)
    (j : ℕ) (Q : MvPolynomial (Fin m) Ω) (P : MvPolynomial ι Ω) (a : MvPolynomial ι Ω → MvPolynomial ι Ω)
    (hQ : main_construction_polynomial_degree_height_tower Q O) (hP : ∀ α, O.valuation (P.coeff α) < 1) (ha : ∀ g, main_construction_polynomial_degree_height_tower (a g) O)
    (H : MvPolynomial.map (algebraMap k Ω) h ^ j * bind₁ (fun i => MvPolynomial.map (algebraMap k Ω) (w i)) Q - P =
      ∑ g ∈ G, a g * g) (α) : O.valuation (Q.coeff α) < 1 := by
  classical
  by_contra hn
  have hRE : ∀ r ∈ Algebra.adjoin k (coeffs_union_of_finset G), r ∈ E := (Algebra.adjoin_le hG : _ ≤ E.toSubalgebra)
  have all_evals_vanish_4 : ∀ g ∈ G, ∀ α, g.coeff α ∈ Algebra.adjoin k (coeffs_union_of_finset G) := fun g hg α => Algebra.subset_adjoin ⟨g, hg, α, rfl⟩
  generalize Algebra.adjoin k (coeffs_union_of_finset G) = R at *
  let cod_restrict_map : R →+* O := (algebraMap R Ω).codRestrict O fun r => (hc _ r.2).1
  let W_to_V_ring_hom : R →+* V := (algebraMap R Ω).codRestrict V fun r => (hc _ r.2).2.1
  choose! g hg using fun g (h : g ∈ G) => exists_map_indexed (algebraMap R Ω) g fun α => ⟨⟨_, all_evals_vanish_4 g h α⟩, rfl⟩
  choose a' ha' using fun g => exists_map_indexed O.subtype (a g) fun α => ⟨⟨_, ha g α⟩, rfl⟩
  let N : (Fin m →₀ ℕ) → MvPolynomial ι k := fun β => h ^ j * bind₁ w (monomial β 1)
  have e1 : ∀ T : MvPolynomial ι R, MvPolynomial.map O.subtype (MvPolynomial.map cod_restrict_map T) =
      MvPolynomial.map (algebraMap R Ω) T :=
    fun T => MvPolynomial.map_map _ _ _
  have e2 : ∀ T : MvPolynomial ι k, MvPolynomial.map (algebraMap R Ω) (MvPolynomial.map (algebraMap k R) T) =
      MvPolynomial.map (algebraMap k Ω) T := fun T => MvPolynomial.map_map _ _ _
  have phi_preserves_sum_condition : ∀ T : MvPolynomial ι R, eval₂Hom ((IsLocalRing.residue V).comp W_to_V_ring_hom)
      (fun i => IsLocalRing.residue V ⟨x i, hx i⟩) T = 0 ↔ V.valuation (aeval x T) < 1 := fun T => by
    rw [← map_eval₂Hom, coeff_vanishes_at_zero]
    have := map_eval₂Hom W_to_V_ring_hom (fun i => (⟨x i, hx i⟩ : V)) V.subtype T
    rw [show ((eval₂Hom W_to_V_ring_hom (fun i => (⟨x i, hx i⟩ : V)) T : V) : Ω) = aeval x T from this]
  have bounded_rational_projection_from_linear_map : MvPolynomial.map O.subtype (∑ β ∈ Q.support, C ⟨_, hQ β⟩ * MvPolynomial.map cod_restrict_map
      (MvPolynomial.map (algebraMap k R) (N β)) - ∑ p ∈ G, a' p * MvPolynomial.map cod_restrict_map (g p)) = P := by
    simp only [map_sub, map_sum, map_mul, e1, e2, ha', map_C]
    rw [Finset.sum_congr rfl fun p hp => congrArg (a p * ·) (hg p hp), ← H, sub_sub_eq_add_sub, sub_eq_iff_eq_add,
      add_comm, add_right_inj]
    conv_rhs => rw [Q.as_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [N, map_mul, map_pow, bind₁_monomial, map_prod, map_one, one_mul]
    rw [mul_left_comm]; rfl
  have hα : α ∈ Q.support := mem_support_iff.2 fun e => hn (by rw [e]; simp)
  obtain ⟨r, r1, r2⟩ := transfer ((IsLocalRing.residue O).comp cod_restrict_map) ((IsLocalRing.residue V).comp W_to_V_ring_hom)
    (fun r => (coeff_vanishes_at_zero _).trans ((hc _ r.2).2.2.trans (coeff_vanishes_at_zero (W_to_V_ring_hom r)).symm))
    (fun i => IsLocalRing.residue V ⟨x i, hx i⟩) Q.support (fun β => IsLocalRing.residue O ⟨_, hQ β⟩)
    (fun β => MvPolynomial.map (algebraMap k R) (N β)) G (fun p => MvPolynomial.map (IsLocalRing.residue O) (a' p)) g
    (fun p hp => (phi_preserves_sum_condition _).2 (by rw [← eval_map_ring_hom_height_chain_conjectures, hg p hp, h0 p hp]; simp)) (by
      rw [← bounded_rational_projection_from_linear_map] at hP
      have : MvPolynomial.map (IsLocalRing.residue O) _ = 0 := MvPolynomial.ext _ _ fun α => by
        have := hP α
        rw [coeff_map] at this
        exact (coeff_map _ _ _).trans ((coeff_vanishes_at_zero _).2 this)
      rw [map_sub, sub_eq_zero] at this
      simp only [map_sum, map_mul, map_C, MvPolynomial.map_map cod_restrict_map] at this
      exact this) hα fun e => hn ((coeff_vanishes_at_zero _).1 e)
  have bounded_height_and_index_main_implication : ∀ γ, (∑ β ∈ Q.support, monomial β (r β : Ω)).coeff γ = if γ ∈ Q.support then (r γ : Ω) else 0 := fun γ => by
    simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq']
  have := integral_dependence_coeff_criterion.1 hw (∑ β ∈ Q.support, monomial β (r β : Ω))
    (fun γ => by rw [bounded_height_and_index_main_implication]; split_ifs; exacts [hRE _ (r γ).2, zero_mem _])
    (fun γ => by rw [bounded_height_and_index_main_implication]; split_ifs; exacts [(hc _ (r γ).2).2.1, zero_mem _]) (by
      have := (phi_preserves_sum_condition _).1 r2
      refine lt_of_eq_of_lt ((?_ : _ = V.valuation (aeval x h ^ j * eval (fun a => aeval x (w a))
        (∑ β ∈ Q.support, monomial β (r β : Ω)))).trans (congrArg _ ?_)) this
      · rw [map_mul, map_pow, hh, one_pow, one_mul]
      rw [map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [map_mul, aeval_C, aeval_map_algebraMap, eval_monomial]
      simp only [N, map_mul, map_pow, bind₁_monomial, map_prod, map_one, one_mul]
      rw [mul_left_comm]; rfl) α
  rw [bounded_height_and_index_main_implication, if_pos hα] at this
  exact r1 ((coeff_vanishes_at_zero (W_to_V_ring_hom (r α))).2 this)

end
end reduction_valuation_roth.flattening_exists
