module

public import Proofs.poly_derivative_identities
public import Proofs.multivariate_poly_transfer
public import Proofs.triv_sq_zero_ext_lift

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.bivariate_transcendence_valuation
open Polynomial IntermediateField

namespace abelian_data

def derivation_from_split_ring_hom {K : Type} [Field K] [CharZero K] (Ψ : K →+* TrivSqZeroExt K K)
    (h : ∀ z, (Ψ z).fst = z) : Derivation ℚ K K :=
  Derivation.mk'
    { toFun := fun z => (Ψ z).snd
      map_add' := fun z w => by simp
      map_smul' := fun q z => by
        have hq : Ψ (q : K) = TrivSqZeroExt.inl (q : K) :=
          RingHom.congr_fun (Subsingleton.elim (Ψ.comp (Rat.castHom K))
            ((TrivSqZeroExt.inlHom K K).comp (Rat.castHom K))) q
        simp [Rat.smul_def, map_mul, hq, TrivSqZeroExt.snd_mul] }
    (fun z w => by
      simp [map_mul, TrivSqZeroExt.snd_mul, h, mul_comm])

theorem derivation_from_split_eq_snd {K : Type} [Field K] [CharZero K] (Ψ : K →+* TrivSqZeroExt K K)
    (h : ∀ z, (Ψ z).fst = z) (z : K) : derivation_from_split_ring_hom Ψ h z = (Ψ z).snd := rfl

theorem existence_of_torsion_point_and_specialization {K : Type} [Field K] [CharZero K] (f : lie_adjoint_and_bilinear_forms) (a b : ℚ) (hab : a ≠ b) (φ : E →+* K)
    (s : K) (hs : s ^ 3 * φ (ι (f - C (C b))) = φ (ι (f - C (C a))))
    (h_deformation : ∀ z : K, ∃ r : E[X], r.degree < 3 ∧ z = r.eval₂ φ s)
    (hind : ∀ r : E[X], r.degree < 3 → r.eval₂ φ s = 0 → r = 0)
    (Ψ : K → K → K →+* TrivSqZeroExt K K) (hΨ : ∀ α β z, (Ψ α β z).fst = z)
    (h_frobenius_lift : ∀ α β, (Ψ α β (φ (ι (C X)))).snd = α) (h_psi_y : ∀ α β, (Ψ α β (φ (ι X))).snd = β) :
    ∃ (P : integral_data K) (s : K), ℚ⟮P.x, P.y, s⟯ = ⊤ ∧
      FiniteDimensional ℚ⟮P.x, P.y⟯ K ∧ s ^ 3 * (P.over_of_apply f - b) = P.over_of_apply f - a ∧ ∀ (F : Type) [Field F]
        [CharZero F] (p : Fin 3 → F),
          p 2 ^ 3 * (aevalAeval (p 0) (p 1) f - b) = aevalAeval (p 0) (p 1) f - a →
          ∀ R : MvPolynomial (Fin 3) ℚ, MvPolynomial.aeval ![P.x, P.y, s] R = 0 →
            MvPolynomial.aeval p R = 0 := by
  classical
  set x := φ (ι (C X)) with hx
  set y := φ (ι X) with hy
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ g : lie_adjoint_and_bilinear_forms, aevalAeval x y g = φ (ι g) := fun g =>
    RingHom.congr_fun (poly_ring_hom_unique (g := (aevalAeval x y : lie_adjoint_and_bilinear_forms →ₐ[ℚ] K).toRingHom)
      (h := φ.comp (algebraMap lie_adjoint_and_bilinear_forms E)) (by simp [hx, ι]) (by simp [hy, ι])) g
  set L := ℚ⟮x, y⟯ with hL
  have hxL : x ∈ L := subset_adjoin ℚ _ (by simp)
  have hyL : y ∈ L := subset_adjoin ℚ _ (by simp)
  have h_bounded_height_structure : ∀ g : lie_adjoint_and_bilinear_forms, φ (ι g) ∈ L := by
    intro g
    have : L.val.toRingHom.comp (aevalAeval (⟨x, hxL⟩ : L) ⟨y, hyL⟩ : lie_adjoint_and_bilinear_forms →ₐ[ℚ] L).toRingHom =
        φ.comp (algebraMap lie_adjoint_and_bilinear_forms E) := poly_ring_hom_unique (by simp [hx, ι]) (by simp [hy, ι])
    rw [show φ (ι g) = (φ.comp (algebraMap lie_adjoint_and_bilinear_forms E)) g from rfl, ← this]
    exact SetLike.coe_mem _
  have h_residual_in_adjoin_2 : ∀ e : E, φ e ∈ L := by
    intro e
    obtain ⟨m, n, -, rfl⟩ := IsFractionRing.div_surjective (A := lie_adjoint_and_bilinear_forms) e
    rw [map_div₀]
    exact div_mem (h_bounded_height_structure m) (h_bounded_height_structure n)
  have hsum : ∀ z : K, ∃ c : ℕ → E, z = ∑ i ∈ Finset.range 3, φ (c i) * s ^ i := by
    intro z
    obtain ⟨r, hr, rfl⟩ := h_deformation z
    exact ⟨r.coeff, poly_eval_degree_lt_3_expansion φ s r hr⟩
  have hfin : FiniteDimensional L K := by
    refine Module.Finite.of_fg_top ⟨(Finset.range 3).image (s ^ ·), ?_⟩
    refine eq_top_iff.2 fun z _ => ?_
    obtain ⟨c, rfl⟩ := hsum z
    refine Submodule.sum_mem _ fun i hi => ?_
    have : φ (c i) * s ^ i = (⟨φ (c i), h_residual_in_adjoin_2 (c i)⟩ : L) • s ^ i := rfl
    rw [this]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
    exact ⟨i, by simpa using hi, rfl⟩
  have hindep : AlgebraicIndependent ℚ ![x, y] := by
    have h0 : AlgebraicIndependent ℚ ((Bivariate.equivMvPolynomial (R := ℚ)).symm ∘ MvPolynomial.X :
        Fin 2 → lie_adjoint_and_bilinear_forms) := (MvPolynomial.algebraicIndependent_X (Fin 2) ℚ).map'
          (Bivariate.equivMvPolynomial (R := ℚ)).symm.injective
    have hinj : Function.Injective ((φ.comp (algebraMap lie_adjoint_and_bilinear_forms E)).toRatAlgHom : lie_adjoint_and_bilinear_forms →ₐ[ℚ] K) :=
      fun u v huv => IsFractionRing.injective lie_adjoint_and_bilinear_forms E (φ.injective huv)
    convert h0.map' hinj using 1
    funext i
    fin_cases i <;> simp [Bivariate.equivMvPolynomial, hx, hy, ι]
  refine ⟨⟨x, y, derivation_from_split_ring_hom (Ψ 1 0) (hΨ 1 0), derivation_from_split_ring_hom (Ψ 0 1) (hΨ 0 1), hindep,
    fun z => (Algebra.IsAlgebraic.of_finite L K).isAlgebraic z, ?_⟩, s, ?_, hfin, ?_, ?_⟩
  · simp [derivation_from_split_eq_snd, h_frobenius_lift, h_psi_y]
  · refine eq_top_iff.2 fun z _ => ?_
    obtain ⟨c, rfl⟩ := hsum z
    have h_valuation_comap : L ≤ ℚ⟮x, y, s⟯ := adjoin.mono ℚ _ _ (by
      intro w hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢; tauto)
    have hs' : s ∈ ℚ⟮x, y, s⟯ := subset_adjoin ℚ _ (by simp)
    exact sum_mem fun i _ => mul_mem (h_valuation_comap (h_residual_in_adjoin_2 (c i))) (pow_mem hs' i)
  · have hc : ∀ q : ℚ, φ (algebraMap lie_adjoint_and_bilinear_forms E (C (C q))) = (q : K) := fun q =>
      eq_ratCast ((φ.comp (algebraMap lie_adjoint_and_bilinear_forms E)).comp (C.comp C)) q
    simp only [integral_data.over_of_apply, homogeneous_form_eval_diophantine_approximation_main_2]
    simpa only [ι, map_sub, hc] using hs
  · intro F _ _ p hp R hR
    exact constraint_vector f a b hab φ s hs hind F p hp R hR

end abelian_data

theorem def_structured_instance : abelian_data := by
  intro f a b hm hd hab hs
  have corollary_Q : ι (f - C (C b)) ≠ 0 := by
    intro h
    have h' : f - C (C b) = 0 := IsFractionRing.injective lie_adjoint_and_bilinear_forms E (by simpa [ι] using h)
    rw [sub_eq_zero] at h'
    rw [h', natDegree_C] at hd
    omega
  set u : E := ι (f - C (C a)) / ι (f - C (C b)) with hu
  set g : E[X] := X ^ 3 - C u with hg
  have h_nat_degree_bound : g.Monic := monic_X_pow_sub_C u (by norm_num)
  have total_coeff_degree : g.degree = 3 := degree_X_pow_sub_C (by norm_num) u
  have : Fact (Irreducible g) := ⟨X_pow_sub_C_irreducible_of_prime Nat.prime_three
    (abelian_data.ratio_of_shifted_roots_not_cube f a b hm hd hab hs)⟩
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ r : E[X], r.eval₂ (AdjoinRoot.of g) (AdjoinRoot.root g) = AdjoinRoot.mk g r := by
    intro r
    rw [← AdjoinRoot.aeval_eq, aeval_def, AdjoinRoot.algebraMap_eq]
  have bounded_integral_power_and_root : AdjoinRoot.root g ^ 3 - AdjoinRoot.of g u = 0 := by
    calc AdjoinRoot.root g ^ 3 - AdjoinRoot.of g u
        = g.eval₂ (AdjoinRoot.of g) (AdjoinRoot.root g) := by simp [hg]
      _ = 0 := AdjoinRoot.eval₂_root g
  have hs' : AdjoinRoot.root g ^ 3 * AdjoinRoot.of g (ι (f - C (C b))) =
      AdjoinRoot.of g (ι (f - C (C a))) := by
    have hb' : AdjoinRoot.of g (ι (f - C (C b))) ≠ 0 := (_root_.map_ne_zero _).2 corollary_Q
    rw [sub_eq_zero.1 bounded_integral_power_and_root, hu, map_div₀, div_mul_cancel₀ _ hb']
  obtain ⟨Ψ, hΨ, h_frobenius_lift, h_psi_y⟩ := abelian_data.exists_ring_hom_to_trivSqZeroExt f a b hm hd g hg
  refine ⟨AdjoinRoot g, inferInstance, inferInstance, ?_⟩
  refine abelian_data.existence_of_torsion_point_and_specialization f a b hab (AdjoinRoot.of g) (AdjoinRoot.root g) hs' (fun z => ?_)
    (fun r hr h => ?_) Ψ hΨ h_frobenius_lift h_psi_y
  · induction z using AdjoinRoot.induction_on with
    | ih p =>
      refine ⟨p %ₘ g, total_coeff_degree ▸ degree_modByMonic_lt p h_nat_degree_bound, ?_⟩
      rw [homogeneous_form_eval_diophantine_approximation_main_2, AdjoinRoot.mk_eq_mk, modByMonic_eq_sub_mul_div p g, sub_sub_cancel]
      exact dvd_mul_right _ _
  · rw [homogeneous_form_eval_diophantine_approximation_main_2, AdjoinRoot.mk_eq_zero] at h
    exact eq_zero_of_dvd_of_degree_lt h (total_coeff_degree ▸ hr)

end bounded_height_framework.valid_construction.bivariate_transcendence_valuation
