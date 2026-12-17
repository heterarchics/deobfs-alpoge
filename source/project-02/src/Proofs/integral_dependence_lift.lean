module
public import Proofs.fast_growing_dependence_bounds
public import Proofs.integral_extension

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.bounded_height_integral_dependence
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

theorem ring_hom_commutes_with_aeval_adic_valuation_main_theorems {A B σ : Type} [CommRing A] [CommRing B] (k : A →+* B) (x : σ → A) (p : MvPolynomial σ ℤ) :
    k (aeval x p) = aeval (k ∘ x) p := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

theorem isIntegral_trans_2 {K : Type} [CommRing K] [Algebra ℚ K] {B S : Subalgebra ℚ K} (h : B ≤ S) {x : K}
    (hx : IsIntegral B x) : IsIntegral S x := by
  obtain ⟨p, hm, hp⟩ := hx
  exact ⟨p.map (Subalgebra.inclusion h).toRingHom, hm.map _, by rw [Polynomial.eval₂_map]; exact hp⟩

theorem algebraic_independent_extension_bounded_height_integral_dependence {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] [IsAlgClosed L]
    {r : ℕ} {ι : Type} [Fintype ι] (y : Fin r → K) (hy : AlgebraicIndependent ℚ y) (w : ι → K)
    (hw : ∀ i, IsIntegral (Algebra.adjoin ℚ (Set.range y)) (w i)) (t : ι → ℤ) (P : MvPolynomial (Option (Fin r)) ℚ)
    (hP : aeval (fun o : Option (Fin r) => o.elim (∑ i, (t i : K) * w i) y) P = 0)
    (hgen : ∀ Q : MvPolynomial (Option (Fin r)) ℚ,
      aeval (fun o : Option (Fin r) => o.elim (∑ i, (t i : K) * w i) y) Q = 0 → P ∣ Q)
    (y' : Fin r → L) (α : L) (hα : aeval (fun o : Option (Fin r) => o.elim α y') P = 0) :
    ∃ v : ι → L, zero_preserving_map (Sum.elim y w) (Sum.elim y' v) ∧ ∑ i, (t i : L) * v i = α := by
  classical
  set u : K := ∑ i, (t i : K) * w i with h_u_exists_2
  let combined_map_first_component : MvPolynomial (Option (Fin r)) ℚ →ₐ[ℚ] K := aeval fun o => o.elim u y
  let chi_zero_eq_y : MvPolynomial (Option (Fin r)) ℚ →ₐ[ℚ] L := aeval fun o => o.elim α y'
  have existence_of_differentiable_determinant_function : ∀ p, combined_map_first_component p = 0 → chi_zero_eq_y p = 0 := fun p hp => by
    obtain ⟨q, rfl⟩ := hgen p hp
    rw [map_mul, show chi_zero_eq_y P = 0 from hα, zero_mul]
  let S0 : Subalgebra ℚ K := combined_map_first_component.range
  let f : MvPolynomial (Option (Fin r)) ℚ →+* S0 := combined_map_first_component.rangeRestrict.toRingHom
  have hf : Function.Surjective f := combined_map_first_component.rangeRestrict_surjective
  let h_chi_prop_3 : S0 →+* L := RingHom.liftOfSurjective f hf ⟨chi_zero_eq_y.toRingHom, fun p hp =>
    RingHom.mem_ker.mpr (existence_of_differentiable_determinant_function p (by simpa [f] using congrArg Subtype.val (RingHom.mem_ker.mp hp)))⟩
  have h_cont_diff_3 : ∀ p, h_chi_prop_3 (f p) = chi_zero_eq_y p := fun p => RingHom.liftOfSurjective_comp_apply f hf _ p
  let S1 : Subalgebra ℚ K := Algebra.adjoin ℚ (Set.range (Sum.elim y w))
  have h_y_in_s0 : ∀ k, y k ∈ S0 := fun k => ⟨X (some k), by simp [combined_map_first_component]⟩
  have h_u_in_s1 : u ∈ S1 := Subalgebra.sum_mem _ fun i _ =>
    Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _) (Algebra.subset_adjoin ⟨Sum.inr i, rfl⟩)
  have s0_le_s1 : S0 ≤ S1 := by
    rintro _ ⟨p, rfl⟩
    change combined_map_first_component p ∈ S1
    induction p using MvPolynomial.induction_on with
    | C a => simpa [combined_map_first_component] using S1.algebraMap_mem a
    | add p q hp hq => rw [map_add]; exact S1.add_mem hp hq
    | mul_X p o hp =>
      rw [map_mul]
      refine S1.mul_mem hp ?_
      cases o with
      | none => rw [show combined_map_first_component (X none) = u by simp [combined_map_first_component]]; exact h_u_in_s1
      | some k => rw [show combined_map_first_component (X (some k)) = y k by simp [combined_map_first_component]]; exact Algebra.subset_adjoin ⟨Sum.inl k, rfl⟩
  letI : Algebra S0 S1 := (Subalgebra.inclusion s0_le_s1).toRingHom.toAlgebra
  let χ : S1 →ₐ[S0] K := { toRingHom := S1.val.toRingHom, commutes' := fun _ => rfl }
  have h_adjoin_le : Algebra.adjoin ℚ (Set.range y) ≤ S0 := Algebra.adjoin_le (by rintro _ ⟨k, rfl⟩; exact h_y_in_s0 k)
  have h_integrable_chi_q : ∀ s : S1, IsIntegral S0 (s : K) := by
    have hle : S1 ≤ (integralClosure S0 K).restrictScalars ℚ := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
      cases j with
      | inl k => exact isIntegral_algebraMap (R := S0) (A := K) (x := ⟨y k, h_y_in_s0 k⟩)
      | inr i => exact isIntegral_trans_2 h_adjoin_le (hw i)
    intro s
    have := hle s.2
    rwa [Subalgebra.mem_restrictScalars, mem_integralClosure_iff] at this
  obtain ⟨ψ, hψ, -⟩ := def_main_prop_3.cast_succ_2 (R := S0) (S := S1) (F := K) (L := L) Subtype.val_injective χ 1
    one_ne_zero (fun s => ⟨0, by rw [pow_zero, one_smul]; exact h_integrable_chi_q s⟩) h_chi_prop_3 (by rw [map_one]; exact one_ne_zero)
  have h_psi_inclusion : ∀ s : S0, ψ (Subalgebra.inclusion s0_le_s1 s) = h_chi_prop_3 s := fun s => RingHom.congr_fun hψ s
  let eval_term : Fin r ⊕ ι → S1 := fun j => ⟨Sum.elim y w j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  let v : ι → L := fun i => ψ (eval_term (Sum.inr i))
  have hgy : ∀ k, ψ (eval_term (Sum.inl k)) = y' k := fun k => by
    have : eval_term (Sum.inl k) = Subalgebra.inclusion s0_le_s1 (f (X (some k))) := Subtype.ext (by simp [eval_term, f, combined_map_first_component])
    rw [this, h_psi_inclusion, h_cont_diff_3]
    simp [chi_zero_eq_y]
  have hgu : ψ ⟨u, h_u_in_s1⟩ = α := by
    have : (⟨u, h_u_in_s1⟩ : S1) = Subalgebra.inclusion s0_le_s1 (f (X none)) := Subtype.ext (by simp [f, combined_map_first_component])
    rw [this, h_psi_inclusion, h_cont_diff_3]
    simp [chi_zero_eq_y]
  have hcomp : ψ ∘ eval_term = Sum.elim y' v := by
    funext j
    cases j with
    | inl k => exact hgy k
    | inr i => rfl
  refine ⟨v, fun F hF => ?_, ?_⟩
  · have h1 : ((aeval eval_term F : S1) : K) = 0 := by
      rw [← hF]
      exact ring_hom_commutes_with_aeval_adic_valuation_main_theorems S1.val.toRingHom eval_term F
    have h0 : aeval eval_term F = 0 := Subtype.ext h1
    calc aeval (Sum.elim y' v) F = aeval (ψ ∘ eval_term) F := by rw [hcomp]
      _ = ψ (aeval eval_term F) := (ring_hom_commutes_with_aeval_adic_valuation_main_theorems ψ eval_term F).symm
      _ = 0 := by rw [h0, map_zero]
  · have hsum : (∑ i, (t i : S1) * eval_term (Sum.inr i)) = ⟨u, h_u_in_s1⟩ := Subtype.ext (by simp [eval_term, u])
    calc ∑ i, (t i : L) * v i = ψ (∑ i, (t i : S1) * eval_term (Sum.inr i)) := by simp [v, map_sum]
      _ = α := by rw [hsum, hgu]

end valuation_height_bounds_3.derivation_height_main.bounded_height_integral_dependence
