module
public import Mathlib

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.weighted_degree_support
open MvPolynomial

variable {σ τ : Type} {f : σ → τ} {e : σ → ℕ}

variable (f e) in
def up : (σ →₀ ℕ) →+ (τ →₀ ℕ) :=
  Finsupp.liftAddHom fun v => (Finsupp.singleAddHom (f v)).comp (AddMonoidHom.mulLeft (e v))

theorem up_single (v : σ) (k : ℕ) :
    up f e (Finsupp.single v k) = Finsupp.single (f v) (e v * k) := by
  rw [up, Finsupp.liftAddHom_apply_single]
  rfl

theorem up_apply_injective (hf : Function.Injective f) (a : σ →₀ ℕ) (v : σ) : up f e a (f v) = e v * a v := by
  classical
  have key : (Finsupp.applyAddHom (f v)).comp (up f e) =
      (AddMonoidHom.mulLeft (e v)).comp (Finsupp.applyAddHom v) :=
    Finsupp.addHom_ext' fun u => AddMonoidHom.ext_nat <| by
      by_cases h : u = v
      · subst h
        simp [up_single]
      · simp [up_single, Finsupp.single_apply, h, hf.ne h]
  exact DFunLike.congr_fun key a

theorem up_zero_outside_range (a : σ →₀ ℕ) {w : τ} (hw : w ∉ Set.range f) : up f e a w = 0 := by
  classical
  have key : (Finsupp.applyAddHom w).comp (up f e) = 0 :=
    Finsupp.addHom_ext' fun u => AddMonoidHom.ext_nat <| by
      simp [up_single, Finsupp.single_apply]
      exact fun h => (hw ⟨u, h⟩).elim
  exact DFunLike.congr_fun key a

theorem shift_embedding_injective (hf : Function.Injective f) (he : ∀ v, e v ≠ 0) :
    Function.Injective (up f e) := by
  intro a b h
  ext v
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (he v))
  rw [← up_apply_injective hf, ← up_apply_injective hf, h]

theorem up_surjective_x [Finite σ] (hf : Function.Injective f) {b : τ →₀ ℕ}
    (h0 : ∀ w ∉ Set.range f, b w = 0) (hd : ∀ v, e v ∣ b (f v)) : ∃ a, up f e a = b := by
  refine ⟨Finsupp.equivFunOnFinite.symm fun v => b (f v) / e v, Finsupp.ext fun w => ?_⟩
  by_cases hw : w ∈ Set.range f
  · obtain ⟨v, rfl⟩ := hw
    rw [up_apply_injective hf, Finsupp.coe_equivFunOnFinite_symm]
    exact Nat.mul_div_cancel' (hd v)
  · rw [up_zero_outside_range _ hw, h0 w hw]

theorem finsupp_weight_up {w : σ → ℝ} {w' : τ → ℝ} (h : ∀ v, e v * w' (f v) = w v) (a : σ →₀ ℕ) :
    Finsupp.weight w' (up f e a) = Finsupp.weight w a := by
  have key : (Finsupp.weight w').comp (up f e) = Finsupp.weight w :=
    Finsupp.addHom_ext' fun u => AddMonoidHom.ext_nat <| by
      simpa [up_single, Finsupp.weight_single, nsmul_eq_mul] using h u
  exact DFunLike.congr_fun key a

variable {K : Type} [CommRing K]

theorem up_monomial_one {A : Type} [CommRing A] [Algebra K A]
    {φ : MvPolynomial σ K →ₐ[K] MvPolynomial τ A} (hφ : ∀ v, φ (X v) = X (f v) ^ e v)
    (a : σ →₀ ℕ) : φ (monomial a 1) = monomial (up f e a) 1 := by
  refine a.induction (by simp) fun u k a _ _ ih => ?_
  rw [monomial_single_add, map_mul, map_pow, hφ, ih, map_add, up_single, monomial_single_add,
    pow_mul]

theorem up_monomial_general {φ : MvPolynomial σ K →ₐ[K] MvPolynomial τ K}
    (hφ : ∀ v, φ (X v) = X (f v) ^ e v) (a : σ →₀ ℕ) (c : K) :
    φ (monomial a c) = monomial (up f e a) c := by
  rw [← mul_one c, ← C_mul_monomial, map_mul, algHom_C, algebraMap_eq, up_monomial_one hφ,
    C_mul_monomial]

theorem up_support_preimage {φ : MvPolynomial σ K →ₐ[K] MvPolynomial τ K}
    (hφ : ∀ v, φ (X v) = X (f v) ^ e v) {Q : MvPolynomial σ K} {b : τ →₀ ℕ}
    (hb : b ∈ (φ Q).support) : ∃ a ∈ Q.support, up f e a = b := by
  classical
  by_contra! kernel_nonzero
  rw [mem_support_iff, Q.as_sum, map_sum, coeff_sum] at hb
  refine hb (Finset.sum_eq_zero fun a ha => ?_)
  rw [up_monomial_general hφ, coeff_monomial, if_neg (kernel_nonzero a ha)]

theorem up_preimage_exists {φ : MvPolynomial σ K →ₐ[K] MvPolynomial τ K}
    (hφ : ∀ v, φ (X v) = X (f v) ^ e v) {R : MvPolynomial τ K}
    (hR : ∀ b ∈ R.support, ∃ a, up f e a = b) :
    ∃ Q, φ Q = R ∧ ∀ a ∈ Q.support, up f e a ∈ R.support := by
  classical
  choose! g hg using hR
  refine ⟨∑ b ∈ R.support, monomial (g b) (R.coeff b), ?_, fun a ha => ?_⟩
  · refine (map_sum φ _ _).trans ((Finset.sum_congr rfl fun b hb => ?_).trans R.as_sum.symm)
    rw [up_monomial_general hφ, hg b hb]
  · obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.1 (support_sum ha)
    obtain rfl := Finset.mem_singleton.1 (support_monomial_subset hab)
    rwa [hg b hb]

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.weighted_degree_support
