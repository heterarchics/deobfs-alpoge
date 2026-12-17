module

public import Proofs.bivariate_poly_bijection

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.bivariate_transcendence_valuation
open Polynomial

namespace abelian_data

theorem poly_ring_hom_unique {S : Type*} [Semiring S] {g h : lie_adjoint_and_bilinear_forms →+* S} (h₁ : g (C X) = h (C X))
    (h₂ : g X = h X) : g = h := by
  refine Polynomial.ringHom_ext (fun c => ?_) h₂
  have : g.comp C = h.comp C :=
    Polynomial.ringHom_ext (fun q => RingHom.congr_fun (Subsingleton.elim
      ((g.comp C).comp C) ((h.comp C).comp C)) q) h₁
  exact RingHom.congr_fun this c

section Dual

variable (g : E[X])

abbrev triv_sq_zero_ext_fst_ring_hom : TrivSqZeroExt (AdjoinRoot g) (AdjoinRoot g) →+* AdjoinRoot g :=
  (TrivSqZeroExt.fstHom (AdjoinRoot g) (AdjoinRoot g) (AdjoinRoot g)).toRingHom

def eval_pair_to_triv_sq_zero_ext (α β : AdjoinRoot g) : lie_adjoint_and_bilinear_forms →+* TrivSqZeroExt (AdjoinRoot g) (AdjoinRoot g) :=
  eval₂RingHom (eval₂RingHom ((TrivSqZeroExt.inlHom _ _).comp
      ((AdjoinRoot.of g).comp ((algebraMap lie_adjoint_and_bilinear_forms E).comp (algebraMap ℚ lie_adjoint_and_bilinear_forms))))
    (TrivSqZeroExt.inl (AdjoinRoot.of g (ι (C X))) + TrivSqZeroExt.inr α))
    (TrivSqZeroExt.inl (AdjoinRoot.of g (ι X)) + TrivSqZeroExt.inr β)

theorem eval_pair_fst_eq_adjoin_root_of (α β : AdjoinRoot g) (m : lie_adjoint_and_bilinear_forms) :
    (eval_pair_to_triv_sq_zero_ext g α β m).fst = AdjoinRoot.of g (ι m) := by
  have : (triv_sq_zero_ext_fst_ring_hom g).comp (eval_pair_to_triv_sq_zero_ext g α β) = (AdjoinRoot.of g).comp (algebraMap lie_adjoint_and_bilinear_forms E) :=
    poly_ring_hom_unique (by simp [eval_pair_to_triv_sq_zero_ext, ι]) (by simp [eval_pair_to_triv_sq_zero_ext, ι])
  exact RingHom.congr_fun this m

variable [Fact (Irreducible g)]

theorem eval_pair_maps_nonzero_divisors_to_units (α β : AdjoinRoot g) (m : nonZeroDivisors lie_adjoint_and_bilinear_forms) :
    IsUnit (eval_pair_to_triv_sq_zero_ext g α β m) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, eval_pair_fst_eq_adjoin_root_of, isUnit_iff_ne_zero]
  exact (map_ne_zero_iff _ (AdjoinRoot.of g).injective).2
    (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors m.2)

def lift_to_triv_sq_zero_ext (α β : AdjoinRoot g) : E →+* TrivSqZeroExt (AdjoinRoot g) (AdjoinRoot g) :=
  IsLocalization.lift (M := nonZeroDivisors lie_adjoint_and_bilinear_forms) (eval_pair_maps_nonzero_divisors_to_units g α β)

theorem fst_of_pair_eq_root (α β : AdjoinRoot g) (e : E) : (lift_to_triv_sq_zero_ext g α β e).fst = AdjoinRoot.of g e := by
  have : (triv_sq_zero_ext_fst_ring_hom g).comp (lift_to_triv_sq_zero_ext g α β) = AdjoinRoot.of g :=
    IsLocalization.ringHom_ext (nonZeroDivisors lie_adjoint_and_bilinear_forms) (RingHom.ext fun m => by
      simp [lift_to_triv_sq_zero_ext, IsLocalization.lift_eq, eval_pair_fst_eq_adjoin_root_of, ι])
  exact RingHom.congr_fun this e

instance adjoinRoot_charZero : CharZero (AdjoinRoot g) :=
  charZero_of_injective_ringHom (AdjoinRoot.of g).injective

def trivSqZeroExt_element (u : E) (α β : AdjoinRoot g) : TrivSqZeroExt (AdjoinRoot g) (AdjoinRoot g) :=
  TrivSqZeroExt.inl (AdjoinRoot.root g) +
    TrivSqZeroExt.inr ((lift_to_triv_sq_zero_ext g α β u).snd / (3 * AdjoinRoot.root g ^ 2))

theorem eval_of_trivSqZeroExt_element (u : E) (hu : u ≠ 0) (hg : g = X ^ 3 - C u) (α β : AdjoinRoot g) :
    g.eval₂ (lift_to_triv_sq_zero_ext g α β) (trivSqZeroExt_element g u α β) = 0 := by
  have key : (X ^ 3 - C u : E[X]).eval₂ (AdjoinRoot.of g) (AdjoinRoot.root g) = 0 := by
    rw [← hg]; exact AdjoinRoot.eval₂_root g
  simp only [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at key
  have hs : AdjoinRoot.root g ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num), eq_comm, map_eq_zero_iff _ (AdjoinRoot.of g).injective] at key
    exact hu key
  rw [congrArg (fun q : E[X] => q.eval₂ (lift_to_triv_sq_zero_ext g α β) (trivSqZeroExt_element g u α β)) hg]
  simp only [eval₂_sub, eval₂_X_pow, eval₂_C]
  ext
  · simp [trivSqZeroExt_element, fst_of_pair_eq_root, key]
  · simp only [TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_pow, trivSqZeroExt_element, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inl,
      TrivSqZeroExt.snd_inr, add_zero, zero_add, TrivSqZeroExt.snd_zero, smul_eq_mul, nsmul_eq_mul]
    rw [show Nat.pred 3 = 2 from rfl]
    field_simp
    ring

end Dual

theorem quotient_of_shifted_monic_nonzero (f : lie_adjoint_and_bilinear_forms) (a b : ℚ) (hm : f.Monic) (hd : 1 ≤ f.natDegree) :
    ι (f - C (C a)) / ι (f - C (C b)) ≠ 0 := by
  have hpos : 0 < f.degree := natDegree_pos_iff_degree_pos.1 hd
  have kernel_nonzero : ∀ c : ℚ, ι (f - C (C c)) ≠ 0 := fun c => by
    refine (map_ne_zero_iff _ (IsFractionRing.injective lie_adjoint_and_bilinear_forms E)).2 ?_
    exact (hm.sub_of_left (lt_of_le_of_lt degree_C_le hpos)).ne_zero
  exact div_ne_zero (kernel_nonzero a) (kernel_nonzero b)

theorem exists_ring_hom_to_trivSqZeroExt (f : lie_adjoint_and_bilinear_forms) (a b : ℚ) (hm : f.Monic) (hd : 1 ≤ f.natDegree)
    (g : E[X]) [Fact (Irreducible g)] (hg : g = X ^ 3 - C (ι (f - C (C a)) / ι (f - C (C b)))) :
    ∃ Ψ : AdjoinRoot g → AdjoinRoot g →
        AdjoinRoot g →+* TrivSqZeroExt (AdjoinRoot g) (AdjoinRoot g),
      (∀ α β z, (Ψ α β z).fst = z) ∧ (∀ α β, (Ψ α β (AdjoinRoot.of g (ι (C X)))).snd = α) ∧
        ∀ α β, (Ψ α β (AdjoinRoot.of g (ι X))).snd = β := by
  set u := ι (f - C (C a)) / ι (f - C (C b))
  have hu : u ≠ 0 := quotient_of_shifted_monic_nonzero f a b hm hd
  refine ⟨fun α β =>
    AdjoinRoot.lift (lift_to_triv_sq_zero_ext g α β) (trivSqZeroExt_element g u α β) (eval_of_trivSqZeroExt_element g u hu hg α β),
    fun α β z => ?_, fun α β => ?_, fun α β => ?_⟩
  · induction z using AdjoinRoot.induction_on with
    | ih p =>
      rw [AdjoinRoot.lift_mk]
      change triv_sq_zero_ext_fst_ring_hom g _ = _
      rw [hom_eval₂, ← AdjoinRoot.aeval_eq, aeval_def, AdjoinRoot.algebraMap_eq]
      congr 1
      · exact RingHom.ext fun e => fst_of_pair_eq_root g α β e
      · simp [trivSqZeroExt_element]
  · simp [AdjoinRoot.lift_of, lift_to_triv_sq_zero_ext, IsLocalization.lift_eq, eval_pair_to_triv_sq_zero_ext, ι]
  · simp [AdjoinRoot.lift_of, lift_to_triv_sq_zero_ext, IsLocalization.lift_eq, eval_pair_to_triv_sq_zero_ext, ι]

end abelian_data

end bounded_height_framework.valid_construction.bivariate_transcendence_valuation
