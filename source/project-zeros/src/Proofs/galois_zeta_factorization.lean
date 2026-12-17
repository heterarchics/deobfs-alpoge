module

public import Proofs.positive_type_character
public import Proofs.height_restriction_subfield
public import Proofs.galois_dedekind_zeta
public import Proofs.galois_l_function_identity
public import Mathlib.FieldTheory.Galois.Basic

@[expose] public section

namespace spectral_character_approximation.l_function_analytic.galois_zeta_factorization

open NumberField

open scoped Classical in
theorem galois_zeta_factorization_2 {F M : Type} [Field F] [NumberField F] [Field M]
    [NumberField M] [Algebra F M] [IsGalois F M] (H : Subgroup Gal(M/F)) [H.Normal] {s : ℂ}
    (hs : 1 < s.re) :
    Complex.exp (L_function_series (fun g : Gal(M/F) => if g ∈ H then (H.index : ℂ) else 0) s) =
      dedekindZeta (IntermediateField.fixedField H) s := by
  have hmem : ∀ g : Gal(M/F),
      g ∈ H ↔ AlgEquiv.restrictNormalHom (IntermediateField.fixedField H) g = 1 := by
    intro g
    rw [← MonoidHom.mem_ker, IntermediateField.restrictNormalHom_ker,
      IntermediateField.fixingSubgroup_fixedField]
  have hidx : (H.index : ℂ) = (Module.finrank F (IntermediateField.fixedField H) : ℂ) := by
    have h1 : H.index = Nat.card Gal(IntermediateField.fixedField H/F) :=
      Nat.card_congr (IsGalois.normalAutEquivQuotient H).toEquiv
    rw [h1, IsGalois.card_aut_eq_finrank]
  have h_sum_elim_eq : (fun g : Gal(M/F) => if g ∈ H then (H.index : ℂ) else 0) =
      fun g => (fun x : Gal(IntermediateField.fixedField H/F) =>
        if x = 1 then (Module.finrank F (IntermediateField.fixedField H) : ℂ) else 0)
        (AlgEquiv.restrictNormalHom (IntermediateField.fixedField H) g) := by
    funext g
    simp only [hmem g, hidx]
  have nonvanishing_log_representation : L_function_series (fun g : Gal(M/F) => if g ∈ H then (H.index : ℂ) else 0) s =
      L_function_series (L := IntermediateField.fixedField H) (fun x : Gal(IntermediateField.fixedField H/F) =>
        if x = 1 then (Module.finrank F (IntermediateField.fixedField H) : ℂ) else 0) s := by
    rw [h_sum_elim_eq]
    unfold L_function_series
    congr 1
    funext vj
    unfold height_one_spectrum_term
    rw [galois_l_function.height_restriction_normal_subfield (L := IntermediateField.fixedField H)
      (fun x : Gal(IntermediateField.fixedField H/F) =>
        if x = 1 then (Module.finrank F (IntermediateField.fixedField H) : ℂ) else 0)
      vj.1 (vj.2 + 1) (by omega)]
  rw [nonvanishing_log_representation, height_one_prime_norm_galois_lfunction.galois_weight_l_function_identity hs,
    galois_l_function.exp_of_galois_sum_equals_dedekind_zeta (K := IntermediateField.fixedField H) (L := IntermediateField.fixedField H) hs]

end spectral_character_approximation.l_function_analytic.galois_zeta_factorization
