module
public import Proofs.option_indexed_family
public import Proofs.modular_reduction_crt
public import Proofs.crt_independence_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.option_indexed_families
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field
open entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem pairing_congruence_from_componentwise (E : main_structure_spectral_character_approximation L) {ι : Type} [Fintype ι] [DecidableEq ι] {q₀ q₁ : ℕ} [NeZero q₀]
    [NeZero q₁] {q : ι → ℕ} [∀ z, NeZero (q z)] (X₀ : product_finite_type → vec_mod_q E.w.D q₀) (X₁ : product_finite_type → vec_mod_q E.w.D q₁)
    (X : ∀ z, product_finite_type → vec_mod_q E.w.D (q z)) (h : uniform_random_variable (fun o => (X₀ o, X₁ o, fun z => X z o))) :
    E.family_independence (option_option_family_morphism X₀ X₁ X) := by
  let e : (∀ i, vec_mod_q E.w.D (option_option_indexed_nat q₀ q₁ q i)) ≃ vec_mod_q E.w.D q₀ × vec_mod_q E.w.D q₁ × (∀ z, vec_mod_q E.w.D (q z)) :=
    Equiv.piOptionEquivProd.trans (Equiv.prodCongr (Equiv.refl _) Equiv.piOptionEquivProd)
  have hu := indep_equiv_map h e.symm
  unfold main_structure_spectral_character_approximation.family_independence
  convert hu using 2 with o
  funext i
  rcases i with _ | _ | z <;> rfl

theorem congruence_modulus_combination (E : main_structure_spectral_character_approximation L) {ι : Type} [Fintype ι] [DecidableEq ι] {r e N : ℕ} [NeZero N] (hasFDeriv_re_of_hasDerivAt : r ≤ e)
    (A : product_finite_type → vec_mod_q E.w.D (E.P ^ r)) (H' : product_finite_type → vec_mod_q E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (V : product_finite_type → vec_mod_q E.w.D N)
    (T : ι → product_finite_type → vec_mod_q E.w.D (E.P ^ e)) (h : uniform_random_variable (fun o => ((A o, H' o), (V o, fun z => T z o)))) :
    uniform_random_variable (fun o => (V o, (fun j => (((A o j).val + E.P ^ r * (H' o j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4))),
      fun z => T z o)) := by
  obtain ⟨h_subgroup_le, mem_v, hI⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h
  have key : ∀ (N' : ℕ) [NeZero N'], E.P ^ r * (E.P ^ (e - r) * E.Υ ^ 4) = N' →
      uniform_random_variable (fun o (j : E.w.D) => (((A o j).val + E.P ^ r * (H' o j).val : ℕ) : ZMod N')) := by
    intro N' _ hN
    subst hN
    exact (sieve_data_structure_spectral_character_approximation.lift_top_mod_p_pow_r A H' h_subgroup_le).1
  have hW := key (E.P ^ e * E.Υ ^ 4) (by rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hasFDeriv_re_of_hasDerivAt])
  have h_sum_elim_eq : measurable_wrt (fun o (j : E.w.D) => (((A o j).val + E.P ^ r * (H' o j).val : ℕ) :
      ZMod (E.P ^ e * E.Υ ^ 4))) (shifted_pair A H') := by
    intro ω ω' hω
    obtain ⟨h1, h2⟩ := Prod.mk.inj hω
    simp only [h1, h2]
  have h_deriv_integrable := hI.mono h_sum_elim_eq (indep_self _)
  have hp := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hW, mem_v, h_deriv_integrable⟩
  let e' : vec_mod_q E.w.D (E.P ^ e * E.Υ ^ 4) × (vec_mod_q E.w.D N × (ι → vec_mod_q E.w.D (E.P ^ e))) ≃
      vec_mod_q E.w.D N × vec_mod_q E.w.D (E.P ^ e * E.Υ ^ 4) × (ι → vec_mod_q E.w.D (E.P ^ e)) :=
    { toFun := fun x => (x.2.1, x.1, x.2.2), invFun := fun x => (x.2.1, x.1, x.2.2),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  exact indep_equiv_map hp e'

theorem negation_cast_zmod (E : main_structure_spectral_character_approximation L) {r q : ℕ} [NeZero q] (hd : E.P ^ r ∣ q) (X : product_finite_type → vec_mod_q E.w.D q) (o : product_finite_type)
    (j : E.w.D) : E.lift_to_power r (fun ω j => -X ω j) o j = -ZMod.castHom hd (ZMod (E.P ^ r)) (X o j) := by
  rw [elliptic_crt_lift.is_zmod_reduction, zmod_val_cast_eq_hom hd, map_neg]

theorem pairing_congruence_via_split (E : main_structure_spectral_character_approximation L) {ι : Type} [Fintype ι] [DecidableEq ι] {r e : ℕ} (hasFDeriv_re_of_hasDerivAt : r ≤ e)
    (X : product_finite_type → vec_mod_q E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : product_finite_type → vec_mod_q E.w.D (E.P ^ e))
    (H H' : product_finite_type → vec_mod_q E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → product_finite_type → vec_mod_q E.w.D (E.P ^ e))
    (hU : uniform_random_variable (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω))) :
    E.family_independence (option_option_family_morphism (q := fun _ => E.P ^ e) (E.add_mod_q X Y)
        (E.lift_mod_n r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) T) := by
  have modular_difference_expression_derivative : E.P ^ r ∣ E.P ^ e * E.Υ ^ 2 := Dvd.dvd.mul_right (pow_dvd_pow _ hasFDeriv_re_of_hasDerivAt) _
  have moller_character_formula : E.P ^ r ∣ E.P ^ e := pow_dvd_pow _ hasFDeriv_re_of_hasDerivAt
  let lift : vec_mod_q E.w.D (E.P ^ e) → vec_mod_q E.w.D (E.P ^ e * E.Υ ^ 2) := fun y j => (((y j).val : ℕ) : ZMod _)
  let ne_pair_subtype : product_finite_type → (vec_mod_q E.w.D (E.P ^ e) × vec_mod_q E.w.D (E.P ^ (e - r) * E.Υ ^ 4) × (ι → vec_mod_q E.w.D (E.P ^ e))) ×
      vec_mod_q E.w.D (E.P ^ (e - r) * E.Υ ^ 4) := fun ω => ((Y ω, H ω, fun z => T z ω), H' ω)
  have h0 : uniform_random_variable (shifted_pair X ne_pair_subtype) := indep_equiv_map hU (Equiv.prodAssoc _ _ _)
  obtain ⟨hX, hR, hI⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h0
  obtain ⟨hU', hI'⟩ := hI.rel_update hX (fun x => Equiv.addRight (lift x.1.1))
  have h1 := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hU', hR, hI'⟩
  let c2 : vec_mod_q E.w.D (E.P ^ e * E.Υ ^ 2) →+ vec_mod_q E.w.D (E.P ^ r) :=
    AddMonoidHom.compLeft (ZMod.castHom modular_difference_expression_derivative (ZMod (E.P ^ r))).toAddMonoidHom E.w.D
  let c0 : vec_mod_q E.w.D (E.P ^ e) →+ vec_mod_q E.w.D (E.P ^ r) :=
    AddMonoidHom.compLeft (ZMod.castHom moller_character_formula (ZMod (E.P ^ r))).toAddMonoidHom E.w.D
  let f : vec_mod_q E.w.D (E.P ^ e * E.Υ ^ 2) × ((vec_mod_q E.w.D (E.P ^ e) × vec_mod_q E.w.D (E.P ^ (e - r) * E.Υ ^ 4) ×
      (ι → vec_mod_q E.w.D (E.P ^ e))) × vec_mod_q E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) →+
      (vec_mod_q E.w.D (E.P ^ r) × vec_mod_q E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) ×
      (vec_mod_q E.w.D (E.P ^ e * E.Υ ^ 2) × (ι → vec_mod_q E.w.D (E.P ^ e))) :=
    AddMonoidHom.mk' (fun x => ((-c2 x.1 + c0 x.2.1.1, x.2.2), (x.1, x.2.1.2.2))) (fun a b => by
      simp only [Prod.fst_add, Prod.snd_add, map_add, neg_add, Prod.mk_add_mk, Prod.mk.injEq, and_true]
      abel)
  have hsurj : Function.Surjective f := by
    rintro ⟨⟨a, h'⟩, u, t⟩
    have hs : ∀ j, ∃ y, ZMod.castHom moller_character_formula (ZMod (E.P ^ r)) y = a j + c2 u j := fun j =>
      ZMod.ringHom_surjective _ _
    choose y hy using hs
    refine ⟨(u, ((y, 0, t), h')), ?_⟩
    have hc : c0 y = a + c2 u := funext hy
    show ((-c2 u + c0 y, h'), (u, t)) = ((a, h'), (u, t))
    rw [hc]
    congr 2
    abel
  have h2 := uniform_random_variable.comp h1 (surjective_add_hom_is_measurable f hsurj)
  have h3 : uniform_random_variable (fun o => ((E.lift_to_power r (fun ω j => -X ω j) o, H' o), (E.add_mod_q X Y o, fun z => T z o))) := by
    convert h2 using 2 with o
    refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext rfl rfl)
    funext j
    show E.lift_to_power r (fun ω j => -X ω j) o j =
      -ZMod.castHom modular_difference_expression_derivative (ZMod (E.P ^ r)) (X o j + (((Y o j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 2))) +
      ZMod.castHom moller_character_formula (ZMod (E.P ^ r)) (Y o j)
    rw [negation_cast_zmod E modular_difference_expression_derivative, map_add, map_natCast, zmod_val_cast_eq_hom moller_character_formula]
    ring
  exact pairing_congruence_from_componentwise E _ _ T (congruence_modulus_combination E hasFDeriv_re_of_hasDerivAt _ H' _ T h3)

theorem pairing_congruence_via_swap (E : main_structure_spectral_character_approximation L) {ι : Type} [Fintype ι] [DecidableEq ι] {r e : ℕ} (hasFDeriv_re_of_hasDerivAt : r ≤ e)
    (X : product_finite_type → vec_mod_q E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : product_finite_type → vec_mod_q E.w.D (E.P ^ e))
    (H H' : product_finite_type → vec_mod_q E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → product_finite_type → vec_mod_q E.w.D (E.P ^ e))
    (hU : uniform_random_variable (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω))) :
    E.family_independence (option_option_family_morphism (q := fun _ => E.P ^ e) (E.add_mod_q (E.lift_mod_n r Y H (E.P ^ e * E.Υ ^ 4)) X)
        (E.lift_mod_n r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) T) := by
  have modular_difference_expression_derivative : E.P ^ r ∣ E.P ^ e * E.Υ ^ 2 := Dvd.dvd.mul_right (pow_dvd_pow _ hasFDeriv_re_of_hasDerivAt) _
  have moller_character_formula : E.P ^ r ∣ E.P ^ e := pow_dvd_pow _ hasFDeriv_re_of_hasDerivAt
  let lift : vec_mod_q E.w.D (E.P ^ e * E.Υ ^ 2) → vec_mod_q E.w.D (E.P ^ e * E.Υ ^ 4) :=
    fun x j => (((x j).val : ℕ) : ZMod _)
  let ne_pair_subtype : product_finite_type → (vec_mod_q E.w.D (E.P ^ e * E.Υ ^ 2) × (ι → vec_mod_q E.w.D (E.P ^ e))) ×
      vec_mod_q E.w.D (E.P ^ (e - r) * E.Υ ^ 4) := fun ω => ((X ω, fun z => T z ω), H' ω)
  let e₁ : ((vec_mod_q E.w.D (E.P ^ e * E.Υ ^ 2) × vec_mod_q E.w.D (E.P ^ e) × vec_mod_q E.w.D (E.P ^ (e - r) * E.Υ ^ 4) ×
      (ι → vec_mod_q E.w.D (E.P ^ e))) × vec_mod_q E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) ≃
      (vec_mod_q E.w.D (E.P ^ e) × vec_mod_q E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) ×
      ((vec_mod_q E.w.D (E.P ^ e * E.Υ ^ 2) × (ι → vec_mod_q E.w.D (E.P ^ e))) × vec_mod_q E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) :=
    { toFun := fun x => ((x.1.2.1, x.1.2.2.1), ((x.1.1, x.1.2.2.2), x.2)),
      invFun := fun x => ((x.2.1.1, x.1.1, x.1.2, x.2.1.2), x.2.2),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have h0 : uniform_random_variable (shifted_pair (shifted_pair Y H) ne_pair_subtype) := indep_equiv_map hU e₁
  obtain ⟨h_graded_ideal_eval, hR, hI⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h0
  have hres := modular_reduction_crt_lift.preservation_under E r moller_character_formula Y H h_graded_ideal_eval
  have key : ∀ (N' : ℕ) [NeZero N'], E.P ^ r * (E.P ^ (e - r) * E.Υ ^ 4) = N' →
      uniform_random_variable (fun o (j : E.w.D) => (((E.lift_to_power r Y o j).val + E.P ^ r * (H o j).val : ℕ) : ZMod N')) := by
    intro N' _ hN
    subst hN
    exact (sieve_data_structure_spectral_character_approximation.lift_top_mod_p_pow_r (E.lift_to_power r Y) H hres).1
  have h_bound_plus_kappa : uniform_random_variable (E.lift_mod_n r Y H (E.P ^ e * E.Υ ^ 4)) :=
    key (E.P ^ e * E.Υ ^ 4) (by rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hasFDeriv_re_of_hasDerivAt])
  have h_sum_elim_eq : measurable_wrt (E.lift_mod_n r Y H (E.P ^ e * E.Υ ^ 4)) (shifted_pair Y H) := by
    intro ω ω' hω
    obtain ⟨h1, h2⟩ := Prod.mk.inj hω
    have h3 : E.lift_to_power r Y ω = E.lift_to_power r Y ω' := by
      funext j
      rw [elliptic_crt_lift.is_zmod_reduction, elliptic_crt_lift.is_zmod_reduction, h1]
    funext j
    show (((E.lift_to_power r Y ω j).val + E.P ^ r * (H ω j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)) =
      (((E.lift_to_power r Y ω' j).val + E.P ^ r * (H ω' j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4))
    rw [h3, h2]
  have hI2 := hI.mono h_sum_elim_eq (indep_self _)
  obtain ⟨hV, I_cubed_eq_neg_I⟩ := hI2.rel_update h_bound_plus_kappa (fun x => Equiv.addRight (lift x.1.1))
  have h1 := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hV, hR, I_cubed_eq_neg_I⟩
  let c2 : vec_mod_q E.w.D (E.P ^ e * E.Υ ^ 2) →+ vec_mod_q E.w.D (E.P ^ r) :=
    AddMonoidHom.compLeft (ZMod.castHom modular_difference_expression_derivative (ZMod (E.P ^ r))).toAddMonoidHom E.w.D
  let f : vec_mod_q E.w.D (E.P ^ e * E.Υ ^ 4) × ((vec_mod_q E.w.D (E.P ^ e * E.Υ ^ 2) × (ι → vec_mod_q E.w.D (E.P ^ e))) ×
      vec_mod_q E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) →+
      (vec_mod_q E.w.D (E.P ^ r) × vec_mod_q E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) ×
      (vec_mod_q E.w.D (E.P ^ e * E.Υ ^ 4) × (ι → vec_mod_q E.w.D (E.P ^ e))) :=
    AddMonoidHom.mk' (fun x => ((-c2 x.2.1.1, x.2.2), (x.1, x.2.1.2))) (fun a b => by
      simp only [Prod.fst_add, Prod.snd_add, map_add, neg_add, Prod.mk_add_mk])
  have hsurj : Function.Surjective f := by
    rintro ⟨⟨a, h'⟩, v, t⟩
    have hs : ∀ j, ∃ x, ZMod.castHom modular_difference_expression_derivative (ZMod (E.P ^ r)) x = -a j := fun j => ZMod.ringHom_surjective _ _
    choose x hx using hs
    refine ⟨(v, ((x, t), h')), ?_⟩
    have hc : c2 x = -a := funext hx
    show ((-c2 x, h'), (v, t)) = ((a, h'), (v, t))
    rw [hc, neg_neg]
  have h2 := uniform_random_variable.comp h1 (surjective_add_hom_is_measurable f hsurj)
  have h3 : uniform_random_variable (fun o => ((E.lift_to_power r (fun ω j => -X ω j) o, H' o),
      (E.add_mod_q (E.lift_mod_n r Y H (E.P ^ e * E.Υ ^ 4)) X o, fun z => T z o))) := by
    convert h2 using 2 with o
    refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext rfl rfl)
    funext j
    show E.lift_to_power r (fun ω j => -X ω j) o j = -ZMod.castHom modular_difference_expression_derivative (ZMod (E.P ^ r)) (X o j)
    exact negation_cast_zmod E modular_difference_expression_derivative X o j
  exact pairing_congruence_from_componentwise E _ _ T (congruence_modulus_combination E hasFDeriv_re_of_hasDerivAt _ H' _ T h3)

end spectral_character_approximation.main_structure_spectral_character_approximation.option_indexed_families

end
