import Mathlib
import Proofs.frobenius_valuation_index

set_option autoImplicit false

namespace almost_complex_lattice_automorphic.derivations_valuations_frobenius
open scoped Matrix

section term_xyfcos
variable {κ : Type} [Field κ] {p : ℕ} [Fact p.Prime] [CharP κ p] {r : ℕ}

def monomial_prod_derivations_valuations_frobenius (y : Fin r → κ) (e : Fin r → ℕ) : κ := ∏ j, y j ^ e j

theorem derivation_on_generators_is_identity (y : Fin r → κ) (D : Fin r → Derivation ℤ κ κ) (hD : (Matrix.of fun i b => D i (y b)) = 1)
    (i b : Fin r) : D i (y b) = if i = b then 1 else 0 := by
  have h := congrFun (congrFun hD i) b
  simpa [Matrix.of_apply, Matrix.one_apply] using h

theorem derivation_vanishes_on_product_of_zeros {ι : Type} (E : Derivation ℤ κ κ) (s : Finset ι) (f : ι → κ)
    (h : ∀ j ∈ s, E (f j) = 0) : E (∏ j ∈ s, f j) = 0 :=
  Finset.prod_induction f (fun a => E a = 0)
    (fun a b ha hb => by rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero])
    (Derivation.map_one_eq_zero E) h

theorem derivation_single_power_rule (y : Fin r → κ) (D : Fin r → Derivation ℤ κ κ)
    (hD : (Matrix.of fun i b => D i (y b)) = 1) (i : Fin r) (e : Fin r → ℕ) :
    D i (monomial_prod_derivations_valuations_frobenius y e) = (e i : κ) * monomial_prod_derivations_valuations_frobenius y (Function.update e i (e i - 1)) := by
  unfold monomial_prod_derivations_valuations_frobenius
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => y j ^ Function.update e i (e i - 1) j) (Finset.mem_univ i)]
  have hR : (∏ j ∈ Finset.univ.erase i, y j ^ Function.update e i (e i - 1) j) =
      ∏ j ∈ Finset.univ.erase i, y j ^ e j :=
    Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hk : D i (∏ j ∈ Finset.univ.erase i, y j ^ e j) = 0 := by
    refine derivation_vanishes_on_product_of_zeros (D i) _ _ fun j hj => ?_
    rw [Derivation.leibniz_pow, derivation_on_generators_is_identity y D hD, if_neg (Ne.symm (Finset.ne_of_mem_erase hj)),
      smul_zero, smul_zero]
  rw [hR, Derivation.leibniz, hk, Derivation.leibniz_pow, derivation_on_generators_is_identity y D hD, if_pos rfl,
    Function.update_self]
  simp only [smul_eq_mul, nsmul_eq_mul, mul_zero, zero_add, mul_one]
  ring

theorem iterated_derivation_on_constant_times_power (y : Fin r → κ) (D : Fin r → Derivation ℤ κ κ)
    (hD : (Matrix.of fun i b => D i (y b)) = 1) (i : Fin r) (c : κ) (hc : D i c = 0)
    (e : Fin r → ℕ) (k : ℕ) :
    (⇑(D i))^[k] (c * monomial_prod_derivations_valuations_frobenius y e) =
      c * ((e i).descFactorial k : κ) * monomial_prod_derivations_valuations_frobenius y (Function.update e i (e i - k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Derivation.leibniz, derivation_single_power_rule y D hD, Derivation.leibniz, hc,
      Derivation.map_natCast]
    simp only [Function.update_self, Function.update_idem, smul_eq_mul, mul_zero, add_zero,
      Nat.descFactorial_succ, Nat.cast_mul, Nat.sub_sub]
    ring

def product_of_derivation_powers (D : Fin r → Derivation ℤ κ κ) (b : Fin r → ℕ) (l : List (Fin r)) : Module.End ℤ κ :=
  (l.map fun i => ((D i : κ →ₗ[ℤ] κ)) ^ (b i)).prod

theorem product_derivation_on_constant_times_power (y : Fin r → κ) (D : Fin r → Derivation ℤ κ κ)
    (hD : (Matrix.of fun i b => D i (y b)) = 1) (b : Fin r → ℕ) (c : κ) (hc : ∀ j, D j c = 0)
    (l : List (Fin r)) (hl : l.Nodup) (e : Fin r → ℕ) :
    product_of_derivation_powers D b l (c * monomial_prod_derivations_valuations_frobenius y e) =
      c * (((l.map fun i => (e i).descFactorial (b i)).prod : ℕ) : κ) *
        monomial_prod_derivations_valuations_frobenius y (fun j => if j ∈ l then e j - b j else e j) := by
  induction l with
  | nil => simp [product_of_derivation_powers]
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    simp only [product_of_derivation_powers] at ih ⊢
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ih hl.2, Module.End.pow_apply,
      Derivation.coeFn_coe]
    have hc' : D i (c * (((l.map fun i => (e i).descFactorial (b i)).prod : ℕ) : κ)) = 0 := by
      rw [Derivation.leibniz, hc, Derivation.map_natCast, smul_zero, smul_zero, add_zero]
    rw [iterated_derivation_on_constant_times_power y D hD i _ hc']
    have he : (if i ∈ l then e i - b i else e i) = e i := if_neg hl.1
    rw [he, List.map_cons, List.prod_cons, Nat.cast_mul]
    have hu : Function.update (fun j => if j ∈ l then e j - b j else e j) i (e i - b i) =
        fun j => if j ∈ i :: l then e j - b j else e j := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · rw [Function.update_of_ne hj]; simp [hj]
    rw [hu]
    ring

theorem frobenius_power_linear_independence (y : Fin r → κ) (D : Fin r → Derivation ℤ κ κ)
    (hD : (Matrix.of fun i b => D i (y b)) = 1) :
    LinearIndependent (frobenius κ p).fieldRange (fun a : Fin r → Fin p => ∏ i, y i ^ (a i).1) := by
  classical
  have hp : p.Prime := Fact.out
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra kernel_nonzero
  push_neg at kernel_nonzero
  obtain ⟨a1, imaginary_part_inequality⟩ := kernel_nonzero
  have hS : (Finset.univ.filter fun a => g a ≠ 0).Nonempty := ⟨a1, by simp [imaginary_part_inequality]⟩
  obtain ⟨a0, h_a0, hmax⟩ := (Finset.univ.filter fun a => g a ≠ 0).exists_max_image
    (fun a => ∑ i, (a i).1) hS
  have ha0 : g a0 ≠ 0 := (Finset.mem_filter.mp h_a0).2
  have hc : ∀ a j, D j ((g a : κ)) = 0 := by
    intro a j
    obtain ⟨z, hz⟩ := RingHom.mem_fieldRange.mp (g a).2
    rw [← hz]
    change D j (z ^ p) = 0
    rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  have hg' : ∑ a, (g a : κ) * monomial_prod_derivations_valuations_frobenius y (fun i => (a i).1) = 0 := by
    rw [← hg]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Subfield.smul_def, smul_eq_mul]
    rfl
  have h1 := congrArg (product_of_derivation_powers D (fun i => (a0 i).1) (List.finRange r)) hg'
  rw [map_sum, map_zero, Finset.sum_eq_single a0] at h1
  · rw [product_derivation_on_constant_times_power y D hD _ _ (hc a0) _ (List.nodup_finRange r)] at h1
    have hM : monomial_prod_derivations_valuations_frobenius y (fun j => if j ∈ List.finRange r then (a0 j).1 - (a0 j).1 else (a0 j).1) = 1 := by
      simp [monomial_prod_derivations_valuations_frobenius]
    rw [hM, mul_one] at h1
    have hP : (((List.finRange r).map fun i => (a0 i).1.descFactorial (a0 i).1).prod : κ) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff κ p, hp.prime.dvd_prod_iff]
      rintro ⟨m, hm, hdvd⟩
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
      rw [Nat.descFactorial_self, hp.dvd_factorial] at hdvd
      exact absurd (a0 i).2 (not_lt.mpr hdvd)
    have := (mul_eq_zero.mp h1).resolve_right hP
    exact ha0 (Subtype.ext (by simpa using this))
  · intro a _ ha
    rw [product_derivation_on_constant_times_power y D hD _ _ (hc a) _ (List.nodup_finRange r)]
    by_cases hlt : ∃ i, (a i).1 < (a0 i).1
    · obtain ⟨i, hi⟩ := hlt
      have h0 : ((List.finRange r).map fun j => (a j).1.descFactorial (a0 j).1).prod = 0 :=
        List.prod_eq_zero (List.mem_map.mpr ⟨i, List.mem_finRange i,
          Nat.descFactorial_eq_zero_iff_lt.mpr hi⟩)
      rw [h0]; simp
    · push_neg at hlt
      have hga : g a = 0 := by
        by_contra hga
        have hle := hmax a (by simp [hga])
        obtain ⟨i, hi⟩ : ∃ i, (a0 i).1 < (a i).1 := by
          by_contra h
          push_neg at h
          exact ha (funext fun i => Fin.ext (le_antisymm (h i) (hlt i)))
        have hlt' : ∑ j, (a0 j).1 < ∑ j, (a j).1 :=
          Finset.sum_lt_sum (fun j _ => hlt j) ⟨i, Finset.mem_univ _, hi⟩
        exact absurd hle (not_le.mpr hlt')
      simp [hga]
  · intro h; exact absurd (Finset.mem_univ a0) h

end term_xyfcos


section section_name_6
variable {κ : Type} [Field κ]

structure subfield_with_derivative (κ : Type) [Field κ] where
  L : Subfield κ
  d : κ → κ

instance subfield_with_derivative_preorder : Preorder (subfield_with_derivative κ) where
  le P Q := P.L ≤ Q.L ∧ ∀ a ∈ P.L, P.d a = Q.d a
  le_refl P := ⟨le_rfl, fun _ _ => rfl⟩
  le_trans P Q R h1 h2 := ⟨h1.1.trans h2.1, fun a ha => (h1.2 a ha).trans (h2.2 a (h1.1 ha))⟩

theorem subfield_with_derivative_le_iff {P Q : subfield_with_derivative κ} : P ≤ Q ↔ P.L ≤ Q.L ∧ ∀ a ∈ P.L, P.d a = Q.d a := Iff.rfl

def is_derivation_extension (F : Subfield κ) (P : subfield_with_derivative κ) : Prop :=
  F ≤ P.L ∧ (∀ a ∈ F, P.d a = 0) ∧
    ∀ a ∈ P.L, ∀ b ∈ P.L, P.d (a + b) = P.d a + P.d b ∧ P.d (a * b) = a * P.d b + b * P.d a

theorem derivation_extension_chain_upper_bound (F : Subfield κ) (c : Set (subfield_with_derivative κ)) (hcs : c ⊆ {P | is_derivation_extension F P})
    (hc : IsChain (· ≤ ·) c) (y0_in_domain_X : subfield_with_derivative κ) (hy : y0_in_domain_X ∈ c) :
    ∃ ub ∈ {P | is_derivation_extension F P}, ∀ z ∈ c, z ≤ ub := by
  classical
  haveI : Nonempty c := ⟨⟨y0_in_domain_X, hy⟩⟩
  have two : ∀ P ∈ c, ∀ Q ∈ c, ∃ R ∈ c, P ≤ R ∧ Q ≤ R := by
    intro P hP Q hQ
    rcases eq_or_ne P Q with h | h
    · exact ⟨P, hP, le_rfl, h ▸ le_rfl⟩
    · rcases hc hP hQ h with h1 | h1
      · exact ⟨Q, hQ, h1, le_rfl⟩
      · exact ⟨P, hP, le_rfl, h1⟩
  have hdir : Directed (· ≤ ·) (fun P : c => P.1.L) := by
    intro P Q
    obtain ⟨R, hR, hPR, hQR⟩ := two P.1 P.2 Q.1 Q.2
    exact ⟨⟨R, hR⟩, hPR.1, hQR.1⟩
  have vec_mem_adjoin_range : ∀ a, a ∈ (⨆ P : c, P.1.L) ↔ ∃ P ∈ c, a ∈ P.L := by
    intro a
    rw [Subfield.mem_iSup_of_directed hdir]
    exact ⟨fun ⟨P, h⟩ => ⟨P.1, P.2, h⟩, fun ⟨P, hP, h⟩ => ⟨⟨P, hP⟩, h⟩⟩
  let d : κ → κ := fun a => if h : ∃ P ∈ c, a ∈ P.L then (Classical.choose h).d a else 0
  have hd : ∀ P ∈ c, ∀ a ∈ P.L, d a = P.d a := by
    intro P hP a ha
    have h : ∃ P ∈ c, a ∈ P.L := ⟨P, hP, ha⟩
    simp only [d, dif_pos h]
    obtain ⟨hQ, h_log_deriv⟩ := Classical.choose_spec h
    obtain ⟨R, _, hPR, hQR⟩ := two P hP _ hQ
    rw [hQR.2 a h_log_deriv, hPR.2 a ha]
  refine ⟨⟨⨆ P : c, P.1.L, d⟩, ⟨?_, ?_, ?_⟩, fun P hP => subfield_with_derivative_le_iff.mpr ⟨?_, ?_⟩⟩
  · exact (hcs hy).1.trans (fun a ha => (vec_mem_adjoin_range a).2 ⟨y0_in_domain_X, hy, ha⟩)
  · intro a ha
    show d a = 0
    rw [hd y0_in_domain_X hy a ((hcs hy).1 ha)]
    exact (hcs hy).2.1 a ha
  · intro a ha b hb
    obtain ⟨P, hP, h_in_annihilator⟩ := (vec_mem_adjoin_range a).1 ha
    obtain ⟨Q, hQ, h_b_ne_zero_2⟩ := (vec_mem_adjoin_range b).1 hb
    obtain ⟨R, hR, hPR, hQR⟩ := two P hP Q hQ
    have ha' := hPR.1 h_in_annihilator
    have hb' := hQR.1 h_b_ne_zero_2
    obtain ⟨h1, h2⟩ := (hcs hR).2.2 a ha' b hb'
    show d (a + b) = d a + d b ∧ d (a * b) = a * d b + b * d a
    rw [hd R hR _ (R.L.add_mem ha' hb'), hd R hR _ (R.L.mul_mem ha' hb'), hd R hR a ha',
      hd R hR b hb']
    exact ⟨h1, h2⟩
  · exact fun a ha => (vec_mem_adjoin_range a).2 ⟨P, hP, ha⟩
  · intro a ha
    exact (hd P hP a ha).symm

end section_name_6


section section_block_3
variable {κ : Type} [Field κ] {p : ℕ} [Fact p.Prime] [CharP κ p]

def derivation_to_triv_sq_zero_ext (F : Subfield κ) (P : subfield_with_derivative κ) (hP : is_derivation_extension F P) : P.L →+* TrivSqZeroExt κ κ where
  toFun a := TrivSqZeroExt.inl (a : κ) + TrivSqZeroExt.inr (P.d a)
  map_one' := by
    have h := hP.2.1 1 F.one_mem
    ext
    · simp
    · simp [h]
  map_mul' a b := by
    have h := (hP.2.2 a a.2 b b.2).2
    ext
    · simp
    · simp only [Subfield.coe_mul, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
        TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
        h, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, zero_add, add_zero]
      ring
  map_zero' := by
    have h := hP.2.1 0 F.zero_mem
    ext
    · simp
    · simp [h]
  map_add' a b := by
    have h := (hP.2.2 a a.2 b b.2).1
    ext
    · simp
    · simp [h]

theorem derivation_hom_fst (F : Subfield κ) (P : subfield_with_derivative κ) (hP : is_derivation_extension F P) (a : P.L) :
    (derivation_to_triv_sq_zero_ext F P hP a).fst = a := by simp [derivation_to_triv_sq_zero_ext]

theorem derivation_hom_snd (F : Subfield κ) (P : subfield_with_derivative κ) (hP : is_derivation_extension F P) (a : P.L) :
    (derivation_to_triv_sq_zero_ext F P hP a).snd = P.d a := by simp [derivation_to_triv_sq_zero_ext]

theorem extend_derivation_value (F : Subfield κ) (hF : ∀ a : κ, a ^ p ∈ F) (P : subfield_with_derivative κ) (hP : is_derivation_extension F P)
    (z v : κ) (hz : z ∉ P.L) : ∃ Q : subfield_with_derivative κ, is_derivation_extension F Q ∧ P ≤ Q ∧ z ∈ Q.L ∧ Q.d z = v := by
  classical
  have hp : p.Prime := Fact.out
  let φ := derivation_to_triv_sq_zero_ext F P hP
  have h_z_pow_eq : z ^ p ∈ P.L := hP.1 (hF z)
  let large_bound_formula : P.L := ⟨z ^ p, h_z_pow_eq⟩
  have hirr : Irreducible (Polynomial.X ^ p - Polynomial.C large_bound_formula) := by
    refine X_pow_sub_C_irreducible_of_prime hp fun b hb => hz ?_
    have h1 : (b : κ) ^ p = z ^ p := by
      have h3 := congrArg (fun t : P.L => (t : κ)) hb
      simpa using h3
    have h2 : (b : κ) = z := frobenius_inj κ p h1
    exact h2 ▸ b.2
  have h_nat_degree_bound_3 : (Polynomial.X ^ p - Polynomial.C large_bound_formula).Monic :=
    Polynomial.monic_X_pow_sub_C _ hp.ne_zero
  have h_aeval_zero_3 : Polynomial.aeval z (Polynomial.X ^ p - Polynomial.C large_bound_formula) = 0 := by
    first | (simp [large_bound_formula]; done) | (simp [large_bound_formula]; exact sub_self _)
  have hzi : IsIntegral P.L z := ⟨_, h_nat_degree_bound_3, by rwa [Polynomial.aeval_def] at h_aeval_zero_3⟩
  have exists_orthogonal_nilpotent_element : minpoly P.L z = Polynomial.X ^ p - Polynomial.C large_bound_formula :=
    (minpoly.eq_of_irreducible_of_monic hirr h_aeval_zero_3 h_nat_degree_bound_3).symm
  let w : TrivSqZeroExt κ κ := (z, v)
  have hw : (minpoly P.L z).eval₂ φ w = 0 := by
    rw [exists_orthogonal_nilpotent_element, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero]
    refine TrivSqZeroExt.ext ?_ ?_
    · rw [TrivSqZeroExt.fst_pow, derivation_hom_fst]; rfl
    · rw [TrivSqZeroExt.snd_pow, derivation_hom_snd]
      show (p • (z ^ p.pred • v)) = P.d (z ^ p)
      rw [hP.2.1 _ (hF z), nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  let e := IntermediateField.adjoinRootEquivAdjoin P.L hzi
  let ψ : IntermediateField.adjoin P.L {z} →+* TrivSqZeroExt κ κ :=
    (AdjoinRoot.lift φ w hw).comp e.symm.toAlgHom.toRingHom
  have H : (TrivSqZeroExt.fstHom κ κ κ).toRingHom.comp (AdjoinRoot.lift φ w hw) =
      (IntermediateField.adjoin P.L {z}).val.toRingHom.comp e.toAlgHom.toRingHom := by
    refine AdjoinRoot.ringHom_ext (RingHom.ext fun a => ?_) ?_
    · show (AdjoinRoot.lift φ w hw (AdjoinRoot.of _ a)).fst = ((e (AdjoinRoot.of _ a) : _) : κ)
      rw [AdjoinRoot.lift_of, ← AdjoinRoot.algebraMap_eq, AlgEquiv.commutes, derivation_hom_fst]
      rfl
    · show (AdjoinRoot.lift φ w hw (AdjoinRoot.root _)).fst = ((e (AdjoinRoot.root _) : _) : κ)
      rw [AdjoinRoot.lift_root, IntermediateField.adjoinRootEquivAdjoin_apply_root]
      rfl
  have hfst : ∀ t : IntermediateField.adjoin P.L {z}, (ψ t).fst = t := by
    intro t
    have h4 := congrArg (fun f => f (e.symm t)) H
    simp only [RingHom.comp_apply] at h4
    show (AdjoinRoot.lift φ w hw (e.symm t)).fst = t
    refine h4.trans ?_
    show ((e (e.symm t) : _) : κ) = t
    rw [AlgEquiv.apply_symm_apply]
  have hK : ∀ a : P.L, ψ (algebraMap P.L (IntermediateField.adjoin P.L {z}) a) = φ a := by
    intro a
    show AdjoinRoot.lift φ w hw (e.symm (algebraMap P.L _ a)) = φ a
    rw [AlgEquiv.commutes, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]
  have hgen : ψ (IntermediateField.AdjoinSimple.gen P.L z) = w := by
    show AdjoinRoot.lift φ w hw (e.symm (IntermediateField.AdjoinSimple.gen P.L z)) = w
    rw [IntermediateField.adjoinRootEquivAdjoin_symm_apply_gen, AdjoinRoot.lift_root]
  let E := IntermediateField.adjoin P.L {z}
  have cone_height_bound : ∀ a ∈ P.L, a ∈ E := fun a ha => E.algebraMap_mem (⟨a, ha⟩ : P.L)
  let directional_log_derivative : κ → κ := fun a => if h : a ∈ E then (ψ ⟨a, h⟩).snd else 0
  have const_in_ideal : ∀ a (h : a ∈ E), directional_log_derivative a = (ψ ⟨a, h⟩).snd := fun a h => by simp only [directional_log_derivative, dif_pos h]
  have h_log_le_linear : ∀ a ∈ P.L, directional_log_derivative a = P.d a := by
    intro a ha
    rw [const_in_ideal a (cone_height_bound a ha)]
    have h5 : (⟨a, cone_height_bound a ha⟩ : E) = algebraMap P.L E ⟨a, ha⟩ := Subtype.ext rfl
    rw [h5, hK, derivation_hom_snd]
  refine ⟨⟨E.toSubfield, directional_log_derivative⟩, ⟨?_, ?_, ?_⟩,
    subfield_with_derivative_le_iff.mpr ⟨fun a ha => cone_height_bound a ha, fun a ha => (h_log_le_linear a ha).symm⟩,
    IntermediateField.mem_adjoin_simple_self P.L z, ?_⟩
  · exact fun a ha => cone_height_bound a (hP.1 ha)
  · intro a ha
    show directional_log_derivative a = 0
    rw [h_log_le_linear a (hP.1 ha)]
    exact hP.2.1 a ha
  · intro a ha b hb
    show directional_log_derivative (a + b) = directional_log_derivative a + directional_log_derivative b ∧ directional_log_derivative (a * b) = a * directional_log_derivative b + b * directional_log_derivative a
    have ha' : a ∈ E := ha
    have hb' : b ∈ E := hb
    rw [const_in_ideal a ha', const_in_ideal b hb', const_in_ideal _ (E.add_mem ha' hb'), const_in_ideal _ (E.mul_mem ha' hb')]
    have e1 : (⟨a + b, E.add_mem ha' hb'⟩ : E) = ⟨a, ha'⟩ + ⟨b, hb'⟩ := rfl
    have e2 : (⟨a * b, E.mul_mem ha' hb'⟩ : E) = ⟨a, ha'⟩ * ⟨b, hb'⟩ := rfl
    rw [e1, e2, map_add, map_mul, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul, hfst, hfst,
      smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    exact ⟨rfl, by ring⟩
  · show directional_log_derivative z = v
    rw [const_in_ideal z (IntermediateField.mem_adjoin_simple_self P.L z)]
    have reduction_coordinate_height_dichotomy : (⟨z, IntermediateField.mem_adjoin_simple_self P.L z⟩ : E) =
        IntermediateField.AdjoinSimple.gen P.L z := rfl
    rw [reduction_coordinate_height_dichotomy, hgen]
    rfl

end section_block_3


section h_section_51
variable {κ : Type} [Field κ] {p : ℕ} [Fact p.Prime] [CharP κ p]

theorem derivation_nonzero_outside_frobenius (x : κ) (hx : x ∉ (frobenius κ p).fieldRange) :
    ∃ E : Derivation ℤ κ κ, E x = 1 := by
  classical
  have hF : ∀ a : κ, a ^ p ∈ (frobenius κ p).fieldRange := fun a => RingHom.mem_fieldRange.mpr ⟨a, rfl⟩
  let P0 : subfield_with_derivative κ := ⟨(frobenius κ p).fieldRange, fun _ => 0⟩
  have hP0 : is_derivation_extension (frobenius κ p).fieldRange P0 :=
    ⟨le_rfl, fun _ _ => rfl, fun a _ b _ => ⟨by simp [P0], by simp [P0]⟩⟩
  obtain ⟨Q_nonneg_diagonal, h_log_height_nonneg_2, -, derivation_value, hdx⟩ := extend_derivation_value (p := p) _ hF P0 hP0 x 1 hx
  obtain ⟨m, h_witness_exists_2, hmax⟩ := zorn_le_nonempty₀ {P : subfield_with_derivative κ | is_derivation_extension (frobenius κ p).fieldRange P}
    (fun c hcs hc y hy => derivation_extension_chain_upper_bound _ c hcs hc y hy) Q_nonneg_diagonal h_log_height_nonneg_2
  have hm : is_derivation_extension (frobenius κ p).fieldRange m := hmax.1
  have htop : ∀ a, a ∈ m.L := by
    intro a
    by_contra ha
    obtain ⟨Q, hQ, h_m_ne_zero_2, h_log_deriv, -⟩ := extend_derivation_value (p := p) _ hF m hm a 0 ha
    exact ha ((subfield_with_derivative_le_iff.mp (hmax.2 hQ h_m_ne_zero_2)).1 h_log_deriv)
  let f : κ →+ κ := AddMonoidHom.mk' m.d (fun a b => (hm.2.2 a (htop a) b (htop b)).1)
  refine ⟨Derivation.mk' f.toIntLinearMap (fun a b => ?_), ?_⟩
  · show m.d (a * b) = a • m.d b + b • m.d a
    rw [(hm.2.2 a (htop a) b (htop b)).2, smul_eq_mul, smul_eq_mul]
  · show m.d x = 1
    rw [← (subfield_with_derivative_le_iff.mp h_witness_exists_2).2 x derivation_value, hdx]

theorem annihilated_by_all_derivations_is_pth_power (x : κ) (h : ∀ E : Derivation ℤ κ κ, E x = 0) : ∃ x', x = x' ^ p := by
  by_cases hx : x ∈ (frobenius κ p).fieldRange
  · obtain ⟨x', hx'⟩ := RingHom.mem_fieldRange.mp hx
    exact ⟨x', hx'.symm⟩
  · obtain ⟨E, hE⟩ := derivation_nonzero_outside_frobenius (p := p) x hx
    rw [h E] at hE
    exact absurd hE zero_ne_one

theorem derivation_sum_apply_derivations_valuations_frobenius {ι : Type} (s : Finset ι) (g : ι → Derivation ℤ κ κ) (a : κ) :
    (∑ i ∈ s, g i) a = ∑ i ∈ s, g i a := by
  have h1 : (∑ i ∈ s, g i) a = ((∑ i ∈ s, g i : Derivation ℤ κ κ) : κ →ₗ[ℤ] κ) a := rfl
  rw [h1, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
  rfl

theorem derivation_jacobian_pth_power {r : ℕ} (y : Fin r → κ) (D : Fin r → Derivation ℤ κ κ)
    (hD : (Matrix.of fun i b => D i (y b)) = 1)
    (cubic_diophantine_bound_for_helper_fn : ∀ δ : Derivation ℤ κ κ, (∀ b, δ (y b) = 0) → δ = 0) (x : κ) (hx : ∀ i, D i x = 0) :
    ∃ x', x = x' ^ p := by
  refine annihilated_by_all_derivations_is_pth_power x fun E => ?_
  have hδ := cubic_diophantine_bound_for_helper_fn (E - ∑ b, E (y b) • D b) fun c => by
    rw [Derivation.sub_apply, derivation_sum_apply_derivations_valuations_frobenius]
    simp [Derivation.smul_apply, derivation_on_generators_is_identity y D hD]
  have h7 : (E - ∑ b, E (y b) • D b) x = 0 := by rw [hδ]; rfl
  rw [Derivation.sub_apply, derivation_sum_apply_derivations_valuations_frobenius] at h7
  simpa [Derivation.smul_apply, hx] using h7

theorem frobenius_kernel_criterion_derivations_valuations_frobenius_2 : frobenius_kernel_criterion_derivations_valuations_frobenius_3 := by
  intro κ _ p _ _ r y D hD
  exact ⟨frobenius_power_linear_independence y D hD, fun cubic_diophantine_bound_for_helper_fn x hx => derivation_jacobian_pth_power y D hD cubic_diophantine_bound_for_helper_fn x hx⟩

end h_section_51

end almost_complex_lattice_automorphic.derivations_valuations_frobenius
