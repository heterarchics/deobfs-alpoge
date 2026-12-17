import Proofs.localization_subalgebra
import Proofs.valuation_transfer_chains

noncomputable section

namespace bounded_height_framework.height_valuation_transfer

open bounded_height_framework.V.extended_scheme_height_properties

namespace alg_indep_valuation_transfer

open IsLocalRing MvPolynomial

variable {L K : Type} [Field L] [Field K] [Algebra L K]

def tocomputable_with_exp_bound (O : ValuationSubring K) (hL : ∀ a : L, algebraMap L K a ∈ O) : L →+* O :=
  (algebraMap L K).codRestrict O hL

def sub_2 (O : ValuationSubring K) [Algebra L O]
    (hO : ∀ a : L, ((algebraMap L O a : O) : K) = algebraMap L K a) : O →ₐ[L] K :=
  { O.subtype with commutes' := hO }

def residue_map_abbrev (O : ValuationSubring K) [Algebra L O] : O →ₐ[L] ResidueField O :=
  { residue O with commutes' := fun _ => rfl }

theorem aeval_composition_transcendental_iff (O : ValuationSubring K) [Algebra L O]
    (hO : ∀ a : L, ((algebraMap L O a : O) : K) = algebraMap L K a) {ι : Type} (u : ι → O) :
    AlgebraicIndependent L (fun i => residue O (u i)) ↔
      ∀ P : MvPolynomial ι L, P ≠ 0 → O.valuation (aeval (fun i => (u i : K)) P) = 1 := by
  have h1 : ∀ P : MvPolynomial ι L, aeval (fun i => (u i : K)) P = ((aeval u P : O) : K) :=
    fun P => (comp_aeval_apply u (sub_2 O hO) P).symm
  have h2 : ∀ P : MvPolynomial ι L, aeval (fun i => residue O (u i)) P = residue O (aeval u P) :=
    fun P => (comp_aeval_apply u (residue_map_abbrev O) P).symm
  rw [algebraicIndependent_iff]
  constructor
  · intro h P hP
    rw [h1, ← ValuationSubring.valuation_eq_one_iff, ← residue_ne_zero_iff_isUnit, ← h2]
    exact fun h0 => hP (h P h0)
  · intro h P h0
    by_contra hP
    have := h P hP
    rw [h1, ← ValuationSubring.valuation_eq_one_iff, ← residue_ne_zero_iff_isUnit, ← h2] at this
    exact this h0


def residue_field_abbrev (O : ValuationSubring K) [Algebra L O]
    (hO : ∀ a : L, ((algebraMap L O a : O) : K) = algebraMap L K a) (E : IntermediateField L K) :
    IntermediateField L (ResidueField O) where
  carrier := {y | ∃ x : K, x ∈ E ∧ ∃ h : x ∈ O, residue O ⟨x, h⟩ = y}
  mul_mem' := by
    rintro _ _ ⟨x, hx, h, rfl⟩ ⟨x', hx', h', rfl⟩
    exact ⟨x * x', mul_mem hx hx', mul_mem h h', by rw [← map_mul]; rfl⟩
  one_mem' := ⟨1, one_mem _, one_mem _, by rw [← map_one (residue O)]; rfl⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, h, rfl⟩ ⟨x', hx', h', rfl⟩
    exact ⟨x + x', add_mem hx hx', add_mem h h', by rw [← map_add]; rfl⟩
  zero_mem' := ⟨0, zero_mem _, zero_mem _, by rw [← map_zero (residue O)]; rfl⟩
  algebraMap_mem' a := ⟨algebraMap L K a, E.algebraMap_mem a, hO a ▸ (algebraMap L O a).2, by
    rw [show (⟨algebraMap L K a, hO a ▸ (algebraMap L O a).2⟩ : O) = algebraMap L O a from
      Subtype.ext (hO a).symm]
    rfl⟩
  inv_mem' := by
    rintro _ ⟨x, hx, h, rfl⟩
    by_cases h0 : residue O ⟨x, h⟩ = 0
    · rw [h0, inv_zero]
      exact ⟨0, zero_mem _, zero_mem _, by rw [← map_zero (residue O)]; rfl⟩
    · have hu : IsUnit (⟨x, h⟩ : O) := (residue_ne_zero_iff_isUnit _).1 h0
      have frame_derivative_formula : O.valuation x = 1 := (O.valuation_eq_one_iff _).1 hu
      have hx0 : x ≠ 0 := fun e => by simp [e] at frame_derivative_formula
      have hi : x⁻¹ ∈ O := (O.valuation_le_one_iff _).1 (by rw [map_inv₀, frame_derivative_formula, inv_one])
      refine ⟨x⁻¹, inv_mem hx, hi, ?_⟩
      apply eq_inv_of_mul_eq_one_left
      rw [← map_mul, show (⟨x⁻¹, hi⟩ * ⟨x, h⟩ : O) = 1 from Subtype.ext (inv_mul_cancel₀ hx0),
        map_one]

theorem alg_indep_lift_from_residue (O : ValuationSubring K) [Algebra L O]
    (hO : ∀ a : L, ((algebraMap L O a : O) : K) = algebraMap L K a) (E : IntermediateField L K)
    {ι : Type} (u : ι → O)
    (hu : AlgebraicIndependent (residue_field_abbrev O hO E) fun i => residue O (u i)) :
    AlgebraicIndependent E (fun i => (u i : K)) := by
  classical
  set F := residue_field_abbrev O hO E
  set W := O.comap (algebraMap E K)
  let ψ : W →+* O := ((algebraMap E K).comp W.subtype).codRestrict O (fun x => x.2)
  let ρ : W →+* F := ((residue O).comp ψ).codRestrict F
    (fun x => ⟨((x : E) : K), (x : E).2, (ψ x).2, rfl⟩)
  rw [algebraicIndependent_iff]
  intro Q hQ
  by_contra h_log_height_nonneg_2
  obtain ⟨m0, hm0, hmax⟩ := Q.support.exists_max_image
    (fun m => O.valuation (algebraMap E K (Q.coeff m)))
    (Finset.nonempty_iff_ne_empty.2 (by rwa [Ne, support_eq_empty]))
  set c := Q.coeff m0
  have hc : c ≠ 0 := mem_support_iff.1 hm0
  set product_manifold_block_decomposition := C c⁻¹ * Q
  have h_q_plus_one_bound : aeval (fun i => (u i : K)) product_manifold_block_decomposition = 0 := by simp [product_manifold_block_decomposition, hQ]
  have hcoeff : ∀ m, algebraMap E K (product_manifold_block_decomposition.coeff m) ∈ O := by
    intro m
    rw [coeff_C_mul]
    by_cases hm : m ∈ Q.support
    · apply (O.valuation_le_one_iff _).1
      have h_alg_map_in_e : O.valuation (algebraMap E K c) ≠ 0 :=
        (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hc)
      have e : algebraMap E K (c⁻¹ * Q.coeff m) =
          algebraMap E K (Q.coeff m) / algebraMap E K c := by
        rw [map_mul, map_inv₀, div_eq_mul_inv, mul_comm]
      rw [e, map_div₀, div_le_one₀ (zero_lt_iff.2 h_alg_map_in_e)]
      exact hmax m hm
    · rw [notMem_support_iff.1 hm, mul_zero, map_zero]
      exact zero_mem _
  obtain ⟨Q', hQ'⟩ : product_manifold_block_decomposition ∈ Set.range (map W.subtype) := by
    refine mem_range_map_iff_coeffs_subset.2 fun y hy => ?_
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hy
    exact ⟨⟨_, ValuationSubring.mem_comap.2 (hcoeff m)⟩, rfl⟩
  have h0 : eval₂ ψ u Q' = 0 := by
    apply Subtype.ext
    have e := eval₂_comp_left O.subtype ψ u Q'
    change O.subtype _ = 0
    rw [e, show O.subtype.comp ψ = (algebraMap E K).comp W.subtype from rfl, ← eval₂_map, hQ']
    rw [aeval_def] at h_q_plus_one_bound
    exact h_q_plus_one_bound
  have h1 : aeval (fun i => residue O (u i)) (map ρ Q') = 0 := by
    have e := eval₂_comp_left (residue O) ψ u Q'
    rw [h0, map_zero] at e
    rw [aeval_def, eval₂_map]
    exact e.symm
  have h2 : map ρ Q' = 0 := algebraicIndependent_iff.1 hu _ h1
  have h3 : Q'.coeff m0 = 1 := by
    have e := congrArg (fun P => P.coeff m0) hQ'
    rw [coeff_map, coeff_C_mul, inv_mul_cancel₀ hc] at e
    exact Subtype.ext e
  have e := congrArg (fun P => P.coeff m0) h2
  rw [coeff_map, h3, map_one] at e
  simp at e

theorem existence_free_composition_map (E : IntermediateField L K) (n p : ℕ) (O : ValuationSubring K)
    (hK : has_transcendence_basis L K n) (hE : has_transcendence_basis L E p) (hL : ∀ a : L, algebraMap L K a ∈ O)
    (z : Fin (n - 1) → K) (hz : ∀ i, z i ∈ O)
    (hzf : ∀ P : MvPolynomial (Fin (n - 1)) L, P ≠ 0 → O.valuation (aeval z P) = 1) :
    ∃ w : Fin (p - 1) → K, (∀ j, w j ∈ E) ∧ (∀ j, w j ∈ O) ∧
      ∀ P : MvPolynomial (Fin (p - 1)) L, P ≠ 0 → O.valuation (aeval w P) = 1 := by
  let _ : Algebra L O := (tocomputable_with_exp_bound O hL).toAlgebra
  have hO : ∀ a : L, ((algebraMap L O a : O) : K) = algebraMap L K a := fun _ => rfl
  set F := residue_field_abbrev O hO E
  obtain ⟨s, hs⟩ := hK
  obtain ⟨t, ht⟩ := hE
  have hn : Algebra.trdeg L K = n := by rw [← hs.cardinalMk_eq_trdeg, Cardinal.mk_fin]
  have hp : Algebra.trdeg L E = p := by rw [← ht.cardinalMk_eq_trdeg, Cardinal.mk_fin]
  have energy_eq : (p : Cardinal) + Algebra.trdeg E K = n := by
    rw [← hp, ← hn]; exact trdeg_add_eq L E
  have hzi : AlgebraicIndependent L (fun i => residue O (⟨z i, hz i⟩ : O)) :=
    (aeval_composition_transcendental_iff O hO _).2 hzf
  have h1 : ((n - 1 : ℕ) : Cardinal) ≤ Algebra.trdeg L (ResidueField O) := by
    rw [← Cardinal.mk_fin]; exact hzi.cardinalMk_le_trdeg
  have h2 : Algebra.trdeg L F + Algebra.trdeg F (ResidueField O) =
      Algebra.trdeg L (ResidueField O) := trdeg_add_eq L F
  have h3 : Algebra.trdeg F (ResidueField O) ≤ Algebra.trdeg E K := by
    obtain ⟨b, hb⟩ := exists_isTranscendenceBasis F (ResidueField O)
    rw [← hb.cardinalMk_eq_trdeg]
    choose u hu using fun y : b => residue_surjective (R := O) (y : ResidueField O)
    have e : (fun i => residue O (u i)) = Subtype.val := funext hu
    have hi := alg_indep_lift_from_residue O hO E u (by rw [e]; exact hb.1)
    exact hi.cardinalMk_le_trdeg
  have h4 : ((p - 1 : ℕ) : Cardinal) ≤ Algebra.trdeg L F := by
    have hfin : Algebra.trdeg E K < Cardinal.aleph0 :=
      lt_of_le_of_lt (le_add_self.trans energy_eq.le) Cardinal.natCast_lt_aleph0
    obtain ⟨k, hk⟩ := Cardinal.lt_aleph0.1 hfin
    rw [hk] at energy_eq h3
    have h_p_add_k_eq_n : p + k = n := by exact_mod_cast energy_eq
    obtain ⟨j, hj⟩ := Cardinal.lt_aleph0.1 (lt_of_le_of_lt h3 Cardinal.natCast_lt_aleph0)
    rw [hj] at h3 h2
    have hjk : j ≤ k := by exact_mod_cast h3
    by_cases ha : Algebra.trdeg L F < Cardinal.aleph0
    · obtain ⟨i, hi⟩ := Cardinal.lt_aleph0.1 ha
      rw [hi] at h2 ⊢
      rw [← h2] at h1
      have h_coeff_eq_15 : n - 1 ≤ i + j := by exact_mod_cast h1
      exact_mod_cast (by omega : p - 1 ≤ i)
    · exact (Cardinal.natCast_lt_aleph0.trans_le (not_lt.1 ha)).le
  obtain ⟨c, hc⟩ := exists_isTranscendenceBasis L F
  rw [← hc.cardinalMk_eq_trdeg, ← Cardinal.mk_fin, Cardinal.le_def] at h4
  obtain ⟨f⟩ := h4
  have hy : AlgebraicIndependent L (fun j => ((f j : F) : ResidueField O)) :=
    (hc.1.comp f f.injective).map' (f := F.val) Subtype.val_injective
  choose x hxE h_x_ne_zero hx using fun j => (f j : F).2
  refine ⟨x, hxE, h_x_ne_zero, (aeval_composition_transcendental_iff O hO (fun j => ⟨x j, h_x_ne_zero j⟩)).1 ?_⟩
  have e : (fun j => residue O (⟨x j, h_x_ne_zero j⟩ : O)) = fun j => ((f j : F) : ResidueField O) :=
    funext hx
  rw [e]
  exact hy

end alg_indep_valuation_transfer

theorem alg_indep_valuation_transfer : valuation_comap_preserves_property_height_valuation_transfer_3 := by
  intro L K _ _ _ E n p O hK hE hO hW
  obtain ⟨hL, -, z, hz, hzf⟩ := hO
  obtain ⟨x, hxE, h_x_ne_zero, hx⟩ := alg_indep_valuation_transfer.existence_free_composition_map E n p O hK hE hL z hz hzf
  refine ⟨fun a => ?_, hW, fun j => ⟨x j, hxE j⟩, fun j => ?_, fun P hP => ?_⟩
  · rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact hL a
  · rw [ValuationSubring.mem_comap]
    exact h_x_ne_zero j
  · have hPK : algebraMap E K (MvPolynomial.aeval (fun j => (⟨x j, hxE j⟩ : E)) P) =
        MvPolynomial.aeval x P :=
      (MvPolynomial.aeval_algebraMap_apply K _ P).symm
    set y := MvPolynomial.aeval (fun j => (⟨x j, hxE j⟩ : E)) P
    have e1 := comap_valuation_order_comparison_height_valuation_transfer (algebraMap E K) O y 1
    have e2 := comap_valuation_order_comparison_height_valuation_transfer (algebraMap E K) O 1 y
    simp only [map_one] at e1 e2
    rw [hPK, hx P hP] at e1 e2
    exact le_antisymm (e1.2 le_rfl) (e2.2 le_rfl)

end bounded_height_framework.height_valuation_transfer
