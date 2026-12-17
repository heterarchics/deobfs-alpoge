import Mathlib
import Proofs.derivation_extension_norms
import Proofs.valuation_integral_closure_3
import Proofs.add_valuation_conversion

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.L.valuation_transcendence_bounds

open Polynomial IntermediateField

noncomputable section

section Val

variable {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E]

theorem transcendental_implies_nonzero_valuation_transcendence_bounds {l : E} (hl : Transcendental F l) : l ≠ 0 := by
  rintro rfl; exact hl isAlgebraic_zero

theorem transcendental_implies_ne_one {l : E} (hl : Transcendental F l) : l ≠ 1 := by
  rintro rfl; exact hl isAlgebraic_one

theorem spec_val_eq_phi {w : AddValuation E (WithTop ℤ)} {x : E} (hx : x ≠ 0) : ∃ z : ℤ, w x = z := by
  obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.1 (fun h => hx ((AddValuation.top_iff w).1 h))
  exact ⟨z, hz.symm⟩

open scoped IntermediateField.algebraAdjoinAdjoin in
open IsDedekindDomain in
theorem exists_weighted_element {l : E} (hl : Transcendental F l) (hK : FiniteDimensional F⟮l⟯ E) :
    ∃ (w : AddValuation E (WithTop ℤ)) (π : E), elliptic_torsion_conjecture.G.valuation_admissibility_height_bounds_and_derivations (κ := F) l w π ∧ 0 < w l := by
  classical
  let A := Algebra.adjoin F {l}
  have hsurj : Function.Surjective
      (aeval (⟨l, Algebra.self_mem_adjoin_singleton F l⟩ : A) : F[X] →ₐ[F] A) := by
    rintro ⟨a, ha⟩
    have ha' : a ∈ Algebra.adjoin F {l} := ha
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha'
    obtain ⟨p, rfl⟩ := ha'
    exact ⟨p, Subtype.ext (by simp [Polynomial.aeval_subalgebra_coe])⟩
  haveI : IsPrincipalIdealRing A := IsPrincipalIdealRing.of_surjective _ hsurj
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  haveI : IsDedekindDomain (integralClosure A E) := integralClosure.isDedekindDomain A F⟮l⟯ E
  haveI : IsFractionRing (integralClosure A E) E :=
    integralClosure.isFractionRing_of_finite_extension F⟮l⟯ E
  have h_last_bound_2 : l ≠ 0 := transcendental_implies_nonzero_valuation_transcendence_bounds hl
  let lambda_slope : A := ⟨l, Algebra.self_mem_adjoin_singleton F l⟩
  let h_lin_indep_7 : integralClosure A E := ⟨l, isIntegral_algebraMap (R := A) (x := lambda_slope)⟩
  have norm_sq_eq_4 : ¬ IsUnit h_lin_indep_7 := by
    rintro ⟨u, hu⟩
    have hmul : ((u⁻¹ : (integralClosure A E)ˣ) : integralClosure A E) * h_lin_indep_7 = 1 := by
      rw [← hu]; exact u.inv_mul
    have hmulE : (((u⁻¹ : (integralClosure A E)ˣ) : integralClosure A E) : E) * l = 1 :=
      congrArg Subtype.val hmul
    have unit_coe_inv_eq : (((u⁻¹ : (integralClosure A E)ˣ) : integralClosure A E) : E) = l⁻¹ :=
      eq_inv_of_mul_eq_one_left hmulE
    have h_is_integral_19 : IsIntegral A (l⁻¹) := unit_coe_inv_eq ▸ (((u⁻¹ : (integralClosure A E)ˣ) :
      integralClosure A E)).2
    let y : F⟮l⟯ := (AdjoinSimple.gen F l)⁻¹
    have h_y_witness_2 : (IsScalarTower.toAlgHom A F⟮l⟯ E) y = l⁻¹ := by
      simp [y, AdjoinSimple.coe_gen]
    have hyI : IsIntegral A y :=
      (isIntegral_algHom_iff (IsScalarTower.toAlgHom A F⟮l⟯ E)
        (algebraMap F⟮l⟯ E).injective).1 (h_y_witness_2 ▸ h_is_integral_19)
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1 hyI
    have h_root_set : (a : E) = l⁻¹ := by
      rw [← h_y_witness_2, ← ha]; rfl
    have h_adjoin_mem : (a : E) ∈ Algebra.adjoin F {l} := a.2
    rw [Algebra.adjoin_singleton_eq_range_aeval] at h_adjoin_mem
    obtain ⟨p, hp⟩ := h_adjoin_mem
    have h1 : l ^ 1 * aeval l p = aeval l⁻¹ (Polynomial.C (1 : F)) := by
      rw [pow_one, show (aeval l) p = (a : E) from hp, h_root_set, mul_inv_cancel₀ h_last_bound_2]; simp
    have hp0 := elliptic_torsion_conjecture.M.valuation_subring_residue.transcendental_power_inverse_poly_vanishing hl h_last_bound_2 Nat.one_pos p _ h1
    rw [hp0, map_zero, mul_zero] at h1
    simp at h1
  obtain ⟨P, prime_annihilator_max, h_root_subfield_2⟩ := Ideal.exists_le_maximal (Ideal.span {h_lin_indep_7})
    (by rwa [Ne, Ideal.span_singleton_eq_top])
  have h_mem_p_2 : h_lin_indep_7 ∈ P := h_root_subfield_2 (Ideal.mem_span_singleton_self h_lin_indep_7)
  let v : HeightOneSpectrum (integralClosure A E) := ⟨P, prime_annihilator_max.isPrime, fun h => by
    rw [h, Ideal.mem_bot] at h_mem_p_2
    exact h_last_bound_2 (congrArg Subtype.val h_mem_p_2)⟩
  have h_single_le_sum : ∀ a : A, v.valuation E (a : E) ≤ 1 := fun a =>
    v.valuation_le_one (K := E) (⟨(a : E), isIntegral_algebraMap (R := A) (x := a)⟩ :
      integralClosure A E)
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer E
  have v_eval_ratio_eq : v.valuation E l < 1 := (v.valuation_lt_one_iff_mem (K := E) h_lin_indep_7).2 h_mem_p_2
  have h_valuation_ne_zero : v.valuation E l ≠ 0 := by
    rw [Ne, map_eq_zero]; exact h_last_bound_2
  refine ⟨elliptic_torsion_conjecture.M.valuation_subring_residue.of_multiplicative_to_add_valuation (v.valuation E), π, ⟨fun c hc => ?_, ?_, ?_⟩, ?_⟩
  · have h1 := h_single_le_sum (algebraMap F A c)
    have h2 := h_single_le_sum (algebraMap F A c⁻¹)
    simp only [Subalgebra.coe_algebraMap] at h1 h2
    have hm : v.valuation E (algebraMap F E c) * v.valuation E (algebraMap F E c⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
    have : v.valuation E (algebraMap F E c) = 1 :=
      le_antisymm h1 (hm ▸ mul_le_of_le_one_right' h2)
    rw [elliptic_torsion_conjecture.M.valuation_subring_residue.add_valuation_coercion_eq, elliptic_torsion_conjecture.M.valuation_subring_residue.valuation_to_add_valuation, this]; simp
  · rw [elliptic_torsion_conjecture.M.valuation_subring_residue.add_valuation_nonneg_iff_le_one]
    exact h_single_le_sum lambda_slope
  · rw [elliptic_torsion_conjecture.M.valuation_subring_residue.add_valuation_coercion_eq, elliptic_torsion_conjecture.M.valuation_subring_residue.valuation_to_add_valuation, hπ]; simp
  · rw [elliptic_torsion_conjecture.M.valuation_subring_residue.add_valuation_coercion_eq, elliptic_torsion_conjecture.M.valuation_subring_residue.valuation_to_add_valuation, if_neg h_valuation_ne_zero]
    have : (v.valuation E l).log < 0 := (WithZero.log_lt_iff_lt_exp h_valuation_ne_zero).2 (by simpa using v_eval_ratio_eq)
    exact_mod_cast (by omega : (0 : ℤ) < -(v.valuation E l).log)

variable {l : E} {w : AddValuation E (WithTop ℤ)} {pi_ne_zero_3 : E}

theorem valuation_of_polynomial_eval_valuation_transcendence_bounds (hw : elliptic_torsion_conjecture.G.valuation_admissibility_height_bounds_and_derivations (κ := F) l w pi_ne_zero_3) {wl : ℕ} (hwl : w l = ((wl : ℤ) : WithTop ℤ))
    (wl_pos : 0 < wl) (p : F[X]) (hp : p ≠ 0) :
    ∃ k ≤ p.natDegree, w (aeval l p) = (((k * wl : ℕ) : ℤ) : WithTop ℤ) := by
  obtain ⟨q, hq, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  simp only [map_zero, sub_zero] at hq hnd
  have zero_character_bounded_denominator : q.coeff 0 ≠ 0 := fun h => hnd (X_dvd_iff.2 h)
  have h_q_ne_zero_2 : q ≠ 0 := fun h => zero_character_bounded_denominator (by simp [h])
  set k := rootMultiplicity 0 p
  have hwq : w (aeval l q) = 0 := by
    have e1 : aeval l q = algebraMap F E (q.coeff 0) + l * aeval l q.divX := by
      nth_rewrite 1 [← X_mul_divX_add q]
      rw [map_add, map_mul, aeval_X, aeval_C]; ring
    rw [e1, AddValuation.map_add_eq_of_lt_left, hw.1 _ zero_character_bounded_denominator]
    rw [hw.1 _ zero_character_bounded_denominator, AddValuation.map_mul, hwl]
    have h2 := elliptic_torsion_conjecture.G.valuation_nonnegativity_and_derivations.valuation_nonneg_on_polynomial_eval_valuation_nonnegativity_and_derivations w l hw.1 hw.2.1 q.divX
    have h3 : (0 : WithTop ℤ) < ((wl : ℤ) : WithTop ℤ) := by exact_mod_cast wl_pos
    exact lt_of_lt_of_le h3 (le_add_of_nonneg_right h2)
  refine ⟨k, ?_, ?_⟩
  · have := congrArg natDegree hq
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) h_q_ne_zero_2, natDegree_X_pow] at this
    omega
  · rw [hq, map_mul, map_pow, aeval_X, AddValuation.map_mul, AddValuation.map_pow, hwq, add_zero,
      hwl, ← WithTop.coe_nsmul]
    norm_cast

theorem valuation_of_element_multiple_of_wl (hw : elliptic_torsion_conjecture.G.valuation_admissibility_height_bounds_and_derivations (κ := F) l w pi_ne_zero_3) {wl : ℕ} (hwl : w l = ((wl : ℤ) : WithTop ℤ))
    (wl_pos : 0 < wl) (c : E) (hc : c ∈ F⟮l⟯) (hc0 : c ≠ 0) :
    ∃ z : ℤ, w c = ((z * wl : ℤ) : WithTop ℤ) := by
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff F c).1 hc
  have hs : aeval l s ≠ 0 := fun h => hc0 (by rw [h, div_zero])
  have hr : aeval l r ≠ 0 := fun h => hc0 (by rw [h, zero_div])
  have hr0 : r ≠ 0 := fun h => hr (by rw [h, map_zero])
  have hs0 : s ≠ 0 := fun h => hs (by rw [h, map_zero])
  obtain ⟨a, -, ha⟩ := valuation_of_polynomial_eval_valuation_transcendence_bounds hw hwl wl_pos r hr0
  obtain ⟨b, -, hb⟩ := valuation_of_polynomial_eval_valuation_transcendence_bounds hw hwl wl_pos s hs0
  refine ⟨(a : ℤ) - b, ?_⟩
  rw [AddValuation.map_div, ha, hb, ← WithTop.LinearOrderedAddCommGroup.coe_sub]
  congr 1
  push_cast; ring

theorem minimal_prime_element_existence (hw : elliptic_torsion_conjecture.G.valuation_admissibility_height_bounds_and_derivations (κ := F) l w pi_ne_zero_3) {wl : ℕ}
    (hwl : w l = ((wl : ℤ) : WithTop ℤ)) (wl_pos : 0 < wl) (K0 : IntermediateField F⟮l⟯ E) :
    ∃ e : ℕ, 0 < e ∧ (∀ x ∈ K0, x ≠ 0 → ∃ k : ℤ, w x = (((e : ℤ) * k : ℤ) : WithTop ℤ)) ∧
      ∃ π ∈ K0, π ≠ 0 ∧ w π = ((e : ℤ) : WithTop ℤ) := by
  classical
  have h_last_bound_2 : l ≠ 0 := fun h => by
    rw [h, AddValuation.map_zero] at hwl; exact WithTop.top_ne_coe hwl
  have h_main_goal : l ∈ K0 := by
    have := K0.algebraMap_mem (AdjoinSimple.gen F l)
    simpa [AdjoinSimple.coe_gen] using this
  have hex : ∃ n : ℕ, 0 < n ∧ ∃ x ∈ K0, x ≠ 0 ∧ w x = ((n : ℤ) : WithTop ℤ) :=
    ⟨wl, wl_pos, l, h_main_goal, h_last_bound_2, hwl⟩
  obtain ⟨he0, π, h_level, pi_ne_zero_2, hπ⟩ := Nat.find_spec hex
  set e := Nat.find hex with he
  refine ⟨e, he0, ?_, π, h_level, pi_ne_zero_2, hπ⟩
  intro x hx hx0
  obtain ⟨congruent_aeval_int_mvPolynomial, hm⟩ := spec_val_eq_phi (w := w) hx0
  set q := congruent_aeval_int_mvPolynomial / (e : ℤ)
  set r := congruent_aeval_int_mvPolynomial % (e : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by exact_mod_cast he0.ne')
  have hr1 : r < e := Int.emod_lt_of_pos _ (by exact_mod_cast he0)
  have hqr : congruent_aeval_int_mvPolynomial = e * q + r := (Int.mul_ediv_add_emod congruent_aeval_int_mvPolynomial e).symm
  set a := q.toNat
  set b := (-q).toNat
  have hab : q = a - b := (Int.toNat_sub_toNat_neg q).symm
  set x' := x * π ^ b * (π ^ a)⁻¹
  have h_x_prime_mem_2 : x' ∈ K0 := K0.mul_mem (K0.mul_mem hx (pow_mem h_level b)) (K0.inv_mem (pow_mem h_level a))
  have h_log_height_nonneg : x' ≠ 0 := mul_ne_zero (mul_ne_zero hx0 (pow_ne_zero _ pi_ne_zero_2)) (inv_ne_zero (pow_ne_zero _ pi_ne_zero_2))
  have hwx' : w x' = ((r : ℤ) : WithTop ℤ) := by
    simp only [x', AddValuation.map_mul, AddValuation.map_inv, AddValuation.map_pow, hm, hπ,
      ← WithTop.coe_nsmul, ← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add]
    congr 1
    simp only [nsmul_eq_mul]
    rw [hqr, hab]; ring
  by_contra kernel_nonzero
  apply kernel_nonzero
  refine ⟨q, ?_⟩
  have finrank_pos_6 : r = 0 := by
    by_contra hr
    have hrp : 0 < r.toNat := by omega
    have := Nat.find_min hex (show r.toNat < e by omega)
    exact this ⟨hrp, x', h_x_prime_mem_2, h_log_height_nonneg, by rw [hwx', Int.toNat_of_nonneg hr0]⟩
  rw [hm, hqr, finrank_pos_6, add_zero]

theorem valuation_bound_by_degree_valuation_transcendence_bounds (hw : elliptic_torsion_conjecture.G.valuation_admissibility_height_bounds_and_derivations (κ := F) l w pi_ne_zero_3) {wl : ℕ}
    (hwl : w l = ((wl : ℤ) : WithTop ℤ)) (wl_pos : 0 < wl) (K0 : IntermediateField F⟮l⟯ E)
    [FiniteDimensional F⟮l⟯ K0] (e : ℕ) (he0 : 0 < e)
    (complex_sign_to_zmod2 : ∀ x ∈ K0, x ≠ 0 → ∃ k : ℤ, w x = (((e : ℤ) * k : ℤ) : WithTop ℤ))
    (π : E) (h_level : π ∈ K0) (pi_ne_zero_2 : π ≠ 0) (hπ : w π = ((e : ℤ) : WithTop ℤ)) :
    wl ≤ e * Module.finrank F⟮l⟯ K0 := by
  classical
  have h_main_goal : l ∈ K0 := by
    have := K0.algebraMap_mem (AdjoinSimple.gen F l)
    simpa [AdjoinSimple.coe_gen] using this
  have h_last_bound_2 : l ≠ 0 := fun h => by
    rw [h, AddValuation.map_zero] at hwl; exact WithTop.top_ne_coe hwl
  obtain ⟨kl, exists_compatible_beta⟩ := complex_sign_to_zmod2 l h_main_goal h_last_bound_2
  rw [hwl] at exists_compatible_beta
  have h_bound_52 : (wl : ℤ) = e * kl := WithTop.coe_inj.1 exists_compatible_beta
  set k := wl / e
  have hwk : wl = e * k := by
    have : (e : ℤ) ∣ wl := ⟨kl, h_bound_52⟩
    exact (Nat.mul_div_cancel' (Int.natCast_dvd_natCast.1 this)).symm
  let k0_elem : K0 := ⟨π, h_level⟩
  have hli : LinearIndependent F⟮l⟯ (fun j : Fin k => k0_elem ^ (j : ℕ)) := by
    rw [linearIndependent_iff']
    intro s g hsum i hi
    by_contra hgi
    let t : Fin k → E := fun j => algebraMap F⟮l⟯ E (g j) * π ^ (j : ℕ)
    have h_sum_eq_zero_4 : ∑ j ∈ s, t j = 0 := by
      have := congrArg (fun z : K0 => (z : E)) hsum
      simpa [t, Algebra.smul_def] using this
    have hvt : ∀ j, g j ≠ 0 → ∃ z : ℤ, w (t j) = ((e * (k * z + j) : ℤ) : WithTop ℤ) := by
      intro j hj
      have h_witt_in_filter : algebraMap F⟮l⟯ E (g j) ≠ 0 := by simpa using hj
      obtain ⟨z, hz⟩ := valuation_of_element_multiple_of_wl hw hwl wl_pos _ (by simp) h_witt_in_filter
      refine ⟨z, ?_⟩
      simp only [t, AddValuation.map_mul, AddValuation.map_pow, hz, hπ, ← WithTop.coe_nsmul,
        ← WithTop.coe_add]
      congr 1
      rw [nsmul_eq_mul, hwk]; push_cast; ring
    let s' := s.filter (fun j => g j ≠ 0)
    have hs' : s'.Nonempty := ⟨i, Finset.mem_filter.2 ⟨hi, hgi⟩⟩
    obtain ⟨ring_int_embedding, hj0, exists_orthogonal_nilpotent_element⟩ := s'.exists_min_image (fun j => w (t j)) hs'
    have h_mem_filter_7 := (Finset.mem_filter.1 hj0).1
    have filter_mem_right := (Finset.mem_filter.1 hj0).2
    obtain ⟨z0, norm_nonneg_z⟩ := hvt ring_int_embedding filter_mem_right
    have htop : w (t ring_int_embedding) ≠ ⊤ := by rw [norm_nonneg_z]; exact WithTop.coe_ne_top
    have key : w (∑ j ∈ s, t j) = w (t ring_int_embedding) := by
      rw [← Finset.add_sum_erase s t h_mem_filter_7]
      apply AddValuation.map_add_eq_of_lt_left
      refine AddValuation.map_lt_sum w htop fun j hj => ?_
      have hjs := Finset.mem_of_mem_erase hj
      have h_ne_erase := Finset.ne_of_mem_erase hj
      by_cases h_gj_eq_zero : g j = 0
      · have : t j = 0 := by simp [t, h_gj_eq_zero]
        rw [this, AddValuation.map_zero]; exact lt_top_iff_ne_top.2 htop
      · have hle := exists_orthogonal_nilpotent_element j (Finset.mem_filter.2 ⟨hjs, h_gj_eq_zero⟩)
        refine lt_of_le_of_ne hle fun heq => h_ne_erase ?_
        obtain ⟨derivation_pair_in_closure, coordinate_satisfies_H⟩ := hvt j h_gj_eq_zero
        rw [norm_nonneg_z, coordinate_satisfies_H, WithTop.coe_inj] at heq
        have h2 : (k : ℤ) * z0 + ring_int_embedding = k * derivation_pair_in_closure + j :=
          mul_left_cancel₀ (by exact_mod_cast he0.ne') heq
        have embedding_lt_k : ((ring_int_embedding : ℕ) : ℤ) < k := by exact_mod_cast ring_int_embedding.2
        have hjk : ((j : ℕ) : ℤ) < k := by exact_mod_cast j.2
        have m1 : ((k : ℤ) * z0 + ring_int_embedding) % k = ring_int_embedding := by
          rw [add_comm, Int.add_mul_emod_self_left]; exact Int.emod_eq_of_lt (by positivity) embedding_lt_k
        have double_poly_map : ((k : ℤ) * derivation_pair_in_closure + j) % k = j := by
          rw [add_comm, Int.add_mul_emod_self_left]; exact Int.emod_eq_of_lt (by positivity) hjk
        rw [h2, double_poly_map] at m1
        exact Fin.ext (by exact_mod_cast m1)
    rw [h_sum_eq_zero_4, AddValuation.map_zero] at key
    exact htop key.symm
  have := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at this
  rw [hwk]
  exact Nat.mul_le_mul_left e this


theorem integral_criterion_via_valuation_subrings_valuation_transcendence_bounds {l x : E}
    (hx : ∀ V : ValuationSubring E, (∀ c : F, algebraMap F E c ∈ V) → l ∈ V → x ∈ V) :
    IsIntegral (Algebra.adjoin F {l}) x := by
  have h := iInf_valuationSubring_superset (K := E) (s := Set.range (algebraMap F E) ∪ {l})
  have hmem : x ∈ (⨅ V : {V : ValuationSubring E //
      Set.range (algebraMap F E) ∪ {l} ⊆ V.toSubring}, V.1.toSubring) := by
    rw [Subring.mem_iInf]
    rintro ⟨V, hV⟩
    exact hx V (fun c => hV (Or.inl ⟨c, rfl⟩)) (hV (Or.inr rfl))
  rw [h, ← Algebra.adjoin_eq_ring_closure] at hmem
  exact hmem

theorem transcendental_degree_bound_valuation_transcendence_bounds {l : E} (hl : Transcendental F l) (n : ℕ) (p q : F[X])
    (h : l⁻¹ ^ n * aeval l p = aeval l⁻¹ q) : p.natDegree ≤ n := by
  have h_last_bound_2 := transcendental_implies_nonzero_valuation_transcendence_bounds hl
  by_cases hp : p = 0
  · simp [hp]
  set d := q.natDegree
  letI : Invertible l⁻¹ := invertibleOfNonzero (inv_ne_zero h_last_bound_2)
  have hr := eval₂_reflect_mul_pow (algebraMap F E) l⁻¹ d q le_rfl
  rw [invOf_eq_inv, inv_inv] at hr
  have hr' : aeval l (q.reflect d) = l ^ d * aeval l⁻¹ q := by
    rw [aeval_def, aeval_def, ← hr, mul_comm (l ^ d), mul_assoc, ← mul_pow, inv_mul_cancel₀ h_last_bound_2,
      one_pow, mul_one]
  have key : aeval l (X ^ d * p) = aeval l (X ^ n * q.reflect d) := by
    rw [map_mul, map_mul, map_pow, map_pow, aeval_X, hr', ← h,
      show l ^ n * (l ^ d * (l⁻¹ ^ n * aeval l p)) = (l ^ n * l⁻¹ ^ n) * (l ^ d * aeval l p) by ring,
      ← mul_pow, mul_inv_cancel₀ h_last_bound_2, one_pow, one_mul]
  have hinj := (transcendental_iff_injective.1 hl) key
  have h1 := congrArg natDegree hinj
  rw [natDegree_X_pow_mul d hp] at h1
  have h2 : (X ^ n * q.reflect d).natDegree ≤ n + d := by
    refine (natDegree_mul_le).trans (add_le_add (natDegree_X_pow_le n) ?_)
    have := natDegree_reflect_le (N := d) (p := q); simpa [d] using this
  omega

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem adjoin_single_is_pir (s : E) : IsPrincipalIdealRing (Algebra.adjoin F {s}) := by
  have hsurj : Function.Surjective
      (aeval (⟨s, Algebra.self_mem_adjoin_singleton F s⟩ : Algebra.adjoin F {s}) :
        F[X] →ₐ[F] Algebra.adjoin F {s}) := by
    rintro ⟨a, ha⟩
    have ha' : a ∈ Algebra.adjoin F {s} := ha
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha'
    obtain ⟨p, rfl⟩ := ha'
    exact ⟨p, Subtype.ext (by simp [Polynomial.aeval_subalgebra_coe])⟩
  exact IsPrincipalIdealRing.of_surjective _ hsurj

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem coeff_of_mvpoly_from_finsupp {s : E} (z : E) (hint : IsIntegral (Algebra.adjoin F {s}) z) (i : ℕ) :
    ∃ p : F[X], (((minpoly F⟮s⟯ z).coeff i : F⟮s⟯) : E) = aeval s p := by
  haveI := adjoin_single_is_pir (F := F) s
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' F⟮s⟯ hint, coeff_map]
  set c := (minpoly (Algebra.adjoin F {s}) z).coeff i
  have hc : (c : E) ∈ (aeval s : F[X] →ₐ[F] E).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact c.2
  obtain ⟨p, hp⟩ := hc
  exact ⟨p, by rw [show (aeval s) p = (c : E) from hp]; rfl⟩

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem valuation_bound_by_minpoly_degree (hl : Transcendental F l) (hw : elliptic_torsion_conjecture.G.valuation_admissibility_height_bounds_and_derivations (κ := F) l w pi_ne_zero_3) {wl : ℕ}
    (hwl : w l = ((wl : ℤ) : WithTop ℤ)) (wl_pos : 0 < wl) (γ : E) (h_diag_bound : γ ≠ 0)
    (hint : IsIntegral (Algebra.adjoin F {l}) γ)
    (hint' : IsIntegral (Algebra.adjoin F {l⁻¹}) (l⁻¹ ^ 2 * γ))
    (a : ℕ) (h_w_gamma : w γ = (((a * wl : ℕ) : ℤ) : WithTop ℤ)) :
    a ≤ 2 * (minpoly F⟮l⟯ γ).natDegree := by
  classical
  have h_last_bound_2 := transcendental_implies_nonzero_valuation_transcendence_bounds hl
  haveI := adjoin_single_is_pir (F := F) l
  set μ := minpoly F⟮l⟯ γ
  have h_integral_3 : IsIntegral F⟮l⟯ γ := hint.tower_top
  have hc0 : μ.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero h_integral_3 h_diag_bound
  obtain ⟨p0, hp0⟩ := coeff_of_mvpoly_from_finsupp γ hint 0
  have h_w_nonneg_2 : 0 ≤ w γ := by rw [h_w_gamma]; exact_mod_cast Nat.zero_le _
  have independent_on_Z : w γ ≤ w ((μ.coeff 0 : F⟮l⟯) : E) := by
    have aeval_height_bound_height_valuation_bounds := minpoly.aeval F⟮l⟯ γ
    rw [aeval_eq_sum_range, Finset.sum_range_succ'] at aeval_height_bound_height_valuation_bounds
    have e1 : ((μ.coeff 0 : F⟮l⟯) : E) =
        -∑ i ∈ Finset.range μ.natDegree, μ.coeff (i + 1) • γ ^ (i + 1) := by
      rw [eq_neg_iff_add_eq_zero, add_comm, ← aeval_height_bound_height_valuation_bounds]
      simp [Algebra.smul_def, μ]
    rw [e1, AddValuation.map_neg]
    apply AddValuation.map_le_sum
    intro i _
    rw [Algebra.smul_def, AddValuation.map_mul, AddValuation.map_pow]
    obtain ⟨pi, hpi⟩ := coeff_of_mvpoly_from_finsupp γ hint (i + 1)
    have h1 : 0 ≤ w (algebraMap F⟮l⟯ E (μ.coeff (i + 1))) := by
      rw [show algebraMap F⟮l⟯ E (μ.coeff (i + 1)) = ((μ.coeff (i + 1) : F⟮l⟯) : E) from rfl, hpi]
      exact elliptic_torsion_conjecture.G.valuation_nonnegativity_and_derivations.valuation_nonneg_on_polynomial_eval_valuation_nonnegativity_and_derivations w l hw.1 hw.2.1 pi
    rw [succ_nsmul]
    exact le_add_of_nonneg_of_le h1 (le_add_of_nonneg_left (nsmul_nonneg h_w_nonneg_2 i))
  set g : F⟮l⟯ := (AdjoinSimple.gen F l)⁻¹ ^ 2
  have hg0 : g ≠ 0 := pow_ne_zero _ (inv_ne_zero (fun h => h_last_bound_2 (by
    have := congrArg (fun z : F⟮l⟯ => (z : E)) h; simpa [AdjoinSimple.coe_gen] using this)))
  have aeval_homogeneous_scaling_span_integrality_transcendence : g • γ = l⁻¹ ^ 2 * γ := by
    simp [g, Algebra.smul_def, AdjoinSimple.coe_gen]
  have hμ' : minpoly F⟮l⟯ (g • γ) = μ.scaleRoots g := IsIntegrallyClosed.minpoly_smul hg0 h_integral_3
  have entropy_inv_eq : F⟮l⁻¹⟯ = F⟮l⟯ := le_antisymm
    (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self F l)))
    (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self F l⁻¹)))
  have pred_trace : ∀ (weighted_summable_submodule zmod_two : IntermediateField F E), weighted_summable_submodule = zmod_two → ∀ z : E,
      (((minpoly weighted_summable_submodule z).coeff 0 : weighted_summable_submodule) : E) = (((minpoly zmod_two z).coeff 0 : zmod_two) : E) := by
    rintro weighted_summable_submodule zmod_two rfl z; rfl
  obtain ⟨q0, zero_character_bounded_denominator⟩ := coeff_of_mvpoly_from_finsupp (l⁻¹ ^ 2 * γ) hint' 0
  have hrel : l⁻¹ ^ (2 * μ.natDegree) * aeval l p0 = aeval l⁻¹ q0 := by
    rw [← zero_character_bounded_denominator, pred_trace _ _ entropy_inv_eq, ← aeval_homogeneous_scaling_span_integrality_transcendence, hμ', coeff_scaleRoots, Nat.sub_zero, IntermediateField.coe_mul,
      hp0, IntermediateField.coe_pow]
    simp only [g, IntermediateField.coe_pow, IntermediateField.coe_inv, AdjoinSimple.coe_gen]
    ring
  have total_coeff_degree := transcendental_degree_bound_valuation_transcendence_bounds hl _ p0 q0 hrel
  have p0_ne_zero : p0 ≠ 0 := by
    rintro rfl
    apply hc0
    have : ((μ.coeff 0 : F⟮l⟯) : E) = 0 := by rw [hp0, map_zero]
    exact_mod_cast this
  obtain ⟨k, hk, hwk⟩ := valuation_of_polynomial_eval_valuation_transcendence_bounds hw hwl wl_pos p0 p0_ne_zero
  rw [hp0, hwk, h_w_gamma] at independent_on_Z
  have h3 : a * wl ≤ k * wl := by exact_mod_cast independent_on_Z
  have := Nat.le_of_mul_le_mul_right h3 wl_pos
  omega

end Val

end

end elliptic_torsion_conjecture.L.valuation_transcendence_bounds
