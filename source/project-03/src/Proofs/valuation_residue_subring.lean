module
public import Proofs.dual_valuation_props
public import Mathlib.FieldTheory.SeparablyGenerated
public import Mathlib.RingTheory.Valuation.ValuationSubring

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.Dual.valuation_residue_field
open IsLocalRing
open scoped NNReal

section Units
variable {K : Type} [Field K] (w : Valuation K ℝ≥0)

theorem isUnit_iff_isUnit_coeff0 (a : w.valuationSubring) : IsUnit a ↔ w (a : K) = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : w ((u : w.valuationSubring) : K) ≤ 1 := (u : w.valuationSubring).2
    have h2 : w (((u⁻¹ : (w.valuationSubring)ˣ) : w.valuationSubring) : K) ≤ 1 :=
      ((u⁻¹ : (w.valuationSubring)ˣ) : w.valuationSubring).2
    have h3 : w ((u : w.valuationSubring) : K) *
        w (((u⁻¹ : (w.valuationSubring)ˣ) : w.valuationSubring) : K) = 1 := by
      rw [← map_mul]
      have := congrArg (fun x : w.valuationSubring => (x : K)) u.mul_inv
      simp only [MulMemClass.coe_mul, OneMemClass.coe_one] at this
      rw [this, map_one]
    refine le_antisymm h1 (not_lt.1 fun hlt => ?_)
    have := mul_lt_one_of_nonneg_of_lt_one_left (by simp) hlt h2
    rw [h3] at this
    exact lt_irrefl _ this
  · intro h
    have ha : (a : K) ≠ 0 := fun h0 => by simp [h0] at h
    refine isUnit_iff_exists_inv.2 ⟨⟨(a : K)⁻¹, ?_⟩, Subtype.ext ?_⟩
    · show w (a : K)⁻¹ ≤ 1
      rw [map_inv₀, h, inv_one]
    · simp [ha]

theorem coeff_eq_zero_iff_val_lt_one (a : w.valuationSubring) :
    residue w.valuationSubring a = 0 ↔ w (a : K) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_isUnit_coeff0]
  exact ⟨fun h => lt_of_le_of_ne (show w (a : K) ≤ 1 from a.2) h, ne_of_lt⟩

theorem nonzero_residue_implies_val_eq_one (a : w.valuationSubring) (h : residue w.valuationSubring a ≠ 0) : w (a : K) = 1 :=
  le_antisymm a.2 (not_lt.1 fun hlt => h ((coeff_eq_zero_iff_val_lt_one w a).2 hlt))

end Units

section transcendental_witness_polynomial
variable (s : ultrametric_data)

theorem content_scalable_factorization {ι σ : Type} [Fintype ι] (P : ι → MvPolynomial σ dual_algebraic_closure_Q) (h : ∃ i, P i ≠ 0) :
    ∃ (c : dual_algebraic_closure_Q) (Q : ι → MvPolynomial σ s.v.valuationSubring), c ≠ 0 ∧
      (∀ i, P i = MvPolynomial.C c * (Q i).map s.v.valuationSubring.subtype) ∧
      ∃ i d, s.v ((Q i).coeff d : dual_algebraic_closure_Q) = 1 := by
  classical
  let S : Finset (Σ _ : ι, σ →₀ ℕ) := Finset.univ.sigma fun i => (P i).support
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := h
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 hi
    exact ⟨⟨i, d⟩, by simp [S, MvPolynomial.mem_support_iff, hd]⟩
  obtain ⟨⟨i₀, d₀⟩, h₀, hmax⟩ := S.exists_max_image (fun x => s.v ((P x.1).coeff x.2)) hS
  set c := (P i₀).coeff d₀ with h_c_def_4
  have hc0 : c ≠ 0 := by simpa [S, MvPolynomial.mem_support_iff] using h₀
  have hpos : 0 < s.v c := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff s.v).2 hc0)
  have hle : ∀ i d, s.v ((P i).coeff d) ≤ s.v c := fun i d => by
    by_cases hd : (P i).coeff d = 0
    · simp [hd]
    · exact hmax ⟨i, d⟩ (by simp [S, MvPolynomial.mem_support_iff, hd])
  have hmem : ∀ i, ∃ Q : MvPolynomial σ s.v.valuationSubring,
      Q.map s.v.valuationSubring.subtype = MvPolynomial.C c⁻¹ * P i := by
    intro i
    have : MvPolynomial.C c⁻¹ * P i ∈ Set.range (MvPolynomial.map s.v.valuationSubring.subtype) := by
      rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
      intro a ha
      obtain ⟨d, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 ha
      refine ⟨⟨_, ?_⟩, rfl⟩
      show s.v ((MvPolynomial.C c⁻¹ * P i).coeff d) ≤ 1
      rw [MvPolynomial.coeff_C_mul, map_mul, map_inv₀]
      exact (inv_mul_le_one₀ hpos).2 (hle i d)
    obtain ⟨Q, hQ⟩ := this
    exact ⟨Q, hQ⟩
  choose Q hQ using hmem
  refine ⟨c, Q, hc0, fun i => ?_, i₀, d₀, ?_⟩
  · rw [hQ, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc0, map_one, one_mul]
  · have := congrArg (fun p : MvPolynomial σ dual_algebraic_closure_Q => p.coeff d₀) (hQ i₀)
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul, ← h_c_def_4] at this
    change s.v (s.v.valuationSubring.subtype ((Q i₀).coeff d₀)) = 1
    rw [this, map_mul, map_inv₀, inv_mul_cancel₀ hpos.ne']

end transcendental_witness_polynomial

section Constants
variable {F : Type} [Field F] [Algebra dual_algebraic_closure_Q F] (s : ultrametric_data) (v : Valuation F ℝ≥0)
  (hc : ∀ c, v (algebraMap dual_algebraic_closure_Q F c) = s.v c)

def valuation_ring_inclusion_valuation_residue_field : s.v.valuationSubring →+* v.valuationSubring :=
  ((algebraMap dual_algebraic_closure_Q F).comp s.v.valuationSubring.subtype).codRestrict v.valuationSubring
    fun a => by
      show v (algebraMap dual_algebraic_closure_Q F (a : dual_algebraic_closure_Q)) ≤ 1
      rw [hc]; exact a.2

theorem valuation_inclusion_coercion (a : s.v.valuationSubring) :
    ((valuation_ring_inclusion_valuation_residue_field s v hc a : v.valuationSubring) : F) = algebraMap dual_algebraic_closure_Q F a := rfl

instance : IsLocalHom (valuation_ring_inclusion_valuation_residue_field s v hc) := ⟨fun a ha => by
  rw [isUnit_iff_isUnit_coeff0] at ha ⊢
  rwa [valuation_inclusion_coercion, hc] at ha⟩

def residue_subfield : Subfield (ResidueField v.valuationSubring) :=
  (ResidueField.map (valuation_ring_inclusion_valuation_residue_field s v hc)).fieldRange

theorem residue_subfield_membership {y : ResidueField v.valuationSubring} :
    y ∈ residue_subfield s v hc ↔ ∃ c : s.v.valuationSubring, residue _ (valuation_ring_inclusion_valuation_residue_field s v hc c) = y := by
  rw [residue_subfield, RingHom.mem_fieldRange]
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨c, rfl⟩ := residue_surjective z
    exact ⟨c, (ResidueField.map_residue _ _).symm⟩
  · rintro ⟨c, rfl⟩
    exact ⟨residue _ c, ResidueField.map_residue _ _⟩

def reduce : s.v.valuationSubring →+* residue_subfield s v hc :=
  (ResidueField.map (valuation_ring_inclusion_valuation_residue_field s v hc)).rangeRestrictField.comp (residue _)

theorem reduce_map_coercion (c : s.v.valuationSubring) :
    ((reduce s v hc c : residue_subfield s v hc) : ResidueField v.valuationSubring) =
      residue _ (valuation_ring_inclusion_valuation_residue_field s v hc c) :=
  ResidueField.map_residue _ _

theorem reduce_surjective_valuation_residue_field : Function.Surjective (reduce s v hc) := by
  rintro ⟨y, hy⟩
  obtain ⟨c, rfl⟩ := (residue_subfield_membership s v hc).1 hy
  exact ⟨c, Subtype.ext (reduce_map_coercion s v hc c)⟩

theorem reduce_eq_zero_iff_val_lt_one_valuation_residue_field (c : s.v.valuationSubring) : reduce s v hc c = 0 ↔ s.v (c : dual_algebraic_closure_Q) < 1 := by
  rw [← ZeroMemClass.coe_eq_zero, reduce_map_coercion, coeff_eq_zero_iff_val_lt_one, valuation_inclusion_coercion, hc]

variable {σ : Type}

theorem residue_eval2_commutes_valuation_residue_field (x : σ → v.valuationSubring) (P : MvPolynomial σ s.v.valuationSubring) :
    residue _ (MvPolynomial.eval₂ (valuation_ring_inclusion_valuation_residue_field s v hc) x P) =
      MvPolynomial.aeval (fun i => residue _ (x i)) (P.map (reduce s v hc)) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.eval₂_comp_left]
  congr 1

theorem eval2_coe_eq_aeval_map_subtype (x : σ → v.valuationSubring) (P : MvPolynomial σ s.v.valuationSubring) :
    ((MvPolynomial.eval₂ (valuation_ring_inclusion_valuation_residue_field s v hc) x P : v.valuationSubring) : F) =
      MvPolynomial.aeval (fun i => (x i : F)) (P.map s.v.valuationSubring.subtype) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
  exact MvPolynomial.eval₂_comp_left v.valuationSubring.subtype (valuation_ring_inclusion_valuation_residue_field s v hc) x P

end Constants

section Gauss
variable {F : Type} [Field F] [Algebra dual_algebraic_closure_Q F] (s : ultrametric_data) (v : Valuation F ℝ≥0)
  (hc : ∀ c, v (algebraMap dual_algebraic_closure_Q F c) = s.v c) {g : ℕ}

abbrev residue_tuple (T : Fin g → F) (hT : ∀ i, v (T i) ≤ 1) : Fin g → ResidueField v.valuationSubring :=
  fun i => residue v.valuationSubring ⟨T i, hT i⟩

theorem eval2_fin_coe_eq_aeval (T : Fin g → F) (hT : ∀ i, v (T i) ≤ 1)
    (P : MvPolynomial (Fin g) s.v.valuationSubring) :
    ((MvPolynomial.eval₂ (valuation_ring_inclusion_valuation_residue_field s v hc) (fun i => (⟨T i, hT i⟩ : v.valuationSubring)) P :
      v.valuationSubring) : F) = MvPolynomial.aeval T (P.map s.v.valuationSubring.subtype) :=
  eval2_coe_eq_aeval_map_subtype s v hc _ P

theorem alg_indep_of_good_tuple (T : Fin g → F) (hT : ∀ i, v (T i) ≤ 1)
    (h : AlgebraicIndependent (residue_subfield s v hc) (residue_tuple v T hT)) : valuation_subring_condition_Frame s.v v T := by
  intro P
  by_cases hP : P = 0
  · simp [hP]
  obtain ⟨c, Q, hc0, hPQ, _, d, hd⟩ := content_scalable_factorization s (fun _ : Unit => P) ⟨(), hP⟩
  have hPR : P = MvPolynomial.C c * (Q ()).map s.v.valuationSubring.subtype := hPQ ()
  have complex_sign_to_zmod2 : v (MvPolynomial.aeval T ((Q ()).map s.v.valuationSubring.subtype)) = 1 := by
    rw [← eval2_fin_coe_eq_aeval s v hc T hT]
    refine nonzero_residue_implies_val_eq_one v _ fun h0 => ?_
    rw [residue_eval2_commutes_valuation_residue_field] at h0
    have h1 := (algebraicIndependent_iff.1 h) _ h0
    have h2 := congrArg (fun p : MvPolynomial (Fin g) (residue_subfield s v hc) => p.coeff d) h1
    simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h2
    rw [reduce_eq_zero_iff_val_lt_one_valuation_residue_field, hd] at h2
    exact lt_irrefl _ h2
  have hcoeff : ∀ d', s.v (P.coeff d') = s.v c * s.v ((Q ()).coeff d' : dual_algebraic_closure_Q) := fun d' => by
    rw [hPR, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, map_mul] <;> rfl
  conv_lhs => rw [hPR, map_mul, MvPolynomial.aeval_C, map_mul, complex_sign_to_zmod2, mul_one, hc]
  refine le_antisymm (Finset.le_sup_of_le (b := d) ?_ ?_) (Finset.sup_le fun d' _ => ?_)
  · rw [MvPolynomial.mem_support_iff]
    intro h0
    have := hcoeff d
    rw [hd, mul_one, h0, map_zero] at this
    exact hc0 ((Valuation.zero_iff s.v).1 this.symm)
  · rw [hcoeff, hd, mul_one]
  · rw [hcoeff]
    exact mul_le_of_le_one_right (by simp) ((Q ()).coeff d').2

theorem good_tuple_implies_alg_indep (T : Fin g → F) (hT : ∀ i, v (T i) ≤ 1) (hG : valuation_subring_condition_Frame s.v v T) :
    AlgebraicIndependent (residue_subfield s v hc) (residue_tuple v T hT) := by
  rw [algebraicIndependent_iff]
  intro Q hQ
  obtain ⟨P, rfl⟩ := MvPolynomial.map_surjective _ (reduce_surjective_valuation_residue_field s v hc) Q
  by_contra kernel_nonzero
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 kernel_nonzero
  rw [MvPolynomial.coeff_map, Ne, reduce_eq_zero_iff_val_lt_one_valuation_residue_field, not_lt] at hd
  have h0 := (residue_eval2_commutes_valuation_residue_field s v hc (fun i => (⟨T i, hT i⟩ : v.valuationSubring)) P).trans hQ
  rw [coeff_eq_zero_iff_val_lt_one, eval2_fin_coe_eq_aeval s v hc T hT, hG] at h0
  have hle : s.v ((P.coeff d : s.v.valuationSubring) : dual_algebraic_closure_Q) ≤
      ((P.map s.v.valuationSubring.subtype).support.sup fun d =>
        s.v ((P.map s.v.valuationSubring.subtype).coeff d)) := by
    refine Finset.le_sup_of_le (b := d) ?_ (le_of_eq (by rw [MvPolynomial.coeff_map] <;> rfl))
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
    intro h1
    have : s.v ((P.coeff d : s.v.valuationSubring) : dual_algebraic_closure_Q) = 0 := by
      rw [show ((P.coeff d : s.v.valuationSubring) : dual_algebraic_closure_Q) = s.v.valuationSubring.subtype (P.coeff d)
        from rfl, h1, map_zero]
    rw [this] at hd
    exact absurd hd (by simp)
  exact lt_irrefl _ (lt_of_le_of_lt (hd.trans hle) h0)

theorem residue_field_finite_dim (T : Fin g → F) (hT : ∀ i, v (T i) ≤ 1) (hB : dual_algebraic_independent_finite_adjoin dual_algebraic_closure_Q T)
    (hG : valuation_subring_condition_Frame s.v v T) :
    FiniteDimensional (IntermediateField.adjoin (residue_subfield s v hc) (Set.range (residue_tuple v T hT)))
      (ResidueField v.valuationSubring) := by
  classical
  set E := IntermediateField.adjoin (residue_subfield s v hc) (Set.range (residue_tuple v T hT))
  set K := IntermediateField.adjoin dual_algebraic_closure_Q (Set.range T)
  haveI : FiniteDimensional K F := hB.2
  have hind := good_tuple_implies_alg_indep s v hc T hT hG
  have h_t2_in_e : ∀ P : MvPolynomial (Fin g) (residue_subfield s v hc), MvPolynomial.aeval (residue_tuple v T hT) P ∈ E :=
    fun P => IntermediateField.algebra_adjoin_le_adjoin _ _
      (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩)
  refine Module.rank_lt_aleph0_iff.1 (lt_of_le_of_lt
    (rank_le (n := Module.finrank K F) fun S hS => ?_) (Cardinal.natCast_lt_aleph0 (n := Module.finrank K F)))
  choose x hx using fun y : S => residue_surjective (y : ResidueField v.valuationSubring)
  suffices hli : LinearIndependent K fun y : S => ((x y : v.valuationSubring) : F) by
    simpa using hli.fintype_card_le_finrank
  rw [Fintype.linearIndependent_iff]
  intro a ha y₀
  by_contra hy₀
  have fraction_surj : ∀ y, ∃ N D : MvPolynomial (Fin g) dual_algebraic_closure_Q, MvPolynomial.aeval T D ≠ 0 ∧
      (a y : F) * MvPolynomial.aeval T D = MvPolynomial.aeval T N := by
    intro y
    obtain ⟨r, hr, t, ht, he⟩ := IntermediateField.mem_adjoin_iff_div.1 (a y).2
    rw [Algebra.adjoin_range_eq_range_aeval] at hr ht
    obtain ⟨N, rfl⟩ := (AlgHom.mem_range _).1 hr
    obtain ⟨D, rfl⟩ := (AlgHom.mem_range _).1 ht
    by_cases hD : MvPolynomial.aeval T D = 0
    · exact ⟨0, 1, by simp, by simp [he, hD]⟩
    · exact ⟨N, D, hD, by rw [he, div_mul_cancel₀ _ hD]⟩
  choose N D hD h_nonneg_product_7 using fraction_surj
  let B : S → MvPolynomial (Fin g) dual_algebraic_closure_Q := fun y => N y * ∏ y' ∈ Finset.univ.erase y, D y'
  have hB' : ∀ y, MvPolynomial.aeval T (B y) = (a y : F) * ∏ y', MvPolynomial.aeval T (D y') := by
    intro y
    simp only [B]
    rw [map_mul, map_prod, ← h_nonneg_product_7, mul_assoc]
    exact congrArg _ (Finset.mul_prod_erase _ (fun y' => MvPolynomial.aeval T (D y')) (Finset.mem_univ y))
  have H_product_rule : ∏ y', MvPolynomial.aeval T (D y') ≠ 0 := Finset.prod_ne_zero_iff.2 fun y' _ => hD y'
  have hsum : ∑ y, MvPolynomial.aeval T (B y) * ((x y : v.valuationSubring) : F) = 0 := by
    simp only [hB']
    have := congrArg (fun z => (∏ y', MvPolynomial.aeval T (D y')) * z) ha
    simp only [Algebra.smul_def, IntermediateField.algebraMap_apply, Finset.mul_sum, mul_zero] at this
    rw [← this]
    exact Finset.sum_congr rfl fun y _ => by ring
  have h_b_stable : ∃ y, B y ≠ 0 := ⟨y₀, fun h0 => by
    have := hB' y₀
    rw [h0, map_zero] at this
    exact mul_ne_zero (fun h => hy₀ (ZeroMemClass.coe_eq_zero.1 h)) H_product_rule this.symm⟩
  obtain ⟨c, Q, hc0, h_common_denom_2, y₁, d, hd⟩ := content_scalable_factorization s B h_b_stable
  have h1 : ∀ y, MvPolynomial.aeval T (B y) = algebraMap dual_algebraic_closure_Q F c *
      ((MvPolynomial.eval₂ (valuation_ring_inclusion_valuation_residue_field s v hc) (fun i => (⟨T i, hT i⟩ : v.valuationSubring)) (Q y) :
        v.valuationSubring) : F) := fun y => by
    rw [eval2_fin_coe_eq_aeval s v hc T hT, h_common_denom_2 y, map_mul, MvPolynomial.aeval_C]
  have h_circle_avg : ∑ y, ((MvPolynomial.eval₂ (valuation_ring_inclusion_valuation_residue_field s v hc)
      (fun i => (⟨T i, hT i⟩ : v.valuationSubring)) (Q y) : v.valuationSubring) : F) *
        ((x y : v.valuationSubring) : F) = 0 := by
    have h2 : algebraMap dual_algebraic_closure_Q F c * ∑ y, ((MvPolynomial.eval₂ (valuation_ring_inclusion_valuation_residue_field s v hc)
        (fun i => (⟨T i, hT i⟩ : v.valuationSubring)) (Q y) : v.valuationSubring) : F) *
          ((x y : v.valuationSubring) : F) = 0 := by
      rw [Finset.mul_sum, ← hsum]
      exact Finset.sum_congr rfl fun y _ => by rw [h1, mul_assoc]
    exact (mul_eq_zero.1 h2).resolve_left ((map_ne_zero _).2 hc0)
  have neg_inner_in_o : ∑ y, MvPolynomial.eval₂ (valuation_ring_inclusion_valuation_residue_field s v hc)
      (fun i => (⟨T i, hT i⟩ : v.valuationSubring)) (Q y) * x y = 0 := by
    apply Subtype.ext
    simp only [AddSubmonoidClass.coe_finset_sum, MulMemClass.coe_mul, ZeroMemClass.coe_zero]
    exact h_circle_avg
  have hres : ∑ y, (⟨MvPolynomial.aeval (residue_tuple v T hT) ((Q y).map (reduce s v hc)), h_t2_in_e _⟩ : E) •
      (y : ResidueField v.valuationSubring) = 0 := by
    have := congrArg (residue v.valuationSubring) neg_inner_in_o
    rw [map_sum, map_zero] at this
    refine Eq.trans (Finset.sum_congr rfl fun y _ => ?_) this
    rw [map_mul, residue_eval2_commutes_valuation_residue_field, hx y, Algebra.smul_def] <;> rfl
  have h3 := congrArg Subtype.val ((Fintype.linearIndependent_iff.1 hS) _ hres y₁)
  have h4 := (algebraicIndependent_iff.1 hind) _ h3
  have h5 := congrArg (fun p : MvPolynomial (Fin g) (residue_subfield s v hc) => p.coeff d) h4
  simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h5
  rw [reduce_eq_zero_iff_val_lt_one_valuation_residue_field, hd] at h5
  exact lt_irrefl _ h5

end Gauss

end bounded_height_framework.gaussian_theta_transformations.Dual.valuation_residue_field
