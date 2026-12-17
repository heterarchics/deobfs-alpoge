module
public import Proofs.dual_height_implication
public import Proofs.dual_property_symmetry_2
public import Proofs.dual_submodule_span
public import Proofs.linear_indep_dual_valuation

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems
open Dual
open scoped NNReal

namespace FreeRing

theorem valuation_bound_on_root_of_monic_poly {K L : Type} [Field K] [Field L] [Algebra K L] (v : Valuation L ℝ≥0) {p : Polynomial K}
    (hp : p.Monic) (hc : ∀ i, v (algebraMap K L (p.coeff i)) ≤ 1) {y : L} (hy : Polynomial.aeval y p = 0) :
    v y ≤ 1 := by
  by_contra h
  push_neg at h
  have hy0 : (0 : ℝ≥0) < v y := lt_trans zero_lt_one h
  rw [hp.as_sum] at hy
  simp only [map_add, map_pow, Polynomial.aeval_X, map_sum, map_mul, Polynomial.aeval_C] at hy
  have heq := eq_neg_of_add_eq_zero_left hy
  have hlt : v (∑ i ∈ Finset.range p.natDegree, algebraMap K L (p.coeff i) * y ^ i) < v y ^ p.natDegree := by
    apply Valuation.map_sum_lt _ (pow_ne_zero _ hy0.ne')
    intro i hi
    rw [map_mul, map_pow]
    calc v (algebraMap K L (p.coeff i)) * v y ^ i ≤ 1 * v y ^ i := mul_le_mul_of_nonneg_right (hc i) zero_le
      _ = v y ^ i := one_mul _
      _ < v y ^ p.natDegree := pow_lt_pow_right₀ h (Finset.mem_range.1 hi)
  have h2 := congrArg v heq
  rw [map_pow, Valuation.map_neg] at h2
  rw [← h2] at hlt
  exact lt_irrefl _ hlt

theorem valuation_cleared_by_subring_element {Ω : Type} [Field Ω] (w : Valuation Ω ℝ≥0) (R : Subring Ω) (S : Set Ω)
    (hS : ∀ s ∈ S, ∃ β ∈ R, w β = 1 ∧ s * β ∈ R) : ∀ x ∈ Subring.closure S, ∃ β ∈ R, w β = 1 ∧ x * β ∈ R := by
  intro x hx
  induction hx using Subring.closure_induction with
  | mem x hx => exact hS x hx
  | zero => exact ⟨1, R.one_mem, map_one w, by simpa using R.zero_mem⟩
  | one => exact ⟨1, R.one_mem, map_one w, by simpa using R.one_mem⟩
  | add x y _ _ hx hy =>
    obtain ⟨β, hβ, weight_diff_eq_g, h_last_12⟩ := hx
    obtain ⟨γ, hγ, h_w_gamma, h_dist_bound_2⟩ := hy
    refine ⟨β * γ, R.mul_mem hβ hγ, by rw [map_mul, weight_diff_eq_g, h_w_gamma, one_mul], ?_⟩
    rw [show (x + y) * (β * γ) = x * β * γ + y * γ * β by ring]
    exact R.add_mem (R.mul_mem h_last_12 hγ) (R.mul_mem h_dist_bound_2 hβ)
  | neg x _ hx =>
    obtain ⟨β, hβ, weight_diff_eq_g, h_last_12⟩ := hx
    exact ⟨β, hβ, weight_diff_eq_g, by rw [neg_mul]; exact R.neg_mem h_last_12⟩
  | mul x y _ _ hx hy =>
    obtain ⟨β, hβ, weight_diff_eq_g, h_last_12⟩ := hx
    obtain ⟨γ, hγ, h_w_gamma, h_dist_bound_2⟩ := hy
    refine ⟨β * γ, R.mul_mem hβ hγ, by rw [map_mul, weight_diff_eq_g, h_w_gamma, one_mul], ?_⟩
    rw [show x * y * (β * γ) = x * β * (y * γ) by ring]
    exact R.mul_mem h_last_12 h_dist_bound_2

theorem coeff_valuation_le_support_sup {E : Type} [Field E] {g : ℕ} (u : Valuation E ℝ≥0) (P : MvPolynomial (Fin g) E)
    (d : Fin g →₀ ℕ) : u (P.coeff d) ≤ P.support.sup fun d => u (P.coeff d) := by
  classical
  by_cases hd : d ∈ P.support
  · exact Finset.le_sup (f := fun d => u (P.coeff d)) hd
  · rw [MvPolynomial.notMem_support_iff.1 hd, map_zero]
    exact zero_le

theorem integral_element_valuation_representation {E F : Type} [Field E] [Field F] [Algebra E F] {g : ℕ} (u : Valuation E ℝ≥0)
    (v : Valuation F ℝ≥0) (T : Fin g → F) (hG : valuation_subring_condition_Frame u v T) (htop : IntermediateField.adjoin E (Set.range T) = ⊤)
    (x : F) (hx : v x ≤ 1) : ∃ A B : MvPolynomial (Fin g) E, (∀ d, u (A.coeff d) ≤ 1 ∧ u (B.coeff d) ≤ 1) ∧
      v (MvPolynomial.aeval T B) = 1 ∧ x * MvPolynomial.aeval T B = MvPolynomial.aeval T A := by
  classical
  have hx' : x ∈ IntermediateField.adjoin E (Set.range T) := htop ▸ IntermediateField.mem_top
  obtain ⟨r, hr, q, hq, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hx'
  rw [Algebra.adjoin_range_eq_range_aeval] at hr hq
  obtain ⟨P, rfl⟩ := hr
  obtain ⟨Q, rfl⟩ := hq
  change v (MvPolynomial.aeval T P / MvPolynomial.aeval T Q) ≤ 1 at hx
  change ∃ A B : MvPolynomial (Fin g) E, (∀ d, u (A.coeff d) ≤ 1 ∧ u (B.coeff d) ≤ 1) ∧
    v (MvPolynomial.aeval T B) = 1 ∧
      MvPolynomial.aeval T P / MvPolynomial.aeval T Q * MvPolynomial.aeval T B = MvPolynomial.aeval T A
  by_cases hQ : MvPolynomial.aeval T Q = 0
  · refine ⟨0, 1, fun d => ⟨by simp, ?_⟩, by simp, by simp [hQ]⟩
    rw [MvPolynomial.coeff_one]
    split_ifs <;> simp
  have h_log_height_nonneg_2 : Q ≠ 0 := by rintro rfl; exact hQ (map_zero _)
  obtain ⟨d₀, hd₀, hmax⟩ := Finset.exists_mem_eq_sup Q.support (MvPolynomial.support_nonempty.2 h_log_height_nonneg_2)
    fun d => u (Q.coeff d)
  set c := Q.coeff d₀
  have hc0 : c ≠ 0 := MvPolynomial.mem_support_iff.1 hd₀
  have h_zmod2 : v (MvPolynomial.aeval T Q) = u c := by rw [hG Q, hmax]
  have hvc : ∀ e : E, v (algebraMap E F e) = u e := fun e => by
    by_cases he : e = 0
    · simp [he]
    have := hG (MvPolynomial.C e)
    rw [MvPolynomial.aeval_C, MvPolynomial.support_C, if_neg he] at this
    simpa using this
  have huc : u c ≠ 0 := by rw [← h_zmod2]; exact (Valuation.ne_zero_iff v).2 hQ
  refine ⟨MvPolynomial.C c⁻¹ * P, MvPolynomial.C c⁻¹ * Q, fun d => ⟨?_, ?_⟩, ?_, ?_⟩
  · have hA : v (MvPolynomial.aeval T (MvPolynomial.C c⁻¹ * P)) ≤ 1 := by
      rw [map_mul, MvPolynomial.aeval_C, map_mul, hvc, map_inv₀]
      rw [map_div₀, h_zmod2] at hx
      rwa [div_eq_inv_mul] at hx
    exact (coeff_valuation_le_support_sup u _ d).trans ((hG _).symm.le.trans hA)
  · rw [MvPolynomial.coeff_C_mul, map_mul, map_inv₀]
    calc (u c)⁻¹ * u (Q.coeff d) ≤ (u c)⁻¹ * u c := by gcongr; exact (coeff_valuation_le_support_sup u Q d).trans hmax.le
      _ = 1 := inv_mul_cancel₀ huc
  · rw [map_mul, MvPolynomial.aeval_C, map_mul, hvc, map_inv₀, h_zmod2, inv_mul_cancel₀ huc]
  · rw [map_mul, map_mul, MvPolynomial.aeval_C, mul_comm (algebraMap E F c⁻¹), ← mul_assoc,
      div_mul_cancel₀ _ hQ, mul_comm]

end FreeRing

open FreeRing in
public theorem prop_hyp_a_concl_free_ring_valuation_independence_main_theorems_2 : prop_hyp_a_concl_free_ring_valuation_independence_main_theorems_3 := by
  classical
  intro hF h_taylor_eq h_norm_bound_4 F E Ω _ _ _ _ _ _ a b s w hW g hP ⟨T, hT⟩ h_indep_pair_7
  obtain ⟨y, hy⟩ := hT.etale
  have obtain_witness_3_2 := (h_norm_bound_4 F E Ω a b s w hW h_indep_pair_7).2.1 g T hT.gauss_norm
  set K₀ : IntermediateField dual_algebraic_closure_Q F := IntermediateField.adjoin dual_algebraic_closure_Q (Set.range T) with hK₀
  set E' : IntermediateField dual_algebraic_closure_Q Ω := IntermediateField.adjoin dual_algebraic_closure_Q (Set.range b ∪ a '' (K₀ : Set F)) with h_k_exists_2
  have h_b_le_e : ∀ e, b e ∈ E' := fun e => IntermediateField.subset_adjoin _ _ (Or.inl ⟨e, rfl⟩)
  have h_root_set : ∀ k : K₀, a k ∈ E' := fun k => IntermediateField.subset_adjoin _ _ (Or.inr ⟨k, k.2, rfl⟩)
  let j₁ : E →+* E' := (b : E →+* Ω).codRestrict E' h_b_le_e
  letI : Algebra E E' := j₁.toAlgebra
  haveI : IsScalarTower dual_algebraic_closure_Q E E' := IsScalarTower.of_algebraMap_eq fun c => Subtype.ext (by
    change algebraMap dual_algebraic_closure_Q Ω c = b (algebraMap dual_algebraic_closure_Q E c)
    exact (b.commutes c).symm)
  have valuation_subring_integral_2 : ∀ i, T i ∈ K₀ := fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  let T' : Fin g → E' := fun i => ⟨a (T i), h_root_set ⟨T i, valuation_subring_integral_2 i⟩⟩
  have exp_nilpotent_intertiner : ∀ P : MvPolynomial (Fin g) E, algebraMap E' Ω (MvPolynomial.aeval T' P) =
      ∑ d ∈ P.support, b (P.coeff d) * ∏ i ∈ d.support, a (T i) ^ d i := by
    intro P
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    simp only [map_sum, map_mul, map_prod, map_pow]
    rfl
  have h_intro_24 : ∀ P : MvPolynomial (Fin g) E,
      w (∑ d ∈ P.support, b (P.coeff d) * ∏ i ∈ d.support, a (T i) ^ d i) =
        P.support.sup fun d => edge_point w b (P.coeff d) := by
    intro P
    letI : Algebra E Ω := (b : E →+* Ω).toAlgebra
    have h := obtain_witness_3_2 P
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq] at h
    exact h
  have hG' : valuation_subring_condition_Frame (edge_point w b) (w.comap (algebraMap E' Ω)) T' := fun P => by
    rw [Valuation.comap_apply, exp_nilpotent_intertiner]
    exact h_intro_24 P
  have htop : IntermediateField.adjoin E (Set.range T') = ⊤ := by
    let Q : IntermediateField dual_algebraic_closure_Q Ω :=
      ((IntermediateField.adjoin E (Set.range T')).restrictScalars dual_algebraic_closure_Q).map E'.val
    have a_mem_q : ∀ i, a (T i) ∈ Q := fun i => (IntermediateField.mem_map _).2
      ⟨T' i, (IntermediateField.mem_restrictScalars dual_algebraic_closure_Q).2 (IntermediateField.subset_adjoin E _ ⟨i, rfl⟩), rfl⟩
    have h_k0_map_le_q : K₀.map a ≤ Q := by
      rw [hK₀, IntermediateField.adjoin_map]
      exact IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact a_mem_q i)
    have h_adjoin_le_q : E' ≤ Q := IntermediateField.adjoin_le_iff.2 (Set.union_subset
      (by
        rintro _ ⟨e, rfl⟩
        exact (IntermediateField.mem_map _).2 ⟨algebraMap E E' e,
          (IntermediateField.mem_restrictScalars dual_algebraic_closure_Q).2 ((IntermediateField.adjoin E (Set.range T')).algebraMap_mem e),
          rfl⟩)
      (by rintro _ ⟨k, hk, rfl⟩; exact h_k0_map_le_q ⟨k, hk, rfl⟩))
    refine eq_top_iff.2 fun e _ => ?_
    obtain ⟨m, hm, mem_map_witness⟩ := (IntermediateField.mem_map _).1 (h_adjoin_le_q e.2)
    have h_eq_6 : m = e := Subtype.ext mem_map_witness
    rw [← h_eq_6]
    exact (IntermediateField.mem_restrictScalars dual_algebraic_closure_Q).1 hm
  let witt_frobenius_correction_poly : K₀ →+* E' := ((a : F →+* Ω).comp (algebraMap K₀ F)).codRestrict E' h_root_set
  letI : Algebra K₀ E' := witt_frobenius_correction_poly.toAlgebra
  have hb : ∀ k, algebraMap E' Ω (witt_frobenius_correction_poly k) = a k := fun k => rfl
  have hb' : ∀ k, ((witt_frobenius_correction_poly k : E') : Ω) = a k := fun k => rfl
  have hP' := dual_valuation_properties.dual_property_symmetry_consequence _ _ _ _ _ _ _ _ hP
  have hcomp : commuting_square_compatible (algebraMap K₀ F) (algebraMap K₀ E') (a : F →+* Ω) (algebraMap E' Ω) := by
    refine ⟨RingHom.ext fun k => rfl, fun n x hx => ?_, ?_⟩
    · letI := (a : F →+* Ω).toAlgebra
      rw [Fintype.linearIndependent_iff] at hx ⊢
      have key := dual_valuation_properties.dual_is_proper dual_algebraic_closure_Q E F Ω b a K₀ hP' n (fun j => algebraMap E' Ω (x j))
        (fun j => (x j).2)
        (fun c hc => funext fun j => hx c ((algebraMap E' Ω).injective (by
          rw [map_sum, map_zero]
          simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra, hb, hb'] using hc)) j)
      intro f hf
      exact congrFun (key f (by simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using hf))
    · rw [eq_top_iff, ← hP.2.2]
      refine Subfield.closure_mono (Set.union_subset ?_ ?_)
      · rintro _ ⟨e, rfl⟩
        exact Or.inr ⟨j₁ e, rfl⟩
      · rintro _ ⟨f, rfl⟩
        exact Or.inl ⟨f, rfl⟩
  have h_y_witness : dual_integral_valuation_separable_condition E' w (a y) := dual_valuation_properties.dual_valuation_compatibility_property_dual_valuation_properties_3 K₀ F E' Ω a (edge_point w a) w y hcomp (fun _ => rfl) hy
  refine ⟨fun x _ hx => ?_, fun intertwining_structured_decomposition_partition_3 => ?_⟩
  · set R : Subring Ω := Subring.closure (a '' {x | w (a x) ≤ 1} ∪ b '' {x | w (b x) ≤ 1})
    have coefficients_realizable_as_mvpolynomials : ∀ P : MvPolynomial (Fin g) E, (∀ d, edge_point w b (P.coeff d) ≤ 1) →
        algebraMap E' Ω (MvPolynomial.aeval T' P) ∈ R := by
      intro P hP
      rw [exp_nilpotent_intertiner]
      refine R.sum_mem fun d _ => R.mul_mem (Subring.subset_closure (Or.inr ⟨P.coeff d, hP d, rfl⟩)) ?_
      exact R.prod_mem fun i _ => R.pow_mem (Subring.subset_closure (Or.inl ⟨T i, hT.frame.mem i, rfl⟩)) _
    have hyv : w (a y) ≤ 1 := valuation_bound_on_root_of_monic_poly (edge_point w a) (minpoly.monic hy.1) hy.2.2.1 (minpoly.aeval _ _)
    have hgen : ∀ z ∈ insert (a y) {z ∈ Set.range (algebraMap E' Ω) | w z ≤ 1}, ∃ β ∈ R, w β = 1 ∧ z * β ∈ R := by
      rintro z (rfl | ⟨⟨e, rfl⟩, he⟩)
      · exact ⟨1, R.one_mem, map_one w, by rw [mul_one]; exact Subring.subset_closure (Or.inl ⟨y, hyv, rfl⟩)⟩
      · obtain ⟨A, B, hAB, hB1, heq⟩ := integral_element_valuation_representation (edge_point w b) (w.comap (algebraMap E' Ω)) T' hG' htop e he
        refine ⟨_, coefficients_realizable_as_mvpolynomials B fun d => (hAB d).2, hB1, ?_⟩
        rw [← map_mul, heq]
        exact coefficients_realizable_as_mvpolynomials A fun d => (hAB d).1
    obtain ⟨α, hα, β, hβ, weight_diff_eq_g, h_last_12⟩ := h_taylor_eq E' Ω w (a y) h_y_witness x hx
    obtain ⟨β₁, hβ₁, h_val_cleared_2, h_valuation_cleared⟩ := valuation_cleared_by_subring_element w R _ hgen α hα
    obtain ⟨β₂, h_remaining_23, beta_cleared, h_val_cleared⟩ := valuation_cleared_by_subring_element w R _ hgen β hβ
    refine ⟨α * β₁ * β₂, R.mul_mem h_valuation_cleared h_remaining_23, β * β₂ * β₁, R.mul_mem h_val_cleared hβ₁, ?_, ?_⟩
    · rw [map_mul, map_mul, weight_diff_eq_g, h_val_cleared_2, beta_cleared, one_mul, one_mul]
    · rw [← h_last_12]
      ring
  · have all_evals_vanish := (hF.dual_extension_multivariate_theorem E E' g T' s (edge_point w b) (w.comap (algebraMap E' Ω)) intertwining_structured_decomposition_partition_3 htop hG').1
    exact (hF.dual_extension_simple_theorem E' Ω s w (a y) all_evals_vanish h_y_witness).1

end bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems
