module
public import Proofs.integral_closure_valuation_transcendence
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

@[expose] public section

noncomputable section
namespace bounded_height_framework.valuation_transcendence_main
open Polynomial IntermediateField

namespace basis_comparison_property

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def integral_rational_function_subring (k : Type) [Field k] : Subring (RatFunc k) where
  carrier := {r | r.intDegree ≤ 0}
  zero_mem' := by simp
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    by_cases hx0 : x = 0
    · simp [hx0]
    by_cases hy0 : y = 0
    · simp [hy0]
    rw [RatFunc.intDegree_mul hx0 hy0]
    omega
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    by_cases hxy : x + y = 0
    · simp [hxy]
    by_cases hy0 : y = 0
    · simpa [hy0] using hx
    exact (RatFunc.intDegree_add_le hy0 hxy).trans (max_le hx hy)
  neg_mem' := by
    intro x hx
    simpa using hx

def polynomial_subring (k : Type) [Field k] : Subring (RatFunc k) := (algebraMap k[X] (RatFunc k)).range

theorem mem_polynomial_subring_iff {r : RatFunc k} : r ∈ polynomial_subring k ↔ ∃ p : k[X], algebraMap k[X] (RatFunc k) p = r :=
  RingHom.mem_range

theorem algHom_vecMul_swap (φ : RatFunc k →ₐ[k] K) {ι : Type} [Fintype ι] (r : ι → RatFunc k)
    (M : Matrix ι ι (RatFunc k)) (u v : ι → K) (hu : ∀ l, u l = ∑ j, φ (M l j) * v j) :
    ∑ l, φ (r l) * u l = ∑ j, φ (Matrix.vecMul r M j) * v j := by
  simp only [hu, Matrix.vecMul, dotProduct, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem algHom_matrix_product_swap (φ : RatFunc k →ₐ[k] K) {ι : Type} [Fintype ι] (M N : Matrix ι ι (RatFunc k))
    (v w : ι → K) (boolean_component_weight : ∀ j, v j = ∑ l, φ (N j l) * w l) (i : ι) :
    ∑ j, φ (M i j) * v j = ∑ l, φ ((M * N) i l) * w l := by
  rw [algHom_vecMul_swap φ (M i) N v w boolean_component_weight]
  rfl

theorem algHom_identity_matrix (φ : RatFunc k →ₐ[k] K) {ι : Type} [Fintype ι] [DecidableEq ι] (w : ι → K) (i : ι) :
    ∑ l, φ ((1 : Matrix ι ι (RatFunc k)) i l) * w l = w i := by
  simp [Matrix.one_apply]

theorem algHom_subring_membership_transfer (φ : RatFunc k →ₐ[k] K) {ι : Type} [Fintype ι] (S : Subring (RatFunc k))
    (M : Matrix ι ι (RatFunc k)) (hM : ∀ i j, M i j ∈ S) (u v : ι → K) (hu : ∀ l, u l = ∑ j, φ (M l j) * v j)
    (x : K) (hx : ∃ r : ι → RatFunc k, (∀ l, r l ∈ S) ∧ x = ∑ l, φ (r l) * u l) :
    ∃ r : ι → RatFunc k, (∀ l, r l ∈ S) ∧ x = ∑ l, φ (r l) * v l := by
  obtain ⟨r, hr, rfl⟩ := hx
  refine ⟨Matrix.vecMul r M, fun j => ?_, algHom_vecMul_swap φ r M u v hu⟩
  exact Subring.sum_mem _ fun l _ => Subring.mul_mem _ (hr l) (hM l j)


theorem mem_integral_rational_function_subring_iff {r : RatFunc k} : r ∈ integral_rational_function_subring k ↔ r.intDegree ≤ 0 := Iff.rfl

theorem inverse_entries_integral {ι : Type} [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι (RatFunc k))
    (hQ : ∀ i j, Q i j ∈ integral_rational_function_subring k) (total_coeff_degree : Q.det.intDegree = 0) (i j : ι) :
    Q⁻¹ i j ∈ integral_rational_function_subring k := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  refine Subring.mul_mem _ ?_ ?_
  · rw [mem_integral_rational_function_subring_iff, RatFunc.intDegree_inv, total_coeff_degree, neg_zero]
  · let Q' : Matrix ι ι (integral_rational_function_subring k) := fun a b => ⟨Q a b, hQ a b⟩
    have hQ' : (integral_rational_function_subring k).subtype.mapMatrix Q' = Q := by
      ext a b
      rfl
    rw [← hQ', ← RingHom.map_adjugate]
    exact (Q'.adjugate i j).2

def option_elim_to_sum (t : K) (ht : Transcendental k t) : RatFunc k →ₐ[k] K :=
  RatFunc.liftAlgHom (aeval t)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (transcendental_iff_injective.mp ht))

theorem transcendental_eval_on_polynomial {t : K} (ht : Transcendental k t) (p : k[X]) :
    option_elim_to_sum t ht (algebraMap k[X] (RatFunc k) p) = aeval t p := by
  rw [option_elim_to_sum, RatFunc.liftAlgHom_apply, RatFunc.num_algebraMap, RatFunc.denom_algebraMap, map_one, div_one]

theorem transcendental_eval_on_quotient {t : K} (ht : Transcendental k t) (a b : k[X]) :
    option_elim_to_sum t ht (algebraMap k[X] (RatFunc k) a / algebraMap k[X] (RatFunc k) b) = aeval t a / aeval t b :=
  RatFunc.liftAlgHom_apply_div _ _ a b

theorem transcendental_eval_formula {t : K} (ht : Transcendental k t) (r : RatFunc k) :
    option_elim_to_sum t ht r = aeval t r.num / aeval t r.denom :=
  RatFunc.liftAlgHom_apply _ _ r

theorem transcendental_eval_X {t : K} (ht : Transcendental k t) : option_elim_to_sum t ht RatFunc.X = t := by
  rw [← RatFunc.algebraMap_X, transcendental_eval_on_polynomial, aeval_X]

theorem transcendental_eval_mem_adjoin {t : K} (ht : Transcendental k t) (r : RatFunc k) : option_elim_to_sum t ht r ∈ k⟮t⟯ := by
  have h : ∀ p : k[X], aeval t p ∈ k⟮t⟯ := fun p => by
    rw [← AdjoinSimple.algebraMap_gen k t, aeval_algebraMap_apply, IntermediateField.algebraMap_apply]
    exact (aeval (AdjoinSimple.gen k t) p).2
  rw [transcendental_eval_formula]
  exact div_mem (h _) (h _)

theorem transcendental_eval_surjective {t : K} (ht : Transcendental k t) (c : k⟮t⟯) : ∃ r, option_elim_to_sum t ht r = c := by
  have h : k⟮t⟯ ≤ (option_elim_to_sum t ht).fieldRange := adjoin_simple_le_iff.mpr ⟨RatFunc.X, transcendental_eval_X ht⟩
  exact AlgHom.mem_fieldRange.mp (h c.2)

theorem adjoin_smul_eq_coe_mul {t : K} (c : k⟮t⟯) (x : K) : c • x = (c : K) * x := by
  rw [Algebra.smul_def, IntermediateField.algebraMap_apply]

theorem span_kt_implies_rational_function_expansion {t : K} (ht : Transcendental k t) {ι : Type} [Fintype ι] {v : ι → K}
    (hs : Submodule.span k⟮t⟯ (Set.range v) = ⊤) (x : K) : ∃ r : ι → RatFunc k, x = ∑ l, option_elim_to_sum t ht (r l) * v l := by
  have hx : x ∈ Submodule.span k⟮t⟯ (Set.range v) := by
    rw [hs]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k⟮t⟯).mp hx
  choose r hr using fun l => transcendental_eval_surjective ht (c l)
  refine ⟨r, ?_⟩
  rw [← hc]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [adjoin_smul_eq_coe_mul, hr]

theorem linear_independent_rational_function_vanishing {t : K} (ht : Transcendental k t) {ι : Type} [Fintype ι] {v : ι → K}
    (hi : LinearIndependent k⟮t⟯ v) (r : ι → RatFunc k) (h : ∑ l, option_elim_to_sum t ht (r l) * v l = 0) : r = 0 := by
  have h0 := Fintype.linearIndependent_iff.mp hi (fun l => ⟨option_elim_to_sum t ht (r l), transcendental_eval_mem_adjoin ht _⟩) (by
    rw [← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [adjoin_smul_eq_coe_mul])
  funext l
  have h1 := congrArg Subtype.val (h0 l)
  simpa using h1

theorem span_transfer_via_matrix {t : K} (ht : Transcendental k t) {ι : Type} [Fintype ι] {u v : ι → K}
    (hs : Submodule.span k⟮t⟯ (Set.range u) = ⊤) (M : Matrix ι ι (RatFunc k))
    (hu : ∀ l, u l = ∑ j, option_elim_to_sum t ht (M l j) * v j) : Submodule.span k⟮t⟯ (Set.range v) = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  obtain ⟨r, hr⟩ := span_kt_implies_rational_function_expansion ht hs x
  obtain ⟨r', -, hr'⟩ := algHom_subring_membership_transfer (option_elim_to_sum t ht) ⊤ M (fun _ _ => Subring.mem_top _) u v hu x
    ⟨r, fun _ => Subring.mem_top _, hr⟩
  refine (Submodule.mem_span_range_iff_exists_fun k⟮t⟯).mpr ⟨fun l => ⟨option_elim_to_sum t ht (r' l), transcendental_eval_mem_adjoin ht _⟩, ?_⟩
  rw [hr']
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [adjoin_smul_eq_coe_mul]

theorem integral_closure_char_with_weighted_basis {t : K} (ht : Transcendental k t) {ι : Type} [Fintype ι] (v : ι → K) (x : K) :
    (∃ p : ι → k[X], x = ∑ l, aeval t (p l) * v l) ↔
      ∃ r : ι → RatFunc k, (∀ l, r l ∈ polynomial_subring k) ∧ x = ∑ l, option_elim_to_sum t ht (r l) * v l := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨fun l => algebraMap _ _ (p l), fun l => mem_polynomial_subring_iff.mpr ⟨p l, rfl⟩, by simp only [transcendental_eval_on_polynomial]⟩
  · rintro ⟨r, hr, rfl⟩
    simp only [mem_polynomial_subring_iff] at hr
    choose p hp using hr
    exact ⟨p, by simp only [← hp, transcendental_eval_on_polynomial]⟩

theorem valuation_ring_char_with_weighted_basis {t : K} (ht : Transcendental k t) {ι : Type} [Fintype ι] (v : ι → K) (x : K) :
    (∃ a b : ι → k[X], (∀ l, b l ≠ 0) ∧ (∀ l, (a l).natDegree ≤ (b l).natDegree) ∧
      x = ∑ l, aeval t (a l) / aeval t (b l) * v l) ↔
      ∃ r : ι → RatFunc k, (∀ l, r l ∈ integral_rational_function_subring k) ∧ x = ∑ l, option_elim_to_sum t ht (r l) * v l := by
  constructor
  · rintro ⟨a, b, hb, hab, rfl⟩
    refine ⟨fun l => algebraMap _ _ (a l) / algebraMap _ _ (b l), fun l => ?_, by simp only [transcendental_eval_on_quotient]⟩
    rw [mem_integral_rational_function_subring_iff]
    by_cases ha : a l = 0
    · simp [ha]
    rw [RatFunc.intDegree_div (RatFunc.algebraMap_ne_zero ha) (RatFunc.algebraMap_ne_zero (hb l)),
      RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
    have := hab l
    omega
  · rintro ⟨r, hr, rfl⟩
    refine ⟨fun l => (r l).num, fun l => (r l).denom, fun l => (r l).denom_ne_zero, fun l => ?_,
      by simp only [transcendental_eval_formula]⟩
    have := mem_integral_rational_function_subring_iff.mp (hr l)
    unfold RatFunc.intDegree at this
    show (r l).num.natDegree ≤ (r l).denom.natDegree
    omega

end basis_comparison_property

open basis_comparison_property in
theorem kt_module_instance : basis_comparison_property := by
  intro hB k K _ _ _ _ _ t ht m e f he transcendence_linear_dependence_from_unique_derivation h_lin_dep hf bilinear_form_sub_left hypothesis_arg
  classical
  choose A hA using fun i => span_kt_implies_rational_function_expansion ht bilinear_form_sub_left (e i)
  have det_bound_divisibility : (Matrix.of A).det ≠ 0 := by
    intro h0
    obtain ⟨w, hw0, hw⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
    apply hw0
    apply linear_independent_rational_function_vanishing ht he
    rw [algHom_vecMul_swap (option_elim_to_sum t ht) w (Matrix.of A) e f hA, hw]
    simp
  obtain ⟨P, Q, d, hP, hQ, h_log_height_nonneg_2, h_aeval_bound_2, hPQ⟩ := hB k m (Matrix.of A) det_bound_divisibility
  set φ := option_elim_to_sum t ht with hφ
  set well_typed_assignment := P.map (algebraMap k[X] (RatFunc k)) with h_t_3
  set p_inv_map := P⁻¹.map (algebraMap k[X] (RatFunc k)) with h_inv_eq_product
  have h_annihilator_prod : well_typed_assignment * p_inv_map = 1 := by
    rw [h_t_3, h_inv_eq_product, ← Matrix.map_mul, Matrix.mul_nonsing_inv P hP]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have h_annihilator_eq_one : p_inv_map * well_typed_assignment = 1 := by
    rw [h_t_3, h_inv_eq_product, ← Matrix.map_mul, Matrix.nonsing_inv_mul P hP]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  let ω : Fin m → K := fun i => ∑ j, φ (p_inv_map i j) * e j
  have e_eq_sum_phi : ∀ i, e i = ∑ j, φ (well_typed_assignment i j) * ω j := fun i => by
    rw [algHom_matrix_product_swap φ well_typed_assignment p_inv_map ω e (fun j => rfl) i, h_annihilator_prod, algHom_identity_matrix]
  have h_funext_eq : ∀ i, ω i = ∑ j, φ ((Matrix.diagonal (fun l => RatFunc.X ^ d l) * Q : Matrix (Fin m) (Fin m) (RatFunc k)) i j) * f j := by
    intro i
    show ∑ j, φ (p_inv_map i j) * e j = _
    rw [algHom_matrix_product_swap φ p_inv_map (Matrix.of A) e f hA i, hPQ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h_annihilator_eq_one, Matrix.one_mul]
  have height_of_finite_family_nonneg : t ≠ 0 := by
    rw [← transcendental_eval_X ht]
    exact (_root_.map_ne_zero _).mpr RatFunc.X_ne_zero
  let ω' : Fin m → K := fun i => ω i * t ^ (-d i)
  have h_omega_eq_sum : ∀ i, ω' i = ∑ j, φ (Q i j) * f j := by
    intro i
    simp only [ω', h_funext_eq i, Matrix.diagonal_mul, map_mul, map_zpow₀, hφ, transcendental_eval_X, mul_assoc, ← Finset.mul_sum]
    rw [mul_comm, mul_assoc, ← zpow_add₀ height_of_finite_family_nonneg, neg_add_cancel, zpow_zero, mul_one]
  have h_f_eq_sum : ∀ i, f i = ∑ j, φ (Q⁻¹ i j) * ω' j := fun i => by
    rw [algHom_matrix_product_swap φ Q⁻¹ Q ω' f h_omega_eq_sum i, Matrix.nonsing_inv_mul Q (isUnit_iff_ne_zero.mpr h_log_height_nonneg_2), algHom_identity_matrix]
  have h_deformation : Submodule.span k⟮t⟯ (Set.range ω) = ⊤ := span_transfer_via_matrix ht transcendence_linear_dependence_from_unique_derivation well_typed_assignment e_eq_sum_phi
  refine ⟨ω, d, ⟨?_, h_deformation, fun x => ?_, fun x => ?_⟩⟩
  · refine linearIndependent_of_top_le_span_of_card_eq_finrank h_deformation.ge ?_
    rw [Module.finrank_eq_card_basis (Module.Basis.mk he transcendence_linear_dependence_from_unique_derivation.ge)]
  · refine (h_lin_dep x).trans ((integral_closure_char_with_weighted_basis ht e x).trans (Iff.trans ⟨fun h => ?_, fun h => ?_⟩ (integral_closure_char_with_weighted_basis ht ω x).symm))
    · exact algHom_subring_membership_transfer φ _ well_typed_assignment (fun i j => mem_polynomial_subring_iff.mpr ⟨P i j, rfl⟩) e ω e_eq_sum_phi x h
    · exact algHom_subring_membership_transfer φ _ p_inv_map (fun i j => mem_polynomial_subring_iff.mpr ⟨P⁻¹ i j, rfl⟩) ω e (fun i => rfl) x h
  · refine (hypothesis_arg x).trans ((valuation_ring_char_with_weighted_basis ht f x).trans (Iff.trans ⟨fun h => ?_, fun h => ?_⟩ (valuation_ring_char_with_weighted_basis ht ω' x).symm))
    · exact algHom_subring_membership_transfer φ _ Q⁻¹ (inverse_entries_integral Q hQ h_aeval_bound_2) f ω' h_f_eq_sum x h
    · exact algHom_subring_membership_transfer φ _ Q hQ ω' f h_omega_eq_sum x h

end bounded_height_framework.valuation_transcendence_main
