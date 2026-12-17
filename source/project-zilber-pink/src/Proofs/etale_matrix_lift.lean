import Proofs.adjoint_map_coefficients
import Proofs.ring_hom_ad_derivation_lift
import Proofs.derivation_matrix_leibniz
import Proofs.flat_base_reduced
import Proofs.etale_algebra_lift
import Proofs.idempotent_lift_etale

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace fast_growing_bounds_algebraic.C.bounded_by_s_class
open Matrix MvPolynomial almost_complex_lattice_automorphic almost_complex_lattice_automorphic.evaluation_subspace almost_complex_lattice_automorphic.evaluation_subspace.P almost_complex_lattice_automorphic.L
open matrix_degree_bounded (CoefficientData)
open Ideal.Quotient (mk mk_surjective)
variable {s : CoefficientData} {B B₁ U U' : Type} [CommRing B] [CommRing B₁] [CommRing U] [CommRing U'] (P : subspace_data_structure B s.N s.m) (m : ℕ)
  (J : Fin s.N → Fin s.N × Fin s.N)

def valuation_lifting (g : sq_matrix s.N U) : sq_matrix s.N U :=
  of fun b c => if s.w b = 1 then ∑ k, (s.L.c c (J b).1 k : U) * g k (J b).2 else if b = c then 1 else 0
def modified_determinant_etale_matrix_solution_lift (g : sq_matrix s.N U) : U := m * (2 * (transpose_relation s.L U).det) * (g.det * (valuation_lifting J g).det)
abbrev local_index_type (s : CoefficientData) := Option (Fin s.N × Fin s.N)
abbrev separating_model_data (s : CoefficientData) := Option (Fin s.N ⊕ Option (Fin s.N) × Fin s.N × Fin s.N)
def gl_int_to_matrix_R (y : local_index_type s → U) : sq_matrix s.N U := of fun i j => y (some (i, j))
def lt_def_2 (φ : B →+* U) (n : Fin s.N → U) (y : local_index_type s → U) : separating_model_data s → U
  | none => y none * modified_determinant_etale_matrix_solution_lift m J (gl_int_to_matrix_R y) - 1
  | some (.inl b) => if s.w b = 1 then y (some (J b)) - n b else 0
  | some (.inr (none, p)) => (gl_int_to_matrix_R y * P.ad φ (φ ∘ P.h) - diag_weight_shift s U * gl_int_to_matrix_R y) p.1 p.2
  | some (.inr (some i, p)) => (gl_int_to_matrix_R y * (P.c i).map φ - ad s.L U (fun a => gl_int_to_matrix_R y a i) * gl_int_to_matrix_R y) p.1 p.2
def pure_shimura_bounds_composite_structure (φ : B →+* U) (n : Fin s.N → U) (g : sq_matrix s.N U) : Prop :=
  lie_subalgebra_carrier_condition P φ g ∧ (∀ b, s.w b = 1 → g (J b).1 (J b).2 = n b) ∧ IsUnit (modified_determinant_etale_matrix_solution_lift m J g)
theorem ad_matrix_product_expand (g : sq_matrix s.N U) (a : vec_2 s.N U) (i j) : (ad s.L U a * g) i j = ∑ c, (∑ k, (s.L.c c i k : U) * g k j) * a c := by
  rw [ad, Matrix.sum_mul, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun c _ => by rw [smul_mul_assoc, mul_comm]; rfl
theorem conj_matrix_vec_mul (g : sq_matrix s.N U) (a : vec_2 s.N U) (b) :
    (valuation_lifting J g *ᵥ a) b = if s.w b = 1 then (ad s.L U a * g) (J b).1 (J b).2 else a b := by
  split_ifs with h <;> simp [valuation_lifting, h, mulVec, dotProduct, ad_matrix_product_expand]
theorem kernel_apply_x (L : structure_alt_jac s.N) (ψ : U →+* U') : ψ (transpose_relation L U).det = (transpose_relation L U').det := (ψ.map_det _).trans (congrArg det (by ext; simp [transpose_relation]))
theorem modified_det_ring_hom_compat (ψ : U →+* U') (g : sq_matrix s.N U) : ψ (modified_determinant_etale_matrix_solution_lift m J g) = modified_determinant_etale_matrix_solution_lift m J (g.map ψ) := by
  have a : ψ.mapMatrix (transpose_relation s.L U) = transpose_relation s.L U' := by ext; simp [transpose_relation]
  have b : ψ.mapMatrix (valuation_lifting J g) = valuation_lifting J (g.map ψ) := by ext; simp [valuation_lifting, apply_ite ψ]
  simp only [modified_determinant_etale_matrix_solution_lift, map_mul, map_natCast, map_ofNat, RingHom.map_det, a, b]
  rfl
variable {P m J} {φ : B →+* U} {n : Fin s.N → U} {y y' : local_index_type s → U} {g g' : sq_matrix s.N U}
theorem lt_def_ring_hom_compat (ψ : U →+* U') (i) : ψ (lt_def_2 P m J φ n y i) = lt_def_2 P m J (ψ.comp φ) (ψ ∘ n) (ψ ∘ y) i := by
  rcases i with _ | b | ⟨_ | i, p⟩
  · simp only [lt_def_2, map_sub, map_mul, map_one, modified_det_ring_hom_compat]; rfl
  · simp [lt_def_2, apply_ite ψ]
  · refine congrFun₂ (show (_ - _ : sq_matrix s.N U).map ψ = _ - _ by
      rw [Matrix.map_sub _ (map_sub ψ), Matrix.map_mul, Matrix.map_mul, ad_map_ring_hom_commutes, map_compat_evaluation_lift_propagation]; rfl) p.1 p.2
  · refine congrFun₂ (show (_ - _ : sq_matrix s.N U).map ψ = _ - _ by
      rw [Matrix.map_sub _ (map_sub ψ), Matrix.map_mul, Matrix.map_mul, map_ad_map]; rfl) p.1 p.2
theorem poly_eval_zero_ring_hom_map (h : lt_def_2 P m J φ n y = 0) (ψ : U →+* U') : lt_def_2 P m J (ψ.comp φ) (ψ ∘ n) (ψ ∘ y) = 0 :=
  funext fun i => (lt_def_ring_hom_compat ψ i).symm.trans ((congrArg ψ (congrFun h i)).trans (map_zero ψ))
theorem unit_det_factorization (h : IsUnit (modified_determinant_etale_matrix_solution_lift m J g)) : IsUnit (m : U) ∧ submodule_extension_structure s U ∧ IsUnit g.det ∧ IsUnit (valuation_lifting J g).det := by
  simpa only [modified_determinant_etale_matrix_solution_lift, submodule_extension_structure, IsUnit.mul_iff, and_assoc] using h
theorem reindexed_product_function (h : lt_def_2 P m J φ n y = 0) : pure_shimura_bounds_composite_structure P m J φ n (gl_int_to_matrix_R y) :=
  have u : IsUnit (modified_determinant_etale_matrix_solution_lift m J (gl_int_to_matrix_R y)) := .of_mul_eq_one_right _ (sub_eq_zero.1 (congrFun h none))
  ⟨unit_solution_characterization ((isUnit_iff_isUnit_det _).2 (unit_det_factorization u).2.2.1)
    (fun i => sub_eq_zero.1 (Matrix.ext fun a b => congrFun h (some (.inr (some i, a, b)))))
    (sub_eq_zero.1 (Matrix.ext fun a b => congrFun h (some (.inr (none, a, b))))),
    fun b e => sub_eq_zero.1 ((if_pos e).symm.trans (congrFun h (some (.inl b)))), u⟩
theorem pure_shimura_bounds_composite_structure.ex (h : pure_shimura_bounds_composite_structure P m J φ n g) : ∃ y, gl_int_to_matrix_R y = g ∧ lt_def_2 P m J φ n y = 0 := by
  obtain ⟨u, e⟩ := h.2.2.exists_left_inv
  refine ⟨(·.elim u fun p => g p.1 p.2), rfl, funext fun i => ?_⟩
  rcases i with _ | b | ⟨_ | i, p⟩
  · exact sub_eq_zero.2 e
  · exact ite_eq_right_iff.2 fun o => sub_eq_zero.2 (h.2.1 b o)
  · exact congrFun₂ (sub_eq_zero.2 h.1.2.2) p.1 p.2
  · exact congrFun₂ (sub_eq_zero.2 (solution_implies_coefficient_adjoint_identity h.1 i)) p.1 p.2
theorem poly_eval_zero_unique (h : lt_def_2 P m J φ n y = 0) (h' : lt_def_2 P m J φ n y' = 0) (e : gl_int_to_matrix_R y = gl_int_to_matrix_R y') : y = y' := funext fun j => by
  rcases j with _ | p
  · exact (reindexed_product_function h').2.2.mul_right_cancel ((e ▸ sub_eq_zero.1 (congrFun h none)).trans (sub_eq_zero.1 (congrFun h' none)).symm)
  · exact congrFun₂ e p.1 p.2
theorem root_of_unity_squared_eq_one {b : Fin s.N} (h : s.w b ≠ 1) : (((s.w b : ℕ) : U) - 1) * (((s.w b : ℕ) : U) - 1) = 1 := by
  generalize s.w b = k at h
  fin_cases k
  · simp
  · exact absurd rfl h
  · norm_num
section
variable {I : Ideal U} (hI : I * I = ⊥)
local notation "q" => RingHom.mapMatrix (mk I)
theorem matrix_vec_mul_entry_in_ideal {M : sq_matrix s.N U} {x : vec_2 s.N U} {i} (h : ∀ j, M i j * x j ∈ I) : (M *ᵥ x) i ∈ I :=
  show ∑ j, M i j * x j ∈ I from I.sum_mem fun j _ => h j
theorem twisted_form_bracket_identity {a : vec_2 s.N U} (h : ∀ i, a i ∈ I) : q (ad s.L U a) = 0 := (map_ad_map _ a).trans (by
  rw [show mk I ∘ a = 0 from funext fun i => Ideal.Quotient.eq_zero_iff_mem.2 (h i)]; exact (ad_linear_map_simultaneous_diagonalization_lie _ _).map_zero)
include hI
theorem is_lift_unique (h : pure_shimura_bounds_composite_structure P m J φ n g) (h' : pure_shimura_bounds_composite_structure P m J φ n g') (e : q g = q g') : g = g' := by
  obtain ⟨-, ⟨-, k⟩, u, v⟩ := unit_det_factorization h'.2.2
  obtain ⟨-, a1, a2⟩ := ratio_of_solutions_properties h.1 h'.1
  have a3 := nonsing_inv_mul_cancel_right g' g u
  have a_le_t_minus_invR_times_J_with_Q : q (g * g'⁻¹) = 1 := by rw [map_mul, e, ← map_mul, mul_nonsing_inv _ u, map_one]
  obtain ⟨D, hD⟩ : ∃ D, g * g'⁻¹ = 1 + D := ⟨_, (add_sub_cancel _ _).symm⟩
  rw [hD] at a1 a2 a3 a_le_t_minus_invR_times_J_with_Q
  rw [map_add, map_one, add_eq_left] at a_le_t_minus_invR_times_J_with_Q
  obtain ⟨a, rfl⟩ := ad_surjective k (δ := D) fun x => by
    have := a1 x
    rw [add_mulVec, one_mulVec, ad_additive_adjoint_structure_constants, add_mul, add_mul, mul_add, mul_add, imag_det_def hI (twisted_form_bracket_identity (a := D *ᵥ x) fun i => matrix_vec_mul_entry_in_ideal fun j =>
      I.mul_mem_right _ (projection_matrix.1 a_le_t_minus_invR_times_J_with_Q i j)) a_le_t_minus_invR_times_J_with_Q] at this
    linear_combination (norm := noncomm_ring) -this
  have ackermann_bound_by_A : diag_weight_shift s U *ᵥ a = 0 := ad_is_injective k ((ad_levich_identity s a).trans (Eq.trans (by linear_combination (norm := noncomm_ring) -a2)
    (ad_linear_map_simultaneous_diagonalization_lie _ _).map_zero.symm))
  have : a = 0 := mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 v) (funext fun b => by
    rw [mulVec_zero, conj_matrix_vec_mul]
    split_ifs with o
    · have := congrFun₂ a3 (J b).1 (J b).2
      rwa [add_mul, one_mul, Matrix.add_apply, h.2.1 b o, h'.2.1 b o, add_eq_left] at this
    · rw [← one_mul (a b), ← root_of_unity_squared_eq_one o, mul_assoc, show _ * a b = 0 from (mulVec_diagonal _ _ _).symm.trans (congrFun ackermann_bound_by_A b), mul_zero]
      rfl)
  rw [← a3, this, ad_eq_linear_map, map_zero, add_zero, one_mul]
theorem complement_mul_mu (ok : P.base_change_data) {G : sq_matrix s.N (U ⧸ I)} (h : pure_shimura_bounds_composite_structure P m J ((mk I).comp φ) (mk I ∘ n) G) : ∃ g, pure_shimura_bounds_composite_structure P m J φ n g ∧ q g = G := by
  have un {g : sq_matrix s.N U} (e : q g = G) : IsUnit (modified_determinant_etale_matrix_solution_lift m J g) := unit_lift_nilpotent_ideal I ((sq I).trans hI) _ (by
    rw [modified_det_ring_hom_compat]; exact (show g.map (mk I) = G from e) ▸ h.2.2)
  choose g₀ e using fun i j => mk_surjective (G i j)
  obtain rfl : (of g₀).map (mk I) = G := Matrix.ext e
  obtain ⟨g, gi, c⟩ := holds_evaluation_lift_propagation s B U P φ ok (unit_det_factorization (un (g := of g₀) rfl)).2.1 I _ hI h.1
  have c := sub_eq_zero.1 ((map_sub q _ _).symm.trans (projection_matrix.2 c))
  obtain ⟨a, ha, hb⟩ : ∃ a, (∀ i, a i ∈ I) ∧ valuation_lifting J g *ᵥ a = fun b => if s.w b = 1 then n b - g (J b).1 (J b).2 else 0 :=
    ⟨(valuation_lifting J g)⁻¹ *ᵥ fun b => if s.w b = 1 then n b - g (J b).1 (J b).2 else 0, fun i => matrix_vec_mul_entry_in_ideal fun b => I.mul_mem_left _ (by
      split_ifs with o
      exacts [Ideal.Quotient.eq.1 ((h.2.1 b o).symm.trans (congrFun₂ c _ _).symm), zero_mem _]),
      by rw [mulVec_mulVec, mul_nonsing_inv _ (unit_det_factorization (un c)).2.2.2, one_mulVec]⟩
  have hb b := (conj_matrix_vec_mul J g a b).symm.trans (congrFun hb b)
  have d := twisted_form_bracket_identity ha
  have o : q (1 + ad s.L U a) = 1 := by rw [map_add, d, add_zero, map_one]
  have c' : q ((1 + ad s.L U a) * g) = (of g₀).map (mk I) := by rw [map_mul, o, one_mul]; exact c
  refine ⟨_, ⟨preserved_under_unit_multiplication gi ⟨unit_of_q_unit hI (o ▸ isUnit_one), fun x => ?_, ?_⟩, fun b e => ?_, un c'⟩, c'⟩
  · have e1 := imag_det_def hI (show q (ad s.L U a * ad s.L U x - ad s.L U x * ad s.L U a) = 0 by simp only [map_sub, map_mul, d]; simp) d
    rw [add_mulVec, one_mulVec, ad_additive_adjoint_structure_constants, ad_antisymmetry_lie_algebra_adjoint_properties]
    linear_combination (norm := noncomm_ring) -e1
  · have e1 := ad_levich_identity s a
    rw [show diag_weight_shift s U *ᵥ a = 0 from funext fun b => (mulVec_diagonal _ _ _).trans (by
      by_cases e : s.w b = 1
      · simp [e]
      · simp [show a b = 0 by simpa only [if_neg e] using hb b]), ad_eq_linear_map, map_zero] at e1
    linear_combination (norm := noncomm_ring) e1
  · have := hb b
    rw [if_pos e, if_pos e] at this
    rw [add_mul, one_mul, Matrix.add_apply, this, add_sub_cancel]
end
section
variable (P m J) (φ : B →+* B₁) (n : Fin s.N → B₁)
abbrev def_growth_condition := MvPolynomial (local_index_type s) B₁ ⧸ Ideal.span (Set.range (lt_def_2 P m J ((C : B₁ →+* MvPolynomial (local_index_type s) B₁).comp φ) (C ∘ n) X))
def sup_over_finset (j : local_index_type s) : def_growth_condition P m J φ n := mk _ (X j)
def algebra_map_to_quotient : B₁ →+* def_growth_condition P m J φ n := algebraMap _ _
theorem variable_satisfies_relation_in_quotient : lt_def_2 P m J ((algebra_map_to_quotient P m J φ n).comp φ) (algebra_map_to_quotient P m J φ n ∘ n) (sup_over_finset P m J φ n) = 0 := funext fun i =>
  (lt_def_ring_hom_compat (φ := C.comp φ) (n := C ∘ n) (y := X) (mk _) i).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨i, rfl⟩))
variable {P m J φ n}
theorem convex_set_univ (c : B₁ →+* U) (h : lt_def_2 P m J (c.comp φ) (c ∘ n) y = 0) :
    ∃ θ : def_growth_condition P m J φ n →+* U, θ.comp (algebra_map_to_quotient P m J φ n) = c ∧ θ ∘ sup_over_finset P m J φ n = y := by
  have a : (eval₂Hom c y).comp C = c := RingHom.ext (eval₂Hom_C c y)
  have b : eval₂Hom c y ∘ X = y := funext (eval₂Hom_X' c y)
  exact ⟨Ideal.Quotient.lift _ (eval₂Hom c y) (Ideal.span_le (I := RingHom.ker _) |>.2 (Set.range_subset_iff.2 fun i =>
    (lt_def_ring_hom_compat _ i).trans (by rw [← RingHom.comp_assoc, ← Function.comp_assoc, ← RingHom.coe_comp, a, b, h]; rfl))), a, b⟩
theorem ring_hom_ext_from_two_compositions {θ θ' : def_growth_condition P m J φ n →+* U} (a : θ.comp (algebra_map_to_quotient P m J φ n) = θ'.comp (algebra_map_to_quotient P m J φ n))
    (b : θ ∘ sup_over_finset P m J φ n = θ' ∘ sup_over_finset P m J φ n) : θ = θ' :=
  Ideal.Quotient.ringHom_ext (ringHom_ext (RingHom.congr_fun a) (congrFun b))
theorem vanishes_under_comp (θ : def_growth_condition P m J φ n →+* U) {c : B₁ →+* U} (e : θ.comp (algebra_map_to_quotient P m J φ n) = c) :
    lt_def_2 P m J (c.comp φ) (c ∘ n) (θ ∘ sup_over_finset P m J φ n) = 0 := e ▸ poly_eval_zero_ring_hom_map (variable_satisfies_relation_in_quotient P m J φ n) θ
variable (m J φ n) in
theorem etale_under_hypothesis (ok : P.base_change_data) : (algebra_map_to_quotient P m J φ n).Etale := RingHom.etale_algebraMap.2 ⟨Algebra.FormallyEtale.iff_comp_bijective.2
    fun U _ _ I hI => ⟨fun θ θ' e => ?_, fun θ => ?_⟩, .quotient (Submodule.fg_span (Set.finite_range _))⟩
where finally
  · have a := vanishes_under_comp θ.toRingHom θ.comp_algebraMap
    have b := vanishes_under_comp θ'.toRingHom θ'.comp_algebraMap
    exact AlgHom.coe_ringHom_injective (ring_hom_ext_from_two_compositions (θ.comp_algebraMap.trans θ'.comp_algebraMap.symm)
      (poly_eval_zero_unique a b (is_lift_unique ((sq I).symm.trans hI) (reindexed_product_function a) (reindexed_product_function b) (Matrix.ext fun i j => AlgHom.congr_fun e _))))
  · have a := vanishes_under_comp θ.toRingHom (c := (mk I).comp (algebraMap B₁ U)) θ.comp_algebraMap
    obtain ⟨g, h', e⟩ := complement_mul_mu (φ := (algebraMap B₁ U).comp φ) (n := algebraMap B₁ U ∘ n) ((sq I).symm.trans hI) ok (reindexed_product_function a)
    obtain ⟨y, rfl, h⟩ := h'.ex
    obtain ⟨η, c, rfl⟩ := convex_set_univ _ h
    exact ⟨⟨η, RingHom.congr_fun c⟩, AlgHom.coe_ringHom_injective (ring_hom_ext_from_two_compositions ((AlgHom.comp_algebraMap _).trans θ.comp_algebraMap.symm)
      (poly_eval_zero_unique (poly_eval_zero_ring_hom_map h (mk I)) a e))⟩
end
theorem exists_nonvanishing_det_from_unit {K : Type} [Field K] {g : sq_matrix s.N K} (u : IsUnit g) (k : IsUnit (transpose_relation s.L K).det) : ∃ J, (valuation_lifting J g).det ≠ 0 := by
  let v (p : Fin s.N × Fin s.N) (c : {b // s.w b = 1}) : K := ∑ k, (s.L.c c p.1 k : K) * g k p.2
  have e (a : vec_2 s.N K) (h : ∀ b, s.w b ≠ 1 → a b = 0) (p) : v p ⬝ᵥ (fun c => a c) = (ad s.L K a * g) p.1 p.2 := by
    rw [ad_matrix_product_expand, ← Fintype.sum_subtype_add_sum_subtype (s.w · = 1), Finset.sum_eq_zero fun (c : {b // ¬s.w b = 1}) _ => by
      rw [h _ c.2, mul_zero], add_zero]
    rfl
  have top : Submodule.span K (Set.range v) = ⊤ := by_contra fun o => by
    obtain ⟨f, f_i_nonzero, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 o)
    let a (b : Fin s.N) : K := if h : s.w b = 1 then f fun j => if ⟨b, h⟩ = j then 1 else 0 else 0
    have r (z) : f z = z ⬝ᵥ fun c => a c := (f.pi_apply_eq_sum_univ z).trans (Finset.sum_congr rfl fun c _ => by simp [a, c.2])
    have : a = 0 := ad_is_injective k (u.mul_right_cancel (Matrix.ext fun i j => by
      rw [← e a (fun b o => dif_neg o) (i, j), ← r, hf (Submodule.subset_span ⟨_, rfl⟩), ad_eq_linear_map, map_zero, zero_mul]; rfl))
    exact f_i_nonzero (LinearMap.ext fun z => (r z).trans (by simp [this]))
  obtain ⟨f, f1, -, f2⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range v)
  let ε := Fintype.equivFinOfCardEq (α := {b // s.w b = 1}) (n := Module.finrank K (Submodule.span K (Set.range v))) (by rw [top]; simp)
  choose j hj using f1
  refine ⟨fun b => if h : s.w b = 1 then j (ε ⟨b, h⟩) else (b, b), fun o => ?_⟩
  obtain ⟨a, a0, h⟩ := exists_mulVec_eq_zero_iff.2 o
  have h b := (conj_matrix_vec_mul _ g a b).symm.trans (congrFun h b)
  have z b (o : s.w b ≠ 1) : a b = 0 := (if_neg o).symm.trans (h b)
  have : (fun c : {b // s.w b = 1} => a c) = 0 := mulVec_injective_of_isUnit (linearIndependent_rows_iff_isUnit.1
    (show LinearIndependent K (of (f ∘ ε)).row from f2.comp ε ε.injective)) (funext fun b => by
      have := h b
      rw [if_pos b.2, dif_pos b.2, ← e a z, hj] at this
      rw [mulVec_zero]; exact this)
  exact a0 (funext fun b => if o : s.w b = 1 then congrFun this ⟨b, o⟩ else z b o)
theorem derivation_vector_identity {d : Derivation ℤ U U} {a : vec_2 s.N U} (h : pure_shimura_bounds_composite_structure P m J φ n g) (z : ∀ b, d (n b) = 0) (c : differential_matrix_data P φ g d a) :
    valuation_lifting J g *ᵥ a = fun b => if s.w b = 1 then (g * P.derivation_image φ d) (J b).1 (J b).2 else
      (((s.w b : ℕ) : U) - 1) * (g *ᵥ (d ∘ φ ∘ P.h - P.derivation_image φ d *ᵥ φ ∘ P.h)) b := funext fun b => by
  rw [conj_matrix_vec_mul]
  split_ifs with o
  · rw [← c.2, Matrix.add_apply, map_apply, h.2.1 b o, z, zero_add]
  have e : d ∘ (g *ᵥ φ ∘ P.h) = 0 := ad_is_injective (unit_det_factorization h.2.2).2.1.2 (by rw [← ad_map_composition, ad_of_galois_vector_equals h.1, map_zero_evaluation_lift_propagation, ad_eq_linear_map, map_zero])
  have e' : d ∘ (g *ᵥ φ ∘ P.h) = g.map d *ᵥ φ ∘ P.h + g *ᵥ d ∘ φ ∘ P.h :=
    funext fun i => congrFun₂ (derivation_map_mul_product_rule d g (of fun i (_ : Unit) => φ (P.h i))) i ()
  rw [e, eq_sub_of_add_eq c.2, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie, ad_of_galois_vector_equals h.1] at e'
  rw [show g *ᵥ (d ∘ φ ∘ P.h - P.derivation_image φ d *ᵥ φ ∘ P.h) = diag_weight_shift s U *ᵥ a by rw [mulVec_sub]; linear_combination -e', diag_weight_shift, mulVec_diagonal,
    ← mul_assoc, root_of_unity_squared_eq_one o, one_mul]

variable {𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)} {S : Finset (sq_matrix s.N ℚ)}
variable (P 𝒬 S) in
structure good_element_structure_graded_factorization_step : Prop where
  ok : P.base_change_data
  kl : IsUnit (transpose_relation s.L ℂ).det
  ex : ∀ ε : B →+* ℂ, ∃ g, matroid_isomorphism P 𝒬 ε g
  out : ∀ (ε : B →+* ℂ) g, lie_subalgebra_carrier_condition P ε g → ∃ δ ∈ S, ∀ Q ∈ 𝒬, tau_defect P ε g Q = MvPolynomial.map (Rat.castHom ℂ) (rational_coefficient_adjustment δ Q)
variable (𝒬 S) in
def nondegenerate_shift (k : Type) [Field k] : Prop := ∀ δ ∈ S, ∀ Q ∈ 𝒬, ∀ e, (((rational_coefficient_adjustment δ Q).coeff e).num : k) = 0 → (rational_coefficient_adjustment δ Q).coeff e = 0
theorem coeff_num_nonvanishing_over_C : nondegenerate_shift 𝒬 S ℂ := fun _ _ _ _ _ h => Rat.num_eq_zero.1 (Int.cast_eq_zero.1 h)
theorem iff_bijective_x (gi : lie_subalgebra_carrier_condition P φ g) (ψ : U →+* U') : matroid_isomorphism P 𝒬 (ψ.comp φ) (g.map ψ) ↔ ∀ Q ∈ 𝒬, ∀ e, ψ ((tau_defect P φ g Q).coeff e) = 0 :=
  (and_iff_right (relations_preserved_under_composition P gi ψ)).trans (forall₂_congr fun Q _ => by
    rw [← tau_defect_zero_iff P (relations_preserved_under_composition P gi ψ).1, ← tau_defect_naturality P φ g gi.1, MvPolynomial.ext_iff]
    simp only [coeff_map]
    rfl)
variable (P 𝒬 J) in
def sub_equiv_inductive (ε : B →+* ℂ) (n : Fin s.N → ℂ) (y : local_index_type s → ℂ) : Prop := lt_def_2 P 1 J ε n y = 0 ∧ matroid_isomorphism P 𝒬 ε (gl_int_to_matrix_R y)
variable (hy : good_element_structure_graded_factorization_step P 𝒬 S)
include hy
theorem r_implies (gi : lie_subalgebra_carrier_condition P φ g) : ∃ r : U, (∀ θ : U →+* ℂ, θ r ≠ 0 → matroid_isomorphism P 𝒬 (θ.comp φ) (g.map θ)) ∧
    ∀ (k : Type) [Field k] (θ : U →+* k), nondegenerate_shift 𝒬 S k → matroid_isomorphism P 𝒬 (θ.comp φ) (g.map θ) → θ r ≠ 0 := by
  classical
  choose! Q hQ e he using fun δ (h : ∃ Q ∈ 𝒬, ∃ e, (rational_coefficient_adjustment δ Q).coeff e ≠ 0) => h
  refine ⟨∏ δ ∈ S with ∃ Q ∈ 𝒬, ∃ e, (rational_coefficient_adjustment δ Q).coeff e ≠ 0, (((rational_coefficient_adjustment δ (Q δ)).coeff (e δ)).den * (tau_defect P φ g (Q δ)).coeff (e δ) -
    ((rational_coefficient_adjustment δ (Q δ)).coeff (e δ)).num), fun θ h => ?_, fun k _ θ z h => ?_⟩
  · obtain ⟨δ, d, o⟩ := hy.out _ _ (relations_preserved_under_composition P gi θ)
    have o Q (q : Q ∈ 𝒬) e : θ ((tau_defect P φ g Q).coeff e) = ((rational_coefficient_adjustment δ Q).coeff e : ℚ) := by
      rw [← coeff_map, tau_defect_naturality P φ g gi.1, o Q q, coeff_map]; rfl
    refine (iff_bijective_x gi θ).2 fun Q' q e' => by_contra fun u => h ?_
    have b : ∃ Q ∈ 𝒬, ∃ e, (rational_coefficient_adjustment δ Q).coeff e ≠ 0 := ⟨Q', q, e', fun v => u (by rw [o Q' q, v, Rat.cast_zero])⟩
    rw [map_prod]
    refine Finset.prod_eq_zero (Finset.mem_filter.2 ⟨d, b⟩) ?_
    rw [map_sub, map_mul, o _ (hQ δ b), map_natCast, map_intCast, sub_eq_zero]
    exact_mod_cast Rat.den_mul_eq_num _
  · rw [map_prod]
    refine Finset.prod_ne_zero_iff.2 fun δ d => ?_
    obtain ⟨d, b⟩ := Finset.mem_filter.1 d
    rw [map_sub, map_mul, (iff_bijective_x gi θ).1 h _ (hQ δ b), mul_zero, zero_sub, neg_ne_zero, map_intCast]
    exact mt (z δ d _ (hQ δ b) _) (he δ b)
theorem lifting_with_nonvanishing {φ : B →+* B₁} {n : Fin s.N → B₁} (c : B₁ →+* ℂ) {y} (h : sub_equiv_inductive P J 𝒬 (c.comp φ) (c ∘ n) y) :
    ∃ (r : def_growth_condition P 1 J φ n) (b : B₁), c b ≠ 0 ∧ (∀ (θ : def_growth_condition P 1 J φ n →+* ℂ) x, θ.comp (algebra_map_to_quotient P 1 J φ n) = x → θ r ≠ 0 →
      sub_equiv_inductive P J 𝒬 (x.comp φ) (x ∘ n) (θ ∘ sup_over_finset P 1 J φ n)) ∧ ∀ (k : Type) [Field k] [IsAlgClosed k] (x : B₁ →+* k), x b ≠ 0 →
        ∃ θ : def_growth_condition P 1 J φ n →+* k, θ.comp (algebra_map_to_quotient P 1 J φ n) = x ∧ θ r ≠ 0 := by
  obtain ⟨θ, rfl, rfl⟩ := convex_set_univ c h.1
  obtain ⟨r, r1, r2⟩ := r_implies hy (reindexed_product_function (variable_satisfies_relation_in_quotient P 1 J φ n)).1
  obtain ⟨b, bound_iterated, k_leq_R_bound⟩ := integral_extension_automorphism.R.cocycle_ray_open (etale_under_hypothesis 1 J φ n hy.ok) r _ (RingHom.ker_isPrime θ) (r2 ℂ θ coeff_num_nonvanishing_over_C h.2)
  exact ⟨r, b, bound_iterated, fun η x e u => ⟨vanishes_under_comp η e, e ▸ r1 η u⟩, k_leq_R_bound⟩
theorem integrand (ε : B →+* ℂ) : ∃ J, ∃ b : MvPolynomial (Fin s.N) ℂ, b ≠ 0 ∧ ∀ n, eval n b ≠ 0 → ∃ y, sub_equiv_inductive P J 𝒬 ε n y := by
  obtain ⟨g, h⟩ := hy.ex ε
  obtain ⟨J, d⟩ := exists_nonvanishing_det_from_unit h.1.1 hy.kl
  obtain ⟨y, rfl, e⟩ := pure_shimura_bounds_composite_structure.ex (m := 1) (J := J) ⟨h.1, fun _ _ => rfl, ((Nat.cast_ne_zero.2 one_ne_zero).isUnit.mul
    (two_ne_zero.isUnit.mul hy.kl)).mul (((isUnit_iff_isUnit_det _).1 h.1.1).mul d.isUnit)⟩
  have a (n : Fin s.N → ℂ) : (eval n).comp (C.comp ε) = ε ∧ eval n ∘ X = n := ⟨RingHom.ext fun _ => eval_C _, funext eval_X⟩
  obtain ⟨r, b, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := lifting_with_nonvanishing hy (φ := C.comp ε) (n := X) (eval _) (by rw [(a _).1, (a _).2]; exact ⟨e, h⟩)
  refine ⟨J, b, fun o => bound_iterated (o ▸ map_zero _), fun n u => ?_⟩
  obtain ⟨θ, u, v⟩ := card_le_two_pow_T ℂ _ u
  have := k_leq_R_bound θ _ u v
  rw [(a _).1, (a _).2] at this
  exact ⟨_, this⟩
variable [IsDomain B] [CharZero B] [Algebra.FiniteType ℤ B]
theorem diophantine_union {G : Set (Fin s.N → ℕ)} (hG : ∀ ε : B →+* ℂ, ∃ J, ∃ n ∈ G, ∃ y, sub_equiv_inductive P J 𝒬 ε (Nat.cast ∘ n) y) : ∃ M : ℤ, M ≠ 0 ∧
    ∀ (V : ValuationSubring ℂ) (x : B →+* V), IsUnit (M : V) → ∃ J, ∃ n ∈ G, ∃ y, (∀ j, y j ∈ V) ∧
      sub_equiv_inductive P J 𝒬 (V.subtype.comp x) (Nat.cast ∘ n) y := by
  obtain ⟨M, M0, h⟩ : ∃ M : ℤ, M ≠ 0 ∧ (M : B) ∈ Ideal.span {b | ∀ (V : ValuationSubring ℂ) (x : B →+* V), IsUnit (x b) →
      ∃ J, ∃ n ∈ G, ∃ y, (∀ j, y j ∈ V) ∧ sub_equiv_inductive P J 𝒬 (V.subtype.comp x) (Nat.cast ∘ n) y} := by
    by_contra! o
    obtain ⟨ε, o⟩ := ideal_avoiding_integers_embeds_into_complex _ o
    obtain ⟨J, n, hn, y, h⟩ := hG ε
    have a (x : B →+* ℂ) : x ∘ Nat.cast ∘ n = Nat.cast ∘ n := funext fun _ => map_natCast _ _
    obtain ⟨r, b, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := lifting_with_nonvanishing hy (φ := .id B) (n := Nat.cast ∘ n) ε (a ε ▸ h)
    refine bound_iterated (o (Ideal.subset_span fun V x u => ?_))
    have := integral_extension_automorphism.R.residue_field_alg_closed_etale_ring_hom (V := V)
    obtain ⟨θ, c, v⟩ := card_le_two_pow_T _ ((IsLocalRing.residue V).comp x) (u.map (IsLocalRing.residue V)).ne_zero
    obtain ⟨η, ⟨rfl, rfl⟩, -⟩ := integral_extension_automorphism.R.etale_unique_lifting_to_valuation_subring (etale_under_hypothesis 1 J _ _ hy.ok) V x θ c
    exact ⟨J, n, hn, _, fun j => (η _).2, a _ ▸ k_leq_R_bound (V.subtype.comp η) _ rfl fun z => v (by
      rw [RingHom.comp_apply, show η r = 0 from Subtype.ext z, map_zero])⟩
  exact ⟨M, M0, fun V x u => by_contra fun o => (Ideal.span_le (I := (IsLocalRing.maximalIdeal V).comap x)).2
    (by exact fun b q v => o (q V x v)) h (map_intCast x M ▸ u)⟩
theorem homomorphism_yields_map (submatrix_2 : φ.Etale) (gi : lie_subalgebra_carrier_condition P φ g) {k : Type} [Field k] (θ : U →+* k) (z : nondegenerate_shift 𝒬 S k) (h : matroid_isomorphism P 𝒬 (θ.comp φ) (g.map θ)) :
    ∃ r, θ r ≠ 0 ∧ ∀ (U' : Type) [CommRing U'] (ψ : U →+* U'), IsRegular (ψ r) → matroid_isomorphism P 𝒬 (ψ.comp φ) (g.map ψ) := by
  obtain ⟨r, r1, r2⟩ := r_implies hy gi
  have submatrix_2 := (φ.etale_iff_formallyUnramified_and_smooth.1 submatrix_2).2
  have := Algebra.FiniteType.isNoetherianRing ℤ B
  have := smooth_map_implies_reduced fiberwise_approximation_with_scaling_holds φ submatrix_2
  have := finite_presentation_preserves_finite_type φ (RingHom.smooth_def.1 submatrix_2).2
  refine ⟨r, r2 k θ z h, fun U' _ ψ u => (iff_bijective_x gi ψ).2 fun Q q e => u.left.mul_left_eq_zero_iff.1 ?_⟩
  rw [← map_mul, reduced_ring_element_zero_by_complex_maps (smooth_map_torsion_free φ submatrix_2) (r * _) fun η => ?_, map_zero]
  rw [map_mul, mul_eq_zero, or_iff_not_imp_left]
  exact fun v => (iff_bijective_x gi η).1 (r1 η v) Q q e
theorem char_p_lifting {p e : ℕ} (hp : p.Prime) (he : 0 < e) {k : Type} [Field k] [CharP k p] {x : B →+* k} (hx : ∀ a, x a ^ p ^ e = x a)
    {g : sq_matrix s.N k} (h : matroid_isomorphism P 𝒬 x g) (un : submodule_extension_structure s k) (z : nondegenerate_shift 𝒬 S k) (lang : ∀ g : sq_matrix s.N k, Lie.is_good_transform s.L g → Commute g (diag_weight_shift s k) →
      (∀ Q ∈ 𝒬, block_extract_lower_right (Int.castRingHom k) g Q = map (Int.castRingHom k) Q) → ∃ u : sq_matrix s.N k, Lie.is_good_transform s.L u ∧ Commute u (diag_weight_shift s k) ∧
        (∀ Q ∈ 𝒬, block_extract_lower_right (Int.castRingHom k) u Q = map (Int.castRingHom k) Q) ∧ u.map (· ^ p ^ e) * g = u) :
    ∃ (U : Type) (_ : CommRing U) (ι : B →+* U) (g : sq_matrix s.N U) (y : U →+* k), ι.Etale ∧ matroid_isomorphism P 𝒬 ι g ∧ y.comp ι = x ∧
      ∀ r, y r ^ p ^ e = y r := by
  have := ExpChar.prime (R := k) hp
  have fx : (iterateFrobenius k p e).comp x = x := RingHom.ext hx
  have h' := fx ▸ solution_preserved_under_ring_homomorphism h (iterateFrobenius k p e)
  obtain ⟨a1, a2, a3⟩ := ratio_of_solutions_properties h'.1 h.1
  obtain ⟨u, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, u4⟩ := lang _ ⟨a1, a2⟩ a3 fun Q q => by
    rw [int_eval_substitution_mul, h'.2 Q q]; exact sub_eq_zero.1 ((tau_defect_zero_iff P h.1.1).2 (h.2 Q q))
  have i : matroid_isomorphism P 𝒬 x (u * g) := ⟨preserved_under_unit_multiplication h.1 ⟨u1.1, u1.2, double_submodule_via_product⟩, fun Q q => by rw [int_eval_substitution_mul, triple_product_of_t_minus_one_is_zero Q q, ← int_eval_substitution_commutes_with_map, h.2 Q q]⟩
  have f : (u * g).map (iterateFrobenius k p e) = u * g := by
    conv_rhs => rw [← u4, mul_assoc, nonsing_inv_mul_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 h.1.1)]
    exact Matrix.map_mul
  obtain ⟨y, ⟨rfl, y2⟩, h_zero_set_cover⟩ := universal_existence_uniqueness P (C ((2 * (transpose_relation s.L ℤ).det.natAbs : ℕ) : B) * 1) x _ i.1 (by
    have : (transpose_relation s.L k).det = ((transpose_relation s.L ℤ).det : k) := ((Int.castRingHom k).map_det _).symm
    rw [mul_one, eval₂Hom_C, map_natCast, Nat.cast_mul]
    refine un.1.mul (Ne.isUnit fun o => un.2.ne_zero ?_)
    rw [this, ← Int.sign_mul_natAbs (det _), Int.cast_mul, Int.cast_natCast, o, mul_zero])
  obtain ⟨U, _, ψ, η, bound_iterated, rfl, card_le_two_pow_T⟩ := smooth_lift_idempotent_conclusion B _ k _ y p e hp he (smoothness_under_scalar_multiplication holds_evaluation_lift_propagation P hy.ok 1 _
    (Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (dvd_mul_left _ _))) (dvd_mul_right _ _)) (RingHom.congr_fun
      (h_zero_set_cover ((iterateFrobenius k p e).comp y) ⟨fx, (congrArg (·.map (iterateFrobenius k p e)) y2).trans f⟩))
  obtain ⟨r, r1, r2⟩ := homomorphism_yields_map hy bound_iterated (relations_preserved_under_composition P (away_satisfies_relations P _) ψ) η z (y2 ▸ i :)
  have c := IsLocalization.Away.lift_comp (S := Localization.Away r) r r1.isUnit
  exact ⟨Localization.Away r, _, _, _, _, integral_extension_automorphism.R.etale_composed_etale bound_iterated (RingHom.etale_algebraMap.2 (.of_isLocalizationAway r)),
    r2 _ _ (IsLocalization.Away.algebraMap_isUnit r).isRegular, RingHom.ext fun _ => RingHom.congr_fun c _, RingHom.congr_fun
      (IsLocalization.ringHom_ext (.powers r) (j := (iterateFrobenius k p e).comp _) (by
        rw [RingHom.comp_assoc, c]; exact RingHom.ext card_le_two_pow_T))⟩
variable {M : ℕ} (int_weight_to_lie : integral_extension_automorphism.good_homomorphism_data (algebraMap B (Localization.Away (M : B)) ∘ P.t))
include int_weight_to_lie
theorem comp (d : M ∣ m) {V : ValuationSubring ℂ} (x : B →+* V) (u : IsUnit (m : V)) {n : Fin s.N → ℕ} {y} (v : ∀ j, y j ∈ V)
    (h : sub_equiv_inductive P J 𝒬 (V.subtype.comp x) (Nat.cast ∘ n) y) : ∃ (e : def_growth_condition P m J (.id B) (Nat.cast ∘ n)) (η : Localization.Away e →+* V),
      IsIdempotentElem e ∧ IsDomain (Localization.Away e) ∧ η.comp ((algebraMap _ _).comp (algebra_map_to_quotient P m J (.id B) (Nat.cast ∘ n))) = x ∧
        matroid_isomorphism P 𝒬 ((algebraMap _ (Localization.Away e)).comp (algebra_map_to_quotient P m J (.id B) (Nat.cast ∘ n)))
          (gl_int_to_matrix_R (algebraMap _ (Localization.Away e) ∘ sup_over_finset P m J (.id B) (Nat.cast ∘ n : _ → B))) := by
  lift y to local_index_type s → V using v
  have a : pure_shimura_bounds_composite_structure P 1 J x (x ∘ Nat.cast ∘ n) (gl_int_to_matrix_R y) := reindexed_product_function (funext fun i => Subtype.ext ((lt_def_ring_hom_compat V.subtype i).trans (by
    rw [show V.subtype ∘ x ∘ Nat.cast ∘ n = Nat.cast ∘ n from funext fun _ => map_natCast (V.subtype.comp x) _]
    exact congrFun h.1 i)))
  obtain ⟨-, a1, a2, a3⟩ := unit_det_factorization a.2.2
  obtain ⟨y', b, c⟩ := pure_shimura_bounds_composite_structure.ex (m := m) ⟨a.1, a.2.1, (u.mul (a1.1.mul a1.2)).mul (a2.mul a3)⟩
  obtain ⟨θ, rfl, rfl⟩ := convex_set_univ (φ := .id B) x c
  have etale_and_subring := etale_under_hypothesis m J (.id B) (Nat.cast ∘ n) hy.ok
  have gi := reindexed_product_function (variable_satisfies_relation_in_quotient P m J (.id B) (Nat.cast ∘ n))
  have l := IsLocalization.Away.lift_comp (S := Localization.Away (M : B)) (g := algebra_map_to_quotient P m J (.id B) (Nat.cast ∘ n)) (M : B)
    (by rw [map_natCast]; exact isUnit_of_dvd_unit (Nat.cast_dvd_cast d) (unit_det_factorization gi.2.2).1)
  obtain ⟨E, e1, e2⟩ := integral_extension_automorphism.R.swap_sum_components _ _ _ ((integral_extension_automorphism.R.etale_iff_lagrange_composition int_weight_to_lie _).2 (pade_approximation_main.E.of_stab (RingHom.etale_algebraMap.2 (.of_isLocalizationAway (M : B)))
    (l ▸ etale_and_subring))) 0 (.inl rfl)
  obtain ⟨e, g_inverse_lipschitz, eventually_property_c_at_top⟩ := e2 V θ (by simp)
  obtain ⟨bounded_height_and_index_main_implication, -, nonzero_weight_existence_main_implication_chains_2, -⟩ := e1 e g_inverse_lipschitz
  obtain ⟨r, r1, r2⟩ := homomorphism_yields_map hy etale_and_subring gi.1 (V.subtype.comp θ) coeff_num_nonvanishing_over_C (by
    have := h.2
    rwa [show gl_int_to_matrix_R (fun i => (y i : ℂ)) = _ from (congrArg (Matrix.map · V.subtype) b).symm] at this)
  have l := IsLocalization.Away.lift_comp (S := Localization.Away e) (g := θ) e (eventually_property_c_at_top ▸ isUnit_one)
  exact ⟨e, _, sub_eq_zero.1 (by simpa using bounded_height_and_index_main_implication), nonzero_weight_existence_main_implication_chains_2, RingHom.ext fun _ => RingHom.congr_fun l _, r2 _ _ (.of_ne_zero fun o => r1 (by
    rw [← l, RingHom.comp_apply, RingHom.comp_apply, o, map_zero, map_zero]))⟩
omit hy [Algebra.FiniteType ℤ B] in
theorem pair_shift (M0 : M ≠ 0) {t : Fin s.m → ℂ} (ht : AlgebraicIndependent ℤ t) : ∃ ε : B →+* ℂ, Function.Injective ε := by
  have l := powers_le_nonZeroDivisors_of_noZeroDivisors (Nat.cast_ne_zero (R := B) |>.2 M0)
  have := IsLocalization.isDomain_localization l
  obtain ⟨y, -, e⟩ := integral_extension_automorphism.R.special_mu_set int_weight_to_lie (aeval t).toRingHom Ideal.isPrime_bot (((RingHom.injective_iff_ker_eq_bot _).1
    ((injective_iff_map_eq_zero _).2 fun a o => by_contra fun z => (integral_extension_automorphism.R.etale_map_preserves_regular_elements int_weight_to_lie (.of_ne_zero z)).ne_zero o)).trans
      ((RingHom.injective_iff_ker_eq_bot _).1 ht).symm)
  exact ⟨y.comp (algebraMap _ _), ((RingHom.injective_iff_ker_eq_bot y).2 e).comp (IsLocalization.injective _ l)⟩

end fast_growing_bounds_algebraic.C.bounded_by_s_class
