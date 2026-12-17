module
public import Proofs.bounded_height_transfer

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.auxiliary_vanishing_and_main_results
open MvPolynomial Matrix bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst extension_field_existence)
open bounded_height_framework.V.height_bound_framework_2 (is_closed_under_inverse)

namespace filtration_transfer_main

def det_ratio_def {ι R F : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Field F] [Algebra R F] (T : Finset ι)
    (ρ : ι → MvPolynomial ι R) (x : ι → F) : Matrix {l // l ∉ T} {l // l ∉ T} F :=
  Matrix.of fun i j => aeval x (pderiv (j : ι) (ρ i))

theorem sum_outside_finite_set {ι K : Type} [Fintype ι] [DecidableEq ι] [CommRing K] (T : Finset ι) (v a : ι → K)
    (boolean_component_weight : ∀ l ∈ T, v l = 0) : ∑ l, v l * a l = ∑ l : {l // l ∉ T}, v l * a l := by
  rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T), Finset.sum_eq_zero (fun l _ => by rw [boolean_component_weight l l.2, zero_mul]),
    zero_add]

theorem jacobian_nondegeneracy_iff {ι R F : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Field F] [Algebra R F] (T : Finset ι)
    (ρ : ι → MvPolynomial ι R) (x : ι → F) :
    jacobian_nondegeneracy_algebraic_independence_bounding T ρ x ↔ (∀ i ∉ T, aeval x (ρ i) = 0) ∧ (det_ratio_def T ρ x).det ≠ 0 := by
  have key : ∀ v : ι → F, (∀ l ∈ T, v l = 0) → ∀ i : {l // l ∉ T},
      ∑ l, v l * aeval x (pderiv l (ρ i)) = (det_ratio_def T ρ x *ᵥ fun l => v l) i := by
    intro v boolean_component_weight i
    rw [sum_outside_finite_set T v _ boolean_component_weight]
    simp only [det_ratio_def, Matrix.mulVec, dotProduct, Matrix.of_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  refine and_congr_right fun _ => ⟨fun h differentiability_of_matrix_determinant => ?_, fun differentiability_of_matrix_determinant v boolean_component_weight hrows => ?_⟩
  · obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr differentiability_of_matrix_determinant
    set v : ι → F := fun l => if hl : l ∈ T then 0 else w ⟨l, hl⟩
    have h_intro_88 : ∀ l ∈ T, v l = 0 := fun l hl => by simp [v, hl]
    have hvw : (fun l : {l // l ∉ T} => v l) = w := funext fun l => by simp [v, l.2]
    have boolean_component_weight : v = 0 := h v h_intro_88 fun i hi => by rw [key v h_intro_88 ⟨i, hi⟩, hvw, hw]; rfl
    exact hw0 (funext fun j => by simpa [v, j.2] using congrFun boolean_component_weight j)
  · have hw : (det_ratio_def T ρ x *ᵥ fun l => v l) = 0 := funext fun i => by rw [← key v boolean_component_weight i]; exact hrows i i.2
    have hw0 : (fun l : {l // l ∉ T} => v l) = 0 := by
      by_contra kernel_nonzero
      exact differentiability_of_matrix_determinant (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, kernel_nonzero, hw⟩)
    funext l
    by_cases hl : l ∈ T
    · exact boolean_component_weight l hl
    · exact congrFun hw0 ⟨l, hl⟩

theorem subst_aeval_commute_kappa_nonzero_coefficient_bounds {π ι K : Type} [CommRing K] (p : π → K) (x : ι → K) (f : MvPolynomial (π ⊕ ι) ℤ) :
    aeval x (subst p f) = aeval (Sum.elim p x) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add f g hf hg => simp only [subst, map_add] at hf hg ⊢; rw [hf, hg]
  | mul_X f k hf => simp only [subst, map_mul] at hf ⊢; rw [hf]; cases k <;> simp

theorem subst_map_algebra_map_commute {π ι F K : Type} [CommRing F] [CommRing K] [Algebra F K] (c : π → F)
    (f : MvPolynomial (π ⊕ ι) ℤ) : subst (algebraMap F K ∘ c) f = map (algebraMap F K) (subst c f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add f g hf hg => simp only [subst, map_add] at hf hg ⊢; rw [hf, hg]
  | mul_X f k hf => simp only [subst, map_mul] at hf ⊢; rw [hf]; cases k <;> simp

theorem valuation_val_aeval {F K ι : Type} [Field F] [Field K] [Algebra F K] (z : valuation_data_diophantine_approximation_framework_2 K F) (x : ι → F) (x' : ι → K)
    (hc : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f)
    (hx' : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) (P : MvPolynomial ι F) :
    aeval x' P ∈ z.A ∧ z.val (aeval x' P) = aeval x P := by
  have complex_sign_to_zmod2 : ∀ a : z.A, z.val a = z.φ a := fun a => by simp [valuation_data_diophantine_approximation_framework_2.val]
  let ev : MvPolynomial ι F →+* z.A :=
    eval₂Hom ((algebraMap F K).codRestrict z.A fun f => (hc f).1) fun l => ⟨x' l, (hx' l).1⟩
  have h1 : z.A.subtype.comp ev = (aeval x').toRingHom := by
    apply MvPolynomial.ringHom_ext <;> intro <;> simp [ev]
  have h2 : z.φ.comp ev = (aeval x).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro f
      rw [RingHom.comp_apply, ← complex_sign_to_zmod2]
      simpa [ev] using (hc f).2
    · intro l
      rw [RingHom.comp_apply, ← complex_sign_to_zmod2]
      simpa [ev] using (hx' l).2
  have e1 : (ev P : K) = aeval x' P := DFunLike.congr_fun h1 P
  have e2 : z.φ (ev P) = aeval x P := DFunLike.congr_fun h2 P
  rw [← e1, complex_sign_to_zmod2, e2]
  exact ⟨(ev P).2, rfl⟩

def trivial_integral_extension (F : Type) [Field F] : valuation_data_diophantine_approximation_framework_2 F F := ⟨⊤, (⊤ : Subring F).subtype⟩

theorem trivial_integral_extension_val_id {F : Type} [Field F] (f : F) : (trivial_integral_extension F).val f = f := by
  unfold valuation_data_diophantine_approximation_framework_2.val
  split_ifs with h
  · rfl
  · exact (h (Subring.mem_top f)).elim

theorem trivial_integral_extension_subfield_closure_top (F : Type) [Field F] : Subfield.closure ((trivial_integral_extension F).A : Set F) = ⊤ := by
  simp [trivial_integral_extension]

theorem jacobian_nondegeneracy_lift {F K γ ι : Type} [Fintype ι] [DecidableEq ι] [Field F] [Field K] [Algebra F K] (z : valuation_data_diophantine_approximation_framework_2 K F)
    {T : Finset ι} (c : γ → F) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → F) (x' : ι → K)
    (hc : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f)
    (hx' : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l)
    (house_zero_eq_zero_house_function_and_theta_polynomials : ∀ i ∉ T, aeval (Sum.elim (algebraMap F K ∘ c) x') (ρ i) = 0)
    (hx : jacobian_nondegeneracy_algebraic_independence_bounding T (fun i => subst c (ρ i)) x) :
    jacobian_nondegeneracy_algebraic_independence_bounding T (fun i => subst (algebraMap F K ∘ c) (ρ i)) x' := by
  rw [jacobian_nondegeneracy_iff] at hx ⊢
  refine ⟨fun i hi => by rw [subst_aeval_commute_kappa_nonzero_coefficient_bounds]; exact house_zero_eq_zero_house_function_and_theta_polynomials i hi, fun h => hx.2 ?_⟩
  let Q : Matrix {l // l ∉ T} {l // l ∉ T} (MvPolynomial ι F) :=
    Matrix.of fun i j => pderiv (j : ι) (subst c (ρ i))
  have hJ' : det_ratio_def T (fun i => subst (algebraMap F K ∘ c) (ρ i)) x' = (aeval x').mapMatrix Q := by
    ext i j
    simp [det_ratio_def, Q, subst_map_algebra_map_commute, pderiv_map, aeval_map_algebraMap]
  have left_kernel_of_one_minus_eps : det_ratio_def T (fun i => subst c (ρ i)) x = (aeval x).mapMatrix Q := by
    ext i j
    simp [det_ratio_def, Q]
  rw [hJ', ← AlgHom.map_det] at h
  rw [left_kernel_of_one_minus_eps, ← AlgHom.map_det, ← (valuation_val_aeval z x x' hc hx' Q.det).2, h]
  simp only [valuation_data_diophantine_approximation_framework_2.val, zero_mem, dite_true]
  exact z.φ.map_zero

end filtration_transfer_main

theorem algebraic_independence_extension_theorem : algebraic_independence_extension_auxiliary_vanishing_and_main_results_2 := by
  intro hlift F γ ι s _ _ _ c e ρ x hx
  classical
  have hcomp : (filtration_transfer_main.trivial_integral_extension F).val ∘ c = c := funext fun k => filtration_transfer_main.trivial_integral_extension_val_id (c k)
  obtain ⟨K, error_bound_coefficient, h_remainder_2, x', z, hloc, hconst, hypothesis_name, house_zero_eq_zero_house_function_and_theta_polynomials, hind, -⟩ :=
    hlift F F γ ι (filtration_transfer_main.trivial_integral_extension F) c (Finset.univ.map e) ρ x (fun _ => Subring.mem_top _)
      (filtration_transfer_main.trivial_integral_extension_subfield_closure_top F) (by rwa [hcomp])
  have hconst' : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f := fun f => by
    simpa [filtration_transfer_main.trivial_integral_extension_val_id] using hconst f (Subring.mem_top _)
  have h_jacobian_val_bounds := filtration_transfer_main.jacobian_nondegeneracy_lift z c ρ x x' hconst' hypothesis_name house_zero_eq_zero_house_function_and_theta_polynomials hx
  let g : Fin s → Finset.univ.map e := fun k => ⟨e k, Finset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩⟩
  have aeval_injective := hind.comp g fun a b hab => e.injective (congrArg Subtype.val hab)
  have h_sum_elim_eq : (fun t : Finset.univ.map e => x' t) ∘ g = x' ∘ e := rfl
  rw [h_sum_elim_eq] at aeval_injective
  exact ⟨K, error_bound_coefficient, h_remainder_2, x', z, hloc, hconst', hypothesis_name, h_jacobian_val_bounds, aeval_injective⟩

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.auxiliary_vanishing_and_main_results
