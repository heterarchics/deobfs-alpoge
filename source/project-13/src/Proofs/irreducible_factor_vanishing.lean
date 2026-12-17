import Proofs.resultant_divisibility_bezout
import Proofs.hilbert_17_height_bound

section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.auxiliary_vanishing_and_main_results
open MvPolynomial

namespace irreducible_factor_evaluation

theorem irreducible_root_degree_bound {R K : Type} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [Field K]
    (f : R →+* K) (hf : Function.Injective f) {ϑ : K} {p b : Polynomial R} (hp : Irreducible p)
    (hp0 : 0 < p.natDegree) (h_p_eval_zero : p.eval₂ f ϑ = 0) (hb : b ≠ 0) (b_evals_zero : b.eval₂ f ϑ = 0) :
    p.natDegree ≤ b.natDegree := by
  let : Algebra (FractionRing R) K := (IsFractionRing.lift hf).toAlgebra
  have hcomp : ∀ q : Polynomial R,
      Polynomial.aeval ϑ (q.map (algebraMap R (FractionRing R))) = q.eval₂ f ϑ := by
    intro q
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    congr 1
    ext r
    exact IsFractionRing.lift_algebraMap hf r
  have hinj : Function.Injective (algebraMap R (FractionRing R)) := IsFractionRing.injective _ _
  have hirr : Irreducible (p.map (algebraMap R (FractionRing R))) :=
    ((hp.isPrimitive hp0.ne').irreducible_iff_irreducible_map_fraction_map).1 hp
  have exists_orthogonal_nilpotent_element := minpoly.eq_of_irreducible hirr (by rw [hcomp]; exact h_p_eval_zero)
  have hb' : b.map (algebraMap R (FractionRing R)) ≠ 0 := by
    rwa [Ne, Polynomial.map_eq_zero_iff hinj]
  have hle := minpoly.degree_le_of_ne_zero (FractionRing R) ϑ hb' (by rw [hcomp]; exact b_evals_zero)
  have hlc : (p.map (algebraMap R (FractionRing R))).leadingCoeff⁻¹ ≠ 0 :=
    inv_ne_zero (Polynomial.leadingCoeff_ne_zero.2 hirr.ne_zero)
  rw [← exists_orthogonal_nilpotent_element, Polynomial.degree_mul_C hlc] at hle
  have := Polynomial.natDegree_le_natDegree hle
  rwa [Polynomial.natDegree_map_eq_of_injective hinj,
      Polynomial.natDegree_map_eq_of_injective hinj] at this

theorem exists_irreducible_factor_vanishing {A K : Type} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A]
    [Field K] (φ : A →+* K) {W : A} (hW : W ≠ 0) (hφ : φ W = 0) :
    ∃ V, Irreducible V ∧ V ∣ W ∧ φ V = 0 := by
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hW
  have hu' : φ (UniqueFactorizationMonoid.factors W).prod = 0 := by
    rw [← hu, map_mul] at hφ
    exact (mul_eq_zero.1 hφ).resolve_right (u.isUnit.map φ).ne_zero
  rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hu'
  obtain ⟨V, hV, hV0⟩ := hu'
  exact ⟨V, UniqueFactorizationMonoid.irreducible_of_factor V hV,
    UniqueFactorizationMonoid.dvd_of_mem_factors hV, hV0⟩

theorem optionEquivLeft_eval_compat {s : ℕ} {F K : Type} [Field F] [Field K] [Algebra F K] (ϑ : K)
    (t : Fin s → K)
    (V : MvPolynomial (Option (Fin s)) F) :
    (optionEquivLeft F (Fin s) V).eval₂ (aeval t).toRingHom ϑ =
        aeval (fun o : Option (Fin s) => o.elim ϑ t) V := by
  have key : (Polynomial.eval₂RingHom (aeval t).toRingHom ϑ).comp
      (optionEquivLeft F (Fin s)).toRingEquiv.toRingHom =
          (aeval (fun o : Option (Fin s) => o.elim ϑ t)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun o => ?_)
    · simp [optionEquivLeft_C]
    · cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact congrArg (fun g : MvPolynomial (Option (Fin s)) F →+* K => g V) key

end irreducible_factor_evaluation

open irreducible_factor_evaluation in
theorem alias_irreducible_root_degree_bound : irreducible_factor_evaluation := by
  intro s F K _ _ _ W ϑ t hW ht eval_nonzero
  set φ := aeval (R := F) (fun o : Option (Fin s) => o.elim ϑ t) with hφ
  obtain ⟨V₀, h_vanishing_2, map_dvd_map_2, v_bound⟩ := exists_irreducible_factor_vanishing φ.toRingHom hW eval_nonzero
  obtain ⟨α, hα⟩ := MvPolynomial.ne_zero_iff.1 h_vanishing_2.ne_zero
  set V := C (V₀.coeff α)⁻¹ * V₀ with h_eval
  have hunit : IsUnit (C (V₀.coeff α)⁻¹ : MvPolynomial (Option (Fin s)) F) :=
    (isUnit_iff_ne_zero.2 (inv_ne_zero hα)).map C
  have hirr : Irreducible V := (irreducible_isUnit_mul hunit).2 h_vanishing_2
  have h_phi_v_zero : φ V = 0 := by
    rw [h_eval, map_mul]
    exact mul_eq_zero_of_right _ v_bound
  have hinj : Function.Injective (aeval (R := F) t) := ht
  set p := optionEquivLeft F (Fin s) V with hp
  have hpdeg : p.natDegree = V.degreeOf none := natDegree_optionEquivLeft F V
  have h_p_eval_zero : p.eval₂ (aeval t).toRingHom ϑ = 0 := by rw [hp, optionEquivLeft_eval_compat]; exact h_phi_v_zero
  have h_irreducible_p : Irreducible p := (MulEquiv.irreducible_iff
      (optionEquivLeft F (Fin s)).toMulEquiv).2 hirr
  have hpos : 0 < V.degreeOf none := by
    rw [← hpdeg, Nat.pos_iff_ne_zero]
    intro h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.eval₂_C] at h_p_eval_zero
    have hc : p.coeff 0 = 0 := hinj (by simpa using h_p_eval_zero)
    have : p = 0 := by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero]
    exact h_irreducible_p.ne_zero this
  refine ⟨V, ?_, ⟨α, ?_⟩, h_phi_v_zero, hpos, fun b hb_mem b_evals_zero => ?_⟩
  · refine dvd_trans ⟨C (V₀.coeff α), ?_⟩ map_dvd_map_2
    rw [h_eval, mul_comm, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hα, map_one, one_mul]
  · rw [h_eval, coeff_C_mul, inv_mul_cancel₀ hα]
  · by_contra hb
    have := irreducible_root_degree_bound (aeval t).toRingHom hinj h_irreducible_p (hpdeg ▸ hpos) h_p_eval_zero hb b_evals_zero
    omega

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.auxiliary_vanishing_and_main_results

end

end

section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.auxiliary_vanishing_and_main_results
open MvPolynomial NumberField diophantine_approximation_height_bounds bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.graded_valuation_witt_vectors bounded_height_framework.V.integral_over_ideal
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst existence_of_specialized_valuation_extension)
open bounded_height_framework.V.height_bound_framework_2 (valuation_ring_closed_under_inverses)
open bounded_height_framework.height_bound_implications.Core (auxiliary_structure_system_frame)
open Fintype (card)

def algebraic_independence_extension_auxiliary_vanishing_and_main_results_3 : Prop := existence_of_specialized_valuation_extension →
    ∀ (F γ ι : Type) (s : ℕ) [Field F] [NumberField F] [Fintype ι]
  (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → F),
  independent_extension_on_complement (Finset.univ.map e) (fun i => subst c (ρ i)) x →
    ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (x' : ι → K) (z : valuation_data_diophantine_approximation_framework_2 K F), valuation_ring_closed_under_inverses z ∧
      (∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f) ∧
          (∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) ∧
      independent_extension_on_complement (Finset.univ.map e) (fun i => subst (algebraMap F K ∘ c) (ρ i)) x' ∧
          AlgebraicIndependent F (x' ∘ e)

def degree_bound_property_auxiliary_vanishing_and_main_results : Prop := ∀ (g s : ℕ) (F γ : Type) [Field F] [NumberField F] [Fintype γ]
    (c : γ → F)
  (q : MvPolynomial (γ ⊕ Fin s) ℤ) (t : Fin s → F), main_estimates_and_descent g q → subst c q ≠ 0 →
      aeval t (subst c q) = 0 →
    height_bound_exists_diophantine_approximation_framework_2 g ((g + 1) * (1 + ∑ k, ht (c k))) t

def parametric_polynomial_construction (G : ℕ → ℕ) : Prop := ∀ (g s : ℕ) (F K γ ι Ψ : Type) [Field F] [CharZero F]
    [Field K] [Algebra F K]
  [Fintype γ] [Fintype ι] [Fintype Ψ] (c : γ → F) (e : Fin s ↪ ι) (x : ι → K)
      (θ : MvPolynomial (γ ⊕ ι) ℤ)
  (W B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
  (num den : Ψ → MvPolynomial (γ ⊕ ι) ℤ), 0 < s → card γ + card ι + card Ψ ≤ g → main_estimates_and_descent g θ →
      bounded_univariate_poly_of_mv g W →
  bounded_univariate_poly_of_mv g B → (∀ l, bounded_univariate_poly_of_mv g (A l)) → W.Monic → AlgebraicIndependent F (x ∘ e) →
      (∀ l, x l ≠ 0) →
  (∀ f, main_estimates_and_descent g (num f) ∧ main_estimates_and_descent g (den f) ∧ eval_split_vars_hom (algebraMap F K ∘ c) x (num f) ≠ 0 ∧
    eval_split_vars_hom (algebraMap F K ∘ c) x (den f) ≠ 0) →
  poly_eval_via_split_hom (algebraMap F K ∘ c) (x ∘ e) (eval_split_vars_hom (algebraMap F K ∘ c) x θ) W = 0 →
  separable_polynomial_condition (algebraMap F K ∘ c) (x ∘ e) (eval_split_vars_hom (algebraMap F K ∘ c) x θ) W →
  poly_eval_via_split_hom (algebraMap F K ∘ c) (x ∘ e) (eval_split_vars_hom (algebraMap F K ∘ c) x θ) B ≠ 0 →
  (∀ l, poly_eval_via_split_hom (algebraMap F K ∘ c) (x ∘ e) (eval_split_vars_hom (algebraMap F K ∘ c) x θ) B * x l =
    poly_eval_via_split_hom (algebraMap F K ∘ c) (x ∘ e) (eval_split_vars_hom (algebraMap F K ∘ c) x θ) (A l)) →
    ∃ (Φ : Type) (_ : Fintype Φ) (𝓜 : auxiliary_structure_system_frame γ s Φ Unit) (v : Φ → K) (co : ι → Φ) (sym : Ψ → Φ),
      is_basis_x (G^[4] g) 𝓜 (kernel_eval_map c) ∧ 𝓜.W = W ∧
      unit_solution_condition 𝓜 (algebraMap F K ∘ c) (x ∘ e) (eval_split_vars_hom (algebraMap F K ∘ c) x θ) v ∧ v ∘ co = x ∧
      ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
          ideal_vanishes_at_point_diophantine_approximation_framework_2_3 (kernel_eval_map c) c'' →
        unit_solution_condition 𝓜 c'' T Θ v' → v' ∘ co ∘ e = T ∧
          (∀ f, IsUnit (eval_split_vars_hom c'' (v' ∘ co) (den f)) ∧
            v' (sym f) * eval_split_vars_hom c'' (v' ∘ co) (den f) = eval_split_vars_hom c'' (v' ∘ co) (num f)) ∧
          ∀ h, eval_split_vars_hom (algebraMap F K ∘ c) x h = 0 → eval_split_vars_hom c'' (v' ∘ co) h = 0

def parametrization_property_from_growth_auxiliary_vanishing_and_main_results_3 : Prop := specialization_preserves_relation → specialization_transfer_property_polynomial_eliminability → ∀ a G, dominates_tower a G →
    resultant_height_bounds_3 G → parametric_polynomial_construction G

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.auxiliary_vanishing_and_main_results

end

end

section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.auxiliary_vanishing_and_main_results
open MvPolynomial Matrix bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst existence_of_specialized_valuation_extension)
open bounded_height_framework.V.height_bound_framework_2 (valuation_ring_closed_under_inverses)

namespace jacobian_valuation_substitution

def jacobian_matrix_outside_set {ι R F : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Field F] [Algebra R F]
    (T : Finset ι)
    (ρ : ι → MvPolynomial ι R) (x : ι → F) : Matrix {l // l ∉ T} {l // l ∉ T} F :=
  Matrix.of fun i j => aeval x (pderiv (j : ι) (ρ i))

theorem sum_outside_finite_set {ι K : Type} [Fintype ι] [DecidableEq ι] [CommRing K] (T : Finset ι)
    (v a : ι → K)
    (boolean_component_weight : ∀ l ∈ T, v l = 0) : ∑ l, v l * a l = ∑ l : {l // l ∉ T}, v l * a l := by
  rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T),
      Finset.sum_eq_zero (fun l _ => by rw [boolean_component_weight l l.2, zero_mul]),
    zero_add]

theorem jacobian_nonsingular_iff_vanishing {ι R F : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Field F] [Algebra R F]
    (T : Finset ι)
    (ρ : ι → MvPolynomial ι R) (x : ι → F) :
    independent_extension_on_complement T ρ x ↔ (∀ i ∉ T, aeval x (ρ i) = 0) ∧ (jacobian_matrix_outside_set T ρ x).det ≠ 0 := by
  have key : ∀ v : ι → F, (∀ l ∈ T, v l = 0) → ∀ i : {l // l ∉ T},
      ∑ l, v l * aeval x (pderiv l (ρ i)) = (jacobian_matrix_outside_set T ρ x *ᵥ fun l => v l) i := by
    intro v boolean_component_weight i
    rw [sum_outside_finite_set T v _ boolean_component_weight]
    simp only [jacobian_matrix_outside_set, Matrix.mulVec, dotProduct, Matrix.of_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  refine and_congr_right fun _ => ⟨fun h det_bound_divisibility => ?_, fun det_bound_divisibility v boolean_component_weight hrows => ?_⟩
  · obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr det_bound_divisibility
    set v : ι → F := fun l => if hl : l ∈ T then 0 else w ⟨l, hl⟩
    have h_intro_36 : ∀ l ∈ T, v l = 0 := fun l hl => by simp [v, hl]
    have hvw : (fun l : {l // l ∉ T} => v l) = w := funext fun l => by simp [v, l.2]
    have boolean_component_weight : v = 0 := h v h_intro_36 fun i hi => by rw [key v h_intro_36 ⟨i, hi⟩, hvw, hw]; rfl
    exact hw0 (funext fun j => by simpa [v, j.2] using congrFun boolean_component_weight j)
  · have hw : (jacobian_matrix_outside_set T ρ x *ᵥ fun l => v l) = 0 := funext fun i => by
      rw [← key v boolean_component_weight i]; exact hrows i i.2
    have hw0 : (fun l : {l // l ∉ T} => v l) = 0 := by
      by_contra kernel_nonzero
      exact det_bound_divisibility (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, kernel_nonzero, hw⟩)
    funext l
    by_cases hl : l ∈ T
    · exact boolean_component_weight l hl
    · exact congrFun hw0 ⟨l, hl⟩

theorem aeval_subst_composition {π ι K : Type} [CommRing K] (p : π → K) (x : ι → K)
    (f : MvPolynomial (π ⊕ ι) ℤ) :
    aeval x (subst p f) = aeval (Sum.elim p x) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add f g hf hg => simp only [subst, map_add] at hf hg ⊢; rw [hf, hg]
  | mul_X f k hf => simp only [subst, map_mul] at hf ⊢; rw [hf]; cases k <;> simp

theorem subst_map_commute {π ι F K : Type} [CommRing F] [CommRing K] [Algebra F K] (c : π → F)
    (f : MvPolynomial (π ⊕ ι) ℤ) : subst (algebraMap F K ∘ c) f =
        map (algebraMap F K) (subst c f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add f g hf hg => simp only [subst, map_add] at hf hg ⊢; rw [hf, hg]
  | mul_X f k hf => simp only [subst, map_mul] at hf ⊢; rw [hf]; cases k <;> simp

theorem aeval_val_commute_trivial_integral_extension_jacobian {F K ι : Type} [Field F] [Field K] [Algebra F K] (z : valuation_data_diophantine_approximation_framework_2 K F) (x : ι → F)
    (x' : ι → K)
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

theorem jacobian_transfer_across_valuation {F K γ ι : Type} [Fintype ι] [DecidableEq ι] [Field F] [Field K] [Algebra F K]
    (z : valuation_data_diophantine_approximation_framework_2 K F)
    {T : Finset ι} (c : γ → F) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → F) (x' : ι → K)
    (hc : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f)
    (hx' : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l)
    (house_zero_eq_zero_house_function_and_theta_polynomials : ∀ i ∉ T, aeval (Sum.elim (algebraMap F K ∘ c) x') (ρ i) = 0)
    (hx : independent_extension_on_complement T (fun i => subst c (ρ i)) x) :
    independent_extension_on_complement T (fun i => subst (algebraMap F K ∘ c) (ρ i)) x' := by
  rw [jacobian_nonsingular_iff_vanishing] at hx ⊢
  refine ⟨fun i hi => by rw [aeval_subst_composition]; exact house_zero_eq_zero_house_function_and_theta_polynomials i hi, fun h => hx.2 ?_⟩
  let Q : Matrix {l // l ∉ T} {l // l ∉ T} (MvPolynomial ι F) :=
    Matrix.of fun i j => pderiv (j : ι) (subst c (ρ i))
  have hJ' : jacobian_matrix_outside_set T (fun i => subst (algebraMap F K ∘ c) (ρ i)) x' =
      (aeval x').mapMatrix Q := by
    ext i j
    simp [jacobian_matrix_outside_set, Q, subst_map_commute, pderiv_map, aeval_map_algebraMap]
  have left_kernel_of_one_minus_eps : jacobian_matrix_outside_set T (fun i => subst c (ρ i)) x = (aeval x).mapMatrix Q := by
    ext i j
    simp [jacobian_matrix_outside_set, Q]
  rw [hJ', ← AlgHom.map_det] at h
  rw [left_kernel_of_one_minus_eps, ← AlgHom.map_det, ← (aeval_val_commute_trivial_integral_extension_jacobian z x x' hc hx' Q.det).2, h]
  simp only [valuation_data_diophantine_approximation_framework_2.val, zero_mem, dite_true]
  exact z.φ.map_zero

end jacobian_valuation_substitution

theorem algebraic_independence_extension_main : algebraic_independence_extension_auxiliary_vanishing_and_main_results_3 := by
  intro hlift F γ ι s _ _ _ c e ρ x hx
  classical
  have hcomp : (jacobian_valuation_substitution.trivial_integral_extension F).val ∘ c = c :=
      funext fun k => jacobian_valuation_substitution.trivial_integral_extension_val_id (c k)
  obtain ⟨K, error_bound_coefficient, h_remainder, x', z, hloc, hconst, hypothesis_name, house_zero_eq_zero_house_function_and_theta_polynomials, hind, -⟩ :=
    hlift F F γ ι (jacobian_valuation_substitution.trivial_integral_extension F) c (Finset.univ.map e) ρ x (fun _ => Subring.mem_top _)
      (jacobian_valuation_substitution.trivial_integral_extension_subfield_closure_top F) (by rwa [hcomp])
  have hconst' : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f := fun f => by
    simpa [jacobian_valuation_substitution.trivial_integral_extension_val_id] using hconst f (Subring.mem_top _)
  have h_jacobian_val_bounds := jacobian_valuation_substitution.jacobian_transfer_across_valuation z c ρ x x' hconst' hypothesis_name house_zero_eq_zero_house_function_and_theta_polynomials hx
  let g : Fin s → Finset.univ.map e := fun k =>
      ⟨e k, Finset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩⟩
  have aeval_injective := hind.comp g fun a b hab => e.injective (congrArg Subtype.val hab)
  have h_sum_elim_eq : (fun t : Finset.univ.map e => x' t) ∘ g = x' ∘ e := rfl
  rw [h_sum_elim_eq] at aeval_injective
  exact ⟨K, error_bound_coefficient, h_remainder, x', z, hloc, hconst', hypothesis_name, h_jacobian_val_bounds, aeval_injective⟩

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.auxiliary_vanishing_and_main_results

end

end
