import Proofs.height_bound_nullstellensatz
import Proofs.multivar_poly_construction_2
import Proofs.subvariety_integrality
set_option autoImplicit false

namespace parametrization_bound_main_framework.M.substitution
end parametrization_bound_main_framework.M.substitution
namespace effective_nullstellensatz_2.M.substitution
open parametrization_bound_main_framework parametrization_bound_main_framework.M.substitution
variable [height_bound_class]
open MvPolynomial reduction_valuation_roth E291425 transcendence_bounded_freeness hilbert_function_degree_bounds
open hilbert_function_degree_bounds.C (main_result_6_2)
variable {M κ : ℕ} {K : Type} [Field K] (e : Fin (κ + 1) ↪ Fin (M + 1)) (n : Fin (M + 1) → K)
theorem homogeneous_preserved_under_substitution {P : tangent_space_structure (κ + 1) K} {m : ℕ} (h : P.IsHomogeneous m) : (polynomial_hom_rename_and_bind e n P).IsHomogeneous m :=
  one_mul m ▸ h.aeval _ fun i => by
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) i) i <;> simp only [Fin.cons_zero, Fin.cons_succ]
    exacts [isHomogeneous_X _ _, .sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ i, isHomogeneous_X _ _]
theorem eval_substitution_expansion (x : Fin (M + 1) → K) (P : tangent_space_structure (κ + 1) K) :
    eval x (polynomial_hom_rename_and_bind e n P) = eval (Fin.cons (x (e 0)) (Fin.cons (∑ i, n i * x i) fun j => x (e j.succ))) P :=
  (aeval_bind₁ x _ P).trans (congrArg (aeval · P) (_root_.funext (Fin.cases (by simp) (Fin.cases (by simp) fun _ => by simp))))
theorem eval_as_cons (w : Fin (κ + 1) → K) (P : tangent_space_structure (κ + 1) K) : eval w (polynomial_hom_add_variable P) = eval (Fin.cons 1 w) P :=
  (aeval_bind₁ w _ P).trans (congrArg (aeval · P) (_root_.funext (Fin.cases (by simp) fun _ => by simp)))
theorem renamed_variable_not_in_ideal {I : Ideal (tangent_space_structure M K)} (h : ∀ P : tangent_space_structure κ K, rename e P ∈ I → P = 0) : X (e 0) ∉ I := fun m =>
  X_ne_zero 0 (h (X 0) (by rwa [rename_X]))
theorem fr_implies_property (fr : dense_implies_nonempty_extension) : specialization_homogeneity_transfer := fun M κ δ D σ b ⟨one, p, a, a0, sp⟩ => by
  obtain ⟨L, _, _, x, hx⟩ := weighted_family.gen D.prime
  have hf := fun N d u => ((fr dual_algebraic_closure_Q N d).1 u).1
  have h0 := renamed_variable_not_in_ideal _ p.ind
  have hA := fun i => homogeneous_preserved_under_substitution σ.e (b ∘ σ.n) (hf _ _ (b ∘ σ.a i))
  have hE := fun i => ((hA i).mul (isHomogeneous_X _ (σ.e 0))).sub ((hA (σ.e 0)).mul (isHomogeneous_X _ i))
  have hH := (p.key _ _ (hf _ _ _)).2 dvd_rfl
  have x1 : x (σ.e 0) ≠ 0 := fun z => h0 ((hx _).1 ((aeval_X _ _).trans z))
  have mem : ∀ {P m}, P.IsHomogeneous m → (σ.divisibility_condition_construction_data b P ↔ P ∈ D.I) := fun {P m} h => by
    rw [approx_condition_A.divisibility_condition_construction_data, show bind₁ (fun i => polynomial_hom_add_variable (σ.A b i)) P = polynomial_hom_add_variable (aeval (σ.A b) P) from (comp_aeval_apply _ polynomial_hom_add_variable P).symm,
      ← p.key _ _ (h.aeval _ fun _ => hf _ _ _), ← hx, ← hx, comp_aeval_apply, comp_aeval_apply,
      show (fun i => aeval x (polynomial_hom_rename_and_bind σ.e (b ∘ σ.n) (σ.A b i))) = (aeval x (σ.π b (σ.A b (σ.e 0))) / x (σ.e 0)) • x from _root_.funext fun i => by
        have := (hx _).2 (p.eq i)
        rw [map_sub, map_mul, map_mul, aeval_X, aeval_X, sub_eq_zero] at this
        rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← this, mul_div_cancel_right₀ _ x1],
      weighted_family.aeval_scaling_homogeneous_norm_and_integral_dependence h, mul_eq_zero_iff_left (pow_ne_zero _ (div_ne_zero (mt (hx _).1 p.off) x1))]
  have mF : ∀ {P m}, P.IsHomogeneous m → (σ.divisibility_condition_construction_data b (bind₁ (σ.F b) P) ↔ P ∈ D.I) := fun {P m} h => by
    refine (mem (h.aeval _ fun _ => hf _ _ _)).trans (Iff.trans ?_ ⟨weighted_family.affine_set D.prime D.hom D.map_field_element (two_pos.trans_le D.two).ne' D.maps D.nd,
      D.maps P⟩)
    rw [← hx, ← hx, comp_aeval_apply, aeval_bind₁, show (fun i => aeval x (σ.F b i)) = algebraMap dual_algebraic_closure_Q L a • fun i => aeval x (D.F i) from
      _root_.funext fun i => by simpa [sub_eq_zero] using (hx _).2 (sp i).1, weighted_family.aeval_scaling_homogeneous_norm_and_integral_dependence h,
      mul_eq_zero_iff_left (pow_ne_zero _ ((map_ne_zero _).2 a0))]
  refine ⟨⟨one, p.join_adjoin_refinement, mt (mem (isHomogeneous_X _ _)).1 h0, fun j => ?_, (mF (homogeneous_preserved_under_substitution _ _ (hf _ _ _))).2 hH, fun i => (mF (hE i)).2 (p.eq i),
    fun m => (D.prime.mem_or_mem ((mF ((isHomogeneous_X _ _).mul (hA _))).1 m)).elim h0 p.off, fun i => (mem ((isHomogeneous_X_pow _ _).sub
      (.sum _ _ _ fun l _ => (hf _ _ _).mul (hf _ _ _)))).2 (sp i).2⟩, hA _, fun z m term_one_x z0 => ?_⟩
  · simpa [polynomial_hom_add_variable] using (p.key (σ.A b (σ.e j.succ) * X 0 - σ.A b (σ.e 0) * X j.succ.succ) _ (((hf _ _ _).mul (isHomogeneous_X _ _)).sub
      ((hf _ _ _).mul (isHomogeneous_X _ _)))).1 (by simpa [polynomial_hom_rename_and_bind] using p.eq (σ.e j.succ))
  have v : ∀ R, eval (Fin.cons (∑ i, (b ∘ σ.n) i * z i) fun j => z (σ.e j.succ)) (polynomial_hom_add_variable R) = eval z (σ.π b R) := fun R => by
    rw [eval_as_cons, eval_substitution_expansion, term_one_x]
  refine ⟨_, (v _).trans (weighted_family.is_pull_family.ev m hH), (v _).trans_ne z0, fun i => ?_⟩
  have := weighted_family.is_pull_family.ev m (p.eq i)
  rwa [map_sub, map_mul, map_mul, eval_X, eval_X, term_one_x, mul_one, sub_eq_zero, ← v, ← v] at this
end effective_nullstellensatz_2.M.substitution
